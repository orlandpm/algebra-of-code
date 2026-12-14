type Type<'T> =
    | UnitType
    | Base of 'T
    | ProdType of Type<'T> * Type<'T>
    | FuncType of Type<'T> * Type<'T>

type IBBaseType = IntType | BoolType

type IBType = Type<IBBaseType>

type Term<'T,'L> =
    | Lit of 'L
    | Unit
    | Var of string
    | Pair of Term<'T,'L> * Term<'T,'L>
    | Fst of Term<'T,'L>
    | Snd of Term<'T,'L>
    | Fun of string * Type<'T> * Term<'T,'L>
    | Apply of Term<'T,'L> * Term<'T,'L>

type IBLiteral =
    | I of int
    | B of bool

type IBTerm = Term<IBBaseType, IBLiteral>

type Context<'T> = (string * Type<'T>) list

let rec freeVars (t: Term<'T,'L>) : Set<string> =
    match t with
    | Lit _ | Unit -> Set.empty
    | Var x -> Set.singleton x
    | Pair (s, t) -> Set.union (freeVars s) (freeVars t)
    | Fst t | Snd t -> freeVars t
    | Fun (x, _, body) -> Set.remove x (freeVars body)
    | Apply (f, x) -> Set.union (freeVars f) (freeVars x)

let validate (ctx: Context<'T>) (t: Term<'T,'L>) : bool =
    Set.isSubset (freeVars t) (set (List.map fst ctx))

let typeOfIB (l:IBLiteral) : IBType =
    match l with
    | I _ -> Base IntType
    | B _ -> Base BoolType

let rec typeOf (litTypeOf:'L -> Type<'T>) (ctx: Context<'T>) (t: Term<'T,'L>) : Type<'T> option =
    match t with
    | Lit l -> Some (litTypeOf l)
    | Unit -> Some UnitType
    | Var x ->
        List.tryFind (fun (v, _) -> v = x) ctx
        |> Option.map snd
    | Pair (s, t) ->
        match typeOf litTypeOf ctx s, typeOf litTypeOf ctx t with
        | Some ts, Some tt -> Some (ProdType (ts, tt))
        | _ -> None
    | Fst t ->
        match typeOf litTypeOf ctx t with
        | Some (ProdType (t1, _)) -> Some t1
        | _ -> None
    | Snd t ->
        match typeOf litTypeOf ctx t with
        | Some (ProdType (_, t2)) -> Some t2
        | _ -> None
    | Fun (x, domainType, body) ->
        let newCtx = (x, domainType) :: ctx
        match typeOf litTypeOf newCtx body with
        | Some codomainType -> Some (FuncType(domainType, codomainType))
        | None -> None
    | Apply (f, x) ->
        let funcType = typeOf litTypeOf ctx f
        let argType = typeOf litTypeOf ctx x
        match funcType, argType with
        | Some (FuncType(domainType, codomainType)), Some argType ->
            if domainType = argType then Some codomainType else None
        | _ -> None

let rec countFun (term: Term<'T,'L>) : int =
    match term with
    | Lit _ | Unit | Var _ -> 0
    | Pair (t1, t2) -> countFun t1 + countFun t2
    | Fst t | Snd t -> countFun t
    | Fun (_, _, body) -> 1 + countFun body
    | Apply (t1, t2) -> countFun t1 + countFun t2

let isReservedName (name:string) : bool =
    name.StartsWith("_")

let normalizeVars (term:IBTerm) =
    if freeVars term |> Set.exists isReservedName then
        failwith "Term contains reserved variable names; cannot refresh."

    let rec rename (counter:int) (renames:Map<string,string>) (t: IBTerm) : IBTerm =
        match t with
        | Lit _ | Unit -> t
        | Var v -> Var (Map.tryFind v renames |> Option.defaultValue v)
        | Pair (t1, t2) ->
            let counter' = counter + countFun t1
            Pair (rename counter renames t1, rename counter' renames t2)
        | Fst t -> Fst (rename counter renames t)
        | Snd t -> Snd (rename counter renames t)
        | Apply (t1, t2) ->
            let counter' = counter + countFun t1
            Apply (rename counter renames t1, rename counter' renames t2)
        | Fun (v, typ, body) ->
            let newVar = sprintf "_%d" counter
            let newRenames = Map.add v newVar renames
            Fun (newVar, typ, rename (counter + 1) newRenames body)

    rename 0 Map.empty term

let rec substitute (term:IBTerm) (targetVar:string) (sub:IBTerm) : IBTerm =
    match term with
    | Lit _ | Unit -> term
    | Var v -> if v = targetVar then sub else term
    | Pair (t1, t2) -> Pair (substitute t1 targetVar sub, substitute t2 targetVar sub)
    | Fst t -> Fst (substitute t targetVar sub)
    | Snd t -> Snd (substitute t targetVar sub)
    | Fun (v, typ, body) ->
        if v = targetVar then
            term
        else
            Fun (v, typ, substitute body targetVar sub)
    | Apply (t1, t2) -> Apply (substitute t1 targetVar sub, substitute t2 targetVar sub)

let betaReduceApply (term:IBTerm) : IBTerm =
    let rec reduce (t:IBTerm) : IBTerm =
        match t with
        | Lit _ | Unit | Var _ -> t
        | Pair (t1, t2) -> Pair (reduce t1, reduce t2)
        | Fst t -> Fst (reduce t)
        | Snd t -> Snd (reduce t)
        | Apply (Fun (x, _, body), arg) ->
            substitute body x arg
        | Apply (t1, t2) -> Apply (reduce t1, reduce t2)
        | Fun (v, typ, body) -> Fun (v, typ, reduce body)

    normalizeVars term
    |> reduce
    |> normalizeVars

let etaReduceFun (term:IBTerm) : IBTerm =
    let rec reduce (t:IBTerm) : IBTerm =
        match t with
        | Lit _ | Unit | Var _ -> t
        | Pair (t1, t2) -> Pair (reduce t1, reduce t2)
        | Fst t -> Fst (reduce t)
        | Snd t -> Snd (reduce t)
        | Apply (t1, t2) -> Apply (reduce t1, reduce t2)
        | Fun (x, typ, Apply (f, Var y)) ->
            if x = y && not (Set.contains x (freeVars f)) then
                reduce f
            else
                Fun (x, typ, reduce (Apply (f, Var y)))
        | Fun (v, typ, body) -> Fun (v, typ, reduce body)

    normalizeVars (reduce term)
