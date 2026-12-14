// Chapter 12: Operational Semantics of Lambda Calculus

#load "../STLC.fsx"
open STLC

// The Algebra of STLC

fun y -> fun x -> y

fun y -> fun y -> y

let isReservedName (name:string) : bool =
    name.StartsWith("_")

let rec countFun (term: Term<'T,'L>) : int =
    match term with
    | Lit _ | Unit | Var _ -> 0
    | Pair (t1, t2) -> countFun t1 + countFun t2
    | Fst t | Snd t -> countFun t
    | Fun (_, _, body) -> 1 + countFun body
    | Apply (t1, t2) -> countFun t1 + countFun t2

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

Apply(Fun("y", Base IntType, Pair(Var "y", Var "y")), Var "z")
|> betaReduceApply

Apply(
    Apply(
        Fun("x", Base IntType,
            Fun("y", Base IntType,
                Pair(Var "x", Var "y"))),
        Lit (I 1)),
    Lit (I 2))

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

Fun("x", Base IntType, Apply(Var "f", Var "x"))
|> etaReduceFun

// Reduction to Normal Forms

// Supply the two product reductions from the chapter exercises.
let rec fullReduce betaReduceProj etaReducePair (term:IBTerm) : IBTerm =
    let reduced =
        term
        |> betaReduceApply
        |> betaReduceProj
        |> etaReduceFun
        |> etaReducePair

    if reduced = term then
        term
    else
        fullReduce betaReduceProj etaReducePair reduced

// Extensions of STLC

let rec factorial (n:int) = if (n = 0) then 1 else n * (factorial (n - 1))

let id<'T> (x:'T) = x

// Additional Practice

type BBaseType = Bool
type BType = Type<BBaseType>
type BTerm = Term<BBaseType, bool>
