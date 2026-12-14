// Chapter 11: Simply Typed Lambda Calculus

// A Type System for Functional Programming

type Type<'T> =
    | UnitType
    | Base of 'T
    | ProdType of Type<'T> * Type<'T>
    | FuncType of Type<'T> * Type<'T>

type IBBaseType = IntType | BoolType

type IBType = Type<IBBaseType>

FuncType(ProdType(Base IntType, Base IntType), Base IntType)

FuncType(Base IntType, FuncType(Base IntType, Base IntType))

// The Syntax of STLC Terms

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

// STLC Terms as Functions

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

// Type Checking

let typeOfIB (l:IBLiteral) : IBType =
    match l with
    | I _ -> Base IntType
    | B _ -> Base BoolType

let rec typeOf (litTypeOf:'L -> Type<'T>)
               (ctx: Context<'T>) (t: Term<'T,'L>) : Type<'T> option =
    match t with
    | Lit l -> Some (litTypeOf l)
    | Unit -> Some UnitType
    | Var x ->
        List.tryFindBack (fun (v, _) -> v = x) ctx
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
        let newCtx = ctx @ [(x, domainType)]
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

Fun("x", Base IntType, Var "x")
|> typeOf typeOfIB []

Fun ("f", FuncType (ProdType (Base IntType, Base IntType), Base IntType),
    Fun ("x", Base IntType,
        Fun ("y", Base IntType,
            Apply(Var "f", Pair(Var "x", Var "y")))))

// Additional Practice

type BBaseType = Bool
type BType = Type<BBaseType>
type BTerm = Term<BBaseType, bool>
