// Chapter 16: Interpreting Lambda Calculus in Categories

#load "../Interpreter.fsx"
open STLC
open Category
open Graph
open CCC
open CCC.CCC

let makeFunc n graph : OrdFunction = { Codomain = n; Graph = graph }
let compile n digits = List.fold (fun value digit -> value * n + digit) 0 digits
let decompile (m,n) f = [for i in 0..m-1 -> f / pown n (m-1-i) % n]

// A Categorical Interpreter for STLC in F#

type Interpretation<'T,'L,'O,'M when 'M:comparison> =
    {
        BaseType :      'T -> 'O
        Literal :       'L -> 'M
        LiteralType :   'L -> Type<'T>
    }

let rec evalType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>)
                 (typ:Type<'T>) : 'O =
    match typ with
    | UnitType -> ccc.Terminal
    | Base t -> interp.BaseType t
    | ProdType (t1, t2) ->
        ccc.Prod (evalType ccc interp t1) (evalType ccc interp t2)
    | FuncType (t1, t2) ->
        ccc.Exp (evalType ccc interp t1) (evalType ccc interp t2)

// The companion type checker keeps the newest binding first.
let typeOf interp ctx term = STLC.typeOf interp.LiteralType (List.rev ctx) term

let evalContext (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>)
                (ctx:Context<'T>) : ConeN<'O,'M> =
    ctx
    |> List.map (fun (_, typ) -> evalType ccc interp typ)
    |> CCC.productN ccc

let evalProductType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>)
                    (ctx:Context<'T>) (term:Term<'T,'L>) : 'O * 'O =
    match typeOf interp ctx term with
    | Some (ProdType (t1, t2)) -> evalType ccc interp t1, evalType ccc interp t2
    | _ -> failwith "expected a product type"

let evalFunctionType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>)
                     (ctx:Context<'T>) (term:Term<'T,'L>) : 'O * 'O =
    match typeOf interp ctx term with
    | Some (FuncType (t1, t2)) -> evalType ccc interp t1, evalType ccc interp t2
    | _ -> failwith "expected a function type"

type CCCOps<'O,'M when 'M:comparison> =
    {
        CCC :     CCC<'O,'M>
        Curry :   'O -> 'O -> 'O -> 'M -> Morphism<'O,'M>
        Pair :    Morphism<'O,'M> -> Morphism<'O,'M> -> Morphism<'O,'M>
        Ignore :  'O -> Morphism<'O,'M>
    }

let defaultOps (ccc:CCC<'O,'M>) : CCCOps<'O,'M> =
    {
        CCC =    ccc
        Curry =  curry ccc
        Pair =   pair ccc
        Ignore = ignore ccc
    }

let evaluate (cccOps:CCCOps<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>)
             (ctx:Context<'T>) (term:Term<'T,'L>) : Morphism<'O,'M> =

    let ccc = cccOps.CCC

    let rec evalRec ctx term =
        let ctxProduct = evalContext ccc interp ctx
        let ctxDomain  = ctxProduct.Vertex

        match term with
        | Unit -> cccOps.Ignore ctxDomain
        | Var v ->
            let index = List.findIndexBack (fun (x, _) -> x = v) ctx
            ctxProduct.Projections[index]
        | Lit l ->
            let codomain =
                evalType ccc interp (interp.LiteralType l)
            ccc.Compose (interp.Literal l) (cccOps.Ignore ctxDomain).Morphism
            |> morphism ctxDomain codomain
        | Pair (t1, t2) ->
            cccOps.Pair (evalRec ctx t1) (evalRec ctx t2)
        | Fst t ->
            let o1, o2 = evalProductType ccc interp ctx t
            ccc.Compose (ccc.Proj1 (o1, o2)) (evalRec ctx t).Morphism
            |> morphism ctxDomain o1
        | Snd t ->
            let o1, o2 = evalProductType ccc interp ctx t
            ccc.Compose (ccc.Proj2 (o1, o2)) (evalRec ctx t).Morphism
            |> morphism ctxDomain o2
        | Fun (x, typ, body) ->
            let f = evalRec (ctx @ [(x, typ)]) body
            let domainObj = evalType ccc interp typ
            match ctx with
            | [] ->
                let coerced =
                    ccc.Proj2 (ccc.Terminal, domainObj)
                    |> ccc.Compose f.Morphism
                cccOps.Curry ccc.Terminal domainObj f.Codomain coerced
            | _ ->
                cccOps.Curry ctxDomain domainObj f.Codomain f.Morphism
        | Apply (t1, t2) ->
            let f   = evalRec ctx t1
            let arg = evalRec ctx t2
            let fDomain, fCodomain =
                evalFunctionType ccc interp ctx t1
            (cccOps.Pair f arg).Morphism
            |> ccc.Compose (ccc.Apply (fDomain, fCodomain))
            |> morphism ctxDomain fCodomain

    evalRec ctx term

// Functional Programming in FinOrd

let finOrdIgnore (m:int) : Morphism<int,OrdFunction> =
    OrdGraph.constant m 0
    |> makeFunc finOrdCCC.Terminal
    |> morphism m finOrdCCC.Terminal

let finOrdPair (f1:Morphism<int,OrdFunction>) (f2:Morphism<int,OrdFunction>)
               : Morphism<int,OrdFunction> =
    let domain = f1.Domain
    let codomain = f1.Codomain * f2.Codomain

    List.zip f1.Morphism.Graph f2.Morphism.Graph
    |> List.map (fun (a,b) -> a * f2.Codomain + b)
    |> makeFunc codomain
    |> morphism domain codomain

let finOrdCurry (k:int) (m:int) (n:int) (g:OrdFunction)
        : Morphism<int,OrdFunction> =
    let expObj = pown n m

    let partialApply (a:int) =
        [0..m-1]
        |> List.map (fun b -> g.Graph[a * m + b])

    [0..k-1]
    |> List.map (fun a -> partialApply a)
    |> List.map (compile n)
    |> makeFunc expObj
    |> morphism k expObj

let finOrdCCCOps : CCCOps<int, OrdFunction> =
    {
        CCC =    finOrdCCC
        Curry =  finOrdCurry
        Pair =   finOrdPair
        Ignore = finOrdIgnore
    }

let finOrdInterp : Interpretation<int, int * int, int, OrdFunction> =
    {
        BaseType =    id
        Literal =     fun (elt, typ) -> { Codomain = typ; Graph = [elt] }
        LiteralType = fun (elt, typ) -> Base typ
    }

Lit (5,9)
|> evaluate finOrdCCCOps finOrdInterp []

Fst(Pair(Lit(0,2), Lit(1,2)))
|> evaluate finOrdCCCOps finOrdInterp []

Apply(Fun("x", Base 2, Var "x"), Lit(1,2))
|> evaluate finOrdCCCOps finOrdInterp []

Var "x1"
|> evaluate finOrdCCCOps finOrdInterp [("x1", Base 2); ("x2", Base 2)]

Fun("x", Base 2, Var "x")
|> evaluate finOrdCCCOps finOrdInterp []

Fun("x", Base 2, Var "x")
|> evaluate finOrdCCCOps finOrdInterp []
|> _.Morphism.Graph[0]
|> decompile (2,2)
