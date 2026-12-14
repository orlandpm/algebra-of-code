#load "Universal.fsx"
open Category
open Universal
open Graph
open Helpers

type ConeN<'O,'M> =
    {
        Vertex : 'O
        Projections : Morphism<'O,'M> list
    }

type CCC<'O,'M when 'M:comparison> =
    {
        Objects :   'O seq
        Hom :       'O * 'O -> Set<'M>
        Compose :   'M -> 'M -> 'M
        Id :        'O -> 'M

        Prod :      'O -> 'O -> 'O
        Proj1 :     'O * 'O -> 'M
        Proj2 :     'O * 'O -> 'M

        Terminal :  'O

        Exp :       'O -> 'O -> 'O
        Apply :     'O * 'O -> 'M
    }

let morphism (d:'O) (c:'O) (m:'M) : Morphism<'O,'M> =
    { Domain = d; Codomain = c; Morphism = m }

type CCCOps<'O,'M when 'M:comparison> =
    {
        CCC :       CCC<'O,'M>

        Curry :     'O -> 'O -> 'O -> 'M -> Morphism<'O,'M>
        Pair :      Morphism<'O,'M> -> Morphism<'O,'M> -> Morphism<'O,'M>
        Ignore :    'O -> Morphism<'O,'M>
    }

#load "STLC.fsx"
open STLC

let powerSetCCC<'O when 'O:comparison> (s:Set<'O>) : CCC<Set<'O>, Map<'O,'O>> =
    let cat = Category.powerSetCat s
    {
        Objects =   cat.Objects
        Hom =       cat.Hom
        Compose =   cat.Compose
        Id =        cat.Id

        Prod =      Set.intersect
        Proj1 =     fun (u,v) -> Graph.identity (Set.intersect u v)
        Proj2 =     fun (u,v) -> Graph.identity (Set.intersect u v)

        Terminal =  s

        Exp =       fun u v -> Set.union (Set.difference s u) v
        Apply =     fun (u,v) -> Graph.identity (Set.intersect u v)
    }

type Cone2<'O,'M> =
    {
        P     : 'O
        Obj1  : 'O
        Obj2  : 'O
        Proj1 : 'M
        Proj2 : 'M
    }

let existsUnique (pred : 'T -> bool) (l:'T seq) =
    (Seq.filter pred l)
    |> Seq.length = 1

let isProduct (cat:Category<'O,'M>) (cone:Cone2<'O,'M>) : bool =
    let x, y = cone.Obj1, cone.Obj2
    let p1, p2 = cone.Proj1, cone.Proj2
    let p = cone.P

    cat.Objects
    |> Seq.forall (fun z ->
        Seq.allPairs (cat.Hom(z,x)) (cat.Hom(z,y))
        |> Seq.forall (fun (f1,f2) ->
            cat.Hom(z,p)
            |> existsUnique (fun f ->
                f1 = cat.Compose p1 f
                && f2 = cat.Compose p2 f)))

let toCategory (ccc:CCC<'O,'M>) : Category<'O,'M> =
    {
        Objects = ccc.Objects
        Hom =     ccc.Hom
        Id =      ccc.Id
        Compose = ccc.Compose
    }

let validProducts (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Seq.allPairs cat.Objects cat.Objects
    |> Seq.forall (fun (x,y) ->
        {
            P =     ccc.Prod x y
            Obj1 =  x
            Obj2 =  y
            Proj1 = ccc.Proj1 (x,y)
            Proj2 = ccc.Proj2 (x,y)
        }
        |> isProduct cat)

type ExpData<'O,'M> =
    {
        DomainObj     : 'O
        CodomainObj   : 'O
        ExpObj        : 'O
        Apply         : 'M
    }

let isExponential (ccc:CCC<'O,'M>) (expData:ExpData<'O,'M>) : bool =
    let cat  = toCategory ccc
    let x    = expData.DomainObj
    let y    = expData.CodomainObj
    let exp  = expData.ExpObj
    let eval = expData.Apply

    let pairings (w:'O) (p:'O) (q:'O) (a:'M) (b:'M) : seq<'M> =
        let pi1 = ccc.Proj1 (p,q)
        let pi2 = ccc.Proj2 (p,q)
        cat.Hom (w, ccc.Prod p q)
        |> Seq.filter (fun m -> ccc.Compose pi1 m = a && ccc.Compose pi2 m = b)

    Set.contains eval (cat.Hom (ccc.Prod exp x, y))
    && (cat.Objects
        |> Seq.forall (fun z ->
            let zx  = ccc.Prod z x
            let pi1 = ccc.Proj1 (z,x)
            let pi2 = ccc.Proj2 (z,x)
            cat.Hom (zx, y)
            |> Seq.forall (fun g ->
                cat.Hom (z, exp)
                |> existsUnique (fun h ->
                    pairings zx exp x (ccc.Compose h pi1) pi2
                    |> Seq.exists (fun hxid -> ccc.Compose eval hxid = g)))))

let validExponentials (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Seq.allPairs cat.Objects cat.Objects
    |> Seq.forall (fun (x,y) ->
        {
            DomainObj = x
            CodomainObj = y
            ExpObj = ccc.Exp x y
            Apply = ccc.Apply (x,y)
        }
        |> isExponential ccc)

let isValid (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Category.validCategory cat
    && Category.isTerminal cat ccc.Terminal
    && validProducts ccc
    && validExponentials ccc

let ignore (ccc:CCC<'O,'M>) (x:'O) : Morphism<'O,'M> =
    ccc.Hom(x, ccc.Terminal)
    |> Seq.exactlyOne
    |> morphism x ccc.Terminal

let pair (ccc:CCC<'O,'M>) (f1:Morphism<'O,'M>) (f2:Morphism<'O,'M>) : Morphism<'O,'M> =
    if f1.Domain <> f2.Domain then
        failwith "morphisms must have the same domain"

    let x = f1.Domain
    let y1 = f1.Codomain
    let y2 = f2.Codomain

    ccc.Hom(x, ccc.Prod y1 y2)
    |> Seq.find (fun g ->
        ccc.Compose (ccc.Proj1 (y1,y2)) g = f1.Morphism
        && ccc.Compose (ccc.Proj2 (y1,y2)) g = f2.Morphism)
    |> morphism x (ccc.Prod y1 y2)

let productMorphism (ccc:CCC<'O,'M>) (f1:Morphism<'O,'M>) (f2:Morphism<'O,'M>) : Morphism<'O,'M> =
    let x1 = f1.Domain
    let x2 = f2.Domain
    let y1 = f1.Codomain
    let y2 = f2.Codomain

    ccc.Hom(ccc.Prod x1 x2, ccc.Prod y1 y2)
    |> Seq.find (fun g ->
        ccc.Compose (ccc.Proj1 (y1,y2)) g = ccc.Compose f1.Morphism (ccc.Proj1 (x1,x2))
        && ccc.Compose (ccc.Proj2 (y1,y2)) g = ccc.Compose f2.Morphism (ccc.Proj2 (x1,x2)))
    |> morphism (ccc.Prod x1 x2) (ccc.Prod y1 y2)

module CCC =
    let curry (ccc:CCC<'O,'M>) (w:'O) (y:'O) (z:'O) (g:'M) : Morphism<'O,'M> =
        let expY = ccc.Exp y z
        let eval = ccc.Apply (y, z)
        ccc.Hom (w, expY)
        |> Seq.find (fun h ->
            let hxid = productMorphism ccc (morphism w expY h) (morphism y y (ccc.Id y))
            ccc.Compose eval hxid.Morphism = g)
        |> morphism w expY

    let coneN v ps = { Vertex = v; Projections = ps }

    let productN (ccc:CCC<'O,'M>) (objs:'O list) : ConeN<'O,'M> =

        let extendCone (cone:ConeN<'O,'M>) (x:'O) : ConeN<'O,'M> =
            let p     = cone.Vertex
            let newP  = ccc.Prod p x
            let pi1   = ccc.Proj1 (p, x)
            let pi2   = ccc.Proj2 (p, x)
            let newProjections =
                cone.Projections
                |> List.map (fun pr ->
                    morphism newP pr.Codomain (ccc.Compose pr.Morphism pi1))
            {
                Vertex = newP
                Projections = newProjections @ [ morphism newP x pi2 ]
            }

        match objs with
        | [] -> coneN ccc.Terminal []
        | first :: rest ->
            let firstCone =
                {
                    Vertex = first
                    Projections = [ morphism first first (ccc.Id first) ]
                }
            List.fold extendCone firstCone rest

    let defaultOps (ccc:CCC<'O,'M>) : CCCOps<'O,'M> =
        {
            CCC = ccc

            Curry = curry ccc
            Pair = pair ccc
            Ignore = ignore ccc
        }

type OrdFunction =
    {
        Graph    : OrdGraph
        Codomain : int
    }
    member this.Domain = this.Graph.Length

let private makeFunc codomain graph = { Graph = graph; Codomain = codomain }

let private toBase (b:int) (x:int) =
    let rec go p x =
        if x <= 0 then []
        else
            let d = (x % (pown b (p+1))) / (pown b p)
            d :: go (p+1) (x - d * (pown b p))
    go 0 x

let private padRight length padValue lst =
    lst @ List.replicate (length - List.length lst) padValue

let private decompile (m,n) f : OrdGraph =
    toBase n f |> padRight m 0 |> List.rev

let applyGraph (m:int, n:int) : OrdGraph =
    Set.ordinal ((pown n m) * m)
    |> Set.toList
    |> List.map (fun fx ->
        let f = fx / m
        let x = fx % m
        OrdGraph.apply (decompile (m,n) f) x)

let finOrdCCC : CCC<int, OrdFunction> =
    {
        Objects =   Seq.initInfinite id
        Hom =       fun (m,n) ->
                        allLists m [0..n-1]
                        |> List.map (makeFunc n)
                        |> Set
        Compose =   fun f2 f1 ->
                        OrdGraph.compose f2.Graph f1.Graph
                        |> makeFunc f2.Codomain
        Id =        fun n -> makeFunc n [0..n-1]

        Prod =      ( * )
        Proj1 =     fun (m,n) ->
                        [0..m*n-1]
                        |> List.map (fun i -> i / n)
                        |> makeFunc m
        Proj2 =     fun (m,n) ->
                        [0..m*n-1]
                        |> List.map (fun i -> i % n)
                        |> makeFunc n

        Terminal =  1

        Exp =       fun m n -> pown n m
        Apply =     fun (m,n) -> makeFunc n (applyGraph (m,n))
    }

type Interpretation<'T,'L,'O,'M when 'M:comparison> =
    {
        BaseType :      'T -> 'O
        Literal :       'L -> 'M
        LiteralType :   'L -> Type<'T>
    }

module Interpretation =
    let typeOf interp ctx term = typeOf interp.LiteralType ctx term

    let rec evalType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>) (typ:Type<'T>) : 'O =
        match typ with
        | UnitType -> ccc.Terminal
        | Base t -> interp.BaseType t
        | ProdType (t1, t2) ->
            let o1 = evalType ccc interp t1
            let o2 = evalType ccc interp t2
            ccc.Prod o1 o2
        | FuncType (t1, t2) ->
            let o1 = evalType ccc interp t1
            let o2 = evalType ccc interp t2
            ccc.Exp o1 o2

    let evalContext (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>) (ctx:Context<'T>) : ConeN<'O,'M> =
        let cone =
            ctx
            |> List.rev
            |> List.map (fun (_, typ) -> evalType ccc interp typ)
            |> CCC.productN ccc
        { cone with Projections = List.rev cone.Projections }

    let evalProductType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>) (ctx:Context<'T>) (term:Term<'T,'L>) =
        match typeOf interp ctx term with
        | Some(ProdType (typ1, typ2)) ->
            let o1 = evalType ccc interp typ1
            let o2 = evalType ccc interp typ2
            (o1,o2)
        | _ -> failwith "expected a product type"

    let evalFunctionType (ccc:CCC<'O,'M>) (interp:Interpretation<'T,'L,'O,'M>) (ctx:Context<'T>) (term:Term<'T,'L>) =
        match typeOf interp ctx term with
        | Some(FuncType (typ1, typ2)) ->
            let domain = evalType ccc interp typ1
            let codomain = evalType ccc interp typ2
            domain, codomain
        | _ -> failwith "expected a function type"

let evaluate
        (cccOps:CCCOps<'O,'M>)
        (interp:Interpretation<'T,'L,'O,'M>)
        (ctx:Context<'T>)
        (term:Term<'T,'L>) : Morphism<'O,'M> =

    let ccc = cccOps.CCC

    let rec evalRec ctx term =
        let ctxProduct = Interpretation.evalContext ccc interp ctx
        let ctxDomain = ctxProduct.Vertex

        match term with
        | Unit -> ignore ccc ctxDomain
        | Var v ->
            let index = List.findIndex (fun (x, _) -> x = v) ctx
            ctxProduct.Projections[index]
        | Lit l ->
            let codomain = Interpretation.evalType ccc interp (interp.LiteralType l)
            let litMorph = interp.Literal l
            ccc.Compose (litMorph) (ignore ccc ctxDomain).Morphism
            |> morphism ctxDomain codomain
        | Pair (t1, t2) ->
            let f1 = evalRec ctx t1
            let f2 = evalRec ctx t2
            pair ccc f1 f2
        | Fst t ->
            let o1,o2 = Interpretation.evalProductType ccc interp ctx t
            let inner = evalRec ctx t
            ccc.Compose (ccc.Proj1(o1,o2)) inner.Morphism
            |> morphism ctxDomain o1
        | Snd t ->
            let o1,o2 = Interpretation.evalProductType ccc interp ctx t
            let inner = evalRec ctx t
            ccc.Compose (ccc.Proj2(o1,o2)) inner.Morphism
            |> morphism ctxDomain o2
        | Fun (x, typ, body) ->
            let f = evalRec ((x, typ) :: ctx) body
            let argObj = Interpretation.evalType ccc interp typ
            match ctx with
            | [] ->
                let coerced = ccc.Compose f.Morphism (ccc.Proj2 (ccc.Terminal, argObj))
                cccOps.Curry ccc.Terminal argObj f.Codomain coerced
            | _ ->
                cccOps.Curry ctxDomain argObj f.Codomain f.Morphism
        | Apply (t1, t2) ->
            let f = evalRec ctx t1
            let arg = evalRec ctx t2
            let fDomain, fCodomain = Interpretation.evalFunctionType ccc interp ctx t1
            (pair ccc f arg).Morphism
            |> ccc.Compose (ccc.Apply (fDomain, fCodomain))
            |> morphism ctxDomain fCodomain

    evalRec ctx term

let finOrdCCCOps : CCCOps<int, OrdFunction> =
    {
        CCC = finOrdCCC

        Ignore = fun x ->
            morphism x finOrdCCC.Terminal
                { Codomain = finOrdCCC.Terminal; Graph = List.replicate x 0 }

        Pair = fun f1 f2 ->
            if f1.Domain <> f2.Domain then
                failwith "Pair: morphisms must share a domain"
            let z  = f1.Domain
            let x1 = f1.Codomain
            let x2 = f2.Codomain
            let combined =
                List.map2 (fun a b -> a * x2 + b) f1.Morphism.Graph f2.Morphism.Graph
            morphism z (x1 * x2) { Codomain = x1 * x2; Graph = combined }

        Curry = fun w y z g ->
            let expY = pown z y
            let graph =
                [0..w-1]
                |> List.map (fun a ->
                    [0..y-1]
                    |> List.sumBy (fun b -> g.Graph[a * y + b] * pown z (y - 1 - b)))
            morphism w expY { Codomain = expY; Graph = graph }
    }

let finOrdInterp : Interpretation<int, int * int, int, OrdFunction> =
    {
        BaseType =    id
        Literal =     fun (elt, typ) -> { Codomain = typ; Graph = [elt] }
        LiteralType = fun (elt, typ) -> Base typ
    }
