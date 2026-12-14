// Chapter 15: Cartesian Closed Categories

#load "../Universal.fsx"
open Category
open Universal
open Graph
open Helpers

// CCCs in F#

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

let powerSetCCC<'O when 'O:comparison> (s:Set<'O>) : CCC<Set<'O>, Map<'O,'O>> =
    let cat = Category.powerSetCat s
    {
        Objects   = cat.Objects
        Hom       = cat.Hom
        Compose   = cat.Compose
        Id        = cat.Id

        Prod      = Set.intersect
        Proj1     = fun (u,v) -> Graph.identity (Set.intersect u v)
        Proj2     = fun (u,v) -> Graph.identity (Set.intersect u v)

        Terminal  = s

        Exp       = fun u v -> Set.union (Set.difference s u) v
        Apply     = fun (u,v) -> Graph.identity (Set.intersect u v)
    }

let toCategory (ccc:CCC<'O,'M>) : Category<'O,'M> =
    { Objects = ccc.Objects; Hom = ccc.Hom; Compose = ccc.Compose; Id = ccc.Id }

let productCone (ccc:CCC<'O,'M>) x y : Cone2<'O,'M> =
    { Vertex = ccc.Prod x y; Obj1 = x; Obj2 = y; Proj1 = ccc.Proj1(x,y); Proj2 = ccc.Proj2(x,y) }

let validProducts (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Seq.allPairs cat.Objects cat.Objects
    |> Seq.forall (fun (x,y) -> productCone ccc x y |> isProduct cat)

let validExponentials (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Seq.allPairs cat.Objects cat.Objects
    |> Seq.forall (fun (x,y) ->
        {
            DomainObj   = x
            CodomainObj = y
            ExpObj      = ccc.Exp x y
            Apply       = ccc.Apply (x,y)
        }
        |> isExponential cat (productCone ccc))

let isValid (ccc:CCC<'O,'M>) : bool =
    let cat = toCategory ccc

    Category.validCategory cat
    && Category.isTerminal cat ccc.Terminal
    && validProducts ccc
    && validExponentials ccc

isValid (powerSetCCC (Set.ordinal 5))

// FinOrd as a CCC

let proj1 (m:int, n:int) : OrdGraph =
    [0..m*n-1]
    |> List.map (fun i -> i / n)

let proj2 (m:int, n:int) : OrdGraph =
    [0..m*n-1]
    |> List.map (fun i -> i % n)

let toBase (b:int) (x:int) =
    let rec toBaseRec (p:int) (b:int) (x:int) =
        if x <= 0 then []
        else
            let nextDigit = (x % (pown b (p+1))) / (pown b p)
            nextDigit :: toBaseRec (p+1) b (x - nextDigit * (pown b p))
    toBaseRec 0 b x

let padRight (length:int) (padValue:'T) (lst:'T list) =
    let padding = length - lst.Length
    lst @ List.replicate padding padValue

let decompile (m:int, n:int) (f:int) : OrdGraph =
    toBase n f
    |> padRight m 0
    |> List.rev

let applyGraph (m:int, n:int) : OrdGraph =
    Set.ordinal ((pown n m) * m)
    |> Set.toList
    |> List.map (fun fx ->
        let f = fx / m
        let x = fx % m
        OrdGraph.apply (decompile (m,n) f) x)

type OrdFunction =
    {
        Graph : OrdGraph
        Codomain : int
    }
    member this.Domain = this.Graph.Length

let makeFunc codomain graph =
    { Graph = graph; Codomain = codomain }

let finOrdCCC : CCC<int, OrdFunction> =
    {
        Objects   = Seq.initInfinite id
        Hom       = fun (m,n) ->
                        OrdGraph.allFunctions m n
                        |> Set.map (makeFunc n)
        Compose   = fun f2 f1 ->
                        OrdGraph.compose f2.Graph f1.Graph
                        |> makeFunc f2.Codomain
        Id        = fun n -> makeFunc n [0..n-1]

        Prod      = (*)
        Proj1     = fun (m,n) -> makeFunc m (proj1 (m,n))
        Proj2     = fun (m,n) -> makeFunc n (proj2 (m,n))

        Terminal  = 1

        Exp       = fun m n -> pown n m
        Apply     = fun (m,n) -> makeFunc n (applyGraph (m,n))
    }

// Functional Operations in a CCC

let morphism (d:'O) (c:'O) (m:'M) : Morphism<'O,'M> =
    { Domain = d; Codomain = c; Morphism = m }

let ignore (ccc:CCC<'O,'M>) (x:'O) : Morphism<'O,'M> =
    ccc.Hom(x, ccc.Terminal)
    |> Seq.exactlyOne
    |> morphism x ccc.Terminal

let pair<'X,'Y1,'Y2> (f1:'X -> 'Y1) (f2:'X -> 'Y2) = fun x -> (f1(x),f2(x))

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

let productMorphism (ccc:CCC<'O,'M>)
                    (f1:Morphism<'O,'M>) (f2:Morphism<'O,'M>) : Morphism<'O,'M> =
    let x1 = f1.Domain
    let x2 = f2.Domain
    let y1 = f1.Codomain
    let y2 = f2.Codomain

    ccc.Hom(ccc.Prod x1 x2, ccc.Prod y1 y2)
    |> Seq.find (fun g ->
        ccc.Compose (ccc.Proj1 (y1,y2)) g = ccc.Compose f1.Morphism (ccc.Proj1 (x1,x2))
        && ccc.Compose (ccc.Proj2 (y1,y2)) g = ccc.Compose f2.Morphism (ccc.Proj2 (x1,x2)))
    |> morphism (ccc.Prod x1 x2) (ccc.Prod y1 y2)

type ConeN<'O,'M> =
    {
        Vertex : 'O
        Projections : Morphism<'O,'M> list
    }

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

type Prod3<'X,'Y,'Z> = ('X * 'Y) * 'Z

let curry (ccc:CCC<'O,'M>) (x:'O) (y:'O) (z:'O) (f:'M) : Morphism<'O,'M> =
    let expYZ = ccc.Exp y z                 // Z^Y
    ccc.Hom (x, ccc.Exp y z)
    |> Seq.find (fun fc ->
        let fcMorphism = morphism x expYZ fc
        let idY = morphism y y (ccc.Id y)
        let fcxid = (productMorphism ccc fcMorphism idY).Morphism
        let apply = ccc.Apply (y,z)
        f = ccc.Compose apply fcxid)
    |> morphism x expYZ
