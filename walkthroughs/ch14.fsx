// Chapter 14: Algebraic Data Types in Categories

#load "../Category.fsx"
open Category
open Category.Category
open Graph

let isEven n = n % 2 = 0

// Simple Universal Properties

let isTerminal (c:Category<'O,'M>) (x:'O) : bool =
    c.Objects
    |> Seq.forall (fun y -> c.Hom(y,x).Count = 1)

// Recognizing Products in a Category

type IntBool = { Int : int ; Bool : bool }

let p1(i,b) = if b then i else -i
let p2(i,b) = (i > 0) && b

let p1(i,b) = if b then i else -i
let p2(i,b) = (isEven i) <> b

let f n = (n, isEven n)

fun (i,b) -> (i, (if b then 1 else 0))

fun (i,b) -> (i, (if b then -17 else 24))

let isEmpty s = (s = "")

let f1 = id<int>
let f2 = isEven

let f y = (f1(y), f2(y))

let swap<'T,'U> (t:'T, u:'U) = (u,t)

// Testing Products in Finite Categories

type Cone2<'O,'M> =
    {
        Vertex : 'O
        Obj1   : 'O
        Obj2   : 'O
        Proj1  : 'M
        Proj2  : 'M
    }

let existsUnique (pred : 'T -> bool) (l:'T seq) =
    (Seq.filter pred l)
    |> Seq.length = 1

let isProduct (cat:Category<'O,'M>) (cone:Cone2<'O,'M>) : bool =
    let x, y = cone.Obj1, cone.Obj2
    let p1, p2 = cone.Proj1, cone.Proj2
    let p = cone.Vertex

    cat.Objects
    |> Seq.forall (fun z ->
        Seq.allPairs (cat.Hom(z,x)) (cat.Hom(z,y))
        |> Seq.forall (fun (f1,f2) ->
            cat.Hom(z,p)
            |> existsUnique (fun f ->
                f1 = cat.Compose p1 f
                && f2 = cat.Compose p2 f)))

let allCones (cat:Category<'O,'M>) (x:'O) (y:'O) : Cone2<'O,'M> seq =
    cat.Objects
    |> Seq.collect (fun p ->
        Seq.allPairs (cat.Hom(p,x)) (cat.Hom(p,y))
        |> Seq.map (fun (p1,p2) ->
            {
                Vertex = p
                Obj1   = x
                Obj2   = y
                Proj1  = p1
                Proj2  = p2
            }
        ))

let findProducts (cat:Category<'O,'M>) (x:'O) (y:'O) : Cone2<'O,'M> seq =
    allCones cat x y
    |> Seq.filter (isProduct cat)

let finiteOrdinals = { finOrd with Objects = seq { 0 .. 4 } }

findProducts finiteOrdinals 2 2
|> Seq.iter (fun x -> printfn "%A" (x.Vertex, x.Proj1, x.Proj2))

findProducts (concreteOrdCat 5) 2 2

// Products of Several Objects

type ConeN<'O,'M> =
    {
        Vertex      : 'O
        Projections : Morphism<'O,'M> list
    }

let isProductN cartesianProductMany (cat:Category<'O,'M>) (cone:ConeN<'O,'M>) : bool =
    let p = cone.Vertex
    cat.Objects
    |> Seq.forall (fun z ->
        cone.Projections
        |> List.map (fun pi -> cat.Hom (z, pi.Codomain))
        |> cartesianProductMany
        |> Set.forall (fun fs ->
            cat.Hom (z, p)
            |> existsUnique (fun f ->
                List.zip cone.Projections fs
                |> List.forall (fun (pi, fi) -> cat.Compose pi.Morphism f = fi))))

let s = set [0; 1; 2]

let u1, u2, u3 = set [0;1], set [1;2], set [0;1;2]

let p = Set.intersect u1 (Set.intersect u2 u3);;   // set [1]

let morphism d c m : Morphism<_,_> = { Domain=d; Codomain=c; Morphism=m }

let cone =
    { Vertex = p
      Projections = [ for u in [u1; u2; u3] -> morphism p u (Graph.identity p) ] }

// isProductN Set.cartesianProductMany (powerSetCat s) cone

// Coproducts

type U =
    | A of int
    | B of bool

let coproductUniversal (f1:int->'Z) (f2:bool->'Z) : U -> 'Z =
    fun u ->
        match u with
        | A i -> f1(i)
        | B b -> f2(b)

type Cocone2<'O,'M> =
    {
        Vertex : 'O
        Obj1   : 'O
        Obj2   : 'O
        Inj1   : 'M
        Inj2   : 'M
    }

// Functions as Data in Categories

let a ((n1,n2),b) = if b then n1 else n2

let a(n,b) = n

let a(n,b) = if b then n else -n

let a ((n1,n2,n3),b) = if b then n1 else n2

type ExpData<'O,'M> =
    {
        DomainObj   : 'O
        CodomainObj : 'O
        ExpObj      : 'O
        Apply       : 'M
    }

let productMorphism (cat:Category<'O,'M>)
                    (domProd:Cone2<'O,'M>) (codomProd:Cone2<'O,'M>)
                    (f1:'M) (f2:'M) : 'M =
    cat.Hom(domProd.Vertex, codomProd.Vertex)
    |> Seq.find (fun h ->
        cat.Compose codomProd.Proj1 h = cat.Compose f1 domProd.Proj1
        && cat.Compose codomProd.Proj2 h = cat.Compose f2 domProd.Proj2)

let isExponential (cat:Category<'O,'M>)
                  (prod:'O -> 'O -> Cone2<'O,'M>)
                  (expData:ExpData<'O,'M>) : bool =
    let x, y = expData.DomainObj, expData.CodomainObj
    let expObj = expData.ExpObj
    let expX = prod expObj x
    cat.Objects
    |> Seq.forall (fun z ->
        let zx = prod z x
        cat.Hom(zx.Vertex, y)
        |> Seq.forall (fun f ->
            cat.Hom(z, expObj)
            |> existsUnique (fun c ->
                let cId = productMorphism cat zx expX c (cat.Id x)
                f = cat.Compose expData.Apply cId)))

let allExpData (cat:Category<'O,'M>) (prod:'O -> 'O -> Cone2<'O,'M>)
               (x:'O) (y:'O) : ExpData<'O,'M> seq =
    cat.Objects
    |> Seq.collect (fun expObj ->
        let expX = prod expObj x
        cat.Hom(expX.Vertex, y)
        |> Seq.map (fun app ->
            {
                DomainObj   = x
                CodomainObj = y
                ExpObj      = expObj
                Apply       = app
            }))

let findExponentials (cat:Category<'O,'M>) (prod:'O -> 'O -> Cone2<'O,'M>)
                     (x:'O) (y:'O) : ExpData<'O,'M> seq =
    allExpData cat prod x y
    |> Seq.filter (isExponential cat prod)
