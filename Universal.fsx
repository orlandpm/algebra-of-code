#load "Category.fsx"

open Category
open Graph
open Helpers

type Cone2<'O,'M> =
    {
        Vertex : 'O
        Obj1   : 'O
        Obj2   : 'O
        Proj1  : 'M
        Proj2  : 'M
    }

let existsUnique (predicate:'T -> bool) (values:'T seq) =
    values |> Seq.filter predicate |> Seq.truncate 2 |> Seq.length = 1

let checkCone2 (cat:Category<'O,'M>) (cone:Cone2<'O,'M>) =
    Set.contains cone.Proj1 (cat.Hom(cone.Vertex, cone.Obj1))
    && Set.contains cone.Proj2 (cat.Hom(cone.Vertex, cone.Obj2))

let isProduct (cat:Category<'O,'M>) (cone:Cone2<'O,'M>) : bool =
    checkCone2 cat cone
    && (cat.Objects
        |> Seq.forall (fun z ->
            Seq.allPairs (cat.Hom(z,cone.Obj1)) (cat.Hom(z,cone.Obj2))
            |> Seq.forall (fun (f1,f2) ->
                cat.Hom(z,cone.Vertex)
                |> existsUnique (fun f ->
                    cat.Compose cone.Proj1 f = f1
                    && cat.Compose cone.Proj2 f = f2))))

let allCones (cat:Category<'O,'M>) (x:'O) (y:'O) : Cone2<'O,'M> seq =
    cat.Objects
    |> Seq.collect (fun p ->
        Seq.allPairs (cat.Hom(p,x)) (cat.Hom(p,y))
        |> Seq.map (fun (p1,p2) ->
            { Vertex=p; Obj1=x; Obj2=y; Proj1=p1; Proj2=p2 }))

let findProducts cat x y = allCones cat x y |> Seq.filter (isProduct cat)

let productMorphism
        (cat:Category<'O,'M>)
        (domainProduct:Cone2<'O,'M>)
        (codomainProduct:Cone2<'O,'M>)
        (f1:'M)
        (f2:'M) : 'M =
    cat.Hom(domainProduct.Vertex,codomainProduct.Vertex)
    |> Seq.find (fun h ->
        cat.Compose codomainProduct.Proj1 h
            = cat.Compose f1 domainProduct.Proj1
        && cat.Compose codomainProduct.Proj2 h
            = cat.Compose f2 domainProduct.Proj2)

type Cocone2<'O,'M> =
    {
        Vertex : 'O
        Obj1   : 'O
        Obj2   : 'O
        Inj1   : 'M
        Inj2   : 'M
    }

type ExpData<'O,'M> =
    {
        DomainObj   : 'O
        CodomainObj : 'O
        ExpObj      : 'O
        Apply       : 'M
    }

let checkExpData
        (cat:Category<'O,'M>)
        (product:'O -> 'O -> Cone2<'O,'M>)
        (data:ExpData<'O,'M>) =
    let applicationDomain = product data.ExpObj data.DomainObj
    isProduct cat applicationDomain
    && Set.contains data.Apply
        (cat.Hom(applicationDomain.Vertex,data.CodomainObj))

let isExponential
        (cat:Category<'O,'M>)
        (product:'O -> 'O -> Cone2<'O,'M>)
        (data:ExpData<'O,'M>) =
    checkExpData cat product data
    && (cat.Objects
        |> Seq.forall (fun z ->
            let zx = product z data.DomainObj
            let expX = product data.ExpObj data.DomainObj
            cat.Hom(zx.Vertex,data.CodomainObj)
            |> Set.forall (fun f ->
                cat.Hom(z,data.ExpObj)
                |> existsUnique (fun curried ->
                    let curriedTimesIdentity =
                        productMorphism cat zx expX curried (cat.Id data.DomainObj)
                    cat.Compose data.Apply curriedTimesIdentity = f))))

let allExpData
        (cat:Category<'O,'M>)
        (product:'O -> 'O -> Cone2<'O,'M>)
        (x:'O)
        (y:'O) =
    cat.Objects
    |> Seq.collect (fun exponential ->
        let applicationDomain = product exponential x
        cat.Hom(applicationDomain.Vertex,y)
        |> Seq.map (fun apply ->
            { DomainObj=x; CodomainObj=y; ExpObj=exponential; Apply=apply }))

let findExponentials cat product x y =
    allExpData cat product x y |> Seq.filter (isExponential cat product)
