// Chapter 13: Concrete Categories

#load "../Category.fsx"
open Graph
open Helpers
open Category.Category

// Subcategories

OrdGraph.allFunctions 1 2

// Finite Categories in F#

type Category<'O,'M when 'M:comparison> =
    {
        Objects : 'O seq
        Hom     : 'O * 'O -> Set<'M>
        Compose : 'M -> 'M -> 'M
        Id      : 'O -> 'M
    }

let ens3 : Category<Set<int>,Map<int,int>> =
    {
        Objects = [Set.ordinal 0; Set.ordinal 1; Set.ordinal 2]
        Hom     = fun (x,y) -> Graph.allFunctions x y
        Compose = Graph.compose
        Id      = Graph.identity
    }

let ens3 : Category<int, OrdGraph> =
    {
        Objects = [0;1;2]
        Hom     = fun (x,y) -> OrdGraph.allFunctions x y
        Compose = OrdGraph.compose
        Id      = OrdGraph.identity
    }

let compose (f:OrdGraph) (g:OrdGraph) : OrdGraph =
    List.map (fun y -> f[y]) g

let identity (domain:int) =
    [0..domain-1]

type Morphism<'O,'M> =
    {
        Domain   : 'O
        Codomain : 'O
        Morphism : 'M
    }

let containsCompositions (c:Category<'O,'M>) =
    Seq.allTriples c.Objects c.Objects c.Objects
    |> Seq.forall (fun (x,y,z) ->
        Seq.allPairs  (c.Hom(y,z)) (c.Hom(x,y))
        |> Seq.forall (fun (f,g) ->
            Set.contains (c.Compose f g) (c.Hom(x,z))))

let containsIdentities (cat:Category<'O,'M>) =
    cat.Objects
    |> Seq.forall (fun x -> Set.contains (cat.Id x) (cat.Hom(x,x)))

let validIdentities (cat:Category<'O,'M>) =
    cat.Objects
    |> Seq.forall (fun x ->
        cat.Objects
        |> Seq.forall (fun y ->
            (cat.Hom(x,y)
             |> Set.forall (fun f -> cat.Compose f (cat.Id x) = f))
            && (cat.Hom(y,x)
                |> Set.forall (fun g -> cat.Compose (cat.Id x) g = g))))

let validCategory (c:Category<'O,'M>) =
    containsCompositions c
    && containsIdentities c
    && validIdentities c

// Terminology of Categories

let isIsomorphism (cat:Category<'O,'M>) (x:'O) (y:'O) (f:'M) : bool =
    cat.Hom(y,x)
    |> Set.exists (fun g ->
        cat.Compose g f = cat.Id x
        && cat.Compose f g = cat.Id y)

let x, y  = set [0;1], set [2;3]

let endomorphisms (cat:Category<'O,'M>) (x:'O) : Set<'M> = cat.Hom(x,x)

(List.concat >> List.sum : int list list -> int)

((List.map List.sum) >> List.sum : int list list -> int)

let square (x:bigint) = x * x
let isNegative (x:bigint) = x < 0I

String.replicate 5 >> String.length

// Useful Examples of Categories

let concreteOrdCat (n:int) : Category<int,OrdGraph> =
    {
        Objects = [0..n-1]
        Hom     = fun (m,n) ->
            if m <= n then
                Set.singleton (OrdGraph.identity m)
            else
                Set.empty
        Compose = OrdGraph.compose
        Id      = OrdGraph.identity
    }

let powerSetCat (s:Set<'T>) : Category<Set<'T>,Map<'T,'T>> =
    {
        Objects = Set.powerSet s
        Hom     = fun (sub,sup) ->
                    if Set.isSubset sub sup then
                        Set.singleton (Graph.identity sub)
                    else
                        Set.empty
        Compose = Graph.compose
        Id      = Graph.identity
    }

let finOrd : Category<int,OrdGraph> =
    {
        Objects = Seq.initInfinite id
        Hom     = fun (m,n) -> OrdGraph.allFunctions m n
        Compose = OrdGraph.compose
        Id      = OrdGraph.identity
    }
