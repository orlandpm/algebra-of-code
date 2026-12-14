#load "Graph.fsx"
open Graph
open Helpers

type Category<'O,'M when 'M:comparison> =
    {
        Objects : 'O seq
        Hom     : 'O * 'O -> Set<'M>
        Compose : 'M -> 'M -> 'M
        Id      : 'O -> 'M
    }

type Morphism<'O,'M> =
    {
        Domain   : 'O
        Codomain : 'O
        Morphism : 'M
    }

module Category =

    let associativeCompositions (c:Category<'O,'M>) =
        Seq.allQuadruples c.Objects c.Objects c.Objects c.Objects
        |> Seq.forall (fun (w,x,y,z) ->
            Seq.allTriples (c.Hom(w,x)) (c.Hom(x,y)) (c.Hom(y,z))
            |> Seq.forall (fun (h,g,f) ->
                c.Compose f (c.Compose g h) = c.Compose (c.Compose f g) h))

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
        && associativeCompositions c

    let isIsomorphism (cat:Category<'O,'M>) (x:'O) (y:'O) (f:'M) : bool =
        cat.Hom(y,x)
        |> Set.exists (fun g ->
            cat.Compose g f = cat.Id x
            && cat.Compose f g = cat.Id y)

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

    let isTerminal (c:Category<'O,'M>) (x:'O) : bool =
        c.Objects
        |> Seq.forall (fun y -> c.Hom(y,x).Count = 1)
