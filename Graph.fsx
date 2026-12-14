#load "Set.fsx"
#load "Helpers.fsx"
open Helpers

module Graph =
    let identity (xs:Set<'X>) : Map<'X,'X> =
        Set.map (fun x -> (x,x)) xs
        |> Map.ofSeq

    let constant (domain:Set<'X>) (k:'Y) : Map<'X,'Y> =
        domain
        |> Set.map (fun x -> (x,k))
        |> Map.ofSeq

    let graph (domain:Set<'X>) (f:'X -> 'Y) =
        domain
        |> Seq.map (fun x -> (x,f(x)))
        |> Map.ofSeq

    let equalFunction (domain:Set<'X>) (f1:'X -> 'Y) (f2:'X -> 'Y) : bool =
        graph domain f1 = graph domain f2

    let apply (f:Map<'X,'Y>) (x:'X) = f[x]

    let image (f:Map<'X,'Y>) (subset:Set<'X>) : Set<'Y> =
        Set.map (apply f) subset

    let domain (f:Map<'X,'Y>) : Set<'X> =
        Map.keys f
        |> Set

    let range (f:Map<'X,'Y>) : Set<'Y> =
        Map.values f
        |> Set

    let compose (f:Map<'Y,'Z>) (g:Map<'X,'Y>) : Map<'X,'Z> =
        Map.map (fun _ y -> apply f y) g

    let disjointUnion (f1:Map<'X1,'Y1>) (f2:Map<'X2,'Y2>)
                    : Map<Choice<'X1,'X2>,Choice<'Y1,'Y2>> =
        Seq.append
            (Seq.map (fun (x1,y1) -> Choice1Of2(x1),Choice1Of2(y1)) (Map.toSeq f1))
            (Seq.map (fun (x2,y2) -> Choice2Of2(x2),Choice2Of2(y2)) (Map.toSeq f2))
        |> Map.ofSeq

    let pointwise (op:'Y->'Y->'Y) (f:Map<'X,'Y>) (g:Map<'X,'Y>) =
        domain f
        |> Seq.map (fun x -> x, op f[x] g[x])
        |> Map.ofSeq

    let allFunctions (domain:Set<'X>) (codomain:Set<'Y>) : Set<Map<'X,'Y>>=
        let xs = Set.toList domain
        let ys = Set.toList codomain
        allLists (domain.Count) ys
        |> List.map (List.zip xs)
        |> List.map Map.ofList
        |> set

    let curry (f:Map<'X*'Y,'Z>) : Map<'X,Map<'Y,'Z>> =
        let xs = domain f |> Set.map fst
        let ys = domain f |> Set.map snd
        graph xs (fun x -> graph ys (fun y -> f[(x,y)]))

type OrdGraph = int list

module OrdGraph =
    let toGraph (g:OrdGraph) : Map<int,int> =
        List.indexed g
        |> Map.ofList

    let ordGraph (domain:int) (f:int -> int) =
        [0..domain-1]
        |> List.map f

    let compose (f:OrdGraph) (g:OrdGraph) : OrdGraph =
        List.map (fun y -> f[y]) g

    let apply (f:OrdGraph) (x:int) : int =
        f[x]

    let identity (domain:int) =
        [0..domain-1]

    let constant (domain:int) (k:int) =
        List.init domain (fun _ -> k)

    let ordGraphAny (domain:Set<'X>) (codomain:Set<'Y>) (f:'X->'Y) : OrdGraph =
        let xs = Set.toList domain
        let ys = Set.toList codomain
        List.map f xs
        |> List.map (fun y -> List.findIndex ((=) y) ys)

    let injective (f:OrdGraph) : bool =
        (set f).Count = f.Length

    let surjective (codomain:int) (f:OrdGraph) : bool =
        set f = Set.ordinal codomain

    let bijective (codomain:int) (f:OrdGraph) : bool =
        injective f && surjective codomain f

    let allFunctions (domain:int) (codomain:int) : Set<OrdGraph> =
        allLists domain [0..codomain-1]
        |> set
