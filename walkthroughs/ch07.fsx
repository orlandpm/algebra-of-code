// Chapter 7: Functions as Data

#load "../Graph.fsx"
#load "../Modular.fsx"
open Graph
open Graph.Graph

type Relation<'X,'Y when 'X:comparison and 'Y:comparison> = Set<'X * 'Y>
let ordinal = Set.ordinal
let vowels = set ["a"; "e"; "i"; "o"; "u"]

// The Graph of a Function

set [(false, 0); (true, 1)]

let rightUnique (relation:Relation<'X,'Y>) : bool =
    relation
    |> Seq.groupBy fst
    |> Seq.forall (snd >> Seq.length >> ((=) 1))

let leftTotal (domain:Set<'X>) (relation:Relation<'X,'Y>) : bool =
    domain
    |> Seq.forall (fun x ->
        relation
        |> Seq.exists (fst >> ((=) x)))

// Working with Graphs

let identity (xs:Set<'X>) : Map<'X,'X> =
    Set.map (fun x -> (x,x)) xs
    |> Map.ofSeq

identity (Set.ordinal 5)

identity (ordinal 0)

let k y x = y

let graph (domain:Set<'X>) (f:'X -> 'Y) =
    domain
    |> Seq.map (fun x -> (x,f(x)))
    |> Map.ofSeq

graph (Set.ordinal 3) (Modular.add 3 1)

let apply (f:Map<'X,'Y>) (x:'X) = f[x]

let image (f:Map<'X,'Y>) (subset:Set<'X>) : Set<'Y> =
    Set.map (apply f) subset

let compose (f:Map<'Y,'Z>) (g:Map<'X,'Y>) : Map<'X,'Z> =
    Map.map (fun x y -> apply f y) g

let disjointUnion (f1:Map<'X1,'Y1>) (f2:Map<'X2,'Y2>)
                  : Map<Choice<'X1,'X2>,Choice<'Y1,'Y2>> =
    Seq.append
        (Seq.map (fun (x1,y1) -> Choice1Of2(x1),Choice1Of2(y1)) (Map.toSeq f1))
        (Seq.map (fun (x2,y2) -> Choice2Of2(x2),Choice2Of2(y2)) (Map.toSeq f2))
    |> Map.ofSeq

let pointwise (op:'Y -> 'Y -> 'Y) (f:Map<'X,'Y>) (g:Map<'X,'Y>) =
    domain f
    |> Seq.map (fun x -> x, op f[x] g[x])
    |> Map.ofSeq

let f1 = graph (Set.ordinal 4) (fun x -> Modular.multiply 4 3 x)
let f2 = graph (Set.ordinal 4) (fun x -> Modular.multiply 4 2 x)

pointwise (Modular.add 4) f1 f2 = identity (Set.ordinal 4)

pointwise (Modular.multiply 4) f1 f2 = f2

// Functions on Ordered Sets

graph (Set.ordinal 7) (fun x -> Modular.multiply 7 x x)

let q = [0..6] |> List.map (fun x -> Modular.multiply 7 x x)

q[5]

type OrdGraph = int list

let ordGraph (domain:int) (f:int -> int) =
    [0..domain-1]
    |> List.map f

let toGraph (g:OrdGraph) : Map<int,int> =
    List.indexed g
    |> Map.ofList

let ordGraphAny (domain:Set<'X>) (codomain:Set<'Y>) (f:'X->'Y) : OrdGraph =
    let xs = Set.toList domain
    let ys = Set.toList codomain
    List.map f xs
    |> List.map (fun y -> List.findIndex ((=) y) ys)

ordGraphAny (set ["a";"b";"c";"d";"e"]) Set.bools
<| (fun k -> Set.contains k vowels)

// Sets of Functions

let rec allLists (length:int) (source:'T list) =
    match length with
    | 0 -> [[]]
    | _ ->
        allLists (length-1) source
        |> List.allPairs source
        |> List.map List.Cons

OrdGraph.allFunctions 3 3
|> Set.filter (OrdGraph.bijective 3)
|> Set.toList

// Higher-Order Functions

let add x y = x + y

fun x -> (fun y -> x + y)

// Natural Isomorphisms Between Function Sets

let curry (f:Map<'X*'Y,'Z>) : Map<'X,Map<'Y,'Z>> =
    let xs = domain f |> Set.map fst
    let ys = domain f |> Set.map snd
    graph xs (fun x -> graph ys (fun y -> f[(x,y)]))

// Additional Practice

type Function<'X,'Y when 'X:comparison  and 'Y:comparison> =
    {
        Domain :    Set<'X>
        Codomain :  Set<'Y>
        Graph :     Map<'X,'Y>
    }
