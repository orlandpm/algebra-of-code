let ordinal n = set [0..n-1]

let bools = set [false; true]

let rec private allSublists (s:'T list) =
    match s with
    | [] -> [[]]
    | h :: t ->
        let tSublists = (allSublists t)
        tSublists @ List.map (fun l -> h::l) tSublists

let powerSet<'T when 'T:comparison> (s:Set<'T>) : Set<Set<'T>> =
    Set.toList s
    |> allSublists
    |> List.map set
    |> Set.ofList

let union (u:Set<'T>) (v:Set<'T>) =
    Seq.append u v
    |> set

let cartesianProduct (x:Set<'T>) (y:Set<'U>) =
    Seq.allPairs x y
    |> set

let disjointUnion (x:Set<'X>) (y:Set<'Y>) =
    Set.union (Set.map Choice1Of2 x) (Set.map Choice2Of2 y)

let symmetricDifference (x:Set<'T>) (y:Set<'T>) =
    Set.union (Set.difference x y) (Set.difference y x)
