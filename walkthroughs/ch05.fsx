// Chapter 5: Working with Sets

// Working with Sets in F#

type FinSet<'T> =
    {
        Elements : 'T list
    }

let ofList (lst:'T list) : FinSet<'T> =
    { Elements = List.sort(List.distinct lst) }

let cardinality (set:FinSet<'T>) =
    List.length set.Elements

set ["a";"a";"b";"c";"d"] = set ["d";"a";"b";"c"]

let s = Set.singleton 42

Set.count (set [1;1;1;1;2;2;2;2])

let ordinal n = set [0..n-1]
let bools = set [false; true]

Set.add 3 (set [1;2])

Set.add 2 (set [1;2])

let add (x:'T) (s:Set<'T>) = set(x :: (Set.toList s))

let add (x:'T) (s:Set<'T>) = set (Seq.append [x] s)

let someOrdinals = set [set []; set [0]; set [0;1]]

Set.contains (ordinal 2) someOrdinals

Set.contains Set.empty someOrdinals

Set.isSubset Set.empty someOrdinals

let rec allSublists (s:'T list) =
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

// Examples of Functions with Modular Arithmetic

// equalMod 7 (4+4) 1

let resultMod m x =
    let remainder = x % m
    if remainder >= 0 then
        remainder
    else
        m + remainder

let addMod m a b =
    resultMod m (a + b)

let validFunction (f:'T -> 'U) (domain:Set<'T>) (codomain:Set<'U>) =
    Set.forall (fun x -> Set.contains (f x) codomain) domain

validFunction (addMod 5 2) (ordinal 5) (ordinal 5)

validFunction ((+) 2) (ordinal 5) (ordinal 5)

// Functions and Subsets

let image (f:'T -> 'U) (domain:Set<'T>) : Set<'U> =
    Set.toList domain
    |> List.map f
    |> Set.ofList

// Additional Practice

type VonNeumann = VonNeumann of Set<VonNeumann>
