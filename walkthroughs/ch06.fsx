// Chapter 6: Operations on Sets

#load "../Set.fsx"
#load "../Modular.fsx"
let ordinal = Set.ordinal

let bools = set [false; true]
let image = Set.map

// Operations on Subsets of a Given Set

let union (u:Set<'T>) (v:Set<'T>) =
    Seq.append u v
    |> set

// Cartesian Products

let cartesianProduct (x:Set<'X>) (y:Set<'Y>) =
    Seq.allPairs x y
    |> set

cartesianProduct bools (ordinal 3)

// Disjoint Unions

let disjointUnion (x:Set<'X>) (y:Set<'Y>) =
    Set.union (Set.map Choice1Of2 x) (Set.map Choice2Of2 y)

disjointUnion bools (ordinal 2)

// Isomorphisms of Sets

let equalFunction (domain:Set<'X>) (f1:'X -> 'Y) (f2:'X -> 'Y) : bool =
    Seq.forall (fun x -> f1(x) = f2(x)) domain

let isIsomorphism (x:Set<'X>) (y:Set<'Y>) (f:'X->'Y) (g:'Y->'X) =
    (equalFunction x (g << f) id<'X>)
    && (equalFunction y (f << g) id<'Y>)

isIsomorphism (ordinal 9) (ordinal 9) (Modular.multiply 9 5) (Modular.multiply 9 2)

image (Modular.multiply 9 3) (ordinal 9)

// Recognizing Isomorphisms of Sets

let isSurjective (domain:Set<'X>) (codomain:Set<'Y>) (f:'X -> 'Y) =
    Set.map f domain = codomain

// Modeling Connections Between Sets with Relations

type Relation<'X,'Y when 'X:comparison and 'Y:comparison> = Set<'X * 'Y>

let related (r:Relation<'X,'Y>) (x:'X) (y:'Y) : bool =
    Set.contains (x,y) r

let lessThanEqual3 = set [(0,0);(0,1);(0,2);(1,1);(1,2);(2,2)]
related lessThanEqual3 0 2  // returns true

let reflexive (xs:Set<'X>) (r:Relation<'X,'X>) : bool =
    Set.forall (fun x -> related r x x) xs

reflexive (ordinal 3) lessThanEqual3

// Additional Practice

let foo pred set =
    let s1 = Set.filter pred set
    let s2 = Set.filter (pred >> not) set
    Set.union s1 s2
