// Chapter 3: Data Structures in F#

// The Option Type

module CustomOption =
    type Option<'T> = Some of 'T | None

let safeSqrt (x:float) : Option<float> =
    if x < 0.0 then
        None
    else
        Some(sqrt x)

let maybeSquare (fo:float option) =
    match fo with
    | Some f -> Some(f * f)
    | None -> None

let maybeAdd (o1:float option) (o2:float option) =
    match o1, o2 with
    | Some x, Some y -> Some(x + y)
    | _ -> None

let maybeMultiply (o1:float option) (o2:float option) =
    match o1, o2 with
    | Some x, Some y -> Some(x * y)
    | _ -> None

let map (f:'T -> 'U) (o:'T option) : 'U option =
    match o with
    | Some t -> Some(f(t))
    | None -> None

let square x = x * x
map square (Some 10) // returns Some(100)
map square None      // returns None

// bind safeSqrt (Some 4.0) // returns Some 2.0
// bind safeSqrt (bind safeSqrt (Some 81.0)) // returns Some 3.0

// Organizing Code for Data Structures

// type Option<'T> = Some of 'T | None
//
// module Option =
//     let map<'T,'U> (f:'T -> 'U) (o:Option<'T>) : Option<'U> =
//         ___--snip--___
//
//     let flatten<'T> (x:Option<Option<'T>>) : Option<'T> =
//         ___--snip--___

// type option<'T> =
//     | Some of 'T
//     | None
//     member this.Map (f:'T -> 'U) =
//         match this with
//         | Some x -> Some(f(x))
//         | None -> None

// The List Type

type List<'T> =
    | Cons of 'T * List<'T>
    | Empty

Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Empty)))))

1 :: [2;3;4;5]

Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Empty)))))

(1, (2, (3, (4, (5)))))

let rec sum (l: int list) : int =
    match l with
    | [] -> 0
    | h :: t -> h + sum(t)

let rec sum (l: List<int>) : int =
    match l with
    | Empty -> 0
    | Cons(h,t) -> h + (sum t)

sum (Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Empty))))))

let rec countDown (n:int) : int list =
    if n > 0 then
        n :: countDown (n-1)
    else
        []

let rec revHelper (acc:list<'T>) (lst: list<'T>) : list<'T> =
    match lst with
    | [] -> acc
    | h :: t -> revHelper (h::acc) t

let rev (lst:'T list) = revHelper [] lst

let rev (lst:'T list) =
    let rec revHelper (acc:'T list) (l: 'T list) : 'T list =
        match l with
        | [] -> acc
        | h :: t -> revHelper (h::acc) t
    revHelper [] lst

let double x = 2 * x

List.map double [1..10]

let rec map<'T,'U> (f:'T -> 'U) (lst:'T list) : 'U list =
    match lst with
    | [] -> []
    | h :: t -> f(h) :: map f t

List.map (fun i -> float(i * i)) [1..10]

List.map (fun i -> [1..i]) [1..5]

let divisibleBy n x =
    x % n = 0

List.filter (divisibleBy 7) [1..100]

let rec filter<'T> (p:'T -> bool) (lst:list<'T>) : list<'T> =
    match lst with
    | [] -> []
    | h :: t -> if p(h) then h::(filter p t) else (filter p t)

List.sum (List.map (fun x -> x * x) (List.filter (fun x -> x % 2 = 1) [1..100]))

[1..100]
|> List.filter (fun x -> x % 2 = 1)
|> List.map (fun x -> x * x)
|> List.sum

// map2 (fun i s -> s + string(i)) [1;2;3] ["a";"b";"c"]

// sumBy String.length ["a";"ab";"abc"]

// Array and Sequence Types

let reverseString (s:string) =
    s.ToCharArray()
    |> Array.rev
    |> System.String

Seq.initInfinite (id)

Seq.initInfinite (fun x -> x * x)

Seq.initInfinite (id)
|> Seq.map (fun x -> x * x)
|> Seq.filter (fun x ->
    let s = string x
    s = reverseString s)
|> Seq.truncate 10
|> List.ofSeq // returns [0; 1; 4; 9; 121; 484; 676; 10201; 12321; 14641]

// Maps

let myMap = Map.ofList [("a",1);("b",2);("c",3)]

myMap["a"]

Map.find "b" myMap

Map.tryFind "d" myMap

myMap |> Map.add "a" 5 |> Map.add "x" 99

type Map<'K,'V when 'K:comparison> =
    {
        Items : list<'K * 'V>
    }

let ofList<'K,'V when 'K:comparison> (lst:list<'K*'V>) : Map<'K,'V> =
    { Items = List.distinctBy fst lst }

let rec tryFind<'K,'V when 'K:comparison> (key:'K) (m:Map<'K,'V>) : Option<'V> =
    match m.Items with
    | [] -> None
    | (k,v)::t ->
        if k=key then
            Some v
        else
            tryFind key { Items = t }

// Trees

type BinaryTree<'T> =
    | Empty
    | Cons of 'T * BinaryTree<'T> * BinaryTree<'T>

Cons(4, Empty, Empty)

Cons(4, Cons(2, Empty, Empty), Cons(6, Empty, Empty))

let rec height (tree:BinaryTree<'T>) : int =
    match tree with
    | Empty -> 0
    | Cons(_,left,right) -> 1 + max (height left) (height right)

let rec traverse (tree:BinaryTree<'T>) : 'T list =
    match tree with
    | Empty -> []
    | Cons(v,left,right) ->
        List.concat [(traverse left); [v]; (traverse right)]

// Additional Practice

type NonEmptyList<'T> =
    | Last of 'T
    | Cons of 'T * NonEmptyList<'T>

// map2 (+) (Some 3) (Some 4)

[["a"; "b"; "c"]; ["b"; "c"; "d"]; ["c"; "d"; "e"]]

[["a"; "b"; "c"]; ["a"; "b"]; ["a"; "c"]; ["a"]; ["b"; "c"]; ["b"]; ["c"];
 []]

List.choose safeSqrt [1.0;4.0;9.0;-5.0]
