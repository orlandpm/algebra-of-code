let curry<'T,'U,'V> (f: ('T*'U)->'V) =
    fun t -> (fun u -> f(t,u))

let rec allLists (length:int) (source:'T list) =
    match length with
    | 0 -> [[]]
    | _ ->
        allLists (length-1) source
        |> List.allPairs source
        |> List.map List.Cons

module Seq =
    let allTriples (xs:'X seq) (ys:'Y seq) (zs:'Z seq) =
        Seq.allPairs xs (Seq.allPairs ys zs)
        |> Seq.map (fun (x,(y,z)) -> (x,y,z))

    let allQuadruples l1 l2 l3 l4 =
        Seq.allPairs (Seq.allPairs l1 l2) (Seq.allPairs l3 l4)
        |> Seq.map (fun ((x1,x2),(x3,x4)) -> (x1,x2,x3,x4))
