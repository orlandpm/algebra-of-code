#load "Graph.fsx"
#load "Modular.fsx"

open Graph
open Helpers
open Modular

type Ring<'T when 'T:comparison> =
    {
        Elements : Set<'T>
        Add      : 'T -> 'T -> 'T
        Neg      : 'T -> 'T
        Mult     : 'T -> 'T -> 'T
        Zero     : 'T
        One      : 'T
    }

let xor (x:bool) (y:bool) = x <> y

let boolRing : Ring<bool> =
    {
        Elements = Set.bools
        Add      = xor
        Neg      = id
        Mult     = (&&)
        Zero     = false
        One      = true
    }

let testAssociativeAddition (ring:Ring<'T>) : bool =
    let (+) = ring.Add
    Seq.allTriples ring.Elements ring.Elements ring.Elements
    |> Seq.forall (fun (a,b,c) ->
        (a + b) + c = a + (b + c))

type RingExpression<'T> =
    | Const of 'T
    | Var of string
    | Add of RingExpression<'T> * RingExpression<'T>
    | Neg of RingExpression<'T>
    | Mult of RingExpression<'T> * RingExpression<'T>
    | Zero
    | One

let rec evaluate (ring:Ring<'T>) (env:Map<string,'T>) (expr:RingExpression<'T>) : 'T =
    match expr with
    | Const c -> c
    | Var v -> env[v]
    | Add (e1, e2) -> ring.Add (evaluate ring env e1) (evaluate ring env e2)
    | Neg e -> ring.Neg (evaluate ring env e)
    | Mult (e1, e2) -> ring.Mult (evaluate ring env e1) (evaluate ring env e2)
    | Zero -> ring.Zero
    | One -> ring.One

let zModRing (n:int) =
    if n < 1 then invalidArg "n" "A modular ring requires n >= 1."
    {
        Elements = Set.ordinal n
        Add      = Modular.add n
        Neg      = Modular.subtract n 0
        Mult     = Modular.multiply n
        Zero     = 0
        One      = if n = 1 then 0 else 1
    }

let powerSetRing (s:Set<'T>) : Ring<Set<'T>> =
    {
        Elements = Set.powerSet s
        Add      = Set.symmetricDifference
        Neg      = id
        Mult     = Set.intersect
        Zero     = Set.empty
        One      = s
    }

let functionRing (domain:Set<'X>) (codomain:Ring<'Y>) : Ring<Map<'X,'Y>> =
    {
        Elements = Graph.allFunctions domain codomain.Elements
        Add      = Graph.pointwise codomain.Add
        Neg      = Graph.compose (Graph.graph codomain.Elements codomain.Neg)
        Mult     = Graph.pointwise codomain.Mult
        Zero     = Graph.constant domain codomain.Zero
        One      = Graph.constant domain codomain.One
    }
