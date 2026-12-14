// Chapter 10: Rings

#load "../Rings.fsx"
open Helpers
open Graph
open Rings

// Implementation of Rings in F#

module RingDefinition =
    type Ring<'T when 'T:comparison> =
        {
            Elements : Set<'T>
            Add      : 'T -> 'T -> 'T
            Neg      : 'T -> 'T
            Mult     : 'T -> 'T -> 'T
            Zero     : 'T
            One      : 'T
        }

let boolRing : Ring<bool> =
    {
        Elements = Set.bools
        Add      = fun p q -> p <> q
        Neg      = id
        Mult     = (&&)
        Zero     = false
        One      = true
    }

let testAssociativeAddition (ring:Ring<'T>) : bool =
    Seq.allTriples ring.Elements ring.Elements ring.Elements
    |> Seq.forall (fun (a,b,c) ->
        ring.Add (ring.Add a b) c = ring.Add a (ring.Add b c))

let testAssociativeAddition (ring:Ring<'T>) : bool =
    let (+) = ring.Add
    Seq.allTriples ring.Elements ring.Elements ring.Elements
    |> Seq.forall (fun (a,b,c) ->
        (a + b) + c = a + (b + c))

testAssociativeAddition boolRing

// Examples of Finite Rings

let zModRing (n:int) =
    {
        Elements = Set.ordinal n
        Add      = Modular.add n
        Neg      = Modular.subtract n 0
        Mult     = Modular.multiply n
        Zero     = 0
        One      = 1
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

// The Language of Rings

type RingExpression<'T> =
    | Const of 'T
    | Var of string
    | Add of RingExpression<'T> * RingExpression<'T>
    | Neg of RingExpression<'T>
    | Mult of RingExpression<'T> * RingExpression<'T>
    | Zero
    | One

let rec evaluate (ring:Ring<'T>) (env:Map<string,'T>)
                 (expr:RingExpression<'T>) : 'T =
    match expr with
    | Const c -> c
    | Var v -> env[v]
    | Add (e1, e2) -> ring.Add (evaluate ring env e1) (evaluate ring env e2)
    | Neg e -> ring.Neg (evaluate ring env e)
    | Mult (e1, e2) -> ring.Mult (evaluate ring env e1) (evaluate ring env e2)
    | Zero -> ring.Zero
    | One -> ring.One

let subtract : RingExpression<'T> = Add(Var "x", Neg(Var "y"))

evaluate (zModRing 6) (Map.ofList [("x", 5); ("y", 3)]) subtract

evaluate (boolRing) (Map.ofList [("x", false); ("y", true)]) subtract

evaluate (powerSetRing (Set.ordinal 5))
         (Map.ofList [("x", set [0;1;3;4]); ("y", set [1;3])]) subtract

let logicalOr = Add(Add(Var "p", Var "q"), Mult(Var "p", Var "q"))

evaluate boolRing (Map.ofList [("p", true); ("q", false)]) logicalOr

evaluate (zModRing 2) (Map.ofList [("p", 1); ("q", 0)]) logicalOr

evaluate (powerSetRing (Set.ordinal 5))
         (Map.ofList [("p", set [0;1;4]); ("q", set [1;3;4])]) logicalOr

type Polynomial<'T> = 'T list

type MultiPolynomial<'T> = Map<int list, 'T>

type RingTerm =
    | Var of string
    | Add of RingTerm * RingTerm
    | Neg of RingTerm
    | Mult of RingTerm * RingTerm
    | Zero
    | One

// Additional Practice

// | IfNonZero of RingExpression<'T> * RingExpression<'T> * RingExpression<'T>

type TRing<'T> =
    {
        Add  : 'T -> 'T -> 'T
        Neg  : 'T -> 'T
        Mult : 'T -> 'T -> 'T
        Zero : 'T
        One  : 'T
    }
