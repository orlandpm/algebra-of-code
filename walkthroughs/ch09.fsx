// Chapter 9: Boolean Algebra

#load "../Boolean.fsx"
let xor = Boolean.xor

// The Language of Logical Computations

type Prop =
    | T
    | F
    | Var of string
    | Not of Prop
    | And of Prop * Prop
    | Or of Prop * Prop

Or(
    And(Var "p", Var "q"),
    And(Not (Var "p"), Not (Var "r"))
)

// Interpreting Propositional Formulas

let rec evaluate (env:Map<string,bool>) (prop:Prop) : bool =
    match prop with
    | T -> true
    | F -> false
    | Var v -> env[v]
    | Not p -> not (evaluate env p)
    | And (p1, p2) -> (evaluate env p1) && (evaluate env p2)
    | Or (p1, p2) -> (evaluate env p1) || (evaluate env p2)

Or(Not(Var "p"),Var "q")
|> evaluate (Map.ofList [("p", true); ("q", false)])

type Context = string list

let toBoolFunction (ctx:Context) (prop:Prop) =
    fun (inputs:bool list) ->
        let env = Map.ofList (List.zip ctx inputs)
        evaluate env prop

// Properties of Logical Operations

let equivalent distinctVariables contextEquivalent (prop1:Prop) (prop2:Prop) =
    let context =
        (distinctVariables prop1) @ (distinctVariables prop2)
        |> List.distinct
        |> List.sort

    contextEquivalent (context, prop1) (context, prop2)

// Different Choices of Logical Operators

let cond(p,q,r) = if p then q else r

// Propositional Formulas Using AND and XOR

type PropXor =
    | T
    | F
    | Var of string
    | And of PropXor * PropXor
    | Xor of PropXor * PropXor

// Boolean Algebra with AND and XOR

type ANF = Set<Set<string>>

set [set []; set ["p"]; set ["p"; "q"]]

let rec evaluate (env:Map<string,bool>) (anf:ANF) : bool =
    anf
    |> Seq.map (fun conjunction ->
        conjunction
        |> Seq.map (fun var -> env[var])
        |> Seq.fold (&&) true
    )
    |> Seq.fold xor false

// Additional Practice

type Literal = NotVar of string | JustVar of string
type DNF = Set<Set<Literal>>
