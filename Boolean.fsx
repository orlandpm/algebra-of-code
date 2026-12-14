type Prop =
    | T
    | F
    | Var of string
    | Not of Prop
    | And of Prop * Prop
    | Or of Prop * Prop

type Context = string list

let rec evaluate (environment:Map<string,bool>) (prop:Prop) : bool =
    match prop with
    | Prop.T -> true
    | Prop.F -> false
    | Prop.Var variable -> Map.find variable environment
    | Prop.Not p -> not (evaluate environment p)
    | Prop.And (p, q) -> evaluate environment p && evaluate environment q
    | Prop.Or (p, q) -> evaluate environment p || evaluate environment q

let toBoolFunction (context:Context) (prop:Prop) (inputs:bool list) : bool =
    if List.length context <> List.length inputs then
        invalidArg "inputs" "The input count must equal the context length."
    Map.ofList (List.zip context inputs) |> fun environment -> evaluate environment prop

let xor (p:bool) (q:bool) = p <> q

type PropXor =
    | T
    | F
    | Var of string
    | And of PropXor * PropXor
    | Xor of PropXor * PropXor

type ANF = Set<Set<string>>

module ANF =
    let evaluate environment (anf:ANF) =
        anf
        |> Seq.map (fun monomial -> monomial |> Seq.forall (fun variable -> Map.find variable environment))
        |> Seq.fold xor false

type Literal =
    | NotVar of string
    | JustVar of string

type DNF = Set<Set<Literal>>
