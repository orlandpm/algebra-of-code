// Chapter 8: Algebraic Expressions

// Representing Arithmetic Expressions

type Expression =
    | Number of int
    | Sum of Expression * Expression
    | Product of Expression * Expression

let e1 = Number 1

let e2 = Sum(Number 2, Number 1)

let e3 = Product(Number 3, Sum(Number 1, Number 2))

let e4 = Sum(Product(Number 3, Number 1), Number 2)

Sum(Number 1, Sum(Number 2, Number 3))
Sum(Sum(Number 1, Number 2), Number 3)

// Evaluating Expressions

let rec evaluate (exp:Expression) : int =
    match exp with
    | Number n -> n
    | Sum(e1,e2) -> evaluate e1 + evaluate e2
    | Product(e1,e2) -> evaluate e1 * evaluate e2

evaluate e2

let rec countOperations (exp:Expression) : int =
    match exp with
    | Number _ -> 0
    | Sum (e1,e2) -> 1 + (countOperations e1) + (countOperations e2)
    | Product (e1,e2) -> 1 + (countOperations e1) + (countOperations e2)

let rec print (exp:Expression) : string =
    match exp with
    | Number n -> string n
    | Sum(e1,e2) -> sprintf "(%s + %s)" (print e1) (print e2)
    | Product(e1,e2) -> sprintf "(%s * %s)" (print e1) (print e2)

print e3

// Expressions with Variables

type XExpression =
    | X
    | Number of int
    | Sum of XExpression * XExpression
    | Product of XExpression * XExpression

Sum(Product(Number 3, X), Number 2)

let rec evaluate (x:int) (exp:XExpression) : int =
    match exp with
    | X -> x
    | Number n -> n
    | Sum(e1,e2) -> evaluate x e1 + evaluate x e2
    | Product(e1,e2) -> evaluate x e1 * evaluate x e2

evaluate 5 (Product(X,X))

let f = Product(X,X)

let g = Sum(X,Number 1)

fun x -> evaluate x f

let toFunction (exp:XExpression) : (int -> int) =
    fun x -> evaluate x exp

// Algebraic Proofs

Product(Number -1,f)

// Polynomials as Normal Form Expressions

let poly = Sum(Number 6,
               Sum(Product(Number 2, X),
                   Product(Number 3, Product(X, Product(X, X)))))

type Polynomial = int list

let rec trimPoly (a:Polynomial) : Polynomial =
    match a with
    | [] -> []
    | h :: t ->
        match h, trimPoly t with
        | 0, [] -> []
        | _, tt -> h::tt

// toXExpression [1;0;3]

let rec addPoly (a:Polynomial) (b:Polynomial) =
    match a,b with
    | [],_ -> b
    | _,[] -> a
    | ha::ta, hb::tb ->
        let next = (ha + hb)
        let rest = addPoly ta tb
        match next, rest with
        | 0, [] -> []
        | _ -> next :: rest

let rec multiplyPoly (a:Polynomial) (b:Polynomial) =
    match a with
    | [] -> []
    | a0::ta ->
        multiplyPoly (ta) b
        |> List.append [0]
        |> addPoly (List.map ((*) a0) b)

let rec toPoly (exp:XExpression) : Polynomial =
    match exp with
    | X -> [0;1]
    | Number n -> [n]
    | Sum(e1,e2) -> addPoly (toPoly e1) (toPoly e2)
    | Product(e1,e2) -> multiplyPoly (toPoly e1) (toPoly e2)

let equal (e1:XExpression) (e2:XExpression) =
    toPoly e1 = toPoly e2

// printPoly [1;2;3;2;1]

// Additional Practice

Product(Number 2, Sum(Number 1, Number 3))
