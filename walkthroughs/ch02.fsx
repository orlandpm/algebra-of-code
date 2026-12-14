// Chapter 2: Algebraic Data Types

// Tuples

(true, 3.14)

("spade", 8)

type Card = string * int

let card = ("spade", 8)

fst card

snd card

let suit, rank = card

let a = ("spade", 8)
let b = ("spade", 8)
a = b  // returns true

("hot dog",42,true)

// f(((1,2),(3,4)),((5,6),(7,8)))

// Record Types

type Card =
    {
        Suit : string
        Rank : int
    }

let myCard =
    {
        Suit = "diamond"
        Rank = 2
    }

let anotherCard = { Suit="heart"; Rank=10 }

myCard.Suit

myCard.Rank

myCard |> _.Suit

(_.Suit) myCard

// Inverse Functions and Isomorphic Types

let tupleToCard (t:string * int) : Card =
    { Suit=fst t; Rank=snd t }

let cardToTuple (c:Card) : string * int =
    (c.Suit, c.Rank)

("spade", 8) |> tupleToCard |> cardToTuple

{ Suit="heart"; Rank=10 } |> cardToTuple |> tupleToCard

tupleToCard >> cardToTuple

cardToTuple >> tupleToCard

let f (b:bool, (m:int,n:int)) : int * bool * int = (m,b,n)
let g (m:int, b:bool, n:int) : bool * (int * int) = (b,(m,n))

let h (b:bool, (m:int,n:int)) : int * bool * int = (n,b,m)

let k (b:bool, (m:int,n:int)) : int * bool * int = (m,b,m)

pown 2 3

// ((uncurry >> curry) pown) 2 3

(float >> int) 3

(int >> float) -1.0

// Discriminated Unions

type Rank =
    | Pip of int
    | Face of string

type Rank = Pip of int | Face of string

Pip 3

Face "queen"

type Shape =
    | Circle of float
    | Square of float
    | Rectangle of float * float
    | Triangle of float * float * float

type MyBoolean = MyTrue | MyFalse

type MyBoolean = MyTrue of unit | MyFalse of unit

type Suit = Club | Diamond | Heart | Spade

module FiveRank =
    type Rank = Ace | Pip of int | Jack | Queen | King

// Pattern Matching

let lessThanFive (r:Rank) : bool =
    match r with
    | Pip i -> (i < 5)
    | Face s -> (s = "ace")

open System

let perimeter (s:Shape) =
    match s with
    | Circle radius -> 2. * Math.PI * radius
    | Square sideLength -> 4. * sideLength
    | Rectangle (height,width) -> 2. * (height + width)
    | Triangle (a,b,c) -> a + b + c

// Generic Types

type MaybeInt = Success of int | Error

let exactDivide (n:int) (m:int) : MaybeInt =
    if m = 0 then
        Error
    elif n % m = 0 then
        Success (n/m)
    else
        Error

exactDivide 99 11

exactDivide -8 0

exactDivide 32 27

type MaybeFloat = Success of float | Error

let safeSqrt x =
    if x < 0.0 then
        Error
    else
        Success(sqrt x)

type Maybe<'T> = Success of 'T | Error

Success("hot dog")

Success(1,2,3,4)

let x = Error

let y : Maybe<int> = Error

type Option<'T> = Some of 'T | None

type Named<'T> =
    {
        Name : string
        Value : 'T
    }

let c = { Name = "Big circle"; Value = Circle 100.}
let t = { Name = "Tiny triangle"; Value = Triangle(0.3,0.4,0.5)}

let pi = { Name = "pi"; Value=3.141592653589793 }
let e =  { Name = "e";  Value=2.718281828459045 }

// describe t

type Quintuple<'T> = 'T * 'T * 'T * 'T * 'T

// reorder ("a","b","c","d","e") // returns ("c", "e", "a", "b", "d")
// reorder (1,2,3,4,5)           // returns (3, 5, 1, 2, 4)

// The Choice Discriminated Union Type

type Choice<'T,'U> =
    | Choice1Of2 of 'T
    | Choice2Of2 of 'U

// This code doesn't type check!
// let getTupleComponent<'T,'U> (first:bool) (pair:'T*'U) =
//     if first then
//         fst pair
//     else
//         snd pair

let getTupleComponent<'T,'U> (first:bool) (pair:'T*'U) : Choice<'T,'U> =
    if first then
        Choice1Of2(fst pair)
    else
        Choice2Of2(snd pair)

getTupleComponent true ("hot dog", 42)

getTupleComponent false ("hot dog", 42)

type Numbers3 = One | Two | Three

type StringOrInt = StringCase of string | IntCase of int

let f (x:StringOrInt) : Choice<string,int> =
    match x with
    | StringCase s -> Choice1Of2 s
    | IntCase i -> Choice2Of2 i

let g (c:Choice<string,int>) : StringOrInt =
    match c with
    | Choice1Of2 s -> StringCase s
    | Choice2Of2 i -> IntCase i

(f >> g) (StringCase "foo")

(g >> f) (Choice2Of2 2048)

// The Algebra of Data Types

let f<'T,'U,'V> (t:'T,c:Choice<'U,'V>) : Choice<'T * 'U,'T * 'V> =
    match c with
    | Choice1Of2 u -> Choice1Of2(t,u)
    | Choice2Of2 v -> Choice2Of2(t,v)

let g<'T,'U,'V> (c:Choice<'T * 'U,'T * 'V>) : 'T * Choice<'U,'V> =
    match c with
    | Choice1Of2 (t,u) -> (t, Choice1Of2 u)
    | Choice2Of2 (t,v) -> (t, Choice2Of2 v)

type Two = A | B
type Three = X | Y | Z

// Additional Practice

type NumberOrError = Number of float | Error of string
