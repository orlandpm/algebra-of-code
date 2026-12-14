// Chapter 1: Functional Programming in F#

// Function Application

// greet "world"

sqrt(1.0 + 3.0)

"Hello " + "world"

let greet s = "Hello " + s

greet("F#")

let y = 5
let f x = x * x

fun x -> x * x

(fun x -> x * x) 5

// Mathematical vs. Programmatic Functions

let verboseSquare x =
    printfn "Squaring!"
    x * x

verboseSquare 3

// Expected error
// let x = 5
// let x = 2

let foo x =
    x = 3

// Recursive Functions

let rec sumTo n =
    if n = 0 then
        0
    else
        n + sumTo(n-1)

// The Type of a Function

greet "again"

sumTo 10

3.14

[1;2;3;4;5]

2 + 2 = 5

greet

// Expected error
// let wantSomePi yes =
//     if yes then
//         3.14159
//     else
//         "No."

let wantSomePi (yes:bool) : float =
    if yes then
        3.14159
    else
        0.0

// Generic Functions

let answerToEverything x = 42

answerToEverything "What is the meaning of life?"

answerToEverything (6 * 9)

let answerToEverything<'T> (x:'T) = 42

let answerToStrings = answerToEverything<string>

answerToStrings "What is two times two?"

// Expected error
// answerToStrings (2*2)

string 5

string true

id 5

id<string> "hot dog"

// Composing Functions

let f (x:int) : int = x * x
let g (x:int) : int = x + 1

f 2

g 4

(f >> g) 2

// Expected error
// greet >> sumTo

// is3 >> ????? >> String.length

// Higher-Order Functions

pown

pown 3

pown 3 2

(+) 3 2

let add3 = (+) 3

add3 10

let add x y =
    x + y

let add x = (fun y -> x + y)

let add = fun x -> (fun y -> x + y)

let apply0 (f:int -> int) =
    f 0

let compose<'T,'U,'V> (g:'U -> 'V) (f:'T -> 'U) (x:'T) : 'V =
    g(f(x))

// Function Equality

let f = not >> not
let g = id<bool>

f(true) = g(true)

f(false) = g(false)

let f (s:string) = ("hello " + s) + "!"
let g (s:string) = "hello " + (s + "!")

let f (a:bool) = if a then id<bool> else not >> not
let g (a:bool) (b:bool) = b

fun x -> x + x
fun x -> 2 * x

// Currying

let addTuple (x,y) = x + y

let curry<'T,'U,'V> (f: ('T * 'U) -> 'V) =
    fun t -> (fun u -> f(t,u))

// Additional Practice

let rec repeatNot (n:int) (b:bool) =
    if n = 0 then
        b
    elif n < 0 then
        repeatNot -n b
    else
        not (repeatNot (n-1) b)

// repeat 1000000000 id<int>
// repeat 1000000000 ((+) 1)
// repeat 1000000000 ((*) 2)
