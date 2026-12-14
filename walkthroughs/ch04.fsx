// Chapter 4: Strongly Typed Math

// Natural Numbers from Scratch

type Natural =
    | Z
    | S of Natural

S(S(S(S(S(S(S(S(S(S(S(S(S(Z)))))))))))))

let rec fromInt (i:int) =
    if i > 0 then
        S(fromInt (i-1))
    else
        Z

// Defining Arithmetic

let rec add (m:Natural) (n:Natural) =
    match m with
    | Z -> n
    | S(k) -> S(add k n)

// toInt(add (fromInt 40) (fromInt 50)) // returns 90

let rec multiply (m:Natural) (n:Natural) =
    match m with
    | Z -> Z
    | S(k) -> add n (multiply k n)

// power (S(S(S(Z)))) (S(S(Z)))

let rec trySubtract (m:Natural) (n:Natural) : Natural option =
    match m,n with
    | Z,_ -> Some(n)
    | S(k), Z -> None
    | S(k), S(l) -> trySubtract k l

trySubtract (S(Z)) (S(S(Z)))

trySubtract (S(S(Z))) (S(Z))

// Integers

module Natural =
    let add = add
    let rec toInt = function Z -> 0 | S n -> 1 + toInt n

type Integer =
    | Positive of Natural
    | NegativeS of Natural

let negate (x:Integer) : Integer =
    match x with
    | Positive Z -> Positive Z
    | Positive(S(n)) -> NegativeS(n)
    | NegativeS(n) -> Positive(S(n))

let toInt (x:Integer) : int =
    match x with
    | Positive n -> Natural.toInt n
    | NegativeS n -> - (Natural.toInt (S(n)))

let rec subtractNat (m:Natural) (n:Natural) : Integer =
    match m,n with
    | Z,_ -> Positive(n)
    | S(k), Z -> NegativeS(k)
    | S(k), S(l) -> subtractNat k l

let rec add (x:Integer) (y:Integer) =
    match x, y with
    | Positive m, Positive n -> Positive(Natural.add m n)
    | Positive m, NegativeS(n) -> subtractNat (S(n)) m
    | NegativeS m, Positive(n) -> subtractNat (S(m)) n
    | NegativeS m, NegativeS(n) -> NegativeS(S(Natural.add m n))

// x = add (Positive Z) x

// Rational Numbers

type Rational =
    {
        Numerator : bigint
        Denominator : bigint
    }

{ Numerator = 10I; Denominator = 5I }

let equal (q:Rational) (r:Rational) =
    q.Numerator * r.Denominator = r.Numerator * q.Denominator

let reduce (q:Rational) =
    let sign = if q.Denominator < 0I then -1I else 1I
    let gcd = bigint.GreatestCommonDivisor(q.Numerator, q.Denominator)
    {
        Numerator = sign * q.Numerator / gcd
        Denominator = sign * q.Denominator / gcd
    }

let multiply (q:Rational) (r:Rational) =
    {
        Numerator = q.Numerator * r.Numerator
        Denominator = q.Denominator * r.Denominator
    }
    |> reduce

// Irrational and Real Numbers

type Real = Rational -> bool

// Additional Practice

type IntPS =
| Z
| S of IntPS
| P of IntPS
