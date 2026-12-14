type Natural =
    | Z
    | S of Natural

module Natural =
    let rec fromInt (i:int) =
        if i > 0 then
            S(fromInt (i-1))
        else
            Z

    let rec toInt (n:Natural) : int =
        match n with
        | Z -> 0
        | S m -> 1 + toInt m

    let rec add (m:Natural) (n:Natural) =
        match m with
        | Z -> n
        | S(k) -> S(add k n)

    let rec multiply (m:Natural) (n:Natural) =
        match m with
        | Z -> Z
        | S(k) -> add n (multiply k n)

    let rec trySubtract (m:Natural) (n:Natural) : Natural option =
        match m,n with
        | Z,_ -> Some(n)
        | S(k), Z -> None
        | S(k), S(l) -> trySubtract k l

type Integer =
    | Positive of Natural
    | NegativeS of Natural

module Integer =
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

type Rational =
    {
        Numerator : bigint
        Denominator : bigint
    }

module Rational =
    let equal (q:Rational) (r:Rational) =
        q.Numerator * r.Denominator = r.Numerator * q.Denominator

    let reduce (q:Rational) =
        if q.Denominator = 0I then
            invalidArg "q" "A rational number cannot have denominator zero."
        let sign = if q.Denominator < 0I then -1I else 1I
        let gcd = bigint.GreatestCommonDivisor(abs q.Numerator, abs q.Denominator)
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
