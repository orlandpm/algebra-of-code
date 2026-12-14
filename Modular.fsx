let private requirePositiveModulus m =
    if m <= 0 then invalidArg "m" "The modulus must be positive."

let equal m a b =
    requirePositiveModulus m
    (a - b) % m = 0

let resultMod m x =
    requirePositiveModulus m
    let remainder = x % m
    if remainder >= 0 then
        remainder
    else
        m + remainder

let add m a b =
    resultMod m (a + b)

let subtract m a b =
    resultMod m (a - b)

let multiply m a b =
    resultMod m (a * b)
