# Ancestor

This is a classic MIL example which aims to demostrate the power of predicate invention and recursion.
The goal is to find a definition of an ancestor using tail recursion and an invented parent predicate

## Background Knowledge

<!-- embed-start: family.pl -->
```prolog
mum(tami,james).
mum(tami,luke).
mum(lil,adam).
mum(lil,kelly).
mum(lil,saul).
mum(christine,tami).
dad(jim,ken).
dad(ken,adam).
dad(adam,james).
dad(ken,saul).
dad(ken,kelly).
dad(chris,tami).
dad(adam,luke).

P(X,Y):-Q(X,Y), {P,Q}.
P(X,Y):-Q(X,Z),P(Z,Y), {P,Q}. % Tail Recursion
```
<!-- embed-end: family.pl -->

## Configuration

<!-- embed-start: config.json -->
```json
{
    "resolution": {
        "max_depth": 10,
        "max_clause": 4,
        "debug": false
    },
    "body_predicates": [
        "dad/2",
        "mum/2"
    ],
    "examples": {
        "pos": [
            "ancestor(ken,james)",
            "ancestor(christine,james)"
        ],
        "neg": []
    },
    "files": [
        "examples/ancestor/family.pl"
    ]
}
```
<!-- embed-end: config.json -->

## Expected Hypotheses

**Hypothesis 1**
```prolog
ancestor(A,B):-dad(A,C),ancestor(C,B).
ancestor(A,B):-dad(A,B).
ancestor(A,B):-mum(A,C),ancestor(C,B).
ancestor(A,B):-mum(A,B).
```

**Hypothesis 2** *(with invented predicate)*
```prolog
ancestor(A,B):-pred_1(A,C),ancestor(C,B).
ancestor(A,B):-pred_1(A,B).
pred_1(A,B):-dad(A,B).
pred_1(A,B):-mum(A,B).
```