# Prolog<sup>2</sup>

[Prolog<sup>2</sup>](https://link.springer.com/chapter/10.1007/978-3-032-09087-4_3) is a machine learning and logic programming framework, that implements native second-order logic and SLD resolution. This is an extension of Meta-Interpretive Learning, which was first used in 
[Meta-interpretive learning of higher-order dyadic datalog: predicate invention revisited](https://link.springer.com/article/10.1007/s10994-014-5471-y)

This project aims to allow for more complex formations of second-order clauses and resolution.

# Installation

Prolog<sup>2</sup> is a Rust crate and needs Rust 1.82 or later. The package is named `prolog-squared`; the binary and the library it provides are both named `prolog2`.

```bash
# Install the prolog2 binary from crates.io
$ cargo install prolog-squared
# or from inside a clone
$ cargo install --path .
```

To use it as a library, add the package to your project and import it as `prolog2`:

```bash
$ cargo add prolog-squared
```

```rust
use prolog2::app::App;
```

# Second Order Clauses

Second order clauses are written simply by placing a variable in a predicate position

```prolog
map([],[],_).
map([H1|T1],[H2|T2],P):- P(H1,H2).
``` 

# Defining Meta-Clauses (Meta-Rules)

Meta-clauses are second order clauses which when matched against a goal have the side effect of instantiating hypothesis clauses. 
We must define which variables are existentially quantified: those that are bound to constants in a clause created from this higher-order clause.
We list them in curly braces like so: `{P,Q}`. Every other variable is universally quantified and remains a variable in the new clause.

```prolog
P(X,Y):- Q(X,Y), {P,Q}. %Identity

P(X,Y):- Q(X,Z), R(Z,Y), {P,Q,R}. %Chain

P(X,Y):- Q(X,Z), P(Z,Y), {P,Q}. %Tail Recursion
```

By default Existentially quantified variables inside the `{X,Y}` notation are constrained so they can't become the same value or unify.
This is intended to prevent unwanted recursion in meta-rules. If you want to remove this constraint EQ variables can be placed in `[]`

```prolog
P(X,Y):- Q(X,A), R(Y,B), {P,Q,R}, [A,B].
P(A,B), {P}, [A,B]. % Meta fact
```

With this notation we can create many interesting second-order/meta clauses<br>
for example, we can introduce certain constant predicate symbols either in the head or body to allow us to have greater control over the clauses that will be learnt.
We can also create meta clauses with only constant predicate symbols but existentially and universally quantified variables to denote the introduction of some constants

``` prolog
p(X,Y):- Q(X), R(Y), {Q,R}. % Meta-Clause with constant head predicate

P(X,Y):- q(X,Y), R(Y), {P,R}. % Meta-Clause with constant body predicate

p(X,Y):- q(X,Z), {Z}. %matching with this clause will create a new clause where Z is a constant
```

This can even be extended to using infix operators in meta clauses

``` prolog
P(X,Y):- X > Y, Q(Y), {P,Q}.

P(X,Y):- Z is X + Y, Q(Z), {P,Q}.
```

A predicate variable can be limited to a namespace, a named set of predicate symbols given in the config file, by writing `Q:name`.
The meta-clause is then compiled once for each member of the namespace. As with any other EQ variables, two namespaced variables inside `{}` take different members, and inside `[]` they may take the same one.

``` prolog
P(X,Y,Z):- C(Z,A), Q(X,Y), {P,Q,C:comparator,A}.
```

# Running Prolog<sup>2</sup>

```bash
#Inside the Prolog2 Repo
$ cargo run [CONFIG_FILE]
#Using the binary
$ prolog2 [CONFIG_FILE]
```

With no argument the binary reads `config.json` from the current directory. A config file is required: without one the binary exits with an error, and there is no bare REPL.

Paths inside a config file (`files`, and `pos`/`neg` when they name a file) are resolved against the directory the command is run from, not the config file's own directory. The examples in this repository are written to be run from its root.

The binary loads the default, maths, meta-predicate, list and string predicate modules. The set predicates (`SETS`) are not loaded by it; a program using the library adds them with `App::load_module`.

## Configuration Options
Configured in a JSON file (default: `config.json`):
``` json
{
    "resolution" : {
        "max_depth": 20,
        "max_clause": 4,
        "protect_inv_preds": true,
        "debug": false
    },

    "body_predicates" : ["dad/2","mum/2"],
    "examples" : {
        "pos" : ["ancestor(ken,james)", "ancestor(christine,james)"],
        "neg" : []
    },
    "files" : ["examples/ancestor/simple_family.pl"],
    "auto" : true,
    "approx_tolerance_pct" : 10
}
```
`resolution` is used by the solver, to limit the possible search size.<br>
`max_depth`: how many sub_goals deep the solver is allowed to go.<br>
`max_clause`: number of clauses that can be added to hypothesis. This also bounds predicate invention, which has no setting of its own: an invented predicate needs a clause defining it on top of the clause that calls it, so a hypothesis can hold at most `max_clause - 1` invented predicates.<br>
`protect_inv_preds`: Optional, defaults to true. A hypothesis can contain clauses with a variable predicate in the head literal. If this option is on variable predicates in the head position are prevented from unifying with existing constants, but may still unify with variable predicates in body literals from the hypothesis.
`debug`: Optional, defaults to false. With this option on each resolution step during the proof will print to console.

`examples`, `auto`, `parallel`, `namespaces`, and `approx_tolerance_pct` are all optional fields. Any other key is an error rather than being ignored, so a typo or a field name from an older version is reported instead of silently taking its default.

`namespaces` is optional and names the sets of predicate symbols used by namespaced variables in meta-clauses, for example `"namespaces" : {"comparator" : ["less_than","greater_than"]}`. A namespace must be defined here to be used in a loaded file.

`approx_tolerance_pct` sets the tolerance for the `=~=` (approximately-equal) operator. The value is an integer percentage — `10` means the two sides may differ by up to 10 % relative to the larger magnitude. Defaults to `10` if omitted. Can also be set programmatically via `App::approx_tolerance(pct)`.

If the config file includes an `examples` field, Prolog<sup>2</sup> will immediately attempt to prove the examples as a query and output any learned hypotheses. 
If `examples` is omitted, an interactive REPL is started where queries can be entered manually.

`pos` and `neg` can each be given in one of two ways: a JSON list of example strings, as above, or the path of a file of examples. An example file holds one example per line, each ended by a `.`, as in [examples/ancestor/pos.pl](examples/ancestor/pos.pl):
``` prolog
ancestor(ken,james).
ancestor(christine,james).
```
The two ways can be mixed, so the config above could instead have:
``` json
"examples" : {
    "pos" : "examples/ancestor/pos.pl",
    "neg" : []
}
```

The `auto` option makes the program iterate through all possible proofs in a query. By default this is off and after each proof the program awaits user input (Space/;: continue, Enter: stop).

`files`: a list of either directory or file paths. If a directory is found it recursively searches subdirectories and loads all files with a .pl extension

# Top Set Construction and Reduction

## Relation to Top Program Construction (TPC)

As an alternative to the standard second order SLD-Resolution hypothesis search, Prolog<sup>2</sup> can learn by constructing and then reducing a **top set**, generalising from every positive example in parallel. The method is partially based on TPC. TPC constructs the Top program — the set of clauses in all correct hypotheses — directly in polynomial time, then reduces it to remove redundant clauses using Plotkin's program reduction algorithm. This approach is based on the work of [Patsantzis and Muggleton (2021)](https://link.springer.com/article/10.1007/s10994-020-05945-w).

The TPC has three stages: **Generalise** generalise from each positive example in to collect all constructible clauses, **Specialise** removes any clause that entails a negative example, and **Reduce** applies Plotkin's reduction to eliminate redundant clauses while preferring general patterns over specific ones. The pipeline below follows the same shape with sub-hypotheses in place of clauses. A sub-hypothesis is the set of clauses one proof of a positive example learns. The **top set** (short for top sub-hypothesis set) is every sub-hypothesis that proves a positive example without entailing more negatives than allowed: it is to sub-hypotheses what the Top program is to clauses. Unlike the clauses of a Top program, the sub-hypotheses of a top set cannot simply be taken together, so the top set is reduced by a search for groups of them that cover the positives, with a final check of each group by proof.

## Top set construction

### Generalise

Top set construction starts with a **Generalise** step. Running in parallel, each positive example starts a Prolog<sup>2</sup> query. Each query is exhaustively searched to find all proofs (and learnt hypotheses) for that example. These proofs are collected and sent to the next step as each thread produces them.

### Predicate Definition Table

Each sub-hypothesis produced by generalisation threads may contain invented predicates, left as unbound vars. variable predicate clauses are extracted from incoming sub-hypotheses, grouped by the variable in the head, into an *ungrounded* **Predicate Definition**. In the case of mutually recursive predicates these are grouped together into a single **Predicate Definition** describing two (or more) predicates. These are then sorted by dependency, so that predicates appearing in the body literals of another definition are unified against the table first.

Once **Predicate Definitions** are extracted and ordered they are inserted to the table. If a definition can unify with another in the table no new definition is inserted but variables shared by other incoming definitions are grounded through the unification. If the definition can not unify with any in the table a new constant `pred_$n$` is coined for each head predicate in the definition, and this *grounded* **Predicate Definition** is added to the table.

At the end of this process all predicate symbols are grounded and the sub-hypothesis (now only containing the top level clauses) is described by a unified global set of invented predicate symbols, allowing for easy deduplication, a reduced memory usage for sub-hypotheses sharing **Predicate Definitions**.

### Profiling

Each sub-hypothesis is then tested against the examples, in parallel. Every positive and negative example is queried against the sub-hypothesis and background knowledge to build a **Hypothesis Profile**, recording which positives and which negatives it entails, along with its size. The steps that follow work on these profiles.

### Specialise

In place of the **Specialisation** step of TPC, sub-hypotheses that entail more than `neg_noise` negatives are filtered out. With the default of `0` this leaves only the sub-hypotheses that entail no negative. The sub-hypotheses left are the top set.

If the top set leaves a positive example that none of its sub-hypotheses entails, that positive cannot be covered within the bound. Unless `pos_noise` allows it to be left uncovered, the run stops with a **Noise Report** on the positives at fault.

## Top set reduction

### Search

A single sub-hypothesis only has to prove the example it was generalised from, so a complete hypothesis is usually the union of several. The top set is searched for valid coverage groups: groups of sub-hypotheses that between them entail every positive and at most `neg_noise` negatives.

The search is a greedy algorithm with backtracking. Each candidate for the next member of a group is scored by the share of the positives still to cover that it adds, minus the share of the remaining negative bound that it spends. The search is started from several of the best first choices, so that the groups found are not all variations on one.

### Pool

The groups found by the search form a pool of candidate hypotheses. Each group is turned into a hypothesis, the union of its clauses and the **Predicate Definitions** they depend on, and reduced with Plotkin's reduction if `reduce` is set. Each hypothesis is then tested against the examples directly, since a group can entail more together than its members do apart. The hypotheses that hold up are ranked by fewest negatives entailed and then by size, and the best `hypothesis_count` are returned.

## Usage

To learn this way, add a `"parallel"` block to your config file. Its presence is what selects it over a direct query, so there is no separate on/off flag; an empty block `"parallel": {}` runs it with every option at its default. The block takes five optional fields:<br>

`reduce`: run Plotkin's program reduction over each hypothesis before it is ranked and returned. Off by default, which is useful for profiling or for inspecting the hypotheses as the top set gives them.<br>
`tie_break_by_literals`: when two sub hypotheses or two hypotheses tie on clause count, prefer the one with fewer body literals. Off by default. A tiebreaker only — it never outranks clause count.<br>
`hypothesis_count`: how many hypotheses to return, best first. Defaults to `5`. Fewer are returned when fewer are found.<br>
`neg_noise`: how many negative examples a hypothesis may entail. Defaults to `0`.<br>
`pos_noise`: how many positive examples may be left uncovered. Defaults to `0`.

Learning this way needs every example to be ground and `max_clause` to be at most `16`; otherwise the run stops with an error.

The hypotheses returned are those entailing the fewest negatives, so raising `neg_noise` does not make a noisy hypothesis preferred to one entailing no negative. Each hypothesis is printed with the negatives it entails, if any.

When a positive example can only be entailed by going over `neg_noise`, it is left uncovered if `pos_noise` allows, and the output notes which. Otherwise the run stops with a noise report on each such positive: the negatives it comes with, example hypotheses that entail it, and how they compare with the hypotheses within the bound. The report is printed and also written to `noise_report_<time stamp>.md` in the working directory.

``` json
{
    "resolution" : {
        "max_depth": 5,
        "max_clause": 2
    },
    "body_predicates" : [
        "short/1",
        "closed/1",
        "long/1",
        "open_car/1",
        "has_car/2"
    ],
    "examples" : {
        "pos" : ["e(east1)", "e(east2)", "e(east3)", "e(east4)", "e(east5)"],
        "neg" : ["e(west6)", "e(west7)", "e(west8)", "e(west9)", "e(west10)"]
    },
    "parallel" : {
        "reduce" : true
    },
    "files" : ["examples/trains/trains.pl"]
}
```

Running this on Michalski's trains problem returns, as its best hypothesis:

```
=== Hypothesis 0 (1 clauses) ===
e(A):-has_car(A,B),closed(B),short(B).
```

The number in an invented predicate's name, and the order of the body literals, can differ from run to run.

# Step by Step Demonstration of New Clause Generation

1. First, we define a higher-order clause in our program
        `P(X,Y):-Q(X,Y), {P,Q}.`
2. Next, the prover reaches some goal that can match with the higher-order clause
        `p(a,b)`
3. This creates the binding 
        `{P/p, X/a, Y/b}`
4. From this binding a new goal is generated, Q becomes an unbound variable
        `_100(a,b)`
5. Then, as this is a higher order clause, a new 1st order clause is created from the binding. The existentially quantified variables P and Q take their bindings, while the universally quantified variables X and Y are not bound to a and b and remain variables<br>
`p(X,Y):- _100(X,Y)`
6. Finally as the new clause has an unbound variable we add a constraint to our unification rules saying that _100 can not be bound to the value p

# Example usage

## Family relations

first, we lay out our background knowledge.<br>
What would have been called meta-rules is now better described as second-order clauses, where {P,Q} denotes that P and Q are variables which are existentially quantified, meaning they will become constants in new clauses derived from these meta rules. 

``` prolog

mum(tami,james).
mum(tami,luke).
mum(christine,tami).
dad(ken,adam).
dad(adam,james).
dad(ken,saul).
dad(ken,kelly).
dad(adam,luke).

P(X,Y):-Q(X,Y), {P,Q}.
P(X,Y):-Q(X,Z),P(Z,Y), {P,Q}. % Tail Recursion
```

We must then define our learning parameters in a config file

``` json
{
    "resolution" : {
        "max_depth": 10,
        "max_clause": 4,
        "debug": false
    },
    "body_predicates" : [
        "dad/2",
        "mum/2"
    ],
    "examples" : {
        "pos" : ["ancestor(ken,james)", "ancestor(christine,james)"],
        "neg" : []
    },
    "files" : ["examples/ancestor/family.pl"]
}
```

Then we can execute the binary with an argument for the path of the config file

```
$ prolog2 examples/ancestor/config.json
TRUE
ancestor(A,B):-dad(A,C),ancestor(C,B).
ancestor(A,B):-dad(A,B).
ancestor(A,B):-mum(A,C),ancestor(C,B).
ancestor(A,B):-mum(A,B).

TRUE
ancestor(A,B):-pred_1(A,C),ancestor(C,B).
pred_1(A,B):-dad(A,B).
ancestor(A,B):-pred_1(A,B).
pred_1(A,B):-mum(A,B).

TRUE
ancestor(A,B):-pred_1(A,C),ancestor(C,B).
pred_1(A,B):-ancestor(A,B).
ancestor(A,B):-dad(A,B).
ancestor(A,B):-mum(A,B).

TRUE
ancestor(A,B):-pred_1(A,B).
pred_1(A,B):-ancestor(A,C),pred_1(C,B).
pred_1(A,B):-dad(A,B).
pred_1(A,B):-mum(A,B).

FALSE
```

After each `TRUE` the program waits for a key: Space or `;` looks for another proof, Enter stops.

## Map

``` prolog
map([],[], X).

map([H1|T1], [H2|T2], P):-
    P(H1,H2),
    map(T1, T2, P).

double(X,Y):-
    Y is X + X.
```

``` json
{
    "resolution" : {
        "max_depth": 5,
        "max_clause": 0,
        "debug": false
    },
    "body_predicates" : [
        "double/2"
    ],
    "files" : ["examples/map/map.pl"]
}
```

With no `examples` in the config, the interactive REPL starts:

```
$ prolog2 examples/map/config.json
?- map([1,2],[2,4],double).
TRUE
FALSE
?- map([1,2],[2,4],X).
TRUE
X = double
FALSE
?- 
```

# Examples
- [ancestor](examples/ancestor/README.md)
- [parity](examples/parity/README.md)
- [map](examples/map/README.md)
- [odd_even](examples/odd_even/README.md)
- [robots](examples/robots/README.md)
- [trains](examples/trains/README.md)

# Licence

Prolog<sup>2</sup> is released under the [PolyForm Noncommercial License 1.0.0](LICENSE). It may be used, modified and shared for noncommercial purposes, such as research, teaching and personal projects; commercial use is not covered by this licence.
