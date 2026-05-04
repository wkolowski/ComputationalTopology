


# Computational topology

# 0. Summary



Computational topology starts from `Sierpiński := Partial Unit`: an open observation of a space `A` is a semidecision procedure `Open A := A -> Sierpiński`, so finite observations generate basic opens, and general opens are semidecidable unions implemented by fair dovetailing. Standard type formers then acquire topological meanings: sums split observations by tags, products generate rectangles, function spaces are controlled by finite evaluation observations when a continuity/modulus principle is available, subspaces restrict observations, and quotients keep exactly the observations invariant under the equivalence relation.

Exact computational data such as `Nat`, `Bool`, and `ℚ` is discrete.

Approximation spaces such as `Real`, `CoNat`, `Cantor`, `Baire`, `Stream A`, and `CoList A` are governed by finite positive information; erased logical promises such as `EuclideanQ` differ sharply from exact codes; and dense quotients can destroy all finite observations and become indiscrete.

Classical notions become computational principles: connected means all boolean observations are constant, T0 means Sierpiński observations recover equality, T1 means specialization is equality, Hausdorff means disequality is semidecidable, compact means semidecidable universal quantification, overt means semidecidable existential quantification, and countable density means countably many probes witness all positive observations.


Slogans:
- open sets are semidecidable predicates
- closed sets are co-semidecidable predicates
- opens can be confirmed with finite information, closeds can be refuted with finite information
- compact spaces have semidecidable universal quantification
- overt spaces have semidecidable existential quantification
- a space is connected when all functions into `Bool` are constant
- a space is indiscrete when all functions into `Sierpiński` are constant
- T0 = points indistinguishable by Sierpiński are equal
- T1 = specialization preorder is equality
- Hausdorff (for h-sets) = disequality is semidecidable
- dense = every observation is witnessed by approximants

# 1. Basics

## `Partial A`

`Partial A` is the type of computations that may either diverge or eventually return an `A`.

```text
Partial : Type -> Type
bot  : Partial A        -- nonterminating computation
pure : A -> Partial A   -- terminating computation
```

We assume equality of partial values is logical/observational, not syntactic timing equality:

```text
x = y
<->
(x = bot /\ y = bot)
\/
exists a : A, x = pure a /\ y = pure a
```

So `Partial A` has no observable “number of steps.” If a delay monad had `later`, then quotienting by finite delays would produce this kind of `Partial A`; but in the current setting `Partial A` is already the quotient-like object.

## `race`

A fair race runs two partial computations in parallel by dovetailing their steps.

```text
race : Partial A -> Partial B -> Partial (A + B)
```

Operationally:

- run one step of the left computation;
- run one step of the right computation;
- repeat fairly;
- if the left computation returns `a`, return `pure (inl a)`;
- if the right computation returns `b`, return `pure (inr b)`;
- if neither ever returns, diverge.

For general `A` and `B`, if both computations terminate, the result may depend on the chosen deterministic tie convention. A left-biased convention gives equations like:

```text
race (pure a) y = pure (inl a)
race bot (pure b) = pure (inr b)
race bot bot = bot
```

The special case used for opens is cleaner, because `Sierpiński` forgets which side won. Define:

```text
raceS : Sierpiński -> Sierpiński -> Sierpiński
```

with equations:

```text
raceS (pure tt) u = pure tt
raceS u (pure tt) = pure tt
raceS bot bot = bot
```

So `raceS u v` terminates exactly when at least one of `u` or `v` terminates.

For a countable family:

```text
u : Nat -> Sierpiński
```

countable dovetailing means:

- start running `u 0`, `u 1`, `u 2`, ... in an interleaved fair schedule;
- at stage `k`, give one more step to all computations `u 0` through `u k`;
- return `pure tt` as soon as any `u n` returns;
- diverge if none of them ever returns.

This gives:

```text
dovetail u = pure tt <-> exists n : Nat, u n = pure tt
```

## Sierpiński space

```text
Sierpiński := Partial Unit
```

So it has two observable behaviours:

```text
bot       -- false / not yet / divergence
pure tt   -- true / observed / termination
```

Crucial asymmetry:

- `pure tt` is positively observable;
- `bot` is not positively observable.

This is why `Sierpiński` is not `Bool`.

## Opens

Define:

```text
Open A := A -> Sierpiński
```

Membership is logical:

```text
a ∈ u  :=  u a = pure tt
a ∉ u  :=  not (u a = pure tt)
```

Important: `a ∉ u` is logical negation, not something you can compute by complementing `Sierpiński`.

The always-open and never-open predicates are:

```text
Top : Open A
Top a := pure tt

Bot : Open A
Bot a := bot
```

Finite intersection is sequential conjunction:

```text
u ∩ v : Open A
(u ∩ v) a :=
  bind (u a) (fun _ => v a)
```

So:

```text
a ∈ u ∩ v <-> a ∈ u /\ a ∈ v
```

Binary union is fair disjunction:

```text
u ∪ v : Open A
(u ∪ v) a := raceS (u a) (v a)
```

So:

```text
a ∈ u ∪ v <-> a ∈ u \/ a ∈ v
```

For a countable family of opens:

```text
u : Nat -> Open A
```

the semidecidable union is:

```text
⋃ u : Open A
(⋃ u) a := dovetail (fun n => u n a)
```

with specification:

```text
a ∈ ⋃ u <-> exists n : Nat, a ∈ u n
```

More generally, a semidecidable union of basic observations means that we have:

```text
basis : Code -> Open A
accept : Code -> Sierpiński
```

where `Code` is usually countable/enumerable, and define:

```text
a ∈ union
<->
exists c : Code,
  accept c = pure tt /\ a ∈ basis c
```

Operationally, we dovetail over all codes `c`, run `accept c`, and whenever it terminates we also run/check `basis c a`. The union terminates exactly when some accepted basic observation sees `a`.

Closed predicates are “semidecidable the other way”:

```text
P : A -> Prop
P is closed
:=
fun a => not (P a) is open/semidecidable
```

So open means positive evidence; closed means refutation has positive evidence.

---

# 2. Subbasis, basis, opens

The general computational pattern is:

- **Subbasic observations** are the primitive finite observations for a space.
- **Basic observations** are finite intersections of subbasic observations.
- **Opens** are semidecidable unions of basic observations.

There are two presentations to keep separate.

## Opaque-semidecision presentation

Here we simply define:

```text
Open A := A -> Sierpiński
```

Then an open is an arbitrary semidecision procedure. Even if meta-theoretically every terminating run only uses finite information, you may not be able to extract the finite prefix/modulus inside the theory.

This distinction matters for compactness, overtness, countable density, and function-space arguments.

## Basis-coded presentation

Here opens are represented explicitly as semidecidable unions of basis elements. For example, for `Stream Bool`:

- a basic observation is a finite prefix;
- an open is a semidecidable set of finite prefixes;
- this representation gives you prefix witnesses directly.

The opaque presentation is simpler and intrinsic. The basis-coded presentation is more operational and often needed for proofs that require explicit finite evidence.

---

# 3. Important spaces and their topology

## `Bool`

```text
Bool : Type
```

- Subbasic observations: equality to `true` and equality to `false`.
- Finite intersections: either `Bot`, equality to `true`, equality to `false`, or `Top`.
- Semidecidable unions: since the space is finite, all subsets are decidable/open.

## `Nat`

```text
Nat : Type
```

- Subbasic observations: equality to a numeral, `n = k`.
- Finite intersections: empty or a singleton equality observation.
- Semidecidable unions: semidecidable subsets of `Nat`, obtained by dovetailing singleton tests.

## `CoNat`

```text
CoNat : Type
```

Think of:

```text
0, 1, 2, ..., ω
```

where `ω` is the infinite conatural.

- Subbasic observations: finite point observations `x = n`, and lower-bound observations `x ≥ n`, meaning that the conatural survives at least `n` predecessor steps.
- Finite intersections: collapse to empty, a finite singleton, or a stronger lower-bound/tail observation.
- Semidecidable unions: arbitrary semidecidable unions of finite point observations and tail observations. Neighborhoods of `ω` contain all sufficiently large finite naturals.

## Cantor space

Primary definition:

```text
Cantor := Nat -> Bool
```

Secondary presentation:

```text
Cantor := Stream Bool
```

- Subbasic observations: coordinate tests `f n = b` where `n : Nat` and `b : Bool`.
- Finite intersections: finite partial maps `Nat ⇀ Bool`, i.e. finite signed coordinate information.
- Semidecidable unions: semidecidable unions of finite Boolean cylinders.

## Baire space

Primary definition:

```text
Baire := Nat -> Nat
```

Secondary presentation:

```text
Baire := Stream Nat
```

- Subbasic observations: coordinate tests `f n = k` where `n k : Nat`.
- Finite intersections: finite partial maps `Nat ⇀ Nat`.
- Semidecidable unions: semidecidable unions of finite coordinate observations.

## Enumerable subsets of naturals

```text
EnumerableNat := Nat -> Sierpiński
```

A point `f : EnumerableNat` can be seen as the semidecidable subset:

```text
A_f := { n : Nat | f n = pure tt }
```

- Subbasic observations: positive membership tests, `f n` terminates.
- Finite intersections: finite positive requirements `F ⊆ A_f`, where `F : FinSet Nat`.
- Semidecidable unions: semidecidable unions of finite positive requirements. Unlike `Cantor`, there are no negative coordinate observations such as “`f n` diverges.”

So:

```text
Nat -> Bool
```

has finite positive and negative information, while:

```text
Nat -> Sierpiński
```

has finite positive information only.

## Rationals

```text
ℚ : Type
```

The rationals are exact computational data with decidable equality.

- Subbasic observations: equality to a rational, `x = q`.
- Finite intersections: empty or a singleton equality observation.
- Semidecidable unions: semidecidable subsets of `ℚ`, as for any countable exact discrete type.

## Euclidean rationals

```text
EuclideanQ := { x : Real | Rational x }
```

Here the rationality proof is logical/erased. We cannot recover the exact rational code from `x : Real` plus erased proof of rationality.

- Subbasic observations: inherited real observations `q < x` and `x < q`, with `q : ℚ`.
- Finite intersections: rational intervals restricted to `EuclideanQ`.
- Semidecidable unions: semidecidable unions of rational intervals restricted to `EuclideanQ`.

This is the key contrast:

```text
ℚ
```

has exact rational code and is discrete, while:

```text
EuclideanQ
```

has only real approximation data and inherits the Euclidean topology.

## Reals

```text
Real : Type
```

Represent reals by Cauchy/rational names plus convergence structure, then quotient by same limit. Before quotienting, rational sequences have Baire-like finite-prefix observations. After quotienting, only observations invariant under same real survive.

- Subbasic observations: rational comparisons `q < x` and `x < q`, with `q : ℚ`.
- Finite intersections: rational open intervals `a < x < b`.
- Semidecidable unions: semidecidable unions of rational intervals.

Closed or co-open predicates include:

```text
x = q
x ∈ [a,b]
x ≤ q
q ≤ x
```

These are not generally open, but their complements are open.

## Closed interval

```text
[0; 1] := { x : Real | 0 ≤ x /\ x ≤ 1 }
```

This is a subspace of `Real`.

- Subbasic observations: restrictions of real comparisons to `[0; 1]`, for example `[0,b)` and `(a,1]` internally.
- Finite intersections: relative intervals such as `[0,b)`, `(a,b)`, `(a,1]`, and `[0;1]`.
- Semidecidable unions: semidecidable unions of relative rational intervals.

Endpoint neighborhoods look half-open internally, but they are open in the subspace topology.

## Topological circle

```text
TopologicalCircle :=
  [0; 1] /
  fun x y => x = y \/ (x = 0 /\ y = 1) \/ (x = 1 /\ y = 0)
```

Observations are saturated observations on `[0; 1]`, meaning they must satisfy:

```text
u 0 = u 1
```

- Subbasic/basic observations: rational open arcs.
- Finite intersections: empty, an open arc, or a finite union of arcs; these can be refined again to arcs.
- Semidecidable unions: semidecidable unions of rational arcs.

On `[0; 1]`, arcs come in two convenient forms:

```text
ordinary arc:     (a,b)
wrap-around arc:  [0,b) ∪ (a,1]
```

with `0 < b < a < 1` for the wrap-around case.

## Homotopical circle

```text
HomotopicalCircle : Type
base : HomotopicalCircle
loop : base = base
```

This is the HIT circle.

- Subbasic observations: no nontrivial Sierpiński observations, assuming `Sierpiński` is set-like.
- Finite intersections: still trivial/constant.
- Semidecidable unions: still constant, either `Bot` or `Top`.

So the observational topology of `HomotopicalCircle` is indiscrete. It captures homotopy shape, not ordinary point-set circle topology.

## Propositions and universes

```text
Prop : Type
Type : Type
```

Assuming proof/type contents cannot be computationally inspected:

- Subbasic observations: no nontrivial observations into `Sierpiński`.
- Finite intersections: still trivial/constant.
- Semidecidable unions: still constant, either `Bot` or `Top`.

Predicates and relations such as:

```text
A -> Prop
A -> B -> Prop
```

inherit the same “logical data is not observable” flavour.

---

# 4. Basic constructions

## Sums

For coproducts:

```text
A + B -> Sierpiński
≃
(A -> Sierpiński) * (B -> Sierpiński)
```

An observation of `A + B` is a pair of observations: one for the left case and one for the right case.

So an open of `A + B` is:

```text
(u : Open A, v : Open B)
```

with:

```text
inl a ∈ (u,v)  <->  a ∈ u
inr b ∈ (u,v)  <->  b ∈ v
```

The tag is observable:

```text
isLeft : A + B -> Sierpiński
isLeft (inl a) = pure tt
isLeft (inr b) = bot
```

So if both `A` and `B` are inhabited, `A + B` has a visible Boolean split.

## Products

For products, opens are generated by rectangles:

```text
u × v
```

where:

```text
u : Open A
v : Open B
```

with:

```text
(a,b) ∈ u × v <-> a ∈ u /\ b ∈ v
```

The pattern is:

- Subbasic observations: observe the `A`-component only, or the `B`-component only.
- Basic observations: observe finite information about `A` and finite information about `B` simultaneously.
- Opens: semidecidable unions of rectangles.

Do not confuse a union of rectangles with one rectangle made from unions:

```text
⋃ over i of u_i × v_i
≠
(⋃ over i of u_i) × (⋃ over i of v_i)
```

## Function spaces

For:

```text
A -> B
```

the intuitive observations are finite evaluation observations:

```text
choose a : A
observe f a : B
```

If `B` has subbasic observations, then `A -> B` has subbasic observations:

```text
f ↦ observation of f a
```

For many arguments about connectedness/Hausdorffness of function spaces, one needs a finite-dependence principle:

```text
a terminating observation of f : A -> B
uses only finitely many values f a
```

This is not automatically available in the opaque `Open A := A -> Sierpiński` presentation unless the theory gives such a continuity/modulus theorem.

## Lists

```text
List A : Type
```

For arbitrary `A`, `List A` behaves like:

```text
1 + A + A * A + A * A * A + ...
```

A good description of observations is finite list patterns:

```text
*
[]
u :: pattern
```

where:

```text
u : Open A
```

Examples:

- `*` means any list.
- `[]` means exactly the empty list.
- `u :: *` means a nonempty list whose head satisfies `u`.
- `u :: v :: []` means exactly length two, first element satisfies `u`, second element satisfies `v`.

General opens are semidecidable unions of finite patterns.

If `A` is discrete, then `List A` is discrete, because finite lists can be compared structurally.

## Streams

```text
Stream A : Type
```

For `Stream A`, observations are finite-prefix observations, but the element slots contain opens of `A`.

- Subbasic observations: observe a position of the stream using some `u : Open A`.
- Finite intersections: observe finitely many positions, or equivalently a finite prefix pattern when observations are sequential.
- Semidecidable unions: semidecidable unions of finite stream patterns.

Special cases:

- `Stream Bool` is the secondary presentation of `Cantor`.
- `Stream Nat` is the secondary presentation of `Baire`.

## Colists

```text
CoList A : Type
```

A coinductive possibly infinite list can be presented as:

```text
CoInductive CoList A :=
{
  uncons : Option (A * CoList A)
}
```

There is a visible top-level distinction:

```text
empty
cons
```

So observations include:

- `is empty`;
- `is cons with head satisfying u and tail satisfying pattern`;
- finite prefix patterns;
- exact finite endpoint observations, when the endpoint is reached.

For discrete `A`, finite colists/lists are observable as exact finite endpoints. Infinite colists are observed through finite prefixes.

`List A` is dense in `CoList A` in the ordinary finite-approximation sense, assuming finite prefix observations can be extended by finite lists.

## Subspaces

A subspace:

```text
{ a : A | P a }
```

inherits observations by restriction. Given:

```text
u : Open A
```

we get:

```text
fun x => u x.value
```

on the subspace.

You do not need to semidecide `P a` in order to observe the subspace; the input already lives in the subspace.

This is why closed subspaces need not become indiscrete. A closed interval, for example, inherits the ordinary interval topology.

## Quotients

For a quotient:

```text
A / R
```

observations on the quotient correspond to observations on `A` that are constant on equivalence classes:

```text
u : Open A
```

such that:

```text
forall a b : A,
  R a b -> u a = u b
```

So:

```text
Open (A / R)
≃
{ u : Open A | forall a b, R a b -> u a = u b }
```

These are saturated observations.

The important lesson is that quotient topology is not obtained by merely deleting incompatible subbasic observations.

Example:

```text
Nat / fun m n => m mod 2 = n mod 2
```

Singleton observations `{0}`, `{1}`, `{2}`, ... are not compatible with the quotient. But parity observations survive:

```text
even
odd
```

They are infinite saturated unions of singleton observations.

Quotients kill representation-level observations and keep only invariant observations.

For reals:

```text
Cauchy names / same limit
```

kills observations like “the first approximation is `7`” and preserves observations like:

```text
q < x
x < q
```

For circles:

```text
[0;1] / fun x y => x = y \/ (x = 0 /\ y = 1) \/ (x = 1 /\ y = 0)
```

forces observations to agree at endpoints, creating wrap-around arcs.

For dense quotients such as:

```text
Stream Bool / eventual equality
```

every finite observation can be faked inside an equivalence class, so the quotient becomes indiscrete.

---

# 5. Main topological notions

## Discrete

```text
Discrete A :=
  forall a b : A, Decidable (a = b)
```

Equivalent intuition: every singleton is open.

Examples:

- `Empty`
- `Unit`
- `Bool`
- `Nat`
- `ℚ`

Preservation:

- `Discrete A -> Discrete B -> Discrete (A + B)`
- `Discrete A -> Discrete B -> Discrete (A * B)`
- `Discrete A -> Discrete (List A)`
- finitary W-types over discrete data are discrete

Nonexamples:

- `CoNat`
- `Stream Bool`
- `Baire`
- `Real`
- `EuclideanQ`

Non-preservation:

- quotients do not generally preserve discreteness;
- subspaces with erased representation data do not generally preserve discreteness;
- function spaces over infinite non-searchable domains do not generally preserve discreteness.

## Indiscrete

```text
Indiscrete A :=
  forall u : Open A,
  forall a b : A,
    u a = u b
```

No nontrivial semidecidable observations.

Examples:

- `Empty`
- `Unit`
- subsingletons
- `Prop`, if proof-erased
- `Type`, if type codes cannot be inspected
- `HomotopicalCircle`, observationally
- `Stream Bool / eventual equality`
- `Baire / finite modification`

Preservation:

- `Indiscrete A -> Indiscrete B -> Indiscrete (A * B)`
- quotients of indiscrete spaces are indiscrete
- subspaces with inherited subspace topology of an indiscrete space are indiscrete
- function spaces into an indiscrete codomain are expected to be indiscrete, assuming no code inspection / extensional observation

Nonexamples:

- `Bool`
- `Nat`
- `ℚ`
- `Sierpiński`
- `Partial Bool`
- `Real`

Non-preservation:

- sums of two inhabited indiscrete spaces are not indiscrete;
- `Partial A` is usually not indiscrete, because definedness is observable.

## Connected

```text
Connected A :=
  forall p : A -> Bool,
  forall a b : A,
    p a = p b
```

No nontrivial decidable/Boolean cut.

Examples:

- `Empty`
- `Unit`
- `Sierpiński`
- `Partial Bool`
- `EnumerableNat`
- `Real`
- `TopologicalCircle`
- `HomotopicalCircle`
- `Prop`, if proof-erased

Preservation:

- `Connected A -> Connected B -> Connected (A * B)`
- `Connected A -> Connected (A / R)`, assuming the quotient map is surjective
- `Connected B -> Connected (A -> B)`, assuming finite-dependence/continuity principles for Boolean observations
- `Connected A -> Connected (Stream A)`, assuming finite-prefix-dependence of Boolean observations

Nonexamples:

- `Bool`
- `Nat`
- `ℚ`
- `List A`, if `A` is inhabited and discrete
- `CoList A`, if `A` is inhabited, because empty versus cons is observable
- `Cantor`
- `Baire`

Non-preservation:

- `Connected A -> Connected B -> Connected (A + B)` fails if both `A` and `B` are inhabited;
- subspaces do not generally preserve connectedness.

## Totally separated

Boolean observations separate points:

```text
TotallySeparated A :=
  forall a b : A,
    (forall p : A -> Bool, p a = p b) -> a = b
```

Examples:

- `Bool`
- `Nat`
- `ℚ`
- `Cantor`
- `Baire`
- `CoNat`

Preservation:

- `TotallySeparated A -> TotallySeparated B -> TotallySeparated (A + B)`
- `TotallySeparated A -> TotallySeparated B -> TotallySeparated (A * B)`

Nonexamples:

- `Sierpiński`
- `Partial Bool`
- `EnumerableNat`
- `Real`
- `TopologicalCircle`
- `HomotopicalCircle`
- `Prop`

Important implication:

```text
TotallySeparated A -> T1 A
```

If `a ≤ b` and a Boolean predicate differs on `a` and `b`, turn that Boolean predicate into a Sierpiński observation and contradict `a ≤ b`.

## Specialization preorder

```text
a ≤ b :=
  forall u : Open A,
    a ∈ u -> b ∈ u
```

Read: every positive observation seeing `a` also sees `b`.

In `Sierpiński`:

```text
bot ≤ pure tt
```

because every open containing `bot` also contains `pure tt`.

## T0

Expanded definition first:

```text
T0 A :=
  forall a b : A,
    (forall u : Open A, u a = u b) -> a = b
```

Equivalently, using specialization preorder:

```text
T0 A :=
  forall a b : A,
    a ≤ b -> b ≤ a -> a = b
```

So Sierpiński observations recover points up to equality.

Examples:

- discrete spaces
- `Sierpiński`
- `CoNat`
- `Cantor`
- `Baire`
- `EnumerableNat`, under extensional equality of semidecidable subsets

Preservation:

- `T0 A -> T0 B -> T0 (A + B)`
- `T0 A -> T0 B -> T0 (A * B)`
- `T0 B -> T0 (A -> B)`
- `T0 A -> T0 (Partial A)`
- subspaces of T0 spaces are T0
- W-types and M-types over T0 data are T0, including infinitary ones

Nonexamples:

- indiscrete non-subsingletons
- `Prop`, if `True ≠ False` and `Prop` is unobservable
- `Type`
- `HomotopicalCircle`
- dense quotients that become indiscrete

Non-preservation:

- quotients do not generally preserve T0.

## T1

Expanded definition first:

```text
T1 A :=
  forall a b : A,
    (forall u : Open A, a ∈ u -> b ∈ u) -> a = b
```

Equivalently, using specialization preorder:

```text
T1 A :=
  forall a b : A,
    a ≤ b -> a = b
```

So the specialization preorder is equality.

Examples:

- discrete spaces
- `CoNat`
- `Cantor`
- `Baire`
- `Real`
- `TopologicalCircle`

Preservation:

- `T1 A -> T1 B -> T1 (A + B)`
- `T1 A -> T1 B -> T1 (A * B)`
- `T1 B -> T1 (A -> B)`
- subspaces of T1 spaces are T1
- W-types and M-types over T1 data are T1

Nonexamples:

- `Sierpiński`
- `Partial A`, if `A` is inhabited
- `HomotopicalCircle`
- `Prop`
- `Type`
- indiscrete non-subsingletons
- dense quotients

Non-preservation:

- quotients do not generally preserve T1;
- `Partial A` does not generally preserve T1 when `A` is inhabited.

Avoid defining T1 primarily as “for each fixed `a`, `b ≠ a` is semidecidable,” because in a two-level logic/program system this can blur nonuniform logical choice with uniform computation.

## Hausdorff

For hSets / point-set spaces, a useful computational version is:

```text
Hausdorff A :=
  exists d : A -> A -> Sierpiński,
    forall a b : A,
      d a b = pure tt <-> a ≠ b
```

So disequality is semidecidable uniformly.

For higher HITs this is not enough, because `a ≠ b` can be vacuous when points are merely connected. Better point-set-style separation is:

```text
SeparatedByOpens a b :=
  exists u v : Open A,
    a ∈ u /\
    b ∈ v /\
    (forall c : A, c ∈ u -> c ∈ v -> False)
```

Then:

```text
Hausdorff A :=
  forall a b : A,
    a ≠ b -> SeparatedByOpens a b
```

For ordinary hSets, semidecidable disequality and disjoint-open separation align well.

Examples:

- `Empty`
- `Unit`
- `Bool`
- `Nat`
- `ℚ`
- `CoNat`
- `Cantor`
- `Baire`
- `Real`
- `TopologicalCircle`

Preservation:

- `Hausdorff A -> Hausdorff B -> Hausdorff (A + B)`
- `Hausdorff A -> Hausdorff B -> Hausdorff (A * B)`
- subspaces of Hausdorff spaces are Hausdorff
- `Overt A -> Hausdorff B -> Hausdorff (A -> B)`
- W-types/M-types are Hausdorff when branch domains are overt and labels/subdata are Hausdorff

Nonexamples:

- `Sierpiński`
- `Partial A`, if `A` is inhabited
- `EnumerableNat`
- `Prop`
- `Type`
- `HomotopicalCircle`, under disjoint-open definition
- dense quotients

Non-preservation:

- quotients do not generally preserve Hausdorff;
- `Partial A` does not generally preserve Hausdorff when `A` is inhabited.

## Dense map

Strong “opens determined by restriction” version:

```text
DenseStrong f :=
  forall u v : Open B,
    u ∘ f = v ∘ f -> u = v
```

This is elegant but stronger than ordinary density.

Ordinary point/neighborhood density:

```text
DenseImage f :=
  forall b : B,
  forall u : Open B,
    b ∈ u -> exists a : A, f a ∈ u
```

Read: every observation of every point of `B` is already witnessed by some point from `A`.

Examples:

- `Nat -> CoNat`, with `n ↦ n`
- `List A -> CoList A`
- eventually-zero `Stream Bool -> Stream Bool`
- `EuclideanQ -> Real`
- finite subsets into `EnumerableNat`

Preservation / consequences:

- `DenseImage f -> DenseImage g -> DenseImage (product map f g)` under ordinary product hypotheses
- dense maps compose
- dense surjections are dense trivially

Nonexamples:

- inclusion of a closed isolated point into a larger discrete space is not dense
- arbitrary subspaces need not be dense

Dense quotients:

- `Stream Bool / eventual equality`
- `Baire / finite modification`

In these quotients, every equivalence class is dense: any finite observation can be modified inside the equivalence class. Therefore every saturated nonempty open is total, so the quotient is indiscrete despite having many logical points.

## Countably dense / separable

```text
CountablyDense A :=
  exists e : Nat -> A,
    DenseImage e
```

Read: there is a countable family of probes approximating all observations.

Examples, with the usual finite-approximation principles:

- `Nat`
- `ℚ`
- `Real`, via rational approximations
- `CoNat`, via finite naturals
- `Cantor`, via finite prefixes padded by `false`
- `Baire`, via finite partial functions padded by `0`
- `CoList A`, via `List A` if `A` is countably dense
- `EnumerableNat`, via finite subsets

Preservation / consequences:

- `CountablyDense A -> Overt A`, assuming `Nat` is overt
- `Discrete A /\ CountablyDense A -> Countable A`

Nonexamples:

- uncountable discrete spaces, if postulated
- spaces whose observations cannot be witnessed by countably many probes

Non-preservation:

- arbitrary quotients and arbitrary subspaces need not preserve countable density without extra assumptions.

## Overt

```text
Overt A :=
  exists exists_A : Open A -> Sierpiński,
    forall u : Open A,
      exists_A u = pure tt
      <->
      exists a : A, a ∈ u
```

Overtness is semidecidable existential quantification over opens.

Examples:

- finite types
- `Nat`
- countably dense spaces
- `CoNat`
- `Cantor`, if countable density/local-continuity setup is available
- `Baire`, if finite approximants are available

Preservation:

- `Overt A -> Overt B -> Overt (A + B)`
- `Overt A -> Overt B -> Overt (A * B)` under the expected product-search construction
- open subspaces of overt spaces are often overt
- `CountablyDense A -> Overt A`, assuming `Nat` is overt

Nonexamples:

- opaque `Stream Bool` without density/local finite-dependence principles may fail to be provably overt
- closed subspaces are not automatically overt

Non-preservation:

- closed subspaces do not generally preserve overtness;
- quotients require care, depending on whether existential witnesses descend effectively.

## Compact

```text
Compact A :=
  exists forall_A : Open A -> Sierpiński,
    forall u : Open A,
      forall_A u = pure tt
      <->
      forall a : A, a ∈ u
```

Compactness is semidecidable universal quantification over opens.

Computational slogan: pointwise finite evidence can be made uniform.

Examples:

- finite types
- `CoNat`
- `Cantor`, with fan/finite-bar principle
- `[0; 1]`, under real compactness machinery
- `TopologicalCircle`, by quotient/compactness reasoning

Preservation:

- `Compact A -> Compact B -> Compact (A * B)`
- continuous images / well-behaved quotients of compact spaces are compact
- closed subspaces of compact Hausdorff-like spaces are often compact, assuming the right structure

Nonexamples:

- `Nat`
- `Baire`

Non-preservation:

- arbitrary subspaces need not be compact;
- arbitrary function spaces need not be compact.

## Closure

For `P : A -> Prop`:

```text
a ∈ closure P :=
  forall u : Open A,
    a ∈ u ->
      exists b : A, P b /\ b ∈ u
```

Every observation of `a` also sees a point satisfying `P`.

Density of `f : A -> B` can be expressed as:

```text
forall b : B,
  b ∈ closure (fun b' => exists a : A, f a = b')
```

## Interior

For `P : A -> Prop`:

```text
a ∈ interior P :=
  exists u : Open A,
    a ∈ u /\
    forall b : A, b ∈ u -> P b
```

A point is interior if some positive observation around it lies inside `P`.

## Boundary

For `P : A -> Prop`:

```text
a ∈ boundary P :=
  a ∈ closure P /\ a ∈ closure (fun b => not (P b))
```

Every observation around `a` is compatible both with `P` and with its complement.

## Zero-dimensional

```text
ZeroDimensional A :=
  forall u : Open A,
  forall a : A,
    a ∈ u ->
      exists p : A -> Bool,
        p a = true /\
        forall b : A, p b = true -> b ∈ u
```

Every open observation can be refined to a decidable/Boolean observation.

Examples:

- `Nat`
- `Cantor`
- `Baire`
- `CoNat`

Nonexamples:

- `Real`
- `TopologicalCircle`
- `Sierpiński`

# 6. Big lessons

## `Sierpiński` is the classifier of opens

```text
A -> Sierpiński
```

means semidecidable observation of `A`.

`Partial A` means an open domain of definition plus an `A`-valued payload on that domain. So `Partial Bool` is not another Sierpiński; it is an open partial Boolean observation.

## Basis-coded opens and opaque opens are not the same

If opens are explicit semidecidable unions of basic observations, you can reason with basis elements.

If opens are opaque functions:

```text
Open A := A -> Sierpiński
```

then extracting a finite prefix/modulus is an additional theorem/principle, not automatic.

This distinction affects compactness, overtness, countable density, function-space connectedness, and `Stream Bool` arguments.

## Exact data versus erased logical promise

```text
ℚ
```

is discrete.

```text
EuclideanQ := { x : Real | Rational x }
```

is not discrete, because the rational code is erased.

Same pattern:

```text
List A
```

is different from finite-looking streams/colists where the cutoff is not computationally exposed.
