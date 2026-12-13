/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib

/-!
# Reversible maps of composites of boxworld systems with any number of outcomes: the statements

Take `N` systems, each with at least one measurement. System `i` has `d i` measurements, each with
`K i ≥ 2` outcomes, and every assignment of a probability vector on the outcomes to each
measurement is a state: its state space is a product of `d i` simplices, with `K i ^ d i` pure
states. Different systems may have different `d i` and `K i`; within one system all measurements
have the same number of outcomes. A composite of the `N` systems that is locally tomographic has
its states in the tensor product of the local spaces; here that is the space of vectors
`Idx d K → ℝ` (see `Idx`), in coordinates given by the normalised Helmert basis `basisFn` of the
mean-zero functions on the outcomes. The pure product states are the vectors `prodState a`.
"Product effect" here always means one of the vectors `prodEffect x s`, the product of one outcome
effect per system (no unit factors); effects are paired with states by the dot product. The
largest composite is the maximal tensor product `maxTensor d K`, the no-signalling polytope
("boxworld"); among convex composites the smallest is the convex hull of the pure product states.

**Theorem** (`reversible_map_of_composite`). Let every system have at least one measurement and at
least two outcomes. Let `Ω` be any set of vectors that contains the pure product states and is
contained in the maximal tensor product; no convexity, closedness or symmetry of `Ω` is assumed.
Let `g` be a linear bijection of the ambient space with `g '' Ω = Ω`. Then

* `g` preserves the standard inner product;
* `g` permutes the pure product states;
* `g` permutes the product effects `prodEffect x s`;
* `g` maps the maximal tensor product onto itself.

So a reversible transformation of any composite of these systems is a reversible transformation
of boxworld. The same four conclusions hold for every linear bijection `g` such that `g` and its
inverse both send each pure product state into the maximal tensor product
(`prodStates_permuted`, `prodEffects_permuted`, `maxTensor_preserved`). It follows that `g` maps
the convex hull of the pure product states onto itself (in the library:
`image_convexHull_prodState`).

Coordinates are homogeneous: a normalised vector has coordinate `1` at the index `fun _ => none`.
An affine bijection `v ↦ A v + b` of the other coordinates is the restriction of the linear
bijection `(t, v) ↦ (t, A v + t b)` of the ambient space, and conversely the hypotheses force a
linear bijection to preserve the normalisation coordinate, because the pure product states are
normalised and span the space (in the library: `apply_none`). Such a map preserves the standard
inner product of the ambient space exactly when `b = 0` and `A` is orthogonal (a standard fact, not
formalised in this form). So the first
conclusion says that the affine map is linear and orthogonal (in the library: `apply_single_none`,
the centre of the pure product states is fixed). The Helmert basis is orthonormal for the uniform
measure on the outcomes, so the standard inner product here is the one in which the pure product
states form a tight frame; for `K i = 2` the coordinates are the `±1` correlators.

When every system has at least two measurements, the reversible transformations of the maximal
tensor product itself are known to be the relabellings (permutations of systems of the same type,
and local relabellings of measurements and outcomes): S. W. Al-Safi and A. J. Short, "Reversible
dynamics in strongly non-local Boxworld systems", J. Phys. A 47, 325303 (2014), arXiv:1312.3931
(systems of different types, any numbers of measurements and outcomes); for identical systems,
D. Gross, M. Müller, R. Colbeck and O. C. O. Dahlsten, "All reversible dynamics in maximally
non-local theories are trivial", Phys. Rev. Lett. 104, 080402 (2010), arXiv:0910.1840. These
relabelling classifications require every system to have at least two measurements. The separate
Theorem 2 of Gross et al. states that every reversible transformation of the maximal tensor product
maps pure product states to pure product states, also when classical systems (a single
measurement) are present and when the numbers of measurements and outcomes vary between systems.
The theorems here also allow classical systems, and they apply to intermediate sets `Ω`; no
relabelling conclusion is asserted when a classical system is present. This file does not formalise
the cited results.

The problem this bears on is Open Quantum Problem 42 of the IQOQI Vienna list ("Reversible
dynamics on composite systems", contacts B. Dakić and M. Müller,
https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems), for these local systems:
together with the results cited above, the theorem says that when every system has at least two
measurements, every linear bijection that maps onto itself a set of vectors containing the pure
product states and contained in the maximal tensor product (in particular, the state set of any
locally tomographic composite) is a relabelling. That last step rests on the cited theorems and is
not formalised here. Systems whose measurements have different numbers of outcomes, other local
state spaces, and the general question of Problem 42 (embeddability in quantum theory) are not
addressed.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

-- BEGIN DEFINITIONS
/-- The Helmert function `ψ_j` on the outcomes `0, …, K - 1` (used for `j ≥ 1`): value `1` at the
outcomes below `j`, value `-j` at the outcome `j`, value `0` above `j`. -/
def helmert (j s : ℕ) : ℝ := if s < j then 1 else if s = j then -(j : ℝ) else 0

/-- The normalised Helmert basis of the mean-zero functions on the outcomes `Fin K`: for
`k : Fin (K - 1)`, `basisFn K k = √(K / ((k + 1) (k + 2))) ψ_{k+1}`. For `K ≥ 1`, together with
the constant function `1` these are `K` functions, orthonormal for the uniform measure on
`Fin K`. For `K = 2` the single function is the sign `+1, -1` of the outcome. -/
def basisFn (K : ℕ) (k : Fin (K - 1)) (s : Fin K) : ℝ :=
  Real.sqrt ((K : ℝ) / ((((k : ℕ) : ℝ) + 1) * (((k : ℕ) : ℝ) + 2))) * helmert ((k : ℕ) + 1) s

/-- A pure state of a single system with `m` measurements of `K` outcomes each, in homogeneous
coordinates: the coordinate at `none` is the normalisation `1`, and the coordinate at
`some (x, k)` is the expectation of `basisFn K k` of the outcome of measurement `x`. Here `a x` is
the outcome that measurement `x` gives with certainty. -/
def locState {m K : ℕ} (a : Fin m → Fin K) : Option (Fin m × Fin (K - 1)) → ℝ :=
  fun o => o.elim 1 fun p => basisFn K p.2 (a p.1)

/-- The outcome effect "measurement `x` gives outcome `s`" of a single system, as a linear
functional in the same coordinates: `v ↦ (v none + ∑ k, basisFn K k s * v (some (x, k))) / K`.
This is the expansion of a probability in the orthonormal basis. -/
def locEffect {m K : ℕ} (x : Fin m) (s : Fin K) : Option (Fin m × Fin (K - 1)) → ℝ :=
  fun o => o.elim (1 / (K : ℝ)) fun p => if p.1 = x then basisFn K p.2 s / K else 0

variable {N : ℕ}

/-- A joint index for `N` systems, system `i` having `d i` measurements of `K i` outcomes each:
each system is either left out (`none`) or has one of its measurements and one of its basis
functions chosen. Vectors `Idx d K → ℝ` are the elements of the tensor product of the local spaces
`Option (Fin (d i) × Fin (K i - 1)) → ℝ`; the coordinate of a state at an index is the
expectation of the product of the chosen basis functions of the outcomes of the chosen
measurements. That states of a composite are such vectors is the assumption of local
tomography. -/
abbrev Idx (d K : Fin N → ℕ) : Type := (i : Fin N) → Option (Fin (d i) × Fin (K i - 1))

/-- A deterministic assignment: an outcome for every measurement of every system. -/
abbrev Det (d K : Fin N → ℕ) : Type := (i : Fin N) → Fin (d i) → Fin (K i)

/-- A joint setting: one measurement for every system. -/
abbrev Setting (d : Fin N → ℕ) : Type := (i : Fin N) → Fin (d i)

/-- A joint outcome: one outcome for every system. -/
abbrev Outcome (K : Fin N → ℕ) : Type := (i : Fin N) → Fin (K i)

/-- The product (elementary tensor) of local vectors. -/
def tprod {d K : Fin N → ℕ} (v : (i : Fin N) → Option (Fin (d i) × Fin (K i - 1)) → ℝ) :
    Idx d K → ℝ :=
  fun J => ∏ i, v i (J i)

/-- The pure product state in which every measurement of every system has a definite outcome. -/
def prodState {d K : Fin N → ℕ} (a : Det d K) : Idx d K → ℝ :=
  tprod fun i => locState (a i)

/-- The product effect "the measurements `x` give the outcomes `s`", as a vector: its value on a
state `y` is the probability `prodEffect x s ⬝ᵥ y`. -/
def prodEffect {d K : Fin N → ℕ} (x : Setting d) (s : Outcome K) : Idx d K → ℝ :=
  tprod fun i => locEffect (x i) (s i)

/-- The normalised vectors on which every product of local outcome effects is nonnegative. When
every system has at least one measurement and at least one outcome, this is the maximal tensor
product of the `N` systems, which is their no-signalling polytope ("boxworld"); in the library the
tables of its vectors are shown to be normalised, nonnegative and no-signalling, and that every such
table arises is not formalised. If some system has no measurement, or no outcome, the positivity
condition is empty and this set is all the normalised vectors; the four main theorems assume that
every system has at least one measurement and at least two outcomes. -/
def maxTensor (d K : Fin N → ℕ) : Set (Idx d K → ℝ) :=
  {y | y (fun _ => none) = 1 ∧ ∀ (x : Setting d) (s : Outcome K), 0 ≤ prodEffect x s ⬝ᵥ y}
-- END DEFINITIONS

variable {N : ℕ}

/-- **Product states are permuted.** Let every system have at least one measurement and at least
two outcomes, and let `g` be a linear bijection such that `g` and its inverse both send every pure
product state into the maximal tensor product. Then `g` preserves the standard inner product and
permutes the pure product states. -/
theorem prodStates_permuted (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a : Det d K, g (prodState a) ∈ maxTensor d K)
    (h₂ : ∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) :
    (∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z) ∧
      ∃ π : Equiv.Perm (Det d K), ∀ a : Det d K, g (prodState a) = prodState (π a) :=
  sorry

/-- **Product effects are permuted.** Under the same hypotheses, composing a product effect
`prodEffect x s` with the inverse of `g` gives a product effect `prodEffect x' s'`, and this is a
permutation of these effects. The statement is about the vectors `prodEffect x s` only, not about
products that contain a unit effect. -/
theorem prodEffects_permuted (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a : Det d K, g (prodState a) ∈ maxTensor d K)
    (h₂ : ∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) :
    ∃ σ : Equiv.Perm (Setting d × Outcome K),
      ∀ (x : Setting d) (s : Outcome K) (y : Idx d K → ℝ),
        prodEffect x s ⬝ᵥ g.symm y = prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y :=
  sorry

/-- **The maximal tensor product is preserved.** Under the same hypotheses, `g` maps the maximal
tensor product onto itself. -/
theorem maxTensor_preserved (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a : Det d K, g (prodState a) ∈ maxTensor d K)
    (h₂ : ∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) :
    g '' maxTensor d K = maxTensor d K :=
  sorry

/-- **Reversible maps of every composite.** Let every system have at least one measurement and at
least two outcomes. Let `Ω` be any set that contains the pure product states and is contained in
the maximal tensor product, and let `g` be a linear bijection with `g '' Ω = Ω`. Then `g`
preserves the standard inner product, permutes the pure product states, permutes the product
effects, and maps the maximal tensor product onto itself. -/
theorem reversible_map_of_composite (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (Ω : Set (Idx d K → ℝ)) (hX : ∀ a : Det d K, prodState a ∈ Ω) (hΩ : Ω ⊆ maxTensor d K)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)) (hg : g '' Ω = Ω) :
    (∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z) ∧
      (∃ π : Equiv.Perm (Det d K), ∀ a : Det d K, g (prodState a) = prodState (π a)) ∧
      (∃ σ : Equiv.Perm (Setting d × Outcome K),
        ∀ (x : Setting d) (s : Outcome K) (y : Idx d K → ℝ),
          prodEffect x s ⬝ᵥ g.symm y = prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y) ∧
      g '' maxTensor d K = maxTensor d K :=
  sorry

end BoxworldK
