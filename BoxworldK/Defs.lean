/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib

/-!
# Boxworld systems with any number of outcomes and their composites: the definitions

The block between the markers is the same text as in `Challenge.lean`.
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

end BoxworldK
