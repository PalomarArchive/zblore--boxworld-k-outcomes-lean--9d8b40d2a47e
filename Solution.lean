/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK

/-!
# Reversible maps of composites of boxworld systems with any number of outcomes: proved

Take `N` systems. System `i` has `d i ≥ 1` measurements, each with `K i ≥ 2` outcomes, and every
assignment of a probability vector on its outcomes to each of its measurements is a state: its
state space is a product of `d i` simplices, with `K i ^ d i` pure states. A composite of the `N`
systems that is locally tomographic has its states in the tensor product of the local spaces;
here that is the space of vectors `Idx d K → ℝ` (see `Idx`), in coordinates given by the
normalised Helmert basis `basisFn` of the mean-zero functions on the outcomes. The pure product
states are the vectors `prodState a`. "Product effect" here always means one of the vectors
`prodEffect x s`, the product of one outcome effect per system (no unit factors); effects are
paired with states by the dot product. The largest composite is the maximal tensor product
`maxTensor d K`, the no-signalling polytope ("boxworld"); among convex composites the smallest is
the convex hull of the pure product states.

**Theorem** (`reversible_map_of_composite`). Let every system have at least one measurement and at
least two outcomes. Let `Ω` be any set of vectors that contains the pure product states and is
contained in the maximal tensor product; no convexity, closedness or symmetry of `Ω` is assumed.
Let `g` be a linear bijection of the ambient space with `g '' Ω = Ω`. Then

* `g` preserves the standard inner product;
* `g` permutes the pure product states;
* `g` permutes the product effects `prodEffect x s`;
* `g` maps the maximal tensor product onto itself.

The same four conclusions hold for every linear bijection `g` such that `g` and its inverse both
send each pure product state into the maximal tensor product (`prodStates_permuted`,
`prodEffects_permuted`, `maxTensor_preserved`). It follows that `g` maps the convex hull of the
pure product states onto itself (in the library: `image_convexHull_prodState`), preserves the
normalisation coordinate (`apply_none`) and fixes the centre of the pure product states
(`apply_single_none`).

The proof generalises the two-outcome one. Step 1 (orthogonality) is a Frobenius-norm computation
from the second moments of the pure product states (C1, `sum_prodState_mul`) and the norm bound on
the maximal tensor product with its equality case (C2K, `dotProduct_self_le` and
`exists_prodState_of_dotProduct_self_eq`), which bounds the coordinates pattern by pattern rather
than one by one. Step 2 uses the support lemma (C3K, `support_lemma`): a functional that is nonnegative on the pure
product states and not zero on all of them is nonzero on at least `∏ i, K i ^ (d i - 1)` of them,
with equality only for positive multiples of product effects.

The definitions used here are those of `BoxworldK.Defs`, whose definitions block is the same text
as in `Challenge.lean`; the four statements below are the Challenge's text.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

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
  step_one hd hK g h₁ h₂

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
  exists_perm_prodEffect hd hK g h₁ h₂

/-- **The maximal tensor product is preserved.** Under the same hypotheses, `g` maps the maximal
tensor product onto itself. -/
theorem maxTensor_preserved (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a : Det d K, g (prodState a) ∈ maxTensor d K)
    (h₂ : ∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) :
    g '' maxTensor d K = maxTensor d K :=
  image_maxTensor hd hK g h₁ h₂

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
  have h := mem_maxTensor_of_image_eq hX hΩ g hg
  ⟨(step_one hd hK g h.1 h.2).1, (step_one hd hK g h.1 h.2).2,
    exists_perm_prodEffect hd hK g h.1 h.2, image_maxTensor hd hK g h.1 h.2⟩

end BoxworldK
