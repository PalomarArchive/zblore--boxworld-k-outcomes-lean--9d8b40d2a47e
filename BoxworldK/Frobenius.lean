/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Norm

/-!
# Step 1: pure product states go to pure product states

Assume every system has at least one measurement and at least two outcomes. Let `g` be a linear
bijection such that `g` and its inverse both send every pure product state into the maximal tensor
product. Then `g` is orthogonal and permutes the pure product states (`step_one`).

The proof is a Frobenius-norm computation. By `sum_prodState_mul` the sum of `|A x|²` over the
pure product states `x` is `|X|` times the squared Frobenius norm of the matrix `A`
(`sum_mulVec_prodState`), where `|X| = nDet d K` is the number of pure product states. By
`dotProduct_self_le` each `|A x|²` is at most the number `c` of coordinates when `A x` is in the
maximal tensor product. So the matrices `G` of `g` and `H` of its inverse have squared Frobenius
norm at most `c`, while `0 ≤ ‖G - Hᵀ‖² = ‖G‖² + ‖H‖² - 2 tr (G H) = ‖G‖² + ‖H‖² - 2 c`. Hence
`G = Hᵀ`, `‖G‖² = c`, every `|G x|²` is equal to `c`, and by
`exists_prodState_of_dotProduct_self_eq` every `G x` is a pure product state.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

variable {N : ℕ} {d K : Fin N → ℕ}

/-- The number of pure product states. -/
lemma sum_one_det : ∑ _a : Det d K, (1 : ℝ) = nDet d K := by
  have h := sum_prodState_mul (d := d) (K := K) (fun _ => none) (fun _ => none)
  simpa using h

/-- **Step 1 (b).** The sum over the pure product states `x` of `|A x|²` is `|X|` times the
squared Frobenius norm of `A`. -/
lemma sum_mulVec_prodState (A : Matrix (Idx d K) (Idx d K) ℝ) :
    ∑ a : Det d K, (A *ᵥ prodState a) ⬝ᵥ (A *ᵥ prodState a) =
      nDet d K * ∑ J, ∑ J', A J J' * A J J' := by
  calc ∑ a : Det d K, (A *ᵥ prodState a) ⬝ᵥ (A *ᵥ prodState a)
      = ∑ a : Det d K, ∑ J, ∑ J', ∑ J'', A J J' * A J J'' * (prodState a J' * prodState a J'') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun J _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun J'' _ => by ring
    _ = ∑ J, ∑ J', ∑ J'', A J J' * A J J'' * ∑ a : Det d K, prodState a J' * prodState a J'' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun J'' _ => by rw [Finset.mul_sum]
    _ = ∑ J, ∑ J', A J J' * A J J' * nDet d K := by
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
        simp [sum_prodState_mul]
    _ = nDet d K * ∑ J, ∑ J', A J J' * A J J' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => by ring

/-- If every system has at least one measurement and at least two outcomes, and `A` sends every
pure product state into the maximal tensor product, the squared Frobenius norm of `A` is at most
the number of coordinates. -/
lemma frobenius_le (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i) (A : Matrix (Idx d K) (Idx d K) ℝ)
    (hA : ∀ a, A *ᵥ prodState a ∈ maxTensor d K) :
    ∑ J, ∑ J', A J J' * A J J' ≤ Fintype.card (Idx d K) := by
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  have h1 : ∑ a : Det d K, (A *ᵥ prodState a) ⬝ᵥ (A *ᵥ prodState a) ≤
      ∑ _a : Det d K, (Fintype.card (Idx d K) : ℝ) :=
    Finset.sum_le_sum fun a _ => dotProduct_self_le hd hK (hA a)
  have h2 : ∑ _a : Det d K, (Fintype.card (Idx d K) : ℝ) =
      nDet d K * (Fintype.card (Idx d K) : ℝ) := by
    rw [← sum_one_det, Finset.sum_mul]
    simp
  rw [sum_mulVec_prodState, h2] at h1
  exact le_of_mul_le_mul_left h1 (nDet_pos hK0)

/-- **Step 1, for matrices.** Assume every system has at least one measurement and at least two
outcomes. If `G * H = 1` and both `G` and `H` send every pure product state into the maximal
tensor product, then `H` is the transpose of `G`, and `G` sends every pure product state to a pure
product state. -/
theorem step_one_matrix (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (G H : Matrix (Idx d K) (Idx d K) ℝ) (hGH : G * H = 1)
    (hG : ∀ a, G *ᵥ prodState a ∈ maxTensor d K) (hH : ∀ a, H *ᵥ prodState a ∈ maxTensor d K) :
    (∀ J J', G J J' = H J' J) ∧ ∀ a, ∃ b, G *ᵥ prodState a = prodState b := by
  have hfG := frobenius_le hd hK G hG
  have hfH := frobenius_le hd hK H hH
  -- the trace of `G * H`
  have htr : ∑ J, ∑ J', G J J' * H J' J = Fintype.card (Idx d K) := by
    have h1 : ∀ J, ∑ J', G J J' * H J' J = 1 := fun J => by
      have h2 := congrFun (congrFun hGH J) J
      rw [Matrix.mul_apply] at h2
      simpa using h2
    simp [h1]
  have hswap : ∑ J, ∑ J', H J' J * H J' J = ∑ J, ∑ J', H J J' * H J J' := Finset.sum_comm
  -- the squared Frobenius norm of `G - Hᵀ`
  have hsq : ∑ J, ∑ J', (G J J' - H J' J) * (G J J' - H J' J) =
      ∑ J, ∑ J', G J J' * G J J' + ∑ J, ∑ J', H J J' * H J J' -
        2 * Fintype.card (Idx d K) := by
    rw [← hswap, ← htr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun J' _ => by ring
  have hnn : 0 ≤ ∑ J, ∑ J', (G J J' - H J' J) * (G J J' - H J' J) :=
    Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun J' _ => mul_self_nonneg _
  have hfG' : ∑ J, ∑ J', G J J' * G J J' = Fintype.card (Idx d K) := by linarith
  have hzero : ∑ J, ∑ J', (G J J' - H J' J) * (G J J' - H J' J) = 0 := by linarith
  have htranspose : ∀ J J', G J J' = H J' J := fun J J' => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun J _ =>
      Finset.sum_nonneg fun J' _ => mul_self_nonneg (G J J' - H J' J)).mp hzero J
        (Finset.mem_univ J)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun J' _ =>
      mul_self_nonneg (G J J' - H J' J)).mp h1 J' (Finset.mem_univ J')
    have h3 := mul_self_eq_zero.mp h2
    linarith
  refine ⟨htranspose, fun a => ?_⟩
  -- every `|G x|²` attains the bound
  have hsum : ∑ a : Det d K, (G *ᵥ prodState a) ⬝ᵥ (G *ᵥ prodState a) =
      ∑ _a : Det d K, (Fintype.card (Idx d K) : ℝ) := by
    have h2 : ∑ _a : Det d K, (Fintype.card (Idx d K) : ℝ) =
        nDet d K * (Fintype.card (Idx d K) : ℝ) := by
      rw [← sum_one_det, Finset.sum_mul]
      simp
    rw [sum_mulVec_prodState, hfG', h2]
  have heq := (Finset.sum_eq_sum_iff_of_le fun a _ => dotProduct_self_le hd hK (hG a)).mp hsum a
    (Finset.mem_univ a)
  exact exists_prodState_of_dotProduct_self_eq hd hK (hG a) heq

/-- **Step 1.** Assume every system has at least one measurement and at least two outcomes. A
linear bijection `g` such that `g` and its inverse both send every pure product state into the
maximal tensor product preserves the standard inner product and permutes the pure product
states. -/
theorem step_one (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K) :
    (∀ y z, g y ⬝ᵥ g z = y ⬝ᵥ z) ∧
      ∃ π : Equiv.Perm (Det d K), ∀ a, g (prodState a) = prodState (π a) := by
  classical
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  set G : Matrix (Idx d K) (Idx d K) ℝ :=
    LinearMap.toMatrix' (g : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ)) with hGdef
  set H : Matrix (Idx d K) (Idx d K) ℝ :=
    LinearMap.toMatrix' (g.symm : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ)) with hHdef
  have hGv : ∀ y, G *ᵥ y = g y := fun y => LinearMap.toMatrix'_mulVec _ y
  have hHv : ∀ y, H *ᵥ y = g.symm y := fun y => LinearMap.toMatrix'_mulVec _ y
  have hGH : G * H = 1 := by
    rw [hGdef, hHdef, ← LinearMap.toMatrix'_comp]
    have : (g : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ)) ∘ₗ
        (g.symm : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ)) = LinearMap.id :=
      LinearMap.ext fun y => by simp
    rw [this, LinearMap.toMatrix'_id]
  have hHG : H * G = 1 := mul_eq_one_comm.mp hGH
  obtain ⟨htr, hperm⟩ := step_one_matrix hd hK G H hGH (fun a => by rw [hGv]; exact h₁ a)
    (fun a => by rw [hHv]; exact h₂ a)
  have hT : Gᵀ = H := by
    ext J J'
    exact htr J' J
  refine ⟨fun y z => ?_, ?_⟩
  · rw [← hGv y, ← hGv z, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hT, hHG, Matrix.one_mulVec]
  · choose f hf using hperm
    have hinj : Function.Injective f := fun a b hab => by
      have h1 : g (prodState a) = g (prodState b) := by rw [← hGv, ← hGv, hf a, hf b, hab]
      exact prodState_injective hK0 (g.injective h1)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun a => ?_⟩
    rw [← hGv, hf a]
    rfl

end BoxworldK
