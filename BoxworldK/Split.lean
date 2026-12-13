/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Block
public import BoxworldK.Norm

/-!
# Splitting off the first system

Indices, assignments and settings for `N + 1` systems are pairs of one for the first system and
one for the other `N` (`Fin.cons`). This file records how sums, pure product states and product
effects split, and that a vector is determined by its values on the pure product states
(`eq_of_dot_prodState_eq`).
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

section General

variable {N : ℕ} {d K : Fin N → ℕ}

lemma sum_dot_mul_prodState (v : Idx d K → ℝ) (J : Idx d K) :
    ∑ a : Det d K, (v ⬝ᵥ prodState a) * prodState a J = nDet d K * v J := by
  calc ∑ a : Det d K, (v ⬝ᵥ prodState a) * prodState a J
      = ∑ a : Det d K, ∑ J', v J' * (prodState a J' * prodState a J) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun J' _ => by ring
    _ = ∑ J', v J' * ∑ a : Det d K, prodState a J' * prodState a J := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun J' _ => by rw [Finset.mul_sum]
    _ = nDet d K * v J := by
        simp [sum_prodState_mul, mul_comm]

/-- A vector is determined by its values on the pure product states. -/
lemma eq_of_dot_prodState_eq (hK : ∀ i, 0 < K i) (v w : Idx d K → ℝ)
    (h : ∀ a : Det d K, v ⬝ᵥ prodState a = w ⬝ᵥ prodState a) : v = w := by
  funext J
  have h1 := sum_dot_mul_prodState v J
  have h2 := sum_dot_mul_prodState w J
  simp only [h] at h1
  have h3 : nDet d K * v J = nDet d K * w J := by rw [← h1, ← h2]
  exact mul_left_cancel₀ (nDet_pos hK).ne' h3

end General

variable {N : ℕ} {d K : Fin (N + 1) → ℕ}

lemma sum_det_succ {M : Type*} [AddCommMonoid M] (f : Det d K → M) :
    ∑ a : Det d K, f a =
      ∑ u : Fin (d 0) → Fin (K 0),
        ∑ a' : Det (fun i => d i.succ) (fun i => K i.succ), f (Fin.cons u a') := by
  rw [← (Fin.consEquiv fun i => Fin (d i) → Fin (K i)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_idx_succ {M : Type*} [AddCommMonoid M] (f : Idx d K → M) :
    ∑ J : Idx d K, f J =
      ∑ o : Option (Fin (d 0) × Fin (K 0 - 1)),
        ∑ J' : Idx (fun i => d i.succ) (fun i => K i.succ), f (Fin.cons o J') := by
  rw [← (Fin.consEquiv fun i => Option (Fin (d i) × Fin (K i - 1))).sum_comp f,
    Fintype.sum_prod_type]
  rfl

lemma prodState_cons (u : Fin (d 0) → Fin (K 0))
    (a' : Det (fun i => d i.succ) (fun i => K i.succ)) (o : Option (Fin (d 0) × Fin (K 0 - 1)))
    (J' : Idx (fun i => d i.succ) (fun i => K i.succ)) :
    prodState (d := d) (K := K) (Fin.cons u a') (Fin.cons o J') =
      locState u o * prodState a' J' := by
  rw [prodState_apply, Fin.prod_univ_succ, prodState_apply]
  simp

lemma dot_prodState_cons (v : Idx d K → ℝ) (u : Fin (d 0) → Fin (K 0))
    (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') =
      ∑ o : Option (Fin (d 0) × Fin (K 0 - 1)),
        ∑ J' : Idx (fun i => d i.succ) (fun i => K i.succ),
          v (Fin.cons o J') * (locState u o * prodState a' J') := by
  rw [dotProduct, sum_idx_succ]
  simp only [prodState_cons]

/-- The restriction of a functional to the states whose first factor is the pure state `u`. -/
def sliceVec (v : Idx d K → ℝ) (u : Fin (d 0) → Fin (K 0)) :
    Idx (fun i => d i.succ) (fun i => K i.succ) → ℝ :=
  fun J' => ∑ o : Option (Fin (d 0) × Fin (K 0 - 1)), v (Fin.cons o J') * locState u o

/-- The restriction of a functional to the states whose other factors are the pure product state
`a'`. -/
def blockVec (v : Idx d K → ℝ) (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    Option (Fin (d 0) × Fin (K 0 - 1)) → ℝ :=
  fun o => ∑ J' : Idx (fun i => d i.succ) (fun i => K i.succ), v (Fin.cons o J') * prodState a' J'

lemma sliceVec_dot (v : Idx d K → ℝ) (u : Fin (d 0) → Fin (K 0))
    (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    sliceVec v u ⬝ᵥ prodState a' = v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') := by
  rw [dot_prodState_cons, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [sliceVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => by ring

lemma blockVec_dot (v : Idx d K → ℝ) (u : Fin (d 0) → Fin (K 0))
    (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    blockVec v a' ⬝ᵥ locState u = v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') := by
  rw [dot_prodState_cons, dotProduct]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [blockVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun J' _ => by ring

lemma prodEffect_cons_dot (x₀ : Fin (d 0)) (s₀ : Fin (K 0))
    (x' : Setting (fun i => d i.succ)) (s' : Outcome (fun i => K i.succ))
    (u : Fin (d 0) → Fin (K 0)) (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    prodEffect (d := d) (K := K) (Fin.cons x₀ x') (Fin.cons s₀ s') ⬝ᵥ
        prodState (d := d) (K := K) (Fin.cons u a') =
      (locEffect x₀ s₀ ⬝ᵥ locState u) * (prodEffect x' s' ⬝ᵥ prodState a') := by
  rw [prodEffect, prodState, tprod_dotProduct_tprod, Fin.prod_univ_succ, prodEffect, prodState,
    tprod_dotProduct_tprod]
  simp

lemma cons_zero_tail (a : Det d K) :
    (Fin.cons (a 0) (fun i => a i.succ) : Det d K) = a :=
  Fin.cons_self_tail a

end BoxworldK
