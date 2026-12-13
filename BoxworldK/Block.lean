/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Basic

/-!
# The support lemma for one system

A functional `ℓ` on one system with `m` measurements of `K ≥ 2` outcomes has the form
`ℓ ⬝ᵥ locState u = ℓ none + ∑ x, g_x (u x)` (`dot_locState`). If it is nonnegative on the pure
states and not identically zero there, then `K ^ m ≤ K * #support` (`pow_le_card_support_loc`),
with equality only for a positive multiple of an outcome effect
(`eq_smul_locEffect_of_card_support`). When `m ≥ 1`, this says it is nonzero on at least
`K ^ (m - 1)` of them, and on exactly that many only for such a multiple.

The proof: shift each `g_x` to have minimum `0`. If some `g_x` takes a positive value at an
outcome `b`, then every pure state with outcome `b` at `x` is in the support, and these are
`K ^ (m - 1)` states (`card_slice`). In the equality case the support is exactly this slice, which
forces the functional to be a multiple of the indicator of `u x = b`. If no `g_x` takes a positive
value, the functional is a positive constant and its support is everything.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

variable {m K : ℕ}

/-- The part of a functional on one system that depends on the outcome of measurement `x`. -/
def gPart (ℓ : Option (Fin m × Fin (K - 1)) → ℝ) (x : Fin m) (b : Fin K) : ℝ :=
  ∑ k : Fin (K - 1), ℓ (some (x, k)) * basisFn K k b

lemma dot_locState (ℓ : Option (Fin m × Fin (K - 1)) → ℝ) (u : Fin m → Fin K) :
    ℓ ⬝ᵥ locState u = ℓ none + ∑ x, gPart ℓ x (u x) := by
  rw [dotProduct, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [locState_none, locState_some, mul_one, gPart]

lemma sum_dot_mul_locState (v : Option (Fin m × Fin (K - 1)) → ℝ)
    (o : Option (Fin m × Fin (K - 1))) :
    ∑ u : Fin m → Fin K, (v ⬝ᵥ locState u) * locState u o = (K : ℝ) ^ m * v o := by
  calc ∑ u : Fin m → Fin K, (v ⬝ᵥ locState u) * locState u o
      = ∑ u : Fin m → Fin K, ∑ o', v o' * (locState u o' * locState u o) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun o' _ => by ring
    _ = ∑ o', v o' * ∑ u : Fin m → Fin K, locState u o' * locState u o := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o' _ => by rw [Finset.mul_sum]
    _ = (K : ℝ) ^ m * v o := by
        simp [sum_locState_mul, mul_comm]

/-- A functional on one system is determined by its values on the pure states. -/
lemma eq_of_dot_locState_eq (hK : 0 < K) (v w : Option (Fin m × Fin (K - 1)) → ℝ)
    (h : ∀ u : Fin m → Fin K, v ⬝ᵥ locState u = w ⬝ᵥ locState u) : v = w := by
  funext o
  have h1 := sum_dot_mul_locState v o
  have h2 := sum_dot_mul_locState w o
  simp only [h] at h1
  have h3 : (K : ℝ) ^ m * v o = (K : ℝ) ^ m * w o := by rw [← h1, ← h2]
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hK.ne')) h3

/-- The number of pure states with a given outcome at a given measurement. -/
lemma card_slice (x : Fin m) (b : Fin K) :
    K * (Finset.univ.filter fun u : Fin m → Fin K => u x = b).card = K ^ m := by
  have hm : 0 < m := by have := x.isLt; omega
  have h1 : ((Finset.univ.filter fun u : Fin m → Fin K => u x = b).card : ℝ) =
      ∏ z : Fin m, ∑ c : Fin K, (if z = x then (if c = b then (1 : ℝ) else 0) else 1) := by
    rw [← sum_pi_prod, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Finset.prod_ite_eq']
  have h2 : ∏ z : Fin m, ∑ c : Fin K, (if z = x then (if c = b then (1 : ℝ) else 0) else 1) =
      (K : ℝ) ^ (m - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    have h3 : ∀ z ∈ Finset.univ.erase x,
        ∑ c : Fin K, (if z = x then (if c = b then (1 : ℝ) else 0) else 1) = K := fun z hz => by
      simp [Finset.ne_of_mem_erase hz]
    rw [Finset.prod_congr rfl h3]
    simp [Finset.card_erase_of_mem]
  have h4 : ((K * (Finset.univ.filter fun u : Fin m → Fin K => u x = b).card : ℕ) : ℝ) =
      ((K ^ m : ℕ) : ℝ) := by
    push_cast
    rw [h1, h2, ← pow_succ']
    congr 1
    omega
  exact_mod_cast h4

/-- **The support lemma for one system**, the bound and the equality case together. -/
lemma loc_support (hK : 2 ≤ K) (ℓ : Option (Fin m × Fin (K - 1)) → ℝ)
    (hnn : ∀ u : Fin m → Fin K, 0 ≤ ℓ ⬝ᵥ locState u)
    (hne : ∃ u : Fin m → Fin K, ℓ ⬝ᵥ locState u ≠ 0) :
    K ^ m ≤ K * (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card ∧
    (K ^ m = K * (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card →
      ∃ c : ℝ, 0 < c ∧ ∃ (x : Fin m) (s : Fin K), ℓ = c • locEffect x s) := by
  classical
  have hK0 : 0 < K := by omega
  have : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
  have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hK
  choose β hβ using fun x : Fin m => Finite.exists_min (gPart ℓ x)
  have hf : ∀ u : Fin m → Fin K, ℓ ⬝ᵥ locState u =
      ℓ ⬝ᵥ locState β + ∑ x, (gPart ℓ x (u x) - gPart ℓ x (β x)) := by
    intro u
    rw [dot_locState, dot_locState, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ (u : Fin m → Fin K) (x : Fin m), 0 ≤ gPart ℓ x (u x) - gPart ℓ x (β x) :=
    fun u x => sub_nonneg.mpr (hβ x (u x))
  have hβnn := hnn β
  by_cases hA : ∃ x b, gPart ℓ x (β x) < gPart ℓ x b
  · obtain ⟨x, b, hxb⟩ := hA
    -- every pure state with outcome `b` at `x` is in the support
    have hsub : (Finset.univ.filter fun u : Fin m → Fin K => u x = b) ⊆
        Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0 := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : gPart ℓ x (u x) - gPart ℓ x (β x) ≤ ∑ z, (gPart ℓ z (u z) - gPart ℓ z (β z)) :=
        Finset.single_le_sum (f := fun z => gPart ℓ z (u z) - gPart ℓ z (β z))
          (fun z _ => hterm u z) (Finset.mem_univ x)
      rw [hu.2] at h1
      rw [hf u]
      exact ne_of_gt (by linarith)
    have hcs := card_slice (K := K) x b
    have hle := Finset.card_le_card hsub
    refine ⟨by rw [← hcs]; exact Nat.mul_le_mul_left K hle, fun heq => ?_⟩
    -- the equality case: the support is the slice
    have hcard : (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card ≤
        (Finset.univ.filter fun u : Fin m → Fin K => u x = b).card := by
      have h1 : K * (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card =
          K * (Finset.univ.filter fun u : Fin m → Fin K => u x = b).card := by
        rw [← heq, hcs]
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left hK0 h1)
    have hSeq := Finset.eq_of_subset_of_card_le hsub hcard
    -- off the slice the functional vanishes
    have hzero : ∀ u : Fin m → Fin K, u x ≠ b → ℓ ⬝ᵥ locState u = 0 := by
      intro u hu
      by_contra h
      have h1 : u ∈ (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0) := by
        simp [h]
      rw [← hSeq, Finset.mem_filter] at h1
      exact hu h1.2
    -- so there every term vanishes
    have hall : ∀ u : Fin m → Fin K, u x ≠ b →
        ℓ ⬝ᵥ locState β = 0 ∧ ∀ z, gPart ℓ z (u z) = gPart ℓ z (β z) := by
      intro u hu
      have h1 := hzero u hu
      rw [hf u] at h1
      have hs : 0 ≤ ∑ z, (gPart ℓ z (u z) - gPart ℓ z (β z)) :=
        Finset.sum_nonneg fun z _ => hterm u z
      have h2 : ℓ ⬝ᵥ locState β = 0 := by linarith
      refine ⟨h2, fun z => ?_⟩
      have h3 : ∑ z, (gPart ℓ z (u z) - gPart ℓ z (β z)) = 0 := by linarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hterm u z).mp h3 z
        (Finset.mem_univ z)
      linarith
    obtain ⟨b', hb'⟩ := exists_ne b
    have hβ0 : ℓ ⬝ᵥ locState β = 0 :=
      (hall (fun w => if w = x then b' else β w) (by simp [hb'])).1
    have hval : ∀ u : Fin m → Fin K, ℓ ⬝ᵥ locState u =
        if u x = b then gPart ℓ x b - gPart ℓ x (β x) else 0 := by
      intro u
      rw [hf u, hβ0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have h1 : ∑ z ∈ Finset.univ.erase x, (gPart ℓ z (u z) - gPart ℓ z (β z)) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzx := Finset.ne_of_mem_erase hz
        have h2 := (hall (fun w => if w = x then b' else u w) (by simp [hb'])).2 z
        simp only [hzx, ite_false] at h2
        rw [h2, sub_self]
      rw [h1, add_zero]
      by_cases hu : u x = b
      · rw [ite_eq_left hu, hu]
      · rw [ite_eq_right hu, (hall u hu).2 x, sub_self]
    refine ⟨gPart ℓ x b - gPart ℓ x (β x), by linarith, x, b, ?_⟩
    apply eq_of_dot_locState_eq hK0
    intro u
    rw [hval u, smul_dotProduct, locEffect_dotProduct_locState hK0, smul_eq_mul]
    split_ifs <;> ring
  · simp only [not_exists, not_lt] at hA
    have hconst : ∀ u : Fin m → Fin K, ℓ ⬝ᵥ locState u = ℓ ⬝ᵥ locState β := by
      intro u
      rw [hf u]
      have h1 : ∑ x, (gPart ℓ x (u x) - gPart ℓ x (β x)) = 0 := Finset.sum_eq_zero fun x _ => by
        have h2 := hA x (u x)
        have h3 := hβ x (u x)
        linarith
      rw [h1, add_zero]
    obtain ⟨u0, hu0⟩ := hne
    rw [hconst u0] at hu0
    have hfull : (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0) =
        Finset.univ := by
      apply Finset.filter_true_of_mem
      intro u _
      rw [hconst u]
      exact hu0
    have hcu : (Finset.univ : Finset (Fin m → Fin K)).card = K ^ m := by simp
    rw [hfull, hcu]
    have hp : 0 < K ^ m := pow_pos hK0 m
    refine ⟨by nlinarith, fun h => ?_⟩
    exfalso
    nlinarith

/-- **The support lemma for one system, the bound.** -/
lemma pow_le_card_support_loc (hK : 2 ≤ K) (ℓ : Option (Fin m × Fin (K - 1)) → ℝ)
    (hnn : ∀ u : Fin m → Fin K, 0 ≤ ℓ ⬝ᵥ locState u)
    (hne : ∃ u : Fin m → Fin K, ℓ ⬝ᵥ locState u ≠ 0) :
    K ^ m ≤ K * (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card :=
  (loc_support hK ℓ hnn hne).1

/-- **The support lemma for one system, the equality case.** -/
lemma eq_smul_locEffect_of_card_support (hK : 2 ≤ K) (ℓ : Option (Fin m × Fin (K - 1)) → ℝ)
    (hnn : ∀ u : Fin m → Fin K, 0 ≤ ℓ ⬝ᵥ locState u)
    (hne : ∃ u : Fin m → Fin K, ℓ ⬝ᵥ locState u ≠ 0)
    (hcard : K ^ m = K * (Finset.univ.filter fun u : Fin m → Fin K => ℓ ⬝ᵥ locState u ≠ 0).card) :
    ∃ c : ℝ, 0 < c ∧ ∃ (x : Fin m) (s : Fin K), ℓ = c • locEffect x s :=
  (loc_support hK ℓ hnn hne).2 hcard

end BoxworldK
