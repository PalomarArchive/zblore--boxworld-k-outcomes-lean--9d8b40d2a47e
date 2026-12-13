/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Split

/-!
# The support lemma

**C3K.** Let every system have at least two outcomes, and let `v` be a functional that is
nonnegative on the pure product states of `N` systems and not identically zero there. Let `m` be
the number of pure product states on which `v` is nonzero. Then
`∏ i, K i ^ d i ≤ (∏ i, K i) * m`, and if equality holds, `v` is a positive multiple of a product
effect (`support_lemma`). When every `d i ≥ 1` this is the bound `m ≥ ∏ i, K i ^ (d i - 1)` with
its equality case. The proof is by induction on the number of systems, splitting off the first.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

/-- The statement of the support lemma for given numbers of measurements and outcomes. -/
def SupportStatement {N : ℕ} (d K : Fin N → ℕ) : Prop :=
  ∀ v : Idx d K → ℝ, (∀ a : Det d K, 0 ≤ v ⬝ᵥ prodState a) →
    (∃ a : Det d K, v ⬝ᵥ prodState a ≠ 0) →
    ∏ i, K i ^ d i ≤
        (∏ i, K i) * (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card ∧
      (∏ i, K i ^ d i =
          (∏ i, K i) * (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card →
        ∃ c : ℝ, 0 < c ∧ ∃ (x : Setting d) (s : Outcome K), v = c • prodEffect x s)

lemma supportStatement_zero (d K : Fin 0 → ℕ) : SupportStatement d K := by
  intro v hnn hne
  obtain ⟨a, ha⟩ := hne
  have hdot : ∀ (w : Idx d K → ℝ) (b : Det d K), w ⬝ᵥ prodState b = w (fun i => i.elim0) :=
    fun w b => by
      rw [dotProduct, Fintype.sum_eq_single (fun i => i.elim0 : Idx d K)]
      · simp [prodState_apply]
      · intro J hJ
        exact absurd (funext fun i => i.elim0) hJ
  have hall : ∀ b : Det d K, v ⬝ᵥ prodState b ≠ 0 := fun b => by
    rw [hdot] at ha ⊢
    exact ha
  have hcard : (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card = 1 := by
    rw [Finset.filter_true_of_mem fun b _ => hall b, Finset.card_univ]
    exact Fintype.card_eq_one_iff.mpr ⟨fun i => i.elim0, fun b => funext fun i => i.elim0⟩
  rw [hcard]
  refine ⟨by simp, fun _ => ⟨v (fun i => i.elim0), ?_, fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
  · have h1 := hnn a
    rw [hdot] at h1 ha
    exact lt_of_le_of_ne h1 (Ne.symm ha)
  · funext J
    rw [show J = fun i => i.elim0 from funext fun i => i.elim0]
    simp [prodEffect_apply]

variable {N : ℕ} {d K : Fin (N + 1) → ℕ}

/-- The pure states of the first system on which a functional is nonzero, for a fixed pure product
state `a'` of the other systems. -/
def blockSupport (v : Idx d K → ℝ) (a' : Det (fun i => d i.succ) (fun i => K i.succ)) :
    Finset (Fin (d 0) → Fin (K 0)) :=
  Finset.univ.filter fun u => blockVec v a' ⬝ᵥ locState u ≠ 0

lemma card_support_succ (v : Idx d K → ℝ) :
    (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card =
      ∑ a' : Det (fun i => d i.succ) (fun i => K i.succ), (blockSupport v a').card := by
  rw [Finset.card_filter, sum_det_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [blockSupport, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [blockVec_dot]

lemma supportStatement_succ (hK : ∀ i, 2 ≤ K i)
    (ih : SupportStatement (fun i => d i.succ) (fun i => K i.succ)) : SupportStatement d K := by
  intro v hnn hne
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  have hK0' : ∀ i : Fin N, 0 < K i.succ := fun i => hK0 i.succ
  obtain ⟨us, as', ha'⟩ : ∃ (us : Fin (d 0) → Fin (K 0))
      (as' : Det (fun i => d i.succ) (fun i => K i.succ)),
      v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons us as') ≠ 0 := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a 0, fun i => a i.succ, by rwa [cons_zero_tail a]⟩
  have hnn' : ∀ (u : Fin (d 0) → Fin (K 0)) (a' : Det (fun i => d i.succ) (fun i => K i.succ)),
      0 ≤ v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') := fun u a' => hnn _
  -- the support of the slice at `us`
  obtain ⟨B, hB⟩ : ∃ B : Finset (Det (fun i => d i.succ) (fun i => K i.succ)),
      B = Finset.univ.filter fun a' => sliceVec v us ⬝ᵥ prodState a' ≠ 0 := ⟨_, rfl⟩
  have hmemB : ∀ a', a' ∈ B ↔ v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons us a') ≠ 0 :=
    fun a' => by
      rw [hB, Finset.mem_filter, sliceVec_dot]
      simp
  have hasB : as' ∈ B := (hmemB as').mpr ha'
  obtain ⟨ih1, ih2⟩ := ih (sliceVec v us) (fun a' => by rw [sliceVec_dot]; exact hnn' us a')
    ⟨as', by rw [sliceVec_dot]; exact ha'⟩
  rw [← hB] at ih1 ih2
  have hblock : ∀ a' ∈ B, K 0 ^ d 0 ≤ K 0 * (blockSupport v a').card := fun a' ha'B =>
    pow_le_card_support_loc (hK 0) (blockVec v a')
      (fun u => by rw [blockVec_dot]; exact hnn' u a')
      ⟨us, by rw [blockVec_dot]; exact (hmemB a').mp ha'B⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ,
      T = ∑ a' : Det (fun i => d i.succ) (fun i => K i.succ), (blockSupport v a').card :=
    ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ TB : ℕ, TB = ∑ a' ∈ B, (blockSupport v a').card := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℕ, P' = ∏ i : Fin N, K i.succ ^ d i.succ := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℕ, Q' = ∏ i : Fin N, K i.succ := ⟨_, rfl⟩
  have hQpos : 0 < Q' := by
    rw [hQ']
    exact Finset.prod_pos fun i _ => hK0' i
  have hApos : 0 < K 0 ^ d 0 := pow_pos (hK0 0) _
  have I1 : TB ≤ T := by
    rw [hT, hTB]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ B)
  have I2 : B.card * K 0 ^ d 0 ≤ K 0 * TB := by
    rw [hTB, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hblock
  have ih1' : P' ≤ Q' * B.card := by rw [hP', hQ']; exact ih1
  rw [card_support_succ, ← hT, Fin.prod_univ_succ, Fin.prod_univ_succ, ← hP', ← hQ']
  have hA_B : K 0 ^ d 0 * P' ≤ K 0 ^ d 0 * (Q' * B.card) := Nat.mul_le_mul_left _ ih1'
  have hB_C : Q' * (B.card * K 0 ^ d 0) ≤ Q' * (K 0 * TB) := Nat.mul_le_mul_left _ I2
  have hC_D : Q' * (K 0 * TB) ≤ Q' * (K 0 * T) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ I1)
  have eAB : K 0 ^ d 0 * (Q' * B.card) = Q' * (B.card * K 0 ^ d 0) := by ring
  have eD : Q' * (K 0 * T) = K 0 * Q' * T := by ring
  refine ⟨by rw [← eD]; exact hA_B.trans ((le_of_eq eAB).trans (hB_C.trans hC_D)), fun hE => ?_⟩
  -- the equality case: every inequality above is an equality
  have hE' : K 0 ^ d 0 * P' = Q' * (K 0 * T) := by rw [eD]; exact hE
  have e3 : P' = Q' * B.card := by
    have h1 : K 0 ^ d 0 * P' = K 0 ^ d 0 * (Q' * B.card) :=
      le_antisymm hA_B (by rw [hE', eAB]; exact hB_C.trans hC_D)
    exact Nat.eq_of_mul_eq_mul_left hApos h1
  have e3' : ∏ i : Fin N, K i.succ ^ d i.succ = (∏ i : Fin N, K i.succ) * B.card := by
    rw [← hP', ← hQ']; exact e3
  have e2 : B.card * K 0 ^ d 0 = K 0 * TB := by
    have h1 : Q' * (B.card * K 0 ^ d 0) = Q' * (K 0 * TB) :=
      le_antisymm hB_C (by rw [← eAB, ← e3, hE']; exact hC_D)
    exact Nat.eq_of_mul_eq_mul_left hQpos h1
  have e1 : TB = T := by
    have h1 : Q' * (K 0 * TB) = Q' * (K 0 * T) :=
      le_antisymm hC_D (by rw [← e2, ← eAB, ← e3, hE'])
    have h2 := Nat.eq_of_mul_eq_mul_left hQpos h1
    exact Nat.eq_of_mul_eq_mul_left (hK0 0) h2
  -- outside `B` the functional vanishes
  have hout : ∀ a', a' ∉ B → ∀ u, v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') = 0 := by
    intro a' ha'B u
    by_contra hne0
    have hmem : u ∈ blockSupport v a' := by
      rw [blockSupport, Finset.mem_filter, blockVec_dot]
      exact ⟨Finset.mem_univ _, hne0⟩
    have hpos : 0 < (blockSupport v a').card := Finset.card_pos.mpr ⟨u, hmem⟩
    have hle : (blockSupport v a').card + TB ≤ T := by
      rw [hT, hTB, ← Finset.sum_insert (f := fun b => (blockSupport v b).card) ha'B]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  -- inside `B` every block is tight
  have hin : ∀ a' ∈ B, K 0 ^ d 0 = K 0 * (blockSupport v a').card := by
    have hsum : ∑ _a' ∈ B, K 0 ^ d 0 = ∑ a' ∈ B, K 0 * (blockSupport v a').card := by
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← hTB]
      exact e2
    exact (Finset.sum_eq_sum_iff_of_le hblock).mp hsum
  -- every slice is a multiple of the indicator of `B`
  have hX : ∀ (u : Fin (d 0) → Fin (K 0)) (a' : Det (fun i => d i.succ) (fun i => K i.succ)),
      v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a') =
        if a' ∈ B then v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u as') else 0 := by
    intro u a'
    by_cases hslice : ∃ a'', v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u a'') ≠ 0
    · obtain ⟨a'', ha''⟩ := hslice
      obtain ⟨j1, j2⟩ := ih (sliceVec v u) (fun b => by rw [sliceVec_dot]; exact hnn' u b)
        ⟨a'', by rw [sliceVec_dot]; exact ha''⟩
      obtain ⟨Su, hSu⟩ : ∃ Su : Finset (Det (fun i => d i.succ) (fun i => K i.succ)),
          Su = Finset.univ.filter fun b => sliceVec v u ⬝ᵥ prodState b ≠ 0 := ⟨_, rfl⟩
      rw [← hSu] at j1 j2
      have hsub : Su ⊆ B := by
        intro b hb
        by_contra hbB
        rw [hSu, Finset.mem_filter, sliceVec_dot] at hb
        exact hb.2 (hout b hbB u)
      have hcardle : B.card ≤ Su.card := by
        have h1 : Q' * B.card ≤ Q' * Su.card := by rw [← e3, hP', hQ']; exact j1
        exact Nat.le_of_mul_le_mul_left h1 hQpos
      have hSuB : Su = B := Finset.eq_of_subset_of_card_le hsub hcardle
      obtain ⟨c, hc, x', s', hv⟩ := j2 (by rw [hSuB]; exact e3')
      have hval : ∀ b : Det (fun i => d i.succ) (fun i => K i.succ),
          v ⬝ᵥ prodState (d := d) (K := K) (Fin.cons u b) =
            c * (if ∀ i, b i (x' i) = s' i then 1 else 0) := fun b => by
        rw [← sliceVec_dot, hv, smul_dotProduct, prodEffect_dotProduct_prodState hK0',
          smul_eq_mul]
      have hface : ∀ b : Det (fun i => d i.succ) (fun i => K i.succ),
          b ∈ B ↔ ∀ i, b i (x' i) = s' i := fun b => by
        rw [← hSuB, hSu, Finset.mem_filter, sliceVec_dot, hval]
        by_cases hb : ∀ i, b i (x' i) = s' i
        · simp [hb, hc.ne']
        · simp [hb]
      rw [hval a', hval as']
      by_cases h1 : a' ∈ B
      · simp [h1, (hface a').mp h1, (hface as').mp hasB]
      · have h2 : ¬ ∀ i, a' i (x' i) = s' i := fun h => h1 ((hface a').mpr h)
        simp [h1, h2]
    · simp only [not_exists, not_not] at hslice
      rw [hslice a', hslice as']
      simp
  -- the slice at `us` is a multiple of a product effect, whose face is `B`
  obtain ⟨c', hc', x', s', hv'⟩ := ih2 e3'
  have hface : ∀ b : Det (fun i => d i.succ) (fun i => K i.succ),
      b ∈ B ↔ ∀ i, b i (x' i) = s' i := fun b => by
    rw [hmemB, ← sliceVec_dot, hv', smul_dotProduct, prodEffect_dotProduct_prodState hK0',
      smul_eq_mul]
    by_cases hb : ∀ i, b i (x' i) = s' i
    · simp [hb, hc'.ne']
    · simp [hb]
  -- the block at `as'` is a multiple of an outcome effect
  obtain ⟨c, hc, x₀, s₀, hℓ⟩ := eq_smul_locEffect_of_card_support (hK 0) (blockVec v as')
    (fun u => by rw [blockVec_dot]; exact hnn' u as') ⟨us, by rw [blockVec_dot]; exact ha'⟩
    (hin as' hasB)
  refine ⟨c, hc, Fin.cons x₀ x', Fin.cons s₀ s', ?_⟩
  apply eq_of_dot_prodState_eq hK0
  intro b
  rw [← cons_zero_tail b, hX, smul_dotProduct, prodEffect_cons_dot, smul_eq_mul,
    prodEffect_dotProduct_prodState hK0', ← blockVec_dot, hℓ, smul_dotProduct, smul_eq_mul]
  by_cases hb : (fun i => b i.succ : Det (fun i => d i.succ) (fun i => K i.succ)) ∈ B
  · simp [hb, (hface _).mp hb]
  · have h2 : ¬ ∀ i, b i.succ (x' i) = s' i := fun h => hb ((hface _).mpr h)
    simp [hb, h2]

/-- **C3K, the support lemma.** -/
theorem support_lemma : ∀ {N : ℕ} (d K : Fin N → ℕ), (∀ i, 2 ≤ K i) → SupportStatement d K := by
  intro N
  induction N with
  | zero => exact fun d K _ => supportStatement_zero d K
  | succ N ih => exact fun d K hK => supportStatement_succ hK (ih _ _ fun i => hK i.succ)

end BoxworldK
