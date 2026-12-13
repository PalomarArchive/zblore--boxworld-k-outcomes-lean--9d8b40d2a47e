/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Basic

/-!
# The norm bound on the maximal tensor product (C2K)

Assume every system has at least one measurement and at least two outcomes. Group the indices by
their *pattern*, the measurements they choose (`pat`). For a state of the maximal tensor product,
the sum of the squares of the coordinates with a given pattern is a quadratic form in the table of
a compatible setting (`patSum_eq`), and it is at most the weight of the pattern, the product of
`K i - 1` over the systems in the pattern (`patSum_le`). The weights sum to the number of
coordinates (`sum_patWt`). So the squared norm of a state of the maximal tensor product is at most
the number of coordinates (`dotProduct_self_le`), and the bound is attained only by pure product
states (`exists_prodState_of_dotProduct_self_eq`).
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

/-! ### One system -/

/-- The weight of a local pattern: `1` if the system is left out, `K - 1` otherwise. -/
def wt (K : ℕ) {m : ℕ} (o : Option (Fin m)) : ℝ := o.elim 1 fun _ => (K : ℝ) - 1

/-- The local kernel of a pattern: `1` if the system is left out, `K δ_bc - 1` otherwise. -/
def kern (K : ℕ) {m : ℕ} (o : Option (Fin m)) (b c : Fin K) : ℝ :=
  o.elim 1 fun _ => (if b = c then (K : ℝ) else 0) - 1

@[simp] lemma wt_none (K m : ℕ) : wt K (none : Option (Fin m)) = 1 := rfl

@[simp] lemma wt_some (K : ℕ) {m : ℕ} (z : Fin m) : wt K (some z) = (K : ℝ) - 1 := rfl

@[simp] lemma kern_none {K : ℕ} (m : ℕ) (b c : Fin K) : kern K (none : Option (Fin m)) b c = 1 :=
  rfl

@[simp] lemma kern_some {K m : ℕ} (z : Fin m) (b c : Fin K) :
    kern K (some z) b c = (if b = c then (K : ℝ) else 0) - 1 := rfl

lemma abs_kern_le {K m : ℕ} (hK : 2 ≤ K) (o : Option (Fin m)) (b c : Fin K) :
    |kern K o b c| ≤ wt K o := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rcases o with _ | z
  · simp
  · simp only [kern_some, wt_some]
    split_ifs
    · exact le_of_eq (abs_of_nonneg (by linarith))
    · norm_num
      linarith

/-- Summing the products of two coordinate functions over the local indices of a pattern gives
the kernel of the pattern (by completeness of the basis). -/
lemma sum_coef_pat {m K : ℕ} (hK : 0 < K) (P : Option (Fin m)) (b c : Fin K) :
    ∑ o : Option (Fin m × Fin (K - 1)),
      (if o.map Prod.fst = P then coef o b * coef o c else 0) = kern K P b c := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  rcases P with _ | z0
  · simp
  · have h0 : (if Option.map Prod.fst (none : Option (Fin m × Fin (K - 1))) = some z0 then
        coef (none : Option (Fin m × Fin (K - 1))) b *
          coef (none : Option (Fin m × Fin (K - 1))) c else (0 : ℝ)) = 0 := by simp
    have h1 : ∀ z : Fin m, ∑ k : Fin (K - 1),
        (if Option.map Prod.fst (some (z, k)) = some z0 then
          coef (some (z, k)) b * coef (some (z, k)) c else (0 : ℝ)) =
        if z = z0 then ∑ k : Fin (K - 1), basisFn K k b * basisFn K k c else 0 := by
      intro z
      by_cases hz : z = z0
      · simp [hz]
      · simp [hz]
    rw [h0, zero_add, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), sum_basisFn_mul_basisFn hK, kern_some]

/-! ### Patterns -/

variable {N : ℕ} {d K : Fin N → ℕ}

/-- The measurement part of an index. -/
def pat (J : Idx d K) : (i : Fin N) → Option (Fin (d i)) := fun i => (J i).map Prod.fst

/-- The sum of the squares of the coordinates with a given pattern. -/
def patSum (y : Idx d K → ℝ) (P : (i : Fin N) → Option (Fin (d i))) : ℝ :=
  ∑ J : Idx d K, if pat J = P then y J * y J else 0

/-- The weight of a pattern. -/
def patWt (K : Fin N → ℕ) (P : (i : Fin N) → Option (Fin (d i))) : ℝ := ∏ i, wt (K i) (P i)

/-- A setting compatible with a pattern. -/
def extP (hd : ∀ i, 0 < d i) (P : (i : Fin N) → Option (Fin (d i))) : Setting d :=
  fun i => (P i).getD ⟨0, hd i⟩

lemma extP_spec (hd : ∀ i, 0 < d i) (P : (i : Fin N) → Option (Fin (d i))) :
    ∀ i z, P i = some z → z = extP hd P i := by
  intro i z h
  simp [extP, h]

lemma sum_patSum (y : Idx d K → ℝ) :
    ∑ P : (i : Fin N) → Option (Fin (d i)), patSum y P = y ⬝ᵥ y := by
  unfold patSum
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, dotProduct]

/-- **The pattern sum as a quadratic form in a table.** For a setting `x` compatible with the
pattern `P`, the sum of the squares of the coordinates with pattern `P` is
`∑ s t, p s * p t * ∏ i, kern (P i) (s i) (t i)`, where `p` is the table of `x`. -/
lemma patSum_eq (hK : ∀ i, 0 < K i) (y : Idx d K → ℝ) (x : Setting d)
    (P : (i : Fin N) → Option (Fin (d i))) (hP : ∀ i z, P i = some z → z = x i) :
    patSum y P = ∑ s : Outcome K, ∑ t : Outcome K,
      (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * ∏ i, kern (K i) (P i) (s i) (t i) := by
  have hterm : ∀ J : Idx d K, (if pat J = P then y J * y J else 0) =
      ∑ s : Outcome K, ∑ t : Outcome K, (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) *
        ∏ i, (if (J i).map Prod.fst = P i then coef (J i) (s i) * coef (J i) (t i) else 0) := by
    intro J
    by_cases hJ : pat J = P
    · have hc : Compat x J := fun i p hp => hP i p.1 (by rw [← hJ]; simp [pat, hp])
      have hJi : ∀ i, (J i).map Prod.fst = P i := fun i => congrFun hJ i
      rw [ite_eq_left hJ, coord_eq_sum hK y x J hc, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [hJi, ite_true, Finset.prod_mul_distrib]
      ring
    · rw [ite_eq_right hJ]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hJ
      symm
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      have h0 : ∏ i, (if (J i).map Prod.fst = P i then coef (J i) (s i) * coef (J i) (t i)
          else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      rw [h0, mul_zero]
  calc patSum y P
      = ∑ J : Idx d K, ∑ s : Outcome K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) *
            ∏ i, (if (J i).map Prod.fst = P i then coef (J i) (s i) * coef (J i) (t i) else 0) :=
        Finset.sum_congr rfl fun J _ => hterm J
    _ = ∑ s : Outcome K, ∑ J : Idx d K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) *
            ∏ i, (if (J i).map Prod.fst = P i then coef (J i) (s i) * coef (J i) (t i) else 0) :=
        Finset.sum_comm
    _ = ∑ s : Outcome K, ∑ t : Outcome K, ∑ J : Idx d K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) *
            ∏ i, (if (J i).map Prod.fst = P i then coef (J i) (s i) * coef (J i) (t i) else 0) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : Outcome K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * ∏ i, kern (K i) (P i) (s i) (t i) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, sum_pi_prod (fun i (o : Option (Fin (d i) × Fin (K i - 1))) =>
          if o.map Prod.fst = P i then coef o (s i) * coef o (t i) else 0)]
        congr 1
        exact Finset.prod_congr rfl fun i _ => sum_coef_pat (hK i) (P i) (s i) (t i)

/-- **C2K for one pattern.** On the maximal tensor product, the sum of the squares of the
coordinates with pattern `P` is at most the weight of `P`. -/
lemma patSum_le (hK : ∀ i, 2 ≤ K i) {y : Idx d K → ℝ} (hy : y ∈ maxTensor d K) (x : Setting d)
    (P : (i : Fin N) → Option (Fin (d i))) (hP : ∀ i z, P i = some z → z = x i) :
    patSum y P ≤ patWt K P := by
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  rw [patSum_eq hK0 y x P hP]
  have hb : ∀ s t : Outcome K, ∏ i, kern (K i) (P i) (s i) (t i) ≤ patWt K P := fun s t => by
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => abs_kern_le (hK i) _ _ _)
  calc ∑ s : Outcome K, ∑ t : Outcome K,
        (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * ∏ i, kern (K i) (P i) (s i) (t i)
      ≤ ∑ s : Outcome K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * patWt K P :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hb s t) (mul_nonneg (hy.2 x s) (hy.2 x t))
    _ = (∑ s : Outcome K, prodEffect x s ⬝ᵥ y) * (∑ t : Outcome K, prodEffect x t ⬝ᵥ y) *
          patWt K P := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = patWt K P := by
        rw [sum_prodEffect_dotProduct hK0 y x, hy.1]
        ring

/-- The weights of the patterns sum to the number of coordinates. -/
lemma sum_patWt (hK : ∀ i, 1 ≤ K i) :
    ∑ P : (i : Fin N) → Option (Fin (d i)), patWt K P = Fintype.card (Idx d K) := by
  unfold patWt
  rw [sum_pi_prod (fun i (o : Option (Fin (d i))) => wt (K i) o), Fintype.card_pi]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_option, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  simp only [wt_none, wt_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast [Nat.cast_sub (hK i)]
  ring

/-- **Step 1 (a), the bound (C2K).** If every system has at least one measurement and at least
two outcomes, the squared norm of a state of the maximal tensor product is at most the number of
coordinates. -/
theorem dotProduct_self_le (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i) {y : Idx d K → ℝ}
    (hy : y ∈ maxTensor d K) : y ⬝ᵥ y ≤ Fintype.card (Idx d K) := by
  rw [← sum_patSum, ← sum_patWt (fun i => by have := hK i; omega)]
  exact Finset.sum_le_sum fun P _ => patSum_le hK hy (extP hd P) P (extP_spec hd P)

/-! ### The equality case -/

/-- The index with measurement `z` and basis function `k` chosen on system `i`, and every other
system left out. -/
def sIdx (i : Fin N) (z : Fin (d i)) (k : Fin (K i - 1)) : Idx d K :=
  Function.update (fun _ => none) i (some (z, k))

lemma compat_sIdx {x : Setting d} {i : Fin N} {z : Fin (d i)} (hz : x i = z) (k : Fin (K i - 1)) :
    Compat x (sIdx i z k) := by
  intro j p hp
  by_cases hj : j = i
  · subst hj
    simp only [sIdx, Function.update_self, Option.some.injEq] at hp
    rw [← hp, hz]
  · simp [sIdx, hj] at hp

lemma prod_coef_sIdx (i : Fin N) (z : Fin (d i)) (k : Fin (K i - 1)) (s : Outcome K) :
    ∏ j, coef (sIdx i z k j) (s j) = basisFn (K i) k (s i) := by
  rw [Finset.prod_eq_single i]
  · simp [sIdx]
  · intro j _ hj
    simp [sIdx, hj]
  · simp

lemma prodState_sIdx (a : Det d K) (i : Fin N) (z : Fin (d i)) (k : Fin (K i - 1)) :
    prodState a (sIdx i z k) = basisFn (K i) k (a i z) := by
  rw [prodState_apply, Finset.prod_eq_single i]
  · simp [sIdx, locState_some]
  · intro j _ hj
    simp [sIdx, hj, locState_none]
  · simp

lemma prodState_injective (hK : ∀ i, 0 < K i) :
    Function.Injective (prodState : Det d K → Idx d K → ℝ) := by
  intro a b h
  funext i z
  apply eq_of_basisFn_eq (hK i)
  intro k
  rw [← prodState_sIdx, ← prodState_sIdx, h]

/-- In a state with every single-system pattern sum at its maximum, two outcomes that differ on
one system are never both possible in a table. -/
lemma table_mul_eq_zero (hK : ∀ i, 2 ≤ K i) {y : Idx d K → ℝ} (hy : y ∈ maxTensor d K)
    (x : Setting d) (i : Fin N)
    (hmax : patSum y (Function.update (fun _ => none) i (some (x i))) =
      patWt K (Function.update (fun _ => none) i (some (x i))))
    (s t : Outcome K) (hst : s i ≠ t i) :
    (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) = 0 := by
  classical
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  set P : (j : Fin N) → Option (Fin (d j)) := Function.update (fun _ => none) i (some (x i))
    with hPdef
  have hPx : ∀ j z, P j = some z → z = x j := by
    intro j z hz
    by_cases hj : j = i
    · subst hj
      simp only [hPdef, Function.update_self, Option.some.injEq] at hz
      exact hz.symm
    · simp [hPdef, hj] at hz
  have e1 := patSum_eq hK0 y x P hPx
  rw [hmax] at e1
  have hker : ∀ s t : Outcome K, ∏ j, kern (K j) (P j) (s j) (t j) =
      (if s i = t i then (K i : ℝ) else 0) - 1 := by
    intro s t
    rw [Finset.prod_eq_single i]
    · simp [hPdef]
    · intro j _ hj
      simp [hPdef, hj]
    · simp
  have hwt : patWt K P = (K i : ℝ) - 1 := by
    unfold patWt
    rw [Finset.prod_eq_single i]
    · simp [hPdef]
    · intro j _ hj
      simp [hPdef, hj]
    · simp
  simp only [hker] at e1
  rw [hwt] at e1
  have hsum1 : ∑ s : Outcome K, ∑ t : Outcome K, (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) = 1 := by
    rw [← Finset.sum_mul_sum, sum_prodEffect_dotProduct hK0 y x, hy.1, one_mul]
  have e2 : ∑ s : Outcome K, ∑ t : Outcome K, (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) *
        ((if s i = t i then (K i : ℝ) else 0) - 1) =
      ((K i : ℝ) - 1) * ∑ s : Outcome K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) -
        (K i : ℝ) * ∑ s : Outcome K, ∑ t : Outcome K,
          (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * (if s i = t i then 0 else 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [e2, hsum1] at e1
  have hKi : (0 : ℝ) < K i := by exact_mod_cast hK0 i
  have e3 : ∑ s : Outcome K, ∑ t : Outcome K,
      (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * (if s i = t i then (0 : ℝ) else 1) = 0 := by
    have h4 : (K i : ℝ) * ∑ s : Outcome K, ∑ t : Outcome K,
        (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * (if s i = t i then (0 : ℝ) else 1) = 0 := by
      linarith
    exact (mul_eq_zero.mp h4).resolve_left hKi.ne'
  have hnn : ∀ s t : Outcome K,
      0 ≤ (prodEffect x s ⬝ᵥ y) * (prodEffect x t ⬝ᵥ y) * (if s i = t i then (0 : ℝ) else 1) :=
    fun s t => mul_nonneg (mul_nonneg (hy.2 x s) (hy.2 x t)) (by split_ifs <;> norm_num)
  have e4 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
    hnn s t).mp e3 s (Finset.mem_univ s)
  have e5 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hnn s t).mp e4 t (Finset.mem_univ t)
  simpa [hst] using e5

/-- **Step 1 (a), the equality case (C2K).** If every system has at least one measurement and at
least two outcomes, a state of the maximal tensor product whose squared norm is the number of
coordinates is a pure product state. -/
theorem exists_prodState_of_dotProduct_self_eq (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    {y : Idx d K → ℝ} (hy : y ∈ maxTensor d K) (h : y ⬝ᵥ y = Fintype.card (Idx d K)) :
    ∃ a : Det d K, y = prodState a := by
  classical
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  have hK1 : ∀ i, 1 ≤ K i := fun i => by have := hK i; omega
  -- every pattern sum is at its maximum
  have hmax : ∀ P, patSum y P = patWt K P := by
    have h1 : ∑ P : (i : Fin N) → Option (Fin (d i)), patSum y P =
        ∑ P : (i : Fin N) → Option (Fin (d i)), patWt K P := by
      rw [sum_patSum, sum_patWt hK1, h]
    have h2 := (Finset.sum_eq_sum_iff_of_le fun P _ =>
      patSum_le hK hy (extP hd P) P (extP_spec hd P)).mp h1
    exact fun P => h2 P (Finset.mem_univ P)
  -- every table is a point mass
  have hpoint : ∀ x : Setting d, ∃ s0 : Outcome K,
      ∀ t, prodEffect x t ⬝ᵥ y = if t = s0 then 1 else 0 := by
    intro x
    have hp1 := sum_prodEffect_dotProduct hK0 y x
    rw [hy.1] at hp1
    obtain ⟨s0, hs0⟩ : ∃ s0, prodEffect x s0 ⬝ᵥ y ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      simp [hall] at hp1
    have hzero : ∀ t, t ≠ s0 → prodEffect x t ⬝ᵥ y = 0 := fun t ht => by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
      have h1 := table_mul_eq_zero hK hy x i (hmax _) t s0 hi
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hs0
    refine ⟨s0, fun t => ?_⟩
    by_cases ht : t = s0
    · subst ht
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single t (fun b _ hb => hzero b hb) (by simp)] at hp1
      exact hp1
    · rw [ite_eq_right ht]
      exact hzero t ht
  choose S hS using hpoint
  -- the coordinates are those of the point masses
  have hcoord : ∀ (x : Setting d) (J : Idx d K), Compat x J → y J = ∏ i, coef (J i) (S x i) := by
    intro x J hJ
    rw [coord_eq_sum hK0 y x J hJ, Finset.sum_eq_single (S x)]
    · rw [hS x (S x), ite_eq_left rfl, mul_one]
    · intro t _ ht
      rw [hS x t, ite_eq_right ht, mul_zero]
    · simp
  -- the outcome of system `i` depends only on the measurement chosen on system `i`
  let ext : (i : Fin N) → Fin (d i) → Setting d := fun i z =>
    Function.update (fun j => ⟨0, hd j⟩) i z
  have hext : ∀ i z, ext i z i = z := fun i z => by simp [ext]
  let a : Det d K := fun i z => S (ext i z) i
  have hcons : ∀ (x : Setting d) (i : Fin N), S x i = a i (x i) := by
    intro x i
    apply eq_of_basisFn_eq (hK0 i)
    intro k
    have h1 := hcoord x (sIdx i (x i) k) (compat_sIdx rfl k)
    have h2 := hcoord (ext i (x i)) (sIdx i (x i) k) (compat_sIdx (hext i (x i)) k)
    rw [prod_coef_sIdx] at h1 h2
    rw [← h1, h2]
  refine ⟨a, funext fun J => ?_⟩
  obtain ⟨x, hx⟩ := exists_compat hd J
  rw [hcoord x J hx, prodState_of_compat a hx]
  exact Finset.prod_congr rfl fun i _ => by rw [hcons]

end BoxworldK
