/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK
public import Solution

/-!
# Controls

Direct checks of the definitions and of the hypotheses of the theorems. Only `cyclic_permutes`
uses the theorems; every other check is proved without them.

* `hypotheses_id_maxTensor`, `hypotheses_id_range`: for every `d` and every `K` with at least one
  outcome per system, the hypotheses of `reversible_map_of_composite` on `Ω` and `g` are met by
  the identity map with `Ω` the maximal tensor product, and with `Ω` the bare set of pure product
  states.
* `relabelMap`, `relabelMap_hypotheses`, `relabelMap_ne_refl`: permuting the outcomes of the
  measurements (`relabel`) is induced by a linear bijection of the ambient space, built from the
  tight frame of pure product states (`frameMat`), which sends every pure product state to a pure
  product state. `cyclic_hypotheses`: the cyclic permutation of the outcomes of one measurement of
  one system gives such a map that is not the identity. So the hypotheses of the theorems are met
  by maps other than the identity. `cyclic_permutes` applies `prodStates_permuted` and
  `prodEffects_permuted` to that map, as an end-to-end use of the statements.
* `hd_needed`, `hd_needed_example`: if some system has no measurement and there is an index other
  than the all-`none` one (some system has a measurement and at least two outcomes), doubling every coordinate other than the normalisation satisfies the two
  inclusion hypotheses and does not preserve the inner product. The example has two outcomes per
  system, with one zero-measurement system and one classical bit. Thus the hypothesis that every
  system has a measurement cannot be dropped from `prodStates_permuted`. This reflects the
  definition of `maxTensor` when there is no joint setting, not a failure of the mathematics for a
  one-point system.
* `zero_outcomes_fails`: with a system that has a measurement and no outcome, the hypotheses are
  empty and the first conclusion fails, so `K i = 0` must be excluded. `K i = 1` is not known to
  fail: a one-outcome system is a one-point factor and can be omitted mathematically; that
  reduction is not formalised here, and the theorems assume `2 ≤ K i`.
* `shrinkMap`, `h₂_needed`, `h₂_needed_example`: with positive outcome counts, the contraction
  towards the centre sends every pure product state into the maximal tensor product. If there is a
  coordinate other than the normalisation coordinate, it does not preserve the inner product; the
  one-bit example therefore shows that the hypothesis on the inverse cannot be dropped.
* `pr3_mem_maxTensor`, `pr3_not_mem_convexHull`: for two systems with two measurements of three
  outcomes each, the three-outcome Popescu-Rohrlich box (outcomes `a`, `b` with
  `b - a = x y mod 3`, each such pair with probability `1/3`) is in the maximal tensor product and
  not in the convex hull of the pure product states: a Bell functional is at most `3` on the pure
  product states and `4` on it. So the maximal tensor product strictly contains the minimal one.
  The set consisting of the pure product states together with this box satisfies the hypotheses
  on `Ω` (`hypotheses_with_pr3`); it is not contained in their convex hull.
-/

open Matrix

noncomputable section

namespace BoxworldK.Control

open BoxworldK

variable {N : ℕ} {d K : Fin N → ℕ}

theorem hypotheses_id_maxTensor (hK : ∀ i, 0 < K i) :
    (∀ a : Det d K, prodState a ∈ maxTensor d K) ∧ maxTensor d K ⊆ maxTensor d K ∧
      (LinearEquiv.refl ℝ (Idx d K → ℝ)) '' maxTensor d K = maxTensor d K :=
  ⟨prodState_mem_maxTensor hK, subset_rfl, by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun h => ⟨y, h, rfl⟩⟩⟩

theorem hypotheses_id_range (hK : ∀ i, 0 < K i) :
    (∀ a : Det d K, prodState a ∈ Set.range (prodState : Det d K → Idx d K → ℝ)) ∧
      Set.range (prodState : Det d K → Idx d K → ℝ) ⊆ maxTensor d K ∧
      (LinearEquiv.refl ℝ (Idx d K → ℝ)) '' Set.range (prodState : Det d K → Idx d K → ℝ) =
        Set.range (prodState : Det d K → Idx d K → ℝ) :=
  ⟨fun a => ⟨a, rfl⟩, by rintro _ ⟨a, rfl⟩; exact prodState_mem_maxTensor hK a, by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun h => ⟨y, h, rfl⟩⟩⟩

/-! ### Relabelling the outcomes: maps other than the identity -/

/-- Relabel the outcomes: `τ i z` permutes the outcomes of measurement `z` of system `i`. -/
def relabel (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) : Equiv.Perm (Det d K) where
  toFun a := fun i z => τ i z (a i z)
  invFun a := fun i z => (τ i z).symm (a i z)
  left_inv a := by funext i z; simp
  right_inv a := by funext i z; simp

lemma locState_dot_locState {m k : ℕ} (hk : 0 < k) (u u' : Fin m → Fin k) :
    locState u ⬝ᵥ locState u' = 1 + ∑ x, ((if u x = u' x then (k : ℝ) else 0) - 1) := by
  rw [dotProduct, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [locState_none, locState_some, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun x _ => sum_basisFn_mul_basisFn hk (u x) (u' x)

/-- Relabelling preserves the inner products of the pure product states. -/
lemma prodState_dot_relabel (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) (a b : Det d K) :
    prodState (relabel τ a) ⬝ᵥ prodState (relabel τ b) = prodState a ⬝ᵥ prodState b := by
  simp only [prodState, tprod_dotProduct_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [locState_dot_locState (hK i), locState_dot_locState (hK i)]
  simp [relabel]

lemma prodState_dot_relabel_symm (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) (a b : Det d K) :
    prodState ((relabel τ).symm a) ⬝ᵥ prodState ((relabel τ).symm b) =
      prodState a ⬝ᵥ prodState b := by
  rw [← prodState_dot_relabel hK τ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The matrix built from the tight frame of pure product states and an assignment map `ρ`. When
the outcome counts are positive and `ρ` is a permutation preserving the inner products of the pure
product states, it sends `prodState a` to `prodState (ρ a)` (`frameMat_mulVec_prodState`). -/
def frameMat (ρ : Det d K → Det d K) : Matrix (Idx d K) (Idx d K) ℝ :=
  fun J J' => (nDet d K)⁻¹ * ∑ a, prodState (ρ a) J * prodState a J'

lemma frameMat_mulVec (ρ : Det d K → Det d K) (y : Idx d K → ℝ) (J : Idx d K) :
    (frameMat ρ *ᵥ y) J = (nDet d K)⁻¹ * ∑ a, (prodState a ⬝ᵥ y) * prodState (ρ a) J := by
  simp only [Matrix.mulVec, dotProduct, frameMat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun J' _ => by ring

lemma frameMat_mulVec_prodState (hK : ∀ i, 0 < K i) (ρ : Equiv.Perm (Det d K))
    (hρ : ∀ a b, prodState (ρ a) ⬝ᵥ prodState (ρ b) = prodState a ⬝ᵥ prodState b)
    (b : Det d K) : frameMat ρ *ᵥ prodState b = prodState (ρ b) := by
  funext J
  rw [frameMat_mulVec]
  have h1 : ∑ a, (prodState a ⬝ᵥ prodState b) * prodState (ρ a) J =
      ∑ a, (prodState (ρ b) ⬝ᵥ prodState a) * prodState a J := by
    rw [← Equiv.sum_comp ρ (fun a => (prodState (ρ b) ⬝ᵥ prodState a) * prodState a J)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hρ, dotProduct_comm]
  rw [h1, sum_dot_mul_prodState, ← mul_assoc, inv_mul_cancel₀ (nDet_pos hK).ne', one_mul]

/-- Two linear maps that agree on the pure product states are equal. -/
lemma linearMap_eq_of_prodState (hK : ∀ i, 0 < K i)
    (L1 L2 : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ)) (h : ∀ a, L1 (prodState a) = L2 (prodState a)) :
    L1 = L2 := by
  have hframe : ∀ y : Idx d K → ℝ,
      y = (nDet d K)⁻¹ • ∑ a, (y ⬝ᵥ prodState a) • prodState a := by
    intro y
    funext J
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [sum_dot_mul_prodState, ← mul_assoc, inv_mul_cancel₀ (nDet_pos hK).ne', one_mul]
  refine LinearMap.ext fun y => ?_
  rw [hframe y]
  simp only [map_smul, map_sum, h]

/-- The linear bijection that relabels the outcomes. -/
def relabelMap (hK : ∀ i, 0 < K i) (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) :
    (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ) :=
  LinearEquiv.ofLinearMap (frameMat (relabel τ)).mulVecLin (frameMat (relabel τ).symm).mulVecLin
    (linearMap_eq_of_prodState hK _ _ fun a => by
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        frameMat_mulVec_prodState hK _ (prodState_dot_relabel_symm hK τ),
        frameMat_mulVec_prodState hK _ (prodState_dot_relabel hK τ), Equiv.apply_symm_apply,
        LinearMap.id_apply])
    (linearMap_eq_of_prodState hK _ _ fun a => by
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        frameMat_mulVec_prodState hK _ (prodState_dot_relabel hK τ),
        frameMat_mulVec_prodState hK _ (prodState_dot_relabel_symm hK τ), Equiv.symm_apply_apply,
        LinearMap.id_apply])

lemma relabelMap_prodState (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) (a : Det d K) :
    relabelMap hK τ (prodState a) = prodState (relabel τ a) := by
  rw [relabelMap, LinearEquiv.coe_ofLinearMap, Matrix.mulVecLin_apply,
    frameMat_mulVec_prodState hK _ (prodState_dot_relabel hK τ)]

lemma relabelMap_symm_prodState (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) (a : Det d K) :
    (relabelMap hK τ).symm (prodState a) = prodState ((relabel τ).symm a) := by
  rw [relabelMap, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Matrix.mulVecLin_apply,
    frameMat_mulVec_prodState hK _ (prodState_dot_relabel_symm hK τ)]

/-- A relabelling of the outcomes and its inverse send every pure product state into the maximal
tensor product. -/
theorem relabelMap_hypotheses (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) :
    (∀ a : Det d K, relabelMap hK τ (prodState a) ∈ maxTensor d K) ∧
      ∀ a : Det d K, (relabelMap hK τ).symm (prodState a) ∈ maxTensor d K :=
  ⟨fun a => by rw [relabelMap_prodState]; exact prodState_mem_maxTensor hK _,
    fun a => by rw [relabelMap_symm_prodState]; exact prodState_mem_maxTensor hK _⟩

/-- A relabelling that moves some outcome is not the identity. -/
theorem relabelMap_ne_refl (hK : ∀ i, 0 < K i)
    (τ : (i : Fin N) → Fin (d i) → Equiv.Perm (Fin (K i))) (i : Fin N) (z : Fin (d i))
    (h : τ i z ≠ 1) : relabelMap hK τ ≠ LinearEquiv.refl ℝ (Idx d K → ℝ) := by
  intro hg
  obtain ⟨b, hb⟩ : ∃ b, τ i z b ≠ b := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact h (Equiv.ext hall)
  let a : Det d K :=
    Function.update (fun j _ => ⟨0, hK j⟩) i (Function.update (fun _ => ⟨0, hK i⟩) z b)
  have h1 : prodState (relabel τ a) = prodState a := by
    rw [← relabelMap_prodState hK τ a, hg]
    rfl
  have h2 := congrFun (congrFun (prodState_injective hK h1) i) z
  have h3 : relabel τ a i z = τ i z b := by simp [relabel, a]
  have h4 : a i z = b := by simp [a]
  rw [h3, h4] at h2
  exact hb h2

/-- The cyclic permutation of the outcomes of measurement `z` of system `i`, and no other. -/
def cycOne (i : Fin N) (z : Fin (d i)) : (j : Fin N) → Fin (d j) → Equiv.Perm (Fin (K j)) :=
  fun j x => if (⟨j, x⟩ : (j : Fin N) × Fin (d j)) = ⟨i, z⟩ then finRotate (K j) else 1

lemma pos_of_two_le (hK : ∀ i, 2 ≤ K i) : ∀ i, 0 < K i := fun i => by have := hK i; omega

/-- **A reversible map other than the identity.** Cycling the outcomes of one measurement of one
system meets the hypotheses of the theorems and is not the identity. -/
theorem cyclic_hypotheses (hK : ∀ i, 2 ≤ K i) (i : Fin N) (z : Fin (d i)) :
    (∀ a : Det d K, relabelMap (pos_of_two_le hK) (cycOne i z) (prodState a) ∈ maxTensor d K) ∧
      (∀ a : Det d K,
        (relabelMap (pos_of_two_le hK) (cycOne i z)).symm (prodState a) ∈ maxTensor d K) ∧
      relabelMap (pos_of_two_le hK) (cycOne i z) ≠ LinearEquiv.refl ℝ (Idx d K → ℝ) := by
  refine ⟨(relabelMap_hypotheses _ _).1, (relabelMap_hypotheses _ _).2,
    relabelMap_ne_refl _ _ i z ?_⟩
  have h1 : cycOne (K := K) i z i z = finRotate (K i) := by simp [cycOne]
  rw [h1]
  exact (isCycle_finRotate_of_le (hK i)).ne_one

/-- **The theorems applied to a map other than the identity.** For the cyclic permutation of the
outcomes of one measurement, `prodStates_permuted` and `prodEffects_permuted` give a permutation
of the pure product states and a permutation of the product effects. -/
theorem cyclic_permutes (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i) (i : Fin N) (z : Fin (d i)) :
    (∃ π : Equiv.Perm (Det d K), ∀ a : Det d K,
      relabelMap (pos_of_two_le hK) (cycOne i z) (prodState a) = prodState (π a)) ∧
    ∃ σ : Equiv.Perm (Setting d × Outcome K),
      ∀ (x : Setting d) (s : Outcome K) (y : Idx d K → ℝ),
        prodEffect x s ⬝ᵥ (relabelMap (pos_of_two_le hK) (cycOne i z)).symm y =
          prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y :=
  ⟨(prodStates_permuted d K hd hK _ (cyclic_hypotheses hK i z).1
      (cyclic_hypotheses hK i z).2.1).2,
    prodEffects_permuted d K hd hK _ (cyclic_hypotheses hK i z).1 (cyclic_hypotheses hK i z).2.1⟩

/-! ### The hypothesis that every system has a measurement -/

/-- A diagonal linear bijection. -/
def diagEquiv (c c' : Idx d K → ℝ) (h : ∀ J, c J * c' J = 1) :
    (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ) where
  toFun y := fun J => c J * y J
  invFun y := fun J => c' J * y J
  map_add' y z := by funext J; simp [mul_add]
  map_smul' r y := by funext J; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv y := by funext J; simp only; rw [← mul_assoc, mul_comm (c' J), h, one_mul]
  right_inv y := by funext J; simp only; rw [← mul_assoc, h, one_mul]

/-- The coefficients of the map that doubles every coordinate other than the normalisation. -/
def scaleCoef (J : Idx d K) : ℝ := if J = fun _ => none then 1 else 2

/-- The coefficients of its inverse. -/
def scaleCoefInv (J : Idx d K) : ℝ := if J = fun _ => none then 1 else 1 / 2

/-- Double every coordinate other than the normalisation. -/
def scaleMap : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ) :=
  diagEquiv scaleCoef scaleCoefInv fun J => by
    unfold scaleCoef scaleCoefInv; split_ifs <;> norm_num

theorem hd_needed {i : Fin N} (hi : d i = 0) (J : Idx d K) (hJ : J ≠ fun _ => none) :
    (∀ a : Det d K, scaleMap (prodState a) ∈ maxTensor d K) ∧
      (∀ a : Det d K, (scaleMap (d := d) (K := K)).symm (prodState a) ∈ maxTensor d K) ∧
      ¬ ∀ y z : Idx d K → ℝ, scaleMap y ⬝ᵥ scaleMap z = y ⬝ᵥ z := by
  rw [maxTensor_of_eq_zero hi]
  refine ⟨fun a => ?_, fun a => ?_, fun h => ?_⟩
  · show scaleCoef (fun _ => none) * prodState a (fun _ => none) = 1
    simp [scaleCoef]
  · show scaleCoefInv (fun _ => none) * prodState a (fun _ => none) = 1
    simp [scaleCoefInv]
  · have hs : scaleMap (Pi.single J (1 : ℝ)) = Pi.single J 2 := by
      funext J'
      show scaleCoef J' * _ = _
      by_cases hJ' : J' = J
      · subst hJ'; simp [scaleCoef, hJ]
      · simp [hJ']
    have h1 := h (Pi.single J 1) (Pi.single J 1)
    rw [hs] at h1
    norm_num [single_dotProduct] at h1

/-- An instance of `hd_needed`: a system with no measurement next to a classical bit, both with
two outcomes. -/
theorem hd_needed_example :
    ∃ (d K : Fin 2 → ℕ) (_ : ∀ i, 2 ≤ K i) (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)),
      (∀ a : Det d K, g (prodState a) ∈ maxTensor d K) ∧
      (∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) ∧
      ¬ ∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z := by
  refine ⟨fun i => (i : ℕ), fun _ => 2, fun _ => le_rfl, scaleMap, ?_⟩
  refine hd_needed (i := 0) rfl
    (Function.update (fun _ => none) 1 (some (⟨0, by decide⟩, ⟨0, by decide⟩))) ?_
  intro h
  have h1 := congrFun h 1
  simp at h1

/-! ### The Popescu-Rohrlich box with three outcomes -/

/-- Two systems with two measurements each. -/
abbrev d2 : Fin 2 → ℕ := fun _ => 2

/-- Three outcomes per measurement. -/
abbrev K3 : Fin 2 → ℕ := fun _ => 3

/-- The indicator of the PR relation `b - a = x y` (mod 3). -/
def prInd (x y : Fin 2) (a b : Fin 3) : ℤ := if b - a = (if x = 1 ∧ y = 1 then 1 else 0) then 1 else 0

/-- `27` times the signed weight of the pure product state with outcomes `p, q` (system 0) and
`r, t` (system 1) in the PR box. -/
def prW (p q r t : Fin 3) : ℤ := prInd 0 0 p r + prInd 0 1 p t + prInd 1 0 q r + prInd 1 1 q t - 1

/-- `27` times the table of the PR box. -/
def prTarget (x0 x1 : Fin 2) (s0 s1 : Fin 3) : ℤ :=
  if s1 - s0 = (if x0 = 1 ∧ x1 = 1 then 1 else 0) then 9 else 0

/-- `27` times the table of the signed combination of pure product states. -/
def prCount (x0 x1 : Fin 2) (s0 s1 : Fin 3) : ℤ :=
  ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ t : Fin 3,
    if ![p, q] x0 = s0 ∧ ![r, t] x1 = s1 then prW p q r t else 0

lemma prCount_eq : ∀ x0 x1 s0 s1, prCount x0 x1 s0 s1 = prTarget x0 x1 s0 s1 := by decide

lemma sum_prW : ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ t : Fin 3, prW p q r t = 27 := by
  decide

lemma prTarget_bell_le : ∀ p q r t : Fin 3,
    ∑ x0 : Fin 2, ∑ x1 : Fin 2, prTarget x0 x1 (![p, q] x0) (![r, t] x1) ≤ 27 := by
  decide

lemma prTarget_bell_pr : ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ s0 : Fin 3, ∑ s1 : Fin 3,
    prTarget x0 x1 s0 s1 * prTarget x0 x1 s0 s1 = 972 := by
  decide

/-- The pure product state with outcomes `p, q` (system 0) and `r, t` (system 1). -/
def mk4 (p q r t : Fin 3) : Det d2 K3 := fun i z => ![![p, q], ![r, t]] i z

@[simp] lemma mk4_zero (p q r t : Fin 3) : mk4 p q r t 0 = ![p, q] := rfl

@[simp] lemma mk4_one (p q r t : Fin 3) : mk4 p q r t 1 = ![r, t] := rfl

lemma eq_mk4 (a : Det d2 K3) : a = mk4 (a 0 0) (a 0 1) (a 1 0) (a 1 1) := by
  funext i z
  fin_cases i <;> fin_cases z <;> rfl

lemma sum_setting2 (F : Fin 2 → Fin 2 → ℝ) :
    ∑ x : Setting d2, F (x 0) (x 1) = ∑ x0 : Fin 2, ∑ x1 : Fin 2, F x0 x1 := by
  let e : Fin 2 × Fin 2 ≃ Setting d2 :=
    { toFun := fun v i => ![v.1, v.2] i
      invFun := fun x => (x 0, x 1)
      left_inv := fun v => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_outcome3 (F : Fin 3 → Fin 3 → ℝ) :
    ∑ s : Outcome K3, F (s 0) (s 1) = ∑ s0 : Fin 3, ∑ s1 : Fin 3, F s0 s1 := by
  let e : Fin 3 × Fin 3 ≃ Outcome K3 :=
    { toFun := fun v i => ![v.1, v.2] i
      invFun := fun s => (s 0, s 1)
      left_inv := fun v => rfl
      right_inv := fun s => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The three-outcome PR box, as a signed combination of pure product states. -/
def pr3 : Idx d2 K3 → ℝ :=
  ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ t : Fin 3,
    ((prW p q r t : ℝ) / 27) • prodState (mk4 p q r t)

lemma hK3 : ∀ i, 0 < K3 i := fun _ => by norm_num

lemma pr3_table (x : Setting d2) (s : Outcome K3) :
    prodEffect x s ⬝ᵥ pr3 = (prTarget (x 0) (x 1) (s 0) (s 1) : ℝ) / 27 := by
  rw [← prCount_eq, prCount]
  push_cast
  simp only [pr3, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    prodEffect_dotProduct_prodState hK3, Fin.forall_fin_two, mk4_zero, mk4_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : ![p, q] (x 0) = s 0 ∧ ![r, t] (x 1) = s 1
  · simp [hc]
  · simp [hc]

theorem pr3_mem_maxTensor : pr3 ∈ maxTensor d2 K3 := by
  refine ⟨?_, fun x s => ?_⟩
  · have h : ((∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ t : Fin 3, prW p q r t : ℤ) : ℝ) = 27 := by
      rw [sum_prW]; norm_num
    push_cast at h
    simp only [pr3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodState_none, mul_one,
      ← Finset.sum_div, h]
    norm_num
  · rw [pr3_table]
    unfold prTarget
    split_ifs <;> norm_num

/-- The Bell functional: the probability that the outcomes satisfy the PR relation, summed over
the four settings. -/
def bell3 : Idx d2 K3 → ℝ :=
  ∑ x : Setting d2, ∑ s : Outcome K3, ((prTarget (x 0) (x 1) (s 0) (s 1) : ℝ) / 9) • prodEffect x s

lemma bell3_dot_prodState_le (a : Det d2 K3) : bell3 ⬝ᵥ prodState a ≤ 3 := by
  have h1 : bell3 ⬝ᵥ prodState a =
      ∑ x : Setting d2, (prTarget (x 0) (x 1) (a 0 (x 0)) (a 1 (x 1)) : ℝ) / 9 := by
    simp only [bell3, sum_dotProduct, smul_dotProduct, smul_eq_mul,
      prodEffect_dotProduct_prodState hK3]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun i => a i (x i))]
    · simp
    · intro s _ hs
      have h2 : ¬ ∀ i, a i (x i) = s i := fun h => hs (funext fun i => (h i).symm)
      simp [h2]
    · simp
  have h2 : ∑ x : Setting d2, (prTarget (x 0) (x 1) (a 0 (x 0)) (a 1 (x 1)) : ℝ) / 9 =
      ((∑ x0 : Fin 2, ∑ x1 : Fin 2,
        prTarget x0 x1 (![a 0 0, a 0 1] x0) (![a 1 0, a 1 1] x1) : ℤ) : ℝ) / 9 := by
    rw [sum_setting2 (fun x0 x1 => (prTarget x0 x1 (a 0 x0) (a 1 x1) : ℝ) / 9)]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    fin_cases x0 <;> fin_cases x1 <;> rfl
  have h3 := prTarget_bell_le (a 0 0) (a 0 1) (a 1 0) (a 1 1)
  have h4 : ((∑ x0 : Fin 2, ∑ x1 : Fin 2,
      prTarget x0 x1 (![a 0 0, a 0 1] x0) (![a 1 0, a 1 1] x1) : ℤ) : ℝ) ≤ 27 := by
    exact_mod_cast h3
  rw [h1, h2]
  linarith

lemma bell3_dot_pr3 : bell3 ⬝ᵥ pr3 = 4 := by
  have h1 : bell3 ⬝ᵥ pr3 = ∑ x : Setting d2, ∑ s : Outcome K3,
      (prTarget (x 0) (x 1) (s 0) (s 1) : ℝ) / 9 *
        ((prTarget (x 0) (x 1) (s 0) (s 1) : ℝ) / 27) := by
    simp only [bell3, sum_dotProduct, smul_dotProduct, smul_eq_mul, pr3_table]
  have h2 : ∀ x0 x1 : Fin 2, ∑ s : Outcome K3, (prTarget x0 x1 (s 0) (s 1) : ℝ) / 9 *
      ((prTarget x0 x1 (s 0) (s 1) : ℝ) / 27) =
        ∑ s0 : Fin 3, ∑ s1 : Fin 3,
          (prTarget x0 x1 s0 s1 : ℝ) * (prTarget x0 x1 s0 s1 : ℝ) / 243 := by
    intro x0 x1
    rw [sum_outcome3 (fun s0 s1 => (prTarget x0 x1 s0 s1 : ℝ) / 9 *
      ((prTarget x0 x1 s0 s1 : ℝ) / 27))]
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s1 _ => ?_
    ring
  rw [h1, sum_setting2 (fun x0 x1 => ∑ s : Outcome K3, (prTarget x0 x1 (s 0) (s 1) : ℝ) / 9 *
    ((prTarget x0 x1 (s 0) (s 1) : ℝ) / 27))]
  simp only [h2]
  have h3 : ((∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ s0 : Fin 3, ∑ s1 : Fin 3,
      prTarget x0 x1 s0 s1 * prTarget x0 x1 s0 s1 : ℤ) : ℝ) = 972 := by
    rw [prTarget_bell_pr]
    norm_num
  push_cast at h3
  simp only [← Finset.sum_div, h3]
  norm_num

theorem pr3_not_mem_convexHull :
    pr3 ∉ convexHull ℝ (Set.range (prodState : Det d2 K3 → Idx d2 K3 → ℝ)) := by
  intro hpr
  have hconv : Convex ℝ {y : Idx d2 K3 → ℝ | bell3 ⬝ᵥ y ≤ 3} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hsub : convexHull ℝ (Set.range (prodState : Det d2 K3 → Idx d2 K3 → ℝ)) ⊆
      {y : Idx d2 K3 → ℝ | bell3 ⬝ᵥ y ≤ 3} :=
    convexHull_min (by rintro _ ⟨a, rfl⟩; exact bell3_dot_prodState_le a) hconv
  have h := hsub hpr
  simp only [Set.mem_ofPred_eq, bell3_dot_pr3] at h
  norm_num at h

/-- A set that contains the pure product states and lies in the maximal tensor product, and that
is not inside the convex hull of the pure product states (`pr3_not_mem_convexHull`). -/
theorem hypotheses_with_pr3 :
    (∀ a : Det d2 K3, prodState a ∈ Set.range (prodState : Det d2 K3 → Idx d2 K3 → ℝ) ∪ {pr3}) ∧
      Set.range (prodState : Det d2 K3 → Idx d2 K3 → ℝ) ∪ {pr3} ⊆ maxTensor d2 K3 := by
  refine ⟨fun a => Or.inl ⟨a, rfl⟩, ?_⟩
  rintro y (⟨a, rfl⟩ | rfl)
  · exact prodState_mem_maxTensor hK3 a
  · exact pr3_mem_maxTensor

/-! ### The hypothesis that every system has at least one outcome -/

/-- **`K i = 0` must be excluded.** With one system that has a measurement but no outcome, there
is no pure state and no joint outcome, so the two inclusion hypotheses are empty, and doubling
every coordinate meets them without preserving the inner product. (With `K i = 1`, a one-point
system, no failure is known; the theorems assume `2 ≤ K i`, as the paper does.) -/
theorem zero_outcomes_fails :
    ∃ (d K : Fin 1 → ℕ) (_ : ∀ i, 0 < d i) (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)),
      (∀ a : Det d K, g (prodState a) ∈ maxTensor d K) ∧
      (∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) ∧
      ¬ ∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => Nat.one_pos,
    diagEquiv (fun _ => 2) (fun _ => 1 / 2) (fun _ => by norm_num), ?_, ?_, ?_⟩
  · intro a; exact (a 0 0).elim0
  · intro a; exact (a 0 0).elim0
  · intro h
    have h1 := h (Pi.single (fun _ => none) 1) (Pi.single (fun _ => none) 1)
    have hs : (diagEquiv (d := fun _ : Fin 1 => 1) (K := fun _ => 0) (fun _ => 2) (fun _ => 1 / 2)
        (fun _ => by norm_num)) (Pi.single (fun _ => none) (1 : ℝ)) =
          Pi.single (fun _ => none) 2 := by
      funext J'
      show (2 : ℝ) * _ = _
      by_cases hJ' : J' = fun _ => none
      · subst hJ'; simp
      · simp [hJ']
    rw [hs] at h1
    norm_num [single_dotProduct] at h1

/-! ### The inverse inclusion -/

/-- Halve every coordinate other than the normalisation. -/
def shrinkCoef (J : Idx d K) : ℝ := if J = fun _ => none then 1 else 1 / 2

/-- The inverse factors of `shrinkCoef`. -/
def shrinkCoefInv (J : Idx d K) : ℝ := if J = fun _ => none then 1 else 2

/-- The contraction towards the centre. -/
def shrinkMap : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ) :=
  diagEquiv shrinkCoef shrinkCoefInv fun J => by
    unfold shrinkCoef shrinkCoefInv; split_ifs <;> norm_num

/-- The centre, the vector with normalisation `1` and every other coordinate `0`, is in the
maximal tensor product. -/
theorem centre_mem_maxTensor : (Pi.single (fun _ => none) 1 : Idx d K → ℝ) ∈ maxTensor d K := by
  refine ⟨by simp, fun x s => ?_⟩
  rw [dotProduct_single, mul_one, prodEffect_none]
  exact Finset.prod_nonneg fun i _ => by positivity

/-- **The inverse inclusion cannot be dropped.** The contraction towards the centre sends every
pure product state into the maximal tensor product (to the midpoint between it and the centre)
and, when there is an index other than the all-`none` one, does not preserve the inner product. -/
theorem h₂_needed (hK : ∀ i, 0 < K i) (J : Idx d K) (hJ : J ≠ fun _ => none) :
    (∀ a : Det d K, shrinkMap (prodState a) ∈ maxTensor d K) ∧
      ¬ ∀ y z : Idx d K → ℝ, shrinkMap y ⬝ᵥ shrinkMap z = y ⬝ᵥ z := by
  refine ⟨fun a => ?_, fun h => ?_⟩
  · have he : shrinkMap (prodState a) =
        (1 / 2 : ℝ) • prodState a + (1 / 2 : ℝ) • (Pi.single (fun _ => none) 1 : Idx d K → ℝ) := by
      funext J'
      show shrinkCoef J' * _ = _
      by_cases hJ' : J' = fun _ => none
      · subst hJ'; simp [shrinkCoef]; norm_num
      · simp [shrinkCoef, hJ']
    rw [he]
    exact convex_maxTensor (prodState_mem_maxTensor hK a) centre_mem_maxTensor
      (by norm_num) (by norm_num) (by norm_num)
  · have hs : shrinkMap (Pi.single J (1 : ℝ)) = Pi.single J (1 / 2) := by
      funext J'
      show shrinkCoef J' * _ = _
      by_cases hJ' : J' = J
      · subst hJ'; simp [shrinkCoef, hJ]
      · simp [hJ']
    have h1 := h (Pi.single J 1) (Pi.single J 1)
    rw [hs] at h1
    norm_num [single_dotProduct] at h1

/-- An instance with every hypothesis on `d` and `K` of the theorems: one bit. -/
theorem h₂_needed_example :
    ∃ (d K : Fin 1 → ℕ) (_ : ∀ i, 0 < d i) (_ : ∀ i, 2 ≤ K i)
      (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)),
      (∀ a : Det d K, g (prodState a) ∈ maxTensor d K) ∧
      ¬ ∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z := by
  refine ⟨fun _ => 1, fun _ => 2, fun _ => Nat.one_pos, fun _ => le_rfl, shrinkMap, ?_⟩
  refine h₂_needed (fun _ => by norm_num) (fun _ => some (⟨0, by decide⟩, ⟨0, by decide⟩)) ?_
  intro h
  have h1 := congrFun h 0
  simp at h1

end BoxworldK.Control

/-! ### Axioms of the controls

The controls are private to this file, so Lean prints their names with the prefix
`_private.audit.Control.0`. Each uses only the three standard axioms. -/

/--
info: '_private.audit.Control.0.BoxworldK.Control.hypotheses_id_maxTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.hypotheses_id_maxTensor

/--
info: '_private.audit.Control.0.BoxworldK.Control.hypotheses_id_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.hypotheses_id_range

/--
info: '_private.audit.Control.0.BoxworldK.Control.cyclic_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.cyclic_hypotheses

/--
info: '_private.audit.Control.0.BoxworldK.Control.cyclic_permutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.cyclic_permutes

/--
info: '_private.audit.Control.0.BoxworldK.Control.hd_needed_example' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.hd_needed_example

/--
info: '_private.audit.Control.0.BoxworldK.Control.zero_outcomes_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.zero_outcomes_fails

/--
info: '_private.audit.Control.0.BoxworldK.Control.h₂_needed_example' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.h₂_needed_example

/--
info: '_private.audit.Control.0.BoxworldK.Control.pr3_mem_maxTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.pr3_mem_maxTensor

/--
info: '_private.audit.Control.0.BoxworldK.Control.pr3_not_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.pr3_not_mem_convexHull

/--
info: '_private.audit.Control.0.BoxworldK.Control.hypotheses_with_pr3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.Control.hypotheses_with_pr3
