/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Defs

/-!
# Basic facts: the Helmert basis, products, and orthogonality on the pure product states

* `sum_basisFn`, `sum_basisFn_mul`: the basis functions have mean zero and are orthogonal, with
  `∑ s, basisFn K k s * basisFn K l s = K δ_kl`.
* `sum_basisFn_mul_basisFn`: completeness, `∑ k, basisFn K k a * basisFn K k b = K δ_ab - 1`.
* `locEffect_dotProduct_locState`, `sum_locEffect`, `sum_coef_mul_locEffect`: the local outcome
  effects on the local pure states, and their sums.
* `sum_prodState_mul` (**C1**): the pure product states have second-moment matrix `|X| I`.
* `prodEffect_dotProduct_prodState`: product effects on pure product states.
* `sum_coef_mul_prodEffect`, `coord_eq_sum`: Fourier inversion, a coordinate is an expectation in
  the table of any compatible setting.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

/-! ### The Helmert functions -/

lemma sum_range_step (j : ℕ) (α β : ℝ) : ∀ n : ℕ, j < n →
    ∑ s ∈ Finset.range n, (if s < j then α else if s = j then β else 0) = j * α + β
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    rcases (by omega : j < n ∨ j = n) with h' | h'
    · rw [sum_range_step j α β n h']
      have h1 : ¬ n < j := by omega
      have h2 : n ≠ j := by omega
      simp [h1, h2]
    · have h1 : ∑ s ∈ Finset.range n, (if s < j then α else if s = j then β else 0) =
          ∑ _s ∈ Finset.range n, α :=
        Finset.sum_congr rfl fun s hs => by
          have h3 := Finset.mem_range.mp hs
          have h4 : s < j := by omega
          simp [h4]
      rw [h1]
      simp [h']

lemma sum_helmert {K j : ℕ} (hj : j < K) : ∑ s : Fin K, helmert j s = 0 := by
  calc ∑ s : Fin K, helmert j s = ∑ s ∈ Finset.range K, helmert j s :=
        Fin.sum_univ_eq_sum_range (fun s => helmert j s) K
    _ = j * 1 + -(j : ℝ) := sum_range_step j 1 (-(j : ℝ)) K hj
    _ = 0 := by ring

lemma helmert_mul_of_lt {j l : ℕ} (h : j < l) (s : ℕ) :
    helmert j s * helmert l s = helmert j s := by
  unfold helmert
  by_cases h1 : s < j
  · have h2 : s < l := by omega
    simp [h1, h2]
  · by_cases h2 : s = j
    · subst h2
      simp [h]
    · simp [h1, h2]

lemma helmert_mul_self (j s : ℕ) :
    helmert j s * helmert j s = if s < j then 1 else if s = j then (j : ℝ) * j else 0 := by
  unfold helmert
  split_ifs <;> ring

lemma sum_helmert_mul {K j l : ℕ} (hj : j < K) (hl : l < K) :
    ∑ s : Fin K, helmert j s * helmert l s = if j = l then (j : ℝ) * (j + 1) else 0 := by
  rcases lt_trichotomy j l with h | h | h
  · rw [ite_eq_right h.ne]
    simp only [helmert_mul_of_lt h]
    exact sum_helmert hj
  · subst h
    rw [ite_eq_left rfl]
    calc ∑ s : Fin K, helmert j s * helmert j s
        = ∑ s ∈ Finset.range K, (if s < j then (1 : ℝ) else if s = j then (j : ℝ) * j else 0) := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun s => if s < j then (1 : ℝ) else if s = j then (j : ℝ) * j else 0) K]
          simp only [helmert_mul_self]
      _ = j * 1 + (j : ℝ) * j := sum_range_step j 1 _ K hj
      _ = (j : ℝ) * (j + 1) := by ring
  · rw [ite_eq_right h.ne']
    rw [Finset.sum_congr rfl fun s _ => by rw [mul_comm, helmert_mul_of_lt h]]
    exact sum_helmert hl

/-! ### The normalised basis -/

/-- The normalising factor of `basisFn K k`. -/
def basisCoef (K : ℕ) (k : ℕ) : ℝ := Real.sqrt ((K : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))

lemma basisFn_eq {K : ℕ} (k : Fin (K - 1)) (s : Fin K) :
    basisFn K k s = basisCoef K k * helmert ((k : ℕ) + 1) s := rfl

lemma basisCoef_mul_self (K k : ℕ) :
    basisCoef K k * basisCoef K k * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) = K := by
  unfold basisCoef
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp
  ring

/-- The basis functions have mean zero. -/
lemma sum_basisFn {K : ℕ} (k : Fin (K - 1)) : ∑ s : Fin K, basisFn K k s = 0 := by
  have hk := k.isLt
  simp only [basisFn_eq]
  rw [← Finset.mul_sum, sum_helmert (by omega), mul_zero]

/-- The basis functions are orthogonal, with squared norm `K`. -/
lemma sum_basisFn_mul {K : ℕ} (k l : Fin (K - 1)) :
    ∑ s : Fin K, basisFn K k s * basisFn K l s = if k = l then (K : ℝ) else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  simp only [basisFn_eq]
  rw [Finset.sum_congr rfl fun (s : Fin K) _ => (by ring :
      basisCoef K k * helmert ((k : ℕ) + 1) (s : ℕ) * (basisCoef K l * helmert ((l : ℕ) + 1) (s : ℕ)) =
        basisCoef K k * basisCoef K l *
          (helmert ((k : ℕ) + 1) (s : ℕ) * helmert ((l : ℕ) + 1) (s : ℕ))),
    ← Finset.mul_sum, sum_helmert_mul (by omega) (by omega)]
  by_cases h : k = l
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact basisCoef_mul_self K k
  · have h' : (k : ℕ) + 1 ≠ (l : ℕ) + 1 := fun h' => h (Fin.ext (by omega))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

/-- The constant function together with the basis functions. -/
def phi {K : ℕ} (o : Option (Fin (K - 1))) (b : Fin K) : ℝ := o.elim 1 fun k => basisFn K k b

@[simp] lemma phi_none {K : ℕ} (b : Fin K) : phi none b = 1 := rfl

@[simp] lemma phi_some {K : ℕ} (k : Fin (K - 1)) (b : Fin K) : phi (some k) b = basisFn K k b := rfl

lemma sum_phi_mul {K : ℕ} (o o' : Option (Fin (K - 1))) :
    ∑ s : Fin K, phi o s * phi o' s = if o = o' then (K : ℝ) else 0 := by
  rcases o with _ | k <;> rcases o' with _ | l
  · simp [phi]
  · simp [phi, sum_basisFn]
  · simp [phi, sum_basisFn]
  · simp [phi, sum_basisFn_mul]

lemma sum_phi_mul_phi {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    ∑ o : Option (Fin (K - 1)), phi o a * phi o b = if a = b then (K : ℝ) else 0 := by
  classical
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  let A : Matrix (Fin K) (Option (Fin (K - 1))) ℝ := fun s o => phi o s
  let B : Matrix (Option (Fin (K - 1))) (Fin K) ℝ := fun o s => phi o s / K
  have hBA : B * A = 1 := by
    ext o o'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ s, B o s * A s o' = (∑ s : Fin K, phi o s * phi o' s) / K := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by simp only [A, B]; ring
    rw [h1, sum_phi_mul]
    split_ifs <;> simp [hK']
  have hcard : Fintype.card (Fin K) = Fintype.card (Option (Fin (K - 1))) := by
    simp only [Fintype.card_fin, Fintype.card_option]
    omega
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mpr hBA
  have h := congrFun (congrFun hAB a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 : ∑ o, phi o a * phi o b = K * ∑ o, A a o * B o b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by simp only [A, B]; field_simp
  rw [h2, h]
  split_ifs <;> simp

/-- **Completeness** of the basis: `∑ k, φ_k(a) φ_k(b) = K δ_ab - 1`. -/
lemma sum_basisFn_mul_basisFn {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    ∑ k : Fin (K - 1), basisFn K k a * basisFn K k b = (if a = b then (K : ℝ) else 0) - 1 := by
  have h := sum_phi_mul_phi hK a b
  rw [Fintype.sum_option] at h
  simp only [phi_none, phi_some, mul_one] at h
  linarith

/-- The basis functions separate the outcomes. -/
lemma eq_of_basisFn_eq {K : ℕ} (hK : 0 < K) {a b : Fin K}
    (h : ∀ k, basisFn K k a = basisFn K k b) : a = b := by
  have h1 : ∑ k : Fin (K - 1), basisFn K k a * basisFn K k b =
      ∑ k : Fin (K - 1), basisFn K k b * basisFn K k b :=
    Finset.sum_congr rfl fun k _ => by rw [h k]
  rw [sum_basisFn_mul_basisFn hK, sum_basisFn_mul_basisFn hK, ite_eq_left rfl] at h1
  by_contra hab
  rw [ite_eq_right hab] at h1
  have : (0 : ℝ) < K := by exact_mod_cast hK
  linarith

/-! ### Sums over a product of finite types -/

/-- A sum over a product type of a product of functions of the factors is the product of the
sums. -/
lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : (i : ι) → κ i → ℝ) :
    ∑ x : (i : ι) → κ i, ∏ i, f i (x i) = ∏ i, ∑ j, f i j := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### One system -/

variable {m K : ℕ}

/-- The local coordinate function: `1` at `none`, and `basisFn K k` at `some (x, k)` (the
measurement `x` is ignored). -/
def coef (o : Option (Fin m × Fin (K - 1))) (b : Fin K) : ℝ := o.elim 1 fun p => basisFn K p.2 b

@[simp] lemma coef_none (b : Fin K) : coef (m := m) none b = 1 := rfl

@[simp] lemma coef_some (p : Fin m × Fin (K - 1)) (b : Fin K) :
    coef (some p) b = basisFn K p.2 b := rfl

lemma locState_none (u : Fin m → Fin K) : locState u none = 1 := rfl

lemma locState_some (u : Fin m → Fin K) (p : Fin m × Fin (K - 1)) :
    locState u (some p) = basisFn K p.2 (u p.1) := rfl

lemma locEffect_none (x : Fin m) (s : Fin K) : locEffect x s none = 1 / K := rfl

lemma locEffect_some (x : Fin m) (s : Fin K) (p : Fin m × Fin (K - 1)) :
    locEffect x s (some p) = if p.1 = x then basisFn K p.2 s / K else 0 := rfl

/-- The value of an outcome effect on a pure state: `1` if the state gives that outcome, else
`0`. -/
lemma locEffect_dotProduct_locState (hK : 0 < K) (x : Fin m) (s : Fin K) (u : Fin m → Fin K) :
    locEffect x s ⬝ᵥ locState u = if u x = s then 1 else 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [dotProduct, Fintype.sum_option, Fintype.sum_prod_type]
  have h1 : ∀ z : Fin m, ∑ k : Fin (K - 1), locEffect x s (some (z, k)) * locState u (some (z, k)) =
      if z = x then ((if s = u x then (K : ℝ) else 0) - 1) / K else 0 := by
    intro z
    by_cases hz : z = x
    · subst hz
      rw [ite_eq_left rfl, ← sum_basisFn_mul_basisFn hK, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [locEffect_some, locState_some, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hz]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [locEffect_some, ite_eq_right hz, zero_mul]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x),
    locEffect_none, locState_none]
  by_cases h : u x = s
  · rw [ite_eq_left h, ite_eq_left h.symm]
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    field_simp
    ring

/-- The outcome effects of a measurement sum to the unit effect. -/
lemma sum_locEffect (hK : 0 < K) (x : Fin m) (o : Option (Fin m × Fin (K - 1))) :
    ∑ s : Fin K, locEffect x s o = if o = none then 1 else 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rcases o with _ | ⟨z, k⟩
  · simp [locEffect_none, hK']
  · simp only [locEffect_some, reduceCtorEq, ite_false]
    by_cases hz : z = x
    · rw [Finset.sum_congr rfl fun s _ => ite_eq_left hz, ← Finset.sum_div, sum_basisFn, zero_div]
    · simp [hz]

/-- Fourier inversion for one system: if `o` is `none` or uses the measurement `x`, the
expectation of `coef o` in the table of the outcome effects of `x` is the indicator of `o`. -/
lemma sum_coef_mul_locEffect (hK : 0 < K) (x : Fin m) (o o' : Option (Fin m × Fin (K - 1)))
    (ho : ∀ p, o = some p → p.1 = x) :
    ∑ s : Fin K, coef o s * locEffect x s o' = if o' = o then 1 else 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rcases o with _ | ⟨z, k⟩
  · simp only [coef_none, one_mul]
    exact sum_locEffect hK x o'
  · have hzx : z = x := ho _ rfl
    subst hzx
    rcases o' with _ | ⟨z', l⟩
    · simp only [coef_some, locEffect_none, reduceCtorEq, ite_false]
      rw [← Finset.sum_mul, sum_basisFn, zero_mul]
    · simp only [coef_some, locEffect_some]
      by_cases hz : z' = z
      · subst hz
        simp only [ite_true]
        have h1 : ∑ s : Fin K, basisFn K k s * (basisFn K l s / K) =
            (∑ s, basisFn K l s * basisFn K k s) / K := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [h1, sum_basisFn_mul]
        by_cases hkl : l = k
        · subst hkl
          simp [hK']
        · simp [hkl]
      · simp [hz]

/-- The factor of `locState u o` at the measurement `z`. -/
def locFactor (o : Option (Fin m × Fin (K - 1))) (z : Fin m) (b : Fin K) : ℝ :=
  o.elim 1 fun p => if z = p.1 then basisFn K p.2 b else 1

@[simp] lemma locFactor_none (z : Fin m) (b : Fin K) : locFactor none z b = 1 := rfl

@[simp] lemma locFactor_some (p : Fin m × Fin (K - 1)) (z : Fin m) (b : Fin K) :
    locFactor (some p) z b = if z = p.1 then basisFn K p.2 b else 1 := rfl

lemma locState_eq_prod (u : Fin m → Fin K) (o : Option (Fin m × Fin (K - 1))) :
    locState u o = ∏ z, locFactor o z (u z) := by
  rcases o with _ | ⟨x, k⟩
  · simp [locState_none]
  · simp [locState_some]

/-- **C1 for one system.** Orthogonality of the coordinates on the pure states. -/
lemma sum_locState_mul (o o' : Option (Fin m × Fin (K - 1))) :
    ∑ u : Fin m → Fin K, locState u o * locState u o' = if o = o' then (K : ℝ) ^ m else 0 := by
  have h1 : ∑ u : Fin m → Fin K, locState u o * locState u o' =
      ∏ z, ∑ b, locFactor o z b * locFactor o' z b := by
    rw [← sum_pi_prod]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [locState_eq_prod, locState_eq_prod, Finset.prod_mul_distrib]
  rw [h1]
  rcases o with _ | ⟨x, k⟩ <;> rcases o' with _ | ⟨x', k'⟩
  · simp
  · simp only [reduceCtorEq, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ x') (by simp [sum_basisFn])
  · simp only [reduceCtorEq, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [sum_basisFn])
  · by_cases hx : x = x'
    · subst hx
      by_cases hk : k = k'
      · subst hk
        rw [ite_eq_left rfl]
        have h2 : ∀ z, ∑ b, locFactor (some (x, k)) z b * locFactor (some (x, k)) z b = K := by
          intro z
          by_cases hz : z = x
          · subst hz
            simp [sum_basisFn_mul]
          · simp [hz]
        rw [Finset.prod_congr rfl fun z _ => h2 z]
        simp
      · have h2 : some (x, k) ≠ some (x, k') := by simp [hk]
        rw [ite_eq_right h2]
        exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [sum_basisFn_mul, hk])
    · have h2 : some (x, k) ≠ some (x', k') := by simp [hx]
      rw [ite_eq_right h2]
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx, sum_basisFn])

/-! ### Several systems -/

variable {N : ℕ} {d K : Fin N → ℕ}

lemma tprod_dotProduct_tprod (e y : (i : Fin N) → Option (Fin (d i) × Fin (K i - 1)) → ℝ) :
    tprod (d := d) (K := K) e ⬝ᵥ tprod y = ∏ i, e i ⬝ᵥ y i := by
  calc tprod (d := d) (K := K) e ⬝ᵥ tprod y = ∑ J : Idx d K, ∏ i, (e i (J i) * y i (J i)) := by
        simp [dotProduct, tprod, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ o, e i o * y i o := sum_pi_prod fun i o => e i o * y i o
    _ = ∏ i, e i ⬝ᵥ y i := rfl

lemma prodState_apply (a : Det d K) (J : Idx d K) :
    prodState a J = ∏ i, locState (a i) (J i) := rfl

lemma prodEffect_apply (x : Setting d) (s : Outcome K) (J : Idx d K) :
    prodEffect x s J = ∏ i, locEffect (x i) (s i) (J i) := rfl

@[simp] lemma prodState_none (a : Det d K) : prodState a (fun _ => none) = 1 := by
  simp [prodState_apply, locState_none]

/-- The number of pure product states, as a real number. -/
def nDet (d K : Fin N → ℕ) : ℝ := ∏ i, (K i : ℝ) ^ d i

lemma nDet_pos (hK : ∀ i, 0 < K i) : 0 < nDet d K :=
  Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast hK i) _

/-- **C1.** Orthogonality of the coordinates on the pure product states: the pure product states
have second-moment matrix `|X| I`, where `|X| = ∏ i, K i ^ d i` is their number. -/
lemma sum_prodState_mul (J J' : Idx d K) :
    ∑ a : Det d K, prodState a J * prodState a J' = if J = J' then nDet d K else 0 := by
  calc ∑ a : Det d K, prodState a J * prodState a J'
      = ∑ a : Det d K, ∏ i, (locState (a i) (J i) * locState (a i) (J' i)) := by
        simp [prodState_apply, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Fin (d i) → Fin (K i), locState b (J i) * locState b (J' i) :=
        sum_pi_prod fun i b => locState b (J i) * locState b (J' i)
    _ = ∏ i, (if J i = J' i then (K i : ℝ) ^ d i else 0) :=
        Finset.prod_congr rfl fun i _ => sum_locState_mul (J i) (J' i)
    _ = if J = J' then nDet d K else 0 := by
        by_cases h : J = J'
        · subst h
          simp [nDet]
        · simp only [h, ite_false]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The value of a product effect on a pure product state: `1` if the state gives those outcomes,
else `0`. -/
lemma prodEffect_dotProduct_prodState (hK : ∀ i, 0 < K i) (x : Setting d) (s : Outcome K)
    (a : Det d K) :
    prodEffect x s ⬝ᵥ prodState a = if ∀ i, a i (x i) = s i then 1 else 0 := by
  rw [prodEffect, prodState, tprod_dotProduct_tprod,
    Finset.prod_congr rfl fun i _ => locEffect_dotProduct_locState (hK i) (x i) (s i) (a i),
    Finset.prod_boole]
  simp

/-- The setting `x` is compatible with the index `J`: every measurement chosen in `J` is the one
in `x`. -/
def Compat (x : Setting d) (J : Idx d K) : Prop := ∀ i p, J i = some p → p.1 = x i

lemma compat_none (x : Setting d) : Compat (K := K) x (fun _ => none) := by
  intro i p h
  simp at h

/-- If every system has a measurement, every index has a compatible setting. -/
lemma exists_compat (hd : ∀ i, 0 < d i) (J : Idx d K) : ∃ x : Setting d, Compat x J := by
  refine ⟨fun i => ((J i).map Prod.fst).getD ⟨0, hd i⟩, fun i p hp => ?_⟩
  simp [hp]

lemma prodState_of_compat (a : Det d K) {x : Setting d} {J : Idx d K} (hJ : Compat x J) :
    prodState a J = ∏ i, coef (J i) (a i (x i)) := by
  rw [prodState_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h : J i with _ | p
  · simp [locState_none]
  · rw [locState_some, coef_some, hJ i p h]

/-- **Fourier inversion.** For a setting `x` compatible with `J`, the expectation of the product of
the coordinate functions of `J` in the table of `x` picks out the coordinate `J`. -/
lemma sum_coef_mul_prodEffect (hK : ∀ i, 0 < K i) (x : Setting d) (J : Idx d K)
    (hJ : Compat x J) (J' : Idx d K) :
    ∑ s : Outcome K, (∏ i, coef (J i) (s i)) * prodEffect x s J' = if J' = J then 1 else 0 := by
  calc ∑ s : Outcome K, (∏ i, coef (J i) (s i)) * prodEffect x s J'
      = ∑ s : Outcome K, ∏ i, (coef (J i) (s i) * locEffect (x i) (s i) (J' i)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_mul_distrib, prodEffect_apply]
    _ = ∏ i, ∑ b : Fin (K i), coef (J i) b * locEffect (x i) b (J' i) :=
        sum_pi_prod fun i b => coef (J i) b * locEffect (x i) b (J' i)
    _ = ∏ i, (if J' i = J i then (1 : ℝ) else 0) :=
        Finset.prod_congr rfl fun i _ =>
          sum_coef_mul_locEffect (hK i) (x i) (J i) (J' i) (hJ i)
    _ = if J' = J then 1 else 0 := by
        rw [Finset.prod_boole]
        simp [funext_iff]

/-- A coordinate is the expectation of the product of the coordinate functions in the table of any
compatible setting. -/
lemma coord_eq_sum (hK : ∀ i, 0 < K i) (y : Idx d K → ℝ) (x : Setting d) (J : Idx d K)
    (hJ : Compat x J) :
    y J = ∑ s : Outcome K, (∏ i, coef (J i) (s i)) * (prodEffect x s ⬝ᵥ y) := by
  symm
  calc ∑ s : Outcome K, (∏ i, coef (J i) (s i)) * (prodEffect x s ⬝ᵥ y)
      = ∑ s : Outcome K, ∑ J', ((∏ i, coef (J i) (s i)) * prodEffect x s J') * y J' := by
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
    _ = ∑ J', (∑ s : Outcome K, (∏ i, coef (J i) (s i)) * prodEffect x s J') * y J' := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = y J := by simp [sum_coef_mul_prodEffect hK x J hJ]

/-- The entries of a table sum to the normalisation. -/
lemma sum_prodEffect_dotProduct (hK : ∀ i, 0 < K i) (y : Idx d K → ℝ) (x : Setting d) :
    ∑ s : Outcome K, prodEffect x s ⬝ᵥ y = y (fun _ => none) := by
  rw [coord_eq_sum hK y x _ (compat_none x)]
  simp

end BoxworldK
