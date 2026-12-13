/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Block

/-!
# Checks of the definitions

These lemmas are not used by the main theorems. They check the properties of the definitions
listed below. They do not prove that every normalised no-signalling table is the table of a vector
(it is, by Fourier inversion on the outcomes), so "the no-signalling polytope" in the documentation
of `maxTensor` is checked in one direction only.

* `prodState_mem_maxTensor`, `convex_maxTensor`, `convexHull_prodState_subset`: the pure product
  states, and so their convex hull (the minimal tensor product), lie in the maximal tensor
  product, which is convex.
* `sum_prodEffect_dotProduct` (in `BoxworldK.Basic`): for every setting the entries of the table
  of a vector sum to its normalisation.
* `prodEffect_noSignalling`: summing a table over the outcome of one system gives a functional
  that does not depend on the measurement chosen on that system.
* `coord_eq_sum` (in `BoxworldK.Basic`): the coordinate at an index is the expectation of the
  product of the chosen basis functions of the outcomes in the table of any compatible setting
  (every index has a compatible setting when every system has at least one measurement).
* `maxTensor_of_eq_zero`: if some system has no measurement, `maxTensor d K` is the set of all
  normalised vectors.
* `loc_decomp`: a functional on one system that is nonnegative on the pure states is a
  nonnegative combination of the unit effect and the outcome effects.
* `mem_maxTensor_iff_forall_pos`: when every system has at least one measurement and at least one
  outcome, a normalised vector is in `maxTensor d K` if and only if every product of local
  functionals that are nonnegative on the local pure states is nonnegative on it. So
  `maxTensor d K` is the maximal tensor product of the local systems, not only the set cut out by
  the outcome effects.
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

variable {N : ℕ} {d K : Fin N → ℕ}

lemma prodState_mem_maxTensor (hK : ∀ i, 0 < K i) (a : Det d K) : prodState a ∈ maxTensor d K := by
  refine ⟨prodState_none a, fun x s => ?_⟩
  rw [prodEffect_dotProduct_prodState hK]
  split_ifs <;> norm_num

lemma convex_maxTensor : Convex ℝ (maxTensor d K) := by
  intro y hy z hz a b ha hb hab
  refine ⟨?_, fun x s => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy.1, hz.1, mul_one]
    exact hab
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy.2 x s)) (mul_nonneg hb (hz.2 x s))

/-- The minimal tensor product is contained in the maximal one. -/
lemma convexHull_prodState_subset (hK : ∀ i, 0 < K i) :
    convexHull ℝ (Set.range (prodState : Det d K → Idx d K → ℝ)) ⊆ maxTensor d K :=
  convexHull_min (by rintro _ ⟨a, rfl⟩; exact prodState_mem_maxTensor hK a) convex_maxTensor

lemma prodEffect_update (x : Setting d) (s : Outcome K) (i : Fin N) (b : Fin (K i))
    (J : Idx d K) :
    prodEffect x (Function.update s i b) J =
      locEffect (x i) b (J i) * ∏ j ∈ Finset.univ.erase i, locEffect (x j) (s j) (J j) := by
  rw [prodEffect_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **No-signalling.** The sum of a table over the outcome of system `i` does not depend on the
measurement chosen on system `i`. -/
lemma prodEffect_noSignalling (hK : ∀ i, 0 < K i) (i : Fin N) (x x' : Setting d)
    (hx : ∀ j, j ≠ i → x j = x' j) (s : Outcome K) :
    ∑ b : Fin (K i), prodEffect x (Function.update s i b) =
      ∑ b : Fin (K i), prodEffect x' (Function.update s i b) := by
  funext J
  simp only [Finset.sum_apply, prodEffect_update]
  have h1 : ∏ j ∈ Finset.univ.erase i, locEffect (x j) (s j) (J j) =
      ∏ j ∈ Finset.univ.erase i, locEffect (x' j) (s j) (J j) :=
    Finset.prod_congr rfl fun j hj => by rw [hx j (Finset.ne_of_mem_erase hj)]
  rw [← Finset.sum_mul, ← Finset.sum_mul, h1, sum_locEffect (hK i), sum_locEffect (hK i)]

/-- If some system has no measurement there is no joint setting, and `maxTensor d K` is the set of
all normalised vectors. This is why the theorems assume that every system has a measurement. -/
lemma maxTensor_of_eq_zero {i : Fin N} (hi : d i = 0) :
    maxTensor d K = {y | y (fun _ => none) = 1} := by
  ext y
  refine ⟨fun h => h.1, fun h => ⟨h, fun x _ => ?_⟩⟩
  have hlt := (x i).isLt
  omega

/-! ### The maximal tensor product is defined by all products of positive local functionals -/

/-- The unit effect of one system. -/
def locUnit {m k : ℕ} : Option (Fin m × Fin (k - 1)) → ℝ := fun o => o.elim 1 fun _ => 0

lemma sum_locEffect_eq_locUnit {m k : ℕ} (hk : 0 < k) (z : Fin m) :
    ∑ b : Fin k, locEffect z b = locUnit := by
  funext o
  rw [Finset.sum_apply, sum_locEffect hk]
  rcases o with _ | p <;> simp [locUnit]

/-- The product is linear in each factor. -/
lemma tprod_sum_smul {κ : Fin N → Type} [∀ i, Fintype (κ i)] (c : (i : Fin N) → κ i → ℝ)
    (e : (i : Fin N) → κ i → Option (Fin (d i) × Fin (K i - 1)) → ℝ) :
    tprod (d := d) (K := K) (fun i => ∑ k, c i k • e i k) =
      ∑ q : (i : Fin N) → κ i, (∏ i, c i (q i)) • tprod (fun i => e i (q i)) := by
  funext J
  simp only [tprod, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_pi_prod fun i k => c i k * e i k (J i)]
  exact Finset.sum_congr rfl fun q _ => by rw [Finset.prod_mul_distrib]

lemma dot_nonneg_of_decomp {κ : Fin N → Type} [∀ i, Fintype (κ i)] (c : (i : Fin N) → κ i → ℝ)
    (e : (i : Fin N) → κ i → Option (Fin (d i) × Fin (K i - 1)) → ℝ) (hc : ∀ i k, 0 ≤ c i k)
    {y : Idx d K → ℝ} (he : ∀ q : (i : Fin N) → κ i, 0 ≤ tprod (fun i => e i (q i)) ⬝ᵥ y) :
    0 ≤ tprod (fun i => ∑ k, c i k • e i k) ⬝ᵥ y := by
  rw [tprod_sum_smul, sum_dotProduct]
  refine Finset.sum_nonneg fun q _ => ?_
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hc i _) (he q)

/-- Given a full setting `x`, replacing any of its local outcome effects by unit effects gives a
functional that is nonnegative on every vector in `maxTensor d K`. -/
lemma marginal_nonneg (hK : ∀ i, 0 < K i) {y : Idx d K → ℝ} (hy : y ∈ maxTensor d K)
    (x : Setting d) (mm : (i : Fin N) → Option (Fin (K i))) :
    0 ≤ tprod (fun i => (mm i).elim locUnit (locEffect (x i))) ⬝ᵥ y := by
  have h : (fun i => (mm i).elim locUnit (locEffect (x i))) = fun i =>
      ∑ b : Fin (K i), ((mm i).elim (1 : ℝ) fun b' => if b = b' then 1 else 0) •
        locEffect (x i) b := by
    funext i
    rcases mm i with _ | b'
    · simp [sum_locEffect_eq_locUnit (hK i)]
    · simp
  rw [h]
  refine dot_nonneg_of_decomp _ _ (fun i b => ?_) fun q => hy.2 x q
  rcases mm i with _ | b'
  · simp
  · simp only [Option.elim_some]
    split_ifs <;> norm_num

/-- A functional on one system that is nonnegative on the pure states is a nonnegative combination
of the unit effect and the outcome effects. -/
lemma loc_decomp {m k : ℕ} (hk : 0 < k) (ℓ : Option (Fin m × Fin (k - 1)) → ℝ)
    (hℓ : ∀ u : Fin m → Fin k, 0 ≤ ℓ ⬝ᵥ locState u) :
    ∃ c : Option (Fin m × Fin k) → ℝ, (∀ o, 0 ≤ c o) ∧
      ℓ = ∑ o, c o • (o.elim locUnit fun p => locEffect p.1 p.2) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose β hβ using fun x : Fin m => Finite.exists_min (gPart ℓ x)
  refine ⟨fun o => o.elim (ℓ ⬝ᵥ locState β) fun p => gPart ℓ p.1 p.2 - gPart ℓ p.1 (β p.1),
    fun o => ?_, ?_⟩
  · rcases o with _ | ⟨x, b⟩
    · exact hℓ β
    · exact sub_nonneg.mpr (hβ x b)
  · apply eq_of_dot_locState_eq hk
    intro u
    have hunit : (locUnit : Option (Fin m × Fin (k - 1)) → ℝ) ⬝ᵥ locState u = 1 := by
      simp [dotProduct, Fintype.sum_option, locUnit, locState_none]
    rw [sum_dotProduct, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Option.elim_none, Option.elim_some, smul_dotProduct, smul_eq_mul, hunit,
      locEffect_dotProduct_locState hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [dot_locState, dot_locState, Finset.sum_sub_distrib]
    ring

/-- **The maximal tensor product.** When every system has at least one measurement and at least
one outcome, a vector is in `maxTensor d K` exactly when it is normalised and every product of
local functionals that are nonnegative on the local pure states is nonnegative on it. -/
theorem mem_maxTensor_iff_forall_pos (hd : ∀ i, 0 < d i) (hK : ∀ i, 0 < K i)
    (y : Idx d K → ℝ) :
    y ∈ maxTensor d K ↔ y (fun _ => none) = 1 ∧
      ∀ f : (i : Fin N) → Option (Fin (d i) × Fin (K i - 1)) → ℝ,
        (∀ (i : Fin N) (u : Fin (d i) → Fin (K i)), 0 ≤ f i ⬝ᵥ locState u) →
          0 ≤ tprod f ⬝ᵥ y := by
  constructor
  · intro hy
    refine ⟨hy.1, fun f hf => ?_⟩
    choose c hc0 hc using fun i => loc_decomp (hK i) (f i) (hf i)
    have hf' : f = fun i => ∑ o, c i o • (o.elim locUnit fun p => locEffect p.1 p.2) :=
      funext hc
    rw [hf']
    refine dot_nonneg_of_decomp c _ hc0 fun q => ?_
    have h := marginal_nonneg hK hy (fun i => ((q i).map Prod.fst).getD ⟨0, hd i⟩)
      (fun i => (q i).map Prod.snd)
    have h2 : (fun i => ((q i).map Prod.snd).elim locUnit
          (locEffect (((q i).map Prod.fst).getD ⟨0, hd i⟩))) =
        fun i => (q i).elim locUnit fun p => locEffect p.1 p.2 := by
      funext i
      rcases q i with _ | ⟨z, b⟩ <;> simp
    rw [h2] at h
    exact h
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x s => h _ fun i u => ?_⟩
    rw [locEffect_dotProduct_locState (hK i)]
    split_ifs <;> norm_num

end BoxworldK
