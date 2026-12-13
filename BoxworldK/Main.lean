/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import BoxworldK.Frobenius
public import BoxworldK.Support

/-!
# Steps 2 and 3, and the theorem for composites

Assume every system has at least one measurement and at least two outcomes. Let `g` be a linear
bijection such that `g` and its inverse both send every pure product state into the maximal tensor
product. By Step 1 (`step_one`) it permutes the pure product states. Then composing a product
effect with the inverse of `g` gives a product effect (`step_two`, by the support lemma), the
product effects are permuted (`exists_perm_prodEffect`), and `g` maps the maximal tensor product
onto itself (`image_maxTensor`). The hypotheses hold for every linear bijection that maps onto
itself a set lying between the pure product states and the maximal tensor product
(`mem_maxTensor_of_image_eq`).
-/

@[expose] public section

open Matrix

noncomputable section

namespace BoxworldK

variable {N : ℕ} {d K : Fin N → ℕ}

lemma prodEffect_none (x : Setting d) (s : Outcome K) :
    prodEffect x s (fun _ => none) = ∏ i, 1 / (K i : ℝ) := by
  simp [prodEffect_apply, locEffect_none]

lemma sum_dot_prodState (v : Idx d K → ℝ) :
    ∑ a : Det d K, v ⬝ᵥ prodState a = nDet d K * v (fun _ => none) := by
  have h := sum_dot_mul_prodState v (fun _ => none)
  simpa using h

/-- Some outcome other than `b`. -/
lemma exists_ne_outcome {k : ℕ} (hk : 2 ≤ k) (b : Fin k) : ∃ c : Fin k, c ≠ b := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact exists_ne b

lemma prodEffect_injective (hK : ∀ i, 2 ≤ K i) :
    Function.Injective fun p : Setting d × Outcome K => prodEffect p.1 p.2 := by
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  simp only at h
  choose c hc using fun i => exists_ne_outcome (hK i) (s' i)
  let a : Det d K := fun i z => if z = x i then s i else c i
  have h1 : prodEffect x s ⬝ᵥ prodState a = 1 := by
    rw [prodEffect_dotProduct_prodState hK0]
    simp [a]
  rw [h, prodEffect_dotProduct_prodState hK0] at h1
  have h2 : ∀ i, a i (x' i) = s' i := by
    by_contra hcon
    simp [hcon] at h1
  have hx : ∀ i, x' i = x i := fun i => by
    by_contra hne
    have h3 := h2 i
    simp only [a, hne, ite_false] at h3
    exact hc i h3
  have hxx : x' = x := funext hx
  subst hxx
  have hs : s = s' := funext fun i => by
    have h3 := h2 i
    simpa [a] using h3
  rw [hs]

/-- **Step 2.** Composing a product effect with the inverse of `g` gives a product effect. -/
theorem step_two (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K)
    (x : Setting d) (s : Outcome K) :
    ∃ (x' : Setting d) (s' : Outcome K),
      ∀ y, prodEffect x s ⬝ᵥ g.symm y = prodEffect x' s' ⬝ᵥ y := by
  classical
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  obtain ⟨-, π, hπ⟩ := step_one hd hK g.symm h₂ (by simpa using h₁)
  -- the functional `y ↦ prodEffect x s ⬝ᵥ g.symm y` as a vector
  set v : Idx d K → ℝ :=
    prodEffect x s ᵥ* LinearMap.toMatrix' (g.symm : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ))
    with hvdef
  have hv : ∀ y, v ⬝ᵥ y = prodEffect x s ⬝ᵥ g.symm y := fun y => by
    rw [hvdef, ← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  have hval : ∀ a : Det d K, v ⬝ᵥ prodState a = if ∀ i, π a i (x i) = s i then 1 else 0 :=
    fun a => by rw [hv, hπ, prodEffect_dotProduct_prodState hK0]
  have hnn : ∀ a : Det d K, 0 ≤ v ⬝ᵥ prodState a := fun a => by
    rw [hval]; split_ifs <;> norm_num
  have hne : ∃ a : Det d K, v ⬝ᵥ prodState a ≠ 0 := by
    refine ⟨π.symm fun i _ => s i, ?_⟩
    rw [hval]
    simp
  -- the number of pure product states on which it is nonzero
  have hcard : ∏ i, K i ^ d i =
      (∏ i, K i) * (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card := by
    have h1 : ∑ a : Det d K, v ⬝ᵥ prodState a = nDet d K * ∏ i, 1 / (K i : ℝ) := by
      calc ∑ a : Det d K, v ⬝ᵥ prodState a
          = ∑ a : Det d K, prodEffect x s ⬝ᵥ prodState (π a) :=
            Finset.sum_congr rfl fun a _ => by rw [hv, hπ]
        _ = ∑ a : Det d K, prodEffect x s ⬝ᵥ prodState a :=
            Equiv.sum_comp π fun a => prodEffect x s ⬝ᵥ prodState a
        _ = nDet d K * ∏ i, 1 / (K i : ℝ) := by rw [sum_dot_prodState, prodEffect_none]
    have h2 : ∑ a : Det d K, v ⬝ᵥ prodState a =
        ((Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card : ℝ) := by
      have h3 : (Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0) =
          Finset.univ.filter fun a : Det d K => ∀ i, π a i (x i) = s i := by
        refine Finset.filter_congr fun a _ => ?_
        rw [hval]
        by_cases h : ∀ i, π a i (x i) = s i <;> simp [h]
      rw [h3, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun a _ => hval a
    have h5 : (∏ i, (K i : ℝ)) * ∏ i, 1 / (K i : ℝ) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have : (K i : ℝ) ≠ 0 := by exact_mod_cast (hK0 i).ne'
      field_simp
    have h4 : (∏ i, (K i : ℝ)) *
        ((Finset.univ.filter fun a : Det d K => v ⬝ᵥ prodState a ≠ 0).card : ℝ) =
          ∏ i, (K i : ℝ) ^ d i := by
      rw [← h2, h1]
      calc (∏ i, (K i : ℝ)) * (nDet d K * ∏ i, 1 / (K i : ℝ))
          = nDet d K * ((∏ i, (K i : ℝ)) * ∏ i, 1 / (K i : ℝ)) := by ring
        _ = ∏ i, (K i : ℝ) ^ d i := by rw [h5, mul_one, nDet]
    exact_mod_cast h4.symm
  obtain ⟨c, hc, x', s', hvc⟩ := (support_lemma d K hK v hnn hne).2 hcard
  refine ⟨x', s', fun y => ?_⟩
  -- the constant is one
  obtain ⟨a, ha⟩ := hne
  have h1 : v ⬝ᵥ prodState a = 1 := by
    rw [hval] at ha ⊢
    by_cases h : ∀ i, π a i (x i) = s i <;> simp [h] at ha ⊢
  have h2 : c * (prodEffect x' s' ⬝ᵥ prodState a) = 1 := by
    rw [← h1, hvc, smul_dotProduct, smul_eq_mul]
  have hc1 : c = 1 := by
    rw [prodEffect_dotProduct_prodState hK0] at h2
    by_cases h : ∀ i, a i (x' i) = s' i
    · simpa [h] using h2
    · simp [h] at h2
  rw [← hv, hvc, hc1, one_smul]

/-- **The normalisation is preserved.** Under the hypotheses of Step 1, `g` preserves the
normalisation coordinate of every vector. So `g` is the homogeneous form of an affine bijection of
the normalised vectors. -/
theorem apply_none (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K)
    (y : Idx d K → ℝ) : g y (fun _ => none) = y (fun _ => none) := by
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  obtain ⟨hortho, π, hπ⟩ := step_one hd hK g h₁ h₂
  have h1 : ∑ a : Det d K, g y ⬝ᵥ prodState a = ∑ a : Det d K, y ⬝ᵥ prodState a := by
    calc ∑ a : Det d K, g y ⬝ᵥ prodState a
        = ∑ a : Det d K, g y ⬝ᵥ prodState (π a) :=
          (Equiv.sum_comp π fun a => g y ⬝ᵥ prodState a).symm
      _ = ∑ a : Det d K, y ⬝ᵥ prodState a :=
          Finset.sum_congr rfl fun a _ => by rw [← hπ, hortho]
  rw [sum_dot_prodState, sum_dot_prodState] at h1
  exact mul_left_cancel₀ (nDet_pos hK0).ne' h1

/-- **The centre is fixed.** Under the same hypotheses `g` fixes the vector that is `1` at the
all-`none` index and `0` elsewhere, the centre of the pure product states. In the affine picture:
`g` has no translation part. -/
theorem apply_single_none (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K) :
    g (Pi.single (fun _ => none) 1) = Pi.single (fun _ => none) 1 := by
  obtain ⟨hortho, -⟩ := step_one hd hK g h₁ h₂
  funext J
  have h := hortho (Pi.single (fun _ => none) 1) (g.symm (Pi.single J 1))
  rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one, single_dotProduct, one_mul] at h
  have h2 := apply_none hd hK g h₁ h₂ (g.symm (Pi.single J 1))
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [h, ← h2]
  by_cases hJ : J = fun _ => none
  · subst hJ; simp
  · simp [hJ, Ne.symm hJ]

/-- Under the hypotheses of Step 1, `g` maps the maximal tensor product into itself. -/
lemma map_mem_maxTensor (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K)
    {y : Idx d K → ℝ} (hy : y ∈ maxTensor d K) : g y ∈ maxTensor d K := by
  refine ⟨?_, fun x s => ?_⟩
  · rw [apply_none hd hK g h₁ h₂ y]
    exact hy.1
  · obtain ⟨x', s', h⟩ := step_two hd hK g.symm h₂ (by simpa using h₁) x s
    have h1 := h y
    rw [LinearEquiv.symm_symm] at h1
    rw [h1]
    exact hy.2 x' s'

/-- **Step 3.** The maximal tensor product is mapped onto itself. -/
theorem image_maxTensor (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K) :
    g '' maxTensor d K = maxTensor d K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact map_mem_maxTensor hd hK g h₁ h₂ hy
  · intro z hz
    exact ⟨g.symm z, map_mem_maxTensor hd hK g.symm h₂ (by simpa using h₁) hz, by simp⟩

/-- **The minimal tensor product is preserved.** Under the same hypotheses `g` maps the convex
hull of the pure product states onto itself. -/
theorem image_convexHull_prodState (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K) :
    g '' convexHull ℝ (Set.range (prodState : Det d K → Idx d K → ℝ)) =
      convexHull ℝ (Set.range (prodState : Det d K → Idx d K → ℝ)) := by
  obtain ⟨-, π, hπ⟩ := step_one hd hK g h₁ h₂
  have h : g '' Set.range (prodState : Det d K → Idx d K → ℝ) =
      Set.range (prodState : Det d K → Idx d K → ℝ) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨π a, (hπ a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨prodState (π.symm a), ⟨π.symm a, rfl⟩, by rw [hπ, Equiv.apply_symm_apply]⟩
  have h2 := LinearMap.image_convexHull (g : (Idx d K → ℝ) →ₗ[ℝ] (Idx d K → ℝ))
    (Set.range (prodState : Det d K → Idx d K → ℝ))
  conv_rhs => rw [← h]
  exact h2

/-- The product effects `prodEffect x s` are permuted. -/
theorem exists_perm_prodEffect (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a, g (prodState a) ∈ maxTensor d K) (h₂ : ∀ a, g.symm (prodState a) ∈ maxTensor d K) :
    ∃ σ : Equiv.Perm (Setting d × Outcome K), ∀ (x : Setting d) (s : Outcome K) y,
      prodEffect x s ⬝ᵥ g.symm y = prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y := by
  classical
  have hK0 : ∀ i, 0 < K i := fun i => by have := hK i; omega
  have h := fun p : Setting d × Outcome K => step_two hd hK g h₁ h₂ p.1 p.2
  choose fx fs hf using h
  have hinj : Function.Injective fun p : Setting d × Outcome K => (fx p, fs p) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    apply prodEffect_injective hK
    simp only
    apply eq_of_dot_prodState_eq hK0
    intro a
    have hp := hf p (g (prodState a))
    have hq := hf q (g (prodState a))
    rw [LinearEquiv.symm_apply_apply] at hp hq
    rw [hp, hq, hpq.1, hpq.2]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun x s y => ?_⟩
  exact hf (x, s) y

/-- If `g` maps onto itself a set that contains the pure product states and lies in the maximal
tensor product, then `g` and its inverse send every pure product state into the maximal tensor
product. -/
lemma mem_maxTensor_of_image_eq {Ω : Set (Idx d K → ℝ)} (hX : ∀ a, prodState a ∈ Ω)
    (hΩ : Ω ⊆ maxTensor d K) (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)) (hg : g '' Ω = Ω) :
    (∀ a, g (prodState a) ∈ maxTensor d K) ∧ ∀ a, g.symm (prodState a) ∈ maxTensor d K := by
  refine ⟨fun a => hΩ (hg ▸ Set.mem_image_of_mem g (hX a)), fun a => ?_⟩
  have h1 : prodState a ∈ g '' Ω := hg.symm ▸ hX a
  obtain ⟨w, hw, hwa⟩ := h1
  rw [← hwa, LinearEquiv.symm_apply_apply]
  exact hΩ hw

end BoxworldK
