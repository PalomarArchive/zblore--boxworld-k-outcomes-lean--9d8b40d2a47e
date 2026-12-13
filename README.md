# Reversible maps of composites of boxworld systems with any number of outcomes, in Lean

**Open Quantum Problem 42, "Reversible dynamics on composite systems"** ([IQOQI Vienna, Open Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems), contacts B. Dakić and M. Müller) is about composites of systems in generalised probabilistic theories. For locally tomographic composites of local systems whose reversible transformations act transitively on pure states, it asks whether a reversible transformation that creates correlations forces the state spaces to embed in standard quantum theory.

This repository proves a theorem about one family of local systems: boxworld systems. A boxworld system with `m` measurements of `K` outcomes each has as states every assignment of a probability vector on the outcomes to each measurement, so its state space is a product of `m` simplices, with `K^m` pure states. It extends my earlier repository [boxworld-composites-lean](https://github.com/zblore/boxworld-composites-lean), which proves the same theorem when every measurement has two outcomes, to any number of outcomes. Different systems may have different numbers of measurements and outcomes; within one system all measurements have the same number of outcomes.

> Take finitely many such systems, each with at least one measurement and at least two outcomes, and **any** locally tomographic composite of them, or more generally any set of state vectors that contains the pure product states and is contained in the no-signalling polytope. Then every reversible affine transformation of that set is orthogonal, permutes the pure product states, permutes the product effects, and maps the no-signalling polytope onto itself.

So a reversible transformation of any composite is a reversible transformation of the largest one. When every system has at least two measurements, those are known to be the relabellings (permutations of systems of the same type, and local relabellings of measurements and outcomes). Together: when every system has at least two measurements, no composite of these systems, from the smallest to the largest, has a reversible transformation other than a relabelling.

**What was known.**

- For the largest composite (the maximal tensor product, the no-signalling polytope, "boxworld"), when every system has at least two measurements, the reversible transformations are the relabellings: D. Gross, M. Müller, R. Colbeck and O. C. O. Dahlsten, "All reversible dynamics in maximally non-local theories are trivial", Phys. Rev. Lett. 104, 080402 (2010), [arXiv:0910.1840](https://arxiv.org/abs/0910.1840), Theorem 1, for identical systems; S. W. Al-Safi and A. J. Short, "Reversible dynamics in strongly non-local Boxworld systems", J. Phys. A 47, 325303 (2014), [arXiv:1312.3931](https://arxiv.org/abs/1312.3931), Theorem 2, for systems of different types.
- Also for the largest composite, Theorem 2 of Gross et al. states that every reversible transformation maps pure product states to pure product states, even with classical systems (a single measurement) present and with numbers of measurements and outcomes that vary between systems. So for that one composite, the conclusion that the pure product states are permuted is already stated there.
- For the smallest composite (the minimal tensor product, with no entangled states), J. G. Richens, J. H. Selby and S. W. Al-Safi, "Entanglement is an inevitable feature of any non-classical theory", Phys. Rev. Lett. 119, 080503 (2017), [arXiv:1610.00682](https://arxiv.org/abs/1610.00682), prove that all locally reversible interactions, in the sense of their Definition 4, are trivial when the local state spaces have no classical direct-sum degrees of freedom (Theorem 2). This is not a classification of all reversible transformations of a minimal composite.
- For the composites in between, the two-outcome case is my earlier repository (Palomar entry PALOMAR-2026-12-07-000045). The entry for this problem on openquantumproblems.com ([F12](https://openquantumproblems.com/p/F12); catalogue data read 12 December 2026) lists, among the cases still open, "composites strictly between the minimal and maximal tensor products for local systems other than two-outcome boxworld cubes (for example, boxworld systems with more than two outcomes, or regular polygons)".

**As far as I could find, the theorem is new for the composites strictly between the smallest and the largest, and in the form with two inclusions below.** Two searches found no earlier statement (their scope and limits are under "Related work"). Nobody working in this field has checked that yet. The theorem and its proof have not been published anywhere else; the proof is written out below, and the Lean checks it.

## The statements

States are vectors in homogeneous coordinates. On the outcomes of a system with `K` outcomes, fix the normalised Helmert basis `basisFn K k`, `k = 0, …, K - 2`, of the functions with mean zero; together with the constant function `1` it is orthonormal for the uniform measure. An index `J : Idx d K` picks, for each system, either nothing or one of its measurements and one of these basis functions; the coordinate of a state at `J` is the expectation of the product of the chosen basis functions of the outcomes of the chosen measurements, and the coordinate at the empty choice is the normalisation `1`. Taking these vectors as the states of a composite is the assumption of local tomography. For two outcomes the basis function is the sign `±1` of the outcome, and the coordinates are the correlators of the earlier repository.

- `prodState a` is the pure product state in which every measurement of every system has the definite outcome given by `a`.
- `prodEffect x s` is the product effect "the measurements `x`, one per system, give the outcomes `s`". Its value on a state `y` is the dot product `prodEffect x s ⬝ᵥ y`.
- `maxTensor d K` is the set of normalised vectors on which every product effect is nonnegative. When every system has at least one measurement and at least one outcome, this is the maximal tensor product of the local systems, which is their no-signalling polytope.

```lean
theorem reversible_map_of_composite (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (Ω : Set (Idx d K → ℝ)) (hX : ∀ a : Det d K, prodState a ∈ Ω) (hΩ : Ω ⊆ maxTensor d K)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ)) (hg : g '' Ω = Ω) :
    (∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z) ∧
      (∃ π : Equiv.Perm (Det d K), ∀ a : Det d K, g (prodState a) = prodState (π a)) ∧
      (∃ σ : Equiv.Perm (Setting d × Outcome K),
        ∀ (x : Setting d) (s : Outcome K) (y : Idx d K → ℝ),
          prodEffect x s ⬝ᵥ g.symm y = prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y) ∧
      g '' maxTensor d K = maxTensor d K
```

Nothing is assumed about `Ω` beyond the two inclusions: no convexity, no closedness, no symmetry. The same four conclusions hold under a weaker hypothesis, that `g` and its inverse both send every pure product state into the maximal tensor product. They are stated separately:

```lean
theorem prodStates_permuted (d K : Fin N → ℕ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 2 ≤ K i)
    (g : (Idx d K → ℝ) ≃ₗ[ℝ] (Idx d K → ℝ))
    (h₁ : ∀ a : Det d K, g (prodState a) ∈ maxTensor d K)
    (h₂ : ∀ a : Det d K, g.symm (prodState a) ∈ maxTensor d K) :
    (∀ y z : Idx d K → ℝ, g y ⬝ᵥ g z = y ⬝ᵥ z) ∧
      ∃ π : Equiv.Perm (Det d K), ∀ a : Det d K, g (prodState a) = prodState (π a)

theorem prodEffects_permuted ... :   -- same hypotheses
    ∃ σ : Equiv.Perm (Setting d × Outcome K),
      ∀ (x : Setting d) (s : Outcome K) (y : Idx d K → ℝ),
        prodEffect x s ⬝ᵥ g.symm y = prodEffect (σ (x, s)).1 (σ (x, s)).2 ⬝ᵥ y

theorem maxTensor_preserved ... :    -- same hypotheses
    g '' maxTensor d K = maxTensor d K
```

All four are in the namespace `BoxworldK`. The full text, with the definitions, is in `Challenge.lean`.

Four points about the statements.

- **Linear maps of the homogeneous space are the affine maps of the states.** An affine bijection `v ↦ A v + b` of the normalised vectors is the restriction of the linear bijection `(t, v) ↦ (t, A v + t b)` of the ambient space. In the other direction, the hypotheses force `g` to preserve the normalisation coordinate (`apply_none`) and to fix the centre of the pure product states (`apply_single_none`). So the first conclusion says that the affine map has no translation part and is orthogonal.
- **The basis does not matter.** Another choice of orthonormal basis functions on each outcome set changes the coordinates by an orthogonal map, so orthogonality in the Helmert coordinates is orthogonality in any of them.
- **"Product effect" means `prodEffect x s` only**, a product of one outcome effect per system. The conclusion about product effects makes no permutation claim about products that contain a unit effect.
- **Every system needs a measurement and at least one outcome.** With a system that has no measurement there is no joint setting, `maxTensor` is all the normalised vectors, and the theorem fails (`hd_needed` in `audit/Control.lean`); with a system that has no outcome it fails too (`zero_outcomes_fails`). The formal theorems assume at least two outcomes per system. A one-outcome system is a one-point factor and can be omitted mathematically; that reduction is not formalised here.

## What this says about Problem 42

Reducible systems can admit controlled reversible gates (S. W. Al-Safi and J. Richens, "Reversibility and the structure of the local state space", [arXiv:1508.03491](https://arxiv.org/abs/1508.03491), Theorem 2). The F12 entry restates the conjecture for irreducible local systems and marks it "claimed-solved" in the negative ([catalogue data at commit a76caeeb](https://github.com/jpbruneton/open_quantum_problems/blob/a76caeeb/app/data/cat-foundations.js)). Its recorded square-gbit counterexample has two local systems, each the minimal tensor product of a square gbit and a qubit; the reversible interaction acts on their qubit factors.

Boxworld systems with at least two measurements are irreducible, and their symmetries act transitively on their pure states, so they are local systems of the kind the problem is about. For them the theorem here, with the cited boxworld classifications, says that the premise of the conjecture never holds: no composite has a reversible transformation that creates correlations. For two systems with two measurements of three outcomes each, for example, the composites run from the convex hull of the 81 pure product states to the no-signalling polytope, which contains a three-outcome Popescu-Rohrlich box outside that hull (`pr3_mem_maxTensor`, `pr3_not_mem_convexHull`); every one of them has only relabellings.

This is not a proof or a disproof of the conjecture, and it says nothing about other local systems.

A system with a single measurement is classical. The four conclusions still hold then, but the step to "relabelling" does not: a classical system can control a permutation of the outcomes of another system, which permutes the pure product states and the effects `prodEffect x s` and is not a relabelling. For two classical bits this is the CNOT gate.

## The proof

Write `Q` for the number of indices, `Q = ∏ᵢ (1 + dᵢ (Kᵢ - 1))`, and `|X|` for the number of pure product states `x_a`, `|X| = ∏ᵢ Kᵢ^dᵢ`. Let `g` be a linear bijection such that `g` and its inverse send every `x_a` into the maximal tensor product.

With no systems, the homogeneous space is one-dimensional, the only normalised state is `1`, and the hypotheses force `g` to be the identity; the support lemma below is also immediate, since there is one assignment and the empty product effect is `1`. So assume at least one system in the argument below.

1. **The pure product states are a tight frame** (`sum_prodState_mul`): `Σ_a x_a x_aᵀ = |X| I`. Average over the pure product states with the uniform weight, so that all the outcomes are independent and uniform. The coordinate of `x_a` at an index is a product, over the chosen systems, of basis functions of outcomes. Two different indices differ at some system, where either one leaves the system out, or both choose the same measurement and different basis functions, or they choose different measurements; in each case a factor with mean zero appears. At equal indices every factor has mean square one.
2. **The maximal tensor product lies in a ball that it touches only at the pure product states** (`dotProduct_self_le`, `exists_prodState_of_dotProduct_self_eq`). Group the indices into patterns: a pattern is a set `T` of systems with one measurement for each; its indices differ only in the basis functions. For a state `y` in the maximal tensor product, let `q` be its probability table on the outcomes of `T` for these measurements. By completeness of each local basis, the sum of the squares of the coordinates of `y` in the pattern is `Σ_{s,t} q(s) q(t) ∏_{i ∈ T} (Kᵢ [sᵢ = tᵢ] - 1)`. Each factor is `Kᵢ - 1` or `-1`, so this is at most `w_T = ∏_{i ∈ T} (Kᵢ - 1)`. Summing over patterns, `y·y ≤ Σ_T (∏_{i∈T} dᵢ) w_T = Q`. If `y·y = Q`, every one-system pattern is at its maximum, which forces every local measurement to have a deterministic outcome; then every table is deterministic and `y` is a pure product state.
3. **Step 1: `g` is orthogonal and permutes the pure product states** (`frobenius_le`, `step_one_matrix`, `step_one`). Let `G` and `H` be the matrices of `g` and its inverse. By 1, `Σ_a |G x_a|² = |X| |G|²` with the Frobenius norm, and by 2 each term is at most `Q`. So `|G|² ≤ Q`, and in the same way `|H|² ≤ Q`. Since `tr(GH) = Q`,

   ```
   0 ≤ |G - Hᵀ|² = |G|² + |H|² - 2 tr(GH) ≤ 0.
   ```

   So `Hᵀ = G`, which says that `g` is orthogonal. Then `|G|² = Q`, so every `|G x_a|²` equals `Q`, and by 2 every `g x_a` is a pure product state. An injective map of a finite set into itself is a permutation.
4. **The support lemma** (`Block.lean`, `Split.lean`, `support_lemma`). Let a linear functional be nonnegative on all the pure product states and nonzero on one of them. Then it is nonzero on at least `|X| / ∏ᵢ Kᵢ` of them, and if it is nonzero on exactly that many it is a positive multiple of a product effect. The proof is by induction on the number of systems.
   - *One system with `m` measurements of `K` outcomes.* On the pure states the functional is `f(a) = c + Σ_x g_x(a_x)`; shift constants so that every `g_x` has least value `0`. Then `c ≥ 0`. If `c > 0`, `f` has no zeros. If `c = 0`, `f(a) = 0` exactly when every `g_x(a_x) = 0`, so the zero set is the product of the zero sets `Z_x` of the `g_x`. Some `g_x` is not zero, and its zero set has at most `K - 1` elements. So `f` is nonzero on at least `K^(m-1)` pure states. Equality forces exactly one `g_x` to be nonzero, with exactly `K - 1` zeros, so `f` is a positive multiple of the outcome effect "measurement `x` gives outcome `s`".
   - *The bound.* Write a pure product state as `(a, b)`, with `a` for the first system and `b` for the others. For fixed `b`, `f(·, b)` is a functional of the first system, nonnegative on its pure states; for fixed `a`, `f(a, ·)` is a functional of the other systems, nonnegative on their pure product states. Let `B` be the set of `b` for which `f(·, b)` is not identically zero. Pick `a_0` with `f(a_0, ·)` not identically zero. Its support lies in `B`, so by induction `B` is at least as large as the bound for the other systems. For each `b` in `B`, `f(·, b)` is nonzero on at least `K₁^(d₁-1)` pure states. Multiplying gives the bound.
   - *Equality.* Then `B` has the least size, and for every `a_0` with `f(a_0, ·)` not identically zero, the support of `f(a_0, ·)` is all of `B`. By induction `f(a_0, ·) = λ(a_0) E_{a_0}` with `λ(a_0) > 0` and `E_{a_0}` a product effect of the other systems with support `B`. The support determines the product effect, because a measurement whose outcome is fixed on `B` is the chosen one, and every other measurement takes all its values on `B`. So `E_{a_0} = E` for all `a_0`, and `f(a, b) = λ(a) E(b)` with `λ(a) = 0` where `f(a, ·)` vanishes. For `b_*` in `B`, `λ = f(·, b_*)` is a functional of the first system, nonnegative and nonzero on exactly `K₁^(d₁-1)` pure states, so it is a positive multiple of an outcome effect by the one-system case.
5. **Step 2: product effects go to product effects** (`step_two`, `exists_perm_prodEffect`). For a product effect `e`, the functional `e ∘ g⁻¹` takes on the pure product states the values of `e` in another order: `1` at exactly `|X| / ∏ᵢ Kᵢ` of them and `0` at the rest. By 4 it agrees on the pure product states with a positive multiple of a product effect. The multiplier is `1`, since both functionals take the value `1` on their nonempty support. The pure product states span the space, so `e ∘ g⁻¹` is that product effect. Distinct labels give distinct product effects (`prodEffect_injective`), and the map from `e` to `e ∘ g⁻¹` is injective, so on the finite set of product effects it is a permutation.
6. **Step 3: the maximal tensor product is preserved** (`image_maxTensor`). For `y` in the maximal tensor product and a product effect `e`, `e(g y) = (e ∘ g)(y) ≥ 0`, because `e ∘ g` is a product effect by Step 2 for the inverse. The normalisation is preserved as well (`apply_none`). So `g` maps the maximal tensor product into itself, and so does its inverse.

For a set `Ω` with `g '' Ω = Ω` between the pure product states and the maximal tensor product, `g` and its inverse send the pure product states into `Ω`, so the hypotheses hold (`reversible_map_of_composite`).

As in the two-outcome case, Step 1 is an instance of John's theorem on the ellipsoid of least volume (M. Henk, "Löwner-John ellipsoids", Theorem 2.1): by 1 the ball of radius `√(Q - 1)` about the centre (the vector that is `1` at the empty index and `0` elsewhere), in the hyperplane of normalised vectors, is the ellipsoid of least volume containing the pure product states, and by 2 it contains the maximal tensor product. The Lean follows the elementary computation above and does not use John's theorem.

What changes from two outcomes: there, every coordinate of a state of the maximal tensor product lies in `[-1, 1]`. With three or more outcomes a single coordinate can exceed `1` (for two systems with two measurements of three outcomes each, the largest Helmert coordinate on the maximal tensor product is `2`), so step 2 bounds each pattern of coordinates jointly. The support lemma's one-system case uses the zero sets of the `g_x` in place of signs.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that the four theorems use only `propext`, `Classical.choice` and `Quot.sound`; the end of `audit/Control.lean` does the same for the controls.
- **The definitions mean what they should.** `BoxworldK/Faithful.lean`, which the theorems do not use, proves: the pure product states and their convex hull lie in `maxTensor`; `maxTensor` is convex; the probabilities of a table sum to the normalisation; the tables are no-signalling; and a normalised vector is in `maxTensor d K` exactly when every product of local functionals that are nonnegative on the local state spaces is nonnegative on it (`mem_maxTensor_iff_forall_pos`). So `maxTensor` is the maximal tensor product, and not only the set cut out by the outcome effects. That every normalised no-signalling table arises from a vector is the expansion of the table in the product basis; it is not formalised.
- **Controls.** `audit/Control.lean` checks the hypotheses and the definitions without using the theorems, except for one end-to-end example (`cyclic_permutes`) that applies them to a cyclic permutation of outcomes. The identity meets the hypotheses with `Ω` the maximal tensor product and with `Ω` the bare set of pure product states. A cyclic permutation of the outcomes of one measurement is a map other than the identity that meets them. The hypothesis that every system has a measurement cannot be dropped (`hd_needed`), nor can outcome counts of zero be allowed (`zero_outcomes_fails`), nor can the hypothesis on the inverse be dropped (`h₂_needed`: a contraction towards the centre sends every pure product state into the maximal tensor product and is not orthogonal). For two systems with two measurements of three outcomes each, the three-outcome Popescu-Rohrlich box is in `maxTensor` and not in the convex hull of the pure product states (a Bell functional is at most `3` on the pure product states and `4` on the box), so the two ends differ.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`, sandboxed on Linux, against `Challenge.lean`.

## Related work

- **The searches for an earlier statement.** According to my search records, the search of 6 December 2026, for the two-outcome repository, screened the titles of the 141 papers that Semantic Scholar lists as citing arXiv:0910.1840, 1312.3931, 1508.03491 and 1610.00682, read the abstracts of the twelve nearest and those four papers in full, and searched the web and the Palomar registry. It found no statement of the theorem for composites of boxworld systems between the largest and the smallest. On 12 December 2026 a second search, run with Claude Code, checked what had appeared since 1 December: the openquantumproblems.com catalogue and its issues, the OpenRSI Physics Commons, GitHub, the Palomar registry and arXiv. It found no statement of the case with more than two outcomes. The limits: Semantic Scholar's lists are incomplete; Google Scholar, MathSciNet and zbMATH were not searched; and a short argument could sit as a remark in a paper on another topic.
- **A warning about scope.** For two parties with two settings and two outcomes, if only the four correlators are kept and the marginals dropped, the set of quantum correlations has 192 symmetries against 64 relabellings (T. P. Le, C. Meroni, B. Sturmfels, R. F. Werner and T. Ziegler, [arXiv:2111.06270](https://arxiv.org/abs/2111.06270), Section 2.4). The theorem here is for the full state space, with marginals.
- **Other Lean work.** [boxworld-composites-lean](https://github.com/zblore/boxworld-composites-lean) is the two-outcome case; this repository follows its structure and does not import it. [Physlib](https://github.com/leanprover-community/physlib) has a general framework for probabilistic theories in the order-unit style, where my search of 6 December 2026 found no boxworld composite. The [OpenRSI Physics Commons](https://github.com/OpenRSI-Foundation/physics-commons) lists Problem 42 as PC-289; its task files were not inspected. This repository uses neither.

## Not covered

- **The relabelling step.** That a reversible transformation of the maximal tensor product is a relabelling, when every system has at least two measurements, is cited and not formalised.
- **Measurements with different numbers of outcomes within one system.** Step 1 still holds then, by the same argument with a weight for each pattern, but the support lemma no longer picks out every product effect: its minimal supports are only those of the measurements with the most outcomes. This case is not proved here.
- **Other local state spaces**, for example regular polygons and balls.
- **The conjecture itself.** Embeddability in quantum theory is not addressed.
- **The converse.** When every system has at least two measurements, the theorem together with the cited classifications says that every reversible map of a composite is a relabelling. It does not say that every relabelling preserves each composite.

## Files

- `Challenge.lean` states the four theorems, ending in `sorry`. It imports only Mathlib, and a fresh `lake build` prints its four `sorry` warnings, as expected.
- `BoxworldK/Defs.lean`: the definitions, as in `Challenge.lean`.
- `BoxworldK/Basic.lean`: the Helmert basis, the tight frame (item 1) and the expansion of a vector in product effects.
- `BoxworldK/Norm.lean`: the ball (item 2).
- `BoxworldK/Frobenius.lean`: Step 1 (item 3).
- `BoxworldK/Block.lean`, `Split.lean`, `Support.lean`: the support lemma (item 4).
- `BoxworldK/Main.lean`: Steps 2 and 3 (items 5 and 6) and the version for a composite `Ω`.
- `BoxworldK/Faithful.lean`: the checks of the definitions.
- `Solution.lean` restates the four theorems with the Challenge's text and proves each from the library.
- `audit/Axioms.lean`, `audit/Control.lean`: the checks above.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean -DautoImplicit=false audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I asked Claude Code to survey the open problems on the IQOQI list on 12 December 2026, and one of its agents (Claude Opus 5.5) sketched how the two-outcome proof extends to more outcomes. The written proof and the Lean were done with Claude Code (Claude Opus 5.5) the same day. Two AI models, Claude Fable 5.2 in a fresh context and GPT-6 Astra, reviewed the written proof and then the Lean; see `formalization.yaml`. No person working in this field has checked the proof or the searches yet.

## Licence

Apache 2.0.
