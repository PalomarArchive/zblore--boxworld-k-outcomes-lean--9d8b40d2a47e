/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Solution

/-!
# Axioms of the main results

Fails if the proof of any of the four theorems stated in `Challenge.lean` comes to depend on
anything beyond Lean's three standard axioms.
-/

/--
info: 'BoxworldK.prodStates_permuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.prodStates_permuted

/--
info: 'BoxworldK.prodEffects_permuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.prodEffects_permuted

/--
info: 'BoxworldK.maxTensor_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.maxTensor_preserved

/--
info: 'BoxworldK.reversible_map_of_composite' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxworldK.reversible_map_of_composite
