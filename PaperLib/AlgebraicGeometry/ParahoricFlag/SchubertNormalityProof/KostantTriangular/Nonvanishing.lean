/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.IntegrableHighestWeight
public import Mathlib.Algebra.Lie.SerreConstruction
public import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism
public import TauCeti.RingTheory.DividedPowers.Associative

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Nonvanishing of Serre Generators and Their Divided Powers

For an index set `B` and integer matrix `A : Matrix B B ℤ` satisfying `A i i = 2`,
`A i j ≤ 0` (`i ≠ j`), and `A i j = 0 ↔ A j i = 0`, this module proves that every simple
generator `serreF ℚ A i` and `serreE ℚ A i` is nonzero in `Matrix.ToLieAlgebra ℚ A`, and that
every divided power `Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))`
is nonzero (indeed, `{ (ι (serreE ℚ A i))^n | n : ℕ }` is `ℚ`-linearly independent).

Using the integrable highest-weight representation `hwtSpace A (fun _ ↦ 1)` from
`PaperLib.RepresentationTheory.Lie.IntegrableHighestWeight`,
`hwtE ... i (hwtF ... i (hwtGen A ...)) = hwtH ... i (hwtGen A ...) = hwtGen A ... ≠ 0` gives
`hwtF A (fun _ ↦ 1) i ≠ 0`, hence `serreF ℚ A i ≠ 0` by `TauCeti.serreF_ne_zero`,
`serreE ℚ A i ≠ 0` by `serreChevalleyInvolution`, and linear independence of powers of
`ι (serreE ℚ A i)` via `Module.Basis.pbwBasis`.

## Main declarations

* `AlgebraicGeometry.Parahoric.serreF_ne_zero`: `serreF ℚ A i ≠ 0`.
* `AlgebraicGeometry.Parahoric.serreE_ne_zero`: `serreE ℚ A i ≠ 0`.
* `AlgebraicGeometry.Parahoric.linearIndependent_pow_ι_serreE`: `{ (ι (serreE ℚ A i))^n | n : ℕ }`
  is `ℚ`-linearly independent.
* `AlgebraicGeometry.Parahoric.dividedPower_ι_serreE_ne_zero`:
  `Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ≠ 0`.
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

section Nonvanishing

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- Every lowering generator `serreF ℚ A i` is nonzero when `A` satisfies the Cartan-matrix
sign and symmetry conditions. -/
theorem serreF_ne_zero
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    serreF ℚ A i ≠ 0 := by
  have hsys := isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm
  refine TauCeti.serreF_ne_zero hsys fun hzero ↦ ?_
  have hlie := LinearMap.congr_fun (hsys.lie_E_F_self i) (hwtGen A (fun _ ↦ 1))
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hzero, LinearMap.zero_apply, map_zero, hwtE_hwtGen A (fun _ ↦ 1) hdiag hoff hsymm i,
    map_zero, sub_self, hwtH_hwtGen A (fun _ ↦ 1) i, Nat.cast_one, one_smul] at hlie
  exact hwtGen_ne_zero A (fun _ ↦ 1) hlie.symm

/-- Every raising generator `serreE ℚ A i` is nonzero when `A` satisfies the Cartan-matrix
sign and symmetry conditions. -/
theorem serreE_ne_zero
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    serreE ℚ A i ≠ 0 := by
  intro hzero
  have hF : serreF ℚ A i = 0 := by
    have h := congrArg (serreChevalleyInvolution ℚ A) hzero
    simpa [serreChevalleyInvolution_serreE] using h
  exact serreF_ne_zero A hdiag hoff hsymm i hF

/-- The powers `{ (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))^n | n : ℕ }` are
`ℚ`-linearly independent inside `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)`. -/
theorem linearIndependent_pow_ι_serreE
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    LinearIndependent ℚ (fun n : ℕ ↦
      UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ n) := by
  classical
  have he : serreE ℚ A i ≠ 0 := serreE_ne_zero A hdiag hoff hsymm i
  have hli : LinearIndepOn ℚ id ({serreE ℚ A i} : Set (Matrix.ToLieAlgebra ℚ A)) :=
    (linearIndepOn_singleton_iff ℚ).2 he
  let b := Module.Basis.extend hli
  let idx : hli.extend (Set.subset_univ _) := ⟨serreE ℚ A i, hli.subset_extend _ rfl⟩
  let _ : LinearOrder (hli.extend (Set.subset_univ _)) := IsWellOrder.linearOrder WellOrderingRel
  have hb := b.pbwBasis.linearIndependent
  have hsub : LinearIndependent ℚ (fun n : ℕ ↦ b.pbwBasis (Finsupp.single idx n)) := by
    refine hb.comp (fun n : ℕ ↦ Finsupp.single idx n) ?_
    intro m n h
    simpa using DFunLike.congr_fun h idx
  have heq : (fun n : ℕ ↦ b.pbwBasis (Finsupp.single idx n)) =
      fun n : ℕ ↦ UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ n := by
    funext n
    rw [Module.Basis.pbwBasis_single, Module.Basis.extend_apply_self]
  rwa [← heq]

/-- Every divided power `Associative.dividedPower n (ι (serreE ℚ A i))` is nonzero. -/
theorem dividedPower_ι_serreE_ne_zero
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) (n : ℕ) :
    Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ≠ 0 := by
  have hli := linearIndependent_pow_ι_serreE A hdiag hoff hsymm i
  have hpow : UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ n ≠ 0 := hli.ne_zero n
  rw [Associative.dividedPower_def]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)) hpow

end Nonvanishing

end AlgebraicGeometry.Parahoric
