/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.CliffordAlgebra.Bogolyubov
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.FullCover
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Realization

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Units
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CharP.Invertible
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

/-!
# Bridging Clifford Lipschitz, Full-Cover, and Spin Actions with Bogolyubov Automorphisms

This module unifies the twisted-conjugation actions of the Lipschitz group, the normalized
Clifford full cover, and the Spin group with the Bogolyubov automorphism and graded derivation
theory of `CliffordAlgebra Q` under standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.orthogonalBogolyubovAutHom`: the group
  homomorphism `O(Q) →* Aut_R(Cl(Q))` lifting an orthogonal transformation to its Bogolyubov
  automorphism.
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.lipschitzBogolyubovAutHom`,
  `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.fullCoverBogolyubovAutHom`, and
  `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.spinBogolyubovAutHom`: the induced
  homomorphisms from `lipschitzGroup Q`, `cliffordFullCover Q`, and `spinGroup Q` into
  `Aut_R(Cl(Q))`.
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.bogolyubovAutDerivCongr`: conjugation of
  `TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)` by a Bogolyubov automorphism.
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.skewAdjointBogolyubovDerivHom`: the Lie
  algebra homomorphism
  `skewAdjointLieSubalgebra Q.polarBilin →ₗ⁅R⁆ derivationLieAlgebra R (Cl(Q))`.

## Main results

* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.lipschitzAction_induces_bogolyubovAut`:
  identifies the Bogolyubov automorphism induced by a Lipschitz element with twisted conjugation on
  generators, plain conjugation `g * a * g⁻¹` on all of `Cl(Q)` when `g` is even, and
  grade-involuted conjugation `g * involute a * g⁻¹` when `g` is odd, together with
  specializations to `spinGroup Q` and `cliffordFullCover Q`.
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.bogolyubovAut_comp_orthogonalHom_simp`:
  functorial simplification and compatibility identities across `lipschitzToOrthogonal`,
  `cliffordFullCoverToOrthogonal`, `spinToCliffordFullCover`, and `AlgEquiv` multiplication,
  plus conjugation equivariance on `IsEvenDerivation` and `IsOddDerivation`.
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.spinToFullCover_kerInScalarUnits`: general and
  `¬IsSquare (-1)` kernel characterizations of `spinToCliffordFullCover` and
  `cliffordFullCoverToOrthogonal` inside `(scalarUnits Q hv).range` (verified internally on a
  concrete complex sharpness example where `scalarUnits Q hv Complex.I` lies in the full-cover
  kernel outside the Spin image).
* `PaperLib.LinearAlgebra.LipschitzBogolyubovInterop.skewAdjoint_induces_evenBogolyubovDeriv`:
  proves that `skewAdjointBogolyubovDerivHom` lands in `IsEvenDerivation`, preserves `even Q` and
  `evenOdd Q 1` via `TauCeti.stableDerivations`, intertwines Bogolyubov conjugation, and for
  finite-dimensional nondegenerate forms agrees with `TauCeti.innerDerivation` composed with
  `CliffordAlgebra.soEquivQuadratic` (accompanied by internal real hyperbolic-plane verifications
  for an even norm-`-1` full-cover element acting as `-id` and a nonzero skew-adjoint boost
  realized by an even, non-odd inner bivector derivation).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1990
  (DOI: 10.1515/9781400883912).
* C. C. Chevalley, *The Algebraic Theory of Spinors and Clifford Algebras*, Springer, 1996
  (DOI: 10.1007/978-3-642-60934-3).
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007 (ISBN: 978-3-540-35338-6).
-/

public section

namespace PaperLib.LinearAlgebra.LipschitzBogolyubovInterop

open CliffordAlgebra

/-! ### Part 1: Bundled Bogolyubov automorphism homomorphisms and Lipschitz conjugation -/

section AutomorphismHoms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The group homomorphism from the orthogonal group of a quadratic form `Q` to the
`R`-algebra automorphism group of `CliffordAlgebra Q`, sending an isometry `g` to its
Bogolyubov automorphism. -/
def orthogonalBogolyubovAutHom (Q : QuadraticForm R M) :
    TauCeti.QuadraticMap.orthogonalGroup Q →* (CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q) where
  toFun g := CliffordAlgebra.bogolyubovAut Q (g : M ≃ₗ[R] M)
    (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g.2)
  map_one' := by
    symm
    refine CliffordAlgebra.bogolyubovAut_unique Q _ _ 1 fun v ↦ ?_
    rfl
  map_mul' g₁ g₂ := by
    symm
    refine CliffordAlgebra.bogolyubovAut_unique Q _ _
      (CliffordAlgebra.bogolyubovAut Q (g₁ : M ≃ₗ[R] M)
          (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g₁.2) *
        CliffordAlgebra.bogolyubovAut Q (g₂ : M ≃ₗ[R] M)
          (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g₂.2)) fun v ↦ ?_
    change CliffordAlgebra.bogolyubovAut Q (g₁ : M ≃ₗ[R] M) _
      (CliffordAlgebra.bogolyubovAut Q (g₂ : M ≃ₗ[R] M) _ (ι Q v)) = _
    rw [CliffordAlgebra.bogolyubovAut_ι, CliffordAlgebra.bogolyubovAut_ι]
    rfl

/-- Defining formula for `orthogonalBogolyubovAutHom`. -/
theorem orthogonalBogolyubovAutHom_def (Q : QuadraticForm R M)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    orthogonalBogolyubovAutHom Q g =
      CliffordAlgebra.bogolyubovAut Q (g : M ≃ₗ[R] M)
        (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g.2) := by
  rfl

/-- Action of `orthogonalBogolyubovAutHom Q g` on Clifford generators `ι Q v`. -/
@[simp]
theorem orthogonalBogolyubovAutHom_apply_ι (Q : QuadraticForm R M)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) (v : M) :
    orthogonalBogolyubovAutHom Q g (ι Q v) = ι Q ((g : M ≃ₗ[R] M) v) :=
  CliffordAlgebra.bogolyubovAut_ι Q (g : M ≃ₗ[R] M)
    (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g.2) v

/-- Action of `(orthogonalBogolyubovAutHom Q g).symm` on Clifford generators `ι Q v`. -/
@[simp]
theorem orthogonalBogolyubovAutHom_symm_apply_ι (Q : QuadraticForm R M)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) (v : M) :
    (orthogonalBogolyubovAutHom Q g).symm (ι Q v) = ι Q ((g : M ≃ₗ[R] M).symm v) := by
  apply (orthogonalBogolyubovAutHom Q g).injective
  rw [AlgEquiv.apply_symm_apply, orthogonalBogolyubovAutHom_apply_ι, LinearEquiv.apply_symm_apply]

/-- When `2` is invertible, `orthogonalBogolyubovAutHom Q` is injective because `ι Q` is
injective. -/
theorem orthogonalBogolyubovAutHom_injective (Q : QuadraticForm R M) [Invertible (2 : R)] :
    Function.Injective (orthogonalBogolyubovAutHom Q) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hv := DFunLike.congr_fun h (ι Q v)
  rw [orthogonalBogolyubovAutHom_apply_ι, orthogonalBogolyubovAutHom_apply_ι] at hv
  exact CliffordAlgebra.ι_injective Q hv

/-- The Bogolyubov automorphism homomorphism on the Lipschitz group `lipschitzGroup Q`. -/
def lipschitzBogolyubovAutHom (Q : QuadraticForm R M) [Invertible (2 : R)] :
    lipschitzGroup Q →* (CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q) :=
  (orthogonalBogolyubovAutHom Q).comp (lipschitzToOrthogonal Q)

/-- Defining formula for `lipschitzBogolyubovAutHom`. -/
theorem lipschitzBogolyubovAutHom_def (Q : QuadraticForm R M) [Invertible (2 : R)] :
    lipschitzBogolyubovAutHom Q =
      (orthogonalBogolyubovAutHom Q).comp (lipschitzToOrthogonal Q) := by
  rfl

/-- Action of `lipschitzBogolyubovAutHom Q g` on Clifford generators `ι Q v`. -/
@[simp]
theorem lipschitzBogolyubovAutHom_apply_ι (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : lipschitzGroup Q) (v : M) :
    lipschitzBogolyubovAutHom Q g (ι Q v) = ι Q (lipschitzVectorAction Q g v) := by
  rw [lipschitzBogolyubovAutHom, MonoidHom.comp_apply, orthogonalBogolyubovAutHom_apply_ι,
    coe_lipschitzToOrthogonal_apply]

/-- The Bogolyubov automorphism homomorphism on the normalized full cover `cliffordFullCover Q`. -/
noncomputable def fullCoverBogolyubovAutHom (Q : QuadraticForm R M) [Invertible (2 : R)] :
    cliffordFullCover Q →* (CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q) :=
  (orthogonalBogolyubovAutHom Q).comp (cliffordFullCoverToOrthogonal Q)

/-- Defining formula for `fullCoverBogolyubovAutHom`. -/
theorem fullCoverBogolyubovAutHom_def (Q : QuadraticForm R M) [Invertible (2 : R)] :
    fullCoverBogolyubovAutHom Q =
      (orthogonalBogolyubovAutHom Q).comp (cliffordFullCoverToOrthogonal Q) := by
  rfl

/-- Action of `fullCoverBogolyubovAutHom Q x` on Clifford generators `ι Q v`. -/
@[simp]
theorem fullCoverBogolyubovAutHom_apply_ι (Q : QuadraticForm R M) [Invertible (2 : R)]
    (x : cliffordFullCover Q) (v : M) :
    fullCoverBogolyubovAutHom Q x (ι Q v) =
      ι Q (lipschitzVectorAction Q (x : lipschitzGroup Q) v) := by
  rw [fullCoverBogolyubovAutHom, MonoidHom.comp_apply, cliffordFullCoverToOrthogonal_apply,
    orthogonalBogolyubovAutHom_apply_ι, coe_lipschitzToOrthogonal_apply]

/-- The Bogolyubov automorphism homomorphism on the Spin group `spinGroup Q`. -/
noncomputable def spinBogolyubovAutHom (Q : QuadraticForm R M) [Invertible (2 : R)] :
    spinGroup Q →* (CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q) :=
  (orthogonalBogolyubovAutHom Q).comp (spinToOrthogonal Q)

/-- Defining formula for `spinBogolyubovAutHom`. -/
theorem spinBogolyubovAutHom_def (Q : QuadraticForm R M) [Invertible (2 : R)] :
    spinBogolyubovAutHom Q = (orthogonalBogolyubovAutHom Q).comp (spinToOrthogonal Q) := by
  rfl

/-- Action of `spinBogolyubovAutHom Q s` on Clifford generators `ι Q v`. -/
@[simp]
theorem spinBogolyubovAutHom_apply_ι (Q : QuadraticForm R M) [Invertible (2 : R)]
    (s : spinGroup Q) (v : M) :
    spinBogolyubovAutHom Q s (ι Q v) = ι Q (spinVectorAction Q s v) := by
  rw [spinBogolyubovAutHom, MonoidHom.comp_apply, orthogonalBogolyubovAutHom_apply_ι,
    coe_spinToOrthogonal_apply]

/-- For an even Lipschitz element `g`, the Bogolyubov automorphism induced by
`lipschitzToOrthogonal Q g` equals plain inner conjugation `a ↦ g * a * g⁻¹` on all of
`CliffordAlgebra Q`. -/
theorem lipschitzBogolyubovAutHom_apply_of_mem_even (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : lipschitzGroup Q)
    (hg : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q)
    (a : CliffordAlgebra Q) :
    lipschitzBogolyubovAutHom Q g a =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * a *
        (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hinv : involute (Q := Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    apply involute_eq_of_mem_even
    rw [← even_toSubmodule]
    exact hg
  have hmul : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 :=
    Units.mul_inv (g : (CliffordAlgebra Q)ˣ)
  have hmul' : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 :=
    Units.inv_mul (g : (CliffordAlgebra Q)ˣ)
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, hmul, mul_one]
  | ι m =>
    rw [lipschitzBogolyubovAutHom_apply_ι, ι_lipschitzVectorAction_apply, hinv]
  | mul x y hx hy =>
    rw [map_mul, hx, hy]
    calc
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * y *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
        = ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
            ((((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) * y *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp only [mul_assoc]
      _ = ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (x * y) *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [hmul', mul_one]; simp only [mul_assoc]
  | add x y hx hy =>
    rw [map_add, hx, hy, mul_add, add_mul]

/-- For an odd Lipschitz element `g`, the Bogolyubov automorphism induced by
`lipschitzToOrthogonal Q g` equals grade-involuted conjugation `a ↦ g * involute a * g⁻¹` on all
of `CliffordAlgebra Q`. -/
theorem lipschitzBogolyubovAutHom_apply_of_mem_odd (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : lipschitzGroup Q)
    (hg : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 1)
    (a : CliffordAlgebra Q) :
    lipschitzBogolyubovAutHom Q g a =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute a *
        (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hinv : involute (Q := Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      -((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
    involute_eq_of_mem_odd hg
  have hmul : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 :=
    Units.mul_inv (g : (CliffordAlgebra Q)ˣ)
  have hmul' : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 :=
    Units.inv_mul (g : (CliffordAlgebra Q)ˣ)
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, hmul, mul_one]
  | ι m =>
    rw [lipschitzBogolyubovAutHom_apply_ι, ι_lipschitzVectorAction_apply, hinv, involute_ι,
      neg_mul, mul_neg]
  | mul x y hx hy =>
    rw [map_mul, hx, hy, map_mul]
    calc
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute x *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute y *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
        = ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute x *
            ((((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
              ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) * involute y *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            simp only [mul_assoc]
      _ = ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (involute x * involute y) *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
            rw [hmul', mul_one]; simp only [mul_assoc]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, mul_add, add_mul]

/-- The Lipschitz twisted-conjugation action `lipschitzToOrthogonal Q g` induces the Bogolyubov
automorphism agreeing with `ι Q (vectorMap Q g m) = involute g * ι Q m * g⁻¹` on vectors, with
plain conjugation `g * a * g⁻¹` when `g` is even, and with grade-involuted conjugation
`g * involute a * g⁻¹` when `g` is odd. -/
theorem lipschitzAction_induces_bogolyubovAut (Q : QuadraticForm R M) [Invertible (2 : R)]
    (g : lipschitzGroup Q) :
    (∀ m : M,
      orthogonalBogolyubovAutHom Q (lipschitzToOrthogonal Q g) (ι Q m) =
        ι Q (vectorMap Q (g : (CliffordAlgebra Q)ˣ) m) ∧
      ι Q (vectorMap Q (g : (CliffordAlgebra Q)ˣ) m) =
        involute (Q := Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q m *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∧
    (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q →
      ∀ a : CliffordAlgebra Q,
        orthogonalBogolyubovAutHom Q (lipschitzToOrthogonal Q g) a =
          ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * a *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∧
    (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 1 →
      ∀ a : CliffordAlgebra Q,
        orthogonalBogolyubovAutHom Q (lipschitzToOrthogonal Q g) a =
          ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute a *
            (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  refine ⟨fun m ↦ ?_, fun hge a ↦ ?_, fun hgo a ↦ ?_⟩
  · have hmem :
        involute (Q := Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q m *
          (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
          LinearMap.range (ι Q) := by
      rw [← ι_lipschitzVectorAction_apply]
      exact LinearMap.mem_range_self (ι Q) _
    have hvec := ι_vectorMap_apply_of_mem_range_ι Q hmem
    refine ⟨?_, hvec⟩
    rw [orthogonalBogolyubovAutHom_apply_ι, coe_lipschitzToOrthogonal_apply,
      ι_lipschitzVectorAction_apply, hvec]
  · exact lipschitzBogolyubovAutHom_apply_of_mem_even Q g hge a
  · exact lipschitzBogolyubovAutHom_apply_of_mem_odd Q g hgo a

/-- Specialization of `lipschitzAction_induces_bogolyubovAut` to `spinGroup Q`: every Spin
element `s` acts on all of `CliffordAlgebra Q` by inner conjugation `a ↦ s * a * star s`. -/
theorem spinBogolyubovAutHom_apply (Q : QuadraticForm R M) [Invertible (2 : R)]
    (s : spinGroup Q) (a : CliffordAlgebra Q) :
    spinBogolyubovAutHom Q s a = (s : CliffordAlgebra Q) * a * star (s : CliffordAlgebra Q) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, spinGroup.mul_star_self_of_mem s.2,
      mul_one]
  | ι m =>
    rw [spinBogolyubovAutHom_apply_ι, ι_spinVectorAction_apply]
  | mul x y hx hy =>
    rw [map_mul, hx, hy]
    calc
      (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) *
          ((s : CliffordAlgebra Q) * y * star (s : CliffordAlgebra Q))
        = (s : CliffordAlgebra Q) * x * (star (s : CliffordAlgebra Q) * (s : CliffordAlgebra Q)) *
            y * star (s : CliffordAlgebra Q) := by simp only [mul_assoc]
      _ = (s : CliffordAlgebra Q) * (x * y) * star (s : CliffordAlgebra Q) := by
            rw [spinGroup.coe_star_mul_self, mul_one]; simp only [mul_assoc]
  | add x y hx hy =>
    rw [map_add, hx, hy, mul_add, add_mul]

/-- Specialization of `lipschitzAction_induces_bogolyubovAut` to even elements of
`cliffordFullCover Q`. -/
theorem fullCoverBogolyubovAutHom_apply_of_mem_even (Q : QuadraticForm R M) [Invertible (2 : R)]
    (x : cliffordFullCover Q)
    (hx : (((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
      CliffordAlgebra.even Q)
    (a : CliffordAlgebra Q) :
    fullCoverBogolyubovAutHom Q x a =
      (((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * a *
        ((((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
          CliffordAlgebra Q) := by
  change orthogonalBogolyubovAutHom Q (cliffordFullCoverToOrthogonal Q x) a = _
  rw [cliffordFullCoverToOrthogonal_apply]
  exact lipschitzBogolyubovAutHom_apply_of_mem_even Q (x : lipschitzGroup Q) hx a

/-- Specialization of `lipschitzAction_induces_bogolyubovAut` to odd elements of
`cliffordFullCover Q`. -/
theorem fullCoverBogolyubovAutHom_apply_of_mem_odd (Q : QuadraticForm R M) [Invertible (2 : R)]
    (x : cliffordFullCover Q)
    (hx : (((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 1)
    (a : CliffordAlgebra Q) :
    fullCoverBogolyubovAutHom Q x a =
      (((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * involute a *
        ((((x : lipschitzGroup Q) : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
          CliffordAlgebra Q) := by
  change orthogonalBogolyubovAutHom Q (cliffordFullCoverToOrthogonal Q x) a = _
  rw [cliffordFullCoverToOrthogonal_apply]
  exact lipschitzBogolyubovAutHom_apply_of_mem_odd Q (x : lipschitzGroup Q) hx a

end AutomorphismHoms

/-! ### Part 2: Functoriality and conjugation equivariance on graded derivations -/

section FunctorialityAndEquivariance

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Simplification of a Bogolyubov automorphism pulled back along a monoid homomorphism
`φ : G →* O(Q)` into `orthogonalBogolyubovAutHom Q (φ g)`. -/
@[simp]
theorem bogolyubovAut_comp_orthogonalHom_simp {G : Type*} [Monoid G]
    (Q : QuadraticForm R M) (φ : G →* TauCeti.QuadraticMap.orthogonalGroup Q) (g : G) :
    CliffordAlgebra.bogolyubovAut Q ((φ g : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M)
      (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (φ g).2) =
      orthogonalBogolyubovAutHom Q (φ g) := by
  rfl

/-- Composing `orthogonalBogolyubovAutHom Q` with `lipschitzToOrthogonal Q` yields
`lipschitzBogolyubovAutHom Q`. -/
@[simp]
theorem orthogonalBogolyubovAutHom_comp_lipschitzToOrthogonal (Q : QuadraticForm R M)
    [Invertible (2 : R)] :
    (orthogonalBogolyubovAutHom Q).comp (lipschitzToOrthogonal Q) =
      lipschitzBogolyubovAutHom Q := by
  rfl

/-- Composing `orthogonalBogolyubovAutHom Q` with `cliffordFullCoverToOrthogonal Q` yields
`fullCoverBogolyubovAutHom Q`. -/
@[simp]
theorem orthogonalBogolyubovAutHom_comp_cliffordFullCoverToOrthogonal (Q : QuadraticForm R M)
    [Invertible (2 : R)] :
    (orthogonalBogolyubovAutHom Q).comp (cliffordFullCoverToOrthogonal Q) =
      fullCoverBogolyubovAutHom Q := by
  rfl

/-- Composing `orthogonalBogolyubovAutHom Q` with `spinToOrthogonal Q` yields
`spinBogolyubovAutHom Q`. -/
@[simp]
theorem orthogonalBogolyubovAutHom_comp_spinToOrthogonal (Q : QuadraticForm R M)
    [Invertible (2 : R)] :
    (orthogonalBogolyubovAutHom Q).comp (spinToOrthogonal Q) = spinBogolyubovAutHom Q := by
  rfl

/-- Functoriality of Bogolyubov automorphisms along `spinToCliffordFullCover Q`. -/
@[simp]
theorem fullCoverBogolyubovAutHom_comp_spinToCliffordFullCover (Q : QuadraticForm R M)
    [Invertible (2 : R)] :
    (fullCoverBogolyubovAutHom Q).comp (spinToCliffordFullCover Q) = spinBogolyubovAutHom Q := by
  ext s a
  change orthogonalBogolyubovAutHom Q
      (cliffordFullCoverToOrthogonal Q (spinToCliffordFullCover Q s)) a =
    orthogonalBogolyubovAutHom Q (spinToOrthogonal Q s) a
  rw [cliffordFullCoverToOrthogonal_spinToCliffordFullCover_apply]

/-- Pointwise functoriality of `fullCoverBogolyubovAutHom Q` along `spinToCliffordFullCover Q`. -/
@[simp]
theorem fullCoverBogolyubovAutHom_spinToCliffordFullCover (Q : QuadraticForm R M)
    [Invertible (2 : R)] (s : spinGroup Q) :
    fullCoverBogolyubovAutHom Q (spinToCliffordFullCover Q s) = spinBogolyubovAutHom Q s := by
  rw [← fullCoverBogolyubovAutHom_comp_spinToCliffordFullCover Q, MonoidHom.comp_apply]

/-- Restriction of `lipschitzBogolyubovAutHom Q` to `cliffordFullCover Q` equals
`fullCoverBogolyubovAutHom Q`. -/
@[simp]
theorem lipschitzBogolyubovAutHom_coe_fullCover (Q : QuadraticForm R M) [Invertible (2 : R)]
    (x : cliffordFullCover Q) :
    lipschitzBogolyubovAutHom Q (x : lipschitzGroup Q) = fullCoverBogolyubovAutHom Q x := by
  rw [lipschitzBogolyubovAutHom, fullCoverBogolyubovAutHom, MonoidHom.comp_apply,
    MonoidHom.comp_apply, cliffordFullCoverToOrthogonal_apply]

/-- Compatibility of `lipschitzBogolyubovAutHom Q` with `spinToLipschitz Q`. -/
theorem lipschitzBogolyubovAutHom_spinToLipschitz (Q : QuadraticForm R M) [Invertible (2 : R)]
    (s : spinGroup Q) :
    lipschitzBogolyubovAutHom Q (spinToLipschitz Q s) = spinBogolyubovAutHom Q s := by
  rw [← coe_spinToCliffordFullCover_apply Q s, lipschitzBogolyubovAutHom_coe_fullCover,
    fullCoverBogolyubovAutHom_spinToCliffordFullCover]

/-- Every Bogolyubov automorphism preserves `evenOdd Q i`. -/
theorem bogolyubovAut_mem_evenOdd (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) {i : ZMod 2} {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q i) :
    CliffordAlgebra.bogolyubovAut Q φ hφ x ∈ evenOdd Q i := by
  rw [evenOdd, Submodule.mem_iSup] at hx ⊢
  intro P hP
  refine hx (P.comap (CliffordAlgebra.bogolyubovAut Q φ hφ).toLinearMap) ?_
  intro k
  refine Submodule.map_le_iff_le_comap.mp ?_
  have hle : Submodule.map (CliffordAlgebra.bogolyubovAut Q φ hφ).toLinearMap
      (LinearMap.range (ι Q) ^ (k : ℕ)) ≤ LinearMap.range (ι Q) ^ (k : ℕ) := by
    induction (k : ℕ) with
    | zero =>
      rw [pow_zero, Submodule.one_eq_range, Submodule.map_le_iff_le_comap]
      rintro _ ⟨r, rfl⟩
      exact ⟨r, ((CliffordAlgebra.bogolyubovAut Q φ hφ).commutes r).symm⟩
    | succ n ih =>
      rw [pow_succ, Submodule.map_le_iff_le_comap, Submodule.mul_le]
      intro a ha b hb
      have ha' : CliffordAlgebra.bogolyubovAut Q φ hφ a ∈ LinearMap.range (ι Q) ^ n :=
        ih (Submodule.mem_map_of_mem ha)
      rcases hb with ⟨v, rfl⟩
      have hb' : CliffordAlgebra.bogolyubovAut Q φ hφ (ι Q v) ∈ LinearMap.range (ι Q) := by
        rw [CliffordAlgebra.bogolyubovAut_ι]
        exact LinearMap.mem_range_self (ι Q) (φ v)
      change CliffordAlgebra.bogolyubovAut Q φ hφ (a * ι Q v) ∈
        LinearMap.range (ι Q) ^ n * LinearMap.range (ι Q)
      rw [map_mul]
      exact Submodule.mul_mem_mul ha' hb'
  exact hle.trans (hP k)

/-- Every Bogolyubov automorphism preserves the even subalgebra `CliffordAlgebra.even Q`. -/
theorem bogolyubovAut_mem_even (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.even Q) :
    CliffordAlgebra.bogolyubovAut Q φ hφ x ∈ CliffordAlgebra.even Q := by
  have hx0 : x ∈ evenOdd Q 0 := by
    rw [← even_toSubmodule]
    exact hx
  have h0 := bogolyubovAut_mem_evenOdd Q φ hφ hx0
  rw [← even_toSubmodule] at h0
  exact h0

/-- Conjugation of the derivation Lie algebra `TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)`
by a Bogolyubov automorphism `CliffordAlgebra.bogolyubovAut Q φ hφ`. -/
def bogolyubovAutDerivCongr (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) :
    TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) ≃ₗ⁅R⁆
      TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) :=
  TauCeti.derivationLieAlgebraCongr (CliffordAlgebra.bogolyubovAut Q φ hφ).toLinearEquiv
    (fun x y ↦ map_mul (CliffordAlgebra.bogolyubovAut Q φ hφ) x y)

/-- Defining formula for `bogolyubovAutDerivCongr`. -/
theorem bogolyubovAutDerivCongr_def (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) :
    bogolyubovAutDerivCongr Q φ hφ =
      TauCeti.derivationLieAlgebraCongr (CliffordAlgebra.bogolyubovAut Q φ hφ).toLinearEquiv
        (fun x y ↦ map_mul (CliffordAlgebra.bogolyubovAut Q φ hφ) x y) := by
  rfl

/-- Application formula for `bogolyubovAutDerivCongr`. -/
@[simp]
theorem bogolyubovAutDerivCongr_apply (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q))
    (x : CliffordAlgebra Q) :
    (bogolyubovAutDerivCongr Q φ hφ D : Module.End R (CliffordAlgebra Q)) x =
      CliffordAlgebra.bogolyubovAut Q φ hφ
        ((D : Module.End R (CliffordAlgebra Q))
          ((CliffordAlgebra.bogolyubovAut Q φ hφ).symm x)) :=
  TauCeti.derivationLieAlgebraCongr_apply _ _ D x

private theorem bogolyubovAut_symm_eq (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) :
    (CliffordAlgebra.bogolyubovAut Q φ hφ).symm =
      CliffordAlgebra.bogolyubovAut Q φ.symm (fun v ↦ by
        have h := hφ (φ.symm v)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm) := by
  refine CliffordAlgebra.bogolyubovAut_unique Q φ.symm _ _ fun v ↦ ?_
  apply (CliffordAlgebra.bogolyubovAut Q φ hφ).injective
  rw [AlgEquiv.apply_symm_apply, CliffordAlgebra.bogolyubovAut_ι, LinearEquiv.apply_symm_apply]

/-- Conjugation by a Bogolyubov automorphism preserves `CliffordAlgebra.IsEvenDerivation`. -/
theorem isEvenDerivation_bogolyubovAutDerivCongr_iff (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    CliffordAlgebra.IsEvenDerivation (bogolyubovAutDerivCongr Q φ hφ D) ↔
      CliffordAlgebra.IsEvenDerivation D := by
  have hsymm := bogolyubovAut_symm_eq Q φ hφ
  have hφ' : ∀ v, Q (φ.symm v) = Q v := fun v ↦ by
    have h := hφ (φ.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [CliffordAlgebra.isEvenDerivation_iff_forall_ι, CliffordAlgebra.isEvenDerivation_iff_forall_ι]
  constructor
  · intro h v
    have hv := h (φ v)
    rw [bogolyubovAutDerivCongr_apply, hsymm, CliffordAlgebra.bogolyubovAut_ι,
      LinearEquiv.symm_apply_apply] at hv
    have hback := bogolyubovAut_mem_evenOdd Q φ.symm hφ' hv
    rw [← hsymm, AlgEquiv.symm_apply_apply] at hback
    exact hback
  · intro h v
    rw [bogolyubovAutDerivCongr_apply, hsymm, CliffordAlgebra.bogolyubovAut_ι]
    exact bogolyubovAut_mem_evenOdd Q φ hφ (h (φ.symm v))

/-- Conjugation by a Bogolyubov automorphism preserves `CliffordAlgebra.IsOddDerivation`. -/
theorem isOddDerivation_bogolyubovAutDerivCongr_iff (Q : QuadraticForm R M) (φ : M ≃ₗ[R] M)
    (hφ : ∀ v, Q (φ v) = Q v) (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    CliffordAlgebra.IsOddDerivation (bogolyubovAutDerivCongr Q φ hφ D) ↔
      CliffordAlgebra.IsOddDerivation D := by
  have hsymm := bogolyubovAut_symm_eq Q φ hφ
  have hφ' : ∀ v, Q (φ.symm v) = Q v := fun v ↦ by
    have h := hφ (φ.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [CliffordAlgebra.isOddDerivation_iff_forall_ι, CliffordAlgebra.isOddDerivation_iff_forall_ι]
  constructor
  · intro h v
    have hv := h (φ v)
    rw [bogolyubovAutDerivCongr_apply, hsymm, CliffordAlgebra.bogolyubovAut_ι,
      LinearEquiv.symm_apply_apply] at hv
    have hback := bogolyubovAut_mem_even Q φ.symm hφ' hv
    rw [← hsymm, AlgEquiv.symm_apply_apply] at hback
    exact hback
  · intro h v
    rw [bogolyubovAutDerivCongr_apply, hsymm, CliffordAlgebra.bogolyubovAut_ι]
    exact bogolyubovAut_mem_even Q φ hφ (h (φ.symm v))

end FunctorialityAndEquivariance

/-! ### Part 3: Spin-to-full-cover kernel inside scalar units and complex sharpness witness -/

section KernelScalarUnits

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem spinToLipschitz_negOne_eq_scalarUnits (Q : QuadraticForm K V)
    (hQ : Q ≠ 0) (hv : ∃ v, IsUnit (Q v)) :
    spinToLipschitz Q (spinGroup.negOne Q hQ) = scalarUnits Q hv (-1 : Kˣ) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_spinToLipschitz_apply, spinGroup.coe_negOne, coe_scalarUnits, Units.val_neg,
    Units.val_one, map_neg, map_one]

/-- Unconditional and `-1`-non-square kernel characterizations for the Spin inclusion into
`cliffordFullCover Q` inside `(scalarUnits Q hv).range`. -/
theorem spinToFullCover_kerInScalarUnits (Q : QuadraticForm K V)
    [FiniteDimensional K V] [Invertible (2 : K)] [Nontrivial V]
    (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v)) :
    (spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q) ≤
      (cliffordFullCoverToOrthogonal Q).ker ∧
    ((spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q)).map (cliffordFullCover Q).subtype =
      (Subgroup.zpowers (-1 : Kˣ)).map (scalarUnits Q hv) ∧
    ((spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q)).map (cliffordFullCover Q).subtype ≤
      (scalarUnits Q hv).range ∧
    (cliffordFullCoverToOrthogonal Q).ker.map (cliffordFullCover Q).subtype =
      (scalarUnits Q hv).range ⊓ cliffordFullCover Q ∧
    (∀ r : Kˣ, scalarUnits Q hv r ∈ cliffordFullCover Q ↔ r ^ 2 = 1 ∨ r ^ 2 = -1) ∧
    (¬IsSquare (-1 : K) →
      (cliffordFullCoverToOrthogonal Q).ker.map (cliffordFullCover Q).subtype =
        ((spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q)).map
          (cliffordFullCover Q).subtype) := by
  have hle_ker : (spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q) ≤
      (cliffordFullCoverToOrthogonal Q).ker := by
    rintro x ⟨s, hs, rfl⟩
    rw [MonoidHom.mem_ker, cliffordFullCoverToOrthogonal_spinToCliffordFullCover_apply]
    exact hs
  have hspin_eq :
      ((spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q)).map
          (cliffordFullCover Q).subtype =
        (Subgroup.zpowers (-1 : Kˣ)).map (scalarUnits Q hv) := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩
      rw [mem_ker_spinToOrthogonal_iff Q hQ] at hs
      rcases hs with rfl | rfl
      · refine ⟨1, ⟨0, zpow_zero _⟩, ?_⟩
        simp
      · refine ⟨-1, ⟨1, zpow_one _⟩, ?_⟩
        rw [Subgroup.coe_subtype, coe_spinToCliffordFullCover_apply]
        exact (spinToLipschitz_negOne_eq_scalarUnits Q hQ.ne_zero hv).symm
    · rintro ⟨u, ⟨n, rfl⟩, rfl⟩
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hpow : (-1 : Kˣ) ^ (k + k) = 1 := by
          rw [← two_mul, zpow_mul]
          have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by norm_num
          rw [hsq, one_zpow]
        rw [hpow]
        refine ⟨1, ⟨1, Subgroup.one_mem _, map_one _⟩, ?_⟩
        simp
      · have hpow : (-1 : Kˣ) ^ (2 * k + 1) = -1 := by
          rw [zpow_add, zpow_mul, zpow_one]
          have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by norm_num
          rw [hsq, one_zpow, one_mul]
        rw [hpow]
        refine ⟨spinToCliffordFullCover Q (spinGroup.negOne Q hQ.ne_zero),
          ⟨spinGroup.negOne Q hQ.ne_zero,
            (mem_ker_spinToOrthogonal_iff Q hQ _).mpr (Or.inr rfl), rfl⟩, ?_⟩
        rw [Subgroup.coe_subtype, coe_spinToCliffordFullCover_apply]
        exact spinToLipschitz_negOne_eq_scalarUnits Q hQ.ne_zero hv
  have hle_range :
      ((spinToOrthogonal Q).ker.map (spinToCliffordFullCover Q)).map
          (cliffordFullCover Q).subtype ≤ (scalarUnits Q hv).range := by
    rw [hspin_eq]
    rintro y ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  have hfull_eq :
      (cliffordFullCoverToOrthogonal Q).ker.map (cliffordFullCover Q).subtype =
        (scalarUnits Q hv).range ⊓ cliffordFullCover Q := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [cliffordFullCoverToOrthogonal_apply] at hx
      have hy_ker : (x : lipschitzGroup Q) ∈ (lipschitzToOrthogonal Q).ker := hx
      rw [ker_lipschitzToOrthogonal hQ hv] at hy_ker
      exact ⟨hy_ker, x.2⟩
    · rintro ⟨hy_range, hy_fc⟩
      refine ⟨⟨y, hy_fc⟩, ?_, rfl⟩
      rw [cliffordFullCoverToOrthogonal_apply]
      have hy_ker : y ∈ (lipschitzToOrthogonal Q).ker := by
        rw [ker_lipschitzToOrthogonal hQ hv]
        exact hy_range
      exact hy_ker
  have hscalar_mem :
      ∀ r : Kˣ, scalarUnits Q hv r ∈ cliffordFullCover Q ↔ r ^ 2 = 1 ∨ r ^ 2 = -1 := by
    intro r
    rw [mem_cliffordFullCover_iff, cliffordNorm_scalarUnits, sq]
  refine ⟨hle_ker, hspin_eq, hle_range, hfull_eq, hscalar_mem, fun hnsq ↦ ?_⟩
  rw [ker_cliffordFullCoverToOrthogonal hQ hnsq]

/-- Complex sharpness witness: over `ℂ` (where `IsSquare (-1 : ℂ)` via `Complex.I`), the scalar
unit `scalarUnits Q hv (Units.mk0 Complex.I Complex.I_ne_zero)` lies in `cliffordFullCover Q`
and in `ker (cliffordFullCoverToOrthogonal Q)`, yet NOT in `(spinToCliffordFullCover Q).range`. -/
private theorem complex_scalarUnit_I_sharpness_witness {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Q : QuadraticForm ℂ W) (hv : ∃ v, IsUnit (Q v)) :
    IsSquare (-1 : ℂ) ∧
    ∃ xI : cliffordFullCover Q,
      (xI : lipschitzGroup Q) = scalarUnits Q hv (Units.mk0 Complex.I Complex.I_ne_zero) ∧
      xI ∈ (cliffordFullCoverToOrthogonal Q).ker ∧
      xI ∉ (spinToCliffordFullCover Q).range := by
  let iU : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hiU_sq : iU * iU = (-1 : ℂˣ) := by
    apply Units.ext
    simp [iU]
  have hxI_mem : scalarUnits Q hv iU ∈ cliffordFullCover Q := by
    rw [mem_cliffordFullCover_iff, cliffordNorm_scalarUnits, hiU_sq]
    exact Or.inr rfl
  refine ⟨⟨Complex.I, Complex.I_mul_I.symm⟩, ⟨scalarUnits Q hv iU, hxI_mem⟩, rfl, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, cliffordFullCoverToOrthogonal_apply]
    exact lipschitzToOrthogonal_scalarUnits hv iU
  · rintro ⟨s, hs⟩
    have hnorm := congrArg (fun x : cliffordFullCover Q ↦ cliffordNorm Q (x : lipschitzGroup Q)) hs
    dsimp only at hnorm
    rw [coe_spinToCliffordFullCover_apply, spinToLipschitz_apply,
      cliffordNorm_pinToLipschitz_spinToPin, cliffordNorm_scalarUnits, hiU_sq] at hnorm
    have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hnorm
    norm_num at hval

end KernelScalarUnits

/-! ### Part 4: Skew-adjoint endomorphisms, even Bogolyubov derivations, and `soEquivQuadratic` -/

section SkewAdjointDerivations

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every endomorphism in `skewAdjointLieSubalgebra Q.polarBilin` is skew-symmetric with respect
to `QuadraticMap.associated Q` when `2` is invertible. -/
theorem associated_skew_of_mem_skewAdjoint (Q : QuadraticForm R V) [Invertible (2 : R)]
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) (v w : V) :
    QuadraticMap.associated Q ((ψ : Module.End R V) v) w +
      QuadraticMap.associated Q v ((ψ : Module.End R V) w) = 0 := by
  have hskew : Q.polarBilin ((ψ : Module.End R V) v) w =
      -Q.polarBilin v ((ψ : Module.End R V) w) :=
    skewAdjointLieSubalgebra.apply_left ψ v w
  have hassoc : ∀ x y : V, QuadraticMap.associated Q x y = ⅟(2 : R) * Q.polarBilin x y := by
    intro x y
    change QuadraticMap.associatedHom R Q x y = ⅟(2 : R) * QuadraticMap.polar Q x y
    rw [QuadraticMap.associated_apply]
    rfl
  rw [hassoc, hassoc, hskew]
  ring

/-- The Lie algebra homomorphism from `skewAdjointLieSubalgebra Q.polarBilin` to
`TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)` lifting a skew-adjoint endomorphism `ψ`
to its Bogolyubov derivation. -/
def skewAdjointBogolyubovDerivHom (Q : QuadraticForm R V) [Invertible (2 : R)] :
    skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q) →ₗ⁅R⁆
      TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) where
  toFun ψ := CliffordAlgebra.bogolyubovDeriv Q (ψ : Module.End R V)
    (associated_skew_of_mem_skewAdjoint Q ψ)
  map_add' ψ₁ ψ₂ := by
    apply CliffordAlgebra.derivation_ext_ι
    intro v
    change (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v) =
      (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v) +
        (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v)
    rw [CliffordAlgebra.bogolyubovDeriv_ι, CliffordAlgebra.bogolyubovDeriv_ι,
      CliffordAlgebra.bogolyubovDeriv_ι]
    change ι Q ((ψ₁ : Module.End R V) v + (ψ₂ : Module.End R V) v) = _
    rw [map_add]
  map_smul' r ψ := by
    apply CliffordAlgebra.derivation_ext_ι
    intro v
    change (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v) =
      r • (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v)
    rw [CliffordAlgebra.bogolyubovDeriv_ι, CliffordAlgebra.bogolyubovDeriv_ι]
    change ι Q (r • (ψ : Module.End R V) v) = _
    rw [map_smul]
  map_lie' {ψ₁ ψ₂} := by
    apply CliffordAlgebra.derivation_ext_ι
    intro v
    change (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v) =
      (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q))
          ((CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v)) -
        (CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q))
          ((CliffordAlgebra.bogolyubovDeriv Q _ _ : Module.End R (CliffordAlgebra Q)) (ι Q v))
    rw [CliffordAlgebra.bogolyubovDeriv_ι, CliffordAlgebra.bogolyubovDeriv_ι,
      CliffordAlgebra.bogolyubovDeriv_ι, CliffordAlgebra.bogolyubovDeriv_ι,
      CliffordAlgebra.bogolyubovDeriv_ι]
    change ι Q ((ψ₁ : Module.End R V) ((ψ₂ : Module.End R V) v) -
      (ψ₂ : Module.End R V) ((ψ₁ : Module.End R V) v)) = _
    rw [map_sub]

/-- Defining formula for `skewAdjointBogolyubovDerivHom`. -/
theorem skewAdjointBogolyubovDerivHom_def (Q : QuadraticForm R V) [Invertible (2 : R)]
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) :
    skewAdjointBogolyubovDerivHom Q ψ =
      CliffordAlgebra.bogolyubovDeriv Q (ψ : Module.End R V)
        (associated_skew_of_mem_skewAdjoint Q ψ) := by
  rfl

/-- Action of `skewAdjointBogolyubovDerivHom Q ψ` on Clifford generators `ι Q v`. -/
@[simp]
theorem skewAdjointBogolyubovDerivHom_apply_ι (Q : QuadraticForm R V) [Invertible (2 : R)]
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) (v : V) :
    (skewAdjointBogolyubovDerivHom Q ψ : Module.End R (CliffordAlgebra Q)) (ι Q v) =
      ι Q ((ψ : Module.End R V) v) :=
  CliffordAlgebra.bogolyubovDeriv_ι Q (ψ : Module.End R V)
    (associated_skew_of_mem_skewAdjoint Q ψ) v

/-- `skewAdjointBogolyubovDerivHom Q` is injective whenever `2` is invertible. -/
theorem skewAdjointBogolyubovDerivHom_injective (Q : QuadraticForm R V) [Invertible (2 : R)] :
    Function.Injective (skewAdjointBogolyubovDerivHom Q) := by
  intro ψ₁ ψ₂ h
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) ↦
    (D : Module.End R (CliffordAlgebra Q)) (ι Q v)) h
  rw [skewAdjointBogolyubovDerivHom_apply_ι, skewAdjointBogolyubovDerivHom_apply_ι] at hv
  exact CliffordAlgebra.ι_injective Q hv

/-- Every skew-adjoint endomorphism induces an even Bogolyubov derivation that stabilizes both
the even subalgebra `CliffordAlgebra.even Q` and the odd submodule `evenOdd Q 1`. -/
theorem skewAdjoint_induces_evenBogolyubovDeriv (Q : QuadraticForm R V) [Invertible (2 : R)]
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) :
    CliffordAlgebra.IsEvenDerivation (skewAdjointBogolyubovDerivHom Q ψ) ∧
    skewAdjointBogolyubovDerivHom Q ψ ∈
      TauCeti.stableDerivations R (CliffordAlgebra.even Q).toSubmodule ∧
    skewAdjointBogolyubovDerivHom Q ψ ∈ TauCeti.stableDerivations R (evenOdd Q 1) := by
  have heven : CliffordAlgebra.IsEvenDerivation (skewAdjointBogolyubovDerivHom Q ψ) :=
    CliffordAlgebra.isEvenDerivation_bogolyubovDeriv Q (ψ : Module.End R V)
      (associated_skew_of_mem_skewAdjoint Q ψ)
  have hiff := (CliffordAlgebra.isEvenDerivation_iff _).mp heven
  refine ⟨heven, ?_, ?_⟩
  · rw [TauCeti.mem_stableDerivations]
    exact hiff.1
  · rw [TauCeti.mem_stableDerivations]
    exact hiff.2

/-- Conjugation of `skewAdjointLieSubalgebra Q.polarBilin` by a `Q`-isometry `φ`. -/
def conjSkewAdjoint (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V) (hφ : ∀ v, Q (φ v) = Q v)
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) :
    skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q) :=
  ⟨φ.lieConj (ψ : Module.End R V), by
    intro x y
    have hpol : ∀ a b : V, Q.polarBilin (φ a) (φ b) = Q.polarBilin a b := by
      intro a b
      change QuadraticMap.polar Q (φ a) (φ b) = QuadraticMap.polar Q a b
      simp only [QuadraticMap.polar, ← map_add, hφ]
    have h1 : Q.polarBilin (φ ((ψ : Module.End R V) (φ.symm x))) y =
        Q.polarBilin ((ψ : Module.End R V) (φ.symm x)) (φ.symm y) := by
      simpa only [LinearEquiv.apply_symm_apply] using
        hpol ((ψ : Module.End R V) (φ.symm x)) (φ.symm y)
    have h2 : Q.polarBilin x (φ ((ψ : Module.End R V) (φ.symm y))) =
        Q.polarBilin (φ.symm x) ((ψ : Module.End R V) (φ.symm y)) := by
      simpa only [LinearEquiv.apply_symm_apply] using
        hpol (φ.symm x) ((ψ : Module.End R V) (φ.symm y))
    change Q.polarBilin (φ ((ψ : Module.End R V) (φ.symm x))) y =
      -Q.polarBilin x (φ ((ψ : Module.End R V) (φ.symm y)))
    rw [h1, h2]
    exact skewAdjointLieSubalgebra.apply_left ψ (φ.symm x) (φ.symm y)⟩

/-- Application formula for `conjSkewAdjoint`. -/
@[simp]
theorem coe_conjSkewAdjoint_apply (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V)
    (hφ : ∀ v, Q (φ v) = Q v) (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) (v : V) :
    (conjSkewAdjoint Q φ hφ ψ : Module.End R V) v = φ ((ψ : Module.End R V) (φ.symm v)) := by
  rfl

/-- `skewAdjointBogolyubovDerivHom` intertwines conjugation by `φ` on `skewAdjointLieSubalgebra`
with Bogolyubov automorphism conjugation `bogolyubovAutDerivCongr` on derivations. -/
theorem bogolyubovAutDerivCongr_skewAdjointBogolyubovDerivHom (Q : QuadraticForm R V)
    [Invertible (2 : R)] (φ : V ≃ₗ[R] V) (hφ : ∀ v, Q (φ v) = Q v)
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) :
    bogolyubovAutDerivCongr Q φ hφ (skewAdjointBogolyubovDerivHom Q ψ) =
      skewAdjointBogolyubovDerivHom Q (conjSkewAdjoint Q φ hφ ψ) := by
  have hsymm := bogolyubovAut_symm_eq Q φ hφ
  apply CliffordAlgebra.derivation_ext_ι
  intro v
  rw [bogolyubovAutDerivCongr_apply, hsymm, CliffordAlgebra.bogolyubovAut_ι,
    skewAdjointBogolyubovDerivHom_apply_ι, CliffordAlgebra.bogolyubovAut_ι,
    skewAdjointBogolyubovDerivHom_apply_ι, coe_conjSkewAdjoint_apply]

/-- For a finite-dimensional nondegenerate quadratic form over a field with `2` invertible,
`skewAdjointBogolyubovDerivHom` agrees with `TauCeti.innerDerivation` composed with the
quadratic realization `CliffordAlgebra.soEquivQuadratic Q hQ`. -/
theorem skewAdjointBogolyubovDerivHom_eq_innerDerivation_soEquivQuadratic
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Invertible (2 : K)] (Q : QuadraticForm K W) (hQ : Q.Nondegenerate)
    (ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin Q)) :
    skewAdjointBogolyubovDerivHom Q ψ =
      TauCeti.innerDerivation K (soEquivQuadratic Q hQ ψ : CliffordAlgebra Q) := by
  let : LieRing (CliffordAlgebra Q) := LieRing.ofAssociativeRing
  let : LieAlgebra K (CliffordAlgebra Q) := LieAlgebra.ofAssociativeAlgebra
  apply CliffordAlgebra.derivation_ext_ι
  intro v
  rw [skewAdjointBogolyubovDerivHom_apply_ι, TauCeti.coe_innerDerivation]
  exact (soEquivQuadratic_lie_ι Q hQ ψ v).symm

end SkewAdjointDerivations

/-! ### Part 5: Concrete real hyperbolic-plane witness -/

section HyperbolicPlaneWitness

private noncomputable abbrev hypQ : QuadraticForm ℝ (Fin 2 → ℝ) := TauCeti.hyperbolicPlane ℝ

private def hypE0 : Fin 2 → ℝ := ![1, 0]

private def hypE1 : Fin 2 → ℝ := ![0, 1]

private theorem hypQ_e0 : hypQ hypE0 = 1 := by
  rw [hypQ, TauCeti.hyperbolicPlane_apply]
  norm_num [hypE0]

private theorem hypQ_e1 : hypQ hypE1 = -1 := by
  rw [hypQ, TauCeti.hyperbolicPlane_apply]
  norm_num [hypE1]

private theorem hyp_polar_e0_e1 : QuadraticMap.polar hypQ hypE0 hypE1 = 0 := by
  rw [hypQ, TauCeti.polar_hyperbolicPlane]
  norm_num [hypE0, hypE1]

private def hypSwapEnd : Module.End ℝ (Fin 2 → ℝ) where
  toFun x := ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private theorem hypSwapEnd_mem_skewAdjoint :
    hypSwapEnd ∈ skewAdjointLieSubalgebra (QuadraticMap.polarBilin hypQ) := by
  intro x y
  change QuadraticMap.polar hypQ (hypSwapEnd x) y = -QuadraticMap.polar hypQ x (hypSwapEnd y)
  rw [hypQ, TauCeti.polar_hyperbolicPlane, TauCeti.polar_hyperbolicPlane]
  simp only [hypSwapEnd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Concrete real hyperbolic-plane witness over `TauCeti.hyperbolicPlane ℝ`:
1. The even Lipschitz product `unitι _ ![1, 0] * unitι _ ![0, 1]` defines an element
   `x₀₁ : cliffordFullCover (TauCeti.hyperbolicPlane ℝ)` of `cliffordNorm = -1` (hence outside
   `(spinToCliffordFullCover _).range`), mapping under `cliffordFullCoverToOrthogonal` to
   `QuadraticMap.negOrthogonal _ ≠ 1`, and inducing a nontrivial Bogolyubov automorphism sending
   `ι _ ![1, 0] ↦ -ι _ ![1, 0]`.
2. The coordinate swap `(x₀, x₁) ↦ (x₁, x₀)` defines a nonzero element
   `ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin (TauCeti.hyperbolicPlane ℝ))` whose
   Bogolyubov derivation is a nonzero `IsEvenDerivation`, NOT an `IsOddDerivation`, and equals
   `TauCeti.innerDerivation ℝ ((-⅟(2 : ℝ)) • (ι _ ![1, 0] * ι _ ![0, 1]))`. -/
private theorem hyperbolicPlane_lipschitzBogolyubov_witness :
    (∃ x₀₁ : cliffordFullCover (TauCeti.hyperbolicPlane ℝ),
      (((x₀₁ : lipschitzGroup (TauCeti.hyperbolicPlane ℝ)) :
          (CliffordAlgebra (TauCeti.hyperbolicPlane ℝ))ˣ) :
          CliffordAlgebra (TauCeti.hyperbolicPlane ℝ)) =
        ι (TauCeti.hyperbolicPlane ℝ) ![1, 0] * ι (TauCeti.hyperbolicPlane ℝ) ![0, 1] ∧
      (((x₀₁ : lipschitzGroup (TauCeti.hyperbolicPlane ℝ)) :
          (CliffordAlgebra (TauCeti.hyperbolicPlane ℝ))ˣ) :
          CliffordAlgebra (TauCeti.hyperbolicPlane ℝ)) ∈
        CliffordAlgebra.even (TauCeti.hyperbolicPlane ℝ) ∧
      cliffordNorm (TauCeti.hyperbolicPlane ℝ) (x₀₁ : lipschitzGroup _) = -1 ∧
      x₀₁ ∉ (spinToCliffordFullCover (TauCeti.hyperbolicPlane ℝ)).range ∧
      cliffordFullCoverToOrthogonal (TauCeti.hyperbolicPlane ℝ) x₀₁ =
        QuadraticMap.negOrthogonal (TauCeti.hyperbolicPlane ℝ) ∧
      cliffordFullCoverToOrthogonal (TauCeti.hyperbolicPlane ℝ) x₀₁ ≠ 1 ∧
      fullCoverBogolyubovAutHom (TauCeti.hyperbolicPlane ℝ) x₀₁
          (ι (TauCeti.hyperbolicPlane ℝ) ![1, 0]) =
        -ι (TauCeti.hyperbolicPlane ℝ) ![1, 0] ∧
      fullCoverBogolyubovAutHom (TauCeti.hyperbolicPlane ℝ) x₀₁ ≠ 1) ∧
    (∃ ψ : skewAdjointLieSubalgebra
        (QuadraticMap.polarBilin (TauCeti.hyperbolicPlane ℝ)),
      ψ ≠ 0 ∧
      (∀ x : Fin 2 → ℝ, (ψ : Module.End ℝ (Fin 2 → ℝ)) x = ![x 1, x 0]) ∧
      skewAdjointBogolyubovDerivHom (TauCeti.hyperbolicPlane ℝ) ψ ≠ 0 ∧
      CliffordAlgebra.IsEvenDerivation
        (skewAdjointBogolyubovDerivHom (TauCeti.hyperbolicPlane ℝ) ψ) ∧
      ¬CliffordAlgebra.IsOddDerivation
        (skewAdjointBogolyubovDerivHom (TauCeti.hyperbolicPlane ℝ) ψ) ∧
      skewAdjointBogolyubovDerivHom (TauCeti.hyperbolicPlane ℝ) ψ =
        TauCeti.innerDerivation ℝ
          ((-⅟(2 : ℝ)) •
            (ι (TauCeti.hyperbolicPlane ℝ) ![1, 0] *
              ι (TauCeti.hyperbolicPlane ℝ) ![0, 1]))) := by
  have : Invertible (hypQ hypE0) := by
    rw [hypQ_e0]
    exact invertibleOne
  have : Invertible (hypQ hypE1) := by
    rw [hypQ_e1]
    exact ⟨-1, by norm_num, by norm_num⟩
  let u₀ : lipschitzGroup hypQ := ⟨unitι hypQ hypE0, unitι_mem_lipschitzGroup hypE0⟩
  let u₁ : lipschitzGroup hypQ := ⟨unitι hypQ hypE1, unitι_mem_lipschitzGroup hypE1⟩
  let g₀₁ : lipschitzGroup hypQ := u₀ * u₁
  have hg₀₁_val : ((g₀₁ : (CliffordAlgebra hypQ)ˣ) : CliffordAlgebra hypQ) =
      ι hypQ hypE0 * ι hypQ hypE1 := by
    change (unitι hypQ hypE0 : CliffordAlgebra hypQ) * (unitι hypQ hypE1 : CliffordAlgebra hypQ) = _
    rw [coe_unitι, coe_unitι]
  have hg₀₁_even : ((g₀₁ : (CliffordAlgebra hypQ)ˣ) : CliffordAlgebra hypQ) ∈
      CliffordAlgebra.even hypQ := by
    rw [hg₀₁_val]
    have hprod : ι hypQ hypE0 * ι hypQ hypE1 ∈ evenOdd hypQ (1 + 1) :=
      evenOdd_mul_le _ _ _ (Submodule.mul_mem_mul (ι_mem_evenOdd_one hypQ hypE0)
        (ι_mem_evenOdd_one hypQ hypE1))
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, ← even_toSubmodule] at hprod
    exact hprod
  have hg₀₁_norm : cliffordNorm hypQ g₀₁ = (-1 : ℝˣ) := by
    rw [map_mul, cliffordNorm_unitι, cliffordNorm_unitι]
    apply Units.ext
    change hypQ hypE0 * hypQ hypE1 = (-1 : ℝ)
    rw [hypQ_e0, hypQ_e1]
    norm_num
  have hg₀₁_fc : g₀₁ ∈ cliffordFullCover hypQ := by
    rw [mem_cliffordFullCover_iff, hg₀₁_norm]
    exact Or.inr rfl
  let x₀₁ : cliffordFullCover hypQ := ⟨g₀₁, hg₀₁_fc⟩
  have hx₀₁_not_spin : x₀₁ ∉ (spinToCliffordFullCover hypQ).range := by
    rintro ⟨s, hs⟩
    have hnorm := congrArg (fun x : cliffordFullCover hypQ ↦
      cliffordNorm hypQ (x : lipschitzGroup hypQ)) hs
    dsimp only [x₀₁] at hnorm
    rw [coe_spinToCliffordFullCover_apply, spinToLipschitz_apply,
      cliffordNorm_pinToLipschitz_spinToPin, hg₀₁_norm] at hnorm
    have hval := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hnorm
    norm_num at hval
  have hx₀₁_orth : cliffordFullCoverToOrthogonal hypQ x₀₁ = QuadraticMap.negOrthogonal hypQ := by
    rw [cliffordFullCoverToOrthogonal_apply]
    change lipschitzToOrthogonal hypQ (u₀ * u₁) = QuadraticMap.negOrthogonal hypQ
    rw [map_mul, lipschitzToOrthogonal_unitι, lipschitzToOrthogonal_unitι]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    rw [Subgroup.coe_mul, mul_apply_eq_comp, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
      TauCeti.QuadraticMap.coe_reflectionOrthogonal, QuadraticMap.coe_negOrthogonal,
      TauCeti.QuadraticMap.reflection_apply, TauCeti.QuadraticMap.reflection_apply]
    have hinv0 : ⅟(hypQ hypE0) = 1 := invOf_eq_right_inv (by rw [hypQ_e0, mul_one])
    have hinv1 : ⅟(hypQ hypE1) = -1 := invOf_eq_right_inv (by rw [hypQ_e1]; norm_num)
    rw [hinv0, hinv1]
    ext i
    fin_cases i <;>
      simp only [hypQ, TauCeti.polar_hyperbolicPlane, hypE0, hypE1, LinearEquiv.neg_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hx₀₁_orth_ne : cliffordFullCoverToOrthogonal hypQ x₀₁ ≠ 1 := by
    rw [hx₀₁_orth]
    exact QuadraticMap.negOrthogonal_ne_one hypQ
  have hx₀₁_aut_e0 : fullCoverBogolyubovAutHom hypQ x₀₁ (ι hypQ hypE0) = -ι hypQ hypE0 := by
    change orthogonalBogolyubovAutHom hypQ (cliffordFullCoverToOrthogonal hypQ x₀₁)
      (ι hypQ hypE0) = _
    rw [hx₀₁_orth, orthogonalBogolyubovAutHom_apply_ι, QuadraticMap.coe_negOrthogonal]
    simp [map_neg]
  have hx₀₁_aut_ne : fullCoverBogolyubovAutHom hypQ x₀₁ ≠ 1 := by
    intro h1
    have hv := DFunLike.congr_fun h1 (ι hypQ hypE0)
    rw [hx₀₁_aut_e0] at hv
    have hneg : ι hypQ (-hypE0) = ι hypQ hypE0 := by rw [map_neg]; exact hv
    have h0 := congrFun (CliffordAlgebra.ι_injective hypQ hneg) 0
    norm_num [hypE0] at h0
  let ψ : skewAdjointLieSubalgebra (QuadraticMap.polarBilin hypQ) :=
    ⟨hypSwapEnd, hypSwapEnd_mem_skewAdjoint⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have he := congrArg (fun f : skewAdjointLieSubalgebra (QuadraticMap.polarBilin hypQ) ↦
      (f : Module.End ℝ (Fin 2 → ℝ)) hypE0 1) h0
    norm_num [ψ, hypSwapEnd, hypE0] at he
  have hD_ne : skewAdjointBogolyubovDerivHom hypQ ψ ≠ 0 := by
    intro h0
    have hv := congrArg (fun D : TauCeti.derivationLieAlgebra ℝ (CliffordAlgebra hypQ) ↦
      (D : Module.End ℝ (CliffordAlgebra hypQ)) (ι hypQ hypE0)) h0
    rw [skewAdjointBogolyubovDerivHom_apply_ι] at hv
    have h1 := congrFun ((CliffordAlgebra.ι_eq_zero_iff hypQ _).mp hv) 1
    norm_num [ψ, hypSwapEnd, hypE0] at h1
  have hD_even : CliffordAlgebra.IsEvenDerivation (skewAdjointBogolyubovDerivHom hypQ ψ) :=
    (skewAdjoint_induces_evenBogolyubovDeriv hypQ ψ).1
  have hD_not_odd : ¬CliffordAlgebra.IsOddDerivation (skewAdjointBogolyubovDerivHom hypQ ψ) := by
    intro hodd
    have hmem : (skewAdjointBogolyubovDerivHom hypQ ψ : Module.End ℝ (CliffordAlgebra hypQ))
        (ι hypQ hypE0) ∈ CliffordAlgebra.even hypQ :=
      (CliffordAlgebra.isOddDerivation_iff_forall_ι _).mp hodd hypE0
    rw [skewAdjointBogolyubovDerivHom_apply_ι] at hmem
    have hmem0 : ι hypQ (hypSwapEnd hypE0) ∈ evenOdd hypQ 0 := by
      rw [← even_toSubmodule]
      exact hmem
    have hinv := involute_eq_of_mem_even hmem0
    rw [involute_ι] at hinv
    have hneg : ι hypQ (-hypSwapEnd hypE0) = ι hypQ (hypSwapEnd hypE0) := by
      rw [map_neg]
      exact hinv
    have h1 := congrFun (CliffordAlgebra.ι_injective hypQ hneg) 1
    norm_num [hypSwapEnd, hypE0] at h1
  have hD_inner :
      skewAdjointBogolyubovDerivHom hypQ ψ =
        TauCeti.innerDerivation ℝ ((-⅟(2 : ℝ)) • (ι hypQ hypE0 * ι hypQ hypE1)) := by
    let b : CliffordAlgebra hypQ := (-⅟(2 : ℝ)) • (ι hypQ hypE0 * ι hypQ hypE1)
    let D : Module.End ℝ (CliffordAlgebra hypQ) :=
      (TauCeti.innerDerivation ℝ b : Module.End ℝ (CliffordAlgebra hypQ))
    have hsq0 : ι hypQ hypE0 * ι hypQ hypE0 = 1 := by rw [ι_sq_scalar, hypQ_e0, map_one]
    have hsq1 : ι hypQ hypE1 * ι hypQ hypE1 = -1 := by rw [ι_sq_scalar, hypQ_e1, map_neg, map_one]
    have hanti : ι hypQ hypE1 * ι hypQ hypE0 = -(ι hypQ hypE0 * ι hypQ hypE1) := by
      have hsum : ι hypQ hypE0 * ι hypQ hypE1 + ι hypQ hypE1 * ι hypQ hypE0 =
          algebraMap ℝ (CliffordAlgebra hypQ) (QuadraticMap.polar hypQ hypE0 hypE1) :=
        ι_mul_ι_add_swap hypE0 hypE1
      rw [hyp_polar_e0_e1, map_zero] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    have hhalf : (-⅟(2 : ℝ)) * (-(2 : ℝ)) = 1 := by rw [neg_mul_neg, invOf_mul_self]
    have hact0 : D (ι hypQ hypE0) = ι hypQ hypE1 := by
      dsimp only [D]
      rw [TauCeti.coe_innerDerivation]
      change b * ι hypQ hypE0 - ι hypQ hypE0 * b = ι hypQ hypE1
      dsimp only [b]
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      have hcomm0 : (ι hypQ hypE0 * ι hypQ hypE1) * ι hypQ hypE0 -
          ι hypQ hypE0 * (ι hypQ hypE0 * ι hypQ hypE1) = -(2 : ℝ) • ι hypQ hypE1 := by
        calc
          (ι hypQ hypE0 * ι hypQ hypE1) * ι hypQ hypE0 -
              ι hypQ hypE0 * (ι hypQ hypE0 * ι hypQ hypE1)
            = ι hypQ hypE0 * (ι hypQ hypE1 * ι hypQ hypE0) -
                (ι hypQ hypE0 * ι hypQ hypE0) * ι hypQ hypE1 := by simp only [mul_assoc]
          _ = -ι hypQ hypE1 - ι hypQ hypE1 := by
                rw [hanti, mul_neg, ← mul_assoc, hsq0, one_mul]
          _ = -(2 : ℝ) • ι hypQ hypE1 := by
                rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
      rw [hcomm0, ← mul_smul, hhalf, one_smul]
    have hact1 : D (ι hypQ hypE1) = ι hypQ hypE0 := by
      dsimp only [D]
      rw [TauCeti.coe_innerDerivation]
      change b * ι hypQ hypE1 - ι hypQ hypE1 * b = ι hypQ hypE0
      dsimp only [b]
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      have hcomm1 : (ι hypQ hypE0 * ι hypQ hypE1) * ι hypQ hypE1 -
          ι hypQ hypE1 * (ι hypQ hypE0 * ι hypQ hypE1) = -(2 : ℝ) • ι hypQ hypE0 := by
        calc
          (ι hypQ hypE0 * ι hypQ hypE1) * ι hypQ hypE1 -
              ι hypQ hypE1 * (ι hypQ hypE0 * ι hypQ hypE1)
            = ι hypQ hypE0 * (ι hypQ hypE1 * ι hypQ hypE1) -
                (ι hypQ hypE1 * ι hypQ hypE0) * ι hypQ hypE1 := by simp only [mul_assoc]
          _ = -ι hypQ hypE0 + -ι hypQ hypE0 := by
                rw [hanti, neg_mul, sub_neg_eq_add, mul_assoc, hsq1, mul_neg, mul_one]
          _ = -(2 : ℝ) • ι hypQ hypE0 := by rw [neg_smul, two_smul, neg_add]
      rw [hcomm1, ← mul_smul, hhalf, one_smul]
    have hbasis : ∀ x : Fin 2 → ℝ, x = x 0 • hypE0 + x 1 • hypE1 := fun x ↦ by
      ext i; fin_cases i <;> simp [hypE0, hypE1]
    have hswap0 : hypSwapEnd hypE0 = hypE1 := by
      ext i; fin_cases i <;> simp [hypSwapEnd, hypE0, hypE1]
    have hswap1 : hypSwapEnd hypE1 = hypE0 := by
      ext i; fin_cases i <;> simp [hypSwapEnd, hypE0, hypE1]
    apply CliffordAlgebra.derivation_ext_ι
    intro x
    rw [skewAdjointBogolyubovDerivHom_apply_ι]
    change ι hypQ (hypSwapEnd x) = D (ι hypQ x)
    rw [hbasis x, map_add, map_smul, map_smul, hswap0, hswap1, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, map_add, map_smul, map_smul, hact0, hact1]
  exact ⟨⟨x₀₁, hg₀₁_val, hg₀₁_even, hg₀₁_norm, hx₀₁_not_spin, hx₀₁_orth, hx₀₁_orth_ne,
      hx₀₁_aut_e0, hx₀₁_aut_ne⟩,
    ⟨ψ, hψ_ne, fun _ ↦ rfl, hD_ne, hD_even, hD_not_odd, hD_inner⟩⟩

end HyperbolicPlaneWitness

end PaperLib.LinearAlgebra.LipschitzBogolyubovInterop
