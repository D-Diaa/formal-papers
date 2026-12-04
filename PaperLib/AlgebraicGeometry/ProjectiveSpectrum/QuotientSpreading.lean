/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.AffineSpace

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import all PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Homogeneous Quotient Base Change, Affine-Cone Relative Spec, and Spreading Bridge

This module unifies graded polynomial base change, homogeneous ideal extension, projective quotient
base change (`Proj (R[X₀, …, Xₙ] ⧸ I)`), affine-cone relative spectra of symmetric algebras
(`Spec_X (Sym 𝒪_X^I)`), and spreading-out over finitely generated `ℤ`-subalgebras of a field. All
results are established under standard Lean axioms.

## Main declarations

### 1. Graded polynomial base change and homogeneous ideal functoriality
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.mvPolynomialMapGradedHom_id`,
  `mvPolynomialMapGradedHom_comp_simp`, `mvPolynomialMapGradedHom_X`,
  `mvPolynomialMapGradedHom_C`: identity, scalar-tower composition, and generator evaluation laws
  for `mvPolynomialMapGradedHom`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.homogeneousIdealBaseChange_id`,
  `homogeneousIdealBaseChange_mono`, `homogeneousIdealBaseChange_sup`,
  `homogeneousIdealBaseChange_top`, `homogeneousIdealBaseChange_le_iff`: lattice functoriality and
  extension-contraction adjunction for `homogeneousIdealBaseChange`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.dehomogenize_mvPolynomialMapGradedHom` and
  `homogeneousIdealBaseChange_dehomogenize_map`: equivariance of dehomogenization with coefficient
  base change on polynomials and homogeneous ideals.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.homogeneousIdealBaseChangeQuotientEquiv`:
  explicit `S`-algebra isomorphism `S ⊗[R] (R[X₀, …, Xₙ] ⧸ I) ≃ₐ[S] S[X₀, …, Xₙ] ⧸ I_S`.

### 2. Projective quotient base-change functoriality and tower coherence
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.projQuotientBaseChangeIso` and
  `projectiveSpaceBaseChangeIso`: canonical cartesian base-change isomorphisms for
  `Proj (R[X₀, …, Xₙ] ⧸ I)` and `projectiveSpace R n`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.projectiveSpaceBaseChange_id`,
  `projectiveSpaceBaseChange_comp`, `projQuotientBaseChange_id`,
  `projQuotientBaseChange_tower_comp`: identity and scalar-tower functoriality.
* In `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop`:
  `projQuotientBaseChangeIso_closedImmersion_compat` and
  `homogeneousIdealBaseChange_projIso_compat`: closed-immersion pullback compatibility with
  `projQuotientGradingι` and iterated fiber-product pasting coherence across a scalar tower
  `R → S → T`.

### 3. Affine-cone relative Spec base change and projective-space chart coherence
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.affineSpaceOverBaseChangeIso` and
  `relativeSpecSymAlgFreePullbackIso`: base-change isomorphisms identifying
  `Spec_Y (Sym (f^* 𝒪_X^I))` with `𝔸(I; Y)` over `Y`, with projection compatibility
  `relativeSpecSymAlgFree_pullbackFst_compat`.
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.freeSymAlgSpecIso`,
  `freeSymAlgPullbackSpecIso`, `affineConeSpecIso`: explicit affine-cone and chart-level
  identifications with `Spec (MvPolynomial (Fin m) R)` compatible with base change.
* In `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop`:
  `projectiveSpaceBaseChange_chart_Spec_compat` and
  `projectiveSpaceBaseChange_relSpecCone_compat`: unified bridge connecting
  `projectiveSpaceBaseChange`, standard affine charts `projectiveSpaceChartIsoSpec`, affine-cone
  relative Spec base change `relativeSpecSymmetricAlgebraPullbackFst`, and dehomogenization.

### 4. Spreading-out compatibility with homogeneous base change
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.projQuotientBaseChange_spreading_tower` and
  `projQuotientBaseChange_spreading_sup`: cartesian spreading-out towers for
  `Proj I.quotientGrading` along finitely generated `ℤ`-subalgebras of a field `k`.

### 5. Projective conic base-change stability
* `PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop.homogeneousIdealBaseChange_projConicIdeal`:
  base-change stability for the projective conic `X₁ X₀ - X₂² = 0` under arbitrary ring
  homomorphisms.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop

noncomputable section

/-! ### 1. Graded polynomial base change and homogeneous ideal functoriality -/

section GradedPolynomialBaseChange

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- Evaluating `mvPolynomialMapGradedHom R S n` on a variable `X i` yields `X i`. -/
theorem mvPolynomialMapGradedHom_X (n : ℕ) (i : Fin (n + 1)) :
    mvPolynomialMapGradedHom R S n (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [mvPolynomialMapGradedHom_apply, MvPolynomial.map_X]

/-- Evaluating `mvPolynomialMapGradedHom R S n` on a constant `C r` yields
`C (algebraMap R S r)`. -/
theorem mvPolynomialMapGradedHom_C (n : ℕ) (r : R) :
    mvPolynomialMapGradedHom R S n (MvPolynomial.C r) = MvPolynomial.C (algebraMap R S r) := by
  rw [mvPolynomialMapGradedHom_apply, MvPolynomial.map_C]

/-- Base change of graded polynomial rings along the identity algebra `R → R` is the identity. -/
@[simp]
theorem mvPolynomialMapGradedHom_id (n : ℕ) :
    mvPolynomialMapGradedHom R R n =
      GradedRingHom.id (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map (algebraMap R R) p = p
  rw [Algebra.algebraMap_self, MvPolynomial.map_id]

/-- Scalar-tower composition law for graded polynomial base change along `R → S → T`. -/
@[simp]
theorem mvPolynomialMapGradedHom_comp_simp (n : ℕ) :
    (mvPolynomialMapGradedHom S T n).comp (mvPolynomialMapGradedHom R S n) =
      mvPolynomialMapGradedHom R T n := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map (algebraMap S T) (MvPolynomial.map (algebraMap R S) p) =
    MvPolynomial.map (algebraMap R T) p
  rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R S T]

/-- Base change of a homogeneous ideal along the identity algebra `R → R` is the identity. -/
@[simp]
theorem homogeneousIdealBaseChange_id {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    homogeneousIdealBaseChange R R I = I := by
  apply HomogeneousIdeal.ext
  rw [toIdeal_homogeneousIdealBaseChange, Algebra.algebraMap_self]
  have hmap : MvPolynomial.map (σ := Fin (n + 1)) (RingHom.id R) = RingHom.id _ :=
    RingHom.ext MvPolynomial.map_id
  rw [hmap]
  exact Ideal.map_id I.toIdeal

/-- Monotonicity of homogeneous ideal base change. -/
theorem homogeneousIdealBaseChange_mono {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)} (h : I ≤ J) :
    homogeneousIdealBaseChange R S I ≤ homogeneousIdealBaseChange R S J :=
  Ideal.map_mono h

/-- Homogeneous ideal base change preserves binary suprema. -/
@[simp]
theorem homogeneousIdealBaseChange_sup {n : ℕ}
    (I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    homogeneousIdealBaseChange R S (I ⊔ J) =
      homogeneousIdealBaseChange R S I ⊔ homogeneousIdealBaseChange R S J := by
  apply HomogeneousIdeal.ext
  change (I.toIdeal ⊔ J.toIdeal).map (MvPolynomial.map (algebraMap R S)) =
    I.toIdeal.map (MvPolynomial.map (algebraMap R S)) ⊔
      J.toIdeal.map (MvPolynomial.map (algebraMap R S))
  exact Ideal.map_sup _ _ _

/-- Homogeneous ideal base change sends `⊤` to `⊤`. -/
@[simp]
theorem homogeneousIdealBaseChange_top (n : ℕ) :
    homogeneousIdealBaseChange R S
      (⊤ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) = ⊤ := by
  apply HomogeneousIdeal.ext
  change (⊤ : Ideal (MvPolynomial (Fin (n + 1)) R)).map (MvPolynomial.map (algebraMap R S)) = ⊤
  exact Ideal.map_top _

/-- Extension-contraction adjunction for `homogeneousIdealBaseChange` on underlying ideals. -/
theorem homogeneousIdealBaseChange_le_iff {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)) :
    homogeneousIdealBaseChange R S I ≤ J ↔
      I.toIdeal ≤ J.toIdeal.comap (MvPolynomial.map (algebraMap R S)) := by
  change (homogeneousIdealBaseChange R S I).toIdeal ≤ J.toIdeal ↔ _
  rw [toIdeal_homogeneousIdealBaseChange, Ideal.map_le_iff_le_comap]

/-- Dehomogenization at coordinate `i` commutes with `mvPolynomialMapGradedHom R S n`. -/
theorem dehomogenize_mvPolynomialMapGradedHom {n : ℕ} (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) :
    TauCeti.dehomogenize i (mvPolynomialMapGradedHom R S n p) =
      MvPolynomial.map (algebraMap R S) (TauCeti.dehomogenize i p) := by
  rw [mvPolynomialMapGradedHom_apply]
  have hcomp :
      (TauCeti.dehomogenize (R := S) i).toRingHom.comp (MvPolynomial.map (algebraMap R S)) =
        (MvPolynomial.map (algebraMap R S)).comp (TauCeti.dehomogenize (R := R) i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C,
        MvPolynomial.algHom_C]
      simp [MvPolynomial.algebraMap_eq]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X,
        TauCeti.dehomogenize_X]
      refine Fin.succAboveCases i ?_ (fun a ↦ ?_) j <;> simp
  exact RingHom.congr_fun hcomp p

/-- Dehomogenization commutes with homogeneous ideal base change on every standard affine chart. -/
theorem homogeneousIdealBaseChange_dehomogenize_map {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) =
      (I.toIdeal.map (TauCeti.dehomogenize i)).map (MvPolynomial.map (algebraMap R S)) := by
  rw [toIdeal_homogeneousIdealBaseChange]
  change (I.toIdeal.map (MvPolynomial.map (algebraMap R S))).map
        (TauCeti.dehomogenize i).toRingHom =
      (I.toIdeal.map (TauCeti.dehomogenize i).toRingHom).map (MvPolynomial.map (algebraMap R S))
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun p ↦ dehomogenize_mvPolynomialMapGradedHom R S i p

/-- Explicit `S`-algebra equivalence identifying the base-changed quotient ring
`S ⊗[R] (R[X₀, …, Xₙ] ⧸ I)` with `S[X₀, …, Xₙ] ⧸ I_S`. -/
def homogeneousIdealBaseChangeQuotientEquiv {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    S ⊗[R] (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) ≃ₐ[S]
      MvPolynomial (Fin (n + 1)) S ⧸ (homogeneousIdealBaseChange R S I).toIdeal :=
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := R) S
    (MvPolynomial (Fin (n + 1)) R) S I.toIdeal
  let e₂ := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R S
  have hmap : (homogeneousIdealBaseChange R S I).toIdeal =
      Ideal.map e₂.toRingHom
        (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MvPolynomial (Fin (n + 1)) R)).toRingHom I.toIdeal) := by
    rw [Ideal.map_map, toIdeal_homogeneousIdealBaseChange]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.map_C]
      change MvPolynomial.C (algebraMap R S r) = e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.C r)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_C]
    · intro j
      rw [MvPolynomial.map_X]
      change MvPolynomial.X j = e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.X j)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  e₁.trans (Ideal.quotientEquivAlg (R₁ := S) _ _ e₂ hmap)

/-- Evaluation of `homogeneousIdealBaseChangeQuotientEquiv` on a pure tensor `s ⊗ₜ mk p`. -/
theorem homogeneousIdealBaseChangeQuotientEquiv_tmul {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (s : S) (p : MvPolynomial (Fin (n + 1)) R) :
    homogeneousIdealBaseChangeQuotientEquiv R S I (s ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal
        (s • MvPolynomial.map (algebraMap R S) p) := by
  change Ideal.Quotient.mk _
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R S (s ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- Evaluation of the inverse of `homogeneousIdealBaseChangeQuotientEquiv` on `mk (map p)`. -/
theorem homogeneousIdealBaseChangeQuotientEquiv_symm_mk_map {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (p : MvPolynomial (Fin (n + 1)) R) :
    (homogeneousIdealBaseChangeQuotientEquiv R S I).symm
        (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal
          (MvPolynomial.map (algebraMap R S) p)) =
      (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal p := by
  apply (homogeneousIdealBaseChangeQuotientEquiv R S I).injective
  rw [AlgEquiv.apply_symm_apply, homogeneousIdealBaseChangeQuotientEquiv_tmul, one_smul]

/-- Evaluation of the inverse of `homogeneousIdealBaseChangeQuotientEquiv` on a variable `X i`. -/
theorem homogeneousIdealBaseChangeQuotientEquiv_symm_mk_X {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) :
    (homogeneousIdealBaseChangeQuotientEquiv R S I).symm
        (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i)) =
      (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) := by
  simpa only [MvPolynomial.map_X] using
    homogeneousIdealBaseChangeQuotientEquiv_symm_mk_map R S I (MvPolynomial.X i)

/-- Evaluation of the inverse of `homogeneousIdealBaseChangeQuotientEquiv` on a constant `C s`. -/
theorem homogeneousIdealBaseChangeQuotientEquiv_symm_mk_C {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (s : S) :
    (homogeneousIdealBaseChangeQuotientEquiv R S I).symm
        (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.C s)) =
      s ⊗ₜ[R] (1 : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) := by
  apply (homogeneousIdealBaseChangeQuotientEquiv R S I).injective
  rw [AlgEquiv.apply_symm_apply]
  change Ideal.Quotient.mk _ (MvPolynomial.C s) =
    homogeneousIdealBaseChangeQuotientEquiv R S I
      (s ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal 1)
  rw [homogeneousIdealBaseChangeQuotientEquiv_tmul, map_one, Algebra.smul_def, mul_one]
  rfl

end GradedPolynomialBaseChange

/-! ### 2. Projective quotient base-change functoriality and tower coherence -/

section ProjectiveQuotientBaseChangeCoherence

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- `projQuotientBaseChange R S I` commutes with the structure morphisms to `Spec R` and
`Spec S`. -/
@[reassoc]
theorem projQuotientBaseChange_toSpecCoeff {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    projQuotientBaseChange R S I ≫ Proj.toSpecCoeff I.quotientGrading =
      Proj.toSpecCoeff (homogeneousIdealBaseChange R S I).quotientGrading ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  simpa only [HomogeneousIdeal.over_proj_quotientGrading] using
    (isPullback_projQuotientBaseChange R S I).w

/-- Canonical cartesian base-change isomorphism identifying
`Proj (homogeneousIdealBaseChange R S I).quotientGrading` with the pullback
`Proj I.quotientGrading ×_{Spec R} Spec S`. -/
def projQuotientBaseChangeIso {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    Proj (homogeneousIdealBaseChange R S I).quotientGrading ≅
      Limits.pullback (Proj I.quotientGrading ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projQuotientBaseChange R S I).isoPullback

/-- Composing `projQuotientBaseChangeIso.hom` with the first pullback projection yields
`projQuotientBaseChange`. -/
@[reassoc (attr := simp)]
theorem projQuotientBaseChangeIso_hom_fst {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotientBaseChangeIso R S I).hom ≫
        Limits.pullback.fst (Proj I.quotientGrading ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projQuotientBaseChange R S I :=
  (isPullback_projQuotientBaseChange R S I).isoPullback_hom_fst

/-- Composing `projQuotientBaseChangeIso.hom` with the second pullback projection yields the
structure morphism to `Spec S`. -/
@[reassoc (attr := simp)]
theorem projQuotientBaseChangeIso_hom_snd {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotientBaseChangeIso R S I).hom ≫
        Limits.pullback.snd (Proj I.quotientGrading ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      Proj (homogeneousIdealBaseChange R S I).quotientGrading ↘ Spec (.of S) :=
  (isPullback_projQuotientBaseChange R S I).isoPullback_hom_snd

/-- Composing `projQuotientBaseChangeIso.inv` with `projQuotientBaseChange` recovers the first
pullback projection. -/
@[reassoc (attr := simp)]
theorem projQuotientBaseChangeIso_inv_fst {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotientBaseChangeIso R S I).inv ≫ projQuotientBaseChange R S I =
      Limits.pullback.fst (Proj I.quotientGrading ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projQuotientBaseChange R S I).isoPullback_inv_fst

/-- Composing `projQuotientBaseChangeIso.inv` with the structure morphism to `Spec S` recovers the
second pullback projection. -/
@[reassoc (attr := simp)]
theorem projQuotientBaseChangeIso_inv_snd {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotientBaseChangeIso R S I).inv ≫
        (Proj (homogeneousIdealBaseChange R S I).quotientGrading ↘ Spec (.of S)) =
      Limits.pullback.snd (Proj I.quotientGrading ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projQuotientBaseChange R S I).isoPullback_inv_snd

/-- Canonical cartesian base-change isomorphism identifying `projectiveSpace S n` with the pullback
`projectiveSpace R n ×_{Spec R} Spec S`. -/
def projectiveSpaceBaseChangeIso (n : ℕ) :
    projectiveSpace S n ≅
      Limits.pullback (projectiveSpace R n ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projectiveSpaceBaseChange R S n).isoPullback

/-- Composing `projectiveSpaceBaseChangeIso.hom` with the first pullback projection yields
`projectiveSpaceBaseChange`. -/
@[reassoc (attr := simp)]
theorem projectiveSpaceBaseChangeIso_hom_fst (n : ℕ) :
    (projectiveSpaceBaseChangeIso R S n).hom ≫
        Limits.pullback.fst (projectiveSpace R n ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projectiveSpaceBaseChange R S n :=
  (isPullback_projectiveSpaceBaseChange R S n).isoPullback_hom_fst

/-- Composing `projectiveSpaceBaseChangeIso.hom` with the second pullback projection yields the
structure morphism `projectiveSpace S n ↘ Spec S`. -/
@[reassoc (attr := simp)]
theorem projectiveSpaceBaseChangeIso_hom_snd (n : ℕ) :
    (projectiveSpaceBaseChangeIso R S n).hom ≫
        Limits.pullback.snd (projectiveSpace R n ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      projectiveSpace S n ↘ Spec (.of S) :=
  (isPullback_projectiveSpaceBaseChange R S n).isoPullback_hom_snd

private theorem projectiveSpaceBaseChange_chartRing_local (n : ℕ) (i : Fin (n + 1)) :
    (chartAwayEquivMvPolynomial S n i).toRingHom.comp
      ((awayCast S (show projectiveSpaceBaseChangeGradedHom R S n
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) =
          Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X i) by
          rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X])).toRingHom.comp
        ((HomogeneousLocalization.Away.map (projectiveSpaceBaseChangeGradedHom R S n)
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))).comp
          (chartAwayEquivMvPolynomial R n i).symm.toRingHom)) =
      MvPolynomial.map (algebraMap R S) := by
  let I₀R := botHomIdeal R n
  let I₀S := botHomIdeal S n
  let F := projectiveSpaceBaseChangeGradedHom R S n
  let xR := Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X i)
  let xS := Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X i)
  have hFx : F xR = xS := by
    rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · refine Eq.trans ?_ (MvPolynomial.map_C (algebraMap R S) r).symm
    change chartAwayEquivMvPolynomial S n i (awayCast S hFx
      (HomogeneousLocalization.Away.map F xR
        ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r)))) =
      MvPolynomial.C (algebraMap R S r)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r) =
        algebraMap R (HomogeneousLocalization.Away I₀R.quotientGrading xR) r := by
      apply (chartAwayEquivMvPolynomial R n i).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      rfl
    rw [hsymm]
    have hmap_r :
        HomogeneousLocalization.Away.map F xR
            (algebraMap R (HomogeneousLocalization.Away I₀R.quotientGrading xR) r) =
          algebraMap S (HomogeneousLocalization.Away I₀S.quotientGrading (F xR))
            (algebraMap R S r) := by
      apply HomogeneousLocalization.val_injective
      have hmem :
          Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.C r) ∈ I₀R.quotientGrading (0 • 1) := by
        rw [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
      have hmk : algebraMap R (HomogeneousLocalization.Away I₀R.quotientGrading xR) r =
          HomogeneousLocalization.Away.mk I₀R.quotientGrading
            (I₀R.mk_X_mem_quotientGrading i) 0 _ hmem := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk]
        change (algebraMap (I₀R.quotientGrading 0)
            (HomogeneousLocalization.Away I₀R.quotientGrading xR)
            (algebraMap R (I₀R.quotientGrading 0) r)).val = _
        simp only [HomogeneousLocalization.algebraMap_eq,
          HomogeneousLocalization.fromZeroRingHom]
        exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
      rw [hmk, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      change Localization.mk (F (Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.C r))) _ =
        (algebraMap (I₀S.quotientGrading 0)
          (HomogeneousLocalization.Away I₀S.quotientGrading (F xR))
          (algebraMap S (I₀S.quotientGrading 0) (algebraMap R S r))).val
      simp only [HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
      exact congrArg₂ Localization.mk
        ((projectiveSpaceBaseChangeGradedHom_mk R S n (MvPolynomial.C r)).trans
          (congrArg _ (MvPolynomial.map_C (algebraMap R S) r)))
        (Subtype.ext (pow_zero _))
    rw [hmap_r, awayCast_algebraMap, AlgEquiv.commutes]
    rfl
  · refine Eq.trans ?_ (MvPolynomial.map_X (algebraMap R S) j).symm
    change chartAwayEquivMvPolynomial S n i (awayCast S hFx
      (HomogeneousLocalization.Away.map F xR
        ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j)))) = MvPolynomial.X j
    have hmemR : Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I₀R.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I₀R.mk_X_mem_quotientGrading (i.succAbove j)
    have hmemS : Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X (i.succAbove j)) ∈
        I₀S.quotientGrading (1 • 1) := by
      rw [one_smul]; exact I₀S.mk_X_mem_quotientGrading (i.succAbove j)
    have hsymm : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j) =
        HomogeneousLocalization.Away.mk I₀R.quotientGrading (I₀R.mk_X_mem_quotientGrading i) 1
          (Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X (i.succAbove j))) hmemR := by
      apply (chartAwayEquivMvPolynomial R n i).injective
      rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
        Fin.insertNth_apply_succAbove]
    rw [hsymm, HomogeneousLocalization.Away.map_mk,
      away_mk_eq_of_eq S hFx (F.map_mem (I₀R.mk_X_mem_quotientGrading i))
        (I₀S.mk_X_mem_quotientGrading i) 1
        ((projectiveSpaceBaseChangeGradedHom_mk R S n (MvPolynomial.X (i.succAbove j))).trans
          (congrArg _ (MvPolynomial.map_X (algebraMap R S) (i.succAbove j))))
        (F.map_mem hmemR) hmemS,
      chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]

private theorem projectiveSpaceBaseChange_resLE_chartIso_local (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
        (projectiveSpaceBasicOpen S n i)
        (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
      (projectiveSpaceChartIsoSpec R n i).hom =
      (projectiveSpaceChartIsoSpec S n i).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) := by
  let I₀R := botHomIdeal R n
  let I₀S := botHomIdeal S n
  let F := projectiveSpaceBaseChangeGradedHom R S n
  have hF := HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
    (projectiveSpaceBaseChangeGradedHom_algebraMap R S n)
    (isBaseChange_projectiveSpaceBaseChangeGradedHom R S n)
  let xR := Ideal.Quotient.mk I₀R.toIdeal (MvPolynomial.X i)
  let xS := Ideal.Quotient.mk I₀S.toIdeal (MvPolynomial.X i)
  have hFx : F xR = xS := by
    rw [projectiveSpaceBaseChangeGradedHom_mk, MvPolynomial.map_X]
  let UR := projectiveSpaceBasicOpen R n i
  let US := projectiveSpaceBasicOpen S n i
  let isoR : (UR : Scheme.{u}) ≅ Spec (.of (HomogeneousLocalization.Away I₀R.quotientGrading xR)) :=
    Proj.basicOpenIsoSpec I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
  let isoS : (US : Scheme.{u}) ≅ Spec (.of (HomogeneousLocalization.Away I₀S.quotientGrading xS)) :=
    Proj.basicOpenIsoSpec I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos
  let awayιR : Spec (.of (HomogeneousLocalization.Away I₀R.quotientGrading xR)) ⟶
      projectiveSpace R n :=
    Proj.awayι I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Mono awayιR :=
    inferInstanceAs (Mono (Proj.awayι I₀R.quotientGrading xR _ Nat.one_pos))
  have hkey : isoS.inv ≫
      (projectiveSpaceBaseChange R S n).resLE UR US
        (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫ isoR.hom =
      Spec.map (CommRingCat.ofHom
        ((awayCast S hFx).toRingHom.comp (HomogeneousLocalization.Away.map F xR))) := by
    rw [← cancel_mono awayιR, CommRingCat.ofHom_comp, Spec.map_comp]
    have hιR : isoR.inv ≫ UR.ι = awayιR :=
      Proj.basicOpenIsoSpec_inv_ι I₀R.quotientGrading xR
        (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos
    have hιS : isoS.inv ≫ US.ι =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos :=
      Proj.basicOpenIsoSpec_inv_ι I₀S.quotientGrading xS
        (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos
    have hlhs : (isoS.inv ≫
        (projectiveSpaceBaseChange R S n).resLE UR US
          (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫ isoR.hom) ≫ awayιR =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projectiveSpaceBaseChange R S n := by
      rw [← hιR, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, hιS]
      rfl
    have hrhs : Spec.map (CommRingCat.ofHom (awayCast S hFx).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map F xR)) ≫ awayιR =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          projectiveSpaceBaseChange R S n := by
      change Spec.map (CommRingCat.ofHom (awayCast S hFx).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map F xR)) ≫
        Proj.awayι I₀R.quotientGrading xR (I₀R.mk_X_mem_quotientGrading i) Nat.one_pos =
        Proj.awayι I₀S.quotientGrading xS (I₀S.mk_X_mem_quotientGrading i) Nat.one_pos ≫
        Proj.map F hF
      rw [← Proj.awayι_comp_map F hF Nat.one_pos xR (I₀R.mk_X_mem_quotientGrading i),
        ← Category.assoc, awayCast_comp_awayι S hFx (F.map_mem (I₀R.mk_X_mem_quotientGrading i))
          Nat.one_pos]
    rw [hlhs, Category.assoc, hrhs]
  have hchartR : (projectiveSpaceChartIsoSpec R n i).hom =
      isoR.hom ≫ Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).symm.toRingHom) :=
    rfl
  have hchartS : (projectiveSpaceChartIsoSpec S n i).inv =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial S n i).toRingHom) ≫ isoS.inv := rfl
  change (projectiveSpaceBaseChange R S n).resLE UR US
      (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
    (projectiveSpaceChartIsoSpec R n i).hom =
    (projectiveSpaceChartIsoSpec S n i).hom ≫ _
  rw [← Iso.inv_comp_eq, hchartR, hchartS, Category.assoc]
  have hkey' := congrArg (· ≫ Spec.map (CommRingCat.ofHom
    (chartAwayEquivMvPolynomial R n i).symm.toRingHom)) hkey
  simp only [Category.assoc] at hkey'
  rw [hkey', ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, RingHom.comp_assoc]
  exact projectiveSpaceBaseChange_chartRing_local R S n i

/-- Base change of projective space along the identity `R → R` is the identity morphism. -/
@[simp]
theorem projectiveSpaceBaseChange_id (n : ℕ) :
    projectiveSpaceBaseChange R R n = 𝟙 (projectiveSpace R n) := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨i, hix⟩ := Opens.mem_iSup.mp
    ((iSup_projectiveSpaceBasicOpen R n).symm ▸ Opens.mem_top x)
  refine ⟨projectiveSpaceBasicOpen R n i, hix, ?_⟩
  have hpre : projectiveSpaceBasicOpen R n i ≤
      projectiveSpaceBaseChange R R n ⁻¹ᵁ projectiveSpaceBasicOpen R n i :=
    (projectiveSpaceBaseChange_preimage_basicOpen R R n i).ge
  have hres :
      (projectiveSpaceBaseChange R R n).resLE (projectiveSpaceBasicOpen R n i)
        (projectiveSpaceBasicOpen R n i) hpre = 𝟙 _ := by
    rw [← cancel_mono (projectiveSpaceChartIsoSpec R n i).hom,
      projectiveSpaceBaseChange_resLE_chartIso_local R R n i, Category.id_comp]
    have hmap : MvPolynomial.map (σ := Fin n) (algebraMap R R) = RingHom.id _ :=
      RingHom.ext fun p ↦ by rw [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply]
    rw [hmap, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  calc
    (projectiveSpaceBasicOpen R n i).ι ≫ projectiveSpaceBaseChange R R n
        = (projectiveSpaceBaseChange R R n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen R n i) hpre ≫ (projectiveSpaceBasicOpen R n i).ι :=
          (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = 𝟙 _ ≫ (projectiveSpaceBasicOpen R n i).ι := by rw [hres]
    _ = (projectiveSpaceBasicOpen R n i).ι ≫ 𝟙 (projectiveSpace R n) := by simp

/-- Scalar-tower transitivity of `projectiveSpaceBaseChange` along `R → S → T`. -/
@[reassoc]
theorem projectiveSpaceBaseChange_comp (n : ℕ) :
    projectiveSpaceBaseChange S T n ≫ projectiveSpaceBaseChange R S n =
      projectiveSpaceBaseChange R T n := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨i, hix⟩ := Opens.mem_iSup.mp
    ((iSup_projectiveSpaceBasicOpen T n).symm ▸ Opens.mem_top x)
  refine ⟨projectiveSpaceBasicOpen T n i, hix, ?_⟩
  have hpre1 : projectiveSpaceBasicOpen T n i ≤
      projectiveSpaceBaseChange S T n ⁻¹ᵁ projectiveSpaceBasicOpen S n i :=
    (projectiveSpaceBaseChange_preimage_basicOpen S T n i).ge
  have hpre2 : projectiveSpaceBasicOpen S n i ≤
      projectiveSpaceBaseChange R S n ⁻¹ᵁ projectiveSpaceBasicOpen R n i :=
    (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge
  have hpre3 : projectiveSpaceBasicOpen T n i ≤
      projectiveSpaceBaseChange R T n ⁻¹ᵁ projectiveSpaceBasicOpen R n i :=
    (projectiveSpaceBaseChange_preimage_basicOpen R T n i).ge
  have hcomp :
      (projectiveSpaceBaseChange S T n).resLE (projectiveSpaceBasicOpen S n i)
          (projectiveSpaceBasicOpen T n i) hpre1 ≫
        (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
          (projectiveSpaceBasicOpen S n i) hpre2 =
      (projectiveSpaceBaseChange R T n).resLE (projectiveSpaceBasicOpen R n i)
        (projectiveSpaceBasicOpen T n i) hpre3 := by
    rw [← cancel_mono (projectiveSpaceChartIsoSpec R n i).hom, Category.assoc,
      projectiveSpaceBaseChange_resLE_chartIso_local, ← Category.assoc,
      projectiveSpaceBaseChange_resLE_chartIso_local, Category.assoc,
      projectiveSpaceBaseChange_resLE_chartIso_local, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [IsScalarTower.algebraMap_apply R S T]
    · simp
  calc
    (projectiveSpaceBasicOpen T n i).ι ≫
        (projectiveSpaceBaseChange S T n ≫ projectiveSpaceBaseChange R S n)
        = ((projectiveSpaceBaseChange S T n).resLE (projectiveSpaceBasicOpen S n i)
              (projectiveSpaceBasicOpen T n i) hpre1 ≫
            (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
              (projectiveSpaceBasicOpen S n i) hpre2) ≫
          (projectiveSpaceBasicOpen R n i).ι := by
          rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
            Scheme.Hom.resLE_comp_ι_assoc, Category.assoc]
    _ = (projectiveSpaceBaseChange R T n).resLE (projectiveSpaceBasicOpen R n i)
          (projectiveSpaceBasicOpen T n i) hpre3 ≫ (projectiveSpaceBasicOpen R n i).ι := by
          rw [hcomp]
    _ = (projectiveSpaceBasicOpen T n i).ι ≫ projectiveSpaceBaseChange R T n :=
          Scheme.Hom.resLE_comp_ι _ _

private theorem eqToIso_projQuotientGradingι_local {A : Type u} [CommRing A] {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)} (h : I = J) :
    (eqToIso (congrArg (fun K : HomogeneousIdeal _ ↦ Proj K.quotientGrading) h)).hom ≫
      projQuotientGradingι J = projQuotientGradingι I := by
  subst h
  simp

private theorem eqToIso_over_projQuotient_local {A : Type u} [CommRing A] {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)} (h : I = J) :
    (eqToIso (congrArg (fun K : HomogeneousIdeal _ ↦ Proj K.quotientGrading) h)).hom ≫
      (Proj J.quotientGrading ↘ Spec (.of A)) =
    (Proj I.quotientGrading ↘ Spec (.of A)) := by
  subst h
  simp

private theorem projQuotientBaseChange_comp_local {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    projQuotientBaseChange S T (homogeneousIdealBaseChange R S I) ≫
      projQuotientBaseChange R S I =
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I))).hom ≫
        projQuotientBaseChange R T I := by
  rw [← cancel_mono (projQuotientGradingι I), Category.assoc,
    projQuotientBaseChange_comp_projQuotientGradingι,
    projQuotientBaseChange_comp_projQuotientGradingι_assoc, Category.assoc,
    projQuotientBaseChange_comp_projQuotientGradingι,
    projectiveSpaceBaseChange_comp R S T n, ← Category.assoc,
    eqToIso_projQuotientGradingι_local
      (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I)]

/-- Base change of `Proj I.quotientGrading` along the identity `R → R` agrees with the canonical
`eqToIso` induced by `homogeneousIdealBaseChange_id`. -/
theorem projQuotientBaseChange_id {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    projQuotientBaseChange R R I =
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_id R I))).hom := by
  rw [← cancel_mono (projQuotientGradingι I), projQuotientBaseChange_comp_projQuotientGradingι,
    projectiveSpaceBaseChange_id, Category.comp_id,
    eqToIso_projQuotientGradingι_local (homogeneousIdealBaseChange_id R I)]

/-- Scalar-tower transitivity of `projQuotientBaseChange` along `R → S → T`, phrased with the
`eqToIso` identification on the left. -/
theorem projQuotientBaseChange_tower_comp {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I))).inv ≫
      projQuotientBaseChange S T (homogeneousIdealBaseChange R S I) ≫
      projQuotientBaseChange R S I =
      projQuotientBaseChange R T I := by
  rw [projQuotientBaseChange_comp_local (R := R) (S := S) (T := T) I,
    Iso.inv_hom_id_assoc]

/-- The base-change pullback isomorphisms `projQuotientBaseChangeIso` and
`projectiveSpaceBaseChangeIso` intertwine the closed immersions `projQuotientGradingι` with
`Limits.pullback.map`. -/
theorem projQuotientBaseChangeIso_closedImmersion_compat {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (projQuotientBaseChangeIso R S I).hom ≫
        Limits.pullback.map (Proj I.quotientGrading ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (projectiveSpace R n ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (projQuotientGradingι I) (𝟙 _) (𝟙 _)
          (by simp) (by simp) =
      projQuotientGradingι (homogeneousIdealBaseChange R S I) ≫
        (projectiveSpaceBaseChangeIso R S n).hom := by
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, Limits.pullback.lift_fst, projQuotientBaseChangeIso_hom_fst_assoc,
      projectiveSpaceBaseChangeIso_hom_fst]
    exact projQuotientBaseChange_comp_projQuotientGradingι R S I
  · simp only [Category.assoc, Limits.pullback.lift_snd, Category.comp_id,
      projQuotientBaseChangeIso_hom_snd, projectiveSpaceBaseChangeIso_hom_snd,
      comp_over]

private theorem pullback_pasting_compat_gen {C : Type*} [Category C] [Limits.HasPullbacks C]
    {X Y S R T : C}
    (pR : X ⟶ R) (φRS : S ⟶ R) (pS : Y ⟶ S) (φST : T ⟶ S) (φRT : T ⟶ R)
    {W X_T : C} (pW : W ⟶ T) (pXT : X_T ⟶ T)
    (bcST : X_T ⟶ Y) (bcRS : Y ⟶ X) (bcRT : W ⟶ X)
    (eW : W ≅ X_T)
    (eRS : Y ≅ Limits.pullback pR φRS)
    (eST : X_T ≅ Limits.pullback pS φST)
    (eRT : W ≅ Limits.pullback pR φRT)
    (hg : φST ≫ φRS = φRT)
    (hm_snd : eRS.hom ≫ Limits.pullback.snd pR φRS = pS)
    (hst_fst : eST.hom ≫ Limits.pullback.fst pS φST = bcST)
    (hst_snd : eST.hom ≫ Limits.pullback.snd pS φST = pXT)
    (hrs_fst : eRS.hom ≫ Limits.pullback.fst pR φRS = bcRS)
    (hrt_fst : eRT.hom ≫ Limits.pullback.fst pR φRT = bcRT)
    (hrt_snd : eRT.hom ≫ Limits.pullback.snd pR φRT = pW)
    (hcomp : eW.hom ≫ bcST ≫ bcRS = bcRT)
    (hpw : eW.hom ≫ pXT = pW) :
    eST.hom ≫
      Limits.pullback.map pS φST (Limits.pullback.snd pR φRS) φST eRS.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hm_snd]) (by simp) ≫
      (pullbackLeftPullbackSndIso pR φRS φST).hom ≫
      eqToHom (congrArg (fun g : T ⟶ R ↦ Limits.pullback pR g) hg) =
    eW.inv ≫ eRT.hom := by
  have heq_fst :
      eqToHom (congrArg (fun g : T ⟶ R ↦ Limits.pullback pR g) hg) ≫ Limits.pullback.fst pR φRT =
        Limits.pullback.fst pR (φST ≫ φRS) := by
    cases hg; simp
  have heq_snd :
      eqToHom (congrArg (fun g : T ⟶ R ↦ Limits.pullback pR g) hg) ≫ Limits.pullback.snd pR φRT =
        Limits.pullback.snd pR (φST ≫ φRS) := by
    cases hg; simp
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, heq_fst, pullbackLeftPullbackSndIso_hom_fst,
      Limits.pullback.lift_fst_assoc, hrs_fst, hrt_fst]
    rw [← Category.assoc, hst_fst]
    exact ((Iso.inv_comp_eq eW).mpr hcomp.symm).symm
  · simp only [Category.assoc, heq_snd, pullbackLeftPullbackSndIso_hom_snd,
      Limits.pullback.lift_snd, Category.comp_id, hst_snd, hrt_snd]
    exact ((Iso.inv_comp_eq eW).mpr hpw.symm).symm

/-- **Coherence of `Proj` base-change pullback isomorphisms across closed immersions and scalar
towers.** For a scalar tower `R → S → T` and a homogeneous ideal `I ⊆ R[X₀, …, Xₙ]`:
1. The closed immersion `projQuotientGradingι` is compatible with `projQuotientBaseChangeIso` and
   `projectiveSpaceBaseChangeIso` via `Limits.pullback.map`;
2. Pasting the two base-change pullback isomorphisms `projQuotientBaseChangeIso S T I_S` and
   `projQuotientBaseChangeIso R S I` along `pullbackLeftPullbackSndIso` reproduces
   `projQuotientBaseChangeIso R T I` after transporting along `homogeneousIdealBaseChange_comp`. -/
theorem homogeneousIdealBaseChange_projIso_compat {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    ((projQuotientBaseChangeIso R S I).hom ≫
        Limits.pullback.map (Proj I.quotientGrading ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (projectiveSpace R n ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (projQuotientGradingι I) (𝟙 _) (𝟙 _)
          (by simp) (by simp) =
      projQuotientGradingι (homogeneousIdealBaseChange R S I) ≫
        (projectiveSpaceBaseChangeIso R S n).hom) ∧
    ((projQuotientBaseChangeIso S T (homogeneousIdealBaseChange R S I)).hom ≫
        Limits.pullback.map
          (Proj (homogeneousIdealBaseChange R S I).quotientGrading ↘ Spec (.of S))
          (Spec.map (CommRingCat.ofHom (algebraMap S T)))
          (Limits.pullback.snd (Proj I.quotientGrading ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R S))))
          (Spec.map (CommRingCat.ofHom (algebraMap S T)))
          (projQuotientBaseChangeIso R S I).hom (𝟙 _) (𝟙 _)
          (projQuotientBaseChangeIso_hom_snd R S I).symm (by simp) ≫
        (pullbackLeftPullbackSndIso
          (Proj I.quotientGrading ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (Spec.map (CommRingCat.ofHom (algebraMap S T)))).hom ≫
        eqToHom (congrArg
          (fun g : Spec (.of T) ⟶ Spec (.of R) ↦
            Limits.pullback (Proj I.quotientGrading ↘ Spec (.of R)) g)
          (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R S T] :
            Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R S)) =
            Spec.map (CommRingCat.ofHom (algebraMap R T)))) =
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
          (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I))).hom ≫
        (projQuotientBaseChangeIso R T I).hom) := by
  refine ⟨projQuotientBaseChangeIso_closedImmersion_compat R S I, ?_⟩
  let hcomp := homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I
  let eW := (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading) hcomp)).symm
  have h1 :
      eW.hom ≫
        projQuotientBaseChange S T (homogeneousIdealBaseChange R S I) ≫
        projQuotientBaseChange R S I =
      projQuotientBaseChange R T I :=
    projQuotientBaseChange_tower_comp R S T I
  have h2 :
      eW.hom ≫
        (Proj (homogeneousIdealBaseChange S T
          (homogeneousIdealBaseChange R S I)).quotientGrading ↘ Spec (.of T)) =
      (Proj (homogeneousIdealBaseChange R T I).quotientGrading ↘ Spec (.of T)) :=
    (eqToIso_over_projQuotient_local hcomp.symm)
  exact pullback_pasting_compat_gen
    (Proj I.quotientGrading ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Proj (homogeneousIdealBaseChange R S I).quotientGrading ↘ Spec (.of S))
    (Spec.map (CommRingCat.ofHom (algebraMap S T)))
    (Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (Proj (homogeneousIdealBaseChange R T I).quotientGrading ↘ Spec (.of T))
    (Proj (homogeneousIdealBaseChange S T
      (homogeneousIdealBaseChange R S I)).quotientGrading ↘ Spec (.of T))
    (projQuotientBaseChange S T (homogeneousIdealBaseChange R S I))
    (projQuotientBaseChange R S I)
    (projQuotientBaseChange R T I)
    eW
    (projQuotientBaseChangeIso R S I)
    (projQuotientBaseChangeIso S T (homogeneousIdealBaseChange R S I))
    (projQuotientBaseChangeIso R T I)
    (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R S T])
    (projQuotientBaseChangeIso_hom_snd R S I)
    (projQuotientBaseChangeIso_hom_fst S T (homogeneousIdealBaseChange R S I))
    (projQuotientBaseChangeIso_hom_snd S T (homogeneousIdealBaseChange R S I))
    (projQuotientBaseChangeIso_hom_fst R S I)
    (projQuotientBaseChangeIso_hom_fst R T I)
    (projQuotientBaseChangeIso_hom_snd R T I)
    h1
    h2

end ProjectiveQuotientBaseChangeCoherence

/-! ### 3. Affine-cone relative Spec base change and projective-space chart coherence -/

section AffineConeRelSpecBridge

/-- Canonical isomorphism of affine schemes over `Y` identifying the base change of
`affineSpaceOver X I` along `f : Y ⟶ X` with `affineSpaceOver Y I`. -/
@[expose]
def affineSpaceOverBaseChangeIso (I : Type u) {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (baseChangeAffineSchemeOver f).obj (affineSpaceOver X I) ≅ affineSpaceOver Y I :=
  MorphismProperty.Over.isoMk (AffineSpace.isPullback_map (n := I) f).isoPullback.symm
    (IsPullback.isoPullback_inv_snd _)

/-- The underlying forward scheme morphism of `affineSpaceOverBaseChangeIso I f`. -/
@[simp]
theorem affineSpaceOverBaseChangeIso_hom_left (I : Type u) {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (affineSpaceOverBaseChangeIso I f).hom.left =
      (AffineSpace.isPullback_map (n := I) f).isoPullback.inv :=
  rfl

/-- The underlying inverse scheme morphism of `affineSpaceOverBaseChangeIso I f`. -/
@[simp]
theorem affineSpaceOverBaseChangeIso_inv_left (I : Type u) {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (affineSpaceOverBaseChangeIso I f).inv.left =
      (AffineSpace.isPullback_map (n := I) f).isoPullback.hom :=
  rfl

/-- Composing `affineSpaceOverBaseChangeIso.hom.left` with `AffineSpace.map I f` recovers the
first pullback projection from `𝔸(I; X) ×_X Y`. -/
@[reassoc]
theorem affineSpaceOverBaseChangeIso_hom_left_map (I : Type u) {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (affineSpaceOverBaseChangeIso I f).hom.left ≫ AffineSpace.map I f =
      Limits.pullback.fst (𝔸(I; X) ↘ X) f :=
  (AffineSpace.isPullback_map (n := I) f).isoPullback_inv_fst

/-- Canonical isomorphism of affine schemes over `Y` identifying
`Spec_Y (Sym (f^* 𝒪_X^I))` with `𝔸(I; Y)` for any finite index type `I`. -/
@[expose]
def relativeSpecSymAlgFreePullbackIso (I : Type u) [Finite I] {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (relativeSpec Y).obj
        (op ((symmetricAlgebra Y).obj
          ((QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free X I)))) ≅
      affineSpaceOver Y I :=
  (relativeSpecSymmetricAlgebraBaseChangeIso f).app (op (QuasicoherentSheaf.free X I)) ≪≫
    (baseChangeAffineSchemeOver f).mapIso (relativeSpecSymmetricAlgebraFreeIso X I) ≪≫
    affineSpaceOverBaseChangeIso I f

/-- The relative-Spec symmetric-algebra base-change projection
`relativeSpecSymmetricAlgebraPullbackFst` for the free sheaf `𝒪_X^I` intertwines
`relativeSpecSymmetricAlgebraFreeIso` and `relativeSpecSymAlgFreePullbackIso` with
`AffineSpace.map I f`. -/
@[reassoc]
theorem relativeSpecSymAlgFree_pullbackFst_compat (I : Type u) [Finite I] {X Y : Scheme.{u}}
    (f : Y ⟶ X) :
    (relativeSpecSymmetricAlgebraPullbackFst f (QuasicoherentSheaf.free X I)).left ≫
        (relativeSpecSymmetricAlgebraFreeIso X I).hom.left =
      (relativeSpecSymAlgFreePullbackIso I f).hom.left ≫ AffineSpace.map I f := by
  let a := ((relativeSpecSymmetricAlgebraBaseChangeIso f).hom.app
    (op (QuasicoherentSheaf.free X I))).left
  let b := ((baseChangeAffineSchemeOver f).map (relativeSpecSymmetricAlgebraFreeIso X I).hom).left
  let c := (affineSpaceOverBaseChangeIso I f).hom.left
  have hdef : (relativeSpecSymAlgFreePullbackIso I f).hom.left = a ≫ b ≫ c := rfl
  have h1 : (a ≫ b ≫ c) ≫ AffineSpace.map I f = a ≫ b ≫ c ≫ AffineSpace.map I f :=
    (Category.assoc a (b ≫ c) _).trans <| congrArg (a ≫ ·) (Category.assoc b c _)
  have h2 : c ≫ AffineSpace.map I f = Limits.pullback.fst (𝔸(I; X) ↘ X) f :=
    affineSpaceOverBaseChangeIso_hom_left_map I f
  have h3 : b ≫ Limits.pullback.fst (𝔸(I; X) ↘ X) f =
      Limits.pullback.fst
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I)))).hom
        f ≫ (relativeSpecSymmetricAlgebraFreeIso X I).hom.left :=
    baseChangeAffineSchemeOver_map_left_fst f (relativeSpecSymmetricAlgebraFreeIso X I).hom
  have h4 : a ≫ Limits.pullback.fst
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I)))).hom
        f =
      (relativeSpecSymmetricAlgebraPullbackFst f (QuasicoherentSheaf.free X I)).left :=
    relativeSpecSymmetricAlgebraBaseChangeIso_hom_app_left_fst f (QuasicoherentSheaf.free X I)
  exact Eq.symm <| (congrArg (· ≫ AffineSpace.map I f) hdef).trans <| h1.trans <|
    (congrArg (fun k ↦ a ≫ b ≫ k) h2).trans <|
    (congrArg (a ≫ ·) h3).trans <|
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h4)

/-- Canonical isomorphism identifying the underlying scheme of
`Spec_{Spec R} (Sym 𝒪_{Spec R}^{ULift (Fin m)})` with `Spec (MvPolynomial (Fin m) R)`. -/
@[expose]
def freeSymAlgSpecIso (R : Type u) [CommRing R] (m : ℕ) :
    ((relativeSpec (Spec (.of R))).obj
        (op ((symmetricAlgebra (Spec (.of R))).obj
          (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin m)))))).left ≅
      Spec (.of (MvPolynomial (Fin m) R)) :=
  (MorphismProperty.Over.forget _ _ (Spec (.of R)) ⋙ Over.forget (Spec (.of R))).mapIso
      (relativeSpecSymmetricAlgebraFreeIso (Spec (.of R)) (ULift.{u} (Fin m))) ≪≫
    AffineSpace.SpecIso (ULift.{u} (Fin m)) (.of R) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv R (Equiv.ulift (α := Fin m)).symm).toRingEquiv.toCommRingCatIso.op

/-- Canonical isomorphism identifying the base-changed free symmetric-algebra relative spectrum
`Spec_{Spec S} (Sym (f^* 𝒪_{Spec R}^{ULift (Fin m)}))` with `Spec (MvPolynomial (Fin m) S)`. -/
@[expose]
def freeSymAlgPullbackSpecIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (m : ℕ) :
    ((relativeSpec (Spec (.of S))).obj
        (op ((symmetricAlgebra (Spec (.of S))).obj
          ((QuasicoherentSheaf.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
            (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin m))))))).left ≅
      Spec (.of (MvPolynomial (Fin m) S)) :=
  (MorphismProperty.Over.forget _ _ (Spec (.of S)) ⋙ Over.forget (Spec (.of S))).mapIso
      (relativeSpecSymAlgFreePullbackIso (ULift.{u} (Fin m))
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))) ≪≫
    AffineSpace.SpecIso (ULift.{u} (Fin m)) (.of S) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv S (Equiv.ulift (α := Fin m)).symm).toRingEquiv.toCommRingCatIso.op

/-- On `Spec R`, the relative-Spec symmetric-algebra base-change projection
`relativeSpecSymmetricAlgebraPullbackFst` for `𝒪_{Spec R}^{ULift (Fin m)}` matches
`Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))` under `freeSymAlgSpecIso` and
`freeSymAlgPullbackSpecIso`. -/
@[reassoc]
theorem freeSymAlgPullbackSpecIso_pullbackFst_compat (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (m : ℕ) :
    (relativeSpecSymmetricAlgebraPullbackFst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin m)))).left ≫
      (freeSymAlgSpecIso R m).hom =
      (freeSymAlgPullbackSpecIso R S m).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (algebraMap R S))) := by
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let I := ULift.{u} (Fin m)
  let rR : MvPolynomial (Fin m) R →+* MvPolynomial I R :=
    (MvPolynomial.renameEquiv R (Equiv.ulift (α := Fin m)).symm).toRingEquiv.toRingHom
  let rS : MvPolynomial (Fin m) S →+* MvPolynomial I S :=
    (MvPolynomial.renameEquiv S (Equiv.ulift (α := Fin m)).symm).toRingEquiv.toRingHom
  have hcomm :
      (MvPolynomial.map (σ := I) (algebraMap R S)).comp rR =
        rS.comp (MvPolynomial.map (σ := Fin m) (algebraMap R S)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [rR, rS]
    · simp [rR, rS]
  have hmap :
      AffineSpace.map I f ≫ (AffineSpace.SpecIso I (.of R)).hom =
        (AffineSpace.SpecIso I (.of S)).hom ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) (algebraMap R S))) := by
    rw [AffineSpace.map_SpecMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let pFst := (relativeSpecSymmetricAlgebraPullbackFst f
    (QuasicoherentSheaf.free (Spec (.of R)) I)).left
  let fFree := (relativeSpecSymmetricAlgebraFreeIso (Spec (.of R)) I).hom.left
  let fPull := (relativeSpecSymAlgFreePullbackIso I f).hom.left
  let sR := (AffineSpace.SpecIso I (.of R)).hom
  let sS := (AffineSpace.SpecIso I (.of S)).hom
  let spR := Spec.map (CommRingCat.ofHom rR)
  let spS := Spec.map (CommRingCat.ofHom rS)
  let spMapI := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) (algebraMap R S)))
  let spMap := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (algebraMap R S)))
  have h1 : pFst ≫ fFree ≫ sR ≫ spR = (pFst ≫ fFree) ≫ sR ≫ spR :=
    (Category.assoc pFst fFree (sR ≫ spR)).symm
  have h2 : (pFst ≫ fFree) ≫ sR ≫ spR =
      (fPull ≫ AffineSpace.map I f) ≫ sR ≫ spR :=
    congrArg (· ≫ sR ≫ spR) (relativeSpecSymAlgFree_pullbackFst_compat I f)
  have h3 : (fPull ≫ AffineSpace.map I f) ≫ sR ≫ spR =
      fPull ≫ (AffineSpace.map I f ≫ sR) ≫ spR :=
    (Category.assoc _ _ _).trans <| congrArg (fPull ≫ ·) (Category.assoc _ sR spR).symm
  have h4 : fPull ≫ (AffineSpace.map I f ≫ sR) ≫ spR =
      fPull ≫ (sS ≫ spMapI) ≫ spR :=
    congrArg (fun k ↦ fPull ≫ k ≫ spR) hmap
  have h5 : fPull ≫ (sS ≫ spMapI) ≫ spR = fPull ≫ sS ≫ (spMapI ≫ spR) :=
    congrArg (fPull ≫ ·) (Category.assoc sS spMapI spR)
  have h6 : spMapI ≫ spR = spS ≫ spMap := by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := I) (algebraMap R S))) ≫
        Spec.map (CommRingCat.ofHom rR) =
      Spec.map (CommRingCat.ofHom rS) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (algebraMap R S)))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hcomm]
  have h7 : fPull ≫ sS ≫ (spS ≫ spMap) = (fPull ≫ sS ≫ spS) ≫ spMap :=
    (congrArg (fPull ≫ ·) (Category.assoc sS spS spMap).symm).trans
      (Category.assoc fPull (sS ≫ spS) spMap).symm
  exact h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <|
    (congrArg (fun k ↦ fPull ≫ sS ≫ k) h6).trans h7

/-- Canonical affine-cone isomorphism identifying
`Spec_{Spec R} (Sym 𝒪_{Spec R}^{ULift (Fin (n+1))})` with
`Spec (MvPolynomial (Fin (n + 1)) R)`. -/
@[expose]
def affineConeSpecIso (R : Type u) [CommRing R] (n : ℕ) :
    ((relativeSpec (Spec (.of R))).obj
        (op ((symmetricAlgebra (Spec (.of R))).obj
          (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin (n + 1))))))).left ≅
      Spec (.of (MvPolynomial (Fin (n + 1)) R)) :=
  freeSymAlgSpecIso R (n + 1)

/-- On the affine cone of `ℙⁿ`, the relative-Spec symmetric-algebra base-change projection matches
`Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom R S n).toRingHom)`. -/
@[reassoc]
theorem affineConeSpecIso_pullbackFst_compat (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    (relativeSpecSymmetricAlgebraPullbackFst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin (n + 1))))).left ≫
      (affineConeSpecIso R n).hom =
      (freeSymAlgPullbackSpecIso R S (n + 1)).hom ≫
        Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom R S n).toRingHom) :=
  freeSymAlgPullbackSpecIso_pullbackFst_compat R S (n + 1)

/-- Standard affine-chart base-change compatibility for `projectiveSpaceBaseChange R S n`: on every
chart `D₊(Xᵢ)`, restricting `projectiveSpaceBaseChange` intertwines `projectiveSpaceChartIsoSpec`
with `Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))` and with the rank-`n`
relative-Spec symmetric-algebra base-change projection. -/
theorem projectiveSpaceBaseChange_chart_Spec_compat (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (i : Fin (n + 1)) :
    ((projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
          (projectiveSpaceBasicOpen S n i)
          (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
        (projectiveSpaceChartIsoSpec R n i).hom =
      (projectiveSpaceChartIsoSpec S n i).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap R S)))) ∧
    ((projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
          (projectiveSpaceBasicOpen S n i)
          (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
        (projectiveSpaceChartIsoSpec R n i).hom ≫ (freeSymAlgSpecIso R n).inv =
      (projectiveSpaceChartIsoSpec S n i).hom ≫ (freeSymAlgPullbackSpecIso R S n).inv ≫
        (relativeSpecSymmetricAlgebraPullbackFst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin n)))).left) := by
  have hchart := projectiveSpaceBaseChange_resLE_chartIso_local R S n i
  refine ⟨hchart, ?_⟩
  let res := (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
    (projectiveSpaceBasicOpen S n i) (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge
  let chR := (projectiveSpaceChartIsoSpec R n i).hom
  let chS := (projectiveSpaceChartIsoSpec S n i).hom
  let spMap := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap R S)))
  let eR := freeSymAlgSpecIso R n
  let eS := freeSymAlgPullbackSpecIso R S n
  let pFst := (relativeSpecSymmetricAlgebraPullbackFst
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin n)))).left
  have hstep1 : res ≫ chR ≫ eR.inv = (res ≫ chR) ≫ eR.inv := (Category.assoc res chR eR.inv).symm
  have hstep2 : (res ≫ chR) ≫ eR.inv = (chS ≫ spMap) ≫ eR.inv :=
    congrArg (· ≫ eR.inv) hchart
  have hcompat : pFst ≫ eR.hom = eS.hom ≫ spMap :=
    freeSymAlgPullbackSpecIso_pullbackFst_compat R S n
  have ha1 : spMap ≫ eR.inv = 𝟙 _ ≫ spMap ≫ eR.inv := (Category.id_comp _).symm
  have ha2 : 𝟙 _ ≫ spMap ≫ eR.inv = (eS.inv ≫ eS.hom) ≫ spMap ≫ eR.inv :=
    congrArg (· ≫ spMap ≫ eR.inv) eS.inv_hom_id.symm
  have ha3 : (eS.inv ≫ eS.hom) ≫ spMap ≫ eR.inv = eS.inv ≫ (eS.hom ≫ spMap) ≫ eR.inv :=
    (Category.assoc _ _ _).trans (congrArg (eS.inv ≫ ·) (Category.assoc _ _ _).symm)
  have ha4 : eS.inv ≫ (eS.hom ≫ spMap) ≫ eR.inv = eS.inv ≫ (pFst ≫ eR.hom) ≫ eR.inv :=
    congrArg (fun k ↦ eS.inv ≫ k ≫ eR.inv) hcompat.symm
  have ha5 : eS.inv ≫ (pFst ≫ eR.hom) ≫ eR.inv = eS.inv ≫ pFst ≫ (eR.hom ≫ eR.inv) :=
    congrArg (eS.inv ≫ ·) (Category.assoc _ _ _)
  have ha6 : eS.inv ≫ pFst ≫ (eR.hom ≫ eR.inv) = eS.inv ≫ pFst ≫ 𝟙 _ :=
    congrArg (fun k ↦ eS.inv ≫ pFst ≫ k) eR.hom_inv_id
  have ha7 : eS.inv ≫ pFst ≫ 𝟙 _ = eS.inv ≫ pFst :=
    congrArg (eS.inv ≫ ·) (Category.comp_id _)
  have hstep3 : spMap ≫ eR.inv = eS.inv ≫ pFst :=
    ha1.trans <| ha2.trans <| ha3.trans <| ha4.trans <| ha5.trans <| ha6.trans ha7
  exact hstep1.trans <| hstep2.trans <| (Category.assoc chS spMap eR.inv).trans <|
    congrArg (chS ≫ ·) hstep3

/-- **Projective-space base change and affine-cone relative Spec bridge.** For any commutative
`R`-algebra `S` and `n : ℕ`:
1. The affine-cone relative-Spec base-change projection
   `Spec_{Spec S} (Sym (f^* 𝒪^{n+1})) ⟶ Spec_{Spec R} (Sym 𝒪^{n+1})` matches
   `Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom R S n).toRingHom)` via
   `affineConeSpecIso` and `freeSymAlgPullbackSpecIso`;
2. On every standard affine chart `D₊(Xᵢ)` of `projectiveSpace S n ⟶ projectiveSpace R n`, the
   restricted morphism matches both
   `Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))` and the rank-`n`
   relative-Spec symmetric-algebra base-change projection;
3. For every `i : Fin (n + 1)` and `p : MvPolynomial (Fin (n + 1)) R`, dehomogenization
   `TauCeti.dehomogenize i` commutes with `mvPolynomialMapGradedHom R S n`. -/
theorem projectiveSpaceBaseChange_relSpecCone_compat (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    ((relativeSpecSymmetricAlgebraPullbackFst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
          (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin (n + 1))))).left ≫
        (affineConeSpecIso R n).hom =
      (freeSymAlgPullbackSpecIso R S (n + 1)).hom ≫
        Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom R S n).toRingHom)) ∧
    (∀ i : Fin (n + 1),
      ((projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen S n i)
            (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
          (projectiveSpaceChartIsoSpec R n i).hom =
        (projectiveSpaceChartIsoSpec S n i).hom ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap R S)))) ∧
      ((projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen S n i)
            (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge ≫
          (projectiveSpaceChartIsoSpec R n i).hom ≫ (freeSymAlgSpecIso R n).inv =
        (projectiveSpaceChartIsoSpec S n i).hom ≫ (freeSymAlgPullbackSpecIso R S n).inv ≫
          (relativeSpecSymmetricAlgebraPullbackFst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
            (QuasicoherentSheaf.free (Spec (.of R)) (ULift.{u} (Fin n)))).left)) ∧
    (∀ (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R),
      TauCeti.dehomogenize i (mvPolynomialMapGradedHom R S n p) =
        MvPolynomial.map (algebraMap R S) (TauCeti.dehomogenize i p)) :=
  ⟨affineConeSpecIso_pullbackFst_compat R S n,
    fun i ↦ projectiveSpaceBaseChange_chart_Spec_compat R S n i,
    fun i p ↦ dehomogenize_mvPolynomialMapGradedHom R S i p⟩

end AffineConeRelSpecBridge

/-! ### 4. Spreading-out compatibility with homogeneous base change -/

section SpreadingOutCompatibility

variable {k : Type u} [Field k]

/-- **Spreading-out localization tower for projective quotients.** Given a finitely generated
`ℤ`-subalgebra `A ⊆ k`, a nonzero element `f : A`, and a homogeneous ideal `I ⊆ A[X₀, …, Xₙ]`,
adjoining `f⁻¹` inside `k` yields a finitely generated localization subalgebra `B ⊆ k` with flat
inclusions `A → k` and `B → k`, transitive homogeneous ideal extension `I_B → I_k`, cartesian
base-change squares, and compatible tower composition
`Proj I_k ⟶ Proj I_B ⟶ Proj I_A`. -/
theorem projQuotientBaseChange_spreading_tower (A : Subalgebra ℤ k) (hA : A.FG)
    {f : A} (hf : f ≠ 0) {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k),
      B.FG ∧ IsLocalization.Away f B ∧ Module.Flat A k ∧ Module.Flat B k ∧
      homogeneousIdealBaseChange B k (homogeneousIdealBaseChange A B I) =
        homogeneousIdealBaseChange A k I ∧
      IsPullback (projQuotientBaseChange A B I)
        (Proj (homogeneousIdealBaseChange A B I).quotientGrading ↘ Spec (.of B))
        (Proj I.quotientGrading ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧
      IsPullback (projQuotientBaseChange B k (homogeneousIdealBaseChange A B I))
        (Proj (homogeneousIdealBaseChange B k (homogeneousIdealBaseChange A B I)).quotientGrading ↘
          Spec (.of k))
        (Proj (homogeneousIdealBaseChange A B I).quotientGrading ↘ Spec (.of B))
        (Spec.map (CommRingCat.ofHom (algebraMap B k))) ∧
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
          (homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) I))).inv ≫
        projQuotientBaseChange B k (homogeneousIdealBaseChange A B I) ≫
        projQuotientBaseChange A B I =
        projQuotientBaseChange A k I := by
  obtain ⟨B, hAB, hZAB, hABk, hBfg, hloc⟩ := exists_adjoinInv A hA hf
  refine ⟨B, hAB, hZAB, hABk, hBfg, hloc, flat_field_of_subalgebra A, flat_field_of_subalgebra B,
    homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) I,
    isPullback_projQuotientBaseChange A B I,
    isPullback_projQuotientBaseChange B k (homogeneousIdealBaseChange A B I),
    projQuotientBaseChange_tower_comp A B k I⟩

/-- **Common spreading-out refinement for two projective quotients.** Given two finitely generated
`ℤ`-subalgebras `A₁, A₂ ⊆ k` and homogeneous ideals `I₁ ⊆ A₁[X₀, …, Xₙ₁]` and
`I₂ ⊆ A₂[X₀, …, Xₙ₂]`, their join `B = A₁ ⊔ A₂ ⊆ k` is finitely generated, flat into `k`, and
provides simultaneous cartesian base-change factorizations
`Proj (Iᵢ)_k ⟶ Proj (Iᵢ)_B ⟶ Proj Iᵢ` for both `i = 1, 2`. -/
theorem projQuotientBaseChange_spreading_sup (A₁ A₂ : Subalgebra ℤ k) (hA₁ : A₁.FG) (hA₂ : A₂.FG)
    {n₁ n₂ : ℕ}
    (I₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n₁ + 1)) A₁))
    (I₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n₂ + 1)) A₂)) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A₁ B) (_ : Algebra A₂ B)
      (_ : IsScalarTower ℤ A₁ B) (_ : IsScalarTower ℤ A₂ B)
      (_ : IsScalarTower A₁ B k) (_ : IsScalarTower A₂ B k),
      B.FG ∧ Module.Flat B k ∧
      ((eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
          (homogeneousIdealBaseChange_comp (R := A₁) (S := B) (T := k) I₁))).inv ≫
        projQuotientBaseChange B k (homogeneousIdealBaseChange A₁ B I₁) ≫
        projQuotientBaseChange A₁ B I₁ =
        projQuotientBaseChange A₁ k I₁) ∧
      ((eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
          (homogeneousIdealBaseChange_comp (R := A₂) (S := B) (T := k) I₂))).inv ≫
        projQuotientBaseChange B k (homogeneousIdealBaseChange A₂ B I₂) ≫
        projQuotientBaseChange A₂ B I₂ =
        projQuotientBaseChange A₂ k I₂) := by
  obtain ⟨B, hA₁B, hA₂B, hZ₁, hZ₂, hBk₁, hBk₂, hBfg⟩ := exists_sup_subalgebra A₁ A₂ hA₁ hA₂
  exact ⟨B, hA₁B, hA₂B, hZ₁, hZ₂, hBk₁, hBk₂, hBfg, flat_field_of_subalgebra B,
    projQuotientBaseChange_tower_comp A₁ B k I₁,
    projQuotientBaseChange_tower_comp A₂ B k I₂⟩

end SpreadingOutCompatibility

/-! ### 5. Non-degenerate concrete witnesses -/

section ConcreteWitnesses

/-- The smooth projective conic ideal `(X₁ X₀ - X₂²)` is stable under arbitrary ring base
change. -/
theorem homogeneousIdealBaseChange_projConicIdeal (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    homogeneousIdealBaseChange R S (projConicIdeal R) = projConicIdeal S := by
  apply HomogeneousIdeal.ext
  rw [toIdeal_homogeneousIdealBaseChange, projConicIdeal_def R, projConicIdeal_def S,
    Ideal.map_span, Set.image_singleton]
  simp [map_sub, map_mul, map_pow, MvPolynomial.map_X]

private theorem nontrivial_Spec_mvPolynomial_three (R : Type) [CommRing R] [IsDomain R] :
    Nontrivial (Spec (.of (MvPolynomial (Fin 3) R))) := by
  let ev : MvPolynomial (Fin 3) R →+* R := MvPolynomial.eval (0 : Fin 3 → R)
  have hker_prime : (RingHom.ker ev).IsPrime := by
    have : IsDomain (MvPolynomial (Fin 3) R ⧸ RingHom.ker ev) :=
      (RingHom.quotientKerEquivOfSurjective
        (fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.eval_C r⟩)).toMulEquiv.isDomain R
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  refine ⟨⟨RingHom.ker ev, hker_prime⟩, ⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩
  have hmem : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ∈ RingHom.ker ev := by
    simp [RingHom.mem_ker, ev]
  have heq : RingHom.ker ev = ⊥ := congrArg PrimeSpectrum.asIdeal h
  have hzero : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) = 0 :=
    Ideal.mem_bot.mp (heq ▸ hmem)
  exact MvPolynomial.X_ne_zero (0 : Fin 3) hzero

/-- **Concrete arithmetic witness for the projective conic over `ℤ → ℚ → ℝ` and its rank-3 affine
cone.**
1. The projective conic ideal `(X₁ X₀ - X₂²)` base-changes faithfully along `ℤ → ℚ → ℝ`, yielding
   cartesian base-change squares with tower compatibility and a nontrivial real analytification
   `(Proj (projConicIdeal ℝ).quotientGrading).Analytification ℝ`;
2. The rank-3 affine cone `Spec_{Spec ℤ} (Sym 𝒪^{ULift (Fin 3)})` is isomorphic to
   `Spec ℤ[X₀, X₁, X₂]`, is `Nontrivial`, and its base change to `Spec ℚ` is isomorphic to
   `Spec ℚ[X₀, X₁, X₂]` and `Nontrivial`, with its base-change projection matching
   `Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom ℤ ℚ 2).toRingHom)`. -/
private theorem projConicIdeal_tower_and_affineCone_witness :
    let Vℤ := ((relativeSpec (Spec (.of ℤ))).obj
      (op ((symmetricAlgebra (Spec (.of ℤ))).obj
        (QuasicoherentSheaf.free (Spec (.of ℤ)) (ULift.{0} (Fin 3)))))).left
    let fℤℚ : Spec (.of ℚ) ⟶ Spec (.of ℤ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
    let Vℚ := ((relativeSpec (Spec (.of ℚ))).obj
      (op ((symmetricAlgebra (Spec (.of ℚ))).obj
        ((QuasicoherentSheaf.pullback fℤℚ).obj
          (QuasicoherentSheaf.free (Spec (.of ℤ)) (ULift.{0} (Fin 3))))))).left
    homogeneousIdealBaseChange ℤ ℚ (projConicIdeal ℤ) = projConicIdeal ℚ ∧
      homogeneousIdealBaseChange ℚ ℝ (projConicIdeal ℚ) = projConicIdeal ℝ ∧
      homogeneousIdealBaseChange ℤ ℝ (projConicIdeal ℤ) = projConicIdeal ℝ ∧
      Nontrivial ((Proj (projConicIdeal ℝ).quotientGrading).Analytification ℝ) ∧
      IsPullback (projQuotientBaseChange ℤ ℚ (projConicIdeal ℤ))
        (Proj (homogeneousIdealBaseChange ℤ ℚ (projConicIdeal ℤ)).quotientGrading ↘ Spec (.of ℚ))
        (Proj (projConicIdeal ℤ).quotientGrading ↘ Spec (.of ℤ))
        fℤℚ ∧
      IsPullback (projQuotientBaseChange ℚ ℝ (projConicIdeal ℚ))
        (Proj (homogeneousIdealBaseChange ℚ ℝ (projConicIdeal ℚ)).quotientGrading ↘ Spec (.of ℝ))
        (Proj (projConicIdeal ℚ).quotientGrading ↘ Spec (.of ℚ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ))) ∧
      ((eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
          (homogeneousIdealBaseChange_comp (R := ℤ) (S := ℚ) (T := ℝ) (projConicIdeal ℤ)))).inv ≫
        projQuotientBaseChange ℚ ℝ (homogeneousIdealBaseChange ℤ ℚ (projConicIdeal ℤ)) ≫
        projQuotientBaseChange ℤ ℚ (projConicIdeal ℤ) =
        projQuotientBaseChange ℤ ℝ (projConicIdeal ℤ)) ∧
      Nonempty (Vℤ ≅ Spec (.of (MvPolynomial (Fin 3) ℤ))) ∧
      Nontrivial Vℤ ∧
      Nonempty (Vℚ ≅ Spec (.of (MvPolynomial (Fin 3) ℚ))) ∧
      Nontrivial Vℚ ∧
      ((relativeSpecSymmetricAlgebraPullbackFst fℤℚ
          (QuasicoherentSheaf.free (Spec (.of ℤ)) (ULift.{0} (Fin 3)))).left ≫
        (affineConeSpecIso ℤ 2).hom =
        (freeSymAlgPullbackSpecIso ℤ ℚ 3).hom ≫
          Spec.map (CommRingCat.ofHom (mvPolynomialMapGradedHom ℤ ℚ 2).toRingHom)) := by
  intro Vℤ fℤℚ Vℚ
  have hℤ : Nontrivial (Spec (.of (MvPolynomial (Fin 3) ℤ))) :=
    nontrivial_Spec_mvPolynomial_three ℤ
  have hℚ : Nontrivial (Spec (.of (MvPolynomial (Fin 3) ℚ))) :=
    nontrivial_Spec_mvPolynomial_three ℚ
  have hntVℤ : Nontrivial Vℤ := (affineConeSpecIso ℤ 2).hom.homeomorph.surjective.nontrivial
  have hntVℚ : Nontrivial Vℚ :=
    (freeSymAlgPullbackSpecIso ℤ ℚ 3).hom.homeomorph.surjective.nontrivial
  exact ⟨homogeneousIdealBaseChange_projConicIdeal ℤ ℚ,
    homogeneousIdealBaseChange_projConicIdeal ℚ ℝ,
    homogeneousIdealBaseChange_projConicIdeal ℤ ℝ,
    nontrivial_analytification_conic_real,
    isPullback_projQuotientBaseChange ℤ ℚ (projConicIdeal ℤ),
    isPullback_projQuotientBaseChange ℚ ℝ (projConicIdeal ℚ),
    projQuotientBaseChange_tower_comp ℤ ℚ ℝ (projConicIdeal ℤ),
    ⟨affineConeSpecIso ℤ 2⟩,
    hntVℤ,
    ⟨freeSymAlgPullbackSpecIso ℤ ℚ 3⟩,
    hntVℚ,
    affineConeSpecIso_pullbackFst_compat ℤ ℚ 2⟩

end ConcreteWitnesses

end

end PaperLib.AlgebraicGeometry.CartierRelSpecSerreInterop
