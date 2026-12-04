module

public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixBall
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SimilitudeTubeDomain

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General-Signature `GU(r, s)` Unitary Tube Domains, Siegel–Picard Domains, and Matrix Balls

This module develops the bundled general-signature `(r, s) = (s + t, s)` unitary tube domain
`PaperLib.UnitarySimilitude.UnitaryTubeSpace`, its actions by `GUPos (skewTubeForm s γ₀)`,
`U (skewTubeForm s γ₀)`, and the Heisenberg radical `PaperLib.UnitarySimilitude.TubeHeisenberg`,
exact transitivity via Levi and Heisenberg subgroups, the shifted Hermitian upper half-space
coordinate `PaperLib.UnitarySimilitude.shiftedHermitianTau`, the equivalence with the
Siegel–Picard domain `PaperLib.UnitarySimilitude.SiegelPicardDomain`, the explicit `GU(2, 1)`
Picard modular domain `PaperLib.UnitarySimilitude.picardDomain21`, and the generalized Cayley
equivalence with the contractive `(s + t) × s` matrix ball `Complex.matrixBall (s + t) s`.

All results hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitarySimilitude.UnitaryTubeSpace`,
  `PaperLib.UnitarySimilitude.UnitaryTubeSpace.tau`,
  `PaperLib.UnitarySimilitude.UnitaryTubeSpace.w`,
  `PaperLib.UnitarySimilitude.UnitaryTubeSpace.origin`:
  bundled general-signature unitary tube domain and its coordinates.
* `PaperLib.UnitarySimilitude.shiftedHermitianTau`: shifted upper-left coordinate
  `τ + 2⁻¹ • (wᴴ * γ₀⁻¹ * w)` in the Type I Hermitian upper half-space.
* `PaperLib.UnitarySimilitude.tubeGUPosAct`, `PaperLib.UnitarySimilitude.tubeUAct`,
  `PaperLib.UnitarySimilitude.tubeLeviDiagGL`,
  `PaperLib.UnitarySimilitude.unitaryTubeTransitivityElem`:
  `GU^+(S_{γ₀})` and `U(S_{γ₀})` actions and transitivity elements.
* `PaperLib.UnitarySimilitude.TubeHeisenberg`,
  `PaperLib.UnitarySimilitude.TubeHeisenberg.toU`:
  bundled Heisenberg unipotent radical group, unitary embedding, and `MulAction` on
  `PaperLib.UnitarySimilitude.UnitaryTubeSpace`.
* `PaperLib.UnitarySimilitude.siegelPicardKernel`,
  `PaperLib.UnitarySimilitude.skewParamOfPosDef`,
  `PaperLib.UnitarySimilitude.SiegelPicardDomain`,
  `PaperLib.UnitarySimilitude.siegelPicardEquivUnitaryTubeSpace`:
  Siegel–Picard positivity kernel, skew-Hermitian parameter, and equivalence with
  `UnitaryTubeSpace`.
* `PaperLib.UnitarySimilitude.picardDomain21`,
  `PaperLib.UnitarySimilitude.picardDomain21EquivSiegelPicard`:
  explicit `GU(2, 1)` Picard modular domain `{(z, u) : Im(z) - |u|² > 0}` and equivalence
  with `SiegelPicardDomain (s := Fin 1) 1`.
* `PaperLib.UnitarySimilitude.unitaryTubeToBall`,
  `PaperLib.UnitarySimilitude.unitaryTubeFromBall`,
  `PaperLib.UnitarySimilitude.unitaryTubeEquivBall`,
  `PaperLib.UnitarySimilitude.unitaryTubeEquivMatrixBall`:
  generalized Cayley transform and bijection onto contractive rectangular matrix balls.

## Main results

* `PaperLib.UnitarySimilitude.isHermitianUpperHalf_shiftedHermitianTau_iff`:
  characterization `IsInUnitaryTubeDomain γ₀ Z ↔ (shiftedHermitianTau γ₀ Z).IsHermitianUpperHalf`
  via `2 • (shiftedHermitianTau γ₀ Z).hermitianIm = tubeKernel γ₀ Z`.
* `PaperLib.UnitarySimilitude.tubeUAct_unitaryTubeTransitivityElem_origin`,
  `PaperLib.UnitarySimilitude.exists_tubeUAct_eq`:
  exact Heisenberg–Levi transitivity of `U(S_{γ₀})` on `UnitaryTubeSpace`.
* `PaperLib.UnitarySimilitude.TubeHeisenberg.toU_injective`,
  `PaperLib.UnitarySimilitude.tubeHeisenberg_smul_eq`,
  `PaperLib.UnitarySimilitude.tubeUAct_tubeHeisenberg_toU`:
  faithful embedding of `TubeHeisenberg` into `U(S_{γ₀})` and explicit translation action.
* `PaperLib.UnitarySimilitude.tubeKernel_skewParamOfPosDef`,
  `PaperLib.UnitarySimilitude.isHermitianUpperHalf_tau`:
  Siegel–Picard kernel identity and Type I upper half-space inclusion for the `τ`-block.
* `PaperLib.UnitarySimilitude.siegelPicardKernel_finOne_conjTranspose`:
  explicit `GU(2, 1)` kernel identity `(Im(z) - |u|²) • 1`.
* `PaperLib.UnitarySimilitude.posDef_one_sub_conjTranspose_unitaryTubeToBall`:
  generalized Cayley defect identity and ball membership.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS (1997), ISBN 0-8218-0574-6.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs 82, AMS (2000), ISBN 0-8218-2671-9.
* M. Harris, J.-S. Li, and C. M. Skinner, *p-adic L-functions for unitary Shimura varieties I*,
  Doc. Math. Extra Vol. Coates (2006), 393–464.

## Tags

unitary tube domain, Siegel–Picard domain, Heisenberg group, Picard modular domain,
Cayley transform, bounded symmetric domain
-/

public section

open Matrix UnitarySimilitude
open PaperLib.UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.UnitarySimilitude

/-! ### 1. Bundled Unitary Tube Space `UnitaryTubeSpace γ₀` and Shifted Coordinate -/

/-- Bundled general-signature `(r, s) = (s + t, s)` unitary tube (Siegel–Picard) domain
`D_{r,s}(γ₀)` attached to `γ₀ : GL t ℂ` with `-i γ₀ > 0`. -/
@[ext]
structure UnitaryTubeSpace {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) where
  /-- Underlying `(s ⊕ t) × s` complex matrix `Z = col(τ, w)`. -/
  val : Matrix (s ⊕ t) s ℂ
  /-- Positivity `IsInUnitaryTubeDomain γ₀ val`. -/
  isIn_domain : IsInUnitaryTubeDomain γ₀ val

namespace UnitaryTubeSpace

variable {s t : Type*} [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}

attribute [coe] UnitaryTubeSpace.val

instance instCoeOut : CoeOut (UnitaryTubeSpace (s := s) γ₀) (Matrix (s ⊕ t) s ℂ) :=
  ⟨UnitaryTubeSpace.val⟩

@[simp, norm_cast]
theorem coe_inj {Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀} :
    (Z₁ : Matrix (s ⊕ t) s ℂ) = (Z₂ : Matrix (s ⊕ t) s ℂ) ↔ Z₁ = Z₂ :=
  UnitaryTubeSpace.ext_iff.symm

theorem posDef_kernel (Z : UnitaryTubeSpace (s := s) γ₀) : (tubeKernel γ₀ Z.val).PosDef :=
  isInUnitaryTubeDomain_iff.mp Z.isIn_domain

/-- Top `s × s` matrix block `τ` of `Z : UnitaryTubeSpace γ₀`. -/
def tau (Z : UnitaryTubeSpace (s := s) γ₀) : Matrix s s ℂ := tubeTau Z.val

/-- Bottom `t × s` matrix block `w` of `Z : UnitaryTubeSpace γ₀`. -/
def w (Z : UnitaryTubeSpace (s := s) γ₀) : Matrix t s ℂ := tubeW Z.val

@[simp]
theorem tubePoint_tau_w (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubePoint Z.tau Z.w = Z.val := tubePoint_tubeTau_tubeW Z.val

/-- Canonical origin `(i I_s, 0)` of `UnitaryTubeSpace γ₀`. -/
def origin (s : Type*) [DecidableEq s] (γ₀ : GL t ℂ) : UnitaryTubeSpace (s := s) γ₀ where
  val := tubePoint (Complex.I • (1 : Matrix s s ℂ)) 0
  isIn_domain := by
    rw [isInUnitaryTubeDomain_iff, tubeKernel_tubePoint]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_one, neg_smul, Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero]
    have h2 : Complex.I • (-(Complex.I • (1 : Matrix s s ℂ)) - Complex.I • 1) =
        (2 : Matrix s s ℂ) := by
      rw [show (2 : Matrix s s ℂ) = 1 + 1 by norm_num]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq,
          Matrix.add_apply, smul_eq_mul]
        linear_combination -2 * Complex.I_mul_I
      · simp [hij]
    rw [h2]
    exact Matrix.PosDef.ofNat 2

instance instInhabited [DecidableEq s] : Inhabited (UnitaryTubeSpace (s := s) γ₀) :=
  ⟨origin s γ₀⟩

@[simp]
theorem val_origin [DecidableEq s] :
    (origin s γ₀).val = tubePoint (Complex.I • (1 : Matrix s s ℂ)) 0 := by rfl

theorem isInUnitaryTubeDomain (Z : UnitaryTubeSpace (s := s) γ₀) :
    IsInUnitaryTubeDomain γ₀ Z.val := Z.isIn_domain

/-- Constructs `UnitaryTubeSpace γ₀` from `IsInUnitaryTubeDomain γ₀ Z`. -/
def ofIsInUnitaryTubeDomain {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z) :
    UnitaryTubeSpace (s := s) γ₀ := ⟨Z, hZ⟩

@[simp]
theorem val_ofIsInUnitaryTubeDomain {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z) :
    (ofIsInUnitaryTubeDomain hZ).val = Z := by rfl

end UnitaryTubeSpace

section ShiftedHermitianTau

variable {s t : Type*} [Fintype t] [DecidableEq t]

/-- When `(-i γ₀).PosDef`, `γ₀` is skew-Hermitian (`γ₀ᴴ = -γ₀`). -/
theorem conjTranspose_eq_neg_of_posDef_neg_I_smul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ) := by
  have hH := hγ_pos.isHermitian.eq
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg] at hH
  have hm := congrArg (-Complex.I • ·) hH
  simp only [smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul] at hm
  exact hm

private lemma conjTranspose_inv_eq_neg_of_skew {γ₀ : GL t ℂ}
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) :
    (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ = -((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) := by
  have h1 : ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * (γ₀ : Matrix t t ℂ) = 1 := Units.inv_mul γ₀
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hγ, Matrix.neg_mul] at h2
  have h3 : (γ₀ : Matrix t t ℂ) * (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ = -1 := by
    simpa using congrArg Neg.neg h2
  calc (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ
      = ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) *
          ((γ₀ : Matrix t t ℂ) * (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = -((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) := by rw [h3, Matrix.mul_neg, Matrix.mul_one]

/-- Shifted upper-left coordinate `τ + 2⁻¹ • (wᴴ * γ₀⁻¹ * w)` of `Z = col(τ, w)`. -/
noncomputable def shiftedHermitianTau (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) : Matrix s s ℂ :=
  tubeTau Z + (2⁻¹ : ℂ) • ((tubeW Z)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z)

theorem shiftedHermitianTau_def (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    shiftedHermitianTau γ₀ Z =
      tubeTau Z + (2⁻¹ : ℂ) • ((tubeW Z)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) := by
  rfl

@[simp]
theorem shiftedHermitianTau_tubePoint (γ₀ : GL t ℂ) (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    shiftedHermitianTau γ₀ (tubePoint τ w) =
      τ + (2⁻¹ : ℂ) • (wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w) := by
  rw [shiftedHermitianTau_def, tubeTau_tubePoint, tubeW_tubePoint]

/-- Fundamental identity `2 • (shiftedHermitianTau γ₀ Z).hermitianIm = tubeKernel γ₀ Z`
whenever `-i γ₀ > 0`. -/
theorem two_smul_hermitianIm_shiftedHermitianTau {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ) :
    (2 : ℂ) • (shiftedHermitianTau γ₀ Z).hermitianIm = tubeKernel γ₀ Z := by
  have hγinv := conjTranspose_inv_eq_neg_of_skew (conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos)
  set τ := tubeTau Z
  set w := tubeW Z
  set σ : Matrix t t ℂ := ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)
  have hconj : (shiftedHermitianTau γ₀ Z)ᴴ = τᴴ - (2⁻¹ : ℂ) • (wᴴ * σ * w) := by
    rw [shiftedHermitianTau_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hγinv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc,
      τ, w, σ]
  rw [hermitianIm_def, smul_smul,
    show (2 : ℂ) * (2 * Complex.I)⁻¹ = -Complex.I by norm_num [Complex.ext_iff],
    hconj, shiftedHermitianTau_def, tubeKernel_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.mul_assoc, τ, w, σ]
  ring

/-- `Z` lies in `IsInUnitaryTubeDomain γ₀` if and only if `shiftedHermitianTau γ₀ Z` lies in the
Type I Hermitian upper half-space `IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_shiftedHermitianTau_iff {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ) :
    IsInUnitaryTubeDomain γ₀ Z ↔ (shiftedHermitianTau γ₀ Z).IsHermitianUpperHalf := by
  rw [isInUnitaryTubeDomain_iff, isHermitianUpperHalf_iff,
    ← two_smul_hermitianIm_shiftedHermitianTau hγ_pos Z,
    show (2 : ℂ) • (shiftedHermitianTau γ₀ Z).hermitianIm =
      (2 : ℝ) • (shiftedHermitianTau γ₀ Z).hermitianIm by
      rw [← Complex.coe_smul (2 : ℝ)]; norm_num]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul two_pos⟩
  have h' := h.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2))
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h'

end ShiftedHermitianTau

/-! ### 2. `GU^+(S_{γ₀})` Action and Heisenberg–Levi Transitivity -/

section TubeGUPosAction

variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Bundled action of `GUPos (skewTubeForm s γ₀)` on `UnitaryTubeSpace γ₀` when `-i γ₀ > 0`. -/
noncomputable def tubeGUPosAct [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    UnitaryTubeSpace (s := s) γ₀ :=
  UnitaryTubeSpace.ofIsInUnitaryTubeDomain <|
    isInUnitaryTubeDomain_tubeAct hγ_pos Z.isIn_domain (similitudeReal_pos g)
      (by
        rw [isUnitarySimilitude_iff, ofReal_similitudeReal]
        exact mul_form_mul_conjTranspose g.1)

@[simp, grind =]
theorem val_tubeGUPosAct [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeGUPosAct hγ_pos g Z).val =
      tubeAct (g.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z.val := by rfl

@[simp]
theorem tubeGUPosAct_one [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeGUPosAct hγ_pos 1 Z = Z := by
  ext1; rw [val_tubeGUPosAct]; exact tubeAct_one Z.val

@[simp]
theorem tubeGUPosAct_mul [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g₁ g₂ : GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeGUPosAct hγ_pos (g₁ * g₂) Z = tubeGUPosAct hγ_pos g₁ (tubeGUPosAct hγ_pos g₂ Z) := by
  ext1; simp only [val_tubeGUPosAct]
  have h₁ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (g₁.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) ((similitudeReal g₁ : ℝ) : ℂ) := by
    rw [isUnitarySimilitude_iff, ofReal_similitudeReal]; exact mul_form_mul_conjTranspose g₁.1
  have h₂ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (g₂.1.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) ((similitudeReal g₂ : ℝ) : ℂ) := by
    rw [isUnitarySimilitude_iff, ofReal_similitudeReal]; exact mul_form_mul_conjTranspose g₂.1
  exact tubeAct_mul hγ_pos Z.isIn_domain (similitudeReal_pos g₁) (similitudeReal_pos g₂) h₁ h₂

/-- Bundled action of `U (skewTubeForm s γ₀)` on `UnitaryTubeSpace γ₀`. -/
noncomputable def tubeUAct {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    UnitaryTubeSpace (s := s) γ₀ :=
  UnitaryTubeSpace.ofIsInUnitaryTubeDomain <|
    isInUnitaryTubeDomain_tubeAct hγ_pos Z.isIn_domain one_pos
      (by rw [isUnitarySimilitude_iff, Complex.ofReal_one, one_smul]; exact mem_U_iff.mp g.2)

@[simp, grind =]
theorem val_tubeUAct {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeUAct hγ_pos g Z).val =
      tubeAct (g.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z.val := by rfl

@[simp]
theorem tubeUAct_one {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeUAct hγ_pos 1 Z = Z := by
  ext1; rw [val_tubeUAct]; exact tubeAct_one Z.val

@[simp]
theorem tubeUAct_mul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g₁ g₂ : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeUAct hγ_pos (g₁ * g₂) Z = tubeUAct hγ_pos g₁ (tubeUAct hγ_pos g₂ Z) := by
  ext1; simp only [val_tubeUAct]
  exact tubeAct_mul hγ_pos Z.isIn_domain one_pos one_pos
    (by rw [isUnitarySimilitude_iff, Complex.ofReal_one, one_smul]; exact mem_U_iff.mp g₁.2)
    (by rw [isUnitarySimilitude_iff, Complex.ofReal_one, one_smul]; exact mem_U_iff.mp g₂.2)

theorem tubeUAct_eq_tubeGUPosAct [Nonempty s] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (g : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeUAct hγ_pos g Z = tubeGUPosAct hγ_pos (uToGUPos _ g) Z := by
  ext1; rw [val_tubeUAct, val_tubeGUPosAct, coe_uToGUPos]

/-- Action of the Heisenberg unipotent matrix `tubeHeisenbergMat γ₀ w₀ z₀` on `tubePoint τ w`. -/
@[simp]
theorem tubeAct_tubeHeisenbergMat (γ₀ : GL t ℂ) (w₀ : Matrix t s ℂ) (z₀ : Matrix s s ℂ)
    (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeAct (tubeHeisenbergMat γ₀ w₀ z₀) (tubePoint τ w) =
      tubePoint
        (τ - w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w + z₀ -
          (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))
        (w + w₀) := by
  have hmu : tubeMu (tubeHeisenbergMat γ₀ w₀ z₀) (tubePoint τ w) = 1 := by
    rw [tubeMu_def, tubeHeisenbergMat_def]; simp
  rw [tubeAct_def, hmu, inv_one, Matrix.mul_one, tubeHeisenbergMat_def, tubePoint_def,
    tubePoint_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, fromBlocks_mul_tubeCol,
    tubeCol_add]
  congr 1
  · simp [invOf_eq_inv, Matrix.mul_assoc]; abel_nf
  · simp [add_comm]

/-- Diagonal Levi matrix `diag(A, I_t, (A⁻¹)ᴴ) ∈ GL ((s ⊕ t) ⊕ s) ℂ`. -/
def tubeLeviDiagGL (A : GL s ℂ) : GL ((s ⊕ t) ⊕ s) ℂ where
  val := Matrix.fromBlocks (Matrix.fromBlocks (A : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ)) 0 0
    (((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ)
  inv :=
    Matrix.fromBlocks (Matrix.fromBlocks ((A⁻¹ : GL s ℂ) : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ))
      0 0 ((A : Matrix s s ℂ)ᴴ)
  val_inv := by
    rw [← Matrix.fromBlocks_one (l := s ⊕ t) (m := s), Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one (l := s) (m := t), Matrix.fromBlocks_multiply,
      ← Matrix.conjTranspose_mul]
    simp
  inv_val := by
    rw [← Matrix.fromBlocks_one (l := s ⊕ t) (m := s), Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one (l := s) (m := t), Matrix.fromBlocks_multiply,
      ← Matrix.conjTranspose_mul]
    simp

private lemma tubeLeviDiagGL_mem_U (γ₀ : Matrix t t ℂ) (A : GL s ℂ) :
    tubeLeviDiagGL (t := t) A ∈ U (skewTubeForm s γ₀) := by
  rw [mem_U_iff, skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    show (tubeLeviDiagGL (t := t) A : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) =
      Matrix.fromBlocks (Matrix.fromBlocks (A : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ)) 0 0
        (((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ) from rfl]
  have hAA : (A : Matrix s s ℂ) * ((A⁻¹ : GL s ℂ) : Matrix s s ℂ) = 1 := Units.mul_inv A
  have hAA' : (((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ) * (A : Matrix s s ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAA, Matrix.conjTranspose_one]
  have h12 : Matrix.fromBlocks (A : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ) *
      (-tubeCol (1 : Matrix s s ℂ) 0) * ((A⁻¹ : GL s ℂ) : Matrix s s ℂ) = -tubeCol 1 0 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, fromBlocks_mul_tubeCol, Matrix.mul_one, Matrix.one_mul,
      tubeCol_mul]
    simp
  have h21 : (((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ) * tubeRow (1 : Matrix s s ℂ) 0 *
      (Matrix.fromBlocks (A : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ))ᴴ = tubeRow 1 0 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
      mul_tubeRow, Matrix.mul_one, Matrix.mul_zero, tubeRow_mul_fromBlocks, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, hAA']
    simp
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.conjTranspose_conjTranspose, h12, h21]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

/-- Action of a Levi matrix `tubeLeviDiagGL A` on `tubePoint τ w`. -/
@[simp]
theorem tubeAct_tubeLeviDiagGL (A : GL s ℂ) (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeAct (tubeLeviDiagGL (t := t) A : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
        (tubePoint τ w) =
      tubePoint ((A : Matrix s s ℂ) * τ * (A : Matrix s s ℂ)ᴴ) (w * (A : Matrix s s ℂ)ᴴ) := by
  have hinv : ((((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ)⁻¹) = (A : Matrix s s ℂ)ᴴ := by
    refine inv_eq_left_inv ?_
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [tubeAct_def, tubeMu_def, tubePoint_def]
  change (Matrix.fromBlocks (A : Matrix s s ℂ) 0 0 (1 : Matrix t t ℂ) * tubeCol τ w + 0) *
      (0 * tubeCol τ w + (((A⁻¹ : GL s ℂ) : Matrix s s ℂ)ᴴ))⁻¹ = _
  rw [Matrix.zero_mul, zero_add, add_zero, hinv, fromBlocks_mul_tubeCol, Matrix.one_mul,
    tubeCol_mul]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc, ← tubePoint_def]

/-- Explicit element of `U (skewTubeForm s γ₀)` transporting `UnitaryTubeSpace.origin s γ₀`
to `Z`. -/
noncomputable def unitaryTubeTransitivityElem {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    U (skewTubeForm s (γ₀ : Matrix t t ℂ)) :=
  let hγ_skew := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
  let A := posDefSqrtGL (Z.posDef_kernel.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2)))
  let gL : U (skewTubeForm s (γ₀ : Matrix t t ℂ)) :=
    ⟨tubeLeviDiagGL (t := t) A, tubeLeviDiagGL_mem_U _ A⟩
  let z₀ := (2⁻¹ : ℂ) • (Z.tau + Z.tauᴴ)
  have hz₀ : z₀ᴴ = z₀ := by
    simp only [z₀, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    rw [show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num, add_comm]
  tubeHeisenbergToU hγ_skew Z.w hz₀ * gL

/-- `unitaryTubeTransitivityElem hγ_pos Z` maps `UnitaryTubeSpace.origin s γ₀` to `Z`. -/
@[simp]
theorem tubeUAct_unitaryTubeTransitivityElem_origin {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeUAct hγ_pos (unitaryTubeTransitivityElem hγ_pos Z) (UnitaryTubeSpace.origin s γ₀) = Z := by
  ext1
  rw [unitaryTubeTransitivityElem, tubeUAct_mul, val_tubeUAct, val_tubeUAct,
    UnitaryTubeSpace.val_origin]
  dsimp only
  rw [coe_tubeHeisenbergToU_val, tubeAct_tubeLeviDiagGL, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.zero_mul, posDefSqrtGL_mul_conjTranspose, ← Complex.coe_smul]
  rw [tubeAct_tubeHeisenbergMat, Matrix.mul_zero, sub_zero, zero_add]
  conv_rhs => rw [← Z.tubePoint_tau_w]
  apply congrArg (tubePoint · Z.w)
  rw [tubeKernel_def, UnitaryTubeSpace.tau, UnitaryTubeSpace.w]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul]
  rw [show Complex.I * ((2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) by norm_num [Complex.ext_iff]]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- `U (skewTubeForm s γ₀)` acts transitively on `UnitaryTubeSpace γ₀`. -/
theorem exists_tubeUAct_eq {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    ∃ g : U (skewTubeForm s (γ₀ : Matrix t t ℂ)), tubeUAct hγ_pos g Z₁ = Z₂ := by
  let g₁ := unitaryTubeTransitivityElem hγ_pos Z₁
  let g₂ := unitaryTubeTransitivityElem hγ_pos Z₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [tubeUAct_mul]
  have h1 : tubeUAct hγ_pos g₁⁻¹ Z₁ = UnitaryTubeSpace.origin s γ₀ := by
    calc tubeUAct hγ_pos g₁⁻¹ Z₁
        = tubeUAct hγ_pos g₁⁻¹ (tubeUAct hγ_pos g₁ (UnitaryTubeSpace.origin s γ₀)) := by
            rw [tubeUAct_unitaryTubeTransitivityElem_origin]
      _ = tubeUAct hγ_pos (g₁⁻¹ * g₁) (UnitaryTubeSpace.origin s γ₀) := by rw [← tubeUAct_mul]
      _ = UnitaryTubeSpace.origin s γ₀ := by rw [inv_mul_cancel, tubeUAct_one]
  rw [h1, tubeUAct_unitaryTubeTransitivityElem_origin]

end TubeGUPosAction

section TubeHeisenbergGroup

/-- Bundled Heisenberg unipotent radical `N_H(s, γ₀)` attached to a skew-Hermitian matrix
`γ₀ : GL t ℂ` (`γ₀ᴴ = -γ₀`), consisting of pairs `(w, z) ∈ M_{t × s}(ℂ) × M_s(ℂ)` with
Hermitian central coordinate `zᴴ = z`. -/
@[ext]
structure TubeHeisenberg (s : Type*) {t : Type*} [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)) where
  /-- Matrix-valued Heisenberg vector coordinate `w ∈ M_{t × s}(ℂ)`. -/
  w : Matrix t s ℂ
  /-- Hermitian central coordinate `z ∈ M_s(ℂ)`. -/
  z : Matrix s s ℂ
  /-- Hermiticity of the central coordinate `z`. -/
  hz : z.IsHermitian

namespace TubeHeisenberg

section Group

variable {s t : Type*} [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
  {hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)}

/-- The Heisenberg central cocycle `2⁻¹ • (w₂ᴴ * γ₀⁻¹ * w₁ - w₁ᴴ * γ₀⁻¹ * w₂)` is Hermitian
whenever `γ₀ᴴ = -γ₀`. -/
theorem isHermitian_cocycle
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ))
    (w₁ w₂ : Matrix t s ℂ) :
    ((2⁻¹ : ℂ) • (w₂ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₁ -
      w₁ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₂)).IsHermitian := by
  have hγinv := conjTranspose_inv_eq_neg_of_skew hγ
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
    show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hγinv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  ring

/-- Group structure on `TubeHeisenberg s hγ` with multiplication
`(w₁, z₁) * (w₂, z₂) = (w₁ + w₂, z₁ + z₂ + 2⁻¹ • (w₂ᴴ * γ₀⁻¹ * w₁ - w₁ᴴ * γ₀⁻¹ * w₂))`. -/
noncomputable instance instGroup : Group (TubeHeisenberg s hγ) where
  one := ⟨0, 0, Matrix.isHermitian_zero⟩
  mul a b :=
    { w := a.w + b.w
      z := a.z + b.z + (2⁻¹ : ℂ) • (b.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w -
        a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * b.w)
      hz := (a.hz.add b.hz).add (isHermitian_cocycle hγ a.w b.w) }
  inv a := ⟨-a.w, -a.z, a.hz.neg⟩
  mul_assoc a b c := by
    refine TubeHeisenberg.ext (add_assoc a.w b.w c.w) ?_
    change a.z + b.z + (2⁻¹ : ℂ) • (b.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w -
        a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * b.w) + c.z +
        (2⁻¹ : ℂ) • (c.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * (a.w + b.w) -
          (a.w + b.w)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * c.w) =
      a.z + (b.z + c.z + (2⁻¹ : ℂ) • (c.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * b.w -
        b.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * c.w)) +
        (2⁻¹ : ℂ) • ((b.w + c.w)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w -
          a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * (b.w + c.w))
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub,
      Matrix.mul_assoc]
    abel
  one_mul a := by
    refine TubeHeisenberg.ext (zero_add a.w) ?_
    change 0 + a.z + (2⁻¹ : ℂ) • (a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * 0 -
      (0 : Matrix t s ℂ)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w) = a.z
    simp
  mul_one a := by
    refine TubeHeisenberg.ext (add_zero a.w) ?_
    change a.z + 0 + (2⁻¹ : ℂ) • ((0 : Matrix t s ℂ)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w -
      a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * 0) = a.z
    simp
  inv_mul_cancel a := by
    refine TubeHeisenberg.ext (neg_add_cancel a.w) ?_
    change -a.z + a.z + (2⁻¹ : ℂ) • (a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * (-a.w) -
      (-a.w)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w) = 0
    simp only [Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, sub_self, smul_zero,
      neg_add_cancel, add_zero]

noncomputable instance instInhabited : Inhabited (TubeHeisenberg s hγ) := ⟨1⟩

@[simp]
theorem one_w : (1 : TubeHeisenberg s hγ).w = 0 := by rfl

@[simp]
theorem one_z : (1 : TubeHeisenberg s hγ).z = 0 := by rfl

@[simp, grind =]
theorem mul_w (a b : TubeHeisenberg s hγ) : (a * b).w = a.w + b.w := by rfl

@[simp, grind =]
theorem mul_z (a b : TubeHeisenberg s hγ) :
    (a * b).z = a.z + b.z + (2⁻¹ : ℂ) • (b.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * a.w -
      a.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * b.w) := by rfl

@[simp]
theorem inv_w (a : TubeHeisenberg s hγ) : a⁻¹.w = -a.w := by rfl

@[simp]
theorem inv_z (a : TubeHeisenberg s hγ) : a⁻¹.z = -a.z := by rfl

end Group

section Homomorphism

variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
  {γ₀ : GL t ℂ} {hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)}

/-- Unitary embedding `TubeHeisenberg s hγ →* U (skewTubeForm s γ₀)` via
`tubeHeisenbergToU`. -/
noncomputable def toU : TubeHeisenberg s hγ →* U (skewTubeForm s (γ₀ : Matrix t t ℂ)) where
  toFun n := tubeHeisenbergToU hγ n.w n.hz.eq
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change ((tubeHeisenbergToU hγ (0 : Matrix t s ℂ) Matrix.isHermitian_zero.eq).1 :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) = 1
    rw [coe_tubeHeisenbergToU_val, tubeHeisenbergMat_zero]
  map_mul' a b := by
    apply Subtype.ext; apply Units.ext
    change ((tubeHeisenbergToU hγ (a * b).w (a * b).hz.eq).1 :
        Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) =
      ((tubeHeisenbergToU hγ a.w a.hz.eq).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) *
        ((tubeHeisenbergToU hγ b.w b.hz.eq).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    rw [coe_tubeHeisenbergToU_val, coe_tubeHeisenbergToU_val, coe_tubeHeisenbergToU_val,
      tubeHeisenbergMat_mul]
    simp only [mul_w, mul_z, invOf_eq_inv]

theorem toU_eq_tubeHeisenbergToU (n : TubeHeisenberg s hγ) :
    toU n = tubeHeisenbergToU hγ n.w n.hz.eq := by
  rfl

@[simp]
theorem coe_toU_val (n : TubeHeisenberg s hγ) :
    ((toU n).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) = tubeHeisenbergMat γ₀ n.w n.z := by
  rw [toU_eq_tubeHeisenbergToU, coe_tubeHeisenbergToU_val]

/-- `TubeHeisenberg.toU` is injective. -/
theorem toU_injective : Function.Injective (toU (s := s) (hγ := hγ)) := by
  intro a b h
  have hval : ((toU a).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) =
      ((toU b).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) :=
    congrArg (fun g : U (skewTubeForm s (γ₀ : Matrix t t ℂ)) ↦
      (g.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)) h
  rw [coe_toU_val, coe_toU_val] at hval
  have h12 := congrArg Matrix.toBlocks₁₂ hval
  simp only [tubeHeisenbergMat_def, Matrix.toBlocks_fromBlocks₁₂, tubeCol_inj] at h12
  ext i j
  · exact congrFun (congrFun h12.2 i) j
  · have hz := h12.1
    rw [h12.2, invOf_eq_inv] at hz
    have hz' := congrArg (· + (2⁻¹ : ℂ) • (b.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * b.w)) hz
    simp only [sub_add_cancel] at hz'
    exact congrFun (congrFun hz' i) j

end Homomorphism

end TubeHeisenberg

section TubeHeisenbergAction

variable {s t : Type*} [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
  {hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ)}

/-- Heisenberg translations preserve the unitary tube positivity kernel `tubeKernel γ₀`. -/
theorem tubeKernel_tubePoint_heisenberg_eq
    (hγ : (γ₀ : Matrix t t ℂ)ᴴ = -(γ₀ : Matrix t t ℂ))
    (w₀ : Matrix t s ℂ) {z₀ : Matrix s s ℂ} (hz₀ : z₀.IsHermitian)
    (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeKernel γ₀ (tubePoint
      (τ - w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w + z₀ -
        (2⁻¹ : ℂ) • (w₀ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w₀))
      (w + w₀)) =
      tubeKernel γ₀ (tubePoint τ w) := by
  have hγinv := conjTranspose_inv_eq_neg_of_skew hγ
  rw [tubeKernel_tubePoint, tubeKernel_tubePoint]
  congr 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num, hz₀.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hγinv,
    Matrix.conjTranspose_add]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Matrix.mul_assoc]
  ring

/-- Bundled Heisenberg translation action of `TubeHeisenberg s hγ` on `UnitaryTubeSpace γ₀`. -/
noncomputable def tubeHeisenbergAct (n : TubeHeisenberg s hγ)
    (Z : UnitaryTubeSpace (s := s) γ₀) : UnitaryTubeSpace (s := s) γ₀ :=
  UnitaryTubeSpace.ofIsInUnitaryTubeDomain <| by
    rw [isInUnitaryTubeDomain_iff,
      tubeKernel_tubePoint_heisenberg_eq hγ n.w n.hz Z.tau Z.w,
      ← isInUnitaryTubeDomain_iff, Z.tubePoint_tau_w]
    exact Z.isIn_domain

theorem val_tubeHeisenbergAct (n : TubeHeisenberg s hγ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (tubeHeisenbergAct n Z).val = tubePoint
      (Z.tau - n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w + n.z -
        (2⁻¹ : ℂ) • (n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * n.w))
      (Z.w + n.w) := by
  rw [tubeHeisenbergAct, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain]

/-- Left action of `TubeHeisenberg s hγ` on `UnitaryTubeSpace γ₀`. -/
noncomputable instance instMulActionTubeHeisenbergUnitaryTubeSpace :
    MulAction (TubeHeisenberg s hγ) (UnitaryTubeSpace (s := s) γ₀) where
  smul := tubeHeisenbergAct
  one_smul Z := by
    ext1
    change (tubeHeisenbergAct 1 Z).val = Z.val
    rw [val_tubeHeisenbergAct]
    simp [TubeHeisenberg.one_w, TubeHeisenberg.one_z]
  mul_smul n₁ n₂ Z := by
    ext1
    change (tubeHeisenbergAct (n₁ * n₂) Z).val =
      (tubeHeisenbergAct n₁ (tubeHeisenbergAct n₂ Z)).val
    rw [val_tubeHeisenbergAct, val_tubeHeisenbergAct]
    congr 1
    · ext i j
      simp only [TubeHeisenberg.mul_w, TubeHeisenberg.mul_z, UnitaryTubeSpace.tau,
        UnitaryTubeSpace.w, val_tubeHeisenbergAct, tubeTau_tubePoint, tubeW_tubePoint,
        Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      ring
    · simp only [TubeHeisenberg.mul_w, UnitaryTubeSpace.w, val_tubeHeisenbergAct, tubeW_tubePoint,
        add_assoc]
      rw [add_comm n₂.w n₁.w]

/-- Explicit Heisenberg translation formula on `UnitaryTubeSpace γ₀`:
`n(w₀, z₀) • (τ, w) = (τ - w₀ᴴ γ₀⁻¹ w + z₀ - (1/2) w₀ᴴ γ₀⁻¹ w₀, w + w₀)`. -/
@[simp, grind =]
theorem tubeHeisenberg_smul_eq (n : TubeHeisenberg s hγ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (n • Z).val = tubePoint
      (Z.tau - n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w + n.z -
        (2⁻¹ : ℂ) • (n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * n.w))
      (Z.w + n.w) := by
  rw [show n • Z = tubeHeisenbergAct n Z from rfl, val_tubeHeisenbergAct]

@[simp]
theorem tubeHeisenberg_smul_tau (n : TubeHeisenberg s hγ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (n • Z).tau = Z.tau - n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w + n.z -
      (2⁻¹ : ℂ) • (n.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * n.w) := by
  rw [UnitaryTubeSpace.tau, tubeHeisenberg_smul_eq, tubeTau_tubePoint]

@[simp]
theorem tubeHeisenberg_smul_w (n : TubeHeisenberg s hγ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (n • Z).w = Z.w + n.w := by
  rw [UnitaryTubeSpace.w, tubeHeisenberg_smul_eq, tubeW_tubePoint]

/-- `TubeHeisenberg` action preserves the positivity kernel `tubeKernel γ₀ Z` identically. -/
theorem tubeKernel_tubeHeisenberg_smul (n : TubeHeisenberg s hγ)
    (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeKernel γ₀ (n • Z).val = tubeKernel γ₀ Z.val := by
  rw [tubeHeisenberg_smul_eq, tubeKernel_tubePoint_heisenberg_eq hγ n.w n.hz Z.tau Z.w,
    Z.tubePoint_tau_w]

/-- Compatibility of `TubeHeisenberg.smul` with the unitary action `tubeUAct` via
`TubeHeisenberg.toU`. -/
theorem tubeUAct_tubeHeisenberg_toU [Fintype s] [DecidableEq s]
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (n : TubeHeisenberg s hγ) (Z : UnitaryTubeSpace (s := s) γ₀) :
    tubeUAct hγ_pos (TubeHeisenberg.toU n) Z = n • Z := by
  ext1
  rw [val_tubeUAct, TubeHeisenberg.coe_toU_val, ← Z.tubePoint_tau_w, tubeAct_tubeHeisenbergMat,
    tubeHeisenberg_smul_eq]

end TubeHeisenbergAction

end TubeHeisenbergGroup

/-! ### 3. Siegel–Picard Domain Equivalence -/

section SiegelPicard

/-- Siegel-Picard kernel `(2i)⁻¹(Z - Z^*) - w T₀ w^*` for `Z : Matrix s s ℂ`, `w : Matrix s t ℂ`,
and `T₀ : Matrix t t ℂ`. -/
noncomputable def siegelPicardKernel {s t : Type*} [Fintype t] (T₀ : Matrix t t ℂ)
    (Z : Matrix s s ℂ) (w : Matrix s t ℂ) : Matrix s s ℂ :=
  Z.hermitianIm - w * T₀ * wᴴ

theorem siegelPicardKernel_def {s t : Type*} [Fintype t] (T₀ : Matrix t t ℂ)
    (Z : Matrix s s ℂ) (w : Matrix s t ℂ) :
    siegelPicardKernel T₀ Z w = Z.hermitianIm - w * T₀ * wᴴ := by rfl

/-- Skew-Hermitian form parameter `γ₀(T₀) = (i / 2) • T₀⁻¹` associated to a positive-definite
matrix `T₀ : Matrix t t ℂ`. -/
noncomputable def skewParamOfPosDef {t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef) : GL t ℂ :=
  Units.map (Matrix.scalar t).toMonoidHom (Units.mk0 (Complex.I / 2) (by simp)) * hT₀.isUnit.unit⁻¹

@[simp]
theorem coe_skewParamOfPosDef {t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef) :
    (skewParamOfPosDef hT₀ : Matrix t t ℂ) = (Complex.I / 2) • T₀⁻¹ := by
  change (Matrix.scalar t (Complex.I / 2)) * ((hT₀.isUnit.unit⁻¹ : GL t ℂ) : Matrix t t ℂ) = _
  have hsc : Matrix.scalar t (Complex.I / 2) = (Complex.I / 2) • (1 : Matrix t t ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar, hij]
  rw [hsc, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  exact (Matrix.inv_eq_right_inv (by
    change ((hT₀.isUnit.unit * hT₀.isUnit.unit⁻¹ : GL t ℂ) : Matrix t t ℂ) = 1
    rw [mul_inv_cancel, Units.val_one])).symm

/-- `-i • γ₀(T₀) = (1/2) • T₀⁻¹` is Hermitian positive definite whenever `T₀` is positive
definite. -/
theorem posDef_neg_I_smul_skewParamOfPosDef {t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef) :
    (-Complex.I • (skewParamOfPosDef hT₀ : Matrix t t ℂ)).PosDef := by
  have hscalar : (-Complex.I) * (Complex.I / 2) = ((2⁻¹ : ℝ) : ℂ) := by
    calc (-Complex.I) * (Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
  rw [coe_skewParamOfPosDef, smul_smul, hscalar, Complex.coe_smul]
  exact hT₀.inv.smul (by norm_num)

/-- Exact identification `tubeKernel γ₀(T₀) (col(Z, wᴴ)) = 2 • siegelPicardKernel T₀ Z w`. -/
theorem tubeKernel_skewParamOfPosDef {s t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef) (Z : Matrix s s ℂ) (w : Matrix s t ℂ) :
    tubeKernel (skewParamOfPosDef hT₀) (tubePoint Z wᴴ) =
      (2 : ℂ) • siegelPicardKernel T₀ Z w := by
  have hdet : IsUnit T₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hT₀.isUnit
  have hγ_mul : (skewParamOfPosDef hT₀ : Matrix t t ℂ) * ((-2 * Complex.I) • T₀) = 1 := by
    rw [coe_skewParamOfPosDef, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (Complex.I / 2) * (-2 * Complex.I) = 1 by
        calc (Complex.I / 2) * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg],
      one_smul, Matrix.nonsing_inv_mul _ hdet]
  have hγinv : (((skewParamOfPosDef hT₀)⁻¹ : GL t ℂ) : Matrix t t ℂ) = (-2 * Complex.I) • T₀ := by
    calc (((skewParamOfPosDef hT₀)⁻¹ : GL t ℂ) : Matrix t t ℂ)
        = (((skewParamOfPosDef hT₀)⁻¹ : GL t ℂ) : Matrix t t ℂ) *
            ((skewParamOfPosDef hT₀ : Matrix t t ℂ) * ((-2 * Complex.I) • T₀)) := by
            rw [hγ_mul, Matrix.mul_one]
      _ = ((((skewParamOfPosDef hT₀)⁻¹ * skewParamOfPosDef hT₀ : GL t ℂ) : Matrix t t ℂ)) *
            ((-2 * Complex.I) • T₀) := by rw [← Matrix.mul_assoc, Units.val_mul]
      _ = (-2 * Complex.I) • T₀ := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [tubeKernel_tubePoint, hγinv, conjTranspose_conjTranspose, siegelPicardKernel_def,
    hermitianIm_def]
  have h1 : Complex.I • (Zᴴ - Z) = (2 : ℂ) • ((2 * Complex.I)⁻¹ • (Z - Zᴴ)) := by
    rw [smul_smul]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
    linear_combination (Zᴴ i j - Z i j) * Complex.I_sq
  have h2 : Complex.I • (w * ((-2 * Complex.I) • T₀) * wᴴ) = (2 : ℂ) • (w * T₀ * wᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show Complex.I * (-2 * Complex.I) = (2 : ℂ) by
        calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
          _ = 2 := by rw [Complex.I_mul_I]; norm_num]
  rw [smul_sub, h1, h2, ← smul_sub]

/-- Bundled Siegel-Picard domain `{(Z, w) : (2i)⁻¹(Z - Z^*) - w T₀ w^* > 0}`. -/
@[ext]
structure SiegelPicardDomain {s t : Type*} [Fintype t] (T₀ : Matrix t t ℂ) where
  /-- Upper-left `s × s` Hermitian tube coordinate `Z`. -/
  z : Matrix s s ℂ
  /-- Coupling `s × t` coordinate `w`. -/
  w : Matrix s t ℂ
  /-- Siegel-Picard positivity `(2i)⁻¹(Z - Zᴴ) - w T₀ wᴴ > 0`. -/
  posDef_kernel : (siegelPicardKernel T₀ z w).PosDef

/-- Equivalence between `SiegelPicardDomain T₀` and `UnitaryTubeSpace (skewParamOfPosDef hT₀)`. -/
noncomputable def siegelPicardEquivUnitaryTubeSpace {s t : Type*} [Fintype t] [DecidableEq t]
    {T₀ : Matrix t t ℂ} (hT₀ : T₀.PosDef) :
    SiegelPicardDomain (s := s) T₀ ≃ UnitaryTubeSpace (s := s) (skewParamOfPosDef hT₀) where
  toFun p :=
    { val := tubePoint p.z p.wᴴ
      isIn_domain := by
        rw [isInUnitaryTubeDomain_iff, tubeKernel_skewParamOfPosDef hT₀,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.coe_smul]
        exact p.posDef_kernel.smul two_pos }
  invFun Z :=
    { z := Z.tau
      w := Z.wᴴ
      posDef_kernel := by
        have hkern := Z.posDef_kernel
        rw [← Z.tubePoint_tau_w, show Z.w = (Z.wᴴ)ᴴ from (conjTranspose_conjTranspose _).symm,
          tubeKernel_skewParamOfPosDef hT₀, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.coe_smul] at hkern
        have hhalf := hkern.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2))
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf }
  left_inv p := by ext <;> simp [UnitaryTubeSpace.tau, UnitaryTubeSpace.w]
  right_inv Z := by apply UnitaryTubeSpace.coe_inj.mp; simp [UnitaryTubeSpace.tau,
    UnitaryTubeSpace.w]

end SiegelPicard

/-! ### 4. Generalized Cayley Equivalence with Bounded Matrix Balls -/

section GeneralizedMatrixBall

variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

private lemma posDef_I_mul_inv {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)).PosDef := by
  have hmul : (-Complex.I • (γ₀ : Matrix t t ℂ)) *
      (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_smul, Units.mul_inv]
  rw [(Matrix.inv_eq_right_inv hmul).symm]; exact hγ_pos.inv

end GeneralizedMatrixBall

section TauUpperHalf

/-- For `Z ∈ UnitaryTubeSpace γ₀` with `-i γ₀ > 0`, the top `s × s` block `Z.tau` lies in the
Type I Hermitian upper half-space `IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_tau {s t : Type*} [Finite s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Z : UnitaryTubeSpace (s := s) γ₀) :
    Z.tau.IsHermitianUpperHalf := by
  let _ : Fintype s := Fintype.ofFinite s
  have h2tau : (2 : ℝ) • Z.tau.hermitianIm = Complex.I • (Z.tauᴴ - Z.tau) := by
    rw [← Complex.coe_smul (2 : ℝ), show ((2 : ℝ) : ℂ) = 2 by norm_num, hermitianIm_def,
      smul_smul, show (2 : ℂ) * (2 * Complex.I)⁻¹ = -Complex.I by norm_num [Complex.ext_iff],
      neg_smul, ← smul_neg, neg_sub]
  have h2im : (2 : ℝ) • Z.tau.hermitianIm =
      tubeKernel γ₀ Z.val +
        Z.wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * Z.w := by
    calc (2 : ℝ) • Z.tau.hermitianIm
        = Complex.I • (Z.tauᴴ - Z.tau) := h2tau
      _ = Complex.I • ((Z.tauᴴ - Z.tau - Z.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w) +
            Z.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w) := by rw [sub_add_cancel]
      _ = Complex.I • (Z.tauᴴ - Z.tau - Z.wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * Z.w) +
            Z.wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * Z.w := by
            rw [smul_add, Matrix.mul_smul, Matrix.smul_mul]
      _ = tubeKernel γ₀ Z.val + Z.wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * Z.w := by
            rw [tubeKernel_def, UnitaryTubeSpace.tau, UnitaryTubeSpace.w]
  have hquad : (Z.wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * Z.w).PosSemidef :=
    (posDef_I_mul_inv hγ_pos).posSemidef.conjTranspose_mul_mul_same Z.w
  have hpos2 : ((2 : ℝ) • Z.tau.hermitianIm).PosDef := by
    rw [h2im]; exact Z.posDef_kernel.add_posSemidef hquad
  have hpos := hpos2.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2))
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ← isHermitianUpperHalf_iff] at hpos
  exact hpos

end TauUpperHalf

section GeneralizedMatrixBall

variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- Generalized Cayley transform from the unitary tube domain `M_{(s ⊕ t) × s}(ℂ)` to the
`(s + t) × s` bounded matrix ball `{W : (1 - Wᴴ W).PosDef}`. -/
noncomputable def unitaryTubeToBall {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix (s ⊕ t) s ℂ :=
  let τ := tubeTau Z; let w := tubeW Z; let P := τ + Complex.I • 1
  let R := posDefSqrtGL (posDef_I_mul_inv hγ_pos)
  tubeCol (cayleyToBall τ) ((Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * w * P⁻¹))

/-- Inverse generalized Cayley transform from `{W : Matrix (s ⊕ t) s ℂ}` back to
`M_{(s ⊕ t) × s}(ℂ)`. -/
noncomputable def unitaryTubeFromBall {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (W : Matrix (s ⊕ t) s ℂ) :
    Matrix (s ⊕ t) s ℂ :=
  let W₁ := tubeTau W; let W₂ := tubeW W
  let R := posDefSqrtGL (posDef_I_mul_inv hγ_pos)
  tubePoint (cayleyFromBall W₁)
    ((Complex.I * Real.sqrt 2 : ℂ) • ((R⁻¹ : GL t ℂ) : Matrix t t ℂ) * W₂ * (1 - W₁)⁻¹)

private lemma one_sub_conjTranspose_unitaryTubeToBall_mul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ)
    (hU : IsUnit (tubeTau Z + Complex.I • 1)) :
    1 - (unitaryTubeToBall hγ_pos Z)ᴴ * unitaryTubeToBall hγ_pos Z =
      (2 : ℝ) • ((((tubeTau Z + Complex.I • 1)⁻¹)ᴴ) * tubeKernel γ₀ Z *
        (tubeTau Z + Complex.I • 1)⁻¹) := by
  let τ := tubeTau Z; let w := tubeW Z; let P := τ + Complex.I • 1
  let R := posDefSqrtGL (posDef_I_mul_inv hγ_pos)
  rw [unitaryTubeToBall, tubeCol_conjTranspose, tubeRow_mul_tubeCol, ← sub_sub,
    one_sub_conjTranspose_cayleyToBall_mul hU]
  have hsqrt : (Real.sqrt 2 : ℂ) * star (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hR : (R : Matrix t t ℂ)ᴴ * (R : Matrix t t ℂ) =
      Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) := by
    rw [(isHermitian_posDefSqrtGL (posDef_I_mul_inv hγ_pos)).eq, posDefSqrtGL_mul_self]
  have hW2 : ((Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * w * P⁻¹))ᴴ *
      ((Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * w * P⁻¹)) =
      (2 : ℂ) • ((P⁻¹)ᴴ * (wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * w) * P⁻¹) := by
    calc ((Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * w * P⁻¹))ᴴ *
          ((Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * w * P⁻¹))
        = (2 : ℂ) • ((P⁻¹)ᴴ * wᴴ * (((R : Matrix t t ℂ)ᴴ * (R : Matrix t t ℂ)) * (w * P⁻¹))) := by
            simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul, hsqrt, Matrix.mul_assoc]
      _ = (2 : ℂ) • ((P⁻¹)ᴴ * (wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * w) * P⁻¹) := by
            rw [hR]; simp only [Matrix.mul_assoc]
  have h4 : (4 : ℂ) • τ.hermitianIm = (2 : ℂ) • (Complex.I • (τᴴ - τ)) := by
    rw [hermitianIm_def, smul_smul, smul_smul,
      show (4 : ℂ) * (2 * Complex.I)⁻¹ = -(2 * Complex.I) by
        field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
        linear_combination 4 * Complex.I_sq,
      neg_smul, ← smul_neg, neg_sub]
  rw [hW2, show (2 : ℝ) • ((P⁻¹)ᴴ * tubeKernel γ₀ Z * P⁻¹) =
      ((2 : ℝ) : ℂ) • ((P⁻¹)ᴴ * tubeKernel γ₀ Z * P⁻¹) from (Complex.coe_smul 2 _).symm,
    show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, tubeKernel_def]
  have h4' : (4 : ℂ) • ((P⁻¹)ᴴ * τ.hermitianIm * P⁻¹) =
      (2 : ℂ) • ((P⁻¹)ᴴ * (Complex.I • (τᴴ - τ)) * P⁻¹) := by
    calc (4 : ℂ) • ((P⁻¹)ᴴ * τ.hermitianIm * P⁻¹)
        = (P⁻¹)ᴴ * ((4 : ℂ) • τ.hermitianIm) * P⁻¹ := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (P⁻¹)ᴴ * ((2 : ℂ) • (Complex.I • (τᴴ - τ))) * P⁻¹ := by rw [h4]
      _ = (2 : ℂ) • ((P⁻¹)ᴴ * (Complex.I • (τᴴ - τ)) * P⁻¹) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hW2' : (2 : ℂ) • ((P⁻¹)ᴴ * (wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * w) *
        P⁻¹) =
      (2 : ℂ) • ((P⁻¹)ᴴ * (Complex.I • (wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w)) * P⁻¹) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  change (4 : ℂ) • ((P⁻¹)ᴴ * τ.hermitianIm * P⁻¹) -
      (2 : ℂ) • ((P⁻¹)ᴴ * (wᴴ * (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) * w) * P⁻¹) =
    (2 : ℂ) • ((P⁻¹)ᴴ * (Complex.I • (τᴴ - τ -
      wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w)) * P⁻¹)
  rw [h4', hW2', ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← smul_sub]

omit [DecidableEq t] in
private lemma isUnit_one_sub_tau_of_ball {W : Matrix (s ⊕ t) s ℂ}
    (hW : (1 - Wᴴ * W).PosDef) : IsUnit (1 - tubeTau W) := by
  have hdecomp : 1 - (tubeTau W)ᴴ * tubeTau W = (1 - Wᴴ * W) + (tubeW W)ᴴ * tubeW W := by
    have hWW : Wᴴ * W = (tubeTau W)ᴴ * tubeTau W + (tubeW W)ᴴ * tubeW W := by
      calc Wᴴ * W = (tubeCol (tubeTau W) (tubeW W))ᴴ * tubeCol (tubeTau W) (tubeW W) := by
            rw [← tubePoint_def, tubePoint_tubeTau_tubeW]
        _ = (tubeTau W)ᴴ * tubeTau W + (tubeW W)ᴴ * tubeW W := by
            rw [tubeCol_conjTranspose, tubeRow_mul_tubeCol]
    rw [hWW]; abel
  exact isUnit_one_sub_of_posDef_one_sub_conjTranspose_mul
    (by rw [hdecomp]; exact hW.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (tubeW W)))

private lemma cayleyFromBall_add_I_smul_one {W₁ : Matrix s s ℂ} (hU : IsUnit (1 - W₁)) :
    cayleyFromBall W₁ + Complex.I • 1 = (2 * Complex.I) • (1 - W₁)⁻¹ ∧
      (cayleyFromBall W₁ + Complex.I • 1)⁻¹ = (2 * Complex.I)⁻¹ • (1 - W₁) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hQ1 : (1 - W₁) * (1 - W₁)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hsum : (1 + W₁) + (1 - W₁) = (2 : ℂ) • 1 := by ext i j; simp; ring
  have h1 : cayleyFromBall W₁ + Complex.I • 1 = (2 * Complex.I) • (1 - W₁)⁻¹ := by
    calc cayleyFromBall W₁ + Complex.I • 1
        = Complex.I • ((1 + W₁) * (1 - W₁)⁻¹) + Complex.I • ((1 - W₁) * (1 - W₁)⁻¹) := by
            rw [cayleyFromBall_def, hQ1]
      _ = (2 * Complex.I) • (1 - W₁)⁻¹ := by
            rw [← smul_add, ← Matrix.add_mul, hsum, Matrix.smul_mul, Matrix.one_mul, smul_smul,
              mul_comm Complex.I 2]
  refine ⟨h1, inv_eq_left_inv ?_⟩
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul, hQ1]

private lemma unitaryTubeToBall_fromBall_of_isUnit {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) {W : Matrix (s ⊕ t) s ℂ}
    (hU : IsUnit (1 - tubeTau W)) :
    unitaryTubeToBall hγ_pos (unitaryTubeFromBall hγ_pos W) = W := by
  let Z := unitaryTubeFromBall hγ_pos W
  have hdetQ := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hPinv := (cayleyFromBall_add_I_smul_one hU).2
  let R := posDefSqrtGL (posDef_I_mul_inv hγ_pos)
  rw [unitaryTubeToBall, show tubeTau Z = cayleyFromBall (tubeTau W) from tubeTau_tubePoint _ _,
    show tubeW Z = (Complex.I * Real.sqrt 2 : ℂ) •
      ((R⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW W * (1 - tubeTau W)⁻¹ from tubeW_tubePoint _ _,
    cayleyToBall_cayleyFromBall_of_isUnit hU, hPinv]
  have hc : (Real.sqrt 2 : ℂ) * ((2 * Complex.I)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ))) = 1 := by
    calc (Real.sqrt 2 : ℂ) * ((2 * Complex.I)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)))
        = Complex.I * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (2 * Complex.I)⁻¹ := by ring
      _ = (2 * Complex.I) * (2 * Complex.I)⁻¹ := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num; ring
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hdetQ, Matrix.mul_one, ← Matrix.mul_assoc (R : Matrix t t ℂ),
    Units.mul_inv R, Matrix.one_mul, hc, one_smul, ← tubePoint_def, tubePoint_tubeTau_tubeW]

/-- Forward Cayley image of `Z : UnitaryTubeSpace γ₀` lies in `{W | (1 - Wᴴ W).PosDef}`. -/
theorem posDef_one_sub_conjTranspose_unitaryTubeToBall {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    (1 - (unitaryTubeToBall hγ_pos Z.val)ᴴ * unitaryTubeToBall hγ_pos Z.val).PosDef := by
  have hU : IsUnit (tubeTau Z.val + Complex.I • 1) :=
    (isHermitianUpperHalf_tau hγ_pos Z).isUnit_add_I_smul_one
  rw [one_sub_conjTranspose_unitaryTubeToBall_mul hγ_pos Z.val hU]
  exact (Z.posDef_kernel.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hU))).smul two_pos

/-- Bundled generalized Cayley equivalence between `UnitaryTubeSpace γ₀` and the
contractive `(s + t) × s` matrix ball `{W : Matrix (s ⊕ t) s ℂ // (1 - Wᴴ * W).PosDef}`. -/
noncomputable def unitaryTubeEquivBall {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    UnitaryTubeSpace (s := s) γ₀ ≃ {W : Matrix (s ⊕ t) s ℂ // (1 - Wᴴ * W).PosDef} where
  toFun Z := ⟨unitaryTubeToBall hγ_pos Z.val,
    posDef_one_sub_conjTranspose_unitaryTubeToBall hγ_pos Z⟩
  invFun W :=
    let Z := unitaryTubeFromBall hγ_pos W.1
    have hU : IsUnit (1 - tubeTau W.1) := isUnit_one_sub_tau_of_ball W.2
    have hZ_tau : tubeTau Z = cayleyFromBall (tubeTau W.1) := tubeTau_tubePoint _ _
    have hadd := (cayleyFromBall_add_I_smul_one hU).1
    have hdetQ := (Matrix.isUnit_iff_isUnit_det _).mp hU
    have hU_P : IsUnit (tubeTau Z + Complex.I • 1) := by
      refine ⟨⟨tubeTau Z + Complex.I • 1, (2 * Complex.I)⁻¹ • (1 - tubeTau W.1), ?_, ?_⟩, rfl⟩
      · rw [hZ_tau, hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul,
          Matrix.nonsing_inv_mul _ hdetQ]
      · rw [hZ_tau, hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul,
          Matrix.mul_nonsing_inv _ hdetQ]
    { val := Z
      isIn_domain := by
        have hid := one_sub_conjTranspose_unitaryTubeToBall_mul hγ_pos Z hU_P
        rw [unitaryTubeToBall_fromBall_of_isUnit hγ_pos hU] at hid
        have hpos : ((2 : ℝ) • (((tubeTau Z + Complex.I • 1)⁻¹)ᴴ * tubeKernel γ₀ Z *
            (tubeTau Z + Complex.I • 1)⁻¹)).PosDef := by rw [← hid]; exact W.2
        have hcong := hpos.smul (inv_pos.mpr (two_pos : (0 : ℝ) < 2))
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hcong
        have hm := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_P)
        have hmH : (tubeTau Z + Complex.I • 1)ᴴ * ((tubeTau Z + Complex.I • 1)⁻¹)ᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, hm, Matrix.conjTranspose_one]
        have hker : tubeKernel γ₀ Z = (tubeTau Z + Complex.I • 1)ᴴ *
            (((tubeTau Z + Complex.I • 1)⁻¹)ᴴ * tubeKernel γ₀ Z *
              (tubeTau Z + Complex.I • 1)⁻¹) * (tubeTau Z + Complex.I • 1) := by
          calc tubeKernel γ₀ Z = 1 * tubeKernel γ₀ Z * 1 := by simp
            _ = ((tubeTau Z + Complex.I • 1)ᴴ * ((tubeTau Z + Complex.I • 1)⁻¹)ᴴ) *
                  tubeKernel γ₀ Z * ((tubeTau Z + Complex.I • 1)⁻¹ * (tubeTau Z +
                    Complex.I • 1)) := by
                  rw [hmH, hm]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [isInUnitaryTubeDomain_iff, hker]
        exact hcong.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hU_P) }
  left_inv Z := by
    apply UnitaryTubeSpace.coe_inj.mp
    have hτ := isHermitianUpperHalf_tau hγ_pos Z
    have hU : IsUnit (tubeTau Z.val + Complex.I • 1) := hτ.isUnit_add_I_smul_one
    have hdetP := (Matrix.isUnit_iff_isUnit_det _).mp hU
    have hsub : 1 - cayleyToBall (tubeTau Z.val) =
        (2 * Complex.I) • (tubeTau Z.val + Complex.I • 1)⁻¹ := by
      have hdiff : (tubeTau Z.val + Complex.I • 1) - (tubeTau Z.val - Complex.I • 1) =
          (2 * Complex.I) • (1 : Matrix s s ℂ) := by ext i j; simp; ring
      calc 1 - cayleyToBall (tubeTau Z.val)
          = (tubeTau Z.val + Complex.I • 1) * (tubeTau Z.val + Complex.I • 1)⁻¹ -
              (tubeTau Z.val - Complex.I • 1) * (tubeTau Z.val + Complex.I • 1)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hdetP, cayleyToBall_def]
        _ = ((tubeTau Z.val + Complex.I • 1) - (tubeTau Z.val - Complex.I • 1)) *
              (tubeTau Z.val + Complex.I • 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = (2 * Complex.I) • (tubeTau Z.val + Complex.I • 1)⁻¹ := by
              rw [hdiff, Matrix.smul_mul, Matrix.one_mul]
    have hsub_inv : (1 - cayleyToBall (tubeTau Z.val))⁻¹ =
        (2 * Complex.I)⁻¹ • (tubeTau Z.val + Complex.I • 1) := by
      refine inv_eq_left_inv ?_
      rw [hsub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul,
        Matrix.mul_nonsing_inv _ hdetP]
    let R := posDefSqrtGL (posDef_I_mul_inv hγ_pos)
    change unitaryTubeFromBall hγ_pos (unitaryTubeToBall hγ_pos Z.val) = Z.val
    rw [unitaryTubeFromBall,
      show tubeTau (unitaryTubeToBall hγ_pos Z.val) = cayleyToBall (tubeTau Z.val) by
        change tubeTau (tubeCol _ _) = _; rw [← tubePoint_def, tubeTau_tubePoint],
      show tubeW (unitaryTubeToBall hγ_pos Z.val) =
        (Real.sqrt 2 : ℂ) • ((R : Matrix t t ℂ) * tubeW Z.val * (tubeTau Z.val +
          Complex.I • 1)⁻¹) by
        change tubeW (tubeCol _ _) = _; rw [← tubePoint_def, tubeW_tubePoint],
      show cayleyFromBall (cayleyToBall (tubeTau Z.val)) = tubeTau Z.val from
        hτ.cayleyFromBall_cayleyToBall,
      hsub_inv]
    have hc : (2 * Complex.I)⁻¹ * ((Real.sqrt 2 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ))) = 1 := by
      calc (2 * Complex.I)⁻¹ * ((Real.sqrt 2 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)))
          = Complex.I * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (2 * Complex.I)⁻¹ := by ring
        _ = (2 * Complex.I) * (2 * Complex.I)⁻¹ := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num; ring
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hdetP, Matrix.mul_one,
      ← Matrix.mul_assoc ((R⁻¹ : GL t ℂ) : Matrix t t ℂ), Units.inv_mul R, Matrix.one_mul,
      hc, one_smul, tubePoint_tubeTau_tubeW Z.val]
  right_inv W :=
    Subtype.ext (unitaryTubeToBall_fromBall_of_isUnit hγ_pos (isUnit_one_sub_tau_of_ball W.2))

/-- Bundled generalized Cayley equivalence between `UnitaryTubeSpace (s := Fin s) γ₀` and
`Complex.matrixBall (s + t) s`. -/
noncomputable def unitaryTubeEquivMatrixBall (s t : ℕ) {γ₀ : GL (Fin t) ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix (Fin t) (Fin t) ℂ)).PosDef) :
    UnitaryTubeSpace (s := Fin s) γ₀ ≃ Complex.matrixBall (s + t) s :=
  (unitaryTubeEquivBall hγ_pos).trans
    { toFun W :=
        ⟨(Complex.toMatrix (s + t) s).symm
            (W.1.submatrix (finSumFinEquiv : Fin s ⊕ Fin t ≃ Fin (s + t)).symm id), by
          rw [Complex.mem_matrixBall_iff_posDef_conjTranspose_mul, Complex.toMatrix_toMatrix_symm]
          have heq : (W.1.submatrix finSumFinEquiv.symm id)ᴴ *
              (W.1.submatrix finSumFinEquiv.symm id) = W.1ᴴ * W.1 := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
            exact Equiv.sum_comp finSumFinEquiv.symm (fun k ↦ star (W.1 k i) * W.1 k j)
          rw [heq]; exact W.2⟩
      invFun Z :=
        ⟨(Complex.toMatrix (s + t) s Z.1).submatrix finSumFinEquiv id, by
          have hZ := Complex.mem_matrixBall_iff_posDef_conjTranspose_mul.mp Z.2
          have heq : ((Complex.toMatrix (s + t) s Z.1).submatrix finSumFinEquiv id)ᴴ *
              ((Complex.toMatrix (s + t) s Z.1).submatrix finSumFinEquiv id) =
              (Complex.toMatrix (s + t) s Z.1)ᴴ * Complex.toMatrix (s + t) s Z.1 := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
            exact Equiv.sum_comp finSumFinEquiv
              (fun k ↦ star (Complex.toMatrix (s + t) s Z.1 k i) * Complex.toMatrix (s +
                t) s Z.1 k j)
          rw [heq]; exact hZ⟩
      left_inv W := by ext i j; simp
      right_inv Z := by
        apply Subtype.ext; apply (Complex.toMatrix (s + t) s).injective
        rw [Complex.toMatrix_toMatrix_symm]; ext i j; simp }

end GeneralizedMatrixBall

/-! ### 5. Explicit `GU(2, 1)` Picard Modular Domain and Heisenberg Action -/

section PicardDomain21

/-- Explicit `GU(2, 1)` Picard modular domain `{(z, u) ∈ ℂ × ℂ : 0 < Im(z) - |u|²}`. -/
def picardDomain21 : Set (ℂ × ℂ) := {p | 0 < p.1.im - Complex.normSq p.2}

theorem picardDomain21_def :
    picardDomain21 = {p : ℂ × ℂ | 0 < p.1.im - Complex.normSq p.2} := by rfl

@[simp, grind =]
theorem mem_picardDomain21_iff {p : ℂ × ℂ} :
    p ∈ picardDomain21 ↔ 0 < p.1.im - Complex.normSq p.2 := Iff.rfl

/-- Explicit `GU(2, 1)` Siegel–Picard kernel identity:
`siegelPicardKernel 1 (z • 1) (u • 1)ᴴ = ((z.im - Complex.normSq u : ℝ) : ℂ) • 1`. -/
theorem siegelPicardKernel_finOne_conjTranspose (z u : ℂ) :
    siegelPicardKernel (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (u • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
      ((z.im - Complex.normSq u : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [siegelPicardKernel_def, Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  have him : (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)).hermitianIm = (z.im : ℂ) • 1 := by
    rw [hermitianIm_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← sub_smul,
      smul_smul]
    congr 1
    rw [Complex.star_def, Complex.sub_conj]
    push_cast
    field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
  have hnorm : star u * u = (Complex.normSq u : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [him, hnorm, ← sub_smul, Complex.ofReal_sub]

/-- Companion `GU(2, 1)` Siegel–Picard kernel identity without conjugate transpose on `u`:
`siegelPicardKernel 1 (z • 1) (u • 1) = ((z.im - Complex.normSq u : ℝ) : ℂ) • 1`. -/
theorem siegelPicardKernel_finOne (z u : ℂ) :
    siegelPicardKernel (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (u • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      ((z.im - Complex.normSq u : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hconj : ((star u • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ) = u • 1 := by
    simp [Matrix.conjTranspose_smul]
  rw [← hconj, siegelPicardKernel_finOne_conjTranspose, Complex.star_def, Complex.normSq_conj]

/-- Explicit equivalence identifying the `GU(2, 1)` Picard modular domain `picardDomain21` with
`SiegelPicardDomain (s := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)`. -/
noncomputable def picardDomain21EquivSiegelPicard :
    {p : ℂ × ℂ // p ∈ picardDomain21} ≃
      SiegelPicardDomain (s := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ) where
  toFun p :=
    let z : Matrix (Fin 1) (Fin 1) ℂ := p.1.1 • 1
    let u : Matrix (Fin 1) (Fin 1) ℂ := p.1.2 • 1
    { z := z
      w := uᴴ
      posDef_kernel := by
        rw [siegelPicardKernel_finOne_conjTranspose, Complex.coe_smul]
        exact Matrix.PosDef.one.smul (mem_picardDomain21_iff.mp p.2) }
  invFun q :=
    ⟨(q.z 0 0, star (q.w 0 0)), by
      have hq_z : q.z = q.z 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp
      have hq_w : q.w = (star (q.w 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ := by
        ext i j; fin_cases i; fin_cases j; simp
      have hk := q.posDef_kernel
      rw [hq_z, hq_w, siegelPicardKernel_finOne_conjTranspose] at hk
      have h0 := hk.diag_pos (i := 0)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
      rw [mem_picardDomain21_iff]
      exact (RCLike.pos_iff.mp h0).1⟩
  left_inv p := by ext <;> simp
  right_inv q := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem picardDomain21EquivSiegelPicard_apply_z (p : {p : ℂ × ℂ // p ∈ picardDomain21}) :
    (picardDomain21EquivSiegelPicard p).z = p.1.1 • 1 := by rfl

@[simp]
theorem picardDomain21EquivSiegelPicard_apply_w (p : {p : ℂ × ℂ // p ∈ picardDomain21}) :
    (picardDomain21EquivSiegelPicard p).w = (p.1.2 • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ := by rfl

@[simp]
theorem picardDomain21EquivSiegelPicard_symm_apply
    (q : SiegelPicardDomain (s := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)) :
    (picardDomain21EquivSiegelPicard.symm q).1 = (q.z 0 0, star (q.w 0 0)) := by rfl

/-- Under `picardDomain21EquivSiegelPicard` followed by `siegelPicardEquivUnitaryTubeSpace`,
`(z, u) ∈ picardDomain21` maps directly to `tubePoint (z • 1) (u • 1)`. -/
@[simp]
theorem val_siegelPicardEquivUnitaryTubeSpace_picardDomain21
    (p : {p : ℂ × ℂ // p ∈ picardDomain21}) :
    (siegelPicardEquivUnitaryTubeSpace
        (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)
        (picardDomain21EquivSiegelPicard p)).val =
      tubePoint (p.1.1 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (p.1.2 • 1) := by
  simp [siegelPicardEquivUnitaryTubeSpace]

-- Verify `TubeHeisenberg` multiplication and action preserving `Im(z) - |u|² > 0` on `GU(2, 1)`.
example :
    let hT₀ : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
    let γ₀ := skewParamOfPosDef hT₀
    let hγ_pos := posDef_neg_I_smul_skewParamOfPosDef hT₀
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let n₁ : TubeHeisenberg (Fin 1) hγ := ⟨1, 1, Matrix.isHermitian_one⟩
    let n₂ : TubeHeisenberg (Fin 1) hγ := ⟨Complex.I • 1, 0, Matrix.isHermitian_zero⟩
    let hp₀ : (2 * Complex.I, (1 : ℂ)) ∈ picardDomain21 := by
      rw [mem_picardDomain21_iff]; norm_num [Complex.normSq]
    let Z₀ : UnitaryTubeSpace (s := Fin 1) γ₀ :=
      siegelPicardEquivUnitaryTubeSpace hT₀ (picardDomain21EquivSiegelPicard ⟨_, hp₀⟩)
    let p₁ := (picardDomain21EquivSiegelPicard.symm
      ((siegelPicardEquivUnitaryTubeSpace hT₀).symm (n₁ • Z₀))).1
    let p₁₂ := (picardDomain21EquivSiegelPicard.symm
      ((siegelPicardEquivUnitaryTubeSpace hT₀).symm ((n₁ * n₂) • Z₀))).1
    n₁ * n₂ ≠ n₂ * n₁ ∧
      (n₁ * n₂).w = (1 + Complex.I) • 1 ∧
      (n₁ * n₂).z = (-1 : ℂ) • 1 ∧
      0 < p₁.1.im - Complex.normSq p₁.2 ∧
      0 < p₁₂.1.im - Complex.normSq p₁₂.2 ∧
      p₁.1.im - Complex.normSq p₁.2 = 1 ∧
      p₁₂.1.im - Complex.normSq p₁₂.2 = 1 := by
  intro hT₀ γ₀ hγ_pos hγ n₁ n₂ hp₀ Z₀ p₁ p₁₂
  have hγinv : ((((skewParamOfPosDef hT₀)⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ)) =
      (-2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hmul :
        (skewParamOfPosDef hT₀ : Matrix (Fin 1) (Fin 1) ℂ) * ((-2 * Complex.I) • 1) = 1 := by
      rw [coe_skewParamOfPosDef, inv_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        show (Complex.I / 2) * (-2 * Complex.I) = 1 by
          calc (Complex.I / 2) * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I, neg_neg],
        one_smul]
    calc (((skewParamOfPosDef hT₀)⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
        = (((skewParamOfPosDef hT₀)⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
            ((skewParamOfPosDef hT₀ : Matrix (Fin 1) (Fin 1) ℂ) * ((-2 * Complex.I) • 1)) := by
            rw [hmul, Matrix.mul_one]
      _ = ((((skewParamOfPosDef hT₀)⁻¹ * skewParamOfPosDef hT₀ : GL (Fin 1) ℂ) :
            Matrix (Fin 1) (Fin 1) ℂ)) * ((-2 * Complex.I) • 1) := by
            rw [← Matrix.mul_assoc, Units.val_mul]
      _ = (-2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
            rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hmul_w : (n₁ * n₂).w = (1 + Complex.I) • 1 := by
    rw [TubeHeisenberg.mul_w]
    ext i j; fin_cases i; fin_cases j
    simp [n₁, n₂]
  have hmul_z : (n₁ * n₂).z = (-1 : ℂ) • 1 := by
    rw [TubeHeisenberg.mul_z, hγinv]
    simp only [n₁, n₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_I, Matrix.mul_smul, Matrix.mul_one, smul_smul, add_zero]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linear_combination 2 * Complex.I_sq
  have hnmul_z : (n₂ * n₁).z = (3 : ℂ) • 1 := by
    rw [TubeHeisenberg.mul_z, hγinv]
    simp only [n₁, n₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_I, Matrix.mul_smul, Matrix.mul_one, smul_smul, zero_add]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linear_combination -2 * Complex.I_sq
  have hne : n₁ * n₂ ≠ n₂ * n₁ := by
    intro heq
    have hz := congrArg (fun x : TubeHeisenberg (Fin 1) hγ ↦ x.z 0 0) heq
    rw [hmul_z, hnmul_z] at hz
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hz
    norm_num at hz
  have hp1_mem : p₁ ∈ picardDomain21 := (picardDomain21EquivSiegelPicard.symm _).2
  have hp12_mem : p₁₂ ∈ picardDomain21 := (picardDomain21EquivSiegelPicard.symm _).2
  have hZ₀_tau : Z₀.tau = (2 * Complex.I) • 1 := by
    dsimp [Z₀]
    rw [UnitaryTubeSpace.tau, val_siegelPicardEquivUnitaryTubeSpace_picardDomain21,
      tubeTau_tubePoint]
  have hZ₀_w : Z₀.w = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    dsimp [Z₀]
    rw [UnitaryTubeSpace.w, val_siegelPicardEquivUnitaryTubeSpace_picardDomain21,
      tubeW_tubePoint, one_smul]
  have hp1_eq : p₁ = (1 + 5 * Complex.I, 2) := by
    dsimp [p₁]
    rw [picardDomain21EquivSiegelPicard_symm_apply]
    simp only [siegelPicardEquivUnitaryTubeSpace, Equiv.coe_fn_symm_mk,
      tubeHeisenberg_smul_tau, tubeHeisenberg_smul_w, hZ₀_tau, hZ₀_w]
    rw [hγinv]
    simp only [n₁, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      ring
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_apply,
        Matrix.one_apply_eq, star_add, star_one]
      norm_num
  have hp12_eq : p₁₂ = (1 + 6 * Complex.I, 2 + Complex.I) := by
    dsimp [p₁₂]
    rw [picardDomain21EquivSiegelPicard_symm_apply]
    simp only [siegelPicardEquivUnitaryTubeSpace, Equiv.coe_fn_symm_mk,
      tubeHeisenberg_smul_tau, tubeHeisenberg_smul_w, hZ₀_tau, hZ₀_w, hmul_w, hmul_z]
    rw [hγinv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, star_add, star_one, Complex.star_def, Complex.conj_I]
      norm_num [Complex.ext_iff]
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        star_add, star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      ring
  refine ⟨hne, hmul_w, hmul_z, hp1_mem, hp12_mem, ?_, ?_⟩
  · rw [hp1_eq]; norm_num [Complex.normSq]
  · rw [hp12_eq]; norm_num [Complex.normSq]

end PicardDomain21

end PaperLib.UnitarySimilitude
