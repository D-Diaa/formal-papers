/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.SesquilinearForm
public import PaperLib.Analysis.WeylPhaseSpace.WeylGroup

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Phase-Space Translations and Form Derivatives on Continuous Sesquilinear Forms

This module develops phase-space translations `α_z A` (`PhaseSpace.ContSesqForm.translateForm`,
`PhaseSpace.ContSesqForm.translatePhaseForm`) and directional/coordinate phase-space derivatives
`∇_w A = i[σ(w, R), A]` (`PhaseSpace.ContSesqForm.phaseDeriv`,
`PhaseSpace.ContSesqForm.phaseCoordDeriv`, `PhaseSpace.ContSesqForm.iteratedPhaseCoordDeriv`) on
jointly continuous sesquilinear forms `PhaseSpace.ContSesqForm`:

1. Group-action law `translateForm (z₁ + z₂) A = translateForm z₁ (translateForm z₂ A)` via
   cancellation of the projective Weyl cocycle between the linear and conjugate-linear slots,
   preservation of Hermitian symmetry, and `L²`-form norm invariance via
   `MeasureTheory.Lp.weylOpLp`.
2. Directional, coordinate, and iterated phase-space derivatives on `ContSesqForm`, linearity in
   both arguments, and preservation of Hermitian symmetry.
3. Exact commutation of `translateForm`, `translatePhaseForm`, `phaseDeriv`, `phaseCoordDeriv`, and
   `iteratedPhaseCoordDeriv` with canonical vector extension `ContSesqForm.extendVec`.
4. Shift covariance `phaseDeriv_translateForm`, directional differentiability
   `hasDerivAt_translateForm_apply`, Fréchet differentiability
   `hasFDerivAt_translatePhaseForm_apply`, smoothness `contDiff_translatePhaseForm_apply`,
   fundamental theorem of calculus along `[0, 1]` (`translatePhaseForm_sub_apply`), and linear
   `L²`-form oscillation bounds from bounded second derivatives
   (`lpNorm_translatePhaseForm_sub_le_of_secondDeriv`).
5. Identity and canonical coordinate observable forms `identityForm` and `coordObsForm`, obeying
   `translateForm z (coordObsForm u) = coordObsForm u + (⟪u.1, z.1⟫_ℝ + ⟪u.2, z.2⟫_ℝ) • 1`.

## Main declarations

* `PhaseSpace.ContSesqForm.translateForm`, `PhaseSpace.ContSesqForm.translatePhaseForm`,
  `PhaseSpace.ContSesqForm.translateForm_apply`, `PhaseSpace.ContSesqForm.translatePhaseForm_apply`,
  `PhaseSpace.ContSesqForm.translateForm_zero`, `PhaseSpace.ContSesqForm.translatePhaseForm_zero`,
  `PhaseSpace.ContSesqForm.translateForm_add`, `PhaseSpace.ContSesqForm.translatePhaseForm_add`,
  `PhaseSpace.ContSesqForm.translateForm_zero_right`,
  `PhaseSpace.ContSesqForm.translateForm_add_right`, `PhaseSpace.ContSesqForm.translateForm_sub`,
  `PhaseSpace.ContSesqForm.translateForm_neg`, `PhaseSpace.ContSesqForm.translateForm_smul`,
  `PhaseSpace.ContSesqForm.isHermitian_translateForm`,
  `PhaseSpace.ContSesqForm.isHermitian_translatePhaseForm`,
  `PhaseSpace.ContSesqForm.lpNorm_translateForm`,
  `PhaseSpace.ContSesqForm.lpNorm_translatePhaseForm`
* `PhaseSpace.ContSesqForm.phaseDeriv`, `PhaseSpace.ContSesqForm.phaseCoordDeriv`,
  `PhaseSpace.ContSesqForm.iteratedPhaseCoordDeriv`,
  `PhaseSpace.ContSesqForm.iteratedPhaseCoordDeriv_nil`,
  `PhaseSpace.ContSesqForm.iteratedPhaseCoordDeriv_cons`,
  `PhaseSpace.ContSesqForm.iteratedPhaseCoordDeriv_append`,
  `PhaseSpace.ContSesqForm.phaseDeriv_apply`, `PhaseSpace.ContSesqForm.phaseCoordDeriv_apply`,
  `PhaseSpace.ContSesqForm.phaseDeriv_add_left`, `PhaseSpace.ContSesqForm.phaseDeriv_smul_left`,
  `PhaseSpace.ContSesqForm.phaseDeriv_add_right`, `PhaseSpace.ContSesqForm.phaseDeriv_smul_right`,
  `PhaseSpace.ContSesqForm.isHermitian_phaseDeriv`,
  `PhaseSpace.ContSesqForm.isHermitian_phaseCoordDeriv`
* `PhaseSpace.ContSesqForm.extendVec_translateForm`,
  `PhaseSpace.ContSesqForm.extendVec_translatePhaseForm`,
  `PhaseSpace.ContSesqForm.extendVec_phaseDeriv`,
  `PhaseSpace.ContSesqForm.extendVec_phaseCoordDeriv`,
  `PhaseSpace.ContSesqForm.extendVec_iteratedPhaseCoordDeriv`,
  `PhaseSpace.ContSesqForm.phaseDeriv_translateForm`,
  `PhaseSpace.ContSesqForm.phaseCoordDeriv_translatePhaseForm`
* `PhaseSpace.ContSesqForm.continuous_translateForm_apply`,
  `PhaseSpace.ContSesqForm.continuous_translatePhaseForm_apply`,
  `PhaseSpace.ContSesqForm.hasDerivAt_translateForm_apply`,
  `PhaseSpace.ContSesqForm.hasFDerivAt_translatePhaseForm_apply`,
  `PhaseSpace.ContSesqForm.contDiff_translatePhaseForm_apply`,
  `PhaseSpace.ContSesqForm.translatePhaseForm_sub_apply`,
  `PhaseSpace.ContSesqForm.lpNorm_translatePhaseForm_sub_le_of_secondDeriv`
* `PhaseSpace.ContSesqForm.identityForm`, `PhaseSpace.ContSesqForm.coordObsForm`,
  `PhaseSpace.ContSesqForm.translateForm_identityForm`,
  `PhaseSpace.ContSesqForm.translateForm_coordObsForm`,
  `PhaseSpace.ContSesqForm.phaseDeriv_identityForm`,
  `PhaseSpace.ContSesqForm.phaseDeriv_coordObsForm`
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace LineDeriv SchwartzMap

namespace PhaseSpace.ContSesqForm

/-! ### 1. Phase-space translations on `ContSesqForm` -/

section Translate
section Basic
variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Phase-space shift `α_z A` of a continuous sesquilinear form `A`, acting on both slots via
`SchwartzMap.weylOpCLE (-z)`. -/
def translateForm (z : Eucl × Eucl) (A : ContSesqForm Eucl F G) : ContSesqForm Eucl F G :=
  A.compCLM (SchwartzMap.weylOpCLE (-z)).toContinuousLinearMap

/-- Phase-space shift `α_z A` parameterized by `z : EuclideanSpace ℝ (Fin (2 * d))` via
`SchwartzMap.phaseCoordCLE d`. -/
def translatePhaseForm (z : EuclideanSpace ℝ (Fin (2 * d))) (A : ContSesqForm Eucl F G) :
    ContSesqForm Eucl F G :=
  translateForm (SchwartzMap.phaseCoordCLE d z) A

/-- Definitional relation between `translatePhaseForm` and `translateForm`. -/
theorem translatePhaseForm_def (z : EuclideanSpace ℝ (Fin (2 * d))) (A : ContSesqForm Eucl F G) :
    translatePhaseForm z A = translateForm (SchwartzMap.phaseCoordCLE d z) A := rfl

@[simp, grind =] theorem translateForm_apply (z : Eucl × Eucl) (A : ContSesqForm Eucl F G)
    (φ ψ : 𝓢(Eucl, F)) :
    translateForm z A φ ψ =
      A (SchwartzMap.weylOpCLE (-z) φ) (SchwartzMap.weylOpCLE (-z) ψ) := rfl

@[simp, grind =] theorem translatePhaseForm_apply (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    translatePhaseForm z A φ ψ =
      A (SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d z)) φ)
        (SchwartzMap.weylOpCLE (-(SchwartzMap.phaseCoordCLE d z)) ψ) := rfl

/-- Translating a continuous sesquilinear form by `0` leaves it unchanged. -/
@[simp, grind =] theorem translateForm_zero (A : ContSesqForm Eucl F G) :
    translateForm 0 A = A := by ext φ ψ; simp

/-- Translating a continuous sesquilinear form by `0 : EuclideanSpace ℝ (Fin (2 * d))` leaves it
unchanged. -/
@[simp, grind =] theorem translatePhaseForm_zero (A : ContSesqForm Eucl F G) :
    translatePhaseForm 0 A = A := by rw [translatePhaseForm_def, map_zero, translateForm_zero]

private lemma mul_star_cexp_neg_half_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I / 2) * (θ : ℂ)) *
      star (Complex.exp (-(Complex.I / 2) * (θ : ℂ))) = 1 := by
  have h : -(Complex.I / 2) * (θ : ℂ) = ((-θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : ((-θ / 2 : ℝ) : ℂ) * Complex.I +
      (starRingEnd ℂ) (((-θ / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, add_neg_cancel]
  rw [h0, Complex.exp_zero]

/-- Group-action law for phase-space form translations: the projective Weyl cocycle cancels between
the linear and conjugate-linear slots, giving `α_{z₁ + z₂} A = α_{z₁} (α_{z₂} A)`. -/
@[grind =] theorem translateForm_add (z₁ z₂ : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    translateForm (z₁ + z₂) A = translateForm z₁ (translateForm z₂ A) := by
  refine ext fun φ ψ ↦ ?_
  rw [translateForm_apply, translateForm_apply, translateForm_apply,
    SchwartzMap.weylOpCLE_apply_weylOpCLE, SchwartzMap.weylOpCLE_apply_weylOpCLE]
  have hneg : -z₂ + -z₁ = -(z₁ + z₂) := by abel
  rw [hneg, A.map_smul_left, A.map_smul_right, smul_smul,
    mul_star_cexp_neg_half_I_mul_ofReal, one_smul]

/-- Group-action law for `translatePhaseForm`: `α_{z₁ + z₂} A = α_{z₁} (α_{z₂} A)`. -/
@[grind =] theorem translatePhaseForm_add (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) :
    translatePhaseForm (z₁ + z₂) A = translatePhaseForm z₁ (translatePhaseForm z₂ A) := by
  rw [translatePhaseForm_def, map_add, translateForm_add]; rfl

@[simp, grind =] theorem translateForm_zero_right (z : Eucl × Eucl) :
    translateForm z (0 : ContSesqForm Eucl F G) = 0 := by ext φ ψ; simp

@[simp, grind =] theorem translatePhaseForm_zero_right (z : EuclideanSpace ℝ (Fin (2 * d))) :
    translatePhaseForm z (0 : ContSesqForm Eucl F G) = 0 := translateForm_zero_right _

/-- Phase-space translation preserves Hermitian symmetry. -/
theorem isHermitian_translateForm [Star G] {A : ContSesqForm Eucl F G} (hA : A.IsHermitian)
    (z : Eucl × Eucl) : (A.translateForm z).IsHermitian :=
  hA.compCLM (SchwartzMap.weylOpCLE (-z)).toContinuousLinearMap

/-- Phase-space translation `translatePhaseForm` preserves Hermitian symmetry. -/
theorem isHermitian_translatePhaseForm [Star G] {A : ContSesqForm Eucl F G} (hA : A.IsHermitian)
    (z : EuclideanSpace ℝ (Fin (2 * d))) : (A.translatePhaseForm z).IsHermitian :=
  isHermitian_translateForm hA (SchwartzMap.phaseCoordCLE d z)

end Basic

section Linear

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

section AddGroup

variable [IsTopologicalAddGroup G]

@[simp, grind =] theorem translateForm_add_right (z : Eucl × Eucl) (A B : ContSesqForm Eucl F G) :
    translateForm z (A + B) = translateForm z A + translateForm z B := by ext φ ψ; simp

@[simp, grind =] theorem translateForm_sub (z : Eucl × Eucl) (A B : ContSesqForm Eucl F G) :
    translateForm z (A - B) = translateForm z A - translateForm z B := by ext φ ψ; simp

@[simp, grind =] theorem translateForm_neg (z : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    translateForm z (-A) = -translateForm z A := by ext φ ψ; simp

@[simp, grind =] theorem translatePhaseForm_add_right (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A B : ContSesqForm Eucl F G) :
    translatePhaseForm z (A + B) = translatePhaseForm z A + translatePhaseForm z B :=
  translateForm_add_right _ A B

@[simp, grind =] theorem translatePhaseForm_sub (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A B : ContSesqForm Eucl F G) :
    translatePhaseForm z (A - B) = translatePhaseForm z A - translatePhaseForm z B :=
  translateForm_sub _ A B

@[simp, grind =] theorem translatePhaseForm_neg (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) :
    translatePhaseForm z (-A) = -translatePhaseForm z A := translateForm_neg _ A

end AddGroup

section SMul
variable [ContinuousConstSMul ℂ G]

@[simp, grind =] theorem translateForm_smul (z : Eucl × Eucl) (c : ℂ) (A : ContSesqForm Eucl F G) :
    translateForm z (c • A) = c • translateForm z A := by ext φ ψ; simp

@[simp, grind =] theorem translatePhaseForm_smul (z : EuclideanSpace ℝ (Fin (2 * d))) (c : ℂ)
    (A : ContSesqForm Eucl F G) :
    translatePhaseForm z (c • A) = c • translatePhaseForm z A := translateForm_smul _ c A

end SMul

end Linear

section LpNorm

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [SeminormedAddCommGroup G] [NormedSpace ℂ G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private theorem lpNorm_translateForm_le (z : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    (A.translateForm z).lpNorm ≤ A.lpNorm := by
  refine (A.translateForm z).lpNorm_le_iff.mpr fun φ ψ ↦ ?_
  have hn (f : 𝓢(Eucl, F)) :
      ‖(SchwartzMap.weylOpCLE (-z) f).toLp 2 (volume : Measure Eucl)‖ₑ =
        ‖f.toLp 2 (volume : Measure Eucl)‖ₑ := by
    rw [← MeasureTheory.Lp.weylOpLp_toLp, ← ofReal_norm, ← ofReal_norm,
      LinearIsometryEquiv.norm_map]
  simpa only [translateForm_apply, hn] using
    A.enorm_apply_le_lpNorm (SchwartzMap.weylOpCLE (-z) φ) (SchwartzMap.weylOpCLE (-z) ψ)

/-- Unitarity of `MeasureTheory.Lp.weylOpLp` makes `ContSesqForm.lpNorm` invariant under
phase-space translations `translateForm`. -/
@[simp, grind =] theorem lpNorm_translateForm (z : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    (A.translateForm z).lpNorm = A.lpNorm := by
  refine le_antisymm (lpNorm_translateForm_le z A) ?_
  have hinv : translateForm (-z) (translateForm z A) = A := by
    rw [← translateForm_add, neg_add_cancel, translateForm_zero]
  simpa only [hinv] using lpNorm_translateForm_le (-z) (A.translateForm z)

/-- Invariance of `ContSesqForm.lpNorm` under `translatePhaseForm`. -/
@[simp, grind =] theorem lpNorm_translatePhaseForm (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) : (A.translatePhaseForm z).lpNorm = A.lpNorm :=
  lpNorm_translateForm (SchwartzMap.phaseCoordCLE d z) A
end LpNorm
end Translate

/-! ### 2. Phase-space derivatives on `ContSesqForm` -/

section PhaseDeriv
variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Directional phase-space derivative `∇_w A = i[σ(w, R), A]` of a continuous sesquilinear form
`A`, acting by `(φ, ψ) ↦ i • (A φ (sympOpCLM w ψ) - A (sympOpCLM w φ) ψ)`. -/
def phaseDeriv (w : Eucl × Eucl) (A : ContSesqForm Eucl F G) : ContSesqForm Eucl F G :=
  Complex.I • A.commutator (SchwartzMap.sympOpCLM w)

/-- The `j`-th coordinate phase-space derivative `∂_j A = ∇_{e_j} A` for `j : Fin (2 * d)`. -/
def phaseCoordDeriv (j : Fin (2 * d)) (A : ContSesqForm Eucl F G) : ContSesqForm Eucl F G :=
  A.phaseDeriv (SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ)))

/-- Iterated coordinate phase-space derivative along a list of indices in `Fin (2 * d)`. -/
def iteratedPhaseCoordDeriv : List (Fin (2 * d)) → ContSesqForm Eucl F G → ContSesqForm Eucl F G
  | [], A => A
  | j :: js, A => phaseCoordDeriv j (iteratedPhaseCoordDeriv js A)

@[simp, grind =] theorem iteratedPhaseCoordDeriv_nil (A : ContSesqForm Eucl F G) :
    iteratedPhaseCoordDeriv [] A = A := rfl

@[simp, grind =] theorem iteratedPhaseCoordDeriv_cons (j : Fin (2 * d)) (js : List (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) :
    iteratedPhaseCoordDeriv (j :: js) A = phaseCoordDeriv j (iteratedPhaseCoordDeriv js A) := rfl

@[simp, grind =] theorem iteratedPhaseCoordDeriv_append (l₁ l₂ : List (Fin (2 * d)))
    (A : ContSesqForm Eucl F G) :
    iteratedPhaseCoordDeriv (l₁ ++ l₂) A =
      iteratedPhaseCoordDeriv l₁ (iteratedPhaseCoordDeriv l₂ A) := by
  induction l₁ with
  | nil => rfl
  | cons j js ih => simp [ih]

@[simp, grind =]
theorem phaseDeriv_apply (w : Eucl × Eucl) (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    phaseDeriv w A φ ψ =
      Complex.I • (A φ (SchwartzMap.sympOpCLM w ψ) - A (SchwartzMap.sympOpCLM w φ) ψ) := rfl

/-- Definitional relation between `phaseCoordDeriv` and `phaseDeriv`. -/
theorem phaseCoordDeriv_def (j : Fin (2 * d)) (A : ContSesqForm Eucl F G) :
    phaseCoordDeriv j A =
      A.phaseDeriv (SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ))) := rfl

@[simp, grind =]
theorem phaseCoordDeriv_apply (j : Fin (2 * d)) (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    phaseCoordDeriv j A φ ψ =
      Complex.I •
        (A φ (SchwartzMap.sympOpCLM
            (SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ))) ψ) -
          A (SchwartzMap.sympOpCLM
            (SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ))) φ) ψ) := rfl

@[simp, grind =]
theorem phaseDeriv_zero_left (A : ContSesqForm Eucl F G) : phaseDeriv 0 A = 0 := by ext φ ψ; simp

/-- Additivity of `ContSesqForm.phaseDeriv` in the direction argument `w`. -/
@[simp, grind =]
theorem phaseDeriv_add_left (w₁ w₂ : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    phaseDeriv (w₁ + w₂) A = phaseDeriv w₁ A + phaseDeriv w₂ A := by
  refine ext fun φ ψ ↦ ?_
  rw [phaseDeriv_apply, add_apply, phaseDeriv_apply, phaseDeriv_apply,
    SchwartzMap.sympOpCLM_add, _root_.add_apply, _root_.add_apply,
    A.map_add_right, A.map_add_left, smul_sub, smul_sub, smul_sub, smul_add, smul_add]
  abel

@[simp, grind =]
theorem phaseDeriv_neg_left (w : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    phaseDeriv (-w) A = -phaseDeriv w A := by
  refine ext fun φ ψ ↦ ?_
  rw [phaseDeriv_apply, neg_apply, phaseDeriv_apply, SchwartzMap.sympOpCLM_neg,
    _root_.neg_apply, _root_.neg_apply, A.map_neg_right, A.map_neg_left,
    smul_sub, smul_sub, smul_neg, smul_neg]
  abel

/-- Real homogeneity of `ContSesqForm.phaseDeriv` in the direction argument `w`. -/
@[simp, grind =]
theorem phaseDeriv_smul_left (r : ℝ) (w : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    phaseDeriv (r • w) A = (r : ℂ) • phaseDeriv w A := by
  have hsmul (f : 𝓢(Eucl, F)) : r • f = (r : ℂ) • f := by ext x; simp
  refine ext fun φ ψ ↦ ?_
  calc phaseDeriv (r • w) A φ ψ
      = Complex.I • (star (r : ℂ) • A φ (SchwartzMap.sympOpCLM w ψ) -
          (r : ℂ) • A (SchwartzMap.sympOpCLM w φ) ψ) := by
        rw [phaseDeriv_apply, SchwartzMap.sympOpCLM_smul, _root_.smul_apply, _root_.smul_apply,
          hsmul, hsmul, A.map_smul_right, A.map_smul_left]
    _ = Complex.I • ((r : ℂ) • A φ (SchwartzMap.sympOpCLM w ψ) -
          (r : ℂ) • A (SchwartzMap.sympOpCLM w φ) ψ) := by
        congr 3; exact Complex.conj_ofReal r
    _ = ((r : ℂ) • phaseDeriv w A) φ ψ := by
        rw [smul_apply, phaseDeriv_apply, ← smul_sub, smul_comm Complex.I (r : ℂ)]

@[simp, grind =] theorem phaseDeriv_zero_right (w : Eucl × Eucl) :
    phaseDeriv w (0 : ContSesqForm Eucl F G) = 0 := by ext φ ψ; simp

/-- Additivity of `ContSesqForm.phaseDeriv` in the form argument `A`. -/
@[simp, grind =]
theorem phaseDeriv_add_right (w : Eucl × Eucl) (A B : ContSesqForm Eucl F G) :
    phaseDeriv w (A + B) = phaseDeriv w A + phaseDeriv w B := by
  ext φ ψ; simp only [phaseDeriv_apply, add_apply, smul_sub, smul_add]; abel

@[simp, grind =] theorem phaseDeriv_sub_right (w : Eucl × Eucl) (A B : ContSesqForm Eucl F G) :
    phaseDeriv w (A - B) = phaseDeriv w A - phaseDeriv w B := by
  ext φ ψ; simp only [phaseDeriv_apply, sub_apply, smul_sub]; abel

@[simp, grind =] theorem phaseDeriv_neg_right (w : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    phaseDeriv w (-A) = -phaseDeriv w A := by
  ext φ ψ; simp only [phaseDeriv_apply, neg_apply, smul_sub, smul_neg]; abel

/-- Complex homogeneity of `ContSesqForm.phaseDeriv` in the form argument `A`. -/
@[simp, grind =]
theorem phaseDeriv_smul_right (w : Eucl × Eucl) (c : ℂ) (A : ContSesqForm Eucl F G) :
    phaseDeriv w (c • A) = c • phaseDeriv w A := by
  ext φ ψ; simp only [phaseDeriv_apply, smul_apply, ← smul_sub, smul_comm Complex.I c]

@[simp, grind =] theorem phaseCoordDeriv_zero (j : Fin (2 * d)) :
    phaseCoordDeriv j (0 : ContSesqForm Eucl F G) = 0 := phaseDeriv_zero_right _

@[simp, grind =] theorem phaseCoordDeriv_add (j : Fin (2 * d)) (A B : ContSesqForm Eucl F G) :
    phaseCoordDeriv j (A + B) = phaseCoordDeriv j A + phaseCoordDeriv j B :=
  phaseDeriv_add_right _ A B

@[simp, grind =] theorem phaseCoordDeriv_sub (j : Fin (2 * d)) (A B : ContSesqForm Eucl F G) :
    phaseCoordDeriv j (A - B) = phaseCoordDeriv j A - phaseCoordDeriv j B :=
  phaseDeriv_sub_right _ A B

@[simp, grind =] theorem phaseCoordDeriv_neg (j : Fin (2 * d)) (A : ContSesqForm Eucl F G) :
    phaseCoordDeriv j (-A) = -phaseCoordDeriv j A := phaseDeriv_neg_right _ A

@[simp, grind =] theorem phaseCoordDeriv_smul (j : Fin (2 * d)) (c : ℂ)
    (A : ContSesqForm Eucl F G) :
    phaseCoordDeriv j (c • A) = c • phaseCoordDeriv j A := phaseDeriv_smul_right _ c A

/-- Directional phase-space differentiation preserves Hermitian symmetry. -/
theorem isHermitian_phaseDeriv [StarAddMonoid G] [StarModule ℂ G]
    {A : ContSesqForm Eucl F G} (hA : A.IsHermitian) (w : Eucl × Eucl) :
    (A.phaseDeriv w).IsHermitian :=
  hA.I_smul_commutator (SchwartzMap.sympOpCLM w)

/-- Coordinate phase-space differentiation preserves Hermitian symmetry. -/
theorem isHermitian_phaseCoordDeriv [StarAddMonoid G] [StarModule ℂ G]
    {A : ContSesqForm Eucl F G} (hA : A.IsHermitian) (j : Fin (2 * d)) :
    (A.phaseCoordDeriv j).IsHermitian :=
  isHermitian_phaseDeriv hA _

/-- Iterated coordinate phase-space differentiation preserves Hermitian symmetry. -/
theorem isHermitian_iteratedPhaseCoordDeriv [StarAddMonoid G] [StarModule ℂ G]
    {A : ContSesqForm Eucl F G} (hA : A.IsHermitian) (js : List (Fin (2 * d))) :
    (iteratedPhaseCoordDeriv js A).IsHermitian := by
  induction js with
  | nil => exact hA
  | cons j js ih => exact isHermitian_phaseCoordDeriv ih j

end PhaseDeriv

/-! ### 3. Commutation with `extendVec` and shift covariance -/

section ExtendVecAndCovariance

section SmulVecHelpers

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma weylOpCLE_smulVec (z : Eucl × Eucl) (ψ : 𝓢(Eucl, ℂ)) (v : K) :
    SchwartzMap.weylOpCLE z (SchwartzMap.smulVec ψ v) =
      SchwartzMap.smulVec (SchwartzMap.weylOpCLE z ψ) v := by
  ext y
  simp [SchwartzMap.weylOpCLE_apply, SchwartzMap.weylOpFun_apply, SchwartzMap.smulVec_apply,
    smul_smul]

private lemma sympOpCLM_smulVec (w : Eucl × Eucl) (ψ : 𝓢(Eucl, ℂ)) (v : K) :
    SchwartzMap.sympOpCLM w (SchwartzMap.smulVec ψ v) =
      SchwartzMap.smulVec (SchwartzMap.sympOpCLM w ψ) v := by
  ext y
  let L : ℂ →L[ℝ] K := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hfn : ⇑(SchwartzMap.smulVec ψ v) = L ∘ ⇑ψ := funext fun x ↦ SchwartzMap.smulVec_apply ψ v x
  have hderiv : ∂_{w.1} (SchwartzMap.smulVec ψ v) y = (∂_{w.1} ψ y) • v := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfn,
      (L.hasFDerivAt.comp y (ψ.differentiableAt (x := y)).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  simp only [SchwartzMap.sympOpCLM_apply, SchwartzMap.smulVec_apply, hderiv, smul_smul,
    smul_eq_mul, sub_smul]

end SmulVecHelpers

section ExtendVec

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Canonical vector extension `extendVec` commutes with `translateForm`. -/
@[simp, grind =] theorem extendVec_translateForm (z : Eucl × Eucl)
    (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    (A.translateForm z).extendVec = A.extendVec.translateForm z :=
  A.extendVec_compCLM_smulVec _ _ (weylOpCLE_smulVec (-z))

/-- Canonical vector extension `extendVec` commutes with `translatePhaseForm`. -/
@[simp, grind =] theorem extendVec_translatePhaseForm (z : EuclideanSpace ℝ (Fin (2 * d)))
    (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    (A.translatePhaseForm z).extendVec = A.extendVec.translatePhaseForm z :=
  extendVec_translateForm (SchwartzMap.phaseCoordCLE d z) A

/-- Canonical vector extension `extendVec` commutes with `phaseDeriv`. -/
@[simp, grind =] theorem extendVec_phaseDeriv (w : Eucl × Eucl)
    (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    (A.phaseDeriv w).extendVec = A.extendVec.phaseDeriv w := by
  rw [phaseDeriv, LinearMap.map_smul, A.extendVec_commutator_smulVec _ _ (sympOpCLM_smulVec w),
    ← phaseDeriv]

/-- Canonical vector extension `extendVec` commutes with `phaseCoordDeriv`. -/
@[simp, grind =] theorem extendVec_phaseCoordDeriv (j : Fin (2 * d))
    (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    (A.phaseCoordDeriv j).extendVec = A.extendVec.phaseCoordDeriv j :=
  extendVec_phaseDeriv _ A

/-- Canonical vector extension `extendVec` commutes with `iteratedPhaseCoordDeriv`. -/
@[simp, grind =] theorem extendVec_iteratedPhaseCoordDeriv (js : List (Fin (2 * d)))
    (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    (iteratedPhaseCoordDeriv js A).extendVec = iteratedPhaseCoordDeriv js A.extendVec := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [ih]

end ExtendVec

section Covariance

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma weylOpCLE_neg_sympOpCLM (z w : Eucl × Eucl) (f : 𝓢(Eucl, F)) :
    SchwartzMap.weylOpCLE (-z) (SchwartzMap.sympOpCLM w f) =
      SchwartzMap.sympOpCLM w (SchwartzMap.weylOpCLE (-z) f) +
        (PhaseSpace.sympForm w (-z) : ℂ) • SchwartzMap.weylOpCLE (-z) f := by
  have h := SchwartzMap.weylOpCLE_sympOpCLM_weylOpCLE_neg (-z) w (SchwartzMap.weylOpCLE (-z) f)
  have hcancel : SchwartzMap.weylOpCLE (-(-z)) (SchwartzMap.weylOpCLE (-z) f) = f := by
    rw [neg_neg, SchwartzMap.weylOpCLE_apply_weylOpCLE]; simp
  rwa [hcancel] at h

/-- Phase-space derivatives commute with phase-space translations:
`∇_w (α_z A) = α_z (∇_w A)` (the scalar observable shift cancels in the form commutator). -/
@[grind =]
theorem phaseDeriv_translateForm (z w : Eucl × Eucl) (A : ContSesqForm Eucl F G) :
    (A.translateForm z).phaseDeriv w = (A.phaseDeriv w).translateForm z := by
  have hr : star (PhaseSpace.sympForm w (-z) : ℂ) = (PhaseSpace.sympForm w (-z) : ℂ) :=
    Complex.conj_ofReal _
  refine ext fun φ ψ ↦ ?_
  rw [phaseDeriv_apply, translateForm_apply, translateForm_apply, translateForm_apply,
    phaseDeriv_apply, weylOpCLE_neg_sympOpCLM, weylOpCLE_neg_sympOpCLM,
    A.map_add_right, A.map_add_left, A.map_smul_right, A.map_smul_left, hr]
  congr 1; abel

/-- Coordinate phase-space derivatives commute with `translatePhaseForm`. -/
@[grind =]
theorem phaseCoordDeriv_translatePhaseForm (z : EuclideanSpace ℝ (Fin (2 * d)))
    (j : Fin (2 * d)) (A : ContSesqForm Eucl F G) :
    (A.translatePhaseForm z).phaseCoordDeriv j = (A.phaseCoordDeriv j).translatePhaseForm z :=
  phaseDeriv_translateForm (SchwartzMap.phaseCoordCLE d z) _ A

end Covariance

end ExtendVecAndCovariance

/-! ### 4. Smoothness, Fréchet derivative, FTC, and oscillation bounds -/

section Calculus

section Continuity

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Continuity of `z ↦ (A.translateForm z) φ ψ` for fixed Schwartz test functions `φ, ψ`. -/
@[fun_prop]
theorem continuous_translateForm_apply (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    Continuous fun z : Eucl × Eucl ↦ (A.translateForm z) φ ψ :=
  A.continuous_apply.comp <|
    ((SchwartzMap.continuous_weylOpCLE_apply φ).comp continuous_neg).prodMk
      ((SchwartzMap.continuous_weylOpCLE_apply ψ).comp continuous_neg)

/-- Continuity of `z ↦ (A.translatePhaseForm z) φ ψ` on `EuclideanSpace ℝ (Fin (2 * d))`. -/
@[fun_prop]
theorem continuous_translatePhaseForm_apply (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    Continuous fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ (A.translatePhaseForm z) φ ψ :=
  (continuous_translateForm_apply A φ ψ).comp (SchwartzMap.phaseCoordCLE d).continuous

end Continuity

section PartialToFDeriv

private lemma hasFDerivAt_euclideanSpace_of_partial {N : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin N) → G) (g : Fin N → EuclideanSpace ℝ (Fin N) → G)
    (hg_cont : ∀ j : Fin N, Continuous (g j))
    (hg_deriv : ∀ (z : EuclideanSpace ℝ (Fin N)) (j : Fin N),
      HasDerivAt (fun t : ℝ ↦ f (z + t • EuclideanSpace.single j (1 : ℝ))) (g j z) 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt f (∑ j : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (g j x)) x := by
  let P : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k h ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), h i • EuclideanSpace.single i (1 : ℝ)
  have hP0 (h : EuclideanSpace ℝ (Fin N)) : P 0 h = 0 := by simp [P]
  have hPN (h : EuclideanSpace ℝ (Fin N)) : P N h = h := by
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.1 < N) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    simpa [P, hfilt, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr h
  have hPsucc (j : Fin N) (h : EuclideanSpace ℝ (Fin N)) :
      P (j.1 + 1) h = P j.1 h + h j • EuclideanSpace.single j (1 : ℝ) := by
    have hset : Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun hi ↦ ?_, fun h' ↦ h'.elim (fun hij ↦ by subst hij; omega) (by omega)⟩
      by_cases hij : i = j
      · exact Or.inl hij
      · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; exact Or.inr (by omega)
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1) := by simp
    dsimp only [P]; rw [hset, Finset.sum_insert hj_not, add_comm]
  have hP_norm (k : ℕ) (h : EuclideanSpace ℝ (Fin N)) : ‖P k h‖ ≤ (N : ℝ) * ‖h‖ := by
    calc ‖P k h‖ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k),
            ‖h i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), ‖h‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one]; exact PiLp.norm_apply_le h i
      _ ≤ (N : ℝ) * ‖h‖ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have hterm (j : Fin N) :
      (fun h : EuclideanSpace ℝ (Fin N) ↦
        f (x + P j.1 h + h j • EuclideanSpace.single j (1 : ℝ)) -
          f (x + P j.1 h) - h j • g j x) =o[𝓝 0] fun h ↦ h := by
    rw [isLittleO_iff]; intro ε hε
    let ej := EuclideanSpace.single j (1 : ℝ)
    obtain ⟨δ, hδ, hgj⟩ := Metric.continuousAt_iff.mp (hg_cont j).continuousAt ε hε
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds 0 (div_pos hδ (by positivity : 0 < (N : ℝ) + 1))) fun h hh ↦ ?_
    rw [mem_ball_zero_iff] at hh
    let γ : ℝ → G := fun s ↦ f (x + P j.1 h + (s * h j) • ej) - s • (h j • g j x)
    let γ' : ℝ → G := fun s ↦ h j • (g j (x + P j.1 h + (s * h j) • ej) - g j x)
    have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' s) (Icc 0 1) s := fun s _ ↦ by
      have h0 : HasDerivAt (fun τ : ℝ ↦ f ((x + P j.1 h + (s * h j) • ej) + τ • ej))
          (g j (x + P j.1 h + (s * h j) • ej)) (((s - s) * h j : ℝ)) := by
        simpa only [sub_self, zero_mul] using hg_deriv (x + P j.1 h + (s * h j) • ej) j
      have h1 : HasDerivAt (fun u : ℝ ↦ f (x + P j.1 h + (u * h j) • ej))
          (h j • g j (x + P j.1 h + (s * h j) • ej)) s := by
        refine ((h0.scomp s (((hasDerivAt_id s).sub_const s).mul_const
          (h j))).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv (by rw [one_mul])
        dsimp only [Function.comp_apply, id_eq]
        have hring : s * h j + (u - s) * h j = u * h j := by ring
        rw [add_assoc (x + P j.1 h), ← add_smul, hring]
      have h2 : HasDerivAt (fun u : ℝ ↦ u • (h j • g j x)) (h j • g j x) s :=
        ((hasDerivAt_id s).smul_const (h j • g j x)).congr_deriv (one_smul ℝ _)
      exact ((h1.sub h2).congr_deriv (smul_sub _ _ _).symm).hasDerivWithinAt
    have hγ_bd : ∀ s ∈ Ico (0 : ℝ) 1, ‖γ' s‖ ≤ ε * ‖h‖ := fun s hs ↦ by
      have hdist : dist (x + P j.1 h + (s * h j) • ej) x < δ := by
        rw [dist_eq_norm, show x + P j.1 h + (s * h j) • ej - x = P j.1 h + (s * h j) • ej by abel]
        have hsj : ‖(s * h j) • ej‖ ≤ ‖h‖ := by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans (PiLp.norm_apply_le h j)
        calc ‖P j.1 h + (s * h j) • ej‖ ≤ ‖P j.1 h‖ + ‖(s * h j) • ej‖ := norm_add_le _ _
          _ ≤ (N : ℝ) * ‖h‖ + ‖h‖ := add_le_add (hP_norm j.1 h) hsj
          _ = ((N : ℝ) + 1) * ‖h‖ := by ring
          _ < ((N : ℝ) + 1) * (δ / ((N : ℝ) + 1)) := by gcongr
          _ = δ := mul_div_cancel₀ _ (by positivity)
      rw [norm_smul, mul_comm ε]
      exact mul_le_mul (PiLp.norm_apply_le h j)
        (by simpa [dist_eq_norm] using (hgj hdist).le) (norm_nonneg _) (norm_nonneg h)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hγ_deriv hγ_bd
    have hγ_diff : γ 1 - γ 0 = f (x + P j.1 h + h j • ej) - f (x + P j.1 h) - h j • g j x := by
      simp only [γ, one_mul, zero_mul, zero_smul, add_zero, one_smul]; abel
    rwa [hγ_diff] at hmv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsLittleO.sum (s := Finset.univ) fun j _ ↦ hterm j).congr_left fun h ↦ ?_
  have htele : ∑ j : Fin N, (f (x + P (j.1 + 1) h) - f (x + P j.1 h)) = f (x + h) - f x := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (x + P (k + 1) h) - f (x + P k h)) N,
      Finset.sum_range_sub (fun k ↦ f (x + P k h)) N, hPN, hP0, add_zero]
  rw [Finset.sum_apply]
  simp_rw [add_assoc x (P _ h), ← hPsucc _ h]
  rw [Finset.sum_sub_distrib, htele, FunLike.coe_sum, Finset.sum_apply]
  rfl

end PartialToFDeriv

section Derivatives

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma hasDerivAt_translateForm_zero_apply (A : ContSesqForm Eucl F G) (w : Eucl × Eucl)
    (φ ψ : 𝓢(Eucl, F)) :
    HasDerivAt (fun t : ℝ ↦ (A.translateForm (t • w)) φ ψ) ((A.phaseDeriv w) φ ψ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let φt : ℝ → 𝓢(Eucl, F) := fun t ↦ SchwartzMap.weylOpCLE (-(t • w)) φ
  let ψt : ℝ → 𝓢(Eucl, F) := fun t ↦ SchwartzMap.weylOpCLE (-(t • w)) ψ
  have hφ_cont : Tendsto φt (𝓝[≠] 0) (𝓝 φ) := by
    have hc : Continuous φt := (SchwartzMap.continuous_weylOpCLE_apply φ).comp (by fun_prop)
    have h0 : φt 0 = φ := by simp [φt]
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ ↦ A (φt t) (t⁻¹ • (ψt t - ψ))) (𝓝[≠] 0)
      (𝓝 (A φ (-Complex.I • SchwartzMap.sympOpCLM w ψ))) :=
    (A.continuous_apply.tendsto _).comp
      (hφ_cont.prodMk_nhds (SchwartzMap.tendsto_slope_weylOpCLE_neg w ψ))
  have h2 : Tendsto (fun t : ℝ ↦ A (t⁻¹ • (φt t - φ)) ψ) (𝓝[≠] 0)
      (𝓝 (A (-Complex.I • SchwartzMap.sympOpCLM w φ) ψ)) :=
    ((A.continuous_left ψ).tendsto _).comp (SchwartzMap.tendsto_slope_weylOpCLE_neg w φ)
  have hstar_I : star (-Complex.I) = Complex.I := by simp
  have hlim_eq : A φ (-Complex.I • SchwartzMap.sympOpCLM w ψ) +
      A (-Complex.I • SchwartzMap.sympOpCLM w φ) ψ = (A.phaseDeriv w) φ ψ := by
    rw [A.map_smul_right, A.map_smul_left, hstar_I, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      phaseDeriv_apply]
  have hfun_eq : (fun t : ℝ ↦ t⁻¹ • ((A.translateForm (((0 : ℝ) + t) • w)) φ ψ -
        (A.translateForm ((0 : ℝ) • w)) φ ψ)) =
      fun t : ℝ ↦ A (φt t) (t⁻¹ • (ψt t - ψ)) + A (t⁻¹ • (φt t - φ)) ψ := by
    funext t
    rw [zero_add, zero_smul, translateForm_zero, translateForm_apply]
    change t⁻¹ • (A (φt t) (ψt t) - A φ ψ) = _
    have hsplit : A (φt t) (ψt t) - A φ ψ = A (φt t) (ψt t - ψ) + A (φt t - φ) ψ := by
      rw [A.map_sub_right, A.map_sub_left]; abel
    rw [hsplit, smul_add, RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹,
      RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹, RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹,
      RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹, A.map_smul_right, A.map_smul_left]
    congr 2; exact (Complex.conj_ofReal t⁻¹).symm
  rw [hfun_eq, ← hlim_eq]
  exact h1.add h2

/-- Directional derivative of `t ↦ (A.translateForm (z + t • w)) φ ψ` at `t = 0`:
`d/dt|_{t=0} (α_{z + t w} A)(φ, ψ) = (α_z (∇_w A))(φ, ψ)`. -/
theorem hasDerivAt_translateForm_apply (A : ContSesqForm Eucl F G) (z w : Eucl × Eucl)
    (φ ψ : 𝓢(Eucl, F)) :
    HasDerivAt (fun t : ℝ ↦ (A.translateForm (z + t • w)) φ ψ)
      (((A.phaseDeriv w).translateForm z) φ ψ) 0 := by
  have heq : (fun t : ℝ ↦ (A.translateForm (z + t • w)) φ ψ) =
      fun t : ℝ ↦ (A.translateForm (t • w))
        (SchwartzMap.weylOpCLE (-z) φ) (SchwartzMap.weylOpCLE (-z) ψ) := by
    funext t; rw [translateForm_add, translateForm_apply]
  rw [heq, translateForm_apply]
  exact hasDerivAt_translateForm_zero_apply A w
    (SchwartzMap.weylOpCLE (-z) φ) (SchwartzMap.weylOpCLE (-z) ψ)

/-- Fréchet derivative of `z ↦ (A.translatePhaseForm z) φ ψ` at any phase-space point `z`. -/
theorem hasFDerivAt_translatePhaseForm_apply (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F))
    (z : EuclideanSpace ℝ (Fin (2 * d))) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * d)) ↦ (A.translatePhaseForm u) φ ψ)
      (∑ j : Fin (2 * d),
        (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
          (((A.phaseCoordDeriv j).translatePhaseForm z) φ ψ))
      z := by
  refine hasFDerivAt_euclideanSpace_of_partial
    (fun u ↦ (A.translatePhaseForm u) φ ψ)
    (fun j u ↦ ((A.phaseCoordDeriv j).translatePhaseForm u) φ ψ)
    (fun j ↦ continuous_translatePhaseForm_apply (A.phaseCoordDeriv j) φ ψ)
    (fun u j ↦ ?_) z
  have hlin : (fun t : ℝ ↦ (A.translatePhaseForm (u + t • EuclideanSpace.single j (1 : ℝ))) φ ψ) =
      fun t : ℝ ↦ (A.translateForm (SchwartzMap.phaseCoordCLE d u +
        t • SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ)))) φ ψ := by
    funext t; rw [translatePhaseForm_def, map_add, map_smul]
  rw [hlin, phaseCoordDeriv_def, translatePhaseForm_def]
  exact hasDerivAt_translateForm_apply A (SchwartzMap.phaseCoordCLE d u)
    (SchwartzMap.phaseCoordCLE d (EuclideanSpace.single j (1 : ℝ))) φ ψ

private lemma contDiff_nat_translatePhaseForm_apply (n : ℕ) (A : ContSesqForm Eucl F G)
    (φ ψ : 𝓢(Eucl, F)) :
    ContDiff ℝ n fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ (A.translatePhaseForm z) φ ψ := by
  induction n generalizing A with
  | zero => exact contDiff_zero.mpr (continuous_translatePhaseForm_apply A φ ψ)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    refine (contDiff_succ_iff_fderiv_apply (𝕜 := ℝ)
      (f := fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ (A.translatePhaseForm z) φ ψ)).mpr
      ⟨fun z ↦ (hasFDerivAt_translatePhaseForm_apply A φ ψ z).differentiableAt,
        by simp, fun v ↦ ?_⟩
    have hfderiv : (fun z ↦ fderiv ℝ (fun u ↦ (A.translatePhaseForm u) φ ψ) z v) =
        fun z ↦ ∑ j : Fin (2 * d), v j • (((A.phaseCoordDeriv j).translatePhaseForm z) φ ψ) := by
      funext z
      rw [(hasFDerivAt_translatePhaseForm_apply A φ ψ z).fderiv, FunLike.coe_sum, Finset.sum_apply]
      rfl
    rw [hfderiv]
    exact ContDiff.sum fun j _ ↦ (ih (A.phaseCoordDeriv j)).const_smul (v j)

/-- Smoothness (`C^∞`) of `z ↦ (A.translatePhaseForm z) φ ψ` on `EuclideanSpace ℝ (Fin (2 * d))`.
-/
theorem contDiff_translatePhaseForm_apply (A : ContSesqForm Eucl F G) (φ ψ : 𝓢(Eucl, F)) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ (A.translatePhaseForm z) φ ψ :=
  contDiff_infty.mpr fun n ↦ contDiff_nat_translatePhaseForm_apply n A φ ψ

end Derivatives

section FTCAndOscillation

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Fundamental theorem of calculus for phase-space translations along `t ↦ t • z` (`t ∈ [0, 1]`):
`(α_z A - A)(φ, ψ) = ∫ t in (0 : ℝ)..1, ∑ j, z_j (α_{t • z} (∂_j A))(φ, ψ)`. -/
theorem translatePhaseForm_sub_apply (A : ContSesqForm Eucl F G)
    (z : EuclideanSpace ℝ (Fin (2 * d))) (φ ψ : 𝓢(Eucl, F)) :
    (A.translatePhaseForm z - A) φ ψ =
      ∫ t in (0 : ℝ)..1,
        ∑ j : Fin (2 * d),
          (z j : ℂ) • (((A.phaseCoordDeriv j).translatePhaseForm (t • z)) φ ψ) := by
  let g : ℝ → G := fun t ↦ (A.translatePhaseForm (t • z)) φ ψ
  let g' : ℝ → G := fun t ↦
    ∑ j : Fin (2 * d), (z j : ℂ) • (((A.phaseCoordDeriv j).translatePhaseForm (t • z)) φ ψ)
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have hc := (hasFDerivAt_translatePhaseForm_apply A φ ψ (t • z)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const z).congr_deriv (one_smul ℝ z))
    refine hc.congr_deriv ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [g', ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hg'_cont : Continuous g' :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.smul <|
      (continuous_translatePhaseForm_apply (A.phaseCoordDeriv j) φ ψ).comp
        (continuous_id.smul continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hg1 : g 1 = (A.translatePhaseForm z) φ ψ := by dsimp only [g]; rw [one_smul]
  have hg0 : g 0 = A φ ψ := by dsimp only [g]; rw [zero_smul, translatePhaseForm_zero]
  rw [hftc, hg1, hg0, sub_apply]

/-- If all second coordinate phase-space derivatives `(A.phaseCoordDeriv i).phaseCoordDeriv j` have
finite `L²`-form norm, then there exists `c > 0` bounding the first-derivative oscillation
`(A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).lpNorm ≤ c * (1 + ‖z‖)`. -/
theorem lpNorm_translatePhaseForm_sub_le_of_secondDeriv (A : ContSesqForm Eucl F G)
    (hA : ∀ i j : Fin (2 * d), ((A.phaseCoordDeriv i).phaseCoordDeriv j).lpNorm < ⊤) :
    ∃ c > 0, ∀ (j : Fin (2 * d)) (z : EuclideanSpace ℝ (Fin (2 * d))),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖)) := by
  let M : Fin (2 * d) → Fin (2 * d) → ℝ :=
    fun i k ↦ (((A.phaseCoordDeriv i).phaseCoordDeriv k).lpNorm).toReal
  let c : ℝ := 1 + ∑ i : Fin (2 * d), ∑ k : Fin (2 * d), M i k
  have hM_nonneg (i k : Fin (2 * d)) : 0 ≤ M i k := ENNReal.toReal_nonneg
  have hc_pos : 0 < c := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hM_nonneg i k]
  refine ⟨c, hc_pos, fun j z ↦ ?_⟩
  rw [show A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z =
    -((A.phaseCoordDeriv j).translatePhaseForm z - A.phaseCoordDeriv j) by abel, lpNorm_neg,
    lpNorm_le_iff]
  intro φ ψ
  let nφ := ‖φ.toLp 2 (volume : Measure Eucl)‖
  let nψ := ‖ψ.toLp 2 (volume : Measure Eucl)‖
  have hstep (t : ℝ) :
      ‖∑ k : Fin (2 * d), (z k : ℂ) •
          ((((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm (t • z)) φ ψ)‖ ≤
        (c * (1 + ‖z‖)) * nφ * nψ := by
    have hterm (k : Fin (2 * d)) :
        ‖(z k : ℂ) •
            ((((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm (t • z)) φ ψ)‖ ≤
          (M j k * ‖z‖) * nφ * nψ := by
      have hzk : ‖(z k : ℂ)‖ ≤ ‖z‖ := by
        simpa only [Complex.norm_real] using PiLp.norm_apply_le z k
      have hB := (((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm
        (t • z)).enorm_apply_le_lpNorm φ ψ
      rw [lpNorm_translatePhaseForm] at hB
      have hB_real : ‖(((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm (t • z)) φ ψ‖ ≤
          M j k * nφ * nψ := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ENNReal.ofReal_mul (mul_nonneg (hM_nonneg j k) (norm_nonneg _)),
          ENNReal.ofReal_mul (hM_nonneg j k), ENNReal.ofReal_toReal (hA j k).ne]
        simpa only [ofReal_norm, nφ, nψ] using hB
      rw [norm_smul]
      exact (mul_le_mul hzk hB_real (norm_nonneg _) (norm_nonneg z)).trans_eq (by ring)
    have hsum_M : ∑ k : Fin (2 * d), M j k ≤ c := by
      have hj : ∑ k : Fin (2 * d), M j k ≤ ∑ i : Fin (2 * d), ∑ k : Fin (2 * d), M i k :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hM_nonneg i k)
          (Finset.mem_univ j)
      linarith
    have hcoef : (∑ k : Fin (2 * d), M j k) * ‖z‖ ≤ c * (1 + ‖z‖) :=
      mul_le_mul hsum_M (by linarith [norm_nonneg z]) (norm_nonneg z) hc_pos.le
    calc ‖∑ k : Fin (2 * d), (z k : ℂ) •
            ((((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm (t • z)) φ ψ)‖
        ≤ ∑ k : Fin (2 * d), ‖(z k : ℂ) •
            ((((A.phaseCoordDeriv j).phaseCoordDeriv k).translatePhaseForm (t • z)) φ ψ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin (2 * d), (M j k * ‖z‖) * nφ * nψ := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((∑ k : Fin (2 * d), M j k) * ‖z‖) * (nφ * nψ) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ ≤ (c * (1 + ‖z‖)) * (nφ * nψ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (c * (1 + ‖z‖)) * nφ * nψ := (mul_assoc _ _ _).symm
  have hint_le : ‖((A.phaseCoordDeriv j).translatePhaseForm z - A.phaseCoordDeriv j) φ ψ‖ ≤
      (c * (1 + ‖z‖)) * nφ * nψ := by
    rw [translatePhaseForm_sub_apply]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := (c * (1 + ‖z‖)) * nφ * nψ) (fun t _ ↦ hstep t)
  have hc1z : 0 ≤ c * (1 + ‖z‖) := mul_nonneg hc_pos.le (by positivity)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc1z,
    ← ENNReal.ofReal_mul (mul_nonneg hc1z (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hint_le

end FTCAndOscillation

end Calculus

/-! ### 5. Identity and canonical coordinate observable forms -/

section CoordObsForm

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- The identity sesquilinear form `(φ, ψ) ↦ ⟪ψ.toLp 2 volume, φ.toLp 2 volume⟫_ℂ` on `𝓢(Eucl, ℂ)`.
-/
def identityForm : ContSesqForm Eucl ℂ ℂ :=
  let toL2 := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Eucl)
  mk'
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ ⟪toL2 ψ, toL2 φ⟫_ℂ
          map_add' := fun ψ₁ ψ₂ ↦ by
            change ⟪toL2 (ψ₁ + ψ₂), toL2 φ⟫_ℂ = ⟪toL2 ψ₁, toL2 φ⟫_ℂ + ⟪toL2 ψ₂, toL2 φ⟫_ℂ
            rw [map_add, inner_add_left]
          map_smul' := fun c ψ ↦ by
            change ⟪toL2 (c • ψ), toL2 φ⟫_ℂ = starRingEnd ℂ c • ⟪toL2 ψ, toL2 φ⟫_ℂ
            rw [map_smul, inner_smul_left]; rfl }
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun ψ ↦ by
        change ⟪toL2 ψ, toL2 (φ₁ + φ₂)⟫_ℂ = ⟪toL2 ψ, toL2 φ₁⟫_ℂ + ⟪toL2 ψ, toL2 φ₂⟫_ℂ
        rw [map_add, inner_add_right]
      map_smul' := fun c φ ↦ LinearMap.ext fun ψ ↦ by
        change ⟪toL2 ψ, toL2 (c • φ)⟫_ℂ = c • ⟪toL2 ψ, toL2 φ⟫_ℂ
        rw [map_smul, inner_smul_right]; rfl }
    ((toL2.continuous.comp continuous_snd).inner (toL2.continuous.comp continuous_fst))

@[simp, grind =] theorem identityForm_apply (φ ψ : 𝓢(Eucl, ℂ)) :
    identityForm φ ψ = ⟪ψ.toLp 2 (volume : Measure Eucl), φ.toLp 2 (volume : Measure Eucl)⟫_ℂ :=
  rfl

/-- The identity sesquilinear form `identityForm` is Hermitian. -/
theorem isHermitian_identityForm : (identityForm (d := d)).IsHermitian := fun ψ ↦ by
  rw [isSelfAdjoint_iff, identityForm_apply, Complex.star_def, inner_self_conj]

/-- Phase-space translation leaves `identityForm` invariant. -/
@[simp, grind =] theorem translateForm_identityForm (z : Eucl × Eucl) :
    translateForm z (identityForm (d := d)) = identityForm := by
  ext φ ψ
  simp only [translateForm_apply, identityForm_apply, ← MeasureTheory.Lp.weylOpLp_toLp,
    LinearIsometryEquiv.inner_map_map]

/-- The canonical coordinate observable sesquilinear form corresponding to
`u · R = u.1 · Q + u.2 · P = sympOpCLM (u.2, -u.1)` paired against the `L²` inner product. -/
def coordObsForm (u : Eucl × Eucl) : ContSesqForm Eucl ℂ ℂ :=
  identityForm.precompLeft (SchwartzMap.sympOpCLM (u.2, -u.1))

@[simp, grind =] theorem coordObsForm_apply (u : Eucl × Eucl) (φ ψ : 𝓢(Eucl, ℂ)) :
    coordObsForm u φ ψ =
      ⟪ψ.toLp 2 (volume : Measure Eucl),
        (SchwartzMap.sympOpCLM (u.2, -u.1) φ).toLp 2 (volume : Measure Eucl)⟫_ℂ := rfl

private lemma inner_toLp_eq_integral (f g : 𝓢(Eucl, ℂ)) :
    ⟪f.toLp 2 (volume : Measure Eucl), g.toLp 2 (volume : Measure Eucl)⟫_ℂ =
      ∫ x : Eucl, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]

/-- The canonical coordinate observable form `coordObsForm u` is Hermitian. -/
theorem isHermitian_coordObsForm (u : Eucl × Eucl) : (coordObsForm u).IsHermitian := fun ψ ↦ by
  rw [isSelfAdjoint_iff, coordObsForm_apply, Complex.star_def, inner_conj_symm,
    inner_toLp_eq_integral, inner_toLp_eq_integral, SchwartzMap.integral_inner_sympOpCLM]

/-- Phase-space translation of the canonical coordinate observable form:
`α_z (u · R) = u · R + (⟪u.1, z.1⟫_ℝ + ⟪u.2, z.2⟫_ℝ) • 1`. -/
@[simp, grind =]
theorem translateForm_coordObsForm (z u : Eucl × Eucl) :
    translateForm z (coordObsForm u) =
      coordObsForm u + ((⟪u.1, z.1⟫_ℝ + ⟪u.2, z.2⟫_ℝ : ℝ) : ℂ) • identityForm := by
  refine ext fun φ ψ ↦ ?_
  rw [translateForm_apply, coordObsForm_apply, add_apply, smul_apply, coordObsForm_apply,
    identityForm_apply, ← (MeasureTheory.Lp.weylOpLp z).inner_map_map,
    MeasureTheory.Lp.weylOpLp_toLp, MeasureTheory.Lp.weylOpLp_toLp]
  have hcancel : SchwartzMap.weylOpCLE z (SchwartzMap.weylOpCLE (-z) ψ) = ψ := by
    rw [SchwartzMap.weylOpCLE_apply_weylOpCLE]; simp
  rw [hcancel, SchwartzMap.weylOpCLE_sympOpCLM_weylOpCLE_neg,
    show (SchwartzMap.sympOpCLM (u.2, -u.1) φ +
      (PhaseSpace.sympForm (u.2, -u.1) z : ℂ) • φ).toLp 2 volume =
      (SchwartzMap.sympOpCLM (u.2, -u.1) φ).toLp 2 volume +
        (PhaseSpace.sympForm (u.2, -u.1) z : ℂ) • φ.toLp 2 volume from by
      simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add, map_smul],
    inner_add_right, inner_smul_right]
  have hsymp : PhaseSpace.sympForm (u.2, -u.1) z = ⟪u.1, z.1⟫_ℝ + ⟪u.2, z.2⟫_ℝ := by
    rw [PhaseSpace.sympForm_apply, inner_neg_right, sub_neg_eq_add, real_inner_comm z.1 u.1,
      add_comm]
  rw [hsymp]; rfl

/-- Phase-space derivative of `identityForm` vanishes identically. -/
@[simp, grind =]
theorem phaseDeriv_identityForm (w : Eucl × Eucl) :
    phaseDeriv w (identityForm (d := d)) = 0 := by
  refine ext fun φ ψ ↦ ?_
  rw [phaseDeriv_apply, identityForm_apply, identityForm_apply, zero_apply,
    inner_toLp_eq_integral, inner_toLp_eq_integral, SchwartzMap.integral_inner_sympOpCLM,
    sub_self, smul_zero]

/-- Phase-space derivative of `coordObsForm u` in direction `w` equals
`(⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ) • identityForm`. -/
@[simp, grind =]
theorem phaseDeriv_coordObsForm (w u : Eucl × Eucl) :
    phaseDeriv w (coordObsForm u) =
      ((⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ : ℝ) : ℂ) • identityForm := by
  refine ext fun φ ψ ↦ ?_
  have h1 := hasDerivAt_translateForm_apply (coordObsForm u) 0 w φ ψ
  simp only [zero_add, translateForm_zero] at h1
  have hfun : (fun t : ℝ ↦ (translateForm (t • w) (coordObsForm u)) φ ψ) =
      fun t : ℝ ↦ coordObsForm u φ ψ +
        ((t * (⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ) : ℝ) : ℂ) * identityForm φ ψ := by
    funext t
    rw [translateForm_coordObsForm, add_apply, smul_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, mul_add, smul_eq_mul]
  rw [hfun] at h1
  have h2 : HasDerivAt
      (fun t : ℝ ↦ coordObsForm u φ ψ +
        ((t * (⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ) : ℝ) : ℂ) * identityForm φ ψ)
      (((⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ : ℝ) : ℂ) * identityForm φ ψ) 0 := by
    simpa using (((((hasDerivAt_id (0 : ℝ)).mul_const
      (⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ)).ofReal_comp).mul_const
      (identityForm φ ψ)).const_add (coordObsForm u φ ψ))
  simpa only [smul_apply, smul_eq_mul] using h1.unique h2

end CoordObsForm

end PhaseSpace.ContSesqForm
