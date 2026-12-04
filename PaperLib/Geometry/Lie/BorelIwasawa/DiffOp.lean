/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.BorelIwasawa.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.VectorField

/-!
# Left-Invariant Matrix Differential Operators and Casimir Operators on GL(n, ℝ)

For every `n : ℕ`, smooth complex-valued functions on `GL (Fin n) ℝ` correspond via zero-extension
`matLift` to functions smooth on the open set of invertible real matrices. The Lie algebra
`Mat(n, ℝ)` acts on functions `GL (Fin n) ℝ → ℂ` via the left-invariant first-order matrix
differential operators `matDiffOp X F g = deriv (fun t : ℝ ↦ F (g * unitAddSmul X t)) 0`,
agreeing on smooth functions with `fderiv ℝ (matLift F) g (g * X)`. Iterating along lists of
matrices defines `diffWord` and mixed-partial formulas `iterDerivProd`, while lifting to
`FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)` yields `diffAlgEval`, `IsBiInvariantDiffOp`, and the
Casimir operators `casimirOp m n` and `revCasimirOp m n`.

## Main definitions

* `PaperLib.Matrix.GeneralLinearGroup.matLift`, `PaperLib.Matrix.GeneralLinearGroup.SmoothOnGL`,
  `PaperLib.Matrix.GeneralLinearGroup.unitAddSmul`, `PaperLib.Matrix.GeneralLinearGroup.matDiffOp`,
  `PaperLib.Matrix.GeneralLinearGroup.diffWord`, `PaperLib.Matrix.GeneralLinearGroup.iterDerivProd`,
  `PaperLib.Matrix.GeneralLinearGroup.diffAlgEval`,
  `PaperLib.Matrix.GeneralLinearGroup.IsBiInvariantDiffOp`,
  `PaperLib.Matrix.GeneralLinearGroup.elemDiffOp`, `PaperLib.Matrix.GeneralLinearGroup.casimirOp`,
  `PaperLib.Matrix.GeneralLinearGroup.revCasimirOp`.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.smoothOnGL_iff_contMDiff`,
  `PaperLib.Matrix.GeneralLinearGroup.matDiffOp_eq_fderiv`,
  `PaperLib.Matrix.GeneralLinearGroup.matDiffOp_commutator`,
  `PaperLib.Matrix.GeneralLinearGroup.diffWord_eq_iterDeriv_prod`,
  `PaperLib.Matrix.GeneralLinearGroup.isBiInvariantDiffOp_casimirOp`,
  `PaperLib.Matrix.GeneralLinearGroup.isBiInvariantDiffOp_revCasimirOp`,
  `PaperLib.Matrix.GeneralLinearGroup.casimirOp_two_eq_revCasimirOp_two`.

## References

* S. Helgason, *Groups and Geometric Analysis*, Math. Surveys Monogr. 83, AMS, 2000,
  DOI: 10.1090/surv/083.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, GSM 34, AMS, 2001,
  DOI: 10.1090/gsm/034.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, Birkhäuser, 1996,
  DOI: 10.1007/978-1-4757-2453-0.
-/

public noncomputable section

open TauCeti Matrix Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

-- Use the normed scalar instance's seminormed parent consistently in native matrix models.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace PaperLib.Matrix.GeneralLinearGroup

section SmoothOnGL

variable {n : ℕ}

/-- Lift `F : GL (Fin n) ℝ → ℂ` to `Matrix (Fin n) (Fin n) ℝ` by extending with `0` outside
the invertible locus. -/
def matLift (F : GL (Fin n) ℝ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  by classical exact if h : IsUnit M then F h.unit else 0

theorem matLift_def (F : GL (Fin n) ℝ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matLift F M = by classical exact if h : IsUnit M then F h.unit else 0 := by rfl

/-- Evaluating `matLift F` at an invertible matrix recovers `F h.unit`. -/
theorem matLift_of_isUnit (F : GL (Fin n) ℝ → ℂ) {M : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit M) : matLift F M = F h.unit := by
  classical simp [matLift_def, h]

@[simp, grind =]
theorem matLift_unit (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    matLift F (g : Matrix (Fin n) (Fin n) ℝ) = F g := by
  rw [matLift_of_isUnit F g.isUnit]
  exact congrArg F (Units.ext (IsUnit.unit_spec g.isUnit))

@[simp]
theorem matLift_of_not_isUnit (F : GL (Fin n) ℝ → ℂ) {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ¬ IsUnit M) : matLift F M = 0 := by
  classical simp [matLift_def, h]

/-- Smoothness of `F : GL (Fin n) ℝ → ℂ`, defined as `C^∞` regularity of `matLift F` on the
open set of invertible matrices. -/
def SmoothOnGL (F : GL (Fin n) ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (matLift F) {M | IsUnit M}

theorem smoothOnGL_def (F : GL (Fin n) ℝ → ℂ) :
    SmoothOnGL F = ContDiffOn ℝ ∞ (matLift F) {M | IsUnit M} := by rfl

@[simp, grind =]
theorem smoothOnGL_iff (F : GL (Fin n) ℝ → ℂ) :
    SmoothOnGL F ↔ ContDiffOn ℝ ∞ (matLift F) {M | IsUnit M} := by rfl

/-- `SmoothOnGL F` holds if and only if `F` is manifold-smooth `ContMDiff` on `GL (Fin n) ℝ`. -/
theorem smoothOnGL_iff_contMDiff (F : GL (Fin n) ℝ → ℂ) :
    SmoothOnGL F ↔ ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞ F := by
  rw [smoothOnGL_iff]
  constructor
  · intro hF
    exact ((hF.contMDiffOn).comp_contMDiff Units.contMDiff_val fun g ↦ g.isUnit).congr
      fun g ↦ (matLift_unit F g).symm
  · intro hF M hM
    let g : GL (Fin n) ℝ := hM.unit
    have hg : (g : Matrix (Fin n) (Fin n) ℝ) = M := IsUnit.unit_spec hM
    have hF_diffAt :
        ContDiffAt ℝ ∞ (F ∘ (extChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g).symm) M := by
      have hF_at := (contMDiffAt_iff.mp (hF g)).2
      rw [← hg]
      simpa [contDiffWithinAt_univ, extChartAt_coe, Units.chartAt_apply] using hF_at
    have heq : (F ∘ (extChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g).symm) =ᶠ[𝓝 M] matLift F := by
      filter_upwards [Units.isOpen.mem_nhds hM] with N hN
      have hleft : (extChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g).symm N = hN.unit := by
        have hNu : (hN.unit : Matrix (Fin n) (Fin n) ℝ) = N := IsUnit.unit_spec hN
        calc
          (extChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g).symm N
              = (chartAt (Matrix (Fin n) (Fin n) ℝ) g).symm N := by simp [extChartAt]
          _ = (chartAt (Matrix (Fin n) (Fin n) ℝ) g).symm
                (chartAt (Matrix (Fin n) (Fin n) ℝ) g hN.unit) := by
                rw [Units.chartAt_apply, hNu]
          _ = hN.unit := (chartAt (Matrix (Fin n) (Fin n) ℝ) g).left_inv
                (by rw [Units.chartAt_source]; exact Set.mem_univ _)
      simp only [Function.comp_apply, hleft, matLift_of_isUnit F hN]
    exact (hF_diffAt.congr_of_eventuallyEq heq.symm).contDiffWithinAt

/-- A smooth function on `GL (Fin n) ℝ` has `C^∞` lift at every invertible matrix. -/
theorem SmoothOnGL.contDiffAt_matLift {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) : ContDiffAt ℝ ∞ (matLift F) (g : Matrix (Fin n) (Fin n) ℝ) :=
  ((smoothOnGL_iff F).mp hF).contDiffAt (Units.isOpen.mem_nhds g.isUnit)

/-- A smooth function on `GL (Fin n) ℝ` has differentiable lift at every invertible matrix. -/
theorem SmoothOnGL.differentiableAt_matLift {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) : DifferentiableAt ℝ (matLift F) (g : Matrix (Fin n) (Fin n) ℝ) :=
  (hF.contDiffAt_matLift g).differentiableAt (by simp)

/-- Constant functions are smooth on `GL (Fin n) ℝ`. -/
theorem SmoothOnGL.const (c : ℂ) : SmoothOnGL (fun _ : GL (Fin n) ℝ ↦ c) :=
  (smoothOnGL_iff_contMDiff _).mpr contMDiff_const

/-- The sum of two smooth functions on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.add {F G : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (hG : SmoothOnGL G) :
    SmoothOnGL (fun g ↦ F g + G g) := by
  rw [smoothOnGL_iff]
  exact (((smoothOnGL_iff F).mp hF).add ((smoothOnGL_iff G).mp hG)).congr fun M hM ↦ by
    simp [matLift_of_isUnit _ hM]

/-- The negation of a smooth function on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.neg {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) : SmoothOnGL (fun g ↦ -F g) := by
  rw [smoothOnGL_iff]
  exact ((smoothOnGL_iff F).mp hF).neg.congr fun M hM ↦ by simp [matLift_of_isUnit _ hM]

/-- The difference of two smooth functions on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.sub {F G : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (hG : SmoothOnGL G) :
    SmoothOnGL (fun g ↦ F g - G g) := by
  rw [smoothOnGL_iff]
  exact (((smoothOnGL_iff F).mp hF).sub ((smoothOnGL_iff G).mp hG)).congr fun M hM ↦ by
    simp [matLift_of_isUnit _ hM]

/-- A complex scalar multiple of a smooth function on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.smul (c : ℂ) {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) :
    SmoothOnGL (fun g ↦ c • F g) := by
  rw [smoothOnGL_iff]
  exact ((contDiffOn_const (c := c)).mul ((smoothOnGL_iff F).mp hF)).congr fun M hM ↦ by
    simp [matLift_of_isUnit _ hM]

/-- The pointwise product of two smooth functions on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.mul {F G : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (hG : SmoothOnGL G) :
    SmoothOnGL (fun g ↦ F g * G g) := by
  rw [smoothOnGL_iff]
  exact (((smoothOnGL_iff F).mp hF).mul ((smoothOnGL_iff G).mp hG)).congr fun M hM ↦ by
    simp [matLift_of_isUnit _ hM]

/-- A finite sum of smooth functions on `GL (Fin n) ℝ` is smooth. -/
theorem SmoothOnGL.sum {ι : Type*} (s : Finset ι) {F : ι → GL (Fin n) ℝ → ℂ}
    (hF : ∀ i ∈ s, SmoothOnGL (F i)) : SmoothOnGL (fun g ↦ ∑ i ∈ s, F i g) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using SmoothOnGL.const (n := n) 0
  | @insert a s ha ih =>
    rw [show (fun g ↦ ∑ i ∈ insert a s, F i g) = fun g ↦ F a g + ∑ i ∈ s, F i g from
      funext fun g ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Left translation preserves smoothness on `GL (Fin n) ℝ`. -/
theorem SmoothOnGL.comp_mul_left (h : GL (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) : SmoothOnGL (fun x ↦ F (h * x)) :=
  (smoothOnGL_iff_contMDiff _).mpr
    (((smoothOnGL_iff_contMDiff F).mp hF).comp (contMDiff_const.mul contMDiff_id))

/-- Right translation preserves smoothness on `GL (Fin n) ℝ`. -/
theorem SmoothOnGL.comp_mul_right (h : GL (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) : SmoothOnGL (fun x ↦ F (x * h)) :=
  (smoothOnGL_iff_contMDiff _).mpr
    (((smoothOnGL_iff_contMDiff F).mp hF).comp (contMDiff_id.mul contMDiff_const))

end SmoothOnGL

section TangentCurveAndDiffOp

variable {n : ℕ}

/-- Smooth perturbation curve `t ↦ 1 + t • X` into `GL (Fin n) ℝ`, falling back to `1` outside
the invertible locus. -/
def unitAddSmul (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : GL (Fin n) ℝ :=
  by classical exact if h : IsUnit (1 + t • X) then h.unit else 1

theorem unitAddSmul_def (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    unitAddSmul X t = by classical exact if h : IsUnit (1 + t • X) then h.unit else 1 := by rfl

/-- For any matrix `X`, `1 + t • X` is invertible for `t` in a neighborhood of `0`. -/
theorem eventually_isUnit_one_add_smul (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 + t • X) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 1 + t • X) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact hcont.preimage_mem_nhds (by simpa using Units.isOpen.mem_nhds isUnit_one)

@[simp, grind =]
theorem unitAddSmul_zero (X : Matrix (Fin n) (Fin n) ℝ) : unitAddSmul X 0 = 1 := by
  classical
  apply Units.ext
  simp [unitAddSmul_def]

/-- When `1 + t • X` is a unit, the underlying matrix of `unitAddSmul X t` is `1 + t • X`. -/
theorem coe_unitAddSmul_of_isUnit {X : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : IsUnit (1 + t • X)) : (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ) = 1 + t • X := by
  classical simp [unitAddSmul_def, h]

/-- In a neighborhood of `0`, the underlying matrix of `unitAddSmul X t` equals `1 + t • X`. -/
theorem coe_unitAddSmul_eventually (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ) = 1 + t • X :=
  (eventually_isUnit_one_add_smul X).mono fun _ ht ↦ coe_unitAddSmul_of_isUnit ht

/-- At `t = 0`, the derivative of `t ↦ (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ)` is `X`. -/
theorem hasDerivAt_coe_unitAddSmul (X : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ)) X 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1
  exact hlin.congr_of_eventuallyEq (coe_unitAddSmul_eventually X)

/-- At `t = 0`, `t ↦ (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ)` is `C^∞`. -/
theorem contDiffAt_coe_unitAddSmul (X : Matrix (Fin n) (Fin n) ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (unitAddSmul X t : Matrix (Fin n) (Fin n) ℝ)) 0 :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (coe_unitAddSmul_eventually X)

/-- Conjugating `unitAddSmul X t` by `h⁻¹` and `h` yields `unitAddSmul (h⁻¹ * X * h) t`. -/
theorem unitAddSmul_conj (h : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    h⁻¹ * unitAddSmul X t * h =
      unitAddSmul (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ)) t := by
  classical
  have hconj : ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (1 + t • X) *
      (h : Matrix (Fin n) (Fin n) ℝ) =
      1 + t • (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ)) := by
    simp [mul_add, add_mul, mul_assoc]
  have hback : (h : Matrix (Fin n) (Fin n) ℝ) *
      (1 + t • (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ))) *
      ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 + t • X := by
    rw [← hconj]; simp [mul_assoc]
  have hiff : IsUnit (1 + t • X) ↔ IsUnit (1 + t •
      (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ))) :=
    ⟨fun hu ↦ hconj ▸ ((h⁻¹).isUnit.mul hu).mul h.isUnit,
      fun hu' ↦ hback ▸ (h.isUnit.mul hu').mul (h⁻¹).isUnit⟩
  by_cases hu : IsUnit (1 + t • X)
  · have hu' := hiff.mp hu
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_unitAddSmul_of_isUnit hu,
      coe_unitAddSmul_of_isUnit hu', hconj]
  · have hu' : ¬ IsUnit (1 + t • (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ))) := fun hc ↦ hu (hiff.mpr hc)
    simp only [unitAddSmul_def, hu, hu', ↓reduceDIte]
    simp

/-- For `i < j`, `unitAddSmul (Matrix.single i j 1) t` lies in the upper-unitriangular subgroup
for every `t : ℝ`. -/
theorem unitAddSmul_stdBasis_lt_mem_upperUnitriangular {i j : Fin n} (hij : i < j) (t : ℝ) :
    unitAddSmul (Matrix.single i j (1 : ℝ)) t ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ := by
  have htri : (1 + t • Matrix.single i j (1 : ℝ)).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
    · have hne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hba
      simp only [smul_single, smul_eq_mul, mul_one, Matrix.add_apply, Matrix.single_apply,
        hne, ↓reduceIte, add_zero]
      exact Matrix.one_apply_ne (ne_of_gt hba)
    · have hne : ¬ (i = a ∧ j = a) := by rintro ⟨rfl, hja⟩; exact hij.ne hja.symm
      simp [hne]
  have hu : IsUnit (1 + t • Matrix.single i j (1 : ℝ)) :=
    htri.coe_toGL ▸ htri.toGL.isUnit
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, coe_unitAddSmul_of_isUnit hu]
  exact htri

/-- For `|t| < 1`, `unitAddSmul (Matrix.single i i 1) t` lies in the positive diagonal
subgroup. -/
theorem unitAddSmul_stdBasis_diag_mem_posDiagonal (i : Fin n) {t : ℝ} (ht : |t| < 1) :
    unitAddSmul (Matrix.single i i (1 : ℝ)) t ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ := by
  have hpos_t : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  let d : Fin n → ℝˣ := fun k ↦
    Units.mk0 (if k = i then 1 + t else 1) (by split_ifs <;> positivity)
  have hd_coe : (TauCeti.diagGL d : Matrix (Fin n) (Fin n) ℝ) =
      1 + t • Matrix.single i i (1 : ℝ) := by
    rw [TauCeti.diagGL_coe]; ext a b
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i
      · subst hai; simp [d]
      · simp [d, hai, Ne.symm hai]
    · have hne : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, hne]
  have hu : IsUnit (1 + t • Matrix.single i i (1 : ℝ)) :=
    hd_coe ▸ (TauCeti.diagGL d).isUnit
  have heq : unitAddSmul (Matrix.single i i (1 : ℝ)) t = TauCeti.diagGL d :=
    Units.ext (by rw [coe_unitAddSmul_of_isUnit hu, hd_coe])
  rw [heq, TauCeti.diagGL_mem_posDiagonalSubgroup_iff]
  intro k; dsimp [d]; split_ifs <;> positivity

/-- Left-invariant matrix differential operator `D_X` on `GL (Fin n) ℝ`. -/
def matDiffOp (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ F (g * unitAddSmul X t)) 0

theorem matDiffOp_def (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    matDiffOp X F g = deriv (fun t : ℝ ↦ F (g * unitAddSmul X t)) 0 := by rfl

/-- Fréchet derivative formula for `matDiffOp X F g` when `matLift F` is differentiable at `g`. -/
theorem matDiffOp_eq_fderiv_of_differentiableAt (X : Matrix (Fin n) (Fin n) ℝ)
    {F : GL (Fin n) ℝ → ℂ} {g : GL (Fin n) ℝ}
    (hF : DifferentiableAt ℝ (matLift F) (g : Matrix (Fin n) (Fin n) ℝ)) :
    matDiffOp X F g =
      fderiv ℝ (matLift F) (g : Matrix (Fin n) (Fin n) ℝ)
        ((g : Matrix (Fin n) (Fin n) ℝ) * X) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
  have hcurve : HasDerivAt
      (fun t : ℝ ↦ ((g * unitAddSmul X t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      ((g : Matrix (Fin n) (Fin n) ℝ) * X) 0 := by
    simpa [L, Units.val_mul, Function.comp_def] using
      L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_coe_unitAddSmul X)
  have hval : (fun t : ℝ ↦ F (g * unitAddSmul X t)) =
      fun t : ℝ ↦ matLift F ((g * unitAddSmul X t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    funext fun t ↦ (matLift_unit F _).symm
  have hg0 : ((g * unitAddSmul X 0 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) := by simp
  have hderiv := HasFDerivAt.comp_hasDerivAt 0 (hg0 ▸ hF.hasFDerivAt) hcurve
  rw [matDiffOp_def, hval]
  simpa [hg0, Function.comp_def] using hderiv.deriv

/-- Fréchet derivative formula for `matDiffOp X F g` on smooth functions `F : GL (Fin n) ℝ → ℂ`. -/
theorem matDiffOp_eq_fderiv (X : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    matDiffOp X F g =
      fderiv ℝ (matLift F) (g : Matrix (Fin n) (Fin n) ℝ)
        ((g : Matrix (Fin n) (Fin n) ℝ) * X) :=
  matDiffOp_eq_fderiv_of_differentiableAt X (hF.differentiableAt_matLift g)

/-- Left-invariant matrix differential operators preserve `SmoothOnGL`. -/
theorem SmoothOnGL.matDiffOp (X : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) : SmoothOnGL (matDiffOp X F) := by
  rw [smoothOnGL_iff]
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (matLift F)) {M | IsUnit M} :=
    ((smoothOnGL_iff F).mp hF).fderiv_of_isOpen Units.isOpen le_rfl
  let R : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip X
  refine (hdf.clm_apply R.contDiff.contDiffOn).congr fun M hM ↦ ?_
  rw [matLift_of_isUnit _ hM, matDiffOp_eq_fderiv X hF hM.unit, IsUnit.unit_spec hM]; rfl

@[simp]
theorem matDiffOp_zero_matrix (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    matDiffOp (0 : Matrix (Fin n) (Fin n) ℝ) F g = 0 := by
  have hconst : (fun t : ℝ ↦ F (g * unitAddSmul (0 : Matrix (Fin n) (Fin n) ℝ) t)) =
      fun _ ↦ F g := funext fun t ↦ by
    have h : IsUnit (1 + t • (0 : Matrix (Fin n) (Fin n) ℝ)) := by simp
    have hu : unitAddSmul (0 : Matrix (Fin n) (Fin n) ℝ) t = 1 :=
      Units.ext (by rw [coe_unitAddSmul_of_isUnit h]; simp)
    simp [hu]
  rw [matDiffOp_def, hconst, deriv_const']

/-- Additivity of `matDiffOp` in the direction matrix for smooth functions. -/
theorem matDiffOp_add_matrix (X Y : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    matDiffOp (X + Y) F g = matDiffOp X F g + matDiffOp Y F g := by
  rw [matDiffOp_eq_fderiv _ hF, matDiffOp_eq_fderiv _ hF, matDiffOp_eq_fderiv _ hF,
    mul_add, map_add]

/-- Real scalar homogeneity of `matDiffOp` in the direction matrix for smooth functions. -/
theorem matDiffOp_smul_matrix (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    matDiffOp (c • X) F g = (c : ℂ) * matDiffOp X F g := by
  rw [matDiffOp_eq_fderiv _ hF, matDiffOp_eq_fderiv _ hF, Matrix.mul_smul, map_smul,
    Complex.real_smul]

/-- Linearity of `matDiffOp` over finite sums of scaled direction matrices. -/
theorem matDiffOp_sum_matrix {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (X : ι → Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) :
    matDiffOp (∑ i ∈ s, c i • X i) F g = ∑ i ∈ s, (c i : ℂ) * matDiffOp (X i) F g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matDiffOp_add_matrix _ _ hF, matDiffOp_smul_matrix _ _ hF, ih,
      Finset.sum_insert ha]

@[simp]
theorem matDiffOp_const (X : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun _ ↦ c) g = 0 := by rw [matDiffOp_def, deriv_const']

private theorem differentiableAt_comp_unitAddSmul (X : Matrix (Fin n) (Fin n) ℝ)
    {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ F (g * unitAddSmul X t)) 0 := by
  have hcurve : DifferentiableAt ℝ
      (fun t : ℝ ↦ ((g * unitAddSmul X t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) 0 := by
    simpa [Units.val_mul, Function.comp_def] using
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)
        (g : Matrix (Fin n) (Fin n) ℝ)).differentiableAt.comp 0
        (hasDerivAt_coe_unitAddSmul X).differentiableAt
  have hval : (fun t : ℝ ↦ F (g * unitAddSmul X t)) =
      fun t : ℝ ↦ matLift F ((g * unitAddSmul X t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    funext fun t ↦ (matLift_unit F _).symm
  have hg0 : ((g * unitAddSmul X 0 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) := by simp
  rw [hval]
  exact DifferentiableAt.comp 0 (hg0 ▸ hF.differentiableAt_matLift g) hcurve

/-- Additivity of `matDiffOp` on smooth functions. -/
theorem matDiffOp_add_fun (X : Matrix (Fin n) (Fin n) ℝ) {F G : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (hG : SmoothOnGL G) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ F x + G x) g = matDiffOp X F g + matDiffOp X G g := by
  rw [matDiffOp_def, matDiffOp_def, matDiffOp_def]
  exact deriv_add (differentiableAt_comp_unitAddSmul X hF g)
    (differentiableAt_comp_unitAddSmul X hG g)

/-- Negation rule for `matDiffOp`. -/
theorem matDiffOp_neg_fun (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : matDiffOp X (fun x ↦ -F x) g = -matDiffOp X F g := by
  rw [matDiffOp_def, matDiffOp_def]; exact deriv.neg

/-- Subtraction rule for `matDiffOp` on smooth functions. -/
theorem matDiffOp_sub_fun (X : Matrix (Fin n) (Fin n) ℝ) {F G : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (hG : SmoothOnGL G) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ F x - G x) g = matDiffOp X F g - matDiffOp X G g := by
  rw [matDiffOp_def, matDiffOp_def, matDiffOp_def]
  exact deriv_sub (differentiableAt_comp_unitAddSmul X hF g)
    (differentiableAt_comp_unitAddSmul X hG g)

/-- Complex scalar homogeneity of `matDiffOp`. -/
theorem matDiffOp_smul_fun (X : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : matDiffOp X (fun x ↦ c • F x) g = c • matDiffOp X F g := by
  rw [matDiffOp_def, matDiffOp_def]
  exact deriv_fun_const_smul_field c (fun t : ℝ ↦ F (g * unitAddSmul X t))

/-- Linearity of `matDiffOp` over finite sums of smooth functions. -/
theorem matDiffOp_sum_fun {ι : Type*} (s : Finset ι) (X : Matrix (Fin n) (Fin n) ℝ)
    {F : ι → GL (Fin n) ℝ → ℂ} (hF : ∀ i ∈ s, SmoothOnGL (F i)) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ ∑ i ∈ s, F i x) g = ∑ i ∈ s, matDiffOp X (F i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha,
      matDiffOp_add_fun X (hF a (Finset.mem_insert_self a s))
        (SmoothOnGL.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Leibniz product rule for `matDiffOp` on smooth functions. -/
theorem matDiffOp_mul_fun (X : Matrix (Fin n) (Fin n) ℝ) {F G : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (hG : SmoothOnGL G) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ F x * G x) g =
      matDiffOp X F g * G g + F g * matDiffOp X G g := by
  rw [matDiffOp_def, matDiffOp_def, matDiffOp_def]
  change deriv ((fun t : ℝ ↦ F (g * unitAddSmul X t)) *
    (fun t : ℝ ↦ G (g * unitAddSmul X t))) 0 = _
  simpa using ((differentiableAt_comp_unitAddSmul X hF g).hasDerivAt.mul
    (differentiableAt_comp_unitAddSmul X hG g).hasDerivAt).deriv

/-- Left-invariance of `matDiffOp` under left group translation. -/
theorem matDiffOp_mul_left (X : Matrix (Fin n) (Fin n) ℝ) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ F (h * x)) g = matDiffOp X F (h * g) := by
  simp only [matDiffOp_def, mul_assoc]

/-- Right-translation covariance of `matDiffOp`: right multiplication by `h` conjugates `X`
to `h⁻¹ * X * h`. -/
theorem matDiffOp_mul_right (X : Matrix (Fin n) (Fin n) ℝ) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    matDiffOp X (fun x ↦ F (x * h)) g =
      matDiffOp (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ)) F (g * h) := by
  rw [matDiffOp_def, matDiffOp_def]; congr 1; funext t; rw [← unitAddSmul_conj h X t]; group

/-- **Lie bracket commutator identity**: for smooth `F`, `[D_X, D_Y] F = D_{[X, Y]} F`. -/
theorem matDiffOp_commutator (X Y : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    matDiffOp X (matDiffOp Y F) g - matDiffOp Y (matDiffOp X F) g =
      matDiffOp (X * Y - Y * X) F g := by
  let VX : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip X
  let WY : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip Y
  have hlie : VectorField.lieBracket ℝ VX WY (g : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) * (X * Y - Y * X) := by
    rw [VectorField.lieBracket_eq]; dsimp
    rw [VX.hasFDerivAt.fderiv, WY.hasFDerivAt.fderiv]
    simp [VX, WY, mul_sub, mul_assoc]
  have hmat (Z : Matrix (Fin n) (Fin n) ℝ) :
      matLift (matDiffOp Z F) =ᶠ[𝓝 (g : Matrix (Fin n) (Fin n) ℝ)]
        fun M ↦ fderiv ℝ (matLift F) M (M * Z) := by
    filter_upwards [Units.isOpen.mem_nhds g.isUnit] with M hM
    rw [matLift_of_isUnit _ hM, matDiffOp_eq_fderiv Z hF hM.unit, IsUnit.unit_spec hM]
  have hXY : matDiffOp X (matDiffOp Y F) g =
      fderiv ℝ (fun M ↦ fderiv ℝ (matLift F) M (WY M)) (g : Matrix (Fin n) (Fin n) ℝ)
        (VX (g : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [matDiffOp_eq_fderiv X (hF.matDiffOp Y) g, (hmat Y).fderiv_eq]; rfl
  have hYX : matDiffOp Y (matDiffOp X F) g =
      fderiv ℝ (fun M ↦ fderiv ℝ (matLift F) M (VX M)) (g : Matrix (Fin n) (Fin n) ℝ)
        (WY (g : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [matDiffOp_eq_fderiv Y (hF.matDiffOp X) g, (hmat X).fderiv_eq]; rfl
  have hbr := VectorField.fderiv_apply_lieBracket (hF.contDiffAt_matLift g) (by simp)
    VX.differentiableAt WY.differentiableAt
  rw [hlie] at hbr
  rw [hXY, hYX, ← hbr, matDiffOp_eq_fderiv _ hF g]

end TangentCurveAndDiffOp

section DiffWordAndIterDeriv

variable {n : ℕ}

/-- Iterated left-invariant differential operator along a list of matrices, acting right to left. -/
def diffWord (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : ℂ :=
  (w.foldr matDiffOp F) g

theorem diffWord_def (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffWord w F g = (w.foldr matDiffOp F) g := by rfl

@[simp, grind =]
theorem diffWord_nil (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffWord ([] : List (Matrix (Fin n) (Fin n) ℝ)) F g = F g := by rfl

@[simp, grind =]
theorem diffWord_cons (X : Matrix (Fin n) (Fin n) ℝ) (xs : List (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffWord (X :: xs) F g = matDiffOp X (diffWord xs F) g := by rfl

theorem diffWord_nil_fun (F : GL (Fin n) ℝ → ℂ) :
    diffWord ([] : List (Matrix (Fin n) (Fin n) ℝ)) F = F := by rfl

theorem diffWord_cons_fun (X : Matrix (Fin n) (Fin n) ℝ) (xs : List (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) : diffWord (X :: xs) F = matDiffOp X (diffWord xs F) := by rfl

/-- Concatenation of differential words corresponds to operator composition. -/
theorem diffWord_append (w₁ w₂ : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffWord (w₁ ++ w₂) F g = diffWord w₁ (diffWord w₂ F) g := by
  induction w₁ generalizing g with
  | nil => rfl
  | cons X xs ih => simp only [List.cons_append, diffWord_cons]; congr 1; exact funext ih

/-- Iterated differential words preserve `SmoothOnGL`. -/
theorem SmoothOnGL.diffWord (w : List (Matrix (Fin n) (Fin n) ℝ)) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) : SmoothOnGL (diffWord w F) := by
  induction w with
  | nil => exact hF
  | cons X xs ih => exact ih.matDiffOp X

/-- Left-invariance of `diffWord` under left group translation. -/
theorem diffWord_mul_left (w : List (Matrix (Fin n) (Fin n) ℝ)) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffWord w (fun x ↦ F (h * x)) g = diffWord w F (h * g) := by
  induction w generalizing g with
  | nil => rfl
  | cons X xs ih =>
    simp only [diffWord_cons]
    rw [show diffWord xs (fun x ↦ F (h * x)) = fun x ↦ diffWord xs F (h * x) from funext ih,
      matDiffOp_mul_left]

/-- Right-translation covariance of `diffWord`: right multiplication by `h` conjugates each letter
by `h⁻¹ * · * h`. -/
theorem diffWord_mul_right (w : List (Matrix (Fin n) (Fin n) ℝ)) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffWord w (fun x ↦ F (x * h)) g =
      diffWord (w.map fun X ↦ ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (h : Matrix (Fin n) (Fin n) ℝ)) F (g * h) := by
  induction w generalizing g with
  | nil => rfl
  | cons X xs ih =>
    simp only [List.map_cons, diffWord_cons]
    rw [show diffWord xs (fun x ↦ F (x * h)) = _ from funext ih, matDiffOp_mul_right]

/-- Any nonempty differential word annihilates constant functions. -/
theorem diffWord_const {w : List (Matrix (Fin n) (Fin n) ℝ)} (hw : w ≠ []) (c : ℂ)
    (g : GL (Fin n) ℝ) : diffWord w (fun _ ↦ c) g = 0 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons X xs =>
    induction xs generalizing X g with
    | nil => rw [diffWord_cons, diffWord_nil_fun, matDiffOp_const]
    | cons Y ys ih =>
      rw [diffWord_cons, show diffWord (Y :: ys) (fun _ ↦ c) = fun _ ↦ 0 from
        funext fun x ↦ ih x Y (List.cons_ne_nil Y ys), matDiffOp_const]

/-- Additivity of `diffWord` in the function argument on smooth functions. -/
theorem diffWord_add_fun (w : List (Matrix (Fin n) (Fin n) ℝ)) {F G : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (hG : SmoothOnGL G) (g : GL (Fin n) ℝ) :
    diffWord w (fun x ↦ F x + G x) g = diffWord w F g + diffWord w G g := by
  induction w generalizing g with
  | nil => rfl
  | cons X xs ih =>
    simp only [diffWord_cons]
    rw [show diffWord xs (fun x ↦ F x + G x) = fun x ↦ diffWord xs F x + diffWord xs G x
      from funext ih, matDiffOp_add_fun X (hF.diffWord xs) (hG.diffWord xs) g]

/-- Subtraction rule for `diffWord` in the function argument on smooth functions. -/
theorem diffWord_sub_fun (w : List (Matrix (Fin n) (Fin n) ℝ)) {F G : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (hG : SmoothOnGL G) (g : GL (Fin n) ℝ) :
    diffWord w (fun x ↦ F x - G x) g = diffWord w F g - diffWord w G g := by
  induction w generalizing g with
  | nil => rfl
  | cons X xs ih =>
    simp only [diffWord_cons]
    rw [show diffWord xs (fun x ↦ F x - G x) = fun x ↦ diffWord xs F x - diffWord xs G x
      from funext ih, matDiffOp_sub_fun X (hF.diffWord xs) (hG.diffWord xs) g]

/-- Complex scalar homogeneity of `diffWord` in the function argument. -/
theorem diffWord_smul_fun (w : List (Matrix (Fin n) (Fin n) ℝ)) (c : ℂ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffWord w (fun x ↦ c • F x) g = c • diffWord w F g := by
  induction w generalizing g with
  | nil => rfl
  | cons X xs ih =>
    simp only [diffWord_cons]
    rw [show diffWord xs (fun x ↦ c • F x) = fun x ↦ c • diffWord xs F x from funext ih,
      matDiffOp_smul_fun]

/-- Linearity of `diffWord` over finite sums of smooth functions. -/
theorem diffWord_sum_fun {ι : Type*} (s : Finset ι) (w : List (Matrix (Fin n) (Fin n) ℝ))
    {F : ι → GL (Fin n) ℝ → ℂ} (hF : ∀ i ∈ s, SmoothOnGL (F i)) (g : GL (Fin n) ℝ) :
    diffWord w (fun x ↦ ∑ i ∈ s, F i x) g = ∑ i ∈ s, diffWord w (F i) g := by
  classical
  induction s using Finset.induction with
  | empty => cases w with | nil => simp | cons X xs => simp [diffWord_const]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha,
      diffWord_add_fun w (hF a (Finset.mem_insert_self a s))
        (SmoothOnGL.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Additivity of `diffWord` in a single letter for smooth functions. -/
theorem diffWord_replace_add (pre post : List (Matrix (Fin n) (Fin n) ℝ))
    (X Y : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) :
    diffWord (pre ++ [X + Y] ++ post) F g =
      diffWord (pre ++ [X] ++ post) F g + diffWord (pre ++ [Y] ++ post) F g := by
  simp only [List.append_assoc, List.singleton_append, diffWord_append, diffWord_cons_fun]
  have hpost := hF.diffWord post
  rw [show matDiffOp (X + Y) (diffWord post F) =
      fun x ↦ matDiffOp X (diffWord post F) x + matDiffOp Y (diffWord post F) x from
    funext fun x ↦ matDiffOp_add_matrix X Y hpost x]
  exact diffWord_add_fun pre (hpost.matDiffOp X) (hpost.matDiffOp Y) g

/-- Real scalar homogeneity of `diffWord` in a single letter for smooth functions. -/
theorem diffWord_replace_smul (pre post : List (Matrix (Fin n) (Fin n) ℝ)) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) :
    diffWord (pre ++ [c • X] ++ post) F g = (c : ℂ) * diffWord (pre ++ [X] ++ post) F g := by
  simp only [List.append_assoc, List.singleton_append, diffWord_append, diffWord_cons_fun]
  have hpost := hF.diffWord post
  rw [show matDiffOp (c • X) (diffWord post F) =
      fun x ↦ (c : ℂ) • matDiffOp X (diffWord post F) x from
    funext fun x ↦ by rw [matDiffOp_smul_matrix c X hpost x, smul_eq_mul],
    diffWord_smul_fun, smul_eq_mul]

/-- Replacing any letter by `0` makes `diffWord` vanish. -/
theorem diffWord_replace_zero (pre post : List (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : diffWord (pre ++ [0] ++ post) F g = 0 := by
  simp only [List.append_assoc, List.singleton_append, diffWord_append, diffWord_cons_fun]
  rw [show matDiffOp (0 : Matrix (Fin n) (Fin n) ℝ) (diffWord post F) = fun _ ↦ 0 from
    funext fun x ↦ matDiffOp_zero_matrix _ x]
  cases pre with | nil => rfl | cons Z zs => exact diffWord_const (List.cons_ne_nil Z zs) 0 g

/-- Multilinearity of `diffWord` over a finite sum in a single letter for smooth functions. -/
theorem diffWord_replace_sum {ι : Type*} (s : Finset ι)
    (pre post : List (Matrix (Fin n) (Fin n) ℝ)) (X : ι → Matrix (Fin n) (Fin n) ℝ)
    {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    diffWord (pre ++ [∑ i ∈ s, X i] ++ post) F g =
      ∑ i ∈ s, diffWord (pre ++ [X i] ++ post) F g := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using diffWord_replace_zero pre post F g
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, diffWord_replace_add _ _ _ _ hF, ih, Finset.sum_insert ha]

/-- Rewriting an adjacent pair `[X, Y]` via the Lie bracket `X * Y - Y * X` for smooth `F`. -/
theorem diffWord_commutator_step (pre post : List (Matrix (Fin n) (Fin n) ℝ))
    (X Y : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (g : GL (Fin n) ℝ) :
    diffWord (pre ++ [X, Y] ++ post) F g - diffWord (pre ++ [Y, X] ++ post) F g =
      diffWord (pre ++ [X * Y - Y * X] ++ post) F g := by
  have hpost := hF.diffWord post
  simp only [List.append_assoc, List.cons_append, List.nil_append, diffWord_append,
    diffWord_cons_fun]
  rw [← diffWord_sub_fun pre ((hpost.matDiffOp Y).matDiffOp X) ((hpost.matDiffOp X).matDiffOp Y) g,
    show (fun x ↦ matDiffOp X (matDiffOp Y (diffWord post F)) x -
      matDiffOp Y (matDiffOp X (diffWord post F)) x) =
      matDiffOp (X * Y - Y * X) (diffWord post F) from
    funext fun x ↦ matDiffOp_commutator X Y hpost x]

/-- Full multilinear expansion of `diffWord` on a `List.ofFn` of linear combinations of
matrices. -/
theorem diffWord_ofFn_sum {m : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin m → ι → ℝ) (X : Fin m → ι → Matrix (Fin n) (Fin n) ℝ)
    {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    diffWord (List.ofFn fun k : Fin m ↦ ∑ a : ι, c k a • X k a) F g =
      ∑ σ : Fin m → ι, (∏ k : Fin m, (c k (σ k) : ℂ)) *
        diffWord (List.ofFn fun k : Fin m ↦ X k (σ k)) F g := by
  classical
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, diffWord_cons]
    have hH_eq : diffWord (List.ofFn fun k : Fin m ↦ ∑ a : ι, c k.succ a • X k.succ a) F =
        fun x ↦ ∑ τ : Fin m → ι, (∏ k : Fin m, (c k.succ (τ k) : ℂ)) •
          diffWord (List.ofFn fun k : Fin m ↦ X k.succ (τ k)) F x := funext fun x ↦ by
      simpa only [smul_eq_mul] using ih (fun k ↦ c k.succ) (fun k ↦ X k.succ) x
    have hlhs : matDiffOp (∑ a : ι, c 0 a • X 0 a)
        (diffWord (List.ofFn fun k : Fin m ↦ ∑ a : ι, c k.succ a • X k.succ a) F) g =
        ∑ τ : Fin m → ι, ∑ a : ι, (c 0 a : ℂ) * (∏ k : Fin m, (c k.succ (τ k) : ℂ)) *
          matDiffOp (X 0 a) (diffWord (List.ofFn fun k : Fin m ↦ X k.succ (τ k)) F) g := by
      rw [hH_eq, matDiffOp_sum_fun Finset.univ _ (fun τ _ ↦
        (hF.diffWord _).smul (∏ k : Fin m, (c k.succ (τ k) : ℂ))) g]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [matDiffOp_smul_fun, smul_eq_mul,
        matDiffOp_sum_matrix Finset.univ _ _ (hF.diffWord _) g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hrhs : (∑ σ : Fin (m + 1) → ι, (∏ k : Fin (m + 1), (c k (σ k) : ℂ)) *
        matDiffOp (X 0 (σ 0)) (diffWord (List.ofFn fun k : Fin m ↦ X k.succ (σ k.succ)) F) g) =
        ∑ τ : Fin m → ι, ∑ a : ι, (c 0 a : ℂ) * (∏ k : Fin m, (c k.succ (τ k) : ℂ)) *
          matDiffOp (X 0 a) (diffWord (List.ofFn fun k : Fin m ↦ X k.succ (τ k)) F) g := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)).symm _ _ fun σ ↦ ?_)
      have hprod : (∏ k : Fin (m + 1), (c k (σ k) : ℂ)) =
          (c 0 (σ 0) : ℂ) * ∏ k : Fin m, (c k.succ (σ k.succ) : ℂ) := Fin.prod_univ_succ _
      simp [Fin.consEquiv, hprod]
      rfl
    exact hlhs.trans hrhs.symm

/-- Recursive mixed partial derivative at `0` on `Fin m → ℝ` with respect to each coordinate. -/
def iterDerivAtZero : ∀ {m : ℕ}, ((Fin m → ℝ) → ℂ) → ℂ
  | 0, Φ => Φ Fin.elim0
  | _ + 1, Φ => deriv (fun t : ℝ ↦ iterDerivAtZero (fun s ↦ Φ (Fin.cons t s))) 0

@[simp]
theorem iterDerivAtZero_zero (Φ : (Fin 0 → ℝ) → ℂ) : iterDerivAtZero Φ = Φ Fin.elim0 := by
  simp [iterDerivAtZero]

theorem iterDerivAtZero_succ {m : ℕ} (Φ : (Fin (m + 1) → ℝ) → ℂ) :
    iterDerivAtZero Φ = deriv (fun t : ℝ ↦ iterDerivAtZero (fun s ↦ Φ (Fin.cons t s))) 0 := by
  simp [iterDerivAtZero]

private theorem deriv_deriv_swap {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiffAt ℝ 2 Ψ (0, 0)) :
    deriv (fun t₁ : ℝ ↦ deriv (fun t₂ : ℝ ↦ Ψ (t₁, t₂)) 0) 0 =
      deriv (fun t₂ : ℝ ↦ deriv (fun t₁ : ℝ ↦ Ψ (t₁, t₂)) 0) 0 := by
  have hev₁ : ∀ᶠ t₁ in 𝓝 (0 : ℝ), DifferentiableAt ℝ Ψ (t₁, (0 : ℝ)) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((hΨ.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp))
  have hev₂ : ∀ᶠ t₂ in 𝓝 (0 : ℝ), DifferentiableAt ℝ Ψ ((0 : ℝ), t₂) :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((hΨ.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp))
  have h1 : deriv (fun t₁ : ℝ ↦ deriv (fun t₂ : ℝ ↦ Ψ (t₁, t₂)) 0) 0 =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (0, 1)) (0, 0) (1, 0) := by
    have hev : (fun t₁ : ℝ ↦ deriv (fun t₂ : ℝ ↦ Ψ (t₁, t₂)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t₁ : ℝ ↦ fderiv ℝ Ψ (t₁, (0 : ℝ)) (0, 1) := by
      filter_upwards [hev₁] with t₁ ht₁
      have hcurve : HasDerivAt (fun t₂ : ℝ ↦ (t₁, t₂)) (0, (1 : ℝ)) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (t₁, (0 : ℝ))).add
          (ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt using 1
        · funext t₂; simp
        · simp
      change deriv (Ψ ∘ fun t₂ : ℝ ↦ (t₁, t₂)) 0 = _
      exact (ht₁.hasFDerivAt.comp_hasDerivAt 0 hcurve).deriv
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (0, 1)) (0, 0) :=
      ((hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have hcurve : HasDerivAt (fun t₁ : ℝ ↦ (t₁, (0 : ℝ))) ((1 : ℝ), 0) 0 :=
      (ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve rfl
    exact hd.deriv
  have h2 : deriv (fun t₂ : ℝ ↦ deriv (fun t₁ : ℝ ↦ Ψ (t₁, t₂)) 0) 0 =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (1, 0)) (0, 0) (0, 1) := by
    have hev : (fun t₂ : ℝ ↦ deriv (fun t₁ : ℝ ↦ Ψ (t₁, t₂)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t₂ : ℝ ↦ fderiv ℝ Ψ ((0 : ℝ), t₂) (1, 0) := by
      filter_upwards [hev₂] with t₂ ht₂
      have hcurve : HasDerivAt (fun t₁ : ℝ ↦ (t₁, t₂)) ((1 : ℝ), 0) 0 := by
        convert (hasDerivAt_const (0 : ℝ) ((0 : ℝ), t₂)).add
          (ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt using 1
        · funext t₁; simp
        · simp
      change deriv (Ψ ∘ fun t₁ : ℝ ↦ (t₁, t₂)) 0 = _
      exact (ht₂.hasFDerivAt.comp_hasDerivAt 0 hcurve).deriv
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (1, 0)) (0, 0) :=
      ((hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have hcurve : HasDerivAt (fun t₂ : ℝ ↦ ((0 : ℝ), t₂)) (0, (1 : ℝ)) 0 :=
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt
    change deriv ((fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (1, 0)) ∘ fun t₂ : ℝ ↦ ((0 : ℝ), t₂)) 0 = _
    exact (hdiff.hasFDerivAt.comp_hasDerivAt 0 hcurve).deriv
  rw [h1, h2]
  have hd := (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const (0, (1 : ℝ))),
    fderiv_clm_apply hd (differentiableAt_const ((1 : ℝ), 0))]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hΨ.isSymmSndFDerivAt (by simp) (1, (0 : ℝ)) (0, (1 : ℝ))

/-- Product of `unitAddSmul` perturbations along a list of matrices `w`. -/
def unitAddSmulProd (w : List (Matrix (Fin n) (Fin n) ℝ)) (t : Fin w.length → ℝ) :
    GL (Fin n) ℝ :=
  (List.ofFn fun k : Fin w.length ↦ unitAddSmul w[k] (t k)).prod

theorem unitAddSmulProd_def (w : List (Matrix (Fin n) (Fin n) ℝ)) (t : Fin w.length → ℝ) :
    unitAddSmulProd w t = (List.ofFn fun k : Fin w.length ↦ unitAddSmul w[k] (t k)).prod := by rfl

@[simp]
theorem unitAddSmulProd_nil (t : Fin ([] : List (Matrix (Fin n) (Fin n) ℝ)).length → ℝ) :
    unitAddSmulProd [] t = 1 := by simp [unitAddSmulProd_def]

@[simp]
theorem unitAddSmulProd_cons (X : Matrix (Fin n) (Fin n) ℝ)
    (xs : List (Matrix (Fin n) (Fin n) ℝ)) (t : Fin (X :: xs).length → ℝ) :
    unitAddSmulProd (X :: xs) t =
      unitAddSmul X (t 0) * unitAddSmulProd xs (fun k ↦ t k.succ) := by
  simp [unitAddSmulProd_def, List.ofFn_succ]

/-- Mixed partial derivative at `0` of `t ↦ F (g * unitAddSmulProd w t)`. -/
def iterDerivProd (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : ℂ :=
  iterDerivAtZero (fun t : Fin w.length → ℝ ↦ F (g * unitAddSmulProd w t))

theorem iterDerivProd_def (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    iterDerivProd w F g =
      iterDerivAtZero (fun t : Fin w.length → ℝ ↦ F (g * unitAddSmulProd w t)) := by rfl

/-- At `t = 0`, `t ↦ (unitAddSmulProd w t : Matrix (Fin n) (Fin n) ℝ)` is `C^∞`. -/
theorem contDiffAt_coe_unitAddSmulProd (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    ContDiffAt ℝ ∞
      (fun t : Fin w.length → ℝ ↦ (unitAddSmulProd w t : Matrix (Fin n) (Fin n) ℝ)) 0 := by
  induction w with
  | nil => simpa [unitAddSmulProd_nil] using contDiffAt_const
  | cons X xs ih =>
    rw [show (fun t : Fin (X :: xs).length → ℝ ↦
        (unitAddSmulProd (X :: xs) t : Matrix (Fin n) (Fin n) ℝ)) =
        fun t ↦ (unitAddSmul X (t 0) : Matrix (Fin n) (Fin n) ℝ) *
          (unitAddSmulProd xs (fun k ↦ t k.succ) : Matrix (Fin n) (Fin n) ℝ) from
      funext fun t ↦ by rw [unitAddSmulProd_cons, Units.val_mul]]
    let p0 : (Fin (X :: xs).length → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
    let tailProj : (Fin (X :: xs).length → ℝ) →L[ℝ] (Fin xs.length → ℝ) :=
      ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) k.succ
    have h1 := ContDiffAt.comp (0 : Fin (X :: xs).length → ℝ)
      (by simpa [p0] using contDiffAt_coe_unitAddSmul X) p0.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞
        (fun t : Fin (X :: xs).length → ℝ ↦
          (unitAddSmulProd xs (fun k ↦ t k.succ) : Matrix (Fin n) (Fin n) ℝ)) 0 :=
      ((map_zero tailProj ▸ ih).comp (0 : Fin (X :: xs).length → ℝ) tailProj.contDiff.contDiffAt)
    exact h1.mul h2

/-- Evaluating `unitAddSmulProd` at `0` yields `1`. -/
@[simp]
theorem unitAddSmulProd_zero (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    unitAddSmulProd w 0 = 1 := by
  induction w with
  | nil => simp
  | cons X xs ih =>
    rw [unitAddSmulProd_cons, Pi.zero_apply, unitAddSmul_zero, one_mul]
    exact ih

/-- For smooth `F`, `t ↦ F (g * unitAddSmulProd w t)` is `C^∞` at `t = 0`. -/
theorem SmoothOnGL.contDiffAt_comp_unitAddSmulProd {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) (g : GL (Fin n) ℝ) :
    ContDiffAt ℝ ∞ (fun t : Fin w.length → ℝ ↦ F (g * unitAddSmulProd w t)) 0 := by
  have hmul : ContDiffAt ℝ ∞
      (fun t : Fin w.length → ℝ ↦
        ((g * unitAddSmulProd w t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) 0 := by
    rw [show (fun t : Fin w.length → ℝ ↦
        ((g * unitAddSmulProd w t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
        fun t ↦ (g : Matrix (Fin n) (Fin n) ℝ) *
          (unitAddSmulProd w t : Matrix (Fin n) (Fin n) ℝ) from funext fun t ↦ Units.val_mul ..]
    exact contDiffAt_const.mul (contDiffAt_coe_unitAddSmulProd w)
  have h0 : ((g * unitAddSmulProd w 0 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) := by simp
  rw [show (fun t : Fin w.length → ℝ ↦ F (g * unitAddSmulProd w t)) =
      fun t ↦ matLift F ((g * unitAddSmulProd w t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) from
    funext fun t ↦ (matLift_unit F _).symm]
  exact ContDiffAt.comp (0 : Fin w.length → ℝ) (h0 ▸ hF.contDiffAt_matLift g) hmul

/-- **Mixed partial product-of-factors formula**: `diffWord w F g` equals the iterated mixed
partial derivative `iterDerivProd w F g` at `0`. -/
theorem diffWord_eq_iterDeriv_prod (w : List (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : diffWord w F g = iterDerivProd w F g := by
  induction w generalizing g with
  | nil => simp [iterDerivProd_def]
  | cons X xs ih =>
    rw [diffWord_cons, matDiffOp_def, iterDerivProd_def, iterDerivAtZero_succ]
    congr 1; funext t
    have hfun : (fun s : Fin xs.length → ℝ ↦
        F (g * unitAddSmulProd (X :: xs) (Fin.cons t s))) =
        fun s : Fin xs.length → ℝ ↦ F ((g * unitAddSmul X t) * unitAddSmulProd xs s) :=
      funext fun s ↦ by
        rw [unitAddSmulProd_cons, Fin.cons_zero]
        simp only [Fin.cons_succ, mul_assoc]
    rw [hfun, ih (g * unitAddSmul X t), iterDerivProd_def]

/-- Length-1 specialization of `diffWord_eq_iterDeriv_prod`. -/
theorem diffWord_singleton (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffWord [X] F g = deriv (fun t : ℝ ↦ F (g * unitAddSmul X t)) 0 := by
  simp [diffWord_cons, diffWord_nil, matDiffOp_def]

/-- Length-2 specialization of `diffWord_eq_iterDeriv_prod`. -/
theorem diffWord_pair (X Y : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    diffWord [X, Y] F g =
      deriv (fun t₁ : ℝ ↦
        deriv (fun t₂ : ℝ ↦ F (g * (unitAddSmul X t₁ * unitAddSmul Y t₂))) 0) 0 := by
  simp only [diffWord_cons, diffWord_nil, matDiffOp_def, mul_assoc]

/-- Swapped-derivative length-2 specialization of `diffWord_eq_iterDeriv_prod` for smooth `F`. -/
theorem diffWord_pair_swap (X Y : Matrix (Fin n) (Fin n) ℝ) {F : GL (Fin n) ℝ → ℂ}
    (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    diffWord [X, Y] F g =
      deriv (fun t₂ : ℝ ↦
        deriv (fun t₁ : ℝ ↦ F (g * (unitAddSmul X t₁ * unitAddSmul Y t₂))) 0) 0 := by
  rw [diffWord_pair]
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ F (g * (unitAddSmul X p.1 * unitAddSmul Y p.2))
  let e : (ℝ × ℝ) →L[ℝ] (Fin [X, Y].length → ℝ) := ContinuousLinearMap.pi fun k : Fin 2 ↦
    if k = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  have hcomp : Ψ = (fun t : Fin [X, Y].length → ℝ ↦ F (g * unitAddSmulProd [X, Y] t)) ∘ e :=
    funext fun p ↦ by simp [Ψ, e, unitAddSmulProd_def, List.ofFn_succ]
  have hsm : ContDiffAt ℝ 2
      (fun t : Fin [X, Y].length → ℝ ↦ F (g * unitAddSmulProd [X, Y] t)) 0 :=
    (hF.contDiffAt_comp_unitAddSmulProd [X, Y] g).of_le (by simp)
  exact deriv_deriv_swap
    (hcomp ▸ (map_zero e ▸ hsm).comp (0, 0) e.contDiff.contDiffAt)

end DiffWordAndIterDeriv

section DiffAlgebraAndCasimir

variable {n : ℕ}

/-- Evaluation of a polynomial differential operator `P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)`
on `F : GL (Fin n) ℝ → ℂ` at `g : GL (Fin n) ℝ`. -/
def diffAlgEval (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : ℂ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.sum fun w c ↦
    c * diffWord w.toList F g

theorem diffAlgEval_def (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    diffAlgEval P F g =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.sum fun w c ↦
        c * diffWord w.toList F g := by rfl

@[simp, grind =]
theorem diffAlgEval_ι (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffAlgEval (FreeAlgebra.ι ℂ X) F g = matDiffOp X F g := by
  rw [diffAlgEval_def]
  have heq : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ X) =
      MonoidAlgebra.single (FreeMonoid.of X) (1 : ℂ) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [heq, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), one_mul,
    FreeMonoid.toList_of]
  simp [diffWord_nil_fun]

@[simp, grind =]
theorem diffAlgEval_one (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (1 : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) F g = F g := by
  rw [diffAlgEval_def, map_one]
  have heq : (1 : MonoidAlgebra ℂ (FreeMonoid (Matrix (Fin n) (Fin n) ℝ))) =
      MonoidAlgebra.single 1 1 := rfl
  rw [heq, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
  simp [FreeMonoid.toList_one]

@[simp]
theorem diffAlgEval_zero (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (0 : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) F g = 0 := by
  simp [diffAlgEval_def]

@[simp]
theorem diffAlgEval_algebraMap (c : ℂ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (algebraMap ℂ (FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) c) F g = c * F g := by
  rw [diffAlgEval_def, AlgEquiv.commutes]
  have heq : algebraMap ℂ (MonoidAlgebra ℂ (FreeMonoid (Matrix (Fin n) (Fin n) ℝ))) c =
      MonoidAlgebra.single 1 c := by simp [MonoidAlgebra.coe_algebraMap]
  rw [heq, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
  simp [FreeMonoid.toList_one]

@[simp]
theorem diffAlgEval_add (P Q : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (P + Q) F g = diffAlgEval P F g + diffAlgEval Q F g := by
  rw [diffAlgEval_def, diffAlgEval_def, diffAlgEval_def, map_add, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

@[simp]
theorem diffAlgEval_smul (c : ℂ) (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (c • P) F g = c * diffAlgEval P F g := by
  rw [diffAlgEval_def, diffAlgEval_def, map_smul, MonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.mul_sum]

@[simp]
theorem diffAlgEval_neg (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (-P) F g = -diffAlgEval P F g := by
  simpa using diffAlgEval_smul (-1 : ℂ) P F g

@[simp]
theorem diffAlgEval_sub (P Q : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (P - Q) F g = diffAlgEval P F g - diffAlgEval Q F g := by
  rw [sub_eq_add_neg, diffAlgEval_add, diffAlgEval_neg, sub_eq_add_neg]

/-- Linearity of `diffAlgEval` over finite sums of differential operators. -/
theorem diffAlgEval_sum {ι : Type*} (s : Finset ι)
    (P : ι → FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    diffAlgEval (∑ i ∈ s, P i) F g = ∑ i ∈ s, diffAlgEval (P i) F g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluating a word product `(w.map (FreeAlgebra.ι ℂ)).prod` yields `diffWord w`. -/
theorem diffAlgEval_word (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) : diffAlgEval (w.map (FreeAlgebra.ι ℂ)).prod F g = diffWord w F g := by
  have heq : FreeAlgebra.equivMonoidAlgebraFreeMonoid (w.map (FreeAlgebra.ι ℂ)).prod =
      MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
    induction w with
    | nil => simp; rfl
    | cons X xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ X) =
          MonoidAlgebra.single (FreeMonoid.of X) 1 := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
      rw [hι, MonoidAlgebra.single_mul_single, one_mul]; rfl
  rw [diffAlgEval_def, heq, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
    one_mul, FreeMonoid.toList_ofList]

/-- Polynomial differential operators preserve `SmoothOnGL`. -/
theorem SmoothOnGL.diffAlgEval (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) :
    SmoothOnGL (GeneralLinearGroup.diffAlgEval P F) := by
  change SmoothOnGL fun g ↦
    ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.support,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff w *
        GeneralLinearGroup.diffWord w.toList F g
  exact SmoothOnGL.sum (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.support
    (F := fun w g ↦ (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff w *
      GeneralLinearGroup.diffWord w.toList F g)
    fun w _ ↦ (SmoothOnGL.const _).mul (hF.diffWord w.toList)

private def evalMonoidAlg (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    MonoidAlgebra ℂ (FreeMonoid (Matrix (Fin n) (Fin n) ℝ)) →+ ℂ where
  toFun A := A.coeff.sum fun w c ↦ c * diffWord w.toList F g
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private theorem evalMonoidAlg_single (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ)
    (w : FreeMonoid (Matrix (Fin n) (Fin n) ℝ)) (c : ℂ) :
    evalMonoidAlg F g (MonoidAlgebra.single w c) = c * diffWord w.toList F g := by
  change (MonoidAlgebra.single w c).coeff.sum (fun w' c' ↦ c' * diffWord w'.toList F g) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Multiplication in `FreeAlgebra` acts as composition of `diffAlgEval` on smooth functions. -/
theorem diffAlgEval_mul (P Q : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ))
    {F : GL (Fin n) ℝ → ℂ} (hF : SmoothOnGL F) (g : GL (Fin n) ℝ) :
    diffAlgEval (P * Q) F g = diffAlgEval P (diffAlgEval Q F) g := by
  let A := FreeAlgebra.equivMonoidAlgebraFreeMonoid P
  let B := FreeAlgebra.equivMonoidAlgebraFreeMonoid Q
  have hmul : diffAlgEval (P * Q) F g =
      ∑ u ∈ A.coeff.support, ∑ v ∈ B.coeff.support,
        (A.coeff u * B.coeff v) * diffWord (u * v).toList F g := by
    rw [diffAlgEval_def, map_mul]
    change evalMonoidAlg F g (A * B) = _
    rw [MonoidAlgebra.mul_def, map_finsuppSum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only
    rw [map_finsuppSum]
    exact Finset.sum_congr rfl fun v _ ↦ evalMonoidAlg_single F g (u * v) (A.coeff u * B.coeff v)
  have hrhs : diffAlgEval P (diffAlgEval Q F) g =
      ∑ u ∈ A.coeff.support, ∑ v ∈ B.coeff.support,
        (A.coeff u * B.coeff v) * diffWord (u * v).toList F g := by
    rw [diffAlgEval_def]
    change (∑ u ∈ A.coeff.support, A.coeff u * diffWord u.toList (diffAlgEval Q F) g) = _
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hQ : diffAlgEval Q F = fun x ↦ ∑ v ∈ B.coeff.support, B.coeff v • diffWord v.toList F x :=
      funext fun x ↦ by simp [diffAlgEval_def, B, Finsupp.sum, smul_eq_mul]
    rw [hQ, diffWord_sum_fun B.coeff.support u.toList (fun v _ ↦ (hF.diffWord v.toList).smul _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [diffWord_smul_fun, smul_eq_mul, FreeMonoid.toList_mul, diffWord_append]; ring
  rw [hmul, hrhs]

/-- Left-invariance of `diffAlgEval` under left group translation. -/
theorem diffAlgEval_mul_left (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval P (fun x ↦ F (h * x)) g = diffAlgEval P F (h * g) := by
  simp only [diffAlgEval_def, Finsupp.sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [diffWord_mul_left]

/-- Right-translation covariance of `diffAlgEval`: right multiplication by `h` conjugates each
generator `X` to `h⁻¹ * X * h`. -/
theorem diffAlgEval_mul_right (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) (h : GL (Fin n) ℝ)
    (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval P (fun x ↦ F (x * h)) g =
      diffAlgEval
        (FreeAlgebra.lift ℂ (fun X : Matrix (Fin n) (Fin n) ℝ ↦ FreeAlgebra.ι ℂ
          (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
            (h : Matrix (Fin n) (Fin n) ℝ))) P) F (g * h) := by
  let conjMat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun X ↦ ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
      (h : Matrix (Fin n) (Fin n) ℝ)
  let φ := FreeAlgebra.lift ℂ (fun X ↦ FreeAlgebra.ι ℂ (conjMat X))
  have hcomm : FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.comp φ =
      (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (FreeMonoid.map conjMat)).comp
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom := by
    ext X; simp [φ, FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  have heq : FreeAlgebra.equivMonoidAlgebraFreeMonoid (φ P) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (FreeMonoid.map conjMat)
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid P) :=
    AlgHom.congr_fun hcomm P
  change diffAlgEval P (fun x ↦ F (x * h)) g = diffAlgEval (φ P) F (g * h)
  rw [diffAlgEval_def, diffAlgEval_def, heq, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    dsimp only; rw [FreeMonoid.toList_map, diffWord_mul_right]

/-- Bi-invariance of a polynomial differential operator `P` on `GL (Fin n) ℝ`. -/
def IsBiInvariantDiffOp (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ (h : GL (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ), SmoothOnGL F → ∀ g : GL (Fin n) ℝ,
    diffAlgEval P (fun x ↦ F (x * h)) g = diffAlgEval P F (g * h)

theorem isBiInvariantDiffOp_def (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) :
    IsBiInvariantDiffOp P =
      ∀ (h : GL (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ), SmoothOnGL F → ∀ g : GL (Fin n) ℝ,
        diffAlgEval P (fun x ↦ F (x * h)) g = diffAlgEval P F (g * h) := by rfl

@[grind =]
theorem isBiInvariantDiffOp_iff (P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) :
    IsBiInvariantDiffOp P ↔
      ∀ (h : GL (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ), SmoothOnGL F → ∀ g : GL (Fin n) ℝ,
        diffAlgEval P (fun x ↦ F (x * h)) g = diffAlgEval P F (g * h) := by rfl

/-- The identity operator `1` is bi-invariant. -/
theorem isBiInvariantDiffOp_one :
    IsBiInvariantDiffOp (1 : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) := fun _ _ _ _ ↦ by simp

/-- Scalar operators are bi-invariant. -/
theorem isBiInvariantDiffOp_algebraMap (c : ℂ) :
    IsBiInvariantDiffOp (algebraMap ℂ (FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) c) :=
  fun _ _ _ _ ↦ by simp

/-- Sums of bi-invariant operators are bi-invariant. -/
theorem isBiInvariantDiffOp_add {P Q : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)}
    (hP : IsBiInvariantDiffOp P) (hQ : IsBiInvariantDiffOp Q) :
    IsBiInvariantDiffOp (P + Q) := fun h F hF g ↦ by
  simp only [diffAlgEval_add, hP h F hF g, hQ h F hF g]

/-- Scalar multiples of bi-invariant operators are bi-invariant. -/
theorem isBiInvariantDiffOp_smul (c : ℂ) {P : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)}
    (hP : IsBiInvariantDiffOp P) : IsBiInvariantDiffOp (c • P) := fun h F hF g ↦ by
  simp only [diffAlgEval_smul, hP h F hF g]

/-- Products of bi-invariant operators are bi-invariant. -/
theorem isBiInvariantDiffOp_mul {P Q : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)}
    (hP : IsBiInvariantDiffOp P) (hQ : IsBiInvariantDiffOp Q) :
    IsBiInvariantDiffOp (P * Q) := fun h F hF g ↦ by
  rw [diffAlgEval_mul P Q (hF.comp_mul_right h) g, diffAlgEval_mul P Q hF (g * h),
    show diffAlgEval Q (fun x ↦ F (x * h)) = fun x ↦ diffAlgEval Q F (x * h) from
      funext fun x ↦ hQ h F hF x]
  exact hP h (diffAlgEval Q F) (hF.diffAlgEval Q) g

/-- Finite sums of bi-invariant operators are bi-invariant. -/
theorem isBiInvariantDiffOp_sum {ι : Type*} (s : Finset ι)
    {P : ι → FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)}
    (hP : ∀ i ∈ s, IsBiInvariantDiffOp (P i)) : IsBiInvariantDiffOp (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isBiInvariantDiffOp_iff]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBiInvariantDiffOp_add (hP a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-- The elementary differential operator `D_{i, j} = ι (Matrix.single i j 1)`. -/
def elemDiffOp (i j : Fin n) : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ) :=
  FreeAlgebra.ι ℂ (Matrix.single i j (1 : ℝ))

theorem elemDiffOp_def (i j : Fin n) :
    elemDiffOp i j = FreeAlgebra.ι ℂ (Matrix.single i j (1 : ℝ)) := by rfl

@[simp, grind =]
theorem diffAlgEval_elemDiffOp (i j : Fin n) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (elemDiffOp i j) F g = matDiffOp (Matrix.single i j (1 : ℝ)) F g := by
  rw [elemDiffOp_def, diffAlgEval_ι]

/-- The matrix word corresponding to a cyclic tuple `seq : Fin m → Fin n`. -/
def casimirMatrixWord {m n : ℕ} (seq : Fin m → Fin n) : List (Matrix (Fin n) (Fin n) ℝ) :=
  match m with
  | 0 => []
  | m' + 1 => List.ofFn fun k : Fin (m' + 1) ↦ Matrix.single (seq k)
      (seq ⟨(k.1 + 1) % (m' + 1), Nat.mod_lt _ (Nat.succ_pos m')⟩) (1 : ℝ)

/-- The free-algebra word corresponding to a cyclic tuple `seq : Fin m → Fin n`. -/
def casimirWord {m n : ℕ} (seq : Fin m → Fin n) :
    List (FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)) :=
  (casimirMatrixWord seq).map (FreeAlgebra.ι ℂ)

/-- The Casimir operator of order `m` on `GL (Fin n) ℝ`. -/
def casimirOp (m n : ℕ) : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ) :=
  match m with
  | 0 => 1
  | m' + 1 => ∑ seq : Fin (m' + 1) → Fin n, (casimirWord seq).prod

/-- The reversed Casimir operator of order `m` on `GL (Fin n) ℝ`. -/
def revCasimirOp (m n : ℕ) : FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ) :=
  match m with
  | 0 => 1
  | m' + 1 => ∑ seq : Fin (m' + 1) → Fin n, (casimirWord seq).reverse.prod

@[simp] theorem casimirOp_zero (n : ℕ) : casimirOp 0 n = 1 := by simp [casimirOp]

theorem casimirOp_succ (m n : ℕ) :
    casimirOp (m + 1) n = ∑ seq : Fin (m + 1) → Fin n, (casimirWord seq).prod := by
  simp [casimirOp]

@[simp] theorem revCasimirOp_zero (n : ℕ) : revCasimirOp 0 n = 1 := by simp [revCasimirOp]

theorem revCasimirOp_succ (m n : ℕ) :
    revCasimirOp (m + 1) n = ∑ seq : Fin (m + 1) → Fin n, (casimirWord seq).reverse.prod := by
  simp [revCasimirOp]

theorem casimirMatrixWord_succ {m n : ℕ} (seq : Fin (m + 1) → Fin n) :
    casimirMatrixWord seq = List.ofFn fun k : Fin (m + 1) ↦ Matrix.single (seq k)
      (seq ⟨(k.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) (1 : ℝ) := by
  simp [casimirMatrixWord]

theorem casimirWord_def {m n : ℕ} (seq : Fin m → Fin n) :
    casimirWord seq = (casimirMatrixWord seq).map (FreeAlgebra.ι ℂ) := by rfl

/-- Explicit order-1 formula `casimirOp 1 n = ∑ i, elemDiffOp i i`. -/
theorem casimirOp_one (n : ℕ) : casimirOp 1 n = ∑ i : Fin n, elemDiffOp i i := by
  rw [casimirOp_succ]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun seq ↦ ?_
  simp [casimirWord_def, casimirMatrixWord_succ, List.ofFn_succ, elemDiffOp_def]

/-- Explicit order-1 formula `revCasimirOp 1 n = ∑ i, elemDiffOp i i`. -/
theorem revCasimirOp_one (n : ℕ) : revCasimirOp 1 n = ∑ i : Fin n, elemDiffOp i i := by
  rw [revCasimirOp_succ]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun seq ↦ ?_
  simp [casimirWord_def, casimirMatrixWord_succ, List.ofFn_succ, elemDiffOp_def]

/-- Explicit order-2 formula `casimirOp 2 n = ∑ i, ∑ j, elemDiffOp i j * elemDiffOp j i`. -/
theorem casimirOp_two (n : ℕ) :
    casimirOp 2 n = ∑ i : Fin n, ∑ j : Fin n, elemDiffOp i j * elemDiffOp j i := by
  rw [casimirOp_succ, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
    (fun seq ↦ (casimirWord seq).prod)
    (fun p : Fin n × Fin n ↦ elemDiffOp p.1 p.2 * elemDiffOp p.2 p.1) fun seq ↦ ?_
  simp [casimirWord_def, casimirMatrixWord_succ, List.ofFn_succ, elemDiffOp_def]

/-- Evaluation of `casimirOp (m + 1) n` as a sum of `diffWord` applications. -/
theorem diffAlgEval_casimirOp_succ (m n : ℕ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (casimirOp (m + 1) n) F g =
      ∑ seq : Fin (m + 1) → Fin n, diffWord (casimirMatrixWord seq) F g := by
  rw [casimirOp_succ, diffAlgEval_sum]
  exact Finset.sum_congr rfl fun seq _ ↦ by rw [casimirWord_def, diffAlgEval_word]

/-- Evaluation of `revCasimirOp (m + 1) n` as a sum of reversed `diffWord` applications. -/
theorem diffAlgEval_revCasimirOp_succ (m n : ℕ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (revCasimirOp (m + 1) n) F g =
      ∑ seq : Fin (m + 1) → Fin n, diffWord (casimirMatrixWord seq).reverse F g := by
  rw [revCasimirOp_succ, diffAlgEval_sum]
  exact Finset.sum_congr rfl fun seq _ ↦ by
    rw [casimirWord_def, ← List.map_reverse, diffAlgEval_word]

private theorem conj_single_matrix (h : GL (Fin n) ℝ) (a b : Fin n) :
    ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.single a b (1 : ℝ) *
        (h : Matrix (Fin n) (Fin n) ℝ) =
      ∑ p : Fin n × Fin n,
        (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p.1 a *
          (h : Matrix (Fin n) (Fin n) ℝ) b p.2) • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, ite_and]
  have hL : (∑ k : Fin n, (∑ l : Fin n, ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) u l *
      (if a = l then if b = k then (1 : ℝ) else 0 else 0)) *
      (h : Matrix (Fin n) (Fin n) ℝ) k v) =
      ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) u a *
        (h : Matrix (Fin n) (Fin n) ℝ) b v := by simp
  have hR : (∑ p₁ : Fin n, ∑ p₂ : Fin n,
      (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p₁ a *
        (h : Matrix (Fin n) (Fin n) ℝ) b p₂) *
      (if p₁ = u then if p₂ = v then (1 : ℝ) else 0 else 0)) =
      ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) u a *
        (h : Matrix (Fin n) (Fin n) ℝ) b v := by simp
  exact hL.trans hR.symm

private theorem isBiInvariantDiffOp_bijectionCycleSum {m n : ℕ} (α β : Equiv.Perm (Fin m)) :
    IsBiInvariantDiffOp
      (∑ seq : Fin m → Fin n,
        (List.ofFn fun k : Fin m ↦ elemDiffOp (seq (α k)) (seq (β k))).prod) := by
  classical
  intro h F hF g
  let H₁ : Matrix (Fin n) (Fin n) ℝ := ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  let H : Matrix (Fin n) (Fin n) ℝ := (h : Matrix (Fin n) (Fin n) ℝ)
  have hHmul : H₁ * H = 1 := by rw [← Units.val_mul]; simp
  let word : (Fin m → Fin n) → List (Matrix (Fin n) (Fin n) ℝ) :=
    fun seq ↦ List.ofFn fun k : Fin m ↦ Matrix.single (seq (α k)) (seq (β k)) (1 : ℝ)
  have hword_map (seq : Fin m → Fin n) :
      (List.ofFn fun k : Fin m ↦ elemDiffOp (seq (α k)) (seq (β k))) =
        (word seq).map (FreeAlgebra.ι ℂ) := by rw [List.map_ofFn]; rfl
  simp_rw [diffAlgEval_sum, hword_map, diffAlgEval_word]
  have hconj_list (seq : Fin m → Fin n) : (word seq).map (fun X ↦ H₁ * X * H) =
      List.ofFn fun k : Fin m ↦
        ∑ p : Fin n × Fin n, (H₁ p.1 (seq (α k)) * H (seq (β k)) p.2) •
          Matrix.single p.1 p.2 (1 : ℝ) := by
    simp only [word, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k ↦ conj_single_matrix h (seq (α k)) (seq (β k)))
  have hlhs : (∑ seq : Fin m → Fin n, diffWord (word seq) (fun x ↦ F (x * h)) g) =
      ∑ σ : Fin m → Fin n × Fin n,
        (∑ seq : Fin m → Fin n,
          ∏ k : Fin m, ((H₁ (σ k).1 (seq (α k)) * H (seq (β k)) (σ k).2 : ℝ) : ℂ)) *
          diffWord (List.ofFn fun k : Fin m ↦ Matrix.single (σ k).1 (σ k).2 (1 : ℝ)) F (g * h) := by
    calc
      _ = ∑ seq : Fin m → Fin n,
            diffWord ((word seq).map (fun X ↦ H₁ * X * H)) F (g * h) :=
          Finset.sum_congr rfl fun seq _ ↦ diffWord_mul_right (word seq) h F g
      _ = ∑ seq : Fin m → Fin n, ∑ σ : Fin m → Fin n × Fin n,
            (∏ k : Fin m, ((H₁ (σ k).1 (seq (α k)) * H (seq (β k)) (σ k).2 : ℝ) : ℂ)) *
              diffWord (List.ofFn fun k : Fin m ↦ Matrix.single (σ k).1 (σ k).2 (1 : ℝ))
                F (g * h) :=
          Finset.sum_congr rfl fun seq _ ↦ by
            rw [hconj_list seq]; exact diffWord_ofFn_sum _ _ hF (g * h)
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  rw [hlhs]
  have hcontract (σ : Fin m → Fin n × Fin n) :
      (∑ seq : Fin m → Fin n,
        ∏ k : Fin m, ((H₁ (σ k).1 (seq (α k)) * H (seq (β k)) (σ k).2 : ℝ) : ℂ)) =
      if ∀ j : Fin m, (σ (α.symm j)).1 = (σ (β.symm j)).2 then 1 else 0 := by
    have hprod_eq (seq : Fin m → Fin n) :
        (∏ k : Fin m, ((H₁ (σ k).1 (seq (α k)) * H (seq (β k)) (σ k).2 : ℝ) : ℂ)) =
        ∏ j : Fin m,
          ((H₁ (σ (α.symm j)).1 (seq j) * H (seq j) (σ (β.symm j)).2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Finset.prod_mul_distrib]
      congr 1
      · rw [← α.symm.prod_comp]; simp
      · rw [← β.symm.prod_comp]; simp
    simp_rw [hprod_eq]
    rw [(Fintype.prod_sum fun j x ↦
      ((H₁ (σ (α.symm j)).1 x * H x (σ (β.symm j)).2 : ℝ) : ℂ)).symm]
    have hinner (j : Fin m) :
        (∑ x : Fin n, ((H₁ (σ (α.symm j)).1 x * H x (σ (β.symm j)).2 : ℝ) : ℂ)) =
          if (σ (α.symm j)).1 = (σ (β.symm j)).2 then 1 else 0 := by
      have hmat : ∑ x : Fin n, H₁ (σ (α.symm j)).1 x * H x (σ (β.symm j)).2 =
          (1 : Matrix (Fin n) (Fin n) ℝ) (σ (α.symm j)).1 (σ (β.symm j)).2 := by
        rw [← hHmul, Matrix.mul_apply]
      rw [← Complex.ofReal_sum, hmat, Matrix.one_apply]; split_ifs <;> simp
    simp_rw [hinner]
    by_cases hcond : ∀ j : Fin m, (σ (α.symm j)).1 = (σ (β.symm j)).2
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := not_forall.mp hcond
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [hcontract, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hemb_inj : Function.Injective (fun (w : Fin m → Fin n) k ↦ (w (α k), w (β k))) := by
    intro w₁ w₂ hweq
    funext j
    simpa using congrArg (fun f ↦ (f (α.symm j)).1) hweq
  let emb : (Fin m → Fin n) ↪ (Fin m → Fin n × Fin n) := ⟨_, hemb_inj⟩
  have hfilt : (Finset.univ.filter fun σ : Fin m → Fin n × Fin n ↦
      ∀ j : Fin m, (σ (α.symm j)).1 = (σ (β.symm j)).2) = Finset.univ.map emb := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hσ ↦ ⟨fun j ↦ (σ (α.symm j)).1, funext fun k ↦ Prod.ext ?_ ?_⟩, ?_⟩
    · change (σ (α.symm (α k))).1 = (σ k).1; simp
    · change (σ (α.symm (β k))).1 = (σ k).2; simpa using hσ (β k)
    · rintro ⟨w, rfl⟩ j
      change w (α (α.symm j)) = w (β (β.symm j)); simp
  rw [hfilt, Finset.sum_map]; rfl

private def cycleNextPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.addRight (1 : Fin (m + 1))

private theorem cycleNextPerm_apply (m : ℕ) (k : Fin (m + 1)) :
    cycleNextPerm m k = ⟨(k.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  ext; change (k + (1 : Fin (m + 1))).val = _; rw [Fin.val_add]
  cases m with | zero => simp | succ m' => rfl

private theorem list_reverse_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply,
    Fin.rev]
  congr 1; ext; dsimp; omega

/-- **Bi-invariance of the Casimir operator** `casimirOp m n` of any order `m`. -/
theorem isBiInvariantDiffOp_casimirOp (m n : ℕ) : IsBiInvariantDiffOp (casimirOp m n) := by
  cases m with
  | zero => rw [casimirOp_zero]; exact isBiInvariantDiffOp_one
  | succ m' =>
    rw [casimirOp_succ]
    have hword (seq : Fin (m' + 1) → Fin n) : casimirWord seq = List.ofFn fun k : Fin (m' + 1) ↦
        elemDiffOp (seq (Equiv.refl _ k)) (seq (cycleNextPerm m' k)) := by
      rw [casimirWord_def, casimirMatrixWord_succ, List.map_ofFn]
      exact congrArg List.ofFn (funext fun k ↦ by simp [cycleNextPerm_apply]; rfl)
    simp_rw [hword]; exact isBiInvariantDiffOp_bijectionCycleSum (Equiv.refl _) (cycleNextPerm m')

/-- **Bi-invariance of the reversed Casimir operator** `revCasimirOp m n` of any order `m`. -/
theorem isBiInvariantDiffOp_revCasimirOp (m n : ℕ) :
    IsBiInvariantDiffOp (revCasimirOp m n) := by
  cases m with
  | zero => rw [revCasimirOp_zero]; exact isBiInvariantDiffOp_one
  | succ m' =>
    rw [revCasimirOp_succ]
    let revPerm : Equiv.Perm (Fin (m' + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    have hword (seq : Fin (m' + 1) → Fin n) :
        (casimirWord seq).reverse = List.ofFn fun k : Fin (m' + 1) ↦
          elemDiffOp (seq (revPerm k)) (seq ((revPerm.trans (cycleNextPerm m')) k)) := by
      rw [casimirWord_def, casimirMatrixWord_succ, List.map_ofFn, list_reverse_ofFn]
      exact congrArg List.ofFn (funext fun k ↦ by
        simp [revPerm, cycleNextPerm_apply]; rfl)
    simp_rw [hword]
    exact isBiInvariantDiffOp_bijectionCycleSum revPerm (revPerm.trans (cycleNextPerm m'))

/-- At order `m = 1`, `casimirOp 1 n` and `revCasimirOp 1 n` evaluate identically. -/
theorem casimirOp_one_eq_revCasimirOp_one (n : ℕ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (casimirOp 1 n) F g = diffAlgEval (revCasimirOp 1 n) F g := by
  rw [casimirOp_one, revCasimirOp_one]

/-- At order `m = 2`, `casimirOp 2 n` and `revCasimirOp 2 n` evaluate identically. -/
theorem casimirOp_two_eq_revCasimirOp_two (n : ℕ) (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    diffAlgEval (casimirOp 2 n) F g = diffAlgEval (revCasimirOp 2 n) F g := by
  rw [casimirOp_succ, revCasimirOp_succ]
  let swapSeq : (Fin 2 → Fin n) ≃ (Fin 2 → Fin n) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin n) (Equiv.swap (0 : Fin 2) 1)
  have hfree : (∑ seq : Fin 2 → Fin n, (casimirWord seq).prod) =
      ∑ seq : Fin 2 → Fin n, (casimirWord seq).reverse.prod := by
    refine Fintype.sum_equiv swapSeq _ _ fun seq ↦ ?_
    have hL : casimirWord seq = [elemDiffOp (seq 0) (seq 1), elemDiffOp (seq 1) (seq 0)] := by
      simp [casimirWord_def, casimirMatrixWord_succ, List.ofFn_succ, elemDiffOp_def]
    have hR : (casimirWord (swapSeq seq)).reverse =
        [elemDiffOp (seq 0) (seq 1), elemDiffOp (seq 1) (seq 0)] := by
      simp [casimirWord_def, casimirMatrixWord_succ, List.ofFn_succ, elemDiffOp_def, swapSeq]
    rw [hL, hR]
  rw [hfree]

end DiffAlgebraAndCasimir

end PaperLib.Matrix.GeneralLinearGroup
