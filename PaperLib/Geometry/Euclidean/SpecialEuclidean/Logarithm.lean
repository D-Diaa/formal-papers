/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Geometry.Euclidean.SpecialEuclidean.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Dynamics.RigidBody.EulerAngles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# Rodrigues Exponential, Logarithmic Maps, and Left Jacobian on $\mathrm{SO}(3)$ and
$\mathrm{SE}(3)$

Under standard Lean axioms, this module develops the $\mathrm{sinc}$-regularized Rodrigues
exponential and logarithmic maps on $\mathrm{SO}(3)$, the closed-form left Jacobian and inverse left
Jacobian on $\mathrm{SO}(3)$, their unifying bridge to the canonical Banach-algebra exponential
`se3Exp` on `EuclideanGeometry.SpecialEuclidean ℝ`, the coupled logarithmic map `se3Log`, the
right-trivialized manifold retraction operations `oplus` and `ominus`, and the one-parameter
subgroup homogeneous derivative.

## Main definitions

- `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp`: $\mathrm{sinc}$-regularized Rodrigues
  exponential map $\mathfrak{so}(3) \to \mathrm{SO}(3)$.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Log`: logarithmic map $\mathrm{SO}(3) \to
  \mathfrak{so}(3)$ with half-turn eigenspace extraction at $\mathrm{tr}(R) = -1$.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.leftJacobian`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.invLeftJacobian`: closed-form $\mathrm{SO}(3)$ left
  Jacobian $J_l(\omega)$ and its inverse $J_l(\omega)^{-1}$.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Log`: logarithmic map
  $\mathrm{SE}(3, \mathbb{R}) \to \mathfrak{se}(3, \mathbb{R})$.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.oplus`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.ominus`: right-trivialized manifold increment and
  difference on `SpecialEuclidean ℝ`.

## Main results

- `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_zero`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_smul_of_dotProduct_eq_one`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_eq_exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_mem_specialOrthogonalGroup`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_eq_rotMatrix_axisAngle`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.exists_so3Exp_axisAngle_eq`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.exists_so3Exp_eq`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Log_one`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Log_eq_of_trace_gt_neg_one_lt_three`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Log_dotProduct_self_le`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Exp_so3Log`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.so3Log_so3Exp`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.leftJacobian_zero`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.invLeftJacobian_zero`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.leftJacobian_mul_invLeftJacobian`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.invLeftJacobian_mul_leftJacobian`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.leftJacobian_eq_oneSubExpNegDivSelf`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.leftJacobian_eq_integral`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp_rotMat_eq_so3Exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp_trans_eq_leftJacobian_mulVec`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Log_one`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp_se3Log`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Log_se3Exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.oplus_zero`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.ominus_self`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.oplus_ominus`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.ominus_oplus`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.hasDerivAt_toHomMatrix_se3Exp_smul_entry`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.hasDerivAt_toHomMatrix_se3Exp_smul`.

## References

- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer, Cham, 2015
  (`doi:10.1007/978-3-319-13467-3`).
- G. S. Chirikjian, *Stochastic Models, Information Theory, and Lie Groups, Volume 1 & 2*,
  Birkhäuser, Boston, 2009/2011 (`doi:10.1007/978-0-8176-4803-9`,
  `doi:10.1007/978-0-8176-4944-9`).
- F. C. Park and B. J. Martin, "Robot sensor calibration: solving AX=XB on the Euclidean group,"
  *IEEE Transactions on Robotics and Automation* 10 (1994), 717–721
  (`doi:10.1109/70.326576`).
- F. C. Park, "Distance metrics on the rigid-body motions with applications to mechanism design,"
  *Journal of Mechanical Design* 117 (1995), 48–54 (`doi:10.1115/1.2826116`).
-/

public section

noncomputable section

open Matrix NormedSpace MeasureTheory EuclideanGeometry
open scoped Matrix Matrix.Norms.Operator Quaternion

namespace PaperLib.EuclideanGeometry

namespace SpecialEuclidean

open _root_.EuclideanGeometry.SpecialEuclidean

/-! ### Auxiliary Algebraic and Trigonometric Lemmas -/

private lemma dotProduct_self_pos {ω : Fin 3 → ℝ} (hω : ω ≠ 0) : 0 < ω ⬝ᵥ ω :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ω i))
    (mt (fun h ↦ dotProduct_self_eq_zero.mp h.symm) hω)

private lemma mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

private lemma sinc_abs_eq (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sinc_neg]

private lemma crossProductMatrix_sq_mulVec (ω v : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ ω * TauCeti.crossProductMatrix ℝ ω) *ᵥ v =
      (ω ⬝ᵥ v) • ω - (ω ⬝ᵥ ω) • v := by
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec]
  exact cross_cross_eq_smul_sub_smul' ω ω v

private lemma crossProductMatrix_cube (ω : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ ω * TauCeti.crossProductMatrix ℝ ω *
        TauCeti.crossProductMatrix ℝ ω =
      -(ω ⬝ᵥ ω) • TauCeti.crossProductMatrix ℝ ω := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', map_sub, map_smul,
    cross_self, smul_zero, zero_sub, LinearMap.smul_apply]
  rw [neg_smul]

private lemma crossProductMatrix_poly_mul (ω : Fin 3 → ℝ) (a₁ a₂ b₁ b₂ : ℝ) :
    let W := TauCeti.crossProductMatrix ℝ ω
    let θSq := ω ⬝ᵥ ω
    (1 + a₁ • W + a₂ • (W * W)) * (1 + b₁ • W + b₂ • (W * W)) =
      1 + (a₁ + b₁ - θSq * (a₁ * b₂ + a₂ * b₁)) • W +
        (a₂ + b₂ + a₁ * b₁ - θSq * (a₂ * b₂)) • (W * W) := by
  intro W θSq
  have hW3 : W * W * W = -θSq • W := crossProductMatrix_cube ω
  have hW4 : W * W * (W * W) = -θSq • (W * W) := by
    rw [← Matrix.mul_assoc, hW3, Matrix.smul_mul]
  calc
    (1 + a₁ • W + a₂ • (W * W)) * (1 + b₁ • W + b₂ • (W * W))
        = 1 + (a₁ + b₁) • W + (a₂ + b₂ + a₁ * b₁) • (W * W) +
            (a₁ * b₂ + a₂ * b₁) • (W * W * W) + (a₂ * b₂) • (W * W * (W * W)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          rw [← Matrix.mul_assoc W W W]
          module
    _ = 1 + (a₁ + b₁ - θSq * (a₁ * b₂ + a₂ * b₁)) • W +
          (a₂ + b₂ + a₁ * b₁ - θSq * (a₂ * b₂)) • (W * W) := by
        rw [hW3, hW4]
        module

private lemma trace_crossProductMatrix (ω : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ ω).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]

private lemma trace_crossProductMatrix_sq (ω : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ ω * TauCeti.crossProductMatrix ℝ ω).trace = -2 * (ω ⬝ᵥ ω) := by
  simp [Matrix.trace, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, dotProduct]
  ring

private lemma hasDerivAt_one_sub_cos_div {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (s * θ₀)) / θ₀ ^ 2) (Real.sin (t * θ₀) / θ₀) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * θ₀) θ₀ t := by
    simpa using (hasDerivAt_id t).mul_const θ₀
  refine (((hasDerivAt_const t (1 : ℝ)).sub
    ((Real.hasDerivAt_cos (t * θ₀)).comp t hlin)).div_const (θ₀ ^ 2)).congr_deriv ?_
  field_simp [hθ₀]
  ring

/-! ### Sinc-Regularized Rodrigues Exponential on $\mathrm{SO}(3)$ -/

section SO3Exp

/-- Rodrigues exponential map $\mathfrak{so}(3) \to \mathrm{SO}(3)$ regularized via `Real.sinc`:
`so3Exp ω = 1 + Real.sinc θ • ω^ + ((1 / 2) * Real.sinc (θ / 2) ^ 2) • (ω^ * ω^)` where
`θ = √(ω ⬝ᵥ ω)`. -/
def so3Exp (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := Real.sqrt (ω ⬝ᵥ ω)
  let W := TauCeti.crossProductMatrix ℝ ω
  1 + Real.sinc θ • W + ((1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2) • (W * W)

/-- Definitional expansion of `so3Exp`. -/
theorem so3Exp_def (ω : Fin 3 → ℝ) :
    so3Exp ω =
      let θ := Real.sqrt (ω ⬝ᵥ ω)
      let W := TauCeti.crossProductMatrix ℝ ω
      1 + Real.sinc θ • W + ((1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2) • (W * W) := by
  rfl

/-- `so3Exp 0 = 1`. -/
@[simp, grind =]
theorem so3Exp_zero : so3Exp 0 = 1 := by
  simp [so3Exp_def]

/-- Axis–angle trigonometric expansion of `so3Exp (θ • u)` for a unit axis `u ⬝ᵥ u = 1`. -/
theorem so3Exp_smul_of_dotProduct_eq_one {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    so3Exp (θ • u) =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ u +
        (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) := by
  set W := TauCeti.crossProductMatrix ℝ u
  have hdot : (θ • u) ⬝ᵥ (θ • u) = θ ^ 2 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu]; ring
  have hsqrt : Real.sqrt ((θ • u) ⬝ᵥ (θ • u)) = |θ| := by rw [hdot, Real.sqrt_sq_eq_abs]
  have hsinc1 : Real.sinc |θ| • (θ • W) = Real.sin θ • W := by
    rw [sinc_abs_eq, smul_smul, mul_comm, mul_sinc_eq_sin]
  have hsinc2 : ((1 / 2 : ℝ) * Real.sinc (|θ| / 2) ^ 2) • ((θ • W) * (θ • W)) =
      (1 - Real.cos θ) • (W * W) := by
    have habs_div : |θ| / 2 = |θ / 2| := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [habs_div, sinc_abs_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hcos]
    congr 1
    rw [show (1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2 * θ * θ =
      2 * ((θ / 2) * Real.sinc (θ / 2)) ^ 2 by ring, mul_sinc_eq_sin]
  rw [so3Exp_def, hsqrt, map_smul]
  dsimp only
  rw [hsinc1, hsinc2]

private lemma so3Exp_smul_formula {ω : Fin 3 → ℝ} (hω : ω ≠ 0) (s : ℝ) :
    let θ₀ := Real.sqrt (ω ⬝ᵥ ω)
    let W := TauCeti.crossProductMatrix ℝ ω
    so3Exp (s • ω) =
      1 + (Real.sin (s * θ₀) / θ₀) • W + ((1 - Real.cos (s * θ₀)) / θ₀ ^ 2) • (W * W) := by
  intro θ₀ W
  have hdot_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos hω
  have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr hdot_pos
  have hθ₀_sq : θ₀ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
  set u := θ₀⁻¹ • ω
  have hu : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hθ₀_sq]
    field_simp [hθ₀_pos.ne']
  have hsu : s • ω = (s * θ₀) • u := by
    dsimp only [u]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hθ₀_pos.ne', mul_one]
  rw [hsu, so3Exp_smul_of_dotProduct_eq_one hu (s * θ₀),
    show TauCeti.crossProductMatrix ℝ u = θ₀⁻¹ • W from map_smul _ _ _,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
  rw [show Real.sin (s * θ₀) * θ₀⁻¹ = Real.sin (s * θ₀) / θ₀ from (div_eq_mul_inv _ _).symm,
    show (1 - Real.cos (s * θ₀)) * θ₀⁻¹ * θ₀⁻¹ =
      (1 - Real.cos (s * θ₀)) / θ₀ ^ 2 by field_simp [hθ₀_pos.ne']]

private lemma hasDerivAt_so3Exp_smul (ω : Fin 3 → ℝ) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ so3Exp (s • ω) i j)
      ((so3Exp (t • ω) * TauCeti.crossProductMatrix ℝ ω) i j) t := by
  by_cases hω : ω = 0
  · subst hω
    simp only [smul_zero, so3Exp_zero, map_zero, Matrix.mul_zero, Matrix.zero_apply]
    exact hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  · generalize hθ₀_def : Real.sqrt (ω ⬝ᵥ ω) = θ₀
    set W := TauCeti.crossProductMatrix ℝ ω
    have hdot_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos hω
    have hθ₀_pos : 0 < θ₀ := hθ₀_def ▸ Real.sqrt_pos.mpr hdot_pos
    have hθ₀_sq : θ₀ ^ 2 = ω ⬝ᵥ ω := hθ₀_def ▸ Real.sq_sqrt hdot_pos.le
    have hfn : (fun s : ℝ ↦ so3Exp (s • ω) i j) =
        fun s : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          (Real.sin (s * θ₀) / θ₀) * W i j +
          ((1 - Real.cos (s * θ₀)) / θ₀ ^ 2) * (W * W) i j := by
      ext s; have hs := so3Exp_smul_formula hω s; rw [hθ₀_def] at hs
      dsimp only [W] at hs ⊢; rw [hs]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * θ₀) θ₀ t := by
      simpa using (hasDerivAt_id t).mul_const θ₀
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * θ₀) / θ₀) (Real.cos (t * θ₀)) t := by
      refine ((Real.hasDerivAt_sin (t * θ₀)).comp t hlin).div_const θ₀ |>.congr_deriv ?_
      field_simp [hθ₀_pos.ne']
    have hcos := hasDerivAt_one_sub_cos_div hθ₀_pos.ne' t
    refine (((hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).add
      (hsin.mul_const (W i j))).add (hcos.mul_const ((W * W) i j))).congr_deriv ?_
    have hmul : so3Exp (t • ω) * W =
        Real.cos (t * θ₀) • W + (Real.sin (t * θ₀) / θ₀) • (W * W) := by
      have ht := so3Exp_smul_formula hω t; rw [hθ₀_def] at ht
      rw [ht, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
        crossProductMatrix_cube ω, ← hθ₀_sq, smul_smul]
      have hcoeff : ((1 - Real.cos (t * θ₀)) / θ₀ ^ 2) * -(θ₀ ^ 2) = Real.cos (t * θ₀) - 1 := by
        field_simp [hθ₀_pos.ne']; ring
      rw [hcoeff]; module
    rw [hmul]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

section SO3ExpBridge

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

private lemma exp_linfty_eq_exp_pi (A : Matrix (Fin 3) (Fin 3) ℝ) :
    exp A =
      @exp (Matrix (Fin 3) (Fin 3) ℝ) Matrix.instRing instTopologicalSpaceMatrix
        Matrix.topologicalRing A := by
  have h1 : exp A = ∑' (n : ℕ), (n.factorial⁻¹ : ℝ) • A ^ n := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have h2 :
      @exp (Matrix (Fin 3) (Fin 3) ℝ) Matrix.instRing instTopologicalSpaceMatrix
        Matrix.topologicalRing A =
        @tsum (Matrix (Fin 3) (Fin 3) ℝ) ℕ _ instTopologicalSpaceMatrix
          (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • A ^ n) (SummationFilter.unconditional ℕ) :=
    congrFun (@NormedSpace.exp_eq_tsum ℝ (Matrix (Fin 3) (Fin 3) ℝ) _ _ _
      instTopologicalSpaceMatrix Matrix.topologicalRing _) A
  have hsum : Summable (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • A ^ n) := by
    simpa [expSeries_apply_eq] using (expSeries_hasSum_exp (𝕂 := ℝ) A).summable
  have hHas :
      @HasSum (Matrix (Fin 3) (Fin 3) ℝ) ℕ _ instTopologicalSpaceMatrix
        (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • A ^ n)
        (∑' (n : ℕ), (n.factorial⁻¹ : ℝ) • A ^ n) (SummationFilter.unconditional ℕ) := by
    rw [HasSum]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcont := (matrixEntryCLM i j).continuous
    simpa only [Function.comp_def, Matrix.sum_apply, matrixEntryCLM_apply] using
      (hcont.tendsto _).comp hsum.hasSum
  rw [h1, h2, hHas.tsum_eq]

/-- Matrix exponential equivalence on $\mathrm{SO}(3)$:
`so3Exp ω = NormedSpace.exp (TauCeti.crossProductMatrix ℝ ω)`, proved via ODE uniqueness
`Dynamics.eq_mul_exp_of_deriv_eq_mul_const`. -/
theorem so3Exp_eq_exp (ω : Fin 3 → ℝ) :
    so3Exp ω = exp (TauCeti.crossProductMatrix ℝ ω) := by
  rw [exp_linfty_eq_exp_pi]
  have h := Dynamics.eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_so3Exp_smul ω t i j) 1 (Set.mem_univ 1)
  simpa only [one_smul, zero_smul, so3Exp_zero, Matrix.one_mul, sub_zero] using h

end SO3ExpBridge

/-- Every `so3Exp ω` lies in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem so3Exp_mem_specialOrthogonalGroup (ω : Fin 3 → ℝ) :
    so3Exp ω ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h1 : so3Exp ω = exp (TauCeti.crossProductMatrix ℝ ω) := by
    have h := Dynamics.eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_so3Exp_smul ω t i j) 1 (Set.mem_univ 1)
    simpa only [one_smul, zero_smul, so3Exp_zero, Matrix.one_mul, sub_zero] using h
  rw [h1]
  simpa only [one_smul] using Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup 1 ω

/-- Compatibility between `so3Exp` and `Quaternion.rotMatrix` of `Quaternion.axisAngle`:
for `u ⬝ᵥ u = 1`, `so3Exp (θ • u) = Quaternion.rotMatrix (Quaternion.axisAngle θ u)`. -/
theorem so3Exp_eq_rotMatrix_axisAngle {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    so3Exp (θ • u) = Quaternion.rotMatrix (Quaternion.axisAngle θ u) := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  set v : Fin 3 → ℝ := Pi.single i 1
  rw [so3Exp_smul_of_dotProduct_eq_one hu θ, Quaternion.rotMatrix_axisAngle_mulVec hu θ v,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec, crossProductMatrix_sq_mulVec, hu,
    one_smul]
  module

private lemma exists_so3Exp_eq_of_unitQuaternion {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    ∃ u : Fin 3 → ℝ, ∃ α : ℝ,
      u ⬝ᵥ u = 1 ∧ 0 ≤ α ∧ α ≤ Real.pi ∧ so3Exp (α • u) = Quaternion.rotMatrix q := by
  suffices h : ∀ q' : ℍ[ℝ], Quaternion.normSq q' = 1 → 0 ≤ q'.re →
      ∃ u : Fin 3 → ℝ, ∃ α : ℝ,
        u ⬝ᵥ u = 1 ∧ 0 ≤ α ∧ α ≤ Real.pi ∧ so3Exp (α • u) = Quaternion.rotMatrix q' by
    rcases le_total 0 q.re with hge | hle
    · exact h q hq hge
    · obtain ⟨u, α, hu, h0, hpi, hrot⟩ := h (-q) (by simpa using hq) (by simp; linarith)
      exact ⟨u, α, hu, h0, hpi, by simpa using hrot⟩
  intro q' hq' hre0
  have hnorm_eq : q'.re ^ 2 + q'.imI ^ 2 + q'.imJ ^ 2 + q'.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def'] at hq'; linarith
  have hre_le : q'.re ≤ 1 := by nlinarith
  by_cases hre1 : q'.re = 1
  · have hq1 : q' = 1 := by ext <;> simp [hre1] <;> nlinarith
    refine ⟨![1, 0, 0], 0, by simp [dotProduct, Fin.sum_univ_three], le_rfl, Real.pi_pos.le, ?_⟩
    simp [hq1]
  · have hre_lt : q'.re < 1 := lt_of_le_of_ne hre_le hre1
    set α : ℝ := 2 * Real.arccos q'.re
    have harccos_ge : 0 ≤ Real.arccos q'.re := Real.arccos_nonneg _
    have harccos_le : Real.arccos q'.re ≤ Real.pi / 2 := by
      by_contra hlt
      push Not at hlt
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi Real.pi_div_two_pos.le
        (Real.arccos_le_pi _) hlt
      rw [Real.cos_pi_div_two, Real.cos_arccos (by linarith) hre_le] at hcos
      linarith
    set s : ℝ := Real.sqrt (1 - q'.re ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hs_sq : s ^ 2 = 1 - q'.re ^ 2 := Real.sq_sqrt (by nlinarith)
    set u : Fin 3 → ℝ := s⁻¹ • ![q'.imI, q'.imJ, q'.imK]
    have hu : u ⬝ᵥ u = 1 := by
      rw [dotProduct_smul, smul_dotProduct]
      have him_sq : ![q'.imI, q'.imJ, q'.imK] ⬝ᵥ ![q'.imI, q'.imJ, q'.imK] = s ^ 2 := by
        simp [dotProduct, Fin.sum_univ_three]; linarith
      rw [him_sq, smul_eq_mul, smul_eq_mul]
      field_simp [hs_pos.ne']
    have hq_axis : Quaternion.axisAngle α u = q' := by
      have hhalf : α / 2 = Real.arccos q'.re := by ring
      have hcos_half : Real.cos (α / 2) = q'.re := by
        rw [hhalf, Real.cos_arccos (by linarith) hre_le]
      have hsin_half : Real.sin (α / 2) = s := by rw [hhalf, Real.sin_arccos]
      ext
      · simp [Quaternion.axisAngle_def, hcos_half]
      · simp [Quaternion.axisAngle_def, hsin_half, u]; field_simp [hs_pos.ne']
      · simp [Quaternion.axisAngle_def, hsin_half, u]; field_simp [hs_pos.ne']
      · simp [Quaternion.axisAngle_def, hsin_half, u]; field_simp [hs_pos.ne']
    refine ⟨u, α, hu, by linarith, by linarith, ?_⟩
    rw [so3Exp_eq_rotMatrix_axisAngle hu α, hq_axis]

/-- Axis–angle surjectivity of `so3Exp` onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ` with
rotation angle $\theta \in [0, \pi]$. -/
theorem exists_so3Exp_axisAngle_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : Fin 3 → ℝ, ∃ θ : ℝ,
      u ⬝ᵥ u = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧ so3Exp (θ • u) = R := by
  obtain ⟨φ, θ, ψ, _, _, hE⟩ := Dynamics.exists_eulerZXZ_eq hR
  have he0 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hexp_axis : ∀ (v : Fin 3 → ℝ), v ⬝ᵥ v = 1 → ∀ α : ℝ,
      exp (α • TauCeti.crossProductMatrix ℝ v) =
        Quaternion.rotMatrix (Quaternion.axisAngle α v) := fun v hv α ↦ by
    have hso : so3Exp (α • v) = exp (α • TauCeti.crossProductMatrix ℝ v) := by
      have h := Dynamics.eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
        (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_so3Exp_smul v t i j) α (Set.mem_univ α)
      simpa only [zero_smul, so3Exp_zero, Matrix.one_mul, sub_zero] using h
    rw [← hso, so3Exp_eq_rotMatrix_axisAngle hv α]
  set q := Quaternion.axisAngle φ ![0, 0, 1] * Quaternion.axisAngle θ ![1, 0, 0] *
    Quaternion.axisAngle ψ ![0, 0, 1]
  have hq : Quaternion.normSq q = 1 := by
    simp only [q, map_mul, Quaternion.normSq_axisAngle he0, Quaternion.normSq_axisAngle he2,
      mul_one]
  have hR_eq : R = Quaternion.rotMatrix q := by
    rw [← hE, Dynamics.eulerZXZ_def, Dynamics.rotMatZ_eq_exp, Dynamics.rotMatX_eq_exp,
      Dynamics.rotMatZ_eq_exp, hexp_axis _ he2 φ, hexp_axis _ he0 θ, hexp_axis _ he2 ψ,
      Quaternion.rotMatrix_mul, Quaternion.rotMatrix_mul]
  obtain ⟨u, α, hu, h0, hpi, hso⟩ := exists_so3Exp_eq_of_unitQuaternion hq
  exact ⟨u, α, hu, h0, hpi, hso.trans hR_eq.symm⟩

/-- Surjectivity of `so3Exp` onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem exists_so3Exp_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ ω : Fin 3 → ℝ, so3Exp ω = R := by
  obtain ⟨u, θ, _, _, _, h⟩ := exists_so3Exp_axisAngle_eq hR
  exact ⟨θ • u, h⟩

end SO3Exp

/-! ### Logarithmic Map on $\mathrm{SO}(3)$ -/

section SO3Log

/-- Logarithmic map $\mathrm{SO}(3) \to \mathfrak{so}(3)$ inverse to `so3Exp`:
uses $\theta / (2\sin\theta)$ (regularized via `1 / Real.sinc θ`) when `R.trace > -1`, and extracts
the unit rotation axis from `R + 1` at half-turn rotations `R.trace = -1`. -/
def so3Log (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  if -1 < R.trace then
    let θ := Real.arccos ((R.trace - 1) / 2)
    (1 / Real.sinc θ) • ((1 / 2 : ℝ) • ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1])
  else
    let c : Fin 3 → ℝ :=
      if R 1 1 ≤ R 0 0 ∧ R 2 2 ≤ R 0 0 then ![R 0 0 + 1, R 1 0, R 2 0]
      else if R 2 2 ≤ R 1 1 then ![R 0 1, R 1 1 + 1, R 2 1]
      else ![R 0 2, R 1 2, R 2 2 + 1]
    (Real.pi / Real.sqrt (c ⬝ᵥ c)) • c

/-- `so3Log 1 = 0`. -/
@[simp, grind =]
theorem so3Log_one : so3Log 1 = 0 := by
  have htr : (-1 : ℝ) < (1 : Matrix (Fin 3) (Fin 3) ℝ).trace := by
    simp [Matrix.trace]; norm_num
  rw [so3Log]
  split_ifs
  simp [Matrix.trace]

/-- Classical sine-quotient formula for `so3Log R` when `-1 < R.trace < 3`:
`so3Log R = (θ / (2 * sin θ)) • ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1]` where
`θ = Real.arccos ((R.trace - 1) / 2)`. -/
theorem so3Log_eq_of_trace_gt_neg_one_lt_three {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hgt : -1 < R.trace) (hlt : R.trace < 3) :
    so3Log R =
      (Real.arccos ((R.trace - 1) / 2) /
        (2 * Real.sin (Real.arccos ((R.trace - 1) / 2)))) •
        ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1] := by
  set θ := Real.arccos ((R.trace - 1) / 2)
  have hθ : θ ≠ 0 := by
    intro h0
    have hcos := congrArg Real.cos h0
    rw [Real.cos_arccos (by linarith) (by linarith), Real.cos_zero] at hcos
    linarith
  rw [so3Log]
  split_ifs
  rw [smul_smul, Real.sinc_of_ne_zero hθ]
  congr 1
  field_simp [hθ]

private lemma trace_so3Exp_smul_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    (so3Exp (θ • u)).trace = 1 + 2 * Real.cos θ := by
  rw [so3Exp_smul_of_dotProduct_eq_one hu θ, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    trace_crossProductMatrix, trace_crossProductMatrix_sq, hu]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma skewVec_so3Exp_smul_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    let R := so3Exp (θ • u)
    ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1] = (2 * Real.sin θ) • u := by
  intro R
  have hR : R = 1 + Real.sin θ • TauCeti.crossProductMatrix ℝ u +
      (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) :=
    so3Exp_smul_of_dotProduct_eq_one hu θ
  ext i
  fin_cases i <;>
    simp [R, hR, TauCeti.crossProductMatrix_apply] <;>
    ring

private lemma so3Log_so3Exp_of_lt_pi {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    so3Log (so3Exp (θ • u)) = θ • u := by
  have hcos_gt : -1 < Real.cos θ := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl hpi
  have htr : -1 < (so3Exp (θ • u)).trace := by
    rw [trace_so3Exp_smul_unit hu θ]; linarith
  have harccos : Real.arccos (((so3Exp (θ • u)).trace - 1) / 2) = θ := by
    rw [trace_so3Exp_smul_unit hu θ]
    rw [show (1 + 2 * Real.cos θ - 1) / 2 = Real.cos θ by ring, Real.arccos_cos h0 hpi.le]
  have hsinc_pos : 0 < Real.sinc θ := Real.sinc_pos (by rw [abs_of_nonneg h0]; exact hpi)
  rw [so3Log]
  split_ifs
  rw [harccos, skewVec_so3Exp_smul_unit hu θ, smul_smul, smul_smul]
  congr 1
  calc
    (1 / Real.sinc θ) * (1 / 2 : ℝ) * (2 * Real.sin θ)
        = Real.sin θ / Real.sinc θ := by ring
    _ = (θ * Real.sinc θ) / Real.sinc θ := by rw [mul_sinc_eq_sin]
    _ = θ := mul_div_cancel_right₀ θ hsinc_pos.ne'

private lemma so3Exp_pi_entry {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (i j : Fin 3) :
    so3Exp (Real.pi • u) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        2 * (u i * u j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have hsq : (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) i j =
      u i * u j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have hv := congrFun (crossProductMatrix_sq_mulVec u (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one, dotProduct_single, hu, Matrix.one_apply, Pi.single_apply,
      eq_comm, mul_comm] using hv
  rw [so3Exp_smul_of_dotProduct_eq_one hu Real.pi, Real.sin_pi, Real.cos_pi]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, hsq]
  ring

private lemma so3Exp_pi_col_branch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (k : Fin 3)
    (huk : 0 < u k ^ 2) :
    let c := fun i : Fin 3 ↦ (so3Exp (Real.pi • u) + 1) i k
    let w := (Real.pi / Real.sqrt (c ⬝ᵥ c)) • c
    w ⬝ᵥ w = Real.pi ^ 2 ∧ so3Exp w = so3Exp (Real.pi • u) := by
  intro c w
  have ha : 2 * u k ≠ 0 := fun hz ↦ by
    have hzk : u k = 0 := by linarith
    rw [hzk] at huk
    linarith
  have hc : c = (2 * u k) • u := by
    ext i
    simp only [c, Matrix.add_apply, Matrix.one_apply, so3Exp_pi_entry hu, Pi.smul_apply,
      smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]; ring
  have hc_dot : c ⬝ᵥ c = (2 * u k) ^ 2 := by
    rw [hc]; simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu]; ring
  set s := (2 * u k) / |2 * u k|
  have hs_sq : s ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (pow_ne_zero 2 ha)]
  have hsu : (s • u) ⬝ᵥ (s • u) = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu]
    linear_combination hs_sq
  have hw_eq : w = Real.pi • (s • u) := by
    dsimp only [w, s]
    rw [hc_dot, Real.sqrt_sq_eq_abs, hc, smul_smul, smul_smul]
    congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsu]; ring
  · rw [hw_eq]; ext i j
    rw [so3Exp_pi_entry hsu i j, so3Exp_pi_entry hu i j]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show s * u i * (s * u j) = s ^ 2 * (u i * u j) by ring, hs_sq, one_mul]

private lemma so3Log_props_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Log R ⬝ᵥ so3Log R ≤ Real.pi ^ 2 ∧ so3Exp (so3Log R) = R := by
  obtain ⟨u, θ, hu, h0, hpi, rfl⟩ := exists_so3Exp_axisAngle_eq hR
  rcases hpi.eq_or_lt with rfl | hlt
  · have htr : ¬ (-1 < (so3Exp (Real.pi • u)).trace) := by
      rw [trace_so3Exp_smul_unit hu Real.pi, Real.cos_pi]; linarith
    have hdiag : ∀ k : Fin 3, so3Exp (Real.pi • u) k k = 2 * u k ^ 2 - 1 := fun k ↦ by
      rw [so3Exp_pi_entry hu k k]; simp; ring
    have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hu
    have hbr : ∀ k : Fin 3, 0 < u k ^ 2 →
        (let c := fun i : Fin 3 ↦ (so3Exp (Real.pi • u) + 1) i k
         let w := (Real.pi / Real.sqrt (c ⬝ᵥ c)) • c
         w ⬝ᵥ w ≤ Real.pi ^ 2 ∧ so3Exp w = so3Exp (Real.pi • u)) := fun k huk ↦
      ⟨(so3Exp_pi_col_branch hu k huk).1.le, (so3Exp_pi_col_branch hu k huk).2⟩
    rw [so3Log]
    split_ifs with h0' h1'
    · rw [hdiag 0, hdiag 1, hdiag 2] at h0'
      rw [show ![so3Exp (Real.pi • u) 0 0 + 1, so3Exp (Real.pi • u) 1 0,
          so3Exp (Real.pi • u) 2 0] = fun i ↦ (so3Exp (Real.pi • u) + 1) i 0 from
        by ext i; fin_cases i <;> simp]
      exact hbr 0 (by linarith)
    · rw [hdiag 0, hdiag 1, hdiag 2] at h0'; rw [hdiag 1, hdiag 2] at h1'
      have hab : u 0 ^ 2 < u 1 ^ 2 := by by_contra hle; exact h0' ⟨by linarith, by linarith⟩
      rw [show ![so3Exp (Real.pi • u) 0 1, so3Exp (Real.pi • u) 1 1 + 1,
          so3Exp (Real.pi • u) 2 1] = fun i ↦ (so3Exp (Real.pi • u) + 1) i 1 from
        by ext i; fin_cases i <;> simp]
      exact hbr 1 (by linarith)
    · rw [hdiag 0, hdiag 1, hdiag 2] at h0'; rw [hdiag 1, hdiag 2] at h1'
      have hac : u 0 ^ 2 < u 2 ^ 2 := by by_contra hle; exact h0' ⟨by linarith, by linarith⟩
      rw [show ![so3Exp (Real.pi • u) 0 2, so3Exp (Real.pi • u) 1 2,
          so3Exp (Real.pi • u) 2 2 + 1] = fun i ↦ (so3Exp (Real.pi • u) + 1) i 2 from
        by ext i; fin_cases i <;> simp]
      exact hbr 2 (by linarith)
  · rw [so3Log_so3Exp_of_lt_pi hu h0 hlt]
    refine ⟨?_, rfl⟩
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hu, mul_one, ← sq]
    exact sq_le_sq' (by linarith) hlt.le

/-- Norm-squared bound on `so3Log`: for every
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `so3Log R ⬝ᵥ so3Log R ≤ Real.pi ^ 2`. -/
theorem so3Log_dotProduct_self_le {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Log R ⬝ᵥ so3Log R ≤ Real.pi ^ 2 :=
  (so3Log_props_of_mem_so3 hR).1

/-- Global right-inverse property of `so3Log`: for every
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `so3Exp (so3Log R) = R`. -/
theorem so3Exp_so3Log {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Exp (so3Log R) = R :=
  (so3Log_props_of_mem_so3 hR).2

/-- Principal-ball left-inverse property of `so3Log`: for every `ω : Fin 3 → ℝ` with
`ω ⬝ᵥ ω < Real.pi ^ 2`, `so3Log (so3Exp ω) = ω`. -/
theorem so3Log_so3Exp {ω : Fin 3 → ℝ} (hω : ω ⬝ᵥ ω < Real.pi ^ 2) :
    so3Log (so3Exp ω) = ω := by
  by_cases h0 : ω = 0
  · subst h0; simp
  · have hdot_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos h0
    set θ := Real.sqrt (ω ⬝ᵥ ω)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hdot_pos
    have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    have hθ_lt : θ < Real.pi := by nlinarith [Real.pi_pos]
    set u := θ⁻¹ • ω
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hθ_sq]
      field_simp [hθ_pos.ne']
    have hω_eq : ω = θ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
    rw [congrArg (fun x ↦ so3Log (so3Exp x)) hω_eq, so3Log_so3Exp_of_lt_pi hu hθ_pos.le hθ_lt]
    exact hω_eq.symm

end SO3Log

/-! ### Left Jacobian, Inverse Left Jacobian, and Bridge to `se3Exp` -/

section LeftJacobianSection

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Left Jacobian $J_l(\omega)$ of $\mathrm{SO}(3)$ in closed form. -/
def leftJacobian (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θSq := ω ⬝ᵥ ω; let θ := Real.sqrt θSq; let W := TauCeti.crossProductMatrix ℝ ω
  let c₁ := (1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2
  let c₂ := if θSq = 0 then (1 / 6 : ℝ) else (θ - Real.sin θ) / (θ * θSq)
  1 + c₁ • W + c₂ • (W * W)

/-- Definitional expansion of `leftJacobian`. -/
theorem leftJacobian_def (ω : Fin 3 → ℝ) :
    leftJacobian ω =
      let θSq := ω ⬝ᵥ ω; let θ := Real.sqrt θSq; let W := TauCeti.crossProductMatrix ℝ ω
      let c₁ := (1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2
      let c₂ := if θSq = 0 then (1 / 6 : ℝ) else (θ - Real.sin θ) / (θ * θSq)
      1 + c₁ • W + c₂ • (W * W) := by
  rfl

/-- Inverse left Jacobian $J_l(\omega)^{-1}$ of $\mathrm{SO}(3)$ in closed form. -/
def invLeftJacobian (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θSq := ω ⬝ᵥ ω; let θ := Real.sqrt θSq; let W := TauCeti.crossProductMatrix ℝ ω
  let d := if θSq = 0 then (1 / 12 : ℝ) else (1 - Real.cos (θ / 2) / Real.sinc (θ / 2)) / θSq
  1 - (1 / 2 : ℝ) • W + d • (W * W)

/-- Definitional expansion of `invLeftJacobian`. -/
theorem invLeftJacobian_def (ω : Fin 3 → ℝ) :
    invLeftJacobian ω =
      let θSq := ω ⬝ᵥ ω; let θ := Real.sqrt θSq; let W := TauCeti.crossProductMatrix ℝ ω
      let d := if θSq = 0 then (1 / 12 : ℝ) else (1 - Real.cos (θ / 2) / Real.sinc (θ / 2)) / θSq
      1 - (1 / 2 : ℝ) • W + d • (W * W) := by
  rfl

/-- `leftJacobian 0 = 1`. -/
@[simp, grind =]
theorem leftJacobian_zero : leftJacobian 0 = 1 := by
  simp [leftJacobian_def]

/-- `invLeftJacobian 0 = 1`. -/
@[simp, grind =]
theorem invLeftJacobian_zero : invLeftJacobian 0 = 1 := by
  simp [invLeftJacobian_def]

private lemma leftJacobian_inv_pair {ω : Fin 3 → ℝ} (hω : ω ⬝ᵥ ω < (2 * Real.pi) ^ 2) :
    leftJacobian ω * invLeftJacobian ω = 1 ∧ invLeftJacobian ω * leftJacobian ω = 1 := by
  by_cases h0 : ω = 0
  · subst h0; simp
  · have hθSq_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos h0
    set θSq := ω ⬝ᵥ ω; set θ := Real.sqrt θSq
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hθSq_pos
    have hθ_sq : θ ^ 2 = θSq := Real.sq_sqrt hθSq_pos.le
    have hθ_lt : θ < 2 * Real.pi := by nlinarith [Real.pi_pos]
    set s := Real.sin (θ / 2); set c := Real.cos (θ / 2)
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hsinc_eq : Real.sinc (θ / 2) = 2 * s / θ := by
      rw [Real.sinc_of_ne_zero (by linarith)]; ring
    have hsin_eq : Real.sin θ = 2 * s * c := by
      have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
    set c₁ := (1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2
    set c₂ := (θ - Real.sin θ) / (θ * θSq)
    set d := (1 - Real.cos (θ / 2) / Real.sinc (θ / 2)) / θSq
    have hL : leftJacobian ω =
        1 + c₁ • TauCeti.crossProductMatrix ℝ ω +
          c₂ • (TauCeti.crossProductMatrix ℝ ω * TauCeti.crossProductMatrix ℝ ω) := by
      rw [leftJacobian_def]; dsimp only
      split_ifs with hzero
      · exact False.elim (hθSq_pos.ne' hzero)
      · rfl
    have hR : invLeftJacobian ω =
        1 + (-1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ ω +
          d • (TauCeti.crossProductMatrix ℝ ω * TauCeti.crossProductMatrix ℝ ω) := by
      rw [invLeftJacobian_def]; dsimp only
      split_ifs with hzero
      · exact False.elim (hθSq_pos.ne' hzero)
      · rw [sub_eq_add_neg, ← neg_smul, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    have hc1_eq : c₁ = 2 * s ^ 2 / θ ^ 2 := by
      rw [show c₁ = (1 / 2 : ℝ) * Real.sinc (θ / 2) ^ 2 from rfl, hsinc_eq]; ring
    have hc2_eq : c₂ = (θ - 2 * s * c) / θ ^ 3 := by
      rw [show c₂ = (θ - Real.sin θ) / (θ * θSq) from rfl, hsin_eq, ← hθ_sq]; ring
    have hd_eq : d = (2 * s - θ * c) / (2 * θ ^ 2 * s) := by
      rw [show d = (1 - c / Real.sinc (θ / 2)) / θSq from rfl, hsinc_eq, ← hθ_sq]
      field_simp [hθ_pos.ne', hs_pos.ne']
    have hW_coeff : c₁ + (-1 / 2 : ℝ) - θSq * (c₁ * d + c₂ * (-1 / 2 : ℝ)) = 0 := by
      rw [← hθ_sq, hc1_eq, hc2_eq, hd_eq]; field_simp [hθ_pos.ne', hs_pos.ne']; ring
    have hW2_coeff : c₂ + d + c₁ * (-1 / 2 : ℝ) - θSq * (c₂ * d) = 0 := by
      rw [← hθ_sq, hc1_eq, hc2_eq, hd_eq]; field_simp [hθ_pos.ne', hs_pos.ne']
      linear_combination -2 * θ * s * hsc
    refine ⟨?_, ?_⟩
    · rw [hL, hR, crossProductMatrix_poly_mul, hW_coeff, hW2_coeff, zero_smul, zero_smul,
        add_zero, add_zero]
    · rw [hL, hR, crossProductMatrix_poly_mul, add_comm (-1 / 2 : ℝ) c₁, mul_comm (-1 / 2 : ℝ) c₁,
        mul_comm d c₂, add_comm d c₂, mul_comm (-1 / 2 : ℝ) c₂, mul_comm d c₁,
        add_comm (c₂ * (-1 / 2 : ℝ)), hW_coeff, hW2_coeff, zero_smul, zero_smul, add_zero, add_zero]

/-- Right inverse of the left Jacobian: `leftJacobian ω * invLeftJacobian ω = 1` whenever
`ω ⬝ᵥ ω < (2 * Real.pi) ^ 2`. -/
theorem leftJacobian_mul_invLeftJacobian {ω : Fin 3 → ℝ} (hω : ω ⬝ᵥ ω < (2 * Real.pi) ^ 2) :
    leftJacobian ω * invLeftJacobian ω = 1 :=
  (leftJacobian_inv_pair hω).1

/-- Left inverse of the left Jacobian: `invLeftJacobian ω * leftJacobian ω = 1` whenever
`ω ⬝ᵥ ω < (2 * Real.pi) ^ 2`. -/
theorem invLeftJacobian_mul_leftJacobian {ω : Fin 3 → ℝ} (hω : ω ⬝ᵥ ω < (2 * Real.pi) ^ 2) :
    invLeftJacobian ω * leftJacobian ω = 1 :=
  (leftJacobian_inv_pair hω).2

private lemma smul_leftJacobian_smul_formula {ω : Fin 3 → ℝ} (hω : ω ≠ 0) (s : ℝ) :
    let θ₀ := Real.sqrt (ω ⬝ᵥ ω)
    let W := TauCeti.crossProductMatrix ℝ ω
    s • leftJacobian (s • ω) =
      s • 1 + ((1 - Real.cos (s * θ₀)) / θ₀ ^ 2) • W +
        ((s * θ₀ - Real.sin (s * θ₀)) / θ₀ ^ 3) • (W * W) := by
  intro θ₀ W
  by_cases hs : s = 0
  · subst hs; simp
  · have hdot_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos hω
    have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr hdot_pos
    have hθ₀_sq : θ₀ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    have hsw_dot : (s • ω) ⬝ᵥ (s • ω) = s ^ 2 * θ₀ ^ 2 := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hθ₀_sq]; ring
    have hsw_ne : (s • ω) ⬝ᵥ (s • ω) ≠ 0 := by
      rw [hsw_dot]; exact mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hθ₀_pos.ne')
    have hsqrt_sw : Real.sqrt ((s • ω) ⬝ᵥ (s • ω)) = |s| * θ₀ := by
      rw [hsw_dot, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, Real.sqrt_sq hθ₀_pos.le]
    rw [leftJacobian_def]; dsimp only
    split_ifs with hzero
    · exact False.elim (hsw_ne hzero)
    · rw [hsqrt_sw, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_add]
      simp only [smul_smul]
      congr 1
      · congr 1
        have h1 : s * ((1 / 2 : ℝ) * Real.sinc (|s| * θ₀ / 2) ^ 2 * s) =
            (2 * ((s * θ₀ / 2) * Real.sinc (s * θ₀ / 2)) ^ 2) / θ₀ ^ 2 := by
          rw [show |s| * θ₀ / 2 = |s * θ₀ / 2| by
            rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hθ₀_pos],
            sinc_abs_eq]
          field_simp [hθ₀_pos.ne']
        have hcos : 2 * Real.sin (s * θ₀ / 2) ^ 2 = 1 - Real.cos (s * θ₀) := by
          have h := Real.cos_two_mul' (s * θ₀ / 2)
          rw [show 2 * (s * θ₀ / 2) = s * θ₀ by ring] at h
          linarith [Real.sin_sq_add_cos_sq (s * θ₀ / 2)]
        rw [h1, mul_sinc_eq_sin, hcos]
      · congr 1
        rw [hsw_dot]
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · rw [abs_of_neg hs_neg, show -s * θ₀ = -(s * θ₀) by ring, Real.sin_neg]
          field_simp [hs, hθ₀_pos.ne']; ring
        · exact False.elim (hs rfl)
        · rw [abs_of_pos hs_pos]
          field_simp [hs, hθ₀_pos.ne']

private lemma hasDerivAt_smul_leftJacobian_smul (ω : Fin 3 → ℝ) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ (s • leftJacobian (s • ω)) i j) (so3Exp (t • ω) i j) t := by
  by_cases hω : ω = 0
  · subst hω
    simp only [smul_zero, leftJacobian_zero, so3Exp_zero, Matrix.smul_apply, smul_eq_mul]
    simpa using (hasDerivAt_id t).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  · generalize hθ₀_def : Real.sqrt (ω ⬝ᵥ ω) = θ₀
    set W := TauCeti.crossProductMatrix ℝ ω
    have hdot_pos : 0 < ω ⬝ᵥ ω := dotProduct_self_pos hω
    have hθ₀_pos : 0 < θ₀ := hθ₀_def ▸ Real.sqrt_pos.mpr hdot_pos
    have hfn : (fun s : ℝ ↦ (s • leftJacobian (s • ω)) i j) =
        fun s : ℝ ↦ s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          ((1 - Real.cos (s * θ₀)) / θ₀ ^ 2) * W i j +
          ((s * θ₀ - Real.sin (s * θ₀)) / θ₀ ^ 3) * (W * W) i j := by
      ext s; have hs := smul_leftJacobian_smul_formula hω s; rw [hθ₀_def] at hs
      dsimp only [W] at hs ⊢; rw [hs]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * θ₀) θ₀ t := by
      simpa using (hasDerivAt_id t).mul_const θ₀
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) t := by
      simpa using (hasDerivAt_id t).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    have h2 := hasDerivAt_one_sub_cos_div hθ₀_pos.ne' t
    have h3 : HasDerivAt (fun s : ℝ ↦ (s * θ₀ - Real.sin (s * θ₀)) / θ₀ ^ 3)
        ((1 - Real.cos (t * θ₀)) / θ₀ ^ 2) t := by
      refine ((hlin.sub ((Real.hasDerivAt_sin (t * θ₀)).comp t hlin)).div_const
        (θ₀ ^ 3)).congr_deriv ?_
      field_simp [hθ₀_pos.ne']
    refine ((h1.add (h2.mul_const (W i j))).add (h3.mul_const ((W * W) i j))).congr_deriv ?_
    have ht := so3Exp_smul_formula hω t; rw [hθ₀_def] at ht
    dsimp only [W] at ht ⊢; rw [ht]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Unifying Banach-algebra bridge for the left Jacobian:
`leftJacobian ω = oneSubExpNegDivSelf ℝ (-TauCeti.crossProductMatrix ℝ ω)`. -/
theorem leftJacobian_eq_oneSubExpNegDivSelf (ω : Fin 3 → ℝ) :
    leftJacobian ω = oneSubExpNegDivSelf ℝ (-TauCeti.crossProductMatrix ℝ ω) := by
  rw [oneSubExpNegDivSelf_eq_integral_exp, neg_neg]
  have hcont : Continuous (fun s : ℝ ↦ exp (s • TauCeti.crossProductMatrix ℝ ω)) := by
    have hlin : Continuous (fun s : ℝ ↦ s • TauCeti.crossProductMatrix ℝ ω) :=
      continuous_id.smul continuous_const
    exact (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 3) (Fin 3) ℝ)).comp hlin
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ exp (s • TauCeti.crossProductMatrix ℝ ω)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  ext i j
  have hL := (matrixEntryCLM i j).intervalIntegral_comp_comm hint
  simp only [matrixEntryCLM_apply] at hL
  rw [← hL]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s • leftJacobian (s • ω)) i j)
        ((exp (t • TauCeti.crossProductMatrix ℝ ω)) i j) t := by
    intro t _
    simpa only [← map_smul, ← so3Exp_eq_exp] using hasDerivAt_smul_leftJacobian_smul ω t i j
  have hint_ij : IntervalIntegrable
      (fun s : ℝ ↦ (exp (s • TauCeti.crossProductMatrix ℝ ω)) i j) volume 0 1 := by
    simpa only [Function.comp_def, matrixEntryCLM_apply] using
      ((matrixEntryCLM i j).continuous.comp hcont).intervalIntegrable 0 1
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ij
  simpa using hsub.symm

/-- Integral representation of the left Jacobian:
`leftJacobian ω = ∫ s in (0 : ℝ)..1, exp (s • TauCeti.crossProductMatrix ℝ ω)`. -/
theorem leftJacobian_eq_integral (ω : Fin 3 → ℝ) :
    leftJacobian ω = ∫ s in (0 : ℝ)..1, exp (s • TauCeti.crossProductMatrix ℝ ω) := by
  rw [leftJacobian_eq_oneSubExpNegDivSelf, oneSubExpNegDivSelf_eq_integral_exp, neg_neg]

/-- The rotation matrix of `se3Exp X` equals the Rodrigues exponential `so3Exp X.ang`. -/
theorem se3Exp_rotMat_eq_so3Exp (X : Screw ℝ) :
    (se3Exp X).rotMat = so3Exp X.ang := by
  rw [se3Exp_rotMat, so3Exp_eq_exp]

/-- The translation vector of `se3Exp X` equals `leftJacobian X.ang *ᵥ X.lin`. -/
theorem se3Exp_trans_eq_leftJacobian_mulVec (X : Screw ℝ) :
    (se3Exp X).trans = leftJacobian X.ang *ᵥ X.lin := by
  rw [se3Exp_trans, leftJacobian_eq_oneSubExpNegDivSelf]

end LeftJacobianSection

/-! ### Logarithmic Map, Manifold Retractions, and Subgroup Kinematics on `SpecialEuclidean ℝ` -/

section SE3LogAndRetractions

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Logarithmic map $\log_{\mathrm{SE}(3)} : \mathrm{SE}(3, \mathbb{R}) \to
\mathfrak{se}(3, \mathbb{R})$. -/
def se3Log (C : SpecialEuclidean ℝ) : Screw ℝ :=
  let ω := so3Log C.rotMat
  ⟨ω, invLeftJacobian ω *ᵥ C.trans⟩

/-- Angular velocity component of `se3Log C`. -/
@[simp, grind =]
lemma se3Log_ang (C : SpecialEuclidean ℝ) :
    (se3Log C).ang = so3Log C.rotMat := by
  rfl

/-- Linear velocity component of `se3Log C`. -/
@[simp, grind =]
lemma se3Log_lin (C : SpecialEuclidean ℝ) :
    (se3Log C).lin = invLeftJacobian (so3Log C.rotMat) *ᵥ C.trans := by
  rfl

/-- `se3Log 1 = 0`. -/
@[simp, grind =]
theorem se3Log_one : se3Log 1 = 0 := by
  ext <;> simp

/-- Global right-inverse property on `SpecialEuclidean ℝ`:
`se3Exp (se3Log C) = C` for every `C : SpecialEuclidean ℝ`. -/
theorem se3Exp_se3Log (C : SpecialEuclidean ℝ) :
    se3Exp (se3Log C) = C := by
  have hω_lt : so3Log C.rotMat ⬝ᵥ so3Log C.rotMat < (2 * Real.pi) ^ 2 := by
    have hle := (so3Log_props_of_mem_so3 C.rotMat_mem_specialOrthogonalGroup).1
    nlinarith [Real.pi_pos]
  apply ext_rotMat
  · rw [se3Exp_rotMat_eq_so3Exp, se3Log_ang, so3Exp_so3Log C.rotMat_mem_specialOrthogonalGroup]
  · rw [se3Exp_trans_eq_leftJacobian_mulVec, se3Log_ang, se3Log_lin, Matrix.mulVec_mulVec,
      leftJacobian_mul_invLeftJacobian hω_lt, Matrix.one_mulVec]

/-- Principal-ball left-inverse property on `SpecialEuclidean ℝ`:
`se3Log (se3Exp X) = X` whenever `X.ang ⬝ᵥ X.ang < Real.pi ^ 2`. -/
theorem se3Log_se3Exp {X : Screw ℝ} (hX : X.ang ⬝ᵥ X.ang < Real.pi ^ 2) :
    se3Log (se3Exp X) = X := by
  have hω_lt : X.ang ⬝ᵥ X.ang < (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
  ext
  · rw [se3Log_ang, se3Exp_rotMat_eq_so3Exp, so3Log_so3Exp hX]
  · rw [se3Log_lin, se3Exp_rotMat_eq_so3Exp, se3Exp_trans_eq_leftJacobian_mulVec,
      so3Log_so3Exp hX, Matrix.mulVec_mulVec, invLeftJacobian_mul_leftJacobian hω_lt,
      Matrix.one_mulVec]

/-- Right-trivialized manifold increment `oplus C X := C * se3Exp X` on `SpecialEuclidean ℝ`. -/
def oplus (C : SpecialEuclidean ℝ) (X : Screw ℝ) : SpecialEuclidean ℝ :=
  C * se3Exp X

/-- Definitional expansion of `oplus`. -/
theorem oplus_def (C : SpecialEuclidean ℝ) (X : Screw ℝ) :
    oplus C X = C * se3Exp X := by
  rfl

/-- Right-trivialized manifold difference `ominus C₂ C₁ := se3Log (C₁⁻¹ * C₂)` on
`SpecialEuclidean ℝ`. -/
def ominus (C₂ C₁ : SpecialEuclidean ℝ) : Screw ℝ :=
  se3Log (C₁⁻¹ * C₂)

/-- Definitional expansion of `ominus`. -/
theorem ominus_def (C₂ C₁ : SpecialEuclidean ℝ) :
    ominus C₂ C₁ = se3Log (C₁⁻¹ * C₂) := by
  rfl

/-- `oplus C 0 = C`. -/
@[simp, grind =]
theorem oplus_zero (C : SpecialEuclidean ℝ) : oplus C 0 = C := by
  simp [oplus_def]

/-- `ominus C C = 0`. -/
@[simp, grind =]
theorem ominus_self (C : SpecialEuclidean ℝ) : ominus C C = 0 := by
  simp [ominus_def]

/-- `oplus C₁ (ominus C₂ C₁) = C₂` for all `C₁, C₂ : SpecialEuclidean ℝ`. -/
@[simp, grind =]
theorem oplus_ominus (C₂ C₁ : SpecialEuclidean ℝ) :
    oplus C₁ (ominus C₂ C₁) = C₂ := by
  rw [oplus_def, ominus_def, se3Exp_se3Log, mul_inv_cancel_left]

/-- `ominus (oplus C X) C = X` whenever `X.ang ⬝ᵥ X.ang < Real.pi ^ 2`. -/
theorem ominus_oplus (C : SpecialEuclidean ℝ) {X : Screw ℝ}
    (hX : X.ang ⬝ᵥ X.ang < Real.pi ^ 2) :
    ominus (oplus C X) C = X := by
  rw [ominus_def, oplus_def, inv_mul_cancel_left, se3Log_se3Exp hX]

/-- Derivative of the one-parameter subgroup `s ↦ (se3Exp (s • X)).toHomMatrix`. -/
theorem hasDerivAt_toHomMatrix_se3Exp_smul (X : Screw ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (se3Exp (s • X)).toHomMatrix)
      ((se3Exp (t • X)).toHomMatrix * Screw.hatMatrix ℝ X) t := by
  have hfun : (fun s : ℝ ↦ (se3Exp (s • X)).toHomMatrix) =
      fun s : ℝ ↦ exp (s • Screw.hatMatrix ℝ X) := by
    ext s i j
    rw [toHomMatrix_se3Exp, map_smul]
  rw [hfun, toHomMatrix_se3Exp, map_smul]
  exact hasDerivAt_exp_smul_const (Screw.hatMatrix ℝ X) t

/-- Entrywise derivative of the one-parameter subgroup `s ↦ (se3Exp (s • X)).toHomMatrix`. -/
theorem hasDerivAt_toHomMatrix_se3Exp_smul_entry (X : Screw ℝ) (t : ℝ) (i j : HomIdx) :
    HasDerivAt (fun s : ℝ ↦ (se3Exp (s • X)).toHomMatrix i j)
      (((se3Exp (t • X)).toHomMatrix * Screw.hatMatrix ℝ X) i j) t :=
  (hasDerivAt_matrix_iff.mp (hasDerivAt_toHomMatrix_se3Exp_smul X t)) i j

end SE3LogAndRetractions

/-! ### Witnesses -/

-- Helical screw exponential action: rotating `(1, 0, 0)` by `π / 2` about `e₃` and translating by
-- `e₃` sends `(1, 0, 0)` to `(0, 1, 1)`.
example :
    let X : Screw ℝ := ⟨![0, 0, Real.pi / 2], ![0, 0, 1]⟩
    (se3Exp X) • (![1, 0, 0] : Fin 3 → ℝ) = ![0, 1, 1] := by
  intro X
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hang : X.ang = (Real.pi / 2) • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [X]
  have hrot : (se3Exp X).rotMat =
      1 + TauCeti.crossProductMatrix ℝ ![0, 0, 1] +
        (TauCeti.crossProductMatrix ℝ ![0, 0, 1] * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) := by
    rw [se3Exp_rotMat_eq_so3Exp, hang, so3Exp_smul_of_dotProduct_eq_one he2 (Real.pi / 2),
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have htrans : (se3Exp X).trans = ![0, 0, 1] := by
    rw [se3Exp_trans_eq_leftJacobian_mulVec]
    ext i
    fin_cases i <;> simp [X, leftJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply]
  ext i
  rw [smul_pt_def, Pi.add_apply, htrans, hrot]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    TauCeti.crossProductMatrix_apply]

-- Principal-ball round-trip witness: `X.ang ⬝ᵥ X.ang < π ^ 2` implies `se3Log (se3Exp X) = X`.
example :
    let X : Screw ℝ := ⟨![0, 0, Real.pi / 2], ![1, -2, 3]⟩
    X.ang ⬝ᵥ X.ang < Real.pi ^ 2 ∧ se3Log (se3Exp X) = X := by
  intro X
  have hlt : X.ang ⬝ᵥ X.ang < Real.pi ^ 2 := by
    have hdot : X.ang ⬝ᵥ X.ang = Real.pi ^ 2 / 4 := by
      simp [X, dotProduct, Fin.sum_univ_three]; ring
    rw [hdot]; nlinarith [Real.pi_pos]
  exact ⟨hlt, se3Log_se3Exp hlt⟩

-- Non-injectivity witness at `2 * Real.pi`: `X = ⟨![0, 0, 2 * Real.pi], 0⟩ ≠ 0` maps to `1`.
example :
    let X : Screw ℝ := ⟨![0, 0, 2 * Real.pi], 0⟩
    X ≠ 0 ∧ so3Exp X.ang = 1 ∧ se3Exp X = 1 ∧ se3Log (se3Exp X) ≠ X := by
  intro X
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hang : X.ang = (2 * Real.pi) • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [X]
  have hso : so3Exp X.ang = 1 := by
    rw [hang, so3Exp_smul_of_dotProduct_eq_one he2 (2 * Real.pi), Real.sin_two_pi,
      Real.cos_two_pi]
    simp
  have hexp : se3Exp X = 1 := by
    apply ext_rotMat
    · rw [se3Exp_rotMat_eq_so3Exp, hso, one_rotMat]
    · simp [se3Exp_trans_eq_leftJacobian_mulVec, X]
  have hne : X ≠ 0 := fun h0 ↦ by
    have h2 := congrFun (congrArg Screw.ang h0) 2
    simp [X] at h2
  refine ⟨hne, hso, hexp, ?_⟩
  rw [hexp, se3Log_one]
  exact hne.symm

end SpecialEuclidean

end PaperLib.EuclideanGeometry
