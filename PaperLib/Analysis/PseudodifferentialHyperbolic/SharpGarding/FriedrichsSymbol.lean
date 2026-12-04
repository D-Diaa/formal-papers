module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.ParametricBounds
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Friedrichs Symmetrization Mollifier, Slice, and Change-of-Variables Geometry

Constructs the even `L²`-normalized Friedrichs mollifier `φ`, its inverse Fourier kernel `ψ`,
the frequency weight `q(η, ζ)`, the Friedrichs slice `K_η(x, ζ)`, and the Friedrichs symbol
`p_F(x, ζ)`. Establishes the Fourier identities for `ψ` and `q`, the support and growth bounds
for `K_η`, the uniform `ζ`-derivative estimates for the rescaled frequency shift and bracket
ratio, and the `S⁰_{0,0}` template theorem for Friedrichs averages of `S⁰_{1,0}` symbols.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology LineDeriv

namespace TauCeti.Symbol

section FriedrichsMollifier

private theorem one_add_norm_sq_pos' {n : ℕ} (ζ : CoordinateSpace n) :
    (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by
  positivity

private def rawBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

private def evenBump (n : ℕ) (θ : CoordinateSpace n) : ℝ :=
  rawBump n θ + rawBump n (-θ)

private theorem contDiff_evenBump (n : ℕ) : ContDiff ℝ ∞ (evenBump n) :=
  (rawBump n).contDiff.add ((rawBump n).contDiff.comp contDiff_neg)

private theorem evenBump_neg (n : ℕ) (θ : CoordinateSpace n) :
    evenBump n (-θ) = evenBump n θ := by
  simp [evenBump, add_comm]

private theorem evenBump_eq_zero_of_le_norm (n : ℕ) {θ : CoordinateSpace n}
    (h : (1 / 16 : ℝ) ≤ ‖θ‖) : evenBump n θ = 0 := by
  have h1 : θ ∉ Metric.ball (0 : CoordinateSpace n) (rawBump n).rOut := by
    simp [rawBump, Metric.mem_ball, dist_zero_right]; linarith
  have h2 : -θ ∉ Metric.ball (0 : CoordinateSpace n) (rawBump n).rOut := by
    simp [rawBump, Metric.mem_ball, dist_zero_right, norm_neg]; linarith
  have hb1 : rawBump n θ = 0 := by
    rw [← Function.notMem_support, (rawBump n).support_eq]; exact h1
  have hb2 : rawBump n (-θ) = 0 := by
    rw [← Function.notMem_support, (rawBump n).support_eq]; exact h2
  simp [evenBump, hb1, hb2]

private theorem hasCompactSupport_evenBump (n : ℕ) : HasCompactSupport (evenBump n) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : CoordinateSpace n) (1 / 16))
    fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hθ (evenBump_eq_zero_of_le_norm n (not_le.1 h).le)

private theorem integral_evenBump_sq_pos (n : ℕ) :
    0 < ∫ θ : CoordinateSpace n, (evenBump n θ) ^ 2 := by
  have hcont : Continuous fun θ : CoordinateSpace n ↦ (evenBump n θ) ^ 2 :=
    (contDiff_evenBump n).continuous.pow 2
  have hsupp : HasCompactSupport fun θ : CoordinateSpace n ↦ (evenBump n θ) ^ 2 :=
    (hasCompactSupport_evenBump n).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have h0 : (evenBump n 0) ^ 2 ≠ 0 := by
    have hb0 : rawBump n 0 = 1 :=
      (rawBump n).one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [rawBump]))
    simp [evenBump, hb0]
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport hsupp) (fun _ ↦ sq_nonneg _) h0

private def friedrichsNormConst (n : ℕ) : ℝ :=
  (Real.sqrt (∫ θ : CoordinateSpace n, (evenBump n θ) ^ 2))⁻¹

/-- Smooth, even, `L²`-normalized Friedrichs mollifier `φ : 𝓢(ℝⁿ, ℝ)` supported in
`ball 0 (1 / 16)`. -/
def friedrichsMollifier (n : ℕ) : 𝓢(CoordinateSpace n, ℝ) :=
  ((hasCompactSupport_evenBump n).comp_left (g := (friedrichsNormConst n * ·))
    (mul_zero _)).toSchwartzMap (contDiff_const.mul (contDiff_evenBump n))

private theorem friedrichsMollifier_apply_eq (n : ℕ) (θ : CoordinateSpace n) :
    friedrichsMollifier n θ = friedrichsNormConst n * evenBump n θ := by
  dsimp [friedrichsMollifier]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ θ

/-- The Friedrichs mollifier `φ` is even: `φ (-θ) = φ θ`. -/
theorem friedrichsMollifier_neg (n : ℕ) (θ : CoordinateSpace n) :
    friedrichsMollifier n (-θ) = friedrichsMollifier n θ := by
  simp [friedrichsMollifier_apply_eq, evenBump_neg]

/-- The Friedrichs mollifier `φ` vanishes for `‖θ‖ ≥ 1 / 16`. -/
theorem friedrichsMollifier_eq_zero_of_le_sixteenth (n : ℕ) {θ : CoordinateSpace n}
    (h : (1 / 16 : ℝ) ≤ ‖θ‖) : friedrichsMollifier n θ = 0 := by
  simp [friedrichsMollifier_apply_eq, evenBump_eq_zero_of_le_norm n h]

/-- The Friedrichs mollifier `φ` vanishes for `‖θ‖ ≥ 1 / 8`. -/
theorem friedrichsMollifier_eq_zero_of_le_norm (n : ℕ) {θ : CoordinateSpace n}
    (h : (1 / 8 : ℝ) ≤ ‖θ‖) : friedrichsMollifier n θ = 0 :=
  friedrichsMollifier_eq_zero_of_le_sixteenth n (by linarith)

/-- The Friedrichs mollifier `φ` is `L²`-normalized: `∫ (φ θ)² dθ = 1`. -/
theorem integral_friedrichsMollifier_sq (n : ℕ) :
    ∫ θ : CoordinateSpace n, (friedrichsMollifier n θ) ^ 2 = 1 := by
  have hpos := integral_evenBump_sq_pos n
  simp_rw [friedrichsMollifier_apply_eq, mul_pow, integral_const_mul, friedrichsNormConst,
    inv_pow, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

/-- The complex-valued inverse Fourier kernel `ψ := 𝓕⁻ φ : 𝓢(ℝⁿ, ℂ)` of the Friedrichs
mollifier. -/
def friedrichsKernel (n : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  𝓕⁻ (SchwartzMap.postcompCLM Complex.ofRealCLM (friedrichsMollifier n))

/-- Definitional characterization of `friedrichsKernel`. -/
theorem friedrichsKernel_def (n : ℕ) :
    friedrichsKernel n =
      𝓕⁻ (SchwartzMap.postcompCLM Complex.ofRealCLM (friedrichsMollifier n)) := by
  rfl

/-- The Fourier transform of `friedrichsKernel n` is `friedrichsMollifier n` (as a complex map). -/
@[simp]
theorem fourier_friedrichsKernel_apply (n : ℕ) (θ : CoordinateSpace n) :
    𝓕 (friedrichsKernel n) θ = (friedrichsMollifier n θ : ℂ) := by
  rw [friedrichsKernel_def, FourierTransform.fourier_fourierInv_eq]
  simp [SchwartzMap.postcompCLM_apply]

/-- **Identity (A)**: `∫ w, 𝐞 ⟪θ, w⟫ • ψ w = φ θ` (by evenness of `φ`). -/
theorem integral_fourierChar_friedrichsKernel (n : ℕ) (θ : CoordinateSpace n) :
    ∫ w : CoordinateSpace n, 𝐞 ⟪θ, w⟫ • friedrichsKernel n w =
      (friedrichsMollifier n θ : ℂ) := by
  have h1 := fourier_friedrichsKernel_apply n (-θ)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, friedrichsMollifier_neg] at h1
  refine (integral_congr_ae (.of_forall fun w ↦ ?_)).trans h1
  rw [inner_neg_right, neg_neg, real_inner_comm]

/-- **Identity (B)**: `∫ w, 𝐞 ⟪θ, w⟫ • ((w j : ℂ) * ψ w) = (2πi)⁻¹ * (∂_j φ)(θ)`. -/
theorem integral_fourierChar_coord_mul_friedrichsKernel (n : ℕ) (j : Fin n)
    (θ : CoordinateSpace n) :
    ∫ w : CoordinateSpace n, 𝐞 ⟪θ, w⟫ • ((w j : ℂ) * friedrichsKernel n w) =
      (2 * π * Complex.I)⁻¹ * ((coordinateDeriv [j] (⇑(friedrichsMollifier n)) θ : ℝ) : ℂ) := by
  let φC : 𝓢(CoordinateSpace n, ℂ) :=
    SchwartzMap.postcompCLM Complex.ofRealCLM (friedrichsMollifier n)
  let e : CoordinateSpace n := EuclideanSpace.single j (1 : ℝ)
  have h1 : 𝓕 (𝓕⁻ (∂_{e} φC)) (-θ) = (∂_{e} φC) (-θ) := by
    rw [FourierTransform.fourier_fourierInv_eq]
  have hderiv_neg :
      (∂_{e} φC) (-θ) = -((coordinateDeriv [j] (⇑(friedrichsMollifier n)) θ : ℝ) : ℂ) := by
    have hcomp : (fun y : CoordinateSpace n ↦ (friedrichsMollifier n (-y) : ℂ)) =
        (fun y ↦ (friedrichsMollifier n y : ℂ)) := by
      ext y; simp [friedrichsMollifier_neg]
    have hd1 : fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) (-θ) (-e) =
        fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) θ e := by
      have hL : HasFDerivAt (fun y : CoordinateSpace n ↦ (friedrichsMollifier n (-y) : ℂ))
          ((fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) (-θ)).comp
            (-ContinuousLinearMap.id ℝ (CoordinateSpace n))) θ :=
        ((Complex.ofRealCLM.contDiff.comp (friedrichsMollifier n).smooth').differentiable
          (by simp) (-θ)).hasFDerivAt.comp θ (hasFDerivAt_id θ).neg
      have hR : HasFDerivAt (fun y : CoordinateSpace n ↦ (friedrichsMollifier n y : ℂ))
          (fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) θ) θ :=
        ((Complex.ofRealCLM.contDiff.comp (friedrichsMollifier n).smooth').differentiable
          (by simp) θ).hasFDerivAt
      rw [hcomp] at hL
      have heq := congrArg (fun L ↦ L e) (hL.unique hR)
      simpa using heq
    have hreal : fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) θ e =
        ((coordinateDeriv [j] (⇑(friedrichsMollifier n)) θ : ℝ) : ℂ) := by
      have hsm : ContDiff ℝ ∞ (⇑(friedrichsMollifier n)) := (friedrichsMollifier n).smooth'
      have h := Complex.ofRealCLM.coordinateDeriv_comp_left [j] (hsm.of_le (by simp)) θ
      simpa [Function.comp_def, coordinateDeriv_cons, coordinateDeriv_nil, e] using h
    have hphiC :
        (∂_{e} φC) (-θ) = fderiv ℝ (fun y ↦ (friedrichsMollifier n y : ℂ)) (-θ) e := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rfl
    rw [hphiC, ← hreal, ← hd1, map_neg, neg_neg]
  have hF : 𝓕 (𝓕⁻ (∂_{e} φC)) (-θ) =
      (-(2 * π * Complex.I)) *
        ∫ w : CoordinateSpace n, 𝐞 ⟪θ, w⟫ • ((w j : ℂ) * friedrichsKernel n w) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hiter := SchwartzMap.fourierInv_iterate_lineDerivOp_apply φC e 1 w
    simp only [Function.iterate_one, pow_one] at hiter
    change 𝐞 (-⟪w, -θ⟫) • (𝓕⁻ (∂_{e} φC) w) = _
    rw [hiter, inner_neg_right, neg_neg, real_inner_comm]
    have hinner : ⟪w, e⟫ = w j := by
      simp [e, EuclideanSpace.inner_single_right]
    rw [hinner, ← friedrichsKernel_def]
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hF, hderiv_neg] at h1
  have hneg : (2 * π * Complex.I) *
      ∫ w : CoordinateSpace n, 𝐞 ⟪θ, w⟫ • ((w j : ℂ) * friedrichsKernel n w) =
      ((coordinateDeriv [j] (⇑(friedrichsMollifier n)) θ : ℝ) : ℂ) := by
    linear_combination -h1
  rw [← hneg, inv_mul_cancel_left₀ h2piI]

/-- The real-valued Friedrichs frequency weight
`q(η, ζ) = (1 + ‖η‖²) ^ (-n/8) * φ((1 + ‖η‖²) ^ (-1/4) • (ζ - η))`. -/
def friedrichsWeight (n : ℕ) (η ζ : CoordinateSpace n) : ℝ :=
  (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) *
    friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (ζ - η))

/-- Definitional unfolding of `friedrichsWeight`. -/
theorem friedrichsWeight_def (n : ℕ) (η ζ : CoordinateSpace n) :
    friedrichsWeight n η ζ =
      (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) *
        friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (ζ - η)) := by
  rfl

/-- `ζ ↦ friedrichsWeight n η ζ` is smooth. -/
theorem contDiff_friedrichsWeight (n : ℕ) (η : CoordinateSpace n) :
    ContDiff ℝ ∞ (friedrichsWeight n η) := by
  have haff : ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦
      (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (ζ - η)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  exact contDiff_const.mul ((friedrichsMollifier n).smooth'.comp haff)

/-- `ζ ↦ friedrichsWeight n η ζ` has compact support. -/
theorem hasCompactSupport_friedrichsWeight (n : ℕ) (η : CoordinateSpace n) :
    HasCompactSupport (friedrichsWeight n η) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall η ((1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ))) fun ζ hζ ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt
  have hle : (1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) ≤ ‖ζ - η‖ := (not_le.1 hgt).le
  have hnorm : (1 / 8 : ℝ) ≤ ‖(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (ζ - η)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (one_add_norm_sq_pos' η)]; norm_num
    calc (1 / 8 : ℝ) =
          (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) * ((1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) := by
            rw [mul_left_comm, hmul, mul_one]
      _ ≤ (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) * ‖ζ - η‖ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
  exact hζ (by simp [friedrichsWeight_def, friedrichsMollifier_eq_zero_of_le_norm n hnorm])

/-- `ζ ↦ (friedrichsWeight n η ζ : ℂ)` has temperate growth. -/
theorem hasTemperateGrowth_friedrichsWeight_complex (n : ℕ) (η : CoordinateSpace n) :
    (fun ζ ↦ (friedrichsWeight n η ζ : ℂ)).HasTemperateGrowth :=
  ((hasCompactSupport_friedrichsWeight n η).comp_left Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (contDiff_friedrichsWeight n η))

/-- Exact closed form for the inverse Fourier transform `h_η(z) := 𝓕⁻(q(η, ·))(z)`. -/
theorem fourierInv_friedrichsWeight_complex (n : ℕ) (η z : CoordinateSpace n) :
    𝓕⁻ (fun ζ ↦ (friedrichsWeight n η ζ : ℂ)) z =
      𝐞 ⟪η, z⟫ • (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ) •
        friedrichsKernel n ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z) := by
  have hpos : 0 < 1 + ‖η‖ ^ 2 := one_add_norm_sq_pos' η
  set c : ℝ := (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ)
  have hc : 0 < c := by positivity
  have hcinv : c⁻¹ = (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_neg hpos.le]; norm_num
  have hpow : |c ^ Module.finrank ℝ (CoordinateSpace n)|⁻¹ = (1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 4) := by
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc n), ← Real.rpow_natCast c n,
      ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 1; ring
  have htrans : 𝓕⁻ (fun ζ ↦ (friedrichsWeight n η ζ : ℂ)) z =
      𝐞 ⟪η, z⟫ • (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) •
        𝓕⁻ (fun ζ' ↦ (friedrichsMollifier n (c • ζ') : ℂ)) z := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    rw [← MeasureTheory.integral_add_right_eq_self _ η]
    rw [Circle.smul_def, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
    simp only [friedrichsWeight_def, add_sub_cancel_right, Complex.ofReal_mul, inner_add_left,
      AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul, c]
    ring
  rw [htrans]
  have hdil := TauCeti.fourierInv_comp_smul (fun y ↦ (friedrichsMollifier n y : ℂ)) c z
  rw [hpow, hcinv] at hdil
  have hker : 𝓕⁻ (fun y ↦ (friedrichsMollifier n y : ℂ)) ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z) =
      friedrichsKernel n ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z) := by
    rw [friedrichsKernel_def, SchwartzMap.fourierInv_coe]
    rfl
  rw [hdil, hker, Complex.real_smul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  have hexp : (((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
      (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 4) : ℝ) : ℂ) =
      (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 8) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
    congr 2; ring
  calc (𝐞 ⟪η, z⟫ : ℂ) * ((((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
        ((((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 4) : ℝ) : ℂ) *
          friedrichsKernel n ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z)))
      = (𝐞 ⟪η, z⟫ : ℂ) * (((((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 8) : ℝ) : ℂ) *
        (((1 + ‖η‖ ^ 2) ^ ((n : ℝ) / 4) : ℝ) : ℂ)) *
          friedrichsKernel n ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) • z)) := by ring
    _ = _ := by rw [hexp]

end FriedrichsMollifier

section FriedrichsGeometry

variable {n : ℕ}

/-- On the Friedrichs mollifier support `‖η - ζ‖ ≤ (1 / 8) (1 + ‖η‖²) ^ (1 / 4)`, the bracket
`1 + ‖η‖²` is bounded above by `2 (1 + ‖ζ‖²)`. -/
theorem one_add_norm_sq_le_two_mul_of_norm_sub_le {η ζ : CoordinateSpace n}
    (h : ‖η - ζ‖ ≤ (1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) :
    1 + ‖η‖ ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg ‖η‖]
  have hsq : ‖η - ζ‖ ^ 2 ≤ (1 / 64 : ℝ) * (1 + ‖η‖ ^ 2) := by
    have hpow : ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hle : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖η‖ ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    calc ‖η - ζ‖ ^ 2 ≤ ((1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (1 / 64 : ℝ) * ((1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = (1 / 64 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by rw [hpow]
      _ ≤ (1 / 64 : ℝ) * (1 + ‖η‖ ^ 2) := by gcongr
  have htri : ‖η‖ ≤ ‖ζ‖ + ‖η - ζ‖ := by
    simpa [sub_eq_add_neg] using norm_add_le ζ (η - ζ)
  have hηsq : ‖η‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖ζ‖ ^ 2 + 3 * ‖η - ζ‖ ^ 2 := by
    have h0 : ‖η‖ ^ 2 ≤ (‖ζ‖ + ‖η - ζ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ζ‖ - 2 * ‖η - ζ‖)]
  nlinarith

/-- On the Friedrichs mollifier support `‖η - ζ‖ ≤ (1 / 8) (1 + ‖η‖²) ^ (1 / 4)`, we have
`‖η - ζ‖ ≤ (1 / 4) (1 + ‖ζ‖²) ^ (1 / 4)`. -/
theorem norm_sub_le_quarter_of_norm_sub_le {η ζ : CoordinateSpace n}
    (h : ‖η - ζ‖ ≤ (1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)) :
    ‖η - ζ‖ ≤ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) := by
  have hbr := one_add_norm_sq_le_two_mul_of_norm_sub_le h
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hrp : (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) ≤ 2 * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) := by
    calc (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ)
        ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbr (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) := by gcongr
  nlinarith

/-- The rescaled frequency shift `η_s(u, ζ) := ζ + s (1 + ‖ζ‖²) ^ (1 / 4) • u`. -/
def friedrichsShift (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) :
    CoordinateSpace n :=
  ζ + (s * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) • u

/-- Definitional unfolding of `friedrichsShift`. -/
@[simp]
theorem friedrichsShift_def (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) :
    friedrichsShift u s ζ = ζ + (s * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) • u := by
  rfl

/-- The bracket ratio `D_s(u, ζ) := (1 + ‖η_s(u, ζ)‖²) / (1 + ‖ζ‖²)`. -/
def friedrichsRatio (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) : ℝ :=
  (1 + ‖friedrichsShift u s ζ‖ ^ 2) / (1 + ‖ζ‖ ^ 2)

/-- Definitional unfolding of `friedrichsRatio`. -/
@[simp]
theorem friedrichsRatio_def (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) :
    friedrichsRatio u s ζ = (1 + ‖friedrichsShift u s ζ‖ ^ 2) / (1 + ‖ζ‖ ^ 2) := by
  rfl

/-- Exact polynomial-in-`s` expansion of `friedrichsRatio`. -/
theorem friedrichsRatio_eq_expand (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) :
    friedrichsRatio u s ζ =
      1 + 2 * s * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) +
        s ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := one_add_norm_sq_pos' ζ
  have hne : (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0 := hpos.ne'
  rw [friedrichsRatio_def, friedrichsShift_def, norm_add_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  have hp1 : (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) / (1 + ‖ζ‖ ^ 2) = (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; norm_num
  have hp2 : ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 / (1 + ‖ζ‖ ^ 2) = (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hpos]; norm_num
  rw [← hp1, ← hp2]
  field_simp [hne]
  ring

/-- Uniform positivity of `friedrichsRatio` on the open neighborhood `‖u‖ ≤ 1 / 3`,
`|s| ≤ 5 / 4`. -/
theorem friedrichsRatio_ge_sixth {u : CoordinateSpace n} {s : ℝ} (hu : ‖u‖ ≤ 1 / 3)
    (hs : |s| ≤ 5 / 4) (ζ : CoordinateSpace n) : (1 / 6 : ℝ) ≤ friedrichsRatio u s ζ := by
  rw [friedrichsRatio_eq_expand]
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := one_add_norm_sq_pos' ζ
  have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
  have hζ : ‖ζ‖ ≤ (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hg1 : |⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)| ≤ 1 / 3 := by
    have hrp_pos : (0 : ℝ) < (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
    rw [abs_mul, abs_of_pos hrp_pos]
    have hcs : |⟪ζ, u⟫| ≤ ‖ζ‖ * ‖u‖ := abs_real_inner_le_norm ζ u
    have hrp : (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hpos]
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) + -3 / 4 ≤ 0)
    calc |⟪ζ, u⟫| * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)
        ≤ (‖ζ‖ * ‖u‖) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := by gcongr
      _ ≤ ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ)) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := by gcongr
      _ = (1 / 3 : ℝ) * ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 3 : ℝ) * 1 := by gcongr
      _ = 1 / 3 := mul_one _
  have hlin : -(5 / 6 : ℝ) ≤ 2 * s * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) := by
    have habs : |2 * s * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))| ≤ 5 / 6 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      nlinarith [abs_nonneg s, abs_nonneg (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))]
    exact neg_le_of_abs_le habs
  have hquad : 0 ≤ s ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by positivity
  linarith

/-- Two-sided uniform bounds `1 / 2 ≤ friedrichsRatio u s ζ ≤ 2` for `‖u‖ ≤ 1 / 4`, `|s| ≤ 1`. -/
theorem friedrichsRatio_bounds {u : CoordinateSpace n} {s : ℝ} (hu : ‖u‖ ≤ 1 / 4) (hs : |s| ≤ 1)
    (ζ : CoordinateSpace n) :
    (1 / 2 : ℝ) ≤ friedrichsRatio u s ζ ∧ friedrichsRatio u s ζ ≤ 2 := by
  rw [friedrichsRatio_eq_expand]
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := one_add_norm_sq_pos' ζ
  have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
  have hζ : ‖ζ‖ ≤ (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hg1 : |⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)| ≤ 1 / 4 := by
    have hrp_pos : (0 : ℝ) < (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
    rw [abs_mul, abs_of_pos hrp_pos]
    have hcs : |⟪ζ, u⟫| ≤ ‖ζ‖ * ‖u‖ := abs_real_inner_le_norm ζ u
    have hrp : (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hpos]
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) + -3 / 4 ≤ 0)
    calc |⟪ζ, u⟫| * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)
        ≤ (‖ζ‖ * ‖u‖) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := by gcongr
      _ ≤ ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 / 4 : ℝ)) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ) := by gcongr
      _ = (1 / 4 : ℝ) * ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * 1 := by gcongr
      _ = 1 / 4 := mul_one _
  have habs : |2 * s * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    nlinarith [abs_nonneg s, abs_nonneg (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))]
  have hlin := abs_le.1 habs
  have hquad_lo : 0 ≤ s ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by positivity
  have hquad_hi : s ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) ≤ 1 / 16 := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.1 hs]
    have hu2 : ‖u‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg u]
    have hrp : (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    calc s ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))
        ≤ 1 * ((1 / 16 : ℝ) * 1) := by gcongr
      _ = 1 / 16 := by ring
  exact ⟨by linarith, by linarith⟩

/-- Joint smoothness of `(u, s, ζ) ↦ friedrichsShift u s ζ`. -/
theorem contDiff_friedrichsShift_joint :
    ContDiff ℝ ∞ (fun p : (CoordinateSpace n × ℝ) × CoordinateSpace n ↦
      friedrichsShift p.1.1 p.1.2 p.2) := by
  simp only [friedrichsShift_def]
  have hbr : ContDiff ℝ ∞ (fun p : (CoordinateSpace n × ℝ) × CoordinateSpace n ↦
      (1 + ‖p.2‖ ^ 2) ^ (1 / 4 : ℝ)) :=
    ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).rpow_const_of_ne
      fun p ↦ (one_add_norm_sq_pos' p.2).ne')
  exact contDiff_snd.add (((contDiff_snd.comp contDiff_fst).mul hbr).smul
    (contDiff_fst.comp contDiff_fst))

/-- Smoothness of `ζ ↦ friedrichsShift u s ζ` for fixed `(u, s)`. -/
theorem contDiff_friedrichsShift (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (friedrichsShift u s) := by
  have hbr : ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦ (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ζ ↦ (one_add_norm_sq_pos' ζ).ne'
  change ContDiff ℝ ∞ fun ζ ↦ ζ + (s * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) • u
  exact contDiff_id.add ((contDiff_const.mul hbr).smul contDiff_const)

/-- Joint smoothness of `(u, s, ζ) ↦ friedrichsRatio u s ζ`. -/
theorem contDiff_friedrichsRatio_joint :
    ContDiff ℝ ∞ (fun p : (CoordinateSpace n × ℝ) × CoordinateSpace n ↦
      friedrichsRatio p.1.1 p.1.2 p.2) := by
  simp only [friedrichsRatio_def]
  exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_friedrichsShift_joint)).div
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
    (fun p ↦ (one_add_norm_sq_pos' p.2).ne')

/-- Smoothness of `ζ ↦ friedrichsRatio u s ζ` for fixed `(u, s)`. -/
theorem contDiff_friedrichsRatio (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (friedrichsRatio u s) := by
  change ContDiff ℝ ∞ fun ζ ↦ (1 + ‖friedrichsShift u s ζ‖ ^ 2) / (1 + ‖ζ‖ ^ 2)
  exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_friedrichsShift u s))).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) (fun ζ ↦ (one_add_norm_sq_pos' ζ).ne')

/-- Uniform `ζ`-derivative bounds for `⟪ζ, u⟫ (1 + ‖ζ‖²) ^ r` over `‖u‖ ≤ 1 / 4`. -/
theorem exists_iteratedFDeriv_inner_bracket_le (r : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n), ‖u‖ ≤ 1 / 4 → ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ζ ↦ ⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ r) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (r + 1 / 2 - (k : ℝ) / 2) := by
  have hcomp : ∀ l : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ζ ↦ ⟪ζ, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖ζ‖ ^ 2) ^ r) ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ (r + 1 / 2 - (k : ℝ) / 2) := by
    intro l
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le
      (EuclideanSpace.single l (1 : ℝ)) r k
    exact ⟨max C 0, le_max_right _ _, fun ζ ↦ (hC ζ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  choose C hC0 hC using hcomp
  refine ⟨(1 / 4 : ℝ) * ∑ l : Fin n, C l,
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ hC0 l), fun u hu ζ ↦ ?_⟩
  have hu_eq : u = ∑ l : Fin n, u l • EuclideanSpace.single l (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
  have hfun : (fun y : CoordinateSpace n ↦ ⟪y, u⟫ * (1 + ‖y‖ ^ 2) ^ r) =
      fun y ↦ ∑ l : Fin n,
        u l • (⟪y, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖y‖ ^ 2) ^ r) := by
    ext y
    conv_lhs => rw [hu_eq]
    simp [inner_sum, inner_smul_right, Finset.sum_mul, mul_assoc]
  have hsm (l : Fin n) : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦
      ⟪y, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖y‖ ^ 2) ^ r) :=
    (contDiff_id.inner ℝ contDiff_const).mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun y ↦ (one_add_norm_sq_pos' y).ne')
  have hsum : iteratedFDeriv ℝ k
      (fun y : CoordinateSpace n ↦ ∑ l : Fin n,
        u l • (⟪y, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖y‖ ^ 2) ^ r)) ζ =
      ∑ l : Fin n, iteratedFDeriv ℝ k
        ((u l) • fun y ↦ ⟪y, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖y‖ ^ 2) ^ r) ζ := by
    rw [iteratedFDeriv_sum (fun l _ ↦ ((hsm l).const_smul (u l)).of_le (by simp)),
      Finset.sum_apply]
    rfl
  rw [hfun, hsum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [iteratedFDeriv_const_smul_apply (((hsm l).contDiffAt).of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  have hul : |u l| ≤ 1 / 4 := (PiLp.norm_apply_le u l).trans hu
  have hCl0 : 0 ≤ C l := hC0 l
  calc |u l| * ‖iteratedFDeriv ℝ k
          (fun y ↦ ⟪y, EuclideanSpace.single l (1 : ℝ)⟫ * (1 + ‖y‖ ^ 2) ^ r) ζ‖
      ≤ (1 / 4 : ℝ) * (C l * (1 + ‖ζ‖ ^ 2) ^ (r + 1 / 2 - (k : ℝ) / 2)) := by
        have := hC l ζ
        gcongr
    _ = 1 / 4 * (C l * (1 + ‖ζ‖ ^ 2) ^ (r + 1 / 2 - (k : ℝ) / 2)) := rfl

/-- Uniform `ζ`-derivative bounds for `‖u‖² (1 + ‖ζ‖²) ^ r` over `‖u‖ ≤ 1 / 4`. -/
theorem exists_iteratedFDeriv_norm_sq_bracket_le (r : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n), ‖u‖ ≤ 1 / 4 → ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ζ ↦ ‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ r) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (r - (k : ℝ) / 2) := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n) r k
  refine ⟨max C 0, le_max_right _ _, fun u hu ζ ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun y ↦ (one_add_norm_sq_pos' y).ne'
  change ‖iteratedFDeriv ℝ k ((‖u‖ ^ 2) • fun y ↦ (1 + ‖y‖ ^ 2) ^ r) ζ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hsm.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  calc ‖u‖ ^ 2 * ‖iteratedFDeriv ℝ k (fun y ↦ (1 + ‖y‖ ^ 2) ^ r) ζ‖
      ≤ 1 * (max C 0 * (1 + ‖ζ‖ ^ 2) ^ (r - (k : ℝ) / 2)) := by
        have h1 : ‖iteratedFDeriv ℝ k (fun y ↦ (1 + ‖y‖ ^ 2) ^ r) ζ‖ ≤
            max C 0 * (1 + ‖ζ‖ ^ 2) ^ (r - (k : ℝ) / 2) :=
          (hC ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        gcongr
    _ = max C 0 * (1 + ‖ζ‖ ^ 2) ^ (r - (k : ℝ) / 2) := one_mul _

/-- Uniform `ζ`-derivative bounds for `friedrichsShift u s` over `‖u‖ ≤ 1 / 4`, `|s| ≤ 1`. -/
theorem exists_iteratedFDeriv_friedrichsShift_le (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ j (friedrichsShift u s) ζ‖ ≤
          M * (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2) := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n)
      (1 / 4 : ℝ) j
  refine ⟨1 + max C 0, by positivity, fun u s hu hs ζ ↦ ?_⟩
  let Lu : ℝ →L[ℝ] CoordinateSpace n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
  have hLu : ‖Lu‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    simp only [Lu, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs]
    nlinarith [abs_nonneg t, norm_nonneg u]
  have hbr_sm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun y ↦ (one_add_norm_sq_pos' y).ne'
  have hsm : ContDiff ℝ ∞ (s • fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) :=
    hbr_sm.const_smul s
  have hfun : friedrichsShift u s =
      (ContinuousLinearMap.id ℝ (CoordinateSpace n) : CoordinateSpace n → CoordinateSpace n) +
        (Lu ∘ (s • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ))) := by
    ext y; simp [friedrichsShift_def, Lu]
  have hid_at : ContDiffAt ℝ j
      (ContinuousLinearMap.id ℝ (CoordinateSpace n) : CoordinateSpace n → CoordinateSpace n) ζ :=
    (ContinuousLinearMap.id ℝ _).contDiff.contDiffAt
  have hLu_at : ContDiffAt ℝ j (Lu ∘ (s • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ))) ζ :=
    (Lu.contDiff.comp (hsm.of_le (by simp))).contDiffAt
  rw [hfun, iteratedFDeriv_add_apply hid_at hLu_at]
  refine (norm_add_le _ _).trans ?_
  have hid : ‖iteratedFDeriv ℝ j
      (ContinuousLinearMap.id ℝ (CoordinateSpace n) : CoordinateSpace n → CoordinateSpace n) ζ‖ ≤
      1 * (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2) := by
    have h :=
      (ContinuousLinearMap.id ℝ (CoordinateSpace n)).norm_iteratedFDeriv_le_one_add_norm_sq_rpow
        j ζ
    exact h.trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le) (by positivity))
  have h2 : ‖iteratedFDeriv ℝ j (Lu ∘ (s • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ))) ζ‖ ≤
      max C 0 * (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2) := by
    have h1 := Lu.norm_iteratedFDeriv_comp_left (n := j) (x := ζ) (hsm.contDiffAt) (by simp)
    refine h1.trans ?_
    rw [iteratedFDeriv_const_smul_apply (hbr_sm.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_eq_abs]
    have hexp : (1 + ‖ζ‖ ^ 2) ^ ((1 / 4 : ℝ) - (j : ℝ) / 2) ≤
        (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ζ‖]) (by linarith)
    calc ‖Lu‖ * (|s| * ‖iteratedFDeriv ℝ j (fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) ζ‖)
        ≤ 1 * (1 * (max C 0 * (1 + ‖ζ‖ ^ 2) ^ ((1 / 4 : ℝ) - (j : ℝ) / 2))) := by
          have hC' : ‖iteratedFDeriv ℝ j (fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) ζ‖ ≤
              max C 0 * (1 + ‖ζ‖ ^ 2) ^ ((1 / 4 : ℝ) - (j : ℝ) / 2) :=
            (hC ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          gcongr
      _ = max C 0 * (1 + ‖ζ‖ ^ 2) ^ ((1 / 4 : ℝ) - (j : ℝ) / 2) := by ring
      _ ≤ max C 0 * (1 + ‖ζ‖ ^ 2) ^ ((1 - (j : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
  linarith

/-- Uniform `ζ`-derivative bounds of order `0` for `friedrichsRatio u s`. -/
theorem exists_iteratedFDeriv_friedrichsRatio_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (friedrichsRatio u s) ζ‖ ≤
          M * (1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  rcases k with _ | k
  · refine ⟨2, by norm_num, fun u s hu hs ζ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg
      (by linarith [(friedrichsRatio_bounds hu hs ζ).1])]
    simpa using (friedrichsRatio_bounds hu hs ζ).2
  · obtain ⟨M1, hM10, hM1⟩ := exists_iteratedFDeriv_inner_bracket_le (n := n) (-3 / 4 : ℝ) (k + 1)
    obtain ⟨M2, hM20, hM2⟩ := exists_iteratedFDeriv_norm_sq_bracket_le (n := n) (-1 / 2 : ℝ) (k + 1)
    refine ⟨2 * M1 + M2, by positivity, fun u s hu hs ζ ↦ ?_⟩
    let g1 : CoordinateSpace n → ℝ := fun y ↦ ⟪y, u⟫ * (1 + ‖y‖ ^ 2) ^ (-3 / 4 : ℝ)
    let g2 : CoordinateSpace n → ℝ := fun y ↦ ‖u‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ)
    have hg1 : ContDiff ℝ ∞ g1 :=
      (contDiff_id.inner ℝ contDiff_const).mul
        ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
          fun y ↦ (one_add_norm_sq_pos' y).ne')
    have hg2 : ContDiff ℝ ∞ g2 :=
      contDiff_const.mul
        ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
          fun y ↦ (one_add_norm_sq_pos' y).ne')
    have hfun : friedrichsRatio u s =
        (fun _ ↦ (1 : ℝ)) + ((2 * s) • g1 + (s ^ 2) • g2) := by
      ext y; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g1, g2]
      rw [friedrichsRatio_eq_expand]; ring
    have hc_at : ContDiffAt ℝ (k + 1) (fun _ : CoordinateSpace n ↦ (1 : ℝ)) ζ :=
      contDiff_const.contDiffAt
    have hg1s : ContDiffAt ℝ (k + 1) ((2 * s) • g1) ζ :=
      (hg1.const_smul (2 * s)).contDiffAt.of_le (by simp)
    have hg2s : ContDiffAt ℝ (k + 1) ((s ^ 2) • g2) ζ :=
      (hg2.const_smul (s ^ 2)).contDiffAt.of_le (by simp)
    have hsum_at : ContDiffAt ℝ (k + 1) ((2 * s) • g1 + (s ^ 2) • g2) ζ := hg1s.add hg2s
    rw [hfun, iteratedFDeriv_add_apply hc_at hsum_at,
      iteratedFDeriv_const_of_ne (n := k + 1) (Nat.succ_ne_zero k), Pi.zero_apply, zero_add,
      iteratedFDeriv_add_apply hg1s hg2s,
      iteratedFDeriv_const_smul_apply (hg1.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hg2.contDiffAt.of_le (by simp))]
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have he1 : (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 + 1 / 2 - ((k + 1 : ℕ) : ℝ) / 2) ≤
        (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have he2 : (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - ((k + 1 : ℕ) : ℝ) / 2) ≤
        (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
      abs_pow]
    have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
    have hb1 : 2 * |s| * ‖iteratedFDeriv ℝ (k + 1) g1 ζ‖ ≤
        2 * M1 * (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) := by
      calc 2 * |s| * ‖iteratedFDeriv ℝ (k + 1) g1 ζ‖
          ≤ 2 * 1 * (M1 * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 + 1 / 2 - ((k + 1 : ℕ) : ℝ) / 2)) := by
            have := hM1 u hu ζ; gcongr
        _ = 2 * M1 * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 + 1 / 2 - ((k + 1 : ℕ) : ℝ) / 2) := by ring
        _ ≤ 2 * M1 * (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left he1 (by positivity)
    have hb2 : |s| ^ 2 * ‖iteratedFDeriv ℝ (k + 1) g2 ζ‖ ≤
        M2 * (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) := by
      calc |s| ^ 2 * ‖iteratedFDeriv ℝ (k + 1) g2 ζ‖
          ≤ 1 * (M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - ((k + 1 : ℕ) : ℝ) / 2)) := by
            have := hM2 u hu ζ; gcongr
        _ = M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - ((k + 1 : ℕ) : ℝ) / 2) := one_mul _
        _ ≤ M2 * (1 + ‖ζ‖ ^ 2) ^ (-((k + 1 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left he2 hM20
    linarith

/-- Uniform `ζ`-derivative bounds of order `-1 / 4` (in `1 + ‖ζ‖²`) for the `s`-derivative
`∂_s friedrichsRatio u s ζ`. -/
theorem exists_iteratedFDeriv_friedrichsRatio_deriv_s_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (fun y ↦
          2 * (⟪y, u⟫ * (1 + ‖y‖ ^ 2) ^ (-3 / 4 : ℝ)) +
            2 * s * (‖u‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ))) ζ‖ ≤
          M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) := by
  obtain ⟨M1, hM10, hM1⟩ := exists_iteratedFDeriv_inner_bracket_le (n := n) (-3 / 4 : ℝ) k
  obtain ⟨M2, hM20, hM2⟩ := exists_iteratedFDeriv_norm_sq_bracket_le (n := n) (-1 / 2 : ℝ) k
  refine ⟨2 * M1 + 2 * M2, by positivity, fun u s hu hs ζ ↦ ?_⟩
  let g1 : CoordinateSpace n → ℝ := fun y ↦ ⟪y, u⟫ * (1 + ‖y‖ ^ 2) ^ (-3 / 4 : ℝ)
  let g2 : CoordinateSpace n → ℝ := fun y ↦ ‖u‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ)
  have hg1 : ContDiff ℝ ∞ g1 :=
    (contDiff_id.inner ℝ contDiff_const).mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun y ↦ (one_add_norm_sq_pos' y).ne')
  have hg2 : ContDiff ℝ ∞ g2 :=
    contDiff_const.mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun y ↦ (one_add_norm_sq_pos' y).ne')
  have hg1s : ContDiffAt ℝ k ((2 : ℝ) • g1) ζ := (hg1.const_smul (2 : ℝ)).contDiffAt.of_le (by simp)
  have hg2s : ContDiffAt ℝ k ((2 * s) • g2) ζ := (hg2.const_smul (2 * s)).contDiffAt.of_le (by simp)
  change ‖iteratedFDeriv ℝ k ((2 : ℝ) • g1 + (2 * s) • g2) ζ‖ ≤ _
  rw [iteratedFDeriv_add_apply hg1s hg2s,
    iteratedFDeriv_const_smul_apply (hg1.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply (hg2.contDiffAt.of_le (by simp))]
  have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
  have he2 : (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2) ≤ (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]
  have hb1 : 2 * ‖iteratedFDeriv ℝ k g1 ζ‖ ≤ 2 * M1 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) := by
    have h := hM1 u hu ζ
    have heq : (-3 / 4 : ℝ) + 1 / 2 - (k : ℝ) / 2 = -1 / 4 - (k : ℝ) / 2 := by ring
    rw [heq] at h
    dsimp only [g1]
    nlinarith
  have hb2 : 2 * |s| * ‖iteratedFDeriv ℝ k g2 ζ‖ ≤
      2 * M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) := by
    calc 2 * |s| * ‖iteratedFDeriv ℝ k g2 ζ‖
        ≤ 2 * 1 * (M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2)) := by
          have := hM2 u hu ζ; gcongr
      _ = 2 * M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2) := by ring
      _ ≤ 2 * M2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left he2 (by positivity)
  linarith

/-- Uniform `ζ`-derivative bounds of order `-1 / 2` (in `1 + ‖ζ‖²`) for the second `s`-derivative
`∂_s² friedrichsRatio u s ζ`. -/
theorem exists_iteratedFDeriv_friedrichsRatio_deriv2_s_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n), ‖u‖ ≤ 1 / 4 → ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun y ↦ 2 * (‖u‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ))) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2) := by
  obtain ⟨M2, hM20, hM2⟩ := exists_iteratedFDeriv_norm_sq_bracket_le (n := n) (-1 / 2 : ℝ) k
  refine ⟨2 * M2, by positivity, fun u hu ζ ↦ ?_⟩
  let g2 : CoordinateSpace n → ℝ := fun y ↦ ‖u‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ)
  have hg2 : ContDiff ℝ ∞ g2 :=
    contDiff_const.mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
        fun y ↦ (one_add_norm_sq_pos' y).ne')
  change ‖iteratedFDeriv ℝ k ((2 : ℝ) • g2) ζ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hg2.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM2 u hu ζ) zero_le_two

end FriedrichsGeometry

section FriedrichsSlice

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The `η`-slice `K_η(x, ζ)` of the Friedrichs symmetrization symbol associated to `a`. -/
def friedrichsSlice (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
      friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
    ∫ w : CoordinateSpace n,
      (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ • friedrichsKernel n w) •
        a (p.1 - (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • w, η)

/-- Definitional unfolding of `friedrichsSlice`. -/
theorem friedrichsSlice_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (η : CoordinateSpace n) (p : CoordinateSpace n × CoordinateSpace n) :
    friedrichsSlice a η p =
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) •
        ∫ w : CoordinateSpace n,
          (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2), w⟫ • friedrichsKernel n w) •
            a (p.1 - (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • w, η) := by
  rfl

/-- The Friedrichs symmetrization symbol `p_F(x, ζ) := ∫ η, K_η(x, ζ)` (in Mathlib's `ζ`-frequency
variable). -/
def friedrichsSymbol (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ∫ η : CoordinateSpace n, friedrichsSlice a η p

/-- Definitional unfolding of `friedrichsSymbol`. -/
theorem friedrichsSymbol_def (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (p : CoordinateSpace n × CoordinateSpace n) :
    friedrichsSymbol a p = ∫ η : CoordinateSpace n, friedrichsSlice a η p := by
  rfl

/-- Any function `η ↦ χ((1 + ‖η‖²) ^ (-1/4) • (η - ζ))` with `χ` vanishing on `{‖θ‖ ≥ 1 / 8}`
vanishes whenever `(1 / 4) (1 + ‖ζ‖²) ^ (1 / 4) < ‖η - ζ‖`. -/
theorem eq_zero_of_lt_quarter_bracket {χ : CoordinateSpace n → ℝ}
    (hχ : ∀ θ, (1 / 8 : ℝ) ≤ ‖θ‖ → χ θ = 0) {η ζ : CoordinateSpace n}
    (h : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖η - ζ‖) :
    χ ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)) = 0 := by
  refine hχ _ ?_
  by_contra hlt
  have hlt' : ‖(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)‖ < 1 / 8 := not_le.1 hlt
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hlt'
  have hmul : (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add (one_add_norm_sq_pos' η)]; norm_num
  have hle : ‖η - ζ‖ ≤ (1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) := by
    have h1 : (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) * ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) * ‖η - ζ‖) ≤
        (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) * (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlt'.le (by positivity)
    rw [← mul_assoc, hmul, one_mul, mul_comm] at h1
    exact h1
  linarith [norm_sub_le_quarter_of_norm_sub_le hle]

/-- `friedrichsSlice a η (x, ζ)` vanishes outside `closedBall ζ ((1 / 4) (1 + ‖ζ‖²) ^ (1 / 4))`. -/
theorem friedrichsSlice_eq_zero_of_lt_norm
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) {η x ζ : CoordinateSpace n}
    (h : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖η - ζ‖) :
    friedrichsSlice a η (x, ζ) = 0 := by
  rw [friedrichsSlice_def,
    eq_zero_of_lt_quarter_bracket (fun _ hθ ↦ friedrichsMollifier_eq_zero_of_le_norm n hθ) h,
    mul_zero, zero_smul]

/-- Pointwise growth bound on `friedrichsSlice a η (x, ζ)` for `a ∈ S¹_{1,0}`. -/
theorem exists_norm_friedrichsSlice_le
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η x ζ : CoordinateSpace n,
      ‖friedrichsSlice a η (x, ζ)‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨Ca, hCa0, hCa⟩ := (isUniformSymbol_iff.1 ha).2 [] []
  let Mφ : ℝ := SchwartzMap.seminorm ℝ 0 0 (friedrichsMollifier n)
  let Iψ : ℝ := ∫ w : CoordinateSpace n, ‖friedrichsKernel n w‖
  have hMφ0 : 0 ≤ Mφ := apply_nonneg _ _
  have hIψ0 : 0 ≤ Iψ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨2 * Mφ * Iψ * Ca, by positivity, fun η x ζ ↦ ?_⟩
  by_cases hsupp : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖η - ζ‖
  · rw [friedrichsSlice_eq_zero_of_lt_norm a hsupp, norm_zero]
    positivity
  · have hφ_zero_or : (1 / 8 : ℝ) ≤ ‖(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)‖ ∨
        ‖η - ζ‖ ≤ (1 / 8 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) := by
      by_cases h1 : (1 / 8 : ℝ) ≤ ‖(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ)‖
      · exact Or.inl h1
      · refine Or.inr ?_
        have hlt := not_le.1 h1
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hlt
        have hmul : (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ) * (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add (one_add_norm_sq_pos' η)]; norm_num
        have h2 := mul_le_mul_of_nonneg_left hlt.le
          (by positivity : 0 ≤ (1 + ‖η‖ ^ 2) ^ (1 / 4 : ℝ))
        rw [← mul_assoc, hmul, one_mul, mul_comm] at h2
        exact h2
    rcases hφ_zero_or with hge | hle
    · rw [friedrichsSlice_def, friedrichsMollifier_eq_zero_of_le_norm n hge, mul_zero, zero_smul,
        norm_zero]
      positivity
    · have hbr := one_add_norm_sq_le_two_mul_of_norm_sub_le hle
      have hbr_sqrt : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
        calc (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)
            ≤ (2 * (1 + ‖ζ‖ ^ 2)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hbr (by norm_num)
          _ = 2 ^ (1 / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      have hpow_le : (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖η‖] : (1 : ℝ) ≤ _)
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) / 4 ≤ 0)
      have hφ_le : ‖friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ))‖ ≤ Mφ :=
        (friedrichsMollifier n).norm_le_seminorm ℝ _
      have hint : ‖∫ w : CoordinateSpace n,
            (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ), w⟫ • friedrichsKernel n w) •
              a (x - (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • w, η)‖ ≤
          Iψ * (Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_mul_const]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((friedrichsKernel n).integrable.norm.mul_const _) (.of_forall fun w ↦ ?_)
        dsimp only
        rw [norm_smul, Circle.norm_smul]
        have ha_w := hCa (x - (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • w) η
        simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero,
          sub_zero] at ha_w
        exact mul_le_mul_of_nonneg_left ha_w (norm_nonneg _)
      rw [friedrichsSlice_def, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4))]
      rw [← Real.norm_eq_abs]
      calc (1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
              ‖friedrichsMollifier n ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ))‖ *
              ‖∫ w : CoordinateSpace n,
                (𝐞 ⟪(1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ), w⟫ • friedrichsKernel n w) •
                  a (x - (1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • w, η)‖
          ≤ 1 * Mφ * (Iψ * (Ca * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ))) := by gcongr
        _ ≤ 1 * Mφ * (Iψ * (Ca * (2 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ)))) := by gcongr
        _ = 2 * Mφ * Iψ * Ca * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by ring

/-- Change of variables `η = ζ + (1 + ‖ζ‖²) ^ (1 / 4) • u` for Friedrichs-type integrals,
restricting the domain to `closedBall 0 (1 / 4)`. -/
theorem integral_friedrichsCov {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {χ : CoordinateSpace n → ℝ} (hχ : ∀ θ, (1 / 8 : ℝ) ≤ ‖θ‖ → χ θ = 0)
    (F : CoordinateSpace n → A) (ζ : CoordinateSpace n) :
    ∫ η : CoordinateSpace n,
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          χ ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ))) • F η =
      ∫ u in Metric.closedBall (0 : CoordinateSpace n) (1 / 4),
        (friedrichsRatio u 1 ζ ^ (-(n : ℝ) / 4) *
          χ (friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u)) • F (friedrichsShift u 1 ζ) := by
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := one_add_norm_sq_pos' ζ
  set R : ℝ := (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)
  have hR : 0 < R := by positivity
  have hRn : R ^ Module.finrank ℝ (CoordinateSpace n) = (1 + ‖ζ‖ ^ 2) ^ ((n : ℝ) / 4) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast R n, ← Real.rpow_mul hpos.le]
    congr 1; ring
  have hcov1 : ∫ η : CoordinateSpace n,
      ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
        χ ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - ζ))) • F η =
      ∫ v : CoordinateSpace n,
        ((1 + ‖ζ + v‖ ^ 2) ^ (-(n : ℝ) / 4) *
          χ ((1 + ‖ζ + v‖ ^ 2) ^ (-1 / 4 : ℝ) • v)) • F (ζ + v) := by
    rw [← MeasureTheory.integral_add_left_eq_self _ ζ]
    simp only [add_sub_cancel_left]
  have hcov2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (CoordinateSpace n)))
    (fun v ↦ ((1 + ‖ζ + v‖ ^ 2) ^ (-(n : ℝ) / 4) *
      χ ((1 + ‖ζ + v‖ ^ 2) ^ (-1 / 4 : ℝ) • v)) • F (ζ + v)) R (hR := hR.le)
  have hRn_ne : R ^ Module.finrank ℝ (CoordinateSpace n) ≠ 0 := pow_ne_zero _ hR.ne'
  have hstep : ∫ v : CoordinateSpace n,
      ((1 + ‖ζ + v‖ ^ 2) ^ (-(n : ℝ) / 4) *
        χ ((1 + ‖ζ + v‖ ^ 2) ^ (-1 / 4 : ℝ) • v)) • F (ζ + v) =
      ∫ u : CoordinateSpace n,
        (friedrichsRatio u 1 ζ ^ (-(n : ℝ) / 4) *
          χ (friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u)) • F (friedrichsShift u 1 ζ) := by
    have hsm := congrArg (R ^ Module.finrank ℝ (CoordinateSpace n) • ·) hcov2
    rw [smul_smul, mul_inv_cancel₀ hRn_ne, one_smul] at hsm
    rw [← hsm, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hRn, smul_smul]
    have hsh : ζ + R • u = friedrichsShift u 1 ζ := by simp [friedrichsShift_def, R]
    rw [hsh]
    have hD_pos : 0 < 1 + ‖friedrichsShift u 1 ζ‖ ^ 2 := one_add_norm_sq_pos' _
    have hratio_pow : (1 + ‖ζ‖ ^ 2) ^ ((n : ℝ) / 4) *
        (1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-(n : ℝ) / 4) =
        friedrichsRatio u 1 ζ ^ (-(n : ℝ) / 4) := by
      rw [friedrichsRatio_def, Real.div_rpow hD_pos.le hpos.le,
        div_eq_mul_inv ((1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-(n : ℝ) / 4)),
        ← Real.rpow_neg hpos.le, mul_comm]
      congr 2; ring
    have harg : (1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ) • (R • u) =
        friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u := by
      rw [smul_smul, friedrichsRatio_def, Real.div_rpow hD_pos.le hpos.le,
        div_eq_mul_inv ((1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ)),
        ← Real.rpow_neg hpos.le]
      simp only [show -(-1 / 4 : ℝ) = 1 / 4 by norm_num, R]
    rw [← mul_assoc, hratio_pow, harg]
  rw [hcov1, hstep]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).symm
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
  have hlt : (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) < ‖friedrichsShift u 1 ζ - ζ‖ := by
    rw [friedrichsShift_def, one_mul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_comm (1 / 4 : ℝ)]
    exact mul_lt_mul_of_pos_left hu (by positivity)
  have harg : friedrichsRatio u 1 ζ ^ (-1 / 4 : ℝ) • u =
      (1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ) • (friedrichsShift u 1 ζ - ζ) := by
    have hD_pos : 0 < 1 + ‖friedrichsShift u 1 ζ‖ ^ 2 := one_add_norm_sq_pos' _
    have hsub : friedrichsShift u 1 ζ - ζ = (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) • u := by
      simp [friedrichsShift_def]
    rw [hsub, smul_smul, friedrichsRatio_def, Real.div_rpow hD_pos.le hpos.le,
      div_eq_mul_inv ((1 + ‖friedrichsShift u 1 ζ‖ ^ 2) ^ (-1 / 4 : ℝ)),
      ← Real.rpow_neg hpos.le]
    simp only [show -(-1 / 4 : ℝ) = 1 / 4 by norm_num]
  rw [harg, eq_zero_of_lt_quarter_bracket hχ hlt, mul_zero, zero_smul]

/-- **Template `S⁰_{0,0}` lemma for Friedrichs averages**: for any smooth real cutoff `χ`
vanishing for `‖θ‖ ≥ 1 / 8` and any `b ∈ S⁰_{1,0}`, the Friedrichs average
`p ↦ ∫ η, (1 + ‖η‖²) ^ (-n/4) χ((1 + ‖η‖²) ^ (-1/4) • (η - p.2)) • b(p.1, η)` lies in
`S⁰_{0,0}`. -/
theorem isUniformSymbol_zero_zero_zero_friedrichsAvg [CompleteSpace W]
    {χ : CoordinateSpace n → ℝ} (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_supp : ∀ θ, (1 / 8 : ℝ) ≤ ‖θ‖ → χ θ = 0)
    {b : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hb : IsUniformSymbol 0 1 0 b) :
    IsUniformSymbol 0 0 0 (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∫ η : CoordinateSpace n,
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          χ ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) • b (p.1, η)) := by
  obtain ⟨hb_smooth, hb_bound⟩ := isUniformSymbol_iff.1 hb
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∫ η : CoordinateSpace n,
        ((1 + ‖η‖ ^ 2) ^ (-(n : ℝ) / 4) *
          χ ((1 + ‖η‖ ^ 2) ^ (-1 / 4 : ℝ) • (η - p.2))) • b (p.1, η)) =
      fun p ↦ ∫ u in Metric.closedBall (0 : CoordinateSpace n) (1 / 4),
        (friedrichsRatio u 1 p.2 ^ (-(n : ℝ) / 4) *
          χ (friedrichsRatio u 1 p.2 ^ (-1 / 4 : ℝ) • u)) •
            b (p.1, friedrichsShift u 1 p.2) := by
    ext1 p; exact integral_friedrichsCov hχ_supp (fun η ↦ b (p.1, η)) p.2
  rw [heq]
  let S : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let U : Set (CoordinateSpace n) := Metric.ball (0 : CoordinateSpace n) (1 / 3)
  let G : CoordinateSpace n × ℝ → ℝ := fun q ↦
    q.2 ^ (-(n : ℝ) / 4) * χ (q.2 ^ (-1 / 4 : ℝ) • q.1)
  have hG : ContDiffOn ℝ ∞ G (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have hp1 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-(n : ℝ) / 4))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      (contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne')
    have hp2 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-1 / 4 : ℝ))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      (contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne')
    exact hp1.mul (hχ_smooth.comp_contDiffOn (hp2.smul contDiffOn_fst))
  let F : CoordinateSpace n → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
    fun u p ↦ G (u, friedrichsRatio u 1 p.2) • b (p.1, friedrichsShift u 1 p.2)
  have hF_smooth : ∀ u ∈ U, ContDiff ℝ ∞ (F u) := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 3 := by
      rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
    have hpair : ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦ (u, friedrichsRatio u 1 ζ)) :=
      contDiff_const.prodMk (contDiff_friedrichsRatio u 1)
    have hG_u : ContDiff ℝ ∞ (fun ζ : CoordinateSpace n ↦ G (u, friedrichsRatio u 1 ζ)) :=
      hG.comp_contDiff hpair fun ζ ↦ ⟨trivial, Set.mem_Ioi.2 (by
        linarith [friedrichsRatio_ge_sixth hu' (by norm_num : |(1 : ℝ)| ≤ 5 / 4) ζ])⟩
    exact (hG_u.comp contDiff_snd).smul
      (hb_smooth.comp (contDiff_fst.prodMk ((contDiff_friedrichsShift u 1).comp contDiff_snd)))
  have hF_joint : ContDiffOn ℝ ∞
      (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        F q.1 q.2) (U ×ˢ Set.univ) := by
    have hbr : ContDiff ℝ ∞ (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        (1 + ‖q.2.2‖ ^ 2) ^ (1 / 4 : ℝ)) :=
      ((contDiff_const.add
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))).rpow_const_of_ne
        fun q ↦ (one_add_norm_sq_pos' q.2.2).ne')
    have hsh : ContDiff ℝ ∞ (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        friedrichsShift q.1 1 q.2.2) := by
      simp only [friedrichsShift_def, one_mul]
      exact (contDiff_snd.comp contDiff_snd).add (hbr.smul contDiff_fst)
    have hD : ContDiff ℝ ∞ (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
        friedrichsRatio q.1 1 q.2.2) := by
      simp only [friedrichsRatio_def]
      exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp hsh)).div
        (contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)))
        (fun q ↦ (one_add_norm_sq_pos' q.2.2).ne')
    have hG_on : ContDiffOn ℝ ∞
        (fun q : CoordinateSpace n × (CoordinateSpace n × CoordinateSpace n) ↦
          G (q.1, friedrichsRatio q.1 1 q.2.2)) (U ×ˢ Set.univ) :=
      hG.comp (contDiff_fst.prodMk hD).contDiffOn fun q hq ↦ ⟨trivial, Set.mem_Ioi.2 (by
        have hu' : ‖q.1‖ ≤ 1 / 3 := by
          have := hq.1; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
        linarith [friedrichsRatio_ge_sixth hu' (by norm_num : |(1 : ℝ)| ≤ 5 / 4) q.2.2])⟩
    exact hG_on.smul (hb_smooth.comp ((contDiff_fst.comp contDiff_snd).prodMk hsh)).contDiffOn
  have hSU : S ⊆ U := Metric.closedBall_subset_ball (by norm_num)
  have hG_deriv : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : S, ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (fun y ↦ G (u.1, friedrichsRatio u.1 1 y)) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) := by
    intro i
    refine exists_iteratedFDeriv_comp_bound_of_order_zero
      (U := Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (K := S ×ˢ Set.Icc (1 / 2 : ℝ) 2)
      (isOpen_univ.prod isOpen_Ioi)
      ((isCompact_closedBall _ _).prod isCompact_Icc)
      (fun q hq ↦ ⟨trivial, Set.mem_Ioi.2 (by linarith [hq.2.1])⟩)
      hG
      (f := fun (u : S) ζ ↦ (u.1, friedrichsRatio u.1 1 ζ))
      (fun u ↦ contDiff_const.prodMk (contDiff_friedrichsRatio u.1 1))
      (fun u ζ ↦ by
        have hu : ‖u.1‖ ≤ 1 / 4 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2
        exact ⟨u.2, friedrichsRatio_bounds hu (by norm_num) ζ⟩)
      (fun j hj ↦ by
        obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsRatio_le (n := n) j
        refine ⟨M, hM0, fun u ζ ↦ ?_⟩
        have hu : ‖u.1‖ ≤ 1 / 4 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2
        have hpair : (fun y : CoordinateSpace n ↦ (u.1, friedrichsRatio u.1 1 y)) =
            (fun _ ↦ (u.1, (0 : ℝ))) +
              (ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ ∘ friedrichsRatio u.1 1) := by
          ext y <;> simp
        have hc_at : ContDiffAt ℝ j (fun _ : CoordinateSpace n ↦ (u.1, (0 : ℝ))) ζ :=
          contDiff_const.contDiffAt
        have hr_at : ContDiffAt ℝ j
            (ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ ∘ friedrichsRatio u.1 1) ζ :=
          ((ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ).contDiff.comp
            ((contDiff_friedrichsRatio u.1 1).of_le (by simp))).contDiffAt
        rw [hpair, iteratedFDeriv_add_apply hc_at hr_at,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj), Pi.zero_apply, zero_add]
        refine ((ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ).norm_iteratedFDeriv_comp_left
          (contDiff_friedrichsRatio u.1 1).contDiffAt (by simp)).trans ?_
        have hinr : ‖ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
        calc ‖ContinuousLinearMap.inr ℝ (CoordinateSpace n) ℝ‖ *
                ‖iteratedFDeriv ℝ j (friedrichsRatio u.1 1) ζ‖
            ≤ 1 * (M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2)) :=
              mul_le_mul hinr (hM u.1 1 hu (by norm_num) ζ) (norm_nonneg _) zero_le_one
          _ = M * (1 + ‖ζ‖ ^ 2) ^ (-(j : ℝ) / 2) := one_mul _)
      i
  choose Mg hMg0 hMg using hG_deriv
  have hb_comp : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : S, ∀ x ζ : CoordinateSpace n,
      ‖mixedDeriv α β (fun q ↦ b (q.1, friedrichsShift u.1 1 q.2)) x ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ ((0 - (β.length : ℝ)) / 2) := by
    intro α β
    refine exists_mixedDeriv_comp_eta (S := S) (η := fun u ↦ friedrichsShift u.1 1)
      (fun u ↦ contDiff_friedrichsShift u.1 1)
      (fun u ζ ↦ by
        have hu : ‖u.1‖ ≤ 1 / 4 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2
        have hlo := (friedrichsRatio_bounds (s := 1) hu (by norm_num) ζ).1
        rw [friedrichsRatio_def, le_div_iff₀ (one_add_norm_sq_pos' ζ)] at hlo
        exact hlo)
      (fun u ζ ↦ by
        have hu : ‖u.1‖ ≤ 1 / 4 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2
        have hhi := (friedrichsRatio_bounds (s := 1) hu (by norm_num) ζ).2
        rw [friedrichsRatio_def, div_le_iff₀ (one_add_norm_sq_pos' ζ)] at hhi
        exact hhi)
      (fun j _ ↦ by
        obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsShift_le (n := n) j
        exact ⟨M, hM0, fun u ζ ↦ hM u.1 1
          (by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2) (by norm_num) ζ⟩)
      β.length α β rfl 0 b hb_smooth (fun α' β' ↦ by
        obtain ⟨C, hC0, hC⟩ := hb_bound α' β'
        exact ⟨C, hC0, fun x ξ ↦ by simpa using hC x ξ⟩)
  choose Cb hCb0 hCb using hb_comp
  have hmix_all : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ x ζ : CoordinateSpace n,
      ‖mixedDeriv α β (F u) x ζ‖ ≤ C := by
    intro α β
    refine ⟨∑ i ∈ Finset.range (β.length + 1),
        (β.length.choose i : ℝ) * Mg i * ∑ w : Fin (β.length - i) → Fin n, Cb α (List.ofFn w),
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMg0 i))
        (Finset.sum_nonneg fun w _ ↦ hCb0 α (List.ofFn w)),
      fun u hu x ζ ↦ ?_⟩
    have huU : u ∈ U := hSU hu
    have hu' : ‖u‖ ≤ 1 / 3 := by rw [Metric.mem_ball, dist_zero_right] at huU; exact huU.le
    have hGu_sm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ G (u, friedrichsRatio u 1 y)) :=
      hG.comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u 1)) fun y ↦
        ⟨trivial, Set.mem_Ioi.2 (by
          linarith [friedrichsRatio_ge_sixth hu' (by norm_num : |(1 : ℝ)| ≤ 5 / 4) y])⟩
    have hbu_sm : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        b (q.1, friedrichsShift u 1 q.2)) :=
      hb_smooth.comp (contDiff_fst.prodMk ((contDiff_friedrichsShift u 1).comp contDiff_snd))
    refine (norm_mixedDeriv_comp_snd_smul_le hGu_sm hbu_sm α β x ζ).trans ?_
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ β.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have hMg_i : ‖iteratedFDeriv ℝ i (fun y ↦ G (u, friedrichsRatio u 1 y)) ζ‖ ≤ Mg i := by
      refine (hMg i ⟨u, hu⟩ ζ).trans ?_
      have hrp : (1 + ‖ζ‖ ^ 2) ^ (-(i : ℝ) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1
          (by linarith [Nat.cast_nonneg (α := ℝ) i] : -(i : ℝ) / 2 ≤ 0)
      exact mul_le_of_le_one_right (hMg0 i) hrp
    have hCb_sum : ∑ w : Fin (β.length - i) → Fin n,
          ‖mixedDeriv α (List.ofFn w) (fun q ↦ b (q.1, friedrichsShift u 1 q.2)) x ζ‖ ≤
        ∑ w : Fin (β.length - i) → Fin n, Cb α (List.ofFn w) := by
      refine Finset.sum_le_sum fun w _ ↦ (hCb α (List.ofFn w) ⟨u, hu⟩ x ζ).trans ?_
      have hrp : (1 + ‖ζ‖ ^ 2) ^ ((0 - ((List.ofFn w).length : ℝ)) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1
          (by linarith [Nat.cast_nonneg (α := ℝ) (List.ofFn w).length] :
            (0 - ((List.ofFn w).length : ℝ)) / 2 ≤ 0)
      exact mul_le_of_le_one_right (hCb0 α (List.ofFn w)) hrp
    have hMg0i : 0 ≤ Mg i := hMg0 i
    gcongr
  choose Cmix hCmix0 hCmix using hmix_all
  let bound : ℕ → CoordinateSpace n → ℝ := fun k _ ↦
    ∑ r : Fin k → Fin n ⊕ Fin n,
      Cmix ((List.ofFn r).filterMap Sum.getLeft?) ((List.ofFn r).filterMap Sum.getRight?)
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hvol_fin : volume S < ⊤ := measure_closedBall_lt_top
  refine isUniformSymbol_zero_zero_zero_integral (μ := volume.restrict S) (u := F)
    (bound := bound)
    ((ae_restrict_mem hS_meas).mono fun u hu ↦ hF_smooth u (hSU hu))
    (fun k p ↦ ((continuousOn_iteratedFDeriv_prod_right_of_isOpen (isOpen_ball) hF_joint k p).mono
      hSU).aestronglyMeasurable hS_meas)
    (fun k ↦ integrableOn_const (hs := hvol_fin.ne))
    (fun α β ↦ (ae_restrict_mem hS_meas).mono fun u hu x ζ ↦ ?_)
  refine (hCmix α β u hu x ζ).trans ?_
  let l : List (Fin n ⊕ Fin n) := α.map Sum.inl ++ β.map Sum.inr
  have hl_len : l.length = α.length + β.length := by simp [l]
  let r : Fin (α.length + β.length) → Fin n ⊕ Fin n := fun i ↦ l.get (i.cast hl_len.symm)
  have hofFn : List.ofFn r = l := by
    refine List.ext_get (by simp [hl_len]) fun i hi1 hi2 ↦ ?_
    simp [r]
  have hL : (List.ofFn r).filterMap Sum.getLeft? = α := by
    rw [hofFn]; simp [l, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hR : (List.ofFn r).filterMap Sum.getRight? = β := by
    rw [hofFn]; simp [l, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hmem : r ∈ (Finset.univ : Finset (Fin (α.length + β.length) → Fin n ⊕ Fin n)) :=
    Finset.mem_univ r
  have hle := Finset.single_le_sum (f := fun r' : Fin (α.length + β.length) → Fin n ⊕ Fin n ↦
    Cmix ((List.ofFn r').filterMap Sum.getLeft?) ((List.ofFn r').filterMap Sum.getRight?))
    (fun _ _ ↦ hCmix0 _ _) hmem
  simpa only [bound, hL, hR] using hle

end FriedrichsSlice

end TauCeti.Symbol
