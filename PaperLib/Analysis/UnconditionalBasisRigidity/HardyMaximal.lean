module

public import PaperLib.Analysis.UnconditionalBasisRigidity.WaveletDecay
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MeanInequalities

/-!
# Vector-Valued Subharmonicity, Green Polar Identity, and $g_\lambda^*$ Maximal Bounds

This module proves the 1D Hilbert-valued analytic Hardy space inequalities needed for the
wavelet analysis bound and radial monotonicity:
1. Euclidean norm `vecNorm` on `Fin M → ℂ` and the pointwise Laplacian lower bound
   `Δ ((vecNorm (F z)^2 + ε)^(q/2)) ≥ q^2 (vecNorm (F z)^2 + ε)^(q/2 - 1) vecNorm (F' z)^2`.
2. Subharmonicity, Poisson majorization on the unit disk, radial $L^q$ monotonicity, and interior
   point-evaluation bounds for entire vector-valued functions (`0 < q ≤ 2`).
3. Streamlined Green polar identity on the unit disk via 1D FTC on
   `H r = (1 - r^2) r Φ'(r) + 2 r^2 Φ(r)`.
-/

@[expose] public section

namespace HardyMaximal

open Complex Real Finset MeasureTheory Metric Filter Topology TauCeti SmoothRamp PolydiscHardy
open scoped Laplacian

/-! ### Section 1: Euclidean norm `vecNorm`, unit circle map, and Laplacian lower bound -/

/-- Euclidean $\ell^2$ norm on `Fin M → ℂ`. -/
noncomputable def vecNorm {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2)

@[simp] theorem vecNorm_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

@[simp] theorem vecNorm_sq {M : ℕ} (v : Fin M → ℂ) :
    vecNorm v ^ 2 = ∑ m : Fin M, ‖v m‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem vecNorm_zero (M : ℕ) : vecNorm (0 : Fin M → ℂ) = 0 := by
  simp [vecNorm]

@[simp] theorem vecNorm_smul {M : ℕ} (c : ℂ) (v : Fin M → ℂ) :
    vecNorm (c • v) = ‖c‖ * vecNorm v := by
  unfold vecNorm
  have h : (∑ m : Fin M, ‖c * v m‖ ^ 2) = ‖c‖ ^ 2 * ∑ m : Fin M, ‖v m‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_; rw [norm_mul, mul_pow]
  simp only [Pi.smul_apply, smul_eq_mul, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem norm_apply_le_vecNorm {M : ℕ} (v : Fin M → ℂ) (m : Fin M) :
    ‖v m‖ ≤ vecNorm v := by
  have h1 : ‖v m‖ ^ 2 ≤ ∑ k : Fin M, ‖v k‖ ^ 2 :=
    single_le_sum (f := fun k : Fin M ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ m)
  rw [← Real.sqrt_sq (norm_nonneg (v m))]
  exact Real.sqrt_le_sqrt h1

theorem sum_norm_mul_le_vecNorm {M : ℕ} (u v : Fin M → ℂ) :
    ∑ m : Fin M, ‖u m‖ * ‖v m‖ ≤ vecNorm u * vecNorm v := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin M))
    (fun m ↦ ‖u m‖) (fun m ↦ ‖v m‖)
  simpa [vecNorm] using hcs

theorem vecNorm_add_le {M : ℕ} (u v : Fin M → ℂ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, add_sq, vecNorm_sq, vecNorm_sq]
    have hpt : ∀ m : Fin M, ‖u m + v m‖ ^ 2 ≤ ‖u m‖ ^ 2 + 2 * (‖u m‖ * ‖v m‖) + ‖v m‖ ^ 2 := by
      intro m
      have h1 : ‖u m + v m‖ ≤ ‖u m‖ + ‖v m‖ := norm_add_le _ _
      nlinarith [norm_nonneg (u m + v m), norm_nonneg (u m), norm_nonneg (v m)]
    calc ∑ m : Fin M, ‖u m + v m‖ ^ 2
        ≤ ∑ m : Fin M, (‖u m‖ ^ 2 + 2 * (‖u m‖ * ‖v m‖) + ‖v m‖ ^ 2) :=
          sum_le_sum fun m _ ↦ hpt m
      _ = (∑ m : Fin M, ‖u m‖ ^ 2) + 2 * (∑ m : Fin M, ‖u m‖ * ‖v m‖) +
            ∑ m : Fin M, ‖v m‖ ^ 2 := by
          simp only [sum_add_distrib, ← mul_sum]
      _ ≤ (∑ m : Fin M, ‖u m‖ ^ 2) + 2 * (vecNorm u * vecNorm v) +
            ∑ m : Fin M, ‖v m‖ ^ 2 := by
          linarith [sum_norm_mul_le_vecNorm u v]
      _ = _ := by ring
  nlinarith [vecNorm_nonneg (u + v), vecNorm_nonneg u, vecNorm_nonneg v]

theorem vecNorm_sum_le {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → Fin M → ℂ) :
    vecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (vecNorm_add_le _ _).trans (add_le_add_right ih _)

theorem continuous_vecNorm {M : ℕ} {X : Type*} [TopologicalSpace X] {F : X → Fin M → ℂ}
    (hF : ∀ m, Continuous fun x ↦ F x m) : Continuous fun x ↦ vecNorm (F x) := by
  unfold vecNorm
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ ↦ ?_)
  exact ((hF m).norm).pow 2

/-- Minkowski integral inequality for `vecNorm` on `[a, b]` (`a ≤ b`). -/
theorem vecNorm_integral_le {M : ℕ} {a b : ℝ} (hab : a ≤ b) {F : ℝ → Fin M → ℂ}
    (hF : ∀ m, Continuous fun θ ↦ F θ m) :
    vecNorm (fun m ↦ ∫ θ in a..b, F θ m) ≤ ∫ θ in a..b, vecNorm (F θ) := by
  set I : Fin M → ℂ := fun m ↦ ∫ θ in a..b, F θ m
  rcases (vecNorm_nonneg I).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact intervalIntegral.integral_nonneg hab fun θ _ ↦ vecNorm_nonneg _
  have hint : ∀ m, IntervalIntegrable (fun θ ↦ star (I m) * F θ m) volume a b := fun m ↦
    Continuous.intervalIntegrable (by exact continuous_const.mul (hF m)) a b
  have hsq : vecNorm I ^ 2 =
      (∫ θ in a..b, ∑ m : Fin M, star (I m) * F θ m).re := by
    rw [vecNorm_sq, intervalIntegral.integral_finsetSum fun m _ ↦ hint m, Complex.re_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hle : vecNorm I ^ 2 ≤ vecNorm I * ∫ θ in a..b, vecNorm (F θ) := by
    rw [hsq]
    have hre : (∫ θ in a..b, ∑ m : Fin M, star (I m) * F θ m).re ≤
        ‖∫ θ in a..b, ∑ m : Fin M, star (I m) * F θ m‖ :=
      (Complex.abs_re_le_norm _).trans' (le_abs_self _)
    have hnorm : ‖∫ θ in a..b, ∑ m : Fin M, star (I m) * F θ m‖ ≤
        ∫ θ in a..b, ‖∑ m : Fin M, star (I m) * F θ m‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hpt : ∫ θ in a..b, ‖∑ m : Fin M, star (I m) * F θ m‖ ≤
        ∫ θ in a..b, vecNorm I * vecNorm (F θ) := by
      refine intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable
          ((continuous_finsetSum _ fun m _ ↦ continuous_const.mul (hF m)).norm) a b)
        (Continuous.intervalIntegrable
          (continuous_const.mul (continuous_vecNorm hF)) a b) fun θ _ ↦ ?_
      calc ‖∑ m : Fin M, star (I m) * F θ m‖
          ≤ ∑ m : Fin M, ‖star (I m) * F θ m‖ := norm_sum_le _ _
        _ = ∑ m : Fin M, ‖I m‖ * ‖F θ m‖ := by
            refine sum_congr rfl fun m _ ↦ ?_; rw [norm_mul, norm_star]
        _ ≤ vecNorm I * vecNorm (F θ) := sum_norm_mul_le_vecNorm I (F θ)
    rw [← intervalIntegral.integral_const_mul]
    exact hre.trans (hnorm.trans hpt)
  nlinarith

/-- Continuity of a parametric interval integral `x ↦ ∫ θ in a..b, K (x, θ)` for continuous `K`. -/
theorem continuous_intervalIntegral_of_continuous {a b : ℝ} (hab : a ≤ b)
    {K : ℝ × ℝ → ℝ} (hK : Continuous K) :
    Continuous fun x : ℝ ↦ ∫ θ in a..b, K (x, θ) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcomp : IsCompact (closedBall x₀ 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hK.continuousOn
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ ↦ B) (F := fun x θ ↦ K (x, θ))
    (Filter.Eventually.of_forall fun x ↦
      (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_
    (integrableOn_const (by simp))
    (Filter.Eventually.of_forall fun θ ↦
      (hK.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [closedBall_mem_nhds x₀ zero_lt_one] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hB (x, θ) ⟨hx, Set.Ioc_subset_Icc_self hθ⟩

/-- Unit circle parameterization `θ ↦ exp (2πi θ)`. -/
noncomputable def unitCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (θ : ℂ))

@[simp] theorem norm_unitCircle (θ : ℝ) : ‖unitCircle θ‖ = 1 := by
  unfold unitCircle
  rw [show 2 * π * Complex.I * (θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] theorem unitCircle_zero : unitCircle 0 = 1 := by
  simp [unitCircle]

@[simp] theorem unitCircle_one : unitCircle 1 = 1 := by
  unfold unitCircle
  simpa [mul_comm] using Complex.exp_two_pi_mul_I

theorem unitCircle_add (θ φ : ℝ) :
    unitCircle (θ + φ) = unitCircle θ * unitCircle φ := by
  unfold unitCircle; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem unitCircle_periodic (θ : ℝ) : unitCircle (θ + 1) = unitCircle θ := by
  rw [unitCircle_add, unitCircle_one, mul_one]

theorem continuous_unitCircle : Continuous unitCircle := by
  unfold unitCircle; fun_prop

theorem hasDerivAt_unitCircle (θ : ℝ) :
    HasDerivAt unitCircle (2 * π * Complex.I * unitCircle θ) θ := by
  unfold unitCircle
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 * π * Complex.I) * (t : ℂ))
      (2 * π * Complex.I * 1) θ :=
    (Complex.ofRealCLM.hasDerivAt).const_mul (2 * π * Complex.I)
  simpa [mul_comm, mul_one] using h1.cexp

/-- `circleAverage g 0 1` equals the `[0, 1]` integral along `unitCircle`. -/
theorem circleAverage_eq_intervalIntegral_unit (g : ℂ → ℝ) :
    circleAverage g 0 1 = ∫ θ in (0 : ℝ)..1, g (unitCircle θ) := by
  rw [circleAverage_def, smul_eq_mul]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ g (circleMap 0 1 t)) (a := (0 : ℝ)) (b := 1) h2pi
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; unfold unitCircle circleMap; simp only [zero_add, Complex.ofReal_one, one_mul]
  congr 1; push_cast; ring

/-- First and second real directional derivative along `v : ℂ` for a `C²` function `φ : ℂ → ℝ`. -/
private lemma hasDerivAt_line_of_contDiff {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ φ (z + (t : ℂ) * v)) (fderiv ℝ φ z v) 0 ∧
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (z + (t : ℂ) * v) v)
      (fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * v) (1 * v) 0 :=
      (Complex.ofRealCLM.hasDerivAt).mul_const v
    simpa [one_mul] using h1.const_add z
  have h0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
  have hD1 : HasFDerivAt φ (fderiv ℝ φ z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [h0]; exact (hφ.differentiable (by norm_num) z).hasFDerivAt
  have hD2 : HasFDerivAt (fun w ↦ fderiv ℝ φ w v)
      (fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [h0]
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    exact (hd.clm_apply (differentiableAt_const v)).hasFDerivAt
  exact ⟨by simpa [Function.comp_def] using hD1.comp_hasDerivAt 0 hline,
    by simpa [Function.comp_def] using hD2.comp_hasDerivAt 0 hline⟩

/-- Pointwise directional derivatives of `‖f w‖^2` for an entire function `f : ℂ → ℂ`. -/
private lemma hasDerivAt_norm_sq_line {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ‖f (z + (t : ℂ) * v)‖ ^ 2)
      (2 * (star (f z) * (v * deriv f z)).re) 0 ∧
    HasDerivAt (fun t : ℝ ↦ 2 * (star (f (z + (t : ℂ) * v)) *
        (v * deriv f (z + (t : ℂ) * v))).re)
      (2 * (‖v‖ ^ 2 * ‖deriv f z‖ ^ 2 +
        (star (f z) * (v ^ 2 * deriv (deriv f) z)).re)) 0 := by
  have hf_smooth : ContDiff ℂ 2 f := hf.contDiff.of_le le_top
  have hdf : Differentiable ℂ (deriv f) :=
    (hf_smooth.deriv' (n := 1)).differentiable one_ne_zero
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * v) v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * v) (1 * v) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const v
    simpa [one_mul] using h1.const_add z
  have hf_line : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ f (z + (s : ℂ) * v))
        (v * deriv f (z + (t : ℂ) * v)) t := fun t ↦ by
    have h1 := ((hf (z + (t : ℂ) * v)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t (hline t)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
  have hdf_line : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ deriv f (z + (s : ℂ) * v))
        (v * deriv (deriv f) (z + (t : ℂ) * v)) t := fun t ↦ by
    have h1 := ((hdf (z + (t : ℂ) * v)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t (hline t)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h1
  have hre : ∀ (g : ℝ → ℂ) (g' : ℂ) (t : ℝ),
      HasDerivAt g g' t → HasDerivAt (fun s ↦ (g s).re) g'.re t :=
    fun g g' t hg ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : ∀ (g : ℝ → ℂ) (g' : ℂ) (t : ℝ),
      HasDerivAt g g' t → HasDerivAt (fun s ↦ (g s).im) g'.im t :=
    fun g g' t hg ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hstar_line : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ star (f (z + (s : ℂ) * v)))
        (star (v * deriv f (z + (t : ℂ) * v))) t := fun t ↦ by
    simpa [Function.comp_def, Complex.star_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf_line t))
  constructor
  · have hrew : (fun t : ℝ ↦ ‖f (z + (t : ℂ) * v)‖ ^ 2) =
        fun t : ℝ ↦ (f (z + (t : ℂ) * v)).re ^ 2 + (f (z + (t : ℂ) * v)).im ^ 2 := by
      ext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hrew]
    have h1 := ((hre _ _ 0 (hf_line 0)).pow 2).add ((him _ _ 0 (hf_line 0)).pow 2)
    convert h1 using 1
    simp [Complex.mul_re]
    ring
  · have hprod : HasDerivAt
        (fun s : ℝ ↦ star (f (z + (s : ℂ) * v)) * (v * deriv f (z + (s : ℂ) * v)))
        (star (v * deriv f z) * (v * deriv f z) +
          star (f z) * (v * (v * deriv (deriv f) z))) 0 := by
      have h1 := (hstar_line 0).fun_mul ((hdf_line 0).const_mul v)
      simpa using h1
    have h2 := (hre _ _ 0 hprod).const_mul (2 : ℝ)
    convert h2 using 1
    have hnorm : (star (v * deriv f z) * (v * deriv f z)).re = ‖v‖ ^ 2 * ‖deriv f z‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        norm_mul, mul_pow]
    rw [Complex.add_re, hnorm]; congr 3; ring

/-- **Laplacian lower bound** for `(vecNorm (F z)^2 + ε)^(q/2)` (`0 < q ≤ 2`, `ε > 0`). -/
theorem laplacian_vecNorm_sq_add_rpow_ge {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {ε q : ℝ} (hε : 0 < ε)
    (hq0 : 0 < q) (hq2 : q ≤ 2) :
    let g : ℂ → ℝ := fun z ↦ vecNorm (F z) ^ 2 + ε
    let u : ℂ → ℝ := fun z ↦ g z ^ (q / 2)
    ContDiff ℝ 2 u ∧ ∀ z : ℂ,
      q ^ 2 * g z ^ (q / 2 - 1) *
        vecNorm (fun m ↦ deriv (fun w ↦ F w m) z) ^ 2 ≤ Δ u z := by
  intro g u
  have hg_pos : ∀ z : ℂ, 0 < g z := fun z ↦ by
    dsimp only [g]; linarith [sq_nonneg (vecNorm (F z))]
  have hg_smooth : ContDiff ℝ 2 g := by
    have hrew : g = fun z ↦ (∑ m : Fin M, ((F z m).re ^ 2 + (F z m).im ^ 2)) + ε := by
      ext z; dsimp only [g]; rw [vecNorm_sq]
      congr 1; refine sum_congr rfl fun m _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hrew]
    refine (ContDiff.sum fun m _ ↦ ?_).add contDiff_const
    have hFm : ContDiff ℝ 2 (fun z ↦ F z m) :=
      ((hF m).contDiff.of_le le_top).restrict_scalars ℝ
    exact ((Complex.reCLM.contDiff.comp hFm).pow 2).add
      ((Complex.imCLM.contDiff.comp hFm).pow 2)
  have hu_smooth : ContDiff ℝ 2 u :=
    hg_smooth.rpow_const_of_ne (fun z ↦ (hg_pos z).ne')
  refine ⟨hu_smooth, fun z ↦ ?_⟩
  set F' : ℂ → Fin M → ℂ := fun w m ↦ deriv (fun ζ ↦ F ζ m) w
  set F'' : ℂ → Fin M → ℂ := fun w m ↦ deriv (fun ζ ↦ F' ζ m) w
  have hg_line : ∀ v : ℂ,
      HasDerivAt (fun t : ℝ ↦ g (z + (t : ℂ) * v))
        (2 * (∑ m : Fin M, star (F z m) * (v * F' z m)).re) 0 ∧
      HasDerivAt (fun t : ℝ ↦
          2 * (∑ m : Fin M, star (F (z + (t : ℂ) * v) m) *
            (v * F' (z + (t : ℂ) * v) m)).re)
        (2 * (‖v‖ ^ 2 * vecNorm (F' z) ^ 2 +
          (∑ m : Fin M, star (F z m) * (v ^ 2 * F'' z m)).re)) 0 := by
    intro v
    have h1 : ∀ m, HasDerivAt (fun t : ℝ ↦ ‖F (z + (t : ℂ) * v) m‖ ^ 2)
        (2 * (star (F z m) * (v * F' z m)).re) 0 := fun m ↦
      (hasDerivAt_norm_sq_line (hF m) z v).1
    have h2 : ∀ m, HasDerivAt (fun t : ℝ ↦
        2 * (star (F (z + (t : ℂ) * v) m) * (v * F' (z + (t : ℂ) * v) m)).re)
        (2 * (‖v‖ ^ 2 * ‖F' z m‖ ^ 2 +
          (star (F z m) * (v ^ 2 * F'' z m)).re)) 0 := fun m ↦
      (hasDerivAt_norm_sq_line (hF m) z v).2
    constructor
    · have hrew : (fun t : ℝ ↦ g (z + (t : ℂ) * v)) =
          fun t : ℝ ↦ (∑ m : Fin M, ‖F (z + (t : ℂ) * v) m‖ ^ 2) + ε := by
        ext t; simp [g]
      rw [hrew]
      convert (HasDerivAt.fun_sum fun m _ ↦ h1 m).add_const ε using 1
      rw [Complex.re_sum, mul_sum]
    · have hrew : (fun t : ℝ ↦
          2 * (∑ m : Fin M, star (F (z + (t : ℂ) * v) m) *
            (v * F' (z + (t : ℂ) * v) m)).re) =
          fun t : ℝ ↦ ∑ m : Fin M,
            2 * (star (F (z + (t : ℂ) * v) m) * (v * F' (z + (t : ℂ) * v) m)).re := by
        ext t; rw [Complex.re_sum, mul_sum]
      rw [hrew]
      convert HasDerivAt.fun_sum fun m _ ↦ h2 m using 1
      rw [vecNorm_sq, Complex.re_sum, mul_sum, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ ↦ by ring
  -- Compute directional second derivative of `u = g^(q/2)` along `v`.
  set α : ℝ := q / 2
  have hu_dir2 : ∀ v : ℂ,
      fderiv ℝ (fun w ↦ fderiv ℝ u w v) z v =
        α * (α - 1) * g z ^ (α - 2) *
          (2 * (∑ m : Fin M, star (F z m) * (v * F' z m)).re) ^ 2 +
        α * g z ^ (α - 1) *
          (2 * (‖v‖ ^ 2 * vecNorm (F' z) ^ 2 +
            (∑ m : Fin M, star (F z m) * (v ^ 2 * F'' z m)).re)) := by
    intro v
    have hD1_eq : ∀ w : ℂ, fderiv ℝ u w v =
        α * g w ^ (α - 1) * (2 * (∑ m : Fin M, star (F w m) * (v * F' w m)).re) := by
      intro w
      have hgw : HasDerivAt (fun t : ℝ ↦ g (w + (t : ℂ) * v))
          (2 * (∑ m : Fin M, star (F w m) * (v * F' w m)).re) 0 := by
        have h1 : ∀ m, HasDerivAt (fun t : ℝ ↦ ‖F (w + (t : ℂ) * v) m‖ ^ 2)
            (2 * (star (F w m) * (v * F' w m)).re) 0 := fun m ↦
          (hasDerivAt_norm_sq_line (hF m) w v).1
        have hrew : (fun t : ℝ ↦ g (w + (t : ℂ) * v)) =
            fun t : ℝ ↦ (∑ m : Fin M, ‖F (w + (t : ℂ) * v) m‖ ^ 2) + ε := by
          ext t; simp [g]
        rw [hrew]
        convert (HasDerivAt.fun_sum fun m _ ↦ h1 m).add_const ε using 1
        rw [Complex.re_sum, mul_sum]
      have huw : HasDerivAt (fun t : ℝ ↦ u (w + (t : ℂ) * v))
          (α * g w ^ (α - 1) * (2 * (∑ m : Fin M, star (F w m) * (v * F' w m)).re)) 0 := by
        have hpow := hgw.rpow_const (p := α) (Or.inl (by simpa using (hg_pos w).ne'))
        simpa [u, mul_comm, mul_left_comm, mul_assoc] using hpow
      exact (hasDerivAt_line_of_contDiff hu_smooth w v).1.unique huw
    have h2_left := (hasDerivAt_line_of_contDiff hu_smooth z v).2
    have h2_right : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (z + (t : ℂ) * v) v)
        (α * (α - 1) * g z ^ (α - 2) *
            (2 * (∑ m : Fin M, star (F z m) * (v * F' z m)).re) ^ 2 +
          α * g z ^ (α - 1) *
            (2 * (‖v‖ ^ 2 * vecNorm (F' z) ^ 2 +
              (∑ m : Fin M, star (F z m) * (v ^ 2 * F'' z m)).re))) 0 := by
      simp_rw [hD1_eq]
      have hgp : HasDerivAt (fun t : ℝ ↦ α * g (z + (t : ℂ) * v) ^ (α - 1))
          (α * ((α - 1) * g z ^ (α - 1 - 1) *
            (2 * (∑ m : Fin M, star (F z m) * (v * F' z m)).re))) 0 := by
        have hpow := (hg_line v).1.rpow_const (p := α - 1) (Or.inl (by simpa using (hg_pos z).ne'))
        simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.const_mul α
      have hprod := hgp.mul (hg_line v).2
      convert hprod using 1
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hsub : α - 1 - 1 = α - 2 := by ring
      rw [hsub]; ring
    exact h2_left.unique h2_right
  have hΔ : Δ u z = fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I :=
    laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hu_smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
  rw [hΔ, hu_dir2 1, hu_dir2 Complex.I]
  set S : ℂ := ∑ m : Fin M, star (F z m) * F' z m
  have hS1 : (∑ m : Fin M, star (F z m) * ((1 : ℂ) * F' z m)).re = S.re := by
    simp [S]
  have hSI : (∑ m : Fin M, star (F z m) * (Complex.I * F' z m)).re = -S.im := by
    have hmul : ∑ m : Fin M, star (F z m) * (Complex.I * F' z m) = Complex.I * S := by
      rw [mul_sum]; refine sum_congr rfl fun m _ ↦ by ring
    rw [hmul, Complex.I_mul_re]
  have hcancel : (∑ m : Fin M, star (F z m) * ((1 : ℂ) ^ 2 * F'' z m)).re +
      (∑ m : Fin M, star (F z m) * (Complex.I ^ 2 * F'' z m)).re = 0 := by
    simp only [one_pow, one_mul, Complex.I_sq, neg_mul, mul_neg, sum_neg_distrib,
      Complex.neg_re, add_neg_cancel]
  have hS_norm : (2 * S.re) ^ 2 + (2 * (-S.im)) ^ 2 = 4 * ‖S‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hS_cs : ‖S‖ ^ 2 ≤ g z * vecNorm (F' z) ^ 2 := by
    have h1 : ‖S‖ ≤ vecNorm (F z) * vecNorm (F' z) := by
      calc ‖S‖ ≤ ∑ m : Fin M, ‖star (F z m) * F' z m‖ := norm_sum_le _ _
        _ = ∑ m : Fin M, ‖F z m‖ * ‖F' z m‖ := by
            refine sum_congr rfl fun m _ ↦ ?_; rw [norm_mul, norm_star]
        _ ≤ vecNorm (F z) * vecNorm (F' z) := sum_norm_mul_le_vecNorm (F z) (F' z)
    have h2 : ‖S‖ ^ 2 ≤ vecNorm (F z) ^ 2 * vecNorm (F' z) ^ 2 := by
      nlinarith [norm_nonneg S, mul_nonneg (vecNorm_nonneg (F z)) (vecNorm_nonneg (F' z))]
    have h3 : vecNorm (F z) ^ 2 ≤ g z := by dsimp only [g]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have hpow_rel : g z ^ (α - 2) * g z = g z ^ (α - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (g z)]
    rw [← Real.rpow_add (hg_pos z)]; congr 1; ring
  rw [hS1, hSI]
  have hsum_eq :
      (α * (α - 1) * g z ^ (α - 2) * (2 * S.re) ^ 2 +
        α * g z ^ (α - 1) *
          (2 * (‖(1 : ℂ)‖ ^ 2 * vecNorm (F' z) ^ 2 +
            (∑ m : Fin M, star (F z m) * ((1 : ℂ) ^ 2 * F'' z m)).re))) +
      (α * (α - 1) * g z ^ (α - 2) * (2 * (-S.im)) ^ 2 +
        α * g z ^ (α - 1) *
          (2 * (‖Complex.I‖ ^ 2 * vecNorm (F' z) ^ 2 +
            (∑ m : Fin M, star (F z m) * (Complex.I ^ 2 * F'' z m)).re))) =
      4 * α * (α - 1) * g z ^ (α - 2) * ‖S‖ ^ 2 +
        4 * α * g z ^ (α - 1) * vecNorm (F' z) ^ 2 := by
    simp only [norm_one, Complex.norm_I]
    linear_combination α * (α - 1) * g z ^ (α - 2) * hS_norm +
      2 * α * g z ^ (α - 1) * hcancel
  rw [hsum_eq]
  have hneg : α * (α - 1) ≤ 0 := by
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith
    have hα1 : α ≤ 1 := by dsimp only [α]; linarith
    nlinarith
  have hbound : 4 * α * (α - 1) * g z ^ (α - 2) * (g z * vecNorm (F' z) ^ 2) ≤
      4 * α * (α - 1) * g z ^ (α - 2) * ‖S‖ ^ 2 := by
    have hcoef : 4 * α * (α - 1) * g z ^ (α - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.rpow_nonneg (hg_pos z).le _)
    exact mul_le_mul_of_nonpos_left hS_cs hcoef
  have hsimp : 4 * α * (α - 1) * g z ^ (α - 2) * (g z * vecNorm (F' z) ^ 2) +
      4 * α * g z ^ (α - 1) * vecNorm (F' z) ^ 2 =
      q ^ 2 * g z ^ (α - 1) * vecNorm (F' z) ^ 2 := by
    have h1 : 4 * α * (α - 1) * g z ^ (α - 2) * (g z * vecNorm (F' z) ^ 2) =
        4 * α * (α - 1) * (g z ^ (α - 2) * g z) * vecNorm (F' z) ^ 2 := by ring
    rw [h1, hpow_rel]; dsimp only [α]; ring
  linarith

/-! ### Section 2: Subharmonicity, Poisson majorization, radial monotonicity, and sup bound -/

/-- Any `C²` function on `ℂ` with nonnegative Laplacian is subharmonic on every open ball. -/
theorem subharmonicOn_of_laplacian_nonneg {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ z : ℂ, 0 ≤ Δ u z) (c : ℂ) (R : ℝ) : SubharmonicOn u (ball c R) := by
  refine ⟨hu.continuous.continuousOn, fun z _ ↦ ?_⟩
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_setAverage_ball_of_laplacian_nonneg hu.contDiffOn hu.continuous.continuousOn
    (fun w _ ↦ hΔ w) hr

/-- Every function subharmonic on `ball 0 1` and continuous on `closedBall 0 1` is majorized by
its planar Poisson integral on `ball 0 1`. -/
theorem le_planarPoissonIntegral_of_subharmonicOn {u : ℂ → ℝ}
    (hu : SubharmonicOn u (ball 0 1)) (huc : ContinuousOn u (closedBall 0 1)) :
    ∀ w ∈ ball (0 : ℂ) 1, u w ≤ planarPoissonIntegral u 0 1 w := by
  classical
  let h : ℂ → ℝ := fun w ↦ if w ∈ ball (0 : ℂ) 1 then planarPoissonIntegral u 0 1 w else u w
  have hu_sph : ContinuousOn u (sphere (0 : ℂ) |1|) := by
    rw [abs_one]; exact huc.mono sphere_subset_closedBall
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (ball 0 1) := by
    have hP := harmonicOnNhd_planarPoissonIntegral (c := (0 : ℂ)) (R := 1) hu_sph.circleIntegrable'
    intro w hw
    have hw' : w ∈ (sphere (0 : ℂ) |1|)ᶜ := by
      rw [abs_one]; exact Set.disjoint_right.mp sphere_disjoint_ball hw
    have heq : h =ᶠ[𝓝 w] planarPoissonIntegral u 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      simp only [h, hz, ↓reduceIte]
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 (hP w hw')
  have hh_cont : ContinuousOn h (closedBall 0 1) := by
    intro w hw
    by_cases hwb : w ∈ ball (0 : ℂ) 1
    · exact ((hh_harm w hwb).1.continuousAt.continuousWithinAt).mono (Set.subset_univ _)
    · have hws : w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere, dist_zero_right]
        rw [mem_closedBall, dist_zero_right] at hw
        rw [mem_ball, dist_zero_right, not_lt] at hwb
        exact le_antisymm hw hwb
      have hw_eq : h w = u w := by simp only [h, hwb, ↓reduceIte]
      rw [ContinuousWithinAt, hw_eq, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hP_lim := tendsto_planarPoissonIntegral hu_sph (by rwa [abs_one])
      rw [abs_one, Metric.tendsto_nhdsWithin_nhds] at hP_lim
      obtain ⟨δ₁, hδ₁, h1⟩ := hP_lim ε hε
      have hu_lim := huc w hw
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hu_lim
      obtain ⟨δ₂, hδ₂, h2⟩ := hu_lim ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdz ↦ ?_⟩
      by_cases hzb : z ∈ ball (0 : ℂ) 1
      · simp only [h, hzb, ↓reduceIte]
        exact h1 hzb (lt_of_lt_of_le hdz (min_le_left _ _))
      · simp only [h, hzb, ↓reduceIte]
        exact h2 hz (lt_of_lt_of_le hdz (min_le_right _ _))
  have hle_sph : ∀ z ∈ sphere (0 : ℂ) 1, u z ≤ h z := by
    intro z hz
    have hnot : z ∉ ball (0 : ℂ) 1 := Set.disjoint_left.mp sphere_disjoint_ball hz
    simp only [h, hnot, ↓reduceIte, le_rfl]
  intro w hw
  have hres := hu.le_of_le_sphere huc hh_harm hh_cont hle_sph w (ball_subset_closedBall hw)
  simpa only [h, hw, ↓reduceIte] using hres

/-- Pointwise Poisson majorization for `vecNorm (F w) ^ q` (`0 < q ≤ 2`) of an entire `F`. -/
theorem vecNorm_rpow_le_planarPoissonIntegral {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {w : ℂ} (hw : ‖w‖ < 1) :
    vecNorm (F w) ^ q ≤
      ∫ φ in (0 : ℝ)..1, poissonKernel 0 w (unitCircle φ) * vecNorm (F (unitCircle φ)) ^ q := by
  have hwb : w ∈ ball (0 : ℂ) |1| := by simpa [mem_ball, dist_zero_right] using hw
  have hcont_F : Continuous fun z ↦ vecNorm (F z) ^ q :=
    (continuous_vecNorm fun m ↦ (hF m).continuous).rpow_const fun _ ↦ Or.inr hq0.le
  have hmain : vecNorm (F w) ^ q ≤
      planarPoissonIntegral (fun z ↦ vecNorm (F z) ^ q) 0 1 w := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ ^ (2 / q)
    have hε : 0 < ε := Real.rpow_pos_of_pos hδ _
    have hε_pow : ε ^ (q / 2) = δ := by
      dsimp only [ε]
      rw [← Real.rpow_mul hδ.le]
      have hmul : (2 / q) * (q / 2) = 1 := by field_simp [hq0.ne']
      rw [hmul, Real.rpow_one]
    obtain ⟨hu_sm, hΔ⟩ := laplacian_vecNorm_sq_add_rpow_ge hF hε hq0 hq2
    let u : ℂ → ℝ := fun z ↦ (vecNorm (F z) ^ 2 + ε) ^ (q / 2)
    have hΔ_nn : ∀ z : ℂ, 0 ≤ Δ u z := fun z ↦
      le_trans (mul_nonneg (mul_nonneg (sq_nonneg q)
        (Real.rpow_nonneg (by linarith [sq_nonneg (vecNorm (F z))]) _)) (sq_nonneg _)) (hΔ z)
    have hsub : SubharmonicOn u (ball 0 1) := subharmonicOn_of_laplacian_nonneg hu_sm hΔ_nn 0 1
    have hP := le_planarPoissonIntegral_of_subharmonicOn hsub hu_sm.continuous.continuousOn w
      (by simpa [mem_ball, dist_zero_right] using hw)
    have hlo : vecNorm (F w) ^ q ≤ u w := by
      dsimp only [u]
      have h1 : (vecNorm (F w) ^ 2) ^ (q / 2) = vecNorm (F w) ^ q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]
        congr 1; push_cast; ring
      rw [← h1]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    have hhi : ∀ z : ℂ, u z ≤ vecNorm (F z) ^ q + δ := by
      intro z
      dsimp only [u]
      have hsub_add := Real.rpow_add_le_add_rpow (sq_nonneg (vecNorm (F z))) hε.le
        (by positivity : (0 : ℝ) ≤ q / 2) (by linarith : q / 2 ≤ 1)
      have h1 : (vecNorm (F z) ^ 2) ^ (q / 2) = vecNorm (F z) ^ q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]
        congr 1; push_cast; ring
      rw [h1, hε_pow] at hsub_add
      exact hsub_add
    have hmono := planarPoissonIntegral_mono
      (hu_sm.continuous.continuousOn.circleIntegrable')
      ((hcont_F.add continuous_const).continuousOn.circleIntegrable') hwb
      (fun z _ ↦ hhi z)
    change planarPoissonIntegral u 0 1 w ≤
      planarPoissonIntegral (fun z ↦ vecNorm (F z) ^ q + δ) 0 1 w at hmono
    have hadd : planarPoissonIntegral (fun z ↦ vecNorm (F z) ^ q + δ) 0 1 w =
        planarPoissonIntegral (fun z ↦ vecNorm (F z) ^ q) 0 1 w + δ := by
      have hw_not : w ∉ sphere (0 : ℂ) |1| := Set.disjoint_right.mp sphere_disjoint_ball hwb
      change planarPoissonIntegral ((fun z ↦ vecNorm (F z) ^ q) + fun _ ↦ δ) 0 1 w = _
      rw [planarPoissonIntegral_add hcont_F.continuousOn.circleIntegrable'
        continuousOn_const.circleIntegrable' hw_not, planarPoissonIntegral_const hwb]
    linarith
  rwa [planarPoissonIntegral_def, circleAverage_eq_intervalIntegral_unit] at hmain

/-- Poisson kernel integral in the pole angle equals `1` (`0 ≤ r < 1`). -/
theorem integral_poissonKernel_pole_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) = 1 := by
  have hrew : ∀ θ : ℝ,
      poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) =
        poissonKernel 0 (r : ℂ) (unitCircle (φ - θ)) := by
    intro θ
    have h1 := poissonKernel_inv_mul_sub (c := (0 : ℂ))
      (a := (r : ℂ) * unitCircle θ) (z := unitCircle φ) (q := unitCircle θ)
      (by unfold unitCircle; exact Complex.exp_ne_zero _)
    rw [← h1]
    simp only [sub_zero]
    congr 1
    · rw [mul_comm (r : ℂ),
        inv_mul_cancel_left₀ (by unfold unitCircle; exact Complex.exp_ne_zero _)]
    · unfold unitCircle
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hrew]
  have hper : Function.Periodic (fun t : ℝ ↦ poissonKernel 0 (r : ℂ) (unitCircle t)) 1 := by
    intro t; simp only [unitCircle_periodic]
  have hsub : ∫ θ in (0 : ℝ)..1, poissonKernel 0 (r : ℂ) (unitCircle (φ - θ)) =
      ∫ t in (φ - 1)..φ, poissonKernel 0 (r : ℂ) (unitCircle t) := by
    simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ ↦ poissonKernel 0 (r : ℂ) (unitCircle t)) φ (a := (0 : ℝ)) (b := 1)
  rw [hsub]
  have hper_eq := hper.intervalIntegral_add_eq (φ - 1) 0
  rw [sub_add_cancel, zero_add] at hper_eq
  rw [hper_eq, ← circleAverage_eq_intervalIntegral_unit]
  exact circleAverage_poissonKernel (by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      using hr1)

/-- Radial $L^q$ monotonicity for entire `F : ℂ → Fin M → ℂ` (`0 < q ≤ 2`, `0 ≤ r₁ ≤ r₂`). -/
theorem integral_vecNorm_rpow_radial_mono {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) :
    ∫ θ in (0 : ℝ)..1, vecNorm (F ((r₁ : ℂ) * unitCircle θ)) ^ q ≤
      ∫ θ in (0 : ℝ)..1, vecNorm (F ((r₂ : ℂ) * unitCircle θ)) ^ q := by
  rcases hr12.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  set r : ℝ := r₁ / r₂
  have hr0 : 0 ≤ r := div_nonneg hr₁ hr₂.le
  have hr1 : r < 1 := (div_lt_one hr₂).mpr hlt
  let G : ℂ → Fin M → ℂ := fun z ↦ F ((r₂ : ℂ) * z)
  have hG : ∀ m, Differentiable ℂ fun z ↦ G z m := fun m ↦
    (hF m).comp (differentiable_id.const_mul _)
  have hG_eq : ∀ θ : ℝ, F ((r₁ : ℂ) * unitCircle θ) = G ((r : ℂ) * unitCircle θ) := by
    intro θ; dsimp only [G, r]
    congr 1; rw [← mul_assoc]; congr 1
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr₂.ne']
  simp_rw [hG_eq]
  have hcont_K : Continuous fun p : ℝ × ℝ ↦
      poissonKernel 0 ((r : ℂ) * unitCircle p.1) (unitCircle p.2) *
        vecNorm (G (unitCircle p.2)) ^ q := by
    have hK : Continuous fun p : ℝ × ℝ ↦
        poissonKernel 0 ((r : ℂ) * unitCircle p.1) (unitCircle p.2) := by
      have hrew : (fun p : ℝ × ℝ ↦
          poissonKernel 0 ((r : ℂ) * unitCircle p.1) (unitCircle p.2)) =
          fun p ↦ (1 - r ^ 2) / ‖unitCircle p.2 - (r : ℂ) * unitCircle p.1‖ ^ 2 := by
        ext p; rw [poissonKernel_def]
        simp only [sub_zero, norm_unitCircle, one_pow, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]
      rw [hrew]
      refine Continuous.div continuous_const ?_ fun p ↦ ?_
      · exact ((continuous_unitCircle.comp continuous_snd).sub
          (continuous_const.mul (continuous_unitCircle.comp continuous_fst))).norm.pow 2
      · have hne : unitCircle p.2 - (r : ℂ) * unitCircle p.1 ≠ 0 := by
          intro h0
          have h1 : ‖unitCircle p.2‖ = ‖(r : ℂ) * unitCircle p.1‖ := by
            rw [sub_eq_zero.mp h0]
          simp [Complex.norm_real, abs_of_nonneg hr0] at h1
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    exact hK.mul (((continuous_vecNorm fun m ↦ (hG m).continuous).comp
      (continuous_unitCircle.comp continuous_snd)).rpow_const fun _ ↦ Or.inr hq0.le)
  have hpt : ∀ θ : ℝ, vecNorm (G ((r : ℂ) * unitCircle θ)) ^ q ≤
      ∫ φ in (0 : ℝ)..1,
        poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
          vecNorm (G (unitCircle φ)) ^ q := fun θ ↦
    vecNorm_rpow_le_planarPoissonIntegral hG hq0 hq2 (by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have hcont_L : Continuous fun θ : ℝ ↦ vecNorm (G ((r : ℂ) * unitCircle θ)) ^ q :=
    ((continuous_vecNorm fun m ↦ (hG m).continuous).comp
      (continuous_const.mul continuous_unitCircle)).rpow_const fun _ ↦ Or.inr hq0.le
  have hcont_R : Continuous fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..1,
      poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
        vecNorm (G (unitCircle φ)) ^ q :=
    continuous_intervalIntegral_of_continuous zero_le_one hcont_K
  have hstep1 : ∫ θ in (0 : ℝ)..1, vecNorm (G ((r : ℂ) * unitCircle θ)) ^ q ≤
      ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1,
        poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
          vecNorm (G (unitCircle φ)) ^ q :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_L.intervalIntegrable 0 1)
      (hcont_R.intervalIntegrable 0 1) fun θ _ ↦ hpt θ
  have hswap : ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1,
        poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
          vecNorm (G (unitCircle φ)) ^ q =
      ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
        poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
          vecNorm (G (unitCircle φ)) ^ q := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_integral_swap ?_
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hcont_K.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  refine hstep1.trans ?_
  rw [hswap]
  refine le_of_eq (intervalIntegral.integral_congr fun φ _ ↦ ?_)
  rw [intervalIntegral.integral_mul_const, integral_poissonKernel_pole_angle hr0 hr1 φ, one_mul]

/-- Interior point-evaluation bound `vecNorm (F w)^q ≤ ((1 + ‖w‖)/(1 - ‖w‖)) ∫ |F|^q`. -/
theorem vecNorm_rpow_le_poisson_mul_integral {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {w : ℂ} (hw : ‖w‖ < 1) :
    vecNorm (F w) ^ q ≤
      ((1 + ‖w‖) / (1 - ‖w‖)) *
        ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ q := by
  have hP := vecNorm_rpow_le_planarPoissonIntegral hF hq0 hq2 hw
  have hK_le : ∀ φ : ℝ, poissonKernel 0 w (unitCircle φ) ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
    intro φ
    rw [poissonKernel_def, sub_zero, sub_zero, norm_unitCircle, one_pow]
    have hden : 1 - ‖w‖ ≤ ‖unitCircle φ - w‖ := by
      have := norm_sub_norm_le (unitCircle φ) w
      rw [norm_unitCircle] at this; linarith
    have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
    have hsq : (1 - ‖w‖) ^ 2 ≤ ‖unitCircle φ - w‖ ^ 2 := by nlinarith
    have hnum : 1 - ‖w‖ ^ 2 = (1 + ‖w‖) * (1 - ‖w‖) := by ring
    calc (1 - ‖w‖ ^ 2) / ‖unitCircle φ - w‖ ^ 2
        ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (sq_pos_of_pos hpos) hsq
      _ = (1 + ‖w‖) / (1 - ‖w‖) := by rw [hnum]; field_simp [hpos.ne']
  have hcont_F : Continuous fun φ : ℝ ↦ vecNorm (F (unitCircle φ)) ^ q :=
    ((continuous_vecNorm fun m ↦ (hF m).continuous).comp continuous_unitCircle).rpow_const
      fun _ ↦ Or.inr hq0.le
  have hcont_K : Continuous fun φ : ℝ ↦ poissonKernel 0 w (unitCircle φ) := by
    have h1 := continuousOn_poissonKernel (c := (0 : ℂ)) (w := w) (s := sphere (0 : ℂ) 1)
      (by simp [hw.ne])
    exact h1.comp_continuous continuous_unitCircle fun φ ↦ by simp
  rw [← intervalIntegral.integral_const_mul]
  exact hP.trans (intervalIntegral.integral_mono_on zero_le_one
    ((hcont_K.mul hcont_F).intervalIntegrable 0 1)
    ((continuous_const.mul hcont_F).intervalIntegrable 0 1) fun φ _ ↦
    mul_le_mul_of_nonneg_right (hK_le φ) (Real.rpow_nonneg (vecNorm_nonneg _) _))

/-- Special case `‖w‖ ≤ 1/2`: `vecNorm (F w)^q ≤ 3 * ∫ |F|^q`. -/
theorem vecNorm_rpow_le_three_mul_integral {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    vecNorm (F w) ^ q ≤ 3 * ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ q := by
  have h1 := vecNorm_rpow_le_poisson_mul_integral hF hq0 hq2 (by linarith)
  have hfac : (1 + ‖w‖) / (1 - ‖w‖) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hint_nn : 0 ≤ ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ q :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  exact h1.trans (mul_le_mul_of_nonneg_right hfac hint_nn)

/-! ### Section 3: Streamlined Green polar identity on the unit disk -/

/-- Rotation by `unitCircle θ` as a real linear isometry equivalence of `ℂ`. -/
private noncomputable def rotEquiv (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun w ↦ unitCircle θ * w
      invFun := fun w ↦ unitCircle (-θ) * w
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun r w ↦ by simp [Complex.real_smul]; ring
      left_inv := fun w ↦ by
        dsimp only
        rw [← mul_assoc, ← unitCircle_add, neg_add_cancel, unitCircle_zero, one_mul]
      right_inv := fun w ↦ by
        dsimp only
        rw [← mul_assoc, ← unitCircle_add, add_neg_cancel, unitCircle_zero, one_mul] }
  norm_map' := fun w ↦ by simp

/-- Pointwise polar Laplacian identity for any `C²` function `u : ℂ → ℝ`:
`r * ∂_r (r * ∂_r v) + (2π)^{-2} ∂_θ^2 v = r^2 Δ u (r e^{2πiθ})`. -/
private lemma polar_laplacian_eq {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (r θ : ℝ) :
    let ζ := unitCircle θ
    let d1r := fderiv ℝ u ((r : ℂ) * ζ) ζ
    let d2r := fderiv ℝ (fun w ↦ fderiv ℝ u w ζ) ((r : ℂ) * ζ) ζ
    let d2θ := (2 * π * r) ^ 2 *
        fderiv ℝ (fun w ↦ fderiv ℝ u w (Complex.I * ζ)) ((r : ℂ) * ζ) (Complex.I * ζ) -
      (2 * π) ^ 2 * r * d1r
    r * (d1r + r * d2r) + (2 * π)⁻¹ ^ 2 * d2θ = r ^ 2 * Δ u ((r : ℂ) * ζ) := by
  intro ζ d1r d2r d2θ
  have hrot := laplacian_eq_sum_fderiv_fderiv_apply (orthonormalBasisOneI.map (rotEquiv θ))
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero ((r : ℂ) * ζ))
  have hb0 : (orthonormalBasisOneI.map (rotEquiv θ)) 0 = ζ := by
    simp [orthonormalBasisOneI, rotEquiv, ζ]
  have hb1 : (orthonormalBasisOneI.map (rotEquiv θ)) 1 = Complex.I * ζ := by
    simp [orthonormalBasisOneI, rotEquiv, ζ, mul_comm]
  rw [Fin.sum_univ_two, hb0, hb1] at hrot
  rw [hrot]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  dsimp only [d2θ, d2r, d1r]
  field_simp [hpi]
  ring

/-- **Streamlined Green polar identity** on the unit disk via 1D FTC on
`H r = (1 - r^2) r Φ'(r) + 2 r^2 Φ(r)`. -/
theorem green_polar_ineq {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hu_nn : ∀ z : ℂ, 0 ≤ u z) :
    ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) *
        ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ) ≤
      2 * ∫ θ in (0 : ℝ)..1, u (unitCircle θ) := by
  let Φ : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..1, u ((r : ℂ) * unitCircle θ)
  let Φ' : ℝ → ℝ := fun r ↦
    ∫ θ in (0 : ℝ)..1, fderiv ℝ u ((r : ℂ) * unitCircle θ) (unitCircle θ)
  let D0 : ℝ → ℝ → ℝ := fun r θ ↦ u ((r : ℂ) * unitCircle θ)
  let D1 : ℝ → ℝ → ℝ := fun r θ ↦ fderiv ℝ u ((r : ℂ) * unitCircle θ) (unitCircle θ)
  let D2 : ℝ → ℝ → ℝ := fun r θ ↦
    fderiv ℝ (fun w ↦ fderiv ℝ u w (unitCircle θ)) ((r : ℂ) * unitCircle θ) (unitCircle θ)
  have hD0_cont : Continuous fun p : ℝ × ℝ ↦ D0 p.1 p.2 :=
    hu.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_unitCircle.comp continuous_snd))
  have hD1_cont : Continuous fun p : ℝ × ℝ ↦ D1 p.1 p.2 := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ ((p.1 : ℂ) * unitCircle p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_unitCircle.comp continuous_snd)
    have hdf : Continuous (fderiv ℝ u) :=
      (hu.fderiv_right (m := 1) (by norm_num)).continuous
    exact Continuous.clm_apply (hdf.comp hmap) (continuous_unitCircle.comp continuous_snd)
  have hD2_cont : Continuous fun p : ℝ × ℝ ↦ D2 p.1 p.2 := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ ((p.1 : ℂ) * unitCircle p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_unitCircle.comp continuous_snd)
    have hdd : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
    have hrew : (fun p : ℝ × ℝ ↦ D2 p.1 p.2) =
        fun p ↦ (fderiv ℝ (fderiv ℝ u) ((p.1 : ℂ) * unitCircle p.2) (unitCircle p.2))
          (unitCircle p.2) := by
      ext p; dsimp only [D2]
      have hd : DifferentiableAt ℝ (fderiv ℝ u) ((p.1 : ℂ) * unitCircle p.2) :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
    rw [hrew]
    exact Continuous.clm_apply
      (Continuous.clm_apply (hdd.comp hmap) (continuous_unitCircle.comp continuous_snd))
      (continuous_unitCircle.comp continuous_snd)
  have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ (Φ' r) r := by
    intro r
    have hball : Metric.closedBall r 1 ∈ 𝓝 r := closedBall_mem_nhds r zero_lt_one
    obtain ⟨B, hB⟩ := (isCompact_closedBall r 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
      (hD1_cont.continuousOn (s := Metric.closedBall r 1 ×ˢ Set.Icc (0 : ℝ) 1))
    have hdiff : ∀ s ∈ Metric.closedBall r 1, ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ D0 t θ) (D1 s θ) s := by
      intro s _ θ
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * unitCircle θ) (unitCircle θ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const (unitCircle θ)
      exact ((hu.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s hline
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := D0) (F' := D1) (bound := fun _ ↦ B) hball
      (Filter.Eventually.of_forall fun s ↦
        (hD0_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hD0_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (hD1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hθ
        exact hB (s, θ) ⟨hs, Set.Ioc_subset_Icc_self hθ⟩)
      (continuous_const.intervalIntegrable 0 1)
      (Filter.Eventually.of_forall fun θ _ s hs ↦ hdiff s hs θ)).2
  have hΦ'_deriv : ∀ r : ℝ, HasDerivAt Φ' (∫ θ in (0 : ℝ)..1, D2 r θ) r := by
    intro r
    have hball : Metric.closedBall r 1 ∈ 𝓝 r := closedBall_mem_nhds r zero_lt_one
    obtain ⟨B, hB⟩ := (isCompact_closedBall r 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
      (hD2_cont.continuousOn (s := Metric.closedBall r 1 ×ˢ Set.Icc (0 : ℝ) 1))
    have hdiff : ∀ s ∈ Metric.closedBall r 1, ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ D1 t θ) (D2 s θ) s := by
      intro s _ θ
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * unitCircle θ) (unitCircle θ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const (unitCircle θ)
      have hd : DifferentiableAt ℝ (fderiv ℝ u) ((s : ℂ) * unitCircle θ) :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
      exact (hd.clm_apply (differentiableAt_const _)).hasFDerivAt.comp_hasDerivAt s hline
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := D1) (F' := D2) (bound := fun _ ↦ B) hball
      (Filter.Eventually.of_forall fun s ↦
        (hD1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hD1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (hD2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hθ
        exact hB (s, θ) ⟨hs, Set.Ioc_subset_Icc_self hθ⟩)
      (continuous_const.intervalIntegrable 0 1)
      (Filter.Eventually.of_forall fun θ _ s hs ↦ hdiff s hs θ)).2
  -- For every `r > 0`, `d/dr (r * Φ' r) = r * ∫ Δ u (r * unitCircle θ)`.
  have hODE : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s * Φ' s)
        (r * ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ)) r := by
    intro r hr
    have hprod : HasDerivAt (fun s : ℝ ↦ s * Φ' s)
        (Φ' r + r * ∫ θ in (0 : ℝ)..1, D2 r θ) r := by
      simpa [one_mul] using (hasDerivAt_id' r).fun_mul (hΦ'_deriv r)
    -- Show `∫ θ in 0..1, ∂_θ^2 [u(r * unitCircle θ)] = 0` by 1D FTC and 1-periodicity.
    let gθ : ℝ → ℝ := fun θ ↦
      (2 * π * r) * fderiv ℝ u ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ)
    let gθ' : ℝ → ℝ := fun θ ↦
      (2 * π * r) ^ 2 *
        fderiv ℝ (fun w ↦ fderiv ℝ u w (Complex.I * unitCircle θ))
          ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ) -
      (2 * π) ^ 2 * r * D1 r θ
    have hgθ_deriv : ∀ θ : ℝ, HasDerivAt gθ (gθ' θ) θ := by
      intro θ
      have hcurve : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * unitCircle t)
          ((2 * π * r : ℝ) • (Complex.I * unitCircle θ)) θ := by
        have h1 := (hasDerivAt_unitCircle θ).const_mul (r : ℂ)
        convert h1 using 1; rw [Complex.real_smul]; push_cast; ring
      have hvec : HasDerivAt (fun t : ℝ ↦ Complex.I * unitCircle t)
          ((-(2 * π) : ℝ) • unitCircle θ) θ := by
        have h1 := (hasDerivAt_unitCircle θ).const_mul Complex.I
        convert h1 using 1
        rw [Complex.real_smul]; push_cast
        linear_combination -(2 * (π : ℂ)) * unitCircle θ * Complex.I_sq
      have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) ((r : ℂ) * unitCircle θ))
          ((r : ℂ) * unitCircle θ) :=
        ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
      have hL : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u ((r : ℂ) * unitCircle t))
          (fderiv ℝ (fderiv ℝ u) ((r : ℂ) * unitCircle θ)
            ((2 * π * r : ℝ) • (Complex.I * unitCircle θ))) θ :=
        hd.comp_hasDerivAt θ hcurve
      have happ := hL.clm_apply hvec
      have hmul := happ.const_mul (2 * π * r)
      convert hmul using 1
      dsimp only [gθ', D1]
      have h1 : fderiv ℝ (fun w ↦ fderiv ℝ u w (Complex.I * unitCircle θ))
            ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ) =
          (fderiv ℝ (fderiv ℝ u) ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ))
            (Complex.I * unitCircle θ) := by
        rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _)
          (differentiableAt_const _)]; simp
      rw [h1, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hgθ'_cont : Continuous gθ' := by
      have hrew : gθ' = fun θ ↦
          (2 * π * r) ^ 2 *
            (fderiv ℝ (fderiv ℝ u) ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ))
              (Complex.I * unitCircle θ) -
          (2 * π) ^ 2 * r * D1 r θ := by
        ext θ; dsimp only [gθ']
        rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _)
          (differentiableAt_const _)]; simp
      rw [hrew]
      have hdd : Continuous (fderiv ℝ (fderiv ℝ u)) :=
        ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
      have hmap : Continuous fun θ : ℝ ↦ (r : ℂ) * unitCircle θ :=
        continuous_const.mul continuous_unitCircle
      have hv : Continuous fun θ : ℝ ↦ Complex.I * unitCircle θ :=
        continuous_const.mul continuous_unitCircle
      exact (continuous_const.mul (Continuous.clm_apply (Continuous.clm_apply (hdd.comp hmap) hv)
        hv)).sub (continuous_const.mul (hD1_cont.comp (continuous_const.prodMk continuous_id)))
    have hgθ_zero : ∫ θ in (0 : ℝ)..1, gθ' θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hgθ_deriv θ)
        (hgθ'_cont.intervalIntegrable 0 1)]
      simp [gθ]
    have hΔ_int : r * (Φ' r + r * ∫ θ in (0 : ℝ)..1, D2 r θ) =
        r ^ 2 * ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ) := by
      have hD1r : Continuous fun θ : ℝ ↦ D1 r θ :=
        hD1_cont.comp (continuous_const.prodMk continuous_id)
      have hD2r : Continuous fun θ : ℝ ↦ D2 r θ :=
        hD2_cont.comp (continuous_const.prodMk continuous_id)
      have htermA : Continuous fun θ : ℝ ↦ r * (D1 r θ + r * D2 r θ) :=
        continuous_const.mul (hD1r.add (continuous_const.mul hD2r))
      have htermB : Continuous fun θ : ℝ ↦ (2 * π)⁻¹ ^ 2 * gθ' θ :=
        continuous_const.mul hgθ'_cont
      have htermC : Continuous fun θ : ℝ ↦ r * D2 r θ := continuous_const.mul hD2r
      have h1 : ∫ θ in (0 : ℝ)..1,
            (r * (D1 r θ + r * D2 r θ) + (2 * π)⁻¹ ^ 2 * gθ' θ) =
          ∫ θ in (0 : ℝ)..1, r ^ 2 * Δ u ((r : ℂ) * unitCircle θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ polar_laplacian_eq hu r θ
      rw [intervalIntegral.integral_add (htermA.intervalIntegrable 0 1)
            (htermB.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hgθ_zero, mul_zero, add_zero,
        intervalIntegral.integral_add (hD1r.intervalIntegrable 0 1)
            (htermC.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hval : Φ' r + r * ∫ θ in (0 : ℝ)..1, D2 r θ =
        r * ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ) := by
      apply mul_left_cancel₀ hr.ne'
      simpa [sq, mul_assoc] using hΔ_int
    rwa [hval] at hprod
  -- Now apply 1D FTC to `H r = (1 - r^2) * (r * Φ' r) + 2 * r^2 * Φ r` on `[0, 1]`.
  let H : ℝ → ℝ := fun r ↦ (1 - r ^ 2) * (r * Φ' r) + 2 * r ^ 2 * Φ r
  let H' : ℝ → ℝ := fun r ↦
    r * (1 - r ^ 2) * (∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ)) + 4 * r * Φ r
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun r ↦ (hΦ_deriv r).continuousAt
  have hΦ'_cont : Continuous Φ' :=
    continuous_iff_continuousAt.mpr fun r ↦ (hΦ'_deriv r).continuousAt
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    dsimp only [H]
    exact ((continuous_const.sub (continuous_pow 2)).mul (continuous_id.mul hΦ'_cont)).add
      ((continuous_const.mul (continuous_pow 2)).mul hΦ_cont)
  have hH_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (H' r) r := by
    intro r hr
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id' r).fun_pow 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * r) r := by
      have := ((hasDerivAt_id' r).fun_pow 2).const_mul (2 : ℝ)
      convert this using 1; ring
    have htot := (h1.fun_mul (hODE r hr.1)).fun_add (h2.fun_mul (hΦ_deriv r))
    convert htot using 1; dsimp only [H']; ring
  have hΔ_cont : Continuous fun r : ℝ ↦ ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ) := by
    have hK : Continuous fun p : ℝ × ℝ ↦ Δ u ((p.1 : ℂ) * unitCircle p.2) :=
      hu.continuous_laplacian.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (continuous_unitCircle.comp continuous_snd))
    exact continuous_intervalIntegral_of_continuous zero_le_one hK
  have hterm1_cont : Continuous fun r : ℝ ↦
      r * (1 - r ^ 2) * (∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ)) :=
    (continuous_id.mul (continuous_const.sub (continuous_pow 2))).mul hΔ_cont
  have hterm2_cont : Continuous fun r : ℝ ↦ 4 * r * Φ r :=
    (continuous_const.mul continuous_id).mul hΦ_cont
  have hH'_cont : Continuous H' := hterm1_cont.add hterm2_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hH_cont hH_deriv (hH'_cont.intervalIntegrable 0 1)
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 2 * Φ 1 := by simp [H]
  rw [hH0, hH1, sub_zero] at hftc
  have hrem_nn : 0 ≤ ∫ r in (0 : ℝ)..1, 4 * r * Φ r := by
    refine intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ ?_
    refine mul_nonneg (mul_nonneg (by norm_num) hr.1) ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ hu_nn _
  have hsplit : ∫ r in (0 : ℝ)..1, H' r =
      (∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) *
        ∫ θ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle θ)) +
      ∫ r in (0 : ℝ)..1, 4 * r * Φ r :=
    intervalIntegral.integral_add
      (hterm1_cont.intervalIntegrable 0 1)
      (hterm2_cont.intervalIntegrable 0 1)
  have hΦ1 : Φ 1 = ∫ θ in (0 : ℝ)..1, u (unitCircle θ) := by simp [Φ]
  linarith

end HardyMaximal
