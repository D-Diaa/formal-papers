module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1

/-!
# Spherical Dirichlet Kernel on T^d, Poisson Summation, and Bessel Function Asymptotics

This module develops the spherical Dirichlet kernel
`D_R(x) = ∑_{|k| ≤ R} e^{2π i ⟨k, x⟩}` on the `d`-dimensional torus `ℝ^d / ℤ^d`,
its Fourier–Bessel representation via Poisson summation and the Fourier transform of the
Euclidean ball indicator, and the uniform Hankel asymptotic expansion of the Bessel function
`J_ν(t)` with explicit error bounds for `t ≥ 1`.

## Main definitions
- `latticePoint`: the canonical embedding `ℤ^d ↪ EuclideanSpace ℝ (Fin d)`.
- `latticeBall`: the finite set of integer lattice points in the closed Euclidean ball of
  radius `R`.
- `sphericalDirichletKernel`: the spherical Dirichlet kernel `D_R(x)`.
- `besselJ`: the Bessel function of the first kind `J_ν(t)` via Poisson's integral
  representation for `ν > -1/2`.
- `ballFourierKernel`: the radial Fourier transform of the indicator of the closed ball of
  radius `R`, given by `(R / ‖ξ‖)^(d/2) J_{d/2}(2π R ‖ξ‖)` for `ξ ≠ 0`.
- `hankelRemainderBound`: explicit closed-form constant `C(ν)` for the `O(t^{-3/2})` error
  in Hankel's asymptotic formula.

## Main theorems
- `sphericalDirichletKernel_periodic`: `ℤ^d`-periodicity of `D_R`.
- `fourierIntegral_closedBall_eq_ballFourierKernel`: exact Fourier–Bessel identity for the
  closed Euclidean ball in `ℝ^d`.
- `poissonSummation_smoothedDirichlet`: Poisson summation for the Gaussian-smoothed
  spherical Dirichlet kernel.
- `tendsto_poissonBesselSum_eq_sphericalDirichletKernel`: recovery of `D_R(x)` as the
  Gaussian-regularized Bessel–Poisson series limit as `σ → 0⁺` for non-resonant radii.
- `besselJ_hankel_integral`: Hankel contour-integral representation of `J_ν(t)`.
- `besselJ_hankel_asymptotic`: uniform Hankel asymptotic expansion of `J_ν(t)` for `t ≥ 1`
  with explicit `t^{-3/2}` remainder bound.
-/

@[expose] public section

open scoped Real FourierTransform
open MeasureTheory

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet

/-! ### Gaussian-Regularized Poisson-Bessel Convergence to the Spherical Dirichlet Kernel -/

/-- For any non-resonant radius `R > 0` (no integer lattice point on the sphere `‖k‖ = R`),
the Gaussian-regularized Fourier–Bessel Poisson series converges to the spherical Dirichlet
kernel `D_R(x)` as `σ → 0⁺`. -/
theorem tendsto_poissonBesselSum_eq_sphericalDirichletKernel (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (hR_nonres : ∀ k : Fin d → ℤ, ‖latticePoint k‖ ≠ R)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun σ => ∑' m : Fin d → ℤ,
        (ballFourierKernel d R (x + latticePoint m) : ℂ) *
          (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sphericalDirichletKernel d R x)) := by
  have h_eq : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∑' m : Fin d → ℤ,
        (ballFourierKernel d R (x + latticePoint m) : ℂ) *
          (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ)) =
      (∑' k : Fin d → ℤ,
        (smoothedBallIndicator d R σ (latticePoint k) : ℂ) *
          (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (poissonSummation_smoothedDirichlet d hd hR hσ x).symm
  refine Filter.Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
  let g : (Fin d → ℤ) → ℂ := fun k =>
    Complex.ofReal (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) *
      (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)
  have hg_tsum : ∑' k : Fin d → ℤ, g k = sphericalDirichletKernel d R x := by
    rw [tsum_eq_sum (s := latticeBall d R)]
    · unfold sphericalDirichletKernel
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : ‖latticePoint k‖ ≤ R := mem_latticeBall_iff.mp hk
      simp [g, hle]
    · intro k hk
      have hgt : ¬ ‖latticePoint k‖ ≤ R := fun h => hk (mem_latticeBall_iff.mpr h)
      simp [g, hgt]
  rw [← hg_tsum]
  let M : ℝ := max (2 * R) 2
  let C : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) * (d.factorial : ℝ)
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  let bound : (Fin d → ℤ) → ℝ := fun k =>
    if k ∈ latticeBall d M then 2 else C * Real.exp (-Real.pi * ‖latticePoint k‖ ^ 2 / 8)
  have hbound_nonneg : ∀ k, 0 ≤ bound k := by
    intro k
    dsimp only [bound]
    split_ifs
    · norm_num
    · exact mul_nonneg hC (Real.exp_nonneg _)
  have hbound_sum : Summable bound := by
    have htail_sum : Summable (fun k : Fin d → ℤ =>
        C * Real.exp (-Real.pi * ‖latticePoint k‖ ^ 2 / 8)) := by
      have h := (summable_exp_neg_latticePoint d (c := Real.pi / 8) (by positivity)).mul_left C
      refine h.congr fun k => ?_
      congr 2
      ring
    have hfin_sum : Summable (fun k : Fin d → ℤ =>
        if k ∈ latticeBall d M then (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := latticeBall d M) (fun k hk => ite_eq_right hk)
    refine Summable.of_nonneg_of_le hbound_nonneg (fun k => ?_) (hfin_sum.add htail_sum)
    dsimp only [bound]
    split_ifs
    · linarith [mul_nonneg hC (Real.exp_nonneg (-Real.pi * ‖latticePoint k‖ ^ 2 / 8))]
    · linarith
  have hg_bound : ∀ k, ‖g k‖ ≤ bound k := by
    intro k
    have hchar : ‖(Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)‖ = 1 :=
      Circle.norm_coe _
    dsimp only [g, bound]
    rw [norm_mul, hchar, mul_one, Complex.norm_real]
    split_ifs with h1 h2
    · norm_num
    · exfalso
      have hleM : ‖latticePoint k‖ ≤ M := le_trans h1 (le_trans (by linarith) (le_max_left _ _))
      exact h2 (mem_latticeBall_iff.mpr hleM)
    · norm_num
    · simp only [Real.norm_eq_abs, abs_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
  have hf_lim : ∀ k, Filter.Tendsto
      (fun σ => (smoothedBallIndicator d R σ (latticePoint k) : ℂ) *
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g k)) := by
    intro k
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_smoothedBallIndicator d hR (latticePoint k) (hR_nonres k))
    exact h1.mul tendsto_const_nhds
  have hf_bound_fin : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ k ∈ latticeBall d M, |smoothedBallIndicator d R σ (latticePoint k)| ≤ 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    have hlim := tendsto_smoothedBallIndicator d hR (latticePoint k) (hR_nonres k)
    have hlt : (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) < 2 := by split_ifs <;> norm_num
    have hgt : -2 < (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h1 := hlim.eventually (gt_mem_nhds hlt)
    have h2 := hlim.eventually (lt_mem_nhds hgt)
    filter_upwards [h1, h2] with σ hσ1 hσ2
    exact abs_le.mpr ⟨hσ2.le, hσ1.le⟩
  have hIoo : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < σ ∧ σ ≤ 1 := by
    have h1 : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < σ := self_mem_nhdsWithin
    have h2 : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with σ hσ1 hσ2
    exact ⟨hσ1, hσ2.le⟩
  have hf_bound : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k,
      ‖(smoothedBallIndicator d R σ (latticePoint k) : ℂ) *
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)‖ ≤ bound k := by
    filter_upwards [hf_bound_fin, hIoo] with σ hfin ⟨hσ_pos, hσ_le⟩ k
    have hchar : ‖(Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)‖ = 1 :=
      Circle.norm_coe _
    rw [norm_mul, hchar, mul_one, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [bound]
    split_ifs with hk
    · exact hfin k hk
    · have hgt : M < ‖latticePoint k‖ := by
        by_contra hle
        exact hk (mem_latticeBall_iff.mpr (not_lt.mp hle))
      obtain ⟨hnonneg, hle⟩ := smoothedBallIndicator_tail_bound d hR hσ_pos hσ_le hgt
      rw [abs_of_nonneg hnonneg]
      exact hle
  exact tendsto_tsum_of_dom hbound_sum hbound_nonneg hg_bound hf_lim hf_bound

/-! ### Hankel Integral Representation and Remainder Estimate Preliminaries for `J_ν(t)` -/

/-- Explicit closed-form constant `C(ν)` for the `O(t^{-3/2})` remainder bound in the
uniform Hankel asymptotic expansion of `J_ν(t)` for `t ≥ 1`. -/
noncomputable def hankelRemainderBound (ν : ℝ) : ℝ :=
  let p : ℝ := max 0 (ν - 3 / 2)
  Real.sqrt (2 / Real.pi) * (|ν - 1 / 2| / (2 * Real.Gamma (ν + 1 / 2))) *
    (2 ^ p * Real.Gamma (ν + 3 / 2) + Real.Gamma (ν + 3 / 2 + p))

/-- Cauchy's theorem applied to the holomorphic integrand `(1 - z)^{ν-1/2}(1 + z)^{ν-1/2} e^{itz}`
on the rectangle `[-1 + ε, 1 - ε] × [0, M]` in the upper half-plane. -/
lemma cauchy_rect_bessel_integrand {ν t ε M : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (_hM : 0 < M) :
    (∫ x in (-1 + ε)..(1 - ε),
      ((1 - (x : ℂ)) ^ (ν - 1 / 2 : ℂ) * (1 + (x : ℂ)) ^ (ν - 1 / 2 : ℂ) *
        Complex.exp (Complex.I * t * x))) -
    (∫ x in (-1 + ε)..(1 - ε),
      ((1 - ((x : ℂ) + M * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        (1 + ((x : ℂ) + M * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        Complex.exp (Complex.I * t * ((x : ℂ) + M * Complex.I)))) +
    Complex.I * (∫ y in (0 : ℝ)..M,
      ((1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I)))) -
    Complex.I * (∫ y in (0 : ℝ)..M,
      ((1 - (((-1 + ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        (1 + (((-1 + ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
        Complex.exp (Complex.I * t * (((-1 + ε : ℝ) : ℂ) + y * Complex.I)))) = 0 := by
  let f : ℂ → ℂ := fun z =>
    (1 - z) ^ ((ν : ℂ) - 1 / 2) * (1 + z) ^ ((ν : ℂ) - 1 / 2) *
      Complex.exp (Complex.I * (t : ℂ) * z)
  let z₀ : ℂ := ((-1 + ε : ℝ) : ℂ)
  let w₀ : ℂ := ((1 - ε : ℝ) : ℂ) + (M : ℂ) * Complex.I
  have hz₀_re : z₀.re = -1 + ε := by simp [z₀]
  have hz₀_im : z₀.im = 0 := by simp [z₀]
  have hw₀_re : w₀.re = 1 - ε := by simp [w₀]
  have hw₀_im : w₀.im = M := by simp [w₀]
  have hdiff : DifferentiableOn ℂ f (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
    intro z hz
    have hre : z.re ∈ Set.Icc (-1 + ε) (1 - ε) := by
      have hmem := hz.1
      rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by linarith)] at hmem
      exact hmem
    have h1 : (1 - z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hre.2]))
    have h2 : (1 + z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hre.1]))
    have hf1 : DifferentiableAt ℂ (fun z : ℂ => (1 - z) ^ ((ν : ℂ) - 1 / 2)) z :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const h1
    have hf2 : DifferentiableAt ℂ (fun z : ℂ => (1 + z) ^ ((ν : ℂ) - 1 / 2)) z :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow_const h2
    have hf3 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * (t : ℂ) * z)) z :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    exact ((hf1.mul hf2).mul hf3).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀ hdiff
  simpa only [f, hz₀_re, hz₀_im, hw₀_re, hw₀_im, smul_eq_mul, Complex.ofReal_zero, zero_mul,
    add_zero] using h

private lemma besselJ_bot_tendsto {ν t : ℝ} (hν : -1 / 2 < ν) :
    Filter.Tendsto
      (fun ε : ℝ => ∫ x in (-1 + ε)..(1 - ε), (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (t * x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (ν - 1 / 2) * Real.cos (t * u))) := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (t * x)
  have hf_meas : Measurable f :=
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).mul
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
  have hpow_le : ∀ {y : ℝ}, 1 ≤ y → y ≤ 2 → y ^ (ν - 1 / 2) ≤ max 1 (2 ^ (ν - 1 / 2)) := by
    intro y hy1 hy2
    rcases le_total 0 (ν - 1 / 2) with h | h
    · exact (Real.rpow_le_rpow (by linarith) hy2 h).trans (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 h).trans (by simp)).trans
        (le_max_left _ _)
  have hf01 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hg : IntegrableOn (fun x : ℝ => max 1 (2 ^ (ν - 1 / 2)) * (1 - x) ^ (ν - 1 / 2))
        (Set.Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have h1 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (ν - 1 / 2)) volume 0 1 := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
          (by linarith)).comp_sub_left (1 : ℝ)
      exact h1.const_mul _
    refine hg.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith) _)]
    calc (1 - x ^ 2) ^ (ν - 1 / 2) * |Real.cos (t * x)|
        ≤ (1 - x ^ 2) ^ (ν - 1 / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.rpow_nonneg (by nlinarith) _)
      _ = (1 - x) ^ (ν - 1 / 2) * (1 + x) ^ (ν - 1 / 2) := by
          rw [mul_one, hfac, Real.mul_rpow (by linarith) (by linarith)]
      _ ≤ (1 - x) ^ (ν - 1 / 2) * max 1 (2 ^ (ν - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (hpow_le (by linarith) (by linarith))
            (Real.rpow_nonneg (by linarith) _)
      _ = max 1 (2 ^ (ν - 1 / 2)) * (1 - x) ^ (ν - 1 / 2) := mul_comm _ _
  have hfm10 : IntervalIntegrable f volume (-1) 0 := by
    have hneg : IntervalIntegrable (fun x => f (0 - x)) volume (-1) 0 := by
      simpa using (hf01.comp_sub_left (0 : ℝ)).symm
    refine hneg.congr fun x _ => ?_
    simp [f, Real.cos_neg]
  have hf : IntervalIntegrable f volume (-1) 1 := hfm10.trans hf01
  let F : ℝ → ℝ := fun y => ∫ x in (-1 : ℝ)..y, f x
  have hF : ContinuousOn F (Set.Icc (-1) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
    rwa [Set.uIcc_of_le (by norm_num)] at h
  have h_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ x in (-1 + ε)..(1 - ε), f x) = F (1 - ε) - F (-1 + ε) := by
    have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with ε hε0 hε1
    have hmem1 : (-1 + ε : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩
    have hmem2 : (1 - ε : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩
    have hi1 : IntervalIntegrable f volume (-1) (-1 + ε) :=
      hf.mono_set (Set.uIcc_subset_uIcc (by simp) hmem1)
    have hi2 : IntervalIntegrable f volume (-1 + ε) (1 - ε) :=
      hf.mono_set (Set.uIcc_subset_uIcc hmem1 hmem2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    dsimp only [F]
    linarith
  refine Filter.Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
  have h_sub : Filter.Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 1 (Set.Icc (-1) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Filter.Tendsto (fun ε : ℝ => 1 - ε) (nhds (0 : ℝ)) (nhds (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with ε hε0 hε1
      have hε0' : (0 : ℝ) < ε := hε0
      exact ⟨by linarith, by linarith⟩
  have h_add : Filter.Tendsto (fun ε : ℝ => -1 + ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (-1) (Set.Icc (-1) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Filter.Tendsto (fun ε : ℝ => -1 + ε) (nhds (0 : ℝ)) (nhds (-1 + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with ε hε0 hε1
      have hε0' : (0 : ℝ) < ε := hε0
      exact ⟨by linarith, by linarith⟩
  have hF1 : Filter.Tendsto (fun ε : ℝ => F (1 - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 1)) :=
    (hF 1 ⟨by norm_num, le_rfl⟩).tendsto.comp h_sub
  have hF2 : Filter.Tendsto (fun ε : ℝ => F (-1 + ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F (-1))) :=
    (hF (-1) ⟨le_rfl, by norm_num⟩).tendsto.comp h_add
  have hF_neg1 : F (-1) = 0 := intervalIntegral.integral_same
  simpa only [hF_neg1, sub_zero, F] using hF1.sub hF2

private lemma besselJ_rect_limit_M {ν t ε : ℝ} (_hν : -1 / 2 < ν) (ht : 0 < t)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ x in (-1 + ε)..(1 - ε), (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (t * x)) =
      2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ),
        ((1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I)))).re := by
  let f : ℂ → ℂ := fun z =>
    (1 - z) ^ ((ν : ℂ) - 1 / 2) * (1 + z) ^ ((ν : ℂ) - 1 / 2) *
      Complex.exp (Complex.I * (t : ℂ) * z)
  let g : ℝ → ℂ := fun y => f (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hbot_cont : ContinuousOn (fun x : ℝ => f (x : ℂ)) (Set.uIcc (-1 + ε) (1 - ε)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro x hx
    have h1 : (1 - (x : ℂ)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hx.2]))
    have h2 : (1 + (x : ℂ)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hx.1]))
    have hc1 : ContinuousAt (fun x : ℝ => (1 - (x : ℂ)) ^ ((ν : ℂ) - 1 / 2)) x :=
      ContinuousAt.comp (f := fun x : ℝ => 1 - (x : ℂ)) (continuousAt_cpow_const h1)
        (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)
    have hc2 : ContinuousAt (fun x : ℝ => (1 + (x : ℂ)) ^ ((ν : ℂ) - 1 / 2)) x :=
      ContinuousAt.comp (f := fun x : ℝ => 1 + (x : ℂ)) (continuousAt_cpow_const h2)
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
    have hc3 : ContinuousAt (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) x :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hbot_re : (∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)).re =
      ∫ x in (-1 + ε)..(1 - ε), (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (t * x) := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hbot_cont.intervalIntegrable (μ := volume))
    change Complex.reCLM (∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have h2x : 0 ≤ 1 + x := by linarith [hx.1]
    have hcp1 : (1 - (x : ℂ)) ^ ((ν : ℂ) - 1 / 2) = (((1 - x) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
      have : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_cpow h1x]; push_cast; rfl
    have hcp2 : (1 + (x : ℂ)) ^ ((ν : ℂ) - 1 / 2) = (((1 + x) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
      have : (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_cpow h2x]; push_cast; rfl
    have hmul : (1 - x) ^ (ν - 1 / 2) * (1 + x) ^ (ν - 1 / 2) = (1 - x ^ 2) ^ (ν - 1 / 2) := by
      rw [← Real.mul_rpow h1x h2x]
      congr 1
      ring
    have hexp : (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re = Real.cos (t * x) := by
      have : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    change (f (x : ℂ)).re = _
    simp only [f, hcp1, hcp2, ← Complex.ofReal_mul, hmul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hexp]
  have harg_ne_pi : ∀ w : ℂ, 0 < w.re → w.arg ≠ Real.pi := by
    intro w hw hpi
    have hlt : w.re < 0 := (Complex.arg_eq_pi_iff.mp hpi).1
    linarith
  have hleft_eq_conj : ∀ y : ℝ,
      f (((-1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) = starRingEnd ℂ (g y) := by
    intro y
    let z : ℂ := ((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := ((-1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have h1w : 1 - w = starRingEnd ℂ (1 + z) := by
      simp only [z, w, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have h2w : 1 + w = starRingEnd ℂ (1 - z) := by
      simp only [z, w, map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hexpw : Complex.I * (t : ℂ) * w = starRingEnd ℂ (Complex.I * (t : ℂ) * z) := by
      simp only [z, w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hre1 : 0 < (1 + z).re := by simp [z]; linarith
    have hre2 : 0 < (1 - z).re := by simp [z]; linarith
    have hconj_exp : starRingEnd ℂ ((ν : ℂ) - 1 / 2) = (ν : ℂ) - 1 / 2 := by
      apply Complex.ext <;> simp
    change (1 - w) ^ ((ν : ℂ) - 1 / 2) * (1 + w) ^ ((ν : ℂ) - 1 / 2) *
        Complex.exp (Complex.I * (t : ℂ) * w) =
      starRingEnd ℂ ((1 - z) ^ ((ν : ℂ) - 1 / 2) * (1 + z) ^ ((ν : ℂ) - 1 / 2) *
        Complex.exp (Complex.I * (t : ℂ) * z))
    rw [h1w, h2w, hexpw,
      Complex.conj_cpow (1 + z) _ (harg_ne_pi _ hre1),
      Complex.conj_cpow (1 - z) _ (harg_ne_pi _ hre2),
      hconj_exp, Complex.exp_conj, map_mul, map_mul]
    ring
  have hg_cont : Continuous g := by
    have h1 : ∀ y : ℝ, (1 - (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ∈ Complex.slitPlane :=
      fun y => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have h2 : ∀ y : ℝ, (1 + (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ∈ Complex.slitPlane :=
      fun y => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hc_z : Continuous (fun y : ℝ => ((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc1 : Continuous (fun y : ℝ =>
        (1 - (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ ((ν : ℂ) - 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (f := fun y : ℝ => 1 - (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (continuousAt_cpow_const (h1 y)) (continuous_const.sub hc_z).continuousAt
    have hc2 : Continuous (fun y : ℝ =>
        (1 + (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ ((ν : ℂ) - 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (f := fun y : ℝ => 1 + (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (continuousAt_cpow_const (h2 y)) (continuous_const.add hc_z).continuousAt
    have hc3 : Continuous (fun y : ℝ =>
        Complex.exp (Complex.I * (t : ℂ) * (((1 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
      Complex.continuous_exp.comp (continuous_const.mul hc_z)
    exact (hc1.mul hc2).mul hc3
  have hcauchy_re : ∀ M : ℝ, 0 < M →
      (∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)).re =
        (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)).re +
          2 * (-Complex.I * ∫ y in (0 : ℝ)..M, g y).re := by
    intro M hM
    have hrect := cauchy_rect_bessel_integrand (ν := ν) (t := t) hε hε1 hM
    have hL : (∫ y in (0 : ℝ)..M, f (((-1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        starRingEnd ℂ (∫ y in (0 : ℝ)..M, g y) := by
      have hcongr : (∫ y in (0 : ℝ)..M, f (((-1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in (0 : ℝ)..M, starRingEnd ℂ (g y) :=
        intervalIntegral.integral_congr fun y _ => hleft_eq_conj y
      rw [hcongr]
      exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 M)
    have hB : (∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)) =
        (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)) +
          (-Complex.I * (∫ y in (0 : ℝ)..M, g y) +
            Complex.I * starRingEnd ℂ (∫ y in (0 : ℝ)..M, g y)) := by
      change (∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)) -
        (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..M, g y) -
        Complex.I * (∫ y in (0 : ℝ)..M, f (((-1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 at hrect
      rw [hL] at hrect
      linear_combination hrect
    rw [hB, Complex.add_re, Complex.add_re]
    congr 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  let p : ℝ := max 0 (ν - 1 / 2)
  let C₁ : ℝ := max 1 (ε ^ (ν - 1 / 2))
  have hp_nonneg : 0 ≤ p := le_max_left 0 _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hf_bound : ∀ (x y : ℝ), x ∈ Set.Icc (-1 + ε) (1 - ε) → 0 ≤ y →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C₁ ^ 2 * (2 + y) ^ (2 * p) * Real.exp (-t * y) := by
    intro x y hx hy
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hrpow_bound : ∀ w : ℂ, ε ≤ ‖w‖ → ‖w‖ ≤ 2 + y →
        ‖w ^ ((ν : ℂ) - 1 / 2)‖ ≤ C₁ * (2 + y) ^ p := by
      intro w hεw hw2
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hε hεw))
      have hnorm_cpow : ‖w ^ ((ν : ℂ) - 1 / 2)‖ = ‖w‖ ^ (ν - 1 / 2) := by
        rw [Complex.norm_cpow_of_ne_zero hw_ne]
        simp
      rw [hnorm_cpow]
      by_cases hsign : 0 ≤ ν - 1 / 2
      · have hp_eq : p = ν - 1 / 2 := max_eq_right hsign
        rw [hp_eq]
        calc ‖w‖ ^ (ν - 1 / 2)
            ≤ (2 + y) ^ (ν - 1 / 2) := Real.rpow_le_rpow (norm_nonneg w) hw2 hsign
          _ = 1 * (2 + y) ^ (ν - 1 / 2) := (one_mul _).symm
          _ ≤ C₁ * (2 + y) ^ (ν - 1 / 2) :=
              mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg (by linarith) _)
      · push Not at hsign
        have hp_eq : p = 0 := max_eq_left hsign.le
        rw [hp_eq, Real.rpow_zero, mul_one]
        calc ‖w‖ ^ (ν - 1 / 2)
            ≤ ε ^ (ν - 1 / 2) := Real.rpow_le_rpow_of_nonpos hε hεw hsign.le
          _ ≤ C₁ := le_max_right 1 _
    have h1_lo : ε ≤ ‖1 - z‖ := by
      calc ε ≤ 1 - x := by linarith [hx.2]
        _ = (1 - z).re := by simp [z]
        _ ≤ |(1 - z).re| := le_abs_self _
        _ ≤ ‖1 - z‖ := Complex.abs_re_le_norm (1 - z)
    have h1_hi : ‖1 - z‖ ≤ 2 + y := by
      have : 1 - z = ((1 - x : ℝ) : ℂ) + (-(y : ℂ) * Complex.I) := by simp [z]; ring
      rw [this]
      calc ‖((1 - x : ℝ) : ℂ) + (-(y : ℂ) * Complex.I)‖
          ≤ ‖((1 - x : ℝ) : ℂ)‖ + ‖-(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |1 - x| + |y| := by
            rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 + y := by
            rw [abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg hy]
            linarith [hx.1]
    have h2_lo : ε ≤ ‖1 + z‖ := by
      calc ε ≤ 1 + x := by linarith [hx.1]
        _ = (1 + z).re := by simp [z]
        _ ≤ |(1 + z).re| := le_abs_self _
        _ ≤ ‖1 + z‖ := Complex.abs_re_le_norm (1 + z)
    have h2_hi : ‖1 + z‖ ≤ 2 + y := by
      have : 1 + z = ((1 + x : ℝ) : ℂ) + ((y : ℂ) * Complex.I) := by simp [z]; ring
      rw [this]
      calc ‖((1 + x : ℝ) : ℂ) + ((y : ℂ) * Complex.I)‖
          ≤ ‖((1 + x : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |1 + x| + |y| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 + y := by
            rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg hy]
            linarith [hx.2]
    have hexp_norm : ‖Complex.exp (Complex.I * (t : ℂ) * z)‖ = Real.exp (-t * y) := by
      rw [Complex.norm_exp]
      congr 1
      simp [z]
    have hb1 := hrpow_bound (1 - z) h1_lo h1_hi
    have hb2 := hrpow_bound (1 + z) h2_lo h2_hi
    have hmul_rpow : (2 + y) ^ p * (2 + y) ^ p = (2 + y) ^ (2 * p) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < 2 + y)]
      congr 1
      ring
    change ‖(1 - z) ^ ((ν : ℂ) - 1 / 2) * (1 + z) ^ ((ν : ℂ) - 1 / 2) *
      Complex.exp (Complex.I * (t : ℂ) * z)‖ ≤ _
    rw [norm_mul, norm_mul, hexp_norm]
    have hprod : ‖(1 - z) ^ ((ν : ℂ) - 1 / 2)‖ * ‖(1 + z) ^ ((ν : ℂ) - 1 / 2)‖ ≤
        C₁ ^ 2 * (2 + y) ^ (2 * p) := by
      calc ‖(1 - z) ^ ((ν : ℂ) - 1 / 2)‖ * ‖(1 + z) ^ ((ν : ℂ) - 1 / 2)‖
          ≤ (C₁ * (2 + y) ^ p) * (C₁ * (2 + y) ^ p) :=
            mul_le_mul hb1 hb2 (norm_nonneg _)
              (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by linarith) _))
        _ = C₁ ^ 2 * ((2 + y) ^ p * (2 + y) ^ p) := by ring
        _ = C₁ ^ 2 * (2 + y) ^ (2 * p) := by rw [hmul_rpow]
    exact mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
  have hdecay : ∀ b : ℝ, 0 < b →
      Filter.Tendsto (fun y : ℝ => (2 + y) ^ (2 * p) * Real.exp (-b * y)) Filter.atTop (nhds 0)
          := by
    intro b hb
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p) b hb).comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (2 : ℝ) Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun y : ℝ => Real.exp (2 * b) *
        ((2 + y) ^ (2 * p) * Real.exp (-b * (2 + y))))
        Filter.atTop (nhds (Real.exp (2 * b) * 0)) :=
      h1.const_mul (Real.exp (2 * b))
    rw [mul_zero] at h2
    refine h2.congr fun y => ?_
    calc Real.exp (2 * b) * ((2 + y) ^ (2 * p) * Real.exp (-b * (2 + y)))
        = (2 + y) ^ (2 * p) * (Real.exp (2 * b) * Real.exp (-b * (2 + y))) := by ring
      _ = (2 + y) ^ (2 * p) * Real.exp (2 * b + -b * (2 + y)) := by rw [← Real.exp_add]
      _ = (2 + y) ^ (2 * p) * Real.exp (-b * y) := by congr 2; ring
  have htop_tendsto : Filter.Tendsto
      (fun M : ℝ => (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)).re)
      Filter.atTop (nhds 0) := by
    have hdom_tendsto : Filter.Tendsto
        (fun M : ℝ => C₁ ^ 2 * (2 + M) ^ (2 * p) * Real.exp (-t * M) * |(1 - ε) - (-1 + ε)|)
        Filter.atTop (nhds 0) := by
      have h := ((hdecay t ht).const_mul (C₁ ^ 2)).mul_const |(1 - ε) - (-1 + ε)|
      simp only [mul_zero, zero_mul] at h
      exact h.congr fun M => by ring
    refine squeeze_zero_norm' ?_ hdom_tendsto
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
    rw [Real.norm_eq_abs]
    calc |(∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)).re|
        ≤ ‖∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ C₁ ^ 2 * (2 + M) ^ (2 * p) * Real.exp (-t * M) * |(1 - ε) - (-1 + ε)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
          rw [Set.uIoc_of_le (by linarith)] at hx
          exact hf_bound x M ⟨hx.1.le, hx.2⟩ hM
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hhalf := hdecay (t / 2) (half_pos ht)
    have hev : ∀ᶠ y in Filter.atTop, (2 + y) ^ (2 * p) * Real.exp (-(t / 2) * y) < 1 :=
      hhalf.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R₀, hR₀⟩ := hev
    let R₁ : ℝ := max R₀ 0
    let K : ℝ := C₁ ^ 2 * max 1 ((2 + R₁) ^ (2 * p))
    have hdom : IntegrableOn (fun y : ℝ => K * Real.exp (-(t / 2) * y)) (Set.Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (half_pos ht)).const_mul K
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have h1x : (1 - ε) ∈ Set.Icc (-1 + ε) (1 - ε) := ⟨by linarith, le_rfl⟩
    have hfg := hf_bound (1 - ε) y h1x hy0
    have hsplit : Real.exp (-t * y) = Real.exp (-(t / 2) * y) * Real.exp (-(t / 2) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpoly : (2 + y) ^ (2 * p) * Real.exp (-(t / 2) * y) ≤ max 1 ((2 + R₁) ^ (2 * p)) := by
      by_cases hyR : R₁ ≤ y
      · exact (hR₀ y (le_trans (le_max_left R₀ 0) hyR)).le.trans (le_max_left 1 _)
      · push Not at hyR
        have h1 : (2 + y) ^ (2 * p) ≤ (2 + R₁) ^ (2 * p) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have h2 : Real.exp (-(t / 2) * y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc (2 + y) ^ (2 * p) * Real.exp (-(t / 2) * y)
            ≤ (2 + R₁) ^ (2 * p) * 1 :=
              mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)
          _ = (2 + R₁) ^ (2 * p) := mul_one _
          _ ≤ max 1 ((2 + R₁) ^ (2 * p)) := le_max_right 1 _
    calc ‖g y‖
        ≤ C₁ ^ 2 * (2 + y) ^ (2 * p) * Real.exp (-t * y) := hfg
      _ = C₁ ^ 2 * ((2 + y) ^ (2 * p) * Real.exp (-(t / 2) * y)) * Real.exp (-(t / 2) * y) := by
          rw [hsplit]; ring
      _ ≤ K * Real.exp (-(t / 2) * y) := by
          dsimp only [K]
          gcongr
  have hright_tendsto : Filter.Tendsto (fun M : ℝ => ∫ y in (0 : ℝ)..M, g y)
      Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ), g y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int Filter.tendsto_id
  have hrhs_tendsto : Filter.Tendsto
      (fun M : ℝ => (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)).re +
        2 * (-Complex.I * ∫ y in (0 : ℝ)..M, g y).re)
      Filter.atTop (nhds (0 + 2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ), g y).re)) :=
    htop_tendsto.add
      (((Complex.continuous_re.tendsto _).comp
        (hright_tendsto.const_mul (-Complex.I))).const_mul 2)
  have hconst_tendsto : Filter.Tendsto
      (fun M : ℝ => (∫ x in (-1 + ε)..(1 - ε), f ((x : ℂ) + (M : ℂ) * Complex.I)).re +
        2 * (-Complex.I * ∫ y in (0 : ℝ)..M, g y).re)
      Filter.atTop (nhds ((∫ x in (-1 + ε)..(1 - ε), f (x : ℂ)).re)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    exact hcauchy_re M hM
  have heq := tendsto_nhds_unique hconst_tendsto hrhs_tendsto
  rw [zero_add] at heq
  rw [← hbot_re, heq]

private lemma besselJ_right_tendsto {ν t : ℝ} (hν : -1 / 2 < ν) (ht : 0 < t) :
    Filter.Tendsto
      (fun ε : ℝ => ∫ y in Set.Ioi (0 : ℝ),
        ((1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in Set.Ioi (0 : ℝ),
        ((y : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
          (2 : ℂ) ^ (ν - 1 / 2 : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t - t * y)))) := by
  set a : ℝ := ν - 1 / 2
  have ha_gt : -1 < a := by simp only [a]; linarith
  have ha_cast : ((ν : ℂ) - 1 / 2) = (a : ℂ) := by simp [a]
  have hcpow_mul : ∀ {r : ℝ} (_ : 0 < r) {z : ℂ} (_ : z ≠ 0) (c : ℂ),
      ((r : ℂ) * z) ^ c = (r : ℂ) ^ c * z ^ c := by
    intro r hr z hz c
    have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
    rw [Complex.cpow_def_of_ne_zero hrz,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
    congr 2
    rw [Complex.log, Complex.log, Complex.log, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le,
      Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz), Complex.arg_real_mul z hr,
      Complex.arg_ofReal_of_nonneg hr.le]
    push_cast
    ring
  have hint_gamma : ∀ {s : ℝ} (_ : 0 < s),
      IntegrableOn (fun y : ℝ => Real.exp (-t * y) * y ^ (s - 1)) (Set.Ioi 0) := by
    intro s hs
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hs
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1 ⊢
    have h2 := h1.comp_mul_left' ht.ne'
    have h3 := h2.const_mul ((t ^ (s - 1))⁻¹)
    refine h3.congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : 0 < y
    · have hty : 0 < t * y := mul_pos ht hy
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hty)]
      rw [Real.mul_rpow ht.le hy.le]
      have htpow : t ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp [htpow]
    · have hty : ¬ 0 < t * y := fun h => hy (pos_of_mul_pos_right h ht.le)
      simp [Set.mem_Ioi, hy, hty]
  simp_rw [ha_cast]
  let F : ℝ → ℝ → ℂ := fun ε y =>
    (1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ) *
      (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ) *
      Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I))
  let G : ℝ → ℂ := fun y =>
    (y : ℂ) ^ (a : ℂ) * Complex.exp (-Complex.I * (a : ℂ) * (Real.pi / 2)) *
      (2 : ℂ) ^ (a : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (a : ℂ) *
      Complex.exp (Complex.I * t - t * y)
  let p : ℝ := max 0 a
  have hp_nonneg : 0 ≤ p := le_max_left 0 a
  let bound : ℝ → ℝ := fun y =>
    Real.exp (-t * y) * y ^ a +
      4 ^ (2 * p) * (Real.exp (-t * y) * y ^ (0 : ℝ)) +
      4 ^ (2 * p) * (Real.exp (-t * y) * y ^ (2 * p))
  have hIoo : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < 1 := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with ε hε1 hε2
    exact ⟨hε1, hε2⟩
  have hF_meas : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hIoo] with ε ⟨hε0, hε1⟩
    have hcont : Continuous (F ε) := by
      have h1 : Continuous (fun y : ℝ => (1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ)) :=
        Continuous.cpow (by fun_prop) continuous_const fun y =>
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have h2 : Continuous (fun y : ℝ => (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ)) :=
        Continuous.cpow (by fun_prop) continuous_const fun y =>
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have h3 : Continuous (fun y : ℝ =>
          Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I))) := by
        fun_prop
      exact (h1.mul h2).mul h3
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F ε y‖ ≤ bound y := by
    filter_upwards [hIoo] with ε ⟨hε0, hε1⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Set.mem_Ioi] at hy
    set z1 : ℂ := 1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)
    set z2 : ℂ := 1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)
    have hz1_re : z1.re = ε := by simp [z1]
    have hz1_im : z1.im = -y := by simp [z1]
    have hz2_re : z2.re = 2 - ε := by simp [z2]; ring
    have hz2_im : z2.im = y := by simp [z2]
    have hz1_ne : z1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz1_re; linarith
    have hz2_ne : z2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz2_re; linarith
    have hz1_ge : y ≤ ‖z1‖ := by
      have h := Complex.abs_im_le_norm z1
      rw [hz1_im, abs_neg, abs_of_pos hy] at h
      exact h
    have hz1_le : ‖z1‖ ≤ 2 + y := by
      have hdecomp : z1 = (ε : ℂ) - (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz1_re, hz1_im]
      calc ‖z1‖ = ‖(ε : ℂ) - (y : ℂ) * Complex.I‖ := by rw [hdecomp]
        _ ≤ ‖(ε : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = ε + y := by simp [abs_of_pos hε0, abs_of_pos hy]
        _ ≤ 2 + y := by linarith
    have hz2_ge : 1 ≤ ‖z2‖ := by
      have h := Complex.abs_re_le_norm z2
      rw [hz2_re, abs_of_pos (by linarith)] at h
      linarith
    have hz2_le : ‖z2‖ ≤ 2 + y := by
      have hdecomp : z2 = ((2 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz2_re, hz2_im]
      calc ‖z2‖ = ‖((2 - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by rw [hdecomp]
        _ ≤ ‖((2 - ε : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (2 - ε) + y := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 - ε)]
          simp [abs_of_pos hy]
        _ ≤ 2 + y := by linarith
    have hnorm1 : ‖z1 ^ (a : ℂ)‖ = ‖z1‖ ^ a := by
      rw [Complex.norm_cpow_of_ne_zero hz1_ne]
      simp
    have hnorm2 : ‖z2 ^ (a : ℂ)‖ = ‖z2‖ ^ a := by
      rw [Complex.norm_cpow_of_ne_zero hz2_ne]
      simp
    have hnorm3 : ‖Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I))‖ =
        Real.exp (-t * y) := by
      rw [Complex.norm_exp]
      congr 1
      simp
    have hprod_le : ‖z1‖ ^ a * ‖z2‖ ^ a ≤ y ^ a + 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by
      by_cases ha : a ≤ 0
      · have h1 : ‖z1‖ ^ a ≤ y ^ a := Real.rpow_le_rpow_of_nonpos hy hz1_ge ha
        have h2 : ‖z2‖ ^ a ≤ 1 := by
          calc ‖z2‖ ^ a ≤ (1 : ℝ) ^ a := Real.rpow_le_rpow_of_nonpos one_pos hz2_ge ha
            _ = 1 := Real.one_rpow a
        have hnonneg : 0 ≤ 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by positivity
        nlinarith [Real.rpow_nonneg (norm_nonneg z1) a, Real.rpow_nonneg (norm_nonneg z2) a]
      · push Not at ha
        have hp_eq : p = a := max_eq_right ha.le
        have h1 : ‖z1‖ ^ a ≤ (2 + y) ^ a := Real.rpow_le_rpow (norm_nonneg z1) hz1_le ha.le
        have h2 : ‖z2‖ ^ a ≤ (2 + y) ^ a := Real.rpow_le_rpow (norm_nonneg z2) hz2_le ha.le
        have h3 : (2 + y) ^ a * (2 + y) ^ a = (2 + y) ^ (2 * p) := by
          rw [← Real.rpow_add (by linarith), hp_eq, two_mul]
        have h4 : (2 + y) ^ (2 * p) ≤ 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by
          by_cases hy2 : y ≤ 2
          · calc (2 + y) ^ (2 * p) ≤ 4 ^ (2 * p) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              _ ≤ 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by
                have : 0 ≤ y ^ (2 * p) := Real.rpow_nonneg hy.le _
                nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (2 * p)]
          · push Not at hy2
            calc (2 + y) ^ (2 * p) ≤ (2 * y) ^ (2 * p) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              _ = 2 ^ (2 * p) * y ^ (2 * p) := Real.mul_rpow (by norm_num) hy.le
              _ ≤ 4 ^ (2 * p) * y ^ (2 * p) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith))
                  (Real.rpow_nonneg hy.le _)
              _ ≤ 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by
                nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (2 * p)]
        have hya : 0 ≤ y ^ a := Real.rpow_nonneg hy.le a
        calc ‖z1‖ ^ a * ‖z2‖ ^ a ≤ (2 + y) ^ a * (2 + y) ^ a :=
              mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg z2) a)
                (Real.rpow_nonneg (by linarith) a)
          _ = (2 + y) ^ (2 * p) := h3
          _ ≤ 4 ^ (2 * p) * (1 + y ^ (2 * p)) := h4
          _ ≤ y ^ a + 4 ^ (2 * p) * (1 + y ^ (2 * p)) := by linarith
    have hnormF : ‖F ε y‖ = ‖z1‖ ^ a * ‖z2‖ ^ a * Real.exp (-t * y) := by
      simp only [F, norm_mul]
      rw [hnorm1, hnorm2, hnorm3]
    rw [hnormF]
    have hbound_eq : bound y = (y ^ a + 4 ^ (2 * p) * (1 + y ^ (2 * p))) * Real.exp (-t * y) := by
      simp only [bound, Real.rpow_zero, mul_one]
      ring
    rw [hbound_eq]
    exact mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-t * y) * y ^ a)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      simpa [IntegrableOn, add_sub_cancel_right] using hint_gamma (s := a + 1) (by linarith)
    have h2 : Integrable (fun y : ℝ => 4 ^ (2 * p) * (Real.exp (-t * y) * y ^ (0 : ℝ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have := (hint_gamma (s := 1) one_pos).const_mul (4 ^ (2 * p))
      simpa [sub_self] using this
    have h3 : Integrable (fun y : ℝ => 4 ^ (2 * p) * (Real.exp (-t * y) * y ^ (2 * p)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have := (hint_gamma (s := 2 * p + 1) (by linarith)).const_mul (4 ^ (2 * p))
      simpa [add_sub_cancel_right] using this
    exact (h1.add h2).add h3
  have h_lim : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Filter.Tendsto (fun ε => F ε y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Set.mem_Ioi] at hy
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h1_base : Filter.Tendsto
        (fun ε : ℝ => 1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I))
        (nhds 0) (nhds ((y : ℂ) * (-Complex.I))) := by
      have hcont : Continuous (fun ε : ℝ => 1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) := by
        fun_prop
      simpa [mul_neg] using hcont.tendsto 0
    have h1_slit : (y : ℂ) * (-Complex.I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hy.ne']))
    have h1 : Filter.Tendsto
        (fun ε : ℝ => (1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ))
        (nhds 0) (nhds ((y : ℂ) ^ (a : ℂ) *
          Complex.exp (-Complex.I * (a : ℂ) * (Real.pi / 2)))) := by
      have h1' : Filter.Tendsto
          (fun ε : ℝ => (1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ))
          (nhds 0) (nhds (((y : ℂ) * (-Complex.I)) ^ (a : ℂ))) :=
        (continuousAt_cpow_const (b := (a : ℂ)) h1_slit).tendsto.comp h1_base
      convert h1' using 2
      rw [hcpow_mul hy (neg_ne_zero.mpr Complex.I_ne_zero) (a : ℂ)]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log]
      rw [norm_neg, Complex.norm_I, Real.log_one, Complex.arg_neg_I]
      congr 1
      push_cast
      ring
    have h2_base : Filter.Tendsto
        (fun ε : ℝ => 1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I))
        (nhds 0) (nhds (((2 : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ) / 2))) := by
      have hcont : Continuous (fun ε : ℝ => 1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) := by
        fun_prop
      have h := hcont.tendsto 0
      convert h using 2
      simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have h2_slit : ((2 : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num [Complex.add_re, Complex.mul_re]))
    have h2 : Filter.Tendsto
        (fun ε : ℝ => (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ))
        (nhds 0) (nhds ((2 : ℂ) ^ (a : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (a : ℂ))) := by
      have h2' : Filter.Tendsto
          (fun ε : ℝ => (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (a : ℂ))
          (nhds 0) (nhds ((((2 : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ) / 2)) ^ (a : ℂ))) :=
        (continuousAt_cpow_const (b := (a : ℂ)) h2_slit).tendsto.comp h2_base
      convert h2' using 2
      have hw_ne : (1 + Complex.I * (y : ℂ) / 2) ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
      rw [hcpow_mul (by norm_num : (0 : ℝ) < 2) hw_ne (a : ℂ)]
      norm_num
    have h3 : Filter.Tendsto
        (fun ε : ℝ => Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I)))
        (nhds 0) (nhds (Complex.exp (Complex.I * t - t * y))) := by
      have hcont : Continuous (fun ε : ℝ =>
          Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I))) := by
        fun_prop
      have h := hcont.tendsto 0
      convert h using 2
      simp only [sub_zero, Complex.ofReal_one]
      ring_nf
      simp [Complex.I_sq]
      ring_nf
    have hmul := (h1.mul h2).mul h3
    convert hmul using 1
    simp only [G]
    ring_nf
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound hbound_int h_lim

private lemma besselJ_right_change_var {ν t : ℝ} (_hν : -1 / 2 < ν) (ht : 0 < t) :
    -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
      ((y : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
        (2 : ℂ) ^ (ν - 1 / 2 : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (ν - 1 / 2 : ℂ) *
        Complex.exp (Complex.I * t - t * y))) =
      (((2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2)) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (t - ν * Real.pi / 2 - Real.pi / 4)) *
          ∫ x in Set.Ioi (0 : ℝ),
            ((x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
              (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ))) := by
  let f : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
      (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h2_cpow : (2 : ℂ) ^ (ν - 1 / 2 : ℂ) = ((2 ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  have h_int :
      (∫ y in Set.Ioi (0 : ℝ),
        ((y : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
          (2 : ℂ) ^ (ν - 1 / 2 : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t - t * y))) =
      (((2 ^ (ν - 1 / 2) * t ^ (-(ν - 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
        Complex.exp (Complex.I * t)) *
      (∫ y in Set.Ioi (0 : ℝ), f (t * y)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy_pos : 0 < y := hy
    have hty_pos : 0 < t * y := mul_pos ht hy_pos
    have hy_cpow : (y : ℂ) ^ (ν - 1 / 2 : ℂ) =
        ((t ^ (-(ν - 1 / 2)) : ℝ) : ℂ) * ((t * y : ℝ) : ℂ) ^ (ν - 1 / 2 : ℂ) := by
      have hreal : y ^ (ν - 1 / 2) = t ^ (-(ν - 1 / 2)) * (t * y) ^ (ν - 1 / 2) := by
        rw [Real.mul_rpow ht.le hy_pos.le, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
          Real.rpow_zero, one_mul]
      rw [show (ν - 1 / 2 : ℂ) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hy_pos.le, ← Complex.ofReal_cpow hty_pos.le, ← Complex.ofReal_mul,
        hreal]
    have hfrac : 1 + Complex.I * (y : ℂ) / 2 =
        1 + Complex.I * ((t * y : ℝ) : ℂ) / (2 * (t : ℂ)) := by
      push_cast
      field_simp [ht_ne]
    have hexp_ty : Complex.exp (Complex.I * t - t * y) =
        Complex.exp (Complex.I * t) * Complex.exp (-((t * y : ℝ) : ℂ)) := by
      rw [sub_eq_add_neg, Complex.exp_add]
      push_cast
      rfl
    dsimp only [f]
    rw [hy_cpow, h2_cpow, hfrac, hexp_ty]
    push_cast
    ring
  rw [h_int, MeasureTheory.integral_comp_mul_left_Ioi f 0 ht]
  simp only [mul_zero, Complex.real_smul]
  have ht_pow : t ^ (-(ν - 1 / 2)) * t⁻¹ = t ^ (-(ν + 1 / 2)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1
    ring
  have hnegI : -Complex.I = Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) := by
    rw [show -Complex.I * ((Real.pi : ℂ) / 2) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hexp :
      -Complex.I * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
        Complex.exp (Complex.I * t) =
      Complex.exp (Complex.I * (t - ν * Real.pi / 2 - Real.pi / 4)) := by
    nth_rw 1 [hnegI]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hmul :
      -Complex.I * ((((2 ^ (ν - 1 / 2) * t ^ (-(ν - 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
        Complex.exp (Complex.I * t)) * ((t⁻¹ : ℝ) : ℂ)) =
      (((2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t - ν * Real.pi / 2 - Real.pi / 4)) := by
    rw [← hexp, ← ht_pow]
    push_cast
    ring
  calc
    -Complex.I * ((((2 ^ (ν - 1 / 2) * t ^ (-(ν - 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
        Complex.exp (Complex.I * t)) * (((t⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ), f x))
      = (-Complex.I * ((((2 ^ (ν - 1 / 2) * t ^ (-(ν - 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
          Complex.exp (Complex.I * t)) * ((t⁻¹ : ℝ) : ℂ))) *
        ∫ x in Set.Ioi (0 : ℝ), f x := by ring
    _ = (((2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2)) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (t - ν * Real.pi / 2 - Real.pi / 4)) *
          ∫ x in Set.Ioi (0 : ℝ), f x) := by rw [hmul]; ring

/-- Hankel's Laplace-type integral representation of `J_ν(t)` for `ν > -1/2` and `t > 0`,
obtained by deforming Poisson's integral onto vertical rays in the upper half-plane. -/
theorem besselJ_hankel_integral {ν t : ℝ} (hν : -1 / 2 < ν) (ht : 0 < t) :
    besselJ ν t =
      Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) *
        (Complex.exp (Complex.I * (t - ν * Real.pi / 2 - Real.pi / 4)) *
          ∫ x in Set.Ioi (0 : ℝ),
            ((x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
              (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ))).re := by
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ x in (-1 + ε)..(1 - ε), (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (t * x)) =
        2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ),
          ((1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
            (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
            Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I)))).re := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with ε hε hε1
    exact besselJ_rect_limit_M hν ht hε hε1
  have hlim_rhs : Filter.Tendsto
      (fun ε : ℝ => 2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ),
        ((1 - (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          (1 + (((1 - ε : ℝ) : ℂ) + y * Complex.I)) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t * (((1 - ε : ℝ) : ℂ) + y * Complex.I)))).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ),
        ((y : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
          (2 : ℂ) ^ (ν - 1 / 2 : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (ν - 1 / 2 : ℂ) *
          Complex.exp (Complex.I * t - t * y))).re)) := by
    have hcont : Continuous (fun z : ℂ => (2 : ℝ) * (-Complex.I * z).re) :=
      continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id))
    exact (hcont.tendsto _).comp (besselJ_right_tendsto hν ht)
  have hint_eq :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (ν - 1 / 2) * Real.cos (t * u)) =
        2 * (-Complex.I * ∫ y in Set.Ioi (0 : ℝ),
          ((y : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-Complex.I * (ν - 1 / 2 : ℂ) * (Real.pi / 2)) *
            (2 : ℂ) ^ (ν - 1 / 2 : ℂ) * (1 + Complex.I * (y : ℂ) / 2) ^ (ν - 1 / 2 : ℂ) *
            Complex.exp (Complex.I * t - t * y))).re :=
    tendsto_nhds_unique (besselJ_bot_tendsto hν) (hlim_rhs.congr' (hev.mono fun _ h => h.symm))
  rw [besselJ, hint_eq, besselJ_right_change_var hν ht, Complex.re_ofReal_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hpow2 : (t / 2) ^ ν * (2 * (2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2)))) =
      Real.sqrt 2 / Real.sqrt t := by
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (ν - 1 / 2) = (2 : ℝ) ^ ν * Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm (2 : ℝ),
        ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    have ht' : t ^ ν * t ^ (-(ν + 1 / 2)) = (Real.sqrt t)⁻¹ := by
      rw [← Real.rpow_add ht, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
      congr 1
      ring
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ν).ne'
    calc
      t ^ ν / 2 ^ ν * (2 * (2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2))))
        = (t ^ ν * t ^ (-(ν + 1 / 2))) * (2 * 2 ^ (ν - 1 / 2)) / 2 ^ ν := by ring
      _ = (Real.sqrt t)⁻¹ * (2 ^ ν * Real.sqrt 2) / 2 ^ ν := by rw [ht', h2]
      _ = Real.sqrt 2 / Real.sqrt t := by
          field_simp [h2ν]
  have hsqrt : Real.sqrt (2 / (Real.pi * t)) = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt t) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le]
  rw [hsqrt]
  calc
    (t / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) * 2 *
        (2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2)))
      = ((t / 2) ^ ν * (2 * (2 ^ (ν - 1 / 2) * t ^ (-(ν + 1 / 2))))) /
          (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) := by ring
    _ = (Real.sqrt 2 / Real.sqrt t) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) := by rw [hpow2]
    _ = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt t) / Real.Gamma (ν + 1 / 2) := by ring

/-- Elementary mean-value bound on `(1 + i x / (2t))^a - 1` for `x ≥ 0` and `t ≥ 1`. -/
lemma norm_one_add_mul_cpow_sub_one_le {a x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) :
    ‖(1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (a : ℂ) - 1‖ ≤
      |a| * (x / (2 * t)) * (2 ^ max 0 (a - 1) + x ^ max 0 (a - 1)) := by
  have ht0 : 0 < t := by linarith
  set w : ℂ := Complex.I * (x : ℂ) / (2 * (t : ℂ))
  have hw_eq : w = ((x / (2 * t) : ℝ) : ℂ) * Complex.I := by
    simp only [w]
    push_cast
    ring
  have hw_re : w.re = 0 := by
    rw [hw_eq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hw_norm : ‖w‖ = x / (2 * t) := by
    rw [hw_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  set g : ℝ → ℂ := fun r => 1 + (r : ℂ) * w
  have hg_re : ∀ r : ℝ, (g r).re = 1 := fun r => by
    simp [g, hw_re]
  have hg_slit : ∀ r : ℝ, g r ∈ Complex.slitPlane := fun r =>
    Or.inl (by rw [hg_re]; norm_num)
  have hg_ne : ∀ r : ℝ, g r ≠ 0 := fun r h => by
    have := hg_re r
    rw [h, Complex.zero_re] at this
    norm_num at this
  have hlog_deriv : ∀ z ∈ Complex.slitPlane, HasDerivAt Complex.log z⁻¹ z := fun z hz => by
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have h1 := HasDerivAt.of_local_left_inverse (continuousAt_clog hz)
      (Complex.hasDerivAt_exp (Complex.log z))
      (by rwa [Complex.exp_log hz0])
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) (fun y hy => Complex.exp_log hy))
    rwa [Complex.exp_log hz0] at h1
  set f : ℝ → ℂ := fun r => (g r) ^ (a : ℂ)
  set p : ℝ := max 0 (a - 1)
  set C : ℝ := |a| * (x / (2 * t)) * (2 ^ p + x ^ p)
  have hf_eq : f = fun r => Complex.exp (Complex.log (g r) * (a : ℂ)) := by
    ext r
    exact Complex.cpow_def_of_ne_zero (hg_ne r) (a : ℂ)
  have hf_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (w • ((a : ℂ) * (g r) ^ ((a : ℂ) - 1))) (Set.Icc 0 1) r := fun r _ => by
    have hg' : HasDerivAt g w r := by
      simpa [g] using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const w).const_add 1
    have hlog : HasDerivAt (fun r => Complex.log (g r)) (w • (g r)⁻¹) r :=
      (hlog_deriv (g r) (hg_slit r)).scomp r hg'
    have hexp : HasDerivAt (fun r => Complex.exp (Complex.log (g r) * (a : ℂ)))
        (((w • (g r)⁻¹) * (a : ℂ)) • Complex.exp (Complex.log (g r) * (a : ℂ))) r :=
      (Complex.hasDerivAt_exp _).scomp r (hlog.mul_const (a : ℂ))
    have hval : ((w • (g r)⁻¹) * (a : ℂ)) • Complex.exp (Complex.log (g r) * (a : ℂ)) =
        w • ((a : ℂ) * (g r) ^ ((a : ℂ) - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (hg_ne r), mul_sub, mul_one, Complex.exp_sub,
        Complex.exp_log (hg_ne r), smul_eq_mul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hf_eq, ← hval]
    exact hexp.hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖w • ((a : ℂ) * (g r) ^ ((a : ℂ) - 1))‖ ≤ C := fun r hr => by
    have hnorm_cpow : ‖(g r) ^ ((a : ℂ) - 1)‖ = ‖g r‖ ^ (a - 1) := by
      have ha_sub : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [ha_sub, Complex.cpow_def_of_ne_zero (hg_ne r), Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
        Real.rpow_def_of_pos (norm_pos_iff.mpr (hg_ne r))]
    have h1_le : 1 ≤ ‖g r‖ := by
      calc (1 : ℝ) = |(g r).re| := by rw [hg_re]; norm_num
        _ ≤ ‖g r‖ := Complex.abs_re_le_norm (g r)
    have hgr_le : ‖g r‖ ≤ 1 + x / 2 := by
      have hxt : x / (2 * t) ≤ x / 2 := by
        apply div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
      calc ‖g r‖ = ‖(1 : ℂ) + (r : ℂ) * w‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * w‖ := norm_add_le _ _
        _ = 1 + |r| * (x / (2 * t)) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm]
        _ = 1 + r * (x / (2 * t)) := by rw [abs_of_nonneg hr.1]
        _ ≤ 1 + 1 * (x / 2) := by
          gcongr
          exact hr.2
        _ = 1 + x / 2 := by ring
    have hp0 : 0 ≤ p := le_max_left _ _
    have hpow_le : ‖g r‖ ^ (a - 1) ≤ 2 ^ p + x ^ p := by
      have h1 : ‖g r‖ ^ (a - 1) ≤ ‖g r‖ ^ p :=
        Real.rpow_le_rpow_of_exponent_le h1_le (le_max_right _ _)
      have h2 : ‖g r‖ ^ p ≤ 2 ^ p + x ^ p := by
        by_cases hx2 : x ≤ 2
        · have hle : ‖g r‖ ≤ 2 := by linarith
          calc ‖g r‖ ^ p ≤ 2 ^ p := Real.rpow_le_rpow (by positivity) hle hp0
            _ ≤ 2 ^ p + x ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hx p)
        · push Not at hx2
          have hle : ‖g r‖ ≤ x := by linarith
          calc ‖g r‖ ^ p ≤ x ^ p := Real.rpow_le_rpow (by positivity) hle hp0
            _ ≤ 2 ^ p + x ^ p := le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num) p)
      exact h1.trans h2
    calc ‖w • ((a : ℂ) * (g r) ^ ((a : ℂ) - 1))‖
        = ‖w‖ * (‖(a : ℂ)‖ * ‖(g r) ^ ((a : ℂ) - 1)‖) := by
          rw [smul_eq_mul, norm_mul, norm_mul]
      _ = |a| * (x / (2 * t)) * ‖g r‖ ^ (a - 1) := by
          rw [hw_norm, Complex.norm_real, Real.norm_eq_abs, hnorm_cpow]
          ring
      _ ≤ |a| * (x / (2 * t)) * (2 ^ p + x ^ p) := by
          gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hbound
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hf0 : f 0 = 1 := by
    simp [f, g]
  have hf1 : f 1 = (1 + w) ^ (a : ℂ) := by
    simp [f, g]
  rw [hf1, hf0, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- Euler's integral representation of the real Gamma function on `(0, ∞)`. -/
lemma integral_rpow_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-x) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]
  congr 1
  ext x
  exact mul_comm _ _

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
