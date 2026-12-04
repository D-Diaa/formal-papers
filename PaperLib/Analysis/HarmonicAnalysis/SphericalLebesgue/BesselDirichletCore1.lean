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

/-! ### Section 1: Lattice Points and Spherical Dirichlet Kernel -/

/-- Canonical embedding of an integer lattice vector `k ∈ ℤ^d` into `EuclideanSpace ℝ (Fin d)`. -/
def latticePoint {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The finite set of integer lattice points `k ∈ ℤ^d` with Euclidean norm `‖k‖ ≤ R`. -/
noncomputable def latticeBall (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  let N : ℤ := Int.ceil (max R 0)
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)).filter
    (fun k => ‖latticePoint k‖ ≤ R)

/-- Membership in `latticeBall d R` is equivalent to `‖latticePoint k‖ ≤ R`. -/
lemma mem_latticeBall_iff {d : ℕ} {R : ℝ} {k : Fin d → ℤ} :
    k ∈ latticeBall d R ↔ ‖latticePoint k‖ ≤ R := by
  simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk i
  have h1 : |(k i : ℝ)| ≤ ‖latticePoint k‖ := by
    simpa [latticePoint, Real.norm_eq_abs] using PiLp.norm_apply_le (latticePoint k) i
  have h2 : |(k i : ℝ)| ≤ (⌈max R 0⌉ : ℝ) :=
    h1.trans (hk.trans ((le_max_left R 0).trans (Int.le_ceil _)))
  rw [abs_le] at h2
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

/-- The `d`-dimensional spherical Dirichlet kernel
`D_R(x) = ∑_{‖k‖ ≤ R} exp(2π i ⟨k, x⟩)`. -/
noncomputable def sphericalDirichletKernel (d : ℕ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ latticeBall d R, (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)

/-- The spherical Dirichlet kernel is `ℤ^d`-periodic, hence descends to the torus `ℝ^d / ℤ^d`. -/
theorem sphericalDirichletKernel_periodic (d : ℕ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    sphericalDirichletKernel d R (x + latticePoint m) = sphericalDirichletKernel d R x := by
  unfold sphericalDirichletKernel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_add_right, AddChar.map_add_eq_mul]
  have h_int : inner ℝ (latticePoint k) (latticePoint m) = ((∑ i : Fin d, k i * m i : ℤ) : ℝ) := by
    rw [latticePoint, latticePoint, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hn : Real.fourierChar (inner ℝ (latticePoint k) (latticePoint m)) = 1 := by
    rw [h_int]
    ext
    rw [Real.fourierChar_apply, Circle.coe_one,
      ← Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin d, k i * m i)]
    congr 1
    push_cast
    ring
  rw [hn, mul_one]

/-- The spherical Dirichlet kernel is an even function of `x`. -/
theorem sphericalDirichletKernel_neg (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalDirichletKernel d R (-x) = sphericalDirichletKernel d R x := by
  have hneg : ∀ k : Fin d → ℤ, latticePoint (-k) = -latticePoint k := by
    intro k
    ext i
    simp [latticePoint]
  unfold sphericalDirichletKernel
  refine Finset.sum_equiv (Equiv.neg (Fin d → ℤ)) ?_ ?_
  · intro k
    simp only [Equiv.neg_apply, mem_latticeBall_iff, hneg, norm_neg]
  · intro k _
    simp only [Equiv.neg_apply, hneg, inner_neg_left, inner_neg_right]

/-- The spherical Dirichlet kernel is real-valued. -/
theorem sphericalDirichletKernel_im_eq_zero (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (sphericalDirichletKernel d R x).im = 0 := by
  have hneg := congr_arg Complex.im (sphericalDirichletKernel_neg d R x)
  have hconj : sphericalDirichletKernel d R (-x) =
      starRingEnd ℂ (sphericalDirichletKernel d R x) := by
    simp only [sphericalDirichletKernel, map_sum, inner_neg_right, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  rw [hconj, Complex.conj_im] at hneg
  linarith

/-! ### Section 2: Bessel Function and Fourier Transform of the Euclidean Ball -/

/-- The Bessel function of the first kind `J_ν(t)` of order `ν > -1/2`, defined via
Poisson's integral representation
`J_ν(t) = ((t/2)^ν / (√π Γ(ν + 1/2))) ∫_{-1}^{1} (1 - u^2)^{ν - 1/2} cos(t u) du`. -/
noncomputable def besselJ (ν t : ℝ) : ℝ :=
  ((t / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) *
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (ν - 1 / 2) * Real.cos (t * u)

/-- The radial Fourier–Bessel kernel associated with the closed Euclidean ball of radius `R`
in `ℝ^d`: equal to `(R / ‖ξ‖)^{d/2} J_{d/2}(2π R ‖ξ‖)` for `ξ ≠ 0` and to the volume of
the ball at `ξ = 0`. -/
noncomputable def ballFourierKernel (d : ℕ) (R : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ξ = 0 then
    R ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  else
    (R / ‖ξ‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖)

/-- Slicing the Fourier integral of the unit closed ball along the first coordinate expresses
it as a one-dimensional cosine integral weighted by `(1 - u^2)^{(d-1)/2}`. -/
lemma integral_closedBall_unit_eq_slice (d : ℕ) (hd : 1 ≤ d) (r : ℝ) :
    (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (Real.fourierChar (-r * z ⟨0, hd⟩) : ℂ)) =
      (((Real.sqrt Real.pi ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1)) *
        ∫ u in (-1 : ℝ)..1,
          (1 - u ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) * Real.cos (2 * Real.pi * r * u)) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let e1 := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let e3 := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  let e := (e1.trans e2).trans e3
  have he : MeasurePreserving e volume volume :=
    (((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have he1_zero : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), (e z).1 = z 0 := fun _ => rfl
  have he2_succ : ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m),
      (e z).2 i = z i.succ := fun _ _ => rfl
  have hmem : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↔ e z ∈ S := by
    intro z
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ ^ 2 = (e z).1 ^ 2 + ‖(e z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs, he1_zero, he2_succ]
    constructor
    · intro h
      change (e z).1 ^ 2 + ‖(e z).2‖ ^ 2 ≤ 1
      rw [← hnorm]
      nlinarith [norm_nonneg z]
    · intro h
      change (e z).1 ^ 2 + ‖(e z).2‖ ^ 2 ≤ 1 at h
      rw [← hnorm] at h
      nlinarith [norm_nonneg z]
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
  have hind : (fun z : EuclideanSpace ℝ (Fin (m + 1)) =>
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).indicator
        (fun z => (Real.fourierChar (-r * z ⟨0, hd⟩) : ℂ)) z) =
      (fun z => S.indicator (fun p => (Real.fourierChar (-r * p.1) : ℂ)) (e z)) := by
    funext z
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hmem z).mp hz)]
      rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (hmem z).mpr hz)]
  rw [hind]
  have hint_comp : Integrable
      (fun z => S.indicator (fun p => (Real.fourierChar (-r * p.1) : ℂ)) (e z)) volume := by
    rw [← hind, integrable_indicator_iff measurableSet_closedBall]
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) =>
        (Real.fourierChar (-r * z ⟨0, hd⟩) : ℂ) := by
      have hcoord : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) => z ⟨0, hd⟩ :=
        (EuclideanSpace.proj (⟨0, hd⟩ : Fin (m + 1))).continuous
      exact continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.mul hcoord))
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint_S : Integrable
      (S.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        (Real.fourierChar (-r * p.1) : ℂ))) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp hint_comp
  rw [he.integral_comp', Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_S]
  have hvol : ∀ s : ℝ, 0 ≤ s →
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) s)).toReal =
        s ^ m * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) := by
    intro s hs
    cases m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_div, zero_add, Real.Gamma_one, div_one, mul_one]
      rw [volume_euclideanSpace_eq_dirac]
      have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.closedBall 0 s :=
        Metric.mem_closedBall_self hs
      rw [Measure.dirac_apply' _ measurableSet_closedBall, Set.indicator_of_mem h0]
      simp
    | succ k =>
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]
      rw [ENNReal.toReal_ofReal]
      positivity
  let c : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
  have hinner : ∀ u : ℝ,
      (∫ y : EuclideanSpace ℝ (Fin m),
        S.indicator (fun p => (Real.fourierChar (-r * p.1) : ℂ)) (u, y)) =
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun u => ((c * (1 - u ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          (Real.fourierChar (-r * u) : ℂ)) u := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have h1u : 0 ≤ 1 - u ^ 2 := by
        rcases hu with ⟨hu1, hu2⟩
        nlinarith
      have hslice : (fun y : EuclideanSpace ℝ (Fin m) =>
          S.indicator (fun p => (Real.fourierChar (-r * p.1) : ℂ)) (u, y)) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (1 - u ^ 2))).indicator
            (fun _ => (Real.fourierChar (-r * u) : ℂ)) := by
        funext y
        have hiff : (u, y) ∈ S ↔
            y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (1 - u ^ 2)) := by
          simp only [S, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
          constructor
          · intro h
            rw [← Real.sqrt_sq (norm_nonneg y)]
            exact Real.sqrt_le_sqrt (by linarith)
          · intro h
            have hsq : ‖y‖ ^ 2 ≤ Real.sqrt (1 - u ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg y) h 2
            rw [Real.sq_sqrt h1u] at hsq
            linarith
        by_cases hy : (u, y) ∈ S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
      rw [hslice, MeasureTheory.integral_indicator measurableSet_closedBall,
        MeasureTheory.setIntegral_const]
      simp only [Measure.real, Complex.real_smul]
      rw [hvol _ (Real.sqrt_nonneg _)]
      have hpow : Real.sqrt (1 - u ^ 2) ^ m = (1 - u ^ 2) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
        ring_nf
      rw [hpow]
      dsimp only [c]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hu]
      have hgt : 1 < u ^ 2 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h | h <;> nlinarith
      have hzero : ∀ y : EuclideanSpace ℝ (Fin m),
          S.indicator (fun p => (Real.fourierChar (-r * p.1) : ℂ)) (u, y) = 0 := by
        intro y
        have hnot : (u, y) ∉ S := by
          simp only [S, Set.mem_ofPred_eq, not_le]
          nlinarith [sq_nonneg ‖y‖]
        exact Set.indicator_of_notMem hnot _
      exact MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall hzero)
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hmul : ∀ u : ℝ,
      ((c * (1 - u ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (Real.fourierChar (-r * u) : ℂ) =
      (c : ℂ) * (((1 - u ^ 2) ^ ((m : ℝ) / 2) : ℝ) * (Real.fourierChar (-r * u) : ℂ)) := by
    intro u; push_cast; ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  rw [Complex.ofReal_mul]
  congr 1
  have hfc : ∀ u : ℝ,
      (((1 - u ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (Real.fourierChar (-r * u) : ℂ) =
      (((1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.cos (2 * Real.pi * r * u) : ℝ) : ℂ) -
      (((1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.sin (2 * Real.pi * r * u) : ℝ) : ℂ) * Complex.I := by
    intro u
    rw [Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * (-r * u)) : ℂ) * Complex.I =
        (-(↑(2 * Real.pi * r * u) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hfc]
  have hint_cos : IntervalIntegrable
      (fun u : ℝ => (((1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.cos (2 * Real.pi * r * u) : ℝ) : ℂ))
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont : Continuous fun u : ℝ =>
        (1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.cos (2 * Real.pi * r * u) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
      exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hm_nonneg)).mul (by fun_prop)
    exact (Complex.continuous_ofReal.comp hcont).continuousOn
  have hint_sin : IntervalIntegrable
      (fun u : ℝ => (((1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.sin (2 * Real.pi * r * u) : ℝ) : ℂ) *
        Complex.I)
      volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont : Continuous fun u : ℝ =>
        (1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.sin (2 * Real.pi * r * u) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
      exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hm_nonneg)).mul (by fun_prop)
    exact ((Complex.continuous_ofReal.comp hcont).mul continuous_const).continuousOn
  rw [intervalIntegral.integral_sub hint_cos hint_sin,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hodd : (∫ u in (-1 : ℝ)..1,
      (1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.sin (2 * Real.pi * r * u)) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun u : ℝ => (1 - u ^ 2) ^ ((m : ℝ) / 2) * Real.sin (2 * Real.pi * r * u))
      (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg, neg_sq, mul_neg, Real.sin_neg, mul_neg,
      intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd]
  simp

/-- Rotational invariance of the Fourier integral of the unit closed ball reduces a general
frequency `ξ ≠ 0` to a multiple of the first coordinate vector. -/
lemma integral_closedBall_rotInv (d : ℕ) (hd : 1 ≤ d) (r : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ≠ 0) :
    (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (Real.fourierChar (-r * inner ℝ z ξ) : ℂ)) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (Real.fourierChar (-(r * ‖ξ‖) * z ⟨0, hd⟩) : ℂ) := by
  have hξ_norm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hξ_norm]
  have horth : Orthonormal ℝ (({⟨0, hd⟩} : Set (Fin d)).domRestrict (fun _ : Fin d => u)) := by
    refine ⟨fun _ => hu, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b ⟨0, hd⟩ = u := hb ⟨0, hd⟩ rfl
  have hpre : b.repr ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Metric.closedBall 0 1 := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  have hmp : MeasurePreserving b.repr volume volume := b.repr.measurePreserving
  have h_eq := hmp.setIntegral_preimage_emb b.repr.toHomeomorph.measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin d) =>
      (Real.fourierChar (-(r * ‖ξ‖) * w ⟨0, hd⟩) : ℂ))
    (Metric.closedBall 0 1)
  rw [hpre] at h_eq
  rw [← h_eq]
  congr 1
  ext z
  have hcoord : b.repr z ⟨0, hd⟩ = ‖ξ‖⁻¹ * inner ℝ z ξ := by
    rw [b.repr_apply_apply, hb0, real_inner_smul_left, real_inner_comm]
  have harg : -(r * ‖ξ‖) * b.repr z ⟨0, hd⟩ = -r * inner ℝ z ξ := by
    rw [hcoord]
    field_simp [hξ_norm]
  rw [harg]

/-- Exact Fourier–Bessel formula for the indicator of the closed Euclidean ball of radius `R`
in `ℝ^d` (`d ≥ 1`, `R > 0`). -/
theorem fourierIntegral_closedBall_eq_ballFourierKernel (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      (Real.fourierChar (-inner ℝ y ξ) : ℂ)) = (ballFourierKernel d R ξ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    simp only [ballFourierKernel, ↓reduceIte, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
      Circle.coe_one, MeasureTheory.setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def]
    congr 1
    rw [EuclideanSpace.volume_closedBall]
    have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity :
        0 ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))]
  · have hscale :
        (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (Real.fourierChar (-inner ℝ y ξ) : ℂ)) =
          (R ^ d : ℂ) * ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            (Real.fourierChar (-R * inner ℝ z ξ) : ℂ) := by
      have hind :
          ∀ z : EuclideanSpace ℝ (Fin d),
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
              (fun z => (Real.fourierChar (-R * inner ℝ z ξ) : ℂ)) z =
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun y => (Real.fourierChar (-inner ℝ y ξ) : ℂ)) (R • z) := by
        intro z
        by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
        · have hRz : R • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hR.le] at hz ⊢
            nlinarith
          simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hRz, inner_smul_left,
            RCLike.conj_to_real, neg_mul]
        · have hRz : R • z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hR.le, not_le] at hz ⊢
            nlinarith
          simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hRz]
      rw [← MeasureTheory.integral_indicator measurableSet_closedBall,
        ← MeasureTheory.integral_indicator measurableSet_closedBall]
      simp_rw [hind]
      rw [MeasureTheory.Measure.integral_comp_smul]
      simp only [finrank_euclideanSpace_fin, abs_pow, abs_inv, abs_of_pos hR, Complex.real_smul]
      push_cast
      have hRd : (R : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hR.ne')
      rw [← mul_assoc, mul_inv_cancel₀ hRd, one_mul]
    rw [hscale, integral_closedBall_rotInv d hd R ξ hξ,
      integral_closedBall_unit_eq_slice d hd (R * ‖ξ‖),
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    simp only [ballFourierKernel, hξ, ↓reduceIte, besselJ]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    have hexp1 : ((d - 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 - 1 / 2 := by rw [hd1]; ring
    have hexp2 : ((d - 1 : ℕ) : ℝ) / 2 + 1 = (d : ℝ) / 2 + 1 / 2 := by rw [hd1]; ring
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hint :
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          Real.cos (2 * Real.pi * (R * ‖ξ‖) * u)) =
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ ((d : ℝ) / 2 - 1 / 2) *
          Real.cos (2 * Real.pi * R * ‖ξ‖ * u)) := by
      congr 1
      ext u
      rw [hexp1, mul_assoc (2 * Real.pi) R ‖ξ‖]
    rw [hint, hexp2, ← mul_assoc, ← mul_assoc]
    congr 1
    have hpow :
        (R / ‖ξ‖) ^ ((d : ℝ) / 2) * (2 * Real.pi * R * ‖ξ‖ / 2) ^ ((d : ℝ) / 2) =
          Real.sqrt Real.pi ^ d * R ^ d := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hmul : (R / ‖ξ‖) * (2 * Real.pi * R * ‖ξ‖ / 2) = (Real.sqrt Real.pi * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
        field_simp
      rw [hmul, ← Real.rpow_natCast (Real.sqrt Real.pi * R) 2,
        ← Real.rpow_mul (by positivity)]
      have h2 : (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast, mul_pow]
    have hsqrt_pow : Real.sqrt Real.pi ^ d = Real.sqrt Real.pi ^ (d - 1) * Real.sqrt Real.pi := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hΓ_ne : Real.Gamma ((d : ℝ) / 2 + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    calc
      R ^ d * (Real.sqrt Real.pi ^ (d - 1) / Real.Gamma ((d : ℝ) / 2 + 1 / 2))
          = (Real.sqrt Real.pi ^ d * R ^ d) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2
              + 1 / 2)) := by
            rw [hsqrt_pow]
            field_simp
      _ = (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
            ((2 * Real.pi * R * ‖ξ‖ / 2) ^ ((d : ℝ) / 2) /
              (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2 + 1 / 2))) := by
            rw [← hpow, mul_div_assoc]

/-! ### Section 3: Poisson Summation and Smoothed Spherical Dirichlet Kernel -/

/-- The `d`-dimensional normalized Gaussian kernel `g_σ(y) = σ^{-d} exp(-π ‖y‖^2 / σ^2)`. -/
noncomputable def gaussianKernel (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ (-(d : ℤ)) * Real.exp (-Real.pi * ‖y‖ ^ 2 / σ ^ 2)

/-- Convolution of the closed ball indicator `1_{B_R}` with the Gaussian kernel `g_σ`. -/
noncomputable def smoothedBallIndicator (d : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, gaussianKernel d σ (y - z)

private lemma gauss_isBigO_rpow_neg_two {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (fun u : ℝ => Real.exp (-a * (u - c) ^ 2)) =O[Filter.cocompact ℝ]
      (fun u : ℝ => |u| ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / a, ?_⟩
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Set.Icc (-(2 * |c| + 1)) (2 * |c| + 1), isCompact_Icc, ?_⟩
  intro u hu
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
  have hu' : 2 * |c| + 1 < |u| := by
    rcases hu with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
  have hu_pos : 0 < |u| := by linarith [abs_nonneg c]
  have huc : |u| / 2 ≤ |u - c| := by
    have htri : |u| - |c| ≤ |u - c| := abs_sub_abs_le_abs_sub u c
    linarith
  have hsq : |u| ^ 2 / 4 ≤ (u - c) ^ 2 := by
    have h1 : (|u| / 2) ^ 2 ≤ |u - c| ^ 2 :=
      pow_le_pow_left₀ (by positivity) huc 2
    rw [sq_abs] at h1
    linarith [show (|u| / 2) ^ 2 = |u| ^ 2 / 4 by ring]
  have hpos_rhs : 0 < a * (|u| ^ 2 / 4) := by positivity
  have hmul : a * (|u| ^ 2 / 4) ≤ a * (u - c) ^ 2 := mul_le_mul_of_nonneg_left hsq ha.le
  have hpos : 0 < a * (u - c) ^ 2 := lt_of_lt_of_le hpos_rhs hmul
  have hexp_le : Real.exp (-a * (u - c) ^ 2) ≤ (a * (u - c) ^ 2)⁻¹ := by
    rw [show -a * (u - c) ^ 2 = -(a * (u - c) ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (a * (u - c) ^ 2)])
  have hinv_le : (a * (u - c) ^ 2)⁻¹ ≤ (4 / a) * (|u| ^ 2)⁻¹ := by
    calc
      (a * (u - c) ^ 2)⁻¹ ≤ (a * (|u| ^ 2 / 4))⁻¹ := inv_anti₀ hpos_rhs hmul
      _ = (4 / a) * (|u| ^ 2)⁻¹ := by field_simp [ha.ne', hu_pos.ne']
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
  have hrpow : |u| ^ (-2 : ℝ) = (|u| ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu_pos.le, Real.rpow_two]
  rw [hrpow]
  exact hexp_le.trans hinv_le

/-- One-dimensional Poisson summation for the shifted and modulated Gaussian kernel. -/
lemma poissonSummation_gaussian_1d {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    (∑' k : ℤ, ((σ⁻¹ * Real.exp (-Real.pi * ((k : ℝ) - y) ^ 2 / σ ^ 2)) : ℂ) *
      (Real.fourierChar ((k : ℝ) * x) : ℂ)) =
      ∑' m : ℤ, (Real.fourierChar (y * (x + (m : ℝ))) : ℂ) *
        (Real.exp (-Real.pi * σ ^ 2 * (x + (m : ℝ)) ^ 2) : ℂ) := by
  let f : ℝ → ℂ := fun u =>
    ((σ⁻¹ * Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2)) : ℂ) *
      (Real.fourierChar (u * x) : ℂ)
  have hf_cont : Continuous f := by
    unfold f
    fun_prop
  have hF : ∀ ξ : ℝ,
      𝓕 f ξ = (Real.fourierChar (y * (x - ξ)) : ℂ) *
        (Real.exp (-Real.pi * σ ^ 2 * (x - ξ) ^ 2) : ℂ) := by
    intro ξ
    rw [Real.fourier_eq]
    have h1 : ∀ u : ℝ,
        Real.fourierChar (-inner ℝ u ξ) • f u =
          ((Real.fourierChar (y * (x - ξ)) : ℂ) * ((σ⁻¹ : ℝ) : ℂ)) *
            ((Real.fourierChar ((u - y) * (x - ξ)) : ℂ) *
              (Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2) : ℂ)) := by
      intro u
      simp only [f, Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hchar :
          (Real.fourierChar (-(ξ * u)) : ℂ) * (Real.fourierChar (u * x) : ℂ) =
            (Real.fourierChar (y * (x - ξ)) : ℂ) *
              (Real.fourierChar ((u - y) * (x - ξ)) : ℂ) := by
        rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
          ← AddChar.map_add_eq_mul]
        congr 2
        ring
      calc
        (Real.fourierChar (-(ξ * u)) : ℂ) *
            (((σ⁻¹ : ℝ) : ℂ) * (Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2) : ℂ) *
              (Real.fourierChar (u * x) : ℂ))
            = ((σ⁻¹ : ℝ) : ℂ) * (Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2) : ℂ) *
                ((Real.fourierChar (-(ξ * u)) : ℂ) * (Real.fourierChar (u * x) : ℂ)) := by ring
        _ = ((σ⁻¹ : ℝ) : ℂ) * (Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2) : ℂ) *
              ((Real.fourierChar (y * (x - ξ)) : ℂ) *
                (Real.fourierChar ((u - y) * (x - ξ)) : ℂ)) := by rw [hchar]
        _ = ((Real.fourierChar (y * (x - ξ)) : ℂ) * ((σ⁻¹ : ℝ) : ℂ)) *
              ((Real.fourierChar ((u - y) * (x - ξ)) : ℂ) *
                (Real.exp (-Real.pi * (u - y) ^ 2 / σ ^ 2) : ℂ)) := by ring
    simp_rw [h1]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun v : ℝ => (Real.fourierChar (v * (x - ξ)) : ℂ) *
          (Real.exp (-Real.pi * v ^ 2 / σ ^ 2) : ℂ)) y]
    have hb : 0 < ((Real.pi / σ ^ 2 : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re]
      positivity
    have hgauss := fourierIntegral_gaussian hb (2 * Real.pi * (x - ξ))
    have hint :
        (∫ u : ℝ, (Real.fourierChar (u * (x - ξ)) : ℂ) *
            (Real.exp (-Real.pi * u ^ 2 / σ ^ 2) : ℂ)) =
          ∫ u : ℝ, Complex.exp (Complex.I * (2 * Real.pi * (x - ξ)) * u) *
            Complex.exp (-((Real.pi / σ ^ 2 : ℝ) : ℂ) * u ^ 2) := by
      congr 1
      ext u
      rw [Real.fourierChar_apply, Complex.ofReal_exp]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    rw [hint, hgauss]
    have hpi : (Real.pi : ℂ) / ((Real.pi / σ ^ 2 : ℝ) : ℂ) = ((σ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [Real.pi_ne_zero, hσ.ne']
    rw [hpi]
    have hcpow : ((σ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (σ : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (sq_nonneg σ)]
      norm_cast
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hσ.le]
    rw [hcpow]
    have hexp :
        Complex.exp (-(2 * (Real.pi : ℂ) * ((x : ℂ) - (ξ : ℂ))) ^ 2 /
            (4 * ((Real.pi / σ ^ 2 : ℝ) : ℂ))) =
          (Real.exp (-Real.pi * σ ^ 2 * (x - ξ) ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero, hσ.ne']
      ring
    rw [hexp]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσc]
  have hf_decay : f =O[Filter.cocompact ℝ] (fun u : ℝ => |u| ^ (-2 : ℝ)) := by
    rw [← Asymptotics.isBigO_norm_left]
    have hnorm : (fun u => ‖f u‖) =
        fun u => σ⁻¹ * Real.exp (-(Real.pi / σ ^ 2) * (u - y) ^ 2) := by
      ext u
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
      rw [abs_of_pos (inv_pos.mpr hσ), abs_of_pos (Real.exp_pos _)]
      congr 2
      ring
    rw [hnorm]
    exact (gauss_isBigO_rpow_neg_two (by positivity : 0 < Real.pi / σ ^ 2) y).const_mul_left σ⁻¹
  have hFf_decay : 𝓕 f =O[Filter.cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-2 : ℝ)) := by
    rw [← Asymptotics.isBigO_norm_left]
    have hnorm : (fun ξ => ‖𝓕 f ξ‖) =
        fun ξ => Real.exp (-(Real.pi * σ ^ 2) * (ξ - x) ^ 2) := by
      ext ξ
      rw [hF]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, one_mul]
      rw [abs_of_pos (Real.exp_pos _)]
      congr 1
      ring
    rw [hnorm]
    exact gauss_isBigO_rpow_neg_two (by positivity : 0 < Real.pi * σ ^ 2) x
  have hpoisson :=
    Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont (b := 2) (by norm_num) hf_decay hFf_decay 0
  simp only [zero_add] at hpoisson
  have hrhs :
      (∑' m : ℤ, 𝓕 f (m : ℝ) * (fourier m) ((0 : ℝ) : UnitAddCircle)) =
        ∑' m : ℤ, (Real.fourierChar (y * (x + (m : ℝ))) : ℂ) *
          (Real.exp (-Real.pi * σ ^ 2 * (x + (m : ℝ)) ^ 2) : ℂ) := by
    have h0 : ∀ m : ℤ, (fourier m) ((0 : ℝ) : UnitAddCircle) = 1 := by
      intro m
      simp
    simp_rw [hF, h0, mul_one]
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1
    ext m
    simp [sub_neg_eq_add]
  simpa [f] using hpoisson.trans hrhs

/-- `d`-dimensional Poisson summation for the shifted and modulated Gaussian kernel,
obtained by tensoring the one-dimensional identity over coordinates. -/
lemma poissonSummation_gaussian (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∑' k : Fin d → ℤ, (gaussianKernel d σ (latticePoint k - y) : ℂ) *
      (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) =
      ∑' m : Fin d → ℤ, (Real.fourierChar (inner ℝ y (x + latticePoint m)) : ℂ) *
        (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ) := by
  have hfourier_sum : ∀ (s : Finset (Fin d)) (a : Fin d → ℝ),
      (Real.fourierChar (∑ i ∈ s, a i) : ℂ) = ∏ i ∈ s, (Real.fourierChar (a i) : ℂ) := by
    intro s a
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
      simp [Real.fourierChar.map_add_eq_mul]
  have hsum_exp_nat : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
      Summable (fun n : ℕ => Real.exp (-a * ((n : ℝ) + b) ^ 2)) := by
    intro a ha b
    have hgeom : Summable (fun n : ℕ => Real.exp (a * b ^ 2) * (Real.exp (-(a / 2))) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · push_cast; nlinarith
    have h2 : 0 ≤ ((n : ℝ) + 2 * b) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_exp : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
      Summable (fun k : ℤ => Real.exp (-a * ((k : ℝ) + b) ^ 2)) := by
    intro a ha b
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using hsum_exp_nat ha b
    · refine (hsum_exp_nat ha (-b)).congr (fun n => ?_)
      congr 1
      push_cast
      ring
  have hprod_tsum : ∀ {n : ℕ} (f : Fin n → ℤ → ℂ),
      (∀ i, Summable (fun k => ‖f i k‖)) →
      Summable (fun k : Fin n → ℤ => ‖∏ i : Fin n, f i (k i)‖) ∧
        (∏ i : Fin n, ∑' k : ℤ, f i k) = ∑' k : Fin n → ℤ, ∏ i : Fin n, f i (k i) := by
    intro n
    induction n with
    | zero =>
      intro f _
      exact ⟨Summable.of_finite, by simp⟩
    | succ n ih =>
      intro f hf
      have ⟨hsum_tail, hprod_tail⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
      have hpair_norm : Summable (fun p : ℤ × (Fin n → ℤ) =>
          ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖) :=
        (hf 0).mul_of_nonneg hsum_tail (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsum_succ : Summable (fun k : Fin (n + 1) → ℤ => ‖∏ i : Fin (n + 1), f i (k i)‖) := by
        rw [← e.summable_iff]
        refine hpair_norm.congr (fun p => ?_)
        simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, norm_mul]
      refine ⟨hsum_succ, ?_⟩
      rw [Fin.prod_univ_succ, hprod_tail, tsum_mul_tsum_of_summable_norm (hf 0) hsum_tail,
        ← e.tsum_eq]
      refine tsum_congr (fun p => ?_)
      simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  let L : Fin d → ℤ → ℂ := fun i k =>
    ((σ⁻¹ * Real.exp (-Real.pi * ((k : ℝ) - y i) ^ 2 / σ ^ 2)) : ℂ) *
      (Real.fourierChar ((k : ℝ) * x i) : ℂ)
  let R : Fin d → ℤ → ℂ := fun i m =>
    (Real.fourierChar (y i * (x i + (m : ℝ))) : ℂ) *
      (Real.exp (-Real.pi * σ ^ 2 * (x i + (m : ℝ)) ^ 2) : ℂ)
  have hL_sum : ∀ i : Fin d, Summable (fun k : ℤ => ‖L i k‖) := by
    intro i
    have h1 : Summable (fun k : ℤ => σ⁻¹ * Real.exp (-(Real.pi / σ ^ 2) * ((k : ℝ)
        + (-y i)) ^ 2)) :=
      (hsum_exp (by positivity) (-y i)).mul_left σ⁻¹
    refine h1.congr (fun k => ?_)
    simp only [L, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (inv_nonneg.mpr hσ.le), abs_of_nonneg (Real.exp_nonneg _)]
    congr 2
    ring
  have hR_sum : ∀ i : Fin d, Summable (fun m : ℤ => ‖R i m‖) := by
    intro i
    have h1 : Summable (fun m : ℤ => Real.exp (-(Real.pi * σ ^ 2) * ((m : ℝ) + x i) ^ 2)) :=
      hsum_exp (by positivity) (x i)
    refine h1.congr (fun m => ?_)
    simp only [R, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    congr 1
    ring
  have hL_eq : ∀ k : Fin d → ℤ,
      (gaussianKernel d σ (latticePoint k - y) : ℂ) *
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) =
      ∏ i : Fin d, L i (k i) := by
    intro k
    have hnorm : ‖latticePoint k - y‖ ^ 2 = ∑ i : Fin d, ((k i : ℝ) - y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [latticePoint, Real.norm_eq_abs]
    have hinner : inner ℝ (latticePoint k) x = ∑ i : Fin d, (k i : ℝ) * x i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [latticePoint, mul_comm]
    have hg : gaussianKernel d σ (latticePoint k - y) =
        ∏ i : Fin d, (σ⁻¹ * Real.exp (-Real.pi * ((k i : ℝ) - y i) ^ 2 / σ ^ 2)) := by
      rw [gaussianKernel, hnorm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, zpow_neg, zpow_natCast, inv_pow]
      congr 2
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hg, hinner, hfourier_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    simp [L]
  have hR_eq : ∀ m : Fin d → ℤ,
      (Real.fourierChar (inner ℝ y (x + latticePoint m)) : ℂ) *
        (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ) =
      ∏ i : Fin d, R i (m i) := by
    intro m
    have hnorm : ‖x + latticePoint m‖ ^ 2 = ∑ i : Fin d, (x i + (m i : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [latticePoint, Real.norm_eq_abs]
    have hinner : inner ℝ y (x + latticePoint m) = ∑ i : Fin d, y i * (x i + (m i : ℝ)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [latticePoint, mul_comm]
    have he : Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) =
        ∏ i : Fin d, Real.exp (-Real.pi * σ ^ 2 * (x i + (m i : ℝ)) ^ 2) := by
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
    rw [he, hinner, hfourier_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  calc
    (∑' k : Fin d → ℤ, (gaussianKernel d σ (latticePoint k - y) : ℂ) *
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ))
      = ∑' k : Fin d → ℤ, ∏ i : Fin d, L i (k i) := tsum_congr hL_eq
    _ = ∏ i : Fin d, ∑' k : ℤ, L i k := (hprod_tsum L hL_sum).2.symm
    _ = ∏ i : Fin d, ∑' m : ℤ, R i m :=
        Finset.prod_congr rfl (fun i _ => poissonSummation_gaussian_1d hσ (x i) (y i))
    _ = ∑' m : Fin d → ℤ, ∏ i : Fin d, R i (m i) := (hprod_tsum R hR_sum).2
    _ = ∑' m : Fin d → ℤ, (Real.fourierChar (inner ℝ y (x + latticePoint m)) : ℂ) *
          (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ) :=
        tsum_congr (fun m => (hR_eq m).symm)

/-- Poisson summation for the Gaussian-smoothed spherical Dirichlet kernel expresses it as
a Gaussian-damped sum of radial Bessel kernels over `x + ℤ^d`. -/
theorem poissonSummation_smoothedDirichlet (d : ℕ) (hd : 1 ≤ d) {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' k : Fin d → ℤ, (smoothedBallIndicator d R σ (latticePoint k) : ℂ) *
      (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) =
      ∑' m : Fin d → ℤ, (ballFourierKernel d R (x + latticePoint m) : ℂ) *
        (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ) := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hB_compact : IsCompact B := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hB_fin : volume B < ⊤ := hB_compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  -- Helper 1: Gaussian sum over `ℤ^d` is summable for any `c > 0`
  have hgauss_sum : ∀ c : ℝ, 0 < c →
      Summable (fun k : Fin d → ℤ => Real.exp (-c * ‖latticePoint k‖ ^ 2)) := by
    intro c hc
    have hs1 : Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
      have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
      have hint : Summable (fun n : ℤ => (Real.exp (-c)) ^ n.natAbs) := by
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨by simpa using hgeom, by simpa using hgeom⟩
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hint
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hle : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
          simp
        rw [← h1]
        have h2 : n.natAbs ≤ n.natAbs ^ 2 := Nat.le_self_pow (by decide) n.natAbs
        exact_mod_cast h2
      nlinarith
    refine summable_of_sum_le (c := (∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)) ^ d)
      (fun _ => Real.exp_nonneg _) (fun s => ?_)
    let T : Finset ℤ := s.biUnion (fun k => Finset.univ.image k)
    have hs_sub : s ⊆ Fintype.piFinset (fun _ : Fin d => T) := by
      intro k hk
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    calc ∑ k ∈ s, Real.exp (-c * ‖latticePoint k‖ ^ 2)
        ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin d => T), Real.exp (-c * ‖latticePoint k‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => Real.exp_nonneg _)
      _ = ∑ k ∈ Fintype.piFinset (fun _ : Fin d => T),
            ∏ i : Fin d, Real.exp (-c * (k i : ℝ) ^ 2) := by
          congr 1; ext k
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
          congr 1; ext i; simp [latticePoint]
      _ = ∏ _i : Fin d, ∑ n ∈ T, Real.exp (-c * (n : ℝ) ^ 2) :=
          (Finset.prod_univ_sum (fun _ : Fin d => T)
            (fun (_ : Fin d) (n : ℤ) => Real.exp (-c * (n : ℝ) ^ 2))).symm
      _ = (∑ n ∈ T, Real.exp (-c * (n : ℝ) ^ 2)) ^ d := by simp
      _ ≤ (∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)) ^ d :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _))
            (hs1.sum_le_tsum T (fun _ _ => Real.exp_nonneg _)) d
  -- Helper 2: shifted Gaussian sum is summable
  have hgauss_shift : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin d)), 0 < c →
      Summable (fun k : Fin d → ℤ => Real.exp (-c * ‖v + latticePoint k‖ ^ 2)) := by
    intro c v hc
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_)
      ((hgauss_sum (c / 2) (by positivity)).mul_left (Real.exp (c * ‖v‖ ^ 2)))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htri : ‖latticePoint k‖ ≤ ‖v + latticePoint k‖ + ‖v‖ := by
      have := norm_sub_le (v + latticePoint k) v
      simpa [add_sub_cancel_left] using this
    have hsq : ‖latticePoint k‖ ^ 2 ≤ 2 * ‖v + latticePoint k‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v + latticePoint k‖ - ‖v‖), norm_nonneg (latticePoint k)]
    nlinarith
  -- Helper 3: ballFourierKernel is even
  have hbfk_neg : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ballFourierKernel d R (-ξ) = ballFourierKernel d R ξ := by
    intro ξ
    simp [ballFourierKernel, neg_eq_zero]
  -- Define LHS and RHS integrands
  let F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun k y =>
    (gaussianKernel d σ (latticePoint k - y) : ℂ) *
      (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)
  let G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun m y =>
    (Real.fourierChar (inner ℝ y (x + latticePoint m)) : ℂ) *
      (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ)
  -- LHS interchange
  have hF_int : ∀ k, Integrable (F k) (volume.restrict B) := by
    intro k
    refine ContinuousOn.integrableOn_compact hB_compact (Continuous.continuousOn ?_)
    unfold F gaussianKernel
    fun_prop
  have hF_sum : Summable (fun k => ∫ y in B, ‖F k y‖) := by
    let C : ℝ := volume.real B * (σ ^ (-(d : ℤ)) * Real.exp (Real.pi * R ^ 2 / σ ^ 2))
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => ?_) ((hgauss_sum (Real.pi / (2 * σ ^ 2)) (by positivity)).mul_left C)
    have hbound : ∀ y ∈ B, ‖F k y‖ ≤
        (σ ^ (-(d : ℤ)) * Real.exp (Real.pi * R ^ 2 / σ ^ 2)) *
          Real.exp (-(Real.pi / (2 * σ ^ 2)) * ‖latticePoint k‖ ^ 2) := by
      intro y hy
      have hyR : ‖y‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
      have hgk_nonneg : 0 ≤ gaussianKernel d σ (latticePoint k - y) := by
        unfold gaussianKernel
        positivity
      have hnorm : ‖F k y‖ = gaussianKernel d σ (latticePoint k - y) := by
        dsimp only [F]
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hgk_nonneg]
      rw [hnorm, gaussianKernel, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have htri : ‖latticePoint k‖ ≤ ‖latticePoint k - y‖ + ‖y‖ := by
        have := norm_add_le (latticePoint k - y) y
        simpa [sub_add_cancel] using this
      have hsq : ‖latticePoint k‖ ^ 2 ≤ 2 * ‖latticePoint k - y‖ ^ 2 + 2 * R ^ 2 := by
        nlinarith [sq_nonneg (‖latticePoint k - y‖ - ‖y‖), norm_nonneg (latticePoint k),
          norm_nonneg y]
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpi_sq : Real.pi * ‖latticePoint k‖ ^ 2 ≤
          2 * Real.pi * ‖latticePoint k - y‖ ^ 2 + 2 * Real.pi * R ^ 2 := by nlinarith
      rw [show Real.pi * R ^ 2 / σ ^ 2 + -(Real.pi / (2 * σ ^ 2)) * ‖latticePoint k‖ ^ 2 =
            (2 * Real.pi * R ^ 2 - Real.pi * ‖latticePoint k‖ ^ 2) / (2 * σ ^ 2) by ring]
      rw [div_le_div_iff₀ hσ2 (by positivity)]
      nlinarith
    calc ∫ y in B, ‖F k y‖
        ≤ ∫ _y in B, (σ ^ (-(d : ℤ)) * Real.exp (Real.pi * R ^ 2 / σ ^ 2)) *
            Real.exp (-(Real.pi / (2 * σ ^ 2)) * ‖latticePoint k‖ ^ 2) :=
          setIntegral_mono_on (hF_int k).norm (integrableOn_const hB_fin.ne)
            measurableSet_closedBall hbound
      _ = C * Real.exp (-(Real.pi / (2 * σ ^ 2)) * ‖latticePoint k‖ ^ 2) := by
          simp [C, mul_assoc]
  -- RHS interchange
  have hG_int : ∀ m, Integrable (G m) (volume.restrict B) := by
    intro m
    refine ContinuousOn.integrableOn_compact hB_compact (Continuous.continuousOn ?_)
    unfold G
    fun_prop
  have hG_sum : Summable (fun m => ∫ y in B, ‖G m y‖) := by
    have hnormG : ∀ m y, ‖G m y‖ = Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) := by
      intro m y
      dsimp only [G]
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    have heq : (fun m => ∫ y in B, ‖G m y‖) =
        fun m => volume.real B * Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) := by
      ext m
      simp [hnormG]
    rw [heq]
    simpa [neg_mul] using
      (hgauss_shift (Real.pi * σ ^ 2) x (by positivity)).mul_left (volume.real B)
  -- Connect LHS, integral of poissonSummation_gaussian, and RHS
  calc (∑' k : Fin d → ℤ, (smoothedBallIndicator d R σ (latticePoint k) : ℂ) *
          (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ))
      = ∑' k : Fin d → ℤ, ∫ y in B, F k y := by
        congr 1; ext k
        dsimp only [F]
        rw [integral_mul_const]
        exact congr_arg (· * _) (integral_ofReal (𝕜 := ℂ)).symm
    _ = ∫ y in B, ∑' k : Fin d → ℤ, F k y :=
        integral_tsum_of_summable_integral_norm hF_int hF_sum
    _ = ∫ y in B, ∑' m : Fin d → ℤ, G m y := by
        congr 1; ext y
        exact poissonSummation_gaussian d hσ x y
    _ = ∑' m : Fin d → ℤ, ∫ y in B, G m y :=
        (integral_tsum_of_summable_integral_norm hG_int hG_sum).symm
    _ = ∑' m : Fin d → ℤ, (ballFourierKernel d R (x + latticePoint m) : ℂ) *
          (Real.exp (-Real.pi * σ ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ) := by
        congr 1; ext m
        simp only [G, integral_mul_const]
        congr 1
        have h1 := fourierIntegral_closedBall_eq_ballFourierKernel d hd hR (-(x + latticePoint m))
        rw [hbfk_neg] at h1
        simp only [inner_neg_right, neg_neg] at h1
        exact h1

/-- Pointwise convergence of the Gaussian-smoothed ball indicator to `1_{B_R}` off the
boundary sphere `‖y‖ = R` as `σ → 0⁺`. -/
lemma tendsto_smoothedBallIndicator (d : ℕ) {R : ℝ} (_hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≠ R) :
    Filter.Tendsto (fun σ => smoothedBallIndicator d R σ y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if ‖y‖ ≤ R then (1 : ℝ) else 0)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => Real.exp (-Real.pi * ‖w‖ ^ 2)
  have hg_eq : ∀ w : EuclideanSpace ℝ (Fin d),
      g w = ∏ i : Fin d,
        Real.exp (-Real.pi * ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm w i) ^ 2) := by
    intro w
    simp only [g, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
      Real.exp_sum]
    rfl
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hg_int : Integrable g volume := by
    have h0 : ∀ _ : Fin d, Integrable (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) volume :=
      fun _ => integrable_exp_neg_mul_sq Real.pi_pos
    have h1 : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (x i) ^ 2))
        volume :=
      MeasureTheory.Integrable.fintype_prod h0
    have h2 : Integrable ((fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (x i) ^ 2)) ∘
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume :=
      (hmp.integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr h1
    exact h2.congr (Filter.Eventually.of_forall fun w => (hg_eq w).symm)
  have hg_integral : ∫ w : EuclideanSpace ℝ (Fin d), g w = 1 := by
    have h1 : ∫ w : EuclideanSpace ℝ (Fin d), g w =
        ∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-Real.pi * (x i) ^ 2) := by
      rw [show (fun w => g w) =
          (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (x i) ^ 2)) ∘
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm from funext hg_eq]
      exact hmp.integral_comp' (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-Real.pi * (x i) ^ 2))
    rw [h1,
      MeasureTheory.integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-Real.pi * t ^ 2)),
      integral_gaussian Real.pi]
    simp [Real.pi_ne_zero]
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun σ w => if ‖y - σ • w‖ ≤ R then g w else 0
  have hrewrite : ∀ σ : ℝ, 0 < σ → smoothedBallIndicator d R σ y = ∫ w, F σ w := by
    intro σ hσ
    unfold smoothedBallIndicator gaussianKernel
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    have hind : (fun z : EuclideanSpace ℝ (Fin d) =>
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun z => σ ^ (-(d : ℤ)) * Real.exp (-Real.pi * ‖y - z‖ ^ 2 / σ ^ 2)) z) =
        fun z => σ ^ (-(d : ℤ)) *
          (if ‖z‖ ≤ R then Real.exp (-Real.pi * ‖y - z‖ ^ 2 / σ ^ 2) else 0) := by
      ext z
      by_cases hz : ‖z‖ ≤ R
      · simp [Set.indicator_of_mem, hz]
      · simp [Set.indicator_of_notMem, hz]
    rw [hind, MeasureTheory.integral_const_mul]
    let f₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u => if ‖y - u‖ ≤ R then Real.exp (-Real.pi * ‖u‖ ^ 2 / σ ^ 2) else 0
    have hsub : (∫ z : EuclideanSpace ℝ (Fin d),
        if ‖z‖ ≤ R then Real.exp (-Real.pi * ‖y - z‖ ^ 2 / σ ^ 2) else 0) =
        ∫ u : EuclideanSpace ℝ (Fin d), f₀ u := by
      rw [← MeasureTheory.integral_sub_left_eq_self f₀ volume y]
      congr 1; ext z; simp [f₀]
    rw [hsub]
    have hsmul := MeasureTheory.Measure.integral_comp_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) f₀ σ
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hpow : |(σ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| = σ ^ (-(d : ℤ)) := by
      rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hσ d)), zpow_neg, zpow_natCast]
    rw [hpow, smul_eq_mul] at hsmul
    rw [← hsmul]
    congr 1; ext w
    simp only [f₀, F, g, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow]
    have hne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hdiv : -Real.pi * (σ ^ 2 * ‖w‖ ^ 2) / σ ^ 2 = -Real.pi * ‖w‖ ^ 2 := by
      field_simp [hne]
    rw [hdiv]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w => if ‖y‖ ≤ R then g w else 0
  have hlim : Filter.Tendsto (fun σ => ∫ w, F σ w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ w, f w)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence g
    · refine Filter.Eventually.of_forall fun σ => ?_
      have hg_meas : Measurable g :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
      have hset : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | ‖y - σ • w‖ ≤ R} :=
        (isClosed_le
          (Continuous.norm (continuous_const.sub (Continuous.const_smul continuous_id σ)))
          continuous_const).measurableSet
      exact (hg_meas.indicator hset).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun w => by
          simp only [F, Set.indicator_apply, Set.mem_ofPred_eq])
    · refine Filter.Eventually.of_forall fun σ => Filter.Eventually.of_forall fun w => ?_
      dsimp only [F]
      have hgn : 0 ≤ g w := Real.exp_nonneg _
      split_ifs
      · exact le_of_eq (Real.norm_of_nonneg hgn)
      · rw [norm_zero]; exact hgn
    · exact hg_int
    · refine Filter.Eventually.of_forall fun w => ?_
      have h0 : Filter.Tendsto (fun σ : ℝ => σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Filter.Tendsto (fun σ : ℝ => y - σ • w) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
        simpa using tendsto_const_nhds.sub (h0.smul_const w)
      have hcont : Filter.Tendsto (fun σ : ℝ => ‖y - σ • w‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖y‖) := h1.norm
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hev : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), F σ w = f w := by
          filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with σ hσ
          simp only [F, f, hσ.le, hlt.le, ↓reduceIte]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hev : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), F σ w = f w := by
          filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with σ hσ
          simp only [F, f, not_le.mpr hσ, not_le.mpr hgt, ↓reduceIte]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hf_int : ∫ w, f w = if ‖y‖ ≤ R then (1 : ℝ) else 0 := by
    dsimp only [f]
    split_ifs
    · exact hg_integral
    · exact MeasureTheory.integral_zero _ _
  rw [← hf_int]
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun σ hσ => (hrewrite σ hσ).symm)


/-- Auxiliary helper declaration. -/
lemma tendsto_tsum_of_dom {α β : Type*} {l : Filter α}
    {f : α → β → ℂ} {g : β → ℂ} {bound : β → ℝ}
    (hbound_sum : Summable bound)
    (hbound_nonneg : ∀ k, 0 ≤ bound k)
    (hg_bound : ∀ k, ‖g k‖ ≤ bound k)
    (hf_lim : ∀ k, Filter.Tendsto (fun a => f a k) l (nhds (g k)))
    (hf_bound : ∀ᶠ a in l, ∀ k, ‖f a k‖ ≤ bound k) :
    Filter.Tendsto (fun a => ∑' k, f a k) l (nhds (∑' k, g k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := hbound_sum.vanishing (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  have htail : ∑' k : ↑(s : Set β)ᶜ, bound k ≤ ε / 8 := by
    apply Real.tsum_le_of_sum_le (fun k : ↑(s : Set β)ᶜ => hbound_nonneg k)
    intro u
    let t : Finset β := u.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2 hxs
    have hsum_eq : ∑ k ∈ u, bound k = ∑ k ∈ t, bound k := by
      simp [t]
    rw [hsum_eq]
    exact le_of_lt (hs t hdisj)
  have hfin : Filter.Tendsto (fun a => ∑ k ∈ s, (f a k - g k)) l (nhds 0) := by
    clear hs htail
    induction s using Finset.cons_induction with
    | empty => simpa using tendsto_const_nhds
    | cons k s' hk ih =>
      simp_rw [Finset.sum_cons]
      have h1 : Filter.Tendsto (fun a => f a k - g k) l (nhds 0) := by
        simpa using (hf_lim k).sub (tendsto_const_nhds (x := g k))
      simpa using h1.add ih
  have hfin_ev : ∀ᶠ a in l, ‖∑ k ∈ s, (f a k - g k)‖ < ε / 2 := by
    have := (Metric.tendsto_nhds.mp hfin) (ε / 2) (by linarith)
    filter_upwards [this] with a ha
    simpa [dist_zero_right] using ha
  have hg_sum : Summable g := Summable.of_norm_bounded hbound_sum hg_bound
  filter_upwards [hf_bound, hfin_ev] with a ha_bound ha_fin
  have hf_sum : Summable (f a) := Summable.of_norm_bounded hbound_sum ha_bound
  have hdiff_sum : Summable (fun k => f a k - g k) := hf_sum.sub hg_sum
  have hsub : (∑' k, f a k) - (∑' k, g k) =
      (∑ k ∈ s, (f a k - g k)) + ∑' k : ↑(s : Set β)ᶜ, (f a k - g k) := by
    rw [← hf_sum.tsum_sub hg_sum, ← hdiff_sum.sum_add_tsum_compl (s := s)]
  rw [dist_eq_norm, hsub]
  have hbound_compl : Summable (fun k : ↑(s : Set β)ᶜ => bound k) :=
    hbound_sum.subtype (fun k => k ∈ (s : Set β)ᶜ)
  have hdiff_norm_compl : Summable (fun k : ↑(s : Set β)ᶜ => ‖f a k - g k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (norm_sub_le _ _).trans (add_le_add (ha_bound k) (hg_bound k)))
      (hbound_compl.add hbound_compl)
  have htail_diff : ‖∑' k : ↑(s : Set β)ᶜ, (f a k - g k)‖ ≤ ε / 4 := by
    calc ‖∑' k : ↑(s : Set β)ᶜ, (f a k - g k)‖
        ≤ ∑' k : ↑(s : Set β)ᶜ, ‖f a k - g k‖ := norm_tsum_le_tsum_norm hdiff_norm_compl
      _ ≤ ∑' k : ↑(s : Set β)ᶜ, (2 * bound k) := by
          apply Summable.tsum_le_tsum _ hdiff_norm_compl (hbound_compl.mul_left 2)
          intro k
          have h1 := norm_sub_le (f a k) (g k)
          have h2 := ha_bound k
          have h3 := hg_bound k
          linarith
      _ = 2 * ∑' k : ↑(s : Set β)ᶜ, bound k := tsum_mul_left
      _ ≤ 2 * (ε / 8) := by linarith
      _ = ε / 4 := by ring
  calc ‖(∑ k ∈ s, (f a k - g k)) + ∑' k : ↑(s : Set β)ᶜ, (f a k - g k)‖
      ≤ ‖∑ k ∈ s, (f a k - g k)‖ + ‖∑' k : ↑(s : Set β)ᶜ, (f a k - g k)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le ha_fin htail_diff
    _ < ε := by linarith

/-- Auxiliary helper declaration. -/
lemma summable_exp_neg_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_nonneg (-c))
        (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa [neg_sq] using hnat

/-- Auxiliary helper declaration. -/
lemma summable_exp_neg_latticePoint (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c * ‖latticePoint k‖ ^ 2)) := by
  have hnorm : ∀ (n : ℕ) (k : Fin n → ℤ),
      Real.exp (-c * ‖latticePoint k‖ ^ 2) = ∏ i : Fin n, Real.exp (-c * (k i : ℝ) ^ 2) := by
    intro n k
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [latticePoint]
  simp_rw [hnorm]
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have h1 := (summable_exp_neg_sq_int hc).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _)
      (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    refine (e.summable_iff (f := fun k : Fin (d + 1) → ℤ =>
      ∏ i : Fin (d + 1), Real.exp (-c * (k i : ℝ) ^ 2))).mp ?_
    refine h1.congr fun p => ?_
    change Real.exp (-c * (p.1 : ℝ) ^ 2) * ∏ i : Fin d, Real.exp (-c * (p.2 i : ℝ) ^ 2) =
      ∏ i : Fin (d + 1), Real.exp (-c * ((e p i : ℤ) : ℝ) ^ 2)
    rw [Fin.prod_univ_succ]
    simp [e, Fin.consEquiv]

/-- Auxiliary helper declaration. -/
lemma smoothedBallIndicator_tail_bound (d : ℕ) {R σ : ℝ} (hR : 0 < R)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {y : EuclideanSpace ℝ (Fin d)} (hy : max (2 * R) 2 < ‖y‖) :
    0 ≤ smoothedBallIndicator d R σ y ∧
    smoothedBallIndicator d R σ y ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
        (d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8) := by
  have hkern_nonneg : ∀ z, 0 ≤ gaussianKernel d σ (y - z) := by
    intro z
    unfold gaussianKernel
    positivity
  refine ⟨MeasureTheory.integral_nonneg hkern_nonneg, ?_⟩
  have h2R : 2 * R ≤ ‖y‖ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy)
  have h2 : 2 ≤ ‖y‖ := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hy)
  have hpt : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      gaussianKernel d σ (y - z) ≤
        (d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8) := by
    intro z hz
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hdiff : ‖y‖ / 2 ≤ ‖y - z‖ := by
      have := norm_sub_norm_le y z
      linarith
    have hsq : ‖y‖ ^ 2 / 4 ≤ ‖y - z‖ ^ 2 := by nlinarith
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
    have hσ2_le : σ ^ 2 ≤ 1 := by nlinarith
    have hpi_y : 1 ≤ Real.pi * ‖y‖ ^ 2 / 8 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hexp_le : -Real.pi * ‖y - z‖ ^ 2 / σ ^ 2 ≤
        -(1 / σ ^ 2) + (-Real.pi * ‖y‖ ^ 2 / 8) := by
      have h1 : Real.pi * (‖y‖ ^ 2 / 4) / σ ^ 2 ≤ Real.pi * ‖y - z‖ ^ 2 / σ ^ 2 := by
        apply div_le_div_of_nonneg_right _ hσ2_pos.le
        exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      have h2' : 1 / σ ^ 2 ≤ Real.pi * ‖y‖ ^ 2 / 8 / σ ^ 2 :=
        div_le_div_of_nonneg_right hpi_y hσ2_pos.le
      have h3' : Real.pi * ‖y‖ ^ 2 / 8 ≤ Real.pi * ‖y‖ ^ 2 / 8 / σ ^ 2 := by
        rw [le_div_iff₀ hσ2_pos]
        nlinarith [Real.pi_pos, sq_nonneg ‖y‖]
      have h4 : Real.pi * (‖y‖ ^ 2 / 4) / σ ^ 2 =
          Real.pi * ‖y‖ ^ 2 / 8 / σ ^ 2 + Real.pi * ‖y‖ ^ 2 / 8 / σ ^ 2 := by ring
      have h5 : -Real.pi * ‖y - z‖ ^ 2 / σ ^ 2 = -(Real.pi * ‖y - z‖ ^ 2 / σ ^ 2) := by ring
      have h6 : -Real.pi * ‖y‖ ^ 2 / 8 = -(Real.pi * ‖y‖ ^ 2 / 8) := by ring
      linarith
    have hfac : σ ^ (-(d : ℤ)) * Real.exp (-(1 / σ ^ 2)) ≤ (d.factorial : ℝ) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      have hinv_ge : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le
      have hinv_le_sq : σ⁻¹ ≤ 1 / σ ^ 2 := by
        rw [one_div, inv_le_inv₀ hσ_pos hσ2_pos]
        nlinarith
      have h1 := Real.pow_div_factorial_le_exp (σ⁻¹) (by positivity) d
      have h2' : Real.exp (σ⁻¹) ≤ Real.exp (1 / σ ^ 2) := Real.exp_le_exp.mpr hinv_le_sq
      have h3 : (σ⁻¹) ^ d / (d.factorial : ℝ) ≤ Real.exp (1 / σ ^ 2) := h1.trans h2'
      rw [Real.exp_neg]
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      rw [div_le_iff₀ hfac_pos] at h3
      have hexp_pos : 0 < Real.exp (1 / σ ^ 2) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      linarith
    unfold gaussianKernel
    calc σ ^ (-(d : ℤ)) * Real.exp (-Real.pi * ‖y - z‖ ^ 2 / σ ^ 2)
        ≤ σ ^ (-(d : ℤ)) * Real.exp (-(1 / σ ^ 2) + (-Real.pi * ‖y‖ ^ 2 / 8)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = (σ ^ (-(d : ℤ)) * Real.exp (-(1 / σ ^ 2))) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8) := by
          rw [Real.exp_add]; ring
      _ ≤ (d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8) := by
          exact mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
  have hint : IntegrableOn (fun z => gaussianKernel d σ (y - z))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
    have hcont : Continuous (fun z => gaussianKernel d σ (y - z)) := by
      unfold gaussianKernel
      fun_prop
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top
  have hconst_int : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin d) => (d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    integrableOn_const (hs := hvol.ne)
  calc smoothedBallIndicator d R σ y
      ≤ ∫ _z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ((d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8)) :=
        setIntegral_mono_on hint hconst_int measurableSet_closedBall hpt
    _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
          (d.factorial : ℝ) * Real.exp (-Real.pi * ‖y‖ ^ 2 / 8) := by
        rw [setIntegral_const, smul_eq_mul, mul_assoc]

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
