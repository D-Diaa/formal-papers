module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1Core1

/-!
# Lattice-Point Sphere Averaging and `L¹` Bounds for Spherical Dirichlet Kernels

This module establishes sharp two-sided bounds of order `R ^ ((d - 1) / 2)` for the `L¹(𝕋^d)`
norm (Lebesgue constant) of the `d`-dimensional spherical Dirichlet kernel
`D_R(x) = ∑_{‖k‖ ≤ R} e^{2π i ⟨k, x⟩}` for every dimension `d ≥ 2`:

1. **Upper bound (`sphericalLebesgueConstant_le`)**: Splitting `D_R = S_{R,1} + (D_R - S_{R,1})`
   using the Gaussian-smoothed Dirichlet kernel `S_{R,1}` at scale `σ = 1`, we control
   `‖D_R - S_{R,1}‖_{L²(𝕋^d)} ≲ R^{(d-1)/2}` via Parseval's identity, Gaussian tail decay, and
   lattice-shell counting, while controlling `‖S_{R,1}‖_{L¹(𝕋^d)} ≲ R^{(d-1)/2}` via Poisson
   summation and the `O(t^{-1/2})` Bessel decay bound.
2. **Lower bound (`sphericalLebesgueConstant_ge`)**: Restricting to a small centered ball
   `B_ε(0) ⊆ [-1/2, 1/2]^d`, the `m = 0` Hankel main term contributes `≳ ε^{(d-1)/2} R^{(d-1)/2}`
   via radial integration and `|cos θ| ≥ cos² θ`, whereas the `m ≠ 0` Poisson tail contributes
   `≲ ε^d R^{(d-1)/2}` and the `L²` smoothing discrepancy contributes `≲ ε^{d/2} R^{(d-1)/2}`
   by Cauchy–Schwarz. Since `(d - 1) / 2 < d / 2 < d`, choosing `ε = ε(d)` sufficiently small
   yields `‖D_R‖_{L¹(𝕋^d)} ≥ c_d R^{(d-1)/2}` for all `R ≥ 1`.
3. **Two-sided asymptotic order and divergence** (`sphericalLebesgueConstant_asymp`,
   `tendsto_sphericalLebesgueConstant_atTop`).
-/

@[expose] public section

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1

open MeasureTheory Filter Topology Real
open PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet

/-! ### Kernel Asymptotics and Smoothed `L¹` Bounds -/

/-- Hankel leading-order asymptotic for the ball Fourier kernel `K_R(ξ)` when `2π R ‖ξ‖ ≥ 1`. -/
lemma abs_ballFourierKernel_sub_asymptotic_le (d : ℕ) (_hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 1 ≤ 2 * Real.pi * R * ‖ξ‖) :
    |ballFourierKernel d R ξ -
        (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) *
          Real.cos (2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) + 1) * Real.pi / 4)| ≤
      hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
        R ^ (((d : ℝ) - 3) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 3) / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hξ_pos : 0 < ‖ξ‖ := by
    by_contra h
    push Not at h
    have h0 : ‖ξ‖ = 0 := le_antisymm h (norm_nonneg ξ)
    rw [h0, mul_zero] at hξ
    linarith
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  have hK : ballFourierKernel d R ξ =
      (R / ‖ξ‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) := by
    simp [ballFourierKernel, hξ_ne]
  have hν : (-1 : ℝ) / 2 < (d : ℝ) / 2 := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have h_hankel := besselJ_hankel_asymptotic hν hξ
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at h_hankel
  have hc_pos : 0 < (R / ‖ξ‖) ^ ((d : ℝ) / 2) := by positivity
  have hmul :
      |(R / ‖ξ‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) -
        (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
          (√(2 / (Real.pi * (2 * Real.pi * R * ‖ξ‖))) *
            Real.cos (2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) / 2) * Real.pi / 2 - Real.pi / 4))| ≤
      (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
        (hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi * R * ‖ξ‖) ^ ((3 : ℝ) / 2)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left h_hankel hc_pos.le
  have hcos :
      2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) / 2) * Real.pi / 2 - Real.pi / 4 =
        2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) + 1) * Real.pi / 4 := by ring
  have hsqrt :
      √(2 / (Real.pi * (2 * Real.pi * R * ‖ξ‖))) =
        (1 / Real.pi) * R ^ (-(1 / 2 : ℝ)) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) := by
    have h1 : 2 / (Real.pi * (2 * Real.pi * R * ‖ξ‖)) =
        (1 / Real.pi) ^ 2 * (R⁻¹ * ‖ξ‖⁻¹) := by
      field_simp
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.inv_rpow hR.le, Real.inv_rpow hξ_pos.le,
      ← Real.rpow_neg hR.le, ← Real.rpow_neg hξ_pos.le]
    ring
  have hmain :
      (R / ‖ξ‖) ^ ((d : ℝ) / 2) * √(2 / (Real.pi * (2 * Real.pi * R * ‖ξ‖))) =
        (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [hsqrt, Real.div_rpow hR.le hξ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hξ_pos.le]
    have hR_exp : R ^ ((d : ℝ) / 2) * R ^ (-(1 / 2 : ℝ)) = R ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    have hξ_exp : ‖ξ‖ ^ (-((d : ℝ) / 2)) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) = ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [← Real.rpow_add hξ_pos]; congr 1; ring
    calc
      R ^ ((d : ℝ) / 2) * ‖ξ‖ ^ (-((d : ℝ) / 2)) *
          ((1 / Real.pi) * R ^ (-(1 / 2 : ℝ)) * ‖ξ‖ ^ (-(1 / 2 : ℝ)))
        = (1 / Real.pi) * (R ^ ((d : ℝ) / 2) * R ^ (-(1 / 2 : ℝ))) *
            (‖ξ‖ ^ (-((d : ℝ) / 2)) * ‖ξ‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
            rw [hR_exp, hξ_exp]
  have hrem :
      (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
          (hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi * R * ‖ξ‖) ^ ((3 : ℝ) / 2)) =
        hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
          R ^ (((d : ℝ) - 3) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 3) / 2)) := by
    rw [Real.div_rpow hR.le hξ_pos.le,
      Real.mul_rpow (by positivity) hξ_pos.le,
      Real.mul_rpow h2pi.le hR.le]
    have hR_exp : R ^ ((d : ℝ) / 2) / R ^ ((3 : ℝ) / 2) = R ^ (((d : ℝ) - 3) / 2) := by
      rw [← Real.rpow_sub hR]; congr 1; ring
    have hξ_exp :
        (‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ * (‖ξ‖ ^ ((3 : ℝ) / 2))⁻¹ = ‖ξ‖ ^ (-(((d : ℝ) + 3) / 2)) := by
      rw [← Real.rpow_neg hξ_pos.le, ← Real.rpow_neg hξ_pos.le, ← Real.rpow_add hξ_pos]
      congr 1; ring
    calc
      R ^ ((d : ℝ) / 2) / ‖ξ‖ ^ ((d : ℝ) / 2) *
          (hankelRemainderBound ((d : ℝ) / 2) /
            ((2 * Real.pi) ^ ((3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) * ‖ξ‖ ^ ((3 : ℝ) / 2)))
        = hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
            (R ^ ((d : ℝ) / 2) / R ^ ((3 : ℝ) / 2)) *
            ((‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ * (‖ξ‖ ^ ((3 : ℝ) / 2))⁻¹) := by ring
      _ = hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
            R ^ (((d : ℝ) - 3) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 3) / 2)) := by
            rw [hR_exp, hξ_exp]
  rw [hK]
  calc
    |(R / ‖ξ‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) -
        (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) *
          Real.cos (2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) + 1) * Real.pi / 4)|
      = |(R / ‖ξ‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖) -
          (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
            (√(2 / (Real.pi * (2 * Real.pi * R * ‖ξ‖))) *
              Real.cos (2 * Real.pi * R * ‖ξ‖ - ((d : ℝ) / 2) * Real.pi / 2 - Real.pi / 4))| := by
            rw [← mul_assoc, hmain, hcos]
    _ ≤ (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
          (hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi * R * ‖ξ‖) ^ ((3 : ℝ) / 2)) := hmul
    _ = hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
          R ^ (((d : ℝ) - 3) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 3) / 2)) := hrem

/-- Decomposition of the Gaussian-smoothed Dirichlet kernel into its `m = 0` principal term
and the non-zero lattice translate tail `poissonTailKernel`. -/
lemma smoothedDirichletKernel_eq_main_add_tail (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedDirichletKernel d R x =
      ((ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) +
        poissonTailKernel d R x : ℝ) : ℂ) := by
  have hps := poissonSummation_smoothedDirichlet d hd hR (show (0 : ℝ) < 1 by norm_num) x
  have hnat : Summable (fun n : ℕ => Real.exp (-(Real.pi / 2) * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(Real.pi / 2))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith [Real.pi_pos]
  have h1D : Summable (fun n : ℤ => Real.exp (-(Real.pi / 2) * (n : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, by simpa using hnat⟩
  have hprod : ∀ k : ℕ,
      Summable (fun m : Fin k → ℤ => ∏ i : Fin k, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2)) := by
    intro k
    induction k with
    | zero => exact Summable.of_finite
    | succ k ih =>
      rw [← Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ))]
      have hmul : Summable (fun p : ℤ × (Fin k → ℤ) =>
          Real.exp (-(Real.pi / 2) * (p.1 : ℝ) ^ 2) *
            ∏ i : Fin k, Real.exp (-(Real.pi / 2) * (p.2 i : ℝ) ^ 2)) :=
        h1D.mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
          (fun _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
      refine hmul.congr fun p => ?_
      simp [Fin.prod_univ_succ]
  set f : (Fin d → ℤ) → ℝ := fun m =>
    ballFourierKernel d R (x + latticePoint m) * Real.exp (-Real.pi * ‖x + latticePoint m‖ ^ 2)
  have hf_sum : Summable f := by
    refine Summable.of_norm ?_
    have hmaj : Summable (fun m : Fin d → ℤ =>
        (unitBallVol d * R ^ d * Real.exp (Real.pi * ‖x‖ ^ 2)) *
          ∏ i : Fin d, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2)) :=
      (hprod d).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hK := abs_ballFourierKernel_le_volume d hd hR (x + latticePoint m)
    have hnorm_sq : ‖latticePoint m‖ ^ 2 ≤ 2 * ‖x + latticePoint m‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have htri : ‖latticePoint m‖ ≤ ‖x + latticePoint m‖ + ‖x‖ := by
        calc ‖latticePoint m‖ = ‖(x + latticePoint m) - x‖ := by abel_nf
          _ ≤ ‖x + latticePoint m‖ + ‖x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖x + latticePoint m‖ - ‖x‖), norm_nonneg (latticePoint m)]
    have hlp_sq : ‖latticePoint m‖ ^ 2 = ∑ i : Fin d, (m i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      congr 1; ext i
      simp [latticePoint, Real.norm_eq_abs]
    have hexp : Real.exp (-Real.pi * ‖x + latticePoint m‖ ^ 2) ≤
        Real.exp (Real.pi * ‖x‖ ^ 2) *
          ∏ i : Fin d, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum, ← hlp_sq]
      nlinarith [Real.pi_pos]
    have hvol_nn : 0 ≤ unitBallVol d * R ^ d := by
      have := unitBallVol_pos d
      positivity
    calc |ballFourierKernel d R (x + latticePoint m)| *
          Real.exp (-Real.pi * ‖x + latticePoint m‖ ^ 2)
        ≤ (unitBallVol d * R ^ d) * Real.exp (-Real.pi * ‖x + latticePoint m‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ ≤ (unitBallVol d * R ^ d) *
          (Real.exp (Real.pi * ‖x‖ ^ 2) *
            ∏ i : Fin d, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp hvol_nn
      _ = (unitBallVol d * R ^ d * Real.exp (Real.pi * ‖x‖ ^ 2)) *
          ∏ i : Fin d, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2) := by ring
  have hsplit : ∑' m : Fin d → ℤ, f m =
      ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) + poissonTailKernel d R x := by
    rw [hf_sum.tsum_eq_add_tsum_ite 0]
    have h0 : f 0 = ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
      have hlp0 : latticePoint (0 : Fin d → ℤ) = 0 := by
        ext i; simp [latticePoint]
      simp [f, hlp0]
    rw [h0]
    congr 1
    unfold poissonTailKernel
    have hind : (fun m : Fin d → ℤ => if m = 0 then (0 : ℝ) else f m) =
        ({m : Fin d → ℤ | m ≠ 0}).indicator f := by
      ext m
      by_cases hm : m = 0 <;> simp [Set.indicator, hm]
    rw [hind, ← tsum_subtype ({m : Fin d → ℤ | m ≠ 0}) f]
    rfl
  calc smoothedDirichletKernel d R x
      = ∑' m : Fin d → ℤ, (f m : ℂ) := by
        change ∑' k : Fin d → ℤ,
            (smoothedBallIndicator d R 1 (latticePoint k) : ℂ) *
              (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) = _
        rw [hps]
        congr 1; ext m
        simp [f]
    _ = ((∑' m : Fin d → ℤ, f m : ℝ) : ℂ) := (Complex.ofReal_tsum f).symm
    _ = ((ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) +
          poissonTailKernel d R x : ℝ) : ℂ) := by rw [hsplit]


private lemma summable_exp_neg_lattice_sq_fp14 (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun m : Fin d → ℤ => Real.exp (-Real.pi * ‖x + latticePoint m‖ ^ 2)) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-(Real.pi / 2) * (n : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => Real.exp (-(Real.pi / 2) * (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (Real.exp_nonneg (-(Real.pi / 2)))
          (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])))
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | n
        · simp
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Real.pi_pos]
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, ?_⟩
    simpa using hnat
  have hprod : ∀ n : ℕ,
      Summable (fun m : Fin n → ℤ => ∏ i : Fin n, Real.exp (-(Real.pi / 2) * (m i : ℝ) ^ 2)) := by
    intro n
    induction n with
    | zero => exact Summable.of_finite
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
      change Summable (fun p : ℤ × (Fin n → ℤ) =>
        ∏ i : Fin (n + 1),
          Real.exp (-(Real.pi / 2) * ((Fin.cons p.1 p.2 : Fin (n + 1) → ℤ) i : ℝ) ^ 2))
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact h1.mul_of_nonneg ih (fun _ => Real.exp_nonneg _)
        (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun m => ?_)
    ((hprod d).mul_left (Real.exp (Real.pi * ‖x‖ ^ 2)))
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, latticePoint]
  have hcoord : ∀ i : Fin d,
      -Real.pi * (x i + (m i : ℝ)) ^ 2 ≤
        Real.pi * (x i) ^ 2 + -(Real.pi / 2) * (m i : ℝ) ^ 2 := by
    intro i
    have h0 : 0 ≤ (2 * x i + (m i : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [Real.pi_pos]
  calc
    -Real.pi * ∑ i : Fin d, (x i + (m i : ℝ)) ^ 2
        = ∑ i : Fin d, (-Real.pi * (x i + (m i : ℝ)) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin d, (Real.pi * (x i) ^ 2 + -(Real.pi / 2) * (m i : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = Real.pi * ∑ i : Fin d, (x i) ^ 2 + ∑ i : Fin d, -(Real.pi / 2) * (m i : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma integral_tsum_lattice_eq (d : ℕ) {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ ξ, 0 ≤ G ξ) (hG_int : Integrable G volume)
    (hG_sum : ∀ x, Summable (fun m : Fin d → ℤ => G (x + latticePoint m))) :
    IntegrableOn (fun x => ∑' m : Fin d → ℤ, G (x + latticePoint m)) (unitCube d) volume ∧
      ∫ x in unitCube d, (∑' m : Fin d → ℤ, G (x + latticePoint m)) = ∫ ξ, G ξ := by
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}
  have hQ₀_meas : MeasurableSet Q₀ := by
    have : Q₀ = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ico
      (-1 / 2 : ℝ) (1 / 2) := by
      ext x; simp [Q₀]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hQ₀_sub : Q₀ ⊆ unitCube d := fun x hx i => Set.Ico_subset_Icc_self (hx i)
  have hQ₀_vol : volume Q₀ = 1 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
    have hpre : Q₀ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun _ : Fin d => Set.Ico (-1 / 2 : ℝ) (1 / 2)) := by
      ext x; simp [Q₀]
    rw [hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      volume_pi_pi]
    simp only [Real.volume_Ico]
    norm_num
  have hQ₀_ae : (unitCube d : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] Q₀ := by
    have hdiff : volume (unitCube d \ Q₀) = 0 := by
      rw [measure_sdiff hQ₀_sub hQ₀_meas.nullMeasurableSet
        (by rw [hQ₀_vol]; exact ENNReal.one_ne_top),
        volume_unitCube, hQ₀_vol, tsub_self]
    exact MeasureTheory.ae_eq_set.mpr ⟨hdiff, by rw [Set.sdiff_eq_empty.mpr hQ₀_sub, measure_empty]⟩
  let S : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m => {ξ | ∀ i : Fin d, ξ i - (m i : ℝ) ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m => by
    have : S m = ⋂ i : Fin d,
        (fun ξ : EuclideanSpace ℝ (Fin d) => ξ i - (m i : ℝ)) ⁻¹' Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
      ext ξ; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage
        (((EuclideanSpace.proj i).continuous.sub continuous_const).measurable)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h₁ h₂
    apply hne
    funext i
    have hi₁ := h₁ i
    have hi₂ := h₂ i
    have hlt1 : ((m₁ i : ℝ) - (m₂ i : ℝ)) < 1 := by linarith [hi₁.1, hi₂.2]
    have hlt2 : -1 < ((m₁ i : ℝ) - (m₂ i : ℝ)) := by linarith [hi₁.2, hi₂.1]
    have h1 : m₁ i - m₂ i < 1 := by exact_mod_cast hlt1
    have h2 : -1 < m₁ i - m₂ i := by exact_mod_cast hlt2
    omega
  have hS_union : ⋃ m : Fin d → ℤ, S m = Set.univ := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i => ⌊ξ i + 1 / 2⌋, fun i => ?_⟩
    constructor
    · linarith [Int.floor_le (ξ i + 1 / 2)]
    · linarith [Int.lt_floor_add_one (ξ i + 1 / 2)]
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑' m : Fin d → ℤ, G (x + latticePoint m)
  have hH_meas : Measurable H :=
    Measurable.tsum fun m => hG_meas.comp (measurable_id.add measurable_const)
  have hH_nn : ∀ x, 0 ≤ H x := fun x => tsum_nonneg fun m => hG_nn _
  have hlint_eq : ∫⁻ x in Q₀, ENNReal.ofReal (H x) = ∫⁻ ξ, ENNReal.ofReal (G ξ) := by
    have hpt : ∀ x, ENNReal.ofReal (H x) = ∑' m : Fin d → ℤ, ENNReal.ofReal (G (x +
      latticePoint m)) :=
      fun x => ENNReal.ofReal_tsum_of_nonneg (fun m => hG_nn _) (hG_sum x)
    simp_rw [hpt]
    rw [lintegral_tsum (f := fun m x => ENNReal.ofReal (G (x + latticePoint m))) (fun m =>
      (ENNReal.measurable_ofReal.comp (hG_meas.comp
        (measurable_id.add measurable_const))).aemeasurable)]
    have hterm : ∀ m : Fin d → ℤ,
        ∫⁻ x in Q₀, ENNReal.ofReal (G (x + latticePoint m)) =
          ∫⁻ ξ in S m, ENNReal.ofReal (G ξ) := by
      intro m
      rw [← lintegral_indicator hQ₀_meas, ← lintegral_indicator (hS_meas m)]
      rw [← lintegral_sub_right_eq_self _ (latticePoint m)]
      congr 1; ext ξ
      by_cases h : ξ ∈ S m
      · have h' : ξ - latticePoint m ∈ Q₀ := by
          intro i
          simpa [PiLp.sub_apply, latticePoint] using h i
        simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
      · have h' : ξ - latticePoint m ∉ Q₀ := by
          intro hx; apply h; intro i
          simpa [PiLp.sub_apply, latticePoint] using hx i
        simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hterm]
    rw [← lintegral_iUnion hS_meas hS_disj, hS_union, Measure.restrict_univ]
  have hfin : ∫⁻ x in Q₀, ‖H x‖ₑ < ⊤ := by
    rw [lintegral_eNorm_of_nonneg hH_nn, hlint_eq, ← lintegral_eNorm_of_nonneg hG_nn]
    exact hG_int.2
  have hH_int_Q₀ : IntegrableOn H Q₀ volume := ⟨hH_meas.aestronglyMeasurable, hfin⟩
  have hrestrict : volume.restrict (unitCube d) = volume.restrict Q₀ :=
    Measure.restrict_congr_set hQ₀_ae
  refine ⟨?_, ?_⟩
  · simpa [IntegrableOn, hrestrict] using hH_int_Q₀
  · rw [hrestrict,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hH_nn)
        hH_meas.aestronglyMeasurable,
      hlint_eq,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG_nn)
        hG_meas.aestronglyMeasurable]

/-- `L¹(𝕋^d)` upper bound of order `R^{(d-1)/2}` for the Gaussian-smoothed Dirichlet kernel
in every dimension `d ≥ 2`. -/
lemma integral_norm_smoothedDirichletKernel_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in unitCube d, ‖smoothedDirichletKernel d R x‖ ≤
        C * R ^ (((d : ℝ) - 1) / 2) := by
  let A : ℝ := max 0 ((√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi))
  have hA_nn : 0 ≤ A := le_max_left _ _
  let I_d : ℝ := ∫ r in Set.Ioi (0 : ℝ), r ^ (((d : ℝ) - 3) / 2) * Real.exp (-Real.pi * r ^ 2)
  have hI_int : IntegrableOn (fun r : ℝ => r ^ (((d : ℝ) - 3) / 2) * Real.exp (-Real.pi * r ^ 2))
      (Set.Ioi (0 : ℝ)) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    exact (integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith)).integrableOn
  have hI_nn : 0 ≤ I_d :=
    setIntegral_nonneg measurableSet_Ioi fun r hr => by
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_nonneg _)
  let C : ℝ := (d : ℝ) * unitBallVol d *
    (unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) + A * I_d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hvol_pos : 0 < unitBallVol d := unitBallVol_pos d
  have hC_pos : 0 < C := by
    have h1 : 0 < unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) := by positivity
    have h2 : 0 ≤ A * I_d := mul_nonneg hA_nn hI_nn
    exact mul_pos (mul_pos hd_pos hvol_pos) (by linarith)
  refine ⟨C, hC_pos, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let r₀ : ℝ := 1 / (2 * Real.pi * R)
  have hr₀_pos : 0 < r₀ := by positivity
  let g : ℝ → ℝ := fun r =>
    (if r < r₀ then unitBallVol d * R ^ d
     else A * R ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2))) *
    Real.exp (-Real.pi * r ^ 2)
  have hg_meas : Measurable g := by
    refine Measurable.mul ?_ (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.pow_const 2)))
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const
      ((measurable_const.mul measurable_const).mul (measurable_id.pow_const _))
  have hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r := fun r hr => by
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    split_ifs
    · positivity
    · exact mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (le_of_lt hR_pos) _))
        (Real.rpow_nonneg hr _)
  have hker_le_g : ∀ ξ : EuclideanSpace ℝ (Fin d),
      |ballFourierKernel d R ξ| * Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ g ‖ξ‖ := by
    intro ξ
    dsimp only [g]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    split_ifs with hlt
    · exact abs_ballFourierKernel_le_volume d (by omega) hR_pos ξ
    · have hξ : 1 ≤ 2 * Real.pi * R * ‖ξ‖ := by
        have hge : r₀ ≤ ‖ξ‖ := not_lt.mp hlt
        dsimp only [r₀] at hge
        have h2pR : 0 < 2 * Real.pi * R := by positivity
        rwa [div_le_iff₀ h2pR, mul_comm] at hge
      have hb := abs_ballFourierKernel_le d (by omega) hR_pos hξ
      have hAle : (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) ≤ A :=
        le_max_right _ _
      calc
        |ballFourierKernel d R ξ|
            ≤ (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
                R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := hb
        _ ≤ A * R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
            gcongr
  have hg_le_exp : ∀ ξ : EuclideanSpace ℝ (Fin d),
      g ‖ξ‖ ≤ max (unitBallVol d * R ^ d)
        (A * R ^ (((d : ℝ) - 1) / 2) * r₀ ^ (-(((d : ℝ) + 1) / 2))) *
        Real.exp (-Real.pi * ‖ξ‖ ^ 2) := by
    intro ξ
    dsimp only [g]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    split_ifs with hlt
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hge : r₀ ≤ ‖ξ‖ := not_lt.mp hlt
      have hrpow : ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) ≤ r₀ ^ (-(((d : ℝ) + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hr₀_pos hge (by linarith [hd_pos])
      exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg hA_nn (Real.rpow_nonneg
        (le_of_lt hR_pos) _))
  have hg_sum : ∀ x : EuclideanSpace ℝ (Fin d),
      Summable (fun m : Fin d → ℤ => g ‖x + latticePoint m‖) := fun x =>
    Summable.of_nonneg_of_le (fun m => hg_nn _ (norm_nonneg _))
      (fun m => hg_le_exp _) ((summable_exp_neg_lattice_sq_fp14 d x).mul_left _)
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖smoothedDirichletKernel d R x‖ ≤ ∑' m : Fin d → ℤ, g ‖x + latticePoint m‖ := by
    intro x
    have hpois := poissonSummation_smoothedDirichlet d (by omega) hR_pos zero_lt_one x
    change ‖∑' k : Fin d → ℤ, (smoothedBallIndicator d R 1 (latticePoint k) : ℂ) *
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)‖ ≤ _
    rw [hpois]
    have hterm_norm : ∀ m : Fin d → ℤ,
        ‖(ballFourierKernel d R (x + latticePoint m) : ℂ) *
          (Real.exp (-Real.pi * 1 ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ)‖ ≤
          g ‖x + latticePoint m‖ := by
      intro m
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)]
      simpa using hker_le_g (x + latticePoint m)
    have hnorm_sum : Summable (fun m : Fin d → ℤ =>
        ‖(ballFourierKernel d R (x + latticePoint m) : ℂ) *
          (Real.exp (-Real.pi * 1 ^ 2 * ‖x + latticePoint m‖ ^ 2) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm (hg_sum x)
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hterm_norm (hg_sum x))
  let h₁ : ℝ → ℝ :=
    (Set.Ioc 0 r₀).indicator (fun r => unitBallVol d * R ^ d * r ^ (d - 1))
  let h₂ : ℝ → ℝ :=
    fun r => A * R ^ (((d : ℝ) - 1) / 2) * (r ^ (((d : ℝ) - 3) / 2) * Real.exp (-Real.pi * r ^ 2))
  have hh₁_int : IntegrableOn h₁ (Set.Ioi (0 : ℝ)) := by
    have hcont : Continuous (fun r : ℝ => unitBallVol d * R ^ d * r ^ (d - 1)) :=
      continuous_const.mul (continuous_pow (d - 1))
    have hioc : IntegrableOn (fun r : ℝ => unitBallVol d * R ^ d * r ^ (d - 1)) (Set.Ioc 0 r₀) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact (hioc.integrable_indicator measurableSet_Ioc).integrableOn
  have hh₂_int : IntegrableOn h₂ (Set.Ioi (0 : ℝ)) :=
    hI_int.const_mul (A * R ^ (((d : ℝ) - 1) / 2))
  have hrad_le : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (d - 1) * g r ≤ h₁ r + h₂ r := by
    intro r hr
    have hr_pos : 0 < r := hr
    dsimp only [g, h₁, h₂]
    split_ifs with hlt
    · have hmem : r ∈ Set.Ioc 0 r₀ := ⟨hr_pos, le_of_lt hlt⟩
      rw [Set.indicator_of_mem hmem]
      have hexp : Real.exp (-Real.pi * r ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg r])
      have h2nn : 0 ≤ A * R ^ (((d : ℝ) - 1) / 2) *
          (r ^ (((d : ℝ) - 3) / 2) * Real.exp (-Real.pi * r ^ 2)) :=
        mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (le_of_lt hR_pos) _))
          (mul_nonneg (Real.rpow_nonneg (le_of_lt hr_pos) _) (Real.exp_nonneg _))
      have h1le : r ^ (d - 1) * (unitBallVol d * R ^ d * Real.exp (-Real.pi * r ^ 2)) ≤
          unitBallVol d * R ^ d * r ^ (d - 1) := by
        have : unitBallVol d * R ^ d * r ^ (d - 1) * Real.exp (-Real.pi * r ^ 2) ≤
            unitBallVol d * R ^ d * r ^ (d - 1) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        linarith
      linarith
    · have h1nn : 0 ≤ (Set.Ioc 0 r₀).indicator (fun r => unitBallVol d * R ^ d * r ^ (d -
      1)) r := by
        by_cases hmem : r ∈ Set.Ioc 0 r₀
        · rw [Set.indicator_of_mem hmem]; positivity
        · rw [Set.indicator_of_notMem hmem]
      have hrpow_eq : r ^ (d - 1) * r ^ (-(((d : ℝ) + 1) / 2)) = r ^ (((d : ℝ) - 3) / 2) := by
        rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr_pos, Nat.cast_sub (by omega : 1 ≤ d)]
        congr 1
        simp only [Nat.cast_one]
        ring
      have heq : r ^ (d - 1) *
          (A * R ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2)) * Real.exp (-Real.pi * r ^ 2)) =
          A * R ^ (((d : ℝ) - 1) / 2) * (r ^ (((d : ℝ) -
            3) / 2) * Real.exp (-Real.pi * r ^ 2)) := by
        rw [← hrpow_eq]; ring
      linarith
  have hrad_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * g r) (Set.Ioi (0 : ℝ)) := by
    refine (hh₁_int.add hh₂_int).mono'
      (((measurable_id.pow_const (d - 1)).mul hg_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) _) (hg_nn r (le_of_lt hr)))]
    exact hrad_le r hr
  have ⟨hG_int, hG_eq⟩ := integral_radial_univ d (by omega) hg_meas hg_nn hrad_int
  have hG_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) => g ‖ξ‖) :=
    hg_meas.comp continuous_norm.measurable
  have ⟨hH_int, hH_eq⟩ := integral_tsum_lattice_eq d hG_meas (fun ξ => hg_nn _ (norm_nonneg _))
    hG_int hg_sum
  have h1_int_eq : ∫ r in Set.Ioi (0 : ℝ), h₁ r =
      unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) := by
    dsimp only [h₁]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (le_of_lt hr₀_pos),
      intervalIntegral.integral_const_mul, integral_pow]
    have hd_sub : d - 1 + 1 = d := by omega
    rw [hd_sub, zero_pow (by omega : d ≠ 0), sub_zero]
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hcast]
    dsimp only [r₀]
    have hRr₀ : R ^ d * (1 / (2 * Real.pi * R)) ^ d = (1 / (2 * Real.pi)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc
      unitBallVol d * R ^ d * ((1 / (2 * Real.pi * R)) ^ d / (d : ℝ))
          = unitBallVol d * (R ^ d * (1 / (2 * Real.pi * R)) ^ d) / (d : ℝ) := by ring
      _ = unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) := by rw [hRr₀]
  have h2_int_eq : ∫ r in Set.Ioi (0 : ℝ), h₂ r = A * R ^ (((d : ℝ) - 1) / 2) * I_d := by
    dsimp only [h₂, I_d]
    rw [integral_const_mul]
  have hrad_bound : ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * g r ≤
      unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) + A * R ^ (((d : ℝ) - 1) / 2) * I_d := by
    calc
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * g r
          ≤ ∫ r in Set.Ioi (0 : ℝ), (h₁ r + h₂ r) :=
          setIntegral_mono_on hrad_int (hh₁_int.add hh₂_int) measurableSet_Ioi hrad_le
      _ = (∫ r in Set.Ioi (0 : ℝ), h₁ r) + (∫ r in Set.Ioi (0 : ℝ), h₂ r) :=
          integral_add hh₁_int hh₂_int
      _ = unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) +
        A * R ^ (((d : ℝ) - 1) / 2) * I_d := by
          rw [h1_int_eq, h2_int_eq]
  have hR_pow_ge : 1 ≤ R ^ (((d : ℝ) - 1) / 2) := by
    have hexp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
      linarith
    exact Real.one_le_rpow hR hexp_nn
  calc
    ∫ x in unitCube d, ‖smoothedDirichletKernel d R x‖
        ≤ ∫ x in unitCube d, (∑' m : Fin d → ℤ, g ‖x + latticePoint m‖) :=
        setIntegral_mono_of_nonneg (fun _ _ => norm_nonneg _) (fun x _ => hpt_le x) hH_int
    _ = ∫ ξ : EuclideanSpace ℝ (Fin d), g ‖ξ‖ := hH_eq
    _ = (d : ℝ) * unitBallVol d * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * g r := hG_eq
    _ ≤ (d : ℝ) * unitBallVol d *
          (unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) +
            A * R ^ (((d : ℝ) - 1) / 2) * I_d) :=
        mul_le_mul_of_nonneg_left hrad_bound (mul_nonneg (le_of_lt hd_pos) (le_of_lt hvol_pos))
    _ ≤ (d : ℝ) * unitBallVol d *
          (unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) * R ^ (((d : ℝ) - 1) / 2) +
            A * R ^ (((d : ℝ) - 1) / 2) * I_d) := by
        have hpos1 : 0 ≤ unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) := by positivity
        have : unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) ≤
            unitBallVol d * (1 / (2 * Real.pi)) ^ d / (d : ℝ) * R ^ (((d : ℝ) - 1) / 2) :=
          le_mul_of_one_le_right hpos1 hR_pow_ge
        gcongr
    _ = C * R ^ (((d : ℝ) - 1) / 2) := by
        dsimp only [C]
        ring

/-- Uniform pointwise bound `|poissonTailKernel d R x| ≲ R^{(d-1)/2}` on the ball `‖x‖ ≤ 1/4`. -/
lemma abs_poissonTailKernel_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 / 4 →
      |poissonTailKernel d R x| ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  set c : ℝ := 9 * Real.pi / 16 with hc_def
  have hc : 0 < c := by positivity
  have h1d : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
        (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
          (Real.exp_lt_one_iff.mpr (by linarith only [hc])))
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
          push_cast
          nlinarith only [Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [hc, hn]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
  have hsum_pi : ∀ n : ℕ, Summable (fun m : Fin n → ℤ =>
      ∏ i : Fin n, Real.exp (-c * (m i : ℝ) ^ 2)) := by
    intro n
    induction n with
    | zero => exact Summable.of_finite
    | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
      have hprod : Summable (fun p : ℤ × (Fin n → ℤ) =>
          Real.exp (-c * (p.1 : ℝ) ^ 2) * ∏ i : Fin n, Real.exp (-c * (p.2 i : ℝ) ^ 2)) :=
        h1d.mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
          (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine hprod.congr fun p => ?_
      simp [Fin.prod_univ_succ]
  have hnorm_sq : ∀ m : Fin d → ℤ, ‖latticePoint m‖ ^ 2 = ∑ i : Fin d, (m i : ℝ) ^ 2 := by
    intro m
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [latticePoint, Real.norm_eq_abs, sq_abs]
  have hsum_exp : Summable (fun m : Fin d → ℤ => Real.exp (-c * ‖latticePoint m‖ ^ 2)) := by
    refine (hsum_pi d).congr fun m => ?_
    rw [hnorm_sq m, Finset.mul_sum, Real.exp_sum]
  set A : ℝ :=
    (√(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0) / √(2 * Real.pi) *
      (3 / 4 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) with hA_def
  have hA : 0 < A := by
    have h1 : 0 < √(2 / Real.pi) := by positivity
    have h2 : 0 ≤ max (hankelRemainderBound ((d : ℝ) / 2)) 0 := le_max_right _ _
    have hnum : 0 < √(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0 := by
      linarith only [h1, h2]
    have hden : 0 < √(2 * Real.pi) := by positivity
    have hpow : 0 < (3 / 4 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) := by positivity
    exact mul_pos (div_pos hnum hden) hpow
  set S : ℝ := ∑' m : Fin d → ℤ, Real.exp (-c * ‖latticePoint m‖ ^ 2) with hS_def
  have hS : 0 < S :=
    lt_of_lt_of_le (Real.exp_pos _) (hsum_exp.le_tsum 0 fun _ _ => (Real.exp_pos _).le)
  refine ⟨A * S, mul_pos hA hS, fun R hR x hx => ?_⟩
  have hRpow : 0 ≤ R ^ (((d : ℝ) - 1) / 2) := Real.rpow_nonneg (by linarith only [hR]) _
  have hterm : ∀ m : {m : Fin d → ℤ // m ≠ 0},
      |ballFourierKernel d R (x + latticePoint m.1) *
          Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)| ≤
        A * R ^ (((d : ℝ) - 1) / 2) * Real.exp (-c * ‖latticePoint m.1‖ ^ 2) := by
    intro m
    have hm1 : 1 ≤ ‖latticePoint m.1‖ := by
      have hne : ∃ i : Fin d, m.1 i ≠ 0 := Function.ne_iff.mp m.2
      rcases hne with ⟨i, hi⟩
      have hi1 : (1 : ℝ) ≤ |(m.1 i : ℝ)| := by
        exact_mod_cast Int.one_le_abs hi
      have hle : |(m.1 i : ℝ)| ≤ ‖latticePoint m.1‖ := by
        simpa [latticePoint, Real.norm_eq_abs] using PiLp.norm_apply_le (latticePoint m.1) i
      exact hi1.trans hle
    have hxm_ge : (3 / 4 : ℝ) * ‖latticePoint m.1‖ ≤ ‖x + latticePoint m.1‖ := by
      have htri : ‖latticePoint m.1‖ ≤ ‖x + latticePoint m.1‖ + ‖x‖ := by
        calc ‖latticePoint m.1‖ = ‖(x + latticePoint m.1) - x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x + latticePoint m.1‖ + ‖x‖ := norm_sub_le _ _
      linarith only [htri, hx, hm1]
    have hxm_34 : (3 / 4 : ℝ) ≤ ‖x + latticePoint m.1‖ := by linarith only [hxm_ge, hm1]
    have hξ : 1 ≤ 2 * Real.pi * R * ‖x + latticePoint m.1‖ := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1 : (4 : ℝ) ≤ 2 * Real.pi * R := by nlinarith only [hpi, hR]
      nlinarith only [h1, hxm_34]
    have hK := abs_ballFourierKernel_le d (by omega) (by linarith only [hR]) hξ
    have hrpow : ‖x + latticePoint m.1‖ ^ (-(((d : ℝ) + 1) / 2)) ≤
        (3 / 4 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hxm_34 (neg_nonpos.mpr (by positivity))
    have hcoeff : (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) ≤
        (√(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0) / √(2 * Real.pi) :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) (Real.sqrt_nonneg _)
    have hK' : |ballFourierKernel d R (x + latticePoint m.1)| ≤
        A * R ^ (((d : ℝ) - 1) / 2) := by
      have h1 : (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
          R ^ (((d : ℝ) - 1) / 2) ≤
          (√(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0) / √(2 * Real.pi) *
          R ^ (((d : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_right hcoeff hRpow
      have h2 : 0 ≤ (√(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0) /
          √(2 * Real.pi) * R ^ (((d : ℝ) - 1) / 2) := by
        have hnum0 : 0 ≤ √(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0 :=
          add_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
        exact mul_nonneg (div_nonneg hnum0 (Real.sqrt_nonneg _)) hRpow
      have h3 : 0 ≤ ‖x + latticePoint m.1‖ ^ (-(((d : ℝ) + 1) / 2)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc |ballFourierKernel d R (x + latticePoint m.1)|
          ≤ (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
              R ^ (((d : ℝ) - 1) / 2) * ‖x + latticePoint m.1‖ ^ (-(((d : ℝ) + 1) / 2)) := hK
        _ ≤ (√(2 / Real.pi) + max (hankelRemainderBound ((d : ℝ) / 2)) 0) / √(2 * Real.pi) *
              R ^ (((d : ℝ) - 1) / 2) * (3 / 4 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) :=
            mul_le_mul h1 hrpow h3 h2
        _ = A * R ^ (((d : ℝ) - 1) / 2) := by rw [hA_def]; ring
    have hexp : Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2) ≤
        Real.exp (-c * ‖latticePoint m.1‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : ((3 / 4 : ℝ) * ‖latticePoint m.1‖) ^ 2 ≤ ‖x + latticePoint m.1‖ ^ 2 :=
        sq_le_sq' (by linarith only [hxm_ge, hm1]) hxm_ge
      rw [hc_def]
      nlinarith only [Real.pi_pos, hsq]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hK' hexp (Real.exp_pos _).le (mul_nonneg hA.le hRpow)
  have hsum_sub : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} =>
      Real.exp (-c * ‖latticePoint m.1‖ ^ 2)) :=
    hsum_exp.comp_injective Subtype.val_injective
  have hsum_rhs : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} =>
      A * R ^ (((d : ℝ) - 1) / 2) * Real.exp (-c * ‖latticePoint m.1‖ ^ 2)) :=
    hsum_sub.mul_left _
  have hsum_abs : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} =>
      |ballFourierKernel d R (x + latticePoint m.1) *
        Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hsum_rhs
  have hsum_norm : Summable (fun m : {m : Fin d → ℤ // m ≠ 0} =>
      ‖ballFourierKernel d R (x + latticePoint m.1) *
        Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)‖) :=
    hsum_abs.congr fun _ => (Real.norm_eq_abs _).symm
  have hle_S : ∑' m : {m : Fin d → ℤ // m ≠ 0}, Real.exp (-c * ‖latticePoint m.1‖ ^ 2) ≤ S :=
    tsum_comp_le_tsum_of_inj hsum_exp (fun _ => (Real.exp_pos _).le) Subtype.val_injective
  have htri_sum : |poissonTailKernel d R x| ≤
      ∑' m : {m : Fin d → ℤ // m ≠ 0},
        |ballFourierKernel d R (x + latticePoint m.1) *
          Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)| := by
    have h := norm_tsum_le_tsum_norm hsum_norm
    rw [Real.norm_eq_abs] at h
    have h2 : (∑' m : {m : Fin d → ℤ // m ≠ 0},
        ‖ballFourierKernel d R (x + latticePoint m.1) *
          Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)‖) =
        ∑' m : {m : Fin d → ℤ // m ≠ 0},
        |ballFourierKernel d R (x + latticePoint m.1) *
          Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)| :=
      tsum_congr fun _ => Real.norm_eq_abs _
    rw [h2] at h
    exact h
  calc |poissonTailKernel d R x|
      ≤ ∑' m : {m : Fin d → ℤ // m ≠ 0},
          |ballFourierKernel d R (x + latticePoint m.1) *
            Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)| := htri_sum
    _ ≤ ∑' m : {m : Fin d → ℤ // m ≠ 0},
          (A * R ^ (((d : ℝ) - 1) / 2) * Real.exp (-c * ‖latticePoint m.1‖ ^ 2)) :=
        hsum_abs.tsum_le_tsum hterm hsum_rhs
    _ = A * R ^ (((d : ℝ) - 1) / 2) *
          ∑' m : {m : Fin d → ℤ // m ≠ 0}, Real.exp (-c * ‖latticePoint m.1‖ ^ 2) :=
        tsum_mul_left
    _ ≤ A * R ^ (((d : ℝ) - 1) / 2) * S :=
        mul_le_mul_of_nonneg_left hle_S (mul_nonneg hA.le hRpow)
    _ = A * S * R ^ (((d : ℝ) - 1) / 2) := by ring

/-! ### Section 4: Radial Oscillatory and Principal-Term Lower Bounds -/

/-- Lower bound for the weighted radial oscillatory integral of `|cos(2π R r - (d+1)π/4)|`
over `[ε / 2, ε]`, obtained via `|cos θ| ≥ cos² θ = (1 + cos 2θ) / 2` and one integration
by parts. -/
lemma integral_rpow_abs_cos_ge (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (1 / (4 * ((d : ℝ) - 1))) * (1 - 2 ^ (-(((d : ℝ) - 1) / 2))) *
          ε ^ (((d : ℝ) - 1) / 2) ≤
        ∫ r in (ε / 2)..ε,
          r ^ (((d : ℝ) - 3) / 2) *
            |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)| := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set α : ℝ := ((d : ℝ) - 3) / 2
  set β : ℝ := ((d : ℝ) - 1) / 2
  have hαβ : α + 1 = β := by simp only [α, β]; ring
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have hε2_pos : 0 < ε / 2 := by positivity
  have hε2_le : ε / 2 ≤ ε := by linarith
  have h2_lt : (2 : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set M : ℝ := (1 / ((d : ℝ) - 1)) * (1 - 2 ^ (-β)) * ε ^ β
  have hM_pos : 0 < M := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-β) := by linarith
    have h2 : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
    positivity
  set C : ℝ :=
    (ε ^ α + (ε / 2) ^ α + |α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) * (ε / 2)) / (8 * Real.pi)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨max 1 (2 * C / M), le_max_left _ _, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hCR : C / R ≤ M / 2 := by
    have hR2 : 2 * C / M ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hR_pos]
    have hmul := (div_le_iff₀ hM_pos).mp hR2
    linarith
  set φ : ℝ → ℝ := fun r => 4 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 2
  set θ : ℝ → ℝ := fun r => 2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4
  have h_rpow_cont : ContinuousOn (fun r : ℝ => r ^ α) (Set.uIcc (ε / 2) ε) := by
    rw [Set.uIcc_of_le hε2_le]
    intro r hr
    exact (Real.continuousAt_rpow_const r α (Or.inl (by linarith [hr.1]))).continuousWithinAt
  have h_rpow_int : IntervalIntegrable (fun r : ℝ => r ^ α) volume (ε / 2) ε :=
    h_rpow_cont.intervalIntegrable
  have h_cos_cont : ContinuousOn (fun r : ℝ => Real.cos (φ r)) (Set.uIcc (ε / 2) ε) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have h_osc_int :
      IntervalIntegrable (fun r : ℝ => r ^ α * (1 / 2 * Real.cos (φ r))) volume (ε / 2) ε :=
    (h_rpow_cont.mul (continuousOn_const.mul h_cos_cont)).intervalIntegrable
  have h_main_int :
      IntervalIntegrable (fun r : ℝ => r ^ α * (1 / 2 : ℝ)) volume (ε / 2) ε :=
    (h_rpow_cont.mul continuousOn_const).intervalIntegrable
  have h_lhs_int :
      IntervalIntegrable (fun r : ℝ => r ^ α * (1 / 2 +
        1 / 2 * Real.cos (φ r))) volume (ε / 2) ε := by
    have heq : (fun r : ℝ => r ^ α * (1 / 2 + 1 / 2 * Real.cos (φ r))) =
        (fun r : ℝ => r ^ α * (1 / 2 : ℝ) + r ^ α * (1 / 2 * Real.cos (φ r))) := by
      ext r; ring
    rw [heq]
    exact h_main_int.add h_osc_int
  have h_rhs_int :
      IntervalIntegrable (fun r : ℝ => r ^ α * |Real.cos (θ r)|) volume (ε / 2) ε := by
    refine (h_rpow_cont.mul ?_).intervalIntegrable
    exact (continuous_abs.comp (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
  have h_mono :
      ∫ r in (ε / 2)..ε, r ^ α * (1 / 2 + 1 / 2 * Real.cos (φ r)) ≤
        ∫ r in (ε / 2)..ε, r ^ α * |Real.cos (θ r)| := by
    refine intervalIntegral.integral_mono_on hε2_le h_lhs_int h_rhs_int fun r hr => ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hε2_pos hr.1
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le α)
    have hcos_sq : (1 : ℝ) / 2 + 1 / 2 * Real.cos (φ r) = Real.cos (θ r) ^ 2 := by
      have h2θ : φ r = 2 * θ r := by simp only [φ, θ]; ring
      rw [h2θ, Real.cos_two_mul]
      ring
    rw [hcos_sq, ← sq_abs]
    have habs_le : |Real.cos (θ r)| ≤ 1 := Real.abs_cos_le_one (θ r)
    nlinarith [abs_nonneg (Real.cos (θ r))]
  have h_split :
      ∫ r in (ε / 2)..ε, r ^ α * (1 / 2 + 1 / 2 * Real.cos (φ r)) =
        (∫ r in (ε / 2)..ε, r ^ α * (1 / 2 : ℝ)) +
          ∫ r in (ε / 2)..ε, r ^ α * (1 / 2 * Real.cos (φ r)) := by
    have heq : (fun r : ℝ => r ^ α * (1 / 2 + 1 / 2 * Real.cos (φ r))) =
        (fun r : ℝ => r ^ α * (1 / 2 : ℝ) + r ^ α * (1 / 2 * Real.cos (φ r))) := by
      ext r; ring
    rw [heq, intervalIntegral.integral_add h_main_int h_osc_int]
  have h_main_eval : ∫ r in (ε / 2)..ε, r ^ α * (1 / 2 : ℝ) = M := by
    rw [intervalIntegral.integral_mul_const]
    have hint : ∫ r in (ε / 2)..ε, r ^ α = (ε ^ (α + 1) - (ε / 2) ^ (α + 1)) / (α + 1) :=
      integral_rpow (Or.inl (by linarith))
    rw [hint, hαβ]
    have hdiv : (ε / 2) ^ β = ε ^ β * (2 : ℝ) ^ (-β) := by
      rw [Real.div_rpow hε.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num :
        (0 : ℝ) ≤ 2),
        div_eq_mul_inv]
    rw [hdiv]
    simp only [M, β]
    field_simp [hd1_pos.ne']
  have h_osc_bound : |∫ r in (ε / 2)..ε, r ^ α * (1 / 2 * Real.cos (φ r))| ≤ C / R := by
    set u : ℝ → ℝ := fun r => r ^ α
    set u' : ℝ → ℝ := fun r => α * r ^ (α - 1)
    set v : ℝ → ℝ := fun r => Real.sin (φ r) / (8 * Real.pi * R)
    set v' : ℝ → ℝ := fun r => 1 / 2 * Real.cos (φ r)
    have h8πR_pos : 0 < 8 * Real.pi * R := by positivity
    have hu : ∀ r ∈ Set.uIcc (ε / 2) ε, HasDerivAt u (u' r) r := by
      intro r hr
      rw [Set.uIcc_of_le hε2_le] at hr
      have hr_ne : r ≠ 0 := by linarith [hr.1]
      simpa [u, u'] using Real.hasDerivAt_rpow_const (p := α) (Or.inl hr_ne)
    have hv : ∀ r ∈ Set.uIcc (ε / 2) ε, HasDerivAt v (v' r) r := by
      intro r _
      have hφ : HasDerivAt φ (4 * Real.pi * R) r := by
        simpa [φ] using ((hasDerivAt_id r).const_mul (4 * Real.pi * R)).sub_const
          (((d : ℝ) + 1) * Real.pi / 2)
      have hsin : HasDerivAt (fun x => Real.sin (φ x)) (Real.cos (φ r) * (4 * Real.pi * R)) r :=
        (Real.hasDerivAt_sin (φ r)).comp r hφ
      have hdiv := hsin.div_const (8 * Real.pi * R)
      convert hdiv using 1
      simp only [v']
      field_simp [h8πR_pos.ne']
      ring
    have hu'_cont : ContinuousOn u' (Set.uIcc (ε / 2) ε) := by
      rw [Set.uIcc_of_le hε2_le]
      intro r hr
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const r (α - 1) (Or.inl (by linarith [hr.1])))).continuousWithinAt
    have hv'_int : IntervalIntegrable v' volume (ε / 2) ε :=
      (continuousOn_const.mul h_cos_cont).intervalIntegrable
    have hibp :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_cont.intervalIntegrable hv'_int
    change |∫ r in (ε / 2)..ε, u r * v' r| ≤ C / R
    rw [hibp]
    have h_v_le : ∀ r : ℝ, |v r| ≤ 1 / (8 * Real.pi * R) := fun r => by
      simp only [v, abs_div, abs_of_pos h8πR_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (φ r)) h8πR_pos.le
    have h_bdy1 : |u ε * v ε| ≤ ε ^ α / (8 * Real.pi * R) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le α)]
      calc ε ^ α * |v ε| ≤ ε ^ α * (1 / (8 * Real.pi * R)) :=
            mul_le_mul_of_nonneg_left (h_v_le ε) (Real.rpow_nonneg hε.le α)
        _ = ε ^ α / (8 * Real.pi * R) := by ring
    have h_bdy2 : |u (ε / 2) * v (ε / 2)| ≤ (ε / 2) ^ α / (8 * Real.pi * R) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε2_pos.le α)]
      calc (ε / 2) ^ α * |v (ε / 2)| ≤ (ε / 2) ^ α * (1 / (8 * Real.pi * R)) :=
            mul_le_mul_of_nonneg_left (h_v_le (ε / 2)) (Real.rpow_nonneg hε2_pos.le α)
        _ = (ε / 2) ^ α / (8 * Real.pi * R) := by ring
    have h_rem_int :
        |∫ r in (ε / 2)..ε, u' r * v r| ≤
          (|α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) / (8 * Real.pi * R)) * (ε / 2) := by
      have hbound : ∀ r ∈ Set.uIoc (ε / 2) ε,
          ‖u' r * v r‖ ≤ |α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) / (8 * Real.pi * R) := by
        intro r hr
        rw [Set.uIoc_of_le hε2_le] at hr
        have hr_pos : 0 < r := lt_of_lt_of_le hε2_pos hr.1.le
        have hr_pow : r ^ (α - 1) ≤ (ε / 2) ^ (α - 1) + ε ^ (α - 1) := by
          rcases le_or_gt 0 (α - 1) with hα1 | hα1
          · have h1 : r ^ (α - 1) ≤ ε ^ (α - 1) :=
              Real.rpow_le_rpow hr_pos.le hr.2 hα1
            have h2 : 0 ≤ (ε / 2) ^ (α - 1) := Real.rpow_nonneg hε2_pos.le _
            linarith
          · have h1 : r ^ (α - 1) ≤ (ε / 2) ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hε2_pos hr.1.le hα1.le
            have h2 : 0 ≤ ε ^ (α - 1) := Real.rpow_nonneg hε.le _
            linarith
        rw [Real.norm_eq_abs, abs_mul]
        have hu'_abs : |u' r| ≤ |α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) := by
          simp only [u', abs_mul, abs_of_nonneg (Real.rpow_nonneg hr_pos.le (α - 1))]
          exact mul_le_mul_of_nonneg_left hr_pow (abs_nonneg α)
        calc |u' r| * |v r|
            ≤ (|α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1))) * (1 / (8 * Real.pi * R)) :=
              mul_le_mul hu'_abs (h_v_le r) (abs_nonneg _) (by positivity)
          _ = |α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) / (8 * Real.pi * R) := by ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs] at hnorm
      have hlen : |ε - ε / 2| = ε / 2 := by rw [abs_of_pos (by linarith)]; ring
      rw [hlen] at hnorm
      exact hnorm
    have htri : |u ε * v ε - u (ε / 2) * v (ε / 2) - ∫ r in (ε / 2)..ε, u' r * v r| ≤
        |u ε * v ε| + |u (ε / 2) * v (ε / 2)| + |∫ r in (ε / 2)..ε, u' r * v r| := by
      calc |u ε * v ε - u (ε / 2) * v (ε / 2) - ∫ r in (ε / 2)..ε, u' r * v r|
          ≤ |u ε * v ε - u (ε / 2) * v (ε / 2)| + |∫ r in (ε / 2)..ε, u' r * v r| :=
            abs_sub _ _
        _ ≤ |u ε * v ε| + |u (ε / 2) * v (ε / 2)| + |∫ r in (ε / 2)..ε, u' r * v r| := by
            linarith [abs_sub (u ε * v ε) (u (ε / 2) * v (ε / 2))]
    calc |u ε * v ε - u (ε / 2) * v (ε / 2) - ∫ r in (ε / 2)..ε, u' r * v r|
        ≤ ε ^ α / (8 * Real.pi * R) + (ε / 2) ^ α / (8 * Real.pi * R) +
            (|α| * ((ε / 2) ^ (α - 1) + ε ^ (α - 1)) / (8 * Real.pi * R)) * (ε / 2) := by
          linarith
      _ = C / R := by
          simp only [C]
          field_simp [hR_pos.ne', Real.pi_pos.ne']
  have h_osc_ge : -(C / R) ≤ ∫ r in (ε / 2)..ε, r ^ α * (1 / 2 * Real.cos (φ r)) :=
    (abs_le.mp h_osc_bound).1
  have h_target_eq :
      (1 / (4 * ((d : ℝ) - 1))) * (1 - 2 ^ (-(((d : ℝ) - 1) / 2))) * ε ^ (((d : ℝ) - 1) / 2) =
        M / 4 := by
    simp only [M, β]
    field_simp [hd1_pos.ne']
  rw [h_target_eq]
  linarith [h_mono, h_split, h_main_eval, h_osc_ge, hCR, hM_pos]


private lemma continuous_ballFourierKernel (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    Continuous (ballFourierKernel d R) := by
  have heq : ballFourierKernel d R = fun ξ =>
      (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (Real.fourierChar (-inner ℝ y ξ) : ℂ)).re := by
    ext ξ
    have h := fourierIntegral_closedBall_eq_ballFourierKernel d hd hR ξ
    exact congrArg Complex.re h.symm
  rw [heq]
  refine Complex.continuous_re.comp ?_
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro ξ
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro ξ
    filter_upwards with y
    simp
  · exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  · filter_upwards with y
    fun_prop

/-- Lower bound of order `ε^{(d-1)/2} R^{(d-1)/2}` for the `L¹` integral of the principal
`m = 0` Bessel term over the small centered ball `B_ε(0)` (`0 < ε ≤ 1/4`). -/
lemma integral_ballFourierKernel_ball_ge (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        c * ε ^ (((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2) ≤
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε,
            |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2_lt : (2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  set c₁ : ℝ := (1 / (4 * ((d : ℝ) - 1))) * (1 - 2 ^ (-(((d : ℝ) - 1) / 2)))
  have hc₁_pos : 0 < c₁ := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) := by linarith
    positivity
  set c_ang : ℝ := (d : ℝ) * unitBallVol d / Real.pi
  have hc_ang_pos : 0 < c_ang := by
    have hv := unitBallVol_pos d
    positivity
  refine ⟨Real.exp (-Real.pi / 16) * (c_ang * c₁ / 2), ?_, ?_⟩
  · positivity
  intro ε hε hε_le
  obtain ⟨R₁, hR₁_ge, hR₁⟩ := integral_rpow_abs_cos_ge d hd hε
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | ε / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ ε}
  have hA_sub : A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_compact : IsCompact A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).of_isClosed_subset hA_closed hA_sub
  set C_rem : ℝ := max (hankelRemainderBound ((d : ℝ) / 2)) 0 / (2 * Real.pi) ^ ((3 : ℝ) / 2)
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  set K_main : ℝ := c_ang * c₁ * ε ^ (((d : ℝ) - 1) / 2)
  have hK_main_pos : 0 < K_main := by positivity
  set K_err : ℝ := (volume A).toReal * C_rem * (ε / 2) ^ (-(((d : ℝ) + 3) / 2))
  have hK_err_nn : 0 ≤ K_err := by positivity
  refine ⟨max (max R₁ (1 / (Real.pi * ε))) (2 * K_err / K_main), ?_, ?_⟩
  · exact le_trans hR₁_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  intro R hR
  have hR_ge_R₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_ge_inv : 1 / (Real.pi * ε) ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_ge_err : 2 * K_err / K_main ≤ R := le_trans (le_max_right _ _) hR
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith : (0 : ℝ) < R₁) hR_ge_R₁
  have hK_cont : Continuous (ballFourierKernel d R) := continuous_ballFourierKernel d hd1 hR_pos
  have h_int_ball : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) =>
        |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2))
      (Metric.closedBall 0 ε) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2)) :=
      hK_cont.abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ε)
  have h_mono_set :
      ∫ x in A, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε,
          |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    refine setIntegral_mono_set h_int_ball ?_ (Filter.Eventually.of_forall hA_sub)
    exact Filter.Eventually.of_forall (fun x => by positivity)
  have h_int_absA :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => |ballFourierKernel d R x|) A :=
    hK_cont.abs.continuousOn.integrableOn_compact hA_compact
  have h_gauss_lb :
      Real.exp (-Real.pi / 16) * ∫ x in A, |ballFourierKernel d R x| ≤
        ∫ x in A, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (h_int_absA.const_mul _)
      (h_int_ball.mono_set hA_sub) hA_closed.measurableSet ?_
    intro x hx
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have hnx : ‖x‖ ≤ 1 / 4 := hx.2.trans hε_le
    have hsq : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  set M : ℝ → ℝ := fun r =>
    (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2)) *
      |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)|
  set E_const : ℝ := C_rem * (ε / 2) ^ (-(((d : ℝ) + 3) / 2)) * R ^ (((d : ℝ) - 3) / 2)
  have hM_contOn : ContinuousOn M (Set.Icc (ε / 2) ε) := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hr.1)
    refine ContinuousAt.continuousWithinAt ?_
    refine (((continuousAt_const.mul (Real.continuousAt_rpow_const r _ (Or.inl hr_ne)))).mul ?_)
    exact (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).abs.continuousAt
  have hM_intA : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => M ‖x‖) A :=
    (hM_contOn.comp continuous_norm.continuousOn (fun x hx => hx)).integrableOn_compact hA_compact
  have hE_intA : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => E_const) A :=
    integrableOn_const (hs := hA_compact.measure_lt_top.ne)
  have h_ptwise : ∀ x ∈ A, M ‖x‖ - E_const ≤ |ballFourierKernel d R x| := by
    intro x hx
    have harg : 1 ≤ 2 * Real.pi * R * ‖x‖ := by
      have h1 : 1 ≤ R * (Real.pi * ε) := (div_le_iff₀ (by positivity)).mp hR_ge_inv
      have h2 : 2 * Real.pi * R * (ε / 2) ≤ 2 * Real.pi * R * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx.1 (by positivity)
      linarith
    have hasymp := abs_ballFourierKernel_sub_asymptotic_le d hd1 hR_pos harg
    have h_abs_main :
        |(1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖x‖ ^ (-(((d : ℝ) + 1) / 2)) *
            Real.cos (2 * Real.pi * R * ‖x‖ - ((d : ℝ) + 1) * Real.pi / 4)| = M ‖x‖ := by
      have hnn :
          0 ≤ (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖x‖ ^ (-(((d : ℝ) + 1) / 2)) := by
        positivity
      rw [abs_mul, abs_of_nonneg hnn]
    have h_tri : M ‖x‖ - |ballFourierKernel d R x| ≤
        |ballFourierKernel d R x -
          (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * ‖x‖ ^ (-(((d : ℝ) + 1) / 2)) *
            Real.cos (2 * Real.pi * R * ‖x‖ - ((d : ℝ) + 1) * Real.pi / 4)| := by
      rw [← h_abs_main, abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have h_rem_le :
        hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
            R ^ (((d : ℝ) - 3) / 2) * ‖x‖ ^ (-(((d : ℝ) + 3) / 2)) ≤ E_const := by
      have hcoeff :
          hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) ≤ C_rem :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      have hrpow : ‖x‖ ^ (-(((d : ℝ) + 3) / 2)) ≤ (ε / 2) ^ (-(((d : ℝ) + 3) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
      have h1 : hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
          R ^ (((d : ℝ) - 3) / 2) ≤ C_rem * R ^ (((d : ℝ) - 3) / 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have h2 : C_rem * R ^ (((d : ℝ) - 3) / 2) * ‖x‖ ^ (-(((d : ℝ) + 3) / 2)) ≤
          C_rem * R ^ (((d : ℝ) - 3) / 2) * (ε / 2) ^ (-(((d : ℝ) + 3) / 2)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
      have h3 : hankelRemainderBound ((d : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
          R ^ (((d : ℝ) - 3) / 2) * ‖x‖ ^ (-(((d : ℝ) + 3) / 2)) ≤
          C_rem * R ^ (((d : ℝ) - 3) / 2) * ‖x‖ ^ (-(((d : ℝ) + 3) / 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      calc _ ≤ C_rem * R ^ (((d : ℝ) - 3) / 2) * (ε / 2) ^ (-(((d : ℝ) + 3) / 2)) := h3.trans h2
        _ = E_const := by ring
    linarith
  have h_int_sub :
      (∫ x in A, M ‖x‖) - (volume A).toReal * E_const ≤ ∫ x in A, |ballFourierKernel d R x| := by
    have hsub :=
      setIntegral_mono_on (hM_intA.sub hE_intA) h_int_absA hA_closed.measurableSet h_ptwise
    dsimp only [Pi.sub_apply] at hsub
    rw [integral_sub hM_intA hE_intA, setIntegral_const, smul_eq_mul] at hsub
    simpa [Measure.real] using hsub
  have h_radial := integral_radial_annulus d hd1 (by positivity : (0 : ℝ) < ε / 2)
    (by linarith : ε / 2 ≤ ε) hM_contOn
  have h_main_ge : K_main * R ^ (((d : ℝ) - 1) / 2) ≤ ∫ x in A, M ‖x‖ := by
    change K_main * R ^ (((d : ℝ) - 1) / 2) ≤
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ε / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ ε}, M ‖x‖
    rw [h_radial]
    have h_eq_int :
        ∫ r in (ε / 2)..ε, r ^ (d - 1) * M r =
          ((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2)) *
            ∫ r in (ε / 2)..ε, r ^ (((d : ℝ) - 3) / 2) *
              |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [Set.uIcc_of_le (by linarith : ε / 2 ≤ ε)] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have hr_pow : r ^ (d - 1) * r ^ (-(((d : ℝ) + 1) / 2)) = r ^ (((d : ℝ) - 3) / 2) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hd1, Nat.cast_one, ← Real.rpow_add hr_pos]
        congr 1
        ring
      dsimp only [M]
      calc r ^ (d - 1) * ((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) * r ^ (-(((d : ℝ) + 1) / 2)) *
              |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)|)
          = (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) *
              ((r ^ (d - 1) * r ^ (-(((d : ℝ) + 1) / 2))) *
                |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)|) := by ring
        _ = (1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2) *
              (r ^ (((d : ℝ) - 3) / 2) *
                |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)|) := by rw [hr_pow]
    rw [h_eq_int]
    have hcos := hR₁ R hR_ge_R₁
    have hfac : 0 ≤ (d : ℝ) * unitBallVol d * ((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2)) := by
      have hv := unitBallVol_pos d
      positivity
    calc K_main * R ^ (((d : ℝ) - 1) / 2)
        = (d : ℝ) * unitBallVol d * ((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2)) *
            (c₁ * ε ^ (((d : ℝ) - 1) / 2)) := by
          dsimp only [K_main, c_ang]
          ring
      _ ≤ (d : ℝ) * unitBallVol d * ((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2)) *
            ∫ r in (ε / 2)..ε, r ^ (((d : ℝ) - 3) / 2) *
              |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)| :=
          mul_le_mul_of_nonneg_left hcos hfac
      _ = (d : ℝ) * unitBallVol d *
            (((1 / Real.pi) * R ^ (((d : ℝ) - 1) / 2)) *
              ∫ r in (ε / 2)..ε, r ^ (((d : ℝ) - 3) / 2) *
                |Real.cos (2 * Real.pi * R * r - ((d : ℝ) + 1) * Real.pi / 4)|) := by ring
  have h_err_le : (volume A).toReal * E_const ≤ (K_main / 2) * R ^ (((d : ℝ) - 1) / 2) := by
    have hR_split : R ^ (((d : ℝ) - 3) / 2) = R ^ (((d : ℝ) - 1) / 2) * R⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]
      congr 1
      ring
    have h_eq_err : (volume A).toReal * E_const = (K_err / R) * R ^ (((d : ℝ) - 1) / 2) := by
      dsimp only [E_const, K_err]
      rw [hR_split]
      ring
    rw [h_eq_err]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hR_pos]
    have h1 : 2 * K_err ≤ R * K_main := (div_le_iff₀ hK_main_pos).mp hR_ge_err
    linarith
  have hA_lb : (K_main / 2) * R ^ (((d : ℝ) - 1) / 2) ≤ ∫ x in A, |ballFourierKernel d R x| := by
    linarith
  calc Real.exp (-Real.pi / 16) * (c_ang * c₁ / 2) *
        ε ^ (((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2)
      = Real.exp (-Real.pi / 16) * ((K_main / 2) * R ^ (((d : ℝ) - 1) / 2)) := by
        dsimp only [K_main]
        ring
    _ ≤ Real.exp (-Real.pi / 16) * ∫ x in A, |ballFourierKernel d R x| :=
        mul_le_mul_of_nonneg_left hA_lb (Real.exp_pos _).le
    _ ≤ ∫ x in A, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) := h_gauss_lb
    _ ≤ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε,
          |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) := h_mono_set

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1
