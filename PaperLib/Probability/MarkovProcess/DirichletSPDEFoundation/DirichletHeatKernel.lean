module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact

/-!
# Method-of-Images Gaussian Series and Positivity for the 1D Dirichlet Heat Kernel

Properties of the 1D Dirichlet heat kernel `dirichletHeatKernel` on `[0, 1]`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Absolute summability and geometric upper bound for the spectral expansion of
   `dirichletHeatKernel`.
2. Method-of-images Gaussian series representation via Poisson summation
   (`Complex.tsum_exp_neg_quadratic`).
3. Nonnegativity `0 ≤ dirichletHeatKernel t ξ η` via the 1D parabolic maximum principle on
   compactly supported continuous initial data approximated uniformly as $t \to 0^+$.

## Main results

- `PaperLib.ProbabilityTheory.summable_dirichletHeatKernel_series`
- `PaperLib.ProbabilityTheory.abs_dirichletHeatKernel_le_tsum`
- `PaperLib.ProbabilityTheory.dirichletHeatKernel_eq_gaussian_image_series`
- `PaperLib.ProbabilityTheory.integrableOn_projIcc_continuous`
- `PaperLib.ProbabilityTheory.integral_dirichletHeatKernel_mul_cutoff_bounds`
- `PaperLib.ProbabilityTheory.dirichletHeatKernel_nonneg`

## References

- S. Cerrai, *Stochastic Reaction–Diffusion Systems in Infinite Dimensions*, Probability Theory
  and Related Fields, 2003.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology
open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Method-of-Images Gaussian Series via Poisson Summation -/

section PoissonImageSeries

private lemma summable_exp_neg_pi_sq_mul (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ ↦ (Real.exp (-(Real.pi ^ 2 * t))) ^ k :=
  summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos Real.pi_pos) ht)))

private lemma dirichlet_eigenvalue_term_exp_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Real.exp (-dirichletEigenvalue k * t) ≤ (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hge : (k : ℝ) * Real.pi ^ 2 ≤ (((k : ℝ) + 1) * Real.pi) ^ 2 := by
    calc (k : ℝ) * Real.pi ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg Real.pi)
      _ = (((k : ℝ) + 1) * Real.pi) ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_right hge ht.le]

/-- Absolute summability of the spectral expansion of `dirichletHeatKernel t ξ η` for `t > 0`. -/
theorem summable_dirichletHeatKernel_series {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    Summable fun k : ℕ ↦
      Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ * dirichletSineMode k η := by
  refine Summable.of_norm_bounded ((summable_exp_neg_pi_sq_mul t ht).mul_left 2) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k η| ≤ 2 :=
    (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k η)
      (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
  nlinarith [dirichlet_eigenvalue_term_exp_le ht k, Real.exp_pos (-dirichletEigenvalue k * t)]

/-- Geometric series bound for `|dirichletHeatKernel t ξ η|` when `t > 0`. -/
theorem abs_dirichletHeatKernel_le_tsum {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    |dirichletHeatKernel t ξ η| ≤ ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
  rw [dirichletHeatKernel_def, ← Real.norm_eq_abs]
  have hs := summable_dirichletHeatKernel_series ht ξ η
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun k ↦ ?_) ((summable_exp_neg_pi_sq_mul t ht).mul_left 2))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k η| ≤ 2 :=
    (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k η)
      (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
  nlinarith [dirichlet_eigenvalue_term_exp_le ht k, Real.exp_pos (-dirichletEigenvalue k * t)]

private lemma summable_exp_neg_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩ <;> simpa using hnat

private lemma summable_gaussian_shift {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-(u + 2 * (m : ℝ)) ^ 2 / (4 * t)) := by
  have hbase := summable_exp_neg_int_sq (by positivity : 0 < 1 / (2 * t))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    (hbase.mul_left (Real.exp (u ^ 2 / (2 * t))))
  rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (show (0 : ℝ) < 4 * t by positivity)]
  have hmul : (u ^ 2 / (2 * t) + -(1 / (2 * t)) * (m : ℝ) ^ 2) * (4 * t) =
      2 * u ^ 2 - 2 * (m : ℝ) ^ 2 := by
    field_simp; ring
  rw [hmul]; nlinarith [sq_nonneg (u + (m : ℝ))]

private lemma summable_cos_mode_int {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable fun n : ℤ ↦
      Real.exp (-Real.pi ^ 2 * t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * Real.pi * u) := by
  refine Summable.of_norm_bounded
    (summable_exp_neg_int_sq (by positivity : 0 < Real.pi ^ 2 * t)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le

private lemma fourierCosineSeries_eq_gaussian_periodization {t : ℝ} (ht : 0 < t) (u : ℝ) :
    1 + 2 * ∑' k : ℕ,
        Real.exp (-dirichletEigenvalue k * t) * Real.cos (((k : ℝ) + 1) * Real.pi * u) =
      (1 / Real.sqrt (Real.pi * t)) *
        ∑' m : ℤ, Real.exp (-(u + 2 * (m : ℝ)) ^ 2 / (4 * t)) := by
  let a : ℂ := ((Real.pi * t : ℝ) : ℂ)
  let b : ℂ := Complex.I * (u : ℂ) / 2
  have ha : 0 < a.re := by simpa [a] using mul_pos Real.pi_pos ht
  have hquad := Complex.tsum_exp_neg_quadratic ha b
  let rx : ℤ → ℝ := fun n ↦ -Real.pi ^ 2 * t * (n : ℝ) ^ 2
  let ry : ℤ → ℝ := fun n ↦ (n : ℝ) * Real.pi * u
  have hexp_lhs : ∀ n : ℤ, -Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ) =
      ((rx n : ℝ) : ℂ) + ((ry n : ℝ) : ℂ) * Complex.I := fun n ↦ by
    simp only [rx, ry, a, b]; push_cast; ring
  have hrhs_term : ∀ n : ℤ,
      Complex.exp (-Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2) =
        ((Real.exp (-(u - 2 * (n : ℝ)) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    intro n
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp : -Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2 =
        ((-(u - 2 * (n : ℝ)) ^ 2 / (4 * t) : ℝ) : ℂ) := by
      have hi : Complex.I * b = -((u : ℂ) / 2) := by
        calc Complex.I * b = (Complex.I * Complex.I) * (u : ℂ) / 2 := by simp only [b]; ring
          _ = -((u : ℂ) / 2) := by rw [Complex.I_mul_I]; ring
      rw [hi]; simp only [a]; push_cast; field_simp; ring
    rw [hexp, ← Complex.ofReal_exp]
  have hsum_L : Summable fun n : ℤ ↦
      Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
    refine Summable.of_norm_bounded
      (summable_exp_neg_int_sq (by positivity : 0 < Real.pi ^ 2 * t)) fun n ↦ ?_
    rw [hexp_lhs n, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    simp only [rx]; exact le_of_eq (congr_arg Real.exp (by ring))
  have hre_eq := congr_arg Complex.re hquad
  have hre_L : (∑' n : ℤ,
      Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))).re =
      ∑' n : ℤ, Real.exp (-Real.pi ^ 2 * t * (n : ℝ) ^ 2) *
        Real.cos ((n : ℝ) * Real.pi * u) := by
    change Complex.reCLM
        (∑' n : ℤ, Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))) = _
    rw [Complex.reCLM.map_tsum hsum_L]
    refine tsum_congr fun n ↦ ?_
    change (Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))).re = _
    rw [hexp_lhs n, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp only [rx, ry, neg_zero, add_zero, zero_add]
  have ha_pow : a ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi * t) : ℝ) : ℂ) := by
    simp only [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (mul_pos Real.pi_pos ht).le]
    norm_cast; rw [← Real.sqrt_eq_rpow]
  have hre_R : (1 / a ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-Real.pi / a * ((n : ℂ) + Complex.I * b) ^ 2)).re =
      (1 / Real.sqrt (Real.pi * t)) *
        ∑' m : ℤ, Real.exp (-(u + 2 * (m : ℝ)) ^ 2 / (4 * t)) := by
    simp_rw [hrhs_term]
    rw [ha_pow, ← Complex.ofReal_tsum (fun n : ℤ ↦ Real.exp (-(u - 2 * (n : ℝ)) ^ 2 / (4 * t))),
      ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    refine (tsum_congr fun n ↦ ?_).trans ((Equiv.neg ℤ).tsum_eq
      (fun m ↦ Real.exp (-(u + 2 * (m : ℝ)) ^ 2 / (4 * t))))
    simp only [Equiv.neg_apply, Int.cast_neg]; congr 2; ring
  have heven : Function.Even
      (fun n : ℤ ↦ Real.exp (-Real.pi ^ 2 * t * (n : ℝ) ^ 2) *
        Real.cos ((n : ℝ) * Real.pi * u)) := fun n ↦ by simp [Real.cos_neg]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_cos_mode_int ht u)
  rw [hre_L, hre_R] at hre_eq; rw [← hre_eq, hsplit]
  have h0 : Real.exp (-Real.pi ^ 2 * t * ((0 : ℤ) : ℝ) ^ 2) *
      Real.cos (((0 : ℤ) : ℝ) * Real.pi * u) = 1 := by simp
  rw [h0, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2; symm
  refine (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
    Real.exp (-Real.pi ^ 2 * t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * Real.pi * u))).trans ?_
  refine tsum_congr fun k ↦ ?_
  rw [dirichletEigenvalue_apply]
  congr 1 <;> [congr 1; congr 1] <;> [push_cast; push_cast] <;> ring

/-- Method-of-images Gaussian series formula for the 1D Dirichlet heat kernel via Poisson
summation. -/
theorem dirichletHeatKernel_eq_gaussian_image_series {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    dirichletHeatKernel t ξ η =
      (1 / Real.sqrt (4 * Real.pi * t)) * ∑' m : ℤ,
        (Real.exp (-((ξ : ℝ) - (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t)) -
          Real.exp (-((ξ : ℝ) + (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t))) := by
  have hf1 := fourierCosineSeries_eq_gaussian_periodization ht ((ξ : ℝ) - (η : ℝ))
  have hf2 := fourierCosineSeries_eq_gaussian_periodization ht ((ξ : ℝ) + (η : ℝ))
  have hs_cos : ∀ u : ℝ, Summable fun k : ℕ ↦
      Real.exp (-dirichletEigenvalue k * t) * Real.cos (((k : ℝ) + 1) * Real.pi * u) := fun u ↦ by
    refine Summable.of_norm_bounded (summable_exp_neg_pi_sq_mul t ht) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
      (by simpa using dirichlet_eigenvalue_term_exp_le ht k)
  have hsub_L : 2 * dirichletHeatKernel t ξ η =
      (1 + 2 * ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
        Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) - (η : ℝ)))) -
      (1 + 2 * ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
        Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) + (η : ℝ)))) := by
    rw [show (1 + 2 * ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
          Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) - (η : ℝ)))) -
        (1 + 2 * ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
          Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) + (η : ℝ)))) =
        2 * ((∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
          Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) - (η : ℝ)))) -
        (∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) *
          Real.cos (((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) + (η : ℝ))))) by ring]
    congr 1; rw [← (hs_cos _).tsum_sub (hs_cos _), dirichletHeatKernel_def]
    refine tsum_congr fun k ↦ ?_
    rw [dirichletSineMode_apply, dirichletSineMode_apply]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have h1 : ((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) - (η : ℝ)) =
        (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) - (((k : ℝ) + 1) * Real.pi * (η : ℝ)) := by ring
    have h2 : ((k : ℝ) + 1) * Real.pi * ((ξ : ℝ) + (η : ℝ)) =
        (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) + (((k : ℝ) + 1) * Real.pi * (η : ℝ)) := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    calc Real.exp (-dirichletEigenvalue k * t) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * (ξ : ℝ))) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * (η : ℝ)))
          = Real.exp (-dirichletEigenvalue k * t) * ((Real.sqrt 2 * Real.sqrt 2) *
              (Real.sin (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) *
                Real.sin (((k : ℝ) + 1) * Real.pi * (η : ℝ)))) := by ring
      _ = _ := by rw [hsq]; ring
  have hsub_R : (1 / Real.sqrt (4 * Real.pi * t)) * ∑' m : ℤ,
        (Real.exp (-((ξ : ℝ) - (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t)) -
          Real.exp (-((ξ : ℝ) + (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t))) =
      ((1 / Real.sqrt (Real.pi * t)) *
          ∑' m : ℤ, Real.exp (-((ξ : ℝ) - (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t)) -
        (1 / Real.sqrt (Real.pi * t)) *
          ∑' m : ℤ, Real.exp (-((ξ : ℝ) + (η : ℝ) + 2 * (m : ℝ)) ^ 2 / (4 * t))) / 2 := by
    have hsqrt : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt (Real.pi * t) := by
      rw [show (4 : ℝ) * Real.pi * t = 2 ^ 2 * (Real.pi * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [hsqrt, (summable_gaussian_shift ht ((ξ : ℝ) - (η : ℝ))).tsum_sub
      (summable_gaussian_shift ht ((ξ : ℝ) + (η : ℝ)))]
    ring
  rw [hsub_R, ← hf1, ← hf2, ← hsub_L]; ring

end PoissonImageSeries

/-! ### 2. Positivity via 1D Parabolic Maximum Principle -/

section ParabolicMaxPrinciplePositivity

/-- Integrability on `(0, 1)` of a continuous function on `[0, 1]` composed with `Set.projIcc`. -/
theorem integrableOn_projIcc_continuous {φ : unitInterval → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun η : ℝ ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) (Ioo (0 : ℝ) 1) :=
  (hφ.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
    (h := zero_le_one))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma projIcc_abs_sub_le (x y : ℝ) :
    |((Set.projIcc (0 : ℝ) 1 zero_le_one x : unitInterval) : ℝ) -
      (Set.projIcc (0 : ℝ) 1 zero_le_one y : unitInterval)| ≤ |x - y| := by
  have hcoe : ∀ a : ℝ, ((Set.projIcc (0 : ℝ) 1 zero_le_one a : unitInterval) : ℝ) =
      if a ≤ 0 then 0 else if 1 ≤ a then 1 else a := fun a ↦ by
    split_ifs with h0 h1
    · simp [Set.projIcc_of_le_left zero_le_one h0]
    · simp [Set.projIcc_of_right_le zero_le_one h1]
    · rw [Set.projIcc_of_mem zero_le_one ⟨le_of_not_ge h0, le_of_not_ge h1⟩]
  rw [hcoe x, hcoe y]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]

private def sineCoeff (u₀ : unitInterval → ℝ) (k : ℕ) : ℝ :=
  ∫ η in Ioo (0 : ℝ) 1, u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
    dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)

private def heatSol (u₀ : unitInterval → ℝ) (t ξ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)

private def heatSolDerivX (u₀ : unitInterval → ℝ) (t ξ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * ξ)

private def heatSolDerivXX (u₀ : unitInterval → ℝ) (t ξ : ℝ) : ℝ :=
  ∑' k : ℕ, -dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)

private lemma abs_sineCoeff_le {u₀ : unitInterval → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : unitInterval, |u₀ η| ≤ M) (k : ℕ) :
    |sineCoeff u₀ k| ≤ Real.sqrt 2 * M := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hbd : ∀ η : ℝ, ‖u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
      dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖ ≤ Real.sqrt 2 * M := fun η ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt 2) M]
    exact mul_le_mul (hM _) (abs_dirichletSineMode_le k _) (abs_nonneg _) hM0
  rw [sineCoeff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const _)
    (Filter.Eventually.of_forall hbd)).trans_eq ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp

private lemma dirichletEigenvalue_mul_exp_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * a) ≤
      (2 / a) * (Real.exp (-(Real.pi ^ 2 * (a / 2)))) ^ k := by
  let x : ℝ := dirichletEigenvalue k * (a / 2)
  have hx0 : 0 ≤ x := mul_nonneg (dirichletEigenvalue_pos k).le (by positivity)
  have hx_mul : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have hexp_split : dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * a) =
      (2 / a) * (x * Real.exp (-x)) * Real.exp (-dirichletEigenvalue k * (a / 2)) := by
    have ha_ne : a ≠ 0 := ha.ne'
    calc dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * a)
        = (2 / a) * x * Real.exp (-(x + dirichletEigenvalue k * (a / 2))) := by
          congr 1
          · simp only [x]; field_simp
          · congr 1; simp only [x]; ring
      _ = (2 / a) * (x * Real.exp (-x)) * Real.exp (-dirichletEigenvalue k * (a / 2)) := by
          rw [neg_add, Real.exp_add, neg_mul]; ring
  rw [hexp_split]
  exact mul_le_mul (by nlinarith [show (0 : ℝ) < 2 / a by positivity])
    (dirichlet_eigenvalue_term_exp_le (half_pos ha) k) (Real.exp_pos _).le (by positivity)

private lemma abs_sineCoeff_mul_eig_le {u₀ : unitInterval → ℝ}
    {M a : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : unitInterval, |u₀ η| ≤ M) (ha : 0 < a) (k : ℕ) :
    dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * a) * |sineCoeff u₀ k| *
        Real.sqrt 2 ≤
      (2 * M * (2 / a)) * (Real.exp (-(Real.pi ^ 2 * (a / 2)))) ^ k := by
  have h1 := dirichletEigenvalue_mul_exp_le ha k
  have h2 := abs_sineCoeff_le hM0 hM k
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    (Real.sqrt_nonneg 2)).trans_eq ?_
  calc ((2 / a) * (Real.exp (-(Real.pi ^ 2 * (a / 2)))) ^ k) * (Real.sqrt 2 * M) * Real.sqrt 2
      = (Real.sqrt 2 * Real.sqrt 2) * M * (2 / a) *
          (Real.exp (-(Real.pi ^ 2 * (a / 2)))) ^ k := by ring
    _ = (2 * M * (2 / a)) * (Real.exp (-(Real.pi ^ 2 * (a / 2)))) ^ k := by
        rw [Real.mul_self_sqrt zero_le_two]

private lemma abs_heatSol_term_le {u₀ : unitInterval → ℝ} {M a : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ η : unitInterval, |u₀ η| ≤ M) (ha : 0 < a) (k : ℕ) (x : ℝ) :
    Real.exp (-dirichletEigenvalue k * a) * |sineCoeff u₀ k| * Real.sqrt 2 * |x| ≤
      2 * M * (Real.exp (-(Real.pi ^ 2 * a))) ^ k * |x| := by
  have h1 := mul_le_mul (dirichlet_eigenvalue_term_exp_le ha k) (abs_sineCoeff_le hM0 hM k)
    (abs_nonneg _) (pow_nonneg (Real.exp_nonneg _) k)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg 2))
    (abs_nonneg x)).trans_eq ?_
  calc (Real.exp (-(Real.pi ^ 2 * a))) ^ k * (Real.sqrt 2 * M) * Real.sqrt 2 * |x|
      = (Real.sqrt 2 * Real.sqrt 2) * M * (Real.exp (-(Real.pi ^ 2 * a))) ^ k * |x| := by ring
    _ = 2 * M * (Real.exp (-(Real.pi ^ 2 * a))) ^ k * |x| := by rw [Real.mul_self_sqrt zero_le_two]

private lemma pi_mul_succ_le_dirichletEigenvalue (k : ℕ) :
    ((k : ℝ) + 1) * Real.pi ≤ dirichletEigenvalue k := by
  have : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.pi := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [Real.two_le_pi]
  rw [dirichletEigenvalue_apply, sq]; nlinarith

private lemma heatSol_eq_integral {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {t : ℝ} (ht : 0 < t) (ξ : unitInterval) :
    heatSol u₀ t (ξ : ℝ) = ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  let F : ℕ → ℝ → ℝ := fun k η ↦
    (Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ) *
      (u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η))
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hF_bd : ∀ k η, ‖F k η‖ ≤ 2 * M * (Real.exp (-(Real.pi ^ 2 * t))) ^ k := fun k η ↦ by
    rw [Real.norm_eq_abs]; simp only [F, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmode : |dirichletSineMode k ξ| *
        |dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ≤ 2 :=
      (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k _)
        (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
    have h1 := mul_le_mul (dirichlet_eigenvalue_term_exp_le ht k) hmode
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg (Real.exp_nonneg _) k)
    calc Real.exp (-dirichletEigenvalue k * t) * |dirichletSineMode k ξ| *
          (|u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)| *
            |dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)|)
        = Real.exp (-dirichletEigenvalue k * t) *
            (|dirichletSineMode k ξ| *
              |dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)|) *
            |u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)| := by ring
      _ ≤ (Real.exp (-(Real.pi ^ 2 * t)) ^ k * 2) * M :=
          mul_le_mul h1 (hM _) (abs_nonneg _)
            (mul_nonneg (pow_nonneg (Real.exp_nonneg _) k) zero_le_two)
      _ = 2 * M * (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by ring
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦
    integrableOn_projIcc_continuous (φ := fun y ↦
      (Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ) *
        (u₀ y * dirichletSineMode k y))
      (continuous_const.mul (hu₀.mul (continuous_dirichletSineMode k)))
  have hF_sum : Summable fun k : ℕ ↦ ∫ η in Ioo (0 : ℝ) 1, ‖F k η‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (integral_mono (hF_int k).norm (integrable_const _) (hF_bd k)).trans_eq
        (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp))
      ((summable_exp_neg_pi_sq_mul t ht).mul_left (2 * M))
  have hker : ∀ η : ℝ, dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) = ∑' k : ℕ, F k η := fun η ↦ by
    rw [dirichletHeatKernel_def, ← (summable_dirichletHeatKernel_series ht ξ _).tsum_mul_right]
    exact tsum_congr fun k ↦ by dsimp only [F]; ring
  simp_rw [hker, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun k ↦ by
    dsimp only [F, sineCoeff]; rw [integral_const_mul, dirichletSineMode_apply]; ring

private lemma heatSol_zero_left (u₀ : unitInterval → ℝ) (t : ℝ) : heatSol u₀ t 0 = 0 := by
  simp [heatSol]

private lemma heatSol_one_left (u₀ : unitInterval → ℝ) (t : ℝ) : heatSol u₀ t 1 = 0 := by
  simp only [heatSol, mul_one]
  have h0 : ∀ k : ℕ, Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k * Real.sqrt 2 *
      Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := fun k ↦ by
    rw [show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]
  simp_rw [h0, tsum_zero]

private lemma continuousOn_heatSol {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatSol u₀ p.1 p.2) (Ici τ ×ˢ univ) := by
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_tsum (fun k ↦ by fun_prop)
    ((summable_exp_neg_pi_sq_mul τ hτ).mul_left (2 * M)) fun k p ↦ ?_
  have hp1 : τ ≤ p.1.1 := p.2.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hexp : Real.exp (-dirichletEigenvalue k * p.1.1) ≤ Real.exp (-dirichletEigenvalue k * τ) :=
    Real.exp_le_exp.mpr (by nlinarith [dirichletEigenvalue_pos k])
  have h1 : Real.exp (-dirichletEigenvalue k * p.1.1) * |sineCoeff u₀ k| * Real.sqrt 2 *
        |Real.sin (((k : ℝ) + 1) * Real.pi * p.1.2)| ≤
      Real.exp (-dirichletEigenvalue k * τ) * |sineCoeff u₀ k| * Real.sqrt 2 *
        |Real.sin (((k : ℝ) + 1) * Real.pi * p.1.2)| := by gcongr
  exact (h1.trans (abs_heatSol_term_le hM0 hM hτ k _)).trans
    (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))

private lemma hasDerivAt_heatSol_time {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {τ t : ℝ} (hτ : 0 < τ) (ht : τ < t) (ξ : ℝ) :
    HasDerivAt (fun s ↦ heatSol u₀ s ξ) (heatSolDerivXX u₀ t ξ) t := by
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  let g : ℕ → ℝ → ℝ := fun k s ↦ Real.exp (-dirichletEigenvalue k * s) * sineCoeff u₀ k *
    Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)
  let g' : ℕ → ℝ → ℝ := fun k s ↦ -dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * s) *
    sineCoeff u₀ k * Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)
  have hsum : Summable fun k : ℕ ↦ (2 * M * (2 / (τ / 2))) *
      (Real.exp (-(Real.pi ^ 2 * ((τ / 2) / 2)))) ^ k :=
    (summable_exp_neg_pi_sq_mul ((τ / 2) / 2) (by positivity)).mul_left _
  have hsum0 : Summable fun k : ℕ ↦ g k t := by
    have ht0 : 0 < t := hτ.trans ht
    refine Summable.of_norm_bounded ((summable_exp_neg_pi_sq_mul t ht0).mul_left (2 * M)) fun k ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact (abs_heatSol_term_le hM0 hM ht0 k _).trans
      (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  change HasDerivAt (fun s ↦ ∑' k, g k s) (∑' k, g' k t) t
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hsum (isOpen_Ioi (a := τ / 2))
    isPreconnected_Ioi (fun k s _ ↦ ?_) (fun k s hs ↦ ?_) (mem_Ioi.mpr (by linarith)) hsum0
    (mem_Ioi.mpr (by linarith))
  · have hlin : HasDerivAt (fun y : ℝ ↦ -dirichletEigenvalue k * y) (-dirichletEigenvalue k) s :=
      ((hasDerivAt_id s).const_mul (-dirichletEigenvalue k)).congr_deriv (by ring)
    exact ((hlin.exp.mul_const (sineCoeff u₀ k * Real.sqrt 2 *
      Real.sin (((k : ℝ) + 1) * Real.pi * ξ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp only [g]; ring)).congr_deriv
      (by simp only [g']; ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (dirichletEigenvalue_pos k), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hs_le : Real.exp (-dirichletEigenvalue k * s) ≤
        Real.exp (-dirichletEigenvalue k * (τ / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [dirichletEigenvalue_pos k, show τ / 2 < s from hs])
    have hlam : 0 ≤ dirichletEigenvalue k := (dirichletEigenvalue_pos k).le
    have h1 : dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * s) * |sineCoeff u₀ k| *
          Real.sqrt 2 ≤
        dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * (τ / 2)) * |sineCoeff u₀ k| *
          Real.sqrt 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1
      (abs_nonneg (Real.sin (((k : ℝ) + 1) * Real.pi * ξ)))
    exact (h2.trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))).trans
      (abs_sineCoeff_mul_eig_le hM0 hM (half_pos hτ) k)

private lemma hasDerivAt_heatSol_space {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    HasDerivAt (fun y ↦ heatSol u₀ t y) (heatSolDerivX u₀ t ξ) ξ := by
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  let g : ℕ → ℝ → ℝ := fun k y ↦ Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * y)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * y)
  have hsum : Summable fun k : ℕ ↦ (2 * M * (2 / t)) *
      (Real.exp (-(Real.pi ^ 2 * (t / 2)))) ^ k :=
    (summable_exp_neg_pi_sq_mul (t / 2) (half_pos ht)).mul_left _
  have hsum0 : Summable fun k : ℕ ↦ g k 0 := by
    simp only [g, mul_zero, Real.sin_zero]; exact summable_zero
  change HasDerivAt (fun y ↦ ∑' k, g k y) (∑' k, g' k ξ) ξ
  refine hasDerivAt_tsum (g := g) (g' := g') hsum (fun k y ↦ ?_) (fun k y ↦ ?_) hsum0 ξ
  · have hlin : HasDerivAt (fun z : ℝ ↦ ((k : ℝ) + 1) * Real.pi * z) (((k : ℝ) + 1) * Real.pi) y :=
      ((hasDerivAt_id y).const_mul (((k : ℝ) + 1) * Real.pi)).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_sin _).comp y hlin).const_mul
      (Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
        Real.sqrt 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [g, Function.comp_apply])).congr_deriv
      (by simp only [g']; ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (mul_pos (by positivity) Real.pi_pos)]
    have h2 : Real.exp (-dirichletEigenvalue k * t) * |sineCoeff u₀ k| * Real.sqrt 2 *
        (((k : ℝ) + 1) * Real.pi) ≤
        dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * t) * |sineCoeff u₀ k| *
          Real.sqrt 2 := by
      calc _ = (((k : ℝ) + 1) * Real.pi) * Real.exp (-dirichletEigenvalue k * t) *
              |sineCoeff u₀ k| * Real.sqrt 2 := by ring
        _ ≤ _ := by gcongr; exact pi_mul_succ_le_dirichletEigenvalue k
    have hcos := mul_le_mul_of_nonneg_right h2
      (abs_nonneg (Real.cos (((k : ℝ) + 1) * Real.pi * y)))
    have := (dirichletEigenvalue_pos k).le
    exact (hcos.trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))).trans
      (abs_sineCoeff_mul_eig_le hM0 hM ht k)

private lemma hasDerivAt_heatSolDerivX_space {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    HasDerivAt (fun y ↦ heatSolDerivX u₀ t y) (heatSolDerivXX u₀ t ξ) ξ := by
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  let g : ℕ → ℝ → ℝ := fun k y ↦ Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k *
    Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * y)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ -dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * t) *
    sineCoeff u₀ k * Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * y)
  have hsum : Summable fun k : ℕ ↦ (2 * M * (2 / t)) *
      (Real.exp (-(Real.pi ^ 2 * (t / 2)))) ^ k :=
    (summable_exp_neg_pi_sq_mul (t / 2) (half_pos ht)).mul_left _
  have hsum0 : Summable fun k : ℕ ↦ g k 0 := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    dsimp only [g]
    rw [Real.norm_eq_abs, mul_zero, Real.cos_zero, mul_one, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_pos (mul_pos (by positivity) Real.pi_pos)]
    have h1 : Real.exp (-dirichletEigenvalue k * t) * |sineCoeff u₀ k| * Real.sqrt 2 *
          (((k : ℝ) + 1) * Real.pi) ≤
        dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * t) * |sineCoeff u₀ k| *
          Real.sqrt 2 := by
      calc _ = (((k : ℝ) + 1) * Real.pi) * Real.exp (-dirichletEigenvalue k * t) *
              |sineCoeff u₀ k| * Real.sqrt 2 := by ring
        _ ≤ _ := by gcongr; exact pi_mul_succ_le_dirichletEigenvalue k
    exact h1.trans (abs_sineCoeff_mul_eig_le hM0 hM ht k)
  change HasDerivAt (fun y ↦ ∑' k, g k y) (∑' k, g' k ξ) ξ
  refine hasDerivAt_tsum (g := g) (g' := g') hsum (fun k y ↦ ?_) (fun k y ↦ ?_) hsum0 ξ
  · have hlin : HasDerivAt (fun z : ℝ ↦ ((k : ℝ) + 1) * Real.pi * z) (((k : ℝ) + 1) * Real.pi) y :=
      ((hasDerivAt_id y).const_mul (((k : ℝ) + 1) * Real.pi)).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_cos _).comp y hlin).const_mul
      (Real.exp (-dirichletEigenvalue k * t) * sineCoeff u₀ k * Real.sqrt 2 *
        (((k : ℝ) + 1) * Real.pi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [g, Function.comp_apply])).congr_deriv
      (by simp only [g']; rw [dirichletEigenvalue_apply]; ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (dirichletEigenvalue_pos k), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    have := (dirichletEigenvalue_pos k).le
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (abs_sineCoeff_mul_eig_le hM0 hM ht k)

private def gaussianKernel1D (t z : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (4 * t))

private lemma integral_gaussianKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, gaussianKernel1D t z = 1 := by
  simp only [gaussianKernel1D, integral_const_mul]
  have hrew : (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * t))) =
      fun z : ℝ ↦ Real.exp (-(1 / (4 * t)) * z ^ 2) := by
    ext z; congr 1; ring
  rw [hrew, integral_gaussian (1 / (4 * t)),
    show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp,
    one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

private lemma integral_gaussianKernel1D_half {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t)) = Real.sqrt 2 := by
  rw [integral_const_mul]
  have hrew : (fun z : ℝ ↦ Real.exp (-z ^ 2 / (8 * t))) =
      fun z : ℝ ↦ Real.exp (-(1 / (8 * t)) * z ^ 2) := by
    ext z; congr 1; ring
  rw [hrew, integral_gaussian (1 / (8 * t)),
    show Real.pi / (1 / (8 * t)) = 2 * (4 * Real.pi * t) by field_simp; ring,
    Real.sqrt_mul zero_le_two]
  have hne : Real.sqrt (4 * Real.pi * t) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp

private lemma exp_neg_div_mul_inv_sqrt_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-c / t) ≤
      Real.sqrt t / (2 * c * Real.sqrt Real.pi) := by
  have hle : Real.exp (-c / t) ≤ t / c := by
    rw [show -c / t = -(c / t) by ring, Real.exp_neg, ← inv_div c t]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c / t)])
  have hsqrt : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * Real.sqrt t := by
    rw [show (4 : ℝ) * Real.pi * t = 2 ^ 2 * Real.pi * t by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [hsqrt]
  have hts : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hp : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have ht' : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hc' : c ≠ 0 := hc.ne'
  calc 1 / (2 * Real.sqrt Real.pi * Real.sqrt t) * (t / c)
      = (Real.sqrt t * Real.sqrt t) / (2 * c * Real.sqrt Real.pi * Real.sqrt t) := by
        rw [hts]; ring
    _ = Real.sqrt t / (2 * c * Real.sqrt Real.pi) := by field_simp

private lemma gaussianKernel1D_nonneg {t z : ℝ} : 0 ≤ gaussianKernel1D t z :=
  mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

private lemma abs_remKernel_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (ξ : unitInterval) {η : ℝ} (hη : η ∈ Icc δ (1 - δ)) :
    |dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
        gaussianKernel1D t ((ξ : ℝ) - η)| ≤
      (2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) *
        (Real.sqrt t / (2 * (δ ^ 2 / 8) * Real.sqrt Real.pi)) := by
  have hη01 : η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hproj : ((Set.projIcc (0 : ℝ) 1 zero_le_one η : unitInterval) : ℝ) = η := by
    simp [Set.projIcc_of_mem zero_le_one hη01]
  rw [dirichletHeatKernel_eq_gaussian_image_series ht0, hproj]
  let f1 : ℤ → ℝ := fun m ↦ Real.exp (-((ξ : ℝ) - η + 2 * (m : ℝ)) ^ 2 / (4 * t))
  let f2 : ℤ → ℝ := fun m ↦ Real.exp (-((ξ : ℝ) + η + 2 * (m : ℝ)) ^ 2 / (4 * t))
  have hs1 := summable_gaussian_shift ht0 ((ξ : ℝ) - η)
  have hs2 := summable_gaussian_shift ht0 ((ξ : ℝ) + η)
  have hbase : Summable fun m : ℤ ↦ Real.exp (-(m : ℝ) ^ 2 / 8) := by
    simpa [div_eq_mul_inv, mul_comm] using summable_exp_neg_int_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hbd_exp : ∀ (x : ℝ) (m : ℤ), δ ^ 2 / 2 + (m : ℝ) ^ 2 / 2 ≤ x ^ 2 →
      Real.exp (-x ^ 2 / (4 * t)) ≤ Real.exp (-δ ^ 2 / (8 * t)) * Real.exp (-(m : ℝ) ^ 2 / 8) := by
    intro x m hcomb; rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := div_le_div_of_nonneg_right (neg_le_neg hcomb) (by positivity : 0 ≤ 4 * t)
    have h3 : -(m : ℝ) ^ 2 / (8 * t) ≤ -(m : ℝ) ^ 2 / 8 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    linarith [show -(δ ^ 2 / 2 + (m : ℝ) ^ 2 / 2) / (4 * t) =
      -δ ^ 2 / (8 * t) + -(m : ℝ) ^ 2 / (8 * t) by ring]
  have hbd_half : ∀ x : ℝ, δ ^ 2 / 2 ≤ x ^ 2 →
      Real.exp (-x ^ 2 / (4 * t)) ≤ Real.exp (-δ ^ 2 / (8 * t)) := fun x hx ↦
    Real.exp_le_exp.mpr <| by
      have h1 := div_le_div_of_nonneg_right (neg_le_neg hx) (by positivity : 0 ≤ 4 * t)
      linarith [show -(δ ^ 2 / 2) / (4 * t) = -δ ^ 2 / (8 * t) by ring]
  have hbd1 : ∀ m : ℤ, (if m = 0 then 0 else f1 m) ≤
      Real.exp (-δ ^ 2 / (8 * t)) * Real.exp (-(m : ℝ) ^ 2 / 8) := by
    intro m; split_ifs with hm
    · positivity
    · have hξ0 := ξ.2.1; have hξ1 := ξ.2.2
      have hm_abs : |(m : ℝ)| ≤ |(ξ : ℝ) - η + 2 * (m : ℝ)| := by
        rcases le_or_gt m (-1) with hm1 | hm1
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hη.1])]; linarith [hη.1]
        · have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hη.2])]; linarith [hη.2]
      have hsq : (m : ℝ) ^ 2 ≤ ((ξ : ℝ) - η + 2 * (m : ℝ)) ^ 2 := by
        rw [← sq_abs (m : ℝ), ← sq_abs ((ξ : ℝ) - η + 2 * (m : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        rw [← sq_abs (m : ℝ)]; nlinarith
      exact hbd_exp _ m (by nlinarith [show δ ^ 2 ≤ 1 by nlinarith])
  have hbd2 : ∀ m : ℤ, f2 m ≤ Real.exp (-δ ^ 2 / (8 * t)) *
      (((if m = 0 then (1 : ℝ) else 0) + (if m = -1 then (1 : ℝ) else 0)) +
        Real.exp (-(m : ℝ) ^ 2 / 8)) := by
    intro m; have hξ0 := ξ.2.1; have hξ1 := ξ.2.2
    by_cases hm0 : m = 0
    · subst hm0; dsimp only [f2]
      have h1 := hbd_half ((ξ : ℝ) + η + 2 * ((0 : ℤ) : ℝ))
        (by simp only [Int.cast_zero]; nlinarith [hη.1])
      exact h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by simp [Real.exp_zero]))
    · by_cases hm1 : m = -1
      · subst hm1; dsimp only [f2]
        have h1 := hbd_half ((ξ : ℝ) + η + 2 * ((-1 : ℤ) : ℝ))
          (by simp only [Int.cast_neg, Int.cast_one]; nlinarith [hη.2])
        exact h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le
          (by norm_num; exact (Real.exp_pos _).le))
      · have hsq : (m : ℝ) ^ 2 ≤ ((ξ : ℝ) + η + 2 * (m : ℝ)) ^ 2 := by
          rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
          · have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
            nlinarith [hη.2]
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            nlinarith [hη.1]
        have hm1_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          rw [← sq_abs (m : ℝ)]; nlinarith
        simp only [hm0, hm1, ↓reduceIte, add_zero, zero_add]
        exact hbd_exp _ m (by nlinarith [show δ ^ 2 ≤ 1 by nlinarith])
  have hr : Summable fun m : ℤ ↦ if m = 0 then 0 else f1 m :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) hbd1 (hbase.mul_left _)
  have hf1_split : ∑' m : ℤ, f1 m = f1 0 + ∑' m : ℤ, if m = 0 then 0 else f1 m := by
    have hadd := (hasSum_ite_eq (0 : ℤ) (f1 0)).summable.tsum_add hr
    rw [(hasSum_ite_eq (0 : ℤ) (f1 0)).tsum_eq] at hadd
    refine (tsum_congr fun m ↦ ?_).trans hadd
    by_cases hm : m = 0 <;> simp [hm]
  have hf_diff : (1 / Real.sqrt (4 * Real.pi * t)) * ∑' m : ℤ, (f1 m - f2 m) -
      gaussianKernel1D t ((ξ : ℝ) - η) =
      (1 / Real.sqrt (4 * Real.pi * t)) *
        ((∑' m : ℤ, if m = 0 then 0 else f1 m) - ∑' m : ℤ, f2 m) := by
    rw [hs1.tsum_sub hs2, hf1_split]
    simp only [gaussianKernel1D, f1, Int.cast_zero, mul_zero, add_zero]; ring
  rw [hf_diff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (4 * Real.pi * t))]
  have hs0_1 := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have hsm1_1 := (hasSum_ite_eq (-1 : ℤ) (1 : ℝ)).summable
  have hs_ind_maj := (hs0_1.add hsm1_1).add hbase
  have hsum1_le : ∑' m : ℤ, (if m = 0 then 0 else f1 m) ≤
      Real.exp (-δ ^ 2 / (8 * t)) * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8) := by
    rw [← tsum_mul_left]; exact hr.tsum_le_tsum hbd1 (hbase.mul_left _)
  have hsum2_le : ∑' m : ℤ, f2 m ≤
      Real.exp (-δ ^ 2 / (8 * t)) * (2 + ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) := by
    calc ∑' m : ℤ, f2 m ≤ Real.exp (-δ ^ 2 / (8 * t)) *
          ∑' m : ℤ, (((if m = 0 then (1 : ℝ) else 0) + (if m = -1 then (1 : ℝ) else 0)) +
            Real.exp (-(m : ℝ) ^ 2 / 8)) := by
          rw [← hs_ind_maj.tsum_mul_left]; exact hs2.tsum_le_tsum hbd2 (hs_ind_maj.mul_left _)
      _ = Real.exp (-δ ^ 2 / (8 * t)) * (2 + ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) := by
          rw [(hs0_1.add hsm1_1).tsum_add hbase, hs0_1.tsum_add hsm1_1,
            (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).tsum_eq, (hasSum_ite_eq (-1 : ℤ) (1 : ℝ)).tsum_eq]
          norm_num
  have hsum1_nn : 0 ≤ ∑' m : ℤ, if m = 0 then 0 else f1 m :=
    tsum_nonneg fun m ↦ by split_ifs <;> positivity
  have hsum2_nn : 0 ≤ ∑' m : ℤ, f2 m := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have habs_sub : |(∑' m : ℤ, if m = 0 then 0 else f1 m) - ∑' m : ℤ, f2 m| ≤
      (2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) * Real.exp (-δ ^ 2 / (8 * t)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_main := exp_neg_div_mul_inv_sqrt_le (show (0 : ℝ) < δ ^ 2 / 8 by positivity) ht0
  have hexp_rew : -δ ^ 2 / (8 * t) = -(δ ^ 2 / 8) / t := by ring
  calc (1 / Real.sqrt (4 * Real.pi * t)) * |(∑' m : ℤ, if m = 0 then 0 else f1 m) - ∑' m : ℤ, f2 m|
      ≤ (1 / Real.sqrt (4 * Real.pi * t)) *
          ((2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) * Real.exp (-δ ^ 2 / (8 * t))) :=
        mul_le_mul_of_nonneg_left habs_sub (by positivity)
    _ = (2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) *
          ((1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(δ ^ 2 / 8) / t)) := by
        rw [hexp_rew]; ring
    _ ≤ (2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)) *
          (Real.sqrt t / (2 * (δ ^ 2 / 8) * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left hexp_main
          (add_nonneg zero_le_two
            (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)))

private lemma integral_gaussianKernel_sub_le {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {M δ t ε r : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η : unitInterval, |u₀ η| ≤ M)
    (hδ0 : 0 < δ) (hsupp : ∀ η : unitInterval, (η : ℝ) ≤ δ ∨ 1 - δ ≤ (η : ℝ) → u₀ η = 0)
    (ht : 0 < t) (hr0 : 0 < r)
    (hr : ∀ ⦃a b : unitInterval⦄, dist a b < r → dist (u₀ a) (u₀ b) < ε / 3)
    (hε : 0 < ε) (ξ : unitInterval) :
    |(∫ η in Ioo (0 : ℝ) 1, gaussianKernel1D t ((ξ : ℝ) - η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) - u₀ ξ| ≤
      ε / 3 + 2 * M * Real.sqrt 2 * Real.exp (-r ^ 2 / (8 * t)) := by
  have hcomp : ∀ η : ℝ, η ∉ Ioo (0 : ℝ) 1 →
      gaussianKernel1D t ((ξ : ℝ) - η) * u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) = 0 := by
    intro η hη; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hη
    have hproj01 : (Set.projIcc (0 : ℝ) 1 zero_le_one η : ℝ) ≤ δ ∨
        1 - δ ≤ (Set.projIcc (0 : ℝ) 1 zero_le_one η : ℝ) := by
      rcases hη with h0 | h1
      · exact Or.inl (by rw [Set.projIcc_of_le_left zero_le_one h0]; exact hδ0.le)
      · exact Or.inr (by rw [Set.projIcc_of_right_le zero_le_one h1]; linarith)
    rw [hsupp _ hproj01, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
  have hsub : ∫ η : ℝ, gaussianKernel1D t ((ξ : ℝ) - η) *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) =
      ∫ z : ℝ, gaussianKernel1D t z * u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z)) := by
    have h2 := integral_neg_eq_self (μ := volume) (fun η : ℝ ↦
      gaussianKernel1D t ((ξ : ℝ) - η) * u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η))
    calc ∫ η : ℝ, gaussianKernel1D t ((ξ : ℝ) - η) * u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)
        = ∫ η : ℝ, gaussianKernel1D t ((ξ : ℝ) + η) *
            u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (-η)) := by rw [← h2]; simp only [sub_neg_eq_add]
      _ = ∫ z : ℝ, gaussianKernel1D t ((ξ : ℝ) + (-(ξ : ℝ) + z)) *
            u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (-(-(ξ : ℝ) + z))) := by
          rw [← integral_add_left_eq_self (fun η : ℝ ↦ gaussianKernel1D t ((ξ : ℝ) + η) *
            u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (-η))) (-(ξ : ℝ))]
      _ = ∫ z : ℝ, gaussianKernel1D t z *
            u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
            dsimp only
            rw [add_neg_cancel_left, show -(-(ξ : ℝ) + z) = (ξ : ℝ) - z by ring])
  rw [hsub]
  have hg_int : Integrable (fun z : ℝ ↦ gaussianKernel1D t z) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).congr
      (Filter.Eventually.of_forall fun z ↦
        congr_arg Real.exp (by ring))).const_mul _
  have hg_half_int : Integrable
      (fun z : ℝ ↦ (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t))) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * t))).congr
      (Filter.Eventually.of_forall fun z ↦
        congr_arg Real.exp (by ring))).const_mul _
  have hf1_int : Integrable (fun z : ℝ ↦ gaussianKernel1D t z *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z))) :=
    Integrable.mono' (hg_int.const_mul M)
      (((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul
        (hu₀.comp ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg gaussianKernel1D_nonneg]
        exact (mul_le_mul_of_nonneg_left (hM _) gaussianKernel1D_nonneg).trans_eq (mul_comm _ _))
  have hdiff_int : (∫ z : ℝ, gaussianKernel1D t z *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z))) - u₀ ξ =
      ∫ z : ℝ, gaussianKernel1D t z *
        (u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z)) - u₀ ξ) := by
    have hconst : ∫ z : ℝ, gaussianKernel1D t z * u₀ ξ = u₀ ξ := by
      rw [integral_mul_const, integral_gaussianKernel1D ht, one_mul]
    nth_rw 1 [← hconst]
    rw [← integral_sub hf1_int (hg_int.mul_const (u₀ ξ))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hproj_xi : ((Set.projIcc (0 : ℝ) 1 zero_le_one (ξ : ℝ) : unitInterval) : ℝ) = (ξ : ℝ) := by
    simp [Set.projIcc_of_mem zero_le_one ξ.2]
  have hpt_bd : ∀ z : ℝ,
      ‖gaussianKernel1D t z * (u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z)) - u₀ ξ)‖ ≤
        (ε / 3) * gaussianKernel1D t z + (2 * M * Real.exp (-r ^ 2 / (8 * t))) *
            ((1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t))) := by
    intro z; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg gaussianKernel1D_nonneg]
    let y : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((ξ : ℝ) - z)
    by_cases hzr : |z| < r
    · have hdist : dist y ξ < r := by
        rw [Subtype.dist_eq, Real.dist_eq]
        calc |(y : ℝ) - (ξ : ℝ)|
            = |(y : ℝ) - (Set.projIcc (0 : ℝ) 1 zero_le_one (ξ : ℝ) : unitInterval)| := by
                congr 2; exact hproj_xi.symm
          _ ≤ |((ξ : ℝ) - z) - (ξ : ℝ)| := projIcc_abs_sub_le _ _
          _ = |z| := by rw [sub_sub_cancel_left, abs_neg]
          _ < r := hzr
      have hu_lt := Real.dist_eq _ _ ▸ hr hdist
      have h1 : gaussianKernel1D t z * |u₀ y - u₀ ξ| ≤ (ε / 3) * gaussianKernel1D t z := by
        rw [mul_comm (ε / 3)]; exact mul_le_mul_of_nonneg_left hu_lt.le gaussianKernel1D_nonneg
      linarith [show 0 ≤ (2 * M * Real.exp (-r ^ 2 / (8 * t))) *
        ((1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t))) by positivity]
    · have hsq : r ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs z]; exact pow_le_pow_left₀ hr0.le (le_of_not_gt hzr) 2
      have hg_le : gaussianKernel1D t z ≤ Real.exp (-r ^ 2 / (8 * t)) *
          ((1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t))) := by
        simp only [gaussianKernel1D]; rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have h1 := div_le_div_of_nonneg_right (neg_le_neg (by linarith : r ^ 2 / 2 + z ^ 2 / 2 ≤
          z ^ 2)) (by positivity : 0 ≤ 4 * t)
        linarith [show -(r ^ 2 / 2 + z ^ 2 / 2) / (4 * t) =
          -r ^ 2 / (8 * t) + -z ^ 2 / (8 * t) by ring]
      have hy_bd := hM y
      have hu_bd : |u₀ y - u₀ ξ| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hy_bd, hM ξ])
      have h1 : gaussianKernel1D t z * |u₀ y - u₀ ξ| ≤
          (2 * M * Real.exp (-r ^ 2 / (8 * t))) *
            ((1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-z ^ 2 / (8 * t))) :=
        (mul_le_mul hg_le hu_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hge0 := mul_nonneg (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 3))
        (gaussianKernel1D_nonneg (t := t) (z := z))
      linarith
  refine (norm_integral_le_of_norm_le ((hg_int.const_mul (ε / 3)).add (hg_half_int.const_mul _))
    (Filter.Eventually.of_forall hpt_bd)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hg_int.const_mul _) (hg_half_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_gaussianKernel1D ht, integral_gaussianKernel1D_half ht]
  ring

private lemma tendstoUniformly_heatSol_zero {u₀ : unitInterval → ℝ} (hu₀ : Continuous u₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsupp : ∀ η : unitInterval, (η : ℝ) ≤ δ ∨ 1 - δ ≤ (η : ℝ) → u₀ η = 0) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ ξ : unitInterval,
      |heatSol u₀ t (ξ : ℝ) - u₀ ξ| < ε := by
  intro ε hε
  let M : ℝ := ‖(⟨u₀, hu₀⟩ : C(unitInterval, ℝ))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM : ∀ η : unitInterval, |u₀ η| ≤ M := fun η ↦ ContinuousMap.norm_coe_le_norm ⟨u₀, hu₀⟩ η
  obtain ⟨r, hr0, hr⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu₀) (ε / 3) (by positivity)
  let C_rem : ℝ := 2 + 2 * ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / 8)
  let A_rem : ℝ := M * C_rem / (2 * (δ ^ 2 / 8) * Real.sqrt Real.pi)
  have hA_rem_nn : 0 ≤ A_rem := by
    have : 0 ≤ C_rem :=
      add_nonneg zero_le_two (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    positivity
  have ht_gauss : Tendsto (fun t : ℝ ↦ 2 * M * Real.sqrt 2 * Real.exp (-r ^ 2 / (8 * t)))
      (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ -(r ^ 2 / 8) * t⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (Real.tendsto_exp_atBot.comp hinv).const_mul (2 * M * Real.sqrt 2)
  have ht_rem : Tendsto (fun t : ℝ ↦ A_rem * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ ↦ A_rem * Real.sqrt t) (𝓝 (0 : ℝ)) (𝓝 (A_rem * Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).const_mul A_rem
    simpa [Real.sqrt_zero, mul_zero] using hs.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * M * Real.sqrt 2 * Real.exp (-r ^ 2 / (8 * t)) < ε / 3 :=
    ht_gauss (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, A_rem * Real.sqrt t < ε / 3 :=
    ht_rem (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  have hev3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) fun _ h ↦ h.2.le
  obtain ⟨t₀, ht₀, ht_prop⟩ := Metric.mem_nhdsWithin_iff.mp ((hev1.and hev2).and hev3)
  refine ⟨t₀, ht₀, fun t ht ξ ↦ ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) t₀ ∩ Ioi 0 :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
  obtain ⟨⟨ht_g, ht_r⟩, ht_le1⟩ := ht_prop hmem
  rw [heatSol_eq_integral hu₀ ht.1 ξ]
  have hu_zero : ∀ η : ℝ, η ∉ Icc δ (1 - δ) → u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) = 0 := by
    intro η hη; rw [mem_Icc, not_and_or, not_le, not_le] at hη
    rcases hη with hη | hη
    · exact hsupp _ (Or.inl (by
        rcases le_total η 0 with h0 | h0
        · rw [Set.projIcc_of_le_left zero_le_one h0]; exact hδ0.le
        · rw [Set.projIcc_of_mem zero_le_one ⟨h0, by linarith⟩]; exact hη.le))
    · exact hsupp _ (Or.inr (by
        rcases le_total 1 η with h1 | h1
        · rw [Set.projIcc_of_right_le zero_le_one h1]; linarith
        · rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, h1⟩]; exact hη.le))
  have hsplit_int : ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) =
      (∫ η in Ioo (0 : ℝ) 1, gaussianKernel1D t ((ξ : ℝ) - η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) +
      ∫ η in Ioo (0 : ℝ) 1,
        (dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
          gaussianKernel1D t ((ξ : ℝ) - η)) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
    have hg_cont : Continuous fun y : unitInterval ↦ gaussianKernel1D t ((ξ : ℝ) - (y : ℝ)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_subtype_val).pow 2).neg.div_const _))
    have hk_cont : Continuous fun y : unitInterval ↦ dirichletHeatKernel t ξ y :=
      (continuous_dirichletHeatKernel_of_pos ht.1).comp (continuous_const.prodMk continuous_id)
    have hr1 : IntegrableOn (fun η : ℝ ↦ gaussianKernel1D t ((ξ : ℝ) - η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) (Ioo (0 : ℝ) 1) :=
      (integrableOn_projIcc_continuous (hg_cont.mul hu₀)).congr_fun
        (fun η hη ↦ by simp [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hη)])
        measurableSet_Ioo
    have hr2 : IntegrableOn (fun η : ℝ ↦
        (dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
          gaussianKernel1D t ((ξ : ℝ) - η)) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) (Ioo (0 : ℝ) 1) :=
      (integrableOn_projIcc_continuous ((hk_cont.sub hg_cont).mul hu₀)).congr_fun
        (fun η hη ↦ by simp [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hη)])
        measurableSet_Ioo
    rw [← integral_add hr1 hr2]; exact setIntegral_congr_fun measurableSet_Ioo fun η _ ↦ by ring
  have hpart1 := integral_gaussianKernel_sub_le hu₀ hM0 hM hδ0 hsupp ht.1 hr0 hr hε ξ
  have hpart2 : |∫ η in Ioo (0 : ℝ) 1,
      (dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
        gaussianKernel1D t ((ξ : ℝ) - η)) *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ≤ A_rem * Real.sqrt t := by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    have hbd_int : ∀ η : ℝ,
        ‖(dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
            gaussianKernel1D t ((ξ : ℝ) - η)) *
          u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖ ≤ A_rem * Real.sqrt t := fun η ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hη : η ∈ Icc δ (1 - δ)
      · exact (mul_le_mul (abs_remKernel_le hδ0 hδ1 ht.1 ht_le1 ξ hη) (hM _) (abs_nonneg _)
          (by positivity)).trans_eq (by simp only [A_rem, C_rem]; ring)
      · rw [hu_zero η hη, abs_zero, mul_zero]; exact mul_nonneg hA_rem_nn (Real.sqrt_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const _)
      (Filter.Eventually.of_forall hbd_int)).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp
  rw [hsplit_int, add_sub_right_comm]
  have htri := abs_add_le
    ((∫ η in Ioo (0 : ℝ) 1, gaussianKernel1D t ((ξ : ℝ) - η) *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) - u₀ ξ)
    (∫ η in Ioo (0 : ℝ) 1,
      (dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) -
        gaussianKernel1D t ((ξ : ℝ) - η)) *
      u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η))
  linarith [htri, hpart1, hpart2, ht_g, ht_r]

private lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {f'' ξ₀ : ℝ}
    (hmin : IsLocalMin f ξ₀) (hf' : ∀ y, HasDerivAt f (f' y) y)
    (hf'' : HasDerivAt f' f'' ξ₀) : 0 ≤ f'' := by
  by_contra hlt; push Not at hlt
  have hf'0 : f' ξ₀ = 0 := hmin.hasDerivAt_eq_zero (hf' ξ₀)
  have hslope : Tendsto (fun y : ℝ ↦ (f' y - f' ξ₀) / (y - ξ₀)) (𝓝[>] ξ₀) (𝓝 f'') := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hf'').mono_left (nhdsGT_le_nhdsNE ξ₀)
    exact h0.congr fun y ↦ by simp [slope_def_field]
  have hev1 : ∀ᶠ y in 𝓝[>] ξ₀, (f' y - f' ξ₀) / (y - ξ₀) < 0 := hslope (Iio_mem_nhds hlt)
  have hev2 : ∀ᶠ y in 𝓝[>] ξ₀, f ξ₀ ≤ f y := hmin.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr0, hr_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
  let y₁ : ℝ := ξ₀ + r / 2
  have hy₁_mem : y₁ ∈ Metric.ball ξ₀ r ∩ Ioi ξ₀ :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq]; simp only [y₁, add_sub_cancel_left,
      abs_of_pos (half_pos hr0)]; linarith, mem_Ioi.mpr (by dsimp only [y₁]; linarith)⟩
  obtain ⟨c, hc, hslope_eq⟩ :=
    exists_hasDerivAt_eq_slope f f' (by dsimp only [y₁]; linarith : ξ₀ < y₁)
    (fun x _ ↦ (hf' x).continuousAt.continuousWithinAt) (fun x _ ↦ hf' x)
  have hc_mem : c ∈ Metric.ball ξ₀ r ∩ Ioi ξ₀ :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
        dsimp only [y₁] at hc; linarith [hc.2], hc.1⟩
  have hfc_neg : (f' c - f' ξ₀) / (c - ξ₀) < 0 := (hr_prop hc_mem).1
  rw [hf'0, sub_zero, div_neg_iff] at hfc_neg
  have hc_pos : 0 < c - ξ₀ := sub_pos.mpr hc.1
  have hfc_lt : f' c < 0 := by rcases hfc_neg with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have hslope_nn : 0 ≤ (f y₁ - f ξ₀) / (y₁ - ξ₀) :=
    div_nonneg (sub_nonneg.mpr (hr_prop hy₁_mem).2) (by dsimp only [y₁]; linarith)
  linarith

private lemma parabolic_min_principle {w wt wx wxx : ℝ → ℝ → ℝ} {τ T m ε : ℝ}
    (hτT : τ < T) (hε : 0 < ε)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc τ T ×ˢ Icc 0 1))
    (hwt : ∀ t ∈ Ioc τ T, ∀ ξ ∈ Ioo 0 1, HasDerivAt (fun s ↦ w s ξ) (wt t ξ) t)
    (hwx : ∀ t ∈ Ioc τ T, ∀ y : ℝ, HasDerivAt (fun z ↦ w t z) (wx t y) y)
    (hwxx : ∀ t ∈ Ioc τ T, ∀ ξ ∈ Ioo 0 1, HasDerivAt (fun z ↦ wx t z) (wxx t ξ) ξ)
    (hpde : ∀ t ∈ Ioc τ T, ∀ ξ ∈ Ioo 0 1, ε ≤ wt t ξ - wxx t ξ)
    (hinit : ∀ ξ ∈ Icc (0 : ℝ) 1, m ≤ w τ ξ)
    (hbdy : ∀ t ∈ Icc τ T, m ≤ w t 0 ∧ m ≤ w t 1) :
    ∀ p ∈ Icc τ T ×ˢ Icc (0 : ℝ) 1, m ≤ w p.1 p.2 := by
  let K : Set (ℝ × ℝ) := Icc τ T ×ˢ Icc (0 : ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(τ, 0), ⟨le_rfl, hτT.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨⟨t₀, ξ₀⟩, ht₀K, hmin⟩ := hKc.exists_isMinOn hKne hcont
  have hmin_ge : m ≤ w t₀ ξ₀ := by
    by_cases ht₀ : t₀ = τ
    · subst ht₀; exact hinit ξ₀ ht₀K.2
    · by_cases hξ0 : ξ₀ = 0
      · subst hξ0; exact (hbdy t₀ ht₀K.1).1
      · by_cases hξ1 : ξ₀ = 1
        · subst hξ1; exact (hbdy t₀ ht₀K.1).2
        · exfalso
          have ht₀_ioc : t₀ ∈ Ioc τ T := ⟨lt_of_le_of_ne ht₀K.1.1 (Ne.symm ht₀), ht₀K.1.2⟩
          have hξ₀_ioo : ξ₀ ∈ Ioo 0 1 :=
            ⟨lt_of_le_of_ne ht₀K.2.1 (Ne.symm hξ0), lt_of_le_of_ne ht₀K.2.2 hξ1⟩
          have hwt_le : wt t₀ ξ₀ ≤ 0 := by
            have hsl : Tendsto (fun s : ℝ ↦ (w s ξ₀ - w t₀ ξ₀) / (s - t₀)) (𝓝[<] t₀)
                (𝓝 (wt t₀ ξ₀)) := by
              have h0 := (hasDerivAt_iff_tendsto_slope.mp
                (hwt t₀ ht₀_ioc ξ₀ hξ₀_ioo)).mono_left (nhdsLT_le_nhdsNE t₀)
              exact h0.congr fun s ↦ by simp [slope_def_field]
            have hev : ∀ᶠ s in 𝓝[<] t₀, (w s ξ₀ - w t₀ ξ₀) / (s - t₀) ≤ 0 := by
              filter_upwards [Ioo_mem_nhdsLT ht₀_ioc.1, self_mem_nhdsWithin] with s hs hlt
              exact div_nonpos_of_nonneg_of_nonpos
                (sub_nonneg.mpr (@hmin (s, ξ₀) ⟨⟨hs.1.le, hs.2.le.trans ht₀K.1.2⟩, ht₀K.2⟩))
                (sub_neg.mpr hlt).le
            exact le_of_tendsto hsl hev
          have hwxx_ge : 0 ≤ wxx t₀ ξ₀ := by
            have hloc : IsLocalMin (fun y ↦ w t₀ y) ξ₀ := by
              filter_upwards [Ioo_mem_nhds hξ₀_ioo.1 hξ₀_ioo.2] with y hy
              exact @hmin (t₀, y) ⟨ht₀K.1, ⟨hy.1.le, hy.2.le⟩⟩
            exact second_deriv_nonneg_of_isLocalMin hloc (hwx t₀ ht₀_ioc)
              (hwxx t₀ ht₀_ioc ξ₀ hξ₀_ioo)
          linarith [hpde t₀ ht₀_ioc ξ₀ hξ₀_ioo]
  intro p hp; exact hmin_ge.trans (hmin hp)

/-- Parabolic maximum-principle `[0, 1]` bounds for the Dirichlet heat flow applied to a
compactly supported `[0, 1]`-valued continuous initial datum. -/
theorem integral_dirichletHeatKernel_mul_cutoff_bounds {u₀ : unitInterval → ℝ}
    (hu₀ : Continuous u₀) (hu₀_nn : ∀ η : unitInterval, 0 ≤ u₀ η)
    (hu₀_le : ∀ η : unitInterval, u₀ η ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsupp : ∀ η : unitInterval, (η : ℝ) ≤ δ ∨ 1 - δ ≤ (η : ℝ) → u₀ η = 0)
    {t : ℝ} (ht : 0 < t) (ξ : unitInterval) :
    0 ≤ ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ∧
    ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u₀ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ≤ 1 := by
  rw [← heatSol_eq_integral hu₀ ht ξ]
  have hbd_both : ∀ η₀ > 0, -η₀ ≤ heatSol u₀ t (ξ : ℝ) ∧ heatSol u₀ t (ξ : ℝ) ≤ 1 + η₀ := by
    intro η₀ hη₀
    obtain ⟨t₀, ht₀, ht₀_prop⟩ :=
      tendstoUniformly_heatSol_zero hu₀ hδ0 hδ1 hsupp (η₀ / 2) (half_pos hη₀)
    let τ : ℝ := min (t / 2) (t₀ / 2)
    have hτ0 : 0 < τ := lt_min (half_pos ht) (half_pos ht₀)
    have hτt : τ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
    have hτt₀ : τ ∈ Ioo 0 t₀ := ⟨hτ0, (min_le_right _ _).trans_lt (half_lt_self ht₀)⟩
    let ε : ℝ := η₀ / (2 * t)
    have hε0 : 0 < ε := by positivity
    have hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ heatSol u₀ p.1 p.2) (Icc τ t ×ˢ Icc 0 1) :=
      (continuousOn_heatSol hu₀ hτ0).mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))
    have ht_mem : (t, (ξ : ℝ)) ∈ Icc τ t ×ˢ Icc (0 : ℝ) 1 := ⟨⟨hτt.le, le_rfl⟩, ξ.2⟩
    let hmin_bdy : ∀ s ∈ Icc τ t,
        -η₀ / 2 ≤ heatSol u₀ s 0 + ε * s ∧ -η₀ / 2 ≤ heatSol u₀ s 1 + ε * s := fun s hs ↦
      ⟨by rw [heatSol_zero_left]; nlinarith [hτ0.trans_le hs.1],
       by rw [heatSol_one_left]; nlinarith [hτ0.trans_le hs.1]⟩
    let hmax_bdy : ∀ s ∈ Icc τ t,
        -η₀ / 2 ≤ 1 - heatSol u₀ s 0 + ε * s ∧ -η₀ / 2 ≤ 1 - heatSol u₀ s 1 + ε * s := fun s hs ↦
      ⟨by rw [heatSol_zero_left]; nlinarith [hτ0.trans_le hs.1],
       by rw [heatSol_one_left]; nlinarith [hτ0.trans_le hs.1]⟩
    have hlow : -η₀ / 2 ≤ heatSol u₀ t (ξ : ℝ) + ε * t :=
      parabolic_min_principle (w := fun s y ↦ heatSol u₀ s y + ε * s)
        (wt := fun s y ↦ heatSolDerivXX u₀ s y + ε) (wx := fun s y ↦ heatSolDerivX u₀ s y)
        (wxx := fun s y ↦ heatSolDerivXX u₀ s y) hτt hε0
        (hcont_u.add (continuousOn_const.mul continuousOn_fst))
        (fun s hs y _ ↦ (hasDerivAt_heatSol_time hu₀ hτ0 hs.1 y).add
          (by simpa using (hasDerivAt_id s).const_mul ε))
        (fun s hs y ↦ (hasDerivAt_heatSol_space hu₀ (hτ0.trans hs.1) y).add_const (ε * s))
        (fun s hs y _ ↦ hasDerivAt_heatSolDerivX_space hu₀ (hτ0.trans hs.1) y)
        (fun _ _ _ _ ↦ by linarith)
        (fun y hy ↦ by
          have := abs_lt.mp (ht₀_prop τ hτt₀ ⟨y, hy⟩)
          linarith [hu₀_nn ⟨y, hy⟩, mul_nonneg hε0.le hτ0.le]) hmin_bdy (t, (ξ : ℝ)) ht_mem
    have hup : -η₀ / 2 ≤ 1 - heatSol u₀ t (ξ : ℝ) + ε * t :=
      parabolic_min_principle (w := fun s y ↦ 1 - heatSol u₀ s y + ε * s)
        (wt := fun s y ↦ -heatSolDerivXX u₀ s y + ε) (wx := fun s y ↦ -heatSolDerivX u₀ s y)
        (wxx := fun s y ↦ -heatSolDerivXX u₀ s y) hτt hε0
        ((continuousOn_const.sub hcont_u).add (continuousOn_const.mul continuousOn_fst))
        (fun s hs y _ ↦ ((hasDerivAt_heatSol_time hu₀ hτ0 hs.1 y).const_sub 1).add
          (by simpa using (hasDerivAt_id s).const_mul ε))
        (fun s hs y ↦ ((hasDerivAt_heatSol_space hu₀ (hτ0.trans hs.1) y).const_sub 1).add_const
          (ε * s))
        (fun s hs y _ ↦ (hasDerivAt_heatSolDerivX_space hu₀ (hτ0.trans hs.1) y).neg)
        (fun _ _ _ _ ↦ by linarith)
        (fun y hy ↦ by
          have := abs_lt.mp (ht₀_prop τ hτt₀ ⟨y, hy⟩)
          linarith [hu₀_le ⟨y, hy⟩, mul_nonneg hε0.le hτ0.le]) hmax_bdy (t, (ξ : ℝ)) ht_mem
    have hεt : ε * t = η₀ / 2 := by simp only [ε]; field_simp [ht.ne']
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    linarith [(hbd_both (-heatSol u₀ t (ξ : ℝ) / 2) (by linarith)).1]
  · by_contra hgt; push Not at hgt
    linarith [(hbd_both ((heatSol u₀ t (ξ : ℝ) - 1) / 2) (by linarith)).2]

private lemma dirichletHeatKernel_nonneg_of_mem_Ioo {t : ℝ} (ht : 0 < t) (ξ : unitInterval)
    {η₀ : ℝ} (hη₀ : η₀ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ dirichletHeatKernel t ξ ⟨η₀, Ioo_subset_Icc_self hη₀⟩ := by
  by_contra hlt; push Not at hlt
  let η₀' : unitInterval := ⟨η₀, Ioo_subset_Icc_self hη₀⟩
  let kval : ℝ := dirichletHeatKernel t ξ η₀'
  have hcont_eta : Continuous fun η : unitInterval ↦ dirichletHeatKernel t ξ η :=
    (continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr0, hr_prop⟩ := Metric.continuousAt_iff.mp hcont_eta.continuousAt (-kval / 2)
    (by linarith)
  let ρ : ℝ := min (r / 2) (min η₀ (1 - η₀) / 3)
  have hρ0 : 0 < ρ :=
    lt_min (half_pos hr0) (div_pos (lt_min hη₀.1 (sub_pos.mpr hη₀.2)) (by norm_num))
  have hρ_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hρ3 : 3 * ρ ≤ min η₀ (1 - η₀) := by linarith [min_le_right (r / 2) (min η₀ (1 - η₀) / 3)]
  have hρ_eta0 : 2 * ρ < η₀ := by linarith [hρ3.trans (min_le_left η₀ (1 - η₀)), hη₀.1]
  have hρ_eta1 : 2 * ρ < 1 - η₀ := by linarith [hρ3.trans (min_le_right η₀ (1 - η₀)), hη₀.2]
  let φ : unitInterval → ℝ := fun η ↦ max 0 (1 - |(η : ℝ) - η₀| / ρ)
  have hφ_cont : Continuous φ := continuous_const.max (continuous_const.sub
    (((continuous_subtype_val.sub continuous_const).abs).div_const ρ))
  have hφ_nn : ∀ η, 0 ≤ φ η := fun _ ↦ le_max_left _ _
  have hφ_le1 : ∀ η, φ η ≤ 1 := fun η ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hρ0.le))
  let δ : ℝ := min (η₀ - ρ) (1 - η₀ - ρ) / 2
  have hδ0 : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hδ_twice1 : 2 * δ ≤ η₀ - ρ := by
    have h : 2 * δ = min (η₀ - ρ) (1 - η₀ - ρ) := by dsimp only [δ]; ring
    exact h ▸ min_le_left _ _
  have hδ_twice2 : 2 * δ ≤ 1 - η₀ - ρ := by
    have h : 2 * δ = min (η₀ - ρ) (1 - η₀ - ρ) := by dsimp only [δ]; ring
    exact h ▸ min_le_right _ _
  have hδ1 : δ < 1 / 2 := by linarith
  have hsupp : ∀ η : unitInterval, (η : ℝ) ≤ δ ∨ 1 - δ ≤ (η : ℝ) → φ η = 0 := fun η hη ↦ by
    have hδ_le1 : δ ≤ η₀ - ρ := by linarith
    have hδ_le2 : δ ≤ 1 - η₀ - ρ := by linarith
    have hdist : ρ ≤ |(η : ℝ) - η₀| := by
      rcases hη with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    exact max_eq_left (by linarith [(one_le_div hρ0).mpr hdist])
  have hge0 :=
    (integral_dirichletHeatKernel_mul_cutoff_bounds hφ_cont hφ_nn hφ_le1 hδ0 hδ1 hsupp ht ξ).1
  have hle_pt : ∀ η : ℝ, η ∈ Ioo (0 : ℝ) 1 →
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        φ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ≤
      (Icc (η₀ - ρ / 2) (η₀ + ρ / 2)).indicator (fun _ ↦ kval / 4) η := by
    intro η hη
    have hproj : ((Set.projIcc (0 : ℝ) 1 zero_le_one η : unitInterval) : ℝ) = η := by
      simp [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hη)]
    by_cases hnear : |η - η₀| < ρ
    · have hdist : dist (Set.projIcc (0 : ℝ) 1 zero_le_one η) η₀' < r := by
        rw [Subtype.dist_eq, Real.dist_eq, hproj]; exact hnear.trans hρ_r
      have hker_le : dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ≤ kval / 2 := by
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hr_prop hdist)).2]
      by_cases hhalf : η ∈ Icc (η₀ - ρ / 2) (η₀ + ρ / 2)
      · rw [indicator_of_mem hhalf]
        have habs : |η - η₀| ≤ ρ / 2 :=
          abs_le.mpr ⟨by linarith [hhalf.1], by linarith [hhalf.2]⟩
        have hdiv : |η - η₀| / ρ ≤ 1 / 2 := (div_le_iff₀ hρ0).mpr (by linarith)
        have hφ_ge : 1 / 2 ≤ φ (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by
          refine le_max_of_le_right ?_; rw [hproj]; linarith
        exact ((mul_le_mul_of_nonneg_right hker_le (hφ_nn _)).trans
          (mul_le_mul_of_nonpos_left hφ_ge (by linarith))).trans_eq (by ring)
      · rw [indicator_of_notMem hhalf]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hφ_nn _)
    · have hφ0 : φ (Set.projIcc (0 : ℝ) 1 zero_le_one η) = 0 := by
        refine max_eq_left ?_; rw [hproj]; linarith [(one_le_div hρ0).mpr (le_of_not_gt hnear)]
      rw [hφ0, mul_zero, indicator_of_notMem fun hm ↦
        hnear (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
  have hint_lhs := integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel t ξ y * φ y)
    (((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)).mul
      hφ_cont)
  have hsub_icc : Icc (η₀ - ρ / 2) (η₀ + ρ / 2) ⊆ Ioo (0 : ℝ) 1 := fun η hη ↦
    ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hint_rhs : IntegrableOn
      ((Icc (η₀ - ρ / 2) (η₀ + ρ / 2)).indicator (fun _ ↦ kval / 4)) (Ioo (0 : ℝ) 1) :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hle_pt
  have hind_eq : ∫ η in Ioo (0 : ℝ) 1,
      (Icc (η₀ - ρ / 2) (η₀ + ρ / 2)).indicator (fun _ ↦ kval / 4) η = (kval / 4) * ρ := by
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  nlinarith [mul_neg_of_neg_of_pos (show kval / 4 < 0 by linarith) hρ0]

/-- Nonnegativity of the 1D Dirichlet heat kernel `dirichletHeatKernel t ξ η ≥ 0` for `t > 0`. -/
theorem dirichletHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    0 ≤ dirichletHeatKernel t ξ η := by
  have ha_prop : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 3) ∧
      3 * ((1 : ℝ) / ((n : ℝ) + 3)) ≤ 1 := fun n ↦
    ⟨by positivity, by rw [mul_one_div, div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
                       linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let seq : ℕ → unitInterval := fun n ↦
    ⟨(1 - 2 * (1 / ((n : ℝ) + 3))) * (η : ℝ) + 1 / ((n : ℝ) + 3), by
      have := (ha_prop n).1; have := (ha_prop n).2
      constructor <;> nlinarith [η.2.1, η.2.2]⟩
  have hseq_mem : ∀ n : ℕ, (seq n : ℝ) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have := (ha_prop n).1; have := (ha_prop n).2; exact ⟨by nlinarith [η.2.1], by nlinarith [η.2.2]⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 η) := by
    rw [tendsto_subtype_rng]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, div_eq_mul_inv] using
      (((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hinv.const_mul 1))).mul
        tendsto_const_nhds).add (hinv.const_mul 1) :
        Tendsto (fun n : ℕ ↦ (1 - 2 * (1 * ((n : ℝ) + 3)⁻¹)) * (η : ℝ) + 1 * ((n : ℝ) + 3)⁻¹)
          atTop (𝓝 ((1 - 2 * (1 * 0)) * (η : ℝ) + 1 * 0)))
  have hcont : Continuous fun y : unitInterval ↦ dirichletHeatKernel t ξ y :=
    (continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq_tendsto)
    (Filter.Eventually.of_forall fun n ↦ dirichletHeatKernel_nonneg_of_mem_Ioo ht ξ (hseq_mem n))

end ParabolicMaxPrinciplePositivity

/-! ### 3. Non-Degenerate Strict Positivity Witness -/

section Witness

private theorem witness_dirichletHeatKernel_pos :
    0 < dirichletHeatKernel 1 ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let ξ₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  rw [dirichletHeatKernel_def]
  have hs := summable_dirichletHeatKernel_series zero_lt_one ξ₀ ξ₀
  have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-dirichletEigenvalue k * 1) *
      dirichletSineMode k ξ₀ * dirichletSineMode k ξ₀ := fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  have hsin : dirichletSineMode 0 ξ₀ = Real.sqrt 2 := by
    rw [dirichletSineMode_apply, show ((↑(0 : ℕ) : ℝ) + 1) * Real.pi * (ξ₀ : ℝ) = Real.pi / 2 by
      simp [ξ₀]; ring, Real.sin_pi_div_two, mul_one]
  have hterm0 : 0 < Real.exp (-dirichletEigenvalue 0 * 1) *
      dirichletSineMode 0 ξ₀ * dirichletSineMode 0 ξ₀ := by
    rw [hsin, mul_assoc, Real.mul_self_sqrt zero_le_two]; exact mul_pos (Real.exp_pos _) two_pos
  exact hterm0.trans_le (hs.le_tsum 0 fun k _ ↦ hnn k)

end Witness

end PaperLib.ProbabilityTheory
