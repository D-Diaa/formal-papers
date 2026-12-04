module

public import PaperLib.Analysis.Sobolev.CircleBessel.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.Rotation
public import Mathlib.Analysis.Analytic.Constructions

import Mathlib.Analysis.Analytic.CPolynomial
import TauCeti.Analysis.Fourier.Monomial

/-!
# Spectral Calculus, Isometric Helmholtz Resolvent, Algebra Structure, and Multipliers

For a period `T > 0`, this module develops the differential, elliptic, algebraic, multiplier, and
translation calculus on the complex and real Bessel-potential Sobolev scales
`PaperLib.AddCircle.BesselSobolev T s` and `PaperLib.AddCircle.RealBesselSobolev T s`:

1. **Spatial derivative (`derivative`)**: for `s + 1 ≤ t`, boundedness with norm `≤ 1`, modewise
   formula `(2 * π * I * n / T) * u.coeff n`, classical `HasDerivAt` agreement on supercritical
   continuous representatives, and the exact Pythagorean `H¹` Dirichlet energy identity
   `‖u‖_{H¹}² = ‖u‖_{H⁰}² + ‖∂_x u‖_{H⁰}²`.
2. **Isometric periodic Helmholtz resolvent (`helmholtzResolventₗᵢ`)**: for every `s : ℝ`,
   `(1 - ∂_x²)⁻¹` is a surjective linear isometry `H^s ≃ₗᵢ H^{s + 2}` whose inverse is
   `1 - ∂_x² = inclusion - ∂_x ∘ ∂_x`, together with `H⁻¹`–`H¹` variational duality and classical
   `u - u'' = g` solvability for `s > 1 / 2`.
3. **Banach-algebra product and polynomial analyticity (`s > 1 / 2`)**: commutative unital ring
   and algebra structures on `BesselSobolev T s` and `RealBesselSobolev T s`, submultiplicative
   norm bounds, pointwise agreement on `toContinuousMap`, entire analyticity (`AnalyticOnNhd` on
   `Set.univ`) and smoothness (`ContDiff ℝ ∞`) of polynomial maps, and the Leibniz rule.
4. **Smooth multipliers (`mulSmooth`, `mulSmoothEquiv`)**: boundedness across all `s : ℝ`,
   composition law, and continuous linear invertibility for nowhere-vanishing smooth symbols.
5. **Circle translations (`translateₗᵢ`)**: isometric group action of `AddCircle T` commuting with
   `derivative` and `helmholtzResolventₗᵢ`, with strong continuity of orbit maps and `H¹ → H⁰`
   orbit differentiability.

## Main declarations

* `PaperLib.AddCircle.BesselSobolev.derivative`,
  `PaperLib.AddCircle.RealBesselSobolev.derivative`,
  `PaperLib.AddCircle.RealBesselSobolev.norm_sq_one_eq`: spatial derivative and exact `H¹` energy
  identity.
* `PaperLib.AddCircle.BesselSobolev.helmholtzResolventₗᵢ`,
  `PaperLib.AddCircle.RealBesselSobolev.helmholtzResolventₗᵢ`,
  `PaperLib.AddCircle.RealBesselSobolev.inner_helmholtzResolvent_one_eq_tsum`,
  `PaperLib.AddCircle.RealBesselSobolev.helmholtzResolvent_unique_weak_solution`: isometric
  `(1 - ∂_x²)⁻¹` and variational duality.
* `PaperLib.AddCircle.BesselSobolev.mulCLM`, `PaperLib.AddCircle.RealBesselSobolev.mulCLM`,
  `PaperLib.AddCircle.RealBesselSobolev.analyticOnNhd_polynomial`,
  `PaperLib.AddCircle.RealBesselSobolev.derivative_mul`: Sobolev algebra structure, polynomial
  analyticity, and Leibniz rule.
* `PaperLib.AddCircle.BesselSobolev.mulSmooth`,
  `PaperLib.AddCircle.BesselSobolev.mulSmoothEquiv`,
  `PaperLib.AddCircle.RealBesselSobolev.mulSmooth`,
  `PaperLib.AddCircle.RealBesselSobolev.mulSmoothEquiv`: smooth multipliers and invertibility on
  all `H^s` (`s : ℝ`).
* `PaperLib.AddCircle.BesselSobolev.translateₗᵢ`,
  `PaperLib.AddCircle.RealBesselSobolev.translateₗᵢ`,
  `PaperLib.AddCircle.RealBesselSobolev.continuous_translate`,
  `PaperLib.AddCircle.RealBesselSobolev.hasDerivAt_translate`: isometric strongly continuous
  translations.
-/

public section

noncomputable section

open AddCircle MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Real ContDiff

namespace PaperLib.AddCircle

/-! ### Ehrling's inequality on Bessel-Sobolev scales -/

namespace BesselSobolev

variable {T : ℝ} [hT : Fact (0 < T)] {r s t : ℝ}

/-- **Ehrling's inequality** on `BesselSobolev`: if `r ≤ t < s` and `ε > 0`, there exists `C ≥ 0`
such that `‖inclusion u‖_{H^t} ≤ ε * ‖u‖_{H^s} + C * ‖inclusion u‖_{H^r}` for all `u`. -/
theorem exists_norm_inclusion_le_add (hrt : r ≤ t) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BesselSobolev T s,
      ‖inclusion hts.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion (hrt.trans hts.le) u‖ := by
  have hfreq_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
  obtain ⟨N, hN⟩ := exists_nat_gt ((ε ^ (-2 / (s - t))) / (2 * Real.pi / T))
  set C := (1 + besselFreq T N ^ 2) ^ ((t - r) / 2)
  refine ⟨C, Real.rpow_nonneg (one_add_besselFreq_sq_pos T N).le _, fun u ↦ ?_⟩
  have hterm (n : ℤ) :
      (besselWeight T t n * ‖u.coeff n‖) ^ 2 ≤
        ε ^ 2 * (besselWeight T s n * ‖u.coeff n‖) ^ 2 +
          C ^ 2 * (besselWeight T r n * ‖u.coeff n‖) ^ 2 := by
    by_cases hn : (N : ℝ) ≤ |(n : ℝ)|
    · have hN_pos : (2 * Real.pi / T) * |(n : ℝ)| > ε ^ (-2 / (s - t)) := by
        calc (2 * Real.pi / T) * |(n : ℝ)|
            ≥ (2 * Real.pi / T) * (N : ℝ) := mul_le_mul_of_nonneg_left hn hfreq_pos.le
          _ > (2 * Real.pi / T) * ((ε ^ (-2 / (s - t))) / (2 * Real.pi / T)) :=
              mul_lt_mul_of_pos_left hN hfreq_pos
          _ = ε ^ (-2 / (s - t)) := mul_div_cancel₀ _ hfreq_pos.ne'
      have h1 : 1 + besselFreq T n ^ 2 ≥ ε ^ (-4 / (s - t)) := by
        have hsq : besselFreq T n ^ 2 = ((2 * Real.pi / T) * |(n : ℝ)|) ^ 2 := by
          rw [mul_pow, sq_abs, besselFreq_def]; ring
        have hp : (ε ^ (-2 / (s - t))) ^ 2 = ε ^ (-4 / (s - t)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
        have hle := pow_le_pow_left₀ (Real.rpow_nonneg hε.le _) hN_pos.le 2
        rw [hp, ← hsq] at hle
        linarith
      have hbf : besselFactor T t n ≤ ε * besselFactor T s n := by
        have hst : 0 < s - t := sub_pos.2 hts
        have hrp : (1 + besselFreq T n ^ 2) ^ ((t - s) / 2) ≤ ε := by
          have hneg : (t - s) / 2 < 0 := by linarith
          have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) h1 hneg.le
          rw [← Real.rpow_mul hε.le] at h2
          have hexp : -4 / (s - t) * ((t - s) / 2) = 2 := by field_simp [hst.ne']; ring
          rw [hexp, Real.rpow_two] at h2
          rcases le_or_gt 1 ε with hε1 | hε1
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_besselFreq_sq T n)
              hneg.le).trans hε1
          · exact h2.trans (by nlinarith)
        calc besselFactor T t n
            = (1 + besselFreq T n ^ 2) ^ ((t - s) / 2) * besselFactor T s n := by
              rw [← besselFactor_def, ← besselFactor_add, sub_add_cancel]
          _ ≤ ε * besselFactor T s n := mul_le_mul_of_nonneg_right hrp (besselFactor_nonneg T s n)
      have hw : besselWeight T t n * ‖u.coeff n‖ ≤ ε * (besselWeight T s n * ‖u.coeff n‖) := by
        calc besselWeight T t n * ‖u.coeff n‖
            = Real.sqrt T * besselFactor T t n * ‖u.coeff n‖ := by rw [besselWeight_def]
          _ ≤ Real.sqrt T * (ε * besselFactor T s n) * ‖u.coeff n‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbf (Real.sqrt_nonneg T)) (norm_nonneg _)
          _ = ε * (besselWeight T s n * ‖u.coeff n‖) := by rw [besselWeight_def]; ring
      have hsq : (besselWeight T t n * ‖u.coeff n‖) ^ 2 ≤
          ε ^ 2 * (besselWeight T s n * ‖u.coeff n‖) ^ 2 := by
        calc (besselWeight T t n * ‖u.coeff n‖) ^ 2
            ≤ (ε * (besselWeight T s n * ‖u.coeff n‖)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T t n) (norm_nonneg _)) hw 2
          _ = ε ^ 2 * (besselWeight T s n * ‖u.coeff n‖) ^ 2 := by ring
      exact le_trans hsq (le_add_of_nonneg_right (mul_nonneg (sq_nonneg C) (sq_nonneg _)))
    · push Not at hn
      have hfn : besselFreq T n ^ 2 ≤ besselFreq T N ^ 2 := by
        have hsqn : besselFreq T n ^ 2 = (2 * Real.pi / T) ^ 2 * |(n : ℝ)| ^ 2 := by
          rw [sq_abs, besselFreq_def]; ring
        have hsqN : besselFreq T N ^ 2 = (2 * Real.pi / T) ^ 2 * (N : ℝ) ^ 2 := by
          rw [besselFreq_def]; push_cast; ring
        rw [hsqn, hsqN]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hn.le 2) (sq_nonneg _)
      have hbf : besselFactor T t n ≤ C * besselFactor T r n := by
        have htr : 0 ≤ (t - r) / 2 := div_nonneg (sub_nonneg.2 hrt) zero_le_two
        have hrp : (1 + besselFreq T n ^ 2) ^ ((t - r) / 2) ≤ C :=
          Real.rpow_le_rpow (one_add_besselFreq_sq_pos T n).le (by linarith) htr
        calc besselFactor T t n
            = (1 + besselFreq T n ^ 2) ^ ((t - r) / 2) * besselFactor T r n := by
              rw [← besselFactor_def, ← besselFactor_add, sub_add_cancel]
          _ ≤ C * besselFactor T r n := mul_le_mul_of_nonneg_right hrp (besselFactor_nonneg T r n)
      have hw : besselWeight T t n * ‖u.coeff n‖ ≤ C * (besselWeight T r n * ‖u.coeff n‖) := by
        calc besselWeight T t n * ‖u.coeff n‖
            = Real.sqrt T * besselFactor T t n * ‖u.coeff n‖ := by rw [besselWeight_def]
          _ ≤ Real.sqrt T * (C * besselFactor T r n) * ‖u.coeff n‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbf (Real.sqrt_nonneg T)) (norm_nonneg _)
          _ = C * (besselWeight T r n * ‖u.coeff n‖) := by rw [besselWeight_def]; ring
      have hsq : (besselWeight T t n * ‖u.coeff n‖) ^ 2 ≤
          C ^ 2 * (besselWeight T r n * ‖u.coeff n‖) ^ 2 := by
        calc (besselWeight T t n * ‖u.coeff n‖) ^ 2
            ≤ (C * (besselWeight T r n * ‖u.coeff n‖)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T t n) (norm_nonneg _)) hw 2
          _ = C ^ 2 * (besselWeight T r n * ‖u.coeff n‖) ^ 2 := by ring
      exact le_trans hsq (le_add_of_nonneg_left (mul_nonneg (sq_nonneg ε) (sq_nonneg _)))
  have hsum : ‖inclusion hts.le u‖ ^ 2 ≤
      ε ^ 2 * ‖u‖ ^ 2 + C ^ 2 * ‖inclusion (hrt.trans hts.le) u‖ ^ 2 := by
    have hs1 : HasSum (fun n ↦ (besselWeight T t n * ‖(inclusion hts.le u).coeff n‖) ^ 2)
        (‖inclusion hts.le u‖ ^ 2) := hasSum_sq_besselWeight_mul_norm_coeff _
    have hs2 : HasSum (fun n ↦ ε ^ 2 * (besselWeight T s n * ‖u.coeff n‖) ^ 2 +
        C ^ 2 * (besselWeight T r n * ‖(inclusion (hrt.trans hts.le) u).coeff n‖) ^ 2)
        (ε ^ 2 * ‖u‖ ^ 2 + C ^ 2 * ‖inclusion (hrt.trans hts.le) u‖ ^ 2) :=
      ((hasSum_sq_besselWeight_mul_norm_coeff u).mul_left (ε ^ 2)).add
        ((hasSum_sq_besselWeight_mul_norm_coeff (inclusion (hrt.trans hts.le) u)).mul_left (C ^ 2))
    exact hasSum_le (fun n ↦ by simpa only [coeff_inclusion] using hterm n) hs1 hs2
  have hC0 : 0 ≤ C := Real.rpow_nonneg (one_add_besselFreq_sq_pos T N).le _
  have hrhs : ε ^ 2 * ‖u‖ ^ 2 + C ^ 2 * ‖inclusion (hrt.trans hts.le) u‖ ^ 2 ≤
      (ε * ‖u‖ + C * ‖inclusion (hrt.trans hts.le) u‖) ^ 2 := by
    have hprod : 0 ≤ 2 * (ε * ‖u‖) * (C * ‖inclusion (hrt.trans hts.le) u‖) := by positivity
    linarith [add_sq (ε * ‖u‖) (C * ‖inclusion (hrt.trans hts.le) u‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hsum.trans hrhs)

/-! ### Spatial derivative and `H¹` Dirichlet energy on `BesselSobolev` -/

private theorem besselWeight_mul_deriv_le (h : s + 1 ≤ t) (u : BesselSobolev T t) (n : ℤ) :
    besselWeight T s n * ‖(Complex.I * (besselFreq T n : ℂ)) * u.coeff n‖ ≤
      1 * (besselWeight T t n * ‖u.coeff n‖) := by
  rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hfreq : |besselFreq T n| ≤ besselFactor T 1 n := by
    rw [besselFactor_def]
    have hle : |besselFreq T n| ^ 2 ≤ 1 + besselFreq T n ^ 2 := by rw [sq_abs]; linarith
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)] at hpow
    exact hpow
  calc besselWeight T s n * (|besselFreq T n| * ‖u.coeff n‖)
      ≤ besselWeight T s n * (besselFactor T 1 n * ‖u.coeff n‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfreq (norm_nonneg _)) (besselWeight_nonneg T s n)
    _ = besselWeight T (s + 1) n * ‖u.coeff n‖ := by
        rw [besselWeight_def, besselWeight_def, besselFactor_add]; ring
    _ ≤ besselWeight T t n * ‖u.coeff n‖ :=
        mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T h n) (norm_nonneg _)

/-- Spatial derivative `∂_x : BesselSobolev T t →L[ℂ] BesselSobolev T s` (`s + 1 ≤ t`), multiplying
the `n`-th Fourier coefficient by `i * besselFreq T n = 2π i n / T`. -/
def derivative (h : s + 1 ≤ t) : BesselSobolev T t →L[ℂ] BesselSobolev T s :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ (Complex.I * (besselFreq T n : ℂ)) * u.coeff n,
        memℓp_of_forall_le (besselWeight_mul_deriv_le h u)⟩
      map_add' u v := BesselSobolev.ext <| funext fun n ↦ mul_add _ _ _
      map_smul' c u := BesselSobolev.ext <| funext fun n ↦ by simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (besselWeight_mul_deriv_le h u)

@[simp, grind =] theorem coeff_derivative (h : s + 1 ≤ t) (u : BesselSobolev T t) (n : ℤ) :
    (derivative h u).coeff n = (Complex.I * (besselFreq T n : ℂ)) * u.coeff n := by rfl

theorem coeff_derivative_eq_two_pi_I (h : s + 1 ≤ t) (u : BesselSobolev T t) (n : ℤ) :
    (derivative h u).coeff n = (2 * Real.pi * Complex.I * n / T : ℂ) * u.coeff n := by
  rw [coeff_derivative, besselFreq_def]; push_cast; ring

theorem norm_derivative_le (h : s + 1 ≤ t) (u : BesselSobolev T t) : ‖derivative h u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le zero_le_one (fun n ↦ by
    simpa [coeff_derivative] using besselWeight_mul_deriv_le h u n)

theorem toCircleSobolevCLE_derivative (h : s + 1 ≤ t) (u : BesselSobolev T t) :
    toCircleSobolevCLE T s (derivative h u) =
      TauCeti.CircleSobolev.derivative T h (toCircleSobolevCLE T t u) :=
  TauCeti.CircleSobolev.ext <| funext fun n ↦ by
    rw [coeff_toCircleSobolevCLE, TauCeti.CircleSobolev.coeff_derivative,
      coeff_toCircleSobolevCLE, coeff_derivative_eq_two_pi_I, smul_eq_mul]

@[simp] theorem derivative_single (h : s + 1 ≤ t) (n : ℤ) (c : ℂ) :
    derivative h (single (T := T) (s := t) n c) =
      single (T := T) (s := s) n ((Complex.I * (besselFreq T n : ℂ)) * c) :=
  BesselSobolev.ext <| funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm <;> simp [*]

@[simp] theorem derivative_inclusion {u_ord : ℝ} (h : s + 1 ≤ t) (htu : t ≤ u_ord)
    (u : BesselSobolev T u_ord) :
    derivative h (inclusion htu u) = derivative (h.trans htu) u :=
  BesselSobolev.ext <| funext fun _ ↦ by simp

@[simp] theorem inclusion_derivative (hrs : r ≤ s) (h : s + 1 ≤ t) (u : BesselSobolev T t) :
    inclusion hrs (derivative h u) = derivative (by linarith) u :=
  BesselSobolev.ext <| funext fun _ ↦ by simp

theorem conjStarₗᵢ_derivative (h : s + 1 ≤ t) (u : BesselSobolev T t) :
    conjStarₗᵢ (derivative h u) = derivative h (conjStarₗᵢ u) :=
  BesselSobolev.ext <| funext fun n ↦ by
    simp [coeff_derivative]

/-- Exact `H¹` inner-product decomposition:
`⟪u, v⟫_{H¹} = ⟪u, v⟫_{H⁰} + ⟪∂_x u, ∂_x v⟫_{H⁰}`. -/
theorem inner_one_eq (u v : BesselSobolev T 1) :
    inner ℂ u v =
      inner ℂ (inclusion zero_le_one u) (inclusion zero_le_one v) +
        inner ℂ (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) u)
          (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) v) := by
  have h0 := hasSum_inner (inclusion zero_le_one u) (inclusion zero_le_one v)
  have h1 := hasSum_inner (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) u)
    (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) v)
  refine (hasSum_inner u v).unique ((h0.add h1).congr_fun fun n ↦ ?_)
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, coeff_inclusion, coeff_derivative,
    star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  have hneg : (-Complex.I * (besselFreq T n : ℂ) * conj (u.coeff n)) *
      (Complex.I * (besselFreq T n : ℂ) * v.coeff n) =
      (besselFreq T n : ℂ) ^ 2 * (conj (u.coeff n) * v.coeff n) := by
    calc (-Complex.I * (besselFreq T n : ℂ) * conj (u.coeff n)) *
          (Complex.I * (besselFreq T n : ℂ) * v.coeff n)
        = -(Complex.I * Complex.I) * (besselFreq T n : ℂ) ^ 2 *
            (conj (u.coeff n) * v.coeff n) := by ring
      _ = (besselFreq T n : ℂ) ^ 2 * (conj (u.coeff n) * v.coeff n) := by
            rw [Complex.I_mul_I]; ring
  rw [mul_assoc (T : ℂ), hneg]
  ring

/-- Exact Pythagorean `H¹` Dirichlet energy identity:
`‖u‖_{H¹}² = ‖u‖_{H⁰}² + ‖∂_x u‖_{H⁰}²`. -/
theorem norm_sq_one_eq (u : BesselSobolev T 1) :
    ‖u‖ ^ 2 =
      ‖inclusion zero_le_one u‖ ^ 2 +
        ‖derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_one_eq u u)
  simpa only [Complex.add_re, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex] using h

/-- For `s > 1 / 2` and `s + 1 ≤ t`, the continuous representative of `u : BesselSobolev T t` is
classically differentiable on `ℝ` with derivative given by `derivative h u`. -/
theorem hasDerivAt_toContinuousMap (hs : 1 / 2 < s) (h : s + 1 ≤ t) (u : BesselSobolev T t)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toContinuousMap (by linarith : 1 / 2 < t) u y)
      (toContinuousMap hs (derivative h u) x) x := by
  simpa [toContinuousMap_def, toCircleSobolevCLE_derivative] using
    TauCeti.CircleSobolev.hasDerivAt_toContinuousMap T hs h (toCircleSobolevCLE T t u) x

/-! ### Isometric periodic Helmholtz resolvent `(1 - ∂_x²)⁻¹` -/

omit hT in
private theorem besselWeight_add_two_mul_inv (s : ℝ) (n : ℤ) :
    besselWeight T (s + 2) n * (1 + besselFreq T n ^ 2)⁻¹ = besselWeight T s n := by
  rw [besselWeight_def, besselWeight_def, besselFactor_add,
    show besselFactor T 2 n = 1 + besselFreq T n ^ 2 by
      rw [besselFactor_def, div_self two_ne_zero, Real.rpow_one]]
  field_simp [(one_add_besselFreq_sq_pos T n).ne']

omit hT in
private theorem besselWeight_mul_one_add_sq (s : ℝ) (n : ℤ) :
    besselWeight T s n * (1 + besselFreq T n ^ 2) = besselWeight T (s + 2) n := by
  rw [← besselWeight_add_two_mul_inv (T := T) s n, mul_assoc,
    inv_mul_cancel₀ (one_add_besselFreq_sq_pos T n).ne', mul_one]

private def helmholtzResolventFun (g : BesselSobolev T s) : BesselSobolev T (s + 2) where
  coeff n := ((1 + besselFreq T n ^ 2)⁻¹ : ℝ) * g.coeff n
  memℓp_besselWeight := by
    refine memℓp_of_forall_le (u := g) (C := 1) fun n ↦ ?_
    rw [one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (one_add_besselFreq_sq_pos T n).le), ← mul_assoc,
      besselWeight_add_two_mul_inv]

private def helmholtzOperatorFun (u : BesselSobolev T (s + 2)) : BesselSobolev T s where
  coeff n := (1 + besselFreq T n ^ 2 : ℝ) * u.coeff n
  memℓp_besselWeight := by
    refine memℓp_of_forall_le (u := u) (C := 1) fun n ↦ ?_
    rw [one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_add_besselFreq_sq_pos T n).le, ← mul_assoc,
      besselWeight_mul_one_add_sq]

/-- The periodic Helmholtz resolvent
`(1 - ∂_x²)⁻¹ : BesselSobolev T s ≃ₗᵢ[ℂ] BesselSobolev T (s + 2)` dividing the `n`-th Fourier
coefficient by `1 + besselFreq T n ^ 2`, which is an exact linear isometry across all `s : ℝ`. -/
def helmholtzResolventₗᵢ : BesselSobolev T s ≃ₗᵢ[ℂ] BesselSobolev T (s + 2) :=
  LinearIsometryEquiv.ofBounds
    { toFun := helmholtzResolventFun
      invFun := helmholtzOperatorFun
      map_add' g₁ g₂ := BesselSobolev.ext <| funext fun n ↦ mul_add _ _ _
      map_smul' c g := BesselSobolev.ext <| funext fun n ↦ by
        simp [helmholtzResolventFun, mul_left_comm]
      left_inv g := BesselSobolev.ext <| funext fun n ↦ by
        have hpos : ((1 + besselFreq T n ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (one_add_besselFreq_sq_pos T n).ne'
        change ((1 + besselFreq T n ^ 2 : ℝ) : ℂ) *
            ((((1 + besselFreq T n ^ 2)⁻¹ : ℝ) : ℂ) * g.coeff n) = g.coeff n
        rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      right_inv u := BesselSobolev.ext <| funext fun n ↦ by
        have hpos : ((1 + besselFreq T n ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (one_add_besselFreq_sq_pos T n).ne'
        change ((((1 + besselFreq T n ^ 2)⁻¹ : ℝ) : ℂ) *
            (((1 + besselFreq T n ^ 2 : ℝ) : ℂ) * u.coeff n)) = u.coeff n
        rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul] }
    (fun g ↦ by
      simpa using norm_le_of_forall_le zero_le_one fun n ↦ by
        rw [one_mul]
        change besselWeight T (s + 2) n * ‖(((1 + besselFreq T n ^ 2)⁻¹ : ℝ) : ℂ) * g.coeff n‖ ≤
          besselWeight T s n * ‖g.coeff n‖
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.2 (one_add_besselFreq_sq_pos T n).le), ← mul_assoc,
          besselWeight_add_two_mul_inv])
    (fun u ↦ by
      simpa using norm_le_of_forall_le zero_le_one fun n ↦ by
        rw [one_mul]
        change besselWeight T s n * ‖((1 + besselFreq T n ^ 2 : ℝ) : ℂ) * u.coeff n‖ ≤
          besselWeight T (s + 2) n * ‖u.coeff n‖
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (one_add_besselFreq_sq_pos T n).le, ← mul_assoc,
          besselWeight_mul_one_add_sq])

@[simp, grind =] theorem coeff_helmholtzResolventₗᵢ (g : BesselSobolev T s) (n : ℤ) :
    (helmholtzResolventₗᵢ g).coeff n = ((1 + besselFreq T n ^ 2)⁻¹ : ℝ) * g.coeff n := by rfl

@[simp, grind =] theorem coeff_helmholtzResolventₗᵢ_symm (u : BesselSobolev T (s + 2)) (n : ℤ) :
    (helmholtzResolventₗᵢ.symm u).coeff n = (1 + besselFreq T n ^ 2 : ℝ) * u.coeff n := by rfl

/-- The differential operator `1 - ∂_x² : H^{s + 2} → H^s` equals `helmholtzResolventₗᵢ.symm`. -/
theorem helmholtzResolventₗᵢ_symm_eq_sub_derivative_sq (u : BesselSobolev T (s + 2)) :
    helmholtzResolventₗᵢ.symm u =
      inclusion (by linarith : s ≤ s + 2) u -
        derivative (le_refl (s + 1)) (derivative (by linarith : (s + 1) + 1 ≤ s + 2) u) := by
  ext n
  simp only [coeff_helmholtzResolventₗᵢ_symm, coeff_sub, Pi.sub_apply, coeff_inclusion,
    coeff_derivative]
  push_cast
  calc (1 + (besselFreq T n : ℂ) ^ 2) * u.coeff n
      = u.coeff n - -(besselFreq T n : ℂ) ^ 2 * u.coeff n := by ring
    _ = u.coeff n - Complex.I * (besselFreq T n : ℂ) *
          (Complex.I * (besselFreq T n : ℂ) * u.coeff n) := by
        rw [show Complex.I * (besselFreq T n : ℂ) *
            (Complex.I * (besselFreq T n : ℂ) * u.coeff n) =
          (Complex.I * Complex.I) * (besselFreq T n : ℂ) ^ 2 * u.coeff n by ring,
          Complex.I_mul_I]
        ring

theorem conjStarₗᵢ_helmholtzResolventₗᵢ (g : BesselSobolev T s) :
    conjStarₗᵢ (helmholtzResolventₗᵢ g) = helmholtzResolventₗᵢ (conjStarₗᵢ g) :=
  BesselSobolev.ext <| funext fun n ↦ by simp [coeff_helmholtzResolventₗᵢ]

@[simp] theorem inclusion_helmholtzResolventₗᵢ (h : t ≤ s) (g : BesselSobolev T s) :
    inclusion (by linarith : t + 2 ≤ s + 2) (helmholtzResolventₗᵢ g) =
      helmholtzResolventₗᵢ (inclusion h g) :=
  BesselSobolev.ext <| funext fun _ ↦ by simp

/-- Riesz variational duality identity: for `g ∈ H⁻¹` and `v ∈ H¹`, `helmholtzResolventₗᵢ g ∈ H¹`
satisfies `⟪(1 - ∂_x²)⁻¹ g, v⟫_{H¹} = ∑' n, T * conj(g_n) * v_n` with absolute convergence. -/
theorem hasSum_inner_helmholtzResolvent_neg_one (g : BesselSobolev T (-1)) (v : BesselSobolev T 1) :
    HasSum (fun n ↦ (T : ℂ) * (star (g.coeff n) * v.coeff n))
      (inner ℂ (helmholtzResolventₗᵢ (s := -1) g)
        (inclusion (by norm_num : (-1 : ℝ) + 2 ≤ 1) v)) := by
  refine (hasSum_inner (helmholtzResolventₗᵢ (s := -1) g)
    (inclusion (by norm_num : (-1 : ℝ) + 2 ≤ 1) v)).congr_fun fun n ↦ ?_
  have h12 : (-1 : ℝ) + 2 = 1 := by norm_num
  have hpos : (1 + (besselFreq T n : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (one_add_besselFreq_sq_pos T n).ne'
  simp only [h12, Real.rpow_one, coeff_helmholtzResolventₗᵢ, coeff_inclusion, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp [hpos]

/-! ### Sobolev algebra structure (`s > 1 / 2`) on `BesselSobolev` -/

instance : One (BesselSobolev T s) := ⟨single 0 1⟩

theorem one_def : (1 : BesselSobolev T s) = single 0 1 := by rfl

@[simp, grind =] theorem coeff_one (n : ℤ) :
    (1 : BesselSobolev T s).coeff n = Pi.single (M := fun _ : ℤ ↦ ℂ) 0 1 n := by
  change (single (T := T) (s := s) 0 (1 : ℂ)).coeff n = _
  simp

@[simp] theorem norm_one : ‖(1 : BesselSobolev T s)‖ = Real.sqrt T := by
  rw [one_def, norm_single, besselWeight_zero_right]
  simp

@[simp] theorem toCircleSobolevCLE_one :
    toCircleSobolevCLE T s (1 : BesselSobolev T s) = 1 :=
  TauCeti.CircleSobolev.ext <| funext fun n ↦ by simp [TauCeti.CircleSobolev.one_def]

/-- Continuous bilinear multiplication map on `BesselSobolev T s` (`s > 1 / 2`) transported from
discrete Fourier convolution on `TauCeti.CircleSobolev s ℂ`. -/
def mulCLM (hs' : 1 / 2 < s) :
    BesselSobolev T s →L[ℂ] BesselSobolev T s →L[ℂ] BesselSobolev T s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ (toCircleSobolevCLE T s).symm
        (TauCeti.CircleSobolev.convolution hs' (ContinuousLinearMap.mul ℂ ℂ)
          (toCircleSobolevCLE T s u) (toCircleSobolevCLE T s v)))
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul]))
    (‖(toCircleSobolevCLE T s).symm.toContinuousLinearMap‖ *
      ‖TauCeti.CircleSobolev.convolution hs' (ContinuousLinearMap.mul ℂ ℂ)‖ *
      ‖(toCircleSobolevCLE T s).toContinuousLinearMap‖ *
      ‖(toCircleSobolevCLE T s).toContinuousLinearMap‖)
    (fun u v ↦ by
      set L := TauCeti.CircleSobolev.convolution hs' (ContinuousLinearMap.mul ℂ ℂ)
      set e := (toCircleSobolevCLE T s).toContinuousLinearMap
      set f := (toCircleSobolevCLE T s).symm.toContinuousLinearMap
      calc ‖f (L (e u) (e v))‖
          ≤ ‖f‖ * ‖L (e u) (e v)‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖L‖ * ‖e u‖ * ‖e v‖) := by gcongr; exact L.le_opNorm₂ (e u) (e v)
        _ ≤ ‖f‖ * (‖L‖ * (‖e‖ * ‖u‖) * (‖e‖ * ‖v‖)) := by
            gcongr
            · exact e.le_opNorm u
            · exact e.le_opNorm v
        _ = (‖f‖ * ‖L‖ * ‖e‖ * ‖e‖) * ‖u‖ * ‖v‖ := by ring)

@[simp] theorem toContinuousMap_one (hs : 1 / 2 < s) :
    toContinuousMap hs (1 : BesselSobolev T s) = 1 := by
  let _ : Fact (1 / 2 < s) := ⟨hs⟩
  simp [toContinuousMap_def, toCircleSobolevCLE_one]

section
variable (T s) in
/-- Explicit Banach-algebra product constant on `BesselSobolev T s` (`s > 1 / 2`). -/
def algebraConst : ℝ :=
  if hs : 1 / 2 < s then max 1 ‖mulCLM (T := T) hs‖ else 1
end

theorem algebraConst_pos : 0 < algebraConst T s := by
  dsimp [algebraConst]
  split_ifs
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · exact zero_lt_one

section Algebra

section Instances
variable [hs : Fact (1 / 2 < s)]

instance : Mul (BesselSobolev T s) :=
  ⟨fun u v ↦ (toCircleSobolevCLE T s).symm (toCircleSobolevCLE T s u * toCircleSobolevCLE T s v)⟩

instance : Ring (BesselSobolev T s) where
  mul_assoc u v w := (toCircleSobolevCLE T s).injective <| by
    simp only [mul_def, (toCircleSobolevCLE T s).apply_symm_apply, mul_assoc]
  one_mul u := (toCircleSobolevCLE T s).injective <| by
    simp only [mul_def, (toCircleSobolevCLE T s).apply_symm_apply, toCircleSobolevCLE_one, one_mul]
  mul_one u := (toCircleSobolevCLE T s).injective <| by
    simp only [mul_def, (toCircleSobolevCLE T s).apply_symm_apply, toCircleSobolevCLE_one, mul_one]
  left_distrib u v w := (toCircleSobolevCLE T s).injective <| by
    simp only [mul_def, (toCircleSobolevCLE T s).apply_symm_apply, map_add, left_distrib]
  right_distrib u v w := (toCircleSobolevCLE T s).injective <| by
    simp only [mul_def, (toCircleSobolevCLE T s).apply_symm_apply, map_add, right_distrib]
  zero_mul u := (toCircleSobolevCLE T s).injective <| by simp only [mul_def, map_zero, zero_mul]
  mul_zero u := (toCircleSobolevCLE T s).injective <| by simp only [mul_def, map_zero, mul_zero]
  __ := (inferInstance : AddCommGroup (BesselSobolev T s))
where
  mul_def (u v : BesselSobolev T s) :
      u * v = (toCircleSobolevCLE T s).symm
        (toCircleSobolevCLE T s u * toCircleSobolevCLE T s v) := by rfl

instance : CommRing (BesselSobolev T s) where
  mul_comm u v := (toCircleSobolevCLE T s).injective <| by
    change toCircleSobolevCLE T s ((toCircleSobolevCLE T s).symm _) =
      toCircleSobolevCLE T s ((toCircleSobolevCLE T s).symm _)
    simp only [(toCircleSobolevCLE T s).apply_symm_apply, mul_comm]

end Instances

theorem mul_def (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    u * v = (toCircleSobolevCLE T s).symm (toCircleSobolevCLE T s u * toCircleSobolevCLE T s v) :=
  by rfl

@[simp] theorem toCircleSobolevCLE_mul (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    toCircleSobolevCLE T s (u * v) = toCircleSobolevCLE T s u * toCircleSobolevCLE T s v :=
  (toCircleSobolevCLE T s).apply_symm_apply _

@[simp, grind =] theorem coeff_mul (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] (n : ℤ) :
    (u * v).coeff n = ∑' m, u.coeff (n - m) * v.coeff m := by
  simp [mul_def]

@[simp] theorem mulCLM_apply (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    mulCLM hs.out u v = u * v :=
  BesselSobolev.ext <| funext fun n ↦ by
    simp [mulCLM, mul_def, TauCeti.CircleSobolev.mul_def]

@[simp] theorem toContinuousMap_mul (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    toContinuousMap hs.out (u * v) = toContinuousMap hs.out u * toContinuousMap hs.out v := by
  simp [toContinuousMap_def, toCircleSobolevCLE_mul]

section Instances2
variable [hs : Fact (1 / 2 < s)]

instance : Algebra ℂ (BesselSobolev T s) :=
  Algebra.ofModule
    (fun c u v ↦ BesselSobolev.ext <| funext fun n ↦ by
      simp [coeff_mul, coeff_smul, mul_assoc, tsum_mul_left])
    (fun c u v ↦ BesselSobolev.ext <| funext fun n ↦ by
      simp [coeff_mul, coeff_smul, mul_left_comm, tsum_mul_left])

instance : IsTopologicalRing (BesselSobolev T s) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul := by
    have heq : (fun p : BesselSobolev T s × BesselSobolev T s ↦ mulCLM hs.out p.1 p.2) =
        fun p ↦ p.1 * p.2 := funext fun p ↦ mulCLM_apply p.1 p.2
    rw [← heq]
    exact (mulCLM hs.out).continuous₂

end Instances2

theorem norm_mul_le_algebraConst (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    ‖u * v‖ ≤ algebraConst T s * ‖u‖ * ‖v‖ := by
  rw [← mulCLM_apply]
  have halg : ‖mulCLM (T := T) hs.out‖ ≤ algebraConst T s := by
    dsimp [algebraConst]
    split_ifs with h
    · exact le_max_right _ _
    · exact absurd hs.out h
  calc ‖mulCLM hs.out u v‖
      ≤ ‖mulCLM (T := T) hs.out‖ * ‖u‖ * ‖v‖ := (mulCLM hs.out).le_opNorm₂ u v
    _ ≤ algebraConst T s * ‖u‖ * ‖v‖ := by gcongr

theorem conjStarₗᵢ_mul (u v : BesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    conjStarₗᵢ (u * v) = conjStarₗᵢ u * conjStarₗᵢ v := by
  apply toContinuousMap_injective hs.out
  ext x
  have hconj (w : BesselSobolev T s) :
      toContinuousMap hs.out (conjStarₗᵢ w) x = star (toContinuousMap hs.out w x) := by
    have h1 := ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_toContinuousMap_apply hs.out w x)).star
    refine (hasSum_toContinuousMap_apply hs.out (conjStarₗᵢ w) x).unique (h1.congr_fun fun n ↦ ?_)
    have hf : star (fourier (-n) x) = fourier n x := by simp [RCLike.star_def]
    simp only [Function.comp_def, Equiv.neg_apply, star_mul', hf, coeff_conjStarₗᵢ]
  simp [toContinuousMap_mul, hconj]

end Algebra

/-- **Leibniz rule** on `BesselSobolev`: for `1 / 2 < r`, `1 / 2 < s`, and `r + 1 ≤ s`,
`∂_x(u * v) = (∂_x u) * v + u * (∂_x v)`. -/
theorem derivative_mul {r s : ℝ} (hrs : r + 1 ≤ s) (u v : BesselSobolev T s)
    [hr : Fact (1 / 2 < r)] [hs : Fact (1 / 2 < s)] :
    derivative hrs (u * v) =
      derivative hrs u * inclusion (by linarith : r ≤ s) v +
        inclusion (by linarith : r ≤ s) u * derivative hrs v := by
  apply toContinuousMap_injective hr.out
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hu := hasDerivAt_toContinuousMap hr.out hrs u y
  have hv := hasDerivAt_toContinuousMap hr.out hrs v y
  have huv := hasDerivAt_toContinuousMap hr.out hrs (u * v) y
  have hprod := hu.mul hv
  have hmul_eq : (fun z : ℝ ↦ (toContinuousMap hs.out (u * v) z : ℂ)) =
      (fun z : ℝ ↦ toContinuousMap hs.out u z) * (fun z : ℝ ↦ toContinuousMap hs.out v z) := by
    ext z; simp [toContinuousMap_mul]
  rw [hmul_eq] at huv
  have heq := huv.unique hprod
  have hinc (w : BesselSobolev T s) :
      toContinuousMap hr.out (inclusion (T := T) (by linarith : r ≤ s) w) (y : AddCircle T) =
        toContinuousMap hs.out w (y : AddCircle T) := by
    simp [toContinuousMap_apply]
  simpa [map_add, toContinuousMap_mul, hinc] using heq

/-! ### Smooth multipliers and circle translations on `BesselSobolev` -/

/-- Multiplication operator `M_a : BesselSobolev T s →L[ℂ] BesselSobolev T s` by a smooth function
`a : AddCircle T → ℂ` (`ContDiff ℝ ∞ fun x : ℝ ↦ a x`), bounded for every real order `s : ℝ`. -/
def mulSmooth (a : AddCircle T → ℂ) : BesselSobolev T s →L[ℂ] BesselSobolev T s :=
  (toCircleSobolevCLE T s).symm.toContinuousLinearMap.comp
    ((TauCeti.CircleSobolev.mulFourierSeries (fourierCoeff a)).comp
      (toCircleSobolevCLE T s).toContinuousLinearMap)

theorem coeff_mulSmooth {a : AddCircle T → ℂ} (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (u : BesselSobolev T s) (n : ℤ) :
    (mulSmooth a u).coeff n = ∑' m, fourierCoeff a m * u.coeff (n - m) := by
  have hsum := TauCeti.CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff ha |s|
  simpa [mulSmooth] using TauCeti.CircleSobolev.coeff_mulFourierSeries hsum
    (toCircleSobolevCLE T s u) n

theorem mulSmooth_comp {a b : AddCircle T → ℂ} (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (mulSmooth (T := T) (s := s) a).comp (mulSmooth b) = mulSmooth fun x ↦ a x * b x := by
  ext u : 1
  dsimp only [mulSmooth, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearMap.comp_apply,
    TauCeti.CircleSobolev.mulFourierSeries_fourierCoeff_comp ha hb]

@[simp] theorem mulSmooth_one :
    mulSmooth (T := T) (s := s) (fun _ : AddCircle T ↦ (1 : ℂ)) = ContinuousLinearMap.id ℂ _ := by
  ext u : 1
  simp [mulSmooth]

/-- Continuous linear automorphism of `BesselSobolev T s` induced by a smooth nowhere-vanishing
symbol `a : AddCircle T → ℂ`, with inverse `mulSmooth (fun x ↦ (a x)⁻¹)`. -/
def mulSmoothEquiv (a : AddCircle T → ℂ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) : BesselSobolev T s ≃L[ℂ] BesselSobolev T s :=
  (toCircleSobolevCLE T s).trans
    ((TauCeti.CircleSobolev.mulFourierSeriesEquiv a ha ha₀).trans (toCircleSobolevCLE T s).symm)

@[simp] theorem coe_mulSmoothEquiv (a : AddCircle T → ℂ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) :
    (mulSmoothEquiv (T := T) (s := s) a ha ha₀ : BesselSobolev T s →L[ℂ] BesselSobolev T s) =
      mulSmooth a := by
  ext u : 1
  simp [mulSmoothEquiv, mulSmooth]

@[simp] theorem coe_mulSmoothEquiv_symm (a : AddCircle T → ℂ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) :
    ((mulSmoothEquiv (T := T) (s := s) a ha ha₀).symm :
        BesselSobolev T s →L[ℂ] BesselSobolev T s) =
      mulSmooth fun x ↦ (a x)⁻¹ := by
  ext u : 1
  simp [mulSmoothEquiv, mulSmooth]

theorem toContinuousMap_mulSmooth (hs : 1 / 2 < s) {a : AddCircle T → ℂ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (u : BesselSobolev T s) (x : AddCircle T) :
    toContinuousMap hs (mulSmooth a u) x = a x * toContinuousMap hs u x := by
  simpa [toContinuousMap_def, mulSmooth] using
    TauCeti.CircleSobolev.toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff hs ha
      (toCircleSobolevCLE T s u) x

private def translateFun (θ : AddCircle T) (u : BesselSobolev T s) : BesselSobolev T s where
  coeff n := fourier n θ * u.coeff n
  memℓp_besselWeight :=
    memℓp_of_forall_le (C := 1) fun n ↦ by
      rw [one_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

/-- Circle translation `translateₗᵢ θ : BesselSobolev T s ≃ₗᵢ[ℂ] BesselSobolev T s` multiplying
the `n`-th Fourier coefficient by `fourier n θ = e^{2π i n θ / T}`. -/
def translateₗᵢ (θ : AddCircle T) : BesselSobolev T s ≃ₗᵢ[ℂ] BesselSobolev T s :=
  LinearIsometryEquiv.ofBounds
    { toFun := translateFun θ
      invFun := translateFun (-θ)
      map_add' u v := BesselSobolev.ext <| funext fun n ↦ mul_add _ _ _
      map_smul' c u := BesselSobolev.ext <| funext fun n ↦ by simp [translateFun, mul_left_comm]
      left_inv u := BesselSobolev.ext <| funext fun n ↦ by
        simp only [translateFun, ← mul_assoc, ← TauCeti.fourier_apply_add, neg_add_cancel]
        simp
      right_inv u := BesselSobolev.ext <| funext fun n ↦ by
        simp only [translateFun, ← mul_assoc, ← TauCeti.fourier_apply_add, add_neg_cancel]
        simp }
    (fun u ↦ by
      simpa using norm_le_of_forall_le zero_le_one fun n ↦ by
        change besselWeight T s n * ‖fourier n θ * u.coeff n‖ ≤
          1 * (besselWeight T s n * ‖u.coeff n‖)
        rw [one_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul])
    (fun u ↦ by
      simpa using norm_le_of_forall_le zero_le_one fun n ↦ by
        change besselWeight T s n * ‖fourier n (-θ) * u.coeff n‖ ≤
          1 * (besselWeight T s n * ‖u.coeff n‖)
        rw [one_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul])

@[simp, grind =] theorem coeff_translateₗᵢ (θ : AddCircle T) (u : BesselSobolev T s) (n : ℤ) :
    (translateₗᵢ θ u).coeff n = fourier n θ * u.coeff n := by rfl

@[simp] theorem translateₗᵢ_zero (u : BesselSobolev T s) :
    translateₗᵢ (0 : AddCircle T) u = u :=
  BesselSobolev.ext <| funext fun n ↦ by simp

theorem translateₗᵢ_add (θ₁ θ₂ : AddCircle T) (u : BesselSobolev T s) :
    translateₗᵢ (θ₁ + θ₂) u = translateₗᵢ θ₁ (translateₗᵢ θ₂ u) :=
  BesselSobolev.ext <| funext fun n ↦ by
    simp only [coeff_translateₗᵢ, ← mul_assoc]
    congr 1
    exact TauCeti.fourier_apply_add n θ₁ θ₂

theorem toCircleSobolevCLE_translateₗᵢ (θ : AddCircle T) (u : BesselSobolev T s) :
    toCircleSobolevCLE T s (translateₗᵢ θ u) =
      TauCeti.CircleSobolev.rotate θ (toCircleSobolevCLE T s u) :=
  TauCeti.CircleSobolev.ext <| funext fun n ↦ by simp

theorem conjStarₗᵢ_translateₗᵢ (θ : AddCircle T) (u : BesselSobolev T s) :
    conjStarₗᵢ (translateₗᵢ θ u) = translateₗᵢ θ (conjStarₗᵢ u) :=
  BesselSobolev.ext <| funext fun n ↦ by
    have hf : star (fourier (-n) θ) = fourier n θ := by simp [RCLike.star_def]
    simp [coeff_translateₗᵢ]

theorem derivative_translateₗᵢ (h : s + 1 ≤ t) (θ : AddCircle T) (u : BesselSobolev T t) :
    derivative h (translateₗᵢ θ u) = translateₗᵢ θ (derivative h u) :=
  BesselSobolev.ext <| funext fun n ↦ by simp [mul_left_comm]

theorem helmholtzResolventₗᵢ_translateₗᵢ (θ : AddCircle T) (g : BesselSobolev T s) :
    helmholtzResolventₗᵢ (translateₗᵢ θ g) = translateₗᵢ θ (helmholtzResolventₗᵢ g) :=
  BesselSobolev.ext <| funext fun n ↦ by simp [mul_left_comm]

/-- Joint continuity of the translation action `(θ, u) ↦ translateₗᵢ θ u` on `BesselSobolev T s`. -/
theorem continuous_translate :
    Continuous fun p : AddCircle T × BesselSobolev T s ↦ translateₗᵢ p.1 p.2 := by
  have heq : (fun p : AddCircle T × BesselSobolev T s ↦ translateₗᵢ p.1 p.2) =
      fun p ↦ (toCircleSobolevCLE T s).symm
        (TauCeti.CircleSobolev.rotate p.1 (toCircleSobolevCLE T s p.2)) :=
    funext fun p ↦ ((toCircleSobolevCLE T s).symm_apply_eq.2
      (toCircleSobolevCLE_translateₗᵢ p.1 p.2).symm).symm
  rw [heq]
  exact (toCircleSobolevCLE T s).symm.continuous.comp
    (TauCeti.CircleSobolev.continuous_rotate.comp
      (continuous_fst.prodMk ((toCircleSobolevCLE T s).continuous.comp continuous_snd)))

/-- Orbit differentiability of translations: for `s + 1 ≤ t` and `u ∈ BesselSobolev T t`, the orbit
map `θ ↦ inclusion (translateₗᵢ θ u)` is differentiable into `BesselSobolev T s` with derivative
`translateₗᵢ θ (derivative h u)`. -/
theorem hasDerivAt_translate (h : s + 1 ≤ t) (u : BesselSobolev T t) (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ inclusion (by linarith : s ≤ t) (translateₗᵢ (y : AddCircle T) u))
      (translateₗᵢ (θ : AddCircle T) (derivative h u)) θ := by
  have hc := TauCeti.CircleSobolev.hasDerivAt_rotate (T := T) h (toCircleSobolevCLE T t u) θ
  have hm := ((toCircleSobolevCLE T s).symm.toContinuousLinearMap.restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivAt θ hc
  convert hm using 1
  · ext y : 1
    apply (toCircleSobolevCLE T s).injective
    ext n; simp
  · apply (toCircleSobolevCLE T s).injective
    ext n
    simp only [coeff_toCircleSobolevCLE, coeff_translateₗᵢ, coeff_derivative,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      coeff_toCircleSobolevCLE_symm, TauCeti.CircleSobolev.coeff_rotate,
      TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul, besselFreq_def]
    push_cast; ring

end BesselSobolev

/-! ### Real Bessel-Sobolev Operators, Resolvent, Algebra, Multipliers, and Translations -/

namespace RealBesselSobolev

variable {T : ℝ} [hT : Fact (0 < T)] {r s t : ℝ}

/-- **Ehrling's inequality** on `RealBesselSobolev`: if `r ≤ t < s` and `ε > 0`, there exists
`C ≥ 0` such that `‖inclusion u‖_{H^t} ≤ ε * ‖u‖_{H^s} + C * ‖inclusion u‖_{H^r}`. -/
theorem exists_norm_inclusion_le_add (hrt : r ≤ t) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : RealBesselSobolev T s,
      ‖inclusion hts.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion (hrt.trans hts.le) u‖ := by
  obtain ⟨C, hC0, hC⟩ := BesselSobolev.exists_norm_inclusion_le_add (T := T) hrt hts hε
  exact ⟨C, hC0, fun u ↦ by simpa [← norm_toComplex] using hC u.toComplex⟩

/-- Spatial derivative `∂_x : RealBesselSobolev T t →L[ℝ] RealBesselSobolev T s` (`s + 1 ≤ t`). -/
def derivative (h : s + 1 ≤ t) : RealBesselSobolev T t →L[ℝ] RealBesselSobolev T s :=
  reCLM.comp
    (((BesselSobolev.derivative (T := T) h).restrictScalars ℝ).comp
      ofRealₗᵢ.toContinuousLinearMap)

@[simp, grind =] theorem toComplex_derivative (h : s + 1 ≤ t) (u : RealBesselSobolev T t) :
    (derivative h u).toComplex = BesselSobolev.derivative h u.toComplex := by
  have hfix : BesselSobolev.conjStarₗᵢ (BesselSobolev.derivative h u.toComplex) =
      BesselSobolev.derivative h u.toComplex := by
    rw [BesselSobolev.conjStarₗᵢ_derivative, conjStarₗᵢ_toComplex]
  rw [derivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap,
    ofRealₗᵢ_apply, toComplex_reCLM, hfix, ← two_smul ℝ (BesselSobolev.derivative h u.toComplex),
    smul_smul]
  norm_num

@[simp, grind =] theorem coeff_derivative (h : s + 1 ≤ t) (u : RealBesselSobolev T t) (n : ℤ) :
    (derivative h u).coeff n = (Complex.I * (besselFreq T n : ℂ)) * u.coeff n := by
  rw [coeff_def, toComplex_derivative, BesselSobolev.coeff_derivative, coeff_def]

theorem norm_derivative_le (h : s + 1 ≤ t) (u : RealBesselSobolev T t) :
    ‖derivative h u‖ ≤ ‖u‖ := by
  rw [← norm_toComplex, toComplex_derivative, ← norm_toComplex]
  exact BesselSobolev.norm_derivative_le h u.toComplex

/-- Exact `H¹` inner-product decomposition on `RealBesselSobolev`:
`⟪u, v⟫_{H¹} = ⟪u, v⟫_{H⁰} + ⟪∂_x u, ∂_x v⟫_{H⁰}`. -/
theorem inner_one_eq (u v : RealBesselSobolev T 1) :
    inner ℝ u v =
      inner ℝ (inclusion zero_le_one u) (inclusion zero_le_one v) +
        inner ℝ (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) u)
          (derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) v) := by
  have h := congrArg Complex.re (BesselSobolev.inner_one_eq u.toComplex v.toComplex)
  simpa [inner_eq_re_inner_toComplex, toComplex_inclusion, toComplex_derivative] using h

/-- Exact Pythagorean `H¹` Dirichlet energy identity on `RealBesselSobolev`:
`‖u‖_{H¹}² = ‖u‖_{H⁰}² + ‖∂_x u‖_{H⁰}²`. -/
theorem norm_sq_one_eq (u : RealBesselSobolev T 1) :
    ‖u‖ ^ 2 =
      ‖inclusion zero_le_one u‖ ^ 2 +
        ‖derivative (T := T) (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 := by
  simpa [← norm_toComplex, toComplex_inclusion, toComplex_derivative] using
    BesselSobolev.norm_sq_one_eq u.toComplex

/-- Classical differentiability of supercritical continuous representatives on
`RealBesselSobolev`. -/
theorem hasDerivAt_toContinuousMap (hs : 1 / 2 < s) (h : s + 1 ≤ t) (u : RealBesselSobolev T t)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toContinuousMap (by linarith : 1 / 2 < t) u y)
      (toContinuousMap hs (derivative h u) x) x := by
  have hc := BesselSobolev.hasDerivAt_toContinuousMap hs h u.toComplex x
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have h1 : (fun y : ℝ ↦ toContinuousMap (by linarith : 1 / 2 < t) u y) =
      ⇑Complex.reCLM ∘ fun y : ℝ ↦ BesselSobolev.toContinuousMap (by linarith : 1 / 2 < t)
        u.toComplex y := funext fun y ↦ toContinuousMap_apply_re _ u y
  have h2 : toContinuousMap hs (derivative h u) x =
      Complex.reCLM (BesselSobolev.toContinuousMap hs (BesselSobolev.derivative h u.toComplex) x) :=
    by rw [toContinuousMap_apply_re, toComplex_derivative, Complex.reCLM_apply]
  rw [h1, h2]
  exact hre

private def helmholtzResolventLE : RealBesselSobolev T s ≃ₗ[ℝ] RealBesselSobolev T (s + 2) where
  toFun g := ⟨BesselSobolev.helmholtzResolventₗᵢ g.toComplex, fun n ↦ by simp [g.coeff_neg n]⟩
  invFun u := ⟨BesselSobolev.helmholtzResolventₗᵢ.symm u.toComplex, fun n ↦ by
    simp [u.coeff_neg n]⟩
  map_add' _ _ := RealBesselSobolev.ext (map_add _ _ _)
  map_smul' r g := RealBesselSobolev.ext <| by
    simp only [RingHom.id_apply, toComplex_smul]
    rw [← Complex.coe_smul, LinearIsometryEquiv.map_smul, Complex.coe_smul]
  left_inv g := RealBesselSobolev.ext (BesselSobolev.helmholtzResolventₗᵢ.symm_apply_apply _)
  right_inv u := RealBesselSobolev.ext (BesselSobolev.helmholtzResolventₗᵢ.apply_symm_apply _)

/-- Isometric periodic Helmholtz resolvent
`(1 - ∂_x²)⁻¹ : RealBesselSobolev T s ≃ₗᵢ[ℝ] RealBesselSobolev T (s + 2)`. -/
def helmholtzResolventₗᵢ : RealBesselSobolev T s ≃ₗᵢ[ℝ] RealBesselSobolev T (s + 2) :=
  LinearIsometryEquiv.ofBounds helmholtzResolventLE
    (fun g ↦ by
      rw [← norm_toComplex]
      have hmap : (helmholtzResolventLE g).toComplex =
          BesselSobolev.helmholtzResolventₗᵢ g.toComplex := rfl
      rw [hmap, LinearIsometryEquiv.norm_map, norm_toComplex])
    (fun u ↦ by
      rw [← norm_toComplex]
      have hmap : (helmholtzResolventLE.symm u).toComplex =
          BesselSobolev.helmholtzResolventₗᵢ.symm u.toComplex := rfl
      rw [hmap, LinearIsometryEquiv.norm_map, norm_toComplex])

@[simp, grind =] theorem toComplex_helmholtzResolventₗᵢ (g : RealBesselSobolev T s) :
    (helmholtzResolventₗᵢ g).toComplex = BesselSobolev.helmholtzResolventₗᵢ g.toComplex := by rfl

@[simp, grind =] theorem toComplex_helmholtzResolventₗᵢ_symm (u : RealBesselSobolev T (s + 2)) :
    (helmholtzResolventₗᵢ.symm u).toComplex =
      BesselSobolev.helmholtzResolventₗᵢ.symm u.toComplex := by rfl

@[simp, grind =] theorem coeff_helmholtzResolventₗᵢ (g : RealBesselSobolev T s) (n : ℤ) :
    (helmholtzResolventₗᵢ g).coeff n = ((1 + besselFreq T n ^ 2)⁻¹ : ℝ) * g.coeff n := by
  rw [coeff_def, toComplex_helmholtzResolventₗᵢ, BesselSobolev.coeff_helmholtzResolventₗᵢ,
    coeff_def]

@[simp, grind =] theorem coeff_helmholtzResolventₗᵢ_symm (u : RealBesselSobolev T (s + 2)) (n : ℤ) :
    (helmholtzResolventₗᵢ.symm u).coeff n = (1 + besselFreq T n ^ 2 : ℝ) * u.coeff n := by
  rw [coeff_def, toComplex_helmholtzResolventₗᵢ_symm,
    BesselSobolev.coeff_helmholtzResolventₗᵢ_symm, coeff_def]

theorem helmholtzResolventₗᵢ_symm_eq_sub_derivative_sq (u : RealBesselSobolev T (s + 2)) :
    helmholtzResolventₗᵢ.symm u =
      inclusion (by linarith : s ≤ s + 2) u -
        derivative (le_refl (s + 1)) (derivative (by linarith : (s + 1) + 1 ≤ s + 2) u) := by
  apply toComplex_injective
  simp [BesselSobolev.helmholtzResolventₗᵢ_symm_eq_sub_derivative_sq]

/-- Riesz variational duality on `RealBesselSobolev`: for `g ∈ H⁻¹` and `v ∈ H¹`, the `H¹` inner
product with `(1 - ∂_x²)⁻¹ g` equals `T * ∑' n, (conj(g_n) * v_n).re`. -/
theorem inner_helmholtzResolvent_one_eq_tsum (g : RealBesselSobolev T (-1))
    (v : RealBesselSobolev T 1) :
    inner ℝ (inclusion (T := T) (by norm_num : (1 : ℝ) ≤ -1 + 2) (helmholtzResolventₗᵢ g)) v =
      ∑' n, T * (star (g.coeff n) * v.coeff n).re := by
  have hc := BesselSobolev.hasSum_inner_helmholtzResolvent_neg_one g.toComplex v.toComplex
  have heq_in : inner ℂ (BesselSobolev.helmholtzResolventₗᵢ (s := -1) g.toComplex)
        (BesselSobolev.inclusion (by norm_num : (-1 : ℝ) + 2 ≤ 1) v.toComplex) =
      inner ℂ ((inclusion (T := T) (by norm_num : (1 : ℝ) ≤ -1 + 2)
        (helmholtzResolventₗᵢ g)).toComplex) v.toComplex := by
    rw [toComplex_inclusion, toComplex_helmholtzResolventₗᵢ]
    refine (BesselSobolev.hasSum_inner _ _).tsum_eq.symm.trans ?_
    refine ((BesselSobolev.hasSum_inner _ _).tsum_eq.symm.trans ?_).symm
    congr 1 with n
    have h12 : (-1 : ℝ) + 2 = 1 := by norm_num
    simp [h12]
  rw [heq_in] at hc
  have hre := Complex.reCLM.hasSum hc
  refine hre.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  simp [coeff_def]

/-- Weak variational characterization of `helmholtzResolventₗᵢ` for `g ∈ H⁰`:
`u₀ = inclusion (helmholtzResolventₗᵢ g) ∈ H¹` is the unique element `u ∈ H¹` satisfying
`⟪u, v⟫_{H¹} = ⟪g, inclusion v⟫_{H⁰}` for all `v ∈ H¹`. -/
theorem helmholtzResolvent_unique_weak_solution (g : RealBesselSobolev T 0) :
    let u₀ : RealBesselSobolev T 1 :=
      inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2) (helmholtzResolventₗᵢ g)
    (∀ v : RealBesselSobolev T 1,
      inner ℝ u₀ v = inner ℝ g (inclusion zero_le_one v)) ∧
    ∀ u : RealBesselSobolev T 1,
      (∀ v : RealBesselSobolev T 1,
        inner ℝ u v = inner ℝ g (inclusion zero_le_one v)) → u = u₀ := by
  intro u₀
  have hsol (v : RealBesselSobolev T 1) : inner ℝ u₀ v = inner ℝ g (inclusion zero_le_one v) := by
    have hc : inner ℂ u₀.toComplex v.toComplex =
        inner ℂ g.toComplex (inclusion zero_le_one v).toComplex := by
      refine (BesselSobolev.hasSum_inner u₀.toComplex v.toComplex).unique
        ((BesselSobolev.hasSum_inner g.toComplex (inclusion zero_le_one v).toComplex).congr_fun
          fun n ↦ ?_)
      have hpos : (1 + (besselFreq T n : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (one_add_besselFreq_sq_pos T n).ne'
      simp only [u₀, toComplex_inclusion, toComplex_helmholtzResolventₗᵢ,
        BesselSobolev.coeff_inclusion, BesselSobolev.coeff_helmholtzResolventₗᵢ, Real.rpow_one,
        Real.rpow_zero, mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; field_simp [hpos]
    exact congrArg Complex.re hc
  refine ⟨hsol, fun u hu ↦ ?_⟩
  have hdiff : inner ℝ (u - u₀) (u - u₀) = 0 := by
    rw [inner_sub_left, hu (u - u₀), hsol (u - u₀), sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hdiff)

/-- Classical PDE solvability: for `s > 1 / 2` and `g ∈ RealBesselSobolev T s`, the continuous
representative `U(x) = toContinuousMap (helmholtzResolventₗᵢ g) x` is twice differentiable on `ℝ`
and solves `U(x) - U''(x) = g(x)` everywhere on `ℝ`. -/
theorem hasDerivAt_second_helmholtzResolvent (hs : 1 / 2 < s) (g : RealBesselSobolev T s) :
    let u := helmholtzResolventₗᵢ g
    let U : ℝ → ℝ := fun x ↦ toContinuousMap (by linarith : 1 / 2 < s + 2) u x
    let U' : ℝ → ℝ := fun x ↦ toContinuousMap (by linarith : 1 / 2 < s + 1)
      (derivative (by linarith : (s + 1) + 1 ≤ s + 2) u) x
    let U'' : ℝ → ℝ := fun x ↦ toContinuousMap hs
      (derivative (le_refl (s + 1)) (derivative (by linarith : (s + 1) + 1 ≤ s + 2) u)) x
    (∀ x : ℝ, HasDerivAt U (U' x) x) ∧
      (∀ x : ℝ, HasDerivAt U' (U'' x) x) ∧
      (∀ x : ℝ, U x - U'' x = toContinuousMap hs g x) := by
  intro u U U' U''
  refine ⟨fun x ↦ hasDerivAt_toContinuousMap (by linarith) (by linarith) u x,
    fun x ↦ hasDerivAt_toContinuousMap hs (le_refl (s + 1)) _ x, fun x ↦ ?_⟩
  have hid := helmholtzResolventₗᵢ_symm_eq_sub_derivative_sq u
  rw [LinearIsometryEquiv.symm_apply_apply] at hid
  have hinc : toContinuousMap hs (inclusion (by linarith : s ≤ s + 2) u) (x : AddCircle T) = U x :=
    by
    apply Complex.ofReal_injective
    simp [U, BesselSobolev.toContinuousMap_apply]
  calc U x - U'' x
      = toContinuousMap hs (inclusion (by linarith : s ≤ s + 2) u -
          derivative (le_refl (s + 1)) (derivative (by linarith : (s + 1) + 1 ≤ s + 2) u))
          (x : AddCircle T) := by
        rw [map_sub, ContinuousMap.sub_apply, hinc]
    _ = toContinuousMap hs g x := by rw [← hid]

/-! ### Real Banach-algebra structure and polynomial analyticity (`s > 1 / 2`) -/

instance : One (RealBesselSobolev T s) := ⟨const 1⟩

theorem one_def : (1 : RealBesselSobolev T s) = const 1 := by rfl

@[simp] theorem toComplex_one : (1 : RealBesselSobolev T s).toComplex = 1 :=
  BesselSobolev.ext <| funext fun n ↦ by
    change (const (T := T) (s := s) 1).toComplex.coeff n = (1 : BesselSobolev T s).coeff n
    rw [← coeff_def, coeff_const, BesselSobolev.coeff_one]
    simp

@[simp] theorem norm_one : ‖(1 : RealBesselSobolev T s)‖ = Real.sqrt T := by
  change ‖const (T := T) (s := s) 1‖ = Real.sqrt T
  simp

/-- Continuous ℝ-bilinear multiplication map on `RealBesselSobolev T s` (`s > 1 / 2`). -/
def mulCLM (hs' : 1 / 2 < s) :
    RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ reCLM (BesselSobolev.mulCLM hs' u.toComplex v.toComplex))
      (fun u₁ u₂ v ↦ by simp [map_add])
      (fun r u v ↦ by
        simp only [toComplex_smul]
        rw [← Complex.coe_smul, map_smul, smul_apply, Complex.coe_smul, map_smul])
      (fun u v₁ v₂ ↦ by simp [map_add])
      (fun r u v ↦ by
        simp only [toComplex_smul]
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_smul]))
    ‖BesselSobolev.mulCLM (T := T) hs'‖
    (fun u v ↦ by
      have hre : ‖reCLM (BesselSobolev.mulCLM hs' u.toComplex v.toComplex)‖ ≤
          ‖BesselSobolev.mulCLM hs' u.toComplex v.toComplex‖ := by
        rw [← norm_toComplex, toComplex_reCLM, norm_smul, Real.norm_of_nonneg (by positivity)]
        have htri := norm_add_le (BesselSobolev.mulCLM hs' u.toComplex v.toComplex)
          (BesselSobolev.conjStarₗᵢ (BesselSobolev.mulCLM hs' u.toComplex v.toComplex))
        rw [BesselSobolev.conjStarₗᵢ.norm_map] at htri
        linarith
      exact hre.trans (by
        simpa only [norm_toComplex] using
          (BesselSobolev.mulCLM (T := T) hs').le_opNorm₂ u.toComplex v.toComplex))

@[simp] theorem toContinuousMap_one (hs : 1 / 2 < s) :
    toContinuousMap hs (1 : RealBesselSobolev T s) = 1 := by
  ext x
  apply Complex.ofReal_injective
  rw [ContinuousMap.one_apply, Complex.ofReal_one, ofReal_toContinuousMap_apply, toComplex_one,
    BesselSobolev.toContinuousMap_one hs, ContinuousMap.one_apply]

section Algebra

instance [hs : Fact (1 / 2 < s)] : Mul (RealBesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.toComplex * v.toComplex, fun n ↦ by
    have h := congrArg (fun w : BesselSobolev T s ↦ w.coeff (-n))
      (BesselSobolev.conjStarₗᵢ_mul u.toComplex v.toComplex)
    rw [conjStarₗᵢ_toComplex, conjStarₗᵢ_toComplex, BesselSobolev.coeff_conjStarₗᵢ, neg_neg] at h
    exact h.symm⟩⟩

@[simp, grind =] theorem toComplex_mul (u v : RealBesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    (u * v).toComplex = u.toComplex * v.toComplex := by rfl

@[simp, grind =] theorem coeff_mul (u v : RealBesselSobolev T s) [hs : Fact (1 / 2 < s)]
    (n : ℤ) :
    (u * v).coeff n = ∑' m, u.coeff (n - m) * v.coeff m := by
  simp [coeff_def]

@[simp] theorem mulCLM_apply (u v : RealBesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    mulCLM hs.out u v = u * v := by
  change reCLM (BesselSobolev.mulCLM hs.out u.toComplex v.toComplex) = u * v
  rw [BesselSobolev.mulCLM_apply, ← toComplex_mul, ← ofRealₗᵢ_apply, reCLM_ofRealₗᵢ]

@[simp] theorem toContinuousMap_mul (u v : RealBesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    toContinuousMap hs.out (u * v) = toContinuousMap hs.out u * toContinuousMap hs.out v := by
  ext x
  apply Complex.ofReal_injective
  rw [ContinuousMap.mul_apply, Complex.ofReal_mul, ofReal_toContinuousMap_apply,
    ofReal_toContinuousMap_apply, ofReal_toContinuousMap_apply, toComplex_mul,
    BesselSobolev.toContinuousMap_mul, ContinuousMap.mul_apply]

section Instances
variable [hs : Fact (1 / 2 < s)]

instance : Ring (RealBesselSobolev T s) where
  mul_assoc u v w := toComplex_injective <| by simp only [toComplex_mul, mul_assoc]
  one_mul u := toComplex_injective <| by simp only [toComplex_mul, toComplex_one, one_mul]
  mul_one u := toComplex_injective <| by simp only [toComplex_mul, toComplex_one, mul_one]
  left_distrib u v w := toComplex_injective <| by
    simp only [toComplex_mul, toComplex_add, left_distrib]
  right_distrib u v w := toComplex_injective <| by
    simp only [toComplex_mul, toComplex_add, right_distrib]
  zero_mul u := toComplex_injective <| by simp only [toComplex_mul, toComplex_zero, zero_mul]
  mul_zero u := toComplex_injective <| by simp only [toComplex_mul, toComplex_zero, mul_zero]
  __ := (inferInstance : AddCommGroup (RealBesselSobolev T s))

instance : CommRing (RealBesselSobolev T s) where
  mul_comm u v := toComplex_injective <| by simp only [toComplex_mul, mul_comm]

instance : Algebra ℝ (RealBesselSobolev T s) :=
  Algebra.ofModule
    (fun r u v ↦ toComplex_injective <| by
      rw [toComplex_smul, toComplex_mul, toComplex_mul, toComplex_smul]
      exact BesselSobolev.ext <| funext fun _ ↦ by
        simp only [BesselSobolev.coeff_mul, BesselSobolev.coeff_real_smul, Pi.smul_apply,
          Complex.real_smul, mul_assoc, tsum_mul_left])
    (fun r u v ↦ toComplex_injective <| by
      rw [toComplex_smul, toComplex_mul, toComplex_mul, toComplex_smul]
      exact BesselSobolev.ext <| funext fun _ ↦ by
        simp only [BesselSobolev.coeff_mul, BesselSobolev.coeff_real_smul, Pi.smul_apply,
          Complex.real_smul, mul_left_comm, tsum_mul_left])

instance : IsTopologicalRing (RealBesselSobolev T s) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul := by
    have heq : (fun p : RealBesselSobolev T s × RealBesselSobolev T s ↦ mulCLM hs.out p.1 p.2) =
        fun p ↦ p.1 * p.2 := funext fun p ↦ mulCLM_apply p.1 p.2
    rw [← heq]
    exact (mulCLM hs.out).continuous₂

end Instances

theorem norm_mul_le_algebraConst (u v : RealBesselSobolev T s) [hs : Fact (1 / 2 < s)] :
    ‖u * v‖ ≤ BesselSobolev.algebraConst T s * ‖u‖ * ‖v‖ := by
  simpa only [← norm_toComplex, toComplex_mul] using
    BesselSobolev.norm_mul_le_algebraConst u.toComplex v.toComplex

/-- The bilinear product `(u, v) ↦ u * v` is real-analytic on
`RealBesselSobolev T s × RealBesselSobolev T s` (`s > 1 / 2`). -/
theorem analyticOnNhd_mul (s : ℝ) [hs : Fact (1 / 2 < s)] :
    AnalyticOnNhd ℝ (fun p : RealBesselSobolev T s × RealBesselSobolev T s ↦ p.1 * p.2)
      Set.univ := by
  have heq : (fun p : RealBesselSobolev T s × RealBesselSobolev T s ↦ mulCLM hs.out p.1 p.2) =
      fun p ↦ p.1 * p.2 := funext fun p ↦ mulCLM_apply p.1 p.2
  rw [← heq]
  exact (mulCLM hs.out).analyticOnNhd_bilinear Set.univ

/-- Monomial power maps `u ↦ u ^ k` are real-analytic everywhere on `RealBesselSobolev T s`
(`s > 1 / 2`). -/
theorem analyticOnNhd_pow (k : ℕ) [hs : Fact (1 / 2 < s)] :
    AnalyticOnNhd ℝ (fun u : RealBesselSobolev T s ↦ u ^ k) Set.univ := by
  induction k with
  | zero =>
    simpa only [pow_zero] using analyticOnNhd_const (𝕜 := ℝ) (v := (1 : RealBesselSobolev T s))
  | succ k ih =>
    have hcomp : (fun u : RealBesselSobolev T s ↦ u ^ (k + 1)) =
        fun u ↦ (fun p : RealBesselSobolev T s × RealBesselSobolev T s ↦ p.1 * p.2)
          (u ^ k, u) := funext fun u ↦ pow_succ u k
    rw [hcomp]
    exact (analyticOnNhd_mul s).comp₂ ih analyticOnNhd_id (fun _ _ ↦ Set.mem_univ _)

/-- **Polynomial analyticity**: for `s > 1 / 2`, every polynomial map
`u ↦ ∑ j ∈ Finset.range d, c j * u ^ j` with coefficients `c : ℕ → RealBesselSobolev T s` is
entire real-analytic (`AnalyticOnNhd ℝ _ Set.univ`) on `RealBesselSobolev T s`. -/
theorem analyticOnNhd_polynomial (d : ℕ) (c : ℕ → RealBesselSobolev T s)
    [hs : Fact (1 / 2 < s)] :
    AnalyticOnNhd ℝ (fun u : RealBesselSobolev T s ↦ ∑ j ∈ Finset.range d, c j * u ^ j)
      Set.univ := by
  induction d with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      analyticOnNhd_const (𝕜 := ℝ) (v := (0 : RealBesselSobolev T s))
  | succ d ih =>
    have hterm : AnalyticOnNhd ℝ (fun u : RealBesselSobolev T s ↦ c d * u ^ d) Set.univ :=
      (analyticOnNhd_mul s).comp₂ analyticOnNhd_const (analyticOnNhd_pow d)
        (fun _ _ ↦ Set.mem_univ _)
    have hsum : (fun u : RealBesselSobolev T s ↦ ∑ j ∈ Finset.range (d + 1), c j * u ^ j) =
        (fun u ↦ ∑ j ∈ Finset.range d, c j * u ^ j) + fun u ↦ c d * u ^ d :=
      funext fun u ↦ Finset.sum_range_succ (fun j ↦ c j * u ^ j) d
    rw [hsum]
    exact ih.add hterm

/-- Smoothness (`ContDiff ℝ ∞`) of polynomial maps on `RealBesselSobolev T s` (`s > 1 / 2`). -/
theorem contDiff_polynomial (d : ℕ) (c : ℕ → RealBesselSobolev T s)
    [hs : Fact (1 / 2 < s)] :
    ContDiff ℝ ∞ fun u : RealBesselSobolev T s ↦ ∑ j ∈ Finset.range d, c j * u ^ j :=
  (analyticOnNhd_polynomial d c).contDiff

end Algebra

/-- **Leibniz rule** on `RealBesselSobolev`: for `1 / 2 < r`, `1 / 2 < s`, and `r + 1 ≤ s`,
`∂_x(u * v) = (∂_x u) * v + u * (∂_x v)`. -/
theorem derivative_mul {r s : ℝ} (hrs : r + 1 ≤ s) (u v : RealBesselSobolev T s)
    [Fact (1 / 2 < r)] [Fact (1 / 2 < s)] :
    derivative hrs (u * v) =
      derivative hrs u * inclusion (by linarith : r ≤ s) v +
        inclusion (by linarith : r ≤ s) u * derivative hrs v :=
  toComplex_injective <| by simp [BesselSobolev.derivative_mul hrs]

/-! ### Smooth real multipliers and circle translations on `RealBesselSobolev` -/

/-- Multiplication operator `M_a : RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s` by a real
function `a : AddCircle T → ℝ`, bounded for every `s : ℝ` when `a` is smooth. -/
def mulSmooth (a : AddCircle T → ℝ) : RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s :=
  reCLM.comp
    (((BesselSobolev.mulSmooth (T := T) (s := s) fun x ↦ (a x : ℂ)).restrictScalars ℝ).comp
      ofRealₗᵢ.toContinuousLinearMap)

private theorem conjStarₗᵢ_mulSmooth_ofReal {a : AddCircle T → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (u : RealBesselSobolev T s) :
    BesselSobolev.conjStarₗᵢ (BesselSobolev.mulSmooth (fun x ↦ (a x : ℂ)) u.toComplex) =
      BesselSobolev.mulSmooth (fun x ↦ (a x : ℂ)) u.toComplex := by
  have hac : ContDiff ℝ ∞ fun x : ℝ ↦ (a x : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  ext n
  have hfour (m : ℤ) : star (fourierCoeff (fun x : AddCircle T ↦ (a x : ℂ)) m) =
      fourierCoeff (fun x : AddCircle T ↦ (a x : ℂ)) (-m) := by
    rw [fourierCoeff, fourierCoeff, RCLike.star_def, ← integral_conj]
    congr 1 with x
    simp
  rw [BesselSobolev.coeff_conjStarₗᵢ, BesselSobolev.coeff_mulSmooth hac,
    BesselSobolev.coeff_mulSmooth hac]
  change Complex.conjCLE (∑' m, fourierCoeff (fun x : AddCircle T ↦ (a x : ℂ)) m *
      u.toComplex.coeff (-n - m)) =
    ∑' m, fourierCoeff (fun x : AddCircle T ↦ (a x : ℂ)) m * u.toComplex.coeff (n - m)
  rw [Complex.conjCLE.map_tsum]
  refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun m ↦ ?_)
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← RCLike.star_def]
  have hu : star (u.toComplex.coeff (-n - -m)) = u.toComplex.coeff (n - m) := by
    have h1 := congrArg star (u.coeff_neg (n - m))
    rw [star_star, show -(n - m) = -n - -m by ring] at h1
    exact h1
  rw [hfour (-m), neg_neg, hu]

@[simp] theorem toComplex_mulSmooth {a : AddCircle T → ℝ} (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (u : RealBesselSobolev T s) :
    (mulSmooth a u).toComplex = BesselSobolev.mulSmooth (fun x ↦ (a x : ℂ)) u.toComplex := by
  rw [mulSmooth, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap,
    ofRealₗᵢ_apply, toComplex_reCLM, conjStarₗᵢ_mulSmooth_ofReal ha u, ← two_smul ℝ _, smul_smul]
  norm_num

theorem mulSmooth_comp {a b : AddCircle T → ℝ} (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (mulSmooth (T := T) (s := s) a).comp (mulSmooth b) = mulSmooth fun x ↦ a x * b x := by
  have hac : ContDiff ℝ ∞ fun x : ℝ ↦ (a x : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  have hbc : ContDiff ℝ ∞ fun x : ℝ ↦ (b x : ℂ) := Complex.ofRealCLM.contDiff.comp hb
  have habc : ContDiff ℝ ∞ fun x : ℝ ↦ a x * b x := ha.mul hb
  ext u : 1
  apply toComplex_injective
  rw [ContinuousLinearMap.comp_apply, toComplex_mulSmooth ha, toComplex_mulSmooth hb,
    toComplex_mulSmooth habc, ← ContinuousLinearMap.comp_apply,
    BesselSobolev.mulSmooth_comp hac hbc]
  simp

@[simp] theorem mulSmooth_one :
    mulSmooth (T := T) (s := s) (fun _ : AddCircle T ↦ (1 : ℝ)) = ContinuousLinearMap.id ℝ _ := by
  ext u : 1
  apply toComplex_injective
  have h1 : ContDiff ℝ ∞ fun x : ℝ ↦ ((fun _ : AddCircle T ↦ (1 : ℝ)) x) := contDiff_const
  rw [toComplex_mulSmooth h1]
  simp

/-- Continuous ℝ-linear automorphism of `RealBesselSobolev T s` induced by a smooth
nowhere-vanishing real symbol `a : AddCircle T → ℝ`, with inverse `mulSmooth (fun x ↦ (a x)⁻¹)`. -/
def mulSmoothEquiv (a : AddCircle T → ℝ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) : RealBesselSobolev T s ≃L[ℝ] RealBesselSobolev T s :=
  have hainv : ContDiff ℝ ∞ fun x : ℝ ↦ (a x)⁻¹ := ha.inv fun x ↦ ha₀ x
  ContinuousLinearEquiv.equivOfInverse (mulSmooth a) (mulSmooth fun x ↦ (a x)⁻¹)
    (fun u ↦ by
      rw [← ContinuousLinearMap.comp_apply, mulSmooth_comp hainv ha]
      have h1 : (fun x : AddCircle T ↦ (a x)⁻¹ * a x) = fun _ ↦ 1 :=
        funext fun x ↦ inv_mul_cancel₀ (ha₀ x)
      simp [h1])
    (fun u ↦ by
      rw [← ContinuousLinearMap.comp_apply, mulSmooth_comp ha hainv]
      have h1 : (fun x : AddCircle T ↦ a x * (a x)⁻¹) = fun _ ↦ 1 :=
        funext fun x ↦ mul_inv_cancel₀ (ha₀ x)
      simp [h1])

@[simp] theorem coe_mulSmoothEquiv (a : AddCircle T → ℝ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) :
    (mulSmoothEquiv (T := T) (s := s) a ha ha₀ :
        RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s) =
      mulSmooth a := by rfl

@[simp] theorem coe_mulSmoothEquiv_symm (a : AddCircle T → ℝ) (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x)
    (ha₀ : ∀ x, a x ≠ 0) :
    ((mulSmoothEquiv (T := T) (s := s) a ha ha₀).symm :
        RealBesselSobolev T s →L[ℝ] RealBesselSobolev T s) =
      mulSmooth fun x ↦ (a x)⁻¹ := by rfl

theorem toContinuousMap_mulSmooth (hs : 1 / 2 < s) {a : AddCircle T → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (u : RealBesselSobolev T s) (x : AddCircle T) :
    toContinuousMap hs (mulSmooth a u) x = a x * toContinuousMap hs u x := by
  have hac : ContDiff ℝ ∞ fun y : ℝ ↦ (a y : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  apply Complex.ofReal_injective
  rw [ofReal_toContinuousMap_apply, toComplex_mulSmooth ha,
    BesselSobolev.toContinuousMap_mulSmooth hs hac, Complex.ofReal_mul,
    ofReal_toContinuousMap_apply]

private def translateLE (θ : AddCircle T) : RealBesselSobolev T s ≃ₗ[ℝ] RealBesselSobolev T s
    where
  toFun u := ⟨BesselSobolev.translateₗᵢ θ u.toComplex, fun n ↦ by
    have hf : star (fourier n θ) = fourier (-n) θ := by simp [RCLike.star_def]
    simp [u.coeff_neg n]⟩
  invFun u := ⟨BesselSobolev.translateₗᵢ (-θ) u.toComplex, fun n ↦ by
    have hf : star (fourier n (-θ)) = fourier (-n) (-θ) := by simp [RCLike.star_def]
    simp [u.coeff_neg n]⟩
  map_add' _ _ := RealBesselSobolev.ext (map_add _ _ _)
  map_smul' r u := RealBesselSobolev.ext <| by
    simp only [RingHom.id_apply, toComplex_smul]
    rw [← Complex.coe_smul, LinearIsometryEquiv.map_smul, Complex.coe_smul]
  left_inv u := RealBesselSobolev.ext <| by
    change (BesselSobolev.translateₗᵢ (-θ) (BesselSobolev.translateₗᵢ θ u.toComplex)) =
      u.toComplex
    rw [← BesselSobolev.translateₗᵢ_add, neg_add_cancel, BesselSobolev.translateₗᵢ_zero]
  right_inv u := RealBesselSobolev.ext <| by
    change (BesselSobolev.translateₗᵢ θ (BesselSobolev.translateₗᵢ (-θ) u.toComplex)) =
      u.toComplex
    rw [← BesselSobolev.translateₗᵢ_add, add_neg_cancel, BesselSobolev.translateₗᵢ_zero]

/-- Isometric ℝ-linear circle translation
`translateₗᵢ θ : RealBesselSobolev T s ≃ₗᵢ[ℝ] RealBesselSobolev T s`. -/
def translateₗᵢ (θ : AddCircle T) : RealBesselSobolev T s ≃ₗᵢ[ℝ] RealBesselSobolev T s :=
  LinearIsometryEquiv.ofBounds (translateLE θ)
    (fun u ↦ by
      rw [← norm_toComplex]
      have hmap : (translateLE θ u).toComplex = BesselSobolev.translateₗᵢ θ u.toComplex := rfl
      rw [hmap, LinearIsometryEquiv.norm_map, norm_toComplex])
    (fun u ↦ by
      rw [← norm_toComplex]
      have hmap : ((translateLE (T := T) (s := s) θ).symm u).toComplex =
          BesselSobolev.translateₗᵢ (-θ) u.toComplex := rfl
      rw [hmap, LinearIsometryEquiv.norm_map, norm_toComplex])

@[simp, grind =] theorem toComplex_translateₗᵢ (θ : AddCircle T) (u : RealBesselSobolev T s) :
    (translateₗᵢ θ u).toComplex = BesselSobolev.translateₗᵢ θ u.toComplex := by rfl

@[simp, grind =] theorem coeff_translateₗᵢ (θ : AddCircle T) (u : RealBesselSobolev T s) (n : ℤ) :
    (translateₗᵢ θ u).coeff n = fourier n θ * u.coeff n := by
  rw [coeff_def, toComplex_translateₗᵢ, BesselSobolev.coeff_translateₗᵢ, coeff_def]

@[simp] theorem translateₗᵢ_zero (u : RealBesselSobolev T s) :
    translateₗᵢ (0 : AddCircle T) u = u :=
  toComplex_injective (by simp)

theorem translateₗᵢ_add (θ₁ θ₂ : AddCircle T) (u : RealBesselSobolev T s) :
    translateₗᵢ (θ₁ + θ₂) u = translateₗᵢ θ₁ (translateₗᵢ θ₂ u) :=
  toComplex_injective (by simp [BesselSobolev.translateₗᵢ_add])

theorem derivative_translateₗᵢ (h : s + 1 ≤ t) (θ : AddCircle T) (u : RealBesselSobolev T t) :
    derivative h (translateₗᵢ θ u) = translateₗᵢ θ (derivative h u) :=
  toComplex_injective (by simp [BesselSobolev.derivative_translateₗᵢ])

theorem helmholtzResolventₗᵢ_translateₗᵢ (θ : AddCircle T) (g : RealBesselSobolev T s) :
    helmholtzResolventₗᵢ (translateₗᵢ θ g) = translateₗᵢ θ (helmholtzResolventₗᵢ g) :=
  toComplex_injective (by simp [BesselSobolev.helmholtzResolventₗᵢ_translateₗᵢ])

/-- Joint continuity of `(θ, u) ↦ translateₗᵢ θ u` on `RealBesselSobolev T s`. -/
theorem continuous_translate :
    Continuous fun p : AddCircle T × RealBesselSobolev T s ↦ translateₗᵢ p.1 p.2 := by
  have heq : (fun p : AddCircle T × RealBesselSobolev T s ↦ translateₗᵢ p.1 p.2) =
      fun p ↦ reCLM (BesselSobolev.translateₗᵢ p.1 (ofRealₗᵢ p.2)) :=
    funext fun p ↦ by rw [ofRealₗᵢ_apply, ← toComplex_translateₗᵢ, ← ofRealₗᵢ_apply, reCLM_ofRealₗᵢ]
  rw [heq]
  exact reCLM.continuous.comp (BesselSobolev.continuous_translate.comp
    (continuous_fst.prodMk (ofRealₗᵢ.continuous.comp continuous_snd)))

/-- Orbit differentiability of translations on `RealBesselSobolev`: for `s + 1 ≤ t` and `u ∈ H^t`,
`y ↦ inclusion (translateₗᵢ y u)` has classical derivative `translateₗᵢ θ (derivative h u)` in
`RealBesselSobolev T s`. -/
theorem hasDerivAt_translate (h : s + 1 ≤ t) (u : RealBesselSobolev T t) (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ inclusion (by linarith : s ≤ t) (translateₗᵢ (y : AddCircle T) u))
      (translateₗᵢ (θ : AddCircle T) (derivative h u)) θ := by
  have hc := BesselSobolev.hasDerivAt_translate h u.toComplex θ
  have hm := reCLM.hasFDerivAt.comp_hasDerivAt θ hc
  convert hm using 1
  · ext y : 1
    rw [Function.comp_apply, ← toComplex_translateₗᵢ, ← toComplex_inclusion, ← ofRealₗᵢ_apply,
      reCLM_ofRealₗᵢ]
  · rw [← toComplex_derivative, ← toComplex_translateₗᵢ, ← ofRealₗᵢ_apply, reCLM_ofRealₗᵢ]

end RealBesselSobolev

end PaperLib.AddCircle

