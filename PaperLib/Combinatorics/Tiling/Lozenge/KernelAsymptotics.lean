module

public import PaperLib.Analysis.SpecialFunctions.SectorialStirling
public import PaperLib.Combinatorics.Tiling.Lozenge.DiscreteHeatKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Uniform Stirling Asymptotics for the Tiling Kernels $P$ and $Q$

This module derives the uniform slit-plane Stirling asymptotics for the complex lozenge-tiling
kernels `gammaKernelP` and `gammaKernelQ` away from the real branch cuts
$(-\infty, x - s] \cup [x, \infty)$ and $(-\infty, y - t] \cup [y, \infty)$:

1. **Uniform slit-plane Spira Stirling bound**: building on the order-$2$ periodic Bernoulli
   integral representation `Complex.stirlingRemainder_eq_integral` (`SectorialStirling.lean`)
   and the sectorial Stirling framework `TauCeti.norm_logGamma_sub_stirling_le` /
   `Complex.norm_logGamma_sub_stirlingApprox_le`, proves `norm_logGamma_sub_stirling_le_of_dist`:
   for every $\zeta \in \mathbb{C} \setminus (-\infty, 0]$ at distance at least $d > 0$ from
   $(-\infty, 0]$,
   $\|\mathrm{logGamma}(\zeta) - ((\zeta - 1/2) \log \zeta - \zeta + \tfrac{1}{2}\log(2\pi))\|
   \le 4 / d$, together with the shifted form for $\mathrm{logGamma}(\zeta + 1)$.
2. **Branch alignment and logarithmic Stirling expansions**: defines the holomorphic branches
   `logGammaKernelP` and `logGammaKernelQ` via `TauCeti.logGamma` on `Complex.slitPlane`,
   proves exact exponentiation identities to `realGammaKernelP`/`gammaKernelP` and
   `realGammaKernelQ`/`gammaKernelQ`, and establishes explicit $O(1/(n s) + 1/(n \delta))$
   (and $O(1/(\delta n))$ for $\delta \le s$, resp. $\delta \le t$) bounds on the logarithmic
   expansions.
3. **Multiplicative uniform Stirling bounds**: deduces explicit relative
   multiplicative error bounds for `realGammaKernelP`, `gammaKernelP`, `realGammaKernelQ`,
   and `gammaKernelQ` when $\delta n$ is sufficiently large, together with concrete numerical
   evaluation and slit-boundary sharpness witnesses.

## Main declarations

- `Combinatorics.LozengeTiling.norm_logGamma_sub_stirling_le_of_dist`,
  `Combinatorics.LozengeTiling.norm_logGamma_add_one_sub_stirling_le_of_dist`: uniform
  slit-plane Stirling error bounds controlled by $\mathrm{dist}(\zeta, (-\infty, 0])$.
- `Combinatorics.LozengeTiling.stirlingAction`, `Combinatorics.LozengeTiling.stirlingLogP`,
  `Combinatorics.LozengeTiling.stirlingLogQ`, `Combinatorics.LozengeTiling.logGammaKernelP`,
  `Combinatorics.LozengeTiling.logGammaKernelQ`: holomorphic action and Stirling branches.
- `Combinatorics.LozengeTiling.exp_logGammaKernelP`,
  `Combinatorics.LozengeTiling.exp_logGammaKernelQ`,
  `Combinatorics.LozengeTiling.exp_logGammaKernelP_eq_gammaKernelP`,
  `Combinatorics.LozengeTiling.exp_logGammaKernelQ_eq_gammaKernelQ`: slit-plane branch
  alignment identities.
- `Combinatorics.LozengeTiling.norm_logGammaKernelP_sub_stirlingLogP_le`,
  `Combinatorics.LozengeTiling.norm_logGammaKernelQ_sub_stirlingLogQ_le`: explicit additive
  logarithmic Stirling bounds.
- `Combinatorics.LozengeTiling.norm_realGammaKernelP_div_exp_stirlingLogP_sub_one_le`,
  `Combinatorics.LozengeTiling.norm_gammaKernelP_div_exp_stirlingLogP_sub_one_le`,
  `Combinatorics.LozengeTiling.norm_realGammaKernelQ_div_exp_stirlingLogQ_sub_one_le`,
  `Combinatorics.LozengeTiling.norm_gammaKernelQ_div_exp_stirlingLogQ_sub_one_le`: explicit
  multiplicative Stirling bounds.

## Uniformity notes

The pure $O(1/(\delta n))$ bound requires keeping $\delta \le C s$ or $\delta \le C t$ so that the
$O(1/(ns))$ and $O(1/(nt))$ remainders from $\Gamma(ns+1)$ and $\Gamma(nt)$ are absorbed into
$O(1/(\delta n))$.
-/

@[expose] public section

namespace Combinatorics.LozengeTiling

open Complex Real MeasureTheory Filter Set

/-! ### 1. Uniform slit-plane Stirling bound controlled by distance to `(-∞, 0]` -/

private lemma bernoulliPolyBound_two_eq : Asymptotics.bernoulliPolyBound 2 = 13 / 6 := by
  rw [Asymptotics.bernoulliPolyBound_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, Rat.cast_one,
    Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
  norm_num

private lemma integrable_and_integral_shift_sq_add_sq (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ ↦ ((a + t) ^ 2 + d ^ 2)⁻¹) ∧
      (∫ t : ℝ, ((a + t) ^ 2 + d ^ 2)⁻¹) = Real.pi / d := by
  have heq : (fun t : ℝ ↦ (t ^ 2 + d ^ 2)⁻¹) =
      fun t ↦ d⁻¹ ^ 2 * (1 + (d⁻¹ * t) ^ 2)⁻¹ := by
    ext t; field_simp [hd.ne']; ring
  have hint0 : Integrable (fun t : ℝ ↦ (t ^ 2 + d ^ 2)⁻¹) := by
    rw [heq]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul _
  have hval0 : (∫ t : ℝ, (t ^ 2 + d ^ 2)⁻¹) = Real.pi / d := by
    rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq d⁻¹,
      abs_inv, abs_of_pos hd, div_inv_eq_mul]
    field_simp [hd.ne']
  have hint : Integrable (fun t : ℝ ↦ ((a + t) ^ 2 + d ^ 2)⁻¹) := by
    simpa [add_comm a] using hint0.comp_add_right a
  have hval : (∫ t : ℝ, ((a + t) ^ 2 + d ^ 2)⁻¹) = Real.pi / d := by
    have := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun t : ℝ ↦ (t ^ 2 + d ^ 2)⁻¹) a
    simpa [hval0] using this
  exact ⟨hint, hval⟩

/-- **Uniform slit-plane Stirling bound**: for any $\zeta \in \mathbb{C} \setminus
(-\infty, 0]$ separated from $(-\infty, 0]$ by at least $d > 0$,
`‖TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ‖ ≤ 4 / d`. -/
theorem norm_logGamma_sub_stirling_le_of_dist {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane)
    {d : ℝ} (hd : 0 < d) (hdist : ∀ r : ℝ, r ≤ 0 → d ≤ ‖ζ - (r : ℂ)‖) :
    ‖TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ‖ ≤ 4 / d := by
  have hζ_norm : d ≤ ‖ζ‖ := by simpa using hdist 0 le_rfl
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have hsplit : TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ =
      Complex.stirlingRemainder 2 ζ + (12 * ζ)⁻¹ := by
    rw [Complex.stirlingRemainder_two, Complex.stirlingApprox_zero]
    ring
  have hinv_le : ‖(12 * ζ)⁻¹‖ ≤ (1 / 12) / d := by
    calc ‖(12 * ζ)⁻¹‖ = (12 * ‖ζ‖)⁻¹ := by rw [norm_inv, norm_mul, Complex.norm_ofNat]
      _ ≤ (12 * d)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      _ = (1 / 12) / d := by ring
  set a : ℝ := if 0 ≤ ζ.re then 0 else ζ.re
  obtain ⟨hint_dom, hint_val⟩ := integrable_and_integral_shift_sq_add_sq a hd
  have hden_le : ∀ t : ℝ, 0 < t → (a + t) ^ 2 + d ^ 2 ≤ ‖ζ + (t : ℂ)‖ ^ 2 := by
    intro t ht
    have hnorm : ‖ζ + (t : ℂ)‖ ^ 2 = (ζ.re + t) ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnorm]
    by_cases hre : 0 ≤ ζ.re
    · have ha : a = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hre h
      rw [ha, zero_add]
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hd_sq : d ^ 2 ≤ ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [hsq]
        exact pow_le_pow_left₀ hd.le hζ_norm 2
      nlinarith [mul_nonneg hre ht.le]
    · have ha : a = ζ.re := ite_eq_right_iff.mpr fun h ↦ absurd h hre
      rw [ha]
      have hre_le : ζ.re ≤ 0 := (not_le.mp hre).le
      have him_ge : d ≤ |ζ.im| := by
        have h := hdist ζ.re hre_le
        have him_eq : ‖ζ - (ζ.re : ℂ)‖ = |ζ.im| := by
          have hsub : ζ - (ζ.re : ℂ) = (ζ.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rwa [him_eq] at h
      have hsq : d ^ 2 ≤ ζ.im ^ 2 := by
        rw [← sq_abs ζ.im]
        exact pow_le_pow_left₀ hd.le him_ge 2
      linarith
  have hrem_le : ‖Complex.stirlingRemainder 2 ζ‖ ≤
      (Asymptotics.bernoulliPolyBound 2 * Real.pi / 2) / d := by
    rw [Complex.stirlingRemainder_eq_integral (le_refl 2) hζ, norm_mul, norm_neg,
      norm_inv, Complex.norm_natCast]
    have hint_norm : ‖∫ t in Set.Ioi (0 : ℝ),
        (Asymptotics.periodicBernoulli 2 t : ℂ) / (ζ + (t : ℂ)) ^ 2‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          Asymptotics.bernoulliPolyBound 2 * ((a + t) ^ 2 + d ^ 2)⁻¹ := by
      refine norm_integral_le_of_norm_le ((hint_dom.const_mul _).integrableOn) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
      have h1 : |Asymptotics.periodicBernoulli 2 t| ≤ Asymptotics.bernoulliPolyBound 2 :=
        Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound 2 t
      have h2 : (‖ζ + (t : ℂ)‖ ^ 2)⁻¹ ≤ ((a + t) ^ 2 + d ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (hden_le t ht)
      exact mul_le_mul h1 h2 (by positivity) (Asymptotics.bernoulliPolyBound_nonneg 2)
    have hset_le : (∫ t in Set.Ioi (0 : ℝ),
        Asymptotics.bernoulliPolyBound 2 * ((a + t) ^ 2 + d ^ 2)⁻¹) ≤
        Asymptotics.bernoulliPolyBound 2 * (Real.pi / d) := by
      rw [MeasureTheory.integral_const_mul, ← hint_val]
      refine mul_le_mul_of_nonneg_left ?_ (Asymptotics.bernoulliPolyBound_nonneg 2)
      exact MeasureTheory.setIntegral_le_integral hint_dom
        (Eventually.of_forall fun t ↦ by positivity)
    calc (2 : ℝ)⁻¹ * ‖∫ t in Set.Ioi (0 : ℝ),
          (Asymptotics.periodicBernoulli 2 t : ℂ) / (ζ + (t : ℂ)) ^ 2‖
        ≤ (2 : ℝ)⁻¹ * (Asymptotics.bernoulliPolyBound 2 * (Real.pi / d)) := by
          gcongr
          exact hint_norm.trans hset_le
      _ = (Asymptotics.bernoulliPolyBound 2 * Real.pi / 2) / d := by ring
  have hconst : Asymptotics.bernoulliPolyBound 2 * Real.pi / 2 + 1 / 12 ≤ 4 := by
    rw [bernoulliPolyBound_two_eq]
    linarith [Real.pi_lt_d2]
  calc ‖TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ‖
      = ‖Complex.stirlingRemainder 2 ζ + (12 * ζ)⁻¹‖ := by rw [hsplit]
    _ ≤ ‖Complex.stirlingRemainder 2 ζ‖ + ‖(12 * ζ)⁻¹‖ := norm_add_le _ _
    _ ≤ (Asymptotics.bernoulliPolyBound 2 * Real.pi / 2) / d + (1 / 12) / d :=
        add_le_add hrem_le hinv_le
    _ = (Asymptotics.bernoulliPolyBound 2 * Real.pi / 2 + 1 / 12) / d := by ring
    _ ≤ 4 / d := by gcongr

/-- Shifted uniform slit-plane Stirling bound for $\mathrm{logGamma}(\zeta + 1)$:
`‖TauCeti.logGamma (ζ + 1) - ((ζ + 1/2) log ζ - ζ + log(2π)/2)‖ ≤ 4 / d`. -/
theorem norm_logGamma_add_one_sub_stirling_le_of_dist {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane)
    {d : ℝ} (hd : 0 < d) (hdist : ∀ r : ℝ, r ≤ 0 → d ≤ ‖ζ - (r : ℂ)‖) :
    ‖TauCeti.logGamma (ζ + 1) -
        ((ζ + 1 / 2) * Complex.log ζ - ζ + (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤ 4 / d := by
  have heq : TauCeti.logGamma (ζ + 1) -
      ((ζ + 1 / 2) * Complex.log ζ - ζ + (Real.log (2 * Real.pi) / 2 : ℝ)) =
      TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ := by
    rw [Complex.logGamma_add_one_of_mem_slitPlane hζ, Complex.stirlingApprox_zero]
    ring
  rw [heq]
  exact norm_logGamma_sub_stirling_le_of_dist hζ hd hdist

/-- Sectorial companion bound from `TauCeti.norm_logGamma_sub_stirling_le` /
`Complex.norm_logGamma_sub_stirlingApprox_le` on a closed sector `|ζ.arg| ≤ π - α`
(`0 < α < π`). -/
theorem norm_logGamma_add_one_sub_stirling_le_of_abs_arg_le {ζ : ℂ} {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi) (harg : |ζ.arg| ≤ Real.pi - α) (hζ0 : ζ ≠ 0) :
    ‖TauCeti.logGamma (ζ + 1) -
        ((ζ + 1 / 2) * Complex.log ζ - ζ + (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤
      Complex.stirlingSectorConst 0 α / ‖ζ‖ := by
  have hζ : ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    rw [not_or, not_lt, not_ne_iff] at h
    have harg' : ζ.arg = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne h.1 (fun h0 ↦ hζ0 (Complex.ext h0 h.2)), h.2⟩
    rw [harg', abs_of_pos Real.pi_pos] at harg
    linarith
  have heq : TauCeti.logGamma (ζ + 1) -
      ((ζ + 1 / 2) * Complex.log ζ - ζ + (Real.log (2 * Real.pi) / 2 : ℝ)) =
      TauCeti.logGamma ζ - Complex.stirlingApprox 0 ζ := by
    rw [Complex.logGamma_add_one_of_mem_slitPlane hζ, Complex.stirlingApprox_zero]
    ring
  rw [heq]
  simpa using Complex.norm_logGamma_sub_stirlingApprox_le 0 hα hαπ harg hζ0

/-! ### 2. Holomorphic branches, Stirling action, and logarithmic expansions -/

/-- Macroscopic tiling-action core
$s \log s - (x - w) \log(x - w) - (s - x + w) \log(s - x + w)$. -/
noncomputable def stirlingAction (s : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  (s : ℂ) * Complex.log (s : ℂ) - ((x : ℂ) - w) * Complex.log ((x : ℂ) - w) -
    ((s : ℂ) - (x : ℂ) + w) * Complex.log ((s : ℂ) - (x : ℂ) + w)

/-- Definitional unfolding of `stirlingAction`. -/
lemma stirlingAction_def (s : ℝ) (w : ℂ) (x : ℝ) :
    stirlingAction s w x =
      (s : ℂ) * Complex.log (s : ℂ) - ((x : ℂ) - w) * Complex.log ((x : ℂ) - w) -
        ((s : ℂ) - (x : ℂ) + w) * Complex.log ((s : ℂ) - (x : ℂ) + w) := rfl

/-- Full Stirling logarithmic expansion for $P_{ns}(n w, n x)$. -/
noncomputable def stirlingLogP (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) : ℂ :=
  (n : ℂ) * stirlingAction s w x +
    (1 / 2 : ℂ) * (Complex.log (s : ℂ) - Complex.log ((x : ℂ) - w) -
      Complex.log ((s : ℂ) - (x : ℂ) + w)) -
    (1 / 2 : ℂ) * ((Real.log (2 * Real.pi * n) : ℝ) : ℂ)

/-- Definitional unfolding of `stirlingLogP`. -/
lemma stirlingLogP_def (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) :
    stirlingLogP s w x n =
      (n : ℂ) * stirlingAction s w x +
        (1 / 2 : ℂ) * (Complex.log (s : ℂ) - Complex.log ((x : ℂ) - w) -
          Complex.log ((s : ℂ) - (x : ℂ) + w)) -
        (1 / 2 : ℂ) * ((Real.log (2 * Real.pi * n) : ℝ) : ℂ) := rfl

/-- Full Stirling logarithmic expansion for $Q_{nt}(n z, n y)$. -/
noncomputable def stirlingLogQ (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) : ℂ :=
  -(n : ℂ) * stirlingAction t z y +
    (1 / 2 : ℂ) * (Complex.log (t : ℂ) - Complex.log ((y : ℂ) - z) -
      Complex.log ((t : ℂ) - (y : ℂ) + z)) +
    (1 / 2 : ℂ) * ((Real.log (2 * Real.pi / n) : ℝ) : ℂ)

/-- Definitional unfolding of `stirlingLogQ`. -/
lemma stirlingLogQ_def (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) :
    stirlingLogQ t z y n =
      -(n : ℂ) * stirlingAction t z y +
        (1 / 2 : ℂ) * (Complex.log (t : ℂ) - Complex.log ((y : ℂ) - z) -
          Complex.log ((t : ℂ) - (y : ℂ) + z)) +
        (1 / 2 : ℂ) * ((Real.log (2 * Real.pi / n) : ℝ) : ℂ) := rfl

/-- Holomorphic slit-plane branch of $\ln P_{n s}(n w, n x)$ using `TauCeti.logGamma`. -/
noncomputable def logGammaKernelP (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) : ℂ :=
  TauCeti.logGamma ((n : ℂ) * (s : ℂ) + 1) -
    TauCeti.logGamma ((n : ℂ) * ((x : ℂ) - w) + 1) -
    TauCeti.logGamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1)

/-- Definitional unfolding of `logGammaKernelP`. -/
lemma logGammaKernelP_def (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) :
    logGammaKernelP s w x n =
      TauCeti.logGamma ((n : ℂ) * (s : ℂ) + 1) -
        TauCeti.logGamma ((n : ℂ) * ((x : ℂ) - w) + 1) -
        TauCeti.logGamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1) := rfl

/-- Holomorphic slit-plane branch of $\ln Q_{n t}(n z, n y)$ using `TauCeti.logGamma`. -/
noncomputable def logGammaKernelQ (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) : ℂ :=
  TauCeti.logGamma ((n : ℂ) * ((y : ℂ) - z)) +
    TauCeti.logGamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
    TauCeti.logGamma ((n : ℂ) * (t : ℂ))

/-- Definitional unfolding of `logGammaKernelQ`. -/
lemma logGammaKernelQ_def (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) :
    logGammaKernelQ t z y n =
      TauCeti.logGamma ((n : ℂ) * ((y : ℂ) - z)) +
        TauCeti.logGamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
        TauCeti.logGamma ((n : ℂ) * (t : ℂ)) := rfl

/-- Real-parameter Gamma kernel $P_{n s}(n w, n x)$ for arbitrary $s > 0, n > 0$. -/
noncomputable def realGammaKernelP (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) : ℂ :=
  Complex.Gamma ((n : ℂ) * (s : ℂ) + 1) /
    (Complex.Gamma ((n : ℂ) * ((x : ℂ) - w) + 1) *
      Complex.Gamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1))

/-- Definitional unfolding of `realGammaKernelP`. -/
lemma realGammaKernelP_def (s : ℝ) (w : ℂ) (x : ℝ) (n : ℝ) :
    realGammaKernelP s w x n =
      Complex.Gamma ((n : ℂ) * (s : ℂ) + 1) /
        (Complex.Gamma ((n : ℂ) * ((x : ℂ) - w) + 1) *
          Complex.Gamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1)) := rfl

/-- Real-parameter Gamma kernel $Q_{n t}(n z, n y)$ for arbitrary $t > 0, n > 0$. -/
noncomputable def realGammaKernelQ (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) : ℂ :=
  Complex.Gamma ((n : ℂ) * ((y : ℂ) - z)) *
    Complex.Gamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) /
    Complex.Gamma ((n : ℂ) * (t : ℂ))

/-- Definitional unfolding of `realGammaKernelQ`. -/
lemma realGammaKernelQ_def (t : ℝ) (z : ℂ) (y : ℝ) (n : ℝ) :
    realGammaKernelQ t z y n =
      Complex.Gamma ((n : ℂ) * ((y : ℂ) - z)) *
        Complex.Gamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) /
        Complex.Gamma ((n : ℂ) * (t : ℂ)) := rfl

@[simp, grind =]
lemma realGammaKernelP_zero_time (x n : ℝ) :
    realGammaKernelP 0 (x : ℂ) x n = 1 := by
  simp [realGammaKernelP_def]

@[simp, grind =]
lemma realGammaKernelQ_zero_time (z : ℂ) (y n : ℝ) :
    realGammaKernelQ 0 z y n = 0 := by
  simp [realGammaKernelQ_def]

@[simp, grind =]
lemma realGammaKernelQ_on_cut_right (t y n : ℝ) :
    realGammaKernelQ t (y : ℂ) y n = 0 := by
  simp [realGammaKernelQ_def]

@[simp, grind =]
lemma realGammaKernelQ_on_cut_left (t y n : ℝ) :
    realGammaKernelQ t ((y : ℂ) - (t : ℂ)) y n = 0 := by
  simp [realGammaKernelQ_def]

/-- When $n s = ns \in \mathbb{N}$, `realGammaKernelP` coincides with `gammaKernelP ns (n w) (n x)`.
-/
lemma realGammaKernelP_eq_gammaKernelP {ns : ℕ} {s n x : ℝ} (hs : n * s = ns) (w : ℂ) :
    realGammaKernelP s w x n = gammaKernelP ns ((n : ℂ) * w) ((n : ℂ) * x) := by
  rw [realGammaKernelP_def, gammaKernelP_def]
  have h1 : (n : ℂ) * (s : ℂ) = (ns : ℂ) := by exact_mod_cast hs
  have h2 : (n : ℂ) * ((x : ℂ) - w) = (n : ℂ) * (x : ℂ) - (n : ℂ) * w := by ring
  have h3 : (n : ℂ) * ((s : ℂ) - (x : ℂ) + w) = (n : ℂ) * w - ((n : ℂ) * (x : ℂ) - (ns : ℂ)) := by
    rw [← h1]; ring
  rw [h1, h2, h3]

/-- When $n t = nt \in \mathbb{N}$, `realGammaKernelQ` coincides with `gammaKernelQ nt (n z) (n y)`.
-/
lemma realGammaKernelQ_eq_gammaKernelQ {nt : ℕ} {t n y : ℝ} (ht : n * t = nt) (z : ℂ) :
    realGammaKernelQ t z y n = gammaKernelQ nt ((n : ℂ) * z) ((n : ℂ) * y) := by
  rw [realGammaKernelQ_def, gammaKernelQ_def]
  have h1 : (n : ℂ) * (t : ℂ) = (nt : ℂ) := by exact_mod_cast ht
  have h2 : (n : ℂ) * ((y : ℂ) - z) = (n : ℂ) * (y : ℂ) - (n : ℂ) * z := by ring
  have h3 : (n : ℂ) * ((t : ℂ) - (y : ℂ) + z) = (n : ℂ) * z - ((n : ℂ) * (y : ℂ) - (nt : ℂ)) := by
    rw [← h1]; ring
  rw [h1, h2, h3]

private lemma slitPlane_and_dist_of_cut_sep {s x δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    ((x : ℂ) - w ∈ Complex.slitPlane ∧ ∀ r : ℝ, r ≤ 0 → δ ≤ ‖((x : ℂ) - w) - (r : ℂ)‖) ∧
      ((s : ℂ) - (x : ℂ) + w ∈ Complex.slitPlane ∧
        ∀ r : ℝ, r ≤ 0 → δ ≤ ‖((s : ℂ) - (x : ℂ) + w) - (r : ℂ)‖) := by
  have hd1 : ∀ r : ℝ, r ≤ 0 → δ ≤ ‖((x : ℂ) - w) - (r : ℂ)‖ := fun r hr ↦ by
    have h1 := hw (x - r) (Or.inr (by linarith))
    have heq : ‖w - ((x - r : ℝ) : ℂ)‖ = ‖((x : ℂ) - w) - (r : ℂ)‖ := by
      rw [← norm_neg]; congr 1; push_cast; ring
    rwa [← heq]
  have hd2 : ∀ r : ℝ, r ≤ 0 → δ ≤ ‖((s : ℂ) - (x : ℂ) + w) - (r : ℂ)‖ := fun r hr ↦ by
    have h1 := hw (x - s + r) (Or.inl (by linarith))
    have heq : ‖w - ((x - s + r : ℝ) : ℂ)‖ = ‖((s : ℂ) - (x : ℂ) + w) - (r : ℂ)‖ := by
      congr 1; push_cast; ring
    rwa [← heq]
  have hslit : ∀ {u : ℂ}, (∀ r : ℝ, r ≤ 0 → δ ≤ ‖u - (r : ℂ)‖) → u ∈ Complex.slitPlane :=
    fun {u} hu ↦ by
      rw [Complex.mem_slitPlane_iff]
      by_contra hnot
      rw [not_or, not_lt, not_ne_iff] at hnot
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [hnot.2])
      have hbad := hu u.re hnot.1
      rw [← hu_eq, sub_self, norm_zero] at hbad
      linarith
  exact ⟨⟨hslit hd1, hd1⟩, ⟨hslit hd2, hd2⟩⟩

private lemma scale_slitPlane_and_dist {n δ : ℝ} (hn : 0 < n) (_hδ : 0 < δ) {u : ℂ}
    (hu : u ∈ Complex.slitPlane) (hdist : ∀ r : ℝ, r ≤ 0 → δ ≤ ‖u - (r : ℂ)‖) :
    (n : ℂ) * u ∈ Complex.slitPlane ∧ (n : ℂ) * u + 1 ∈ Complex.slitPlane ∧
      ∀ r : ℝ, r ≤ 0 → n * δ ≤ ‖(n : ℂ) * u - (r : ℂ)‖ := by
  have h1 : (n : ℂ) * u ∈ Complex.slitPlane := TauCeti.ofReal_mul_mem_slitPlane hn hu
  have h2 : (n : ℂ) * u + 1 ∈ Complex.slitPlane := by
    simpa only [add_comm, Complex.ofReal_one] using
      TauCeti.ofReal_add_mem_slitPlane h1 zero_le_one
  refine ⟨h1, h2, fun r hr ↦ ?_⟩
  have hrn : r / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr hn.le
  have hsub : (n : ℂ) * u - (r : ℂ) = (n : ℂ) * (u - ((r / n : ℝ) : ℂ)) := by
    push_cast; field_simp [hn.ne']
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_left (hdist (r / n) hrn) hn.le

private lemma log_ofReal_mul_eq {n : ℝ} (hn : 0 < n) {u : ℂ} (hu : u ≠ 0) :
    Complex.log ((n : ℂ) * u) = (Real.log n : ℂ) + Complex.log u := by
  have harg : ((n : ℂ) * u).arg = u.arg := Complex.arg_real_mul u hn
  apply Complex.ext
  · simp [Complex.log_re, Real.norm_of_nonneg hn.le,
      Real.log_mul hn.ne' (norm_ne_zero_iff.mpr hu)]
  · simp [Complex.log_im, harg]

/-- Exponentiating `logGammaKernelP` recovers `realGammaKernelP` on the cut-separated domain. -/
theorem exp_logGammaKernelP {s n x δ : ℝ} (hs : 0 < s) (hn : 0 < n) (hδ : 0 < δ) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    Complex.exp (logGammaKernelP s w x n) = realGammaKernelP s w x n := by
  obtain ⟨⟨hu1, hd1⟩, ⟨hu2, hd2⟩⟩ := slitPlane_and_dist_of_cut_sep hδ hw
  have hs_slit : (n : ℂ) * (s : ℂ) + 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_mem_slitPlane]
    positivity
  have h1 := (scale_slitPlane_and_dist hn hδ hu1 hd1).2.1
  have h2 := (scale_slitPlane_and_dist hn hδ hu2 hd2).2.1
  rw [logGammaKernelP_def, realGammaKernelP_def, Complex.exp_sub, Complex.exp_sub,
    TauCeti.exp_logGamma hs_slit, TauCeti.exp_logGamma h1, TauCeti.exp_logGamma h2,
    div_div]

/-- Exponentiating `logGammaKernelP` recovers `gammaKernelP ns (n w) (n x)` when `n * s = ns`. -/
theorem exp_logGammaKernelP_eq_gammaKernelP {ns : ℕ} {s n x δ : ℝ} (hs : 0 < s) (hn : 0 < n)
    (hδ : 0 < δ) (hns : n * s = ns) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    Complex.exp (logGammaKernelP s w x n) = gammaKernelP ns ((n : ℂ) * w) ((n : ℂ) * x) := by
  rw [exp_logGammaKernelP hs hn hδ hw, realGammaKernelP_eq_gammaKernelP hns]

/-- Exponentiating `logGammaKernelQ` recovers `realGammaKernelQ` on the cut-separated domain. -/
theorem exp_logGammaKernelQ {t n y δ : ℝ} (ht : 0 < t) (hn : 0 < n) (hδ : 0 < δ) {z : ℂ}
    (hz : ∀ r : ℝ, r ≤ y - t ∨ y ≤ r → δ ≤ ‖z - (r : ℂ)‖) :
    Complex.exp (logGammaKernelQ t z y n) = realGammaKernelQ t z y n := by
  obtain ⟨⟨hu1, hd1⟩, ⟨hu2, hd2⟩⟩ := slitPlane_and_dist_of_cut_sep hδ hz
  have ht_slit : (n : ℂ) * (t : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_mul, Complex.ofReal_mem_slitPlane]
    positivity
  have h1 := (scale_slitPlane_and_dist hn hδ hu1 hd1).1
  have h2 := (scale_slitPlane_and_dist hn hδ hu2 hd2).1
  rw [logGammaKernelQ_def, realGammaKernelQ_def, Complex.exp_sub, Complex.exp_add,
    TauCeti.exp_logGamma h1, TauCeti.exp_logGamma h2, TauCeti.exp_logGamma ht_slit]

/-- Exponentiating `logGammaKernelQ` recovers `gammaKernelQ nt (n z) (n y)` when `n * t = nt`. -/
theorem exp_logGammaKernelQ_eq_gammaKernelQ {nt : ℕ} {t n y δ : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hδ : 0 < δ) (hnt : n * t = nt) {z : ℂ}
    (hz : ∀ r : ℝ, r ≤ y - t ∨ y ≤ r → δ ≤ ‖z - (r : ℂ)‖) :
    Complex.exp (logGammaKernelQ t z y n) = gammaKernelQ nt ((n : ℂ) * z) ((n : ℂ) * y) := by
  rw [exp_logGammaKernelQ ht hn hδ hz, realGammaKernelQ_eq_gammaKernelQ hnt]

/-- Exponentiating `stirlingLogP` yields the explicit prefactor
`s^{1/2} / ((2πn)^{1/2} (x - w)^{1/2} (s - x + w)^{1/2}) * exp(n * stirlingAction s w x)`. -/
theorem exp_stirlingLogP {s n x δ : ℝ} (hs : 0 < s) (hn : 0 < n) (hδ : 0 < δ) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    Complex.exp (stirlingLogP s w x n) =
      ((s : ℂ) ^ (1 / 2 : ℂ) /
        (((2 * Real.pi * n : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ((x : ℂ) - w) ^ (1 / 2 : ℂ) *
          ((s : ℂ) - (x : ℂ) + w) ^ (1 / 2 : ℂ))) *
        Complex.exp ((n : ℂ) * stirlingAction s w x) := by
  obtain ⟨⟨hu1, _⟩, ⟨hu2, _⟩⟩ := slitPlane_and_dist_of_cut_sep hδ hw
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hu1_ne : (x : ℂ) - w ≠ 0 := Complex.slitPlane_ne_zero hu1
  have hu2_ne : (s : ℂ) - (x : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero hu2
  have h2pn_pos : 0 < 2 * Real.pi * n := by positivity
  have h2pn_ne : ((2 * Real.pi * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pn_pos.ne'
  rw [stirlingLogP_def, Complex.exp_sub, Complex.exp_add, Complex.ofReal_log h2pn_pos.le]
  have hpow : ∀ {a : ℂ}, a ≠ 0 → Complex.exp ((1 / 2 : ℂ) * Complex.log a) = a ^ (1 / 2 : ℂ) :=
    fun {a} ha ↦ by rw [Complex.cpow_def_of_ne_zero ha, mul_comm]
  simp only [mul_sub, Complex.exp_sub, hpow hs0, hpow hu1_ne, hpow hu2_ne, hpow h2pn_ne]
  have h0 : ((s : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs0)
  have h1 : (((x : ℂ) - w) ^ (1 / 2 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu1_ne)
  have h2 : (((s : ℂ) - (x : ℂ) + w) ^ (1 / 2 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hu2_ne)
  have h3 : (((2 * Real.pi * n : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pn_ne)
  field_simp [h0, h1, h2, h3]

/-- **Logarithmic Stirling asymptotic for $P_{ns}(nw, nx)$**:
for $n > 0, s > 0, \delta > 0$ separating $w$ from $(-\infty, x - s] \cup [x, \infty)$,
`‖logGammaKernelP s w x n - stirlingLogP s w x n‖ ≤ 4 / (n * s) + 8 / (n * δ)`. -/
theorem norm_logGammaKernelP_sub_stirlingLogP_le {s n x δ : ℝ} (hs : 0 < s) (hn : 0 < n)
    (hδ : 0 < δ) {w : ℂ} (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    ‖logGammaKernelP s w x n - stirlingLogP s w x n‖ ≤ 4 / (n * s) + 8 / (n * δ) := by
  obtain ⟨⟨hu1, hd1⟩, ⟨hu2, hd2⟩⟩ := slitPlane_and_dist_of_cut_sep hδ hw
  have hs_slit : (s : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hs
  have hds : ∀ r : ℝ, r ≤ 0 → s ≤ ‖(s : ℂ) - (r : ℂ)‖ := fun r hr ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨hns_slit, _, hns_d⟩ := scale_slitPlane_and_dist hn hs hs_slit hds
  obtain ⟨h1_slit, _, h1_d⟩ := scale_slitPlane_and_dist hn hδ hu1 hd1
  obtain ⟨h2_slit, _, h2_d⟩ := scale_slitPlane_and_dist hn hδ hu2 hd2
  let M : ℂ → ℂ := fun ζ ↦ (ζ + 1 / 2) * Complex.log ζ - ζ + (Real.log (2 * Real.pi) / 2 : ℝ)
  have hEs := norm_logGamma_add_one_sub_stirling_le_of_dist hns_slit (mul_pos hn hs) hns_d
  have hE1 := norm_logGamma_add_one_sub_stirling_le_of_dist h1_slit (mul_pos hn hδ) h1_d
  have hE2 := norm_logGamma_add_one_sub_stirling_le_of_dist h2_slit (mul_pos hn hδ) h2_d
  have hM_alg : M ((n : ℂ) * (s : ℂ)) - M ((n : ℂ) * ((x : ℂ) - w)) -
      M ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w)) = stirlingLogP s w x n := by
    have hlog_s := log_ofReal_mul_eq hn (Complex.ofReal_ne_zero.mpr hs.ne')
    have hlog_1 := log_ofReal_mul_eq hn (Complex.slitPlane_ne_zero hu1)
    have hlog_2 := log_ofReal_mul_eq hn (Complex.slitPlane_ne_zero hu2)
    have hlog_2pn : Real.log (2 * Real.pi * n) = Real.log (2 * Real.pi) + Real.log n :=
      Real.log_mul (by positivity) hn.ne'
    dsimp [M]
    rw [hlog_s, hlog_1, hlog_2, stirlingLogP_def, stirlingAction_def, hlog_2pn]
    push_cast; ring
  have hdiff : logGammaKernelP s w x n - stirlingLogP s w x n =
      (TauCeti.logGamma ((n : ℂ) * (s : ℂ) + 1) - M ((n : ℂ) * (s : ℂ))) -
      (TauCeti.logGamma ((n : ℂ) * ((x : ℂ) - w) + 1) - M ((n : ℂ) * ((x : ℂ) - w))) -
      (TauCeti.logGamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1) -
        M ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w))) := by
    rw [← hM_alg, logGammaKernelP_def]; ring
  rw [hdiff]
  calc ‖_‖ ≤ ‖TauCeti.logGamma ((n : ℂ) * (s : ℂ) + 1) - M ((n : ℂ) * (s : ℂ)) -
          (TauCeti.logGamma ((n : ℂ) * ((x : ℂ) - w) + 1) - M ((n : ℂ) * ((x : ℂ) - w)))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1) -
          M ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w))‖ := norm_sub_le _ _
    _ ≤ ‖TauCeti.logGamma ((n : ℂ) * (s : ℂ) + 1) - M ((n : ℂ) * (s : ℂ))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * ((x : ℂ) - w) + 1) - M ((n : ℂ) * ((x : ℂ) - w))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w) + 1) -
          M ((n : ℂ) * ((s : ℂ) - (x : ℂ) + w))‖ :=
        add_le_add_left (norm_sub_le _ _) _
    _ ≤ 4 / (n * s) + 4 / (n * δ) + 4 / (n * δ) :=
        add_le_add (add_le_add hEs hE1) hE2
    _ = 4 / (n * s) + 8 / (n * δ) := by ring

/-- **Logarithmic Stirling asymptotic for $Q_{nt}(nz, ny)$**:
for $n > 0, t > 0, \delta > 0$ separating $z$ from $(-\infty, y - t] \cup [y, \infty)$,
`‖logGammaKernelQ t z y n - stirlingLogQ t z y n‖ ≤ 4 / (n * t) + 8 / (n * δ)`. -/
theorem norm_logGammaKernelQ_sub_stirlingLogQ_le {t n y δ : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hδ : 0 < δ) {z : ℂ} (hz : ∀ r : ℝ, r ≤ y - t ∨ y ≤ r → δ ≤ ‖z - (r : ℂ)‖) :
    ‖logGammaKernelQ t z y n - stirlingLogQ t z y n‖ ≤ 4 / (n * t) + 8 / (n * δ) := by
  obtain ⟨⟨hu1, hd1⟩, ⟨hu2, hd2⟩⟩ := slitPlane_and_dist_of_cut_sep hδ hz
  have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have hdt : ∀ r : ℝ, r ≤ 0 → t ≤ ‖(t : ℂ) - (r : ℂ)‖ := fun r hr ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨hnt_slit, _, hnt_d⟩ := scale_slitPlane_and_dist hn ht ht_slit hdt
  obtain ⟨h1_slit, _, h1_d⟩ := scale_slitPlane_and_dist hn hδ hu1 hd1
  obtain ⟨h2_slit, _, h2_d⟩ := scale_slitPlane_and_dist hn hδ hu2 hd2
  have hEt := norm_logGamma_sub_stirling_le_of_dist hnt_slit (mul_pos hn ht) hnt_d
  have hE1 := norm_logGamma_sub_stirling_le_of_dist h1_slit (mul_pos hn hδ) h1_d
  have hE2 := norm_logGamma_sub_stirling_le_of_dist h2_slit (mul_pos hn hδ) h2_d
  have hM_alg : Complex.stirlingApprox 0 ((n : ℂ) * ((y : ℂ) - z)) +
      Complex.stirlingApprox 0 ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
      Complex.stirlingApprox 0 ((n : ℂ) * (t : ℂ)) = stirlingLogQ t z y n := by
    have hlog_t := log_ofReal_mul_eq hn (Complex.ofReal_ne_zero.mpr ht.ne')
    have hlog_1 := log_ofReal_mul_eq hn (Complex.slitPlane_ne_zero hu1)
    have hlog_2 := log_ofReal_mul_eq hn (Complex.slitPlane_ne_zero hu2)
    have hlog_2pn : Real.log (2 * Real.pi / n) = Real.log (2 * Real.pi) - Real.log n :=
      Real.log_div (by positivity) hn.ne'
    simp only [Complex.stirlingApprox_zero, hlog_t, hlog_1, hlog_2, stirlingLogQ_def,
      stirlingAction_def, hlog_2pn]
    push_cast; ring
  have hdiff : logGammaKernelQ t z y n - stirlingLogQ t z y n =
      (TauCeti.logGamma ((n : ℂ) * ((y : ℂ) - z)) -
        Complex.stirlingApprox 0 ((n : ℂ) * ((y : ℂ) - z))) +
      (TauCeti.logGamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
        Complex.stirlingApprox 0 ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z))) -
      (TauCeti.logGamma ((n : ℂ) * (t : ℂ)) - Complex.stirlingApprox 0 ((n : ℂ) * (t : ℂ))) := by
    rw [← hM_alg, logGammaKernelQ_def]; ring
  rw [hdiff]
  calc ‖_‖ ≤ ‖TauCeti.logGamma ((n : ℂ) * ((y : ℂ) - z)) -
          Complex.stirlingApprox 0 ((n : ℂ) * ((y : ℂ) - z)) +
        (TauCeti.logGamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
          Complex.stirlingApprox 0 ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * (t : ℂ)) - Complex.stirlingApprox 0 ((n : ℂ) * (t : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ ‖TauCeti.logGamma ((n : ℂ) * ((y : ℂ) - z)) -
          Complex.stirlingApprox 0 ((n : ℂ) * ((y : ℂ) - z))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z)) -
          Complex.stirlingApprox 0 ((n : ℂ) * ((t : ℂ) - (y : ℂ) + z))‖ +
        ‖TauCeti.logGamma ((n : ℂ) * (t : ℂ)) - Complex.stirlingApprox 0 ((n : ℂ) * (t : ℂ))‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ 4 / (n * δ) + 4 / (n * δ) + 4 / (n * t) := add_le_add (add_le_add hE1 hE2) hEt
    _ = 4 / (n * t) + 8 / (n * δ) := by ring

/-! ### 3. Multiplicative Stirling asymptotics and witnesses -/

/-- **Uniform multiplicative Stirling bound for `realGammaKernelP`**:
whenever $4 / (n s) + 8 / (n \delta) \le 1$,
`‖realGammaKernelP s w x n / Complex.exp (stirlingLogP s w x n) - 1‖ ≤ 8 / (n * s) + 16 / (n * δ)`.
In particular, when $\delta \le s$ and $12 \le \delta n$, the relative error is at most
`24 / (δ * n)`. -/
theorem norm_realGammaKernelP_div_exp_stirlingLogP_sub_one_le {s n x δ : ℝ}
    (hs : 0 < s) (hn : 0 < n) (hδ : 0 < δ) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖)
    (hlarge : 4 / (n * s) + 8 / (n * δ) ≤ 1) :
    ‖realGammaKernelP s w x n / Complex.exp (stirlingLogP s w x n) - 1‖ ≤
      8 / (n * s) + 16 / (n * δ) := by
  set Δ : ℂ := logGammaKernelP s w x n - stirlingLogP s w x n
  have hΔ : ‖Δ‖ ≤ 4 / (n * s) + 8 / (n * δ) :=
    norm_logGammaKernelP_sub_stirlingLogP_le hs hn hδ hw
  have hexp : Complex.exp Δ = realGammaKernelP s w x n / Complex.exp (stirlingLogP s w x n) := by
    rw [show Δ = logGammaKernelP s w x n - stirlingLogP s w x n from rfl,
      Complex.exp_sub, exp_logGammaKernelP hs hn hδ hw]
  rw [← hexp]
  calc ‖Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := Complex.norm_exp_sub_one_le (hΔ.trans hlarge)
    _ ≤ 2 * (4 / (n * s) + 8 / (n * δ)) := by gcongr
    _ = 8 / (n * s) + 16 / (n * δ) := by ring

/-- Specialization of `norm_realGammaKernelP_div_exp_stirlingLogP_sub_one_le` under `δ ≤ s` and
`12 ≤ δ * n`, yielding the uniform `24 / (δ * n)` multiplicative Stirling bound. -/
theorem norm_gammaKernelP_div_exp_stirlingLogP_sub_one_le {ns : ℕ} {s n x δ : ℝ}
    (hs : 0 < s) (hn : 0 < n) (hδ : 0 < δ) (hδs : δ ≤ s) (hns : n * s = ns)
    (hlarge : 12 ≤ δ * n) {w : ℂ}
    (hw : ∀ r : ℝ, r ≤ x - s ∨ x ≤ r → δ ≤ ‖w - (r : ℂ)‖) :
    ‖gammaKernelP ns ((n : ℂ) * w) ((n : ℂ) * x) / Complex.exp (stirlingLogP s w x n) - 1‖ ≤
      24 / (δ * n) := by
  have h_le : 4 / (n * s) + 8 / (n * δ) ≤ 12 / (δ * n) := by
    have h1 : 4 / (n * s) ≤ 4 / (n * δ) := div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hn hδ) (mul_le_mul_of_nonneg_left hδs hn.le)
    linarith [show 4 / (n * δ) + 8 / (n * δ) = 12 / (δ * n) by ring]
  have h12 : 4 / (n * s) + 8 / (n * δ) ≤ 1 := h_le.trans ((div_le_one (mul_pos hδ hn)).mpr hlarge)
  rw [← realGammaKernelP_eq_gammaKernelP hns w]
  exact (norm_realGammaKernelP_div_exp_stirlingLogP_sub_one_le hs hn hδ hw h12).trans (by
    have : 8 / (n * s) + 16 / (n * δ) = 2 * (4 / (n * s) + 8 / (n * δ)) := by ring
    linarith [show 2 * (12 / (δ * n)) = 24 / (δ * n) by ring])

/-- **Uniform multiplicative Stirling bound for `realGammaKernelQ`**:
whenever $4 / (n t) + 8 / (n \delta) \le 1$,
`‖realGammaKernelQ t z y n / exp (stirlingLogQ t z y n) - 1‖ ≤ 8 / (n * t) + 16 / (n * δ)`. -/
theorem norm_realGammaKernelQ_div_exp_stirlingLogQ_sub_one_le {t n y δ : ℝ}
    (ht : 0 < t) (hn : 0 < n) (hδ : 0 < δ) {z : ℂ}
    (hz : ∀ r : ℝ, r ≤ y - t ∨ y ≤ r → δ ≤ ‖z - (r : ℂ)‖)
    (hlarge : 4 / (n * t) + 8 / (n * δ) ≤ 1) :
    ‖realGammaKernelQ t z y n / Complex.exp (stirlingLogQ t z y n) - 1‖ ≤
      8 / (n * t) + 16 / (n * δ) := by
  set Δ : ℂ := logGammaKernelQ t z y n - stirlingLogQ t z y n
  have hΔ : ‖Δ‖ ≤ 4 / (n * t) + 8 / (n * δ) :=
    norm_logGammaKernelQ_sub_stirlingLogQ_le ht hn hδ hz
  have hexp : Complex.exp Δ = realGammaKernelQ t z y n / Complex.exp (stirlingLogQ t z y n) := by
    rw [show Δ = logGammaKernelQ t z y n - stirlingLogQ t z y n from rfl,
      Complex.exp_sub, exp_logGammaKernelQ ht hn hδ hz]
  rw [← hexp]
  calc ‖Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := Complex.norm_exp_sub_one_le (hΔ.trans hlarge)
    _ ≤ 2 * (4 / (n * t) + 8 / (n * δ)) := by gcongr
    _ = 8 / (n * t) + 16 / (n * δ) := by ring

/-- Specialization of `norm_realGammaKernelQ_div_exp_stirlingLogQ_sub_one_le` under `δ ≤ t` and
`12 ≤ δ * n`, yielding the uniform `24 / (δ * n)` multiplicative Stirling bound. -/
theorem norm_gammaKernelQ_div_exp_stirlingLogQ_sub_one_le {nt : ℕ} {t n y δ : ℝ}
    (ht : 0 < t) (hn : 0 < n) (hδ : 0 < δ) (hδt : δ ≤ t) (hnt : n * t = nt)
    (hlarge : 12 ≤ δ * n) {z : ℂ}
    (hz : ∀ r : ℝ, r ≤ y - t ∨ y ≤ r → δ ≤ ‖z - (r : ℂ)‖) :
    ‖gammaKernelQ nt ((n : ℂ) * z) ((n : ℂ) * y) / Complex.exp (stirlingLogQ t z y n) - 1‖ ≤
      24 / (δ * n) := by
  have h_le : 4 / (n * t) + 8 / (n * δ) ≤ 12 / (δ * n) := by
    have h1 : 4 / (n * t) ≤ 4 / (n * δ) := div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hn hδ) (mul_le_mul_of_nonneg_left hδt hn.le)
    linarith [show 4 / (n * δ) + 8 / (n * δ) = 12 / (δ * n) by ring]
  have h12 : 4 / (n * t) + 8 / (n * δ) ≤ 1 := h_le.trans ((div_le_one (mul_pos hδ hn)).mpr hlarge)
  rw [← realGammaKernelQ_eq_gammaKernelQ hnt z]
  exact (norm_realGammaKernelQ_div_exp_stirlingLogQ_sub_one_le ht hn hδ hz h12).trans (by
    have : 8 / (n * t) + 16 / (n * δ) = 2 * (4 / (n * t) + 8 / (n * δ)) := by ring
    linarith [show 2 * (12 / (δ * n)) = 24 / (δ * n) by ring])

/-- Concrete evaluation witness: at `n = 48`, `s = 1`, `x = 1`, `w = (1/2 : ℝ) + (1/2 : ℝ) * I`,
and `δ = 1/2`, all hypotheses hold and the relative multiplicative Stirling error of
`gammaKernelP 48 (48 * w) 48` is at most `1`. -/
theorem concrete_gammaKernelP_stirling_witness :
    let w : ℂ := ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
    ‖gammaKernelP 48 ((48 : ℂ) * w) (48 : ℂ) / Complex.exp (stirlingLogP 1 w 1 48) - 1‖ ≤ 1 := by
  intro w
  have hw : ∀ r : ℝ, r ≤ 1 - 1 ∨ 1 ≤ r → (1 / 2 : ℝ) ≤ ‖w - (r : ℂ)‖ := fun r _ ↦ by
    have him : |(w - (r : ℂ)).im| = 1 / 2 := by simp [w]
    exact him ▸ Complex.abs_im_le_norm (w - (r : ℂ))
  have h := norm_gammaKernelP_div_exp_stirlingLogP_sub_one_le (ns := 48) (s := 1) (n := 48)
    (x := 1) (δ := 1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hw
  simpa using h.trans (by norm_num : (24 : ℝ) / ((1 / 2 : ℝ) * 48) ≤ 1)

/-- Slit-cut sharpness witness: `0 < δ` cannot be dropped in the multiplicative Stirling bounds,
as on the cut `z = (y : ℂ)` (`δ = 0`), `gammaKernelQ nt (n * z) (n * y) = 0` identically for all
`nt ≥ 1` and `n ≥ 1`. -/
theorem gammaKernelQ_eq_zero_on_cut (nt : ℕ) (n y : ℂ) :
    gammaKernelQ nt (n * y) (n * y) = 0 := by
  simp [gammaKernelQ_def]

end Combinatorics.LozengeTiling
