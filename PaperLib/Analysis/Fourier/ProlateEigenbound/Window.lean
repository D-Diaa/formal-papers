module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The $I_{-1/4}$ Radial Window and its Exact Bessel $J_{1/4}$ Fourier Transform

Real-analytic and Fourier-analytic foundations of the compactly supported $I_{-1/4}$ radial
prolate window $\psi_c$ on $[-1, 1]$:

1. **The $I_{-1/4}$ radial window (`Real.besselIWindow`)**: evenness, nonnegativity ($c \ge 0$),
   strict positivity on $(-1, 1)$ ($c > 0$), Bessel identification
   $\psi_c(t) = (1 - t^2)^{-1/8} I_{-1/4}(c\sqrt{1 - t^2})$, continuity on $(-1, 1)$, compact
   support in $[-1, 1]$, and global $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ regularity.
2. **Exact Bessel $J_{1/4}$ Fourier transform (`MeasureTheory.bochnerFourier_besselIWindow_eq`)**:
   $(\mathcal{F}_B \psi_c)(w) = c^{-1/4} (\sqrt{w^2 - c^2})^{-1/4} J_{1/4}(\sqrt{w^2 - c^2})$
   for $c > 0$ and $|w| > c$, via dominated convergence, Poisson's integral, and Fubini
   rearrangement.

## Main declarations

* `Real.besselIWindow`, `Real.besselIWindow_def`, `Real.besselIWindow_apply`,
  `Real.besselIWindow_of_abs_lt_one`, `Real.besselIWindow_eq_zero_of_one_le_abs`,
  `Real.besselIWindow_zero_left`, `Real.besselIWindow_neg`, `Real.even_besselIWindow`.
* `Real.besselIWindow_nonneg`, `Real.besselIWindow_pos`, `Real.besselIWindow_eq_rpow_mul_besselI`,
  `Real.continuousOn_besselIWindow_Ioo`, `Real.hasCompactSupport_besselIWindow`,
  `Real.integrable_besselIWindow`, `Real.memLp_two_besselIWindow`.
* `MeasureTheory.bochnerFourier_besselIWindow_neg`,
  `MeasureTheory.continuous_bochnerFourier_besselIWindow`,
  `MeasureTheory.bochnerFourier_besselIWindow_eq`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real FourierTransform InnerProductSpace

namespace Real

/-! ### Section 1: The $I_{-1/4}$ radial window and its $L^1 \cap L^2$ regularity -/

/-- The compactly supported $I_{-1/4}$ radial window function of bandwidth parameter `c : ℝ`,
equal to `(c / 2)^(-1/4) (1 - t^2)^(-1/4) ₀F̃₁(; 3/4; (c/2)^2 (1 - t^2))` for `|t| < 1` and `0`
for `1 ≤ |t|`. -/
def besselIWindow (c t : ℝ) : ℝ :=
  if |t| < 1 then
    (c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) *
      (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 * (1 - t ^ 2) : ℝ)).re
  else 0

/-- Definitional unfolding of `Real.besselIWindow`. -/
theorem besselIWindow_def (c t : ℝ) :
    besselIWindow c t =
      if |t| < 1 then
        (c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)}
            ((c / 2) ^ 2 * (1 - t ^ 2) : ℝ)).re
      else 0 := by unfold besselIWindow; rfl

/-- Pointwise evaluation formula for `Real.besselIWindow`. -/
theorem besselIWindow_apply (c t : ℝ) :
    besselIWindow c t =
      if |t| < 1 then
        (c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)}
            ((c / 2) ^ 2 * (1 - t ^ 2) : ℝ)).re
      else 0 := by unfold besselIWindow; rfl

/-- Evaluation of `Real.besselIWindow` inside `|t| < 1`. -/
theorem besselIWindow_of_abs_lt_one {c t : ℝ} (ht : |t| < 1) :
    besselIWindow c t =
      (c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) *
        (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 * (1 - t ^ 2) : ℝ)).re := by
  rw [besselIWindow_def, ite_eq_left ht]

/-- `Real.besselIWindow` vanishes on `1 ≤ |t|`. -/
theorem besselIWindow_eq_zero_of_one_le_abs {c t : ℝ} (ht : 1 ≤ |t|) : besselIWindow c t = 0 := by
  rw [besselIWindow_def, ite_eq_right (not_lt.mpr ht)]

/-- At `c = 0`, `Real.besselIWindow 0` vanishes everywhere by power totalization at `0`. -/
@[simp, grind =]
theorem besselIWindow_zero_left (t : ℝ) : besselIWindow 0 t = 0 := by
  by_cases ht : |t| < 1
  · rw [besselIWindow_of_abs_lt_one ht, zero_div, zero_rpow (by norm_num), zero_mul, zero_mul]
  · exact besselIWindow_eq_zero_of_one_le_abs (not_lt.mp ht)

/-- Symmetry `besselIWindow c (-t) = besselIWindow c t`. -/
@[simp]
theorem besselIWindow_neg (c t : ℝ) : besselIWindow c (-t) = besselIWindow c t := by
  simp only [besselIWindow_def, abs_neg, neg_sq]

/-- `Real.besselIWindow c` is an even function on `ℝ`. -/
theorem even_besselIWindow (c : ℝ) : Function.Even (besselIWindow c) :=
  fun t ↦ besselIWindow_neg c t

private lemma regularizedHGFun_three_fourths_pos {y : ℝ} (hy : 0 ≤ y) :
    0 < (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} y).re := by
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4) y
  have h0 : 0 < y ^ 0 / (((0 : ℕ)! : ℝ) * Real.Gamma ((3 / 4 : ℝ) + ((0 : ℕ) : ℝ))) := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4); positivity
  refine lt_of_lt_of_le h0 (le_hasSum hs 0 fun k _ ↦ ?_)
  have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < 3 / 4 + k)
  positivity

private lemma regularizedHGFun_three_fourths_le_of_le {y M : ℝ} (hy : 0 ≤ y) (hyM : y ≤ M) :
    (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} y).re ≤
      (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} M).re := by
  have hsy := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4) y
  have hsM := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4) M
  rw [← hsy.tsum_eq, ← hsM.tsum_eq]
  refine hsy.summable.tsum_le_tsum (fun k ↦ ?_) hsM.summable
  have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < 3 / 4 + k)
  gcongr

/-- Nonnegativity `0 ≤ besselIWindow c t` for `0 ≤ c`. -/
theorem besselIWindow_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 0 ≤ besselIWindow c t := by
  by_cases ht : |t| < 1
  · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    rw [besselIWindow_of_abs_lt_one ht]
    exact mul_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg h1t _))
      (regularizedHGFun_three_fourths_pos (mul_nonneg (sq_nonneg _) h1t)).le
  · rw [besselIWindow_eq_zero_of_one_le_abs (not_lt.mp ht)]

/-- Strict positivity `0 < besselIWindow c t` for `0 < c` and `|t| < 1`. -/
theorem besselIWindow_pos {c t : ℝ} (hc : 0 < c) (ht : |t| < 1) : 0 < besselIWindow c t := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  rw [besselIWindow_of_abs_lt_one ht]
  exact mul_pos (mul_pos (rpow_pos_of_pos (half_pos hc) _) (rpow_pos_of_pos h1t _))
    (regularizedHGFun_three_fourths_pos (mul_nonneg (sq_nonneg _) h1t.le))

/-- Exact modified-Bessel identification on `|t| < 1` for `0 < c`:
`besselIWindow c t = (1 - t^2)^(-1/8) * Real.besselI (-1/4) (c * √(1 - t^2))`. -/
theorem besselIWindow_eq_rpow_mul_besselI {c t : ℝ} (hc : 0 < c) (ht : |t| < 1) :
    besselIWindow c t =
      (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * Real.besselI (-1 / 4) (c * Real.sqrt (1 - t ^ 2)) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  have harg : (c * Real.sqrt (1 - t ^ 2) / 2) ^ 2 = (c / 2) ^ 2 * (1 - t ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt h1t.le]; ring
  have hpow1 : (c * Real.sqrt (1 - t ^ 2) / 2) ^ (-1 / 4 : ℝ) =
      (c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) := by
    rw [show c * Real.sqrt (1 - t ^ 2) / 2 = (c / 2) * Real.sqrt (1 - t ^ 2) by ring,
      Real.mul_rpow (half_pos hc).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul h1t.le, show (1 / 2 : ℝ) * (-1 / 4) = -(1 / 8) by norm_num, neg_div]
  have hpow2 : (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) =
      (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add h1t, show -(1 / 8 : ℝ) + -(1 / 8) = -(1 / 4) by norm_num]
  rw [besselIWindow_of_abs_lt_one ht, Real.besselI_eq_rpow_mul, harg,
    show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, hpow1, ← hpow2]; ring

/-- Continuity of `Real.besselIWindow c` on `(-1, 1)` for every `c : ℝ`. -/
theorem continuousOn_besselIWindow_Ioo (c : ℝ) : ContinuousOn (besselIWindow c) (Set.Ioo (-1) 1) :=
  ContinuousOn.congr ((continuousOn_const.mul fun t ht ↦
      ((continuous_const.sub (continuous_pow 2)).continuousAt.rpow_const
        (by change 1 - t ^ 2 ≠ 0 ∨ _; left; nlinarith [ht.1, ht.2])).continuousWithinAt).mul
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (Continuous.prodMk continuous_const
        (continuous_const.mul (continuous_const.sub (continuous_pow 2))))).continuousOn)
    fun _ ht ↦ besselIWindow_of_abs_lt_one (abs_lt.mpr ht)

/-- Compact support of `Real.besselIWindow c` inside `[-1, 1]` for every `c : ℝ`. -/
theorem hasCompactSupport_besselIWindow (c : ℝ) : HasCompactSupport (besselIWindow c) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun _ ht ↦
    besselIWindow_eq_zero_of_one_le_abs
      (not_lt.mp fun hlt ↦ ht ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩)

private lemma besselIWindow_aestronglyMeasurable (c : ℝ) :
    AEStronglyMeasurable (besselIWindow c) volume := by
  have hind : besselIWindow c = (Set.Ioo (-1 : ℝ) 1).indicator (besselIWindow c) := by
    ext t; by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,
        besselIWindow_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ ht (abs_lt.mp hlt))]
  rw [hind, aestronglyMeasurable_indicator_iff measurableSet_Ioo]
  exact (continuousOn_besselIWindow_Ioo c).aestronglyMeasurable measurableSet_Ioo

private lemma norm_besselIWindow_le_on_Ioo (c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖besselIWindow c t‖ ≤
      (|(c / 2) ^ (-(1 / 4 : ℝ))| *
        (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 : ℝ)).re) *
        (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have harg0 : 0 ≤ (c / 2) ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg _) h1t.le
  have hFM := regularizedHGFun_three_fourths_le_of_le harg0
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg t]))
  rw [besselIWindow_of_abs_lt_one (abs_lt.mpr ht), Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h1t _), abs_of_pos (regularizedHGFun_three_fourths_pos harg0)]
  calc |(c / 2) ^ (-(1 / 4 : ℝ))| * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) * _
      ≤ |(c / 2) ^ (-(1 / 4 : ℝ))| * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 : ℝ)).re := by gcongr
    _ = _ := by ring

/-- Global Lebesgue integrability of `Real.besselIWindow c` on `ℝ` for every `c : ℝ`. -/
theorem integrable_besselIWindow (c : ℝ) : Integrable (besselIWindow c) volume := by
  have hw : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) (Set.Ioo (-1) 1) := by
    convert TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 3 / 4) (by norm_num) using 3; norm_num
  have hOn : IntegrableOn (besselIWindow c) (Set.Ioo (-1) 1) :=
    (hw.const_mul _).mono' (besselIWindow_aestronglyMeasurable c).restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact norm_besselIWindow_le_on_Ioo c ht)
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hOn fun _ ht ↦
    besselIWindow_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ ht (abs_lt.mp hlt))

/-- Square-integrability (`MemLp _ 2 volume`) of `Real.besselIWindow c` on `ℝ` for every `c : ℝ`. -/
theorem memLp_two_besselIWindow (c : ℝ) : MemLp (besselIWindow c) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (besselIWindow_aestronglyMeasurable c)).mpr ?_
  have hw : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 1) := by
    convert TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / 2) (by norm_num) using 3; norm_num
  set M := |(c / 2) ^ (-(1 / 4 : ℝ))| *
    (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 : ℝ)).re
  have hOn : IntegrableOn (fun t : ℝ ↦ ‖besselIWindow c t‖ ^ 2) (Set.Ioo (-1) 1) := by
    refine (hw.const_mul (M ^ 2)).mono'
      ((besselIWindow_aestronglyMeasurable c).norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : ((1 - t ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2 = (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; congr 1; norm_num
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_besselIWindow_le_on_Ioo c ht) 2
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hOn fun _ ht ↦ by
    simp [besselIWindow_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ ht (abs_lt.mp hlt))]

end Real

namespace MeasureTheory

/-! ### Section 2: Exact Bessel $J_{1/4}$ Fourier transform of `Real.besselIWindow` -/

/-- Evenness of the Bochner–Fourier transform of `Real.besselIWindow c`. -/
theorem bochnerFourier_besselIWindow_neg (c w : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) (-w) =
      bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w := by
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1; rw [← integral_neg_eq_self]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [Real.besselIWindow_neg, inner_neg_left, inner_neg_right, neg_neg])

/-- Continuity of `w ↦ bochnerFourier (fun t ↦ (Real.besselIWindow c t : ℂ)) w` on `ℝ`. -/
@[fun_prop]
theorem continuous_bochnerFourier_besselIWindow (c : ℝ) :
    Continuous (fun w : ℝ ↦ bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w) := by
  have hint : Integrable (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) volume :=
    (Real.integrable_besselIWindow c).ofReal
  rw [funext (bochnerFourier_eq_smul_fourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)))]
  exact (continuous_const_smul ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)).comp
    (hint.continuous_fourier.comp (continuous_const_smul (2 * Real.pi)⁻¹))

private lemma bessel_quarter_binomial_series_eq {c a : ℝ} (hc : 0 < c) (ha : c < a) :
    ∑' k : ℕ, c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ ((k : ℝ) + 1 / 4))) *
        Real.besselJ ((k : ℝ) + 1 / 4) a =
      c ^ (-(1 / 4 : ℝ)) * (Real.sqrt (a ^ 2 - c ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.besselJ (1 / 4) (Real.sqrt (a ^ 2 - c ^ 2)) := by
  have ha_pos : 0 < a := hc.trans ha
  have hdiff_pos : 0 < a ^ 2 - c ^ 2 := by nlinarith
  set s := Real.sqrt (a ^ 2 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hs_sq : s ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt hdiff_pos.le
  obtain ⟨Mγ, hMγ⟩ := Real.exists_abs_inv_Gamma_le (5 / 4 : ℝ)
  let G : ℕ → ℕ → ℝ := fun n k ↦ if k ≤ n then
    c ^ (-(1 / 4 : ℝ)) * ((-1 : ℝ) ^ (n - k) * c ^ (2 * k) * a ^ (2 * (n - k))) /
      (2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) *
        Real.Gamma ((n : ℝ) + 5 / 4)) else 0
  have hG_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖G p.1 p.2‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        dsimp only [G]
        rw [ite_eq_right fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)), norm_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((Real.summable_pow_div_factorial ((c ^ 2 + a ^ 2) / 4))).mul_left
          (c ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Mγ))
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        dsimp only [G]
        rw [ite_eq_right fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)), norm_zero]]
      have hgam_pos : 0 < Real.Gamma ((n : ℝ) + 5 / 4) := Real.Gamma_pos_of_pos (by positivity)
      have hbinom : ∑ k ∈ Finset.range (n + 1), ‖G n k‖ =
          c ^ (-(1 / 4 : ℝ)) * (c ^ 2 + a ^ 2) ^ n /
            (2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ) * (n ! : ℝ) * Real.Gamma ((n : ℝ) + 5 / 4)) := by
        rw [add_pow, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hden_pos : 0 < 2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ) * (k ! : ℝ) *
            ((n - k)! : ℝ) * Real.Gamma ((n : ℝ) + 5 / 4) := by positivity
        have hnum_abs : |c ^ (-(1 / 4 : ℝ)) * ((-1 : ℝ) ^ (n - k) * c ^ (2 * k) *
            a ^ (2 * (n - k)))| = c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) * a ^ (2 * (n - k))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (Real.rpow_pos_of_pos hc _), abs_of_pos (pow_pos hc _),
            abs_of_pos (pow_pos ha_pos _)]
        dsimp only [G]
        rw [ite_eq_left hkn, Real.norm_eq_abs, abs_div, hnum_abs, abs_of_pos hden_pos,
          Nat.cast_choose ℝ hkn, pow_mul c 2 k, pow_mul a 2 (n - k)]
        field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : ((n - k)! : ℝ) ≠ 0),
          (by positivity : (n ! : ℝ) ≠ 0), hgam_pos.ne',
          (Real.rpow_pos_of_pos two_pos (1 / 4 : ℝ)).ne']
      have hgam_inv : (Real.Gamma ((n : ℝ) + 5 / 4))⁻¹ ≤ Mγ := by
        simpa [abs_of_pos (inv_pos.mpr hgam_pos)] using
          hMγ ((n : ℝ) + 5 / 4) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [hbinom]
      calc _ = (c ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ *
              (Real.Gamma ((n : ℝ) + 5 / 4))⁻¹) *
            ((c ^ 2 + a ^ 2) ^ n / (2 ^ (2 * n) * (n ! : ℝ))) := by ring
        _ ≤ (c ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Mγ) *
              (((c ^ 2 + a ^ 2) / 4) ^ n / (n ! : ℝ)) := by
            rw [← Real.rpow_neg zero_le_two (1 / 4 : ℝ),
              show (2 : ℝ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num, div_pow,
              show (c ^ 2 + a ^ 2) ^ n / 4 ^ n / (n ! : ℝ) =
                (c ^ 2 + a ^ 2) ^ n / (4 ^ n * (n ! : ℝ)) by ring]
            gcongr
  have hG_row (n : ℕ) : Summable (G n) :=
    (hG_norm_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)).of_norm
  have hG_col (k : ℕ) : Summable (fun n ↦ G n k) :=
    (hG_norm_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)).of_norm
  have hrow_eq (n : ℕ) : ∑' k, G n k = (c ^ (-(1 / 4 : ℝ)) * s ^ (-(1 / 4 : ℝ))) *
      ((-1 : ℝ) ^ n * (s / 2) ^ (2 * (n : ℝ) + 1 / 4) /
        ((n ! : ℝ) * Real.Gamma ((n : ℝ) + 1 / 4 + 1))) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      dsimp only [G]; exact ite_eq_right fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    have hgam_pos : 0 < Real.Gamma ((n : ℝ) + 5 / 4) := Real.Gamma_pos_of_pos (by positivity)
    have hbinom : ∑ k ∈ Finset.range (n + 1), G n k =
        c ^ (-(1 / 4 : ℝ)) * (c ^ 2 - a ^ 2) ^ n /
          (2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ) * (n ! : ℝ) * Real.Gamma ((n : ℝ) + 5 / 4)) := by
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [G]
      rw [ite_eq_left hkn, Nat.cast_choose ℝ hkn, show -(a ^ 2) = (-1 : ℝ) * a ^ 2 by ring,
        mul_pow (-1 : ℝ), ← pow_mul c 2 k, ← pow_mul a 2 (n - k)]
      field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : ((n - k)! : ℝ) ≠ 0),
        (by positivity : (n ! : ℝ) ≠ 0), hgam_pos.ne',
        (Real.rpow_pos_of_pos two_pos (1 / 4 : ℝ)).ne']
    have hs_pow : s ^ (-(1 / 4 : ℝ)) * (s / 2) ^ (2 * (n : ℝ) + 1 / 4) =
        s ^ (2 * n) / (2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Real.div_rpow hs_pos.le zero_le_two,
        show (2 : ℝ) * (n : ℝ) + 1 / 4 = ((2 * n : ℕ) : ℝ) + 1 / 4 by push_cast; ring,
        Real.rpow_add hs_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast]
      have hsc : s ^ (-(1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
      calc _ = (s ^ (-(1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ)) *
              (s ^ (2 * n) / (2 ^ (2 * n) * (2 : ℝ) ^ (1 / 4 : ℝ))) := by ring
        _ = _ := by rw [hsc, one_mul]
    rw [hbinom, show c ^ 2 - a ^ 2 = (-1 : ℝ) * s ^ 2 by linarith [hs_sq], mul_pow,
      ← pow_mul s 2 n, show (n : ℝ) + 5 / 4 = (n : ℝ) + 1 / 4 + 1 by ring,
      show c ^ (-(1 / 4 : ℝ)) * s ^ (-(1 / 4 : ℝ)) *
          ((-1 : ℝ) ^ n * (s / 2) ^ (2 * (n : ℝ) + 1 / 4) /
            ((n ! : ℝ) * Real.Gamma ((n : ℝ) + 1 / 4 + 1))) =
        c ^ (-(1 / 4 : ℝ)) * ((-1 : ℝ) ^ n * (s ^ (-(1 / 4 : ℝ)) *
          (s / 2) ^ (2 * (n : ℝ) + 1 / 4))) /
          ((n ! : ℝ) * Real.Gamma ((n : ℝ) + 1 / 4 + 1)) by ring, hs_pow]
    ring
  have hcol_eq (k : ℕ) : ∑' n, G n k =
      c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ ((k : ℝ) + 1 / 4))) *
        Real.besselJ ((k : ℝ) + 1 / 4) a := by
    rw [← (hG_col k).sum_add_tsum_nat_add k, Finset.sum_eq_zero fun n hn ↦ by
      dsimp only [G]; exact ite_eq_right (not_le.mpr (Finset.mem_range.mp hn)), zero_add,
      ← ((Real.hasSum_besselJ ((k : ℝ) + 1 / 4) a).mul_left
        (c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ ((k : ℝ) + 1 / 4))))).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [G]; rw [ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel]
    have ha_pow : (a / 2) ^ (2 * (m : ℝ) + ((k : ℝ) + 1 / 4)) / a ^ ((k : ℝ) + 1 / 4) =
        a ^ (2 * m) / (2 ^ (2 * m + k) * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Real.div_rpow ha_pos.le zero_le_two,
        show 2 * (m : ℝ) + ((k : ℝ) + 1 / 4) = ((2 * m : ℕ) : ℝ) + ((k : ℝ) + 1 / 4) by
          push_cast; ring, Real.rpow_add ha_pos, Real.rpow_natCast,
        show ((2 * m : ℕ) : ℝ) + ((k : ℝ) + 1 / 4) = ((2 * m + k : ℕ) : ℝ) + 1 / 4 by
          push_cast; ring, Real.rpow_add two_pos, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos ha_pos _).ne', (Real.rpow_pos_of_pos two_pos _).ne']
    rw [show ((m + k : ℕ) : ℝ) + 5 / 4 = (m : ℝ) + ((k : ℝ) + 1 / 4) + 1 by push_cast; ring,
      show 2 ^ (2 * (m + k)) = (2 : ℝ) ^ k * 2 ^ (2 * m + k) by
        rw [← pow_add, show k + (2 * m + k) = 2 * (m + k) by omega]]
    calc c ^ (-(1 / 4 : ℝ)) * ((-1 : ℝ) ^ m * c ^ (2 * k) * a ^ (2 * m)) /
          ((2 : ℝ) ^ k * 2 ^ (2 * m + k) * (2 : ℝ) ^ (1 / 4 : ℝ) * (k ! : ℝ) * (m ! : ℝ) *
            Real.Gamma ((m : ℝ) + ((k : ℝ) + 1 / 4) + 1))
        = (c ^ (-(1 / 4 : ℝ)) * c ^ (2 * k) / ((k ! : ℝ) * (m ! : ℝ) *
              Real.Gamma ((m : ℝ) + ((k : ℝ) + 1 / 4) + 1))) *
            ((-1 : ℝ) ^ m * (a ^ (2 * m) / (2 ^ (2 * m + k) * (2 : ℝ) ^ (1 / 4 : ℝ)) / 2 ^ k)) := by
          ring
      _ = _ := by rw [← ha_pow]; ring
  simp_rw [← hcol_eq]
  rw [hG_norm_sum.of_norm.tsum_comm' hG_row hG_col]; simp_rw [hrow_eq]
  exact ((Real.hasSum_besselJ (1 / 4) s).mul_left
    (c ^ (-(1 / 4 : ℝ)) * s ^ (-(1 / 4 : ℝ)))).tsum_eq

private lemma integral_besselIWindow_mul_cos_eq {c a : ℝ} (hc : 0 < c) (ha : c < a) :
    (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ∫ t in (-1 : ℝ)..1, Real.besselIWindow c t * Real.cos (a * t) =
      c ^ (-(1 / 4 : ℝ)) * (Real.sqrt (a ^ 2 - c ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.besselJ (1 / 4) (Real.sqrt (a ^ 2 - c ^ 2)) := by
  have ha_pos : 0 < a := hc.trans ha
  let coeff : ℕ → ℝ := fun k ↦
    (c / 2) ^ (-(1 / 4 : ℝ)) * ((c / 2) ^ (2 * k) / ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 3 / 4)))
  let F : ℕ → ℝ → ℝ := fun k t ↦ coeff k * ((1 - t ^ 2) ^ ((k : ℝ) - 1 / 4) * Real.cos (a * t))
  let bound : ℕ → ℝ → ℝ := fun k t ↦ coeff k * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))
  have hsum_coeff : Summable (fun k : ℕ ↦
      (c / 2) ^ (2 * k) / ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 3 / 4))) :=
    (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4)
      ((c / 2) ^ 2)).summable.congr fun k ↦ by rw [pow_mul, add_comm (3 / 4 : ℝ) (k : ℝ)]
  have hweight_int : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) (Ioo (-1) 1) := by
    convert TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 3 / 4) (by norm_num) using 3; norm_num
  have hdom : HasSum (fun k : ℕ ↦ ∫ t in Ioo (-1 : ℝ) 1, F k t)
      (∫ t in Ioo (-1 : ℝ) 1, Real.besselIWindow c t * Real.cos (a * t)) := by
    refine hasSum_integral_of_dominated_convergence bound (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ ?_
    · exact ((measurable_const.mul
        (((measurable_const.sub (measurable_id.pow_const 2)).pow_const ((k : ℝ) - 1 / 4)).mul
          (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).measurable))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hgam : 0 < Real.Gamma ((k : ℝ) + 3 / 4) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hc_nn : 0 ≤ coeff k := by dsimp [coeff]; positivity
      have hrpow_le : (1 - t ^ 2) ^ ((k : ℝ) - 1 / 4) ≤ (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
        rw [show (k : ℝ) - 1 / 4 = -(1 / 4 : ℝ) + (k : ℝ) by ring, Real.rpow_add h1t0,
          Real.rpow_natCast]
        exact mul_le_of_le_one_right (Real.rpow_nonneg h1t0.le _)
          (pow_le_one₀ h1t0.le (by nlinarith [sq_nonneg t]))
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg h1t0.le _)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.rpow_nonneg h1t0.le _)
        (Real.abs_cos_le_one _)).trans hrpow_le) hc_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
      exact (hsum_coeff.mul_left _).mul_right _
    · have hts : ∑' k, coeff k = (c / 2) ^ (-(1 / 4 : ℝ)) *
          (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 : ℝ)).re := by
        have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4) ((c / 2) ^ 2)
        rw [← (hs.mul_left ((c / 2) ^ (-(1 / 4 : ℝ)))).tsum_eq]
        exact tsum_congr fun k ↦ by dsimp [coeff]; rw [pow_mul, add_comm (3 / 4 : ℝ) (k : ℝ)]
      simpa only [bound, tsum_mul_right, hts] using hweight_int.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4)
        ((c / 2) ^ 2 * (1 - t ^ 2))
      rw [Real.besselIWindow_of_abs_lt_one (abs_lt.mpr ht)]
      refine ((hs.mul_left ((c / 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)))).mul_right
        (Real.cos (a * t))).congr_fun fun k ↦ ?_
      have hpow : (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2) ^ k =
          (1 - t ^ 2) ^ ((k : ℝ) - 1 / 4) := by
        rw [← Real.rpow_natCast (1 - t ^ 2) k, ← Real.rpow_add h1t,
          show -(1 / 4 : ℝ) + k = (k : ℝ) - 1 / 4 by ring]
      dsimp only [F, coeff]; rw [mul_pow, pow_mul, add_comm (3 / 4 : ℝ) (k : ℝ), ← hpow]; ring
  have hterm (k : ℕ) : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ∫ t in Ioo (-1 : ℝ) 1, F k t =
      c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ ((k : ℝ) + 1 / 4))) *
        Real.besselJ ((k : ℝ) + 1 / 4) a := by
    have hpois := Real.besselJ_eq_poisson_integral (ν := (k : ℝ) + 1 / 4) (x := a)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha_pos
    rw [show (k : ℝ) + 1 / 4 + 1 / 2 = (k : ℝ) + 3 / 4 by ring,
      show (k : ℝ) + 1 / 4 - 1 / 2 = (k : ℝ) - 1 / 4 by ring] at hpois
    have hint_eq : ∫ t in Ioo (-1 : ℝ) 1, F k t = coeff k *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((k : ℝ) - 1 / 4) * Real.cos (a * t) := by
      rw [integral_const_mul]; congr 1
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hgam_ne : Real.Gamma ((k : ℝ) + 3 / 4) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have ha2_ne : (a / 2) ^ ((k : ℝ) + 1 / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (half_pos ha_pos) _).ne'
    have hIk : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((k : ℝ) - 1 / 4) * Real.cos (a * t) =
        Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 4) / (a / 2) ^ ((k : ℝ) + 1 / 4) *
          Real.besselJ ((k : ℝ) + 1 / 4) a := by
      field_simp [ha2_ne, hpi_ne, hgam_ne] at hpois ⊢; linarith
    have h2pi_sqrt : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow two_pos.le Real.pi_pos.le, Real.sqrt_eq_rpow, mul_assoc,
        ← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hpow_fac : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (c / 2) ^ (-(1 / 4 : ℝ)) * (c / 2) ^ (2 * k) /
          (a / 2) ^ ((k : ℝ) + 1 / 4) =
        c ^ (-(1 / 4 : ℝ)) * (c ^ (2 * k) / (2 ^ k * a ^ ((k : ℝ) + 1 / 4))) := by
      rw [Real.div_rpow hc.le zero_le_two, div_pow, Real.div_rpow ha_pos.le zero_le_two]
      have h2s : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ *
          (2 : ℝ) ^ ((k : ℝ) + 1 / 4) * (2 ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ := by
        rw [← Real.rpow_neg zero_le_two (-(1 / 4 : ℝ)), neg_neg,
          ← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_neg zero_le_two (2 * k : ℕ),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two k,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      have h2_ne : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h2k_ne : (2 : ℝ) ^ ((k : ℝ) + 1 / 4) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h22k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (c ^ (-(1 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 4 : ℝ))) *
            (c ^ (2 * k) / 2 ^ (2 * k)) / (a ^ ((k : ℝ) + 1 / 4) / (2 : ℝ) ^ ((k : ℝ) + 1 / 4))
          = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ *
              (2 : ℝ) ^ ((k : ℝ) + 1 / 4) * (2 ^ (2 * k))⁻¹) *
              (c ^ (-(1 / 4 : ℝ)) * c ^ (2 * k) / a ^ ((k : ℝ) + 1 / 4)) := by
            field_simp [h2_ne, h2k_ne, h22k_ne, (Real.rpow_pos_of_pos ha_pos _).ne']
        _ = _ := by rw [h2s]; ring
    rw [hint_eq, hIk]
    dsimp only [coeff]
    have hgam_div : Real.Gamma ((k : ℝ) + 3 / 4) / Real.Gamma ((k : ℝ) + 3 / 4) = 1 :=
      div_self hgam_ne
    calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((c / 2) ^ (-(1 / 4 : ℝ)) *
            ((c / 2) ^ (2 * k) / ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 3 / 4))) *
            (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 4) / (a / 2) ^ ((k : ℝ) + 1 / 4) *
              Real.besselJ ((k : ℝ) + 1 / 4) a))
        = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi) *
            ((c / 2) ^ (-(1 / 4 : ℝ)) * (c / 2) ^ (2 * k) / (a / 2) ^ ((k : ℝ) + 1 / 4)) /
            (k ! : ℝ) * (Real.Gamma ((k : ℝ) + 3 / 4) / Real.Gamma ((k : ℝ) + 3 / 4)) *
            Real.besselJ ((k : ℝ) + 1 / 4) a := by ring
      _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (c / 2) ^ (-(1 / 4 : ℝ)) * (c / 2) ^ (2 * k) /
              (a / 2) ^ ((k : ℝ) + 1 / 4)) / (k ! : ℝ) * 1 * Real.besselJ ((k : ℝ) + 1 / 4) a := by
          rw [h2pi_sqrt, hgam_div]; ring
      _ = _ := by rw [hpow_fac]; ring
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    ← (hdom.mul_left ((2 * Real.pi) ^ (-(1 / 2 : ℝ)))).tsum_eq]
  simp_rw [hterm]
  exact bessel_quarter_binomial_series_eq hc ha

/-- **Exact $J_{1/4}$ Fourier transform of `Real.besselIWindow`**: for `0 < c` and `c < |w|`,
`(bochnerFourier (fun t ↦ (Real.besselIWindow c t : ℂ)) w)` equals
`c ^ (-1/4) * (√(w^2 - c^2)) ^ (-1/4) * Real.besselJ (1 / 4) (√(w^2 - c^2))`. -/
theorem bochnerFourier_besselIWindow_eq {c w : ℝ} (hc : 0 < c) (hw : c < |w|) :
    bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w =
      (((c ^ (-(1 / 4 : ℝ)) * (Real.sqrt (w ^ 2 - c ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.besselJ (1 / 4) (Real.sqrt (w ^ 2 - c ^ 2))) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ]
  have hsupp : (fun t : ℝ ↦ Complex.exp (-(⟪t, w⟫_ℝ : ℂ) * Complex.I) •
      (Real.besselIWindow c t : ℂ)) =
      (Icc (-1 : ℝ) 1).indicator fun t : ℝ ↦
        Complex.exp (-((w * t : ℝ) : ℂ) * Complex.I) * (Real.besselIWindow c t : ℂ) := by
    ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem ht, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    · rw [indicator_of_notMem ht, Real.besselIWindow_eq_zero_of_one_le_abs
        (not_le.mp (fun h ↦ ht (abs_le.mp h))).le, Complex.ofReal_zero, smul_zero]
  rw [hsupp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let gEven : ℝ → ℝ := fun t ↦ Real.besselIWindow c t * Real.cos (w * t)
  let gOdd : ℝ → ℝ := fun t ↦ Real.besselIWindow c t * Real.sin (w * t)
  have hgEven_int : Integrable gEven volume := ((Real.integrable_besselIWindow c).bdd_mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).congr
    (.of_forall fun _ ↦ mul_comm _ _)
  have hgOdd_int : Integrable gOdd volume := ((Real.integrable_besselIWindow c).bdd_mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).congr
    (.of_forall fun _ ↦ mul_comm _ _)
  simp_rw [show ∀ t : ℝ,
      Complex.exp (-((w * t : ℝ) : ℂ) * Complex.I) * (Real.besselIWindow c t : ℂ) =
        (gEven t : ℂ) - Complex.I * (gOdd t : ℂ) from fun t ↦ by
    rw [show -((w * t : ℝ) : ℂ) * Complex.I = ((-(w * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    dsimp only [gEven, gOdd]; push_cast; ring]
  have hEvenC : IntervalIntegrable (fun t : ℝ ↦ (gEven t : ℂ)) volume (-1) 1 :=
    hgEven_int.ofReal.intervalIntegrable
  have hOddC : IntervalIntegrable (fun t : ℝ ↦ Complex.I * (gOdd t : ℂ)) volume (-1) 1 :=
    (hgOdd_int.ofReal.const_mul Complex.I).intervalIntegrable
  rw [intervalIntegral.integral_sub hEvenC hOddC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd_zero : ∫ t in (-1 : ℝ)..1, gOdd t = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) gOdd
    rw [neg_neg] at hcomp
    simp_rw [show ∀ t : ℝ, gOdd (-t) = -gOdd t from fun t ↦ by
      dsimp only [gOdd]; rw [Real.besselIWindow_neg, mul_neg, Real.sin_neg, mul_neg],
      intervalIntegral.integral_neg] at hcomp
    linarith
  have hcos_abs : ∫ t in (-1 : ℝ)..1, gEven t =
      ∫ t in (-1 : ℝ)..1, Real.besselIWindow c t * Real.cos (|w| * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [gEven]; rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_neg hw0, neg_mul, Real.cos_neg]
  rw [hodd_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hpow_half : (-((1 : ℕ) : ℝ) / 2) = -(1 / 2 : ℝ) := by norm_num
  rw [hpow_half, hcos_abs, integral_besselIWindow_mul_cos_eq hc hw, sq_abs]


end MeasureTheory

end
