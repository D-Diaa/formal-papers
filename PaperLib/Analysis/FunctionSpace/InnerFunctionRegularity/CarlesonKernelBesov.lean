module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.CarlesonKernelEstimates
import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

/-!
# Carleson Kernels, Dyadic Shell Counts, and Besov Defect Bounds

Harmonic-analysis estimates on the open unit disc `Metric.ball (0 : ℂ) 1` linking Carleson
sequences, dyadic shell counts, Cauchy-type Carleson kernel sums, and boundary-defect Besov
integrals of inner functions, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.InnerFunctionRegularity.carlesonKernelSum`: Cauchy-type Carleson kernel sum
  $\sum_n \frac{1 - \|z_n\|}{\|1 - \overline{z_n} w\|^{j+1}}$ valued in `ℝ≥0∞`.
- `PaperLib.Analysis.InnerFunctionRegularity.dyadicShellCount`: dyadic shell cardinality
  $\#\{n : 2^{-(k+1)} \le 1 - \|z_n\| < 2^{-k}\}$ valued in `ℝ≥0∞`.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.carlesonKernelSum_besov_lt_top`: mixed-norm Besov
  finiteness of `carlesonKernelSum` for Carleson sequences, covering both $0 < p < 1$ and
  $1 \le p$ via angular kernel integration, $L^1$–$L^\infty$ Carleson-window interpolation, and
  discrete exponential Schur convolution.
- `PaperLib.Analysis.InnerFunctionRegularity.dyadicShellCount_sum_lt_top_of_defect_lt_top`:
  lower bound on the Besov defect integral of an inner function $\Theta$ in terms of the weighted
  dyadic shell count of a pseudohyperbolically separated sequence where $\|\Theta(z_n)\| < 1/2$.

## References

- J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007.
- D. Girela, C. González, and M. Jevtić, *Inner functions in Lipschitz, Besov, and Sobolev
  spaces*, Abstr. Appl. Anal. 2011, Art. ID 626254.
- I. E. Verbitsky, *Inner functions as multipliers of $D_\alpha$ spaces*, Funktsional. Anal. i
  Prilozhen. 16 (1982), no. 3, 47–48.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate

/-! ### 1. Public Definitions -/

/-- The Cauchy-type Carleson kernel sum
$\sum_n \frac{1 - \|z_n\|}{\|1 - \overline{z_n} w\|^{j+1}}$ valued in `ℝ≥0∞`. -/
noncomputable def carlesonKernelSum {ι : Type*} (z : ι → ℂ) (j : ℕ) (w : ℂ) : ℝ≥0∞ :=
  ∑' n : ι, ENNReal.ofReal ((1 - ‖z n‖) / ‖1 - star (z n) * w‖ ^ (j + 1))

/-- Definitional unfolding of `carlesonKernelSum`. -/
theorem carlesonKernelSum_def {ι : Type*} (z : ι → ℂ) (j : ℕ) (w : ℂ) :
    carlesonKernelSum z j w =
      ∑' n : ι, ENNReal.ofReal ((1 - ‖z n‖) / ‖1 - star (z n) * w‖ ^ (j + 1)) := by
  rfl

/-- The dyadic shell count $\#\{n : 2^{-(k+1)} \le 1 - \|z_n\| < 2^{-k}\}$ valued in `ℝ≥0∞`. -/
noncomputable def dyadicShellCount {ι : Type*} (z : ι → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ∑' n : ι,
    if (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ ∧ 1 - ‖z n‖ < (2 : ℝ)⁻¹ ^ k then (1 : ℝ≥0∞) else 0

private noncomputable abbrev ray (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-! ### 2. Carleson Kernel Besov Bound -/

section CarlesonKernelBesovBound

private noncomputable abbrev dyadicRadialShell (l : ℕ) : Set ℝ :=
  Set.Ioc (1 - (2 : ℝ)⁻¹ ^ l) (1 - (2 : ℝ)⁻¹ ^ (l + 1))

private def dyadicShellSet {ι : Type*} (z : ι → ℂ) (k : ℕ) : Set ι :=
  {n | (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ ∧ 1 - ‖z n‖ < (2 : ℝ)⁻¹ ^ k}

private lemma tsum_nonzero_eq_tsum_shells {ι : Type*} {z : ι → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) (f : ι → ℝ≥0∞) :
    (∑' n : ι, ({i | z i ≠ 0}).indicator f n) =
      ∑' k : ℕ, ∑' n : ι, (dyadicShellSet z k).indicator f n := by
  rw [tsum_comm]
  refine tsum_congr fun n ↦ ?_
  by_cases h0 : z n = 0
  · rw [Set.indicator_of_notMem (by simp [h0])]
    symm
    refine tsum_eq_zero_iff.mpr fun k ↦
      Set.indicator_of_notMem (show n ∉ dyadicShellSet z k from fun hk ↦ ?_) _
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : 1 - ‖z n‖ = 1 := by simp [h0]
    linarith [hk.2]
  · rw [Set.indicator_of_mem (by simp [h0])]
    have hpos : 0 < 1 - ‖z n‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz n))
    have hlt1 : 1 - ‖z n‖ < 1 := by linarith [norm_pos_iff.mpr h0]
    obtain ⟨k, hk, huniq⟩ := existsUnique_dyadic_shell hpos hlt1
    symm
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem (show n ∈ dyadicShellSet z k from hk) _
    · exact fun k' hk' ↦
        Set.indicator_of_notMem (show n ∉ dyadicShellSet z k' from fun h ↦ hk' (huniq k' h)) _

private lemma shell_half_min_le_sum_dist {ι : Type*} {z : ι → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) {k l : ℕ} {r : ℝ} (hr : r ∈ dyadicRadialShell l)
    {n : ι} (hn : n ∈ dyadicShellSet z k) :
    (2 : ℝ)⁻¹ ^ (min k l) / 2 ≤ (1 - ‖z n‖) + (1 - r) := by
  have h1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ := hn.1
  have h2 : (2 : ℝ)⁻¹ ^ (l + 1) ≤ 1 - r := by linarith [hr.2]
  have hr_ioo := dyadicRadialShell_mem_Ioo hr
  rcases le_total k l with hkl | hlk
  · rw [min_eq_left hkl]; rw [pow_succ'] at h1; linarith [hr_ioo.2]
  · rw [min_eq_right hlk]; rw [pow_succ'] at h2
    linarith [sub_nonneg.mpr (mem_ball_zero_iff.mp (hz n)).le]

private lemma shellKernelSum_le_Linf {ι : Type*} {z : ι → ℂ} {C_carl : ℝ}
    (hC : 0 < C_carl) (hcarl : Complex.IsDiskCarlesonSequence z C_carl)
    {j : ℕ} (hj : 1 ≤ j) {k l : ℕ} {r : ℝ} (hr : r ∈ dyadicRadialShell l) (θ : ℝ) :
    (∑' n : ι, (dyadicShellSet z k).indicator
      (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) / ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (j + 1))) n) ≤
      ENNReal.ofReal
        (4 * C_carl * (8 * Real.pi) ^ (j + 1) * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (-(j : ℝ))) := by
  classical
  set h : ℝ := (2 : ℝ)⁻¹ ^ (min k l)
  have hh_pos : 0 < h := by positivity
  have hh_mem : h ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨hh_pos, lt_of_le_of_lt (pow_le_one₀ (by norm_num) (by norm_num))
      (by linarith [Real.two_le_pi])⟩
  have hpow_k : (2 : ℝ)⁻¹ ^ k ≤ h :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_left k l)
  set u : ι → ℂ := fun n ↦ z n * Complex.exp ((-(θ : ℂ)) * Complex.I)
  have hu_norm : ∀ n, ‖u n‖ = ‖z n‖ := fun n ↦ by
    simp only [u, norm_mul, show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_eq : ∀ n, z n = (‖z n‖ : ℂ) * Complex.exp (((θ + (u n).arg : ℝ) : ℂ) * Complex.I) :=
    fun n ↦ by
      have h1 : u n = (‖z n‖ : ℂ) * Complex.exp (((u n).arg : ℂ) * Complex.I) := by
        rw [← hu_norm n]; exact (Complex.norm_mul_exp_arg_mul_I (u n)).symm
      calc z n = u n * Complex.exp ((θ : ℂ) * Complex.I) := by
            dsimp only [u]; rw [mul_assoc, ← Complex.exp_add]; simp
        _ = (‖z n‖ : ℂ) * Complex.exp (((θ + (u n).arg : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [h1]
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hlow_u : ∀ n ∈ dyadicShellSet z k,
      (h / 2 + |(u n).arg|) / (4 * Real.pi) ≤ ‖(1 : ℂ) - star (z n) * ray r θ‖ := by
    intro n hn
    have hnorm_u : ‖(1 : ℂ) - star (z n) * ray r θ‖ =
        ‖(1 : ℂ) - ((‖z n‖ * r : ℝ) : ℂ) * Complex.exp (((-(u n).arg : ℝ) : ℂ) * Complex.I)‖ := by
      congr 2
      have hstar : star (z n) =
          (‖z n‖ : ℂ) * Complex.exp ((-((θ + (u n).arg : ℝ) : ℂ)) * Complex.I) := by
        conv_lhs => rw [hz_eq n]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp [mul_comm]; ring
      rw [ray, hstar, Complex.ofReal_mul]
      calc ((‖z n‖ : ℂ) * Complex.exp ((-((θ + (u n).arg : ℝ) : ℂ)) * Complex.I)) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = ((‖z n‖ : ℂ) * (r : ℂ)) *
              (Complex.exp ((-((θ + (u n).arg : ℝ) : ℂ)) * Complex.I) *
                Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = ((‖z n‖ : ℂ) * (r : ℂ)) * Complex.exp (((-(u n).arg : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hnorm_u]
    have hr_ioo := dyadicRadialShell_mem_Ioo hr
    have hge := norm_one_sub_mul_exp_ge (hcarl.1 n) hr_ioo.1 hr_ioo.2
      (by rw [abs_neg]; exact Complex.abs_arg_le_pi (u n))
    rw [abs_neg] at hge
    have hd := shell_half_min_le_sum_dist hcarl.1 hr hn
    exact (div_le_div_of_nonneg_right (by dsimp only [h]; linarith) (by positivity)).trans hge
  set term : ι → ℝ≥0∞ := (dyadicShellSet z k).indicator
    (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) / ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (j + 1)))
  have hwin_sum : ∀ (m : ℕ) (θ₀ : ℝ) (S : Set ι),
      (∀ n ∈ S, n ∈ dyadicShellSet z k ∧ (m : ℝ) * h ≤ |(u n).arg| ∧
        θ + (u n).arg ∈ Set.Icc θ₀ (θ₀ + h)) →
      (∑' n : ι, S.indicator term n) ≤
        ENNReal.ofReal (((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1)) *
          ENNReal.ofReal (C_carl * h) := by
    intro m θ₀ S hS
    calc (∑' n : ι, S.indicator term n)
        ≤ ∑' n : ι, ENNReal.ofReal (((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1)) *
            (z ⁻¹' Complex.diskCarlesonWindow θ₀ h).indicator
              (fun i ↦ ENNReal.ofReal (1 - ‖z i‖)) n := by
          refine tsum_le_tsum fun n ↦ ?_
          by_cases hmem : n ∈ S
          · obtain ⟨hn, harg, hθ⟩ := hS n hmem
            have hwin : n ∈ z ⁻¹' Complex.diskCarlesonWindow θ₀ h :=
              ⟨by linarith [hn.2, hpow_k], θ + (u n).arg, hθ, hz_eq n⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hwin]
            dsimp only [term]
            rw [Set.indicator_of_mem hn, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hden_ge : (((m : ℝ) + 1) * h) / (8 * Real.pi) ≤
                ‖(1 : ℂ) - star (z n) * ray r θ‖ := by
              have h1 : (((m : ℝ) + 1) * h) / (8 * Real.pi) ≤
                  (h / 2 + |(u n).arg|) / (4 * Real.pi) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hm_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
                have h2 : ((m : ℝ) + 1) * h ≤ 2 * (h / 2 + |(u n).arg|) := by linarith
                nlinarith [Real.pi_pos]
              exact h1.trans (hlow_u n hn)
            have hden_pos : 0 < (((m : ℝ) + 1) * h) / (8 * Real.pi) := by positivity
            have h1z : 0 ≤ 1 - ‖z n‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp (hcarl.1 n)).le
            calc (1 - ‖z n‖) / ‖(1 : ℂ) - star (z n) * ray r θ‖ ^ (j + 1)
                ≤ (1 - ‖z n‖) / ((((m : ℝ) + 1) * h) / (8 * Real.pi)) ^ (j + 1) :=
                  div_le_div_of_nonneg_left h1z (pow_pos hden_pos _)
                    (pow_le_pow_left₀ hden_pos.le hden_ge (j + 1))
              _ = ((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1) * (1 - ‖z n‖) := by
                  rw [div_pow, div_pow, div_div_eq_mul_div]; ring
          · rw [Set.indicator_of_notMem hmem]; exact zero_le
      _ = ENNReal.ofReal (((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1)) *
            ∑' n : ι, (z ⁻¹' Complex.diskCarlesonWindow θ₀ h).indicator
              (fun i ↦ ENNReal.ofReal (1 - ‖z i‖)) n := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1)) *
            ENNReal.ofReal (C_carl * h) := by gcongr; exact hcarl.2.2 θ₀ h hh_mem
  set Bp : ℕ → Set ι := fun m ↦
    {n | n ∈ dyadicShellSet z k ∧ (m : ℝ) * h ≤ (u n).arg ∧ (u n).arg ≤ ((m : ℝ) + 1) * h}
  set Bm : ℕ → Set ι := fun m ↦
    {n | n ∈ dyadicShellSet z k ∧ -(((m : ℝ) + 1) * h) ≤ (u n).arg ∧ (u n).arg ≤ -((m : ℝ) * h)}
  have hpoint : ∀ n : ι, term n ≤
      ∑' m : ℕ, ((Bp m).indicator term n + (Bm m).indicator term n) := fun n ↦ by
    by_cases hn : n ∈ dyadicShellSet z k
    · set m : ℕ := Nat.floor (|(u n).arg| / h)
      have hm1 : (m : ℝ) * h ≤ |(u n).arg| :=
        (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (abs_nonneg _) hh_pos.le))
      have hm2 : |(u n).arg| ≤ ((m : ℝ) + 1) * h :=
        (div_le_iff₀ hh_pos).mp (Nat.lt_floor_add_one (|(u n).arg| / h)).le
      refine le_trans ?_ (le_tsum (fun m' ↦ (Bp m').indicator term n + (Bm m').indicator term n) m)
      rcases le_or_gt 0 (u n).arg with harg | harg
      · rw [abs_of_nonneg harg] at hm1 hm2
        rw [Set.indicator_of_mem (show n ∈ Bp m from ⟨hn, hm1, hm2⟩)]; exact le_self_add
      · rw [abs_of_neg harg] at hm1 hm2
        rw [Set.indicator_of_mem (show n ∈ Bm m from ⟨hn, by linarith, by linarith⟩)]
        exact le_add_self
    · simp only [term, Set.indicator_of_notMem hn, zero_le]
  calc ∑' n : ι, term n
      ≤ ∑' m : ℕ, ((∑' n : ι, (Bp m).indicator term n) + ∑' n : ι, (Bm m).indicator term n) := by
        refine (tsum_le_tsum hpoint).trans_eq ?_
        rw [tsum_comm]; exact tsum_congr fun m ↦ tsum_add
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (2 * C_carl * (8 * Real.pi) ^ (j + 1) * h ^ (-(j : ℝ))) *
          ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) := by
        refine tsum_le_tsum fun m ↦ ?_
        have hp_le := hwin_sum m (θ + (m : ℝ) * h) (Bp m) fun n ⟨hn, h1, h2⟩ ↦
          ⟨hn, h1.trans (le_abs_self _), by linarith, by linarith⟩
        have hm_le := hwin_sum m (θ - ((m : ℝ) + 1) * h) (Bm m) fun n ⟨hn, h1, h2⟩ ↦
          ⟨hn, (by linarith : (m : ℝ) * h ≤ -(u n).arg).trans (neg_le_abs _),
            by linarith, by linarith⟩
        refine (add_le_add hp_le hm_le).trans ?_
        rw [← two_mul, ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_m : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (j + 1) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)
        have hdiv_m : 1 / ((m : ℝ) + 1) ^ (j + 1) ≤ 1 / ((m : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hpow_m
        have halg : 2 * (((8 * Real.pi) / (((m : ℝ) + 1) * h)) ^ (j + 1) * (C_carl * h)) =
            (2 * C_carl * (8 * Real.pi) ^ (j + 1) * h ^ (-(j : ℝ))) *
              (1 / ((m : ℝ) + 1) ^ (j + 1)) := by
          rw [Real.rpow_neg hh_pos.le, Real.rpow_natCast, div_pow,
            mul_pow ((m : ℝ) + 1) h, pow_succ h j]
          field_simp [hh_pos.ne', show ((m : ℝ) + 1) ≠ 0 by positivity]
        rw [halg]
        gcongr
    _ ≤ ENNReal.ofReal (2 * C_carl * (8 * Real.pi) ^ (j + 1) * h ^ (-(j : ℝ))) * 2 := by
        rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_one_div_sq_le_two
    _ = ENNReal.ofReal (4 * C_carl * (8 * Real.pi) ^ (j + 1) * h ^ (-(j : ℝ))) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma measurable_shell_rpow_term {ι : Type*} {z : ι → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (a s : ℝ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ι) :
    Measurable fun θ : ℝ ↦ (dyadicShellSet z k).indicator
      (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) ^ a * ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (-s))) n := by
  by_cases hn : n ∈ dyadicShellSet z k
  · simp only [Set.indicator_of_mem hn]
    refine ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable ?_)
    refine Continuous.mul continuous_const (Continuous.rpow_const ?_ fun θ ↦
      Or.inl (norm_one_sub_star_mul_ray_pos (hz n) hr0 hr1 θ).ne')
    exact (continuous_const.sub (continuous_const.mul (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))).norm
  · simp only [Set.indicator_of_notMem hn]; exact measurable_const

private lemma shell_angular_lintegral_le {ι : Type*} [Countable ι] {z : ι → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) {a s : ℝ} (ha : 0 < a) (hs : 1 < s)
    {k l : ℕ} {r : ℝ} (hr : r ∈ dyadicRadialShell l) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∑' n : ι, (dyadicShellSet z k).indicator
        (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) ^ a * ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (-s))) n) ≤
      ENNReal.ofReal
        ((2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1) *
          ((2 : ℝ)⁻¹ ^ k) ^ a * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (1 - s)) *
        dyadicShellCount z k := by
  classical
  have hr_ioo := dyadicRadialShell_mem_Ioo hr
  rw [lintegral_tsum fun n ↦
    (measurable_shell_rpow_term hz a s k hr_ioo.1.le hr_ioo.2 n).aemeasurable]
  set h : ℝ := (2 : ℝ)⁻¹ ^ (min k l)
  have hh_pos : 0 < h := by positivity
  set C : ℝ := (2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1) *
    ((2 : ℝ)⁻¹ ^ k) ^ a * h ^ (1 - s)
  have hterm : ∀ n : ι,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (dyadicShellSet z k).indicator
        (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) ^ a * ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (-s))) n) ≤
        ENNReal.ofReal C * (dyadicShellSet z k).indicator (fun _ ↦ (1 : ℝ≥0∞)) n := by
    intro n
    by_cases hn : n ∈ dyadicShellSet z k
    · simp only [Set.indicator_of_mem hn, mul_one]
      have h1z_pos : 0 < 1 - ‖z n‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz n))
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1z_pos.le a)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal ((1 - ‖z n‖) ^ a) *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (‖(1 : ℂ) - star (z n) * ray r θ‖ ^ (-s))
          ≤ ENNReal.ofReal ((1 - ‖z n‖) ^ a) *
              ENNReal.ofReal
                ((2 * (4 * Real.pi) ^ s / (s - 1)) * ((1 - ‖z n‖) + (1 - r)) ^ (1 - s)) := by
            gcongr; exact single_point_angular_lintegral_le (hz n) hr_ioo.1 hr_ioo.2 hs
        _ = ENNReal.ofReal ((1 - ‖z n‖) ^ a *
              ((2 * (4 * Real.pi) ^ s / (s - 1)) * ((1 - ‖z n‖) + (1 - r)) ^ (1 - s))) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg h1z_pos.le a)).symm
        _ ≤ ENNReal.ofReal C := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1z_le : (1 - ‖z n‖) ^ a ≤ ((2 : ℝ)⁻¹ ^ k) ^ a :=
              Real.rpow_le_rpow h1z_pos.le hn.2.le ha.le
            have hd_le : ((1 - ‖z n‖) + (1 - r)) ^ (1 - s) ≤ (h / 2) ^ (1 - s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (shell_half_min_le_sum_dist hz hr hn) (by linarith)
            have hh2 : (h / 2) ^ (1 - s) = (2 : ℝ) ^ (s - 1) * h ^ (1 - s) := by
              rw [Real.div_rpow hh_pos.le zero_le_two, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, show -(1 - s) = s - 1 by ring, mul_comm]
            have : 0 < s - 1 := sub_pos.mpr hs
            have hsum_nn : 0 ≤ (1 - ‖z n‖) + (1 - r) := by linarith [hr_ioo.2]
            calc (1 - ‖z n‖) ^ a *
                  ((2 * (4 * Real.pi) ^ s / (s - 1)) * ((1 - ‖z n‖) + (1 - r)) ^ (1 - s))
                ≤ ((2 : ℝ)⁻¹ ^ k) ^ a *
                  ((2 * (4 * Real.pi) ^ s / (s - 1)) * ((2 : ℝ) ^ (s - 1) * h ^ (1 - s))) := by
                  rw [← hh2]; gcongr
              _ = C := by dsimp only [C]; ring
    · simp only [Set.indicator_of_notMem hn, lintegral_zero, mul_zero, le_rfl]
  calc _ ≤ ∑' n : ι, ENNReal.ofReal C * (dyadicShellSet z k).indicator (fun _ ↦ (1 : ℝ≥0∞)) n :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal C * dyadicShellCount z k := by
        rw [ENNReal.tsum_mul_left]; congr 1; refine tsum_congr fun n ↦ ?_
        simp [dyadicShellSet, Set.indicator]

private noncomputable abbrev circleAvg (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f θ

private noncomputable abbrev nzKernel {ι : Type*} (z : ι → ℂ) (j : ℕ) (w : ℂ) : ℝ≥0∞ :=
  ∑' n : ι, ({i | z i ≠ 0}).indicator
    (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) / ‖(1 : ℂ) - star (z i) * w‖ ^ (j + 1))) n

private lemma carlesonKernelSum_nonzero_besov_lt_top_of_lt_one {ι : Type*} [Countable ι]
    {z : ι → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) {j : ℕ} {p q α : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hαj : α < (j : ℝ)) (hαp : 1 / p - 1 < α)
    (hsum : (∑' k : ℕ,
      (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) < ⊤) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) < ⊤ := by
  set s : ℝ := ((j : ℝ) + 1) * p
  have hs : 1 < s := by have := (div_lt_iff₀ hp0).mp (by linarith : 1 / p < (j : ℝ) + 1); linarith
  set ε : ℝ := min (((j : ℝ) - α) * p) (p + α * p - 1)
  have hε : 0 < ε := lt_min (mul_pos (sub_pos.mpr hαj) hp0)
    (by have := (div_lt_iff₀ hp0).mp (by linarith : 1 / p < α + 1); linarith)
  set C₁ : ℝ := (2 * Real.pi)⁻¹ * ((2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1))
  have hC₁ : 0 ≤ C₁ := by have : 0 < s - 1 := sub_pos.mpr hs; positivity
  set X : ℕ → ℝ≥0∞ := fun k ↦ dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))
  have hqp : 0 < q / p := div_pos hq hp0
  have hrad := radial_schur_fin_lt_top (g := fun r ↦ (circleAvg fun θ ↦
      (nzKernel z j (ray r θ)) ^ p) ^ (q / p))
    (γ := ((j : ℝ) - α) * p) hC₁ hε hqp hsum fun l r hr ↦ by
      refine ENNReal.rpow_le_rpow ?_ hqp.le
      have hr_ioo := dyadicRadialShell_mem_Ioo hr
      have hsub : ∀ θ : ℝ, (nzKernel z j (ray r θ)) ^ p ≤
          ∑' k : ℕ, ∑' n : ι, (dyadicShellSet z k).indicator
            (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) ^ p * ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (-s)))
            n := fun θ ↦ by
        refine (ennreal_tsum_rpow_le_of_le_one hp0 hp1.le _).trans_eq ?_
        rw [← tsum_nonzero_eq_tsum_shells hz]
        refine tsum_congr fun n ↦ ?_
        by_cases h0 : z n = 0
        · simp [Set.indicator, h0, ENNReal.zero_rpow_of_pos hp0]
        · simp only [Set.indicator_of_mem (show n ∈ {i | z i ≠ 0} from h0)]
          have h1z : 0 ≤ 1 - ‖z n‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp (hz n)).le
          have hden := norm_one_sub_star_mul_ray_pos (hz n) hr_ioo.1.le hr_ioo.2 θ
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg h1z (pow_nonneg hden.le _)) hp0.le]
          congr 1
          rw [Real.div_rpow h1z (pow_nonneg hden.le _), div_eq_mul_inv,
            ← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul hden.le, ← Real.rpow_neg hden.le]
          congr 2; dsimp only [s]; push_cast; ring
      have hint : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (nzKernel z j (ray r θ)) ^ p ≤
          ∑' k : ℕ, ENNReal.ofReal ((2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1) *
            ((2 : ℝ)⁻¹ ^ k) ^ p * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (1 - s)) * dyadicShellCount z k := by
        refine (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hsub θ).trans ?_
        rw [lintegral_tsum fun k ↦ (measurable_tsum_ennreal
          (measurable_shell_rpow_term hz p s k hr_ioo.1.le hr_ioo.2)).aemeasurable]
        exact tsum_le_tsum fun k ↦ shell_angular_lintegral_le hz hp0 hs hr
      calc circleAvg (fun θ ↦ (nzKernel z j (ray r θ)) ^ p)
          ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi)⁻¹ *
              (ENNReal.ofReal ((2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1) *
                ((2 : ℝ)⁻¹ ^ k) ^ p * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (1 - s)) *
                dyadicShellCount z k) := by
            dsimp only [circleAvg]; rw [ENNReal.tsum_mul_left]; gcongr
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ l) ^ (-(((j : ℝ) - α) * p))) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * X k) := by
            refine tsum_le_tsum fun k ↦ ?_
            have hlhs : ENNReal.ofReal (2 * Real.pi)⁻¹ *
                (ENNReal.ofReal ((2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1) *
                  ((2 : ℝ)⁻¹ ^ k) ^ p * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (1 - s)) *
                  dyadicShellCount z k) =
                ENNReal.ofReal (C₁ * (((2 : ℝ)⁻¹ ^ k) ^ p * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (1 - s))) *
                  dyadicShellCount z k := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; dsimp only [C₁]; ring
            have hrhs : ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ l) ^ (-(((j : ℝ) - α) * p))) *
                (ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * X k) =
                ENNReal.ofReal (C₁ * (((2 : ℝ)⁻¹ ^ l) ^ (-(((j : ℝ) - α) * p)) *
                  (2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|) * ((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) *
                  dyadicShellCount z k := by
              dsimp only [X]
              rw [mul_comm (dyadicShellCount z k), ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
            rw [hlhs, hrhs]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₁)) _
            rw [inv_two_pow_rpow_eq_two_rpow, inv_two_pow_rpow_eq_two_rpow,
              inv_two_pow_rpow_eq_two_rpow, inv_two_pow_rpow_eq_two_rpow,
              ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            rcases le_total k l with hkl | hlk
            · rw [min_eq_left hkl, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkl))]
              have : ε ≤ ((j : ℝ) - α) * p := min_le_left _ _
              have : (0 : ℝ) ≤ (l : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkl)
              dsimp only [s]; nlinarith
            · rw [min_eq_right hlk, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlk))]
              have : ε ≤ p + α * p - 1 := min_le_right _ _
              have : (0 : ℝ) ≤ (k : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
              dsimp only [s]; nlinarith
        _ = _ := ENNReal.tsum_mul_left
  simpa only [show ((j : ℝ) - α) * p * (q / p) = ((j : ℝ) - α) * q by field_simp [hp0.ne']] using
    hrad

private lemma carlesonKernelSum_nonzero_besov_lt_top_of_one_le {ι : Type*} [Countable ι]
    {z : ι → ℂ} {C_carl : ℝ} (hC : 0 < C_carl) (hcarl : Complex.IsDiskCarlesonSequence z C_carl)
    {j : ℕ} (hj : 1 ≤ j) {p q α : ℝ}
    (hp1 : 1 ≤ p) (hq : 0 < q) (hα0 : 0 < α) (hαj : α < (j : ℝ))
    (hsum : (∑' k : ℕ,
      (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) < ⊤) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set s : ℝ := (j : ℝ) + 1
  have hs : 1 < s := by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj; linarith
  set ε : ℝ := min ((j : ℝ) - α) α
  have hε : 0 < ε := lt_min (sub_pos.mpr hαj) hα0
  set C_inf : ℝ := 4 * C_carl * (8 * Real.pi) ^ (j + 1)
  have hC_inf : 0 < C_inf := by positivity
  set C_L1 : ℝ := (2 * (4 * Real.pi) ^ s / (s - 1)) * (2 : ℝ) ^ (s - 1)
  have hC_L1 : 0 ≤ C_L1 := by have : 0 < s - 1 := sub_pos.mpr hs; positivity
  set C₂ : ℝ := (2 * Real.pi)⁻¹ ^ (1 / p) * C_inf ^ ((p - 1) / p) * C_L1 ^ (1 / p)
  have hC₂ : 0 ≤ C₂ := by positivity
  set Y : ℕ → ℝ≥0∞ := fun k ↦
    (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (1 / p)
  have hY_sum : ∑' k : ℕ, (Y k) ^ q < ⊤ := by
    simpa only [Y, ← ENNReal.rpow_mul, one_div_mul_eq_div] using hsum
  refine radial_schur_fin_lt_top (γ := (j : ℝ) - α) hC₂ hε hq hY_sum fun l r hr ↦ ?_
  have hpow : (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) =
      ((circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (1 / p)) ^ q := by
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hpow]
  refine ENNReal.rpow_le_rpow ?_ hq.le
  have hr_ioo := dyadicRadialShell_mem_Ioo hr
  set F : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦
    ∑' n : ι, (dyadicShellSet z k).indicator
      (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) / ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (j + 1))) n
  have hF_eq : ∀ k θ, F k θ =
      ∑' n : ι, (dyadicShellSet z k).indicator
        (fun i ↦ ENNReal.ofReal ((1 - ‖z i‖) ^ (1 : ℝ) * ‖(1 : ℂ) - star (z i) * ray r θ‖ ^ (-s)))
        n := fun k θ ↦ tsum_congr fun n ↦ by
    by_cases hn : n ∈ dyadicShellSet z k
    · simp only [Set.indicator_of_mem hn]
      congr 1
      have hden := norm_one_sub_star_mul_ray_pos (hcarl.1 n) hr_ioo.1.le hr_ioo.2 θ
      rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_natCast _ (j + 1), ← Real.rpow_neg hden.le]
      congr 2; dsimp only [s]; push_cast; ring
    · simp only [Set.indicator_of_notMem hn]
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    change Measurable fun θ ↦ F k θ; simp_rw [hF_eq k]
    exact measurable_tsum_ennreal (measurable_shell_rpow_term hcarl.1 1 s k hr_ioo.1.le hr_ioo.2)
  have hF_sum : ∀ θ : ℝ, nzKernel z j (ray r θ) = ∑' k : ℕ, F k θ := fun θ ↦
    tsum_nonzero_eq_tsum_shells hcarl.1 _
  simp_rw [circleAvg, hF_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hmink := ennreal_lintegral_tsum_Lp_le (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
    hp1 hF_meas
  have hFk_Lp : ∀ k : ℕ,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (F k θ) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (C_inf ^ ((p - 1) / p) * C_L1 ^ (1 / p) *
          ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) * ((2 : ℝ)⁻¹ ^ (min k l)) ^ (-(j : ℝ))) *
          (dyadicShellCount z k) ^ (1 / p) := by
    intro k
    set h : ℝ := (2 : ℝ)⁻¹ ^ (min k l)
    have hh_pos : 0 < h := by positivity
    have hL1 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F k θ ≤
        ENNReal.ofReal (C_L1 * (2 : ℝ)⁻¹ ^ k * h ^ (-(j : ℝ))) * dyadicShellCount z k := by
      simp_rw [hF_eq k]
      simpa only [Real.rpow_one, show 1 - s = -(j : ℝ) by dsimp only [s]; ring, C_L1] using
        shell_angular_lintegral_le hcarl.1 zero_lt_one hs hr
    have hinterp := ennreal_setLIntegral_rpow_le_Linf_mul_L1 (μ := volume)
      (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (M := ENNReal.ofReal (C_inf * h ^ (-(j : ℝ))))
      measurableSet_Ioc hp1 ENNReal.ofReal_ne_top
      (fun θ _ ↦ shellKernelSum_le_Linf hC hcarl hj hr θ)
    calc (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (F k θ) ^ p) ^ (1 / p)
        ≤ ((ENNReal.ofReal (C_inf * h ^ (-(j : ℝ)))) ^ (p - 1) *
            (ENNReal.ofReal (C_L1 * (2 : ℝ)⁻¹ ^ k * h ^ (-(j : ℝ))) *
              dyadicShellCount z k)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hinterp.trans (by gcongr)) (by positivity)
      _ = ENNReal.ofReal (C_inf ^ ((p - 1) / p) * C_L1 ^ (1 / p) *
            ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) * h ^ (-(j : ℝ))) * (dyadicShellCount z k) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hp1) hp0.le),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow hC_inf.le (Real.rpow_nonneg hh_pos.le _),
            Real.mul_rpow (mul_nonneg hC_L1 (by positivity)) (Real.rpow_nonneg hh_pos.le _),
            Real.mul_rpow hC_L1 (by positivity)]
          have h3 : (h ^ (-(j : ℝ))) ^ ((p - 1) / p) * (h ^ (-(j : ℝ))) ^ (1 / p) =
              h ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add (Real.rpow_pos_of_pos hh_pos _),
              show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
          calc C_inf ^ ((p - 1) / p) * (h ^ (-(j : ℝ))) ^ ((p - 1) / p) *
                (C_L1 ^ (1 / p) * ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) * (h ^ (-(j : ℝ))) ^ (1 / p))
              = C_inf ^ ((p - 1) / p) * C_L1 ^ (1 / p) * ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) *
                  ((h ^ (-(j : ℝ))) ^ ((p - 1) / p) * (h ^ (-(j : ℝ))) ^ (1 / p)) := by ring
            _ = _ := by rw [h3]
  calc ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / p) *
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (∑' k : ℕ, F k θ) ^ p) ^ (1 / p)
      ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / p) *
          (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (F k θ) ^ p) ^ (1 / p) := by
        rw [ENNReal.tsum_mul_left]; gcongr
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C₂ * ((2 : ℝ)⁻¹ ^ l) ^ (-((j : ℝ) - α))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * Y k) := by
        refine tsum_le_tsum fun k ↦ ?_
        have h1 : ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / p) *
            (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (F k θ) ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C₂ * (((2 : ℝ)⁻¹ ^ k) ^ (1 / p) *
              ((2 : ℝ)⁻¹ ^ (min k l)) ^ (-(j : ℝ)))) * (dyadicShellCount z k) ^ (1 / p) := by
          refine (mul_le_mul_right (hFk_Lp k) _).trans_eq ?_
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C₂]; ring
        refine h1.trans ?_
        have hrhs : ENNReal.ofReal (C₂ * ((2 : ℝ)⁻¹ ^ l) ^ (-((j : ℝ) - α))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|)) * Y k) =
            ENNReal.ofReal (C₂ * (((2 : ℝ)⁻¹ ^ l) ^ (-((j : ℝ) - α)) *
              (2 : ℝ) ^ (-ε * |(l : ℝ) - (k : ℝ)|) *
              (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p)) ^ (1 / p))) *
              (dyadicShellCount z k) ^ (1 / p) := by
          dsimp only [Y]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            mul_comm ((dyadicShellCount z k) ^ (1 / p)), ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        rw [hrhs]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₂)) _
        rw [← Real.rpow_mul (by positivity),
          inv_two_pow_rpow_eq_two_rpow, inv_two_pow_rpow_eq_two_rpow,
          inv_two_pow_rpow_eq_two_rpow, inv_two_pow_rpow_eq_two_rpow,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [show -(k : ℝ) * ((1 - α * p) * (1 / p)) = -(k : ℝ) * (1 / p) + (k : ℝ) * α by
          field_simp [hp0.ne']; ring]
        rcases le_total k l with hkl | hlk
        · rw [min_eq_left hkl, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkl))]
          have : ε ≤ (j : ℝ) - α := min_le_left _ _
          have : (0 : ℝ) ≤ (l : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkl)
          nlinarith
        · rw [min_eq_right hlk, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlk))]
          have : ε ≤ α := min_le_right _ _
          have : (0 : ℝ) ≤ (k : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
          nlinarith
    _ = _ := ENNReal.tsum_mul_left

/-- **Carleson kernel Besov bound**: for a Carleson sequence $(z_n)$ in $\mathbb{D}$, if its
weighted dyadic shell counts lie in $\ell^{q/p}$ with weight $2^{-k(1 - \alpha p)}$, then the
Cauchy-type Carleson kernel sum `carlesonKernelSum z j` has finite mixed-norm Besov integral of
order $(p, q, j - \alpha)$ for all $j \ge 1$ and $1/p - 1 < \alpha < j$. -/
theorem carlesonKernelSum_besov_lt_top {ι : Type*} [Countable ι]
    {z : ι → ℂ} {C_carl : ℝ} (hC : 0 < C_carl) (hcarl : Complex.IsDiskCarlesonSequence z C_carl)
    {j : ℕ} (hj : 1 ≤ j) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hαj : α < (j : ℝ)) (hαp : 1 / p - 1 < α)
    (hsum : (∑' k : ℕ,
      (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) < ⊤) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (carlesonKernelSum z j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ p) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1))) < ⊤ := by
  classical
  set S₀ : ℝ≥0∞ := ∑' n : ι, if z n = 0 then (1 : ℝ≥0∞) else 0
  have hS₀_lt : S₀ < ⊤ :=
    (tsum_le_tsum fun n ↦ by by_cases h0 : z n = 0 <;> simp [h0]).trans_lt
      (hcarl.2.1.trans_lt ENNReal.ofReal_lt_top)
  have hdecomp : ∀ w : ℂ, carlesonKernelSum z j w = S₀ + nzKernel z j w := fun w ↦ by
    dsimp only [carlesonKernelSum, S₀, nzKernel]
    rw [← tsum_add]
    exact tsum_congr fun n ↦ by by_cases h0 : z n = 0 <;> simp [Set.indicator, h0]
  have hqp : 0 < q / p := div_pos hq hp
  have hmain_nz : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) < ⊤ := by
    rcases lt_or_ge p 1 with hp1 | hp1
    · exact carlesonKernelSum_nonzero_besov_lt_top_of_lt_one hcarl.1 hp hp1 hq hαj hαp hsum
    · exact carlesonKernelSum_nonzero_besov_lt_top_of_one_le hC hcarl hj hp1 hq hα0 hαj hsum
  have hrad_c : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) < ⊤ := by
    have hs : -1 < ((j : ℝ) - α) * q - 1 := by
      have : 0 < ((j : ℝ) - α) * q := mul_pos (sub_pos.mpr hαj) hq; linarith
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (((j : ℝ) - α) * q - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hs
    have hint : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (((j : ℝ) - α) * q - 1)) volume 0 1 := by
      simpa using (h0.comp_sub_left 1).symm
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)]
    exact ENNReal.ofReal_lt_top
  have hvol : ENNReal.ofReal (2 * Real.pi)⁻¹ * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) = 1 := by
    rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
  have hpoint_r : ∀ r : ℝ,
      (circleAvg fun θ ↦ (carlesonKernelSum z j (ray r θ)) ^ p) ^ (q / p) ≤
        (2 : ℝ≥0∞) ^ (q + q / p) *
          (S₀ ^ q + (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p)) := fun r ↦ by
    have hinner : circleAvg (fun θ ↦ (carlesonKernelSum z j (ray r θ)) ^ p) ≤
        (2 : ℝ≥0∞) ^ p * (S₀ ^ p + circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) := by
      have hθ : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (carlesonKernelSum z j (ray r θ)) ^ p ≤
          (2 : ℝ≥0∞) ^ p * (S₀ ^ p * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) +
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (nzKernel z j (ray r θ)) ^ p) := by
        calc _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              (2 : ℝ≥0∞) ^ p * (S₀ ^ p + (nzKernel z j (ray r θ)) ^ p) :=
            setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ by
              rw [hdecomp]; exact ennreal_rpow_add_le_two_rpow hp _ _
          _ = _ := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)),
              lintegral_add_left measurable_const, setLIntegral_const]
      calc circleAvg (fun θ ↦ (carlesonKernelSum z j (ray r θ)) ^ p)
          ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ((2 : ℝ≥0∞) ^ p * (S₀ ^ p * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) +
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (nzKernel z j (ray r θ)) ^ p)) := by
            dsimp only [circleAvg]; gcongr
        _ = (2 : ℝ≥0∞) ^ p * (S₀ ^ p *
              (ENNReal.ofReal (2 * Real.pi)⁻¹ * volume (Set.Ioc (0 : ℝ) (2 * Real.pi))) +
              circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) := by dsimp only [circleAvg]; ring
        _ = _ := by rw [hvol, mul_one]
    calc _ ≤ ((2 : ℝ≥0∞) ^ p *
          (S₀ ^ p + circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p)) ^ (q / p) :=
          ENNReal.rpow_le_rpow hinner hqp.le
      _ = (2 : ℝ≥0∞) ^ q *
          (S₀ ^ p + circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
      _ ≤ (2 : ℝ≥0∞) ^ q * ((2 : ℝ≥0∞) ^ (q / p) *
            ((S₀ ^ p) ^ (q / p) + (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p))) := by
          gcongr; exact ennreal_rpow_add_le_two_rpow hqp _ _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  have hcm : Measurable fun r : ℝ ↦ S₀ ^ q * ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) :=
    measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.sub measurable_id).pow_const _))
  have hle : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (circleAvg fun θ ↦ (carlesonKernelSum z j (ray r θ)) ^ p) ^ (q / p) *
          ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) ≤
      (2 : ℝ≥0∞) ^ (q + q / p) *
        (S₀ ^ q * (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1))) +
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1))) := by
    calc _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, (2 : ℝ≥0∞) ^ (q + q / p) *
          (S₀ ^ q * ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1)) +
            (circleAvg fun θ ↦ (nzKernel z j (ray r θ)) ^ p) ^ (q / p) *
              ENNReal.ofReal ((1 - r) ^ ((j - α) * q - 1))) :=
        setLIntegral_mono' measurableSet_Ioo fun r _ ↦ by
          rw [← add_mul, ← mul_assoc]; exact mul_le_mul_left (hpoint_r r) _
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)),
          lintegral_add_left hcm,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hS₀_lt.ne)]
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le hS₀_lt.ne) hrad_c, hmain_nz⟩))

end CarlesonKernelBesovBound

/-! ### 5. Separated-Sequence Lower Bound from the Defect Integral -/

section DefectLowerBound

private lemma norm_exp_sub_exp_le (θ φ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |θ - φ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      -Complex.exp ((φ : ℂ) * Complex.I) *
        ((1 : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_one, one_mul, mul_sub, mul_one, neg_mul, ← Complex.exp_add]
    have : (φ : ℂ) * Complex.I + ((θ - φ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; ring
  rw [h1, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖(1 : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      |θ - φ| ^ 2 := by
    rw [norm_one_sub_mul_exp_sq]
    have hsin : |Real.sin ((θ - φ) / 2)| ≤ |(θ - φ) / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin ((θ - φ) / 2)) ^ 2 ≤ ((θ - φ) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((θ - φ) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have habs2 : |θ - φ| ^ 2 = (θ - φ) ^ 2 := sq_abs _
    rw [habs2]; linarith
  exact le_of_sq_le_sq hsq (abs_nonneg _)

private lemma separated_balls_disjoint {ι : Type*} {z : ι → ℂ} {δ c : ℝ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hpair : Pairwise fun n m ↦ δ < Complex.diskPseudoDist (z n) (z m))
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 16) (hcδ : 3 * c < δ) :
    Pairwise fun n m ↦ Disjoint (ball (z n) (c * (1 - ‖z n‖))) (ball (z m) (c * (1 - ‖z m‖))) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro w hwn hwm
  rw [mem_ball, dist_eq_norm] at hwn hwm
  set dn : ℝ := 1 - ‖z n‖
  set dm : ℝ := 1 - ‖z m‖
  have hdn : 0 < dn := sub_pos.mpr (mem_ball_zero_iff.mp (hz n))
  have hdm : 0 < dm := sub_pos.mpr (mem_ball_zero_iff.mp (hz m))
  have hw_dn : 1 - ‖w‖ < (1 + c) * dn := by
    have := norm_sub_norm_le (z n) w
    rw [norm_sub_rev] at this; dsimp only [dn] at hwn ⊢; linarith
  have hw_dm : (1 - c) * dm < 1 - ‖w‖ := by
    have := norm_le_norm_sub_add w (z m); dsimp only [dm] at hwm ⊢; linarith
  have hdm_le : dm < 2 * dn := by nlinarith
  have hdist : ‖z n - z m‖ < 3 * c * dn := by
    have htri : ‖z n - z m‖ ≤ ‖w - z n‖ + ‖w - z m‖ := by
      have := norm_sub_le (w - z m) (w - z n)
      rwa [show (w - z m) - (w - z n) = z n - z m by ring, add_comm] at this
    nlinarith
  have hden : dn ≤ ‖(1 : ℂ) - star (z m) * z n‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star (z m) * z n)
    simp only [norm_one, norm_mul, norm_star] at h
    have hzm1 : ‖z m‖ < 1 := mem_ball_zero_iff.mp (hz m)
    dsimp only [dn]; nlinarith [norm_nonneg (z n)]
  have hρ : Complex.diskPseudoDist (z n) (z m) < 3 * c := by
    rw [Complex.diskPseudoDist_def, Complex.diskMobiusSub_def, norm_div]
    calc ‖z n - z m‖ / ‖(1 : ℂ) - star (z m) * z n‖
        ≤ ‖z n - z m‖ / dn := div_le_div_of_nonneg_left (norm_nonneg _) hdn hden
      _ < (3 * c * dn) / dn := div_lt_div_of_pos_right hdist hdn
      _ = 3 * c := mul_div_cancel_right₀ _ hdn.ne'
  linarith [hpair hnm]

private lemma one_quarter_lt_one_sub_norm_inner_of_mem_ball {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hlt : ‖Θ a‖ < 1 / 2) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 16)
    {w : ℂ} (hw : w ∈ ball a (c * (1 - ‖a‖))) :
    (1 / 4 : ℝ) < 1 - ‖Θ w‖ := by
  set d : ℝ := 1 - ‖a‖
  have hd : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  have hsub : ball a (c * d) ⊆ ball (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_ball, dist_eq_norm] at hu
    rw [mem_ball_zero_iff]
    have := norm_le_norm_sub_add u a; dsimp only [d] at hu; nlinarith
  have hdiff : ∀ u ∈ ball a (c * d), DifferentiableAt ℂ Θ u := fun u hu ↦
    hΘ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hsub hu))
  have hderiv : ∀ u ∈ ball a (c * d), ‖deriv Θ u‖ ≤ 4 / d := fun u hu ↦ by
    have hu_ball : u ∈ ball (0 : ℂ) 1 := hsub hu
    have hsp := Complex.norm_deriv_le_two_mul_one_sub_norm_div_of_ball
      hΘ.differentiableOn (fun w hw ↦ hΘ.norm_le_one hw) hu_ball
    rw [mem_ball, dist_eq_norm] at hu
    have h1u : d / 2 ≤ 1 - ‖u‖ := by
      have := norm_le_norm_sub_add u a; dsimp only [d] at hu ⊢; nlinarith
    have hnum : 2 * (1 - ‖Θ u‖) ≤ 2 := by linarith [norm_nonneg (Θ u)]
    calc ‖deriv Θ u‖ ≤ 2 * (1 - ‖Θ u‖) / (1 - ‖u‖) := hsp
      _ ≤ 2 / (d / 2) := div_le_div₀ zero_le_two hnum (by positivity) h1u
      _ = 4 / d := by field_simp [hd.ne']; ring
  have hmvt := (convex_ball a (c * d)).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (mem_ball_self (mul_pos hc0 hd)) hw
  rw [mem_ball, dist_eq_norm] at hw
  have hdiff_lt : ‖Θ w - Θ a‖ < 1 / 4 := by
    calc ‖Θ w - Θ a‖ ≤ (4 / d) * ‖w - a‖ := hmvt
      _ < (4 / d) * (c * d) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = 4 * c := by field_simp [hd.ne']
      _ ≤ 1 / 4 := by linarith
  have htri := norm_le_norm_sub_add (Θ w) (Θ a)
  linarith

private noncomputable def radialSubInterval (M k : ℕ) (m : Fin M) : Set ℝ :=
  Set.Ioc
    (1 - (2 : ℝ)⁻¹ ^ k + (m : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ)))
    (1 - (2 : ℝ)⁻¹ ^ k + ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ)))

private lemma radialSubInterval_subset_shell {M : ℕ} (hM : 0 < M) (k : ℕ) (m : Fin M) :
    radialSubInterval M k m ⊆ dyadicRadialShell k := by
  intro r hr
  have hL : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ) := by positivity
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m.1
  have hm1 : ((m : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  have hpow : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
    rw [pow_succ']; ring
  refine ⟨by nlinarith [hr.1], ?_⟩
  have htop : ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    calc ((m : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ))
        ≤ (M : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ)) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (k + 1) := mul_div_cancel₀ _ hMpos.ne'
  linarith [hr.2]

private lemma radialSubInterval_pairwiseDisjoint {M : ℕ} (hM : 0 < M) :
    Pairwise fun p₁ p₂ : ℕ × Fin M ↦
      Disjoint (radialSubInterval M p₁.1 p₁.2) (radialSubInterval M p₂.1 p₂.2) := by
  rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ hne
  by_cases hk : k₁ = k₂
  · subst hk
    have hm_ne : m₁.1 ≠ m₂.1 := fun h ↦ hne (by ext <;> simp [h])
    have hL : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k₁ + 1) / (M : ℝ) := by positivity
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have : ((m₁ : ℝ) + 1) ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hr₁.2, hr₂.1]
    · have : ((m₂ : ℝ) + 1) ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [hr₂.2, hr₁.1]
  · rw [Set.disjoint_left]
    intro r hr₁ hr₂
    have h1 := radialSubInterval_subset_shell hM k₁ m₁ hr₁
    have h2 := radialSubInterval_subset_shell hM k₂ m₂ hr₂
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (2 : ℝ)⁻¹ ^ k₂ ≤ (2 : ℝ)⁻¹ ^ (k₁ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ)⁻¹ ^ (k₂ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith [h2.2, h1.1]

private lemma mem_dyadicRadialShell_iff_existsUnique_subInterval {M : ℕ} (hM : 0 < M)
    (k : ℕ) {x : ℝ} :
    x ∈ dyadicRadialShell k ↔ ∃! m : Fin M, x ∈ radialSubInterval M k m := by
  constructor
  · intro hx
    set A : ℝ := 1 - (2 : ℝ)⁻¹ ^ k
    set L : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
    have hL : 0 < L := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hstep : 0 < L / (M : ℝ) := div_pos hL hMpos
    have hxA : 0 < x - A := sub_pos.mpr hx.1
    have hxL : x - A ≤ L := by
      have : 1 - (2 : ℝ)⁻¹ ^ (k + 1) = A + L := by dsimp only [A, L]; rw [pow_succ']; ring
      linarith [hx.2]
    set y : ℝ := (x - A) / (L / (M : ℝ))
    have hy0 : 0 < y := div_pos hxA hstep
    have hyM : y ≤ (M : ℝ) := by
      rw [div_le_iff₀ hstep]; rwa [mul_div_cancel₀ _ hMpos.ne']
    set q : ℕ := Nat.ceil y
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy0).ne'
    have hqM : q ≤ M := Nat.ceil_le.mpr hyM
    set m : Fin M := ⟨q - 1, by omega⟩
    have hm_succ : ((m : ℝ) + 1) = (q : ℝ) := by
      have : m.1 + 1 = q := by dsimp only [m]; omega
      exact_mod_cast this
    have hm_lt : (m : ℝ) < y := by
      have hlt : (q : ℝ) - 1 < y := by linarith [Nat.ceil_lt_add_one hy0.le]
      linarith
    have hy_le : y ≤ (m : ℝ) + 1 := by rw [hm_succ]; exact Nat.le_ceil y
    have hxm : x ∈ radialSubInterval M k m := by
      refine ⟨?_, ?_⟩
      · have := (lt_div_iff₀ hstep).mp hm_lt; dsimp only [A, L] at this; linarith
      · have := (div_le_iff₀ hstep).mp hy_le; dsimp only [A, L] at this; linarith
    refine ⟨m, hxm, fun m' hm' ↦ ?_⟩
    by_contra hne
    have hdisj := radialSubInterval_pairwiseDisjoint hM
      (show ((k, m') : ℕ × Fin M) ≠ (k, m) from fun h ↦ hne (by simpa using congrArg Prod.snd h))
    exact Set.disjoint_left.mp hdisj hm' hxm
  · rintro ⟨m, hm, _⟩
    exact radialSubInterval_subset_shell hM k m hm

private noncomputable abbrev defectInt (Θ : ℂ → ℂ) (p t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))

/-- **Separated-sequence lower bound from the defect integral**: if $\Theta$ is an inner function
and $(z_n)$ is a pseudohyperbolically separated sequence in $\mathbb{D}$ on which
$\|\Theta(z_n)\| < 1/2$, then finiteness of the Besov defect integral of order $(p, q, \alpha, t)$
forces finiteness of the weighted dyadic shell count sum
$\sum_k \bigl(\#\{n : 2^{-(k+1)} \le 1 - \|z_n\| < 2^{-k}\}\,2^{-k(1 - \alpha p)}\bigr)^{q/p}$. -/
theorem dyadicShellCount_sum_lt_top_of_defect_lt_top {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) {ι : Type*} [Countable ι]
    {z : ι → ℂ} (hsep : Complex.IsDiskSeparatedSequence z)
    (hlt : ∀ n, ‖Θ (z n)‖ < 1 / 2)
    {p q α t : ℝ} (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (ht : 0 < t)
    (hdef : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal
          ((1 - ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ (p * t))) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) < ⊤) :
    (∑' k : ℕ,
      (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) < ⊤ := by
  classical
  obtain ⟨hz, δ, hδ, hpair⟩ := hsep
  set c : ℝ := min (δ / 4) (1 / 16)
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  have hc1 : c ≤ 1 / 16 := min_le_right _ _
  have hcδ : 3 * c < δ := by have : c ≤ δ / 4 := min_le_left _ _; linarith
  have hdisj_balls := separated_balls_disjoint hz hpair hc0 hc1 hcδ
  set M : ℕ := Nat.ceil (4 / c) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_inv : 1 / (M : ℝ) ≤ c / 4 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_ge : 4 / c ≤ (M : ℝ) := by have := Nat.le_ceil (4 / c); push_cast [M]; linarith
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4), one_mul]
    have := (div_le_iff₀ hc0).mp hM_ge; linarith
  set φ : ι → ℝ := fun n ↦ if 0 < (z n).arg then (z n).arg else (z n).arg + 2 * Real.pi
  have hφ_mem : ∀ n, φ n ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun n ↦ by
    dsimp only [φ]
    have h1 := Complex.neg_pi_lt_arg (z n); have h2 := Complex.arg_le_pi (z n)
    by_cases hpos : 0 < (z n).arg
    · rw [ite_eq_left hpos]; exact ⟨hpos, by linarith [Real.pi_pos]⟩
    · rw [ite_eq_right hpos]; exact ⟨by linarith, by linarith⟩
  have hφ_eq : ∀ n, z n = (‖z n‖ : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) := fun n ↦ by
    have h0 := (Complex.norm_mul_exp_arg_mul_I (z n)).symm; dsimp only [φ]
    by_cases hpos : 0 < (z n).arg
    · rwa [ite_eq_left hpos]
    · rw [ite_eq_right hpos]
      conv_lhs => rw [h0]
      congr 1
      rw [show ((((z n).arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((z n).arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set η : ι → ℝ := fun n ↦ (c / 2) * (1 - ‖z n‖)
  set arc : ι → Set ℝ := fun n ↦
    if φ n ≤ Real.pi then Set.Ioo (φ n) (φ n + η n) else Set.Ioo (φ n - η n) (φ n)
  have harc_sub : ∀ n, arc n ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun n θ hθ ↦ by
    have hη_lt : η n < Real.pi := by
      have : 1 - ‖z n‖ ≤ 1 := by linarith [norm_nonneg (z n)]
      have := Real.two_le_pi; dsimp only [η]; nlinarith
    have hφn := hφ_mem n; dsimp only [arc] at hθ
    by_cases hle : φ n ≤ Real.pi
    · rw [ite_eq_left hle] at hθ; exact ⟨hφn.1.trans hθ.1, by linarith [hθ.2]⟩
    · rw [ite_eq_right hle] at hθ; exact ⟨by linarith [hθ.1], hθ.2.le.trans hφn.2⟩
  have harc_dist : ∀ n, ∀ θ ∈ arc n, |θ - φ n| < η n := fun n θ hθ ↦ by
    dsimp only [arc] at hθ
    by_cases hle : φ n ≤ Real.pi
    · rw [ite_eq_left hle] at hθ; rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    · rw [ite_eq_right hle] at hθ; rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
  have harc_vol : ∀ n, volume (arc n) = ENNReal.ofReal (η n) := fun n ↦ by
    dsimp only [arc]
    by_cases hle : φ n ≤ Real.pi
    · rw [ite_eq_left hle, Real.volume_Ioo]; congr 1; ring
    · rw [ite_eq_right hle, Real.volume_Ioo]; congr 1; ring
  have harc_meas : ∀ n, MeasurableSet (arc n) := fun n ↦ by
    dsimp only [arc]; split_ifs <;> exact measurableSet_Ioo
  set S : ℕ → Fin M → Set ι := fun k m ↦ {n | ‖z n‖ ∈ radialSubInterval M k m}
  set N : ℕ → Fin M → ℝ≥0∞ := fun k m ↦ ∑' n : ι, (S k m).indicator (fun _ ↦ (1 : ℝ≥0∞)) n
  have hray_in_ball : ∀ (k : ℕ) (m : Fin M) {r : ℝ}, r ∈ radialSubInterval M k m →
      ∀ n ∈ S k m, ∀ θ ∈ arc n, ray r θ ∈ ball (z n) (c * (1 - ‖z n‖)) := by
    intro k m r hr n hn θ hθ
    have hshell : ‖z n‖ ∈ dyadicRadialShell k := radialSubInterval_subset_shell hM k m hn
    have h1z_ge : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ := by linarith [hshell.2]
    have hrad_diff : |r - ‖z n‖| ≤ (c / 4) * (1 - ‖z n‖) := by
      have hlen : |r - ‖z n‖| ≤ (1 / (M : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [one_div_mul_eq_div, abs_le]; constructor <;> linarith [hr.1, hr.2, hn.1, hn.2]
      exact hlen.trans (mul_le_mul hM_inv h1z_ge (by positivity) (by positivity))
    rw [mem_ball, dist_eq_norm]
    have hsplit : ray r θ - z n =
        ((r - ‖z n‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (‖z n‖ : ℂ) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ n : ℂ) * Complex.I)) := by
      conv_lhs => rw [ray, hφ_eq n]
      push_cast; ring
    have hzn1 : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
    have h1z_pos : 0 < 1 - ‖z n‖ := sub_pos.mpr hzn1
    calc ‖ray r θ - z n‖
        ≤ ‖((r - ‖z n‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(‖z n‖ : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ n : ℂ) * Complex.I))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = |r - ‖z n‖| + ‖z n‖ *
            ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ n : ℂ) * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
            mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ |r - ‖z n‖| + 1 * |θ - φ n| := add_le_add_right
          (mul_le_mul hzn1.le (norm_exp_sub_exp_le θ (φ n)) (norm_nonneg _) zero_le_one) _
      _ < (c / 4) * (1 - ‖z n‖) + (c / 2) * (1 - ‖z n‖) := by
          have hd := harc_dist n θ hθ; dsimp only [η] at hd; linarith
      _ < c * (1 - ‖z n‖) := by nlinarith
  set c₁ : ℝ := (1 / 4 : ℝ) ^ (p * t) * (c / 4)
  have hc₁_pos : 0 < c₁ := by positivity
  have hang_lb : ∀ (k : ℕ) (m : Fin M) {r : ℝ}, r ∈ radialSubInterval M k m →
      ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k) * N k m ≤ defectInt Θ p t r := by
    intro k m r hr
    have hdisj_arc : Pairwise fun n₁ n₂ : {n : ι // n ∈ S k m} ↦
        Disjoint (arc n₁.1) (arc n₂.1) := by
      rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hne; rw [Set.disjoint_left]; intro θ hθ₁ hθ₂
      exact Set.disjoint_left.mp (hdisj_balls fun h ↦ hne (Subtype.ext h))
        (hray_in_ball k m hr n₁ hn₁ θ hθ₁) (hray_in_ball k m hr n₂ hn₂ θ hθ₂)
    have hpt : ∀ n : {n : ι // n ∈ S k m}, ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k) ≤
        ∫⁻ θ in arc n.1, ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := by
      intro ⟨n, hn⟩
      have h1z_ge : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ := by
        linarith [(radialSubInterval_subset_shell hM k m hn).2]
      have hη_ge : (c / 4) * (2 : ℝ)⁻¹ ^ k ≤ η n := by
        dsimp only [η]; rw [pow_succ'] at h1z_ge; nlinarith
      calc ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k)
          = ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) * ENNReal.ofReal ((c / 4) * (2 : ℝ)⁻¹ ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [c₁]; ring
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) * volume (arc n) := by rw [harc_vol n]; gcongr
        _ = ∫⁻ _θ in arc n, ENNReal.ofReal ((1 / 4 : ℝ) ^ (p * t)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ θ in arc n, ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) :=
            setLIntegral_mono' (harc_meas n) fun θ hθ ↦ ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (by norm_num) (one_quarter_lt_one_sub_norm_inner_of_mem_ball
                hΘ (hz n) (hlt n) hc0 hc1 (hray_in_ball k m hr n hn θ hθ)).le (mul_pos hp ht).le)
    calc ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k) * N k m
        = ∑' n : {n : ι // n ∈ S k m}, ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k) := by
          dsimp only [N]
          rw [← ENNReal.tsum_mul_left, tsum_subtype (S k m) fun _ ↦
            ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k)]
          exact tsum_congr fun n ↦ by by_cases hn : n ∈ S k m <;> simp [Set.indicator, hn]
      _ ≤ ∑' n : {n : ι // n ∈ S k m},
            ∫⁻ θ in arc n.1, ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := tsum_le_tsum hpt
      _ = ∫⁻ θ in ⋃ n : {n : ι // n ∈ S k m}, arc n.1,
            ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) :=
          (lintegral_iUnion (fun (n : {n : ι // n ∈ S k m}) ↦ harc_meas n.1) hdisj_arc _).symm
      _ ≤ defectInt Θ p t r := lintegral_mono_set (Set.iUnion_subset fun n ↦ harc_sub n.1)
  have hqp : 0 < q / p := div_pos hq hp
  set c₃ : ℝ := c₁ ^ (q / p) * ((2 : ℝ)⁻¹ / (M : ℝ))
  have hc₃_pos : 0 < c₃ := by positivity
  have hpiece_lb : ∀ (k : ℕ) (m : Fin M),
      ENNReal.ofReal c₃ * (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) ≤
        ∫⁻ r in radialSubInterval M k m,
          (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
    intro k m
    have hvol : volume (radialSubInterval M k m) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ)) := by
      rw [radialSubInterval, Real.volume_Ioc]; congr 1; ring
    have hlhs : ENNReal.ofReal c₃ *
          (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) =
        ((ENNReal.ofReal (c₁ * (2 : ℝ)⁻¹ ^ k) * N k m) ^ (q / p) *
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (-α * q - 1))) *
          volume (radialSubInterval M k m) := by
      rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ hqp.le, ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le]
      have hpos_k : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
      have hreal : c₃ * (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p)) ^ (q / p) =
          (c₁ * (2 : ℝ)⁻¹ ^ k) ^ (q / p) *
            (((2 : ℝ)⁻¹ ^ k) ^ (-α * q - 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M : ℝ))) := by
        rw [Real.mul_rpow hc₁_pos.le hpos_k.le, ← Real.rpow_mul hpos_k.le, pow_succ']
        have hr1 : ((2 : ℝ)⁻¹ ^ k) ^ (q / p) * (((2 : ℝ)⁻¹ ^ k) ^ (-α * q - 1) * (2 : ℝ)⁻¹ ^ k) =
            ((2 : ℝ)⁻¹ ^ k) ^ ((1 - α * p) * (q / p)) := by
          have hr1' : ((2 : ℝ)⁻¹ ^ k) ^ (q / p) *
              (((2 : ℝ)⁻¹ ^ k) ^ (-α * q - 1) * ((2 : ℝ)⁻¹ ^ k) ^ (1 : ℝ)) =
              ((2 : ℝ)⁻¹ ^ k) ^ ((1 - α * p) * (q / p)) := by
            rw [← Real.rpow_add hpos_k, ← Real.rpow_add hpos_k]
            congr 1; field_simp [hp.ne']; ring
          simpa only [Real.rpow_one] using hr1'
        dsimp only [c₃]; rw [← hr1]; ring
      rw [mul_left_comm, ← ENNReal.ofReal_mul hc₃_pos.le, mul_comm (N k m ^ (q / p)), hreal,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    rw [hlhs, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
    have hshell := radialSubInterval_subset_shell hM k m hr
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hang_lb k m hr) hqp.le) (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (dyadicRadialShell_mem_Ioo hshell).2)
        (by linarith [hshell.1]) (by nlinarith)))
  have hsum_N : ∀ k : ℕ, dyadicShellCount z k = ∑ m : Fin M, N k m := fun k ↦ by
    dsimp only [dyadicShellCount, N]
    have hfin_tsum : ∀ s : Finset (Fin M),
        (∑ m ∈ s, ∑' n : ι, (S k m).indicator (fun _ ↦ (1 : ℝ≥0∞)) n) =
        ∑' n : ι, ∑ m ∈ s, (S k m).indicator (fun _ ↦ (1 : ℝ≥0∞)) n := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        rw [Finset.sum_insert hm, ih, ← tsum_add]
        exact tsum_congr fun n ↦
          (Finset.sum_insert (f := fun m' ↦ (S k m').indicator (fun _ ↦ (1 : ℝ≥0∞)) n) hm).symm
    rw [hfin_tsum Finset.univ]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖z n‖ ∧ 1 - ‖z n‖ < (2 : ℝ)⁻¹ ^ k
    · rw [ite_eq_left hn]
      obtain ⟨m₀, hm₀, huniq⟩ := (mem_dyadicRadialShell_iff_existsUnique_subInterval hM k
        (x := ‖z n‖)).mp ⟨by linarith [hn.2], by linarith [hn.1]⟩
      symm
      rw [Finset.sum_eq_single m₀]
      · exact Set.indicator_of_mem (show n ∈ S k m₀ from hm₀) _
      · exact fun m _ hm ↦ Set.indicator_of_notMem (show n ∉ S k m from fun h ↦ hm (huniq m h)) _
      · exact fun h ↦ absurd (Finset.mem_univ m₀) h
    · rw [ite_eq_right hn]
      symm
      refine Finset.sum_eq_zero fun m _ ↦
        Set.indicator_of_notMem (show n ∉ S k m from fun hm ↦ hn ?_) _
      have hs := radialSubInterval_subset_shell hM k m hm
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hstep1 :
      ∑' k : ℕ, (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) ≤
      (M : ℝ≥0∞) ^ (q / p) * ∑' k : ℕ, ∑ m : Fin M,
        (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k ↦ by
      rw [hsum_N k, Finset.sum_mul]; exact ennreal_finset_sum_rpow_le hM hqp _
  have hstep2 : ENNReal.ofReal c₃ * ∑' k : ℕ, ∑ m : Fin M,
        (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) ≤
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
    calc _ = ∑' k : ℕ, ∑ m : Fin M, ENNReal.ofReal c₃ *
            (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ Finset.mul_sum _ _ _
      _ ≤ ∑' k : ℕ, ∑ m : Fin M, ∫⁻ r in radialSubInterval M k m,
            (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
          tsum_le_tsum fun k ↦ Finset.sum_le_sum fun m _ ↦ hpiece_lb k m
      _ = ∑' p' : ℕ × Fin M, ∫⁻ r in radialSubInterval M p'.1 p'.2,
            (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
          rw [tsum_prod']; exact tsum_congr fun k ↦ (tsum_fintype _).symm
      _ = ∫⁻ r in ⋃ p' : ℕ × Fin M, radialSubInterval M p'.1 p'.2,
            (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) :=
          (lintegral_iUnion (fun _ ↦ measurableSet_Ioc)
            (radialSubInterval_pairwiseDisjoint hM) _).symm
      _ ≤ _ := lintegral_mono_set (Set.iUnion_subset fun ⟨k, m⟩ r hr ↦
          dyadicRadialShell_mem_Ioo (radialSubInterval_subset_shell hM k m hr))
  have htotal : ENNReal.ofReal c₃ *
        ∑' k : ℕ,
          (dyadicShellCount z k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p) ≤
      (M : ℝ≥0∞) ^ (q / p) * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (defectInt Θ p t r) ^ (q / p) * ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
    calc ENNReal.ofReal c₃ * _ ≤ ENNReal.ofReal c₃ * ((M : ℝ≥0∞) ^ (q / p) *
            ∑' k : ℕ, ∑ m : Fin M,
              (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) := by gcongr
      _ = (M : ℝ≥0∞) ^ (q / p) * (ENNReal.ofReal c₃ * ∑' k : ℕ, ∑ m : Fin M,
            (N k m * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) := by ring
      _ ≤ _ := by gcongr
  have hlt_top := htotal.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hqp.le (ENNReal.natCast_ne_top M)) hdef)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₃_pos).ne'] at hlt_top
  exact lt_irrefl ⊤ hlt_top

end DefectLowerBound

end PaperLib.Analysis.InnerFunctionRegularity
