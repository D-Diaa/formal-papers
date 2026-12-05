module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Prestarlike.StieltjesClass

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Universal Characterization of Universally Prestarlike Functions

Global slit-plane continuation of the Ruscheweyh operator $\Delta^a$ via the Möbius pullback
identity and the Ruscheweyh–Salinas–Sugawa theorem characterizing
$\mathcal{R}_\alpha^{(\mathrm{u})}$ via the Stieltjes class $\mathcal{T}$.

## Main declarations

- `Complex.ruscheweyhOpSlit`, `Complex.ruscheweyhOpSlit_def`, `Complex.ruscheweyhOpSlit_eqOn_ball`,
  `Complex.analyticOnNhd_ruscheweyhOpSlit`, `Complex.differentiableOn_ruscheweyhOpSlit`,
  `Complex.IsNormalizedHolomorphicOn.ruscheweyhOpSlit`,
  `Complex.ruscheweyhOp_comp_universalMoebius`, `Complex.dslope_ruscheweyhOp_comp_universalMoebius`,
  `Complex.ruscheweyhOpSlit_add_one_eq`, `Complex.dslope_ruscheweyhOpSlit_add_one_eq`,
  `Complex.ruscheweyhOpSlit_add_one_div_eq`, `Complex.ruscheweyhOpSlit_integral_geometric`.
- `Complex.dslope_ruscheweyhOpSlit_eq_exp_integral_log`,
  `Complex.isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass`,
  `Complex.isUniversallyPrestarlikeOfOrder_iff_exists_inUnitStieltjesClass`,
  `Complex.isUniversallyPrestarlikeOfOrder_one_sub_half_iff`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal

namespace Complex

/-! ### 1. Pochhammer identities and local Möbius pullback formula -/

private lemma differentiableOn_pullback {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ} (hγt : ‖γ + (t : ℂ)‖ ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) (Metric.ball 0 1) :=
  (differentiableOn_const γ⁻¹).mul (hf.comp (differentiableOn_universalMoebius γ ht)
    (mapsTo_universalMoebius_slitPlaneOne ht hγt))

private lemma eqOn_slitPlaneOne_of_eventuallyEq_zero {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F slitPlaneOne) (hG : DifferentiableOn ℂ G slitPlaneOne)
    (hFG : F =ᶠ[𝓝 (0 : ℂ)] G) : Set.EqOn F G slitPlaneOne :=
  (hF.analyticOnNhd isOpen_slitPlaneOne).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd isOpen_slitPlaneOne) isConnected_slitPlaneOne.isPreconnected
    zero_mem_slitPlaneOne hFG

private lemma eqOn_slitPlaneOne_of_nhdsNE_zero {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F slitPlaneOne) (hG : DifferentiableOn ℂ G slitPlaneOne)
    (hFG : F =ᶠ[𝓝[≠] (0 : ℂ)] G) : Set.EqOn F G slitPlaneOne :=
  (hF.analyticOnNhd isOpen_slitPlaneOne).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd isOpen_slitPlaneOne) isConnected_slitPlaneOne.isPreconnected
    zero_mem_slitPlaneOne hFG.frequently

private lemma poch_div_fac_mul_eq (a : ℝ) (n k : ℕ) :
    ((ascPochhammer ℝ (n + k)).eval a / (n + k)!) *
        ((ascPochhammer ℝ k).eval ((n + 1 : ℕ) : ℝ) / k !) =
      ((ascPochhammer ℝ n).eval a / n !) * ((ascPochhammer ℝ k).eval (a + n) / k !) := by
  have hadd : ∀ j : ℕ, (ascPochhammer ℝ (n + j)).eval a =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ j).eval (a + n) := fun j ↦ by
    induction j with | zero => simp | succ j ih =>
      rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  have hfac : (ascPochhammer ℝ k).eval ((n + 1 : ℕ) : ℝ) * n ! = ((n + k)! : ℝ) := by
    induction k with | zero => simp | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, ← Nat.add_assoc, Nat.factorial_succ]
      push_cast; ring
  rw [hadd k]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  linear_combination (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ k).eval (a + n) * hfac

private lemma norm_ascPochhammer_div_factorial_le (a : ℝ) (n k : ℕ) :
    ‖(((ascPochhammer ℝ k).eval (a + n) / k ! : ℝ) : ℂ)‖ ≤
      (ascPochhammer ℝ k).eval (|a| + n) / k ! := by
  rw [norm_real, Real.norm_eq_abs, abs_div,
    show |(k ! : ℝ)| = (k ! : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr; induction k with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hstep : |a + n + (k : ℝ)| ≤ |a| + n + (k : ℝ) := by
      linarith [abs_add_le (a + n) (k : ℝ), abs_add_le a (n : ℝ),
        abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
        abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    refine mul_le_mul ih hstep (abs_nonneg _) ?_
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ |a| + n) with h | h
    · rw [← h, ascPochhammer_eval_zero]; split_ifs <;> norm_num
    · exact (ascPochhammer_pos k _ h).le

private lemma hasSum_poch_real (b : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / n ! * r ^ n) ((1 - r) ^ (-b)) := by
  have hc := (Complex.continuous_re.tendsto _).comp <| hasSum_one_sub_cpow_neg b (z := (r : ℂ))
    (by simp [Real.norm_of_nonneg hr0, hr1])
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_neg, ← ofReal_cpow (sub_pos.mpr hr1).le, ofReal_re] at hc
  exact hc.congr fun _ ↦ by simp [← ofReal_pow]

private lemma one_sub_mul_mem_slitPlane_of_ball {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) : 1 - (t : ℂ) * u ∈ slitPlane :=
  one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt (mem_ball_zero_iff.mp hu)))

private lemma small_ball_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ u : ℂ}
    (hu : ‖u‖ < min (1 / 4) (1 / (4 * (‖γ‖ + 1)))) :
    ‖(t : ℂ) * u‖ < 1 / 4 ∧ ‖γ‖ * ‖u‖ < 1 / 4 ∧ universalMoebius γ t u ∈ Metric.ball (0 : ℂ) 1 := by
  have htu : ‖(t : ℂ) * u‖ < 1 / 4 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt (hu.trans_le (min_le_left _ _))
  have hγu : ‖γ‖ * ‖u‖ < 1 / 4 := by
    have := (lt_div_iff₀ (by positivity)).mp (hu.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg u, norm_nonneg γ]
  have hden := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * u); rw [norm_one] at hden
  exact ⟨htu, hγu, mem_ball_zero_iff.mpr (by
    rw [universalMoebius_apply, norm_div, norm_mul, div_lt_iff₀ (by linarith)]; linarith)⟩

private def doublePochTerm (a : ℝ) (c : ℕ → ℂ) (γ t u : ℂ) (p : ℕ × ℕ) : ℂ :=
  c p.1 * γ ^ p.1 * u ^ (p.1 + 1) *
    ((((ascPochhammer ℝ p.2).eval (a + p.1) / p.2! : ℝ) : ℂ) * (t * u) ^ p.2)

private lemma summable_double_poch (a : ℝ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ u : ℂ} (hu : ‖u‖ < min (1 / 4) (1 / (4 * (‖γ‖ + 1)))) :
    Summable (doublePochTerm a (fun n ↦ taylorCoeffZero h (n + 1)) γ t u) := by
  obtain ⟨htu, hγu, -⟩ := small_ball_bounds ht hu
  obtain ⟨C, _, hbd⟩ := (FormalMultilinearSeries.ofScalars ℂ
    (taylorCoeffZero h)).norm_mul_pow_le_of_lt_radius
    ((show ((3 / 4 : ℝ≥0) : ℝ≥0∞) < 1 by exact_mod_cast (by norm_num : (3 / 4 : ℝ) < 1)).trans_le
      (hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le)
  let c : ℕ → ℂ := fun n ↦ taylorCoeffZero h (n + 1)
  have hc : ∀ n : ℕ, ‖c n‖ ≤ C * (4 / 3 : ℝ) ^ (n + 1) := fun n ↦ by
    have h1 := hbd (n + 1); rw [FormalMultilinearSeries.ofScalars_norm] at h1
    rw [show (4 / 3 : ℝ) ^ (n + 1) = ((3 / 4 : ℝ) ^ (n + 1))⁻¹ by rw [← inv_pow]; norm_num,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; simpa [c] using h1
  have hinner : ∀ n k : ℕ, ‖doublePochTerm a c γ t u (n, k)‖ ≤ ‖c n * γ ^ n * u ^ (n + 1)‖ *
      ((ascPochhammer ℝ k).eval (|a| + n) / k ! * ‖(t : ℂ) * u‖ ^ k) := fun n k ↦ by
    dsimp only [doublePochTerm]; rw [norm_mul (c n * γ ^ n * u ^ (n + 1)),
      norm_mul (((ascPochhammer ℝ k).eval (a + n) / k ! : ℝ) : ℂ), norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (norm_ascPochhammer_div_factorial_le a n k) (by positivity)) (norm_nonneg _)
  have hbn : ∀ n : ℕ, HasSum (fun k ↦ (ascPochhammer ℝ k).eval (|a| + n) / k ! * ‖(t : ℂ) * u‖ ^ k)
      ((1 - ‖(t : ℂ) * u‖) ^ (-(|a| + n))) :=
    fun n ↦ hasSum_poch_real (|a| + n) (norm_nonneg _) (by linarith)
  have hrow : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖doublePochTerm a c γ t u (n, k)‖) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hinner n) ((hbn n).summable.mul_left _)
  have hgeom : Summable (fun n : ℕ ↦ (C * (4 / 3 : ℝ) * ‖u‖ * (3 / 4 : ℝ) ^ (-|a|)) *
      (16 / 9 * (‖γ‖ * ‖u‖)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  refine Summable.of_norm <| (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hrow,
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom⟩
  have hrow_le : ∑' k : ℕ, ‖doublePochTerm a c γ t u (n, k)‖ ≤
      ‖c n * γ ^ n * u ^ (n + 1)‖ * (1 - ‖(t : ℂ) * u‖) ^ (-(|a| + n)) := by
    rw [← (hbn n).tsum_eq, ← tsum_mul_left]
    exact (hrow n).tsum_le_tsum (hinner n) ((hbn n).summable.mul_left _)
  have hrpow : (1 - ‖(t : ℂ) * u‖) ^ (-(|a| + n)) ≤ (3 / 4 : ℝ) ^ (-|a|) * (4 / 3 : ℝ) ^ n := by
    refine (show (1 - ‖(t : ℂ) * u‖) ^ (-(|a| + n)) ≤ (3 / 4 : ℝ) ^ (-(|a| + n)) by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) (by linarith)
        (by positivity))).trans_eq ?_
    rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; norm_num
  have hcn : ‖c n * γ ^ n * u ^ (n + 1)‖ ≤ C * (4 / 3 : ℝ) ^ (n + 1) * ‖γ‖ ^ n * ‖u‖ ^ (n + 1) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    nlinarith [hc n, (by positivity : 0 ≤ ‖γ‖ ^ n * ‖u‖ ^ (n + 1))]
  exact (hrow_le.trans (mul_le_mul hcn hrpow (Real.rpow_nonneg (by linarith) _)
    (by positivity))).trans_eq (by
      rw [mul_pow, mul_pow, show (16 / 9 : ℝ) ^ n = (4 / 3 : ℝ) ^ n * (4 / 3 : ℝ) ^ n by
        rw [← mul_pow]; norm_num, pow_succ (4 / 3 : ℝ), pow_succ ‖u‖]; ring)

private lemma hasSum_antidiag_double_poch (a : ℝ) {c : ℕ → ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {γ u : ℂ} (hγ : γ ≠ 0) (hu : ‖u‖ < min (1 / 4) (1 / (4 * (‖γ‖ + 1))))
    (hG_summ : Summable (doublePochTerm a c γ t u)) {S : ℂ}
    (hS : HasSum (fun n : ℕ ↦ c n * (universalMoebius γ t u) ^ (n + 1)) S) :
    HasSum (fun m : ℕ ↦ (∑ n ∈ Finset.range (m + 1), c n * γ ^ n * (t : ℂ) ^ (m - n) *
        (((ascPochhammer ℝ (m - n)).eval (a + n) / (m - n)! : ℝ) : ℂ)) *
          u ^ (m + 1)) ((1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ * S) := by
  let A : ℕ → ℂ := fun m ↦ (∑ n ∈ Finset.range (m + 1), c n * γ ^ n * (t : ℂ) ^ (m - n) *
    (((ascPochhammer ℝ (m - n)).eval (a + n) / (m - n)! : ℝ) : ℂ)) * u ^ (m + 1)
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((hu.trans_le (min_le_left _ _)).trans (by norm_num))
  have hden_ne := slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_ball ht hu_ball)
  have hG_anti : Summable (fun x : Σ m : ℕ, Finset.antidiagonal m ↦
      doublePochTerm a c γ t u (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hG_summ
  have hinner : ∀ n : ℕ, ∑' k : ℕ, doublePochTerm a c γ t u (n, k) =
      ((1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹) *
        (c n * (universalMoebius γ t u) ^ (n + 1)) := fun n ↦ by
    have hts : ∑' k : ℕ, doublePochTerm a c γ t u (n, k) =
        c n * γ ^ n * u ^ (n + 1) * (1 - (t : ℂ) * u) ^ (-((a + n : ℝ) : ℂ)) :=
      ((hasSum_one_sub_cpow_neg (a + n) (mem_ball_zero_iff.mpr
        ((small_ball_bounds ht hu).1.trans (by norm_num)))).mul_left
        (c n * γ ^ n * u ^ (n + 1))).tsum_eq
    rw [hts, show (1 - (t : ℂ) * u) ^ (-((a + n : ℝ) : ℂ)) =
        (1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * ((1 - (t : ℂ) * u) ^ (n + 1))⁻¹ by
      rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hden_ne]; congr 1; push_cast; ring,
      universalMoebius_apply, div_pow, mul_pow, pow_succ γ]; field_simp [hγ]
  have hfib : ∀ m : ℕ, ∑' x : Finset.antidiagonal m,
      doublePochTerm a c γ t u (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, x⟩) =
      A m := fun m ↦ by
    rw [tsum_fintype]; change ∑ x : Finset.antidiagonal m, doublePochTerm a c γ t u x.1 = A m
    dsimp only [A]; rw [Finset.sum_coe_sort (Finset.antidiagonal m) (doublePochTerm a c γ t u),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n l ↦ doublePochTerm a c γ t u (n, l)),
      Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hupow : u ^ (n + 1) * u ^ (m - n) = u ^ (m + 1) := by
      have := Finset.mem_range.mp hn; rw [← pow_add, show n + 1 + (m - n) = m + 1 by omega]
    dsimp only [doublePochTerm]; rw [mul_pow]; linear_combination c n * γ ^ n * (t : ℂ) ^ (m - n) *
      (((ascPochhammer ℝ (m - n)).eval (a + n) / (m - n)! : ℝ) : ℂ) * hupow
  have htsum : ∑' m : ℕ, A m = (1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ * S := by
    rw [← (hS.mul_left ((1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹)).tsum_eq]; simp_rw [← hinner]
    rw [← hG_summ.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
      (doublePochTerm a c γ t u), hG_anti.tsum_sigma]; exact tsum_congr fun m ↦ (hfib m).symm
  exact htsum ▸ (hG_anti.sigma.congr hfib).hasSum

private lemma ruscheweyhOp_comp_universalMoebius_small (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ} (hγ : γ ≠ 0) (hγt : ‖γ + (t : ℂ)‖ ≤ 1)
    {u : ℂ} (hu_small : ‖u‖ < min (1 / 4) (1 / (4 * (‖γ‖ + 1)))) :
    ruscheweyhOp a (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) u =
      (1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ * ruscheweyhOp a f (universalMoebius γ t u) := by
  have hf_ball := hf.mono ball_zero_one_subset_slitPlaneOne
  have hcoeff : ∀ m : ℕ, taylorCoeffZero (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) (m + 1) =
      ∑ n ∈ Finset.range (m + 1), taylorCoeffZero f (n + 1) * γ ^ n * (t : ℂ) ^ (m - n) *
        (((ascPochhammer ℝ (m - n)).eval ((n + 1 : ℕ) : ℝ) / (m - n)! : ℝ) : ℂ) := fun m ↦ by
    let b : ℕ → ℂ := fun k ↦ Nat.casesOn k 0 fun j ↦ ∑ n ∈ Finset.range (j + 1),
      taylorCoeffZero f (n + 1) * γ ^ n * (t : ℂ) ^ (j - n) *
        (((ascPochhammer ℝ (j - n)).eval ((n + 1 : ℕ) : ℝ) / (j - n)! : ℝ) : ℂ)
    have hp_b : HasFPowerSeriesAt (fun z ↦ γ⁻¹ * f (universalMoebius γ t z))
        (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
      rw [hasFPowerSeriesAt_iff]; filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
        (lt_min (by norm_num) (by positivity) : 0 < min (1 / 4) (1 / (4 * (‖γ‖ + 1))))] with z hz
      have hz' := mem_ball_zero_iff.mp hz
      have hf_sum := hasSum_taylorCoeffZero_mul_pow hf_ball (small_ball_bounds ht hz').2.2
      rw [← hasSum_nat_add_iff' 1] at hf_sum
      simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf0, zero_mul, sub_zero] at hf_sum
      have hsum1 := hasSum_antidiag_double_poch 1 ht hγ hz' (summable_double_poch 1 hf_ball ht hz')
        hf_sum; rw [zero_add]; exact (hasSum_nat_add_iff' (f := fun k ↦ z ^ k •
        (FormalMultilinearSeries.ofScalars ℂ b).coeff k) 1).mp <| by
          simpa [b, smul_eq_mul, mul_comm (z ^ _), sub_self, cpow_zero, one_mul,
            show ∀ n : ℕ, (1 : ℝ) + n = ((n + 1 : ℕ) : ℝ) from fun n ↦ by push_cast; ring]
            using hsum1
    exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      ((hasFPowerSeriesOnBall_taylorCoeffZero
        (differentiableOn_pullback hf ht hγt)).hasFPowerSeriesAt.eq_formalMultilinearSeries
        hp_b)) (m + 1)
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((hu_small.trans_le (min_le_left _ _)).trans (by norm_num))
  have h1 := hasSum_antidiag_double_poch a ht hγ hu_small
    ((summable_double_poch a (differentiableOn_ruscheweyhOp a hf_ball) ht hu_small).congr
      fun p ↦ by simp [doublePochTerm, taylorCoeffZero_ruscheweyhOp_succ a hf_ball])
    (hasSum_ruscheweyhOp a hf_ball (small_ball_bounds ht hu_small).2.2)
  refine (hasSum_ruscheweyhOp a (differentiableOn_pullback hf ht hγt) hu_ball).unique
    (h1.congr_fun fun m ↦ ?_)
  rw [hcoeff m, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hpochC : (((ascPochhammer ℝ n).eval a / n ! : ℝ) : ℂ) *
      (((ascPochhammer ℝ (m - n)).eval (a + n) / (m - n)! : ℝ) : ℂ) =
      (((ascPochhammer ℝ m).eval a / m ! : ℝ) : ℂ) *
        (((ascPochhammer ℝ (m - n)).eval ((n + 1 : ℕ) : ℝ) / (m - n)! : ℝ) : ℂ) := by
    have h := (poch_div_fac_mul_eq a n (m - n)).symm
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))] at h; exact_mod_cast h
  linear_combination -taylorCoeffZero f (n + 1) * γ ^ n * (t : ℂ) ^ (m - n) * hpochC

/-! ### 2. Half-plane atlas and global slit-plane continuation `ruscheweyhOpSlit` -/

private def slitHalfPlane (γ : ℂ) : Set ℂ := {w : ℂ | ‖w‖ < ‖γ + w‖}

private lemma isOpen_slitHalfPlane (γ : ℂ) : IsOpen (slitHalfPlane γ) :=
  isOpen_lt continuous_norm (continuous_const.add continuous_id).norm

private lemma zero_mem_slitHalfPlane {γ : ℂ} (hγ : γ ≠ 0) : (0 : ℂ) ∈ slitHalfPlane γ := by
  change ‖(0 : ℂ)‖ < ‖γ + 0‖; simp [norm_pos_iff.mpr hγ]

private lemma mem_slitHalfPlane_iff_re {γ w : ℂ} :
    w ∈ slitHalfPlane γ ↔ 0 < normSq γ + 2 * (γ * starRingEnd ℂ w).re := by
  change ‖w‖ < ‖γ + w‖ ↔ _; rw [← sq_lt_sq₀ (norm_nonneg w) (norm_nonneg (γ + w)),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    show normSq (γ + w) = normSq γ + 2 * (γ * starRingEnd ℂ w).re + normSq w by
      simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring]
  constructor <;> intro _ <;> linarith

private lemma convex_slitHalfPlane (γ : ℂ) : Convex ℝ (slitHalfPlane γ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab; rw [mem_slitHalfPlane_iff_re] at hw₁ hw₂ ⊢
  rw [show (γ * starRingEnd ℂ (a • w₁ + b • w₂)).re =
      a * (γ * starRingEnd ℂ w₁).re + b * (γ * starRingEnd ℂ w₂).re by
    simp only [Complex.real_smul, map_add, map_mul, conj_ofReal, mul_add, add_re, mul_re, mul_im,
      ofReal_re, ofReal_im]; ring,
    show normSq γ + 2 * (a * (γ * starRingEnd ℂ w₁).re + b * (γ * starRingEnd ℂ w₂).re) =
      a * (normSq γ + 2 * (γ * starRingEnd ℂ w₁).re) +
        b * (normSq γ + 2 * (γ * starRingEnd ℂ w₂).re) by linear_combination -normSq γ * hab]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [show b = 1 by linarith]; simpa using hw₂
  · linarith [mul_pos hapos hw₁, mul_nonneg hb hw₂.le]

private lemma slitHalfPlane_spec {γ w : ℂ} (hw : w ∈ slitHalfPlane γ) :
    γ + w ≠ 0 ∧ w / (γ + w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hne : γ + w ≠ 0 := fun h ↦ by
    have hlt : ‖w‖ < ‖γ + w‖ := hw; rw [h, norm_zero] at hlt; linarith [norm_nonneg w]
  exact ⟨hne, (mem_ball_zero_iff.trans (by rw [norm_div])).mpr
    ((div_lt_one (norm_pos_iff.mpr hne)).mpr hw)⟩

private lemma universalMoebius_div_add {γ w : ℂ} (h : γ + w ≠ 0) (hγ : γ ≠ 0) :
    universalMoebius γ 1 (w / (γ + w)) = w := by
  rw [universalMoebius_apply, ofReal_one, one_mul,
    show 1 - w / (γ + w) = γ / (γ + w) by field_simp [h]; ring]; field_simp [h, hγ]

private def chartParam (w : ℂ) : ℂ := (w - 1) / (‖w - 1‖ : ℂ) - 1

private lemma chartParam_spec {w : ℂ} (hw : w ∈ slitPlaneOne) :
    chartParam w ≠ 0 ∧ ‖chartParam w + 1‖ = 1 ∧ w ∈ slitHalfPlane (chartParam w) := by
  have hnorm_pos : (0 : ℝ) < ‖w - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ not_mem_slitPlaneOne_one (h ▸ hw))
  refine ⟨fun h ↦ ?_, by
    rw [chartParam, sub_add_cancel, norm_div, norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne'], ?_⟩
  · have hmul := (div_eq_one_iff_eq (ofReal_ne_zero.mpr hnorm_pos.ne')).mp (sub_eq_zero.mp h)
    rw [show w = ((1 + ‖w - 1‖ : ℝ) : ℂ) by push_cast; linear_combination hmul,
      mem_slitPlaneOne_iff, ofReal_im, ofReal_re] at hw; simp at hw; linarith
  · change ‖w‖ < ‖chartParam w + w‖
    rw [show chartParam w + w = ((1 + ‖w - 1‖ : ℝ) : ℂ) * ((w - 1) / (‖w - 1‖ : ℂ)) by
        dsimp only [chartParam]; push_cast; field_simp [ofReal_ne_zero.mpr hnorm_pos.ne']; ring,
      norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_real,
      Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
    have hre_lt : (w - 1).re < ‖w - 1‖ := by
      by_contra! hle; have hns := normSq_eq_norm_sq (w - 1); rw [normSq_apply] at hns
      have him : (w - 1).im = 0 := by nlinarith [norm_nonneg (w - 1)]
      rcases mem_slitPlaneOne_iff.mp hw with h0 | hre
      · exact h0 (by simpa using him)
      · rw [sub_re, one_re] at hle; linarith
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← normSq_eq_norm_sq, show normSq w = 1 + 2 * (w - 1).re + normSq (w - 1) by
      simp only [normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]; ring, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - 1)]

private def ruscheweyhChart (a : ℝ) (f : ℂ → ℂ) (γ : ℂ) (w : ℂ) : ℂ :=
  γ * (1 - w / (γ + w)) ^ ((a - 1 : ℝ) : ℂ) *
    ruscheweyhOp a (fun u ↦ γ⁻¹ * f (universalMoebius γ 1 u)) (w / (γ + w))

private lemma analyticOnNhd_ruscheweyhChart (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) {γ : ℂ} (hγ1 : ‖γ + 1‖ ≤ 1) :
    AnalyticOnNhd ℂ (ruscheweyhChart a f γ) (slitHalfPlane γ) := by
  have hg_diff := differentiableOn_pullback hf ⟨zero_le_one, le_rfl⟩ (by simpa using hγ1)
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_slitHalfPlane γ)
  obtain ⟨hγw, hball⟩ := slitHalfPlane_spec hw
  have hmap : DifferentiableAt ℂ (fun z : ℂ ↦ z / (γ + z)) w :=
    differentiableAt_id.div ((differentiableAt_const γ).add differentiableAt_id) hγw
  exact (((differentiableAt_const γ).mul (((differentiableAt_const (1 : ℂ)).sub hmap).cpow_const
    (c := ((a - 1 : ℝ) : ℂ)) (one_sub_mem_slitPlane_iff.mpr
      (ball_zero_one_subset_slitPlaneOne hball)))).mul
    (((differentiableOn_ruscheweyhOp a hg_diff).differentiableAt
      (isOpen_ball.mem_nhds hball)).comp w hmap)).differentiableWithinAt

private lemma ruscheweyhChart_eventuallyEq_ruscheweyhOp (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) :
    ruscheweyhChart a f γ =ᶠ[𝓝 (0 : ℂ)] ruscheweyhOp a f := by
  have hcont : ContinuousAt (fun z : ℂ ↦ z / (γ + z)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp [hγ])
  have hmem : (fun z : ℂ ↦ z / (γ + z)) ⁻¹' Metric.ball 0 (min (1 / 4) (1 / (4 * (‖γ‖ + 1)))) ∈
      𝓝 (0 : ℂ) := hcont.preimage_mem_nhds ((show (0 : ℂ) / (γ + 0) = 0 by simp).symm ▸
    Metric.ball_mem_nhds (0 : ℂ) (lt_min (by norm_num) (by positivity)))
  filter_upwards [(isOpen_slitHalfPlane γ).mem_nhds (zero_mem_slitHalfPlane hγ), hmem]
    with w hw hw_small; obtain ⟨hγw, hball⟩ := slitHalfPlane_spec hw
  rw [ruscheweyhChart, ruscheweyhOp_comp_universalMoebius_small a hf hf0 ⟨zero_le_one, le_rfl⟩ hγ
      (by simpa using hγ1) (mem_ball_zero_iff.mp hw_small),
    universalMoebius_div_add hγw hγ, ofReal_one, one_mul]; have h1u_ne := slitPlane_ne_zero
    (one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hball))
  rw [show γ * (1 - w / (γ + w)) ^ ((a - 1 : ℝ) : ℂ) *
        ((1 - w / (γ + w)) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ * ruscheweyhOp a f w) =
      (γ * γ⁻¹) * ((1 - w / (γ + w)) ^ ((a - 1 : ℝ) : ℂ) *
        (1 - w / (γ + w)) ^ ((1 - a : ℝ) : ℂ)) * ruscheweyhOp a f w by ring,
    mul_inv_cancel₀ hγ, ← cpow_add _ _ h1u_ne,
    show ((a - 1 : ℝ) : ℂ) + ((1 - a : ℝ) : ℂ) = 0 by push_cast; ring, cpow_zero]; ring

/-- The global slit-plane continuation of `Complex.ruscheweyhOp a f` to `Complex.slitPlaneOne` via
the universal Möbius half-plane chart atlas. -/
def ruscheweyhOpSlit (a : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ := let γ := (w - 1) / (‖w - 1‖ : ℂ) - 1
  γ * (1 - w / (γ + w)) ^ ((a - 1 : ℝ) : ℂ) *
    ruscheweyhOp a (fun u ↦ γ⁻¹ * f (universalMoebius γ 1 u)) (w / (γ + w))

/-- Definitional equation for `Complex.ruscheweyhOpSlit`. -/
theorem ruscheweyhOpSlit_def (a : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    ruscheweyhOpSlit a f w = let γ := (w - 1) / (‖w - 1‖ : ℂ) - 1
      γ * (1 - w / (γ + w)) ^ ((a - 1 : ℝ) : ℂ) *
        ruscheweyhOp a (fun u ↦ γ⁻¹ * f (universalMoebius γ 1 u)) (w / (γ + w)) := rfl

private lemma ruscheweyhOpSlit_eq_chart (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) {w : ℂ} (hw : w ∈ slitHalfPlane γ) :
    ruscheweyhOpSlit a f w = ruscheweyhChart a f γ w := by
  have hw_slit : w ∈ slitPlaneOne := (universalMoebius_div_add (slitHalfPlane_spec hw).1 hγ) ▸
    mapsTo_universalMoebius_slitPlaneOne ⟨zero_le_one, le_rfl⟩ (by simpa using hγ1)
      (slitHalfPlane_spec hw).2
  obtain ⟨hγw, hγw1, hwU⟩ := chartParam_spec hw_slit
  exact ((analyticOnNhd_ruscheweyhChart a hf hγw1.le).mono
    Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_ruscheweyhChart a hf hγ1).mono Set.inter_subset_right)
    ((convex_slitHalfPlane _).inter (convex_slitHalfPlane γ)).isPreconnected
    ⟨zero_mem_slitHalfPlane hγw, zero_mem_slitHalfPlane hγ⟩
    ((ruscheweyhChart_eventuallyEq_ruscheweyhOp a hf hf0 hγw hγw1.le).trans
      (ruscheweyhChart_eventuallyEq_ruscheweyhOp a hf hf0 hγ hγ1).symm) ⟨hwU, hw⟩

/-- `Complex.ruscheweyhOpSlit a f` is complex analytic on `Complex.slitPlaneOne`. -/
theorem analyticOnNhd_ruscheweyhOpSlit (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) :
    AnalyticOnNhd ℂ (ruscheweyhOpSlit a f) slitPlaneOne := fun w hw ↦ by
  obtain ⟨hγ, hγ1, hwU⟩ := chartParam_spec hw
  exact (analyticOnNhd_ruscheweyhChart a hf hγ1.le w hwU).congr
    (Filter.eventually_of_mem ((isOpen_slitHalfPlane _).mem_nhds hwU) fun _ hz ↦
      (ruscheweyhOpSlit_eq_chart a hf hf0 hγ hγ1.le hz).symm)

/-- `Complex.ruscheweyhOpSlit a f` is complex differentiable on `Complex.slitPlaneOne`. -/
theorem differentiableOn_ruscheweyhOpSlit (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) :
    DifferentiableOn ℂ (ruscheweyhOpSlit a f) slitPlaneOne :=
  (analyticOnNhd_ruscheweyhOpSlit a hf hf0).differentiableOn

private lemma differentiableOn_dslope_ruscheweyhOpSlit (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) :
    DifferentiableOn ℂ (dslope (ruscheweyhOpSlit a f) 0) slitPlaneOne :=
  (differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr
    (differentiableOn_ruscheweyhOpSlit a hf hf0)

/-- `Complex.ruscheweyhOpSlit a f` agrees with `Complex.ruscheweyhOp a f` on `Metric.ball 0 1`. -/
theorem ruscheweyhOpSlit_eqOn_ball (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) :
    Set.EqOn (ruscheweyhOpSlit a f) (ruscheweyhOp a f) (Metric.ball 0 1) := by
  have hγ : (-1 : ℂ) ≠ 0 := by norm_num
  have hev₁ : ruscheweyhOpSlit a f =ᶠ[𝓝 (0 : ℂ)] ruscheweyhChart a f (-1) :=
    Filter.eventually_of_mem ((isOpen_slitHalfPlane _).mem_nhds (zero_mem_slitHalfPlane hγ))
      fun _ hz ↦ ruscheweyhOpSlit_eq_chart a hf hf0 hγ (by simp) hz
  exact ((analyticOnNhd_ruscheweyhOpSlit a hf hf0).mono
    ball_zero_one_subset_slitPlaneOne).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_ruscheweyhOp a (hf.mono ball_zero_one_subset_slitPlaneOne))
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos)
    (hev₁.trans (ruscheweyhChart_eventuallyEq_ruscheweyhOp a hf hf0 hγ (by simp)))

/-- `Complex.ruscheweyhOpSlit a` preserves `Complex.IsNormalizedHolomorphicOn slitPlaneOne`. -/
theorem IsNormalizedHolomorphicOn.ruscheweyhOpSlit (a : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f) :
    IsNormalizedHolomorphicOn slitPlaneOne (ruscheweyhOpSlit a f) := by
  have heq := ruscheweyhOpSlit_eqOn_ball a hf.1 hf.2.1
  have hR := (hf.mono ball_zero_one_subset_slitPlaneOne).ruscheweyhOp a
  exact ⟨differentiableOn_ruscheweyhOpSlit a hf.1 hf.2.1, (heq (mem_ball_self one_pos)).trans
    hR.2.1, ((heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq
      |>.trans hR.2.2)⟩

private lemma differentiableOn_cpow_mul_comp_universalMoebius (b : ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g slitPlaneOne) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ}
    (hγt : ‖γ + (t : ℂ)‖ ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ (1 - (t : ℂ) * z) ^ b * g (universalMoebius γ t z))
      (Metric.ball 0 1) := fun z hz ↦
  (((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (t : ℂ)).mul
    differentiableAt_id)).cpow_const (one_sub_mul_mem_slitPlane_of_ball ht hz)).mul
    ((hg.differentiableAt (isOpen_slitPlaneOne.mem_nhds
      (mapsTo_universalMoebius_slitPlaneOne ht hγt hz))).comp z
      ((differentiableOn_universalMoebius γ ht).differentiableAt (isOpen_ball.mem_nhds hz)))
    |>.differentiableWithinAt

/-- Global Möbius pullback identity for `Complex.ruscheweyhOp` on `Metric.ball (0 : ℂ) 1`. -/
theorem ruscheweyhOp_comp_universalMoebius (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ} (hγ : γ ≠ 0) (hγt : ‖γ + (t : ℂ)‖ ≤ 1)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    ruscheweyhOp a (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) u =
      (1 - (t : ℂ) * u) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ *
        ruscheweyhOpSlit a f (universalMoebius γ t u) := by
  have hrhs_diff := differentiableOn_cpow_mul_comp_universalMoebius ((1 - a : ℝ) : ℂ)
    (g := fun w ↦ γ⁻¹ * ruscheweyhOpSlit a f w)
    ((differentiableOn_const γ⁻¹).mul (differentiableOn_ruscheweyhOpSlit a hf hf0)) ht hγt
  have hev : ruscheweyhOp a (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 - (t : ℂ) * z) ^ ((1 - a : ℝ) : ℂ) * γ⁻¹ *
        ruscheweyhOpSlit a f (universalMoebius γ t z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
      (lt_min (by norm_num) (by positivity) : 0 < min (1 / 4) (1 / (4 * (‖γ‖ + 1))))] with z hz
    rw [ruscheweyhOpSlit_eqOn_ball a hf hf0 (small_ball_bounds ht (mem_ball_zero_iff.mp hz)).2.2]
    exact ruscheweyhOp_comp_universalMoebius_small a hf hf0 ht hγ hγt (mem_ball_zero_iff.mp hz)
  exact (analyticOnNhd_ruscheweyhOp a
    (differentiableOn_pullback hf ht hγt)).eqOn_of_preconnected_of_eventuallyEq
    ((hrhs_diff.congr fun z _ ↦ by ring).analyticOnNhd isOpen_ball)
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hev hu

/-- Global Möbius pullback identity for the difference quotient `dslope (ruscheweyhOp a _) 0`. -/
theorem dslope_ruscheweyhOp_comp_universalMoebius (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ} (hγ : γ ≠ 0) (hγt : ‖γ + (t : ℂ)‖ ≤ 1)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    dslope (ruscheweyhOp a (fun z ↦ γ⁻¹ * f (universalMoebius γ t z))) 0 u =
      (1 - (t : ℂ) * u) ^ (-(a : ℂ)) *
        dslope (ruscheweyhOpSlit a f) 0 (universalMoebius γ t u) := by
  let g : ℂ → ℂ := fun z ↦ γ⁻¹ * f (universalMoebius γ t z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := differentiableOn_pullback hf ht hγt
  have hev : dslope (ruscheweyhOp a g) 0 =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ (1 - (t : ℂ) * z) ^ (-(a : ℂ)) *
      dslope (ruscheweyhOpSlit a f) 0 (universalMoebius γ t z) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with z hz hz0
    have hden_ne := slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_ball ht hz)
    have hω_ne : universalMoebius γ t z ≠ 0 := by
      rw [universalMoebius_apply]; exact div_ne_zero (mul_ne_zero hγ hz0) hden_ne
    have hR_slit0 : ruscheweyhOpSlit a f 0 = 0 := (ruscheweyhOpSlit_eqOn_ball a hf hf0
      (mem_ball_self one_pos)).trans (by simpa [taylorCoeffZero_zero] using
        taylorCoeffZero_ruscheweyhOp_zero a (hf.mono ball_zero_one_subset_slitPlaneOne))
    have hRg0 : ruscheweyhOp a g 0 = 0 := by
      simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero a hg_diff
    rw [dslope_of_ne _ hz0, slope_def_field, hRg0, sub_zero, sub_zero, dslope_of_ne _ hω_ne,
      slope_def_field, hR_slit0, sub_zero, sub_zero,
      ruscheweyhOp_comp_universalMoebius a hf hf0 ht hγ hγt hz, universalMoebius_apply,
      show ((1 - a : ℝ) : ℂ) = -(a : ℂ) + 1 by push_cast; ring, cpow_add _ _ hden_ne, cpow_one]
    field_simp [hγ, hz0, hden_ne]
  exact ((analyticOnNhd_ruscheweyhOp a hg_diff).dslope 0).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_cpow_mul_comp_universalMoebius _
      (differentiableOn_dslope_ruscheweyhOpSlit a hf hf0) ht hγt).analyticOnNhd isOpen_ball)
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hev.frequently hu

/-! ### 3. Global recurrence and geometric-kernel identity on `Complex.slitPlaneOne` -/

/-- Global first-order differential recurrence for `Complex.ruscheweyhOpSlit` on `slitPlaneOne`. -/
theorem ruscheweyhOpSlit_add_one_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) {w : ℂ} (hw : w ∈ slitPlaneOne) :
    ruscheweyhOpSlit (c + 1) f w = ruscheweyhOpSlit c f w +
      (c : ℂ)⁻¹ * (w * deriv (ruscheweyhOpSlit c f) w - ruscheweyhOpSlit c f w) := by
  have hdiff_c := differentiableOn_ruscheweyhOpSlit c hf hf0
  refine eqOn_slitPlaneOne_of_eventuallyEq_zero (differentiableOn_ruscheweyhOpSlit (c + 1) hf hf0)
    (G := fun z ↦ ruscheweyhOpSlit c f z +
      (c : ℂ)⁻¹ * (z * deriv (ruscheweyhOpSlit c f) z - ruscheweyhOpSlit c f z))
    (hdiff_c.add ((differentiableOn_const (c : ℂ)⁻¹).mul
      ((differentiableOn_id.mul (hdiff_c.deriv isOpen_slitPlaneOne)).sub hdiff_c))) ?_ hw
  have heq_c := ruscheweyhOpSlit_eqOn_ball c hf hf0
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
  rw [ruscheweyhOpSlit_eqOn_ball (c + 1) hf hf0 hz, heq_c hz,
    (heq_c.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact ruscheweyhOp_add_one_eq hc (hf.mono ball_zero_one_subset_slitPlaneOne) hz

/-- Global difference-quotient differential recurrence for `Complex.ruscheweyhOpSlit` on
`Complex.slitPlaneOne`. -/
theorem dslope_ruscheweyhOpSlit_add_one_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0) {w : ℂ} (hw : w ∈ slitPlaneOne) :
    dslope (ruscheweyhOpSlit (c + 1) f) 0 w = dslope (ruscheweyhOpSlit c f) 0 w +
      (c : ℂ)⁻¹ * (w * deriv (dslope (ruscheweyhOpSlit c f) 0) w) := by
  have hd_c := differentiableOn_dslope_ruscheweyhOpSlit c hf hf0
  have hd_eq : ∀ a : ℝ, Set.EqOn (dslope (ruscheweyhOpSlit a f) 0)
      (dslope (ruscheweyhOp a f) 0) (Metric.ball (0 : ℂ) 1 \ {0}) := fun a z hz ↦ by
    have heq := ruscheweyhOpSlit_eqOn_ball a hf hf0
    rw [dslope_of_ne _ hz.2, dslope_of_ne _ hz.2, slope_def_field, slope_def_field, heq hz.1,
      heq (mem_ball_self one_pos)]
  refine eqOn_slitPlaneOne_of_nhdsNE_zero (differentiableOn_dslope_ruscheweyhOpSlit (c + 1) hf hf0)
    (G := fun z ↦ dslope (ruscheweyhOpSlit c f) 0 z +
      (c : ℂ)⁻¹ * (z * deriv (dslope (ruscheweyhOpSlit c f) 0) z))
    (hd_c.add ((differentiableOn_const (c : ℂ)⁻¹).mul
      (differentiableOn_id.mul (hd_c.deriv isOpen_slitPlaneOne)))) ?_ hw
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
    self_mem_nhdsWithin] with z hz hz0
  rw [hd_eq (c + 1) ⟨hz, hz0⟩, hd_eq c ⟨hz, hz0⟩, ((hd_eq c).eventuallyEq_of_mem
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩)).deriv_eq]
  exact dslope_ruscheweyhOp_add_one_eq hc (hf.mono ball_zero_one_subset_slitPlaneOne) hz

/-- Global quotient identity for `Complex.ruscheweyhOpSlit` where `ruscheweyhOpSlit c f w ≠ 0`. -/
theorem ruscheweyhOpSlit_add_one_div_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {w : ℂ} (hw : w ∈ slitPlaneOne) (hne : ruscheweyhOpSlit c f w ≠ 0) :
    ruscheweyhOpSlit (c + 1) f w / ruscheweyhOpSlit c f w =
      1 + (c : ℂ)⁻¹ * (w * deriv (ruscheweyhOpSlit c f) w / ruscheweyhOpSlit c f w - 1) := by
  rw [ruscheweyhOpSlit_add_one_eq hc hf hf0 hw]; field_simp [hne]

private lemma one_sub_mul_mem_slitPlane_of_Icc {z : ℂ} (hz : z ∈ slitPlaneOne) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 1 - z * (y : ℂ) ∈ slitPlane := by
  rw [one_sub_mem_slitPlane_iff]; simpa [Complex.real_smul, mul_comm] using
    starConvex_zero_slitPlaneOne hz (a := 1 - y) (b := y) (sub_nonneg.mpr hy.2) hy.1 (by ring)

private lemma exists_pos_ball_le_norm_one_sub_mul_Icc {w : ℂ} (hw : w ∈ slitPlaneOne) :
    ∃ δ > 0, ∃ m > 0, ∀ z ∈ Metric.ball w δ, (z ∈ slitPlaneOne ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, m ≤ ‖1 - z * (y : ℂ)‖ ∧ ‖1 - z * (y : ℂ)‖ ≤ 1 + (‖w‖ + δ)) := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.mp isOpen_slitPlaneOne w hw
  obtain ⟨p₀, hp₀, hmin⟩ := ((isCompact_closedBall w (δ₁ / 2)).prod isCompact_Icc).exists_isMinOn
    ⟨(w, 0), Metric.mem_closedBall_self (half_pos hδ₁).le, ⟨le_rfl, zero_le_one⟩⟩
    (by fun_prop : Continuous fun p : ℂ × ℝ ↦ ‖1 - p.1 * (p.2 : ℂ)‖).continuousOn
  have hm : 0 < ‖1 - p₀.1 * (p₀.2 : ℂ)‖ := norm_pos_iff.mpr <| slitPlane_ne_zero <|
    one_sub_mul_mem_slitPlane_of_Icc
      (hsub (Metric.closedBall_subset_ball (half_lt_self hδ₁) hp₀.1)) hp₀.2
  refine ⟨δ₁ / 2, half_pos hδ₁, ‖1 - p₀.1 * (p₀.2 : ℂ)‖, hm, fun z hz ↦
    ⟨hsub (Metric.ball_subset_ball (half_lt_self hδ₁).le hz), fun y hy ↦ ⟨isMinOn_iff.mp hmin (z, y)
      ⟨Metric.ball_subset_closedBall hz, hy⟩, ?_⟩⟩⟩
  have h1 := norm_add_le (z - w) w; rw [sub_add_cancel] at h1
  have h2 : ‖z - w‖ < δ₁ / 2 := by rwa [← dist_eq_norm]
  have h3 := norm_sub_le (1 : ℂ) (z * (y : ℂ))
  rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hy.1] at h3
  nlinarith [hy.1, hy.2, norm_nonneg z]

private lemma differentiableOn_integral_cpow_Icc (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ y : ℝ, (1 - w * (y : ℂ)) ^ (-(c : ℂ)) ∂ν) slitPlaneOne := by
  intro w hw; obtain ⟨δ, hδ, m, hm, hbd⟩ := exists_pos_ball_le_norm_one_sub_mul_Icc hw
  have hcpow_bd : ∀ (r : ℝ) (z : ℂ), m ≤ ‖z‖ → ‖z‖ ≤ 1 + (‖w‖ + δ) →
      ‖z ^ (r : ℂ)‖ ≤ max (m ^ r) ((1 + (‖w‖ + δ)) ^ r) := fun r z hml hmu ↦ by
    rw [norm_cpow_real]; rcases le_or_gt 0 r with hr | hr
    · exact (Real.rpow_le_rpow (norm_nonneg z) hmu hr).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm hml hr.le).trans (le_max_left _ _)
  have hmeas : ∀ (z r : ℂ), AEStronglyMeasurable (fun y : ℝ ↦ (1 - z * (y : ℂ)) ^ r) ν :=
    fun z r ↦ ((continuous_const.sub (continuous_const.mul continuous_ofReal)).measurable.pow_const
      r).aestronglyMeasurable; exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (y : ℝ) ↦ (1 - z * (y : ℂ)) ^ (-(c : ℂ)))
    (F' := fun (z : ℂ) (y : ℝ) ↦ (c : ℂ) * (y : ℂ) * (1 - z * (y : ℂ)) ^ (-(c : ℂ) - 1))
    (bound := fun _ : ℝ ↦ |c| * max (m ^ (-c - 1)) ((1 + (‖w‖ + δ)) ^ (-c - 1))) (μ := ν)
    (Metric.ball_mem_nhds w hδ) (Eventually.of_forall fun z ↦ hmeas z (-(c : ℂ)))
    (Integrable.mono' (integrable_const (max (m ^ (-c)) ((1 + (‖w‖ + δ)) ^ (-c))))
      (hmeas w (-(c : ℂ))) (hν.mono fun y hy ↦ by
        have hw0 := (hbd w (Metric.mem_ball_self hδ)).2 y hy
        rw [← ofReal_neg]; exact hcpow_bd (-c) _ hw0.1 hw0.2))
    (((continuous_const.mul continuous_ofReal).aestronglyMeasurable).mul (hmeas w (-(c : ℂ) - 1)))
    (hν.mono fun y hy z hz ↦ by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_real, Real.norm_of_nonneg hy.1,
        show -(c : ℂ) - 1 = ((-c - 1 : ℝ) : ℂ) by push_cast; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg c))
        (hcpow_bd (-c - 1) _ ((hbd z hz).2 y hy).1 ((hbd z hz).2 y hy).2) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)) (integrable_const _) (hν.mono fun y hy z hz ↦
      (((by simpa using ((hasDerivAt_id' z).mul_const (y : ℂ)).const_sub (1 : ℂ) :
        HasDerivAt (fun u : ℂ ↦ 1 - u * (y : ℂ)) (-(y : ℂ)) z)).cpow_const
        (one_sub_mul_mem_slitPlane_of_Icc (hbd z hz).1 hy)).congr_deriv (by ring)))
    |>.2.differentiableAt.differentiableWithinAt

/-- Global action of `Complex.ruscheweyhOpSlit` on Cauchy–Stieltjes geometric kernels supported in
`[0, 1]`, valid on all of `Complex.slitPlaneOne`. -/
theorem ruscheweyhOpSlit_integral_geometric (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) {w : ℂ} (hw : w ∈ slitPlaneOne) :
    ruscheweyhOpSlit c (fun z : ℂ ↦ z * ∫ y : ℝ, (1 - z * (y : ℂ))⁻¹ ∂ν) w =
      w * ∫ y : ℝ, (1 - w * (y : ℂ)) ^ (-(c : ℂ)) ∂ν := by
  let H : ℂ → ℂ := fun z ↦ z * ∫ y : ℝ, (1 - z * (y : ℂ))⁻¹ ∂ν
  have hH_diff : DifferentiableOn ℂ H slitPlaneOne :=
    (differentiableOn_id.mul (differentiableOn_integral_cpow_Icc ν hν 1)).congr fun z _ ↦ by
      simp [H, cpow_neg_one]
  refine eqOn_slitPlaneOne_of_eventuallyEq_zero
    (differentiableOn_ruscheweyhOpSlit c hH_diff (by simp [H]))
    (differentiableOn_id.mul (differentiableOn_integral_cpow_Icc ν hν c)) ?_ hw
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
  exact (ruscheweyhOpSlit_eqOn_ball c hH_diff (by simp [H]) hz).trans
    (ruscheweyhOp_integral_geometric ν hν c hz)

/-! ### 4. Ruscheweyh–Salinas–Sugawa Characterization via the Stieltjes Class -/

private lemma hasDerivAt_integral_log_unitInterval (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ slitPlaneOne) :
    HasDerivAt (fun w : ℂ ↦ ∫ x : unitInterval, Complex.log (1 - w * (x : ℝ)) ∂ρ)
      (-(∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - z * (x : ℝ))⁻¹ ∂ρ)) z := by
  obtain ⟨δ, hδ, m, hm, hbd⟩ := exists_pos_ball_le_norm_one_sub_mul_Icc hz
  have hcont_log : Continuous (fun x : unitInterval ↦ Complex.log (1 - z * (x : ℝ))) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ContinuousAt.comp (f := fun y : unitInterval ↦ 1 - z * (y : ℝ)) (g := Complex.log)
        (continuousAt_clog (one_sub_mul_mem_slitPlane_of_Icc hz x.2))
        (by fun_prop : Continuous fun y : unitInterval ↦ 1 - z * (y : ℝ)).continuousAt
  have hcont_inv : Continuous (fun x : unitInterval ↦ -(((x : ℝ) : ℂ) * (1 - z * (x : ℝ))⁻¹)) :=
    (continuous_ofReal.comp continuous_subtype_val |>.mul <| Continuous.inv₀ (by fun_prop) fun x ↦
      slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_Icc hz x.2)).neg
  simpa [integral_neg] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : unitInterval) ↦ Complex.log (1 - w * (x : ℝ)))
    (F' := fun (w : ℂ) (x : unitInterval) ↦ -(((x : ℝ) : ℂ) * (1 - w * (x : ℝ))⁻¹))
    (bound := fun _ : unitInterval ↦ m⁻¹) (μ := ρ) (Metric.ball_mem_nhds z hδ)
    (Eventually.of_forall fun w ↦ ((continuous_const.sub (continuous_const.mul
      (continuous_ofReal.comp continuous_subtype_val))).measurable.clog).aestronglyMeasurable)
    (hcont_log.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont_inv.aestronglyMeasurable (ae_of_all _ fun x w hw ↦ by
      rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg x.2.1, norm_inv]
      exact (mul_le_of_le_one_left (by positivity) x.2.2).trans
        (inv_anti₀ hm ((hbd w hw).2 x.1 x.2).1)) (integrable_const _) (ae_of_all _ fun x w hw ↦
      (((by simpa using ((hasDerivAt_id' w).mul_const ((x : ℝ) : ℂ)).const_sub (1 : ℂ) :
        HasDerivAt (fun u : ℂ ↦ 1 - u * (x : ℝ)) (-(x : ℝ)) w)).clog
        (one_sub_mul_mem_slitPlane_of_Icc (hbd w hw).1 x.2)).congr_deriv (by ring))).2

/-- Exponential–logarithmic integral representation of `dslope (ruscheweyhOpSlit c f) 0` on
`Complex.slitPlaneOne` when `c ≠ 0` and the Ruscheweyh quotient agrees near `0` with
`unitStieltjesTransform ρ` for a probability measure `ρ` on `unitInterval`. -/
theorem dslope_ruscheweyhOpSlit_eq_exp_integral_log {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f) {ρ : Measure unitInterval}
    [IsProbabilityMeasure ρ] (hQ : ∀ᶠ z in 𝓝 (0 : ℂ), dslope (ruscheweyhOpSlit (c + 1) f) 0 z =
      unitStieltjesTransform ρ z * dslope (ruscheweyhOpSlit c f) 0 z)
    {w : ℂ} (hw : w ∈ slitPlaneOne) : dslope (ruscheweyhOpSlit c f) 0 w =
      Complex.exp (-(c : ℂ) * ∫ x : unitInterval, Complex.log (1 - w * (x : ℝ)) ∂ρ) := by
  let G : ℂ → ℂ := dslope (ruscheweyhOpSlit c f) 0; let H : ℂ → ℂ := fun z ↦
    Complex.exp (-(c : ℂ) * ∫ x : unitInterval, Complex.log (1 - z * (x : ℝ)) ∂ρ)
  have hG_diff : DifferentiableOn ℂ G slitPlaneOne :=
    differentiableOn_dslope_ruscheweyhOpSlit c hf.1 hf.2.1; have hH_deriv : ∀ z ∈ slitPlaneOne,
      HasDerivAt H ((c : ℂ) * (∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - z * (x : ℝ))⁻¹ ∂ρ) * H z)
        z := fun z hz ↦
    (((hasDerivAt_integral_log_unitInterval ρ hz).const_mul (-(c : ℂ))).cexp).congr_deriv (by ring)
  have hmul_int : ∀ z ∈ slitPlaneOne,
      z * ∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - z * (x : ℝ))⁻¹ ∂ρ =
        unitStieltjesTransform ρ z - 1 := fun z hz ↦ by
    rw [← integral_const_mul, show unitStieltjesTransform ρ z - 1 =
        ∫ x : unitInterval, ((1 - z * (x : ℝ))⁻¹ - 1) ∂ρ by
      rw [integral_sub (integrable_inv_one_sub_mul_unitInterval ρ hz) (integrable_const _),
        unitStieltjesTransform_apply]; simp]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    field_simp [slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_Icc hz x.2)]; ring
  have hQ_all : Set.EqOn (dslope (ruscheweyhOpSlit (c + 1) f) 0)
      (fun z ↦ unitStieltjesTransform ρ z * G z) slitPlaneOne :=
    eqOn_slitPlaneOne_of_eventuallyEq_zero
      (differentiableOn_dslope_ruscheweyhOpSlit (c + 1) hf.1 hf.2.1)
      ((differentiableOn_unitStieltjesTransform ρ).mul hG_diff) hQ
  have hGH_diff : DifferentiableOn ℂ (fun z ↦ G z / H z) slitPlaneOne :=
    hG_diff.div (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
      fun _ _ ↦ Complex.exp_ne_zero _
  have hGH_deriv_zero : EqOn (deriv (fun u ↦ G u / H u)) 0 slitPlaneOne := by
    refine eqOn_slitPlaneOne_of_nhdsNE_zero (hGH_diff.deriv isOpen_slitPlaneOne)
      (differentiableOn_const 0) ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne),
      self_mem_nhdsWithin] with z hz hz0
    rw [((hG_diff.differentiableAt (isOpen_slitPlaneOne.mem_nhds hz)).hasDerivAt.fun_div
      (hH_deriv z hz) (Complex.exp_ne_zero _)).deriv]
    have hrec : unitStieltjesTransform ρ z * G z = G z + (c : ℂ)⁻¹ * (z * deriv G z) :=
      (hQ_all hz).symm.trans (dslope_ruscheweyhOpSlit_add_one_eq hc hf.1 hf.2.1 hz)
    have hz_dG : z * deriv G z = (c : ℂ) * (unitStieltjesTransform ρ z - 1) * G z := by
      have h1 : (c : ℂ) * (unitStieltjesTransform ρ z - 1) * G z =
          (c : ℂ) * (c : ℂ)⁻¹ * (z * deriv G z) := by linear_combination (c : ℂ) * hrec
      rwa [mul_inv_cancel₀ (ofReal_ne_zero.mpr hc), one_mul, eq_comm] at h1
    have hnum : z * (deriv G z * H z - G z * ((c : ℂ) *
        (∫ x : unitInterval, ((x : ℝ) : ℂ) * (1 - z * (x : ℝ))⁻¹ ∂ρ) * H z)) = 0 := by
      linear_combination H z * hz_dG - (c : ℂ) * G z * H z * hmul_int z hz
    rw [(mul_eq_zero.mp hnum).resolve_left hz0, zero_div]; rfl
  have hconst := isOpen_slitPlaneOne.is_const_of_deriv_eq_zero
    isConnected_slitPlaneOne.isPreconnected hGH_diff hGH_deriv_zero hw zero_mem_slitPlaneOne
  rw [show G 0 = 1 by rw [show G 0 = deriv (ruscheweyhOpSlit c f) 0 from dslope_same _ _,
    (hf.ruscheweyhOpSlit c).2.2], show H 0 = 1 by simp [H], div_one] at hconst
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hconst

private lemma logDerivNormalized_ruscheweyhOp_comp_universalMoebius {c : ℝ} (hc : c ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne) (hf0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ} (hγ : γ ≠ 0) (hγt : ‖γ + (t : ℂ)‖ ≤ 1)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1)
    (hne : dslope (ruscheweyhOpSlit c f) 0 (universalMoebius γ t u) ≠ 0) :
    logDerivNormalized (ruscheweyhOp c (fun z ↦ γ⁻¹ * f (universalMoebius γ t z))) u =
      1 - (c : ℂ) + (c : ℂ) * (dslope (ruscheweyhOpSlit (c + 1) f) 0 (universalMoebius γ t u) /
        dslope (ruscheweyhOpSlit c f) 0 (universalMoebius γ t u)) / (1 - (t : ℂ) * u) := by
  let g : ℂ → ℂ := fun z ↦ γ⁻¹ * f (universalMoebius γ t z)
  have hden_ne := slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_ball ht hu)
  have hpow_ne : (1 - (t : ℂ) * u) ^ (-(c : ℂ)) ≠ 0 :=
    fun h0 ↦ hden_ne ((cpow_eq_zero_iff _ _).mp h0).1
  have hd_eq : ∀ a : ℝ, dslope (ruscheweyhOp a g) 0 u =
      (1 - (t : ℂ) * u) ^ (-(a : ℂ)) * dslope (ruscheweyhOpSlit a f) 0 (universalMoebius γ t u) :=
    fun a ↦ dslope_ruscheweyhOp_comp_universalMoebius a hf hf0 ht hγ hγt hu
  have hrec := dslope_ruscheweyhOp_add_one_eq hc (differentiableOn_pullback hf ht hγt) hu
  have hdg_ne : dslope (ruscheweyhOp c g) 0 u ≠ 0 := by rw [hd_eq c]; exact mul_ne_zero hpow_ne hne
  have hu_d : u * deriv (dslope (ruscheweyhOp c g) 0) u =
      (c : ℂ) * (dslope (ruscheweyhOp (c + 1) g) 0 u - dslope (ruscheweyhOp c g) 0 u) := by
    have h1 : (c : ℂ) * (dslope (ruscheweyhOp (c + 1) g) 0 u - dslope (ruscheweyhOp c g) 0 u) =
        (c : ℂ) * (c : ℂ)⁻¹ * (u * deriv (dslope (ruscheweyhOp c g) 0) u) := by
      linear_combination (c : ℂ) * hrec
    rwa [mul_inv_cancel₀ (ofReal_ne_zero.mpr hc), one_mul, eq_comm] at h1
  rw [show logDerivNormalized (ruscheweyhOp c g) u = 1 - (c : ℂ) + (c : ℂ) *
      (dslope (ruscheweyhOp (c + 1) g) 0 u / dslope (ruscheweyhOp c g) 0 u) by
      rw [logDerivNormalized_def, hu_d]; field_simp [hdg_ne]; ring,
    hd_eq (c + 1), hd_eq c, show (1 - (t : ℂ) * u) ^ (-((c + 1 : ℝ) : ℂ)) =
        (1 - (t : ℂ) * u) ^ (-(c : ℂ)) * (1 - (t : ℂ) * u)⁻¹ by
      rw [← cpow_neg_one, ← cpow_add _ _ hden_ne]; congr 1; push_cast; ring]
  field_simp [hpow_ne, hne, hden_ne]

private lemma unitStieltjesTransform_comp_universalMoebius_div (ρ : Measure unitInterval)
    [IsProbabilityMeasure ρ] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {γ : ℂ}
    (hγt : ‖γ + (t : ℂ)‖ ≤ 1) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 < (unitStieltjesTransform ρ (universalMoebius γ t u) / (1 - (t : ℂ) * u)).re := by
  have hden_ne := slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_ball ht hu)
  have hball_x : ∀ x : unitInterval, ((t : ℂ) + γ * (x : ℝ)) * u ∈ Metric.ball (0 : ℂ) 1 :=
    fun x ↦ mem_ball_zero_iff.mpr <| by
      rw [norm_mul, show (t : ℂ) + γ * (x : ℝ) =
          (((1 - (x : ℝ)) * t : ℝ) : ℂ) + ((x : ℝ) : ℂ) * (γ + (t : ℂ)) by push_cast; ring]
      exact (mul_le_of_le_one_left (norm_nonneg u) ((norm_add_le _ _).trans (by
        rw [norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr x.2.2) ht.1),
          norm_mul, norm_real, Real.norm_of_nonneg x.2.1]; nlinarith [x.2.1, x.2.2, ht.2, hγt]))
        |>.trans_lt (mem_ball_zero_iff.mp hu))
  have hcont : Continuous (fun x : unitInterval ↦ (1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ slitPlane_ne_zero
      (one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (hball_x x)))
  have hker_eq : unitStieltjesTransform ρ (universalMoebius γ t u) / (1 - (t : ℂ) * u) =
      ∫ x : unitInterval, (1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹ ∂ρ := by
    rw [unitStieltjesTransform_apply, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; have h1 := slitPlane_ne_zero
      (one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (hball_x x)))
    rw [universalMoebius_apply]; field_simp [hden_ne, h1]; ring
  have hint : Integrable (fun x : unitInterval ↦ (1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹) ρ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_re.comp hcont).continuousOn
  have hle : ∫ _ : unitInterval, ((1 - ((t : ℂ) + γ * (x₀ : ℝ)) * u)⁻¹).re ∂ρ ≤
      ∫ x : unitInterval, ((1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹).re ∂ρ :=
    integral_mono (integrable_const _) hint.re fun x ↦ hx₀ (mem_univ x)
  have hre : (∫ x : unitInterval, (1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹ ∂ρ).re =
      ∫ x : unitInterval, ((1 - ((t : ℂ) + γ * (x : ℝ)) * u)⁻¹).re ∂ρ := (integral_re hint).symm
  rw [hker_eq, hre]; simp only [integral_const, probReal_univ, one_smul] at hle
  linarith [one_half_lt_re_inv_one_sub (hball_x x₀)]

private lemma pick_upperHalf_of_moebius_test {Q : ℂ → ℂ}
    (htest : ∀ γ : ℂ, γ ≠ 0 → ‖γ + 1‖ ≤ 1 → ∀ u ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 < (Q (universalMoebius γ 1 u) / (1 - u)).re) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (Q z).im := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hns_pos : 0 < normSq z := normSq_pos.mpr hz_ne
  by_contra! hneg; let ε₀ : ℝ := min (z.im / normSq z) (-(Q z).im / (|(Q z).re| + 1))
  have hε₀ : 0 < ε₀ := lt_min (div_pos hz hns_pos) (div_pos (neg_pos.mpr hneg) (by positivity))
  have hε_le : ε₀ * normSq z ≤ z.im := (le_div_iff₀ hns_pos).mp (min_le_left _ _)
  let γ : ℂ := Complex.I * (ε₀ : ℂ) * z; have hγ_ne : γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hε₀.ne')) hz_ne
  have hγ1 : ‖γ + 1‖ ≤ 1 := by
    have hsq : normSq (γ + 1) ≤ 1 := by
      rw [show normSq (γ + 1) = 1 - 2 * ε₀ * z.im + ε₀ ^ 2 * normSq z by
        dsimp only [γ]; simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
          Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]; ring]; nlinarith
    rw [normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg (γ + 1)]
  let u : ℂ := (1 + Complex.I * (ε₀ : ℂ))⁻¹
  have h1i_ne : (1 : ℂ) + Complex.I * (ε₀ : ℂ) ≠ 0 := fun h ↦ by have := congrArg re h; simp at this
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; have hsq : 1 < normSq ((1 : ℂ) + Complex.I * (ε₀ : ℂ)) := by
      simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, Complex.I_re,
        Complex.I_im, ofReal_re, ofReal_im]; nlinarith
    rw [normSq_eq_norm_sq] at hsq; exact inv_lt_one_of_one_lt₀
      (by nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (ε₀ : ℂ))])
  have h1u : 1 - u = Complex.I * (ε₀ : ℂ) / (1 + Complex.I * (ε₀ : ℂ)) := by
    dsimp only [u]; field_simp [h1i_ne]; ring
  have hre := htest γ hγ_ne hγ1 u hu_ball; rw [show universalMoebius γ 1 u = z by
      rw [universalMoebius_apply, ofReal_one, one_mul, h1u]
      dsimp only [γ, u]; field_simp [h1i_ne, Complex.I_ne_zero, ofReal_ne_zero.mpr hε₀.ne'],
    div_eq_mul_inv (Q z), show (1 - u)⁻¹ = 1 - Complex.I * ((ε₀⁻¹ : ℝ) : ℂ) by
      rw [h1u, inv_div, ofReal_inv]
      field_simp [Complex.I_ne_zero, ofReal_ne_zero.mpr hε₀.ne']; linear_combination Complex.I_sq,
    show (Q z * (1 - Complex.I * ((ε₀⁻¹ : ℝ) : ℂ))).re = (Q z).re + (Q z).im / ε₀ by
      simp only [mul_re, sub_re, one_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im,
        sub_im, one_im, div_eq_mul_inv]; ring] at hre
  have hmul_le : ε₀ * (|(Q z).re| + 1) ≤ -(Q z).im := (le_div_iff₀ (by positivity)).mp
    (min_le_right _ _); linarith [(div_le_iff₀ hε₀).mpr
    (by linarith : (Q z).im ≤ -(|(Q z).re| + 1) * ε₀), le_abs_self (Q z).re]

private lemma pick_realRay_of_moebius_test {Q : ℂ → ℂ} (hQ0 : Q 0 = 1)
    (htest : ∀ γ : ℂ, γ ≠ 0 → ‖γ + 1‖ ≤ 1 → ∀ u ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 < (Q (universalMoebius γ 1 u) / (1 - u)).re) {x : ℝ} (hx : x < 1) :
    (Q x).im = 0 ∧ 0 ≤ (Q x).re := by
  have hparam : ∀ s : ℝ, 1 / 2 < (Q x).re * (1 - x / 2) + (Q x).im * (x * s / 2) := fun s ↦ by
    let d : ℂ := 1 + Complex.I * (s : ℂ)
    have hd_ne : d ≠ 0 := fun h ↦ by have := congrArg re h; simp [d] at this
    let γ : ℂ := (-2 : ℂ) / d; have hγ_ne : γ ≠ 0 := div_ne_zero (by norm_num) hd_ne
    have hγ1 : ‖γ + 1‖ ≤ 1 := by
      have heq : γ + 1 = -(starRingEnd ℂ d / d) := by
        rw [show starRingEnd ℂ d = 1 - Complex.I * (s : ℂ) by simp [d]; ring]
        dsimp only [γ]; field_simp [hd_ne]; dsimp only [d]; ring
      rw [heq, norm_neg, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd_ne)]
    have hmem_U : (x : ℂ) ∈ slitHalfPlane γ := by
      rw [mem_slitHalfPlane_iff_re, show normSq γ = 4 / normSq d by rw [normSq_div]; norm_num,
        show (γ * starRingEnd ℂ (x : ℂ)).re = -2 * x / normSq d by
          rw [conj_ofReal, show γ * (x : ℂ) = ((-2 * x : ℝ) : ℂ) / d by
            dsimp only [γ]; push_cast; ring, div_re]; simp [d, normSq_apply],
        show 4 / normSq d + 2 * (-2 * x / normSq d) = 4 * (1 - x) / normSq d by ring]
      exact div_pos (by linarith) (normSq_pos.mpr hd_ne)
    have hγx_ne := (slitHalfPlane_spec hmem_U).1; have hre := htest γ hγ_ne hγ1 _
      (slitHalfPlane_spec hmem_U).2
    rw [universalMoebius_div_add hγx_ne hγ_ne, div_eq_mul_inv (Q x),
      show (1 - (x : ℂ) / (γ + (x : ℂ)))⁻¹ =
          ((1 - x / 2 : ℝ) : ℂ) - Complex.I * ((x * s / 2 : ℝ) : ℂ) by
        rw [show (1 : ℂ) - (x : ℂ) / (γ + (x : ℂ)) = γ / (γ + (x : ℂ)) by field_simp [hγx_ne]; ring,
          inv_div, show (γ + (x : ℂ)) / γ = 1 + (x : ℂ) / γ by field_simp [hγ_ne]]
        dsimp only [γ, d]; push_cast; field_simp; ring] at hre
    simpa [mul_re, Complex.I_re, Complex.I_im, div_eq_mul_inv] using hre
  refine ⟨?_, by have h0 := hparam 0; simp only [mul_zero, zero_div, add_zero] at h0; nlinarith⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ofReal_zero, hQ0, one_im]
  · by_contra hne_im; let M : ℝ := |(Q x).re * (1 - x / 2)| + 1
    have hlt := hparam (-2 * M / ((Q x).im * x))
    rw [show (Q x).im * (x * (-2 * M / ((Q x).im * x)) / 2) = -M by field_simp [hne_im, hx0]] at hlt
    linarith [le_abs_self ((Q x).re * (1 - x / 2))]

private lemma universal_implies_pick {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder (1 - c / 2) f) :
    (∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c f) 0 w ≠ 0) ∧ InUnitStieltjesClass (fun w ↦
      dslope (ruscheweyhOpSlit (c + 1) f) 0 w / dslope (ruscheweyhOpSlit c f) 0 w) := by
  let Q := fun w ↦ dslope (ruscheweyhOpSlit (c + 1) f) 0 w / dslope (ruscheweyhOpSlit c f) 0 w
  have htest : ∀ γ : ℂ, γ ≠ 0 → ‖γ + 1‖ ≤ 1 → ∀ u ∈ Metric.ball (0 : ℂ) 1,
      dslope (ruscheweyhOpSlit c f) 0 (universalMoebius γ 1 u) ≠ 0 ∧
      1 / 2 < (Q (universalMoebius γ 1 u) / (1 - u)).re := fun γ hγ hγ1 u hu ↦ by
    have hs := (hf.2 1 ⟨zero_le_one, le_rfl⟩ γ hγ (by simpa using hγ1)).2
    rw [show 2 * (1 - (1 - c / 2)) = c by ring] at hs
    have hne : dslope (ruscheweyhOpSlit c f) 0 (universalMoebius γ 1 u) ≠ 0 := fun h0 ↦ by
      have h1 := hs.2.1 u hu
      rw [dslope_ruscheweyhOp_comp_universalMoebius c hf.1.1 hf.1.2.1 ⟨zero_le_one, le_rfl⟩ hγ
        (by simpa using hγ1) hu, h0, mul_zero] at h1; exact h1 rfl
    have hre := hs.2.2 u hu
    rw [logDerivNormalized_ruscheweyhOp_comp_universalMoebius hc.ne' hf.1.1 hf.1.2.1
      ⟨zero_le_one, le_rfl⟩ hγ (by simpa using hγ1) hu hne, ofReal_one, one_mul] at hre
    change 1 - c / 2 < (1 - (c : ℂ) + (c : ℂ) * Q (universalMoebius γ 1 u) / (1 - u)).re at hre
    rw [mul_div_assoc, add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hre; exact ⟨hne, by nlinarith⟩
  have hne_all : ∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c f) 0 w ≠ 0 := fun w hw ↦ by
    obtain ⟨hγ, hγ1, hwU⟩ := chartParam_spec hw; have h1 := (htest _ hγ hγ1.le _
      (slitHalfPlane_spec hwU).2).1; rwa [universalMoebius_div_add (slitHalfPlane_spec hwU).1 hγ]
      at h1
  have hQ0 : Q 0 = 1 := by
    change dslope (ruscheweyhOpSlit (c + 1) f) 0 0 / dslope (ruscheweyhOpSlit c f) 0 0 = 1
    rw [dslope_same, dslope_same, (hf.1.ruscheweyhOpSlit (c + 1)).2.2,
      (hf.1.ruscheweyhOpSlit c).2.2, div_one]
  exact ⟨hne_all, inUnitStieltjesClass_iff_pick.mpr
    ⟨(differentiableOn_dslope_ruscheweyhOpSlit (c + 1) hf.1.1 hf.1.2.1).div
        (differentiableOn_dslope_ruscheweyhOpSlit c hf.1.1 hf.1.2.1) hne_all, hQ0,
      fun _ hz ↦ pick_upperHalf_of_moebius_test (fun γ hγ hγ1 u hu ↦ (htest γ hγ hγ1 u hu).2) hz,
      fun _ hx ↦ pick_realRay_of_moebius_test hQ0 (fun γ hγ hγ1 u hu ↦ (htest γ hγ hγ1 u hu).2)
        hx⟩⟩

/-- **Ruscheweyh–Salinas–Sugawa Theorem (global difference-quotient form)**: for `α < 1` and
`f ∈ IsNormalizedHolomorphicOn slitPlaneOne`, `f` is universally prestarlike of order `α` if and
only if `dslope (ruscheweyhOpSlit (2 * (1 - α)) f) 0` is nonvanishing on `Complex.slitPlaneOne` and
the Ruscheweyh difference-quotient ratio belongs to `Complex.InUnitStieltjesClass`. -/
theorem isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass {α : ℝ} (hα : α < 1)
    {f : ℂ → ℂ} (hf : IsNormalizedHolomorphicOn slitPlaneOne f) :
    IsUniversallyPrestarlikeOfOrder α f ↔
      (∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit (2 * (1 - α)) f) 0 w ≠ 0) ∧
        InUnitStieltjesClass (fun w ↦ dslope (ruscheweyhOpSlit (3 - 2 * α) f) 0 w /
          dslope (ruscheweyhOpSlit (2 * (1 - α)) f) 0 w) := by
  set c : ℝ := 2 * (1 - α); have hc : 0 < c := by linarith
  rw [show 3 - 2 * α = c + 1 by linarith]; refine ⟨fun hup ↦ ?_, ?_⟩
  · rw [show α = 1 - c / 2 by linarith] at hup; exact universal_implies_pick hc hup
  · rintro ⟨hne, hT⟩; obtain ⟨ρ, hprob, hρ⟩ := inUnitStieltjesClass_iff.mp hT
    refine ⟨hf, fun t ht γ hγ hγt ↦ ?_⟩; have hg_norm := hf.comp_universalMoebius ht hγ hγt
    refine ⟨hg_norm, hg_norm.ruscheweyhOp c, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [dslope_ruscheweyhOp_comp_universalMoebius c hf.1 hf.2.1 ht hγ hγt hu]
      exact mul_ne_zero (fun h0 ↦ slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_ball ht hu)
        ((cpow_eq_zero_iff _ _).mp h0).1) (hne _ (mapsTo_universalMoebius_slitPlaneOne ht hγt hu))
    · have hω_slit := mapsTo_universalMoebius_slitPlaneOne ht hγt hu
      rw [logDerivNormalized_ruscheweyhOp_comp_universalMoebius hc.ne' hf.1 hf.2.1 ht hγ hγt hu
        (hne _ hω_slit), show dslope (ruscheweyhOpSlit (c + 1) f) 0 (universalMoebius γ t u) /
          dslope (ruscheweyhOpSlit c f) 0 (universalMoebius γ t u) =
          unitStieltjesTransform ρ (universalMoebius γ t u) from hρ hω_slit,
        mul_div_assoc, add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero]; linarith [mul_lt_mul_of_pos_left
        (unitStieltjesTransform_comp_universalMoebius_div ρ ht hγt hu) hc]

/-- **Ruscheweyh–Salinas–Sugawa Theorem (germ at `0` form)**: for `α < 1` and
`f ∈ IsNormalizedHolomorphicOn slitPlaneOne`, `f` is universally prestarlike of order `α` if and
only if there exists `g ∈ Complex.InUnitStieltjesClass` agreeing near `0` (away from `0`) with
`ruscheweyhOp (3 - 2 * α) f / ruscheweyhOp (2 * (1 - α)) f`. -/
theorem isUniversallyPrestarlikeOfOrder_iff_exists_inUnitStieltjesClass {α : ℝ} (hα : α < 1)
    {f : ℂ → ℂ} (hf : IsNormalizedHolomorphicOn slitPlaneOne f) :
    IsUniversallyPrestarlikeOfOrder α f ↔ ∃ g : ℂ → ℂ, InUnitStieltjesClass g ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ruscheweyhOp (3 - 2 * α) f z / ruscheweyhOp (2 * (1 - α)) f z = g z := by
  set c : ℝ := 2 * (1 - α); have hc : 0 < c := by linarith
  rw [isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass hα hf,
    show 3 - 2 * α = c + 1 by linarith]
  have hdslope_div : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 →
      dslope (ruscheweyhOpSlit (c + 1) f) 0 z / dslope (ruscheweyhOpSlit c f) 0 z =
        ruscheweyhOp (c + 1) f z / ruscheweyhOp c f z := fun {z} hz hz0 ↦ by
    rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      (hf.ruscheweyhOpSlit c).2.1, (hf.ruscheweyhOpSlit (c + 1)).2.1]; simp only [sub_zero]
    rw [div_div_div_cancel_right₀ hz0, ruscheweyhOpSlit_eqOn_ball (c + 1) hf.1 hf.2.1 hz,
      ruscheweyhOpSlit_eqOn_ball c hf.1 hf.2.1 hz]
  refine ⟨fun ⟨_, hT⟩ ↦ ⟨_, hT, ?_⟩, fun ⟨g, hg, hev⟩ ↦ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with z hz hz0; exact (hdslope_div hz hz0).symm
  · obtain ⟨ρ, hprob, hρ⟩ := inUnitStieltjesClass_iff.mp hg
    have hQ_all : Set.EqOn (dslope (ruscheweyhOpSlit (c + 1) f) 0)
        (fun z ↦ unitStieltjesTransform ρ z * dslope (ruscheweyhOpSlit c f) 0 z) slitPlaneOne := by
      refine eqOn_slitPlaneOne_of_nhdsNE_zero
        (differentiableOn_dslope_ruscheweyhOpSlit (c + 1) hf.1 hf.2.1)
        ((differentiableOn_unitStieltjesTransform ρ).mul
          (differentiableOn_dslope_ruscheweyhOpSlit c hf.1 hf.2.1)) ?_
      have hG_ne_nhd := ((differentiableOn_dslope_ruscheweyhOpSlit c hf.1 hf.2.1).continuousOn
        |>.continuousAt (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).eventually_ne
        (by rw [dslope_same, (hf.ruscheweyhOpSlit c).2.2]; exact one_ne_zero)
      filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
        nhdsWithin_le_nhds hG_ne_nhd, self_mem_nhdsWithin] with z hzeq hz hGne hz0
      exact (div_eq_iff hGne).mp ((hdslope_div hz hz0).trans
        (hzeq.trans (hρ (ball_zero_one_subset_slitPlaneOne hz))))
    have hQ_nhd := hQ_all.eventuallyEq_of_mem (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)
    have hne : ∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c f) 0 w ≠ 0 := fun w hw ↦ by
      rw [dslope_ruscheweyhOpSlit_eq_exp_integral_log hc.ne' hf hQ_nhd hw]; exact exp_ne_zero _
    exact ⟨hne, ⟨ρ, hprob, fun w hw ↦ by
      dsimp only; rw [hQ_all hw, mul_div_cancel_right₀ _ (hne w hw)]⟩⟩

/-- Parameterization of the Ruscheweyh–Salinas–Sugawa theorem at `α = 1 - c / 2` for `c > 0`. -/
theorem isUniversallyPrestarlikeOfOrder_one_sub_half_iff {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f) :
    IsUniversallyPrestarlikeOfOrder (1 - c / 2) f ↔
      (∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c f) 0 w ≠ 0) ∧ InUnitStieltjesClass (fun w ↦
        dslope (ruscheweyhOpSlit (c + 1) f) 0 w / dslope (ruscheweyhOpSlit c f) 0 w) := by
  have h := isUniversallyPrestarlikeOfOrder_iff_dslope_div_inUnitStieltjesClass (α := 1 - c / 2)
    (by linarith) hf
  rwa [show 2 * (1 - (1 - c / 2)) = c by ring, show 3 - 2 * (1 - c / 2) = c + 1 by ring] at h

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive witness via the universal characterization: for `c > 0`, `ruscheweyhKernel 1` is
universally prestarlike of order `1 - c / 2` with Stieltjes Ruscheweyh quotient. -/
theorem exists_isUniversallyPrestarlikeOfOrder_stieltjes_witness {c : ℝ} (hc : 0 < c) :
    ∃ f : ℂ → ℂ, IsNormalizedHolomorphicOn slitPlaneOne f ∧
      IsUniversallyPrestarlikeOfOrder (1 - c / 2) f ∧ InUnitStieltjesClass (fun w ↦
        dslope (ruscheweyhOpSlit (c + 1) f) 0 w / dslope (ruscheweyhOpSlit c f) 0 w) :=
  have hf := isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel 1
  have hup := isUniversallyPrestarlikeOfOrder_ruscheweyhKernel_one (α := 1 - c / 2) (by linarith)
  ⟨_, hf, hup, ((isUniversallyPrestarlikeOfOrder_one_sub_half_iff hc hf).mp hup).2⟩

/-- Negative witness via the universal characterization: for `c > 0`, `z ↦ z + 2 * z ^ 2` belongs
to `IsNormalizedHolomorphicOn slitPlaneOne` yet fails the Stieltjes quotient characterization. -/
theorem exists_not_isUniversallyPrestarlikeOfOrder_stieltjes_witness {c : ℝ} (hc : 0 < c) :
    ∃ f : ℂ → ℂ, IsNormalizedHolomorphicOn slitPlaneOne f ∧
      ¬ IsUniversallyPrestarlikeOfOrder (1 - c / 2) f ∧
      ¬ ((∀ w ∈ slitPlaneOne, dslope (ruscheweyhOpSlit c f) 0 w ≠ 0) ∧ InUnitStieltjesClass (fun w ↦
        dslope (ruscheweyhOpSlit (c + 1) f) 0 w / dslope (ruscheweyhOpSlit c f) 0 w)) := by
  have hf : IsNormalizedHolomorphicOn slitPlaneOne (fun z ↦ z + 2 * z ^ 2) :=
    ⟨differentiableOn_id.add ((differentiableOn_const 2).mul (differentiableOn_id.pow 2)),
      by norm_num, ((hasDerivAt_id' (0 : ℂ)).add (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul 2))
        |>.deriv.trans (by norm_num)⟩
  have hnot := not_isUniversallyPrestarlikeOfOrder_add_two_mul_sq (1 - c / 2)
  exact ⟨_, hf, hnot, fun h ↦ hnot ((isUniversallyPrestarlikeOfOrder_one_sub_half_iff hc hf).mpr h)⟩

end Complex
