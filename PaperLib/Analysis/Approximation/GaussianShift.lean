module

public import PaperLib.Analysis.Approximation.GaussianShift.Modes

import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Sequences

/-!
# Zalik's Shifted-Gaussian and Complex Exponential Completeness Theorem in $L^p([a, b])$

This module formalizes Zalik's Müntz–Szász-type completeness characterization for complex
exponential modes $t \mapsto \mathrm{e}^{c_n t}$ and shifted Gaussians
$t \mapsto \mathrm{e}^{-r^2 (t - c_n)^2}$ in $L^p([a, b], \mathbb{C})$ for $1 \le p < \infty$
and $a < b$, under a sectorial non-tangential condition on $(c_n)_{n \in \mathbb{N}}$.

## Main declarations

* `MeasureTheory.topologicalClosure_span_expModeLp_ne_top_of_summable`: necessity of divergence
  $\sum_{c_n \ne 0} \lVert c_n \rVert^{-1} = \infty$ for exponential completeness via infinite
  sinc-damped products and two-sided Paley–Wiener inversion.
* `MeasureTheory.topologicalClosure_span_expModeLp_eq_top_of_not_summable`: sufficiency of
  divergence for sectorial complex frequencies via Hahn–Banach duality and complex half-plane
  Blaschke division.
* `MeasureTheory.topologicalClosure_span_expModeLp_eq_top_iff`: full completeness equivalence for
  sectorial complex exponentials in $L^p([a, b], \mathbb{C})$.
* `MeasureTheory.topologicalClosure_span_gaussianShiftLp_eq_top_iff`: Zalik's completeness
  characterization for complex-shifted Gaussians in $L^p([a, b], \mathbb{C})$.
* `MeasureTheory.topologicalClosure_span_gaussianShiftLp_natCast_eq_top`,
  `MeasureTheory.topologicalClosure_span_gaussianShiftLp_succ_sq_ne_top`: positive ($c_n = n$)
  and negative ($c_n = (n + 1)^2$) witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal FourierTransform Polynomial SchwartzMap

namespace MeasureTheory

/-! ### Section 1: Necessity via Sinc-Damped Infinite Products and Paley–Wiener Inversion -/

private lemma summable_subtype_inv_norm_iff {c : ℕ → ℂ} :
    Summable (fun n : {n : ℕ // c n ≠ 0} ↦ (‖c n.1‖)⁻¹) ↔
      Summable (fun n : ℕ ↦ (‖c n‖)⁻¹) := by
  refine (Subtype.val_injective (p := fun n : ℕ ↦ c n ≠ 0)).summable_iff
    (f := fun n : ℕ ↦ (‖c n‖)⁻¹) fun n hn ↦ ?_
  have hc0 : c n = 0 := by_contra fun hne ↦ hn ⟨⟨n, hne⟩, rfl⟩
  simp [hc0]

private lemma two_pow_le_factorial_two_mul_add_three (j : ℕ) :
    2 ^ j ≤ Nat.factorial (2 * j + 3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ', show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    calc 2 * 2 ^ j ≤ 2 * Nat.factorial (2 * j + 3) := Nat.mul_le_mul_left 2 ih
      _ ≤ ((2 * j + 3 + 1 + 1) * (2 * j + 3 + 1)) * Nat.factorial (2 * j + 3) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * j + 3 + 1 + 1) * ((2 * j + 3 + 1) * Nat.factorial (2 * j + 3)) := by ring

private lemma norm_sinc_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖PaperLib.Complex.sinc z - 1‖ ≤ 2 * ‖z‖ ^ 2 := by
  let a : ℕ → ℂ := fun n ↦ (-1) ^ n * z ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)
  have hsum : HasSum (fun j : ℕ ↦ a (j + 1)) (PaperLib.Complex.sinc z - 1) :=
    (hasSum_nat_add_iff 1).mpr
      (by rw [show ∑ i ∈ Finset.range 1, a i = 1 by simp [a], sub_add_cancel]
          exact PaperLib.Complex.hasSum_sinc z)
  have hterm (j : ℕ) : ‖a (j + 1)‖ ≤ ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ j := by
    dsimp [a]
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, show 2 + 2 * j + 1 = 2 * j + 3 by omega,
      norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast, pow_add]
    have hfac : (2 : ℝ) ^ j ≤ (Nat.factorial (2 * j + 3) : ℝ) := by
      exact_mod_cast two_pow_le_factorial_two_mul_add_three j
    calc ‖z‖ ^ 2 * ‖z‖ ^ (2 * j) / (Nat.factorial (2 * j + 3) : ℝ)
        ≤ ‖z‖ ^ 2 * 1 / (2 : ℝ) ^ j :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg z) hz) (by positivity)) (by positivity) hfac
      _ = ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ j := by rw [mul_one, one_div_pow, div_eq_mul_inv, one_div]
  have hgeom : Summable (fun j : ℕ ↦ ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left (‖z‖ ^ 2)
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖a (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  rw [← hsum.tsum_eq]
  calc ‖∑' j : ℕ, a (j + 1)‖ ≤ ∑' j : ℕ, ‖a (j + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ j := hnorm_sum.tsum_le_tsum hterm hgeom
    _ = ‖z‖ ^ 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = 2 * ‖z‖ ^ 2 := by rw [tsum_geometric_two]; ring

private noncomputable def zalikSincFactor (w : ℂ) (ζ : ℂ) : ℂ :=
  (1 - ζ ^ 2 / w ^ 2) *
    (PaperLib.Complex.sinc ((Real.pi : ℂ) * ((3 * (Real.pi * ‖w‖)⁻¹ : ℝ) : ℂ) * ζ)) ^ 2

private lemma norm_zalikSincFactor_le (w ζ : ℂ) :
    ‖zalikSincFactor w ζ‖ ≤ Real.exp (3 * Real.pi * (3 * (Real.pi * ‖w‖)⁻¹) * |ζ.im|) := by
  by_cases hw : w = 0
  · subst hw; simp [zalikSincFactor]
  · let β : ℝ := 3 * (Real.pi * ‖w‖)⁻¹; have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hpiβ : Real.pi * β = 3 / ‖w‖ := by
      dsimp [β]; field_simp [Real.pi_pos.ne', norm_ne_zero_iff.mpr hw]
    let z : ℂ := (Real.pi : ℂ) * (β : ℂ) * ζ
    have hz_norm : ‖z‖ ^ 2 / 9 = ‖ζ‖ ^ 2 / ‖w‖ ^ 2 := by
      have h1 : ‖z‖ = Real.pi * β * ‖ζ‖ := by
        dsimp [z]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hβ_pos.le]
      rw [h1, hpiβ]; field_simp [norm_ne_zero_iff.mpr hw]; ring
    have hz_im : |z.im| = Real.pi * β * |ζ.im| := by
      rw [show z.im = Real.pi * β * ζ.im by simp [z], abs_mul,
        abs_of_pos (mul_pos Real.pi_pos hβ_pos)]
    have h1 : ‖1 - ζ ^ 2 / w ^ 2‖ ≤ 1 + ‖z‖ ^ 2 / 9 := by
      calc ‖1 - ζ ^ 2 / w ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 2 / w ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ 2 / 9 := by rw [norm_one, norm_div, norm_pow, norm_pow, hz_norm]
    calc ‖zalikSincFactor w ζ‖ = ‖1 - ζ ^ 2 / w ^ 2‖ * ‖PaperLib.Complex.sinc z‖ ^ 2 := by
          dsimp [zalikSincFactor, z, β]; rw [norm_mul, norm_pow]
      _ ≤ (1 + ‖z‖ ^ 2 / 9) * ‖PaperLib.Complex.sinc z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ Real.exp (3 * |z.im|) := Complex.one_add_norm_sq_div_nine_mul_norm_sinc_sq_le_exp z
      _ = Real.exp (3 * Real.pi * β * |ζ.im|) := by rw [hz_im]; ring_nf

private lemma norm_zalikSincFactor_sub_one_le {w ζ : ℂ} {B : ℝ}
    (hζ : ‖ζ‖ ≤ B) (hw : Real.pi * B * (3 * (Real.pi * ‖w‖)⁻¹) ≤ 1) :
    ‖zalikSincFactor w ζ - 1‖ ≤
      17 * Real.pi ^ 2 * B ^ 2 * (3 * (Real.pi * ‖w‖)⁻¹) ^ 2 := by
  by_cases hw0 : w = 0
  · subst hw0; simp [zalikSincFactor]
  · let β : ℝ := 3 * (Real.pi * ‖w‖)⁻¹; have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hpiβ : Real.pi * β = 3 / ‖w‖ := by
      dsimp [β]; field_simp [Real.pi_pos.ne', norm_ne_zero_iff.mpr hw0]
    let z : ℂ := (Real.pi : ℂ) * (β : ℂ) * ζ
    have hz_norm : ‖z‖ = Real.pi * β * ‖ζ‖ := by
      dsimp [z]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hβ_pos.le]
    have hz_le_B : ‖z‖ ≤ Real.pi * B * β := by
      rw [hz_norm]; calc Real.pi * β * ‖ζ‖ ≤ Real.pi * β * B :=
          mul_le_mul_of_nonneg_left hζ (mul_nonneg Real.pi_pos.le hβ_pos.le)
        _ = Real.pi * B * β := by ring
    have hz1 : ‖z‖ ≤ 1 := hz_le_B.trans hw
    have hs1 : ‖PaperLib.Complex.sinc z - 1‖ ≤ 2 * ‖z‖ ^ 2 := norm_sinc_sub_one_le hz1
    have hs_plus : ‖PaperLib.Complex.sinc z + 1‖ ≤ 4 := by
      calc ‖PaperLib.Complex.sinc z + 1‖ = ‖(PaperLib.Complex.sinc z - 1) + 2‖ := by ring_nf
        _ ≤ ‖PaperLib.Complex.sinc z - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * 1 + 2 := by rw [Complex.norm_ofNat]; nlinarith [norm_nonneg z, hz1]
        _ = 4 := by norm_num
    let a : ℂ := -(ζ ^ 2 / w ^ 2); let b : ℂ := PaperLib.Complex.sinc z ^ 2 - 1
    have ha : ‖a‖ = ‖z‖ ^ 2 / 9 := by
      dsimp [a]; rw [norm_neg, norm_div, norm_pow, norm_pow, hz_norm, hpiβ]
      field_simp [norm_ne_zero_iff.mpr hw0]; ring
    have ha1 : ‖a‖ ≤ 1 := by rw [ha]; nlinarith [norm_nonneg z, hz1]
    have hb : ‖b‖ ≤ 8 * ‖z‖ ^ 2 := by
      rw [show b = (PaperLib.Complex.sinc z - 1) * (PaperLib.Complex.sinc z + 1) by
          dsimp [b]; ring, norm_mul]
      calc ‖PaperLib.Complex.sinc z - 1‖ * ‖PaperLib.Complex.sinc z + 1‖
          ≤ (2 * ‖z‖ ^ 2) * 4 := mul_le_mul hs1 hs_plus (norm_nonneg _) (by positivity)
        _ = 8 * ‖z‖ ^ 2 := by ring
    have hz_sq_le : ‖z‖ ^ 2 ≤ Real.pi ^ 2 * B ^ 2 * β ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg z) hz_le_B 2).trans_eq (by ring)
    rw [show zalikSincFactor w ζ - 1 = a + b + a * b by dsimp [zalikSincFactor, a, b, z, β]; ring]
    calc ‖a + b + a * b‖ ≤ ‖a‖ + ‖b‖ + ‖a‖ * ‖b‖ := by
          rw [← norm_mul]; linarith [norm_add_le (a + b) (a * b), norm_add_le a b]
      _ ≤ ‖z‖ ^ 2 / 9 + 8 * ‖z‖ ^ 2 + 1 * (8 * ‖z‖ ^ 2) := by
          have hab := mul_le_mul ha1 hb (norm_nonneg _) zero_le_one; rw [ha] at *; linarith
      _ ≤ 17 * (Real.pi ^ 2 * B ^ 2 * β ^ 2) := by linarith [sq_nonneg ‖z‖]
      _ = 17 * Real.pi ^ 2 * B ^ 2 * β ^ 2 := by ring

private lemma exists_zalikTailEntire {w : ℕ → ℂ} (hsum : Summable (fun n : ℕ ↦ (‖w n‖)⁻¹))
    {R : ℝ} (hR : 0 < R) :
    ∃ N₁ : ℕ, ∃ T : ℂ → ℂ,
      PaleyWiener.IsPaleyWienerEntire (R / 2) T ∧ T 0 = 1 ∧
      ∀ n : ℕ, N₁ ≤ n → w n ≠ 0 → T (w n) = 0 := by
  let β : ℕ → ℝ := fun n ↦ 3 * (Real.pi * ‖w n‖)⁻¹
  have hβ_nonneg (n : ℕ) : 0 ≤ β n := by dsimp [β]; positivity
  have hβ_sum : Summable β := by
    rw [show β = fun n ↦ (3 * Real.pi⁻¹) * (‖w n‖)⁻¹ from funext fun n ↦ by dsimp [β]; ring]
    exact hsum.mul_left _
  obtain ⟨N₁, hN₁⟩ := ((_root_.tendsto_sum_nat_add (fun n ↦ 3 * Real.pi * β n)).eventually
    (ge_mem_nhds (by positivity : 0 < 2 * Real.pi * (R / 2)))).exists
  let T : ℂ → ℂ := fun ζ ↦ ∏' k : ℕ, zalikSincFactor (w (k + N₁)) ζ
  have hβ_shift : Summable (fun k : ℕ ↦ β (k + N₁)) := (summable_nat_add_iff N₁).mpr hβ_sum
  have hβ_zero : Tendsto (fun k : ℕ ↦ β (k + N₁)) atTop (𝓝 0) := hβ_shift.tendsto_atTop_zero
  have hβ_sq_sum : Summable (fun k : ℕ ↦ (β (k + N₁)) ^ 2) := by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hβ_zero.eventually (ge_mem_nhds zero_lt_one))
    refine (summable_nat_add_iff K₀).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        ((summable_nat_add_iff K₀).mpr hβ_shift)
    have hle1 : β (j + K₀ + N₁) ≤ 1 := hK₀ (j + K₀) (Nat.le_add_left K₀ j)
    nlinarith [hβ_nonneg (j + K₀ + N₁)]
  have hunif (B : ℝ) (hB : 0 < B) :
      TendstoUniformlyOn (fun K ζ ↦ ∏ k ∈ Finset.range K, zalikSincFactor (w (k + N₁)) ζ)
        T atTop (Metric.closedBall (0 : ℂ) B) := by
    have hev : ∀ᶠ k in atTop, ∀ ζ ∈ Metric.closedBall (0 : ℂ) B,
        ‖zalikSincFactor (w (k + N₁)) ζ - 1‖ ≤
          17 * Real.pi ^ 2 * B ^ 2 * (β (k + N₁)) ^ 2 := by
      have ht : Tendsto (fun k : ℕ ↦ Real.pi * B * β (k + N₁)) atTop (𝓝 0) := by
        simpa [mul_zero] using hβ_zero.const_mul (Real.pi * B)
      filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with k hk ζ hζ
      exact norm_zalikSincFactor_sub_one_le (by simpa using hζ) hk
    have hprod := Summable.hasProdUniformlyOn_nat_one_add
      (f := fun k ζ ↦ zalikSincFactor (w (k + N₁)) ζ - 1)
      (isCompact_closedBall (0 : ℂ) B) (hβ_sq_sum.mul_left (17 * Real.pi ^ 2 * B ^ 2))
      hev fun k ↦ Continuous.continuousOn (by dsimp [zalikSincFactor]; fun_prop)
    have hfun : (fun k ζ ↦ 1 + (zalikSincFactor (w (k + N₁)) ζ - 1)) =
        fun k ζ ↦ zalikSincFactor (w (k + N₁)) ζ := by ext k ζ; ring
    have hlim : (fun ζ ↦ ∏' k, (1 + (zalikSincFactor (w (k + N₁)) ζ - 1))) = T := by
      ext ζ; simp [T]
    rw [hfun, hlim] at hprod; exact hprod.tendstoUniformlyOn_finsetRange
  have hdiff_T : Differentiable ℂ T := fun ζ₀ ↦ by
    let B : ℝ := ‖ζ₀‖ + 1; have hB : 0 < B := by positivity
    have hdiff_fin (K : ℕ) : DifferentiableOn ℂ
        (fun ζ ↦ ∏ k ∈ Finset.range K, zalikSincFactor (w (k + N₁)) ζ) (Metric.ball 0 B) :=
      Differentiable.differentiableOn (by dsimp [zalikSincFactor]; fun_prop)
    exact (((hunif B hB).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
      |>.differentiableOn (Eventually.of_forall hdiff_fin) Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp [B]))
  have hbd_T (ζ : ℂ) : ‖T ζ‖ ≤ 1 * Real.exp (2 * Real.pi * (R / 2) * |ζ.im|) := by
    let B : ℝ := ‖ζ‖ + 1; have hB : 0 < B := by positivity
    refine le_of_tendsto ((hunif B hB).tendsto_at (by simp [B])).norm
      (Eventually.of_forall fun K ↦ ?_)
    rw [one_mul, norm_prod]
    calc ∏ k ∈ Finset.range K, ‖zalikSincFactor (w (k + N₁)) ζ‖
        ≤ ∏ k ∈ Finset.range K, Real.exp (3 * Real.pi * β (k + N₁) * |ζ.im|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun k _ ↦ norm_zalikSincFactor_le (w (k + N₁)) ζ
      _ = Real.exp ((∑ k ∈ Finset.range K, 3 * Real.pi * β (k + N₁)) * |ζ.im|) := by
          rw [← Real.exp_sum, Finset.sum_mul]
      _ ≤ Real.exp ((∑' k : ℕ, 3 * Real.pi * β (k + N₁)) * |ζ.im|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            ((hβ_shift.mul_left (3 * Real.pi)).sum_le_tsum (Finset.range K)
              fun k _ ↦ mul_nonneg (by positivity) (hβ_nonneg _)) (abs_nonneg _))
      _ ≤ Real.exp (2 * Real.pi * (R / 2) * |ζ.im|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN₁ (abs_nonneg _))
  have hT0 : T 0 = 1 := by
    dsimp [T]
    rw [show (fun k : ℕ ↦ zalikSincFactor (w (k + N₁)) 0) = fun _ ↦ (1 : ℂ) from
      funext fun k ↦ by simp [zalikSincFactor], tprod_one]
  refine ⟨N₁, T, ⟨hdiff_T, 1, zero_le_one, hbd_T⟩, hT0, fun n hn hwn ↦ ?_⟩
  let B : ℝ := ‖w n‖ + 1; have hB : 0 < B := by positivity
  refine tendsto_nhds_unique ((hunif B hB).tendsto_at (by simp [B]))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (n - N₁)] with K hK
  refine (Finset.prod_eq_zero (Finset.mem_range.mpr hK) ?_).symm
  rw [Nat.sub_add_cancel hn]; dsimp [zalikSincFactor]
  rw [div_self (pow_ne_zero 2 hwn), sub_self, zero_mul]

private lemma isRapidPaleyWiener_mul_linear {R : ℝ} {F : ℂ → ℂ}
    (hF : PaleyWiener.IsRapidPaleyWiener R F) (α β : ℂ) :
    PaleyWiener.IsRapidPaleyWiener R (fun ζ ↦ (α + β * ζ) * F ζ) := fun k ↦ by
  convert ((hF k).smul α).add ((hF (k + 1)).smul β) using 1
  ext ζ; simp [smul_eq_mul, pow_succ]; ring

private lemma isRapidPaleyWiener_mul_entire {R₁ R₂ : ℝ} {F T : ℂ → ℂ}
    (hF : PaleyWiener.IsRapidPaleyWiener R₁ F) (hT : PaleyWiener.IsPaleyWienerEntire R₂ T) :
    PaleyWiener.IsRapidPaleyWiener (R₁ + R₂) (fun ζ ↦ T ζ * F ζ) := fun k ↦ by
  obtain ⟨hdT, CT, hCT, hbT⟩ := hT; obtain ⟨hdF, CF, hCF, hbF⟩ := hF k
  refine ⟨by rw [show (fun ζ : ℂ ↦ ζ ^ k * (T ζ * F ζ)) = fun ζ ↦ T ζ * (ζ ^ k * F ζ) from
      funext fun ζ ↦ by ring]; exact hdT.mul hdF, CT * CF, mul_nonneg hCT hCF, fun ζ ↦ ?_⟩
  calc ‖ζ ^ k * (T ζ * F ζ)‖ = ‖T ζ‖ * ‖ζ ^ k * F ζ‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ (CT * Real.exp (2 * Real.pi * R₂ * |ζ.im|)) *
          (CF * Real.exp (2 * Real.pi * R₁ * |ζ.im|)) :=
        mul_le_mul (hbT ζ) (hbF ζ) (norm_nonneg _) (by positivity)
    _ = CT * CF * Real.exp (2 * Real.pi * (R₁ + R₂) * |ζ.im|) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

private lemma entire_mul_ne_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : ∃ z, f z ≠ 0) (hg0 : ∃ z, g z ≠ 0) :
    ∃ z, f z * g z ≠ 0 := by
  by_contra! hall
  obtain ⟨z₁, hz₁⟩ := hf0; obtain ⟨z₂, hz₂⟩ := hg0
  have hev_g : ∀ᶠ z in 𝓝 z₁, g z = 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hz₁] with z hfz
    exact (mul_eq_zero.mp (hall z)).resolve_left hfz
  have htend : Tendsto (fun k : ℕ ↦ z₁ + (1 / ((k : ℂ) + 1))) atTop (𝓝[≠] z₁) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).const_add z₁
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
      exact_mod_cast Nat.succ_ne_zero k
  have hfreq : ∃ᶠ z in 𝓝[≠] z₁, g z = 0 :=
    htend.frequently (Eventually.frequently (htend.eventually (nhdsWithin_le_nhds hev_g)))
  have hana : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  exact hz₂ (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z₁) hfreq (mem_univ z₂))

private lemma setIntegral_pos_of_continuousOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ t ∈ Icc a b, 0 ≤ g t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hpos : 0 < g t₀) : 0 < ∫ t in Icc a b, g t := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont t₀ ht₀) (g t₀ / 2) (half_pos hpos)
  let u : ℝ := max a (t₀ - δ / 2); let v : ℝ := min b (t₀ + δ / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hsub : Icc u v ⊆ Icc a b :=
    fun t ht ↦ ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hlb : ∀ t ∈ Icc u v, g t₀ / 2 ≤ g t := fun t ht ↦ by
    have hd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (t₀ - δ / 2)).trans ht.1],
        by linarith [ht.2.trans (min_le_right b (t₀ + δ / 2))]⟩
    have hgt := hclose (hsub ht) hd; rw [Real.dist_eq, abs_lt] at hgt; linarith
  have hint_ab : IntegrableOn g (Icc a b) volume := hg_cont.integrableOn_compact isCompact_Icc
  calc 0 < (v - u) * (g t₀ / 2) := mul_pos (sub_pos.mpr huv) (half_pos hpos)
    _ = ∫ _ in Icc u v, (g t₀ / 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_pos.mpr huv).le, smul_eq_mul]
    _ ≤ ∫ t in Icc u v, g t := setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hint_ab.mono_set hsub) measurableSet_Icc hlb
    _ ≤ ∫ t in Icc a b, g t := setIntegral_mono_set hint_ab
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hg_nn t ht)
        (Eventually.of_forall fun t ht ↦ hsub ht)

/-- **Necessity in Zalik's exponential completeness theorem**: for $1 \le p \le \infty$, $a < b$,
and any sequence $(c_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$ satisfying
$\sum_{c_n \ne 0} \lVert c_n \rVert^{-1} < \infty$, the closed complex linear span of
$\{t \mapsto \mathrm{e}^{c_n t} : n \in \mathbb{N}\}$ is a proper subspace of
$L^p([a, b], \mathbb{C})$. -/
theorem topologicalClosure_span_expModeLp_ne_top_of_summable
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) {c : ℕ → ℂ}
    (hsum : Summable (fun n : {n : ℕ // c n ≠ 0} ↦ (‖c n.1‖)⁻¹)) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      expModeLp p a b (c n))).topologicalClosure ≠ ⊤ := by
  classical
  let R : ℝ := (b - a) / 2; let m : ℝ := (a + b) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hsum_c : Summable (fun n : ℕ ↦ (‖c n‖)⁻¹) := summable_subtype_inv_norm_iff.mp hsum
  let w : ℕ → ℂ := fun n ↦ Complex.I * c n / (2 * (Real.pi : ℂ))
  have hw_norm (n : ℕ) : ‖w n‖ = ‖c n‖ / (2 * Real.pi) := by
    dsimp [w]; rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hsum_w : Summable (fun n : ℕ ↦ (‖w n‖)⁻¹) := by
    rw [show (fun n : ℕ ↦ (‖w n‖)⁻¹) = fun n : ℕ ↦ (2 * Real.pi) * (‖c n‖)⁻¹ from
      funext fun n ↦ by rw [hw_norm]; field_simp [Real.two_pi_pos.ne']]
    exact hsum_c.mul_left _
  obtain ⟨N₁, T, hT_pw, hT0, hT_zero⟩ := exists_zalikTailEntire hsum_w hR
  let η : ℝ → ℂ := fun x ↦ PaleyWiener.posBump12 (4 / R * x + 3 / 2)
  have hη_supp : PaleyWiener.IsSupportedInIcc (R / 2) η := fun x hx ↦ by
    apply PaleyWiener.isSupportedOnIcc_posBump12 (4 / R * x + 3 / 2)
    intro hmem; rcases lt_abs.mp hx with hx_gt | hx_lt
    · have : 2 < 4 / R * x := by rw [div_mul_eq_mul_div, lt_div_iff₀ hR]; linarith
      linarith [hmem.2]
    · have : 4 / R * x < -2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hR]; linarith
      linarith [hmem.1]
  let E : ℂ → ℂ := PaleyWiener.fourierLaplaceInterval (R / 2) η
  have hE_rapid : PaleyWiener.IsRapidPaleyWiener (R / 2) E :=
    PaleyWiener.isRapidPaleyWiener_fourierLaplaceInterval (by positivity)
      (PaleyWiener.contDiff_posBump12.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
      hη_supp
  have hE0_ne : E 0 ≠ 0 := by
    dsimp [E]; rw [PaleyWiener.fourierLaplaceInterval_def]
    rw [show (fun x : ℝ ↦ η x * PaleyWiener.fourierLaplacePhase 0 x) =
        fun x : ℝ ↦ ((PaleyWiener.posBump12Bump (4 / R * x + 3 / 2) : ℝ) : ℂ) from
      funext fun x ↦ by simp [η], integral_complex_ofReal]
    have hpos : 0 < ∫ x in Icc (-(R / 2)) (R / 2),
        PaleyWiener.posBump12Bump (4 / R * x + 3 / 2) := by
      refine setIntegral_pos_of_continuousOn (a := -(R / 2)) (b := R / 2) (by linarith)
        (PaleyWiener.posBump12Bump.continuous.comp
          ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
        (fun x _ ↦ PaleyWiener.posBump12Bump.nonneg) (t₀ := 0) ⟨by linarith, by linarith⟩ ?_
      have hval : (PaleyWiener.posBump12 (4 / R * 0 + 3 / 2)).re = 1 := by
        rw [mul_zero, zero_add, PaleyWiener.posBump12_three_halves, Complex.one_re]
      change 0 < (PaleyWiener.posBump12 (4 / R * 0 + 3 / 2)).re; rw [hval]; exact zero_lt_one
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  let P₀ : ℂ → ℂ := fun ζ ↦ ζ * ∏ n ∈ Finset.range N₁, if c n = 0 then 1 else (1 - ζ / w n)
  have hP₀_diff : Differentiable ℂ P₀ := differentiable_id.mul <| Differentiable.fun_finsetProd
    fun n _ ↦ by split_ifs <;> [exact differentiable_const 1; fun_prop]
  have hPE_rapid : PaleyWiener.IsRapidPaleyWiener (R / 2) (fun ζ ↦ P₀ ζ * E ζ) := by
    have hprod_rapid : ∀ m : ℕ, PaleyWiener.IsRapidPaleyWiener (R / 2)
        (fun ζ ↦ (∏ n ∈ Finset.range m, if c n = 0 then 1 else (1 - ζ / w n)) * E ζ) := by
      intro m; induction m with
      | zero => simpa using hE_rapid
      | succ m ih =>
        rw [show (fun ζ : ℂ ↦ (∏ n ∈ Finset.range (m + 1),
            if c n = 0 then 1 else (1 - ζ / w n)) * E ζ) =
            fun ζ : ℂ ↦ (1 + (if c m = 0 then 0 else -(w m)⁻¹) * ζ) *
              ((∏ n ∈ Finset.range m, if c n = 0 then 1 else (1 - ζ / w n)) * E ζ) from
          funext fun ζ ↦ by rw [Finset.prod_range_succ]; split_ifs <;> ring]
        exact isRapidPaleyWiener_mul_linear ih 1 (if c m = 0 then 0 else -(w m)⁻¹)
    rw [show (fun ζ ↦ P₀ ζ * E ζ) = fun ζ ↦ (0 + 1 * ζ) *
        ((∏ n ∈ Finset.range N₁, if c n = 0 then 1 else (1 - ζ / w n)) * E ζ) from
      funext fun ζ ↦ by dsimp [P₀]; ring]
    exact isRapidPaleyWiener_mul_linear (hprod_rapid N₁) 0 1
  let H : ℂ → ℂ := fun ζ ↦ T ζ * (P₀ ζ * E ζ)
  have hH_rapid : PaleyWiener.IsRapidPaleyWiener R H := by
    have h := isRapidPaleyWiener_mul_entire hPE_rapid hT_pw; rwa [add_halves] at h
  have hP₀_ne : ∃ z : ℂ, P₀ z ≠ 0 := by
    let x₀ : ℝ := (∑ n ∈ Finset.range N₁, ‖w n‖) + 1
    have hx₀_pos : 0 < x₀ := by
      dsimp [x₀]; linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range N₁) ↦ norm_nonneg (w n)]
    refine ⟨(x₀ : ℂ), mul_ne_zero (Complex.ofReal_ne_zero.mpr hx₀_pos.ne')
      (Finset.prod_ne_zero_iff.mpr fun n hn ↦ ?_)⟩
    split_ifs with hc0
    · exact one_ne_zero
    · have hlt : ‖w n‖ < x₀ := by
        dsimp [x₀]; linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (w k)) hn]
      intro hsub
      have hwn0 : w n ≠ 0 := by
        dsimp [w]; exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hc0)
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      have hnorm := congrArg norm ((div_eq_one_iff_eq hwn0).mp (sub_eq_zero.mp hsub).symm)
      rw [Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le] at hnorm; linarith
  have hH_ne : ∃ z : ℂ, H z ≠ 0 :=
    entire_mul_ne_zero hT_pw.1 (hP₀_diff.mul hE_rapid.differentiable)
      ⟨0, by rw [hT0]; exact one_ne_zero⟩
      (entire_mul_ne_zero hP₀_diff hE_rapid.differentiable hP₀_ne ⟨0, hE0_ne⟩)
  have hH_wn (n : ℕ) : H (w n) = 0 := by
    dsimp [H]; by_cases hc0 : c n = 0
    · simp [show w n = 0 by simp [w, hc0], P₀]
    · have hwn0 : w n ≠ 0 := by
        dsimp [w]; exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hc0)
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      rcases lt_or_ge n N₁ with hlt | hge
      · simp [show P₀ (w n) = 0 from mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp [hc0, div_self hwn0]))]
      · simp [hT_zero n hge hwn0]
  let ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ (PaleyWiener.schwartzOfRapidPaleyWiener hR.le hH_rapid)
  let ψ₀ : ℝ → ℂ := ⇑ψS
  have hψ₀_fl : PaleyWiener.fourierLaplaceInterval R ψ₀ = H :=
    PaleyWiener.fourierLaplaceInterval_fourierInv_schwartz hR.le hH_rapid
  obtain ⟨x₀, hx₀, hψ₀_x₀⟩ : ∃ x ∈ Icc (-R) R, ψ₀ x ≠ 0 := by
    by_contra! hall; obtain ⟨z₀, hz₀⟩ := hH_ne; apply hz₀
    rw [← hψ₀_fl, PaleyWiener.fourierLaplaceInterval_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hall x hx]
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ψ : ℝ → ℂ := fun t ↦ ψ₀ (t - m)
  have hψ_cont : Continuous ψ := ψS.continuous.comp (continuous_id.sub continuous_const)
  have ht₀_mem : x₀ + m ∈ Icc a b := by
    dsimp [R, m] at hx₀ ⊢; exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  obtain ⟨Mψ_raw, hMψ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    hψ_cont.continuousOn
  let Mψ : ℝ := max Mψ_raw 0
  have hMψ (t : ℝ) (ht : t ∈ Icc a b) : ‖ψ t‖ ≤ Mψ := (hMψ_raw t ht).trans (le_max_left _ _)
  let Φ : Lp ℂ p μ → ℂ := fun f ↦ ∫ t, f t * ψ t ∂μ
  have hint_lp (f : Lp ℂ p μ) : Integrable (fun t ↦ f t * ψ t) μ := by
    refine Integrable.mono' (((Lp.memLp f).integrable Fact.out).norm.mul_const Mψ)
      ((Lp.aestronglyMeasurable f).mul hψ_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMψ t ht) (norm_nonneg _)
  have hΦ_lip (f g : Lp ℂ p μ) :
      ‖Φ f - Φ g‖ ≤
        Mψ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f - g‖ := by
    have hsub_int : Φ f - Φ g = ∫ t, (f t - g t) * ψ t ∂μ := by
      dsimp [Φ]; rw [← integral_sub (hint_lp f) (hint_lp g)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    have hcoediff : (fun t ↦ (f t - g t) * ψ t) =ᵐ[μ] fun t ↦ (f - g) t * ψ t := by
      filter_upwards [Lp.coeFn_sub f g] with t ht; rw [ht, Pi.sub_apply]
    have hf1_mem : MemLp (f - g) 1 μ := (Lp.memLp (f - g)).mono_exponent Fact.out
    have hf1 : Integrable (f - g) μ := (Lp.memLp (f - g)).integrable Fact.out
    have hnorm_l1 : ∫ t, ‖(f - g) t‖ ∂μ ≤
        (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f - g‖ := by
      have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        (Lp.aestronglyMeasurable (f - g))
      have hfin2 : eLpNorm (f - g) p μ *
          μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (Lp.memLp (f - g)).eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ Set.univ))
        rw [ENNReal.toReal_one, div_one, sub_nonneg]
        rcases eq_or_ne p ⊤ with rfl | hp_ne
        · simp
        · have hp1 : 1 ≤ p.toReal := by
            simpa using ENNReal.toReal_mono hp_ne (Fact.out : 1 ≤ p)
          rw [one_div, inv_le_one₀ (by positivity)]; exact hp1
      have htr := (ENNReal.toReal_le_toReal hf1_mem.eLpNorm_ne_top hfin2).mpr he
      rw [ENNReal.toReal_mul, ← Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm,
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f - g))] at htr
      · exact htr.trans_eq (mul_comm _ _)
      · exact Lp.aestronglyMeasurable (f - g)
    rw [hsub_int, integral_congr_ae hcoediff]
    calc ‖∫ t, (f - g) t * ψ t ∂μ‖ ≤ ∫ t, ‖(f - g) t * ψ t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖(f - g) t‖ * Mψ ∂μ := by
          refine integral_mono_ae (hint_lp (f - g)).norm (hf1.norm.mul_const Mψ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMψ t ht) (norm_nonneg _)
      _ = Mψ * ∫ t, ‖(f - g) t‖ ∂μ := by rw [integral_mul_const, mul_comm]
      _ ≤ Mψ * ((μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left hnorm_l1 (le_max_right _ _)
      _ = Mψ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f - g‖ := by ring
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]; intro f ε hε
    let K : ℝ := Mψ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun g hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖Φ g - Φ f‖
        ≤ Mψ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖g - f‖ := hΦ_lip g f
      _ ≤ K * ‖g - f‖ := by dsimp [K]; nlinarith [norm_nonneg (g - f)]
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hΦ_exp (n : ℕ) : Φ (expModeLp p a b (c n)) = 0 := by
    dsimp [Φ, μ]
    have hcongr : (fun t : ℝ ↦ expModeLp p a b (c n) t * ψ t) =ᵐ[volume.restrict (Icc a b)]
        fun t : ℝ ↦ Complex.exp (c n * (t : ℂ)) * ψ₀ (t - m) := by
      filter_upwards [coeFn_expModeLp p a b (c n)] with t ht; rw [ht]
    rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    have hshift : (fun t : ℝ ↦ Complex.exp (c n * (t : ℂ)) * ψ₀ (t - m)) =
        fun t : ℝ ↦ (fun x : ℝ ↦ Complex.exp (c n * (m : ℂ)) *
          (ψ₀ x * PaleyWiener.fourierLaplacePhase (w n) x)) (t - m) := by
      ext t; dsimp [PaleyWiener.fourierLaplacePhase_apply, w]
      have hexp : -2 * (Real.pi : ℂ) * Complex.I *
          (Complex.I * c n / (2 * (Real.pi : ℂ))) * ((t - m : ℝ) : ℂ) =
          c n * ((t : ℂ) - (m : ℂ)) := by
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        field_simp [hpi]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, mul_comm (ψ₀ (t - m)), ← mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hsub_int := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ Complex.exp (c n * (m : ℂ)) *
        (ψ₀ x * PaleyWiener.fourierLaplacePhase (w n) x)) m (a := a) (b := b)
    rw [hshift, hsub_int, show a - m = -R by dsimp [m, R]; ring,
      show b - m = R by dsimp [m, R]; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← PaleyWiener.fourierLaplaceInterval_def, hψ₀_fl, hH_wn n, mul_zero]
  have hΦ_zero : Φ 0 = 0 := by
    dsimp [Φ]
    have h0 : (fun t : ℝ ↦ (0 : Lp ℂ p μ) t * ψ t) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Lp.coeFn_zero ℂ p μ] with t ht; rw [ht, Pi.zero_apply, zero_mul]
    exact (integral_congr_ae h0).trans (integral_zero ℝ ℂ)
  have hΦ_add (f g : Lp ℂ p μ) : Φ (f + g) = Φ f + Φ g := by
    dsimp [Φ]
    have hadd : (fun t ↦ (f + g) t * ψ t) =ᵐ[μ] fun t ↦ f t * ψ t + g t * ψ t := by
      filter_upwards [Lp.coeFn_add f g] with t ht; rw [ht, Pi.add_apply, add_mul]
    exact (integral_congr_ae hadd).trans (integral_add (hint_lp f) (hint_lp g))
  have hΦ_smul (α : ℂ) (f : Lp ℂ p μ) : Φ (α • f) = α * Φ f := by
    dsimp [Φ]
    have hsm : (fun t ↦ (α • f) t * ψ t) =ᵐ[μ] fun t ↦ α * (f t * ψ t) := by
      filter_upwards [Lp.coeFn_smul α f] with t ht; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact (integral_congr_ae hsm).trans (integral_const_mul α _)
  let W := Submodule.span ℂ (Set.range fun n : ℕ ↦ expModeLp p a b (c n))
  have hΦ_W : (W : Set (Lp ℂ p μ)) ⊆ {f : Lp ℂ p μ | Φ f = 0} := fun f hf ↦ by
    refine Submodule.span_induction (p := fun g _ ↦ Φ g = 0) ?_ hΦ_zero
      (fun x y _ _ hx hy ↦ by rw [hΦ_add, hx, hy, add_zero])
      (fun α x _ hx ↦ by rw [hΦ_smul, hx, mul_zero]) hf
    rintro _ ⟨n, rfl⟩; exact hΦ_exp n
  intro htop
  have hψ_conj_cont : Continuous (fun t : ℝ ↦ star (ψ t)) := continuous_star.comp hψ_cont
  let g_test : Lp ℂ p μ := (memLp_of_continuous_restrict_Icc hψ_conj_cont p a b).toLp
    (fun t ↦ star (ψ t))
  have hg_mem : g_test ∈ (W.topologicalClosure : Set (Lp ℂ p μ)) := by rw [htop]; trivial
  rw [Submodule.topologicalClosure_coe] at hg_mem
  have hg_zero : Φ g_test = 0 :=
    closure_minimal hΦ_W (isClosed_eq hΦ_cont continuous_const) hg_mem
  have hg_pos : Φ g_test ≠ 0 := by
    dsimp [Φ, g_test, μ]
    have hcongr : (fun t : ℝ ↦
        (memLp_of_continuous_restrict_Icc hψ_conj_cont p a b).toLp (fun t ↦ star (ψ t)) t * ψ t) =ᵐ[
          volume.restrict (Icc a b)] fun t : ℝ ↦ ((‖ψ t‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_restrict_Icc hψ_conj_cont p a b)]
        with t ht
      rw [ht, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    change (∫ t : ℝ, (memLp_of_continuous_restrict_Icc hψ_conj_cont p a b).toLp
      (fun t ↦ star (ψ t)) t * ψ t ∂volume.restrict (Icc a b)) ≠ 0
    rw [integral_congr_ae hcongr, integral_complex_ofReal]
    have hpos : 0 < ∫ t in Icc a b, ‖ψ t‖ ^ 2 := by
      refine setIntegral_pos_of_continuousOn hab
        (hψ_cont.norm.pow 2).continuousOn (fun t _ ↦ sq_nonneg _) ht₀_mem ?_
      have hval : ψ (x₀ + m) = ψ₀ x₀ := by simp [ψ]
      rw [hval]; exact sq_pos_of_pos (norm_pos_iff.mpr hψ₀_x₀)
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hg_pos hg_zero

/-! ### Section 2: Sufficiency via Hahn–Banach Duality and Complex Half-Plane Blaschke Division -/

private lemma exists_strongDual_complex_annihilating_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (hne : W ≠ ⊤) :
    ∃ Λ : StrongDual ℂ E, Λ ≠ 0 ∧ ∀ x ∈ W, Λ x = 0 := by
  have ⟨x₀, hx₀⟩ : ∃ x : E, x ∉ (W : Set E) := by
    by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨φ, u, hφx₀, hφW⟩ :=
    geometric_hahn_banach_point_closed (W.restrictScalars ℝ).convex hW hx₀
  have hφ_zero : ∀ y ∈ W, φ y = 0 := fun y hy ↦ by
    by_contra hne0
    have hlt := hφW _ ((W.restrictScalars ℝ).smul_mem ((u - 1) / φ y) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at hlt; linarith
  have hφx_ne : φ x₀ ≠ 0 := by
    have h0 : φ 0 = 0 := map_zero φ
    have hu0 : u < 0 := by linarith [hφW 0 W.zero_mem]
    linarith
  refine ⟨φ.extendRCLike (𝕜 := ℂ), fun h0 ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_eq := congrArg (fun f : StrongDual ℂ E ↦ RCLike.re (f x₀)) h0
    rw [StrongDual.re_extendRCLike_apply] at hx_eq
    simp only [zero_apply, map_zero] at hx_eq
    exact hφx_ne hx_eq
  · rw [StrongDual.extendRCLike_apply, hφ_zero y hy,
      hφ_zero (RCLike.I • y) (W.smul_mem Complex.I hy)]
    simp

private noncomputable def monomialMulExpLp (p : ℝ≥0∞) (a b : ℝ) (k : ℕ) (z : ℂ) :
    Lp ℂ p (volume.restrict (Icc a b)) :=
  (memLp_of_continuous_restrict_Icc (by fun_prop) p a b).toLp
    (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)))

private lemma coeFn_monomialMulExpLp (p : ℝ≥0∞) (a b : ℝ) (k : ℕ) (z : ℂ) :
    (monomialMulExpLp p a b k z : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma monomialMulExpLp_zero (p : ℝ≥0∞) (a b : ℝ) (z : ℂ) :
    monomialMulExpLp p a b 0 z = expModeLp p a b z := by
  ext1
  filter_upwards [coeFn_monomialMulExpLp p a b 0 z, coeFn_expModeLp p a b z] with t h1 h2
  rw [h1, h2]; simp

private lemma hasDerivAt_monomialMulExpLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (a b : ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ monomialMulExpLp p a b k w)
      (monomialMulExpLp p a b (k + 1) z) z := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let T : ℝ := max |a| |b| + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith [abs_nonneg a, le_max_left |a| |b|]
  let K : ℝ := T ^ k * Real.exp (‖z‖ * T) * T ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have ht_lim : Tendsto (fun h : ℂ ↦ (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * (K * ‖h‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa [mul_zero] using ((continuous_norm.tendsto (0 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))) |>.const_mul K).const_mul
      ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_lim
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hT_pos)),
    self_mem_nhdsWithin] with h hh_ball hh_ne
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  have hhT : ‖h‖ * T ≤ 1 := by
    have hlt : ‖h‖ < 1 / T := by simpa [one_div] using hh_ball
    exact ((lt_div_iff₀ hT_pos).mp hlt).le
  change ‖h⁻¹ • (monomialMulExpLp p a b k (z + h) - monomialMulExpLp p a b k z) -
    monomialMulExpLp p a b (k + 1) z‖ ≤ _
  refine (Lp.norm_le_of_ae_bound (mul_nonneg hK_nn (norm_nonneg h)) ?_).trans_eq (by ring)
  filter_upwards [Lp.coeFn_sub (h⁻¹ • (monomialMulExpLp p a b k (z + h) -
      monomialMulExpLp p a b k z)) (monomialMulExpLp p a b (k + 1) z),
    Lp.coeFn_smul h⁻¹ (monomialMulExpLp p a b k (z + h) - monomialMulExpLp p a b k z),
    Lp.coeFn_sub (monomialMulExpLp p a b k (z + h)) (monomialMulExpLp p a b k z),
    coeFn_monomialMulExpLp p a b k (z + h), coeFn_monomialMulExpLp p a b k z,
    coeFn_monomialMulExpLp p a b (k + 1) z, ae_restrict_mem measurableSet_Icc]
    with t hsub1 hsm hsub2 hc1 hc2 hc3 ht
  change ‖(h⁻¹ • (monomialMulExpLp p a b k (z + h) - monomialMulExpLp p a b k z) -
    monomialMulExpLp p a b (k + 1) z) t‖ ≤ K * ‖h‖
  rw [hsub1, Pi.sub_apply, hsm, Pi.smul_apply, hsub2, Pi.sub_apply, hc1, hc2, hc3, smul_eq_mul]
  have ht_abs : |t| ≤ T := by
    rw [abs_le]; dsimp [T]
    exact ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hht_le1 : ‖h * (t : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ht_abs (norm_nonneg h)).trans hhT
  have hne0 : h ≠ 0 := by simpa using hh_ne
  have hexp_id : h⁻¹ * ((t : ℂ) ^ k * Complex.exp ((z + h) * (t : ℂ)) -
      (t : ℂ) ^ k * Complex.exp (z * (t : ℂ))) -
      (t : ℂ) ^ (k + 1) * Complex.exp (z * (t : ℂ)) =
      (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) *
        (h⁻¹ * (Complex.exp (h * (t : ℂ)) - 1 - h * (t : ℂ))) := by
    rw [add_mul, Complex.exp_add, pow_succ]; field_simp
  rw [hexp_id, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_inv]
  have hexp_z : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (‖z‖ * T) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (z * (t : ℂ)).re ≤ ‖z * (t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ * T := mul_le_mul_of_nonneg_left ht_abs (norm_nonneg z)
  have hrem : ‖h‖⁻¹ * ‖Complex.exp (h * (t : ℂ)) - 1 - h * (t : ℂ)‖ ≤ T ^ 2 * ‖h‖ := by
    have hb := Complex.norm_exp_sub_one_sub_id_le hht_le1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hb
    calc ‖h‖⁻¹ * ‖Complex.exp (h * (t : ℂ)) - 1 - h * (t : ℂ)‖
        ≤ ‖h‖⁻¹ * (‖h‖ ^ 2 * |t| ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |t| ^ 2 * ‖h‖ := by field_simp
      _ ≤ T ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg t) ht_abs 2) (norm_nonneg h)
  calc |t| ^ k * ‖Complex.exp (z * (t : ℂ))‖ *
        (‖h‖⁻¹ * ‖Complex.exp (h * (t : ℂ)) - 1 - h * (t : ℂ)‖)
      ≤ (T ^ k * Real.exp (‖z‖ * T)) * (T ^ 2 * ‖h‖) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht_abs k) hexp_z
          (norm_nonneg _) (by positivity)) hrem (by positivity) (by positivity)
    _ = K * ‖h‖ := by dsimp [K]; ring

private lemma iteratedDeriv_dual_expModeLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (a b : ℝ)
    (Λ : StrongDual ℂ (Lp ℂ p (volume.restrict (Icc a b)))) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ Λ (expModeLp p a b w)) z =
      Λ (monomialMulExpLp p a b k z) := by
  have hgen : ∀ m j : ℕ, ∀ w₀ : ℂ,
      iteratedDeriv m (fun w : ℂ ↦ Λ (monomialMulExpLp p a b j w)) w₀ =
        Λ (monomialMulExpLp p a b (j + m) w₀) := by
    intro m; induction m with
    | zero => intro j w₀; simp
    | succ m ih =>
      intro j w₀
      have hd : (_root_.deriv fun w : ℂ ↦ Λ (monomialMulExpLp p a b j w)) =
          fun w : ℂ ↦ Λ (monomialMulExpLp p a b (j + 1) w) := funext fun w ↦
        (Λ.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_monomialMulExpLp a b j w)).deriv
      rw [iteratedDeriv_succ', hd, ih (j + 1) w₀, add_right_comm, add_assoc]
  rw [show (fun w : ℂ ↦ Λ (expModeLp p a b w)) = fun w : ℂ ↦ Λ (monomialMulExpLp p a b 0 w) from
    funext fun w ↦ by rw [monomialMulExpLp_zero], hgen k 0 z, zero_add]

private lemma norm_mul_dslope_le_of_rightHalfPlane_complex {G : ℂ → ℂ} {M : ℝ} {w₀ : ℂ}
    (hM : 0 ≤ M) (hw₀ : 0 < w₀.re) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : G w₀ = 0) :
    let G' : ℂ → ℂ := fun z ↦ (z + starRingEnd ℂ w₀) * dslope G w₀ z
    DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} ∧ ContinuousOn G' {z : ℂ | 0 ≤ z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M) ∧
    (∀ z : ℂ, z ≠ w₀ → G' z = (z + starRingEnd ℂ w₀) / (z - w₀) * G z) := by
  intro G'
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff' : DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.add (differentiableOn_const _)).mul
      ((Complex.differentiableOn_dslope (hopen.mem_nhds hw₀)).mpr hdiff)
  have hform : ∀ z : ℂ, z ≠ w₀ → G' z = (z + starRingEnd ℂ w₀) / (z - w₀) * G z := fun z hz ↦ by
    dsimp only [G']; rw [dslope_of_ne G hz, slope_def_field, hzero, sub_zero]; ring
  have hcont' : ContinuousOn G' {z : ℂ | 0 ≤ z.re} := fun z hz ↦ by
    by_cases hzpos : 0 < z.re
    · exact (hdiff'.differentiableAt (hopen.mem_nhds hzpos)).continuousAt.continuousWithinAt
    · have hzne : z ≠ w₀ := fun h ↦ hzpos (h ▸ hw₀)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (((continuousWithinAt_id.add continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzne)).mul
          (hcont z hz)) ?_ (hform z hzne)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)] with u hu using hform u hu
  have him (u : ℂ) (hu : u.re = 0) : ‖(u + starRingEnd ℂ w₀) / (u - w₀)‖ = 1 := by
    have hsq : ‖u + starRingEnd ℂ w₀‖ ^ 2 = ‖u - w₀‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.conj_re,
        Complex.add_im, Complex.conj_im, Complex.sub_re, Complex.sub_im, hu, zero_add, zero_sub]
      ring
    have hne : ‖u - w₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := congrArg Complex.re h; rw [hu] at this; linarith)
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, div_self hne]
  have hw₀_pos : 0 < ‖w₀‖ := lt_of_lt_of_le hw₀ (Complex.re_le_norm w₀)
  have hbd' : ∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with hre0 | hzpos
    · have hzne : z ≠ w₀ := fun h ↦ by
        have := congrArg Complex.re h; rw [← hre0] at this; linarith
      rw [hform z hzne, norm_mul, him z hre0.symm, one_mul]; exact hbd z hz
    · have htend : Tendsto (fun R : ℝ ↦ (R + ‖w₀‖) / (R - ‖w₀‖) * M) atTop (𝓝 M) := by
        have h1 : Tendsto (fun R : ℝ ↦ (1 + ‖w₀‖ / R) / (1 - ‖w₀‖ / R)) atTop
            (𝓝 ((1 + 0) / (1 - 0))) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        rw [add_zero, sub_zero, div_one] at h1
        simpa [one_mul] using (h1.congr' (by
          filter_upwards [eventually_gt_atTop (max ‖w₀‖ 1)] with R hR
          have hRw : ‖w₀‖ < R := (le_max_left ‖w₀‖ 1).trans_lt hR
          field_simp [(hw₀_pos.trans hRw).ne', (sub_pos.mpr hRw).ne'])).mul tendsto_const_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_gt_atTop (max ‖z‖ ‖w₀‖)] with R hR
      have hRz : ‖z‖ < R := (le_max_left _ _).trans_lt hR
      have hRw : ‖w₀‖ < R := (le_max_right _ _).trans_lt hR
      let U : Set ℂ := {u : ℂ | 0 < u.re ∧ ‖u‖ < R}
      have hU_open : IsOpen U := hopen.inter (isOpen_lt continuous_norm continuous_const)
      have hU_bdd : Bornology.IsBounded U := (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
        fun u hu ↦ by simpa [Metric.mem_ball, dist_zero_right] using hu.2
      have hU_re : closure U ⊆ {u : ℂ | 0 ≤ u.re} :=
        closure_minimal (fun u hu ↦ hu.1.le) (isClosed_le continuous_const Complex.continuous_re)
      have hU_norm : closure U ⊆ {u : ℂ | ‖u‖ ≤ R} :=
        closure_minimal (fun u hu ↦ hu.2.le) (isClosed_le continuous_norm continuous_const)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
        ⟨hdiff'.mono fun u hu ↦ hu.1, hcont'.mono hU_re⟩ (fun u hu ↦ ?_)
        (subset_closure ⟨hzpos, hRz⟩)
      have hu_re : 0 ≤ u.re := hU_re hu.1; have hu_norm : ‖u‖ ≤ R := hU_norm hu.1
      have hu_notU : u ∉ U := by have h := hu.2; rwa [hU_open.interior_eq] at h
      by_cases hre0 : u.re = 0
      · have hune : u ≠ w₀ := fun h ↦ by
          have := congrArg Complex.re h; rw [hre0] at this; linarith
        rw [hform u hune, norm_mul, him u hre0, one_mul]
        exact (hbd u hu_re).trans (le_mul_of_one_le_left hM
          (by rw [one_le_div (sub_pos.mpr hRw)]; linarith))
      · have huR : ‖u‖ = R := by
          by_contra hneR
          exact hu_notU ⟨lt_of_le_of_ne hu_re (Ne.symm hre0), lt_of_le_of_ne hu_norm hneR⟩
        have hune : u ≠ w₀ := fun h ↦ by rw [h] at huR; linarith
        rw [hform u hune, norm_mul, norm_div]
        have hnum : ‖u + starRingEnd ℂ w₀‖ ≤ R + ‖w₀‖ :=
          (norm_add_le _ _).trans_eq (by rw [huR, Complex.norm_conj])
        have hden : R - ‖w₀‖ ≤ ‖u - w₀‖ := by
          have := norm_sub_norm_le u w₀; rwa [huR] at this
        exact mul_le_mul (div_le_div₀ (by linarith) hnum (sub_pos.mpr hRw) hden)
          (hbd u hu_re) (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.mpr hRw).le)
  exact ⟨hdiff', hcont', hbd', hform⟩

private lemma norm_le_mul_prod_blaschke_complex {G : ℂ → ℂ} {M : ℝ}
    {w : ℕ → ℂ} (hM : 0 ≤ M) (hinj : Function.Injective w) (hpos : ∀ k, 0 < (w k).re)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (w k) = 0) (N : ℕ) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {z : ℂ | 0 < z.re} ∧ ContinuousOn H {z : ℂ | 0 ≤ z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖H z‖ ≤ M) ∧ (∀ k, N ≤ k → H (w k) = 0) ∧
      (∀ x : ℝ, 0 < x →
        ‖G (x : ℂ)‖ =
          (∏ k ∈ Finset.range N, ‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖) *
            ‖H (x : ℂ)‖) := by
  induction N with
  | zero => exact ⟨G, hdiff, hcont, hbd, fun k _ ↦ hzero k, fun _ _ ↦ by simp⟩
  | succ N ih =>
    obtain ⟨H, hHd, hHc, hHb, hHz, hHp⟩ := ih
    obtain ⟨hd', hc', hb', hf⟩ :=
      norm_mul_dslope_le_of_rightHalfPlane_complex hM (hpos N) hHd hHc hHb (hHz N le_rfl)
    refine ⟨fun z ↦ (z + starRingEnd ℂ (w N)) * dslope H (w N) z, hd', hc', hb',
      fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hf _ (hinj.ne (by omega)), hHz k (Nat.le_of_succ_le hk), mul_zero]
    · rw [hHp x hx, Finset.prod_range_succ, mul_assoc]; congr 1
      by_cases hxN : (x : ℂ) = w N
      · rw [hxN, sub_self, norm_zero, zero_div, zero_mul, hHz N le_rfl, norm_zero]
      · have hsum_re : 0 < ((x : ℂ) + starRingEnd ℂ (w N)).re := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re]; linarith [hpos N]
        have hsum_ne : ‖(x : ℂ) + starRingEnd ℂ (w N)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr fun h0 ↦ by rw [h0] at hsum_re; simp at hsum_re
        rw [hf (x : ℂ) hxN, norm_mul, norm_div]
        field_simp [hsum_ne, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxN)]

private lemma eq_zero_of_rightHalfPlane_sectorial {G : ℂ → ℂ} {M δ : ℝ}
    {w : ℕ → ℂ} (hM : 0 ≤ M) (hδ : 0 < δ) (hinj : Function.Injective w)
    (hnorm1 : ∀ k, 1 ≤ ‖w k‖) (hsec : ∀ k, δ * ‖w k‖ ≤ (w k).re)
    (hdiv : ¬ Summable (fun k : ℕ ↦ (‖w k‖)⁻¹))
    (hdiff : Differentiable ℂ G) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (w k) = 0) : G = 0 := by
  have hpos (k : ℕ) : 0 < (w k).re :=
    lt_of_lt_of_le (mul_pos hδ (zero_lt_one.trans_le (hnorm1 k))) (hsec k)
  have hx_zero : ∀ x : ℝ, 0 < x → G (x : ℂ) = 0 := fun x hx ↦ by
    let cx : ℝ := 4 * x * δ / (x + 1) ^ 2; have hcx : 0 < cx := by dsimp [cx]; positivity
    have hfac (k : ℕ) :
        (‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖) ^ 2 ≤
          Real.exp (-cx * (‖w k‖)⁻¹) := by
      have hden_pos : 0 < ‖(x : ℂ) + starRingEnd ℂ (w k)‖ := lt_of_lt_of_le
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re]; linarith [hpos k])
        (Complex.re_le_norm _)
      have hdiff_sq : ‖(x : ℂ) + starRingEnd ℂ (w k)‖ ^ 2 - ‖(x : ℂ) - w k‖ ^ 2 =
          4 * x * (w k).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
          Complex.conj_re, Complex.add_im, Complex.ofReal_im, Complex.conj_im, Complex.sub_re,
          Complex.sub_im]; ring
      have h1 : (‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖) ^ 2 =
          1 - 4 * x * (w k).re / ‖(x : ℂ) + starRingEnd ℂ (w k)‖ ^ 2 := by
        rw [div_pow]; field_simp [hden_pos.ne']; linarith
      have hden_ub : ‖(x : ℂ) + starRingEnd ℂ (w k)‖ ≤ (x + 1) * ‖w k‖ := by
        calc ‖(x : ℂ) + starRingEnd ℂ (w k)‖
            ≤ ‖(x : ℂ)‖ + ‖starRingEnd ℂ (w k)‖ := norm_add_le _ _
          _ = x + ‖w k‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_conj]
          _ ≤ x * ‖w k‖ + ‖w k‖ := by nlinarith [hnorm1 k]
          _ = (x + 1) * ‖w k‖ := by ring
      have hden_sq_ub : ‖(x : ℂ) + starRingEnd ℂ (w k)‖ ^ 2 ≤ (x + 1) ^ 2 * ‖w k‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hden_ub 2).trans_eq (by ring)
      have h2 : cx * (‖w k‖)⁻¹ ≤ 4 * x * (w k).re / ‖(x : ℂ) + starRingEnd ℂ (w k)‖ ^ 2 := by
        have hw_pos : 0 < ‖w k‖ := zero_lt_one.trans_le (hnorm1 k)
        have hδw_nn : 0 ≤ 4 * x * (δ * ‖w k‖) :=
          mul_nonneg (by positivity) (mul_nonneg hδ.le (norm_nonneg _))
        have hnum_le : 4 * x * (δ * ‖w k‖) ≤ 4 * x * (w k).re :=
          mul_le_mul_of_nonneg_left (hsec k) (by positivity)
        have heq_lhs : cx * (‖w k‖)⁻¹ = 4 * x * (δ * ‖w k‖) / ((x + 1) ^ 2 * ‖w k‖ ^ 2) := by
          dsimp [cx]; field_simp [hw_pos.ne']
        rw [heq_lhs]
        exact div_le_div₀ (hδw_nn.trans hnum_le) hnum_le (sq_pos_of_pos hden_pos) hden_sq_ub
      rw [h1]; linarith [Real.add_one_le_exp (-cx * (‖w k‖)⁻¹)]
    have hsq_le (N : ℕ) : ‖G (x : ℂ)‖ ^ 2 ≤
        M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, (‖w k‖)⁻¹) := by
      obtain ⟨H, _, _, hHb, _, hHp⟩ := norm_le_mul_prod_blaschke_complex hM hinj hpos
        hdiff.differentiableOn hdiff.continuous.continuousOn hbd hzero N
      have hbdN : ‖G (x : ℂ)‖ ≤
          M * ∏ k ∈ Finset.range N, ‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖ := by
        rw [hHp x hx, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hHb (x : ℂ) (by simpa using hx.le))
          (Finset.prod_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ‖G (x : ℂ)‖ ^ 2
          ≤ (M * ∏ k ∈ Finset.range N,
              ‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hbdN 2
        _ = M ^ 2 * ∏ k ∈ Finset.range N,
              (‖(x : ℂ) - w k‖ / ‖(x : ℂ) + starRingEnd ℂ (w k)‖) ^ 2 := by
            rw [mul_pow, Finset.prod_pow]
        _ ≤ M ^ 2 * ∏ k ∈ Finset.range N, Real.exp (-cx * (‖w k‖)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ hfac k) (sq_nonneg M)
        _ = M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, (‖w k‖)⁻¹) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
    have htend : Tendsto (fun N : ℕ ↦
        M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, (‖w k‖)⁻¹)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hcx
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg
          fun k ↦ inv_nonneg.mpr (norm_nonneg _)).mp hdiv))).const_mul (M ^ 2)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hsq_le)) (sq_nonneg _)))
  have htend_zero : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      exact_mod_cast Nat.succ_ne_zero k
  have hana : AnalyticOnNhd ℂ G univ := hdiff.differentiableOn.analyticOnNhd isOpen_univ
  ext z
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
    (htend_zero.frequently (Frequently.of_forall fun k ↦ hx_zero _ (by positivity))) (mem_univ z)

private lemma eq_zero_of_sectorial_half_subset {F₀ : ℂ → ℂ} {M δ' : ℝ} {a_wt : ℂ}
    {v : ℕ → ℂ} (hM : 0 ≤ M) (hδ' : 0 < δ') (hinj : Function.Injective v)
    (hnorm1 : ∀ m, 1 ≤ ‖v m‖)
    (hdiv_pos : ¬ Summable (fun m : ℕ ↦ if δ' * ‖v m‖ ≤ (v m).re then (‖v m‖)⁻¹ else 0))
    (hF₀_diff : Differentiable ℂ F₀) (hF₀_zero : ∀ m, F₀ (v m) = 0)
    (hbd_right : ∀ z : ℂ, 0 ≤ z.re → ‖Complex.exp (a_wt * z) * F₀ z‖ ≤ M) :
    F₀ = 0 := by
  classical
  let P : ℕ → Prop := fun m ↦ δ' * ‖v m‖ ≤ (v m).re
  have hP_inf : (Set.ofPred P).Infinite := fun hfin ↦ hdiv_pos
    (summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm ↦
      ite_eq_right_iff.mpr fun hp ↦ absurd (hfin.mem_toFinset.mpr hp) hm)
  let idx : ℕ → ℕ := Nat.nth P
  have hidx_inj : Function.Injective idx := Nat.nth_injective hP_inf
  have hidx_mem (k : ℕ) : P (idx k) := Nat.nth_mem_of_infinite hP_inf k
  have hdiv_sub : ¬ Summable (fun k : ℕ ↦ (‖v (idx k)‖)⁻¹) := fun hsum_sub ↦ hdiv_pos <|
    (hidx_inj.summable_iff (f := fun m : ℕ ↦ if P m then (‖v m‖)⁻¹ else 0) fun m hm ↦
      ite_eq_right_iff.mpr fun hp ↦
        absurd ((Nat.range_nth_of_infinite hP_inf).symm ▸ hp) hm).mp
      (hsum_sub.congr fun k ↦ by simp [Function.comp_apply, hidx_mem k])
  let G : ℂ → ℂ := fun z ↦ Complex.exp (a_wt * z) * F₀ z
  have hG_zero : G = 0 := eq_zero_of_rightHalfPlane_sectorial hM hδ'
    (hinj.comp hidx_inj) (fun k ↦ hnorm1 (idx k)) (fun k ↦ hidx_mem k) hdiv_sub
    (by dsimp [G]; fun_prop) hbd_right (fun k ↦ by dsimp [G]; rw [hF₀_zero (idx k), mul_zero])
  ext z
  exact (mul_eq_zero.mp (congr_fun hG_zero z)).resolve_left (Complex.exp_ne_zero _)

private lemma strongDual_eq_zero_of_eval_expMode_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a b : ℝ) (Λ : StrongDual ℂ (Lp ℂ p (volume.restrict (Icc a b))))
    (hF₀ : (fun z : ℂ ↦ Λ (expModeLp p a b z)) = 0) : Λ = 0 := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let hpoly_cont (P : ℝ[X]) : Continuous fun t : ℝ ↦ ((P.eval t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp P.continuous
  let polyLp (P : ℝ[X]) : Lp ℂ p μ :=
    (memLp_of_continuous_restrict_Icc (hpoly_cont P) p a b).toLp (fun t : ℝ ↦ ((P.eval t : ℝ) : ℂ))
  have hΛ_mono (k : ℕ) : Λ (monomialMulExpLp p a b k 0) = 0 := by
    rw [← iteratedDeriv_dual_expModeLp a b Λ k 0, hF₀]; simp
  have hΛ_realPoly (P : ℝ[X]) : Λ (polyLp P) = 0 := by
    have hsum : polyLp P = ∑ i ∈ P.support, (P.coeff i : ℂ) • monomialMulExpLp p a b i 0 := by
      ext1
      have hcoe_sum : (⇑(∑ i ∈ P.support, (P.coeff i : ℂ) • monomialMulExpLp p a b i 0) :
          ℝ → ℂ) =ᵐ[μ] fun t : ℝ ↦ ∑ i ∈ P.support, (P.coeff i : ℂ) * (t : ℂ) ^ i := by
        have hind : ∀ s : Finset ℕ,
            (⇑(∑ i ∈ s, (P.coeff i : ℂ) • monomialMulExpLp p a b i 0) : ℝ → ℂ) =ᵐ[μ]
              fun t : ℝ ↦ ∑ i ∈ s, (P.coeff i : ℂ) * (t : ℂ) ^ i := by
          intro s; refine Finset.induction_on s ?_ ?_
          · filter_upwards [Lp.coeFn_zero ℂ p μ] with t ht; simpa using ht
          · intro i s his ih; rw [Finset.sum_insert his]
            filter_upwards [Lp.coeFn_add ((P.coeff i : ℂ) • monomialMulExpLp p a b i 0)
                (∑ j ∈ s, (P.coeff j : ℂ) • monomialMulExpLp p a b j 0),
              Lp.coeFn_smul (P.coeff i : ℂ) (monomialMulExpLp p a b i 0),
              coeFn_monomialMulExpLp p a b i 0, ih] with t hadd hsm hmono hs_eq
            change ((P.coeff i : ℂ) • monomialMulExpLp p a b i 0 +
              ∑ j ∈ s, (P.coeff j : ℂ) • monomialMulExpLp p a b j 0) t = _
            rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hmono, hs_eq,
              Finset.sum_insert his]; simp
        exact hind P.support
      filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_restrict_Icc (hpoly_cont P) p a b),
        hcoe_sum] with t h1 h2
      change ((memLp_of_continuous_restrict_Icc (hpoly_cont P) p a b).toLp _) t = _
      rw [h1, h2, P.eval_eq_sum, Polynomial.sum_def]; push_cast; rfl
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hΛ_mono i, smul_zero]
  have hΛ_bcf (f : ℝ →ᵇ ℂ) : Λ (BoundedContinuousFunction.toLp p μ ℂ f) = 0 := by
    by_contra hne0
    let ε₀ : ℝ := ‖Λ (BoundedContinuousFunction.toLp p μ ℂ f)‖
    have hε₀ : 0 < ε₀ := norm_pos_iff.mpr hne0
    let Cμ : ℝ := ‖Λ‖ * ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹) + 1
    have hCμ : 0 < Cμ := by dsimp [Cμ]; positivity
    let δ_approx : ℝ := ε₀ / (4 * Cμ)
    have hδ_approx : 0 < δ_approx := by dsimp [δ_approx]; positivity
    obtain ⟨Pre, hPre⟩ := exists_polynomial_near_continuousMap a b
      ⟨fun t ↦ (f t).re, (Complex.continuous_re.comp f.continuous).comp continuous_subtype_val⟩
      δ_approx hδ_approx
    obtain ⟨Pim, hPim⟩ := exists_polynomial_near_continuousMap a b
      ⟨fun t ↦ (f t).im, (Complex.continuous_im.comp f.continuous).comp continuous_subtype_val⟩
      δ_approx hδ_approx
    let g_poly : Lp ℂ p μ := polyLp Pre + Complex.I • polyLp Pim
    have hΛ_g : Λ g_poly = 0 := by
      dsimp [g_poly]; rw [map_add, map_smul, hΛ_realPoly Pre, hΛ_realPoly Pim, smul_zero, add_zero]
    have hdiff_lp : ‖g_poly - BoundedContinuousFunction.toLp p μ ℂ f‖ ≤
        (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * (2 * δ_approx) := by
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [Lp.coeFn_sub g_poly (BoundedContinuousFunction.toLp p μ ℂ f),
        Lp.coeFn_add (polyLp Pre) (Complex.I • polyLp Pim),
        MemLp.coeFn_toLp (memLp_of_continuous_restrict_Icc (hpoly_cont Pre) p a b),
        Lp.coeFn_smul Complex.I (polyLp Pim),
        MemLp.coeFn_toLp (memLp_of_continuous_restrict_Icc (hpoly_cont Pim) p a b),
        BoundedContinuousFunction.coeFn_toLp p μ ℂ f,
        ae_restrict_mem measurableSet_Icc] with t hsub hadd hre him_sm him hbcf ht
      change ‖(g_poly - BoundedContinuousFunction.toLp p μ ℂ f) t‖ ≤ 2 * δ_approx
      rw [hsub, Pi.sub_apply]
      change ‖(polyLp Pre + Complex.I • polyLp Pim) t - _‖ ≤ _
      rw [hadd, Pi.add_apply]
      change ‖(polyLp Pre) t + (Complex.I • polyLp Pim) t - _‖ ≤ _
      rw [him_sm, Pi.smul_apply, smul_eq_mul]
      change ‖((memLp_of_continuous_restrict_Icc (hpoly_cont Pre) p a b).toLp _) t +
        Complex.I * ((memLp_of_continuous_restrict_Icc (hpoly_cont Pim) p a b).toLp _) t - _‖ ≤ _
      rw [hre, him, hbcf]
      have hre_lt : |Pre.eval t - (f t).re| < δ_approx :=
        (ContinuousMap.norm_lt_iff _ hδ_approx).mp hPre ⟨t, ht⟩
      have him_lt : |Pim.eval t - (f t).im| < δ_approx :=
        (ContinuousMap.norm_lt_iff _ hδ_approx).mp hPim ⟨t, ht⟩
      have hdecomp : ((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ) - f t =
          ((Pre.eval t - (f t).re : ℝ) : ℂ) + Complex.I * ((Pim.eval t - (f t).im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc ‖((Pre.eval t - (f t).re : ℝ) : ℂ) + Complex.I * ((Pim.eval t - (f t).im : ℝ) : ℂ)‖
          ≤ ‖((Pre.eval t - (f t).re : ℝ) : ℂ)‖ +
              ‖Complex.I * ((Pim.eval t - (f t).im : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |Pre.eval t - (f t).re| + |Pim.eval t - (f t).im| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * δ_approx := by linarith
    have hε_ub : ε₀ ≤ ε₀ / 2 := by
      have h1 : ε₀ = ‖Λ (g_poly - BoundedContinuousFunction.toLp p μ ℂ f)‖ := by
        rw [map_sub, hΛ_g, zero_sub, norm_neg]
      calc ε₀ = ‖Λ (g_poly - BoundedContinuousFunction.toLp p μ ℂ f)‖ := h1
        _ ≤ ‖Λ‖ * ‖g_poly - BoundedContinuousFunction.toLp p μ ℂ f‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * (2 * δ_approx)) :=
            mul_le_mul_of_nonneg_left hdiff_lp (norm_nonneg Λ)
        _ ≤ Cμ * (2 * δ_approx) := by dsimp [Cμ]; nlinarith [hδ_approx]
        _ = ε₀ / 2 := by dsimp [δ_approx]; field_simp [hCμ.ne']; ring
    linarith
  have : μ.WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact ContinuousLinearMap.ext fun g ↦
    closure_minimal (by rintro _ ⟨f, rfl⟩; exact hΛ_bcf f)
      (isClosed_eq Λ.continuous continuous_const)
      (BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ hp g)

/-- **Sufficiency in Zalik's exponential completeness theorem**: for $1 \le p < \infty$, $a < b$,
and any injective sequence $(c_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$ satisfying a sectorial
non-tangential condition $\delta \lVert c_n - c_0 \rVert \le |\mathrm{Re}(c_n - c_0)|$ for all
$n \ge N_0$ ($\delta > 0$, $c_0 \in \mathbb{C}$) and
$\sum_{c_n \ne 0} \lVert c_n \rVert^{-1} = \infty$, the complex linear span of
$\{t \mapsto \mathrm{e}^{c_n t} : n \in \mathbb{N}\}$ is dense in $L^p([a, b], \mathbb{C})$. -/
theorem topologicalClosure_span_expModeLp_eq_top_of_not_summable
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (_hab : a < b)
    {c : ℕ → ℂ} (hc : Function.Injective c) {c₀ : ℂ}
    (hsec : ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, δ * ‖c n - c₀‖ ≤ |(c n - c₀).re|)
    (hdiv : ¬ Summable (fun n : {n : ℕ // c n ≠ 0} ↦ (‖c n.1‖)⁻¹)) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      expModeLp p a b (c n))).topologicalClosure = ⊤ := by
  classical
  by_contra hne
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let W := Submodule.span ℂ (Set.range fun n : ℕ ↦ expModeLp p a b (c n))
  obtain ⟨Λ, hΛ_ne, hΛ_zero⟩ :=
    exists_strongDual_complex_annihilating_of_ne_top W.isClosed_topologicalClosure hne
  let F₀ : ℂ → ℂ := fun z ↦ Λ (expModeLp p a b z)
  have hF₀_diff : Differentiable ℂ F₀ := fun z ↦ by
    rw [show F₀ = fun w ↦ Λ (monomialMulExpLp p a b 0 w) from
      funext fun w ↦ by dsimp [F₀]; rw [monomialMulExpLp_zero]]
    exact (Λ.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_monomialMulExpLp a b 0 z)).differentiableAt
  have hF₀_cn (n : ℕ) : F₀ (c n) = 0 :=
    hΛ_zero _ (Submodule.le_topologicalClosure W (Submodule.subset_span ⟨n, rfl⟩))
  let M : ℝ := ‖Λ‖ * ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hbd_right (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp (-(b : ℂ) * z) * F₀ z‖ ≤ M := by
    rw [show Complex.exp (-(b : ℂ) * z) * F₀ z =
        Λ (Complex.exp (-(b : ℂ) * z) • expModeLp p a b z) by
      dsimp [F₀]; rw [map_smul, smul_eq_mul]]
    have hlp : ‖Complex.exp (-(b : ℂ) * z) • expModeLp p a b z‖ ≤
        (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * 1 := by
      refine Lp.norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [Lp.coeFn_smul (Complex.exp (-(b : ℂ) * z)) (expModeLp p a b z),
        coeFn_expModeLp p a b z, ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
      change ‖(Complex.exp (-(b : ℂ) * z) • expModeLp p a b z) t‖ ≤ 1
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, ← Complex.exp_add, Complex.norm_exp,
        Real.exp_le_one_iff]
      rw [show (-(b : ℂ) * z + z * (t : ℂ)).re = z.re * (t - b) by simp; ring]
      exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr ht.2)
    calc ‖Λ (Complex.exp (-(b : ℂ) * z) • expModeLp p a b z)‖
        ≤ ‖Λ‖ * ‖Complex.exp (-(b : ℂ) * z) • expModeLp p a b z‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left hlp (norm_nonneg Λ)
      _ = M := by dsimp [M]; ring
  have hbd_left (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp ((a : ℂ) * z) * F₀ (-z)‖ ≤ M := by
    rw [show Complex.exp ((a : ℂ) * z) * F₀ (-z) =
        Λ (Complex.exp ((a : ℂ) * z) • expModeLp p a b (-z)) by
      dsimp [F₀]; rw [map_smul, smul_eq_mul]]
    have hlp : ‖Complex.exp ((a : ℂ) * z) • expModeLp p a b (-z)‖ ≤
        (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * 1 := by
      refine Lp.norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [Lp.coeFn_smul (Complex.exp ((a : ℂ) * z)) (expModeLp p a b (-z)),
        coeFn_expModeLp p a b (-z), ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
      change ‖(Complex.exp ((a : ℂ) * z) • expModeLp p a b (-z)) t‖ ≤ 1
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, ← Complex.exp_add, Complex.norm_exp,
        Real.exp_le_one_iff]
      rw [show ((a : ℂ) * z + -z * (t : ℂ)).re = -z.re * (t - a) by simp; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (sub_nonneg.mpr ht.1)
    calc ‖Λ (Complex.exp ((a : ℂ) * z) • expModeLp p a b (-z))‖
        ≤ ‖Λ‖ * ‖Complex.exp ((a : ℂ) * z) • expModeLp p a b (-z)‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * ((measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left hlp (norm_nonneg Λ)
      _ = M := by dsimp [M]; ring
  have hF₀_eq_zero : F₀ = 0 := by
    by_cases htend : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop atTop
    · obtain ⟨δ, hδ_pos, N₀, hN₀⟩ := hsec
      let δ₁ : ℝ := min δ (1 / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (by norm_num)
      have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
      have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
      let δ' : ℝ := δ₁ / 2; have hδ'_pos : 0 < δ' := half_pos hδ₁_pos
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp htend) (max 1 (4 * ‖c₀‖ / δ₁)))
      let N₁ : ℕ := max N₀ N₂
      have htail_sec (m : ℕ) : 1 ≤ ‖c (m + N₁)‖ ∧ δ' * ‖c (m + N₁)‖ ≤ |(c (m + N₁)).re| := by
        have hmN₀ : N₀ ≤ m + N₁ := (le_max_left _ _).trans (Nat.le_add_left N₁ m)
        have hM₀_le := hN₂ (m + N₁) ((le_max_right _ _).trans (Nat.le_add_left N₁ m))
        have h1 : 1 ≤ ‖c (m + N₁)‖ := (le_max_left _ _).trans hM₀_le
        have h4 : 4 * ‖c₀‖ ≤ δ₁ * ‖c (m + N₁)‖ := by
          have := (div_le_iff₀ hδ₁_pos).mp ((le_max_right _ _).trans hM₀_le); linarith
        have hsub_nn : 0 ≤ ‖c (m + N₁)‖ - ‖c₀‖ := by
          have : 4 * ‖c₀‖ ≤ (1 / 2) * ‖c (m + N₁)‖ := by nlinarith [norm_nonneg (c (m + N₁))]
          linarith [norm_nonneg c₀]
        have hsec_m : δ₁ * (‖c (m + N₁)‖ - ‖c₀‖) ≤ |(c (m + N₁) - c₀).re| :=
          (mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) hδ₁_pos.le).trans
            ((mul_le_mul_of_nonneg_right hδ₁_le_δ (norm_nonneg _)).trans (hN₀ (m + N₁) hmN₀))
        have habs_sub : |(c (m + N₁) - c₀).re| ≤ |(c (m + N₁)).re| + ‖c₀‖ := by
          rw [Complex.sub_re]
          calc |(c (m + N₁)).re - c₀.re| ≤ |(c (m + N₁)).re| + |c₀.re| := abs_sub _ _
            _ ≤ |(c (m + N₁)).re| + ‖c₀‖ := by linarith [Complex.abs_re_le_norm c₀]
        refine ⟨h1, ?_⟩; dsimp [δ']; nlinarith [norm_nonneg c₀]
      have hdiv_shift : ¬ Summable (fun m : ℕ ↦ (‖c (m + N₁)‖)⁻¹) := fun hs ↦
        hdiv (summable_subtype_inv_norm_iff.mpr ((summable_nat_add_iff N₁).mp hs))
      let v : ℕ → ℂ := fun m ↦ c (m + N₁)
      have hv_inj : Function.Injective v := fun i j hij ↦ by have := hc hij; omega
      let u_pos : ℕ → ℝ := fun m ↦ if δ' * ‖v m‖ ≤ (v m).re then (‖v m‖)⁻¹ else 0
      let u_neg : ℕ → ℝ := fun m ↦ if δ' * ‖v m‖ ≤ -(v m).re then (‖v m‖)⁻¹ else 0
      have hnot_both : ¬ Summable u_pos ∨ ¬ Summable u_neg := by
        by_contra! hboth; apply hdiv_shift
        refine Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
          (fun m ↦ ?_) (hboth.1.add hboth.2)
        have hsec_abs : δ' * ‖v m‖ ≤ |(v m).re| := (htail_sec m).2
        rcases le_total 0 (v m).re with hre | hre
        · rw [abs_of_nonneg hre] at hsec_abs
          have hun : 0 ≤ u_neg m := by dsimp [u_neg]; split_ifs <;> positivity
          have hup : u_pos m = (‖v m‖)⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd hsec_abs h
          linarith
        · rw [abs_of_nonpos hre] at hsec_abs
          have hup : 0 ≤ u_pos m := by dsimp [u_pos]; split_ifs <;> positivity
          have hun : u_neg m = (‖v m‖)⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd hsec_abs h
          linarith
      rcases hnot_both with hdiv_pos | hdiv_neg
      · exact eq_zero_of_sectorial_half_subset (a_wt := -(b : ℂ)) hM_nn hδ'_pos hv_inj
          (fun m ↦ (htail_sec m).1) hdiv_pos hF₀_diff (fun m ↦ hF₀_cn (m + N₁))
          (by simpa using hbd_right)
      · let F₀_neg : ℂ → ℂ := fun z ↦ F₀ (-z)
        have hneg : F₀_neg = 0 := eq_zero_of_sectorial_half_subset (a_wt := (a : ℂ))
          (v := fun m ↦ -v m) hM_nn hδ'_pos (neg_injective.comp hv_inj)
          (fun m ↦ by simpa using (htail_sec m).1) (by simpa [u_neg] using hdiv_neg)
          (hF₀_diff.comp differentiable_neg)
          (fun m ↦ by dsimp [F₀_neg]; rw [neg_neg]; exact hF₀_cn (m + N₁))
          (by simpa [F₀_neg] using hbd_left)
        ext z; simpa [F₀_neg] using congr_fun hneg (-z)
    · rw [tendsto_atTop_atTop] at htend; push Not at htend; obtain ⟨B, hB⟩ := htend
      let R_ball : ℝ := max B 0; let Q : ℕ → Prop := fun n ↦ ‖c n‖ ≤ R_ball
      have hQ_inf : (Set.ofPred Q).Infinite := by
        rw [Set.infinite_iff_exists_gt]; intro N; obtain ⟨n, hnN, hlt⟩ := hB (N + 1)
        exact ⟨n, show Q n from (lt_of_lt_of_le hlt (le_max_left _ _)).le, by omega⟩
      let u : ℕ → ℂ := fun k ↦ c (Nat.nth Q k)
      have hu_inj : Function.Injective u := hc.comp (Nat.nth_injective hQ_inf)
      obtain ⟨z_star, _, φ_sub, hφ_mono, hφ_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) R_ball).tendsto_subseq fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.nth_mem_of_infinite hQ_inf k
      have hev_ne : ∀ᶠ k in atTop, (u ∘ φ_sub) k ≠ z_star := by
        by_cases hex : ∃ k₀, (u ∘ φ_sub) k₀ = z_star
        · obtain ⟨k₀, hk₀⟩ := hex
          filter_upwards [eventually_gt_atTop k₀] with k hk h_eq
          exact hk.ne' ((hu_inj.comp hφ_mono.injective) (h_eq.trans hk₀.symm))
        · push Not at hex; exact Eventually.of_forall hex
      have hfreq : ∃ᶠ z in 𝓝[≠] z_star, F₀ z = 0 :=
        (tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, hev_ne⟩).frequently
          (Frequently.of_forall fun k ↦ hF₀_cn _)
      have hana : AnalyticOnNhd ℂ F₀ univ := hF₀_diff.differentiableOn.analyticOnNhd isOpen_univ
      ext z; exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ z_star) hfreq (mem_univ z)
  exact hΛ_ne (strongDual_eq_zero_of_eval_expMode_zero hp a b Λ hF₀_eq_zero)

/-! ### Section 3: Full Equivalence and Witnesses -/

/-- **Zalik's complex exponential completeness theorem**: for $1 \le p < \infty$, $a < b$, and
any injective sequence $(c_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$ satisfying
$\delta \lVert c_n - c_0 \rVert \le |\mathrm{Re}(c_n - c_0)|$ for all $n \ge N_0$
($\delta > 0$, $c_0 \in \mathbb{C}$), the complex linear span of
$\{t \mapsto \mathrm{e}^{c_n t} : n \in \mathbb{N}\}$ is dense in $L^p([a, b], \mathbb{C})$
if and only if $\sum_{c_n \ne 0} \lVert c_n \rVert^{-1}$ diverges. -/
theorem topologicalClosure_span_expModeLp_eq_top_iff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (hab : a < b)
    {c : ℕ → ℂ} (hc : Function.Injective c) {c₀ : ℂ}
    (hsec : ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, δ * ‖c n - c₀‖ ≤ |(c n - c₀).re|) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      expModeLp p a b (c n))).topologicalClosure = ⊤ ↔
    ¬ Summable (fun n : {n : ℕ // c n ≠ 0} ↦ (‖c n.1‖)⁻¹) :=
  ⟨fun htop hsum ↦ topologicalClosure_span_expModeLp_ne_top_of_summable hab hsum htop,
   topologicalClosure_span_expModeLp_eq_top_of_not_summable hp hab hc hsec⟩

/-- **Zalik's shifted-Gaussian completeness theorem** (*Trans. Amer. Math. Soc.* **243** (1978),
Theorem 4): for $1 \le p < \infty$, $a < b$, $r > 0$, and any injective sequence
$(c_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$ satisfying the sectorial condition
$\delta \lVert c_n - 1/2 \rVert \le |\mathrm{Re}(c_n - 1/2)|$ for all $n \ge N_0$ ($\delta > 0$),
the complex linear span of $\{t \mapsto \mathrm{e}^{-r^2 (t - c_n)^2} : n \in \mathbb{N}\}$ is
dense in $L^p([a, b], \mathbb{C})$ if and only if
$\sum_{c_n \ne 0} \lVert c_n \rVert^{-1}$ diverges. -/
theorem topologicalClosure_span_gaussianShiftLp_eq_top_iff
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (hab : a < b)
    {r : ℝ} (hr : 0 < r) {c : ℕ → ℂ} (hc : Function.Injective c)
    (hsec : ∃ δ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, δ * ‖c n - 1 / 2‖ ≤ |(c n - 1 / 2).re|) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      gaussianShiftLp p a b r (c n))).topologicalClosure = ⊤ ↔
    ¬ Summable (fun n : {n : ℕ // c n ≠ 0} ↦ (‖c n.1‖)⁻¹) := by
  rw [topologicalClosure_span_gaussianShiftLp_eq_top_iff_expModeLp]
  have h2r_pos : 0 < 2 * r ^ 2 := by positivity
  have h2r_ne : (2 * (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h2r_pos.ne'
  have hc' : Function.Injective (fun n : ℕ ↦ 2 * (r : ℂ) ^ 2 * c n) :=
    fun i j hij ↦ hc (mul_left_cancel₀ h2r_ne hij)
  obtain ⟨δ, hδ_pos, N₀, hN₀⟩ := hsec
  have hsec' : ∃ δ' > 0, ∃ N₀' : ℕ, ∀ n ≥ N₀',
      δ' * ‖2 * (r : ℂ) ^ 2 * c n - (r : ℂ) ^ 2‖ ≤
        |(2 * (r : ℂ) ^ 2 * c n - (r : ℂ) ^ 2).re| := by
    refine ⟨δ, hδ_pos, N₀, fun n hn ↦ ?_⟩
    have hfactor : 2 * (r : ℂ) ^ 2 * c n - (r : ℂ) ^ 2 =
        ((2 * r ^ 2 : ℝ) : ℂ) * (c n - 1 / 2) := by push_cast; ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2r_pos.le,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul,
      abs_of_pos h2r_pos]
    calc δ * (2 * r ^ 2 * ‖c n - 1 / 2‖) = 2 * r ^ 2 * (δ * ‖c n - 1 / 2‖) := by ring
      _ ≤ 2 * r ^ 2 * |(c n - 1 / 2).re| := mul_le_mul_of_nonneg_left (hN₀ n hn) h2r_pos.le
  rw [topologicalClosure_span_expModeLp_eq_top_iff hp hab hc' hsec']
  refine not_congr ?_
  rw [summable_subtype_inv_norm_iff, summable_subtype_inv_norm_iff]
  have heq : (fun n : ℕ ↦ (‖2 * (r : ℂ) ^ 2 * c n‖)⁻¹) =
      fun n : ℕ ↦ (2 * r ^ 2)⁻¹ * (‖c n‖)⁻¹ := by
    ext n
    have hnorm : ‖2 * (r : ℂ) ^ 2‖ = 2 * r ^ 2 := by
      have : 2 * (r : ℂ) ^ 2 = ((2 * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg h2r_pos.le]
    rw [norm_mul, hnorm, mul_inv]
  rw [heq]
  exact ⟨fun hs ↦ (hs.mul_left (2 * r ^ 2)).congr fun n ↦ by field_simp [h2r_pos.ne'],
    fun hs ↦ hs.mul_left (2 * r ^ 2)⁻¹⟩

/-- **Positive witness for Zalik's theorem**: integer-shifted Gaussians
$t \mapsto \mathrm{e}^{-r^2 (t - n)^2}$ ($n \in \mathbb{N}$) span a dense subspace of
$L^p([a, b], \mathbb{C})$ for all $1 \le p < \infty$, $a < b$, and $r > 0$. -/
theorem topologicalClosure_span_gaussianShiftLp_natCast_eq_top
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (hab : a < b)
    {r : ℝ} (hr : 0 < r) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      gaussianShiftLp p a b r (n : ℂ))).topologicalClosure = ⊤ := by
  rw [topologicalClosure_span_gaussianShiftLp_eq_top_iff hp hab hr Nat.cast_injective
    ⟨1, zero_lt_one, 0, fun n _ ↦ by
      have hreal : (n : ℂ) - 1 / 2 = (((n : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, one_mul]⟩,
    summable_subtype_inv_norm_iff]
  rw [show (fun n : ℕ ↦ (‖(n : ℂ)‖)⁻¹) = fun n : ℕ ↦ ((n : ℝ))⁻¹ from funext fun n ↦ by simp]
  exact Real.not_summable_natCast_inv

/-- **Negative witness for Zalik's theorem**: quadratically-shifted Gaussians
$t \mapsto \mathrm{e}^{-r^2 (t - (n + 1)^2)^2}$ ($n \in \mathbb{N}$) fail to span a dense
subspace of $L^p([a, b], \mathbb{C})$ for all $1 \le p < \infty$, $a < b$, and $r > 0$. -/
theorem topologicalClosure_span_gaussianShiftLp_succ_sq_ne_top
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℝ} (hab : a < b)
    {r : ℝ} (hr : 0 < r) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      gaussianShiftLp p a b r (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ))).topologicalClosure ≠ ⊤ := by
  have hinj : Function.Injective (fun n : ℕ ↦ (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ)) := fun i j hij ↦ by
    have hnat : (i + 1) ^ 2 = (j + 1) ^ 2 := Nat.cast_injective hij; nlinarith
  rw [Ne, topologicalClosure_span_gaussianShiftLp_eq_top_iff hp hab hr hinj
    ⟨1, zero_lt_one, 0, fun n _ ↦ by
      have hreal : (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) - 1 / 2 =
          (((((n + 1 : ℕ) ^ 2 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, one_mul]⟩, not_not,
    summable_subtype_inv_norm_iff]
  rw [show (fun n : ℕ ↦ (‖(((n + 1 : ℕ) ^ 2 : ℕ) : ℂ)‖)⁻¹) =
      fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ from
    funext fun n ↦ by rw [Complex.norm_natCast]; push_cast; rfl]
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)

end MeasureTheory
