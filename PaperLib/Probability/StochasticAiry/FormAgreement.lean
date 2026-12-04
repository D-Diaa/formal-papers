module

public import PaperLib.Probability.StochasticAiry.BilinearForm
public import PaperLib.Probability.StochasticAiry.WhiteNoise

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Agreement Between Pathwise Stochastic Airy Bilinear Form and White Noise Quadratic Form

Connects the pathwise integration-by-parts bilinear form `saoBilinearForm β w W ω` with the
dyadic Wiener–Itô scaled white noise quadratic form `saoQuadraticForm w (saoWhiteNoise β W)` on
the smooth compactly supported core `saoFormCore w`: for every standard real Brownian motion `W`,
`saoBilinearForm β w W ω (saoEmbedCore w φ hφ) (saoEmbedCore w φ hφ) = saoQuadraticForm w
(saoWhiteNoise β W) φ ω` almost surely.

## Main declarations

* `ProbabilityTheory.ae_saoBilinearForm_saoEmbedCore_eq_saoQuadraticForm`: almost-sure agreement
  between the pathwise bilinear form `saoBilinearForm β w W ω` and
  `saoQuadraticForm w (saoWhiteNoise β W) φ ω` on `saoFormCore w`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped InnerProductSpace NNReal

namespace ProbabilityTheory

private lemma exists_nat_supp_bound {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) - 1 < x → φ x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Nat.floor (max R 0) + 2, fun x hx ↦ ?_⟩
  have hx_gt : max R 0 < x := by
    have hfl := Nat.lt_floor_add_one (max R 0)
    have hc : ((Nat.floor (max R 0) + 2 : ℕ) : ℝ) - 1 = (Nat.floor (max R 0) : ℝ) + 1 := by
      push_cast; ring
    linarith
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hcb := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
  linarith [le_abs_self x, le_max_left R 0]

private lemma tendsto_saoDyadicWienerSum_neg_integral {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : MemLp (fun x ↦ (φ x) ^ 2) 2 saoHalfLineMeasure)
    {M M₀ : ℕ} (hM₀ : M + 1 ≤ 2 ^ M₀)
    (hsupp : ∀ x : ℝ, (M : ℝ) - 1 < x → φ x = 0)
    (m : ℕ → ℕ) (hm : ∀ k, k + M₀ ≤ m k) :
    Tendsto (fun k ↦ saoDyadicWienerSum W (m k) (hg.toLp (fun x ↦ (φ x) ^ 2)) ω) atTop
      (𝓝 (-∫ x in (0 : ℝ)..(M : ℝ), deriv (fun y ↦ (φ y) ^ 2) x * W x.toNNReal ω)) := by
  let g : ℝ → ℝ := fun x ↦ (φ x) ^ 2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hφ_cd.pow 2
  have hg_cont : Continuous g := hg_cd.continuous
  have hdg_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2
  have hdg : Differentiable ℝ g := (hg_cd.of_le (by simp)).differentiable one_ne_zero
  have hdg2 : Differentiable ℝ (deriv g) := (hdg_cd.of_le (by simp)).differentiable one_ne_zero
  have hdg_cont : Continuous (deriv g) := hdg_cd.continuous
  have hdg2_cont : Continuous (deriv (deriv g)) := hdg_cd.continuous_deriv (by simp)
  have hg_supp {x : ℝ} (hx : (M : ℝ) ≤ x) : g x = 0 := by
    dsimp only [g]; rw [hsupp x (by linarith), sq, mul_zero]
  have hdg_supp {x : ℝ} (hx : (M : ℝ) ≤ x) : deriv g x = 0 := by
    have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (M : ℝ) - 1 < x)) fun y hy ↦ by
        dsimp only [g]; rw [hsupp y hy, sq, mul_zero]
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨C₂, hC₂⟩ :
      ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ Set.Icc (0 : ℝ) (M : ℝ), |deriv (deriv g) x| ≤ C₂ := by
    have hbd : BddAbove ((fun x : ℝ ↦ |deriv (deriv g) x|) '' Set.Icc (0 : ℝ) (M : ℝ)) :=
      isCompact_Icc.bddAbove_image (continuous_abs.comp hdg2_cont).continuousOn
    let C₂ := sSup ((fun x : ℝ ↦ |deriv (deriv g) x|) '' Set.Icc (0 : ℝ) (M : ℝ))
    have hnn : 0 ≤ C₂ := (abs_nonneg _).trans
      (le_csSup hbd ⟨0, ⟨le_rfl, Nat.cast_nonneg M⟩, rfl⟩)
    exact ⟨C₂, hnn, fun x hx ↦ le_csSup hbd ⟨x, hx, rfl⟩⟩
  have hB_cont : Continuous fun x : ℝ ↦ W x.toNNReal ω := hcont.comp continuous_real_toNNReal
  obtain ⟨Bmax, hBmax⟩ : ∃ Bmax : ℝ,
      0 ≤ Bmax ∧ ∀ x ∈ Set.Icc (0 : ℝ) (M : ℝ), |W x.toNNReal ω| ≤ Bmax := by
    have hbd : BddAbove ((fun x : ℝ ↦ |W x.toNNReal ω|) '' Set.Icc (0 : ℝ) (M : ℝ)) :=
      isCompact_Icc.bddAbove_image (continuous_abs.comp hB_cont).continuousOn
    let Bmax := sSup ((fun x : ℝ ↦ |W x.toNNReal ω|) '' Set.Icc (0 : ℝ) (M : ℝ))
    have hnn : 0 ≤ Bmax := (abs_nonneg _).trans
      (le_csSup hbd ⟨0, ⟨le_rfl, Nat.cast_nonneg M⟩, rfl⟩)
    exact ⟨Bmax, hnn, fun x hx ↦ le_csSup hbd ⟨x, hx, rfl⟩⟩
  have hlip {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (M : ℝ)) (hy : y ∈ Set.Icc (0 : ℝ) (M : ℝ)) :
      |deriv g y - deriv g x| ≤ C₂ * |y - x| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hdg2 z) (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hC₂.2 z hz)
      (convex_Icc (0 : ℝ) (M : ℝ)) hx hy
  let t (n j : ℕ) : ℝ := (j : ℝ) * (2 : ℝ)⁻¹ ^ n
  let a (n j : ℕ) : ℝ := (2 : ℝ) ^ n * ∫ x in t n j..t n (j + 1), g x
  let b (n j : ℕ) : ℝ := W (((j : ℚ) / (2 : ℚ) ^ n : ℝ)).toNNReal ω
  have hb_eq (n j : ℕ) : b n j = W (t n j).toNNReal ω := by
    dsimp only [b, t]; congr 2; push_cast; rw [div_eq_mul_inv, inv_pow]
  have hb0 (n : ℕ) : b n 0 = 0 := by simp [hb_eq, t, h0]
  have ha_eq (n j : ℕ) : (2 : ℝ) ^ n * ⟪saoDyadicInd n j, hg.toLp g⟫_ℝ = a n j := by
    rw [inner_saoDyadicInd_eq_setIntegral, saoDyadicInterval_def]
    have hsub : Set.Ioc (t n j) (t n (j + 1)) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hx ↦ lt_of_le_of_lt (by dsimp only [t]; positivity) hx.1
    have h1 : ∫ x in Set.Ioc (t n j) (t n (j + 1)), (hg.toLp g : ℝ → ℝ) x =
        ∫ x in Set.Ioc (t n j) (t n (j + 1)), g x :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg.coeFn_toLp)
    have hle : t n j ≤ t n (j + 1) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    dsimp only [a, t]
    rw [intervalIntegral.integral_of_le hle]
    simpa only [t, Nat.cast_add, Nat.cast_one] using congrArg ((2 : ℝ) ^ n * ·) h1
  have hsum_step (n : ℕ) (hn : M₀ ≤ n) :
      saoDyadicWienerSum W n (hg.toLp g) ω =
        -∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1), (a n j - a n (j - 1)) * b n j := by
    have h2n_ge : M + 1 ≤ 2 ^ n := hM₀.trans (Nat.pow_le_pow_right (by norm_num) hn)
    have hlt4 : M * 2 ^ n < 4 ^ n := by
      calc M * 2 ^ n < (M + 1) * 2 ^ n :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (by positivity)
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h2n_ge
        _ = 4 ^ n := by rw [← Nat.mul_pow]
    have h4pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    have ha_zero {j : ℕ} (hj : M * 2 ^ n ≤ j) : a n j = 0 := by
      dsimp only [a]; rw [mul_eq_zero]; right
      have hgeM : (M : ℝ) ≤ t n j := by
        dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast hj
      have hle : t n j ≤ t n (j + 1) :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      rw [intervalIntegral.integral_of_le hle]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [hg_supp (hgeM.trans hx.1.le), Pi.zero_apply]
    have ha_last : a n (4 ^ n - 1) = 0 := ha_zero (by omega)
    have hsbp : ∑ j ∈ Finset.range (4 ^ n), a n j * (b n (j + 1) - b n j) =
        -∑ j ∈ Finset.Ico 1 (4 ^ n), (a n j - a n (j - 1)) * b n j := by
      have hsplit : ∑ j ∈ Finset.range (4 ^ n), a n j * (b n (j + 1) - b n j) =
          ∑ j ∈ Finset.range (4 ^ n), a n j * b n (j + 1) -
            ∑ j ∈ Finset.range (4 ^ n), a n j * b n j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j ∈ Finset.range (4 ^ n), a n j * b n (j + 1) =
          ∑ j ∈ Finset.range (4 ^ n - 1), a n j * b n (j + 1) := by
        have hr : 4 ^ n = (4 ^ n - 1) + 1 := (Nat.sub_add_cancel h4pos).symm
        conv_lhs => rw [hr, Finset.sum_range_succ, ha_last, zero_mul, add_zero]
      have h1' : ∑ j ∈ Finset.range (4 ^ n - 1), a n j * b n (j + 1) =
          ∑ j ∈ Finset.Ico 1 (4 ^ n), a n (j - 1) * b n j := by
        symm
        rw [show (4 ^ n : ℕ) = (4 ^ n - 1) + 1 from (Nat.sub_add_cancel h4pos).symm,
          show (1 : ℕ) = 0 + 1 from rfl,
          ← Finset.sum_Ico_add' (fun j ↦ a n (j - 1) * b n j) 0 (4 ^ n - 1) 1]
        simp_rw [Nat.add_sub_cancel, ← Finset.range_eq_Ico]
      have h2 : ∑ j ∈ Finset.range (4 ^ n), a n j * b n j =
          ∑ j ∈ Finset.Ico 1 (4 ^ n), a n j * b n j := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by positivity : 0 < 4 ^ n),
          hb0 n, mul_zero, zero_add]
      rw [hsplit, h1, h1', h2, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htrunc : ∑ j ∈ Finset.Ico 1 (4 ^ n), (a n j - a n (j - 1)) * b n j =
        ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1), (a n j - a n (j - 1)) * b n j := by
      rw [← Finset.sum_Ico_consecutive (f := fun j ↦ (a n j - a n (j - 1)) * b n j)
        (by omega : 1 ≤ M * 2 ^ n + 1) (by omega : M * 2 ^ n + 1 ≤ 4 ^ n)]
      have htail0 : ∑ j ∈ Finset.Ico (M * 2 ^ n + 1) (4 ^ n), (a n j - a n (j - 1)) * b n j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' := (Finset.mem_Ico.mp hj).1
          rw [ha_zero (by omega), ha_zero (by omega), sub_self, zero_mul]
      rw [htail0, add_zero]
    rw [saoDyadicWienerSum_def]
    simp_rw [ha_eq]
    have hbw (j : ℕ) : W (((j + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n : ℝ).toNNReal ω -
        W ((j : ℚ) / (2 : ℚ) ^ n : ℝ).toNNReal ω = b n (j + 1) - b n j := rfl
    simp_rw [hbw]
    rw [hsbp, htrunc]
  let err (n : ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1),
    ((a n j - a n (j - 1)) - (2 : ℝ)⁻¹ ^ n * deriv g (t n j)) * b n j
  let riem (n : ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1),
    ((2 : ℝ)⁻¹ ^ n * deriv g (t n j)) * b n j
  have herr_bd (n : ℕ) : |err n| ≤ (M : ℝ) * C₂ * Bmax * (2 : ℝ)⁻¹ ^ n := by
    have hterm_bd (j : ℕ) (hj : j ∈ Finset.Ico 1 (M * 2 ^ n + 1)) :
        |((a n j - a n (j - 1)) - (2 : ℝ)⁻¹ ^ n * deriv g (t n j)) * b n j| ≤
          C₂ * (2 : ℝ)⁻¹ ^ (2 * n) * Bmax := by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjM : j ≤ M * 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have htj_mem : t n j ∈ Set.Icc (0 : ℝ) (M : ℝ) := by
        refine ⟨by dsimp only [t]; positivity, ?_⟩
        dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact_mod_cast hjM
      have hB_le : |b n j| ≤ Bmax := by rw [hb_eq]; exact hBmax.2 _ htj_mem
      have ha_diff : a n j - a n (j - 1) =
          (2 : ℝ) ^ n * ∫ u in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), (g (t n j + u) - g (t n (j - 1) + u)) := by
        have hcomp1 : ∫ x in t n j..t n (j + 1), g x =
            ∫ u in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), g (t n j + u) := by
          have := intervalIntegral.integral_comp_add_left g (t n j) (a := 0) (b := (2 : ℝ)⁻¹ ^ n)
          rw [add_zero, show t n j + (2 : ℝ)⁻¹ ^ n = t n (j + 1) by
            dsimp only [t]; push_cast; ring] at this
          exact this.symm
        have hcomp2 : ∫ x in t n (j - 1)..t n j, g x =
            ∫ u in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), g (t n (j - 1) + u) := by
          have hj_eq : t n (j - 1) + (2 : ℝ)⁻¹ ^ n = t n j := by
            dsimp only [t]; have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub hj1, Nat.cast_one]
            rw [hc]; ring
          have := intervalIntegral.integral_comp_add_left g (t n (j - 1)) (a := 0)
            (b := (2 : ℝ)⁻¹ ^ n)
          rw [add_zero, hj_eq] at this
          exact this.symm
        have hj_eq : (j - 1 : ℕ) + 1 = j := Nat.sub_add_cancel hj1
        have hi1 : IntervalIntegrable (fun u ↦ g (t n j + u)) volume 0 ((2 : ℝ)⁻¹ ^ n) :=
          (hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun u ↦ g (t n (j - 1) + u)) volume 0 ((2 : ℝ)⁻¹ ^ n) :=
          (hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
        dsimp only [a]
        rw [hj_eq, hcomp1, hcomp2, ← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hconst_c : (2 : ℝ)⁻¹ ^ n * deriv g (t n j) =
          (2 : ℝ) ^ n * ∫ _ in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n),
            ∫ _ in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n j) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [inv_pow]; field_simp [hne]
      have hftc_sub (u : ℝ) : g (t n j + u) - g (t n (j - 1) + u) =
          ∫ v in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n (j - 1) + u + v) := by
        have hj_eq : t n (j - 1) + u + (2 : ℝ)⁻¹ ^ n = t n j + u := by
          dsimp only [t]; have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            rw [Nat.cast_sub hj1, Nat.cast_one]
          rw [hc]; ring
        have hsub := intervalIntegral.integral_comp_add_left (deriv g) (t n (j - 1) + u)
          (a := 0) (b := (2 : ℝ)⁻¹ ^ n)
        rw [add_zero, hj_eq] at hsub
        rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hdg x).hasDerivAt)
          (hdg_cont.intervalIntegrable _ _)]
      have hlin_u : Continuous fun u : ℝ ↦
          ∫ v in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n (j - 1) + u + v) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u v ↦ deriv g (t n (j - 1) + u + v)) ?_ 0 ((2 : ℝ)⁻¹ ^ n)
        exact hdg_cont.comp ((continuous_const.add continuous_fst).add continuous_snd)
      have ha_diff2 : (a n j - a n (j - 1)) - (2 : ℝ)⁻¹ ^ n * deriv g (t n j) =
          (2 : ℝ) ^ n * ∫ u in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n),
            ((∫ v in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n (j - 1) + u + v)) -
              ∫ _ in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n j)) := by
        rw [ha_diff, hconst_c, ← mul_sub,
          intervalIntegral.integral_sub (hlin_u.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)]
        congr 2; exact intervalIntegral.integral_congr fun u _ ↦ by rw [hftc_sub u]
      have hinner_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)) :
          |(∫ v in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n (j - 1) + u + v)) -
            ∫ _ in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n j)| ≤
            C₂ * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
        have h1 : IntervalIntegrable (fun v ↦ deriv g (t n (j - 1) + u + v))
            volume 0 ((2 : ℝ)⁻¹ ^ n) :=
          (hdg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun _ ↦ deriv g (t n j)) volume 0 ((2 : ℝ)⁻¹ ^ n) :=
          continuous_const.intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub h1 h2]
        have hpt (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)) :
            ‖deriv g (t n (j - 1) + u + v) - deriv g (t n j)‖ ≤ C₂ * (2 : ℝ)⁻¹ ^ n := by
          have ht_sub : t n j - t n (j - 1) = (2 : ℝ)⁻¹ ^ n := by
            dsimp only [t]; have hc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub hj1, Nat.cast_one]
            rw [hc]; ring
          have hdist : |t n (j - 1) + u + v - t n j| ≤ (2 : ℝ)⁻¹ ^ n := by
            rw [show t n (j - 1) + u + v - t n j = u + v - (2 : ℝ)⁻¹ ^ n by linarith, abs_le]
            constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
          by_cases hM_pt : t n (j - 1) + u + v ≤ (M : ℝ)
          · have hmem : t n (j - 1) + u + v ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
              ⟨by dsimp only [t]; linarith [hu.1, hv.1,
                mul_nonneg (Nat.cast_nonneg (α := ℝ) (j - 1)) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n)],
                hM_pt⟩
            rw [Real.norm_eq_abs]
            exact (hlip htj_mem hmem).trans (mul_le_mul_of_nonneg_left hdist hC₂.1)
          · have hgeM : (M : ℝ) ≤ t n (j - 1) + u + v := not_le.mp hM_pt |>.le
            rw [Real.norm_eq_abs, hdg_supp hgeM, zero_sub, abs_neg]
            have htj_dist : |(M : ℝ) - t n j| ≤ (2 : ℝ)⁻¹ ^ n := by
              rw [abs_of_nonneg (sub_nonneg.mpr htj_mem.2)]; linarith [abs_le.mp hdist]
            have hM_mem : (M : ℝ) ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨Nat.cast_nonneg M, le_rfl⟩
            have h1 := hlip htj_mem hM_mem
            rw [hdg_supp le_rfl, zero_sub, abs_neg] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left htj_dist hC₂.1)
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := (2 : ℝ)⁻¹ ^ n) (C := C₂ * (2 : ℝ)⁻¹ ^ n)
          (f := fun v ↦ deriv g (t n (j - 1) + u + v) - deriv g (t n j)) fun v hv ↦ by
            rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)] at hv
            exact hpt v ⟨hv.1.le, hv.2⟩
        rw [Real.norm_eq_abs, sub_zero,
          abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n)] at hbd
        exact hbd.trans_eq (by ring)
      have houter : |((a n j - a n (j - 1)) - (2 : ℝ)⁻¹ ^ n * deriv g (t n j))| ≤
          C₂ * (2 : ℝ)⁻¹ ^ (2 * n) := by
        rw [ha_diff2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := (2 : ℝ)⁻¹ ^ n) (C := C₂ * ((2 : ℝ)⁻¹ ^ n) ^ 2)
          (f := fun u ↦ (∫ v in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n (j - 1) + u + v)) -
            ∫ _ in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), deriv g (t n j))
          fun u hu ↦ by
            rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)] at hu
            rw [Real.norm_eq_abs]
            exact hinner_bd u ⟨hu.1.le, hu.2⟩
        rw [Real.norm_eq_abs, sub_zero,
          abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n)] at hint_le
        have hcalc := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
        have h2pow : (2 : ℝ) ^ n * (C₂ * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (2 : ℝ)⁻¹ ^ n) =
            C₂ * (2 : ℝ)⁻¹ ^ (2 * n) := by
          have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [inv_pow, inv_pow, ← pow_mul, show n * 2 = 2 * n by omega, inv_pow]
          field_simp [hne]
        exact hcalc.trans_eq h2pow
      rw [abs_mul]
      exact mul_le_mul houter hB_le (abs_nonneg _) (mul_nonneg hC₂.1 (by positivity))
    calc |err n|
        ≤ ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1),
            |((a n j - a n (j - 1)) - (2 : ℝ)⁻¹ ^ n * deriv g (t n j)) * b n j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico 1 (M * 2 ^ n + 1), C₂ * (2 : ℝ)⁻¹ ^ (2 * n) * Bmax :=
          Finset.sum_le_sum hterm_bd
      _ = (M * 2 ^ n : ℕ) * (C₂ * (2 : ℝ)⁻¹ ^ (2 * n) * Bmax) := by
          rw [Finset.sum_const, Nat.card_Ico, show M * 2 ^ n + 1 - 1 = M * 2 ^ n by omega,
            nsmul_eq_mul]
      _ = (M : ℝ) * C₂ * Bmax * (2 : ℝ)⁻¹ ^ n := by
          push_cast; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [inv_pow, inv_pow, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
            rw [← pow_add]; congr 1; omega]
          field_simp [hne]
  have herr_tend : Tendsto (fun k ↦ err (m k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ (M : ℝ) * C₂ * Bmax * (2 : ℝ)⁻¹ ^ (m k)) atTop (𝓝 0) := by
      have hm_atTop : Tendsto m atTop atTop :=
        tendsto_atTop_mono hm (tendsto_add_atTop_nat M₀)
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
          hm_atTop)
    exact squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact herr_bd (m k)) hpow
  have hriem_tend : Tendsto (fun k ↦ riem (m k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..(M : ℝ), deriv g x * W x.toNNReal ω)) := by
    let hfun : ℝ → ℝ := fun x ↦ deriv g x * W x.toNNReal ω
    have hh_uc : UniformContinuousOn hfun (Set.Icc (0 : ℝ) (M : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hdg_cont.mul hB_cont).continuousOn
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ :=
      Metric.uniformContinuousOn_iff.mp hh_uc (ε / ((M : ℝ) + 1)) (by positivity)
    have hpow0 : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ (m k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
        (tendsto_atTop_mono hm (tendsto_add_atTop_nat M₀))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow0 δ hδ
    refine ⟨K, fun k hk ↦ ?_⟩
    let n := m k
    have h2n_lt : (2 : ℝ)⁻¹ ^ n < δ := by
      have hk' := hK k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m k))] at hk'
      exact hk'
    have hint_part : ∫ x in (0 : ℝ)..(M : ℝ), hfun x =
        ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1), ∫ x in t n (j - 1)..t n j, hfun x := by
      have h0eq : (0 : ℝ) = t n 0 := by simp [t]
      have hMeq : (M : ℝ) = t n (M * 2 ^ n) := by
        dsimp only [t]; push_cast; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [inv_pow]; field_simp [hne]
      symm
      rw [show (1 : ℕ) = 0 + 1 from rfl,
        ← Finset.sum_Ico_add' (fun j ↦ ∫ x in t n (j - 1)..t n j, hfun x) 0 (M * 2 ^ n) 1]
      simp_rw [Nat.add_sub_cancel, ← Finset.range_eq_Ico]
      have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t n)
        (f := hfun) (n := M * 2 ^ n) fun _ _ ↦ (hdg_cont.mul hB_cont).intervalIntegrable _ _
      rw [← h0eq, ← hMeq] at hs
      exact hs
    have hriem_eq : riem n =
        ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1), ∫ _ in t n (j - 1)..t n j, hfun (t n j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen_j : t n j - t n (j - 1) = (2 : ℝ)⁻¹ ^ n := by
        dsimp only [t]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      rw [hlen_j]; dsimp only [hfun]; rw [hb_eq n j]; ring
    have hdiff_bd (j : ℕ) (hj : j ∈ Finset.Ico 1 (M * 2 ^ n + 1)) :
        |∫ x in t n (j - 1)..t n j, (hfun (t n j) - hfun x)| ≤
          (ε / ((M : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ n := by
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjM := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hle : t n (j - 1) ≤ t n j := by
        dsimp only [t]; gcongr; exact_mod_cast Nat.sub_le j 1
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t n (j - 1))
        (b := t n j) (C := ε / ((M : ℝ) + 1)) (f := fun x ↦ hfun (t n j) - hfun x)
        fun x hx ↦ ?_
      · rw [Real.norm_eq_abs] at hbd
        have hlen_j : |t n j - t n (j - 1)| = (2 : ℝ)⁻¹ ^ n := by
          rw [show t n j - t n (j - 1) = (2 : ℝ)⁻¹ ^ n by
            dsimp only [t]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring,
            abs_of_nonneg (by positivity)]
        rwa [hlen_j] at hbd
      · rw [Set.uIoc_of_le hle] at hx
        have hxt : x ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨le_trans (by dsimp only [t]; positivity) hx.1.le,
          hx.2.trans (by dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
                         exact_mod_cast hjM)⟩
        have hjt : t n j ∈ Set.Icc (0 : ℝ) (M : ℝ) := ⟨by dsimp only [t]; positivity, by
          dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          exact_mod_cast hjM⟩
        have hdist : dist (t n j) x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
          have hlen_j : t n j - t n (j - 1) = (2 : ℝ)⁻¹ ^ n := by
            dsimp only [t]; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
          linarith [hx.1, h2n_lt]
        simpa only [Real.norm_eq_abs, Real.dist_eq] using (huc _ hjt _ hxt hdist).le
    rw [Real.dist_eq, hriem_eq, hint_part, ← Finset.sum_sub_distrib]
    have hcomb (j : ℕ) : (∫ _ in t n (j - 1)..t n j, hfun (t n j)) -
        (∫ x in t n (j - 1)..t n j, hfun x) =
        ∫ x in t n (j - 1)..t n j, (hfun (t n j) - hfun x) :=
      (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((hdg_cont.mul hB_cont).intervalIntegrable _ _)).symm
    simp_rw [hcomb]
    calc |∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1), ∫ x in t n (j - 1)..t n j, (hfun (t n j) - hfun x)|
        ≤ ∑ j ∈ Finset.Ico 1 (M * 2 ^ n + 1),
            |∫ x in t n (j - 1)..t n j, (hfun (t n j) - hfun x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico 1 (M * 2 ^ n + 1), (ε / ((M : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ n :=
          Finset.sum_le_sum hdiff_bd
      _ = (M * 2 ^ n : ℕ) * ((ε / ((M : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ n) := by
          rw [Finset.sum_const, Nat.card_Ico, show M * 2 ^ n + 1 - 1 = M * 2 ^ n by omega,
            nsmul_eq_mul]
      _ = ((M : ℝ) / ((M : ℝ) + 1)) * ε := by
          push_cast; have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [inv_pow]; field_simp [hne]
      _ < 1 * ε :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  have hsum_eq (k : ℕ) : saoDyadicWienerSum W (m k) (hg.toLp g) ω = -(err (m k) + riem (m k)) := by
    rw [hsum_step (m k) ((le_add_self.trans (hm k))), neg_inj]
    dsimp only [err, riem]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change Tendsto (fun k ↦ saoDyadicWienerSum W (m k) (hg.toLp g) ω) atTop _
  simp_rw [hsum_eq]
  simpa only [zero_add] using (herr_tend.add hriem_tend).neg

/-- For every `β > 0`, standard Brownian motion `W` on `(Ω, P)`, boundary parameter
`w : WithTop ℝ`, and core test function `φ ∈ saoFormCore w`, the pathwise bilinear form evaluates
to `saoQuadraticForm w (saoWhiteNoise β W) φ` `P`-almost surely. -/
theorem ae_saoBilinearForm_saoEmbedCore_eq_saoQuadraticForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℝ} (hβ : 0 < β) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (w : WithTop ℝ) {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) :
    ∀ᵐ ω ∂P,
      saoBilinearForm β w W ω (saoEmbedCore w φ hφ) (saoEmbedCore w φ hφ) =
        saoQuadraticForm w (saoWhiteNoise β W) φ ω := by
  have hφ' := mem_saoFormCore_iff.mp hφ
  let g : ℝ → ℝ := fun x ↦ (φ x) ^ 2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hφ'.1.pow 2
  have hg_supp : HasCompactSupport g := by
    have heq : g = fun x ↦ φ x * φ x := funext fun x ↦ by simp [g, sq]
    rw [heq]; exact hφ'.2.1.mul_left
  have hg_mem : MemLp g 2 saoHalfLineMeasure :=
    (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp).mono_measure Measure.restrict_le_self
  obtain ⟨M, hsupp⟩ := exists_nat_supp_bound hφ'.2.1
  let M₀ : ℕ := M + 1
  have hM₀ : M + 1 ≤ 2 ^ M₀ := Nat.lt_two_pow_self.le
  let m : ℕ → ℕ := fun k ↦ max (saoDyadicScaleIdx k (hg_mem.toLp g)) (k + M₀)
  have hm_idx : ∀ k : ℕ, saoDyadicScaleIdx k (hg_mem.toLp g) ≤ m k := fun _ ↦ le_max_left _ _
  have hm_M₀ : ∀ k : ℕ, k + M₀ ≤ m k := fun _ ↦ le_max_right _ _
  have hae_noise := saoWhiteNoiseL2_eq_of_ae_tendsto_ge hβ hW (hg_mem.toLp g) m hm_idx
  filter_upwards [hW.ae_hasSlowRatOsc, hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    ae_forall_reflectedContMod_eq hW, hae_noise] with ω hosc hcont h0 hrefl hwn
  have htend := tendsto_saoDyadicWienerSum_neg_integral hcont h0 hφ'.1 hg_mem hM₀ hsupp m hm_M₀
  have hnoise_eq : saoNoiseForm w W ω (saoEmbedCore w φ hφ) (saoEmbedCore w φ hφ) =
      -∫ x in (0 : ℝ)..(M : ℝ), deriv g x * W x.toNNReal ω :=
    saoNoiseForm_saoEmbedCore_eq_neg_integral hosc hcont h0 hrefl hφ hsupp
  have hlim_eq : saoWhiteNoise β W g ω =
      (2 / Real.sqrt β) * (-∫ x in (0 : ℝ)..(M : ℝ), deriv g x * W x.toNNReal ω) := by
    rw [saoWhiteNoise_of_memLp β W hg_mem ω]
    exact hwn _ htend
  cases w with
  | top =>
    rw [saoBilinearForm_apply_top, saoQuadraticForm_top, hnoise_eq, ← hlim_eq,
      saoDerivL2_saoEmbedCore, saoSqrtWeightL2_saoEmbedCore,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_toLp_sq_eq_halfLineL2NormSq (memLp_deriv_of_mem_saoFormCore hφ),
      norm_toLp_sq_eq_halfLineL2NormSq (memLp_sqrt_mul_of_mem_saoFormCore hφ)]
  | coe w₀ =>
    rw [saoBilinearForm_apply_coe, saoQuadraticForm_coe, hnoise_eq, ← hlim_eq,
      saoTraceZero_saoEmbedCore, saoDerivL2_saoEmbedCore, saoSqrtWeightL2_saoEmbedCore,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_toLp_sq_eq_halfLineL2NormSq (memLp_deriv_of_mem_saoFormCore hφ),
      norm_toLp_sq_eq_halfLineL2NormSq (memLp_sqrt_mul_of_mem_saoFormCore hφ)]
    ring

end ProbabilityTheory
