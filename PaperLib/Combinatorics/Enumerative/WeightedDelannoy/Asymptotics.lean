module

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.GeneratingSeries
import PaperLib.RingTheory.PowerSeries.Sqrt
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Asymptotics of Weighted Central Delannoy Sums and Discrete Convolutions

Discrete-convolution and consecutive-ratio transfer theorems, exact half-integer multichoose
factorization and Noble / Flajolet–Sedgewick asymptotics of weighted central Delannoy sums, and
intrinsic `deriv`-based Pemantle–Wilson / Melczer critical-point invariants.

## Main definitions

- `PaperLib.Combinatorics.centralDelannoySum`: weighted central Delannoy sum
  `∑ k ≤ n, C(n, k)^2 * u^(n - k) * v^k`.
- `PaperLib.Combinatorics.bilinearDenom`, `PaperLib.Combinatorics.bilinearCriticalX`,
  `PaperLib.Combinatorics.bilinearCriticalY`: smooth bilinear denominator and diagonal critical
  point coordinates.
- `PaperLib.Combinatorics.melczerLambda`, `PaperLib.Combinatorics.melczerHessian`,
  `PaperLib.Combinatorics.pemantleWilsonQ`: intrinsic `deriv`-based smooth diagonal invariants.

## Main results

- **Transfer**: `PaperLib.Combinatorics.tendsto_sqrt_mul_sum_div_pow_of_exists_lt`,
  `PaperLib.Combinatorics.tendsto_sqrt_mul_geom_conv_div_pow`,
  `PaperLib.Combinatorics.tendsto_sqrt_mul_sum_range_geom_conv_div_pow`,
  `PaperLib.Combinatorics.tendsto_div_pow_geom_conv_of_summable`,
  `PaperLib.Combinatorics.tendsto_div_pow_sum_range_geom_conv_of_summable`,
  `PaperLib.Combinatorics.tendsto_succ_div_of_isEquivalent_mul_pow`,
  `PaperLib.Combinatorics.tendsto_succ_div_of_isEquivalent_div_sqrt_mul_pow`,
  `PaperLib.Combinatorics.isEquivalent_div_sqrt_mul_pow_of_tendsto`,
  `PaperLib.Combinatorics.isEquivalent_add_div_sqrt_mul_pow`,
  `PaperLib.Combinatorics.isLittleO_pow_div_sqrt_mul_pow_of_abs_lt`,
  `PaperLib.Combinatorics.isLittleO_div_sqrt_mul_pow_pow_of_abs_lt`.
- **Weighted central Delannoy**: `PaperLib.Combinatorics.centralDelannoySum_comm`,
  `PaperLib.Combinatorics.centralDelannoySum_one_two_eq_delannoyNumber`,
  `PaperLib.Combinatorics.centralDelannoySum_pos`,
  `PaperLib.Combinatorics.centralDelannoySum_add_two`,
  `PaperLib.Combinatorics.centralDelannoySum_eq_sum_multichoose_mul`,
  `PaperLib.Combinatorics.tendsto_sqrt_mul_centralDelannoySum_div_pow`,
  `PaperLib.Combinatorics.isEquivalent_centralDelannoySum`,
  `PaperLib.Combinatorics.centralDelannoyNumber_isEquivalent_flajolet_sedgewick`.
- **Smooth invariants**: `PaperLib.Combinatorics.bilinearDenom_critical_eq_zero`,
  `PaperLib.Combinatorics.bilinearCritical_eq_diagonal_grad`,
  `PaperLib.Combinatorics.bilinearCritical_inv_prod`,
  `PaperLib.Combinatorics.pemantleWilsonQ_eq_neg_lambda_cube_mul_hessian`,
  `PaperLib.Combinatorics.melczerLambda_bilinearDenom`,
  `PaperLib.Combinatorics.melczerHessian_bilinearDenom`,
  `PaperLib.Combinatorics.melczerHessian_bilinearDenom_one_one`,
  `PaperLib.Combinatorics.pemantleWilsonQ_bilinearDenom`,
  `PaperLib.Combinatorics.melczer_leading_const_eq_noble`.

## References

- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  DOI `10.1017/cbo9780511801655`.
- S. Melczer and M. Mishna, *Asymptotic Lattice Path Enumeration Using Diagonals*, Algorithmica
  (2016), DOI `10.1007/s00453-015-0063-1`.
- R. Pemantle and M. C. Wilson, *Asymptotics of Multivariate Sequences*, Journal of Combinatorial
  Theory, Series A (2002), DOI `10.1006/jcta.2001.3201`.
- R. Pemantle and M. C. Wilson, *Asymptotics of Multivariate Sequences II: Multiple Points of the
  Singular Variety*, Combinatorics, Probability and Computing (2004),
  DOI `10.1017/s0963548304006248`.
- R. Pemantle and M. C. Wilson, *Twenty Combinatorial Examples of Asymptotics Derived from
  Multivariate Generating Functions*, SIAM Review (2008), DOI `10.1137/050643866`.
- R. Pemantle and M. C. Wilson, *Analytic Combinatorics in Several Variables*, Cambridge
  University Press (2013), DOI `10.1017/cbo9781139381864`.
- Y. Wang, S.-N. Zheng, and X. Chen, *Analytic aspects of Delannoy numbers*, Discrete Mathematics
  (2019), DOI `10.1016/j.disc.2019.04.003`.
-/

public section

open Filter Asymptotics
open scoped Topology Asymptotics PowerSeries

namespace PaperLib.Combinatorics

/-! ### Master discrete convolution transfer theorems -/

private lemma sqrt_le_natCast {n : ℕ} (hn : 1 ≤ n) : √(n : ℝ) ≤ (n : ℝ) :=
  le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg n)
    (by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])

private lemma tendsto_pow_mul_pow_of_lt_one (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * q ^ n) atTop (𝓝 0) := by
  rcases hq0.eq_or_lt with rfl | hq
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ne_atTop 0] with n hn
    simp [zero_pow hn]
  · exact (tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_inv₀ hq).mpr hq1)).congr fun _ ↦ by
      simp [inv_pow, div_eq_mul_inv]

private lemma tendsto_sqrt_div_sqrt_sub (j : ℕ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) / √((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (j : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hi : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (j : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hs.inv₀ one_ne_zero
  refine (by simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.tendsto 1).comp hi :
    Tendsto (fun n : ℕ ↦ √(((1 : ℝ) - (j : ℝ) / (n : ℝ))⁻¹)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (n : ℝ) - (j : ℝ) ≠ 0 := by
    rw [← Nat.cast_sub (by omega : j ≤ n)]; exact (Nat.cast_pos.mpr (by omega)).ne'
  rw [show ((1 : ℝ) - (j : ℝ) / (n : ℝ))⁻¹ = (n : ℝ) / ((n - j : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega : j ≤ n)]; field_simp [hn_pos.ne', hne], Real.sqrt_div hn_pos.le]

/-- **Master discrete convolution transfer**: if `R > 0`, `√n · a n / R ^ n → c`, and
`|b j| ≤ C * ρ ^ j` (`0 ≤ C`, `0 ≤ ρ < R`), then `j ↦ b j / R ^ j` is summable and
`√n · (∑ j ∈ range (n + 1), b j * a (n - j)) / R ^ n → c · ∑' j, b j / R ^ j`. -/
theorem tendsto_sqrt_mul_sum_div_pow_of_exists_lt {a b : ℕ → ℝ} {R c C ρ : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρR : ρ < R)
    (ha : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 c))
    (hb : ∀ j : ℕ, |b j| ≤ C * ρ ^ j) : Summable (fun j : ℕ ↦ b j / R ^ j) ∧
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (∑ j ∈ Finset.range (n + 1), b j * a (n - j)) / R ^ n)
      atTop (𝓝 (c * ∑' j : ℕ, b j / R ^ j)) := by
  set q : ℝ := ρ / R; have hq0 : 0 ≤ q := div_nonneg hρ0 hR.le
  have hq1 : q < 1 := (div_lt_one hR).mpr hρR
  have hsum_q : Summable (fun j : ℕ ↦ q ^ j) := summable_geometric_of_lt_one hq0 hq1
  have hb_div : ∀ j : ℕ, |b j / R ^ j| ≤ C * q ^ j := fun j ↦ by
    rw [abs_div, abs_of_pos (pow_pos hR j), div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb j) (pow_nonneg hR.le j)
  refine ⟨Summable.of_norm_bounded (hsum_q.mul_left C) fun j ↦ by
    rw [Real.norm_eq_abs]; exact hb_div j, ?_⟩
  let u : ℕ → ℝ := fun n ↦ √(n : ℝ) * a n / R ^ n
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto u ha).exists_pos_norm_le
  set M : ℝ := max M₀ |a 0|; have _ : 0 ≤ M := hM₀.1.le.trans (le_max_left _ _)
  have hu_all : ∀ k : ℕ, |u k| ≤ M := fun k ↦ by
    have hk : |u k| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀.2 (u k) (Set.mem_range_self k)
    exact hk.trans (le_max_left _ _)
  have ha_all : ∀ k : ℕ, |a k / R ^ k| ≤ M := fun
    | 0 => by rw [pow_zero, div_one]; exact le_max_right M₀ |a 0|
    | k + 1 => le_trans (by
        dsimp only [u]; rw [abs_div, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_div_assoc]; exact le_mul_of_one_le_left (by positivity)
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos k)))
        (hu_all (k + 1))
  let g : ℕ → ℕ → ℝ := fun n j ↦ if j ≤ n / 2 then √(n : ℝ) * (b j * a (n - j)) / R ^ n else 0
  have hfact : ∀ {n j : ℕ}, j ≤ n / 2 → 2 ≤ n → √(n : ℝ) * (b j * a (n - j)) / R ^ n =
      (b j / R ^ j) * (√(n : ℝ) / √((n - j : ℕ) : ℝ)) * u (n - j) := by
    intro n j hj hn; dsimp only [u]
    have hsq := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n - j))).ne'
    rw [show R ^ n = R ^ j * R ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
    field_simp [hsq, (pow_pos hR j).ne', (pow_pos hR (n - j)).ne']
  have hg_dom : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ‖g n j‖ ≤ (C * √2 * M) * q ^ j := by
    filter_upwards [eventually_ge_atTop 2] with n hn j; dsimp only [g]; split_ifs with hj
    · have hsq : 0 < √((n - j : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hrat : √(n : ℝ) / √((n - j : ℕ) : ℝ) ≤ √2 := by
        rw [div_le_iff₀ hsq, ← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ 2 * (n - j) by omega))
      rw [Real.norm_eq_abs, hfact hj hn, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsq.le)]
      exact (mul_le_mul (mul_le_mul (hb_div j) hrat (by positivity) (by positivity))
        (hu_all (n - j)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [norm_zero]; positivity
  have hg_lim : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ g n j) atTop (𝓝 (c * (b j / R ^ j))) := fun j ↦ by
    have hp : Tendsto (fun n : ℕ ↦ (b j / R ^ j) * (√(n : ℝ) / √((n - j : ℕ) : ℝ)) * u (n - j))
        atTop (𝓝 (c * (b j / R ^ j))) := by
      simpa only [mul_one, mul_comm c] using ((tendsto_sqrt_div_sqrt_sub j).const_mul
        (b j / R ^ j)).mul
        (show Tendsto (fun n ↦ u (n - j)) _ _ from ha.comp (tendsto_sub_atTop_nat j))
    refine hp.congr' ?_; filter_upwards [eventually_ge_atTop (2 * j + 2)] with n hn
    dsimp only [g]; rw [ite_eq_left (by omega : j ≤ n / 2), hfact (by omega) (by omega)]
  have hbulk : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n / 2 + 1), √(n : ℝ) * (b j * a (n - j)) /
      R ^ n) atTop (𝓝 (c * ∑' j : ℕ, b j / R ^ j)) := by
    have hts : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, g n j) atTop (𝓝 (c * ∑' j : ℕ, b j / R ^ j)) := by
      rw [← tsum_mul_left]
      exact tendsto_tsum_of_dominated_convergence (hsum_q.mul_left (C * √2 * M)) hg_lim hg_dom
    exact hts.congr fun n ↦ (tsum_eq_sum fun j hj ↦
      ite_eq_right (by simp only [Finset.mem_range, not_lt] at hj; omega)).trans
      (Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have htail : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
      √(n : ℝ) * (b j * a (n - j)) / R ^ n) atTop (𝓝 0) := by
    have hqr : √q < 1 :=
      lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [Real.sq_sqrt hq0] using hq1)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero, Function.comp_def] using
          ((tendsto_pow_mul_pow_of_lt_one 2 (Real.sqrt_nonneg q) hqr).const_mul
            (4 * (C * M))).comp (tendsto_sub_atTop_nat 1) :
          Tendsto (fun n : ℕ ↦ 4 * (C * M) * (((n - 1 : ℕ) : ℝ) ^ 2 * (√q) ^ (n - 1))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hq_le : q ^ (n / 2) ≤ (√q) ^ (n - 1) := by
      rw [show q ^ (n / 2) = (√q) ^ (2 * (n / 2)) by rw [pow_mul, Real.sq_sqrt hq0]]
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg q) hqr.le (by omega)
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
      (g := fun _ ↦ √(n : ℝ) * (C * q ^ (n / 2)) * M) fun j hj ↦ ?_).trans ?_
    · have hj_mem := Finset.mem_Ico.mp hj
      have hqj : q ^ j ≤ q ^ (n / 2) := pow_le_pow_of_le_one hq0 hq1.le (by omega)
      rw [Real.norm_eq_abs, show √(n : ℝ) * (b j * a (n - j)) / R ^ n =
        √(n : ℝ) * (b j / R ^ j) * (a (n - j) / R ^ (n - j)) by
        rw [show R ^ n = R ^ j * R ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        ring, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_div j) (Real.sqrt_nonneg _))
        (ha_all (n - j)) (abs_nonneg _) (by positivity)).trans (by gcongr)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc1 : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) ≤ (n : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (show n + 1 - (n / 2 + 1) ≤ n by omega)
      have hc_le := hc1.trans hn_le; have hs_le := (sqrt_le_natCast (by omega)).trans hn_le
      exact (mul_le_mul (d := (2 * ((n - 1 : ℕ) : ℝ)) * (C * (√q) ^ (n - 1)) * M)
        hc_le (by gcongr) (by positivity) (by positivity)).trans_eq (by ring)
  have hsum_lim := hbulk.add htail; rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)]

/-- **Subcritical geometric convolution transfer**: `|q| < R` gives limit `c * R / (R - q)`. -/
theorem tendsto_sqrt_mul_geom_conv_div_pow {a : ℕ → ℝ} {q R c : ℝ} (hR : 0 < R) (hq : |q| < R)
    (ha : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (∑ k ∈ Finset.range (n + 1), q ^ (n - k) * a k) / R ^ n)
      atTop (𝓝 (c * R / (R - q))) := by
  have hm := (tendsto_sqrt_mul_sum_div_pow_of_exists_lt (b := fun j ↦ q ^ j) hR zero_le_one
    (abs_nonneg q) hq ha (fun j ↦ by rw [abs_pow, one_mul])).2
  have hlt : |q / R| < 1 := by rw [abs_div, abs_of_pos hR]; exact (div_lt_one hR).mpr hq
  rw [show ∑' j : ℕ, q ^ j / R ^ j = R / (R - q) by
    simp_rw [← div_pow, tsum_geometric_of_abs_lt_one hlt]
    field_simp [hR.ne', sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self q) hq).ne'],
    ← mul_div_assoc] at hm
  refine hm.congr fun n ↦ ?_; congr 2
  rw [← Finset.sum_range_reflect (fun k ↦ q ^ (n - k) * a k) (n + 1)]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Shifted subcritical geometric convolution transfer**: limit `c / (R - q)` over `range m`. -/
theorem tendsto_sqrt_mul_sum_range_geom_conv_div_pow {a : ℕ → ℝ} {q R c : ℝ} (hR : 0 < R)
    (hq : |q| < R) (ha : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ √(m : ℝ) * (∑ k ∈ Finset.range m, q ^ (m - 1 - k) * a k) / R ^ m)
      atTop (𝓝 (c / (R - q))) := by
  have h := ((by simpa only [Function.comp_def, Nat.add_sub_cancel] using
    (tendsto_sqrt_div_sqrt_sub 1).comp (tendsto_add_atTop_nat 1) :
    Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 1)).const_mul R⁻¹).mul
    (tendsto_sqrt_mul_geom_conv_div_pow hR hq ha)
  rw [show R⁻¹ * 1 * (c * R / (R - q)) = c / (R - q) by field_simp [hR.ne']] at h
  rw [← tendsto_add_atTop_iff_nat 1]; refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', hR.ne', (pow_pos hR n).ne']

/-- **Supercritical geometric convolution transfer**: limit `∑' k, a k / q ^ k` when summable. -/
theorem tendsto_div_pow_geom_conv_of_summable {a : ℕ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (hs : Summable (fun k : ℕ ↦ a k / q ^ k)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1), q ^ (m - k) * a k) / q ^ m)
      atTop (𝓝 (∑' k : ℕ, a k / q ^ k)) := by
  refine (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  rw [Function.comp_apply, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show q ^ m = q ^ (m - k) * q ^ k by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
  field_simp [pow_ne_zero (m - k) hq, pow_ne_zero k hq]

/-- **Shifted supercritical geometric convolution transfer** over `range m`. -/
theorem tendsto_div_pow_sum_range_geom_conv_of_summable {a : ℕ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (hs : Summable (fun k : ℕ ↦ a k / q ^ k)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, q ^ (m - 1 - k) * a k) / q ^ m)
      atTop (𝓝 ((∑' k : ℕ, a k / q ^ k) / q)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact ((tendsto_div_pow_geom_conv_of_summable hq hs).div_const q).congr fun _ ↦ by
    simp only [Nat.add_sub_cancel, pow_succ, div_div]

/-! ### Consecutive-ratio and asymptotic-equivalence transfer lemmas -/

private lemma tendsto_succ_div_of_isEquivalent_of_ratio {a g : ℕ → ℝ} {L : ℝ}
    (hg_ne : ∀ᶠ m : ℕ in atTop, g m ≠ 0)
    (hgr : Tendsto (fun m : ℕ ↦ g (m + 1) / g m) atTop (𝓝 L)) (ha : a ~[atTop] g) :
    Tendsto (fun m : ℕ ↦ a (m + 1) / a m) atTop (𝓝 L) := by
  have h1 := (isEquivalent_iff_tendsto_one hg_ne).mp ha
  have ha_ne : ∀ᶠ m : ℕ in atTop, a m ≠ 0 := by
    filter_upwards [hg_ne, h1.eventually (Ioi_mem_nhds zero_lt_one)] with m _ hpos ha0
    rw [Pi.div_apply, ha0, zero_div] at hpos; exact lt_irrefl 0 hpos
  refine (by simpa only [Function.comp_def, Pi.div_apply, div_one, one_mul] using
    ((h1.comp (tendsto_add_atTop_nat 1)).div h1 one_ne_zero).mul hgr :
    Tendsto (fun m : ℕ ↦ ((a (m + 1) / g (m + 1)) / (a m / g m)) * (g (m + 1) / g m))
      atTop (𝓝 L)).congr' ?_
  filter_upwards [hg_ne, (tendsto_add_atTop_nat 1).eventually hg_ne, ha_ne] with m hgm hgs ham
  field_simp [hgm, hgs, ham]

/-- **Consecutive-ratio limit**: `a ~ c * L ^ m` (`c, L ≠ 0`) implies `a (m + 1) / a m → L`. -/
theorem tendsto_succ_div_of_isEquivalent_mul_pow {a : ℕ → ℝ} {c L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0)
    (ha : a ~[atTop] (fun m : ℕ ↦ c * L ^ m)) :
    Tendsto (fun m : ℕ ↦ a (m + 1) / a m) atTop (𝓝 L) :=
  tendsto_succ_div_of_isEquivalent_of_ratio
    (Eventually.of_forall fun m ↦ mul_ne_zero hc (pow_ne_zero m hL))
    (tendsto_const_nhds.congr fun m ↦ by rw [pow_succ]; field_simp [hc, pow_ne_zero m hL]) ha

/-- **Consecutive-ratio limit**: `a ~ c / √m * L ^ m` (`c, L ≠ 0`) implies `a (m + 1) / a m → L`. -/
theorem tendsto_succ_div_of_isEquivalent_div_sqrt_mul_pow {a : ℕ → ℝ} {c L : ℝ} (hc : c ≠ 0)
    (hL : L ≠ 0) (ha : a ~[atTop] (fun m : ℕ ↦ c / √(m : ℝ) * L ^ m)) :
    Tendsto (fun m : ℕ ↦ a (m + 1) / a m) atTop (𝓝 L) := by
  refine tendsto_succ_div_of_isEquivalent_of_ratio ?_ ?_ ha
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact mul_ne_zero (div_ne_zero hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne')
      (pow_ne_zero m hL)
  · refine (by simpa only [Function.comp_def, Nat.add_sub_cancel, inv_div, inv_one, one_mul] using
      (((tendsto_sqrt_div_sqrt_sub 1).comp (tendsto_add_atTop_nat 1)).inv₀ one_ne_zero).mul_const L
      : Tendsto (fun m : ℕ ↦ (√(m : ℝ) / √((m + 1 : ℕ) : ℝ)) * L) atTop (𝓝 L)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [pow_succ]; field_simp [hc, (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))).ne', pow_ne_zero m hL]

/-- Converts `√n · a n / R ^ n → c` (`c ≠ 0`, `R ≠ 0`) into `a ~ c / √n * R ^ n`. -/
theorem isEquivalent_div_sqrt_mul_pow_of_tendsto {a : ℕ → ℝ} {R c : ℝ} (hc : c ≠ 0) (hR : R ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 c)) :
    a ~[atTop] (fun n : ℕ ↦ c / √(n : ℝ) * R ^ n) := by
  refine isEquivalent_of_tendsto_one ((by simpa only [div_self hc] using ha.div_const c :
    Tendsto (fun n : ℕ ↦ (√(n : ℝ) * a n / R ^ n) / c) atTop (𝓝 1)).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [Pi.div_apply]
  field_simp [hc, (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', pow_ne_zero n hR]

/-- Combines two sequences with the same `R ^ n / √n` scale when `c₁ + c₂ ≠ 0`. -/
theorem isEquivalent_add_div_sqrt_mul_pow {a b : ℕ → ℝ} {R c₁ c₂ : ℝ} (hc : c₁ + c₂ ≠ 0)
    (hR : R ≠ 0) (ha : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 c₁))
    (hb : Tendsto (fun n : ℕ ↦ √(n : ℝ) * b n / R ^ n) atTop (𝓝 c₂)) :
    (fun n : ℕ ↦ a n + b n) ~[atTop] (fun n : ℕ ↦ (c₁ + c₂) / √(n : ℝ) * R ^ n) :=
  isEquivalent_div_sqrt_mul_pow_of_tendsto hc hR ((ha.add hb).congr fun _ ↦ by ring)

/-- If `|ρ| < |R|`, then `ρ ^ n = o(R ^ n / √n)` as `n → ∞`. -/
theorem isLittleO_pow_div_sqrt_mul_pow_of_abs_lt {ρ R : ℝ} (h : |ρ| < |R|) :
    (fun n : ℕ ↦ ρ ^ n) =o[atTop] (fun n : ℕ ↦ R ^ n / √(n : ℝ)) := by
  have hR : 0 < |R| := (abs_nonneg ρ).trans_lt h
  refine isLittleO_of_tendsto' ?_ <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_pow_mul_pow_of_lt_one 1 (div_nonneg (abs_nonneg ρ) hR.le) ((div_lt_one hR).mpr h))
  · filter_upwards [eventually_ge_atTop 1] with n hn hz
    exact (div_ne_zero (pow_ne_zero n (abs_pos.mp hR))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne' hz).elim
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, div_div_eq_mul_div, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm _ (√_), mul_div_assoc, ← div_pow, pow_one]
    exact mul_le_mul_of_nonneg_right (sqrt_le_natCast hn)
      (pow_nonneg (div_nonneg (abs_nonneg ρ) hR.le) n)

/-- If `|ρ| < |R|`, then `ρ ^ n / √n = o(R ^ n)` as `n → ∞`. -/
theorem isLittleO_div_sqrt_mul_pow_pow_of_abs_lt {ρ R : ℝ} (h : |ρ| < |R|) :
    (fun n : ℕ ↦ ρ ^ n / √(n : ℝ)) =o[atTop] (fun n : ℕ ↦ R ^ n) := by
  have hR : 0 < |R| := (abs_nonneg ρ).trans_lt h
  refine isLittleO_of_tendsto'
    (Eventually.of_forall fun n hz ↦ (pow_ne_zero n (abs_pos.mp hR) hz).elim) <|
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg ρ) hR.le)
          ((div_lt_one hR).mpr h))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, div_div, abs_div, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (√_), ← div_div, ← div_pow]
  exact div_le_self (pow_nonneg (div_nonneg (abs_nonneg ρ) hR.le) n)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))

/-! ### Weighted central Delannoy sums and Noble / Flajolet--Sedgewick asymptotics -/

/-- Weighted central Delannoy sum
`∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2 * u ^ (n - k) * v ^ k`. -/
def centralDelannoySum (u v : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 * u ^ (n - k) * v ^ k

theorem centralDelannoySum_def (u v : ℝ) (n : ℕ) : centralDelannoySum u v n =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 * u ^ (n - k) * v ^ k := by
  unfold centralDelannoySum; rfl

@[simp, grind =] theorem centralDelannoySum_zero (u v : ℝ) : centralDelannoySum u v 0 = 1 := by
  simp [centralDelannoySum_def]

@[simp, grind =] theorem centralDelannoySum_one (u v : ℝ) : centralDelannoySum u v 1 = u + v := by
  rw [centralDelannoySum_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Symmetry `centralDelannoySum u v n = centralDelannoySum v u n`. -/
theorem centralDelannoySum_comm (u v : ℝ) (n : ℕ) :
    centralDelannoySum u v n = centralDelannoySum v u n := by
  rw [centralDelannoySum_def, centralDelannoySum_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]; ring

/-- Evaluating `centralDelannoySum 1 2 n` recovers `Nat.delannoyNumber n n`. -/
theorem centralDelannoySum_one_two_eq_delannoyNumber (n : ℕ) :
    (Nat.delannoyNumber n n : ℝ) = centralDelannoySum 1 2 n := by
  rw [Nat.delannoyNumber_def, centralDelannoySum_def, min_self, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- `centralDelannoySum u v n` is strictly positive when `0 ≤ u`, `0 ≤ v`, and `u > 0 ∨ v > 0`. -/
theorem centralDelannoySum_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u ∨ 0 < v) (n : ℕ) :
    0 < centralDelannoySum u v n := by
  rw [centralDelannoySum_def]
  have hnn : ∀ k ∈ Finset.range (n + 1), 0 ≤ (n.choose k : ℝ) ^ 2 * u ^ (n - k) * v ^ k :=
    fun _ _ ↦ by positivity
  rcases huv with hu_pos | hv_pos
  · exact lt_of_lt_of_le (by simp [pow_pos hu_pos] : 0 < (n.choose 0 : ℝ) ^ 2 * u ^ (n - 0) * v ^ 0)
      (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  · exact lt_of_lt_of_le (by simp [pow_pos hv_pos] : 0 < (n.choose n : ℝ) ^ 2 * u ^ (n - n) * v ^ n)
      (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma centralDelannoySum_eq_centralWeightedDelannoy (u v : ℝ) (n : ℕ) :
    centralDelannoySum u v n = centralWeightedDelannoy (1 : ℝ) u (v - u) n := by
  rw [centralDelannoySum_def, centralWeightedDelannoy_eq_sum_range]
  simp only [one_mul, add_sub_cancel]

private lemma one_sub_X_mul_multichoose_series_sq :
    (1 - PowerSeries.X : ℝ⟦X⟧) *
        (PowerSeries.mk fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) k) ^ 2 = 1 := by
  have h0 : (1 - 4 * PowerSeries.X : ℝ⟦X⟧) *
      (PowerSeries.mk fun n ↦ (n.centralBinom : ℝ)) ^ 2 = 1 := by
    have h := centralWeightedDelannoyDiscSeries_mul_sq (1 : ℝ) 1 0
    have hdisc : centralWeightedDelannoyDiscSeries (1 : ℝ) 1 0 = 1 - 4 * PowerSeries.X := by
      rw [centralWeightedDelannoyDiscSeries_def]
      simp only [mul_one, add_zero, zero_pow two_ne_zero, map_zero, zero_mul]
      rw [show (2 * (2 : ℝ)) = (4 : ℝ) by norm_num, map_ofNat]
    rwa [hdisc, show centralWeightedDelannoySeries (1 : ℝ) 1 0 =
        PowerSeries.mk fun n ↦ (n.centralBinom : ℝ) by
      ext n; rw [coeff_centralWeightedDelannoySeries, centralWeightedDelannoy_def,
        weightedDelannoy_zero_gamma, one_pow, mul_one, one_mul, PowerSeries.coeff_mk,
        ← two_mul, Nat.centralBinom_eq_two_mul_choose]] at h
  have h1 : PowerSeries.rescale (4⁻¹ : ℝ) (1 - 4 * PowerSeries.X : ℝ⟦X⟧) = 1 - PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_rescale]
    rcases n with _ | (_ | n) <;>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have h2 : PowerSeries.rescale (4⁻¹ : ℝ) (PowerSeries.mk fun n ↦ (n.centralBinom : ℝ)) =
      PowerSeries.mk fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) k := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Nat.cast_centralBinom_eq_four_pow_mul_multichoose, inv_pow]
    field_simp [pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)]
  simpa only [map_mul, map_pow, map_one, h1, h2] using congrArg (PowerSeries.rescale (4⁻¹ : ℝ)) h0

/-- **Three-term Legendre--Handa--Mohanty recurrence** for
`PaperLib.Combinatorics.centralDelannoySum`. -/
theorem centralDelannoySum_add_two (u v : ℝ) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * centralDelannoySum u v (n + 2) =
      (2 * (n : ℝ) + 3) * (u + v) * centralDelannoySum u v (n + 1) -
        ((n + 1 : ℕ) : ℝ) * (v - u) ^ 2 * centralDelannoySum u v n := by
  simp only [centralDelannoySum_eq_centralWeightedDelannoy]
  have hrec := centralWeightedDelannoy_recurrence (1 : ℝ) u (v - u) n
  push_cast at hrec ⊢; linear_combination hrec

/-- **Exact binomial-convolution factorization** of `centralDelannoySum` (`0 ≤ u`, `0 ≤ v`). -/
theorem centralDelannoySum_eq_sum_multichoose_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    centralDelannoySum u v n = ∑ j ∈ Finset.range (n + 1),
      (Ring.multichoose (1 / 2 : ℝ) j * ((√v - √u) ^ 2) ^ j) *
        (Ring.multichoose (1 / 2 : ℝ) (n - j) * ((√u + √v) ^ 2) ^ (n - j)) := by
  set r₁ : ℝ := (√u + √v) ^ 2; set r₂ : ℝ := (√v - √u) ^ 2
  set S₀ : ℝ⟦X⟧ := PowerSeries.mk fun k : ℕ ↦ Ring.multichoose (1 / 2 : ℝ) k
  set F : ℝ⟦X⟧ := PowerSeries.rescale r₂ S₀ * PowerSeries.rescale r₁ S₀
  have hsu := Real.sq_sqrt hu; have hsv := Real.sq_sqrt hv
  have hr_sum : r₁ + r₂ = 2 * (u + v) := by dsimp only [r₁, r₂]; nlinarith
  have hr_prod : r₁ * r₂ = (v - u) ^ 2 := by
    have hdiff : (√u + √v) * (√v - √u) = v - u := by nlinarith
    dsimp only [r₁, r₂]; rw [← mul_pow, hdiff]
  have hresc : ∀ r : ℝ,
      (1 - PowerSeries.C r * PowerSeries.X) * (PowerSeries.rescale r S₀) ^ 2 = 1 := fun r ↦ by
    simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale r) one_sub_X_mul_multichoose_series_sq
  set Q : ℝ⟦X⟧ := centralWeightedDelannoyDiscSeries (1 : ℝ) u (v - u)
  have hQ_eq : Q = (1 - PowerSeries.C r₂ * PowerSeries.X) *
      (1 - PowerSeries.C r₁ * PowerSeries.X) := by
    dsimp only [Q]; rw [centralWeightedDelannoyDiscSeries_def]
    rw [show 2 * (2 * (1 : ℝ) * u + (v - u)) = r₂ + r₁ by linarith [hr_sum], map_add,
      show (v - u) ^ 2 = r₂ * r₁ by linarith, map_mul]; ring
  have hQF2 : Q * F ^ 2 = 1 := by
    rw [hQ_eq, show (1 - PowerSeries.C r₂ * PowerSeries.X) *
        (1 - PowerSeries.C r₁ * PowerSeries.X) * F ^ 2 =
      ((1 - PowerSeries.C r₂ * PowerSeries.X) * (PowerSeries.rescale r₂ S₀) ^ 2) *
        ((1 - PowerSeries.C r₁ * PowerSeries.X) * (PowerSeries.rescale r₁ S₀) ^ 2) by
      dsimp only [F]; ring, hresc r₂, hresc r₁, mul_one]
  have hF_coeff : ∀ m : ℕ, PowerSeries.coeff m F = ∑ j ∈ Finset.range (m + 1),
      (Ring.multichoose (1 / 2 : ℝ) j * r₂ ^ j) *
        (Ring.multichoose (1 / 2 : ℝ) (m - j) * r₁ ^ (m - j)) := fun m ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [PowerSeries.coeff_rescale, S₀, mul_comm]
  have hQ0 : PowerSeries.constantCoeff Q = 1 :=
    constantCoeff_centralWeightedDelannoyDiscSeries (1 : ℝ) u (v - u)
  have hP : PowerSeries.posSqrt Q * F = 1 :=
    PowerSeries.eq_posSqrt_of_sq_eq (by rw [map_mul, PowerSeries.constantCoeff_posSqrt, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hF_coeff 0]; simp)
      (by rw [mul_pow, PowerSeries.posSqrt_sq hQ0, hQF2]) |>.trans PowerSeries.posSqrt_one
  have hG : PowerSeries.posSqrt Q * centralWeightedDelannoySeries (1 : ℝ) u (v - u) = 1 :=
    posSqrt_centralWeightedDelannoyDiscSeries_mul (1 : ℝ) u (v - u)
  have hFG : centralWeightedDelannoySeries (1 : ℝ) u (v - u) = F := by
    calc centralWeightedDelannoySeries (1 : ℝ) u (v - u)
        = centralWeightedDelannoySeries (1 : ℝ) u (v - u) * (PowerSeries.posSqrt Q * F) := by
            rw [hP, mul_one]
      _ = (PowerSeries.posSqrt Q * centralWeightedDelannoySeries (1 : ℝ) u (v - u)) * F := by ring
      _ = F := by rw [hG, one_mul]
  rw [centralDelannoySum_eq_centralWeightedDelannoy, ← coeff_centralWeightedDelannoySeries, hFG,
    hF_coeff n]

private lemma multichoose_half_bounds (j : ℕ) :
    0 ≤ Ring.multichoose (1 / 2 : ℝ) j ∧ Ring.multichoose (1 / 2 : ℝ) j ≤ 1 := by
  have h := Nat.cast_centralBinom_eq_four_pow_mul_multichoose j
  have h4 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.centralBinom], ?_⟩
  cases j with
  | zero => simp
  | succ j =>
    have hsq : (1 : ℝ) ≤ √(Real.pi * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt
        (by nlinarith [Real.two_le_pi, (by exact_mod_cast Nat.succ_pos j : (1 : ℝ) ≤ ↑(j + 1))])
    nlinarith [(Nat.centralBinom_le_four_pow_div_sqrt_pi_mul (n := j + 1) (Nat.succ_pos j)).trans
      (div_le_self h4.le hsq)]

/-- **Noble's limit theorem for weighted central Delannoy sums** (`0 < u`, `0 < v`). -/
theorem tendsto_sqrt_mul_centralDelannoySum_div_pow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * centralDelannoySum u v n / (√u + √v) ^ (2 * n))
      atTop (𝓝 ((√u + √v) / (2 * √Real.pi * (u * v) ^ (1 / 4 : ℝ)))) := by
  set R : ℝ := (√u + √v) ^ 2; set ρ : ℝ := (√v - √u) ^ 2
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu; have hsv : 0 < √v := Real.sqrt_pos.mpr hv
  have hR : 0 < R := sq_pos_of_pos (add_pos hsu hsv); have hρ : 0 ≤ ρ := sq_nonneg _
  have hR_sub_ρ : R - ρ = 4 * √u * √v := by dsimp only [R, ρ]; ring
  have hρR : ρ < R := by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hsu) hsv]
  let a : ℕ → ℝ := fun n ↦ Ring.multichoose (1 / 2 : ℝ) n * R ^ n
  let b : ℕ → ℝ := fun j ↦ Ring.multichoose (1 / 2 : ℝ) j * ρ ^ j
  have ha_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n / R ^ n) atTop (𝓝 (1 / √Real.pi)) := by
    have hcb : Tendsto (fun n : ℕ ↦ (n.centralBinom : ℝ) / ((4 : ℝ) ^ n / √(Real.pi * (n : ℝ))))
        atTop (𝓝 1) := (isEquivalent_iff_tendsto_one <| by
      filter_upwards [eventually_ge_atTop 1] with n hn; exact div_ne_zero (by positivity)
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn))).ne').mp
      Nat.isEquivalent_centralBinom
    refine (by simpa only [mul_one] using hcb.const_mul (1 / √Real.pi) : Tendsto (fun n : ℕ ↦
      (1 / √Real.pi) * ((n.centralBinom : ℝ) / ((4 : ℝ) ^ n / √(Real.pi * (n : ℝ)))))
      atTop (𝓝 (1 / √Real.pi))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _; dsimp only [a]
    rw [Nat.cast_centralBinom_eq_four_pow_mul_multichoose n, Real.sqrt_mul Real.pi_pos.le]
    field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0), (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (pow_pos hR n).ne']
  have hb_bd : ∀ j : ℕ, |b j| ≤ 1 * ρ ^ j := fun j ↦ by
    dsimp only [b]; rw [abs_mul, abs_of_nonneg (multichoose_half_bounds j).1,
      abs_of_nonneg (pow_nonneg hρ j)]
    exact mul_le_mul_of_nonneg_right (multichoose_half_bounds j).2 (pow_nonneg hρ j)
  have hconv := (tendsto_sqrt_mul_sum_div_pow_of_exists_lt hR zero_le_one hρ hρR ha_lim hb_bd).2
  have htsum : ∑' j : ℕ, b j / R ^ j = (√u + √v) / (2 * (u * v) ^ (1 / 4 : ℝ)) := by
    set x : ℝ := ρ / R
    have hx : x ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
        abs_of_nonneg (div_nonneg hρ hR.le)]; exact (div_lt_one hR).mpr hρR
    have hts : ∑' j : ℕ, Ring.multichoose (1 / 2 : ℝ) j * x ^ j = 1 / (1 - x) ^ (1 / 2 : ℝ) := by
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        ((Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose
          (1 / 2 : ℝ)).hasSum hx).tsum_eq
    have hp4 : (u * v) ^ (1 / 4 : ℝ) = √(√u * √v) := by
      rw [← Real.sqrt_mul hu.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (mul_nonneg hu.le hv.le)]; norm_num
    rw [tsum_congr fun j ↦ (by dsimp only [b, x]; rw [div_pow, mul_div_assoc] :
        b j / R ^ j = Ring.multichoose (1 / 2 : ℝ) j * x ^ j), hts, ← Real.sqrt_eq_rpow,
      show 1 - x = (4 * (√u * √v)) / R by dsimp only [x]; rw [one_sub_div hR.ne', hR_sub_ρ]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_sq (add_pos hsu hsv).le, ← hp4, one_div_div]
  rw [show (1 / √Real.pi) * ∑' j : ℕ, b j / R ^ j =
    (√u + √v) / (2 * √Real.pi * (u * v) ^ (1 / 4 : ℝ)) by rw [htsum]; ring] at hconv
  exact hconv.congr fun n ↦ by rw [centralDelannoySum_eq_sum_multichoose_mul hu.le hv.le n, pow_mul]

/-- **Noble's asymptotic equivalence** for weighted central Delannoy sums (`0 < u`, `0 < v`). -/
theorem isEquivalent_centralDelannoySum {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    centralDelannoySum u v ~[atTop] (fun n : ℕ ↦
      (√u + √v) ^ (2 * n + 1) / (2 * (u * v) ^ (1 / 4 : ℝ) * √(Real.pi * (n : ℝ)))) := by
  have hsu := Real.sqrt_pos.mpr hu; have hsv := Real.sqrt_pos.mpr hv
  have hR : 0 < (√u + √v) ^ 2 := sq_pos_of_pos (add_pos hsu hsv)
  have hc : 0 < (√u + √v) / (2 * √Real.pi * (u * v) ^ (1 / 4 : ℝ)) := by
    have := Real.sqrt_pos.mpr Real.pi_pos; have := Real.rpow_pos_of_pos (mul_pos hu hv) (1 / 4 : ℝ)
    positivity
  refine (isEquivalent_div_sqrt_mul_pow_of_tendsto hc.ne' hR.ne'
    (by simpa only [← pow_mul] using
      tendsto_sqrt_mul_centralDelannoySum_div_pow hu hv)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [← pow_mul, pow_succ, Real.sqrt_mul Real.pi_pos.le]; ring

/-- **Flajolet--Sedgewick central Delannoy asymptotic** for `Nat.delannoyNumber n n`. -/
theorem centralDelannoyNumber_isEquivalent_flajolet_sedgewick :
    (fun n : ℕ ↦ (Nat.delannoyNumber n n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (3 + 2 * √2) ^ n / (2 * √Real.pi * √(3 * √2 - 4) * √(n : ℝ))) := by
  refine ((isEquivalent_centralDelannoySum zero_lt_one (zero_lt_two (α := ℝ))).congr_left
    (Eventually.of_forall fun n ↦
      (centralDelannoySum_one_two_eq_delannoyNumber n).symm)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hb : (1 + √2) ^ 2 = 3 + 2 * √2 := by nlinarith
  have hp : 0 < 3 * √2 - 4 := by
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith : (4 : ℝ) ^ 2 < (3 * √2) ^ 2)]
  have hc : √(3 * √2 - 4) * (1 + √2) = (2 : ℝ) ^ (1 / 4 : ℝ) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt hp.le, hb, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; nlinarith
  rw [Real.sqrt_one, one_mul, pow_succ, pow_mul, hb, Real.sqrt_mul Real.pi_pos.le, ← hc]
  field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', (by positivity : (0 : ℝ) < 1 + √2).ne']

/-! ### Smooth critical-point invariants for bilinear denominators (Pemantle--Wilson / Melczer) -/

/-- Smooth bilinear denominator `H(x, y) = 1 - α * x - β * y - γ * x * y`. -/
def bilinearDenom (α β γ x y : ℝ) : ℝ := 1 - α * x - β * y - γ * x * y

theorem bilinearDenom_def (α β γ x y : ℝ) :
    bilinearDenom α β γ x y = 1 - α * x - β * y - γ * x * y := by unfold bilinearDenom; rfl

@[simp] theorem deriv_bilinearDenom_x (α β γ x₀ y : ℝ) :
    deriv (fun x : ℝ ↦ bilinearDenom α β γ x y) x₀ = -α - γ * y := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - β * y) + (-α - γ * y) * x) (0 + (-α - γ * y) * 1) x₀ :=
    (hasDerivAt_const x₀ (1 - β * y)).add ((hasDerivAt_id x₀).const_mul (-α - γ * y))
  rw [zero_add, mul_one] at hd
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    dsimp only [bilinearDenom]; ring)).deriv

@[simp] theorem deriv_bilinearDenom_y (α β γ x y₀ : ℝ) :
    deriv (fun y : ℝ ↦ bilinearDenom α β γ x y) y₀ = -β - γ * x := by
  rw [show (fun y : ℝ ↦ bilinearDenom α β γ x y) = fun y ↦ bilinearDenom β α γ y x by
    ext y; dsimp only [bilinearDenom]; ring, deriv_bilinearDenom_x]

theorem deriv_bilinearDenom_xx (α β γ x₀ y : ℝ) :
    deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ bilinearDenom α β γ t y) x) x₀ = 0 := by
  simp only [deriv_bilinearDenom_x, deriv_const]

theorem deriv_bilinearDenom_yy (α β γ x y₀ : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ bilinearDenom α β γ x t) y) y₀ = 0 := by
  simp only [deriv_bilinearDenom_y, deriv_const]

theorem deriv_bilinearDenom_xy (α β γ x₀ y₀ : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun x : ℝ ↦ bilinearDenom α β γ x y) x₀) y₀ = -γ := by
  simp only [deriv_bilinearDenom_x]
  have hd : HasDerivAt (fun y : ℝ ↦ -α - γ * y) (0 - γ * 1) y₀ :=
    (hasDerivAt_const y₀ (-α)).sub ((hasDerivAt_id y₀).const_mul γ)
  rw [zero_sub, mul_one] at hd; exact hd.deriv

/-- The `x`-coordinate of the smooth diagonal critical point of
`PaperLib.Combinatorics.bilinearDenom`. -/
noncomputable def bilinearCriticalX (α β γ : ℝ) : ℝ := √(α * β) / (α * (√(α * β) + √(α * β + γ)))

/-- The `y`-coordinate of the smooth diagonal critical point of
`PaperLib.Combinatorics.bilinearDenom`. -/
noncomputable def bilinearCriticalY (α β γ : ℝ) : ℝ := √(α * β) / (β * (√(α * β) + √(α * β + γ)))

theorem bilinearCriticalX_def (α β γ : ℝ) :
    bilinearCriticalX α β γ = √(α * β) / (α * (√(α * β) + √(α * β + γ))) := by
  unfold bilinearCriticalX; rfl

theorem bilinearCriticalY_def (α β γ : ℝ) :
    bilinearCriticalY α β γ = √(α * β) / (β * (√(α * β) + √(α * β + γ))) := by
  unfold bilinearCriticalY; rfl

@[simp] theorem bilinearCriticalX_one_one (γ : ℝ) :
    bilinearCriticalX 1 1 γ = 1 / (1 + √(1 + γ)) := by simp [bilinearCriticalX_def]

@[simp] theorem bilinearCriticalY_one_one (γ : ℝ) :
    bilinearCriticalY 1 1 γ = 1 / (1 + √(1 + γ)) := by simp [bilinearCriticalY_def]

/-- Logarithmic normal derivative `λ = y₀ · ∂_y H(x₀, y₀)` in Melczer's theorem. -/
noncomputable def melczerLambda (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  y₀ * deriv (fun y : ℝ ↦ H x₀ y) y₀

theorem melczerLambda_def (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) :
    melczerLambda H x₀ y₀ = y₀ * deriv (fun y : ℝ ↦ H x₀ y) y₀ := by unfold melczerLambda; rfl

/-- Melczer's normalized smooth diagonal Hessian invariant via `deriv`. -/
noncomputable def melczerHessian (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  2 + (melczerLambda H x₀ y₀)⁻¹ * (x₀ ^ 2 * deriv (fun x ↦ deriv (fun t ↦ H t y₀) x) x₀ -
    2 * x₀ * y₀ * deriv (fun y ↦ deriv (fun x ↦ H x y) x₀) y₀ +
    y₀ ^ 2 * deriv (fun y ↦ deriv (fun t ↦ H x₀ t) y) y₀)

theorem melczerHessian_def (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : melczerHessian H x₀ y₀ =
    2 + (melczerLambda H x₀ y₀)⁻¹ * (x₀ ^ 2 * deriv (fun x ↦ deriv (fun t ↦ H t y₀) x) x₀ -
      2 * x₀ * y₀ * deriv (fun y ↦ deriv (fun x ↦ H x y) x₀) y₀ +
      y₀ ^ 2 * deriv (fun y ↦ deriv (fun t ↦ H x₀ t) y) y₀) := by unfold melczerHessian; rfl

/-- Pemantle--Wilson smooth diagonal Hessian invariant `Q` defined intrinsically via `deriv`. -/
noncomputable def pemantleWilsonQ (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  -(x₀ ^ 2 * deriv (fun x ↦ H x y₀) x₀ ^ 2 *
      (y₀ * deriv (fun y ↦ H x₀ y) y₀ + y₀ ^ 2 * deriv (fun y ↦ deriv (fun t ↦ H x₀ t) y) y₀)) -
    y₀ ^ 2 * deriv (fun y ↦ H x₀ y) y₀ ^ 2 *
      (x₀ * deriv (fun x ↦ H x y₀) x₀ + x₀ ^ 2 * deriv (fun x ↦ deriv (fun t ↦ H t y₀) x) x₀) +
    2 * x₀ ^ 2 * y₀ ^ 2 * deriv (fun x ↦ H x y₀) x₀ * deriv (fun y ↦ H x₀ y) y₀ *
      deriv (fun y ↦ deriv (fun x ↦ H x y) x₀) y₀

theorem pemantleWilsonQ_def (H : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : pemantleWilsonQ H x₀ y₀ =
    -(x₀ ^ 2 * deriv (fun x ↦ H x y₀) x₀ ^ 2 *
        (y₀ * deriv (fun y ↦ H x₀ y) y₀ + y₀ ^ 2 * deriv (fun y ↦ deriv (fun t ↦ H x₀ t) y) y₀)) -
      y₀ ^ 2 * deriv (fun y ↦ H x₀ y) y₀ ^ 2 *
        (x₀ * deriv (fun x ↦ H x y₀) x₀ + x₀ ^ 2 * deriv (fun x ↦ deriv (fun t ↦ H t y₀) x) x₀) +
      2 * x₀ ^ 2 * y₀ ^ 2 * deriv (fun x ↦ H x y₀) x₀ * deriv (fun y ↦ H x₀ y) y₀ *
        deriv (fun y ↦ deriv (fun x ↦ H x y) x₀) y₀ := by unfold pemantleWilsonQ; rfl

/-- At any smooth diagonal critical point (`x₀ H_x = y₀ H_y = λ ≠ 0`), `Q = -λ ^ 3 * ℋ`. -/
theorem pemantleWilsonQ_eq_neg_lambda_cube_mul_hessian {H : ℝ → ℝ → ℝ} {x₀ y₀ : ℝ}
    (hgrad : x₀ * deriv (fun x ↦ H x y₀) x₀ = y₀ * deriv (fun y ↦ H x₀ y) y₀)
    (hlam : melczerLambda H x₀ y₀ ≠ 0) :
    pemantleWilsonQ H x₀ y₀ = -(melczerLambda H x₀ y₀) ^ 3 * melczerHessian H x₀ y₀ := by
  rw [pemantleWilsonQ_def, melczerHessian_def, melczerLambda_def]; rw [melczerLambda_def] at hlam
  set lam := y₀ * deriv (fun y ↦ H x₀ y) y₀; field_simp [hlam]; linear_combination
    -(x₀ * deriv (fun x ↦ H x y₀) x₀ + lam) *
      (lam + y₀ ^ 2 * deriv (fun y ↦ deriv (fun t ↦ H x₀ t) y) y₀) * hgrad - lam ^ 2 * hgrad +
    2 * x₀ * y₀ * lam * deriv (fun y ↦ deriv (fun x ↦ H x y) x₀) y₀ * hgrad

section BilinearInvariants
variable {α β γ : ℝ}
private lemma bilinear_ne (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    √(α * β) + √(α * β + γ) ≠ 0 :=
  (add_pos (Real.sqrt_pos.mpr (mul_pos hα hβ)) (Real.sqrt_pos.mpr hγ)).ne'

/-- The diagonal critical point lies on `bilinearDenom α β γ x y = 0`. -/
theorem bilinearDenom_critical_eq_zero (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    bilinearDenom α β γ (bilinearCriticalX α β γ) (bilinearCriticalY α β γ) = 0 := by
  rw [bilinearDenom_def, bilinearCriticalX_def, bilinearCriticalY_def]
  have := Real.sq_sqrt (mul_pos hα hβ).le; have := Real.sq_sqrt hγ.le
  field_simp [hα.ne', hβ.ne', bilinear_ne hα hβ hγ]; nlinarith

/-- The diagonal critical point satisfies `x₀ * ∂_x H(x₀, y₀) = y₀ * ∂_y H(x₀, y₀)`. -/
theorem bilinearCritical_eq_diagonal_grad (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    bilinearCriticalX α β γ * deriv (fun x ↦ bilinearDenom α β γ x (bilinearCriticalY α β γ))
        (bilinearCriticalX α β γ) =
      bilinearCriticalY α β γ * deriv (fun y ↦ bilinearDenom α β γ (bilinearCriticalX α β γ) y)
        (bilinearCriticalY α β γ) := by
  simp only [deriv_bilinearDenom_x, deriv_bilinearDenom_y, bilinearCriticalX_def,
    bilinearCriticalY_def]; field_simp [hα.ne', hβ.ne', bilinear_ne hα hβ hγ]

/-- At the smooth diagonal critical point, `(x₀ * y₀)⁻¹ = (√(α * β) + √(α * β + γ)) ^ 2`. -/
theorem bilinearCritical_inv_prod (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    (bilinearCriticalX α β γ * bilinearCriticalY α β γ)⁻¹ = (√(α * β) + √(α * β + γ)) ^ 2 := by
  rw [bilinearCriticalX_def, bilinearCriticalY_def]
  have hs := Real.sqrt_pos.mpr (mul_pos hα hβ); have := Real.sq_sqrt (mul_pos hα hβ).le
  field_simp [hα.ne', hβ.ne', hs.ne', bilinear_ne hα hβ hγ]; nlinarith

/-- Evaluation of `melczerLambda` for `bilinearDenom` at its diagonal critical point. -/
theorem melczerLambda_bilinearDenom (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    melczerLambda (bilinearDenom α β γ) (bilinearCriticalX α β γ) (bilinearCriticalY α β γ) =
      -√(α * β + γ) / (√(α * β) + √(α * β + γ)) := by
  rw [melczerLambda_def, deriv_bilinearDenom_y, bilinearCriticalX_def, bilinearCriticalY_def]
  have := Real.sq_sqrt (mul_pos hα hβ).le; have := Real.sq_sqrt hγ.le
  field_simp [hα.ne', hβ.ne', bilinear_ne hα hβ hγ]; nlinarith

/-- Evaluation of `melczerHessian` for `bilinearDenom` at its diagonal critical point. -/
theorem melczerHessian_bilinearDenom (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    melczerHessian (bilinearDenom α β γ) (bilinearCriticalX α β γ) (bilinearCriticalY α β γ) =
      2 * √(α * β) / √(α * β + γ) := by
  rw [melczerHessian_def, melczerLambda_bilinearDenom hα hβ hγ, deriv_bilinearDenom_xx,
    deriv_bilinearDenom_yy, deriv_bilinearDenom_xy, bilinearCriticalX_def, bilinearCriticalY_def]
  set s : ℝ := √(α * β); set w : ℝ := √(α * β + γ)
  have hs2 : s ^ 2 = α * β := Real.sq_sqrt (mul_pos hα hβ).le
  have hw2 : w ^ 2 = α * β + γ := Real.sq_sqrt hγ.le; have hw : 0 < w := Real.sqrt_pos.mpr hγ
  have hsw : s + w ≠ 0 := bilinear_ne hα hβ hγ
  rw [show (s / (α * (s + w))) ^ 2 * 0 - 2 * (s / (α * (s + w))) * (s / (β * (s + w))) * (-γ) +
      (s / (β * (s + w))) ^ 2 * 0 = 2 * (s / (α * (s + w)) * (s / (β * (s + w)))) * γ by ring,
    show s / (α * (s + w)) * (s / (β * (s + w))) = 1 / (s + w) ^ 2 by
      field_simp [hα.ne', hβ.ne', hsw]; rw [hs2], show γ = w ^ 2 - s ^ 2 by linarith]
  field_simp [hw.ne', hsw]; ring

/-- Specialization of `melczerHessian_bilinearDenom` to `α = β = 1`: `ℋ = 2 / √(1 + γ)`. -/
theorem melczerHessian_bilinearDenom_one_one (hγ : 0 < 1 + γ) :
    melczerHessian (bilinearDenom 1 1 γ) (1 / (1 + √(1 + γ))) (1 / (1 + √(1 + γ))) =
      2 / √(1 + γ) := by
  simpa using melczerHessian_bilinearDenom zero_lt_one zero_lt_one (by simpa using hγ)

/-- Evaluation of `pemantleWilsonQ` for `bilinearDenom` at its diagonal critical point. -/
theorem pemantleWilsonQ_bilinearDenom (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    pemantleWilsonQ (bilinearDenom α β γ) (bilinearCriticalX α β γ) (bilinearCriticalY α β γ) =
      2 * √(α * β) * (α * β + γ) / (√(α * β) + √(α * β + γ)) ^ 3 := by
  have hw : 0 < √(α * β + γ) := Real.sqrt_pos.mpr hγ; have hsw := bilinear_ne hα hβ hγ
  have hlam : melczerLambda (bilinearDenom α β γ) (bilinearCriticalX α β γ)
      (bilinearCriticalY α β γ) ≠ 0 := by
    rw [melczerLambda_bilinearDenom hα hβ hγ]; exact div_ne_zero (neg_ne_zero.mpr hw.ne') hsw
  rw [pemantleWilsonQ_eq_neg_lambda_cube_mul_hessian (bilinearCritical_eq_diagonal_grad hα hβ hγ)
    hlam, melczerLambda_bilinearDenom hα hβ hγ, melczerHessian_bilinearDenom hα hβ hγ]
  have := Real.sq_sqrt hγ.le; field_simp [hw.ne', hsw]; nlinarith

/-- **Melczer--Noble constant identity** for numerator `1` and `bilinearDenom α β γ`. -/
theorem melczer_leading_const_eq_noble (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < α * β + γ) :
    (1 / √(2 * Real.pi)) *
        (1 / √(melczerHessian (bilinearDenom α β γ)
          (bilinearCriticalX α β γ) (bilinearCriticalY α β γ))) *
        (-1 / melczerLambda (bilinearDenom α β γ)
          (bilinearCriticalX α β γ) (bilinearCriticalY α β γ)) =
      (√(α * β) + √(α * β + γ)) / (2 * √Real.pi * ((α * β) * (α * β + γ)) ^ (1 / 4 : ℝ)) := by
  rw [melczerHessian_bilinearDenom hα hβ hγ, melczerLambda_bilinearDenom hα hβ hγ]
  set u : ℝ := α * β; set v : ℝ := α * β + γ; have hu : 0 < u := mul_pos hα hβ
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu; have hsv : 0 < √v := Real.sqrt_pos.mpr hγ
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two,
    show (u * v) ^ (1 / 4 : ℝ) = √(√u) * √(√v) by
      rw [← Real.sqrt_mul hsu.le, ← Real.sqrt_mul hu.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (mul_nonneg hu.le hγ.le)]; norm_num, Real.sqrt_mul zero_le_two]
  have := Real.mul_self_sqrt zero_le_two; have := Real.mul_self_sqrt hsv.le
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr hsu).ne', (Real.sqrt_pos.mpr hsv).ne', hsv.ne', (add_pos hsu hsv).ne']
  nlinarith
end BilinearInvariants

/-! ### Concrete evaluations and non-vacuity witnesses -/

/-- Non-vacuity and sharpness witnesses for `centralDelannoySum` and smooth invariants. -/
private theorem weighted_delannoy_asymptotics_witnesses :
    centralDelannoySum 1 2 2 = 13 ∧
      bilinearDenom 1 1 1 (bilinearCriticalX 1 1 1) (bilinearCriticalY 1 1 1) = 0 ∧
      bilinearDenom 1 1 1 0 0 ≠ 0 ∧
      melczerHessian (bilinearDenom 1 1 1) (1 / (1 + √2)) (1 / (1 + √2)) = √2 ∧
      0 < pemantleWilsonQ (bilinearDenom 1 1 1)
        (bilinearCriticalX 1 1 1) (bilinearCriticalY 1 1 1) := by
  refine ⟨?_, bilinearDenom_critical_eq_zero zero_lt_one zero_lt_one (by norm_num),
    by simp [bilinearDenom_def], ?_, ?_⟩
  · rw [← centralDelannoySum_one_two_eq_delannoyNumber, Nat.delannoyNumber_two_two]; norm_num
  · have h := melczerHessian_bilinearDenom_one_one (γ := 1) (by norm_num)
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at h; rw [h]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; exact (Real.sq_sqrt zero_le_two).symm
  · rw [pemantleWilsonQ_bilinearDenom zero_lt_one zero_lt_one (by norm_num)]
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 * 1 + 1); positivity

end PaperLib.Combinatorics

end
