module

public import PaperLib.MeasureTheory.Geometric.SeparatedNested.PrefixMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Liu--Qu--Yao Hausdorff Dimension Lower Bound for Separated Nested Structures

Hausdorff dimension lower bounds for general Separated Nested Structures (SNS) in $\mathbb{R}$
following Proposition 5.7 of Liu--Qu--Yao (2022).

Given a separated nested structure $\mathcal{I}$ satisfying an exponential length lower bound
$|I| \ge C w^n$ ($0 < w < 1$, $C > 0$) and uniform descendant comparability
$\#\{J \in \mathcal{I}_{n+k} : J \subseteq I\} \le C' \#\{J \in \mathcal{I}_{n+k} :
J \subseteq I'\}$ ($C' \ge 1$), applying the Mass Distribution Principle
`Dynamics.le_dimH_of_forall_ediam_le` to `MeasureTheory.exists_sns_pushforward_measure` yields
$$\mathrm{ofReal}\left(\liminf_{n \to \infty}
  \frac{\log \#\mathcal{I}_n}{-n \log w}\right) \le \dim_{\mathrm{H}} E(\mathcal{I}),$$
along with $\mathbb{R}$-valued, metric-diameter, and endpoint-span formulations.

## Main declarations

- `MeasureTheory.dimH_snsLimitSet_ge`, `MeasureTheory.toReal_dimH_snsLimitSet_ge`
- `MeasureTheory.dimH_snsLimitSet_ge_of_diam`,
  `MeasureTheory.dimH_snsLimitSet_ge_of_sSup_sub_sInf`
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal Topology

private theorem dimH_snsLimitSet_ge_of_lt_liminf {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ)
    {w C C' : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ (volume I).toReal)
    (hC' : 1 ≤ C')
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ))
    {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < Filter.liminf (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop) :
    ENNReal.ofReal s ≤ dimH (snsLimitSet ℐ) := by
  have hlogw_neg : Real.log w < 0 := Real.log_neg hw.1 hw.2
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    rcases n with _ | n
    · simp
    · have hcard_pos : (1 : ℝ) ≤ ((ℐ (n + 1)).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (hℐ.finite (n + 1))).mpr (hℐ.nonempty (n + 1))
      have hden_pos : 0 < -((n + 1 : ℕ) : ℝ) * Real.log w := by
        have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        nlinarith
      exact div_nonneg (Real.log_nonneg hcard_pos) hden_pos.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hs_lt hbdd)
  let N₁ : ℕ := max 1 N₀
  have hN₁_pos : 1 ≤ N₁ := le_max_left _ _
  have hN₁_bound : ∀ n : ℕ, N₁ ≤ n → (1 : ℝ) / ((ℐ n).ncard : ℝ) ≤ (w ^ n) ^ s := fun n hn ↦ by
    have hn_ge_1 : 1 ≤ n := hN₁_pos.trans hn
    have hs_n := hN₀ n ((le_max_right 1 N₀).trans hn)
    have hden_pos : 0 < -(n : ℝ) * Real.log w := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge_1
      nlinarith
    have hmul_lt : s * (-(n : ℝ) * Real.log w) < Real.log ((ℐ n).ncard : ℝ) :=
      (lt_div_iff₀ hden_pos).mp hs_n
    have hw_pow_pos : 0 < (w ^ n) ^ s := Real.rpow_pos_of_pos (pow_pos hw.1 n) s
    have hcard_pos : (0 : ℝ) < ((ℐ n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (hℐ.finite n)).mpr (hℐ.nonempty n)
    have hlog_eq : Real.log (((w ^ n) ^ s)⁻¹) = s * (-(n : ℝ) * Real.log w) := by
      rw [Real.log_inv, Real.log_rpow (pow_pos hw.1 n), Real.log_pow]
      ring
    have hexp_lt : ((w ^ n) ^ s)⁻¹ < ((ℐ n).ncard : ℝ) := by
      rw [← hlog_eq] at hmul_lt
      exact (Real.log_lt_log_iff (inv_pos.mpr hw_pow_pos) hcard_pos).mp hmul_lt
    rw [div_le_iff₀ hcard_pos, mul_comm]
    exact (inv_le_iff_one_le_mul₀ hw_pow_pos).mp hexp_lt.le
  have hvol : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ n, 0 < (volume J).toReal := fun n hn J hJ ↦
    lt_of_lt_of_le (mul_pos hC (pow_pos hw.1 n)) (hlen n hn J hJ)
  obtain ⟨p, hp_nonneg, hp_sum, hp_child, hp_le⟩ := exists_sns_ultrafilter_weights hℐ hvol hbal
  obtain ⟨μ, hμ_ne, hμ_bound⟩ :=
    exists_sns_pushforward_measure hℐ p hp_nonneg hp_sum hp_child hp_le
  let M₀_real : ℝ := 2 * C' * (C * w)⁻¹ ^ s
  have hM₀_pos : 0 < M₀_real :=
    mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hC'))
      (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hC hw.1)) s)
  let M₀ : ℝ≥0 := Real.toNNReal M₀_real
  have hM₀_ne : M₀ ≠ 0 := (Real.toNNReal_pos.mpr hM₀_pos).ne'
  have hM₀_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal M₀_real := by
    rw [← Real.coe_toNNReal M₀_real hM₀_pos.le]; exact ENNReal.ofReal_coe_nnreal.symm
  let ε₀ : ℝ≥0∞ := ENNReal.ofReal (C * w ^ (N₁ + 1))
  have hε₀_pos : 0 < ε₀ := ENNReal.ofReal_pos.mpr (mul_pos hC (pow_pos hw.1 (N₁ + 1)))
  refine Dynamics.le_dimH_of_forall_ediam_le hs_pos.le μ hμ_ne hM₀_ne hε₀_pos fun U hU ↦ ?_
  rcases eq_zero_or_pos (Metric.ediam U) with hd0 | hd_pos
  · have hle_m : ∀ m : ℕ, N₁ ≤ m → μ U ≤ 2 * ENNReal.ofReal (C' * (w ^ s) ^ m) := fun m hm ↦ by
      have hm1 : 1 ≤ m := hN₁_pos.trans hm
      have hUlt : Metric.ediam U < ENNReal.ofReal (C * w ^ m) := by
        rw [hd0]; exact ENNReal.ofReal_pos.mpr (mul_pos hC (pow_pos hw.1 m))
      have h1 := hμ_bound U m (C * w ^ m) hm1 (mul_pos hC (pow_pos hw.1 m)) (hlen m hm1) hUlt
      have h2 : C' / ((ℐ m).ncard : ℝ) ≤ C' * (w ^ s) ^ m := by
        rw [div_eq_mul_inv, ← one_div]
        have hrpow_eq : (w ^ m) ^ s = (w ^ s) ^ m := by
          rw [← Real.rpow_natCast w m, ← Real.rpow_mul hw.1.le, mul_comm,
            Real.rpow_mul hw.1.le, Real.rpow_natCast]
        rw [← hrpow_eq]
        exact mul_le_mul_of_nonneg_left (hN₁_bound m hm) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h2) (by norm_num))
    have htend : Tendsto (fun m : ℕ ↦ 2 * ENNReal.ofReal (C' * (w ^ s) ^ m)) atTop (𝓝 0) := by
      have hws_lt : w ^ s < 1 := Real.rpow_lt_one hw.1.le hw.2 hs_pos
      have htend_real : Tendsto (fun m : ℕ ↦ C' * (w ^ s) ^ m) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hw.1.le s) hws_lt).const_mul C'
      have htend_enn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C' * (w ^ s) ^ m)) atTop (𝓝 0) :=
        by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend_real
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_enn (Or.inr ENNReal.ofNat_ne_top)
    have hμ0 : μ U = 0 := nonpos_iff_eq_zero.mp
      (ge_of_tendsto htend (eventually_atTop.mpr ⟨N₁, hle_m⟩))
    rw [hμ0]; exact zero_le
  · have hne_top : Metric.ediam U ≠ ⊤ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
    let d := (Metric.ediam U).toReal
    have hd_rpos : 0 < d := ENNReal.toReal_pos hd_pos.ne' hne_top
    have hd_le : d ≤ C * w ^ (N₁ + 1) :=
      ENNReal.toReal_le_of_le_ofReal (mul_pos hC (pow_pos hw.1 (N₁ + 1))).le hU
    have hd_lt : d < C * w ^ N₁ := hd_le.trans_lt (by
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_right (mul_pos hC (pow_pos hw.1 N₁)) hw.2)
    obtain ⟨m, hm_ge, hm_le, hm_lt⟩ := exists_sns_gap_bracket_pow hw hd_rpos hd_lt
    have hm1 : 1 ≤ m := hN₁_pos.trans hm_ge
    have hUlt : Metric.ediam U < ENNReal.ofReal (C * w ^ m) := by
      rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hC (pow_pos hw.1 m))).mpr hm_lt
    have h1 := hμ_bound U m (C * w ^ m) hm1 (mul_pos hC (pow_pos hw.1 m)) (hlen m hm1) hUlt
    have hwm_le : w ^ m ≤ (C * w)⁻¹ * d := by
      have hCw_pos : 0 < C * w := mul_pos hC hw.1
      have heq : (C * w) * w ^ m = C * w ^ (m + 1) := by rw [pow_succ]; ring
      rw [le_inv_mul_iff₀ hCw_pos, heq]
      exact hm_le
    have hreal : 2 * (C' / ((ℐ m).ncard : ℝ)) ≤ M₀_real * d ^ s := by
      have h2C'_pos : 0 ≤ 2 * C' := by linarith
      calc
        2 * (C' / ((ℐ m).ncard : ℝ))
            = 2 * C' * (1 / ((ℐ m).ncard : ℝ)) := by ring
        _ ≤ 2 * C' * (w ^ m) ^ s :=
          mul_le_mul_of_nonneg_left (hN₁_bound m hm_ge) h2C'_pos
        _ ≤ 2 * C' * ((C * w)⁻¹ * d) ^ s :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (pow_nonneg hw.1.le m) hwm_le hs_pos.le) h2C'_pos
        _ = M₀_real * d ^ s := by
          rw [Real.mul_rpow (inv_nonneg.mpr (mul_pos hC hw.1).le) hd_rpos.le]
          dsimp only [M₀_real]; ring
    calc
      μ U ≤ 2 * ENNReal.ofReal (C' / ((ℐ m).ncard : ℝ)) := h1
      _ = ENNReal.ofReal (2 * (C' / ((ℐ m).ncard : ℝ))) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (M₀_real * d ^ s) := ENNReal.ofReal_le_ofReal hreal
      _ = (M₀ : ℝ≥0∞) * Metric.ediam U ^ s := by
        rw [ENNReal.ofReal_mul hM₀_pos.le, ← hM₀_coe,
          ← ENNReal.ofReal_rpow_of_pos hd_rpos, ENNReal.ofReal_toReal hne_top]

section DimensionLowerBound

/-- **Liu--Qu--Yao Hausdorff dimension lower bound for Separated Nested Structures**:
if $\mathcal{I}$ is a separated nested structure satisfying $|I| \ge C w^n$ for all $n \ge 1$ and
$I \in \mathcal{I}_n$ ($w \in (0, 1)$, $C > 0$) and uniform descendant balance
$\#\{J \in \mathcal{I}_{n+k} : J \subseteq I\} \le C' \#\{J \in \mathcal{I}_{n+k} :
J \subseteq I'\}$ for all $n, k \ge 1$ and $I, I' \in \mathcal{I}_n$ ($C' \ge 1$), then
$$\mathrm{ofReal}\left(\liminf_{n \to \infty}
  \frac{\log \#\mathcal{I}_n}{-n \log w}\right) \le \dim_{\mathrm{H}} E(\mathcal{I}).$$ -/
theorem dimH_snsLimitSet_ge {ℐ : ℕ → Set (Set ℝ)} (hℐ : IsSeparatedNestedStructure ℐ)
    {w C C' : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ (volume I).toReal)
    (hC' : 1 ≤ C')
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ)) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop) ≤
      dimH (snsLimitSet ℐ) := by
  set L := Filter.liminf (fun n : ℕ ↦
    Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop
  rcases le_or_gt L 0 with hL | hL
  · rw [ENNReal.ofReal_of_nonpos hL]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ x) with hx0 | hx_pos
    · rw [← hx0]; exact bot_le
    · have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
      have hx_real_pos : 0 < x.toReal := ENNReal.toReal_pos hx_pos.ne' hx_ne
      have hx_lt : x.toReal < L := by
        rw [← ENNReal.ofReal_toReal hx_ne] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hL).mp hx
      have hle := dimH_snsLimitSet_ge_of_lt_liminf hℐ hw hC hlen hC' hbal hx_real_pos hx_lt
      rwa [ENNReal.ofReal_toReal hx_ne] at hle

/-- Real-valued ($\mathbb{R}$) Liu--Qu--Yao Hausdorff dimension lower bound for Separated Nested
Structures (using $\dim_{\mathrm{H}} E(\mathcal{I}) \le 1 < \infty$). -/
theorem toReal_dimH_snsLimitSet_ge {ℐ : ℕ → Set (Set ℝ)} (hℐ : IsSeparatedNestedStructure ℐ)
    {w C C' : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ (volume I).toReal)
    (hC' : 1 ≤ C')
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ)) :
    Filter.liminf (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop ≤
      (dimH (snsLimitSet ℐ)).toReal := by
  have hne_top : dimH (snsLimitSet ℐ) ≠ ⊤ :=
    ((Dynamics.dimH_le_one (snsLimitSet ℐ)).trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
    (dimH_snsLimitSet_ge hℐ hw hC hlen hC' hbal)

/-- Diameter-form Liu--Qu--Yao Hausdorff dimension lower bound for Separated Nested Structures. -/
theorem dimH_snsLimitSet_ge_of_diam {ℐ : ℕ → Set (Set ℝ)} (hℐ : IsSeparatedNestedStructure ℐ)
    {w C C' : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I)
    (hC' : 1 ≤ C')
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ)) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop) ≤
      dimH (snsLimitSet ℐ) :=
  dimH_snsLimitSet_ge hℐ hw hC
    (fun n hn I hI ↦ (hlen n hn I hI).trans_eq (hℐ.volume_toReal_eq_diam hI).symm)
    hC' hbal

/-- Endpoint-span (`sSup I - sInf I`) Liu--Qu--Yao Hausdorff dimension lower bound for Separated
Nested Structures. -/
theorem dimH_snsLimitSet_ge_of_sSup_sub_sInf {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ)
    {w C C' : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ sSup I - sInf I)
    (hC' : 1 ≤ C')
    (hbal : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ((ℐ (n + k) ∩ Set.powerset I).ncard : ℝ) ≤
        C' * ((ℐ (n + k) ∩ Set.powerset I').ncard : ℝ)) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) Filter.atTop) ≤
      dimH (snsLimitSet ℐ) :=
  dimH_snsLimitSet_ge hℐ hw hC
    (fun n hn I hI ↦ (hlen n hn I hI).trans_eq (hℐ.volume_toReal_eq_sSup_sub_sInf hI).symm)
    hC' hbal

end DimensionLowerBound

end MeasureTheory
