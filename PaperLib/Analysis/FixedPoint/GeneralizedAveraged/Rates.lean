module

public import PaperLib.Analysis.FixedPoint.GeneralizedAveraged.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Averaged Operators: Picard Convergence Rates and Hölder Regularity

This module develops local and global Picard iteration convergence theory for $(\gamma, \mu)$-
generalized averaged nonexpansive (GAN) operators on normed and Banach spaces under standard
Lean axioms, complementing
`PaperLib/Analysis/FixedPoint/GeneralizedAveraged/Defs.lean`.

## Main declarations

- Local rates (`\label{thm:gan-local-rate}`):
  `PaperLib.GeneralizedAveraged.tendsto_iterate_fixedPt_of_lipschitzWith_one`,
  `PaperLib.GeneralizedAveraged.isLittleO_one_div_of_summable_antitone`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.summable_norm_iterate_sub_rpow`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.tsum_norm_iterate_sub_rpow_le`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.isLittleO_norm_iterate_sub`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.tendsto_iterate_and_isLittleO`.
- Threshold $\gamma = 1$, tails, and $\gamma \in (0, 1)$ (`\label{thm:gan-gamma1-and-fp}`):
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.norm_iterate_sub_le_and_ge_of_tendsto`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.norm_iterate_sub_le_and_ge`,
  `PaperLib.GeneralizedAveraged.isLittleO_tsum_tail_of_isLittleO_rpow`
  (with a private $\alpha = 1$ divergence witness),
  `PaperLib.GeneralizedAveraged.IsFPContractive.tendsto_iterate_finite_or_geom`,
  `PaperLib.GeneralizedAveraged.IsFPContractive.infDist_iterate_le`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.tendsto_iterate_finite_or_geom`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.isLittleO_iterate_sub_fixedPt_of_lt_one`.
- Hölder regularity and global rates (`\label{def:holder-regular}`,
  `\label{prop:fp-contractive-hr}`, `\label{lem:gan-bly-scalar}`,
  `\label{prop:gan-distance-recurrence}`, `\label{thm:gan-hr-global-rate}`):
  `PaperLib.GeneralizedAveraged.IsHolderRegular`,
  `PaperLib.GeneralizedAveraged.isHolderRegular_def`,
  `PaperLib.GeneralizedAveraged.isHolderRegular_iff`,
  `PaperLib.GeneralizedAveraged.IsHolderRegular.pos_exp`,
  `PaperLib.GeneralizedAveraged.IsHolderRegular.pos_const`,
  `PaperLib.GeneralizedAveraged.IsHolderRegular.nonempty_fixedPoints`,
  `PaperLib.GeneralizedAveraged.IsHolderRegular.ineq`,
  `PaperLib.GeneralizedAveraged.IsHolderRegular.mono_const`,
  `PaperLib.GeneralizedAveraged.IsFPContractive.isHolderRegular_one`,
  `PaperLib.GeneralizedAveraged.le_rpow_inv_of_succ_le`,
  `PaperLib.GeneralizedAveraged.le_rpow_inv_sum_of_succ_le`,
  `PaperLib.GeneralizedAveraged.rpow_le_of_succ_rpow_le`,
  `PaperLib.GeneralizedAveraged.tendsto_iterate_of_infDist_rpow_le`,
  `PaperLib.GeneralizedAveraged.IsGeneralizedAveraged.tendsto_iterate_of_isHolderRegular`, and
  separation witnesses (`PaperLib.GeneralizedAveraged.isHolderRegular_id`,
  `PaperLib.GeneralizedAveraged.isHolderRegular_half_smul_id`,
  `PaperLib.GeneralizedAveraged.isHolderRegular_max_zero`,
  `PaperLib.GeneralizedAveraged.not_isFPContractive_max_zero`,
  `PaperLib.GeneralizedAveraged.not_isHolderRegular_softThreshold`,
  `PaperLib.GeneralizedAveraged.isHolderRegular_sub_cube`,
  `PaperLib.GeneralizedAveraged.not_isHolderRegular_sub_cube`).

## References

* Heinz H. Bauschke, Yunier Bello Cruz, T. T. A. Nghia, H. Phan, and Xian-Fu Wang, *The rate of
  linear convergence of the Douglas–Rachford algorithm for subspaces is the cosine of the
  Friedrichs angle*, J. Approx. Theory **185** (2014), 63–79, `doi:10.1016/j.jat.2014.06.002`.
* B. He and Xiao-Ming Yuan, *On the convergence rate of Douglas–Rachford operator splitting
  method*, Math. Program. **153** (2015), 715–722, `doi:10.1007/s10107-014-0805-x`.
* H. Phan, *Linear convergence of the Douglas–Rachford method for two closed sets*, Optimization
  **65** (2016), 369–385, `doi:10.1080/02331934.2015.1051532`.
* Heinz H. Bauschke and D. Noll, *On the local convergence of the Douglas–Rachford algorithm*,
  Arch. Math. **102** (2014), 589–600, `doi:10.1007/s00013-014-0652-2`.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University
  Press, 1990, `doi:10.1017/cbo9780511526152`.
-/

public section

namespace PaperLib.GeneralizedAveraged

open Asymptotics Filter Topology

/-! ### Local Convergence, Davis's Lemma, and Residual Rates -/

section LocalRates

private lemma isFejerMonotone_iterate_of_lipschitzWith_one {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} (hT : LipschitzWith 1 T) (x₀ : E) :
    Metric.IsFejerMonotone (Function.fixedPoints T) (fun k ↦ T^[k] x₀) := by
  refine Metric.isFejerMonotone_iff.mpr fun z hz k ↦ ?_
  have hz_eq : T z = z := hz
  simpa only [Function.iterate_succ_apply', hz_eq, NNReal.coe_one, one_mul] using
    hT.dist_le_mul (T^[k] x₀) z

private lemma fixedPt_of_tendsto_iterate {E : Type*} [NormedAddCommGroup E] {T : E → E}
    (hT : Continuous T) {x₀ xStar : E} (hx : Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar)) :
    xStar ∈ Function.fixedPoints T :=
  tendsto_nhds_unique ((hT.tendsto xStar).comp hx)
    ((hx.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      rw [Function.comp_apply, Function.comp_apply, Function.iterate_succ_apply'])

/-- **Proper-space Picard convergence**: if $T : E \to E$ is $1$-Lipschitz on a proper normed space
with $\mathrm{Fix}(T) \neq \emptyset$ and $T^{k+1}(x_0) - T^k(x_0) \to 0$, then $(T^k(x_0))$
converges in norm to a fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem tendsto_iterate_fixedPt_of_lipschitzWith_one {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {T : E → E} (hT : LipschitzWith 1 T)
    (hfix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun k ↦ T^[k + 1] x₀ - T^[k] x₀) atTop (𝓝 0)) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) := by
  obtain ⟨xHat, hxHat⟩ := hfix
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith_one hT x₀
  obtain ⟨xStar, -, φ, hφ, hsub⟩ :=
    (isCompact_closedBall xHat (dist x₀ xHat)).tendsto_subseq fun k ↦
      hfejer.dist_le_of_le hxHat (Nat.zero_le k)
  have hT_sub : Tendsto (fun j ↦ T (T^[φ j] x₀)) atTop (𝓝 (T xStar)) :=
    (hT.continuous.tendsto xStar).comp hsub
  have hsucc_sub : Tendsto (fun j ↦ T (T^[φ j] x₀)) atTop (𝓝 xStar) := by
    have hadd := hsub.add (hreg.comp hφ.tendsto_atTop); rw [add_zero] at hadd
    exact hadd.congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [Function.iterate_succ_apply', add_sub_cancel]
  have hxStar : xStar ∈ Function.fixedPoints T := tendsto_nhds_unique hT_sub hsucc_sub
  obtain ⟨l, -, hl⟩ := hfejer.exists_tendsto_dist hxStar
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hsub)
  rw [hl0] at hl
  exact ⟨xStar, hxStar, tendsto_iff_dist_tendsto_zero.mpr hl⟩

/-- **Davis's lemma for weighted antitone summable sequences**: if $0 \le a_k$, $0 \le b_k$, $b$ is
antitone, $a_k \ge \varepsilon > 0$ uniformly, and $\sum_{k=0}^\infty a_k b_k < \infty$, then
$b_k = o(1/k)$ as $k \to \infty$. -/
theorem isLittleO_one_div_of_summable_antitone {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hb_anti : Antitone b)
    (hε : ∃ ε > 0, ∀ k, ε ≤ a k) (hsum : Summable (fun k ↦ a k * b k)) :
    b =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  obtain ⟨ε, hε0, hε_le⟩ := hε
  have hkb : Tendsto (fun k : ℕ ↦ (k : ℝ) * b k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
      hsum.hasSum.tendsto_sum_nat.cauchySeq (ε * η / 2) (by positivity)
    refine ⟨max (2 * N) 1, fun k hk ↦ ?_⟩
    set m := k / 2
    have hcard : (k : ℝ) ≤ 2 * ((k + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k + 1 - m))
    have hsum_low :
        ((k + 1 - m : ℕ) : ℝ) * (ε * b k) ≤ ∑ j ∈ Finset.Ico m (k + 1), a j * b j := by
      rw [show ((k + 1 - m : ℕ) : ℝ) * (ε * b k) = ∑ _j ∈ Finset.Ico m (k + 1), ε * b k by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul (hε_le j) (hb_anti (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)) (hb k) (ha j)
    have hdist : |(∑ j ∈ Finset.range (k + 1), a j * b j) - ∑ j ∈ Finset.range m, a j * b j| <
        ε * η / 2 := by simpa only [Real.dist_eq] using hN (k + 1) (by omega) m (by omega)
    rw [← Finset.sum_Ico_eq_sub _ (by omega : m ≤ k + 1)] at hdist
    have hkb_mul : ε * ((k : ℝ) * b k) < ε * η := by
      have h1 : (k : ℝ) * (ε * b k) ≤ 2 * (((k + 1 - m : ℕ) : ℝ) * (ε * b k)) :=
        (mul_le_mul_of_nonneg_right hcard (mul_nonneg hε0.le (hb k))).trans_eq (mul_assoc ..)
      rw [mul_left_comm]; linarith [(le_abs_self _).trans_lt hdist]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (hb k))]
    exact lt_of_mul_lt_mul_left hkb_mul hε0.le
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa only [one_div, div_inv_eq_mul, mul_comm] using hkb
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk hdiv
    exfalso; exact (one_div_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k)).ne' hdiv

private lemma sum_range_norm_iterate_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    {xHat : E} (hxHat : xHat ∈ Function.fixedPoints T) (x₀ : E) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ ≤ ‖x₀ - xHat‖ ^ γ / μ := by
  have hstep : ∀ k : ℕ, μ * ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ ≤
      ‖T^[k] x₀ - xHat‖ ^ γ - ‖T^[k + 1] x₀ - xHat‖ ^ γ := fun k ↦ by
    have hfp := hT.fixedPt_ineq (T^[k] x₀) hxHat
    rw [← Function.iterate_succ_apply' T k x₀, norm_sub_rev (T^[k] x₀) (T^[k + 1] x₀)] at hfp
    linarith
  refine (le_div_iff₀' hT.pos_const).mpr ?_
  calc μ * ∑ k ∈ Finset.range N, ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ
      = ∑ k ∈ Finset.range N, μ * ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ := Finset.mul_sum ..
    _ ≤ ∑ k ∈ Finset.range N, (‖T^[k] x₀ - xHat‖ ^ γ - ‖T^[k + 1] x₀ - xHat‖ ^ γ) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ‖x₀ - xHat‖ ^ γ - ‖T^[N] x₀ - xHat‖ ^ γ := by
        simpa only [Function.iterate_zero, id_eq] using
          Finset.sum_range_sub' (fun k ↦ ‖T^[k] x₀ - xHat‖ ^ γ) N
    _ ≤ ‖x₀ - xHat‖ ^ γ := by linarith [Real.rpow_nonneg (norm_nonneg (T^[N] x₀ - xHat)) γ]

/-- For any $(\gamma, \mu)$-generalized averaged operator with nonempty fixed-point set, the
$\gamma$-powers of Picard step lengths $\sum_{k=0}^\infty \|T^{k+1}(x_0) - T^k(x_0)\|^\gamma$ are
summable. -/
theorem IsGeneralizedAveraged.summable_norm_iterate_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    Summable (fun k : ℕ ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ) :=
  let ⟨_, hxHat⟩ := hfix
  summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ)
    (sum_range_norm_iterate_sub_rpow_le hT hxHat x₀)

/-- Quantitative series bound for $(\gamma, \mu)$-generalized averaged operators:
$\sum_{k=0}^\infty \|T^{k+1}(x_0) - T^k(x_0)\|^\gamma \le \frac{1}{\mu}
\mathrm{dist}(x_0, \mathrm{Fix}(T))^\gamma$. -/
theorem IsGeneralizedAveraged.tsum_norm_iterate_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∑' k : ℕ, ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ ≤
      Metric.infDist x₀ (Function.fixedPoints T) ^ γ / μ := by
  have hγ : 0 < γ := hT.pos_exp; have hμ : 0 < μ := hT.pos_const
  have hsum := hT.summable_norm_iterate_sub_rpow hfix x₀
  set S : ℝ := ∑' k : ℕ, ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ
  have hS_mul : (μ * S) ^ (1 / γ) ≤ Metric.infDist x₀ (Function.fixedPoints T) := by
    refine (Metric.le_infDist hfix).mpr fun xHat hxHat ↦ ?_
    have hmul := (le_div_iff₀' hμ).mp
      (hsum.tsum_le_of_sum_range_le (sum_range_norm_iterate_sub_rpow_le hT hxHat x₀))
    calc (μ * S) ^ (1 / γ) ≤ (‖x₀ - xHat‖ ^ γ) ^ (1 / γ) :=
          Real.rpow_le_rpow (mul_nonneg hμ.le hS_nonneg) hmul (by positivity)
      _ = dist x₀ xHat := by rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hγ.ne', dist_eq_norm]
  have hpow : μ * S ≤ Metric.infDist x₀ (Function.fixedPoints T) ^ γ := by
    rw [← Real.rpow_inv_rpow (mul_nonneg hμ.le hS_nonneg) hγ.ne', ← one_div]
    exact Real.rpow_le_rpow (by positivity) hS_mul hγ.le
  exact (le_div_iff₀' hμ).mpr hpow

/-- Local $o(k^{-1/\gamma})$ residual decay for any $(\gamma, \mu)$-generalized averaged operator
with nonempty fixed-point set. -/
theorem IsGeneralizedAveraged.isLittleO_norm_iterate_sub {E : Type*} [SeminormedAddCommGroup E]
    {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    (fun k : ℕ ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / γ))) := by
  have hγ : 0 < γ := hT.pos_exp
  have hanti : Antitone (fun k : ℕ ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ) := by
    refine antitone_nat_of_succ_le fun k ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hγ.le
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa only [Function.iterate_succ_apply', NNReal.coe_one, one_mul] using
      hT.lipschitzWith_one.dist_le_mul (T^[k + 1] x₀) (T^[k] x₀)
  have hpow_o :
      (fun k : ℕ ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ γ) =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
    isLittleO_one_div_of_summable_antitone (fun _ ↦ zero_le_one)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ) hanti ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
      (by simpa only [one_mul] using hT.summable_norm_iterate_sub_rpow hfix x₀)
  refine (hpow_o.rpow (r := 1 / γ) (by positivity)
    (Eventually.of_forall fun _ ↦ by positivity)).congr' ?_ ?_
  · filter_upwards with k; rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hγ.ne']
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
    rw [one_div (k : ℝ), Real.inv_rpow (Nat.cast_nonneg k), ← Real.rpow_neg (Nat.cast_nonneg k)]

/-- **Proper-space local GAN convergence and rate theorem**: if $T$ is $(\gamma, \mu)$-generalized
averaged on a proper normed space with $\mathrm{Fix}(T) \neq \emptyset$, then for every $x_0 \in
E$, $T^k(x_0)$ converges in norm to a fixed point $x^* \in \mathrm{Fix}(T)$ and $\|T^{k+1}(x_0) -
T^k(x_0)\| = o(k^{-1/\gamma})$. -/
theorem IsGeneralizedAveraged.tendsto_iterate_and_isLittleO {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      (fun k : ℕ ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / γ))) := by
  have hγ : 0 < γ := hT.pos_exp
  have ho := hT.isLittleO_norm_iterate_sub hfix x₀
  have hreg : Tendsto (fun k ↦ T^[k + 1] x₀ - T^[k] x₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (ho.trans_tendsto
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / γ)).comp tendsto_natCast_atTop_atTop))
  obtain ⟨xStar, hxStar, hx_lim⟩ :=
    tendsto_iterate_fixedPt_of_lipschitzWith_one hT.lipschitzWith_one hfix hreg
  exact ⟨xStar, hxStar, hx_lim, ho⟩

end LocalRates

/-! ### $\gamma = 1$ Two-Sided Bounds, Tail Summability, and $\gamma \in (0, 1)$ Rates -/

section ThresholdAndContractiveRates

/-- **Conditional two-sided tail bound at $\gamma = 1$**: if $T$ is $(1, \mu)$-generalized averaged
and $T^k(x_0) \to x^*$, then $x^* \in \mathrm{Fix}(T)$ and
$\mu \sum_{j=0}^\infty \|T^{k+j+1}(x_0) - T^{k+j}(x_0)\| \le \|T^k(x_0) - x^*\| \le
\sum_{j=0}^\infty \|T^{k+j+1}(x_0) - T^{k+j}(x_0)\|$ for all $k \in \mathbb{N}$. -/
theorem IsGeneralizedAveraged.norm_iterate_sub_le_and_ge_of_tendsto {E : Type*}
    [NormedAddCommGroup E] {μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged 1 μ T)
    {x₀ xStar : E} (hx : Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar)) :
    xStar ∈ Function.fixedPoints T ∧
      (∀ k : ℕ, Summable (fun j : ℕ ↦ ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖)) ∧
      ∀ k : ℕ,
        μ * (∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖) ≤ ‖T^[k] x₀ - xStar‖ ∧
        ‖T^[k] x₀ - xStar‖ ≤ ∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ := by
  have hxStar : xStar ∈ Function.fixedPoints T := fixedPt_of_tendsto_iterate hT.continuous hx
  have hsum0 : Summable (fun j : ℕ ↦ ‖T^[j + 1] x₀ - T^[j] x₀‖) := by
    simpa only [Real.rpow_one] using hT.summable_norm_iterate_sub_rpow ⟨xStar, hxStar⟩ x₀
  have hsum_k : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖) := fun k ↦
    ((summable_nat_add_iff k).mpr hsum0).congr fun j ↦ by
      simp only [Nat.add_comm j k, Nat.add_assoc]
  refine ⟨hxStar, hsum_k, fun k ↦ ⟨?_, ?_⟩⟩
  · have hstep : ∀ j : ℕ, μ * ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ ≤
        ‖T^[k + j] x₀ - xStar‖ - ‖T^[k + (j + 1)] x₀ - xStar‖ := fun j ↦ by
      have hfp := hT.fixedPt_ineq (T^[k + j] x₀) hxStar; simp only [Real.rpow_one] at hfp
      rw [← Function.iterate_succ_apply' T (k + j) x₀, norm_sub_rev (T^[k + j] x₀),
        Nat.succ_eq_add_one] at hfp
      have hfp' : ‖T^[k + (j + 1)] x₀ - xStar‖ + μ * ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ ≤
          ‖T^[k + j] x₀ - xStar‖ := by simpa only [← Nat.add_assoc] using hfp
      linarith
    have htel : ∀ N : ℕ, μ * ∑ j ∈ Finset.range N, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ ≤
        ‖T^[k] x₀ - xStar‖ := fun N ↦ by
      calc μ * ∑ j ∈ Finset.range N, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖
          = ∑ j ∈ Finset.range N, μ * ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ := Finset.mul_sum ..
        _ ≤ ∑ j ∈ Finset.range N, (‖T^[k + j] x₀ - xStar‖ - ‖T^[k + (j + 1)] x₀ - xStar‖) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
        _ = ‖T^[k] x₀ - xStar‖ - ‖T^[k + N] x₀ - xStar‖ := by
            simpa only [add_zero] using Finset.sum_range_sub' (fun j ↦ ‖T^[k + j] x₀ - xStar‖) N
        _ ≤ ‖T^[k] x₀ - xStar‖ := by linarith [norm_nonneg (T^[k + N] x₀ - xStar)]
    exact le_of_tendsto (((hsum_k k).hasSum.tendsto_sum_nat).const_mul μ)
      (Eventually.of_forall htel)
  · have htri : ∀ N : ℕ,
        ‖T^[k] x₀ - T^[k + N] x₀‖ ≤ ∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ := fun N ↦ by
      rw [show T^[k] x₀ - T^[k + N] x₀ =
          ∑ j ∈ Finset.range N, (T^[k + j] x₀ - T^[k + (j + 1)] x₀) by
        simpa only [add_zero] using (Finset.sum_range_sub' (fun j ↦ T^[k + j] x₀) N).symm]
      calc ‖∑ j ∈ Finset.range N, (T^[k + j] x₀ - T^[k + (j + 1)] x₀)‖
          ≤ ∑ j ∈ Finset.range N, ‖T^[k + j] x₀ - T^[k + (j + 1)] x₀‖ := norm_sum_le ..
        _ = ∑ j ∈ Finset.range N, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.add_assoc, norm_sub_rev]
        _ ≤ ∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ :=
            (hsum_k k).sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    exact le_of_tendsto (((tendsto_const_nhds (x := T^[k] x₀)).sub ((hx.comp
      (tendsto_add_atTop_nat k)).congr fun N ↦ by rw [Function.comp_apply, Nat.add_comm N k])).norm)
      (Eventually.of_forall htri)

/-- **Banach-space $\gamma = 1$ convergence and two-sided tail bound**: if $T$ is $(1, \mu)$-
generalized averaged on a complete normed space with $\mathrm{Fix}(T) \neq \emptyset$, then for
every $x_0 \in E$, $(T^k(x_0))$ converges in norm to a fixed point $x^* \in \mathrm{Fix}(T)$ and
satisfies $\mu \sum_{j=0}^\infty \|T^{k+j+1}(x_0) - T^{k+j}(x_0)\| \le \|T^k(x_0) - x^*\| \le
\sum_{j=0}^\infty \|T^{k+j+1}(x_0) - T^{k+j}(x_0)\|$ for all $k \in \mathbb{N}$. -/
theorem IsGeneralizedAveraged.norm_iterate_sub_le_and_ge {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged 1 μ T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      (∀ k : ℕ, Summable (fun j : ℕ ↦ ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖)) ∧
      ∀ k : ℕ, μ * (∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖) ≤ ‖T^[k] x₀ - xStar‖ ∧
        ‖T^[k] x₀ - xStar‖ ≤ ∑' j : ℕ, ‖T^[k + j + 1] x₀ - T^[k + j] x₀‖ := by
  have hsum : Summable (fun k : ℕ ↦ dist (T^[k] x₀) (T^[k.succ] x₀)) :=
    (hT.summable_norm_iterate_sub_rpow hfix x₀).congr fun k ↦ by
      rw [Real.rpow_one, dist_eq_norm, norm_sub_rev]
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  obtain ⟨hxStar, hsum_k, hbounds⟩ := hT.norm_iterate_sub_le_and_ge_of_tendsto hx_lim
  exact ⟨xStar, hxStar, hx_lim, hsum_k, hbounds⟩

private lemma natCast_rpow_neg_le_sub_div {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ (-α) ≤ (((m - 1 : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (α - 1)) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc ((m : ℝ) - 1) m) :=
    continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hm1_pos.trans_le ht.1).ne'
  have hderiv : ∀ x ∈ Set.Ioo ((m : ℝ) - 1) m,
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := fun x hx ↦ by
    simpa only [sub_sub_cancel_left] using
      Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (hm1_pos.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
    (fun x ↦ (1 - α) * x ^ (-α)) (by linarith : (m : ℝ) - 1 < m) hcont hderiv
  rw [sub_sub_cancel, div_one] at hslope
  rw [show (m - 1 : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α) = (α - 1) * c ^ (-α) by linarith,
    mul_div_cancel_left₀ _ (sub_pos.mpr hα).ne']
  exact Real.rpow_le_rpow_of_nonpos (hm1_pos.trans hc.1) hc.2.le (by linarith)

/-- **Polynomial tail summability**: if $\alpha > 1$, $a_k \ge 0$ for all $k$, and
$a_k = o(k^{-\alpha})$, then $\sum_{k=0}^\infty a_k < \infty$ and
$\sum_{j=0}^\infty a_{k+j} = o(k^{-(\alpha - 1)})$ as $k \to \infty$. -/
theorem isLittleO_tsum_tail_of_isLittleO_rpow {a : ℕ → ℝ} {α : ℝ}
    (hα : 1 < α) (ha : ∀ k, 0 ≤ a k)
    (ho : a =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-α))) :
    Summable a ∧
      (fun k : ℕ ↦ ∑' j : ℕ, a (k + j)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(α - 1))) := by
  have hsum : Summable a :=
    summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith)) ho.isBigO
  refine ⟨hsum, Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set δ : ℝ := ε * (α - 1) / (2 : ℝ) ^ (α - 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ho.bound hδ)
  refine eventually_atTop.mpr ⟨max K 2, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left K 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsum_k : Summable (fun j : ℕ ↦ a (k + j)) :=
    ((summable_nat_add_iff k).mpr hsum).congr fun j ↦ by rw [Nat.add_comm]
  have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hrange_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, a (k + j) ≤
      (δ / (α - 1)) * (k - 1 : ℝ) ^ (-(α - 1)) := fun N ↦ by
    have hpt : ∀ j : ℕ, a (k + j) ≤ (δ / (α - 1)) *
        (((k + (j : ℝ) - 1) ^ (1 - α)) - ((k + ((j + 1 : ℕ) : ℝ) - 1) ^ (1 - α))) := fun j ↦ by
      have hbd := hK (k + j) (by omega)
      have hkj_pos : (0 : ℝ) < ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + j)
      rw [Real.norm_of_nonneg (ha (k + j)), Real.norm_of_nonneg (Real.rpow_nonneg hkj_pos.le _)]
        at hbd
      refine hbd.trans ((mul_le_mul_of_nonneg_left
        (natCast_rpow_neg_le_sub_div hα (by omega : 2 ≤ k + j)) hδ.le).trans_eq ?_)
      rw [show ((k + j : ℕ) : ℝ) - 1 = (k : ℝ) + (j : ℝ) - 1 by push_cast; ring,
        show ((k + j : ℕ) : ℝ) = (k : ℝ) + ((j + 1 : ℕ) : ℝ) - 1 by push_cast; ring]; ring
    calc ∑ j ∈ Finset.range N, a (k + j)
        ≤ ∑ j ∈ Finset.range N, (δ / (α - 1)) *
            (((k + (j : ℝ) - 1) ^ (1 - α)) - ((k + ((j + 1 : ℕ) : ℝ) - 1) ^ (1 - α))) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (δ / (α - 1)) * (((k : ℝ) - 1) ^ (1 - α) - ((k + (N : ℝ) - 1) ^ (1 - α))) := by
          rw [← Finset.mul_sum]; congr 1
          simpa only [Nat.cast_zero, add_zero] using
            Finset.sum_range_sub' (fun j : ℕ ↦ ((k + (j : ℝ) - 1) ^ (1 - α))) N
      _ ≤ (δ / (α - 1)) * (k - 1 : ℝ) ^ (-(α - 1)) := by
          have hnn : 0 ≤ (k + (N : ℝ) - 1) ^ (1 - α) :=
            Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) _
          rw [show (1 - α : ℝ) = -(α - 1) by ring] at hnn ⊢
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow_half : (k - 1 : ℝ) ^ (-(α - 1)) ≤ (2 : ℝ) ^ (α - 1) * (k : ℝ) ^ (-(α - 1)) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith : (k : ℝ) / 2 ≤ k - 1)
      (by linarith)).trans_eq (by
      rw [div_eq_mul_inv, Real.mul_rpow hk_pos.le (by positivity), Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, mul_comm])
  have hfinal : ∑' j : ℕ, a (k + j) ≤ ε * (k : ℝ) ^ (-(α - 1)) := by
    refine (hsum_k.tsum_le_of_sum_range_le hrange_le).trans
      ((mul_le_mul_of_nonneg_left hpow_half (by positivity)).trans_eq ?_)
    dsimp only [δ]; field_simp [hα1.ne', (Real.rpow_pos_of_pos zero_lt_two (α - 1)).ne']
  rw [Real.norm_of_nonneg (tsum_nonneg fun j ↦ ha (k + j)),
    Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]; exact hfinal

/- **Sharpness witness at $\alpha = 1$**: the sequence $a_k = \frac{1}{(k + 2)\log(k + 2)}$ is
nonnegative and satisfies $a_k = o(k^{-1})$, yet $\sum_{k=0}^\infty a_k$ diverges. -/
private theorem not_summable_log_tail_witness :
    let a : ℕ → ℝ := fun k ↦ 1 / ((k + 2 : ℝ) * Real.log (k + 2))
    (∀ k, 0 ≤ a k) ∧ a =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 : ℝ))) ∧ ¬ Summable a := by
  intro a
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2) : (1 : ℝ) < k + 2)
    dsimp only [a]; positivity
  have ha_o : a =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 : ℝ))) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually_ge_atTop (1 / c))
    refine eventually_atTop.mpr ⟨max K 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hinv_log : (Real.log (k + 2 : ℝ))⁻¹ ≤ c := inv_le_of_inv_le₀ hc
      (by simpa only [one_div, Function.comp_apply] using hK k ((le_max_left K 1).trans hk))
    have h_le : a k ≤ (k : ℝ)⁻¹ * (Real.log (k + 2 : ℝ))⁻¹ := by
      dsimp only [a]; rw [one_div, mul_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hk_pos (by linarith))
        (inv_nonneg.mpr (Real.log_nonneg (by linarith)))
    rw [Real.norm_of_nonneg (ha_nonneg k), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      Real.rpow_neg_one, mul_comm c]
    exact h_le.trans (mul_le_mul_of_nonneg_left hinv_log (inv_nonneg.mpr hk_pos.le))
  refine ⟨ha_nonneg, ha_o, fun hsum ↦ ?_⟩
  have ha_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → a n ≤ a m := fun m n _ hmn ↦ by
    have hlog_m := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2) : (1 : ℝ) < m + 2)
    have hlog_le : Real.log (m + 2 : ℝ) ≤ Real.log (n + 2 : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    dsimp only [a]; gcongr
  have hcond := (summable_condensed_iff_of_nonneg ha_nonneg ha_anti).mpr hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlow : ∀ k : ℕ, (1 / (3 * Real.log 2)) * (1 / ((k + 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ k * a (2 ^ k) := fun k ↦ by
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hden1 : ((2 ^ k : ℕ) + 2 : ℝ) ≤ 3 * (2 : ℝ) ^ k := by push_cast; linarith
    have hden2 : ((2 ^ k : ℕ) + 2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have h4 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
      push_cast; linarith
    have hlog_pos : 0 < Real.log ((2 ^ k : ℕ) + 2 : ℝ) := Real.log_pos (by push_cast; linarith)
    have hden_le := mul_le_mul hden1
      ((Real.log_le_log (by positivity) hden2).trans_eq (by rw [Real.log_pow]))
      hlog_pos.le (by positivity)
    have h1 : (2 : ℝ) ^ k / ((3 * (2 : ℝ) ^ k) * (((k + 2 : ℕ) : ℝ) * Real.log 2)) ≤
        (2 : ℝ) ^ k * a (2 ^ k) := by
      dsimp only [a]; rw [mul_one_div]; push_cast at hden_le hlog_pos ⊢
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    rwa [show (2 : ℝ) ^ k / ((3 * (2 : ℝ) ^ k) * (((k + 2 : ℕ) : ℝ) * Real.log 2)) =
        (1 / (3 * Real.log 2)) * (1 / ((k + 2 : ℕ) : ℝ)) by
      field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) k).ne', hlog2.ne']] at h1
  have hharm_shift : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hcond).mul_left
      (3 * Real.log 2)).congr fun k ↦ by field_simp [hlog2.ne']
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 2).mp (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hharm_shift))

/-- **Finite-or-exponential convergence for FP-contractive maps**: if $T$ is fixed-point $\rho$-
contractive on a normed space, then for every $x_0 \in E$ there exists $x^* \in \mathrm{Fix}(T)$
such that $T^k(x_0) \to x^*$ and either $(T^k(x_0))$ terminates at $x^*$ in finitely many steps or
$\|T^k(x_0) - x^*\| \le \rho^k \|x_0 - x^*\|$ for all $k \in \mathbb{N}$. -/
theorem IsFPContractive.tendsto_iterate_finite_or_geom {E : Type*} [SeminormedAddCommGroup E]
    {ρ : ℝ} {T : E → E} (hT : IsFPContractive ρ T) (x₀ : E) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      ((∃ K : ℕ, ∀ k ≥ K, T^[k] x₀ = xStar) ∨
        ∀ k : ℕ, ‖T^[k] x₀ - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖) := by
  classical
  obtain ⟨hρ, hfix, hcontr⟩ := isFPContractive_iff.mp hT
  by_cases hhit : ∃ K : ℕ, T^[K] x₀ ∈ Function.fixedPoints T
  · obtain ⟨K, hK⟩ := hhit
    have hconst : ∀ k ≥ K, T^[k] x₀ = T^[K] x₀ := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right K m)]; exact hK
    exact ⟨T^[K] x₀, hK, tendsto_atTop_of_eventually_const hconst, Or.inl ⟨K, hconst⟩⟩
  · push Not at hhit; obtain ⟨xStar, hxStar⟩ := hfix
    have hgeom : ∀ k : ℕ, ‖T^[k] x₀ - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc ‖T (T^[k] x₀) - xStar‖ ≤ ρ * ‖T^[k] x₀ - xStar‖ := hcontr _ (hhit k) xStar hxStar
          _ ≤ ρ * (ρ ^ k * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left ih hρ.1.le
          _ = ρ ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ', mul_assoc]
    have hpow_lim : Tendsto (fun k : ℕ ↦ ρ ^ k * ‖x₀ - xStar‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).mul_const ‖x₀ - xStar‖
    exact ⟨xStar, hxStar, tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hgeom hpow_lim), Or.inr hgeom⟩

/-- Distance-to-$\mathrm{Fix}(T)$ exponential decay for fixed-point $\rho$-contractive operators:
$\mathrm{dist}(T^k(x_0), \mathrm{Fix}(T)) \le \rho^k\,\mathrm{dist}(x_0, \mathrm{Fix}(T))$ for all
$k \in \mathbb{N}$. -/
theorem IsFPContractive.infDist_iterate_le {E : Type*} [SeminormedAddCommGroup E]
    {ρ : ℝ} {T : E → E} (hT : IsFPContractive ρ T) (x₀ : E) (k : ℕ) :
    Metric.infDist (T^[k] x₀) (Function.fixedPoints T) ≤
      ρ ^ k * Metric.infDist x₀ (Function.fixedPoints T) := by
  classical
  obtain ⟨hρ, hfix, hcontr⟩ := isFPContractive_iff.mp hT
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hmem : T^[k] x₀ ∈ Function.fixedPoints T
    · have hfix_eq : T (T^[k] x₀) = T^[k] x₀ := hmem
      have hmem_succ : T^[k + 1] x₀ ∈ Function.fixedPoints T := by
        rw [Function.iterate_succ_apply', hfix_eq]; exact hmem
      rw [Metric.infDist_zero_of_mem hmem_succ]
      exact mul_nonneg (pow_nonneg hρ.1.le _) Metric.infDist_nonneg
    · have hstep : Metric.infDist (T^[k + 1] x₀) (Function.fixedPoints T) ≤
          ρ * Metric.infDist (T^[k] x₀) (Function.fixedPoints T) := by
        refine (div_le_iff₀' hρ.1).mp ((Metric.le_infDist hfix).mpr fun xBar hxBar ↦ ?_)
        rw [div_le_iff₀' hρ.1, dist_eq_norm, Function.iterate_succ_apply']
        have hinf := Metric.infDist_le_dist_of_mem (x := T (T^[k] x₀)) hxBar
        rw [dist_eq_norm] at hinf; exact hinf.trans (hcontr (T^[k] x₀) hmem xBar hxBar)
      calc Metric.infDist (T^[k + 1] x₀) (Function.fixedPoints T)
          ≤ ρ * Metric.infDist (T^[k] x₀) (Function.fixedPoints T) := hstep
        _ ≤ ρ * (ρ ^ k * Metric.infDist x₀ (Function.fixedPoints T)) :=
            mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (k + 1) * Metric.infDist x₀ (Function.fixedPoints T) := by rw [pow_succ', mul_assoc]

/-- **Finite-or-exponential convergence for $\gamma \in (0, 1)$ GAN operators**: if
$T$ is $(\gamma, \mu)$-generalized averaged with $\gamma < 1$ and $\mathrm{Fix}(T) \neq \emptyset$,
then there exists $\rho \in (0, 1)$ such that for every $x_0 \in E$, $T^k(x_0)$ converges finitely
or at rate $\rho^k$ to a fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem IsGeneralizedAveraged.tendsto_iterate_finite_or_geom {E : Type*} [NormedAddCommGroup E]
    {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T) (hγ : γ < 1)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      ((∃ K : ℕ, ∀ k ≥ K, T^[k] x₀ = xStar) ∨
        ∀ k : ℕ, ‖T^[k] x₀ - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖) := by
  obtain ⟨ρ, hfp⟩ := hT.isFPContractive hγ hfix
  obtain ⟨xStar, hxStar, hx_lim, hrate⟩ := hfp.tendsto_iterate_finite_or_geom x₀
  exact ⟨ρ, (isFPContractive_iff.mp hfp).1, xStar, hxStar, hx_lim, hrate⟩

/-- For any $(\gamma, \mu)$-generalized averaged operator with $\gamma < 1$ and nonempty fixed-point
set, $(T^k(x_0))$ converges to a fixed point $x^* \in \mathrm{Fix}(T)$ with
$\|T^k(x_0) - x^*\| = o(k^{-((1 - \gamma) / \gamma)})$. -/
theorem IsGeneralizedAveraged.isLittleO_iterate_sub_fixedPt_of_lt_one {E : Type*}
    [NormedAddCommGroup E] {γ μ : ℝ} {T : E → E} (hT : IsGeneralizedAveraged γ μ T)
    (hγ : γ < 1) (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      (fun k : ℕ ↦ ‖T^[k] x₀ - xStar‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - γ) / γ))) := by
  obtain ⟨ρ, hρ, xStar, hxStar, hx_lim, hrate⟩ := hT.tendsto_iterate_finite_or_geom hγ hfix x₀
  refine ⟨xStar, hxStar, hx_lim, ?_⟩
  rcases hrate with ⟨K, hK⟩ | hgeom
  · refine Asymptotics.IsLittleO.of_bound fun c _ ↦ ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [hK k hk, sub_self, norm_zero, norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  · have ha_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
    have hpow_o : (fun k : ℕ ↦ ρ ^ k) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - γ) / γ))) :=
      ((isLittleO_exp_neg_mul_rpow_atTop ha_pos (-((1 - γ) / γ))).comp_tendsto
        tendsto_natCast_atTop_atTop).congr_left fun k ↦ by
        rw [Function.comp_apply, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ.1]
    have hbigO : (fun k : ℕ ↦ ‖T^[k] x₀ - xStar‖) =O[atTop] (fun k : ℕ ↦ ρ ^ k) :=
      Asymptotics.IsBigO.of_bound ‖x₀ - xStar‖ (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (pow_nonneg hρ.1.le k)]
        exact (hgeom k).trans (by rw [mul_comm]))
    exact hbigO.trans_isLittleO hpow_o

end ThresholdAndContractiveRates

/-! ### Hölder Regularity, Borwein–Li–Yao Recurrence, and Global Rates -/

section HolderRegularAndGlobalRates

/-- A map $T : E \to E$ on a normed additive commutative group is *$(\gamma, \mu)$-Hölder regular*
if $\gamma > 0$, $\mu > 0$, $\mathrm{Fix}(T) \neq \emptyset$, and
$\mathrm{dist}(x, \mathrm{Fix}(T)) \le \mu \|x - T(x)\|^\gamma$ for all $x \in E$. -/
@[expose] def IsHolderRegular {E : Type*} [NormedAddCommGroup E] (γ μ : ℝ) (T : E → E) : Prop :=
  0 < γ ∧ 0 < μ ∧ (Function.fixedPoints T).Nonempty ∧
    ∀ x : E, Metric.infDist x (Function.fixedPoints T) ≤ μ * ‖x - T x‖ ^ γ

/-- Definitional equality for `IsHolderRegular`. -/
theorem isHolderRegular_def {E : Type*} [NormedAddCommGroup E] (γ μ : ℝ) (T : E → E) :
    IsHolderRegular γ μ T =
      (0 < γ ∧ 0 < μ ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : E, Metric.infDist x (Function.fixedPoints T) ≤ μ * ‖x - T x‖ ^ γ) :=
  rfl

/-- Characterization of `IsHolderRegular`. -/
@[grind =]
theorem isHolderRegular_iff {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ} {T : E → E} :
    IsHolderRegular γ μ T ↔
      0 < γ ∧ 0 < μ ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : E, Metric.infDist x (Function.fixedPoints T) ≤ μ * ‖x - T x‖ ^ γ :=
  Iff.rfl

/-- The exponent $\gamma$ of a $(\gamma, \mu)$-Hölder regular operator is strictly positive. -/
theorem IsHolderRegular.pos_exp {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ} {T : E → E}
    (hT : IsHolderRegular γ μ T) : 0 < γ := hT.1

/-- The regularity constant $\mu$ of a $(\gamma, \mu)$-Hölder regular operator is strictly
positive. -/
theorem IsHolderRegular.pos_const {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ} {T : E → E}
    (hT : IsHolderRegular γ μ T) : 0 < μ := hT.2.1

/-- A $(\gamma, \mu)$-Hölder regular operator has a nonempty fixed-point set. -/
theorem IsHolderRegular.nonempty_fixedPoints {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ}
    {T : E → E} (hT : IsHolderRegular γ μ T) : (Function.fixedPoints T).Nonempty := hT.2.2.1

/-- Pointwise error-bound inequality of a $(\gamma, \mu)$-Hölder regular operator. -/
theorem IsHolderRegular.ineq {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ} {T : E → E}
    (hT : IsHolderRegular γ μ T) (x : E) :
    Metric.infDist x (Function.fixedPoints T) ≤ μ * ‖x - T x‖ ^ γ := hT.2.2.2 x

/-- Monotonicity of `IsHolderRegular` in the constant $\mu$: any larger constant $\mu' \ge \mu$
preserves $(\gamma, \mu')$-Hölder regularity. -/
theorem IsHolderRegular.mono_const {E : Type*} [NormedAddCommGroup E] {γ μ μ' : ℝ} {T : E → E}
    (hT : IsHolderRegular γ μ T) (hle : μ ≤ μ') : IsHolderRegular γ μ' T :=
  ⟨hT.pos_exp, hT.pos_const.trans_le hle, hT.nonempty_fixedPoints, fun x ↦
    (hT.ineq x).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Every fixed-point $\rho$-contractive operator is $(1, \frac{1}{1 - \rho})$-Hölder regular. -/
theorem IsFPContractive.isHolderRegular_one {E : Type*} [NormedAddCommGroup E]
    {ρ : ℝ} {T : E → E} (hT : IsFPContractive ρ T) :
    IsHolderRegular 1 (1 / (1 - ρ)) T := by
  obtain ⟨hρ, hfix, hcontr⟩ := isFPContractive_iff.mp hT
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  refine ⟨zero_lt_one, one_div_pos.mpr h1ρ, hfix, fun x ↦ ?_⟩
  rw [Real.rpow_one]
  by_cases hx : x ∈ Function.fixedPoints T
  · rw [Metric.infDist_zero_of_mem hx]; positivity
  · obtain ⟨xHat, hxHat⟩ := hfix
    have htri : ‖x - xHat‖ ≤ ‖x - T x‖ + ‖T x - xHat‖ := by
      have hsplit : x - xHat = (x - T x) + (T x - xHat) := by abel
      rw [hsplit]; exact norm_add_le _ _
    have hdiv : ‖x - xHat‖ ≤ (1 / (1 - ρ)) * ‖x - T x‖ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' h1ρ, sub_mul, one_mul]
      linarith [hcontr x hx xHat hxHat]
    exact (Metric.infDist_le_dist_of_mem hxHat).trans (by rwa [dist_eq_norm])

/-- **Borwein–Li–Yao scalar recurrence inequality**: if $0 \le a_k$, $0 \le b_k$, $p > 0$, and
$a_{k+1} \le a_k (1 - b_k a_k^p)$ for all $k \ge K$, then for every $k > K$,
$a_k \le \bigl(a_K^{-p} + p \sum_{j=K}^{k-1} b_j\bigr)^{-1/p}$. -/
theorem le_rpow_inv_of_succ_le {a b : ℕ → ℝ} {p : ℝ} {K : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hp : 0 < p)
    (hstep : ∀ k ≥ K, a (k + 1) ≤ a k * (1 - b k * a k ^ p)) :
    ∀ k > K, a k ≤ (a K ^ (-p) + p * ∑ j ∈ Finset.Ico K k, b j) ^ (-(1 / p)) := by
  have hanti_le : ∀ {m n : ℕ}, K ≤ m → m ≤ n → a n ≤ a m := fun {m n} hm hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => rfl
    | succ d ih =>
      have h1 : 1 - b (m + d) * a (m + d) ^ p ≤ 1 := by
        linarith [mul_nonneg (hb (m + d)) (Real.rpow_nonneg (ha (m + d)) p)]
      rw [← Nat.add_assoc]
      exact ((hstep (m + d) (by omega)).trans (mul_le_of_le_one_right (ha (m + d)) h1)).trans
        (ih (Nat.le_add_right m d))
  intro k hk
  have hrhs_nn : 0 ≤ a K ^ (-p) + p * ∑ j ∈ Finset.Ico K k, b j :=
    add_nonneg (Real.rpow_nonneg (ha K) _) (mul_nonneg hp.le (Finset.sum_nonneg fun j _ ↦ hb j))
  rcases eq_or_lt_of_le (ha K) with haK0 | haK_pos
  · rw [le_antisymm (by simpa [← haK0] using hanti_le le_rfl hk.le) (ha k)]
    exact Real.rpow_nonneg hrhs_nn _
  · rcases eq_or_lt_of_le (ha k) with hak0 | hak_pos
    · rw [← hak0]; exact Real.rpow_nonneg hrhs_nn _
    · have hstep_inv : ∀ j ∈ Finset.Ico K k, p * b j ≤ a (j + 1) ^ (-p) - a j ^ (-p) :=
        fun j hj ↦ by
        have hKj : K ≤ j := (Finset.mem_Ico.mp hj).1
        have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hj).2
        have haj_pos : 0 < a j := hak_pos.trans_le (hanti_le hKj (by omega))
        have haj1_pos : 0 < a (j + 1) := hak_pos.trans_le (hanti_le (by omega) hjk)
        let u : ℝ := b j * a j ^ p
        have h1u_pos : 0 < 1 - u := by
          by_contra hle; push Not at hle
          linarith [(hstep j hKj).trans (mul_nonpos_of_nonneg_of_nonpos haj_pos.le hle)]
        have hexp_pow : 1 + p * u ≤ (1 - u) ^ (-p) := by
          have h1 := Real.rpow_le_rpow_of_nonpos h1u_pos
            (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u))
            (neg_nonpos.mpr hp.le)
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, neg_mul, mul_neg, neg_neg,
            mul_comm] at h1
          have hexp_ge : 1 + p * u ≤ Real.exp (p * u) := by
            simpa only [add_comm] using Real.add_one_le_exp (p * u)
          exact hexp_ge.trans h1
        have hpow_step : a j ^ (-p) * (1 - u) ^ (-p) ≤ a (j + 1) ^ (-p) := by
          rw [← Real.mul_rpow haj_pos.le h1u_pos.le]
          exact Real.rpow_le_rpow_of_nonpos haj1_pos (hstep j hKj) (neg_nonpos.mpr hp.le)
        have hcancel : a j ^ (-p) * u = b j := by
          dsimp only [u]
          rw [mul_left_comm, ← Real.rpow_add haj_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        have hprod : a j ^ (-p) + p * b j ≤ a j ^ (-p) * (1 - u) ^ (-p) :=
          (show a j ^ (-p) + p * b j = a j ^ (-p) * (1 + p * u) by
            rw [mul_add, mul_one, mul_left_comm, hcancel]).trans_le
            (mul_le_mul_of_nonneg_left hexp_pow (Real.rpow_nonneg haj_pos.le _))
        linarith
      have htel : p * ∑ j ∈ Finset.Ico K k, b j ≤ a k ^ (-p) - a K ^ (-p) := by
        calc p * ∑ j ∈ Finset.Ico K k, b j = ∑ j ∈ Finset.Ico K k, p * b j := Finset.mul_sum ..
          _ ≤ ∑ j ∈ Finset.Ico K k, (a (j + 1) ^ (-p) - a j ^ (-p)) := Finset.sum_le_sum hstep_inv
          _ = a k ^ (-p) - a K ^ (-p) := by
              rw [Finset.sum_Ico_eq_sum_range]
              have hs := Finset.sum_range_sub (fun j ↦ a (K + j) ^ (-p)) (k - K)
              simp_rw [Nat.add_assoc]; rwa [Nat.add_sub_of_le hk.le, add_zero] at hs
      have hfin := Real.rpow_le_rpow_of_nonpos
        (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos haK_pos _)
          (mul_nonneg hp.le (Finset.sum_nonneg fun j _ ↦ hb j)))
        (by linarith) (neg_nonpos.mpr (one_div_pos.mpr hp).le)
      rwa [← Real.rpow_mul hak_pos.le, neg_mul_neg, mul_one_div_cancel hp.ne', Real.rpow_one]
        at hfin

/-- Initial-value-free Borwein–Li–Yao bound when $\sum_{j=K}^{k-1} b_j > 0$. -/
theorem le_rpow_inv_sum_of_succ_le {a b : ℕ → ℝ} {p : ℝ} {K : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hp : 0 < p)
    (hstep : ∀ k ≥ K, a (k + 1) ≤ a k * (1 - b k * a k ^ p))
    {k : ℕ} (hk : K < k) (hsum_pos : 0 < ∑ j ∈ Finset.Ico K k, b j) :
    a k ≤ (p * ∑ j ∈ Finset.Ico K k, b j) ^ (-(1 / p)) :=
  (le_rpow_inv_of_succ_le ha hb hp hstep k hk).trans (Real.rpow_le_rpow_of_nonpos
    (mul_pos hp hsum_pos) (le_add_of_nonneg_left (Real.rpow_nonneg (ha K) _))
    (neg_nonpos.mpr (one_div_pos.mpr hp).le))

/-- **Distance recurrence for exponents $\vartheta \ge 1$**: if $0 \le d_k$, $\alpha > 0$, $c > 0$,
$\vartheta \ge 1$, and $d_{k+1}^\alpha \le d_k^\alpha - c d_k^{\alpha \vartheta}$ for all $k \ge K$,
then $d_k$ satisfies an explicit exponential bound ($\vartheta = 1$) or polynomial bound
($\vartheta > 1$) for $k > K$. -/
theorem rpow_le_of_succ_rpow_le {d : ℕ → ℝ} {α c ϑ : ℝ} {K : ℕ}
    (hd : ∀ k, 0 ≤ d k) (hα : 0 < α) (hc : 0 < c) (hϑ : 1 ≤ ϑ)
    (hstep : ∀ k ≥ K, d (k + 1) ^ α ≤ d k ^ α - c * d k ^ (α * ϑ)) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ k > K,
      d k ≤ if 1 < ϑ then ((ϑ - 1) * c * ((k - K : ℕ) : ℝ)) ^ (-(1 / (α * (ϑ - 1))))
        else ρ ^ (k - K) * d K := by
  by_cases hgt : 1 < ϑ
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun k hk ↦ ?_⟩
    rw [ite_eq_left hgt]
    let a : ℕ → ℝ := fun n ↦ d n ^ α; let p : ℝ := ϑ - 1
    have hp : 0 < p := sub_pos.mpr hgt
    have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ Real.rpow_nonneg (hd n) α
    have hrec_a : ∀ n ≥ K, a (n + 1) ≤ a n * (1 - c * a n ^ p) := fun n hn ↦ by
      rcases eq_or_lt_of_le (hd n) with hn0 | _
      · simpa [a, ← hn0, Real.zero_rpow hα.ne',
          Real.zero_rpow (mul_pos hα (zero_lt_one.trans hgt)).ne'] using hstep n hn
      · have hprod : a n * a n ^ p = d n ^ (α * ϑ) := by
          calc a n * a n ^ p = a n ^ (1 + p) := (Real.rpow_one_add' (ha_nn n) (by positivity)).symm
            _ = (d n ^ α) ^ ϑ := by dsimp only [a, p]; rw [add_sub_cancel]
            _ = d n ^ (α * ϑ) := (Real.rpow_mul (hd n) α ϑ).symm
        calc a (n + 1) ≤ d n ^ α - c * d n ^ (α * ϑ) := hstep n hn
          _ = a n * (1 - c * a n ^ p) := by rw [mul_sub, mul_one, mul_left_comm (a n) c, hprod]
    have hsum_pos : 0 < ∑ _j ∈ Finset.Ico K k, c := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)) hc
    have hbly := le_rpow_inv_sum_of_succ_le ha_nn (fun _ ↦ hc.le) hp hrec_a hk hsum_pos
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hbly
    have hpow := Real.rpow_le_rpow (ha_nn k) hbly (one_div_pos.mpr hα).le
    rw [one_div, Real.rpow_rpow_inv (hd k) hα.ne', ← Real.rpow_mul (by positivity)] at hpow
    rwa [show -(1 / p) * α⁻¹ = -(1 / (α * (ϑ - 1))) by dsimp only [p]; field_simp [hp.ne', hα.ne'],
      show p * (((k - K : ℕ) : ℝ) * c) = (ϑ - 1) * c * ((k - K : ℕ) : ℝ) by
        dsimp only [p]; ring] at hpow
  · have hϑ1 : ϑ = 1 := le_antisymm (not_lt.mp hgt) hϑ
    let q : ℝ := max 0 (1 - c)
    have hq_mem : q ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
    let ρ : ℝ := q ^ (1 / α); have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hq_mem.1 _
    refine ⟨ρ, ⟨hρ_nn, Real.rpow_lt_one hq_mem.1 hq_mem.2 (one_div_pos.mpr hα)⟩, fun k hk ↦ ?_⟩
    rw [ite_eq_right hgt]
    have hpow_le : ∀ m : ℕ, d (K + m) ^ α ≤ q ^ m * d K ^ α := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstepm := hstep (K + m) (Nat.le_add_right K m); rw [hϑ1, mul_one] at hstepm
        have h1c : d (K + m) ^ α - c * d (K + m) ^ α ≤ q * d (K + m) ^ α :=
          (show d (K + m) ^ α - c * d (K + m) ^ α = (1 - c) * d (K + m) ^ α by ring).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hd _) α))
        rw [← Nat.add_assoc]
        exact (hstepm.trans h1c).trans
          ((mul_le_mul_of_nonneg_left ih hq_mem.1).trans_eq (by rw [pow_succ', mul_assoc]))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.le; rw [Nat.add_sub_cancel_left]
    have hrhs_eq : (ρ ^ m * d K) ^ α = q ^ m * d K ^ α := by
      rw [Real.mul_rpow (pow_nonneg hρ_nn m) (hd K)]; congr 1
      rw [← Real.rpow_natCast ρ m, ← Real.rpow_natCast q m, ← Real.rpow_mul hρ_nn,
        mul_comm (m : ℝ) α, Real.rpow_mul hρ_nn,
        show ρ ^ α = q by dsimp only [ρ]; rw [one_div, Real.rpow_inv_rpow hq_mem.1 hα.ne']]
    exact (Real.rpow_le_rpow_iff (hd (K + m)) (mul_nonneg (pow_nonneg hρ_nn m) (hd K)) hα).mp
      ((hpow_le m).trans_eq hrhs_eq.symm)

/-- **Unified distance-recurrence rate theorem**: for any $1$-Lipschitz map $T$ on a complete
normed space with $\mathrm{Fix}(T) \neq \emptyset$, if $d_k = \mathrm{dist}(T^k(x_0),
\mathrm{Fix}(T))$ satisfies $d_{k+1}^\gamma \le d_k^\gamma - \mu d_k^{\gamma \vartheta}$ for all
$k \ge K$ (with $\gamma, \mu > 0$ and $\vartheta \ge 1$), then $(T^k(x_0))$ converges in norm to
a fixed point $x^* \in \mathrm{Fix}(T)$ at the explicit polynomial rate $O(k^{-1/(\gamma(\vartheta -
1))})$ when $\vartheta > 1$ or exponential rate $O(\rho^{k-K})$ when $\vartheta = 1$. -/
theorem tendsto_iterate_of_infDist_rpow_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : E → E} (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    {γ μ ϑ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hϑ : 1 ≤ ϑ) {x₀ : E} {K : ℕ}
    (hrec : ∀ k ≥ K, Metric.infDist (T^[k + 1] x₀) (Function.fixedPoints T) ^ γ ≤
      Metric.infDist (T^[k] x₀) (Function.fixedPoints T) ^ γ -
        μ * Metric.infDist (T^[k] x₀) (Function.fixedPoints T) ^ (γ * ϑ)) :
    ∃ xStar ∈ Function.fixedPoints T, ∃ C > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧ ∀ k > K, ‖T^[k] x₀ - xStar‖ ≤
        if 1 < ϑ then C * (k : ℝ) ^ (-(1 / (γ * (ϑ - 1)))) else C * ρ ^ (k - K) := by
  let d : ℕ → ℝ := fun k ↦ Metric.infDist (T^[k] x₀) (Function.fixedPoints T)
  have hd_nn : ∀ k, 0 ≤ d k := fun _ ↦ Metric.infDist_nonneg
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith_one hT x₀
  have htail_le : ∀ {k m : ℕ}, k ≤ m → ‖T^[m] x₀ - T^[k] x₀‖ ≤ 2 * d k := fun {k m} hkm ↦ by
    have hdiv : ‖T^[m] x₀ - T^[k] x₀‖ / 2 ≤ d k := (Metric.le_infDist hfix).mpr fun z hz ↦ by
      have hm_le := hfejer.dist_le_of_le hz hkm
      have htri := dist_triangle (T^[m] x₀) z (T^[k] x₀)
      rw [dist_comm z (T^[k] x₀), dist_eq_norm] at htri; linarith
    linarith
  obtain ⟨ρ, hρ, hd_bound⟩ := rpow_le_of_succ_rpow_le hd_nn hγ hμ hϑ hrec
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    by_cases hgt : 1 < ϑ
    · have hexp_pos : 0 < 1 / (γ * (ϑ - 1)) := by positivity [sub_pos.mpr hgt]
      refine squeeze_zero' (Eventually.of_forall hd_nn) (eventually_gt_atTop K |>.mono fun k hk ↦ by
        have hbk := hd_bound k hk; rwa [ite_eq_left hgt] at hbk)
        (((tendsto_rpow_neg_atTop hexp_pos).comp (Tendsto.const_mul_atTop
          (mul_pos (sub_pos.mpr hgt) hμ) (tendsto_natCast_atTop_atTop.comp
            (tendsto_sub_atTop_nat K)))).congr fun _ ↦ rfl)
    · have hpow_lim : Tendsto (fun k : ℕ ↦ ρ ^ (k - K) * d K) atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_apply] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
          hρ.1 hρ.2).comp (tendsto_sub_atTop_nat K)).mul_const (d K)
      refine squeeze_zero' (Eventually.of_forall hd_nn) ?_ hpow_lim
      filter_upwards [eventually_gt_atTop K] with k hk
      have hbk := hd_bound k hk; rwa [ite_eq_right hgt] at hbk
  have hcauchy : CauchySeq (fun k ↦ T^[k] x₀) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd_lim).2 (ε / 4) (by linarith))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmN : dist (T^[m] x₀) (T^[N] x₀) ≤ 2 * d N := by rw [dist_eq_norm]; exact htail_le hm
    have hnN : dist (T^[n] x₀) (T^[N] x₀) ≤ 2 * d N := by rw [dist_eq_norm]; exact htail_le hn
    have htri := dist_triangle (T^[m] x₀) (T^[N] x₀) (T^[n] x₀)
    rw [dist_comm (T^[N] x₀) (T^[n] x₀)] at htri; linarith [hN N le_rfl]
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar := fixedPt_of_tendsto_iterate hT.continuous hx_lim
  have hx_le_2d : ∀ k : ℕ, ‖T^[k] x₀ - xStar‖ ≤ 2 * d k := fun k ↦
    le_of_tendsto (by simpa only [norm_sub_rev] using (hx_lim.sub_const (T^[k] x₀)).norm)
      (eventually_ge_atTop k |>.mono fun _ hm ↦ htail_le hm)
  by_cases hgt : 1 < ϑ
  · let q : ℝ := 1 / (γ * (ϑ - 1)); have hq_pos : 0 < q := by positivity [sub_pos.mpr hgt]
    let C : ℝ := 2 * ((ϑ - 1) * μ) ^ (-q) * ((K + 1 : ℕ) : ℝ) ^ q
    refine ⟨xStar, hxStar, C, by positivity [sub_pos.mpr hgt], ρ, hρ, hx_lim, fun k hk ↦ ?_⟩
    rw [ite_eq_left hgt]; have hbk := hd_bound k hk; rw [ite_eq_left hgt] at hbk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_sub_pos : (0 : ℝ) < ((k - K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
    have hK_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hnat : (k : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * ((k - K : ℕ) : ℝ) := by
      have h1 : 1 ≤ k - K := Nat.sub_pos_of_lt hk
      exact_mod_cast (by nlinarith [Nat.add_sub_of_le hk.le] : k ≤ (K + 1) * (k - K))
    have hrpow_sub : ((k - K : ℕ) : ℝ) ^ (-q) ≤ ((K + 1 : ℕ) : ℝ) ^ q * (k : ℝ) ^ (-q) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hk_pos hnat (neg_nonpos.mpr hq_pos.le)
      rw [Real.mul_rpow hK_pos.le hk_sub_pos.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK_pos.le q)
      rwa [← mul_assoc, ← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    rw [Real.mul_rpow (by positivity [sub_pos.mpr hgt]) hk_sub_pos.le] at hbk
    calc ‖T^[k] x₀ - xStar‖ ≤ 2 * d k := hx_le_2d k
      _ ≤ 2 * (((ϑ - 1) * μ) ^ (-q) * ((k - K : ℕ) : ℝ) ^ (-q)) := by gcongr
      _ ≤ 2 * (((ϑ - 1) * μ) ^ (-q) * (((K + 1 : ℕ) : ℝ) ^ q * (k : ℝ) ^ (-q))) := by gcongr
      _ = C * (k : ℝ) ^ (-q) := by dsimp only [C]; ring
  · refine ⟨xStar, hxStar, max 1 (2 * d K), lt_max_of_lt_left zero_lt_one, ρ, hρ, hx_lim,
      fun k hk ↦ ?_⟩
    rw [ite_eq_right hgt]; have hbk := hd_bound k hk; rw [ite_eq_right hgt] at hbk
    calc ‖T^[k] x₀ - xStar‖ ≤ 2 * d k := hx_le_2d k
      _ ≤ (2 * d K) * ρ ^ (k - K) := (mul_le_mul_of_nonneg_left hbk zero_le_two).trans_eq (by ring)
      _ ≤ max 1 (2 * d K) * ρ ^ (k - K) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1 _)

private lemma exists_isBigO_pow_of_bound_Ico {f : ℕ → ℝ} {C ρ : ℝ}
    (hC : 0 < C) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hbd : ∀ k > 0, f k ≤ C * ρ ^ k)
    (hnn : ∀ k, 0 ≤ f k) :
    ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1, f =O[atTop] (fun k : ℕ ↦ ρ' ^ k) := by
  let ρ' : ℝ := max (1 / 2) ρ
  have hρ'_mem : ρ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hρ.2⟩
  refine ⟨ρ', hρ'_mem, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [Real.norm_of_nonneg (hnn k), Real.norm_of_nonneg (pow_nonneg hρ'_mem.1.le k)]
  exact (hbd k hk).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ.1 (le_max_right _ _) k) hC.le)

/-- **Global convergence rates under GAN and Hölder regularity**: if $T$ is
$(\gamma_1, \mu_1)$-generalized averaged and $(\gamma_2, \mu_2)$-Hölder regular on a complete
normed space, then for every $x_0 \in E$, $(T^k(x_0))$ converges in norm to a fixed point $x^* \in
\mathrm{Fix}(T)$ with $\|T^k(x_0) - x^*\| = O(k^{-\gamma_2 / (\gamma_1 (1 - \gamma_2))})$ when
$\gamma_2 < 1$, and $\|T^k(x_0) - x^*\| = O(\rho^k)$ for some $\rho \in (0, 1)$ when $\gamma_2
\ge 1$. -/
theorem IsGeneralizedAveraged.tendsto_iterate_of_isHolderRegular {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {γ₁ μ₁ γ₂ μ₂ : ℝ} {T : E → E}
    (hT : IsGeneralizedAveraged γ₁ μ₁ T) (hHR : IsHolderRegular γ₂ μ₂ T) (x₀ : E) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
      if γ₂ < 1 then
        (fun k : ℕ ↦ ‖T^[k] x₀ - xStar‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(γ₂ / (γ₁ * (1 - γ₂)))))
      else
        ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
          (fun k : ℕ ↦ ‖T^[k] x₀ - xStar‖) =O[atTop] (fun k : ℕ ↦ ρ ^ k) := by
  have hγ₁ := hT.pos_exp; have hμ₁ := hT.pos_const
  have hγ₂ := hHR.pos_exp; have hμ₂ := hHR.pos_const; have hfix := hHR.nonempty_fixedPoints
  let d : ℕ → ℝ := fun k ↦ Metric.infDist (T^[k] x₀) (Function.fixedPoints T)
  have hd_nn : ∀ k, 0 ≤ d k := fun _ ↦ Metric.infDist_nonneg
  let c : ℝ := μ₁ * μ₂ ^ (-(γ₁ / γ₂))
  have hc_pos : 0 < c := mul_pos hμ₁ (Real.rpow_pos_of_pos hμ₂ _)
  have hrec_base : ∀ k : ℕ, d (k + 1) ^ γ₁ ≤ d k ^ γ₁ - c * d k ^ (γ₁ / γ₂) := fun k ↦ by
    have hinf_step : d (k + 1) ^ γ₁ + μ₁ * ‖T^[k] x₀ - T^[k + 1] x₀‖ ^ γ₁ ≤ d k ^ γ₁ := by
      let A : ℝ := d (k + 1) ^ γ₁ + μ₁ * ‖T^[k] x₀ - T^[k + 1] x₀‖ ^ γ₁
      have hA_nn : 0 ≤ A := add_nonneg (Real.rpow_nonneg (hd_nn _) _)
        (mul_nonneg hμ₁.le (Real.rpow_nonneg (norm_nonneg _) _))
      have hA_le : A ^ (1 / γ₁) ≤ d k := (Metric.le_infDist hfix).mpr fun xHat hxHat ↦ by
        have hfp := hT.fixedPt_ineq (T^[k] x₀) hxHat
        have hd1 : d (k + 1) ^ γ₁ ≤ ‖T^[k + 1] x₀ - xHat‖ ^ γ₁ := Real.rpow_le_rpow (hd_nn _)
          (by simpa only [dist_eq_norm] using
            Metric.infDist_le_dist_of_mem (x := T^[k + 1] x₀) hxHat) hγ₁.le
        rw [Function.iterate_succ_apply'] at hd1
        have hAx : A ≤ ‖T^[k] x₀ - xHat‖ ^ γ₁ := by
          dsimp only [A]; rw [Function.iterate_succ_apply']; linarith
        calc A ^ (1 / γ₁) ≤ (‖T^[k] x₀ - xHat‖ ^ γ₁) ^ (1 / γ₁) :=
              Real.rpow_le_rpow hA_nn hAx (one_div_pos.mpr hγ₁).le
          _ = dist (T^[k] x₀) xHat := by
              rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hγ₁.ne', dist_eq_norm]
      calc A = (A ^ (1 / γ₁)) ^ γ₁ := by rw [one_div, Real.rpow_inv_rpow hA_nn hγ₁.ne']
        _ ≤ d k ^ γ₁ := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hA_le hγ₁.le
    have hhr_k : d k / μ₂ ≤ ‖T^[k] x₀ - T^[k + 1] x₀‖ ^ γ₂ := by
      rw [div_le_iff₀' hμ₂]; simpa only [Function.iterate_succ_apply'] using hHR.ineq (T^[k] x₀)
    have hhr_pow := Real.rpow_le_rpow (div_nonneg (hd_nn k) hμ₂.le) hhr_k (div_pos hγ₁ hγ₂).le
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hγ₂.ne', div_eq_mul_inv,
      Real.mul_rpow (hd_nn k) (inv_nonneg.mpr hμ₂.le), Real.inv_rpow hμ₂.le,
      ← Real.rpow_neg hμ₂.le, mul_comm] at hhr_pow
    have hmul := mul_le_mul_of_nonneg_left hhr_pow hμ₁.le; dsimp only [c]; linarith
  by_cases hlt : γ₂ < 1
  · let ϑ : ℝ := 1 / γ₂; have hϑ : 1 < ϑ := one_lt_one_div hγ₂ hlt
    obtain ⟨xStar, hxStar, C, -, _, -, hx_lim, hbound⟩ := tendsto_iterate_of_infDist_rpow_le
      hT.lipschitzWith_one hfix hγ₁ hc_pos hϑ.le fun k _ ↦ by
        simpa only [ϑ, mul_one_div] using hrec_base k
    refine ⟨xStar, hxStar, hx_lim, ?_⟩; rw [ite_eq_left hlt]
    have hexp_eq : 1 / (γ₁ * (ϑ - 1)) = γ₂ / (γ₁ * (1 - γ₂)) := by
      dsimp only [ϑ]; field_simp [hγ₁.ne', hγ₂.ne', (sub_pos.mpr hlt).ne']
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hbk := hbound k hk; rw [ite_eq_left hϑ, hexp_eq] at hbk
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]; exact hbk
  · have hge : 1 ≤ γ₂ := not_lt.mp hlt
    have hd_anti : Antitone d :=
      (isFejerMonotone_iterate_of_lipschitzWith_one hT.lipschitzWith_one x₀).antitone_infDist hfix
    have hrun : ∀ {c' : ℝ}, 0 < c' → (∀ k ≥ 0, d (k + 1) ^ γ₁ ≤ d k ^ γ₁ - c' * d k ^ (γ₁ * 1)) →
        ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) ∧
          ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, (fun k : ℕ ↦ ‖T^[k] x₀ - xStar‖) =O[atTop] (fun k : ℕ ↦ ρ ^ k) :=
      fun hc' hrec1 ↦ by
      obtain ⟨xStar, hxStar, C, hC, ρ, hρ, hx_lim, hbound⟩ :=
        tendsto_iterate_of_infDist_rpow_le hT.lipschitzWith_one hfix hγ₁ hc' le_rfl hrec1
      refine ⟨xStar, hxStar, hx_lim, exists_isBigO_pow_of_bound_Ico hC hρ (fun k hk ↦ ?_)
        (fun _ ↦ norm_nonneg _)⟩
      have hbk := hbound k hk; rwa [ite_eq_right (lt_irrefl (1 : ℝ)), Nat.sub_zero] at hbk
    rcases eq_or_lt_of_le (hd_nn 0) with hd0 | hd0_pos
    · have hd_zero : ∀ k : ℕ, d k = 0 := fun k ↦
        le_antisymm (by simpa [← hd0] using hd_anti (Nat.zero_le k)) (hd_nn k)
      obtain ⟨xStar, hxStar, hx_lim, hres⟩ := hrun hc_pos fun k _ ↦ by
        simp only [d, hd_zero, Real.zero_rpow hγ₁.ne', Real.zero_rpow (mul_pos hγ₁ zero_lt_one).ne',
          mul_zero, sub_zero, le_refl]
      exact ⟨xStar, hxStar, hx_lim, by rw [ite_eq_right hlt]; exact hres⟩
    · let c' : ℝ := c * d 0 ^ (γ₁ * (1 / γ₂ - 1))
      obtain ⟨xStar, hxStar, hx_lim, hres⟩ :=
        hrun (mul_pos hc_pos (Real.rpow_pos_of_pos hd0_pos _)) fun k _ ↦ by
        rcases eq_or_lt_of_le (hd_nn k) with hdk0 | hdk_pos
        · have hdk1 : d (k + 1) = 0 :=
            le_antisymm (by simpa [← hdk0] using hd_anti (Nat.le_succ k)) (hd_nn _)
          simp only [d] at hdk0 hdk1 ⊢
          rw [hdk1, ← hdk0, mul_one, Real.zero_rpow hγ₁.ne', mul_zero, sub_zero]
        · have hrpow_ge := Real.rpow_le_rpow_of_nonpos hdk_pos (hd_anti (Nat.zero_le k))
            (mul_nonpos_of_nonneg_of_nonpos hγ₁.le (sub_nonpos.mpr (div_le_one_of_le₀ hge hγ₂.le)))
          have hmul_eq : d k ^ (γ₁ * (1 / γ₂ - 1)) * d k ^ γ₁ = d k ^ (γ₁ / γ₂) := by
            rw [← Real.rpow_add hdk_pos]; congr 1; ring
          have hmul_c : c' * d k ^ (γ₁ * 1) ≤ c * d k ^ (γ₁ / γ₂) := by
            rw [mul_one, ← hmul_eq]; dsimp only [c']; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_ge
              (Real.rpow_nonneg hdk_pos.le γ₁)) hc_pos.le
          linarith [hrec_base k]
      exact ⟨xStar, hxStar, hx_lim, by rw [ite_eq_right hlt]; exact hres⟩

end HolderRegularAndGlobalRates

/-! ### Separation and Sharpness Witnesses -/

section Witnesses

/-- The identity map is $(\gamma, \mu)$-Hölder regular for all $\gamma > 0$ and $\mu > 0$. -/
theorem isHolderRegular_id {E : Type*} [NormedAddCommGroup E] {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) : IsHolderRegular γ μ (id : E → E) := by
  refine ⟨hγ, hμ, ⟨0, rfl⟩, fun x ↦ ?_⟩
  rw [Metric.infDist_zero_of_mem (by rfl : x ∈ Function.fixedPoints (id : E → E))]; positivity

/-- On any real normed space, $x \mapsto \frac{1}{2} x$ is $(1, 2)$-Hölder regular. -/
theorem isHolderRegular_half_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsHolderRegular 1 2 (fun x : E ↦ (1 / 2 : ℝ) • x) := by
  refine ⟨zero_lt_one, zero_lt_two, ⟨0, smul_zero _⟩, fun x ↦ ?_⟩
  rw [Real.rpow_one]
  have hres : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by
    nth_rw 1 [← one_smul ℝ x]; rw [← sub_smul]; norm_num
  calc Metric.infDist x (Function.fixedPoints fun z : E ↦ (1 / 2 : ℝ) • z)
      ≤ dist x 0 := Metric.infDist_le_dist_of_mem (smul_zero _)
    _ = ‖x‖ := dist_zero_right x
    _ = 2 * ‖x - (1 / 2 : ℝ) • x‖ := by
        rw [hres, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

/-- The map $x \mapsto \max(x, 0)$ on $\mathbb{R}$ is $(1, 1)$-GAN and $(1, 1)$-Hölder regular. -/
theorem isHolderRegular_max_zero :
    IsGeneralizedAveraged 1 1 (fun x : ℝ ↦ max x 0) ∧
      IsHolderRegular 1 1 (fun x : ℝ ↦ max x 0) := by
  have hLip : LipschitzWith 1 (fun x : ℝ ↦ max x 0) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact abs_max_sub_max_le_abs x y 0
  refine ⟨monotone_isGeneralizedAveraged_one (fun _ _ hxy ↦ max_le_max_right 0 hxy) hLip,
    zero_lt_one, zero_lt_one, ⟨0, max_self 0⟩, fun x ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  rcases le_total 0 x with hx | hx
  · have hxfix : x ∈ Function.fixedPoints (fun z : ℝ ↦ max z 0) := max_eq_left hx
    rw [Metric.infDist_zero_of_mem hxfix]; exact norm_nonneg _
  · calc Metric.infDist x (Function.fixedPoints fun z : ℝ ↦ max z 0)
        ≤ dist x 0 := Metric.infDist_le_dist_of_mem (max_self 0)
      _ = ‖x - max x 0‖ := by rw [max_eq_right hx, sub_zero, dist_zero_right]

/-- $x \mapsto \max(x, 0)$ on $\mathbb{R}$ is not fixed-point $\rho$-contractive for any $\rho$,
separating `IsHolderRegular 1` from `IsFPContractive`. -/
theorem not_isFPContractive_max_zero (ρ : ℝ) : ¬ IsFPContractive ρ (fun x : ℝ ↦ max x 0) := by
  intro hfp; obtain ⟨hρ, -, hcontr⟩ := isFPContractive_iff.mp hfp
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; let xBar : ℝ := 1 / (1 - ρ)
  have hxBar_pos : 0 ≤ xBar := (one_div_pos.mpr h1ρ).le
  have hx_not_fix : (-1 : ℝ) ∉ Function.fixedPoints (fun z : ℝ ↦ max z 0) := fun h ↦ by
    have heq : max (-1 : ℝ) 0 = -1 := h; norm_num at heq
  have hbd := hcontr (-1) hx_not_fix xBar (max_eq_left hxBar_pos)
  rw [show max (-1 : ℝ) 0 = 0 by norm_num, zero_sub, norm_neg, Real.norm_of_nonneg hxBar_pos,
    Real.norm_eq_abs, abs_of_neg (by linarith : (-1 : ℝ) - xBar < 0)] at hbd
  have hcancel : (1 - ρ) * xBar = 1 := by dsimp only [xBar]; field_simp [h1ρ.ne']
  linarith [hρ.2]

/-- **Soft-thresholding separation witness**: for every $\lambda > 0$, scalar soft thresholding
$S_\lambda$ fails to be $(\gamma, \mu)$-Hölder regular for all $\gamma, \mu \in \mathbb{R}$. -/
theorem not_isHolderRegular_softThreshold {lam : ℝ} (hlam : 0 < lam) (γ μ : ℝ) :
    ¬ IsHolderRegular γ μ (Real.softThreshold lam) := by
  intro hHR
  have hfix_eq : Function.fixedPoints (Real.softThreshold lam) = {0} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ Set.mem_singleton_iff.mp hy ▸
      Real.softThreshold_zero_right_of_nonneg hlam.le⟩
    have heq : y - Real.softThreshold lam y = 0 := sub_eq_zero.mpr hy.symm
    rw [Real.sub_softThreshold_eq_min_max hlam.le y] at heq
    have hmax0 : max y (-lam) = 0 := by
      by_contra hne
      have hmin_lt : max y (-lam) < lam := by
        by_contra hge; push Not at hge; rw [min_eq_right hge] at heq; linarith
      rw [min_eq_left hmin_lt.le] at heq; exact hne heq
    rcases le_total y (-lam) with hy_le | hy_ge
    · rw [max_eq_right hy_le] at hmax0; linarith
    · simp only [Set.mem_singleton_iff]; rwa [max_eq_left hy_ge] at hmax0
  let x : ℝ := max (lam + 1) (μ * lam ^ γ + 1)
  have hx_gt : lam < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hineq := hHR.ineq x
  rw [hfix_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (hlam.trans hx_gt),
    Real.softThreshold_of_ge hlam.le hx_gt.le, show x - (x - lam) = lam by ring,
    Real.norm_of_nonneg hlam.le] at hineq
  linarith [le_max_right (lam + 1) (μ * lam ^ γ + 1)]

private lemma fixedPoints_sub_cube : Function.fixedPoints (fun x : ℝ ↦ x - x ^ 3) = {0} := by
  ext y
  exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (eq_zero_of_pow_eq_zero (n := 3) (by
    have heq : y - y ^ 3 = y := hy; linarith)),
    fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; change (0 : ℝ) - 0 ^ 3 = 0; norm_num⟩

/-- The cubic map $x \mapsto x - x^3$ on $\mathbb{R}$ is $(1/3, 1)$-Hölder regular. -/
theorem isHolderRegular_sub_cube : IsHolderRegular (1 / 3) 1 (fun x : ℝ ↦ x - x ^ 3) := by
  refine ⟨by norm_num, zero_lt_one, ⟨0, by rw [fixedPoints_sub_cube]; rfl⟩, fun x ↦ ?_⟩
  rw [fixedPoints_sub_cube, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul,
    show x - (x - x ^ 3) = x ^ 3 by ring, Real.norm_eq_abs, abs_pow,
    ← Real.rpow_natCast |x| 3, ← Real.rpow_mul (abs_nonneg x)]; norm_num

/-- The cubic map $x \mapsto x - x^3$ fails $(\gamma, \mu)$-Hölder regularity for $\gamma > 1/3$. -/
theorem not_isHolderRegular_sub_cube {γ μ : ℝ} (hγ : 1 / 3 < γ) :
    ¬ IsHolderRegular γ μ (fun x : ℝ ↦ x - x ^ 3) := by
  intro hHR; have hμ := hHR.pos_const; have hexp : 0 < 3 * γ - 1 := by linarith
  let x : ℝ := (2 * μ) ^ (-(1 / (3 * γ - 1)))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hx_pow : x ^ (3 * γ - 1) = (2 * μ)⁻¹ := by
    dsimp only [x]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hexp.ne', Real.rpow_neg_one]
  have hineq := hHR.ineq x
  rw [fixedPoints_sub_cube, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos,
    show x - (x - x ^ 3) = x ^ 3 by ring, Real.norm_eq_abs, abs_of_pos (pow_pos hx_pos 3),
    ← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le] at hineq
  have hsplit : x ^ ((3 : ℕ) * γ) = x * x ^ (3 * γ - 1) := by
    push_cast
    calc x ^ ((3 : ℝ) * γ) = x ^ (1 + (3 * γ - 1)) := by ring_nf
      _ = x * x ^ (3 * γ - 1) := Real.rpow_one_add' hx_pos.le (by linarith)
  rw [hsplit, hx_pow, show μ * (x * (2 * μ)⁻¹) = x / 2 by field_simp [hμ.ne']] at hineq; linarith

end Witnesses

end PaperLib.GeneralizedAveraged
