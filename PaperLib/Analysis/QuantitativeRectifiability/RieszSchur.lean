module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszCancellation

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Correlation Decay and Schur-Test $L^2$ Bound (Theorem 1A)

This module proves the unconditional $L^2$ square-function bound for the tent-averaged Riesz
cancellation operator $R_{j,k}$ on any $(n, C)$-Ahlfors–David regular (ADR) subset
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Kernel $L^2$ and correlation decay**: exact cancellation of `rieszCancelKernel` combined
   with off-diagonal Lipschitz regularity gives the dyadic-shell correlation bound
   $|H(x_1, x_2)| \le C_H(n, C) \, 2^{-|m_1 - m_2|/2} \, t \, (t + \|x_1 - x_2\|)^{-(n+1)}$
   where $t = 2^{\max(m_1, m_2)}$.
2. **Schur-test $L^2$ bound (Theorem 1A)**: combining Fubini's theorem, self-duality on bounded
   shell unions, weighted AM–GM, the dyadic shell Schur integral bound
   `IsADRegularSetWith.lintegral_nearShell_schur_le`, and monotone exhaustion yields
   $\int_{\mathrm{nearSet}\; E} (R_{j,k} f(x))^2 \, \mathrm{dist}(x, E)^{-1} \, dx \le
   C_{\mathrm{can}}(n, C) \int_E f(y)^2 \, d\mathcal{H}^n(y)$
   for all $f \in L^2(\mathcal{H}^n \llcorner_E)$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Kernel $L^2$ Bounds and Off-Diagonal Correlation Decay -/

section CorrelationDecay

/-- Explicit size constant appearing in `IsADRegularSetWith.abs_rieszCancelKernel_le`. -/
private noncomputable def cancelSizeConst (n : ℕ) (C : ℝ) : ℝ :=
  ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) +
    4 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
      (2 : ℝ) ^ (n + 1) * (9 : ℝ) ^ (n + 1) * C ^ 2

private lemma cancelSizeConst_pos (n : ℕ) {C : ℝ} (hC : 0 < C) : 0 < cancelSizeConst n C := by
  unfold cancelSizeConst; positivity

/-- Scaling comparison for negative integer-cast real powers: if $b \le c \cdot a$ with
$b, c > 0$, then $a^{-k} \le c^k b^{-k}$. -/
private lemma rpow_neg_nat_le_mul {a b c : ℝ} {k : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : b ≤ c * a) : a ^ (-(k : ℝ)) ≤ c ^ k * b ^ (-(k : ℝ)) := by
  have ha : 0 < a := by nlinarith
  have h1 : (c * a) ^ (-(k : ℝ)) ≤ b ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hb h (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.mul_rpow hc.le ha.le] at h1
  have hcinv : c ^ k * c ^ (-(k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast c k, ← Real.rpow_add hc]; simp
  calc a ^ (-(k : ℝ)) = c ^ k * (c ^ (-(k : ℝ)) * a ^ (-(k : ℝ))) := by
        rw [← mul_assoc, hcinv, one_mul]
    _ ≤ c ^ k * b ^ (-(k : ℝ)) := by gcongr

/-- Correlation kernel
$H_{j,k}(x_1, x_2) = \int_E K_{\mathrm{can}}(x_1, y) K_{\mathrm{can}}(x_2, y)
\, d\mathcal{H}^n(y)$. -/
noncomputable def rieszCancelCorr (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ y in E, rieszCancelKernel n j k E x₁ y * rieszCancelKernel n j k E x₂ y ∂μH[n]

/-- Symmetry of the correlation kernel `rieszCancelCorr` in its two spatial arguments. -/
theorem rieszCancelCorr_comm (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszCancelCorr n j k E x₁ x₂ = rieszCancelCorr n j k E x₂ x₁ := by
  simp only [rieszCancelCorr, mul_comm]

/-- For $x \in \mathrm{nearSet}\; E$, the cancellation kernel $y \mapsto K_{\mathrm{can}}(x, y)$
is both integrable and square-integrable on $(E, \mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.memLp_rieszCancelKernel {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    MemLp (fun y ↦ rieszCancelKernel n j k E x y) 2 (μH[n].restrict E) ∧
      IntegrableOn (fun y ↦ rieszCancelKernel n j k E x y) E μH[n] := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  have hcont : ContinuousOn (fun y ↦ rieszCancelKernel n j k E x y) E :=
    (hE.continuousOn_rieszCancelKernel_prod hn j k).comp (f := fun y ↦ (x, y))
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  have hmeas : AEStronglyMeasurable (fun y ↦ rieszCancelKernel n j k E x y) (μH[n].restrict E) :=
    hcont.aestronglyMeasurable hE.isClosed.measurableSet
  have hsz_abs : ∀ᵐ y ∂(μH[n].restrict E),
      ‖rieszCancelKernel n j k E x y‖ ≤
        (cancelSizeConst n C * t) * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    rw [Real.norm_eq_abs]
    dsimp only [cancelSizeConst, t]
    exact hE.abs_rieszCancelKernel_le hn j k hx hy
  exact ⟨((hE.memLp_add_norm_rpow_neg hn x ht zero_lt_one).const_mul
      (cancelSizeConst n C * t)).mono' hmeas hsz_abs,
    ((hE.integrable_add_norm_rpow_neg hn x ht zero_lt_one).const_mul
      (cancelSizeConst n C * t)).mono' hmeas hsz_abs⟩

/-- Quantitative $L^2$ norm bound for $y \mapsto K_{\mathrm{can}}(x, y)$ on $E$. -/
private lemma lintegral_rieszCancelKernel_sq_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    ∫⁻ y in E, ENNReal.ofReal ((rieszCancelKernel n j k E x y) ^ 2) ∂μH[n] ≤
      ENNReal.ofReal ((cancelSizeConst n C) ^ 2 *
        ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-((n : ℝ) + 2)))) *
        (Metric.infDist x E) ^ (-(n : ℝ))) := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  have hbound : ∫⁻ y in E, ENNReal.ofReal ((rieszCancelKernel n j k E x y) ^ 2) ∂μH[n] ≤
      ENNReal.ofReal ((cancelSizeConst n C) ^ 2 * t ^ 2) *
        ∫⁻ y in E, ENNReal.ofReal ((t + ‖x - y‖) ^ (-((n : ℝ) + ((n : ℝ) + 2)))) ∂μH[n] := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hE.isClosed.measurableSet fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (rieszCancelKernel n j k E x y) ^ 2 ≤
        (cancelSizeConst n C * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hE.abs_rieszCancelKernel_le hn j k hx hy) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((t + ‖x - y‖) ^ _) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; congr 1; push_cast; ring
  refine hbound.trans ((mul_le_mul_right
    (hE.lintegral_add_norm_rpow_neg_le hn x ht (by positivity : 0 < (n : ℝ) + 2)) _).trans ?_)
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-((n : ℝ) + 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have htpow : t ^ 2 * t ^ (-((n : ℝ) + 2)) = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
  calc (cancelSizeConst n C) ^ 2 * t ^ 2 *
        ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-((n : ℝ) + 2))) *
          t ^ (-((n : ℝ) + 2)))
      = (cancelSizeConst n C) ^ 2 *
          ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-((n : ℝ) + 2)))) *
          (t ^ 2 * t ^ (-((n : ℝ) + 2))) := by ring
    _ = _ := by rw [htpow]

/-- Off-diagonal difference bound for `rieszCancelKernel` on the inner ball $B(y_1, D / 8)$. -/
private lemma abs_rieszCancelKernel_sub_le_on_ball {n : ℕ} {C L_K : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (hLK_pos : 0 < L_K)
    (hLK : ∀ (j k : Fin (n + 1)) {x y : EuclideanSpace ℝ (Fin (n + 1))},
      x ≠ 0 → ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x‖ →
      |rieszDerivKernel n j k x - rieszDerivKernel n j k y| ≤
        L_K * ‖x - y‖ * ‖x‖ ^ (-((n : ℝ) + 2)))
    (j k : Fin (n + 1)) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂)
    {x₁ x₂ y₁ y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₁ : x₁ ∈ nearShell E m₁) (hx₂ : x₂ ∈ nearShell E m₂)
    (hy₁E : y₁ ∈ E) (hdist₁ : dist x₁ y₁ = Metric.infDist x₁ E)
    (_hyE : y ∈ E) (hyB : y ∈ Metric.ball y₁ (((2 : ℝ) ^ m₂ + ‖x₁ - x₂‖) / 8)) :
    let t := (2 : ℝ) ^ m₂
    let D := t + ‖x₁ - x₂‖
    |rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁| ≤
      (2 * (4 : ℝ) ^ (n + 2) * L_K +
        (128 : ℝ) ^ (n + 2) *
          (2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
            (2 : ℝ) ^ (n + 1) * C) * C) *
        t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2)) := by
  intro t D
  have hC_pos := hE.pos_constant
  set s : ℝ := (2 : ℝ) ^ m₁
  have hs_pos : 0 < s := zpow_pos zero_lt_two m₁
  have ht_pos : 0 < t := zpow_pos zero_lt_two m₂
  have hst : s ≤ t := zpow_le_zpow_right₀ one_le_two hm
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set t₁ : ℝ := Metric.infDist x₁ E
  set t₂ : ℝ := Metric.infDist x₂ E
  have ht₁_lt : t₁ < 2 * s := by
    have := hx₁.2.2.2; rw [zpow_add_one₀ two_ne_zero] at this; linarith
  have ht₂_lo : t ≤ t₂ := hx₂.2.2.1
  have ht₂_lt : t₂ < 2 * t := by
    have := hx₂.2.2.2; rw [zpow_add_one₀ two_ne_zero] at this; linarith
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht_pos ht₂_lo
  have hx₂y₁_ge_t : t ≤ ‖x₂ - y₁‖ := by
    have h1 : t₂ ≤ dist x₂ y₁ := Metric.infDist_le_dist_of_mem hy₁E
    rw [dist_eq_norm] at h1; linarith
  have hD_le_4 : D ≤ 4 * ‖x₂ - y₁‖ := by
    have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - y₁‖ + ‖y₁ - x₂‖ := by
      simpa [dist_eq_norm] using dist_triangle x₁ y₁ x₂
    have hxy₁ : ‖x₁ - y₁‖ = t₁ := by rw [← dist_eq_norm, hdist₁]
    rw [norm_sub_rev y₁ x₂] at htri; dsimp only [D]; linarith
  have hyy₁_lt : ‖y - y₁‖ < D / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
  have hhalf : ‖(x₂ - y₁) - (x₂ - y)‖ ≤ (1 / 2 : ℝ) * ‖x₂ - y₁‖ := by
    have heq : (x₂ - y₁) - (x₂ - y) = y - y₁ := by abel
    rw [heq]; linarith
  have hx₂y₁_ne : x₂ - y₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₂.1.1 (h ▸ hy₁E)
  have hx₂y_ge : D / 8 ≤ ‖x₂ - y‖ := by
    have htri : ‖x₂ - y₁‖ ≤ ‖x₂ - y‖ + ‖y - y₁‖ := by
      simpa [dist_eq_norm] using dist_triangle x₂ y y₁
    linarith
  have hdiff_split : rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁ =
      t₂ * (rieszDerivKernel n j k (x₂ - y) - rieszDerivKernel n j k (x₂ - y₁)) -
      rieszThetaOne n j k E x₂ * (tentWeight n E x₂)⁻¹ *
        (rTentKer E x₂ y - rTentKer E x₂ y₁) := by
    rw [rieszCancelKernel_def, rieszCancelKernel_def]; ring
  have hterm1 : |t₂ * (rieszDerivKernel n j k (x₂ - y) - rieszDerivKernel n j k (x₂ - y₁))| ≤
      (2 * (4 : ℝ) ^ (n + 2) * L_K) * t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2)) := by
    rw [abs_mul, abs_of_pos ht₂_pos, abs_sub_comm]
    have hlip := hLK j k hx₂y₁_ne hhalf
    have hsub_eq : (x₂ - y₁) - (x₂ - y) = y - y₁ := by abel
    rw [hsub_eq] at hlip
    have hpow : ‖x₂ - y₁‖ ^ (-((n : ℝ) + 2)) ≤ (4 : ℝ) ^ (n + 2) * D ^ (-((n : ℝ) + 2)) := by
      simpa [Nat.cast_add] using rpow_neg_nat_le_mul (k := n + 2) hD_pos (by norm_num) hD_le_4
    calc t₂ * |rieszDerivKernel n j k (x₂ - y₁) - rieszDerivKernel n j k (x₂ - y)|
        ≤ (2 * t) * (L_K * ‖y - y₁‖ * ((4 : ℝ) ^ (n + 2) * D ^ (-((n : ℝ) + 2)))) := by
            refine mul_le_mul ht₂_lt.le
              (hlip.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
              (abs_nonneg _) (by positivity)
      _ = (2 * (4 : ℝ) ^ (n + 2) * L_K) * t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2)) := by ring
  set Cθ : ℝ := 2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
    (2 : ℝ) ^ (n + 1) * C
  have hterm2 : |rieszThetaOne n j k E x₂ * (tentWeight n E x₂)⁻¹ *
      (rTentKer E x₂ y - rTentKer E x₂ y₁)| ≤
      ((128 : ℝ) ^ (n + 2) * Cθ * C) * t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2)) := by
    by_cases hfar : 128 * t ≤ D
    · have h1 : 8 * t₂ ≤ ‖x₂ - y‖ := by linarith
      have h2 : 8 * t₂ ≤ ‖x₂ - y₁‖ := by linarith
      rw [tentKernel_eq_zero_of_le ht₂_pos h1, tentKernel_eq_zero_of_le ht₂_pos h2,
        sub_self, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ht_pos.le) (norm_nonneg _))
        (Real.rpow_nonneg hD_pos.le _)
    · push Not at hfar
      have hwinv : (tentWeight n E x₂)⁻¹ ≤ C * (t ^ n)⁻¹ := by
        have hlo : C⁻¹ * t ^ n ≤ tentWeight n E x₂ :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht₂_lo n) (by positivity)).trans
            (hE.tentWeight_bounds hn hx₂.1).1
        simpa [mul_inv, inv_inv, mul_comm] using inv_anti₀ (by positivity : 0 < C⁻¹ * t ^ n) hlo
      have hlip_tent : |rTentKer E x₂ y - rTentKer E x₂ y₁| ≤ ‖y - y₁‖ / (4 * t) :=
        (abs_rTentKer_sub_le ht₂_pos).trans (by gcongr)
      have hpow128 : t ^ (-((n : ℝ) + 2)) ≤ (128 : ℝ) ^ (n + 2) * D ^ (-((n : ℝ) + 2)) := by
        simpa [Nat.cast_add] using rpow_neg_nat_le_mul (k := n + 2) hD_pos (by norm_num) hfar.le
      have htn_eq : (t ^ n)⁻¹ / t = t * t ^ (-((n : ℝ) + 2)) := by
        have h1 : t ^ (1 : ℝ) * t ^ (-((n : ℝ) + 2)) = t ^ (-((n : ℝ) + 1)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        rw [Real.rpow_one] at h1
        rw [h1, div_eq_mul_inv, ← Real.rpow_natCast t n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
        congr 1; ring
      have hwnn : 0 ≤ (tentWeight n E x₂)⁻¹ := inv_nonneg.mpr (hE.tentWeight_pos hn hx₂.1).le
      have hθle : |rieszThetaOne n j k E x₂| ≤ Cθ := hE.abs_rieszThetaOne_le hn j k hx₂.1.1
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hE.tentWeight_pos hn hx₂.1))]
      calc |rieszThetaOne n j k E x₂| * (tentWeight n E x₂)⁻¹ *
              |rTentKer E x₂ y - rTentKer E x₂ y₁|
          ≤ Cθ * (C * (t ^ n)⁻¹) * (‖y - y₁‖ / (4 * t)) :=
              mul_le_mul (mul_le_mul hθle hwinv hwnn (by positivity)) hlip_tent (abs_nonneg _)
                (by positivity)
        _ ≤ Cθ * (C * (t ^ n)⁻¹) * (‖y - y₁‖ / t) := by
              have : ‖y - y₁‖ / (4 * t) ≤ ‖y - y₁‖ / t := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_left (inv_anti₀ ht_pos (by linarith)) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = Cθ * C * ‖y - y₁‖ * ((t ^ n)⁻¹ / t) := by ring
        _ = Cθ * C * ‖y - y₁‖ * (t * t ^ (-((n : ℝ) + 2))) := by rw [htn_eq]
        _ ≤ Cθ * C * ‖y - y₁‖ * (t * ((128 : ℝ) ^ (n + 2) * D ^ (-((n : ℝ) + 2)))) := by gcongr
        _ = ((128 : ℝ) ^ (n + 2) * Cθ * C) * t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2)) := by ring
  rw [hdiff_split]
  exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [Cθ]; ring))

/-- Correlation decay for ordered dyadic shells $m_1 \le m_2$. -/
private lemma abs_rieszCancelCorr_le_of_le {n : ℕ} {C L_K : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (hLK_pos : 0 < L_K)
    (hLK : ∀ (j k : Fin (n + 1)) {x y : EuclideanSpace ℝ (Fin (n + 1))},
      x ≠ 0 → ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x‖ →
      |rieszDerivKernel n j k x - rieszDerivKernel n j k y| ≤
        L_K * ‖x - y‖ * ‖x‖ ^ (-((n : ℝ) + 2)))
    (j k : Fin (n + 1)) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₁ : x₁ ∈ nearShell E m₁) (hx₂ : x₂ ∈ nearShell E m₂) :
    let C_sz := cancelSizeConst n C
    let C_diff := 2 * (4 : ℝ) ^ (n + 2) * L_K +
      (128 : ℝ) ^ (n + 2) *
        (2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
          (2 : ℝ) ^ (n + 1) * C) * C
    let C_ball := (20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C /
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let C_ann := (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-(1 : ℝ)))
    |rieszCancelCorr n j k E x₁ x₂| ≤
      (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball +
        32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann +
        2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
        (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * (2 : ℝ) ^ m₂ *
        ((2 : ℝ) ^ m₂ + ‖x₁ - x₂‖) ^ (-((n : ℝ) + 1)) := by
  intro C_sz C_diff C_ball C_ann
  have hC_pos := hE.pos_constant
  have hCsz_pos : 0 < C_sz := cancelSizeConst_pos n hC_pos
  have hCdiff_pos : 0 < C_diff := by dsimp only [C_diff]; positivity
  have h1sub_half : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have h1sub_one : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hCball_pos : 0 < C_ball := by dsimp only [C_ball]; positivity
  have hCann_pos : 0 < C_ann := by dsimp only [C_ann]; positivity
  set s : ℝ := (2 : ℝ) ^ m₁
  set t : ℝ := (2 : ℝ) ^ m₂
  set D : ℝ := t + ‖x₁ - x₂‖
  have hs_pos : 0 < s := zpow_pos zero_lt_two m₁
  have ht_pos : 0 < t := zpow_pos zero_lt_two m₂
  have hst : s ≤ t := zpow_le_zpow_right₀ one_le_two hm
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have htD : t ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  set t₁ : ℝ := Metric.infDist x₁ E
  set t₂ : ℝ := Metric.infDist x₂ E
  have ht₁_lo : s ≤ t₁ := hx₁.2.2.1
  have ht₁_lt : t₁ < 2 * s := by
    have := hx₁.2.2.2; rw [zpow_add_one₀ two_ne_zero] at this; linarith
  have ht₂_lo : t ≤ t₂ := hx₂.2.2.1
  have ht₂_lt : t₂ < 2 * t := by
    have := hx₂.2.2.2; rw [zpow_add_one₀ two_ne_zero] at this; linarith
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hs_pos ht₁_lo
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht_pos ht₂_lo
  obtain ⟨y₁, hy₁E, hdist₁⟩ := exists_dist_eq_infDist hE.isClosed hE.nonempty x₁
  have hx₁y₁ : ‖x₁ - y₁‖ = t₁ := by rw [← dist_eq_norm, hdist₁]
  have hD_le_4 : D ≤ 4 * ‖x₂ - y₁‖ := by
    have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - y₁‖ + ‖y₁ - x₂‖ := by
      simpa [dist_eq_norm] using dist_triangle x₁ y₁ x₂
    have h1 : t₂ ≤ ‖x₂ - y₁‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x₂) hy₁E
    rw [norm_sub_rev y₁ x₂] at htri
    dsimp only [D]; linarith
  -- Exact cancellation subtracts `rieszCancelKernel n j k E x₂ y₁`.
  have hcorr_eq : rieszCancelCorr n j k E x₁ x₂ =
      ∫ y in E, rieszCancelKernel n j k E x₁ y *
        (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁) ∂μH[n] := by
    have h1 : IntegrableOn (fun y ↦ rieszCancelKernel n j k E x₁ y *
        rieszCancelKernel n j k E x₂ y) E μH[n] :=
      (hE.memLp_rieszCancelKernel hn j k hx₁.1).1.integrable_mul
        (hE.memLp_rieszCancelKernel hn j k hx₂.1).1
    have h2 : IntegrableOn (fun y ↦ rieszCancelKernel n j k E x₁ y *
        rieszCancelKernel n j k E x₂ y₁) E μH[n] :=
      (hE.memLp_rieszCancelKernel hn j k hx₁.1).2.mul_const _
    have hfun : (fun y ↦ rieszCancelKernel n j k E x₁ y *
        (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁)) =
        fun y ↦ rieszCancelKernel n j k E x₁ y * rieszCancelKernel n j k E x₂ y -
          rieszCancelKernel n j k E x₁ y * rieszCancelKernel n j k E x₂ y₁ := by
      ext y; ring
    rw [hfun, integral_sub h1 h2, integral_mul_const,
      hE.integral_rieszCancelKernel_eq_zero hn j k hx₁.1, zero_mul, sub_zero]
    rfl
  -- Helper: `|K_can(x₁, y)| ≤ 2 * 3^(n+1) * C_sz * s * (s + ‖y₁ - y‖)^{-(n+1)}`.
  have hK1_le (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ E) :
      |rieszCancelKernel n j k E x₁ y| ≤
        2 * (3 : ℝ) ^ (n + 1) * C_sz * s * (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by
    have htri : s + ‖y₁ - y‖ ≤ 3 * (t₁ + ‖x₁ - y‖) := by
      have h := dist_triangle y₁ x₁ y
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev y₁ x₁, hx₁y₁] at h
      have := norm_nonneg (x₁ - y)
      linarith
    have hpow' : (t₁ + ‖x₁ - y‖) ^ (-((n : ℝ) + 1)) ≤
        (3 : ℝ) ^ (n + 1) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by
      simpa [Nat.cast_add] using rpow_neg_nat_le_mul (k := n + 1) (by positivity) (by norm_num) htri
    calc |rieszCancelKernel n j k E x₁ y|
        ≤ C_sz * t₁ * (t₁ + ‖x₁ - y‖) ^ (-((n : ℝ) + 1)) :=
            hE.abs_rieszCancelKernel_le hn j k hx₁.1 hy
      _ ≤ C_sz * (2 * s) * ((3 : ℝ) ^ (n + 1) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1))) := by
            gcongr
      _ = 2 * (3 : ℝ) ^ (n + 1) * C_sz * s * (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by ring
  -- Ratio identity `(s / t) ^ (1/2) = 2 ^ (-(m₂ - m₁) / 2)`.
  have hratio_eq : (s / t) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) := by
    have hdiv : s / t = (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ)) := by
      dsimp only [s, t]
      rw [← zpow_sub₀ two_ne_zero, ← Real.rpow_intCast 2 (m₁ - m₂)]
      congr 1; push_cast; ring
    rw [hdiv, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hst_ratio : s / t ≤ (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) := by
    have hle1 : s / t ≤ 1 := (div_le_one ht_pos).mpr hst
    have hsqrt : s / t ≤ (s / t) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (s / t)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 (by norm_num)
    exact hsqrt.trans_eq hratio_eq
  -- Bound via `enorm_integral_le_lintegral_enorm` and split `E = E₁ ∪ E₂`.
  let E₁ : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.ball y₁ (D / 8)
  let E₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := E \ Metric.ball y₁ (D / 8)
  have hcov : E ⊆ E₁ ∪ E₂ := fun y hy ↦ by
    by_cases hB : y ∈ Metric.ball y₁ (D / 8)
    · exact Or.inl ⟨hy, hB⟩
    · exact Or.inr ⟨hy, hB⟩
  -- Region 1: `E₁ = E ∩ ball y₁ (D / 8)`.
  have hE1_le : ∫⁻ y in E₁,
        ‖rieszCancelKernel n j k E x₁ y *
          (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁)‖ₑ ∂μH[n] ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball) *
        (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1))) := by
    have hE1m : MeasurableSet E₁ := hE.isClosed.measurableSet.inter measurableSet_ball
    have hpt : ∫⁻ y in E₁,
          ‖rieszCancelKernel n j k E x₁ y *
            (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁)‖ₑ ∂μH[n] ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s ^ (1 / 2 : ℝ) *
          t * D ^ (-((n : ℝ) + 2))) *
          ∫⁻ y in E₁, ENNReal.ofReal ((s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2))) ∂μH[n] := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hE1m fun y ⟨hyE, hyB⟩ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk1 := hK1_le y hyE
      have hk2 := abs_rieszCancelKernel_sub_le_on_ball hE hn hLK_pos hLK j k hm hx₁ hx₂
        hy₁E hdist₁ hyE hyB
      have hy_le : ‖y - y₁‖ ≤ s + ‖y₁ - y‖ := by
        rw [norm_sub_rev]; exact le_add_of_nonneg_left hs_pos.le
      have hpow_comb : (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * ‖y - y₁‖ ≤
          s ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by
        have hpos_sum : 0 < s + ‖y₁ - y‖ := by positivity
        have h1 : (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * (s + ‖y₁ - y‖) =
            (s + ‖y₁ - y‖) ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by
          have h1' : (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * (s + ‖y₁ - y‖) ^ (1 : ℝ) =
              (s + ‖y₁ - y‖) ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by
            rw [← Real.rpow_add hpos_sum, ← Real.rpow_add hpos_sum]; congr 1; ring
          simpa only [Real.rpow_one] using h1'
        have h2 : (s + ‖y₁ - y‖) ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hs_pos (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
        calc (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * ‖y - y₁‖
            ≤ (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * (s + ‖y₁ - y‖) := by gcongr
          _ = (s + ‖y₁ - y‖) ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := h1
          _ ≤ s ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by gcongr
      have hspow : s * s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
        have h' : s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hs_pos]; congr 1; norm_num
        simpa only [Real.rpow_one] using h'
      calc |rieszCancelKernel n j k E x₁ y| *
              |rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁|
          ≤ (2 * (3 : ℝ) ^ (n + 1) * C_sz * s * (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1))) *
              (C_diff * t * ‖y - y₁‖ * D ^ (-((n : ℝ) + 2))) :=
              mul_le_mul hk1 hk2 (abs_nonneg _) (by positivity)
        _ = 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s * t * D ^ (-((n : ℝ) + 2)) *
              ((s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) * ‖y - y₁‖) := by ring
        _ ≤ 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s * t * D ^ (-((n : ℝ) + 2)) *
              (s ^ (-(1 / 2 : ℝ)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2))) := by gcongr
        _ = 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * (s * s ^ (-(1 / 2 : ℝ))) *
              t * D ^ (-((n : ℝ) + 2)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by ring
        _ = 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s ^ (1 / 2 : ℝ) *
              t * D ^ (-((n : ℝ) + 2)) * (s + ‖y₁ - y‖) ^ (-((n : ℝ) - 1 / 2)) := by rw [hspow]
    refine hpt.trans ((mul_le_mul_right
      (hE.lintegral_ball_add_norm_rpow_sub_half_le hn y₁ hs_pos.le (by positivity : 0 < D / 8))
      _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD8 : (D / 8) ^ (1 / 2 : ℝ) ≤ D ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hDpow : D ^ (-((n : ℝ) + 2)) * D ^ (1 / 2 : ℝ) =
        D ^ (-(1 / 2 : ℝ)) * D ^ (-((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 1; ring
    have hDhalf : D ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht_pos htD (by norm_num)
    have hst_half : s ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) := by
      rw [← hratio_eq, Real.div_rpow hs_pos.le ht_pos.le, Real.rpow_neg ht_pos.le,
        ← div_eq_mul_inv]
    calc 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s ^ (1 / 2 : ℝ) * t * D ^ (-((n : ℝ) + 2)) *
            (C_ball * (D / 8) ^ (1 / 2 : ℝ))
        ≤ 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * s ^ (1 / 2 : ℝ) * t * D ^ (-((n : ℝ) + 2)) *
            (C_ball * D ^ (1 / 2 : ℝ)) := by gcongr
      _ = (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball) *
            (s ^ (1 / 2 : ℝ) * (D ^ (-((n : ℝ) + 2)) * D ^ (1 / 2 : ℝ))) * t := by ring
      _ = (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball) *
            (s ^ (1 / 2 : ℝ) * D ^ (-(1 / 2 : ℝ))) * t * D ^ (-((n : ℝ) + 1)) := by
            rw [hDpow]; ring
      _ ≤ (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball) *
            (s ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * t * D ^ (-((n : ℝ) + 1)) := by gcongr
      _ = (2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball) *
            (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1)) := by rw [hst_half]
  -- Region 2: `E₂ = E \ ball y₁ (D / 8)`.
  have hE2_le : ∫⁻ y in E₂,
        ‖rieszCancelKernel n j k E x₁ y *
          (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁)‖ₑ ∂μH[n] ≤
      ENNReal.ofReal ((32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann +
        2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
        (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1))) := by
    have hE2m : MeasurableSet E₂ := hE.isClosed.measurableSet.diff measurableSet_ball
    have hsplit : ∫⁻ y in E₂,
          ‖rieszCancelKernel n j k E x₁ y *
            (rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁)‖ₑ ∂μH[n] ≤
        ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
            |rieszCancelKernel n j k E x₂ y₁|) ∂μH[n] +
        ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
            |rieszCancelKernel n j k E x₂ y|) ∂μH[n] := by
      rw [← lintegral_add_left']
      · refine setLIntegral_mono' hE2m fun y _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |rieszCancelKernel n j k E x₁ y| *
                |rieszCancelKernel n j k E x₂ y - rieszCancelKernel n j k E x₂ y₁|
            ≤ |rieszCancelKernel n j k E x₁ y| *
                (|rieszCancelKernel n j k E x₂ y| + |rieszCancelKernel n j k E x₂ y₁|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ = _ := by ring
      · exact ((((hE.memLp_rieszCancelKernel hn j k hx₁.1).1.aestronglyMeasurable.norm.mul_const
            _).mono_measure
              (Measure.restrict_mono sdiff_subset le_rfl)).aemeasurable.ennreal_ofReal)
    -- Subterm 2a: `K_can(x₂, y₁)` pulled out, integral of `|K_can(x₁, y)|` on `E₂`.
    have hK2y1 : |rieszCancelKernel n j k E x₂ y₁| ≤
        2 * (4 : ℝ) ^ (n + 1) * C_sz * t * D ^ (-((n : ℝ) + 1)) := by
      have hpow : (t₂ + ‖x₂ - y₁‖) ^ (-((n : ℝ) + 1)) ≤
          (4 : ℝ) ^ (n + 1) * D ^ (-((n : ℝ) + 1)) := by
        simpa [Nat.cast_add] using
          rpow_neg_nat_le_mul (k := n + 1) hD_pos (by norm_num) (by linarith)
      calc |rieszCancelKernel n j k E x₂ y₁|
          ≤ C_sz * t₂ * (t₂ + ‖x₂ - y₁‖) ^ (-((n : ℝ) + 1)) :=
              hE.abs_rieszCancelKernel_le hn j k hx₂.1 hy₁E
        _ ≤ C_sz * (2 * t) * ((4 : ℝ) ^ (n + 1) * D ^ (-((n : ℝ) + 1))) := by gcongr
        _ = 2 * (4 : ℝ) ^ (n + 1) * C_sz * t * D ^ (-((n : ℝ) + 1)) := by ring
    have h2a : ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
          |rieszCancelKernel n j k E x₂ y₁|) ∂μH[n] ≤
        ENNReal.ofReal ((32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
          (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1))) := by
      have hpt2a : ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
            |rieszCancelKernel n j k E x₂ y₁|) ∂μH[n] ≤
          ENNReal.ofReal (4 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t *
            D ^ (-((n : ℝ) + 1))) *
            ∫⁻ y in E, ENNReal.ofReal ((D / 8 + ‖y₁ - y‖) ^ (-((n : ℝ) + 1))) ∂μH[n] := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' hE2m fun y ⟨hyE, hyNB⟩ ↦ ?_).trans
          (lintegral_mono_set sdiff_subset)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfar : D / 8 ≤ ‖y₁ - y‖ := by
          have : D / 8 ≤ dist y y₁ := by simpa [Metric.mem_ball] using hyNB
          rwa [dist_comm, dist_eq_norm] at this
        have hpow : (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) ≤
            (2 : ℝ) ^ (n + 1) * (D / 8 + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by
          simpa [Nat.cast_add] using
            rpow_neg_nat_le_mul (k := n + 1) (by positivity) zero_lt_two (by linarith)
        have h8eq : (4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = (8 : ℝ) ^ (n + 1) := by
          rw [← mul_pow]; norm_num
        calc |rieszCancelKernel n j k E x₁ y| * |rieszCancelKernel n j k E x₂ y₁|
            ≤ (2 * (3 : ℝ) ^ (n + 1) * C_sz * s *
                ((2 : ℝ) ^ (n + 1) * (D / 8 + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)))) *
                (2 * (4 : ℝ) ^ (n + 1) * C_sz * t * D ^ (-((n : ℝ) + 1))) :=
                mul_le_mul ((hK1_le y hyE).trans (by gcongr)) hK2y1 (abs_nonneg _) (by positivity)
          _ = 4 * (3 : ℝ) ^ (n + 1) * ((4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1)) *
                C_sz ^ 2 * s * t * D ^ (-((n : ℝ) + 1)) *
                (D / 8 + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by ring
          _ = 4 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t *
                D ^ (-((n : ℝ) + 1)) * (D / 8 + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) := by rw [h8eq]
      refine hpt2a.trans ((mul_le_mul_right
        (hE.lintegral_add_norm_rpow_neg_le hn y₁ (by positivity : 0 < D / 8) zero_lt_one)
        _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg_one (D / 8), inv_div]
      have hsD : s / D ≤ (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) :=
        (div_le_div_of_nonneg_left hs_pos.le ht_pos htD).trans hst_ratio
      calc 4 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t * D ^ (-((n : ℝ) + 1)) *
              (C_ann * (8 / D))
          = (32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
              (s / D) * t * D ^ (-((n : ℝ) + 1)) := by ring
        _ ≤ (32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
              (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1)) := by gcongr
    -- Subterm 2b: pull out `|K_can(x₁, y)|`, integrate `|K_can(x₂, y)|`.
    have h2b : ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
          |rieszCancelKernel n j k E x₂ y|) ∂μH[n] ≤
        ENNReal.ofReal ((2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
          (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1))) := by
      have hpt2b : ∫⁻ y in E₂, ENNReal.ofReal (|rieszCancelKernel n j k E x₁ y| *
            |rieszCancelKernel n j k E x₂ y|) ∂μH[n] ≤
          ENNReal.ofReal (2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t₂ * D ^ (-((n : ℝ) + 1))) *
            ∫⁻ y in E, ENNReal.ofReal ((t₂ + ‖x₂ - y‖) ^ (-((n : ℝ) + 1))) ∂μH[n] := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' hE2m fun y ⟨hyE, hyNB⟩ ↦ ?_).trans
          (lintegral_mono_set sdiff_subset)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfar : D / 8 ≤ ‖y₁ - y‖ := by
          have : D / 8 ≤ dist y y₁ := by simpa [Metric.mem_ball] using hyNB
          rwa [dist_comm, dist_eq_norm] at this
        have hpow : (s + ‖y₁ - y‖) ^ (-((n : ℝ) + 1)) ≤
            (8 : ℝ) ^ (n + 1) * D ^ (-((n : ℝ) + 1)) := by
          simpa [Nat.cast_add] using
            rpow_neg_nat_le_mul (k := n + 1) hD_pos (by norm_num) (by linarith)
        have h24 : (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) = (24 : ℝ) ^ (n + 1) := by
          rw [← mul_pow]; norm_num
        calc |rieszCancelKernel n j k E x₁ y| * |rieszCancelKernel n j k E x₂ y|
            ≤ (2 * (3 : ℝ) ^ (n + 1) * C_sz * s * ((8 : ℝ) ^ (n + 1) * D ^ (-((n : ℝ) + 1)))) *
                (C_sz * t₂ * (t₂ + ‖x₂ - y‖) ^ (-((n : ℝ) + 1))) :=
                mul_le_mul ((hK1_le y hyE).trans (by gcongr))
                  (hE.abs_rieszCancelKernel_le hn j k hx₂.1 hyE) (abs_nonneg _) (by positivity)
          _ = 2 * ((3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1)) * C_sz ^ 2 * s * t₂ *
                D ^ (-((n : ℝ) + 1)) * (t₂ + ‖x₂ - y‖) ^ (-((n : ℝ) + 1)) := by ring
          _ = 2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t₂ *
                D ^ (-((n : ℝ) + 1)) * (t₂ + ‖x₂ - y‖) ^ (-((n : ℝ) + 1)) := by rw [h24]
      refine hpt2b.trans ((mul_le_mul_right
        (hE.lintegral_add_norm_rpow_neg_le hn x₂ ht₂_pos zero_lt_one) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg_one t₂]
      have hst_eq : s = (s / t) * t := (div_mul_cancel₀ s ht_pos.ne').symm
      calc 2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * s * t₂ * D ^ (-((n : ℝ) + 1)) *
              (C_ann * t₂⁻¹)
          = (2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) * s * (t₂ * t₂⁻¹) *
              D ^ (-((n : ℝ) + 1)) := by ring
        _ = (2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) * ((s / t) * t) *
              D ^ (-((n : ℝ) + 1)) := by rw [mul_inv_cancel₀ ht₂_pos.ne', mul_one, ← hst_eq]
        _ ≤ (2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
              ((2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t) * D ^ (-((n : ℝ) + 1)) := by gcongr
        _ = (2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
              (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1)) := by ring
    refine hsplit.trans ((add_le_add h2a h2b).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- Combine Region 1 and Region 2 back to `ℝ`.
  have htot : ENNReal.ofReal |rieszCancelCorr n j k E x₁ x₂| ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball +
        32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann +
        2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann) *
        (2 : ℝ) ^ (-((m₂ - m₁ : ℤ) : ℝ) / 2) * t * D ^ (-((n : ℝ) + 1))) := by
    rw [← Real.eNorm_eq_ofReal_abs, hcorr_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
        ((add_le_add hE1_le hE2_le).trans ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- Uniform off-diagonal correlation decay across dyadic shells: for $n \ge 1$ and $C > 0$,
there exists $C_H = C_H(n, C) > 0$ such that on every $(n, C)$-ADR set
$E \subseteq \mathbb{R}^{n+1}$,
$|H_{j,k}(x_1, x_2)| \le C_H \, 2^{-|m_1 - m_2|/2} \, t \, (t + \|x_1 - x_2\|)^{-(n+1)}$
where $t = 2^{\max(m_1, m_2)}$. -/
theorem exists_abs_rieszCancelCorr_le {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ (j k : Fin (n + 1)) (m₁ m₂ : ℤ) {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))},
          x₁ ∈ nearShell E m₁ → x₂ ∈ nearShell E m₂ →
          |rieszCancelCorr n j k E x₁ x₂| ≤
            C_H * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) * (2 : ℝ) ^ (max m₁ m₂) *
              ((2 : ℝ) ^ (max m₁ m₂) + ‖x₁ - x₂‖) ^ (-((n : ℝ) + 1)) := by
  obtain ⟨L_K, hLK_pos, hLK⟩ := exists_abs_rieszDerivKernel_sub_le n
  set C_sz := cancelSizeConst n C
  set C_diff := 2 * (4 : ℝ) ^ (n + 2) * L_K +
    (128 : ℝ) ^ (n + 2) *
      (2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
        (2 : ℝ) ^ (n + 1) * C) * C
  set C_ball := (20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C /
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  set C_ann := (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-(1 : ℝ)))
  set C_H := 2 * (3 : ℝ) ^ (n + 1) * C_sz * C_diff * C_ball +
    32 * (3 : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann +
    2 * (24 : ℝ) ^ (n + 1) * C_sz ^ 2 * C_ann
  have h1sub_half : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have h1sub_one : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hCsz_pos : 0 < C_sz := cancelSizeConst_pos n hC
  have hCH_pos : 0 < C_H := by dsimp only [C_H, C_diff, C_ball, C_ann]; positivity
  refine ⟨C_H, hCH_pos, fun E hE j k m₁ m₂ x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  rcases le_total m₁ m₂ with hm | hm
  · have hmax : max m₁ m₂ = m₂ := max_eq_right hm
    have habs : |m₁ - m₂| = m₂ - m₁ := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
    rw [hmax, habs]
    exact abs_rieszCancelCorr_le_of_le hE hn hLK_pos hLK j k hm hx₁ hx₂
  · have hmax : max m₁ m₂ = m₁ := max_eq_left hm
    have habs : |m₁ - m₂| = m₁ - m₂ := abs_of_nonneg (by omega)
    rw [hmax, habs, rieszCancelCorr_comm, norm_sub_rev]
    exact abs_rieszCancelCorr_le_of_le hE hn hLK_pos hLK j k hm hx₂ hx₁

end CorrelationDecay

/-! ### Section 2: Schur-Test $L^2$ Bound (Theorem 1A) -/

section SchurBound

/-- Elementary Cauchy–Schwarz inequality for real $L^2$ functions:
$(\int f h \, d\mu)^2 \le (\int f^2 \, d\mu) (\int h^2 \, d\mu)$. -/
theorem integral_mul_sq_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    (∫ y, f y * h y ∂μ) ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * (∫ y, h y ^ 2 ∂μ) := by
  have hf2 : Integrable (fun y ↦ f y ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hh2 : Integrable (fun y ↦ h y ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have hfh : Integrable (fun y ↦ f y * h y) μ := hf.integrable_mul hh
  set A : ℝ := ∫ y, f y ^ 2 ∂μ
  set B : ℝ := ∫ y, h y ^ 2 ∂μ
  set D : ℝ := ∫ y, f y * h y ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * D + B := by
    have hfun : (fun y ↦ (t * f y - h y) ^ 2) =
        fun y ↦ (t ^ 2 * f y ^ 2 - (2 * t) * (f y * h y)) + h y ^ 2 := by
      ext y; ring
    have hnn : 0 ≤ ∫ y, (t * f y - h y) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hfun] at hnn
    have hsplit : ∫ y, (t ^ 2 * f y ^ 2 - (2 * t) * (f y * h y)) + h y ^ 2 ∂μ =
        t ^ 2 * A - 2 * t * D + B := by
      rw [integral_add (f := fun y ↦ t ^ 2 * f y ^ 2 - (2 * t) * (f y * h y))
          (g := fun y ↦ h y ^ 2) ((hf2.const_mul _).sub (hfh.const_mul _)) hh2,
        integral_sub (f := fun y ↦ t ^ 2 * f y ^ 2) (g := fun y ↦ (2 * t) * (f y * h y))
          (hf2.const_mul _) (hfh.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hD0 : D = 0 := by
      by_contra hD
      have hq := hquad ((B + 1) / (2 * D))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((B + 1) / (2 * D)) * D = B + 1 := by field_simp
      linarith
    rw [hD0, zero_pow two_ne_zero]; positivity
  · have hq := hquad (D / A)
    have hsim : (D / A) ^ 2 * A - 2 * (D / A) * D + B = (A * B - D ^ 2) / A := by field_simp; ring
    rw [hsim, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Geometric row-sum bound over any finite set of integer scales $F \subset \mathbb{Z}$:
$\sum_{m_2 \in F} 2^{-|m_1 - m_2|/2} \le 2 / (1 - 2^{-1/2})$. -/
private lemma sum_zpow_abs_sub_le (F : Finset ℤ) (m₁ : ℤ) :
    ∑ m₂ ∈ F, (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) ≤
      2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1sub : 0 < 1 - r := sub_pos.mpr hr_lt
  have hgeom (S : Finset ℕ) : ∑ k ∈ S, r ^ k ≤ (1 - r)⁻¹ := by
    have hsum := hasSum_geometric_of_lt_one hr_nn hr_lt
    exact (hsum.summable.sum_le_tsum S (fun _ _ ↦ pow_nonneg hr_nn _)).trans_eq hsum.tsum_eq
  have hterm (m₂ : ℤ) :
      (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) = r ^ (|m₁ - m₂|).toNat := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul zero_le_two]
    congr 1
    have hcast : ((|m₁ - m₂|.toNat : ℕ) : ℝ) = ((|m₁ - m₂| : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (abs_nonneg (m₁ - m₂))
    rw [hcast]; ring
  classical
  let F₁ := F.filter (fun m₂ ↦ m₁ ≤ m₂)
  let F₂ := F.filter (fun m₂ ↦ ¬ m₁ ≤ m₂)
  have hsplit : ∑ m₂ ∈ F, (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) =
      ∑ m₂ ∈ F₁, r ^ (|m₁ - m₂|).toNat + ∑ m₂ ∈ F₂, r ^ (|m₁ - m₂|).toNat := by
    simp_rw [hterm]
    exact (Finset.sum_filter_add_sum_filter_not F (fun m₂ ↦ m₁ ≤ m₂) _).symm
  have h1 : ∑ m₂ ∈ F₁, r ^ (|m₁ - m₂|).toNat ≤ (1 - r)⁻¹ := by
    have hinj : Set.InjOn (fun m₂ : ℤ ↦ (|m₁ - m₂|).toNat) (F₁ : Set ℤ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : m₁ ≤ a := (Finset.mem_filter.mp ha).2
      have hb' : m₁ ≤ b := (Finset.mem_filter.mp hb).2
      have h1a : |m₁ - a| = a - m₁ := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
      have h1b : |m₁ - b| = b - m₁ := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
      rw [h1a, h1b] at hab; omega
    rw [← Finset.sum_image (f := fun k ↦ r ^ k) (g := fun m₂ ↦ (|m₁ - m₂|).toNat) hinj]
    exact hgeom _
  have h2 : ∑ m₂ ∈ F₂, r ^ (|m₁ - m₂|).toNat ≤ (1 - r)⁻¹ := by
    have hinj : Set.InjOn (fun m₂ : ℤ ↦ (|m₁ - m₂|).toNat) (F₂ : Set ℤ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a < m₁ := not_le.mp (Finset.mem_filter.mp ha).2
      have hb' : b < m₁ := not_le.mp (Finset.mem_filter.mp hb).2
      have h1a : |m₁ - a| = m₁ - a := abs_of_nonneg (by omega)
      have h1b : |m₁ - b| = m₁ - b := abs_of_nonneg (by omega)
      rw [h1a, h1b] at hab; omega
    rw [← Finset.sum_image (f := fun k ↦ r ^ k) (g := fun m₂ ↦ (|m₁ - m₂|).toNat) hinj]
    exact hgeom _
  rw [hsplit, div_eq_mul_inv]; linarith

/-- Almost-everywhere product membership for two measures supported on sets `s` and `t`. -/
private lemma ae_mem_prod_of_compl_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set α} {t : Set β}
    (hs : μ sᶜ = 0) (ht : ν tᶜ = 0) : ∀ᵐ p ∂(μ.prod ν), p ∈ s ×ˢ t := by
  have hsub : (s ×ˢ t)ᶜ ⊆ (sᶜ ×ˢ univ) ∪ (univ ×ˢ tᶜ) := fun ⟨a, b⟩ hab ↦ by
    by_cases ha : a ∈ s
    · right; exact ⟨mem_univ _, fun hb ↦ hab ⟨ha, hb⟩⟩
    · left; exact ⟨ha, mem_univ _⟩
  exact mem_ae_iff.mpr (measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hs, zero_mul]) (by rw [Measure.prod_prod, ht, mul_zero])))

/-- Measurability of the correlation Fubini integrand on $(U \times U) \times E$. -/
private lemma aestronglyMeasurable_corrIntegrand {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUm : MeasurableSet U) (hU_sub : U ⊆ nearSet E)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_cont : ContinuousOn g U) :
    let μU2 := (volume.restrict U).prod (volume.restrict U)
    AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦
        g q.1.1 * g q.1.2 *
          (rieszCancelKernel n j k E q.1.1 q.2 * rieszCancelKernel n j k E q.1.2 q.2))
      (μU2.prod (μH[n].restrict E)) := by
  intro μU2
  have hSigmaE : SigmaFinite (μH[n].restrict E) := hE.sigmaFinite_restrict hn
  have hU_compl : (volume.restrict U) Uᶜ = 0 := by
    rw [Measure.restrict_apply hUm.compl, compl_inter_self, measure_empty]
  have hE_compl : (μH[n].restrict E) Eᶜ = 0 := by
    rw [Measure.restrict_apply hE.isClosed.measurableSet.compl, compl_inter_self, measure_empty]
  have hU2ae : ∀ᵐ p ∂μU2, p ∈ U ×ˢ U := ae_mem_prod_of_compl_zero hU_compl hU_compl
  have hrest : (μU2.prod (μH[n].restrict E)).restrict ((U ×ˢ U) ×ˢ E) =
      μU2.prod (μH[n].restrict E) :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_mem_prod_of_compl_zero (mem_ae_iff.mp hU2ae) hE_compl)
  rw [← hrest]
  let X := EuclideanSpace ℝ (Fin (n + 1))
  have hg1 : ContinuousOn (fun q : (X × X) × X ↦ g q.1.1) ((U ×ˢ U) ×ˢ E) :=
    hg_cont.comp (f := fun q : (X × X) × X ↦ q.1.1)
      (continuous_fst.comp continuous_fst).continuousOn fun _ hq ↦ hq.1.1
  have hg2 : ContinuousOn (fun q : (X × X) × X ↦ g q.1.2) ((U ×ˢ U) ×ˢ E) :=
    hg_cont.comp (f := fun q : (X × X) × X ↦ q.1.2)
      (continuous_snd.comp continuous_fst).continuousOn fun _ hq ↦ hq.1.2
  have hk1 : ContinuousOn (fun q : (X × X) × X ↦ rieszCancelKernel n j k E q.1.1 q.2)
      ((U ×ˢ U) ×ˢ E) :=
    (hE.continuousOn_rieszCancelKernel_prod hn j k).comp (f := fun q : (X × X) × X ↦ (q.1.1, q.2))
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨hU_sub hq.1.1, hq.2⟩
  have hk2 : ContinuousOn (fun q : (X × X) × X ↦ rieszCancelKernel n j k E q.1.2 q.2)
      ((U ×ˢ U) ×ˢ E) :=
    (hE.continuousOn_rieszCancelKernel_prod hn j k).comp (f := fun q : (X × X) × X ↦ (q.1.2, q.2))
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨hU_sub hq.1.2, hq.2⟩
  exact ((hg1.mul hg2).mul (hk1.mul hk2)).aestronglyMeasurable
    ((hUm.prod hUm).prod hE.isClosed.measurableSet)

/-- Single dyadic-shell-pair Schur bound via weighted AM–GM and
`IsADRegularSetWith.lintegral_nearShell_schur_le`. -/
private lemma schur_shell_pair_le {n : ℕ} {C C_H : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (hCH_pos : 0 < C_H)
    (hCH : ∀ (j k : Fin (n + 1)) (m₁ m₂ : ℤ) {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))},
      x₁ ∈ nearShell E m₁ → x₂ ∈ nearShell E m₂ →
      |rieszCancelCorr n j k E x₁ x₂| ≤
        C_H * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) * (2 : ℝ) ^ (max m₁ m₂) *
          ((2 : ℝ) ^ (max m₁ m₂) + ‖x₁ - x₂‖) ^ (-((n : ℝ) + 1)))
    (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) (R : ℝ) (m₁ m₂ : ℤ) :
    let ω := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
    let C_schur := (180 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) * C ^ 2 * ω
    let Um := fun m : ℤ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ nearShell E m
    let g := fun x ↦ rieszCancelOp n j k E f x / Metric.infDist x E
    let Im := fun m : ℤ ↦ ∫⁻ x in Um m,
      ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume
    ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂,
      ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume ∂volume ≤
    ENNReal.ofReal (C_H * C_schur * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2)) *
      ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂)) := by
  intro ω C_schur Um g Im
  have hUm_meas (m : ℤ) : MeasurableSet (Um m) :=
    measurableSet_ball.inter (measurableSet_nearShell hE.isClosed m)
  have hUm_sub (m : ℤ) : Um m ⊆ nearSet E := fun _ hx ↦ hx.2.1
  set t : ℝ := (2 : ℝ) ^ (max m₁ m₂)
  have ht_pos : 0 < t := zpow_pos zero_lt_two _
  have hm₁_le : (2 : ℝ) ^ m₁ ≤ t := zpow_le_zpow_right₀ one_le_two (le_max_left m₁ m₂)
  have hm₂_le : (2 : ℝ) ^ m₂ ≤ t := zpow_le_zpow_right₀ one_le_two (le_max_right m₁ m₂)
  set α : ℝ := C_H * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2)
  have hα_pos : 0 < α := by positivity
  let K (x x' : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    t * (t + ‖x - x'‖) ^ (-((n : ℝ) + 1))
  have hK_nn (x x' : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ K x x' :=
    mul_nonneg ht_pos.le (Real.rpow_nonneg (by positivity) _)
  have hK_symm (x x' : EuclideanSpace ℝ (Fin (n + 1))) : K x x' = K x' x := by
    dsimp only [K]; rw [norm_sub_rev]
  let P1 (x x' : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
    ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
      ENNReal.ofReal (K x x' * (Metric.infDist x' E)⁻¹)
  let P2 (x x' : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
    ENNReal.ofReal ((rieszCancelOp n j k E f x') ^ 2 / Metric.infDist x' E) *
      ENNReal.ofReal (K x x' * (Metric.infDist x E)⁻¹)
  have hpt_amgm (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Um m₁)
      (x' : EuclideanSpace ℝ (Fin (n + 1))) (hx' : x' ∈ Um m₂) :
      ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ≤
        ENNReal.ofReal α * ((2⁻¹ : ℝ≥0∞) * (P1 x x' + P2 x x')) := by
    have htx : 0 < Metric.infDist x E :=
      lt_of_lt_of_le (zpow_pos zero_lt_two m₁) hx.2.2.2.1
    have htx' : 0 < Metric.infDist x' E :=
      lt_of_lt_of_le (zpow_pos zero_lt_two m₂) hx'.2.2.2.1
    have hcorr := hCH j k m₁ m₂ hx.2 hx'.2
    have hamgm : |g x| * |g x'| ≤
        (1 / 2 : ℝ) * (((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
          (Metric.infDist x' E)⁻¹ +
          ((rieszCancelOp n j k E f x') ^ 2 / Metric.infDist x' E) *
          (Metric.infDist x E)⁻¹) := by
      set a : ℝ := |g x| * Real.sqrt (Metric.infDist x E / Metric.infDist x' E)
      set b : ℝ := |g x'| * Real.sqrt (Metric.infDist x' E / Metric.infDist x E)
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have hab : a * b = |g x| * |g x'| := by
        dsimp only [a, b]
        have hmul : Real.sqrt (Metric.infDist x E / Metric.infDist x' E) *
            Real.sqrt (Metric.infDist x' E / Metric.infDist x E) = 1 := by
          rw [← Real.sqrt_mul (by positivity),
            show Metric.infDist x E / Metric.infDist x' E *
              (Metric.infDist x' E / Metric.infDist x E) = 1 by field_simp, Real.sqrt_one]
        calc |g x| * Real.sqrt (Metric.infDist x E / Metric.infDist x' E) *
              (|g x'| * Real.sqrt (Metric.infDist x' E / Metric.infDist x E))
            = |g x| * |g x'| * (Real.sqrt (Metric.infDist x E / Metric.infDist x' E) *
                Real.sqrt (Metric.infDist x' E / Metric.infDist x E)) := by ring
          _ = |g x| * |g x'| := by rw [hmul, mul_one]
      have ha2 : a ^ 2 = ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
          (Metric.infDist x' E)⁻¹ := by
        dsimp only [a, g]
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), div_pow]; field_simp
      have hb2 : b ^ 2 = ((rieszCancelOp n j k E f x') ^ 2 / Metric.infDist x' E) *
          (Metric.infDist x E)⁻¹ := by
        dsimp only [b, g]
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), div_pow]; field_simp
      nlinarith
    have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hhalf_eq]
    dsimp only [P1, P2]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hα_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |g x| * |g x'| * |rieszCancelCorr n j k E x x'|
        ≤ (1 / 2 : ℝ) * (((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
            (Metric.infDist x' E)⁻¹ +
            ((rieszCancelOp n j k E f x') ^ 2 / Metric.infDist x' E) *
            (Metric.infDist x E)⁻¹) * (α * K x x') :=
            mul_le_mul hamgm (by simpa [α, K, t, mul_assoc] using hcorr) (abs_nonneg _)
              (by positivity)
      _ = α * ((1 / 2 : ℝ) * (((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
            (K x x' * (Metric.infDist x' E)⁻¹) +
            ((rieszCancelOp n j k E f x') ^ 2 / Metric.infDist x' E) *
            (K x x' * (Metric.infDist x E)⁻¹))) := by ring
  have hK_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ K p.1 p.2) :=
    continuous_const.mul ((continuous_const.add
      (continuous_fst.sub continuous_snd).norm).rpow_const fun _ ↦
        Or.inl (by positivity : 0 < t + _).ne')
  have hK_slice_meas (x : EuclideanSpace ℝ (Fin (n + 1))) :
      Measurable (fun x' ↦ ENNReal.ofReal (K x x' * (Metric.infDist x' E)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      ((hK_cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
        (Metric.continuous_infDist_pt E).measurable.inv)
  have hrf_meas (m : ℤ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 /
        Metric.infDist x E)) (volume.restrict (Um m)) := by
    have hcont : ContinuousOn
        (fun x ↦ (rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) (Um m) :=
      (((hE.continuousOn_rieszCancelOp hn j k hf).mono (hUm_sub m)).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          (lt_of_lt_of_le (zpow_pos zero_lt_two m) hx.2.2.2.1).ne'
    exact (hcont.aestronglyMeasurable (hUm_meas m)).aemeasurable.ennreal_ofReal
  have hP2_meas_prod :
      AEMeasurable (Function.uncurry P2)
        ((volume.restrict (Um m₁)).prod (volume.restrict (Um m₂))) := by
    have hdist_meas : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ (Metric.infDist p.1 E)⁻¹) :=
      ((Metric.continuous_infDist_pt E).comp continuous_fst).measurable.inv
    exact (hrf_meas m₂).comp_snd.mul
      (ENNReal.measurable_ofReal.comp (hK_cont.measurable.mul hdist_meas)).aemeasurable
  have hI1 : ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂, P1 x x' ∂volume ∂volume ≤
      ENNReal.ofReal C_schur * Im m₁ := by
    calc ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂, P1 x x' ∂volume ∂volume
        = ∫⁻ x in Um m₁, ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
            ∫⁻ x' in Um m₂,
              ENNReal.ofReal (K x x' * (Metric.infDist x' E)⁻¹) ∂volume ∂volume :=
            setLIntegral_congr_fun (hUm_meas m₁) fun x _ ↦
              lintegral_const_mul _ (hK_slice_meas x)
      _ ≤ ∫⁻ x in Um m₁, ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) *
            ENNReal.ofReal C_schur ∂volume :=
            setLIntegral_mono' (hUm_meas m₁) fun x _ ↦ mul_le_mul_right
              ((lintegral_mono_set inter_subset_right).trans
                (hE.lintegral_nearShell_schur_le hn m₂ x ht_pos hm₂_le)) _
      _ = ENNReal.ofReal C_schur * Im m₁ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have hI2 : ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂, P2 x x' ∂volume ∂volume ≤
      ENNReal.ofReal C_schur * Im m₂ := by
    rw [lintegral_lintegral_swap hP2_meas_prod]
    calc ∫⁻ x' in Um m₂, ∫⁻ x in Um m₁, P2 x x' ∂volume ∂volume
        = ∫⁻ x' in Um m₂, ENNReal.ofReal ((rieszCancelOp n j k E f x') ^ 2 /
              Metric.infDist x' E) *
            ∫⁻ x in Um m₁,
              ENNReal.ofReal (K x' x * (Metric.infDist x E)⁻¹) ∂volume ∂volume := by
            refine setLIntegral_congr_fun (hUm_meas m₂) fun x' _ ↦ ?_
            simp_rw [P2, hK_symm]
            exact lintegral_const_mul _ (hK_slice_meas x')
      _ ≤ ∫⁻ x' in Um m₂, ENNReal.ofReal ((rieszCancelOp n j k E f x') ^ 2 /
              Metric.infDist x' E) * ENNReal.ofReal C_schur ∂volume :=
            setLIntegral_mono' (hUm_meas m₂) fun x' _ ↦ mul_le_mul_right
              ((lintegral_mono_set inter_subset_right).trans
                (hE.lintegral_nearShell_schur_le hn m₁ x' ht_pos hm₁_le)) _
      _ = ENNReal.ofReal C_schur * Im m₂ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have hP1_out_meas : AEMeasurable (fun x ↦ ∫⁻ x' in Um m₂, P1 x x' ∂volume)
      (volume.restrict (Um m₁)) := by
    have hdist_meas : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ (Metric.infDist p.2 E)⁻¹) :=
      ((Metric.continuous_infDist_pt E).comp continuous_snd).measurable.inv
    exact ((hrf_meas m₁).comp_fst.mul (ENNReal.measurable_ofReal.comp
      (hK_cont.measurable.mul hdist_meas)).aemeasurable).lintegral_prod_right'
  calc ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂,
        ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume ∂volume
      ≤ ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂,
          ENNReal.ofReal α * ((2⁻¹ : ℝ≥0∞) * (P1 x x' + P2 x x')) ∂volume ∂volume :=
          setLIntegral_mono' (hUm_meas m₁) fun x hx ↦
            setLIntegral_mono' (hUm_meas m₂) fun x' hx' ↦ hpt_amgm x hx x' hx'
    _ = ENNReal.ofReal α * ((2⁻¹ : ℝ≥0∞) *
          (∫⁻ x in Um m₁, ∫⁻ x' in Um m₂, P1 x x' ∂volume ∂volume +
            ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂, P2 x x' ∂volume ∂volume)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (by simp : (2⁻¹ : ℝ≥0∞) ≠ ∞)]
          rw [← lintegral_add_left' hP1_out_meas]
          congr 1; congr 1
          refine setLIntegral_congr_fun (hUm_meas m₁) fun x _ ↦ ?_
          dsimp only [P1, P2]
          rw [lintegral_add_left ((hK_slice_meas x).const_mul _)]
    _ ≤ ENNReal.ofReal α * ((2⁻¹ : ℝ≥0∞) *
          (ENNReal.ofReal C_schur * Im m₁ + ENNReal.ofReal C_schur * Im m₂)) := by
          gcongr
    _ = ENNReal.ofReal (C_H * C_schur * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2)) *
          ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂)) := by
          rw [← mul_add,
            show ENNReal.ofReal α * ((2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal C_schur * (Im m₁ + Im m₂))) =
              (ENNReal.ofReal α * ENNReal.ofReal C_schur) *
                ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂)) by ring,
            ← ENNReal.ofReal_mul hα_pos.le]
          congr 2; dsimp only [α]; ring

/-- Symmetric Schur double-sum contraction over a finite set of integer scales $F$. -/
private lemma schur_finset_sum_le {a : ℝ} (ha : 0 ≤ a) (F : Finset ℤ) (Im : ℤ → ℝ≥0∞) :
    ∑ m₁ ∈ F, ∑ m₂ ∈ F,
        ENNReal.ofReal (a * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2)) *
          ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂)) ≤
      ENNReal.ofReal (a * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * ∑ m ∈ F, Im m := by
  let w (m₁ m₂ : ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal (a * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2))
  have hsym : ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂)) =
      ∑ m₁ ∈ F, (∑ m₂ ∈ F, w m₁ m₂) * Im m₁ := by
    calc ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * ((2⁻¹ : ℝ≥0∞) * (Im m₁ + Im m₂))
        = (2⁻¹ : ℝ≥0∞) * ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * Im m₁ +
          (2⁻¹ : ℝ≥0∞) * ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * Im m₂ := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
      _ = (2⁻¹ : ℝ≥0∞) * ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * Im m₁ +
          (2⁻¹ : ℝ≥0∞) * ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * Im m₁ := by
            congr 2
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            dsimp only [w]; rw [abs_sub_comm]
      _ = ∑ m₁ ∈ F, ∑ m₂ ∈ F, w m₁ m₂ * Im m₁ := by
            rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      _ = ∑ m₁ ∈ F, (∑ m₂ ∈ F, w m₁ m₂) * Im m₁ :=
            Finset.sum_congr rfl fun m₁ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsym]
  have hrow (m₁ : ℤ) : ∑ m₂ ∈ F, w m₁ m₂ ≤
      ENNReal.ofReal (a * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) := by
    dsimp only [w]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_zpow_abs_sub_le F m₁) ha)
  calc ∑ m₁ ∈ F, (∑ m₂ ∈ F, w m₁ m₂) * Im m₁
      ≤ ∑ m₁ ∈ F, ENNReal.ofReal (a * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * Im m₁ :=
          Finset.sum_le_sum fun m₁ _ ↦ mul_le_mul_left (hrow m₁) _
    _ = ENNReal.ofReal (a * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * ∑ m₁ ∈ F, Im m₁ :=
          (Finset.mul_sum _ _ _).symm

/-- Self-duality and Schur-test bound on a bounded finite-shell subset
$U = B(0, R) \cap \bigcup_{m \in F} \mathrm{nearShell}\; E\; m$. -/
private lemma lintegral_rieszCancelOp_sq_bounded_le {n : ℕ} {C C_H : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (hCH_pos : 0 < C_H)
    (hCH : ∀ (j k : Fin (n + 1)) (m₁ m₂ : ℤ) {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))},
      x₁ ∈ nearShell E m₁ → x₂ ∈ nearShell E m₂ →
      |rieszCancelCorr n j k E x₁ x₂| ≤
        C_H * (2 : ℝ) ^ (-((|m₁ - m₂| : ℤ) : ℝ) / 2) * (2 : ℝ) ^ (max m₁ m₂) *
          ((2 : ℝ) ^ (max m₁ m₂) + ‖x₁ - x₂‖) ^ (-((n : ℝ) + 1)))
    (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) {R : ℝ} (_hR : 0 < R) (F : Finset ℤ) :
    let ω := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
    let C_schur := (180 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) * C ^ 2 * ω
    let C_geom := 2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let U := Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ ⋃ m ∈ F, nearShell E m
    ∫⁻ x in U, ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
      ENNReal.ofReal (C_H * C_schur * C_geom) *
        ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  intro ω C_schur C_geom U
  have hC_pos := hE.pos_constant
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hCschur_pos : 0 < C_schur := by dsimp only [C_schur]; positivity
  have h1sub_half : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hCgeom_pos : 0 < C_geom := by dsimp only [C_geom]; positivity
  by_cases hF : F.Nonempty
  swap
  · have hUemp : U = ∅ := by
      dsimp only [U]
      rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      simp
    rw [hUemp, setLIntegral_empty]; exact bot_le
  -- Establish σ-finiteness of `μH[n].restrict E` and finiteness of `volume.restrict U`.
  have hSigmaE : SigmaFinite (μH[n].restrict E) := hE.sigmaFinite_restrict hn
  have hUm : MeasurableSet U :=
    measurableSet_ball.inter (Finset.measurableSet_biUnion F fun m _ ↦
      measurableSet_nearShell hE.isClosed m)
  have hU_sub : U ⊆ nearSet E := fun x hx ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx.2
    obtain ⟨_, hxns⟩ := mem_iUnion.mp hm
    exact hxns.1
  have hvolU_fin : volume U < ∞ :=
    (measure_mono (inter_subset_left : U ⊆ Metric.ball 0 R)).trans_lt measure_ball_lt_top
  have hFinU : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvolU_fin⟩
  set m_min : ℤ := F.min' hF
  set δ : ℝ := (2 : ℝ) ^ m_min
  have hδ_pos : 0 < δ := zpow_pos zero_lt_two m_min
  have hδ_le (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ U) : δ ≤ Metric.infDist x E := by
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx.2
    obtain ⟨hmF, hxns⟩ := mem_iUnion.mp hm
    exact (zpow_le_zpow_right₀ one_le_two (Finset.min'_le F m hmF)).trans hxns.2.2.1
  -- Uniform bounds for `rieszCancelKernel` and `rieszCancelOp` on `U`.
  set C_k2 : ℝ := (cancelSizeConst n C) ^ 2 *
    ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ) ^ (-((n : ℝ) + 2))))
  have h1sub_n2 : 0 < 1 - (2 : ℝ) ^ (-((n : ℝ) + 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hCk2_pos : 0 < C_k2 := by
    have := cancelSizeConst_pos n hC_pos; dsimp only [C_k2]; positivity
  have hf2_int : Integrable (fun y ↦ f y ^ 2) (μH[n].restrict E) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  set F2 : ℝ := ∫ y in E, f y ^ 2 ∂μH[n]
  have hF2_nn : 0 ≤ F2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hF2_eq : ENNReal.ofReal F2 = ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hK2_int (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ U) :
      ∫ y in E, (rieszCancelKernel n j k E x y) ^ 2 ∂μH[n] ≤ C_k2 * δ ^ (-(n : ℝ)) := by
    have hk2m := (hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1
    have hk2i := (memLp_two_iff_integrable_sq hk2m.aestronglyMeasurable).mp hk2m
    have hlin := lintegral_rieszCancelKernel_sq_le hE hn j k (hU_sub hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hk2i (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlin
    have hnn_rhs : 0 ≤ C_k2 * (Metric.infDist x E) ^ (-(n : ℝ)) :=
      mul_nonneg hCk2_pos.le (Real.rpow_nonneg (lt_of_lt_of_le hδ_pos (hδ_le x hx)).le _)
    have hreal : ∫ y in E, (rieszCancelKernel n j k E x y) ^ 2 ∂μH[n] ≤
        C_k2 * (Metric.infDist x E) ^ (-(n : ℝ)) :=
      (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hlin
    have hpow : (Metric.infDist x E) ^ (-(n : ℝ)) ≤ δ ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ_pos (hδ_le x hx) (by linarith)
    exact hreal.trans (mul_le_mul_of_nonneg_left hpow hCk2_pos.le)
  set M_R : ℝ := Real.sqrt (F2 * (C_k2 * δ ^ (-(n : ℝ))))
  have hRf_le (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ U) :
      |rieszCancelOp n j k E f x| ≤ M_R := by
    rw [hE.rieszCancelOp_eq_integral hn j k hf (hU_sub hx).1]
    have hcs := integral_mul_sq_le_mul (hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1 hf
    have hsq : (∫ y in E, rieszCancelKernel n j k E x y * f y ∂μH[n]) ^ 2 ≤
        F2 * (C_k2 * δ ^ (-(n : ℝ))) :=
      hcs.trans ((mul_le_mul_of_nonneg_right (hK2_int x hx) hF2_nn).trans_eq (mul_comm _ _))
    exact Real.abs_le_sqrt hsq
  -- Define the dual test function `g(x) = R f(x) / dist(x, E)`.
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ rieszCancelOp n j k E f x / Metric.infDist x E
  have hg_cont : ContinuousOn g U :=
    ((hE.continuousOn_rieszCancelOp hn j k hf).mono hU_sub).div
      (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
        (lt_of_lt_of_le hδ_pos (hδ_le x hx)).ne'
  have hg_meas : AEStronglyMeasurable g (volume.restrict U) :=
    hg_cont.aestronglyMeasurable hUm
  have hg_bdd (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ U) : |g x| ≤ M_R / δ := by
    dsimp only [g]
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ_pos (hδ_le x hx))]
    exact div_le_div₀ (Real.sqrt_nonneg _) (hRf_le x hx) hδ_pos (hδ_le x hx)
  set I_U : ℝ := ∫ x in U, (rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E ∂volume
  have hIU_int : Integrable (fun x ↦ (rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)
      (volume.restrict U) := by
    have hcont : ContinuousOn (fun x ↦ (rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) U :=
      (((hE.continuousOn_rieszCancelOp hn j k hf).mono hU_sub).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          (lt_of_lt_of_le hδ_pos (hδ_le x hx)).ne'
    refine (integrable_const (M_R ^ 2 / δ)).mono' (hcont.aestronglyMeasurable hUm) ?_
    filter_upwards [ae_restrict_mem hUm] with x hx
    have ht_pos : 0 < Metric.infDist x E := lt_of_lt_of_le hδ_pos (hδ_le x hx)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ht_pos.le)]
    have hsq : (rieszCancelOp n j k E f x) ^ 2 ≤ M_R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hRf_le x hx) 2
    exact div_le_div₀ (sq_nonneg M_R) hsq hδ_pos (hδ_le x hx)
  have hIU_nn : 0 ≤ I_U :=
    integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) Metric.infDist_nonneg
  have hIU_eq_lin : ∫⁻ x in U,
        ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume =
      ENNReal.ofReal I_U :=
    (ofReal_integral_eq_lintegral_ofReal hIU_int
      (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) Metric.infDist_nonneg)).symm
  -- Null-complement helpers and kernel product measurability.
  have hU_compl : (volume.restrict U) Uᶜ = 0 := by
    rw [Measure.restrict_apply hUm.compl, compl_inter_self, measure_empty]
  have hE_compl : (μH[n].restrict E) Eᶜ = 0 := by
    rw [Measure.restrict_apply hE.isClosed.measurableSet.compl, compl_inter_self, measure_empty]
  have hK_prod_meas : AEStronglyMeasurable (Function.uncurry (rieszCancelKernel n j k E))
      ((volume.restrict U).prod (μH[n].restrict E)) := by
    have hrest : ((volume.restrict U).prod (μH[n].restrict E)).restrict (U ×ˢ E) =
        (volume.restrict U).prod (μH[n].restrict E) :=
      Measure.restrict_eq_self_of_ae_mem (ae_mem_prod_of_compl_zero hU_compl hE_compl)
    rw [← hrest]
    exact ((hE.continuousOn_rieszCancelKernel_prod hn j k).mono
      (Set.prod_mono hU_sub Subset.rfl)).aestronglyMeasurable (hUm.prod hE.isClosed.measurableSet)
  -- Define `h(y) = ∫ x in U, K_can(x, y) * g(x) dx` and establish Fubini #1.
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ ∫ x in U, rieszCancelKernel n j k E x y * g x ∂volume
  have hPhi1_int : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ g p.1 * (rieszCancelKernel n j k E p.1 p.2 * f p.2))
      ((volume.restrict U).prod (μH[n].restrict E)) := by
    have hmeas1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ g p.1 * (rieszCancelKernel n j k E p.1 p.2 * f p.2))
        ((volume.restrict U).prod (μH[n].restrict E)) :=
      hg_meas.comp_fst.mul (hK_prod_meas.mul hf.aestronglyMeasurable.comp_snd)
    refine (integrable_prod_iff hmeas1).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hUm] with x hx
      exact ((hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1.integrable_mul hf).const_mul (g x)
    · refine (integrable_const ((M_R / δ) * M_R)).mono' hmeas1.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem hUm] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ y in E, ‖g x * (rieszCancelKernel n j k E x y * f y)‖ ∂μH[n] =
          |g x| * ∫ y in E, |rieszCancelKernel n j k E x y| * |f y| ∂μH[n] := by
        simp_rw [norm_mul, Real.norm_eq_abs, integral_const_mul]
      rw [h1]
      have hcs := integral_mul_sq_le_mul (hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1.norm
        hf.norm
      have habs_le : ∫ y in E, |rieszCancelKernel n j k E x y| * |f y| ∂μH[n] ≤ M_R := by
        have hsq : (∫ y in E, |rieszCancelKernel n j k E x y| * |f y| ∂μH[n]) ^ 2 ≤
            F2 * (C_k2 * δ ^ (-(n : ℝ))) := by
          simp_rw [Real.norm_eq_abs, sq_abs] at hcs
          exact hcs.trans ((mul_le_mul_of_nonneg_right (hK2_int x hx) hF2_nn).trans_eq
            (mul_comm _ _))
        exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
      exact mul_le_mul (hg_bdd x hx) habs_le (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hIU_eq_fh : I_U = ∫ y in E, f y * h y ∂μH[n] := by
    have hstep1 : I_U = ∫ x in U, ∫ y in E,
        g x * (rieszCancelKernel n j k E x y * f y) ∂μH[n] ∂volume := by
      refine setIntegral_congr_fun hUm fun x hx ↦ ?_
      rw [integral_const_mul, ← hE.rieszCancelOp_eq_integral hn j k hf (hU_sub hx).1]
      dsimp only [g]; ring
    rw [hstep1, integral_integral_swap hPhi1_int]
    refine setIntegral_congr_fun hE.isClosed.measurableSet fun y _ ↦ ?_
    have hfun : (fun x ↦ g x * (rieszCancelKernel n j k E x y * f y)) =
        fun x ↦ f y * (rieszCancelKernel n j k E x y * g x) := by ext x; ring
    rw [hfun, integral_const_mul]
  -- Fubini #2: `h ∈ L²(μH[n].restrict E)` and correlation quadratic form.
  let μU2 : Measure (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    (volume.restrict U).prod (volume.restrict U)
  let Φ₂ : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
      EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun q ↦ g q.1.1 * g q.1.2 *
      (rieszCancelKernel n j k E q.1.1 q.2 * rieszCancelKernel n j k E q.1.2 q.2)
  have hU2ae : ∀ᵐ p ∂μU2, p ∈ U ×ˢ U := ae_mem_prod_of_compl_zero hU_compl hU_compl
  have hPhi2_meas : AEStronglyMeasurable Φ₂ (μU2.prod (μH[n].restrict E)) :=
    aestronglyMeasurable_corrIntegrand hE hn j k hUm hU_sub hg_cont
  have hPhi2_int : Integrable Φ₂ (μU2.prod (μH[n].restrict E)) := by
    refine (integrable_prod_iff hPhi2_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [hU2ae] with ⟨x, x'⟩ ⟨hx, hx'⟩
      simpa only [Φ₂, Pi.mul_apply] using
        ((hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1.integrable_mul
          (hE.memLp_rieszCancelKernel hn j k (hU_sub hx')).1).const_mul (g x * g x')
    · refine (integrable_const ((M_R / δ) ^ 2 * (C_k2 * δ ^ (-(n : ℝ))))).mono'
        hPhi2_meas.norm.integral_prod_right' ?_
      filter_upwards [hU2ae] with ⟨x, x'⟩ ⟨hx, hx'⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ y in E, ‖Φ₂ ((x, x'), y)‖ ∂μH[n] =
          (|g x| * |g x'|) * ∫ y in E,
            |rieszCancelKernel n j k E x y| * |rieszCancelKernel n j k E x' y| ∂μH[n] := by
        dsimp only [Φ₂]; simp_rw [norm_mul, Real.norm_eq_abs, integral_const_mul]
      rw [h1]
      have hcs := integral_mul_sq_le_mul (hE.memLp_rieszCancelKernel hn j k (hU_sub hx)).1.norm
        (hE.memLp_rieszCancelKernel hn j k (hU_sub hx')).1.norm
      simp_rw [Real.norm_eq_abs, sq_abs] at hcs
      have hsq : (∫ y in E,
            |rieszCancelKernel n j k E x y| * |rieszCancelKernel n j k E x' y| ∂μH[n]) ^ 2 ≤
          (C_k2 * δ ^ (-(n : ℝ))) ^ 2 := by
        calc (∫ y in E,
                |rieszCancelKernel n j k E x y| * |rieszCancelKernel n j k E x' y| ∂μH[n]) ^ 2
            ≤ (C_k2 * δ ^ (-(n : ℝ))) * (C_k2 * δ ^ (-(n : ℝ))) :=
                hcs.trans (mul_le_mul (hK2_int x hx) (hK2_int x' hx')
                  (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
          _ = (C_k2 * δ ^ (-(n : ℝ))) ^ 2 := (sq _).symm
      have hkk : ∫ y in E,
            |rieszCancelKernel n j k E x y| * |rieszCancelKernel n j k E x' y| ∂μH[n] ≤
          C_k2 * δ ^ (-(n : ℝ)) := by
        have hsqrt := Real.abs_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity)] at hsqrt
        exact (le_abs_self _).trans hsqrt
      exact mul_le_mul
        (by rw [sq]; exact mul_le_mul (hg_bdd x hx) (hg_bdd x' hx') (abs_nonneg _) (by positivity))
        hkk (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hhy_sq (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ E) :
      h y ^ 2 = ∫ p, Φ₂ (p, y) ∂μU2 := by
    have hKbdd (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ U) :
        |rieszCancelKernel n j k E x y| ≤ cancelSizeConst n C * δ ^ (-(n : ℝ)) := by
      have ht_pos : 0 < Metric.infDist x E := lt_of_lt_of_le hδ_pos (hδ_le x hx)
      have h1 := hE.abs_rieszCancelKernel_le hn j k (hU_sub hx) hy
      have h2 : (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) ≤
          (Metric.infDist x E) ^ (-((n : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos ht_pos (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)
      have h3 : Metric.infDist x E * (Metric.infDist x E) ^ (-((n : ℝ) + 1)) =
          (Metric.infDist x E) ^ (-(n : ℝ)) := by
        have h3' : (Metric.infDist x E) ^ (1 : ℝ) * (Metric.infDist x E) ^ (-((n : ℝ) + 1)) =
            (Metric.infDist x E) ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        simpa only [Real.rpow_one] using h3'
      have h4 : (Metric.infDist x E) ^ (-(n : ℝ)) ≤ δ ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hδ_pos (hδ_le x hx) (by linarith)
      have := cancelSizeConst_pos n hC_pos
      calc |rieszCancelKernel n j k E x y|
          ≤ cancelSizeConst n C * Metric.infDist x E *
              (Metric.infDist x E) ^ (-((n : ℝ) + 1)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = cancelSizeConst n C * (Metric.infDist x E) ^ (-(n : ℝ)) := by rw [mul_assoc, h3]
        _ ≤ cancelSizeConst n C * δ ^ (-(n : ℝ)) := by gcongr
    have hint_one :
        Integrable (fun x ↦ rieszCancelKernel n j k E x y * g x) (volume.restrict U) := by
      have hcont : ContinuousOn (fun x ↦ rieszCancelKernel n j k E x y * g x) U :=
        ((hE.continuousOn_rieszCancelKernel_prod hn j k).comp (f := fun x ↦ (x, y))
          (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ ⟨hU_sub hx, hy⟩).mul hg_cont
      refine (integrable_const ((cancelSizeConst n C * δ ^ (-(n : ℝ))) * (M_R / δ))).mono'
        (hcont.aestronglyMeasurable hUm) ?_
      filter_upwards [ae_restrict_mem hUm] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := cancelSizeConst_pos n hC_pos
      exact mul_le_mul (hKbdd x hx) (hg_bdd x hx) (abs_nonneg _) (by positivity)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ Φ₂ (p, y)) μU2 := by
      have hfun : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          Φ₂ (p, y)) = fun p ↦ (rieszCancelKernel n j k E p.1 y * g p.1) *
            (rieszCancelKernel n j k E p.2 y * g p.2) := by ext p; dsimp only [Φ₂]; ring
      rw [hfun]; exact hint_one.mul_prod hint_one
    rw [integral_prod _ hprod_int]
    have hfun (x : EuclideanSpace ℝ (Fin (n + 1))) :
        (fun x' ↦ Φ₂ ((x, x'), y)) =
        fun x' ↦ (rieszCancelKernel n j k E x y * g x) *
          (rieszCancelKernel n j k E x' y * g x') := by ext x'; dsimp only [Φ₂]; ring
    simp_rw [hfun, integral_const_mul, integral_mul_const]; rw [sq]
  have hh_mem2 : MemLp h 2 (μH[n].restrict E) := by
    have hh_meas : AEStronglyMeasurable h (μH[n].restrict E) :=
      ((hK_prod_meas.mul hg_meas.comp_fst).prod_swap).integral_prod_right'
    refine (memLp_two_iff_integrable_sq hh_meas).mpr ((hPhi2_int.integral_prod_right).congr ?_)
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    exact (hhy_sq y hy).symm
  have hh2_eq_corr : ∫ y in E, h y ^ 2 ∂μH[n] =
      ∫ x in U, ∫ x' in U, g x * g x' * rieszCancelCorr n j k E x x' ∂volume ∂volume := by
    have h1 : ∫ y in E, h y ^ 2 ∂μH[n] = ∫ y in E, ∫ p, Φ₂ (p, y) ∂μU2 ∂μH[n] :=
      setIntegral_congr_fun hE.isClosed.measurableSet fun y hy ↦ hhy_sq y hy
    rw [h1, ← integral_integral_swap hPhi2_int, integral_prod _ hPhi2_int.integral_prod_left]
    refine setIntegral_congr_fun hUm fun x _ ↦ setIntegral_congr_fun hUm fun x' _ ↦ ?_
    dsimp only [Φ₂, rieszCancelCorr]; rw [integral_const_mul]
  -- Apply dyadic-shell Schur contraction to bound `∫_E h^2`.
  let Um (m : ℤ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ nearShell E m
  have hUm_meas (m : ℤ) : MeasurableSet (Um m) :=
    measurableSet_ball.inter (measurableSet_nearShell hE.isClosed m)
  have hU_eq_biUnion : U = ⋃ m ∈ F, Um m := by ext x; simp [U, Um, mem_iUnion]
  have hUm_disj : (F : Set ℤ).PairwiseDisjoint Um := fun m₁ _ m₂ _ hne ↦
    (pairwise_disjoint_nearShell E hne).mono inter_subset_right inter_subset_right
  have hh2_le_schur : ENNReal.ofReal (∫ y in E, h y ^ 2 ∂μH[n]) ≤
      ENNReal.ofReal (C_H * C_schur * C_geom) * ENNReal.ofReal I_U := by
    have hh2_nn : 0 ≤ ∫ y in E, h y ^ 2 ∂μH[n] := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← Real.eNorm_eq_ofReal hh2_nn, hh2_eq_corr]
    have hstep1 :
        ‖∫ x in U, ∫ x' in U, g x * g x' * rieszCancelCorr n j k E x x' ∂volume ∂volume‖ₑ ≤
        ∫⁻ x in U, ∫⁻ x' in U,
          ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume ∂volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        (setLIntegral_mono' hUm fun x _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono' hUm fun x' _ ↦ ?_))
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul]
    have hsplit_sum :
        ∫⁻ x in U, ∫⁻ x' in U,
          ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume ∂volume =
        ∑ m₁ ∈ F, ∑ m₂ ∈ F, ∫⁻ x in Um m₁, ∫⁻ x' in Um m₂,
          ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume ∂volume := by
      rw [hU_eq_biUnion, lintegral_biUnion_finset hUm_disj (fun m _ ↦ hUm_meas m)]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hinner (x : EuclideanSpace ℝ (Fin (n + 1))) :
          ∫⁻ x' in ⋃ m₂ ∈ F, Um m₂,
            ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume =
          ∑ m₂ ∈ F, ∫⁻ x' in Um m₂,
            ENNReal.ofReal (|g x| * |g x'| * |rieszCancelCorr n j k E x x'|) ∂volume :=
        lintegral_biUnion_finset hUm_disj (fun m _ ↦ hUm_meas m) _
      simp_rw [hinner]
      rw [lintegral_finsetSum']
      intro m₂ hm₂
      have hH_meas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            g p.1 * g p.2 * rieszCancelCorr n j k E p.1 p.2) μU2 := by
        refine hPhi2_int.integral_prod_left.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ ?_)
        dsimp only [Φ₂, rieszCancelCorr]; rw [integral_const_mul]
      have hle_meas : (volume.restrict (Um m₁)).prod (volume.restrict (Um m₂)) ≤ μU2 :=
        Measure.prod_mono
          (Measure.restrict_mono (by rw [hU_eq_biUnion]; exact subset_biUnion_of_mem hm₁) le_rfl)
          (Measure.restrict_mono (by rw [hU_eq_biUnion]; exact subset_biUnion_of_mem hm₂) le_rfl)
      have habs_meas : AEMeasurable
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            ENNReal.ofReal (|g p.1| * |g p.2| * |rieszCancelCorr n j k E p.1 p.2|))
          ((volume.restrict (Um m₁)).prod (volume.restrict (Um m₂))) := by
        refine (hH_meas.norm.mono_measure hle_meas).aemeasurable.ennreal_ofReal.congr
          (ae_of_all _ fun p ↦ ?_)
        simp [Real.norm_eq_abs]
      exact habs_meas.lintegral_prod_right'
    let Im (m : ℤ) : ℝ≥0∞ :=
      ∫⁻ x in Um m, ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume
    have hsum_Im : ∑ m ∈ F, Im m = ENNReal.ofReal I_U := by
      rw [← hIU_eq_lin, hU_eq_biUnion,
        lintegral_biUnion_finset hUm_disj (fun m _ ↦ hUm_meas m)]
    refine hstep1.trans (hsplit_sum.trans_le ?_)
    refine (Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
      schur_shell_pair_le hE hn hCH_pos hCH j k hf R m₁ m₂).trans ?_
    simpa only [hsum_Im, C_geom] using
      schur_finset_sum_le (a := C_H * C_schur) (by positivity) F Im
  -- Finish self-duality: `I_U ^ 2 ≤ F2 * (C_H * C_schur * C_geom * I_U)`, cancel `I_U`.
  have hh2_le_real : ∫ y in E, h y ^ 2 ∂μH[n] ≤ C_H * C_schur * C_geom * I_U := by
    rw [← ENNReal.ofReal_mul (by positivity)] at hh2_le_schur
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh2_le_schur
  have hIU_sq : I_U ^ 2 ≤ (C_H * C_schur * C_geom * F2) * I_U := by
    calc I_U ^ 2 = (∫ y in E, f y * h y ∂μH[n]) ^ 2 := by rw [hIU_eq_fh]
      _ ≤ F2 * ∫ y in E, h y ^ 2 ∂μH[n] := integral_mul_sq_le_mul hf hh_mem2
      _ ≤ F2 * (C_H * C_schur * C_geom * I_U) := mul_le_mul_of_nonneg_left hh2_le_real hF2_nn
      _ = (C_H * C_schur * C_geom * F2) * I_U := by ring
  have hIU_le : I_U ≤ C_H * C_schur * C_geom * F2 := by
    rcases eq_or_lt_of_le hIU_nn with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using hIU_sq) hpos
  rw [hIU_eq_lin, ← hF2_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hIU_le

/-- **Theorem 1A (Schur-test $L^2$ bound for the cancellation operator)**:
For every $n \ge 1$ and $C > 0$, there exists $C_{\mathrm{can}}(n, C) > 0$ such that on every
$(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$, all $j, k \in \mathrm{Fin}(n + 1)$, and every
$f \in L^2(\mathcal{H}^n \llcorner_E)$,
$$\int_{\mathrm{nearSet}\; E} \frac{(R_{j,k} f(x))^2}{\mathrm{dist}(x, E)} \, dx
  \le C_{\mathrm{can}}(n, C) \int_E f(y)^2 \, d\mathcal{H}^n(y).$$ -/
theorem exists_lintegral_rieszCancelOp_sq_le {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ C_can : ℝ, 0 < C_can ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in nearSet E,
              ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
            ENNReal.ofReal C_can * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := exists_abs_rieszCancelCorr_le hn hC
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  set C_schur : ℝ := (180 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) * C ^ 2 * ω
  set C_geom : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  set C_can : ℝ := C_H * C_schur * C_geom
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have h1sub_half : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hCcan_pos : 0 < C_can := by dsimp only [C_can, C_schur, C_geom]; positivity
  refine ⟨C_can, hCcan_pos, fun E hE j k f hf ↦ ?_⟩
  let U (N : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((N : ℝ) + 1) ∩
      ⋃ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), nearShell E m
  have hU_mono : Monotone U := fun N₁ N₂ hN x ⟨hB, hS⟩ ↦ by
    refine ⟨Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hN 1) hB, ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hS
    obtain ⟨hmI, hxns⟩ := mem_iUnion.mp hm
    have hmI' : m ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ) := by
      rw [Finset.mem_Icc] at hmI ⊢; omega
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmI', hxns⟩⟩
  have hU_union : ⋃ N : ℕ, U N = nearSet E := by
    ext x
    simp only [U, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨_, _, m, _, hxns⟩ ↦ hxns.1, fun hx ↦ ?_⟩
    have hx_iU : x ∈ ⋃ m : ℤ, nearShell E m := by
      rwa [← nearSet_eq_iUnion_nearShell hE.isClosed hE.nonempty]
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hx_iU
    let N : ℕ := max (Nat.floor ‖x‖) m.natAbs
    refine ⟨N, Metric.mem_ball.mpr ?_, ⟨m, ?_, hxm⟩⟩
    · rw [dist_zero_right]
      exact (Nat.lt_floor_add_one ‖x‖).trans_le
        (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
    · rw [Finset.mem_Icc]
      have h1 : m.natAbs ≤ N := le_max_right _ _
      omega
  rw [← hU_union, setLIntegral_iUnion_of_directed _ hU_mono.directed_le]
  exact iSup_le fun N ↦
    lintegral_rieszCancelOp_sq_bounded_le hE hn hCH_pos (fun j' k' m₁ m₂ _ _ hx₁ hx₂ ↦
      hCH hE j' k' m₁ m₂ hx₁ hx₂) j k hf (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      (Finset.Icc (-(N : ℤ)) (N : ℤ))

end SchurBound

end MeasureTheory
