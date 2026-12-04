module

public import PaperLib.Statistics.Estimation.Isotonic.MonotoneCone
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.PartialSups
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Maximal Inequalities for Running Block Averages of Independent Centered Noise

This module establishes $L^2$ and $L^p$ ($1 \le p < 3$) maximal inequalities for running block
averages $\max_{u \le k} \bar{\delta}_{u, v}$ and $\max_{v \ge k} \overline{(-\delta)}_{u, v}$ of
independent mean-zero random variables $\delta : \mathrm{Fin}\, n \to \Omega \to \mathbb{R}$,
together with coordinatewise measurability and $L^q$ membership of isotonic regression errors.

The proofs avoid constructing abstract filtrations: Doob's $L^2$ and $L^p$ maximal inequalities
for partial sums are proved directly from pathwise summation-by-parts combined with
finite-block independence (`ProbabilityTheory.iIndepFun.indepFun_finset₀`) and
`IndepFun.integral_mul_eq_mul_integral`. Dyadic shell summation yields the block-average bounds,
Lyapunov's inequality covers $1 \le p \le 2$, and a one-dimensional Taylor inequality gives the
Rosenthal $L^p$ moment bound for $2 \le p \le 3$.

## Main declarations

- `PaperLib.ProbabilityTheory.memLp_isotonicProj_add_sub`: coordinatewise $L^q$ membership of the
  isotonic estimation error $\hat{T}_i - \theta_i$.
- `PaperLib.ProbabilityTheory.measurable_isotonicProj_add_eval`: coordinatewise Borel measurability
  of $\omega \mapsto \mathrm{isotonicProj}(\theta + \delta(\omega))_i$.
- `PaperLib.ProbabilityTheory.integral_sq_max_zero_sup_blockAvg_le`,
  `PaperLib.ProbabilityTheory.integral_sq_max_zero_sup_blockAvg_right_le`: $L^2$ maximal
  inequalities for left- and right-anchored running block averages.
- `PaperLib.ProbabilityTheory.blockAvgMaxConst`, `PaperLib.ProbabilityTheory.blockAvgMaxConst_def`,
  `PaperLib.ProbabilityTheory.blockAvgMaxConst_pos`,
  `PaperLib.ProbabilityTheory.integral_rpow_max_zero_sup_blockAvg_le`,
  `PaperLib.ProbabilityTheory.integral_rpow_max_zero_sup_blockAvg_right_le`: $L^p$ ($1 \le p < 3$)
  maximal inequalities for left- and right-anchored running block averages.

## References

* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139020893.
* C.-H. Zhang, *Risk bounds in isotonic regression*, Ann. Statist. **30** (2002), no. 2,
  528–555, doi:10.1214/aos/1021379864.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Measurability and $L^q$ Membership of Isotonic Regression Errors -/

section MeasurabilityAndLp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Coordinatewise $L^q$ membership of the isotonic regression estimation error
$\hat{T}_i(\omega) - \theta_i$ for a monotone signal $\theta$ when each noise coordinate lies
in $L^q(P)$ ($q \ge 0$). -/
theorem memLp_isotonicProj_add_sub {n : ℕ} {θ : Fin n → ℝ} (hθ : Monotone θ)
    {δ : Fin n → Ω → ℝ} {q : ℝ≥0∞} (hδ : ∀ i, MemLp (δ i) q P) (i : Fin n) :
    MemLp (fun ω ↦ isotonicProj (fun j ↦ θ j + δ j ω) i - θ i) q P := by
  have hθ_aesm : AEStronglyMeasurable (fun ω ↦ fun j ↦ θ j + δ j ω) P :=
    (AEMeasurable.of_eval fun j ↦
      aemeasurable_const.add (hδ j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ isotonicProj (fun j ↦ θ j + δ j ω) i - θ i) P :=
    (((continuous_apply i).comp (continuous_isotonicProj n)).comp_aestronglyMeasurable
      hθ_aesm).sub aestronglyMeasurable_const
  have hsum : MemLp (fun ω ↦ ∑ j : Fin n, ‖δ j ω‖) q P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hδ j).norm
  refine hsum.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hlip := sum_sq_isotonicProj_sub_le (fun j ↦ θ j + δ j ω) θ
  rw [isotonicProj_eq_self_of_monotone hθ] at hlip
  have hterm : (isotonicProj (fun j ↦ θ j + δ j ω) i - θ i) ^ 2 ≤
      ∑ j : Fin n, (isotonicProj (fun j ↦ θ j + δ j ω) j - θ j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (isotonicProj (fun j ↦ θ j + δ j ω) j - θ j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq_le : ∑ j : Fin n, (δ j ω) ^ 2 ≤ (∑ j : Fin n, |δ j ω|) ^ 2 := by
    have hnn : ∀ j : Fin n, 0 ≤ |δ j ω| := fun j ↦ abs_nonneg _
    calc
      ∑ j : Fin n, (δ j ω) ^ 2 = ∑ j : Fin n, |δ j ω| * |δ j ω| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← sq, sq_abs]
      _ ≤ ∑ j : Fin n, |δ j ω| * (∑ k : Fin n, |δ k ω|) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)) (hnn j)
      _ = (∑ j : Fin n, |δ j ω|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hδ_eq : ∑ j : Fin n, (θ j + δ j ω - θ j) ^ 2 = ∑ j : Fin n, (δ j ω) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hδ_eq] at hlip
  have hnorm_sq : ‖isotonicProj (fun j ↦ θ j + δ j ω) i - θ i‖ ^ 2 ≤
      (∑ j : Fin n, ‖δ j ω‖) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hterm.trans (hlip.trans hsq_le)
  have hnonneg : 0 ≤ ∑ j : Fin n, ‖δ j ω‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  nlinarith [norm_nonneg (isotonicProj (fun j ↦ θ j + δ j ω) i - θ i)]

/-- Coordinatewise Borel measurability of `ω ↦ isotonicProj (fun j ↦ θ j + δ j ω) i`. -/
theorem measurable_isotonicProj_add_eval {n : ℕ} (θ : Fin n → ℝ) {δ : Fin n → Ω → ℝ}
    (hδ : ∀ j, Measurable (δ j)) (i : Fin n) :
    Measurable (fun ω ↦ isotonicProj (fun j ↦ θ j + δ j ω) i) :=
  (measurable_isotonicProj_eval i).comp
    (Measurable.of_eval fun j ↦ measurable_const.add (hδ j))

end MeasurabilityAndLp

/-! ### Pathwise Doob $L^p$ Maximal Inequality and Rosenthal Moment Bound -/

section PartialSumMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Ω → ℝ} {q : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) q P) :
    MemLp (fun ω ↦ s.sup' hs fun i ↦ f i ω) q P := by
  have h : MemLp (s.sup' hs f) q P :=
    Finset.sup'_induction hs f (p := fun g ↦ MemLp g q P) (fun _ ha _ hb ↦ ha.sup hb) hf
  have heq : (fun ω ↦ s.sup' hs fun i ↦ f i ω) = s.sup' hs f := by
    ext ω; exact (Finset.sup'_apply (s := s) (H := hs) (f := f) ω).symm
  exact heq ▸ h

private lemma max_zero_add_sub_ge (a d : ℝ) :
    (if 0 ≤ a then (1 : ℝ) else 0) * d ≤ max (a + d) 0 - max a 0 := by
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, one_mul, max_eq_left ha]
    linarith [le_max_left (a + d) 0]
  · simp only [ha, ↓reduceIte, zero_mul, max_eq_right (le_of_not_ge ha), sub_zero]
    exact le_max_right (a + d) 0

private lemma integral_sq_sum_eq_sum_integral_sq {m : ℕ}
    {X : Fin m → Ω → ℝ} (hind : iIndepFun X P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = 0) (hL2 : ∀ j, MemLp (X j) 2 P) :
    ∫ ω, (∑ j : Fin m, X j ω) ^ 2 ∂P = ∑ j : Fin m, ∫ ω, (X j ω) ^ 2 ∂P := by
  have hmul_int : ∀ j k : Fin m, Integrable (fun ω ↦ X j ω * X k ω) P := fun j k ↦
    (hL2 j).integrable_mul (hL2 k)
  have hexp : ∀ ω, (∑ j : Fin m, X j ω) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, X j ω * X k ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hmul_int j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hmul_int j k, Finset.sum_eq_single j]
  · simp_rw [sq]
  · intro k _ hkj
    have hprod := (hind.indepFun hkj.symm).integral_mul_eq_mul_integral
      (hL2 j).aestronglyMeasurable (hL2 k).aestronglyMeasurable
    simpa only [Pi.mul_def, hmean j, zero_mul] using hprod
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma integral_rpow_le_rpow_integral [IsProbabilityMeasure P] {Y : Ω → ℝ} {r q : ℝ}
    (hr : 0 < r) (hrq : r ≤ q) (hYq : MemLp Y (ENNReal.ofReal q) P) :
    ∫ ω, |Y ω| ^ r ∂P ≤ (∫ ω, |Y ω| ^ q ∂P) ^ (r / q) := by
  have hq : 0 < q := lt_of_lt_of_le hr hrq
  have hYr : MemLp Y (ENNReal.ofReal r) P := hYq.mono_exponent (ENNReal.ofReal_le_ofReal hrq)
  have hnorm := eLpNorm_le_eLpNorm_of_exponent_le (f := Y) (μ := P) (ENNReal.ofReal_le_ofReal hrq)
  have heq : ∀ {s : ℝ}, 0 < s → MemLp Y (ENNReal.ofReal s) P →
      (eLpNorm Y (ENNReal.ofReal s) P).toReal ^ s = ∫ ω, |Y ω| ^ s ∂P := fun {s} hs hYs ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top hYs.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]
    have hc : ∫⁻ ω, ‖Y ω‖ₑ ^ s ∂P = ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ s) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
    have hint : Integrable (fun ω ↦ |Y ω| ^ s) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le] using
        hYs.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    rw [hc, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) s) hint.aestronglyMeasurable]
  rw [← heq hr hYr, ← heq hq hYq, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_div_cancel₀ r hq.ne']
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hYq.eLpNorm_lt_top.ne hnorm) hr.le

/-- **Pathwise Doob $L^p$ maximal inequality** ($p > 1$, Acciaio–Beiglböck et al.): for any
nonnegative sequence $x : \mathbb{N} \to \mathbb{R}_{\ge 0}$ and $n \in \mathbb{N}$, setting
$M_k = \mathrm{partialSups}\,x\,k$,
$M_n^p \le \bigl(\frac{p}{p-1}\bigr)^p x_n^p - \frac{p^2}{p-1} \sum_{k < n} M_k^{p-1}
(x_{k+1} - x_k)$. -/
private lemma rpow_partialSups_le_sub_sum {p : ℝ} (hp : 1 < p) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k)
    (n : ℕ) :
    partialSups x n ^ p ≤ (p / (p - 1)) ^ p * x n ^ p -
      (p ^ 2 / (p - 1)) * ∑ k ∈ Finset.range n, partialSups x k ^ (p - 1) * (x (k + 1) - x k) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hM_nn : ∀ k, 0 ≤ partialSups x k := fun k ↦ (hx k).trans (le_partialSups x k)
  have hbase : ∀ n : ℕ, ((p - 1) / p) * partialSups x n ^ p ≤
      partialSups x n ^ (p - 1) * x n -
        ∑ k ∈ Finset.range n, partialSups x k ^ (p - 1) * (x (k + 1) - x k) := by
    intro k
    induction k with
    | zero =>
      simp only [partialSups_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
      have hmul : x 0 ^ (p - 1) * x 0 = x 0 ^ p := by
        rcases eq_or_lt_of_le (hx 0) with hz | hpos
        · rw [← hz, Real.zero_rpow hp1_pos.ne', zero_mul, Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      rw [hmul]
      have hle1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      have hxp : 0 ≤ x 0 ^ p := Real.rpow_nonneg (hx 0) p
      nlinarith
    | succ k ih =>
      have hmax := partialSups_succ x k
      simp only [Order.succ_eq_add_one] at hmax
      rw [Finset.sum_range_succ, hmax]
      rcases le_total (x (k + 1)) (partialSups x k) with hle | hle
      · rw [sup_eq_left.mpr hle]; linarith
      · rw [sup_eq_right.mpr hle]
        have hmul : x (k + 1) ^ (p - 1) * x (k + 1) = x (k + 1) ^ p := by
          rcases eq_or_lt_of_le (hx (k + 1)) with hz | hpos
          · rw [← hz, Real.zero_rpow hp1_pos.ne', zero_mul, Real.zero_rpow hp_pos.ne']
          · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        have hyoung : partialSups x k ^ (p - 1) * x (k + 1) ≤
            ((p - 1) / p) * partialSups x k ^ p + (1 / p) * x (k + 1) ^ p := by
          have hw : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
          have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
            (Real.rpow_nonneg (hM_nn k) p) (Real.rpow_nonneg (hx (k + 1)) p) hw
          have h1 : (partialSups x k ^ p) ^ ((p - 1) / p) = partialSups x k ^ (p - 1) := by
            rw [← Real.rpow_mul (hM_nn k)]; congr 1; field_simp [hp_pos.ne']
          have h2 : (x (k + 1) ^ p) ^ (1 / p) = x (k + 1) := by
            rw [← Real.rpow_mul (hx (k + 1)), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          simpa only [h1, h2] using hgm
        have hsplit : ((p - 1) / p) * x (k + 1) ^ p =
            x (k + 1) ^ p - (1 / p) * x (k + 1) ^ p := by field_simp [hp_pos.ne']
        linarith
  have hyoung2 : partialSups x n ^ (p - 1) * x n ≤
      ((p - 1) / p) ^ 2 * partialSups x n ^ p +
        (1 / p) * (p / (p - 1)) ^ (p - 1) * x n ^ p := by
    have hw : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
    have ha : 0 ≤ ((p - 1) / p) * partialSups x n ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hM_nn n) p)
    have hb : 0 ≤ (p / (p - 1)) ^ (p - 1) * x n ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hx n) p)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) ha hb hw
    have hlhs : (((p - 1) / p) * partialSups x n ^ p) ^ ((p - 1) / p) *
        ((p / (p - 1)) ^ (p - 1) * x n ^ p) ^ (1 / p) = partialSups x n ^ (p - 1) * x n := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hM_nn n) p),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (hx n) p),
        ← Real.rpow_mul (hM_nn n), ← Real.rpow_mul (hx n), ← Real.rpow_mul (by positivity)]
      have hc1 : p * ((p - 1) / p) = p - 1 := by field_simp [hp_pos.ne']
      have hc2 : p * (1 / p) = 1 := by field_simp [hp_pos.ne']
      have hc3 : (p - 1) * (1 / p) = (p - 1) / p := by ring
      rw [hc1, hc2, hc3, Real.rpow_one]
      have hcan : ((p - 1) / p) ^ ((p - 1) / p) * (p / (p - 1)) ^ ((p - 1) / p) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((p - 1) / p) * (p / (p - 1)) = 1 := by field_simp [hp_pos.ne', hp1_pos.ne']
        rw [h1, Real.one_rpow]
      calc
        ((p - 1) / p) ^ ((p - 1) / p) * partialSups x n ^ (p - 1) *
            ((p / (p - 1)) ^ ((p - 1) / p) * x n)
            = (((p - 1) / p) ^ ((p - 1) / p) * (p / (p - 1)) ^ ((p - 1) / p)) *
              (partialSups x n ^ (p - 1) * x n) := by ring
        _ = partialSups x n ^ (p - 1) * x n := by rw [hcan, one_mul]
    rw [hlhs] at hgm; linarith [hgm]
  have hcomb : ((p - 1) / p ^ 2) * partialSups x n ^ p ≤
      (1 / p) * (p / (p - 1)) ^ (p - 1) * x n ^ p -
        ∑ k ∈ Finset.range n, partialSups x k ^ (p - 1) * (x (k + 1) - x k) := by
    have hdiff : ((p - 1) / p) * partialSups x n ^ p - ((p - 1) / p) ^ 2 * partialSups x n ^ p =
        ((p - 1) / p ^ 2) * partialSups x n ^ p := by field_simp [hp_pos.ne']; ring
    have h1 := hbase n; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ p ^ 2 / (p - 1))
  have hl : p ^ 2 / (p - 1) * ((p - 1) / p ^ 2 * partialSups x n ^ p) = partialSups x n ^ p := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hr : p ^ 2 / (p - 1) * (1 / p * (p / (p - 1)) ^ (p - 1) * x n ^ p) =
      (p / (p - 1)) ^ p * x n ^ p := by
    have hpow : (p / (p - 1)) * (p / (p - 1)) ^ (p - 1) = (p / (p - 1)) ^ p := by
      rw [mul_comm, ← Real.rpow_add_one (by positivity : p / (p - 1) ≠ 0), sub_add_cancel]
    calc
      p ^ 2 / (p - 1) * (1 / p * (p / (p - 1)) ^ (p - 1) * x n ^ p)
          = (p / (p - 1) * (p / (p - 1)) ^ (p - 1)) * x n ^ p := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      _ = (p / (p - 1)) ^ p * x n ^ p := by rw [hpow]
  rw [hl, mul_sub, hr] at hmul; exact hmul

/-- Elementary 1D Taylor inequality for $2 \le p \le 3$:
$|a + b|^p \le |a|^p + p |a|^{p-2} a b + \frac{p(p-1)}{2} |a|^{p-2} b^2 + |b|^p$. -/
private lemma abs_add_rpow_le_of_two_le_le_three {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * |a| ^ (p - 2) * a * b +
      (p * (p - 1) / 2) * |a| ^ (p - 2) * b ^ 2 + |b| ^ p := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_add, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero, zero_mul, zero_add]
    have hnn : 0 ≤ (p * (p - 1) / 2) * (0 : ℝ) ^ (p - 2) * b ^ 2 :=
      mul_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg le_rfl _)) (sq_nonneg b)
    linarith
  have h1d : ∀ t : ℝ, |1 + t| ^ p ≤ 1 + p * t + (p * (p - 1) / 2) * t ^ 2 + |t| ^ p := by
    intro t
    have hr_nn : 0 ≤ p - 2 := by linarith
    have hr_le1 : p - 2 ≤ 1 := by linarith
    have hsubadd : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (p - 2) ≤ 1 + x ^ (p - 2) := fun x hx ↦ by
      simpa using Real.rpow_add_le_add_rpow zero_le_one hx hr_nn hr_le1
    have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := fun x ↦ by
      have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
      have hf : (id * id : ℝ → ℝ) = fun y ↦ y ^ 2 := by ext y; simp [sq]
      rw [hf] at h; simpa only [id_eq, one_mul, mul_one, two_mul] using h
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonneg ht]
      let g : ℝ → ℝ := fun x ↦ 1 + p * x + (p * (p - 1) / 2) * x ^ 2 + x ^ p - (1 + x) ^ p
      let g' : ℝ → ℝ := fun x ↦ p + p * (p - 1) * x + p * x ^ (p - 1) - p * (1 + x) ^ (p - 1)
      have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' x) x := fun x _ ↦ by
        have h1 := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul p)).add
          ((hsq_deriv x).const_mul (p * (p - 1) / 2))
        have h2 := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inr (by linarith))
        have h3 := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := p) (Or.inr (by linarith))).comp x
          ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
        refine ((h1.add h2).sub h3).congr_deriv ?_
        dsimp only [g']; ring
      have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivAt g' (p * (p - 1) * (1 + x ^ (p - 2) - (1 + x) ^ (p - 2))) x := fun x hx ↦ by
        have hxpos : 0 < x := hx
        have h1 := (hasDerivAt_const x p).add ((hasDerivAt_id x).const_mul (p * (p - 1)))
        have h2 := (Real.hasDerivAt_rpow_const (x := x) (p := p - 1)
          (Or.inl hxpos.ne')).const_mul p
        have h3 := ((Real.hasDerivAt_rpow_const (x := 1 + x) (p := p - 1)
          (Or.inl (by linarith))).comp x
          ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).const_mul p
        refine ((h1.add h2).sub h3).congr_deriv ?_
        have hsub : p - 1 - 1 = p - 2 := by ring
        rw [hsub]; ring
      have hg'_cont : ContinuousOn g' (Set.Ici 0) :=
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))).sub
          (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by linarith))))
      have hg'_mono : MonotoneOn g' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hg'_cont
          (fun x hx ↦ (hg'_deriv x (by simpa using hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hxpos : 0 < x := by simpa using hx
            rw [(hg'_deriv x hxpos).deriv]
            have hle := hsubadd x hxpos.le
            have hfac : 0 ≤ p * (p - 1) := by nlinarith
            nlinarith)
      have hg'_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g' x := fun x hx ↦ by
        have h0 : g' 0 = 0 := by
          dsimp only [g']; rw [Real.zero_rpow (by linarith), add_zero, Real.one_rpow]; ring
        rw [← h0]; exact hg'_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
      have hg_mono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x (by
            have hpos : 0 < x := by simpa using hx
            exact hpos.le)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' : 0 ≤ x := (show (0 : ℝ) < x by simpa using hx).le
            rw [(hg_deriv x hx').deriv]; exact hg'_nn x hx')
      have h0 : g 0 = 0 := by
        dsimp only [g]; rw [Real.zero_rpow hp_pos.ne', add_zero, add_zero, Real.one_rpow]; ring
      have hge := hg_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      dsimp only [g] at h0 hge; linarith
    · set s : ℝ := -t
      have hs : 0 < s := by linarith
      have ht_eq : t = -s := by ring
      rw [ht_eq, abs_neg, abs_of_pos hs]
      by_cases hs1 : s ≤ 1
      · rw [show 1 + -s = 1 - s by ring, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
        let h0 : ℝ → ℝ := fun x ↦ 1 - p * x + (p * (p - 1) / 2) * x ^ 2 - (1 - x) ^ p
        let h0' : ℝ → ℝ := fun x ↦ -p + p * (p - 1) * x + p * (1 - x) ^ (p - 1)
        have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h0 (h0' x) x := fun x _ ↦ by
          have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul p)).add
            ((hsq_deriv x).const_mul (p * (p - 1) / 2))
          have h2 := (Real.hasDerivAt_rpow_const (x := 1 - x) (p := p) (Or.inr (by linarith))).comp
            x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
          refine (h1.sub h2).congr_deriv ?_; dsimp only [h0']; ring
        have hh'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            HasDerivAt h0' (p * (p - 1) * (1 - (1 - x) ^ (p - 2))) x := fun x hx ↦ by
          have h1 := (hasDerivAt_const x (-p)).add ((hasDerivAt_id x).const_mul (p * (p - 1)))
          have h2 := ((Real.hasDerivAt_rpow_const (x := 1 - x) (p := p - 1)
            (Or.inl (by linarith [hx.2]))).comp x
            ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).const_mul p
          refine (h1.add h2).congr_deriv ?_
          have hsub : p - 1 - 1 = p - 2 := by ring
          rw [hsub]; ring
        have hh'_cont : ContinuousOn h0' (Set.Icc 0 1) :=
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ ↦ Or.inr (by linarith)))
        have hh'_mono : MonotoneOn h0' (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hh'_cont
            (fun x hx ↦ (hh'_deriv x
              (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
              rw [(hh'_deriv x hx').deriv]
              have hle1 : (1 - x) ^ (p - 2) ≤ 1 :=
                Real.rpow_le_one (by linarith [hx'.2]) (by linarith [hx'.1]) hr_nn
              have hfac : 0 ≤ p * (p - 1) := by nlinarith
              nlinarith)
        have hh'_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h0' x := fun x hx ↦ by
          have hz : h0' 0 = 0 := by dsimp only [h0']; simp
          rw [← hz]; exact hh'_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
        have hh_mono : MonotoneOn h0 (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hh_deriv x (Set.Ioo_subset_Icc_self (by
              simpa [interior_Icc] using hx))).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              have hx' : x ∈ Set.Icc (0 : ℝ) 1 :=
                Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hx)
              rw [(hh_deriv x hx').deriv]; exact hh'_nn x hx')
        have hz : h0 0 = 0 := by dsimp only [h0]; simp
        have hge := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.le, hs1⟩ hs.le
        dsimp only [h0] at hz hge
        have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs.le p
        nlinarith
      · have hs1' : 1 ≤ s := le_of_not_ge hs1
        rw [show 1 + -s = -(s - 1) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s - 1)]
        let χ : ℝ → ℝ := fun x ↦ 1 - p * x + (p * (p - 1) / 2) * x ^ 2 + x ^ p - (x - 1) ^ p
        let χ' : ℝ → ℝ := fun x ↦ -p + p * (p - 1) * x + p * x ^ (p - 1) - p * (x - 1) ^ (p - 1)
        have hχ_deriv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt χ (χ' x) x := fun x _ ↦ by
          have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul p)).add
            ((hsq_deriv x).const_mul (p * (p - 1) / 2))
          have h2 := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inr (by linarith))
          have h3 := (Real.hasDerivAt_rpow_const (x := x - 1) (p := p) (Or.inr (by linarith))).comp
            x ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ)))
          refine ((h1.add h2).sub h3).congr_deriv ?_; dsimp only [χ']; ring
        have hχ_mono : MonotoneOn χ (Set.Ici 1) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 1)
            (fun x hx ↦ (hχ_deriv x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hχ_deriv x
              (show (1 : ℝ) < x by simpa using hx).le).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              have hx1 : 1 ≤ x := (show (1 : ℝ) < x by simpa using hx).le
              rw [(hχ_deriv x hx1).deriv]; dsimp only [χ']
              have hpow : (x - 1) ^ (p - 1) ≤ x ^ (p - 1) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              have hpx : p ≤ p * x := by nlinarith
              have h1 : p ≤ p * (p - 1) * x := by nlinarith
              nlinarith)
        have hχ1 : 0 ≤ χ 1 := by
          dsimp only [χ]; rw [Real.one_rpow, sub_self, Real.zero_rpow hp_pos.ne']; nlinarith
        have hge := hχ_mono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) hs1' hs1'
        dsimp only [χ] at hχ1 hge; nlinarith
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have ht := h1d (b / a)
  have hmul := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg ha_pos.le p)
  have hlhs : |a| ^ p * |1 + b / a| ^ p = |a + b| ^ p := by
    rw [← Real.mul_rpow ha_pos.le (abs_nonneg _), ← abs_mul, mul_add, mul_one,
      mul_div_cancel₀ _ ha]
  have hpow : |a| ^ (p - 2) * a ^ 2 = |a| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast |a| 2, ← Real.rpow_add ha_pos]; congr 1; ring
  have hterm1 : |a| ^ p * (p * (b / a)) = p * |a| ^ (p - 2) * a * b := by
    rw [← hpow]; field_simp [ha]
  have hterm2 : |a| ^ p * ((p * (p - 1) / 2) * (b / a) ^ 2) =
      (p * (p - 1) / 2) * |a| ^ (p - 2) * b ^ 2 := by
    rw [← hpow]; field_simp [ha]
  have hterm3 : |a| ^ p * |b / a| ^ p = |b| ^ p := by
    rw [← Real.mul_rpow ha_pos.le (abs_nonneg _), ← abs_mul, mul_div_cancel₀ _ ha]
  rw [hlhs, mul_add, mul_add, mul_add, mul_one, hterm1, hterm2, hterm3] at hmul
  exact hmul

/-- Rosenthal moment bound for sums of independent mean-zero random variables in $L^p$
($2 \le p \le 3$): $\mathbb{E}[|\sum_{j < m} X_j|^p] \le 4 m^{p/2} \sigma^p$. -/
private lemma integral_abs_sum_rpow_le [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    {X : Fin m → Ω → ℝ} (hind : iIndepFun X P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = 0) (hLp : ∀ j, MemLp (X j) (ENNReal.ofReal p) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hmom : ∀ j, ∫ ω, |X j ω| ^ p ∂P ≤ σ ^ p) :
    ∫ ω, |∑ j : Fin m, X j ω| ^ p ∂P ≤ 4 * ((m : ℝ) ^ (p / 2) * σ ^ p) := by
  have hp_pos : 0 < p := by linarith
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp2
  have hL2 : ∀ j, MemLp (X j) 2 P := fun j ↦ (hLp j).mono_exponent h2_le_p
  have hvar : ∀ j, ∫ ω, (X j ω) ^ 2 ∂P ≤ σ ^ 2 := fun j ↦ by
    have h1 := integral_rpow_le_rpow_integral zero_lt_two hp2 (hLp j)
    have hsq : ∀ ω, |X j ω| ^ (2 : ℝ) = (X j ω) ^ 2 := fun ω ↦ by rw [Real.rpow_two, sq_abs]
    simp_rw [hsq] at h1
    have h2 : (∫ ω, |X j ω| ^ p ∂P) ^ ((2 : ℝ) / p) ≤ (σ ^ p) ^ ((2 : ℝ) / p) :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p) (hmom j)
        (by positivity)
    have h3 : (σ ^ p) ^ ((2 : ℝ) / p) = σ ^ 2 := by
      rw [← Real.rpow_mul hσ, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
    exact h1.trans (h2.trans_eq h3)
  suffices hrec : ∀ k : ℕ, k ≤ m →
      let F := (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 < k)
      ∫ ω, |∑ j ∈ F, X j ω| ^ p ∂P ≤
        ((k : ℝ) + (p * (p - 1) / 2) * (k : ℝ) * (k : ℝ) ^ ((p - 2) / 2)) * σ ^ p by
    have hfull := hrec m le_rfl
    have hF_eq : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by
      ext j; simp
    rw [hF_eq] at hfull
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmp : (m : ℝ) ≤ (m : ℝ) ^ (p / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : (1 : ℝ) ≤ p / 2)
    have hmp2 : (m : ℝ) * (m : ℝ) ^ ((p - 2) / 2) = (m : ℝ) ^ (p / 2) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [← Real.rpow_one_add' hm_pos.le (by linarith)]; congr 1; ring
    have hcoef : (m : ℝ) + (p * (p - 1) / 2) * (m : ℝ) * (m : ℝ) ^ ((p - 2) / 2) ≤
        4 * (m : ℝ) ^ (p / 2) := by
      rw [mul_assoc, hmp2]
      have hpp : p * (p - 1) / 2 ≤ 3 := by nlinarith
      have hmnn : 0 ≤ (m : ℝ) ^ (p / 2) := Real.rpow_nonneg (Nat.cast_nonneg m) _
      nlinarith [hmnn]
    exact hfull.trans ((mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hσ p)).trans_eq
      (by ring))
  intro k hk
  induction k with
  | zero => simp [Real.zero_rpow hp_pos.ne']
  | succ k ih =>
    have hk_lt : k < m := by omega
    let F : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
    let F' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1
    let idx : Fin m := ⟨k, hk_lt⟩
    have hnot : idx ∉ F := by simp [F, idx]
    have hF' : F' = insert idx F := by
      ext j; simp only [F', F, idx, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ F, X j ω
    let U : Ω → ℝ := X idx
    have hS_Lp : MemLp S (ENNReal.ofReal p) P := memLp_finsetSum F fun j _ ↦ hLp j
    have hU_Lp : MemLp U (ENNReal.ofReal p) P := hLp idx
    have hS_L2 : MemLp S 2 P := hS_Lp.mono_exponent h2_le_p
    have hU_L2 : MemLp U 2 P := hU_Lp.mono_exponent h2_le_p
    have hSU_Lp : MemLp (fun ω ↦ S ω + U ω) (ENNReal.ofReal p) P := hS_Lp.add hU_Lp
    have hind_SU : IndepFun S U P := by
      have hdisj : Disjoint F {idx} := Finset.disjoint_singleton_right.mpr hnot
      have hAB := hind.indepFun_finset₀ F {idx} hdisj
        (fun j ↦ (hLp j).aestronglyMeasurable.aemeasurable)
      let φ : (F → ℝ) → ℝ := fun z ↦ ∑ j : F, z j
      let ψ : (({idx} : Finset (Fin m)) → ℝ) → ℝ := fun z ↦ z ⟨idx, Finset.mem_singleton_self _⟩
      have hφ : Measurable φ := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have hψ : Measurable ψ := measurable_pi_apply _
      have hS_eq : S = φ ∘ fun ω (j : F) ↦ X j.1 ω := by
        ext ω; dsimp only [S, φ, Function.comp_apply]
        exact (Finset.sum_coe_sort F fun j ↦ X j ω).symm
      have hU_eq : U = ψ ∘ fun ω (j : ({idx} : Finset (Fin m))) ↦ X j.1 ω := rfl
      rw [hS_eq, hU_eq]; exact hAB.comp hφ hψ
    have hSp_int : Integrable (fun ω ↦ |S ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hS_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hUp_int : Integrable (fun ω ↦ |U ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hU_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hSUp_int : Integrable (fun ω ↦ |S ω + U ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hSU_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hterm1_int : Integrable (fun ω ↦ |S ω| ^ (p - 2) * S ω * U ω) P := by
      have hmeas1 : AEStronglyMeasurable (fun ω ↦ |S ω| ^ (p - 2) * S ω * U ω) P :=
        (((hS_Lp.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
          hS_Lp.aestronglyMeasurable).mul hU_Lp.aestronglyMeasurable
      refine (hSp_int.add hUp_int).mono' hmeas1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Pi.add_apply]
      have hprod : |S ω| ^ (p - 2) * |S ω| = |S ω| ^ (p - 1) := by
        rcases eq_or_ne (S ω) 0 with hz | hnz
        · rw [hz, abs_zero, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add_one (abs_pos.mpr hnz).ne']; congr 1; ring
      rw [hprod]
      have hw : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
      have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith) hp_pos.le)
        (by positivity) (Real.rpow_nonneg (abs_nonneg (S ω)) p)
        (Real.rpow_nonneg (abs_nonneg (U ω)) p) hw
      have h1 : (|S ω| ^ p) ^ ((p - 1) / p) = |S ω| ^ (p - 1) := by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp [hp_pos.ne']
      have h2 : (|U ω| ^ p) ^ (1 / p) = |U ω| := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      rw [h1, h2] at hgm
      have hle1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      have hle2 : 1 / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      nlinarith [Real.rpow_nonneg (abs_nonneg (S ω)) p, Real.rpow_nonneg (abs_nonneg (U ω)) p]
    have hterm2_int : Integrable (fun ω ↦ |S ω| ^ (p - 2) * (U ω) ^ 2) P := by
      have hmeas2 : AEStronglyMeasurable (fun ω ↦ |S ω| ^ (p - 2) * (U ω) ^ 2) P :=
        ((hS_Lp.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
          (hU_Lp.aestronglyMeasurable.pow 2)
      rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
      · simpa only [sub_self, Real.rpow_zero, one_mul] using hU_L2.integrable_sq
      · refine (hSp_int.add hUp_int).mono' hmeas2 (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (sq_nonneg _)), Pi.add_apply]
        have hw : (p - 2) / p + 2 / p = 1 := by field_simp [hp_pos.ne']; ring
        have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith) hp_pos.le)
          (by positivity) (Real.rpow_nonneg (abs_nonneg (S ω)) p)
          (Real.rpow_nonneg (abs_nonneg (U ω)) p) hw
        have h1 : (|S ω| ^ p) ^ ((p - 2) / p) = |S ω| ^ (p - 2) := by
          rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp [hp_pos.ne']
        have h2 : (|U ω| ^ p) ^ ((2 : ℝ) / p) = (U ω) ^ 2 := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two, sq_abs]
        rw [h1, h2] at hgm
        have hle1 : (p - 2) / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
        have hle2 : 2 / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
        nlinarith [Real.rpow_nonneg (abs_nonneg (S ω)) p, Real.rpow_nonneg (abs_nonneg (U ω)) p]
    have hcross_zero : ∫ ω, |S ω| ^ (p - 2) * S ω * U ω ∂P = 0 := by
      have hind1 : IndepFun (fun ω ↦ |S ω| ^ (p - 2) * S ω) U P :=
        hind_SU.comp ((continuous_abs.measurable.pow_const (p - 2)).mul measurable_id) measurable_id
      have hm1 : AEStronglyMeasurable (fun ω ↦ |S ω| ^ (p - 2) * S ω) P :=
        ((hS_Lp.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
          hS_Lp.aestronglyMeasurable
      have h := hind1.integral_mul_eq_mul_integral hm1 hU_Lp.aestronglyMeasurable
      have hU0 : ∫ ω, U ω ∂P = 0 := hmean idx
      simpa only [Pi.mul_def, hU0, mul_zero] using h
    have hprod2 : ∫ ω, |S ω| ^ (p - 2) * (U ω) ^ 2 ∂P =
        (∫ ω, |S ω| ^ (p - 2) ∂P) * (∫ ω, (U ω) ^ 2 ∂P) := by
      have hind2 : IndepFun (fun ω ↦ |S ω| ^ (p - 2)) (fun ω ↦ (U ω) ^ 2) P :=
        hind_SU.comp (continuous_abs.measurable.pow_const (p - 2)) (measurable_id.pow_const 2)
      have hm1 : AEStronglyMeasurable (fun ω ↦ |S ω| ^ (p - 2)) P :=
        (hS_Lp.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
      exact hind2.integral_mul_eq_mul_integral hm1 (hU_Lp.aestronglyMeasurable.pow 2)
    have hS2_le : ∫ ω, (S ω) ^ 2 ∂P ≤ (k : ℝ) * σ ^ 2 := by
      let emb : Fin k → Fin m := fun j ↦ ⟨j.1, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h ↦ by
        have hv : (emb a).1 = (emb b).1 := congrArg Fin.val h; exact Fin.ext hv
      have hsum_F : ∀ (g : Fin m → ℝ), ∑ j ∈ F, g j = ∑ j : Fin k, g (emb j) := fun g ↦ by
        refine (Finset.sum_bij (fun (j : Fin k) _ ↦ emb j) ?_ ?_ ?_ ?_).symm
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro a _ b _ h; exact hemb_inj h
        · intro j hj
          have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      have hS_rew : ∀ ω, S ω = ∑ j : Fin k, X (emb j) ω := fun ω ↦ hsum_F fun j ↦ X j ω
      simp_rw [hS_rew]
      rw [integral_sq_sum_eq_sum_integral_sq (hind.precomp hemb_inj)
        (fun j ↦ hmean (emb j)) (fun j ↦ hL2 (emb j))]
      exact (Finset.sum_le_sum fun j _ ↦ hvar (emb j)).trans_eq (by simp)
    have hSp2_le : ∫ ω, |S ω| ^ (p - 2) ∂P ≤ (k : ℝ) ^ ((p - 2) / 2) * σ ^ (p - 2) := by
      rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
      · simp
      · have hS2_ofReal : MemLp S (ENNReal.ofReal 2) P := by
          simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using hS_L2
        have h1 := integral_rpow_le_rpow_integral (sub_pos.mpr hp2_lt) (by linarith : p - 2 ≤ 2)
          hS2_ofReal
        have hsq : ∀ ω, |S ω| ^ (2 : ℝ) = (S ω) ^ 2 := fun ω ↦ by rw [Real.rpow_two, sq_abs]
        simp_rw [hsq] at h1
        have h2 : (∫ ω, (S ω) ^ 2 ∂P) ^ ((p - 2) / 2) ≤ ((k : ℝ) * σ ^ 2) ^ ((p - 2) / 2) :=
          Real.rpow_le_rpow (integral_nonneg fun ω ↦ sq_nonneg _) hS2_le (by positivity)
        have h3 : ((k : ℝ) * σ ^ 2) ^ ((p - 2) / 2) = (k : ℝ) ^ ((p - 2) / 2) * σ ^ (p - 2) := by
          rw [Real.mul_rpow (Nat.cast_nonneg k) (sq_nonneg σ), ← Real.rpow_natCast σ 2,
            ← Real.rpow_mul hσ]
          congr 2; push_cast; ring
        exact h1.trans (h2.trans_eq h3)
    have hstep_sum : ∀ ω, ∑ j ∈ F', X j ω = S ω + U ω := fun ω ↦ by
      rw [hF', Finset.sum_insert hnot]; ring
    change ∫ ω, |∑ j ∈ F', X j ω| ^ p ∂P ≤ _
    simp_rw [hstep_sum]
    have hpt : ∀ ω, |S ω + U ω| ^ p ≤ |S ω| ^ p + p * (|S ω| ^ (p - 2) * S ω * U ω) +
        (p * (p - 1) / 2) * (|S ω| ^ (p - 2) * (U ω) ^ 2) + |U ω| ^ p := fun ω ↦ by
      have h := abs_add_rpow_le_of_two_le_le_three hp2 hp3 (S ω) (U ω); linarith
    have hadd1 : Integrable (fun ω ↦ |S ω| ^ p + p * (|S ω| ^ (p - 2) * S ω * U ω)) P :=
      hSp_int.add (hterm1_int.const_mul p)
    have hadd2 : Integrable (fun ω ↦ |S ω| ^ p + p * (|S ω| ^ (p - 2) * S ω * U ω) +
        (p * (p - 1) / 2) * (|S ω| ^ (p - 2) * (U ω) ^ 2)) P :=
      hadd1.add (hterm2_int.const_mul (p * (p - 1) / 2))
    have hmono := integral_mono hSUp_int (hadd2.add hUp_int) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hadd2 hUp_int, integral_add hadd1 (hterm2_int.const_mul _),
      integral_add hSp_int (hterm1_int.const_mul p),
      integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero, hprod2] at hmono
    have hih := ih (by omega); dsimp only at hih
    have hprod_le : (∫ ω, |S ω| ^ (p - 2) ∂P) * (∫ ω, (U ω) ^ 2 ∂P) ≤
        (k : ℝ) ^ ((p - 2) / 2) * σ ^ p := by
      have h1 := mul_le_mul hSp2_le (hvar idx) (integral_nonneg fun ω ↦ sq_nonneg _) (by positivity)
      have hσ_mul : σ ^ (p - 2) * σ ^ (2 : ℕ) = σ ^ p := by
        rcases eq_or_lt_of_le hσ with rfl | hσp
        · rw [zero_pow two_ne_zero, mul_zero, Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσp]; congr 1; push_cast; ring
      calc
        (∫ ω, |S ω| ^ (p - 2) ∂P) * (∫ ω, (U ω) ^ 2 ∂P)
            ≤ (k : ℝ) ^ ((p - 2) / 2) * σ ^ (p - 2) * σ ^ 2 := h1
        _ = (k : ℝ) ^ ((p - 2) / 2) * (σ ^ (p - 2) * σ ^ 2) := by ring
        _ = (k : ℝ) ^ ((p - 2) / 2) * σ ^ p := by rw [hσ_mul]
    have hk_mono : (k : ℝ) ^ ((p - 2) / 2) ≤ ((k + 1 : ℕ) : ℝ) ^ ((p - 2) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) (by linarith)
    have hU_le : ∫ ω, |U ω| ^ p ∂P ≤ σ ^ p := hmom idx
    have hfac_nn : 0 ≤ p * (p - 1) / 2 := by nlinarith
    have hσp_nn : 0 ≤ σ ^ p := Real.rpow_nonneg hσ p
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    rw [hcast] at hk_mono ⊢
    calc
      ∫ ω, |S ω + U ω| ^ p ∂P
          ≤ ∫ ω, |S ω| ^ p ∂P + (p * (p - 1) / 2) * ((∫ ω, |S ω| ^ (p - 2) ∂P) *
              ∫ ω, (U ω) ^ 2 ∂P) + ∫ ω, |U ω| ^ p ∂P := hmono
      _ ≤ ((k : ℝ) + (p * (p - 1) / 2) * (k : ℝ) * (k : ℝ) ^ ((p - 2) / 2)) * σ ^ p +
            (p * (p - 1) / 2) * ((k : ℝ) ^ ((p - 2) / 2) * σ ^ p) + σ ^ p := by gcongr
      _ = ((k : ℝ) + 1 + (p * (p - 1) / 2) * ((k : ℝ) + 1) * (k : ℝ) ^ ((p - 2) / 2)) * σ ^ p := by
          ring
      _ ≤ ((k : ℝ) + 1 + (p * (p - 1) / 2) * ((k : ℝ) + 1) *
            ((k : ℝ) + 1) ^ ((p - 2) / 2)) * σ ^ p := by gcongr

/-- Doob's $L^p$ maximal inequality ($p > 1$) for positive parts of partial sums of independent
mean-zero random variables in $L^p$:
$\mathbb{E}\bigl[(\max_{r < m} (S_r)_+)^p\bigr] \le \bigl(\frac{p}{p-1}\bigr)^p
\mathbb{E}[|\sum_{j < m} X_j|^p]$. -/
private lemma integral_rpow_max_zero_partialSum_le_terminal [IsProbabilityMeasure P] {m : ℕ}
    (hm : 0 < m) {p : ℝ} (hp1 : 1 < p) {X : Fin m → Ω → ℝ} (hind : iIndepFun X P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = 0) (hLp : ∀ j, MemLp (X j) (ENNReal.ofReal p) P) :
    ∫ ω, (max (0 : ℝ) ((Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun r ↦ ∑ j ∈ Finset.Iic r, X j ω)) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, |∑ j : Fin m, X j ω| ^ p ∂P := by
  have hp_pos : 0 < p := by linarith
  let S : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.1 ≤ k), X j ω
  let Y : ℕ → Ω → ℝ := fun k ω ↦ max (S k ω) 0
  have hS_Lp : ∀ k, MemLp (S k) (ENNReal.ofReal p) P := fun k ↦ memLp_finsetSum _ fun j _ ↦ hLp j
  have hY_Lp : ∀ k, MemLp (Y k) (ENNReal.ofReal p) P := fun k ↦ (hS_Lp k).sup (memLp_const (0 : ℝ))
  have hM_Lp : ∀ k, MemLp (partialSups Y k) (ENNReal.ofReal p) P := fun k ↦ by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g (ENNReal.ofReal p) P)
      (fun _ hf _ hg ↦ hf.sup hg) (fun j _ ↦ hY_Lp j)
  have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦ le_max_right _ _
  have hM_nn : ∀ k ω, 0 ≤ partialSups Y k ω := fun k ω ↦ (hY_nn k ω).trans (le_partialSups Y k ω)
  have hrpow_int : ∀ {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → MemLp f (ENNReal.ofReal p) P →
      Integrable (fun ω ↦ (f ω) ^ p) P := fun {f} hnn hf ↦ by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le, abs_of_nonneg (hnn _)] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hS_step : ∀ (k : ℕ) (hk : k + 1 < m) (ω : Ω),
      S (k + 1) ω = S k ω + X ⟨k + 1, hk⟩ ω := fun k hk ω ↦ by
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter fun j : Fin m ↦ j.1 ≤ k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k + 1, hk⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k) := by simp
    simp only [S, hsub, Finset.sum_insert hnot]; ring
  have hyoung_int : ∀ {f g : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → MemLp f (ENNReal.ofReal p) P →
      MemLp g (ENNReal.ofReal p) P → Integrable (fun ω ↦ (f ω) ^ (p - 1) * g ω) P :=
    fun {f g} hf_nn hf hg ↦ by
      have hmeas : AEStronglyMeasurable (fun ω ↦ (f ω) ^ (p - 1) * g ω) P :=
        (hf.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable
      have hgp_int : Integrable (fun ω ↦ |g ω| ^ p) P := by
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
          hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      refine ((hrpow_int hf_nn hf).add hgp_int).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hf_nn ω) _), Pi.add_apply]
      have hw : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
      have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith) hp_pos.le)
        (by positivity) (Real.rpow_nonneg (hf_nn ω) p) (Real.rpow_nonneg (abs_nonneg (g ω)) p) hw
      have h1 : ((f ω) ^ p) ^ ((p - 1) / p) = (f ω) ^ (p - 1) := by
        rw [← Real.rpow_mul (hf_nn ω)]; congr 1; field_simp [hp_pos.ne']
      have h2 : (|g ω| ^ p) ^ (1 / p) = |g ω| := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      rw [h1, h2] at hgm
      have hle1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      have hle2 : 1 / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      nlinarith [Real.rpow_nonneg (hf_nn ω) p, Real.rpow_nonneg (abs_nonneg (g ω)) p]
  have hgain_int : ∀ k < m - 1,
      Integrable (fun ω ↦ partialSups Y k ω ^ (p - 1) * (Y (k + 1) ω - Y k ω)) P := fun k _ ↦
    hyoung_int (hM_nn k) (hM_Lp k) ((hY_Lp (k + 1)).sub (hY_Lp k))
  have hgain_nonneg : ∀ k < m - 1,
      0 ≤ ∫ ω, partialSups Y k ω ^ (p - 1) * (Y (k + 1) ω - Y k ω) ∂P := fun k hk ↦ by
    have hk1 : k + 1 < m := by omega
    let g : Ω → ℝ := fun ω ↦ partialSups Y k ω ^ (p - 1) * (if 0 ≤ S k ω then (1 : ℝ) else 0)
    have hle_pt : ∀ ω, g ω * X ⟨k + 1, hk1⟩ ω ≤
        partialSups Y k ω ^ (p - 1) * (Y (k + 1) ω - Y k ω) := fun ω ↦ by
      dsimp only [g, Y]; rw [hS_step k hk1 ω, mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_zero_add_sub_ge (S k ω) (X ⟨k + 1, hk1⟩ ω))
        (Real.rpow_nonneg (hM_nn k ω) _)
    let A : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 ≤ k
    let B : Finset (Fin m) := {⟨k + 1, hk1⟩}
    have hdisj : Disjoint A B := by rw [Finset.disjoint_singleton_right]; simp [A]
    have hind_AB := hind.indepFun_finset₀ A B hdisj
      (fun j ↦ (hLp j).aestronglyMeasurable.aemeasurable)
    let φ : (A → ℝ) → ℝ := fun z ↦
      ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun r ↦
        max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0) ^ (p - 1) *
      (if 0 ≤ ∑ j : A, z j then (1 : ℝ) else 0)
    let ψ : (B → ℝ) → ℝ := fun z ↦ z ⟨⟨k + 1, hk1⟩, Finset.mem_singleton_self _⟩
    have hφ_meas : Measurable φ := by
      have hsum_meas : ∀ r : ℕ, Measurable (fun z : A → ℝ ↦
          ∑ j : A, if j.1.1 ≤ r then z j else 0) := fun r ↦
        Finset.measurable_sum _ fun j _ ↦ by
          by_cases hjr : j.1.1 ≤ r
          · simp only [hjr, ↓reduceIte]; exact measurable_pi_apply j
          · simp only [hjr, ↓reduceIte]; exact measurable_const
      have hsup_meas : Measurable (fun z : A → ℝ ↦
          (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun r ↦
            max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0) := by
        have hstep : Measurable ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
            fun r (z : A → ℝ) ↦ max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0) :=
          Finset.sup'_induction _ _ (p := fun f : (A → ℝ) → ℝ ↦ Measurable f)
            (fun _ hf _ hg ↦ hf.sup hg) (fun r _ ↦ (hsum_meas r).sup measurable_const)
        have heq : (fun z : A → ℝ ↦ (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ fun r ↦
            max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0) =
            (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
              fun r (z : A → ℝ) ↦ max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0 := by
          ext z; exact (Finset.sup'_apply (H := ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
            (f := fun r (z : A → ℝ) ↦ max (∑ j : A, if j.1.1 ≤ r then z j else 0) 0) z).symm
        exact heq ▸ hstep
      have htot_meas : Measurable (fun z : A → ℝ ↦ ∑ j : A, z j) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      exact (hsup_meas.pow_const (p - 1)).mul
        (Measurable.ite (measurableSet_le measurable_const htot_meas)
          measurable_const measurable_const)
    have hψ_meas : Measurable ψ := measurable_pi_apply _
    have hg_eq : g = φ ∘ fun ω (j : A) ↦ X j.1 ω := by
      ext ω
      simp only [g, φ, Function.comp_apply, partialSups_apply, Finset.sup'_apply]
      congr 1
      · congr 1
        refine Finset.sup'_congr ⟨k, Finset.mem_Iic.mpr le_rfl⟩ rfl fun r hr ↦ ?_
        have hrk : r ≤ k := Finset.mem_Iic.mp hr
        dsimp only [Y, S]; congr 1
        rw [Finset.sum_coe_sort_eq_attach, ← Finset.sum_filter]
        refine (Finset.sum_bij (fun (j : A) _ ↦ j.1) ?_ ?_ ?_ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro j hj
          have hjr : j.1 ≤ r := (Finset.mem_filter.mp hj).2
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr.trans hrk⟩
          exact ⟨⟨j, hjA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hjr⟩, rfl⟩
        · intro _ _; rfl
      · have hS_eq : S k ω = ∑ j : A, X j.1 ω := (Finset.sum_coe_sort A fun j ↦ X j ω).symm
        rw [hS_eq]
    have hX_eq : X ⟨k + 1, hk1⟩ = ψ ∘ fun ω (j : B) ↦ X j.1 ω := rfl
    have hind_gX : IndepFun g (X ⟨k + 1, hk1⟩) P := by
      rw [hg_eq, hX_eq]; exact hind_AB.comp hφ_meas hψ_meas
    have hg_aesm : AEStronglyMeasurable g P := by
      rw [hg_eq]
      exact (hφ_meas.comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦
          (hLp j.1).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hprod_int : Integrable (fun ω ↦ g ω * X ⟨k + 1, hk1⟩ ω) P := by
      have hdom := hyoung_int (hM_nn k) (hM_Lp k) (hLp ⟨k + 1, hk1⟩).norm
      refine hdom.mono' (hg_aesm.mul (hLp ⟨k + 1, hk1⟩).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hM_nn k ω) _),
        Real.norm_eq_abs]
      have h1 : |if 0 ≤ S k ω then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have hnn1 : 0 ≤ partialSups Y k ω ^ (p - 1) := Real.rpow_nonneg (hM_nn k ω) _
      calc
        partialSups Y k ω ^ (p - 1) * |if 0 ≤ S k ω then (1 : ℝ) else 0| * |X ⟨k + 1, hk1⟩ ω|
            ≤ partialSups Y k ω ^ (p - 1) * 1 * |X ⟨k + 1, hk1⟩ ω| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hnn1) (abs_nonneg _)
        _ = partialSups Y k ω ^ (p - 1) * |X ⟨k + 1, hk1⟩ ω| := by rw [mul_one]
    have hprod_zero : ∫ ω, g ω * X ⟨k + 1, hk1⟩ ω ∂P = 0 := by
      have hmul := hind_gX.integral_mul_eq_mul_integral hg_aesm
        (hLp ⟨k + 1, hk1⟩).aestronglyMeasurable
      simpa only [Pi.mul_def, hmean ⟨k + 1, hk1⟩, mul_zero] using hmul
    rw [← hprod_zero]
    exact integral_mono hprod_int (hgain_int k hk) hle_pt
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (m - 1),
      partialSups Y k ω ^ (p - 1) * (Y (k + 1) ω - Y k ω)) P :=
    integrable_finsetSum _ fun k hk ↦ hgain_int k (Finset.mem_range.mp hk)
  have hsum_nonneg : 0 ≤ ∫ ω, ∑ k ∈ Finset.range (m - 1),
      partialSups Y k ω ^ (p - 1) * (Y (k + 1) ω - Y k ω) ∂P := by
    rw [integral_finsetSum _ fun k hk ↦ hgain_int k (Finset.mem_range.mp hk)]
    exact Finset.sum_nonneg fun k hk ↦ hgain_nonneg k (Finset.mem_range.mp hk)
  have hbound : ∫ ω, (partialSups Y (m - 1) ω) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, (Y (m - 1) ω) ^ p ∂P := by
    have h1 := integral_mono (hrpow_int (hM_nn (m - 1)) (hM_Lp (m - 1)))
      (((hrpow_int (hY_nn (m - 1)) (hY_Lp (m - 1))).const_mul _).sub
        (hsum_int.const_mul (p ^ 2 / (p - 1))))
      (fun ω ↦ by
        simpa only [Pi.partialSups_apply, Pi.sub_apply] using
          rpow_partialSups_le_sub_sum hp1 (fun k ↦ Y k ω) (fun k ↦ hY_nn k ω) (m - 1))
    simp only [Pi.sub_apply] at h1
    rw [integral_sub ((hrpow_int (hY_nn (m - 1)) (hY_Lp (m - 1))).const_mul _)
        (hsum_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have hc_nn : 0 ≤ p ^ 2 / (p - 1) := by positivity
    nlinarith
  have hY_le_S : ∫ ω, (Y (m - 1) ω) ^ p ∂P ≤ ∫ ω, |S (m - 1) ω| ^ p ∂P := by
    have hS_int : Integrable (fun ω ↦ |S (m - 1) ω| ^ p) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        (hS_Lp (m - 1)).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top
    refine integral_mono (hrpow_int (hY_nn (m - 1)) (hY_Lp (m - 1))) hS_int fun ω ↦ ?_
    exact Real.rpow_le_rpow (hY_nn (m - 1) ω)
      (max_le (le_abs_self _) (abs_nonneg _)) hp_pos.le
  have hS_full : ∀ ω, S (m - 1) ω = ∑ j : Fin m, X j ω := fun ω ↦ by
    dsimp only [S]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hM_eq : ∀ ω, max (0 : ℝ) ((Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun r ↦ ∑ j ∈ Finset.Iic r, X j ω) = partialSups Y (m - 1) ω := fun ω ↦ by
    rw [partialSups_apply, Finset.sup'_apply]
    apply le_antisymm
    · refine max_le ?_ ?_
      · exact (le_max_right (S 0 ω) 0).trans
          (Finset.le_sup' (f := fun k ↦ Y k ω) (Finset.mem_Iic.mpr (Nat.zero_le _)))
      · refine Finset.sup'_le _ _ fun r _ ↦ ?_
        have hsum_eq : ∑ j ∈ Finset.Iic r, X j ω = S r.1 ω := by
          dsimp only [S]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hsum_eq]
        exact (le_max_left (S r.1 ω) 0).trans
          (Finset.le_sup' (f := fun k ↦ Y k ω) (Finset.mem_Iic.mpr (by omega)))
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hk_lt : k < m := by have := Finset.mem_Iic.mp hk; omega
      dsimp only [Y]; refine max_le ?_ (le_max_left 0 _)
      have hsum_eq : S k ω = ∑ j ∈ Finset.Iic (⟨k, hk_lt⟩ : Fin m), X j ω := by
        dsimp only [S]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]; rfl
      rw [hsum_eq]
      exact (Finset.le_sup' (f := fun r : Fin m ↦ ∑ j ∈ Finset.Iic r, X j ω)
        (Finset.mem_univ ⟨k, hk_lt⟩)).trans (le_max_right 0 _)
  calc
    ∫ ω, (max (0 : ℝ) ((Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun r ↦ ∑ j ∈ Finset.Iic r, X j ω)) ^ p ∂P
        = ∫ ω, (partialSups Y (m - 1) ω) ^ p ∂P := by simp_rw [hM_eq]
    _ ≤ (p / (p - 1)) ^ p * ∫ ω, (Y (m - 1) ω) ^ p ∂P := hbound
    _ ≤ (p / (p - 1)) ^ p * ∫ ω, |S (m - 1) ω| ^ p ∂P :=
      mul_le_mul_of_nonneg_left hY_le_S (by positivity)
    _ = (p / (p - 1)) ^ p * ∫ ω, |∑ j : Fin m, X j ω| ^ p ∂P := by simp_rw [hS_full]

end PartialSumMaximal

/-! ### Running Block-Average Maximal Inequalities ($L^2$ and $1 \le p < 3$) -/

section BlockAvgMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_inv_rpow_two_pow_le {c : ℝ} (hc : 0 < c) {a N : ℕ} :
    ∑ r ∈ (Finset.range N).filter (fun r ↦ a ≤ r), ((2 : ℝ) ^ r) ^ (-c) ≤
      (1 - (2 : ℝ) ^ (-c))⁻¹ * ((2 : ℝ) ^ a) ^ (-c) := by
  let q : ℝ := (2 : ℝ) ^ (-c)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two (-c)
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hpow_eq : ∀ r : ℕ, ((2 : ℝ) ^ r) ^ (-c) = q ^ r := fun r ↦ by
    dsimp only [q]
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simp_rw [hpow_eq]
  have hsub : ∀ t : ℕ, ∑ j ∈ Finset.range t, q ^ (a + j) ≤ (1 - q)⁻¹ * q ^ a := by
    intro t
    have hgeom : (1 - q) * ∑ j ∈ Finset.range t, q ^ (a + j) = q ^ a * (1 - q ^ t) := by
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_add, pow_succ]; ring
    have hle1 : (1 - q) * ∑ j ∈ Finset.range t, q ^ (a + j) ≤ q ^ a := by
      rw [hgeom]
      nlinarith [pow_nonneg hq_pos.le t, pow_nonneg hq_pos.le a]
    calc
      ∑ j ∈ Finset.range t, q ^ (a + j)
          = (1 - q)⁻¹ * ((1 - q) * ∑ j ∈ Finset.range t, q ^ (a + j)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1q.ne', one_mul]
      _ ≤ (1 - q)⁻¹ * q ^ a := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1q.le)
  have hreindex : ∑ r ∈ (Finset.range N).filter (fun r ↦ a ≤ r), q ^ r =
      ∑ j ∈ Finset.range (N - a), q ^ (a + j) := by
    refine Finset.sum_bij (fun r _ ↦ r - a) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨a + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right a j⟩,
        by omega⟩
    · intro r hr; simp only [Finset.mem_filter] at hr; congr 1; omega
  rw [hreindex]; exact hsub (N - a)

/-- Unified dyadic-shell block-average maximal bound for any exponent $p \ge 2$ given a partial-sum
bound $C \cdot L^{p/2} \sigma^p$ on every reversed prefix of length $L$. -/
private lemma integral_rpow_max_zero_sup_blockAvg_of_partialSum [IsProbabilityMeasure P] {n : ℕ}
    {p : ℝ} (hp2 : 2 ≤ p) {δ : Fin n → Ω → ℝ}
    (hLp : ∀ i, MemLp (δ i) (ENNReal.ofReal p) P) {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    {k v : Fin n} (hkv : k ≤ v)
    (hpart : ∀ (L : ℕ) (hL : 0 < L) (_hLv : L ≤ (v : ℕ) + 1),
      ∫ ω, (max (0 : ℝ) ((Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun t ↦ ∑ j ∈ Finset.Iic t, δ ⟨(v : ℕ) - j.1, by omega⟩ ω)) ^ p ∂P ≤
        C * ((L : ℝ) ^ (p / 2) * σ ^ p)) :
    ∫ ω, (max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      fun u ↦ blockAvg (fun i ↦ δ i ω) u v)) ^ p ∂P ≤
      (2 * C * (2 : ℝ) ^ p) * σ ^ p / ((((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ^ (p / 2)) := by
  have hp_pos : 0 < p := by linarith
  set m₀ : ℕ := (v : ℕ) - (k : ℕ) + 1
  set M : ℕ := (v : ℕ) + 1
  have hm₀_pos : 0 < m₀ := Nat.succ_pos _
  have _hm₀_le_M : m₀ ≤ M := by omega
  set r₀ : ℕ := Nat.log 2 m₀
  have hm₀_lt : m₀ < 2 ^ (r₀ + 1) := Nat.lt_pow_succ_log_self one_lt_two m₀
  set R : ℕ := Nat.log 2 M + 1
  let shellLen (r : ℕ) : ℕ := min M (2 ^ (r + 1))
  have hshell_pos : ∀ r, 0 < shellLen r := fun r ↦ lt_min (Nat.succ_pos _) (by positivity)
  let shellMax (r : ℕ) (ω : Ω) : ℝ :=
    max (0 : ℝ) ((Finset.univ : Finset (Fin (shellLen r))).sup'
      ⟨⟨0, hshell_pos r⟩, Finset.mem_univ _⟩
      fun t ↦ ∑ j ∈ Finset.Iic t, δ ⟨(v : ℕ) - j.1, by
        have _h1 : j.1 < shellLen r := j.2
        have _h2 : shellLen r ≤ M := min_le_left _ _
        omega⟩ ω)
  have hshell_Lp : ∀ r, MemLp (shellMax r) (ENNReal.ofReal p) P := fun r ↦
    (memLp_const (0 : ℝ)).sup (memLp_finset_sup' _ _ fun t _ ↦
      memLp_finsetSum _ fun j _ ↦ hLp _)
  have hshell_int : ∀ r, Integrable (fun ω ↦ (shellMax r ω) ^ p) P := fun r ↦ by
    have h := (hshell_Lp r).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    have heq : (fun ω ↦ ‖shellMax r ω‖ ^ (ENNReal.ofReal p).toReal) =
        fun ω ↦ (shellMax r ω) ^ p := by
      ext ω; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le, abs_of_nonneg (le_max_left 0 _)]
    exact heq ▸ h
  have hshell_bound : ∀ r, ∫ ω, (shellMax r ω) ^ p ∂P ≤
      C * (((2 : ℝ) ^ (r + 1)) ^ (p / 2) * σ ^ p) := fun r ↦ by
    have hdoob := hpart (shellLen r) (hshell_pos r) (min_le_left _ _)
    have hlen_le : (shellLen r : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast (min_le_right M (2 ^ (r + 1)))
    have hpow_le : (shellLen r : ℝ) ^ (p / 2) ≤ ((2 : ℝ) ^ (r + 1)) ^ (p / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hlen_le (by positivity)
    exact hdoob.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hσ p)) hC)
  let target (ω : Ω) : ℝ := max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    fun u ↦ blockAvg (fun i ↦ δ i ω) u v)
  have htarget_Lp : MemLp target (ENNReal.ofReal p) P :=
    (memLp_const (0 : ℝ)).sup (memLp_finset_sup' _ _ fun u _ ↦ by
      simp only [blockAvg_apply, div_eq_mul_inv]
      exact (memLp_finsetSum _ fun j _ ↦ hLp j).mul_const _)
  have htarget_int : Integrable (fun ω ↦ (target ω) ^ p) P := by
    have h := htarget_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    have heq : (fun ω ↦ ‖target ω‖ ^ (ENNReal.ofReal p).toReal) = fun ω ↦ (target ω) ^ p := by
      ext ω; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le, abs_of_nonneg (le_max_left 0 _)]
    exact heq ▸ h
  let shells : Finset ℕ := (Finset.range R).filter (fun r ↦ r₀ ≤ r)
  have hpt : ∀ ω, (target ω) ^ p ≤ ∑ r ∈ shells, (shellMax r ω / ((2 : ℝ) ^ r)) ^ p := fun ω ↦ by
    have htarget_nn : 0 ≤ target ω := le_max_left 0 _
    by_cases hzero : target ω = 0
    · rw [hzero, Real.zero_rpow hp_pos.ne']
      exact Finset.sum_nonneg fun r _ ↦
        Real.rpow_nonneg (div_nonneg (le_max_left 0 _) (by positivity)) p
    · have hpos : 0 < target ω := lt_of_le_of_ne htarget_nn (Ne.symm hzero)
      have hsup_eq : target ω = (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
          fun u ↦ blockAvg (fun i ↦ δ i ω) u v := by
        dsimp only [target] at hpos ⊢
        rcases le_total 0 ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
            fun u ↦ blockAvg (fun i ↦ δ i ω) u v) with hle | hge
        · exact max_eq_right hle
        · rw [max_eq_left hge] at hpos; exact absurd hpos (lt_irrefl 0)
      obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        (fun u ↦ blockAvg (fun i ↦ δ i ω) u v)
      have huk : u ≤ k := Finset.mem_Iic.mp hu_mem
      set L : ℕ := (v : ℕ) - (u : ℕ) + 1
      have hL_ge : m₀ ≤ L := by omega
      have hL_le : L ≤ M := by omega
      set r : ℕ := Nat.log 2 L
      have hr_mem : r ∈ shells := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hL_le)),
          Nat.log_mono_right hL_ge⟩
      have h2r_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
      have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two L
      have ht_lt : L - 1 < shellLen r := lt_min (by omega) (by omega)
      have hsum_eq : ∑ j ∈ Finset.Icc u v, δ j ω =
          ∑ j ∈ Finset.Iic (⟨L - 1, ht_lt⟩ : Fin (shellLen r)),
            δ ⟨(v : ℕ) - j.1, by
              have _h1 : j.1 < shellLen r := j.2
              have _h2 : shellLen r ≤ M := min_le_left _ _
              omega⟩ ω := by
        refine (Finset.sum_bij (fun (j : Fin (shellLen r)) _ ↦
          (⟨(v : ℕ) - j.1, by
            have _h1 : j.1 < shellLen r := j.2
            have _h2 : shellLen r ≤ M := min_le_left _ _
            omega⟩ : Fin n)) ?_ ?_ ?_ ?_).symm
        · intro j hj
          have hj_le : j.1 ≤ L - 1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]; omega
        · intro j₁ _ j₂ _ h
          have hv : (v : ℕ) - j₁.1 = (v : ℕ) - j₂.1 := congrArg Fin.val h
          have h1 : j₁.1 < shellLen r := j₁.2
          have h2 : j₂.1 < shellLen r := j₂.2
          have h3 : shellLen r ≤ M := min_le_left _ _
          exact Fin.ext (by omega)
        · intro j hj
          have hju : (u : ℕ) ≤ (j : ℕ) := (Finset.mem_Icc.mp hj).1
          have hjv : (j : ℕ) ≤ (v : ℕ) := (Finset.mem_Icc.mp hj).2
          refine ⟨⟨(v : ℕ) - (j : ℕ), by omega⟩, Finset.mem_Iic.mpr (by
            change (v : ℕ) - (j : ℕ) ≤ L - 1; omega), Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      have hnum_nn : 0 ≤ shellMax r ω := le_max_left 0 _
      have hval_le : target ω ≤ shellMax r ω / ((2 : ℝ) ^ r) := by
        rw [hsup_eq, hu_eq, blockAvg_apply, hsum_eq]
        have hnum_le : ∑ j ∈ Finset.Iic (⟨L - 1, ht_lt⟩ : Fin (shellLen r)),
            δ ⟨(v : ℕ) - j.1, by
              have _h1 : j.1 < shellLen r := j.2
              have _h2 : shellLen r ≤ M := min_le_left _ _
              omega⟩ ω ≤ shellMax r ω :=
          (Finset.le_sup' (f := fun t : Fin (shellLen r) ↦
            ∑ j ∈ Finset.Iic t, δ ⟨(v : ℕ) - j.1, by
              have _h1 : j.1 < shellLen r := j.2
              have _h2 : shellLen r ≤ M := min_le_left _ _
              omega⟩ ω) (Finset.mem_univ ⟨L - 1, ht_lt⟩)).trans (le_max_right 0 _)
        have hden_ge : ((2 : ℝ) ^ r) ≤ (L : ℝ) := by exact_mod_cast h2r_le
        calc
          (∑ j ∈ Finset.Iic (⟨L - 1, ht_lt⟩ : Fin (shellLen r)),
              δ ⟨(v : ℕ) - j.1, by
                have _h1 : j.1 < shellLen r := j.2
                have _h2 : shellLen r ≤ M := min_le_left _ _
                omega⟩ ω) / (L : ℝ)
              ≤ shellMax r ω / (L : ℝ) := div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ shellMax r ω / ((2 : ℝ) ^ r) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
      have hpow_le : (target ω) ^ p ≤ (shellMax r ω / ((2 : ℝ) ^ r)) ^ p :=
        Real.rpow_le_rpow htarget_nn hval_le hp_pos.le
      exact hpow_le.trans (Finset.single_le_sum (f := fun r ↦ (shellMax r ω / ((2 : ℝ) ^ r)) ^ p)
        (fun s _ ↦ Real.rpow_nonneg (div_nonneg (le_max_left 0 _) (by positivity)) p) hr_mem)
  have hrhs_int : ∀ r ∈ shells, Integrable (fun ω ↦ (shellMax r ω / ((2 : ℝ) ^ r)) ^ p) P :=
    fun r _ ↦ by
      have heq : (fun ω ↦ (shellMax r ω / ((2 : ℝ) ^ r)) ^ p) =
          fun ω ↦ (((2 : ℝ) ^ r) ^ p)⁻¹ * (shellMax r ω) ^ p := by
        ext ω; rw [Real.div_rpow (le_max_left 0 _) (by positivity), div_eq_mul_inv, mul_comm]
      rw [heq]; exact (hshell_int r).const_mul _
  have hint_le := integral_mono htarget_int (integrable_finsetSum shells hrhs_int) hpt
  rw [integral_finsetSum shells hrhs_int] at hint_le
  have hsum_shells : ∑ r ∈ shells, ∫ ω, (shellMax r ω / ((2 : ℝ) ^ r)) ^ p ∂P ≤
      C * (2 : ℝ) ^ (p / 2) * σ ^ p * ∑ r ∈ shells, ((2 : ℝ) ^ r) ^ (-(p / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have heq : (fun ω ↦ (shellMax r ω / ((2 : ℝ) ^ r)) ^ p) =
        fun ω ↦ (((2 : ℝ) ^ r) ^ p)⁻¹ * (shellMax r ω) ^ p := by
      ext ω; rw [Real.div_rpow (le_max_left 0 _) (by positivity), div_eq_mul_inv, mul_comm]
    rw [heq, integral_const_mul]
    have hpow_simp : (((2 : ℝ) ^ r) ^ p)⁻¹ * ((2 : ℝ) ^ (r + 1)) ^ (p / 2) =
        (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ r) ^ (-(p / 2)) := by
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [pow_succ, Real.mul_rpow h2r_pos.le zero_le_two, ← Real.rpow_neg h2r_pos.le]
      have hsub : ((2 : ℝ) ^ r) ^ (-p) * ((2 : ℝ) ^ r) ^ (p / 2) =
          ((2 : ℝ) ^ r) ^ (-(p / 2)) := by rw [← Real.rpow_add h2r_pos]; congr 1; ring
      calc
        ((2 : ℝ) ^ r) ^ (-p) * (((2 : ℝ) ^ r) ^ (p / 2) * (2 : ℝ) ^ (p / 2))
            = ((2 : ℝ) ^ r) ^ (-p) * ((2 : ℝ) ^ r) ^ (p / 2) * (2 : ℝ) ^ (p / 2) := by ring
        _ = ((2 : ℝ) ^ r) ^ (-(p / 2)) * (2 : ℝ) ^ (p / 2) := by rw [hsub]
        _ = (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ r) ^ (-(p / 2)) := by ring
    calc
      (((2 : ℝ) ^ r) ^ p)⁻¹ * ∫ ω, (shellMax r ω) ^ p ∂P
          ≤ (((2 : ℝ) ^ r) ^ p)⁻¹ * (C * (((2 : ℝ) ^ (r + 1)) ^ (p / 2) * σ ^ p)) :=
        mul_le_mul_of_nonneg_left (hshell_bound r) (by positivity)
      _ = C * ((((2 : ℝ) ^ r) ^ p)⁻¹ * ((2 : ℝ) ^ (r + 1)) ^ (p / 2)) * σ ^ p := by ring
      _ = C * (2 : ℝ) ^ (p / 2) * σ ^ p * ((2 : ℝ) ^ r) ^ (-(p / 2)) := by rw [hpow_simp]; ring
  have hgeom := sum_inv_rpow_two_pow_le (c := p / 2) (by positivity) (a := r₀) (N := R)
  have h1q : (1 - (2 : ℝ) ^ (-(p / 2)))⁻¹ ≤ 2 := by
    have hle : (2 : ℝ) ^ (-(p / 2)) ≤ 1 / 2 := by
      calc
        (2 : ℝ) ^ (-(p / 2)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    have hpos : 0 < 1 - (2 : ℝ) ^ (-(p / 2)) := by linarith
    rw [inv_le_iff_one_le_mul₀ hpos]; linarith
  have h2r₀ : (m₀ : ℝ) ≤ 2 * (2 : ℝ) ^ r₀ := by
    have : m₀ ≤ 2 ^ (r₀ + 1) := hm₀_lt.le
    rw [pow_succ, mul_comm] at this; exact_mod_cast this
  have hinv_r₀ : ((2 : ℝ) ^ r₀) ^ (-(p / 2)) ≤ (2 : ℝ) ^ (p / 2) / (m₀ : ℝ) ^ (p / 2) := by
    have hpos_r₀ : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
    have hpos_m₀ : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
    have hle_p : (m₀ : ℝ) ^ (p / 2) ≤ (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ r₀) ^ (p / 2) := by
      rw [← Real.mul_rpow zero_le_two hpos_r₀.le]
      exact Real.rpow_le_rpow hpos_m₀.le h2r₀ (by positivity)
    rw [Real.rpow_neg hpos_r₀.le, le_div_iff₀ (Real.rpow_pos_of_pos hpos_m₀ _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos_r₀ _), mul_comm]
    exact hle_p
  have h2p : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ p := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  calc
    ∫ ω, (target ω) ^ p ∂P
        ≤ ∑ r ∈ shells, ∫ ω, (shellMax r ω / ((2 : ℝ) ^ r)) ^ p ∂P := hint_le
    _ ≤ C * (2 : ℝ) ^ (p / 2) * σ ^ p * ∑ r ∈ shells, ((2 : ℝ) ^ r) ^ (-(p / 2)) := hsum_shells
    _ ≤ C * (2 : ℝ) ^ (p / 2) * σ ^ p *
          ((1 - (2 : ℝ) ^ (-(p / 2)))⁻¹ * ((2 : ℝ) ^ r₀) ^ (-(p / 2))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ C * (2 : ℝ) ^ (p / 2) * σ ^ p * (2 * ((2 : ℝ) ^ (p / 2) / (m₀ : ℝ) ^ (p / 2))) := by
        gcongr
    _ = (2 * C * ((2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2))) * σ ^ p / (m₀ : ℝ) ^ (p / 2) := by ring
    _ = (2 * C * (2 : ℝ) ^ p) * σ ^ p / (m₀ : ℝ) ^ (p / 2) := by rw [h2p]

/-- Helper converting a right-indexed running block average supremum to a left-indexed supremum
on the reversed negated vector. -/
private lemma sup_Ici_blockAvg_neg_eq_rev {n : ℕ} (y : Fin n → ℝ) {u k : Fin n} (huk : u ≤ k) :
    (Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩ (fun v ↦ blockAvg (fun i ↦ -y i) u v) =
      (Finset.Iic (Fin.rev k)).sup' ⟨Fin.rev k, Finset.mem_Iic.mpr le_rfl⟩
        (fun w ↦ blockAvg (fun i ↦ -y (Fin.rev i)) w (Fin.rev u)) := by
  let _ := huk
  have hrev_inj : Function.Injective (Fin.rev : Fin n → Fin n) := Fin.rev_involutive.injective
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    have hkv : k ≤ v := Finset.mem_Ici.mp hv
    have hb : blockAvg (fun i ↦ -y i) u v =
        blockAvg (fun i ↦ -y (Fin.rev i)) (Fin.rev v) (Fin.rev u) := by
      simp only [blockAvg_apply]
      have hcard : ((v : ℕ) - (u : ℕ) + 1 : ℕ) = (Fin.rev u : ℕ) - (Fin.rev v : ℕ) + 1 := by
        simp only [Fin.val_rev]; omega
      rw [hcard]; congr 1
      refine Finset.sum_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
        exact ⟨Fin.rev_le_rev.mpr hj.2, Fin.rev_le_rev.mpr hj.1⟩
      · intro j₁ _ j₂ _ h; exact hrev_inj h
      · intro j hj; simp only [Finset.mem_Icc] at hj
        refine ⟨Fin.rev j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Fin.rev_rev j⟩
        · simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hj.2
        · simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hj.1
      · intro j _; rw [Fin.rev_rev]
    rw [hb]
    exact Finset.le_sup' (f := fun w ↦ blockAvg (fun i ↦ -y (Fin.rev i)) w (Fin.rev u))
      (Finset.mem_Iic.mpr (Fin.rev_le_rev.mpr hkv))
  · refine Finset.sup'_le _ _ fun w hw ↦ ?_
    have hwk : w ≤ Fin.rev k := Finset.mem_Iic.mp hw
    have hmem : Fin.rev w ∈ Finset.Ici k := Finset.mem_Ici.mpr (by
      simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hwk)
    have hb : blockAvg (fun i ↦ -y (Fin.rev i)) w (Fin.rev u) =
        blockAvg (fun i ↦ -y i) u (Fin.rev w) := by
      simp only [blockAvg_apply]
      have hcard : ((Fin.rev u : ℕ) - (w : ℕ) + 1 : ℕ) = (Fin.rev w : ℕ) - (u : ℕ) + 1 := by
        simp only [Fin.val_rev]; omega
      rw [hcard]; congr 1
      refine Finset.sum_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
        exact ⟨by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hj.2,
          Fin.rev_le_rev.mpr hj.1⟩
      · intro j₁ _ j₂ _ h; exact hrev_inj h
      · intro j hj; simp only [Finset.mem_Icc] at hj
        refine ⟨Fin.rev j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Fin.rev_rev j⟩
        · simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hj.2
        · exact Fin.rev_le_rev.mpr hj.1
      · intro j _; rfl
    rw [hb]
    exact Finset.le_sup' (f := fun v ↦ blockAvg (fun i ↦ -y i) u v) hmem

/-- **$L^2$ maximal inequality for running block averages** of independent centered noises:
for any `k ≤ v` in `Fin n`, letting $m_0 = v - k + 1$,
$\mathbb{E}\bigl[\bigl(\max(0, \max_{u \le k} \bar{\delta}_{u, v})\bigr)^2\bigr]
\le \frac{32 \sigma_2^2}{m_0}$. -/
theorem integral_sq_max_zero_sup_blockAvg_le [IsProbabilityMeasure P] {n : ℕ}
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0) (hL2 : ∀ i, MemLp (δ i) 2 P)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (hvar : ∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ σ₂ ^ 2)
    {k v : Fin n} (hkv : k ≤ v) :
    ∫ ω, (max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      fun u ↦ blockAvg (fun i ↦ δ i ω) u v)) ^ 2 ∂P ≤
      32 * σ₂ ^ 2 / (((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) := by
  have hL2' : ∀ i, MemLp (δ i) (ENNReal.ofReal 2) P := fun i ↦ by
    simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using hL2 i
  have hpart : ∀ (L : ℕ) (hL : 0 < L) (_hLv : L ≤ (v : ℕ) + 1),
      ∫ ω, (max (0 : ℝ) ((Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun t ↦ ∑ j ∈ Finset.Iic t, δ ⟨(v : ℕ) - j.1, by omega⟩ ω)) ^ (2 : ℝ) ∂P ≤
        4 * ((L : ℝ) ^ ((2 : ℝ) / 2) * σ₂ ^ (2 : ℝ)) := fun L hL _hLv ↦ by
    let idx : Fin L → Fin n := fun j ↦ ⟨(v : ℕ) - j.1, by omega⟩
    have hinj : Function.Injective idx := fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp only [idx] at hv; exact Fin.ext (by omega)
    have hdoob := integral_rpow_max_zero_partialSum_le_terminal hL one_lt_two
      (hind.precomp hinj) (fun j ↦ hmean (idx j)) (fun j ↦ hL2' (idx j))
    have hterm : ∫ ω, |∑ j : Fin L, δ (idx j) ω| ^ (2 : ℝ) ∂P ≤ (L : ℝ) * σ₂ ^ 2 := by
      have hsq : ∀ ω, |∑ j : Fin L, δ (idx j) ω| ^ (2 : ℝ) = (∑ j : Fin L, δ (idx j) ω) ^ 2 :=
        fun ω ↦ by rw [Real.rpow_two, sq_abs]
      simp_rw [hsq]
      rw [integral_sq_sum_eq_sum_integral_sq (hind.precomp hinj)
        (fun j ↦ hmean (idx j)) (fun j ↦ hL2 (idx j))]
      exact (Finset.sum_le_sum fun j _ ↦ hvar (idx j)).trans_eq (by simp)
    have h4 : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4] at hdoob
    have hrhs : (L : ℝ) ^ ((2 : ℝ) / 2) * σ₂ ^ (2 : ℝ) = (L : ℝ) * σ₂ ^ 2 := by
      rw [div_self two_ne_zero, Real.rpow_one, Real.rpow_two]
    rw [hrhs]
    exact hdoob.trans (mul_le_mul_of_nonneg_left hterm (by norm_num))
  have hmain := integral_rpow_max_zero_sup_blockAvg_of_partialSum le_rfl hL2' hσ₂ (by norm_num)
    hkv hpart
  have hpow : 2 * (4 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 32 := by norm_num
  have hdiv : ((2 : ℝ) / 2) = 1 := by norm_num
  rw [hpow, hdiv, Real.rpow_one] at hmain
  simpa only [Real.rpow_two] using hmain

/-- Symmetric **$L^2$ maximal inequality for right-indexed running block averages**
$\max_{v \ge k} \overline{(-\delta)}_{u, v}$ of independent centered noises. -/
theorem integral_sq_max_zero_sup_blockAvg_right_le [IsProbabilityMeasure P] {n : ℕ}
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0) (hL2 : ∀ i, MemLp (δ i) 2 P)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (hvar : ∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ σ₂ ^ 2)
    {u k : Fin n} (huk : u ≤ k) :
    ∫ ω, (max (0 : ℝ) ((Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
      fun v ↦ blockAvg (fun i ↦ -δ i ω) u v)) ^ 2 ∂P ≤
      32 * σ₂ ^ 2 / (((k : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ) := by
  let δ' : Fin n → Ω → ℝ := fun i ω ↦ -δ (Fin.rev i) ω
  have hind' : iIndepFun δ' P :=
    (hind.precomp Fin.rev_involutive.injective).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hmean' : ∀ i, ∫ ω, δ' i ω ∂P = 0 := fun i ↦ by
    dsimp only [δ']; rw [integral_neg, hmean (Fin.rev i), neg_zero]
  have hL2' : ∀ i, MemLp (δ' i) 2 P := fun i ↦ (hL2 (Fin.rev i)).neg
  have hvar' : ∀ i, ∫ ω, (δ' i ω) ^ 2 ∂P ≤ σ₂ ^ 2 := fun i ↦ by
    dsimp only [δ']; simpa only [neg_sq] using hvar (Fin.rev i)
  have hmain := integral_sq_max_zero_sup_blockAvg_le hind' hmean' hL2' hσ₂ hvar'
    (Fin.rev_le_rev.mpr huk)
  have hlen : ((Fin.rev u : ℕ) - (Fin.rev k : ℕ) + 1 : ℕ) = (k : ℕ) - (u : ℕ) + 1 := by
    simp only [Fin.val_rev]; omega
  rw [hlen] at hmain
  simpa only [sup_Ici_blockAvg_neg_eq_rev _ huk] using hmain

/-- Explicit universal constant $B_{\max} = 1024$ for the $L^p$ ($1 \le p < 3$) block-average
maximal inequality. -/
@[expose] def blockAvgMaxConst : ℝ := 1024

/-- Definitional unfolding lemma for `blockAvgMaxConst`. -/
lemma blockAvgMaxConst_def : blockAvgMaxConst = 1024 := rfl

/-- Positivity of `blockAvgMaxConst`. -/
lemma blockAvgMaxConst_pos : 0 < blockAvgMaxConst := by rw [blockAvgMaxConst_def]; norm_num

/-- **$L^p$ maximal inequality for running block averages** ($1 \le p < 3$) of independent
mean-zero noises with $\mathbb{E}[|\delta_i|^{\max(p, 2)}] \le \sigma^{\max(p, 2)}$: for any
`k ≤ v` in `Fin n`, letting $m_0 = v - k + 1$,
$\mathbb{E}\bigl[\bigl(\max(0, \max_{u \le k} \bar{\delta}_{u, v})\bigr)^p\bigr]
\le B_{\max} \sigma^p / m_0^{p/2}$. -/
theorem integral_rpow_max_zero_sup_blockAvg_le [IsProbabilityMeasure P] {n : ℕ}
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σ ^ (max p 2))
    {k v : Fin n} (hkv : k ≤ v) :
    ∫ ω, (max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      fun u ↦ blockAvg (fun i ↦ δ i ω) u v)) ^ p ∂P ≤
      blockAvgMaxConst * σ ^ p / ((((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ^ (p / 2)) := by
  have hp_pos : 0 < p := by linarith
  by_cases hp2 : p ≤ 2
  · have hmax2 : max p 2 = 2 := max_eq_right hp2
    have hL2 : ∀ i, MemLp (δ i) 2 P := fun i ↦ by
      have h := hLq i; rw [hmax2, show ENNReal.ofReal 2 = 2 by norm_num] at h; exact h
    have hvar : ∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ σ ^ 2 := fun i ↦ by
      have h := hmom i; rw [hmax2] at h; simpa only [Real.rpow_two, sq_abs] using h
    let Z : Ω → ℝ := fun ω ↦ max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      fun u ↦ blockAvg (fun i ↦ δ i ω) u v)
    have hZ_L2 : MemLp Z (ENNReal.ofReal 2) P := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num]
      exact (memLp_const (0 : ℝ)).sup (memLp_finset_sup' _ _ fun u _ ↦ by
        simp only [blockAvg_apply, div_eq_mul_inv]
        exact (memLp_finsetSum _ fun j _ ↦ hL2 j).mul_const _)
    have h1 := integral_rpow_le_rpow_integral hp_pos hp2 hZ_L2
    have habs_p : ∀ ω, |Z ω| ^ p = (Z ω) ^ p := fun ω ↦ by rw [abs_of_nonneg (le_max_left 0 _)]
    have habs_2 : ∀ ω, |Z ω| ^ (2 : ℝ) = (Z ω) ^ 2 := fun ω ↦ by rw [Real.rpow_two, sq_abs]
    simp_rw [habs_p, habs_2] at h1
    have hL2_b := integral_sq_max_zero_sup_blockAvg_le hind hmean hL2 hσ hvar hkv
    have h2 : (∫ ω, (Z ω) ^ 2 ∂P) ^ (p / 2) ≤
        (32 * σ ^ 2 / (((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ)) ^ (p / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ sq_nonneg _) hL2_b (by positivity)
    have h3 : (32 * σ ^ 2 / (((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ)) ^ (p / 2) =
        (32 : ℝ) ^ (p / 2) * σ ^ p / ((((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ^ (p / 2)) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (sq_nonneg σ), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ]
      have h2p : (2 : ℝ) * (p / 2) = p := by ring
      simp only [Nat.cast_ofNat, h2p]
    have hc : (32 : ℝ) ^ (p / 2) ≤ blockAvgMaxConst := by
      rw [blockAvgMaxConst_def]
      calc
        (32 : ℝ) ^ (p / 2) ≤ (32 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 32 := Real.rpow_one 32
        _ ≤ 1024 := by norm_num
    exact (h1.trans (h2.trans_eq h3)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hσ p))
        (by positivity))
  · have hp2' : 2 ≤ p := le_of_not_ge hp2
    have hmaxp : max p 2 = p := max_eq_left hp2'
    have hLp : ∀ i, MemLp (δ i) (ENNReal.ofReal p) P := fun i ↦ by
      have h := hLq i; rwa [hmaxp] at h
    have hmom_p : ∀ i, ∫ ω, |δ i ω| ^ p ∂P ≤ σ ^ p := fun i ↦ by
      have h := hmom i; rwa [hmaxp] at h
    have hdoob_c : (p / (p - 1)) ^ p ≤ 8 := by
      have hfrac : p / (p - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      calc
        (p / (p - 1)) ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hfrac hp_pos.le
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp3.le
        _ = 8 := by norm_num
    have hpart : ∀ (L : ℕ) (hL : 0 < L) (_hLv : L ≤ (v : ℕ) + 1),
        ∫ ω, (max (0 : ℝ) ((Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          fun t ↦ ∑ j ∈ Finset.Iic t, δ ⟨(v : ℕ) - j.1, by omega⟩ ω)) ^ p ∂P ≤
          32 * ((L : ℝ) ^ (p / 2) * σ ^ p) := fun L hL _hLv ↦ by
      let idx : Fin L → Fin n := fun j ↦ ⟨(v : ℕ) - j.1, by omega⟩
      have hinj : Function.Injective idx := fun a b h ↦ by
        have hv := congrArg Fin.val h; dsimp only [idx] at hv; exact Fin.ext (by omega)
      have h1 := integral_rpow_max_zero_partialSum_le_terminal hL (by linarith)
        (hind.precomp hinj) (fun j ↦ hmean (idx j)) (fun j ↦ hLp (idx j))
      have h2 := integral_abs_sum_rpow_le hL hp2' hp3.le (hind.precomp hinj)
        (fun j ↦ hmean (idx j)) (fun j ↦ hLp (idx j)) hσ (fun j ↦ hmom_p (idx j))
      calc
        _ ≤ (p / (p - 1)) ^ p * ∫ ω, |∑ j : Fin L, δ (idx j) ω| ^ p ∂P := h1
        _ ≤ 8 * (4 * ((L : ℝ) ^ (p / 2) * σ ^ p)) :=
          mul_le_mul hdoob_c h2 (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (by norm_num)
        _ = 32 * ((L : ℝ) ^ (p / 2) * σ ^ p) := by ring
    have hmain := integral_rpow_max_zero_sup_blockAvg_of_partialSum hp2' hLp hσ (by norm_num)
      hkv hpart
    have hconst : 2 * 32 * (2 : ℝ) ^ p ≤ blockAvgMaxConst := by
      rw [blockAvgMaxConst_def]
      have h2p : (2 : ℝ) ^ p ≤ 8 := by
        calc
          (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp3.le
          _ = 8 := by norm_num
      nlinarith
    exact hmain.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hσ p)) (by positivity))

/-- Symmetric **$L^p$ maximal inequality for right-indexed running block averages** ($1 \le p < 3$)
$\max_{v \ge k} \overline{(-\delta)}_{u, v}$ of independent centered noises. -/
theorem integral_rpow_max_zero_sup_blockAvg_right_le [IsProbabilityMeasure P] {n : ℕ}
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σ ^ (max p 2))
    {u k : Fin n} (huk : u ≤ k) :
    ∫ ω, (max (0 : ℝ) ((Finset.Ici k).sup' ⟨k, Finset.mem_Ici.mpr le_rfl⟩
      fun v ↦ blockAvg (fun i ↦ -δ i ω) u v)) ^ p ∂P ≤
      blockAvgMaxConst * σ ^ p / ((((k : ℕ) - (u : ℕ) + 1 : ℕ) : ℝ) ^ (p / 2)) := by
  let δ' : Fin n → Ω → ℝ := fun i ω ↦ -δ (Fin.rev i) ω
  have hind' : iIndepFun δ' P :=
    (hind.precomp Fin.rev_involutive.injective).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hmean' : ∀ i, ∫ ω, δ' i ω ∂P = 0 := fun i ↦ by
    dsimp only [δ']; rw [integral_neg, hmean (Fin.rev i), neg_zero]
  have hLq' : ∀ i, MemLp (δ' i) (ENNReal.ofReal (max p 2)) P := fun i ↦ (hLq (Fin.rev i)).neg
  have hmom' : ∀ i, ∫ ω, |δ' i ω| ^ (max p 2) ∂P ≤ σ ^ (max p 2) := fun i ↦ by
    dsimp only [δ']; simpa only [abs_neg] using hmom (Fin.rev i)
  have hmain := integral_rpow_max_zero_sup_blockAvg_le hp1 hp3 hind' hmean' hLq' hσ hmom'
    (Fin.rev_le_rev.mpr huk)
  have hlen : ((Fin.rev u : ℕ) - (Fin.rev k : ℕ) + 1 : ℕ) = (k : ℕ) - (u : ℕ) + 1 := by
    simp only [Fin.val_rev]; omega
  rw [hlen] at hmain
  simpa only [sup_Ici_blockAvg_neg_eq_rev _ huk] using hmain

end BlockAvgMaximal

end PaperLib.ProbabilityTheory
