module

public import PaperLib.Statistics.Estimation.Isotonic.MaximalInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Finite-Sample $L^p$ Risk Bounds for Isotonic Regression (Zhang 2002)

This module proves Zhang's finite-sample $L^p$ ($1 \le p < 3$) and squared-$L^2$ risk bounds for
univariate isotonic regression (`isotonicProj`) under independent, possibly heteroscedastic,
mean-zero errors, building on `PaperLib.Statistics.Estimation.Isotonic.MonotoneCone` and
`PaperLib.Statistics.Estimation.Isotonic.MaximalInequality`.

## Main declarations

- `PaperLib.ProbabilityTheory.isotonicProj_neg_rev`: reversal-negation equivariance of
  `isotonicProj`.
- `PaperLib.ProbabilityTheory.zhangBlockBaseConst`, `PaperLib.ProbabilityTheory.zhangRiskConst`,
  `PaperLib.ProbabilityTheory.zhangRiskL2Const`: explicit risk constants $B_p = B_{\max}^{1/p}$,
  $C_p = 12 B_p$ ($C_2 = 384$), and rescaled $L^2$ constant $\tilde{C}_2 = 2 C_2 = 768$.
- `PaperLib.ProbabilityTheory.isotonicProj_add_ae_eq_of_sigma_zero`: zero-noise limit when
  $\sigma = 0$.
- `PaperLib.ProbabilityTheory.zhang_isotonic_global_rpow_risk_le`: global $L^p$ ($1 \le p < 3$)
  stability bound valid for all $\sigma \ge 0$.
- `PaperLib.ProbabilityTheory.zhang_isotonic_rpow_risk_le`: Zhang (2002), Theorem 2.2(ii)
  finite-sample adaptive $L^p$ risk bound for $1 \le p < 3$.
- `PaperLib.ProbabilityTheory.intervalIntegral_inv_max_one_eq`: evaluation of
  $\int_0^n \max(x, 1)^{-1} \, dx = 1 + \log n$ for $n \ge 1$.
- `PaperLib.ProbabilityTheory.zhang_isotonic_sq_risk_le_direct` and
  `PaperLib.ProbabilityTheory.zhang_isotonic_sq_risk_le`: $p = 2$ squared-$L^2$ specializations in
  direct $(27/2, 9/2, C_2)$ and rescaled $(27/4, 2, \tilde{C}_2)$ forms.

## References

* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139020893.
* C.-H. Zhang, *Risk bounds in isotonic regression*, Ann. Statist. **30** (2002), no. 2,
  528–555, doi:10.1214/aos/1021379864.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Reversal-Negation Equivariance and Explicit Risk Constants -/

section ReversalAndConstants

/-- Reversal-negation equivariance of `isotonicProj`: negating and reversing a vector negates and
reverses its isotonic projection. -/
theorem isotonicProj_neg_rev {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    isotonicProj (fun i ↦ -y (Fin.rev i)) j = -isotonicProj y (Fin.rev j) := by
  have heq : isotonicProj (fun i ↦ -y (Fin.rev i)) = fun i ↦ -isotonicProj y (Fin.rev i) := by
    symm
    rw [isotonicProj_iff_inner_le_zero]
    refine ⟨fun a b hab ↦ neg_le_neg (monotone_isotonicProj y (Fin.rev_le_rev.mpr hab)),
      fun w hw ↦ ?_⟩
    let w' : Fin n → ℝ := fun i ↦ -w (Fin.rev i)
    have hw' : w' ∈ monotoneCone n := fun a b hab ↦
      neg_le_neg (hw (Fin.rev_le_rev.mpr hab))
    have hkk := ((isotonicProj_iff_inner_le_zero y (isotonicProj y)).mp rfl).2 w' hw'
    have hsum : ∑ i : Fin n, (-y (Fin.rev i) - -isotonicProj y (Fin.rev i)) *
        (w i - -isotonicProj y (Fin.rev i)) =
        ∑ k : Fin n, (y k - isotonicProj y k) * (w' k - isotonicProj y k) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      simp only [Fin.revPerm_apply, w', Fin.rev_rev]
      ring
    exact hsum.trans_le hkk
  exact congrFun heq j

/-- Base block-average maximal constant $B_p = B_{\max}^{1/p}$ ($1024^{1/p}$). -/
@[expose] noncomputable def zhangBlockBaseConst (p : ℝ) : ℝ := blockAvgMaxConst ^ (1 / p)

/-- Definitional unfolding lemma for `zhangBlockBaseConst`. -/
lemma zhangBlockBaseConst_def (p : ℝ) : zhangBlockBaseConst p = blockAvgMaxConst ^ (1 / p) := rfl

/-- Positivity of `zhangBlockBaseConst p`. -/
lemma zhangBlockBaseConst_pos (p : ℝ) : 0 < zhangBlockBaseConst p :=
  Real.rpow_pos_of_pos blockAvgMaxConst_pos _

/-- Explicit value `zhangBlockBaseConst 2 = 32`. -/
@[simp] lemma zhangBlockBaseConst_two : zhangBlockBaseConst 2 = 32 := by
  rw [zhangBlockBaseConst_def, blockAvgMaxConst_def]
  have h1024 : (1024 : ℝ) = (32 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1024, ← Real.rpow_natCast (32 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Zhang finite-sample risk constant $C_p = 12 B_p$. -/
@[expose] noncomputable def zhangRiskConst (p : ℝ) : ℝ := 12 * zhangBlockBaseConst p

/-- Definitional unfolding lemma for `zhangRiskConst`. -/
lemma zhangRiskConst_def (p : ℝ) : zhangRiskConst p = 12 * zhangBlockBaseConst p := rfl

/-- Positivity of `zhangRiskConst p`. -/
lemma zhangRiskConst_pos (p : ℝ) : 0 < zhangRiskConst p :=
  mul_pos (by norm_num) (zhangBlockBaseConst_pos p)

/-- Explicit value `zhangRiskConst 2 = 384`. -/
@[simp] lemma zhangRiskConst_two : zhangRiskConst 2 = 384 := by
  rw [zhangRiskConst_def, zhangBlockBaseConst_two]; norm_num

/-- Rescaled squared-$L^2$ constant $\tilde{C}_2 = 2 C_2 = 768$ aligning Zhang's bound with
$\frac{27}{4} (V/n)^{2/3} (\sigma_2 \tilde{C}_2)^{4/3} + \frac{2 \sigma_2^2 \tilde{C}_2^2}{n}
(1 + \log n)$. -/
@[expose] noncomputable def zhangRiskL2Const : ℝ := 2 * zhangRiskConst 2

/-- Definitional unfolding lemma for `zhangRiskL2Const`. -/
lemma zhangRiskL2Const_def : zhangRiskL2Const = 2 * zhangRiskConst 2 := rfl

/-- Explicit rational value `zhangRiskL2Const = 768`. -/
@[simp] lemma zhangRiskL2Const_eq : zhangRiskL2Const = 768 := by
  rw [zhangRiskL2Const_def, zhangRiskConst_two]; norm_num

/-- Positivity of `zhangRiskL2Const`. -/
lemma zhangRiskL2Const_pos : 0 < zhangRiskL2Const := by
  rw [zhangRiskL2Const_eq]; norm_num

end ReversalAndConstants

/-! ### Helper Lemmas for $L^p$ Decomposition, Zero-Noise Limit, and Integrals -/

section RiskHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma rpow_abs_eq_pos_add_neg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |x| ^ p = (max x 0) ^ p + (max (-x) 0) ^ p := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
      Real.zero_rpow hp.ne', add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
      Real.zero_rpow hp.ne', zero_add]

private lemma toReal_eLpNorm_eq_integral_rpow_rpow {p : ℝ} (hp : 0 < p) {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal = (∫ ω, (f ω) ^ p ∂P) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.toReal_rpow]
  congr 1
  have hc : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal ((f ω) ^ p) ∂P := lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hp.le]
  have hint : Integrable (fun ω ↦ (f ω) ^ p) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le, abs_of_nonneg (hf_nn _)] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [hc, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) p) hint.aestronglyMeasurable]

private lemma ae_eq_zero_of_integral_abs_rpow_le_zero {X : Ω → ℝ}
    {q : ℝ} (hq : 0 < q) (hX : MemLp X (ENNReal.ofReal q) P)
    (hzero : ∫ ω, |X ω| ^ q ∂P ≤ 0) : X =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ |X ω| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hX.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have hnn : 0 ≤ᵐ[P] fun ω ↦ |X ω| ^ q :=
    Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q
  have heq : ∫ ω, |X ω| ^ q ∂P = 0 := le_antisymm hzero (integral_nonneg_of_ae hnn)
  have hae : (fun ω ↦ |X ω| ^ q) =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq
  filter_upwards [hae] with ω hω
  have hpow : |X ω| ^ q = 0 := hω
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hpow

/-- **Zero-noise limit** ($\sigma = 0$): if each error $\delta_i$ satisfies
$\mathbb{E}[|\delta_i|^q] \le 0$ for some $q > 0$, then $\delta_i = 0$ almost surely for all $i$,
so $\hat{Y} = \mu$ almost surely and the empirical $L^p$ risk vanishes. -/
theorem isotonicProj_add_ae_eq_of_sigma_zero {n : ℕ} {μ : Fin n → ℝ}
    (hμ : Monotone μ) {δ : Fin n → Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal q) P) (hmom : ∀ i, ∫ ω, |δ i ω| ^ q ∂P ≤ 0) :
    (∀ᵐ ω ∂P, ∀ i, isotonicProj (fun j ↦ μ j + δ j ω) i = μ i) ∧
      ∀ k : Fin n, ∀ p : ℝ, 0 < p →
        ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P = 0 := by
  have hzero : ∀ᵐ ω ∂P, ∀ i : Fin n, δ i ω = 0 := by
    rw [ae_all_iff]
    exact fun i ↦ ae_eq_zero_of_integral_abs_rpow_le_zero hq (hLq i) (hmom i)
  have hae : ∀ᵐ ω ∂P, ∀ i, isotonicProj (fun j ↦ μ j + δ j ω) i = μ i := by
    filter_upwards [hzero] with ω hω
    have hvec : (fun j ↦ μ j + δ j ω) = μ := funext fun j ↦ by
      have hj : δ j ω = 0 := hω j
      rw [hj, add_zero]
    rw [hvec, isotonicProj_eq_self_of_monotone hμ]
    exact fun _ ↦ rfl
  refine ⟨hae, fun k p hp ↦ integral_eq_zero_of_ae ?_⟩
  filter_upwards [hae] with ω hω
  simp [hω k, hp.ne']

private lemma max_one_pos (x : ℝ) : 0 < max x 1 := lt_of_lt_of_le zero_lt_one (le_max_right x 1)

private lemma continuous_inv_max_one_rpow (s : ℝ) :
    Continuous (fun x : ℝ ↦ 1 / (max x 1) ^ s) :=
  continuous_const.div
    (((continuous_id.max continuous_const).rpow continuous_const) fun x ↦
      Or.inl (max_one_pos x).ne')
    fun x ↦ (Real.rpow_pos_of_pos (max_one_pos x) s).ne'

/-- Evaluation of the harmonic boundary integral $\int_0^n \frac{dx}{\max(x, 1)} = 1 + \log n$
for every $n \ge 1$. -/
theorem intervalIntegral_inv_max_one_eq {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..(n : ℝ), 1 / max x 1 = 1 + Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : Continuous (fun x : ℝ ↦ 1 / max x 1) := by
    simpa only [Real.rpow_one] using continuous_inv_max_one_rpow 1
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ 1 / max x 1) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 1 / max x 1) volume 1 n :=
    hcont.intervalIntegrable 1 n
  have hpart1 : ∫ x in (0 : ℝ)..1, 1 / max x 1 = 1 := by
    have hcongr : ∫ x in (0 : ℝ)..1, 1 / max x 1 = ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [max_eq_right hx.2, div_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hpart2 : ∫ x in (1 : ℝ)..(n : ℝ), 1 / max x 1 = Real.log (n : ℝ) := by
    have hcongr : ∫ x in (1 : ℝ)..(n : ℝ), 1 / max x 1 = ∫ x in (1 : ℝ)..(n : ℝ), x⁻¹ :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hn1] at hx
        rw [max_eq_left hx.1, one_div]
    have hnotmem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (n : ℝ) := by
      rw [Set.uIcc_of_le hn1]; rintro ⟨h1, _⟩; linarith
    rw [hcongr, integral_inv hnotmem, div_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hpart1, hpart2]

private lemma integrable_pos_error_rpow [IsProbabilityMeasure P] {n : ℕ} {μ : Fin n → ℝ}
    (hμ : Monotone μ) {δ : Fin n → Ω → ℝ} {p : ℝ} (hp1 : 1 ≤ p)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P) (k : Fin n) :
    MemLp (fun ω ↦ max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0)
        (ENNReal.ofReal p) P ∧
      Integrable (fun ω ↦ (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p) P := by
  have hp_pos : 0 < p := by linarith
  have herr_q : MemLp (fun ω ↦ isotonicProj (fun j ↦ μ j + δ j ω) k - μ k)
      (ENNReal.ofReal (max p 2)) P := memLp_isotonicProj_add_sub hμ hLq k
  have herr_p : MemLp (fun ω ↦ isotonicProj (fun j ↦ μ j + δ j ω) k - μ k)
      (ENNReal.ofReal p) P :=
    herr_q.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left p 2))
  have hpos_p : MemLp (fun ω ↦ max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0)
      (ENNReal.ofReal p) P := herr_p.sup (memLp_const 0)
  have hint_norm : Integrable
      (fun ω ↦ ‖max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0‖ ^
        (ENNReal.ofReal p).toReal) P :=
    hpos_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hint : Integrable
      (fun ω ↦ (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p) P :=
    hint_norm.congr (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le, abs_of_nonneg (le_max_right _ _)])
  exact ⟨hpos_p, hint⟩

private lemma integral_rpow_max_zero_isotonicProj_add_sub_le [IsProbabilityMeasure P] {n : ℕ}
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) {μ : Fin n → ℝ} (hμ : Monotone μ)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P) (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σ ^ (max p 2))
    {k v : Fin n} (hkv : k ≤ v) :
    (∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P) ^ (1 / p) ≤
      (μ v - μ k) + zhangBlockBaseConst p * σ /
        ((((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_ge1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp1
  let E : Ω → ℝ := fun ω ↦ max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0
  let Z : Ω → ℝ := fun ω ↦ max (0 : ℝ) ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    fun u ↦ blockAvg (fun i ↦ δ i ω) u v)
  let c : ℝ := μ v - μ k
  have hc_nn : 0 ≤ c := sub_nonneg.mpr (hμ hkv)
  have hE_Lp : MemLp E q P := (integrable_pos_error_rpow hμ hp1 hLq k).1
  have hδ_p : ∀ i, MemLp (δ i) q P := fun i ↦
    (hLq i).mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left p 2))
  have hsup_Lp : MemLp (fun ω ↦ (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      fun u ↦ blockAvg (fun i ↦ δ i ω) u v) q P := by
    have hsup' : MemLp ((Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        fun u ω ↦ blockAvg (fun i ↦ δ i ω) u v) q P :=
      Finset.sup'_induction (s := Finset.Iic k) (H := ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
        (fun u ω ↦ blockAvg (fun i ↦ δ i ω) u v) (p := fun g ↦ MemLp g q P)
        (fun _ ha _ hb ↦ ha.sup hb) fun u _ ↦ by
          simp only [blockAvg_apply, div_eq_mul_inv]
          exact (memLp_finsetSum _ fun j _ ↦ hδ_p j).mul_const _
    have heq : (fun ω ↦ (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        fun u ↦ blockAvg (fun i ↦ δ i ω) u v) =
        (Finset.Iic k).sup' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
          fun u ω ↦ blockAvg (fun i ↦ δ i ω) u v := by
      ext ω; exact (Finset.sup'_apply (H := ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
        (f := fun u ω ↦ blockAvg (fun i ↦ δ i ω) u v) ω).symm
    exact heq ▸ hsup'
  have hZ_Lp : MemLp Z q P := (memLp_const 0).sup hsup_Lp
  have hc_Lp : MemLp (fun _ : Ω ↦ c) q P := memLp_const c
  have hpt : ∀ ω, ‖E ω‖ ≤ c + Z ω := fun ω ↦ by
    have hdet := isotonicProj_add_sub_le hμ (fun i ↦ δ i ω) hkv
    have hle1 : isotonicProj (fun j ↦ μ j + δ j ω) k - μ k ≤ c + Z ω := by
      refine hdet.trans ?_
      gcongr
      exact le_max_right 0 _
    have hle2 : 0 ≤ c + Z ω := add_nonneg hc_nn (le_max_left 0 _)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hle1 hle2
  have hnorm_le : eLpNorm E q P ≤ eLpNorm (fun _ : Ω ↦ c) q P + eLpNorm Z q P :=
    (eLpNorm_mono_real hE_Lp.aestronglyMeasurable hpt).trans (eLpNorm_add_le hq_ge1)
  have htoReal_le : (eLpNorm E q P).toReal ≤
      (eLpNorm (fun _ : Ω ↦ c) q P).toReal + (eLpNorm Z q P).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc_Lp.eLpNorm_lt_top.ne,
      hZ_Lp.eLpNorm_lt_top.ne⟩) hnorm_le).trans_eq
      (ENNReal.toReal_add hc_Lp.eLpNorm_lt_top.ne hZ_Lp.eLpNorm_lt_top.ne)
  rw [toReal_eLpNorm_eq_integral_rpow_rpow hp_pos (fun ω ↦ le_max_right _ _) hE_Lp,
    toReal_eLpNorm_eq_integral_rpow_rpow hp_pos (fun _ ↦ hc_nn) hc_Lp,
    toReal_eLpNorm_eq_integral_rpow_rpow hp_pos (fun ω ↦ le_max_left 0 _) hZ_Lp] at htoReal_le
  have hc_eq : (∫ _ω, c ^ p ∂P) ^ (1 / p) = c := by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hc_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hmax_le := integral_rpow_max_zero_sup_blockAvg_le hp1 hp3 hind hmean hLq hσ hmom hkv
  set m₀ : ℝ := (((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ)
  have hm₀_pos : 0 < m₀ := by positivity
  have hZ_bound : (∫ ω, (Z ω) ^ p ∂P) ^ (1 / p) ≤
      zhangBlockBaseConst p * σ / m₀ ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (le_max_left 0 _) p)
      hmax_le (by positivity : 0 ≤ 1 / p)
    have h2 : (blockAvgMaxConst * σ ^ p / m₀ ^ (p / 2)) ^ (1 / p) =
        zhangBlockBaseConst p * σ / m₀ ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (mul_nonneg blockAvgMaxConst_pos.le (Real.rpow_nonneg hσ p))
          (Real.rpow_nonneg hm₀_pos.le _),
        Real.mul_rpow blockAvgMaxConst_pos.le (Real.rpow_nonneg hσ p),
        ← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hm₀_pos.le, show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp_pos.ne'],
        zhangBlockBaseConst_def]
    exact h1.trans_eq h2
  linarith

end RiskHelpers

/-! ### Greedy Interval Covering and Layer-Cake Summation -/

section GreedyAndLayerCake

private lemma greedy_interior_card_le {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    {ℐ : Finset (Fin n)} {v : Fin n → Fin n} (hv_ge : ∀ k ∈ ℐ, k ≤ v k)
    (hv_lt : ∀ k ∈ ℐ, (v k : ℕ) + 1 < n) {c₀ u : ℝ} (hc₀ : 0 < c₀) (hu : 0 ≤ u)
    (hjump : ∀ k (hk : k ∈ ℐ),
      c₀ / (((v k : ℕ) - (k : ℕ) + 1 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) <
        μ ⟨(v k : ℕ) + 1, hv_lt k hk⟩ - μ k)
    (hm_le : ∀ k ∈ ℐ, (((v k : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ≤ u)
    (hn : 0 < n) {F : Finset (Fin n)} (hF_sub : F ⊆ ℐ) (hF_ne : F.Nonempty) :
    (F.card : ℝ) ≤
      (Real.sqrt 2 * u ^ ((3 : ℝ) / 2) / c₀) *
        (μ ⟨n - 1, by omega⟩ - μ (F.min' hF_ne)) := by
  let coef : ℝ := Real.sqrt 2 * u ^ ((3 : ℝ) / 2) / c₀
  have hcoef_nn : 0 ≤ coef := by positivity
  suffices hstrong : ∀ N : ℕ, ∀ (F : Finset (Fin n)), F ⊆ ℐ → F.card ≤ N →
      ∀ (hF_ne : F.Nonempty), (F.card : ℝ) ≤ coef * (μ ⟨n - 1, by omega⟩ - μ (F.min' hF_ne)) from
    hstrong F.card F hF_sub le_rfl hF_ne
  intro N
  induction N with
  | zero =>
    intro F _ hcard hne
    exfalso; exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ N ih =>
    intro F hF_sub hcard hne
    let k₁ : Fin n := F.min' hne
    have hk₁_mem : k₁ ∈ F := Finset.min'_mem F hne
    have hk₁_int : k₁ ∈ ℐ := hF_sub hk₁_mem
    have hvk₁_lt : (v k₁ : ℕ) + 1 < n := hv_lt k₁ hk₁_int
    let w₁ : Fin n := ⟨(v k₁ : ℕ) + 1, hvk₁_lt⟩
    let F₁ : Finset (Fin n) := F.filter fun k ↦ k < w₁
    let F₂ : Finset (Fin n) := F.filter fun k ↦ w₁ ≤ k
    have hcard_split : F.card = F₁.card + F₂.card := by
      have hunion : F₁ ∪ F₂ = F := by
        ext k; simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦
          (lt_or_ge k w₁).imp (fun hlt ↦ ⟨hk, hlt⟩) (fun hge ↦ ⟨hk, hge⟩)⟩
      have hdisj : Disjoint F₁ F₂ := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        exact (not_le_of_gt (Finset.mem_filter.mp hk₁).2) (Finset.mem_filter.mp hk₂).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hF₁_le : F₁.card ≤ (v k₁ : ℕ) - (k₁ : ℕ) + 1 := by
      have hk₁_le_vk₁ : (k₁ : ℕ) ≤ (v k₁ : ℕ) := Fin.le_iff_val_le_val.mp (hv_ge k₁ hk₁_int)
      have hsub : F₁.image Fin.val ⊆ Finset.Ico (k₁ : ℕ) ((v k₁ : ℕ) + 1) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hkF, hkw⟩ := Finset.mem_filter.mp hk
        have hk₁k : (k₁ : ℕ) ≤ (k : ℕ) := Fin.le_iff_val_le_val.mp (Finset.min'_le F k hkF)
        exact Finset.mem_Ico.mpr ⟨hk₁k, hkw⟩
      have hcard_eq : (F₁.image Fin.val).card = F₁.card :=
        Finset.card_image_of_injective F₁ Fin.val_injective
      have hico_le := (hcard_eq ▸ Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
      omega
    have hm₁_bound : (((v k₁ : ℕ) - (k₁ : ℕ) + 1 : ℕ) : ℝ) ≤ coef * (μ w₁ - μ k₁) := by
      set m : ℝ := (((v k₁ : ℕ) - (k₁ : ℕ) + 1 : ℕ) : ℝ)
      have hm1 : (1 : ℝ) ≤ m := by
        dsimp only [m]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le ((v k₁ : ℕ) - (k₁ : ℕ)))
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
      have hm_le_u : m ≤ u := hm_le k₁ hk₁_int
      have hjump_k₁ := hjump k₁ hk₁_int
      have hcast : (((v k₁ : ℕ) - (k₁ : ℕ) + 1 + 1 : ℕ) : ℝ) = m + 1 := by push_cast [m]; ring
      rw [hcast] at hjump_k₁
      have hm1_le_2m : m + 1 ≤ 2 * m := by linarith
      have hsqrt_le : (m + 1) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * m ^ (1 / 2 : ℝ) := by
        calc
          (m + 1) ^ (1 / 2 : ℝ) ≤ (2 * m) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hm1_le_2m (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) := Real.mul_rpow zero_le_two hm_pos.le
          _ = Real.sqrt 2 * m ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      have hdiv_le : c₀ / (Real.sqrt 2 * m ^ (1 / 2 : ℝ)) ≤ c₀ / (m + 1) ^ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hc₀.le (by positivity) hsqrt_le
      have hlow : c₀ / (Real.sqrt 2 * m ^ (1 / 2 : ℝ)) ≤ μ w₁ - μ k₁ :=
        hdiv_le.trans hjump_k₁.le
      have hm_rpow : m ^ (1 / 2 : ℝ) * m ^ (1 : ℝ) = m ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hm_le_rpow32 : m ^ (1 / 2 : ℝ) * m ≤ u ^ ((3 : ℝ) / 2) := by
        have hpow_eq : m ^ (1 / 2 : ℝ) * m = m ^ ((3 : ℝ) / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one m]
          exact hm_rpow
        rw [hpow_eq]
        exact Real.rpow_le_rpow hm_pos.le hm_le_u (by positivity)
      have hmul2 : m ≤ (Real.sqrt 2 * m ^ (1 / 2 : ℝ) * m / c₀) * (μ w₁ - μ k₁) := by
        have hpos_d : 0 < Real.sqrt 2 * m ^ (1 / 2 : ℝ) := by positivity
        have hiden : (Real.sqrt 2 * m ^ (1 / 2 : ℝ) * m / c₀) *
            (c₀ / (Real.sqrt 2 * m ^ (1 / 2 : ℝ))) = m := by
          field_simp [hc₀.ne', hpos_d.ne']
        calc
          m = (Real.sqrt 2 * m ^ (1 / 2 : ℝ) * m / c₀) *
              (c₀ / (Real.sqrt 2 * m ^ (1 / 2 : ℝ))) := hiden.symm
          _ ≤ (Real.sqrt 2 * m ^ (1 / 2 : ℝ) * m / c₀) * (μ w₁ - μ k₁) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
      have hcoef_ge : Real.sqrt 2 * m ^ (1 / 2 : ℝ) * m / c₀ ≤ coef := by
        dsimp only [coef]
        rw [mul_assoc (Real.sqrt 2)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_le_rpow32 (Real.sqrt_nonneg 2)) hc₀.le
      have hdiff_nn : 0 ≤ μ w₁ - μ k₁ := sub_nonneg.mpr (hμ (by
        change (k₁ : ℕ) ≤ (v k₁ : ℕ) + 1
        have := Fin.le_iff_val_le_val.mp (hv_ge k₁ hk₁_int)
        exact Nat.le_succ_of_le this))
      exact hmul2.trans (mul_le_mul_of_nonneg_right hcoef_ge hdiff_nn)
    have hF₁_bound : (F₁.card : ℝ) ≤ coef * (μ w₁ - μ k₁) :=
      (by exact_mod_cast hF₁_le : (F₁.card : ℝ) ≤ _).trans hm₁_bound
    have hF₂_bound : (F₂.card : ℝ) ≤ coef * (μ ⟨n - 1, by omega⟩ - μ w₁) := by
      by_cases hF₂_ne : F₂.Nonempty
      · have hnot : k₁ ∉ F₂ := by
          intro hmem
          have hle := (Finset.mem_filter.mp hmem).2
          have hlt : k₁ < w₁ := by
            change (k₁ : ℕ) < (v k₁ : ℕ) + 1
            exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (hv_ge k₁ hk₁_int))
          exact (not_le_of_gt hlt) hle
        have hF₂_sub : F₂ ⊆ F.erase k₁ := by
          intro k hk
          exact Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hk), (Finset.mem_filter.mp hk).1⟩
        have hF₂_card : F₂.card ≤ N := by
          have := (Finset.card_le_card hF₂_sub).trans_eq (Finset.card_erase_of_mem hk₁_mem)
          omega
        have hih := ih F₂ (Finset.filter_subset _ F |>.trans hF_sub) hF₂_card hF₂_ne
        have hw₁_le : w₁ ≤ F₂.min' hF₂_ne :=
          (Finset.mem_filter.mp (Finset.min'_mem F₂ hF₂_ne)).2
        exact hih.trans (mul_le_mul_of_nonneg_left
          (sub_le_sub_left (hμ hw₁_le) _) hcoef_nn)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF₂_ne, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hcoef_nn (sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (by omega))))
    rw [hcard_split, Nat.cast_add]
    calc
      (F₁.card : ℝ) + (F₂.card : ℝ)
          ≤ coef * (μ w₁ - μ k₁) + coef * (μ ⟨n - 1, by omega⟩ - μ w₁) :=
        add_le_add hF₁_bound hF₂_bound
      _ = coef * (μ ⟨n - 1, by omega⟩ - μ k₁) := by ring

private lemma layer_cake_sum_rpow_inv_le {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3)
    {ℐ : Finset (Fin n)} {m : Fin n → ℕ} (hm_pos : ∀ k ∈ ℐ, 1 ≤ m k)
    {A : ℝ} (hA : 0 < A) (hcount : ∀ u : ℝ, 1 ≤ u →
      ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ) ≤ min (n : ℝ) (A * u ^ ((3 : ℝ) / 2))) :
    ∑ k ∈ ℐ, ((m k : ℝ)) ^ (-p / 2) ≤
      (3 / (3 - p)) * (n : ℝ) * (A / (n : ℝ)) ^ (p / 3) := by
  have hp_pos : 0 < p := by linarith
  by_cases hI_empty : ℐ = ∅
  · subst hI_empty; simp only [Finset.sum_empty]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hp3).le) (Nat.cast_nonneg n))
      (Real.rpow_nonneg (div_nonneg hA.le (Nat.cast_nonneg n)) _)
  have hI_ne : ℐ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI_empty
  have hn_nat_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (ℐ.min' hI_ne).2
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat_pos
  let s : ℝ := -p / 2 - 1
  have hs_lt : s < -1 := by dsimp [s]; linarith
  let w : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u ^ s)
  have hterm : ∀ k ∈ ℐ, ENNReal.ofReal ((m k : ℝ) ^ (-p / 2)) =
      ENNReal.ofReal (p / 2) *
        ∫⁻ u in Ioi (0 : ℝ), {u : ℝ | (m k : ℝ) ≤ u}.indicator w u := fun k hk ↦ by
    have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast hm_pos k hk
    have hm_pos_r : (0 : ℝ) < m k := lt_of_lt_of_le zero_lt_one hm1
    have hsplit : ∫⁻ u in Ioi (0 : ℝ), {u : ℝ | (m k : ℝ) ≤ u}.indicator w u =
        ∫⁻ u in Ioi (m k : ℝ), w u := by
      have hset_eq : {u : ℝ | (m k : ℝ) ≤ u} = Ici (m k : ℝ) := rfl
      have hinter_eq : Ici (m k : ℝ) ∩ Ioi (0 : ℝ) = Ici (m k : ℝ) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi, and_iff_left_iff_imp]
        exact fun hu ↦ hm_pos_r.trans_le hu
      rw [hset_eq, setLIntegral_indicator measurableSet_Ici w, hinter_eq,
        ← setLIntegral_congr Ioi_ae_eq_Ici]
    rw [hsplit]
    have hint := TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs_lt hm_pos_r
    have hs1 : s + 1 = -p / 2 := by dsimp [s]; ring
    rw [hs1] at hint
    rw [hint, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hp_pos.ne']
  have hsum_eq : ENNReal.ofReal (∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2)) =
      ENNReal.ofReal (p / 2) * ∫⁻ u in Ioi (0 : ℝ),
        (∑ k ∈ ℐ, {u : ℝ | (m k : ℝ) ≤ u}.indicator w u) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _,
      Finset.sum_congr rfl fun k hk ↦ hterm k hk, ← Finset.mul_sum,
      lintegral_finsetSum ℐ fun k _ ↦ by
        refine Measurable.indicator ?_ (measurableSet_le measurable_const measurable_id)
        exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)]
  have hpt_le : ∀ u ∈ Ioi (0 : ℝ),
      ∑ k ∈ ℐ, {u : ℝ | (m k : ℝ) ≤ u}.indicator w u ≤
        ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) := fun u (hu : 0 < u) ↦ by
    have hcount_u : ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ) ≤
        min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) := by
      by_cases hu1 : 1 ≤ u
      · exact hcount u hu1
      · have hfilt : ℐ.filter (fun k ↦ (m k : ℝ) ≤ u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk
          have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast hm_pos k hk
          linarith
        rw [hfilt, Finset.card_empty, Nat.cast_zero]
        exact le_min hn_real_pos.le (mul_nonneg hA.le (Real.rpow_nonneg hu.le _))
    have hsum_filt : ∑ k ∈ ℐ, {u : ℝ | (m k : ℝ) ≤ u}.indicator w u =
        ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ≥0∞) * w u := by
      have h1 : ∀ k : Fin n, {u : ℝ | (m k : ℝ) ≤ u}.indicator w u =
          if (m k : ℝ) ≤ u then w u else 0 := fun k ↦ by
        simp [Set.indicator_apply]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_filt, show w u = ENNReal.ofReal (u ^ s) from rfl,
      show ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ≥0∞) =
        ENNReal.ofReal ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcount_u (Real.rpow_nonneg hu.le s))
  let u₀ : ℝ := ((n : ℝ) / A) ^ ((2 : ℝ) / 3)
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (div_pos hn_real_pos hA) _
  have hu₀_pow : A * u₀ ^ ((3 : ℝ) / 2) = n := by
    dsimp only [u₀]
    rw [← Real.rpow_mul (div_pos hn_real_pos hA).le]
    norm_num
    field_simp [hA.ne']
  have hrhs_split : ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) ≤
      ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
        (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) := by
    have hsplit_dom : Ioi (0 : ℝ) = Ioo 0 u₀ ∪ Ici u₀ := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hu ↦ (lt_or_ge u u₀).imp (fun hlt ↦ ⟨hu, hlt⟩) id,
        fun h ↦ h.elim And.left (hu₀_pos.trans_le)⟩
    have hint1 : ∫⁻ u in Ioo 0 u₀,
        ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) ≤
        ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2))) := by
      have hle_pt : ∀ u ∈ Ioo 0 u₀,
          ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) ≤
            ENNReal.ofReal A * ENNReal.ofReal (u ^ ((1 - p) / 2)) := fun u hu ↦ by
        rw [← ENNReal.ofReal_mul hA.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul_pow : u ^ ((3 : ℝ) / 2) * u ^ s = u ^ ((1 - p) / 2) := by
          rw [← Real.rpow_add hu.1]; congr 1; dsimp [s]; ring
        calc
          min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s
              ≤ (A * u ^ ((3 : ℝ) / 2)) * u ^ s :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hu.1.le s)
          _ = A * (u ^ ((3 : ℝ) / 2) * u ^ s) := by ring
          _ = A * u ^ ((1 - p) / 2) := by rw [hmul_pow]
      calc
        ∫⁻ u in Ioo 0 u₀, ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s)
            ≤ ∫⁻ u in Ioo 0 u₀, ENNReal.ofReal A * ENNReal.ofReal (u ^ ((1 - p) / 2)) :=
          setLIntegral_mono' measurableSet_Ioo hle_pt
        _ = ENNReal.ofReal A * ∫⁻ u in Ioo 0 u₀, ENNReal.ofReal (u ^ ((1 - p) / 2)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
        _ = ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2))) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hu₀_pos.le,
            show (1 - p) / 2 + 1 = (3 - p) / 2 by ring, ← ENNReal.ofReal_mul hA.le]
    have hint2 : ∫⁻ u in Ici u₀,
        ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) ≤
        ENNReal.ofReal ((n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) := by
      have hle_pt : ∀ u ∈ Ici u₀,
          ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) ≤
            ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (u ^ s) := fun u hu ↦ by
        rw [← ENNReal.ofReal_mul hn_real_pos.le]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg (hu₀_pos.trans_le hu).le s))
      calc
        ∫⁻ u in Ici u₀, ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s)
            ≤ ∫⁻ u in Ici u₀, ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (u ^ s) :=
          setLIntegral_mono' measurableSet_Ici hle_pt
        _ = ENNReal.ofReal (n : ℝ) * ∫⁻ u in Ici u₀, ENNReal.ofReal (u ^ s) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
        _ = ENNReal.ofReal (n : ℝ) * ∫⁻ u in Ioi u₀, ENNReal.ofReal (u ^ s) := by
          rw [setLIntegral_congr Ioi_ae_eq_Ici]
        _ = ENNReal.ofReal ((n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs_lt hu₀_pos,
            show s + 1 = -p / 2 by dsimp [s]; ring, ← ENNReal.ofReal_mul hn_real_pos.le]
          congr 2; field_simp [hp_pos.ne']
    calc
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s)
          ≤ (∫⁻ u in Ioo 0 u₀, ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s)) +
            (∫⁻ u in Ici u₀, ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s)) := by
        rw [hsplit_dom]
        exact lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2))) +
            ENNReal.ofReal ((n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) := add_le_add hint1 hint2
      _ = ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
            (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmain_enn : ENNReal.ofReal (∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2)) ≤
      ENNReal.ofReal ((p / 2) * (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
        (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2)))) := by
    calc
      ENNReal.ofReal (∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2))
          = ENNReal.ofReal (p / 2) * ∫⁻ u in Ioi (0 : ℝ),
              (∑ k ∈ ℐ, {u : ℝ | (m k : ℝ) ≤ u}.indicator w u) := hsum_eq
      _ ≤ ENNReal.ofReal (p / 2) * ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) * u ^ s) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi hpt_le) (by positivity)
      _ ≤ ENNReal.ofReal (p / 2) * ENNReal.ofReal (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
            (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) :=
        mul_le_mul_of_nonneg_left hrhs_split (by positivity)
      _ = ENNReal.ofReal ((p / 2) * (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
            (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_enn
  have hpow1 : A * u₀ ^ ((3 - p) / 2) = (n : ℝ) * (A / (n : ℝ)) ^ (p / 3) := by
    have hsplit : u₀ ^ ((3 - p) / 2) = u₀ ^ ((3 : ℝ) / 2) * u₀ ^ (-p / 2) := by
      rw [← Real.rpow_add hu₀_pos]; congr 1; ring
    have hneg : u₀ ^ (-p / 2) = (A / (n : ℝ)) ^ (p / 3) := by
      dsimp only [u₀]
      rw [← Real.rpow_mul (div_pos hn_real_pos hA).le,
        show ((2 : ℝ) / 3) * (-p / 2) = -(p / 3) by ring,
        Real.rpow_neg (div_pos hn_real_pos hA).le,
        ← Real.inv_rpow (div_pos hn_real_pos hA).le, inv_div]
    rw [hsplit, ← mul_assoc, hu₀_pow, hneg]
  have hpow2 : u₀ ^ (-p / 2) = (A / (n : ℝ)) ^ (p / 3) := by
    dsimp only [u₀]
    rw [← Real.rpow_mul (div_pos hn_real_pos hA).le,
      show ((2 : ℝ) / 3) * (-p / 2) = -(p / 3) by ring,
      Real.rpow_neg (div_pos hn_real_pos hA).le,
      ← Real.inv_rpow (div_pos hn_real_pos hA).le, inv_div]
  have hident : (p / 2) * (A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) +
      (n : ℝ) * (u₀ ^ (-p / 2) / (p / 2))) =
      (3 / (3 - p)) * (n : ℝ) * (A / (n : ℝ)) ^ (p / 3) := by
    rw [show A * (u₀ ^ ((3 - p) / 2) / ((3 - p) / 2)) =
        (A * u₀ ^ ((3 - p) / 2)) / ((3 - p) / 2) by ring,
      hpow1, hpow2]
    field_simp [hp_pos.ne', (show (3 : ℝ) - p ≠ 0 by linarith)]
    ring
  exact hreal_le.trans_eq hident

end GreedyAndLayerCake

/-! ### Zhang (2002) Theorem 2.2(ii) and Squared-$L^2$ Corollary -/

section ZhangTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_rpow_max_zero_isotonicProj_add_sub_le [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) {μ : Fin n → ℝ} (hμ : Monotone μ)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P) (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σ : ℝ} (hσ : 0 < σ) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σ ^ (max p 2)) :
    (1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P ≤
      ((3 / 2 : ℝ) * σ * zhangRiskConst p) ^ p *
        ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σ * zhangRiskConst p)) ^ (p / 3) +
          (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2)) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Bp : ℝ := zhangBlockBaseConst p
  let Cp : ℝ := zhangRiskConst p
  let c₀ : ℝ := 17 * Bp * σ
  have hBp_pos : 0 < Bp := zhangBlockBaseConst_pos p
  have hCp_pos : 0 < Cp := zhangRiskConst_pos p
  have hc₀_pos : 0 < c₀ := by positivity
  let S : Fin n → Finset (Fin n) := fun k ↦
    (Finset.Ici k).filter fun v ↦
      μ v - μ k ≤ c₀ / (((v : ℕ) - (k : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hS_ne : ∀ k : Fin n, (S k).Nonempty := fun k ↦ ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Ici.mpr le_rfl, by simp [hc₀_pos.le]⟩⟩
  let v : Fin n → Fin n := fun k ↦ (S k).max' (hS_ne k)
  let m : Fin n → ℕ := fun k ↦ (v k : ℕ) - (k : ℕ) + 1
  have hv_mem : ∀ k : Fin n, v k ∈ S k := fun k ↦ Finset.max'_mem (S k) (hS_ne k)
  have hv_ge : ∀ k : Fin n, k ≤ v k := fun k ↦ Finset.mem_Ici.mp (Finset.mem_filter.mp (hv_mem k)).1
  have hv_cond : ∀ k : Fin n,
      μ (v k) - μ k ≤ c₀ / (m k : ℝ) ^ (1 / 2 : ℝ) :=
    fun k ↦ (Finset.mem_filter.mp (hv_mem k)).2
  have hm_pos : ∀ k : Fin n, 1 ≤ m k := fun k ↦ Nat.succ_pos _
  have hpt : ∀ k : Fin n,
      ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P ≤
        ((3 / 2 : ℝ) * σ * Cp) ^ p * (m k : ℝ) ^ (-p / 2) := fun k ↦ by
    have htrade := integral_rpow_max_zero_isotonicProj_add_sub_le hp1 hp3 hμ hind hmean hLq
      hσ.le hmom (hv_ge k)
    have hsum_coef : c₀ + Bp * σ = (3 / 2 : ℝ) * σ * Cp := by
      dsimp only [c₀, Cp]; rw [zhangRiskConst_def]; ring
    have hle1 : (∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P) ^ (1 / p) ≤
        ((3 / 2 : ℝ) * σ * Cp) / (m k : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (μ (v k) - μ k) + Bp * σ / (m k : ℝ) ^ (1 / 2 : ℝ) := htrade
        _ ≤ c₀ / (m k : ℝ) ^ (1 / 2 : ℝ) + Bp * σ / (m k : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr; exact hv_cond k
        _ = (c₀ + Bp * σ) / (m k : ℝ) ^ (1 / 2 : ℝ) := by rw [← add_div]
        _ = ((3 / 2 : ℝ) * σ * Cp) / (m k : ℝ) ^ (1 / 2 : ℝ) := by rw [hsum_coef]
    have hlhs_nn : 0 ≤ ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (le_max_right _ _) p
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn (1 / p)) hle1 hp_pos.le
    rw [← Real.rpow_mul hlhs_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg (m k)),
      show (1 / 2 : ℝ) * p = p / 2 by ring, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg (m k))] at hpow
    simpa only [show -(p / 2) = -p / 2 by ring] using hpow
  let ℬ : Finset (Fin n) := Finset.univ.filter fun k ↦ (v k : ℕ) = n - 1
  let ℐ : Finset (Fin n) := Finset.univ.filter fun k ↦ (v k : ℕ) < n - 1
  have hpart_union : ℬ ∪ ℐ = Finset.univ := by
    ext k; simp only [ℬ, ℐ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hpart_disj : Disjoint ℬ ℐ := by
    rw [Finset.disjoint_left]; intro k hkB hkI
    have h1 := (Finset.mem_filter.mp hkB).2
    have h2 := (Finset.mem_filter.mp hkI).2
    omega
  have hB_bound : ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2) ≤
      ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2) := by
    have hinj : ∀ a ∈ ℬ, ∀ b ∈ ℬ, m a = m b → a = b := fun a ha b hb heq ↦ by
      have hva := (Finset.mem_filter.mp ha).2
      have hvb := (Finset.mem_filter.mp hb).2
      have _ha_le : (a : ℕ) ≤ (v a : ℕ) := Fin.le_iff_val_le_val.mp (hv_ge a)
      have hb_le : (b : ℕ) ≤ (v b : ℕ) := Fin.le_iff_val_le_val.mp (hv_ge b)
      exact Fin.ext (by dsimp [m] at heq; omega)
    have hsub : ℬ.image m ⊆ Finset.Icc 1 n := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hkv : (k : ℕ) ≤ (v k : ℕ) := Fin.le_iff_val_le_val.mp (hv_ge k)
      have hvk := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by dsimp [m]; omega⟩
    have hsum_B : ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2) ≤
        ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-p / 2) := by
      calc
        ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2)
            = ∑ j ∈ ℬ.image m, (j : ℝ) ^ (-p / 2) :=
          (Finset.sum_image (f := fun j : ℕ ↦ (j : ℝ) ^ (-p / 2))
            fun a ha b hb hab ↦ hinj a ha b hb hab).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-p / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsum_range : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-p / 2) =
        ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (-p / 2) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    have hterm_int : ∀ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (-p / 2) ≤
        ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), 1 / (max x 1) ^ (p / 2) := fun j _ ↦ by
      have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hint_j : IntervalIntegrable (fun x : ℝ ↦ 1 / (max x 1) ^ (p / 2)) volume
          (j : ℝ) ((j + 1 : ℕ) : ℝ) :=
        (continuous_inv_max_one_rpow (p / 2)).intervalIntegrable _ _
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ((j + 1 : ℕ) : ℝ) ^ (-p / 2)) volume
          (j : ℝ) ((j + 1 : ℕ) : ℝ) := intervalIntegrable_const
      have hconst_eq : ((j + 1 : ℕ) : ℝ) ^ (-p / 2) =
          ∫ _x in (j : ℝ)..((j + 1 : ℕ) : ℝ), ((j + 1 : ℕ) : ℝ) ^ (-p / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [hconst_eq]
      refine intervalIntegral.integral_mono_on hj_le hconst_int hint_j fun x hx ↦ ?_
      have hx_le : max x 1 ≤ ((j + 1 : ℕ) : ℝ) := max_le hx.2 (by exact_mod_cast Nat.succ_pos j)
      have hpow_le : (max x 1) ^ (p / 2) ≤ ((j + 1 : ℕ) : ℝ) ^ (p / 2) :=
        Real.rpow_le_rpow (max_one_pos x).le hx_le (by positivity)
      rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (max_one_pos x) _) hpow_le
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ))
      (f := fun x : ℝ ↦ 1 / (max x 1) ^ (p / 2)) (μ := volume) (n := n) fun k _ ↦
      (continuous_inv_max_one_rpow (p / 2)).intervalIntegrable _ _
    simp only [Nat.cast_zero] at hsum_adj
    exact hsum_B.trans (hsum_range.trans_le ((Finset.sum_le_sum hterm_int).trans_eq hsum_adj))
  have hI_bound : (1 / (n : ℝ)) * ∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2) ≤
      (3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / ((n : ℝ) * σ * Cp)) ^ (p / 3) := by
    let V : ℝ := μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩
    have hV_nn : 0 ≤ V := sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    by_cases hV0 : V = 0
    · have hℐ_empty : ℐ = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _
        have hv_last : ⟨n - 1, by omega⟩ ∈ S k := Finset.mem_filter.mpr
          ⟨Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega)), by
            have h1 : μ k ≤ μ ⟨n - 1, by omega⟩ := hμ (Fin.mk_le_mk.mpr (by omega))
            have h2 : μ ⟨0, hn⟩ ≤ μ k := hμ (Fin.mk_le_mk.mpr (Nat.zero_le _))
            have hdiff0 : μ ⟨n - 1, by omega⟩ - μ k = 0 := by linarith
            rw [hdiff0]; positivity⟩
        have hle1 := Finset.le_max' (S k) ⟨n - 1, by omega⟩ hv_last
        have hle2 : (v k : ℕ) ≤ n - 1 := by have := (v k).2; omega
        have heq : (v k : ℕ) = n - 1 := le_antisymm hle2 hle1
        omega
      rw [hℐ_empty, Finset.sum_empty, mul_zero,
        show μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ = V from rfl, hV0, zero_div,
        Real.zero_rpow (by positivity), mul_zero]
    · have _hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      let A : ℝ := Real.sqrt 2 * V / c₀
      have hA_pos : 0 < A := by positivity
      have hv_lt : ∀ k ∈ ℐ, (v k : ℕ) + 1 < n := fun k hk ↦ by
        have := (Finset.mem_filter.mp hk).2; omega
      have hjump : ∀ k (hk : k ∈ ℐ),
          c₀ / (((v k : ℕ) - (k : ℕ) + 1 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) <
            μ ⟨(v k : ℕ) + 1, hv_lt k hk⟩ - μ k := fun k hk ↦ by
        by_contra hle; push Not at hle
        have hkv_val : (k : ℕ) ≤ (v k : ℕ) := Fin.le_iff_val_le_val.mp (hv_ge k)
        have heq_sub : ((⟨(v k : ℕ) + 1, hv_lt k hk⟩ : Fin n) : ℕ) - (k : ℕ) + 1 =
            (v k : ℕ) - (k : ℕ) + 1 + 1 := by
          simp only; omega
        have hw_mem : ⟨(v k : ℕ) + 1, hv_lt k hk⟩ ∈ S k := Finset.mem_filter.mpr
          ⟨Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Nat.le_succ_of_le hkv_val)),
           by simpa only [heq_sub] using hle⟩
        have hle_max := Finset.le_max' (S k) ⟨(v k : ℕ) + 1, hv_lt k hk⟩ hw_mem
        change (v k : ℕ) + 1 ≤ (v k : ℕ) at hle_max; omega
      have hcount : ∀ u : ℝ, 1 ≤ u →
          ((ℐ.filter fun k ↦ (m k : ℝ) ≤ u).card : ℝ) ≤ min (n : ℝ) (A * u ^ ((3 : ℝ) / 2)) :=
        fun u hu ↦ by
          set F := ℐ.filter fun k ↦ (m k : ℝ) ≤ u
          refine le_min ?_ ?_
          · exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
          · by_cases hFne : F.Nonempty
            · have hg := greedy_interior_card_le hμ (fun k _ ↦ hv_ge k)
                (fun k hk ↦ hv_lt k (Finset.mem_filter.mp hk).1) hc₀_pos
                (zero_le_one.trans hu) (fun k hk ↦ hjump k (Finset.mem_filter.mp hk).1)
                (fun k hk ↦ (Finset.mem_filter.mp hk).2) hn (Finset.Subset.rfl) hFne
              have hV_ge : μ ⟨n - 1, by omega⟩ - μ (F.min' hFne) ≤ V :=
                sub_le_sub_left (hμ (Fin.mk_le_mk.mpr (Nat.zero_le _))) _
              have hA_eq : A * u ^ ((3 : ℝ) / 2) = (Real.sqrt 2 * u ^ ((3 : ℝ) / 2) / c₀) * V := by
                dsimp only [A]; ring
              rw [hA_eq]
              exact hg.trans (mul_le_mul_of_nonneg_left hV_ge (by positivity))
            · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
              positivity
      have hcake := layer_cake_sum_rpow_inv_le hp1 hp3 (fun k _ ↦ hm_pos k) hA_pos hcount
      have hdiv : (1 / (n : ℝ)) * ∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2) ≤
          (3 / (3 - p)) * (A / (n : ℝ)) ^ (p / 3) := by
        calc
          (1 / (n : ℝ)) * ∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2)
              ≤ (1 / (n : ℝ)) * ((3 / (3 - p)) * (n : ℝ) * (A / (n : ℝ)) ^ (p / 3)) :=
            mul_le_mul_of_nonneg_left hcake (by positivity)
          _ = (3 / (3 - p)) * (A / (n : ℝ)) ^ (p / 3) := by field_simp [hn_pos.ne']
      have hsqrt2 : Real.sqrt 2 ≤ 17 / 12 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hA_le : A / (n : ℝ) ≤ V / ((n : ℝ) * σ * Cp) := by
        have h1 : Real.sqrt 2 / c₀ ≤ 1 / (σ * Cp) := by
          have hc₀_eq : c₀ = (17 / 12 : ℝ) * (σ * Cp) := by
            dsimp only [c₀, Cp]; rw [zhangRiskConst_def]; ring
          rw [hc₀_eq, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hsqrt2 (mul_pos hσ hCp_pos).le]
        calc
          A / (n : ℝ) = (V / (n : ℝ)) * (Real.sqrt 2 / c₀) := by dsimp only [A]; ring
          _ ≤ (V / (n : ℝ)) * (1 / (σ * Cp)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = V / ((n : ℝ) * σ * Cp) := by ring
      have hpow_le : (A / (n : ℝ)) ^ (p / 3) ≤ (V / ((n : ℝ) * σ * Cp)) ^ (p / 3) :=
        Real.rpow_le_rpow (by positivity) hA_le (by positivity)
      exact hdiv.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hsum_all : ∑ k : Fin n,
      ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P ≤
      ((3 / 2 : ℝ) * σ * Cp) ^ p *
        (∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2) + ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2)) := by
    calc
      ∑ k : Fin n, ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P
          ≤ ∑ k : Fin n, ((3 / 2 : ℝ) * σ * Cp) ^ p * (m k : ℝ) ^ (-p / 2) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ((3 / 2 : ℝ) * σ * Cp) ^ p * ∑ k : Fin n, (m k : ℝ) ^ (-p / 2) := by
        rw [Finset.mul_sum]
      _ = ((3 / 2 : ℝ) * σ * Cp) ^ p *
          (∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2) + ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2)) := by
        rw [← hpart_union, Finset.sum_union hpart_disj, add_comm]
  calc
    (1 / (n : ℝ)) * ∑ k : Fin n,
        ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P
        ≤ ((3 / 2 : ℝ) * σ * Cp) ^ p *
            ((1 / (n : ℝ)) * ∑ k ∈ ℐ, (m k : ℝ) ^ (-p / 2) +
              (1 / (n : ℝ)) * ∑ k ∈ ℬ, (m k : ℝ) ^ (-p / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 1 / (n : ℝ))
      exact h1.trans_eq (by ring)
    _ ≤ ((3 / 2 : ℝ) * σ * Cp) ^ p *
          ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / ((n : ℝ) * σ * Cp)) ^ (p / 3) +
            (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hI_bound (mul_le_mul_of_nonneg_left hB_bound (by positivity))) (by positivity)

private lemma rpow_pos_plus_neg_empiricalRisk [IsProbabilityMeasure P] {n : ℕ} (_hn : 0 < n)
    {p : ℝ} (hp1 : 1 ≤ p) {μ : Fin n → ℝ} (hμ : Monotone μ)
    {δ : Fin n → Ω → ℝ} (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P) :
    (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P =
      (1 / (n : ℝ)) * ∑ k : Fin n,
        ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P +
      (1 / (n : ℝ)) * ∑ k : Fin n,
        ∫ ω, (max (isotonicProj (fun j ↦ (-μ (Fin.rev j)) + (-δ (Fin.rev j) ω)) k -
          (-μ (Fin.rev k))) 0) ^ p ∂P := by
  have hp_pos : 0 < p := by linarith
  have hneg_mono : Monotone (fun j : Fin n ↦ -μ (Fin.rev j)) := fun a b hab ↦
    neg_le_neg (hμ (Fin.rev_le_rev.mpr hab))
  have hneg_Lq : ∀ i : Fin n, MemLp (fun ω ↦ -δ (Fin.rev i) ω) (ENNReal.ofReal (max p 2)) P :=
    fun i ↦ (hLq (Fin.rev i)).neg
  have hterm : ∀ k : Fin n,
      ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P =
        ∫ ω, (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p ∂P +
          ∫ ω, (max (μ k - isotonicProj (fun j ↦ μ j + δ j ω) k) 0) ^ p ∂P := fun k ↦ by
    have h1 := (integrable_pos_error_rpow hμ hp1 hLq k).2
    have h2' := (integrable_pos_error_rpow hneg_mono hp1 hneg_Lq (Fin.rev k)).2
    have h2 : Integrable (fun ω ↦ (max (μ k - isotonicProj (fun j ↦ μ j + δ j ω) k) 0) ^ p) P := by
      have heq : (fun ω ↦ (max (μ k - isotonicProj (fun j ↦ μ j + δ j ω) k) 0) ^ p) =
          fun ω ↦ (max (isotonicProj (fun j ↦ (-μ (Fin.rev j)) + (-δ (Fin.rev j) ω))
            (Fin.rev k) - (-μ (Fin.rev (Fin.rev k)))) 0) ^ p := by
        ext ω
        have hrev := isotonicProj_neg_rev (fun j ↦ μ j + δ j ω) (Fin.rev k)
        have hvec : (fun j ↦ -μ (Fin.rev j) + -δ (Fin.rev j) ω) =
            fun j ↦ -(μ (Fin.rev j) + δ (Fin.rev j) ω) := funext fun j ↦ by ring
        rw [hvec, hrev, Fin.rev_rev]; congr 2; ring
      exact heq ▸ h2'
    have hsplit : ∀ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p =
        (max (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) 0) ^ p +
          (max (μ k - isotonicProj (fun j ↦ μ j + δ j ω) k) 0) ^ p := fun ω ↦ by
      simpa only [neg_sub] using
        rpow_abs_eq_pos_add_neg hp_pos (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k)
    simp_rw [hsplit]
    exact integral_add h1 h2
  have hrev_sum : ∑ k : Fin n, ∫ ω, (max (μ k - isotonicProj (fun j ↦ μ j + δ j ω) k) 0) ^ p ∂P =
      ∑ k : Fin n, ∫ ω, (max (isotonicProj (fun j ↦ (-μ (Fin.rev j)) + (-δ (Fin.rev j) ω)) k -
        (-μ (Fin.rev k))) 0) ^ p ∂P := by
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
    congr 1; ext ω
    have hrev := isotonicProj_neg_rev (fun j ↦ μ j + δ j ω) k
    have hvec : (fun j ↦ -μ (Fin.rev j) + -δ (Fin.rev j) ω) =
        fun j ↦ -(μ (Fin.rev j) + δ (Fin.rev j) ω) := funext fun j ↦ by ring
    rw [hvec, hrev]; simp only [Fin.revPerm_apply]; congr 2; ring
  simp_rw [hterm, Finset.sum_add_distrib, hrev_sum, mul_add]

/-- **Global $L^p$ stability bound** ($1 \le p < 3$) for isotonic regression under independent
mean-zero noise with $\mathbb{E}[|\delta_i|^{\max(p, 2)}] \le \sigma_p^{\max(p, 2)}$ (valid for
all $\sigma_p \ge 0$):
$$
\Bigl(\frac{1}{n}\sum_{k} \mathbb{E}\bigl[|\hat{Y}_k - \mu_k|^p\bigr]\Bigr)^{1/p}
\le 2^{1/p} \sigma_p C_p.
$$ -/
theorem zhang_isotonic_global_rpow_risk_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) {μ : Fin n → ℝ} (hμ : Monotone μ)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P) (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σp : ℝ} (hσp : 0 ≤ σp) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σp ^ (max p 2)) :
    ((1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * σp * zhangRiskConst p := by
  have hp_pos : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_pos : 0 < zhangRiskConst p := zhangRiskConst_pos p
  have hC_nn : 0 ≤ zhangRiskConst p := hC_pos.le
  have hpos_part : ∀ {μ' : Fin n → ℝ} (_hμ' : Monotone μ') {δ' : Fin n → Ω → ℝ}
      (_hind' : iIndepFun δ' P) (_hmean' : ∀ i, ∫ ω, δ' i ω ∂P = 0)
      (_hLq' : ∀ i, MemLp (δ' i) (ENNReal.ofReal (max p 2)) P)
      (_hmom' : ∀ i, ∫ ω, |δ' i ω| ^ (max p 2) ∂P ≤ σp ^ (max p 2)),
      (1 / (n : ℝ)) * ∑ k : Fin n,
          ∫ ω, (max (isotonicProj (fun j ↦ μ' j + δ' j ω) k - μ' k) 0) ^ p ∂P ≤
        (σp * zhangRiskConst p) ^ p := by
    intro μ' hμ' δ' hind' hmean' hLq' hmom'
    have hpt : ∀ k : Fin n,
        ∫ ω, (max (isotonicProj (fun j ↦ μ' j + δ' j ω) k - μ' k) 0) ^ p ∂P ≤
          (σp * zhangRiskConst p) ^ p := fun k ↦ by
      have htrade := integral_rpow_max_zero_isotonicProj_add_sub_le hp1 hp3 hμ' hind' hmean'
        hLq' hσp hmom' (le_refl k)
      simp only [sub_self, Nat.sub_self, zero_add, Nat.cast_one, Real.one_rpow, div_one,
        zero_add] at htrade
      have hBp_le : zhangBlockBaseConst p * σp ≤ σp * zhangRiskConst p := by
        rw [zhangRiskConst_def]; nlinarith [zhangBlockBaseConst_pos p]
      have hlhs_nn : 0 ≤ ∫ ω, (max (isotonicProj (fun j ↦ μ' j + δ' j ω) k - μ' k) 0) ^ p ∂P :=
        integral_nonneg fun ω ↦ Real.rpow_nonneg (le_max_right _ _) p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn (1 / p))
        (htrade.trans hBp_le) hp_pos.le
      rwa [← Real.rpow_mul hlhs_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    calc
      (1 / (n : ℝ)) * ∑ k : Fin n,
          ∫ ω, (max (isotonicProj (fun j ↦ μ' j + δ' j ω) k - μ' k) 0) ^ p ∂P
          ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, (σp * zhangRiskConst p) ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity)
      _ = (σp * zhangRiskConst p) ^ p := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  let μ' : Fin n → ℝ := fun j ↦ -μ (Fin.rev j)
  let δ' : Fin n → Ω → ℝ := fun j ω ↦ -δ (Fin.rev j) ω
  have hμ' : Monotone μ' := fun a b hab ↦ neg_le_neg (hμ (Fin.rev_le_rev.mpr hab))
  have hind' : iIndepFun δ' P :=
    (hind.precomp Fin.rev_involutive.injective).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hmean' : ∀ j, ∫ ω, δ' j ω ∂P = 0 := fun j ↦ by
    dsimp only [δ']; rw [integral_neg, hmean (Fin.rev j), neg_zero]
  have hLq' : ∀ j, MemLp (δ' j) (ENNReal.ofReal (max p 2)) P := fun j ↦ (hLq (Fin.rev j)).neg
  have hmom' : ∀ j, ∫ ω, |δ' j ω| ^ (max p 2) ∂P ≤ σp ^ (max p 2) := fun j ↦ by
    dsimp only [δ']; simpa only [abs_neg] using hmom (Fin.rev j)
  have hsum_le :
      (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P ≤
        2 * (σp * zhangRiskConst p) ^ p := by
    rw [rpow_pos_plus_neg_empiricalRisk hn hp1 hμ hLq]
    linarith [hpos_part hμ hind hmean hLq hmom, hpos_part hμ' hind' hmean' hLq' hmom']
  have hlhs_nn : 0 ≤ (1 / (n : ℝ)) *
      ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hpow := Real.rpow_le_rpow hlhs_nn hsum_le (by positivity : 0 ≤ 1 / p)
  have hrhs_eq : (2 * (σp * zhangRiskConst p) ^ p) ^ (1 / p) =
      (2 : ℝ) ^ (1 / p) * σp * zhangRiskConst p := by
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (mul_nonneg hσp hC_nn) p),
      ← Real.rpow_mul (mul_nonneg hσp hC_nn), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one, mul_assoc]
  exact hpow.trans_eq hrhs_eq

/-- **Zhang (2002), Theorem 2.2(ii)**: finite-sample $L^p$ risk bound for isotonic regression under
independent mean-zero noise ($\mathbb{E}[\delta_i] = 0$,
$\mathbb{E}[|\delta_i|^{\max(p, 2)}] \le \sigma_p^{\max(p, 2)}$) for all $1 \le p < 3$ and
$0 < \sigma_p$:
$$
R_{n, p}(\mu) \le 2^{1/p} \sigma_p C_p \min\biggl\{1,\;
  \frac{3}{2}\Bigl(\frac{3}{3 - p}\Bigl(\frac{\mu_{n-1} - \mu_0}{n \sigma_p C_p}\Bigr)^{p/3}
  + \frac{1}{n}\int_0^n \frac{dx}{\max(x, 1)^{p/2}}\Bigr)^{1/p}\biggr\}.
$$ -/
theorem zhang_isotonic_rpow_risk_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) {μ : Fin n → ℝ} (hμ : Monotone μ)
    {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P) (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0)
    (hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max p 2)) P)
    {σp : ℝ} (hσp : 0 < σp) (hmom : ∀ i, ∫ ω, |δ i ω| ^ (max p 2) ∂P ≤ σp ^ (max p 2)) :
    ((1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p) * σp * zhangRiskConst p *
        min 1 ((3 / 2 : ℝ) * ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σp * zhangRiskConst p)) ^ (p / 3) +
          (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2)) ^ (1 / p)) := by
  have hp_pos : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_pos : 0 < zhangRiskConst p := zhangRiskConst_pos p
  have hC_nn : 0 ≤ zhangRiskConst p := hC_pos.le
  rw [mul_min_of_nonneg _ _ (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hσp.le) hC_nn)]
  refine le_min ?_ ?_
  · simpa only [mul_one] using
      zhang_isotonic_global_rpow_risk_le hn hp1 hp3 hμ hind hmean hLq hσp.le hmom
  · let μ' : Fin n → ℝ := fun j ↦ -μ (Fin.rev j)
    let δ' : Fin n → Ω → ℝ := fun j ω ↦ -δ (Fin.rev j) ω
    have hμ' : Monotone μ' := fun a b hab ↦ neg_le_neg (hμ (Fin.rev_le_rev.mpr hab))
    have hind' : iIndepFun δ' P :=
      (hind.precomp Fin.rev_involutive.injective).comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hmean' : ∀ j, ∫ ω, δ' j ω ∂P = 0 := fun j ↦ by
      dsimp only [δ']; rw [integral_neg, hmean (Fin.rev j), neg_zero]
    have hLq' : ∀ j, MemLp (δ' j) (ENNReal.ofReal (max p 2)) P := fun j ↦ (hLq (Fin.rev j)).neg
    have hmom' : ∀ j, ∫ ω, |δ' j ω| ^ (max p 2) ∂P ≤ σp ^ (max p 2) := fun j ↦ by
      dsimp only [δ']; simpa only [abs_neg] using hmom (Fin.rev j)
    have hplus := sum_rpow_max_zero_isotonicProj_add_sub_le hn hp1 hp3 hμ hind hmean hLq hσp hmom
    have hminus := sum_rpow_max_zero_isotonicProj_add_sub_le hn hp1 hp3 hμ' hind' hmean' hLq'
      hσp hmom'
    have hV_eq : μ' ⟨n - 1, by omega⟩ - μ' ⟨0, hn⟩ = μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ := by
      dsimp only [μ']
      have hrev0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp
      have hrev1 : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := by ext; simp; omega
      rw [hrev0, hrev1]; ring
    rw [hV_eq] at hminus
    have hsum_le :
        (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P ≤
          2 * ((3 / 2 : ℝ) * σp * zhangRiskConst p) ^ p *
            ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
                ((n : ℝ) * σp * zhangRiskConst p)) ^ (p / 3) +
              (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2)) := by
      rw [rpow_pos_plus_neg_empiricalRisk hn hp1 hμ hLq]
      linarith
    have hlhs_nn : 0 ≤ (1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ p ∂P :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hpow := Real.rpow_le_rpow hlhs_nn hsum_le (by positivity : 0 ≤ 1 / p)
    have hV_nn : 0 ≤ μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ :=
      sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2) :=
      intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun x _ ↦
        div_nonneg zero_le_one (Real.rpow_nonneg (max_one_pos x).le _)
    have hbr_nn : 0 ≤ (3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
        ((n : ℝ) * σp * zhangRiskConst p)) ^ (p / 3) +
        (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2) :=
      add_nonneg
        (mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hp3).le)
          (Real.rpow_nonneg (div_nonneg hV_nn (mul_nonneg (mul_nonneg hn_pos.le hσp.le) hC_nn)) _))
        (mul_nonneg (by positivity) hint_nn)
    have hcoef_nn : 0 ≤ (3 / 2 : ℝ) * σp * zhangRiskConst p :=
      mul_nonneg (mul_nonneg (by norm_num) hσp.le) hC_nn
    have hrhs_eq : (2 * ((3 / 2 : ℝ) * σp * zhangRiskConst p) ^ p *
        ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σp * zhangRiskConst p)) ^ (p / 3) +
          (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2))) ^ (1 / p) =
        (2 : ℝ) ^ (1 / p) * σp * zhangRiskConst p *
          ((3 / 2 : ℝ) * ((3 / (3 - p)) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
              ((n : ℝ) * σp * zhangRiskConst p)) ^ (p / 3) +
            (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..(n : ℝ), 1 / (max x 1) ^ (p / 2)) ^ (1 / p)) := by
      rw [Real.mul_rpow (mul_nonneg zero_le_two (Real.rpow_nonneg hcoef_nn p)) hbr_nn,
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hcoef_nn p),
        ← Real.rpow_mul hcoef_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      ring
    exact hpow.trans_eq hrhs_eq

/-- **Direct squared-$L^2$ risk bound for isotonic regression** (Zhang 2002, $p = 2$ with
$C_2 = \mathrm{zhangRiskConst}\, 2 = 384$), valid for any upper bound $V_0 \ge \mu_{n-1} - \mu_0$
and any $\sigma_2 \ge 0$. -/
theorem zhang_isotonic_sq_risk_le_direct [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {μ : Fin n → ℝ} (hμ : Monotone μ) {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0) (hL2 : ∀ i, MemLp (δ i) 2 P)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (hvar : ∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ σ₂ ^ 2)
    {V₀ : ℝ} (hV₀ : μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ ≤ V₀) :
    (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) ^ 2 ∂P ≤
      min (2 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2)
        ((27 / 2 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) +
          (9 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 / (2 * (n : ℝ))) * (1 + Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLq2 : ∀ i, MemLp (δ i) (ENNReal.ofReal 2) P := fun i ↦ by
    simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using hL2 i
  have hLq : ∀ i, MemLp (δ i) (ENNReal.ofReal (max (2 : ℝ) 2)) P := fun i ↦ by
    simpa only [max_self] using hLq2 i
  have hmom : ∀ i, ∫ ω, |δ i ω| ^ (max (2 : ℝ) 2) ∂P ≤ σ₂ ^ (max (2 : ℝ) 2) := fun i ↦ by
    simpa only [max_self, Real.rpow_two, sq_abs] using hvar i
  have hV_nn : 0 ≤ μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ :=
    sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hC₂_pos : 0 < zhangRiskConst 2 := zhangRiskConst_pos 2
  have hsq_eq :
      (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) ^ 2 ∂P =
        (1 / (n : ℝ)) *
          ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ (2 : ℝ) ∂P := by
    congr 2; ext k; congr 1; ext ω; rw [Real.rpow_two, sq_abs]
  rcases hσ₂.eq_or_lt with rfl | hσ₂_pos
  · have hzero := (isotonicProj_add_ae_eq_of_sigma_zero hμ (by norm_num : (0 : ℝ) < 2) hLq2
      (by simpa [max_self] using hmom)).2
    have hsum0 : (1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) ^ 2 ∂P = 0 := by
      rw [hsq_eq]; simp_rw [hzero _ 2 two_pos, Finset.sum_const_zero, mul_zero]
    rw [hsum0]
    simp [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
  · have hzhang := zhang_isotonic_rpow_risk_le hn (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) < 3) hμ hind hmean hLq hσ₂_pos hmom
    rw [show (3 : ℝ) - 2 = 1 by norm_num, div_one, show (2 : ℝ) / 2 = 1 by norm_num] at hzhang
    simp_rw [Real.rpow_one] at hzhang
    rw [intervalIntegral_inv_max_one_eq hn] at hzhang
    have hlhs_nn : 0 ≤ (1 / (n : ℝ)) *
        ∑ k : Fin n, ∫ ω, |isotonicProj (fun j ↦ μ j + δ j ω) k - μ k| ^ (2 : ℝ) ∂P :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) 2)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nn _) hzhang 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlhs_nn,
      show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      mul_pow, mul_assoc ((2 : ℝ) ^ (1 / (2 : ℝ))) σ₂ (zhangRiskConst 2), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul zero_le_two,
      show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, ← hsq_eq] at hsq
    have hrhs_nn : 0 ≤ (3 / 2 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
        ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
        (1 / (n : ℝ)) * (1 + Real.log (n : ℝ))) ^ (1 / (2 : ℝ)) := by positivity
    have hmin_sq : (min 1 ((3 / 2 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
        ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
        (1 / (n : ℝ)) * (1 + Real.log (n : ℝ))) ^ (1 / (2 : ℝ)))) ^ 2 =
        min 1 ((9 / 4 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
          ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
          (1 / (n : ℝ)) * (1 + Real.log (n : ℝ)))) := by
      have harg_nn : 0 ≤ 3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
          ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
          (1 / (n : ℝ)) * (1 + Real.log (n : ℝ)) := by positivity
      have hpow_min :
          min (1 : ℝ) ((3 / 2 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
            (1 / (n : ℝ)) * (1 + Real.log (n : ℝ))) ^ (1 / (2 : ℝ))) ^ 2 =
          min ((1 : ℝ) ^ 2) (((3 / 2 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
            (1 / (n : ℝ)) * (1 + Real.log (n : ℝ))) ^ (1 / (2 : ℝ))) ^ 2) :=
        MonotoneOn.map_min (s := Set.Ici (0 : ℝ)) (f := fun t : ℝ ↦ t ^ 2)
          (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2) (Set.mem_Ici.mpr zero_le_one)
          (Set.mem_Ici.mpr hrhs_nn)
      rw [hpow_min, one_pow, mul_pow, ← Real.rpow_natCast (_ ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul harg_nn, show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        show ((3 / 2 : ℝ)) ^ 2 = 9 / 4 by norm_num]
    rw [hmin_sq, mul_pow σ₂ (zhangRiskConst 2),
      mul_min_of_nonneg _ _ (by positivity), mul_one] at hsq
    have hsimp :
        (2 : ℝ) * (σ₂ ^ 2 * (zhangRiskConst 2) ^ 2) *
          ((9 / 4 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
              ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3) +
            (1 / (n : ℝ)) * (1 + Real.log (n : ℝ)))) ≤
        (27 / 2 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) +
          (9 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 / (2 * (n : ℝ))) * (1 + Real.log (n : ℝ)) := by
      have hsplit1 : (2 : ℝ) * (σ₂ ^ 2 * (zhangRiskConst 2) ^ 2) *
          ((9 / 4 : ℝ) * (3 * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) /
            ((n : ℝ) * σ₂ * zhangRiskConst 2)) ^ ((2 : ℝ) / 3))) =
          (27 / 2 : ℝ) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) ^ ((2 : ℝ) / 3) *
            (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) := by
        have hsc : 0 < σ₂ * zhangRiskConst 2 := mul_pos hσ₂_pos hC₂_pos
        rw [show (μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / ((n : ℝ) * σ₂ * zhangRiskConst 2) =
            ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) / (σ₂ * zhangRiskConst 2) by ring,
          Real.div_rpow (div_nonneg hV_nn hn_pos.le) hsc.le,
          show σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 = (σ₂ * zhangRiskConst 2) ^ (2 : ℝ) by
            rw [Real.rpow_two]; ring]
        calc
          (2 : ℝ) * (σ₂ * zhangRiskConst 2) ^ (2 : ℝ) * ((9 / 4 : ℝ) * (3 *
              (((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) ^ ((2 : ℝ) / 3) /
                (σ₂ * zhangRiskConst 2) ^ ((2 : ℝ) / 3))))
              = (27 / 2 : ℝ) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) ^ ((2 : ℝ) / 3) *
                  ((σ₂ * zhangRiskConst 2) ^ (2 : ℝ) / (σ₂ * zhangRiskConst 2) ^ ((2 : ℝ) / 3)) :=
            by ring
          _ = (27 / 2 : ℝ) * ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) ^ ((2 : ℝ) / 3) *
                (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_sub hsc]; congr 3; ring
      have hsplit2 : (2 : ℝ) * (σ₂ ^ 2 * (zhangRiskConst 2) ^ 2) *
          ((9 / 4 : ℝ) * ((1 / (n : ℝ)) * (1 + Real.log (n : ℝ)))) =
          (9 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 / (2 * (n : ℝ))) * (1 + Real.log (n : ℝ)) := by ring
      have hV_rpow_le : ((μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩) / (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
          (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (div_nonneg hV_nn hn_pos.le)
          (div_le_div_of_nonneg_right hV₀ hn_pos.le) (by positivity)
      rw [mul_add (9 / 4 : ℝ), mul_add, hsplit1, hsplit2]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV_rpow_le (by norm_num : (0 : ℝ) ≤ 27 / 2))
          (Real.rpow_nonneg (mul_pos hσ₂_pos hC₂_pos).le _))
        le_rfl
    exact hsq.trans (min_le_min (by linarith) hsimp)

/-- **Rescaled squared-$L^2$ risk bound for isotonic regression** (Zhang 2002, $p = 2$ with
$\tilde{C}_2 = \mathrm{zhangRiskL2Const} = 768$), matching
$$
\frac{1}{n}\sum_{k=0}^{n-1}\mathbb{E}[(\hat{Y}_k - \mu_k)^2]
\le \min\biggl\{2 \sigma_2^2 \tilde{C}_2^2,\;
  \frac{27}{4}\Bigl(\frac{V_0}{n}\Bigr)^{2/3} (\sigma_2 \tilde{C}_2)^{4/3}
  + \frac{2 \sigma_2^2 \tilde{C}_2^2}{n}(1 + \log n)\biggr\}
$$
for all monotone $\mu$, $V_0 \ge \mu_{n-1} - \mu_0$, and independent centered noise with
$\mathbb{E}[\delta_i^2] \le \sigma_2^2$ ($\sigma_2 \ge 0$). -/
theorem zhang_isotonic_sq_risk_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {μ : Fin n → ℝ} (hμ : Monotone μ) {δ : Fin n → Ω → ℝ} (hind : iIndepFun δ P)
    (hmean : ∀ i, ∫ ω, δ i ω ∂P = 0) (hL2 : ∀ i, MemLp (δ i) 2 P)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (hvar : ∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ σ₂ ^ 2)
    {V₀ : ℝ} (hV₀ : μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ ≤ V₀) :
    (1 / (n : ℝ)) * ∑ k : Fin n, ∫ ω, (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) ^ 2 ∂P ≤
      min (2 * σ₂ ^ 2 * zhangRiskL2Const ^ 2)
        ((27 / 4 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskL2Const) ^ ((4 : ℝ) / 3) +
          (2 * σ₂ ^ 2 * zhangRiskL2Const ^ 2 / (n : ℝ)) * (1 + Real.log (n : ℝ))) := by
  have hV_nn : 0 ≤ μ ⟨n - 1, by omega⟩ - μ ⟨0, hn⟩ :=
    sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hV₀_nn : 0 ≤ V₀ := hV_nn.trans hV₀
  have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hdirect := zhang_isotonic_sq_risk_le_direct hn hμ hind hmean hL2 hσ₂ hvar hV₀
  have hC_eq : zhangRiskL2Const = 2 * zhangRiskConst 2 := zhangRiskL2Const_def
  have hC₂_nn : 0 ≤ zhangRiskConst 2 := (zhangRiskConst_pos 2).le
  have h1 : 2 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 ≤ 2 * σ₂ ^ 2 * zhangRiskL2Const ^ 2 := by
    rw [hC_eq]; nlinarith [sq_nonneg σ₂, sq_nonneg (zhangRiskConst 2)]
  have h2a :
      (27 / 2 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) ≤
      (27 / 4 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskL2Const) ^ ((4 : ℝ) / 3) := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 4 / 3)
    have h43 : (σ₂ * zhangRiskL2Const) ^ ((4 : ℝ) / 3) =
        (2 : ℝ) ^ ((4 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3) := by
      rw [hC_eq, show σ₂ * (2 * zhangRiskConst 2) = 2 * (σ₂ * zhangRiskConst 2) by ring,
        Real.mul_rpow zero_le_two (mul_nonneg hσ₂ hC₂_nn)]
    rw [h43]
    calc
      (27 / 2 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3)
          = (27 / 4 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) *
              (2 * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3)) := by ring
      _ ≤ (27 / 4 : ℝ) * (V₀ / (n : ℝ)) ^ ((2 : ℝ) / 3) *
            ((2 : ℝ) ^ ((4 : ℝ) / 3) * (σ₂ * zhangRiskConst 2) ^ ((4 : ℝ) / 3)) := by
        gcongr
  have h2b : (9 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 / (2 * (n : ℝ))) * (1 + Real.log (n : ℝ)) ≤
      (2 * σ₂ ^ 2 * zhangRiskL2Const ^ 2 / (n : ℝ)) * (1 + Real.log (n : ℝ)) := by
    rw [hC_eq, show 2 * σ₂ ^ 2 * (2 * zhangRiskConst 2) ^ 2 / (n : ℝ) =
      16 * σ₂ ^ 2 * (zhangRiskConst 2) ^ 2 / (2 * (n : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hlog_nn
    nlinarith [sq_nonneg σ₂, sq_nonneg (zhangRiskConst 2)]
  exact hdirect.trans (min_le_min h1 (add_le_add h2a h2b))

end ZhangTheorem

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2 → ℝ` with i.i.d. symmetric Rademacher noise
(`±1`, variance `1`) and strictly increasing signal `μ = ![0, 1]`, checking all hypotheses and the
conclusion of `zhang_isotonic_sq_risk_le`. -/
private theorem zhang_isotonic_sq_risk_le_witness_fin2 :
    let P : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨1 / 2, by norm_num⟩
    let μ : Fin 2 → ℝ := ![0, 1]
    let δ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ Monotone μ ∧ iIndepFun δ P ∧
      (∀ i, ∫ ω, δ i ω ∂P = 0) ∧ (∀ i, MemLp (δ i) 2 P) ∧
      (∀ i, ∫ ω, (δ i ω) ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      (1 / (2 : ℝ)) * ∑ k : Fin 2, ∫ ω, (isotonicProj (fun j ↦ μ j + δ j ω) k - μ k) ^ 2 ∂P ≤
        min (2 * (1 : ℝ) ^ 2 * zhangRiskL2Const ^ 2)
          ((27 / 4 : ℝ) * (1 / (2 : ℝ)) ^ ((2 : ℝ) / 3) *
              ((1 : ℝ) * zhangRiskL2Const) ^ ((4 : ℝ) / 3) +
            (2 * (1 : ℝ) ^ 2 * zhangRiskL2Const ^ 2 / (2 : ℝ)) * (1 + Real.log (2 : ℝ))) := by
  let p0 : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1 : ℝ) p0
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  let μ : Fin 2 → ℝ := ![0, 1]
  let δ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hμ : Monotone μ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have hind : iIndepFun δ P := iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ))
    fun _ ↦ aemeasurable_id
  have hnu_mem2 : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_bernoulliMeasure 1 (-1) p0 _)
  have hnu_mean : ∫ x : ℝ, x ∂ν = 0 := by
    change ∫ x : ℝ, id x ∂ν = 0
    rw [integral_bernoulliMeasure (1 : ℝ) (-1 : ℝ) p0 id]
    dsimp [p0]; norm_num
  have hnu_sq : ∫ x : ℝ, x ^ 2 ∂ν = 1 := by
    rw [integral_bernoulliMeasure (1 : ℝ) (-1 : ℝ) p0 (fun x : ℝ ↦ x ^ 2)]
    dsimp [p0]; norm_num
  have hmean : ∀ i : Fin 2, ∫ ω, δ i ω ∂P = 0 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    have heq : ∫ ω, δ i ω ∂P = ∫ x : ℝ, x ∂ν := by
      have hm := integral_map (μ := P) (f := id) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
      rw [hmp.map_eq] at hm
      exact hm.symm
    rw [heq, hnu_mean]
  have hL2 : ∀ i : Fin 2, MemLp (δ i) 2 P := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    exact hnu_mem2.comp_measurePreserving hmp
  have hvar : ∀ i : Fin 2, ∫ ω, (δ i ω) ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_id.pow 2
    have heq : ∫ ω, (δ i ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂ν := by
      have hm := integral_map (μ := P) (f := fun x : ℝ ↦ x ^ 2) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable hcont.aestronglyMeasurable
      rw [hmp.map_eq] at hm
      exact hm.symm
    rw [heq, hnu_sq]; norm_num
  have hV : μ ⟨2 - 1, by omega⟩ - μ ⟨0, by omega⟩ ≤ (1 : ℝ) := by simp [μ]
  exact ⟨inferInstance, hμ, hind, hmean, hL2, hvar,
    zhang_isotonic_sq_risk_le (by omega) hμ hind hmean hL2 zero_le_one hvar hV⟩

end Witness

end PaperLib.ProbabilityTheory
