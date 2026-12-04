/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.DoublePhase.WeakDirectMethod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Pointwise $p$-Laplace Monotonicity, $C^1$ $L^r$ Power Functionals, and $(S_+)$ Convergence

Under standard Lean axioms, this module develops the vector-power and $L^r$ norm-power variational
calculus underlying $p$-Laplace, $(p, q)$-Laplace, and double-phase energy functionals:

1. **Riesz--Fischer $L^r$ dominated subsequence extraction**: every sequence $v_n \to v_0$ in
   $L^r(\mu; F)$ ($1 \le r < \infty$) admits a strictly increasing subsequence converging $\mu$-a.e.
   to $v_0$ with a uniform $L^1(\mu)$ majorant on $\|v_{\varphi(j)}(x) - v_0(x)\|^r$.
2. **Signed vector power map $\xi \mapsto \|\xi\|^{r-2}\xi$**: norm identity, continuity on real
   normed spaces for $1 < r$, Fréchet derivative of $\xi \mapsto \frac{1}{r}\|\xi\|^r$ on real inner
   product spaces, and strict monotonicity
   $\langle \|\xi\|^{r-2}\xi - \|\eta\|^{r-2}\eta, \xi - \eta \rangle > 0$ for $\xi \ne \eta$.
3. **Lifted $C^1$ convex $L^r(\mu; E)$ norm-power functional and $(S_+)$ convergence**: convexity,
   Fréchet differentiability, $C^1$ smoothness, strict derivative monotonicity, and $(S_+)$
   weak-to-strong convergence for $u \mapsto \frac{1}{r} \int \|u(x)\|^r\,d\mu$ on $L^r(\mu; E)$
   ($1 < r < \infty$), together with a non-constant $L^2([0, 1])$ realization.

## Main declarations

* `DoublePhase.exists_subseq_ae_tendsto_and_rpow_bound`
* `DoublePhase.rpowVec`, `DoublePhase.norm_rpowVec`, `DoublePhase.continuous_rpowVec`,
  `DoublePhase.inner_rpowVec_self`, `DoublePhase.hasFDerivAt_norm_rpow_div`,
  `DoublePhase.inner_rpowVec_sub_pos`, `DoublePhase.inner_rpowVec_sub_nonneg`
* `DoublePhase.lpNormRpowFunctional`, `DoublePhase.lpNormRpowDeriv`,
  `DoublePhase.lpNormRpowFunctional_eq_norm_rpow`, `DoublePhase.convexOn_lpNormRpowFunctional`,
  `DoublePhase.hasFDerivAt_lpNormRpowFunctional`, `DoublePhase.contDiff_lpNormRpowFunctional`,
  `DoublePhase.lpNormRpowDeriv_sub_apply_self_nonneg`,
  `DoublePhase.lpNormRpowDeriv_sub_apply_self_pos`,
  `DoublePhase.tendsto_lp_of_tendsto_toWeakSpace_of_limsup_lpNormRpowDeriv_sub_nonpos`,
  `DoublePhase.tendsto_lp_of_tendsto_toWeakSpace_of_tendsto_lpNormRpowDeriv_sub_zero`
* `DoublePhase.lpNormRpowFunctional_id_unitInterval`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace DoublePhase

/-! ### Part 1: Measure-theoretic $L^r$ helpers and Riesz--Fischer majorant extraction -/

section MeasureHelpers

private lemma add_rpow_le_two_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
    (ENNReal.ofReal a) (ENNReal.ofReal b) hs
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hs,
    ENNReal.ofReal_rpow_of_nonneg ha hs, ENNReal.ofReal_rpow_of_nonneg hb hs,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma integral_norm_rpow_lp {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (v : Lp F (ENNReal.ofReal r) μ) :
    ∫ x, ‖(v : α → F) x‖ ^ r ∂μ = ‖v‖ ^ r ∧
      (∫ x, ‖(v : α → F) x‖ ^ r ∂μ) ^ (1 / r) = ‖v‖ := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hint : Integrable (fun x ↦ ‖(v : α → F) x‖ ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      (Lp.memLp v).integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top
  have hlin : ∫⁻ x, ‖(v : α → F) x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x, ‖(v : α → F) x‖ ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  have hnorm : ‖v‖ = (∫ x, ‖(v : α → F) x‖ ^ r ∂μ) ^ (1 / r) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable v), ENNReal.toReal_ofReal hr0.le, hlin, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨?_, hnorm.symm⟩
  rw [hnorm, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr0.ne', Real.rpow_one]

private lemma memLp_of_integrable_norm_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {q : ℝ} (hq : 0 < q) {g : α → F}
    (hg_meas : AEStronglyMeasurable g μ) (hg_int : Integrable (fun x ↦ ‖g x‖ ^ q) μ) :
    MemLp g (ENNReal.ofReal q) μ := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hq.le]
  refine (lintegral_congr fun x ↦ ?_).trans_lt hg_int.hasFiniteIntegral
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

private lemma integrable_and_le_of_holder {α F₁ F₂ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    {μ : Measure α} {r : ℝ} (hr : 1 < r) {g : α → F₁} {v : α → F₂}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ ‖g x‖ ^ (r / (r - 1))) μ)
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖g x‖ * ‖v x‖) μ ∧
      ∫ x, ‖g x‖ * ‖v x‖ ∂μ ≤
        (∫ x, ‖g x‖ ^ (r / (r - 1)) ∂μ) ^ ((r - 1) / r) * (∫ x, ‖v x‖ ^ r ∂μ) ^ (1 / r) := by
  set q : ℝ := r / (r - 1)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq_pos : 0 < q := div_pos hr0 hr1
  have hconj : q.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hr1).mpr (by linarith), by dsimp [q]; field_simp; ring⟩
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := memLp_of_integrable_norm_rpow hq_pos hg_meas hg_int
  have hlin_lt : ∫⁻ x, ‖‖g x‖ * ‖v x‖‖ₑ ∂μ < ∞ := by
    have heq : (fun x ↦ ‖‖g x‖ * ‖v x‖‖ₑ) = fun x ↦ ‖g x‖ₑ * ‖v x‖ₑ := by
      ext x
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [heq]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      hg_meas.eNorm hv.aestronglyMeasurable.eNorm).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hg_meas).mp
          hg_mem.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hq_pos.le] at this
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) this.ne
    · have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
          hv.aestronglyMeasurable).mp hv.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hr0.le] at this
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) this.ne
  refine ⟨⟨hg_meas.norm.mul hv.aestronglyMeasurable.norm, hlin_lt⟩, ?_⟩
  have h1q : 1 / q = (r - 1) / r := by dsimp [q]; field_simp
  have hhold := integral_mul_norm_le_Lp_mul_Lq hconj hg_mem.norm hv.norm
  simpa only [h1q, Real.norm_of_nonneg (norm_nonneg _)] using hhold

/-- Riesz--Fischer $L^r$ majorant extraction on an arbitrary measure space: any sequence
$v_n \to v_0$ in $L^r(\mu; F)$ ($1 \le r < \infty$) admits a strictly increasing subsequence
$v_{\varphi(j)}$ converging $\mu$-a.e. to $v_0$ together with a nonnegative integrable majorant
$B \in L^1(\mu)$ satisfying $\|v_{\varphi(j)}(x) - v_0(x)\|^r \le B(x)$ for all $j$ and $\mu$-a.e.
$x$. -/
theorem exists_subseq_ae_tendsto_and_rpow_bound
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] {v : ℕ → Lp F (ENNReal.ofReal r) μ}
    {v₀ : Lp F (ENNReal.ofReal r) μ} (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ (φ : ℕ → ℕ) (B : α → ℝ), StrictMono φ ∧ Integrable B μ ∧ (∀ x, 0 ≤ B x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun j ↦ (v (φ j) : α → F) x) atTop (𝓝 ((v₀ : α → F) x)) ∧
        ∀ j : ℕ, ‖(v (φ j) : α → F) x - (v₀ : α → F) x‖ ^ r ≤ B x := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖v n - v₀‖ ≤ (1 / 2 : ℝ) ^ j := fun j ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ((1 / 2 : ℝ) ^ j) (by positivity)
    exact ⟨N, fun n hn ↦ (dist_eq_norm (v n) v₀ ▸ hN n hn).le⟩
  choose N hN using hex
  let φ : ℕ → ℕ := fun j ↦ Nat.recOn j (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self (φ k)).trans_le (le_max_left _ _)
  have hφ_norm : ∀ j : ℕ, ‖v (φ j) - v₀‖ ≤ (1 / 2 : ℝ) ^ j := fun j ↦ by
    cases j with
    | zero => exact hN 0 (N 0) le_rfl
    | succ k => exact hN (k + 1) (φ (k + 1)) (le_max_right _ _)
  let d : ℕ → α → F := fun j x ↦ (v (φ j) : α → F) x - (v₀ : α → F) x
  have hd_meas : ∀ j : ℕ, AEMeasurable (fun x ↦ ‖d j x‖ₑ ^ r) μ := fun j ↦
    (((Lp.aestronglyMeasurable (v (φ j))).sub (Lp.aestronglyMeasurable v₀)).eNorm).pow_const r
  let H : α → ℝ≥0∞ := fun x ↦ ∑' j : ℕ, ‖d j x‖ₑ ^ r
  have hH_meas : AEMeasurable H μ := AEMeasurable.tsum hd_meas
  have hH_lt : ∫⁻ x, H x ∂μ < ∞ := by
    rw [lintegral_tsum hd_meas]
    set q : ℝ := (1 / 2 : ℝ) ^ r
    have hq1 : ENNReal.ofReal q < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (Real.rpow_lt_one (by positivity) (by norm_num) hr0)
    have hterm : ∀ j : ℕ, ∫⁻ x, ‖d j x‖ₑ ^ r ∂μ ≤ (ENNReal.ofReal q) ^ j := fun j ↦ by
      have hae : (fun x ↦ ‖d j x‖ₑ ^ r) =ᵐ[μ] fun x ↦ ‖(v (φ j) - v₀) x‖ₑ ^ r :=
        (Lp.coeFn_sub (v (φ j)) v₀).mono fun x hx ↦ by
          dsimp [d]; rw [← Pi.sub_apply, ← hx]; rfl
      rw [lintegral_congr_ae hae]
      have hint : Integrable (fun x ↦ ‖(v (φ j) - v₀) x‖ ^ r) μ := by
        simpa only [ENNReal.toReal_ofReal hr0.le] using
          (Lp.memLp (v (φ j) - v₀)).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
      have hlin : ∫⁻ x, ‖(v (φ j) - v₀) x‖ₑ ^ r ∂μ = ENNReal.ofReal (‖v (φ j) - v₀‖ ^ r) := by
        rw [← (integral_norm_rpow_lp (v (φ j) - v₀)).1,
          ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact lintegral_congr fun _ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
      rw [hlin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ q) j]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖v (φ j) - v₀‖ ^ r ≤ (((1 / 2 : ℝ) ^ j) ^ r) :=
            Real.rpow_le_rpow (norm_nonneg _) (hφ_norm j) hr0.le
        _ = q ^ j := by
            dsimp [q]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.rpow_natCast]
    refine (Summable.tsum_le_tsum hterm CompleteLattice.summable
      CompleteLattice.summable).trans_lt ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq1)
  let B : α → ℝ := fun x ↦ (H x).toReal
  have hB_int : Integrable B μ := by
    refine ⟨hH_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun x ↦ ?_).trans_lt hH_lt
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨φ, B, hφ_mono, hB_int, fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_lt_top' hH_meas hH_lt.ne] with x hx
  have hterm_eq : ∀ j : ℕ, (‖d j x‖ₑ ^ r).toReal = ‖d j x‖ ^ r := fun j ↦ by
    have h1 : ‖d j x‖ₑ ^ r = ENNReal.ofReal (‖d j x‖ ^ r) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbound_j : ∀ j : ℕ, ‖d j x‖ ^ r ≤ B x := fun j ↦ by
    rw [← hterm_eq j]
    exact ENNReal.toReal_mono hx.ne
      (Summable.le_tsum (f := fun k : ℕ ↦ ‖d k x‖ₑ ^ r) CompleteLattice.summable j
        fun _ _ ↦ zero_le)
  have hsum : Summable (fun j : ℕ ↦ ‖d j x‖ ^ r) := by
    simpa only [hterm_eq] using ENNReal.summable_toReal hx.ne
  have hlim_norm : Tendsto (fun j : ℕ ↦ ‖d j x‖) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / r)
      (.inr (by positivity : (0 : ℝ) ≤ 1 / r))).tendsto.comp hsum.tendsto_atTop_zero
    rw [Real.zero_rpow (by positivity)] at hc
    refine hc.congr fun j ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm, hbound_j⟩

end MeasureHelpers

/-! ### Part 2: Pointwise signed vector power $\xi \mapsto \|\xi\|^{r - 2} \xi$ -/

section RpowVec

/-- The signed vector power map $\xi \mapsto \|\xi\|^{r - 2} \xi$ on a real normed vector space,
representing the pointwise gradient of $\xi \mapsto \frac{1}{r} \|\xi\|^r$. -/
def rpowVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (ξ : E) : E :=
  ‖ξ‖ ^ (r - 2) • ξ

theorem rpowVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    rpowVec (E := E) r = fun ξ ↦ ‖ξ‖ ^ (r - 2) • ξ := by rfl

@[simp, grind =]
theorem rpowVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (ξ : E) :
    rpowVec r ξ = ‖ξ‖ ^ (r - 2) • ξ := by rfl

@[grind =]
theorem rpowVec_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    rpowVec r (0 : E) = 0 := by
  simp [rpowVec_apply]

@[grind =]
theorem rpowVec_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (ξ : E) :
    rpowVec r (-ξ) = -rpowVec r ξ := by
  simp [rpowVec_apply]

/-- For $1 < r$, the norm of `rpowVec r ξ` equals $\|\xi\|^{r - 1}$. -/
theorem norm_rpowVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 1 < r)
    (ξ : E) : ‖rpowVec r ξ‖ = ‖ξ‖ ^ (r - 1) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [rpowVec_zero, norm_zero, Real.zero_rpow (sub_pos.mpr hr).ne']
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [rpowVec_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add_one hpos.ne']
    ring_nf

/-- Continuity of $\xi \mapsto \|\xi\|^{r - 2} \xi$ on any real normed space for $1 < r$. -/
theorem continuous_rpowVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : 1 < r) : Continuous (rpowVec r : E → E) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    refine ⟨ε ^ (1 / (r - 1)), Real.rpow_pos_of_pos hε _, fun η hη ↦ ?_⟩
    rw [dist_zero_right] at hη
    rw [rpowVec_zero, dist_zero_right, norm_rpowVec hr]
    rcases eq_or_ne η 0 with rfl | hη0
    · rwa [norm_zero, Real.zero_rpow hr1.ne']
    · calc ‖η‖ ^ (r - 1) < (ε ^ (1 / (r - 1))) ^ (r - 1) :=
            Real.rpow_lt_rpow (norm_nonneg _) hη hr1
        _ = ε := by
            rw [← Real.rpow_mul hε.le, one_div_mul_cancel hr1.ne', Real.rpow_one]
  · exact (ContinuousAt.rpow_const continuous_norm.continuousAt
      (.inl (norm_ne_zero_iff.mpr hξ)) |>.smul continuousAt_id)

/-- For $1 < r$ on a real inner product space,
$\langle \|\xi\|^{r-2}\xi, \xi \rangle = \|\xi\|^r$. -/
theorem inner_rpowVec_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) (ξ : E) : ⟪rpowVec r ξ, ξ⟫ = ‖ξ‖ ^ r := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [rpowVec_zero, inner_zero_left, norm_zero, Real.zero_rpow (zero_lt_one.trans hr).ne']
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [rpowVec_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add hpos]
    ring_nf

/-- Pointwise Fréchet derivative of $\xi \mapsto \frac{1}{r} \|\xi\|^r$ ($1 < r$) on any real
inner product space: its derivative at $\xi$ is
$\eta \mapsto \langle \|\xi\|^{r-2}\xi, \eta \rangle$. -/
theorem hasFDerivAt_norm_rpow_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) (ξ : E) :
    HasFDerivAt (fun η : E ↦ (1 / r) * ‖η‖ ^ r) (innerSL ℝ (rpowVec r ξ)) ξ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [rpowVec_zero, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    refine Filter.mem_of_superset
      (ball_mem_nhds (0 : E) (Real.rpow_pos_of_pos (mul_pos hr0 hε) (1 / (r - 1)))) ?_
    intro h hh
    rw [mem_ball, dist_zero_right] at hh
    simp only [mem_ofPred_eq, zero_add, norm_zero, Real.zero_rpow hr0.ne', mul_zero, sub_zero,
      zero_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg h) r))]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [Real.zero_rpow hr0.ne']
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hpow : ‖h‖ ^ (r - 1) ≤ r * ε := by
        calc ‖h‖ ^ (r - 1) ≤ ((r * ε) ^ (1 / (r - 1))) ^ (r - 1) :=
              Real.rpow_le_rpow hh_pos.le hh.le hr1.le
          _ = r * ε := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1.ne', Real.rpow_one]
      have hsplit : ‖h‖ ^ r = ‖h‖ ^ (r - 1) * ‖h‖ := by
        rw [← Real.rpow_add_one hh_pos.ne']; ring_nf
      rw [hsplit]
      calc (1 / r) * (‖h‖ ^ (r - 1) * ‖h‖)
          ≤ (1 / r) * ((r * ε) * ‖h‖) := by gcongr
        _ = ε * ‖h‖ := by field_simp
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hsq_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hξ_pos.ne'
    have hd_out : HasDerivAt (fun s : ℝ ↦ (1 / r) * s ^ (r / 2))
        ((1 / r) * ((r / 2) * (‖ξ‖ ^ 2) ^ (r / 2 - 1))) (‖ξ‖ ^ 2) :=
      (Real.hasDerivAt_rpow_const (.inl hsq_ne)).const_mul (1 / r)
    have hd_comp : HasFDerivAt (fun η : E ↦ (1 / r) * (‖η‖ ^ 2) ^ (r / 2))
        (((1 / r) * ((r / 2) * (‖ξ‖ ^ 2) ^ (r / 2 - 1))) • (2 • innerSL ℝ ξ)) ξ :=
      HasDerivAt.comp_hasFDerivAt ξ (f := fun η : E ↦ ‖η‖ ^ 2) hd_out
        (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
    have hfun_eq : (fun η : E ↦ (1 / r) * (‖η‖ ^ 2) ^ (r / 2)) = fun η ↦ (1 / r) * ‖η‖ ^ r := by
      ext η
      rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η)]
      ring_nf
    have hclm_eq : (((1 / r) * ((r / 2) * (‖ξ‖ ^ 2) ^ (r / 2 - 1))) • (2 • innerSL ℝ ξ)) =
        innerSL ℝ (rpowVec r ξ) := by
      ext v
      simp only [smul_apply, innerSL_apply_apply, rpowVec_apply, real_inner_smul_left, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat]
      have hpow_eq : (‖ξ‖ ^ 2) ^ (r / 2 - 1) = ‖ξ‖ ^ (r - 2) := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξ_pos.le]
        ring_nf
      rw [hpow_eq]
      field_simp
    rwa [hfun_eq, hclm_eq] at hd_comp

/-- Strict monotonicity of the $p$-Laplace vector power map ($1 < r$): for distinct vectors
$\xi \ne \eta$ in a real inner product space,
$0 < \langle \|\xi\|^{r-2}\xi - \|\eta\|^{r-2}\eta, \xi - \eta \rangle$. -/
theorem inner_rpowVec_sub_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) {ξ η : E} (hne : ξ ≠ η) :
    0 < ⟪rpowVec r ξ - rpowVec r η, ξ - η⟫ := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hη0 : η ≠ 0 := hne.symm
    rw [rpowVec_zero, zero_sub, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      inner_rpowVec_self hr]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hη0) r
  · rcases eq_or_ne η 0 with rfl | hη
    · rw [rpowVec_zero, sub_zero, sub_zero, inner_rpowVec_self hr]
      exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) r
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      have hξ_r1 : ‖ξ‖ ^ (r - 2) * ‖ξ‖ = ‖ξ‖ ^ (r - 1) := by
        rw [← Real.rpow_add_one hξ_pos.ne']; ring_nf
      have hη_r1 : ‖η‖ ^ (r - 2) * ‖η‖ = ‖η‖ ^ (r - 1) := by
        rw [← Real.rpow_add_one hη_pos.ne']; ring_nf
      have hξ_r : ‖ξ‖ ^ (r - 1) * ‖ξ‖ = ‖ξ‖ ^ r := by
        rw [← Real.rpow_add_one hξ_pos.ne']; ring_nf
      have hη_r : ‖η‖ ^ (r - 1) * ‖η‖ = ‖η‖ ^ r := by
        rw [← Real.rpow_add_one hη_pos.ne']; ring_nf
      have hexpand : ⟪rpowVec r ξ - rpowVec r η, ξ - η⟫ =
          (‖ξ‖ ^ (r - 1) - ‖η‖ ^ (r - 1)) * (‖ξ‖ - ‖η‖) +
            (‖ξ‖ ^ (r - 2) + ‖η‖ ^ (r - 2)) * (‖ξ‖ * ‖η‖ - ⟪ξ, η⟫) := by
        have hcomm : ⟪η, ξ⟫ = ⟪ξ, η⟫ := real_inner_comm ξ η
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_rpowVec_self hr,
          inner_rpowVec_self hr, rpowVec_apply, rpowVec_apply, real_inner_smul_left,
          real_inner_smul_left, hcomm, ← hξ_r, ← hη_r, ← hξ_r1, ← hη_r1]
        ring
      rw [hexpand]
      have hcs : 0 ≤ ‖ξ‖ * ‖η‖ - ⟪ξ, η⟫ := sub_nonneg.mpr (real_inner_le_norm ξ η)
      have hsum_pos : 0 < ‖ξ‖ ^ (r - 2) + ‖η‖ ^ (r - 2) :=
        add_pos (Real.rpow_pos_of_pos hξ_pos _) (Real.rpow_pos_of_pos hη_pos _)
      rcases lt_trichotomy ‖ξ‖ ‖η‖ with hlt | heq | hgt
      · have h1 : 0 < (‖ξ‖ ^ (r - 1) - ‖η‖ ^ (r - 1)) * (‖ξ‖ - ‖η‖) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow hξ_pos.le hlt hr1))
            (sub_neg.mpr hlt)
        exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hsum_pos.le hcs)
      · rw [heq, sub_self, zero_mul, zero_add]
        rw [heq] at hsum_pos
        have hdiff_pos : 0 < ‖ξ - η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        rw [norm_sub_sq_real, heq] at hdiff_pos
        exact mul_pos hsum_pos (by nlinarith)
      · have h1 : 0 < (‖ξ‖ ^ (r - 1) - ‖η‖ ^ (r - 1)) * (‖ξ‖ - ‖η‖) :=
          mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hη_pos.le hgt hr1)) (sub_pos.mpr hgt)
        exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hsum_pos.le hcs)

/-- Nonnegative monotonicity of the $p$-Laplace vector power map ($1 < r$):
$0 \le \langle \|\xi\|^{r-2}\xi - \|\eta\|^{r-2}\eta, \xi - \eta \rangle$ for all
$\xi, \eta \in E$. -/
theorem inner_rpowVec_sub_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) (ξ η : E) :
    0 ≤ ⟪rpowVec r ξ - rpowVec r η, ξ - η⟫ := by
  rcases eq_or_ne ξ η with rfl | hne
  · simp
  · exact (inner_rpowVec_sub_pos hr hne).le

end RpowVec

/-! ### Part 3: $C^1$ convex $L^r(\mu; E)$ norm-power functional and $(S_+)$ convergence -/

section LpNormRpow

/-- The $L^r(\mu; E)$ norm-power functional $u \mapsto \frac{1}{r} \int \|u(x)\|^r\,d\mu$. -/
def lpNormRpowFunctional (E : Type*) [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ)
    (u : Lp E (ENNReal.ofReal r) μ) : ℝ :=
  (1 / r) * ∫ x, ‖(u : α → E) x‖ ^ r ∂μ

theorem lpNormRpowFunctional_def (E : Type*) [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ) :
    lpNormRpowFunctional E μ r =
      fun u : Lp E (ENNReal.ofReal r) μ ↦ (1 / r) * ∫ x, ‖(u : α → E) x‖ ^ r ∂μ := by rfl

@[simp, grind =]
theorem lpNormRpowFunctional_apply (E : Type*) [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ)
    (u : Lp E (ENNReal.ofReal r) μ) :
    lpNormRpowFunctional E μ r u = (1 / r) * ∫ x, ‖(u : α → E) x‖ ^ r ∂μ := by rfl

@[grind =]
theorem lpNormRpowFunctional_zero (E : Type*) [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    lpNormRpowFunctional E μ r 0 = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  rw [lpNormRpowFunctional_apply]
  have hae : (fun x ↦ ‖((0 : Lp E (ENNReal.ofReal r) μ) : α → E) x‖ ^ r) =ᵐ[μ] 0 :=
    (Lp.coeFn_zero E (ENNReal.ofReal r) μ).mono fun x hx ↦ by
      change ‖((0 : Lp E (ENNReal.ofReal r) μ) : α → E) x‖ ^ r = 0
      rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow hr0.ne']
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero, mul_zero]

/-- On $L^r(\mu; E)$ ($1 \le r$), `lpNormRpowFunctional E μ r u` coincides with
$\frac{1}{r} \|u\|_{L^r}^r$. -/
theorem lpNormRpowFunctional_eq_norm_rpow (E : Type*) [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (u : Lp E (ENNReal.ofReal r) μ) :
    lpNormRpowFunctional E μ r u = (1 / r) * ‖u‖ ^ r := by
  rw [lpNormRpowFunctional_apply, (integral_norm_rpow_lp u).1]

/-- Convexity of the $L^r(\mu; E)$ norm-power functional on $L^r(\mu; E)$ ($1 \le r$). -/
theorem convexOn_lpNormRpowFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] :
    ConvexOn ℝ univ (lpNormRpowFunctional E μ r) := by
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mp Fact.out
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have heq : lpNormRpowFunctional E μ r = fun u ↦ (1 / r) • ‖u‖ ^ r := by
    ext u
    rw [lpNormRpowFunctional_eq_norm_rpow, smul_eq_mul]
  rw [heq]
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ r) (Ici 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hr0.le
  have hpow : ConvexOn ℝ univ (fun u : Lp E (ENNReal.ofReal r) μ ↦ ‖u‖ ^ r) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (hmono (norm_nonneg _)
        (add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _)))
        (convexOn_univ_norm.2 trivial trivial ha hb hab)).trans
        ((convexOn_rpow hr1).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)⟩
  exact hpow.smul (by positivity)

private lemma integrable_inner_rpowVec_lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u v : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫) μ ∧
      |∫ x, ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫ ∂μ| ≤ ‖u‖ ^ (r - 1) * ‖v‖ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hg_meas : AEStronglyMeasurable (fun x ↦ rpowVec r ((u : α → E) x)) μ :=
    (continuous_rpowVec hr).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hg_eq : (fun x ↦ ‖rpowVec r ((u : α → E) x)‖ ^ (r / (r - 1))) =
      fun x ↦ ‖(u : α → E) x‖ ^ r := by
    ext x
    rw [norm_rpowVec hr, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr1.ne']
  have hg_int : Integrable (fun x ↦ ‖rpowVec r ((u : α → E) x)‖ ^ (r / (r - 1))) μ := by
    rw [hg_eq]
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
  obtain ⟨hprod_int, hhold⟩ := integrable_and_le_of_holder hr hg_meas hg_int (Lp.memLp v)
  have hinner_int : Integrable (fun x ↦ ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫) μ :=
    hprod_int.mono' (hg_meas.inner (Lp.aestronglyMeasurable v))
      (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
  refine ⟨hinner_int, ?_⟩
  rw [hg_eq, (integral_norm_rpow_lp u).1, (integral_norm_rpow_lp v).2,
    ← Real.rpow_mul (norm_nonneg u), mul_div_cancel₀ _ hr0.ne'] at hhold
  exact (abs_integral_le_integral_abs.trans
    (integral_mono hinner_int.abs hprod_int fun _ ↦ abs_real_inner_le_norm _ _)).trans hhold

/-- The Fréchet derivative of `lpNormRpowFunctional E μ r` at $u \in L^r(\mu; E)$, bundled as an
element of `StrongDual ℝ (Lp E (ENNReal.ofReal r) μ)`
($v \mapsto \int \langle \|u\|^{r-2}u, v\rangle\,d\mu$ for $1 < r$, totalized by $0$ for
$r \le 1$). -/
def lpNormRpowDeriv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (u : Lp E (ENNReal.ofReal r) μ) : StrongDual ℝ (Lp E (ENNReal.ofReal r) μ) := by
  classical
  exact if hr : 1 < r then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ x, ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫ ∂μ
        map_add' := fun v₁ v₂ ↦ by
          have hae : (fun x ↦ ⟪rpowVec r ((u : α → E) x), ((v₁ + v₂ : Lp E _ μ) : α → E) x⟫) =ᵐ[μ]
              fun x ↦ ⟪rpowVec r ((u : α → E) x), (v₁ : α → E) x⟫ +
                ⟪rpowVec r ((u : α → E) x), (v₂ : α → E) x⟫ :=
            (Lp.coeFn_add v₁ v₂).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.add_apply, inner_add_right]
          rw [integral_congr_ae hae,
            integral_add (integrable_inner_rpowVec_lp hr u v₁).1
              (integrable_inner_rpowVec_lp hr u v₂).1]
        map_smul' := fun c v ↦ by
          have hae : (fun x ↦ ⟪rpowVec r ((u : α → E) x), ((c • v : Lp E _ μ) : α → E) x⟫) =ᵐ[μ]
              fun x ↦ c * ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫ :=
            (Lp.coeFn_smul c v).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_right]
          rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      (‖u‖ ^ (r - 1)) fun v ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
          (integrable_inner_rpowVec_lp hr u v).2
  else 0

@[simp, grind =]
theorem lpNormRpowDeriv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u v : Lp E (ENNReal.ofReal r) μ) :
    lpNormRpowDeriv E μ r u v = ∫ x, ⟪rpowVec r ((u : α → E) x), (v : α → E) x⟫ ∂μ := by
  simp [lpNormRpowDeriv, hr]

private theorem continuous_lpNormRpowDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r) : Continuous (lpNormRpowDeriv E μ r) := by
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, B, hφ_mono, hB_int, hB_nn, hae⟩ :=
    exists_subseq_ae_tendsto_and_rpow_bound (hu.comp hns)
  set q : ℝ := r / (r - 1)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hq_pos : 0 < q := div_pos hr0 hr1
  let F : ℕ → α → ℝ := fun j x ↦
    ‖rpowVec r ((u (ns (φ j)) : α → E) x) - rpowVec r ((u₀ : α → E) x)‖ ^ q
  have hu₀_int : Integrable (fun x ↦ ‖(u₀ : α → E) x‖ ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      (Lp.memLp u₀).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
  let bound : α → ℝ := fun x ↦ 2 ^ q * (2 ^ r * B x + (2 ^ r + 1) * ‖(u₀ : α → E) x‖ ^ r)
  have hbound_int : Integrable bound μ :=
    ((hB_int.const_mul (2 ^ r)).add (hu₀_int.const_mul (2 ^ r + 1))).const_mul (2 ^ q)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) μ := fun j ↦
    ((((continuous_rpowVec hr).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (u (ns (φ j))))).sub
      ((continuous_rpowVec hr).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u₀))).norm
      |>.aemeasurable.pow_const q).aestronglyMeasurable
  have hF_dom : ∀ j : ℕ, ∀ᵐ x ∂μ, ‖F j x‖ ≤ bound x := fun j ↦ by
    filter_upwards [hae] with x ⟨_, hBx⟩
    dsimp only [Function.comp_def] at hBx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have htri : ‖rpowVec r ((u (ns (φ j)) : α → E) x) - rpowVec r ((u₀ : α → E) x)‖ ≤
        ‖(u (ns (φ j)) : α → E) x‖ ^ (r - 1) + ‖(u₀ : α → E) x‖ ^ (r - 1) := by
      simpa only [norm_rpowVec hr] using
        norm_sub_le (rpowVec r ((u (ns (φ j)) : α → E) x)) (rpowVec r ((u₀ : α → E) x))
    have hq_le : F j x ≤ 2 ^ q * (‖(u (ns (φ j)) : α → E) x‖ ^ r + ‖(u₀ : α → E) x‖ ^ r) := by
      calc F j x
          ≤ (‖(u (ns (φ j)) : α → E) x‖ ^ (r - 1) + ‖(u₀ : α → E) x‖ ^ (r - 1)) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) htri hq_pos.le
        _ ≤ 2 ^ q * ((‖(u (ns (φ j)) : α → E) x‖ ^ (r - 1)) ^ q +
              (‖(u₀ : α → E) x‖ ^ (r - 1)) ^ q) :=
            add_rpow_le_two_rpow (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le
        _ = 2 ^ q * (‖(u (ns (φ j)) : α → E) x‖ ^ r + ‖(u₀ : α → E) x‖ ^ r) := by
            rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
            dsimp [q]; rw [mul_div_cancel₀ _ hr1.ne']
    have hu_r : ‖(u (ns (φ j)) : α → E) x‖ ^ r ≤ 2 ^ r * (B x + ‖(u₀ : α → E) x‖ ^ r) := by
      have hntri : ‖(u (ns (φ j)) : α → E) x‖ ≤
          ‖(u (ns (φ j)) : α → E) x - (u₀ : α → E) x‖ + ‖(u₀ : α → E) x‖ := by
        simpa using norm_add_le ((u (ns (φ j)) : α → E) x - (u₀ : α → E) x) ((u₀ : α → E) x)
      calc ‖(u (ns (φ j)) : α → E) x‖ ^ r
          ≤ (‖(u (ns (φ j)) : α → E) x - (u₀ : α → E) x‖ + ‖(u₀ : α → E) x‖) ^ r :=
            Real.rpow_le_rpow (norm_nonneg _) hntri hr0.le
        _ ≤ 2 ^ r * (‖(u (ns (φ j)) : α → E) x - (u₀ : α → E) x‖ ^ r + ‖(u₀ : α → E) x‖ ^ r) :=
            add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hr0.le
        _ ≤ 2 ^ r * (B x + ‖(u₀ : α → E) x‖ ^ r) := by gcongr; exact hBx j
    exact hq_le.trans (by
      dsimp [bound]
      nlinarith [hB_nn x, Real.rpow_nonneg (norm_nonneg ((u₀ : α → E) x)) r,
        (by positivity : (0 : ℝ) < 2 ^ q)])
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 0) := by
    filter_upwards [hae] with x ⟨hux, _⟩
    dsimp only [Function.comp_def] at hux
    have hvec : Tendsto (fun j ↦ rpowVec r ((u (ns (φ j)) : α → E) x) - rpowVec r ((u₀ : α → E) x))
        atTop (𝓝 0) := by
      have hc := (((continuous_rpowVec hr).tendsto ((u₀ : α → E) x)).comp hux).sub_const
        (rpowVec r ((u₀ : α → E) x))
      rw [sub_self] at hc; exact hc.congr fun _ ↦ rfl
    have hnorm0 : Tendsto
        (fun j ↦ ‖rpowVec r ((u (ns (φ j)) : α → E) x) - rpowVec r ((u₀ : α → E) x)‖)
        atTop (𝓝 0) := by
      have hc := continuous_norm.continuousAt.tendsto.comp hvec
      rw [norm_zero] at hc; exact hc.congr fun _ ↦ rfl
    have hpow0 := (Real.continuousAt_rpow_const 0 q (.inr hq_pos.le)).tendsto.comp hnorm0
    rw [Real.zero_rpow hq_pos.ne'] at hpow0; exact hpow0.congr fun _ ↦ rfl
  have hint_lim : Tendsto (fun j ↦ ∫ x, F j x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
  have hrpow_lim : Tendsto (fun j ↦ (∫ x, F j x ∂μ) ^ ((r - 1) / r)) atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 ((r - 1) / r)
      (.inr (div_pos hr1 hr0).le)).tendsto.comp hint_lim
    rw [Real.zero_rpow (div_pos hr1 hr0).ne'] at hpow; exact hpow.congr fun _ ↦ rfl
  refine ⟨φ, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hrpow_lim⟩
  have hF_int_j : Integrable (F j) μ := hbound_int.mono' (hF_meas j) (hF_dom j)
  refine ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) fun v ↦ ?_
  dsimp only [Function.comp_def]
  rw [sub_apply, lpNormRpowDeriv_apply μ hr, lpNormRpowDeriv_apply μ hr,
    ← integral_sub (integrable_inner_rpowVec_lp hr _ v).1 (integrable_inner_rpowVec_lp hr _ v).1,
    Real.norm_eq_abs]
  have hg_meas : AEStronglyMeasurable
      (fun x ↦ rpowVec r ((u (ns (φ j)) : α → E) x) - rpowVec r ((u₀ : α → E) x)) μ :=
    ((continuous_rpowVec hr).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (u (ns (φ j))))).sub
      ((continuous_rpowVec hr).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u₀))
  obtain ⟨hprod_int, hhold⟩ := integrable_and_le_of_holder hr hg_meas hF_int_j (Lp.memLp v)
  rw [(integral_norm_rpow_lp v).2] at hhold
  have hdiff_int := (integrable_inner_rpowVec_lp hr (u (ns (φ j))) v).1.sub
    (integrable_inner_rpowVec_lp hr u₀ v).1
  exact (abs_integral_le_integral_abs.trans
    (integral_mono hdiff_int.abs hprod_int fun x ↦ by
      simpa only [Pi.sub_apply, ← inner_sub_left] using
        abs_real_inner_le_norm _ ((v : α → E) x))).trans hhold

/-- Fréchet differentiability of the $L^r(\mu; E)$ norm-power functional ($1 < r$) on any measure
space $\mu$, with derivative `lpNormRpowDeriv E μ r u`. -/
theorem hasFDerivAt_lpNormRpowFunctional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u : Lp E (ENNReal.ofReal r) μ) :
    HasFDerivAt (lpNormRpowFunctional E μ r) (lpNormRpowDeriv E μ r u) u := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  refine hasFDerivAt_of_line_deriv_of_continuous (continuous_lpNormRpowDeriv μ hr)
    (fun w h t ht ↦ ?_) u
  let F : ℝ → α → ℝ := fun s x ↦ (1 / r) * ‖w x + s • h x‖ ^ r
  let F' : ℝ → α → ℝ := fun s x ↦ ⟪rpowVec r (w x + s • h x), h x⟫
  let g_dom : α → ℝ := fun x ↦ (‖w x‖ + 2 * ‖h x‖) ^ (r - 1)
  have hg_meas : AEStronglyMeasurable g_dom μ :=
    (((Lp.aestronglyMeasurable w).norm.add
      ((Lp.aestronglyMeasurable h).norm.const_mul 2)).aemeasurable.pow_const (r - 1))
      |>.aestronglyMeasurable
  have hg_q_int : Integrable (fun x ↦ ‖g_dom x‖ ^ (r / (r - 1))) μ := by
    have hw_int : Integrable (fun x ↦ ‖w x‖ ^ r) μ := by
      simpa only [ENNReal.toReal_ofReal hr0.le] using
        (Lp.memLp w).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    have hh_int : Integrable (fun x ↦ ‖h x‖ ^ r) μ := by
      simpa only [ENNReal.toReal_ofReal hr0.le] using
        (Lp.memLp h).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    refine ((hw_int.add (hh_int.const_mul (2 ^ r))).const_mul (2 ^ r)).mono'
      (hg_meas.norm.aemeasurable.pow_const _).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (g_dom x) ^ (r / (r - 1))
        = (‖w x‖ + 2 * ‖h x‖) ^ r := by
          dsimp [g_dom]; rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hr1.ne']
      _ ≤ 2 ^ r * (‖w x‖ ^ r + (2 * ‖h x‖) ^ r) :=
          add_rpow_le_two_rpow (norm_nonneg _) (by positivity) hr0.le
      _ = 2 ^ r * (‖w x‖ ^ r + 2 ^ r * ‖h x‖ ^ r) := by
          rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
  obtain ⟨hbound_int, _⟩ := integrable_and_le_of_holder hr hg_meas hg_q_int (Lp.memLp h)
  have hF_eq : ∀ s : ℝ, lpNormRpowFunctional E μ r (w + s • h) = ∫ x, F s x ∂μ := fun s ↦ by
    rw [lpNormRpowFunctional_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add w (s • h), Lp.coeFn_smul s h] with x hx1 hx2
    change (1 / r) * ‖((w + s • h : Lp E _ μ) : α → E) x‖ ^ r = (1 / r) * ‖w x + s • h x‖ ^ r
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have hF'_eq : lpNormRpowDeriv E μ r (w + t • h) h = ∫ x, F' t x ∂μ := by
    rw [lpNormRpowDeriv_apply μ hr]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add w (t • h), Lp.coeFn_smul t h] with x hx1 hx2
    change ⟪rpowVec r (((w + t • h : Lp E _ μ) : α → E) x), h x⟫ =
      ⟪rpowVec r (w x + t • h x), h x⟫
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have hF_t_int : Integrable (F t) μ := by
    have hae : F t =ᵐ[μ] fun x ↦ (1 / r) * ‖((w + t • h : Lp E _ μ) : α → E) x‖ ^ r := by
      filter_upwards [Lp.coeFn_add w (t • h), Lp.coeFn_smul t h] with x hx1 hx2
      dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
    refine (Integrable.const_mul ?_ (1 / r)).congr hae.symm
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      (Lp.memLp (w + t • h)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
  have hF_meas_ev : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦
      ((((Lp.aestronglyMeasurable w).add ((Lp.aestronglyMeasurable h).const_smul s)).norm
        |>.aemeasurable.pow_const r).aestronglyMeasurable.const_mul (1 / r))
  have hF'_meas : AEStronglyMeasurable (F' t) μ :=
    (((continuous_rpowVec hr).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable w).add ((Lp.aestronglyMeasurable h).const_smul t))).inner
      (Lp.aestronglyMeasurable h))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun x ↦ ‖g_dom x‖ * ‖h x‖)
    (s := ball t 1) (ball_mem_nhds t zero_lt_one)
    hF_meas_ev hF_t_int hF'_meas
    (Eventually.of_forall fun x s hs ↦ by
      have hs_abs : |s| ≤ 2 := by
        rw [mem_ball, Real.dist_eq] at hs
        have hsub := abs_sub_lt_iff.mp hs
        exact abs_le.mpr ⟨by linarith [ht.1, hsub.2], by linarith [ht.2, hsub.1]⟩
      have htri : ‖w x + s • h x‖ ≤ ‖w x‖ + 2 * ‖h x‖ :=
        (norm_add_le _ _).trans (add_le_add_right
          (by rw [norm_smul, Real.norm_eq_abs]; gcongr) _)
      calc ‖F' s x‖
          ≤ ‖rpowVec r (w x + s • h x)‖ * ‖h x‖ := norm_inner_le_norm _ _
        _ = ‖w x + s • h x‖ ^ (r - 1) * ‖h x‖ := by rw [norm_rpowVec hr]
        _ ≤ ‖g_dom x‖ * ‖h x‖ := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]; gcongr)
    hbound_int
    (Eventually.of_forall fun x s _ ↦ by
      have hd_in : HasDerivAt (fun τ : ℝ ↦ w x + τ • h x) (h x) s :=
        by simpa using ((hasDerivAt_id s).smul_const (h x)).const_add (w x)
      exact (hasFDerivAt_norm_rpow_div hr (w x + s • h x)).comp_hasDerivAt s hd_in)).2
  simpa only [hF_eq, hF'_eq] using hderiv

/-- $C^1$ Fréchet smoothness of the $L^r(\mu; E)$ norm-power functional ($1 < r$) on any measure
space $\mu$. -/
theorem contDiff_lpNormRpowFunctional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) : ContDiff ℝ 1 (lpNormRpowFunctional E μ r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_lpNormRpowFunctional μ hr u).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (lpNormRpowFunctional E μ r) = lpNormRpowDeriv E μ r := by
    ext u v; rw [(hasFDerivAt_lpNormRpowFunctional μ hr u).fderiv]
  rw [hfeq]; exact continuous_lpNormRpowDeriv μ hr

/-- Nonnegative monotonicity of the $L^r(\mu; E)$ norm-power derivative ($1 < r$). -/
theorem lpNormRpowDeriv_sub_apply_self_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) (u v : Lp E (ENNReal.ofReal r) μ) :
    0 ≤ (lpNormRpowDeriv E μ r u - lpNormRpowDeriv E μ r v) (u - v) := by
  rw [sub_apply, lpNormRpowDeriv_apply μ hr, lpNormRpowDeriv_apply μ hr,
    ← integral_sub (integrable_inner_rpowVec_lp hr u (u - v)).1
      (integrable_inner_rpowVec_lp hr v (u - v)).1]
  have hae : (fun x ↦ ⟪rpowVec r ((u : α → E) x), ((u - v : Lp E _ μ) : α → E) x⟫ -
      ⟪rpowVec r ((v : α → E) x), ((u - v : Lp E _ μ) : α → E) x⟫) =ᵐ[μ]
      fun x ↦ ⟪rpowVec r ((u : α → E) x) - rpowVec r ((v : α → E) x),
        (u : α → E) x - (v : α → E) x⟫ :=
    (Lp.coeFn_sub u v).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply, inner_sub_left]
  rw [integral_congr_ae hae]
  exact integral_nonneg fun x ↦ inner_rpowVec_sub_nonneg hr _ _

/-- Strict monotonicity of the $L^r(\mu; E)$ norm-power derivative ($1 < r$): if $u \ne v$ in
$L^r(\mu; E)$, then $0 < (\Phi'(u) - \Phi'(v))(u - v)$. -/
theorem lpNormRpowDeriv_sub_apply_self_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) {u v : Lp E (ENNReal.ofReal r) μ} (hne : u ≠ v) :
    0 < (lpNormRpowDeriv E μ r u - lpNormRpowDeriv E μ r v) (u - v) := by
  let g : α → ℝ := fun x ↦ ⟪rpowVec r ((u : α → E) x) - rpowVec r ((v : α → E) x),
    (u : α → E) x - (v : α → E) x⟫
  have hae : (fun x ↦ ⟪rpowVec r ((u : α → E) x), ((u - v : Lp E _ μ) : α → E) x⟫ -
      ⟪rpowVec r ((v : α → E) x), ((u - v : Lp E _ μ) : α → E) x⟫) =ᵐ[μ] g :=
    (Lp.coeFn_sub u v).mono fun x hx ↦ by
      dsimp only [g]; rw [hx, Pi.sub_apply, inner_sub_left]
  have hg_int : Integrable g μ :=
    ((integrable_inner_rpowVec_lp hr u (u - v)).1.sub
      (integrable_inner_rpowVec_lp hr v (u - v)).1).congr hae
  rw [sub_apply, lpNormRpowDeriv_apply μ hr, lpNormRpowDeriv_apply μ hr,
    ← integral_sub (integrable_inner_rpowVec_lp hr u (u - v)).1
      (integrable_inner_rpowVec_lp hr v (u - v)).1,
    integral_congr_ae hae]
  by_contra hnot
  have hg_zero_ae : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ inner_rpowVec_sub_nonneg hr _ _) hg_int).mp
      (le_antisymm (not_lt.mp hnot) (integral_nonneg fun x ↦ inner_rpowVec_sub_nonneg hr _ _))
  refine hne (Lp.ext ?_)
  filter_upwards [hg_zero_ae] with x hx
  by_contra hx_ne
  exact (inner_rpowVec_sub_pos hr hx_ne).ne' hx

/-- **$(S_+)$ Convergence for the $L^r(\mu; E)$ Norm-Power Functional**: for $1 < r < \infty$ on
any measure space $\mu$ and any real inner product space $E$, if $\xi_n \rightharpoonup \xi_0$
weakly in $L^r(\mu; E)$ and
$\limsup_{n \to \infty} (\Phi'(\xi_n) - \Phi'(\xi_0))(\xi_n - \xi_0) \le 0$, then
$\xi_n \to \xi_0$ strongly in $L^r(\mu; E)$. -/
theorem tendsto_lp_of_tendsto_toWeakSpace_of_limsup_lpNormRpowDeriv_sub_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) {ξ : ℕ → Lp E (ENNReal.ofReal r) μ} {ξ₀ : Lp E (ENNReal.ofReal r) μ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal r) μ) (ξ n))
      atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal r) μ) ξ₀)))
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop,
      (lpNormRpowDeriv E μ r (ξ n) - lpNormRpowDeriv E μ r ξ₀) (ξ n - ξ₀) < ε) :
    Tendsto ξ atTop (𝓝 ξ₀) := by
  have hp1 : 1 < ENNReal.ofReal r := by rwa [ENNReal.one_lt_ofReal]
  have : UniformConvexSpace (Lp E (ENNReal.ofReal r) μ) :=
    MeasureTheory.Lp.uniformConvexSpace hp1 ENNReal.ofReal_ne_top
  exact tendsto_of_tendsto_toWeakSpace_of_fderiv_sub_nonpos hr
    (lpNormRpowFunctional_eq_norm_rpow E μ r)
    (hasFDerivAt_lpNormRpowFunctional μ hr) hw hlimsup

/-- Convergent-pairing variant of $(S_+)$ convergence on $L^r(\mu; E)$ ($1 < r < \infty$): if
$\xi_n \rightharpoonup \xi_0$ weakly in $L^r(\mu; E)$ and
$(\Phi'(\xi_n) - \Phi'(\xi_0))(\xi_n - \xi_0) \to 0$, then $\xi_n \to \xi_0$ strongly in
$L^r(\mu; E)$. -/
theorem tendsto_lp_of_tendsto_toWeakSpace_of_tendsto_lpNormRpowDeriv_sub_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) {ξ : ℕ → Lp E (ENNReal.ofReal r) μ} {ξ₀ : Lp E (ENNReal.ofReal r) μ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal r) μ) (ξ n))
      atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal r) μ) ξ₀)))
    (hzero : Tendsto
      (fun n ↦ (lpNormRpowDeriv E μ r (ξ n) - lpNormRpowDeriv E μ r ξ₀) (ξ n - ξ₀))
      atTop (𝓝 0)) :
    Tendsto ξ atTop (𝓝 ξ₀) :=
  tendsto_lp_of_tendsto_toWeakSpace_of_limsup_lpNormRpowDeriv_sub_nonpos μ hr hw
    fun ε hε ↦ (tendsto_order.mp hzero).2 ε hε

end LpNormRpow

/-! ### Part 4: Non-constant $L^2([0, 1])$ witness -/

section UnitIntervalL2Witness

/-- Non-constant $L^2([0, 1])$ realization: for $\mu = \mathrm{volume}\mathbin{\llcorner}[0, 1]$
and $r = 2$, the identity function $x \mapsto x$ defines $u \in L^2(\mu)$ with
$\Phi(u) = \frac{1}{6}$, $\Phi'(u)(u) = \frac{1}{3}$, and $(\Phi'(u) - \Phi'(0))(u - 0) > 0$. -/
theorem lpNormRpowFunctional_id_unitInterval :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    ContDiff ℝ 1 (lpNormRpowFunctional ℝ μ 2) ∧
      ∃ u : Lp ℝ (ENNReal.ofReal 2) μ,
        (∀ᵐ x ∂μ, (u : ℝ → ℝ) x = x) ∧
          lpNormRpowFunctional ℝ μ 2 u = 1 / 6 ∧
          lpNormRpowDeriv ℝ μ 2 u u = 1 / 3 ∧
          0 < (lpNormRpowDeriv ℝ μ 2 u - lpNormRpowDeriv ℝ μ 2 0) (u - 0) := by
  intro μ hfact
  have hmem : MemLp (fun x : ℝ ↦ x) (ENNReal.ofReal 2) μ :=
    (memLp_top_of_bound aestronglyMeasurable_id 1
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)).mono_exponent
      le_top
  let u : Lp ℝ (ENNReal.ofReal 2) μ := hmem.toLp (fun x ↦ x)
  have hint_sq : ∫ x, x ^ 2 ∂μ = 1 / 3 := by
    have heq : ∫ x, x ^ 2 ∂μ = ∫ x in (0 : ℝ)..1, x ^ 2 := by
      dsimp only [μ]
      rw [intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [heq]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      have := (hasDerivAt_pow 3 x).div_const 3; convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  have hval : lpNormRpowFunctional ℝ μ 2 u = 1 / 6 := by
    rw [lpNormRpowFunctional_apply]
    have hae : (fun x ↦ ‖(u : ℝ → ℝ) x‖ ^ (2 : ℝ)) =ᵐ[μ] fun x ↦ x ^ 2 := by
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, hint_sq]; norm_num
  have hderiv_val : lpNormRpowDeriv ℝ μ 2 u u = 1 / 3 := by
    rw [lpNormRpowDeriv_apply μ one_lt_two]
    have hae : (fun x ↦ ⟪rpowVec 2 ((u : ℝ → ℝ) x), (u : ℝ → ℝ) x⟫) =ᵐ[μ] fun x ↦ x ^ 2 := by
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [inner_rpowVec_self one_lt_two, hx, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, hint_sq]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, lpNormRpowFunctional_zero] at hval; norm_num at hval
  exact ⟨contDiff_lpNormRpowFunctional μ one_lt_two, u, hmem.coeFn_toLp, hval, hderiv_val,
    lpNormRpowDeriv_sub_apply_self_pos μ one_lt_two hu_ne⟩

end UnitIntervalL2Witness

end DoublePhase
