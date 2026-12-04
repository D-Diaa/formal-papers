module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Weighted Schur's Test for Integral Operators on $L^2$

Let $(X, \mu)$ be an $s$-finite measure space, let $k : X \times X \to [0, \infty]$ be an
a.e. measurable kernel, and let $p, q : X \to [0, \infty]$ be a.e. measurable weights taking
values in $(0, \infty)$ almost everywhere. If there exist constants $A, B \in [0, \infty]$ such
that
$$
  \int k(x, y) p(y) \, d\mu(y) \le A q(x) \quad \text{for } \mu\text{-a.e. } x
  \qquad \text{and} \qquad
  \int k(x, y) q(x) \, d\mu(x) \le B p(y) \quad \text{for } \mu\text{-a.e. } y,
$$
then for every a.e. measurable $g : X \to [0, \infty]$,
$$
  \int \Bigl(\int k(x, y) g(y) \, d\mu(y)\Bigr)^2 d\mu(x) \le A B \int g(y)^2 \, d\mu(y).
$$
In particular, if $K : X \times X \to \mathbb{C}$ is an a.e. strongly measurable kernel with
$|K(x, y)| \le k(x, y)$ almost everywhere and finite weight constants $\alpha_0, \beta_0 \ge 0$,
then the integral operator $(T f)(x) = \int K(x, y) f(y) \, d\mu(y)$ defines a bounded
$\mathbb{C}$-linear operator $T : L^2(\mu) \to L^2(\mu)$ with operator norm
$\|T\| \le \sqrt{\alpha_0 \beta_0}$, and its Hilbert-space adjoint $T^*$ is given by the
conjugate-transpose kernel $K^*(x, y) = \overline{K(y, x)}$.

## Main declarations

* `MeasureTheory.weightedSchurTest_lintegral`: weighted Schur test on $[0, \infty]$-valued
  functions.
* `MeasureTheory.weightedSchurIntegralOp`: bounded integral operator on $L^2(\mu; \mathbb{C})$
  under weighted Schur row and column bounds.
* `MeasureTheory.weightedSchurIntegralOp_ae`: almost-everywhere pointwise integral formula for
  `weightedSchurIntegralOp`.
* `MeasureTheory.norm_weightedSchurIntegralOp_le`: operator norm bound
  $\|T\| \le \sqrt{\alpha_0 \beta_0}$.
* `MeasureTheory.adjoint_weightedSchurIntegralOp_eq`: identification of the adjoint of
  `weightedSchurIntegralOp` with the integral operator induced by the conjugate-transpose kernel.

## Source correspondence

* S. R. Garcia, J. Mashreghi, and W. T. Ross, *Operator Theory by Example*, Oxford Graduate
  Texts in Mathematics 30, Oxford University Press, 2023, Chapter 3 (Weighted Schur's test,
  p. 77).
-/

public section

noncomputable section

open Filter Function
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

section WeightedSchurLintegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise square-root factorization `a * c = (a * b) ^ (1/2) * (a * (c ^ 2 / b)) ^ (1/2)` in
`ℝ≥0∞` for `0 < b < ∞`. -/
private lemma ennreal_mul_eq_rpow_half_mul_rpow_half_div (a : ℝ≥0∞) {b : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) (c : ℝ≥0∞) :
    a * c = (a * b) ^ ((1 : ℝ) / 2) * (a * (c ^ (2 : ℝ) / b)) ^ ((1 : ℝ) / 2) := by
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  have ha : a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2) = a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf]
    norm_num
  have hbc : b ^ ((1 : ℝ) / 2) * (c ^ (2 : ℝ) / b) ^ ((1 : ℝ) / 2) = c := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.mul_div_cancel hb0 hbtop,
      ← ENNReal.rpow_mul]
    norm_num
  calc a * c = (a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2)) *
        (b ^ ((1 : ℝ) / 2) * (c ^ (2 : ℝ) / b) ^ ((1 : ℝ) / 2)) := by
          rw [ha, hbc]
    _ = (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) *
          (a ^ ((1 : ℝ) / 2) * (c ^ (2 : ℝ) / b) ^ ((1 : ℝ) / 2)) := by
          ring

/-- Weighted Schur test in `ℝ≥0∞` when the kernel and weights are Borel measurable; see
`MeasureTheory.weightedSchurTest_lintegral` for the a.e. measurable version. -/
private theorem weightedSchurTest_lintegral_of_measurable [SFinite μ]
    {k : α → α → ℝ≥0∞} (hk : Measurable (uncurry k))
    {p q : α → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (hp_pos : ∀ᵐ x ∂μ, p x ≠ 0 ∧ p x ≠ ⊤) (hq_pos : ∀ᵐ x ∂μ, q x ≠ 0 ∧ q x ≠ ⊤)
    {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y * p y ∂μ ≤ A * q x)
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, k x y * q x ∂μ ≤ B * p y)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ) ∂μ ≤ A * B * ∫⁻ y, g y ^ (2 : ℝ) ∂μ := by
  have hkx : ∀ x, Measurable fun y ↦ k x y := fun x ↦ hk.comp measurable_prodMk_left
  have hky : ∀ y, Measurable fun x ↦ k x y := fun y ↦ hk.comp measurable_prodMk_right
  have hholder : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ) ≤
      A * ∫⁻ y, (k x y * q x) * (g y ^ (2 : ℝ) / p y) ∂μ := by
    filter_upwards [hA, hq_pos] with x hxA hx_q
    have hf₁ : AEMeasurable (fun y ↦ (k x y * p y) ^ ((1 : ℝ) / 2)) μ :=
      ((hkx x).mul hp).pow_const _ |>.aemeasurable
    have hf₂ : AEMeasurable (fun y ↦ (k x y * (g y ^ (2 : ℝ) / p y)) ^ ((1 : ℝ) / 2)) μ :=
      (((hkx x).aemeasurable.mul ((hg.pow_const _).div hp.aemeasurable)).pow_const _)
    have hcs : ∫⁻ y, k x y * g y ∂μ ≤
        (∫⁻ y, ((k x y * p y) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
          (∫⁻ y, ((k x y * (g y ^ (2 : ℝ) / p y)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ∂μ) ^
            ((1 : ℝ) / 2) := by
      calc ∫⁻ y, k x y * g y ∂μ
          = ∫⁻ y, (k x y * p y) ^ ((1 : ℝ) / 2) *
              (k x y * (g y ^ (2 : ℝ) / p y)) ^ ((1 : ℝ) / 2) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hp_pos] with y hy
            exact ennreal_mul_eq_rpow_half_mul_rpow_half_div (k x y) hy.1 hy.2 (g y)
        _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hholder hf₁ hf₂
    have hsq1 : ∀ y, ((k x y * p y) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = k x y * p y := fun y ↦ by
      rw [← ENNReal.rpow_mul]
      norm_num
    have hsq2 : ∀ y, ((k x y * (g y ^ (2 : ℝ) / p y)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
        k x y * (g y ^ (2 : ℝ) / p y) := fun y ↦ by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp_rw [hsq1, hsq2] at hcs
    calc (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ)
        ≤ ((∫⁻ y, k x y * p y ∂μ) ^ ((1 : ℝ) / 2) *
            (∫⁻ y, k x y * (g y ^ (2 : ℝ) / p y) ∂μ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hcs (by norm_num)
      _ = (∫⁻ y, k x y * p y ∂μ) * ∫⁻ y, k x y * (g y ^ (2 : ℝ) / p y) ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
      _ ≤ (A * q x) * ∫⁻ y, k x y * (g y ^ (2 : ℝ) / p y) ∂μ := by
          gcongr
      _ = A * (q x * ∫⁻ y, k x y * (g y ^ (2 : ℝ) / p y) ∂μ) := by
          ring
      _ = A * ∫⁻ y, (k x y * q x) * (g y ^ (2 : ℝ) / p y) ∂μ := by
          rw [← lintegral_const_mul' (q x) _ hx_q.2]
          congr 1
          refine lintegral_congr fun y ↦ ?_
          ring
  have hjoint : AEMeasurable (uncurry fun x y ↦ (k x y * q x) * (g y ^ (2 : ℝ) / p y))
      (μ.prod μ) :=
    ((hk.mul (hq.comp measurable_fst)).aemeasurable).mul
      ((hg.pow_const _).div hp.aemeasurable).comp_snd
  calc ∫⁻ x, (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, A * ∫⁻ y, (k x y * q x) * (g y ^ (2 : ℝ) / p y) ∂μ ∂μ :=
        lintegral_mono_ae hrow
    _ = A * ∫⁻ x, ∫⁻ y, (k x y * q x) * (g y ^ (2 : ℝ) / p y) ∂μ ∂μ :=
        lintegral_const_mul'' _ hjoint.lintegral_prod_right'
    _ = A * ∫⁻ y, ∫⁻ x, (k x y * q x) * (g y ^ (2 : ℝ) / p y) ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hjoint]
    _ = A * ∫⁻ y, (∫⁻ x, k x y * q x ∂μ) * (g y ^ (2 : ℝ) / p y) ∂μ := by
        congr 1
        refine lintegral_congr fun y ↦ ?_
        exact lintegral_mul_const _ ((hky y).mul hq)
    _ ≤ A * ∫⁻ y, (B * p y) * (g y ^ (2 : ℝ) / p y) ∂μ := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [hB] with y hyB
        gcongr
    _ = A * B * ∫⁻ y, p y * (g y ^ (2 : ℝ) / p y) ∂μ := by
        have hmeas_y : AEMeasurable (fun y ↦ p y * (g y ^ (2 : ℝ) / p y)) μ :=
          hp.aemeasurable.mul ((hg.pow_const _).div hp.aemeasurable)
        have hrew : ∀ y, (B * p y) * (g y ^ (2 : ℝ) / p y) =
            B * (p y * (g y ^ (2 : ℝ) / p y)) := fun y ↦ by ring
        simp_rw [hrew]
        rw [lintegral_const_mul'' _ hmeas_y, mul_assoc]
    _ = A * B * ∫⁻ y, g y ^ (2 : ℝ) ∂μ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hp_pos] with y hy
        exact ENNReal.mul_div_cancel hy.1 hy.2

/-- **Weighted Schur's test.** Let `k : α → α → ℝ≥0∞` be an a.e. measurable kernel and let
`p q : α → ℝ≥0∞` be a.e. measurable weights that are finite and strictly positive almost
everywhere. If `∫⁻ y, k x y * p y ∂μ ≤ A * q x` for almost every `x` and
`∫⁻ x, k x y * q x ∂μ ≤ B * p y` for almost every `y`, then for every a.e. measurable
`g : α → ℝ≥0∞`,
`∫⁻ x, (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ) ∂μ ≤ A * B * ∫⁻ y, g y ^ (2 : ℝ) ∂μ`. -/
theorem weightedSchurTest_lintegral [SFinite μ]
    {k : α → α → ℝ≥0∞} (hk : AEMeasurable (uncurry k) (μ.prod μ))
    {p q : α → ℝ≥0∞} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, p x ≠ 0 ∧ p x ≠ ⊤) (hq_pos : ∀ᵐ x ∂μ, q x ≠ 0 ∧ q x ≠ ⊤)
    {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, k x y * p y ∂μ ≤ A * q x)
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, k x y * q x ∂μ ≤ B * p y)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂μ) ^ (2 : ℝ) ∂μ ≤ A * B * ∫⁻ y, g y ^ (2 : ℝ) ∂μ := by
  let k' : α → α → ℝ≥0∞ := curry (hk.mk _)
  let p' : α → ℝ≥0∞ := hp.mk _
  let q' : α → ℝ≥0∞ := hq.mk _
  have hrow_k : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, k x y = k' x y := Measure.ae_ae_of_ae_prod hk.ae_eq_mk
  have hcol_k : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, k x y = k' x y := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hk.ae_eq_mk)
  have hp_pos' : ∀ᵐ x ∂μ, p' x ≠ 0 ∧ p' x ≠ ⊤ := by
    filter_upwards [hp_pos, hp.ae_eq_mk] with x hx hxeq
    dsimp only [p']
    rwa [← hxeq]
  have hq_pos' : ∀ᵐ x ∂μ, q' x ≠ 0 ∧ q' x ≠ ⊤ := by
    filter_upwards [hq_pos, hq.ae_eq_mk] with x hx hxeq
    dsimp only [q']
    rwa [← hxeq]
  have hA' : ∀ᵐ x ∂μ, ∫⁻ y, k' x y * p' y ∂μ ≤ A * q' x := by
    filter_upwards [hA, hrow_k, hq.ae_eq_mk] with x hx hxk hxq
    dsimp only [q']
    rw [← hxq]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hx
    filter_upwards [hxk, hp.ae_eq_mk] with y hyk hyp
    dsimp only [p']
    rw [hyk, hyp]
  have hB' : ∀ᵐ y ∂μ, ∫⁻ x, k' x y * q' x ∂μ ≤ B * p' y := by
    filter_upwards [hB, hcol_k, hp.ae_eq_mk] with y hy hyk hyp
    dsimp only [p']
    rw [← hyp]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hy
    filter_upwards [hyk, hq.ae_eq_mk] with x hxk hxq
    dsimp only [q']
    rw [hxk, hxq]
  have hk'_meas : Measurable (uncurry k') := by
    simpa only [k', uncurry_curry] using hk.measurable_mk
  have hmain := weightedSchurTest_lintegral_of_measurable hk'_meas hp.measurable_mk
    hq.measurable_mk hp_pos' hq_pos' hA' hB' hg
  refine le_of_eq_of_le (lintegral_congr_ae ?_) hmain
  filter_upwards [hrow_k] with x hxk
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hxk] with y hy
  rw [hy]

end WeightedSchurLintegral

section WeightedSchurOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Row and column weighted Schur bounds on `‖K x y‖ₑ` derived from a majorizing kernel `k`. -/
private lemma enorm_weightedSchur_bounds
    {K : α → α → ℂ} {k : α → α → ℝ≥0}
    (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞)) :
    (∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞)) ∧
      (∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞)) := by
  have hrow_k : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖K x y‖₊ ≤ k x y := Measure.ae_ae_of_ae_prod hKk
  have hcol_k : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ‖K x y‖₊ ≤ k x y := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hKk)
  refine ⟨?_, ?_⟩
  · filter_upwards [hA, hrow_k] with x hx hxk
    refine (lintegral_mono_ae ?_).trans hx
    filter_upwards [hxk] with y hy
    have hy' : ‖K x y‖ₑ ≤ (k x y : ℝ≥0∞) := by
      simpa only [eNorm_eq_nnNorm, ENNReal.coe_le_coe] using hy
    gcongr
  · filter_upwards [hB, hcol_k] with y hy hyk
    refine (lintegral_mono_ae ?_).trans hy
    filter_upwards [hyk] with x hx
    have hx' : ‖K x y‖ₑ ≤ (k x y : ℝ≥0∞) := by
      simpa only [eNorm_eq_nnNorm, ENNReal.coe_le_coe] using hx
    gcongr

/-- Weighted `L²` dominating integral bound for `x ↦ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ`. -/
private lemma weightedSchur_lintegral_enorm_mul_le
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {k : α → α → ℝ≥0} (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞))
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ) ∂μ ≤
      (α₀ : ℝ≥0∞) * (β₀ : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ := by
  obtain ⟨hA', hB'⟩ := enorm_weightedSchur_bounds hKk hA hB
  have hp_pos' : ∀ᵐ x ∂μ, (p x : ℝ≥0∞) ≠ 0 ∧ (p x : ℝ≥0∞) ≠ ⊤ :=
    hp_pos.mono fun x hx ↦ ⟨ENNReal.coe_ne_zero.mpr hx.ne', ENNReal.coe_ne_top⟩
  have hq_pos' : ∀ᵐ x ∂μ, (q x : ℝ≥0∞) ≠ 0 ∧ (q x : ℝ≥0∞) ≠ ⊤ :=
    hq_pos.mono fun x hx ↦ ⟨ENNReal.coe_ne_zero.mpr hx.ne', ENNReal.coe_ne_top⟩
  exact weightedSchurTest_lintegral hK.eNorm hp.coe_nnreal_ennreal
    hq.coe_nnreal_ennreal hp_pos' hq_pos' hA' hB' hf.eNorm

/-- For `f ∈ L²(μ)`, the integrand `y ↦ K x y * f y` is integrable for almost every `x`. -/
private lemma weightedSchur_ae_integrable
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {k : α → α → ℝ≥0} (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞))
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * f y) μ := by
  have hfin_int : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ) ∂μ < ⊤ := by
    refine (weightedSchur_lintegral_enorm_mul_le hK hKk hp hq hp_pos hq_pos hA hB
      hf.aestronglyMeasurable).trans_lt ?_
    have hf2 : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat, one_div] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hf2
  have hmeas_sq : AEMeasurable (fun x ↦ (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ)) μ :=
    ((hK.eNorm.mul hf.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right').pow_const _
  have hae_fin : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ < ⊤ := by
    filter_upwards [ae_lt_top' hmeas_sq hfin_int.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hx
  filter_upwards [hae_fin,
    (hK.mul hf.aestronglyMeasurable.comp_snd).prodMk_left] with x hx hx_meas
  refine ⟨hx_meas, ?_⟩
  have hnorm : ∫⁻ y, ‖K x y * f y‖ₑ ∂μ = ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ := by
    simp only [eNorm_mul]
  rw [HasFiniteIntegral, hnorm]
  exact hx

/-- `L²` seminorm bound for the integral operator under weighted Schur conditions. -/
private lemma weightedSchur_eLpNorm_le
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {k : α → α → ℝ≥0} (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞))
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ∫ y, K x y * f y ∂μ) 2 μ ≤
      ENNReal.ofReal (Real.sqrt ((α₀ : ℝ) * (β₀ : ℝ))) * eLpNorm f 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ y, K x y * f y ∂μ) μ :=
    (hK.mul hf.comp_snd).integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  have h1 : ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    simp only [eNorm_mul, le_rfl]
  calc (∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹
      ≤ ((α₀ : ℝ≥0∞) * (β₀ : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow (h1.trans
          (weightedSchur_lintegral_enorm_mul_le hK hKk hp hq hp_pos hq_pos hA hB hf))
          (by norm_num)
    _ = ((α₀ : ℝ≥0∞) * (β₀ : ℝ≥0∞)) ^ (2 : ℝ)⁻¹ *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt ((α₀ : ℝ) * (β₀ : ℝ))) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
        congr 1
        rw [← ENNReal.coe_mul, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num),
          ← ENNReal.ofReal_coe_nnreal, Real.sqrt_eq_rpow, NNReal.coe_rpow, NNReal.coe_mul,
          one_div]

/-- `L²` membership for the integral operator under weighted Schur conditions. -/
private lemma weightedSchur_memLp
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {k : α → α → ℝ≥0} (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞))
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ ∫ y, K x y * f y ∂μ) 2 μ :=
  (weightedSchur_eLpNorm_le hK hKk hp hq hp_pos hq_pos hA hB hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- **Weighted Schur integral operator on `L²(μ; ℂ)`.** Given an a.e. strongly measurable kernel
`K : α → α → ℂ` dominated almost everywhere by `k : α → α → ℝ≥0`, positive a.e. measurable
weights `p, q : α → ℝ≥0`, and constants `α₀, β₀ : ℝ≥0` satisfying
`∫⁻ y, k x y * p y ∂μ ≤ α₀ * q x` a.e. and `∫⁻ x, k x y * q x ∂μ ≤ β₀ * p y` a.e.,
constructs the bounded `ℂ`-linear operator `f ↦ (x ↦ ∫ y, K x y * f y ∂μ)` on `Lp ℂ 2 μ`. -/
def weightedSchurIntegralOp
    (K : α → α → ℂ) (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    (k : α → α → ℝ≥0) (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    (p q : α → ℝ≥0) (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    (α₀ β₀ : ℝ≥0)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (weightedSchur_memLp hK hKk hp hq hp_pos hq_pos hA hB (Lp.memLp f)).toLp
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [weightedSchur_ae_integrable hK hKk hp hq hp_pos hq_pos hA hB (Lp.memLp f),
          weightedSchur_ae_integrable hK hKk hp hq hp_pos hq_pos hA hB (Lp.memLp g)] with
          x hf hg
        rw [Pi.add_apply, ← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Real.sqrt ((α₀ : ℝ) * (β₀ : ℝ))) fun f ↦ by
      refine (Lp.norm_toLp _
        (weightedSchur_memLp hK hKk hp hq hp_pos hq_pos hA hB (Lp.memLp f))).trans_le
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, MeasureTheory.Lp.eNorm_def]
      exact weightedSchur_eLpNorm_le hK hKk hp hq hp_pos hq_pos hA hB
        (Lp.memLp f).aestronglyMeasurable

section WeightedSchurIntegralOpAPI

variable {K : α → α → ℂ} {hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)}
  {k : α → α → ℝ≥0} {hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2}
  {p q : α → ℝ≥0} {hp : AEMeasurable p μ} {hq : AEMeasurable q μ}
  {hp_pos : ∀ᵐ x ∂μ, 0 < p x} {hq_pos : ∀ᵐ x ∂μ, 0 < q x}
  {α₀ β₀ : ℝ≥0}
  {hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞)}
  {hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞)}

/-- Almost-everywhere pointwise representation of `weightedSchurIntegralOp`. -/
theorem weightedSchurIntegralOp_ae (f : Lp ℂ 2 μ) :
    (weightedSchurIntegralOp K hK k hKk p q hp hq hp_pos hq_pos α₀ β₀ hA hB f : α → ℂ) =ᵐ[μ]
      fun x ↦ ∫ y, K x y * f y ∂μ :=
  MemLp.coeFn_toLp (weightedSchur_memLp hK hKk hp hq hp_pos hq_pos hA hB (Lp.memLp f))

/-- Characterization of equality with the image of `f` under `weightedSchurIntegralOp`. -/
@[simp]
theorem weightedSchurIntegralOp_eq_iff {f g : Lp ℂ 2 μ} :
    weightedSchurIntegralOp K hK k hKk p q hp hq hp_pos hq_pos α₀ β₀ hA hB f = g ↔
      (fun x ↦ ∫ y, K x y * f y ∂μ) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (weightedSchurIntegralOp_ae f).symm,
    fun h ↦ Lp.ext ((weightedSchurIntegralOp_ae f).trans h)⟩

/-- **Weighted Schur operator norm bound**: `‖weightedSchurIntegralOp ...‖ ≤ √(α₀ β₀)`. -/
theorem norm_weightedSchurIntegralOp_le :
    ‖weightedSchurIntegralOp K hK k hKk p q hp hq hp_pos hq_pos α₀ β₀ hA hB‖ ≤
      Real.sqrt ((α₀ : ℝ) * (β₀ : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end WeightedSchurIntegralOpAPI

/-- Joint integrability of `(x, y) ↦ star (K x y) * star (f y) * g x` on `μ.prod μ` for
`f, g ∈ L²(μ)` when `K` satisfies weighted Schur bounds. -/
private lemma weightedSchur_integrable_prod
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {k : α → α → ℝ≥0} (hKk : ∀ᵐ z : α × α ∂μ.prod μ, ‖K z.1 z.2‖₊ ≤ k z.1 z.2)
    {p q : α → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    {α₀ β₀ : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, (k x y : ℝ≥0∞) * (p y : ℝ≥0∞) ∂μ ≤ (α₀ : ℝ≥0∞) * (q x : ℝ≥0∞))
    (hB : ∀ᵐ y ∂μ, ∫⁻ x, (k x y : ℝ≥0∞) * (q x : ℝ≥0∞) ∂μ ≤ (β₀ : ℝ≥0∞) * (p y : ℝ≥0∞))
    (f g : Lp ℂ 2 μ) :
    Integrable (uncurry fun x y ↦ star (K x y) * star (f y) * g x) (μ.prod μ) := by
  have hf := Lp.memLp f
  have hg := Lp.memLp g
  refine ⟨(hK.star.mul hf.aestronglyMeasurable.star.comp_snd).mul
    hg.aestronglyMeasurable.comp_fst, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ z : α × α, ‖star (K z.1 z.2) * star (f z.2) * g z.1‖ₑ =
      (‖K z.1 z.2‖ₑ * ‖f z.2‖ₑ) * ‖g z.1‖ₑ := fun z ↦ by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    simp only [nnNorm_mul, nnNorm_star, ENNReal.coe_mul]
  dsimp only [uncurry]
  simp_rw [hnorm]
  have hmeas_prod : AEMeasurable (fun z : α × α ↦ (‖K z.1 z.2‖ₑ * ‖f z.2‖ₑ) * ‖g z.1‖ₑ)
      (μ.prod μ) :=
    ((hK.eNorm.mul hf.aestronglyMeasurable.eNorm.comp_snd).mul
      hg.aestronglyMeasurable.eNorm.comp_fst)
  rw [lintegral_prod _ hmeas_prod]
  have hcs : ∫⁻ x, ∫⁻ y, (‖K x y‖ₑ * ‖f y‖ₑ) * ‖g x‖ₑ ∂μ ∂μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
        (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
    have hpull : ∀ x, ∫⁻ y, (‖K x y‖ₑ * ‖f y‖ₑ) * ‖g x‖ₑ ∂μ =
        (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) * ‖g x‖ₑ := fun x ↦
      lintegral_mul_const' _ _ (eNorm_ne_top)
    simp_rw [hpull]
    have hholder : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have hf1 : AEMeasurable (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) μ :=
      (hK.eNorm.mul hf.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right'
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hholder hf1 hg.aestronglyMeasurable.eNorm
  refine hcs.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine (ENNReal.rpow_le_rpow
      (weightedSchur_lintegral_enorm_mul_le hK hKk hp hq hp_pos hq_pos hA hB
        hf.aestronglyMeasurable) (by norm_num)).trans_lt ?_
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
    have hf2 : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat, one_div] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hf2
  · have hg2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      have h := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat, one_div] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr hg2

/-- **Adjoint of a weighted Schur integral operator.** If `T₁` and `T₂` are weighted Schur
integral operators on `Lp ℂ 2 μ` with kernels `K₁` and `K₂` satisfying
`K₂(x, y) = star (K₁(y, x))` almost everywhere with respect to `μ.prod μ`, then
`ContinuousLinearMap.adjoint T₁ = T₂`. -/
theorem adjoint_weightedSchurIntegralOp_eq
    {K₁ K₂ : α → α → ℂ}
    {hK₁ : AEStronglyMeasurable (uncurry K₁) (μ.prod μ)}
    {hK₂ : AEStronglyMeasurable (uncurry K₂) (μ.prod μ)}
    {k₁ k₂ : α → α → ℝ≥0}
    {hKk₁ : ∀ᵐ z : α × α ∂μ.prod μ, ‖K₁ z.1 z.2‖₊ ≤ k₁ z.1 z.2}
    {hKk₂ : ∀ᵐ z : α × α ∂μ.prod μ, ‖K₂ z.1 z.2‖₊ ≤ k₂ z.1 z.2}
    {p₁ q₁ p₂ q₂ : α → ℝ≥0}
    {hp₁ : AEMeasurable p₁ μ} {hq₁ : AEMeasurable q₁ μ}
    {hp₂ : AEMeasurable p₂ μ} {hq₂ : AEMeasurable q₂ μ}
    {hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁ x} {hq₁_pos : ∀ᵐ x ∂μ, 0 < q₁ x}
    {hp₂_pos : ∀ᵐ x ∂μ, 0 < p₂ x} {hq₂_pos : ∀ᵐ x ∂μ, 0 < q₂ x}
    {α₁ β₁ α₂ β₂ : ℝ≥0}
    {hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, (k₁ x y : ℝ≥0∞) * (p₁ y : ℝ≥0∞) ∂μ ≤ (α₁ : ℝ≥0∞) * (q₁ x : ℝ≥0∞)}
    {hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, (k₁ x y : ℝ≥0∞) * (q₁ x : ℝ≥0∞) ∂μ ≤ (β₁ : ℝ≥0∞) * (p₁ y : ℝ≥0∞)}
    {hA₂ : ∀ᵐ x ∂μ, ∫⁻ y, (k₂ x y : ℝ≥0∞) * (p₂ y : ℝ≥0∞) ∂μ ≤ (α₂ : ℝ≥0∞) * (q₂ x : ℝ≥0∞)}
    {hB₂ : ∀ᵐ y ∂μ, ∫⁻ x, (k₂ x y : ℝ≥0∞) * (q₂ x : ℝ≥0∞) ∂μ ≤ (β₂ : ℝ≥0∞) * (p₂ y : ℝ≥0∞)}
    (hK_adj : ∀ᵐ z : α × α ∂μ.prod μ, K₂ z.1 z.2 = star (K₁ z.2 z.1)) :
    ContinuousLinearMap.adjoint
      (weightedSchurIntegralOp K₁ hK₁ k₁ hKk₁ p₁ q₁ hp₁ hq₁ hp₁_pos hq₁_pos α₁ β₁ hA₁ hB₁) =
      weightedSchurIntegralOp K₂ hK₂ k₂ hKk₂ p₂ q₂ hp₂ hq₂ hp₂_pos hq₂_pos α₂ β₂ hA₂ hB₂ := by
  set T₁ := weightedSchurIntegralOp K₁ hK₁ k₁ hKk₁ p₁ q₁ hp₁ hq₁ hp₁_pos hq₁_pos α₁ β₁ hA₁ hB₁
  set T₂ := weightedSchurIntegralOp K₂ hK₂ k₂ hKk₂ p₂ q₂ hp₂ hq₂ hp₂_pos hq₂_pos α₂ β₂ hA₂ hB₂
  have h1 : ∀ f g, ⟪T₁ f, g⟫_ℂ = ∫ x, ∫ y, star (K₁ x y) * star (f y) * g x ∂μ ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weightedSchurIntegralOp_ae (K := K₁) (hK := hK₁) (k := k₁) (hKk := hKk₁)
      (p := p₁) (q := q₁) (hp := hp₁) (hq := hq₁) (hp_pos := hp₁_pos) (hq_pos := hq₁_pos)
      (α₀ := α₁) (β₀ := β₁) (hA := hA₁) (hB := hB₁) f] with x hx
    rw [RCLike.inner_apply', hx, RCLike.star_def, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_mul]
  have h2 : ∀ f g, ⟪f, T₂ g⟫_ℂ = ∫ y, ∫ x, K₂ y x * star (f y) * g x ∂μ ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weightedSchurIntegralOp_ae (K := K₂) (hK := hK₂) (k := k₂) (hKk := hKk₂)
      (p := p₂) (q := q₂) (hp := hp₂) (hq := hq₂) (hp_pos := hp₂_pos) (hq_pos := hq₂_pos)
      (α₀ := α₂) (β₀ := β₂) (hA := hA₂) (hB := hB₂) g] with y hy
    rw [RCLike.inner_apply', hy, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    rw [← RCLike.star_def]
    ring
  have hadj_ae : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, K₂ y x = star (K₁ x y) :=
    Measure.ae_ae_of_ae_prod hK_adj
  have h12 : ∀ f g, ⟪T₁ f, g⟫_ℂ = ⟪f, T₂ g⟫_ℂ := by
    intro f g
    have hfubini : ∫ x, ∫ y, star (K₁ x y) * star (f y) * g x ∂μ ∂μ =
        ∫ y, ∫ x, star (K₁ x y) * star (f y) * g x ∂μ ∂μ :=
      integral_integral_swap
        (weightedSchur_integrable_prod hK₁ hKk₁ hp₁ hq₁ hp₁_pos hq₁_pos hA₁ hB₁ f g)
    rw [h1, h2, hfubini]
    refine integral_congr_ae ?_
    filter_upwards [hadj_ae] with y hy
    refine integral_congr_ae ?_
    filter_upwards [hy] with x hx
    rw [hx]
  symm
  refine ContinuousLinearMap.eq_adjoint_iff T₂ T₁ |>.mpr fun g f ↦ ?_
  rw [← inner_conj_symm (T₂ g) f, ← h12 f g, inner_conj_symm]

end WeightedSchurOperator

end MeasureTheory
