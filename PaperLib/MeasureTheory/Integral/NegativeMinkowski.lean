module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Minkowski's Integral Inequality for Negative Powers and Layer-Cake $L^p$ Bounds

This module develops two complementary integral inequalities for $L^p$ functionals on general
s-finite measure spaces:

1. **Reverse Jensen and Minkowski's integral inequality for negative powers $p < 0$**:
   in both extended nonnegative (`ℝ≥0∞`) and real Bochner (`ℝ`) forms. The `ℝ≥0∞` theorem
   requires no integrability hypotheses and holds for every jointly a.e. measurable integrand on
   a product of s-finite measure spaces. In the real Bochner setting, integrability of both
   $x \mapsto \bigl(\int_Y f(x, y)\,\mathrm{d}\nu\bigr)^p$ and
   $y \mapsto \bigl(\int_X f(x, y)^p\,\mathrm{d}\mu\bigr)^{1/p}$ is proved automatically from
   $f(x, \cdot) \in L^1(\nu)$ and $f(\cdot, y)^p \in L^1(\mu)$.
2. **Zhang's layer-cake $L^p$ inequality for $p \ge 1$**:
   combining `TauCeti.lintegral_Lp_lintegral_le` (Minkowski's integral inequality for $p \ge 1$)
   with the closed-superlevel layer-cake representation bounds the $L^p(\mu)$ functional by the
   integral of $\mu(\{x \mid t \le f(x)\})^{1/p}$ over $t \in (0, \infty)$, in both `ℝ≥0∞` and
   real Bochner forms (with automatic $L^p$ integrability under the non-infinite-superlevel
   guard).
3. **Equality, strict-inequality, and sharpness witnesses** on nontrivial carriers (`Fin 2` with
   counting measure and `ℝ` with Lebesgue measure).

## Main declarations

- `MeasureTheory.lintegral_rpow_neg_le`: reverse Jensen inequality in `ℝ≥0∞` for $p < 0$ on a
  nonzero finite measure space.
- `MeasureTheory.lintegral_minkowski_neg`: Minkowski's integral inequality in `ℝ≥0∞` for $p < 0$
  on s-finite measure spaces.
- `MeasureTheory.integrable_integral_rpow_of_neg`,
  `MeasureTheory.integrable_rpow_inv_integral_of_neg`,
  `MeasureTheory.integral_minkowski_neg`: automatic integrability and real Bochner Minkowski
  integral inequality for $p < 0$.
- `MeasureTheory.lintegral_rpow_le_lintegral_distribution`: extended-real layer-cake $L^p$ bound
  for $p \ge 1$ via closed superlevel sets.
- `MeasureTheory.integrable_rpow_of_integrableOn_distribution`,
  `MeasureTheory.integral_rpow_le_integral_distribution`: automatic $L^p$ integrability and real
  Bochner layer-cake $L^p$ bound for $p \ge 1$.
- `MeasureTheory.integral_minkowski_neg_eq_of_mul`,
  `MeasureTheory.integral_minkowski_neg_eq_witness_fin2`,
  `MeasureTheory.integral_minkowski_neg_lt_witness_fin2`,
  `MeasureTheory.integral_rpow_eq_integral_distribution_indicator`,
  `MeasureTheory.integral_rpow_lt_integral_distribution_witness`,
  `MeasureTheory.not_integrable_const_one_of_distribution_top`:
  equality, strict-inequality, and hypothesis-sharpness witnesses.
-/

@[expose] public section

open Filter Set Function
open scoped ENNReal

namespace MeasureTheory

/-! ### Part 1: Reverse Jensen and Minkowski's integral inequality for negative powers -/

section ENNRealNegativeMinkowski

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Auxiliary Hölder-conjugate pair `((1 - p) / (-p), 1 - p)` associated with `p < 0`. -/
private lemma holderConjugate_neg_pair {p : ℝ} (hp : p < 0) :
    ((1 - p) / (-p)).HolderConjugate (1 - p) := by
  rw [Real.holderConjugate_iff]
  have h1p : 1 < 1 - p := by linarith
  have hnp : 0 < -p := by linarith
  refine ⟨?_, ?_⟩
  · rw [one_lt_div hnp]
    linarith
  · field_simp [hnp.ne', (zero_lt_one.trans h1p).ne']
    ring

/-- **Reverse Jensen's inequality for negative powers in `ℝ≥0∞`.** For a nonzero finite measure `ν`,
`p < 0`, and an a.e. measurable function `g : β → ℝ≥0∞`,
`(∫⁻ y, g y ∂ν) ^ p ≤ (ν univ) ^ (p - 1) * ∫⁻ y, g y ^ p ∂ν`. -/
theorem lintegral_rpow_neg_le [IsFiniteMeasure ν] (hν : ν ≠ 0) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {p : ℝ} (hp : p < 0) :
    (∫⁻ y, g y ∂ν) ^ p ≤ (ν univ) ^ (p - 1) * ∫⁻ y, g y ^ p ∂ν := by
  set G := ∫⁻ y, g y ∂ν
  set I := ∫⁻ y, g y ^ p ∂ν
  set c := ν univ
  have hc0 : c ≠ 0 := by simpa [c] using hν
  have hctop : c ≠ ∞ := measure_ne_top ν univ
  have h1p : 0 < 1 - p := by linarith
  have hnp : 0 < -p := by linarith
  rcases eq_or_ne I ∞ with hItop | hItop
  · rw [hItop, ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hctop).ne']
    exact le_top
  rcases eq_or_ne G ∞ with hGtop | hGtop
  · rw [hGtop, ENNReal.top_rpow_of_neg hp]
    exact zero_le
  have hg_lt_top : ∀ᵐ y ∂ν, g y ≠ ∞ := (ae_lt_top' hg hGtop).mono fun _ hy ↦ hy.ne
  have hg_ne_zero : ∀ᵐ y ∂ν, g y ≠ 0 := by
    filter_upwards [ae_lt_top' (hg.pow_const p) hItop] with y hy hy0
    rw [hy0, ENNReal.zero_rpow_of_neg hp] at hy
    exact (lt_irrefl ∞) hy
  set r : ℝ := (1 - p) / (-p)
  set s : ℝ := 1 - p
  have hrs : r.HolderConjugate s := holderConjugate_neg_pair hp
  have h1r : 1 / r = (-p) / (1 - p) := by simp [r]
  have h1s : 1 / s = 1 / (1 - p) := rfl
  have hone_le : ∀ᵐ y ∂ν, (1 : ℝ≥0∞) ≤ g y ^ (1 / r) * (g y ^ p) ^ (1 / s) := by
    filter_upwards [hg_ne_zero, hg_lt_top] with y hy0 hytop
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hy0 hytop]
    have hexp : 1 / r + p * (1 / s) = 0 := by
      rw [h1r, h1s]
      field_simp [h1p.ne']
      ring
    rw [hexp, ENNReal.rpow_zero]
  have hholder : c ≤ G ^ (1 / r) * I ^ (1 / s) := by
    calc c = ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by simp [c]
      _ ≤ ∫⁻ y, g y ^ (1 / r) * (g y ^ p) ^ (1 / s) ∂ν := lintegral_mono_ae hone_le
      _ ≤ (∫⁻ y, (g y ^ (1 / r)) ^ r ∂ν) ^ (1 / r) *
            (∫⁻ y, ((g y ^ p) ^ (1 / s)) ^ s ∂ν) ^ (1 / s) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq ν hrs (hg.pow_const _) ((hg.pow_const _).pow_const _)
      _ = G ^ (1 / r) * I ^ (1 / s) := by
          have h1 : ∀ y, (g y ^ (1 / r)) ^ r = g y := fun y ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.pos.ne', ENNReal.rpow_one]
          have h2 : ∀ y, ((g y ^ p) ^ (1 / s)) ^ s = g y ^ p := fun y ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.symm.pos.ne', ENNReal.rpow_one]
          simp_rw [h1, h2]
          rfl
  have hG0 : G ≠ 0 := by
    intro hG0
    rw [hG0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hrs.pos), zero_mul] at hholder
    exact hc0 (le_antisymm hholder zero_le)
  have hpow : c ^ s ≤ G ^ (-p) * I := by
    have h1 := ENNReal.rpow_le_rpow hholder h1p.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1p.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
    have hmul1 : (1 / r) * s = -p := by
      have hne : (1 : ℝ) - p ≠ 0 := by linarith
      simp only [h1r, s]
      field_simp [hne]
    have hmul2 : (1 / s) * s = 1 := one_div_mul_cancel h1p.ne'
    simpa only [hmul1, hmul2, ENNReal.rpow_one] using h1
  have hcancel : c ^ (p - 1) * c ^ s = 1 := by
    rw [← ENNReal.rpow_add _ _ hc0 hctop]
    have : p - 1 + s = 0 := by simp [s]
    rw [this, ENNReal.rpow_zero]
  have hGmul : G ^ p * G ^ (-p) = 1 := by
    rw [← ENNReal.rpow_add _ _ hG0 hGtop, add_neg_cancel, ENNReal.rpow_zero]
  calc G ^ p = G ^ p * (c ^ (p - 1) * c ^ s) := by rw [hcancel, mul_one]
    _ = c ^ (p - 1) * (G ^ p * c ^ s) := by ring
    _ ≤ c ^ (p - 1) * (G ^ p * (G ^ (-p) * I)) := by gcongr
    _ = c ^ (p - 1) * ((G ^ p * G ^ (-p)) * I) := by ring
    _ = c ^ (p - 1) * I := by rw [hGmul, one_mul]

/-- If `∫⁻ x, f x y ^ p ∂μ < ∞` on a set of positive `ν`-measure, then
`∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ < ∞`. -/
private lemma lintegral_lintegral_rpow_neg_lt_top_of_pos [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : p < 0)
    (hpos : ν {y | ∫⁻ x, f x y ^ p ∂μ < ∞} ≠ 0) :
    ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ < ∞ := by
  set I : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, f x y ^ p ∂μ
  have hI : Measurable I := (hf.pow_const p).lintegral_prod_left' (μ := μ)
  have hcov : {y | I y < ∞} = ⋃ m : ℕ, {y | I y ≤ m} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_le_of_lt hm (ENNReal.natCast_lt_top m)⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (I y).toReal
    refine ⟨m, ?_⟩
    rw [← ENNReal.ofReal_toReal hy.ne, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hm
  have hm_exists : ∃ m : ℕ, ν {y | I y ≤ m} ≠ 0 := by
    by_contra! hall
    apply hpos
    rw [hcov]
    exact measure_iUnion_null hall
  rcases hm_exists with ⟨m, hm⟩
  set E : Set β := {y | I y ≤ m}
  have hE : MeasurableSet E := measurableSet_le hI measurable_const
  have hn_exists : ∃ n : ℕ, sfiniteSeq ν n E ≠ 0 := by
    by_contra! hall
    apply hm
    rw [← sum_sfiniteSeq ν, Measure.sum_apply _ hE]
    simp [hall]
  rcases hn_exists with ⟨n, hn⟩
  set l : Measure β := (sfiniteSeq ν n).restrict E
  have hl_le : l ≤ ν := Measure.restrict_le_self.trans (sfiniteSeq_le ν n)
  have hl_ne : l ≠ 0 := by
    intro h0
    apply hn
    have : l univ = 0 := by simp [h0]
    simpa [l] using this
  have hbound : ∀ x, (∫⁻ y, f x y ∂ν) ^ p ≤ (l univ) ^ (p - 1) * ∫⁻ y, f x y ^ p ∂l := fun x ↦ by
    have hmono : ∫⁻ y, f x y ∂l ≤ ∫⁻ y, f x y ∂ν := lintegral_mono' hl_le le_rfl
    have hrpow_neg : ∀ a : ℝ≥0∞, a ^ p = (a ^ (-p))⁻¹ := fun a ↦ by
      rw [← ENNReal.rpow_neg, neg_neg]
    have hrpow : (∫⁻ y, f x y ∂ν) ^ p ≤ (∫⁻ y, f x y ∂l) ^ p := by
      rw [hrpow_neg, hrpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hmono (neg_nonneg.2 hp.le))
    exact hrpow.trans
      (lintegral_rpow_neg_le hl_ne (hf.comp measurable_prodMk_left).aemeasurable hp)
  have hlt : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ ≤ (l univ) ^ (p - 1) * ((m : ℝ≥0∞) * l univ) := by
    calc ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ
        ≤ ∫⁻ x, (l univ) ^ (p - 1) * ∫⁻ y, f x y ^ p ∂l ∂μ := lintegral_mono hbound
      _ = (l univ) ^ (p - 1) * ∫⁻ x, ∫⁻ y, f x y ^ p ∂l ∂μ :=
          lintegral_const_mul _ ((hf.pow_const p).lintegral_prod_right' (ν := l))
      _ = (l univ) ^ (p - 1) * ∫⁻ y, I y ∂l := by
          rw [lintegral_lintegral_swap (hf.pow_const p).aemeasurable]
      _ ≤ (l univ) ^ (p - 1) * ∫⁻ _y, (m : ℝ≥0∞) ∂l :=
          mul_le_mul_right (setLIntegral_mono' hE fun y hy ↦ hy) _
      _ = (l univ) ^ (p - 1) * ((m : ℝ≥0∞) * l univ) := by simp
  refine lt_of_le_of_lt hlt ?_
  have hl0 : l univ ≠ 0 := by simpa [l] using hn
  have hltop : l univ ≠ ∞ := measure_ne_top l univ
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero hl0 hltop).lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) hltop.lt_top)

/-- Pointwise-in-`y` Hölder step for Minkowski's integral inequality with negative power `p < 0`. -/
private lemma lintegral_minkowski_neg_step [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) {p : ℝ} (hp : p < 0)
    (hA0 : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ ≠ 0)
    (hAtop : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ ≠ ∞) (y : β) :
    (∫⁻ x, (∫⁻ y', f x y' ∂ν) ^ p ∂μ) ^ (1 - 1 / p) * (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ x, (∫⁻ y', f x y' ∂ν) ^ (p - 1) * f x y ∂μ := by
  set F : α → ℝ≥0∞ := fun x ↦ ∫⁻ y', f x y' ∂ν
  set A : ℝ≥0∞ := ∫⁻ x, F x ^ p ∂μ
  set I : ℝ≥0∞ := ∫⁻ x, f x y ^ p ∂μ
  set J : ℝ≥0∞ := ∫⁻ x, F x ^ (p - 1) * f x y ∂μ
  have hF : Measurable F := hf.lintegral_prod_right' (ν := ν)
  have hfy : Measurable fun x ↦ f x y := hf.comp measurable_prodMk_right
  have hinv_neg : 1 / p < 0 := one_div_neg.2 hp
  rcases eq_or_ne I ∞ with hItop | hItop
  · rw [hItop, ENNReal.top_rpow_of_neg hinv_neg, mul_zero]
    exact zero_le
  rcases eq_or_ne J ∞ with hJtop | hJtop
  · rw [hJtop]
    exact le_top
  have hF_ne_zero : ∀ᵐ x ∂μ, F x ≠ 0 := by
    filter_upwards [ae_lt_top' (hF.pow_const p).aemeasurable hAtop] with x hx hx0
    rw [hx0, ENNReal.zero_rpow_of_neg hp] at hx
    exact (lt_irrefl ∞) hx
  have hf_ne_zero : ∀ᵐ x ∂μ, f x y ≠ 0 := by
    filter_upwards [ae_lt_top' (hfy.pow_const p).aemeasurable hItop] with x hx hx0
    rw [hx0, ENNReal.zero_rpow_of_neg hp] at hx
    exact (lt_irrefl ∞) hx
  have hJ_lt_top : ∀ᵐ x ∂μ, F x ^ (p - 1) * f x y ≠ ∞ :=
    (ae_lt_top' ((hF.pow_const (p - 1)).mul hfy).aemeasurable hJtop).mono fun _ hx ↦ hx.ne
  set r : ℝ := 1 - p
  set s : ℝ := (1 - p) / (-p)
  have h1p' : (1 : ℝ) - p ≠ 0 := by linarith
  have hrs : r.HolderConjugate s := (holderConjugate_neg_pair hp).symm
  have h1r : 1 / r = 1 / (1 - p) := rfl
  have h1s : 1 / s = (-p) / (1 - p) := by simp [s]
  have hpt : ∀ᵐ x ∂μ, F x ^ p ≤ (f x y ^ p) ^ (1 / r) * (F x ^ (p - 1) * f x y) ^ (1 / s) := by
    filter_upwards [hF_ne_zero, hf_ne_zero, hJ_lt_top] with x hFx0 hfx0 hJxtop
    rcases eq_or_ne (F x) ∞ with hFxtop | hFxtop
    · rw [hFxtop, ENNReal.top_rpow_of_neg hp]
      exact zero_le
    have hfxtop : f x y ≠ ∞ := by
      intro htop
      apply hJxtop
      rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hFx0) hFxtop).ne']
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hrs.symm.pos).le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have hFp : (p - 1) * (1 / s) = p := by
      rw [h1s]
      field_simp [h1p']
      ring
    have hff : p * (1 / r) + 1 / s = 0 := by
      rw [h1r, h1s]
      field_simp [h1p']
      ring
    rw [hFp, mul_left_comm, ← ENNReal.rpow_add _ _ hfx0 hfxtop, hff, ENNReal.rpow_zero, mul_one]
  have hA_le : A ≤ I ^ (1 / r) * J ^ (1 / s) := by
    calc A = ∫⁻ x, F x ^ p ∂μ := rfl
      _ ≤ ∫⁻ x, (f x y ^ p) ^ (1 / r) * (F x ^ (p - 1) * f x y) ^ (1 / s) ∂μ :=
          lintegral_mono_ae hpt
      _ ≤ (∫⁻ x, ((f x y ^ p) ^ (1 / r)) ^ r ∂μ) ^ (1 / r) *
            (∫⁻ x, ((F x ^ (p - 1) * f x y) ^ (1 / s)) ^ s ∂μ) ^ (1 / s) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs ((hfy.pow_const p).pow_const _).aemeasurable
            (((hF.pow_const (p - 1)).mul hfy).pow_const _).aemeasurable
      _ = I ^ (1 / r) * J ^ (1 / s) := by
          have h1 : ∀ x, ((f x y ^ p) ^ (1 / r)) ^ r = f x y ^ p := fun x ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.pos.ne', ENNReal.rpow_one]
          have h2 : ∀ x, ((F x ^ (p - 1) * f x y) ^ (1 / s)) ^ s = F x ^ (p - 1) * f x y :=
            fun x ↦ by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.symm.pos.ne', ENNReal.rpow_one]
          simp_rw [h1, h2]
          rfl
  have hI0 : I ≠ 0 := by
    intro hI0
    rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hrs.pos), zero_mul] at hA_le
    exact hA0 (le_antisymm hA_le zero_le)
  have hs_pos : 0 < s := hrs.symm.pos
  have hs_eq : s = 1 - 1 / p := by
    simp only [s]
    field_simp [hp.ne]
    ring
  have hpow : A ^ (1 - 1 / p) ≤ I ^ (-(1 / p)) * J := by
    have h1 := ENNReal.rpow_le_rpow hA_le hs_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
    have hm1 : (1 / r) * s = -(1 / p) := by
      simp only [r, s]
      field_simp [h1p', hp.ne]
    have hm2 : (1 / s) * s = 1 := one_div_mul_cancel hs_pos.ne'
    rw [hm1, hm2, ENNReal.rpow_one, hs_eq] at h1
    exact h1
  have hImul : I ^ (-(1 / p)) * I ^ (1 / p) = 1 := by
    rw [← ENNReal.rpow_add _ _ hI0 hItop, neg_add_cancel, ENNReal.rpow_zero]
  calc A ^ (1 - 1 / p) * I ^ (1 / p)
      ≤ (I ^ (-(1 / p)) * J) * I ^ (1 / p) := by gcongr
    _ = (I ^ (-(1 / p)) * I ^ (1 / p)) * J := by ring
    _ = J := by rw [hImul, one_mul]

/-- Minkowski's integral inequality for negative powers `p < 0` and a jointly measurable
`ℝ≥0∞`-valued integrand on s-finite measure spaces. -/
private lemma lintegral_minkowski_neg_of_measurable [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : p < 0) :
    ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤
      (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) := by
  set F : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, f x y ∂ν
  set A : ℝ≥0∞ := ∫⁻ x, F x ^ p ∂μ
  have hF : Measurable F := hf.lintegral_prod_right' (ν := ν)
  have hinv_neg : 1 / p < 0 := one_div_neg.2 hp
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hA0, ENNReal.zero_rpow_of_neg hinv_neg]
    exact le_top
  rcases eq_or_ne A ∞ with hAtop | hAtop
  · rw [hAtop, ENNReal.top_rpow_of_neg hinv_neg]
    have hnull : ν {y | ∫⁻ x, f x y ^ p ∂μ < ∞} = 0 := by
      by_contra hpos
      exact (lt_irrefl ∞) (hAtop ▸ lintegral_lintegral_rpow_neg_lt_top_of_pos hf hp hpos)
    have hae : ∀ᵐ y ∂ν, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) = 0 := by
      have htop : ∀ᵐ y ∂ν, ∫⁻ x, f x y ^ p ∂μ = ∞ := by
        rw [ae_iff]
        simpa [lt_top_iff_ne_top] using hnull
      filter_upwards [htop] with y hy
      rw [hy, ENNReal.top_rpow_of_neg hinv_neg]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hmul_le : A ^ (1 - 1 / p) * ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤ A := by
    have hswap_meas : Measurable (uncurry fun y x ↦ F x ^ (p - 1) * f x y) :=
      ((hF.pow_const (p - 1)).comp measurable_snd).mul (hf.comp measurable_swap)
    have hI_meas : Measurable fun y ↦ (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) :=
      ((hf.pow_const p).lintegral_prod_left' (μ := μ)).pow_const _
    calc A ^ (1 - 1 / p) * ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν
        = ∫⁻ y, A ^ (1 - 1 / p) * (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν :=
          (lintegral_const_mul _ hI_meas).symm
      _ ≤ ∫⁻ y, ∫⁻ x, F x ^ (p - 1) * f x y ∂μ ∂ν :=
          lintegral_mono (lintegral_minkowski_neg_step hf hp hA0 hAtop)
      _ = ∫⁻ x, ∫⁻ y, F x ^ (p - 1) * f x y ∂ν ∂μ :=
          lintegral_lintegral_swap hswap_meas.aemeasurable
      _ = ∫⁻ x, F x ^ (p - 1) * F x ∂μ :=
          lintegral_congr fun x ↦ lintegral_const_mul _ (hf.comp measurable_prodMk_left)
      _ ≤ ∫⁻ x, F x ^ p ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rcases eq_or_ne (F x) 0 with h0 | h0
          · rw [h0, mul_zero]
            exact zero_le
          rcases eq_or_ne (F x) ∞ with htop | htop
          · have hp1 : p - 1 < 0 := by linarith
            rw [htop, ENNReal.top_rpow_of_neg hp1, zero_mul]
            exact zero_le
          conv_lhs => rhs; rw [← ENNReal.rpow_one (F x)]
          rw [← ENNReal.rpow_add _ _ h0 htop, sub_add_cancel]
  have hsplit : A = A ^ (1 - 1 / p) * A ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ hA0 hAtop, sub_add_cancel, ENNReal.rpow_one]
  have hc0 : A ^ (1 - 1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAtop).ne'
  have hctop : A ^ (1 - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 (hmul_le.trans_eq hsplit)

/-- **Minkowski's integral inequality for negative powers in `ℝ≥0∞`.** For `p < 0` and a jointly
a.e. measurable `f : α → β → ℝ≥0∞` on a product of s-finite measure spaces,
`∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤ (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_minkowski_neg [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) {p : ℝ} (hp : p < 0) :
    ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤
      (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) := by
  set g : α → β → ℝ≥0∞ := curry (hf.mk _)
  have hg : Measurable (uncurry g) := by simpa [g] using hf.measurable_mk
  have hfg : ∀ᵐ z ∂μ.prod ν, uncurry f z = uncurry g z := by
    filter_upwards [hf.ae_eq_mk] with z hz
    simpa [g] using hz
  have hL : ∀ᵐ x ∂μ, ∫⁻ y, f x y ∂ν = ∫⁻ y, g x y ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx using lintegral_congr_ae hx
  have hR : ∀ᵐ y ∂ν, ∫⁻ x, f x y ^ p ∂μ = ∫⁻ x, g x y ^ p ∂μ := by
    have hswap : ∀ᵐ z ∂ν.prod μ, uncurry f z.swap = uncurry g z.swap :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hfg
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact lintegral_congr_ae (hy.mono fun x hx ↦ by simpa using congrArg (· ^ p) hx)
  rw [lintegral_congr_ae (hR.mono fun y hy ↦ by rw [hy]),
    lintegral_congr_ae (hL.mono fun x hx ↦ by rw [hx])]
  exact lintegral_minkowski_neg_of_measurable hg hp

end ENNRealNegativeMinkowski

/-! ### Part 2: Real Bochner Minkowski's integral inequality for negative powers -/

section RealNegativeMinkowski

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Helper converting a positive Bochner integral to its `ℝ≥0∞` Lebesgue integral and establishing
strict positivity when the measure is nonzero. -/
private lemma integral_pos_and_ofReal_eq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (hρ : ρ ≠ 0) {h : γ → ℝ} (hh_pos : ∀ z, 0 < h z) (hh_int : Integrable h ρ) :
    0 < ∫ z, h z ∂ρ ∧ ENNReal.ofReal (∫ z, h z ∂ρ) = ∫⁻ z, ENNReal.ofReal (h z) ∂ρ := by
  have hnn : 0 ≤ᵐ[ρ] h := Eventually.of_forall fun z ↦ (hh_pos z).le
  have hof : ENNReal.ofReal (∫ z, h z ∂ρ) = ∫⁻ z, ENNReal.ofReal (h z) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal hh_int hnn
  have hne0 : ∫⁻ z, ENNReal.ofReal (h z) ∂ρ ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff' hh_int.aemeasurable.ennreal_ofReal).1 h0
    have hmeas0 : ρ univ = 0 := by
      have : ∀ᵐ z ∂ρ, False := by
        filter_upwards [hae] with z hz
        exact (ENNReal.ofReal_pos.2 (hh_pos z)).ne' hz
      simpa [ae_iff] using this
    exact hρ (Measure.measure_univ_eq_zero.1 hmeas0)
  have hpos : 0 < ∫ z, h z ∂ρ := by
    by_contra hle
    push Not at hle
    exact hne0 (hof ▸ ENNReal.ofReal_eq_zero.2 hle)
  exact ⟨hpos, hof⟩

/-- **Automatic outer integrability for negative-power Minkowski's integral inequality.**
Under `p < 0`, `f > 0` jointly measurable, `f(x, ·) ∈ L¹(ν)` for every `x`, and
`f(·, y)^p ∈ L¹(μ)` for every `y`, the function `x ↦ (∫ y, f x y ∂ν) ^ p` is automatically
integrable with respect to `μ`. -/
theorem integrable_integral_rpow_of_neg [SFinite μ] [SFinite ν] {f : α → β → ℝ} {p : ℝ}
    (hp : p < 0) (hf : Measurable (uncurry f)) (hf_pos : ∀ x y, 0 < f x y)
    (hf_int : ∀ x, Integrable (f x) ν) (hf_rpow_int : ∀ y, Integrable (fun x ↦ f x y ^ p) μ) :
    Integrable (fun x ↦ (∫ y, f x y ∂ν) ^ p) μ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [Real.zero_rpow hp.ne]
  set f_enn : α → β → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (f x y)
  have hf_enn : Measurable (uncurry f_enn) := ENNReal.measurable_ofReal.comp hf
  have hF_eq : ∀ x, ENNReal.ofReal (∫ y, f x y ∂ν) = ∫⁻ y, f_enn x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).2
  have hF_pos : ∀ x, 0 < ∫ y, f x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).1
  have hF_meas : Measurable fun x ↦ ∫ y, f x y ∂ν := by
    have : (fun x ↦ ∫ y, f x y ∂ν) = fun x ↦ (∫⁻ y, f_enn x y ∂ν).toReal := by
      ext x
      rw [← hF_eq x, ENNReal.toReal_ofReal (hF_pos x).le]
    rw [this]
    exact (hf_enn.lintegral_prod_right' (ν := ν)).ennreal_toReal
  have hfin_I : ∀ y, ∫⁻ x, f_enn x y ^ p ∂μ < ∞ := fun y ↦ by
    have hcongr : (fun x ↦ f_enn x y ^ p) = fun x ↦ ENNReal.ofReal (f x y ^ p) := by
      ext x
      exact ENNReal.ofReal_rpow_of_pos (hf_pos x y)
    rw [hcongr]
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ (Real.rpow_pos_of_pos (hf_pos x y) p).le)).1
      (hf_rpow_int y).hasFiniteIntegral
  have hpos_set : ν {y | ∫⁻ x, f_enn x y ^ p ∂μ < ∞} ≠ 0 := by
    have : {y | ∫⁻ x, f_enn x y ^ p ∂μ < ∞} = univ := eq_univ_of_forall hfin_I
    simpa [this] using hν
  have hA_lt : ∫⁻ x, (∫⁻ y, f_enn x y ∂ν) ^ p ∂μ < ∞ :=
    lintegral_lintegral_rpow_neg_lt_top_of_pos hf_enn hp hpos_set
  refine ⟨(hF_meas.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x ↦ (Real.rpow_pos_of_pos (hF_pos x) p).le)]
  have hcongr : (fun x ↦ ENNReal.ofReal ((∫ y, f x y ∂ν) ^ p)) =
      fun x ↦ (∫⁻ y, f_enn x y ∂ν) ^ p := by
    ext x
    rw [← ENNReal.ofReal_rpow_of_pos (hF_pos x), hF_eq x]
  rwa [hcongr]

/-- **Automatic inner-norm integrability for negative-power Minkowski's integral inequality.**
Under `p < 0`, `f > 0` jointly measurable, `f(x, ·) ∈ L¹(ν)` for every `x`, and
`f(·, y)^p ∈ L¹(μ)` for every `y`, the function `y ↦ (∫ x, f x y ^ p ∂μ) ^ (1 / p)` is
automatically integrable with respect to `ν`. -/
theorem integrable_rpow_inv_integral_of_neg [SFinite μ] [SFinite ν] {f : α → β → ℝ} {p : ℝ}
    (hp : p < 0) (hf : Measurable (uncurry f)) (hf_pos : ∀ x y, 0 < f x y)
    (hf_int : ∀ x, Integrable (f x) ν) (hf_rpow_int : ∀ y, Integrable (fun x ↦ f x y ^ p) μ) :
    Integrable (fun y ↦ (∫ x, f x y ^ p ∂μ) ^ (1 / p)) ν := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [Real.zero_rpow (inv_ne_zero hp.ne)]
  rcases eq_or_ne ν 0 with rfl | hν
  · exact integrable_zero_measure
  set f_enn : α → β → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (f x y)
  have hf_enn : Measurable (uncurry f_enn) := ENNReal.measurable_ofReal.comp hf
  have hI_pos : ∀ y, 0 < ∫ x, f x y ^ p ∂μ := fun y ↦
    (integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hf_pos x y) p)
      (hf_rpow_int y)).1
  have hI_eq : ∀ y, ENNReal.ofReal (∫ x, f x y ^ p ∂μ) = ∫⁻ x, f_enn x y ^ p ∂μ := fun y ↦ by
    rw [(integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hf_pos x y) p)
      (hf_rpow_int y)).2]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_pos (hf_pos x y)).symm
  have hI_meas : Measurable fun y ↦ ∫ x, f x y ^ p ∂μ := by
    have : (fun y ↦ ∫ x, f x y ^ p ∂μ) = fun y ↦ (∫⁻ x, f_enn x y ^ p ∂μ).toReal := by
      ext y
      rw [← hI_eq y, ENNReal.toReal_ofReal (hI_pos y).le]
    rw [this]
    exact ((hf_enn.pow_const p).lintegral_prod_left' (μ := μ)).ennreal_toReal
  have hF_pos : ∀ x, 0 < ∫ y, f x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).1
  have hF_eq : ∀ x, ENNReal.ofReal (∫ y, f x y ∂ν) = ∫⁻ y, f_enn x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).2
  have hA_int : Integrable (fun x ↦ (∫ y, f x y ∂ν) ^ p) μ :=
    integrable_integral_rpow_of_neg hp hf hf_pos hf_int hf_rpow_int
  have hA_pos : 0 < ∫ x, (∫ y, f x y ∂ν) ^ p ∂μ :=
    (integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hF_pos x) p) hA_int).1
  have hA_eq : ENNReal.ofReal (∫ x, (∫ y, f x y ∂ν) ^ p ∂μ) =
      ∫⁻ x, (∫⁻ y, f_enn x y ∂ν) ^ p ∂μ := by
    rw [(integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hF_pos x) p) hA_int).2]
    exact lintegral_congr fun x ↦ by rw [← ENNReal.ofReal_rpow_of_pos (hF_pos x), hF_eq x]
  refine ⟨(hI_meas.pow_const (1 / p)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun y ↦ (Real.rpow_pos_of_pos (hI_pos y) (1 / p)).le)]
  have hcongr : (fun y ↦ ENNReal.ofReal ((∫ x, f x y ^ p ∂μ) ^ (1 / p))) =
      fun y ↦ (∫⁻ x, f_enn x y ^ p ∂μ) ^ (1 / p) := by
    ext y
    rw [← ENNReal.ofReal_rpow_of_pos (hI_pos y), hI_eq y]
  rw [hcongr]
  refine lt_of_le_of_lt (lintegral_minkowski_neg hf_enn.aemeasurable hp) ?_
  rw [← hA_eq, ENNReal.ofReal_rpow_of_pos hA_pos]
  exact ENNReal.ofReal_lt_top

/-- **Minkowski's integral inequality for negative powers (real Bochner form).**
Let `(α, μ)` and `(β, ν)` be s-finite measure spaces, `p < 0`, and `f : α → β → ℝ` be strictly
positive and jointly measurable such that `f x` is `ν`-integrable for every `x` and
`fun x ↦ f x y ^ p` is `μ`-integrable for every `y`. Then
`∫ y, (∫ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤ (∫ x, (∫ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p)`. -/
theorem integral_minkowski_neg [SFinite μ] [SFinite ν] {f : α → β → ℝ} {p : ℝ}
    (hp : p < 0) (hf : Measurable (uncurry f)) (hf_pos : ∀ x y, 0 < f x y)
    (hf_int : ∀ x, Integrable (f x) ν) (hf_rpow_int : ∀ y, Integrable (fun x ↦ f x y ^ p) μ) :
    ∫ y, (∫ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν ≤
      (∫ x, (∫ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [Real.zero_rpow (inv_ne_zero hp.ne)]
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [Real.zero_rpow hp.ne, Real.zero_rpow (inv_ne_zero hp.ne)]
  set f_enn : α → β → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (f x y)
  have hf_enn : Measurable (uncurry f_enn) := ENNReal.measurable_ofReal.comp hf
  have hF_pos : ∀ x, 0 < ∫ y, f x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).1
  have hF_eq : ∀ x, ENNReal.ofReal (∫ y, f x y ∂ν) = ∫⁻ y, f_enn x y ∂ν := fun x ↦
    (integral_pos_and_ofReal_eq hν (hf_pos x) (hf_int x)).2
  have hI_pos : ∀ y, 0 < ∫ x, f x y ^ p ∂μ := fun y ↦
    (integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hf_pos x y) p)
      (hf_rpow_int y)).1
  have hI_eq : ∀ y, ENNReal.ofReal (∫ x, f x y ^ p ∂μ) = ∫⁻ x, f_enn x y ^ p ∂μ := fun y ↦ by
    rw [(integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hf_pos x y) p)
      (hf_rpow_int y)).2]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_pos (hf_pos x y)).symm
  have hA_int : Integrable (fun x ↦ (∫ y, f x y ∂ν) ^ p) μ :=
    integrable_integral_rpow_of_neg hp hf hf_pos hf_int hf_rpow_int
  have hLHS_int : Integrable (fun y ↦ (∫ x, f x y ^ p ∂μ) ^ (1 / p)) ν :=
    integrable_rpow_inv_integral_of_neg hp hf hf_pos hf_int hf_rpow_int
  have hA_pos : 0 < ∫ x, (∫ y, f x y ∂ν) ^ p ∂μ :=
    (integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hF_pos x) p) hA_int).1
  have hA_eq : ENNReal.ofReal (∫ x, (∫ y, f x y ∂ν) ^ p ∂μ) =
      ∫⁻ x, (∫⁻ y, f_enn x y ∂ν) ^ p ∂μ := by
    rw [(integral_pos_and_ofReal_eq hμ (fun x ↦ Real.rpow_pos_of_pos (hF_pos x) p) hA_int).2]
    exact lintegral_congr fun x ↦ by rw [← ENNReal.ofReal_rpow_of_pos (hF_pos x), hF_eq x]
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos hA_pos (1 / p)).le,
    ofReal_integral_eq_lintegral_ofReal hLHS_int
      (Eventually.of_forall fun y ↦ (Real.rpow_pos_of_pos (hI_pos y) (1 / p)).le),
    ← ENNReal.ofReal_rpow_of_pos hA_pos, hA_eq]
  have hLHS_eq : (fun y ↦ ENNReal.ofReal ((∫ x, f x y ^ p ∂μ) ^ (1 / p))) =
      fun y ↦ (∫⁻ x, f_enn x y ^ p ∂μ) ^ (1 / p) := by
    ext y
    rw [← ENNReal.ofReal_rpow_of_pos (hI_pos y), hI_eq y]
  rw [hLHS_eq]
  exact lintegral_minkowski_neg hf_enn.aemeasurable hp

end RealNegativeMinkowski

/-! ### Part 3: Zhang's layer-cake $L^p$ inequality for $p \ge 1$ -/

section LayerCakeLpBound

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Layer-cake identity in `ℝ≥0∞` using closed superlevel indicators `ENNReal.ofReal t ≤ a`. -/
private lemma lintegral_Ioi_indicator_ofReal_le (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t ≤ a}.indicator 1 t = a := by
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t ≤ a} :=
    measurableSet_le ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
  rcases eq_or_ne a ∞ with rfl | hatop
  · have : {t : ℝ | ENNReal.ofReal t ≤ ∞} ∩ Ioi 0 = Ioi 0 := by ext t; simp
    rw [this, Real.volume_Ioi]
  · have : {t : ℝ | ENNReal.ofReal t ≤ a} ∩ Ioi 0 = Ioc 0 a.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨hle, ht⟩
        exact ⟨ht, (ENNReal.ofReal_le_iff_le_toReal hatop).1 hle⟩
      · rintro ⟨ht, hle⟩
        exact ⟨(ENNReal.ofReal_le_iff_le_toReal hatop).2 hle, ht⟩
    rw [this, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hatop]

/-- **Zhang's layer-cake $L^p$ inequality in `ℝ≥0∞`.** For `1 ≤ p` and an a.e. measurable function
`f : α → ℝ≥0∞` on an s-finite measure space `(α, μ)`,
`(∫⁻ x, f x ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t ≤ f x} ^ (1 / p)`. -/
theorem lintegral_rpow_le_lintegral_distribution [SFinite μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t ≤ f x} ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set g : α → ℝ≥0∞ := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  let H : α → ℝ → ℝ≥0∞ := fun x t ↦ {t' : ℝ | ENNReal.ofReal t' ≤ g x}.indicator 1 t
  have hH : Measurable (uncurry H) := by
    have hset : MeasurableSet {z : α × ℝ | ENNReal.ofReal z.2 ≤ g z.1} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
    convert (measurable_const (a := (1 : ℝ≥0∞))).indicator hset using 1
    ext ⟨x, t⟩
    by_cases ht : ENNReal.ofReal t ≤ g x <;> simp [H, ht]
  have hLHS : (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) =
      (∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), H x t) ^ p ∂μ) ^ (1 / p) := by
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx, lintegral_Ioi_indicator_ofReal_le (g x)]
  rw [hLHS]
  refine (TauCeti.lintegral_Lp_lintegral_le
    (hH.aemeasurable : AEMeasurable (uncurry H) (μ.prod (volume.restrict (Ioi (0 : ℝ)))))
    hp).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hpow : (fun x ↦ H x t ^ p) = {x | ENNReal.ofReal t ≤ g x}.indicator 1 := by
    ext x
    by_cases hx : ENNReal.ofReal t ≤ g x <;> simp [H, hx, hp0]
  rw [hpow, lintegral_indicator_one (measurableSet_le measurable_const hg)]
  congr 1
  exact measure_congr (hfg.symm.mono fun x hx ↦ by simp only [mem_ofPred_eq, hx])

/-- Auxiliary `ℝ≥0∞` bound for a real nonnegative function under integrable distribution root. -/
private lemma lintegral_ofReal_rpow_le_ofReal_distribution [SFinite μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hfin : ∀ t > 0, μ {x | t ≤ f x} ≠ ∞)
    (hint : IntegrableOn (fun t : ℝ ↦ (μ {x | t ≤ f x}).toReal ^ (1 / p)) (Ioi 0) volume) :
    (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (μ {x | t ≤ f x}).toReal ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv_pos : 0 < 1 / p := one_div_pos.2 hp0
  have hLHS : ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ = ∫⁻ x, (ENNReal.ofReal (f x)) ^ p ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn] with x hx
    exact (ENNReal.ofReal_rpow_of_nonneg hx hp0.le).symm
  rw [hLHS]
  refine (lintegral_rpow_le_lintegral_distribution hf.ennreal_ofReal hp).trans_eq ?_
  have hRHS_eq : ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} ^ (1 / p) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((μ {x | t ≤ f x}).toReal ^ (1 / p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hset : {x | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} = {x | t ≤ f x} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor
      · intro hle
        have hpos : 0 < ENNReal.ofReal (f x) := lt_of_lt_of_le (ENNReal.ofReal_pos.2 ht) hle
        exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.1 hpos).le).1 hle
      · intro hle
        exact ENNReal.ofReal_le_ofReal hle
    rw [hset, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hinv_pos.le,
      ENNReal.ofReal_toReal (hfin t ht)]
  rw [hRHS_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]

/-- **Automatic $L^p$ integrability from Zhang's layer-cake distribution bound.**
For `1 ≤ p`, an a.e. measurable a.e. nonnegative function `f : α → ℝ` on an s-finite measure space
`(α, μ)` whose positive-threshold superlevel sets have finite measure and satisfy
`t ↦ (μ {x | t ≤ f x}).toReal ^ (1 / p) ∈ L¹((0, ∞))`, the power `fun x ↦ f x ^ p` is
`μ`-integrable. -/
theorem integrable_rpow_of_integrableOn_distribution [SFinite μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hfin : ∀ t > 0, μ {x | t ≤ f x} ≠ ∞)
    (hint : IntegrableOn (fun t : ℝ ↦ (μ {x | t ≤ f x}).toReal ^ (1 / p)) (Ioi 0) volume) :
    Integrable (fun x ↦ f x ^ p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle := lintegral_ofReal_rpow_le_ofReal_distribution hp hf hf_nn hfin hint
  have hlt : (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) < ∞ :=
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hfin_int : ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hlt
    exact (lt_irrefl ∞) hlt
  refine ⟨(hf.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hf_nn.mono fun x hx ↦ Real.rpow_nonneg hx p)]
  exact hfin_int

/-- **Zhang's layer-cake $L^p$ inequality (real Bochner form).**
For `1 ≤ p` and an a.e. measurable a.e. nonnegative function `f : α → ℝ` on an s-finite measure
space `(α, μ)` with finite positive-threshold superlevel measures and integrable distribution root
`t ↦ (μ {x | t ≤ f x}).toReal ^ (1 / p)` on `(0, ∞)`,
`(∫ x, f x ^ p ∂μ) ^ (1 / p) ≤ ∫ t in Ioi (0 : ℝ), (μ {x | t ≤ f x}).toReal ^ (1 / p)`. -/
theorem integral_rpow_le_integral_distribution [SFinite μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hfin : ∀ t > 0, μ {x | t ≤ f x} ≠ ∞)
    (hint : IntegrableOn (fun t : ℝ ↦ (μ {x | t ≤ f x}).toReal ^ (1 / p)) (Ioi 0) volume) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
      ∫ t in Ioi (0 : ℝ), (μ {x | t ≤ f x}).toReal ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv_pos : 0 < 1 / p := one_div_pos.2 hp0
  have hfp_int : Integrable (fun x ↦ f x ^ p) μ :=
    integrable_rpow_of_integrableOn_distribution hp hf hf_nn hfin hint
  have hfp_nn : 0 ≤ᵐ[μ] fun x ↦ f x ^ p := hf_nn.mono fun x hx ↦ Real.rpow_nonneg hx p
  have hLHS_nn : 0 ≤ ∫ x, f x ^ p ∂μ := integral_nonneg_of_ae hfp_nn
  have hRHS_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (μ {x | t ≤ f x}).toReal ^ (1 / p) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ← ENNReal.ofReal_rpow_of_nonneg hLHS_nn hinv_pos.le,
    ofReal_integral_eq_lintegral_ofReal hfp_int hfp_nn]
  exact lintegral_ofReal_rpow_le_ofReal_distribution hp hf hf_nn hfin hint

end LayerCakeLpBound

/-! ### Part 4: Equality, strict-inequality, and sharpness witnesses -/

section Witnesses

/-- Equality in negative-power Minkowski's integral inequality for any positive separable product
`f x y = g x * h y`. -/
theorem integral_minkowski_neg_eq_of_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → ℝ} {h : β → ℝ} {p : ℝ} (hp : p < 0)
    (hg_pos : ∀ x, 0 < g x) (hh_pos : ∀ y, 0 < h y) :
    ∫ y, (∫ x, (g x * h y) ^ p ∂μ) ^ (1 / p) ∂ν =
      (∫ x, (∫ y, g x * h y ∂ν) ^ p ∂μ) ^ (1 / p) := by
  have h1 : ∀ y, (∫ x, (g x * h y) ^ p ∂μ) ^ (1 / p) =
      (∫ x, g x ^ p ∂μ) ^ (1 / p) * h y := fun y ↦ by
    have hmul : (fun x ↦ (g x * h y) ^ p) = fun x ↦ g x ^ p * h y ^ p := by
      ext x
      exact Real.mul_rpow (hg_pos x).le (hh_pos y).le
    rw [hmul, integral_mul_const,
      Real.mul_rpow (integral_nonneg fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) p).le)
        (Real.rpow_pos_of_pos (hh_pos y) p).le,
      ← Real.rpow_mul (hh_pos y).le, mul_one_div_cancel hp.ne, Real.rpow_one]
  have h2 : ∀ x, (∫ y, g x * h y ∂ν) ^ p = g x ^ p * (∫ y, h y ∂ν) ^ p := fun x ↦ by
    rw [integral_const_mul, Real.mul_rpow (hg_pos x).le (integral_nonneg fun y ↦ (hh_pos y).le)]
  simp_rw [h1, h2, integral_const_mul, integral_mul_const]
  rw [Real.mul_rpow (integral_nonneg fun x ↦ (Real.rpow_pos_of_pos (hg_pos x) p).le)
    (Real.rpow_nonneg (integral_nonneg fun y ↦ (hh_pos y).le) p),
    ← Real.rpow_mul (integral_nonneg fun y ↦ (hh_pos y).le),
    mul_one_div_cancel hp.ne, Real.rpow_one]

/-- Concrete nontrivial equality witness for `integral_minkowski_neg` on `Fin 2 × Fin 2` with
counting measure and `p = -1`, using the nonconstant separable product `(i + 1) * (j + 1)`. -/
theorem integral_minkowski_neg_eq_witness_fin2 :
    let f : Fin 2 → Fin 2 → ℝ := fun i j ↦ ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ)
    ∫ j, (∫ i, f i j ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) ∂Measure.count =
      (∫ i, (∫ j, f i j ∂Measure.count) ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) ∧
      ∫ j, (∫ i, f i j ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) ∂Measure.count = 2 := by
  refine ⟨integral_minkowski_neg_eq_of_mul (by norm_num) (fun i ↦ by positivity)
    (fun j ↦ by positivity), ?_⟩
  simp [integral_fintype, Fin.sum_univ_two, Real.rpow_neg_one]
  norm_num

/-- Concrete nontrivial strict-inequality witness for `integral_minkowski_neg` on `Fin 2 × Fin 2`
with counting measure and `p = -1`: the non-separable matrix `[[1, 2], [2, 1]]` achieves
`4 / 3 < 3 / 2`. -/
theorem integral_minkowski_neg_lt_witness_fin2 :
    let f : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 2
    ∫ j, (∫ i, f i j ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) ∂Measure.count = 4 / 3 ∧
      (∫ i, (∫ j, f i j ∂Measure.count) ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) = 3 / 2 ∧
      ∫ j, (∫ i, f i j ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) ∂Measure.count <
        (∫ i, (∫ j, f i j ∂Measure.count) ^ (-1 : ℝ) ∂Measure.count) ^ (1 / (-1 : ℝ)) := by
  have hL :
      ∫ j : Fin 2, (∫ i : Fin 2, (if i = j then (1 : ℝ) else 2) ^ (-1 : ℝ) ∂Measure.count) ^
        (1 / (-1 : ℝ)) ∂Measure.count = 4 / 3 := by
    simp [integral_fintype, Fin.sum_univ_two, Real.rpow_neg_one]
    norm_num
  have hR :
      (∫ i : Fin 2, (∫ j : Fin 2, (if i = j then (1 : ℝ) else 2) ∂Measure.count) ^ (-1 : ℝ)
        ∂Measure.count) ^ (1 / (-1 : ℝ)) = 3 / 2 := by
    simp [integral_fintype, Fin.sum_univ_two, Real.rpow_neg_one]
    norm_num
  exact ⟨hL, hR, by linarith⟩

/-- Equality witness for Zhang's layer-cake $L^p$ inequality: any positive multiple of the
indicator of a positive finite-measure measurable set achieves equality with strictly positive
common value for every `1 ≤ p`. -/
theorem integral_rpow_eq_integral_distribution_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hs_pos : μ s ≠ 0) (hs_fin : μ s ≠ ∞)
    {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) :
    (∫ x, (s.indicator (fun _ ↦ c) x) ^ p ∂μ) ^ (1 / p) =
      ∫ t in Ioi (0 : ℝ), (μ {x | t ≤ s.indicator (fun _ ↦ c) x}).toReal ^ (1 / p) ∧
      0 < (∫ x, (s.indicator (fun _ ↦ c) x) ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : (fun x ↦ (s.indicator (fun _ ↦ c) x) ^ p) = s.indicator (fun _ ↦ c ^ p) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hp0.ne']
  have hLHS : (∫ x, (s.indicator (fun _ ↦ c) x) ^ p ∂μ) ^ (1 / p) =
      c * (μ s).toReal ^ (1 / p) := by
    rw [hpow, integral_indicator hs, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hc p).le,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
  have hRHS_eq : Set.EqOn
      (fun t : ℝ ↦ (μ {x | t ≤ s.indicator (fun _ ↦ c) x}).toReal ^ (1 / p))
      ((Ioc 0 c).indicator fun _ ↦ (μ s).toReal ^ (1 / p)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.1 ht
    by_cases htc : t ≤ c
    · have hset : {x | t ≤ s.indicator (fun _ ↦ c) x} = s := by
        ext x
        by_cases hx : x ∈ s
        · simp [hx, htc]
        · simp [hx, ht0]
      simp [hset, mem_Ioc.2 ⟨ht0, htc⟩]
    · have hset : {x | t ≤ s.indicator (fun _ ↦ c) x} = ∅ := by
        ext x
        by_cases hx : x ∈ s
        · simp [hx, htc]
        · simp [hx, ht0]
      simp [hset, mem_Ioc, htc, Real.zero_rpow (inv_ne_zero hp0.ne')]
  have hRHS : ∫ t in Ioi (0 : ℝ), (μ {x | t ≤ s.indicator (fun _ ↦ c) x}).toReal ^ (1 / p) =
      c * (μ s).toReal ^ (1 / p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hRHS_eq,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hc.le]
  refine ⟨by rw [hLHS, hRHS], ?_⟩
  rw [hLHS]
  exact mul_pos hc (Real.rpow_pos_of_pos (ENNReal.toReal_pos hs_pos hs_fin) _)

/-- Concrete strict-inequality witness for Zhang's layer-cake $L^p$ inequality on `(ℝ, volume)` at
`p = 2`: the two-step function taking value `2` on `(0, 1]` and `1` on `(1, 4]` satisfies
`(∫ f ^ 2) ^ (1 / 2) = √7 < 3 = ∫ t > 0, (volume {x | t ≤ f x}).toReal ^ (1 / 2)`. -/
theorem integral_rpow_lt_integral_distribution_witness :
    let f : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ 2) + (Ioc (1 : ℝ) 4).indicator (fun _ ↦ 1)
    (∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt 7 ∧
      ∫ t in Ioi (0 : ℝ), (volume {x | t ≤ f x}).toReal ^ (1 / (2 : ℝ)) = 3 ∧
      (∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) <
        ∫ t in Ioi (0 : ℝ), (volume {x | t ≤ f x}).toReal ^ (1 / (2 : ℝ)) := by
  intro f
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc (1 : ℝ) 4) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ not_lt.2 hx1.2 hx2.1
  have hsq : (fun x ↦ f x ^ (2 : ℝ)) =
      fun x ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 : ℝ)) x +
        (Ioc (1 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
    · have hx2 : x ∉ Ioc (1 : ℝ) 4 := Set.disjoint_left.1 hdisj hx1
      simp only [f, Pi.add_apply, indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
      norm_num
    · by_cases hx2 : x ∈ Ioc (1 : ℝ) 4
      · simp only [f, Pi.add_apply, indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
        norm_num
      · simp only [f, Pi.add_apply, indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]
        norm_num
  have hint_ind : ∀ (a b c : ℝ),
      Integrable ((Ioc a b).indicator fun _ : ℝ ↦ c) volume := fun a b c ↦ by
    have hfin : volume (Ioc a b) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact (integrableOn_const (hs := hfin)).integrable_indicator measurableSet_Ioc
  have hLHS : (∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt 7 := by
    rw [hsq, integral_add (hint_ind 0 1 4) (hint_ind 1 4 1),
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc]
    norm_num [Real.sqrt_eq_rpow]
  have hdist_eq : Set.EqOn
      (fun t : ℝ ↦ (volume {x | t ≤ f x}).toReal ^ (1 / (2 : ℝ)))
      (fun t : ℝ ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) t +
        (Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) t) (Ioi 0) := by
    intro t ht
    dsimp only
    by_cases ht1 : t ≤ 1
    · have hset : {x | t ≤ f x} = Ioc (0 : ℝ) 4 := by
        ext x
        simp only [mem_ofPred_eq, mem_Ioc, f, Pi.add_apply]
        by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
        · have hx2 : x ∉ Ioc (1 : ℝ) 4 := Set.disjoint_left.1 hdisj hx1
          simp only [indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
          constructor
          · intro _; exact ⟨hx1.1, by linarith [hx1.2]⟩
          · intro _; linarith
        · by_cases hx2 : x ∈ Ioc (1 : ℝ) 4
          · simp only [indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
            exact ⟨fun _ ↦ ⟨by linarith [hx2.1], hx2.2⟩, fun _ ↦ ht1⟩
          · simp only [indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]
            constructor
            · intro hle; linarith [mem_Ioi.1 ht]
            · rintro ⟨hx0, hx4⟩
              by_cases hle1 : x ≤ 1
              · exact absurd ⟨hx0, hle1⟩ hx1
              · exact absurd ⟨lt_of_not_ge hle1, hx4⟩ hx2
      have h1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      have h2 : t ∉ Ioc (1 : ℝ) 2 := fun h ↦ not_lt.2 ht1 h.1
      rw [hset, Real.volume_Ioc, indicator_of_mem h1, indicator_of_notMem h2,
        add_zero, sub_zero, ENNReal.toReal_ofReal (by norm_num), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · by_cases ht2 : t ≤ 2
      · have hset : {x | t ≤ f x} = Ioc (0 : ℝ) 1 := by
          ext x
          simp only [mem_ofPred_eq, f, Pi.add_apply]
          by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
          · have hx2 : x ∉ Ioc (1 : ℝ) 4 := Set.disjoint_left.1 hdisj hx1
            simp [hx1, hx2, ht2]
          · by_cases hx2 : x ∈ Ioc (1 : ℝ) 4
            · simp [hx1, hx2, ht1]
            · simp [hx1, hx2, mem_Ioi.1 ht]
        have h1 : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ ht1 h.2
        have h2 : t ∈ Ioc (1 : ℝ) 2 := ⟨lt_of_not_ge ht1, ht2⟩
        rw [hset, Real.volume_Ioc, indicator_of_notMem h1, indicator_of_mem h2,
          zero_add, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · have hset : {x | t ≤ f x} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, f, Pi.add_apply]
          by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
          · have hx2 : x ∉ Ioc (1 : ℝ) 4 := Set.disjoint_left.1 hdisj hx1
            simp only [indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
            linarith
          · by_cases hx2 : x ∈ Ioc (1 : ℝ) 4
            · simp only [indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
              linarith
            · simp only [indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]
              exact mem_Ioi.1 ht
        have h1 : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ ht1 h.2
        have h2 : t ∉ Ioc (1 : ℝ) 2 := fun h ↦ ht2 h.2
        rw [hset, measure_empty, ENNReal.toReal_zero, indicator_of_notMem h1,
          indicator_of_notMem h2, add_zero]
        norm_num
  have hRHS : ∫ t in Ioi (0 : ℝ), (volume {x | t ≤ f x}).toReal ^ (1 / (2 : ℝ)) = 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hdist_eq,
      integral_add (hint_ind 0 1 2).integrableOn (hint_ind 1 2 1).integrableOn,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self,
      inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc]
    norm_num
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  have hlt : (Real.sqrt 7) ^ 2 < (3 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.sqrt_nonneg 7]

/-- Sharpness witness showing that the finite-superlevel-measure guard
`∀ t > 0, μ {x | t ≤ f x} ≠ ∞` cannot be dropped from
`integrable_rpow_of_integrableOn_distribution`: for the constant function `1` on `(ℝ, volume)`,
the totalized `ENNReal.toReal` distribution integrand vanishes identically on `(0, ∞)` and is
therefore integrable, yet `x ↦ (1 : ℝ) ^ (2 : ℝ)` is not integrable on `ℝ`. -/
theorem not_integrable_const_one_of_distribution_top :
    let f : ℝ → ℝ := fun _ ↦ 1
    IntegrableOn (fun t : ℝ ↦ (volume {x : ℝ | t ≤ f x}).toReal ^ (1 / (2 : ℝ)))
        (Ioi 0) volume ∧
      ¬ Integrable (fun x : ℝ ↦ f x ^ (2 : ℝ)) volume := by
  intro f
  have hzero : EqOn (fun t : ℝ ↦ (volume {x : ℝ | t ≤ f x}).toReal ^ (1 / (2 : ℝ)))
      0 (Ioi 0) := by
    intro t _
    by_cases ht : t ≤ 1
    · have : {x : ℝ | t ≤ f x} = univ := eq_univ_of_forall fun _ ↦ ht
      simp [this, Real.zero_rpow]
    · have : {x : ℝ | t ≤ f x} = ∅ := eq_empty_iff_forall_notMem.2 fun _ ↦ ht
      simp [this, Real.zero_rpow]
  refine ⟨(integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun hzero.symm
    measurableSet_Ioi, ?_⟩
  have hconst : (fun x : ℝ ↦ f x ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext x
    norm_num [f]
  rw [hconst, integrable_const_iff]
  rintro (h1 | htop)
  · norm_num at h1
  · have hlt := htop.measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact (lt_irrefl ∞) hlt

end Witnesses

end MeasureTheory
