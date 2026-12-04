module

public import PaperLib.Probability.EmpiricalProcess.LpCovering
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-Metric Adaptive-Entropy Bernstein Chaining

This module proves the truncated and full unweighted two-metric Bernstein chaining theorems for
normalized empirical processes over countable-pointwise-dense classes bounded in $L^2(P)$ and
$L^\infty(P)$, together with a nontrivial Rademacher base-case witness and a zero-membership
sharpness counterexample showing that `(0 : S → ℝ) ∈ 𝒢` cannot be dropped when entropy is
measured via `log N` rather than `log (1 + N)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.bernsteinChainingConst`, `ProbabilityTheory.bernsteinChainingConst_def`,
  `ProbabilityTheory.bernsteinChainingConst_pos`:
  universal constant `768` in the two-metric Bernstein chaining bounds.
- `ProbabilityTheory.integrable_empiricalSupDiscrepancy_of_eLpNorm_top_le`:
  integrability of the uniform empirical discrepancy over countable-pointwise-dense classes.
- `ProbabilityTheory.twoMetric_bernstein_chaining_truncated_le`:
  truncated two-metric adaptive-entropy Bernstein chaining bound down to scale `ε ∈ (0, M)`.
- `ProbabilityTheory.twoMetric_bernstein_chaining_le`:
  full unweighted two-metric Bernstein chaining bound (van der Vaart & Wellner, Theorem 2.14.21).
- `ProbabilityTheory.exists_twoMetric_bernstein_chaining_rademacher_witness`,
  `ProbabilityTheory.exists_singleton_not_zero_mem_counterexample`:
  Rademacher positive witness and `0 ∉ 𝒢` sharpness counterexample.

Following A. W. van der Vaart and J. A. Wellner (2023),
*Weak Convergence and Empirical Processes*, 2nd ed., Springer, Theorem 2.14.21, and E. Giné and
R. Nickl (2016), *Mathematical Foundations of Infinite-Dimensional Statistical Models*,
Cambridge Univ. Press:
- `\label{def:bchain-const}`: `bernsteinChainingConst`, `bernsteinChainingConst_def`,
  `bernsteinChainingConst_pos`.
- `\label{thm:bchain-two-metric-truncated}`:
  `integrable_empiricalSupDiscrepancy_of_eLpNorm_top_le`,
  `twoMetric_bernstein_chaining_truncated_le`.
- `\label{thm:bchain-two-metric-full}`: `twoMetric_bernstein_chaining_le`.
- `\label{thm:bchain-witnesses}`:
  `exists_twoMetric_bernstein_chaining_rademacher_witness`,
  `exists_singleton_not_zero_mem_counterexample`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Two-Metric Bernstein Chaining Theorem -/

section TwoMetricChaining

/-- Universal constant `768` in the two-metric Bernstein chaining bounds. -/
def bernsteinChainingConst : ℝ := 768

theorem bernsteinChainingConst_def : bernsteinChainingConst = 768 := by rfl

/-- Positivity of `bernsteinChainingConst`. -/
theorem bernsteinChainingConst_pos : 0 < bernsteinChainingConst := by
  norm_num [bernsteinChainingConst_def]

private def dyadicBudget (k : ℕ) : ℝ := (2 : ℝ) ^ k * (Real.log 2 / 2)

private lemma dyadicBudget_pos (k : ℕ) : 0 < dyadicBudget k :=
  mul_pos (pow_pos zero_lt_two k) (div_pos (Real.log_pos one_lt_two) zero_lt_two)

private def truncRep {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) (M : ℝ) (x : S) : ℝ :=
  if |hf.mk f x| ≤ M then hf.mk f x else 0

private lemma measurable_truncRep {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) (M : ℝ) : Measurable (truncRep hf M) :=
  Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hf.measurable_mk) measurable_const)
    hf.measurable_mk measurable_const

private lemma abs_truncRep_le {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) {M : ℝ} (hM : 0 ≤ M) (x : S) : |truncRep hf M x| ≤ M := by
  dsimp [truncRep]; split_ifs with h
  · exact h
  · rw [abs_zero]; exact hM

private lemma truncRep_ae_eq {S : Type*} [MeasurableSpace S] {P : Measure S} {f : S → ℝ}
    (hf : AEStronglyMeasurable f P) {M : ℝ} (hbdd : ∀ᵐ x ∂P, |f x| ≤ M) :
    truncRep hf M =ᵐ[P] f := by
  filter_upwards [hf.ae_eq_mk, hbdd] with x hmk hb
  have hb' : |hf.mk f x| ≤ M := hmk ▸ hb; simp [truncRep, hb', hmk]

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    (∫ ω, (∑ j ∈ s, f j ω) ∂μ) = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    have hsum : (fun ω ↦ ∑ j ∈ Finset.cons a t ha, f j ω) =
        fun ω ↦ f a ω + ∑ j ∈ t, f j ω := by ext ω; exact Finset.sum_cons ha
    rw [hsum, integral_add (hf a (Finset.mem_cons_self a t))
      (integrable_finset_sum_fun t fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)),
      Finset.sum_cons, ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

private lemma eLpNorm_sub_triangle {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {P : Measure S} (f g h : S → ℝ) :
    eLpNorm (f - g) p P ≤ eLpNorm (f - h) p P + eLpNorm (g - h) p P := by
  rw [show f - g = (f - h) + -(g - h) by ext x; simp]
  exact (eLpNorm_add_le hp).trans_eq (by rw [eLpNorm_neg])

private lemma ae_abs_le_of_eLpNorm_top_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    {f : S → ℝ} (hf : AEStronglyMeasurable f P) {M : ℝ} (hM : 0 ≤ M)
    (htop : eLpNorm f ⊤ P ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂P, |f x| ≤ M := by
  rw [eLpNorm_exponent_top hf] at htop
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := P)] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp
    ((Real.eNorm_eq_ofReal_abs (f x)).symm.trans_le (hx.trans htop))

private lemma integral_sq_le_of_eLpNorm_two_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    {f : S → ℝ} (hf : AEStronglyMeasurable f P) {σ : ℝ} (hσ : 0 ≤ σ)
    (h2 : eLpNorm f 2 P ≤ ENNReal.ofReal σ) : ∫ x, (f x) ^ 2 ∂P ≤ σ ^ 2 := by
  have _ := hf
  have hLp : MemLp f 2 P := h2.trans_lt ENNReal.ofReal_lt_top
  have heq := hLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at heq
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at heq
  have hsqrt : √(∫ x, (f x) ^ 2 ∂P) ≤ σ := (ENNReal.ofReal_le_ofReal_iff hσ).mp (heq ▸ h2)
  exact (Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (f x))).symm.trans_le
    (sq_le_sq' (by linarith [Real.sqrt_nonneg (∫ x, (f x) ^ 2 ∂P)]) hsqrt)

private lemma entropy_nonneg_of_zero_mem {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞}
    {P : Measure S} {𝒢 : Set (S → ℝ)} (h0 : (0 : S → ℝ) ∈ 𝒢) {H : ℝ → ℝ}
    (hcov : ∀ δ > 0, (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)))
    {δ : ℝ} (hδ : 0 < δ) : 0 ≤ H δ := by
  have h1 : (1 : ℕ∞) ≤ lpCoveringNumber P p δ 𝒢 := by
    rw [lpCoveringNumber_def]
    refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
    obtain ⟨g, hg, _⟩ := (isLpNet_iff.mp h𝒩) 0 h0
    exact_mod_cast (Finset.card_pos.mpr ⟨g, hg⟩ : 1 ≤ 𝒩.card)
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) :=
    (by exact_mod_cast h1 : (1 : ℝ≥0∞) ≤ (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞)).trans (hcov δ hδ)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hle
  exact Real.one_le_exp_iff.mp hle

private lemma diameter_le_two_mul_of_entropy_lt_log_two {S : Type*} [MeasurableSpace S]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {P : Measure S} {𝒢 : Set (S → ℝ)} (h0 : (0 : S → ℝ) ∈ 𝒢)
    {δ H : ℝ} (hδ : 0 < δ)
    (hcov : (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp H))
    (hH : H < Real.log 2) {g : S → ℝ} (hg : g ∈ 𝒢) :
    eLpNorm g p P ≤ ENNReal.ofReal (2 * δ) := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isLpNet_card_le_of_lpCoveringNumber_le (Real.exp_nonneg H) hcov
  have hexp_lt : Real.exp H < 2 := by simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hH
  have hcard_lt : 𝒩.card < 2 := by exact_mod_cast hcard.trans_lt hexp_lt
  obtain ⟨u₀, hu₀_mem, hu₀_bd⟩ := (isLpNet_iff.mp h𝒩) 0 h0
  obtain ⟨u₁, hu₁_mem, hu₁_bd⟩ := (isLpNet_iff.mp h𝒩) g hg
  have hcard1 : 𝒩.card = 1 := by
    have hpos : 0 < 𝒩.card := Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩; omega
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
  rw [Finset.mem_singleton.mp hu₀_mem] at hu₀_bd
  rw [Finset.mem_singleton.mp hu₁_mem] at hu₁_bd
  simpa [sub_zero, ENNReal.ofReal_add hδ.le hδ.le, two_mul] using
    (eLpNorm_sub_triangle hp g 0 c).trans (add_le_add hu₁_bd hu₀_bd)

private def entInv (H : ℝ → ℝ) (R B : ℝ) : ℝ :=
  sInf ({R} ∪ {δ : ℝ | 0 < δ ∧ δ ≤ R ∧ H δ ≤ B})

private lemma entInv_bddBelow (H : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (B : ℝ) :
    BddBelow ({R} ∪ {δ : ℝ | 0 < δ ∧ δ ≤ R ∧ H δ ≤ B}) :=
  ⟨0, fun x hx ↦ by rcases hx with h | ⟨h, _, _⟩; exacts [h.symm ▸ hR.le, h.le]⟩

private lemma entInv_le_self (H : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (B : ℝ) : entInv H R B ≤ R :=
  csInf_le (entInv_bddBelow H hR B) (Or.inl rfl)

private lemma entInv_pos {H : ℝ → ℝ} (htend : Tendsto H (nhdsWithin 0 (Ioi 0)) atTop)
    {R : ℝ} (hR : 0 < R) (B : ℝ) : 0 < entInv H R B := by
  have hev : ∀ᶠ x in nhdsWithin 0 (Ioi 0), B + 1 ≤ H x := tendsto_atTop.mp htend (B + 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  refine (lt_min hR (half_pos hr₀_pos)).trans_le (le_csInf ⟨R, Or.inl rfl⟩ fun x hx ↦ ?_)
  rcases hx with h | ⟨hx0, _, hHx⟩
  · exact h.symm ▸ min_le_left _ _
  · by_contra hlt; push Not at hlt
    have hx_lt : x < r₀ := hlt.trans_le ((min_le_right _ _).trans (half_le_self hr₀_pos.le))
    linarith [hr₀ (by simpa [Real.dist_eq, abs_of_pos hx0] using hx_lt) hx0]

private lemma entInv_anti {H : ℝ → ℝ} {R : ℝ} (hR : 0 < R) {B₁ B₂ : ℝ} (hle : B₁ ≤ B₂) :
    entInv H R B₂ ≤ entInv H R B₁ :=
  csInf_le_csInf (entInv_bddBelow H hR B₂) ⟨R, Or.inl rfl⟩ fun x hx ↦ by
    rcases hx with h | ⟨h1, h2, h3⟩; exacts [Or.inl h, Or.inr ⟨h1, h2, h3.trans hle⟩]

private lemma gt_of_lt_entInv {H : ℝ → ℝ} {R B δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ)
    (hδ : δ < entInv H R B) : B < H δ := by
  by_contra hle; push Not at hle
  exact not_le_of_gt hδ (csInf_le (entInv_bddBelow H hR B)
    (Or.inr ⟨hδ0, hδ.le.trans (entInv_le_self H hR B), hle⟩))

private lemma tendsto_entInv_atTop {H : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    Tendsto (fun B : ℝ ↦ entInv H R B) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ₀ : ℝ := min R (ε / 2)
  have hδ₀ : 0 < δ₀ := lt_min hR (half_pos hε)
  refine ⟨H δ₀, fun B hB ↦ ?_⟩
  have hnn : 0 ≤ entInv H R B := le_csInf ⟨R, Or.inl rfl⟩ fun x hx ↦ by
    rcases hx with h | ⟨h, _, _⟩; exacts [h.symm ▸ hR.le, h.le]
  have hle : entInv H R B ≤ δ₀ :=
    csInf_le (entInv_bddBelow H hR B) (Or.inr ⟨hδ₀, min_le_left _ _, hB⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))

private lemma exists_internal_net {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {P : Measure S} {𝒢 : Set (S → ℝ)} {F : Finset (S → ℝ)}
    (hFG : (F : Set (S → ℝ)) ⊆ 𝒢) {R : ℝ} (hR : 0 < R)
    (henv : ∀ g ∈ 𝒢, eLpNorm g p P ≤ ENNReal.ofReal R) {H : ℝ → ℝ}
    (hanti : AntitoneOn H (Ioi 0)) (htend : Tendsto H (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov : ∀ δ > 0, (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : Finset (S → ℝ), (A.card : ℝ) ≤ Real.exp B ∧
      ∀ g ∈ F, ∃ u ∈ A, eLpNorm (g - u) p P ≤ ENNReal.ofReal (3 * entInv H R B) := by
  classical
  set α : ℝ := entInv H R B
  have hα_pos : 0 < α := entInv_pos htend hR B
  rcases (entInv_le_self H hR B).eq_or_lt with hEq | hlt
  · refine ⟨{0}, by simpa using Real.one_le_exp hB, fun g hg ↦ ⟨0, by simp, ?_⟩⟩
    rw [sub_zero]; exact (henv g (hFG hg)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · set δ' : ℝ := min R ((3 / 2) * α)
    obtain ⟨x, hx_mem, hx_lt⟩ := exists_lt_of_csInf_lt ⟨R, Or.inl rfl⟩
      (lt_min hlt (by linarith) : α < δ')
    rcases hx_mem with h | ⟨hx0, _, hHx⟩
    · exact absurd h (hx_lt.trans_le (min_le_left _ _)).ne
    have hδ'_pos : 0 < δ' := hx0.trans hx_lt
    have hHδ' : H δ' ≤ B := (hanti hx0 hδ'_pos hx_lt.le).trans hHx
    have hcovF : (lpCoveringNumber P p δ' (F : Set (S → ℝ)) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp B) :=
      ((ENat.toENNReal_le.mpr (lpCoveringNumber_mono_set P p δ' hFG)).trans
        (hcov δ' hδ'_pos)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hHδ'))
    obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isLpNet_card_le_of_lpCoveringNumber_le (Real.exp_nonneg B) hcovF
    let 𝒩_act := 𝒩.filter fun h ↦ ∃ g ∈ F, eLpNorm (g - h) p P ≤ ENNReal.ofReal δ'
    let pick : {h // h ∈ 𝒩_act} → (S → ℝ) := fun h ↦ (Finset.mem_filter.mp h.2).2.choose
    let A : Finset (S → ℝ) := 𝒩_act.attach.image pick
    have hc : A.card ≤ 𝒩.card := Finset.card_image_le.trans
      (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
    refine ⟨A, (by exact_mod_cast hc : (A.card : ℝ) ≤ _).trans hcard, fun g hg ↦ ?_⟩
    obtain ⟨h, hh𝒩, hgh⟩ := (isLpNet_iff.mp h𝒩) g hg
    have hh_act : h ∈ 𝒩_act := Finset.mem_filter.mpr ⟨hh𝒩, ⟨g, hg, hgh⟩⟩
    refine ⟨pick ⟨h, hh_act⟩, Finset.mem_image_of_mem pick (Finset.mem_attach _ _), ?_⟩
    have huh : eLpNorm (pick ⟨h, hh_act⟩ - h) p P ≤ ENNReal.ofReal δ' :=
      (Finset.mem_filter.mp hh_act).2.choose_spec.2
    refine ((eLpNorm_sub_triangle hp g (pick ⟨h, hh_act⟩) h).trans (add_le_add hgh huh)).trans ?_
    rw [← ENNReal.ofReal_add hδ'_pos.le hδ'_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right R ((3 / 2) * α)])

private lemma level_zero_eLpNorm_le {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {P : Measure S} {𝒢 : Set (S → ℝ)} (h0G : (0 : S → ℝ) ∈ 𝒢) {R : ℝ} (hR : 0 < R)
    (henv : ∀ g ∈ 𝒢, eLpNorm g p P ≤ ENNReal.ofReal R) {H : ℝ → ℝ}
    (hanti : AntitoneOn H (Ioi 0)) (htend : Tendsto H (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov : ∀ δ > 0, (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)))
    {g : S → ℝ} (hg : g ∈ 𝒢) :
    eLpNorm (g - 0) p P ≤ ENNReal.ofReal (6 * entInv H R (dyadicBudget 0)) := by
  rw [sub_zero]
  have hα_pos : 0 < entInv H R (dyadicBudget 0) := entInv_pos htend hR (dyadicBudget 0)
  rcases (entInv_le_self H hR (dyadicBudget 0)).eq_or_lt with hEq | hlt
  · exact (henv g hg).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · set δ' : ℝ := min R ((3 / 2) * entInv H R (dyadicBudget 0))
    obtain ⟨x, hx_mem, hx_lt⟩ := exists_lt_of_csInf_lt ⟨R, Or.inl rfl⟩
      (lt_min hlt (by linarith) : entInv H R (dyadicBudget 0) < δ')
    rcases hx_mem with h | ⟨hx0, _, hHx⟩
    · exact absurd h (hx_lt.trans_le (min_le_left _ _)).ne
    have hδ'_pos : 0 < δ' := hx0.trans hx_lt
    have hHlt : H δ' < Real.log 2 := by
      have hle : H δ' ≤ Real.log 2 / 2 := by
        simpa [dyadicBudget] using (hanti hx0 hδ'_pos hx_lt.le).trans hHx
      linarith [Real.log_pos one_lt_two]
    exact (diameter_le_two_mul_of_entropy_lt_log_two hp h0G hδ'_pos
      (hcov δ' hδ'_pos) hHlt hg).trans (ENNReal.ofReal_le_ofReal
        (by linarith [min_le_right R ((3 / 2) * entInv H R (dyadicBudget 0))]))

private lemma exists_level_approx {S : Type*} [MeasurableSpace S] [DecidableEq (S → ℝ)]
    {P : Measure S} {𝒢 : Set (S → ℝ)} (h0G : (0 : S → ℝ) ∈ 𝒢) {F : Finset (S → ℝ)}
    (h0F : (0 : S → ℝ) ∈ F) (hFG : (F : Set (S → ℝ)) ⊆ 𝒢) {ς M : ℝ} (hς : 0 < ς) (hM : 0 < M)
    (hL2 : ∀ g ∈ 𝒢, eLpNorm g 2 P ≤ ENNReal.ofReal ς)
    (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M)
    {H₂ H_top : ℝ → ℝ} (hanti₂ : AntitoneOn H₂ (Ioi 0)) (hanti_top : AntitoneOn H_top (Ioi 0))
    (htend₂ : Tendsto H₂ (nhdsWithin 0 (Ioi 0)) atTop)
    (htend_top : Tendsto H_top (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov₂ : ∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H₂ δ)))
    (hcov_top : ∀ δ > 0, (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H_top δ)))
    (k : ℕ) :
    ∃ π : (S → ℝ) → (S → ℝ),
      (k = 0 → ∀ g, π g = 0) ∧ (∀ g ∈ F, π g ∈ F) ∧
      ((F.image π).card : ℝ) ≤ Real.exp (2 * dyadicBudget k) ∧
      (∀ g ∈ F, eLpNorm (g - π g) 2 P ≤ ENNReal.ofReal (6 * entInv H₂ ς (dyadicBudget k))) ∧
      (∀ g ∈ F, eLpNorm (g - π g) ⊤ P ≤ ENNReal.ofReal (6 * entInv H_top M (dyadicBudget k))) := by
  have hB_nn : 0 ≤ dyadicBudget k := (dyadicBudget_pos k).le
  rcases eq_or_ne k 0 with rfl | hk0
  · have himg : F.image (fun _ : S → ℝ ↦ (0 : S → ℝ)) = {0} := by
      ext f; simp only [Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, h0F, h.symm⟩⟩
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ h0F, ?_,
      fun g hg ↦ level_zero_eLpNorm_le one_le_two h0G hς hL2 hanti₂ htend₂ hcov₂ (hFG hg),
      fun g hg ↦ level_zero_eLpNorm_le le_top h0G hM hLinf hanti_top htend_top hcov_top (hFG hg)⟩
    rw [himg]; simpa using Real.one_le_exp (by positivity)
  · obtain ⟨A₂, hA₂_card, hA₂_cov⟩ :=
      exists_internal_net one_le_two hFG hς hL2 hanti₂ htend₂ hcov₂ hB_nn
    obtain ⟨A_top, hA_top_card, hA_top_cov⟩ :=
      exists_internal_net le_top hFG hM hLinf hanti_top htend_top hcov_top hB_nn
    let u₂ : (S → ℝ) → (S → ℝ) := fun g ↦ if hg : g ∈ F then (hA₂_cov g hg).choose else 0
    let u_top : (S → ℝ) → (S → ℝ) := fun g ↦ if hg : g ∈ F then (hA_top_cov g hg).choose else 0
    let φ : (S → ℝ) → (S → ℝ) × (S → ℝ) := fun g ↦ (u₂ g, u_top g)
    let rep : {q // q ∈ F.image φ} → (S → ℝ) := fun q ↦ (Finset.mem_image.mp q.2).choose
    let π : (S → ℝ) → (S → ℝ) := fun g ↦
      if hg : g ∈ F then rep ⟨φ g, Finset.mem_image_of_mem φ hg⟩ else 0
    have hπF : ∀ g ∈ F, π g ∈ F := fun g hg ↦ by
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hg)]
      exact (Finset.mem_image.mp (Finset.mem_image_of_mem φ hg)).choose_spec.1
    have hπ_φ : ∀ g ∈ F, φ (π g) = φ g := fun g hg ↦ by
      dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hg)]
      exact (Finset.mem_image.mp (Finset.mem_image_of_mem φ hg)).choose_spec.2
    have hcard : ((F.image π).card : ℝ) ≤ Real.exp (2 * dyadicBudget k) := by
      have hsub_img : F.image π ⊆ (F.image φ).attach.image rep := fun h hh ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
        dsimp [π]; rw [dite_eq_left_of_eq_true (eq_true hg)]
        exact Finset.mem_image_of_mem rep (Finset.mem_attach _ _)
      have hsub_prod : F.image φ ⊆ A₂ ×ˢ A_top := fun q hq ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · dsimp [φ, u₂]; rw [dite_eq_left_of_eq_true (eq_true hg)]
          exact (hA₂_cov g hg).choose_spec.1
        · dsimp [φ, u_top]; rw [dite_eq_left_of_eq_true (eq_true hg)]
          exact (hA_top_cov g hg).choose_spec.1
      have hnat : (F.image π).card ≤ A₂.card * A_top.card :=
        ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans
          (by rw [Finset.card_attach, ← Finset.card_product]; exact Finset.card_le_card hsub_prod)
      calc ((F.image π).card : ℝ) ≤ (A₂.card : ℝ) * (A_top.card : ℝ) := by exact_mod_cast hnat
        _ ≤ Real.exp (dyadicBudget k) * Real.exp (dyadicBudget k) :=
            mul_le_mul hA₂_card hA_top_card (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (2 * dyadicBudget k) := by rw [← Real.exp_add]; ring_nf
    refine ⟨π, fun h ↦ absurd h hk0, hπF, hcard, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hδ_nn : 0 ≤ 3 * entInv H₂ ς (dyadicBudget k) :=
        by linarith [entInv_pos htend₂ hς (dyadicBudget k)]
      have hu_g : eLpNorm (g - u₂ g) 2 P ≤ ENNReal.ofReal (3 * entInv H₂ ς (dyadicBudget k)) := by
        dsimp [u₂]; rw [dite_eq_left_of_eq_true (eq_true hg)]; exact (hA₂_cov g hg).choose_spec.2
      have hu_π : eLpNorm (π g - u₂ g) 2 P ≤ ENNReal.ofReal (3 * entInv H₂ ς (dyadicBudget k)) := by
        have hEq : u₂ (π g) = u₂ g := congrArg Prod.fst (hπ_φ g hg)
        rw [← hEq]; dsimp [u₂]; rw [dite_eq_left_of_eq_true (eq_true (hπF g hg))]
        exact (hA₂_cov (π g) (hπF g hg)).choose_spec.2
      refine ((eLpNorm_sub_triangle one_le_two g (π g) (u₂ g)).trans
        (add_le_add hu_g hu_π)).trans_eq ?_
      rw [← ENNReal.ofReal_add hδ_nn hδ_nn]; congr 1; ring
    · have hη_nn : 0 ≤ 3 * entInv H_top M (dyadicBudget k) :=
        by linarith [entInv_pos htend_top hM (dyadicBudget k)]
      have hu_g : eLpNorm (g - u_top g) ⊤ P ≤
          ENNReal.ofReal (3 * entInv H_top M (dyadicBudget k)) := by
        dsimp [u_top]; rw [dite_eq_left_of_eq_true (eq_true hg)]
        exact (hA_top_cov g hg).choose_spec.2
      have hu_π : eLpNorm (π g - u_top g) ⊤ P ≤
          ENNReal.ofReal (3 * entInv H_top M (dyadicBudget k)) := by
        have hEq : u_top (π g) = u_top g := congrArg Prod.snd (hπ_φ g hg)
        rw [← hEq]; dsimp [u_top]; rw [dite_eq_left_of_eq_true (eq_true (hπF g hg))]
        exact (hA_top_cov (π g) (hπF g hg)).choose_spec.2
      refine ((eLpNorm_sub_triangle le_top g (π g) (u_top g)).trans
        (add_le_add hu_g hu_π)).trans_eq ?_
      rw [← ENNReal.ofReal_add hη_nn hη_nn]; congr 1; ring

private lemma abel_sum_eq (d w : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), d j * w j =
      d K * (∑ j ∈ Finset.range (K + 1), w j) +
        ∑ k ∈ Finset.range K, (d k - d (k + 1)) * (∑ j ∈ Finset.range (k + 1), w j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ (fun j ↦ d j * w j) (K + 1), ih,
      Finset.sum_range_succ (fun k ↦ (d k - d (k + 1)) * ∑ j ∈ Finset.range (k + 1), w j) K,
      Finset.sum_range_succ w (K + 1), Finset.sum_range_succ w K]
    ring

private lemma integrableOn_Ioc_of_antitoneOn {Φ : ℝ → ℝ} (hanti : AntitoneOn Φ (Ioi 0))
    {a b : ℝ} (ha : 0 < a) : IntegrableOn Φ (Ioc a b) := by
  rcases lt_or_ge b a with hlt | _
  · simp [Set.Ioc_eq_empty (not_lt.mpr hlt.le)]
  · have hsub : Icc a b ⊆ Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
    exact ((hanti.mono hsub).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self

private lemma abel_integral_bound {Φ : ℝ → ℝ} (hanti : AntitoneOn Φ (Ioi 0))
    (hnn : ∀ x > 0, 0 ≤ Φ x) {R C : ℝ} (hC : 0 ≤ C) {d w : ℕ → ℝ}
    (hd_pos : ∀ k, 0 < d k) (hd_le : d 0 ≤ R) (hd_anti : Antitone d)
    (hw_sum : ∀ k, ∑ j ∈ Finset.range (k + 1), w j ≤ C * w k)
    (hw_le : ∀ k, ∀ x ∈ Ioo 0 (d k), w k ≤ Φ x) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), d j * w j ≤ (2 * C) * ∫ x in Ioc (d K / 2) R, Φ x := by
  have hrect : ∀ {a b c : ℝ}, 0 < a → a ≤ b → (∀ x ∈ Ioo a b, c ≤ Φ x) →
      (b - a) * c ≤ ∫ x in Ioc a b, Φ x := by
    intro a b c ha hab hc
    rcases hab.eq_or_lt with rfl | _
    · simp
    · have hint : IntegrableOn Φ (Ioo a b) :=
        (integrableOn_Ioc_of_antitoneOn hanti ha).mono_set Ioo_subset_Ioc_self
      have hconst : ∫ _x in Ioo a b, c = (b - a) * c := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
      rw [← hconst, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) hint
        measurableSet_Ioo hc
  have hsum_int : ∀ n : ℕ, ∑ k ∈ Finset.range n, (∫ x in Ioc (d (k + 1)) (d k), Φ x) =
      ∫ x in Ioc (d n) (d 0), Φ x := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_comm, ← setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_Ioc_of_antitoneOn hanti (hd_pos (n + 1)))
        (integrableOn_Ioc_of_antitoneOn hanti (hd_pos n)),
        Ioc_union_Ioc_eq_Ioc (hd_anti (Nat.le_succ n)) (hd_anti (Nat.zero_le n))]
  rw [abel_sum_eq d w K]
  have ht1 : d K * (∑ j ∈ Finset.range (K + 1), w j) ≤
      (2 * C) * ∫ x in Ioc (d K / 2) (d K), Φ x := by
    calc d K * (∑ j ∈ Finset.range (K + 1), w j)
        ≤ d K * (C * w K) := mul_le_mul_of_nonneg_left (hw_sum K) (hd_pos K).le
      _ = (2 * C) * ((d K - d K / 2) * w K) := by ring
      _ ≤ (2 * C) * ∫ x in Ioc (d K / 2) (d K), Φ x :=
          mul_le_mul_of_nonneg_left (hrect (half_pos (hd_pos K)) (half_le_self (hd_pos K).le)
            fun x hx ↦ hw_le K x ⟨(half_pos (hd_pos K)).trans hx.1, hx.2⟩) (by positivity)
  have ht2 : ∑ k ∈ Finset.range K, (d k - d (k + 1)) * (∑ j ∈ Finset.range (k + 1), w j) ≤
      C * ∫ x in Ioc (d K) (d 0), Φ x := by
    calc ∑ k ∈ Finset.range K, (d k - d (k + 1)) * (∑ j ∈ Finset.range (k + 1), w j)
        ≤ ∑ k ∈ Finset.range K, C * ((d k - d (k + 1)) * w k) := Finset.sum_le_sum fun k _ ↦ by
            have hd_nn : 0 ≤ d k - d (k + 1) := sub_nonneg.mpr (hd_anti (Nat.le_succ k))
            nlinarith [hw_sum k]
      _ ≤ ∑ k ∈ Finset.range K, C * ∫ x in Ioc (d (k + 1)) (d k), Φ x :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (hrect (hd_pos (k + 1)) (hd_anti (Nat.le_succ k)) fun x hx ↦
              hw_le k x ⟨(hd_pos (k + 1)).trans hx.1, hx.2⟩) hC
      _ = C * ∫ x in Ioc (d K) (d 0), Φ x := by rw [← Finset.mul_sum, hsum_int K]
  have hunion : (∫ x in Ioc (d K / 2) (d K), Φ x) + (∫ x in Ioc (d K) (d 0), Φ x) ≤
      ∫ x in Ioc (d K / 2) R, Φ x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_Ioc_of_antitoneOn hanti (half_pos (hd_pos K)))
      (integrableOn_Ioc_of_antitoneOn hanti (hd_pos K)),
      Ioc_union_Ioc_eq_Ioc (half_le_self (hd_pos K).le) (hd_anti (Nat.zero_le K))]
    exact setIntegral_mono_set (integrableOn_Ioc_of_antitoneOn hanti (half_pos (hd_pos K)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        hnn x ((half_pos (hd_pos K)).trans hx.1))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hd_le))
  have hint2_nn : 0 ≤ ∫ x in Ioc (d K) (d 0), Φ x :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦ hnn x ((hd_pos K).trans hx.1)
  nlinarith

private lemma geom_sqrt_dyadicBudget_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), √(dyadicBudget j) ≤ 4 * √(dyadicBudget k) := by
  induction k with
  | zero => simp; linarith [Real.sqrt_nonneg (dyadicBudget 0)]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : √(dyadicBudget (k + 1)) = √2 * √(dyadicBudget k) := by
      dsimp [dyadicBudget]; rw [pow_succ', mul_assoc, Real.sqrt_mul zero_le_two]
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * √(2 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hpow]; nlinarith [Real.sqrt_nonneg (dyadicBudget k), Real.sqrt_nonneg (2 : ℝ)]

private lemma geom_dyadicBudget_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), dyadicBudget j ≤ 2 * dyadicBudget k := by
  induction k with
  | zero => simp; linarith [dyadicBudget_pos 0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h2 : dyadicBudget (k + 1) = 2 * dyadicBudget k := by
      dsimp [dyadicBudget]; rw [pow_succ']; ring
    linarith

private lemma mul_sqrt_supDiscrepancy_finset_eq {S : Type*} [MeasurableSpace S]
    (P : Measure S) {m : ℕ} {F : Finset (S → ℝ)} (hF : F.Nonempty) (ω : Fin m → S) :
    √(m : ℝ) * empiricalSupDiscrepancy P (F : Set (S → ℝ)) ω =
      F.sup' hF (fun g ↦ |empiricalProcessOfFintype P ω g|) := by
  rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P hF ω]
  obtain ⟨g₀, hg₀, hEq⟩ := Finset.exists_mem_eq_sup' hF
    (fun g ↦ |empiricalExpectation ω g - ∫ x, g x ∂P|)
  refine le_antisymm ?_ ?_
  · rw [hEq]
    have h1 : √(m : ℝ) * |empiricalExpectation ω g₀ - ∫ x, g₀ x ∂P| =
        |empiricalProcessOfFintype P ω g₀| := by
      rw [empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg (m : ℝ))]
    rw [h1]
    exact Finset.le_sup' (fun g ↦ |empiricalProcessOfFintype P ω g|) hg₀
  · refine Finset.sup'_le hF _ fun g hg ↦ ?_
    rw [empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg (m : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun g ↦ |empiricalExpectation ω g - ∫ x, g x ∂P|) hg)
      (Real.sqrt_nonneg (m : ℝ))

private lemma finset_bernstein_chaining_depth_le {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {𝒢 : Set (S → ℝ)}
    (h0G : (0 : S → ℝ) ∈ 𝒢) (hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P)
    {F : Finset (S → ℝ)} (h0F : (0 : S → ℝ) ∈ F) (hFG : (F : Set (S → ℝ)) ⊆ 𝒢)
    {ς M : ℝ} (hς : 0 < ς) (hM : 0 < M)
    (hL2 : ∀ g ∈ 𝒢, eLpNorm g 2 P ≤ ENNReal.ofReal ς)
    (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M)
    {H₂ H_top : ℝ → ℝ} (hanti₂ : AntitoneOn H₂ (Ioi 0)) (hanti_top : AntitoneOn H_top (Ioi 0))
    (htend₂ : Tendsto H₂ (nhdsWithin 0 (Ioi 0)) atTop)
    (htend_top : Tendsto H_top (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov₂ : ∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H₂ δ)))
    (hcov_top : ∀ δ > 0, (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H_top δ)))
    (K : ℕ) :
    √(m : ℝ) * ∫ ω, empiricalSupDiscrepancy P (F : Set (S → ℝ)) ω
        ∂Measure.pi (fun _ : Fin m ↦ P) ≤
      12 * √(m : ℝ) * entInv H_top M (dyadicBudget (K + 1)) +
        576 * (∫ δ in Ioc (entInv H₂ ς (dyadicBudget K) / 2) ς, √(H₂ δ)) +
        (768 / √(m : ℝ)) * ∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ := by
  classical
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  set δ : ℕ → ℝ := fun k ↦ entInv H₂ ς (dyadicBudget k)
  set η : ℕ → ℝ := fun k ↦ entInv H_top M (dyadicBudget k)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ entInv_pos htend₂ hς (dyadicBudget k)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ entInv_pos htend_top hM (dyadicBudget k)
  have hB_mono : Monotone dyadicBudget := fun i j hij ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hij) (div_pos (Real.log_pos one_lt_two) zero_lt_two).le
  have hδ_anti : Antitone δ := fun i j hij ↦ entInv_anti hς (hB_mono hij)
  have hη_anti : Antitone η := fun i j hij ↦ entInv_anti hM (hB_mono hij)
  have hex := fun k ↦ exists_level_approx h0G h0F hFG hς hM hL2 hLinf hanti₂ hanti_top
    htend₂ htend_top hcov₂ hcov_top k
  let π : ℕ → (S → ℝ) → (S → ℝ) := fun k ↦ (hex k).choose
  have hπ0 : ∀ g, π 0 g = 0 := (hex 0).choose_spec.1 rfl
  have hπF : ∀ k, ∀ g ∈ F, π k g ∈ F := fun k ↦ (hex k).choose_spec.2.1
  have hπ_card : ∀ k, ((F.image (π k)).card : ℝ) ≤ Real.exp (2 * dyadicBudget k) :=
    fun k ↦ (hex k).choose_spec.2.2.1
  have hπ_L2 : ∀ k, ∀ g ∈ F, eLpNorm (g - π k g) 2 P ≤ ENNReal.ofReal (6 * δ k) :=
    fun k ↦ (hex k).choose_spec.2.2.2.1
  have hπ_Linf : ∀ k, ∀ g ∈ F, eLpNorm (g - π k g) ⊤ P ≤ ENNReal.ofReal (6 * η k) :=
    fun k ↦ (hex k).choose_spec.2.2.2.2
  have hF_ne : F.Nonempty := ⟨0, h0F⟩
  have hF_int : ∀ g ∈ F, Integrable g P := fun g hg ↦
    Integrable.of_bound (hmeas g (hFG hg)) M
      ((ae_abs_le_of_eLpNorm_top_le (hmeas g (hFG hg)) hM.le (hLinf g (hFG hg))).mono
        fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)
  let J : ℕ → Finset ((S → ℝ) × (S → ℝ)) := fun k ↦ F.image (fun g ↦ (π k g, π (k + 1) g))
  have htel : ∀ ω : Fin m → S,
      √(m : ℝ) * empiricalSupDiscrepancy P (F : Set (S → ℝ)) ω ≤
        (∑ k ∈ Finset.range (K + 1), (J k).sup' (hF_ne.image _)
          (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|)) +
        F.sup' hF_ne (fun g ↦ |empiricalProcessOfFintype P ω (g - π (K + 1) g)|) := fun ω ↦ by
    rw [mul_sqrt_supDiscrepancy_finset_eq P hF_ne ω]
    refine Finset.sup'_le hF_ne _ fun g hg ↦ ?_
    have hind : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        empiricalProcessOfFintype P ω (π (k + 1) g - π k g) =
        empiricalProcessOfFintype P ω (π n g) := fun n ↦ by
      induction n with
      | zero => simp [hπ0 g]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hsub := empiricalProcessOfFintype_sub ω (hF_int _ (hπF (n + 1) g hg))
          (hF_int _ (hπF n g hg))
        change empiricalProcessOfFintype P ω (π n g) +
          empiricalProcessOfFintype P ω (fun a ↦ π (n + 1) g a - π n g a) = _
        rw [hsub]; ring
    have hchain : empiricalProcessOfFintype P ω g =
        (∑ k ∈ Finset.range (K + 1), empiricalProcessOfFintype P ω (π (k + 1) g - π k g)) +
        empiricalProcessOfFintype P ω (g - π (K + 1) g) := by
      rw [hind (K + 1)]
      have hsub := empiricalProcessOfFintype_sub ω (hF_int g hg) (hF_int _ (hπF (K + 1) g hg))
      change _ = empiricalProcessOfFintype P ω (π (K + 1) g) +
        empiricalProcessOfFintype P ω (fun a ↦ g a - π (K + 1) g a)
      rw [hsub]; ring
    rw [hchain]
    have habs1 := abs_add_le
      (∑ k ∈ Finset.range (K + 1), empiricalProcessOfFintype P ω (π (k + 1) g - π k g))
      (empiricalProcessOfFintype P ω (g - π (K + 1) g))
    have habs2 := Finset.abs_sum_le_sum_abs
      (fun k ↦ empiricalProcessOfFintype P ω (π (k + 1) g - π k g)) (Finset.range (K + 1))
    have hsup1 : ∑ k ∈ Finset.range (K + 1), |empiricalProcessOfFintype P ω (π (k + 1) g - π k g)| ≤
        ∑ k ∈ Finset.range (K + 1), (J k).sup' (hF_ne.image _)
          (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|) :=
      Finset.sum_le_sum fun k _ ↦ Finset.le_sup'
        (f := fun uv : (S → ℝ) × (S → ℝ) ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|)
        (Finset.mem_image_of_mem (fun g' ↦ (π k g', π (k + 1) g')) hg)
    have hsup2 : |empiricalProcessOfFintype P ω (g - π (K + 1) g)| ≤
        F.sup' hF_ne (fun g' ↦ |empiricalProcessOfFintype P ω (g' - π (K + 1) g')|) :=
      Finset.le_sup' (fun g' ↦ |empiricalProcessOfFintype P ω (g' - π (K + 1) g')|) hg
    linarith
  have hlink_meas : ∀ k, ∀ uv ∈ J k, AEStronglyMeasurable (uv.2 - uv.1) P := fun k _ huv ↦ by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp huv
    exact (hmeas _ (hFG (hπF (k + 1) g hg))).sub (hmeas _ (hFG (hπF k g hg)))
  have hlink_bdd : ∀ k, ∀ uv ∈ J k, ∀ᵐ x ∂P, |(uv.2 - uv.1) x| ≤ 12 * η k := fun k _ huv ↦ by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp huv
    refine ae_abs_le_of_eLpNorm_top_le (hlink_meas k _ huv) (by linarith [hη_pos k]) ?_
    have htri : eLpNorm (π (k + 1) g - π k g) ⊤ P ≤
        eLpNorm (g - π k g) ⊤ P + eLpNorm (g - π (k + 1) g) ⊤ P := by
      rw [show π (k + 1) g - π k g = -(g - π (k + 1) g) + (g - π k g) by ext z; simp, add_comm]
      exact (eLpNorm_add_le le_top).trans_eq (by rw [eLpNorm_neg])
    refine (htri.trans (add_le_add (hπ_Linf k g hg) (hπ_Linf (k + 1) g hg))).trans ?_
    rw [← ENNReal.ofReal_add (by linarith [hη_pos k]) (by linarith [hη_pos (k + 1)])]
    exact ENNReal.ofReal_le_ofReal (by linarith [hη_anti (Nat.le_succ k)])
  have hlink_var : ∀ k, ∀ uv ∈ J k, ∫ x, ((uv.2 - uv.1) x) ^ 2 ∂P ≤ (12 * δ k) ^ 2 :=
    fun k _ huv ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp huv
      refine integral_sq_le_of_eLpNorm_two_le (hlink_meas k _ huv) (by linarith [hδ_pos k]) ?_
      have htri : eLpNorm (π (k + 1) g - π k g) 2 P ≤
          eLpNorm (g - π k g) 2 P + eLpNorm (g - π (k + 1) g) 2 P := by
        rw [show π (k + 1) g - π k g = -(g - π (k + 1) g) + (g - π k g) by ext z; simp, add_comm]
        exact (eLpNorm_add_le one_le_two).trans_eq (by rw [eLpNorm_neg])
      refine (htri.trans (add_le_add (hπ_L2 k g hg) (hπ_L2 (k + 1) g hg))).trans ?_
      rw [← ENNReal.ofReal_add (by linarith [hδ_pos k]) (by linarith [hδ_pos (k + 1)])]
      exact ENNReal.ofReal_le_ofReal (by linarith [hδ_anti (Nat.le_succ k)])
  have hlink_int : ∀ k, Integrable (fun ω ↦ (J k).sup' (hF_ne.image _)
      (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|)) μ := fun k ↦
    integrable_sup'_abs_empiricalProcessOfFintype P hm (hF_ne.image _) (hlink_meas k)
      (by linarith [hη_pos k]) (hlink_bdd k)
  have hres_meas : ∀ g ∈ F, AEStronglyMeasurable (g - π (K + 1) g) P := fun g hg ↦
    (hmeas g (hFG hg)).sub (hmeas _ (hFG (hπF (K + 1) g hg)))
  have hres_bdd : ∀ g ∈ F, ∀ᵐ x ∂P, |(g - π (K + 1) g) x| ≤ 6 * η (K + 1) := fun g hg ↦
    ae_abs_le_of_eLpNorm_top_le (hres_meas g hg) (by linarith [hη_pos (K + 1)])
      (hπ_Linf (K + 1) g hg)
  have hres_int : Integrable (fun ω ↦ F.sup' hF_ne
      (fun g ↦ |empiricalProcessOfFintype P ω (g - π (K + 1) g)|)) μ :=
    integrable_sup'_abs_empiricalProcessOfFintype P hm hF_ne hres_meas
      (by linarith [hη_pos (K + 1)]) hres_bdd
  have hres_le : ∫ ω, F.sup' hF_ne
      (fun g ↦ |empiricalProcessOfFintype P ω (g - π (K + 1) g)|) ∂μ ≤
      12 * √(m : ℝ) * η (K + 1) := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ g ∈ (F : Set (S → ℝ)), ∀ i : Fin m,
        |(g - π (K + 1) g) (ω i)| ≤ 6 * η (K + 1) := by
      rw [ae_ball_iff (Finset.countable_toSet F)]; intro g hg; rw [ae_all_iff]; intro i
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ P) i
      have h := hres_bdd g hg
      rw [← hmp.map_eq] at h
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
    refine (integral_mono_ae hres_int (integrable_const (12 * √(m : ℝ) * η (K + 1)))
      (hae_all.mono fun ω hω ↦ ?_)).trans_eq (by simp)
    refine Finset.sup'_le hF_ne _ fun g hg ↦ ?_
    rw [empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hemp : |empiricalExpectation ω (g - π (K + 1) g)| ≤ 6 * η (K + 1) := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hm_pos.le)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hω g hg i) (inv_nonneg.mpr hm_pos.le))).trans_eq
        (by simp [hm_pos.ne'])
    have hint_g : Integrable (g - π (K + 1) g) P :=
      (hF_int g hg).sub (hF_int _ (hπF (K + 1) g hg))
    have hint_bd : |∫ x, (g - π (K + 1) g) x ∂P| ≤ 6 * η (K + 1) :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        ((integral_mono_ae hint_g.abs (integrable_const (6 * η (K + 1)))
          ((hres_bdd g hg).mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)).trans_eq (by simp))
    have hsub_bd : |empiricalExpectation ω (g - π (K + 1) g) - ∫ x, (g - π (K + 1) g) x ∂P| ≤
        12 * η (K + 1) := by
      linarith [abs_sub (empiricalExpectation ω (g - π (K + 1) g))
        (∫ x, (g - π (K + 1) g) x ∂P)]
    exact (mul_le_mul_of_nonneg_left hsub_bd (Real.sqrt_nonneg (m : ℝ))).trans_eq (by ring)
  have hlink_le : ∀ k, ∫ ω, (J k).sup' (hF_ne.image _)
      (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|) ∂μ ≤
      72 * (δ k * √(dyadicBudget k)) + (192 / √(m : ℝ)) * (η k * dyadicBudget k) := fun k ↦ by
    have hbern := max_abs_empiricalProcess_expectation_le_bernstein P hm (hF_ne.image _)
      (hlink_meas k) (by linarith [hδ_pos k]) (by linarith [hη_pos k]) (hlink_var k) (hlink_bdd k)
    have hsub : J k ⊆ F.image (π k) ×ˢ F.image (π (k + 1)) := fun _ huv ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp huv
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg, Finset.mem_image_of_mem _ hg⟩
    have hJ_card : ((J k).card : ℝ) ≤ Real.exp (6 * dyadicBudget k) := by
      have hnat : (J k).card ≤ (F.image (π k)).card * (F.image (π (k + 1))).card := by
        rw [← Finset.card_product]; exact Finset.card_le_card hsub
      have h2Bk : dyadicBudget (k + 1) = 2 * dyadicBudget k := by
        dsimp [dyadicBudget]; rw [pow_succ']; ring
      calc ((J k).card : ℝ)
          ≤ ((F.image (π k)).card : ℝ) * ((F.image (π (k + 1))).card : ℝ) := by exact_mod_cast hnat
        _ ≤ Real.exp (2 * dyadicBudget k) * Real.exp (2 * dyadicBudget (k + 1)) :=
            mul_le_mul (hπ_card k) (hπ_card (k + 1)) (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (6 * dyadicBudget k) := by rw [← Real.exp_add, h2Bk]; ring_nf
    have hlogJ : Real.log (1 + ((J k).card : ℝ)) ≤ 8 * dyadicBudget k := by
      refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
      have h2 : (2 : ℝ) ≤ Real.exp (2 * dyadicBudget k) := by
        have hle0 : dyadicBudget 0 ≤ dyadicBudget k := hB_mono (Nat.zero_le k)
        calc (2 : ℝ) = Real.exp (2 * dyadicBudget 0) := by
              dsimp [dyadicBudget]; rw [pow_zero, one_mul, mul_div_cancel₀ _ two_ne_zero,
                Real.exp_log zero_lt_two]
          _ ≤ Real.exp (2 * dyadicBudget k) := Real.exp_le_exp.mpr (by linarith)
      have hone_exp : (1 : ℝ) ≤ Real.exp (6 * dyadicBudget k) :=
        Real.one_le_exp (by linarith [dyadicBudget_pos k])
      calc 1 + ((J k).card : ℝ) ≤ 2 * Real.exp (6 * dyadicBudget k) := by linarith
        _ ≤ Real.exp (2 * dyadicBudget k) * Real.exp (6 * dyadicBudget k) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = Real.exp (8 * dyadicBudget k) := by rw [← Real.exp_add]; ring_nf
    have hsqrt_logJ : √(Real.log (1 + ((J k).card : ℝ))) ≤ 3 * √(dyadicBudget k) :=
      (Real.sqrt_le_sqrt (hlogJ.trans (by linarith [dyadicBudget_pos k] :
        8 * dyadicBudget k ≤ 9 * dyadicBudget k))).trans_eq
        (by rw [show 9 * dyadicBudget k = (3 : ℝ) ^ 2 * dyadicBudget k by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    have hsqrt_m_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    refine hbern.trans ?_
    have ht2 : (12 * η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ)) ≤
        (96 / √(m : ℝ)) * (η k * dyadicBudget k) := by
      have hpos : 0 ≤ η k / √(m : ℝ) := div_nonneg (hη_pos k).le hsqrt_m_pos.le
      calc (12 * η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ))
          = 12 * (η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ)) := by ring
        _ ≤ 12 * (η k / √(m : ℝ)) * (8 * dyadicBudget k) :=
            mul_le_mul_of_nonneg_left hlogJ (by positivity)
        _ = (96 / √(m : ℝ)) * (η k * dyadicBudget k) := by ring
    have hJ_eq : Finset.image (fun g ↦ (π k g, π (k + 1) g)) F = J k := rfl
    rw [hJ_eq]
    have h1 : 24 * δ k * √(Real.log (1 + ((J k).card : ℝ))) ≤
        72 * (δ k * √(dyadicBudget k)) := by
      have := mul_le_mul_of_nonneg_left hsqrt_logJ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (hδ_pos k).le)
      linarith
    have h2 : 2 * (12 * δ k * √(Real.log (1 + ((J k).card : ℝ))) +
        (12 * η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ))) =
        24 * δ k * √(Real.log (1 + ((J k).card : ℝ))) +
          2 * ((12 * η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ))) := by ring
    have h3 : 2 * ((12 * η k / √(m : ℝ)) * Real.log (1 + ((J k).card : ℝ))) ≤
        (192 / √(m : ℝ)) * (η k * dyadicBudget k) :=
      (mul_le_mul_of_nonneg_left ht2 (by norm_num)).trans_eq (by ring)
    rw [h2]
    exact add_le_add h1 h3
  have hsup_int : Integrable (fun ω ↦ √(m : ℝ) * empiricalSupDiscrepancy P (F : Set (S → ℝ)) ω)
      μ := by
    simp_rw [mul_sqrt_supDiscrepancy_finset_eq P hF_ne]
    exact integrable_sup'_abs_empiricalProcessOfFintype P hm hF_ne (fun g hg ↦ hmeas g (hFG hg))
      hM.le (fun g hg ↦ ae_abs_le_of_eLpNorm_top_le (hmeas g (hFG hg)) hM.le (hLinf g (hFG hg)))
  have hint_total := integral_mono hsup_int
    ((integrable_finset_sum_fun (Finset.range (K + 1)) fun k _ ↦ hlink_int k).add hres_int) htel
  dsimp only [Pi.add_apply] at hint_total
  rw [integral_const_mul, integral_add (integrable_finset_sum_fun _ fun k _ ↦ hlink_int k) hres_int,
    integral_finset_sum_fun _ fun k _ ↦ hlink_int k] at hint_total
  have hanti_sqrt : AntitoneOn (fun x ↦ √(H₂ x)) (Ioi 0) :=
    fun _ hx _ hy hxy ↦ Real.sqrt_le_sqrt (hanti₂ hx hy hxy)
  have hsum_sqrt : ∑ k ∈ Finset.range (K + 1), δ k * √(dyadicBudget k) ≤
      8 * ∫ δ' in Ioc (δ K / 2) ς, √(H₂ δ') :=
    (abel_integral_bound hanti_sqrt (fun _ _ ↦ Real.sqrt_nonneg _) (C := 4)
      (by positivity) hδ_pos (entInv_le_self H₂ hς _) hδ_anti geom_sqrt_dyadicBudget_sum_le
      (fun k x hx ↦ Real.sqrt_le_sqrt (gt_of_lt_entInv hς hx.1 hx.2).le) K).trans_eq (by ring)
  have hsum_lin : ∑ k ∈ Finset.range (K + 1), η k * dyadicBudget k ≤
      4 * ∫ δ' in Ioc (η K / 2) M, H_top δ' :=
    (abel_integral_bound hanti_top
      (fun x hx ↦ entropy_nonneg_of_zero_mem h0G hcov_top hx) (C := 2) (by positivity)
      hη_pos (entInv_le_self H_top hM _) hη_anti geom_dyadicBudget_sum_le
      (fun k x hx ↦ (gt_of_lt_entInv hM hx.1 hx.2).le) K).trans_eq (by ring)
  have hsum_links : ∑ k ∈ Finset.range (K + 1), ∫ ω, (J k).sup' (hF_ne.image _)
      (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|) ∂μ ≤
      576 * (∫ δ' in Ioc (δ K / 2) ς, √(H₂ δ')) +
        (768 / √(m : ℝ)) * ∫ δ' in Ioc (η K / 2) M, H_top δ' := by
    calc ∑ k ∈ Finset.range (K + 1), ∫ ω, (J k).sup' (hF_ne.image _)
            (fun uv ↦ |empiricalProcessOfFintype P ω (uv.2 - uv.1)|) ∂μ
        ≤ ∑ k ∈ Finset.range (K + 1),
            (72 * (δ k * √(dyadicBudget k)) + (192 / √(m : ℝ)) * (η k * dyadicBudget k)) :=
          Finset.sum_le_sum fun k _ ↦ hlink_le k
      _ = 72 * (∑ k ∈ Finset.range (K + 1), δ k * √(dyadicBudget k)) +
            (192 / √(m : ℝ)) * (∑ k ∈ Finset.range (K + 1), η k * dyadicBudget k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 72 * (8 * ∫ δ' in Ioc (δ K / 2) ς, √(H₂ δ')) +
            (192 / √(m : ℝ)) * (4 * ∫ δ' in Ioc (η K / 2) M, H_top δ') :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_sqrt (by positivity))
            (mul_le_mul_of_nonneg_left hsum_lin (div_nonneg (by positivity) (Real.sqrt_nonneg _)))
      _ = 576 * (∫ δ' in Ioc (δ K / 2) ς, √(H₂ δ')) +
            (768 / √(m : ℝ)) * ∫ δ' in Ioc (η K / 2) M, H_top δ' := by ring
  linarith

private lemma countable_dense_reduction {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {𝒢 : Set (S → ℝ)}
    (hne : 𝒢.Nonempty) (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P) {M : ℝ} (hM : 0 ≤ M)
    (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M) :
    ∃ e : ℕ → S → ℝ, (∀ n, e n ∈ 𝒢) ∧ ((0 : S → ℝ) ∈ 𝒢 → e 0 = 0) ∧
      Integrable (empiricalSupDiscrepancy P 𝒢) (Measure.pi fun _ : Fin m ↦ P) ∧
      (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 2 * M) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, empiricalSupDiscrepancy P (e '' (Iio (N + 1) : Set ℕ)) ω
          ∂Measure.pi (fun _ : Fin m ↦ P))
        atTop (𝓝 (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P))) := by
  classical
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  obtain ⟨𝒟, h𝒟_sub, h𝒟_cnt, h𝒟_lim⟩ := hsep
  have h𝒟_ne : 𝒟.Nonempty := by
    obtain ⟨f, hf⟩ := hne; obtain ⟨u, hu, _⟩ := h𝒟_lim f hf; exact ⟨u 0, hu 0⟩
  obtain ⟨e', rfl⟩ := Set.Countable.exists_eq_range h𝒟_cnt h𝒟_ne
  let e : ℕ → S → ℝ := fun n ↦ match n with
    | 0 => if (0 : S → ℝ) ∈ 𝒢 then 0 else e' 0
    | k + 1 => e' k
  have he_mem : ∀ n, e n ∈ 𝒢 := fun n ↦ by
    cases n with
    | zero => dsimp [e]; split_ifs with h0; exacts [h0, h𝒟_sub (mem_range_self 0)]
    | succ k => exact h𝒟_sub (mem_range_self k)
  have he_zero : (0 : S → ℝ) ∈ 𝒢 → e 0 = 0 := fun h0 ↦ by simp [e, h0]
  have hsub_range : Set.range e' ⊆ Set.range e := by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
  let e_mk : ℕ → S → ℝ := fun n ↦ truncRep (hmeas (e n) (he_mem n)) M
  have hae_P : ∀ᵐ x ∂P, ∀ n : ℕ, e_mk n x = e n x ∧ |e n x| ≤ M := by
    rw [ae_all_iff]; intro n
    exact (truncRep_ae_eq (hmeas (e n) (he_mem n))
      (ae_abs_le_of_eLpNorm_top_le (hmeas (e n) (he_mem n)) hM (hLinf (e n) (he_mem n)))).and
      (ae_abs_le_of_eLpNorm_top_le (hmeas (e n) (he_mem n)) hM (hLinf (e n) (he_mem n)))
  have hpt_bdd : ∀ x, (∀ n, e_mk n x = e n x ∧ |e n x| ≤ M) → ∀ f ∈ 𝒢, |f x| ≤ M := by
    intro x hx f hf; obtain ⟨u, hu, hlim⟩ := h𝒟_lim f hf
    exact le_of_tendsto (hlim x).abs (Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨n, hn⟩ := hsub_range (hu k); rw [← hn]; exact (hx n).2)
  have hint_abs : ∀ f ∈ 𝒢, |∫ x, f x ∂P| ≤ M := fun f hf ↦ by
    have hbf := ae_abs_le_of_eLpNorm_top_le (hmeas f hf) hM (hLinf f hf)
    have hintf : Integrable f P := Integrable.of_bound (hmeas f hf) M
      (hbf.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm f)).trans
      ((integral_mono_ae hintf.abs (integrable_const M)
        (hbf.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx)).trans_eq (by simp))
  have hae_μ : ∀ᵐ ω ∂μ, ∀ i : Fin m, ∀ n : ℕ, e_mk n (ω i) = e n (ω i) ∧ |e n (ω i)| ≤ M := by
    rw [ae_all_iff]; intro i
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ P) i
    let P_prop : S → Prop := fun x ↦ ∀ n : ℕ, e_mk n x = e n x ∧ |e n x| ≤ M
    have h : ∀ᵐ x ∂P, P_prop x := hae_P
    rw [← hmp.map_eq] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdev_bd : ∀ ω, (∀ i : Fin m, ∀ n, e_mk n (ω i) = e n (ω i) ∧ |e n (ω i)| ≤ M) →
      ∀ f ∈ 𝒢, |empiricalExpectation ω f - ∫ x, f x ∂P| ≤ 2 * M := fun ω hω f hf ↦ by
    have hemp : |empiricalExpectation ω f| ≤ M := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hm_pos.le)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hpt_bdd (ω i) (hω i) f hf)
        (inv_nonneg.mpr hm_pos.le))).trans_eq (by simp [hm_pos.ne'])
    linarith [abs_sub (empiricalExpectation ω f) (∫ x, f x ∂P), hint_abs f hf]
  have hmk_q : ∀ (n : ℕ) (ω : Fin m → S),
      |empiricalExpectation ω (e_mk n) - ∫ x, e_mk n x ∂P| ≤ 2 * M := fun n ω ↦ by
    have hemp : |empiricalExpectation ω (e_mk n)| ≤ M := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hm_pos.le)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ abs_truncRep_le _ hM (ω i))
        (inv_nonneg.mpr hm_pos.le))).trans_eq (by simp [hm_pos.ne'])
    have hint_n : |∫ x, e_mk n x ∂P| ≤ M := by
      rw [integral_congr_ae (truncRep_ae_eq (hmeas (e n) (he_mem n))
        (ae_abs_le_of_eLpNorm_top_le (hmeas (e n) (he_mem n)) hM (hLinf (e n) (he_mem n))))]
      exact hint_abs (e n) (he_mem n)
    linarith [abs_sub (empiricalExpectation ω (e_mk n)) (∫ x, e_mk n x ∂P)]
  have hmk_bd : ∀ ω : Fin m → S, empiricalSupDiscrepancy P (Set.range e_mk) ω ≤ 2 * M := fun ω ↦ by
    rw [empiricalSupDiscrepancy_def P (Set.range e_mk) ω]
    exact csSup_le ((range_nonempty e_mk).image _)
      (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hmk_q n ω)
  have hae_eq_range : ∀ ω, (∀ i : Fin m, ∀ n, e_mk n (ω i) = e n (ω i) ∧ |e n (ω i)| ≤ M) →
      empiricalSupDiscrepancy P 𝒢 ω = empiricalSupDiscrepancy P (Set.range e) ω ∧
      empiricalSupDiscrepancy P (Set.range e) ω = empiricalSupDiscrepancy P (Set.range e_mk) ω := by
    intro ω hω
    set q : (S → ℝ) → ℝ := fun f ↦ |empiricalExpectation ω f - ∫ x, f x ∂P|
    have hbddG : BddAbove (q '' 𝒢) := ⟨2 * M, by rintro _ ⟨f, hf, rfl⟩; exact hdev_bd ω hω f hf⟩
    refine ⟨?_, ?_⟩
    · rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
      refine le_antisymm (csSup_le (hne.image q) ?_)
        (csSup_le_csSup hbddG ((range_nonempty e).image q)
          (image_mono (by rintro _ ⟨n, rfl⟩; exact he_mem n)))
      rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := h𝒟_lim f hf
      have hlim_int : Tendsto (fun k ↦ ∫ x, u k x ∂P) atTop (𝓝 (∫ x, f x ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ M)
          (fun k ↦ hmeas (u k) (h𝒟_sub (hu k))) (integrable_const M)
          (fun k ↦ (ae_abs_le_of_eLpNorm_top_le (hmeas (u k) (h𝒟_sub (hu k))) hM
            (hLinf (u k) (h𝒟_sub (hu k)))).mono
            fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx) (Filter.Eventually.of_forall hlim)
      have hlim_emp : Tendsto (fun k ↦ empiricalExpectation ω (u k)) atTop
          (𝓝 (empiricalExpectation ω f)) := by
        simp_rw [empiricalExpectation_def]
        exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (ω i))
      exact le_of_tendsto (hlim_emp.sub hlim_int).abs (Filter.Eventually.of_forall fun k ↦
        le_csSup (hbddG.mono (image_mono (by rintro _ ⟨n, rfl⟩; exact he_mem n)))
          (mem_image_of_mem q (hsub_range (hu k))))
    · rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
      congr 1; ext y; simp only [mem_image, mem_range, exists_exists_eq_and]
      refine exists_congr fun n ↦ ?_
      have heq_int : ∫ x, e n x ∂P = ∫ x, e_mk n x ∂P :=
        (integral_congr_ae (truncRep_ae_eq (hmeas (e n) (he_mem n))
          (ae_abs_le_of_eLpNorm_top_le (hmeas (e n) (he_mem n)) hM
            (hLinf (e n) (he_mem n))))).symm
      have heq_emp : empiricalExpectation ω (e n) = empiricalExpectation ω (e_mk n) := by
        simp_rw [empiricalExpectation_def]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ ((hω i n).1).symm
      rw [heq_emp, heq_int]
  have hmeas_mk : Measurable (empiricalSupDiscrepancy P (Set.range e_mk) : (Fin m → S) → ℝ) :=
    measurable_empiricalSupDiscrepancy P (Set.countable_range e_mk)
      (by rintro _ ⟨n, rfl⟩; exact measurable_truncRep _ M)
  have hae_eq_mk : empiricalSupDiscrepancy P 𝒢 =ᵐ[μ]
      empiricalSupDiscrepancy P (Set.range e_mk) :=
    hae_μ.mono fun ω hω ↦ (hae_eq_range ω hω).1.trans (hae_eq_range ω hω).2
  have hint_mk : Integrable (empiricalSupDiscrepancy P (Set.range e_mk)) μ :=
    Integrable.of_bound hmeas_mk.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ ω)).trans_le (hmk_bd ω))
  have hintG : Integrable (empiricalSupDiscrepancy P 𝒢) μ := hint_mk.congr hae_eq_mk.symm
  have hintG_le : ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂μ ≤ 2 * M := by
    rw [integral_congr_ae hae_eq_mk]
    exact (integral_mono hint_mk (integrable_const (2 * M)) hmk_bd).trans_eq (by simp)
  let FN : ℕ → Finset (S → ℝ) := fun N ↦ (Finset.range (N + 1)).image e
  let FN_mk : ℕ → Finset (S → ℝ) := fun N ↦ (Finset.range (N + 1)).image e_mk
  have hFN_mk_ne : ∀ N, (FN_mk N).Nonempty := fun N ↦
    ⟨e_mk 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N))⟩
  have hFN_mk_bd : ∀ (N : ℕ) (ω : Fin m → S),
      empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) ω ≤ 2 * M :=
    fun N ω ↦ by
      rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hFN_mk_ne N) ω]
      refine Finset.sup'_le _ _ fun f hf ↦ ?_
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hf; exact hmk_q n ω
  have hae_FN : ∀ N, empiricalSupDiscrepancy P (FN N : Set (S → ℝ)) =ᵐ[μ]
      empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) := by
    intro N; filter_upwards [hae_μ] with ω hω
    rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
    congr 1; ext y; simp only [FN, FN_mk, Finset.coe_image, Finset.coe_range, image_image,
      mem_image, mem_Iio]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    have heq_int : ∫ x, e n x ∂P = ∫ x, e_mk n x ∂P :=
      (integral_congr_ae (truncRep_ae_eq (hmeas (e n) (he_mem n))
        (ae_abs_le_of_eLpNorm_top_le (hmeas (e n) (he_mem n)) hM
          (hLinf (e n) (he_mem n))))).symm
    have heq_emp : empiricalExpectation ω (e n) = empiricalExpectation ω (e_mk n) := by
      simp_rw [empiricalExpectation_def]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ ((hω i n).1).symm
    rw [heq_emp, heq_int]
  have htend_mk : Tendsto (fun N ↦ ∫ ω, empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) ω ∂μ)
      atTop (𝓝 (∫ ω, empiricalSupDiscrepancy P (Set.range e_mk) ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      (fun N ↦ (measurable_empiricalSupDiscrepancy P (Finset.countable_toSet _)
        (by intro f hf; obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hf
            exact measurable_truncRep _ M)).aestronglyMeasurable)
      (integrable_const (2 * M))
      (fun N ↦ Filter.Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ ω)).trans_le (hFN_mk_bd N ω))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmono : Monotone (fun N ↦ empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) ω) := by
      intro i j hij
      dsimp only
      rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hFN_mk_ne i) ω,
        empiricalSupDiscrepancy_coe_finset_eq_sup' P (hFN_mk_ne j) ω]
      exact Finset.sup'_mono _ (Finset.image_subset_image
        (Finset.range_mono (Nat.add_le_add_right hij 1))) (hFN_mk_ne i)
    have hbdd_seq : BddAbove (Set.range fun N ↦
        empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) ω) :=
      ⟨2 * M, by rintro _ ⟨N, rfl⟩; exact hFN_mk_bd N ω⟩
    have heq_sup : (⨆ N, empiricalSupDiscrepancy P (FN_mk N : Set (S → ℝ)) ω) =
        empiricalSupDiscrepancy P (Set.range e_mk) ω := by
      have hbdd_rng : BddAbove ((fun f ↦ |empiricalExpectation ω f - ∫ x, f x ∂P|) ''
          Set.range e_mk) := ⟨2 * M, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hmk_q n ω⟩
      refine le_antisymm (ciSup_le fun N ↦ ?_) ?_
      · rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hFN_mk_ne N) ω,
          empiricalSupDiscrepancy_def]
        refine Finset.sup'_le _ _ fun f hf ↦ ?_
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hf
        exact le_csSup hbdd_rng (mem_image_of_mem _ (mem_range_self n))
      · rw [empiricalSupDiscrepancy_def]
        refine csSup_le ((range_nonempty e_mk).image _) ?_
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        refine (?_ : _ ≤ empiricalSupDiscrepancy P (FN_mk n : Set (S → ℝ)) ω).trans
          (le_ciSup hbdd_seq n)
        rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hFN_mk_ne n) ω]
        exact Finset.le_sup' (fun f ↦ |empiricalExpectation ω f - ∫ x, f x ∂P|)
          (Finset.mem_image_of_mem e_mk (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact heq_sup ▸ tendsto_atTop_ciSup hmono hbdd_seq
  refine ⟨e, he_mem, he_zero, hintG, hintG_le, ?_⟩
  have hFN_eq : ∀ N, (FN N : Set (S → ℝ)) = e '' (Iio (N + 1) : Set ℕ) := fun N ↦ by simp [FN]
  simp_rw [← hFN_eq]
  rw [integral_congr_ae hae_eq_mk]
  exact htend_mk.congr fun N ↦ (integral_congr_ae (hae_FN N)).symm

/-- Integrability of `empiricalSupDiscrepancy P 𝒢` over `Measure.pi (fun _ : Fin m ↦ P)` for a
countable-pointwise-dense class `𝒢` uniformly bounded in $L^\infty(P)$. -/
theorem integrable_empiricalSupDiscrepancy_of_eLpNorm_top_le {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {𝒢 : Set (S → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P)
    {M : ℝ} (hM : 0 ≤ M) (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M) :
    Integrable (empiricalSupDiscrepancy P 𝒢) (Measure.pi fun _ : Fin m ↦ P) := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · have h0 : empiricalSupDiscrepancy P (∅ : Set (S → ℝ)) = (0 : (Fin m → S) → ℝ) := by
      ext ω; rw [empiricalSupDiscrepancy_def P ∅ ω]; simp
    rw [h0]; exact integrable_zero (Fin m → S) ℝ (Measure.pi fun _ : Fin m ↦ P)
  · exact (countable_dense_reduction P hm hne hsep hmeas hM hLinf).choose_spec.2.2.1

/-- **Truncated Two-Metric Bernstein Chaining Theorem**: for a countable-pointwise-dense class
`𝒢` containing `0` with `eLpNorm g 2 P ≤ ENNReal.ofReal ς` and `eLpNorm g ⊤ P ≤ ENNReal.ofReal M`,
adaptive dyadic-entropy chaining down to an $L^\infty(P)$ truncation threshold `ε ∈ (0, M)` with
halving factor `κ_top > 0` (`H_top (κ_top * ε) ≤ H_top ε / 2`) and matched $L^2(P)$ threshold
`ε₂ ∈ [0, ς)` (`0 < ε₂ → H_top ε ≤ H₂ ε₂`) bounds the normalized expected empirical supremum. -/
theorem twoMetric_bernstein_chaining_truncated_le {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {𝒢 : Set (S → ℝ)}
    (h0 : (0 : S → ℝ) ∈ 𝒢) (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P) {ς M : ℝ} (hς : 0 < ς) (hM : 0 < M)
    (hL2 : ∀ g ∈ 𝒢, eLpNorm g 2 P ≤ ENNReal.ofReal ς)
    (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M)
    {H₂ H_top : ℝ → ℝ} (hanti₂ : AntitoneOn H₂ (Ioi 0)) (hanti_top : AntitoneOn H_top (Ioi 0))
    (htend₂ : Tendsto H₂ (nhdsWithin 0 (Ioi 0)) atTop)
    (htend_top : Tendsto H_top (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov₂ : ∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H₂ δ)))
    (hcov_top : ∀ δ > 0, (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H_top δ)))
    {ε κ_top ε₂ : ℝ} (hε : ε ∈ Ioo 0 M) (hκ : 0 < κ_top)
    (hhalve : H_top (κ_top * ε) ≤ H_top ε / 2) (hε₂ : ε₂ ∈ Ico 0 ς)
    (hmatch : 0 < ε₂ → H_top ε ≤ H₂ ε₂)
    (hint₂ : IntegrableOn (fun δ ↦ √(H₂ δ)) (Ioc (ε₂ / 2) ς)) :
    √(m : ℝ) * ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P) ≤
      bernsteinChainingConst *
        (√(m : ℝ) * (κ_top + M) * ε + (∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ)) +
          (1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) := by
  classical
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  have hint_I₂_nn : 0 ≤ ∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  have hint_Itop_nn : 0 ≤ ∫ δ in Ioc (ε / 2) M, H_top δ :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      entropy_nonneg_of_zero_mem h0 hcov_top ((half_pos hε.1).trans hx.1)
  have hsqrt_m_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  rcases lt_or_ge (H_top ε) (Real.log 2) with hsmall | hlarge
  · have hκε_pos : 0 < κ_top * ε := mul_pos hκ hε.1
    have hHlt : H_top (κ_top * ε) < Real.log 2 :=
      hhalve.trans_lt (by linarith [Real.log_pos one_lt_two])
    have hLinf' : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal (2 * (κ_top * ε)) := fun g hg ↦
      diameter_le_two_mul_of_entropy_lt_log_two le_top h0 hκε_pos
        (hcov_top (κ_top * ε) hκε_pos) hHlt hg
    have hbd' :=
      (countable_dense_reduction P hm ⟨0, h0⟩ hsep hmeas (by positivity) hLinf').choose_spec.2.2.2.1
    have h1 : √(m : ℝ) * ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂μ ≤ 4 * √(m : ℝ) * κ_top * ε := by
      calc √(m : ℝ) * ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂μ
          ≤ √(m : ℝ) * (2 * (2 * (κ_top * ε))) :=
            mul_le_mul_of_nonneg_left hbd' hsqrt_m_pos.le
        _ = 4 * √(m : ℝ) * κ_top * ε := by ring
    have h2 : 0 ≤ (1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ :=
      mul_nonneg (by positivity) hint_Itop_nn
    rw [bernsteinChainingConst_def]
    have hε_pos : 0 < ε := hε.1
    have h3 : 0 ≤ √(m : ℝ) * κ_top * ε := by positivity
    have h4 : 0 ≤ √(m : ℝ) * M * ε := by positivity
    linarith [show 768 * (√(m : ℝ) * (κ_top + M) * ε + (∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ)) +
        (1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) =
      768 * (√(m : ℝ) * κ_top * ε) + 768 * (√(m : ℝ) * M * ε) +
        768 * (∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ)) +
        768 * ((1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) by ring]
  · obtain ⟨e, he_mem, he_zero, _, _, htend_N⟩ :=
      countable_dense_reduction P hm ⟨0, h0⟩ hsep hmeas hM.le hLinf
    have hex_k : ∃ k : ℕ, H_top ε / 2 < dyadicBudget k := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((H_top ε / 2) / (Real.log 2 / 2))
      refine ⟨k, ?_⟩
      have hlog2 : (0 : ℝ) < Real.log 2 / 2 := div_pos (Real.log_pos one_lt_two) zero_lt_two
      have hpow : (k : ℝ) < (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self
      exact (div_lt_iff₀ hlog2).mp (hk.trans hpow)
    set m₀ : ℕ := Nat.find hex_k
    have hm₀_spec : H_top ε / 2 < dyadicBudget m₀ := Nat.find_spec hex_k
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0_eq; rw [h0_eq] at hm₀_spec
      dsimp [dyadicBudget] at hm₀_spec; linarith
    set K : ℕ := m₀ - 1
    have hK1 : K + 1 = m₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm₀_ne)
    have hBK_le : dyadicBudget K ≤ H_top ε / 2 :=
      le_of_not_gt (Nat.find_min hex_k (by omega : K < m₀))
    have hBK1_gt : H_top ε / 2 < dyadicBudget (K + 1) := hK1.symm ▸ hm₀_spec
    have hηK1_le : entInv H_top M (dyadicBudget (K + 1)) ≤ κ_top * ε := by
      rcases le_or_gt (κ_top * ε) M with hleM | hgtM
      · exact csInf_le (entInv_bddBelow H_top hM _)
          (Or.inr ⟨mul_pos hκ hε.1, hleM, hhalve.trans hBK1_gt.le⟩)
      · exact (entInv_le_self H_top hM _).trans hgtM.le
    have hε_le_ηK : ε ≤ entInv H_top M (dyadicBudget K) := by
      refine le_csInf ⟨M, Or.inl rfl⟩ fun x hx ↦ ?_
      rcases hx with rfl | ⟨hx0, _, hHx⟩
      · exact hε.2.le
      · by_contra hlt; push Not at hlt
        have hH_ge : H_top ε ≤ H_top x := hanti_top hx0 hε.1 hlt.le
        linarith [Real.log_pos one_lt_two]
    have hε₂_le_δK : ε₂ ≤ entInv H₂ ς (dyadicBudget K) := by
      rcases hε₂.1.eq_or_lt with rfl | hε₂_pos
      · exact (entInv_pos htend₂ hς _).le
      · refine le_csInf ⟨ς, Or.inl rfl⟩ fun x hx ↦ ?_
        rcases hx with rfl | ⟨hx0, _, hHx⟩
        · exact hε₂.2.le
        · by_contra hlt; push Not at hlt
          have hH_ge : H₂ ε₂ ≤ H₂ x := hanti₂ hx0 hε₂_pos hlt.le
          linarith [hmatch hε₂_pos, Real.log_pos one_lt_two]
    have hint_I₂ : ∫ δ in Ioc (entInv H₂ ς (dyadicBudget K) / 2) ς, √(H₂ δ) ≤
        ∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ) :=
      setIntegral_mono_set hint₂ (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_left (by linarith)))
    have hint_Itop : ∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ ≤
        ∫ δ in Ioc (ε / 2) M, H_top δ :=
      setIntegral_mono_set (integrableOn_Ioc_of_antitoneOn hanti_top (half_pos hε.1))
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          entropy_nonneg_of_zero_mem h0 hcov_top ((half_pos hε.1).trans hx.1))
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_left (by linarith)))
    have htend_N' : Tendsto (fun N : ℕ ↦
        ∫ ω, empiricalSupDiscrepancy P (((Finset.range (N + 1)).image e : Finset (S → ℝ)) :
          Set (S → ℝ)) ω ∂Measure.pi (fun _ : Fin m ↦ P))
        atTop (𝓝 (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P))) := by
      simpa [Finset.coe_image, Finset.coe_range] using htend_N
    refine le_of_tendsto (htend_N'.const_mul √(m : ℝ)) (Filter.Eventually.of_forall fun N ↦ ?_)
    let FN : Finset (S → ℝ) := (Finset.range (N + 1)).image e
    have h0FN : (0 : S → ℝ) ∈ FN := by
      rw [← he_zero h0]
      exact Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have hFNG : (FN : Set (S → ℝ)) ⊆ 𝒢 := by
      intro f hf; obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf); exact he_mem n
    have hfin := finset_bernstein_chaining_depth_le P hm h0 hmeas h0FN hFNG hς hM hL2 hLinf
      hanti₂ hanti_top htend₂ htend_top hcov₂ hcov_top K
    rw [bernsteinChainingConst_def]
    have hdiv_le : (768 / √(m : ℝ)) *
        (∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) ≤
        768 * ((1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) := by
      rw [show (768 / √(m : ℝ)) *
          (∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) =
          768 * ((1 / √(m : ℝ)) *
            ∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_Itop (by positivity)) (by positivity)
    have h12 : 12 * √(m : ℝ) * entInv H_top M (dyadicBudget (K + 1)) ≤
        12 * √(m : ℝ) * (κ_top * ε) :=
      mul_le_mul_of_nonneg_left hηK1_le (by positivity)
    have hε_pos : 0 < ε := hε.1
    have h3 : 0 ≤ √(m : ℝ) * κ_top * ε := by positivity
    have h4 : 0 ≤ √(m : ℝ) * M * ε := by positivity
    linarith [show 768 * (√(m : ℝ) * (κ_top + M) * ε + (∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ)) +
        (1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) =
      768 * (√(m : ℝ) * κ_top * ε) + 768 * (√(m : ℝ) * M * ε) +
        768 * (∫ δ in Ioc (ε₂ / 2) ς, √(H₂ δ)) +
        768 * ((1 / √(m : ℝ)) * ∫ δ in Ioc (ε / 2) M, H_top δ) by ring]

/-- **Full Unweighted Two-Metric Bernstein Chaining Theorem** (van der Vaart & Wellner,
Theorem 2.14.21): for a countable-pointwise-dense class `𝒢` containing `0` with `L^2(P)` radius
`ς ≥ 0` and `L^\infty(P)` radius `M ≥ 0`, the normalized expected empirical supremum is bounded by
`bernsteinChainingConst` times the sum of the $L^2(P)$ Dudley square-root entropy integral and
`1 / √m` times the $L^\infty(P)$ linear entropy integral. -/
theorem twoMetric_bernstein_chaining_le {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {𝒢 : Set (S → ℝ)}
    (h0 : (0 : S → ℝ) ∈ 𝒢) (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P) {ς M : ℝ} (hς : 0 ≤ ς) (hM : 0 ≤ M)
    (hL2 : ∀ g ∈ 𝒢, eLpNorm g 2 P ≤ ENNReal.ofReal ς)
    (hLinf : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal M)
    {H₂ H_top : ℝ → ℝ} (hanti₂ : AntitoneOn H₂ (Ioi 0)) (hanti_top : AntitoneOn H_top (Ioi 0))
    (htend₂ : Tendsto H₂ (nhdsWithin 0 (Ioi 0)) atTop)
    (htend_top : Tendsto H_top (nhdsWithin 0 (Ioi 0)) atTop)
    (hcov₂ : ∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H₂ δ)))
    (hcov_top : ∀ δ > 0, (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H_top δ)))
    (hint₂ : IntegrableOn (fun δ ↦ √(H₂ δ)) (Ioc 0 ς))
    (hint_top : IntegrableOn H_top (Ioc 0 M)) :
    √(m : ℝ) * ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P) ≤
      bernsteinChainingConst *
        ((∫ δ in Ioc 0 ς, √(H₂ δ)) + (1 / √(m : ℝ)) * ∫ δ in Ioc 0 M, H_top δ) := by
  classical
  set μ : Measure (Fin m → S) := Measure.pi fun _ : Fin m ↦ P
  have hrhs_nn : 0 ≤ bernsteinChainingConst *
      ((∫ δ in Ioc 0 ς, √(H₂ δ)) + (1 / √(m : ℝ)) * ∫ δ in Ioc 0 M, H_top δ) :=
    mul_nonneg bernsteinChainingConst_pos.le (add_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc
        fun x hx ↦ entropy_nonneg_of_zero_mem h0 hcov_top hx.1)))
  rcases hς.eq_or_lt with rfl | hς_pos
  · have htop0 : ∀ g ∈ 𝒢, eLpNorm g ⊤ P ≤ ENNReal.ofReal 0 := fun g hg ↦ by
      have hg0 : g =ᵐ[P] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp
        (le_antisymm ((hL2 g hg).trans_eq ENNReal.ofReal_zero) bot_le)
      simp [eLpNorm_congr_ae hg0]
    have hbd := (countable_dense_reduction P hm ⟨0, h0⟩ hsep hmeas le_rfl htop0).choose_spec.2.2.2.1
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith)).trans hrhs_nn
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hbd := (countable_dense_reduction P hm ⟨0, h0⟩ hsep hmeas le_rfl hLinf).choose_spec.2.2.2.1
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith)).trans hrhs_nn
  obtain ⟨e, he_mem, he_zero, _, _, htend_N⟩ :=
    countable_dense_reduction P hm ⟨0, h0⟩ hsep hmeas hM hLinf
  have htend_N' : Tendsto (fun N : ℕ ↦
      ∫ ω, empiricalSupDiscrepancy P (((Finset.range (N + 1)).image e : Finset (S → ℝ)) :
        Set (S → ℝ)) ω ∂Measure.pi (fun _ : Fin m ↦ P))
      atTop (𝓝 (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin m ↦ P))) := by
    simpa [Finset.coe_image, Finset.coe_range] using htend_N
  refine le_of_tendsto (htend_N'.const_mul √(m : ℝ)) (Filter.Eventually.of_forall fun N ↦ ?_)
  let FN : Finset (S → ℝ) := (Finset.range (N + 1)).image e
  have h0FN : (0 : S → ℝ) ∈ FN := by
    rw [← he_zero h0]
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  have hFNG : (FN : Set (S → ℝ)) ⊆ 𝒢 := by
    intro f hf; obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf); exact he_mem n
  have htend_B : Tendsto (fun K : ℕ ↦ dyadicBudget (K + 1)) atTop atTop := by
    dsimp [dyadicBudget]
    exact ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (div_pos (Real.log_pos one_lt_two) zero_lt_two)
  have htend_res : Tendsto (fun K : ℕ ↦
      12 * √(m : ℝ) * entInv H_top M (dyadicBudget (K + 1)) +
        bernsteinChainingConst *
          ((∫ δ in Ioc 0 ς, √(H₂ δ)) + (1 / √(m : ℝ)) * ∫ δ in Ioc 0 M, H_top δ)) atTop
      (𝓝 (0 + bernsteinChainingConst *
        ((∫ δ in Ioc 0 ς, √(H₂ δ)) + (1 / √(m : ℝ)) * ∫ δ in Ioc 0 M, H_top δ))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    simpa using ((tendsto_entInv_atTop (H := H_top) hM_pos).comp htend_B).const_mul (12 * √(m : ℝ))
  rw [← zero_add (bernsteinChainingConst * _)]
  refine ge_of_tendsto htend_res (Filter.Eventually.of_forall fun K ↦ ?_)
  have hfin := finset_bernstein_chaining_depth_le P hm h0 hmeas h0FN hFNG hς_pos hM_pos hL2 hLinf
    hanti₂ hanti_top htend₂ htend_top hcov₂ hcov_top K
  have hint_I₂ : ∫ δ in Ioc (entInv H₂ ς (dyadicBudget K) / 2) ς, √(H₂ δ) ≤
      ∫ δ in Ioc 0 ς, √(H₂ δ) :=
    setIntegral_mono_set hint₂ (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (Filter.Eventually.of_forall
        (Ioc_subset_Ioc_left (half_pos (entInv_pos htend₂ hς_pos _)).le))
  have hint_Itop : ∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ ≤
      ∫ δ in Ioc 0 M, H_top δ :=
    setIntegral_mono_set hint_top
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        entropy_nonneg_of_zero_mem h0 hcov_top hx.1)
      (Filter.Eventually.of_forall
        (Ioc_subset_Ioc_left (half_pos (entInv_pos htend_top hM_pos _)).le))
  have hdiv_le : (768 / √(m : ℝ)) *
      (∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) ≤
      768 * ((1 / √(m : ℝ)) * ∫ δ in Ioc 0 M, H_top δ) := by
    rw [show (768 / √(m : ℝ)) *
        (∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) =
        768 * ((1 / √(m : ℝ)) *
          ∫ δ in Ioc (entInv H_top M (dyadicBudget K) / 2) M, H_top δ) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint_Itop (by positivity)) (by positivity)
  rw [bernsteinChainingConst_def]
  have hI₂_nn : 0 ≤ ∫ δ in Ioc 0 ς, √(H₂ δ) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  linarith

end TwoMetricChaining

/-! ### 2. Base-Case Rademacher Witness and Zero-Membership Sharpness Counterexample -/

section Witnesses

private lemma eLpNorm_id_rademacher_le_one (p : ℝ≥0∞) :
    eLpNorm (id : ℝ → ℝ) p TauCeti.Probability.rademacherMeasure ≤ ENNReal.ofReal 1 := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le (q := ⊤) le_top).trans ?_
  rw [eLpNorm_exponent_top measurable_id.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id] with x hx
  rcases hx with rfl | rfl <;> simp

private lemma integral_empiricalSupDiscrepancy_rademacher_one {𝒢 : Set (ℝ → ℝ)}
    (hid : (id : ℝ → ℝ) ∈ 𝒢) (hsub : 𝒢 ⊆ {(0 : ℝ → ℝ), id}) :
    ∫ ω : Fin 1 → ℝ, empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure 𝒢 ω
        ∂Measure.pi (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) = 1 := by
  set P := TauCeti.Probability.rademacherMeasure
  have heq : ∀ ω : Fin 1 → ℝ, empiricalSupDiscrepancy P 𝒢 ω = |ω 0| := fun ω ↦ by
    rw [empiricalSupDiscrepancy_def]
    have hq_id : |empiricalExpectation ω (id : ℝ → ℝ) - ∫ x, id x ∂P| = |ω 0| := by
      simp only [empiricalExpectation_def, Fintype.card_fin, Nat.cast_one, inv_one,
        Fin.sum_univ_one, id_eq, one_mul, P, TauCeti.Probability.integral_id_rademacherMeasure,
        sub_zero]
    have hq_0 : |empiricalExpectation ω (0 : ℝ → ℝ) - ∫ x, (0 : ℝ → ℝ) x ∂P| = 0 := by
      simp [empiricalExpectation_def]
    refine le_antisymm (csSup_le ⟨_, id, hid, rfl⟩ ?_) ?_
    · rintro _ ⟨g, hg, rfl⟩
      dsimp only
      rcases hsub hg with rfl | rfl
      · rw [hq_0]; exact abs_nonneg _
      · rw [hq_id]
    · refine hq_id.symm.le.trans (le_csSup ⟨|ω 0|, ?_⟩ ⟨id, hid, rfl⟩)
      rintro _ ⟨g, hg, rfl⟩
      dsimp only
      rcases hsub hg with rfl | rfl
      · rw [hq_0]; exact abs_nonneg _
      · rw [hq_id]
  simp_rw [heq]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
  have heq_int : (∫ ω : Fin 1 → ℝ, |ω 0| ∂Measure.pi fun _ ↦ P) = ∫ x, |x| ∂P := by
    have h1 : (∫ ω : Fin 1 → ℝ, |ω 0| ∂Measure.pi fun _ ↦ P) =
        ∫ x, |x| ∂(Measure.pi fun _ : Fin 1 ↦ P).map (Function.eval (0 : Fin 1)) :=
      (integral_map (@measurable_pi_apply (Fin 1) (fun _ ↦ ℝ) _ 0).aemeasurable
        continuous_abs.measurable.aestronglyMeasurable).symm
    rw [h1, hmp.map_eq]
  exact heq_int.trans (by rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num)

/-- **Nontrivial Rademacher Witness for Two-Metric Bernstein Chaining**: on
`TauCeti.Probability.rademacherMeasure`, the class `𝒢 = {0, id}` has strictly positive expected
empirical supremum (`= 1`) at sample size `m = 1` and satisfies all hypotheses and the conclusion
of `twoMetric_bernstein_chaining_le` with `H δ = log 2 + δ^{-1/2}`. -/
theorem exists_twoMetric_bernstein_chaining_rademacher_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      let P := TauCeti.Probability.rademacherMeasure
      let 𝒢 : Set (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
      let H : ℝ → ℝ := fun δ ↦ Real.log 2 + δ ^ (-(1 / 2 : ℝ))
      (0 : ℝ → ℝ) ∈ 𝒢 ∧ HasCountablePointwiseDense 𝒢 ∧
        (∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) ∧
          (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ))) ∧
        IntegrableOn (fun δ ↦ √(H δ)) (Ioc 0 1) ∧ IntegrableOn H (Ioc 0 1) ∧
        √(1 : ℝ) * (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P)) = 1 ∧
        √(1 : ℝ) * (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P)) ≤
          bernsteinChainingConst *
            ((∫ δ in Ioc 0 1, √(H δ)) + (1 / √(1 : ℝ)) * ∫ δ in Ioc 0 1, H δ) := by
  classical
  let P := TauCeti.Probability.rademacherMeasure
  let 𝒢 : Set (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
  let H : ℝ → ℝ := fun δ ↦ Real.log 2 + δ ^ (-(1 / 2 : ℝ))
  have h0 : (0 : ℝ → ℝ) ∈ 𝒢 := Or.inl rfl
  have hsep : HasCountablePointwiseDense 𝒢 := HasCountablePointwiseDense.of_countable
    ((Set.finite_insert.mpr (Set.finite_singleton _)).countable)
  have hmeas : ∀ g ∈ 𝒢, AEStronglyMeasurable g P := by
    rintro g (rfl | rfl); exacts [aestronglyMeasurable_const, measurable_id.aestronglyMeasurable]
  have hLp : ∀ p : ℝ≥0∞, ∀ g ∈ 𝒢, eLpNorm g p P ≤ ENNReal.ofReal 1 := by
    rintro p g (rfl | rfl); · simp
    · exact eLpNorm_id_rademacher_le_one p
  have hcov_top : ∀ δ > 0,
      (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) := fun δ hδ ↦ by
    let 𝒩 : Finset (ℝ → ℝ) := {(0 : ℝ → ℝ), id}
    have hnet : IsLpNet P ⊤ δ 𝒢 𝒩 := by
      rw [isLpNet_iff]
      rintro g (rfl | rfl)
      · exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨id, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp⟩
    have h2le : (2 : ℝ) ≤ Real.exp (H δ) := by
      have hgt : Real.log 2 ≤ H δ := by
        dsimp [H]; linarith [Real.rpow_pos_of_pos hδ (-(1 / 2 : ℝ))]
      exact (Real.exp_log zero_lt_two).symm.le.trans (Real.exp_le_exp.mpr hgt)
    calc (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ (2 : ℕ∞) :=
          ENat.toENNReal_le.mpr (hnet.lpCoveringNumber_le_card.trans (mod_cast Finset.card_le_two))
      _ = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (Real.exp (H δ)) := ENNReal.ofReal_le_ofReal h2le
  have hcov₂ : ∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) :=
    fun δ hδ ↦ (ENat.toENNReal_le.mpr (lpCoveringNumber_mono_exponent P le_top δ 𝒢)).trans
      (hcov_top δ hδ)
  have hanti : AntitoneOn H (Ioi 0) := fun x hx y _ hxy ↦ by
    dsimp [H]; linarith [Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  have htend : Tendsto H (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_const_nhds.add_atTop (tendsto_rpow_neg_nhdsGT_zero (by norm_num))
  have hintH : IntegrableOn H (Ioc 0 1) :=
    (integrableOn_const (by simp [Real.volume_Ioc])).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)))
  have hint_sqrtH : IntegrableOn (fun δ ↦ √(H δ)) (Ioc 0 1) := by
    refine ((integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc])).add hintH).mono'
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_id.pow_const _))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ H δ := add_nonneg (Real.log_nonneg one_le_two)
      (Real.rpow_nonneg hδ.1.le _)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (√(H δ) - 1), Real.sq_sqrt hnn]
  have hval : √(1 : ℝ) * (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P)) =
      1 := by
    rw [Real.sqrt_one, one_mul]
    exact integral_empiricalSupDiscrepancy_rademacher_one (Or.inr rfl) Subset.rfl
  refine ⟨inferInstance, inferInstance, h0, hsep, fun δ hδ ↦ ⟨hcov₂ δ hδ, hcov_top δ hδ⟩,
    hint_sqrtH, hintH, hval, ?_⟩
  dsimp only
  simpa only [Nat.cast_one] using
    twoMetric_bernstein_chaining_le P (by decide : 0 < 1) h0 hsep hmeas zero_le_one
      zero_le_one (hLp 2) (hLp ⊤) hanti hanti htend htend hcov₂ hcov_top hint_sqrtH hintH

/-- **Zero-Membership Sharpness Counterexample**: on `TauCeti.Probability.rademacherMeasure`, the
singleton class `𝒢 = {id}` omits `0`, has `lpCoveringNumber P p δ 𝒢 = 1` for all `δ > 0`, and has
expected empirical supremum `1` at `m = 1`, whereas for every constant `C : ℝ` there is a valid
entropy upper bound `H δ = η * δ^{-1/2}` (`η > 0`) making the two-metric entropy-integral bound
strictly smaller than `1`. Thus `(0 : S → ℝ) ∈ 𝒢` cannot be omitted without replacing `log N` by
`log (1 + N)`. -/
theorem exists_singleton_not_zero_mem_counterexample :
    let P := TauCeti.Probability.rademacherMeasure
    let 𝒢 : Set (ℝ → ℝ) := {(id : ℝ → ℝ)}
    (0 : ℝ → ℝ) ∉ 𝒢 ∧ HasCountablePointwiseDense 𝒢 ∧
      (∀ g ∈ 𝒢, AEStronglyMeasurable g P ∧
        eLpNorm g 2 P ≤ ENNReal.ofReal 1 ∧ eLpNorm g ⊤ P ≤ ENNReal.ofReal 1) ∧
      (∀ p : ℝ≥0∞, ∀ δ > 0, lpCoveringNumber P p δ 𝒢 = 1) ∧
      √(1 : ℝ) * (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P)) = 1 ∧
      ∀ C : ℝ, ∃ H : ℝ → ℝ, AntitoneOn H (Ioi 0) ∧ Tendsto H (nhdsWithin 0 (Ioi 0)) atTop ∧
        (∀ δ > 0, (lpCoveringNumber P 2 δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) ∧
          (lpCoveringNumber P ⊤ δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ))) ∧
        IntegrableOn (fun δ ↦ √(H δ)) (Ioc 0 1) ∧ IntegrableOn H (Ioc 0 1) ∧
        C * ((∫ δ in Ioc 0 1, √(H δ)) + (1 / √(1 : ℝ)) * ∫ δ in Ioc 0 1, H δ) <
          √(1 : ℝ) * ∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P) := by
  let P := TauCeti.Probability.rademacherMeasure
  let 𝒢 : Set (ℝ → ℝ) := {(id : ℝ → ℝ)}
  have hnot0 : (0 : ℝ → ℝ) ∉ 𝒢 := fun h ↦
    zero_ne_one (congrFun (mem_singleton_iff.mp h) (1 : ℝ))
  have hval : √(1 : ℝ) * (∫ ω, empiricalSupDiscrepancy P 𝒢 ω ∂Measure.pi (fun _ : Fin 1 ↦ P)) =
      1 := by
    rw [Real.sqrt_one, one_mul]
    exact integral_empiricalSupDiscrepancy_rademacher_one (mem_singleton id)
      (singleton_subset_iff.mpr (Or.inr rfl))
  refine ⟨hnot0, hasCountablePointwiseDense_singleton id, ?_,
    fun p δ _ ↦ lpCoveringNumber_singleton P p δ id, hval, fun C ↦ ?_⟩
  · intro g hg; rw [mem_singleton_iff.mp hg]
    exact ⟨measurable_id.aestronglyMeasurable, eLpNorm_id_rademacher_le_one 2,
      eLpNorm_id_rademacher_le_one ⊤⟩
  · set B : ℝ := max 1 C
    have hB : 1 ≤ B := le_max_left 1 C
    set r : ℝ := 1 / (10 * B)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    let H : ℝ → ℝ := fun δ ↦ r ^ 2 * δ ^ (-(1 / 2 : ℝ))
    have hanti : AntitoneOn H (Ioi 0) := fun x hx y _ hxy ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) (sq_nonneg r)
    have htend : Tendsto H (nhdsWithin 0 (Ioi 0)) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (sq_pos_of_pos hr_pos)
    have hcov : ∀ p : ℝ≥0∞, ∀ δ > 0,
        (lpCoveringNumber P p δ 𝒢 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (H δ)) := fun p δ hδ ↦ by
      rw [lpCoveringNumber_singleton P p δ id, ENat.toENNReal_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (sq_nonneg r)
        (Real.rpow_nonneg hδ.le _)))
    have hint_rpow2 : IntegrableOn (fun δ : ℝ ↦ δ ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hint_rpow4 : IntegrableOn (fun δ : ℝ ↦ δ ^ (-(1 / 4 : ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hintH : IntegrableOn H (Ioc 0 1) := hint_rpow2.const_mul (r ^ 2)
    have hsqrtH_eq : EqOn (fun δ ↦ √(H δ)) (fun δ ↦ r * δ ^ (-(1 / 4 : ℝ))) (Ioc 0 1) := by
      intro δ hδ; dsimp [H]
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hδ.1.le]
      norm_num
    have hint_sqrtH : IntegrableOn (fun δ ↦ √(H δ)) (Ioc 0 1) :=
      IntegrableOn.congr_fun (hint_rpow4.const_mul r) hsqrtH_eq.symm measurableSet_Ioc
    have hval_H : ∫ δ in Ioc 0 1, H δ = 2 * r ^ 2 := by
      dsimp [H]; rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num))]
      norm_num; ring
    have hval_sqrtH : ∫ δ in Ioc 0 1, √(H δ) = (4 / 3) * r := by
      rw [setIntegral_congr_fun measurableSet_Ioc hsqrtH_eq, integral_const_mul,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
      norm_num; ring
    refine ⟨H, hanti, htend, fun δ hδ ↦ ⟨hcov 2 δ hδ, hcov ⊤ δ hδ⟩, hint_sqrtH, hintH, ?_⟩
    rw [hval, hval_sqrtH, hval_H, Real.sqrt_one, div_one, one_mul]
    have hsum_pos : 0 < (4 / 3) * r + 2 * r ^ 2 := by positivity
    have hsum_le : (4 / 3) * r + 2 * r ^ 2 ≤ 2 * r := by nlinarith
    rcases le_or_gt C 0 with hC0 | hCpos
    · nlinarith
    · have hCB : C ≤ B := le_max_right 1 C
      have hBr : B * r = 1 / 10 := by dsimp [r]; field_simp
      nlinarith

end Witnesses

end ProbabilityTheory

end
