module

public import PaperLib.Analysis.Approximation.ExtendedWidth
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Sampling Numbers in $L^2(\mu)$ and Assumption A

This module defines linear $n$-point sampling approximation `MeasureTheory.samplingApprox`,
worst-case $L^2(\mu)$ sampling error `MeasureTheory.samplingErrorAtE`, and extended-real
($\mathbb{R}_{\ge 0}^\infty$) $n$-th sampling numbers `MeasureTheory.samplingNumberE` for
function classes $F \subseteq (D \to \mathbb{K})$ over a normed ring $\mathbb{K}$, together
with `Function.IsAssumptionA` (the Krieg--Ullrich separability/continuity hypothesis guaranteeing
countable-subset reduction of both sampling numbers and $L^2(\mu)$ Kolmogorov widths).

## Main declarations

* `MeasureTheory.samplingApprox`, `MeasureTheory.samplingApprox_zero_fun`,
  `MeasureTheory.samplingApprox_add`, `MeasureTheory.samplingApprox_smul`: $n$-point linear
  sampling operator `∑ i, f (x i) • φ i` in `Lp 𝕜 2 μ`.
* `MeasureTheory.samplingErrorAtE`, `MeasureTheory.samplingErrorAtE_def`,
  `MeasureTheory.samplingErrorAtE_empty`, `MeasureTheory.samplingErrorAtE_mono_set`,
  `MeasureTheory.samplingErrorAtE_eq_iSup_edist`: worst-case $L^2(\mu)$ sampling error.
* `MeasureTheory.samplingNumberE`, `MeasureTheory.samplingNumberE_def`,
  `MeasureTheory.samplingNumberE_le_samplingErrorAtE`, `MeasureTheory.le_samplingNumberE_iff`,
  `MeasureTheory.samplingNumberE_eq_iInf_memLp`,
  `MeasureTheory.kolmogorovWidthE_range_toLp_le_samplingNumberE`,
  `MeasureTheory.samplingNumberE_antitone`, `MeasureTheory.samplingNumberE_mono_set`,
  `MeasureTheory.samplingNumberE_empty`, `MeasureTheory.samplingNumberE_zero`,
  `MeasureTheory.samplingNumberE_subset_dense`,
  `MeasureTheory.kolmogorovWidthE_range_toLp_eq_of_dense`: extended $n$-th sampling number,
  equivalence with raw `MemLp` formulations, lower bound by `Metric.kolmogorovWidthE`,
  calculus laws, and dense-subset invariance.
* `Function.IsAssumptionA`, `Function.IsAssumptionA.memLp`,
  `Function.IsAssumptionA.exists_countable_subset_samplingNumberE_eq`,
  `Function.IsAssumptionA.exists_countable_subset_kolmogorovWidthE_eq`,
  `Function.isAssumptionA_of_separable_supDist`, `Function.isAssumptionA_of_separable_lpInfty`,
  `Function.isAssumptionA_of_separable_normedSpace`, `Function.isAssumptionA_of_countable`:
  Assumption A, countable-subset reduction, and three sufficient criteria.
* `Function.isAssumptionA_unitInterval_ramp`,
  `MeasureTheory.samplingNumberE_unitInterval_ramp_one`,
  `MeasureTheory.samplingNumberE_unitInterval_ramp_zero_pos`,
  `Function.memLp_singletonIndicators`, `Function.not_isAssumptionA_singletonIndicators`:
  positive uncountable ramp witness on `[0, 1]` and negative uncountable singleton-indicator
  witness under Lebesgue measure on `ℝ`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace MeasureTheory

section SamplingApprox

variable {D 𝕜 : Type*} [NormedRing 𝕜] {mD : MeasurableSpace D} {μ : Measure D}

/-- Linear $n$-point sampling approximation operator sending `f : D → 𝕜` to
`∑ i, f (x i) • φ i` in `Lp 𝕜 2 μ`. -/
noncomputable def samplingApprox {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) (f : D → 𝕜) :
    Lp 𝕜 2 μ :=
  ∑ i, f (x i) • φ i

@[simp]
theorem samplingApprox_zero_fun {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingApprox x φ (0 : D → 𝕜) = 0 := by
  simp [samplingApprox]

/-- Additivity of `MeasureTheory.samplingApprox` in the sampled function. -/
theorem samplingApprox_add {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) (f g : D → 𝕜) :
    samplingApprox x φ (f + g) = samplingApprox x φ f + samplingApprox x φ g := by
  simp [samplingApprox, add_smul, Finset.sum_add_distrib]

end SamplingApprox

section SamplingDefs

/-- Scalar homogeneity of `MeasureTheory.samplingApprox` over a normed commutative ring. -/
theorem samplingApprox_smul {D 𝕜 : Type*} [NormedCommRing 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) (c : 𝕜) (f : D → 𝕜) :
    samplingApprox x φ (c • f) = c • samplingApprox x φ f := by
  simp [samplingApprox, Finset.smul_sum, smul_smul]

/-- Worst-case $L^2(\mu)$ error of the $n$-point sampling scheme `(x, φ)` over a function class
`F : Set (D → 𝕜)`. -/
noncomputable def samplingErrorAtE (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ)
    (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) : ℝ≥0∞ :=
  ⨆ f : F, eLpNorm (fun t ↦ f.1 t - (samplingApprox x φ f.1 : D → 𝕜) t) 2 μ

/-- Definitional formula for `MeasureTheory.samplingErrorAtE`. -/
theorem samplingErrorAtE_def (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ)
    (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingErrorAtE 𝕜 μ F n x φ =
      ⨆ f : F, eLpNorm (fun t ↦ f.1 t - (samplingApprox x φ f.1 : D → 𝕜) t) 2 μ :=
  rfl

@[simp, grind =]
theorem samplingErrorAtE_empty (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (n : ℕ)
    (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingErrorAtE 𝕜 μ (∅ : Set (D → 𝕜)) n x φ = 0 := by
  simp [samplingErrorAtE_def]

/-- Monotonicity of `MeasureTheory.samplingErrorAtE` in the function class `F`. -/
theorem samplingErrorAtE_mono_set (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) {F₁ F₂ : Set (D → 𝕜)} (hsub : F₁ ⊆ F₂)
    (n : ℕ) (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingErrorAtE 𝕜 μ F₁ n x φ ≤ samplingErrorAtE 𝕜 μ F₂ n x φ := by
  refine iSup_le fun f ↦ ?_
  exact le_iSup (fun g : F₂ ↦ eLpNorm (fun t ↦ g.1 t - (samplingApprox x φ g.1 : D → 𝕜) t) 2 μ)
    ⟨f.1, hsub f.2⟩

/-- When every `f ∈ F` lies in `MemLp f 2 μ`, `MeasureTheory.samplingErrorAtE` equals the
supremum of extended `Lp` distances `edist ((hf f.1 f.2).toLp f.1) (samplingApprox x φ f.1)`. -/
theorem samplingErrorAtE_eq_iSup_edist {D 𝕜 : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {F : Set (D → 𝕜)}
    (hf : ∀ f ∈ F, MemLp f 2 μ) {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingErrorAtE 𝕜 μ F n x φ =
      ⨆ f : F, edist ((hf f.1 f.2).toLp f.1) (samplingApprox x φ f.1) := by
  rw [samplingErrorAtE_def]
  refine iSup_congr fun f ↦ ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hf f.1 f.2).coeFn_toLp] with t ht
  simp [ht]

/-- Extended-real $n$-th linear sampling number of a function class `F : Set (D → 𝕜)` in
`L²(μ)`. -/
noncomputable def samplingNumberE (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ), samplingErrorAtE 𝕜 μ F n x φ

/-- Definitional formula for `MeasureTheory.samplingNumberE`. -/
theorem samplingNumberE_def (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ) :
    samplingNumberE 𝕜 μ F n =
      ⨅ (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ), samplingErrorAtE 𝕜 μ F n x φ :=
  rfl

/-- Every choice of nodes `x` and reconstruction functions `φ` gives an upper bound on
`MeasureTheory.samplingNumberE`. -/
theorem samplingNumberE_le_samplingErrorAtE (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) {n : ℕ}
    (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ) :
    samplingNumberE 𝕜 μ F n ≤ samplingErrorAtE 𝕜 μ F n x φ :=
  iInf_le_of_le x (iInf_le_of_le φ le_rfl)

/-- Lower-bound characterization of `MeasureTheory.samplingNumberE`. -/
theorem le_samplingNumberE_iff (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ) {r : ℝ≥0∞} :
    r ≤ samplingNumberE 𝕜 μ F n ↔
      ∀ (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ), r ≤ samplingErrorAtE 𝕜 μ F n x φ := by
  simp only [samplingNumberE_def, le_iInf_iff]

end SamplingDefs

section SamplingCalculus

private lemma eLpNorm_sub_samplingApprox_eq_sum {D 𝕜 : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {n : ℕ} (x : Fin n → D)
    (φ : Fin n → Lp 𝕜 2 μ) (ψ : Fin n → D → 𝕜) (hφψ : ∀ i, ⇑(φ i) =ᵐ[μ] ψ i)
    (f : D → 𝕜) :
    eLpNorm (fun t ↦ f t - (samplingApprox x φ f : D → 𝕜) t) 2 μ =
      eLpNorm (fun t ↦ f t - ∑ i, f (x i) * ψ i t) 2 μ := by
  refine eLpNorm_congr_ae ?_
  have hsum : ⇑(samplingApprox x φ f) =ᵐ[μ] fun t ↦ ∑ i, f (x i) * ψ i t := by
    have h1 : ⇑(∑ i, f (x i) • φ i) =ᵐ[μ] fun t ↦ ∑ i, (f (x i) • φ i) t :=
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ f (x i) • φ i
    have h2 : (fun t ↦ ∑ i, (f (x i) • φ i) t) =ᵐ[μ] fun t ↦ ∑ i, f (x i) * ψ i t := by
      have hcoord : ∀ i : Fin n, ∀ᵐ t ∂μ, (f (x i) • φ i) t = f (x i) * ψ i t := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (f (x i)) (φ i), hφψ i] with t ht1 ht2
        simp [ht1, ht2, smul_eq_mul]
      filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
      exact Finset.sum_congr rfl fun i _ ↦ ht i
    exact h1.trans h2
  filter_upwards [hsum] with t ht
  simp [ht]

/-- `MeasureTheory.samplingNumberE` coincides with the infimum over sampling nodes `x : Fin n → D`
and families of raw square-integrable functions `ψ : Fin n → D → 𝕜` satisfying
`∀ i, MemLp (ψ i) 2 μ`. -/
theorem samplingNumberE_eq_iInf_memLp (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) (n : ℕ) :
    samplingNumberE 𝕜 μ F n =
      ⨅ (x : Fin n → D) (ψ : Fin n → D → 𝕜) (_ : ∀ i, MemLp (ψ i) 2 μ),
        ⨆ f : F, eLpNorm (fun t ↦ f.1 t - ∑ i, f.1 (x i) * ψ i t) 2 μ := by
  rw [samplingNumberE_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun ψ ↦ le_iInf fun hψ ↦ ?_
    let φ : Fin n → Lp 𝕜 2 μ := fun i ↦ (hψ i).toLp (ψ i)
    refine iInf_le_of_le x (iInf_le_of_le φ ?_)
    rw [samplingErrorAtE_def]
    refine iSup_le fun f ↦ ?_
    rw [eLpNorm_sub_samplingApprox_eq_sum x φ ψ (fun i ↦ (hψ i).coeFn_toLp) f.1]
    exact le_iSup (fun g : F ↦ eLpNorm (fun t ↦ g.1 t - ∑ i, g.1 (x i) * ψ i t) 2 μ) f
  · refine le_iInf fun x ↦ le_iInf fun φ ↦ ?_
    let ψ : Fin n → D → 𝕜 := fun i ↦ ⇑(φ i)
    have hψ : ∀ i, MemLp (ψ i) 2 μ := fun i ↦ Lp.memLp (φ i)
    refine iInf_le_of_le x (iInf_le_of_le ψ (iInf_le_of_le hψ ?_))
    rw [samplingErrorAtE_def]
    refine iSup_le fun f ↦ ?_
    rw [← eLpNorm_sub_samplingApprox_eq_sum x φ ψ (fun _ ↦ ae_eq_rfl) f.1]
    exact le_iSup (fun g : F ↦ eLpNorm (fun t ↦ g.1 t - (samplingApprox x φ g.1 : D → 𝕜) t) 2 μ) f

/-- For any class `F` of `MemLp` functions, the extended Kolmogorov $n$-width of the $L^2(\mu)$
image of `F` is at most the extended $n$-th sampling number `MeasureTheory.samplingNumberE`. -/
theorem kolmogorovWidthE_range_toLp_le_samplingNumberE {D 𝕜 : Type*} [NormedRing 𝕜]
    [StrongRankCondition 𝕜] {mD : MeasurableSpace D} {μ : Measure D} {F : Set (D → 𝕜)}
    (hf : ∀ f ∈ F, MemLp f 2 μ) (n : ℕ) :
    Metric.kolmogorovWidthE 𝕜 (Set.range fun f : F ↦ (hf f.1 f.2).toLp f.1) n ≤
      samplingNumberE 𝕜 μ F n := by
  rw [samplingNumberE_def]
  refine le_iInf₂ fun x φ ↦ ?_
  let V : Submodule 𝕜 (Lp 𝕜 2 μ) := Submodule.span 𝕜 (Set.range φ)
  have hV : Module.rank 𝕜 V ≤ n := by
    have h := (Cardinal.lift_le.mpr (rank_span_le (R := 𝕜) (Set.range φ))).trans
      (Cardinal.mk_range_le_lift (f := φ))
    simpa using h
  refine (Metric.kolmogorovWidthE_le_worstApproxErrorE hV).trans ?_
  rw [samplingErrorAtE_eq_iSup_edist hf x φ]
  refine Metric.worstApproxErrorE_le ?_
  rintro _ ⟨f, rfl⟩
  have hmem : samplingApprox x φ f.1 ∈ (V : Set (Lp 𝕜 2 μ)) :=
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Metric.infEDist_le_edist_of_mem hmem).trans
    (le_iSup (fun g : F ↦ edist ((hf g.1 g.2).toLp g.1) (samplingApprox x φ g.1)) f)

/-- Extended sampling numbers are antitone (nonincreasing) in `n` when the domain `D` is
nonempty. -/
theorem samplingNumberE_antitone (𝕜 : Type*) {D : Type*} [NormedRing 𝕜] [Nonempty D]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) :
    Antitone (samplingNumberE 𝕜 μ F) := by
  intro m n hmn
  refine (le_samplingNumberE_iff 𝕜 μ F m).mpr fun x φ ↦ ?_
  let d₀ : D := Classical.arbitrary D
  let x' : Fin n → D := fun i ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else d₀
  let φ' : Fin n → Lp 𝕜 2 μ := fun i ↦ if hi : i.1 < m then φ ⟨i.1, hi⟩ else 0
  have happrox (f : D → 𝕜) : samplingApprox x' φ' f = samplingApprox x φ f := by
    rw [samplingApprox, samplingApprox]
    have hsub :
        ∑ i : Fin n, f (x' i) • φ' i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), f (x' i) • φ' i := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [φ', hi]
    rw [hsub]
    refine (Finset.sum_bij (i := fun j _ ↦ Fin.castLE hmn j) ?_ ?_ ?_ ?_).symm
    · intro j _
      simp [j.2]
    · intro j₁ _ j₂ _ hj
      exact Fin.castLE_injective hmn hj
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp [x', φ', j.2]
  refine (samplingNumberE_le_samplingErrorAtE 𝕜 μ F x' φ').trans ?_
  simp only [samplingErrorAtE_def, happrox]
  exact le_rfl

/-- Extended sampling numbers are monotone under subset inclusion of the function class `F`. -/
theorem samplingNumberE_mono_set (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) {F₁ F₂ : Set (D → 𝕜)}
    (hsub : F₁ ⊆ F₂) (n : ℕ) :
    samplingNumberE 𝕜 μ F₁ n ≤ samplingNumberE 𝕜 μ F₂ n := by
  refine (le_samplingNumberE_iff 𝕜 μ F₂ n).mpr fun x φ ↦ ?_
  exact (samplingNumberE_le_samplingErrorAtE 𝕜 μ F₁ x φ).trans
    (samplingErrorAtE_mono_set 𝕜 μ hsub n x φ)

@[simp, grind =]
theorem samplingNumberE_empty (𝕜 : Type*) {D : Type*} [NormedRing 𝕜] [Nonempty D]
    {mD : MeasurableSpace D} (μ : Measure D) (n : ℕ) :
    samplingNumberE 𝕜 μ (∅ : Set (D → 𝕜)) n = 0 := by
  let x : Fin n → D := fun _ ↦ Classical.arbitrary D
  let φ : Fin n → Lp 𝕜 2 μ := fun _ ↦ 0
  exact eq_bot_iff.mpr ((samplingNumberE_le_samplingErrorAtE 𝕜 μ ∅ x φ).trans_eq (by simp))

/-- The $0$-th extended sampling number equals `⨆ f : F, eLpNorm f.1 2 μ`. -/
theorem samplingNumberE_zero (𝕜 : Type*) {D : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) (F : Set (D → 𝕜)) :
    samplingNumberE 𝕜 μ F 0 = ⨆ f : F, eLpNorm f.1 2 μ := by
  rw [samplingNumberE_def]
  have hzero (x : Fin 0 → D) (φ : Fin 0 → Lp 𝕜 2 μ) :
      samplingErrorAtE 𝕜 μ F 0 x φ = ⨆ f : F, eLpNorm f.1 2 μ := by
    rw [samplingErrorAtE_def]
    refine iSup_congr fun f ↦ ?_
    have hap : samplingApprox x φ f.1 = 0 := by simp [samplingApprox]
    rw [hap]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (E := 𝕜) (p := 2) (μ := μ)] with t ht
    rw [ht]
    simp
  refine le_antisymm ?_ (le_iInf₂ fun x φ ↦ (hzero x φ).ge)
  exact iInf_le_of_le Fin.elim0 (iInf_le_of_le Fin.elim0 (hzero Fin.elim0 Fin.elim0).le)

/-- Dense-subset invariance of `MeasureTheory.samplingNumberE`: if `F₀ ⊆ F` is dense in `F` for
a topology making both `toLp` and every point evaluation continuous, then `F` and `F₀` have the
same $n$-th extended sampling number. -/
theorem samplingNumberE_subset_dense {D 𝕜 : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) {F F₀ : Set (D → 𝕜)} (hsub : F₀ ⊆ F)
    [τ : TopologicalSpace F] (hdense : Dense (Subtype.val ⁻¹' F₀ : Set F))
    (hf : ∀ f ∈ F, MemLp f 2 μ)
    (htoLp : Continuous fun f : F ↦ (hf f.1 f.2).toLp f.1)
    (heval : ∀ x : D, Continuous fun f : F ↦ f.1 x) (n : ℕ) :
    samplingNumberE 𝕜 μ F n = samplingNumberE 𝕜 μ F₀ n := by
  refine le_antisymm ?_ (samplingNumberE_mono_set 𝕜 μ hsub n)
  refine (le_samplingNumberE_iff 𝕜 μ F₀ n).mpr fun x φ ↦ ?_
  refine (samplingNumberE_le_samplingErrorAtE 𝕜 μ F x φ).trans ?_
  have hf₀ : ∀ f ∈ F₀, MemLp f 2 μ := fun f hf0 ↦ hf f (hsub hf0)
  rw [samplingErrorAtE_eq_iSup_edist hf x φ, samplingErrorAtE_eq_iSup_edist hf₀ x φ]
  set r := ⨆ f : F₀, edist ((hf₀ f.1 f.2).toLp f.1) (samplingApprox x φ f.1)
  have hcont_approx : Continuous fun f : F ↦ samplingApprox x φ f.1 := by
    rw [show (fun f : F ↦ samplingApprox x φ f.1) = fun f : F ↦ ∑ i, f.1 (x i) • φ i by rfl]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (heval (x i)).smul continuous_const
  have hcont_dist :
      Continuous fun f : F ↦ edist ((hf f.1 f.2).toLp f.1) (samplingApprox x φ f.1) :=
    htoLp.edist hcont_approx
  have hclosed :
      IsClosed {f : F | edist ((hf f.1 f.2).toLp f.1) (samplingApprox x φ f.1) ≤ r} :=
    isClosed_Iic.preimage hcont_dist
  have hmem :
      (Subtype.val ⁻¹' F₀ : Set F) ⊆
        {f : F | edist ((hf f.1 f.2).toLp f.1) (samplingApprox x φ f.1) ≤ r} := by
    intro f hf0
    exact le_iSup (fun g : F₀ ↦ edist ((hf₀ g.1 g.2).toLp g.1) (samplingApprox x φ g.1))
      ⟨f.1, hf0⟩
  refine iSup_le fun f ↦ ?_
  exact (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hmem) (Set.mem_univ f)

/-- Dense-subset invariance of the extended Kolmogorov $n$-width of the $L^2(\mu)$ image of `F`.
-/
theorem kolmogorovWidthE_range_toLp_eq_of_dense {D 𝕜 : Type*} [NormedRing 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D) {F F₀ : Set (D → 𝕜)} (hsub : F₀ ⊆ F)
    [τ : TopologicalSpace F] (hdense : Dense (Subtype.val ⁻¹' F₀ : Set F))
    (hf : ∀ f ∈ F, MemLp f 2 μ)
    (htoLp : Continuous fun f : F ↦ (hf f.1 f.2).toLp f.1) (n : ℕ) :
    Metric.kolmogorovWidthE 𝕜 (Set.range fun f : F ↦ (hf f.1 f.2).toLp f.1) n =
      Metric.kolmogorovWidthE 𝕜 (Set.range fun f : F₀ ↦ (hf f.1 (hsub f.2)).toLp f.1) n := by
  let ι : F → Lp 𝕜 2 μ := fun f ↦ (hf f.1 f.2).toLp f.1
  let S : Set (Lp 𝕜 2 μ) := Set.range ι
  let S₀ : Set (Lp 𝕜 2 μ) := Set.range fun f : F₀ ↦ (hf f.1 (hsub f.2)).toLp f.1
  have hS₀_eq : S₀ = ι '' (Subtype.val ⁻¹' F₀ : Set F) := by
    ext y
    constructor
    · rintro ⟨⟨f, hf0⟩, rfl⟩
      exact ⟨⟨f, hsub hf0⟩, hf0, rfl⟩
    · rintro ⟨⟨f, hfF⟩, hf0, rfl⟩
      exact ⟨⟨f, hf0⟩, rfl⟩
  have hS₀_sub : S₀ ⊆ S := by
    rw [hS₀_eq]
    exact Set.image_subset_range ι (Subtype.val ⁻¹' F₀ : Set F)
  have hS_sub : S ⊆ closure S₀ := by
    rintro _ ⟨f, rfl⟩
    have hfcl : f ∈ closure (Subtype.val ⁻¹' F₀ : Set F) := hdense f
    rw [hS₀_eq]
    exact image_closure_subset_closure_image htoLp (Set.mem_image_of_mem ι hfcl)
  refine le_antisymm ?_ (Metric.kolmogorovWidthE_mono_set 𝕜 hS₀_sub n)
  calc
    Metric.kolmogorovWidthE 𝕜 S n
        ≤ Metric.kolmogorovWidthE 𝕜 (closure S₀) n := Metric.kolmogorovWidthE_mono_set 𝕜 hS_sub n
    _ = Metric.kolmogorovWidthE 𝕜 S₀ n := Metric.kolmogorovWidthE_closure 𝕜 S₀ n

end SamplingCalculus

end MeasureTheory

namespace Function

open MeasureTheory

/-! ### Assumption A and Sufficient Criteria -/

section AssumptionA

/-- **Assumption A** for a class `F : Set (D → 𝕜)` relative to `μ : Measure D`: there exists a
separable metric on `F` such that every `f ∈ F` lies in `L²(μ)`, the canonical embedding
`F → Lp 𝕜 2 μ` is continuous, and every point evaluation `f ↦ f x` is continuous. -/
def IsAssumptionA {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    (μ : Measure D) (F : Set (D → 𝕜)) : Prop :=
  ∃ (m : MetricSpace F) (hf : ∀ f ∈ F, MemLp f 2 μ),
    @TopologicalSpace.SeparableSpace F m.toUniformSpace.toTopologicalSpace ∧
    @Continuous F (Lp 𝕜 2 μ) m.toUniformSpace.toTopologicalSpace _
      (fun f ↦ (hf f.1 f.2).toLp f.1) ∧
    ∀ x : D, @Continuous F 𝕜 m.toUniformSpace.toTopologicalSpace _ (fun f ↦ f.1 x)

/-- Every function in a class satisfying Assumption A lies in `MemLp · 2 μ`. -/
theorem IsAssumptionA.memLp {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {F : Set (D → 𝕜)} (hA : IsAssumptionA μ F) :
    ∀ f ∈ F, MemLp f 2 μ :=
  let ⟨_, hf, _⟩ := hA
  hf

/-- Assumption A permits restricting `MeasureTheory.samplingNumberE` to a countable subset
`F₀ ⊆ F` without changing its value. -/
theorem IsAssumptionA.exists_countable_subset_samplingNumberE_eq {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {F : Set (D → 𝕜)} (hA : IsAssumptionA μ F) :
    ∃ F₀ : Set (D → 𝕜), F₀ ⊆ F ∧ F₀.Countable ∧
      ∀ n : ℕ, samplingNumberE 𝕜 μ F n = samplingNumberE 𝕜 μ F₀ n := by
  rcases hA with ⟨m, hf, hsep, htoLp, heval⟩
  obtain ⟨T₀, hT₀_cnt, hT₀_dense⟩ :=
    @TopologicalSpace.exists_countable_dense F m.toUniformSpace.toTopologicalSpace hsep
  refine ⟨Subtype.val '' T₀, Subtype.coe_image_subset F T₀, hT₀_cnt.image _, fun n ↦ ?_⟩
  have hpre : (Subtype.val ⁻¹' (Subtype.val '' T₀) : Set F) = T₀ :=
    Set.preimage_image_eq T₀ Subtype.coe_injective
  have hdense :
      @Dense F m.toUniformSpace.toTopologicalSpace (Subtype.val ⁻¹' (Subtype.val '' T₀)) := by
    simpa [hpre] using hT₀_dense
  exact @samplingNumberE_subset_dense D 𝕜 _ mD μ F (Subtype.val '' T₀)
    (Subtype.coe_image_subset F T₀) m.toUniformSpace.toTopologicalSpace hdense hf htoLp heval n

/-- Assumption A permits restricting the extended $L^2(\mu)$ Kolmogorov $n$-width of `F` to a
countable subset `F₀ ⊆ F` without changing its value. -/
theorem IsAssumptionA.exists_countable_subset_kolmogorovWidthE_eq {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {F : Set (D → 𝕜)} (hA : IsAssumptionA μ F) :
    ∃ (F₀ : Set (D → 𝕜)) (hsub : F₀ ⊆ F), F₀.Countable ∧
      ∀ n : ℕ,
        Metric.kolmogorovWidthE 𝕜 (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n =
          Metric.kolmogorovWidthE 𝕜
            (Set.range fun f : F₀ ↦ (hA.memLp f.1 (hsub f.2)).toLp f.1) n := by
  rcases hA with ⟨m, hf, hsep, htoLp, _⟩
  obtain ⟨T₀, hT₀_cnt, hT₀_dense⟩ :=
    @TopologicalSpace.exists_countable_dense F m.toUniformSpace.toTopologicalSpace hsep
  refine ⟨Subtype.val '' T₀, Subtype.coe_image_subset F T₀, hT₀_cnt.image _, fun n ↦ ?_⟩
  have hpre : (Subtype.val ⁻¹' (Subtype.val '' T₀) : Set F) = T₀ :=
    Set.preimage_image_eq T₀ Subtype.coe_injective
  have hdense :
      @Dense F m.toUniformSpace.toTopologicalSpace (Subtype.val ⁻¹' (Subtype.val '' T₀)) := by
    simpa [hpre] using hT₀_dense
  exact @kolmogorovWidthE_range_toLp_eq_of_dense D 𝕜 _ mD μ F (Subtype.val '' T₀)
    (Subtype.coe_image_subset F T₀) m.toUniformSpace.toTopologicalSpace hdense hf htoLp n

private lemma dense_of_metric (α : Type*) [PseudoMetricSpace α] (s : Set α)
    (h : ∀ x : α, ∀ ε > 0, ∃ y ∈ s, dist x y < ε) : Dense s :=
  Metric.dense_iff.mpr fun x ε hε ↦
    let ⟨y, hy, hxy⟩ := h x ε hε
    ⟨y, by simpa [Metric.mem_ball, dist_comm] using hxy, hy⟩

private lemma separableSpace_of_dense_metric (α : Type*) [PseudoMetricSpace α] (s : Set α)
    (hs : s.Countable) (h : ∀ x : α, ∀ ε > 0, ∃ y ∈ s, dist x y < ε) :
    TopologicalSpace.SeparableSpace α :=
  ⟨⟨s, hs, dense_of_metric α s h⟩⟩

private lemma continuous_of_metric {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f : α → β)
    (h : ∀ x : α, ∀ ε > 0, ∃ δ > 0, ∀ y : α, dist y x < δ → dist (f y) (f x) < ε) :
    Continuous f :=
  Metric.continuous_iff.mpr fun x ε hε ↦
    let ⟨δ, hδ, hy⟩ := h x ε hε
    ⟨δ, hδ, fun _ hy' ↦ hy _ hy'⟩

private lemma continuous_comp_metric {α β γ : Type*} [PseudoMetricSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] (g : β → γ) (f : α → β)
    (hg : Continuous g) (hf : Continuous f) : Continuous (g ∘ f) :=
  hg.comp hf

/-- **Sup-norm criterion for Assumption A**: on a finite measure space `(D, μ)`, any class
`F ⊆ (D → 𝕜)` of uniformly bounded `AEStronglyMeasurable` functions that admits a countable
sup-norm dense subset satisfies Assumption A. -/
theorem isAssumptionA_of_separable_supDist {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    (μ : Measure D) [IsFiniteMeasure μ] {F : Set (D → 𝕜)}
    (hbdd : ∀ f ∈ F, BddAbove (Set.range fun x ↦ ‖f x‖))
    (hmeas : ∀ f ∈ F, AEStronglyMeasurable f μ)
    (hsep : ∃ S₀ : Set (D → 𝕜), S₀ ⊆ F ∧ S₀.Countable ∧
      ∀ f ∈ F, ∀ ε > (0 : ℝ), ∃ g ∈ S₀, ∀ x : D, dist (f x) (g x) < ε) :
    IsAssumptionA μ F := by
  let ι : F → lp (fun _ : D ↦ 𝕜) ∞ := fun f ↦ ⟨f.1, memℓp_infty (hbdd f.1 f.2)⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (funext fun x ↦ congrArg (fun u : lp (fun _ : D ↦ 𝕜) ∞ ↦ u x) h)
  let m : MetricSpace F := MetricSpace.induced ι hι_inj inferInstance
  have hm_dist (f g : F) : @dist F m.toDist f g = ‖ι f - ι g‖ :=
    dist_eq_norm (ι f) (ι g)
  have hm_le (f g : F) (x : D) : ‖f.1 x - g.1 x‖ ≤ @dist F m.toDist f g := by
    rw [hm_dist]
    exact lp.norm_apply_le_norm (p := ∞) (by simp) (ι f - ι g) x
  have hmem : ∀ f ∈ F, MemLp f 2 μ := fun f hfF ↦ by
    obtain ⟨C, hC⟩ := hbdd f hfF
    exact MemLp.of_bound (hmeas f hfF) C (Filter.Eventually.of_forall fun x ↦ hC ⟨x, rfl⟩)
  refine ⟨m, hmem, ?_, ?_, ?_⟩
  · obtain ⟨S₀, hS₀_sub, hS₀_cnt, hS₀_dense⟩ := hsep
    refine @separableSpace_of_dense_metric F m.toPseudoMetricSpace (Subtype.val ⁻¹' S₀)
      (hS₀_cnt.preimage Subtype.coe_injective) fun f ε hε ↦ ?_
    obtain ⟨g, hgS₀, hg_dist⟩ := hS₀_dense f.1 f.2 (ε / 2) (half_pos hε)
    refine ⟨⟨g, hS₀_sub hgS₀⟩, hgS₀, ?_⟩
    rw [hm_dist]
    have hnorm : ‖ι f - ι ⟨g, hS₀_sub hgS₀⟩‖ ≤ ε / 2 :=
      lp.norm_le_of_forall_le (half_pos hε).le fun x ↦ by
        simpa [dist_eq_norm] using (hg_dist x).le
    exact hnorm.trans_lt (half_lt_self hε)
  · have hC_top : μ Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)
    let M : ℝ := (μ Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    refine @continuous_of_metric F (Lp 𝕜 2 μ) m.toPseudoMetricSpace _
      (fun f ↦ (hmem f.1 f.2).toLp f.1) fun f ε hε ↦ ?_
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun g hg ↦ ?_⟩
    have hbound : eLpNorm (g.1 - f.1) 2 μ ≤
        μ Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (@dist F m.toDist g f) :=
      eLpNorm_le_of_ae_bound ((hmeas g.1 g.2).sub (hmeas f.1 f.2))
        (Filter.Eventually.of_forall fun x ↦ hm_le g f x)
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hC_top ENNReal.ofReal_ne_top) hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (@dist_nonneg F m.toPseudoMetricSpace g f)]
      at htoReal
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    have hmul : M * @dist F m.toDist g f < (M + 1) * (ε / (M + 1)) := by
      have h1 : M * @dist F m.toDist g f ≤ M * (ε / (M + 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hg) hM0
      have h2 : M * (ε / (M + 1)) < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by linarith))
      exact h1.trans_lt h2
    have hdiv : (M + 1) * (ε / (M + 1)) = ε := by field_simp
    exact htoReal.trans_lt (hmul.trans_eq hdiv)
  · intro x
    refine @continuous_of_metric F 𝕜 m.toPseudoMetricSpace _ (fun f ↦ f.1 x) fun f ε hε ↦ ?_
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    simpa [dist_eq_norm] using (hm_le g f x).trans_lt hg

/-- Any separable subset of `lp (fun _ : D ↦ 𝕜) ∞` consisting of `AEStronglyMeasurable` functions
over a finite measure space satisfies Assumption A. -/
theorem isAssumptionA_of_separable_lpInfty {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    (μ : Measure D) [IsFiniteMeasure μ] (F : Set (lp (fun _ : D ↦ 𝕜) ∞))
    [TopologicalSpace.SeparableSpace F]
    (hmeas : ∀ f ∈ F, AEStronglyMeasurable (f : D → 𝕜) μ) :
    IsAssumptionA μ ((fun f : lp (fun _ : D ↦ 𝕜) ∞ ↦ (f : D → 𝕜)) '' F) := by
  refine isAssumptionA_of_separable_supDist μ ?_ ?_ ?_
  · rintro _ ⟨f, -, rfl⟩
    exact memℓp_infty_iff.mp (lp.memℓp f)
  · rintro _ ⟨f, hf, rfl⟩
    exact hmeas f hf
  · obtain ⟨T₀, hT₀_cnt, hT₀_dense⟩ := TopologicalSpace.exists_countable_dense F
    refine ⟨(fun f : F ↦ (f.1 : D → 𝕜)) '' T₀, ?_, hT₀_cnt.image _, ?_⟩
    · rintro _ ⟨f, -, rfl⟩
      exact ⟨f.1, f.2, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩ ε hε
      obtain ⟨⟨g, hgF⟩, hdist, hgT₀⟩ :=
        Metric.dense_iff.mp hT₀_dense ⟨f, hf⟩ ε hε
      refine ⟨g, ⟨⟨g, hgF⟩, hgT₀, rfl⟩, fun x ↦ ?_⟩
      have hx : dist (f x) (g x) ≤ dist (⟨f, hf⟩ : F) ⟨g, hgF⟩ := by
        simpa [dist_eq_norm, Subtype.dist_eq] using
          lp.norm_apply_le_norm (p := ∞) (by simp) (f - g) x
      exact hx.trans_lt (by simpa [Metric.mem_ball, dist_comm] using hdist)

private lemma separableSpace_of_surjective {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [τ : TopologicalSpace β] {f : α → β}
    (hf : Function.Surjective f) (hc : Continuous f) :
    TopologicalSpace.SeparableSpace β :=
  hf.denseRange.separableSpace hc

/-- **Separable normed space criterion for Assumption A**: the unit-ball image of a separable
normed space `V` linearly injected into `D → 𝕜` and continuously embedded into `Lp 𝕜 2 μ` with
continuous point evaluations satisfies Assumption A. -/
theorem isAssumptionA_of_separable_normedSpace {D 𝕜 V : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} (μ : Measure D)
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [TopologicalSpace.SeparableSpace V]
    (toFun : V →ₗ[𝕜] D → 𝕜) (hinj : Function.Injective toFun)
    (toLpMap : V →L[𝕜] Lp 𝕜 2 μ) (hcompat : ∀ v : V, (toLpMap v : D → 𝕜) =ᵐ[μ] toFun v)
    (heval : ∀ x : D, Continuous fun v : V ↦ toFun v x) :
    IsAssumptionA μ (toFun '' Metric.closedBall (0 : V) 1) := by
  let B : Set V := Metric.closedBall (0 : V) 1
  let e : B ≃ (toFun '' B) := Equiv.Set.imageOfInjOn toFun B hinj.injOn
  let m : MetricSpace (toFun '' B) := MetricSpace.induced e.symm e.symm.injective inferInstance
  have hf : ∀ f ∈ toFun '' B, MemLp f 2 μ := by
    rintro _ ⟨v, -, rfl⟩
    exact (Lp.memLp (toLpMap v)).ae_eq (hcompat v)
  have he_cont : @Continuous B (toFun '' B) _ m.toUniformSpace.toTopologicalSpace e :=
    @continuous_of_metric B (toFun '' B) inferInstance m.toPseudoMetricSpace e
      fun b ε hε ↦ ⟨ε, hε, fun b' hb' ↦ by
        change dist (e.symm (e b')) (e.symm (e b)) < ε
        simpa using hb'⟩
  have hB_sep : TopologicalSpace.SeparableSpace B := inferInstance
  have hm_sep :
      @TopologicalSpace.SeparableSpace (toFun '' B) m.toUniformSpace.toTopologicalSpace :=
    @separableSpace_of_surjective B (toFun '' B) _ hB_sep m.toUniformSpace.toTopologicalSpace
      e e.surjective he_cont
  have hval_cont :
      @Continuous (toFun '' B) V m.toUniformSpace.toTopologicalSpace _ (fun f ↦ (e.symm f : V)) :=
    @continuous_of_metric (toFun '' B) V m.toPseudoMetricSpace _ (fun f ↦ (e.symm f : V))
      fun _ ε hε ↦ ⟨ε, hε, fun _ hf' ↦ hf'⟩
  refine ⟨m, hf, hm_sep, ?_, ?_⟩
  · have hEq : (fun f : toFun '' B ↦ (hf f.1 f.2).toLp f.1) =
        fun f : toFun '' B ↦ toLpMap (e.symm f : V) := by
      funext f
      refine Lp.ext ?_
      have hval : toFun (e.symm f : V) = f.1 := congrArg Subtype.val (e.apply_symm_apply f)
      filter_upwards [(hf f.1 f.2).coeFn_toLp, hcompat (e.symm f : V)] with t ht1 ht2
      rw [ht1, ht2, hval]
    rw [hEq]
    exact @continuous_comp_metric (toFun '' B) V (Lp 𝕜 2 μ) m.toPseudoMetricSpace _ _
      toLpMap (fun f ↦ (e.symm f : V)) toLpMap.continuous hval_cont
  · intro x
    have hEq : (fun f : toFun '' B ↦ f.1 x) = fun f : toFun '' B ↦ toFun (e.symm f : V) x := by
      funext f
      exact congrArg (fun g : D → 𝕜 ↦ g x) (congrArg Subtype.val (e.apply_symm_apply f)).symm
    rw [hEq]
    exact @continuous_comp_metric (toFun '' B) V 𝕜 m.toPseudoMetricSpace _ _
      (fun v : V ↦ toFun v x) (fun f ↦ (e.symm f : V)) (heval x) hval_cont

/-- **Countable-class criterion for Assumption A**: every countable family `F ⊆ (D → 𝕜)` of
`MemLp · 2 μ` functions satisfies Assumption A via a discrete metric on `F`. -/
theorem isAssumptionA_of_countable {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    (μ : Measure D) {F : Set (D → 𝕜)} (hcount : F.Countable)
    (hf : ∀ f ∈ F, MemLp f 2 μ) :
    IsAssumptionA μ F := by
  have hcnt : Countable F := hcount.to_subtype
  obtain ⟨e₀, he₀⟩ := Countable.exists_injective_nat F
  let e : F → ℝ := fun f ↦ (e₀ f : ℝ)
  have he : Function.Injective e := Nat.cast_injective.comp he₀
  let m : MetricSpace F := MetricSpace.induced e he inferInstance
  have heq_of_lt {g f : F} (h : @dist F m.toDist g f < 1 / 2) : g = f := by
    have hlt : |(e₀ g : ℝ) - (e₀ f : ℝ)| < 1 / 2 := by
      have h' : dist (e g) (e f) < 1 / 2 := h
      simpa [Real.dist_eq, e] using h'
    have hle : e₀ g = e₀ f := by
      rcases lt_trichotomy (e₀ g) (e₀ f) with h1 | h1 | h1
      · have : (e₀ g : ℝ) + 1 ≤ (e₀ f : ℝ) := by exact_mod_cast h1
        linarith [abs_lt.mp hlt]
      · exact h1
      · have : (e₀ f : ℝ) + 1 ≤ (e₀ g : ℝ) := by exact_mod_cast h1
        linarith [abs_lt.mp hlt]
    exact he₀ hle
  refine ⟨m, hf,
    @TopologicalSpace.Countable.to_separableSpace F m.toUniformSpace.toTopologicalSpace hcnt,
    ?_, ?_⟩
  · refine @continuous_of_metric F (Lp 𝕜 2 μ) m.toPseudoMetricSpace _ _ fun f ε hε ↦
      ⟨1 / 2, by norm_num, fun g hg ↦ ?_⟩
    obtain rfl := heq_of_lt hg
    simpa using hε
  · intro x
    refine @continuous_of_metric F 𝕜 m.toPseudoMetricSpace _ _ fun f ε hε ↦
      ⟨1 / 2, by norm_num, fun g hg ↦ ?_⟩
    obtain rfl := heq_of_lt hg
    simpa using hε

end AssumptionA

/-! ### Positive and Negative Witnesses -/

section Witnesses

private noncomputable def unitRamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma unitRamp_nonneg (t : ℝ) : 0 ≤ unitRamp t := le_max_left 0 _

private lemma unitRamp_le_one (t : ℝ) : unitRamp t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 t)

private lemma unitRamp_one : unitRamp 1 = 1 := by simp [unitRamp]

private lemma continuous_unitRamp : Continuous unitRamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Positive uncountable witness for Assumption A: the scaled ramp family
`{t ↦ c * max 0 (min 1 t) | c ∈ [0, 1]}` satisfies Assumption A with respect to Lebesgue measure
restricted to `[0, 1]`. -/
theorem isAssumptionA_unitInterval_ramp :
    IsAssumptionA (volume.restrict (Set.Icc (0 : ℝ) 1))
      {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1} := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine isAssumptionA_of_separable_supDist (volume.restrict (Set.Icc (0 : ℝ) 1)) ?_ ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    change |c * unitRamp t| ≤ 1
    rw [abs_mul, abs_of_nonneg hc.1, abs_of_nonneg (unitRamp_nonneg t)]
    exact (mul_le_of_le_one_right hc.1 (unitRamp_le_one t)).trans hc.2
  · rintro _ ⟨c, -, rfl⟩
    exact (continuous_const.mul continuous_unitRamp).aestronglyMeasurable
  · let F : Set (ℝ → ℝ) := {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1}
    let S₀ : Set (ℝ → ℝ) := {fun t : ℝ ↦ (q : ℝ) * unitRamp t | q : ℚ} ∩ F
    refine ⟨S₀, Set.inter_subset_right, ?_, ?_⟩
    · refine Set.Countable.mono Set.inter_subset_left ?_
      exact Set.countable_range fun q : ℚ ↦ fun t : ℝ ↦ (q : ℝ) * unitRamp t
    · rintro _ ⟨c, hc, rfl⟩ ε hε
      have hex : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) - c| < ε := by
        by_cases hc1 : c = 1
        · subst hc1
          exact ⟨1, ⟨by norm_num, by norm_num⟩, by simpa using hε⟩
        · have hlt : c < min 1 (c + ε) :=
            lt_min (lt_of_le_of_ne hc.2 hc1) (lt_add_of_pos_right c hε)
          obtain ⟨q, hqc, hqlt⟩ := exists_rat_btwn hlt
          have hq0 : 0 ≤ (q : ℝ) := hc.1.trans hqc.le
          have hq1 : (q : ℝ) ≤ 1 := (hqlt.le).trans (min_le_left _ _)
          have hqce : |(q : ℝ) - c| < ε := by
            rw [abs_of_pos (sub_pos.mpr hqc)]
            linarith [hqlt.trans_le (min_le_right 1 (c + ε))]
          exact ⟨q, ⟨hq0, hq1⟩, hqce⟩
      obtain ⟨q, hqIcc, hqdist⟩ := hex
      refine ⟨fun t ↦ (q : ℝ) * unitRamp t, ⟨⟨q, rfl⟩, ⟨(q : ℝ), hqIcc, rfl⟩⟩, fun t ↦ ?_⟩
      dsimp only
      change |c * unitRamp t - (q : ℝ) * unitRamp t| < ε
      rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (unitRamp_nonneg t)]
      calc
        |(q : ℝ) - c| * unitRamp t ≤ |(q : ℝ) - c| * 1 :=
          mul_le_mul_of_nonneg_left (unitRamp_le_one t) (abs_nonneg _)
        _ < ε := by simpa using hqdist

end Witnesses

end Function

namespace MeasureTheory

/-- The $1$-st extended sampling number of the unit-interval ramp class vanishes. -/
theorem samplingNumberE_unitInterval_ramp_one :
    samplingNumberE ℝ (volume.restrict (Set.Icc (0 : ℝ) 1))
      {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1} 1 = 0 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hramp : MemLp Function.unitRamp 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MemLp.of_bound Function.continuous_unitRamp.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Function.unitRamp_nonneg t)]
        exact Function.unitRamp_le_one t)
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let φ : Fin 1 → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ hramp.toLp Function.unitRamp
  refine eq_bot_iff.mpr ((samplingNumberE_le_samplingErrorAtE ℝ _ _ x φ).trans_eq ?_)
  rw [samplingErrorAtE_def]
  refine iSup_eq_bot.mpr ?_
  rintro ⟨_, c, _, rfl⟩
  have happrox : samplingApprox x φ (fun t ↦ c * Function.unitRamp t) =
      (hramp.const_smul c).toLp (c • Function.unitRamp) := by
    simp only [samplingApprox, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, x, φ, Function.unitRamp_one, mul_one]
    exact (MemLp.toLp_const_smul c hramp).symm
  change eLpNorm (fun t ↦ c * Function.unitRamp t -
      (samplingApprox x φ (fun t ↦ c * Function.unitRamp t) : ℝ → ℝ) t)
      2 (volume.restrict (Set.Icc (0 : ℝ) 1)) = 0
  rw [happrox]
  refine (eLpNorm_eq_zero_iff (by simp)).mpr ?_
  filter_upwards [(hramp.const_smul c).coeFn_toLp] with t ht
  simp [ht, smul_eq_mul]

/-- The $0$-th extended sampling number of the unit-interval ramp class is strictly positive. -/
theorem samplingNumberE_unitInterval_ramp_zero_pos :
    0 < samplingNumberE ℝ (volume.restrict (Set.Icc (0 : ℝ) 1))
      {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1} 0 := by
  rw [samplingNumberE_zero]
  have hramp_mem :
      Function.unitRamp ∈ {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1} :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by ext t; simp [Function.unitRamp]⟩
  refine lt_of_lt_of_le ?_
    (le_iSup (fun f : {fun t : ℝ ↦ c * max 0 (min 1 t) | c ∈ Set.Icc (0 : ℝ) 1} ↦
      eLpNorm f.1 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ⟨Function.unitRamp, hramp_mem⟩)
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), Function.unitRamp t = 0 :=
    (eLpNorm_eq_zero_iff (by simp)).mp hzero
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  have hIoc : volume (Set.Ioc (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun _ ht ↦ fun h ↦
      (lt_max_of_lt_right (lt_min zero_lt_one ht.1)).ne' (h ⟨ht.1.le, ht.2⟩)) hae
  simp [Real.volume_Ioc] at hIoc

end MeasureTheory

namespace Function

open MeasureTheory

/-- Every singleton indicator `Set.indicator {x} (fun _ ↦ (1 : ℝ))` lies in `L²(volume)`. -/
theorem memLp_singletonIndicators :
    ∀ f ∈ {Set.indicator {x} (fun _ ↦ (1 : ℝ)) | x : ℝ}, MemLp f 2 (volume : Measure ℝ) := by
  rintro _ ⟨x, rfl⟩
  have hae : Set.indicator ({x} : Set ℝ) (fun _ ↦ (1 : ℝ)) =ᵐ[volume] (0 : ℝ → ℝ) := by
    refine Filter.EventuallyEq.symm ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton x)
    by_contra hnot
    exact ht (by simp [hnot])
  exact (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume).ae_eq hae.symm

/-- Negative witness for Assumption A: the uncountable family of singleton indicators on `ℝ`
satisfies `MemLp f 2 volume` for every member, yet fails Assumption A because continuity of all
point evaluations forces every singleton to be open, contradicting separability of an uncountable
set. -/
theorem not_isAssumptionA_singletonIndicators :
    ¬ IsAssumptionA (volume : Measure ℝ)
        {Set.indicator {x} (fun _ ↦ (1 : ℝ)) | x : ℝ} := by
  rintro ⟨m, _, hsep, _, heval⟩
  let F : Set (ℝ → ℝ) := {Set.indicator {x} (fun _ ↦ (1 : ℝ)) | x : ℝ}
  let g : ℝ → F := fun x ↦ ⟨Set.indicator {x} (fun _ ↦ (1 : ℝ)), ⟨x, rfl⟩⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hval : (g x).1 x = (g y).1 x := congrArg (fun f : F ↦ f.1 x) hxy
    by_contra hne
    simp [g, hne] at hval
  have hdisc : @DiscreteTopology F m.toUniformSpace.toTopologicalSpace := by
    refine (@discreteTopology_iff_isOpen_singleton F m.toUniformSpace.toTopologicalSpace).mpr
      fun f ↦ ?_
    obtain ⟨x, hx⟩ := f.2
    have hpre : (fun h : F ↦ h.1 x) ⁻¹' Set.Ioi (1 / 2 : ℝ) = {f} := by
      ext h
      obtain ⟨y, hy⟩ := h.2
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hgt
        have hxy : y = x := by
          by_contra hne
          have h0 : h.1 x = 0 := by simp [← hy, Ne.symm hne]
          linarith
        subst hxy
        exact Subtype.ext (hy.symm.trans hx)
      · intro hf
        subst hf
        simp [← hx]
        norm_num
    rw [← hpre]
    exact @IsOpen.preimage F ℝ m.toUniformSpace.toTopologicalSpace _ (fun h : F ↦ h.1 x) (heval x)
      (Set.Ioi (1 / 2 : ℝ)) isOpen_Ioi
  have hcnt : Countable F :=
    (@TopologicalSpace.separableSpace_iff_countable F m.toUniformSpace.toTopologicalSpace
      hdisc).mp hsep
  have hR : Countable ℝ := hg_inj.countable
  exact not_countable hR

end Function

