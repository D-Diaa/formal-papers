module

public import PaperLib.Probability.PointProcess.MehlerCoupling

import PaperLib.Dynamics.Ergodic.PoissonChaos
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Real Poisson Wick Density and Product $L^p$ Rectangle Approximation

Proves finite rectangle linear-combination approximation in `L²(μ₁.prod μ₂)` and
`L¹(μ₁.prod μ₂)`, `AEStronglyMeasurable` slice measurability in `Lp ℝ 2 μ₂` for functions in
`L²(μ₁.prod μ₂)`, density of the real span of `PaperLib.ProbabilityTheory.realWickFun` in
`Lp ℝ 2 Λ.poissonLaw`, and explicit finite linear-combination approximation by real Poisson Wick
exponentials in `L²(Λ.poissonLaw)` and `L¹(ν.prod Λ.poissonLaw)` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product $L^p$ Rectangle Approximation and Slice Measurability -/

section ProductApprox

private def IsRectCombIn {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (U₁ : Set α₁) (U₂ : Set α₂)
    (g : α₁ × α₂ → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (A : Fin k → Set α₁) (B : Fin k → Set α₂),
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ₁ (A i) < ⊤ ∧ μ₂ (B i) < ⊤ ∧
      A i ⊆ U₁ ∧ B i ⊆ U₂) ∧
    g = fun q ↦ ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2

private lemma isRectCombIn_zero {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (U₁ : Set α₁) (U₂ : Set α₂) :
    IsRectCombIn μ₁ μ₂ U₁ U₂ 0 :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, by ext q; simp⟩

private lemma isRectCombIn_single {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    (c : ℝ) {A₀ : Set α₁} {B₀ : Set α₂} (hA : MeasurableSet A₀) (hB : MeasurableSet B₀)
    (hAfin : μ₁ A₀ < ⊤) (hBfin : μ₂ B₀ < ⊤) (hAU : A₀ ⊆ U₁) (hBU : B₀ ⊆ U₂) :
    IsRectCombIn μ₁ μ₂ U₁ U₂
      (fun q : α₁ × α₂ ↦ c * A₀.indicator 1 q.1 * B₀.indicator 1 q.2) :=
  ⟨1, fun _ ↦ c, fun _ ↦ A₀, fun _ ↦ B₀,
    fun _ ↦ ⟨hA, hB, hAfin, hBfin, hAU, hBU⟩, by ext q; simp⟩

private lemma isRectCombIn_smul {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    (a : ℝ) {g : α₁ × α₂ → ℝ} (hg : IsRectCombIn μ₁ μ₂ U₁ U₂ g) :
    IsRectCombIn μ₁ μ₂ U₁ U₂ (fun q ↦ a * g q) := by
  rcases hg with ⟨k, c, A, B, hAB, rfl⟩
  refine ⟨k, fun i ↦ a * c i, A, B, hAB, ?_⟩
  ext q; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isRectCombIn_add {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    {g₁ g₂ : α₁ × α₂ → ℝ} (h₁ : IsRectCombIn μ₁ μ₂ U₁ U₂ g₁)
    (h₂ : IsRectCombIn μ₁ μ₂ U₁ U₂ g₂) :
    IsRectCombIn μ₁ μ₂ U₁ U₂ (g₁ + g₂) := by
  rcases h₁ with ⟨k₁, c₁, A₁, B₁, hAB₁, rfl⟩
  rcases h₂ with ⟨k₂, c₂, A₂, B₂, hAB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.addCases c₁ c₂, Fin.addCases A₁ A₂, Fin.addCases B₁ B₂, ?_, ?_⟩
  · refine Fin.addCases (motive := fun i ↦ MeasurableSet _ ∧ MeasurableSet _ ∧
        μ₁ _ < ⊤ ∧ μ₂ _ < ⊤ ∧ _ ⊆ U₁ ∧ _ ⊆ U₂)
      (fun i ↦ by simpa using hAB₁ i) (fun j ↦ by simpa using hAB₂ j)
  · ext q; simp only [Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

private lemma isRectCombIn_sub {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    {g₁ g₂ : α₁ × α₂ → ℝ} (h₁ : IsRectCombIn μ₁ μ₂ U₁ U₂ g₁)
    (h₂ : IsRectCombIn μ₁ μ₂ U₁ U₂ g₂) :
    IsRectCombIn μ₁ μ₂ U₁ U₂ (g₁ - g₂) := by
  have hneg : IsRectCombIn μ₁ μ₂ U₁ U₂ (-g₂) := by
    convert isRectCombIn_smul (-1) h₂ using 1
    ext q; simp
  simpa only [sub_eq_add_neg] using isRectCombIn_add h₁ hneg

private lemma isRectCombIn_finsetSum {α₁ α₂ ι : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    (s : Finset ι) {g : ι → α₁ × α₂ → ℝ} (hg : ∀ i ∈ s, IsRectCombIn μ₁ μ₂ U₁ U₂ (g i)) :
    IsRectCombIn μ₁ μ₂ U₁ U₂ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRectCombIn_zero μ₁ μ₂ U₁ U₂
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isRectCombIn_add (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma isRectCombIn_eq_zero_of_notMem {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} {U₁ : Set α₁} {U₂ : Set α₂}
    {g : α₁ × α₂ → ℝ} (hg : IsRectCombIn μ₁ μ₂ U₁ U₂ g) {q : α₁ × α₂}
    (hq : q ∉ U₁ ×ˢ U₂) : g q = 0 := by
  rcases hg with ⟨k, c, A, B, hAB, rfl⟩
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : q.1 ∈ U₁
  · have h2 : q.2 ∉ U₂ := fun h2 ↦ hq ⟨h1, h2⟩
    have hB : q.2 ∉ B i := fun hB ↦ h2 ((hAB i).2.2.2.2.2 hB)
    simp [Set.indicator_of_notMem hB]
  · have hA : q.1 ∉ A i := fun hA ↦ h1 ((hAB i).2.2.2.2.1 hA)
    simp [Set.indicator_of_notMem hA]

private lemma eLpNorm_iUnion_sub_approx_restrict {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {U₁ : Set α₁} {U₂ : Set α₂} (hU₁fin : μ₁ U₁ < ⊤) (hU₂fin : μ₂ U₂ < ⊤)
    (f : ℕ → Set (α₁ × α₂)) (hdisj : Pairwise (Disjoint on f)) (hf : ∀ n, MeasurableSet (f n))
    (ih : ∀ n (ε : ℝ), 0 < ε → ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ U₁ U₂ g ∧
      eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g) p
        ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ U₁ U₂ g ∧
      eLpNorm ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) - g) p
        ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) < ENNReal.ofReal ε := by
  let ν : Measure (α₁ × α₂) := (μ₁.restrict U₁).prod (μ₂.restrict U₂)
  have hν_fin1 : IsFiniteMeasure (μ₁.restrict U₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU₁fin⟩
  have hν_fin2 : IsFiniteMeasure (μ₂.restrict U₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU₂fin⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let tail : ℕ → Set (α₁ × α₂) := fun N ↦ ⋃ n ≥ N, f n
  have htail_meas : ∀ N, MeasurableSet (tail N) :=
    fun N ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hf _
  have htail_anti : Antitone tail := fun M N hMN q hq ↦ by
    simp only [tail, mem_iUnion, exists_prop] at hq ⊢
    rcases hq with ⟨n, hn, hqn⟩
    exact ⟨n, hMN.trans hn, hqn⟩
  have htail_inter : (⋂ N, tail N) = ∅ := by
    ext q; simp only [mem_iInter, tail, mem_iUnion, exists_prop, mem_empty_iff_false,
      iff_false, not_forall, not_exists, not_and]
    by_cases hq : ∃ n, q ∈ f n
    · rcases hq with ⟨n₀, hqn₀⟩
      refine ⟨n₀ + 1, fun n hn hqn ↦ ?_⟩
      have hne : n ≠ n₀ := (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hn).ne'
      exact Set.disjoint_left.mp (hdisj hne) hqn hqn₀
    · push Not at hq
      exact ⟨0, fun n _ ↦ hq n⟩
  have hmeas_tendsto : Tendsto (fun N ↦ ν (tail N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun N ↦ (htail_meas N).nullMeasurableSet)
      htail_anti ⟨0, measure_ne_top ν _⟩
    rwa [htail_inter, measure_empty] at ht
  have hrpow_tendsto : Tendsto (fun N ↦ (ν (tail N)) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ℝ≥0∞ ↦ x ^ (1 / p.toReal) :=
      ENNReal.continuous_rpow_const
    have h0 := (hcont.tendsto 0).comp hmeas_tendsto
    exact (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_real)) ▸ h0
  obtain ⟨N, hN⟩ := (hrpow_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (half_pos hε)))).exists
  have hsub_tail : (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) -
      ∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) =
      (tail N).indicator (fun _ ↦ (1 : ℝ)) := by
    ext q
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hq : ∃ n, q ∈ f n
    · rcases hq with ⟨n₀, hqn₀⟩
      have hqU : q ∈ ⋃ n, f n := mem_iUnion.mpr ⟨n₀, hqn₀⟩
      have hnot : ∀ n, n ≠ n₀ → q ∉ f n :=
        fun n hne hqn ↦ Set.disjoint_left.mp (hdisj hne) hqn hqn₀
      rw [indicator_of_mem hqU]
      by_cases hn₀ : n₀ < N
      · have hsum : (∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) q) = 1 := by
          rw [Finset.sum_eq_single n₀
            (fun n _ hne ↦ indicator_of_notMem (hnot n hne) _)
            (fun hm ↦ absurd (Finset.mem_range.mpr hn₀) hm), indicator_of_mem hqn₀]
        have hnt : q ∉ tail N := by
          simp only [tail, mem_iUnion, exists_prop, not_exists, not_and]
          intro n hn hqn
          exact hnot n (Nat.lt_of_lt_of_le hn₀ hn).ne' hqn
        rw [hsum, sub_self, indicator_of_notMem hnt]
      · have hNle : N ≤ n₀ := Nat.le_of_not_lt hn₀
        have hsum : (∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ)) q) = 0 :=
          Finset.sum_eq_zero fun n hn ↦
            indicator_of_notMem (hnot n (Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) hNle).ne) _
        have hqt : q ∈ tail N := mem_iUnion.mpr ⟨n₀, mem_iUnion.mpr ⟨hNle, hqn₀⟩⟩
        rw [hsum, sub_zero, indicator_of_mem hqt]
    · push Not at hq
      have hqU : q ∉ ⋃ n, f n := by simpa using hq
      have hqt : q ∉ tail N := by
        simp only [tail, mem_iUnion, exists_prop, not_exists, not_and]
        intro n _; exact hq n
      rw [indicator_of_notMem hqU, Finset.sum_eq_zero (fun n _ ↦ indicator_of_notMem (hq n) _),
        sub_zero, indicator_of_notMem hqt]
  have hterm_approx : ∀ n : Fin N, ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ U₁ U₂ g ∧
      eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g) p ν <
        ENNReal.ofReal (ε / (2 * (N + 1))) := fun n ↦
    ih n (ε / (2 * (N + 1))) (div_pos hε (by positivity))
  choose g_seq hg_rc hg_err using hterm_approx
  let g : α₁ × α₂ → ℝ := ∑ n : Fin N, g_seq n
  refine ⟨g, isRectCombIn_finsetSum Finset.univ fun n _ ↦ hg_rc n, ?_⟩
  have hsplit : (⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) - g =
      ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) -
        ∑ n ∈ Finset.range N, (f n).indicator (fun _ ↦ (1 : ℝ))) +
      ∑ n : Fin N, ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) := by
    ext q
    simp only [g, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Fin.sum_univ_eq_sum_range
      (fun n ↦ (f n).indicator (fun _ ↦ (1 : ℝ)) q), Finset.sum_sub_distrib]
    ring
  have hsum_tri : eLpNorm (∑ n : Fin N, ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n)) p ν ≤
      ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν :=
    eLpNorm_sum_le hp1
  have htri : eLpNorm ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) - g) p ν ≤
      eLpNorm ((tail N).indicator (fun _ ↦ (1 : ℝ))) p ν +
        ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν := by
    rw [hsplit, ← hsub_tail]
    exact (eLpNorm_add_le hp1).trans (add_le_add le_rfl hsum_tri)
  have htail_lt : eLpNorm ((tail N).indicator (fun _ ↦ (1 : ℝ))) p ν < ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_indicator_const (htail_meas N).nullMeasurableSet hp0 hp_top]
    simpa using hN
  have hsum_le : ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν ≤
      ENNReal.ofReal (ε / 2) := by
    have hlt : ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν ≤
        (N : ℝ≥0∞) * ENNReal.ofReal (ε / (2 * (N + 1))) := by
      calc ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν
          ≤ ∑ _n : Fin N, ENNReal.ofReal (ε / (2 * (N + 1))) :=
            Finset.sum_le_sum fun n _ ↦ (hg_err n).le
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (ε / (2 * (N + 1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    refine hlt.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    have hN1 : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) = (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by
          field_simp
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hN1 (half_pos hε).le
      _ = ε / 2 := mul_one _
  calc eLpNorm ((⋃ n, f n).indicator (fun _ ↦ (1 : ℝ)) - g) p ν
      ≤ eLpNorm ((tail N).indicator (fun _ ↦ (1 : ℝ))) p ν +
          ∑ n : Fin N, eLpNorm ((f n).indicator (fun _ ↦ (1 : ℝ)) - g_seq n) p ν := htri
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_of_lt (lt_of_le_of_lt hsum_le ENNReal.ofReal_lt_top)) htail_lt hsum_le
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private lemma eLpNorm_indicator_sub_approx_restrict {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {U₁ : Set α₁} {U₂ : Set α₂} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    (hU₁fin : μ₁ U₁ < ⊤) (hU₂fin : μ₂ U₂ < ⊤)
    {T : Set (α₁ × α₂)} (hT : MeasurableSet T) {η : ℝ} (hη : 0 < η) :
    ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ U₁ U₂ g ∧
      eLpNorm (T.indicator (fun _ ↦ (1 : ℝ)) - g) p
        ((μ₁.restrict U₁).prod (μ₂.restrict U₂)) < ENNReal.ofReal η := by
  let ν : Measure (α₁ × α₂) := (μ₁.restrict U₁).prod (μ₂.restrict U₂)
  let P : Set (α₁ × α₂) → Prop := fun S ↦
    ∀ ε : ℝ, 0 < ε → ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ U₁ U₂ g ∧
      eLpNorm (S.indicator (fun _ ↦ (1 : ℝ)) - g) p ν < ENNReal.ofReal ε
  have hP : P T := by
    induction T, hT using MeasurableSpace.induction_on_inter generateFrom_prod.symm
        isPiSystem_prod with
    | empty =>
      intro ε hε
      refine ⟨0, isRectCombIn_zero μ₁ μ₂ U₁ U₂, ?_⟩
      simp [ENNReal.ofReal_pos.mpr hε]
    | basic S hS =>
      rcases hS with ⟨A₀, hA₀, B₀, hB₀, rfl⟩
      intro ε hε
      refine ⟨fun q ↦ 1 * (A₀ ∩ U₁).indicator 1 q.1 * (B₀ ∩ U₂).indicator 1 q.2,
        isRectCombIn_single 1 (hA₀.inter hU₁) (hB₀.inter hU₂)
          ((measure_mono Set.inter_subset_right).trans_lt hU₁fin)
          ((measure_mono Set.inter_subset_right).trans_lt hU₂fin)
          Set.inter_subset_right Set.inter_subset_right, ?_⟩
      have hae : (A₀ ×ˢ B₀).indicator (fun _ ↦ (1 : ℝ)) -
          (fun q : α₁ × α₂ ↦ 1 * (A₀ ∩ U₁).indicator 1 q.1 * (B₀ ∩ U₂).indicator 1 q.2)
          =ᵐ[ν] 0 := by
        dsimp only [ν]; rw [Measure.prod_restrict]
        refine ae_restrict_of_forall_mem (hU₁.prod hU₂) fun q hq ↦ ?_
        simp only [Pi.sub_apply, Pi.zero_apply, one_mul, sub_eq_zero]
        by_cases hqA : q.1 ∈ A₀ <;> by_cases hqB : q.2 ∈ B₀ <;>
          simp [hqA, hqB, hq.1, hq.2]
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
      exact ENNReal.ofReal_pos.mpr hε
    | compl S _ ih =>
      intro ε hε
      obtain ⟨g, hg_rc, hg_lt⟩ := ih ε hε
      refine ⟨(fun q ↦ 1 * U₁.indicator 1 q.1 * U₂.indicator 1 q.2) - g,
        isRectCombIn_sub (isRectCombIn_single 1 hU₁ hU₂ hU₁fin hU₂fin Subset.rfl Subset.rfl)
          hg_rc, ?_⟩
      have hae : Sᶜ.indicator (fun _ ↦ (1 : ℝ)) -
          ((fun q : α₁ × α₂ ↦ 1 * U₁.indicator 1 q.1 * U₂.indicator 1 q.2) - g)
          =ᵐ[ν] -(S.indicator (fun _ ↦ (1 : ℝ)) - g) := by
        dsimp only [ν]; rw [Measure.prod_restrict]
        refine ae_restrict_of_forall_mem (hU₁.prod hU₂) fun q hq ↦ ?_
        simp only [Pi.sub_apply, Pi.neg_apply, one_mul, indicator_of_mem hq.1,
          indicator_of_mem hq.2, Pi.one_apply, mul_one]
        by_cases hqS : q ∈ S <;> simp [hqS]
      rw [eLpNorm_congr_ae hae, eLpNorm_neg]
      exact hg_lt
    | iUnion f hdisj hf ih =>
      intro ε hε
      exact eLpNorm_iUnion_sub_approx_restrict hp1 hp_top hU₁fin hU₂fin f hdisj hf ih hε
  exact hP η hη

private lemma eLpNorm_indicator_approx_prod {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {S : Set (α₁ × α₂)} (hS : MeasurableSet S) (hSfin : (μ₁.prod μ₂) S < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ univ univ g ∧
      eLpNorm (S.indicator (fun _ ↦ (1 : ℝ)) - g) p (μ₁.prod μ₂) < ENNReal.ofReal ε := by
  let E : ℕ → Set (α₁ × α₂) := fun m ↦ spanningSets μ₁ m ×ˢ spanningSets μ₂ m
  have hE_meas : ∀ m, MeasurableSet (E m) :=
    fun m ↦ (measurableSet_spanningSets μ₁ m).prod (measurableSet_spanningSets μ₂ m)
  have hE_mono : Monotone E := fun m n hmn ↦
    Set.prod_mono (monotone_spanningSets μ₁ hmn) (monotone_spanningSets μ₂ hmn)
  have hE_union : (⋃ m, E m) = univ := by
    ext q; simp only [E, mem_iUnion, mem_prod, mem_univ, iff_true]
    obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp (iUnion_spanningSets μ₁ ▸ mem_univ q.1)
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp (iUnion_spanningSets μ₂ ▸ mem_univ q.2)
    exact ⟨max m₁ m₂, monotone_spanningSets μ₁ (le_max_left _ _) hm₁,
      monotone_spanningSets μ₂ (le_max_right _ _) hm₂⟩
  have hdiff_anti : Antitone (fun m ↦ S \ E m) :=
    fun m n hmn ↦ Set.sdiff_subset_sdiff_right (hE_mono hmn)
  have hdiff_inter : (⋂ m, S \ E m) = ∅ := by
    ext q; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall,
      not_and, not_not]
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hE_union ▸ mem_univ q)
    exact ⟨m, fun _ ↦ hm⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hmeas_tendsto : Tendsto (fun m ↦ (μ₁.prod μ₂) (S \ E m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (hS.diff (hE_meas m)).nullMeasurableSet) hdiff_anti
      ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hSfin).ne⟩
    rwa [hdiff_inter, measure_empty] at ht
  have hrpow_tendsto : Tendsto (fun m ↦ ((μ₁.prod μ₂) (S \ E m)) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ℝ≥0∞ ↦ x ^ (1 / p.toReal) :=
      ENNReal.continuous_rpow_const
    have h0 := (hcont.tendsto 0).comp hmeas_tendsto
    exact (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_real)) ▸ h0
  obtain ⟨m, hm⟩ := (hrpow_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (half_pos hε)))).exists
  obtain ⟨g, hg_rc, hg_err⟩ := eLpNorm_indicator_sub_approx_restrict hp1 hp_top
    (measurableSet_spanningSets μ₁ m) (measurableSet_spanningSets μ₂ m)
    (measure_spanningSets_lt_top μ₁ m) (measure_spanningSets_lt_top μ₂ m) hS (half_pos hε)
  rcases hg_rc with ⟨k, c, A, B, hAB, rfl⟩
  have hg_rc' : IsRectCombIn μ₁ μ₂ univ univ
      (fun q ↦ ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2) :=
    ⟨k, c, A, B, fun i ↦ ⟨(hAB i).1, (hAB i).2.1, (hAB i).2.2.1, (hAB i).2.2.2.1,
      subset_univ _, subset_univ _⟩, rfl⟩
  have hg_sub_rc : IsRectCombIn μ₁ μ₂ (spanningSets μ₁ m) (spanningSets μ₂ m)
      (fun q ↦ ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2) :=
    ⟨k, c, A, B, hAB, rfl⟩
  refine ⟨_, hg_rc', ?_⟩
  let g_fn : α₁ × α₂ → ℝ := fun q ↦ ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2
  have hsplit : S.indicator (fun _ ↦ (1 : ℝ)) - g_fn =
      (S \ E m).indicator (fun _ ↦ (1 : ℝ)) +
        (E m).indicator (S.indicator (fun _ ↦ (1 : ℝ)) - g_fn) := by
    ext q
    by_cases hqE : q ∈ E m
    · simp [hqE]
    · simp only [Pi.sub_apply, Pi.add_apply, indicator_of_notMem hqE, add_zero]
      have h0 : g_fn q = 0 := isRectCombIn_eq_zero_of_notMem hg_sub_rc hqE
      rw [h0, sub_zero]
      by_cases hqS : q ∈ S <;> simp [hqS, hqE]
  have htri : eLpNorm (S.indicator (fun _ ↦ (1 : ℝ)) - g_fn) p (μ₁.prod μ₂) ≤
      eLpNorm ((S \ E m).indicator (fun _ ↦ (1 : ℝ))) p (μ₁.prod μ₂) +
        eLpNorm ((E m).indicator (S.indicator (fun _ ↦ (1 : ℝ)) - g_fn)) p (μ₁.prod μ₂) := by
    conv_lhs => rw [hsplit]
    exact eLpNorm_add_le hp1
  have h1 : eLpNorm ((S \ E m).indicator (fun _ ↦ (1 : ℝ))) p (μ₁.prod μ₂) <
      ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_indicator_const (hS.diff (hE_meas m)).nullMeasurableSet hp0 hp_top]
    simpa using hm
  have h2 : eLpNorm ((E m).indicator (S.indicator (fun _ ↦ (1 : ℝ)) - g_fn)) p (μ₁.prod μ₂) <
      ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hE_meas m).nullMeasurableSet,
      ← Measure.prod_restrict]
    exact hg_err
  exact htri.trans_lt (by
    calc eLpNorm ((S \ E m).indicator (fun _ ↦ (1 : ℝ))) p (μ₁.prod μ₂) +
          eLpNorm ((E m).indicator (S.indicator (fun _ ↦ (1 : ℝ)) - g_fn)) p (μ₁.prod μ₂)
        < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])

private lemma eLpNorm_indicatorConst_sub_rectComb_lt {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (c : ℝ) {S : Set (α₁ × α₂)}
    (hS : MeasurableSet S) (hμS : (μ₁.prod μ₂) S < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ univ univ g ∧
      eLpNorm (((Lp.simpleFunc.indicatorConst p hS hμS.ne c : Lp ℝ p (μ₁.prod μ₂)) :
        α₁ × α₂ → ℝ) - g) p (μ₁.prod μ₂) < ENNReal.ofReal δ := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨0, isRectCombIn_zero μ₁ μ₂ univ univ, ?_⟩
    have hae : ((Lp.simpleFunc.indicatorConst p hS hμS.ne (0 : ℝ) : Lp ℝ p (μ₁.prod μ₂)) :
          α₁ × α₂ → ℝ) - 0 =ᵐ[μ₁.prod μ₂] 0 := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := p) (hs := hS) (hμs := hμS.ne)
        (c := (0 : ℝ))] with q hq
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, hq]
      simp
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact ENNReal.ofReal_pos.mpr hδ
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨g₀, hg₀_rc, hg₀_err⟩ :=
      eLpNorm_indicator_approx_prod hp1 hp_top hS hμS (div_pos hδ hc_pos)
    refine ⟨fun q ↦ c * g₀ q, isRectCombIn_smul c hg₀_rc, ?_⟩
    have hae : ((Lp.simpleFunc.indicatorConst p hS hμS.ne c : Lp ℝ p (μ₁.prod μ₂)) :
          α₁ × α₂ → ℝ) - (fun q ↦ c * g₀ q) =ᵐ[μ₁.prod μ₂]
        c • (S.indicator (fun _ ↦ (1 : ℝ)) - g₀) := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := p) (hs := hS) (hμs := hμS.ne)
        (c := c)] with q hq
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq]
      by_cases hqS : q ∈ S <;> simp [hqS, mul_sub]
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |c| * eLpNorm (S.indicator (fun _ ↦ (1 : ℝ)) - g₀) p (μ₁.prod μ₂)
        < ENNReal.ofReal |c| * ENNReal.ofReal (δ / |c|) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_lt_top.ne
            hg₀_err
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ δ hc_pos.ne']

private lemma eLpNorm_lp_add_sub_rectComb_lt {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ : Measure (α₁ × α₂)} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {s₁ s₂ : Lp ℝ p μ} {g₁ g₂ : α₁ × α₂ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h₁ : eLpNorm ((s₁ : α₁ × α₂ → ℝ) - g₁) p μ < ENNReal.ofReal (δ / 2))
    (h₂ : eLpNorm ((s₂ : α₁ × α₂ → ℝ) - g₂) p μ < ENNReal.ofReal (δ / 2)) :
    eLpNorm (((s₁ + s₂ : Lp ℝ p μ) : α₁ × α₂ → ℝ) - (g₁ + g₂)) p μ < ENNReal.ofReal δ := by
  have hae : (((s₁ + s₂ : Lp ℝ p μ) : α₁ × α₂ → ℝ) - (g₁ + g₂)) =ᵐ[μ]
      ((s₁ : α₁ × α₂ → ℝ) - g₁) + ((s₂ : α₁ × α₂ → ℝ) - g₂) := by
    filter_upwards [Lp.coeFn_add s₁ s₂] with q hq
    simp only [Pi.sub_apply, Pi.add_apply, hq]; ring
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le hp1).trans_lt ?_
  calc eLpNorm ((s₁ : α₁ × α₂ → ℝ) - g₁) p μ + eLpNorm ((s₂ : α₁ × α₂ → ℝ) - g₂) p μ
      < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add h₁ h₂
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

private lemma eLpNorm_simpleFunc_sub_rectComb_lt {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (sf : Lp.simpleFunc ℝ p (μ₁.prod μ₂)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : α₁ × α₂ → ℝ, IsRectCombIn μ₁ μ₂ univ univ g ∧
      eLpNorm (((sf : Lp ℝ p (μ₁.prod μ₂)) : α₁ × α₂ → ℝ) - g) p (μ₁.prod μ₂) <
        ENNReal.ofReal δ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  induction sf using Lp.simpleFunc.induction hp0 hp_top generalizing δ with
  | @indicatorConst c S hS hμS =>
    exact eLpNorm_indicatorConst_sub_rectComb_lt hp1 hp_top c hS hμS hδ
  | @add f₁ f₂ hf₁ hf₂ _ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁_rc, hg₁_err⟩ := ih₁ (half_pos hδ)
    obtain ⟨g₂, hg₂_rc, hg₂_err⟩ := ih₂ (half_pos hδ)
    refine ⟨g₁ + g₂, isRectCombIn_add hg₁_rc hg₂_rc, ?_⟩
    rw [AddSubgroup.coe_add]
    exact eLpNorm_lp_add_sub_rectComb_lt hp1 hδ hg₁_err hg₂_err

private lemma eLpNorm_memLp_sub_simpleFunc_lt {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ : Measure (α₁ × α₂)} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : α₁ × α₂ → ℝ} (hf : MemLp f p μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Lp.simpleFunc ℝ p μ,
      eLpNorm (f - ⇑(s : Lp ℝ p μ)) p μ < ENNReal.ofReal δ := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hdr := (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) hp_top).closure_range
  have hmem : hf.toLp f ∈ closure (Set.range ((↑) : Lp.simpleFunc ℝ p μ → Lp ℝ p μ)) := by
    rw [hdr]; exact Set.mem_univ _
  obtain ⟨_, ⟨s, rfl⟩, hs_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  refine ⟨s, ?_⟩
  let fLp : Lp ℝ p μ := hf.toLp f
  let sLp : Lp ℝ p μ := (s : Lp ℝ p μ)
  have hae : f - ⇑sLp =ᵐ[μ] ⇑fLp - ⇑sLp := by
    filter_upwards [hf.coeFn_toLp] with q hq
    simp [fLp, hq]
  rw [eLpNorm_congr_ae hae]
  change eLpNorm (⇑fLp - ⇑sLp) p μ < ENNReal.ofReal δ
  rw [Lp.dist_def] at hs_dist
  have hlt_top : eLpNorm (⇑fLp - ⇑sLp) p μ ≠ ⊤ :=
    ((Lp.memLp fLp).sub (Lp.memLp sLp)).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hlt_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hs_dist

private lemma memLp_prod_rectangle_approx {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {f : α₁ → α₂ → ℝ}
    (hf : MemLp (Function.uncurry f) p (μ₁.prod μ₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (A : Fin k → Set α₁) (B : Fin k → Set α₂),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ₁ (A i) < ⊤ ∧ μ₂ (B i) < ⊤) ∧
      eLpNorm (fun q : α₁ × α₂ ↦ f q.1 q.2 -
        ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2) p (μ₁.prod μ₂) <
        ENNReal.ofReal ε := by
  obtain ⟨s, hs_err⟩ := eLpNorm_memLp_sub_simpleFunc_lt hp1 hp_top hf (half_pos hε)
  obtain ⟨g, hg_rc, hg_err⟩ := eLpNorm_simpleFunc_sub_rectComb_lt hp1 hp_top s (half_pos hε)
  rcases hg_rc with ⟨k, c, A, B, hAB, rfl⟩
  refine ⟨k, c, A, B, fun i ↦ ⟨(hAB i).1, (hAB i).2.1, (hAB i).2.2.1, (hAB i).2.2.2.1⟩, ?_⟩
  let g_fn : α₁ × α₂ → ℝ := fun q ↦ ∑ i : Fin k, c i * (A i).indicator 1 q.1 * (B i).indicator 1 q.2
  have hsplit : (fun q : α₁ × α₂ ↦ f q.1 q.2 - g_fn q) =
      (Function.uncurry f - ⇑(s : Lp ℝ p (μ₁.prod μ₂))) +
      (⇑(s : Lp ℝ p (μ₁.prod μ₂)) - g_fn) := by
    ext q; simp [Function.uncurry, g_fn]
  change eLpNorm (fun q : α₁ × α₂ ↦ f q.1 q.2 - g_fn q) p (μ₁.prod μ₂) < ENNReal.ofReal ε
  rw [hsplit]
  refine (eLpNorm_add_le hp1).trans_lt ?_
  calc eLpNorm (Function.uncurry f - ⇑(s : Lp ℝ p (μ₁.prod μ₂))) p (μ₁.prod μ₂) +
        eLpNorm (⇑(s : Lp ℝ p (μ₁.prod μ₂)) - g_fn) p (μ₁.prod μ₂)
      < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hs_err hg_err
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Finite rectangle linear-combination approximation in `L²(μ₁.prod μ₂)`. -/
theorem memLp_two_prod_rectangle_approx {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : α₁ → α₂ → ℝ} (hf : MemLp (Function.uncurry f) 2 (μ₁.prod μ₂))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (A : Fin k → Set α₁) (B : Fin k → Set α₂),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ₁ (A i) < ⊤ ∧ μ₂ (B i) < ⊤) ∧
      eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 -
        ∑ i : Fin k, c i * (A i).indicator 1 p.1 * (B i).indicator 1 p.2) 2 (μ₁.prod μ₂) <
        ENNReal.ofReal ε :=
  memLp_prod_rectangle_approx one_le_two ENNReal.ofNat_ne_top hf hε

/-- Finite rectangle linear-combination approximation in `L¹(μ₁.prod μ₂)`. -/
theorem memLp_one_prod_rectangle_approx {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : α₁ → α₂ → ℝ} (hf : Integrable (Function.uncurry f) (μ₁.prod μ₂))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (A : Fin k → Set α₁) (B : Fin k → Set α₂),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ₁ (A i) < ⊤ ∧ μ₂ (B i) < ⊤) ∧
      eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 -
        ∑ i : Fin k, c i * (A i).indicator 1 p.1 * (B i).indicator 1 p.2) 1 (μ₁.prod μ₂) <
        ENNReal.ofReal ε :=
  memLp_prod_rectangle_approx le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hf) hε

/-- Almost every slice `f x` of an `L²(μ₁.prod μ₂)` function belongs to `L²(μ₂)`. -/
theorem memLp_two_prod_ae_memLp_slice {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : α₁ → α₂ → ℝ} (hf : MemLp (Function.uncurry f) 2 (μ₁.prod μ₂)) :
    ∀ᵐ x ∂μ₁, MemLp (f x) 2 μ₂ := by
  let f₀ := hf.aestronglyMeasurable.mk (Function.uncurry f)
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae_eq : ∀ᵐ x ∂μ₁, f x =ᵐ[μ₂] fun y ↦ f₀ (x, y) :=
    Measure.ae_ae_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk
  have hae_sq : ∀ᵐ x ∂μ₁, Integrable (fun y ↦ f x y ^ 2) μ₂ :=
    hf.integrable_sq.prod_right_ae
  filter_upwards [hae_eq, hae_sq] with x hx_eq hx_sq
  have hsm : AEStronglyMeasurable (f x) μ₂ :=
    (hf₀_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      hx_eq.symm
  exact (memLp_two_iff_integrable_sq hsm).mpr hx_sq

/-- Slice `x ↦ g x` in `Lp ℝ 2 μ₂` of a function in `L²(μ₁.prod μ₂)` is `μ₁`-a.e. strongly
measurable. -/
theorem memLp_two_prod_aestronglyMeasurable_slice {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : α₁ → α₂ → ℝ} (hf : MemLp (Function.uncurry f) 2 (μ₁.prod μ₂))
    {g : α₁ → Lp ℝ 2 μ₂} (hg : ∀ᵐ x ∂μ₁, ∀ᵐ y ∂μ₂, g x y = f x y) :
    AEStronglyMeasurable g μ₁ := by
  have happrox : ∀ k : ℕ, ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Set α₁) (B : Fin n → Set α₂),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ₁ (A i) < ⊤ ∧ μ₂ (B i) < ⊤) ∧
      eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 -
        ∑ i : Fin n, c i * (A i).indicator 1 p.1 * (B i).indicator 1 p.2) 2 (μ₁.prod μ₂) <
        ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) :=
    fun k ↦ memLp_two_prod_rectangle_approx hf (by positivity)
  choose n c A B hAB herr using happrox
  let s_fun : ℕ → α₁ → α₂ → ℝ := fun k x y ↦
    ∑ i : Fin (n k), c k i * (A k i).indicator 1 x * (B k i).indicator 1 y
  let S : ℕ → α₁ → Lp ℝ 2 μ₂ := fun k x ↦
    ∑ i : Fin (n k), (A k i).indicator (fun _ ↦
      c k i • indicatorConstLp 2 (hAB k i).2.1 (hAB k i).2.2.2.ne (1 : ℝ)) x
  have hS_sm : ∀ k, StronglyMeasurable (S k) := fun k ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      stronglyMeasurable_const.indicator (hAB k i).1
  have hS_ae : ∀ k x, (S k x : α₂ → ℝ) =ᵐ[μ₂] s_fun k x := by
    intro k x
    have hterm : ∀ i : Fin (n k),
        (⇑((A k i).indicator (fun _ ↦ c k i •
          indicatorConstLp 2 (hAB k i).2.1 (hAB k i).2.2.2.ne (1 : ℝ)) x) : α₂ → ℝ)
          =ᵐ[μ₂] fun y ↦ c k i * (A k i).indicator 1 x * (B k i).indicator 1 y := by
      intro i
      by_cases hx : x ∈ A k i
      · rw [indicator_of_mem hx]
        filter_upwards [Lp.coeFn_smul (c k i) (indicatorConstLp 2 (hAB k i).2.1
            (hAB k i).2.2.2.ne (1 : ℝ)),
          indicatorConstLp_coeFn (E := ℝ) (p := 2) (hs := (hAB k i).2.1)
            (hμs := (hAB k i).2.2.2.ne) (c := (1 : ℝ))] with y hsm hind
        simp only [hsm, Pi.smul_apply, smul_eq_mul, hind, indicator_of_mem hx, Pi.one_apply,
          mul_one]
        rfl
      · rw [indicator_of_notMem hx]
        filter_upwards [Lp.coeFn_zero ℝ 2 μ₂] with y hy
        rw [hy, Pi.zero_apply, indicator_of_notMem hx, mul_zero, zero_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin (n k) ↦
        (A k i).indicator (fun _ ↦ c k i •
          indicatorConstLp 2 (hAB k i).2.1 (hAB k i).2.2.2.ne (1 : ℝ)) x),
      ae_all_iff.mpr hterm] with y hsum hi
    dsimp only [S]
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  let diff_enorm : ℕ → α₁ × α₂ → ℝ≥0∞ := fun k p ↦ ‖f p.1 p.2 - s_fun k p.1 p.2‖ₑ ^ (2 : ℕ)
  have hs_meas : ∀ k, Measurable (fun p : α₁ × α₂ ↦ s_fun k p.1 p.2) := fun k ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul ((measurable_one.indicator (hAB k i).1).comp measurable_fst)).mul
        ((measurable_one.indicator (hAB k i).2.1).comp measurable_snd)
  have hdiff_aem : ∀ k, AEMeasurable (diff_enorm k) (μ₁.prod μ₂) := fun k ↦
    ((hf.aestronglyMeasurable.sub (hs_meas k).aestronglyMeasurable).eNorm.pow_const 2)
  have hdiff_int : ∀ k, ∫⁻ p : α₁ × α₂, diff_enorm k p ∂(μ₁.prod μ₂) ≤
      ENNReal.ofReal ((16 : ℝ)⁻¹ ^ k) := by
    intro k
    have hmem : MemLp (fun p : α₁ × α₂ ↦ f p.1 p.2 - s_fun k p.1 p.2) 2 (μ₁.prod μ₂) :=
      hf.sub (memLp_finsetSum Finset.univ fun i _ ↦ by
        let v := fun p : α₁ × α₂ ↦ c k i * (A k i).indicator 1 p.1 * (B k i).indicator 1 p.2
        have hv : v = (A k i ×ˢ B k i).indicator (fun _ ↦ c k i) := by
          ext p; by_cases h1 : p.1 ∈ A k i <;> by_cases h2 : p.2 ∈ B k i <;>
            simp [v, h1, h2]
        rw [show (fun p : α₁ × α₂ ↦ c k i * (A k i).indicator 1 p.1 * (B k i).indicator 1 p.2) =
          v from rfl, hv]
        exact memLp_indicator_const (2 : ℝ≥0∞)
          ((hAB k i).1.prod (hAB k i).2.1).nullMeasurableSet (c k i)
          (Or.inr (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (hAB k i).2.2.1
            (hAB k i).2.2.2).ne)))
    have heq : eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 - s_fun k p.1 p.2) 2 (μ₁.prod μ₂) =
        (∫⁻ p : α₁ × α₂, diff_enorm k p ∂(μ₁.prod μ₂)) ^ (1 / (2 : ℝ)) := by
      have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
        ENNReal.ofNat_ne_top hmem.aestronglyMeasurable
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, diff_enorm] using h1
    have hsq : ∫⁻ p : α₁ × α₂, diff_enorm k p ∂(μ₁.prod μ₂) =
        (eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 - s_fun k p.1 p.2) 2 (μ₁.prod μ₂)) ^ (2 : ℕ) := by
      rw [heq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hsq]
    have hle : (eLpNorm (fun p : α₁ × α₂ ↦ f p.1 p.2 - s_fun k p.1 p.2) 2 (μ₁.prod μ₂)) ^ (2 : ℕ) ≤
        (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k)) ^ (2 : ℕ) :=
      pow_le_pow_left' (herr k).le 2
    refine hle.trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
    congr 1; norm_num
  let slice_err : ℕ → α₁ → ℝ≥0∞ := fun k x ↦ ∫⁻ y, diff_enorm k (x, y) ∂μ₂
  have hae_slice : ∀ k, AEMeasurable (slice_err k) μ₁ := fun k ↦ by
    have hm_mk : Measurable fun x ↦ ∫⁻ y, (hdiff_aem k).mk (diff_enorm k) (x, y) ∂μ₂ :=
      ((hdiff_aem k).measurable_mk.lintegral_prod_right' : Measurable fun x ↦
        ∫⁻ y, (hdiff_aem k).mk (diff_enorm k) (x, y) ∂μ₂)
    have hae_eq : (fun x ↦ ∫⁻ y, (hdiff_aem k).mk (diff_enorm k) (x, y) ∂μ₂) =ᵐ[μ₁] slice_err k :=
      by filter_upwards [Measure.ae_ae_of_ae_prod (hdiff_aem k).ae_eq_mk] with x hx
         exact lintegral_congr_ae (hx.mono fun y hy ↦ hy.symm)
    exact hm_mk.aemeasurable.congr hae_eq
  have hsum_slice : ∫⁻ x, ∑' k, slice_err k x ∂μ₁ < ⊤ := by
    rw [lintegral_tsum hae_slice]
    have hterm_le : ∀ k, ∫⁻ x, slice_err k x ∂μ₁ ≤ ENNReal.ofReal ((16 : ℝ)⁻¹ ^ k) := fun k ↦ by
      rw [← lintegral_prod (diff_enorm k) (hdiff_aem k)]
      exact hdiff_int k
    refine (tsum_le_tsum hterm_le).trans_lt ?_
    have hs : Summable fun k : ℕ ↦ (16 : ℝ)⁻¹ ^ k :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ₁, ∑' k, slice_err k x < ⊤ := by
    refine ae_lt_top' ?_ hsum_slice.ne
    have hsup : (fun x ↦ ∑' k, slice_err k x) =
        fun x ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, slice_err k x :=
      funext fun x ↦ ENNReal.tsum_eq_iSup_nat
    rw [hsup]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hae_slice k
  have hlim : ∀ᵐ x ∂μ₁, Tendsto (fun k ↦ S k x) atTop (𝓝 (g x)) := by
    filter_upwards [hae_fin, hg] with x hx_fin hxg
    have hx_sum : Summable fun k ↦ (slice_err k x).toReal :=
      ENNReal.summable_toReal hx_fin.ne
    have hx_tendsto : Tendsto (fun k ↦ (slice_err k x).toReal) atTop (𝓝 0) :=
      hx_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hx_tendsto) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist_eq : dist (S k x) (g x) ^ 2 = (slice_err k x).toReal := by
      rw [dist_comm, Lp.dist_def]
      have hae_y : ((g x : α₂ → ℝ) - (S k x : α₂ → ℝ)) =ᵐ[μ₂]
          fun y ↦ f x y - s_fun k x y := by
        filter_upwards [hxg, hS_ae k x] with y hy1 hy2
        simp [hy1, hy2]
      have heLp : eLpNorm ((g x : α₂ → ℝ) - (S k x : α₂ → ℝ)) 2 μ₂ =
          (slice_err k x) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_congr_ae hae_y]
        have hsm : AEStronglyMeasurable (fun y ↦ f x y - s_fun k x y) μ₂ :=
          (Lp.memLp (g x - S k x)).aestronglyMeasurable.congr
            ((Lp.coeFn_sub (g x) (S k x)).trans hae_y)
        have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
          ENNReal.ofNat_ne_top hsm
        simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, slice_err, diff_enorm] using h1
      rw [heLp, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, ← hdist_eq] at hlt
    nlinarith [dist_nonneg (x := S k x) (y := g x)]
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hS_sm k).aestronglyMeasurable) hlim

/-- Canonical `toLp` slice map `x ↦ if h : MemLp (f x) 2 μ₂ then h.toLp (f x) else 0` is
`μ₁`-a.e. strongly measurable whenever `Function.uncurry f ∈ L²(μ₁.prod μ₂)`. -/
theorem memLp_two_prod_aestronglyMeasurable_toLp_slice {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {μ₁ : Measure α₁} {μ₂ : Measure α₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {f : α₁ → α₂ → ℝ} (hf : MemLp (Function.uncurry f) 2 (μ₁.prod μ₂)) :
    AEStronglyMeasurable (fun x : α₁ ↦
      @dite (Lp ℝ 2 μ₂) (MemLp (f x) 2 μ₂) (Classical.propDecidable _)
        (fun h ↦ h.toLp (f x)) (fun _ ↦ 0)) μ₁ := by
  let g : α₁ → Lp ℝ 2 μ₂ := fun x ↦
    @dite (Lp ℝ 2 μ₂) (MemLp (f x) 2 μ₂) (Classical.propDecidable _)
      (fun h ↦ h.toLp (f x)) (fun _ ↦ 0)
  have hae : ∀ᵐ x ∂μ₁, ∀ᵐ y ∂μ₂, (g x : α₂ → ℝ) y = f x y := by
    filter_upwards [memLp_two_prod_ae_memLp_slice hf] with x hx
    have h_eq : g x = hx.toLp (f x) := by
      dsimp only [g]
      split_ifs
      rfl
    rw [h_eq]
    exact hx.coeFn_toLp
  exact memLp_two_prod_aestronglyMeasurable_slice hf hae

end ProductApprox

/-! ### 2. Density of Real Poisson Wick Exponentials in $L^2(\mathbf{P}_\Lambda)$ -/

section RealWickDensity

private def realTent (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |x - (2 : ℝ) ^ (-(n : ℤ))| / (2 : ℝ) ^ (-(n : ℤ) - 2))

private lemma realTent_continuous (n : ℕ) : Continuous (realTent n) :=
  continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))

private lemma realTent_nonneg (n : ℕ) (x : ℝ) : 0 ≤ realTent n x := le_max_left _ _

private lemma realTent_le_one (n : ℕ) (x : ℝ) : realTent n x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (zpow_nonneg (by norm_num) _)))

private lemma realTent_zpow (k n : ℕ) :
    realTent k ((2 : ℝ) ^ (-(n : ℤ))) = if n = k then 1 else 0 := by
  by_cases hnk : n = k
  · subst hnk; simp [realTent]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk), realTent]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ) - 2) := zpow_pos (by norm_num) _
    have hge : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ |(2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(k : ℤ))| := by
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · have hexp : -(k : ℤ) + 1 ≤ -(n : ℤ) := by omega
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
          have hadd : (2 : ℝ) ^ (-(k : ℤ) + 1) = (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
            rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
          rw [← hadd]
          exact zpow_le_zpow_right₀ (by norm_num) hexp
        have h1 : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hsub : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(k : ℤ)) := by
          linarith
        exact hsub.trans (le_abs_self _)
      · have hexp : -(n : ℤ) ≤ -(k : ℤ) - 1 := by omega
        have h2 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ) - 1) :=
          zpow_le_zpow_right₀ (by norm_num) hexp
        have hmul : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ) - 1) := by
          have : -(k : ℤ) = (-(k : ℤ) - 1) + 1 := by ring
          conv_lhs => rw [this, zpow_add₀ (by norm_num), zpow_one, mul_comm]
        have h1 : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ (2 : ℝ) ^ (-(k : ℤ) - 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hsub : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ (2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)) := by
          linarith
        rw [abs_sub_comm]
        exact hsub.trans (le_abs_self _)
    have hdiv : 1 ≤ |(2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(k : ℤ))| / (2 : ℝ) ^ (-(k : ℤ) - 2) :=
      (one_le_div hpos).mpr hge
    exact max_eq_left (sub_nonpos.mpr hdiv)

private lemma abs_prod_sub_prod_le {m : ℕ} {a b : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ 2) (hb : ∀ i, |b i| ≤ 2) (hab : ∀ i, |a i - b i| ≤ δ) :
    |(∏ i : Fin m, a i) - ∏ i : Fin m, b i| ≤ (m : ℝ) * (2 : ℝ) ^ m * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * (∏ i : Fin m, a i.succ) - b 0 * (∏ i : Fin m, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin m, a i.succ) +
          b 0 * ((∏ i : Fin m, a i.succ) - ∏ i : Fin m, b i.succ) := by ring
    rw [hsplit]
    have hA : |∏ i : Fin m, a i.succ| ≤ (2 : ℝ) ^ m := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin m, |a i.succ| ≤ ∏ _i : Fin m, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ha i.succ
        _ = (2 : ℝ) ^ m := by simp
    have hIH := ih (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (fun i ↦ hab i.succ)
    have htri : |(a 0 - b 0) * (∏ i : Fin m, a i.succ) +
        b 0 * ((∏ i : Fin m, a i.succ) - ∏ i : Fin m, b i.succ)| ≤
        |a 0 - b 0| * |∏ i : Fin m, a i.succ| +
          |b 0| * |(∏ i : Fin m, a i.succ) - ∏ i : Fin m, b i.succ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    have hbound1 : |a 0 - b 0| * |∏ i : Fin m, a i.succ| ≤ δ * (2 : ℝ) ^ m :=
      mul_le_mul (hab 0) hA (abs_nonneg _) hδ
    have hbound2 : |b 0| * |(∏ i : Fin m, a i.succ) - ∏ i : Fin m, b i.succ| ≤
        2 * ((m : ℝ) * (2 : ℝ) ^ m * δ) :=
      mul_le_mul (hb 0) hIH (abs_nonneg _) (by positivity)
    have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    have hlast : δ * (2 : ℝ) ^ m + 2 * ((m : ℝ) * (2 : ℝ) ^ m * δ) ≤
        ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * δ := by
      push_cast
      have h1 : δ * (2 : ℝ) ^ m ≤ δ * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hpow_le hδ
      have h2 : 2 * ((m : ℝ) * (2 : ℝ) ^ m * δ) = (m : ℝ) * (2 : ℝ) ^ (m + 1) * δ := by
        rw [pow_succ]; ring
      linarith
    exact htri.trans ((add_le_add hbound1 hbound2).trans hlast)

private lemma integral_prod_poly_mul_eq_zero {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {G : Lp ℝ 2 Λ.poissonLaw}
    (hG : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, realWickFun Λ P.sets P.coeff μ * G μ ∂Λ.poissonLaw = 0)
    {m : ℕ} {A : Fin m → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, Λ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A))
    (p : Fin m → Polynomial ℝ) :
    ∫ μ, (∏ i : Fin m, (p i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))) * G μ
      ∂Λ.poissonLaw = 0 := by
  let κ : Fin m → Type := fun i ↦ Fin ((p i).natDegree + 1)
  have hexpand : ∀ μ : Measure X,
      (∏ i : Fin m, (p i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))) * G μ =
      ∑ d : (i : Fin m) → κ i,
        ((∏ i : Fin m, (p i).coeff (d i)) *
          Real.exp (∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal)) *
        (realWickFun Λ A (fun i ↦ (2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) μ * G μ) := by
    intro μ
    have hpoly : ∀ i : Fin m, (p i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ))) =
        ∑ d : κ i, (p i).coeff d *
          ((2 : ℝ)⁻¹ ^ (d : ℕ)) ^ ⌊(μ (A i)).toNNReal⌋₊ := fun i ↦ by
      rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      rw [zpow_neg, zpow_natCast, inv_pow, pow_right_comm, ← inv_pow, ← inv_pow]
    simp_rw [hpoly, Fintype.prod_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.prod_mul_distrib, realWickFun_apply]
    have hadd_sub : ∀ i : Fin m, 1 + ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) = (2 : ℝ)⁻¹ ^ (d i : ℕ) :=
      fun _ ↦ by ring
    simp_rw [hadd_sub]
    have hexp1 : Real.exp (∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal) *
        Real.exp (-∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (∏ i : Fin m, (p i).coeff ↑(d i)) *
          (∏ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ)) ^ ⌊(μ (A i)).toNNReal⌋₊) * G μ
        = (∏ i : Fin m, (p i).coeff ↑(d i)) *
            (Real.exp (∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal) *
            Real.exp (-∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal)) *
            (∏ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ)) ^ ⌊(μ (A i)).toNNReal⌋₊) * G μ := by
          rw [hexp1, mul_one]
      _ = _ := by ring
  have hint_term : ∀ d : (i : Fin m) → κ i, Integrable
      (fun μ ↦ ((∏ i : Fin m, (p i).coeff (d i)) *
        Real.exp (∑ i : Fin m, ((2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) * (Λ (A i)).toReal)) *
        (realWickFun Λ A (fun i ↦ (2 : ℝ)⁻¹ ^ (d i : ℕ) - 1) μ * G μ)) Λ.poissonLaw := by
    intro d
    let P : RealPoissonPart X Λ := ⟨m, A, hA, hfin, hdisj, fun i ↦ (2 : ℝ)⁻¹ ^ (d i : ℕ) - 1⟩
    exact ((memLp_realWickFun P).integrable_mul (Lp.memLp G)).const_mul _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun d _ ↦ hint_term d]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [integral_const_mul]
  let P : RealPoissonPart X Λ := ⟨m, A, hA, hfin, hdisj, fun i ↦ (2 : ℝ)⁻¹ ^ (d i : ℕ) - 1⟩
  have hP := hG P fun i ↦ by dsimp only [P]; simp
  change _ * (∫ μ, realWickFun Λ P.sets P.coeff μ * G μ ∂Λ.poissonLaw) = 0
  rw [hP, mul_zero]

private lemma integral_prod_indicator_mul_eq_zero {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {G : Lp ℝ 2 Λ.poissonLaw}
    (hG : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, realWickFun Λ P.sets P.coeff μ * G μ ∂Λ.poissonLaw = 0)
    {m : ℕ} {A : Fin m → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, Λ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A)) (k : Fin m → ℕ) :
    ∫ μ, (∏ i : Fin m, (({k i} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) ⌊(μ (A i)).toNNReal⌋₊)) *
      G μ ∂Λ.poissonLaw = 0 := by
  let F : Measure X → ℝ := fun μ ↦
    ∏ i : Fin m, (({k i} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) ⌊(μ (A i)).toNNReal⌋₊)
  have hG_int : Integrable (fun μ ↦ |G μ|) Λ.poissonLaw :=
    ((Lp.memLp G).integrable one_le_two).abs
  rw [← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := ((m : ℝ) + 1) * (2 : ℝ) ^ m * (∫ μ, |G μ| ∂Λ.poissonLaw + 1)
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) (ε / M)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hM_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hpoly : ∀ i : Fin m, ∃ q : Polynomial ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, |q.eval x - realTent (k i) x| < δ := fun i ↦
    exists_polynomial_near_of_continuousOn 0 1 (realTent (k i))
      (realTent_continuous (k i)).continuousOn δ hδ_pos
  choose q hq using hpoly
  let Q : Measure X → ℝ :=
    fun μ ↦ ∏ i : Fin m, (q i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))
  have hQ_zero : ∫ μ, Q μ * G μ ∂Λ.poissonLaw = 0 :=
    integral_prod_poly_mul_eq_zero hG hA hfin hdisj q
  have hQ_meas : Measurable Q := Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ (q i).eval ((2 : ℝ) ^ (-(n : ℤ))))).comp
      (Nat.floor_mono.measurable.comp (ENNReal.measurable_toNNReal.comp
        (Measure.measurable_coe (hA i))))
  have hF_meas : Measurable F := Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦
      ({k i} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n)).comp
      (Nat.floor_mono.measurable.comp (ENNReal.measurable_toNNReal.comp
        (Measure.measurable_coe (hA i))))
  have hF_bd : ∀ μ, |F μ| ≤ 1 := fun μ ↦ by
    dsimp only [F]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      by_cases h : ⌊(μ (A i)).toNNReal⌋₊ = k i <;> simp [h]
  have hpt_bd : ∀ μ : Measure X, |F μ - Q μ| ≤ (m : ℝ) * (2 : ℝ) ^ m * δ := fun μ ↦ by
    have hz_mem : ∀ i : Fin m, (2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)) ∈ Icc (0 : ℝ) 1 :=
      fun i ↦ ⟨zpow_nonneg (by norm_num) _,
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
    have hF_eq : F μ = ∏ i : Fin m, realTent (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [realTent_zpow]
      by_cases h : ⌊(μ (A i)).toNNReal⌋₊ = k i <;> simp [h]
    rw [hF_eq]
    refine abs_prod_sub_prod_le hδ_pos.le (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [abs_of_nonneg (realTent_nonneg _ _)]
      exact (realTent_le_one _ _).trans (by norm_num)
    · have h1 := (hq i _ (hz_mem i)).le
      have h2 := realTent_le_one (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))
      have h3 := realTent_nonneg (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))
      calc |(q i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))|
          = |((q i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ))) -
              realTent (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))) +
              realTent (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))| := by
            congr 1; ring
        _ ≤ |(q i).eval ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ))) -
              realTent (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))| +
              |realTent (k i) ((2 : ℝ) ^ (-(⌊(μ (A i)).toNNReal⌋₊ : ℤ)))| := abs_add_le _ _
        _ ≤ δ + 1 := add_le_add h1 (by rwa [abs_of_nonneg h3])
        _ ≤ 2 := by linarith [hδ_le_half]
    · rw [abs_sub_comm]
      exact (hq i _ (hz_mem i)).le
  have hQ_bd : ∀ μ, |Q μ| ≤ 1 + (m : ℝ) * (2 : ℝ) ^ m * δ := fun μ ↦ by
    have := abs_sub_abs_le_abs_sub (Q μ) (F μ)
    rw [abs_sub_comm] at this
    linarith [hF_bd μ, hpt_bd μ]
  have hF_int : Integrable (fun μ ↦ F μ * G μ) Λ.poissonLaw :=
    Integrable.bdd_mul ((Lp.memLp G).integrable one_le_two) hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun μ ↦ by simpa [Real.norm_eq_abs] using hF_bd μ)
  have hQ_int : Integrable (fun μ ↦ Q μ * G μ) Λ.poissonLaw :=
    Integrable.bdd_mul ((Lp.memLp G).integrable one_le_two) hQ_meas.aestronglyMeasurable
      (Eventually.of_forall fun μ ↦ by simpa [Real.norm_eq_abs] using hQ_bd μ)
  have hdiff_eq : ∫ μ, F μ * G μ ∂Λ.poissonLaw =
      ∫ μ, (F μ - Q μ) * G μ ∂Λ.poissonLaw := by
    have hsub := integral_sub hF_int hQ_int
    rw [hQ_zero, sub_zero] at hsub
    rw [← hsub]
    exact integral_congr_ae (Eventually.of_forall fun μ ↦ by ring)
  rw [hdiff_eq]
  have hmono : |∫ μ, (F μ - Q μ) * G μ ∂Λ.poissonLaw| ≤
      ∫ μ, (m : ℝ) * (2 : ℝ) ^ m * δ * |G μ| ∂Λ.poissonLaw := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hG_int.const_mul _)
      (Eventually.of_forall fun μ ↦ ?_))
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hpt_bd μ) (abs_nonneg _)
  refine hmono.trans ?_
  rw [integral_const_mul]
  have hδ_le : δ ≤ ε / M := min_le_right _ _
  calc (m : ℝ) * (2 : ℝ) ^ m * δ * ∫ μ, |G μ| ∂Λ.poissonLaw
      ≤ (m : ℝ) * (2 : ℝ) ^ m * (ε / M) * ∫ μ, |G μ| ∂Λ.poissonLaw := by
        gcongr
    _ ≤ ε := by
        have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        have hint_nn : 0 ≤ ∫ μ, |G μ| ∂Λ.poissonLaw := integral_nonneg fun _ ↦ abs_nonneg _
        have hint_le : ∫ μ, |G μ| ∂Λ.poissonLaw ≤ ∫ μ, |G μ| ∂Λ.poissonLaw + 1 :=
          le_add_of_nonneg_right zero_le_one
        calc (m : ℝ) * (2 : ℝ) ^ m * (ε / M) * ∫ μ, |G μ| ∂Λ.poissonLaw
            = ε * (((m : ℝ) * (2 : ℝ) ^ m * ∫ μ, |G μ| ∂Λ.poissonLaw) / M) := by ring
          _ ≤ ε * (M / M) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hM_pos.le) hε.le
              have hprod_le : (m : ℝ) * (2 : ℝ) ^ m ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right hm_le (by positivity)
              exact mul_le_mul hprod_le hint_le hint_nn (by positivity)
          _ = ε := by rw [div_self hM_pos.ne', mul_one]

private lemma setIntegral_finCyl_eq_zero_of_realWick {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {G : Lp ℝ 2 Λ.poissonLaw}
    (hG_real : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, realWickFun Λ P.sets P.coeff μ * G μ ∂Λ.poissonLaw = 0)
    (k : ℕ) (C : Fin k → Set X) (hC : ∀ j, MeasurableSet (C j)) (hCfin : ∀ j, Λ (C j) < ⊤)
    (E : Set (Fin k → ℝ)) :
    ∫ θ in {θ : Measure X | (fun i : Fin k ↦ (θ (C i)).toReal) ∈ E},
      G θ ∂Λ.poissonLaw = 0 := by
  classical
  let ι := {σ : Fin k → Bool // ∃ j : Fin k, σ j = true}
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A : Fin (Fintype.card ι) → Set X :=
    fun a ↦ ⋂ j : Fin k, if (e.symm a).1 j then C j else (C j)ᶜ
  have hA : ∀ a, MeasurableSet (A a) :=
    fun a ↦ MeasurableSet.iInter fun j ↦ by cases (e.symm a).1 j <;> simp [hC j]
  have hfin : ∀ a, Λ (A a) < ⊤ := fun a ↦ by
    obtain ⟨j₀, hj₀⟩ := (e.symm a).2
    exact lt_of_le_of_lt (measure_mono ((Set.iInter_subset _ j₀).trans (by simp [hj₀])))
      (hCfin j₀)
  have hdisj : Pairwise (Disjoint on A) := fun a₁ a₂ ha ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      apply ha (e.symm.injective (Subtype.ext (funext fun j ↦ ?_)))
      have h1 := Set.mem_iInter.mp hx₁ j; have h2 := Set.mem_iInter.mp hx₂ j
      cases hσ1 : (e.symm a₁).1 j <;> cases hσ2 : (e.symm a₂).1 j <;> simp_all
  let Φ : (Fin (Fintype.card ι) → ℝ) → (Fin k → ℝ) :=
    fun y j ↦ ∑ a : Fin (Fintype.card ι), if (e.symm a).1 j then y a else 0
  let filterJ (j : Fin k) : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun a ↦ (e.symm a).1 j = true
  have hcov : ∀ j : Fin k, C j = ⋃ a ∈ filterJ j, A a := fun j ↦ by
    ext x; simp only [Set.mem_iUnion, filterJ, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, A]
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ by simpa [ha] using Set.mem_iInter.mp hxa j⟩
    let σ : Fin k → Bool := fun j' ↦ decide (x ∈ C j')
    have hσj : σ j = true := decide_eq_true hx
    exact ⟨e ⟨σ, j, hσj⟩, by simp [hσj], Set.mem_iInter.mpr fun j' ↦ by
      by_cases hj' : x ∈ C j' <;> simp [σ, hj']⟩
  have hae_nat : ∀ᵐ θ ∂Λ.poissonLaw, ∀ a, ((⌊(θ (A a)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) = θ (A a) :=
    ae_all_iff.mpr fun a ↦
      (MeasureTheory.isPoissonRandomMeasure_poissonLaw Λ).ae_natCast_natFloor_eq (hA a) (hfin a)
  let K : Set (Fin (Fintype.card ι) → ℕ) := {κ | Φ (fun a ↦ (κ a : ℝ)) ∈ E}
  let S_cell : (Fin (Fintype.card ι) → ℕ) → Set (Measure X) :=
    fun κ ↦ {θ | (fun a ↦ ⌊(θ (A a)).toNNReal⌋₊) = κ}
  have hae_set : ({θ : Measure X | (fun i : Fin k ↦ (θ (C i)).toReal) ∈ E}) =ᵐ[Λ.poissonLaw]
      ⋃ κ : K, S_cell κ.1 := by
    filter_upwards [hae_nat] with θ hθ
    have hfinθ : ∀ a, θ (A a) < ⊤ := fun a ↦
      (hθ a) ▸ lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)
    have htoReal : ∀ a, (θ (A a)).toReal = (⌊(θ (A a)).toNNReal⌋₊ : ℝ) := fun a ↦ by
      nth_rw 1 [← hθ a]
      rw [ENNReal.toReal_natCast]
    have hC_eq : (fun j ↦ (θ (C j)).toReal) = Φ (fun a ↦ (⌊(θ (A a)).toNNReal⌋₊ : ℝ)) := by
      ext j
      rw [hcov j, measure_biUnion_finset
        ((hdisj.pairwiseDisjoint _).subset (Finset.filter_subset _ _)) (fun a _ ↦ hA a),
        ENNReal.toReal_sum (fun a _ ↦ (hfinθ a).ne)]
      simp only [Φ, Finset.sum_filter, htoReal]
    rw [Set.mem_ofPred_eq, hC_eq]
    exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨⟨_, Set.mem_ofPred_eq.mpr h⟩, Set.mem_ofPred_eq.mpr rfl⟩,
      fun h ↦ by
        rcases Set.mem_iUnion.mp h with ⟨κ, hκ⟩
        have hκ' : ∀ a, ⌊(θ (A a)).toNNReal⌋₊ = κ.1 a := congrFun (Set.mem_ofPred_eq.mp hκ)
        simp_rw [hκ']
        exact Set.mem_ofPred_eq.mp κ.2⟩
  rw [setIntegral_congr_set hae_set]
  have hS_meas : ∀ κ : (Fin (Fintype.card ι) → ℕ), MeasurableSet (S_cell κ) := fun κ ↦ by
    have hm : Measurable (fun θ : Measure X ↦ fun a : Fin (Fintype.card ι) ↦
        ⌊(θ (A a)).toNNReal⌋₊) :=
      measurable_pi_iff.mpr fun a ↦ Nat.floor_mono.measurable.comp
        (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (hA a)))
    exact hm (measurableSet_singleton κ)
  have hS_disj : Pairwise (Disjoint on fun κ : K ↦ S_cell κ.1) := fun κ₁ κ₂ hne ↦
    Set.disjoint_left.mpr fun θ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hint_union : ∫ θ in ⋃ κ : K, S_cell κ.1, G θ ∂Λ.poissonLaw =
      ∑' κ : K, ∫ θ in S_cell κ.1, G θ ∂Λ.poissonLaw :=
    integral_iUnion (fun κ ↦ hS_meas κ.1) hS_disj
      ((Lp.memLp G).integrable one_le_two).integrableOn
  have hcell : ∀ κ : K, ∫ θ in S_cell κ.1, G θ ∂Λ.poissonLaw = 0 := fun κ ↦ by
    rw [← integral_indicator (hS_meas κ.1)]
    have h_ind_eq : (S_cell κ.1).indicator (⇑G) = fun θ ↦
        (∏ a : Fin (Fintype.card ι),
          (({κ.1 a} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) ⌊(θ (A a)).toNNReal⌋₊)) * G θ := by
      ext θ
      by_cases hθ : θ ∈ S_cell κ.1
      · have hprod : (∏ a : Fin (Fintype.card ι),
            (({κ.1 a} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) ⌊(θ (A a)).toNNReal⌋₊)) = 1 :=
          Finset.prod_eq_one fun a _ ↦ by
            have ha : ⌊(θ (A a)).toNNReal⌋₊ = κ.1 a := congrFun hθ a
            simp [ha]
        rw [indicator_of_mem hθ, hprod, one_mul]
      · have hne : ∃ a, ⌊(θ (A a)).toNNReal⌋₊ ≠ κ.1 a := by
          by_contra hall; push Not at hall; exact hθ (funext hall)
        rcases hne with ⟨a₀, ha₀⟩
        have hprod : (∏ a : Fin (Fintype.card ι),
            (({κ.1 a} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) ⌊(θ (A a)).toNNReal⌋₊)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
        rw [indicator_of_notMem hθ, hprod, zero_mul]
    rw [h_ind_eq]
    exact integral_prod_indicator_mul_eq_zero hG_real hA hfin hdisj κ.1
  rw [hint_union]
  simp only [hcell, tsum_zero]

/-- **Density of strictly positive-base real Poisson Wick exponentials**: the linear span of
`realWickFun Λ P.sets P.coeff` over finite disjoint partitions `P` with `∀ i, 0 < 1 + P.coeff i`
is dense in `Lp ℝ 2 Λ.poissonLaw`. -/
theorem dense_span_realWickFun_pos_Lp {X : Type*} [MeasurableSpace X] (Λ : Measure X)
    [SigmaFinite Λ] :
    Dense (Submodule.span ℝ (Set.range (fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 +
      P.coeff i} ↦
      (memLp_realWickFun P.1).toLp (realWickFun Λ P.1.sets P.1.coeff))) :
      Set (Lp ℝ 2 Λ.poissonLaw)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro G hG_orth
  have hG_real : ∀ P : RealPoissonPart X Λ, (∀ i, 0 < 1 + P.coeff i) →
      ∫ μ, realWickFun Λ P.sets P.coeff μ * G μ ∂Λ.poissonLaw = 0 := fun P hpos ↦ by
    have hin : inner ℝ ((memLp_realWickFun P).toLp (realWickFun Λ P.sets P.coeff)) G = 0 :=
      (Submodule.mem_orthogonal _ G).mp hG_orth _ (Submodule.subset_span ⟨⟨P, hpos⟩, rfl⟩)
    rw [L2.inner_def] at hin
    refine (integral_congr_ae ?_).symm.trans hin
    filter_upwards [(memLp_realWickFun P).coeFn_toLp] with μ hμ
    rw [hμ, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  let G_c : Lp ℂ 2 Λ.poissonLaw := ((Lp.memLp G).ofReal).toLp (fun μ ↦ (G μ : ℂ))
  have hG_c_ae : (G_c : Measure X → ℂ) =ᵐ[Λ.poissonLaw] fun μ ↦ (G μ : ℂ) :=
    ((Lp.memLp G).ofReal).coeFn_toLp
  have hG_c_zero : G_c = 0 := by
    have hG_c_int : Integrable (⇑G_c) Λ.poissonLaw := (Lp.memLp G_c).integrable one_le_two
    let finCyl : Set (Set (Measure X)) :=
      {S | ∃ (m : ℕ) (A : Fin m → Set X) (_ : ∀ i, MeasurableSet (A i)) (_ : ∀ i, Λ (A i) < ⊤)
        (E : Set (Fin m → ℝ)), MeasurableSet E ∧
          S = {θ : Measure X | (fun i ↦ (θ (A i)).toReal) ∈ E}}
    let C_full : Set (Set (Measure X)) :=
      {S : Set (Measure X) | MeasurableSet S ∧ ∃ S₀ ∈ finCyl, S =ᵐ[Λ.poissonLaw] S₀}
    have hempty_cyl : (∅ : Set (Measure X)) ∈ finCyl :=
      ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ∅, MeasurableSet.empty,
        by ext; simp⟩
    have huniv_cyl : (Set.univ : Set (Measure X)) ∈ finCyl :=
      ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Set.univ, MeasurableSet.univ,
        by ext; simp⟩
    have huniv_full : (Set.univ : Set (Measure X)) ∈ C_full :=
      ⟨MeasurableSet.univ, Set.univ, huniv_cyl, ae_eq_set.mpr (by simp)⟩
    have hnull_full : ∀ N : Set (Measure X), MeasurableSet N → Λ.poissonLaw N = 0 → N ∈ C_full :=
      fun N hN hN0 ↦ ⟨hN, ∅, hempty_cyl, ae_eq_empty.mpr hN0⟩
    have hpi_full : IsPiSystem C_full := by
      rintro S₁ ⟨hS₁, _, ⟨m₁, A₁, hA₁, hfin₁, E₁, hE₁, rfl⟩, hae₁⟩
        S₂ ⟨hS₂, _, ⟨m₂, A₂, hA₂, hfin₂, E₂, hE₂, rfl⟩, hae₂⟩ _
      let A' : Fin (m₁ + m₂) → Set X := Fin.addCases A₁ A₂
      have hA' : ∀ k, MeasurableSet (A' k) :=
        Fin.addCases (motive := fun k ↦ MeasurableSet (A' k))
          (fun i ↦ by simp [A', hA₁ i]) (fun j ↦ by simp [A', hA₂ j])
      have hfin' : ∀ k, Λ (A' k) < ⊤ :=
        Fin.addCases (motive := fun k ↦ Λ (A' k) < ⊤)
          (fun i ↦ by simp [A', hfin₁ i]) (fun j ↦ by simp [A', hfin₂ j])
      let p₁ : (Fin (m₁ + m₂) → ℝ) → (Fin m₁ → ℝ) := fun v i ↦ v (Fin.castAdd m₂ i)
      let p₂ : (Fin (m₁ + m₂) → ℝ) → (Fin m₂ → ℝ) := fun v j ↦ v (Fin.natAdd m₁ j)
      refine ⟨hS₁.inter hS₂, _, ⟨m₁ + m₂, A', hA', hfin', p₁ ⁻¹' E₁ ∩ p₂ ⁻¹' E₂,
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _) hE₁).inter
          ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _) hE₂), ?_⟩, hae₁.inter hae₂⟩
      ext θ; simp [A', p₁, p₂]
    have hle_gen : MeasurableSpace.generateFrom C_full ≤ Measure.instMeasurableSpace :=
      MeasurableSpace.generateFrom_le fun _ hS ↦ hS.1
    have hgen_full : MeasurableSpace.generateFrom C_full =
        (Measure.instMeasurableSpace : MeasurableSpace (Measure X)) := by
      refine le_antisymm hle_gen <| Measure.measurable_of_measurable_coe (α := X) (β := Measure X)
        (mβ := MeasurableSpace.generateFrom C_full) id fun B hB ↦ ?_
      let D : ℕ → Set X := disjointed (spanningSets Λ)
      have hD_meas : ∀ k, MeasurableSet (D k) :=
        fun k ↦ MeasurableSet.disjointed (measurableSet_spanningSets Λ) k
      have hD_fin : ∀ k, Λ (D k) < ⊤ := fun k ↦
        lt_of_le_of_lt (measure_mono (disjointed_subset _ k)) (measure_spanningSets_lt_top Λ k)
      let g : ℕ → Measure X → ℝ := fun n θ ↦ ∑ k ∈ Finset.range n, (θ (B ∩ D k)).toReal
      have hg_meas : ∀ n, Measurable[MeasurableSpace.generateFrom C_full] (g n) := fun n ↦
        Finset.measurable_sum (Finset.range n) fun k _ I hI ↦
          MeasurableSpace.measurableSet_generateFrom
            ⟨(Measure.measurable_coe (hB.inter (hD_meas k))).ennreal_toReal hI,
              (fun θ : Measure X ↦ (θ (B ∩ D k)).toReal) ⁻¹' I,
              ⟨1, fun _ ↦ B ∩ D k, fun _ ↦ hB.inter (hD_meas k),
                fun _ ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hD_fin k),
                {v : Fin 1 → ℝ | v 0 ∈ I}, (measurable_pi_apply 0) hI, by ext θ; simp⟩,
              ae_eq_set.mpr (by simp)⟩
      let h_lim : Measure X → ℝ≥0∞ := fun θ ↦ ⨆ n : ℕ, ENNReal.ofReal (g n θ)
      have hh_meas : Measurable[MeasurableSpace.generateFrom C_full] h_lim :=
        Measurable.iSup (mδ := MeasurableSpace.generateFrom C_full) fun n ↦
          ENNReal.continuous_ofReal.measurable.comp (hg_meas n)
      have hae_finB : ∀ᵐ θ ∂Λ.poissonLaw, ∀ k : ℕ, θ (B ∩ D k) < ⊤ := ae_all_iff.mpr fun k ↦
        (MeasureTheory.isPoissonRandomMeasure_poissonLaw Λ).ae_lt_top (hB.inter (hD_meas k))
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hD_fin k))
      have hae_lim : h_lim =ᵐ[Λ.poissonLaw] fun θ : Measure X ↦ θ B := by
        filter_upwards [hae_finB] with θ hθ
        have hgn : ∀ n, ENNReal.ofReal (g n θ) = ∑ k ∈ Finset.range n, θ (B ∩ D k) := fun n ↦ by
          simp only [g, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
          exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal (hθ k).ne
        dsimp only [h_lim]; simp_rw [hgn]; rw [← ENNReal.tsum_eq_iSup_nat,
          ← measure_iUnion (fun i j hij ↦ (disjoint_disjointed (spanningSets Λ) hij).mono
            Set.inter_subset_right Set.inter_subset_right) (fun k ↦ hB.inter (hD_meas k)),
          ← Set.inter_iUnion, iUnion_disjointed, iUnion_spanningSets Λ, Set.inter_univ]
      intro U hU; let S := (fun θ : Measure X ↦ θ B) ⁻¹' U; let T := h_lim ⁻¹' U
      have hS : MeasurableSet S := (Measure.measurable_coe hB) hU
      have hT_gen : MeasurableSet[MeasurableSpace.generateFrom C_full] T := hh_meas hU
      have hT : MeasurableSet T := hle_gen T hT_gen
      have hST_null : Λ.poissonLaw (T \ S ∪ S \ T) = 0 := by
        refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae_lim)
        change ¬ (h_lim θ = θ B); intro h_eq
        have hiff : θ ∈ T ↔ θ ∈ S := by simp only [S, T, Set.mem_preimage, h_eq]
        rcases hθ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 (by tauto)
      have hS_eq : S = (T \ (T \ S)) ∪ (S \ T) := by
        ext θ; simp only [Set.mem_union, Set.mem_sdiff]; tauto
      change MeasurableSet[MeasurableSpace.generateFrom C_full] S; rw [hS_eq]
      exact MeasurableSet.union (MeasurableSet.diff hT_gen
        (MeasurableSpace.measurableSet_generateFrom (hnull_full (T \ S) (hT.diff hS)
          (measure_mono_null Set.subset_union_left hST_null))))
        (MeasurableSpace.measurableSet_generateFrom (hnull_full (S \ T) (hS.diff hT)
          (measure_mono_null Set.subset_union_right hST_null)))
    have hC_int : ∀ S ∈ C_full, ∫ θ in S, G_c θ ∂Λ.poissonLaw = 0 := by
      rintro S ⟨hS_meas, S₀, ⟨k, C, hC, hCfin, E, _hE, rfl⟩, hSS₀⟩
      rw [setIntegral_congr_ae hS_meas (hG_c_ae.mono fun θ hθ _ ↦ hθ),
        setIntegral_congr_set hSS₀, integral_complex_ofReal,
        setIntegral_finCyl_eq_zero_of_realWick hG_real k C hC hCfin E, Complex.ofReal_zero]
    exact lp_eq_zero_of_piSystem C_full hgen_full.symm hpi_full G_c hG_c_int hC_int
      (by simpa [setIntegral_univ] using hC_int Set.univ huniv_full)
  have hGc0 : (G_c : Measure X → ℂ) =ᵐ[Λ.poissonLaw] 0 := by
    rw [hG_c_zero]; exact Lp.coeFn_zero ℂ 2 Λ.poissonLaw
  apply Lp.ext
  filter_upwards [hG_c_ae, hGc0, Lp.coeFn_zero ℝ 2 Λ.poissonLaw] with μ h1 h2 h3
  have hc : (G μ : ℂ) = 0 := h1.symm.trans h2
  exact (Complex.ofReal_eq_zero.mp hc).trans h3.symm

/-- **Density of real Poisson Wick exponentials**: the linear span of
`realWickFun Λ P.sets P.coeff` over all finite disjoint partitions `P : RealPoissonPart X Λ` is
dense in `Lp ℝ 2 Λ.poissonLaw`. -/
theorem dense_span_realWickFun_Lp {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] :
    Dense (Submodule.span ℝ (Set.range (fun P : RealPoissonPart X Λ ↦
      (memLp_realWickFun P).toLp (realWickFun Λ P.sets P.coeff))) :
      Set (Lp ℝ 2 Λ.poissonLaw)) :=
  (dense_span_realWickFun_pos_Lp Λ).mono (Submodule.span_mono <| by
    rintro _ ⟨P, rfl⟩; exact ⟨P.1, rfl⟩)

/-- Finite linear-combination approximation in `L²(Λ.poissonLaw)` by strictly positive-base
real Poisson Wick exponentials `realWickFun Λ (P i).sets (P i).coeff` (`0 < 1 + (P i).coeff j`). -/
theorem exists_finsetSum_realWickFun_pos_Lp_lt {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {f : Measure X → ℝ} (hf : MemLp f 2 Λ.poissonLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
      (∀ i j, 0 < 1 + (P i).coeff j) ∧
      eLpNorm (fun μ ↦ f μ - ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ) 2
        Λ.poissonLaw < ENNReal.ofReal ε := by
  let S : Submodule ℝ (Lp ℝ 2 Λ.poissonLaw) := Submodule.span ℝ (Set.range
    (fun P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i} ↦
      (memLp_realWickFun P.1).toLp (realWickFun Λ P.1.sets P.1.coeff)))
  have hmem : hf.toLp f ∈ closure (S : Set (Lp ℝ 2 Λ.poissonLaw)) := by
    rw [(dense_span_realWickFun_pos_Lp Λ).closure_eq]; exact Set.mem_univ _
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨α, hα_supp, rfl⟩ := Submodule.mem_span_set.mp hw_mem
  let e : α.support ≃ Fin α.support.card := Finset.equivFin α.support
  have hfin_supp : ∀ x ∈ α.support, ∃ P : {P : RealPoissonPart X Λ // ∀ i, 0 < 1 + P.coeff i},
      (memLp_realWickFun P.1).toLp (realWickFun Λ P.1.sets P.1.coeff) = x :=
    fun x hx ↦ hα_supp (Finset.mem_coe.mpr hx)
  choose P hP using fun x : α.support ↦ hfin_supp x.1 x.2
  let n : ℕ := α.support.card
  let c : Fin n → ℝ := fun i ↦ α (e.symm i).1
  let Q : Fin n → RealPoissonPart X Λ := fun i ↦ (P (e.symm i)).1
  refine ⟨n, c, Q, fun i ↦ (P (e.symm i)).2, ?_⟩
  let sumLp : Lp ℝ 2 Λ.poissonLaw := ∑ i : Fin n, c i •
    (memLp_realWickFun (Q i)).toLp (realWickFun Λ (Q i).sets (Q i).coeff)
  have hsum_eq : (α.sum fun x r ↦ r • x) = sumLp := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort α.support,
      ← e.symm.sum_comp (fun x : ↥α.support ↦ α x.1 • x.1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, Q, hP (e.symm i)]
  have hsum_ae : (sumLp : Measure X → ℝ) =ᵐ[Λ.poissonLaw]
      fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (Q i).sets (Q i).coeff μ := by
    have hterm : ∀ i : Fin n,
        ((c i • (memLp_realWickFun (Q i)).toLp (realWickFun Λ (Q i).sets (Q i).coeff) :
          Lp ℝ 2 Λ.poissonLaw) : Measure X → ℝ) =ᵐ[Λ.poissonLaw]
          fun μ ↦ c i * realWickFun Λ (Q i).sets (Q i).coeff μ := fun i ↦ by
      filter_upwards [Lp.coeFn_smul (c i) ((memLp_realWickFun (Q i)).toLp _),
        (memLp_realWickFun (Q i)).coeFn_toLp] with μ h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin n ↦
        c i • (memLp_realWickFun (Q i)).toLp (realWickFun Λ (Q i).sets (Q i).coeff)),
      ae_all_iff.mpr hterm] with μ hsum hi
    dsimp only [sumLp]
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  have hae : (fun μ ↦ f μ - ∑ i : Fin n, c i * realWickFun Λ (Q i).sets (Q i).coeff μ)
      =ᵐ[Λ.poissonLaw] ⇑(hf.toLp f) - ⇑sumLp := by
    filter_upwards [hf.coeFn_toLp, hsum_ae] with μ h1 h2
    simp [h1, h2]
  rw [eLpNorm_congr_ae hae]
  rw [hsum_eq, Lp.dist_def] at hw_dist
  have hlt_top : eLpNorm (⇑(hf.toLp f) - ⇑sumLp) 2 Λ.poissonLaw ≠ ⊤ :=
    ((Lp.memLp (hf.toLp f)).sub (Lp.memLp sumLp)).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hlt_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hw_dist

/-- Finite linear-combination approximation in `L²(Λ.poissonLaw)` by real Poisson Wick
exponentials `realWickFun Λ (P i).sets (P i).coeff`. -/
theorem exists_finsetSum_realWickFun_Lp_lt {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {f : Measure X → ℝ} (hf : MemLp f 2 Λ.poissonLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
      eLpNorm (fun μ ↦ f μ - ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ) 2
        Λ.poissonLaw < ENNReal.ofReal ε :=
  let ⟨n, c, P, _, herr⟩ := exists_finsetSum_realWickFun_pos_Lp_lt Λ hf hε
  ⟨n, c, P, herr⟩

/-- Finite linear-combination approximation in `L¹(ν.prod Λ.poissonLaw)` by products of
finite-measure indicators and real Poisson Wick exponentials. -/
theorem exists_finsetSum_realWickFun_prod_eLpNorm_one_lt {α X : Type*} [MeasurableSpace α]
    [MeasurableSpace X] {ν : Measure α} [SigmaFinite ν] (Λ : Measure X) [SigmaFinite Λ]
    {g : α → Measure X → ℝ} (hg : Integrable (Function.uncurry g) (ν.prod Λ.poissonLaw))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (A : Fin k → Set α) (P : Fin k → RealPoissonPart X Λ),
      (∀ i, MeasurableSet (A i) ∧ ν (A i) < ⊤) ∧
      eLpNorm (fun p : α × Measure X ↦ g p.1 p.2 -
        ∑ i : Fin k, c i * (A i).indicator 1 p.1 * realWickFun Λ (P i).sets (P i).coeff p.2) 1
        (ν.prod Λ.poissonLaw) < ENNReal.ofReal ε := by
  obtain ⟨m, d, E, B, hEB, herr_rect⟩ := memLp_one_prod_rectangle_approx hg (half_pos hε)
  let δ : Fin m → ℝ := fun j ↦ ε / (2 * ((m : ℝ) + 1) * (|d j| * (ν (E j)).toReal + 1))
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ div_pos hε (by positivity)
  have hwick : ∀ j : Fin m, ∃ (n : ℕ) (w : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ),
      eLpNorm (fun μ ↦ (B j).indicator (fun _ ↦ (1 : ℝ)) μ -
        ∑ r : Fin n, w r * realWickFun Λ (P r).sets (P r).coeff μ) 2 Λ.poissonLaw <
        ENNReal.ofReal (δ j) := fun j ↦ by
    have hmem : MemLp ((B j).indicator (fun _ ↦ (1 : ℝ))) 2 Λ.poissonLaw :=
      memLp_indicator_const (2 : ℝ≥0∞) (hEB j).2.1.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top Λ.poissonLaw _))
    exact exists_finsetSum_realWickFun_Lp_lt Λ hmem (hδ_pos j)
  choose n w P hw_err using hwick
  let idx := Σ j : Fin m, Fin (n j)
  let k : ℕ := Fintype.card idx
  let e : idx ≃ Fin k := Fintype.equivFin idx
  let c : Fin k → ℝ := fun i ↦ d (e.symm i).1 * w (e.symm i).1 (e.symm i).2
  let A : Fin k → Set α := fun i ↦ E (e.symm i).1
  let Q : Fin k → RealPoissonPart X Λ := fun i ↦ P (e.symm i).1 (e.symm i).2
  refine ⟨k, c, A, Q, fun i ↦ ⟨(hEB (e.symm i).1).1, (hEB (e.symm i).1).2.2.1⟩, ?_⟩
  have hsum_eq : ∀ (a : α) (μ : Measure X),
      (∑ i : Fin k, c i * (A i).indicator 1 a * realWickFun Λ (Q i).sets (Q i).coeff μ) =
      ∑ j : Fin m, d j * (E j).indicator 1 a *
        (∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff μ) := fun a μ ↦ by
    rw [e.symm.sum_comp (fun p : idx ↦
        (d p.1 * w p.1 p.2) * (E p.1).indicator 1 a *
          realWickFun Λ (P p.1 p.2).sets (P p.1 p.2).coeff μ),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  let R : α × Measure X → ℝ := fun p ↦
    ∑ j : Fin m, d j * (E j).indicator 1 p.1 * (B j).indicator 1 p.2
  let W : α × Measure X → ℝ := fun p ↦
    ∑ j : Fin m, d j * (E j).indicator 1 p.1 *
      (∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff p.2)
  have hsplit : (fun p : α × Measure X ↦ g p.1 p.2 -
      ∑ i : Fin k, c i * (A i).indicator 1 p.1 * realWickFun Λ (Q i).sets (Q i).coeff p.2) =
      (fun p : α × Measure X ↦ g p.1 p.2 - R p) + (R - W) := by
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, R, W, hsum_eq]
    ring
  have hRW_err : eLpNorm (R - W) 1 (ν.prod Λ.poissonLaw) ≤ ENNReal.ofReal (ε / 2) := by
    have hdiff_eq : R - W = ∑ j : Fin m, fun p : α × Measure X ↦
        d j * (E j).indicator 1 p.1 * ((B j).indicator (fun _ ↦ (1 : ℝ)) p.2 -
          ∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff p.2) := by
      ext p
      simp only [Pi.sub_apply, Finset.sum_apply, R, W, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change d j * (E j).indicator 1 p.1 * (B j).indicator 1 p.2 -
          d j * (E j).indicator 1 p.1 * _ = _
      rw [← mul_sub]; rfl
    rw [hdiff_eq]
    refine (eLpNorm_sum_le le_rfl).trans ?_
    have hterm_le : ∀ j : Fin m,
        eLpNorm (fun p : α × Measure X ↦ d j * (E j).indicator 1 p.1 *
          ((B j).indicator (fun _ ↦ (1 : ℝ)) p.2 -
            ∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff p.2))
          1 (ν.prod Λ.poissonLaw) ≤ ENNReal.ofReal (ε / (2 * ((m : ℝ) + 1))) := by
      intro j
      let f₁ : α → ℝ := fun a ↦ d j * (E j).indicator 1 a
      let f₂ : Measure X → ℝ := fun μ ↦ (B j).indicator (fun _ ↦ (1 : ℝ)) μ -
        ∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff μ
      have hf₁_meas : Measurable f₁ := measurable_const.mul (measurable_one.indicator (hEB j).1)
      have hf₂_meas : Measurable f₂ := (measurable_one.indicator (hEB j).2.1).sub
        (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul
          (measurable_realWickFun Λ (P j r).measurable (P j r).coeff))
      have hprod_meas : Measurable fun p : α × Measure X ↦ f₁ p.1 * f₂ p.2 :=
        (hf₁_meas.comp measurable_fst).mul (hf₂_meas.comp measurable_snd)
      rw [eLpNorm_one_eq_lintegral_eNorm hprod_meas.aestronglyMeasurable]
      have hfactor : ∀ p : α × Measure X, ‖f₁ p.1 * f₂ p.2‖ₑ = ‖f₁ p.1‖ₑ * ‖f₂ p.2‖ₑ :=
        fun p ↦ eNorm_mul _ _
      simp_rw [hfactor]
      rw [lintegral_prod_mul hf₁_meas.eNorm.aemeasurable hf₂_meas.eNorm.aemeasurable]
      have hf₁_int : ∫⁻ a, ‖f₁ a‖ₑ ∂ν = ENNReal.ofReal |d j| * ν (E j) := by
        have hf₁_eq : (fun a ↦ ‖f₁ a‖ₑ) = fun a ↦ (E j).indicator (fun _ ↦ ‖d j‖ₑ) a := by
          ext a; by_cases ha : a ∈ E j <;> simp [f₁, ha]
        rw [hf₁_eq, lintegral_indicator (hEB j).1, lintegral_const, Measure.restrict_apply_univ,
          Real.eNorm_eq_ofReal_abs]
      have hf₂_int : ∫⁻ μ, ‖f₂ μ‖ₑ ∂Λ.poissonLaw ≤ ENNReal.ofReal (δ j) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hf₂_meas.aestronglyMeasurable]
        exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (hw_err j).le
      rw [hf₁_int]
      have hle_prod : ENNReal.ofReal |d j| * ν (E j) * ∫⁻ μ, ‖f₂ μ‖ₑ ∂Λ.poissonLaw ≤
          ENNReal.ofReal |d j| * ENNReal.ofReal ((ν (E j)).toReal) * ENNReal.ofReal (δ j) := by
        rw [ENNReal.ofReal_toReal (hEB j).2.2.1.ne]
        gcongr
      refine hle_prod.trans ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hden_le : |d j| * (ν (E j)).toReal ≤ |d j| * (ν (E j)).toReal + 1 :=
        le_add_of_nonneg_right zero_le_one
      calc |d j| * (ν (E j)).toReal * δ j
          = (ε / (2 * ((m : ℝ) + 1))) * ((|d j| * (ν (E j)).toReal) /
              (|d j| * (ν (E j)).toReal + 1)) := by
            dsimp only [δ]; field_simp
        _ ≤ (ε / (2 * ((m : ℝ) + 1))) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hden_le) (by positivity)
        _ = ε / (2 * ((m : ℝ) + 1)) := mul_one _
    calc ∑ j : Fin m, eLpNorm (fun p : α × Measure X ↦ d j * (E j).indicator 1 p.1 *
            ((B j).indicator (fun _ ↦ (1 : ℝ)) p.2 -
              ∑ r : Fin (n j), w j r * realWickFun Λ (P j r).sets (P j r).coeff p.2))
            1 (ν.prod Λ.poissonLaw)
        ≤ ∑ _j : Fin m, ENNReal.ofReal (ε / (2 * ((m : ℝ) + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ENNReal.ofReal ((m : ℝ) * (ε / (2 * ((m : ℝ) + 1)))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hm1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) = (ε / 2) * ((m : ℝ) / ((m : ℝ) + 1)) := by
                field_simp
            _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hm1 (half_pos hε).le
            _ = ε / 2 := mul_one _
  rw [hsplit]
  refine (eLpNorm_add_le le_rfl).trans_lt ?_
  calc eLpNorm (fun p : α × Measure X ↦ g p.1 p.2 - R p) 1 (ν.prod Λ.poissonLaw) +
        eLpNorm (R - W) 1 (ν.prod Λ.poissonLaw)
      < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_lt_of_le
          (ne_of_lt (lt_of_le_of_lt hRW_err ENNReal.ofReal_lt_top)) herr_rect hRW_err
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end RealWickDensity

end PaperLib.ProbabilityTheory
