module

public import PaperLib.Topology.LocallyCompactGroupLie.NormalWeil.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Set Disintegration and Modular Conjugation for Normal-Subgroup Weil Quotients

This module extends Weil's quotient integral formula from compactly supported continuous functions
(`MeasureTheory.integral_eq_normalWeilFactor_mul_integral_normalWeilAvg`) to compact and
$\sigma$-compact subsets of a locally compact topological group $G$ with closed normal subgroup
$H \trianglelefteq G$, and establishes the modular conjugation scaling identity for coset sections
on unimodular groups.

## Main declarations

- `MeasureTheory.cosetSection`, `MeasureTheory.cosetSection_mk`: fiberwise $\mu_H$-measure
  $q = xH \mapsto \mu_H(\{y \in H : xy \in A\})$ on the quotient $G / H$.
- `MeasureTheory.cosetSection_mono`, `MeasureTheory.cosetSection_empty`,
  `MeasureTheory.cosetSection_eq_zero_of_notMem_image`,
  `MeasureTheory.cosetSection_iUnion_of_monotone`,
  `MeasureTheory.cosetSection_lt_top_of_isCompact`: basic monotonicity, support, upward continuity,
  and finiteness on compact sets.
- `MeasureTheory.upperSemicontinuous_cosetSection_of_isCompact`: upper semicontinuity (and hence
  Borel measurability) of `cosetSection μH K` for compact $K \subseteq G$.
- `MeasureTheory.measure_eq_normalWeilFactor_mul_lintegral_cosetSection_of_isCompact`: Weil's set
  disintegration formula
  $\mu_G(K) = c(\mu_G, \mu_H, \mu_{G/H}) \int_{G/H} \mathrm{cosetSection}_{\mu_H}(K)\,d\mu_{G/H}$
  for compact $K \subseteq G$.
- `MeasureTheory.measurable_cosetSection_of_isSigmaCompact`,
  `MeasureTheory.measure_eq_normalWeilFactor_mul_lintegral_cosetSection_of_isSigmaCompact`:
  extension of Borel measurability and Weil's set disintegration formula to $\sigma$-compact sets.
- `MeasureTheory.cosetSection_mul_singleton_right_of_unimodular`: right-translation scaling
  $\mathrm{cosetSection}_{\mu_H}(A\{g\})(xH) =
  \Delta_{G/H}(gH)\,\mathrm{cosetSection}_{\mu_H}(A)((xg^{-1})H)$ on locally compact unimodular
  groups.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory

section CosetSection

/-- Fiberwise $\mu_H$-measure of a subset $A \subseteq G$ along the left cosets of a subgroup
$H \le G$, defined via `Quotient.lift` when $\mu_H$ is left-invariant and zero otherwise. -/
noncomputable def cosetSection {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) (A : Set G) : (G ⧸ H) → ℝ≥0∞ := by
  classical
  exact if hμ : μH.IsMulLeftInvariant then
    Quotient.lift (fun x : G ↦ μH ((fun y : H ↦ x * y.1) ⁻¹' A)) fun x₁ x₂ hrel ↦ by
      have : μH.IsMulLeftInvariant := hμ
      let h : H := ⟨x₁⁻¹ * x₂, QuotientGroup.leftRel_apply.mp hrel⟩
      have heq : (fun y : H ↦ x₂ * y.1) ⁻¹' A =
          (h * ·) ⁻¹' ((fun y : H ↦ x₁ * y.1) ⁻¹' A) := by
        ext y
        simp only [Set.mem_preimage]
        change x₂ * y.1 ∈ A ↔ x₁ * ((x₁⁻¹ * x₂) * y.1) ∈ A
        rw [← mul_assoc, mul_inv_cancel_left]
      rw [heq, measure_preimage_mul]
  else 0

/-- Evaluation of `cosetSection` on a quotient class `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem cosetSection_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) [μH.IsMulLeftInvariant] (A : Set G) (x : G) :
    cosetSection μH A (QuotientGroup.mk x) = μH ((fun y : H ↦ x * y.1) ⁻¹' A) := by
  classical
  simp [cosetSection, ‹μH.IsMulLeftInvariant›]

private lemma cosetSection_of_not_isMulLeftInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} {μH : Measure H} (hμ : ¬ μH.IsMulLeftInvariant)
    (A : Set G) : cosetSection μH A = 0 := by
  classical
  simp [cosetSection, hμ]

/-- Monotonicity of `cosetSection` with respect to subset inclusion. -/
theorem cosetSection_mono {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) {A B : Set G} (hAB : A ⊆ B) :
    cosetSection μH A ≤ cosetSection μH B := by
  intro q
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [cosetSection_mk, cosetSection_mk]
      exact measure_mono (Set.preimage_mono hAB)
  · simp [cosetSection_of_not_isMulLeftInvariant hμ]

/-- The coset section measure of the empty set is identically zero. -/
@[simp]
theorem cosetSection_empty {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) :
    cosetSection μH ∅ = 0 := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => simp
  · exact cosetSection_of_not_isMulLeftInvariant hμ ∅

/-- Outside the quotient image of $A$, `cosetSection μH A` vanishes. -/
theorem cosetSection_eq_zero_of_notMem_image {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) {A : Set G} {q : G ⧸ H}
    (hq : q ∉ (QuotientGroup.mk : G → G ⧸ H) '' A) :
    cosetSection μH A q = 0 := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [cosetSection_mk]
      have hemp : (fun y : H ↦ x * y.1) ⁻¹' A = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hxy
        apply hq
        refine ⟨x * y.1, hxy, QuotientGroup.eq.mpr ?_⟩
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact H.inv_mem y.2
      rw [hemp, measure_empty]
  · simp [cosetSection_of_not_isMulLeftInvariant hμ]

/-- Monotone upward continuity of `cosetSection` along increasing sequences of subsets. -/
theorem cosetSection_iUnion_of_monotone {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) {K : ℕ → Set G} (hK : Monotone K)
    (q : G ⧸ H) :
    cosetSection μH (⋃ n, K n) q = ⨆ n, cosetSection μH (K n) q := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp_rw [cosetSection_mk]
      rw [Set.preimage_iUnion]
      have hmono : Monotone fun n ↦ (fun y : H ↦ x * y.1) ⁻¹' K n :=
        fun m n hmn ↦ Set.preimage_mono (hK hmn)
      exact hmono.measure_iUnion
  · simp [cosetSection_of_not_isMulLeftInvariant hμ]

/-- For a closed subgroup $H \le G$ and a measure $\mu_H$ finite on compact sets, every coset
section of a compact set $K \subseteq G$ has finite $\mu_H$-measure. -/
theorem cosetSection_lt_top_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    (hH : IsClosed (H : Set G)) {K : Set G} (hK : IsCompact K) (q : G ⧸ H) :
    cosetSection μH K q < ⊤ := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [cosetSection_mk]
      refine lt_of_le_of_lt (measure_mono (t := Subtype.val ⁻¹' ({x⁻¹} * K)) fun y hy ↦ ?_)
        (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
          ((isCompact_singleton (x := x⁻¹)).mul hK)).measure_lt_top
      exact ⟨x⁻¹, rfl, x * y.1, hy, by group⟩
  · simp [cosetSection_of_not_isMulLeftInvariant hμ]

end CosetSection

section CompactAndSigmaCompactWeil

private lemma exists_tube_nhd_of_isOpen_slice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {K : Set G} (hK : IsCompact K) (x₀ : G) {W : Set H} (hWo : IsOpen W)
    (hSW : (fun y : H ↦ x₀ * y.1) ⁻¹' K ⊆ W) :
    ∃ (U_G V_G : Set G), IsOpen U_G ∧ IsOpen V_G ∧ x₀ ∈ U_G ∧ K ⊆ V_G ∧
      ∀ x ∈ U_G, (fun y : H ↦ x * y.1) ⁻¹' V_G ⊆ W := by
  obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hWo
  let VG₀ : Set G := ((x₀ * ·) '' (H : Set G))ᶜ ∪ ((x₀ * ·) '' O)
  have hVG₀_open : IsOpen VG₀ :=
    ((Homeomorph.mulLeft x₀).isClosed_image.mpr hH).isOpen_compl.union
      ((Homeomorph.mulLeft x₀).isOpenMap O hOo)
  have hK_VG₀ : K ⊆ VG₀ := by
    intro z hz
    by_cases hzH : z ∈ (x₀ * ·) '' (H : Set G)
    · obtain ⟨y, hyH, rfl⟩ := hzH
      have hyW : (⟨y, hyH⟩ : H) ∈ Subtype.val ⁻¹' O := hSW hz
      exact Or.inr ⟨y, hyW, rfl⟩
    · exact Or.inl hzH
  have hN_open : IsOpen {p : G × G | p.1 * p.2 ∈ VG₀} :=
    hVG₀_open.preimage (continuous_fst.mul continuous_snd)
  have htube : ({1} : Set G) ×ˢ K ⊆ {p : G × G | p.1 * p.2 ∈ VG₀} := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simpa using hK_VG₀ hz
  obtain ⟨U₁, V_G, hU₁o, hVGo, h1U₁, hKV, hU₁V⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open htube
  let U_G : Set G := {x : G | (x * x₀⁻¹)⁻¹ ∈ U₁}
  have hUGo : IsOpen U_G :=
    hU₁o.preimage ((continuous_id.mul continuous_const).inv)
  have hx₀U : x₀ ∈ U_G := by
    change (x₀ * x₀⁻¹)⁻¹ ∈ U₁
    simpa using h1U₁ rfl
  refine ⟨U_G, V_G, hUGo, hVGo, hx₀U, hKV, fun x hxU y hyV ↦ ?_⟩
  have hprod : x₀ * y.1 ∈ VG₀ := by
    have hmul : (x * x₀⁻¹)⁻¹ * (x * y.1) ∈ VG₀ := hU₁V (Set.mk_mem_prod hxU hyV)
    have heq : (x * x₀⁻¹)⁻¹ * (x * y.1) = x₀ * y.1 := by group
    rwa [heq] at hmul
  rcases hprod with hnotH | ⟨y', hy'O, hy'eq⟩
  · exact False.elim (hnotH ⟨y.1, y.2, rfl⟩)
  · have hy_eq : y' = y.1 := mul_left_cancel hy'eq
    rw [Set.mem_preimage, ← hy_eq]
    exact hy'O

/-- For a closed subgroup $H \le G$, a regular Radon measure $\mu_H$, and a compact subset
$K \subseteq G$, the coset section function `cosetSection μH K` is upper semicontinuous. -/
theorem upperSemicontinuous_cosetSection_of_isCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) [μH.OuterRegular]
    (hH : IsClosed (H : Set G)) {K : Set G} (hK : IsCompact K) :
    UpperSemicontinuous (cosetSection μH K) := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    intro q₀ c hc
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    rw [cosetSection_mk, Set.measure_eq_iInf_isOpen _ μH] at hc
    simp only [iInf_lt_iff, exists_prop] at hc
    obtain ⟨W, hSW, hWo, hWc⟩ := hc
    obtain ⟨U_G, V_G, hUGo, _, hx₀U, hKV, hsub⟩ :=
      exists_tube_nhd_of_isOpen_slice hH hK x₀ hWo hSW
    have hQo : IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' U_G) :=
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap U_G hUGo
    refine Filter.mem_of_superset (hQo.mem_nhds ⟨x₀, hx₀U, rfl⟩) ?_
    rintro q ⟨x, hxU, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [cosetSection_mk]
    exact lt_of_le_of_lt
      (measure_mono ((Set.preimage_mono hKV).trans (hsub x hxU))) hWc
  · rw [cosetSection_of_not_isMulLeftInvariant hμ]
    exact upperSemicontinuous_const

private lemma integrable_normalWeilAvg_slice' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
    {f : G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (x : G) :
    Integrable (fun y : H ↦ f (x * y.1)) μH := by
  refine (hf.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_singleton (x := x⁻¹)).mul hfc)) fun y hy ↦ ?_
  exact ⟨x⁻¹, rfl, x * y.1, subset_tsupport f hy, by group⟩

private lemma normalWeilAvg_nonneg' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) {f : G → ℝ} (hf : 0 ≤ f) (q : G ⧸ H) :
    0 ≤ normalWeilAvg μH f q := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalWeilAvg_mk]
      exact integral_nonneg fun y ↦ hf (x * y.1)
  · simp [normalWeilAvg, hμ]

private lemma lintegral_ofReal_eq_normalWeilFactor_mul_lintegral_ofReal_normalWeilAvg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G))
    {f : G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf_nn : 0 ≤ f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μG =
      ENNReal.ofReal (normalWeilFactor μG μH μQ) *
        ∫⁻ q, ENNReal.ofReal (normalWeilAvg μH f q) ∂μQ := by
  have hc_pos : 0 < normalWeilFactor μG μH μQ := normalWeilFactor_pos μG μH μQ hH
  have hG : ENNReal.ofReal (∫ x, f x ∂μG) = ∫⁻ x, ENNReal.ofReal (f x) ∂μG :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
      (Eventually.of_forall hf_nn)
  have hQ_int : Integrable (normalWeilAvg μH f) μQ :=
    (hf.normalWeilAvg μH hfc hH).integrable_of_hasCompactSupport
      (hfc.normalWeilAvg μH hH)
  have hQ : ENNReal.ofReal (∫ q, normalWeilAvg μH f q ∂μQ) =
      ∫⁻ q, ENNReal.ofReal (normalWeilAvg μH f q) ∂μQ :=
    ofReal_integral_eq_lintegral_ofReal hQ_int
      (Eventually.of_forall (normalWeilAvg_nonneg' μH hf_nn))
  rw [← hG, ← hQ, ← ENNReal.ofReal_mul hc_pos.le,
    integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH hf hfc]

private lemma exists_compact_nhd_of_isCompact {G : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] {K : Set G} (hK : IsCompact K) :
    ∃ K₀ : Set G, IsCompact K₀ ∧ K ⊆ interior K₀ := by
  have hcov (x : G) : ∃ C : Set G, IsCompact C ∧ x ∈ interior C := by
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    exact ⟨C, hC, mem_interior_iff_mem_nhds.mpr hnhds⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ interior (C x))
    (fun _ ↦ isOpen_interior) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hCi x⟩
  refine ⟨⋃ x ∈ s, C x, s.isCompact_biUnion fun x _ ↦ hCc x, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  exact interior_mono (Set.subset_biUnion_of_mem hys) hxy

private lemma le_lintegral_ofReal_of_eqOn_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} {g : α → ℝ} (hg : Measurable g)
    (hs : ∀ a ∈ s, g a = 1) :
    μ s ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  have hsub : s ⊆ {a : α | 1 ≤ ENNReal.ofReal (g a)} := fun a ha ↦ by
    rw [Set.mem_ofPred_eq, hs a ha, ENNReal.ofReal_one]
  calc μ s ≤ μ {a : α | 1 ≤ ENNReal.ofReal (g a)} := measure_mono hsub
    _ = 1 * μ {a : α | 1 ≤ ENNReal.ofReal (g a)} := (one_mul _).symm
    _ ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ :=
      mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp hg) 1

private lemma lintegral_finset_const_mul_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (δ : ℝ≥0∞) (S : Finset ℕ) (E : ℕ → Set α)
    (hE : ∀ k, MeasurableSet (E k)) :
    ∫⁻ a, ∑ k ∈ S, δ * (E k).indicator 1 a ∂μ = ∑ k ∈ S, δ * μ (E k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hmk : Measurable fun a ↦ δ * (E k).indicator 1 a :=
      measurable_const.mul (measurable_const.indicator (hE k))
    rw [lintegral_add_left hmk, ih]
    congr 1
    have heq : (fun a ↦ δ * (E k).indicator 1 a) = (E k).indicator (fun _ ↦ δ) :=
      funext fun a ↦ by by_cases h : a ∈ E k <;> simp [h]
    rw [heq, lintegral_indicator_const (hE k) δ]

private lemma measure_le_of_isOpen_superset_isCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) {K V : Set G} (hK : IsCompact K)
    (hVo : IsOpen V) (hKV : K ⊆ V) :
    μG K ≤ ENNReal.ofReal (normalWeilFactor μG μH μQ) * ∫⁻ q, cosetSection μH V q ∂μQ := by
  obtain ⟨⟨f, hf_cont⟩, hf_one, hf_zero, hf_comp, hf_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK hVo.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hKV)
  have hf_nn : 0 ≤ f := fun x ↦ (hf_Icc x).1
  have hQ_le : ∀ q : G ⧸ H,
      ENNReal.ofReal (normalWeilAvg μH f q) ≤ cosetSection μH V q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalWeilAvg_mk, cosetSection_mk,
        ofReal_integral_eq_lintegral_ofReal
          (integrable_normalWeilAvg_slice' hH hf_cont hf_comp x)
          (Eventually.of_forall fun y ↦ hf_nn _)]
      have hle : (fun y : H ↦ ENNReal.ofReal (f (x * y.1))) ≤
          ((fun y : H ↦ x * y.1) ⁻¹' V).indicator 1 := by
        intro y
        by_cases hyV : x * y.1 ∈ V
        · have hyV' : y ∈ (fun y : H ↦ x * y.1) ⁻¹' V := hyV
          have hfx : f (x * y.1) ≤ 1 := (hf_Icc (x * y.1)).2
          simp only [hyV', Set.indicator_of_mem, Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr hfx
        · have hf0 : f (x * y.1) = 0 := hf_zero hyV
          simp [hyV, hf0]
      exact (lintegral_mono hle).trans
        ((lintegral_indicator_const_le _ 1).trans_eq (one_mul _))
  calc μG K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μG :=
        le_lintegral_ofReal_of_eqOn_one μG hf_cont.measurable fun x hx ↦ hf_one hx
    _ = ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ∫⁻ q, ENNReal.ofReal (normalWeilAvg μH f q) ∂μQ :=
        lintegral_ofReal_eq_normalWeilFactor_mul_lintegral_ofReal_normalWeilAvg
          μG μH μQ hH hf_cont hf_comp hf_nn
    _ ≤ ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ∫⁻ q, cosetSection μH V q ∂μQ :=
        mul_right_mono (lintegral_mono hQ_le)

/-- **Weil's set disintegration formula on compact sets**: for a closed normal subgroup
$H \trianglelefteq G$ and a compact subset $K \subseteq G$,
$\mu_G(K) = c(\mu_G, \mu_H, \mu_{G/H}) \int_{G/H} \mathrm{cosetSection}_{\mu_H}(K)\,d\mu_{G/H}$. -/
theorem measure_eq_normalWeilFactor_mul_lintegral_cosetSection_of_isCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure] [μQ.Regular]
    (hH : IsClosed (H : Set G)) {K : Set G} (hK : IsCompact K) :
    μG K = ENNReal.ofReal (normalWeilFactor μG μH μQ) * ∫⁻ q, cosetSection μH K q ∂μQ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (normalWeilFactor μG μH μQ)
  have hge : c * ∫⁻ q, cosetSection μH K q ∂μQ ≤ μG K := by
    rw [Set.measure_eq_iInf_isOpen K μG]
    refine le_iInf₂ fun U hKU ↦ le_iInf fun hUo ↦ ?_
    obtain ⟨⟨f, hf_cont⟩, hf_one, hf_zero, hf_comp, hf_Icc⟩ :=
      exists_continuous_one_zero_of_isCompact hK hUo.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hKU)
    have hf_nn : 0 ≤ f := fun x ↦ (hf_Icc x).1
    have hQ_le : ∀ q : G ⧸ H,
        cosetSection μH K q ≤ ENNReal.ofReal (normalWeilAvg μH f q) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        rw [cosetSection_mk, normalWeilAvg_mk,
          ofReal_integral_eq_lintegral_ofReal
            (integrable_normalWeilAvg_slice' hH hf_cont hf_comp x)
            (Eventually.of_forall fun y ↦ hf_nn _)]
        exact le_lintegral_ofReal_of_eqOn_one μH
          (hf_cont.comp (continuous_const.mul continuous_subtype_val)).measurable
          fun y hy ↦ hf_one hy
    have hG_le : ∫⁻ x, ENNReal.ofReal (f x) ∂μG ≤ μG U := by
      have hle : (fun x : G ↦ ENNReal.ofReal (f x)) ≤ U.indicator 1 := fun x ↦ by
        by_cases hxU : x ∈ U
        · have hfx : f x ≤ 1 := (hf_Icc x).2
          simp only [hxU, Set.indicator_of_mem, Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr hfx
        · have hf0 : f x = 0 := hf_zero hxU
          simp [hxU, hf0]
      exact (lintegral_mono hle).trans_eq (lintegral_indicator_one hUo.measurableSet)
    calc c * ∫⁻ q, cosetSection μH K q ∂μQ
        ≤ c * ∫⁻ q, ENNReal.ofReal (normalWeilAvg μH f q) ∂μQ :=
          mul_right_mono (lintegral_mono hQ_le)
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μG :=
          (lintegral_ofReal_eq_normalWeilFactor_mul_lintegral_ofReal_normalWeilAvg
            μG μH μQ hH hf_cont hf_comp hf_nn).symm
      _ ≤ μG U := hG_le
  have hle : μG K ≤ c * ∫⁻ q, cosetSection μH K q ∂μQ := by
    classical
    let φ : G ⧸ H → ℝ≥0∞ := cosetSection μH K
    have hφ_usc : UpperSemicontinuous φ :=
      upperSemicontinuous_cosetSection_of_isCompact μH hH hK
    have hφ_fin : ∀ q, φ q < ⊤ := cosetSection_lt_top_of_isCompact μH hH hK
    obtain ⟨K₀, hK₀_comp, hK_intK₀⟩ := exists_compact_nhd_of_isCompact hK
    let Q₀ : Set (G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) '' K₀
    have hQ₀_comp : IsCompact Q₀ := hK₀_comp.image QuotientGroup.continuous_mk
    have hQ₀_fin : μQ Q₀ < ⊤ := hQ₀_comp.measure_lt_top
    have hex_M : ∃ M : ℕ, 1 ≤ M ∧ ∀ q ∈ Q₀, φ q < (M : ℝ≥0∞) := by
      obtain ⟨s, hs⟩ := hQ₀_comp.elim_finite_subcover (fun n : ℕ ↦ {q | φ q < (n : ℝ≥0∞)})
        (fun n ↦ hφ_usc.isOpen_preimage (n : ℝ≥0∞))
        fun q _ ↦ by
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hφ_fin q).ne
          exact Set.mem_iUnion.mpr ⟨n, hn⟩
      refine ⟨max 1 (s.sup id), le_max_left 1 _, fun q hq ↦ ?_⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs hq)
      obtain ⟨hns, hqn⟩ := Set.mem_iUnion.mp hn
      have hn_le : (n : ℝ≥0∞) ≤ (max 1 (s.sup id) : ℕ) :=
        Nat.cast_le.mpr (le_trans (Finset.le_sup (f := id) hns) (le_max_right 1 _))
      exact lt_of_lt_of_le hqn hn_le
    obtain ⟨M, hM1, hφ_lt_M⟩ := hex_M
    suffices happrox : ∀ ε : ℝ≥0, 0 < ε → μG K ≤ c * (∫⁻ q, φ q ∂μQ + (ε : ℝ≥0∞)) by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hc1_ne : c + 1 ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_lt_top.ne, ENNReal.one_ne_top⟩
      have hdiv_ne : (ε : ℝ≥0∞) / (c + 1) ≠ ⊤ :=
        ENNReal.div_ne_top ENNReal.coe_ne_top (by positivity)
      let ε' : ℝ≥0 := ((ε : ℝ≥0∞) / (c + 1)).toNNReal
      have hε'_pos : 0 < ε' := by
        rw [ENNReal.toNNReal_pos_iff]
        exact ⟨ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hc1_ne, hdiv_ne.lt_top⟩
      calc μG K ≤ c * (∫⁻ q, φ q ∂μQ + (ε' : ℝ≥0∞)) := happrox ε' hε'_pos
        _ = c * ∫⁻ q, φ q ∂μQ + c * (ε' : ℝ≥0∞) := mul_add _ _ _
        _ ≤ c * ∫⁻ q, φ q ∂μQ + (ε : ℝ≥0∞) := by
          gcongr
          calc c * (ε' : ℝ≥0∞) ≤ (c + 1) * ((ε : ℝ≥0∞) / (c + 1)) :=
                mul_le_mul' le_self_add (ENNReal.coe_toNNReal hdiv_ne).le
            _ ≤ (ε : ℝ≥0∞) := ENNReal.mul_div_le
    intro ε hε
    have hbound_ne : (μQ Q₀ * 2) / (ε : ℝ≥0∞) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.div_ne_top (ENNReal.mul_ne_top hQ₀_fin.ne ENNReal.ofNat_ne_top)
          (ENNReal.coe_ne_zero.mpr hε.ne'), ENNReal.one_ne_top⟩
    obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_gt hbound_ne
    let N : ℕ := max 1 N₀
    have hN_pos : (0 : ℝ≥0∞) < (N : ℝ≥0∞) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀))
    let δ : ℝ≥0∞ := 1 / (N : ℝ≥0∞)
    have hδQ₀ : δ * μQ Q₀ ≤ (ε : ℝ≥0∞) / 2 := by
      calc δ * μQ Q₀ = μQ Q₀ / (N : ℝ≥0∞) := by simp [δ, div_eq_mul_inv, mul_comm]
        _ = (μQ Q₀ * 2) / ((N : ℝ≥0∞) * 2) :=
          (ENNReal.mul_div_mul_right _ _ two_ne_zero ENNReal.ofNat_ne_top).symm
        _ ≤ (ε : ℝ≥0∞) / 2 := by
          rw [ENNReal.div_le_iff_le_mul
            (Or.inr (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero))
            (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofNat_ne_top))]
          have hN_ge : (μQ Q₀ * 2) / (ε : ℝ≥0∞) ≤ (N : ℝ≥0∞) :=
            le_trans le_self_add (le_trans hN₀.le (Nat.cast_le.mpr (le_max_right 1 N₀)))
          rw [ENNReal.div_le_iff_le_mul
            (Or.inr (ENNReal.natCast_ne_top N))
            (Or.inl ENNReal.coe_ne_top)] at hN_ge
          calc μQ Q₀ * 2 ≤ (N : ℝ≥0∞) * (ε : ℝ≥0∞) := hN_ge
            _ = ((ε : ℝ≥0∞) / 2 * 2) * (N : ℝ≥0∞) := by
              rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
            _ = (ε : ℝ≥0∞) / 2 * ((N : ℝ≥0∞) * 2) := by ring
    let L : ℕ := M * N
    have hL_pos : 0 < L := Nat.mul_pos (lt_of_lt_of_le zero_lt_one hM1)
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀))
    have hLδ : (L : ℝ≥0∞) * δ = (M : ℝ≥0∞) := by
      simp only [L, Nat.cast_mul, δ, div_eq_mul_inv, one_mul]
      rw [mul_assoc, ENNReal.mul_inv_cancel hN_pos.ne' (ENNReal.natCast_ne_top N), mul_one]
    have hφ_lt_Lδ : ∀ q ∈ Q₀, φ q < (L : ℝ≥0∞) * δ := fun q hq ↦ by
      rw [hLδ]
      exact hφ_lt_M q hq
    let F : ℕ → Set (G ⧸ H) := fun k ↦ Q₀ ∩ {q | (k : ℝ≥0∞) * δ ≤ φ q}
    have hF_comp : ∀ k, IsCompact (F k) := fun k ↦ by
      have hset : {q | (k : ℝ≥0∞) * δ ≤ φ q} = (φ ⁻¹' Set.Iio ((k : ℝ≥0∞) * δ))ᶜ := by
        ext q
        simp
      rw [show F k = Q₀ ∩ {q | (k : ℝ≥0∞) * δ ≤ φ q} from rfl, hset]
      exact hQ₀_comp.inter_right (hφ_usc.isOpen_preimage ((k : ℝ≥0∞) * δ)).isClosed_compl
    let η : ℝ≥0∞ := ((ε : ℝ≥0∞) / 2) / ((L : ℝ≥0∞) * δ + 1)
    have hη_pos : 0 < η := by
      have hLδ1_ne : (L : ℝ≥0∞) * δ + 1 ≠ ⊤ := by
        rw [hLδ]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.one_ne_top⟩
      exact ENNReal.div_pos
        (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') ENNReal.ofNat_ne_top).ne' hLδ1_ne
    have hG_ex : ∀ k : ℕ, ∃ U : Set (G ⧸ H),
        F k ⊆ U ∧ IsOpen U ∧ μQ U < μQ (F k) + η := by
      intro k
      have hFk_fin : μQ (F k) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hQ₀_fin
      have hinf : μQ (F k) < μQ (F k) + η := ENNReal.lt_add_right hFk_fin.ne hη_pos.ne'
      conv_lhs at hinf => rw [Set.measure_eq_iInf_isOpen (F k) μQ]
      simp only [iInf_lt_iff, exists_prop] at hinf
      exact hinf
    choose G_sup hFG hGo hGμ using hG_ex
    have hq_nhd : ∀ q₀ ∈ Q₀, ∃ (U_Q : Set (G ⧸ H)) (V_G : Set G),
        IsOpen U_Q ∧ IsOpen V_G ∧ q₀ ∈ U_Q ∧ K ⊆ V_G ∧
          ∀ q ∈ U_Q, cosetSection μH V_G q ≤ ∑ k ∈ Finset.range L, δ * (G_sup k).indicator 1 q := by
      intro q₀ hq₀
      obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
      let S_idx : Finset ℕ :=
        (Finset.range L).filter fun k ↦ (k : ℝ≥0∞) * δ ≤ φ (QuotientGroup.mk x₀)
      have h0_mem : 0 ∈ S_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_pos, by simp⟩
      let m₀ : ℕ := S_idx.max' ⟨0, h0_mem⟩
      have hm₀_mem : m₀ ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
      have hm₀_lt : m₀ < L := Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1
      have hm₀_le : (m₀ : ℝ≥0∞) * δ ≤ φ (QuotientGroup.mk x₀) :=
        (Finset.mem_filter.mp hm₀_mem).2
      have hlt_m₀1 : φ (QuotientGroup.mk x₀) < ((m₀ + 1 : ℕ) : ℝ≥0∞) * δ := by
        by_contra hge_m₀1
        push Not at hge_m₀1
        by_cases hm₀1_lt : m₀ + 1 < L
        · have hmem : m₀ + 1 ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀1_lt, hge_m₀1⟩
          exact Nat.not_succ_le_self m₀ (Finset.le_max' S_idx (m₀ + 1) hmem)
        · have hL_le : L ≤ m₀ + 1 := Nat.not_lt.mp hm₀1_lt
          have hL_le' : (L : ℝ≥0∞) * δ ≤ φ (QuotientGroup.mk x₀) :=
            le_trans (mul_left_mono (Nat.cast_le.mpr hL_le)) hge_m₀1
          exact (hφ_lt_Lδ _ hq₀).not_ge hL_le'
      dsimp only [φ] at hlt_m₀1
      rw [cosetSection_mk, Set.measure_eq_iInf_isOpen _ μH] at hlt_m₀1
      simp only [iInf_lt_iff, exists_prop] at hlt_m₀1
      obtain ⟨W, hSW, hWo, hWc⟩ := hlt_m₀1
      obtain ⟨U_G, V_G, hUGo, hVGo, hx₀U, hKV, hsub⟩ :=
        exists_tube_nhd_of_isOpen_slice hH hK x₀ hWo hSW
      let U₁ : Set (G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) '' U_G
      have hU₁o : IsOpen U₁ := QuotientGroup.isOpenQuotientMap_mk.isOpenMap U_G hUGo
      let U₂ : Set (G ⧸ H) := ⋂ k ∈ Finset.range (m₀ + 1), G_sup k
      have hU₂o : IsOpen U₂ := isOpen_biInter_finset fun k _ ↦ hGo k
      have hq₀U₂ : QuotientGroup.mk x₀ ∈ U₂ := by
        refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
        refine hFG k ⟨hq₀, ?_⟩
        exact le_trans
          (mul_left_mono (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
          hm₀_le
      refine ⟨U₁ ∩ U₂, V_G, hU₁o.inter hU₂o, hVGo, ⟨⟨x₀, hx₀U, rfl⟩, hq₀U₂⟩, hKV,
        fun q ⟨hq₁, hq₂⟩ ↦ ?_⟩
      obtain ⟨x, hxU, rfl⟩ := hq₁
      have hsec_le : cosetSection μH V_G (QuotientGroup.mk x) ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) * δ := by
        rw [cosetSection_mk]
        exact (measure_mono (hsub x hxU)).trans hWc.le
      have hsum_ge : ((m₀ + 1 : ℕ) : ℝ≥0∞) * δ ≤
          ∑ k ∈ Finset.range L, δ * (G_sup k).indicator 1 (QuotientGroup.mk x) := by
        have hsub_fin : Finset.range (m₀ + 1) ⊆ Finset.range L :=
          Finset.range_mono (Nat.succ_le_of_lt hm₀_lt)
        calc ((m₀ + 1 : ℕ) : ℝ≥0∞) * δ
            = ∑ k ∈ Finset.range (m₀ + 1), δ := by simp
          _ = ∑ k ∈ Finset.range (m₀ + 1), δ * (G_sup k).indicator 1 (QuotientGroup.mk x) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hmem : QuotientGroup.mk x ∈ G_sup k := Set.mem_iInter₂.mp hq₂ k hk
              simp [hmem]
          _ ≤ ∑ k ∈ Finset.range L, δ * (G_sup k).indicator 1 (QuotientGroup.mk x) :=
              Finset.sum_le_sum_of_subset hsub_fin
      exact hsec_le.trans hsum_ge
    choose U_Q V_G hUQo hVGo hqU hKV hU_bound using hq_nhd
    obtain ⟨s, hs⟩ := hQ₀_comp.elim_finite_subcover
      (fun q : Q₀ ↦ U_Q q.1 q.2) (fun q ↦ hUQo q.1 q.2)
      fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqU q hq⟩
    let V : Set G := interior K₀ ∩ ⋂ q ∈ s, V_G q.1 q.2
    have hVo : IsOpen V := isOpen_interior.inter (isOpen_biInter_finset fun q _ ↦ hVGo q.1 q.2)
    have hKV_all : K ⊆ V :=
      Set.subset_inter hK_intK₀ (Set.subset_iInter₂ fun q _ ↦ hKV q.1 q.2)
    have hVK₀ : V ⊆ K₀ := Set.inter_subset_left.trans interior_subset
    have hpt_bound : ∀ q : G ⧸ H,
        cosetSection μH V q ≤ ∑ k ∈ Finset.range L, δ * (G_sup k).indicator 1 q := by
      intro q
      by_cases hqQ₀ : q ∈ Q₀
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hqQ₀)
        obtain ⟨his, hqi⟩ := Set.mem_iUnion.mp hi
        have hV_sub : V ⊆ V_G i.1 i.2 :=
          Set.inter_subset_right.trans (Set.biInter_subset_of_mem his)
        exact (cosetSection_mono μH hV_sub q).trans (hU_bound i.1 i.2 q hqi)
      · have hnotV : q ∉ (QuotientGroup.mk : G → G ⧸ H) '' V := fun hmem ↦
          hqQ₀ (Set.image_mono hVK₀ hmem)
        rw [cosetSection_eq_zero_of_notMem_image μH hnotV]
        exact zero_le
    have hlint_V : ∫⁻ q, cosetSection μH V q ∂μQ ≤
        ∑ k ∈ Finset.range L, δ * μQ (G_sup k) :=
      (lintegral_mono hpt_bound).trans_eq
        (lintegral_finset_const_mul_indicator μQ δ _ G_sup fun k ↦ (hGo k).measurableSet)
    have hlayer_pt : ∀ q : G ⧸ H,
        ∑ k ∈ Finset.range L, δ * (F k).indicator 1 q ≤ δ * Q₀.indicator 1 q + φ q := by
      intro q
      by_cases hqQ₀ : q ∈ Q₀
      · simp only [hqQ₀, Set.indicator_of_mem, Pi.one_apply, mul_one]
        let T : Finset ℕ := (Finset.range L).filter fun k ↦ q ∈ F k
        have hsum_T : ∑ k ∈ Finset.range L, δ * (F k).indicator 1 q = (T.card : ℝ≥0∞) * δ := by
          have hrewrite : ∀ k ∈ Finset.range L,
              δ * (F k).indicator 1 q = if q ∈ F k then δ else 0 := by
            intro k _
            by_cases hk : q ∈ F k <;> simp [hk]
          rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
          simp [T]
        rw [hsum_T]
        rcases Nat.eq_zero_or_pos T.card with h0 | hpos
        · simp [h0]
        · have hsub_le : T.card - 1 ∈ T := by
            by_contra hnot
            have hT_sub : T ⊆ Finset.range (T.card - 1) := by
              intro k hk
              rw [Finset.mem_range]
              by_contra hge
              push Not at hge
              have hmem_k := Finset.mem_filter.mp hk
              have hkL : k < L := Finset.mem_range.mp hmem_k.1
              have hkF : (k : ℝ≥0∞) * δ ≤ φ q := hmem_k.2.2
              have hmem1 : T.card - 1 ∈ T := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (lt_of_le_of_lt hge hkL),
                  hqQ₀, le_trans (mul_left_mono (Nat.cast_le.mpr hge)) hkF⟩
              exact hnot hmem1
            have hcard_lt : T.card < T.card := by
              calc T.card ≤ (Finset.range (T.card - 1)).card := Finset.card_le_card hT_sub
                _ = T.card - 1 := Finset.card_range _
                _ < T.card := Nat.sub_lt hpos zero_lt_one
            exact lt_irrefl _ hcard_lt
          have hle_φ : ((T.card - 1 : ℕ) : ℝ≥0∞) * δ ≤ φ q :=
            (Finset.mem_filter.mp hsub_le).2.2
          have hcard_eq : (T.card : ℝ≥0∞) * δ = δ + ((T.card - 1 : ℕ) : ℝ≥0∞) * δ := by
            have hc1 : T.card = 1 + (T.card - 1) := (Nat.add_sub_of_le hpos).symm
            conv_lhs => rw [hc1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rw [hcard_eq]
          gcongr
      · have hnotF : ∀ k, q ∉ F k := fun k hk ↦ hqQ₀ hk.1
        simp [hqQ₀, hnotF]
    have hlayer_int : ∑ k ∈ Finset.range L, δ * μQ (F k) ≤ δ * μQ Q₀ + ∫⁻ q, φ q ∂μQ := by
      calc ∑ k ∈ Finset.range L, δ * μQ (F k)
          = ∫⁻ q, ∑ k ∈ Finset.range L, δ * (F k).indicator 1 q ∂μQ :=
            (lintegral_finset_const_mul_indicator μQ δ _ F
              fun k ↦ (hF_comp k).measurableSet).symm
        _ ≤ ∫⁻ q, (δ * Q₀.indicator 1 q + φ q) ∂μQ := lintegral_mono hlayer_pt
        _ = δ * μQ Q₀ + ∫⁻ q, φ q ∂μQ := by
            have hmQ₀ : Measurable fun q ↦ δ * Q₀.indicator 1 q :=
              measurable_const.mul (measurable_const.indicator hQ₀_comp.measurableSet)
            rw [lintegral_add_left hmQ₀]
            congr 1
            have heq : (fun q ↦ δ * Q₀.indicator 1 q) = Q₀.indicator (fun _ ↦ δ) :=
              funext fun q ↦ by by_cases h : q ∈ Q₀ <;> simp [h]
            rw [heq, lintegral_indicator_const hQ₀_comp.measurableSet δ]
    have hslack : ∑ k ∈ Finset.range L, δ * η ≤ (ε : ℝ≥0∞) / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      calc ((L : ℝ≥0∞) * δ) * η
          ≤ ((L : ℝ≥0∞) * δ + 1) * (((ε : ℝ≥0∞) / 2) / ((L : ℝ≥0∞) * δ + 1)) :=
            mul_left_mono le_self_add
        _ ≤ (ε : ℝ≥0∞) / 2 := ENNReal.mul_div_le
    calc μG K ≤ c * ∫⁻ q, cosetSection μH V q ∂μQ :=
          measure_le_of_isOpen_superset_isCompact μG μH μQ hH hK hVo hKV_all
      _ ≤ c * ∑ k ∈ Finset.range L, δ * μQ (G_sup k) := mul_right_mono hlint_V
      _ ≤ c * ∑ k ∈ Finset.range L, δ * (μQ (F k) + η) :=
          mul_right_mono (Finset.sum_le_sum fun k _ ↦ mul_right_mono (hGμ k).le)
      _ = c * (∑ k ∈ Finset.range L, δ * μQ (F k) + ∑ k ∈ Finset.range L, δ * η) := by
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ c * ((δ * μQ Q₀ + ∫⁻ q, φ q ∂μQ) + (ε : ℝ≥0∞) / 2) :=
          mul_right_mono (add_le_add hlayer_int hslack)
      _ ≤ c * (∫⁻ q, φ q ∂μQ + (ε : ℝ≥0∞)) := by
          refine mul_right_mono ?_
          calc (δ * μQ Q₀ + ∫⁻ q, φ q ∂μQ) + (ε : ℝ≥0∞) / 2
              = ∫⁻ q, φ q ∂μQ + (δ * μQ Q₀ + (ε : ℝ≥0∞) / 2) := by ac_rfl
            _ ≤ ∫⁻ q, φ q ∂μQ + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by gcongr
            _ = ∫⁻ q, φ q ∂μQ + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  exact le_antisymm hle hge

/-- For a closed subgroup $H \le G$, a regular Radon measure $\mu_H$, and a $\sigma$-compact
subset $A \subseteq G$, the coset section function `cosetSection μH A` is Borel measurable. -/
theorem measurable_cosetSection_of_isSigmaCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) [μH.OuterRegular]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hH : IsClosed (H : Set G)) {A : Set G} (hA : IsSigmaCompact A) :
    Measurable (cosetSection μH A) := by
  obtain ⟨K, hKc, hKu⟩ := hA
  let K' : ℕ → Set G := Set.accumulate K
  have hK'_mono : Monotone K' := Set.monotone_accumulate
  have hK'_comp : ∀ n, IsCompact (K' n) := fun n ↦
    (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hKc i
  have hK'_union : ⋃ n, K' n = A := Set.iUnion_accumulate.trans hKu
  have heq : cosetSection μH A = fun q ↦ ⨆ n, cosetSection μH (K' n) q := by
    ext q
    rw [← hK'_union, cosetSection_iUnion_of_monotone μH hK'_mono q]
  rw [heq]
  exact Measurable.iSup fun n ↦
    (upperSemicontinuous_cosetSection_of_isCompact μH hH (hK'_comp n)).measurable

/-- **Weil's set disintegration formula on $\sigma$-compact sets**: for a closed normal subgroup
$H \trianglelefteq G$ and a $\sigma$-compact subset $A \subseteq G$,
$\mu_G(A) = c(\mu_G, \mu_H, \mu_{G/H}) \int_{G/H} \mathrm{cosetSection}_{\mu_H}(A)\,d\mu_{G/H}$. -/
theorem measure_eq_normalWeilFactor_mul_lintegral_cosetSection_of_isSigmaCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure] [μQ.Regular]
    (hH : IsClosed (H : Set G)) {A : Set G} (hA : IsSigmaCompact A) :
    μG A = ENNReal.ofReal (normalWeilFactor μG μH μQ) * ∫⁻ q, cosetSection μH A q ∂μQ := by
  obtain ⟨K, hKc, hKu⟩ := hA
  let K' : ℕ → Set G := Set.accumulate K
  have hK'_mono : Monotone K' := Set.monotone_accumulate
  have hK'_comp : ∀ n, IsCompact (K' n) := fun n ↦
    (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hKc i
  have hK'_union : ⋃ n, K' n = A := Set.iUnion_accumulate.trans hKu
  have hmeas : ∀ n, Measurable (cosetSection μH (K' n)) := fun n ↦
    (upperSemicontinuous_cosetSection_of_isCompact μH hH (hK'_comp n)).measurable
  have hmono_sec : Monotone fun n ↦ cosetSection μH (K' n) := fun m n hmn ↦
    cosetSection_mono μH (hK'_mono hmn)
  calc μG A = μG (⋃ n, K' n) := by rw [hK'_union]
    _ = ⨆ n, μG (K' n) := hK'_mono.measure_iUnion
    _ = ⨆ n, ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ∫⁻ q, cosetSection μH (K' n) q ∂μQ := by
        simp_rw [measure_eq_normalWeilFactor_mul_lintegral_cosetSection_of_isCompact
          μG μH μQ hH (hK'_comp _)]
    _ = ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ⨆ n, ∫⁻ q, cosetSection μH (K' n) q ∂μQ :=
        Eq.symm (ENNReal.mul_iSup _ _)
    _ = ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ∫⁻ q, (⨆ n, cosetSection μH (K' n) q) ∂μQ := by
        rw [lintegral_iSup hmeas hmono_sec]
    _ = ENNReal.ofReal (normalWeilFactor μG μH μQ) *
          ∫⁻ q, cosetSection μH A q ∂μQ := by
        congr 2
        ext q
        rw [← hK'_union, cosetSection_iUnion_of_monotone μH hK'_mono q]

end CompactAndSigmaCompactWeil

section ModularConjugation

private noncomputable def normalConjEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} [H.Normal] (g : G) : H ≃ₜ* H where
  toFun y := ⟨g * y.1 * g⁻¹, ‹H.Normal›.conj_mem y.1 y.2 g⟩
  invFun y := ⟨g⁻¹ * y.1 * g, by simpa using ‹H.Normal›.conj_mem y.1 y.2 g⁻¹⟩
  left_inv y := Subtype.ext (by dsimp; group)
  right_inv y := Subtype.ext (by dsimp; group)
  map_mul' a b := Subtype.ext (by dsimp; group)
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)

/-- **Modular conjugation scaling of coset sections**: when $G$ is a locally compact unimodular
topological group and $H \trianglelefteq G$ is a closed normal subgroup, right-multiplying a
subset $A \subseteq G$ by $g \in G$ scales the coset section measure by the quotient modular
character $\Delta_{G/H}(gH)$. -/
theorem cosetSection_mul_singleton_right_of_unimodular
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) (hG : IsUnimodularGroup G)
    (A : Set G) (x g : G) :
    cosetSection μH (A * {g}) (QuotientGroup.mk x) =
      (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H) : ℝ≥0∞) *
        cosetSection μH A (QuotientGroup.mk (x * g⁻¹)) := by
  have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
  let α : H ≃ₜ* H := normalConjEquiv g
  let μH' : Measure H := μH.map α
  have hμH'_haar : μH'.IsHaarMeasure := α.isHaarMeasure_map μH
  have hμH'_reg : μH'.Regular := Measure.Regular.map (μ := μH) α.toHomeomorph
  let δ : ℝ≥0 := Measure.haarScalarFactor μH' μH
  have hμH'_eq : μH' = δ • μH := Measure.isMulLeftInvariant_eq_smul_of_regular μH' μH
  have hδ_eq : δ = Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H) := by
    obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : G)
    have hf_pos : 0 < ∫ z, f z ∂μG :=
      hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one
    let fg : G → ℝ := fun z ↦ f (z * g⁻¹)
    have hfg_cont : Continuous fg := hf_cont.comp (continuous_id.mul continuous_const)
    have hfg_comp : HasCompactSupport fg := hf_comp.comp_homeomorph (Homeomorph.mulRight g⁻¹)
    have hG_tr : ∫ z, fg z ∂μG = ∫ z, f z ∂μG := by
      have htr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG)
        hf_cont hf_comp g⁻¹
      rw [hG g⁻¹, NNReal.coe_one, one_smul] at htr
      exact htr
    have havg_eq : ∀ q : G ⧸ H,
        normalWeilAvg μH fg q =
          (δ : ℝ) * normalWeilAvg μH f (q * (QuotientGroup.mk g)⁻¹) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H z =>
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, normalWeilAvg_mk, normalWeilAvg_mk]
        have hslice_eq : (fun y : H ↦ fg (z * y.1)) =
            fun y : H ↦ f ((z * g⁻¹) * (α y).1) := by
          ext y
          change f (z * y.1 * g⁻¹) = f ((z * g⁻¹) * (g * y.1 * g⁻¹))
          congr 1
          group
        rw [hslice_eq]
        have hmap_int : ∫ w : H, f ((z * g⁻¹) * w.1) ∂μH' =
            ∫ y : H, f ((z * g⁻¹) * (α y).1) ∂μH :=
          integral_map α.continuous.aemeasurable
            (hf_cont.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
        rw [← hmap_int, hμH'_eq, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    have hQ_eq : ∫ q, normalWeilAvg μH fg q ∂μQ =
        (δ : ℝ) * ((Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ) *
          ∫ q, normalWeilAvg μH f q ∂μQ) := by
      simp_rw [havg_eq, integral_const_mul]
      congr 1
      have htr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μQ)
        (hf_cont.normalWeilAvg μH hf_comp hH) (hf_comp.normalWeilAvg μH hH)
        (QuotientGroup.mk g)⁻¹
      rw [smul_eq_mul] at htr
      exact htr
    have h1 := integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH hf_cont hf_comp
    have h2 := integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH
      hfg_cont hfg_comp
    rw [hG_tr, hQ_eq] at h2
    have hcalc : ((δ : ℝ) * (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ)) *
        ∫ z, f z ∂μG = 1 * ∫ z, f z ∂μG := by
      calc ((δ : ℝ) * (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ)) *
            ∫ z, f z ∂μG
          = ((δ : ℝ) * (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ)) *
              (normalWeilFactor μG μH μQ * ∫ q, normalWeilAvg μH f q ∂μQ) := by rw [h1]
        _ = normalWeilFactor μG μH μQ * ((δ : ℝ) *
              ((Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ) *
                ∫ q, normalWeilAvg μH f q ∂μQ)) := by ring
        _ = ∫ z, f z ∂μG := h2.symm
        _ = 1 * ∫ z, f z ∂μG := (one_mul _).symm
    have hprod1 : (δ : ℝ) * (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ) = 1 :=
      mul_right_cancel₀ hf_pos.ne' hcalc
    apply NNReal.eq
    calc (δ : ℝ)
        = ((δ : ℝ) * (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H)⁻¹ : ℝ)) *
            (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H) : ℝ) := by
          rw [mul_assoc, mul_comm (Measure.modularCharacter _⁻¹ : ℝ),
            TauCeti.modularCharacter_mul_inv, mul_one]
      _ = (Measure.modularCharacter (QuotientGroup.mk g : G ⧸ H) : ℝ) := by
          rw [hprod1, one_mul]
  rw [cosetSection_mk, cosetSection_mk]
  have hpre : (fun y : H ↦ x * y.1) ⁻¹' (A * {g}) =
      α ⁻¹' ((fun w : H ↦ (x * g⁻¹) * w.1) ⁻¹' A) := by
    ext y
    simp only [Set.mem_preimage, Set.mul_singleton, Set.mem_image]
    refine ⟨fun ⟨a, haA, hag⟩ ↦ ?_, fun hmem ↦ ⟨(x * g⁻¹) * (α y).1, hmem, ?_⟩⟩
    · have ha_eq : a = (x * g⁻¹) * (α y).1 := by
        calc a = (a * g) * g⁻¹ := by group
          _ = (x * y.1) * g⁻¹ := by rw [hag]
          _ = (x * g⁻¹) * (g * y.1 * g⁻¹) := by group
      rwa [← ha_eq]
    · change ((x * g⁻¹) * (g * y.1 * g⁻¹)) * g = x * y.1
      group
  rw [hpre]
  have hmap := α.toHomeomorph.toMeasurableEquiv.map_apply (μ := μH)
    ((fun w : H ↦ (x * g⁻¹) * w.1) ⁻¹' A)
  refine hmap.symm.trans ?_
  change μH' _ = _
  rw [hμH'_eq, hδ_eq, smul_apply, ENNReal.smul_def, smul_eq_mul]

end ModularConjugation

end MeasureTheory
