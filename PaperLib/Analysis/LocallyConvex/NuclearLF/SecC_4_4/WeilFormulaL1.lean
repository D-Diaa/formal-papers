/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormula

/-!
# Tonelli and `L¹` Weil's Integral Formula

This file extends Weil's integral formula from compactly supported continuous functions to all
nonnegative Borel measurable functions (Tonelli–Weil) and all Bochner integrable functions
`f ∈ L¹(G, μG; B)` valued in a Banach space `B` (Theorem C.4.4.3 and Lemma C.4.4.4), on any
locally compact, Hausdorff, second-countable topological group `G` with closed subgroup `H ≤ G`.

## Main definitions

* `MeasureTheory.quotientAvgLIntegral`: lower Lebesgue coset averaging
  `q ↦ ∫⁻ h : H, f (q.out * h) ∂μH`.

## Main results

* `MeasureTheory.borelSpace_quotientGroup_of_locallyCompact_secondCountable`: the quotient
  `G ⧸ H` of a locally compact, Hausdorff, second-countable group by a closed subgroup carries
  the Borel σ-algebra as its quotient measurable space.
* `MeasureTheory.IsWeilQuotientMeasure.lintegral_quotientAvgLIntegral_eq`: Tonelli–Weil
  formula `∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG` for every Borel measurable
  `f : G → ℝ≥0∞`, together with measurability of `quotientAvgLIntegral μH f`.
* `MeasureTheory.IsWeilQuotientMeasure.integrable_iff_lintegral_quotientAvgLIntegral_lt_top`
  (Lemma C.4.4.4): an `AEStronglyMeasurable` function `f : G → B` is `μG`-integrable if and only
  if `∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q ∂ν < ⊤`.
* `MeasureTheory.IsWeilQuotientMeasure.integrable_quotientAvg` and
  `MeasureTheory.IsWeilQuotientMeasure.integral_quotientAvg_eq_integral` (Theorem C.4.4.3):
  for `f ∈ L¹(G, μG; B)`, the fiber `h ↦ f (x * h)` is `μH`-integrable for `ν`-a.e. coset `xH`,
  `quotientAvg μH f` is `ν`-integrable, and `∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG`.

## References

* A. Weil, *L'intégration dans les groupes topologiques et ses applications*, Ch. II, §9.
* N. Bourbaki, *Integration*, Ch. VII, §2, No. 2–3.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology CompactlySupported Pointwise NNReal ENNReal Uniformity

namespace MeasureTheory

/-! ### Polish structure on locally compact second-countable groups -/

section PolishGroup

/-- Every locally compact, Hausdorff, second-countable topological group is a Polish space. -/
private lemma polishSpace_of_locallyCompact_secondCountable_group (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : PolishSpace G := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hru : IsRightUniformGroup G := ⟨rfl⟩
  have hcomp : CompleteSpace G :=
    IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have hcg : (𝓤 G).IsCountablyGenerated := by
    change (Filter.comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 (1 : G))).IsCountablyGenerated
    infer_instance
  have hcm : IsCompletelyMetrizableSpace G :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact {}

/-- On a locally compact, Hausdorff, second-countable topological group `G` with closed subgroup
`H`, the quotient measurable space on `G ⧸ H` coincides with its Borel σ-algebra. -/
theorem borelSpace_quotientGroup_of_locallyCompact_secondCountable (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] : BorelSpace (G ⧸ H) := by
  have : PolishSpace G := polishSpace_of_locallyCompact_secondCountable_group G
  exact CosetSpace.borelSpace

end PolishGroup

/-! ### Lower Lebesgue coset averaging (`quotientAvgLIntegral`) -/

section QuotientAvgLIntegral

variable {G : Type*} [Group G]

/-- Lower Lebesgue coset averaging operator `q ↦ ∫⁻ h : H, f (q.out * h) ∂μH` on `G ⧸ H`. -/
noncomputable def quotientAvgLIntegral {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    (f : G → ℝ≥0∞) (q : G ⧸ H) : ℝ≥0∞ :=
  ∫⁻ h : H, f (q.out * (h : G)) ∂μH

/-- Coset-invariance of `quotientAvgLIntegral` when `μH` is left-invariant:
`quotientAvgLIntegral μH f (x : G ⧸ H) = ∫⁻ h : H, f (x * h) ∂μH`. -/
@[simp]
theorem quotientAvgLIntegral_mk {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → ℝ≥0∞) (x : G) :
    quotientAvgLIntegral μH f (x : G ⧸ H) = ∫⁻ h : H, f (x * (h : G)) ∂μH := by
  have hrel : (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (QuotientGroup.mk x)
  let h₀ : H := ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹ * x, hrel⟩
  have hx : (QuotientGroup.mk x : G ⧸ H).out * (h₀ : G) = x := mul_inv_cancel_left _ x
  rw [quotientAvgLIntegral, ← lintegral_mul_left_eq_self
    (fun h : H ↦ f ((QuotientGroup.mk x).out * h)) h₀]
  congr 1 with h
  simp only [Subgroup.coe_mul, ← mul_assoc, hx]

/-- Monotonicity of `quotientAvgLIntegral`. -/
lemma quotientAvgLIntegral_mono {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    {f g : G → ℝ≥0∞} (hfg : f ≤ g) (q : G ⧸ H) :
    quotientAvgLIntegral μH f q ≤ quotientAvgLIntegral μH g q :=
  lintegral_mono fun _ ↦ hfg _

/-- Additivity of `quotientAvgLIntegral` for measurable nonnegative functions. -/
lemma quotientAvgLIntegral_add {H : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    {f g : G → ℝ≥0∞} (hf : Measurable f) (q : G ⧸ H) :
    quotientAvgLIntegral μH (f + g) q =
      quotientAvgLIntegral μH f q + quotientAvgLIntegral μH g q :=
  lintegral_add_left (hf.comp (continuous_const.mul continuous_subtype_val).measurable) _

/-- Monotone convergence for `quotientAvgLIntegral`. -/
lemma quotientAvgLIntegral_iSup {H : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    {f : ℕ → G → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) (q : G ⧸ H) :
    quotientAvgLIntegral μH (fun x ↦ ⨆ n, f n x) q = ⨆ n, quotientAvgLIntegral μH (f n) q :=
  lintegral_iSup (fun n ↦ (hf n).comp (continuous_const.mul continuous_subtype_val).measurable)
    fun _ _ hmn _ ↦ hmono hmn _

end QuotientAvgLIntegral

/-! ### Tonelli–Weil theorem on nonnegative Borel measurable functions -/

section TonelliWeil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure]
  {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
  {μH : Measure H} [μH.IsHaarMeasure]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- Running maximum helper for compactly supported real continuous maps. -/
private def ccMax {X : Type*} [TopologicalSpace X] [R1Space X] (f g : C_c(X, ℝ)) :
    C_c(X, ℝ) where
  toFun x := max (f x) (g x)
  continuous_toFun := f.continuous.max g.continuous
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.union g.hasCompactSupport) fun x hx ↦ by
      by_contra hnot
      apply hx
      have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
      have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
      simp [h1, h2]

/-- Every open set `U ⊆ G` in a locally compact Hausdorff second-countable space admits an
increasing sequence `f : ℕ → C_c(G, ℝ)` with `0 ≤ f n ≤ 1` whose pointwise supremum is the
indicator `U.indicator 1`. -/
private lemma exists_monotone_cc_tendsto_indicator_open {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] {U : Set X} (hU : IsOpen U) :
    ∃ f : ℕ → C_c(X, ℝ),
      Monotone f ∧
      (∀ n x, 0 ≤ f n x) ∧
      (∀ n x, f n x ≤ 1) ∧
      (∀ n, tsupport (f n) ⊆ U) ∧
      (∀ x, ⨆ n, ENNReal.ofReal (f n x) = U.indicator (1 : X → ℝ≥0∞) x) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hK_comp : ∀ n, IsCompact (((↑) : U → X) '' K n) := fun n ↦
    (K.isCompact n).image continuous_subtype_val
  have hK_sub : ∀ n, ((↑) : U → X) '' K n ⊆ U := fun n ↦ by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hraw : ∀ n, ∃ g : C_c(X, ℝ),
      EqOn g 1 (((↑) : U → X) '' K n) ∧ tsupport g ⊆ U ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨g_cont, hg1, hg_comp, hg_sub, hg_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (hK_comp n) hU (hK_sub n)
    exact ⟨⟨g_cont, hg_comp⟩, hg1, hg_sub, hg_Icc⟩
  choose g hg1 hg_sub hg_Icc using hraw
  let f : ℕ → C_c(X, ℝ) := Nat.rec (g 0) fun k fk ↦ ccMax fk (g (k + 1))
  have hf_le_succ : ∀ n x, f n x ≤ f (n + 1) x := fun _ _ ↦ le_max_left _ _
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun n x ↦ hf_le_succ n x
  have hg_le_f : ∀ n x, g n x ≤ f n x := fun n x ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hf_nonneg : ∀ n x, 0 ≤ f n x := fun n x ↦
    le_trans (hg_Icc n x).1 (hg_le_f n x)
  have hf_le_one : ∀ n x, f n x ≤ 1 := fun n x ↦ by
    induction n with
    | zero => exact (hg_Icc 0 x).2
    | succ k ih => exact max_le ih (hg_Icc (k + 1) x).2
  have hf_supp : ∀ n, tsupport (f n) ⊆ U := fun n ↦ by
    induction n with
    | zero => exact hg_sub 0
    | succ k ih =>
      refine (closure_minimal (fun x hx ↦ ?_)
        ((isClosed_tsupport (f k)).union (isClosed_tsupport (g (k + 1))))).trans
          (union_subset ih (hg_sub (k + 1)))
      by_contra hnot
      apply hx
      have h1 : f k x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
      have h2 : g (k + 1) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
      change max (f k x) (g (k + 1) x) = 0
      simp [h1, h2]
  refine ⟨f, hf_mono, hf_nonneg, hf_le_one, hf_supp, fun x ↦ ?_⟩
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, Pi.one_apply]
    refine le_antisymm (iSup_le fun n ↦ by
      simpa using ENNReal.ofReal_le_ofReal (hf_le_one n x)) ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (K.iUnion_eq ▸ mem_univ (⟨x, hx⟩ : U))
    have hgn : g n x = 1 := hg1 n ⟨⟨x, hx⟩, hn, rfl⟩
    have hfn : 1 ≤ f n x := hgn ▸ hg_le_f n x
    exact le_iSup_of_le n (by simpa using ENNReal.ofReal_le_ofReal hfn)
  · rw [indicator_of_notMem hx]
    refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
    have hfn0 : f n x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hf_supp n hmem)
    simp [hfn0]

/-- Tonelli–Weil formula for any open set `U ⊆ G`: `quotientAvgLIntegral μH (U.indicator 1)` is
measurable and its `ν`-integral equals `μG U`. -/
private lemma weil_open {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {U : Set G} (hU : IsOpen U) :
    Measurable (quotientAvgLIntegral μH (U.indicator (1 : G → ℝ≥0∞))) ∧
      ∫⁻ q, quotientAvgLIntegral μH (U.indicator (1 : G → ℝ≥0∞)) q ∂ν = μG U := by
  have : ν.Regular := hν.1
  obtain ⟨f, hf_mono, hf_nonneg, -, -, hf_iSup⟩ := exists_monotone_cc_tendsto_indicator_open hU
  have hpoint : ∀ q : G ⧸ H,
      quotientAvgLIntegral μH (U.indicator (1 : G → ℝ≥0∞)) q =
        ⨆ n, ENNReal.ofReal (quotientAvg μH (f n) q) := fun q ↦ by
    have hfun : U.indicator (1 : G → ℝ≥0∞) = fun x ↦ ⨆ n, ENNReal.ofReal (f n x) :=
      funext fun x ↦ (hf_iSup x).symm
    have hmeas_ofReal : ∀ n, Measurable (fun x : G ↦ ENNReal.ofReal (f n x)) := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp (f n).continuous.measurable
    rw [hfun, quotientAvgLIntegral_iSup μH hmeas_ofReal
      (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (hf_mono hmn x)) q]
    refine iSup_congr fun n ↦ ?_
    have hint := (f n).continuous.integrable_mul_subgroup_of_hasCompactSupport μH
      (f n).hasCompactSupport q.out
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ hf_nonneg n _)).symm
  have hmeas_n : ∀ n, Measurable (fun q : G ⧸ H ↦ ENNReal.ofReal (quotientAvg μH (f n) q)) :=
    fun n ↦ ENNReal.continuous_ofReal.measurable.comp
      ((f n).continuous.quotientAvg_of_hasCompactSupport μH (f n).hasCompactSupport).measurable
  have hmono_n : Monotone (fun n q ↦ ENNReal.ofReal (quotientAvg μH (f n) q)) := fun m n hmn q ↦
    ENNReal.ofReal_le_ofReal <| quotientAvg_mono μH q
      ((f m).continuous.integrable_mul_subgroup_of_hasCompactSupport μH
        (f m).hasCompactSupport q.out)
      ((f n).continuous.integrable_mul_subgroup_of_hasCompactSupport μH
        (f n).hasCompactSupport q.out)
      (fun x ↦ hf_mono hmn x)
  constructor
  · have hEq : quotientAvgLIntegral μH (U.indicator (1 : G → ℝ≥0∞)) =
        fun q ↦ ⨆ n, ENNReal.ofReal (quotientAvg μH (f n) q) := funext hpoint
    rw [hEq]
    exact Measurable.iSup hmeas_n
  · calc ∫⁻ q, quotientAvgLIntegral μH (U.indicator (1 : G → ℝ≥0∞)) q ∂ν
        = ∫⁻ q, ⨆ n, ENNReal.ofReal (quotientAvg μH (f n) q) ∂ν := by
          simp_rw [hpoint]
      _ = ⨆ n, ∫⁻ q, ENNReal.ofReal (quotientAvg μH (f n) q) ∂ν :=
          lintegral_iSup hmeas_n hmono_n
      _ = ⨆ n, ENNReal.ofReal (∫ q, quotientAvg μH (f n) q ∂ν) := by
          refine iSup_congr fun n ↦ ?_
          have hint_q : Integrable (quotientAvg μH (f n)) ν :=
            ((f n).continuous.quotientAvg_of_hasCompactSupport μH
              (f n).hasCompactSupport).integrable_of_hasCompactSupport
              ((f n).hasCompactSupport.quotientAvg μH)
          exact (ofReal_integral_eq_lintegral_ofReal hint_q
            (Filter.Eventually.of_forall fun q ↦ quotientAvg_nonneg μH (hf_nonneg n) q)).symm
      _ = ⨆ n, ENNReal.ofReal (∫ x, f n x ∂μG) := by
          refine iSup_congr fun n ↦ congrArg ENNReal.ofReal (hν.2 (f n))
      _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μG := by
          refine iSup_congr fun n ↦ ofReal_integral_eq_lintegral_ofReal (f n).integrable
            (Filter.Eventually.of_forall fun x ↦ hf_nonneg n x)
      _ = ∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μG :=
          (lintegral_iSup (fun n ↦ ENNReal.continuous_ofReal.measurable.comp
            (f n).continuous.measurable)
            (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (hf_mono hmn x))).symm
      _ = ∫⁻ x, U.indicator (1 : G → ℝ≥0∞) x ∂μG := by
          simp_rw [hf_iSup]
      _ = μG U := lintegral_indicator_one hU.measurableSet

/-- Tonelli–Weil formula for a relatively compact open set `W` (`IsCompact (closure W)`)
intersected with any Borel measurable set `E`: proven via Dynkin's π-λ theorem
(`MeasurableSpace.induction_on_inter`), using pointwise finiteness of every `H`-fiber of `W`. -/
private lemma weil_inter_relCompact_open {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {W : Set G} (hW : IsOpen W) (hWcomp : IsCompact (closure W)) {E : Set G}
    (hE : MeasurableSet E) :
    Measurable (quotientAvgLIntegral μH ((E ∩ W).indicator (1 : G → ℝ≥0∞))) ∧
      ∫⁻ q, quotientAvgLIntegral μH ((E ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν = μG (E ∩ W) := by
  have hW_weil := weil_open hν hW
  have hWfin : μG W ≠ ⊤ :=
    (measure_mono subset_closure).trans_lt hWcomp.measure_lt_top |>.ne
  have hW_fiber_fin : ∀ q : G ⧸ H,
      quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q ≠ ⊤ := fun q ↦ by
    have hpre_comp : IsCompact (((↑) : H → G) ⁻¹' (q.out⁻¹ • closure W)) := by
      have hmul_comp : IsCompact (q.out⁻¹ • closure W) :=
        hWcomp.image (continuous_const_smul q.out⁻¹)
      exact (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).isCompact_preimage
        hmul_comp
    have hsub : {h : H | q.out * (h : G) ∈ W} ⊆ ((↑) : H → G) ⁻¹' (q.out⁻¹ • closure W) := by
      intro h hh
      change (h : G) ∈ q.out⁻¹ • closure W
      refine ⟨q.out * (h : G), subset_closure hh, ?_⟩
      simp [smul_eq_mul]
    have hle : quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q ≤
        μH (((↑) : H → G) ⁻¹' (q.out⁻¹ • closure W)) := by
      rw [quotientAvgLIntegral]
      have hEq : (fun h : H ↦ W.indicator (1 : G → ℝ≥0∞) (q.out * (h : G))) =
          ({h : H | q.out * (h : G) ∈ W}).indicator (1 : H → ℝ≥0∞) := by
        ext h
        by_cases hh : q.out * (h : G) ∈ W <;> simp [hh]
      have hWpre : MeasurableSet {h : H | q.out * (h : G) ∈ W} :=
        (hW.preimage (continuous_const.mul continuous_subtype_val)).measurableSet
      rw [hEq, lintegral_indicator_one hWpre]
      exact measure_mono hsub
    exact (hle.trans_lt hpre_comp.measure_lt_top).ne
  -- Induction on Borel sets `E` via open sets (a π-system generating `borel G`).
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    ?_ ?_ ?_ ?_ E hE
  · -- Empty set
    simp only [empty_inter, indicator_empty]
    have hzero : quotientAvgLIntegral μH (fun _ : G ↦ (0 : ℝ≥0∞)) = fun _ ↦ 0 := by
      ext q; simp [quotientAvgLIntegral]
    rw [hzero]
    exact ⟨measurable_const, by simp⟩
  · -- Open sets
    intro U hU
    exact weil_open hν (hU.inter hW)
  · -- Complements
    intro s hs ⟨hs_meas, hs_eq⟩
    have hpoint : ∀ q : G ⧸ H,
        quotientAvgLIntegral μH ((sᶜ ∩ W).indicator (1 : G → ℝ≥0∞)) q +
          quotientAvgLIntegral μH ((s ∩ W).indicator (1 : G → ℝ≥0∞)) q =
        quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q := fun q ↦ by
      have hadd_ind :
          (sᶜ ∩ W).indicator (1 : G → ℝ≥0∞) + (s ∩ W).indicator (1 : G → ℝ≥0∞) =
            W.indicator (1 : G → ℝ≥0∞) := by
        ext x
        by_cases hxW : x ∈ W <;> by_cases hxs : x ∈ s <;> simp [hxW, hxs]
      have hsc_ind_meas : Measurable ((sᶜ ∩ W).indicator (1 : G → ℝ≥0∞)) :=
        measurable_const.indicator (hs.compl.inter hW.measurableSet)
      rw [← hadd_ind, quotientAvgLIntegral_add μH hsc_ind_meas q]
    have hs_fiber_fin : ∀ q : G ⧸ H,
        quotientAvgLIntegral μH ((s ∩ W).indicator (1 : G → ℝ≥0∞)) q ≠ ⊤ := fun q ↦ by
      have hle : quotientAvgLIntegral μH ((s ∩ W).indicator (1 : G → ℝ≥0∞)) q ≤
          quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q :=
        quotientAvgLIntegral_mono μH (fun x ↦ by
          by_cases hxW : x ∈ W <;> by_cases hxs : x ∈ s <;> simp [hxW, hxs]) q
      exact (hle.trans_lt (lt_top_iff_ne_top.mpr (hW_fiber_fin q))).ne
    have hsub_eq : quotientAvgLIntegral μH ((sᶜ ∩ W).indicator (1 : G → ℝ≥0∞)) =
        fun q ↦ quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q -
          quotientAvgLIntegral μH ((s ∩ W).indicator (1 : G → ℝ≥0∞)) q := by
      ext q
      rw [← hpoint q, ENNReal.add_sub_cancel_right (hs_fiber_fin q)]
    have hsc_meas : Measurable (quotientAvgLIntegral μH ((sᶜ ∩ W).indicator (1 : G → ℝ≥0∞))) := by
      rw [hsub_eq]
      exact hW_weil.1.sub hs_meas
    refine ⟨hsc_meas, ?_⟩
    have hsum_int :
        (∫⁻ q, quotientAvgLIntegral μH ((sᶜ ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν) +
          (∫⁻ q, quotientAvgLIntegral μH ((s ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν) =
        ∫⁻ q, quotientAvgLIntegral μH (W.indicator (1 : G → ℝ≥0∞)) q ∂ν := by
      rw [← lintegral_add_left hsc_meas]
      congr 1 with q
      exact hpoint q
    have hsum_meas : μG (sᶜ ∩ W) + μG (s ∩ W) = μG W := by
      rw [← measure_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_left)
        (hs.inter hW.measurableSet), ← union_inter_distrib_right, compl_union_self, univ_inter]
    have hs_fin : μG (s ∩ W) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hWfin)).ne
    rw [hs_eq, hW_weil.2, ← hsum_meas] at hsum_int
    exact (ENNReal.add_left_inj hs_fin).mp hsum_int
  · -- Countable pairwise disjoint unions
    intro f hdisj hf_meas ih
    have hpoint : ∀ q : G ⧸ H,
        quotientAvgLIntegral μH (((⋃ i, f i) ∩ W).indicator (1 : G → ℝ≥0∞)) q =
          ∑' i, quotientAvgLIntegral μH ((f i ∩ W).indicator (1 : G → ℝ≥0∞)) q := fun q ↦ by
      rw [quotientAvgLIntegral]
      have hEq : (fun h : H ↦ ((⋃ i, f i) ∩ W).indicator (1 : G → ℝ≥0∞) (q.out * (h : G))) =
          fun h : H ↦ ∑' i, (f i ∩ W).indicator (1 : G → ℝ≥0∞) (q.out * (h : G)) := by
        ext h
        by_cases hWmem : q.out * (h : G) ∈ W
        · by_cases hUmem : q.out * (h : G) ∈ ⋃ i, f i
          · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hUmem
            have honly : ∀ j, j ≠ i₀ →
                (f j ∩ W).indicator (1 : G → ℝ≥0∞) (q.out * (h : G)) = 0 := fun j hj ↦
              indicator_of_notMem
                (fun (hm : q.out * (h : G) ∈ f j ∩ W) ↦ disjoint_left.mp (hdisj hj) hm.1 hi₀) _
            rw [tsum_eq_single i₀ honly,
              indicator_of_mem (Set.mem_inter hUmem hWmem),
              indicator_of_mem (Set.mem_inter hi₀ hWmem)]
          · have hall : ∀ j, (f j ∩ W).indicator (1 : G → ℝ≥0∞) (q.out * (h : G)) = 0 := fun j ↦
              indicator_of_notMem
                (fun (hm : q.out * (h : G) ∈ f j ∩ W) ↦ hUmem (mem_iUnion.mpr ⟨j, hm.1⟩)) _
            simp [hUmem, hall]
        · simp [hWmem]
      rw [hEq]
      have hmeas_fib : ∀ i, AEMeasurable
          (fun h : H ↦ (f i ∩ W).indicator (1 : G → ℝ≥0∞) (q.out * (h : G))) μH := fun i ↦
        ((measurable_const.indicator ((hf_meas i).inter hW.measurableSet)).comp
          (continuous_const.mul continuous_subtype_val).measurable).aemeasurable
      exact lintegral_tsum hmeas_fib
    have hu_meas :
        Measurable (quotientAvgLIntegral μH (((⋃ i, f i) ∩ W).indicator (1 : G → ℝ≥0∞))) := by
      have hEq : quotientAvgLIntegral μH (((⋃ i, f i) ∩ W).indicator (1 : G → ℝ≥0∞)) =
          fun q ↦ ∑' i, quotientAvgLIntegral μH ((f i ∩ W).indicator (1 : G → ℝ≥0∞)) q :=
        funext hpoint
      rw [hEq]
      exact Measurable.tsum fun i ↦ (ih i).1
    refine ⟨hu_meas, ?_⟩
    calc ∫⁻ q, quotientAvgLIntegral μH (((⋃ i, f i) ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν
        = ∫⁻ q, ∑' i, quotientAvgLIntegral μH ((f i ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν := by
          simp_rw [hpoint]
      _ = ∑' i, ∫⁻ q, quotientAvgLIntegral μH ((f i ∩ W).indicator (1 : G → ℝ≥0∞)) q ∂ν :=
          lintegral_tsum fun i ↦ (ih i).1.aemeasurable
      _ = ∑' i, μG (f i ∩ W) := tsum_congr fun i ↦ (ih i).2
      _ = μG (⋃ i, (f i ∩ W)) :=
          (measure_iUnion (fun i j hij ↦ Disjoint.mono inter_subset_left inter_subset_left
            (hdisj hij)) fun i ↦ (hf_meas i).inter hW.measurableSet).symm
      _ = μG ((⋃ i, f i) ∩ W) := by rw [iUnion_inter]

/-- Tonelli–Weil formula for every Borel measurable set `E ⊆ G`. -/
theorem IsWeilQuotientMeasure.weil_measurableSet {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {E : Set G} (hE : MeasurableSet E) :
    Measurable (quotientAvgLIntegral μH (E.indicator (1 : G → ℝ≥0∞))) ∧
      ∫⁻ q, quotientAvgLIntegral μH (E.indicator (1 : G → ℝ≥0∞)) q ∂ν = μG E := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let W : ℕ → Set G := fun n ↦ interior (K (n + 1))
  have hW_open : ∀ n, IsOpen (W n) := fun _ ↦ isOpen_interior
  have hW_mono : Monotone W := fun m n hmn ↦
    interior_mono (K.subset (Nat.add_le_add_right hmn 1))
  have hW_comp : ∀ n, IsCompact (closure (W n)) := fun n ↦
    (K.isCompact (n + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact (n + 1)).isClosed)
  have hW_cover : ⋃ n, W n = univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (K.iUnion_eq ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, K.subset_interior_succ n hn⟩
  have hmono_ind : Monotone (fun n ↦ (E ∩ W n).indicator (1 : G → ℝ≥0∞)) := fun m n hmn x ↦ by
    dsimp only
    by_cases hxm : x ∈ E ∩ W m
    · have hxn : x ∈ E ∩ W n := ⟨hxm.1, hW_mono hmn hxm.2⟩
      rw [indicator_of_mem hxm, indicator_of_mem hxn]
    · rw [indicator_of_notMem hxm]
      exact bot_le
  have hpoint : ∀ q : G ⧸ H,
      quotientAvgLIntegral μH (E.indicator (1 : G → ℝ≥0∞)) q =
        ⨆ n, quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞)) q := fun q ↦ by
    have hfun : E.indicator (1 : G → ℝ≥0∞) =
        fun x ↦ ⨆ n, (E ∩ W n).indicator (1 : G → ℝ≥0∞) x := by
      ext x
      by_cases hxE : x ∈ E
      · rw [indicator_of_mem hxE, Pi.one_apply]
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hW_cover.symm ▸ mem_univ x)
        refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
        · exact le_iSup_of_le n (by simp [hxE, hn])
        · by_cases hxm : x ∈ W m <;> simp [hxE, hxm]
      · simp [hxE]
    rw [hfun]
    exact quotientAvgLIntegral_iSup μH
      (fun n ↦ measurable_const.indicator (hE.inter (hW_open n).measurableSet)) hmono_ind q
  have hpiece : ∀ n,
      Measurable (quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞))) ∧
        ∫⁻ q, quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞)) q ∂ν = μG (E ∩ W n) :=
    fun n ↦ weil_inter_relCompact_open hν (hW_open n) (hW_comp n) hE
  constructor
  · have hEq : quotientAvgLIntegral μH (E.indicator (1 : G → ℝ≥0∞)) =
        fun q ↦ ⨆ n, quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞)) q := funext hpoint
    rw [hEq]
    exact Measurable.iSup fun n ↦ (hpiece n).1
  · calc ∫⁻ q, quotientAvgLIntegral μH (E.indicator (1 : G → ℝ≥0∞)) q ∂ν
        = ∫⁻ q, ⨆ n, quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞)) q ∂ν := by
          simp_rw [hpoint]
      _ = ⨆ n, ∫⁻ q, quotientAvgLIntegral μH ((E ∩ W n).indicator (1 : G → ℝ≥0∞)) q ∂ν :=
          lintegral_iSup (fun n ↦ (hpiece n).1) fun m n hmn q ↦
            quotientAvgLIntegral_mono μH (hmono_ind hmn) q
      _ = ⨆ n, μG (E ∩ W n) := iSup_congr fun n ↦ (hpiece n).2
      _ = μG (⋃ n, (E ∩ W n)) :=
          (Monotone.measure_iUnion fun m n hmn ↦ inter_subset_inter_right E (hW_mono hmn)).symm
      _ = μG E := by rw [← inter_iUnion, hW_cover, inter_univ]

/-- Tonelli–Weil formula for every Borel measurable `f : G → ℝ≥0∞`:
`quotientAvgLIntegral μH f` is measurable on `G ⧸ H` and
`∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG`. -/
theorem IsWeilQuotientMeasure.tonelli_weil {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (quotientAvgLIntegral μH f) ∧
      ∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG := by
  have hsimple : ∀ s : SimpleFunc G ℝ≥0∞,
      Measurable (quotientAvgLIntegral μH s) ∧
        ∫⁻ q, quotientAvgLIntegral μH s q ∂ν = ∫⁻ x, s x ∂μG := fun s ↦ by
    induction s using SimpleFunc.induction with
    | @const c t ht =>
      have hfun : (⇑(SimpleFunc.piecewise t ht (SimpleFunc.const G c)
          (SimpleFunc.const G 0)) : G → ℝ≥0∞) =
          fun x ↦ c * t.indicator (1 : G → ℝ≥0∞) x := by
        ext x
        by_cases hx : x ∈ t <;> simp [hx]
      have hq : quotientAvgLIntegral μH (SimpleFunc.piecewise t ht (SimpleFunc.const G c)
          (SimpleFunc.const G 0)) =
          fun q ↦ c * quotientAvgLIntegral μH (t.indicator (1 : G → ℝ≥0∞)) q := by
        ext q
        rw [quotientAvgLIntegral, hfun]
        exact lintegral_const_mul c
          ((measurable_const.indicator ht).comp
            (continuous_const.mul continuous_subtype_val).measurable)
      have hset := hν.weil_measurableSet ht
      rw [hq]
      refine ⟨hset.1.const_mul c, ?_⟩
      have ht_ind_meas : Measurable (t.indicator (1 : G → ℝ≥0∞)) := measurable_const.indicator ht
      rw [lintegral_const_mul c hset.1, hset.2, hfun]
      dsimp only
      rw [lintegral_const_mul c ht_ind_meas, lintegral_indicator_one ht]
    | @add f₁ f₂ _ ih₁ ih₂ =>
      have hadd_fn : (⇑(f₁ + f₂) : G → ℝ≥0∞) = (⇑f₁ : G → ℝ≥0∞) + ⇑f₂ := rfl
      have hq : quotientAvgLIntegral μH (⇑(f₁ + f₂)) =
          fun q ↦ quotientAvgLIntegral μH f₁ q + quotientAvgLIntegral μH f₂ q :=
        funext fun q ↦ hadd_fn ▸ quotientAvgLIntegral_add μH f₁.measurable q
      rw [hq]
      refine ⟨ih₁.1.add ih₂.1, ?_⟩
      rw [lintegral_add_left ih₁.1, ih₁.2, ih₂.2, ← lintegral_add_left f₁.measurable]
      rfl
  have hpoint : ∀ q : G ⧸ H,
      quotientAvgLIntegral μH f q =
        ⨆ n, quotientAvgLIntegral μH (SimpleFunc.eapprox f n) q := fun q ↦ by
    have hfun : f = fun x ↦ ⨆ n, (SimpleFunc.eapprox f n : G → ℝ≥0∞) x :=
      funext fun x ↦ (SimpleFunc.iSup_eapprox_apply hf x).symm
    conv_lhs => rw [hfun]
    exact quotientAvgLIntegral_iSup μH (fun n ↦ (SimpleFunc.eapprox f n).measurable)
      (SimpleFunc.monotone_eapprox f) q
  constructor
  · have hEq : quotientAvgLIntegral μH f =
        fun q ↦ ⨆ n, quotientAvgLIntegral μH (SimpleFunc.eapprox f n) q := funext hpoint
    rw [hEq]
    exact Measurable.iSup fun n ↦ (hsimple (SimpleFunc.eapprox f n)).1
  · calc ∫⁻ q, quotientAvgLIntegral μH f q ∂ν
        = ∫⁻ q, ⨆ n, quotientAvgLIntegral μH (SimpleFunc.eapprox f n) q ∂ν := by
          simp_rw [hpoint]
      _ = ⨆ n, ∫⁻ q, quotientAvgLIntegral μH (SimpleFunc.eapprox f n) q ∂ν :=
          lintegral_iSup (fun n ↦ (hsimple (SimpleFunc.eapprox f n)).1) fun m n hmn q ↦
            quotientAvgLIntegral_mono μH (SimpleFunc.monotone_eapprox f hmn) q
      _ = ⨆ n, ∫⁻ x, SimpleFunc.eapprox f n x ∂μG :=
          iSup_congr fun n ↦ (hsimple (SimpleFunc.eapprox f n)).2
      _ = ∫⁻ x, ⨆ n, SimpleFunc.eapprox f n x ∂μG :=
          (lintegral_iSup (fun n ↦ (SimpleFunc.eapprox f n).measurable)
            (SimpleFunc.monotone_eapprox f)).symm
      _ = ∫⁻ x, f x ∂μG := by
          congr 1 with x
          exact SimpleFunc.iSup_eapprox_apply hf x

/-- Measurability of `quotientAvgLIntegral μH f` for measurable `f : G → ℝ≥0∞`. -/
theorem IsWeilQuotientMeasure.measurable_quotientAvgLIntegral {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (quotientAvgLIntegral μH f) :=
  (hν.tonelli_weil hf).1

/-- Tonelli–Weil integral identity for measurable `f : G → ℝ≥0∞`. -/
theorem IsWeilQuotientMeasure.lintegral_quotientAvgLIntegral_eq {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG :=
  (hν.tonelli_weil hf).2

/-- Null-set slice property: if `N ⊆ G` has `μG N = 0`, then for `ν`-a.e. `q : G ⧸ H`, the fiber
`{h : H | q.out * h ∈ N}` has `μH`-measure `0`. -/
theorem IsWeilQuotientMeasure.ae_measure_fiber_eq_zero_of_measure_eq_zero {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {N : Set G} (hN : μG N = 0) :
    ∀ᵐ q ∂ν, μH {h : H | q.out * (h : G) ∈ N} = 0 := by
  let M : Set G := toMeasurable μG N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable μG N
  have hM_zero : μG M = 0 := by rw [measure_toMeasurable, hN]
  have hweil := hν.weil_measurableSet hM_meas
  have hlint0 : ∫⁻ q, quotientAvgLIntegral μH (M.indicator (1 : G → ℝ≥0∞)) q ∂ν = 0 :=
    hweil.2.trans hM_zero
  have hae0 : quotientAvgLIntegral μH (M.indicator (1 : G → ℝ≥0∞)) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff hweil.1).mp hlint0
  filter_upwards [hae0] with q hq
  have hpre : μH {h : H | q.out * (h : G) ∈ M} = 0 := by
    have hEq : (fun h : H ↦ M.indicator (1 : G → ℝ≥0∞) (q.out * (h : G))) =
        ({h : H | q.out * (h : G) ∈ M}).indicator (1 : H → ℝ≥0∞) := by
      ext h
      by_cases hh : q.out * (h : G) ∈ M <;> simp [hh]
    have hq' : ∫⁻ h : H, ({h : H | q.out * (h : G) ∈ M}).indicator (1 : H → ℝ≥0∞) h ∂μH = 0 := by
      simpa only [quotientAvgLIntegral, hEq, Pi.zero_apply] using hq
    have hMpre : MeasurableSet {h : H | q.out * (h : G) ∈ M} :=
      hM_meas.preimage (continuous_const.mul continuous_subtype_val).measurable
    rwa [lintegral_indicator_one hMpre] at hq'
  exact measure_mono_null (fun h hh ↦ subset_toMeasurable μG N hh) hpre

/-- Tonelli–Weil for `AEMeasurable` functions `f : G → ℝ≥0∞`:
`quotientAvgLIntegral μH f` is `AEMeasurable` for `ν` and
`∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG`. -/
theorem IsWeilQuotientMeasure.lintegral_quotientAvgLIntegral_eq_ae {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → ℝ≥0∞} (hf : AEMeasurable f μG) :
    AEMeasurable (quotientAvgLIntegral μH f) ν ∧
      ∫⁻ q, quotientAvgLIntegral μH f q ∂ν = ∫⁻ x, f x ∂μG := by
  let g : G → ℝ≥0∞ := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[μG] g := hf.ae_eq_mk
  have hN0 : μG {x : G | f x ≠ g x} = 0 := ae_iff.mp hfg
  have hae_fib := hν.ae_measure_fiber_eq_zero_of_measure_eq_zero hN0
  have hq_ae : quotientAvgLIntegral μH f =ᵐ[ν] quotientAvgLIntegral μH g := by
    filter_upwards [hae_fib] with q hq
    exact lintegral_congr_ae (ae_iff.mpr hq)
  have hton := hν.tonelli_weil hg_meas
  refine ⟨hton.1.aemeasurable.congr hq_ae.symm, ?_⟩
  rw [lintegral_congr_ae hq_ae, hton.2, lintegral_congr_ae hfg.symm]

end TonelliWeil

/-! ### `L¹` criterion (Lemma C.4.4.4) and Banach `L¹` Weil formula (Theorem C.4.4.3) -/

section L1Weil

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure]
  {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
  {μH : Measure H} [μH.IsHaarMeasure]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
  [NormedAddCommGroup B]

/-- `L¹` integrability criterion via quotient averaging: an `AEStronglyMeasurable` function
`f : G → B` is `μG`-integrable if and only if
`∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q ∂ν < ⊤`. -/
theorem IsWeilQuotientMeasure.integrable_iff_lintegral_quotientAvgLIntegral_lt_top
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hfm : AEStronglyMeasurable f μG) :
    Integrable f μG ↔ ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q ∂ν < ⊤ := by
  have hEq := (hν.lintegral_quotientAvgLIntegral_eq_ae hfm.eNorm).2
  rw [Integrable, hasFiniteIntegral_iff_eNorm, hEq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfm, h⟩⟩

/-- Every `μG`-integrable function `f : G → B` is `μH`-integrable on `ν`-almost every left
`H`-coset `q : G ⧸ H`. -/
theorem IsWeilQuotientMeasure.ae_integrable_fiber {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → B} (hf : Integrable f μG) :
    ∀ᵐ q ∂ν, Integrable (fun h : H ↦ f (q.out * h)) μH := by
  let g : G → B := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μG] g := hf.aestronglyMeasurable.ae_eq_mk
  have hN0 : μG {x : G | f x ≠ g x} = 0 := ae_iff.mp hfg
  have hae_eq : ∀ᵐ q ∂ν, (fun h : H ↦ f (q.out * h)) =ᵐ[μH] fun h : H ↦ g (q.out * h) := by
    filter_upwards [hν.ae_measure_fiber_eq_zero_of_measure_eq_zero hN0] with q hq
    exact ae_iff.mpr hq
  have hton := hν.lintegral_quotientAvgLIntegral_eq_ae hf.aestronglyMeasurable.eNorm
  have hlt : ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q ∂ν ≠ ⊤ := by
    rw [hton.2]
    exact (hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral).ne
  have hae_fin : ∀ᵐ q ∂ν, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q < ⊤ :=
    ae_lt_top' hton.1 hlt
  filter_upwards [hae_eq, hae_fin] with q hq_eq hq_fin
  refine ⟨(hg_sm.comp_measurable
    (continuous_const.mul continuous_subtype_val).measurable).aestronglyMeasurable.congr
      hq_eq.symm, ?_⟩
  exact hasFiniteIntegral_iff_eNorm.mpr hq_fin

omit [T2Space G] in
/-- Helper: every left Haar measure on a locally compact, Hausdorff, second-countable topological
group is automatically regular. -/
private lemma regular_of_isHaarMeasure_secondCountable : μG.Regular := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hK_int : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  exact Measure.regular_of_isMulLeftInvariant hK_comp hK_int hK_comp.measure_lt_top.ne

/-- Banach-space `L¹` Weil's integral formula: for a Haar measure `μG` on a locally compact,
Hausdorff, second-countable group `G`, a closed subgroup `H ≤ G`, a Weil quotient measure `ν` on
`G ⧸ H`, and any `f ∈ L¹(G, μG; B)` into a Banach space `B`,
1. `quotientAvg μH f` is `ν`-integrable, and
2. `∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG`. -/
theorem IsWeilQuotientMeasure.integrable_and_integral_quotientAvg [NormedSpace ℝ B]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hf : Integrable f μG) :
    Integrable (quotientAvg μH f) ν ∧ ∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG := by
  have : μG.Regular := regular_of_isHaarMeasure_secondCountable
  have : ν.Regular := hν.1
  -- Pick `g n ∈ C_c(G, B)` with `∫⁻ x, ‖f x - g n x‖ₑ ∂μG ≤ (1/2)^n`.
  have h2_ne : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := fun n ↦
    pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))
  have happrox : ∀ n : ℕ, ∃ g : G → B,
      HasCompactSupport g ∧ ∫⁻ x, ‖f x - g x‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧
        Continuous g ∧ Integrable g μG := fun n ↦
    hf.exists_hasCompactSupport_lintegral_sub_le (h2_ne n)
  choose g hg_supp hg_err hg_cont hg_int using happrox
  have hae_fib : ∀ᵐ q ∂ν, Integrable (fun h : H ↦ f (q.out * h)) μH := hν.ae_integrable_fiber hf
  have hnorm_le : ∀ n : ℕ, ∀ᵐ q ∂ν,
      ‖quotientAvg μH f q - quotientAvg μH (g n) q‖ₑ ≤
        quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q := fun n ↦ by
    filter_upwards [hae_fib] with q hqf
    have hqg : Integrable (fun h : H ↦ g n (q.out * h)) μH :=
      (hg_cont n).integrable_mul_subgroup_of_hasCompactSupport μH (hg_supp n) q.out
    rw [quotientAvg, quotientAvg, ← integral_sub hqf hqg]
    exact eNorm_integral_le_lintegral_eNorm _
  have hmeas_n : ∀ n, AEMeasurable (quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ)) ν := fun n ↦
    (hν.lintegral_quotientAvgLIntegral_eq_ae
      (hf.aestronglyMeasurable.sub (hg_cont n).aestronglyMeasurable).eNorm).1
  have hsum_err : ∫⁻ q, ∑' n, quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q ∂ν < ⊤ := by
    rw [lintegral_tsum hmeas_n]
    calc ∑' n, ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q ∂ν
        = ∑' n, ∫⁻ x, ‖f x - g n x‖ₑ ∂μG :=
          tsum_congr fun n ↦ (hν.lintegral_quotientAvgLIntegral_eq_ae
            (hf.aestronglyMeasurable.sub (hg_cont n).aestronglyMeasurable).eNorm).2
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := tsum_le_tsum hg_err
      _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_iff_lt.mpr (by norm_num)
  have hae_sum_fin : ∀ᵐ q ∂ν,
      (∑' n, quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_n) hsum_err.ne
  have hae_tendsto : ∀ᵐ q ∂ν,
      Tendsto (fun n ↦ quotientAvg μH (g n) q) atTop (𝓝 (quotientAvg μH f q)) := by
    filter_upwards [hae_sum_fin, ae_all_iff.mpr hnorm_le] with q hq_sum hq_le
    have hzero : Tendsto (fun n ↦ quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq_sum.ne
    have hdist0 : Tendsto (fun n ↦ ‖quotientAvg μH f q - quotientAvg μH (g n) q‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ ↦ bot_le) hq_le
    rw [tendsto_iff_edist_tendsto_0]
    simpa [eDist_eq_eNorm_sub, eNorm_sub_rev] using hdist0
  have hsm_avg : AEStronglyMeasurable (quotientAvg μH f) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((hg_cont n).quotientAvg_of_hasCompactSupport μH
        (hg_supp n)).aestronglyMeasurable) hae_tendsto
  have hfin_avg : HasFiniteIntegral (quotientAvg μH f) ν := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : (fun q ↦ ‖quotientAvg μH f q‖ₑ) ≤ᵐ[ν]
        quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) :=
      Filter.Eventually.of_forall fun q ↦ eNorm_integral_le_lintegral_eNorm _
    calc ∫⁻ q, ‖quotientAvg μH f q‖ₑ ∂ν
        ≤ ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) q ∂ν := lintegral_mono_ae hle
      _ = ∫⁻ x, ‖f x‖ₑ ∂μG :=
          (hν.lintegral_quotientAvgLIntegral_eq_ae hf.aestronglyMeasurable.eNorm).2
      _ < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
  have hint_avg : Integrable (quotientAvg μH f) ν := ⟨hsm_avg, hfin_avg⟩
  refine ⟨hint_avg, ?_⟩
  have hpow0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hlim_G : Tendsto (fun n ↦ ∫ x, g n x ∂μG) atTop (𝓝 (∫ x, f x ∂μG)) := by
    refine tendsto_integral_of_L1 f hf.aestronglyMeasurable (Filter.Eventually.of_forall hg_int) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [eNorm_sub_rev] using hg_err n
  have hlim_Q : Tendsto (fun n ↦ ∫ q, quotientAvg μH (g n) q ∂ν) atTop
      (𝓝 (∫ q, quotientAvg μH f q ∂ν)) := by
    have hint_gn : ∀ n, Integrable (quotientAvg μH (g n)) ν := fun n ↦
      ((hg_cont n).quotientAvg_of_hasCompactSupport μH
        (hg_supp n)).integrable_of_hasCompactSupport ((hg_supp n).quotientAvg μH)
    refine tendsto_integral_of_L1 (quotientAvg μH f) hint_avg.aestronglyMeasurable
      (Filter.Eventually.of_forall hint_gn) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun _ ↦ bot_le) fun n ↦ ?_
    calc ∫⁻ q, ‖quotientAvg μH (g n) q - quotientAvg μH f q‖ₑ ∂ν
        = ∫⁻ q, ‖quotientAvg μH f q - quotientAvg μH (g n) q‖ₑ ∂ν := by
          congr 1 with q; exact eNorm_sub_rev _ _
      _ ≤ ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖f x - g n x‖ₑ) q ∂ν :=
          lintegral_mono_ae (hnorm_le n)
      _ = ∫⁻ x, ‖f x - g n x‖ₑ ∂μG :=
          (hν.lintegral_quotientAvgLIntegral_eq_ae
            (hf.aestronglyMeasurable.sub (hg_cont n).aestronglyMeasurable).eNorm).2
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ n := hg_err n
  have hEq_n : (fun n ↦ ∫ q, quotientAvg μH (g n) q ∂ν) = fun n ↦ ∫ x, g n x ∂μG :=
    funext fun n ↦ hν.integral_quotientAvg_of_hasCompactSupport (hg_cont n) (hg_supp n)
  rw [hEq_n] at hlim_Q
  exact tendsto_nhds_unique hlim_Q hlim_G

/-- Integrability of `quotientAvg μH f` for `f ∈ L¹(G, μG; B)`. -/
theorem IsWeilQuotientMeasure.integrable_quotientAvg [NormedSpace ℝ B]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hf : Integrable f μG) : Integrable (quotientAvg μH f) ν :=
  (hν.integrable_and_integral_quotientAvg hf).1

/-- Integral identity `∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG` for `f ∈ L¹(G, μG; B)`. -/
theorem IsWeilQuotientMeasure.integral_quotientAvg_eq_integral [NormedSpace ℝ B]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hf : Integrable f μG) :
    ∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG :=
  (hν.integrable_and_integral_quotientAvg hf).2

/-- Real-valued Bochner `L¹` integrability criterion via iterated coset norms: an
`AEStronglyMeasurable` function `f : G → B` is `μG`-integrable if and only if
`h ↦ ‖f (q.out * h)‖` is `μH`-integrable for `ν`-a.e. `q` and `quotientAvg μH (fun x ↦ ‖f x‖)`
is `ν`-integrable. -/
theorem IsWeilQuotientMeasure.integrable_iff_quotientAvg_norm
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hfm : AEStronglyMeasurable f μG) :
    Integrable f μG ↔
      (∀ᵐ q ∂ν, Integrable (fun h : H ↦ ‖f (q.out * h)‖) μH) ∧
        Integrable (quotientAvg μH (fun x ↦ ‖f x‖)) ν := by
  constructor
  · intro hf
    exact ⟨hν.ae_integrable_fiber hf.norm, hν.integrable_quotientAvg hf.norm⟩
  · rintro ⟨hfib, havg⟩
    rw [hν.integrable_iff_lintegral_quotientAvgLIntegral_lt_top hfm]
    have hae_eq : quotientAvgLIntegral μH (fun x ↦ ‖f x‖ₑ) =ᵐ[ν]
        fun q ↦ ‖quotientAvg μH (fun x ↦ ‖f x‖) q‖ₑ := by
      filter_upwards [hfib] with q hq
      have hnonneg : 0 ≤ quotientAvg μH (fun x ↦ ‖f x‖) q :=
        quotientAvg_nonneg μH (fun x ↦ norm_nonneg (f x)) q
      rw [Real.eNorm_eq_ofReal hnonneg, quotientAvg,
        ofReal_integral_eq_lintegral_ofReal hq
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
        quotientAvgLIntegral]
      congr 1 with h
      exact (ofReal_norm _).symm
    rw [lintegral_congr_ae hae_eq]
    exact hasFiniteIntegral_iff_eNorm.mp havg.hasFiniteIntegral

end L1Weil

end MeasureTheory
