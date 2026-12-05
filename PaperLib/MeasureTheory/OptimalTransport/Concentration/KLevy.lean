module

public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Positive Metric Rescaling and the Funano–Shioya $k$-Lévy Dichotomy

This module develops positive metric rescaling (`MeasureTheory.RescaledSpace`) and the
**Funano–Shioya $k$-Lévy dichotomy** (Funano–Shioya Theorem 4.4 / Shioya Theorem 9.40) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers: every $k$-Lévy family ($k \ge 1$) of standard
Borel probability metric measure spaces either is a Lévy family or admits a rescaled subsequence
concentrating in observable distance to a finite full-support metric measure space of cardinality
$2 \le |Y| \le k$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Uniformity unitInterval Pointwise

namespace MeasureTheory

/-! ### 1. Positive Metric Rescaling -/

section RescaledSpace

/-- A copy of a space `X` whose metric is rescaled by a strictly positive factor `c > 0`. -/
@[ext] structure RescaledSpace (c : ℝ) (hc : 0 < c) (X : Type*) where
  /-- The underlying point of `X`. -/
  val : X

namespace RescaledSpace

variable {c : ℝ} {hc : 0 < c} {X : Type*}

/-- Canonical bijection forgetting the rescaled metric. -/
def ofRescaled : RescaledSpace c hc X ≃ X := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection equipping `X` with the rescaled metric. -/
def toRescaled : X ≃ RescaledSpace c hc X := ofRescaled.symm

@[simp] theorem ofRescaled_toRescaled (x : X) :
    (toRescaled (c := c) (hc := hc) x).ofRescaled = x := rfl

@[simp] theorem toRescaled_ofRescaled (x : RescaledSpace c hc X) :
    toRescaled x.ofRescaled = x := rfl

instance [TopologicalSpace X] : TopologicalSpace (RescaledSpace c hc X) := .induced ofRescaled ‹_›

/-- Homeomorphism identifying `RescaledSpace c hc X` topologically with `X`. -/
def homeomorph [TopologicalSpace X] : RescaledSpace c hc X ≃ₜ X :=
  ⟨ofRescaled, continuous_induced_dom, continuous_induced_rng.2 continuous_id⟩

instance [TopologicalSpace X] [T0Space X] : T0Space (RescaledSpace c hc X) :=
  homeomorph.symm.t0Space

instance [TopologicalSpace X] [T2Space X] : T2Space (RescaledSpace c hc X) :=
  homeomorph.symm.t2Space

instance [TopologicalSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (RescaledSpace c hc X) := homeomorph.secondCountableTopology

instance [UniformSpace X] : UniformSpace (RescaledSpace c hc X) := .comap ofRescaled ‹_›

/-- Uniform equivalence identifying `RescaledSpace c hc X` uniformly with `X`. -/
def uniformEquiv [UniformSpace X] : RescaledSpace c hc X ≃ᵤ X :=
  ⟨ofRescaled, uniformContinuous_comap, uniformContinuous_comap' uniformContinuous_id⟩

instance [UniformSpace X] [CompleteSpace X] : CompleteSpace (RescaledSpace c hc X) :=
  uniformEquiv.symm.completeSpace_iff.1 ‹_›

instance [Bornology X] : Bornology (RescaledSpace c hc X) := .induced ofRescaled

/-- Boundedness characterization for sets in `RescaledSpace c hc X`. -/
@[simp] theorem isBounded_preimage_toRescaled_iff [Bornology X]
    {s : Set (RescaledSpace c hc X)} :
    Bornology.IsBounded (toRescaled ⁻¹' s) ↔ Bornology.IsBounded s := by
  rw [show toRescaled ⁻¹' s = ofRescaled '' s from
    (ofRescaled.image_eq_preimage_symm s).symm]; exact Bornology.isBounded_induced.symm

instance [EDist X] : EDist (RescaledSpace c hc X) :=
  ⟨fun x y ↦ ENNReal.ofReal c * edist x.ofRescaled y.ofRescaled⟩

instance [Dist X] : Dist (RescaledSpace c hc X) := ⟨fun x y ↦ c * dist x.ofRescaled y.ofRescaled⟩

@[simp] theorem dist_def [Dist X] (x y : RescaledSpace c hc X) :
    dist x y = c * dist x.ofRescaled y.ofRescaled := rfl

@[simp] theorem edist_def [EDist X] (x y : RescaledSpace c hc X) :
    edist x y = ENNReal.ofReal c * edist x.ofRescaled y.ofRescaled := rfl

instance [PseudoEMetricSpace X] : PseudoEMetricSpace (RescaledSpace c hc X) where
  edist_self x := by simp
  edist_comm x y := by simp only [edist_def, edist_comm]
  edist_triangle x y z := by
    simp only [edist_def, ← mul_add]; exact mul_le_mul_right (edist_triangle _ _ _) _
  toUniformSpace := inferInstance
  uniformity_edist := by
    have hc' : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc
    have H : (𝓤 X).HasBasis (0 < ·) fun ε ↦ {p | edist p.1 p.2 < ε / ENNReal.ofReal c} :=
      EMetric.mk_uniformity_basis (fun _ hε ↦ ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
        fun ε hε ↦ ⟨ε * ENNReal.ofReal c, ENNReal.mul_pos hε.ne' hc'.ne',
          (ENNReal.mul_div_cancel_right hc'.ne' ENNReal.ofReal_ne_top).le⟩
    simp [uniformity_comap, H.eq_biInf,
      ENNReal.lt_div_iff_mul_lt (Or.inl hc'.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]

instance [PseudoMetricSpace X] : PseudoMetricSpace (RescaledSpace c hc X) :=
  let aux : PseudoMetricSpace (RescaledSpace c hc X) :=
    PseudoEMetricSpace.toPseudoMetricSpaceOfDist dist (fun _ _ ↦ mul_nonneg hc.le dist_nonneg)
      (fun _ _ ↦ by rw [edist_def, dist_def, edist_dist, ENNReal.ofReal_mul hc.le])
  aux.replaceBornology fun s ↦ by
    rw [← isBounded_preimage_toRescaled_iff, Metric.isBounded_iff, Metric.isBounded_iff]
    exact ⟨fun ⟨C, hC⟩ ↦ ⟨c * C, fun ⟨x⟩ hx ⟨y⟩ hy ↦ mul_le_mul_of_nonneg_left (hC hx hy) hc.le⟩,
      fun ⟨C, hC⟩ ↦ ⟨C / c, fun x hx y hy ↦ (le_div_iff₀' hc).2 (hC hx hy)⟩⟩

instance [MetricSpace X] : MetricSpace (RescaledSpace c hc X) := .ofT0PseudoMetricSpace _

instance [TopologicalSpace X] : MeasurableSpace (RescaledSpace c hc X) := borel _

instance [TopologicalSpace X] : BorelSpace (RescaledSpace c hc X) := ⟨rfl⟩

/-- Borel measurable equivalence between `X` and `RescaledSpace c hc X`. -/
def measurableEquiv [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    X ≃ᵐ RescaledSpace c hc X := homeomorph.symm.toMeasurableEquiv

@[simp] theorem coe_measurableEquiv [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    (measurableEquiv (c := c) (hc := hc) : X → RescaledSpace c hc X) = toRescaled := rfl

/-- Coercion of `RescaledSpace.measurableEquiv.symm` to a function. -/
@[simp] theorem coe_measurableEquiv_symm [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    ((measurableEquiv (c := c) (hc := hc)).symm : RescaledSpace c hc X → X) = ofRescaled := rfl

instance [t₀ : TopologicalSpace X] [MeasurableSpace X] [hB₀ : BorelSpace X]
    [StandardBorelSpace X] : StandardBorelSpace (RescaledSpace c hc X) := by
  obtain ⟨τX, hB, hP⟩ := ‹StandardBorelSpace X›.polish
  have heq : @borel (RescaledSpace c hc X) (t₀.induced ofRescaled) =
      @borel (RescaledSpace c hc X) (τX.induced ofRescaled) := by
    rw [@borel_comap _ _ ofRescaled t₀, @borel_comap _ _ ofRescaled τX,
      ← hB₀.measurable_eq, ← hB.measurable_eq]
  exact @StandardBorelSpace.mk (RescaledSpace c hc X)
    (@instMeasurableSpaceOfTopologicalSpace c hc X t₀)
    ⟨τX.induced ofRescaled, @BorelSpace.mk _ (τX.induced ofRescaled)
      (@instMeasurableSpaceOfTopologicalSpace c hc X t₀) heq,
      @Equiv.polishSpace_induced _ _ τX hP ofRescaled⟩

/-- A function on `RescaledSpace c hc X` is $1$-Lipschitz iff its composition with `toRescaled` is
`⟨c, hc.le⟩`-Lipschitz on `X`. -/
theorem lipschitzWith_one_iff [PseudoMetricSpace X] {f : RescaledSpace c hc X → ℝ} :
    LipschitzWith 1 f ↔ LipschitzWith ⟨c, hc.le⟩ (f ∘ toRescaled) := by
  simp only [LipschitzWith, Function.comp_apply, ENNReal.coe_one, one_mul, edist_def]
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  have hco : ENNReal.ofReal c = (c₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hc.le
  exact ⟨fun h x y ↦ hco ▸ h (toRescaled x) (toRescaled y),
    fun h x y ↦ hco.symm ▸ h x.ofRescaled y.ofRescaled⟩

end RescaledSpace

end RescaledSpace

/-! ### 2. Funano–Shioya $k$-Lévy Dichotomy -/

section KLevyDichotomy

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    exact (h b (Finset.mem_insert_self b t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma le_separationDist_of_family {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {k : ℕ} {μ : Measure X} {κ : Fin (k + 1) → ℝ≥0∞} {δ : ℝ≥0∞} {A : Fin (k + 1) → Set X}
    (hAm : ∀ j, MeasurableSet (A j)) (hAμ : ∀ j, κ j ≤ μ (A j))
    (hsep : ∀ j l, j ≠ l → δ ≤ setInfEdist (A j) (A l)) : δ ≤ separationDist μ κ := by
  rw [separationDist_def]
  exact le_iSup_of_le A <| le_iSup_of_le hAm <| le_iSup_of_le hAμ <|
    le_iInf fun j ↦ le_iInf fun l ↦ le_iInf fun hjl ↦ hsep j l hjl

private def HasSeparatedSubseq {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n)) (m : ℕ) : Prop :=
  ∃ (φ : ℕ → ℕ) (κ₀ : ℝ≥0∞) (δ : ℝ), StrictMono φ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ i, ∃ A : Fin m → Set (X (φ i)),
      (∀ j, MeasurableSet (A j)) ∧ (∀ j, κ₀ ≤ μ (φ i) (A j)) ∧
      (∀ j l, j ≠ l → ENNReal.ofReal δ ≤ setInfEdist (A j) (A l))

private lemma hasSeparatedSubseq_of_not_isKLevyFamily {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} {m : ℕ}
    (hnot : ¬ IsKLevyFamily m μ) : HasSeparatedSubseq μ (m + 1) := by
  rw [isKLevyFamily_iff] at hnot; push Not at hnot; obtain ⟨κ, hκ, hnt⟩ := hnot
  rw [ENNReal.tendsto_atTop_zero] at hnt; push Not at hnt; obtain ⟨ε, hε0, hfreq⟩ := hnt
  set δ_e : ℝ≥0∞ := min (ε / 2) 1
  have hδe0 : 0 < δ_e := lt_min (ENNReal.div_pos hε0.ne' ENNReal.ofNat_ne_top) zero_lt_one
  have hδe_top : δ_e ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδe_lt : δ_e < ε := by
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε0.ne' hεtop)
  have hstep : ∀ N : ℕ, ∃ n, N < n ∧ δ_e < separationDist (μ n) κ := fun N ↦ by
    obtain ⟨n, hn, hlt⟩ := hfreq (N + 1); exact ⟨n, Nat.lt_of_succ_le hn, hδe_lt.trans hlt⟩
  choose next hnext_gt hnext_sep using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have hφ_sep : ∀ i, δ_e < separationDist (μ (φ i)) κ := fun i ↦ by
    cases i with | zero => exact hnext_sep 0 | succ k => exact hnext_sep (φ k)
  set κ₀ : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty κ
  refine ⟨φ, κ₀, δ_e.toReal, strictMono_nat_of_lt_succ fun i ↦ hnext_gt (φ i),
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hκ j, ENNReal.toReal_pos hδe0.ne' hδe_top, fun i ↦ ?_⟩
  have hlt := hφ_sep i; rw [separationDist_def] at hlt; simp only [lt_iSup_iff] at hlt
  obtain ⟨A, hA, hμA, hinf⟩ := hlt
  refine ⟨A, hA, fun j ↦ (Finset.inf'_le κ (Finset.mem_univ j)).trans (hμA j), fun j l hjl ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hδe_top]
  exact hinf.le.trans ((iInf_le _ j).trans ((iInf_le _ l).trans (iInf_le _ hjl)))

private lemma exists_maximal_separated_subseq {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)] {k : ℕ}
    (hK : IsKLevyFamily k μ) (hnot : ¬ IsLevyFamily μ) :
    ∃ (m : ℕ) (φ : ℕ → ℕ) (κ₀ : ℝ≥0∞) (δ : ℝ),
      2 ≤ m ∧ m ≤ k ∧ StrictMono φ ∧ 0 < κ₀ ∧ 0 < δ ∧ IsKLevyFamily m (fun i ↦ μ (φ i)) ∧
      ∀ i, ∃ A : Fin m → Set (X (φ i)),
        (∀ j, MeasurableSet (A j)) ∧ (∀ j, κ₀ ≤ μ (φ i) (A j)) ∧
        (∀ j l, j ≠ l → ENNReal.ofReal δ ≤ setInfEdist (A j) (A l)) := by
  have h2 : HasSeparatedSubseq μ 2 :=
    hasSeparatedSubseq_of_not_isKLevyFamily (mt isKLevyFamily_one_iff_isLevyFamily.mp hnot)
  have hnot_succ : ¬ HasSeparatedSubseq μ (k + 1) := by
    rintro ⟨φ, κ₀, δ, hφ, hκ₀, hδ, hA⟩
    exact (ENNReal.ofReal_pos.mpr hδ).not_ge <|
      ge_of_tendsto ((hK (fun _ ↦ κ₀) (fun _ ↦ hκ₀)).comp hφ.tendsto_atTop) <|
        Eventually.of_forall fun i ↦ by
          obtain ⟨A, hAm, hAμ, hAs⟩ := hA i; exact le_separationDist_of_family hAm hAμ hAs
  classical
  let S : Finset ℕ := (Finset.range (k + 1)).filter (HasSeparatedSubseq μ)
  have h2_mem : 2 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h2⟩
    by_contra hlt; push Not at hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · obtain ⟨φ, κ₀, δ, hφ, hκ₀, hδ, hA⟩ := h2
      exact hnot_succ ⟨φ, κ₀, δ, hφ, hκ₀, hδ, fun i ↦ by
        obtain ⟨A, hAm, hAμ, hAs⟩ := hA i
        exact ⟨fun j ↦ A ⟨j.1, by omega⟩, fun _ ↦ hAm _, fun _ ↦ hAμ _,
          fun j l hjl ↦ hAs _ _ (by omega)⟩⟩
    · exact hnot_succ h2
  set m := S.max' ⟨2, h2_mem⟩; have hm_mem : m ∈ S := Finset.max'_mem S ⟨2, h2_mem⟩
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_max : ¬ HasSeparatedSubseq μ (m + 1) := fun h ↦ by
    rcases hm_le.eq_or_lt with hmk | hlt
    · exact hnot_succ (hmk ▸ h)
    · exact (Nat.lt_succ_self m).not_ge <| Finset.le_max' S (m + 1) <|
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
  obtain ⟨φ, κ₀, δ, hφ, hκ₀, hδ, hA⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, φ, κ₀, δ, Finset.le_max' S 2 h2_mem, hm_le, hφ, hκ₀, hδ, ?_, hA⟩
  by_contra hnotm
  obtain ⟨ψ, κ₁, δ₁, hψ, hκ₁, hδ₁, hB⟩ := hasSeparatedSubseq_of_not_isKLevyFamily hnotm
  exact hm_max ⟨φ ∘ ψ, κ₁, δ₁, hφ.comp hψ, hκ₁, hδ₁, hB⟩

private lemma isProbabilityMeasure_cond {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {C : Set X} (hC : 0 < μ C) :
    IsProbabilityMeasure ((μ C)⁻¹ • μ.restrict C) :=
  ⟨by simp [ENNReal.inv_mul_cancel hC.ne' (measure_ne_top _ _)]⟩

private lemma thickening_partition_properties {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)] {m : ℕ}
    {κ₀ : ℝ≥0∞} {δ : ℝ} (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hKm : IsKLevyFamily m μ)
    (A : ∀ i, Fin m → Set (X i)) (hAm : ∀ i j, MeasurableSet (A i j))
    (hAμ : ∀ i j, κ₀ ≤ μ i (A i j))
    (hAsep : ∀ i j l, j ≠ l → ENNReal.ofReal δ ≤ setInfEdist (A i j) (A i l)) :
    let C : ∀ i, Fin m → Set (X i) := fun i j ↦ Metric.thickening (δ / 4) (A i j)
    (∀ i j l, j ≠ l → ENNReal.ofReal (δ / 2) ≤ setInfEdist (C i j) (C i l)) ∧
    Tendsto (fun i ↦ μ i (⋃ j, C i j)ᶜ) atTop (𝓝 0) ∧
    ∀ j : Fin m, ∀ κ : ℝ≥0∞, 0 < κ →
      Tendsto (fun i ↦ obsDiam ((μ i (C i j))⁻¹ • (μ i).restrict (C i j)) κ) atTop (𝓝 0) := by
  intro C
  have hC_meas : ∀ i j, MeasurableSet (C i j) := fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have hC_sep : ∀ i j l, j ≠ l → ENNReal.ofReal (δ / 2) ≤ setInfEdist (C i j) (C i l) :=
    fun i j l hjl ↦ le_setInfEdist_iff.mpr fun x hx y hy ↦ by
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp hy
      have hab : δ ≤ dist a b := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp <| by
        rw [← edist_dist]; exact (hAsep i j l hjl).trans (setInfEdist_le_edist ha hb)
      have htri := dist_triangle4 a x y b; rw [dist_comm a x] at htri
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hC_ge : ∀ i j, κ₀ ≤ μ i (C i j) := fun i j ↦
    (hAμ i j).trans (measure_mono (Metric.self_subset_thickening (by linarith) _))
  refine ⟨hC_sep, ?_, ?_⟩
  · rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
      (hKm (fun _ ↦ min κ₀ ε) (fun _ ↦ lt_min hκ₀ hε))
      (ENNReal.ofReal (δ / 8)) (ENNReal.ofReal_pos.mpr (by linarith))
    refine ⟨N, fun i hi ↦ ?_⟩; by_contra hgt; push Not at hgt
    let B : Fin (m + 1) → Set (X i) := Fin.snoc (A i) (⋃ j, C i j)ᶜ
    have hAR : ∀ j, ENNReal.ofReal (δ / 4) ≤ setInfEdist (A i j) (⋃ j, C i j)ᶜ := fun j ↦
      le_setInfEdist_iff.mpr fun a ha x hx ↦ by
        rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_; by_contra hlt; push Not at hlt
        exact hx (mem_iUnion.mpr ⟨j, Metric.mem_thickening_iff.mpr ⟨a, ha, by rwa [dist_comm]⟩⟩)
    have hle := (le_separationDist_of_family (A := B) (κ := fun _ ↦ min κ₀ ε)
      (Fin.lastCases
        (by simp only [B, Fin.snoc_last]; exact (MeasurableSet.iUnion (hC_meas i)).compl)
        fun j ↦ by simp only [B, Fin.snoc_castSucc]; exact hAm i j)
      (Fin.lastCases (by simp only [B, Fin.snoc_last]; exact (min_le_right _ _).trans hgt.le)
        fun j ↦ by simp only [B, Fin.snoc_castSucc]; exact (min_le_left _ _).trans (hAμ i j))
      (Fin.lastCases
        (Fin.lastCases (fun h ↦ absurd rfl h) fun s' _ ↦ by
          simp only [B, Fin.snoc_last, Fin.snoc_castSucc]; rw [setInfEdist_comm]; exact hAR s')
        fun r' ↦ Fin.lastCases
          (fun _ ↦ by simp only [B, Fin.snoc_last, Fin.snoc_castSucc]; exact hAR r')
          fun s' hrs ↦ by
          simp only [B, Fin.snoc_castSucc]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
            (hAsep i r' s' fun h ↦ hrs (congrArg Fin.castSucc h)))).trans (hN i hi)
    linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle]
  · intro j κ hκ; rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    set κ' : ℝ≥0∞ := κ / 2; have hκ' : 0 < κ' := ENNReal.div_pos hκ.ne' ENNReal.ofNat_ne_top
    set η : ℝ≥0∞ := min κ₀ (κ₀ * κ'); set ε' : ℝ≥0∞ := min ε (ENNReal.ofReal (δ / 2))
    have hε' : 0 < ε' := lt_min hε (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
      (hKm (fun _ ↦ η) (fun _ ↦ lt_min hκ₀ (ENNReal.mul_pos hκ₀.ne' hκ'.ne')))
      (ε' / 2) (ENNReal.div_pos hε'.ne' ENNReal.ofNat_ne_top)
    refine ⟨N, fun i hi ↦ ?_⟩
    set ν : Measure (X i) := (μ i (C i j))⁻¹ • (μ i).restrict (C i j)
    have hμC_pos : 0 < μ i (C i j) := hκ₀.trans_le (hC_ge i j)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_cond hμC_pos
    have hobs_le : obsDiam ν κ ≤ separationDist₂ ν κ' κ' := by
      have h2 : 2 * κ' = κ := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
      simpa only [h2] using obsDiam_two_mul_le_separationDist₂ ν hκ'
    refine hobs_le.trans (separationDist₂_le fun E₀ hE₀ hν₀ E₁ hE₁ hν₁ ↦ ?_)
    have hE_mass : ∀ {E : Set (X i)}, MeasurableSet E → κ' ≤ ν E → η ≤ μ i (E ∩ C i j) :=
      fun {E} hE hνE ↦ by
        have h1 : κ' ≤ (μ i (C i j))⁻¹ * μ i (E ∩ C i j) := by
          simpa [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hE] using hνE
        exact (min_le_right _ _).trans <| (mul_le_mul_left (hC_ge i j) κ').trans <|
          (mul_le_mul_right h1 _).trans_eq <| by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hμC_pos.ne' (measure_ne_top _ _), one_mul]
    let B : Fin (m + 1) → Set (X i) :=
      Fin.snoc (Function.update (C i) j (E₀ ∩ C i j)) (E₁ ∩ C i j)
    set dE : ℝ≥0∞ := min (setInfEdist E₀ E₁) (ENNReal.ofReal (δ / 2)) with hdE_def
    have hsub : ∀ {S₁ S₂ T₁ T₂ : Set (X i)}, S₁ ⊆ T₁ → S₂ ⊆ T₂ →
        setInfEdist T₁ T₂ ≤ setInfEdist S₁ S₂ := fun h₁ h₂ ↦
      le_setInfEdist_iff.mpr fun x hx y hy ↦ setInfEdist_le_edist (h₁ hx) (h₂ hy)
    have hB_last : B (Fin.last m) = E₁ ∩ C i j := Fin.snoc_last _ _
    have hB_cast : ∀ l : Fin m, B l.castSucc = if l = j then E₀ ∩ C i j else C i l := fun l ↦ by
      simp only [B, Fin.snoc_castSucc]; by_cases h : l = j <;> simp [h]
    have hdE_le : dE ≤ ε' / 2 := (le_separationDist_of_family (A := B) (κ := fun _ ↦ η)
      (Fin.lastCases (hB_last ▸ hE₁.inter (hC_meas i j)) fun l ↦ by
        rw [hB_cast l]; split_ifs with h
        · exact h ▸ hE₀.inter (hC_meas i l)
        · exact hC_meas i l)
      (Fin.lastCases (hB_last ▸ hE_mass hE₁ hν₁) fun l ↦ by
        rw [hB_cast l]; split_ifs with h
        · exact h ▸ hE_mass hE₀ hν₀
        · exact (min_le_left _ _).trans (hC_ge i l))
      (Fin.lastCases
        (Fin.lastCases (fun h ↦ absurd rfl h) fun s' _ ↦ by
          rw [hB_last, hB_cast s']; split_ifs with h
          · rw [setInfEdist_comm]
            exact (min_le_left _ _).trans (hsub inter_subset_left inter_subset_left)
          · exact (min_le_right _ _).trans
              ((hC_sep i j s' (Ne.symm h)).trans (hsub inter_subset_right subset_rfl)))
        fun r' ↦ Fin.lastCases (fun _ ↦ by
          rw [hB_last, hB_cast r']; split_ifs with h
          · exact h ▸ (min_le_left _ _).trans (hsub inter_subset_left inter_subset_left)
          · exact (min_le_right _ _).trans
              ((hC_sep i r' j h).trans (hsub subset_rfl inter_subset_right)))
          fun s' hrs ↦ by
            have hsubC : ∀ t : Fin m, B t.castSucc ⊆ C i t := fun t ↦ by
              rw [hB_cast t]; split_ifs with h; exacts [h ▸ inter_subset_right, subset_rfl]
            exact (min_le_right _ _).trans
              ((hC_sep i r' s' fun h ↦ hrs (congrArg Fin.castSucc h)).trans
                (hsub (hsubC r') (hsubC s'))))).trans (hN i hi)
    have hhalf_lt : ε' / 2 < ε' :=
      ENNReal.half_lt_self hε'.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    rw [hdE_def] at hdE_le
    rcases le_total (setInfEdist E₀ E₁) (ENNReal.ofReal (δ / 2)) with h | h
    · rw [min_eq_left h] at hdE_le; exact hdE_le.trans (hhalf_lt.le.trans (min_le_left _ _))
    · rw [min_eq_right h] at hdE_le
      exact absurd hdE_le (hhalf_lt.trans_le (min_le_right _ _)).not_ge

private def lowerMedian {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) : ℝ :=
  sInf {t : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ (ν.map f) (Iic t)}

private lemma lowerMedian_const_mul {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {c : ℝ} (hc : 0 < c) {f : X → ℝ} (hf : Measurable f) :
    lowerMedian ν (fun x ↦ c * f x) = c * lowerMedian ν f := by
  have hcf : Measurable (fun x ↦ c * f x) := measurable_const.mul hf
  have hset : {t : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ (ν.map (fun x ↦ c * f x)) (Iic t)} =
      c • {u : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ (ν.map f) (Iic u)} := by
    ext t; simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro ht; refine ⟨c⁻¹ * t, ?_, mul_inv_cancel_left₀ hc.ne' t⟩
      rw [Measure.map_apply hf measurableSet_Iic]
      rw [Measure.map_apply hcf measurableSet_Iic] at ht
      rwa [show f ⁻¹' Iic (c⁻¹ * t) = (fun x ↦ c * f x) ⁻¹' Iic t by
        ext x; simp only [mem_preimage, mem_Iic, inv_mul_eq_div, le_div_iff₀' hc]]
    · rintro ⟨u, hu, rfl⟩
      rw [Measure.map_apply hcf measurableSet_Iic]
      rw [Measure.map_apply hf measurableSet_Iic] at hu
      rwa [show (fun x ↦ c * f x) ⁻¹' Iic (c * u) = f ⁻¹' Iic u by
        ext x; simp only [mem_preimage, mem_Iic, mul_le_mul_iff_right₀ hc]]
  simp only [lowerMedian, hset]; exact Real.sInf_smul_of_nonneg hc.le _

private lemma lowerMedian_mem_Icc_of_prob {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f)
    {a b : ℝ} (hgt : (2 : ℝ≥0∞)⁻¹ < (ν.map f) (Icc a b)) : lowerMedian ν f ∈ Icc a b := by
  have hhi : (2 : ℝ≥0∞)⁻¹ ≤ (ν.map f) (Iic b) := hgt.le.trans (measure_mono fun _ h ↦ h.2)
  have hlo : ∀ t, t ∈ {u | (2 : ℝ≥0∞)⁻¹ ≤ (ν.map f) (Iic u)} → a ≤ t := fun t ht ↦ by
    change (2 : ℝ≥0∞)⁻¹ ≤ (ν.map f) (Iic t) at ht; by_contra hlt; push Not at hlt
    have hdisj : Disjoint (Iic t) (Icc a b) :=
      disjoint_left.mpr fun _ hyt hyI ↦ (not_le.mpr hlt) (hyI.1.trans hyt)
    have hsum : 1 < (ν.map f) (Iic t) + (ν.map f) (Icc a b) := by
      rw [← ENNReal.inv_two_add_inv_two]
      exact (ENNReal.add_lt_add_left (by simp) hgt).trans_le (add_le_add ht le_rfl)
    have : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hf .univ]; simp⟩
    exact hsum.not_ge (by rw [← measure_union hdisj measurableSet_Icc]; exact prob_le_one)
  exact ⟨le_csInf ⟨b, hhi⟩ hlo, csInf_le ⟨a, hlo⟩ hhi⟩

private lemma measure_edist_lowerMedian_gt_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {κ ρ : ℝ≥0∞} (hκ : κ < (2 : ℝ≥0∞)⁻¹) (hobs : obsDiam ν κ < ρ)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ν {x | 2 * ρ < edist (f x) (lowerMedian ν f)} ≤ κ := by
  have hfm : Measurable f := hf.continuous.measurable
  have hpd : partialDiam (ν.map f) (1 - κ) < ρ := (partialDiam_map_le_obsDiam hf).trans_lt hobs
  rw [partialDiam_def] at hpd; simp only [iInf_lt_iff] at hpd; obtain ⟨B, hBm, hνB, hdiam⟩ := hpd
  have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 - κ := by
    by_contra hle; push Not at hle
    exact (not_le.mpr <| by
      rw [← ENNReal.inv_two_add_inv_two]; exact ENNReal.add_lt_add_left (by simp) hκ)
      (tsub_le_iff_right.mp hle)
  obtain ⟨c, hcB⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).trans (hhalf_lt.trans_le hνB)).ne'
  rcases eq_or_ne ρ ∞ with rfl | hρ_top
  · simp [ENNReal.mul_top two_ne_zero]
  have hB_sub : B ⊆ Icc (c - ρ.toReal) (c + ρ.toReal) := fun y hy ↦ by
    have hle : edist y c ≤ ρ := (Metric.edist_le_ediam_of_mem hy hcB).trans hdiam.le
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hρ_top] at hle
    have := abs_le.mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle)
    exact ⟨by linarith, by linarith⟩
  have hmed := lowerMedian_mem_Icc_of_prob ν hfm <|
    hhalf_lt.trans_le (hνB.trans (measure_mono hB_sub))
  have hmed_dist : edist c (lowerMedian ν f) ≤ ρ := by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hρ_top]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hmed.2], by linarith [hmed.1]⟩)
  have hsub : {x | 2 * ρ < edist (f x) (lowerMedian ν f)} ⊆ (f ⁻¹' B)ᶜ := fun x hx hmem ↦
    hx.not_ge <| (edist_triangle (f x) c (lowerMedian ν f)).trans <|
      (add_le_add ((Metric.edist_le_ediam_of_mem (mem_preimage.mp hmem) hcB).trans hdiam.le)
        hmed_dist).trans_eq (two_mul ρ).symm
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub (hfm hBm), ← Measure.map_apply hfm hBm]
  exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp hνB)

private lemma iSup_edist_lowerMedian_ne_top {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), edist (lowerMedian ν₁ f) (lowerMedian ν₂ f)) ≠ ∞ := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ν₁ univ ≠ 0)
  have hcover : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      ∃ R : ℕ, (2 : ℝ≥0∞)⁻¹ < ν (Metric.ball x₀ R) := fun ν _ ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ν (Metric.ball x₀ n)) atTop (𝓝 1) := by
      rw [← measure_univ (μ := ν), ← Metric.iUnion_ball_nat x₀]
      exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Metric.ball_subset_ball (by exact_mod_cast h)
    have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [← ENNReal.inv_two_add_inv_two]; exact ENNReal.lt_add_right (by simp) (by simp)
    exact ((tendsto_order.mp htend).1 _ hlt).exists
  obtain ⟨R₁, hR₁⟩ := hcover ν₁; obtain ⟨R₂, hR₂⟩ := hcover ν₂
  have hbd : ∀ (ν : Measure X) [IsProbabilityMeasure ν] (r : ℕ),
      (2 : ℝ≥0∞)⁻¹ < ν (Metric.ball x₀ r) → ∀ (f : X → ℝ), LipschitzWith 1 f →
      lowerMedian ν f ∈ Icc (f x₀ - r) (f x₀ + r) := fun ν _ r hr f hf ↦
    lowerMedian_mem_Icc_of_prob ν hf.continuous.measurable <| hr.trans_le <| by
      rw [Measure.map_apply hf.continuous.measurable measurableSet_Icc]
      refine measure_mono fun y hy ↦ ?_
      have h1 := abs_le.mp (by simpa [Real.dist_eq] using hf.dist_le_mul y x₀)
      have h2 : dist y x₀ < (r : ℝ) := Metric.mem_ball.mp hy
      exact ⟨by linarith, by linarith⟩
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (R₁ : ℝ) + (R₂ : ℝ))) <|
    iSup₂_le fun f hf ↦ ?_
  have h1 := hbd ν₁ R₁ hR₁ f hf; have h2 := hbd ν₂ R₂ hR₂ f hf
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)

private lemma exists_diagonal_coupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    (C : Fin m → Set X) (hCm : ∀ j, MeasurableSet (C j))
    (hCdisj : Pairwise fun j l ↦ Disjoint (C j) (C l)) (hCpos : ∀ j, 0 < μ (C j))
    (q : Fin m → Y) (w : Fin m → ℝ≥0∞) (hw_sum : ∑ j, w j = 1) :
    let νC : Fin m → Measure X := fun j ↦ (μ (C j))⁻¹ • μ.restrict (C j)
    let rem : ℝ≥0∞ := 1 - ∑ j, min (μ (C j)) (w j)
    ∃ π : Measure (X × Y), IsProbabilityMeasure π ∧
      π.map Prod.fst = μ ∧ π.map Prod.snd = ∑ j, w j • Measure.dirac (q j) ∧
      ∀ s : Set (X × Y), MeasurableSet s → π s ≤ ∑ j, νC j {x | (x, q j) ∈ s} + rem := by
  intro νC rem; set ν : Measure Y := ∑ j : Fin m, w j • Measure.dirac (q j)
  have hνC_prob : ∀ j, IsProbabilityMeasure (νC j) := fun j ↦ isProbabilityMeasure_cond (hCpos j)
  set p : Fin m → ℝ≥0∞ := fun j ↦ min (μ (C j)) (w j)
  let μ_d : Measure X := ∑ j : Fin m, p j • νC j
  let ν_d : Measure Y := ∑ j : Fin m, p j • Measure.dirac (q j)
  have hμd_le : μ_d ≤ μ := Measure.le_iff.mpr fun s hs ↦ by
    rw [measure_finset_sum_apply]
    calc ∑ j, (p j • νC j) s
        = ∑ j, p j * ((μ (C j))⁻¹ * μ (s ∩ C j)) := by simp [νC, Measure.restrict_apply hs]
      _ ≤ ∑ j, μ (C j) * ((μ (C j))⁻¹ * μ (s ∩ C j)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_left (min_le_left _ _) _
      _ = ∑ j, μ (s ∩ C j) := Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (hCpos j).ne' (measure_ne_top _ _), one_mul]
      _ = μ (⋃ j, s ∩ C j) := by
          rw [measure_iUnion (fun _ _ h ↦ (hCdisj h).mono inter_subset_right inter_subset_right)
            fun j ↦ hs.inter (hCm j), tsum_fintype]
      _ ≤ μ s := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
  have hνd_le : ν_d ≤ ν := Measure.le_iff.mpr fun s _ ↦ by
    rw [measure_finset_sum_apply, measure_finset_sum_apply]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_left (min_le_right _ _) _
  have : IsFiniteMeasure μ_d := ⟨(hμd_le univ).trans_lt (measure_lt_top _ _)⟩
  have : IsProbabilityMeasure ν := ⟨by simp [ν, hw_sum]⟩
  have : IsFiniteMeasure ν_d := ⟨(hνd_le univ).trans_lt (measure_lt_top _ _)⟩
  let μ_r : Measure X := μ - μ_d; let ν_r : Measure Y := ν - ν_d
  have hμr : μ_r univ = rem := by
    rw [Measure.sub_apply .univ hμd_le, measure_univ]; simp [μ_d, measure_univ, rem, p]
  have hνr : ν_r univ = rem := by
    rw [Measure.sub_apply .univ hνd_le, measure_univ]; simp [ν_d, rem, p]
  have hrem_fin : rem ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have : IsFiniteMeasure μ_r := ⟨by rw [hμr]; exact hrem_fin.lt_top⟩
  have : IsFiniteMeasure ν_r := ⟨by rw [hνr]; exact hrem_fin.lt_top⟩
  let π_r : Measure (X × Y) := if rem = 0 then 0 else rem⁻¹ • μ_r.prod ν_r
  let π : Measure (X × Y) := (∑ j : Fin m, p j • (νC j).map (fun x ↦ (x, q j))) + π_r
  have hpair : ∀ j : Fin m, Measurable (fun x : X ↦ (x, q j)) := fun _ ↦
    measurable_id.prodMk measurable_const
  have hπ_fst : π.map Prod.fst = μ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_finset_sum' measurable_fst.aemeasurable]
    have h1 : ∑ j : Fin m, (p j • (νC j).map (fun x ↦ (x, q j))).map Prod.fst = μ_d :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_map measurable_fst (hpair j)]; simp [Function.comp_def]
    have h2 : π_r.map Prod.fst = μ_r := by
      by_cases hrem : rem = 0
      · simpa [π_r, hrem] using (Measure.measure_univ_eq_zero.mp (hμr.trans hrem)).symm
      · simp only [π_r, hrem, ↓reduceIte]
        rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hνr,
          smul_smul, ENNReal.inv_mul_cancel hrem hrem_fin, one_smul]
    rw [h1, h2, add_comm, Measure.sub_add_cancel_of_le hμd_le]
  have hπ_snd : π.map Prod.snd = ν := by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_finset_sum' measurable_snd.aemeasurable]
    have h1 : ∑ j : Fin m, (p j • (νC j).map (fun x ↦ (x, q j))).map Prod.snd = ν_d :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_map measurable_snd (hpair j)]
        simp [Function.comp_def, Measure.map_const, measure_univ]
    have h2 : π_r.map Prod.snd = ν_r := by
      by_cases hrem : rem = 0
      · simpa [π_r, hrem] using (Measure.measure_univ_eq_zero.mp (hνr.trans hrem)).symm
      · simp only [π_r, hrem, ↓reduceIte]
        rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, hμr,
          smul_smul, ENNReal.inv_mul_cancel hrem hrem_fin, one_smul]
    rw [h1, h2, add_comm, Measure.sub_add_cancel_of_le hνd_le]
  refine ⟨π, ⟨by
    have h := congrArg (fun M : Measure X ↦ M univ) hπ_fst
    rwa [Measure.map_apply measurable_fst .univ, preimage_univ, measure_univ (μ := μ)] at h⟩,
    hπ_fst, hπ_snd, fun s hs ↦ ?_⟩
  simp only [π, add_apply]
  refine add_le_add (by
    rw [measure_finset_sum_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (hpair j) hs]
    exact (mul_le_mul_left ((min_le_left _ _).trans prob_le_one) _).trans_eq (one_mul _)) <|
    (measure_mono (subset_univ s)).trans_eq <| by
      by_cases hrem : rem = 0
      · simp [π_r, hrem]
      · simp only [π_r, hrem, ↓reduceIte, smul_apply, smul_eq_mul]
        rw [← univ_prod_univ, Measure.prod_prod, hμr, hνr, ← mul_assoc,
          ENNReal.inv_mul_cancel hrem hrem_fin, one_mul]

private lemma lipschitzWith_one_finset_inf' {α ι : Type*} [PseudoMetricSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, LipschitzWith 1 (f i)) :
    LipschitzWith 1 (fun x ↦ s.inf' hs fun i ↦ f i x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have h : ∀ a b : α, (s.inf' hs fun i ↦ f i a) ≤ (s.inf' hs fun i ↦ f i b) + dist a b := by
      intro a b; rw [← sub_le_iff_le_add]; refine Finset.le_inf' _ _ fun i hi ↦ ?_
      have := (le_abs_self _).trans (by simpa [Real.dist_eq] using (hf i hi).dist_le_mul a b)
      linarith [Finset.inf'_le (f := fun i ↦ f i a) hi]
    exact ⟨by linarith [h y x, dist_comm y x], by linarith [h x y]⟩

private lemma lipschitzWith_one_finset_sup' {α ι : Type*} [PseudoMetricSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, LipschitzWith 1 (f i)) :
    LipschitzWith 1 (fun x ↦ s.sup' hs fun i ↦ f i x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have h : ∀ a b : α, (s.sup' hs fun i ↦ f i a) ≤ (s.sup' hs fun i ↦ f i b) + dist a b :=
      fun a b ↦ Finset.sup'_le _ _ fun i hi ↦ by
        have := (le_abs_self _).trans (by simpa [Real.dist_eq] using (hf i hi).dist_le_mul a b)
        linarith [Finset.le_sup' (f := fun i ↦ f i b) hi]
    exact ⟨by linarith [h y x, dist_comm y x], by linarith [h x y]⟩

private lemma obsEDist_le_of_levy_pieces {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite Y] (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (C : Fin m → Set X) (hCm : ∀ j, MeasurableSet (C j))
    (hCdisj : Pairwise fun j l ↦ Disjoint (C j) (C l)) (hCpos : ∀ j, 0 < μ (C j))
    (q : Fin m → Y) (w : Fin m → ℝ≥0∞) (hw_sum : ∑ j, w j = 1)
    {ε_m ε_d κ ρ : ℝ≥0∞} (hκ : κ < (2 : ℝ≥0∞)⁻¹) (hεd_top : ε_d ≠ ∞) (hρ_top : ρ ≠ ∞)
    (hcompl : μ (⋃ j, C j)ᶜ ≤ ε_m)
    (hweights : ∑ j, max (μ (C j) - w j) (w j - μ (C j)) ≤ ε_m)
    (hobs : ∀ j, obsDiam ((μ (C j))⁻¹ • μ.restrict (C j)) κ < ρ)
    (hd_upper : ∀ (f : X → ℝ), LipschitzWith 1 f → ∀ j l,
      edist (lowerMedian ((μ (C j))⁻¹ • μ.restrict (C j)) f)
        (lowerMedian ((μ (C l))⁻¹ • μ.restrict (C l)) f) ≤ edist (q j) (q l) + ε_d)
    (hd_lower : ∀ j l, ∃ f : X → ℝ, LipschitzWith 1 f ∧
      edist (q j) (q l) ≤
        edist (lowerMedian ((μ (C j))⁻¹ • μ.restrict (C j)) f)
          (lowerMedian ((μ (C l))⁻¹ • μ.restrict (C l)) f) + ε_d) :
    obsEDist μ (∑ j : Fin m, w j • Measure.dirac (q j)) ≤
      max (2 * ρ + ε_d) (ε_m + (m : ℝ≥0∞) ^ 3 * κ + ε_m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set ν : Measure Y := ∑ j : Fin m, w j • Measure.dirac (q j)
  let νC : Fin m → Measure X := fun j ↦ (μ (C j))⁻¹ • μ.restrict (C j)
  have hνC_prob : ∀ j, IsProbabilityMeasure (νC j) := fun j ↦ isProbabilityMeasure_cond (hCpos j)
  obtain ⟨π, _, hπ_fst, hπ_snd, hπ_le⟩ :=
    exists_diagonal_coupling μ C hCm hCdisj hCpos q w hw_sum
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval π
  let φ : I → X := Prod.fst ∘ Φ; let ψ : I → Y := Prod.snd ∘ Φ
  have hφ : MeasurePreserving φ volume μ :=
    (⟨measurable_fst, hπ_fst⟩ : MeasurePreserving _ _ _).comp hΦ
  have hψ : MeasurePreserving ψ volume ν :=
    (⟨measurable_snd, hπ_snd⟩ : MeasurePreserving _ _ _).comp hΦ
  set rem : ℝ≥0∞ := 1 - ∑ j, min (μ (C j)) (w j)
  have hrem_le : rem ≤ ε_m + ε_m := by
    have h1 : (1 : ℝ≥0∞) = (∑ j, μ (C j)) + μ (⋃ j, C j)ᶜ := by
      rw [show ∑ j : Fin m, μ (C j) = μ (⋃ j, C j) by rw [measure_iUnion hCdisj hCm, tsum_fintype],
        measure_add_measure_compl (MeasurableSet.iUnion hCm), measure_univ]
    have h2 : ∑ j, μ (C j) ≤ (∑ j, min (μ (C j)) (w j)) + ∑ j, (μ (C j) - w j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases le_total (μ (C j)) (w j) with h | h
      · rw [min_eq_left h]; exact le_self_add
      · rw [min_eq_right h, add_tsub_cancel_of_le h]
    refine tsub_le_iff_left.mpr <| h1 ▸ (add_le_add h2 hcompl).trans ?_
    rw [add_assoc]; exact add_le_add le_rfl (add_le_add
      ((Finset.sum_le_sum fun j _ ↦ le_max_left _ _).trans hweights) le_rfl)
  have hπ_ev : ∀ (f : X → ℝ) (hf : Measurable f) (g : Y → ℝ) (r : ℝ≥0∞),
      volume {s : I | r < edist (f (φ s)) (g (ψ s))} ≤
        ∑ j, νC j {x | r < edist (f x) (g (q j))} + rem := fun f hf g r ↦ by
    have hm' : MeasurableSet {z : X × Y | r < edist (f z.1) (g z.2)} :=
      measurableSet_lt measurable_const
        ((hf.comp measurable_fst).edist ((measurable_of_finite g).comp measurable_snd))
    rw [show volume {s : I | r < edist (f (φ s)) (g (ψ s))} = π {z | r < edist (f z.1) (g z.2)} by
      simpa [φ, ψ] using hΦ.measure_preimage hm'.nullMeasurableSet]
    exact hπ_le _ hm'
  set B_val : ℝ≥0∞ := max (2 * ρ + ε_d) (ε_m + (m : ℝ≥0∞) ^ 3 * κ + ε_m)
  refine (obsEDist_le hφ hψ).trans (kyFanHausdorffEDist_le ?_ ?_)
  · rintro _ ⟨f, hf, rfl⟩
    let c : Fin m → ℝ := fun j ↦ lowerMedian (νC j) f
    let g : Y → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ c l + dist y (q l)
    have hg_lip : LipschitzWith 1 g := lipschitzWith_one_finset_inf' _ fun l _ ↦
      LipschitzWith.of_dist_le_mul fun a b ↦ by simpa [Real.dist_eq] using abs_dist_sub_le a b (q l)
    have hcg : ∀ j, edist (c j) (g (q j)) ≤ ε_d := fun j ↦ by
      have hg_le : g (q j) ≤ c j := by
        simpa using Finset.inf'_le (f := fun l ↦ c l + dist (q j) (q l)) (Finset.mem_univ j)
      have hg_ge : c j - ε_d.toReal ≤ g (q j) := Finset.le_inf' _ _ fun l _ ↦ by
        have hup := hd_upper f hf j l
        rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hεd_top,
          ← ENNReal.ofReal_add dist_nonneg ENNReal.toReal_nonneg] at hup
        linarith [(le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff
          (add_nonneg dist_nonneg ENNReal.toReal_nonneg)).mp hup)]
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hεd_top]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
    refine ⟨g ∘ ψ, ⟨g, hg_lip, rfl⟩, kyFanEDist_le_iff.mpr <|
      (hπ_ev f hf.continuous.measurable g B_val).trans ?_⟩
    have hpiece : ∀ j, νC j {x | B_val < edist (f x) (g (q j))} ≤ κ := fun j ↦
      (measure_mono fun x hx ↦ by
        by_contra hle; exact hx.not_ge <| ((edist_triangle (f x) (c j) (g (q j))).trans
          (add_le_add (not_lt.mp hle) (hcg j))).trans (le_max_left _ _)).trans
        (measure_edist_lowerMedian_gt_le (νC j) hκ (hobs j) hf)
    have hm_le3 : (m : ℝ≥0∞) ≤ (m : ℝ≥0∞) ^ 3 :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hm) (by norm_num))
    calc ∑ j, νC j {x | B_val < edist (f x) (g (q j))} + rem
        ≤ (∑ _j : Fin m, κ) + (ε_m + ε_m) :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hpiece j) hrem_le
      _ ≤ (m : ℝ≥0∞) ^ 3 * κ + (ε_m + ε_m) := by
          simpa using add_le_add (mul_le_mul_left hm_le3 κ) le_rfl
      _ ≤ B_val := (by rw [add_left_comm, ← add_assoc] :
          (m : ℝ≥0∞) ^ 3 * κ + (ε_m + ε_m) = ε_m + (m : ℝ≥0∞) ^ 3 * κ + ε_m) ▸ le_max_right _ _
  · rintro _ ⟨g, hg, rfl⟩
    choose f_pair hf_lip hf_att using hd_lower
    let h_pair : Fin m → Fin m → X → ℝ := fun r l x ↦
      if lowerMedian (νC l) (f_pair r l) ≤ lowerMedian (νC r) (f_pair r l)
      then f_pair r l x - lowerMedian (νC l) (f_pair r l)
      else lowerMedian (νC l) (f_pair r l) - f_pair r l x
    have hh_lip : ∀ r l, LipschitzWith 1 (h_pair r l) := fun r l ↦ by
      dsimp only [h_pair]; split_ifs <;> refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      · simpa [Real.dist_eq] using (hf_lip r l).dist_le_mul x y
      · rw [NNReal.coe_one, one_mul, Real.dist_eq,
          show lowerMedian (νC l) (f_pair r l) - f_pair r l x -
            (lowerMedian (νC l) (f_pair r l) - f_pair r l y) =
            -(f_pair r l x - f_pair r l y) by ring, abs_neg]
        simpa [Real.dist_eq] using (hf_lip r l).dist_le_mul x y
    let φ_fn : Fin m → X → ℝ := fun l x ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ h_pair r l x
    let F : X → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ g (q l) + φ_fn l x
    have hF_lip : LipschitzWith 1 F := lipschitzWith_one_finset_inf' _ fun l _ ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using
          (lipschitzWith_one_finset_sup' _ fun r _ ↦ hh_lip r l).dist_le_mul x y
    refine ⟨F ∘ φ, ⟨F, hF_lip, rfl⟩, kyFanEDist_le_iff.mpr <|
      (hπ_ev F hF_lip.continuous.measurable g B_val).trans ?_⟩
    have hpiece : ∀ j, νC j {x | B_val < edist (F x) (g (q j))} ≤ (m : ℝ≥0∞) ^ 2 * κ := fun j ↦ by
      let bad : Fin m → Fin m → Set X := fun r l ↦
        {x | 2 * ρ < edist (f_pair r l x) (lowerMedian (νC j) (f_pair r l))}
      have hsub : {x | B_val < edist (F x) (g (q j))} ⊆ ⋃ r, ⋃ l, bad r l := fun x hx ↦ by
        by_contra hnot; simp only [mem_iUnion, bad, mem_ofPred_eq, not_exists, not_lt] at hnot
        have h2ρ_fin : 2 * ρ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hρ_top
        have hgood : ∀ r l, |f_pair r l x - lowerMedian (νC j) (f_pair r l)| ≤ (2 * ρ).toReal :=
          fun r l ↦ (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp <| by
            have h1 := hnot r l
            rwa [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal h2ρ_fin] at h1
        have hF_le : F x ≤ g (q j) + (2 * ρ).toReal + ε_d.toReal := by
          have h1 := Finset.inf'_le (f := fun l ↦ g (q l) + φ_fn l x) (Finset.mem_univ j)
          have h2 : φ_fn j x ≤ (2 * ρ).toReal := Finset.sup'_le _ _ fun r _ ↦ by
            have hgr := hgood r j; dsimp only [h_pair]; split_ifs
            · exact (le_abs_self _).trans hgr
            · rw [← abs_neg, neg_sub] at hgr; exact (le_abs_self _).trans hgr
          linarith [ENNReal.toReal_nonneg (a := ε_d)]
        have hF_ge : g (q j) - (2 * ρ).toReal - ε_d.toReal ≤ F x :=
          Finset.le_inf' _ _ fun l _ ↦ by
            have hsup := Finset.le_sup' (f := fun r ↦ h_pair r l x) (Finset.mem_univ j)
            have hlow := hf_att j l
            rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hεd_top,
              ← ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg] at hlow
            have hdist := (ENNReal.ofReal_le_ofReal_iff
              (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)).mp hlow
            have hh_ge : |lowerMedian (νC j) (f_pair j l) - lowerMedian (νC l) (f_pair j l)| -
                (2 * ρ).toReal ≤ h_pair j l x := by
              have hgj := abs_le.mp (hgood j l); dsimp only [h_pair]; split_ifs with hle
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
              · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle)), neg_sub]; linarith
            have hg_diff : g (q j) - g (q l) ≤ dist (q j) (q l) :=
              (le_abs_self _).trans (by simpa [Real.dist_eq] using hg.dist_le_mul (q j) (q l))
            linarith
        exact hx.not_ge <| ((by
          rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal h2ρ_fin,
            ← ENNReal.ofReal_toReal hεd_top,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩) :
          edist (F x) (g (q j)) ≤ 2 * ρ + ε_d)).trans (le_max_left _ _)
      calc νC j {x | B_val < edist (F x) (g (q j))}
          ≤ ∑ r : Fin m, ∑ l : Fin m, νC j (bad r l) :=
            (measure_mono hsub).trans <| (measure_iUnion_fintype_le _ _).trans <|
              Finset.sum_le_sum fun r _ ↦ measure_iUnion_fintype_le _ _
        _ ≤ ∑ _r : Fin m, ∑ _l : Fin m, κ := Finset.sum_le_sum fun r _ ↦
            Finset.sum_le_sum fun l _ ↦
              measure_edist_lowerMedian_gt_le (νC j) hκ (hobs j) (hf_lip r l)
        _ = (m : ℝ≥0∞) ^ 2 * κ := by simp [sq, mul_assoc]
    calc ∑ j, νC j {x | B_val < edist (F x) (g (q j))} + rem
        ≤ (∑ _j : Fin m, (m : ℝ≥0∞) ^ 2 * κ) + (ε_m + ε_m) :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hpiece j) hrem_le
      _ ≤ B_val := by
          have heq : (∑ _j : Fin m, (m : ℝ≥0∞) ^ 2 * κ) + (ε_m + ε_m) =
              ε_m + (m : ℝ≥0∞) ^ 3 * κ + ε_m := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_succ']
            rw [add_left_comm, ← add_assoc]
          exact heq ▸ le_max_right _ _

private structure FinPseudo (m : ℕ) (d₀ : Fin m → Fin m → ℝ)
    (hd₀_self : ∀ j, d₀ j j = 0) (hd₀_comm : ∀ j l, d₀ j l = d₀ l j)
    (hd₀_tri : ∀ j l r, d₀ j r ≤ d₀ j l + d₀ l r) where
  val : Fin m

private instance FinPseudo.instPseudoMetricSpace {m : ℕ} {d₀ : Fin m → Fin m → ℝ}
    {hd₀_self : ∀ j, d₀ j j = 0} {hd₀_comm : ∀ j l, d₀ j l = d₀ l j}
    {hd₀_tri : ∀ j l r, d₀ j r ≤ d₀ j l + d₀ l r} :
    PseudoMetricSpace (FinPseudo m d₀ hd₀_self hd₀_comm hd₀_tri) where
  dist a b := d₀ a.val b.val; dist_self a := hd₀_self a.val
  dist_comm a b := hd₀_comm a.val b.val; dist_triangle a b c := hd₀_tri a.val b.val c.val
  edist_dist _ _ := rfl

private lemma lowerMedian_infDist_ge_of_sep {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C₁ C₂ : Set X} {δ : ℝ}
    (hδ : 0 < δ) (hC₁m : MeasurableSet C₁) (hC₁pos : 0 < μ C₁) (hC₂pos : 0 < μ C₂)
    (hsep : ENNReal.ofReal δ ≤ setInfEdist C₁ C₂) :
    ENNReal.ofReal δ ≤
      edist (lowerMedian ((μ C₁)⁻¹ • μ.restrict C₁) (fun x ↦ Metric.infDist x C₁))
        (lowerMedian ((μ C₂)⁻¹ • μ.restrict C₂) (fun x ↦ Metric.infDist x C₁)) := by
  let f : X → ℝ := fun x ↦ Metric.infDist x C₁
  have hfm : Measurable f := (Metric.lipschitz_infDist_pt C₁).continuous.measurable
  let ν₁ : Measure X := (μ C₁)⁻¹ • μ.restrict C₁; let ν₂ : Measure X := (μ C₂)⁻¹ • μ.restrict C₂
  have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_cond hC₂pos
  have hmed₁ : lowerMedian ν₁ f = 0 := by
    have h0_mem : (2 : ℝ≥0∞)⁻¹ ≤ (ν₁.map f) (Iic 0) := by
      rw [Measure.map_apply hfm measurableSet_Iic]
      have hfull : ν₁ C₁ = 1 := by
        simp [ν₁, Measure.restrict_apply hC₁m,
          ENNReal.inv_mul_cancel hC₁pos.ne' (measure_ne_top _ _)]
      exact (by rw [← ENNReal.inv_two_add_inv_two]; exact le_self_add : (2 : ℝ≥0∞)⁻¹ ≤ 1).trans
        (hfull ▸ measure_mono fun x hx ↦ by simp [f, Metric.infDist_zero_of_mem hx])
    have h0_lo : ∀ t, t ∈ {u : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ (ν₁.map f) (Iic u)} → 0 ≤ t := fun t ht ↦ by
      change (2 : ℝ≥0∞)⁻¹ ≤ (ν₁.map f) (Iic t) at ht; by_contra hlt; push Not at hlt
      have hemp : f ⁻¹' Iic t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hlt.not_ge (Metric.infDist_nonneg.trans hx)
      rw [Measure.map_apply hfm measurableSet_Iic, hemp, measure_empty] at ht
      exact (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).not_ge ht
    exact le_antisymm (csInf_le ⟨0, h0_lo⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ h0_lo)
  have hmed₂ : δ ≤ lowerMedian ν₂ f := by
    have hne : {t : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ (ν₂.map f) (Iic t)}.Nonempty := by
      have : IsProbabilityMeasure (ν₂.map f) := ⟨by rw [Measure.map_apply hfm .univ]; simp⟩
      have htend : Tendsto (fun n : ℕ ↦ (ν₂.map f) (Iic (n : ℝ))) atTop (𝓝 1) := by
        rw [← measure_univ (μ := ν₂.map f), show (univ : Set ℝ) = ⋃ n : ℕ, Iic (n : ℝ) from
          (iUnion_eq_univ_iff.mpr fun x ↦ ⟨Nat.ceil (max x 0),
            (le_max_left x 0).trans (Nat.le_ceil _)⟩).symm]
        exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
      obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 _ (by
        rw [← ENNReal.inv_two_add_inv_two]; exact ENNReal.lt_add_right (by simp) (by simp))).exists
      exact ⟨n, hn.le⟩
    refine le_csInf hne fun t ht ↦ ?_
    change (2 : ℝ≥0∞)⁻¹ ≤ (ν₂.map f) (Iic t) at ht; by_contra hlt; push Not at hlt
    have hdisj : Disjoint (f ⁻¹' Iic t) C₂ := disjoint_left.mpr fun x hxt hx₂ ↦ by
      have hge : δ ≤ f x := (Metric.le_infDist (nonempty_of_measure_ne_zero hC₁pos.ne')).mpr
        fun y hy ↦ (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp <| by
          rw [← edist_dist, edist_comm]; exact hsep.trans (setInfEdist_le_edist hy hx₂)
      linarith [show f x ≤ t from hxt]
    rw [Measure.map_apply hfm measurableSet_Iic] at ht
    simp only [ν₂, smul_apply, smul_eq_mul, Measure.restrict_apply (hfm measurableSet_Iic),
      hdisj.inter_eq, measure_empty, mul_zero] at ht
    exact (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).not_ge ht
  rw [hmed₁, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  exact ENNReal.ofReal_le_ofReal hmed₂

private lemma obsEDist_rescaled_le_of_limit {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {ti : ℝ} (hti_pos : 0 < ti) (hti_le1 : ti ≤ 1)
    (C : Fin m → Set X) (hCm : ∀ j, MeasurableSet (C j))
    (hCdisj : Pairwise fun j l ↦ Disjoint (C j) (C l)) (hCpos : ∀ j, 0 < μ (C j))
    (q : Fin m → Y) (w : Fin m → ℝ≥0∞) (hw_sum : ∑ j, w j = 1)
    {δ_err κ : ℝ≥0∞} (hδε_pos : 0 < δ_err) (hδε_fin : δ_err ≠ ∞) (hκ_half : κ < (2 : ℝ≥0∞)⁻¹)
    (hcompl : μ (⋃ j, C j)ᶜ ≤ δ_err)
    (hw : ∑ j, max (μ (C j) - w j) (w j - μ (C j)) ≤ δ_err)
    (hobs : ∀ j, obsDiam ((μ (C j))⁻¹ • μ.restrict (C j)) κ < δ_err)
    (hd_close : ∀ j l,
      |ti * (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        edist (lowerMedian ((μ (C j))⁻¹ • μ.restrict (C j)) f)
          (lowerMedian ((μ (C l))⁻¹ • μ.restrict (C l)) f)).toReal - dist (q j) (q l)| ≤
        δ_err.toReal / 2) :
    obsEDist (μ.map (RescaledSpace.toRescaled (c := ti) (hc := hti_pos)))
        (∑ j : Fin m, w j • Measure.dirac (q j)) ≤
      max (2 * δ_err + δ_err) (δ_err + (m : ℝ≥0∞) ^ 3 * κ + δ_err) := by
  let νC : Fin m → Measure X := fun j ↦ (μ (C j))⁻¹ • μ.restrict (C j)
  have hνC_prob : ∀ j, IsProbabilityMeasure (νC j) := fun j ↦ isProbabilityMeasure_cond (hCpos j)
  let d_raw : Fin m → Fin m → ℝ≥0∞ := fun j l ↦
    ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), edist (lowerMedian (νC j) f) (lowerMedian (νC l) f)
  have hd_raw_fin : ∀ j l, d_raw j l ≠ ∞ := fun j l ↦ iSup_edist_lowerMedian_ne_top (νC j) (νC l)
  let e := RescaledSpace.measurableEquiv (c := ti) (hc := hti_pos) (X := X)
  have hto_meas : Measurable (RescaledSpace.toRescaled (c := ti) (hc := hti_pos) (X := X)) :=
    e.measurable
  let μ' : Measure (RescaledSpace ti hti_pos X) := μ.map RescaledSpace.toRescaled
  let C' : Fin m → Set (RescaledSpace ti hti_pos X) := fun j ↦ e '' C j
  have hC'm : ∀ j, MeasurableSet (C' j) := fun j ↦ e.measurableSet_image.mpr (hCm j)
  have hμ'_C' : ∀ j, μ' (C' j) = μ (C j) := fun j ↦ by
    rw [Measure.map_apply hto_meas (hC'm j)]; simp [C', e]
  have hνC'_map : ∀ j,
      (μ' (C' j))⁻¹ • μ'.restrict (C' j) = (νC j).map RescaledSpace.toRescaled := fun j ↦ by
    rw [hμ'_C' j, Measure.map_smul _ hto_meas.aemeasurable]; congr 1; ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hto_meas (hs.inter (hC'm j)),
      Measure.map_apply hto_meas hs, Measure.restrict_apply (hto_meas hs)]
    congr 1; ext x; simp [C', e]
  have hmed_map : ∀ (j : Fin m) (f : RescaledSpace ti hti_pos X → ℝ), Measurable f →
      lowerMedian ((μ' (C' j))⁻¹ • μ'.restrict (C' j)) f =
        lowerMedian (νC j) (f ∘ RescaledSpace.toRescaled) := fun j f hfm ↦ by
    simp only [lowerMedian, hνC'_map j, Measure.map_map hfm hto_meas]
  have hδε_real : 0 < δ_err.toReal := ENNReal.toReal_pos hδε_pos.ne' hδε_fin
  refine obsEDist_le_of_levy_pieces μ' hm C' hC'm
    (fun _ _ h ↦ disjoint_image_of_injective e.injective (hCdisj h))
    (fun j ↦ (hμ'_C' j) ▸ hCpos j) q w hw_sum hκ_half hδε_fin hδε_fin
    (by
      rw [Measure.map_apply hto_meas (MeasurableSet.iUnion hC'm).compl,
        show RescaledSpace.toRescaled ⁻¹' (⋃ j, C' j)ᶜ = (⋃ j, C j)ᶜ by ext x; simp [C', e]]
      exact hcompl)
    (by simpa [hμ'_C'] using hw)
    (fun j ↦ lt_of_le_of_lt (obsDiam_le fun f hf ↦ by
      rw [hνC'_map j, Measure.map_map hf.continuous.measurable hto_meas]
      exact partialDiam_map_le_obsDiam
        ((RescaledSpace.lipschitzWith_one_iff.mp hf).weaken (by exact_mod_cast hti_le1))) (hobs j))
    (fun f hf j l ↦ by
      rw [hmed_map j f hf.continuous.measurable, hmed_map l f hf.continuous.measurable]
      let g : X → ℝ := fun x ↦ ti⁻¹ * f (RescaledSpace.toRescaled x)
      have hgm : Measurable g := measurable_const.mul (hf.continuous.measurable.comp hto_meas)
      have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
        have h1 := (RescaledSpace.lipschitzWith_one_iff.mp hf).dist_le_mul x y
        simp only [g, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hti_pos)]
        simp only [Function.comp_apply, Real.dist_eq] at h1
        exact (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hti_pos).le).trans_eq
          (inv_mul_cancel_left₀ hti_pos.ne' _)
      rw [show f ∘ RescaledSpace.toRescaled = fun x ↦ ti * g x by
          ext x; simp [g, mul_inv_cancel_left₀ hti_pos.ne'],
        lowerMedian_const_mul _ hti_pos hgm, lowerMedian_const_mul _ hti_pos hgm,
        edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hti_pos, edist_dist,
        ← ENNReal.ofReal_toReal hδε_fin, ← ENNReal.ofReal_add dist_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg_le : |lowerMedian (νC j) g - lowerMedian (νC l) g| ≤ (d_raw j l).toReal := by
        have h2 := ENNReal.toReal_mono (hd_raw_fin j l) (le_iSup₂_of_le g hg le_rfl)
        rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
      have hdiff := abs_le.mp (hd_close j l)
      have := mul_le_mul_of_nonneg_left hg_le hti_pos.le; linarith)
    (fun j l ↦ by
      by_cases h0 : ti * (d_raw j l).toReal ≤ δ_err.toReal / 2
      · refine ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken (by positivity), ?_⟩
        have hdiff := abs_le.mp (hd_close j l)
        rw [edist_dist, ← ENNReal.ofReal_toReal hδε_fin]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_add_self
      push Not at h0
      have hpos_d : 0 < (d_raw j l).toReal := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos hti_pos.le hle; linarith [half_pos hδε_real]
      have hlt_e : ENNReal.ofReal ((d_raw j l).toReal - δ_err.toReal / (2 * ti)) < d_raw j l := by
        have hgap : 0 < δ_err.toReal / (2 * ti) := div_pos hδε_real (by linarith)
        have hof := (ENNReal.ofReal_lt_ofReal_iff hpos_d).mpr
          (by linarith : (d_raw j l).toReal - δ_err.toReal / (2 * ti) < (d_raw j l).toReal)
        rwa [ENNReal.ofReal_toReal (hd_raw_fin j l)] at hof
      simp only [d_raw, lt_iSup_iff] at hlt_e; obtain ⟨g, hg, hgt⟩ := hlt_e
      let f : RescaledSpace ti hti_pos X → ℝ := fun x ↦ ti * g x.ofRescaled
      have hf : LipschitzWith 1 f := RescaledSpace.lipschitzWith_one_iff.mpr <|
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          simp only [f, Function.comp_apply, RescaledSpace.ofRescaled_toRescaled, Real.dist_eq,
            ← mul_sub, abs_mul, abs_of_pos hti_pos]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using hg.dist_le_mul x y) hti_pos.le
      refine ⟨f, hf, ?_⟩
      rw [hmed_map j f hf.continuous.measurable, hmed_map l f hf.continuous.measurable,
        show f ∘ RescaledSpace.toRescaled = fun x ↦ ti * g x from rfl,
        lowerMedian_const_mul _ hti_pos hg.continuous.measurable,
        lowerMedian_const_mul _ hti_pos hg.continuous.measurable, edist_dist, edist_dist,
        Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hti_pos, ← ENNReal.ofReal_toReal hδε_fin,
        ← ENNReal.ofReal_add (mul_nonneg hti_pos.le (abs_nonneg _)) ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgtR : (d_raw j l).toReal - δ_err.toReal / (2 * ti) ≤
          |lowerMedian (νC j) g - lowerMedian (νC l) g| := by
        rw [edist_dist, Real.dist_eq] at hgt
        exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hgt.le
      have := mul_le_mul_of_nonneg_left hgtR hti_pos.le
      have hcancel : ti * (δ_err.toReal / (2 * ti)) = δ_err.toReal / 2 := by
        field_simp [hti_pos.ne']
      have hdiff := abs_le.mp (hd_close j l); linarith)

private lemma exists_limit_weights_and_pseudometric {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {d_raw : ℕ → Fin m → Fin m → ℝ≥0∞} {w_raw : ℕ → Fin m → ℝ} {compl_rem : ℕ → ℝ≥0∞}
    (hd_self : ∀ i j, d_raw i j j = 0) (hd_comm : ∀ i j l, d_raw i j l = d_raw i l j)
    (hd_tri : ∀ i j l r, d_raw i j r ≤ d_raw i j l + d_raw i l r)
    (hd_fin : ∀ i j l, d_raw i j l ≠ ∞)
    (hd_lower : ∀ i j l, j ≠ l → ENNReal.ofReal (δ / 2) ≤ d_raw i j l)
    (hw_ge : ∃ c > 0, ∀ i j, c ≤ w_raw i j) (hw_le1 : ∀ i j, w_raw i j ≤ 1)
    (hw_sum_eq : ∀ i, ∑ j, w_raw i j = 1 - (compl_rem i).toReal)
    (hcompl_tend : Tendsto compl_rem atTop (𝓝 0)) :
    let hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    let M : ℕ → ℝ := fun i ↦ Finset.univ.sup' hne fun p ↦ (d_raw i p.1 p.2).toReal
    let t₀ : ℕ → ℝ := fun i ↦ min 1 (M i)⁻¹
    ∃ (ψ : ℕ → ℕ) (d₀ : Fin m → Fin m → ℝ) (w_lim : Fin m → ℝ),
      StrictMono ψ ∧ (∀ i, t₀ i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ j, d₀ j j = 0) ∧ (∀ j l, d₀ j l = d₀ l j) ∧ (∀ j l r, d₀ j r ≤ d₀ j l + d₀ l r) ∧
      (∃ j l, 0 < d₀ j l) ∧ (∀ j, 0 < w_lim j) ∧ (∑ j, w_lim j = 1) ∧
      (∀ j l, Tendsto (fun i ↦ t₀ (ψ i) * (d_raw (ψ i) j l).toReal) atTop (𝓝 (d₀ j l))) ∧
      (∀ j, Tendsto (fun i ↦ w_raw (ψ i) j) atTop (𝓝 (w_lim j))) := by
  intro hne M t₀; have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hM_ge : ∀ i, δ / 2 ≤ M i := fun i ↦ by
    let p₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hge : δ / 2 ≤ (d_raw i p₀.1 p₀.2).toReal := by
      have h1 := ENNReal.toReal_mono (hd_fin i p₀.1 p₀.2)
        (hd_lower i p₀.1 p₀.2 (by simp [p₀, Fin.ext_iff]))
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    exact hge.trans (Finset.le_sup' (f := fun p : Fin m × Fin m ↦ (d_raw i p.1 p.2).toReal)
      (Finset.mem_univ p₀))
  have hM_pos : ∀ i, 0 < M i := fun i ↦ lt_of_lt_of_le (by linarith) (hM_ge i)
  have ht₀ : ∀ i, t₀ i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦
    ⟨lt_min zero_lt_one (inv_pos.mpr (hM_pos i)), min_le_left _ _⟩
  let d_sc : ℕ → Fin m × Fin m → ℝ := fun i p ↦ t₀ i * (d_raw i p.1 p.2).toReal
  obtain ⟨c_w, hc_w, hw_c⟩ := hw_ge
  have hmem_K : ∀ i, (d_sc i, w_raw i) ∈
      (Set.univ.pi fun _ : Fin m × Fin m ↦ Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1) := fun i ↦
    ⟨fun p _ ↦ ⟨mul_nonneg (ht₀ i).1.le ENNReal.toReal_nonneg,
      (mul_le_mul (min_le_right _ _)
        (Finset.le_sup' (f := fun p : Fin m × Fin m ↦ (d_raw i p.1 p.2).toReal) (Finset.mem_univ p))
        ENNReal.toReal_nonneg (inv_pos.mpr (hM_pos i)).le).trans_eq
          (inv_mul_cancel₀ (hM_pos i).ne')⟩,
      fun j _ ↦ ⟨hc_w.le.trans (hw_c i j), hw_le1 i j⟩⟩
  have hK_cpct : IsCompact ((Set.univ.pi fun _ : Fin m × Fin m ↦ Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨⟨d_lim_p, w_lim⟩, _, ψ, hψ, hlim⟩ := hK_cpct.tendsto_subseq hmem_K
  let d₀ : Fin m → Fin m → ℝ := fun j l ↦ d_lim_p (j, l)
  have hd_lim : ∀ j l, Tendsto (fun i ↦ t₀ (ψ i) * (d_raw (ψ i) j l).toReal) atTop (𝓝 (d₀ j l)) :=
    fun j l ↦ (continuous_apply (j, l)).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hlim)
  have hw_lim_t : ∀ j, Tendsto (fun i ↦ w_raw (ψ i) j) atTop (𝓝 (w_lim j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim)
  refine ⟨ψ, d₀, w_lim, hψ, ht₀, ?_, ?_, ?_, ?_, ?_, ?_, hd_lim, hw_lim_t⟩
  · intro j
    have h0 : (fun i ↦ t₀ (ψ i) * (d_raw (ψ i) j j).toReal) = fun _ ↦ (0 : ℝ) := by
      funext i; simp [hd_self]
    exact tendsto_nhds_unique (hd_lim j j) (h0.symm ▸ tendsto_const_nhds)
  · intro j l
    have heq : (fun i ↦ t₀ (ψ i) * (d_raw (ψ i) j l).toReal) =
        fun i ↦ t₀ (ψ i) * (d_raw (ψ i) l j).toReal := by funext i; rw [hd_comm]
    exact tendsto_nhds_unique (hd_lim j l) (heq.symm ▸ hd_lim l j)
  · refine fun j l r ↦ le_of_tendsto_of_tendsto (hd_lim j r) ((hd_lim j l).add (hd_lim l r))
      (Eventually.of_forall fun i ↦ ?_)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd_fin _ j l, hd_fin _ l r⟩)
      (hd_tri (ψ i) j l r)
    rw [ENNReal.toReal_add (hd_fin _ j l) (hd_fin _ l r)] at h1; nlinarith [(ht₀ (ψ i)).1]
  · have hsup_ge : ∀ i, min 1 (δ / 2) ≤ ∑ p : Fin m × Fin m, d_sc (ψ i) p := fun i ↦ by
      obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m × Fin m)))
        hne fun p ↦ (d_raw (ψ i) p.1 p.2).toReal
      have hEq : d_sc (ψ i) p = min (M (ψ i)) 1 := by
        simp only [d_sc, ← hp, t₀]
        rcases le_total 1 (M (ψ i))⁻¹ with h1 | h1
        · rw [min_eq_left h1, one_mul, min_eq_left ((one_le_inv₀ (hM_pos _)).mp h1)]
        · rw [min_eq_right h1, inv_mul_cancel₀ (hM_pos _).ne',
            min_eq_right ((inv_le_one₀ (hM_pos _)).mp h1)]
      exact ((min_le_min le_rfl (hM_ge _)).trans_eq (min_comm _ _)).trans <|
        hEq ▸ Finset.single_le_sum (f := fun q ↦ d_sc (ψ i) q)
          (fun _ _ ↦ mul_nonneg (ht₀ _).1.le ENNReal.toReal_nonneg) (Finset.mem_univ p)
    have hsum_ge : min 1 (δ / 2) ≤ ∑ p : Fin m × Fin m, d₀ p.1 p.2 :=
      ge_of_tendsto (tendsto_finset_sum_real Finset.univ fun p _ ↦ hd_lim p.1 p.2)
        (Eventually.of_forall hsup_ge)
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun (p : Fin m × Fin m) (_ : p ∈ Finset.univ) ↦ hall p.1 p.2,
      lt_min zero_lt_one (half_pos hδ)]
  · exact fun j ↦ hc_w.trans_le (ge_of_tendsto (hw_lim_t j) (Eventually.of_forall fun i ↦ hw_c _ j))
  · have hcompl_r : Tendsto (fun i ↦ (compl_rem (ψ i)).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp
          (hcompl_tend.comp hψ.tendsto_atTop)
    have h1 := tendsto_finset_sum_real (Finset.univ : Finset (Fin m)) fun j _ ↦ hw_lim_t j
    have h2 : (fun i ↦ ∑ j, w_raw (ψ i) j) = fun i ↦ 1 - (compl_rem (ψ i)).toReal :=
      funext fun i ↦ hw_sum_eq (ψ i)
    exact tendsto_nhds_unique h1 (h2 ▸ by simpa using tendsto_const_nhds.sub hcompl_r)

/-- **Funano–Shioya $k$-Lévy dichotomy**: every $k$-Lévy family of probability standard Borel metric
measure spaces $(X_n, d_n, \mu_n)$ either is a Lévy family, or admits a strictly increasing
subsequence $\varphi$, rescaling factors $t_i \in (0, 1]$, a finite metric space $Y$ with
$2 \le |Y| \le k$, and a full-support Borel probability measure $\nu$ on $Y$ such that the rescaled
spaces $(X_{\varphi(i)}, t_i d_{\varphi(i)}, \mu_{\varphi(i)})$ concentrate to $(Y, d_Y, \nu)$ in
observable distance. -/
theorem isLevyFamily_or_exists_scale_tendsto_obsEDist_finite {k : ℕ}
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hK : IsKLevyFamily k μ) :
    IsLevyFamily μ ∨
      ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1)
        (Y : Type) (_ : Fintype Y) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
        (ν : Measure Y) (_ : IsProbabilityMeasure ν),
        StrictMono φ ∧ 2 ≤ Fintype.card Y ∧ Fintype.card Y ≤ k ∧ ν.support = Set.univ ∧
        Tendsto (fun i ↦ obsEDist
          ((μ (φ i)).map (RescaledSpace.toRescaled (c := t i) (hc := (ht i).1))) ν)
          atTop (𝓝 0) := by
  by_cases hL : IsLevyFamily μ
  · exact Or.inl hL
  right
  obtain ⟨m, φ₀, κ₀, δ, hm_ge, hm_le, hφ₀, hκ₀, hδ, hKm, hA_ex⟩ :=
    exists_maximal_separated_subseq hK hL
  choose A hAm hAμ hAsep using hA_ex
  let C : ∀ i, Fin m → Set (X (φ₀ i)) := fun i j ↦ Metric.thickening (δ / 4) (A i j)
  obtain ⟨hC_sep, hC_compl, hC_levy⟩ :=
    thickening_partition_properties hκ₀ hδ hKm A hAm hAμ hAsep
  have hC_meas : ∀ i j, MeasurableSet (C i j) := fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have hC_ge : ∀ i j, κ₀ ≤ μ (φ₀ i) (C i j) := fun i j ↦
    (hAμ i j).trans (measure_mono (Metric.self_subset_thickening (by linarith) _))
  have hC_pos : ∀ i j, 0 < μ (φ₀ i) (C i j) := fun i j ↦ hκ₀.trans_le (hC_ge i j)
  have hC_disj : ∀ i, Pairwise fun j l ↦ Disjoint (C i j) (C i l) := fun i j l hjl ↦
    disjoint_left.mpr fun x hxj hxl ↦ by
      have h1 := (hC_sep i j l hjl).trans (setInfEdist_le_edist hxj hxl)
      rw [edist_self] at h1; exact (ENNReal.ofReal_pos.mpr (by linarith)).not_ge h1
  let νC : ∀ i, Fin m → Measure (X (φ₀ i)) := fun i j ↦
    (μ (φ₀ i) (C i j))⁻¹ • (μ (φ₀ i)).restrict (C i j)
  have hνC_prob : ∀ i j, IsProbabilityMeasure (νC i j) := fun i j ↦
    isProbabilityMeasure_cond (hC_pos i j)
  let d_raw : ℕ → Fin m → Fin m → ℝ≥0∞ := fun i j l ↦
    ⨆ (f : X (φ₀ i) → ℝ) (_ : LipschitzWith 1 f),
      edist (lowerMedian (νC i j) f) (lowerMedian (νC i l) f)
  let w_raw : ℕ → Fin m → ℝ := fun i j ↦ (μ (φ₀ i) (C i j)).toReal
  have hκ₀_fin : κ₀ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _) (hC_ge 0 ⟨0, by omega⟩)
  obtain ⟨ψ, d₀, w_lim, hψ, ht₀, hd₀_self, hd₀_comm, hd₀_tri, ⟨j₀, l₀, hj₀l₀⟩, hw_pos, hw_sum_r,
      hd_lim, hw_lim_t⟩ :=
    exists_limit_weights_and_pseudometric hm_ge hδ (d_raw := d_raw) (w_raw := w_raw)
      (compl_rem := fun i ↦ μ (φ₀ i) (⋃ j, C i j)ᶜ)
      (fun _ _ ↦ by simp [d_raw])
      (fun _ _ _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ edist_comm _ _)
      (fun i j l r ↦ iSup₂_le fun f hf ↦ (edist_triangle _ (lowerMedian (νC i l) f) _).trans
        (add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)))
      (fun i j l ↦ iSup_edist_lowerMedian_ne_top (νC i j) (νC i l))
      (fun i j l hjl ↦ le_iSup_of_le (fun x ↦ Metric.infDist x (C i j)) <|
        le_iSup_of_le (Metric.lipschitz_infDist_pt (C i j)) <|
          lowerMedian_infDist_ge_of_sep (half_pos hδ) (hC_meas i j) (hC_pos i j) (hC_pos i l)
            (hC_sep i j l hjl))
      ⟨κ₀.toReal, ENNReal.toReal_pos hκ₀.ne' hκ₀_fin, fun i j ↦
        ENNReal.toReal_mono (measure_ne_top _ _) (hC_ge i j)⟩
      (fun i j ↦ by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ (φ₀ i))))
      (fun i ↦ by
        have h1 : (∑ j, μ (φ₀ i) (C i j)) + μ (φ₀ i) (⋃ j, C i j)ᶜ = 1 := by
          rw [show ∑ j : Fin m, μ (φ₀ i) (C i j) = μ (φ₀ i) (⋃ j, C i j) by
            rw [measure_iUnion (hC_disj i) (hC_meas i), tsum_fintype],
            measure_add_measure_compl (MeasurableSet.iUnion (hC_meas i)), measure_univ]
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
          (measure_ne_top _ _), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
          ENNReal.toReal_one] at h2; linarith)
      hC_compl
  let M : ℕ → ℝ := fun i ↦
    (Finset.univ : Finset (Fin m × Fin m)).sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      fun p ↦ (d_raw i p.1 p.2).toReal
  let t₀ : ℕ → ℝ := fun i ↦ min 1 (M i)⁻¹
  let Y := SeparationQuotient (FinPseudo m d₀ hd₀_self hd₀_comm hd₀_tri)
  let q : Fin m → Y := fun j ↦ SeparationQuotient.mk ⟨j⟩
  have hq_surj : Function.Surjective q := fun y ↦
    let ⟨⟨j⟩, hj⟩ := SeparationQuotient.surjective_mk y; ⟨j, hj⟩
  classical
  let _ : Fintype Y := Fintype.ofSurjective q hq_surj
  let _ : MeasurableSpace Y := borel Y; let _ : BorelSpace Y := ⟨rfl⟩
  let w : Fin m → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (w_lim j)
  have hw_sum : ∑ j, w j = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hw_pos j).le, hw_sum_r, ENNReal.ofReal_one]
  let ν : Measure Y := ∑ j : Fin m, w j • Measure.dirac (q j)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, hw_sum]⟩
  have hY_ge : 2 ≤ Fintype.card Y := Fintype.one_lt_card_iff.mpr ⟨q j₀, q l₀, fun heq ↦ by
    have h0 : dist (q j₀) (q l₀) = 0 := by rw [heq, dist_self]
    change d₀ j₀ l₀ = 0 at h0; linarith⟩
  have hν_supp : ν.support = Set.univ := by
    ext y; simp only [Measure.mem_support_iff_forall, mem_univ, iff_true]
    intro U hU; obtain ⟨j, rfl⟩ := hq_surj y
    refine (ENNReal.ofReal_pos.mpr (hw_pos j)).trans_le ?_
    rw [show ν U = ∑ l : Fin m, w l * Measure.dirac (q l) U by simp [ν]]
    have hle := Finset.single_le_sum (f := fun l ↦ w l * Measure.dirac (q l) U) (fun _ _ ↦ bot_le)
      (Finset.mem_univ j)
    simpa [Measure.dirac_apply' _ MeasurableSet.of_discrete, mem_of_mem_nhds hU] using hle
  refine ⟨φ₀ ∘ ψ, t₀ ∘ ψ, fun i ↦ ht₀ (ψ i), Y, inferInstance, inferInstance, inferInstance,
    inferInstance, ν, hν_prob, hφ₀.comp hψ, hY_ge,
    (Fintype.card_le_of_surjective q hq_surj).trans (by simpa using hm_le), hν_supp, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  set δ_err : ℝ≥0∞ := min (ε / 4) 1
  have hδε_pos : 0 < δ_err := lt_min (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top) zero_lt_one
  have hδε_fin : δ_err ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδε_real : 0 < δ_err.toReal := ENNReal.toReal_pos hδε_pos.ne' hδε_fin
  have hm3_ne0 : (m : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast (by omega : m ≠ 0))
  have hm3_fin : (m : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  set κ : ℝ≥0∞ := min (4 : ℝ≥0∞)⁻¹ (δ_err / (m : ℝ≥0∞) ^ 3)
  have hκ_pos : 0 < κ := lt_min (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top)
    (ENNReal.div_pos hδε_pos.ne' hm3_fin)
  have hκ_half : κ < (2 : ℝ≥0∞)⁻¹ :=
    (min_le_left _ _).trans_lt (ENNReal.inv_lt_inv.mpr (by norm_num))
  have hev_compl : ∀ᶠ i in atTop, μ (φ₀ (ψ i)) (⋃ j, C (ψ i) j)ᶜ ≤ δ_err :=
    eventually_atTop.mpr
      (ENNReal.tendsto_atTop_zero.mp (hC_compl.comp hψ.tendsto_atTop) δ_err hδε_pos)
  have hev_w : ∀ᶠ i in atTop,
      ∑ j : Fin m, max (μ (φ₀ (ψ i)) (C (ψ i) j) - w j)
        (w j - μ (φ₀ (ψ i)) (C (ψ i) j)) ≤ δ_err := by
    have hper : ∀ j : Fin m, ∀ᶠ i in atTop, |w_raw (ψ i) j - w_lim j| ≤ δ_err.toReal / (m : ℝ) :=
      fun j ↦ (eventually_atTop.mpr <|
        Metric.tendsto_atTop.mp (hw_lim_t j) (δ_err.toReal / (m : ℝ))
          (div_pos hδε_real (by positivity))).mono fun _ hi ↦ by simpa [Real.dist_eq] using hi.le
    filter_upwards [Filter.eventually_all.mpr hper] with i hi
    calc ∑ j : Fin m, max (μ (φ₀ (ψ i)) (C (ψ i) j) - w j) (w j - μ (φ₀ (ψ i)) (C (ψ i) j))
        ≤ ∑ _j : Fin m, ENNReal.ofReal (δ_err.toReal / (m : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ max_le
            (by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
                  ← ENNReal.ofReal_sub _ (hw_pos j).le]
                exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hi j)))
            (by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
                  ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
                have := hi j; rw [← abs_neg, neg_sub] at this
                exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans this))
      _ = ENNReal.ofReal ((m : ℝ) * (δ_err.toReal / (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ = δ_err := by
          rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0), ENNReal.ofReal_toReal hδε_fin]
  have hev_obs : ∀ᶠ i in atTop, ∀ j : Fin m, obsDiam (νC (ψ i) j) κ < δ_err :=
    Filter.eventually_all.mpr fun j ↦
      (eventually_atTop.mpr <|
        ENNReal.tendsto_atTop_zero.mp ((hC_levy j κ hκ_pos).comp hψ.tendsto_atTop) (δ_err / 2)
          (ENNReal.div_pos hδε_pos.ne' ENNReal.ofNat_ne_top)).mono fun _ hi ↦
        hi.trans_lt (ENNReal.half_lt_self hδε_pos.ne' hδε_fin)
  have hev_d : ∀ᶠ i in atTop, ∀ j l : Fin m,
      |t₀ (ψ i) * (d_raw (ψ i) j l).toReal - dist (q j) (q l)| ≤ δ_err.toReal / 2 :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun l ↦
      (eventually_atTop.mpr <|
        Metric.tendsto_atTop.mp (hd_lim j l) (δ_err.toReal / 2) (half_pos hδε_real)).mono
        fun _ hi ↦ by
          change |t₀ (ψ _) * (d_raw (ψ _) j l).toReal - d₀ j l| ≤ _
          rw [← Real.dist_eq]; exact hi.le
  rw [← eventually_atTop]
  filter_upwards [hev_compl, hev_w, hev_obs, hev_d] with i hcompl_i hw_i hobs_i hd_i
  have h3δε : 3 * δ_err ≤ ε :=
    (mul_le_mul_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) _).trans <|
      (mul_le_mul_right (min_le_left _ _) _).trans_eq
        (ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top)
  refine (obsEDist_rescaled_le_of_limit (μ (φ₀ (ψ i))) (by omega) (ht₀ (ψ i)).1 (ht₀ (ψ i)).2
    (C (ψ i)) (hC_meas (ψ i)) (hC_disj (ψ i)) (hC_pos (ψ i)) q w hw_sum hδε_pos hδε_fin hκ_half
    hcompl_i hw_i hobs_i hd_i).trans (max_le ((by ring : 2 * δ_err + δ_err = 3 * δ_err) ▸ h3δε) ?_)
  have hm3κ : (m : ℝ≥0∞) ^ 3 * κ ≤ δ_err :=
    (mul_le_mul_right (min_le_right _ _) _).trans_eq (ENNReal.mul_div_cancel hm3_ne0 hm3_fin)
  exact ((add_le_add (add_le_add le_rfl hm3κ) le_rfl).trans_eq (by ring)).trans h3δε

end KLevyDichotomy

end MeasureTheory
