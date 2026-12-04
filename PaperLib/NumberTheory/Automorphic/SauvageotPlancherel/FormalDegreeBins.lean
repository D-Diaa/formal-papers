module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Maps.Proper.Basic
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.KloostermanSpectralMoments
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.LeviStratumPlancherel
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Irrational

/-!
# Formal-Degree-Binned Spherical Hecke Trace Plancherel Asymptotics

Formal-degree-binned spherical Hecke trace Plancherel asymptotics for compactly supported spherical
test functions on anisotropic quotients, with explicit single-level quantitative error control in
terms of non-central elliptic orbital-integral truncations and Plancherel measure mass per
formal-degree bin (Sauvageot 1997, §7; Shin–Templier 2016, §§4–9; Finis–Lapid–Müller 2015),
built atop `PlancherelDensity`, `LeviStratumPlancherel`, and `KloostermanSpectralMoments` under
standard Lean axioms.

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Section 7, doi:10.1023/A:1000216412619.
* S. W. Shin and N. Templier, *Sato–Tate theorem for families and low-lying zeros of automorphic
  $L$-functions*, Inventiones Mathematicae 203 (2016), no. 1, 1–177, Sections 4–9,
  doi:10.1007/s00222-015-0583-y.
* T. Finis, E. Lapid, and W. Müller, *Limit multiplicities for principal congruence subgroups of
  $\mathrm{GL}(n)$ and $\mathrm{SL}(n)$*, Journal of the Institute of Mathematics of Jussieu 14
  (2015), no. 3, 589–638, doi:10.1017/S1474748014000103.

## Tags

Plancherel measure, formal degree, spherical Hecke algebra, anisotropic quotient, orbital integral,
Sauvageot density, Sato-Tate equidistribution, limit multiplicity
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Compactly Supported Spherical Test Functions and Formal-Degree Bins -/

section SphericalTestFunctionsAndBins

/-- `K`-bi-invariance (`f (k₁ * g * k₂) = f g`) of a function `f : G → R`. -/
@[expose]
def IsSphericalFun {G R : Type*} [Group G] (K : Subgroup G) (f : G → R) : Prop :=
  ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g

/-- The `ℝ`-submodule `C_c(K \ G / K, ℝ) ⊆ C_c(G, ℝ)` of compactly supported continuous
`K`-spherical test functions on a topological group `G`. -/
@[expose]
def sphericalCompactlySupportedSubmodule (G : Type*) [Group G] [TopologicalSpace G]
    (K : Subgroup G) : Submodule ℝ (CompactlySupportedContinuousMap G ℝ) where
  carrier := {φ | IsSphericalFun K φ}
  add_mem' hφ hψ k₁ hk₁ k₂ hk₂ g :=
    congrArg₂ (· + ·) (hφ k₁ hk₁ k₂ hk₂ g) (hψ k₁ hk₁ k₂ hk₂ g)
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c _ hφ k₁ hk₁ k₂ hk₂ g := congrArg (c * ·) (hφ k₁ hk₁ k₂ hk₂ g)

/-- Membership characterization for `sphericalCompactlySupportedSubmodule G K`. -/
@[simp]
theorem mem_sphericalCompactlySupportedSubmodule_iff {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} {φ : CompactlySupportedContinuousMap G ℝ} :
    φ ∈ sphericalCompactlySupportedSubmodule G K ↔ IsSphericalFun K φ := Iff.rfl

variable {Θ : Type*}

/-- Half-open **formal-degree bin** `deg ⁻¹' [a, b) = {θ ∈ Θ | a ≤ deg θ < b}`. -/
@[expose]
def formalDegreeBin (deg : Θ → ℝ) (a b : ℝ) : Set Θ := deg ⁻¹' Set.Ico a b

/-- **Windowed formal-degree bin** `Ω ∩ formalDegreeBin deg a b`. -/
@[expose]
def formalDegreeWindowBin (Ω : Set Θ) (deg : Θ → ℝ) (a b : ℝ) : Set Θ :=
  Ω ∩ formalDegreeBin deg a b

/-- Real **Plancherel measure mass** `μ.real (formalDegreeBin deg a b)`. -/
@[expose]
noncomputable def formalDegreeBinPlancherelMass [MeasurableSpace Θ]
    (μ : Measure Θ) (deg : Θ → ℝ) (a b : ℝ) : ℝ := μ.real (formalDegreeBin deg a b)

/-- Real **Plancherel measure mass** `μ.real (formalDegreeWindowBin Ω deg a b)`. -/
@[expose]
noncomputable def formalDegreeWindowBinPlancherelMass [MeasurableSpace Θ]
    (μ : Measure Θ) (Ω : Set Θ) (deg : Θ → ℝ) (a b : ℝ) : ℝ :=
  μ.real (formalDegreeWindowBin Ω deg a b)

/-- Pointwise membership characterization for `formalDegreeBin deg a b`. -/
@[simp]
theorem mem_formalDegreeBin_iff {deg : Θ → ℝ} {a b : ℝ} {θ : Θ} :
    θ ∈ formalDegreeBin deg a b ↔ a ≤ deg θ ∧ deg θ < b := Iff.rfl

/-- A formal-degree bin `[a, b)` is empty whenever `b ≤ a`. -/
theorem formalDegreeBin_eq_empty_of_le (deg : Θ → ℝ) {a b : ℝ} (hba : b ≤ a) :
    formalDegreeBin deg a b = ∅ := by simp [formalDegreeBin, Set.Ico_eq_empty_of_le hba]

/-- Two formal-degree bins `[a₁, b₁)` and `[a₂, b₂)` are disjoint whenever `b₁ ≤ a₂`. -/
theorem formalDegreeBin_disjoint_of_le (deg : Θ → ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (formalDegreeBin deg a₁ b₁) (formalDegreeBin deg a₂ b₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge (h.trans h₂.1) h₁.2

/-- Exact union identity `B(a, c) ∪ B(c, b) = B(a, b)` for `a ≤ c ≤ b`. -/
theorem formalDegreeBin_union_eq (deg : Θ → ℝ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    formalDegreeBin deg a c ∪ formalDegreeBin deg c b = formalDegreeBin deg a b := by
  rw [formalDegreeBin, formalDegreeBin, formalDegreeBin, ← Set.preimage_union,
    Set.Ico_union_Ico_eq_Ico hac hcb]

/-- Borel measurability of `formalDegreeBin deg a b` for measurable `deg`. -/
@[measurability]
theorem measurableSet_formalDegreeBin [MeasurableSpace Θ] {deg : Θ → ℝ}
    (hdeg : Measurable deg) (a b : ℝ) :
    MeasurableSet (formalDegreeBin deg a b) := measurableSet_Ico.preimage hdeg

/-- Measurability of `formalDegreeWindowBin Ω deg a b`. -/
@[measurability]
theorem measurableSet_formalDegreeWindowBin [MeasurableSpace Θ] {Ω : Set Θ}
    (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg) (a b : ℝ) :
    MeasurableSet (formalDegreeWindowBin Ω deg a b) :=
  hΩ.inter (measurableSet_formalDegreeBin hdeg a b)

/-- **Topological Frontier Inclusion**: for continuous `deg : Θ → ℝ`,
`frontier (formalDegreeBin deg a b) ⊆ deg ⁻¹' {a} ∪ deg ⁻¹' {b}`. -/
theorem frontier_formalDegreeBin_subset [TopologicalSpace Θ] {deg : Θ → ℝ}
    (hdeg : Continuous deg) (a b : ℝ) :
    frontier (formalDegreeBin deg a b) ⊆ deg ⁻¹' {a} ∪ deg ⁻¹' {b} := by
  intro θ hθ
  have hfr : deg θ ∈ frontier (Set.Ico a b) :=
    ⟨hdeg.closure_preimage_subset _ hθ.1, fun hint ↦ hθ.2 (interior_maximal
      (Set.preimage_mono interior_subset) (isOpen_interior.preimage hdeg) hint)⟩
  by_cases hab : a < b
  · rw [frontier_Ico hab] at hfr; exact hfr.elim Or.inl Or.inr
  · rw [Set.Ico_eq_empty_of_le (le_of_not_gt hab), frontier_empty] at hfr; exact hfr.elim

/-- **Continuity-Set Criterion for Formal-Degree Bins**: null endpoint preimages
`μ (deg ⁻¹' {a}) = 0` and `μ (deg ⁻¹' {b}) = 0` imply `IsContinuitySet μ`. -/
theorem isContinuitySet_formalDegreeBin_of_no_endpoint_atoms [TopologicalSpace Θ]
    [MeasurableSpace Θ] {μ : Measure Θ} {deg : Θ → ℝ} (hdeg : Continuous deg) {a b : ℝ}
    (ha : μ (deg ⁻¹' {a}) = 0) (hb : μ (deg ⁻¹' {b}) = 0) :
    IsContinuitySet μ (formalDegreeBin deg a b) := isContinuitySet_iff.mpr
  (measure_mono_null (frontier_formalDegreeBin_subset hdeg a b) (measure_union_null ha hb))

/-- **Continuity-Set Criterion for Windowed Formal-Degree Bins**. -/
theorem isContinuitySet_formalDegreeWindowBin [TopologicalSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Θ} {Ω : Set Θ} {deg : Θ → ℝ} (hdeg : Continuous deg) (hΩ : IsContinuitySet μ Ω)
    {a b : ℝ} (ha : μ (deg ⁻¹' {a}) = 0) (hb : μ (deg ⁻¹' {b}) = 0) :
    IsContinuitySet μ (formalDegreeWindowBin Ω deg a b) :=
  hΩ.inter (isContinuitySet_formalDegreeBin_of_no_endpoint_atoms hdeg ha hb)

/-- Relative compactness of `formalDegreeBin deg a b` from compactness of `deg ⁻¹' [a, b]`. -/
theorem isCompact_closure_formalDegreeBin_of_isCompact_preimage [TopologicalSpace Θ]
    {deg : Θ → ℝ} (hdeg : Continuous deg) {a b : ℝ} (hcomp : IsCompact (deg ⁻¹' Set.Icc a b)) :
    IsCompact (closure (formalDegreeBin deg a b)) := hcomp.of_isClosed_subset isClosed_closure
  (closure_minimal (Set.preimage_mono Set.Ico_subset_Icc_self) (isClosed_Icc.preimage hdeg))

/-- Relative compactness of every formal-degree bin under a proper map `deg`. -/
theorem isCompact_closure_formalDegreeBin_of_isProperMap [TopologicalSpace Θ]
    {deg : Θ → ℝ} (hdeg : IsProperMap deg) (a b : ℝ) :
    IsCompact (closure (formalDegreeBin deg a b)) :=
  isCompact_closure_formalDegreeBin_of_isCompact_preimage hdeg.continuous
    (hdeg.isCompact_preimage isCompact_Icc)

/-- Relative compactness of a windowed formal-degree bin inside a relatively compact window. -/
theorem isCompact_closure_formalDegreeWindowBin [TopologicalSpace Θ] {Ω : Set Θ}
    (hΩ : IsCompact (closure Ω)) (deg : Θ → ℝ) (a b : ℝ) :
    IsCompact (closure (formalDegreeWindowBin Ω deg a b)) :=
  hΩ.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left)

end SphericalTestFunctionsAndBins

/-! ### 2. Monotone Formal-Degree Grids, Discrete Packets, and Weight Bracketing -/

section GridPartitionsAndWeightBracketing

variable {Θ : Type*}

/-- The `k`-th half-open bin `deg ⁻¹' [grid k, grid (k + 1))` of `grid : Fin (m + 1) → ℝ`. -/
@[expose]
def formalDegreeGridBin (deg : Θ → ℝ) {m : ℕ} (grid : Fin (m + 1) → ℝ) (k : Fin m) : Set Θ :=
  formalDegreeBin deg (grid k.castSucc) (grid k.succ)

/-- Pairwise disjointness of formal-degree grid bins for any monotone threshold grid. -/
theorem pairwise_disjoint_formalDegreeGridBin (deg : Θ → ℝ) {m : ℕ}
    {grid : Fin (m + 1) → ℝ} (hgrid : Monotone grid) :
    Pairwise (fun j k : Fin m ↦ Disjoint (formalDegreeGridBin deg grid j)
      (formalDegreeGridBin deg grid k)) := fun j k hjk ↦ by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact formalDegreeBin_disjoint_of_le deg (hgrid (Fin.succ_le_castSucc_iff.mpr hlt))
  · exact (formalDegreeBin_disjoint_of_le deg (hgrid (Fin.succ_le_castSucc_iff.mpr hgt))).symm

/-- Exact union identity covering `formalDegreeBin deg (grid 0) (grid (Fin.last m))`. -/
theorem iUnion_formalDegreeGridBin (deg : Θ → ℝ) :
    ∀ {m : ℕ} {grid : Fin (m + 1) → ℝ}, Monotone grid →
      (⋃ k : Fin m, formalDegreeGridBin deg grid k) =
        formalDegreeBin deg (grid 0) (grid (Fin.last m))
  | 0, grid, _ => by
    simp only [Set.iUnion_of_empty, Fin.last_zero,
      formalDegreeBin_eq_empty_of_le deg (le_refl (grid 0))]
  | m + 1, grid, hgrid => by
    let grid' : Fin (m + 1) → ℝ := fun i ↦ grid i.castSucc
    have ih := iUnion_formalDegreeGridBin deg (grid := grid')
      (fun i j hij ↦ hgrid (Fin.castSucc_le_castSucc_iff.mpr hij))
    ext θ; simp only [Set.mem_iUnion]
    have hsplit : (∃ k : Fin (m + 1), θ ∈ formalDegreeGridBin deg grid k) ↔
        (∃ k : Fin m, θ ∈ formalDegreeGridBin deg grid' k) ∨
        θ ∈ formalDegreeGridBin deg grid (Fin.last m) :=
      ⟨fun ⟨k, hk⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) k hk,
       fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun hl ↦ ⟨Fin.last m, hl⟩)⟩
    rw [hsplit, ← Set.mem_iUnion, ih, ← Set.mem_union]
    change θ ∈ formalDegreeBin deg (grid 0) (grid' (Fin.last m)) ∪
        formalDegreeBin deg (grid' (Fin.last m)) (grid (Fin.last (m + 1))) ↔ _
    rw [formalDegreeBin_union_eq deg (hgrid (Fin.zero_le _)) (hgrid (Fin.le_last _))]

/-- **Exact Plancherel Mass Additivity Across a Monotone Formal-Degree Grid**. -/
theorem formalDegreeBinPlancherelMass_grid_eq_sum [MeasurableSpace Θ]
    (μ : Measure Θ) {deg : Θ → ℝ} (hdeg : Measurable deg) {m : ℕ}
    {grid : Fin (m + 1) → ℝ} (hgrid : Monotone grid)
    (hfin : μ (formalDegreeBin deg (grid 0) (grid (Fin.last m))) ≠ ⊤) :
    formalDegreeBinPlancherelMass μ deg (grid 0) (grid (Fin.last m)) =
      ∑ k : Fin m, formalDegreeBinPlancherelMass μ deg (grid k.castSucc) (grid k.succ) := by
  have hunion : formalDegreeBin deg (grid 0) (grid (Fin.last m)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), formalDegreeGridBin deg grid k := by
    rw [← iUnion_formalDegreeGridBin deg hgrid]; simp only [Finset.mem_univ, Set.iUnion_true]
  rw [formalDegreeBinPlancherelMass, hunion, measureReal_biUnion_finset
    (fun _ _ _ _ hjk ↦ pairwise_disjoint_formalDegreeGridBin deg hgrid hjk)
    (fun _ _ ↦ measurableSet_formalDegreeBin hdeg _ _)
    (fun k _ ↦ ne_top_of_le_ne_top hfin (measure_mono (hunion ▸
      Set.subset_biUnion_of_mem (u := formalDegreeGridBin deg grid) (Finset.mem_univ k))))]; rfl

/-- **Exact Binned Trace Additivity Across a Monotone Formal-Degree Grid**. -/
theorem setIntegral_formalDegreeBin_grid_eq_sum [MeasurableSpace Θ]
    (ν : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {m : ℕ} {grid : Fin (m + 1) → ℝ} (hgrid : Monotone grid) {w : Θ → ℝ}
    (hint : IntegrableOn w (formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m))) ν) :
    (∫ θ in formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m)), w θ ∂ν) =
      ∑ k : Fin m, ∫ θ in formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ), w θ ∂ν := by
  let t : Fin m → Set Θ := fun k ↦ Ω ∩ formalDegreeGridBin deg grid k
  have hunion : formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), t k := by
    rw [formalDegreeWindowBin, ← iUnion_formalDegreeGridBin deg hgrid, Set.inter_iUnion]
    simp only [Finset.mem_univ, Set.iUnion_true, t]
  rw [hunion, integral_biUnion_finset (s := t) Finset.univ
    (fun _ _ ↦ hΩ.inter (measurableSet_formalDegreeBin hdeg _ _))
    (fun _ _ _ _ hjk ↦ (pairwise_disjoint_formalDegreeGridBin deg hgrid hjk).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun k _ ↦ hint.mono_set (hunion ▸ Set.subset_biUnion_of_mem (u := t) (Finset.mem_univ k)))]
  rfl

private lemma discretePacketMeasure_restrict_formalDegreeBin [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) (a b : ℝ) :
    (discretePacketMeasure F mult formalDeg).restrict
        (formalDegreeBin (fun π ↦ (formalDeg π : ℝ)) a b) =
      (discretePacketMeasure F mult formalDeg).restrict
        ((F : Set Θ) ∩ formalDegreeBin (fun π ↦ (formalDeg π : ℝ)) a b) := by
  let μ := discretePacketMeasure F mult formalDeg
  have hsupp : μ (F : Set Θ)ᶜ = 0 := by
    rw [discretePacketMeasure_apply F mult formalDeg F.measurableSet.compl]
    exact Finset.sum_eq_zero fun π hπ ↦ by simp [Set.notMem_compl_iff.mpr hπ]
  refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (show _ ⊆ (F : Set Θ)ᶜ from fun _ hx hmem ↦ hx.2 ⟨hmem, hx.1⟩) hsupp,
    measure_mono_null (fun _ hx ↦ (hx.2 hx.1.2).elim) (measure_empty (μ := μ))⟩)

/-- **Exact Binned Hecke Trace Integral on Discrete Packets**. -/
theorem setIntegral_formalDegreeBin_discretePacketMeasure [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    (a b : ℝ) [DecidablePred (fun π ↦ a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b)]
    (w : Θ → ℝ) :
    (∫ π in formalDegreeBin (fun π ↦ (formalDeg π : ℝ)) a b, w π
        ∂discretePacketMeasure F mult formalDeg) =
      ∑ π ∈ F with a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b,
        (mult π : ℝ) * (formalDeg π : ℝ) * w π := by
  classical
  rw [discretePacketMeasure_restrict_formalDegreeBin,
    setIntegral_discretePacketMeasure F mult formalDeg
      (F.finite_toSet.inter_of_left _).measurableSet]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext π; simp only [Finset.mem_filter, Set.mem_inter_iff, Finset.mem_coe, mem_formalDegreeBin_iff]
  tauto

/-- **Exact Plancherel Bin Mass on Discrete Packets**: `∑_{π ∈ F, a ≤ d(π) < b} m(π) d(π)`. -/
theorem formalDegreeBinPlancherelMass_discretePacketMeasure [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    (a b : ℝ) [DecidablePred (fun π ↦ a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b)] :
    formalDegreeBinPlancherelMass (discretePacketMeasure F mult formalDeg)
      (fun π ↦ (formalDeg π : ℝ)) a b =
      ∑ π ∈ F with a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b,
        (mult π : ℝ) * (formalDeg π : ℝ) := by
  simpa only [formalDegreeBinPlancherelMass, setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_formalDegreeBin_discretePacketMeasure F mult formalDeg a b (fun _ ↦ (1 : ℝ))

/-- **Shin–Templier / Arthur Discrete-Packet Multiplicity Bracketing per Formal-Degree Bin**: for
`0 < a ≤ b`, `binMass / b ≤ ∑_{π ∈ F, a ≤ d(π) < b} m(π) ≤ binMass / a`. -/
theorem formalDegreeBin_multiplicity_bounds_discretePacketMeasure [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    [DecidablePred (fun π ↦ a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b)] :
    let mass := formalDegreeBinPlancherelMass (discretePacketMeasure F mult formalDeg)
      (fun π ↦ (formalDeg π : ℝ)) a b
    let count := ∑ π ∈ F with a ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < b, (mult π : ℝ)
    mass / b ≤ count ∧ count ≤ mass / a := by
  intro mass count
  have hmass := formalDegreeBinPlancherelMass_discretePacketMeasure F mult formalDeg a b
  have hlow : a * count ≤ mass := by
    rw [show mass = _ from hmass, Finset.mul_sum]
    exact Finset.sum_le_sum fun π hπ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) (mult π), (Finset.mem_filter.mp hπ).2.1]
  have hupp : mass ≤ b * count := by
    rw [show mass = _ from hmass, Finset.mul_sum]
    exact Finset.sum_le_sum fun π hπ ↦ by
      nlinarith [Nat.cast_nonneg (α := ℝ) (mult π), (Finset.mem_filter.mp hπ).2.2]
  exact ⟨(div_le_iff₀ (lt_of_lt_of_le ha hab)).mpr (by linarith),
    (le_div_iff₀ ha).mpr (by linarith)⟩

/-- **Formal-Degree Weight Bracketing Inside a Bin**: for nonnegative `w` on `B`,
`a * ∫_B w dν ≤ ∫_B deg · w dν ≤ b * ∫_B w dν`. -/
theorem formalDegreeBin_weighted_integral_bounds [MeasurableSpace Θ]
    (ν : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {a b : ℝ} {w : Θ → ℝ} (hw_nonneg : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, 0 ≤ w θ)
    (hw_int : IntegrableOn w (formalDegreeWindowBin Ω deg a b) ν)
    (hdw_int : IntegrableOn (fun θ ↦ deg θ * w θ) (formalDegreeWindowBin Ω deg a b) ν) :
    let B := formalDegreeWindowBin Ω deg a b
    a * (∫ θ in B, w θ ∂ν) ≤ (∫ θ in B, deg θ * w θ ∂ν) ∧
      (∫ θ in B, deg θ * w θ ∂ν) ≤ b * (∫ θ in B, w θ ∂ν) := by
  intro B; have hB := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hw_int.const_mul a) hdw_int hB fun θ hθ ↦
      mul_le_mul_of_nonneg_right hθ.2.1 (hw_nonneg θ hθ),
    setIntegral_mono_on hdw_int (hw_int.const_mul b) hB fun θ hθ ↦
      mul_le_mul_of_nonneg_right hθ.2.2.le (hw_nonneg θ hθ)⟩

/-- **Formal-Degree Bin-Width Deviation Bound**: for any `α : ℝ` and integrable `w` on `B`,
`|∫_B deg · w dν - α * ∫_B w dν| ≤ max (b - α) (α - a) * ∫_B |w| dν`. -/
theorem formalDegreeBin_weighted_deviation_le [MeasurableSpace Θ]
    (ν : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {a b α : ℝ} {w : Θ → ℝ} (hw_int : IntegrableOn w (formalDegreeWindowBin Ω deg a b) ν)
    (hdw_int : IntegrableOn (fun θ ↦ deg θ * w θ) (formalDegreeWindowBin Ω deg a b) ν) :
    let B := formalDegreeWindowBin Ω deg a b
    |(∫ θ in B, deg θ * w θ ∂ν) - α * (∫ θ in B, w θ ∂ν)| ≤
      max (b - α) (α - a) * ∫ θ in B, |w θ| ∂ν := by
  intro B; have hB_meas := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  rw [← integral_const_mul, ← integral_sub hdw_int (hw_int.const_mul α)]
  calc
    |∫ θ in B, (deg θ * w θ - α * w θ) ∂ν| ≤ ∫ θ in B, |deg θ * w θ - α * w θ| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ θ in B, max (b - α) (α - a) * |w θ| ∂ν := by
        refine setIntegral_mono_on (hdw_int.sub (hw_int.const_mul α)).norm
          (hw_int.norm.const_mul _) hB_meas fun θ hθ ↦ ?_
        rw [show deg θ * w θ - α * w θ = (deg θ - α) * w θ by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr
          ⟨by linarith [hθ.2.1, le_max_right (b - α) (α - a)],
           by linarith [hθ.2.2, le_max_left (b - α) (α - a)]⟩) (abs_nonneg _)
    _ = max (b - α) (α - a) * ∫ θ in B, |w θ| ∂ν := integral_const_mul _ _

/-- **Plancherel Oscillation Bound per Formal-Degree Bin**. -/
theorem formalDegreeBin_oscillation_plancherel_bound [MeasurableSpace Θ]
    (μ : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {a b w₀ ω : ℝ} {w : Θ → ℝ} (hfin : μ (formalDegreeWindowBin Ω deg a b) ≠ ⊤)
    (hw_int : IntegrableOn w (formalDegreeWindowBin Ω deg a b) μ)
    (hosc : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, |w θ - w₀| ≤ ω) :
    let B := formalDegreeWindowBin Ω deg a b
    |(∫ θ in B, w θ ∂μ) - w₀ * formalDegreeWindowBinPlancherelMass μ Ω deg a b| ≤
      ω * formalDegreeWindowBinPlancherelMass μ Ω deg a b := by
  intro B; have hB_meas := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  have hconst : ∫ _ in B, w₀ ∂μ = w₀ * formalDegreeWindowBinPlancherelMass μ Ω deg a b := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  rw [← hconst, ← integral_sub hw_int (integrableOn_const hfin)]
  calc
    |∫ θ in B, (w θ - w₀) ∂μ| ≤ ∫ θ in B, |w θ - w₀| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ in B, ω ∂μ := setIntegral_mono_on (hw_int.sub (integrableOn_const hfin)).norm
        (integrableOn_const hfin) hB_meas hosc
    _ = ω * formalDegreeWindowBinPlancherelMass μ Ω deg a b := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl

/-- **Plancherel Bin-Mass Domination**: `|w θ| ≤ M` on `B` implies `|∫_B w dμ| ≤ M * μ.real B`. -/
theorem abs_setIntegral_formalDegreeBin_le_mass [MeasurableSpace Θ]
    (μ : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {a b M : ℝ} {w : Θ → ℝ} (hfin : μ (formalDegreeWindowBin Ω deg a b) ≠ ⊤)
    (hw_int : IntegrableOn w (formalDegreeWindowBin Ω deg a b) μ)
    (hbound : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, |w θ| ≤ M) :
    |∫ θ in formalDegreeWindowBin Ω deg a b, w θ ∂μ| ≤
      M * formalDegreeWindowBinPlancherelMass μ Ω deg a b := by
  simpa only [zero_mul, sub_zero] using
    formalDegreeBin_oscillation_plancherel_bound μ hΩ hdeg (w₀ := 0) (ω := M) hfin hw_int
      (fun θ hθ ↦ by simpa only [sub_zero] using hbound θ hθ)

end GridPartitionsAndWeightBracketing

/-! ### 3. Anisotropic Orbital-Integral Truncations and Single-Level Error Control -/

section OrbitalTruncationAndErrorControl

/-- Finite truncated non-central elliptic orbital-integral sum
`∑ γ ∈ truncClasses, orbitalCoeff γ * orbitalIntegral γ f`. -/
@[expose]
def truncatedOrbitalSum {𝒜 Γ : Type*} (truncClasses : Finset Γ)
    (orbitalCoeff : Γ → ℝ) (orbitalIntegral : Γ → 𝒜 → ℝ) (f : 𝒜) : ℝ :=
  ∑ γ ∈ truncClasses, orbitalCoeff γ * orbitalIntegral γ f

/-- Empty orbital truncation yields zero sum. -/
@[simp]
theorem truncatedOrbitalSum_empty {𝒜 Γ : Type*} (orbitalCoeff : Γ → ℝ)
    (orbitalIntegral : Γ → 𝒜 → ℝ) (f : 𝒜) :
    truncatedOrbitalSum (∅ : Finset Γ) orbitalCoeff orbitalIntegral f = 0 := Finset.sum_empty

/-- Explicit absolute orbital-integral truncation error envelope
`∑ γ ∈ truncClasses, |orbitalCoeff γ * orbitalIntegral γ f| + |tailRemainder f|`. -/
@[expose]
def orbitalTruncationError {𝒜 Γ : Type*} (truncClasses : Finset Γ)
    (orbitalCoeff : Γ → ℝ) (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) (f : 𝒜) : ℝ :=
  (∑ γ ∈ truncClasses, |orbitalCoeff γ * orbitalIntegral γ f|) + |tailRemainder f|

/-- With empty `truncClasses`, `orbitalTruncationError` reduces to `|tailRemainder f|`. -/
@[simp]
theorem orbitalTruncationError_empty {𝒜 Γ : Type*} (orbitalCoeff : Γ → ℝ)
    (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) (f : 𝒜) :
    orbitalTruncationError (∅ : Finset Γ) orbitalCoeff orbitalIntegral tailRemainder f =
      |tailRemainder f| := by simp only [orbitalTruncationError, Finset.sum_empty, zero_add]

/-- Nonnegativity of `orbitalTruncationError`. -/
theorem orbitalTruncationError_nonneg {𝒜 Γ : Type*} (truncClasses : Finset Γ)
    (orbitalCoeff : Γ → ℝ) (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) (f : 𝒜) :
    0 ≤ orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Triangle bound `|truncatedOrbitalSum + tailRemainder| ≤ orbitalTruncationError`. -/
theorem abs_nonCentral_le_orbitalTruncationError {𝒜 Γ : Type*} (truncClasses : Finset Γ)
    (orbitalCoeff : Γ → ℝ) (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) (f : 𝒜) :
    |truncatedOrbitalSum truncClasses orbitalCoeff orbitalIntegral f + tailRemainder f| ≤
      orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder f :=
  (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)

variable {𝒜 Θ Γ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]

/-- Geometric side of the truncated anisotropic trace formula relative to `(transform, μ_Pl)`. -/
@[expose]
noncomputable def truncatedGeometricTrace (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ_Pl : Measure Θ)
    (centralWeight : ℝ) (truncClasses : Finset Γ) (orbitalCoeff : Γ → ℝ)
    (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) (f : 𝒜) : ℝ :=
  centralWeight * (∫ θ, transform f θ ∂μ_Pl) +
    truncatedOrbitalSum truncClasses orbitalCoeff orbitalIntegral f + tailRemainder f

/-- Automorphic spectral measure `ν` satisfies the **anisotropic trace formula** with central
weight `centralWeight`, truncated elliptic orbital sum, and tail `tailRemainder`. -/
@[expose]
def SatisfiesAnisotropicTraceFormula (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ_Pl ν : Measure Θ)
    (centralWeight : ℝ) (truncClasses : Finset Γ) (orbitalCoeff : Γ → ℝ)
    (orbitalIntegral : Γ → 𝒜 → ℝ) (tailRemainder : 𝒜 → ℝ) : Prop :=
  ∀ f : 𝒜, Integrable (transform f) μ_Pl → Integrable (transform f) ν ∧
    (∫ θ, transform f θ ∂ν) = truncatedGeometricTrace transform μ_Pl centralWeight
      truncClasses orbitalCoeff orbitalIntegral tailRemainder f

section SingleLevelBounds

variable {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl ν : Measure Θ} {c : ℝ} {truncClasses : Finset Γ}
  {orbitalCoeff : Γ → ℝ} {orbitalIntegral : Γ → 𝒜 → ℝ} {tailRemainder : 𝒜 → ℝ}

/-- Single test-function trace deviation bounded directly by `orbitalTruncationError`. -/
theorem abs_integral_sub_centralWeight_mul_le_orbitalTruncationError
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder) {f : 𝒜} (hf : Integrable (transform f) μ_Pl) :
    |(∫ θ, transform f θ ∂ν) - c * (∫ θ, transform f θ ∂μ_Pl)| ≤
      orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder f := by
  rw [(htrace f hf).2, truncatedGeometricTrace, add_assoc, add_sub_cancel_left]
  exact abs_nonCentral_le_orbitalTruncationError _ _ _ _ _

/-- **Single-Level Formal-Degree-Binned Quantitative Trace Error Bound**. -/
theorem formalDegreeBin_trace_error_bound_of_sandwich
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder) (hc_nonneg : 0 ≤ c)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg) (a b : ℝ)
    {w : Θ → ℝ} (hw_ν : AEStronglyMeasurable w ν) (hw_μ : AEStronglyMeasurable w μ_Pl)
    (s : AdmissibleSandwich transform μ_Pl ((formalDegreeWindowBin Ω deg a b).indicator w)) :
    let B := formalDegreeWindowBin Ω deg a b
    let E := orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder
    |(∫ θ in B, w θ ∂ν) - c * (∫ θ in B, w θ ∂μ_Pl)| ≤
      c * s.gap + max (E s.lower) (E s.upper) := by
  intro B E; have hB_meas := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  have hν_bds := setIntegral_bounds_of_admissibleSandwich hB_meas hw_ν s
    (htrace s.lower s.integrable_lower).1 (htrace s.upper s.integrable_upper).1
  have hμ_low : (∫ θ, transform s.lower θ ∂μ_Pl) ≤ ∫ θ in B, w θ ∂μ_Pl := by
    rw [← integral_indicator hB_meas]; exact s.integral_lower_le (hw_μ.indicator hB_meas)
  have hμ_upp : (∫ θ in B, w θ ∂μ_Pl) ≤ ∫ θ, transform s.upper θ ∂μ_Pl := by
    rw [← integral_indicator hB_meas]; exact s.integral_le_upper (hw_μ.indicator hB_meas)
  have herr_low := abs_le.mp
    (abs_integral_sub_centralWeight_mul_le_orbitalTruncationError htrace s.integrable_lower)
  have herr_upp := abs_le.mp
    (abs_integral_sub_centralWeight_mul_le_orbitalTruncationError htrace s.integrable_upper)
  have hmul_gap : c * s.gap = c * (∫ θ, transform s.upper θ ∂μ_Pl) -
      c * (∫ θ, transform s.lower θ ∂μ_Pl) := by rw [s.gap_eq_sub]; ring
  rw [abs_le]
  exact ⟨by linarith [hν_bds.1, herr_low.1, mul_le_mul_of_nonneg_left hμ_upp hc_nonneg,
      le_max_left (E s.lower) (E s.upper), hmul_gap],
    by linarith [hν_bds.2, herr_upp.2, mul_le_mul_of_nonneg_left hμ_low hc_nonneg,
      le_max_right (E s.lower) (E s.upper), hmul_gap]⟩

/-- **Single-Level Plancherel-Mass-Centered Spherical Trace Error Control**. -/
theorem formalDegreeBin_mass_centered_trace_error_bound
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder) (hc_nonneg : 0 ≤ c)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg) {a b w₀ ω : ℝ}
    {w : Θ → ℝ} (hfin : μ_Pl (formalDegreeWindowBin Ω deg a b) ≠ ⊤)
    (hw_ν : AEStronglyMeasurable w ν) (hw_μ : AEStronglyMeasurable w μ_Pl)
    (hosc : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, |w θ - w₀| ≤ ω)
    (s : AdmissibleSandwich transform μ_Pl ((formalDegreeWindowBin Ω deg a b).indicator w)) :
    let B := formalDegreeWindowBin Ω deg a b
    let M_B := formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b
    let E := orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder
    |(∫ θ in B, w θ ∂ν) - c * w₀ * M_B| ≤
      c * (ω * M_B + s.gap) + max (E s.lower) (E s.upper) := by
  intro B M_B E; have hB_meas := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  have hw_int : IntegrableOn w B μ_Pl :=
    (integrable_indicator_iff hB_meas).mp (s.integrable_target (hw_μ.indicator hB_meas))
  have h1 := formalDegreeBin_trace_error_bound_of_sandwich htrace hc_nonneg hΩ hdeg a b hw_ν hw_μ s
  have h2 := formalDegreeBin_oscillation_plancherel_bound μ_Pl hΩ hdeg hfin hw_int hosc
  rw [show (∫ θ in B, w θ ∂ν) - c * w₀ * M_B =
      ((∫ θ in B, w θ ∂ν) - c * (∫ θ in B, w θ ∂μ_Pl)) +
      c * ((∫ θ in B, w θ ∂μ_Pl) - w₀ * M_B) by ring]
  calc
    |_ + _| ≤ |(∫ θ in B, w θ ∂ν) - c * (∫ θ in B, w θ ∂μ_Pl)| +
        |c * ((∫ θ in B, w θ ∂μ_Pl) - w₀ * M_B)| := abs_add_le _ _
    _ = _ + c * |(∫ θ in B, w θ ∂μ_Pl) - w₀ * M_B| := by rw [abs_mul, abs_of_nonneg hc_nonneg]
    _ ≤ (c * s.gap + max (E s.lower) (E s.upper)) + c * (ω * M_B) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc_nonneg)
    _ = c * (ω * M_B + s.gap) + max (E s.lower) (E s.upper) := by ring

/-- **Single-Level Formal-Degree-Weighted Trace Error Bound**: explicitly bounds
`|∫_B deg · w dν - c * a * ∫_B w dμ_Pl|` by `(b - a) * c * M * μ_Pl.real B + b * err`. -/
theorem formalDegreeBin_deg_weighted_trace_error_bound
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder) (hc_nonneg : 0 ≤ c)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {w : Θ → ℝ} (hfin : μ_Pl (formalDegreeWindowBin Ω deg a b) ≠ ⊤)
    (hw_ν : AEStronglyMeasurable w ν) (hw_μ : AEStronglyMeasurable w μ_Pl)
    (hw_nonneg : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, 0 ≤ w θ)
    (hw_bound : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, w θ ≤ M)
    (hdw_int : IntegrableOn (fun θ ↦ deg θ * w θ) (formalDegreeWindowBin Ω deg a b) ν)
    (s : AdmissibleSandwich transform μ_Pl ((formalDegreeWindowBin Ω deg a b).indicator w)) :
    let B := formalDegreeWindowBin Ω deg a b
    let M_B := formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b
    let E := orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder
    |(∫ θ in B, deg θ * w θ ∂ν) - c * a * (∫ θ in B, w θ ∂μ_Pl)| ≤
      (b - a) * c * M * M_B + b * (c * s.gap + max (E s.lower) (E s.upper)) := by
  intro B M_B E; have hB := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  have hw_int_ν : IntegrableOn w B ν := (integrable_indicator_iff hB).mp
    ((⟨s.lower, s.upper, s.lower_le, s.le_upper, (htrace _ s.integrable_lower).1,
      (htrace _ s.integrable_upper).1⟩ : AdmissibleSandwich transform ν _).integrable_target
      (hw_ν.indicator hB))
  have hw_int_μ : IntegrableOn w B μ_Pl :=
    (integrable_indicator_iff hB).mp (s.integrable_target (hw_μ.indicator hB))
  have herr := formalDegreeBin_trace_error_bound_of_sandwich htrace hc_nonneg hΩ hdeg a b
    hw_ν hw_μ s
  have hdev := formalDegreeBin_weighted_deviation_le ν hΩ hdeg (α := a) hw_int_ν hdw_int
  dsimp only at hdev
  rw [sub_self, max_eq_left (sub_nonneg.mpr hab),
    setIntegral_congr_fun hB fun θ hθ ↦ abs_of_nonneg (hw_nonneg θ hθ)] at hdev
  have hμ_le : (∫ θ in B, w θ ∂μ_Pl) ≤ M * M_B := (le_abs_self _).trans
    (abs_setIntegral_formalDegreeBin_le_mass μ_Pl hΩ hdeg hfin hw_int_μ fun θ hθ ↦ by
      rw [abs_of_nonneg (hw_nonneg θ hθ)]; exact hw_bound θ hθ)
  have htri : |(∫ θ in B, deg θ * w θ ∂ν) - c * a * (∫ θ in B, w θ ∂μ_Pl)| ≤
      |(∫ θ in B, deg θ * w θ ∂ν) - a * (∫ θ in B, w θ ∂ν)| +
      a * |(∫ θ in B, w θ ∂ν) - c * (∫ θ in B, w θ ∂μ_Pl)| := by
    rw [show (∫ θ in B, deg θ * w θ ∂ν) - c * a * (∫ θ in B, w θ ∂μ_Pl) =
        ((∫ θ in B, deg θ * w θ ∂ν) - a * (∫ θ in B, w θ ∂ν)) +
        a * ((∫ θ in B, w θ ∂ν) - c * (∫ θ in B, w θ ∂μ_Pl)) by ring]
    exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul, abs_of_nonneg ha]))
  have hstep1 : (b - a) * (∫ θ in B, w θ ∂ν) ≤
      (b - a) * (c * (M * M_B) + (c * s.gap + max (E s.lower) (E s.upper))) :=
    mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp herr).2, mul_le_mul_of_nonneg_left hμ_le hc_nonneg])
      (sub_nonneg.mpr hab)
  linarith [htri, hdev, hstep1, mul_le_mul_of_nonneg_left herr ha]

/-- **Continuity-Free One-Sided Formal-Degree Bin Upper Bound**. -/
theorem formalDegreeBin_upper_bound_of_majorant
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg) (a b : ℝ)
    {w : Θ → ℝ} (hw_ν : AEStronglyMeasurable w ν)
    (hw_nonneg : ∀ θ ∈ formalDegreeWindowBin Ω deg a b, 0 ≤ w θ)
    (m : SpectralUpperMajorant transform μ_Pl ((formalDegreeWindowBin Ω deg a b).indicator w)) :
    let B := formalDegreeWindowBin Ω deg a b
    (∫ θ in B, w θ ∂ν) ≤ c * m.mass +
      orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder m.upper := by
  intro B; have hB := measurableSet_formalDegreeWindowBin hΩ hdeg a b
  let m_ν : SpectralUpperMajorant transform ν (B.indicator w) :=
    ⟨m.upper, m.le_upper, (htrace m.upper m.integrable_upper).1⟩
  have hle : (∫ θ in B, w θ ∂ν) ≤ ∫ θ, transform m.upper θ ∂ν := by
    rw [← integral_indicator hB]
    exact m_ν.integral_target_le (m_ν.integrable_target_of_nonneg (hw_ν.indicator hB)
      (Set.indicator_nonneg fun θ hθ ↦ hw_nonneg θ hθ))
  have herr := (abs_le.mp
    (abs_integral_sub_centralWeight_mul_le_orbitalTruncationError htrace m.integrable_upper)).2
  change _ - c * m.mass ≤ _ at herr; linarith

/-- **Multi-Bin Grid Simultaneous Quantitative Trace Error Bound**. -/
theorem formalDegreeGrid_sum_trace_error_bound
    (htrace : SatisfiesAnisotropicTraceFormula transform μ_Pl ν c truncClasses orbitalCoeff
      orbitalIntegral tailRemainder) (hc_nonneg : 0 ≤ c)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg)
    {m : ℕ} {grid : Fin (m + 1) → ℝ} (hgrid : Monotone grid)
    {w : Θ → ℝ} (hw_ν : AEStronglyMeasurable w ν) (hw_μ : AEStronglyMeasurable w μ_Pl)
    (s : ∀ k : Fin m, AdmissibleSandwich transform μ_Pl
      ((formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ)).indicator w)) :
    let B_tot := formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m))
    let E := orbitalTruncationError truncClasses orbitalCoeff orbitalIntegral tailRemainder
    |(∫ θ in B_tot, w θ ∂ν) - c * (∫ θ in B_tot, w θ ∂μ_Pl)| ≤
      ∑ k : Fin m, (c * (s k).gap + max (E (s k).lower) (E (s k).upper)) := by
  intro B_tot E
  have hunion : B_tot = ⋃ k ∈ (Finset.univ : Finset (Fin m)),
      formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ) := by
    rw [show B_tot = Ω ∩ formalDegreeBin deg (grid 0) (grid (Fin.last m)) from rfl,
      ← iUnion_formalDegreeGridBin deg hgrid, Set.inter_iUnion]
    simp only [Finset.mem_univ, Set.iUnion_true]; rfl
  have hint_ν : IntegrableOn w B_tot ν := hunion ▸ integrableOn_finset_iUnion.mpr fun k _ ↦
    let hBk := measurableSet_formalDegreeWindowBin hΩ hdeg (grid k.castSucc) (grid k.succ)
    (integrable_indicator_iff hBk).mp ((⟨(s k).lower, (s k).upper, (s k).lower_le, (s k).le_upper,
      (htrace _ (s k).integrable_lower).1, (htrace _ (s k).integrable_upper).1⟩ :
      AdmissibleSandwich transform ν _).integrable_target (hw_ν.indicator hBk))
  have hint_μ : IntegrableOn w B_tot μ_Pl := hunion ▸ integrableOn_finset_iUnion.mpr fun k _ ↦
    let hBk := measurableSet_formalDegreeWindowBin hΩ hdeg (grid k.castSucc) (grid k.succ)
    (integrable_indicator_iff hBk).mp ((s k).integrable_target (hw_μ.indicator hBk))
  rw [setIntegral_formalDegreeBin_grid_eq_sum ν hΩ hdeg hgrid hint_ν,
    setIntegral_formalDegreeBin_grid_eq_sum μ_Pl hΩ hdeg hgrid hint_μ,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    formalDegreeBin_trace_error_bound_of_sandwich htrace hc_nonneg hΩ hdeg _ _ hw_ν hw_μ (s k))

end SingleLevelBounds

end OrbitalTruncationAndErrorControl

/-! ### 4. Formal-Degree-Binned Spherical Hecke Trace Plancherel Asymptotics -/

section FormalDegreeBinPlancherelAsymptotics

private lemma tendsto_finset_sum_real {ι : Type*} (I : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ I, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ I, f i n) atTop (𝓝 (∑ i ∈ I, L i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a J)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_formalDegreeBin_of_tight_sandwiches {𝒜 Θ Γ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    {μ_Pl : Measure Θ} {ν : ℕ → Measure Θ} {cSeq : ℕ → ℝ} {truncClasses : ℕ → Finset Γ}
    {orbitalCoeff : ℕ → Γ → ℝ} {orbitalIntegral : ℕ → Γ → 𝒜 → ℝ} {tailRemainder : ℕ → 𝒜 → ℝ}
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) {c : ℝ} (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0))
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) {deg : Θ → ℝ} (hdeg : Measurable deg) (a b : ℝ)
    {w : Θ → ℝ} (hw_ν : ∀ n, AEStronglyMeasurable w (ν n)) (hw_μ : AEStronglyMeasurable w μ_Pl)
    (htight : ∀ {ε : ℝ}, 0 < ε →
      ∃ s : AdmissibleSandwich transform μ_Pl ((formalDegreeWindowBin Ω deg a b).indicator w),
        s.gap < ε) :
    Tendsto (fun n ↦ ∫ θ in formalDegreeWindowBin Ω deg a b, w θ ∂(ν n)) atTop
      (𝓝 (c * ∫ θ in formalDegreeWindowBin Ω deg a b, w θ ∂μ_Pl)) := by
  let B := formalDegreeWindowBin Ω deg a b
  let I_Pl := ∫ θ in B, w θ ∂μ_Pl
  have hc_ge : 0 ≤ c := ge_of_tendsto' hc_tendsto hc_nonneg
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨s, hs_gap⟩ := htight (div_pos hη (by linarith : 0 < 4 * (c + 1)))
  have hc_diff : ∀ᶠ n in atTop, |cSeq n - c| * |I_Pl| < η / 4 :=
    (show Tendsto (fun n ↦ |cSeq n - c| * |I_Pl|) atTop (𝓝 0) by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((hc_tendsto.sub_const c).abs).mul_const |I_Pl|).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hc_tendsto.eventually (gt_mem_nhds (by linarith : c < c + 1))).and (hc_diff.and
      (((horb_tendsto s.lower s.integrable_lower).eventually
          (gt_mem_nhds (by linarith : 0 < η / 2))).and
        ((horb_tendsto s.upper s.integrable_upper).eventually
          (gt_mem_nhds (by linarith : 0 < η / 2))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hc1, hcd, hlo, hup⟩; rw [Real.dist_eq]
  have hbd := formalDegreeBin_trace_error_bound_of_sandwich (htrace n) (hc_nonneg n) hΩ hdeg a b
    (hw_ν n) hw_μ s
  have hgap_term : cSeq n * s.gap < η / 4 :=
    calc cSeq n * s.gap ≤ (c + 1) * s.gap := mul_le_mul_of_nonneg_right hc1.le s.gap_nonneg
      _ < (c + 1) * (η / (4 * (c + 1))) := mul_lt_mul_of_pos_left hs_gap (by linarith)
      _ = η / 4 := by field_simp
  have htri : |(∫ θ in B, w θ ∂(ν n)) - c * I_Pl| ≤
      |(∫ θ in B, w θ ∂(ν n)) - cSeq n * I_Pl| + |cSeq n - c| * |I_Pl| := by
    rw [show (∫ θ in B, w θ ∂(ν n)) - c * I_Pl =
        ((∫ θ in B, w θ ∂(ν n)) - cSeq n * I_Pl) + (cSeq n - c) * I_Pl by ring, ← abs_mul]
    exact abs_add_le _ _
  linarith [htri, hbd, hgap_term, max_lt hlo hup, hcd]

section RadonDualAsymptotics

variable {𝒜 Θ Γ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
  [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
  [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
  {deg : Θ → ℝ} {Ω : Set Θ} {w : Θ → ℝ} {ν : ℕ → Measure Θ} {cSeq : ℕ → ℝ}
  {truncClasses : ℕ → Finset Γ} {orbitalCoeff : ℕ → Γ → ℝ}
  {orbitalIntegral : ℕ → Γ → 𝒜 → ℝ} {tailRemainder : ℕ → 𝒜 → ℝ} {c : ℝ}

/-- **Formal-Degree-Binned Spherical Hecke Trace Plancherel Asymptotic Theorem**
(Sauvageot 1997, §7; Shin–Templier 2016, §§4–9; Finis–Lapid–Müller 2015):
establishes finite-mass continuity-set regularity of `B = formalDegreeWindowBin Ω deg a b`,
explicit single-level error control via `s.gap` and `orbitalTruncationError`, binned trace limit
`∫_B w d(ν n) → c * ∫_B w dμ_Pl`, and bin-mass limit `(ν n).real B → c * μ_Pl.real B`. -/
theorem formalDegreeBin_plancherel_trace_asymptotic (hdense : IsSandwichDense transform μ_Pl)
    (hdeg : Continuous deg) (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) {a b : ℝ} (ha_null : μ_Pl (deg ⁻¹' {a}) = 0)
    (hb_null : μ_Pl (deg ⁻¹' {b}) = 0) (hw : Continuous w)
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0)) :
    let B := formalDegreeWindowBin Ω deg a b
    let E := fun n ↦ orbitalTruncationError (truncClasses n) (orbitalCoeff n)
      (orbitalIntegral n) (tailRemainder n)
    (IsContinuitySet μ_Pl B ∧ μ_Pl B < ⊤) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ s : AdmissibleSandwich transform μ_Pl (B.indicator w),
        s.gap < ε ∧ ∀ n : ℕ, |(∫ θ in B, w θ ∂(ν n)) - cSeq n * (∫ θ in B, w θ ∂μ_Pl)| ≤
          cSeq n * s.gap + max (E n s.lower) (E n s.upper)) ∧
      Tendsto (fun n ↦ ∫ θ in B, w θ ∂(ν n)) atTop (𝓝 (c * ∫ θ in B, w θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (c * formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b)) := by
  intro B E
  have hB_cont := isContinuitySet_formalDegreeWindowBin hdeg hΩ_cont ha_null hb_null
  have hB_comp := isCompact_closure_formalDegreeWindowBin hΩ_compact deg a b
  have hB_fin : μ_Pl B < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hB_comp.measure_lt_top
  have htight_w : ∀ {ε : ℝ}, 0 < ε →
      ∃ s : AdmissibleSandwich transform μ_Pl (B.indicator w), s.gap < ε :=
    fun hε ↦ hdense.exists_admissibleSandwich_indicator_continuous hB_comp hB_cont hw hε
  have htight_one : ∀ {ε : ℝ}, 0 < ε →
      ∃ s : AdmissibleSandwich transform μ_Pl (B.indicator (fun _ : Θ ↦ (1 : ℝ))), s.gap < ε :=
    fun hε ↦ hdense.exists_admissibleSandwich_indicator_one hB_comp hB_cont hε
  refine ⟨⟨hB_cont, hB_fin⟩, fun hε ↦ ?_,
    tendsto_formalDegreeBin_of_tight_sandwiches htrace hc_nonneg hc_tendsto horb_tendsto hΩ_meas
      hdeg.measurable a b (fun _ ↦ hw.aestronglyMeasurable) hw.aestronglyMeasurable htight_w, ?_⟩
  · obtain ⟨s, hs_gap⟩ := htight_w hε
    exact ⟨s, hs_gap, fun n ↦ formalDegreeBin_trace_error_bound_of_sandwich (htrace n)
      (hc_nonneg n) hΩ_meas hdeg.measurable a b hw.aestronglyMeasurable hw.aestronglyMeasurable s⟩
  · simpa only [setIntegral_const, smul_eq_mul, mul_one, formalDegreeWindowBinPlancherelMass] using
      tendsto_formalDegreeBin_of_tight_sandwiches htrace hc_nonneg hc_tendsto horb_tendsto hΩ_meas
        hdeg.measurable a b
        (fun _ ↦ (continuous_const : Continuous (fun _ : Θ ↦ (1 : ℝ))).aestronglyMeasurable)
        (continuous_const : Continuous (fun _ : Θ ↦ (1 : ℝ))).aestronglyMeasurable htight_one

/-- **Bin-Normalized Sato–Tate / Plancherel Conditional Average Asymptotic**. -/
theorem formalDegreeBin_plancherel_normalized_trace_asymptotic
    (hdense : IsSandwichDense transform μ_Pl) (hdeg : Continuous deg) (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ_Pl Ω)
    {a b : ℝ} (ha_null : μ_Pl (deg ⁻¹' {a}) = 0) (hb_null : μ_Pl (deg ⁻¹' {b}) = 0)
    (hmass_pos : 0 < formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b) (hw : Continuous w)
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) (hc_pos : 0 < c) (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0)) :
    let B := formalDegreeWindowBin Ω deg a b
    let M_B := formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b
    Tendsto (fun n ↦ (∫ θ in B, w θ ∂(ν n)) / (ν n).real B) atTop
      (𝓝 ((∫ θ in B, w θ ∂μ_Pl) / M_B)) := by
  intro B M_B
  have hmain := formalDegreeBin_plancherel_trace_asymptotic hdense hdeg hΩ_meas hΩ_compact hΩ_cont
    ha_null hb_null hw htrace hc_nonneg hc_tendsto horb_tendsto
  have hdiv := hmain.2.2.1.div hmain.2.2.2 (mul_ne_zero hc_pos.ne' hmass_pos.ne')
  rwa [mul_div_mul_left _ _ hc_pos.ne'] at hdiv

/-- **Window-Free Proper Formal-Degree Bin Plancherel Asymptotic**. -/
theorem formalDegreeBin_plancherel_trace_asymptotic_of_proper
    (hdense : IsSandwichDense transform μ_Pl) (hdeg_proper : IsProperMap deg)
    {a b : ℝ} (ha_null : μ_Pl (deg ⁻¹' {a}) = 0) (hb_null : μ_Pl (deg ⁻¹' {b}) = 0)
    (hw : Continuous w)
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0)) :
    let B := formalDegreeBin deg a b
    let E := fun n ↦ orbitalTruncationError (truncClasses n) (orbitalCoeff n)
      (orbitalIntegral n) (tailRemainder n)
    (IsContinuitySet μ_Pl B ∧ μ_Pl B < ⊤) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ s : AdmissibleSandwich transform μ_Pl (B.indicator w),
        s.gap < ε ∧ ∀ n : ℕ, |(∫ θ in B, w θ ∂(ν n)) - cSeq n * (∫ θ in B, w θ ∂μ_Pl)| ≤
          cSeq n * s.gap + max (E n s.lower) (E n s.upper)) ∧
      Tendsto (fun n ↦ ∫ θ in B, w θ ∂(ν n)) atTop (𝓝 (c * ∫ θ in B, w θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (c * formalDegreeBinPlancherelMass μ_Pl deg a b)) := by
  intro B E
  have hB_cont := isContinuitySet_formalDegreeBin_of_no_endpoint_atoms
    hdeg_proper.continuous ha_null hb_null
  have hB_comp := isCompact_closure_formalDegreeBin_of_isProperMap hdeg_proper a b
  have hwin : formalDegreeWindowBin Set.univ deg a b = B := Set.univ_inter B
  have htight_w : ∀ {ε : ℝ}, 0 < ε →
      ∃ s : AdmissibleSandwich transform μ_Pl
        ((formalDegreeWindowBin Set.univ deg a b).indicator w), s.gap < ε :=
    hwin.symm ▸ fun hε ↦ hdense.exists_admissibleSandwich_indicator_continuous hB_comp hB_cont hw hε
  have htight_one : ∀ {ε : ℝ}, 0 < ε →
      ∃ s : AdmissibleSandwich transform μ_Pl
        ((formalDegreeWindowBin Set.univ deg a b).indicator (fun _ : Θ ↦ (1 : ℝ))), s.gap < ε :=
    hwin.symm ▸ fun hε ↦ hdense.exists_admissibleSandwich_indicator_one hB_comp hB_cont hε
  refine ⟨⟨hB_cont, lt_of_le_of_lt (measure_mono subset_closure) hB_comp.measure_lt_top⟩,
    fun hε ↦ by
      rw [← hwin]; obtain ⟨s, hs_gap⟩ := htight_w hε
      exact ⟨s, hs_gap, fun n ↦ formalDegreeBin_trace_error_bound_of_sandwich (htrace n)
        (hc_nonneg n) MeasurableSet.univ hdeg_proper.continuous.measurable a b
        hw.aestronglyMeasurable hw.aestronglyMeasurable s⟩, ?_, ?_⟩
  · simpa only [hwin] using tendsto_formalDegreeBin_of_tight_sandwiches htrace hc_nonneg
      hc_tendsto horb_tendsto MeasurableSet.univ hdeg_proper.continuous.measurable a b
      (fun _ ↦ hw.aestronglyMeasurable) hw.aestronglyMeasurable htight_w
  · simpa only [hwin, setIntegral_const, smul_eq_mul, mul_one,
      formalDegreeBinPlancherelMass] using tendsto_formalDegreeBin_of_tight_sandwiches htrace
      hc_nonneg hc_tendsto horb_tendsto MeasurableSet.univ hdeg_proper.continuous.measurable a b
      (fun _ ↦ (continuous_const : Continuous (fun _ : Θ ↦ (1 : ℝ))).aestronglyMeasurable)
      (continuous_const : Continuous (fun _ : Θ ↦ (1 : ℝ))).aestronglyMeasurable htight_one

/-- **Simultaneous Multi-Bin Formal-Degree Grid Plancherel Asymptotic**. -/
theorem formalDegreeGrid_plancherel_trace_asymptotic (hdense : IsSandwichDense transform μ_Pl)
    (hdeg : Continuous deg) (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) {m : ℕ} {grid : Fin (m + 1) → ℝ} (hgrid : Monotone grid)
    (hgrid_null : ∀ j : Fin (m + 1), μ_Pl (deg ⁻¹' {grid j}) = 0) (hw : Continuous w)
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0)) :
    (∀ k : Fin m,
      let B_k := formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ)
      Tendsto (fun n ↦ ∫ θ in B_k, w θ ∂(ν n)) atTop (𝓝 (c * ∫ θ in B_k, w θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B_k) atTop
        (𝓝 (c * formalDegreeWindowBinPlancherelMass μ_Pl Ω deg (grid k.castSucc) (grid k.succ)))) ∧
    Tendsto (fun n ↦ ∑ k : Fin m,
        ∫ θ in formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ), w θ ∂(ν n)) atTop
      (𝓝 (c * ∫ θ in formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m)), w θ ∂μ_Pl)) := by
  have hper : ∀ k : Fin m,
      let B_k := formalDegreeWindowBin Ω deg (grid k.castSucc) (grid k.succ)
      Tendsto (fun n ↦ ∫ θ in B_k, w θ ∂(ν n)) atTop (𝓝 (c * ∫ θ in B_k, w θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B_k) atTop
        (𝓝 (c * formalDegreeWindowBinPlancherelMass μ_Pl Ω deg (grid k.castSucc) (grid k.succ))) :=
    fun k ↦ by
      have hk := formalDegreeBin_plancherel_trace_asymptotic hdense hdeg hΩ_meas hΩ_compact hΩ_cont
        (hgrid_null k.castSucc) (hgrid_null k.succ) hw htrace hc_nonneg hc_tendsto horb_tendsto
      exact ⟨hk.2.2.1, hk.2.2.2⟩
  refine ⟨hper, ?_⟩
  have hsum_t := tendsto_finset_sum_real (Finset.univ : Finset (Fin m)) fun k _ ↦ (hper k).1
  have hint_tot : IntegrableOn w (formalDegreeWindowBin Ω deg (grid 0) (grid (Fin.last m))) μ_Pl :=
    (hw.continuousOn.integrableOn_compact
      (isCompact_closure_formalDegreeWindowBin hΩ_compact deg _ _)).mono_set subset_closure
  rw [← Finset.mul_sum,
    ← setIntegral_formalDegreeBin_grid_eq_sum μ_Pl hΩ_meas hdeg.measurable hgrid hint_tot] at hsum_t
  exact hsum_t

/-- **Point-Separating Satake / Bernstein Multiplier Corollary**. -/
theorem formalDegreeBin_plancherel_asymptotic_of_separatesPoints
    {A : Subalgebra ℝ C(Θ, ℝ)} (hA : A.SeparatesPoints) {act : C(Θ, ℝ) → 𝒜 → 𝒜}
    (hact : ∀ m ∈ A, ∀ (f : 𝒜) (θ : Θ), transform (act m f) θ = m θ * transform f θ)
    (hbarrier : ∀ θ : Θ, ∃ b : 𝒜, Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ (∀ x : Θ, 0 ≤ transform b x) ∧ 0 < transform b θ)
    (hdeg : Continuous deg) (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) {a b : ℝ} (ha_null : μ_Pl (deg ⁻¹' {a}) = 0)
    (hb_null : μ_Pl (deg ⁻¹' {b}) = 0) (hw : Continuous w)
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula transform μ_Pl (ν n) (cSeq n)
      (truncClasses n) (orbitalCoeff n) (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : 𝒜, Integrable (transform f) μ_Pl → Tendsto (fun n ↦
      orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
        (tailRemainder n) f) atTop (𝓝 0)) :
    let B := formalDegreeWindowBin Ω deg a b
    Tendsto (fun n ↦ ∫ θ in B, w θ ∂(ν n)) atTop (𝓝 (c * ∫ θ in B, w θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (c * formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b)) := by
  have hmain := formalDegreeBin_plancherel_trace_asymptotic
    (isSandwichDense_of_separatesPoints_compactSupport (μ := μ_Pl) hA hact hbarrier)
    hdeg hΩ_meas hΩ_compact hΩ_cont ha_null hb_null hw htrace hc_nonneg hc_tendsto horb_tendsto
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

end RadonDualAsymptotics

/-- **Compactly Supported Spherical Hecke Test-Function Specialization**. -/
theorem formalDegreeBin_spherical_hecke_test_asymptotic {G Θ Γ : Type*}
    [Group G] [TopologicalSpace G] {K : Subgroup G}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : sphericalCompactlySupportedSubmodule G K →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense (𝒜 := sphericalCompactlySupportedSubmodule G K) transform μ_Pl)
    {deg : Θ → ℝ} (hdeg : Continuous deg) {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ_Pl Ω)
    {a b : ℝ} (ha_null : μ_Pl (deg ⁻¹' {a}) = 0) (hb_null : μ_Pl (deg ⁻¹' {b}) = 0)
    (h : sphericalCompactlySupportedSubmodule G K) (hh_cont : Continuous (transform h))
    {ν : ℕ → Measure Θ} {cSeq : ℕ → ℝ} {truncClasses : ℕ → Finset Γ} {orbitalCoeff : ℕ → Γ → ℝ}
    {orbitalIntegral : ℕ → Γ → sphericalCompactlySupportedSubmodule G K → ℝ}
    {tailRemainder : ℕ → sphericalCompactlySupportedSubmodule G K → ℝ}
    (htrace : ∀ n, SatisfiesAnisotropicTraceFormula (𝒜 := sphericalCompactlySupportedSubmodule G K)
      transform μ_Pl (ν n) (cSeq n) (truncClasses n) (orbitalCoeff n)
      (orbitalIntegral n) (tailRemainder n))
    (hc_nonneg : ∀ n, 0 ≤ cSeq n) {c : ℝ} (hc_tendsto : Tendsto cSeq atTop (𝓝 c))
    (horb_tendsto : ∀ f : sphericalCompactlySupportedSubmodule G K,
      Integrable (transform f) μ_Pl → Tendsto (fun n ↦
        orbitalTruncationError (truncClasses n) (orbitalCoeff n) (orbitalIntegral n)
          (tailRemainder n) f) atTop (𝓝 0)) :
    let B := formalDegreeWindowBin Ω deg a b
    Tendsto (fun n ↦ ∫ θ in B, transform h θ ∂(ν n)) atTop
        (𝓝 (c * ∫ θ in B, transform h θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ ∫ θ in B, deg θ * transform h θ ∂(ν n)) atTop
        (𝓝 (c * ∫ θ in B, deg θ * transform h θ ∂μ_Pl)) ∧
      Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (c * formalDegreeWindowBinPlancherelMass μ_Pl Ω deg a b)) := by
  have h1 := formalDegreeBin_plancherel_trace_asymptotic
    (𝒜 := sphericalCompactlySupportedSubmodule G K) hdense hdeg hΩ_meas hΩ_compact hΩ_cont
    ha_null hb_null hh_cont htrace hc_nonneg hc_tendsto horb_tendsto
  have h2 := formalDegreeBin_plancherel_trace_asymptotic
    (𝒜 := sphericalCompactlySupportedSubmodule G K) hdense hdeg hΩ_meas hΩ_compact hΩ_cont
    ha_null hb_null (hdeg.mul hh_cont) htrace hc_nonneg hc_tendsto horb_tendsto
  exact ⟨h1.2.2.1, h2.2.2.1, h1.2.2.2⟩

end FormalDegreeBinPlancherelAsymptotics

/-! ### 5. Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

private lemma isCompact_unitaryGroup2 :
    IsCompact (Set.univ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.unitaryGroup (Fin 2) ℂ : Set _)
  have hcoord : ∀ i j : Fin 2, Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ Aᴴ * A) := continuous_pi fun i ↦
      continuous_pi fun j ↦ by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        exact ((Complex.continuous_conj.comp (hcoord 0 i)).mul (hcoord 0 j)).add
          ((Complex.continuous_conj.comp (hcoord 1 i)).mul (hcoord 1 j))
    rw [show S = {A : Matrix (Fin 2) (Fin 2) ℂ | Aᴴ * A = 1} from Set.ext fun A ↦ by
      simp [S, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]]
    exact isClosed_eq hcont continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) 1 := fun A hA i _ j _ ↦ by
    have hcol : (Aᴴ * A) j j = (1 : Matrix (Fin 2) (Fin 2) ℂ) j j := by
      have hm := Matrix.mem_unitaryGroup_iff'.mp hA; rw [Matrix.star_eq_conjTranspose] at hm
      exact congrFun (congrFun hm j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two] at hcol
    have hterm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre := congrArg Complex.re hcol; simp only [Complex.add_re, Complex.one_re, hterm] at hre
    have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖A 0 j‖, sq_nonneg ‖A 1 j‖]
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (A i j)]
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_univ, Subtype.range_coe]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hS_closed hS_sub

/-- **Concrete Compact Anisotropic Unitary Group `U(2)` Spherical Test Function (0 Binders)**. -/
theorem exists_unitaryGroup2_spherical_testFun :
    let G := Matrix.unitaryGroup (Fin 2) ℂ
    let K : Subgroup G :=
      { carrier := {g : G | Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) = 1}
        mul_mem' := fun {a b} ha hb ↦ by
          change Matrix.det ((a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ)) = 1
          rw [Matrix.det_mul, ha, hb, mul_one]
        one_mem' := Matrix.det_one
        inv_mem' := fun {a} ha ↦ by
          have hmul : (a : Matrix (Fin 2) (Fin 2) ℂ) * ((a⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
            congrArg Subtype.val (mul_inv_cancel a)
          have hd := congrArg Matrix.det hmul
          rw [Matrix.det_mul, Matrix.det_one, ha, one_mul] at hd; exact hd }
    IsCompact (Set.univ : Set G) ∧
      ∃ φ : sphericalCompactlySupportedSubmodule G K,
        ∃ g₁ g₂ : G, (φ : CompactlySupportedContinuousMap G ℝ) g₁ = 1 ∧
          (φ : CompactlySupportedContinuousMap G ℝ) g₂ = -1 := by
  intro G K; refine ⟨isCompact_unitaryGroup2, ?_⟩
  have hcoord : ∀ i j : Fin 2, Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hdet_cont : Continuous (fun g : G ↦ (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ)).re) :=
    Complex.continuous_re.comp ((by
      simp only [Matrix.det_fin_two]
      exact ((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0)) :
        Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ Matrix.det A)).comp continuous_subtype_val)
  let φ_cc : CompactlySupportedContinuousMap G ℝ :=
    ⟨⟨fun g ↦ (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ)).re, hdet_cont⟩,
      HasCompactSupport.of_support_subset_isCompact isCompact_unitaryGroup2 (Set.subset_univ _)⟩
  have hsph : φ_cc ∈ sphericalCompactlySupportedSubmodule G K := fun k₁ hk₁ k₂ hk₂ g ↦ by
    change (Matrix.det (((k₁ : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) *
        (k₂ : Matrix (Fin 2) (Fin 2) ℂ))).re = (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ)).re
    rw [Matrix.det_mul, Matrix.det_mul, hk₁, hk₂, one_mul, mul_one]
  let g₂_mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 1]
  have hg₂_mem : g₂_mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [g₂_mat, Matrix.mul_apply, Matrix.diagonal_apply]
  refine ⟨⟨φ_cc, hsph⟩, 1, ⟨g₂_mat, hg₂_mem⟩, by
    change (Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 1; simp,
    by change (Matrix.det g₂_mat).re = -1; simp [g₂_mat]⟩

private lemma sq_preimage_Ico_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun θ : ℝ ↦ θ ^ 2) ⁻¹' Set.Ico (a ^ 2) (b ^ 2) = Set.Ioc (-b) (-a) ∪ Set.Ico a b := by
  ext θ; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_union, Set.mem_Ioc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩)⟩
  rcases le_or_gt 0 θ with hθ | hθ
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩

private lemma isProperMap_sq_real : IsProperMap (fun θ : ℝ ↦ θ ^ 2) := by
  rw [isProperMap_iff_isCompact_preimage]; refine ⟨continuous_pow 2, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1; have hM : 0 ≤ M := by positivity
  refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_pow 2)) fun θ hθ ↦ ?_
  have hm := hR hθ
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg θ)] at hm
  exact ⟨by nlinarith [le_max_left R 0, le_max_right R 0],
    by nlinarith [le_max_left R 0, le_max_right R 0]⟩

private lemma volume_sq_bin_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    formalDegreeBinPlancherelMass (volume : Measure ℝ) (fun θ ↦ θ ^ 2) (a ^ 2) (b ^ 2) =
      2 * (b - a) := by
  rw [formalDegreeBinPlancherelMass, formalDegreeBin, sq_preimage_Ico_eq ha.le (ha.le.trans hab),
    measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ico (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  simp only [Measure.real, Real.volume_Ioc, Real.volume_Ico,
    ENNReal.toReal_ofReal (show 0 ≤ -a - -b by linarith),
    ENNReal.toReal_ofReal (show 0 ≤ b - a by linarith)]; ring

private lemma volume_sq_singleton_zero (r : ℝ) :
    (volume : Measure ℝ) ((fun θ : ℝ ↦ θ ^ 2) ⁻¹' {r ^ 2}) = 0 :=
  measure_mono_null (fun x (hx : x ^ 2 = r ^ 2) ↦ by
    rcases mul_eq_zero.mp (show (x - r) * (x + r) = 0 by nlinarith) with h1 | h2
    · exact Set.mem_insert_of_mem (-r) (Set.mem_singleton_iff.mpr (by linarith))
    · exact Set.mem_insert_iff.mpr (Or.inl (by linarith)))
    ((Set.toFinite ({-r, r} : Set ℝ)).measure_zero volume)

/-- **Concrete Quadratic Proper Formal-Degree Bin Realization with Nonzero Orbital Sum and Tail
(0 Binders)**: exact Plancherel masses `2, 2, 4`, exact anisotropic trace formula, non-stationarity,
and limits `(ν n).real B → 2`, `∫_B θ^2 d(ν n) → 14 / 3`, and normalized average `→ 7 / 3`. -/
theorem exists_formalDegreeBin_quadratic_plancherel_asymptotic :
    let deg : ℝ → ℝ := fun θ ↦ θ ^ 2
    let B : Set ℝ := formalDegreeBin deg 1 4
    let ν : ℕ → Measure ℝ := fun n ↦
      (volume : Measure ℝ) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac (3 / 2 : ℝ) +
        ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2)) • Measure.dirac (5 / 2 : ℝ)
    let orbC : ℕ → Fin 1 → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
    let orbI : ℕ → Fin 1 → CompactlySupportedContinuousMap ℝ ℝ → ℝ := fun _ _ φ ↦ φ (3 / 2)
    let tail : ℕ → CompactlySupportedContinuousMap ℝ ℝ → ℝ :=
      fun n φ ↦ (1 / (((n : ℝ) + 1) ^ 2)) * φ (5 / 2)
    formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 1 4 = 2 ∧
      formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 4 9 = 2 ∧
      formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 1 9 = 4 ∧
      (∀ n, SatisfiesAnisotropicTraceFormula (compactlySupportedToFun ℝ) volume (ν n)
        1 ({0} : Finset (Fin 1)) (orbC n) (orbI n) (tail n)) ∧
      (∀ n, (ν n).real B ≠ 2) ∧ Tendsto (fun n ↦ (ν n).real B) atTop (𝓝 2) ∧
      Tendsto (fun n ↦ ∫ θ in B, θ ^ 2 ∂(ν n)) atTop (𝓝 (14 / 3 : ℝ)) ∧
      Tendsto (fun n ↦ (∫ θ in B, θ ^ 2 ∂(ν n)) / (ν n).real B) atTop (𝓝 (7 / 3 : ℝ)) := by
  intro deg B ν orbC orbI tail
  have hm14 : formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 1 4 = 2 := by
    have h := volume_sq_bin_eq 1 2 (by norm_num) (by norm_num); norm_num at h; exact h
  have hm49 : formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 4 9 = 2 := by
    have h := volume_sq_bin_eq 2 3 (by norm_num) (by norm_num); norm_num at h; exact h
  have hm19 : formalDegreeBinPlancherelMass (volume : Measure ℝ) deg 1 9 = 4 := by
    have h := volume_sq_bin_eq 1 3 (by norm_num) (by norm_num); norm_num at h; exact h
  have htrace : ∀ n, SatisfiesAnisotropicTraceFormula (compactlySupportedToFun ℝ) volume (ν n)
      1 ({0} : Finset (Fin 1)) (orbC n) (orbI n) (tail n) := fun n φ hφ ↦ by
    have hd1 := (integrable_dirac (a := (3 / 2 : ℝ)) (f := ⇑φ) (by norm_num)).smul_measure
      (c := ENNReal.ofReal (1 / ((n : ℝ) + 1))) ENNReal.ofReal_ne_top
    have hd2 := (integrable_dirac (a := (5 / 2 : ℝ)) (f := ⇑φ) (by norm_num)).smul_measure
      (c := ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2))) ENNReal.ofReal_ne_top
    refine ⟨(hφ.add_measure hd1).add_measure hd2, ?_⟩
    rw [integral_add_measure (hφ.add_measure hd1) hd2, integral_add_measure hφ hd1,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, smul_eq_mul]
    simp only [truncatedGeometricTrace, truncatedOrbitalSum, orbC, orbI, tail,
      Finset.sum_singleton, one_mul]; rfl
  have hB_meas : MeasurableSet B := measurableSet_formalDegreeBin (continuous_pow 2).measurable 1 4
  have hnonstat : ∀ n, (ν n).real B ≠ 2 := fun n ↦ by
    have hvol_B : (volume : Measure ℝ) B = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        (isCompact_closure_formalDegreeBin_of_isProperMap isProperMap_sq_real 1 4).measure_lt_top.ne
        (measure_mono subset_closure))]; exact congrArg ENNReal.ofReal hm14
    have hval : (ν n).real B = 2 + 1 / ((n : ℝ) + 1) := by
      simp only [Measure.real, ν, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hB_meas,
        Set.indicator_of_mem (show (3 / 2 : ℝ) ∈ B by rw [mem_formalDegreeBin_iff]; norm_num [deg]),
        Set.indicator_of_notMem (show (5 / 2 : ℝ) ∉ B by
          rw [mem_formalDegreeBin_iff]; norm_num [deg]),
        Pi.one_apply, mul_one, mul_zero, add_zero, hvol_B]
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hval]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hsq_int : (∫ θ in B, θ ^ 2 ∂(volume : Measure ℝ)) = 14 / 3 := by
    rw [show B = Set.Ioc (-2 : ℝ) (-1) ∪ Set.Ico (1 : ℝ) 2 by
        have h := sq_preimage_Ico_eq (a := 1) (b := 2) (by norm_num) (by norm_num)
        norm_num at h; exact h,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ico (((continuous_pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        (((continuous_pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self),
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ -1),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_pow, integral_pow]
    norm_num
  have horb : ∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
      Integrable (compactlySupportedToFun ℝ φ) volume → Tendsto (fun n ↦
        orbitalTruncationError ({0} : Finset (Fin 1)) (orbC n) (orbI n) (tail n) φ) atTop (𝓝 0) :=
    fun φ _ ↦ by
      have ht0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * |φ (3 / 2)|) atTop (𝓝 0) := by
        simpa only [zero_mul] using ht0.mul_const |φ (3 / 2)|
      have h2 : Tendsto (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) ^ 2)) * |φ (5 / 2)|) atTop (𝓝 0) :=
        (show Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) * |φ (5 / 2)|)
          atTop (𝓝 0) by simpa only [mul_zero, zero_mul] using (ht0.mul ht0).mul_const |φ (5 / 2)|)
        |>.congr fun n ↦ by field_simp
      refine (show Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * |φ (3 / 2)| +
          (1 / (((n : ℝ) + 1) ^ 2)) * |φ (5 / 2)|) atTop (𝓝 0) by
        simpa only [add_zero] using h1.add h2).congr fun n ↦ ?_
      simp only [orbitalTruncationError, orbC, orbI, tail, Finset.sum_singleton, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / (((n : ℝ) + 1) ^ 2) by positivity)]
  have hmain := formalDegreeBin_plancherel_trace_asymptotic_of_proper
    (isSandwichDense_compactlySupported (volume : Measure ℝ)) isProperMap_sq_real
    (by simpa only [one_pow] using volume_sq_singleton_zero 1)
    (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using volume_sq_singleton_zero 2)
    (continuous_pow 2) htrace (fun _ ↦ by norm_num) (tendsto_const_nhds (x := (1 : ℝ))) horb
  have hmass_lim : Tendsto (fun n ↦ (ν n).real B) atTop (𝓝 2) := by
    have hm := hmain.2.2.2; rw [one_mul, hm14] at hm; exact hm
  have htrace_lim : Tendsto (fun n ↦ ∫ θ in B, θ ^ 2 ∂(ν n)) atTop (𝓝 (14 / 3 : ℝ)) := by
    have ht := hmain.2.2.1; rw [one_mul, hsq_int] at ht; exact ht
  exact ⟨hm14, hm49, hm19, htrace, hnonstat, hmass_lim, htrace_lim, by
    have hdiv := htrace_lim.div hmass_lim (by norm_num : (2 : ℝ) ≠ 0)
    rw [show (14 / 3 : ℝ) / 2 = 7 / 3 by norm_num] at hdiv; exact hdiv⟩

/-- **Concrete Discrete-Packet Formal-Degree Bin Multiplicity Evaluation (0 Binders)**. -/
theorem exists_discretePacket_formalDegreeBin_multiplicity_eval :
    let F : Finset ℤ := {0, 1, 2}
    let mult : ℤ → ℕ := fun k ↦ if k = 0 then 2 else if k = 1 then 3 else 5
    let formalDeg : ℤ → ℝ≥0 :=
      fun k ↦ if k = 0 then (3 / 2 : ℝ≥0) else if k = 1 then (5 / 2 : ℝ≥0) else (9 / 2 : ℝ≥0)
    let μ := discretePacketMeasure F mult formalDeg
    let deg : ℤ → ℝ := fun k ↦ (formalDeg k : ℝ)
    let count₁₃ := ∑ π ∈ F with 1 ≤ deg π ∧ deg π < 3, (mult π : ℝ)
    let count₃₆ := ∑ π ∈ F with 3 ≤ deg π ∧ deg π < 6, (mult π : ℝ)
    formalDegreeBinPlancherelMass μ deg 1 3 = 21 / 2 ∧
      formalDegreeBinPlancherelMass μ deg 3 6 = 45 / 2 ∧
      formalDegreeBinPlancherelMass μ deg 1 6 = 33 ∧
      count₁₃ = 5 ∧ count₃₆ = 5 ∧
      formalDegreeBinPlancherelMass μ deg 1 3 / 3 ≤ count₁₃ ∧
      count₁₃ ≤ formalDegreeBinPlancherelMass μ deg 1 3 / 1 ∧
      formalDegreeBinPlancherelMass μ deg 3 6 / 6 ≤ count₃₆ ∧
      count₃₆ ≤ formalDegreeBinPlancherelMass μ deg 3 6 / 3 := by
  intro F mult formalDeg μ deg count₁₃ count₃₆
  have hfilt13 : (F.filter fun π ↦ 1 ≤ deg π ∧ deg π < 3) = {0, 1} := Finset.ext fun x ↦ by
    simp only [F, deg, formalDeg, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _, h2⟩ ↦ by
        rcases hx with rfl | rfl | rfl <;> first | (norm_num; done) | norm_num at h2,
      by rintro (rfl | rfl) <;> norm_num⟩
  have hfilt36 : (F.filter fun π ↦ 3 ≤ deg π ∧ deg π < 6) = {2} := Finset.ext fun x ↦ by
    simp only [F, deg, formalDeg, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h1, _⟩ ↦ by
        rcases hx with rfl | rfl | rfl <;> first | (norm_num; done) | norm_num at h1,
      by rintro rfl; norm_num⟩
  have hb13 := formalDegreeBin_multiplicity_bounds_discretePacketMeasure F mult formalDeg
    (a := 1) (b := 3) (by norm_num) (by norm_num)
  have hb36 := formalDegreeBin_multiplicity_bounds_discretePacketMeasure F mult formalDeg
    (a := 3) (b := 6) (by norm_num) (by norm_num)
  have h13 : formalDegreeBinPlancherelMass μ deg 1 3 = 21 / 2 := by
    rw [formalDegreeBinPlancherelMass_discretePacketMeasure, hfilt13,
      Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]; norm_num [mult, formalDeg]
  have h36 : formalDegreeBinPlancherelMass μ deg 3 6 = 45 / 2 := by
    rw [formalDegreeBinPlancherelMass_discretePacketMeasure, hfilt36, Finset.sum_singleton]
    norm_num [mult, formalDeg]
  have h16 : formalDegreeBinPlancherelMass μ deg 1 6 = 33 := by
    rw [formalDegreeBinPlancherelMass_discretePacketMeasure,
      Finset.filter_true_of_mem fun x hx ↦ by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num [formalDeg]]
    simp [F, mult, formalDeg]; norm_num
  exact ⟨h13, h36, h16,
    by change ∑ π ∈ F.filter _, _ = 5
       rw [hfilt13, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]; norm_num [mult],
    by change ∑ π ∈ F.filter _, _ = 5; rw [hfilt36, Finset.sum_singleton]; norm_num [mult],
    hb13.1, hb13.2, hb36.1, hb36.2⟩

/-- **Drop-One Sharpness 1 (Necessity of Null Endpoint Preimages)**: `μ_Pl = δ₁` on `[1, 2)`. -/
theorem not_formalDegreeBin_asymptotic_of_endpoint_atom :
    let μ_Pl : Measure ℝ := Measure.dirac 1
    let B : Set ℝ := formalDegreeBin id 1 2
    let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (1 - 1 / ((n : ℝ) + 1))
    let tail : ℕ → CompactlySupportedContinuousMap ℝ ℝ → ℝ :=
      fun n φ ↦ φ (1 - 1 / ((n : ℝ) + 1)) - φ 1
    μ_Pl (id ⁻¹' {1}) = 1 ∧ ¬ IsContinuitySet μ_Pl B ∧
      IsSandwichDense (compactlySupportedToFun ℝ) μ_Pl ∧
      (∀ n, SatisfiesAnisotropicTraceFormula (compactlySupportedToFun ℝ) μ_Pl (ν n)
        1 (∅ : Finset Empty) Empty.elim Empty.elim (tail n)) ∧
      (∀ φ : CompactlySupportedContinuousMap ℝ ℝ, Tendsto (fun n ↦
        orbitalTruncationError (∅ : Finset Empty) Empty.elim Empty.elim (tail n) φ) atTop (𝓝 0)) ∧
      formalDegreeBinPlancherelMass μ_Pl id 1 2 = 1 ∧ (∀ n, (ν n).real B = 0) ∧
      ¬ Tendsto (fun n ↦ (ν n).real B) atTop (𝓝 (formalDegreeBinPlancherelMass μ_Pl id 1 2)) := by
  intro μ_Pl B ν tail
  have hmass : formalDegreeBinPlancherelMass μ_Pl id 1 2 = 1 := by
    rw [formalDegreeBinPlancherelMass, Measure.real,
      show formalDegreeBin id (1 : ℝ) 2 = Set.Ico 1 2 from rfl,
      Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Ico (1 : ℝ) 2 by norm_num), Pi.one_apply,
      ENNReal.toReal_one]
  have hν_zero : ∀ n, (ν n).real B = 0 := fun n ↦ by
    have hnot : (1 : ℝ) - 1 / ((n : ℝ) + 1) ∉ Set.Ico (1 : ℝ) 2 := fun hm ↦
      by linarith [hm.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [Measure.real, show B = Set.Ico (1 : ℝ) 2 from rfl, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  refine ⟨by rw [Set.preimage_id, Measure.dirac_apply' _ (measurableSet_singleton 1)]; simp,
    by rw [isContinuitySet_iff, show B = Set.Ico (1 : ℝ) 2 from rfl,
      frontier_Ico (by norm_num : (1 : ℝ) < 2),
      Measure.dirac_apply' _ (Set.toFinite ({1, 2} : Set ℝ)).measurableSet,
      Set.indicator_of_mem (Set.mem_insert (1 : ℝ) {2}), Pi.one_apply]; exact one_ne_zero,
    isSandwichDense_compactlySupported μ_Pl,
    fun _ _ _ ↦ ⟨integrable_dirac (by norm_num), by
      simp only [ν, μ_Pl, tail, truncatedGeometricTrace, truncatedOrbitalSum_empty,
        integral_dirac, compactlySupportedToFun_apply, one_mul, add_zero]; ring⟩,
    fun φ ↦ by
      have hpt : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have ha : Tendsto (fun n : ℕ ↦ |φ (1 - 1 / ((n : ℝ) + 1)) - φ 1|) atTop (𝓝 |φ 1 - φ 1|) :=
        (((φ.toContinuousMap.continuous.tendsto 1).comp hpt).sub_const (φ 1)).abs
      simpa only [sub_self, abs_zero, orbitalTruncationError_empty, tail] using ha,
    hmass, hν_zero, fun ht ↦ zero_ne_one (tendsto_nhds_unique
      (by simp only [hν_zero]; exact tendsto_const_nhds) (hmass ▸ ht))⟩

/-- **Drop-One Sharpness 2 (Necessity of Vanishing Truncated Orbital Integrals)**. -/
theorem not_formalDegreeBin_asymptotic_of_persistent_orbital_error :
    let B : Set ℝ := formalDegreeBin id 0 1
    let ν : ℕ → Measure ℝ := fun _ ↦ (volume : Measure ℝ) + Measure.dirac (1 / 2 : ℝ)
    IsContinuitySet (volume : Measure ℝ) B ∧
      (∀ n, SatisfiesAnisotropicTraceFormula (compactlySupportedToFun ℝ) volume (ν n)
        1 ({0} : Finset (Fin 1)) (fun _ ↦ 1) (fun _ φ ↦ φ (1 / 2)) (fun _ ↦ 0)) ∧
      formalDegreeBinPlancherelMass (volume : Measure ℝ) id 0 1 = 1 ∧ (∀ n, (ν n).real B = 2) ∧
      ¬ Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (formalDegreeBinPlancherelMass (volume : Measure ℝ) id 0 1)) := by
  intro B ν
  have hmass : formalDegreeBinPlancherelMass (volume : Measure ℝ) id 0 1 = 1 := by
    rw [formalDegreeBinPlancherelMass, Measure.real,
      show formalDegreeBin id (0 : ℝ) 1 = Set.Ico 0 1 from rfl, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
  have hν_two : ∀ n, (ν n).real B = 2 := fun _ ↦ by
    rw [Measure.real, show B = Set.Ico (0 : ℝ) 1 from rfl, add_apply, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num), Pi.one_apply,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]; norm_num
  refine ⟨isContinuitySet_formalDegreeBin_of_no_endpoint_atoms continuous_id (by simp) (by simp),
    fun _ φ hφ ↦ ⟨hφ.add_measure (integrable_dirac (by norm_num)), by
      rw [integral_add_measure hφ (integrable_dirac (by norm_num)), integral_dirac]
      simp only [truncatedGeometricTrace, truncatedOrbitalSum, Finset.sum_singleton, one_mul,
        add_zero, compactlySupportedToFun_apply]⟩, hmass, hν_two, fun ht ↦ by
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique
      (by simp only [hν_two]; exact tendsto_const_nhds) (hmass ▸ ht)
    norm_num at h21⟩

/-- **Drop-One Sharpness 3 (Necessity of Vanishing Truncation Tail `tailRemainder`)**. -/
theorem not_formalDegreeBin_asymptotic_of_persistent_tail_remainder :
    let B : Set ℝ := formalDegreeBin id 0 1
    let ν : ℕ → Measure ℝ := fun _ ↦ (volume : Measure ℝ) + Measure.dirac (1 / 2 : ℝ)
    (∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
        truncatedOrbitalSum (∅ : Finset Empty) Empty.elim Empty.elim φ = 0) ∧
      (∀ n, SatisfiesAnisotropicTraceFormula (compactlySupportedToFun ℝ) volume (ν n)
        1 (∅ : Finset Empty) Empty.elim Empty.elim (fun φ ↦ φ (1 / 2))) ∧
      (∀ n, (ν n).real B = 2) ∧
      ¬ Tendsto (fun n ↦ (ν n).real B) atTop
        (𝓝 (formalDegreeBinPlancherelMass (volume : Measure ℝ) id 0 1)) := by
  intro B ν; have hbase := not_formalDegreeBin_asymptotic_of_persistent_orbital_error
  exact ⟨fun _ ↦ truncatedOrbitalSum_empty _ _ _,
    fun _ φ hφ ↦ ⟨hφ.add_measure (integrable_dirac (by norm_num)), by
      rw [integral_add_measure hφ (integrable_dirac (by norm_num)), integral_dirac]
      simp only [truncatedGeometricTrace, truncatedOrbitalSum_empty, one_mul, add_zero,
        compactlySupportedToFun_apply]⟩, hbase.2.2.2.1, hbase.2.2.2.2⟩

/-- **Drop-One Sharpness 4 (Necessity of Continuity of `deg` for Bin Continuity Sets)**. -/
theorem not_isContinuitySet_formalDegreeBin_without_continuous_deg :
    ∃ deg : ℝ → ℝ,
      (volume : Measure ℝ) (deg ⁻¹' {0}) = 0 ∧
      (volume : Measure ℝ) (deg ⁻¹' {1}) = 0 ∧
      frontier (formalDegreeBin deg 0 1) = Set.univ ∧
      ¬ IsContinuitySet (volume : Measure ℝ) (formalDegreeBin deg 0 1) := by
  classical
  let deg : ℝ → ℝ := fun θ ↦ if θ ∈ Set.range ((↑) : ℚ → ℝ) then 1 / 2 else 2
  have hbin : formalDegreeBin deg 0 1 = Set.range ((↑) : ℚ → ℝ) := Set.ext fun x ↦ by
    simp only [mem_formalDegreeBin_iff, deg]; split_ifs with hx
    · exact ⟨fun _ ↦ hx, fun _ ↦ by norm_num⟩
    · exact ⟨fun h ↦ by linarith [h.2], fun h ↦ (hx h).elim⟩
  have hfront : frontier (formalDegreeBin deg 0 1) = Set.univ := by
    have hint : interior (Set.range ((↑) : ℚ → ℝ)) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      let ⟨_, hy_int, hy_irr⟩ := dense_irrational.inter_open_nonempty _ isOpen_interior ⟨x, hx⟩
      hy_irr (interior_subset hy_int)
    rw [frontier, hbin, Rat.denseRange_cast.closure_eq, hint, Set.sdiff_empty]
  refine ⟨deg,
    by rw [show deg ⁻¹' {0} = ∅ from Set.ext fun x ↦ by simp [deg]; split_ifs <;> norm_num,
      measure_empty],
    by rw [show deg ⁻¹' {1} = ∅ from Set.ext fun x ↦ by simp [deg]; split_ifs <;> norm_num,
      measure_empty], hfront,
    by rw [isContinuitySet_iff, hfront, Real.volume_univ]; exact ENNReal.top_ne_zero⟩

/-- **Drop-One Sharpness 5 (Necessity of `0 < a` in Multiplicity Upper Bounds)**. -/
theorem not_multiplicity_upper_bound_at_zero_lower_threshold :
    let F : Finset ℤ := {0}
    let mult : ℤ → ℕ := fun _ ↦ 2
    let formalDeg : ℤ → ℝ≥0 := fun _ ↦ 0
    formalDegreeBinPlancherelMass (discretePacketMeasure F mult formalDeg)
      (fun k ↦ (formalDeg k : ℝ)) 0 1 = 0 ∧
      (∑ π ∈ F with (0 : ℝ) ≤ (formalDeg π : ℝ) ∧ (formalDeg π : ℝ) < 1, (mult π : ℝ)) = 2 := by
  intro F mult formalDeg
  exact ⟨by rw [formalDegreeBinPlancherelMass_discretePacketMeasure]; simp [F, formalDeg],
    by simp [F, formalDeg, mult]⟩

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
end
