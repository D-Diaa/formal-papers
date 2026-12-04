module

public import PaperLib.Topology.Separation.PSpace
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Constructions.Baire.Basic

/-!
# Zero-Set Generation of the Baire $\sigma$-Algebra and Zero-Set Regular Baire Measures

Building on `TauCeti.baire` ($\mathscr{B}^*(X)$) and the zero-set family `TopologicalSpace.zeroSets`
($\mathscr{Z}(X)$), this module develops the cozero-set family `TopologicalSpace.cozeroSets`
($\mathrm{Coz}(X)$), zero-set and cozero-set generation of `TauCeti.baire`, pseudo-metric
Baire--Borel coincidence, trimmed Baire restriction, closed Baire support, and zero-set regular
Baire measures:

- Complement duality and continuous-preimage stability for `TopologicalSpace.zeroSets` and
  `TopologicalSpace.cozeroSets`, together with closed/zero-set and open/cozero-set coincidence on
  pseudo-metric spaces (`TopologicalSpace.mem_zeroSets_of_isClosed`,
  `TopologicalSpace.mem_cozeroSets_of_isOpen`).
- Generation identities `MeasureTheory.generateFrom_zeroSets_eq_baire` and
  `MeasureTheory.generateFrom_cozeroSets_eq_baire`, and pseudo-metric Baire--Borel coincidence
  `MeasureTheory.baire_eq_borel` (`TauCeti.baire Z = borel Z`).
- Trimmed Baire restriction `MeasureTheory.baireMeasureRestrict` ($\nu|_{\mathscr{B}^*(X)}$) of
  measures on spaces with measurable opens, closed support `MeasureTheory.baireMeasureSupport`,
  the regularity mixin `MeasureTheory.IsZeroSetRegularBaireMeasure`, inner zero-set and outer
  cozero-set approximation, Dirac regularity, and nontrivial positive and negative witnesses on
  $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.cozeroSets`, `TopologicalSpace.compl_mem_zeroSets_iff`,
  `TopologicalSpace.compl_mem_cozeroSets_iff`, `TopologicalSpace.isOpen_of_mem_cozeroSets`,
  `TopologicalSpace.preimage_mem_zeroSets_of_continuous`,
  `TopologicalSpace.preimage_mem_cozeroSets_of_continuous`,
  `TopologicalSpace.mem_zeroSets_of_isClosed`, `TopologicalSpace.mem_cozeroSets_of_isOpen`:
  cozero sets, complement bridges, continuous preimages, and pseudo-metric characterizations.
- `MeasureTheory.generateFrom_zeroSets_eq_baire`, `MeasureTheory.generateFrom_cozeroSets_eq_baire`,
  `MeasureTheory.baire_eq_borel`: zero-set and cozero-set generation of `TauCeti.baire` and
  pseudo-metric Baire--Borel coincidence.
- `MeasureTheory.baireMeasureRestrict`, `MeasureTheory.baireMeasureSupport`,
  `MeasureTheory.isClosed_baireMeasureSupport`,
  `MeasureTheory.baireMeasureSupport_baireMeasureRestrict`: trimmed Baire restriction and closed
  Baire support.
- `MeasureTheory.IsZeroSetRegularBaireMeasure`,
  `MeasureTheory.instIsZeroSetRegularBaireMeasureDirac`,
  `MeasureTheory.not_isZeroSetRegularBaireMeasure_baireMeasureRestrict_count`,
  `MeasureTheory.exists_isZeroSetRegularBaireMeasure`,
  `MeasureTheory.exists_not_isZeroSetRegularBaireMeasure`: zero-set regular Baire measures and
  positive and negative witnesses on $\mathbb{R}$.
-/

@[expose] public section

section ZeroAndCozeroSets

open Set ContinuousMap

namespace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Preimage-singleton characterization of membership in `TopologicalSpace.zeroSets`. -/
theorem mem_zeroSets_iff_exists_preimage_singleton {Z : Set X} :
    Z ∈ zeroSets X ↔ ∃ f : C(X, ℝ), Z = f ⁻¹' {0} := by
  rw [mem_zeroSets_iff]
  exact exists_congr fun f ↦ by rw [ContinuousMap.zeroSet_def, eq_comm]

variable (X) in
/-- The family $\mathrm{Coz}(X) := \{\{x \in X \mid f(x) \ne 0\} \mid f \in C(X, \mathbb{R})\}$
of all cozero sets of continuous real-valued functions on $X$. -/
def cozeroSets : Set (Set X) :=
  {U | ∃ f : C(X, ℝ), U = {x | f x ≠ 0}}

variable (X) in
/-- Definitional formula for the cozero-set family `TopologicalSpace.cozeroSets`. -/
lemma cozeroSets_def : cozeroSets X = {U | ∃ f : C(X, ℝ), U = {x | f x ≠ 0}} :=
  rfl

/-- A subset $U \subseteq X$ belongs to `TopologicalSpace.cozeroSets` if and only if
$U = \{x \in X \mid f(x) \ne 0\}$ for some continuous function $f \in C(X, \mathbb{R})$. -/
@[simp, grind =]
theorem mem_cozeroSets_iff {U : Set X} :
    U ∈ cozeroSets X ↔ ∃ f : C(X, ℝ), U = {x | f x ≠ 0} :=
  Iff.rfl

/-- A subset $U \subseteq X$ is a cozero set if and only if its complement $U^c$ is a zero set. -/
theorem compl_mem_zeroSets_iff {U : Set X} : Uᶜ ∈ zeroSets X ↔ U ∈ cozeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton, mem_cozeroSets_iff]
  refine exists_congr fun f ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← compl_compl U, h]
    ext x
    simp
  · rw [h]
    ext x
    simp

/-- A subset $Z \subseteq X$ is a zero set if and only if its complement $Z^c$ is a cozero set. -/
theorem compl_mem_cozeroSets_iff {Z : Set X} : Zᶜ ∈ cozeroSets X ↔ Z ∈ zeroSets X := by
  rw [← compl_mem_zeroSets_iff, compl_compl]

/-- The empty set belongs to `TopologicalSpace.zeroSets`. -/
theorem empty_mem_zeroSets : (∅ : Set X) ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  exact ⟨ContinuousMap.const X 1, by ext x; simp⟩

/-- The whole space belongs to `TopologicalSpace.zeroSets`. -/
theorem univ_mem_zeroSets : (univ : Set X) ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton]
  exact ⟨ContinuousMap.const X 0, by ext x; simp⟩

/-- The empty set belongs to `TopologicalSpace.cozeroSets`. -/
theorem empty_mem_cozeroSets : (∅ : Set X) ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, compl_empty]
  exact univ_mem_zeroSets

/-- The whole space belongs to `TopologicalSpace.cozeroSets`. -/
theorem univ_mem_cozeroSets : (univ : Set X) ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, compl_univ]
  exact empty_mem_zeroSets

/-- Every cozero set in $X$ is open. -/
theorem isOpen_of_mem_cozeroSets {U : Set X} (hU : U ∈ cozeroSets X) : IsOpen U := by
  rw [← isClosed_compl_iff]
  exact isClosed_of_mem_zeroSets (compl_mem_zeroSets_iff.mpr hU)

/-- The preimage of a zero set under a continuous map is a zero set. -/
theorem preimage_mem_zeroSets_of_continuous {f : X → Y} (hf : Continuous f) {Z : Set Y}
    (hZ : Z ∈ zeroSets Y) : f ⁻¹' Z ∈ zeroSets X := by
  rw [mem_zeroSets_iff_exists_preimage_singleton] at hZ ⊢
  rcases hZ with ⟨g, rfl⟩
  exact ⟨g.comp ⟨f, hf⟩, rfl⟩

/-- The preimage of a cozero set under a continuous map is a cozero set. -/
theorem preimage_mem_cozeroSets_of_continuous {f : X → Y} (hf : Continuous f) {U : Set Y}
    (hU : U ∈ cozeroSets Y) : f ⁻¹' U ∈ cozeroSets X := by
  rw [← compl_mem_zeroSets_iff, ← preimage_compl]
  exact preimage_mem_zeroSets_of_continuous hf (compl_mem_zeroSets_iff.mpr hU)

end TopologicalSpace

end ZeroAndCozeroSets

section PseudoMetricZeroSets

open Set ContinuousMap

namespace TopologicalSpace

variable {Z : Type*} [PseudoMetricSpace Z]

/-- In a pseudo-metric space $Z$, every closed subset $F \subseteq Z$ is a zero set. -/
theorem mem_zeroSets_of_isClosed {F : Set Z} (hF : IsClosed F) : F ∈ zeroSets Z := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact empty_mem_zeroSets
  · rw [mem_zeroSets_iff_exists_preimage_singleton]
    refine ⟨⟨fun x ↦ Metric.infDist x F, Metric.continuous_infDist_pt F⟩, ?_⟩
    ext x
    simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk]
    rw [← Metric.mem_closure_iff_infDist_zero hne, hF.closure_eq]

/-- In a pseudo-metric space $Z$, every open subset $U \subseteq Z$ is a cozero set. -/
theorem mem_cozeroSets_of_isOpen {U : Set Z} (hU : IsOpen U) : U ∈ cozeroSets Z :=
  compl_mem_zeroSets_iff.mp (mem_zeroSets_of_isClosed hU.isClosed_compl)

end TopologicalSpace

end PseudoMetricZeroSets

section BaireGenerationAndSupport

open Set ContinuousMap TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X]

/-- Every zero set of $X$ is measurable with respect to `TauCeti.baire X`. -/
theorem measurableSet_baire_of_mem_zeroSets {Z : Set X} (hZ : Z ∈ zeroSets X) :
    MeasurableSet[TauCeti.baire X] Z := by
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hZ
  exact f.measurable_baire (measurableSet_singleton (0 : ℝ))

/-- Every cozero set of $X$ is measurable with respect to `TauCeti.baire X`. -/
theorem measurableSet_baire_of_mem_cozeroSets {U : Set X} (hU : U ∈ cozeroSets X) :
    MeasurableSet[TauCeti.baire X] U := by
  let : MeasurableSpace X := TauCeti.baire X
  rw [← compl_compl U]
  exact (measurableSet_baire_of_mem_zeroSets (compl_mem_zeroSets_iff.mpr hU)).compl

variable (X) in
/-- The $\sigma$-algebra generated by the zero sets $\mathscr{Z}(X)$ coincides with
`TauCeti.baire X`. -/
theorem generateFrom_zeroSets_eq_baire :
    MeasurableSpace.generateFrom (zeroSets X) = TauCeti.baire X := by
  refine le_antisymm
    (MeasurableSpace.generateFrom_le fun _ hZ ↦ measurableSet_baire_of_mem_zeroSets hZ) ?_
  rw [TauCeti.baire_le_iff]
  intro f
  let : MeasurableSpace X := MeasurableSpace.generateFrom (zeroSets X)
  refine Measurable.of_comap_le ?_
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed,
    MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨F, hF, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    (preimage_mem_zeroSets_of_continuous f.continuous (mem_zeroSets_of_isClosed hF))

variable (X) in
/-- The $\sigma$-algebra generated by the cozero sets $\mathrm{Coz}(X)$ coincides with
`TauCeti.baire X`. -/
theorem generateFrom_cozeroSets_eq_baire :
    MeasurableSpace.generateFrom (cozeroSets X) = TauCeti.baire X := by
  refine le_antisymm
    (MeasurableSpace.generateFrom_le fun _ hU ↦ measurableSet_baire_of_mem_cozeroSets hU) ?_
  rw [← generateFrom_zeroSets_eq_baire X]
  refine MeasurableSpace.generateFrom_le fun Z hZ ↦ ?_
  let : MeasurableSpace X := MeasurableSpace.generateFrom (cozeroSets X)
  rw [← compl_compl Z]
  exact (MeasurableSpace.measurableSet_generateFrom (compl_mem_cozeroSets_iff.mpr hZ)).compl

/-- The Baire support $\mathrm{supp}_{\mathrm{Baire}}(\mu)$ of a Baire measure $\mu$ on $X$,
consisting of all points $x \in X$ every cozero neighborhood of which has positive $\mu$-measure. -/
def baireMeasureSupport (μ : @Measure X (TauCeti.baire X)) : Set X :=
  {x : X | ∀ U ∈ cozeroSets X, x ∈ U → 0 < μ U}

/-- Definitional formula for `MeasureTheory.baireMeasureSupport`. -/
lemma baireMeasureSupport_def (μ : @Measure X (TauCeti.baire X)) :
    baireMeasureSupport μ = {x : X | ∀ U ∈ cozeroSets X, x ∈ U → 0 < μ U} :=
  rfl

/-- A point $x \in X$ belongs to `MeasureTheory.baireMeasureSupport` of $\mu$ if and only if
every cozero neighborhood of $x$ has positive $\mu$-measure. -/
@[simp, grind =]
theorem mem_baireMeasureSupport_iff {μ : @Measure X (TauCeti.baire X)} {x : X} :
    x ∈ baireMeasureSupport μ ↔ ∀ U ∈ cozeroSets X, x ∈ U → 0 < μ U :=
  Iff.rfl

/-- The Baire support $\mathrm{supp}_{\mathrm{Baire}}(\mu)$ of any Baire measure $\mu$ is closed. -/
theorem isClosed_baireMeasureSupport (μ : @Measure X (TauCeti.baire X)) :
    IsClosed (baireMeasureSupport μ) := by
  have h_eq : baireMeasureSupport μ = (⋃₀ {U : Set X | U ∈ cozeroSets X ∧ μ U = 0})ᶜ := by
    ext x
    simp only [baireMeasureSupport, pos_iff_ne_zero, mem_ofPred_eq, mem_compl_iff, mem_sUnion,
      not_exists, not_and]
    exact ⟨fun h U hU hxU ↦ h U hU.1 hxU hU.2, fun h U hU hxU h0 ↦ h U ⟨hU, h0⟩ hxU⟩
  rw [h_eq, isClosed_compl_iff]
  exact isOpen_sUnion fun _ hU ↦ isOpen_of_mem_cozeroSets hU.1

/-- A Baire measure $\mu$ on $X$ is *zero-set regular* if every Baire-measurable set
$B \in \mathscr{B}^*(X)$ can be sandwiched between a zero set $Z \in \mathscr{Z}(X)$ and a cozero
set $U \in \mathrm{Coz}(X)$ with $\mu(U \setminus Z) \le \varepsilon$ for any $\varepsilon > 0$. -/
class IsZeroSetRegularBaireMeasure (μ : @Measure X (TauCeti.baire X)) : Prop where
  /-- Every Baire-measurable set admits inner zero-set and outer cozero-set approximations within
  any positive measure tolerance $\varepsilon > 0$. -/
  exists_zeroSet_cozeroSet_measure_diff_le :
    ∀ B : Set X, MeasurableSet[TauCeti.baire X] B →
      ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Z ∈ zeroSets X, ∃ U ∈ cozeroSets X, Z ⊆ B ∧ B ⊆ U ∧ μ (U \ Z) ≤ ε

/-- Characterization of `MeasureTheory.IsZeroSetRegularBaireMeasure` by inner zero-set and outer
cozero-set approximation within arbitrary positive tolerance $\varepsilon > 0$. -/
@[simp, grind =]
theorem isZeroSetRegularBaireMeasure_iff {μ : @Measure X (TauCeti.baire X)} :
    IsZeroSetRegularBaireMeasure μ ↔
      ∀ B : Set X, MeasurableSet[TauCeti.baire X] B →
        ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ Z ∈ zeroSets X, ∃ U ∈ cozeroSets X, Z ⊆ B ∧ B ⊆ U ∧ μ (U \ Z) ≤ ε :=
  ⟨fun h ↦ h.exists_zeroSet_cozeroSet_measure_diff_le, fun h ↦ ⟨h⟩⟩

/-- Inner approximation by zero sets for a zero-set regular Baire measure. -/
theorem IsZeroSetRegularBaireMeasure.exists_zeroSet_subset_measure_diff_le
    {μ : @Measure X (TauCeti.baire X)} (hμ : IsZeroSetRegularBaireMeasure μ)
    {B : Set X} (hB : MeasurableSet[TauCeti.baire X] B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Z ∈ zeroSets X, Z ⊆ B ∧ μ (B \ Z) ≤ ε := by
  let : MeasurableSpace X := TauCeti.baire X
  obtain ⟨Z, hZ, _, -, hZB, hBU, hle⟩ := hμ.exists_zeroSet_cozeroSet_measure_diff_le B hB ε hε
  exact ⟨Z, hZ, hZB, (measure_mono (sdiff_subset_sdiff hBU Subset.rfl)).trans hle⟩

/-- Outer approximation by cozero sets for a zero-set regular Baire measure. -/
theorem IsZeroSetRegularBaireMeasure.exists_cozeroSet_superset_measure_diff_le
    {μ : @Measure X (TauCeti.baire X)} (hμ : IsZeroSetRegularBaireMeasure μ)
    {B : Set X} (hB : MeasurableSet[TauCeti.baire X] B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U ∈ cozeroSets X, B ⊆ U ∧ μ (U \ B) ≤ ε := by
  let : MeasurableSpace X := TauCeti.baire X
  obtain ⟨_, -, U, hU, hZB, hBU, hle⟩ := hμ.exists_zeroSet_cozeroSet_measure_diff_le B hB ε hε
  exact ⟨U, hU, hBU, (measure_mono (sdiff_subset_sdiff Subset.rfl hZB)).trans hle⟩

/-- Whenever $\{x\} \in \mathscr{Z}(X)$, the Dirac Baire measure $\delta_x$ is zero-set regular. -/
theorem isZeroSetRegularBaireMeasure_dirac_of_singleton_mem_zeroSets {x : X}
    (hx : ({x} : Set X) ∈ zeroSets X) :
    IsZeroSetRegularBaireMeasure (@Measure.dirac X (TauCeti.baire X) x) where
  exists_zeroSet_cozeroSet_measure_diff_le B _ _ _ := by
    let : MeasurableSpace X := TauCeti.baire X
    by_cases hxB : x ∈ B
    · refine ⟨{x}, hx, univ, univ_mem_cozeroSets, singleton_subset_iff.mpr hxB, subset_univ B, ?_⟩
      have h_meas : MeasurableSet ((univ : Set X) \ {x}) :=
        MeasurableSet.univ.diff (measurableSet_baire_of_mem_zeroSets hx)
      rw [Measure.dirac_apply' x h_meas, indicator_of_notMem (by simp)]
      exact bot_le
    · refine ⟨∅, empty_mem_zeroSets, {x}ᶜ, compl_mem_cozeroSets_iff.mpr hx,
        empty_subset B, subset_compl_singleton_iff.mpr hxB, ?_⟩
      have h_meas : MeasurableSet (({x}ᶜ : Set X) \ ∅) := by
        rw [sdiff_empty]
        exact (measurableSet_baire_of_mem_zeroSets hx).compl
      rw [Measure.dirac_apply' x h_meas, indicator_of_notMem (by simp)]
      exact bot_le

end MeasureTheory

end BaireGenerationAndSupport

section BaireMeasureRestrict

open Set ContinuousMap TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The restriction $\nu|_{\mathscr{B}^*(X)}$ of a measure $\nu$ on a space with measurable open
sets to `TauCeti.baire X`. -/
noncomputable def baireMeasureRestrict (ν : Measure X) : @Measure X (TauCeti.baire X) :=
  ν.trim (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le)

/-- Definitional formula for `MeasureTheory.baireMeasureRestrict`. -/
lemma baireMeasureRestrict_def (ν : Measure X) :
    baireMeasureRestrict ν =
      ν.trim (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le) :=
  rfl

/-- On any Baire-measurable subset $s \in \mathscr{B}^*(X)$, `baireMeasureRestrict ν s` agrees
with $\nu(s)$. -/
@[simp, grind =]
theorem baireMeasureRestrict_apply (ν : Measure X) {s : Set X}
    (hs : MeasurableSet[TauCeti.baire X] s) :
    baireMeasureRestrict ν s = ν s :=
  trim_measurableSet_eq (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le) hs

/-- On arbitrary subsets $s \subseteq X$, $\nu(s) \le \nu|_{\mathscr{B}^*(X)}(s)$. -/
theorem le_baireMeasureRestrict_apply (ν : Measure X) (s : Set X) :
    ν s ≤ baireMeasureRestrict ν s :=
  le_trim (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le)

/-- The Baire restriction of the zero measure is the zero Baire measure. -/
@[simp, grind =]
theorem baireMeasureRestrict_zero :
    baireMeasureRestrict (0 : Measure X) = (0 : @Measure X (TauCeti.baire X)) := by
  simp [baireMeasureRestrict]

/-- Baire restriction is additive in the ambient measure. -/
@[simp, grind =]
theorem baireMeasureRestrict_add (μ ν : Measure X) :
    baireMeasureRestrict (μ + ν) = baireMeasureRestrict μ + baireMeasureRestrict ν :=
  trim_add (TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le)

/-- Baire restriction commutes with scalar multiplication by `ℝ≥0∞`. -/
@[simp, grind =]
theorem baireMeasureRestrict_smul (c : ℝ≥0∞) (ν : Measure X) :
    baireMeasureRestrict (c • ν) = c • baireMeasureRestrict ν :=
  @Measure.ext X (TauCeti.baire X) _ _ fun s hs ↦ by
    rw [baireMeasureRestrict_apply (c • ν) hs, _root_.smul_apply,
      ← baireMeasureRestrict_apply ν hs]
    rfl

/-- Restricting a finite measure $\nu$ to `TauCeti.baire X` produces a finite Baire measure. -/
theorem isFiniteMeasure_baireMeasureRestrict (ν : Measure X) [IsFiniteMeasure ν] :
    @IsFiniteMeasure X (TauCeti.baire X) (baireMeasureRestrict ν) :=
  @IsFiniteMeasure.mk X (TauCeti.baire X) (baireMeasureRestrict ν) (by
    rw [baireMeasureRestrict_apply ν (@MeasurableSet.univ X (TauCeti.baire X))]
    exact measure_lt_top ν univ)

/-- Restricting a probability measure $\nu$ to `TauCeti.baire X` produces a Baire probability
measure. -/
theorem isProbabilityMeasure_baireMeasureRestrict (ν : Measure X) [IsProbabilityMeasure ν] :
    @IsProbabilityMeasure X (TauCeti.baire X) (baireMeasureRestrict ν) :=
  @IsProbabilityMeasure.mk X (TauCeti.baire X) (baireMeasureRestrict ν) (by
    rw [baireMeasureRestrict_apply ν (@MeasurableSet.univ X (TauCeti.baire X))]
    exact measure_univ)

/-- The Baire restriction of the Dirac measure $\delta_x$ is the Baire Dirac measure at $x$. -/
@[simp, grind =]
theorem baireMeasureRestrict_dirac (x : X) :
    baireMeasureRestrict (Measure.dirac x) = @Measure.dirac X (TauCeti.baire X) x := by
  refine @Measure.ext X (TauCeti.baire X) _ _ fun s hs ↦ ?_
  rw [baireMeasureRestrict_apply (Measure.dirac x) hs,
    Measure.dirac_apply' x ((TauCeti.baire_le_borel.trans OpensMeasurableSpace.borel_le) s hs),
    @Measure.dirac_apply' X (TauCeti.baire X) s x hs]

/-- For any measure $\nu$ on a space with measurable open sets, the Baire support of
`baireMeasureRestrict ν` is characterized directly by $\nu(U) > 0$ on cozero neighborhoods. -/
theorem baireMeasureSupport_baireMeasureRestrict (ν : Measure X) :
    baireMeasureSupport (baireMeasureRestrict ν) =
      {x : X | ∀ U ∈ cozeroSets X, x ∈ U → 0 < ν U} := by
  ext x
  simp only [mem_baireMeasureSupport_iff, mem_ofPred_eq]
  refine forall₂_congr fun U hU ↦ imp_congr_right fun _ ↦ ?_
  rw [baireMeasureRestrict_apply ν (measurableSet_baire_of_mem_cozeroSets hU)]

end MeasureTheory

end BaireMeasureRestrict

section MetricBaire

open Set ContinuousMap TopologicalSpace

namespace MeasureTheory

/-- On any pseudo-metric space $Z$, the Baire $\sigma$-algebra `TauCeti.baire Z` coincides with
the Borel $\sigma$-algebra `borel Z`. -/
theorem baire_eq_borel (Z : Type*) [PseudoMetricSpace Z] :
    TauCeti.baire Z = borel Z := by
  refine le_antisymm TauCeti.baire_le_borel ?_
  rw [borel_eq_generateFrom_isClosed]
  exact MeasurableSpace.generateFrom_le fun _ hF ↦
    measurableSet_baire_of_mem_zeroSets (mem_zeroSets_of_isClosed hF)

/-- On any metric space $Z$, every Dirac Baire measure $\delta_x$ is zero-set regular. -/
instance instIsZeroSetRegularBaireMeasureDirac {Z : Type*} [MetricSpace Z] (x : Z) :
    IsZeroSetRegularBaireMeasure (@Measure.dirac Z (TauCeti.baire Z) x) :=
  isZeroSetRegularBaireMeasure_dirac_of_singleton_mem_zeroSets
    (mem_zeroSets_of_isClosed isClosed_singleton)

/-- On $\mathbb{R}$, the Baire restriction of counting measure `MeasureTheory.Measure.count` is not
zero-set regular, because every cozero neighborhood of $0$ contains an infinite punctured
interval. -/
theorem not_isZeroSetRegularBaireMeasure_baireMeasureRestrict_count :
    ¬ IsZeroSetRegularBaireMeasure (baireMeasureRestrict (Measure.count : Measure ℝ)) := by
  intro hreg
  have h0_zero : ({(0 : ℝ)} : Set ℝ) ∈ zeroSets ℝ := mem_zeroSets_of_isClosed isClosed_singleton
  have h0_meas : MeasurableSet[TauCeti.baire ℝ] ({(0 : ℝ)} : Set ℝ) :=
    measurableSet_baire_of_mem_zeroSets h0_zero
  obtain ⟨Z, hZ, U, hU, hZ0, h0U, hle⟩ :=
    hreg.exists_zeroSet_cozeroSet_measure_diff_le {0} h0_meas 1 one_pos
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_of_mem_cozeroSets hU) 0 (h0U (mem_singleton 0))
  have hinf : (U \ Z).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ δ / (n + 2 : ℝ))
      (fun m n hmn ↦ ?_) (fun n ↦ ?_)
    · have hpos_m : (0 : ℝ) < m + 2 := by positivity
      have hpos_n : (0 : ℝ) < n + 2 := by positivity
      have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have hdiv := (div_eq_div_iff hpos_m.ne' hpos_n.ne').mp hmn
        nlinarith
      exact Nat.cast_injective (add_right_cancel heq)
    · have hge : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < δ / (n + 2 : ℝ) := by positivity
      have hlt : δ / (n + 2 : ℝ) < δ := div_lt_self hδ hge
      have hmem_ball : δ / (n + 2 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
        exact hlt
      exact ⟨hball hmem_ball, fun hyZ ↦ hpos.ne' (mem_singleton_iff.mp (hZ0 hyZ))⟩
  have hUZ_meas : MeasurableSet[TauCeti.baire ℝ] (U \ Z) := by
    let : MeasurableSpace ℝ := TauCeti.baire ℝ
    exact (measurableSet_baire_of_mem_cozeroSets hU).diff (measurableSet_baire_of_mem_zeroSets hZ)
  rw [baireMeasureRestrict_apply Measure.count hUZ_meas, Measure.count_apply_infinite hinf] at hle
  exact ENNReal.one_ne_top (top_unique hle)

/-- Positive non-vacuity witness for `MeasureTheory.IsZeroSetRegularBaireMeasure` on a nontrivial
topological probability space. -/
theorem exists_isZeroSetRegularBaireMeasure :
    ∃ (X : Type) (_ : Nontrivial X) (t : TopologicalSpace X)
      (μ : @Measure X (@TauCeti.baire X t))
      (_ : @IsProbabilityMeasure X (@TauCeti.baire X t) μ),
      @IsZeroSetRegularBaireMeasure X t μ :=
  ⟨ℝ, inferInstance, inferInstance, baireMeasureRestrict (Measure.dirac (0 : ℝ)),
    isProbabilityMeasure_baireMeasureRestrict (Measure.dirac (0 : ℝ)),
    (baireMeasureRestrict_dirac (0 : ℝ)).symm ▸ instIsZeroSetRegularBaireMeasureDirac (0 : ℝ)⟩

/-- Negative non-tautology witness for `MeasureTheory.IsZeroSetRegularBaireMeasure` on a nontrivial
topological space. -/
theorem exists_not_isZeroSetRegularBaireMeasure :
    ∃ (X : Type) (_ : Nontrivial X) (t : TopologicalSpace X)
      (μ : @Measure X (@TauCeti.baire X t)),
      ¬ @IsZeroSetRegularBaireMeasure X t μ :=
  ⟨ℝ, inferInstance, inferInstance, baireMeasureRestrict (Measure.count : Measure ℝ),
    not_isZeroSetRegularBaireMeasure_baireMeasureRestrict_count⟩

end MeasureTheory

end MetricBaire
