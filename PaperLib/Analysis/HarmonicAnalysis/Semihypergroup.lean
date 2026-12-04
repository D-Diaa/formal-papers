module

public import PaperLib.MeasureTheory.Measure.ConeTopology
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Sets.VietorisTopology

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.PartitionOfUnity
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Semihypergroups and Hypergroups on Locally Compact Hausdorff Spaces

Let $K$ be a locally compact Hausdorff space equipped with its Borel $\sigma$-algebra, and let
$M^+(K)$ (`MeasureTheory.ConeMeasure K`) denote the cone of regular finite Borel measures on $K$
equipped with Jewett's cone topology. Following R. I. Jewett (*Spaces with an abstract convolution
of measures*, Adv. Math. 18 (1975), 1–101), this module formalizes abstract measure convolutions,
left/right/semitopological semihypergroups, semihypergroups (axioms (A1)–(A4)), topological and
semihypergroup involutions (axiom (A5)), and hypergroups (axiom (A6)), together with subset
convolution, subsemihypergroups, subhypergroups, the hypergroup center characterization, and
canonical constructions from locally compact Hausdorff topological semigroups and groups.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `HarmonicAnalysis.PositiveContinuous`: $\mathbb{R}_{\ge 0}$-bilinear, jointly continuous maps
  $M^+(X) \times M^+(Y) \to M^+(Z)$ in Jewett's cone topology.
- `HarmonicAnalysis.ConeConv`, `HarmonicAnalysis.LeftTopologicalSemihypergroup`,
  `HarmonicAnalysis.RightTopologicalSemihypergroup`,
  `HarmonicAnalysis.SemitopologicalSemihypergroup`, `HarmonicAnalysis.Semihypergroup`:
  associative $\mathbb{R}_{\ge 0}$-bilinear convolution on `ConeMeasure K`, axioms (A1)–(A4), and
  multiplicative total mass `HarmonicAnalysis.Semihypergroup.mass_conv`.
- `HarmonicAnalysis.IsCommutative`, `HarmonicAnalysis.HasIdentity`,
  `HarmonicAnalysis.TopologicalInvolution`, `HarmonicAnalysis.invMeasure`,
  `HarmonicAnalysis.SemihypergroupInvolution`: commutativity, uniqueness and unit laws for the
  identity, continuous involution pushforward, and axiom (A5).
- `HarmonicAnalysis.Hypergroup`: locally compact Hausdorff hypergroups satisfying axiom (A6)
  ($e \in \mathrm{supp}(\delta_x * \delta_y) \iff x = y^-$).
- `HarmonicAnalysis.subsetConv`, `HarmonicAnalysis.IsSubsemihypergroup`,
  `HarmonicAnalysis.IsSubhypergroup`, `HarmonicAnalysis.semihypergroupCenter`,
  `HarmonicAnalysis.mem_semihypergroupCenter_iff_hypergroup`: subset convolution, subobjects, and
  Jewett's characterization of the center of a hypergroup.
- `HarmonicAnalysis.coneConvOfTopologicalSemigroup`,
  `HarmonicAnalysis.semihypergroupOfTopologicalSemigroup`,
  `HarmonicAnalysis.hypergroupOfTopologicalGroup`, `HarmonicAnalysis.hypergroupPUnit`: canonical
  constructions from topological semigroups and groups and the trivial `PUnit` hypergroup.
-/
@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal

namespace HarmonicAnalysis
/-! ### Part 1: Positive Continuous Bilinear Maps on Measure Cones -/

section PositiveContinuous
variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
/-- A map $M^+(X) \times M^+(Y) \to M^+(Z)$ is *positive continuous* in Jewett's sense if it is
$\mathbb{R}_{\ge 0}$-bilinear and jointly continuous for Jewett's cone topology. -/
structure PositiveContinuous (conv : ConeMeasure X → ConeMeasure Y → ConeMeasure Z) : Prop where
  /-- Left additivity. -/
  map_add_left : ∀ (μ₁ μ₂ : ConeMeasure X) (ν : ConeMeasure Y),
    conv (μ₁ + μ₂) ν = conv μ₁ ν + conv μ₂ ν
  /-- Right additivity. -/
  map_add_right : ∀ (μ : ConeMeasure X) (ν₁ ν₂ : ConeMeasure Y),
    conv μ (ν₁ + ν₂) = conv μ ν₁ + conv μ ν₂
  /-- Left $\mathbb{R}_{\ge 0}$-homogeneity. -/
  map_smul_left : ∀ (c : ℝ≥0) (μ : ConeMeasure X) (ν : ConeMeasure Y),
    conv (c • μ) ν = c • conv μ ν
  /-- Right $\mathbb{R}_{\ge 0}$-homogeneity. -/
  map_smul_right : ∀ (c : ℝ≥0) (μ : ConeMeasure X) (ν : ConeMeasure Y),
    conv μ (c • ν) = c • conv μ ν
  /-- Joint continuity in Jewett's cone topology. -/
  continuous : Continuous (fun p : ConeMeasure X × ConeMeasure Y ↦ conv p.1 p.2)
/-- Characterization of `PositiveContinuous` as a conjunction of bilinearity and joint
continuity. -/
theorem positiveContinuous_iff (conv : ConeMeasure X → ConeMeasure Y → ConeMeasure Z) :
    PositiveContinuous conv ↔
      (∀ (μ₁ μ₂ : ConeMeasure X) (ν : ConeMeasure Y), conv (μ₁ + μ₂) ν = conv μ₁ ν + conv μ₂ ν) ∧
      (∀ (μ : ConeMeasure X) (ν₁ ν₂ : ConeMeasure Y), conv μ (ν₁ + ν₂) = conv μ ν₁ + conv μ ν₂) ∧
      (∀ (c : ℝ≥0) (μ : ConeMeasure X) (ν : ConeMeasure Y), conv (c • μ) ν = c • conv μ ν) ∧
      (∀ (c : ℝ≥0) (μ : ConeMeasure X) (ν : ConeMeasure Y), conv μ (c • ν) = c • conv μ ν) ∧
      Continuous (fun p : ConeMeasure X × ConeMeasure Y ↦ conv p.1 p.2) :=
  ⟨fun h ↦ ⟨h.map_add_left, h.map_add_right, h.map_smul_left, h.map_smul_right, h.continuous⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace PositiveContinuous
variable {conv : ConeMeasure X → ConeMeasure Y → ConeMeasure Z} (h : PositiveContinuous conv)
include h
/-- A positive continuous map sends zero in the left slot to zero. -/
theorem map_zero_left (ν : ConeMeasure Y) : conv 0 ν = 0 := by simpa using h.map_smul_left 0 0 ν
/-- A positive continuous map sends zero in the right slot to zero. -/
theorem map_zero_right (μ : ConeMeasure X) : conv μ 0 = 0 := by simpa using h.map_smul_right 0 μ 0
/-- Separate continuity in the left argument. -/
theorem continuous_left (ν : ConeMeasure Y) : Continuous (fun μ ↦ conv μ ν) :=
  h.continuous.comp (continuous_id.prodMk continuous_const)
/-- Separate continuity in the right argument. -/
theorem continuous_right (μ : ConeMeasure X) : Continuous (fun ν ↦ conv μ ν) :=
  h.continuous.comp (continuous_const.prodMk continuous_id)
end PositiveContinuous
end PositiveContinuous
/-! ### Part 2: Abstract Convolutions and Semihypergroups -/

section Semihypergroup
/-- An associative $\mathbb{R}_{\ge 0}$-bilinear convolution on `ConeMeasure K`. -/
class ConeConv (K : Type*) [TopologicalSpace K] [MeasurableSpace K] where
  /-- Convolution of two regular finite Borel measures on $K$. -/
  conv : ConeMeasure K → ConeMeasure K → ConeMeasure K
  /-- Left additivity of convolution. -/
  conv_add_left : ∀ μ₁ μ₂ ν : ConeMeasure K, conv (μ₁ + μ₂) ν = conv μ₁ ν + conv μ₂ ν
  /-- Right additivity of convolution. -/
  conv_add_right : ∀ μ ν₁ ν₂ : ConeMeasure K, conv μ (ν₁ + ν₂) = conv μ ν₁ + conv μ ν₂
  /-- Left $\mathbb{R}_{\ge 0}$-homogeneity of convolution. -/
  conv_smul_left : ∀ (c : ℝ≥0) (μ ν : ConeMeasure K), conv (c • μ) ν = c • conv μ ν
  /-- Right $\mathbb{R}_{\ge 0}$-homogeneity of convolution. -/
  conv_smul_right : ∀ (c : ℝ≥0) (μ ν : ConeMeasure K), conv μ (c • ν) = c • conv μ ν
  /-- Associativity of convolution (axiom (A1)). -/
  conv_assoc : ∀ μ ν ρ : ConeMeasure K, conv (conv μ ν) ρ = conv μ (conv ν ρ)
/-- Scoped notation for abstract convolution of measures in `HarmonicAnalysis`. -/
scoped[HarmonicAnalysis] infixl:70 " ⋆ " => ConeConv.conv

section ConeConvBasic
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [ConeConv K]
@[simp]
theorem conv_zero_left (ν : ConeMeasure K) : ConeConv.conv 0 ν = 0 := by
  simpa using ConeConv.conv_smul_left 0 0 ν
@[simp]
theorem conv_zero_right (μ : ConeMeasure K) : ConeConv.conv μ 0 = 0 := by
  simpa using ConeConv.conv_smul_right 0 μ 0
@[simp]
theorem conv_finsetSum_left {ι : Type*} (s : Finset ι) (μ : ι → ConeMeasure K)
    (ν : ConeMeasure K) :
    ConeConv.conv (∑ i ∈ s, μ i) ν = ∑ i ∈ s, ConeConv.conv (μ i) ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ConeConv.conv_add_left, ih]
@[simp]
theorem conv_finsetSum_right {ι : Type*} (μ : ConeMeasure K) (s : Finset ι)
    (ν : ι → ConeMeasure K) :
    ConeConv.conv μ (∑ i ∈ s, ν i) = ∑ i ∈ s, ConeConv.conv μ (ν i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ConeConv.conv_add_right, ih]
end ConeConvBasic
/-- A left topological semihypergroup: an associative $\mathbb{R}_{\ge 0}$-bilinear convolution on
a locally compact Hausdorff Borel space $K$ that is continuous in the right factor (axiom
(A2')). -/
class LeftTopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] extends ConeConv K where
  /-- Left translation $\mu \mapsto \omega * \mu$ is continuous for every $\omega \in M^+(K)$. -/
  continuous_conv_left : ∀ ω : ConeMeasure K, Continuous (fun μ ↦ ConeConv.conv ω μ)
/-- A right topological semihypergroup: an associative $\mathbb{R}_{\ge 0}$-bilinear convolution on
a locally compact Hausdorff Borel space $K$ that is continuous in the left factor (axiom
(A2'')). -/
class RightTopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] extends ConeConv K where
  /-- Right translation $\mu \mapsto \mu * \omega$ is continuous for every $\omega \in M^+(K)$. -/
  continuous_conv_right : ∀ ω : ConeMeasure K, Continuous (fun μ ↦ ConeConv.conv μ ω)
/-- A semitopological semihypergroup: both left and right translations are continuous in Jewett's
cone topology. -/
class SemitopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    extends LeftTopologicalSemihypergroup K, RightTopologicalSemihypergroup K
/-- Jewett's semihypergroup on a locally compact Hausdorff Borel space $K$: an associative
$\mathbb{R}_{\ge 0}$-bilinear convolution on $M^+(K)$ that is jointly continuous (A2), maps pairs
of Dirac masses to compactly supported probability measures (A3), and has Vietoris-continuous
Dirac convolution supports $(x, y) \mapsto \mathrm{supp}(\delta_x * \delta_y)$ (A4). -/
class Semihypergroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] extends ConeConv K where
  /-- Joint continuity of convolution in Jewett's cone topology (axiom (A2)). -/
  continuous_conv : Continuous (fun p : ConeMeasure K × ConeMeasure K ↦ ConeConv.conv p.1 p.2)
  /-- Convolution of two Dirac masses is a probability measure (axiom (A3), part 1). -/
  dirac_conv_mem_probSet : ∀ x y : K,
    ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) ∈ ConeMeasure.probSet
  /-- Convolution of two Dirac masses has compact support (axiom (A3), part 2). -/
  isCompact_support_dirac_conv : ∀ x y : K,
    IsCompact (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support
  /-- The map $(x, y) \mapsto \mathrm{supp}(\delta_x * \delta_y)$ is continuous into
  `TopologicalSpace.Compacts K` equipped with the Vietoris topology (axiom (A4)). -/
  continuous_support_dirac_conv : ∀ h : ∀ x y : K,
      IsCompact (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support,
    Continuous (fun p : K × K ↦
      (⟨(ConeConv.conv (ConeMeasure.dirac p.1) (ConeMeasure.dirac p.2) : Measure K).support,
        h p.1 p.2⟩ : TopologicalSpace.Compacts K))
/-- Every semihypergroup is a semitopological semihypergroup. -/
instance (priority := 100) Semihypergroup.toSemitopologicalSemihypergroup
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Semihypergroup K] :
    SemitopologicalSemihypergroup K where
  continuous_conv_left _ :=
    Semihypergroup.continuous_conv.comp (continuous_const.prodMk continuous_id)
  continuous_conv_right _ :=
    Semihypergroup.continuous_conv.comp (continuous_id.prodMk continuous_const)

namespace Semihypergroup
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Semihypergroup K]
/-- In a semihypergroup, convolution is a positive continuous map
$M^+(K) \times M^+(K) \to M^+(K)$. -/
theorem positiveContinuous : PositiveContinuous (ConeConv.conv (K := K)) where
  map_add_left := ConeConv.conv_add_left; map_add_right := ConeConv.conv_add_right
  map_smul_left := ConeConv.conv_smul_left; map_smul_right := ConeConv.conv_smul_right
  continuous := Semihypergroup.continuous_conv
@[simp]
theorem mass_conv_dirac (x y : K) :
    (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)).mass = 1 :=
  Semihypergroup.dirac_conv_mem_probSet x y
/-- The support of $\delta_x * \delta_y$ is always nonempty in a semihypergroup. -/
theorem support_conv_dirac_nonempty (x y : K) :
    (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) :
      Measure K).support.Nonempty := by
  let ρ : ConeMeasure K := ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcompl : (ρ : Measure K) (ρ : Measure K).supportᶜ = 0 :=
    Measure.measure_compl_support_of_regular
  rw [hemp, Set.compl_empty] at hcompl
  have hmass : ρ.mass = 0 := by simp [ConeMeasure.mass_def, Measure.real, hcompl]
  have h1 : ρ.mass = 1 := mass_conv_dirac x y; linarith
/-- Total mass is multiplicative under convolution in any semihypergroup:
$(\mu * \nu)(K) = \mu(K)\,\nu(K)$. -/
theorem mass_conv (μ ν : ConeMeasure K) : (ConeConv.conv μ ν).mass = μ.mass * ν.mass := by
  have hf : Continuous fun p : ConeMeasure K × ConeMeasure K ↦ (ConeConv.conv p.1 p.2).mass :=
    ConeMeasure.continuous_mass.comp Semihypergroup.continuous_conv
  have hg : Continuous fun p : ConeMeasure K × ConeMeasure K ↦ p.1.mass * p.2.mass :=
    (ConeMeasure.continuous_mass.comp continuous_fst).mul
      (ConeMeasure.continuous_mass.comp continuous_snd)
  have heq : Set.EqOn (fun p : ConeMeasure K × ConeMeasure K ↦ (ConeConv.conv p.1 p.2).mass)
      (fun p ↦ p.1.mass * p.2.mass)
      (ConeMeasure.finiteSupportSet ×ˢ ConeMeasure.finiteSupportSet) := by
    rintro ⟨μ₀, ν₀⟩ ⟨⟨m, a, x, rfl⟩, ⟨n, b, y, rfl⟩⟩; dsimp only
    simp only [conv_finsetSum_left, conv_finsetSum_right, ConeConv.conv_smul_left,
      ConeConv.conv_smul_right, ConeMeasure.mass_finsetSum, ConeMeasure.mass_smul,
      mass_conv_dirac, ConeMeasure.mass_dirac, mul_one]
    simp only [Finset.sum_mul, Finset.mul_sum]; simp_rw [mul_comm (b _ : ℝ)]
  exact ((isClosed_eq hf hg).closure_subset_iff.mpr heq)
    ((ConeMeasure.dense_finiteSupportSet.prod ConeMeasure.dense_finiteSupportSet) (μ, ν))
/-- Convolution preserves the probability slice $\mathcal{P}(K)$. -/
theorem conv_mem_probSet {μ ν : ConeMeasure K}
    (hμ : μ ∈ ConeMeasure.probSet) (hν : ν ∈ ConeMeasure.probSet) :
    ConeConv.conv μ ν ∈ ConeMeasure.probSet := by
  rw [ConeMeasure.mem_probSet, mass_conv, hμ, hν, mul_one]
end Semihypergroup

section SupportConv
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Semihypergroup K]
/-- The compact support $\mathrm{supp}(\delta_x * \delta_y)$ viewed as an element of
`TopologicalSpace.Compacts K`. -/
def supportConv (x y : K) : TopologicalSpace.Compacts K :=
  ⟨(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support,
    Semihypergroup.isCompact_support_dirac_conv x y⟩
@[simp]
theorem coe_supportConv (x y : K) : (supportConv x y : Set K) =
      (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support := rfl
/-- Vietoris continuity of $(x, y) \mapsto \mathrm{supp}(\delta_x * \delta_y)$. -/
@[fun_prop]
theorem continuous_supportConv : Continuous (fun p : K × K ↦ supportConv p.1 p.2) :=
  Semihypergroup.continuous_support_dirac_conv Semihypergroup.isCompact_support_dirac_conv
end SupportConv
end Semihypergroup
/-! ### Part 3: Commutativity, Identity, and Involution -/

section CommIdInv
private theorem eq_of_dense_eqOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {s : Set α} (hs : Dense s) {f g : α → β} (hf : Continuous f)
    (hg : Continuous g) (heq : Set.EqOn f g s) (x : α) : f x = g x :=
  ((isClosed_eq hf hg).closure_subset_iff.mpr heq) (hs x)
/-- A convolution on `ConeMeasure K` is *commutative* if $\mu * \nu = \nu * \mu$ for all
$\mu, \nu \in M^+(K)$. -/
class IsCommutative (K : Type*) [TopologicalSpace K] [MeasurableSpace K] [ConeConv K] : Prop where
  /-- Commutativity of convolution. -/
  conv_comm : ∀ μ ν : ConeMeasure K, ConeConv.conv μ ν = ConeConv.conv ν μ
/-- In a semihypergroup, commutativity on Dirac masses implies full commutativity on $M^+(K)$. -/
theorem IsCommutative.of_dirac {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Semihypergroup K]
    (h : ∀ x y : K, ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) =
        ConeConv.conv (ConeMeasure.dirac y) (ConeMeasure.dirac x)) : IsCommutative K where
  conv_comm μ ν := by
    have heq : Set.EqOn (fun p : ConeMeasure K × ConeMeasure K ↦ ConeConv.conv p.1 p.2)
        (fun p ↦ ConeConv.conv p.2 p.1)
        (ConeMeasure.finiteSupportSet ×ˢ ConeMeasure.finiteSupportSet) := by
      rintro ⟨μ₀, ν₀⟩ ⟨⟨m, a, x, rfl⟩, ⟨n, b, y, rfl⟩⟩
      simp only [conv_finsetSum_left, conv_finsetSum_right, ConeConv.conv_smul_left,
        ConeConv.conv_smul_right]
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, h (x j) (y i)]
    exact eq_of_dense_eqOn
      (ConeMeasure.dense_finiteSupportSet.prod ConeMeasure.dense_finiteSupportSet)
      Semihypergroup.continuous_conv (Semihypergroup.continuous_conv.comp continuous_swap) heq
      (μ, ν)
/-- Existence of a two-sided Dirac identity $e \in K$ satisfying
$\delta_e * \delta_x = \delta_x * \delta_e = \delta_x$ for all $x \in K$. -/
class HasIdentity (K : Type*) [TopologicalSpace K] [MeasurableSpace K] [T2Space K] [BorelSpace K]
    [ConeConv K] : Prop where
  /-- Existence of an identity element $e \in K$. -/
  exists_id : ∃ e : K, ∀ x : K,
    ConeConv.conv (ConeMeasure.dirac e) (ConeMeasure.dirac x) = ConeMeasure.dirac x ∧
    ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac e) = ConeMeasure.dirac x

namespace HasIdentity
/-- The canonical identity element $e \in K$ of a convolution with identity. -/
def id (K : Type*) [TopologicalSpace K] [MeasurableSpace K] [T2Space K] [BorelSpace K]
    [ConeConv K] [HasIdentity K] : K := Classical.choose (HasIdentity.exists_id (K := K))
@[simp] theorem conv_dirac_id_left {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [ConeConv K] [HasIdentity K] (x : K) :
    ConeConv.conv (ConeMeasure.dirac (HasIdentity.id K)) (ConeMeasure.dirac x) =
      ConeMeasure.dirac x := (Classical.choose_spec (HasIdentity.exists_id (K := K)) x).1
@[simp] theorem conv_dirac_id_right {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [ConeConv K] [HasIdentity K] (x : K) :
    ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac (HasIdentity.id K)) =
      ConeMeasure.dirac x := (Classical.choose_spec (HasIdentity.exists_id (K := K)) x).2
/-- Uniqueness of the identity element on a Hausdorff Borel space. -/
theorem id_unique {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [ConeConv K] [HasIdentity K] {e : K}
    (he : ∀ x : K,
      ConeConv.conv (ConeMeasure.dirac e) (ConeMeasure.dirac x) = ConeMeasure.dirac x ∧
      ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac e) = ConeMeasure.dirac x) :
    e = HasIdentity.id K := by
  have hdirac : ConeMeasure.dirac e = ConeMeasure.dirac (HasIdentity.id K) :=
    (conv_dirac_id_right e).symm.trans (he (HasIdentity.id K)).1
  have hmeas : (Measure.dirac e : Measure K) {e} =
      (Measure.dirac (HasIdentity.id K) : Measure K) {e} :=
    congrArg (fun μ : ConeMeasure K ↦ (μ : Measure K) {e}) hdirac
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton e),
    Measure.dirac_apply' _ (measurableSet_singleton e)] at hmeas
  by_contra hne
  rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (Ne.symm hne))] at hmeas
  exact one_ne_zero hmeas
@[simp] theorem conv_id_left {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    [LeftTopologicalSemihypergroup K] [HasIdentity K] (μ : ConeMeasure K) :
    ConeConv.conv (ConeMeasure.dirac (HasIdentity.id K)) μ = μ := by
  have heq : Set.EqOn
      (fun ν : ConeMeasure K ↦ ConeConv.conv (ConeMeasure.dirac (HasIdentity.id K)) ν)
      _root_.id ConeMeasure.finiteSupportSet := by
    rintro _ ⟨n, c, x, rfl⟩; simp [conv_finsetSum_right, ConeConv.conv_smul_right]
  exact eq_of_dense_eqOn ConeMeasure.dense_finiteSupportSet
    (LeftTopologicalSemihypergroup.continuous_conv_left _) continuous_id heq μ
@[simp] theorem conv_id_right {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    [RightTopologicalSemihypergroup K] [HasIdentity K] (μ : ConeMeasure K) :
    ConeConv.conv μ (ConeMeasure.dirac (HasIdentity.id K)) = μ := by
  have heq : Set.EqOn
      (fun ν : ConeMeasure K ↦ ConeConv.conv ν (ConeMeasure.dirac (HasIdentity.id K)))
      _root_.id ConeMeasure.finiteSupportSet := by
    rintro _ ⟨n, c, x, rfl⟩; simp [conv_finsetSum_left, ConeConv.conv_smul_left]
  exact eq_of_dense_eqOn ConeMeasure.dense_finiteSupportSet
    (RightTopologicalSemihypergroup.continuous_conv_right _) continuous_id heq μ
end HasIdentity
/-- A topological involution on $K$: a homeomorphism $x \mapsto x^-$ of period $2$. -/
class TopologicalInvolution (K : Type*) [TopologicalSpace K] where
  /-- The involution homeomorphism $x \mapsto x^-$. -/
  inv : K ≃ₜ K
  /-- Involution property $(x^-)^- = x$. -/
  inv_inv : ∀ x : K, inv (inv x) = x

namespace TopologicalInvolution
variable {K : Type*} [TopologicalSpace K] [TopologicalInvolution K]
@[simp] theorem inv_symm_eq :
    (TopologicalInvolution.inv (K := K)).symm = TopologicalInvolution.inv := by
  ext x; exact TopologicalInvolution.inv.symm_apply_eq.mpr (TopologicalInvolution.inv_inv x).symm
theorem inv_injective : Function.Injective (TopologicalInvolution.inv (K := K)) :=
  TopologicalInvolution.inv.injective
theorem inv_surjective : Function.Surjective (TopologicalInvolution.inv (K := K)) :=
  TopologicalInvolution.inv.surjective
theorem inv_eq_iff_eq_inv {x y : K} :
    TopologicalInvolution.inv x = y ↔ x = TopologicalInvolution.inv y :=
  ⟨by rintro rfl; exact (TopologicalInvolution.inv_inv x).symm,
   by rintro rfl; exact TopologicalInvolution.inv_inv y⟩
end TopologicalInvolution

section InvMeasure
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalInvolution K]
/-- Pushforward $\mu^-$ of a regular finite Borel measure $\mu \in M^+(K)$ along a topological
involution $x \mapsto x^-$. -/
def invMeasure (μ : ConeMeasure K) : ConeMeasure K where
  toMeasure := Measure.map (TopologicalInvolution.inv (K := K)) (μ : Measure K)
  regular := Measure.Regular.map (TopologicalInvolution.inv (K := K))
@[simp] theorem coe_invMeasure (μ : ConeMeasure K) :
    (invMeasure μ : Measure K) =
      Measure.map (TopologicalInvolution.inv (K := K)) (μ : Measure K) :=
  rfl
@[simp] theorem invMeasure_zero : invMeasure (0 : ConeMeasure K) = 0 := by
  ext s hs; simp [invMeasure]
@[simp] theorem invMeasure_add (μ ν : ConeMeasure K) :
    invMeasure (μ + ν) = invMeasure μ + invMeasure ν := by
  ext s hs; simp [invMeasure, Measure.map_add _ _ TopologicalInvolution.inv.continuous.measurable]
@[simp] theorem invMeasure_smul (c : ℝ≥0) (μ : ConeMeasure K) :
    invMeasure (c • μ) = c • invMeasure μ := by
  ext s hs; simp [invMeasure, Measure.map_apply TopologicalInvolution.inv.continuous.measurable hs]
@[simp] theorem mass_invMeasure (μ : ConeMeasure K) : (invMeasure μ).mass = μ.mass := by
  simp [ConeMeasure.mass_def, Measure.real, Measure.map_apply
    TopologicalInvolution.inv.continuous.measurable MeasurableSet.univ]
@[simp] theorem invMeasure_dirac [T2Space K] (x : K) :
    invMeasure (ConeMeasure.dirac x) = ConeMeasure.dirac (TopologicalInvolution.inv x) := by
  ext s hs; simp [invMeasure, Measure.map_dirac' TopologicalInvolution.inv.continuous.measurable x]
@[simp]
theorem invMeasure_invMeasure (μ : ConeMeasure K) : invMeasure (invMeasure μ) = μ := by
  ext s hs; rw [coe_invMeasure, coe_invMeasure,
    Measure.map_map TopologicalInvolution.inv.continuous.measurable
      TopologicalInvolution.inv.continuous.measurable,
    show (TopologicalInvolution.inv (K := K) ∘ TopologicalInvolution.inv) = _root_.id from
      funext TopologicalInvolution.inv_inv, Measure.map_id]
theorem support_invMeasure (μ : ConeMeasure K) :
    (invMeasure μ : Measure K).support =
      TopologicalInvolution.inv '' (μ : Measure K).support :=
  Measure.support_map_homeomorph (μ : Measure K) TopologicalInvolution.inv
/-- Measure involution $\mu \mapsto \mu^-$ is continuous in Jewett's cone topology. -/
@[fun_prop]
theorem continuous_invMeasure : Continuous (invMeasure : ConeMeasure K → ConeMeasure K) := by
  rw [ConeMeasure.isInducing_mass_integral.continuous_iff]
  refine Continuous.prodMk ?_ (continuous_pi fun f ↦ ?_)
  · rw [show (fun μ : ConeMeasure K ↦ (invMeasure μ).mass) = ConeMeasure.mass from
      funext mass_invMeasure]
    exact ConeMeasure.continuous_mass
  · let g : C_c(K, ℝ) :=
      { toFun := fun x ↦ f (TopologicalInvolution.inv x),
        continuous_toFun := f.continuous.comp TopologicalInvolution.inv.continuous,
        hasCompactSupport' := by
          rw [HasCompactSupport, tsupport]
          have hpre : Function.support (fun x ↦ f (TopologicalInvolution.inv x)) =
              TopologicalInvolution.inv ⁻¹' Function.support f := rfl
          rw [hpre, ← TopologicalInvolution.inv.preimage_closure]
          exact TopologicalInvolution.inv.isCompact_preimage.mpr f.hasCompactSupport }
    rw [show (fun μ : ConeMeasure K ↦ ∫ y, f y ∂(invMeasure μ : Measure K)) =
        fun μ : ConeMeasure K ↦ ∫ x, g x ∂(μ : Measure K) from funext fun μ ↦
      integral_map TopologicalInvolution.inv.continuous.aemeasurable
        f.continuous.aestronglyMeasurable]
    exact ConeMeasure.continuous_integral_compactlySupported g
end InvMeasure
/-- A semihypergroup involution (axiom (A5)): a topological involution whose measure pushforward
reverses the order of convolution, $(\mu * \nu)^- = \nu^- * \mu^-$. -/
class SemihypergroupInvolution (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [ConeConv K] extends TopologicalInvolution K where
  /-- Anti-multiplicativity of measure involution: $(\mu * \nu)^- = \nu^- * \mu^-$. -/
  invMeasure_conv : ∀ μ ν : ConeMeasure K,
    invMeasure (ConeConv.conv μ ν) = ConeConv.conv (invMeasure ν) (invMeasure μ)

namespace SemihypergroupInvolution
/-- In a semihypergroup, anti-multiplicativity of involution on Dirac masses implies
$(\mu * \nu)^- = \nu^- * \mu^-$ for all $\mu, \nu \in M^+(K)$. -/
@[instance_reducible]
def ofDirac {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Semihypergroup K]
    [TopologicalInvolution K]
    (h : ∀ x y : K, invMeasure (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y)) =
        ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv y))
          (ConeMeasure.dirac (TopologicalInvolution.inv x))) :
    SemihypergroupInvolution K where
  invMeasure_conv μ ν := by
    have hf : Continuous fun p : ConeMeasure K × ConeMeasure K ↦
        invMeasure (ConeConv.conv p.1 p.2) :=
      continuous_invMeasure.comp Semihypergroup.continuous_conv
    have hg : Continuous fun p : ConeMeasure K × ConeMeasure K ↦
        ConeConv.conv (invMeasure p.2) (invMeasure p.1) :=
      Semihypergroup.continuous_conv.comp ((continuous_invMeasure.comp continuous_snd).prodMk
          (continuous_invMeasure.comp continuous_fst))
    have hsum : ∀ {n : ℕ} (s : Finset (Fin n)) (ρ : Fin n → ConeMeasure K),
        invMeasure (∑ i ∈ s, ρ i) = ∑ i ∈ s, invMeasure (ρ i) := by
      intro n s ρ
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih => simp [hi, ih]
    have hsum_univ : ∀ {n : ℕ} (ρ : Fin n → ConeMeasure K),
        invMeasure (∑ i, ρ i) = ∑ i, invMeasure (ρ i) := fun ρ ↦ hsum Finset.univ ρ
    have heq : Set.EqOn (fun p : ConeMeasure K × ConeMeasure K ↦
          invMeasure (ConeConv.conv p.1 p.2))
        (fun p ↦ ConeConv.conv (invMeasure p.2) (invMeasure p.1))
        (ConeMeasure.finiteSupportSet ×ˢ ConeMeasure.finiteSupportSet) := by
      rintro ⟨μ₀, ν₀⟩ ⟨⟨m, a, x, rfl⟩, ⟨n, b, y, rfl⟩⟩
      simp only [conv_finsetSum_left, conv_finsetSum_right, ConeConv.conv_smul_left,
        ConeConv.conv_smul_right]
      simp_rw [hsum_univ, invMeasure_smul, invMeasure_dirac]
      simp_rw [hsum_univ, invMeasure_smul, Finset.smul_sum, smul_smul]
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [mul_comm (b _), h]
      simp only [conv_finsetSum_left, conv_finsetSum_right, ConeConv.conv_smul_left,
        ConeConv.conv_smul_right, Finset.smul_sum, smul_smul]
    exact eq_of_dense_eqOn
      (ConeMeasure.dense_finiteSupportSet.prod ConeMeasure.dense_finiteSupportSet) hf hg heq
      (μ, ν)
/-- Any semihypergroup involution fixes the identity element: $e^- = e$. -/
@[simp]
theorem inv_id {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [ConeConv K] [HasIdentity K] [SemihypergroupInvolution K] :
    TopologicalInvolution.inv (HasIdentity.id K) = HasIdentity.id K := by
  let e := HasIdentity.id K
  refine HasIdentity.id_unique fun x ↦ ⟨?_, ?_⟩
  · calc ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv e)) (ConeMeasure.dirac x)
        = ConeConv.conv (invMeasure (ConeMeasure.dirac e))
            (invMeasure (ConeMeasure.dirac (TopologicalInvolution.inv x))) := by
          rw [invMeasure_dirac, invMeasure_dirac, TopologicalInvolution.inv_inv]
      _ = invMeasure (ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv x))
            (ConeMeasure.dirac e)) := (SemihypergroupInvolution.invMeasure_conv _ _).symm
      _ = ConeMeasure.dirac x := by
          rw [HasIdentity.conv_dirac_id_right, invMeasure_dirac, TopologicalInvolution.inv_inv]
  · calc ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac (TopologicalInvolution.inv e))
        = ConeConv.conv (invMeasure (ConeMeasure.dirac (TopologicalInvolution.inv x)))
            (invMeasure (ConeMeasure.dirac e)) := by
          rw [invMeasure_dirac, invMeasure_dirac, TopologicalInvolution.inv_inv]
      _ = invMeasure (ConeConv.conv (ConeMeasure.dirac e)
            (ConeMeasure.dirac (TopologicalInvolution.inv x))) :=
          (SemihypergroupInvolution.invMeasure_conv _ _).symm
      _ = ConeMeasure.dirac x := by
          rw [HasIdentity.conv_dirac_id_left, invMeasure_dirac, TopologicalInvolution.inv_inv]
end SemihypergroupInvolution
end CommIdInv
/-! ### Part 4: Hypergroups and Axiom (A6) -/

section Hypergroup
/-- Jewett's locally compact Hausdorff hypergroup: a semihypergroup equipped with a two-sided
identity $e$ and a semihypergroup involution $x \mapsto x^-$ satisfying axiom (A6):
$e \in \mathrm{supp}(\delta_x * \delta_y) \iff x = y^-$. -/
class Hypergroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    extends Semihypergroup K, HasIdentity K, SemihypergroupInvolution K where
  /-- Axiom (A6): $e \in \mathrm{supp}(\delta_x * \delta_y)$ if and only if $x = y^-$. -/
  id_mem_support_conv_dirac_iff : ∀ x y : K, HasIdentity.id K ∈
      (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support ↔
      x = TopologicalInvolution.inv y

namespace Hypergroup
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [Hypergroup K]
theorem id_mem_support_conv_dirac_inv (x : K) :
    HasIdentity.id K ∈ (ConeConv.conv (ConeMeasure.dirac x)
        (ConeMeasure.dirac (TopologicalInvolution.inv x)) : Measure K).support :=
  (Hypergroup.id_mem_support_conv_dirac_iff x (TopologicalInvolution.inv x)).mpr
    (TopologicalInvolution.inv_inv x).symm
theorem id_mem_support_conv_inv_dirac (x : K) :
    HasIdentity.id K ∈ (ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv x))
        (ConeMeasure.dirac x) : Measure K).support :=
  (Hypergroup.id_mem_support_conv_dirac_iff (TopologicalInvolution.inv x) x).mpr rfl
/-- Uniqueness of the hypergroup involution determined by axiom (A6). -/
theorem inv_unique {i : K → K}
    (hi : ∀ x y : K, HasIdentity.id K ∈
        (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support ↔
        x = i y) :
    i = TopologicalInvolution.inv :=
  funext fun y ↦ ((hi _ y).mp (id_mem_support_conv_inv_dirac y)).symm
end Hypergroup
end Hypergroup
/-! ### Part 5: Subset Convolution, Substructures, and the Center Theorem -/

section SubsetAndCenter
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [T2Space K] [BorelSpace K] [ConeConv K]
/-- Pointwise subset convolution
$A * B = \bigcup_{x \in A,\, y \in B} \mathrm{supp}(\delta_x * \delta_y)$. -/
def subsetConv (A B : Set K) : Set K := ⋃ x ∈ A, ⋃ y ∈ B,
    (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support
theorem mem_subsetConv {A B : Set K} {z : K} :
    z ∈ subsetConv A B ↔ ∃ x ∈ A, ∃ y ∈ B,
      z ∈ (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) :
        Measure K).support := by
  simp [subsetConv]
@[simp]
theorem subsetConv_singleton (x y : K) : subsetConv ({x} : Set K) {y} =
      (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support := by
  simp [subsetConv]
theorem subsetConv_mono {A₁ A₂ B₁ B₂ : Set K} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    subsetConv A₁ B₁ ⊆ subsetConv A₂ B₂ := by
  intro z hz; obtain ⟨x, hx, y, hy, hzxy⟩ := mem_subsetConv.mp hz
  exact mem_subsetConv.mpr ⟨x, hA hx, y, hB hy, hzxy⟩
@[simp] theorem subsetConv_empty_left (B : Set K) : subsetConv (∅ : Set K) B = ∅ := by
  simp [subsetConv]
@[simp] theorem subsetConv_empty_right (A : Set K) : subsetConv A (∅ : Set K) = ∅ := by
  simp [subsetConv]
@[simp]
theorem subsetConv_id_left [HasIdentity K] (A : Set K) :
    subsetConv ({HasIdentity.id K} : Set K) A = A := by
  ext z; simp only [mem_subsetConv, Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun ⟨y, hy, hzy⟩ ↦ ?_, fun hz ↦ ⟨z, hz, by simp⟩⟩
  rw [HasIdentity.conv_dirac_id_left, ConeMeasure.coe_dirac, Measure.support_dirac,
    closure_singleton, Set.mem_singleton_iff] at hzy; exact hzy ▸ hy
@[simp]
theorem subsetConv_id_right [HasIdentity K] (A : Set K) :
    subsetConv A ({HasIdentity.id K} : Set K) = A := by
  ext z; simp only [mem_subsetConv, Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun ⟨x, hx, hzx⟩ ↦ ?_, fun hz ↦ ⟨z, hz, by simp⟩⟩
  rw [HasIdentity.conv_dirac_id_right, ConeMeasure.coe_dirac, Measure.support_dirac,
    closure_singleton, Set.mem_singleton_iff] at hzx; exact hzx ▸ hx
theorem subsetConv_comm [IsCommutative K] (A B : Set K) :
    subsetConv A B = subsetConv B A := by
  ext z; simp only [mem_subsetConv]; exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦
      ⟨y, hy, x, hx, IsCommutative.conv_comm (ConeMeasure.dirac x) (ConeMeasure.dirac y) ▸ hz⟩,
    fun ⟨y, hy, x, hx, hz⟩ ↦
      ⟨x, hx, y, hy, IsCommutative.conv_comm (ConeMeasure.dirac y) (ConeMeasure.dirac x) ▸ hz⟩⟩
theorem inv_image_subsetConv [SemihypergroupInvolution K] (A B : Set K) :
    TopologicalInvolution.inv '' subsetConv A B =
      subsetConv (TopologicalInvolution.inv '' B) (TopologicalInvolution.inv '' A) := by
  ext z; simp only [Set.mem_image, mem_subsetConv]; constructor
  · rintro ⟨w, ⟨x, hx, y, hy, hw⟩, rfl⟩
    refine ⟨TopologicalInvolution.inv y, ⟨y, hy, rfl⟩,
      TopologicalInvolution.inv x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← invMeasure_dirac, ← invMeasure_dirac, ← SemihypergroupInvolution.invMeasure_conv,
      support_invMeasure]
    exact ⟨w, hw, rfl⟩
  · rintro ⟨y', ⟨y, hy, rfl⟩, x', ⟨x, hx, rfl⟩, hz⟩
    rw [← invMeasure_dirac, ← invMeasure_dirac, ← SemihypergroupInvolution.invMeasure_conv,
      support_invMeasure] at hz
    obtain ⟨w, hw, rfl⟩ := hz; exact ⟨w, ⟨x, hx, y, hy, hw⟩, rfl⟩
/-- A nonempty closed subset $H \subseteq K$ is a *subsemihypergroup* if $H * H \subseteq H$. -/
def IsSubsemihypergroup (H : Set K) : Prop := H.Nonempty ∧ IsClosed H ∧ subsetConv H H ⊆ H
/-- A nonempty closed subset $H \subseteq K$ is a *subhypergroup* if $H * H \subseteq H$ and
$H^- \subseteq H$. -/
def IsSubhypergroup [TopologicalInvolution K] (H : Set K) : Prop :=
  IsSubsemihypergroup H ∧ ∀ x ∈ H, TopologicalInvolution.inv x ∈ H
theorem IsSubhypergroup.isSubsemihypergroup [TopologicalInvolution K] {H : Set K}
    (hH : IsSubhypergroup H) : IsSubsemihypergroup H := hH.1
end SubsetAndCenter

section Center
/-- The center (or maximum subgroup) of a semihypergroup $K$: the set of elements $x \in K$ whose
left and right convolutions with every point mass $\delta_y$ have singleton supports. -/
def semihypergroupCenter (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [ConeConv K] : Set K := {x : K | ∀ y : K, (∃ z₁ : K,
      (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K).support = {z₁}) ∧
    (∃ z₂ : K,
      (ConeConv.conv (ConeMeasure.dirac y) (ConeMeasure.dirac x) : Measure K).support = {z₂})}
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [T2Space K] [BorelSpace K]
  [ConeConv K]
omit [ConeConv K] in
/-- A regular probability measure whose topological support is a singleton $\{z\}$ equals the
Dirac mass $\delta_z$. -/
private theorem eq_dirac_of_mem_probSet_of_support_eq_singleton
    {μ : ConeMeasure K} {z : K} (hμ : μ ∈ ConeMeasure.probSet)
    (hsupp : (μ : Measure K).support = {z}) : μ = ConeMeasure.dirac z := by
  ext s hs; have hcompl : (μ : Measure K) ({z}ᶜ) = 0 :=
    hsupp ▸ (Measure.measure_compl_support_of_regular (μ := (μ : Measure K)))
  have huniv : (μ : Measure K) Set.univ = 1 :=
    (ConeMeasure.isProbabilityMeasure_of_mem_probSet hμ).measure_univ
  have hsing : (μ : Measure K) {z} = 1 := by
    have hadd := measure_add_measure_compl (μ := (μ : Measure K)) (measurableSet_singleton z)
    rw [hcompl, add_zero, huniv] at hadd; exact hadd
  by_cases hzs : z ∈ s
  · rw [ConeMeasure.coe_dirac, Measure.dirac_apply_of_mem hzs]
    exact le_antisymm (huniv ▸ measure_mono (Set.subset_univ s))
      (hsing ▸ measure_mono (Set.singleton_subset_iff.mpr hzs))
  · rw [ConeMeasure.coe_dirac, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hzs]
    exact le_antisymm (hcompl ▸ measure_mono (Set.subset_compl_singleton_iff.mpr hzs)) bot_le
omit [ConeConv K] in
/-- Common continuous positive-functional argument showing that if $T : M^+(K) \to M^+(K)$ is a
continuous $\mathbb{R}_{\ge 0}$-linear operator sending $\delta_u$ to a measure supported at $v$,
then $v \in \mathrm{supp}(T\mu)$ for every $u \in \mathrm{supp}(\mu)$. -/
private theorem mem_support_apply_of_continuous_linear [LocallyCompactSpace K]
    (T : ConeMeasure K → ConeMeasure K) (hT_cont : Continuous T)
    (hT_add : ∀ ν₁ ν₂, T (ν₁ + ν₂) = T ν₁ + T ν₂)
    (hT_smul : ∀ (c : ℝ≥0) ν, T (c • ν) = c • T ν)
    {μ : ConeMeasure K} {u v : K} (hu : u ∈ (μ : Measure K).support)
    (hv : v ∈ (T (ConeMeasure.dirac u) : Measure K).support) :
    v ∈ (T μ : Measure K).support := by
  rw [Measure.support_eq_forall_isOpen] at hv ⊢; intro V hvV hV_open
  obtain ⟨C, hCV, hC_comp, hC_pos⟩ := hV_open.exists_lt_isCompact (hv V hvV hV_open)
  obtain ⟨f, hf_one, hf_comp, hf_supp, hf_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp hV_open hCV
  let fc : C_c(K, ℝ) := ⟨f, hf_comp⟩
  have hreal_le_int : ∀ (ρ : Measure K) [IsFiniteMeasure ρ] {S : Set K} (hS : MeasurableSet S)
      (φ : C_c(K, ℝ)), (∀ t, 0 ≤ φ t) → (∀ t ∈ S, φ t = 1) → ρ.real S ≤ ∫ t, φ t ∂ρ := by
    intro ρ _ S hS φ hφ0 hφ1; rw [← integral_indicator_one hS]
    refine integral_mono ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hS)
      φ.integrable fun t ↦ ?_
    by_cases htS : t ∈ S <;> simp [htS, hφ1, hφ0 t]
  have hfc_int_pos : 0 < ∫ t, fc t ∂(T (ConeMeasure.dirac u) : Measure K) :=
    (ENNReal.toReal_pos_iff.mpr ⟨hC_pos, measure_lt_top _ _⟩).trans_le
      (hreal_le_int _ hC_comp.measurableSet fc (fun t ↦ (hf_range t).1) hf_one)
  let g : K → ℝ := fun y' ↦ ∫ t, fc t ∂(T (ConeMeasure.dirac y') : Measure K)
  have hg_cont : Continuous g := (ConeMeasure.continuous_integral_compactlySupported fc).comp
      (hT_cont.comp ConeMeasure.continuous_dirac)
  have hμU_pos : 0 < (μ : Measure K) {y' : K | 0 < g y'} :=
    (Measure.mem_support_iff_forall u).mp hu _
      ((isOpen_lt continuous_const hg_cont).mem_nhds hfc_int_pos)
  obtain ⟨C', hC'U, hC'_comp, hC'_pos⟩ :=
    (isOpen_lt continuous_const hg_cont).exists_lt_isCompact hμU_pos
  obtain ⟨ψ, hψ_one, hψ_comp, hψ_supp, hψ_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC'_comp
      (isOpen_lt continuous_const hg_cont) hC'U
  let ψc : C_c(K, ℝ) := ⟨ψ, hψ_comp⟩
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y' ∈ tsupport ψ, c₀ ≤ g y' := by
    by_cases hL_emp : tsupport ψ = ∅
    · exact ⟨1, zero_lt_one, fun y' hy' ↦ by simp [hL_emp] at hy'⟩
    · obtain ⟨y₀, hy₀L, hy₀_min⟩ :=
        hψ_comp.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hL_emp) hg_cont.continuousOn
      exact ⟨g y₀, hψ_supp hy₀L, fun y' hy' ↦ hy₀_min hy'⟩
  have hptwise : ∀ y' : K, c₀ * ψc y' ≤ g y' := fun y' ↦ by
    by_cases hy'L : y' ∈ tsupport ψ
    · exact (mul_le_mul (hc₀_le y' hy'L) (hψ_range y').2 (hψ_range y').1
        (le_of_lt (hψ_supp hy'L))).trans_eq (mul_one _)
    · rw [show ψc y' = 0 from image_eq_zero_of_notMem_tsupport hy'L, mul_zero]
      exact integral_nonneg fun t ↦ (hf_range t).1
  let LHS : ConeMeasure K → ℝ := fun ν ↦ c₀ * ∫ y', ψc y' ∂(ν : Measure K)
  let RHS : ConeMeasure K → ℝ := fun ν ↦ ∫ t, fc t ∂(T ν : Measure K)
  have h_le_dense : ∀ ν ∈ (ConeMeasure.finiteSupportSet : Set (ConeMeasure K)), LHS ν ≤ RHS ν := by
    rintro _ ⟨n, c, y, rfl⟩
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty =>
      have hT0 : T 0 = 0 := by simpa using hT_smul 0 0
      simp [LHS, RHS, hT0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      let μ₁ := c i • ConeMeasure.dirac (y i); let μ₂ := ∑ j ∈ s, c j • ConeMeasure.dirac (y j)
      have hL_add : LHS (μ₁ + μ₂) = LHS μ₁ + LHS μ₂ := by
        dsimp [LHS]; rw [integral_add_measure ψc.integrable ψc.integrable, mul_add]
      have hR_add : RHS (μ₁ + μ₂) = RHS μ₁ + RHS μ₂ := by
        dsimp [RHS]
        rw [hT_add, ConeMeasure.coe_add, integral_add_measure fc.integrable fc.integrable]
      have h_atom : LHS μ₁ ≤ RHS μ₁ := by
        dsimp [LHS, RHS, μ₁]; rw [hT_smul, ConeMeasure.coe_smul, integral_smul_nnreal_measure,
          integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, NNReal.smul_def,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm c₀ (c i : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hptwise (y i)) (c i).coe_nonneg
      rw [hL_add, hR_add]; exact add_le_add h_atom ih
  have hμ_le : LHS μ ≤ RHS μ :=
    ((isClosed_le (continuous_const.mul (ConeMeasure.continuous_integral_compactlySupported ψc))
      ((ConeMeasure.continuous_integral_compactlySupported fc).comp hT_cont)).closure_subset_iff.mpr
      h_le_dense) (ConeMeasure.dense_finiteSupportSet μ)
  have hLHS_pos : 0 < LHS μ := mul_pos hc₀_pos
    ((ENNReal.toReal_pos_iff.mpr ⟨hC'_pos, measure_lt_top _ _⟩).trans_le
      (hreal_le_int _ hC'_comp.measurableSet ψc (fun y' ↦ (hψ_range y').1) hψ_one))
  have hV_real_pos : 0 < (T μ : Measure K).real V := by
    refine (hLHS_pos.trans_le hμ_le).trans_le ?_
    rw [← integral_indicator_one hV_open.measurableSet]; refine integral_mono fc.integrable
      ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hV_open.measurableSet)
      fun t ↦ ?_
    by_cases htV : t ∈ V
    · simp only [htV, Set.indicator_of_mem]; exact (hf_range t).2
    · have hf0 : fc t = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ htV (hf_supp hs)
      simp [htV, hf0]
  exact (ENNReal.toReal_pos_iff.mp hV_real_pos).1
end Center

section CenterInHypergroup
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
theorem IsSubhypergroup.id_mem [Hypergroup K] {H : Set K} (hH : IsSubhypergroup H) :
    HasIdentity.id K ∈ H := by
  obtain ⟨x, hx⟩ := hH.1.1
  exact hH.1.2.2 (mem_subsetConv.mpr ⟨x, hx, TopologicalInvolution.inv x, hH.2 x hx,
    Hypergroup.id_mem_support_conv_dirac_inv x⟩)
theorem isSubhypergroup_univ [Hypergroup K] : IsSubhypergroup (Set.univ : Set K) :=
  ⟨⟨⟨HasIdentity.id K, Set.mem_univ _⟩, isClosed_univ, Set.subset_univ _⟩,
    fun _ _ ↦ Set.mem_univ _⟩
theorem isSubhypergroup_singleton_id [Hypergroup K] :
    IsSubhypergroup ({HasIdentity.id K} : Set K) := by
  refine ⟨⟨Set.singleton_nonempty _, isClosed_singleton, by rw [subsetConv_id_left]⟩, ?_⟩
  intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; simp
/-- Left support monotonicity in a semihypergroup:
$\{a\} * \mathrm{supp}(\mu) \subseteq \mathrm{supp}(\delta_a * \mu)$. -/
private theorem subsetConv_singleton_left_subset_support_conv
    [Semihypergroup K] (a : K) (μ : ConeMeasure K) :
    subsetConv ({a} : Set K) (μ : Measure K).support ⊆
      (ConeConv.conv (ConeMeasure.dirac a) μ : Measure K).support := by
  intro v hv; obtain ⟨a', ha, u, hu, hvu⟩ := mem_subsetConv.mp hv
  rw [Set.mem_singleton_iff] at ha; rw [ha] at hvu
  exact mem_support_apply_of_continuous_linear (fun ν ↦ ConeConv.conv (ConeMeasure.dirac a) ν)
    (LeftTopologicalSemihypergroup.continuous_conv_left (ConeMeasure.dirac a))
    (ConeConv.conv_add_right (ConeMeasure.dirac a))
    (fun c ν ↦ ConeConv.conv_smul_right c (ConeMeasure.dirac a) ν) hu hvu
/-- Right support monotonicity in a semihypergroup:
$\mathrm{supp}(\mu) * \{a\} \subseteq \mathrm{supp}(\mu * \delta_a)$. -/
private theorem subsetConv_singleton_right_subset_support_conv
    [Semihypergroup K] (μ : ConeMeasure K) (a : K) :
    subsetConv (μ : Measure K).support ({a} : Set K) ⊆
      (ConeConv.conv μ (ConeMeasure.dirac a) : Measure K).support := by
  intro v hv; obtain ⟨u, hu, a', ha, hvu⟩ := mem_subsetConv.mp hv
  rw [Set.mem_singleton_iff] at ha; rw [ha] at hvu
  exact mem_support_apply_of_continuous_linear (fun ν ↦ ConeConv.conv ν (ConeMeasure.dirac a))
    (RightTopologicalSemihypergroup.continuous_conv_right (ConeMeasure.dirac a))
    (fun ν₁ ν₂ ↦ ConeConv.conv_add_left ν₁ ν₂ (ConeMeasure.dirac a))
    (fun c ν ↦ ConeConv.conv_smul_left c ν (ConeMeasure.dirac a)) hu hvu
/-- **Jewett's characterization of the center of a hypergroup:** in a hypergroup $K$, an element
$x \in K$ belongs to `semihypergroupCenter K` if and only if
$\delta_x * \delta_{x^-} = \delta_e$ and $\delta_{x^-} * \delta_x = \delta_e$. -/
theorem mem_semihypergroupCenter_iff_hypergroup [Hypergroup K] (x : K) :
    x ∈ semihypergroupCenter K ↔ ConeConv.conv (ConeMeasure.dirac x)
          (ConeMeasure.dirac (TopologicalInvolution.inv x)) =
        ConeMeasure.dirac (HasIdentity.id K) ∧
      ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv x)) (ConeMeasure.dirac x) =
        ConeMeasure.dirac (HasIdentity.id K) := by
  let e := HasIdentity.id K; constructor
  · intro hx; obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hx (TopologicalInvolution.inv x)
    have he₁ : e ∈ ({z₁} : Set K) := hz₁ ▸ Hypergroup.id_mem_support_conv_dirac_inv x
    have he₂ : e ∈ ({z₂} : Set K) := hz₂ ▸ Hypergroup.id_mem_support_conv_inv_dirac x
    rw [Set.mem_singleton_iff] at he₁ he₂; rw [← he₁] at hz₁; rw [← he₂] at hz₂
    exact ⟨eq_dirac_of_mem_probSet_of_support_eq_singleton
        (Semihypergroup.dirac_conv_mem_probSet _ _) hz₁,
      eq_dirac_of_mem_probSet_of_support_eq_singleton
        (Semihypergroup.dirac_conv_mem_probSet _ _) hz₂⟩
  · rintro ⟨h1, h2⟩ y; refine ⟨?_, ?_⟩
    · obtain ⟨z₁, hz₁⟩ := Semihypergroup.support_conv_dirac_nonempty x y
      refine ⟨z₁, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz₁)⟩
      have hsub1 : (ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv x))
            (ConeMeasure.dirac z₁) : Measure K).support ⊆ {y} := by
        have h := subsetConv_singleton_left_subset_support_conv
          (TopologicalInvolution.inv x) (ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y))
        rw [← ConeConv.conv_assoc, h2, HasIdentity.conv_dirac_id_left (K := K),
          ConeMeasure.coe_dirac, Measure.support_dirac, closure_singleton] at h
        exact fun w hw ↦ h (mem_subsetConv.mpr ⟨_, Set.mem_singleton _, z₁, hz₁, hw⟩)
      obtain ⟨w₀, hw₀⟩ :=
        Semihypergroup.support_conv_dirac_nonempty (TopologicalInvolution.inv x) z₁
      have hw₀y : w₀ = y := Set.mem_singleton_iff.mp (hsub1 hw₀); subst hw₀y
      have hsub2 := subsetConv_singleton_left_subset_support_conv x
        (ConeConv.conv (ConeMeasure.dirac (TopologicalInvolution.inv x)) (ConeMeasure.dirac z₁))
      rw [← ConeConv.conv_assoc, h1, HasIdentity.conv_dirac_id_left (K := K),
        ConeMeasure.coe_dirac, Measure.support_dirac, closure_singleton] at hsub2
      exact fun w hw ↦ hsub2 (mem_subsetConv.mpr ⟨x, Set.mem_singleton x, w₀, hw₀, hw⟩)
    · obtain ⟨z₂, hz₂⟩ := Semihypergroup.support_conv_dirac_nonempty y x
      refine ⟨z₂, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz₂)⟩
      have hsub1 : (ConeConv.conv (ConeMeasure.dirac z₂)
            (ConeMeasure.dirac (TopologicalInvolution.inv x)) : Measure K).support ⊆ {y} := by
        have h := subsetConv_singleton_right_subset_support_conv
          (ConeConv.conv (ConeMeasure.dirac y) (ConeMeasure.dirac x)) (TopologicalInvolution.inv x)
        rw [ConeConv.conv_assoc, h1, HasIdentity.conv_dirac_id_right (K := K),
          ConeMeasure.coe_dirac, Measure.support_dirac, closure_singleton] at h
        exact fun w hw ↦ h (mem_subsetConv.mpr ⟨z₂, hz₂, _, Set.mem_singleton _, hw⟩)
      obtain ⟨w₀, hw₀⟩ :=
        Semihypergroup.support_conv_dirac_nonempty z₂ (TopologicalInvolution.inv x)
      have hw₀y : w₀ = y := Set.mem_singleton_iff.mp (hsub1 hw₀); subst hw₀y
      have hsub2 := subsetConv_singleton_right_subset_support_conv
        (ConeConv.conv (ConeMeasure.dirac z₂) (ConeMeasure.dirac (TopologicalInvolution.inv x))) x
      rw [ConeConv.conv_assoc, h2, HasIdentity.conv_dirac_id_right (K := K),
        ConeMeasure.coe_dirac, Measure.support_dirac, closure_singleton] at hsub2
      exact fun w hw ↦ hsub2 (mem_subsetConv.mpr ⟨w₀, hw₀, x, Set.mem_singleton x, hw⟩)
end CenterInHypergroup
/-! ### Part 6: Canonical Constructors for Topological Semigroups, Groups, and `PUnit` -/

section TopologicalSemigroupAndGroup
/-- Inner regularity of the product of two finite regular Borel measures on Hausdorff Borel
spaces with respect to compact sets in the product topology. -/
private theorem innerRegular_prod_of_regular {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] [T2Space K] [BorelSpace K]
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular] :
    (μ.prod ν).InnerRegular := by
  let Approx : Set (K × K) → Prop := fun E ↦
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, C ⊆ E ∧ IsCompact C ∧ (μ.prod ν) (E \ C) < ε
  have hunion : ∀ {E₁ E₂ : Set (K × K)}, Approx E₁ → Approx E₂ → Approx (E₁ ∪ E₂) := by
    intro E₁ E₂ h1 h2 ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, Set.empty_subset _, isCompact_empty, measure_lt_top _ _⟩
    obtain ⟨C₁, hC₁E, hC₁c, hC₁lt⟩ := h1 (ε / 2) (ENNReal.half_pos hε).ne'
    obtain ⟨C₂, hC₂E, hC₂c, hC₂lt⟩ := h2 (ε / 2) (ENNReal.half_pos hε).ne'
    refine ⟨C₁ ∪ C₂, Set.union_subset_union hC₁E hC₂E, hC₁c.union hC₂c,
      lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _))
        ((ENNReal.add_lt_add hC₁lt hC₂lt).trans_eq (ENNReal.add_halves ε))⟩
    rintro x ⟨hx1 | hx2, hnot⟩
    · exact Or.inl ⟨hx1, fun h ↦ hnot (Or.inl h)⟩
    · exact Or.inr ⟨hx2, fun h ↦ hnot (Or.inr h)⟩
  have hrect_pos : ∀ s t : Set K, MeasurableSet s → MeasurableSet t → Approx (s ×ˢ t) := by
    intro s t hs ht ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, Set.empty_subset _, isCompact_empty, measure_lt_top _ _⟩
    let A : ℝ≥0∞ := μ Set.univ + 1; let B : ℝ≥0∞ := ν Set.univ + 1
    have hAtop : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩
    have hBtop : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩
    have hq : (ε / 2) / 2 ≠ 0 := (ENNReal.half_pos (ENNReal.half_pos hε).ne').ne'
    obtain ⟨C₁, hC₁s, hC₁c, hC₁lt⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top μ s)
      (ENNReal.div_ne_zero.mpr ⟨hq, hBtop⟩)
    obtain ⟨C₂, hC₂t, hC₂c, hC₂lt⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top ν t)
      (ENNReal.div_ne_zero.mpr ⟨hq, hAtop⟩)
    refine ⟨C₁ ×ˢ C₂, Set.prod_mono hC₁s hC₂t, hC₁c.prod hC₂c, lt_of_le_of_lt
      ((measure_mono (t := ((s \ C₁) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (t \ C₂))) ?_).trans ?_)
      (ENNReal.half_lt_self hε hε_top.ne)⟩
    · rintro ⟨x, y⟩ ⟨⟨hxs, hyt⟩, hnot⟩; by_cases hxC₁ : x ∈ C₁
      · exact Or.inr ⟨Set.mem_univ x, hyt, fun hyC₂ ↦ hnot ⟨hxC₁, hyC₂⟩⟩
      · exact Or.inl ⟨⟨hxs, hxC₁⟩, Set.mem_univ y⟩
    · calc (μ.prod ν) (((s \ C₁) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (t \ C₂)))
          ≤ μ (s \ C₁) * ν Set.univ + μ Set.univ * ν (t \ C₂) :=
            (measure_union_le _ _).trans_eq (by simp [Measure.prod_prod])
        _ ≤ (((ε / 2) / 2) / B) * B + A * (((ε / 2) / 2) / A) := by gcongr <;> exact le_self_add
        _ = ε / 2 := by rw [ENNReal.div_mul_cancel (by simp [B]) hBtop, mul_comm,
            ENNReal.div_mul_cancel (by simp [A]) hAtop, ENNReal.add_halves]
  have hP_all : ∀ E : Set (K × K), MeasurableSet E → Approx E ∧ Approx Eᶜ := by
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
    | empty =>
      refine ⟨fun ε hε ↦ ⟨∅, Set.empty_subset _, isCompact_empty, by simpa using hε.bot_lt⟩, ?_⟩
      simpa using hrect_pos Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    | basic E hE =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hE; refine ⟨hrect_pos s t hs ht, ?_⟩
      rw [show (s ×ˢ t)ᶜ = (sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ tᶜ) by
        ext ⟨x, y⟩; by_cases hx : x ∈ s <;> simp [hx]]
      exact hunion (hrect_pos sᶜ Set.univ hs.compl MeasurableSet.univ)
        (hrect_pos Set.univ tᶜ MeasurableSet.univ ht.compl)
    | compl E _ hE => exact ⟨hE.2, by simpa only [compl_compl] using hE.1⟩
    | iUnion f hdisj hmeas hP =>
      refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
      · rcases eq_top_or_lt_top ε with rfl | hε_top
        · exact ⟨∅, Set.empty_subset _, isCompact_empty, measure_lt_top _ _⟩
        have hq : (ε / 2) / 2 ≠ 0 := (ENNReal.half_pos (ENNReal.half_pos hε).ne').ne'
        have htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (μ.prod ν) (f i)) atTop
            (𝓝 ((μ.prod ν) (⋃ i, f i))) := by
          rw [measure_iUnion hdisj hmeas]; exact ENNReal.tendsto_nat_tsum _
        obtain ⟨N, hN⟩ : ∃ N : ℕ,
            (μ.prod ν) (⋃ i, f i) < (ε / 2) / 2 + ∑ i ∈ Finset.range N, (μ.prod ν) (f i) := by
          rcases le_or_gt ((ε / 2) / 2) ((μ.prod ν) (⋃ i, f i)) with hle | hlt0
          · have hne0 : (μ.prod ν) (⋃ i, f i) ≠ 0 := fun h0 ↦ hq (nonpos_iff_eq_zero.mp (h0 ▸ hle))
            obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).1 _
              (ENNReal.sub_lt_self (measure_ne_top _ _) hne0 hq)).exists
            exact ⟨N, by rw [add_comm]; exact
              (ENNReal.sub_lt_iff_lt_right (lt_of_le_of_lt hle (measure_lt_top _ _)).ne hle).mp hN⟩
          · exact ⟨0, by simpa using hlt0⟩
        have hfin_approx : ∀ m : ℕ, Approx (⋃ i ∈ Finset.range m, f i) := by
          intro m; induction m with
          | zero => simpa using fun ε' hε' ↦
              ⟨∅, Set.empty_subset _, isCompact_empty, by simpa using hε'.bot_lt⟩
          | succ m ihm =>
            rw [show (⋃ i ∈ Finset.range (m + 1), f i) = (⋃ i ∈ Finset.range m, f i) ∪ f m by
              ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range,
                Nat.lt_succ_iff_lt_or_eq, exists_prop, or_and_right, exists_or,
                exists_eq_left, or_comm]]
            exact hunion ihm (hP m).1
        obtain ⟨C, hCf, hCc, hClt⟩ := hfin_approx N ((ε / 2) / 2) hq
        have htail : (μ.prod ν) ((⋃ i, f i) \ (⋃ i ∈ Finset.range N, f i)) ≤ (ε / 2) / 2 := by
          rw [measure_sdiff (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
            (Finset.measurableSet_biUnion _ fun i _ ↦ hmeas i).nullMeasurableSet
            (measure_ne_top _ _),
            measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hmeas i)]
          exact tsub_le_iff_right.mpr hN.le
        refine ⟨C, hCf.trans (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i), hCc,
          ((measure_mono ?_).trans ((measure_union_le _ _).trans
            (by rw [← ENNReal.add_halves (ε / 2)]; exact add_le_add htail hClt.le))).trans_lt
            (ENNReal.half_lt_self hε hε_top.ne)⟩
        rintro x ⟨hxU, hxC⟩; by_cases hxF : x ∈ ⋃ i ∈ Finset.range N, f i
        · exact Or.inr ⟨hxF, hxC⟩
        · exact Or.inl ⟨hxU, hxF⟩
      · rcases eq_top_or_lt_top ε with rfl | hε_top
        · exact ⟨∅, Set.empty_subset _, isCompact_empty, measure_lt_top _ _⟩
        choose D hDf hDc hDlt using fun n : ℕ ↦ (hP n).2 ((ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1))
          (mul_ne_zero (ENNReal.half_pos hε).ne'
            (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))))
        refine ⟨⋂ n : ℕ, D n, by rw [Set.compl_iUnion]; exact Set.iInter_mono fun n ↦ hDf n,
          (hDc 0).of_isClosed_subset (isClosed_iInter fun n ↦ (hDc n).isClosed)
            (Set.iInter_subset D 0), (((measure_mono ?_).trans ((measure_iUnion_le _).trans
              (tsum_le_tsum fun n ↦ (hDlt n).le))).trans_eq ?_).trans_lt
              (ENNReal.half_lt_self hε hε_top.ne)⟩
        · rintro x ⟨hxU, hxD⟩; rw [Set.compl_iUnion, Set.mem_iInter] at hxU
          rw [Set.mem_iInter, not_forall] at hxD; obtain ⟨n, hxn⟩ := hxD
          exact Set.mem_iUnion.mpr ⟨n, hxU n, hxn⟩
        · have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
            ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num))
              (by simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm)
          simp_rw [pow_succ']
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h12, inv_inv,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  exact ⟨fun E hE r hr ↦ by
    rcases eq_or_ne ((μ.prod ν) E) 0 with h0 | hne0
    · simp [h0] at hr
    obtain ⟨C, hCE, hCc, hClt⟩ := (hP_all E hE).1 ((μ.prod ν) E - r) (tsub_pos_iff_lt.mpr hr).ne'
    refine ⟨C, hCE, hCc, ?_⟩
    rcases le_or_gt ((μ.prod ν) C) r with hCr | hrC
    · exact absurd ((tsub_le_tsub_left hCr _).trans (le_measure_sdiff (s₁ := E) (s₂ := C)))
        (not_le_of_gt hClt)
    · exact hrC⟩
/-- Canonical `ConeConv` structure on a locally compact Hausdorff Borel topological semigroup
given by pushforward of the product measure along multiplication. -/
@[instance_reducible]
def coneConvOfTopologicalSemigroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [Semigroup K] [ContinuousMul K] [MeasurableMul₂ K] :
    ConeConv K where
  conv μ ν :=
    { toMeasure := Measure.map (fun p : K × K ↦ p.1 * p.2) ((μ : Measure K).prod (ν : Measure K))
      isFiniteMeasure := Measure.isFiniteMeasure_map _ _
      regular := by
        let m := Measure.map (fun p : K × K ↦ p.1 * p.2) ((μ : Measure K).prod (ν : Measure K))
        have hfin : IsFiniteMeasure m :=
          Measure.isFiniteMeasure_map ((μ : Measure K).prod (ν : Measure K)) _
        have hir : m.InnerRegular :=
          ⟨(innerRegular_prod_of_regular (μ : Measure K) (ν : Measure K)).innerRegular.map
            measurable_mul.aemeasurable (fun _ hs ↦ measurable_mul hs)
            (fun _ hK ↦ hK.image continuous_mul) (fun _ hs ↦ hs)⟩
        have hwr : m.WeaklyRegular :=
          Measure.InnerRegularWRT.weaklyRegular_of_finite m fun _ hU r hr ↦ by
            obtain ⟨C, hCU, hCc, hCr⟩ := hir.innerRegular hU.measurableSet r hr
            exact ⟨C, hCU, hCc.isClosed, hCr⟩
        exact { toIsFiniteMeasureOnCompacts := ⟨fun C _ ↦ measure_lt_top m C⟩
                toOuterRegular := hwr.toOuterRegular
                innerRegular := fun _ hU r hr ↦ hir.innerRegular hU.measurableSet r hr } }
  conv_add_left μ₁ μ₂ ν := by ext s hs; simp [Measure.add_prod, Measure.map_add _ _ measurable_mul]
  conv_add_right μ ν₁ ν₂ := by ext s hs; simp [Measure.prod_add, Measure.map_add _ _ measurable_mul]
  conv_smul_left c μ ν := by
    ext s hs; simp [Measure.prod_smul_left, Measure.map_apply measurable_mul hs]
  conv_smul_right c μ ν := by
    ext s hs; simp [Measure.prod_smul_right, Measure.map_apply measurable_mul hs]
  conv_assoc μ ν ρ := by
    ext s hs
    change (Measure.map (fun p : K × K ↦ p.1 * p.2) ((Measure.map (fun p : K × K ↦ p.1 * p.2)
          ((μ : Measure K).prod (ν : Measure K))).prod (ρ : Measure K))) s =
      (Measure.map (fun p : K × K ↦ p.1 * p.2)
        ((μ : Measure K).prod (Measure.map (fun p : K × K ↦ p.1 * p.2)
          ((ν : Measure K).prod (ρ : Measure K))))) s
    let E : Set (K × K) := (fun p : K × K ↦ p.1 * p.2) ⁻¹' s
    have hE : MeasurableSet E := measurable_mul hs
    have hmeas_sec : Measurable fun w : K ↦ (ρ : Measure K) (Prod.mk w ⁻¹' E) := by
      have h1 : (fun w : K ↦ (ρ : Measure K) (Prod.mk w ⁻¹' E)) =
          fun w : K ↦ ∫⁻ y : K, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y) ∂(ρ : Measure K) := by
        ext w; exact (lintegral_indicator_one ((measurable_const.prodMk measurable_id) hE)).symm
      rw [h1]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hE)
    have hmeas_comp : AEMeasurable (fun a : K × K ↦ (ρ : Measure K) (Prod.mk (a.1 * a.2) ⁻¹' E))
        ((μ : Measure K).prod (ν : Measure K)) := (hmeas_sec.comp measurable_mul).aemeasurable
    rw [Measure.map_apply measurable_mul hs, Measure.map_apply measurable_mul hs,
      Measure.prod_apply hE, Measure.prod_apply hE, lintegral_map hmeas_sec measurable_mul,
      lintegral_prod _ hmeas_comp]
    refine lintegral_congr fun x ↦ ?_
    have hE_x : MeasurableSet (Prod.mk x ⁻¹' E) := (measurable_const.prodMk measurable_id) hE
    rw [Measure.map_apply measurable_mul hE_x, Measure.prod_apply (measurable_mul hE_x)]
    exact lintegral_congr fun y ↦ by congr 1; ext z; simp [E, mul_assoc]
private theorem coe_conv_ofTopologicalSemigroup {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] [T2Space K] [BorelSpace K] [Semigroup K] [ContinuousMul K]
    [MeasurableMul₂ K] (μ ν : ConeMeasure K) :
    ((@ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K) μ ν : ConeMeasure K) : Measure K) =
      Measure.map (fun p : K × K ↦ p.1 * p.2) ((μ : Measure K).prod (ν : Measure K)) := rfl
/-- On a topological semigroup, convolution of Dirac masses equals the Dirac mass of the product:
$\delta_x * \delta_y = \delta_{xy}$. -/
theorem conv_dirac_ofTopologicalSemigroup {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] [Semigroup K] [ContinuousMul K] [MeasurableMul₂ K] (x y : K) :
    @ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K)
      (ConeMeasure.dirac x) (ConeMeasure.dirac y) = ConeMeasure.dirac (x * y) := by
  ext s hs; rw [coe_conv_ofTopologicalSemigroup, ConeMeasure.coe_dirac, ConeMeasure.coe_dirac,
    ConeMeasure.coe_dirac, Measure.map_apply measurable_mul hs, Measure.dirac_prod_dirac,
    Measure.dirac_apply' (x, y) (measurable_mul hs), Measure.dirac_apply' (x * y) hs]; rfl
/-- Existence of a compact set capturing all but `η` of the mass of a regular finite measure. -/
private theorem exists_compact_compl_lt {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] (ρ : ConeMeasure K) {η : ℝ} (hη : 0 < η) :
    ∃ C : Set K, IsCompact C ∧ (ρ : Measure K).real Cᶜ < η := by
  by_cases huniv : (ρ : Measure K) Set.univ = 0
  · exact ⟨∅, isCompact_empty, by simpa [Measure.real, huniv] using hη⟩
  · obtain ⟨C, -, hC_comp, hC_gt⟩ := isOpen_univ.exists_lt_isCompact
      (ENNReal.sub_lt_self (measure_ne_top _ _) huniv (ENNReal.ofReal_pos.2 (half_pos hη)).ne')
    refine ⟨C, hC_comp, (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_lt
      ((ENNReal.toReal_ofReal (half_pos hη).le).trans_lt (half_lt_self hη))⟩
    rw [measure_compl hC_comp.measurableSet (measure_ne_top _ _)]
    exact tsub_le_iff_tsub_le.mp hC_gt.le
/-- Tail integral bound for `1 - χ` in Jewett's cone topology. -/
private theorem tail_integral_lt_of_nhds {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [T2Space K] [BorelSpace K] {ρ ρ₀ : ConeMeasure K} {C : Set K} (hC_comp : IsCompact C)
    (χ : C_c(K, ℝ)) (hχ_one : ∀ x ∈ C, χ x = 1) (hχ_range : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    {η δ₀ : ℝ} (hC_lt : (ρ₀ : Measure K).real Cᶜ < η / 2) (hδ₀ : δ₀ ≤ η / 2)
    (hmass : |ρ.mass - ρ₀.mass| < δ₀)
    (hint_χ : |∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K)| < δ₀) :
    ∫ x, (1 - χ x) ∂(ρ : Measure K) < 2 * η := by
  have hη_pos : 0 < η := by have := measureReal_nonneg (μ := (ρ₀ : Measure K)) (s := Cᶜ); linarith
  have hρ₀_tail : ∫ x, (1 - χ x) ∂(ρ₀ : Measure K) ≤ (ρ₀ : Measure K).real Cᶜ := by
    rw [← integral_indicator_one hC_comp.measurableSet.compl]
    refine integral_mono ((integrable_const 1).sub χ.integrable)
      ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
        hC_comp.measurableSet.compl) fun x ↦ ?_
    by_cases hxC : x ∈ C <;> simp [hxC, hχ_one, (hχ_range x).1]
  have hsub : ∀ ω : ConeMeasure K,
      ∫ x, (1 - χ x) ∂(ω : Measure K) = ω.mass - ∫ x, χ x ∂(ω : Measure K) := fun ω ↦ by
    rw [integral_sub (integrable_const 1) χ.integrable]; simp [ConeMeasure.mass_def]
  have hdiff : |(∫ x, (1 - χ x) ∂(ρ : Measure K)) - (∫ x, (1 - χ x) ∂(ρ₀ : Measure K))| < η := by
    rw [hsub ρ, hsub ρ₀, show (ρ.mass - ∫ x, χ x ∂(ρ : Measure K)) -
      (ρ₀.mass - ∫ x, χ x ∂(ρ₀ : Measure K)) =
      (ρ.mass - ρ₀.mass) - (∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K)) by ring]
    linarith [abs_sub (ρ.mass - ρ₀.mass) (∫ x, χ x ∂(ρ : Measure K) - ∫ x, χ x ∂(ρ₀ : Measure K))]
  linarith [(abs_lt.mp hdiff).2]
/-- Integrability of $x \mapsto \chi_1(x) \int_K g(x, z)\,d\beta(z)$ for jointly measurable
bounded $g$. -/
private theorem integrable_mul_inner_integral {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] (χ₁ : C_c(K, ℝ)) (hχ₁ : ∀ x, χ₁ x ∈ Set.Icc (0 : ℝ) 1)
    (g : K → K → ℝ) (hg_meas : Measurable (fun p : K × K ↦ g p.1 p.2))
    {M : ℝ} (hg_bound : ∀ x z, |g x z| ≤ M) (α β : ConeMeasure K) :
    Integrable (fun x ↦ χ₁ x * ∫ z, g x z ∂(β : Measure K)) (α : Measure K) := by
  refine Integrable.of_bound (χ₁.continuous.aestronglyMeasurable.mul
    hg_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (M * β.mass) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ₁ x).1]
  have h2 : |∫ z, g x z ∂(β : Measure K)| ≤ M * β.mass :=
    (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      abs_nonneg _) (integrable_const _) (Eventually.of_forall fun z ↦ hg_bound x z)).trans_eq
      (by simp [ConeMeasure.mass_def, mul_comm]))
  exact (mul_le_mul (hχ₁ x).2 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
/-- Combined cutoff and partition-of-unity approximation for $\int f\,d(\alpha * \beta)$. -/
private theorem mul_integral_approx_of_cutoff {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [Semigroup K] [MeasurableMul₂ K]
    (f : C_c(K, ℝ)) {B : ℝ} (hB_pos : 0 < B) (hB_le : ∀ z : K, |f z| ≤ B)
    (χ₁ χ₂ : C_c(K, ℝ)) (hχ₁ : ∀ x, χ₁ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ₂ : ∀ y, χ₂ y ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (y : Fin n → K) (V : K → Set K) (φ : Fin n → C(K, ℝ))
    (hφ_supp : ∀ j, tsupport (φ j) ⊆ V (y j))
    (hφ_sum : ∀ z ∈ tsupport (χ₂ : K → ℝ), ∑ j : Fin n, φ j z = 1)
    (hφ_range : ∀ j z, φ j z ∈ Set.Icc (0 : ℝ) 1)
    (ψ : Fin n → C_c(K, ℝ)) (hψ : ∀ j z, ψ j z = χ₂ z * φ j z)
    (k : Fin n → C_c(K, ℝ)) (hk : ∀ j x, k j x = χ₁ x * f (x * y j))
    {δ η Mμ Mν : ℝ} (hδ_pos : 0 < δ) (hMμ_pos : 0 < Mμ) (hMν_pos : 0 < Mν)
    (hV_osc : ∀ j, ∀ x ∈ tsupport (χ₁ : K → ℝ), ∀ z ∈ V (y j), |f (x * z) - f (x * y j)| < δ)
    {α β : ConeMeasure K} (hαM : α.mass ≤ Mμ) (hβM : β.mass ≤ Mν)
    (hα_tail : ∫ x, (1 - χ₁ x) ∂(α : Measure K) ≤ 2 * η)
    (hβ_tail : ∫ y, (1 - χ₂ y) ∂(β : Measure K) ≤ 2 * η) :
    |(∫ z, f z ∂(Measure.map (fun p : K × K ↦ p.1 * p.2) ((α : Measure K).prod (β : Measure K)))) -
      ∑ j : Fin n, (∫ x, k j x ∂(α : Measure K)) * (∫ z, ψ j z ∂(β : Measure K))| ≤
      (2 * B * Mν + 2 * B * Mμ) * η + δ * Mν * Mμ := by
  have hbound_int : ∀ (ρ : Measure K) [IsFiniteMeasure ρ] (g : K → ℝ),
      Measurable g → (∀ z, |g z| ≤ B) → Integrable g ρ := fun ρ _ g hgm hgb ↦
    Integrable.of_bound hgm.aestronglyMeasurable B
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hgb z)
  have hψ_bound : ∀ j x z, |ψ j z * f (x * y j)| ≤ B := fun j x z ↦ by
    rw [hψ, abs_mul, abs_mul, abs_of_nonneg (hχ₂ z).1, abs_of_nonneg (hφ_range j z).1]
    exact (mul_le_mul ((mul_le_mul (hχ₂ z).2 (hφ_range j z).2 (hφ_range j z).1 zero_le_one).trans_eq
      (one_mul 1)) (hB_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hχ₂f_bound : ∀ x z, |χ₂ z * f (x * z)| ≤ B := fun x z ↦ by
    rw [abs_mul, abs_of_nonneg (hχ₂ z).1]
    exact ((mul_le_mul_of_nonneg_right (hχ₂ z).2 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hB_le (x * z))
  have hχ₂f_int := integrable_mul_inner_integral χ₁ hχ₁ (fun x z ↦ χ₂ z * f (x * z))
    ((χ₂.continuous.measurable.comp measurable_snd).mul
      (f.continuous.measurable.comp measurable_mul)) hχ₂f_bound α β
  have htrunc : |(∫ z, f z ∂(Measure.map (fun p : K × K ↦ p.1 * p.2)
            ((α : Measure K).prod (β : Measure K)))) -
        (∫ x, χ₁ x * (∫ z, χ₂ z * f (x * z) ∂(β : Measure K)) ∂(α : Measure K))| ≤
        (2 * B * Mν + 2 * B * Mμ) * η := by
    have htail2_nonneg : 0 ≤ ∫ z, (1 - χ₂ z) ∂(β : Measure K) :=
      integral_nonneg fun z ↦ sub_nonneg.mpr (hχ₂ z).2
    have hf_prod : Integrable (fun p : K × K ↦ f (p.1 * p.2))
        ((α : Measure K).prod (β : Measure K)) :=
      Integrable.of_bound (f.continuous.measurable.comp measurable_mul).aestronglyMeasurable B
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hB_le (p.1 * p.2))
    have hterm1 : Integrable (fun x ↦ (1 - χ₁ x) * (B * Mν)) (α : Measure K) :=
      ((integrable_const (1 : ℝ)).sub χ₁.integrable).mul_const (B * Mν)
    have hterm2 : Integrable (fun x ↦ χ₁ x * (B * ∫ z, (1 - χ₂ z) ∂(β : Measure K)))
        (α : Measure K) := χ₁.integrable.mul_const (B * ∫ z, (1 - χ₂ z) ∂(β : Measure K))
    rw [integral_map (f := (f : K → ℝ)) measurable_mul.aemeasurable
      f.continuous.aestronglyMeasurable, integral_prod _ hf_prod,
      ← integral_sub (Integrable.integral_prod_left hf_prod) hχ₂f_int]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hterm1.add hterm2)
      (Eventually.of_forall fun x ↦ ?_)).trans ?_)
    · dsimp only
      have hfx := hbound_int (β : Measure K) (fun z ↦ f (x * z))
        (f.continuous.measurable.comp (measurable_const.mul measurable_id)) fun z ↦ hB_le _
      have hχ₂fx := hbound_int (β : Measure K) (fun z ↦ χ₂ z * f (x * z))
        (χ₂.continuous.measurable.mul (f.continuous.measurable.comp
          (measurable_const.mul measurable_id))) fun z ↦ hχ₂f_bound x z
      have hinner : (∫ z, f (x * z) ∂(β : Measure K)) - (∫ z, χ₂ z * f (x * z) ∂(β : Measure K)) =
          ∫ z, (1 - χ₂ z) * f (x * z) ∂(β : Measure K) := by
        rw [← integral_sub hfx hχ₂fx]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      rw [show (∫ z, f (x * z) ∂(β : Measure K)) -
          χ₁ x * (∫ z, χ₂ z * f (x * z) ∂(β : Measure K)) =
          (1 - χ₁ x) * (∫ z, f (x * z) ∂(β : Measure K)) +
            χ₁ x * (∫ z, (1 - χ₂ z) * f (x * z) ∂(β : Measure K)) by rw [← hinner]; ring]
      have h1_nonneg : 0 ≤ 1 - χ₁ x := sub_nonneg.mpr (hχ₁ x).2
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h1_nonneg]
        exact mul_le_mul_of_nonneg_left (((abs_integral_le_integral_abs).trans
          ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const B) (Eventually.of_forall fun z ↦ hB_le _)).trans_eq
            (by simp [ConeMeasure.mass_def, mul_comm]))).trans
          (mul_le_mul_of_nonneg_left hβM hB_pos.le)) h1_nonneg
      · rw [abs_mul, abs_of_nonneg (hχ₁ x).1]
        have htail2_int : Integrable (fun z ↦ (1 - χ₂ z) * B) (β : Measure K) :=
          ((integrable_const 1).sub χ₂.integrable).mul_const B
        exact mul_le_mul_of_nonneg_left (((abs_integral_le_integral_abs).trans
          (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) htail2_int
            (Eventually.of_forall fun z ↦ by
              dsimp only; have h2 : 0 ≤ 1 - χ₂ z := sub_nonneg.mpr (hχ₂ z).2
              rw [abs_mul, abs_of_nonneg h2]
              exact mul_le_mul_of_nonneg_left (hB_le _) h2))).trans_eq
          (by rw [integral_mul_const, mul_comm])) (hχ₁ x).1
    · refine (integral_add hterm1 hterm2).trans_le ?_
      rw [integral_mul_const, integral_mul_const]
      have hχα : ∫ x, χ₁ x ∂(α : Measure K) ≤ Mμ :=
        (integral_mono χ₁.integrable (integrable_const 1) fun x ↦ (hχ₁ x).2).trans
          (by simpa [ConeMeasure.mass_def] using hαM)
      exact (add_le_add (mul_le_mul_of_nonneg_right hα_tail (by positivity))
        (mul_le_mul hχα (mul_le_mul_of_nonneg_left hβ_tail hB_pos.le)
          (mul_nonneg hB_pos.le htail2_nonneg) hMμ_pos.le)).trans_eq (by ring)
  have hpart : |(∫ x, χ₁ x * (∫ z, χ₂ z * f (x * z) ∂(β : Measure K)) ∂(α : Measure K)) -
        ∑ j : Fin n, (∫ x, k j x ∂(α : Measure K)) * (∫ z, ψ j z ∂(β : Measure K))| ≤
        δ * Mν * Mμ := by
    have hint_sum : ∀ {ρ : Measure K} {g : Fin n → K → ℝ}, (∀ j, Integrable (g j) ρ) →
        Integrable (fun z ↦ ∑ j : Fin n, g j z) ρ ∧
          ∫ z, (∑ j : Fin n, g j z) ∂ρ = ∑ j : Fin n, ∫ z, g j z ∂ρ := by
      intro ρ g hg; induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ⟨(hg j).add ih.1, (integral_add (hg j) ih.1).trans (congrArg _ ih.2)⟩
    have hint_k := fun j ↦ integrable_mul_inner_integral χ₁ hχ₁ (fun x z ↦ ψ j z * f (x * y j))
      (((ψ j).continuous.measurable.comp measurable_snd).mul
        (f.continuous.measurable.comp (measurable_fst.mul measurable_const))) (hψ_bound j) α β
    have hsum_eq : (∑ j : Fin n, (∫ x, k j x ∂(α : Measure K)) * (∫ z, ψ j z ∂(β : Measure K))) =
          ∫ x, χ₁ x *
            (∫ z, (∑ j : Fin n, ψ j z * f (x * y j)) ∂(β : Measure K)) ∂(α : Measure K) := by
      have hterm : ∀ j : Fin n, (∫ x, k j x ∂(α : Measure K)) * (∫ z, ψ j z ∂(β : Measure K)) =
            ∫ x, χ₁ x * (∫ z, ψ j z * f (x * y j) ∂(β : Measure K)) ∂(α : Measure K) := fun j ↦ by
        simp_rw [integral_mul_const]
        rw [show (fun x ↦ χ₁ x * ((∫ z, ψ j z ∂(β : Measure K)) * f (x * y j))) =
            fun x ↦ (∫ z, ψ j z ∂(β : Measure K)) * k j x from
          funext fun x ↦ by simp [hk j x]; ring, integral_const_mul, mul_comm]
      simp_rw [hterm]; rw [← (hint_sum hint_k).2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [(hint_sum fun j ↦ (ψ j).integrable.mul_const _).2, Finset.mul_sum]
    have hsum_bound : ∀ x z, |∑ j : Fin n, ψ j z * f (x * y j)| ≤ (n : ℝ) * B := fun x z ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hψ_bound j x z).trans_eq (by simp))
    have hint2 := integrable_mul_inner_integral χ₁ hχ₁ (fun x z ↦ ∑ j : Fin n, ψ j z * f (x * y j))
      (Finset.measurable_sum _ fun j _ ↦ ((ψ j).continuous.measurable.comp measurable_snd).mul
          (f.continuous.measurable.comp (measurable_fst.mul measurable_const))) hsum_bound α β
    rw [hsum_eq, ← integral_sub hχ₂f_int hint2]; simp_rw [← mul_sub]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const (δ * Mν))
      (Eventually.of_forall fun x ↦ ?_)).trans ?_)
    · dsimp only; rw [abs_mul, abs_of_nonneg (hχ₁ x).1]
      by_cases hxL₁ : x ∈ tsupport (χ₁ : K → ℝ)
      · have hχ₂fx := hbound_int (β : Measure K) (fun z ↦ χ₂ z * f (x * z))
          (χ₂.continuous.measurable.mul (f.continuous.measurable.comp
            (measurable_const.mul measurable_id))) fun z ↦ hχ₂f_bound x z
        rw [← integral_sub hχ₂fx (hint_sum fun j ↦ (ψ j).integrable.mul_const _).1]
        have hin_abs :
            |∫ z, (χ₂ z * f (x * z) - ∑ j : Fin n, ψ j z * f (x * y j)) ∂(β : Measure K)| ≤
              δ * Mν := by
          refine ((abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const δ)
            (Eventually.of_forall fun z ↦ ?_)).trans_eq
            (by simp [ConeMeasure.mass_def, mul_comm]))).trans
            (mul_le_mul_of_nonneg_left hβM hδ_pos.le)
          dsimp only; by_cases hzL₂ : z ∈ tsupport (χ₂ : K → ℝ)
          · have hsum_one := hφ_sum z hzL₂
            rw [show χ₂ z * f (x * z) - ∑ j : Fin n, ψ j z * f (x * y j) =
                χ₂ z * ∑ j : Fin n, φ j z * (f (x * z) - f (x * y j)) by
              calc χ₂ z * f (x * z) - ∑ j : Fin n, ψ j z * f (x * y j)
                  = χ₂ z * ((∑ j : Fin n, φ j z) * f (x * z)) -
                      ∑ j : Fin n, χ₂ z * (φ j z * f (x * y j)) := by
                    rw [hsum_one, one_mul]; simp [hψ, mul_assoc]
                _ = χ₂ z * ∑ j : Fin n, φ j z * (f (x * z) - f (x * y j)) := by
                    rw [Finset.sum_mul, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
                    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring,
              abs_mul, abs_of_nonneg (hχ₂ z).1]
            calc χ₂ z * |∑ j : Fin n, φ j z * (f (x * z) - f (x * y j))|
                ≤ 1 * ∑ j : Fin n, |φ j z * (f (x * z) - f (x * y j))| :=
                  mul_le_mul (hχ₂ z).2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
              _ ≤ ∑ j : Fin n, φ j z * δ := by
                  rw [one_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (hφ_range j z).1]
                  by_cases hφ0 : φ j z = 0
                  · simp [hφ0]
                  · exact mul_le_mul_of_nonneg_left
                      (hV_osc j x hxL₁ z (hφ_supp j (subset_tsupport _ hφ0))).le (hφ_range j z).1
              _ = δ := by rw [← Finset.sum_mul, hsum_one, one_mul]
          · simp [hψ, image_eq_zero_of_notMem_tsupport hzL₂, hδ_pos.le]
        exact ((mul_le_mul_of_nonneg_right (hχ₁ x).2 (abs_nonneg _)).trans_eq (one_mul _)).trans
          hin_abs
      · simp [image_eq_zero_of_notMem_tsupport hxL₁, mul_nonneg hδ_pos.le hMν_pos.le]
    · simp only [integral_const, Measure.real, smul_eq_mul]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hαM (mul_nonneg hδ_pos.le hMν_pos.le)
  exact (abs_sub_le _ _ _).trans (add_le_add htrunc hpart)
/-- Canonical `Semihypergroup` structure on a locally compact Hausdorff Borel topological
semigroup. -/
@[instance_reducible]
def semihypergroupOfTopologicalSemigroup (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [LocallyCompactSpace K] [T2Space K] [BorelSpace K]
    [Semigroup K] [ContinuousMul K] [MeasurableMul₂ K] : Semihypergroup K where
  toConeConv := coneConvOfTopologicalSemigroup K
  continuous_conv := by
    rw [ConeMeasure.isInducing_mass_integral.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun f ↦ ?_)
    · rw [show (fun p : ConeMeasure K × ConeMeasure K ↦
          (@ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K) p.1 p.2).mass) =
          fun p ↦ p.1.mass * p.2.mass from funext fun p ↦ by
        simp only [ConeMeasure.mass_def, Measure.real,
          coe_conv_ofTopologicalSemigroup]
        rw [Measure.map_apply measurable_mul MeasurableSet.univ, Set.preimage_univ,
          Measure.prod_apply MeasurableSet.univ]
        simp only [Set.preimage_univ, lintegral_const, mul_comm, ENNReal.toReal_mul]]
      exact (ConeMeasure.continuous_mass.comp continuous_fst).mul
        (ConeMeasure.continuous_mass.comp continuous_snd)
    · rw [continuous_iff_continuousAt]; rintro ⟨μ₀, ν₀⟩
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_iff_exists_mem]
      obtain ⟨B₀, hB₀⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        f.continuous.continuousOn
      let B : ℝ := max B₀ 0 + 1; have hB_pos : 0 < B := by positivity
      have hB_le : ∀ z : K, |f z| ≤ B := fun z ↦ by
        by_cases hz : z ∈ tsupport (f : K → ℝ)
        · exact (Real.norm_eq_abs _ ▸ hB₀ z hz).trans
            ((le_max_left B₀ 0).trans (le_add_of_nonneg_right zero_le_one))
        · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact hB_pos.le
      let Mμ : ℝ := μ₀.mass + 1; let Mν : ℝ := ν₀.mass + 1
      have hMμ_pos : 0 < Mμ := by positivity [μ₀.mass_nonneg]
      have hMν_pos : 0 < Mν := by positivity [ν₀.mass_nonneg]
      let Kscale : ℝ := 6 * B * Mν + 6 * B * Mμ + 1; have hKscale_pos : 0 < Kscale := by positivity
      let η : ℝ := min 1 (ε / (3 * Kscale))
      have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
      obtain ⟨C₁, hC₁_comp, hC₁_compl⟩ := exists_compact_compl_lt μ₀ (half_pos hη_pos)
      obtain ⟨C₂, hC₂_comp, hC₂_compl⟩ := exists_compact_compl_lt ν₀ (half_pos hη_pos)
      obtain ⟨χ₁, hχ₁_one, hχ₁_comp, _, hχ₁_range⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hC₁_comp isOpen_univ (Set.subset_univ _)
      obtain ⟨χ₂, hχ₂_one, hχ₂_comp, _, hχ₂_range⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hC₂_comp isOpen_univ (Set.subset_univ _)
      let χ₁c : C_c(K, ℝ) := ⟨χ₁, hχ₁_comp⟩; let χ₂c : C_c(K, ℝ) := ⟨χ₂, hχ₂_comp⟩
      let δ : ℝ := ε / (6 * Mμ * Mν); have hδ_pos : 0 < δ := div_pos hε (by positivity)
      have htube : ∀ y₀ : K, ∃ V : Set K, IsOpen V ∧ y₀ ∈ V ∧
          ∀ x ∈ tsupport (χ₁ : K → ℝ), ∀ y ∈ V, |f (x * y) - f (x * y₀)| < δ := fun y₀ ↦ by
        obtain ⟨U, V, _, hV_open, hC₁U, hy₀V, hWV⟩ := generalized_tube_lemma
          (hχ₁_comp : IsCompact (tsupport (χ₁ : K → ℝ))) isCompact_singleton
          (isOpen_lt ((f.continuous.comp continuous_mul).sub
            (f.continuous.comp (continuous_fst.mul continuous_const))).abs continuous_const)
          (by rintro ⟨x, y⟩ ⟨_, hy⟩; change y = y₀ at hy; subst y
              change |f (x * y₀) - f (x * y₀)| < δ; rw [sub_self, abs_zero]; exact hδ_pos)
        exact ⟨V, hV_open, hy₀V (Set.mem_singleton y₀),
          fun x hxL y hyV ↦ @hWV (x, y) ⟨hC₁U hxL, hyV⟩⟩
      choose V hV_open hy₀V hV_osc using htube; obtain ⟨t, _, ht_fin, hL₂_sub⟩ :=
        (hχ₂_comp : IsCompact (tsupport (χ₂ : K → ℝ))).elim_finite_subcover_image
          (fun y _ ↦ hV_open y) (fun y hy ↦ mem_biUnion hy (hy₀V y))
      let ft := ht_fin.toFinset; let n := ft.card
      let y : Fin n → K := fun j ↦ (ft.equivFin.symm j).1
      have hL₂_cover : tsupport (χ₂ : K → ℝ) ⊆ ⋃ j : Fin n, V (y j) := by
        intro z hz; obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (hL₂_sub hz)
        exact mem_iUnion.2 ⟨ft.equivFin ⟨w, ht_fin.mem_toFinset.mpr hwt⟩, by simpa [y] using hzw⟩
      obtain ⟨φ, hφ_supp, hφ_sum, hφ_range, hφ_comp⟩ :=
        exists_continuous_sum_one_of_isOpen_isCompact (fun j : Fin n ↦ hV_open (y j))
          hχ₂_comp hL₂_cover
      let ψ : Fin n → C_c(K, ℝ) := fun j ↦ ⟨χ₂ * φ j, (hφ_comp j).mul_left⟩
      let k : Fin n → C_c(K, ℝ) := fun j ↦ ⟨⟨fun x ↦ χ₁ x * f (x * y j),
          χ₁.continuous.mul (f.continuous.comp (continuous_id.mul continuous_const))⟩,
          HasCompactSupport.mul_right hχ₁_comp⟩
      let S : ConeMeasure K × ConeMeasure K → ℝ :=
        fun p ↦ ∑ j : Fin n, (∫ x, k j x ∂(p.1 : Measure K)) * (∫ z, ψ j z ∂(p.2 : Measure K))
      have hS_cont : Continuous S := by
        classical
        change Continuous fun p : ConeMeasure K × ConeMeasure K ↦
          ∑ j ∈ (Finset.univ : Finset (Fin n)),
            (∫ x, k j x ∂(p.1 : Measure K)) * (∫ z, ψ j z ∂(p.2 : Measure K))
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (((ConeMeasure.continuous_integral_compactlySupported (k j)).comp
            continuous_fst).mul
            ((ConeMeasure.continuous_integral_compactlySupported (ψ j)).comp
              continuous_snd)).add ih
      let δ₀ : ℝ := η / 2; have hδ₀_pos : 0 < δ₀ := half_pos hη_pos
      have hball : ∀ {g : ConeMeasure K × ConeMeasure K → ℝ}
          (hg : Continuous g) {r : ℝ} (hr : 0 < r),
          {p | |g p - g (μ₀, ν₀)| < r} ∈ 𝓝 (μ₀, ν₀) := fun {g} hg {r} hr ↦ by
        have hmem : (μ₀, ν₀) ∈ g ⁻¹' Metric.ball (g (μ₀, ν₀)) r := by
          rw [Set.mem_preimage, Metric.mem_ball, dist_self]; exact hr
        convert (Metric.isOpen_ball.preimage hg).mem_nhds hmem using 1; ext p; simp [Real.dist_eq]
      refine ⟨{p | |p.1.mass - μ₀.mass| < δ₀ ∧
          |∫ x, χ₁c x ∂(p.1 : Measure K) - ∫ x, χ₁c x ∂(μ₀ : Measure K)| < δ₀ ∧
          |p.2.mass - ν₀.mass| < δ₀ ∧
          |∫ z, χ₂c z ∂(p.2 : Measure K) - ∫ z, χ₂c z ∂(ν₀ : Measure K)| < δ₀ ∧
          |S p - S (μ₀, ν₀)| < ε / 3},
        Filter.inter_mem (hball (ConeMeasure.continuous_mass.comp continuous_fst) hδ₀_pos)
          (Filter.inter_mem
            (hball ((ConeMeasure.continuous_integral_compactlySupported χ₁c).comp continuous_fst)
              hδ₀_pos)
            (Filter.inter_mem (hball (ConeMeasure.continuous_mass.comp continuous_snd) hδ₀_pos)
              (Filter.inter_mem
                (hball ((ConeMeasure.continuous_integral_compactlySupported χ₂c).comp
                  continuous_snd) hδ₀_pos)
                (hball hS_cont (div_pos hε zero_lt_three))))),
        fun ⟨μ, ν⟩ ⟨hμm, hμχ, hνm, hνχ, hSdiff⟩ ↦ ?_⟩
      rw [Real.dist_eq]; dsimp only; have hη_le1 : η ≤ 1 := min_le_left _ _
      have hμM : μ.mass ≤ Mμ := by have := (abs_lt.mp hμm).2; dsimp [Mμ, δ₀] at *; linarith
      have hνM : ν.mass ≤ Mν := by have := (abs_lt.mp hνm).2; dsimp [Mν, δ₀] at *; linarith
      have h0_lt : |(0 : ℝ)| < δ₀ := by rw [abs_zero]; exact hδ₀_pos
      have hμ_tail := tail_integral_lt_of_nhds hC₁_comp χ₁c hχ₁_one hχ₁_range hC₁_compl le_rfl
        hμm hμχ
      have hν_tail := tail_integral_lt_of_nhds hC₂_comp χ₂c hχ₂_one hχ₂_range hC₂_compl le_rfl
        hνm hνχ
      have hμ₀_tail := tail_integral_lt_of_nhds (ρ := μ₀) hC₁_comp χ₁c hχ₁_one hχ₁_range
        hC₁_compl le_rfl (by rw [sub_self]; exact h0_lt) (by rw [sub_self]; exact h0_lt)
      have hν₀_tail := tail_integral_lt_of_nhds (ρ := ν₀) hC₂_comp χ₂c hχ₂_one hχ₂_range
        hC₂_compl le_rfl (by rw [sub_self]; exact h0_lt) (by rw [sub_self]; exact h0_lt)
      have happrox := fun {α β : ConeMeasure K} (hαM : α.mass ≤ Mμ) (hβM : β.mass ≤ Mν)
          (hαt : ∫ x, (1 - χ₁c x) ∂(α : Measure K) ≤ 2 * η)
          (hβt : ∫ y, (1 - χ₂c y) ∂(β : Measure K) ≤ 2 * η) ↦
        mul_integral_approx_of_cutoff f hB_pos hB_le χ₁c χ₂c hχ₁_range hχ₂_range y V φ hφ_supp
          (fun z hz ↦ by simpa [Finset.sum_apply] using hφ_sum hz) hφ_range ψ (fun _ _ ↦ rfl)
          k (fun _ _ ↦ rfl) hδ_pos hMμ_pos hMν_pos (fun j ↦ hV_osc (y j)) hαM hβM hαt hβt
      have happrox_μν := happrox hμM hνM hμ_tail.le hν_tail.le
      have happrox_μ₀ν₀ := happrox (by dsimp [Mμ]; linarith) (by dsimp [Mν]; linarith)
        hμ₀_tail.le hν₀_tail.le
      have hδ_eq : δ * Mν * Mμ = ε / 6 := by dsimp [δ]; field_simp [hMμ_pos.ne', hMν_pos.ne']
      have hle_K : 2 * (2 * B * Mν + 2 * B * Mμ) ≤ Kscale := by dsimp [Kscale]; linarith
      have htail_eps : 2 * ((2 * B * Mν + 2 * B * Mμ) * η) ≤ ε / 3 := by
        calc 2 * ((2 * B * Mν + 2 * B * Mμ) * η) = (2 * (2 * B * Mν + 2 * B * Mμ)) * η := by ring
          _ ≤ Kscale * η := mul_le_mul_of_nonneg_right hle_K hη_pos.le
          _ ≤ Kscale * (ε / (3 * Kscale)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
              hKscale_pos.le
          _ = ε / 3 := by field_simp [hKscale_pos.ne']
      let I_μν :=
        ∫ z, f z ∂(@ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K) μ ν : Measure K)
      let I_μ₀ν₀ :=
        ∫ z, f z ∂(@ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K) μ₀ ν₀ : Measure K)
      have h1 : |I_μν - S (μ, ν)| ≤ (2 * B * Mν + 2 * B * Mμ) * η + δ * Mν * Mμ := happrox_μν
      have h2 : |I_μ₀ν₀ - S (μ₀, ν₀)| ≤ (2 * B * Mν + 2 * B * Mμ) * η + δ * Mν * Mμ := happrox_μ₀ν₀
      have htri : |I_μν - I_μ₀ν₀| ≤
          |I_μν - S (μ, ν)| + |S (μ, ν) - S (μ₀, ν₀)| + |I_μ₀ν₀ - S (μ₀, ν₀)| := by
        linarith [abs_sub_le I_μν (S (μ₀, ν₀)) I_μ₀ν₀, abs_sub_le I_μν (S (μ, ν)) (S (μ₀, ν₀)),
          abs_sub_comm (S (μ₀, ν₀)) I_μ₀ν₀]
      exact htri.trans_lt (by linarith)
  dirac_conv_mem_probSet x y := by
    rw [conv_dirac_ofTopologicalSemigroup]; exact ConeMeasure.dirac_mem_probSet (x * y)
  isCompact_support_dirac_conv x y := by
    rw [conv_dirac_ofTopologicalSemigroup, ConeMeasure.coe_dirac, Measure.support_dirac,
      closure_singleton]; exact isCompact_singleton
  continuous_support_dirac_conv h := by
    have hfun : (fun p : K × K ↦ (⟨(@ConeConv.conv K _ _ (coneConvOfTopologicalSemigroup K)
              (ConeMeasure.dirac p.1) (ConeMeasure.dirac p.2) : Measure K).support,
            h p.1 p.2⟩ : TopologicalSpace.Compacts K)) =
        fun p : K × K ↦ ({p.1 * p.2} : TopologicalSpace.Compacts K) := by
      funext p; ext z; simp [conv_dirac_ofTopologicalSemigroup, Measure.support_dirac]
    rw [hfun]; exact TopologicalSpace.Compacts.continuous_singleton.comp continuous_mul
/-- The center of a locally compact Hausdorff Borel topological semigroup is the whole space. -/
theorem semihypergroupCenter_ofTopologicalSemigroup (K : Type*) [TopologicalSpace K]
    [MeasurableSpace K] [T2Space K] [BorelSpace K]
    [Semigroup K] [ContinuousMul K] [MeasurableMul₂ K] :
    @semihypergroupCenter K _ _ _ _ (coneConvOfTopologicalSemigroup K) = Set.univ := by
  ext x; simp only [semihypergroupCenter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro y
  exact ⟨⟨x * y, by simp [conv_dirac_ofTopologicalSemigroup, Measure.support_dirac]⟩,
    ⟨y * x, by simp [conv_dirac_ofTopologicalSemigroup, Measure.support_dirac]⟩⟩
/-- Canonical `Hypergroup` structure on a locally compact Hausdorff Borel topological group,
with identity $1$ and involution $x \mapsto x^{-1}$. -/
@[instance_reducible]
def hypergroupOfTopologicalGroup (G : Type*) [TopologicalSpace G] [MeasurableSpace G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [MeasurableMul₂ G] : Hypergroup G :=
  let instTI : TopologicalInvolution G := ⟨Homeomorph.inv G, inv_inv⟩
  let instHI : @HasIdentity G _ _ _ _ (coneConvOfTopologicalSemigroup G) :=
    @HasIdentity.mk G _ _ _ _ (coneConvOfTopologicalSemigroup G) ⟨1, fun x ↦
      ⟨by rw [conv_dirac_ofTopologicalSemigroup, one_mul],
       by rw [conv_dirac_ofTopologicalSemigroup, mul_one]⟩⟩
  let instSI : @SemihypergroupInvolution G _ _ _ (coneConvOfTopologicalSemigroup G) :=
    @SemihypergroupInvolution.ofDirac G _ _ _ _ _
      (semihypergroupOfTopologicalSemigroup G) instTI fun x y ↦ by
        rw [conv_dirac_ofTopologicalSemigroup, @invMeasure_dirac G _ _ _ instTI _,
          conv_dirac_ofTopologicalSemigroup]
        exact congrArg ConeMeasure.dirac (mul_inv_rev x y)
  { toSemihypergroup := semihypergroupOfTopologicalSemigroup G
    toHasIdentity := instHI
    toSemihypergroupInvolution := instSI
    id_mem_support_conv_dirac_iff := fun x y ↦ by
      have hid1 : @HasIdentity.id G _ _ _ _ (coneConvOfTopologicalSemigroup G) instHI = (1 : G) :=
        (@HasIdentity.id_unique G _ _ _ _ (coneConvOfTopologicalSemigroup G) instHI (1 : G)
          fun z ↦ ⟨by rw [conv_dirac_ofTopologicalSemigroup, one_mul],
            by rw [conv_dirac_ofTopologicalSemigroup, mul_one]⟩).symm
      change @HasIdentity.id G _ _ _ _ (coneConvOfTopologicalSemigroup G) instHI ∈
        (@ConeConv.conv G _ _ (coneConvOfTopologicalSemigroup G)
          (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure G).support ↔ x = y⁻¹
      rw [hid1, conv_dirac_ofTopologicalSemigroup, ConeMeasure.coe_dirac, Measure.support_dirac,
        closure_singleton, Set.mem_singleton_iff, eq_comm, mul_eq_one_iff_eq_inv] }
/-- The center of a locally compact Hausdorff Borel topological group viewed as a hypergroup is
the whole group. -/
theorem semihypergroupCenter_ofTopologicalGroup (G : Type*) [TopologicalSpace G]
    [MeasurableSpace G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [MeasurableMul₂ G] :
    @semihypergroupCenter G _ _ _ _ (hypergroupOfTopologicalGroup G).toConeConv =
      Set.univ :=
  semihypergroupCenter_ofTopologicalSemigroup G
/-- Canonical hypergroup structure on the one-point space `PUnit.{u + 1}`, providing a
non-degeneracy witness for `HarmonicAnalysis.Hypergroup`. -/
@[instance_reducible]
def hypergroupPUnit.{u} : Hypergroup PUnit.{u + 1} := hypergroupOfTopologicalGroup PUnit.{u + 1}
/-- `HarmonicAnalysis.Hypergroup` is inhabited on `PUnit.{u + 1}`. -/
theorem nonempty_hypergroup_punit.{u} : Nonempty (Hypergroup PUnit.{u + 1}) := ⟨hypergroupPUnit.{u}⟩
/-- Every element of `PUnit.{u + 1}` belongs to its semihypergroup center. -/
theorem semihypergroupCenter_punit.{u} :
    @semihypergroupCenter PUnit.{u + 1} _ _ _ _ hypergroupPUnit.{u}.toConeConv =
      Set.univ :=
  semihypergroupCenter_ofTopologicalGroup PUnit.{u + 1}
end TopologicalSemigroupAndGroup
end HarmonicAnalysis
