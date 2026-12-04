module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.Weights
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Modulated Locally Compact Abelian Groups and Fubini Tensor Decomposition

This module develops the group-theoretic, measure-theoretic, and Hilbert-tensor infrastructure
lifting Hardy–Sobolev spaces $W_b^{s,2}(\mathbb{R}_{>0})$ and their support splittings from
$\mathbb{R}_{>0}$ to modulated locally compact abelian groups $G \simeq G_1 \times \mathbb{R}_{>0}$:

1. **Hilbert tensor functoriality for orthogonally split short exact sequences**:
   For complete complex Hilbert spaces $H, A, B, C$ and a split short exact diagram
   $0 \to A \xrightarrow{i} B \xrightarrow{p} C \to 0$ with linear isometries $i, j$ and continuous
   retractions $p, q$, the right-tensored map $\mathrm{id}_H \mathbin{\widehat{\otimes}} i$ upgrades
   to a closed-range linear isometry `hilbertTensorLeftInclₗᵢ H i`, and
   $0 \to H \mathbin{\widehat{\otimes}} A \to H \mathbin{\widehat{\otimes}} B \to
   H \mathbin{\widehat{\otimes}} C \to 0$ is exact with a surjective, open right arrow.
2. **Canonical `ModulatedLCAGroup` structure and Fubini Hilbert tensor unitary**:
   Packages a locally compact Hausdorff second-countable Borel abelian group $G$ with a continuous
   norm homomorphism `norm : G →ₜ* ℝ≥0ˣ`, a continuous splitting section `sectionHom : ℝ≥0ˣ →ₜ* G`,
   compact unit group $G_1 = \ker(\mathrm{norm})$, and a finite Borel measure on $G_1$. Establishes
   the topological group splitting `splitEquiv : G ≃ₜ* M.UnitGroup × ℝ≥0ˣ`, properness of `norm`,
   the weighted $b$-line measures `nnrealUnitsBLineMeasure` and `groupBLineMeasure`, the density
   identity `groupBLineMeasure_eq_withDensity`, the Fubini Hilbert tensor unitary
   `groupBLineFubiniEquiv`, and full compatibility with support subspaces and the top-row exact
   sequence on $G$.
3. **Concrete non-degenerate instances**:
   Constructs `modulatedNNRealUnits : ModulatedLCAGroup ℝ≥0ˣ` (Dirac unit measure) and the genuine
   infinite compact-kernel instance `modulatedComplexUnits : ModulatedLCAGroup ℂˣ` with
   `UnitGroup ≃ₜ* Circle`, normalized probability Haar measure, and nontriviality of
   `Lp ℂ 2 modulatedComplexUnits.unitMeasure`.

## Main declarations

* `MeasureTheory.HardySobolev.hilbertTensorLeftInclₗᵢ`,
  `MeasureTheory.HardySobolev.isClosed_range_hilbertTensorLeftInclₗᵢ`,
  `MeasureTheory.HardySobolev.hilbertTensor_shortExact_ker_eq_range`,
  `MeasureTheory.HardySobolev.hilbertTensor_shortExact_surjective`,
  `MeasureTheory.HardySobolev.hilbertTensor_shortExact_isOpenMap`.
* `MeasureTheory.HardySobolev.ModulatedLCAGroup`,
  `MeasureTheory.HardySobolev.ModulatedLCAGroup.UnitGroup`,
  `MeasureTheory.HardySobolev.ModulatedLCAGroup.normReal`,
  `MeasureTheory.HardySobolev.ModulatedLCAGroup.splitEquiv`,
  `MeasureTheory.HardySobolev.ModulatedLCAGroup.isProperMap_norm`.
* `MeasureTheory.HardySobolev.nnrealUnitsBLineMeasure`,
  `MeasureTheory.HardySobolev.nnrealUnitsBLineEquiv`,
  `MeasureTheory.HardySobolev.groupIntervalWeight`,
  `MeasureTheory.HardySobolev.groupIntervalSmoothWeight`,
  `MeasureTheory.HardySobolev.groupBLineWeight`,
  `MeasureTheory.HardySobolev.groupBLineMeasure`,
  `MeasureTheory.HardySobolev.groupHaarMeasure`,
  `MeasureTheory.HardySobolev.groupBLineMeasure_eq_withDensity`,
  `MeasureTheory.HardySobolev.GroupBLineSpace`.
* `MeasureTheory.HardySobolev.groupBLineFubiniEquiv`,
  `MeasureTheory.HardySobolev.inner_groupBLineFubiniEquiv_tmul`,
  `MeasureTheory.HardySobolev.coeFn_groupBLineFubiniEquiv_tmul`,
  `MeasureTheory.HardySobolev.groupSupportSubspace`,
  `MeasureTheory.HardySobolev.groupCompactSupportSubspace`,
  `MeasureTheory.HardySobolev.groupLowerBoundedSubspace`,
  `MeasureTheory.HardySobolev.groupGeOneSubspace`,
  `MeasureTheory.HardySobolev.groupBLineFubiniEquiv_comp_indicatorCLM`,
  `MeasureTheory.HardySobolev.groupCompactSupportFubiniEquiv`,
  `MeasureTheory.HardySobolev.groupLowerBoundedFubiniEquiv`,
  `MeasureTheory.HardySobolev.groupGeOneFubiniEquiv`,
  `MeasureTheory.HardySobolev.groupCompactToLowerBoundedₗᵢ`,
  `MeasureTheory.HardySobolev.groupLowerBoundedToGeOneL`,
  `MeasureTheory.HardySobolev.groupLowerBoundedToCompactL`,
  `MeasureTheory.HardySobolev.group_shortExact`.
* `MeasureTheory.HardySobolev.modulatedNNRealUnits`,
  `MeasureTheory.HardySobolev.modulatedComplexUnits`,
  `MeasureTheory.HardySobolev.complexUnitsKerEquivCircle`,
  `MeasureTheory.HardySobolev.instNontrivialLpUnitMeasureComplexUnits`.

## Source correspondence

Modulated locally compact abelian group splitting, Fubini Hilbert tensor identification, and
support-subspace short exact sequence lifting the $\mathbb{R}_{>0}$ theory to $G$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory.HardySobolev

/-! ### Auxiliary topological and Borel instances on `Units` -/

section UnitsInstances

/-- The group of units of a second-countable topological monoid is second-countable. -/
scoped instance instSecondCountableTopologyUnits {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The group of units of a Borel `GroupWithZero` with continuous inversion is a Borel space. -/
scoped instance instBorelSpaceUnits {G₀ : Type*} [GroupWithZero G₀] [t : TopologicalSpace G₀]
    [ContinuousInv₀ G₀] [m : MeasurableSpace G₀] [hB : BorelSpace G₀] : BorelSpace G₀ˣ := by
  refine ⟨?_⟩
  have htop : (inferInstance : TopologicalSpace G₀ˣ) =
      TopologicalSpace.induced (Units.val : G₀ˣ → G₀) t :=
    (Units.isEmbedding_val₀ (G₀ := G₀)).eq_induced
  change MeasurableSpace.comap (Units.val : G₀ˣ → G₀) m = @borel G₀ˣ inferInstance
  rw [hB.measurable_eq, htop, borel_comap]

end UnitsInstances

/-! ### 1. Hilbert tensor functoriality for orthogonally split short exact sequences -/

section HilbertTensorShortExact

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left-tensoring a linear isometry `i : A →ₗᵢ[ℂ] B` between complete Hilbert spaces with the
identity on `H` yields a linear isometry `HilbertTensor ℂ H A →ₗᵢ[ℂ] HilbertTensor ℂ H B`. -/
noncomputable def hilbertTensorLeftInclₗᵢ
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (i : A →ₗᵢ[ℂ] B) :
    HilbertTensor ℂ H A →ₗᵢ[ℂ] HilbertTensor ℂ H B where
  toLinearMap := (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap).toLinearMap
  norm_map' u := by
    have hadj : i.toContinuousLinearMap.adjoint ∘L i.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ A := by
      refine ContinuousLinearMap.ext fun a₁ ↦ ext_inner_right ℂ fun a₂ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
        i.inner_map_map]
    have hTadj :
        (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap).adjoint ∘L
          HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (HilbertTensor ℂ H A) := by
      rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
        ContinuousLinearMap.id_comp, hadj, HilbertTensor.mapL_id_id]
    have hinner :
        ⟪HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u,
          HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hu := congrArg (fun T : HilbertTensor ℂ H A →L[ℂ] HilbertTensor ℂ H A ↦ T u) hTadj
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu
      rw [hu]
    have hsq : ‖HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hre := congrArg RCLike.re hinner
      simpa only [inner_self_eq_norm_sq] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise evaluation of `hilbertTensorLeftInclₗᵢ H i`. -/
@[simp]
theorem hilbertTensorLeftInclₗᵢ_apply
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (i : A →ₗᵢ[ℂ] B) (u : HilbertTensor ℂ H A) :
    hilbertTensorLeftInclₗᵢ H i u = HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u := by
  rfl

/-- As a continuous linear map, `hilbertTensorLeftInclₗᵢ H i` equals
`HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap`. -/
@[simp]
theorem toContinuousLinearMap_hilbertTensorLeftInclₗᵢ
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (i : A →ₗᵢ[ℂ] B) :
    (hilbertTensorLeftInclₗᵢ H i).toContinuousLinearMap =
      HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Action of `hilbertTensorLeftInclₗᵢ H i` on completed pure tensors. -/
theorem hilbertTensorLeftInclₗᵢ_tmul
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (i : A →ₗᵢ[ℂ] B) (x : H) (a : A) :
    hilbertTensorLeftInclₗᵢ H i (HilbertTensor.tmul ℂ x a) =
      HilbertTensor.tmul ℂ x (i a) := by
  simp

/-- The linear isometry `hilbertTensorLeftInclₗᵢ H i` has closed range. -/
theorem isClosed_range_hilbertTensorLeftInclₗᵢ
    {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (i : A →ₗᵢ[ℂ] B) :
    IsClosed (Set.range (hilbertTensorLeftInclₗᵢ H i)) :=
  (hilbertTensorLeftInclₗᵢ H i).isometry.isUniformInducing.isComplete_range.isClosed

/-- Direct-sum decomposition lifted to the completed Hilbert tensor product with `H`. -/
theorem hilbertTensor_shortExact_decomp
    {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C) (q : B →L[ℂ] A)
    (hdecomp : ∀ b : B, b = i (q b) + j (p b)) (w : HilbertTensor ℂ H B) :
    w = HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap
          (HilbertTensor.mapL (.id ℂ H) q w) +
        HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap
          (HilbertTensor.mapL (.id ℂ H) p w) := by
  have hid :
      i.toContinuousLinearMap.comp q + j.toContinuousLinearMap.comp p =
        ContinuousLinearMap.id ℂ B := by
    refine ContinuousLinearMap.ext fun b ↦ ?_
    exact (hdecomp b).symm
  have hmap :
      (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap).comp
          (HilbertTensor.mapL (.id ℂ H) q) +
        (HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap).comp
          (HilbertTensor.mapL (.id ℂ H) p) =
        ContinuousLinearMap.id ℂ (HilbertTensor ℂ H B) := by
    rw [← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp,
      ← HilbertTensor.mapL_add_right, hid, HilbertTensor.mapL_id_id]
  have hw := congrArg (fun T : HilbertTensor ℂ H B →L[ℂ] HilbertTensor ℂ H B ↦ T w) hmap
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hw.symm

/-- Exactness in the middle of the tensored split short exact sequence:
`ker (id_H ⊗̂ p) = range (id_H ⊗̂ i)`. -/
theorem hilbertTensor_shortExact_ker_eq_range
    {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C) (q : B →L[ℂ] A)
    (hpi : p.comp i.toContinuousLinearMap = 0)
    (hdecomp : ∀ b : B, b = i (q b) + j (p b)) :
    LinearMap.ker (HilbertTensor.mapL (.id ℂ H) p).toLinearMap =
      LinearMap.range (hilbertTensorLeftInclₗᵢ H i).toLinearMap := by
  ext w
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range,
    LinearIsometry.coe_toLinearMap, hilbertTensorLeftInclₗᵢ_apply]
  constructor
  · intro hw
    refine ⟨HilbertTensor.mapL (.id ℂ H) q w, ?_⟩
    have hd := hilbertTensor_shortExact_decomp H i j p q hdecomp w
    rw [hw, map_zero, add_zero] at hd
    exact hd.symm
  · rintro ⟨u, rfl⟩
    have hcomp :
        (HilbertTensor.mapL (.id ℂ H) p).comp
          (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap) = 0 := by
      rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hpi,
        HilbertTensor.mapL_zero_right]
    exact congrArg (fun T : HilbertTensor ℂ H A →L[ℂ] HilbertTensor ℂ H C ↦ T u) hcomp

/-- Surjectivity of `id_H ⊗̂ p` in the tensored split short exact sequence. -/
theorem hilbertTensor_shortExact_surjective
    {B C : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C)
    (hpj : p.comp j.toContinuousLinearMap = ContinuousLinearMap.id ℂ C) :
    Function.Surjective (HilbertTensor.mapL (.id ℂ H) p) := by
  have hcomp :
      (HilbertTensor.mapL (.id ℂ H) p).comp
        (HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ (HilbertTensor ℂ H C) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hpj, HilbertTensor.mapL_id_id]
  intro z
  exact ⟨HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap z,
    congrArg (fun T : HilbertTensor ℂ H C →L[ℂ] HilbertTensor ℂ H C ↦ T z) hcomp⟩

/-- Openness of `id_H ⊗̂ p` in the tensored split short exact sequence. -/
theorem hilbertTensor_shortExact_isOpenMap
    {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (i : A →ₗᵢ[ℂ] B) (j : C →ₗᵢ[ℂ] B) (p : B →L[ℂ] C) (q : B →L[ℂ] A)
    (hpi : p.comp i.toContinuousLinearMap = 0)
    (hpj : p.comp j.toContinuousLinearMap = ContinuousLinearMap.id ℂ C)
    (hdecomp : ∀ b : B, b = i (q b) + j (p b)) :
    IsOpenMap (HilbertTensor.mapL (.id ℂ H) p) := by
  have hcomp_i :
      (HilbertTensor.mapL (.id ℂ H) p).comp
        (HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap) = 0 := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hpi, HilbertTensor.mapL_zero_right]
  have hcomp_j :
      (HilbertTensor.mapL (.id ℂ H) p).comp
        (HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ (HilbertTensor ℂ H C) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hpj, HilbertTensor.mapL_id_id]
  intro U hU
  have heq : (HilbertTensor.mapL (.id ℂ H) p) '' U =
      ⋃ u : HilbertTensor ℂ H A,
        (fun z : HilbertTensor ℂ H C ↦
          HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u +
            HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap z) ⁻¹' U := by
    ext z
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨w, hwU, rfl⟩
      exact ⟨HilbertTensor.mapL (.id ℂ H) q w, by
        rwa [← hilbertTensor_shortExact_decomp H i j p q hdecomp w]⟩
    · rintro ⟨u, huU⟩
      refine ⟨HilbertTensor.mapL (.id ℂ H) i.toContinuousLinearMap u +
        HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap z, huU, ?_⟩
      rw [map_add]
      have h1 := congrArg (fun T : HilbertTensor ℂ H A →L[ℂ] HilbertTensor ℂ H C ↦ T u) hcomp_i
      have h2 := congrArg (fun T : HilbertTensor ℂ H C →L[ℂ] HilbertTensor ℂ H C ↦ T z) hcomp_j
      simp only [ContinuousLinearMap.comp_apply, zero_apply,
        ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, zero_add]
  rw [heq]
  exact isOpen_iUnion fun u ↦
    hU.preimage
      (continuous_const.add (HilbertTensor.mapL (.id ℂ H) j.toContinuousLinearMap).continuous)

end HilbertTensorShortExact

/-! ### 2. Canonical `ModulatedLCAGroup` structure and weighted $b$-line measures -/

/-- A modulated locally compact abelian group: a locally compact Hausdorff second-countable Borel
abelian group `G` equipped with a continuous norm homomorphism `norm : G →ₜ* ℝ≥0ˣ`, a continuous
splitting section `sectionHom : ℝ≥0ˣ →ₜ* G`, a compact kernel `UnitGroup = ker norm`, and a finite
Borel measure on `UnitGroup`. -/
structure ModulatedLCAGroup (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] where
  /-- Continuous norm homomorphism `G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- Continuous homomorphic section `ℝ≥0ˣ →ₜ* G` of `norm`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse identity `norm (sectionHom t) = t`. -/
  norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t
  /-- Compactness of the unit subgroup `ker norm`. -/
  compact_ker : CompactSpace (norm.toMonoidHom.ker)
  /-- Reference finite Borel measure on the compact unit subgroup `ker norm`. -/
  unitMeasure : Measure (norm.toMonoidHom.ker)
  /-- Finiteness of `unitMeasure`. -/
  isFinite_unitMeasure : IsFiniteMeasure unitMeasure

namespace ModulatedLCAGroup

section BasicAPI

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The compact unit subgroup $G_1 = \ker(\mathrm{norm}) \le G$. -/
abbrev UnitGroup (M : ModulatedLCAGroup G) : Subgroup G :=
  M.norm.toMonoidHom.ker

instance instCompactSpaceUnitGroup (M : ModulatedLCAGroup G) : CompactSpace M.UnitGroup :=
  M.compact_ker

instance instIsFiniteMeasureUnitMeasure (M : ModulatedLCAGroup G) :
    IsFiniteMeasure M.unitMeasure :=
  M.isFinite_unitMeasure

instance instSigmaFiniteUnitMeasure (M : ModulatedLCAGroup G) :
    SigmaFinite M.unitMeasure :=
  inferInstance

/-- The positive real norm $|g| \in (0, \infty)$ of an element $g \in G$. -/
def normReal (M : ModulatedLCAGroup G) (g : G) : ℝ :=
  ((M.norm g : ℝ≥0) : ℝ)

/-- Positivity of `M.normReal g` for every `g : G`. -/
theorem normReal_pos (M : ModulatedLCAGroup G) (g : G) : 0 < M.normReal g := by
  exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (M.norm g)))

/-- `M.normReal 1 = 1`. -/
@[simp]
theorem normReal_one (M : ModulatedLCAGroup G) : M.normReal 1 = 1 := by
  simp [normReal]

/-- Multiplicativity of `M.normReal`. -/
@[simp]
theorem normReal_mul (M : ModulatedLCAGroup G) (g h : G) :
    M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

/-- Inversion compatibility of `M.normReal`. -/
@[simp]
theorem normReal_inv (M : ModulatedLCAGroup G) (g : G) :
    M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

/-- Evaluation of `M.normReal` along the section `M.sectionHom`. -/
@[simp]
theorem normReal_sectionHom (M : ModulatedLCAGroup G) (t : ℝ≥0ˣ) :
    M.normReal (M.sectionHom t) = ((t : ℝ≥0) : ℝ) := by
  simp [normReal, M.norm_sectionHom]

/-- Continuity of `M.normReal`. -/
theorem continuous_normReal (M : ModulatedLCAGroup G) : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- Measurability of `M.normReal`. -/
theorem measurable_normReal (M : ModulatedLCAGroup G) : Measurable M.normReal :=
  M.continuous_normReal.measurable

/-- `M.normReal` maps `G` onto `(0, ∞)`. -/
theorem surjective_normReal_Ioi (M : ModulatedLCAGroup G) {t : ℝ} (ht : 0 < t) :
    ∃ g : G, M.normReal g = t := by
  let u : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ (fun h ↦ ht.ne' (congrArg Subtype.val h))
  exact ⟨M.sectionHom u, by rw [normReal_sectionHom]; rfl⟩

/-- The range of `M.normReal` is `(0, ∞)`. -/
theorem range_normReal (M : ModulatedLCAGroup G) : Set.range M.normReal = Set.Ioi 0 := by
  ext t
  simp only [Set.mem_range, Set.mem_Ioi]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ M.normReal_pos g, fun ht ↦ M.surjective_normReal_Ioi ht⟩

/-- Topological group splitting $G \simeq_t G_1 \times \mathbb{R}_{>0}$ determined by `M.norm` and
`M.sectionHom`. -/
def splitEquiv (M : ModulatedLCAGroup G) : G ≃ₜ* M.UnitGroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom (fun _ ↦ Iff.rfl)

/-- The first component of `M.splitEquiv g` coerced to `G` is `g * (M.sectionHom (M.norm g))⁻¹`. -/
@[simp]
theorem coe_splitEquiv_fst (M : ModulatedLCAGroup G) (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ Iff.rfl) g

/-- The second component of `M.splitEquiv g` is `M.norm g`. -/
@[simp]
theorem splitEquiv_snd (M : ModulatedLCAGroup G) (g : G) :
    (M.splitEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ Iff.rfl) g

/-- Inverse evaluation of `M.splitEquiv`. -/
@[simp]
theorem splitEquiv_symm_apply (M : ModulatedLCAGroup G) (p : M.UnitGroup × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ Iff.rfl) p

/-- `M.norm` evaluated on `M.splitEquiv.symm p` recovers `p.2`. -/
theorem norm_splitEquiv_symm (M : ModulatedLCAGroup G) (p : M.UnitGroup × ℝ≥0ˣ) :
    M.norm (M.splitEquiv.symm p) = p.2 := by
  have hp : M.norm p.1 = 1 := p.1.2
  rw [splitEquiv_symm_apply, map_mul, hp, one_mul, M.norm_sectionHom]

/-- `M.normReal` evaluated on `M.splitEquiv.symm p` recovers `((p.2 : ℝ≥0) : ℝ)`. -/
theorem normReal_splitEquiv_symm (M : ModulatedLCAGroup G) (p : M.UnitGroup × ℝ≥0ˣ) :
    M.normReal (M.splitEquiv.symm p) = ((p.2 : ℝ≥0) : ℝ) := by
  rw [normReal, norm_splitEquiv_symm]

/-- The splitting `M.splitEquiv` viewed as a Borel `MeasurableEquiv`. -/
def splitMeasurableEquiv (M : ModulatedLCAGroup G) : G ≃ᵐ M.UnitGroup × ℝ≥0ˣ :=
  M.splitEquiv.toHomeomorph.toMeasurableEquiv

/-- Measurability of `M.splitEquiv`. -/
theorem measurable_splitEquiv (M : ModulatedLCAGroup G) : Measurable M.splitEquiv :=
  M.splitEquiv.continuous.measurable

/-- Measurability of `M.splitEquiv.symm`. -/
theorem measurable_splitEquiv_symm (M : ModulatedLCAGroup G) : Measurable M.splitEquiv.symm :=
  M.splitEquiv.symm.continuous.measurable

/-- The norm homomorphism `M.norm : G →ₜ* ℝ≥0ˣ` is a proper map (its kernel is compact). -/
theorem isProperMap_norm (M : ModulatedLCAGroup G) : IsProperMap M.norm := by
  have hcomp : (M.norm : G → ℝ≥0ˣ) = Prod.snd ∘ M.splitEquiv :=
    funext fun g ↦ (M.splitEquiv_snd g).symm
  rw [hcomp]
  exact isProperMap_snd_of_compactSpace.comp M.splitEquiv.toHomeomorph.isProperMap

end BasicAPI

end ModulatedLCAGroup

/-! ### Identification of `ℝ≥0ˣ` with `(0, ∞)` and `nnrealUnitsBLineMeasure` -/

section NNRealUnitsBLine

/-- Canonical coercion `ℝ≥0ˣ → ℝ` taking `t` to `((t : ℝ≥0) : ℝ)`. -/
def nnrealUnitsToReal (t : ℝ≥0ˣ) : ℝ :=
  ((t : ℝ≥0) : ℝ)

/-- Measurable left inverse `ℝ → ℝ≥0ˣ` of `nnrealUnitsToReal`, sending `t > 0` to `t` and
totalized to `1` on `(-∞, 0]`. -/
noncomputable def realToNNRealUnits (t : ℝ) : ℝ≥0ˣ :=
  if ht : 0 < t then Units.mk0 ⟨t, ht.le⟩ (fun h ↦ ht.ne' (congrArg Subtype.val h)) else 1

/-- Positivity of `nnrealUnitsToReal t`. -/
theorem nnrealUnitsToReal_pos (t : ℝ≥0ˣ) : 0 < nnrealUnitsToReal t := by
  exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero t))

/-- Continuity of `nnrealUnitsToReal`. -/
theorem continuous_nnrealUnitsToReal : Continuous nnrealUnitsToReal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- Measurability of `nnrealUnitsToReal`. -/
theorem measurable_nnrealUnitsToReal : Measurable nnrealUnitsToReal :=
  continuous_nnrealUnitsToReal.measurable

/-- Measurability of `realToNNRealUnits`. -/
theorem measurable_realToNNRealUnits : Measurable realToNNRealUnits := by
  have hval : (Units.val ∘ realToNNRealUnits) =
      fun t : ℝ ↦ if t ∈ Set.Ioi (0 : ℝ) then Real.toNNReal t else (1 : ℝ≥0) := by
    funext t
    by_cases ht : 0 < t
    · simp only [Function.comp_apply, realToNNRealUnits, ht, ↓reduceDIte, Set.mem_Ioi, ↓reduceIte]
      exact (Real.toNNReal_of_nonneg ht.le).symm
    · simp only [Function.comp_apply, realToNNRealUnits, ht, ↓reduceDIte, Units.val_one,
        Set.mem_Ioi, ↓reduceIte]
  have hmeas_val : Measurable (Units.val ∘ realToNNRealUnits) := by
    rw [hval]
    exact Measurable.ite measurableSet_Ioi measurable_real_toNNReal measurable_const
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap realToNNRealUnits
      (MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance) ≤
      (inferInstance : MeasurableSpace ℝ)
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hmeas_val

/-- `realToNNRealUnits` is a left inverse to `nnrealUnitsToReal`. -/
@[simp]
theorem realToNNRealUnits_nnrealUnitsToReal (t : ℝ≥0ˣ) :
    realToNNRealUnits (nnrealUnitsToReal t) = t := by
  have ht : 0 < nnrealUnitsToReal t := nnrealUnitsToReal_pos t
  apply Units.ext
  simp only [realToNNRealUnits, ht, ↓reduceDIte]
  rfl

/-- On `(0, ∞)`, `nnrealUnitsToReal ∘ realToNNRealUnits` is the identity. -/
theorem nnrealUnitsToReal_realToNNRealUnits {t : ℝ} (ht : 0 < t) :
    nnrealUnitsToReal (realToNNRealUnits t) = t := by
  simp only [nnrealUnitsToReal, realToNNRealUnits, ht, ↓reduceDIte]
  rfl

/-- Almost everywhere with respect to `bLineMeasure b s`, `nnrealUnitsToReal ∘ realToNNRealUnits`
agrees with the identity. -/
theorem nnrealUnitsToReal_comp_realToNNRealUnits_ae (b s : ℝ) :
    nnrealUnitsToReal ∘ realToNNRealUnits =ᵐ[bLineMeasure b s] id := by
  have hpos : ∀ᵐ t ∂bLineMeasure b s, 0 < t := by
    rw [ae_bLineMeasure_iff]
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hpos] with t ht
  exact nnrealUnitsToReal_realToNNRealUnits ht

/-- Homeomorphism between `ℝ≥0ˣ` and the open positive half-line `(0, ∞) ⊆ ℝ`. -/
noncomputable def nnrealUnitsHomeomorphIoi : ℝ≥0ˣ ≃ₜ Set.Ioi (0 : ℝ) where
  toFun t := ⟨nnrealUnitsToReal t, nnrealUnitsToReal_pos t⟩
  invFun x := Units.mk0 ⟨x.1, x.2.le⟩ (fun h ↦ x.2.ne' (congrArg Subtype.val h))
  left_inv t := Units.ext rfl
  right_inv x := Subtype.ext rfl
  continuous_toFun := continuous_nnrealUnitsToReal.subtype_mk _
  continuous_invFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact (continuous_subtype_val.subtype_mk (fun x : Set.Ioi (0 : ℝ) ↦ x.2.le))

/-- Measurable equivalence between `ℝ≥0ˣ` and `(0, ∞) ⊆ ℝ`. -/
noncomputable def nnrealUnitsMeasurableEquivIoi : ℝ≥0ˣ ≃ᵐ Set.Ioi (0 : ℝ) :=
  nnrealUnitsHomeomorphIoi.toMeasurableEquiv

/-- The $b$-line Hardy–Sobolev measure transported to the multiplicative group `ℝ≥0ˣ`. -/
noncomputable def nnrealUnitsBLineMeasure (b s : ℝ) : Measure ℝ≥0ˣ :=
  (bLineMeasure b s).map realToNNRealUnits

/-- `realToNNRealUnits` is measure-preserving from `bLineMeasure b s` to
`nnrealUnitsBLineMeasure b s`. -/
theorem measurePreserving_realToNNRealUnits (b s : ℝ) :
    MeasurePreserving realToNNRealUnits (bLineMeasure b s) (nnrealUnitsBLineMeasure b s) :=
  ⟨measurable_realToNNRealUnits, rfl⟩

/-- `nnrealUnitsToReal` is measure-preserving from `nnrealUnitsBLineMeasure b s` to
`bLineMeasure b s`. -/
theorem measurePreserving_nnrealUnitsToReal (b s : ℝ) :
    MeasurePreserving nnrealUnitsToReal (nnrealUnitsBLineMeasure b s) (bLineMeasure b s) := by
  refine ⟨measurable_nnrealUnitsToReal, ?_⟩
  rw [nnrealUnitsBLineMeasure, Measure.map_map measurable_nnrealUnitsToReal
    measurable_realToNNRealUnits,
    Measure.map_congr (nnrealUnitsToReal_comp_realToNNRealUnits_ae b s), Measure.map_id]

/-- `nnrealUnitsBLineMeasure b s` is `SigmaFinite`. -/
instance instSigmaFiniteNNRealUnitsBLineMeasure (b s : ℝ) :
    SigmaFinite (nnrealUnitsBLineMeasure b s) := by
  have hSF : SigmaFinite ((nnrealUnitsBLineMeasure b s).map nnrealUnitsToReal) := by
    rw [(measurePreserving_nnrealUnitsToReal b s).map_eq]; infer_instance
  exact SigmaFinite.of_map (nnrealUnitsBLineMeasure b s)
    measurable_nnrealUnitsToReal.aemeasurable hSF

/-- Density representation of `nnrealUnitsBLineMeasure b s` with respect to
`nnrealUnitsBLineMeasure 0 0`. -/
theorem nnrealUnitsBLineMeasure_eq_withDensity (b s : ℝ) :
    nnrealUnitsBLineMeasure b s =
      (nnrealUnitsBLineMeasure 0 0).withDensity
        (fun u : ℝ≥0ˣ ↦ ENNReal.ofReal (bLineWeight b s (nnrealUnitsToReal u))) := by
  have hw_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLineWeight b s t)) :=
    (measurable_bLineWeight b s).ennreal_ofReal
  have hw_u_meas : Measurable
      (fun u : ℝ≥0ˣ ↦ ENNReal.ofReal (bLineWeight b s (nnrealUnitsToReal u))) :=
    hw_meas.comp measurable_nnrealUnitsToReal
  ext S hS
  rw [nnrealUnitsBLineMeasure, Measure.map_apply measurable_realToNNRealUnits hS,
    bLineMeasure_def, withDensity_apply _ (measurable_realToNNRealUnits hS),
    withDensity_apply _ hS, nnrealUnitsBLineMeasure, bLineMeasure_zero,
    setLIntegral_map hS hw_u_meas measurable_realToNNRealUnits]
  refine setLIntegral_congr_fun_ae (measurable_realToNNRealUnits hS) ?_
  have hpos : ∀ᵐ t ∂mellinMeasure 0, 0 < t := by
    rw [ae_mellinMeasure_iff]
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hpos] with t ht _
  rw [nnrealUnitsToReal_realToNNRealUnits ht]

/-- Canonical unitary identifying `BLineSpace b s` with `Lp ℂ 2 (nnrealUnitsBLineMeasure b s)`. -/
noncomputable def nnrealUnitsBLineEquiv (b s : ℝ) :
    BLineSpace b s ≃ₗᵢ[ℂ] Lp ℂ 2 (nnrealUnitsBLineMeasure b s) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_nnrealUnitsToReal b s)
    (measurePreserving_realToNNRealUnits b s)
    (nnrealUnitsToReal_comp_realToNNRealUnits_ae b s)

/-- Almost-everywhere representative of `nnrealUnitsBLineEquiv b s ψ`. -/
theorem coeFn_nnrealUnitsBLineEquiv (b s : ℝ) (ψ : BLineSpace b s) :
    ⇑(nnrealUnitsBLineEquiv b s ψ) =ᵐ[nnrealUnitsBLineMeasure b s]
      ⇑ψ ∘ nnrealUnitsToReal :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ ψ

/-- Almost-everywhere representative of `(nnrealUnitsBLineEquiv b s).symm φ`. -/
theorem coeFn_nnrealUnitsBLineEquiv_symm (b s : ℝ)
    (φ : Lp ℂ 2 (nnrealUnitsBLineMeasure b s)) :
    ⇑((nnrealUnitsBLineEquiv b s).symm φ) =ᵐ[bLineMeasure b s]
      ⇑φ ∘ realToNNRealUnits :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ φ

end NNRealUnitsBLine

/-! ### Group weights, $b$-line measures on $G$, and Fubini Hilbert tensor unitary -/

section GroupSpaces

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Symmetric interval Hardy–Sobolev weight lifted to a modulated LCA group `G`. -/
noncomputable def groupIntervalWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  intervalWeight α s (M.normReal g)

/-- Smooth equivalent symmetric interval Hardy–Sobolev weight lifted to `G`. -/
noncomputable def groupIntervalSmoothWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  intervalSmoothWeight α s (M.normReal g)

/-- Positivity of `groupIntervalWeight`. -/
theorem groupIntervalWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < groupIntervalWeight M α s g :=
  intervalWeight_pos α s (M.normReal_pos g)

/-- Positivity of `groupIntervalSmoothWeight`. -/
theorem groupIntervalSmoothWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < groupIntervalSmoothWeight M α s g :=
  intervalSmoothWeight_pos α s (M.normReal_pos g)

/-- Lower equivalence bound `groupIntervalWeight ≤ groupIntervalSmoothWeight`. -/
theorem groupIntervalWeight_le_groupIntervalSmoothWeight (M : ModulatedLCAGroup G)
    (α s : ℝ) (g : G) :
    groupIntervalWeight M α s g ≤ groupIntervalSmoothWeight M α s g :=
  intervalWeight_le_intervalSmoothWeight α s (M.normReal_pos g)

/-- Upper equivalence bound `groupIntervalSmoothWeight ≤ 2 * groupIntervalWeight`. -/
theorem groupIntervalSmoothWeight_le_two_mul_groupIntervalWeight (M : ModulatedLCAGroup G)
    (α s : ℝ) (g : G) :
    groupIntervalSmoothWeight M α s g ≤ 2 * groupIntervalWeight M α s g :=
  intervalSmoothWeight_le_two_mul_intervalWeight α s (M.normReal g)

/-- Singleton $b$-line Hardy–Sobolev weight $w_{b,s}(|g|)$ on `G`. -/
noncomputable def groupBLineWeight (M : ModulatedLCAGroup G) (b s : ℝ) (g : G) : ℝ :=
  bLineWeight b s (M.normReal g)

/-- Positivity of `groupBLineWeight`. -/
theorem groupBLineWeight_pos (M : ModulatedLCAGroup G) (b s : ℝ) (g : G) :
    0 < groupBLineWeight M b s g :=
  bLineWeight_pos b s (M.normReal_pos g)

/-- At $s = 0$, `groupBLineWeight M b 0 g = (M.normReal g) ^ (2 * b)`. -/
@[simp]
theorem groupBLineWeight_zero (M : ModulatedLCAGroup G) (b : ℝ) (g : G) :
    groupBLineWeight M b 0 g = (M.normReal g) ^ (2 * b) :=
  bLineWeight_zero b (M.normReal g)

/-- Measurability of `groupBLineWeight M b s`. -/
theorem measurable_groupBLineWeight (M : ModulatedLCAGroup G) (b s : ℝ) :
    Measurable (groupBLineWeight M b s) :=
  (measurable_bLineWeight b s).comp M.measurable_normReal

/-- The weighted $b$-line measure on `G` obtained by transporting
`M.unitMeasure.prod (nnrealUnitsBLineMeasure b s)` along `M.splitEquiv.symm`. -/
noncomputable def groupBLineMeasure (M : ModulatedLCAGroup G) (b s : ℝ) : Measure G :=
  (M.unitMeasure.prod (nnrealUnitsBLineMeasure b s)).map M.splitEquiv.symm

/-- The unweighted reference Haar-type product measure on `G`, namely `groupBLineMeasure M 0 0`. -/
noncomputable def groupHaarMeasure (M : ModulatedLCAGroup G) : Measure G :=
  groupBLineMeasure M 0 0

/-- `M.splitEquiv.symm` is measure-preserving from the product measure to `groupBLineMeasure`. -/
theorem measurePreserving_splitEquiv_symm (M : ModulatedLCAGroup G) (b s : ℝ) :
    MeasurePreserving M.splitEquiv.symm
      (M.unitMeasure.prod (nnrealUnitsBLineMeasure b s)) (groupBLineMeasure M b s) :=
  ⟨M.measurable_splitEquiv_symm, rfl⟩

/-- `M.splitEquiv` is measure-preserving from `groupBLineMeasure` to the product measure. -/
theorem measurePreserving_splitEquiv (M : ModulatedLCAGroup G) (b s : ℝ) :
    MeasurePreserving M.splitEquiv
      (groupBLineMeasure M b s) (M.unitMeasure.prod (nnrealUnitsBLineMeasure b s)) := by
  refine ⟨M.measurable_splitEquiv, ?_⟩
  rw [groupBLineMeasure, Measure.map_map M.measurable_splitEquiv M.measurable_splitEquiv_symm]
  have hid : (M.splitEquiv : G → M.UnitGroup × ℝ≥0ˣ) ∘ M.splitEquiv.symm = id :=
    funext M.splitEquiv.apply_symm_apply
  rw [hid, Measure.map_id]

/-- `groupBLineMeasure M b s` is `SigmaFinite`. -/
instance instSigmaFiniteGroupBLineMeasure (M : ModulatedLCAGroup G) (b s : ℝ) :
    SigmaFinite (groupBLineMeasure M b s) := by
  rw [groupBLineMeasure]
  exact M.splitMeasurableEquiv.symm.sigmaFinite_map

/-- `M.normReal` is quasi-measure-preserving from `groupBLineMeasure M b s` to
`bLineMeasure b s`. -/
theorem quasiMeasurePreserving_normReal (M : ModulatedLCAGroup G) (b s : ℝ) :
    QuasiMeasurePreserving M.normReal (groupBLineMeasure M b s) (bLineMeasure b s) := by
  have hcomp : M.normReal = nnrealUnitsToReal ∘ Prod.snd ∘ M.splitEquiv :=
    funext fun g ↦ by simp [ModulatedLCAGroup.normReal, nnrealUnitsToReal]
  rw [hcomp]
  exact (measurePreserving_nnrealUnitsToReal b s).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_splitEquiv M b s).quasiMeasurePreserving)

/-- `groupBLineMeasure M b s` has Radon–Nikodym density `groupBLineWeight M b s` relative to
`groupHaarMeasure M`. -/
theorem groupBLineMeasure_eq_withDensity (M : ModulatedLCAGroup G) (b s : ℝ) :
    groupBLineMeasure M b s =
      (groupHaarMeasure M).withDensity (fun g ↦ ENNReal.ofReal (groupBLineWeight M b s g)) := by
  have hwu : Measurable (fun u : ℝ≥0ˣ ↦ ENNReal.ofReal (bLineWeight b s (nnrealUnitsToReal u))) :=
    ((measurable_bLineWeight b s).comp measurable_nnrealUnitsToReal).ennreal_ofReal
  have hwg : Measurable (fun g : G ↦ ENNReal.ofReal (groupBLineWeight M b s g)) :=
    (measurable_groupBLineWeight M b s).ennreal_ofReal
  have hprod :
      M.unitMeasure.prod (nnrealUnitsBLineMeasure b s) =
        (M.unitMeasure.prod (nnrealUnitsBLineMeasure 0 0)).withDensity
          (fun p ↦ ENNReal.ofReal (groupBLineWeight M b s (M.splitEquiv.symm p))) := by
    rw [nnrealUnitsBLineMeasure_eq_withDensity b s, prod_withDensity_right hwu]
    congr 1
    ext p
    simp only [groupBLineWeight, ModulatedLCAGroup.normReal_splitEquiv_symm, nnrealUnitsToReal]
  ext S hS
  rw [groupBLineMeasure, Measure.map_apply M.measurable_splitEquiv_symm hS, hprod,
    withDensity_apply _ (M.measurable_splitEquiv_symm hS),
    withDensity_apply _ hS, groupHaarMeasure, groupBLineMeasure,
    setLIntegral_map hS hwg M.measurable_splitEquiv_symm]

/-- The weighted $b$-line Hardy–Sobolev Hilbert space $W_b^{s,2}(G)$. -/
abbrev GroupBLineSpace (M : ModulatedLCAGroup G) (b s : ℝ) : Type _ :=
  Lp ℂ 2 (groupBLineMeasure M b s)

/-- Canonical Fubini Hilbert tensor unitary
$L^2(G_1, \mu_{G_1}) \mathbin{\widehat{\otimes}} W_b^{s,2}(\mathbb{R}_{>0})
\simeq_{\ell^2} W_b^{s,2}(G)$. -/
noncomputable def groupBLineFubiniEquiv (M : ModulatedLCAGroup G) (b s : ℝ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) ≃ₗᵢ[ℂ] GroupBLineSpace M b s :=
  (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure)) (nnrealUnitsBLineEquiv b s)).trans
    ((HilbertTensor.fubiniIsometry ℂ M.unitMeasure (nnrealUnitsBLineMeasure b s)).trans
      (Lp.compMeasurePreservingₗᵢEquiv ℂ
        (measurePreserving_splitEquiv M b s)
        (measurePreserving_splitEquiv_symm M b s)
        (EventuallyEq.of_eq (funext M.splitEquiv.apply_symm_apply))))

/-- Inner-product factorization of `groupBLineFubiniEquiv` on pure tensors. -/
theorem inner_groupBLineFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    (φ₁ φ₂ : Lp ℂ 2 M.unitMeasure) (ψ₁ ψ₂ : BLineSpace b s) :
    ⟪groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ₁ ψ₁),
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ₂ ψ₂)⟫_ℂ =
      ⟪φ₁, φ₂⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [(groupBLineFubiniEquiv M b s).inner_map_map, HilbertTensor.inner_tmul]

/-- Almost-everywhere representative of `groupBLineFubiniEquiv M b s` on a completed pure tensor:
$g \mapsto \varphi(g_1)\,\psi(|g|)$. -/
theorem coeFn_groupBLineFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : BLineSpace b s) :
    ⇑(groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ)) =ᵐ[groupBLineMeasure M b s]
      fun g : G ↦ φ (M.splitEquiv g).1 * ψ (M.normReal g) := by
  have h1 :
      ⇑(groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ)) =ᵐ[groupBLineMeasure M b s]
        ⇑(HilbertTensor.fubiniIsometry ℂ M.unitMeasure (nnrealUnitsBLineMeasure b s)
          (HilbertTensor.tmul ℂ φ (nnrealUnitsBLineEquiv b s ψ))) ∘ M.splitEquiv := by
    simpa only [groupBLineFubiniEquiv, LinearIsometryEquiv.trans_apply,
      HilbertTensor.congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq] using
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
        (measurePreserving_splitEquiv M b s)
        (measurePreserving_splitEquiv_symm M b s)
        (EventuallyEq.of_eq (funext M.splitEquiv.apply_symm_apply))
        (HilbertTensor.fubiniIsometry ℂ M.unitMeasure (nnrealUnitsBLineMeasure b s)
          (HilbertTensor.tmul ℂ φ (nnrealUnitsBLineEquiv b s ψ)))
  have h2 :=
    (measurePreserving_splitEquiv M b s).quasiMeasurePreserving.ae_eq_comp
      (HilbertTensor.coeFn_fubiniIsometry_tmul (𝕜 := ℂ) (μ := M.unitMeasure)
        (ν := nnrealUnitsBLineMeasure b s) φ (nnrealUnitsBLineEquiv b s ψ))
  have h3 :=
    (measurePreserving_splitEquiv M b s).quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := M.unitMeasure)
        (ν := nnrealUnitsBLineMeasure b s)).ae_eq_comp
        (coeFn_nnrealUnitsBLineEquiv b s ψ))
  filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
  rw [hg1, hg2, Function.comp_apply]
  have hg3' : (nnrealUnitsBLineEquiv b s ψ : ℝ≥0ˣ → ℂ) (M.splitEquiv g).2 = ψ (M.normReal g) := by
    simpa [Function.comp_apply, nnrealUnitsToReal, ModulatedLCAGroup.normReal] using hg3
  rw [hg3']

/-! ### Support subspaces on $G$ and compatibility with `groupBLineFubiniEquiv` -/

/-- Support subspace of `GroupBLineSpace M b s` consisting of classes vanishing a.e. outside
`M.normReal ⁻¹' E`. -/
noncomputable def groupSupportSubspace (M : ModulatedLCAGroup G) (b s : ℝ) (E : Set ℝ) :
    Submodule ℂ (GroupBLineSpace M b s) :=
  supportSubmodule (groupBLineMeasure M b s) (M.normReal ⁻¹' E)

/-- Completeness of `groupSupportSubspace M b s E` for measurable `E`. -/
theorem completeSpace_groupSupportSubspace (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    CompleteSpace (groupSupportSubspace M b s E) :=
  completeSpace_supportSubmodule (groupBLineMeasure M b s) (hE.preimage M.measurable_normReal)

/-- Compact-shell support subspace $M_{[1/a, 1]} W_b^{s,2}(G)$. -/
noncomputable def groupCompactSupportSubspace (M : ModulatedLCAGroup G) (b s a : ℝ) :
    Submodule ℂ (GroupBLineSpace M b s) :=
  groupSupportSubspace M b s (Set.Icc a⁻¹ 1)

/-- Lower-bounded support subspace $M_{[1/a, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupLowerBoundedSubspace (M : ModulatedLCAGroup G) (b s a : ℝ) :
    Submodule ℂ (GroupBLineSpace M b s) :=
  groupSupportSubspace M b s (Set.Ici a⁻¹)

/-- Unit-outside support subspace $M_{[1, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupGeOneSubspace (M : ModulatedLCAGroup G) (b s : ℝ) :
    Submodule ℂ (GroupBLineSpace M b s) :=
  groupSupportSubspace M b s (Set.Ici 1)

instance instCompleteSpaceGroupCompactSupportSubspace (M : ModulatedLCAGroup G) (b s a : ℝ) :
    CompleteSpace (groupCompactSupportSubspace M b s a) :=
  completeSpace_groupSupportSubspace M b s measurableSet_Icc

instance instCompleteSpaceGroupLowerBoundedSubspace (M : ModulatedLCAGroup G) (b s a : ℝ) :
    CompleteSpace (groupLowerBoundedSubspace M b s a) :=
  completeSpace_groupSupportSubspace M b s measurableSet_Ici

instance instCompleteSpaceGroupGeOneSubspace (M : ModulatedLCAGroup G) (b s : ℝ) :
    CompleteSpace (groupGeOneSubspace M b s) :=
  completeSpace_groupSupportSubspace M b s measurableSet_Ici

/-- `groupBLineFubiniEquiv` intertwines `id ⊗̂ indicatorCLM (bLineMeasure b s) hE` with
`indicatorCLM (groupBLineMeasure M b s) (hE.preimage M.measurable_normReal)`. -/
theorem groupBLineFubiniEquiv_comp_indicatorCLM (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (groupBLineFubiniEquiv M b s).toLinearIsometry.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (indicatorCLM (bLineMeasure b s) hE) =
      indicatorCLM (groupBLineMeasure M b s) (hE.preimage M.measurable_normReal) ∘L
        (groupBLineFubiniEquiv M b s).toLinearIsometry.toContinuousLinearMap := by
  refine HilbertTensor.hom_ext fun φ ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, HilbertTensor.mapL_tmul,
    ContinuousLinearMap.id_apply]
  refine Lp.ext ?_
  have hL := coeFn_groupBLineFubiniEquiv_tmul M b s φ (indicatorCLM (bLineMeasure b s) hE ψ)
  have hR1 := coeFn_indicatorCLM (groupBLineMeasure M b s) (hE.preimage M.measurable_normReal)
    (groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ))
  have hR2 := coeFn_groupBLineFubiniEquiv_tmul M b s φ ψ
  have hInd := (quasiMeasurePreserving_normReal M b s).ae_eq_comp
    (coeFn_indicatorCLM (bLineMeasure b s) hE ψ)
  filter_upwards [hL, hR1, hR2, hInd] with g hgL hgR1 hgR2 hgInd
  rw [hgL, hgR1]
  by_cases hgE : M.normReal g ∈ E
  · have hgpre : g ∈ M.normReal ⁻¹' E := hgE
    rw [Set.indicator_of_mem hgpre, hgR2]
    have hgI :
        (indicatorCLM (bLineMeasure b s) hE ψ : ℝ → ℂ) (M.normReal g) = ψ (M.normReal g) := by
      simpa [Function.comp_apply, Set.indicator_of_mem hgE] using hgInd
    rw [hgI]
  · have hgpre : g ∉ M.normReal ⁻¹' E := hgE
    rw [Set.indicator_of_notMem hgpre]
    have hgI : (indicatorCLM (bLineMeasure b s) hE ψ : ℝ → ℂ) (M.normReal g) = 0 := by
      simpa [Function.comp_apply, Set.indicator_of_notMem hgE] using hgInd
    rw [hgI, mul_zero]

private theorem groupSupportFubini_mem (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E)
    (u : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (supportSubmodule (bLineMeasure b s) E)) :
    groupBLineFubiniEquiv M b s
        (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
          (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap u) ∈
      groupSupportSubspace M b s E := by
  rw [groupSupportSubspace,
    mem_supportSubmodule_iff_indicatorCLM_eq (groupBLineMeasure M b s)
      (hE.preimage M.measurable_normReal)]
  have hPsub :
      (indicatorCLM (bLineMeasure b s) hE).comp
        (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap =
      (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    exact (mem_supportSubmodule_iff_indicatorCLM_eq (bLineMeasure b s) hE).mp ψ.2
  have h1 := congrArg
    (fun T : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) →L[ℂ]
        GroupBLineSpace M b s ↦
      T (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
        (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap u))
    (groupBLineFubiniEquiv_comp_indicatorCLM M b s hE)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at h1
  rw [← h1]
  have h2 :
      (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (indicatorCLM (bLineMeasure b s) hE)).comp
        (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
          (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap) =
      HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
        (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hPsub]
  have h3 := congrArg
    (fun T : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (supportSubmodule (bLineMeasure b s) E) →L[ℂ]
        HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) ↦ T u) h2
  simp only [ContinuousLinearMap.comp_apply] at h3
  exact congrArg (groupBLineFubiniEquiv M b s) h3

private def linearIsometryEquivCompCodRestrict {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : Y ≃ₗᵢ[ℂ] Z) (f : X →ₗᵢ[ℂ] Y) (S : Submodule ℂ Z)
    (hf : ∀ x, e (f x) ∈ S) : X →ₗᵢ[ℂ] S where
  toLinearMap := (e.toLinearMap.comp f.toLinearMap).codRestrict S hf
  norm_map' x := by simp

private theorem coe_linearIsometryEquivCompCodRestrict {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : Y ≃ₗᵢ[ℂ] Z) (f : X →ₗᵢ[ℂ] Y) (S : Submodule ℂ Z)
    (hf : ∀ x, e (f x) ∈ S) (x : X) :
    ((linearIsometryEquivCompCodRestrict e f S hf x : S) : Z) = e (f x) := rfl

private noncomputable def groupSupportFubiniEmb (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (supportSubmodule (bLineMeasure b s) E) →ₗᵢ[ℂ]
      groupSupportSubspace M b s E :=
  have : CompleteSpace (supportSubmodule (bLineMeasure b s) E) :=
    completeSpace_supportSubmodule (bLineMeasure b s) hE
  linearIsometryEquivCompCodRestrict
    (groupBLineFubiniEquiv M b s)
    (hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure)
      (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ)
    (groupSupportSubspace M b s E)
    (fun u ↦ by
      rw [hilbertTensorLeftInclₗᵢ_apply]
      exact groupSupportFubini_mem M b s hE u)

private theorem coe_groupSupportFubiniEmb (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E)
    (u : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (supportSubmodule (bLineMeasure b s) E)) :
    ((groupSupportFubiniEmb M b s hE u : groupSupportSubspace M b s E) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s
        (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
          (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap u) := by
  have : CompleteSpace (supportSubmodule (bLineMeasure b s) E) :=
    completeSpace_supportSubmodule (bLineMeasure b s) hE
  exact (coe_linearIsometryEquivCompCodRestrict
    (groupBLineFubiniEquiv M b s)
    (hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure)
      (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ)
    (groupSupportSubspace M b s E) _ u).trans
    (congrArg (groupBLineFubiniEquiv M b s) (hilbertTensorLeftInclₗᵢ_apply _ _ u))

private theorem groupSupportFubiniEmb_surjective (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Function.Surjective (groupSupportFubiniEmb M b s hE) := by
  let π : BLineSpace b s →L[ℂ] supportSubmodule (bLineMeasure b s) E :=
    ContinuousLinearMap.codRestrict (indicatorCLM (bLineMeasure b s) hE)
      (supportSubmodule (bLineMeasure b s) E)
      (indicatorCLM_mem_supportSubmodule (bLineMeasure b s) hE)
  have hsub_π :
      (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap.comp π =
        indicatorCLM (bLineMeasure b s) hE :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hcomp_map :
      (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure))
          (supportSubmodule (bLineMeasure b s) E).subtypeₗᵢ.toContinuousLinearMap).comp
        (HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) π) =
      HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (indicatorCLM (bLineMeasure b s) hE) := by
    rw [← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, hsub_π]
  intro v
  refine ⟨HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) π
    ((groupBLineFubiniEquiv M b s).symm v.1), ?_⟩
  refine Subtype.ext ?_
  rw [coe_groupSupportFubiniEmb]
  have h1 := congrArg
    (fun T : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) →L[ℂ]
        HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) ↦
      T ((groupBLineFubiniEquiv M b s).symm v.1)) hcomp_map
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1]
  have h2 := congrArg
    (fun T : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) →L[ℂ]
        GroupBLineSpace M b s ↦
      T ((groupBLineFubiniEquiv M b s).symm v.1))
    (groupBLineFubiniEquiv_comp_indicatorCLM M b s hE)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h2
  rw [h2]
  exact (mem_supportSubmodule_iff_indicatorCLM_eq (groupBLineMeasure M b s)
    (hE.preimage M.measurable_normReal)).mp v.2

/-- Restricted Fubini Hilbert tensor unitary on an arbitrary measurable radial support set `E`. -/
noncomputable def groupSupportFubiniEquiv (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (supportSubmodule (bLineMeasure b s) E) ≃ₗᵢ[ℂ]
      groupSupportSubspace M b s E :=
  LinearIsometryEquiv.ofSurjective
    (groupSupportFubiniEmb M b s hE) (groupSupportFubiniEmb_surjective M b s hE)

/-- Underlying `GroupBLineSpace` value of `groupSupportFubiniEquiv` on completed pure tensors. -/
theorem coe_groupSupportFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : supportSubmodule (bLineMeasure b s) E) :
    ((groupSupportFubiniEquiv M b s hE (HilbertTensor.tmul ℂ φ ψ) :
        groupSupportSubspace M b s E) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ.1) := by
  have h := congrFun (LinearIsometryEquiv.coe_ofSurjective
    (groupSupportFubiniEmb M b s hE) (groupSupportFubiniEmb_surjective M b s hE))
    (HilbertTensor.tmul ℂ φ ψ)
  rw [groupSupportFubiniEquiv, h, coe_groupSupportFubiniEmb,
    HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
  rfl

/-- Restricted Fubini unitary onto $M_{[1/a, 1]} W_b^{s,2}(G)$. -/
noncomputable def groupCompactSupportFubiniEquiv (M : ModulatedLCAGroup G) (b s a : ℝ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (compactSupportSubspace b s a) ≃ₗᵢ[ℂ]
      groupCompactSupportSubspace M b s a :=
  (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
    (compactSupportSubspaceEquiv b s a)).trans (groupSupportFubiniEquiv M b s measurableSet_Icc)

/-- Restricted Fubini unitary onto $M_{[1/a, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupLowerBoundedFubiniEquiv (M : ModulatedLCAGroup G) (b s a : ℝ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (lowerBoundedSubspace b s a) ≃ₗᵢ[ℂ]
      groupLowerBoundedSubspace M b s a :=
  (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
    (lowerBoundedSubspaceEquiv b s a)).trans (groupSupportFubiniEquiv M b s measurableSet_Ici)

/-- Restricted Fubini unitary onto $M_{[1, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupGeOneFubiniEquiv (M : ModulatedLCAGroup G) (b s : ℝ) :
    HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (geOneSubspace b s) ≃ₗᵢ[ℂ]
      groupGeOneSubspace M b s :=
  (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure))
    (geOneSubspaceEquiv b s)).trans (groupSupportFubiniEquiv M b s measurableSet_Ici)

/-! ### Top-row support exact sequence on $G$ and commutativity with `groupBLineFubiniEquiv` -/

/-- Isometric inclusion $M_{[1/a, 1]} W_b^{s,2}(G) \hookrightarrow
M_{[1/a, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupCompactToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b s a : ℝ) :
    groupCompactSupportSubspace M b s a →ₗᵢ[ℂ] groupLowerBoundedSubspace M b s a :=
  supportInclₗᵢ (groupBLineMeasure M b s) (Set.preimage_mono Set.Icc_subset_Ici_self)

/-- Isometric inclusion $M_{[1, \infty)} W_b^{s,2}(G) \hookrightarrow
M_{[1/a, \infty)} W_b^{s,2}(G)$ for $a > 1$. -/
noncomputable def groupGeOneToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    groupGeOneSubspace M b s →ₗᵢ[ℂ] groupLowerBoundedSubspace M b s a :=
  supportInclₗᵢ (groupBLineMeasure M b s)
    (Set.preimage_mono (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le)))

/-- Orthogonal projection $M_{[1/a, \infty)} W_b^{s,2}(G) \to M_{[1, \infty)} W_b^{s,2}(G)$. -/
noncomputable def groupLowerBoundedToGeOneL (M : ModulatedLCAGroup G) (b s a : ℝ) :
    groupLowerBoundedSubspace M b s a →L[ℂ] groupGeOneSubspace M b s :=
  supportProjCLM (groupBLineMeasure M b s) (measurableSet_Ici.preimage M.measurable_normReal)

/-- Orthogonal projection $M_{[1/a, \infty)} W_b^{s,2}(G) \to M_{[1/a, 1]} W_b^{s,2}(G)$. -/
noncomputable def groupLowerBoundedToCompactL (M : ModulatedLCAGroup G) (b s a : ℝ) :
    groupLowerBoundedSubspace M b s a →L[ℂ] groupCompactSupportSubspace M b s a :=
  supportProjCLM (groupBLineMeasure M b s) (measurableSet_Icc.preimage M.measurable_normReal)

private lemma group_measurableSet_icc (M : ModulatedLCAGroup G) (a : ℝ) :
    MeasurableSet (M.normReal ⁻¹' Set.Icc a⁻¹ 1) :=
  measurableSet_Icc.preimage M.measurable_normReal

private lemma group_measurableSet_ici_one (M : ModulatedLCAGroup G) :
    MeasurableSet (M.normReal ⁻¹' Set.Ici (1 : ℝ)) :=
  measurableSet_Ici.preimage M.measurable_normReal

private lemma group_icc_subset_ici (M : ModulatedLCAGroup G) (a : ℝ) :
    M.normReal ⁻¹' Set.Icc a⁻¹ 1 ⊆ M.normReal ⁻¹' Set.Ici a⁻¹ :=
  Set.preimage_mono Set.Icc_subset_Ici_self

private lemma group_ici_one_subset_ici (M : ModulatedLCAGroup G) {a : ℝ} (ha : 1 < a) :
    M.normReal ⁻¹' Set.Ici (1 : ℝ) ⊆ M.normReal ⁻¹' Set.Ici a⁻¹ :=
  Set.preimage_mono (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))

private lemma group_icc_inter_ici_measure_zero (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    groupBLineMeasure M b s
      ((M.normReal ⁻¹' Set.Icc a⁻¹ 1) ∩ (M.normReal ⁻¹' Set.Ici 1)) = 0 := by
  have heq : (M.normReal ⁻¹' Set.Icc a⁻¹ 1) ∩ (M.normReal ⁻¹' Set.Ici (1 : ℝ)) =
      M.normReal ⁻¹' {1} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; linarith
    · intro h; rw [h]; exact ⟨⟨inv_le_one_of_one_le₀ ha.le, le_rfl⟩, le_rfl⟩
  rw [heq]
  exact (quasiMeasurePreserving_normReal M b s).preimage_null (bLineMeasure_singleton b s 1)

private lemma group_ici_ae_eq_icc_union_ici (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    M.normReal ⁻¹' Set.Ici a⁻¹ =ᵐ[groupBLineMeasure M b s]
      (M.normReal ⁻¹' Set.Icc a⁻¹ 1) ∪ (M.normReal ⁻¹' Set.Ici (1 : ℝ)) := by
  have heq : M.normReal ⁻¹' Set.Ici a⁻¹ =
      (M.normReal ⁻¹' Set.Icc a⁻¹ 1) ∪ (M.normReal ⁻¹' Set.Ici (1 : ℝ)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hg
      rcases le_or_gt (M.normReal g) 1 with h | h
      · exact Or.inl ⟨hg, h⟩
      · exact Or.inr h.le
    · rintro (⟨hg, _⟩ | hg)
      · exact hg
      · exact (inv_le_one_of_one_le₀ ha.le).trans hg
  rw [heq]

/-- Exactness of the top-row support sequence on $G$:
$0 \to M_{[1/a, 1]} W_b^{s,2}(G) \to M_{[1/a, \infty)} W_b^{s,2}(G) \to
M_{[1, \infty)} W_b^{s,2}(G) \to 0$ for $a > 1$. -/
theorem group_shortExact (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    LinearMap.ker (groupLowerBoundedToGeOneL M b s a).toLinearMap =
      LinearMap.range (groupCompactToLowerBoundedₗᵢ M b s a).toLinearMap :=
  supportSplit_exact (groupBLineMeasure M b s) (group_measurableSet_icc M a)
    (group_measurableSet_ici_one M) (group_icc_subset_ici M a) (group_ici_one_subset_ici M ha)
    (group_icc_inter_ici_measure_zero M b s ha) (group_ici_ae_eq_icc_union_ici M b s ha)

/-- Closed range of `groupCompactToLowerBoundedₗᵢ M b s a`. -/
theorem isClosed_range_groupCompactToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b s a : ℝ) :
    IsClosed (Set.range (groupCompactToLowerBoundedₗᵢ M b s a)) :=
  isClosed_range_supportInclₗᵢ (groupBLineMeasure M b s)
    (group_measurableSet_icc M a) (group_icc_subset_ici M a)

/-- Surjectivity of `groupLowerBoundedToGeOneL M b s a` for $a > 1$. -/
theorem surjective_groupLowerBoundedToGeOneL (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    Function.Surjective (groupLowerBoundedToGeOneL M b s a) :=
  surjective_supportProjCLM (groupBLineMeasure M b s)
    (group_measurableSet_ici_one M) (group_ici_one_subset_ici M ha)

/-- Openness of `groupLowerBoundedToGeOneL M b s a` for $a > 1$. -/
theorem isOpenMap_groupLowerBoundedToGeOneL (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    IsOpenMap (groupLowerBoundedToGeOneL M b s a) :=
  isOpenMap_supportProjCLM (groupBLineMeasure M b s) (group_measurableSet_icc M a)
    (group_measurableSet_ici_one M) (group_icc_subset_ici M a) (group_ici_one_subset_ici M ha)
    (group_icc_inter_ici_measure_zero M b s ha) (group_ici_ae_eq_icc_union_ici M b s ha)

/-- Orthogonal direct-sum decomposition of `groupLowerBoundedSubspace M b s a` for $a > 1$. -/
theorem groupLowerBounded_decomp (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a)
    (f : groupLowerBoundedSubspace M b s a) :
    f = groupCompactToLowerBoundedₗᵢ M b s a (groupLowerBoundedToCompactL M b s a f) +
        groupGeOneToLowerBoundedₗᵢ M b s ha (groupLowerBoundedToGeOneL M b s a f) :=
  supportSplit_decomp (groupBLineMeasure M b s) (group_measurableSet_icc M a)
    (group_measurableSet_ici_one M) (group_icc_subset_ici M a) (group_ici_one_subset_ici M ha)
    (group_icc_inter_ici_measure_zero M b s ha) (group_ici_ae_eq_icc_union_ici M b s ha) f

/-- Orthogonality of `groupCompactSupportSubspace` and `groupGeOneSubspace` inside
`groupLowerBoundedSubspace`. -/
theorem groupLowerBounded_inner_eq_zero (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a)
    (u : groupCompactSupportSubspace M b s a) (v : groupGeOneSubspace M b s) :
    ⟪groupCompactToLowerBoundedₗᵢ M b s a u, groupGeOneToLowerBoundedₗᵢ M b s ha v⟫_ℂ = 0 :=
  supportSplit_inner_eq_zero (groupBLineMeasure M b s) (group_measurableSet_icc M a)
    (group_measurableSet_ici_one M) (group_icc_subset_ici M a) (group_ici_one_subset_ici M ha)
    (group_icc_inter_ici_measure_zero M b s ha) u v

/-- `groupLowerBoundedToGeOneL` composed with `groupGeOneToLowerBoundedₗᵢ` is the identity. -/
theorem groupLowerBoundedToGeOneL_comp_groupGeOneToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedToGeOneL M b s a).comp
        (groupGeOneToLowerBoundedₗᵢ M b s ha).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (groupGeOneSubspace M b s) :=
  supportProjCLM_comp_supportInclₗᵢ_right (groupBLineMeasure M b s)
    (group_measurableSet_ici_one M) (group_ici_one_subset_ici M ha)

/-- `groupLowerBoundedToGeOneL` annihilates `groupCompactToLowerBoundedₗᵢ`. -/
theorem groupLowerBoundedToGeOneL_comp_groupCompactToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    (groupLowerBoundedToGeOneL M b s a).comp
        (groupCompactToLowerBoundedₗᵢ M b s a).toContinuousLinearMap = 0 :=
  supportProjCLM_comp_supportInclₗᵢ_left (groupBLineMeasure M b s)
    (group_measurableSet_icc M a) (group_measurableSet_ici_one M)
    (group_icc_subset_ici M a) (group_icc_inter_ici_measure_zero M b s ha)

/-- `groupLowerBoundedToCompactL` composed with `groupCompactToLowerBoundedₗᵢ` is the identity. -/
theorem groupLowerBoundedToCompactL_comp_groupCompactToLowerBoundedₗᵢ
    (M : ModulatedLCAGroup G) (b s a : ℝ) :
    (groupLowerBoundedToCompactL M b s a).comp
        (groupCompactToLowerBoundedₗᵢ M b s a).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (groupCompactSupportSubspace M b s a) :=
  supportProjCLM_comp_supportInclₗᵢ_right (groupBLineMeasure M b s)
    (group_measurableSet_icc M a) (group_icc_subset_ici M a)

/-- Underlying `GroupBLineSpace` value of `groupCompactToLowerBoundedₗᵢ`. -/
theorem coe_groupCompactToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b s a : ℝ)
    (f : groupCompactSupportSubspace M b s a) :
    ((groupCompactToLowerBoundedₗᵢ M b s a f : groupLowerBoundedSubspace M b s a) :
      GroupBLineSpace M b s) = f.1 :=
  coe_supportInclₗᵢ (groupBLineMeasure M b s) (Set.preimage_mono Set.Icc_subset_Ici_self) f

/-- Underlying `GroupBLineSpace` value of `groupGeOneToLowerBoundedₗᵢ`. -/
theorem coe_groupGeOneToLowerBoundedₗᵢ (M : ModulatedLCAGroup G) (b s : ℝ) {a : ℝ} (ha : 1 < a)
    (f : groupGeOneSubspace M b s) :
    ((groupGeOneToLowerBoundedₗᵢ M b s ha f : groupLowerBoundedSubspace M b s a) :
      GroupBLineSpace M b s) = f.1 :=
  coe_supportInclₗᵢ (groupBLineMeasure M b s)
    (Set.preimage_mono (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))) f

/-- Underlying `GroupBLineSpace` value of `groupLowerBoundedToGeOneL`. -/
theorem coe_groupLowerBoundedToGeOneL (M : ModulatedLCAGroup G) (b s a : ℝ)
    (f : groupLowerBoundedSubspace M b s a) :
    ((groupLowerBoundedToGeOneL M b s a f : groupGeOneSubspace M b s) :
      GroupBLineSpace M b s) =
      indicatorCLM (groupBLineMeasure M b s) (E := M.normReal ⁻¹' Set.Ici (1 : ℝ))
        (measurableSet_Ici.preimage M.measurable_normReal) f.1 :=
  coe_supportProjCLM (groupBLineMeasure M b s)
    (measurableSet_Ici.preimage M.measurable_normReal) f

/-- Underlying `GroupBLineSpace` value of `groupLowerBoundedToCompactL`. -/
theorem coe_groupLowerBoundedToCompactL (M : ModulatedLCAGroup G) (b s a : ℝ)
    (f : groupLowerBoundedSubspace M b s a) :
    ((groupLowerBoundedToCompactL M b s a f : groupCompactSupportSubspace M b s a) :
      GroupBLineSpace M b s) =
      indicatorCLM (groupBLineMeasure M b s) (E := M.normReal ⁻¹' Set.Icc a⁻¹ 1)
        (measurableSet_Icc.preimage M.measurable_normReal) f.1 :=
  coe_supportProjCLM (groupBLineMeasure M b s)
    (measurableSet_Icc.preimage M.measurable_normReal) f

private theorem coe_groupSupportFubiniEquiv_congr_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) {S : Submodule ℂ (BLineSpace b s)}
    (e : S ≃ₗᵢ[ℂ] supportSubmodule (bLineMeasure b s) E)
    (he : ∀ ψ : S, (e ψ : BLineSpace b s) = ψ.1) (φ : Lp ℂ 2 M.unitMeasure) (ψ : S) :
    (((HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure)) e).trans
        (groupSupportFubiniEquiv M b s hE) (HilbertTensor.tmul ℂ φ ψ) :
        groupSupportSubspace M b s E) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ.1) := by
  have h1 : (HilbertTensor.congrIsometry (.refl ℂ (Lp ℂ 2 M.unitMeasure)) e).trans
        (groupSupportFubiniEquiv M b s hE) (HilbertTensor.tmul ℂ φ ψ) =
      groupSupportFubiniEquiv M b s hE (HilbertTensor.tmul ℂ φ (e ψ)) := by
    change groupSupportFubiniEquiv M b s hE
      (HilbertTensor.congrIsometry (.refl ℂ _) e (HilbertTensor.tmul ℂ φ ψ)) = _
    rw [HilbertTensor.congrIsometry_tmul]; rfl
  rw [h1, ← he ψ]
  exact coe_groupSupportFubiniEquiv_tmul M b s hE φ (e ψ)

/-- Underlying `GroupBLineSpace` value of `groupCompactSupportFubiniEquiv` on pure tensors. -/
theorem coe_groupCompactSupportFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s a : ℝ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : compactSupportSubspace b s a) :
    ((groupCompactSupportFubiniEquiv M b s a (HilbertTensor.tmul ℂ φ ψ) :
        groupCompactSupportSubspace M b s a) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ.1) :=
  coe_groupSupportFubiniEquiv_congr_tmul M b s measurableSet_Icc
    (compactSupportSubspaceEquiv b s a) (coe_compactSupportSubspaceEquiv b s a) φ ψ

/-- Underlying `GroupBLineSpace` value of `groupLowerBoundedFubiniEquiv` on pure tensors. -/
theorem coe_groupLowerBoundedFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s a : ℝ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : lowerBoundedSubspace b s a) :
    ((groupLowerBoundedFubiniEquiv M b s a (HilbertTensor.tmul ℂ φ ψ) :
        groupLowerBoundedSubspace M b s a) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ.1) :=
  coe_groupSupportFubiniEquiv_congr_tmul M b s measurableSet_Ici
    (lowerBoundedSubspaceEquiv b s a) (coe_lowerBoundedSubspaceEquiv b s a) φ ψ

/-- Underlying `GroupBLineSpace` value of `groupGeOneFubiniEquiv` on pure tensors. -/
theorem coe_groupGeOneFubiniEquiv_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    (φ : Lp ℂ 2 M.unitMeasure) (ψ : geOneSubspace b s) :
    ((groupGeOneFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ) :
        groupGeOneSubspace M b s) : GroupBLineSpace M b s) =
      groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ.1) :=
  coe_groupSupportFubiniEquiv_congr_tmul M b s measurableSet_Ici
    (geOneSubspaceEquiv b s) (coe_geOneSubspaceEquiv b s) φ ψ

private theorem groupFubini_indicator_tmul (M : ModulatedLCAGroup G) (b s : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) (φ : Lp ℂ 2 M.unitMeasure) (ψ : BLineSpace b s) :
    indicatorCLM (groupBLineMeasure M b s) (hE.preimage M.measurable_normReal)
        (groupBLineFubiniEquiv M b s (HilbertTensor.tmul ℂ φ ψ)) =
      groupBLineFubiniEquiv M b s
        (HilbertTensor.tmul ℂ φ (indicatorCLM (bLineMeasure b s) hE ψ)) := by
  have hcomp := congrArg
    (fun T : HilbertTensor ℂ (Lp ℂ 2 M.unitMeasure) (BLineSpace b s) →L[ℂ] GroupBLineSpace M b s ↦
      T (HilbertTensor.tmul ℂ φ ψ))
    (groupBLineFubiniEquiv_comp_indicatorCLM M b s hE)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, HilbertTensor.mapL_tmul,
    ContinuousLinearMap.id_apply] using hcomp.symm

/-- Commutativity of the left inclusion with the restricted Fubini Hilbert tensor unitaries. -/
theorem groupCompactToLowerBoundedₗᵢ_comp_fubiniEquiv (M : ModulatedLCAGroup G) (b s a : ℝ) :
    (groupCompactToLowerBoundedₗᵢ M b s a).toContinuousLinearMap ∘L
        (groupCompactSupportFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap =
      (groupLowerBoundedFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap ∘L
        (hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure)
          (compactToLowerBoundedₗᵢ b s a)).toContinuousLinearMap := by
  refine HilbertTensor.hom_ext fun φ ψ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [coe_groupCompactToLowerBoundedₗᵢ, hilbertTensorLeftInclₗᵢ_tmul,
    coe_groupCompactSupportFubiniEquiv_tmul, coe_groupLowerBoundedFubiniEquiv_tmul,
    coe_compactToLowerBoundedₗᵢ]

/-- Commutativity of the right splitting inclusion with the restricted Fubini unitaries. -/
theorem groupGeOneToLowerBoundedₗᵢ_comp_fubiniEquiv (M : ModulatedLCAGroup G) (b s : ℝ)
    {a : ℝ} (ha : 1 < a) :
    (groupGeOneToLowerBoundedₗᵢ M b s ha).toContinuousLinearMap ∘L
        (groupGeOneFubiniEquiv M b s).toLinearIsometry.toContinuousLinearMap =
      (groupLowerBoundedFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap ∘L
        (hilbertTensorLeftInclₗᵢ (Lp ℂ 2 M.unitMeasure)
          (geOneToLowerBoundedₗᵢ b s ha)).toContinuousLinearMap := by
  refine HilbertTensor.hom_ext fun φ ψ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [coe_groupGeOneToLowerBoundedₗᵢ, hilbertTensorLeftInclₗᵢ_tmul,
    coe_groupGeOneFubiniEquiv_tmul, coe_groupLowerBoundedFubiniEquiv_tmul,
    coe_geOneToLowerBoundedₗᵢ]

/-- Commutativity of `groupLowerBoundedToGeOneL` with the restricted Fubini unitaries. -/
theorem groupLowerBoundedToGeOneL_comp_fubiniEquiv (M : ModulatedLCAGroup G) (b s a : ℝ) :
    (groupLowerBoundedToGeOneL M b s a) ∘L
        (groupLowerBoundedFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap =
      (groupGeOneFubiniEquiv M b s).toLinearIsometry.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (lowerBoundedToGeOneL b s a) := by
  refine HilbertTensor.hom_ext fun φ ψ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [coe_groupLowerBoundedToGeOneL, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    coe_groupLowerBoundedFubiniEquiv_tmul, coe_groupGeOneFubiniEquiv_tmul,
    coe_lowerBoundedToGeOneL]
  exact groupFubini_indicator_tmul M b s (E := Set.Ici (1 : ℝ)) measurableSet_Ici φ ψ.1

/-- Commutativity of `groupLowerBoundedToCompactL` with the restricted Fubini unitaries. -/
theorem groupLowerBoundedToCompactL_comp_fubiniEquiv (M : ModulatedLCAGroup G) (b s a : ℝ) :
    (groupLowerBoundedToCompactL M b s a) ∘L
        (groupLowerBoundedFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap =
      (groupCompactSupportFubiniEquiv M b s a).toLinearIsometry.toContinuousLinearMap ∘L
        HilbertTensor.mapL (.id ℂ (Lp ℂ 2 M.unitMeasure)) (lowerBoundedToCompactL b s a) := by
  refine HilbertTensor.hom_ext fun φ ψ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [coe_groupLowerBoundedToCompactL, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    coe_groupLowerBoundedFubiniEquiv_tmul, coe_groupCompactSupportFubiniEquiv_tmul,
    coe_lowerBoundedToCompactL]
  exact groupFubini_indicator_tmul M b s (E := Set.Icc a⁻¹ 1) measurableSet_Icc φ ψ.1

end GroupSpaces

/-! ### 3. Concrete non-degenerate instances of `ModulatedLCAGroup` -/

section ConcreteInstances

/-- The trivial-kernel modulated LCA group `ℝ≥0ˣ` with `unitMeasure = Measure.dirac 1`. -/
noncomputable def modulatedNNRealUnits : ModulatedLCAGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom := fun _ ↦ rfl
  compact_ker :=
    have : Subsingleton ((ContinuousMonoidHom.id ℝ≥0ˣ).toMonoidHom.ker) :=
      ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
    inferInstance
  unitMeasure := Measure.dirac 1
  isFinite_unitMeasure := inferInstance

/-- Continuous norm homomorphism `ℂˣ →ₜ* ℝ≥0ˣ` given by `z ↦ ‖(z : ℂ)‖₊`. -/
noncomputable def complexUnitsNorm : ℂˣ →ₜ* ℝ≥0ˣ where
  toFun z := Units.mk0 ‖(z : ℂ)‖₊ (nnNorm_ne_zero_iff.mpr z.ne_zero)
  map_one' := Units.ext (by simp)
  map_mul' z w := Units.ext (by simp)
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact continuous_nnNorm.comp Units.continuous_val

/-- Continuous positive-real section `ℝ≥0ˣ →ₜ* ℂˣ` embedding `t ↦ ((t : ℝ≥0) : ℂ)`. -/
noncomputable def complexUnitsSection : ℝ≥0ˣ →ₜ* ℂˣ where
  toFun t := Units.mk0 (((t : ℝ≥0) : ℝ) : ℂ) (by exact_mod_cast (Units.ne_zero t))
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp)
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp Units.continuous_val)

/-- `complexUnitsSection` is a right inverse to `complexUnitsNorm`. -/
@[simp]
theorem complexUnitsNorm_complexUnitsSection (t : ℝ≥0ˣ) :
    complexUnitsNorm (complexUnitsSection t) = t := by
  apply Units.ext
  apply NNReal.coe_injective
  change ‖(((t : ℝ≥0) : ℝ) : ℂ)‖ = ((t : ℝ≥0) : ℝ)
  simp

/-- Topological group isomorphism between `ker complexUnitsNorm ≤ ℂˣ` and `Circle`. -/
noncomputable def complexUnitsKerEquivCircle :
    complexUnitsNorm.toMonoidHom.ker ≃ₜ* Circle where
  toFun z := ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.mpr (by
    have hz : complexUnitsNorm z.1 = 1 := z.2
    have hnn : ‖(z.1 : ℂ)‖₊ = 1 := congrArg Units.val hz
    simpa [coe_nnNorm] using congrArg NNReal.toReal hnn)⟩
  invFun c := ⟨Circle.toUnits c, by
    change complexUnitsNorm (Circle.toUnits c) = 1
    apply Units.ext
    change ‖(c : ℂ)‖₊ = 1
    exact Circle.nnNorm_coe c⟩
  left_inv z := Subtype.ext (Units.ext rfl)
  right_inv c := Subtype.ext rfl
  map_mul' z w := Subtype.ext rfl
  continuous_toFun :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.isEmbedding_val₀.continuous_iff]
    exact continuous_subtype_val

/-- Compactness of `ker complexUnitsNorm` via `complexUnitsKerEquivCircle`. -/
instance instCompactSpaceComplexUnitsKer :
    CompactSpace (complexUnitsNorm.toMonoidHom.ker) :=
  ⟨Set.range_eq_univ.mpr complexUnitsKerEquivCircle.symm.surjective ▸
    isCompact_range complexUnitsKerEquivCircle.symm.continuous⟩

/-- The genuine non-degenerate modulated LCA group `ℂˣ` with infinite compact unit group
`UnitGroup ≃ₜ* Circle` and normalized probability Haar measure. -/
noncomputable def modulatedComplexUnits : ModulatedLCAGroup ℂˣ where
  norm := complexUnitsNorm
  sectionHom := complexUnitsSection
  norm_sectionHom := complexUnitsNorm_complexUnitsSection
  compact_ker := instCompactSpaceComplexUnitsKer
  unitMeasure := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (complexUnitsNorm.toMonoidHom.ker))
  isFinite_unitMeasure :=
    have : IsProbabilityMeasure (Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (complexUnitsNorm.toMonoidHom.ker))) :=
      ⟨Measure.haarMeasure_self⟩
    inferInstance

/-- The unit measure on `modulatedComplexUnits.UnitGroup` is a probability measure. -/
instance instIsProbabilityMeasureComplexUnitsUnitMeasure :
    IsProbabilityMeasure modulatedComplexUnits.unitMeasure :=
  ⟨Measure.haarMeasure_self⟩

/-- The unit measure on `modulatedComplexUnits.UnitGroup` is a Haar measure. -/
instance instIsHaarMeasureComplexUnitsUnitMeasure :
    modulatedComplexUnits.unitMeasure.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- `modulatedComplexUnits.UnitGroup` is infinite (isomorphic to `Circle`). -/
instance instInfiniteComplexUnitsUnitGroup :
    Infinite modulatedComplexUnits.UnitGroup := by
  refine Infinite.of_injective (fun n : ℕ ↦
    complexUnitsKerEquivCircle.symm (Circle.exp (((n + 1 : ℝ)⁻¹) * Real.pi))) fun m n hmn ↦ ?_
  have hcos : Real.cos (((m + 1 : ℝ)⁻¹) * Real.pi) = Real.cos (((n + 1 : ℝ)⁻¹) * Real.pi) := by
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun z : Circle ↦ (z : ℂ).re) (complexUnitsKerEquivCircle.symm.injective hmn)
  have hmem : ∀ k : ℕ, ((k + 1 : ℝ)⁻¹) * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := fun k ↦
    ⟨by positivity, mul_le_of_le_one_left Real.pi_pos.le (inv_le_one_of_one_le₀ (by linarith))⟩
  have heq := Real.strictAntiOn_cos.injOn (hmem m) (hmem n) hcos
  exact_mod_cast (by linarith [inv_injective (mul_right_cancel₀ Real.pi_pos.ne' heq)] :
    (m : ℝ) = (n : ℝ))

/-- Non-degeneracy witness: `Lp ℂ 2 modulatedComplexUnits.unitMeasure` is nontrivial. -/
instance instNontrivialLpUnitMeasureComplexUnits :
    Nontrivial (Lp ℂ 2 modulatedComplexUnits.unitMeasure) := by
  let f : Lp ℂ 2 modulatedComplexUnits.unitMeasure :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ)
  refine ⟨⟨f, 0, fun hf ↦ ?_⟩⟩
  have hnorm : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [Measure.real_def]
  rw [hf, norm_zero] at hnorm
  norm_num at hnorm

end ConcreteInstances

end MeasureTheory.HardySobolev
