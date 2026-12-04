/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.TopologicalSemihypergroup.Extend
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Topological semihypergroups, hypergroups, and homomorphisms

Let `K` be a locally compact Hausdorff space with its Borel σ-algebra, and denote by
`M(K) := MeasureTheory.VectorMeasure.regularSubmodule K ℂ` the space of complex regular Borel
measures on `K` and by `M⁺(K) := PaperLib.MeasureTheory.RegularPosMeasure K` its cone of finite
nonnegative regular Borel measures equipped with the cone topology.

Following Jewett (1975) and Bandyopadhyay, a **topological semihypergroup** is a locally compact
Hausdorff space `K` together with an associative `ℂ`-bilinear convolution `*` on `M(K)` that
preserves `M⁺(K)`, is jointly continuous on `M⁺(K) × M⁺(K)` in the cone topology, sends every pair
of Dirac measures `(δₓ, δᵧ)` to a compactly supported probability measure `δₓ * δᵧ`, and makes the
support map `(x, y) ↦ supp(δₓ * δᵧ)` continuous into `TopologicalSpace.NonemptyCompacts K` equipped
with the Vietoris (Michael) topology.

Relaxing joint continuity of convolution on `M⁺(K) × M⁺(K)` to separate continuity in the right
factor, the left factor, or both yields **left topological**, **right topological**, and
**semitopological** semihypergroups respectively. Adding an identity element `1` and a continuous
involution `x ↦ x⁻¹` compatible with convolution and the support condition `1 ∈ supp(δₓ * δᵧ) ↔
x = y⁻¹` gives a **topological hypergroup**.

We also formalize subset convolution `setConv`, semihypergroup identities, **pure semihypergroups**
(where `δₓ * δᵧ ≠ δₑ` for all `x, y ≠ e`, equivalently `e ∈ supp(δₓ * δᵧ) →
¬ (supp(δₓ * δᵧ)).Subsingleton`), bundled **semihypergroup homomorphisms** `SemihypergroupHom K H`
(and their equivalence with pushforward compatibility `(δₓ * δᵧ).map φ = δ_{φ x} * δ_{φ y}`),
**sub-semihypergroups** `IsSubSemihypergroup`, and closed sub-semihypergroup embeddings
`SemihypergroupSubembedding`.

## Main declarations

* `PaperLib.MeasureTheory.PreTopologicalSemihypergroup`: algebraic and support axioms (A1), (A3),
  (A4) common to left/right/semitopological/topological semihypergroups, together with
  `diracConvSupp`.
* `PaperLib.MeasureTheory.LeftTopologicalSemihypergroup`,
  `PaperLib.MeasureTheory.RightTopologicalSemihypergroup`,
  `PaperLib.MeasureTheory.SemitopologicalSemihypergroup`,
  `PaperLib.MeasureTheory.TopologicalSemihypergroup`: continuity hierarchy for convolution on
  `M⁺(K)`.
* `PaperLib.MeasureTheory.TopologicalSemihypergroup.ofPosConv`,
  `PaperLib.MeasureTheory.TopologicalSemihypergroup.ofConv`:
  convenience constructors from a positive convolution or complex convolution.
* `PaperLib.MeasureTheory.setConv`: convolution of subsets
  `A * B = ⋃ x ∈ A, ⋃ y ∈ B, supp(δₓ * δᵧ)`.
* `PaperLib.MeasureTheory.IsSemihypergroupIdentity`: identity element predicate with uniqueness and
  convolution laws.
* `PaperLib.MeasureTheory.IsPureSemihypergroup`: pure semihypergroup predicate and equivalence
  between the measure and support formulations.
* `PaperLib.MeasureTheory.TopologicalHypergroup`: locally compact Hausdorff hypergroup (Jewett
  convo).
* `PaperLib.MeasureTheory.SemihypergroupHom`: continuous homomorphisms between semihypergroups and
  equivalence with measure pushforward.
* `PaperLib.MeasureTheory.IsSubSemihypergroup`,
  `PaperLib.MeasureTheory.SemihypergroupSubembedding`: closed sub-semihypergroups and closed
  embeddings of sub-semihypergroups.

## References

* R. I. Jewett, *Spaces with an abstract convolution of measures*, Adv. Math. 18 (1975), 1–101.
* C. Bandyopadhyay, *Free Product on Semihypergroups*, Semigroup Forum 102 (2021), 28–47.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Pre-topological semihypergroups and the continuity hierarchy -/

/-- A pre-topological semihypergroup structure on a locally compact Hausdorff Borel space `K`,
encoding axioms (A1), (A3), (A4) and positivity of convolution without yet imposing continuity
of convolution on `M⁺(K)`. -/
class PreTopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  /-- Associative `ℂ`-bilinear convolution on complex regular Borel measures `M(K)`. -/
  conv : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ]
    VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ
  /-- Associativity of convolution on `M(K)`. -/
  conv_assoc : ∀ μ ν ρ, conv (conv μ ν) ρ = conv μ (conv ν ρ)
  /-- Restriction of convolution to finite nonnegative regular Borel measures `M⁺(K)`. -/
  posConv : RegularPosMeasure K → RegularPosMeasure K → RegularPosMeasure K
  /-- Compatibility of `posConv` with `conv` under the canonical embedding `M⁺(K) ↪ M(K)`. -/
  toComplexMeasure_posConv : ∀ μ ν,
    (posConv μ ν).toComplexMeasure = conv μ.toComplexMeasure ν.toComplexMeasure
  /-- The convolution of two Dirac measures is a probability measure. -/
  conv_dirac_prob : ∀ x y : K,
    IsProbabilityMeasure (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure
  /-- The convolution of two Dirac measures has compact support. -/
  conv_dirac_compactSupport : ∀ x y : K,
    IsCompact (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support
  /-- The support map `(x, y) ↦ supp(δₓ * δᵧ)` is continuous into `NonemptyCompacts K` with the
  Vietoris (Michael) topology. -/
  continuous_supp_conv_dirac : Continuous fun p : K × K ↦
    (⟨⟨(posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure.support,
        conv_dirac_compactSupport p.1 p.2⟩,
      have : IsProbabilityMeasure
          (posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure :=
        conv_dirac_prob p.1 p.2
      RegularPosMeasure.support_nonempty_of_isProbabilityMeasure _⟩ :
      TopologicalSpace.NonemptyCompacts K)

section PreTopologicalSemihypergroup

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [PreTopologicalSemihypergroup K]

/-- The convolution of two Dirac measures has probability measure law. -/
@[expose]
instance instIsProbabilityMeasurePosConvDirac (x y : K) :
    IsProbabilityMeasure
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure :=
  PreTopologicalSemihypergroup.conv_dirac_prob x y

/-- The compact nonempty support `supp(δₓ * δᵧ)` as an element of
`TopologicalSpace.NonemptyCompacts K`. -/
@[expose]
def diracConvSupp (x y : K) : TopologicalSpace.NonemptyCompacts K :=
  ⟨⟨(PreTopologicalSemihypergroup.posConv
      (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support,
    PreTopologicalSemihypergroup.conv_dirac_compactSupport x y⟩,
    RegularPosMeasure.support_nonempty_of_isProbabilityMeasure _⟩

@[simp]
theorem coe_diracConvSupp (x y : K) :
    (diracConvSupp x y : Set K) =
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support := rfl

/-- The support map `(x, y) ↦ supp(δₓ * δᵧ)` into `NonemptyCompacts K` is continuous. -/
@[fun_prop]
theorem continuous_diracConvSupp : Continuous fun p : K × K ↦ diracConvSupp p.1 p.2 :=
  PreTopologicalSemihypergroup.continuous_supp_conv_dirac

/-- The support map `(x, y) ↦ supp(δₓ * δᵧ)` into `Compacts K` is continuous. -/
@[fun_prop]
theorem continuous_toCompacts_diracConvSupp :
    Continuous fun p : K × K ↦ (diracConvSupp p.1 p.2).toCompacts :=
  TopologicalSpace.NonemptyCompacts.continuous_toCompacts.comp continuous_diracConvSupp

/-- `posConv` is associative on `RegularPosMeasure K`. -/
theorem posConv_assoc (μ ν ρ : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv (PreTopologicalSemihypergroup.posConv μ ν) ρ =
      PreTopologicalSemihypergroup.posConv μ (PreTopologicalSemihypergroup.posConv ν ρ) := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp only [PreTopologicalSemihypergroup.toComplexMeasure_posConv,
    PreTopologicalSemihypergroup.conv_assoc]

@[simp]
theorem posConv_zero_left (ν : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv 0 ν = 0 := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

@[simp]
theorem posConv_zero_right (μ : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv μ 0 = 0 := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

theorem posConv_add_left (μ₁ μ₂ ν : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv (μ₁ + μ₂) ν =
      PreTopologicalSemihypergroup.posConv μ₁ ν + PreTopologicalSemihypergroup.posConv μ₂ ν := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

theorem posConv_add_right (μ ν₁ ν₂ : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv μ (ν₁ + ν₂) =
      PreTopologicalSemihypergroup.posConv μ ν₁ + PreTopologicalSemihypergroup.posConv μ ν₂ := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

theorem posConv_smul_left (c : ℝ≥0) (μ ν : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv (c • μ) ν =
      c • PreTopologicalSemihypergroup.posConv μ ν := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

theorem posConv_smul_right (c : ℝ≥0) (μ ν : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv μ (c • ν) =
      c • PreTopologicalSemihypergroup.posConv μ ν := by
  apply RegularPosMeasure.toComplexMeasure_injective
  simp [PreTopologicalSemihypergroup.toComplexMeasure_posConv]

variable (K) in
/-- `posConv` packaged as an `ℝ≥0`-bilinear map on `RegularPosMeasure K`. -/
@[expose]
def posConvBilinear :
    RegularPosMeasure K →ₗ[ℝ≥0] RegularPosMeasure K →ₗ[ℝ≥0] RegularPosMeasure K where
  toFun μ :=
    { toFun := PreTopologicalSemihypergroup.posConv μ
      map_add' := posConv_add_right μ
      map_smul' := fun c ν ↦ posConv_smul_right c μ ν }
  map_add' μ₁ μ₂ := by
    ext ν s _
    exact congrArg (fun ρ : RegularPosMeasure K ↦ ρ.toMeasure s) (posConv_add_left μ₁ μ₂ ν)
  map_smul' c μ := by
    ext ν s _
    exact congrArg (fun ρ : RegularPosMeasure K ↦ ρ.toMeasure s) (posConv_smul_left c μ ν)

@[simp]
theorem posConvBilinear_apply (μ ν : RegularPosMeasure K) :
    posConvBilinear K μ ν = PreTopologicalSemihypergroup.posConv μ ν := rfl

/-- Convolution of two subsets of a pre-topological semihypergroup:
`setConv A B = ⋃ x ∈ A, ⋃ y ∈ B, supp(δₓ * δᵧ)`. -/
@[expose]
def setConv (A B : Set K) : Set K :=
  ⋃ x ∈ A, ⋃ y ∈ B,
    (PreTopologicalSemihypergroup.posConv
      (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support

theorem mem_setConv_iff {A B : Set K} {z : K} :
    z ∈ setConv A B ↔
      ∃ x ∈ A, ∃ y ∈ B,
        z ∈ (PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support := by
  simp [setConv]

theorem setConv_mono {A₁ A₂ B₁ B₂ : Set K} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setConv A₁ B₁ ⊆ setConv A₂ B₂ := by
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_setConv_iff.mp hz
  exact mem_setConv_iff.mpr ⟨x, hA hx, y, hB hy, hxy⟩

@[simp]
theorem setConv_empty_left (B : Set K) : setConv (∅ : Set K) B = ∅ := by
  simp [setConv]

@[simp]
theorem setConv_empty_right (A : Set K) : setConv A (∅ : Set K) = ∅ := by
  simp [setConv]

@[simp]
theorem setConv_singleton (x y : K) :
    setConv ({x} : Set K) ({y} : Set K) =
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support := by
  simp [setConv]

end PreTopologicalSemihypergroup

/-- A **left topological semihypergroup**: left translation `μ ↦ ω * μ` is continuous on `M⁺(K)`
for every `ω : RegularPosMeasure K`. -/
class LeftTopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    extends PreTopologicalSemihypergroup K where
  /-- Continuity of left convolution `μ ↦ ω * μ` on `M⁺(K)`. -/
  continuous_left_posConv : ∀ ω : RegularPosMeasure K, Continuous (posConv ω)

/-- A **right topological semihypergroup**: right translation `μ ↦ μ * ω` is continuous on `M⁺(K)`
for every `ω : RegularPosMeasure K`. -/
class RightTopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    extends PreTopologicalSemihypergroup K where
  /-- Continuity of right convolution `μ ↦ μ * ω` on `M⁺(K)`. -/
  continuous_right_posConv : ∀ ω : RegularPosMeasure K, Continuous (fun μ ↦ posConv μ ω)

/-- A **semitopological semihypergroup**: convolution is separately continuous on `M⁺(K)`. -/
class SemitopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    extends LeftTopologicalSemihypergroup K, RightTopologicalSemihypergroup K

/-- A **topological semihypergroup**: convolution is jointly continuous on `M⁺(K) × M⁺(K)` in the
cone topology (Jewett's semiconvo). -/
class TopologicalSemihypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    extends SemitopologicalSemihypergroup K where
  /-- Joint continuity of convolution on `M⁺(K) × M⁺(K)`. -/
  continuous_posConv :
    Continuous (fun p : RegularPosMeasure K × RegularPosMeasure K ↦ posConv p.1 p.2)

namespace TopologicalSemihypergroup

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- In a topological semihypergroup, convolution on `M(K)` is positive continuous. -/
theorem conv_posContinuous [TopologicalSemihypergroup K] :
    IsPosContinuousBilinear (PreTopologicalSemihypergroup.conv (K := K)) :=
  ⟨PreTopologicalSemihypergroup.posConv,
    fun μ ν ↦ (PreTopologicalSemihypergroup.toComplexMeasure_posConv μ ν).symm,
    TopologicalSemihypergroup.continuous_posConv⟩

/-- Construct a `TopologicalSemihypergroup K` directly from a jointly continuous `ℝ≥0`-bilinear
positive convolution `posConv` (automatically extending to `M(K)` and deriving separate
continuities). -/
@[expose, instance_reducible]
def ofPosConv
    (posConv : RegularPosMeasure K →ₗ[ℝ≥0] RegularPosMeasure K →ₗ[ℝ≥0] RegularPosMeasure K)
    (hassoc : ∀ μ ν ρ, posConv (posConv μ ν) ρ = posConv μ (posConv ν ρ))
    (hcont : Continuous fun p : RegularPosMeasure K × RegularPosMeasure K ↦ posConv p.1 p.2)
    (hprob : ∀ x y : K,
      IsProbabilityMeasure
        (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure)
    (hcomp : ∀ x y : K,
      IsCompact (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support)
    (hsupp : Continuous fun p : K × K ↦
      (⟨⟨(posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure.support,
          hcomp p.1 p.2⟩,
        have : IsProbabilityMeasure
            (posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure :=
          hprob p.1 p.2
        RegularPosMeasure.support_nonempty_of_isProbabilityMeasure _⟩ :
        TopologicalSpace.NonemptyCompacts K)) :
    TopologicalSemihypergroup K where
  conv := RegularPosMeasure.extendBilinear posConv
  conv_assoc := fun μ ν ρ ↦ by
    have hL : ∀ a b c : RegularPosMeasure K,
        RegularPosMeasure.extendBilinear posConv
            (RegularPosMeasure.extendBilinear posConv a.toComplexMeasure b.toComplexMeasure)
            c.toComplexMeasure =
          RegularPosMeasure.extendBilinear posConv a.toComplexMeasure
            (RegularPosMeasure.extendBilinear posConv b.toComplexMeasure c.toComplexMeasure) := by
      intro a b c
      simp only [RegularPosMeasure.extendBilinear_toComplexMeasure, hassoc]
    have h1 : ∀ a b : RegularPosMeasure K,
        (RegularPosMeasure.extendBilinear posConv
            (RegularPosMeasure.extendBilinear posConv a.toComplexMeasure b.toComplexMeasure)) =
          (RegularPosMeasure.extendBilinear posConv a.toComplexMeasure).comp
            (RegularPosMeasure.extendBilinear posConv b.toComplexMeasure) := fun a b ↦
      ext_of_toComplexMeasure_linear fun c ↦ hL a b c
    have h2 : ∀ a : RegularPosMeasure K,
        ∀ ν' : VectorMeasure.regularSubmodule K ℂ,
          RegularPosMeasure.extendBilinear posConv
              (RegularPosMeasure.extendBilinear posConv a.toComplexMeasure ν') ρ =
            RegularPosMeasure.extendBilinear posConv a.toComplexMeasure
              (RegularPosMeasure.extendBilinear posConv ν' ρ) := by
      intro a
      let L₁ : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ :=
        { toFun := fun ν' ↦ RegularPosMeasure.extendBilinear posConv
            (RegularPosMeasure.extendBilinear posConv a.toComplexMeasure ν') ρ
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      let L₂ : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ :=
        { toFun := fun ν' ↦ RegularPosMeasure.extendBilinear posConv a.toComplexMeasure
            (RegularPosMeasure.extendBilinear posConv ν' ρ)
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      have heq : L₁ = L₂ := ext_of_toComplexMeasure_linear fun b ↦ by
        simpa [L₁, L₂] using LinearMap.congr_fun (h1 a b) ρ
      exact fun ν' ↦ LinearMap.congr_fun heq ν'
    let M₁ : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ :=
      { toFun := fun μ' ↦ RegularPosMeasure.extendBilinear posConv
          (RegularPosMeasure.extendBilinear posConv μ' ν) ρ
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let M₂ : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ :=
      { toFun := fun μ' ↦ RegularPosMeasure.extendBilinear posConv μ'
          (RegularPosMeasure.extendBilinear posConv ν ρ)
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    have heq : M₁ = M₂ := ext_of_toComplexMeasure_linear fun a ↦ h2 a ν
    exact LinearMap.congr_fun heq μ
  posConv := fun μ ν ↦ posConv μ ν
  toComplexMeasure_posConv := fun μ ν ↦
    (RegularPosMeasure.extendBilinear_toComplexMeasure posConv μ ν).symm
  conv_dirac_prob := hprob
  conv_dirac_compactSupport := hcomp
  continuous_supp_conv_dirac := hsupp
  continuous_left_posConv := fun ω ↦ hcont.comp (continuous_const.prodMk continuous_id)
  continuous_right_posConv := fun ω ↦ hcont.comp (continuous_id.prodMk continuous_const)
  continuous_posConv := hcont

/-- Construct a `TopologicalSemihypergroup K` from an associative `ℂ`-bilinear convolution `conv`
on `M(K)` together with its positive restriction `posConv` and joint continuity. -/
@[expose, instance_reducible]
def ofConv
    (conv : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ)
    (hassoc : ∀ μ ν ρ, conv (conv μ ν) ρ = conv μ (conv ν ρ))
    (posConv : RegularPosMeasure K → RegularPosMeasure K → RegularPosMeasure K)
    (hcompat : ∀ μ ν, (posConv μ ν).toComplexMeasure = conv μ.toComplexMeasure ν.toComplexMeasure)
    (hcont : Continuous fun p : RegularPosMeasure K × RegularPosMeasure K ↦ posConv p.1 p.2)
    (hprob : ∀ x y : K,
      IsProbabilityMeasure
        (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure)
    (hcomp : ∀ x y : K,
      IsCompact (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support)
    (hsupp : Continuous fun p : K × K ↦
      (⟨⟨(posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure.support,
          hcomp p.1 p.2⟩,
        have : IsProbabilityMeasure
            (posConv (RegularPosMeasure.dirac p.1) (RegularPosMeasure.dirac p.2)).toMeasure :=
          hprob p.1 p.2
        RegularPosMeasure.support_nonempty_of_isProbabilityMeasure _⟩ :
        TopologicalSpace.NonemptyCompacts K)) :
    TopologicalSemihypergroup K where
  conv := conv
  conv_assoc := hassoc
  posConv := posConv
  toComplexMeasure_posConv := hcompat
  conv_dirac_prob := hprob
  conv_dirac_compactSupport := hcomp
  continuous_supp_conv_dirac := hsupp
  continuous_left_posConv := fun _ ↦ hcont.comp (continuous_const.prodMk continuous_id)
  continuous_right_posConv := fun _ ↦ hcont.comp (continuous_id.prodMk continuous_const)
  continuous_posConv := hcont

end TopologicalSemihypergroup

/-! ### Identities and pure semihypergroups -/

section IdentityAndPurity

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- An element `e : K` is a **semihypergroup identity** if `δₑ * δₓ = δₓ = δₓ * δₑ` for all
`x : K`. -/
@[expose]
def IsSemihypergroupIdentity [PreTopologicalSemihypergroup K] (e : K) : Prop :=
  ∀ x : K,
    PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac e) (RegularPosMeasure.dirac x) =
      RegularPosMeasure.dirac x ∧
    PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac e) =
      RegularPosMeasure.dirac x

/-- A semihypergroup identity is unique if it exists. -/
theorem IsSemihypergroupIdentity.unique [PreTopologicalSemihypergroup K] {e₁ e₂ : K}
    (h₁ : IsSemihypergroupIdentity e₁) (h₂ : IsSemihypergroupIdentity e₂) : e₁ = e₂ := by
  have hdir : RegularPosMeasure.dirac e₁ = RegularPosMeasure.dirac e₂ := by
    calc RegularPosMeasure.dirac e₁
        = PreTopologicalSemihypergroup.posConv
            (RegularPosMeasure.dirac e₁) (RegularPosMeasure.dirac e₂) := (h₂ e₁).2.symm
      _ = RegularPosMeasure.dirac e₂ := (h₁ e₂).1
  exact RegularPosMeasure.isEmbedding_dirac.injective hdir

/-- Left convolution with `δₑ` is the identity on `M⁺(K)` in a left topological semihypergroup. -/
theorem IsSemihypergroupIdentity.posConv_left [LeftTopologicalSemihypergroup K] {e : K}
    (he : IsSemihypergroupIdentity e) (μ : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac e) μ = μ := by
  have hfn : PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac e) = id := by
    refine Continuous.ext_on RegularPosMeasure.dense_diracCombinations
      (LeftTopologicalSemihypergroup.continuous_left_posConv (RegularPosMeasure.dirac e))
      continuous_id ?_
    rintro ν ⟨s, c, rfl⟩
    change PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac e)
      (∑ x ∈ s, c x • RegularPosMeasure.dirac x) = ∑ x ∈ s, c x • RegularPosMeasure.dirac x
    rw [← posConvBilinear_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, posConvBilinear_apply, (he x).1]
  exact congrFun hfn μ

/-- Right convolution with `δₑ` is the identity on `M⁺(K)` in a right topological
semihypergroup. -/
theorem IsSemihypergroupIdentity.posConv_right [RightTopologicalSemihypergroup K] {e : K}
    (he : IsSemihypergroupIdentity e) (μ : RegularPosMeasure K) :
    PreTopologicalSemihypergroup.posConv μ (RegularPosMeasure.dirac e) = μ := by
  have hfn : (fun ν ↦ PreTopologicalSemihypergroup.posConv ν (RegularPosMeasure.dirac e)) = id := by
    refine Continuous.ext_on RegularPosMeasure.dense_diracCombinations
      (RightTopologicalSemihypergroup.continuous_right_posConv (RegularPosMeasure.dirac e))
      continuous_id ?_
    rintro ν ⟨s, c, rfl⟩
    change ((posConvBilinear K).flip (RegularPosMeasure.dirac e))
      (∑ x ∈ s, c x • RegularPosMeasure.dirac x) = ∑ x ∈ s, c x • RegularPosMeasure.dirac x
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul]
    change c x • PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac x)
      (RegularPosMeasure.dirac e) = _
    rw [(he x).2]
  exact congrFun hfn μ

/-- Left convolution with `δₑ` is the identity on `M(K)` in a left topological semihypergroup. -/
theorem IsSemihypergroupIdentity.conv_left [LeftTopologicalSemihypergroup K] {e : K}
    (he : IsSemihypergroupIdentity e) (μ : VectorMeasure.regularSubmodule K ℂ) :
    PreTopologicalSemihypergroup.conv (VectorMeasure.regularSubmodule.dirac e) μ = μ := by
  have hlin : PreTopologicalSemihypergroup.conv (VectorMeasure.regularSubmodule.dirac e) =
      LinearMap.id :=
    ext_of_toComplexMeasure_linear fun ν ↦ by
      rw [← RegularPosMeasure.toComplexMeasure_dirac,
        ← PreTopologicalSemihypergroup.toComplexMeasure_posConv, he.posConv_left ν,
        LinearMap.id_apply]
  exact LinearMap.congr_fun hlin μ

/-- Right convolution with `δₑ` is the identity on `M(K)` in a right topological
semihypergroup. -/
theorem IsSemihypergroupIdentity.conv_right [RightTopologicalSemihypergroup K] {e : K}
    (he : IsSemihypergroupIdentity e) (μ : VectorMeasure.regularSubmodule K ℂ) :
    PreTopologicalSemihypergroup.conv μ (VectorMeasure.regularSubmodule.dirac e) = μ := by
  have hlin : (PreTopologicalSemihypergroup.conv (K := K)).flip
      (VectorMeasure.regularSubmodule.dirac e) = LinearMap.id :=
    ext_of_toComplexMeasure_linear fun ν ↦ by
      change PreTopologicalSemihypergroup.conv ν.toComplexMeasure
        (VectorMeasure.regularSubmodule.dirac e) = ν.toComplexMeasure
      rw [← RegularPosMeasure.toComplexMeasure_dirac,
        ← PreTopologicalSemihypergroup.toComplexMeasure_posConv, he.posConv_right ν]
  exact LinearMap.congr_fun hlin μ

variable (K) in
/-- A semihypergroup `K` is **pure** if whenever `K` has an identity element `e`, no two
non-identity elements `x, y ≠ e` satisfy `δₓ * δᵧ = δₑ`. In particular, a semihypergroup without an
identity is vacuously pure. -/
@[expose]
def IsPureSemihypergroup [PreTopologicalSemihypergroup K] : Prop :=
  ∀ e : K, IsSemihypergroupIdentity e → ∀ x y : K, x ≠ e → y ≠ e →
    PreTopologicalSemihypergroup.posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y) ≠
      RegularPosMeasure.dirac e

/-- Equivalent support characterization of a pure semihypergroup: whenever `e` is an identity and
`x, y ≠ e`, if `e ∈ supp(δₓ * δᵧ)` then `supp(δₓ * δᵧ)` is not a subsingleton. -/
theorem isPureSemihypergroup_iff_not_subsingleton [PreTopologicalSemihypergroup K] :
    IsPureSemihypergroup K ↔
      ∀ e : K, IsSemihypergroupIdentity e → ∀ x y : K, x ≠ e → y ≠ e →
        e ∈ (PreTopologicalSemihypergroup.posConv
            (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support →
        ¬ ((PreTopologicalSemihypergroup.posConv
            (RegularPosMeasure.dirac x)
            (RegularPosMeasure.dirac y)).toMeasure.support).Subsingleton := by
  constructor
  · intro hpure e he x y hx hy hemem hsub
    have hsing : (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support = {e} :=
      hsub.eq_singleton_of_mem hemem
    exact hpure e he x y hx hy
      ((RegularPosMeasure.eq_dirac_iff_support_eq_singleton _ e).mpr hsing)
  · intro hsupp e he x y hx hy heq
    have hsing : (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support = {e} :=
      (RegularPosMeasure.eq_dirac_iff_support_eq_singleton _ e).mp heq
    exact hsupp e he x y hx hy (by rw [hsing]; exact Set.mem_singleton e)
      (by rw [hsing]; exact Set.subsingleton_singleton)

end IdentityAndPurity

/-! ### Topological hypergroups -/

/-- A **topological hypergroup** (Jewett's convo): a topological semihypergroup equipped with an
identity element `one` and a continuous involutive anti-automorphism `inv` such that
`one ∈ supp(δₓ * δᵧ) ↔ x = inv y`. -/
class TopologicalHypergroup (K : Type*) [TopologicalSpace K] [T2Space K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    extends TopologicalSemihypergroup K where
  /-- The identity element of the hypergroup. -/
  one : K
  /-- `one` is a semihypergroup identity. -/
  one_isIdentity : IsSemihypergroupIdentity one
  /-- The involution on `K`. -/
  inv : K → K
  /-- The involution is its own inverse. -/
  inv_inv : ∀ x : K, inv (inv x) = x
  /-- Continuity of the involution. -/
  continuous_inv : Continuous inv
  /-- Anti-multiplicativity of the involution on convolution of positive measures. -/
  posConv_inv : ∀ μ ν : RegularPosMeasure K,
    (posConv μ ν).map ⟨inv, continuous_inv⟩ =
      posConv (ν.map ⟨inv, continuous_inv⟩) (μ.map ⟨inv, continuous_inv⟩)
  /-- Support characterization of the involution: `one ∈ supp(δₓ * δᵧ) ↔ x = inv y`. -/
  one_mem_supp_iff : ∀ x y : K,
    one ∈ (posConv (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.support ↔
      x = inv y

namespace TopologicalHypergroup

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [TopologicalHypergroup K]

variable (K) in
/-- The involution of a topological hypergroup as a homeomorphism `K ≃ₜ K`. -/
@[expose]
def invHomeomorph : K ≃ₜ K where
  toFun := TopologicalHypergroup.inv
  invFun := TopologicalHypergroup.inv
  left_inv := TopologicalHypergroup.inv_inv
  right_inv := TopologicalHypergroup.inv_inv
  continuous_toFun := TopologicalHypergroup.continuous_inv
  continuous_invFun := TopologicalHypergroup.continuous_inv

/-- The hypergroup identity is fixed by the hypergroup involution. -/
@[simp]
theorem inv_one : TopologicalHypergroup.inv (TopologicalHypergroup.one (K := K)) =
    TopologicalHypergroup.one := by
  have h1 : TopologicalHypergroup.one ∈
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac (TopologicalHypergroup.one (K := K)))
        (RegularPosMeasure.dirac (TopologicalHypergroup.one (K := K)))).toMeasure.support := by
    rw [(TopologicalHypergroup.one_isIdentity TopologicalHypergroup.one).1]
    have : IsProbabilityMeasure
        (RegularPosMeasure.dirac (TopologicalHypergroup.one (K := K))).toMeasure := by
      rw [RegularPosMeasure.toMeasure_dirac]
      infer_instance
    have hsing := (RegularPosMeasure.eq_dirac_iff_support_eq_singleton
      (RegularPosMeasure.dirac (TopologicalHypergroup.one (K := K)))
      TopologicalHypergroup.one).mp rfl
    rw [hsing]
    exact Set.mem_singleton _
  exact ((TopologicalHypergroup.one_mem_supp_iff _ _).mp h1).symm

end TopologicalHypergroup

/-! ### Semihypergroup homomorphisms -/

/-- A **semihypergroup homomorphism** between pre-topological semihypergroups `K` and `H`: a
continuous map `φ : K → H` satisfying `∫ (f ∘ φ) d(δₓ * δᵧ) = ∫ f d(δ_{φ x} * δ_{φ y})` for every
bounded Borel measurable function `f : H → ℂ` and all `x, y : K`. -/
structure SemihypergroupHom (K H : Type*)
    [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [PreTopologicalSemihypergroup K]
    [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [PreTopologicalSemihypergroup H] where
  /-- The underlying map `K → H`. -/
  toFun : K → H
  /-- Continuity of the underlying map. -/
  continuous_toFun : Continuous toFun
  /-- Compatibility with convolution of Dirac measures on bounded Borel measurable functions. -/
  map_dirac_conv : ∀ (x y : K) (f : H → ℂ), Measurable f → (∃ C, ∀ z, ‖f z‖ ≤ C) →
    ∫ z, f (toFun z) ∂(PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure =
      ∫ w, f w ∂(PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac (toFun x)) (RegularPosMeasure.dirac (toFun y))).toMeasure

namespace SemihypergroupHom

section Basic

variable {K H L : Type*}
  [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [PreTopologicalSemihypergroup K]
  [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [PreTopologicalSemihypergroup H]
  [TopologicalSpace L] [T2Space L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
  [PreTopologicalSemihypergroup L]

/-- View a `SemihypergroupHom` as a function `K → H`. -/
instance : FunLike (SemihypergroupHom K H) K H where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Every `SemihypergroupHom` is continuous. -/
@[expose]
instance : ContinuousMapClass (SemihypergroupHom K H) K H where
  map_continuous := continuous_toFun

@[ext]
theorem ext {φ ψ : SemihypergroupHom K H} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- View a semihypergroup homomorphism as a `ContinuousMap`. -/
@[expose]
def toContinuousMap (φ : SemihypergroupHom K H) : C(K, H) :=
  ⟨φ.toFun, φ.continuous_toFun⟩

@[simp]
theorem coe_toContinuousMap (φ : SemihypergroupHom K H) : ⇑φ.toContinuousMap = ⇑φ := rfl

/-- Pushforward characterization of a semihypergroup homomorphism:
`(δₓ * δᵧ).map φ = δ_{φ x} * δ_{φ y}` for all `x, y : K`. -/
theorem map_posConv_dirac (φ : SemihypergroupHom K H) (x y : K) :
    (PreTopologicalSemihypergroup.posConv
      (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).map φ.toContinuousMap =
      PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac (φ x)) (RegularPosMeasure.dirac (φ y)) := by
  ext s hs
  rw [RegularPosMeasure.toMeasure_map, coe_toContinuousMap,
    Measure.map_apply (map_continuous φ).measurable hs]
  let f : H → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
  have hf_meas : Measurable f := measurable_const.indicator hs
  have hf_bdd : ∃ C, ∀ z, ‖f z‖ ≤ C := ⟨1, fun z ↦ by
    by_cases hz : z ∈ s
    · simp [f, hz]
    · simp [f, hz]⟩
  have heq :
      ∫ z, f (φ z) ∂(PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure =
        ∫ w, f w ∂(PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac (φ x)) (RegularPosMeasure.dirac (φ y))).toMeasure :=
    φ.map_dirac_conv x y f hf_meas hf_bdd
  have hcomp : ∀ z, f (φ z) = (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℂ)) z := fun z ↦ by
    by_cases hz : φ z ∈ s
    · simp [f, hz]
    · simp [f, hz]
  simp_rw [hcomp] at heq
  rw [integral_indicator ((map_continuous φ).measurable hs),
    show f = s.indicator (fun _ ↦ (1 : ℂ)) from rfl, integral_indicator hs,
    setIntegral_const, setIntegral_const] at heq
  have hreal := congrArg Complex.re heq
  simp only [Complex.real_smul, Complex.ofReal_re, mul_one] at hreal
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Construct a `SemihypergroupHom` from a continuous map `φ : C(K, H)` satisfying the pushforward
identity `(δₓ * δᵧ).map φ = δ_{φ x} * δ_{φ y}` for all `x, y : K`. -/
@[expose]
def ofMapPosConvDirac (φ : C(K, H))
    (hmap : ∀ x y : K,
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).map φ =
        PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac (φ x)) (RegularPosMeasure.dirac (φ y))) :
    SemihypergroupHom K H where
  toFun := φ
  continuous_toFun := φ.continuous
  map_dirac_conv := fun x y f hf _ ↦ by
    rw [← hmap x y, RegularPosMeasure.toMeasure_map,
      integral_map φ.continuous.aemeasurable hf.aestronglyMeasurable]

/-- Equivalence between the integral condition in `SemihypergroupHom` and pushforward compatibility
`(δₓ * δᵧ).map φ = δ_{φ x} * δ_{φ y}`. -/
theorem map_dirac_conv_iff_map_eq (φ : C(K, H)) :
    (∀ (x y : K) (f : H → ℂ), Measurable f → (∃ C, ∀ z, ‖f z‖ ≤ C) →
      ∫ z, f (φ z) ∂(PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure =
        ∫ w, f w ∂(PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac (φ x)) (RegularPosMeasure.dirac (φ y))).toMeasure) ↔
    (∀ x y : K,
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).map φ =
        PreTopologicalSemihypergroup.posConv
          (RegularPosMeasure.dirac (φ x)) (RegularPosMeasure.dirac (φ y))) :=
  ⟨fun h ↦ (SemihypergroupHom.mk φ φ.continuous h).map_posConv_dirac,
    fun h ↦ (ofMapPosConvDirac φ h).map_dirac_conv⟩

variable (K) in
/-- The identity semihypergroup homomorphism. -/
@[expose]
def id : SemihypergroupHom K K :=
  ofMapPosConvDirac (ContinuousMap.id K) fun x y ↦ by simp

@[simp]
theorem id_apply (x : K) : SemihypergroupHom.id K x = x := rfl

/-- Composition of semihypergroup homomorphisms. -/
@[expose]
def comp (ψ : SemihypergroupHom H L) (φ : SemihypergroupHom K H) : SemihypergroupHom K L :=
  ofMapPosConvDirac (ψ.toContinuousMap.comp φ.toContinuousMap) fun x y ↦ by
    rw [RegularPosMeasure.map_comp, φ.map_posConv_dirac, ψ.map_posConv_dirac]
    rfl

@[simp]
theorem comp_apply (ψ : SemihypergroupHom H L) (φ : SemihypergroupHom K H) (x : K) :
    (ψ.comp φ) x = ψ (φ x) := rfl

/-- The induced positive-continuous `ℂ`-linear map `Γ_φ : M(K) →ₗ[ℂ] M(H)` on complex regular Borel
measures. -/
@[expose]
def toComplexLinearMap (φ : SemihypergroupHom K H) :
    VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule H ℂ :=
  mapComplexMeasure φ.toContinuousMap

@[simp]
theorem toComplexLinearMap_dirac (φ : SemihypergroupHom K H) (x : K) :
    φ.toComplexLinearMap (VectorMeasure.regularSubmodule.dirac x) =
      VectorMeasure.regularSubmodule.dirac (φ x) :=
  mapComplexMeasure_dirac φ.toContinuousMap x

/-- The complex linear map induced by a semihypergroup homomorphism is positive continuous. -/
theorem isPosContinuousLinear_toComplexLinearMap (φ : SemihypergroupHom K H) :
    IsPosContinuousLinear φ.toComplexLinearMap :=
  isPosContinuousLinear_mapComplexMeasure φ.toContinuousMap

end Basic

end SemihypergroupHom

/-! ### Sub-semihypergroups and closed sub-semihypergroup embeddings -/

section SubSemihypergroup

variable {K : Type*} [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [PreTopologicalSemihypergroup K]

/-- A subset `S ⊆ K` is a **sub-semihypergroup** of `K` if it is closed and closed under subset
convolution (`setConv S S ⊆ S`). -/
@[expose]
def IsSubSemihypergroup (S : Set K) : Prop :=
  IsClosed S ∧ setConv S S ⊆ S

theorem isSubSemihypergroup_iff {S : Set K} :
    IsSubSemihypergroup S ↔ IsClosed S ∧ setConv S S ⊆ S := Iff.rfl

/-- The whole space `Set.univ` is a sub-semihypergroup. -/
theorem isSubSemihypergroup_univ : IsSubSemihypergroup (Set.univ : Set K) :=
  ⟨isClosed_univ, Set.subset_univ _⟩

/-- The empty set `∅` is vacuously a sub-semihypergroup. -/
theorem isSubSemihypergroup_empty : IsSubSemihypergroup (∅ : Set K) :=
  ⟨isClosed_empty, by simp⟩

end SubSemihypergroup

/-- A **closed sub-semihypergroup embedding** of `K` into `F`: a semihypergroup homomorphism
`i : K → F` that is a topological closed embedding (equivalently an embedding onto a closed
sub-semihypergroup of `F`). -/
structure SemihypergroupSubembedding (K F : Type*)
    [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [PreTopologicalSemihypergroup K]
    [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    [PreTopologicalSemihypergroup F] extends SemihypergroupHom K F where
  /-- The underlying map is a topological embedding. -/
  isEmbedding : IsEmbedding toFun
  /-- The range is closed in `F`. -/
  isClosed_range : IsClosed (Set.range toFun)

namespace SemihypergroupSubembedding

variable {K F : Type*}
  [TopologicalSpace K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [PreTopologicalSemihypergroup K]
  [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
  [PreTopologicalSemihypergroup F]

/-- The underlying map of a `SemihypergroupSubembedding` is a closed embedding. -/
theorem isClosedEmbedding (i : SemihypergroupSubembedding K F) :
    IsClosedEmbedding i.toFun :=
  ⟨i.isEmbedding, i.isClosed_range⟩

/-- The range of a `SemihypergroupSubembedding` is a sub-semihypergroup of the codomain `F`. -/
theorem isSubSemihypergroup_range (i : SemihypergroupSubembedding K F) :
    IsSubSemihypergroup (Set.range i.toFun) := by
  refine ⟨i.isClosed_range, ?_⟩
  intro z hz
  obtain ⟨u, ⟨x, rfl⟩, v, ⟨y, rfl⟩, hzsupp⟩ := mem_setConv_iff.mp hz
  have hmap :
      (PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).map i.toContinuousMap =
      PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac (i.toFun x)) (RegularPosMeasure.dirac (i.toFun y)) :=
    i.toSemihypergroupHom.map_posConv_dirac x y
  rw [← hmap, RegularPosMeasure.toMeasure_map, SemihypergroupHom.coe_toContinuousMap] at hzsupp
  have hcoe : (⇑i.toSemihypergroupHom : K → F) = i.toFun := rfl
  rw [hcoe] at hzsupp
  have hae : Set.range i.toFun ∈ ae
      ((PreTopologicalSemihypergroup.posConv
        (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toMeasure.map i.toFun) := by
    rw [mem_ae_iff,
      Measure.map_apply i.continuous_toFun.measurable i.isClosed_range.isOpen_compl.measurableSet]
    simp
  exact Measure.support_subset_of_isClosed i.isClosed_range hae hzsupp

end SemihypergroupSubembedding

end PaperLib.MeasureTheory
