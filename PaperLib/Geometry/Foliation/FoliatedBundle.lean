/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import TauCeti.Geometry.Manifold.FiberBundle.Submersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Cylinder

/-!
# Foliated Fiber Bundles, Mather–Thurston Acyclicity, and Bott Vanishing

Under standard Lean axioms, infrastructure for foliated fiber bundles, cohomology-acyclic
classifying maps,
Pontryagin Bott vanishing, Mather–Thurston homotopy factorizations, and cobordisms of bundle
classifying maps:

1. **Transverse foliations on submersions and smooth fiber bundles**:
   `TauCeti.IsTransverseFoliation` for a differentiable map `π : E → B` and a rank-`k` foliation
   `F : TauCeti.Foliation IE n E k`, rank–codimension identities
   `finrank_ker_add_eq_of_isTransverseFoliation` and
   `IsTransverseFoliation.codim_eq_finrank_ker`, surjectivity of `mfderiv` when
   `k = Module.finrank ℝ EB`, the `TauCeti.ManifoldTotalSpace` projection specialization, the
   product trivial foliation `horizontalFoliation`, and `[Nontrivial]` positive and negative
   witnesses on `ℝ × ℝ`.
2. **Cohomology-acyclic maps**: `TauCeti.IsSingularCohomologyIso` over any commutative ring `K`,
   homotopy invariance, identity/composition/homotopy-equivalence closure, the induced `K`-algebra
   isomorphism `singularCohomologyRingEquivOfIsSingularCohomologyIso` on
   `TopCat.SingularCohomologyRing`, and `[Nontrivial]` positive/negative witnesses.
3. **Pontryagin Bott vanishing and fiber-integration deduction**:
   `TauCeti.SatisfiesPontryaginBottVanishing`, homogeneous monomial vanishing, even-codimension
   specialization, graded pullback stability, and `fiberIntegration_vanishing` via
   projection-formula pushforward (`π_shriek (e * π^* y) = (2 : ℚ) • y`), with witnesses.
4. **Mather–Thurston acyclicity and flat bordism lifting**:
   `TauCeti.HasMatherThurstonFactorization` and `ne_zero_of_hasMatherThurstonFactorization`
   (both ring-level and degreewise), together with `TauCeti.AreCobordantFiberBundles`, cylinder
   reflexivity, symmetry, postcomposition functoriality, cobordism-lift nonvanishing, and
   `[Nontrivial]` positive/negative witnesses.

## Main declarations

- `TauCeti.IsTransverseFoliation`, `TauCeti.finrank_ker_add_eq_of_isTransverseFoliation`,
  `TauCeti.IsTransverseFoliation.codim_eq_finrank_ker`,
  `TauCeti.IsTransverseFoliation.surjective_mfderiv`,
  `TauCeti.isTransverseFoliation_manifoldTotalSpace_iff`,
  `TauCeti.horizontalFoliation`, `TauCeti.isTransverseFoliation_horizontalFoliation`.
- `TauCeti.IsSingularCohomologyIso`, `TauCeti.isSingularCohomologyIso_id`,
  `TauCeti.isSingularCohomologyIso_comp`, `TauCeti.isSingularCohomologyIso_of_homotopyEquiv`,
  `TauCeti.bijective_singularCohomologyRingMap_of_isSingularCohomologyIso`,
  `TauCeti.singularCohomologyRingEquivOfIsSingularCohomologyIso`.
- `TauCeti.SatisfiesPontryaginBottVanishing`,
  `TauCeti.SatisfiesPontryaginBottVanishing.prod_eq_zero`,
  `TauCeti.SatisfiesPontryaginBottVanishing.even_codim_prod_eq_zero`,
  `TauCeti.SatisfiesPontryaginBottVanishing.pullback`,
  `TauCeti.SatisfiesPontryaginBottVanishing.fiberIntegration_vanishing`.
- `TauCeti.HasMatherThurstonFactorization`, `TauCeti.ne_zero_of_hasMatherThurstonFactorization`,
  `TauCeti.ne_zero_singularCohomologyMap_of_hasMatherThurstonFactorization`,
  `TauCeti.hasMatherThurstonFactorization_id_real`,
  `TauCeti.not_hasMatherThurstonFactorization_const_real_sphere`,
  `TauCeti.AreCobordantFiberBundles`, `TauCeti.AreCobordantFiberBundles.refl`,
  `TauCeti.AreCobordantFiberBundles.symm`, `TauCeti.AreCobordantFiberBundles.comp`,
  `TauCeti.ne_zero_of_hasMatherThurstonFactorization_of_cobordism`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set
open scoped Manifold ContDiff DirectSum

namespace TauCeti

/-! ### 1. Transverse foliations on submersions and smooth fiber bundles -/

section TransverseFoliation

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {HE : Type*} [TopologicalSpace HE] (IE : ModelWithCorners ℝ EE HE)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {n : ℕ∞ω} {k : ℕ}

/-- A `C^n` foliation `F` on `E` is **transverse** to a map `π : E → B` if `π` is everywhere
manifold-differentiable and at every point `x : E` the tangent space `F.distribution x` of the leaf
complements the vertical tangent space `(mfderiv IE IB π x).ker`. -/
def IsTransverseFoliation [IsManifold IE (n + 1) E]
    (π : E → B) (F : Foliation IE n E k) : Prop :=
  MDifferentiable IE IB π ∧ ∀ x : E, IsCompl (mfderiv IE IB π x).ker (F.distribution x)

/-- Definitional unfolding of `TauCeti.IsTransverseFoliation`. -/
theorem isTransverseFoliation_def [IsManifold IE (n + 1) E]
    (π : E → B) (F : Foliation IE n E k) :
    IsTransverseFoliation IE IB π F =
      (MDifferentiable IE IB π ∧
        ∀ x : E, IsCompl (mfderiv IE IB π x).ker (F.distribution x)) :=
  rfl

/-- Characterization of `TauCeti.IsTransverseFoliation`. -/
@[simp, grind =]
theorem isTransverseFoliation_iff [IsManifold IE (n + 1) E]
    (π : E → B) (F : Foliation IE n E k) :
    IsTransverseFoliation IE IB π F ↔
      MDifferentiable IE IB π ∧
        ∀ x : E, IsCompl (mfderiv IE IB π x).ker (F.distribution x) :=
  Iff.rfl

variable {IE IB}

/-- A map admitting a transverse foliation is manifold-differentiable. -/
theorem IsTransverseFoliation.mdifferentiable [IsManifold IE (n + 1) E]
    {π : E → B} {F : Foliation IE n E k} (h : IsTransverseFoliation IE IB π F) :
    MDifferentiable IE IB π :=
  h.1

/-- At every point `x`, a transverse foliation distribution complements `ker (mfderiv π x)`. -/
theorem IsTransverseFoliation.isCompl [IsManifold IE (n + 1) E]
    {π : E → B} {F : Foliation IE n E k} (h : IsTransverseFoliation IE IB π F) (x : E) :
    IsCompl (mfderiv IE IB π x).ker (F.distribution x) :=
  h.2 x

variable (IE IB)

/-- **Dimension splitting for a transverse foliation.** At every point `x : E`, the vertical rank
`finrank ℝ (mfderiv IE IB π x).ker` plus the foliation rank `k` equals `finrank ℝ (T_x E)`. -/
theorem finrank_ker_add_eq_of_isTransverseFoliation [FiniteDimensional ℝ EE]
    [IsManifold IE (n + 1) E]
    {π : E → B} {F : Foliation IE n E k} (h : IsTransverseFoliation IE IB π F) (x : E) :
    finrank ℝ (mfderiv IE IB π x).ker + k = finrank ℝ (TangentSpace IE x) := by
  have hsum := Submodule.finrank_add_eq_of_isCompl (h.isCompl x)
  rwa [F.finrank_distribution x] at hsum

variable {IE IB}

/-- When the rank of a transverse foliation equals `finrank ℝ EB` (the base dimension), the
codimension `finrank ℝ (T_x E) - finrank ℝ EB` of the foliation equals the vertical rank
`finrank ℝ (mfderiv IE IB π x).ker`. -/
theorem IsTransverseFoliation.codim_eq_finrank_ker [FiniteDimensional ℝ EE]
    [IsManifold IE (n + 1) E]
    {π : E → B} {F : Foliation IE n E k} (h : IsTransverseFoliation IE IB π F)
    (hk : k = finrank ℝ EB) (x : E) :
    finrank ℝ (TangentSpace IE x) - finrank ℝ EB = finrank ℝ (mfderiv IE IB π x).ker := by
  have hadd := finrank_ker_add_eq_of_isTransverseFoliation IE IB h x
  omega

/-- A transverse foliation whose rank equals `finrank ℝ EB` forces `mfderiv IE IB π x` to be
surjective at every point `x : E`. -/
theorem IsTransverseFoliation.surjective_mfderiv [FiniteDimensional ℝ EE]
    [FiniteDimensional ℝ EB] [IsManifold IE (n + 1) E]
    {π : E → B} {F : Foliation IE n E k} (h : IsTransverseFoliation IE IB π F)
    (hk : k = finrank ℝ EB) (x : E) :
    Function.Surjective (mfderiv IE IB π x) := by
  have hker := finrank_ker_add_eq_of_isTransverseFoliation IE IB h x
  have hrk := LinearMap.finrank_range_add_finrank_ker (mfderiv IE IB π x).toLinearMap
  have hrange : finrank ℝ (LinearMap.range (mfderiv IE IB π x).toLinearMap) = finrank ℝ EB := by
    change finrank ℝ (LinearMap.range (mfderiv IE IB π x).toLinearMap) +
      finrank ℝ (mfderiv IE IB π x).ker = finrank ℝ (TangentSpace IE x) at hrk
    omega
  change Function.Surjective (mfderiv IE IB π x).toLinearMap
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq hrange

end TransverseFoliation

section ManifoldTotalSpaceBridge

open Bundle

variable {B F : Type*} {E : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {n : ℕ∞ω} {k : ℕ}

/-- On the smooth total space `TauCeti.ManifoldTotalSpace F E` of a `C^(n+1)` fiber bundle, the
bundle projection is already differentiable, so a `C^n` foliation `𝒯` is transverse to the
projection if and only if `𝒯.distribution x` complements the vertical tangent space at every
point `x`. -/
theorem isTransverseFoliation_manifoldTotalSpace_iff
    [IsManifold IB (n + 1) B] [IsManifold IF (n + 1) F] [ContMDiffFiberBundle (n + 1) F E IB IF]
    (𝒯 : Foliation (IB.prod IF) n (ManifoldTotalSpace F E) k) :
    IsTransverseFoliation (IB.prod IF) IB
        (fun x : ManifoldTotalSpace F E ↦ ((ManifoldTotalSpace.homeomorph F E).symm x).proj) 𝒯 ↔
      ∀ x : ManifoldTotalSpace F E,
        IsCompl (mfderiv (IB.prod IF) IB
          (fun y : ManifoldTotalSpace F E ↦
            ((ManifoldTotalSpace.homeomorph F E).symm y).proj) x).ker
          (𝒯.distribution x) := by
  have hmd : MDifferentiable (IB.prod IF) IB
      (fun x : ManifoldTotalSpace F E ↦ ((ManifoldTotalSpace.homeomorph F E).symm x).proj) :=
    (ManifoldTotalSpace.contMDiff_proj (n + 1) F E IB IF).mdifferentiable (by simp)
  rw [isTransverseFoliation_iff, and_iff_right hmd]

end ManifoldTotalSpaceBridge

section ProductFoliation

private theorem finrank_range_inl (EB EM : Type*) [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] :
    finrank ℝ (LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)) =
      finrank ℝ EB := by
  have hinj : Function.Injective (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM) :=
    LinearMap.inl_injective
  exact (LinearEquiv.ofInjective (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)
    hinj).symm.finrank_eq

variable (EB EM : Type*) [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] {n : ℕ∞ω}

/-- The **horizontal product foliation** on `EB × EM` of rank `finrank ℝ EB`, whose leaf through
`(b, m)` is `EB × {m}` with tangent subspace `LinearMap.range (ContinuousLinearMap.inl ℝ EB EM)`. -/
def horizontalFoliation (hn : 1 ≤ n) :
    Foliation 𝓘(ℝ, EB × EM) n (EB × EM) (finrank ℝ EB) where
  one_le := hn
  distribution _ := LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)
  isContMDiffDistribution := by
    have hfin : FiniteDimensional ℝ
        (LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)) :=
      Module.Finite.equiv
        (LinearEquiv.ofInjective (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)
          LinearMap.inl_injective)
    rw [← finrank_range_inl EB EM]
    exact isContMDiffDistribution_const
      (LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM))
  isInvolutiveDistribution := by
    have hfin : FiniteDimensional ℝ
        (LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)) :=
      Module.Finite.equiv
        (LinearEquiv.ofInjective (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)
          LinearMap.inl_injective)
    exact isInvolutiveDistribution_const
      (LinearMap.range
        (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM)).isClosed_of_finiteDimensional

/-- At every point of `EB × EM`, the tangent space of `horizontalFoliation` is the horizontal
subspace `EB × {0}`. -/
@[simp, grind =]
theorem horizontalFoliation_distribution (hn : 1 ≤ n) (x : EB × EM) :
    (horizontalFoliation EB EM hn).distribution x =
      LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM) :=
  rfl

/-- The horizontal product foliation on `EB × EM` is unconditionally transverse to `Prod.fst`. -/
theorem isTransverseFoliation_horizontalFoliation (hn : 1 ≤ n) :
    IsTransverseFoliation 𝓘(ℝ, EB × EM) 𝓘(ℝ, EB) Prod.fst (horizontalFoliation EB EM hn) := by
  refine ⟨(differentiable_fst (𝕜 := ℝ) (E := EB) (F := EM)).mdifferentiable, fun x ↦ ?_⟩
  have hmf : mfderiv 𝓘(ℝ, EB × EM) 𝓘(ℝ, EB) Prod.fst x = ContinuousLinearMap.fst ℝ EB EM := by
    rw [mfderiv_eq_fderiv]
    exact hasFDerivAt_fst.fderiv
  have hmem (v : TangentSpace 𝓘(ℝ, EB × EM) x) :
      v ∈ (mfderiv 𝓘(ℝ, EB × EM) 𝓘(ℝ, EB) Prod.fst x).ker ↔ (v : EB × EM).1 = 0 := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hmf]
    rfl
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hker hdist
    have hb0 : (v : EB × EM).1 = 0 := (hmem v).mp hker
    obtain ⟨b', hb'⟩ := show (v : EB × EM) ∈
        LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM) from hdist
    have hb2 : (v : EB × EM).2 = 0 := (congrArg Prod.snd hb').symm
    exact Prod.ext hb0 hb2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let v0 : EB × EM := v
    have hsplit : v = ((0, v0.2) : EB × EM) + ((v0.1, 0) : EB × EM) := by
      change v0 = (0, v0.2) + (v0.1, 0)
      ext <;> simp
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact (hmem ((0, v0.2) : EB × EM)).mpr rfl
    · exact show ((v0.1, 0) : EB × EM) ∈
        LinearMap.range (ContinuousLinearMap.inl ℝ EB EM : EB →ₗ[ℝ] EB × EM) from ⟨v0.1, rfl⟩

/-- `[Nontrivial]` positive witness: the horizontal foliation on `ℝ × ℝ` is transverse to
`Prod.fst`. -/
theorem isTransverseFoliation_prod_real (hn : 1 ≤ n) :
    IsTransverseFoliation 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (horizontalFoliation ℝ ℝ hn) :=
  isTransverseFoliation_horizontalFoliation ℝ ℝ hn

/-- `[Nontrivial]` negative witness: the rank-`0` trivial foliation on `ℝ × ℝ` fails
transversality to `Prod.fst` (its sum with `ker (d(Prod.fst))` is not the whole tangent
space). -/
theorem not_isTransverseFoliation_bot_prod_real (hn : 1 ≤ n) :
    ¬ IsTransverseFoliation 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst
      (Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) hn) := by
  intro h
  have hc := h.isCompl (0 : ℝ × ℝ)
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (0 : ℝ × ℝ) =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hasFDerivAt_fst.fderiv
  have htop : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (0 : ℝ × ℝ)).ker ⊔
      (Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) hn).distribution (0 : ℝ × ℝ) = ⊤ :=
    hc.codisjoint.eq_top
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) := ((1 : ℝ), (0 : ℝ))
  have h10 : e1 ∈ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (0 : ℝ × ℝ)).ker ⊔
      (Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) hn).distribution (0 : ℝ × ℝ) := by
    rw [htop]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp h10 with ⟨y, hy, z, hz, hyz⟩
  have hz0 : (z : ℝ × ℝ) = 0 := by
    rwa [Foliation.ofSubmodule_distribution] at hz
  have hyz' : (y : ℝ × ℝ) + (z : ℝ × ℝ) = ((1 : ℝ), (0 : ℝ)) := hyz
  have hy' : (y : ℝ × ℝ) = ((1 : ℝ), (0 : ℝ)) := by simpa [hz0] using hyz'
  have hker : (y : ℝ × ℝ).1 = 0 := by
    have hy0 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (0 : ℝ × ℝ)) y = 0 := hy
    rw [hmf] at hy0
    exact hy0
  exact zero_ne_one (hker.symm.trans (congrArg Prod.fst hy'))

end ProductFoliation

/-! ### 2. Cohomology-acyclic maps -/

section CohomologyIso

universe u

/-- A continuous map `f : X ⟶ Y` is a **singular cohomology isomorphism** (cohomology-acyclic
map) over `K` if the induced map `f^* : Hⁿ(Y; K) → Hⁿ(X; K)` is bijective in every degree
`n : ℕ`. -/
def IsSingularCohomologyIso {X Y : TopCat.{u}} (f : X ⟶ Y) (K : Type u) [CommRing K] : Prop :=
  ∀ n : ℕ, Function.Bijective
    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f n)

/-- Definitional unfolding of `TauCeti.IsSingularCohomologyIso`. -/
theorem isSingularCohomologyIso_def {X Y : TopCat.{u}} (f : X ⟶ Y) (K : Type u) [CommRing K] :
    IsSingularCohomologyIso f K =
      (∀ n : ℕ, Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
          f n)) :=
  rfl

/-- Characterization of `TauCeti.IsSingularCohomologyIso`. -/
@[simp, grind =]
theorem isSingularCohomologyIso_iff {X Y : TopCat.{u}} (f : X ⟶ Y) (K : Type u) [CommRing K] :
    IsSingularCohomologyIso f K ↔
      ∀ n : ℕ, Function.Bijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
          f n) :=
  Iff.rfl

/-- Homotopic maps induce the same singular cohomology maps and hence preserve
`IsSingularCohomologyIso`. -/
theorem isSingularCohomologyIso_congr_of_homotopy {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (K : Type u) [CommRing K] :
    IsSingularCohomologyIso f K ↔ IsSingularCohomologyIso g K := by
  simp only [isSingularCohomologyIso_iff,
    TopCat.Homotopy.congr_singularCohomologyMap H (ModuleCat.of K K) K (ModuleCat.of K K)]

/-- The identity morphism induces an isomorphism on singular cohomology in every degree. -/
theorem isSingularCohomologyIso_id (X : TopCat.{u}) (K : Type u) [CommRing K] :
    IsSingularCohomologyIso (𝟙 X) K := fun n ↦ by
  rw [TopCat.singularCohomologyMap_id]
  exact Function.bijective_id

/-- Singular cohomology isomorphisms are closed under composition. -/
theorem isSingularCohomologyIso_comp {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {K : Type u} [CommRing K]
    (hf : IsSingularCohomologyIso f K) (hg : IsSingularCohomologyIso g K) :
    IsSingularCohomologyIso (f ≫ g) K := fun n ↦ by
  rw [TopCat.singularCohomologyMap_comp]
  change Function.Bijective
    (fun x ↦ (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) g n ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) f n) x)
  simp_rw [ConcreteCategory.comp_apply]
  exact (hf n).comp (hg n)

/-- Every homotopy equivalence induces a singular cohomology isomorphism in every degree. -/
theorem isSingularCohomologyIso_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (K : Type u) [CommRing K] :
    IsSingularCohomologyIso (TopCat.ofHom e.toFun) K := fun n ↦ by
  have := e.isIso_singularCohomologyMap (ModuleCat.of K K) K (ModuleCat.of K K) n
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- A singular cohomology isomorphism `f : X ⟶ Y` over `K` induces a bijective `K`-algebra
homomorphism `TopCat.singularCohomologyRingMap K f : H^*(Y; K) →ₐ[K] H^*(X; K)`. -/
theorem bijective_singularCohomologyRingMap_of_isSingularCohomologyIso
    {X Y : TopCat.{u}} {f : X ⟶ Y} {K : Type u} [CommRing K]
    (hf : IsSingularCohomologyIso f K) :
    Function.Bijective (TopCat.singularCohomologyRingMap K f) := by
  let e : ∀ n : ℕ,
      (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) ≃ₗ[K]
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) :=
    fun n ↦ LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        f n).hom
      (hf n)
  let invMap : X.SingularCohomologyRing K →ₗ[K] Y.SingularCohomologyRing K :=
    DirectSum.toModule K ℕ (Y.SingularCohomologyRing K)
      (fun n ↦ (DirectSum.lof K ℕ
        (fun m ↦ (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u))
        n).comp (e n).symm.toLinearMap)
  have hleft : invMap.comp (TopCat.singularCohomologyRingMap K f).toLinearMap =
      LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, DirectSum.lof_eq_of, TopCat.singularCohomologyRingMap_of,
      LinearMap.id_apply]
    change invMap (DirectSum.lof K ℕ _ n (e n a)) = DirectSum.of _ n a
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, DirectSum.lof_eq_of]
  have hright : (TopCat.singularCohomologyRingMap K f).toLinearMap.comp invMap =
      LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, DirectSum.toModule_lof,
      LinearMap.comp_apply, DirectSum.lof_eq_of, TopCat.singularCohomologyRingMap_of]
    exact congrArg (DirectSum.of _ n) ((e n).apply_symm_apply b)
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ⟨invMap b, ?_⟩⟩
  · have h1 : (invMap.comp (TopCat.singularCohomologyRingMap K f).toLinearMap) x =
        (invMap.comp (TopCat.singularCohomologyRingMap K f).toLinearMap) y :=
      congrArg invMap hxy
    rwa [hleft, LinearMap.id_apply, LinearMap.id_apply] at h1
  · change ((TopCat.singularCohomologyRingMap K f).toLinearMap.comp invMap) b = b
    rw [hright, LinearMap.id_apply]

/-- The `K`-algebra equivalence `Y.SingularCohomologyRing K ≃ₐ[K] X.SingularCohomologyRing K`
induced by a singular cohomology isomorphism `f : X ⟶ Y`. -/
def singularCohomologyRingEquivOfIsSingularCohomologyIso
    {X Y : TopCat.{u}} {f : X ⟶ Y} {K : Type u} [CommRing K]
    (hf : IsSingularCohomologyIso f K) :
    Y.SingularCohomologyRing K ≃ₐ[K] X.SingularCohomologyRing K :=
  AlgEquiv.ofBijective (TopCat.singularCohomologyRingMap K f)
    (bijective_singularCohomologyRingMap_of_isSingularCohomologyIso hf)

/-- Forward action of `singularCohomologyRingEquivOfIsSingularCohomologyIso`. -/
@[simp, grind =]
theorem singularCohomologyRingEquivOfIsSingularCohomologyIso_apply
    {X Y : TopCat.{u}} {f : X ⟶ Y} {K : Type u} [CommRing K]
    (hf : IsSingularCohomologyIso f K) (y : Y.SingularCohomologyRing K) :
    singularCohomologyRingEquivOfIsSingularCohomologyIso hf y =
      TopCat.singularCohomologyRingMap K f y :=
  rfl

/-- `[Nontrivial]` positive witness: the identity on `ℝ` is a rational singular cohomology
isomorphism. -/
theorem isSingularCohomologyIso_id_real :
    IsSingularCohomologyIso (𝟙 (TopCat.of ℝ)) ℚ :=
  isSingularCohomologyIso_id (TopCat.of ℝ) ℚ

/-- `[Nontrivial]` negative witness: any constant map `ℝ → S¹` fails to be a rational singular
cohomology isomorphism. -/
theorem not_isSingularCohomologyIso_const_real_sphere (p : TopCat.sphere.{0} 1) :
    ¬ IsSingularCohomologyIso
      (TopCat.ofHom (ContinuousMap.const (TopCat.of ℝ) p)) ℚ := by
  intro h
  have h1 := h 1
  have hsub : Subsingleton
      ((TopCat.of ℝ).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
        (TopCat.of ℝ) (n := 1) Nat.one_ne_zero)
  let gen := (singularCohomologyTopCatSphereEquiv.{0} ℚ (ModuleCat.of ℚ ℚ) 0).symm 1
  have heq : TopCat.singularCohomologyMap
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom (ContinuousMap.const (TopCat.of ℝ) p)) 1 gen =
      TopCat.singularCohomologyMap
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (ContinuousMap.const (TopCat.of ℝ) p)) 1 0 :=
    Subsingleton.elim _ _
  have hgen0 : gen = 0 := h1.1 heq
  have heval : singularCohomologyTopCatSphereEquiv ℚ (ModuleCat.of ℚ ℚ) 0 gen = 1 :=
    (singularCohomologyTopCatSphereEquiv ℚ (ModuleCat.of ℚ ℚ) 0).apply_symm_apply 1
  rw [hgen0, map_zero] at heval
  exact zero_ne_one heval

end CohomologyIso

/-! ### 3. Pontryagin Bott vanishing and fiber-integration deduction -/

section BottVanishing

/-- **Pontryagin Bott vanishing** in codimension `q`: a sequence `p : ℕ → H^*(E; ℚ)`
representing Pontryagin classes (normalized by `p 0 = 1`, where `p i` stands for `pᵢ ∈ H^{4i}`)
satisfies Bott vanishing in codimension `q` if every monomial `∏ i ∈ l, p i` of total cohomological
degree `4 * l.sum > 2 * q` vanishes. -/
def SatisfiesPontryaginBottVanishing {E : TopCat.{0}} (q : ℕ)
    (p : ℕ → E.SingularCohomologyRing ℚ) : Prop :=
  p 0 = 1 ∧ ∀ l : List ℕ, 2 * q < 4 * l.sum → (l.map p).prod = 0

/-- Definitional unfolding of `TauCeti.SatisfiesPontryaginBottVanishing`. -/
theorem satisfiesPontryaginBottVanishing_def {E : TopCat.{0}} (q : ℕ)
    (p : ℕ → E.SingularCohomologyRing ℚ) :
    SatisfiesPontryaginBottVanishing q p =
      (p 0 = 1 ∧ ∀ l : List ℕ, 2 * q < 4 * l.sum → (l.map p).prod = 0) :=
  rfl

/-- Characterization of `TauCeti.SatisfiesPontryaginBottVanishing`. -/
@[simp, grind =]
theorem satisfiesPontryaginBottVanishing_iff {E : TopCat.{0}} (q : ℕ)
    (p : ℕ → E.SingularCohomologyRing ℚ) :
    SatisfiesPontryaginBottVanishing q p ↔
      p 0 = 1 ∧ ∀ l : List ℕ, 2 * q < 4 * l.sum → (l.map p).prod = 0 :=
  Iff.rfl

/-- Degree-zero normalization of a sequence satisfying Pontryagin Bott vanishing. -/
theorem SatisfiesPontryaginBottVanishing.zero_eq_one {E : TopCat.{0}} {q : ℕ}
    {p : ℕ → E.SingularCohomologyRing ℚ} (h : SatisfiesPontryaginBottVanishing q p) :
    p 0 = 1 :=
  h.1

/-- Any Pontryagin monomial of total cohomological degree `4 * l.sum > 2 * q` vanishes. -/
theorem SatisfiesPontryaginBottVanishing.prod_eq_zero {E : TopCat.{0}} {q : ℕ}
    {p : ℕ → E.SingularCohomologyRing ℚ} (h : SatisfiesPontryaginBottVanishing q p)
    {l : List ℕ} (hl : 2 * q < 4 * l.sum) :
    (l.map p).prod = 0 :=
  h.2 l hl

/-- Even-codimension specialization (`q = 2 * n`): every Pontryagin monomial with `n < l.sum`
vanishes. -/
theorem SatisfiesPontryaginBottVanishing.even_codim_prod_eq_zero {E : TopCat.{0}} {n : ℕ}
    {p : ℕ → E.SingularCohomologyRing ℚ} (h : SatisfiesPontryaginBottVanishing (2 * n) p)
    {l : List ℕ} (hl : n < l.sum) :
    (l.map p).prod = 0 :=
  h.prod_eq_zero (by omega)

/-- Pontryagin Bott vanishing is preserved by pullback along any continuous map `f : E' ⟶ E`. -/
theorem SatisfiesPontryaginBottVanishing.pullback {E E' : TopCat.{0}} {q : ℕ}
    {p : ℕ → E.SingularCohomologyRing ℚ} (h : SatisfiesPontryaginBottVanishing q p)
    (f : E' ⟶ E) :
    SatisfiesPontryaginBottVanishing q (fun i ↦ TopCat.singularCohomologyRingMap ℚ f (p i)) := by
  refine ⟨?_, fun l hl ↦ ?_⟩
  · dsimp only
    rw [h.zero_eq_one, map_one]
  · change (l.map ((TopCat.singularCohomologyRingMap ℚ f) ∘ p)).prod = 0
    rw [← List.map_map, ← map_list_prod (TopCat.singularCohomologyRingMap ℚ f),
      h.prod_eq_zero hl, map_zero]

/-- **Fiber-integration deduction of base Bott vanishing (general nonzero Euler integral `c`).**
If `p_E` pulls back from `p_B` along `π : E ⟶ B`, `p_E` satisfies Pontryagin Bott vanishing in
codimension `2 * n`, and there is a `ℚ`-linear pushforward `π_shriek` satisfying the projection
formula `π_shriek (e * π^* y) = c • y` with `c ≠ 0`, then every Pontryagin monomial of `p_B` with
`4 * n < 4 * l.sum` vanishes on the base `B`. -/
theorem SatisfiesPontryaginBottVanishing.fiberIntegration_vanishing_of_ne_zero
    {E B : TopCat.{0}} {n : ℕ} {π : E ⟶ B} (e : E.SingularCohomologyRing ℚ)
    (π_shriek : E.SingularCohomologyRing ℚ →ₗ[ℚ] B.SingularCohomologyRing ℚ)
    {c : ℚ} (hc : c ≠ 0)
    (hpush : ∀ y : B.SingularCohomologyRing ℚ,
      π_shriek (e * TopCat.singularCohomologyRingMap ℚ π y) = c • y)
    {p_E : ℕ → E.SingularCohomologyRing ℚ} {p_B : ℕ → B.SingularCohomologyRing ℚ}
    (hp : ∀ i : ℕ, p_E i = TopCat.singularCohomologyRingMap ℚ π (p_B i))
    (hvan : SatisfiesPontryaginBottVanishing (2 * n) p_E)
    {l : List ℕ} (hl : 4 * n < 4 * l.sum) :
    (l.map p_B).prod = 0 := by
  have hE : (l.map p_E).prod = 0 := hvan.prod_eq_zero (by omega)
  have hmap : l.map p_E = (l.map p_B).map (TopCat.singularCohomologyRingMap ℚ π) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ hp i
  rw [hmap, ← map_list_prod (TopCat.singularCohomologyRingMap ℚ π)] at hE
  have hmul : π_shriek (e * TopCat.singularCohomologyRingMap ℚ π (l.map p_B).prod) = 0 := by
    rw [hE, mul_zero, map_zero]
  rw [hpush] at hmul
  calc (l.map p_B).prod = (1 : ℚ) • (l.map p_B).prod := (one_smul ℚ _).symm
    _ = (c⁻¹ * c) • (l.map p_B).prod := by rw [inv_mul_cancel₀ hc]
    _ = c⁻¹ • (c • (l.map p_B).prod) := (smul_smul c⁻¹ c _).symm
    _ = c⁻¹ • 0 := by rw [hmul]
    _ = 0 := smul_zero c⁻¹

/-- **Fiber-integration deduction of base Bott vanishing (Euler characteristic `2` case).** If `p_E`
pulls back from `p_B` along `π : E ⟶ B`, `p_E` satisfies Pontryagin Bott vanishing in codimension
`2 * n`, and `π_shriek (e * π^* y) = (2 : ℚ) • y` (as for an oriented `S^{2n}`-bundle with Euler
class `e`), then `(l.map p_B).prod = 0` whenever `4 * l.sum > 4 * n`. -/
theorem SatisfiesPontryaginBottVanishing.fiberIntegration_vanishing
    {E B : TopCat.{0}} {n : ℕ} {π : E ⟶ B} (e : E.SingularCohomologyRing ℚ)
    (π_shriek : E.SingularCohomologyRing ℚ →ₗ[ℚ] B.SingularCohomologyRing ℚ)
    (hpush : ∀ y : B.SingularCohomologyRing ℚ,
      π_shriek (e * TopCat.singularCohomologyRingMap ℚ π y) = (2 : ℚ) • y)
    {p_E : ℕ → E.SingularCohomologyRing ℚ} {p_B : ℕ → B.SingularCohomologyRing ℚ}
    (hp : ∀ i : ℕ, p_E i = TopCat.singularCohomologyRingMap ℚ π (p_B i))
    (hvan : SatisfiesPontryaginBottVanishing (2 * n) p_E)
    {l : List ℕ} (hl : 4 * l.sum > 4 * n) :
    (l.map p_B).prod = 0 :=
  hvan.fiberIntegration_vanishing_of_ne_zero e π_shriek two_ne_zero hpush hp hl

/-- For any topological space `E`, the sequence `1, 0, 0, ...` satisfies Pontryagin Bott vanishing
in codimension `0`. -/
theorem satisfiesPontryaginBottVanishing_zero (E : TopCat.{0}) :
    SatisfiesPontryaginBottVanishing (E := E) 0 (fun i ↦ if i = 0 then 1 else 0) := by
  refine ⟨rfl, fun l hl ↦ ?_⟩
  have hne : ∃ i ∈ l, i ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : l.sum = 0 := List.sum_eq_zero h
    omega
  obtain ⟨i, hi, hi0⟩ := hne
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, by simp [hi0]⟩)

/-- For any nonempty topological space `E`, the constant sequence `fun _ ↦ 1` fails Pontryagin Bott
vanishing in codimension `0`. -/
theorem not_satisfiesPontryaginBottVanishing_const_one (E : TopCat.{0}) [Nonempty E] :
    ¬ SatisfiesPontryaginBottVanishing (E := E) 0 (fun _ ↦ 1) := by
  intro h
  have h0 := h.prod_eq_zero (l := [1]) (by simp)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h0
  have : Nontrivial (E.SingularCohomologyRing ℚ) :=
    TopCat.nontrivial_singularCohomologyRing_of_nonempty ℚ E
  exact one_ne_zero h0

/-- Positive witness on `TopCat.of PUnit` (whose cohomology ring is nontrivial): the sequence
`1, 0, 0, ...` satisfies `SatisfiesPontryaginBottVanishing 0`. -/
theorem satisfiesPontryaginBottVanishing_zero_punit :
    SatisfiesPontryaginBottVanishing (E := TopCat.of PUnit.{1}) 0
      (fun i ↦ if i = 0 then 1 else 0) :=
  satisfiesPontryaginBottVanishing_zero (TopCat.of PUnit.{1})

/-- Negative witness on `TopCat.of PUnit` (whose cohomology ring is nontrivial): the constant
sequence `fun _ ↦ 1` fails `SatisfiesPontryaginBottVanishing 0`. -/
theorem not_satisfiesPontryaginBottVanishing_const_one_punit :
    ¬ SatisfiesPontryaginBottVanishing (E := TopCat.of PUnit.{1}) 0 (fun _ ↦ 1) :=
  not_satisfiesPontryaginBottVanishing_const_one (TopCat.of PUnit.{1})

/-- `[Nontrivial]` positive witness on `TopCat.of ℝ`: the sequence `1, 0, 0, ...` satisfies
`SatisfiesPontryaginBottVanishing 0`. -/
theorem satisfiesPontryaginBottVanishing_zero_real :
    SatisfiesPontryaginBottVanishing (E := TopCat.of ℝ) 0 (fun i ↦ if i = 0 then 1 else 0) :=
  satisfiesPontryaginBottVanishing_zero (TopCat.of ℝ)

/-- `[Nontrivial]` negative witness on `TopCat.of ℝ`: the constant sequence `fun _ ↦ 1` fails
`SatisfiesPontryaginBottVanishing 0`. -/
theorem not_satisfiesPontryaginBottVanishing_const_one_real :
    ¬ SatisfiesPontryaginBottVanishing (E := TopCat.of ℝ) 0 (fun _ ↦ 1) :=
  not_satisfiesPontryaginBottVanishing_const_one (TopCat.of ℝ)

end BottVanishing

/-! ### 4. Mather–Thurston acyclicity and cobordant fiber bundles -/

section MatherThurston

universe u

/-- A **Mather–Thurston homotopy factorization** of `η : BD_disc ⟶ BD` through
`β : BD_disc ⟶ Bun_hD` and `p : Bun_hD ⟶ BD` over `K` asserts that `β` is a singular cohomology
isomorphism over `K` and `β ≫ p` is homotopic to `η`. -/
def HasMatherThurstonFactorization {BD_disc Bun_hD BD : TopCat.{u}}
    (η : BD_disc ⟶ BD) (β : BD_disc ⟶ Bun_hD) (p : Bun_hD ⟶ BD)
    (K : Type u) [CommRing K] : Prop :=
  IsSingularCohomologyIso β K ∧ Nonempty (TopCat.Homotopy (β ≫ p) η)

/-- Definitional unfolding of `TauCeti.HasMatherThurstonFactorization`. -/
theorem hasMatherThurstonFactorization_def {BD_disc Bun_hD BD : TopCat.{u}}
    (η : BD_disc ⟶ BD) (β : BD_disc ⟶ Bun_hD) (p : Bun_hD ⟶ BD)
    (K : Type u) [CommRing K] :
    HasMatherThurstonFactorization η β p K =
      (IsSingularCohomologyIso β K ∧ Nonempty (TopCat.Homotopy (β ≫ p) η)) :=
  rfl

/-- Characterization of `TauCeti.HasMatherThurstonFactorization`. -/
@[simp, grind =]
theorem hasMatherThurstonFactorization_iff {BD_disc Bun_hD BD : TopCat.{u}}
    (η : BD_disc ⟶ BD) (β : BD_disc ⟶ Bun_hD) (p : Bun_hD ⟶ BD)
    (K : Type u) [CommRing K] :
    HasMatherThurstonFactorization η β p K ↔
      IsSingularCohomologyIso β K ∧ Nonempty (TopCat.Homotopy (β ≫ p) η) :=
  Iff.rfl

/-- The comparison map `β` in a Mather–Thurston factorization induces singular cohomology
isomorphisms over `K`. -/
theorem HasMatherThurstonFactorization.isSingularCohomologyIso {BD_disc Bun_hD BD : TopCat.{u}}
    {η : BD_disc ⟶ BD} {β : BD_disc ⟶ Bun_hD} {p : Bun_hD ⟶ BD} {K : Type u} [CommRing K]
    (h : HasMatherThurstonFactorization η β p K) :
    IsSingularCohomologyIso β K :=
  h.1

/-- The homotopy `β ≫ p ≃ η` in a Mather–Thurston factorization. -/
theorem HasMatherThurstonFactorization.exists_homotopy {BD_disc Bun_hD BD : TopCat.{u}}
    {η : BD_disc ⟶ BD} {β : BD_disc ⟶ Bun_hD} {p : Bun_hD ⟶ BD} {K : Type u} [CommRing K]
    (h : HasMatherThurstonFactorization η β p K) :
    Nonempty (TopCat.Homotopy (β ≫ p) η) :=
  h.2

/-- **Mather–Thurston nonvanishing on `SingularCohomologyRing`.** If `η : BD_disc ⟶ BD` admits a
Mather–Thurston factorization `β ≫ p ≃ η` over `K` and a classifying map `α : BG ⟶ BD` lifts up
to homotopy through `p : Bun_hD ⟶ BD`, then every cohomology class `c` with `α^* c ≠ 0` also
satisfies `η^* c ≠ 0`. -/
theorem ne_zero_of_hasMatherThurstonFactorization {BD_disc Bun_hD BD BG : TopCat.{u}}
    {η : BD_disc ⟶ BD} {β : BD_disc ⟶ Bun_hD} {p : Bun_hD ⟶ BD}
    {K : Type u} [CommRing K]
    (hMT : HasMatherThurstonFactorization η β p K)
    {α : BG ⟶ BD} {s : BG ⟶ Bun_hD} (hs : TopCat.Homotopy (s ≫ p) α)
    {c : BD.SingularCohomologyRing K}
    (hc : TopCat.singularCohomologyRingMap K α c ≠ 0) :
    TopCat.singularCohomologyRingMap K η c ≠ 0 := by
  intro hzero
  obtain ⟨H⟩ := hMT.exists_homotopy
  have hβ : TopCat.singularCohomologyRingMap K β (TopCat.singularCohomologyRingMap K p c) = 0 := by
    rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp,
      TopCat.singularCohomologyRingMap_eq_of_homotopy K H]
    exact hzero
  have hp : TopCat.singularCohomologyRingMap K p c = 0 :=
    (bijective_singularCohomologyRingMap_of_isSingularCohomologyIso
      hMT.isSingularCohomologyIso).1 (hβ.trans (map_zero _).symm)
  apply hc
  rw [← TopCat.singularCohomologyRingMap_eq_of_homotopy K hs,
    TopCat.singularCohomologyRingMap_comp, AlgHom.comp_apply, hp, map_zero]

/-- **Degreewise Mather–Thurston nonvanishing on `TopCat.singularCohomologyMap`.** Under the same
factorization and homotopy-lifting hypotheses, every degree-`m` class `c` with `α^* c ≠ 0`
satisfies `η^* c ≠ 0`. -/
theorem ne_zero_singularCohomologyMap_of_hasMatherThurstonFactorization
    {BD_disc Bun_hD BD BG : TopCat.{u}}
    {η : BD_disc ⟶ BD} {β : BD_disc ⟶ Bun_hD} {p : Bun_hD ⟶ BD}
    {K : Type u} [CommRing K]
    (hMT : HasMatherThurstonFactorization η β p K)
    {α : BG ⟶ BD} {s : BG ⟶ Bun_hD} (hs : TopCat.Homotopy (s ≫ p) α)
    {m : ℕ}
    {c : BD.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m}
    (hc : TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      α m c ≠ 0) :
    TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      η m c ≠ 0 := by
  intro hzero
  obtain ⟨H⟩ := hMT.exists_homotopy
  have hβ : TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      β m (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        p m c) = 0 := by
    have hcomp := congrArg (fun φ ↦ φ c)
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        β p m)
    have hhtpy := congrArg (fun φ ↦ φ c)
      (TopCat.Homotopy.congr_singularCohomologyMap H (ModuleCat.of K K) K (ModuleCat.of K K) m)
    rw [ConcreteCategory.comp_apply] at hcomp
    exact hcomp.symm.trans (hhtpy.trans hzero)
  have hp : TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      p m c = 0 :=
    (hMT.isSingularCohomologyIso m).1 (hβ.trans (map_zero _).symm)
  apply hc
  have hcomp := congrArg (fun φ ↦ φ c)
    (TopCat.singularCohomologyMap_comp (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      s p m)
  have hhtpy := congrArg (fun φ ↦ φ c)
    (TopCat.Homotopy.congr_singularCohomologyMap hs (ModuleCat.of K K) K (ModuleCat.of K K) m)
  rw [ConcreteCategory.comp_apply] at hcomp
  rw [← hhtpy, hcomp, hp, map_zero]

/-- `[Nontrivial]` witness for `HasMatherThurstonFactorization` on `TopCat.of ℝ`. -/
theorem hasMatherThurstonFactorization_id_real :
    HasMatherThurstonFactorization (𝟙 (TopCat.of ℝ)) (𝟙 (TopCat.of ℝ)) (𝟙 (TopCat.of ℝ)) ℚ :=
  ⟨isSingularCohomologyIso_id_real, ⟨TopCat.Homotopy.refl _⟩⟩

/-- `[Nontrivial]` negative witness: the triple `(const, const, 𝟙 (TopCat.sphere 1))` fails
`HasMatherThurstonFactorization` over `ℚ`. -/
theorem not_hasMatherThurstonFactorization_const_real_sphere (pt : TopCat.sphere.{0} 1) :
    ¬ HasMatherThurstonFactorization
      (TopCat.ofHom (ContinuousMap.const (TopCat.of ℝ) pt))
      (TopCat.ofHom (ContinuousMap.const (TopCat.of ℝ) pt))
      (𝟙 (TopCat.sphere.{0} 1)) ℚ :=
  fun h ↦ not_isSingularCohomologyIso_const_real_sphere pt h.isSingularCohomologyIso

end MatherThurston

section CobordantBundles

universe w u

/-- Two continuous classifying maps `f₀ : C(M₀, BD)` and `f₁ : C(M₁, BD)` on `C^n` manifolds
modelled on `I` are **cobordant** (`AreCobordantFiberBundles I n f₀ f₁`) if there exist a model
with corners `J`, a compact `C^n` manifold `W` modelled on `J`, and smooth embeddings
`ι₀ : SmoothEmbedding I J n M₀ W` and `ι₁ : SmoothEmbedding I J n M₁ W` with disjoint images whose
union is `J.boundary W`, together with a continuous map `Φ : C(W, BD)` restricting to `f₀` and `f₁`
on the two boundary ends. -/
def AreCobordantFiberBundles
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [TopologicalSpace M₁] [ChartedSpace H M₁]
    {BD : Type*} [TopologicalSpace BD]
    (f₀ : C(M₀, BD)) (f₁ : C(M₁, BD)) : Prop :=
  ∃ (F : Type w) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (G : Type w) (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G)
    (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace G W)
    (_ : IsManifold J n W)
    (ι₀ : SmoothEmbedding I J n M₀ W) (ι₁ : SmoothEmbedding I J n M₁ W)
    (Φ : C(W, BD)),
    CompactSpace W ∧ Disjoint (range ι₀) (range ι₁) ∧
      range ι₀ ∪ range ι₁ = J.boundary W ∧
      Φ.comp ι₀.toContinuousMap = f₀ ∧ Φ.comp ι₁.toContinuousMap = f₁

/-- Definitional unfolding of `TauCeti.AreCobordantFiberBundles`. -/
theorem areCobordantFiberBundles_def
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [TopologicalSpace M₁] [ChartedSpace H M₁]
    {BD : Type*} [TopologicalSpace BD]
    (f₀ : C(M₀, BD)) (f₁ : C(M₁, BD)) :
    AreCobordantFiberBundles I n f₀ f₁ =
      (∃ (F : Type w) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
        (G : Type w) (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G)
        (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace G W)
        (_ : IsManifold J n W)
        (ι₀ : SmoothEmbedding I J n M₀ W) (ι₁ : SmoothEmbedding I J n M₁ W)
        (Φ : C(W, BD)),
        CompactSpace W ∧ Disjoint (range ι₀) (range ι₁) ∧
          range ι₀ ∪ range ι₁ = J.boundary W ∧
          Φ.comp ι₀.toContinuousMap = f₀ ∧ Φ.comp ι₁.toContinuousMap = f₁) :=
  rfl

/-- Characterization of `TauCeti.AreCobordantFiberBundles`. -/
@[simp, grind =]
theorem areCobordantFiberBundles_iff
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [TopologicalSpace M₁] [ChartedSpace H M₁]
    {BD : Type*} [TopologicalSpace BD]
    (f₀ : C(M₀, BD)) (f₁ : C(M₁, BD)) :
    AreCobordantFiberBundles I n f₀ f₁ ↔
      ∃ (F : Type w) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
        (G : Type w) (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G)
        (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace G W)
        (_ : IsManifold J n W)
        (ι₀ : SmoothEmbedding I J n M₀ W) (ι₁ : SmoothEmbedding I J n M₁ W)
        (Φ : C(W, BD)),
        CompactSpace W ∧ Disjoint (range ι₀) (range ι₁) ∧
          range ι₀ ∪ range ι₁ = J.boundary W ∧
          Φ.comp ι₀.toContinuousMap = f₀ ∧ Φ.comp ι₁.toContinuousMap = f₁ :=
  Iff.rfl

/-- Reflexivity of cobordism on compact boundaryless `C^n` manifolds via the cylinder
`M × [0, 1]`. -/
theorem AreCobordantFiberBundles.refl
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    [I.Boundaryless] [CompactSpace M]
    {BD : Type*} [TopologicalSpace BD] (f : C(M, BD)) :
    AreCobordantFiberBundles I n f f := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨E × EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance,
    ModelProd H (EuclideanHalfSpace 1), inferInstance, I.prod (𝓡∂ 1), M × Icc (0 : ℝ) 1,
    inferInstance, inferInstance, inferInstance,
    SmoothEmbedding.cylinderBot I n 0 1 M, SmoothEmbedding.cylinderTop I n 0 1 M,
    f.comp ContinuousMap.fst, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro _ ⟨⟨y, rfl⟩, ⟨y', h⟩⟩
    have := congrArg (fun p : M × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) h
    simp only [SmoothEmbedding.cylinderBot_apply, SmoothEmbedding.cylinderTop_apply] at this
    simp at this
  · rw [boundary_product]
    ext ⟨y, t⟩
    simp [Set.prod, eq_comm]
  · ext y
    simp
  · ext y
    simp

/-- Symmetry of cobordism of bundle classifying maps. -/
theorem AreCobordantFiberBundles.symm
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [TopologicalSpace M₁] [ChartedSpace H M₁]
    {BD : Type*} [TopologicalSpace BD] {f₀ : C(M₀, BD)} {f₁ : C(M₁, BD)}
    (h : AreCobordantFiberBundles I n f₀ f₁) :
    AreCobordantFiberBundles I n f₁ f₀ := by
  obtain ⟨F, _, _, G, _, J, W, _, _, _, ι₀, ι₁, Φ, hc, hdisj, hunion, h0, h1⟩ := h
  exact ⟨F, inferInstance, inferInstance, G, inferInstance, J, W, inferInstance, inferInstance,
    inferInstance, ι₁, ι₀, Φ, hc, hdisj.symm, (union_comm _ _).trans hunion, h1, h0⟩

/-- Postcomposition along a continuous map `g : C(BD, BD')` preserves cobordism of classifying
maps. -/
theorem AreCobordantFiberBundles.comp
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M₀ M₁ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [TopologicalSpace M₁] [ChartedSpace H M₁]
    {BD BD' : Type*} [TopologicalSpace BD] [TopologicalSpace BD']
    {f₀ : C(M₀, BD)} {f₁ : C(M₁, BD)}
    (h : AreCobordantFiberBundles I n f₀ f₁) (g : C(BD, BD')) :
    AreCobordantFiberBundles I n (g.comp f₀) (g.comp f₁) := by
  obtain ⟨F, _, _, G, _, J, W, _, _, _, ι₀, ι₁, Φ, hc, hdisj, hunion, h0, h1⟩ := h
  exact ⟨F, inferInstance, inferInstance, G, inferInstance, J, W, inferInstance, inferInstance,
    inferInstance, ι₀, ι₁, g.comp Φ, hc, hdisj, hunion,
    by rw [ContinuousMap.comp_assoc, h0], by rw [ContinuousMap.comp_assoc, h1]⟩

/-- **Flat bordism lifting with Mather–Thurston acyclicity.** Suppose `η : BD_disc ⟶ BD` has a
Mather–Thurston factorization through `p : Bun_hD ⟶ BD` over `K`, and a cobordism map
`Φ : C(W, BD)` restricting to `f₀` along `ι₀ : SmoothEmbedding I J n M₀ W` lifts up to homotopy to
`Bun_hD`. Then any class `c : BD.SingularCohomologyRing K` nonvanishing under `f₀^*` also satisfies
`η^* c ≠ 0`. -/
theorem ne_zero_of_hasMatherThurstonFactorization_of_cobordism
    {BD_disc Bun_hD BD : TopCat.{u}}
    {η : BD_disc ⟶ BD} {β : BD_disc ⟶ Bun_hD} {p : Bun_hD ⟶ BD}
    {K : Type u} [CommRing K]
    (hMT : HasMatherThurstonFactorization η β p K)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {n : ℕ∞ω}
    {M₀ : Type u} [TopologicalSpace M₀] [ChartedSpace H M₀]
    {W : Type u} [TopologicalSpace W] [ChartedSpace G W]
    {ι₀ : SmoothEmbedding I J n M₀ W}
    {f₀ : C(M₀, BD)} {Φ : C(W, BD)} (h0 : Φ.comp ι₀.toContinuousMap = f₀)
    {sW : TopCat.of W ⟶ Bun_hD} (hsW : TopCat.Homotopy (sW ≫ p) (TopCat.ofHom Φ))
    {c : BD.SingularCohomologyRing K}
    (hc : TopCat.singularCohomologyRingMap K (TopCat.ofHom f₀) c ≠ 0) :
    TopCat.singularCohomologyRingMap K η c ≠ 0 := by
  let j₀ : TopCat.of M₀ ⟶ TopCat.of W := TopCat.ofHom ι₀.toContinuousMap
  have hcomp : j₀ ≫ TopCat.ofHom Φ = TopCat.ofHom f₀ := by
    ext x
    exact congrArg (fun g : C(M₀, BD) ↦ g x) h0
  have hs0 : TopCat.Homotopy ((j₀ ≫ sW) ≫ p) (TopCat.ofHom f₀) := by
    rw [Category.assoc]
    have hs' := hsW.comp (TopCat.Homotopy.refl j₀)
    simpa only [hcomp] using hs'
  exact ne_zero_of_hasMatherThurstonFactorization hMT hs0 hc

/-- `[Nontrivial]` positive witness: the identity map on `Circle` is cobordant to itself. -/
theorem areCobordantFiberBundles_id_circle :
    AreCobordantFiberBundles (𝓡 1) ∞ (ContinuousMap.id Circle) (ContinuousMap.id Circle) :=
  AreCobordantFiberBundles.refl (𝓡 1) ∞ (ContinuousMap.id Circle)

/-- `[Nontrivial]` negative witness: `ContinuousMap.id ℝ` and `ContinuousMap.const ℝ 0` are not
cobordant over `ℝ`, because any compact cobordism `W` forces the image of `id : ℝ → ℝ` to be
bounded. -/
theorem not_areCobordantFiberBundles_id_const_real :
    ¬ AreCobordantFiberBundles 𝓘(ℝ, ℝ) 1 (ContinuousMap.id ℝ) (ContinuousMap.const ℝ (0 : ℝ)) := by
  intro h
  obtain ⟨_, _, _, _, _, _, W, _, _, _, ι₀, _, Φ, hcomp, _, _, h0, _⟩ := h
  have hcompact : IsCompact (Φ '' Set.univ) :=
    isCompact_univ.image Φ.continuous
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  have hmem : M + 1 ∈ Φ '' Set.univ := by
    refine ⟨ι₀ (M + 1), Set.mem_univ _, ?_⟩
    exact congrArg (fun g : C(ℝ, ℝ) ↦ g (M + 1)) h0
  have hle : M + 1 ≤ M := hM hmem
  linarith

end CobordantBundles

end TauCeti
