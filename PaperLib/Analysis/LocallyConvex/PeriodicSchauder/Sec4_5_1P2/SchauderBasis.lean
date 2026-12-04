/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde

/-!
# Schauder Bases, Unconditional and Absolute Bases, and Strong-Dual Basis Transfer

Locally convex Schauder basis theory for monogenic periodic spaces on modulated groups:

1. **Unconditional and absolute Schauder bases in locally convex spaces**:
   - `PeriodicSchauder.Monogenic.IsBiorthogonal`: biorthogonal family `(e_i, a_i)`
     (`a i (e i) = 1` and `a i (e j) = 0` for `i ≠ j`).
   - `PeriodicSchauder.Monogenic.IsTopologicallyFree`: minimal family in a TVS, deduced from
     biorthogonality (`isTopologicallyFree_of_biorthogonal`, Jarchow, Part II, Ch. 14, §14.1,
     Prop. 1).
   - `PeriodicSchauder.Monogenic.IsUnconditionalBasis`: biorthogonal family `(e_i, a_i)` with
     unconditional expansion `HasSum (fun i ↦ a i x • e i) x`.
   - `PeriodicSchauder.Monogenic.IsAbsoluteBasis`: unconditional Schauder basis whose seminorm
     series `∑' i, ‖a i x‖ * p (e i)` is dominated by a continuous seminorm on `E`.
2. **Transfer across topological linear equivalences, quotients, and duals**:
   - `PeriodicSchauder.Monogenic.IsUnconditionalBasis.map_equiv`,
     `PeriodicSchauder.Monogenic.IsAbsoluteBasis.map_equiv`,
     `PeriodicSchauder.Monogenic.IsUnconditionalBasis.reindex`,
     `PeriodicSchauder.Monogenic.IsAbsoluteBasis.reindex`.
   - `PeriodicSchauder.Monogenic.quotientKerLiftCLM`,
     `PeriodicSchauder.Monogenic.quotientRangeEquivOfIsOpenMap`,
     `PeriodicSchauder.Monogenic.range_mkQ_precomp_eq_polarSubmodule`.
   - `PeriodicSchauder.Monogenic.strongDualEquivOfEquiv`,
     `PeriodicSchauder.Monogenic.evalStrongDualCLM`,
     `PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_of_uniform`.
3. **Rapidly decreasing sequences $s(\mathbb{Z}) = \lambda_1((1+|m|)^k, \mathbb{Z})$**:
   - `PeriodicSchauder.Monogenic.RapidSeqInt`,
     `PeriodicSchauder.Monogenic.isAbsoluteBasis_rapidSeqInt`,
     `PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_rapidSeqInt`.

## Main declarations

- `PeriodicSchauder.Monogenic.IsBiorthogonal`,
  `PeriodicSchauder.Monogenic.IsTopologicallyFree`,
  `PeriodicSchauder.Monogenic.isTopologicallyFree_of_biorthogonal`
- `PeriodicSchauder.Monogenic.IsUnconditionalBasis`,
  `PeriodicSchauder.Monogenic.IsAbsoluteBasis`
- `PeriodicSchauder.Monogenic.quotientKerLiftCLM`,
  `PeriodicSchauder.Monogenic.quotientRangeEquivOfIsOpenMap`,
  `PeriodicSchauder.Monogenic.range_mkQ_precomp_eq_polarSubmodule`
- `PeriodicSchauder.Monogenic.strongDualEquivOfEquiv`,
  `PeriodicSchauder.Monogenic.evalStrongDualCLM`,
  `PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_of_uniform`
- `PeriodicSchauder.Monogenic.RapidSeqInt`,
  `PeriodicSchauder.Monogenic.isAbsoluteBasis_rapidSeqInt`,
  `PeriodicSchauder.Monogenic.isUnconditionalBasis_strongDual_rapidSeqInt`
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped BigOperators ComplexOrder NNReal Pointwise

namespace PeriodicSchauder.Monogenic

/-! ### 1. Biorthogonality and topological freeness -/

section Biorthogonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Two families `e : ι → E` and `a : ι → StrongDual 𝕜 E` are **biorthogonal** if
`a i (e i) = 1` for every `i` and `a i (e j) = 0` for all `i ≠ j`. -/
def IsBiorthogonal (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i : ι, a i (e i) = 1) ∧ ∀ i j : ι, i ≠ j → a i (e j) = 0

theorem isBiorthogonal_def (e : ι → E) (a : ι → StrongDual 𝕜 E) :
    IsBiorthogonal e a = ((∀ i : ι, a i (e i) = 1) ∧ ∀ i j : ι, i ≠ j → a i (e j) = 0) := rfl

@[simp, grind =]
theorem isBiorthogonal_iff {e : ι → E} {a : ι → StrongDual 𝕜 E} :
    IsBiorthogonal e a ↔ (∀ i : ι, a i (e i) = 1) ∧ ∀ i j : ι, i ≠ j → a i (e j) = 0 := Iff.rfl

theorem IsBiorthogonal.apply_self {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hbio : IsBiorthogonal e a) (i : ι) : a i (e i) = 1 := hbio.1 i

theorem IsBiorthogonal.apply_of_ne {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hbio : IsBiorthogonal e a) {i j : ι} (h : i ≠ j) : a i (e j) = 0 := hbio.2 i j h

end Biorthogonal

section TopologicallyFree

/-- A family `e : ι → E` in a topological vector space is **topologically free** (minimal) if no
element `e i` lies in the closed linear span of `{e j | j ≠ i}`. -/
def IsTopologicallyFree (𝕜 : Type*) {E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (e : ι → E) : Prop :=
  ∀ i : ι, e i ∉ closure (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E)

theorem isTopologicallyFree_def {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (e : ι → E) :
    IsTopologicallyFree 𝕜 e =
      ∀ i : ι, e i ∉ closure (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E) := rfl

@[simp, grind =]
theorem isTopologicallyFree_iff {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] {e : ι → E} :
    IsTopologicallyFree 𝕜 e ↔
      ∀ i : ι, e i ∉ closure (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E) := Iff.rfl

end TopologicallyFree

section BiorthogonalResults

variable {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Any family admitting a continuous biorthogonal family of functionals is topologically free
(Jarchow, Part II, Ch. 14, §14.1, Prop. 1). -/
theorem isTopologicallyFree_of_biorthogonal {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hbio : IsBiorthogonal e a) : IsTopologicallyFree 𝕜 e := by
  intro i hmem
  have hsub : (Submodule.span 𝕜 (e '' {j : ι | j ≠ i}) : Set E) ⊆
      (LinearMap.ker (a i).toLinearMap : Set E) := by
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hbio.apply_of_ne (Ne.symm hj)
  have hker_closed : IsClosed (LinearMap.ker (a i).toLinearMap : Set E) :=
    isClosed_singleton.preimage (a i).continuous
  have hzero : a i (e i) = 0 := closure_minimal hsub hker_closed hmem
  rw [hbio.apply_self i] at hzero
  exact one_ne_zero hzero

/-- Continuous biorthogonality is preserved under topological linear equivalences. -/
theorem IsBiorthogonal.map_equiv {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {e : ι → E} {a : ι → StrongDual 𝕜 E} (hbio : IsBiorthogonal e a) (T : E ≃L[𝕜] F) :
    IsBiorthogonal (fun i ↦ T (e i)) (fun i ↦ (a i).comp T.symm.toContinuousLinearMap) :=
  ⟨fun i ↦ by simp [hbio.apply_self i], fun i j hij ↦ by simp [hbio.apply_of_ne hij]⟩

end BiorthogonalResults

/-! ### 2. Unconditional and Absolute Schauder Bases in Locally Convex Spaces -/

section SchauderBasisDefs

variable {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- An **unconditional Schauder basis** of a topological vector space `E` indexed by `ι` consists of
vectors `e : ι → E` and continuous coordinate functionals `a : ι → StrongDual 𝕜 E` that are
biorthogonal and satisfy the unconditional expansion `HasSum (fun i ↦ a i x • e i) x` for all
`x : E`. -/
structure IsUnconditionalBasis (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop where
  biorthogonal : IsBiorthogonal e a
  hasSum_expansion : ∀ x : E, HasSum (fun i : ι ↦ a i x • e i) x

/-- An **absolute Schauder basis** of a locally convex space `E` is an unconditional Schauder basis
`(e, a)` such that for every continuous seminorm `p` on `E`, the series
`∑' i, ‖a i x‖ * p (e i)` converges for every `x : E` and is dominated by some continuous seminorm
on `E`. -/
structure IsAbsoluteBasis (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop extends
    IsUnconditionalBasis e a where
  summable_seminorm : ∀ (p : Seminorm 𝕜 E), Continuous p →
    ∀ x : E, Summable (fun i : ι ↦ ‖a i x‖ * p (e i))
  exists_seminorm_bound : ∀ (p : Seminorm 𝕜 E), Continuous p →
    ∃ q : Seminorm 𝕜 E, Continuous q ∧
      ∀ x : E, ∑' i : ι, ‖a i x‖ * p (e i) ≤ q x

/-- Uniqueness of coefficients in an unconditional Schauder basis. -/
theorem IsUnconditionalBasis.coord_eq_of_hasSum {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hb : IsUnconditionalBasis e a) {c : ι → 𝕜} {x : E}
    (hcx : HasSum (fun i : ι ↦ c i • e i) x) (j : ι) :
    a j x = c j := by
  classical
  have hmap : HasSum (fun i : ι ↦ a j (c i • e i)) (a j x) :=
    (a j).hasSum hcx
  have hsingle : HasSum (fun i : ι ↦ a j (c i • e i)) (c j) := by
    have hfun : (fun i : ι ↦ a j (c i • e i)) = fun i ↦ if i = j then c j else 0 := by
      ext i
      rw [map_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hb.biorthogonal.apply_self i]
      · simp [hij, hb.biorthogonal.apply_of_ne (Ne.symm hij)]
    rw [hfun]
    exact hasSum_ite_eq j (c j)
  exact hmap.unique hsingle

/-- The coordinate functionals of an unconditional Schauder basis separate points in a Hausdorff
space. -/
theorem IsUnconditionalBasis.eq_zero_of_forall_coord_eq_zero [T2Space E]
    {e : ι → E} {a : ι → StrongDual 𝕜 E} (hb : IsUnconditionalBasis e a) {x : E}
    (hx : ∀ i : ι, a i x = 0) : x = 0 := by
  have h1 : HasSum (fun i : ι ↦ a i x • e i) x := hb.hasSum_expansion x
  have h2 : HasSum (fun i : ι ↦ a i x • e i) 0 := by simp [hx]
  exact h1.unique h2

/-- Reindexing an unconditional Schauder basis along an equivalence `σ : ι' ≃ ι` preserves
unconditional Schauder basis structure (in particular, any enumeration of a countable basis is an
unconditional Schauder basis). -/
theorem IsUnconditionalBasis.reindex {ι' : Type*} {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hb : IsUnconditionalBasis e a) (σ : ι' ≃ ι) :
    IsUnconditionalBasis (e ∘ σ) (a ∘ σ) where
  biorthogonal := ⟨fun i ↦ hb.biorthogonal.apply_self (σ i),
    fun _ _ hij ↦ hb.biorthogonal.apply_of_ne (σ.injective.ne hij)⟩
  hasSum_expansion x := (σ.hasSum_iff).mpr (hb.hasSum_expansion x)

/-- Reindexing an absolute Schauder basis along any bijection `σ : ι' ≃ ι`. -/
theorem IsAbsoluteBasis.reindex {ι' : Type*} {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hb : IsAbsoluteBasis e a) (σ : ι' ≃ ι) :
    IsAbsoluteBasis (e ∘ σ) (a ∘ σ) where
  toIsUnconditionalBasis := hb.toIsUnconditionalBasis.reindex σ
  summable_seminorm p hp x := (σ.summable_iff).mpr (hb.summable_seminorm p hp x)
  exists_seminorm_bound p hp := by
    obtain ⟨q, hq, hle⟩ := hb.exists_seminorm_bound p hp
    exact ⟨q, hq, fun x ↦ by
      have hts := σ.tsum_eq (fun i ↦ ‖a i x‖ * p (e i))
      simpa only [Function.comp_apply, hts] using hle x⟩

/-- Transporting an unconditional Schauder basis along a topological isomorphism `E ≃L[𝕜] F`. -/
theorem IsUnconditionalBasis.map_equiv {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hb : IsUnconditionalBasis e a) (T : E ≃L[𝕜] F) :
    IsUnconditionalBasis (fun i ↦ T (e i)) (fun i ↦ (a i).comp T.symm.toContinuousLinearMap) where
  biorthogonal := hb.biorthogonal.map_equiv T
  hasSum_expansion y := by
    have hsum := T.toContinuousLinearMap.hasSum (hb.hasSum_expansion (T.symm y))
    simpa [map_smul] using hsum

/-- Transporting an absolute Schauder basis along a continuous linear equivalence `E ≃L[𝕜] F`. -/
theorem IsAbsoluteBasis.map_equiv {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hb : IsAbsoluteBasis e a) (T : E ≃L[𝕜] F) :
    IsAbsoluteBasis (fun i ↦ T (e i)) (fun i ↦ (a i).comp T.symm.toContinuousLinearMap) where
  toIsUnconditionalBasis := hb.toIsUnconditionalBasis.map_equiv T
  summable_seminorm p hp y := by
    have hcomp : Continuous (p.comp T.toLinearMap) := hp.comp T.continuous
    simpa [Seminorm.comp_apply] using hb.summable_seminorm (p.comp T.toLinearMap) hcomp (T.symm y)
  exists_seminorm_bound p hp := by
    have hcomp : Continuous (p.comp T.toLinearMap) := hp.comp T.continuous
    obtain ⟨q, hq, hle⟩ := hb.exists_seminorm_bound (p.comp T.toLinearMap) hcomp
    refine ⟨q.comp T.symm.toLinearMap, hq.comp T.symm.continuous, fun y ↦ ?_⟩
    simpa [Seminorm.comp_apply] using hle (T.symm y)

end SchauderBasisDefs

/-! ### 3. Quotient Factorizations and Dual Annihilator Identification -/

section QuotientAndDual

section QuotientBasic

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Continuous linear map `E ⧸ ker Φ →L[𝕜] F` induced by `Φ : E →L[𝕜] F`. -/
noncomputable def quotientKerLiftCLM (Φ : E →L[𝕜] F) :
    E ⧸ LinearMap.ker Φ.toLinearMap →L[𝕜] F where
  toLinearMap := (LinearMap.ker Φ.toLinearMap).liftQ Φ.toLinearMap le_rfl
  cont := by
    rw [(LinearMap.ker Φ.toLinearMap).isQuotientMap_mkQ.continuous_iff]
    exact Φ.continuous

@[simp, grind =]
theorem quotientKerLiftCLM_mk (Φ : E →L[𝕜] F) (x : E) :
    quotientKerLiftCLM Φ (Submodule.Quotient.mk (p := LinearMap.ker Φ.toLinearMap) x) = Φ x := rfl

theorem quotientKerLiftCLM_injective (Φ : E →L[𝕜] F) :
    Function.Injective (quotientKerLiftCLM Φ) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- If `Φ : E →L[𝕜] F` is a continuous linear map that is relatively open onto its range
`LinearMap.range Φ.toLinearMap`, then `Φ` induces a topological linear isomorphism
`E ⧸ ker Φ ≃L[𝕜] LinearMap.range Φ.toLinearMap`. -/
noncomputable def quotientRangeEquivOfIsOpenMap (Φ : E →L[𝕜] F)
    (hopen : IsOpenMap (Φ.toLinearMap.rangeRestrict)) :
    (E ⧸ LinearMap.ker Φ.toLinearMap) ≃L[𝕜] LinearMap.range Φ.toLinearMap :=
  let e : (E ⧸ LinearMap.ker Φ.toLinearMap) ≃ₗ[𝕜] LinearMap.range Φ.toLinearMap :=
    Φ.toLinearMap.quotKerEquivRange
  have hcont : Continuous e := by
    rw [(LinearMap.ker Φ.toLinearMap).isQuotientMap_mkQ.continuous_iff]
    exact Φ.continuous.subtype_mk fun x ↦ ⟨x, rfl⟩
  have hopen_e : IsOpenMap e := by
    intro U hU
    have hpre : IsOpen ((LinearMap.ker Φ.toLinearMap).mkQ ⁻¹' U) :=
      hU.preimage (LinearMap.ker Φ.toLinearMap).continuous_mkQ
    have himg : e '' U =
        Φ.toLinearMap.rangeRestrict '' ((LinearMap.ker Φ.toLinearMap).mkQ ⁻¹' U) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨q, hq, hqy⟩
        obtain ⟨x, rfl⟩ := (LinearMap.ker Φ.toLinearMap).mkQ_surjective q
        exact ⟨x, hq, hqy⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(LinearMap.ker Φ.toLinearMap).mkQ x, hx, hxy⟩
    rw [himg]
    exact hopen _ hpre
  { toLinearEquiv := e
    continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hpre : e.invFun ⁻¹' U = e '' U := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ by
            have h1 : e.invFun y = x := by rw [← hxy]; exact e.left_inv x
            rwa [h1]⟩
      rw [hpre]
      exact hopen_e U hU }

@[simp, grind =]
theorem quotientRangeEquivOfIsOpenMap_mk (Φ : E →L[𝕜] F)
    (hopen : IsOpenMap (Φ.toLinearMap.rangeRestrict)) (x : E) :
    (quotientRangeEquivOfIsOpenMap Φ hopen
      (Submodule.Quotient.mk (p := LinearMap.ker Φ.toLinearMap) x) : F) = Φ x := rfl

/-- The quotient projection `N.mkQ` bundled as a continuous linear map `E →L[𝕜] E ⧸ N`. -/
def quotientMkQCLM (N : Submodule 𝕜 E) : E →L[𝕜] E ⧸ N where
  toLinearMap := N.mkQ
  cont := N.continuous_mkQ

@[simp, grind =]
theorem quotientMkQCLM_apply (N : Submodule 𝕜 E) (x : E) :
    quotientMkQCLM N x = N.mkQ x := rfl

/-- The canonical transpose of the quotient map `quotientMkQCLM N : E →L[𝕜] E ⧸ N` sends
`StrongDual 𝕜 (E ⧸ N)` bijectively onto the annihilator
`StrongDual.polarSubmodule 𝕜 N ⊆ StrongDual 𝕜 E`. -/
theorem range_mkQ_precomp_eq_polarSubmodule (N : Submodule 𝕜 E) :
    Set.range (fun ψ : StrongDual 𝕜 (E ⧸ N) ↦ ψ.comp (quotientMkQCLM N)) =
      (StrongDual.polarSubmodule 𝕜 N : Set (StrongDual 𝕜 E)) := by
  refine Set.ext fun φ ↦ ?_
  simp only [Set.mem_range, SetLike.mem_coe, StrongDual.mem_polarSubmodule]
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
  · intro hφ
    let ψL : (E ⧸ N) →ₗ[𝕜] 𝕜 := N.liftQ φ.toLinearMap fun x hx ↦ hφ x hx
    have hcont : Continuous ψL := by
      rw [N.isQuotientMap_mkQ.continuous_iff]
      exact φ.continuous
    refine ⟨⟨ψL, hcont⟩, ?_⟩
    ext x
    rfl

end QuotientBasic

end QuotientAndDual

/-! ### 4. Strong-Dual Basis Theorem under Uniform Tail Equicontinuity -/

section StrongDualBasis

section DualEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- For a continuous linear equivalence `T : E ≃L[𝕜] F`, the dual transpose
`T' : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E` is a continuous linear equivalence for the strong
topology. -/
noncomputable def strongDualEquivOfEquiv (T : E ≃L[𝕜] F) :
    StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toFun ψ := ψ.comp T.toContinuousLinearMap
  invFun φ := φ.comp T.symm.toContinuousLinearMap
  map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := ContinuousLinearMap.smul_comp _ _ _
  left_inv ψ := by ext y; simp
  right_inv φ := by ext x; simp
  continuous_toFun := (T.toContinuousLinearMap.precomp 𝕜).continuous
  continuous_invFun := (T.symm.toContinuousLinearMap.precomp 𝕜).continuous

@[simp, grind =]
theorem strongDualEquivOfEquiv_apply (T : E ≃L[𝕜] F) (ψ : StrongDual 𝕜 F) (x : E) :
    strongDualEquivOfEquiv T ψ x = ψ (T x) := rfl

@[simp, grind =]
theorem strongDualEquivOfEquiv_symm_apply (T : E ≃L[𝕜] F) (φ : StrongDual 𝕜 E) (y : F) :
    (strongDualEquivOfEquiv T).symm φ y = φ (T.symm y) := rfl

/-- Evaluation at `x : E` is a continuous linear functional on `StrongDual 𝕜 E` (with the strong
topology). -/
noncomputable def evalStrongDualCLM [ContinuousSMul 𝕜 E] (x : E) :
    StrongDual 𝕜 (StrongDual 𝕜 E) where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

@[simp, grind =]
theorem evalStrongDualCLM_apply [ContinuousSMul 𝕜 E] (x : E) (φ : StrongDual 𝕜 E) :
    evalStrongDualCLM (𝕜 := 𝕜) x φ = φ x := rfl

end DualEquiv

section StrongDualUnconditional

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Strong-dual unconditional Schauder basis criterion**: let `(e, a)` be a biorthogonal system
on `E` such that for every von Neumann bounded subset `B ⊆ E` and every continuous functional
`φ : StrongDual 𝕜 E`, the basis expansion converges uniformly on `B` when paired with `φ`.
Then `(a_i)` is an unconditional Schauder basis of `StrongDual 𝕜 E` equipped with the strong
topology, with biorthogonal coordinate functionals `φ ↦ φ (e i)`. -/
theorem hasSum_strongDual_of_uniform_on_bounded
    {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (huniform : ∀ (φ : StrongDual 𝕜 E) (B : Set E), IsVonNBounded 𝕜 B →
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
        ∀ x ∈ B, ‖(∑ i ∈ s, φ (e i) • a i) x - φ x‖ < ε)
    (φ : StrongDual 𝕜 E) :
    HasSum (fun i : ι ↦ φ (e i) • a i) φ := by
  rw [HasSum]
  have hsub : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, φ (e i) • a i) - φ) atTop (𝓝 0) := by
    rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (Metric.nhds_basis_ball (x := (0 : 𝕜)))).tendsto_right_iff]
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    obtain ⟨s₀, hs₀⟩ := huniform φ B hB ε hε
    rw [Filter.eventually_atTop]
    refine ⟨s₀, fun s hs x hx ↦ ?_⟩
    simp only [sub_apply, Metric.mem_ball, dist_zero_right]
    exact hs₀ s hs x hx
  simpa using hsub.add_const φ

/-- Full strong-dual unconditional Schauder basis theorem: under `IsBiorthogonal e a` and uniform
tail convergence on von Neumann bounded sets, `(a_i)` is an unconditional Schauder basis of
`StrongDual 𝕜 E` with dual functionals `evalStrongDualCLM (e i)`. -/
theorem isUnconditionalBasis_strongDual_of_uniform [ContinuousSMul 𝕜 E]
    {e : ι → E} {a : ι → StrongDual 𝕜 E}
    (hbio : IsBiorthogonal e a)
    (huniform : ∀ (φ : StrongDual 𝕜 E) (B : Set E), IsVonNBounded 𝕜 B →
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
        ∀ x ∈ B, ‖(∑ i ∈ s, φ (e i) • a i) x - φ x‖ < ε) :
    IsUnconditionalBasis a (fun i ↦ evalStrongDualCLM (𝕜 := 𝕜) (e i)) where
  biorthogonal := ⟨fun i ↦ hbio.apply_self i, fun _ _ hij ↦ hbio.apply_of_ne (Ne.symm hij)⟩
  hasSum_expansion φ := hasSum_strongDual_of_uniform_on_bounded huniform φ

end StrongDualUnconditional

end StrongDualBasis

/-! ### 5. Rapidly decreasing sequence space `s(ℤ)` and its canonical absolute/dual basis -/

section RapidlyDecreasingInt

/-- The two-sided polynomial Köthe weight matrix `A m k = (1 + |m|)^k` on `ℤ`. -/
def rapidWeightInt (m : ℤ) (k : ℕ) : ℝ := (1 + (|m| : ℝ)) ^ k

theorem rapidWeightInt_def (m : ℤ) (k : ℕ) :
    rapidWeightInt m k = (1 + (|m| : ℝ)) ^ k := rfl

@[simp, grind =]
theorem rapidWeightInt_zero (m : ℤ) : rapidWeightInt m 0 = 1 := by
  simp [rapidWeightInt]

theorem rapidWeightInt_add (m : ℤ) (k l : ℕ) :
    rapidWeightInt m (k + l) = rapidWeightInt m k * rapidWeightInt m l := by
  simp [rapidWeightInt, pow_add]

theorem one_le_rapidWeightInt (m : ℤ) (k : ℕ) : 1 ≤ rapidWeightInt m k :=
  one_le_pow₀ (by linarith [abs_nonneg (m : ℝ)])

theorem rapidWeightInt_pos (m : ℤ) (k : ℕ) : 0 < rapidWeightInt m k :=
  lt_of_lt_of_le zero_lt_one (one_le_rapidWeightInt m k)

theorem isKotheMatrix_rapidWeightInt : KotheSeqSpace.IsKotheMatrix rapidWeightInt := by
  refine ⟨fun m k ↦ (rapidWeightInt_pos m k).le, ?_, fun m ↦ ⟨0, rapidWeightInt_pos m 0⟩⟩
  intro m k₁ k₂ hk
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) hk

instance instValidParamsRapidWeightInt : KotheSeqSpace.ValidParams rapidWeightInt 1 :=
  ⟨isKotheMatrix_rapidWeightInt, Or.inr le_rfl⟩

/-- The Fréchet nuclear sequence space $s(\mathbb{Z}) = \lambda_1((1 + |m|)^k, \mathbb{Z})$ of
rapidly decreasing complex sequences on $\mathbb{Z}$. -/
abbrev RapidSeqInt := KotheSeqSpace ℂ rapidWeightInt 1

/-- The canonical unit vectors $e_m = \delta_m \in s(\mathbb{Z})$. -/
noncomputable def rapidSeqIntBasis (m : ℤ) : RapidSeqInt :=
  KotheSeqSpace.single (𝕜 := ℂ) (A := rapidWeightInt) (p := 1) m 1

@[simp, grind =]
theorem rapidSeqIntBasis_apply (m k : ℤ) :
    rapidSeqIntBasis m k = if k = m then 1 else 0 :=
  KotheSeqSpace.single_apply m k 1

/-- The canonical coordinate functionals $a_m \in s(\mathbb{Z})'$. -/
noncomputable def rapidSeqIntCoord (m : ℤ) : StrongDual ℂ RapidSeqInt :=
  KotheSeqSpace.coordCLM (𝕜 := ℂ) (A := rapidWeightInt) (p := 1) m

@[simp, grind =]
theorem rapidSeqIntCoord_apply (m : ℤ) (x : RapidSeqInt) :
    rapidSeqIntCoord m x = x m := rfl

/-- The canonical unit vectors and coordinate functionals form an **absolute Schauder basis** of
`RapidSeqInt`. -/
theorem isAbsoluteBasis_rapidSeqInt :
    IsAbsoluteBasis rapidSeqIntBasis rapidSeqIntCoord where
  biorthogonal := ⟨fun i ↦ by simp [rapidSeqIntBasis],
    fun i j hij ↦ by simp [rapidSeqIntBasis, hij]⟩
  hasSum_expansion x := KotheSeqSpace.hasSum_smul_single_one x
  summable_seminorm p hp x := by
    obtain ⟨s, C, -, hle⟩ :=
      Seminorm.bound_of_continuous (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1) p hp
    set k := s.sup id
    have hdom : ∀ m : ℤ, ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m) ≤
        (C : ℝ) * (‖x m‖ * rapidWeightInt m k) := by
      intro m
      have hp_le : p (rapidSeqIntBasis m) ≤ (C : ℝ) * rapidWeightInt m k := by
        have h1 := hle (rapidSeqIntBasis m)
        have hsup : (s.sup (KotheSeqSpace.seminorm ℂ rapidWeightInt 1)) (rapidSeqIntBasis m) ≤
            KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) := by
          refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj ↦ ?_
          exact KotheSeqSpace.monotone_seminorm (𝕜 := ℂ) (A := rapidWeightInt) (p := 1)
            (Finset.le_sup (f := id) hj) (rapidSeqIntBasis m)
        have hsing : KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) =
            rapidWeightInt m k := by
          simp [rapidSeqIntBasis]
        calc p (rapidSeqIntBasis m) ≤
              (C : ℝ) * (s.sup (KotheSeqSpace.seminorm ℂ rapidWeightInt 1)) (rapidSeqIntBasis m) :=
            h1
          _ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) := by
              gcongr
          _ = (C : ℝ) * rapidWeightInt m k := by rw [hsing]
      calc ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m)
          ≤ ‖x m‖ * ((C : ℝ) * rapidWeightInt m k) :=
            mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
        _ = (C : ℝ) * (‖x m‖ * rapidWeightInt m k) := by ring
    have hsum_x : Summable (fun m : ℤ ↦ ‖x m‖ * rapidWeightInt m k) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp x.mem k
    exact (hsum_x.mul_left (C : ℝ)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _)) hdom
  exists_seminorm_bound p hp := by
    obtain ⟨s, C, -, hle⟩ :=
      Seminorm.bound_of_continuous (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1) p hp
    set k := s.sup id
    refine ⟨C • KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k,
      ((KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1).continuous_seminorm k).const_smul _,
      fun x ↦ ?_⟩
    have hsum_x : Summable (fun m : ℤ ↦ ‖x m‖ * rapidWeightInt m k) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp x.mem k
    have hdom : ∀ m : ℤ, ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m) ≤
        (C : ℝ) * (‖x m‖ * rapidWeightInt m k) := fun m ↦ by
      have hp_le : p (rapidSeqIntBasis m) ≤ (C : ℝ) * rapidWeightInt m k := by
        have h1 := hle (rapidSeqIntBasis m)
        have hsup : (s.sup (KotheSeqSpace.seminorm ℂ rapidWeightInt 1)) (rapidSeqIntBasis m) ≤
            KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) := by
          refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj ↦ ?_
          exact KotheSeqSpace.monotone_seminorm (𝕜 := ℂ) (A := rapidWeightInt) (p := 1)
            (Finset.le_sup (f := id) hj) (rapidSeqIntBasis m)
        have hsing : KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) =
            rapidWeightInt m k := by simp [rapidSeqIntBasis]
        calc p (rapidSeqIntBasis m) ≤
              (C : ℝ) * (s.sup (KotheSeqSpace.seminorm ℂ rapidWeightInt 1)) (rapidSeqIntBasis m) :=
            h1
          _ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (rapidSeqIntBasis m) := by
              gcongr
          _ = (C : ℝ) * rapidWeightInt m k := by rw [hsing]
      calc ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m)
          ≤ ‖x m‖ * ((C : ℝ) * rapidWeightInt m k) :=
            mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
        _ = (C : ℝ) * (‖x m‖ * rapidWeightInt m k) := by ring
    have hsum_lhs : Summable (fun m : ℤ ↦ ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m)) :=
      (hsum_x.mul_left (C : ℝ)).of_nonneg_of_le
        (fun m ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _)) hdom
    have htsum_eq : ∑' m : ℤ, ‖x m‖ * rapidWeightInt m k =
        KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k x := by
      rw [KotheSeqSpace.seminorm_eq_tsum (le_refl (1 : ℝ))]
      simp
    calc ∑' m : ℤ, ‖rapidSeqIntCoord m x‖ * p (rapidSeqIntBasis m)
        ≤ ∑' m : ℤ, (C : ℝ) * (‖x m‖ * rapidWeightInt m k) :=
          hsum_lhs.tsum_le_tsum hdom (hsum_x.mul_left (C : ℝ))
      _ = (C : ℝ) * ∑' m : ℤ, ‖x m‖ * rapidWeightInt m k := tsum_mul_left
      _ = (C • KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k) x := by
          rw [htsum_eq]; rfl

/-- **Strong-dual unconditional Schauder basis on `RapidSeqInt`**: the coordinate functionals
`(rapidSeqIntCoord m)_{m ∈ ℤ}` form an unconditional Schauder basis of `StrongDual ℂ RapidSeqInt`
for the strong topology. -/
theorem isUnconditionalBasis_strongDual_rapidSeqInt :
    IsUnconditionalBasis rapidSeqIntCoord
      (fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (rapidSeqIntBasis m)) := by
  refine isUnconditionalBasis_strongDual_of_uniform
    isAbsoluteBasis_rapidSeqInt.biorthogonal fun φ B hB ε hε ↦ ?_
  have hcont_p : Continuous (Seminorm.comp (normSeminorm ℂ ℂ) φ.toLinearMap) :=
    continuous_norm.comp φ.continuous
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1)
    (Seminorm.comp (normSeminorm ℂ ℂ) φ.toLinearMap) hcont_p
  set k := s.sup id
  have hφ_le : ∀ x : RapidSeqInt,
      ‖φ x‖ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k x := by
    intro x
    have h1 := hC x
    have hsup : (s.sup (KotheSeqSpace.seminorm ℂ rapidWeightInt 1)) x ≤
        KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k x :=
      Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj ↦
        KotheSeqSpace.monotone_seminorm (𝕜 := ℂ) (A := rapidWeightInt) (p := 1)
          (Finset.le_sup (f := id) hj) x
    exact h1.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
  have hB_bdd : BddAbove (KotheSeqSpace.seminorm ℂ rapidWeightInt 1 (k + 1) '' B) := by
    obtain ⟨r, -, hr⟩ :=
      (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1).isVonNBounded_iff_seminorm_bounded.mp hB
        (k + 1)
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hr x hx).le
  obtain ⟨M, hM⟩ := hB_bdd
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (((C : ℝ) + 1) * M' / ε)
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun t ht x hxB ↦ ?_⟩
  have hdiff_eq : (∑ m ∈ t, φ (rapidSeqIntBasis m) • rapidSeqIntCoord m) x - φ x =
      -φ (x - ∑ m ∈ t, x m • rapidSeqIntBasis m) := by
    simp only [sum_apply, smul_apply, smul_eq_mul, rapidSeqIntCoord_apply, map_sub, map_sum,
      map_smul, neg_sub]
    have hcomm : ∑ m ∈ t, x m * φ (rapidSeqIntBasis m) =
        ∑ m ∈ t, φ (rapidSeqIntBasis m) * x m :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm]
  rw [hdiff_eq, norm_neg]
  have htail_sem :
      KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (x - ∑ m ∈ t, x m • rapidSeqIntBasis m) ≤
        M' / (1 + (N : ℝ)) := by
    set r := x - ∑ m ∈ t, x m • rapidSeqIntBasis m
    have hr_coord : ∀ m : ℤ, r m = if m ∈ t then 0 else x m := fun m ↦ by
      simp only [r, KotheSeqSpace.coe_sub, KotheSeqSpace.coe_sum, KotheSeqSpace.coe_smul,
        smul_eq_mul, rapidSeqIntBasis, KotheSeqSpace.single_apply]
      by_cases hm : m ∈ t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [hbm.symm]
        · intro h; exact absurd hm h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Finset.sum_eq_zero]
        · simp
        · intro b hb; have hbm : m ≠ b := fun h ↦ hm (h ▸ hb); simp [hbm]
    rw [KotheSeqSpace.seminorm_eq_tsum (le_refl (1 : ℝ))]
    simp only [div_one, Real.rpow_one]
    have hsum_r : Summable (fun m : ℤ ↦ ‖r m‖ * rapidWeightInt m k) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp r.mem k
    have hsum_x : Summable (fun m : ℤ ↦ ‖x m‖ * rapidWeightInt m (k + 1)) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp x.mem (k + 1)
    have hbound : ∀ m : ℤ, ‖r m‖ * rapidWeightInt m k ≤
        (1 + (N : ℝ))⁻¹ * (‖x m‖ * rapidWeightInt m (k + 1)) := by
      intro m
      rw [hr_coord m]
      split_ifs with hm
      · rw [norm_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (rapidWeightInt_pos m _).le)
      · have hm_not : m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun h ↦ hm (ht h)
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm_not
        have habs : (N : ℝ) < |(m : ℝ)| := by
          rcases hm_not with hlt | hgt
          · have h1 : (m : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (N : ℝ) < (m : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hstep : rapidWeightInt m (k + 1) = (1 + |(m : ℝ)|) * rapidWeightInt m k := by
          simp [rapidWeightInt, pow_succ, mul_comm]
        rw [hstep]
        have h1N : 0 < 1 + (N : ℝ) := by positivity
        rw [inv_mul_eq_div, le_div_iff₀' h1N]
        have hle1 : 1 + (N : ℝ) ≤ 1 + |(m : ℝ)| := by linarith
        calc (1 + (N : ℝ)) * (‖x m‖ * rapidWeightInt m k)
            ≤ (1 + |(m : ℝ)|) * (‖x m‖ * rapidWeightInt m k) := by
              gcongr; exact mul_nonneg (norm_nonneg _) (rapidWeightInt_pos m k).le
          _ = ‖x m‖ * ((1 + |(m : ℝ)|) * rapidWeightInt m k) := by ring
    have hsem_x : ∑' m : ℤ, ‖x m‖ * rapidWeightInt m (k + 1) ≤ M' := by
      have h1 : ∑' m : ℤ, ‖x m‖ * rapidWeightInt m (k + 1) =
          KotheSeqSpace.seminorm ℂ rapidWeightInt 1 (k + 1) x := by
        rw [KotheSeqSpace.seminorm_eq_tsum (le_refl (1 : ℝ))]; simp
      rw [h1]
      have hleM : KotheSeqSpace.seminorm ℂ rapidWeightInt 1 (k + 1) x ≤ M :=
        hM ⟨x, hxB, rfl⟩
      linarith [le_max_left M 0]
    calc ∑' m : ℤ, ‖r m‖ * rapidWeightInt m k
        ≤ ∑' m : ℤ, (1 + (N : ℝ))⁻¹ * (‖x m‖ * rapidWeightInt m (k + 1)) :=
          hsum_r.tsum_le_tsum hbound (hsum_x.mul_left _)
      _ = (1 + (N : ℝ))⁻¹ * ∑' m : ℤ, ‖x m‖ * rapidWeightInt m (k + 1) := tsum_mul_left
      _ ≤ (1 + (N : ℝ))⁻¹ * M' := by gcongr
      _ = M' / (1 + (N : ℝ)) := by ring
  calc ‖φ (x - ∑ m ∈ t, x m • rapidSeqIntBasis m)‖
      ≤ (C : ℝ) *
          KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (x - ∑ m ∈ t, x m • rapidSeqIntBasis m) :=
        hφ_le _
    _ ≤ (C : ℝ) * (M' / (1 + (N : ℝ))) := by gcongr
    _ < ((C : ℝ) + 1) * (M' / (1 + (N : ℝ))) := by
        have : 0 < M' / (1 + (N : ℝ)) := by positivity
        nlinarith
    _ = ((C : ℝ) + 1) * M' / (1 + (N : ℝ)) := by ring
    _ < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + (N : ℝ))]
        have h1 := (div_lt_iff₀ hε).mp hN
        nlinarith

end RapidlyDecreasingInt

end PeriodicSchauder.Monogenic
