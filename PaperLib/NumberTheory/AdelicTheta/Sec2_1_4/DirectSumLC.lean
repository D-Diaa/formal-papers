/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Locally Convex Direct Sums

This module develops the locally convex direct sum `NumberField.AdelicSchwartz.DirectSumLC 𝕜 κ E`
of copies of a locally convex space `E` indexed by `κ`, realized on `κ →₀ E` with the final locally
convex topology of coordinate inclusions `single k`.

## Main declarations

- `NumberField.AdelicSchwartz.DirectSumLC`, `NumberField.AdelicSchwartz.DirectSumLC.equiv`,
  `NumberField.AdelicSchwartz.DirectSumLC.single`, `NumberField.AdelicSchwartz.DirectSumLC.eval`,
  `NumberField.AdelicSchwartz.DirectSumLC.finsetIncl`,
  `NumberField.AdelicSchwartz.DirectSumLC.finsetProj`,
  `NumberField.AdelicSchwartz.DirectSumLC.singleCLM`,
  `NumberField.AdelicSchwartz.DirectSumLC.evalCLM`,
  `NumberField.AdelicSchwartz.DirectSumLC.finsetInclCLM`,
  `NumberField.AdelicSchwartz.DirectSumLC.finsetProjCLM`
- `NumberField.AdelicSchwartz.DirectSumLC.isEmbedding_finsetInclCLM`,
  `NumberField.AdelicSchwartz.DirectSumLC.isClosedEmbedding_finsetInclCLM`,
  `NumberField.AdelicSchwartz.DirectSumLC.isInjectiveTopologicalHomomorphism_finsetIncl`,
  `NumberField.AdelicSchwartz.DirectSumLC.finalLocallyConvexTopology_finsetIncl_eq`
- `NumberField.AdelicSchwartz.DirectSumLC.sumSeminorm`,
  `NumberField.AdelicSchwartz.DirectSumLC.withSeminorms_directSumLC`,
  `NumberField.AdelicSchwartz.DirectSumLC.isVonNBounded_directSumLC_iff`,
  `NumberField.AdelicSchwartz.DirectSumLC.strongDualDirectSumCLE`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Uniformity

namespace NumberField.AdelicSchwartz

/-! ### Part 1: Locally convex direct sum `DirectSumLC` -/

/-- Locally convex direct sum of copies of `E` indexed by `κ`, realized as a thin wrapper around
finitely supported functions `κ →₀ E` equipped with the final locally convex topology of coordinate
inclusions. -/
@[ext]
structure DirectSumLC (𝕜 : Type*) (κ : Type*) (E : Type*) [Zero E] where
  /-- The underlying finitely supported function in `κ →₀ E`. -/
  toFinsupp : κ →₀ E

namespace DirectSumLC

section Algebra

variable {𝕜 κ E : Type*}

/-- Additive commutative group structure on `DirectSumLC 𝕜 κ E`, inherited from `κ →₀ E`. -/
noncomputable instance instAddCommGroup [AddCommGroup E] : AddCommGroup (DirectSumLC 𝕜 κ E) :=
  Equiv.addCommGroup
    (show DirectSumLC 𝕜 κ E ≃ (κ →₀ E) from ⟨toFinsupp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Module structure on `DirectSumLC 𝕜 κ E` over any semiring `R` acting on `E`. -/
noncomputable instance instModule {R : Type*} [Semiring R] [AddCommGroup E] [Module R E] :
    Module R (DirectSumLC 𝕜 κ E) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul x := DirectSumLC.ext (one_smul R x.toFinsupp)
  mul_smul c₁ c₂ x := DirectSumLC.ext (mul_smul c₁ c₂ x.toFinsupp)
  smul_zero c := DirectSumLC.ext (smul_zero c)
  smul_add c x y := DirectSumLC.ext (smul_add c x.toFinsupp y.toFinsupp)
  add_smul c₁ c₂ x := DirectSumLC.ext (add_smul c₁ c₂ x.toFinsupp)
  zero_smul x := DirectSumLC.ext (zero_smul R x.toFinsupp)

/-- Scalar tower compatibility on `DirectSumLC 𝕜 κ E`. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [SMul R S]
    [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] :
    IsScalarTower R S (DirectSumLC 𝕜 κ E) where
  smul_assoc r s x := DirectSumLC.ext (smul_assoc r s x.toFinsupp)

@[simp] theorem toFinsupp_zero [AddCommGroup E] :
    (0 : DirectSumLC 𝕜 κ E).toFinsupp = 0 := rfl

@[simp] theorem toFinsupp_add [AddCommGroup E] (x y : DirectSumLC 𝕜 κ E) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] theorem toFinsupp_neg [AddCommGroup E] (x : DirectSumLC 𝕜 κ E) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp] theorem toFinsupp_sub [AddCommGroup E] (x y : DirectSumLC 𝕜 κ E) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp] theorem toFinsupp_smul {R : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (c : R) (x : DirectSumLC 𝕜 κ E) : (c • x).toFinsupp = c • x.toFinsupp := rfl

@[simp] theorem toFinsupp_sum {ι : Type*} [AddCommGroup E] (s : Finset ι)
    (f : ι → DirectSumLC 𝕜 κ E) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Canonical `𝕜`-linear equivalence `DirectSumLC 𝕜 κ E ≃ₗ[𝕜] (κ →₀ E)`. -/
noncomputable def equiv : DirectSumLC 𝕜 κ E ≃ₗ[𝕜] (κ →₀ E) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply (x : DirectSumLC 𝕜 κ E) : equiv x = x.toFinsupp := rfl

@[simp] theorem equiv_symm_apply (f : κ →₀ E) : (equiv (𝕜 := 𝕜)).symm f = ⟨f⟩ := rfl

/-- Coordinate inclusion `E →ₗ[𝕜] DirectSumLC 𝕜 κ E` into index `k`. -/
noncomputable def single (k : κ) : E →ₗ[𝕜] DirectSumLC 𝕜 κ E :=
  equiv.symm.toLinearMap.comp (Finsupp.lsingle k)

/-- Definitional formula for `DirectSumLC.single`. -/
theorem single_def (k : κ) (v : E) : single (𝕜 := 𝕜) k v = ⟨Finsupp.single k v⟩ := rfl

@[simp] theorem toFinsupp_single (k : κ) (v : E) :
    (single (𝕜 := 𝕜) k v).toFinsupp = Finsupp.single k v := rfl

/-- Coordinate projection `DirectSumLC 𝕜 κ E →ₗ[𝕜] E` at index `k`. -/
noncomputable def eval (k : κ) : DirectSumLC 𝕜 κ E →ₗ[𝕜] E :=
  (Finsupp.lapply k).comp equiv.toLinearMap

@[simp] theorem eval_apply (k : κ) (x : DirectSumLC 𝕜 κ E) :
    eval (𝕜 := 𝕜) k x = x.toFinsupp k := rfl

/-- Evaluating `single k v` at the same index `k` recovers `v`. -/
theorem eval_single_same (k : κ) (v : E) :
    eval (𝕜 := 𝕜) k (single (𝕜 := 𝕜) k v) = v := by simp

/-- Evaluating `single k v` at a distinct index `j ≠ k` yields `0`. -/
theorem eval_single_of_ne {j k : κ} (h : j ≠ k) (v : E) :
    eval (𝕜 := 𝕜) j (single (𝕜 := 𝕜) k v) = 0 := Finsupp.single_eq_of_ne h

/-- Finite-subproduct inclusion `(F₀ → E) →ₗ[𝕜] DirectSumLC 𝕜 κ E` for `F₀ : Finset κ`. -/
noncomputable def finsetIncl (F₀ : Finset κ) : (F₀ → E) →ₗ[𝕜] DirectSumLC 𝕜 κ E :=
  ∑ k : F₀, (single (𝕜 := 𝕜) k.1).comp (LinearMap.proj k)

/-- Expansion of `finsetIncl F₀ v` as a finite sum of coordinate inclusions. -/
theorem finsetIncl_def (F₀ : Finset κ) (v : F₀ → E) :
    finsetIncl (𝕜 := 𝕜) F₀ v = ∑ k : F₀, single (𝕜 := 𝕜) k.1 (v k) := by simp [finsetIncl]

/-- Evaluating `finsetIncl F₀ v` at `k ∈ F₀` recovers `v ⟨k, hk⟩`. -/
theorem eval_finsetIncl_mem {F₀ : Finset κ} (v : F₀ → E) {k : κ} (hk : k ∈ F₀) :
    eval (𝕜 := 𝕜) k (finsetIncl (𝕜 := 𝕜) F₀ v) = v ⟨k, hk⟩ := by
  classical
  rw [finsetIncl_def, map_sum, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hjk; exact eval_single_of_ne (fun h ↦ hjk (Subtype.ext h.symm)) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `finsetIncl F₀ v` outside `F₀` yields `0`. -/
theorem eval_finsetIncl_notMem {F₀ : Finset κ} (v : F₀ → E) {k : κ} (hk : k ∉ F₀) :
    eval (𝕜 := 𝕜) k (finsetIncl (𝕜 := 𝕜) F₀ v) = 0 := by
  rw [finsetIncl_def, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ eval_single_of_ne (fun h : k = j.1 ↦ hk (h ▸ j.2)) _

/-- The support of `finsetIncl F₀ v` is contained in `F₀`. -/
theorem support_finsetIncl_subset (F₀ : Finset κ) (v : F₀ → E) :
    (finsetIncl (𝕜 := 𝕜) F₀ v).toFinsupp.support ⊆ F₀ := fun k hk ↦ by
  by_contra hnot; exact Finsupp.mem_support_iff.mp hk (eval_finsetIncl_notMem (𝕜 := 𝕜) v hnot)

/-- Finite-subproduct projection `DirectSumLC 𝕜 κ E →ₗ[𝕜] (F₀ → E)` for `F₀ : Finset κ`. -/
noncomputable def finsetProj (F₀ : Finset κ) : DirectSumLC 𝕜 κ E →ₗ[𝕜] (F₀ → E) :=
  LinearMap.pi fun k : F₀ ↦ eval (𝕜 := 𝕜) k.1

@[simp] theorem finsetProj_apply (F₀ : Finset κ) (x : DirectSumLC 𝕜 κ E) (k : F₀) :
    finsetProj (𝕜 := 𝕜) F₀ x k = x.toFinsupp k.1 := rfl

@[simp] theorem finsetProj_finsetIncl (F₀ : Finset κ) (v : F₀ → E) :
    finsetProj (𝕜 := 𝕜) F₀ (finsetIncl (𝕜 := 𝕜) F₀ v) = v := by
  ext ⟨k, hk⟩; exact eval_finsetIncl_mem v hk

/-- `finsetProj F₀` is a left inverse to `finsetIncl F₀`. -/
theorem finsetProj_comp_finsetIncl (F₀ : Finset κ) :
    (finsetProj (𝕜 := 𝕜) (E := E) F₀).comp (finsetIncl (𝕜 := 𝕜) F₀) = LinearMap.id := by
  ext v k; exact eval_finsetIncl_mem v k.2

/-- Finite coordinate expansion of any element of `DirectSumLC 𝕜 κ E`. -/
theorem sum_single_eval (x : DirectSumLC 𝕜 κ E) :
    ∑ k ∈ x.toFinsupp.support, single (𝕜 := 𝕜) k (eval (𝕜 := 𝕜) k x) = x := by
  ext k; classical
  rw [toFinsupp_sum, Finsupp.finsetSum_apply]
  simp only [toFinsupp_single, eval_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- An element supported in `F₀` is recovered from its `F₀`-projection via `finsetIncl F₀`. -/
theorem finsetIncl_finsetProj_of_support_subset {F₀ : Finset κ} {x : DirectSumLC 𝕜 κ E}
    (hx : x.toFinsupp.support ⊆ F₀) :
    finsetIncl (𝕜 := 𝕜) F₀ (finsetProj (𝕜 := 𝕜) F₀ x) = x := by
  ext k
  by_cases hk : k ∈ F₀
  · simpa using eval_finsetIncl_mem (𝕜 := 𝕜) (finsetProj (𝕜 := 𝕜) F₀ x) hk
  · have h0 : x.toFinsupp k = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hk (hx h)
    simpa [h0] using eval_finsetIncl_notMem (𝕜 := 𝕜) (finsetProj (𝕜 := 𝕜) F₀ x) hk

end Algebra

section Topology

variable {𝕜 κ E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- The final locally convex topology on `DirectSumLC 𝕜 κ E` generated by `single k`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (DirectSumLC 𝕜 κ E) :=
  TauCeti.finalLocallyConvexTopology (fun k : κ ↦ (single (𝕜 := 𝕜) k).restrictScalars ℝ)

/-- Definitional characterization of the topology on `DirectSumLC 𝕜 κ E`. -/
theorem topologicalSpace_def :
    (instTopologicalSpace (𝕜 := 𝕜) (κ := κ) (E := E)) =
      TauCeti.finalLocallyConvexTopology (fun k : κ ↦ (single (𝕜 := 𝕜) k).restrictScalars ℝ) :=
  rfl

/-- `DirectSumLC 𝕜 κ E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DirectSumLC 𝕜 κ E) :=
  inferInstanceAs (@IsTopologicalAddGroup (DirectSumLC 𝕜 κ E)
    (TauCeti.finalLocallyConvexTopology (fun k : κ ↦ (single (𝕜 := 𝕜) k).restrictScalars ℝ)) _)

/-- Right uniform structure on `DirectSumLC 𝕜 κ E` compatible with its topology. -/
noncomputable instance instUniformSpace : UniformSpace (DirectSumLC 𝕜 κ E) :=
  IsTopologicalAddGroup.rightUniformSpace (DirectSumLC 𝕜 κ E)

/-- `DirectSumLC 𝕜 κ E` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (DirectSumLC 𝕜 κ E) :=
  @isUniformAddGroup_of_addCommGroup (DirectSumLC 𝕜 κ E) _ instTopologicalSpace
    instIsTopologicalAddGroup

/-- Continuous real scalar multiplication on `DirectSumLC 𝕜 κ E`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (DirectSumLC 𝕜 κ E) :=
  inferInstanceAs (@ContinuousSMul ℝ (DirectSumLC 𝕜 κ E) _ _
    (TauCeti.finalLocallyConvexTopology (fun k : κ ↦ (single (𝕜 := 𝕜) k).restrictScalars ℝ)))

/-- Real local convexity of `DirectSumLC 𝕜 κ E`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (DirectSumLC 𝕜 κ E) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (DirectSumLC 𝕜 κ E) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (fun k : κ ↦ (single (𝕜 := 𝕜) k).restrictScalars ℝ)))

/-- `𝕜`-local convexity of `DirectSumLC 𝕜 κ E`. -/
instance instLocallyConvexSpace : LocallyConvexSpace 𝕜 (DirectSumLC 𝕜 κ E) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (single (𝕜 := 𝕜) (E := E))

/-- Continuous `𝕜`-scalar multiplication on `DirectSumLC 𝕜 κ E`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 E] : ContinuousSMul 𝕜 (DirectSumLC 𝕜 κ E) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (single (𝕜 := 𝕜) (E := E))

/-- `DirectSumLC 𝕜 κ E` is polynormable over `𝕜`. -/
instance instPolynormableSpace [ContinuousSMul 𝕜 E] : PolynormableSpace 𝕜 (DirectSumLC 𝕜 κ E) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (single (𝕜 := 𝕜) (E := E))

/-- Continuous coordinate inclusion `E →L[𝕜] DirectSumLC 𝕜 κ E`. -/
noncomputable def singleCLM (k : κ) : E →L[𝕜] DirectSumLC 𝕜 κ E where
  toLinearMap := single (𝕜 := 𝕜) k
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun j : κ ↦ (single (𝕜 := 𝕜) (E := E) j).restrictScalars ℝ) k

@[simp] theorem singleCLM_apply (k : κ) (v : E) :
    singleCLM (𝕜 := 𝕜) k v = single (𝕜 := 𝕜) k v := rfl

/-- Continuous finite-subproduct inclusion `(F₀ → E) →L[𝕜] DirectSumLC 𝕜 κ E`. -/
noncomputable def finsetInclCLM (F₀ : Finset κ) : (F₀ → E) →L[𝕜] DirectSumLC 𝕜 κ E where
  toLinearMap := finsetIncl (𝕜 := 𝕜) F₀
  cont := by
    have hfun : (finsetIncl (𝕜 := 𝕜) (E := E) F₀).toFun =
        fun v ↦ ∑ k : F₀, singleCLM (𝕜 := 𝕜) k.1 (v k) := funext fun v ↦ finsetIncl_def F₀ v
    rw [hfun]
    exact continuous_finsetSum _ fun k _ ↦ (singleCLM (𝕜 := 𝕜) k.1).continuous.comp
      (continuous_apply k)

@[simp] theorem finsetInclCLM_apply (F₀ : Finset κ) (v : F₀ → E) :
    finsetInclCLM (𝕜 := 𝕜) F₀ v = finsetIncl (𝕜 := 𝕜) F₀ v := rfl

/-- Continuous coordinate projection `DirectSumLC 𝕜 κ E →L[𝕜] E` when `E` is polynormable. -/
noncomputable def evalCLM [PolynormableSpace 𝕜 E] (k : κ) : DirectSumLC 𝕜 κ E →L[𝕜] E where
  toLinearMap := eval (𝕜 := 𝕜) k
  cont := by
    have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
    change @Continuous (DirectSumLC 𝕜 κ E) E
      (TauCeti.finalLocallyConvexTopology
        (fun j : κ ↦ (single (𝕜 := 𝕜) (E := E) j).restrictScalars ℝ)) inferInstance
      (eval (𝕜 := 𝕜) k)
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro j
    by_cases hjk : k = j
    · subst hjk
      have hEq : ((eval (𝕜 := 𝕜) k : DirectSumLC 𝕜 κ E → E) ∘
          (single (𝕜 := 𝕜) k).restrictScalars ℝ) = id := funext fun v ↦ eval_single_same k v
      rw [hEq]; exact continuous_id
    · have hEq : ((eval (𝕜 := 𝕜) k : DirectSumLC 𝕜 κ E → E) ∘
          (single (𝕜 := 𝕜) j).restrictScalars ℝ) = fun _ ↦ 0 :=
        funext fun v ↦ eval_single_of_ne hjk v
      rw [hEq]; exact continuous_const

@[simp] theorem evalCLM_apply [PolynormableSpace 𝕜 E] (k : κ) (x : DirectSumLC 𝕜 κ E) :
    evalCLM (𝕜 := 𝕜) k x = x.toFinsupp k := rfl

/-- Continuous finite-subproduct projection `DirectSumLC 𝕜 κ E →L[𝕜] (F₀ → E)`. -/
noncomputable def finsetProjCLM [PolynormableSpace 𝕜 E] (F₀ : Finset κ) :
    DirectSumLC 𝕜 κ E →L[𝕜] (F₀ → E) where
  toLinearMap := finsetProj (𝕜 := 𝕜) F₀
  cont := continuous_pi fun k ↦ (evalCLM (𝕜 := 𝕜) k.1).continuous

@[simp] theorem finsetProjCLM_apply [PolynormableSpace 𝕜 E] (F₀ : Finset κ)
    (x : DirectSumLC 𝕜 κ E) (k : F₀) : finsetProjCLM (𝕜 := 𝕜) F₀ x k = x.toFinsupp k.1 := rfl

/-- `DirectSumLC 𝕜 κ E` is Hausdorff whenever `E` is Hausdorff and polynormable. -/
instance instT2Space [PolynormableSpace 𝕜 E] [T2Space E] : T2Space (DirectSumLC 𝕜 κ E) :=
  T2Space.of_injective_continuous
    (f := fun x : DirectSumLC 𝕜 κ E ↦ fun k : κ ↦ evalCLM (𝕜 := 𝕜) k x)
    (fun _ _ h ↦ DirectSumLC.ext (Finsupp.ext fun k ↦ congrFun h k))
    (continuous_pi fun k ↦ (evalCLM (𝕜 := 𝕜) k).continuous)

/-- Each finite-subproduct inclusion `finsetInclCLM F₀` is a topological embedding. -/
theorem isEmbedding_finsetInclCLM [PolynormableSpace 𝕜 E] (F₀ : Finset κ) :
    Topology.IsEmbedding (finsetInclCLM (𝕜 := 𝕜) (E := E) F₀) :=
  Function.LeftInverse.isEmbedding (finsetProj_finsetIncl (𝕜 := 𝕜) (E := E) F₀)
    (finsetProjCLM (𝕜 := 𝕜) F₀).continuous (finsetInclCLM (𝕜 := 𝕜) F₀).continuous

/-- Each finite-subproduct inclusion `finsetInclCLM F₀` is a closed topological embedding when `E`
is Hausdorff. -/
theorem isClosedEmbedding_finsetInclCLM [PolynormableSpace 𝕜 E] [T2Space E] (F₀ : Finset κ) :
    Topology.IsClosedEmbedding (finsetInclCLM (𝕜 := 𝕜) (E := E) F₀) := by
  refine ⟨isEmbedding_finsetInclCLM F₀, ?_⟩
  have hrange : Set.range (finsetInclCLM (𝕜 := 𝕜) (E := E) F₀) =
      {x : DirectSumLC 𝕜 κ E |
        finsetInclCLM (𝕜 := 𝕜) F₀ (finsetProjCLM (𝕜 := 𝕜) F₀ x) = x} := by
    ext x; constructor
    · rintro ⟨v, rfl⟩
      exact congrArg (finsetInclCLM (𝕜 := 𝕜) F₀) (finsetProj_finsetIncl F₀ v)
    · intro hx; exact ⟨finsetProjCLM (𝕜 := 𝕜) F₀ x, hx⟩
  rw [hrange]
  exact isClosed_eq ((finsetInclCLM (𝕜 := 𝕜) F₀).continuous.comp
    (finsetProjCLM (𝕜 := 𝕜) F₀).continuous) continuous_id

/-- Each `finsetIncl F₀` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_finsetIncl [PolynormableSpace 𝕜 E] (F₀ : Finset κ) :
    (finsetIncl (𝕜 := 𝕜) (E := E) F₀).IsInjectiveTopologicalHomomorphism :=
  ⟨(finsetInclCLM (𝕜 := 𝕜) F₀).continuous, isEmbedding_finsetInclCLM F₀⟩

/-- The final locally convex topology generated by the finite-subproduct inclusions `finsetIncl F₀`
coincides with the topology of `DirectSumLC 𝕜 κ E`. -/
theorem finalLocallyConvexTopology_finsetIncl_eq :
    TauCeti.finalLocallyConvexTopology
        (fun F₀ : Finset κ ↦ (finsetIncl (𝕜 := 𝕜) (E := E) F₀).restrictScalars ℝ) =
      (inferInstance : TopologicalSpace (DirectSumLC 𝕜 κ E)) := by
  change _ = instTopologicalSpace; rw [topologicalSpace_def]
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ (fun F₀ ↦ ?_) (fun k ↦ ?_)
  · classical
    let a : κ → (F₀ → E) →ₗ[ℝ] E := fun j ↦
      if hj : j ∈ F₀ then LinearMap.proj (R := ℝ) (⟨j, hj⟩ : F₀) else 0
    refine ⟨F₀, a, fun j hj ↦ ?_, ?_⟩
    · simp only [a, hj, ↓reduceDIte]
      exact continuous_apply (⟨j, hj⟩ : F₀)
    · apply LinearMap.ext; intro v
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        finsetIncl_def]
      symm
      calc ∑ j : F₀, single (𝕜 := 𝕜) j.1 (v j) = ∑ j ∈ F₀.attach, single (𝕜 := 𝕜) j.1 (v j) := rfl
        _ = ∑ j ∈ F₀, single (𝕜 := 𝕜) j (a j v) := by
            rw [← Finset.sum_attach F₀]; exact Finset.sum_congr rfl fun j _ ↦ by simp [a, j.2]
  · refine ⟨{({k} : Finset κ)},
      fun _ ↦ { toFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      fun _ _ ↦ continuous_pi fun _ ↦ continuous_id, ?_⟩
    apply LinearMap.ext; intro v
    simp only [Finset.sum_singleton, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.coe_mk, AddHom.coe_mk, finsetIncl_def]
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl

end Topology

section SumSeminorm

variable {𝕜 κ E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Explicit $\ell^1$-sum seminorm `x ↦ ∑ k ∈ x.toFinsupp.support, p k (x.toFinsupp k)` on
`DirectSumLC 𝕜 κ E`. -/
def sumSeminorm (p : κ → Seminorm 𝕜 E) : Seminorm 𝕜 (DirectSumLC 𝕜 κ E) where
  toFun x := ∑ k ∈ x.toFinsupp.support, p k (x.toFinsupp k)
  map_zero' := by simp
  add_le' x y := by
    classical
    let F₀ := x.toFinsupp.support ∪ y.toFinsupp.support
    have h1 : ∑ k ∈ (x + y).toFinsupp.support, p k ((x + y).toFinsupp k) =
        ∑ k ∈ F₀, p k (x.toFinsupp k + y.toFinsupp k) :=
      Finset.sum_subset Finsupp.support_add fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, map_zero]
    have h2 : ∑ k ∈ x.toFinsupp.support, p k (x.toFinsupp k) = ∑ k ∈ F₀, p k (x.toFinsupp k) :=
      Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, map_zero]
    have h3 : ∑ k ∈ y.toFinsupp.support, p k (y.toFinsupp k) = ∑ k ∈ F₀, p k (y.toFinsupp k) :=
      Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, map_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ map_add_le_add (p k) _ _
  neg' x := by simp [Finsupp.support_neg]
  smul' c x := by
    rw [toFinsupp_smul, Finset.sum_subset Finsupp.support_smul fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, map_zero]]
    simp [map_smul_eq_mul, Finset.mul_sum]

@[simp] theorem sumSeminorm_apply (p : κ → Seminorm 𝕜 E) (x : DirectSumLC 𝕜 κ E) :
    sumSeminorm p x = ∑ k ∈ x.toFinsupp.support, p k (x.toFinsupp k) := rfl

/-- Evaluation of `sumSeminorm p x` as a sum over any finset containing the support of `x`. -/
theorem sumSeminorm_eq_sum_of_support_subset (p : κ → Seminorm 𝕜 E) {F₀ : Finset κ}
    {x : DirectSumLC 𝕜 κ E} (hx : x.toFinsupp.support ⊆ F₀) :
    sumSeminorm p x = ∑ k ∈ F₀, p k (x.toFinsupp k) :=
  Finset.sum_subset hx fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, map_zero]

/-- On a single-coordinate element `single k v`, `sumSeminorm p` evaluates to `p k v`. -/
theorem sumSeminorm_single (p : κ → Seminorm 𝕜 E) (k : κ) (v : E) :
    sumSeminorm p (single (𝕜 := 𝕜) k v) = p k v := by
  by_cases hv : v = 0
  · simp [hv]
  · simp [Finsupp.support_single k hv]

/-- Each coordinate seminorm `p k (x.toFinsupp k)` is bounded by `sumSeminorm p x`. -/
theorem le_sumSeminorm_apply (p : κ → Seminorm 𝕜 E) (x : DirectSumLC 𝕜 κ E) (k : κ) :
    p k (x.toFinsupp k) ≤ sumSeminorm p x := by
  by_cases hk : k ∈ x.toFinsupp.support
  · exact Finset.single_le_sum (fun j _ ↦ apply_nonneg (p j) _) hk
  · rw [Finsupp.notMem_support_iff.mp hk, map_zero]; exact apply_nonneg (sumSeminorm p) x

/-- Every seminorm on `DirectSumLC 𝕜 κ E` is dominated by the `sumSeminorm` of its coordinate
pullbacks. -/
theorem le_sumSeminorm_comp_single (q : Seminorm 𝕜 (DirectSumLC 𝕜 κ E)) :
    q ≤ sumSeminorm (fun k ↦ q.comp (single (𝕜 := 𝕜) k)) := fun x ↦ by
  conv_lhs => rw [← sum_single_eval (𝕜 := 𝕜) x]
  exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _

/-- `sumSeminorm p` is continuous whenever each component seminorm `p k` is continuous. -/
theorem continuous_sumSeminorm [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {p : κ → Seminorm 𝕜 E} (hp : ∀ k, Continuous (p k)) :
    Continuous (sumSeminorm p) := by
  change @Continuous (DirectSumLC 𝕜 κ E) ℝ
    (TauCeti.finalLocallyConvexTopology
      (fun k : κ ↦ (single (𝕜 := 𝕜) (E := E) k).restrictScalars ℝ)) _ (sumSeminorm p)
  rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff]
  intro k
  have hcomp : (sumSeminorm p).comp (single (𝕜 := 𝕜) k) = p k := by
    ext v; exact sumSeminorm_single p k v
  rw [hcomp]; exact hp k

/-- The family of continuous `sumSeminorm p` generates the topology of `DirectSumLC 𝕜 κ E`. -/
theorem withSeminorms_directSumLC [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    WithSeminorms
      (fun p : {p : κ → Seminorm 𝕜 E // ∀ k, Continuous (p k)} ↦ sumSeminorm p.1) := by
  refine IsFundamentalSeminormSystem.withSeminorms ⟨fun p ↦ continuous_sumSeminorm p.2,
    fun q hq ↦ ?_⟩
  refine ⟨⟨fun k ↦ q.comp (single (𝕜 := 𝕜) k), fun k ↦ hq.comp (singleCLM k).continuous⟩,
    1, one_pos, ?_⟩
  simpa only [one_smul] using le_sumSeminorm_comp_single q

end SumSeminorm

section StructuralProperties

private lemma exists_continuous_seminorm_ge_of_ne_zero {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E] {v : E} (hv : v ≠ 0)
    (M : ℝ) : ∃ r : Seminorm 𝕜 E, Continuous r ∧ M ≤ r v := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  obtain ⟨U, V, hUo, -, h0U, hvV, hUV⟩ := t2_separation hv.symm
  obtain ⟨r₀, hr₀_cont, hr₀_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp (hUo.mem_nhds h0U)
  have hr₀_ge : 1 ≤ r₀ v := by
    by_contra! hlt
    exact Set.disjoint_left.mp hUV (hr₀_sub (r₀.mem_ball_zero.mpr hlt)) hvV
  let C : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  refine ⟨C • r₀, hr₀_cont.const_smul (C : ℝ), ?_⟩
  change M ≤ (C : ℝ) * r₀ v
  calc M ≤ (C : ℝ) * 1 := by rw [mul_one]; exact le_max_left M 0
    _ ≤ (C : ℝ) * r₀ v := mul_le_mul_of_nonneg_left hr₀_ge C.coe_nonneg

private lemma exists_inj_nat_of_infinite {α : Type*} {S : Set α} (hS : S.Infinite) :
    ∃ k : ℕ → α, Injective k ∧ ∀ n, k n ∈ S :=
  have : Infinite S := hS.to_subtype
  ⟨fun n ↦ (Infinite.natEmbedding S n).1,
    Subtype.val_injective.comp (Infinite.natEmbedding S).injective,
    fun n ↦ (Infinite.natEmbedding S n).2⟩

variable {𝕜 κ E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- **Regularity of locally convex direct sums**: a subset `B` of `DirectSumLC 𝕜 κ E` is von
Neumann bounded if and only if all elements of `B` are supported in a common finite subset `F₀`
and each coordinate image `evalCLM k '' B` (`k ∈ F₀`) is bounded in `E`. -/
theorem isVonNBounded_directSumLC_iff [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    {B : Set (DirectSumLC 𝕜 κ E)} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ F₀ : Finset κ, (∀ x ∈ B, x.toFinsupp.support ⊆ F₀) ∧
        ∀ k ∈ F₀, Bornology.IsVonNBounded 𝕜 (evalCLM (𝕜 := 𝕜) k '' B) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  constructor
  · intro hB
    let S : Set κ := ⋃ x ∈ B, (x.toFinsupp.support : Set κ)
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨k, hk_inj, hkS⟩ := exists_inj_nat_of_infinite hinf
      choose x hxB hxk using fun n ↦
        (by simpa [S] using hkS n : ∃ x ∈ B, k n ∈ x.toFinsupp.support)
      choose r hr_cont hr_ge using fun n ↦
        exists_continuous_seminorm_ge_of_ne_zero (𝕜 := 𝕜)
          (Finsupp.mem_support_iff.mp (hxk n)) (n + 1)
      classical
      let p : κ → Seminorm 𝕜 E := fun j ↦ if h : ∃ n : ℕ, k n = j then r h.choose else 0
      have hp_cont : ∀ j, Continuous (p j) := fun j ↦ by
        dsimp only [p]
        split_ifs with h
        · exact hr_cont h.choose
        · exact continuous_const
      obtain ⟨R, -, hR⟩ := (PolynormableSpace.withSeminorms 𝕜
        (DirectSumLC 𝕜 κ E)).isVonNBounded_iff_seminorm_bounded.1 hB
          ⟨sumSeminorm p, continuous_sumSeminorm hp_cont⟩
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have hpk : p (k n) = r n := by
        have hex : ∃ m : ℕ, k m = k n := ⟨n, rfl⟩
        simp only [p, hex, ↓reduceDIte]; rw [hk_inj hex.choose_spec]
      have hle : (n + 1 : ℝ) ≤ sumSeminorm p (x n) :=
        (hr_ge n).trans (hpk ▸ le_sumSeminorm_apply p (x n) (k n))
      linarith [hR (x n) (hxB n)]
    refine ⟨hS_fin.toFinset, fun x hxB k hk ↦ hS_fin.mem_toFinset.mpr (Set.mem_biUnion hxB hk),
      fun k _ ↦ hB.image (evalCLM (𝕜 := 𝕜) k)⟩
  · rintro ⟨F₀, hsupp, hcoord⟩
    have hproj : Bornology.IsVonNBounded 𝕜 (finsetProjCLM (𝕜 := 𝕜) F₀ '' B) := by
      rw [Bornology.isVonNBounded_pi_iff]
      intro k
      have hEq : Function.eval k '' (finsetProjCLM (𝕜 := 𝕜) F₀ '' B) =
          evalCLM (𝕜 := 𝕜) k.1 '' B := by ext y; simp [Set.mem_image]
      rw [hEq]; exact hcoord k.1 k.2
    have hsub_img : B ⊆ finsetInclCLM (𝕜 := 𝕜) F₀ '' (finsetProjCLM (𝕜 := 𝕜) F₀ '' B) :=
      fun x hxB ↦ ⟨finsetProjCLM (𝕜 := 𝕜) F₀ x, ⟨x, hxB, rfl⟩,
        finsetIncl_finsetProj_of_support_subset (hsupp x hxB)⟩
    exact (hproj.image (finsetInclCLM (𝕜 := 𝕜) F₀)).subset hsub_img

private lemma cauchy_limit_support_finite [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [T2Space E] {ℱ : Filter (DirectSumLC 𝕜 κ E)} (hℱ : Cauchy ℱ)
    (y : κ → E) (hy_tend : ∀ k : κ, Tendsto (evalCLM (𝕜 := 𝕜) k) ℱ (𝓝 (y k))) :
    {k : κ | y k ≠ 0}.Finite := by
  have : ℱ.NeBot := hℱ.1
  by_contra hinf
  obtain ⟨k, hk_inj, hkS⟩ := exists_inj_nat_of_infinite hinf
  choose r hr_cont hr_ge using fun n ↦
    exists_continuous_seminorm_ge_of_ne_zero (𝕜 := 𝕜) (hkS n) 2
  classical
  let p : κ → Seminorm 𝕜 E := fun j ↦ if h : ∃ n : ℕ, k n = j then r h.choose else 0
  have hp_cont : ∀ j, Continuous (p j) := fun j ↦ by
    dsimp only [p]
    split_ifs with h
    · exact hr_cont h.choose
    · exact continuous_const
  let Q := sumSeminorm p
  have hU_mem : {ab : DirectSumLC 𝕜 κ E × DirectSumLC 𝕜 κ E | Q (ab.2 - ab.1) < 1} ∈
      𝓤 (DirectSumLC 𝕜 κ E) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_of_superset
      (Filter.preimage_mem_comap (Q.ball_mem_nhds (continuous_sumSeminorm hp_cont) one_pos))
      fun ab hab ↦ Q.mem_ball_zero.mp hab
  obtain ⟨A, hAℱ, hA_sub⟩ := Filter.mem_prod_self_iff.mp (hℱ.2 hU_mem)
  obtain ⟨x₀, hx₀A⟩ := ℱ.nonempty_of_mem hAℱ
  obtain ⟨n, hn_not⟩ : ∃ n : ℕ, k n ∉ x₀.toFinsupp.support := by
    by_contra! hall
    exact Set.infinite_range_of_injective hk_inj
      (x₀.toFinsupp.support.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
  have hx₀_zero : x₀.toFinsupp (k n) = 0 := Finsupp.notMem_support_iff.mp hn_not
  have hpk : p (k n) = r n := by
    have hex : ∃ m : ℕ, k m = k n := ⟨n, rfl⟩
    simp only [p, hex, ↓reduceDIte]; rw [hk_inj hex.choose_spec]
  have hgt : ∀ᶠ x in ℱ, (1 : ℝ) < r n (evalCLM (𝕜 := 𝕜) (k n) x) :=
    ((hr_cont n).continuousAt.tendsto.comp (hy_tend (k n))).eventually
      (Ioi_mem_nhds (by linarith [hr_ge n]))
  have hlt : ∀ᶠ x in ℱ, Q (x - x₀) < 1 :=
    Filter.eventually_of_mem hAℱ fun x hxA ↦ hA_sub (Set.mk_mem_prod hx₀A hxA)
  obtain ⟨x, hx1, hx2⟩ := (hgt.and hlt).exists
  have hle : r n (evalCLM (𝕜 := 𝕜) (k n) x) ≤ Q (x - x₀) := by
    have hsub : (x - x₀).toFinsupp (k n) = evalCLM (𝕜 := 𝕜) (k n) x := by simp [hx₀_zero]
    rw [← hsub, ← hpk]; exact le_sumSeminorm_apply p (x - x₀) (k n)
  linarith

private lemma cauchy_tendsto_ofSupportFinite [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] {ℱ : Filter (DirectSumLC 𝕜 κ E)} (hℱ : Cauchy ℱ)
    (y : κ → E) (hy_tend : ∀ k : κ, Tendsto (evalCLM (𝕜 := 𝕜) k) ℱ (𝓝 (y k)))
    (hy_fin : {k : κ | y k ≠ 0}.Finite) :
    Tendsto (fun x : DirectSumLC 𝕜 κ E ↦ x - ⟨Finsupp.ofSupportFinite y hy_fin⟩) ℱ (𝓝 0) := by
  have : ℱ.NeBot := hℱ.1
  let y₀ : DirectSumLC 𝕜 κ E := ⟨Finsupp.ofSupportFinite y hy_fin⟩
  rw [(withSeminorms_directSumLC (𝕜 := 𝕜) (κ := κ) (E := E)).tendsto_nhds _ 0]
  intro p ε hε
  let Q := sumSeminorm p.1
  have hp_cont : ∀ k, Continuous (p.1 k) := p.2
  have hU_mem : {ab : DirectSumLC 𝕜 κ E × DirectSumLC 𝕜 κ E | Q (ab.2 - ab.1) < ε / 3} ∈
      𝓤 (DirectSumLC 𝕜 κ E) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_of_superset
      (Filter.preimage_mem_comap (Q.ball_mem_nhds (continuous_sumSeminorm hp_cont) (by positivity)))
      fun ab hab ↦ Q.mem_ball_zero.mp hab
  obtain ⟨A, hAℱ, hA_sub⟩ := Filter.mem_prod_self_iff.mp (hℱ.2 hU_mem)
  obtain ⟨x₀, hx₀A⟩ := ℱ.nonempty_of_mem hAℱ
  classical
  let F₀ : Finset κ := x₀.toFinsupp.support ∪ y₀.toFinsupp.support
  have hfin_ev : ∀ᶠ x in ℱ, ∑ k ∈ F₀, p.1 k (evalCLM (𝕜 := 𝕜) k x - y k) < ε / 3 := by
    have hfin_tend : Tendsto (fun x : DirectSumLC 𝕜 κ E ↦
        ∑ k ∈ F₀, p.1 k (evalCLM (𝕜 := 𝕜) k x - y k)) ℱ (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _k ∈ F₀, (0 : ℝ) by simp]
      refine tendsto_finsetSum F₀ fun k _ ↦ ?_
      have hsub : Tendsto (fun x : DirectSumLC 𝕜 κ E ↦ evalCLM (𝕜 := 𝕜) k x - y k) ℱ (𝓝 0) := by
        simpa only [sub_self] using (hy_tend k).sub (tendsto_const_nhds (x := y k))
      simpa only [Function.comp_def, map_zero] using (hp_cont k).continuousAt.tendsto.comp hsub
    exact hfin_tend.eventually (gt_mem_nhds (by positivity))
  have hA_ev : ∀ᶠ x in ℱ, Q (x - x₀) < ε / 3 :=
    Filter.eventually_of_mem hAℱ fun x hxA ↦ hA_sub (Set.mk_mem_prod hx₀A hxA)
  refine (hfin_ev.and hA_ev).mono fun x ⟨hxfin, hxA⟩ ↦ ?_
  change Q (x - y₀ - 0) < ε
  rw [sub_zero]
  let G := F₀ ∪ (x - y₀).toFinsupp.support
  have hQ_eq : Q (x - y₀) = ∑ k ∈ F₀, p.1 k ((x - y₀).toFinsupp k) +
      ∑ k ∈ G \ F₀, p.1 k ((x - y₀).toFinsupp k) := by
    rw [sumSeminorm_eq_sum_of_support_subset p.1 Finset.subset_union_right,
      ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset Finset.subset_union_left]
  have h1_eq : ∑ k ∈ F₀, p.1 k ((x - y₀).toFinsupp k) =
      ∑ k ∈ F₀, p.1 k (evalCLM (𝕜 := 𝕜) k x - y k) :=
    Finset.sum_congr rfl fun k _ ↦ rfl
  have h2_le : ∑ k ∈ G \ F₀, p.1 k ((x - y₀).toFinsupp k) ≤ Q (x - x₀) := by
    have h2_eq : ∑ k ∈ G \ F₀, p.1 k ((x - y₀).toFinsupp k) =
        ∑ k ∈ G \ F₀, p.1 k ((x - x₀).toFinsupp k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkF₀ : k ∉ F₀ := (Finset.mem_sdiff.mp hk).2
      have hkx₀ : x₀.toFinsupp k = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hkF₀ (Finset.mem_union_left _ h)
      have hky₀ : y₀.toFinsupp k = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hkF₀ (Finset.mem_union_right _ h)
      simp [hkx₀, hky₀]
    rw [h2_eq, sumSeminorm_eq_sum_of_support_subset p.1
      (F₀ := (G \ F₀) ∪ (x - x₀).toFinsupp.support) Finset.subset_union_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun k _ _ ↦ apply_nonneg (p.1 k) _
  linarith

/-- Completeness of `DirectSumLC 𝕜 κ E` when `E` is complete, Hausdorff, and polynormable. -/
instance instCompleteSpace [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace 𝕜 E]
    [T2Space E] [CompleteSpace E] : CompleteSpace (DirectSumLC 𝕜 κ E) := by
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  choose y hy using fun k : κ ↦ CompleteSpace.complete (hℱ.map
    (uniformContinuous_of_continuousAt_zero (evalCLM (𝕜 := 𝕜) k).toLinearMap.toAddMonoidHom
      (evalCLM (𝕜 := 𝕜) k).continuous.continuousAt))
  have hy_tend : ∀ k : κ, Tendsto (evalCLM (𝕜 := 𝕜) k) ℱ (𝓝 (y k)) := hy
  have hy_fin : {k : κ | y k ≠ 0}.Finite := cauchy_limit_support_finite hℱ y hy_tend
  let y₀ : DirectSumLC 𝕜 κ E := ⟨Finsupp.ofSupportFinite y hy_fin⟩
  refine ⟨y₀, ?_⟩
  have hsub_tend := cauchy_tendsto_ofSupportFinite hℱ y hy_tend hy_fin
  have hadd := hsub_tend.add (tendsto_const_nhds (x := y₀))
  have hid : Tendsto (fun x : DirectSumLC 𝕜 κ E ↦ x) ℱ (𝓝 y₀) := by
    simpa only [y₀, zero_add, sub_add_cancel] using hadd
  exact hid

/-- `DirectSumLC 𝕜 κ E` is barrelled whenever `E` is barrelled. -/
instance instBarrelledSpace [TopologicalSpace E] [IsTopologicalAddGroup E] [BarrelledSpace 𝕜 E] :
    BarrelledSpace 𝕜 (DirectSumLC 𝕜 κ E) where
  continuous_of_lowerSemicontinuous p hp := by
    change @Continuous (DirectSumLC 𝕜 κ E) ℝ
      (TauCeti.finalLocallyConvexTopology
        (fun k : κ ↦ (single (𝕜 := 𝕜) (E := E) k).restrictScalars ℝ)) _ p
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff]
    intro k
    exact Seminorm.continuous_of_lowerSemicontinuous (p.comp (single (𝕜 := 𝕜) k))
      (hp.comp (singleCLM (𝕜 := 𝕜) k).continuous)

/-- `DirectSumLC 𝕜 κ E` is a Montel space whenever `E` is Hausdorff, polynormable, and Montel. -/
instance instMontelSpace [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
    [MontelSpace 𝕜 E] : MontelSpace 𝕜 (DirectSumLC 𝕜 κ E) where
  heine_borel B hB_closed hB_bdd := by
    have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    obtain ⟨F₀, hsupp, hcoord⟩ := isVonNBounded_directSumLC_iff.mp hB_bdd
    let K : F₀ → Set E := fun k ↦ closure (evalCLM (𝕜 := 𝕜) k.1 '' B)
    have hK_comp : ∀ k : F₀, IsCompact (K k) := fun k ↦
      MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure
        (hcoord k.1 k.2).closure
    refine ((isCompact_univ_pi hK_comp).image
        (finsetInclCLM (𝕜 := 𝕜) F₀).continuous).of_isClosed_subset hB_closed fun x hxB ↦
      ⟨finsetProjCLM (𝕜 := 𝕜) F₀ x, fun k _ ↦ subset_closure ⟨x, hxB, rfl⟩,
        finsetIncl_finsetProj_of_support_subset (hsupp x hxB)⟩

/-- Every countable locally convex direct sum of nuclear polynormable spaces is nuclear. -/
instance instIsNuclearSpace [Countable κ] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [hN : IsNuclearSpace 𝕜 E] : IsNuclearSpace 𝕜 (DirectSumLC 𝕜 κ E) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  refine ⟨fun p hp ↦ ?_⟩
  by_cases hE : IsEmpty κ
  · refine ⟨p, hp, le_rfl, ?_⟩
    have : Subsingleton (DirectSumLC 𝕜 κ E) :=
      ⟨fun _ _ ↦ DirectSumLC.ext (Finsupp.ext fun k ↦ (hE.false k).elim)⟩
    have hzero : Seminorm.localLinkingOfLe (le_refl p) = 0 := by
      ext z
      induction z using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (Seminorm.localLinkingOfLe _).continuous continuous_const
      | ih x => rw [Subsingleton.elim x 0]; simp
    rw [hzero]; exact Submodule.zero_mem _
  · obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat κ
    let pk : κ → Seminorm 𝕜 E := fun k ↦ p.comp (single (𝕜 := 𝕜) k)
    choose q hq_cont hpq hnuc using fun k ↦
      hN.exists_le_mem_nuclearOperators (pk k) (hp.comp (singleCLM (𝕜 := 𝕜) k).continuous)
    choose a u y ha_sum hu_le hy_le hhasSum using fun k ↦
      TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.mp (hnuc k)
    let c : κ → ℝ≥0 := fun k ↦ ⟨max 1 ((2 : ℝ) ^ (e k + 1) * (∑' m, ‖a k m‖ + 1)), by positivity⟩
    have hc_pos : ∀ k, (0 : ℝ) < c k := fun k ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
    let Q : Seminorm 𝕜 (DirectSumLC 𝕜 κ E) := sumSeminorm (fun k ↦ c k • q k)
    have hQ_cont : Continuous Q := continuous_sumSeminorm fun k ↦ (hq_cont k).const_smul (c k : ℝ)
    have hpQ : p ≤ Q := fun x ↦ (le_sumSeminorm_comp_single p x).trans
      (Finset.sum_le_sum fun k _ ↦ by
        change pk k (x.toFinsupp k) ≤ (c k : ℝ) * q k (x.toFinsupp k)
        have hc1 : (1 : ℝ) ≤ (c k : ℝ) := le_max_left 1 _
        exact (hpq k (x.toFinsupp k)).trans
          (by simpa [one_mul] using mul_le_mul_of_nonneg_right hc1 (apply_nonneg (q k) _)))
    refine ⟨Q, hQ_cont, hpQ, ?_⟩
    let π : ∀ k, Q.LocalCompletion →L[𝕜] (q k).LocalCompletion := fun k ↦
      Q.localCompletionLift ((q k).toLocalCompletion.comp (eval (𝕜 := 𝕜) k)) (c k : ℝ)⁻¹ fun x ↦ by
        rw [LinearMap.comp_apply, eval_apply, Seminorm.norm_toLocalCompletion]
        have hle : (c k : ℝ) * q k (x.toFinsupp k) ≤ Q x :=
          le_sumSeminorm_apply (fun j ↦ c j • q j) x k
        calc q k (x.toFinsupp k) = (c k : ℝ)⁻¹ * ((c k : ℝ) * q k (x.toFinsupp k)) := by
              rw [inv_mul_cancel_left₀ (hc_pos k).ne']
          _ ≤ (c k : ℝ)⁻¹ * Q x := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hc_pos k).le)
    let ι : ∀ k, (pk k).LocalCompletion →L[𝕜] p.LocalCompletion := fun k ↦
      (pk k).localCompletionLift (p.toLocalCompletion.comp (single (𝕜 := 𝕜) k)) 1 fun v ↦ by
        simp [pk]
    classical
    let A : ℕ → 𝕜 := fun n ↦
      if h : ∃ k : κ, e k = n.unpair.1 then ((c h.choose : ℝ)⁻¹ : 𝕜) * a h.choose n.unpair.2 else 0
    let U : ℕ → StrongDual 𝕜 Q.LocalCompletion := fun n ↦
      if h : ∃ k : κ, e k = n.unpair.1 then
        ((c h.choose : ℝ) : 𝕜) • (u h.choose n.unpair.2).comp (π h.choose)
      else 0
    let Y : ℕ → p.LocalCompletion := fun n ↦
      if h : ∃ k : κ, e k = n.unpair.1 then ι h.choose (y h.choose n.unpair.2) else 0
    have hunpair_pair : ∀ (i m : ℕ), Nat.unpair (Nat.pairEquiv (i, m)) = (i, m) :=
      fun i m ↦ Nat.unpair_pair i m
    have hA_pair : ∀ (i m : ℕ) (hi : ∃ k : κ, e k = i),
        A (Nat.pairEquiv (i, m)) = ((c hi.choose : ℝ)⁻¹ : 𝕜) * a hi.choose m := fun i m hi ↦ by
      dsimp only [A]; rw [hunpair_pair]; simp [hi]
    have hA_none : ∀ (i m : ℕ), ¬ (∃ k : κ, e k = i) → A (Nat.pairEquiv (i, m)) = 0 :=
      fun i m hi ↦ by dsimp only [A]; rw [hunpair_pair]; simp [hi]
    have hA_norm : ∀ (i m : ℕ) (hi : ∃ k : κ, e k = i),
        ‖A (Nat.pairEquiv (i, m))‖ = (c hi.choose : ℝ)⁻¹ * ‖a hi.choose m‖ := fun i m hi ↦ by
      rw [hA_pair i m hi, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (hc_pos hi.choose)]
    have hA_sum : Summable (fun n ↦ ‖A n‖) := by
      rw [← Nat.pairEquiv.summable_iff]
      refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : ∃ k : κ, e k = i
        · simp_rw [hA_norm i _ hi]; exact (ha_sum hi.choose).mul_left _
        · simp_rw [hA_none i _ hi, norm_zero]; exact summable_zero
      · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
          (fun i ↦ ?_) summable_geometric_two
        by_cases hi : ∃ k : κ, e k = i
        · let k := hi.choose
          simp_rw [hA_norm i _ hi]; rw [tsum_mul_left]
          have hsum_nn : 0 ≤ ∑' m, ‖a k m‖ := tsum_nonneg fun _ ↦ norm_nonneg _
          have hden : (2 : ℝ) ^ (i + 1) * (∑' m, ‖a k m‖ + 1) ≤ c k :=
            hi.choose_spec ▸ le_max_right (1 : ℝ) _
          have hnum : ∑' m, ‖a k m‖ ≤ ∑' m, ‖a k m‖ + 1 := by linarith
          calc (c k : ℝ)⁻¹ * ∑' m, ‖a k m‖
              ≤ ((2 : ℝ) ^ (i + 1) * (∑' m, ‖a k m‖ + 1))⁻¹ * (∑' m, ‖a k m‖ + 1) := by gcongr
            _ = ((1 : ℝ) / 2) ^ (i + 1) := by
                rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_div, inv_pow]
            _ ≤ ((1 : ℝ) / 2) ^ i := by
                rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
        · simp_rw [hA_none i _ hi, norm_zero]; rw [tsum_zero]; positivity
    have hU_le : ∀ n, ‖U n‖ ≤ 1 := fun n ↦ by
      dsimp only [U]
      split_ifs with h
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        rw [one_mul, smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
          RCLike.norm_ofReal, abs_of_pos (hc_pos h.choose)]
        calc (c h.choose : ℝ) * ‖u h.choose n.unpair.2 (π h.choose z)‖
            ≤ (c h.choose : ℝ) * (‖u h.choose n.unpair.2‖ * ‖π h.choose z‖) := by
              gcongr; exact (u h.choose n.unpair.2).le_opNorm _
          _ ≤ (c h.choose : ℝ) * (1 * ((c h.choose : ℝ)⁻¹ * ‖z‖)) := by
              gcongr; exacts [hu_le h.choose _, Q.norm_localCompletionLift_apply_le _ _ _ z]
          _ = ‖z‖ := by rw [one_mul, ← mul_assoc, mul_inv_cancel₀ (hc_pos h.choose).ne', one_mul]
      · simp
    have hY_le : ∀ n, ‖Y n‖ ≤ 1 := fun n ↦ by
      dsimp only [Y]; split_ifs with h
      · exact ((pk h.choose).norm_localCompletionLift_apply_le _ _ _ _).trans
          (by simpa using hy_le h.choose n.unpair.2)
      · simp
    rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum]
    refine ⟨A, U, Y, hA_sum, hU_le, hY_le, ?_⟩
    have hOp_sum : Summable (fun n ↦ (A n • U n).smulRight (Y n)) := by
      refine Summable.of_norm (hA_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, norm_smul, norm_smul]
      calc ‖A n‖ * ‖U n z‖ * ‖Y n‖
          ≤ ‖A n‖ * (‖U n‖ * ‖z‖) * 1 := by gcongr; exacts [(U n).le_opNorm z, hY_le n]
        _ ≤ ‖A n‖ * (1 * ‖z‖) * 1 := by gcongr; exact hU_le n
        _ = ‖A n‖ * ‖z‖ := by ring
    let T : Q.LocalCompletion →L[𝕜] p.LocalCompletion := ∑' n, (A n • U n).smulRight (Y n)
    have hT_hasSum : ∀ z, HasSum (fun n ↦ A n • U n z • Y n) (T z) := fun z ↦
      (hOp_sum.hasSum.map (ContinuousLinearMap.apply 𝕜 p.LocalCompletion z)
        (ContinuousLinearMap.apply 𝕜 p.LocalCompletion z).continuous).congr_fun fun n ↦ by
          simp [smul_smul]
    have hT_eq : T = Seminorm.localLinkingOfLe hpQ := by
      ext z
      induction z using Q.localCompletionInduction with
      | hclosed => exact isClosed_eq T.continuous (Seminorm.localLinkingOfLe hpQ).continuous
      | ih x =>
        rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
        conv_lhs => rw [← sum_single_eval (𝕜 := 𝕜) x]
        conv_rhs => rw [← sum_single_eval (𝕜 := 𝕜) x]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let v := eval (𝕜 := 𝕜) k x
        let g : ℕ × ℕ → p.LocalCompletion := fun nm ↦
          A (Nat.pairEquiv nm) • U (Nat.pairEquiv nm) (Q.toLocalCompletion (single (𝕜 := 𝕜) k v)) •
            Y (Nat.pairEquiv nm)
        have hterm : HasSum (fun n ↦ A n • U n (Q.toLocalCompletion (single (𝕜 := 𝕜) k v)) • Y n)
            (p.toLocalCompletion (single (𝕜 := 𝕜) k v)) := by
          rw [← Nat.pairEquiv.hasSum_iff]
          change HasSum g (p.toLocalCompletion (single (𝕜 := 𝕜) k v))
          have hslice : HasSum (fun m ↦ ι k (a k m • u k m ((q k).toLocalCompletion v) • y k m))
              (p.toLocalCompletion (single (𝕜 := 𝕜) k v)) := by
            simpa [ι, Function.comp_def] using
              (hhasSum k ((q k).toLocalCompletion v)).map (ι k) (ι k).continuous
          have hsupp : Function.support g ⊆ Set.range (fun m : ℕ ↦ (e k, m)) := by
            rintro ⟨i, m⟩ hne
            by_cases hi : ∃ j : κ, e j = i
            · have hj_eq : hi.choose = k := by
                by_contra hne_jk; apply hne
                have hU0 : U (Nat.pairEquiv (i, m)) (Q.toLocalCompletion (single (𝕜 := 𝕜) k v)) =
                    0 := by
                  dsimp only [U]; rw [hunpair_pair]
                  simp only [hi, ↓reduceDIte, smul_apply, ContinuousLinearMap.comp_apply, π,
                    Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply]
                  rw [eval_single_of_ne hne_jk, map_zero, map_zero, smul_zero]
                change A _ • U _ _ • Y _ = 0; rw [hU0, zero_smul, smul_zero]
              exact ⟨m, Prod.ext (hj_eq ▸ hi.choose_spec) rfl⟩
            · exfalso; apply hne; change A (Nat.pairEquiv (i, m)) • _ = 0
              rw [hA_none i m hi, zero_smul]
          rw [← hasSum_subtype_iff_of_support_subset hsupp]
          let φ : ℕ ≃ Set.range (fun m : ℕ ↦ (e k, m)) :=
            Equiv.ofBijective (fun m ↦ ⟨(e k, m), ⟨m, rfl⟩⟩)
              ⟨fun _ _ h ↦ congrArg (fun z ↦ z.1.2) h, fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩
          rw [← φ.hasSum_iff]
          refine hslice.congr_fun fun m ↦ ?_
          have hex : ∃ j : κ, e j = e k := ⟨k, rfl⟩
          have hch : hex.choose = k := he_inj hex.choose_spec
          have hA_eq : A (Nat.pairEquiv (e k, m)) = ((c k : ℝ)⁻¹ : 𝕜) * a k m := by
            rw [hA_pair (e k) m hex, hch]
          have hU_eq : U (Nat.pairEquiv (e k, m)) (Q.toLocalCompletion (single (𝕜 := 𝕜) k v)) =
              ((c k : ℝ) : 𝕜) * u k m ((q k).toLocalCompletion v) := by
            dsimp only [U]; rw [hunpair_pair]; simp only [hex, ↓reduceDIte]
            have hgen : ∀ (k' : κ) (_ : k' = k),
                (((c k' : ℝ) : 𝕜) • (u k' m).comp (π k'))
                  (Q.toLocalCompletion (single (𝕜 := 𝕜) k v)) =
                ((c k : ℝ) : 𝕜) * u k m ((q k).toLocalCompletion v) := by
              rintro _ rfl
              rw [smul_apply, ContinuousLinearMap.comp_apply,
                Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply,
                eval_single_same, smul_eq_mul]
            exact hgen hex.choose hch
          have hY_eq : Y (Nat.pairEquiv (e k, m)) = ι k (y k m) := by
            dsimp only [Y]; rw [hunpair_pair]; simp only [hex, ↓reduceDIte]
            have hgen : ∀ (k' : κ) (_ : k' = k), ι k' (y k' m) = ι k (y k m) := by
              rintro _ rfl; rfl
            exact hgen hex.choose hch
          change g (e k, m) = ι k (a k m • u k m ((q k).toLocalCompletion v) • y k m)
          dsimp only [g]; rw [hA_eq, hU_eq, hY_eq, map_smul, map_smul, smul_smul, smul_smul]
          congr 1
          calc ((c k : ℝ)⁻¹ : 𝕜) * a k m * (((c k : ℝ) : 𝕜) * u k m ((q k).toLocalCompletion v))
              = (((c k : ℝ)⁻¹ * (c k : ℝ) : ℝ) : 𝕜) *
                  (a k m * u k m ((q k).toLocalCompletion v)) := by push_cast; ring
            _ = a k m * u k m ((q k).toLocalCompletion v) := by
                rw [inv_mul_cancel₀ (hc_pos k).ne', RCLike.ofReal_one, one_mul]
        exact (hT_hasSum (Q.toLocalCompletion (single (𝕜 := 𝕜) k v))).unique hterm
    intro z; rw [← hT_eq]; exact hT_hasSum z

/-- **Strong dual of a locally convex direct sum**:
`StrongDual 𝕜 (DirectSumLC 𝕜 κ E) ≃L[𝕜] (κ → StrongDual 𝕜 E)` via coordinate restriction
`φ ↦ fun k ↦ φ.comp (singleCLM k)`. -/
noncomputable def strongDualDirectSumCLE [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E] :
    StrongDual 𝕜 (DirectSumLC 𝕜 κ E) ≃L[𝕜] (κ → StrongDual 𝕜 E) := by
  have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  let fwd : StrongDual 𝕜 (DirectSumLC 𝕜 κ E) →ₗ[𝕜] (∀ k : κ, StrongDual 𝕜 E) :=
    { toFun := fun φ k ↦ φ.comp (singleCLM (𝕜 := 𝕜) k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invFun : (∀ k : κ, StrongDual 𝕜 E) → StrongDual 𝕜 (DirectSumLC 𝕜 κ E) := fun ψ ↦
    { toLinearMap := (Finsupp.lsum 𝕜 fun k ↦ (ψ k).toLinearMap).comp equiv.toLinearMap
      cont := by
        let g : DirectSumLC 𝕜 κ E →ₗ[𝕜] 𝕜 :=
          (Finsupp.lsum 𝕜 fun k ↦ (ψ k).toLinearMap).comp equiv.toLinearMap
        change @Continuous (DirectSumLC 𝕜 κ E) 𝕜
          (TauCeti.finalLocallyConvexTopology
            (fun k : κ ↦ (single (𝕜 := 𝕜) (E := E) k).restrictScalars ℝ)) inferInstance g
        rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
        intro k
        have hEq : (g ∘ (single (𝕜 := 𝕜) k).restrictScalars ℝ) = ψ k := by ext v; simp [g]
        rw [hEq]; exact (ψ k).continuous }
  let inv : (∀ k : κ, StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 (DirectSumLC 𝕜 κ E) :=
    { toFun := invFun
      map_add' := fun _ _ ↦ by ext x; simp [invFun, Finsupp.sum, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; simp [invFun, Finsupp.sum, Finset.mul_sum] }
  let fwdCLM : StrongDual 𝕜 (DirectSumLC 𝕜 κ E) →L[𝕜] (∀ k : κ, StrongDual 𝕜 E) :=
    { toLinearMap := fwd
      cont := continuous_pi fun k ↦
        (ContinuousLinearMap.precomp 𝕜 (singleCLM (𝕜 := 𝕜) k)).continuous }
  let invCLM : (∀ k : κ, StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (DirectSumLC 𝕜 κ E) :=
    { toLinearMap := inv
      cont := by
        classical
        refine continuous_of_continuousAt_zero inv ?_
        rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
        rintro ⟨B, U⟩ ⟨hB, hU⟩
        obtain ⟨F₀, hsupp, hcoord⟩ := isVonNBounded_directSumLC_iff.mp hB
        obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
        let δ : ℝ := ε / (F₀.card + 1)
        have hδ : 0 < δ := by positivity
        let Sset : κ → Set (StrongDual 𝕜 E) := fun k ↦
          if k ∈ F₀ then
            {f : StrongDual 𝕜 E | ∀ v ∈ evalCLM (𝕜 := 𝕜) k '' B, f v ∈ Metric.ball (0 : 𝕜) δ}
          else Set.univ
        let W : Set (∀ k : κ, StrongDual 𝕜 E) := Set.pi (F₀ : Set κ) Sset
        have hW : W ∈ 𝓝 (0 : ∀ k : κ, StrongDual 𝕜 E) := by
          rw [nhds_pi]
          refine Filter.mem_pi.mpr ⟨F₀, F₀.finite_toSet, Sset, fun k ↦ ?_, Subset.rfl⟩
          dsimp only [Sset]; split_ifs with hk
          · exact ContinuousLinearMap.hasBasis_nhds_zero.mem_of_mem
              (i := (evalCLM (𝕜 := 𝕜) k '' B, Metric.ball (0 : 𝕜) δ))
              ⟨hcoord k hk, Metric.ball_mem_nhds (0 : 𝕜) hδ⟩
          · exact Filter.univ_mem
        refine Filter.mem_of_superset hW fun ψ hψ x hxB ↦ hεU ?_
        rw [Metric.mem_ball, dist_zero_right]
        have hsum_eq : inv ψ x = ∑ k ∈ F₀, ψ k (evalCLM (𝕜 := 𝕜) k x) := by
          change ∑ k ∈ x.toFinsupp.support, ψ k (x.toFinsupp k) = _
          exact Finset.sum_subset (hsupp x hxB) fun k _ hk ↦ by
            rw [Finsupp.notMem_support_iff.mp hk, map_zero]
        rw [hsum_eq]
        calc ‖∑ k ∈ F₀, ψ k (evalCLM (𝕜 := 𝕜) k x)‖
            ≤ ∑ k ∈ F₀, ‖ψ k (evalCLM (𝕜 := 𝕜) k x)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ F₀, δ := Finset.sum_le_sum fun k hk ↦ by
              have hmem := hψ k hk
              simp only [Sset, hk, ↓reduceIte, Set.mem_ofPred_eq] at hmem
              have hb := hmem (evalCLM (𝕜 := 𝕜) k x) ⟨x, hxB, rfl⟩
              rw [Metric.mem_ball, dist_zero_right] at hb; exact hb.le
          _ = (F₀.card : ℝ) * δ := by simp
          _ < ε := by
              dsimp only [δ]
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < F₀.card + 1)]; nlinarith }
  exact ContinuousLinearEquiv.equivOfInverse fwdCLM invCLM
    (fun φ ↦ by
      ext x
      conv_rhs => rw [← sum_single_eval (𝕜 := 𝕜) x]
      rw [map_sum]
      change (Finsupp.lsum 𝕜 fun k ↦ (φ.comp (singleCLM (𝕜 := 𝕜) k)).toLinearMap) x.toFinsupp = _
      simp [Finsupp.lsum, Finsupp.sum])
    (fun ψ ↦ by
      ext k v
      change (Finsupp.lsum 𝕜 fun j ↦ (ψ j).toLinearMap) (Finsupp.single k v) = ψ k v
      simp)

@[simp] theorem strongDualDirectSumCLE_apply [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [T2Space E] (φ : StrongDual 𝕜 (DirectSumLC 𝕜 κ E)) (k : κ) :
    strongDualDirectSumCLE φ k = φ.comp (singleCLM (𝕜 := 𝕜) k) := by ext v; rfl

@[simp] theorem strongDualDirectSumCLE_symm_apply_single [TopologicalSpace E]
    [PolynormableSpace 𝕜 E] [T2Space E] (ψ : ∀ _ : κ, StrongDual 𝕜 E) (k : κ) (v : E) :
    strongDualDirectSumCLE.symm ψ (single (𝕜 := 𝕜) k v) = ψ k v := by
  have h := DFunLike.congr_fun (congrFun (strongDualDirectSumCLE.apply_symm_apply ψ) k) v
  simpa using h

end StructuralProperties

end DirectSumLC

end NumberField.AdelicSchwartz
