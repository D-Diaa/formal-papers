/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import Mathlib.Analysis.LocallyConvex.StrongTopology

/-!
# Topological Exactness of Double Quotients and Induced Quotient Isomorphisms

This module develops reusable locally convex quotient infrastructure for nested submodules
$M \le N$ of a locally convex space $E$ with a directed generating family of seminorms:

1. **Double-quotient inclusion and topological exactness**:
   `quotientSubmoduleIncl` ($N / (M \cap N) \hookrightarrow E / M$) is injective with image
   `ker (Submodule.mapQ M N LinearMap.id hMN)`, pulls back every quotient seminorm identically to
   the restricted quotient seminorm (`seminorm_quotient_comp_quotientSubmoduleIncl`), and is an
   injective topological homomorphism (`quotientSubmoduleIncl_isInducing`,
   `quotientSubmoduleIncl_isInjectiveTopologicalHomomorphism`).
2. **Induced quotient topological isomorphism from a range equivalence**:
   given a continuous linear endomorphism $T : E \to E$ with a topological isomorphism
   $e_T : E \simeq_L \mathrm{range}(T)$ compatible with $T$, `quotientCLEOfRangeEquiv` builds
   the canonical continuous linear equivalence
   $(\mathrm{range}(T) / (T(K) \cap \mathrm{range}(T))) \simeq_L (E / K)$ together with its
   dual-transpose equivalence on strong duals.

## Main declarations

- `PeriodicSchauder.quotientSubmoduleIncl`,
  `PeriodicSchauder.quotientSubmoduleIncl_mkQ`,
  `PeriodicSchauder.quotientSubmoduleIncl_injective`,
  `PeriodicSchauder.range_quotientSubmoduleIncl_eq_ker`,
  `PeriodicSchauder.seminorm_quotient_comp_quotientSubmoduleIncl`,
  `PeriodicSchauder.quotientSubmoduleIncl_isInducing`,
  `PeriodicSchauder.quotientSubmoduleIncl_isInjectiveTopologicalHomomorphism`,
  `PeriodicSchauder.quotientCLEOfRangeEquiv`,
  `PeriodicSchauder.quotientCLEOfRangeEquiv_apply_mk`,
  `PeriodicSchauder.quotientCLEOfRangeEquiv_symm_apply_mk`,
  `PeriodicSchauder.strongDualEquivOfCLE`

## Source correspondence

- General locally convex double-quotient exactness and quotient isomorphism lemmas supporting
  periodic Schauder decompositions with multiplicity (Section 4.6.1, equations
  (4.6.1.29)–(4.6.1.30)).
-/

@[expose] public section

open Filter Function Set Topology

namespace PeriodicSchauder

section DoubleQuotient

section Algebraic

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Canonical `𝕜`-linear inclusion `N ⧸ M.comap N.subtype →ₗ[𝕜] E ⧸ M` for submodules `M, N ≤ E`. -/
def quotientSubmoduleIncl (M N : Submodule 𝕜 E) :
    (N ⧸ M.comap N.subtype) →ₗ[𝕜] (E ⧸ M) :=
  (M.comap N.subtype).liftQ (M.mkQ.comp N.subtype) fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx

@[simp, grind =]
theorem quotientSubmoduleIncl_mk (M N : Submodule 𝕜 E) (x : N) :
    quotientSubmoduleIncl M N (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : E) := rfl

theorem quotientSubmoduleIncl_mkQ (M N : Submodule 𝕜 E) (x : N) :
    quotientSubmoduleIncl M N ((M.comap N.subtype).mkQ x) = M.mkQ (x : E) := rfl

/-- The canonical double-quotient inclusion `N / (M ∩ N) → E / M` is injective. -/
theorem quotientSubmoduleIncl_injective (M N : Submodule 𝕜 E) :
    Injective (quotientSubmoduleIncl M N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := (M.comap N.subtype).mkQ_surjective q
  rw [LinearMap.mem_ker, quotientSubmoduleIncl_mkQ, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero (M.comap N.subtype)).mpr hq

/-- Exactness in the middle: for `M ≤ N`, `range (quotientSubmoduleIncl M N)` equals
`ker (Submodule.mapQ M N LinearMap.id hMN)`. -/
theorem range_quotientSubmoduleIncl_eq_ker (M N : Submodule 𝕜 E) (hMN : M ≤ N) :
    LinearMap.range (quotientSubmoduleIncl M N) =
      LinearMap.ker (Submodule.mapQ M N LinearMap.id hMN) := by
  ext q
  obtain ⟨x, rfl⟩ := M.mkQ_surjective q
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mapQ_apply, LinearMap.id_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨y, rfl⟩ := (M.comap N.subtype).mkQ_surjective q'
    rw [quotientSubmoduleIncl_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq'
    have hxy : x = (y : E) - ((y : E) - x) := by abel
    rw [hxy]
    exact N.sub_mem y.2 (hMN hq')
  · intro hx
    exact ⟨(M.comap N.subtype).mkQ ⟨x, hx⟩, rfl⟩

end Algebraic

section SeminormQuotient

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Pullback of a quotient seminorm along `quotientSubmoduleIncl M N` coincides identically
with the quotient of the restricted seminorm `p.comp N.subtype` modulo `M.comap N.subtype`
whenever `M ≤ N`. -/
theorem seminorm_quotient_comp_quotientSubmoduleIncl (p : Seminorm 𝕜 E)
    (M N : Submodule 𝕜 E) (hMN : M ≤ N) :
    (p.quotient M).comp (quotientSubmoduleIncl M N) =
      (p.comp N.subtype).quotient (M.comap N.subtype) := by
  ext q
  obtain ⟨x, rfl⟩ := (M.comap N.subtype).mkQ_surjective q
  rw [Seminorm.comp_apply, quotientSubmoduleIncl_mkQ, Seminorm.quotient_mkQ_eq_sInf,
    Seminorm.quotient_mkQ_eq_sInf]
  congr 1
  ext r
  constructor
  · rintro ⟨y, hyM, rfl⟩
    exact ⟨⟨y, hMN hyM⟩, hyM, rfl⟩
  · rintro ⟨y, hyM, rfl⟩
    exact ⟨y.1, hyM, rfl⟩

end SeminormQuotient

section TopologicalExactness

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- For a directed generating seminorm family on `E` and `M ≤ N`, the canonical inclusion
`N ⧸ M.comap N.subtype → E ⧸ M` induces the quotient topology on `N ⧸ M.comap N.subtype`. -/
theorem quotientSubmoduleIncl_isInducing [Nonempty ι] {f : SeminormFamily 𝕜 E ι}
    (hf : WithSeminorms f) (hdir : Directed (· ≤ ·) f) (M N : Submodule 𝕜 E) (hMN : M ≤ N) :
    Topology.IsInducing (quotientSubmoduleIncl M N) := by
  have hQ_E : WithSeminorms (fun i ↦ (f i).quotient M) := hf.quotient hdir M
  have hN : WithSeminorms (fun i ↦ (f i).comp N.subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms (f := N.subtype) hf
  have hdirN : Directed (· ≤ ·) (fun i ↦ (f i).comp N.subtype) := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, fun x ↦ hik x.1, fun x ↦ hjk x.1⟩
  have hQ_N : WithSeminorms (fun i ↦ ((f i).comp N.subtype).quotient (M.comap N.subtype)) :=
    hN.quotient hdirN (M.comap N.subtype)
  rw [LinearMap.isInducing_iff_withSeminorms_comp hQ_E]
  have heq : SeminormFamily.comp (fun i ↦ (f i).quotient M) (quotientSubmoduleIncl M N) =
      fun i ↦ ((f i).comp N.subtype).quotient (M.comap N.subtype) := by
    funext i
    exact seminorm_quotient_comp_quotientSubmoduleIncl (f i) M N hMN
  rwa [heq]

/-- For a directed generating seminorm family on `E` and `M ≤ N`, the canonical inclusion
`N ⧸ M.comap N.subtype → E ⧸ M` is an injective topological homomorphism. -/
theorem quotientSubmoduleIncl_isInjectiveTopologicalHomomorphism [Nonempty ι]
    {f : SeminormFamily 𝕜 E ι} (hf : WithSeminorms f) (hdir : Directed (· ≤ ·) f)
    (M N : Submodule 𝕜 E) (hMN : M ≤ N) :
    (quotientSubmoduleIncl M N).IsInjectiveTopologicalHomomorphism := by
  have hind := quotientSubmoduleIncl_isInducing hf hdir M N hMN
  exact ⟨hind.continuous, ⟨hind, quotientSubmoduleIncl_injective M N⟩⟩

end TopologicalExactness

section QuotientCLE

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Given a continuous linear endomorphism `T : E →L[𝕜] E` with a topological isomorphism
`eT : E ≃L[𝕜] LinearMap.range T` satisfying `(eT x : E) = T x`, and a submodule `K ≤ E`,
induces the topological isomorphism `(range T ⧸ (K.map T).comap (range T).subtype) ≃L[𝕜] (E ⧸ K)`
sending `mkQ (eT x)` to `mkQ x`. -/
noncomputable def quotientCLEOfRangeEquiv (T : E →L[𝕜] E)
    (eT : E ≃L[𝕜] LinearMap.range T.toLinearMap) (heT : ∀ x : E, (eT x : E) = T x)
    (K : Submodule 𝕜 E) :
    (LinearMap.range T.toLinearMap ⧸
      (K.map T.toLinearMap).comap (LinearMap.range T.toLinearMap).subtype) ≃L[𝕜] (E ⧸ K) := by
  let R := LinearMap.range T.toLinearMap
  let M : Submodule 𝕜 R := (K.map T.toLinearMap).comap R.subtype
  have hker_fwd : M ≤ LinearMap.ker (K.mkQ.comp eT.symm.toLinearMap) := fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rcases hy with ⟨x, hxK, hTx⟩
    have hEq : eT x = y := Subtype.ext ((heT x).trans hTx)
    have hsymm : eT.symm y = x := by rw [← hEq, eT.symm_apply_apply]
    change eT.symm y ∈ K
    rwa [hsymm]
  have hker_inv : K ≤ LinearMap.ker (M.mkQ.comp eT.toLinearMap) := fun x hxK ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨x, hxK, (heT x).symm⟩
  let toFun : (R ⧸ M) →ₗ[𝕜] (E ⧸ K) := M.liftQ (K.mkQ.comp eT.symm.toLinearMap) hker_fwd
  let invFun : (E ⧸ K) →ₗ[𝕜] (R ⧸ M) := K.liftQ (M.mkQ.comp eT.toLinearMap) hker_inv
  refine
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := M.mkQ_surjective q
        change invFun (K.mkQ (eT.symm y)) = M.mkQ y
        change M.mkQ (eT (eT.symm y)) = M.mkQ y
        rw [eT.apply_symm_apply]
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := K.mkQ_surjective q
        change toFun (M.mkQ (eT x)) = K.mkQ x
        change K.mkQ (eT.symm (eT x)) = K.mkQ x
        rw [eT.symm_apply_apply]
      continuous_toFun := M.isQuotientMap_mkQ.continuous_iff.mpr
        (K.continuous_mkQ.comp eT.symm.continuous)
      continuous_invFun := K.isQuotientMap_mkQ.continuous_iff.mpr
        (M.continuous_mkQ.comp eT.continuous) }

@[simp, grind =]
theorem quotientCLEOfRangeEquiv_apply_mk (T : E →L[𝕜] E)
    (eT : E ≃L[𝕜] LinearMap.range T.toLinearMap) (heT : ∀ x : E, (eT x : E) = T x)
    (K : Submodule 𝕜 E) (x : E) :
    quotientCLEOfRangeEquiv T eT heT K
      (Submodule.Quotient.mk (p := (K.map T.toLinearMap).comap
        (LinearMap.range T.toLinearMap).subtype) (eT x)) =
      Submodule.Quotient.mk (p := K) x := by
  change K.mkQ (eT.symm (eT x)) = K.mkQ x
  rw [eT.symm_apply_apply]

@[simp, grind =]
theorem quotientCLEOfRangeEquiv_symm_apply_mk (T : E →L[𝕜] E)
    (eT : E ≃L[𝕜] LinearMap.range T.toLinearMap) (heT : ∀ x : E, (eT x : E) = T x)
    (K : Submodule 𝕜 E) (x : E) :
    (quotientCLEOfRangeEquiv T eT heT K).symm (Submodule.Quotient.mk (p := K) x) =
      Submodule.Quotient.mk (p := (K.map T.toLinearMap).comap
        (LinearMap.range T.toLinearMap).subtype) (eT x) := rfl

end QuotientCLE

section StrongDualEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Continuous adjoint (dual transpose) `StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E` induced by a
continuous linear equivalence `e : E ≃L[𝕜] F`, sending `φ` to `φ.comp e`. -/
noncomputable def strongDualEquivOfCLE (e : E ≃L[𝕜] F) :
    StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toLinearMap := (e.toContinuousLinearMap.precomp 𝕜).toLinearMap
  invFun := (e.symm.toContinuousLinearMap.precomp 𝕜)
  left_inv φ := by
    ext y
    change φ (e (e.symm y)) = φ y
    rw [e.apply_symm_apply]
  right_inv ψ := by
    ext x
    change ψ (e.symm (e x)) = ψ x
    rw [e.symm_apply_apply]
  continuous_toFun := (e.toContinuousLinearMap.precomp 𝕜).continuous
  continuous_invFun := (e.symm.toContinuousLinearMap.precomp 𝕜).continuous

@[simp, grind =]
theorem strongDualEquivOfCLE_apply (e : E ≃L[𝕜] F) (φ : StrongDual 𝕜 F) (x : E) :
    strongDualEquivOfCLE e φ x = φ (e x) := rfl

@[simp, grind =]
theorem strongDualEquivOfCLE_symm_apply (e : E ≃L[𝕜] F) (ψ : StrongDual 𝕜 E) (y : F) :
    (strongDualEquivOfCLE e).symm ψ y = ψ (e.symm y) := rfl

end StrongDualEquiv

end DoubleQuotient

end PeriodicSchauder
