/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Montel

/-!
# Boundedness, Sequential Closedness, Strong Dual, and Metrizability for the Finest Topology

This module develops the boundedness, Montel, sequential-closedness, strong-dual, direct-sum, and
first-countability theory of `TauCeti.finestLocallyConvexTopology` over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ in arbitrary dimension.

## Main declarations

- `LocallyConvex.FinestLocallyConvexTopology`:
  - `isVonNBounded_iff_basis_finiteSupport_bdd`: a subset is von Neumann bounded if and only if it
    is uniformly bounded on a single finite set of Hamel-basis coordinates and vanishes outside it.
  - `isVonNBounded_iff_exists_finiteDimensional_isVonNBounded`,
    `isVonNBounded_iff_exists_finiteDimensional_euclidean_isBounded`,
    `isVonNBounded_iff_exists_finiteDimensional_forall_euclidean_isBounded`: every von Neumann
    bounded set is contained in and bounded inside a finite-dimensional subspace.
  - `montelSpace`: `TauCeti.finestLocallyConvexTopology E` has the Heine–Borel (`MontelSpace`)
    property.
  - `isSeqClosed_iff_forall_finiteDimensional_isClosed_preimage`,
    `isSeqClosed_iff_forall_finiteDimensional_isClosed_inter`: a set is sequentially closed if and
    only if its intersection with every finite-dimensional subspace is closed.
  - `strongDualEquivPi`, `strongDualEquivPi_apply`, `strongDualEquivPi_symm_apply_basis`,
    `strongDualEquivPi_symm_apply`: topological linear isomorphism between `StrongDual 𝕜 E` and the
    product `ι → 𝕜` for any Hamel basis `b : Module.Basis ι 𝕜 E`.
  - `completeSpace_strongDual`: completeness of `StrongDual 𝕜 E` in arbitrary dimension.
  - `prodEquivOfIsCompl`, `prodEquivOfIsCompl_apply`: topological direct-sum isomorphism
    `S × T ≃L[𝕜] E` for any pair of complementary subspaces `IsCompl S T`.
  - `firstCountableTopology_iff_finiteDimensional`: `TauCeti.finestLocallyConvexTopology E` is
    first-countable if and only if `E` is finite-dimensional.
- `LocallyConvex.FinestSpace`:
  - `instMontelSpace`, `instCompleteSpaceStrongDual`: bundled Montel and strong-dual completeness
    instances on `LocallyConvex.FinestSpace E`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped BigOperators NNReal Pointwise

namespace LocallyConvex.FinestLocallyConvexTopology

section Helpers

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

private lemma isTopologicalAddGroup_of_eq (ht : t = TauCeti.finestLocallyConvexTopology E) :
    IsTopologicalAddGroup E := by
  subst ht
  infer_instance

private lemma continuousSMul_of_eq (ht : t = TauCeti.finestLocallyConvexTopology E) :
    ContinuousSMul 𝕜 E := by
  subst ht
  exact continuousSMul

private noncomputable def euclideanEquiv (S : Type*) [AddCommGroup S] [Module 𝕜 S]
    [FiniteDimensional 𝕜 S] : S ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 S)) :=
  LinearEquiv.ofFinrankEq S _ (by simp)

end Helpers

/-! ### Bounded sets and Montel property -/

section Boundedness

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- In `TauCeti.finestLocallyConvexTopology E`, a set `B` is von Neumann bounded if and only if
there exist a finite set of Hamel-basis indices `s` containing the support of `b.repr x` for every
`x ∈ B` and a uniform bound on the coordinates `‖b.repr x i‖` for `x ∈ B` and `i ∈ s`. -/
theorem isVonNBounded_iff_basis_finiteSupport_bdd
    (ht : t = TauCeti.finestLocallyConvexTopology E) {ι : Type*} (b : Module.Basis ι 𝕜 E)
    {B : Set E} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ s : Finset ι, (∀ x ∈ B, (b.repr x).support ⊆ s) ∧
        ∃ R : ℝ, ∀ x ∈ B, ∀ i ∈ s, ‖b.repr x i‖ ≤ R := by
  classical
  have hws : WithSeminorms (Seminorm.weightedL1 b) := by
    rw [ht]
    exact withSeminorms_weightedL1 b
  rw [hws.isVonNBounded_iff_seminorm_bounded]
  constructor
  · intro hB
    let U : Set ι := ⋃ x ∈ B, ((b.repr x).support : Set ι)
    have hU_fin : U.Finite := by
      by_contra hU_inf
      let emb : ℕ ↪ ↥U := Set.Infinite.natEmbedding _ hU_inf
      let σ : ℕ ↪ ι := emb.trans (Function.Embedding.subtype _)
      have hσ_mem : ∀ n : ℕ, ∃ x ∈ B, b.repr x (σ n) ≠ 0 := fun n ↦ by
        obtain ⟨x, hxB, hmem⟩ := Set.mem_iUnion₂.mp (emb n).2
        exact ⟨x, hxB, Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hmem)⟩
      choose x hxB hxne using hσ_mem
      let w : ι → ℝ≥0 := fun i ↦
        if h : ∃ n : ℕ, σ n = i then
          ⟨((h.choose : ℝ) + 1) / ‖b.repr (x h.choose) i‖,
            div_nonneg (by positivity) (norm_nonneg _)⟩
        else 0
      have hw_apply : ∀ n : ℕ, (w (σ n) : ℝ) = ((n : ℝ) + 1) / ‖b.repr (x n) (σ n)‖ := fun n ↦ by
        have hex : ∃ m : ℕ, σ m = σ n := ⟨n, rfl⟩
        have hch : hex.choose = n := σ.injective hex.choose_spec
        simp only [w, hex, ↓reduceDIte, hch]
        rfl
      obtain ⟨R, _, hR⟩ := hB w
      obtain ⟨N, hN⟩ := exists_nat_gt R
      have hpos : 0 < ‖b.repr (x N) (σ N)‖ := norm_pos_iff.mpr (hxne N)
      have hge : ((N : ℝ) + 1) ≤ Seminorm.weightedL1 b w (x N) := by
        have hsingle := Seminorm.mul_norm_repr_le_weightedL1 b w (x N) (σ N)
        rw [hw_apply N, div_mul_cancel₀ _ hpos.ne'] at hsingle
        exact hsingle
      have hlt : Seminorm.weightedL1 b w (x N) < R := hR (x N) (hxB N)
      linarith
    refine ⟨hU_fin.toFinset, ?_, ?_⟩
    · intro x hxB i hi
      exact hU_fin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨x, hxB, Finset.mem_coe.mpr hi⟩)
    · have hcoord : ∀ i : ι, ∃ r > 0, ∀ x ∈ B, ‖b.repr x i‖ ≤ r := fun i ↦ by
        let w : ι → ℝ≥0 := fun j ↦ if j = i then 1 else 0
        obtain ⟨r, hr, hBr⟩ := hB w
        refine ⟨r, hr, fun x hxB ↦ ?_⟩
        have hsingle := Seminorm.mul_norm_repr_le_weightedL1 b w x i
        simp only [w, ↓reduceIte, NNReal.coe_one, one_mul] at hsingle
        exact hsingle.trans (hBr x hxB).le
      choose r hr_pos hr using hcoord
      refine ⟨∑ i ∈ hU_fin.toFinset, r i, fun x hxB i hi ↦ ?_⟩
      exact (hr i x hxB).trans (Finset.single_le_sum (fun j _ ↦ (hr_pos j).le) hi)
  · rintro ⟨s, hs, R, hR⟩ w
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, (w i : ℝ) * max R 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (w i).coe_nonneg (le_max_right R 0)
    refine ⟨(∑ i ∈ s, (w i : ℝ) * max R 0) + 1, by linarith, fun x hxB ↦ ?_⟩
    rw [Seminorm.weightedL1_eq_sum_of_support_subset b w x (hs x hxB)]
    calc ∑ i ∈ s, (w i : ℝ) * ‖b.repr x i‖
        ≤ ∑ i ∈ s, (w i : ℝ) * max R 0 :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left ((hR x hxB i hi).trans (le_max_left R 0)) (w i).coe_nonneg
      _ < (∑ i ∈ s, (w i : ℝ) * max R 0) + 1 := lt_add_one _

/-- A subset `B` of a space carrying `TauCeti.finestLocallyConvexTopology E` is von Neumann bounded
if and only if there exists a finite-dimensional subspace `S` containing `B` in which the preimage
of `B` is von Neumann bounded. -/
theorem isVonNBounded_iff_exists_finiteDimensional_isVonNBounded
    (ht : t = TauCeti.finestLocallyConvexTopology E) {B : Set E} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ S : Submodule 𝕜 E, FiniteDimensional 𝕜 S ∧ B ⊆ (S : Set E) ∧
        Bornology.IsVonNBounded 𝕜 ((S.subtype : S → E) ⁻¹' B) := by
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  constructor
  · intro hB
    let b := Module.Basis.ofVectorSpace 𝕜 E
    obtain ⟨s, hs, R, hR⟩ := (isVonNBounded_iff_basis_finiteSupport_bdd ht b).mp hB
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (b '' (s : Set _))
    have hSfin : FiniteDimensional 𝕜 S :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image b)
    have hBS : B ⊆ (S : Set E) := fun x hxB ↦ by
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem S fun i hi ↦
        Submodule.smul_mem S _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr (hs x hxB hi), rfl⟩)
    refine ⟨S, hSfin, hBS, ?_⟩
    obtain ⟨T, hST⟩ := S.exists_isCompl
    have htop : S.IsTopCompl T := isTopCompl_of_isCompl ht hST
    let p : E →L[𝕜] S := S.projectionOntoL T htop
    have hpre : (S.subtype : S → E) ⁻¹' B ⊆ p '' B := fun x hx ↦
      ⟨x.1, hx, Submodule.projectionOntoL_apply_left htop x⟩
    exact (hB.image p).subset hpre
  · rintro ⟨S, _, hBS, hBpre⟩
    have himg : (S.subtypeL : S →L[𝕜] E) '' ((S.subtype : S → E) ⁻¹' B) = B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hBS hx⟩, hx, rfl⟩
    rw [← himg]
    exact hBpre.image S.subtypeL

/-- A subset `B` of a space carrying `TauCeti.finestLocallyConvexTopology E` is von Neumann bounded
if and only if there exist a finite-dimensional subspace `S` containing `B` and a linear equivalence
`e : S ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` mapping the preimage of `B` to a bounded subset of
`EuclideanSpace 𝕜 (Fin n)`. -/
theorem isVonNBounded_iff_exists_finiteDimensional_euclidean_isBounded
    (ht : t = TauCeti.finestLocallyConvexTopology E) {B : Set E} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S), B ⊆ (S : Set E) ∧
        ∃ (n : ℕ) (e : S ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
          Bornology.IsBounded (e '' ((S.subtype : S → E) ⁻¹' B)) := by
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  have : T2Space E := t2Space ht
  rw [isVonNBounded_iff_exists_finiteDimensional_isVonNBounded ht]
  constructor
  · rintro ⟨S, hSfin, hBS, hBpre⟩
    let e := euclideanEquiv (𝕜 := 𝕜) S
    let eL : S ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 S)) := e.toContinuousLinearEquiv
    refine ⟨S, hSfin, hBS, Module.finrank 𝕜 S, e, ?_⟩
    have himg : (eL.toContinuousLinearMap : S →L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 S))) ''
        ((S.subtype : S → E) ⁻¹' B) = e '' ((S.subtype : S → E) ⁻¹' B) := rfl
    rw [← himg]
    exact (NormedSpace.isVonNBounded_iff 𝕜).mp (hBpre.image eL.toContinuousLinearMap)
  · rintro ⟨S, hSfin, hBS, n, e, hB⟩
    let eL : S ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) := e.toContinuousLinearEquiv
    refine ⟨S, hSfin, hBS, ?_⟩
    have hB' : Bornology.IsVonNBounded 𝕜 (e '' ((S.subtype : S → E) ⁻¹' B)) :=
      (NormedSpace.isVonNBounded_iff 𝕜).mpr hB
    have heq : (eL.symm : EuclideanSpace 𝕜 (Fin n) →L[𝕜] S) ''
        (e '' ((S.subtype : S → E) ⁻¹' B)) = (S.subtype : S → E) ⁻¹' B := by
      ext x
      simp [eL]
    rw [← heq]
    exact hB'.image eL.symm.toContinuousLinearMap

/-- A subset `B` of a space carrying `TauCeti.finestLocallyConvexTopology E` is von Neumann bounded
if and only if there exists a finite-dimensional subspace `S` containing `B` such that every linear
equivalence `e : S ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` maps the preimage of `B` to a bounded subset of
`EuclideanSpace 𝕜 (Fin n)`. -/
theorem isVonNBounded_iff_exists_finiteDimensional_forall_euclidean_isBounded
    (ht : t = TauCeti.finestLocallyConvexTopology E) {B : Set E} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S), B ⊆ (S : Set E) ∧
        ∀ (n : ℕ) (e : S ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
          Bornology.IsBounded (e '' ((S.subtype : S → E) ⁻¹' B)) := by
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  have : T2Space E := t2Space ht
  constructor
  · intro hB
    obtain ⟨S, hSfin, hBS, hBpre⟩ :=
      (isVonNBounded_iff_exists_finiteDimensional_isVonNBounded ht).mp hB
    refine ⟨S, hSfin, hBS, fun n e ↦ ?_⟩
    let eL : S ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) := e.toContinuousLinearEquiv
    have himg : (eL.toContinuousLinearMap : S →L[𝕜] EuclideanSpace 𝕜 (Fin n)) ''
        ((S.subtype : S → E) ⁻¹' B) = e '' ((S.subtype : S → E) ⁻¹' B) := rfl
    rw [← himg]
    exact (NormedSpace.isVonNBounded_iff 𝕜).mp (hBpre.image eL.toContinuousLinearMap)
  · rintro ⟨S, hSfin, hBS, hall⟩
    rw [isVonNBounded_iff_exists_finiteDimensional_euclidean_isBounded ht]
    let e := euclideanEquiv (𝕜 := 𝕜) S
    exact ⟨S, hSfin, hBS, Module.finrank 𝕜 S, e, hall (Module.finrank 𝕜 S) e⟩

/-- Every space carrying `TauCeti.finestLocallyConvexTopology E` is a Montel space: every closed
von Neumann bounded subset is compact. -/
theorem montelSpace (ht : t = TauCeti.finestLocallyConvexTopology E) : MontelSpace 𝕜 E := by
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  have : T2Space E := t2Space ht
  refine ⟨fun B hB_closed hB_bdd ↦ ?_⟩
  obtain ⟨S, hSfin, hBS, n, e, hB_euc⟩ :=
    (isVonNBounded_iff_exists_finiteDimensional_euclidean_isBounded ht).mp hB_bdd
  let eL : S ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) := e.toContinuousLinearEquiv
  have hpre_closed : IsClosed ((S.subtype : S → E) ⁻¹' B) :=
    hB_closed.preimage continuous_subtype_val
  have himg_closed : IsClosed (e '' ((S.subtype : S → E) ⁻¹' B)) :=
    eL.toHomeomorph.isClosed_image.mpr hpre_closed
  have himg_compact : IsCompact (e '' ((S.subtype : S → E) ⁻¹' B)) :=
    Metric.isCompact_of_isClosed_isBounded himg_closed hB_euc
  have hpre_compact : IsCompact ((S.subtype : S → E) ⁻¹' B) := by
    have heq : eL.symm '' (e '' ((S.subtype : S → E) ⁻¹' B)) = (S.subtype : S → E) ⁻¹' B := by
      ext x
      simp [eL]
    rw [← heq]
    exact himg_compact.image eL.symm.continuous
  have hB_eq : (S.subtype : S → E) '' ((S.subtype : S → E) ⁻¹' B) = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hBS hx⟩, hx, rfl⟩
  rw [← hB_eq]
  exact hpre_compact.image continuous_subtype_val

end Boundedness

/-! ### Sequentially closed subsets -/

section SequentialClosedness

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- A subset `C` of a space carrying `TauCeti.finestLocallyConvexTopology E` is sequentially closed
if and only if its preimage in every finite-dimensional subspace `S` is closed in `S`. -/
theorem isSeqClosed_iff_forall_finiteDimensional_isClosed_preimage
    (ht : t = TauCeti.finestLocallyConvexTopology E) {C : Set E} :
    IsSeqClosed C ↔ ∀ S : Submodule 𝕜 E, FiniteDimensional 𝕜 S →
      IsClosed ((S.subtype : S → E) ⁻¹' C) := by
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  have : T2Space E := t2Space ht
  constructor
  · intro hC S hSfin
    let eL : S ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 S)) :=
      (euclideanEquiv (𝕜 := 𝕜) S).toContinuousLinearEquiv
    have hseq : IsSeqClosed ((S.subtype : S → E) ⁻¹' C) :=
      hC.preimage continuous_subtype_val.seqContinuous
    have hseq_euc : IsSeqClosed (eL.symm ⁻¹' ((S.subtype : S → E) ⁻¹' C)) :=
      hseq.preimage eL.symm.continuous.seqContinuous
    have hclosed_euc : IsClosed (eL.symm ⁻¹' ((S.subtype : S → E) ⁻¹' C)) :=
      hseq_euc.isClosed
    have hpre : eL ⁻¹' (eL.symm ⁻¹' ((S.subtype : S → E) ⁻¹' C)) =
        (S.subtype : S → E) ⁻¹' C := by
      ext x
      simp
    rw [← hpre]
    exact hclosed_euc.preimage eL.continuous
  · intro hS u x hu hx
    have hbdd : Bornology.IsVonNBounded 𝕜 (insert x (Set.range u)) :=
      (hx.isVonNBounded_range 𝕜).insert x
    obtain ⟨S, hSfin, hsub, _⟩ :=
      (isVonNBounded_iff_exists_finiteDimensional_isVonNBounded ht).mp hbdd
    let uS : ℕ → S := fun n ↦ ⟨u n, hsub (Set.mem_insert_of_mem x ⟨n, rfl⟩)⟩
    let xS : S := ⟨x, hsub (Set.mem_insert x _)⟩
    have huS : Tendsto uS atTop (𝓝 xS) := tendsto_subtype_rng.mpr hx
    have huS_mem : ∀ n, uS n ∈ (S.subtype : S → E) ⁻¹' C := fun n ↦ hu n
    exact (hS S hSfin).mem_of_tendsto huS (Eventually.of_forall huS_mem)

/-- A subset `C` of a space carrying `TauCeti.finestLocallyConvexTopology E` is sequentially closed
if and only if its intersection with every finite-dimensional subspace `S` is closed in `E`. -/
theorem isSeqClosed_iff_forall_finiteDimensional_isClosed_inter
    (ht : t = TauCeti.finestLocallyConvexTopology E) {C : Set E} :
    IsSeqClosed C ↔ ∀ S : Submodule 𝕜 E, FiniteDimensional 𝕜 S →
      IsClosed (C ∩ (S : Set E)) := by
  rw [isSeqClosed_iff_forall_finiteDimensional_isClosed_preimage (𝕜 := 𝕜) ht]
  refine forall₂_congr fun S _ ↦ ?_
  have hclosedS : IsClosed (S : Set E) := isClosed_submodule ht S
  have hce : IsClosedEmbedding (S.subtype : S → E) := IsClosedEmbedding.subtypeVal hclosedS
  rw [hce.isClosed_iff_image_isClosed]
  have himg : (S.subtype : S → E) '' ((S.subtype : S → E) ⁻¹' C) = C ∩ (S : Set E) := by
    ext x
    simp [and_comm]
  rw [himg]

end SequentialClosedness

/-! ### Strong dual as a product of lines and its completeness -/

section StrongDual

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- For any Hamel basis `b : Module.Basis ι 𝕜 E`, evaluation at basis vectors gives a topological
linear isomorphism `StrongDual 𝕜 E ≃L[𝕜] (ι → 𝕜)` between the strong dual of
`TauCeti.finestLocallyConvexTopology E` and the product of lines `ι → 𝕜`. -/
noncomputable def strongDualEquivPi (ht : t = TauCeti.finestLocallyConvexTopology E)
    {ι : Type*} (b : Module.Basis ι 𝕜 E) :
    StrongDual 𝕜 E ≃L[𝕜] (ι → 𝕜) :=
  let eLin : StrongDual 𝕜 E ≃ₗ[𝕜] (ι → 𝕜) :=
    { toFun := fun φ i ↦ φ (b i)
      invFun := fun f ↦ (strongDualEquivDual ht).symm (b.constr 𝕜 f)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ by
        ext x
        change b.constr 𝕜 (fun i ↦ φ (b i)) x = φ x
        have heq : b.constr 𝕜 (fun i ↦ φ (b i)) = φ.toLinearMap :=
          b.ext fun i ↦ by simp
        exact congrFun (congrArg DFunLike.coe heq) x
      right_inv := fun f ↦ by
        funext i
        change b.constr 𝕜 f (b i) = f i
        simp }
  { eLin with
    continuous_toFun := by
      have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
      refine continuous_pi fun i ↦ ?_
      exact continuous_eval_const (b i)
    continuous_invFun := by
      refine continuous_of_continuousAt_zero eLin.symm.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero,
        (by
          rw [nhds_pi]
          exact Filter.HasBasis.pi_self (Metric.nhds_basis_ball (x := (0 : 𝕜))) :
            (𝓝 (0 : ι → 𝕜)).HasBasis
              (fun Ir : Set ι × ℝ ↦ Ir.1.Finite ∧ 0 < Ir.2)
              (fun Ir ↦ Ir.1.pi fun _ ↦ Metric.ball (0 : 𝕜) Ir.2)).tendsto_iff
          (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
            (Metric.nhds_basis_ball (x := (0 : 𝕜))))]
      rintro ⟨B, ε⟩ ⟨hB, hε⟩
      obtain ⟨s, hs, R, hR⟩ := (isVonNBounded_iff_basis_finiteSupport_bdd ht b).mp hB
      let M : ℝ := (s.card : ℝ) * max R 0 + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨⟨(s : Set ι), ε / M⟩, ⟨s.finite_toSet, div_pos hε hM_pos⟩, ?_⟩
      intro f hf x hxB
      simp only [Metric.mem_ball, dist_zero_right]
      change ‖b.constr 𝕜 f x‖ < ε
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      calc ‖∑ i ∈ (b.repr x).support, b.constr 𝕜 f (b.repr x i • b i)‖
          ≤ ∑ i ∈ (b.repr x).support, ‖b.constr 𝕜 f (b.repr x i • b i)‖ := norm_sum_le _ _
        _ = ∑ i ∈ (b.repr x).support, ‖b.repr x i‖ * ‖f i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, b.constr_basis, norm_smul]
        _ ≤ ∑ i ∈ s, ‖b.repr x i‖ * ‖f i‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hs x hxB)
              fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ ≤ ∑ _i ∈ s, max R 0 * (ε / M) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hfi : ‖f i‖ < ε / M := by
              have := hf i (Finset.mem_coe.mpr hi)
              simpa only [Metric.mem_ball, dist_zero_right] using this
            exact mul_le_mul ((hR x hxB i hi).trans (le_max_left R 0)) hfi.le (norm_nonneg _)
              (le_max_right R 0)
        _ = ((s.card : ℝ) * max R 0) * (ε / M) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ < M * (ε / M) := by
            refine mul_lt_mul_of_pos_right ?_ (div_pos hε hM_pos)
            exact lt_add_one _
        _ = ε := mul_div_cancel₀ ε hM_pos.ne' }

/-- Forward action of `strongDualEquivPi`. -/
@[simp, grind =]
theorem strongDualEquivPi_apply (ht : t = TauCeti.finestLocallyConvexTopology E)
    {ι : Type*} (b : Module.Basis ι 𝕜 E) (φ : StrongDual 𝕜 E) (i : ι) :
    strongDualEquivPi ht b φ i = φ (b i) := rfl

/-- Evaluation of `(strongDualEquivPi ht b).symm f` on a basis vector `b i`. -/
theorem strongDualEquivPi_symm_apply_basis (ht : t = TauCeti.finestLocallyConvexTopology E)
    {ι : Type*} (b : Module.Basis ι 𝕜 E) (f : ι → 𝕜) (i : ι) :
    (strongDualEquivPi ht b).symm f (b i) = f i := by
  change b.constr 𝕜 f (b i) = f i
  simp

/-- Action of `(strongDualEquivPi ht b).symm f` on an arbitrary vector `x : E`. -/
@[simp, grind =]
theorem strongDualEquivPi_symm_apply (ht : t = TauCeti.finestLocallyConvexTopology E)
    {ι : Type*} (b : Module.Basis ι 𝕜 E) (f : ι → 𝕜) (x : E) :
    (strongDualEquivPi ht b).symm f x = b.constr 𝕜 f x := rfl

/-- The strong dual of any space carrying `TauCeti.finestLocallyConvexTopology E` is complete. -/
theorem completeSpace_strongDual (ht : t = TauCeti.finestLocallyConvexTopology E) :
    CompleteSpace (StrongDual 𝕜 E) := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let e : StrongDual 𝕜 E ≃L[𝕜] (Module.Basis.ofVectorSpaceIndex 𝕜 E → 𝕜) :=
    strongDualEquivPi ht b
  exact (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isUniformEmbedding).mpr inferInstance

end StrongDual

/-! ### Topological direct sum isomorphism and first-countability characterization -/

section DirectSumAndMetrizability

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- Any pair of algebraically complementary subspaces `S, T ≤ E` yields a topological direct sum
isomorphism `S × T ≃L[𝕜] E` for `TauCeti.finestLocallyConvexTopology E`. -/
noncomputable def prodEquivOfIsCompl (ht : t = TauCeti.finestLocallyConvexTopology E)
    {S T : Submodule 𝕜 E} (h : IsCompl S T) : (S × T) ≃L[𝕜] E :=
  let _ : IsTopologicalAddGroup E := ht ▸ inferInstance
  S.prodEquivOfIsTopCompl T (isTopCompl_of_isCompl ht h)

/-- Forward action of `prodEquivOfIsCompl`. -/
@[simp, grind =]
theorem prodEquivOfIsCompl_apply (ht : t = TauCeti.finestLocallyConvexTopology E)
    {S T : Submodule 𝕜 E} (h : IsCompl S T) (x : S × T) :
    prodEquivOfIsCompl ht h x = (x.1 : E) + (x.2 : E) := rfl

/-- `TauCeti.finestLocallyConvexTopology E` is first-countable if and only if `E` is
finite-dimensional over `𝕜`. -/
theorem firstCountableTopology_iff_finiteDimensional
    (ht : t = TauCeti.finestLocallyConvexTopology E) :
    FirstCountableTopology E ↔ FiniteDimensional 𝕜 E := by
  classical
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_of_eq ht
  have : ContinuousSMul 𝕜 E := continuousSMul_of_eq ht
  have : T2Space E := t2Space ht
  constructor
  · intro hfc
    by_contra hinf
    let b := Module.Basis.ofVectorSpace 𝕜 E
    let ι := Module.Basis.ofVectorSpaceIndex 𝕜 E
    have hι_inf : Infinite ι := by
      rw [← not_finite_iff_infinite]
      intro hfin
      exact hinf b.finiteDimensional_of_finite
    let σ : ℕ ↪ ι := Infinite.natEmbedding ι
    obtain ⟨U, hU_basis⟩ := (𝓝 (0 : E)).exists_antitone_basis
    have hws : WithSeminorms (Seminorm.weightedL1 b) := by
      rw [ht]
      exact withSeminorms_weightedL1 b
    have hstep : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r • b (σ n) ∈ U n := fun n ↦ by
      have hUn : U n ∈ 𝓝 (0 : E) := hU_basis.mem n
      obtain ⟨⟨W, ε⟩, hε, hW⟩ := hws.hasBasis_zero_ball.mem_iff.mp hUn
      let w : ι → ℝ≥0 := W.sup id
      have hw_ge : W.sup (Seminorm.weightedL1 b) ≤ Seminorm.weightedL1 b w :=
        Finset.sup_le fun w' hw' ↦ Seminorm.weightedL1_mono b (Finset.le_sup (f := id) hw')
      let r : ℝ := ε / (2 * ((w (σ n) : ℝ) + 1))
      have hr_pos : 0 < r := by positivity
      refine ⟨r, hr_pos, hW ?_⟩
      rw [Seminorm.mem_ball_zero]
      have hr_cast : (r : 𝕜) • b (σ n) = r • b (σ n) :=
        algebraMap_smul 𝕜 r (b (σ n))
      calc (W.sup (Seminorm.weightedL1 b)) (r • b (σ n))
          ≤ Seminorm.weightedL1 b w (r • b (σ n)) := hw_ge _
        _ = r * (w (σ n) : ℝ) := by
            rw [← hr_cast, map_smul_eq_mul, Seminorm.weightedL1_basis, RCLike.norm_ofReal,
              abs_of_pos hr_pos]
        _ < r * (2 * ((w (σ n) : ℝ) + 1)) := by
            refine mul_lt_mul_of_pos_left ?_ hr_pos
            linarith [(w (σ n)).coe_nonneg]
        _ = ε := by
            dsimp only [r]
            exact div_mul_cancel₀ ε (by positivity)
    choose r hr_pos hr_mem using hstep
    let w₀ : ι → ℝ≥0 := fun i ↦
      if h : ∃ n : ℕ, σ n = i then
        ⟨2 / r h.choose, div_nonneg (by positivity) (hr_pos h.choose).le⟩
      else 0
    have hw₀_apply : ∀ n : ℕ, (w₀ (σ n) : ℝ) = 2 / r n := fun n ↦ by
      have hex : ∃ m : ℕ, σ m = σ n := ⟨n, rfl⟩
      have hch : hex.choose = n := σ.injective hex.choose_spec
      simp only [w₀, hex, ↓reduceDIte, hch]
      rfl
    have hV_mem : (Seminorm.weightedL1 b w₀).ball 0 1 ∈ 𝓝 (0 : E) :=
      (Seminorm.weightedL1 b w₀).ball_mem_nhds (by rw [ht]; exact continuous_seminorm _) zero_lt_one
    obtain ⟨N, hUN⟩ := hU_basis.mem_iff.mp hV_mem
    have hmem : r N • b (σ N) ∈ (Seminorm.weightedL1 b w₀).ball 0 1 := hUN (hr_mem N)
    rw [Seminorm.mem_ball_zero] at hmem
    have hr_cast : (r N : 𝕜) • b (σ N) = r N • b (σ N) :=
      algebraMap_smul 𝕜 (r N) (b (σ N))
    rw [← hr_cast, map_smul_eq_mul, Seminorm.weightedL1_basis, RCLike.norm_ofReal,
      abs_of_pos (hr_pos N), hw₀_apply N, mul_div_cancel₀ _ (hr_pos N).ne'] at hmem
    linarith
  · intro hfin
    let eL : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) :=
      (euclideanEquiv (𝕜 := 𝕜) E).toContinuousLinearEquiv
    exact eL.toHomeomorph.isInducing.firstCountableTopology

end DirectSumAndMetrizability

end LocallyConvex.FinestLocallyConvexTopology

/-! ### Bundled instances on `LocallyConvex.FinestSpace` -/

namespace LocallyConvex.FinestSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- `FinestSpace E` is a Montel space over `𝕜`. -/
noncomputable instance instMontelSpace : MontelSpace 𝕜 (FinestSpace E) :=
  LocallyConvex.FinestLocallyConvexTopology.montelSpace rfl

/-- The strong dual of `FinestSpace E` is complete in arbitrary dimension. -/
noncomputable instance instCompleteSpaceStrongDual :
    CompleteSpace (StrongDual 𝕜 (FinestSpace E)) :=
  LocallyConvex.FinestLocallyConvexTopology.completeSpace_strongDual rfl

end LocallyConvex.FinestSpace
