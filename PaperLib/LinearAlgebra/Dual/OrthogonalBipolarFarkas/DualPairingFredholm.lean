/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.PerfectPairing.Restrict
import PaperLib.Algebra.Module.AscentDescent
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Dual Pairings, Weak-* Bipolar Closure, Codimension Duality, and the Fredholm Alternative

This module develops the algebraic and weak-topology duality theory of bilinear pairings via
Mathlib's `Submodule.orthogonalBilin`, dual annihilators, codimension identities, the index-zero
and finite-dimensional Fredholm alternative, and the Erdős–Kaplansky bidual rank jump, proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Dual.pairingWeakClosedOrderIso`: order-reversing isomorphism between
  `WeakBilin B`-closed subspaces of `M` and `WeakBilin B.flip`-closed subspaces of `N`.
* `PaperLib.LinearAlgebra.Dual.dualWeakClosedOrderIso`: order-reversing isomorphism between
  subspaces of `V` and weak-* closed subspaces of `Module.Dual K V`.
* `PaperLib.LinearAlgebra.Dual.perfectPairingOrderIso`: order-reversing lattice isomorphism
  `Submodule K M ≃o (Submodule K N)ᵒᵈ` induced by a perfect pairing `B`.

## Main results

* `PaperLib.LinearAlgebra.Dual.closure_weakBilin_eq_orthogonalBilin_bipolar`,
  `PaperLib.LinearAlgebra.Dual.isClosed_weakBilin_iff_bipolar`: weak bipolar closure theorem for
  bilinear pairings over a `T1Space` field `K`, and its weak-* specialization
  `PaperLib.LinearAlgebra.Dual.closure_weakStar_eq_dualAnnihilator_dualCoannihilator`.
* `PaperLib.LinearAlgebra.Dual.doubleAnnihilator_perfectPairing_latticeAnti`,
  `PaperLib.LinearAlgebra.Dual.perfectPairingOrderIso_eval_eq_orderIsoFiniteDimensional`:
  combined weak-* bipolar closure, perfect-pairing lattice anti-isomorphism, and agreement with
  `Subspace.orderIsoFiniteDimensional` for reflexive spaces.
* `PaperLib.LinearAlgebra.Dual.finrank_dualAnnihilator_eq_finrank_quotient`,
  `PaperLib.LinearAlgebra.Dual.finrank_quotient_dualCoannihilator_eq_finrank`,
  `PaperLib.LinearAlgebra.Dual.finrank_orthogonalBilin_of_isPerfPair`,
  `PaperLib.LinearAlgebra.Dual.dual_prodEquiv_quotient_of_isCompl`: codimension duality formulas
  and split-exact dual product decompositions.
* `PaperLib.LinearAlgebra.Dual.range_ker_dualCoannihilator_solvability`,
  `PaperLib.LinearAlgebra.Dual.algebraicFredholmAlternative_tfae`,
  `PaperLib.LinearAlgebra.Dual.fredholmAlternative_indexZero_tfae`,
  `PaperLib.LinearAlgebra.Dual.fredholmAlternative_finiteDim_tfae`: transpose solvability duality
  and the index-zero and finite-dimensional Fredholm alternatives.
* `PaperLib.LinearAlgebra.Dual.erdosKaplansky_bidual_lift_rank_jump`,
  `PaperLib.LinearAlgebra.Dual.erdosKaplansky_bidual_rank_jump`,
  `PaperLib.LinearAlgebra.Dual.transposeRange_eq_kerAnnihilator_finiteDim`: Erdős–Kaplansky strict
  bidual rank jump and combined finite-dimensional transpose duality.

## References

* [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*][brezis_2010]
  (2010), Universitext, Springer, New York, doi:10.1007/978-0-387-70914-7.
* [F. Trèves, *Topological Vector Spaces, Distributions and Kernels*][treves_2006] (2006), Dover
  Publications, Mineola, NY, ISBN 0-486-45352-9.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [S. Lang, *Algebra*][lang_2002] (2002), 3rd ed., Graduate Texts in Mathematics 211, Springer,
  New York, doi:10.1007/978-1-4613-0041-0.

## Tags

dual pairing, weak topology, weak-star topology, bipolar theorem, perfect pairing, annihilator,
codimension, Fredholm alternative, Erdős–Kaplansky
-/

public section

namespace PaperLib.LinearAlgebra.Dual

open scoped Topology
open Cardinal

universe u v w

/-! ### 1. Weak Bipolar Closure in `WeakBilin` -/

section WeakBipolarClosure

variable {K : Type u} {M : Type v} {N : Type w}
  [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma exists_mem_agree_on_finset_of_mem_bipolar (B : M →ₗ[K] N →ₗ[K] K)
    (U : Submodule K M) {m₀ : M}
    (hm₀ : m₀ ∈ (U.orthogonalBilin B).orthogonalBilin B.flip) (I : Finset N) :
    ∃ u₀ ∈ U, ∀ n ∈ I, B u₀ n = B m₀ n := by
  classical
  let evalI : M →ₗ[K] (I → K) :=
    { toFun := fun m n ↦ B m n.1
      map_add' := fun x y ↦ by ext n; simp
      map_smul' := fun c x ↦ by ext n; simp }
  let target : I → K := evalI m₀
  by_contra hnot
  have hnot_mem : target ∉ U.map evalI := by
    rintro ⟨u₀, hu₀, hu₀_eq⟩
    exact hnot ⟨u₀, hu₀, fun n hn ↦ congrFun hu₀_eq ⟨n, hn⟩⟩
  obtain ⟨α, hα_ne, hα_ker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnot_mem inferInstance
  let n₀ : N := ∑ n : I, α (Pi.single n (1 : K)) • n.1
  have hEval (m : M) : B m n₀ = α (evalI m) := by
    have hdecomp : evalI m = ∑ n : I, B m n.1 • Pi.single n (1 : K) := by
      ext z; simp [evalI, Finset.sum_apply, Pi.single_apply]
    calc
      B m n₀ = ∑ n : I, α (Pi.single n (1 : K)) * B m n.1 := by
        simp [n₀, map_sum, map_smul, smul_eq_mul]
      _ = ∑ n : I, B m n.1 * α (Pi.single n (1 : K)) := by
        refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      _ = α (∑ n : I, B m n.1 • Pi.single n (1 : K)) := by
        simp [map_sum, map_smul, smul_eq_mul]
      _ = α (evalI m) := by rw [← hdecomp]
  have hn₀_mem : n₀ ∈ U.orthogonalBilin B := by
    rw [Submodule.mem_orthogonalBilin]
    intro u hu
    rw [hEval u]
    have hzero : α (evalI u) ∈ (U.map evalI).map α := ⟨evalI u, ⟨u, hu, rfl⟩, rfl⟩
    rwa [hα_ker, Submodule.mem_bot] at hzero
  have hm₀_zero : B m₀ n₀ = 0 := by
    simpa using (Submodule.mem_orthogonalBilin.mp hm₀) n₀ hn₀_mem
  rw [hEval m₀] at hm₀_zero
  exact hα_ne hm₀_zero

/-- Without separation axioms on `K`, the algebraic bipolar submodule
`(U.orthogonalBilin B).orthogonalBilin B.flip` is contained in the `WeakBilin B` closure of `U`. -/
theorem orthogonalBilin_flip_orthogonalBilin_subset_closure_weakBilin [TopologicalSpace K]
    (B : M →ₗ[K] N →ₗ[K] K) (U : Submodule K M) :
    ((U.orthogonalBilin B).orthogonalBilin B.flip : Set M) ⊆
      closure[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M) := by
  intro m₀ hm₀
  let τ : TopologicalSpace M := WeakBilin.instTopologicalSpace B
  change m₀ ∈ @closure M τ (U : Set M)
  rw [@mem_closure_iff M τ]
  intro o ho hm₀o
  have hpi : o ∈ @nhds M τ m₀ := ho.mem_nhds hm₀o
  rw [show τ = TopologicalSpace.induced (fun x y ↦ B x y) Pi.topologicalSpace from rfl,
    nhds_induced, nhds_pi] at hpi
  obtain ⟨t, ht_pi, hto⟩ := Filter.mem_comap.mp hpi
  obtain ⟨I, p, hp, hp_sub⟩ := Filter.mem_pi'.mp ht_pi
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_mem_agree_on_finset_of_mem_bipolar B U hm₀ I
  refine ⟨u₀, hto (hp_sub fun n hn ↦ ?_), hu₀⟩
  dsimp only
  rw [hu₀_eq n hn]
  exact mem_of_mem_nhds (hp n)

/-- Every orthogonal annihilator `W.orthogonalBilin B.flip` is closed in `WeakBilin B` when `K` is
`T1Space`. -/
theorem isClosed_weakBilin_orthogonalBilin_flip [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (W : Submodule K N) :
    IsClosed[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)]
      (W.orthogonalBilin B.flip : Set M) := by
  let τ : TopologicalSpace M := WeakBilin.instTopologicalSpace B
  let _ : TopologicalSpace M := τ
  have heq : (W.orthogonalBilin B.flip : Set M) =
      ⋂ n ∈ (W : Set N), (fun m : M ↦ B m n) ⁻¹' ({0} : Set K) := by
    ext m
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Submodule.mem_orthogonalBilin, LinearMap.flip_apply]
  change @IsClosed M τ (W.orthogonalBilin B.flip : Set M)
  rw [heq]
  have hcont (n : N) : @Continuous M K τ _ (fun m : M ↦ B m n) := WeakBilin.eval_continuous B n
  exact isClosed_biInter fun n _ ↦ isClosed_singleton.preimage (hcont n)

/-- Every orthogonal annihilator `U.orthogonalBilin B` is closed in `WeakBilin B.flip` when `K` is
`T1Space`. -/
theorem isClosed_weakBilin_flip_orthogonalBilin [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (U : Submodule K M) :
    IsClosed[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)]
      (U.orthogonalBilin B : Set N) := by
  simpa only [LinearMap.flip_flip] using isClosed_weakBilin_orthogonalBilin_flip B.flip U

/-- **Weak Bipolar Closure Theorem**: for any bilinear pairing `B : M →ₗ[K] N →ₗ[K] K` over a
`T1Space` field `K`, the `WeakBilin B`-closure of `U ≤ M` equals its bipolar
`(U.orthogonalBilin B).orthogonalBilin B.flip`. -/
theorem closure_weakBilin_eq_orthogonalBilin_bipolar [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (U : Submodule K M) :
    closure[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M) =
      ((U.orthogonalBilin B).orthogonalBilin B.flip : Set M) := by
  refine Set.Subset.antisymm ?_
    (orthogonalBilin_flip_orthogonalBilin_subset_closure_weakBilin B U)
  let τ : TopologicalSpace M := WeakBilin.instTopologicalSpace B
  exact @closure_minimal M τ (U : Set M) ((U.orthogonalBilin B).orthogonalBilin B.flip : Set M)
    Submodule.le_orthogonalBilin_flip_orthogonalBilin
    (isClosed_weakBilin_orthogonalBilin_flip B (U.orthogonalBilin B))

/-- Dual weak bipolar closure theorem for `WeakBilin.instTopologicalSpace B.flip`. -/
theorem closure_weakBilin_flip_eq_orthogonalBilin_bipolar [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (W : Submodule K N) :
    closure[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)] (W : Set N) =
      ((W.orthogonalBilin B.flip).orthogonalBilin B : Set N) := by
  simpa only [LinearMap.flip_flip] using
    closure_weakBilin_eq_orthogonalBilin_bipolar B.flip W

/-- A subspace `U ≤ M` is closed in `WeakBilin B` iff
`(U.orthogonalBilin B).orthogonalBilin B.flip = U`. -/
theorem isClosed_weakBilin_iff_bipolar [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (U : Submodule K M) :
    IsClosed[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M) ↔
      (U.orthogonalBilin B).orthogonalBilin B.flip = U := by
  change @IsClosed M (WeakBilin.instTopologicalSpace B) (U : Set M) ↔ _
  have hcl : @closure M (WeakBilin.instTopologicalSpace B) (U : Set M) =
      ((U.orthogonalBilin B).orthogonalBilin B.flip : Set M) :=
    closure_weakBilin_eq_orthogonalBilin_bipolar B U
  rw [← @closure_eq_iff_isClosed M (WeakBilin.instTopologicalSpace B) (U : Set M), hcl]
  exact SetLike.coe_set_eq

/-- A subspace `W ≤ N` is closed in `WeakBilin B.flip` iff
`(W.orthogonalBilin B.flip).orthogonalBilin B = W`. -/
theorem isClosed_weakBilin_flip_iff_bipolar [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) (W : Submodule K N) :
    IsClosed[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)] (W : Set N) ↔
      (W.orthogonalBilin B.flip).orthogonalBilin B = W := by
  simpa only [LinearMap.flip_flip] using isClosed_weakBilin_iff_bipolar B.flip W

/-- Any linear functional on `M` lying in the span of finitely many `B.flip (y i)` is continuous
for `WeakBilin.instTopologicalSpace B`. -/
theorem continuous_weakBilin_of_mem_span_flip [TopologicalSpace K] [IsTopologicalRing K]
    [T0Space K] (B : M →ₗ[K] N →ₗ[K] K) {ι : Type*} [Finite ι] (y : ι → N)
    {φ : M →ₗ[K] K} (hφ : φ ∈ Submodule.span K (Set.range fun i ↦ B.flip (y i))) :
    Continuous[(WeakBilin.instTopologicalSpace B : TopologicalSpace M), inferInstance] φ := by
  let tK : TopologicalSpace K := inferInstance
  let tFin : TopologicalSpace M := ⨅ i : ι, TopologicalSpace.induced (B.flip (y i)) tK
  have hcontFin : Continuous[tFin, tK] φ :=
    (LinearMap.mem_span_iff_continuous_of_finite (f := fun i ↦ B.flip (y i)) φ).mp hφ
  have hcontEval (i : ι) :
      Continuous[(WeakBilin.instTopologicalSpace B : TopologicalSpace M), tK] (B.flip (y i)) :=
    WeakBilin.eval_continuous B (y i)
  have hle : (WeakBilin.instTopologicalSpace B : TopologicalSpace M) ≤ tFin :=
    le_iInf fun i ↦ continuous_iff_le_induced.mp (hcontEval i)
  exact continuous_iff_le_induced.mpr (le_trans hle (continuous_iff_le_induced.mp hcontFin))

private lemma flip_id_eq_eval :
    (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K).flip = Module.Dual.eval K M := rfl

private lemma flip_eval_eq_id :
    (Module.Dual.eval K M).flip = (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) := rfl

/-- **Weak-* Closure Theorem**: for any subspace `Φ ≤ V*`, its weak-* closure in
`WeakBilin LinearMap.id` equals `Φ.dualCoannihilator.dualAnnihilator`. -/
theorem closure_weakStar_eq_dualAnnihilator_dualCoannihilator [TopologicalSpace K] [T1Space K]
    (Φ : Subspace K (Module.Dual K M)) :
    closure[(WeakBilin.instTopologicalSpace
        (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) : TopologicalSpace (Module.Dual K M))]
      (Φ : Set (Module.Dual K M)) =
      (Φ.dualCoannihilator.dualAnnihilator : Set (Module.Dual K M)) := by
  rw [closure_weakBilin_eq_orthogonalBilin_bipolar,
    Submodule.orthogonalBilin_id_eq_dualCoannihilator,
    flip_id_eq_eval, Submodule.orthogonalBilin_eval_eq_dualAnnihilator]

/-- A subspace `Φ ≤ V*` is weak-* closed iff `Φ.dualCoannihilator.dualAnnihilator = Φ`. -/
theorem isClosed_weakStar_iff [TopologicalSpace K] [T1Space K]
    (Φ : Subspace K (Module.Dual K M)) :
    IsClosed[(WeakBilin.instTopologicalSpace
        (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) : TopologicalSpace (Module.Dual K M))]
      (Φ : Set (Module.Dual K M)) ↔
      Φ.dualCoannihilator.dualAnnihilator = Φ := by
  rw [isClosed_weakBilin_iff_bipolar, Submodule.orthogonalBilin_id_eq_dualCoannihilator,
    flip_id_eq_eval, Submodule.orthogonalBilin_eval_eq_dualAnnihilator]

/-- Every annihilator `W.dualAnnihilator` is weak-* closed in `Module.Dual K M`. -/
theorem isClosed_weakStar_dualAnnihilator [TopologicalSpace K] [T1Space K]
    (W : Subspace K M) :
    IsClosed[(WeakBilin.instTopologicalSpace
        (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) : TopologicalSpace (Module.Dual K M))]
      (W.dualAnnihilator : Set (Module.Dual K M)) := by
  simpa only [flip_id_eq_eval, Submodule.orthogonalBilin_eval_eq_dualAnnihilator] using
    isClosed_weakBilin_orthogonalBilin_flip
      (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) W

/-- Every linear subspace of `M` over a `T1Space` field `K` is closed in `σ(M, M*)`. -/
theorem isClosed_weak_submodule [TopologicalSpace K] [T1Space K] (W : Subspace K M) :
    IsClosed[(WeakBilin.instTopologicalSpace (Module.Dual.eval K M) : TopologicalSpace M)]
      (W : Set M) := by
  rw [isClosed_weakBilin_iff_bipolar, Submodule.orthogonalBilin_eval_eq_dualAnnihilator,
    flip_eval_eq_id, Submodule.orthogonalBilin_id_eq_dualCoannihilator,
    Subspace.dualAnnihilator_dualCoannihilator_eq]

end WeakBipolarClosure

/-! ### 2. Order-Reversing Lattice Anti-Isomorphisms -/

section PairingWeakClosed

variable {K : Type u} {M : Type v} {N : Type w}
  [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Order-reversing isomorphism between `WeakBilin B`-closed subspaces of `M` and
`WeakBilin B.flip`-closed subspaces of `N`. -/
def pairingWeakClosedOrderIso [TopologicalSpace K] [T1Space K] (B : M →ₗ[K] N →ₗ[K] K) :
    {U : Submodule K M //
      IsClosed[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M)} ≃o
      ({W : Submodule K N //
        IsClosed[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)]
          (W : Set N)})ᵒᵈ where
  toFun U := OrderDual.toDual
    ⟨U.1.orthogonalBilin B, isClosed_weakBilin_flip_orthogonalBilin B U.1⟩
  invFun W :=
    ⟨(OrderDual.ofDual W).1.orthogonalBilin B.flip,
      isClosed_weakBilin_orthogonalBilin_flip B (OrderDual.ofDual W).1⟩
  left_inv U := Subtype.ext ((isClosed_weakBilin_iff_bipolar B U.1).mp U.2)
  right_inv W := by
    let W' := OrderDual.ofDual W
    exact congrArg OrderDual.toDual
      (Subtype.ext ((isClosed_weakBilin_flip_iff_bipolar B W'.1).mp W'.2))
  map_rel_iff' {U₁ U₂} := by
    change U₂.1.orthogonalBilin B ≤ U₁.1.orthogonalBilin B ↔ U₁ ≤ U₂
    rw [← Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin,
      (isClosed_weakBilin_iff_bipolar B U₂.1).mp U₂.2]
    rfl

/-- Forward application of `pairingWeakClosedOrderIso`. -/
@[simp]
theorem coe_ofDual_pairingWeakClosedOrderIso_apply [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K)
    (U : {U : Submodule K M //
      IsClosed[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M)}) :
    (OrderDual.ofDual (pairingWeakClosedOrderIso B U)).1 = U.1.orthogonalBilin B := by rfl

/-- Inverse application of `pairingWeakClosedOrderIso`. -/
@[simp]
theorem coe_pairingWeakClosedOrderIso_symm_apply [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K)
    (W : {W : Submodule K N //
      IsClosed[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)] (W : Set N)}) :
    ((pairingWeakClosedOrderIso B).symm (OrderDual.toDual W)).1 = W.1.orthogonalBilin B.flip := by
  rfl

end PairingWeakClosed

/-- Order-reversing isomorphism between all subspaces of `V` and weak-* closed subspaces of
`Module.Dual K V`. -/
def dualWeakClosedOrderIso (K : Type u) (V : Type v)
    [Field K] [TopologicalSpace K] [T1Space K] [AddCommGroup V] [Module K V] :
    Subspace K V ≃o
      ({Φ : Subspace K (Module.Dual K V) //
        IsClosed[(WeakBilin.instTopologicalSpace
          (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) :
          TopologicalSpace (Module.Dual K V))] (Φ : Set (Module.Dual K V))})ᵒᵈ
    where
  toFun W := OrderDual.toDual ⟨W.dualAnnihilator, isClosed_weakStar_dualAnnihilator W⟩
  invFun Φ := (OrderDual.ofDual Φ).1.dualCoannihilator
  left_inv _ := Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv Φ := by
    let Φ' := OrderDual.ofDual Φ
    exact congrArg OrderDual.toDual (Subtype.ext ((isClosed_weakStar_iff Φ'.1).mp Φ'.2))
  map_rel_iff' {W₁ W₂} := by
    change W₂.dualAnnihilator ≤ W₁.dualAnnihilator ↔ W₁ ≤ W₂
    exact Subspace.dualAnnihilator_le_dualAnnihilator_iff

/-- Forward application of `dualWeakClosedOrderIso`. -/
@[simp]
theorem coe_ofDual_dualWeakClosedOrderIso_apply (K : Type u) (V : Type v)
    [Field K] [TopologicalSpace K] [T1Space K] [AddCommGroup V] [Module K V]
    (W : Subspace K V) :
    (OrderDual.ofDual (dualWeakClosedOrderIso K V W)).1 = W.dualAnnihilator := by rfl

/-- Inverse evaluation of `dualWeakClosedOrderIso`. -/
@[simp]
theorem dualWeakClosedOrderIso_symm_apply (K : Type u) (V : Type v)
    [Field K] [TopologicalSpace K] [T1Space K] [AddCommGroup V] [Module K V]
    (Φ : {Φ : Subspace K (Module.Dual K V) //
      IsClosed[(WeakBilin.instTopologicalSpace
        (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) :
        TopologicalSpace (Module.Dual K V))] (Φ : Set (Module.Dual K V))}) :
    (dualWeakClosedOrderIso K V).symm (OrderDual.toDual Φ) = Φ.1.dualCoannihilator := by rfl

section PerfectPairingLatticeIso

variable {K : Type u} {M : Type v} {N : Type w}
  [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- For any perfect pairing `B : M →ₗ[K] N →ₗ[K] K`, every submodule of `M` equals its
bipolar annihilator `(U.orthogonalBilin B).orthogonalBilin B.flip`. -/
theorem orthogonalBilin_flip_orthogonalBilin_of_isPerfPair (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair]
    (U : Submodule K M) : (U.orthogonalBilin B).orthogonalBilin B.flip = U := by
  let e : N ≃ₗ[K] Module.Dual K M := B.flip.toPerfPair
  have hR : U.orthogonalBilin B = U.dualAnnihilator.comap e.toLinearMap := by
    ext n; simp [e, Submodule.mem_orthogonalBilin]
  have hMap : (U.orthogonalBilin B).map e.toLinearMap = U.dualAnnihilator := by
    rw [hR, Submodule.map_comap_eq_of_surjective e.surjective]
  have hL : (U.orthogonalBilin B).orthogonalBilin B.flip =
      ((U.orthogonalBilin B).map e.toLinearMap).dualCoannihilator := by
    ext m
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
      Submodule.mem_dualCoannihilator, Submodule.mem_map]
    constructor
    · rintro hm _ ⟨n, hn, rfl⟩; simpa [e] using hm n hn
    · intro hm n hn; simpa [e] using hm (e n) ⟨n, hn, rfl⟩
  rw [hL, hMap, Subspace.dualAnnihilator_dualCoannihilator_eq]

/-- For any perfect pairing `B : M →ₗ[K] N →ₗ[K] K`, every submodule of `N` equals its
bipolar annihilator `(W.orthogonalBilin B.flip).orthogonalBilin B`. -/
theorem orthogonalBilin_orthogonalBilin_flip_of_isPerfPair (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair]
    (W : Submodule K N) : (W.orthogonalBilin B.flip).orthogonalBilin B = W := by
  simpa only [LinearMap.flip_flip] using
    orthogonalBilin_flip_orthogonalBilin_of_isPerfPair B.flip W

/-- For a perfect pairing over a `T1Space` field, every subspace of `M` is `WeakBilin B`-closed.
-/
theorem isClosed_weakBilin_of_isPerfPair [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair] (U : Submodule K M) :
    IsClosed[(WeakBilin.instTopologicalSpace B : TopologicalSpace M)] (U : Set M) :=
  (isClosed_weakBilin_iff_bipolar B U).mpr (orthogonalBilin_flip_orthogonalBilin_of_isPerfPair B U)

/-- For a perfect pairing over a `T1Space` field, every subspace of `N` is
`WeakBilin B.flip`-closed. -/
theorem isClosed_weakBilin_flip_of_isPerfPair [TopologicalSpace K] [T1Space K]
    (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair] (W : Submodule K N) :
    IsClosed[(WeakBilin.instTopologicalSpace B.flip : TopologicalSpace N)] (W : Set N) :=
  (isClosed_weakBilin_flip_iff_bipolar B W).mpr
    (orthogonalBilin_orthogonalBilin_flip_of_isPerfPair B W)

/-- Order-reversing lattice isomorphism `Submodule K M ≃o (Submodule K N)ᵒᵈ` induced by a
perfect pairing `B : M →ₗ[K] N →ₗ[K] K`. -/
def perfectPairingOrderIso (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair] :
    Submodule K M ≃o (Submodule K N)ᵒᵈ where
  toFun U := OrderDual.toDual (U.orthogonalBilin B)
  invFun W := (OrderDual.ofDual W).orthogonalBilin B.flip
  left_inv U := orthogonalBilin_flip_orthogonalBilin_of_isPerfPair B U
  right_inv W := by
    let W' := OrderDual.ofDual W
    exact congrArg OrderDual.toDual (orthogonalBilin_orthogonalBilin_flip_of_isPerfPair B W')
  map_rel_iff' {U₁ U₂} := by
    change OrderDual.toDual (U₁.orthogonalBilin B) ≤
        OrderDual.toDual (U₂.orthogonalBilin B) ↔ U₁ ≤ U₂
    rw [OrderDual.toDual_le_toDual, ← Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin,
      orthogonalBilin_flip_orthogonalBilin_of_isPerfPair B U₂]

/-- Forward application of `perfectPairingOrderIso`. -/
@[simp]
theorem perfectPairingOrderIso_apply (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair]
    (U : Submodule K M) :
    perfectPairingOrderIso B U = OrderDual.toDual (U.orthogonalBilin B) := by rfl

/-- Inverse application of `perfectPairingOrderIso`. -/
@[simp]
theorem perfectPairingOrderIso_symm_apply (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair]
    (W : Submodule K N) :
    (perfectPairingOrderIso B).symm (OrderDual.toDual W) = W.orthogonalBilin B.flip := by rfl

/-- Any nondegenerate bilinear pairing on a finite-dimensional vector space is a perfect pairing. -/
theorem isPerfPair_of_nondegenerate_finiteDim [FiniteDimensional K M]
    (B : M →ₗ[K] N →ₗ[K] K) (hB : B.Nondegenerate) : B.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hB.2))

/-- Restriction of a perfect pairing to perfectly complementary submodules remains a perfect
pairing and satisfies the left-right bipolar identity. -/
theorem isPerfPair_compl₁₂_of_isPerfectCompl {p : M →ₗ[K] N →ₗ[K] K} [p.IsPerfPair]
    {M' N' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    (i : M' →ₗ[K] M) (j : N' →ₗ[K] N)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : p.IsPerfectCompl (LinearMap.range i) (LinearMap.range j)) :
    (p.compl₁₂ i j).IsPerfPair ∧
      ∀ U : Submodule K M',
        (U.orthogonalBilin (p.compl₁₂ i j)).orthogonalBilin (p.compl₁₂ i j).flip = U := by
  have : (p.compl₁₂ i j).IsPerfPair := LinearMap.IsPerfPair.restrict p i j hi hj hij
  exact ⟨this, fun U ↦ orthogonalBilin_flip_orthogonalBilin_of_isPerfPair (p.compl₁₂ i j) U⟩

end PerfectPairingLatticeIso

/-- For any reflexive vector space `V` over `K`, `perfectPairingOrderIso (Module.Dual.eval K V)`
coincides with Mathlib's `Subspace.orderIsoFiniteDimensional`. -/
theorem perfectPairingOrderIso_eval_eq_orderIsoFiniteDimensional (K : Type u) (V : Type v)
    [Field K] [AddCommGroup V] [Module K V] [Module.IsReflexive K V] :
    perfectPairingOrderIso (Module.Dual.eval K V) = Subspace.orderIsoFiniteDimensional := by
  refine RelIso.ext fun W ↦ ?_
  dsimp only [Subspace.orderIsoFiniteDimensional]
  rw [perfectPairingOrderIso_apply, Submodule.orthogonalBilin_eval_eq_dualAnnihilator]
  rfl

/-- For a reflexive vector space over a `T1Space` field, every dual subspace is weak-* closed and
equals its double annihilator. -/
theorem isClosed_weakStar_of_isReflexive {K : Type u} {M : Type v} [Field K]
    [TopologicalSpace K] [T1Space K] [AddCommGroup M] [Module K M] [Module.IsReflexive K M]
    (Φ : Subspace K (Module.Dual K M)) :
    IsClosed[(WeakBilin.instTopologicalSpace
        (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) : TopologicalSpace (Module.Dual K M))]
      (Φ : Set (Module.Dual K M)) ∧
      Φ.dualCoannihilator.dualAnnihilator = Φ := by
  have hbip : Φ.dualCoannihilator.dualAnnihilator = Φ := by
    have h := orthogonalBilin_orthogonalBilin_flip_of_isPerfPair (Module.Dual.eval K M) Φ
    simpa only [flip_eval_eq_id, Submodule.orthogonalBilin_id_eq_dualCoannihilator,
      Submodule.orthogonalBilin_eval_eq_dualAnnihilator] using h
  exact ⟨(isClosed_weakStar_iff Φ).mpr hbip, hbip⟩

/-- Combined weak-* bipolar closure and lattice anti-isomorphism theorem for dual spaces and
perfect pairings. -/
theorem doubleAnnihilator_perfectPairing_latticeAnti
    {K : Type u} {V : Type v} [Field K] [TopologicalSpace K] [T1Space K]
    [AddCommGroup V] [Module K V] :
    (∀ Φ : Subspace K (Module.Dual K V),
      closure[(WeakBilin.instTopologicalSpace
          (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) : TopologicalSpace (Module.Dual K V))]
        (Φ : Set (Module.Dual K V)) =
        (Φ.dualCoannihilator.dualAnnihilator : Set (Module.Dual K V))) ∧
    (∀ Φ : Subspace K (Module.Dual K V),
      IsClosed[(WeakBilin.instTopologicalSpace
          (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) : TopologicalSpace (Module.Dual K V))]
        (Φ : Set (Module.Dual K V)) ↔
        Φ.dualCoannihilator.dualAnnihilator = Φ) ∧
    ((∀ W : Subspace K V,
        (dualWeakClosedOrderIso K V).symm (dualWeakClosedOrderIso K V W) = W) ∧
      (∀ Φ : {Φ : Subspace K (Module.Dual K V) //
          IsClosed[(WeakBilin.instTopologicalSpace
            (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) :
            TopologicalSpace (Module.Dual K V))]
            (Φ : Set (Module.Dual K V))},
        dualWeakClosedOrderIso K V ((dualWeakClosedOrderIso K V).symm (OrderDual.toDual Φ)) =
          OrderDual.toDual Φ) ∧
      (∀ W₁ W₂ : Subspace K V, W₁.dualAnnihilator ≤ W₂.dualAnnihilator ↔ W₂ ≤ W₁)) ∧
    (∀ {M N : Type (max u v)} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
        (B : M →ₗ[K] N →ₗ[K] K), B.IsPerfPair →
        ∀ (U₁ U₂ : Submodule K M) (W : Submodule K N),
          (U₁.orthogonalBilin B).orthogonalBilin B.flip = U₁ ∧
          (W.orthogonalBilin B.flip).orthogonalBilin B = W ∧
          (U₁.orthogonalBilin B ≤ U₂.orthogonalBilin B ↔ U₂ ≤ U₁)) ∧
    (Module.IsReflexive K V →
      ∀ Φ : Subspace K (Module.Dual K V),
        IsClosed[(WeakBilin.instTopologicalSpace
            (LinearMap.id : Module.Dual K V →ₗ[K] V →ₗ[K] K) :
            TopologicalSpace (Module.Dual K V))]
          (Φ : Set (Module.Dual K V)) ∧
        Φ.dualCoannihilator.dualAnnihilator = Φ) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact closure_weakStar_eq_dualAnnihilator_dualCoannihilator
  · exact isClosed_weakStar_iff
  · intro W; exact (dualWeakClosedOrderIso K V).left_inv W
  · intro Φ; exact (dualWeakClosedOrderIso K V).right_inv (OrderDual.toDual Φ)
  · intro W₁ W₂; exact Subspace.dualAnnihilator_le_dualAnnihilator_iff
  · intro M N _ _ _ _ B hB U₁ U₂ W
    have : B.IsPerfPair := hB
    refine ⟨orthogonalBilin_flip_orthogonalBilin_of_isPerfPair B U₁,
      orthogonalBilin_orthogonalBilin_flip_of_isPerfPair B W, ?_⟩
    simpa [perfectPairingOrderIso_apply] using
      (perfectPairingOrderIso B).le_iff_le (x := U₂) (y := U₁)
  · intro _ Φ; exact isClosed_weakStar_of_isReflexive Φ

/-! ### 3. Codimension Duality, Split Exactness, and Annihilator Lattice Laws -/

section CodimensionDuality

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Finite-dimensional codimension formula `dim W^⊥ = dim V - dim W`. -/
theorem finrank_dualAnnihilator_eq_sub [FiniteDimensional K V] (W : Subspace K V) :
    Module.finrank K W.dualAnnihilator = Module.finrank K V - Module.finrank K W := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

/-- Finite-dimensional coannihilator codimension formula `dim Φ_⊥ = dim V - dim Φ`. -/
theorem finrank_dualCoannihilator_eq_sub [FiniteDimensional K V]
    (Φ : Subspace K (Module.Dual K V)) :
    Module.finrank K Φ.dualCoannihilator = Module.finrank K V - Module.finrank K Φ := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  omega

/-- Without ambient finiteness on `V`, if `V ⧸ W` is finite-dimensional then `W^⊥` is
finite-dimensional and `dim W^⊥ = dim(V ⧸ W)`. -/
theorem finrank_dualAnnihilator_eq_finrank_quotient (W : Subspace K V)
    [FiniteDimensional K (V ⧸ W)] :
    FiniteDimensional K W.dualAnnihilator ∧
      Module.finrank K W.dualAnnihilator = Module.finrank K (V ⧸ W) :=
  ⟨Module.Finite.equiv W.dualQuotEquivDualAnnihilator,
    W.dualQuotEquivDualAnnihilator.symm.finrank_eq.trans Subspace.dual_finrank_eq⟩

/-- Without ambient finiteness on `V`, if `Φ ≤ V*` is finite-dimensional then
`dim(V ⧸ Φ_⊥) = dim Φ`. -/
theorem finrank_quotient_dualCoannihilator_eq_finrank (Φ : Subspace K (Module.Dual K V))
    [FiniteDimensional K Φ] :
    Module.finrank K (V ⧸ Φ.dualCoannihilator) = Module.finrank K Φ := by
  have h1 :=
    (LinearEquiv.ofBijective _ (Subspace.quotDualCoannihilatorToDual_bijective Φ)).finrank_eq
  have h2 : Module.finrank K (Module.Dual K ↥Φ) = Module.finrank K ↥Φ := by
    convert Subspace.dual_finrank_eq (K := K) (V := ↥Φ)
  exact h1.trans h2

/-- Quotient-primal dimension identity `dim((V* / Φ)*) + dim Φ = dim V` and evaluation kernel
recovery on `V`. -/
theorem quotientPrimal_finrank_and_eval_ker [FiniteDimensional K V]
    (Φ : Subspace K (Module.Dual K V)) (W : Subspace K V) :
    Module.finrank K (Module.Dual K (Module.Dual K V ⧸ Φ)) + Module.finrank K Φ =
      Module.finrank K V ∧
    W.dualAnnihilator.dualCoannihilator = W := by
  have h1 : Module.finrank K (Module.Dual K (Module.Dual K V ⧸ Φ)) =
      Module.finrank K (Module.Dual K V ⧸ Φ) := Subspace.dual_finrank_eq
  have h2 : Module.finrank K (Module.Dual K V ⧸ Φ) + Module.finrank K Φ =
      Module.finrank K (Module.Dual K V) := Submodule.finrank_quotient_add_finrank Φ
  have h3 : Module.finrank K (Module.Dual K V) = Module.finrank K V := Subspace.dual_finrank_eq
  exact ⟨by omega, Subspace.dualAnnihilator_dualCoannihilator_eq⟩

/-- Codimension sum rule and subtraction formula for a finite-dimensional perfect pairing
`B : M →ₗ[K] N →ₗ[K] K`. -/
theorem finrank_orthogonalBilin_of_isPerfPair {M : Type v} {N : Type w}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [FiniteDimensional K M]
    (B : M →ₗ[K] N →ₗ[K] K) [B.IsPerfPair] (U : Submodule K M) :
    Module.finrank K U + Module.finrank K (U.orthogonalBilin B) = Module.finrank K M ∧
    Module.finrank K (U.orthogonalBilin B) = Module.finrank K M - Module.finrank K U := by
  let e : N ≃ₗ[K] Module.Dual K M := B.flip.toPerfPair
  have hMap : (U.orthogonalBilin B).map e.toLinearMap = U.dualAnnihilator := by
    rw [show U.orthogonalBilin B = U.dualAnnihilator.comap e.toLinearMap by
        ext n; simp [e, Submodule.mem_orthogonalBilin],
      Submodule.map_comap_eq_of_surjective e.surjective]
  have hEq : Module.finrank K (U.orthogonalBilin B) = Module.finrank K U.dualAnnihilator := by
    rw [← hMap, LinearEquiv.finrank_map_eq]
  have hsum : Module.finrank K U + Module.finrank K (U.orthogonalBilin B) = Module.finrank K M :=
    by rw [hEq, Subspace.finrank_add_finrank_dualAnnihilator_eq]
  exact ⟨hsum, by omega⟩

/-- Codimension sum rule for any nondegenerate bilinear form `B : M →ₗ[K] M →ₗ[K] K` on a
finite-dimensional space. -/
theorem finrank_add_finrank_orthogonalBilin_of_nondegenerate {M : Type v}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (B : M →ₗ[K] M →ₗ[K] K) (hB : B.Nondegenerate) (U : Submodule K M) :
    Module.finrank K U + Module.finrank K (U.orthogonalBilin B) = Module.finrank K M := by
  have : B.IsPerfPair := isPerfPair_of_nondegenerate_finiteDim B hB
  exact (finrank_orthogonalBilin_of_isPerfPair B U).1

/-- Pullback of annihilators under `f.dualMap` and complementary dual equivalence
`q.dualAnnihilator ≃ₗ[K] Module.Dual K p`. -/
theorem map_dualMap_dualAnnihilator_and_isCompl_equiv {V₂ : Type w} [AddCommGroup V₂]
    [Module K V₂] (S : Submodule K V₂) (f : V →ₗ[K] V₂) {p q : Subspace K V}
    (hpq : IsCompl p q) :
    S.dualAnnihilator.map f.dualMap = (S.comap f).dualAnnihilator ∧
    Nonempty (q.dualAnnihilator ≃ₗ[K] Module.Dual K p) :=
  ⟨Submodule.dualAnnihilator_map_dualMap_eq S f, ⟨Submodule.dualAnnihilatorEquivOfIsCompl p q hpq⟩⟩

/-- A complementary pair of subspaces `IsCompl W C` induces a dual biproduct equivalence
`V* ≃ (V ⧸ W)* × W*`. -/
theorem dual_prodEquiv_quotient_of_isCompl {W C : Subspace K V} (hWC : IsCompl W C) :
    Nonempty (Module.Dual K V ≃ₗ[K] Module.Dual K (V ⧸ W) × Module.Dual K W) := by
  let ι : W →ₗ[K] V := W.subtype
  let π : V →ₗ[K] (V ⧸ W) := W.mkQ
  let τ : V →ₗ[K] W := W.projectionOnto C hWC
  let σ : (V ⧸ W) →ₗ[K] V := C.subtype ∘ₗ (W.quotientEquivOfIsCompl C hWC).toLinearMap
  have hτ_σ (q : V ⧸ W) : τ (σ q) = 0 :=
    Submodule.projectionOnto_apply_right hWC ((W.quotientEquivOfIsCompl C hWC) q)
  have hπ_σ (q : V ⧸ W) : π (σ q) = q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change W.mkQ (C.subtype (C.projectionOnto W hWC.symm v)) = W.mkQ v
      have hsub : C.subtype (C.projectionOnto W hWC.symm v) =
          v - W.subtype (W.projectionOnto C hWC v) :=
        eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self hWC v)
      rw [hsub, map_sub]; simp
  have hsum (v : V) : ι (τ v) + σ (π v) = v := by
    have hσ : σ (π v) = C.subtype (C.projectionOnto W hWC.symm v) := by simp [π, σ]
    rw [hσ]; exact Submodule.projection_add_projection_eq_self hWC v
  refine ⟨{
    toFun := fun φ ↦ (φ.comp σ, φ.comp ι)
    map_add' := fun _ _ ↦ by ext <;> rfl
    map_smul' := fun _ _ ↦ by ext <;> rfl
    invFun := fun p ↦ p.1.comp π + p.2.comp τ
    left_inv := fun φ ↦ by
      ext v
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [← map_add, add_comm, hsum]
    right_inv := fun ⟨α, β⟩ ↦ Prod.ext
      (LinearMap.ext fun q ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, hπ_σ, hτ_σ, map_zero, add_zero])
      (LinearMap.ext fun w ↦ by
        have hπι : π (ι w) = 0 := by simp [ι, π]
        have hτι : τ (ι w) = w := Submodule.projectionOnto_apply_left hWC w
        simp only [LinearMap.comp_apply, LinearMap.add_apply, hπι, hτι, map_zero, zero_add])
  }⟩

end CodimensionDuality

/-! ### 4. Transpose Duality, Fredholm Alternative, and Erdős-Kaplansky Jump -/

section FredholmAndErdosKaplansky

variable {K : Type u} {V₁ : Type v} {V₂ : Type w}
  [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- Without finiteness assumptions, `im f = (ker f*)_⊥` and `ker f = (im f*)_⊥`, giving the
Fredholm solvability equivalences for `f` and `f.dualMap`. -/
theorem range_ker_dualCoannihilator_solvability (f : V₁ →ₗ[K] V₂) :
    LinearMap.range f = (LinearMap.ker f.dualMap).dualCoannihilator ∧
    LinearMap.ker f = (LinearMap.range f.dualMap).dualCoannihilator ∧
    (∀ y : V₂, y ∈ LinearMap.range f ↔ ∀ φ ∈ LinearMap.ker f.dualMap, φ y = 0) ∧
    (∀ ψ : Module.Dual K V₁,
      ψ ∈ LinearMap.range f.dualMap ↔ ∀ x ∈ LinearMap.ker f, ψ x = 0) := by
  have hr : LinearMap.range f = (LinearMap.ker f.dualMap).dualCoannihilator := by
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
      Subspace.dualAnnihilator_dualCoannihilator_eq]
  have hk : LinearMap.ker f = (LinearMap.range f.dualMap).dualCoannihilator := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Subspace.dualAnnihilator_dualCoannihilator_eq]
  refine ⟨hr, hk, fun y ↦ ?_, fun ψ ↦ ?_⟩
  · rw [hr, Submodule.mem_dualCoannihilator]
  · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]

/-- If `f : V₁ →ₗ[K] V₂` has finite-dimensional kernel and cokernel of equal dimension, then
`f.dualMap` also has finite-dimensional kernel and cokernel of equal dimension. -/
theorem indexZero_dualMap_of_indexZero (f : V₁ →ₗ[K] V₂)
    [FiniteDimensional K (LinearMap.ker f)]
    [FiniteDimensional K (V₂ ⧸ LinearMap.range f)]
    (hidx : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (V₂ ⧸ LinearMap.range f)) :
    FiniteDimensional K (LinearMap.ker f.dualMap) ∧
    FiniteDimensional K (Module.Dual K V₁ ⧸ LinearMap.range f.dualMap) ∧
    Module.finrank K (LinearMap.ker f.dualMap) =
      Module.finrank K (Module.Dual K V₁ ⧸ LinearMap.range f.dualMap) := by
  have hkerFin : FiniteDimensional K (LinearMap.ker f.dualMap) :=
    LinearEquiv.finiteDimensional (LinearMap.kerDualMapEquiv f).symm
  have hcokerFin : FiniteDimensional K (Module.Dual K V₁ ⧸ LinearMap.range f.dualMap) :=
    LinearEquiv.finiteDimensional (LinearMap.cokerDualMapEquiv f).symm
  have heq : Module.finrank K (LinearMap.ker f.dualMap) =
      Module.finrank K (Module.Dual K V₁ ⧸ LinearMap.range f.dualMap) := by
    rw [LinearMap.finrank_ker_dualMap_eq_finrank_quotient_range,
      LinearMap.finrank_quotient_range_dualMap, hidx]
  exact ⟨hkerFin, hcokerFin, heq⟩

/-- In any dimension, an endomorphism `T : Module.End K V₁` is a unit iff it is bijective. -/
theorem isUnit_endo_iff_bijective (T : Module.End K V₁) :
    IsUnit T ↔ Function.Bijective T := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
    · have h := congrArg u.inv hxy
      simpa [← mul_apply_eq_comp] using h
    · change (u.val * u.inv) y = y
      simp
  · intro hbij
    let e : V₁ ≃ₗ[K] V₁ := LinearEquiv.ofBijective T hbij
    refine ⟨⟨T, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext x; exact e.apply_symm_apply x
    · ext x; exact e.symm_apply_apply x

/-- **Algebraic Index-Zero Fredholm Alternative**: for any linear map `f : V₁ →ₗ[K] V₂` with
finite-dimensional kernel and cokernel of equal dimension (with no ambient finiteness on `V₁` or
`V₂`), ten injectivity, surjectivity, bijectivity, and dual-map criteria are equivalent. -/
theorem algebraicFredholmAlternative_tfae (f : V₁ →ₗ[K] V₂)
    [FiniteDimensional K (LinearMap.ker f)]
    [FiniteDimensional K (V₂ ⧸ LinearMap.range f)]
    (hidx : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (V₂ ⧸ LinearMap.range f)) :
    List.TFAE [
      Function.Bijective f,
      Function.Injective f,
      Function.Surjective f,
      LinearMap.ker f = ⊥,
      LinearMap.range f = ⊤,
      Function.Injective f.dualMap,
      Function.Surjective f.dualMap,
      Function.Bijective f.dualMap,
      LinearMap.ker f.dualMap = ⊥,
      LinearMap.range f.dualMap = ⊤
    ] := by
  have h45 : LinearMap.ker f = ⊥ ↔ LinearMap.range f = ⊤ := by
    rw [← Submodule.finrank_eq_zero (R := K), hidx,
      Module.finrank_eq_zero_iff_of_free, Submodule.Quotient.subsingleton_iff]
  tfae_have 2 ↔ 4 := LinearMap.ker_eq_bot.symm
  tfae_have 3 ↔ 5 := LinearMap.range_eq_top.symm
  tfae_have 4 ↔ 5 := h45
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.range_eq_top.mp (h45.mp (LinearMap.ker_eq_bot.mpr h))⟩⟩
  tfae_have 6 ↔ 3 := LinearMap.dualMap_injective_iff
  tfae_have 7 ↔ 2 := LinearMap.dualMap_surjective_iff
  tfae_have 8 ↔ 1 := LinearMap.dualMap_bijective_iff
  tfae_have 9 ↔ 6 := LinearMap.ker_eq_bot
  tfae_have 10 ↔ 7 := LinearMap.range_eq_top
  tfae_finish

/-- **Index-Zero Endomorphism Fredholm Alternative**: for any endomorphism `T : Module.End K V₁`
with finite-dimensional kernel and cokernel of equal dimension, invertibility and dual
invertibility are equivalent to injectivity, surjectivity, and all transpose criteria. -/
theorem fredholmAlternative_indexZero_tfae (T : Module.End K V₁)
    [FiniteDimensional K (LinearMap.ker T)]
    [FiniteDimensional K (V₁ ⧸ LinearMap.range T)]
    (hidx : Module.finrank K (LinearMap.ker T) =
      Module.finrank K (V₁ ⧸ LinearMap.range T)) :
    List.TFAE [
      IsUnit T,
      Function.Bijective T,
      Function.Injective T,
      Function.Surjective T,
      LinearMap.ker T = ⊥,
      LinearMap.range T = ⊤,
      Function.Injective T.dualMap,
      Function.Surjective T.dualMap,
      Function.Bijective T.dualMap,
      IsUnit T.dualMap
    ] := by
  have hbase := algebraicFredholmAlternative_tfae T hidx
  tfae_have 1 ↔ 2 := isUnit_endo_iff_bijective T
  tfae_have 10 ↔ 9 := isUnit_endo_iff_bijective T.dualMap
  tfae_have 2 ↔ 3 := hbase.out 1 2
  tfae_have 3 ↔ 4 := hbase.out 2 3
  tfae_have 4 ↔ 5 := hbase.out 3 4
  tfae_have 5 ↔ 6 := hbase.out 4 5
  tfae_have 6 ↔ 7 := hbase.out 5 6
  tfae_have 7 ↔ 8 := hbase.out 6 7
  tfae_have 8 ↔ 9 := hbase.out 7 8
  tfae_finish

/-- On a finite-dimensional space, every endomorphism has index zero and `dim(ker T*) = dim(ker T)`.
-/
theorem finrank_ker_and_dual_eq_quotient [FiniteDimensional K V₁] (T : Module.End K V₁) :
    Module.finrank K (LinearMap.ker T) = Module.finrank K (V₁ ⧸ LinearMap.range T) ∧
    Module.finrank K (LinearMap.ker T.dualMap) = Module.finrank K (LinearMap.ker T) := by
  have h1 : Module.finrank K (LinearMap.ker T) = Module.finrank K (V₁ ⧸ LinearMap.range T) :=
    (LinearMap.finrank_quotient_range_eq_finrank_ker T).symm
  have h2 : Module.finrank K (LinearMap.ker T.dualMap) = Module.finrank K (LinearMap.ker T) := by
    rw [LinearMap.finrank_ker_dualMap_eq_finrank_quotient_range, h1]
  exact ⟨h1, h2⟩

/-- **Finite-Dimensional Fredholm Alternative**: full TFAE characterization for any endomorphism
`T : Module.End K V₁` on a finite-dimensional vector space. -/
theorem fredholmAlternative_finiteDim_tfae [FiniteDimensional K V₁] (T : Module.End K V₁) :
    List.TFAE [
      IsUnit T,
      Function.Bijective T,
      Function.Injective T,
      Function.Surjective T,
      LinearMap.ker T = ⊥,
      LinearMap.range T = ⊤,
      Function.Injective T.dualMap,
      Function.Surjective T.dualMap,
      Function.Bijective T.dualMap,
      IsUnit T.dualMap
    ] :=
  fredholmAlternative_indexZero_tfae T (finrank_ker_and_dual_eq_quotient T).1

/-- **Erdős-Kaplansky Bidual Rank Jump** (universe-polymorphic): whenever `ℵ₀ ≤ Module.rank K V₁`,
both `lift (rank V₁) < rank V₁*` and `rank V₁* < rank V₁**` hold strictly. -/
theorem erdosKaplansky_bidual_lift_rank_jump (hinf : ℵ₀ ≤ Module.rank K V₁) :
    Cardinal.lift.{u} (Module.rank K V₁) < Module.rank K (Module.Dual K V₁) ∧
      Module.rank K (Module.Dual K V₁) <
        Module.rank K (Module.Dual K (Module.Dual K V₁)) := by
  have h₁ : Cardinal.lift.{u} (Module.rank K V₁) < Module.rank K (Module.Dual K V₁) :=
    lift_rank_lt_rank_dual hinf
  have hinfDual : ℵ₀ ≤ Module.rank K (Module.Dual K V₁) := by
    have hle : ℵ₀ ≤ Cardinal.lift.{u} (Module.rank K V₁) := by
      simpa using Cardinal.lift_le.{u, v}.mpr hinf
    exact le_trans hle h₁.le
  have h₂ : Module.rank K (Module.Dual K V₁) <
      Module.rank K (Module.Dual K (Module.Dual K V₁)) := by
    convert lift_rank_lt_rank_dual hinfDual
    rw [Cardinal.lift_id']
  exact ⟨h₁, h₂⟩

/-- No infinite-dimensional vector space over a field is reflexive, and `Module.Dual.eval` is not
surjective. -/
theorem not_isReflexive_and_not_surjective_eval_of_aleph0_le_rank (hinf : ℵ₀ ≤ Module.rank K V₁) :
    ¬ Module.IsReflexive K V₁ ∧ ¬ Function.Surjective (Module.Dual.eval K V₁) := by
  have hnr : ¬ Module.IsReflexive K V₁ := by
    intro _
    exact (not_le_of_gt (Module.rank_lt_aleph0 K V₁)) hinf
  refine ⟨hnr, fun hsurj ↦ hnr ⟨⟨Module.eval_apply_injective K, hsurj⟩⟩⟩

end FredholmAndErdosKaplansky

/-- **Erdős-Kaplansky Bidual Rank Jump** (same universe): whenever `ℵ₀ ≤ Module.rank K V`,
`Module.rank K V < Module.rank K (Module.Dual K V)` and
`Module.rank K (Module.Dual K V) < Module.rank K (Module.Dual K (Module.Dual K V))`. -/
theorem erdosKaplansky_bidual_rank_jump {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (hinf : ℵ₀ ≤ Module.rank K V) :
    Module.rank K V < Module.rank K (Module.Dual K V) ∧
      Module.rank K (Module.Dual K V) < Module.rank K (Module.Dual K (Module.Dual K V)) :=
  ⟨rank_lt_rank_dual hinf, (erdosKaplansky_bidual_lift_rank_jump hinf).2⟩

/-- Combined finite-dimensional transpose duality, codimension duality, Fredholm alternative, and
infinite-dimensional Erdős-Kaplansky bidual rank jump. -/
theorem transposeRange_eq_kerAnnihilator_finiteDim
    {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : Module.End K V) (W : Subspace K V) :
    LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator ∧
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator ∧
    Module.finrank K W.dualAnnihilator = Module.finrank K V - Module.finrank K W ∧
    List.TFAE [
      IsUnit T,
      Function.Bijective T,
      Function.Injective T,
      Function.Surjective T,
      LinearMap.ker T = ⊥,
      LinearMap.range T = ⊤,
      Function.Injective T.dualMap,
      Function.Surjective T.dualMap,
      Function.Bijective T.dualMap,
      IsUnit T.dualMap
    ] ∧
    (∀ (Vinf : Type u) [AddCommGroup Vinf] [Module K Vinf],
      ℵ₀ ≤ Module.rank K Vinf →
        Module.rank K Vinf < Module.rank K (Module.Dual K Vinf) ∧
        Module.rank K (Module.Dual K Vinf) <
          Module.rank K (Module.Dual K (Module.Dual K Vinf))) :=
  ⟨LinearMap.range_dualMap_eq_dualAnnihilator_ker T,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range T,
    finrank_dualAnnihilator_eq_sub W,
    fredholmAlternative_finiteDim_tfae T,
    fun _ _ _ hinf ↦ erdosKaplansky_bidual_rank_jump hinf⟩

/-! ### 5. Non-Degenerate Concrete Witnesses (`ℚ²`, `Fin 2 → ℚ`, and `ℕ →₀ ℚ`) -/

section ConcreteWitnesses

/-- Standard dot-product bilinear pairing on `ℚ × ℚ`. -/
def ratProdDotBilin : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by simp; ring) (fun c x y ↦ by simp; ring)
    (fun x y₁ y₂ ↦ by simp; ring) (fun c x y ↦ by simp; ring)

/-- Definitional unfolding of `ratProdDotBilin`. -/
theorem ratProdDotBilin_def :
    ratProdDotBilin =
      LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 + x.2 * y.2)
        (fun x₁ x₂ y ↦ by simp; ring) (fun c x y ↦ by simp; ring)
        (fun x y₁ y₂ ↦ by simp; ring) (fun c x y ↦ by simp; ring) := by
  rfl

/-- Evaluation formula for `ratProdDotBilin`. -/
@[simp, grind =]
theorem ratProdDotBilin_apply (x y : ℚ × ℚ) :
    ratProdDotBilin x y = x.1 * y.1 + x.2 * y.2 := by rfl

/-- `ratProdDotBilin` is nondegenerate and a perfect pairing on `ℚ × ℚ`. -/
theorem nondegenerate_and_isPerfPair_ratProdDotBilin :
    ratProdDotBilin.Nondegenerate ∧ ratProdDotBilin.IsPerfPair := by
  have hnd : ratProdDotBilin.Nondegenerate := by
    refine ⟨fun ⟨x₁, x₂⟩ hx ↦ Prod.ext (by simpa using hx (1, 0)) (by simpa using hx (0, 1)),
      fun ⟨y₁, y₂⟩ hy ↦ Prod.ext (by simpa using hy (1, 0)) (by simpa using hy (0, 1))⟩
  exact ⟨hnd, isPerfPair_of_nondegenerate_finiteDim ratProdDotBilin hnd⟩

/-- Upper triangular `2 × 2` unipotent matrix over `ℚ`. -/
def finTwoUpperUnitMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i ≤ j then (1 : ℚ) else 0

/-- Definitional unfolding of `finTwoUpperUnitMatrix`. -/
theorem finTwoUpperUnitMatrix_def :
    finTwoUpperUnitMatrix = Matrix.of fun i j : Fin 2 ↦ if i ≤ j then (1 : ℚ) else 0 := by rfl

/-- There exists a nondegenerate, non-symmetric bilinear pairing on `Fin 2 → ℚ` represented by
`finTwoUpperUnitMatrix`. -/
theorem nondegenerate_finTwoUpperUnitPairing :
    ∃ B : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ,
      (∀ v w : Fin 2 → ℚ,
        B v w = ∑ i : Fin 2, ∑ j : Fin 2, v i * finTwoUpperUnitMatrix i j * w j) ∧
      B.Nondegenerate ∧ ¬ B.IsSymm := by
  have hdet : finTwoUpperUnitMatrix.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [finTwoUpperUnitMatrix]
  have hmat : finTwoUpperUnitMatrix.Nondegenerate :=
    Matrix.nondegenerate_iff_det_ne_zero.mpr hdet
  have hnd : (Matrix.toBilin' finTwoUpperUnitMatrix).Nondegenerate := by
    refine ⟨fun v hv ↦ hmat.eq_zero_of_ortho fun w ↦ ?_,
      fun w hw ↦ hmat.eq_zero_of_ortho' fun v ↦ ?_⟩
    · simpa [Matrix.toBilin'_apply'] using hv w
    · simpa [Matrix.toBilin'_apply'] using hw v
  have hnsymm : ¬ LinearMap.IsSymm (Matrix.toBilin' finTwoUpperUnitMatrix) := by
    intro hsymm
    have h01 := hsymm.eq (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1)
    simp only [Matrix.toBilin'_single, finTwoUpperUnitMatrix, Matrix.of_apply] at h01
    have hle0 : ∀ j : Fin 2, (0 : Fin 2) ≤ j := fun j ↦ by fin_cases j <;> decide
    have hnot10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
    simp only [hle0 1, ↓reduceIte, hnot10] at h01
    exact one_ne_zero h01
  have heval (v w : Fin 2 → ℚ) :
      Matrix.toBilin' finTwoUpperUnitMatrix v w =
        ∑ i : Fin 2, ∑ j : Fin 2, v i * finTwoUpperUnitMatrix i j * w j := by
    simp only [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact ⟨Matrix.toBilin' finTwoUpperUnitMatrix, heval, hnd, hnsymm⟩

/-- The coordinate line spanned by `(1, 0)` in `ℚ × ℚ`. -/
def ratProdFstLine : Subspace ℚ (ℚ × ℚ) :=
  Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}

/-- Definitional unfolding of `ratProdFstLine`. -/
theorem ratProdFstLine_def :
    ratProdFstLine = Submodule.span ℚ {((1 : ℚ), (0 : ℚ))} := by rfl

/-- Under `ratProdDotBilin`, orthogonal annihilator and bipolar behavior on `ratProdFstLine` match
the second coordinate line and `dim W = dim W^⊥ = 1`. -/
theorem ratProdFstLine_bipolar_and_codim :
    ratProdFstLine.orthogonalBilin ratProdDotBilin = Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} ∧
    (ratProdFstLine.orthogonalBilin ratProdDotBilin).orthogonalBilin ratProdDotBilin.flip =
      ratProdFstLine ∧
    Module.finrank ℚ ratProdFstLine = 1 ∧
    Module.finrank ℚ ratProdFstLine.dualAnnihilator = 1 ∧
    Module.finrank ℚ ratProdFstLine + Module.finrank ℚ ratProdFstLine.dualAnnihilator =
      Module.finrank ℚ (ℚ × ℚ) := by
  have hright : ratProdFstLine.orthogonalBilin ratProdDotBilin =
      Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
    ext ⟨y₁, y₂⟩
    rw [Submodule.mem_orthogonalBilin, Submodule.mem_span_singleton]
    constructor
    · intro hy
      have hy1 : y₁ = 0 := by simpa using hy (1, 0) (Submodule.subset_span (Set.mem_singleton _))
      exact ⟨y₂, by ext <;> simp [hy1]⟩
    · rintro ⟨c, hc⟩ x hx
      rw [← hc]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp
  have : ratProdDotBilin.IsPerfPair := nondegenerate_and_isPerfPair_ratProdDotBilin.2
  have hbip := orthogonalBilin_flip_orthogonalBilin_of_isPerfPair ratProdDotBilin ratProdFstLine
  have h10 : ((1 : ℚ), (0 : ℚ)) ≠ 0 := by simp
  have hf : Module.finrank ℚ ratProdFstLine = 1 := by
    rw [ratProdFstLine_def]; exact finrank_span_singleton h10
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq ratProdFstLine
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hann : Module.finrank ℚ ratProdFstLine.dualAnnihilator = 1 := by linarith
  exact ⟨hright, hbip, hf, hann, hsum⟩

/-- Singular rank-1 coordinate projection `(x, y) ↦ (x, 0)` on `ℚ × ℚ`. -/
def ratProdProjFst : Module.End ℚ (ℚ × ℚ) :=
  LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- Definitional unfolding of `ratProdProjFst`. -/
theorem ratProdProjFst_def :
    ratProdProjFst = LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ := by rfl

/-- Evaluation formula for `ratProdProjFst`. -/
@[simp, grind =]
theorem ratProdProjFst_apply (p : ℚ × ℚ) : ratProdProjFst p = (p.1, 0) := by rfl

/-- `ratProdProjFst` is a singular Fredholm witness on `ℚ²` with nontrivial kernel, proper range,
and transpose duality. -/
theorem ratProdProjFst_singular_and_duality :
    ¬ IsUnit ratProdProjFst ∧
    LinearMap.ker ratProdProjFst ≠ ⊥ ∧
    LinearMap.range ratProdProjFst ≠ ⊤ ∧
    LinearMap.range ratProdProjFst.dualMap = (LinearMap.ker ratProdProjFst).dualAnnihilator ∧
    LinearMap.ker ratProdProjFst.dualMap = (LinearMap.range ratProdProjFst).dualAnnihilator := by
  have hnot : ¬ IsUnit ratProdProjFst := by
    intro hu
    have hinj := ((isUnit_endo_iff_bijective ratProdProjFst).mp hu).1
    have hzero : ratProdProjFst ((0 : ℚ), (1 : ℚ)) = ratProdProjFst ((0 : ℚ), (0 : ℚ)) := by simp
    have hne : ((0 : ℚ), (1 : ℚ)) ≠ ((0 : ℚ), (0 : ℚ)) := by simp
    exact hne (hinj hzero)
  have hker : LinearMap.ker ratProdProjFst ≠ ⊥ := by
    intro hbot
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker ratProdProjFst := by simp [LinearMap.mem_ker]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  have hrange : LinearMap.range ratProdProjFst ≠ ⊤ := by
    intro htop
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.range ratProdProjFst := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨⟨x, y⟩, hxy⟩ := hmem
    exact one_ne_zero (congrArg Prod.snd hxy).symm
  exact ⟨hnot, hker, hrange, LinearMap.range_dualMap_eq_dualAnnihilator_ker ratProdProjFst,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range ratProdProjFst⟩

/-- Invertible upper-triangular shear `(x, y) ↦ (x + y, y)` on `ℚ × ℚ`. -/
def ratProdShear : Module.End ℚ (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)

/-- Definitional unfolding of `ratProdShear`. -/
theorem ratProdShear_def :
    ratProdShear = (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ) := by
  rfl

/-- Evaluation formula for `ratProdShear`. -/
@[simp, grind =]
theorem ratProdShear_apply (p : ℚ × ℚ) : ratProdShear p = (p.1 + p.2, p.2) := by rfl

/-- `ratProdShear` is invertible (a positive Fredholm witness on `ℚ²`), hence has trivial kernel
and full range. -/
theorem ratProdShear_isUnit_ker_and_range :
    IsUnit ratProdShear ∧ LinearMap.ker ratProdShear = ⊥ ∧ LinearMap.range ratProdShear = ⊤ := by
  let invShear : Module.End ℚ (ℚ × ℚ) :=
    (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)
  have hu : IsUnit ratProdShear := by
    refine ⟨⟨ratProdShear, invShear, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext <;> simp [invShear]
    · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext <;> simp [invShear]
  have htfae := fredholmAlternative_finiteDim_tfae ratProdShear
  exact ⟨hu, (htfae.out 1 5).mp hu, (htfae.out 1 6).mp hu⟩

/-- The `ℚ`-ranks of `ℕ →₀ ℚ` and `(ℕ →₀ ℚ) × (ℕ →₀ ℚ)` equal `ℵ₀`. -/
theorem finsuppNatRat_rank_eq_aleph0 :
    Module.rank ℚ (ℕ →₀ ℚ) = ℵ₀ ∧ Module.rank ℚ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ)) = ℵ₀ := by
  have hr : Module.rank ℚ (ℕ →₀ ℚ) = ℵ₀ := by
    have h := (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)).mk_eq_rank''
    simp [← h]
  have hp : Module.rank ℚ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ)) = ℵ₀ := by
    rw [rank_prod', hr, Cardinal.add_eq_self le_rfl]
  exact ⟨hr, hp⟩

/-- Explicit Erdős-Kaplansky strict cardinal jump, non-reflexivity, and non-surjective evaluation
witness on `ℕ →₀ ℚ`. -/
theorem finsuppNatRat_erdosKaplansky_jump :
    Module.rank ℚ (ℕ →₀ ℚ) < Module.rank ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) ∧
    Module.rank ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) <
      Module.rank ℚ (Module.Dual ℚ (Module.Dual ℚ (ℕ →₀ ℚ))) ∧
    ¬ Module.IsReflexive ℚ (ℕ →₀ ℚ) ∧
    ¬ Function.Surjective (Module.Dual.eval ℚ (ℕ →₀ ℚ)) := by
  have hinf : ℵ₀ ≤ Module.rank ℚ (ℕ →₀ ℚ) := finsuppNatRat_rank_eq_aleph0.1.ge
  have hj := erdosKaplansky_bidual_rank_jump hinf
  have hnr := not_isReflexive_and_not_surjective_eval_of_aleph0_le_rank hinf
  exact ⟨hj.1, hj.2, hnr.1, hnr.2⟩

/-- Coordinate-functional span inside `(ℕ →₀ ℚ)*` generated by `Finsupp.lapply n`. -/
noncomputable def finsuppNatRatCoordSubspace : Subspace ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) :=
  Submodule.span ℚ (Set.range fun n : ℕ ↦ (Finsupp.lapply n : Module.Dual ℚ (ℕ →₀ ℚ)))

/-- Definitional unfolding of `finsuppNatRatCoordSubspace`. -/
theorem finsuppNatRatCoordSubspace_def :
    finsuppNatRatCoordSubspace =
      Submodule.span ℚ (Set.range fun n : ℕ ↦ (Finsupp.lapply n : Module.Dual ℚ (ℕ →₀ ℚ))) := by
  rfl

/-- The constant-sum linear functional `f ↦ ∑ n, f n` on `ℕ →₀ ℚ`. -/
noncomputable def finsuppNatRatConstSum : Module.Dual ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun _ : ℕ ↦ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)

/-- Definitional unfolding of `finsuppNatRatConstSum`. -/
theorem finsuppNatRatConstSum_def :
    finsuppNatRatConstSum = Finsupp.lsum ℚ fun _ : ℕ ↦ (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by rfl

/-- Evaluating `finsuppNatRatConstSum` on `Finsupp.single n 1` gives `1`. -/
@[simp, grind =]
theorem finsuppNatRatConstSum_single (n : ℕ) :
    finsuppNatRatConstSum (Finsupp.single n (1 : ℚ)) = 1 := by simp [finsuppNatRatConstSum]

/-- `finsuppNatRatCoordSubspace` is a proper subspace whose coannihilator is `⊥`, so its double
annihilator is `⊤`. -/
theorem finsuppNatRatCoordSubspace_strict_bipolar :
    finsuppNatRatConstSum ∉ finsuppNatRatCoordSubspace ∧
    finsuppNatRatCoordSubspace < ⊤ ∧
    finsuppNatRatCoordSubspace.dualCoannihilator = ⊥ ∧
    finsuppNatRatCoordSubspace.dualCoannihilator.dualAnnihilator = ⊤ ∧
    finsuppNatRatCoordSubspace <
      finsuppNatRatCoordSubspace.dualCoannihilator.dualAnnihilator := by
  have hnot : finsuppNatRatConstSum ∉ finsuppNatRatCoordSubspace := by
    have hvanish : ∀ φ ∈ finsuppNatRatCoordSubspace,
        ∃ N : ℕ, ∀ k ≥ N, φ (Finsupp.single k (1 : ℚ)) = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨n, rfl⟩ := hψ
        refine ⟨n + 1, fun k hk ↦ ?_⟩
        have hne : n ≠ k := by omega
        simp [Finsupp.single_eq_of_ne hne]
      | zero => exact ⟨0, fun _ _ ↦ rfl⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨N₁, hN₁⟩ := ih₁
        obtain ⟨N₂, hN₂⟩ := ih₂
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        simp [hN₁ k (le_trans (le_max_left _ _) hk), hN₂ k (le_trans (le_max_right _ _) hk)]
      | smul c _ _ ih =>
        obtain ⟨N, hN⟩ := ih
        exact ⟨N, fun k hk ↦ by simp [hN k hk]⟩
    intro hmem
    obtain ⟨N, hN⟩ := hvanish finsuppNatRatConstSum hmem
    have h1 := hN N le_rfl
    rw [finsuppNatRatConstSum_single] at h1
    exact one_ne_zero h1
  have hlt : finsuppNatRatCoordSubspace < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hnot (htop ▸ Submodule.mem_top)
  have hcoann : finsuppNatRatCoordSubspace.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun f hf ↦ ?_
    rw [Submodule.mem_bot]
    rw [Submodule.mem_dualCoannihilator] at hf
    ext n
    exact hf (Finsupp.lapply n) (Submodule.subset_span ⟨n, rfl⟩)
  have hbip : finsuppNatRatCoordSubspace.dualCoannihilator.dualAnnihilator = ⊤ := by
    rw [hcoann, Submodule.dualAnnihilator_bot]
  exact ⟨hnot, hlt, hcoann, hbip, hbip.symm ▸ hlt⟩

/-- The discrete topology on `ℚ` satisfies `T1Space`, witnessing satisfiability of `@T1Space ℚ τ`.
-/
theorem discreteTopology_t1Space_rat : @T1Space ℚ ⊥ :=
  @T1Space.mk ℚ ⊥ fun a ↦ @IsClosed.mk ℚ ⊥ {a} trivial

/-- In the weak-* topology on `(ℕ →₀ ℚ)*` for any `T1Space` topology `τQ` on `ℚ`,
`finsuppNatRatCoordSubspace` is dense and not weak-* closed. -/
theorem finsuppNatRatCoordSubspace_weakStar_dense_and_not_closed
    (τQ : TopologicalSpace ℚ) (htQ : @T1Space ℚ τQ) :
    closure[(@WeakBilin.instTopologicalSpace ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) τQ _ _ _ _ _
        (LinearMap.id : Module.Dual ℚ (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
        TopologicalSpace (Module.Dual ℚ (ℕ →₀ ℚ)))]
      (finsuppNatRatCoordSubspace : Set (Module.Dual ℚ (ℕ →₀ ℚ))) = Set.univ ∧
    ¬ IsClosed[(@WeakBilin.instTopologicalSpace ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) τQ _ _ _ _ _
        (LinearMap.id : Module.Dual ℚ (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
        TopologicalSpace (Module.Dual ℚ (ℕ →₀ ℚ)))]
      (finsuppNatRatCoordSubspace : Set (Module.Dual ℚ (ℕ →₀ ℚ))) := by
  have hbip := finsuppNatRatCoordSubspace_strict_bipolar.2.2.2.1
  have hlt := finsuppNatRatCoordSubspace_strict_bipolar.2.1
  have hcl : closure[(@WeakBilin.instTopologicalSpace ℚ (Module.Dual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)
      τQ _ _ _ _ _ (LinearMap.id : Module.Dual ℚ (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
      TopologicalSpace (Module.Dual ℚ (ℕ →₀ ℚ)))]
      (finsuppNatRatCoordSubspace : Set (Module.Dual ℚ (ℕ →₀ ℚ))) = Set.univ := by
    rw [@closure_weakStar_eq_dualAnnihilator_dualCoannihilator ℚ (ℕ →₀ ℚ) _ _ _ τQ htQ,
      hbip, Submodule.top_coe]
    rfl
  refine ⟨hcl, fun hclosed ↦ ?_⟩
  rw [@isClosed_weakStar_iff ℚ (ℕ →₀ ℚ) _ _ _ τQ htQ, hbip] at hclosed
  exact hlt.ne hclosed.symm

/-- The canonical unilateral right shift `Module.End.finsuppRightShift` on `ℕ →₀ ℚ` is injective,
not surjective, and its transpose has nontrivial kernel containing `Finsupp.lapply 0`. -/
theorem finsuppNatRatRightShift_injective_not_surjective :
    ∃ R : Module.End ℚ (ℕ →₀ ℚ),
      (∀ n : ℕ, ∀ c : ℚ, R (Finsupp.single n c) = Finsupp.single (n + 1) c) ∧
      Function.Injective R ∧
      ¬ Function.Surjective R ∧
      LinearMap.ker R.dualMap ≠ ⊥ := by
  let R : Module.End ℚ (ℕ →₀ ℚ) := Module.End.finsuppRightShift
  have hsingle (n : ℕ) (c : ℚ) : R (Finsupp.single n c) = Finsupp.single (n + 1) c :=
    Module.End.finsuppRightShift_single n c
  have hinj : Function.Injective R :=
    Function.LeftInverse.injective (g := (Module.End.finsuppLeftShift : Module.End ℚ (ℕ →₀ ℚ)))
      fun f ↦ LinearMap.congr_fun Module.End.finsuppLeftShift_comp_finsuppRightShift f
  have hnsurj : ¬ Function.Surjective R := by
    rintro hsurj
    obtain ⟨f, hf⟩ := hsurj (Finsupp.single 0 (1 : ℚ))
    have hzero := Module.End.finsuppRightShift_apply_zero f
    change R f 0 = 0 at hzero
    rw [hf, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  have hker : LinearMap.ker R.dualMap ≠ ⊥ := by
    have hmem : (Finsupp.lapply 0 : Module.Dual ℚ (ℕ →₀ ℚ)) ∈ LinearMap.ker R.dualMap := by
      rw [LinearMap.mem_ker]
      ext n
      simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        Finsupp.lapply_apply, hsingle, LinearMap.zero_apply, Finsupp.single_eq_of_ne
          (Nat.succ_ne_zero n).symm]
    have hne : (Finsupp.lapply 0 : Module.Dual ℚ (ℕ →₀ ℚ)) ≠ 0 := by
      intro hzero
      have h1 := DFunLike.congr_fun hzero (Finsupp.single 0 (1 : ℚ))
      simp at h1
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne hmem
  exact ⟨R, hsingle, hinj, hnsurj, hker⟩

end ConcreteWitnesses

end PaperLib.LinearAlgebra.Dual
