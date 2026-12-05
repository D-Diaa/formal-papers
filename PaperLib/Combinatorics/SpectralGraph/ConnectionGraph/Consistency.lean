/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConnectionGraph.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.TFAE

/-!
# Holonomy Fixed Subspaces, Tree Gauge Normalization, and Spectral Consistency

Holonomy fixed-point geometry and spectral consistency characterization for orthogonal connection
graphs `(G, σ)` (`SimpleGraph.OrthogonalConnection`):

1. **Based and unbased holonomy fixed subspaces and constant vertex fields**:
   `SimpleGraph.OrthogonalConnection.basedHolonomySubspace`,
   `SimpleGraph.OrthogonalConnection.unbasedHolonomySubspace`, and
   `SimpleGraph.constVertexFieldSubspace`.
2. **Evaluation isomorphism**: on preconnected graphs, evaluation at a basepoint `v₀` yields linear
   isomorphisms `ker (∇_σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀` and
   `ker (L_σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀` (for symmetric positive weights), and equality of
   based and unbased fixed subspaces when holonomies commute or `d ≤ 1`.
3. **2D $K_3$ counterexample**: `SimpleGraph.k3UnbasedCounterexample` shows `dim ker (∇_σ) = 1 =
   dim W^σ_0` while `W^σ_all = ⊥`.
4. **Spanning-walk gauge normalization**: `SimpleGraph.spanningWalkGauge` switches `σ` to `ω` with
   `ω_{P_i} = 1`, `W^ω_all = W^ω_{v₀} = W^σ_{v₀}`, and `ker (∇_ω) = constVertexFieldSubspace V
   W^ω_all`.
5. **Divergence solvability**: characterizations of `range (div_σ)` and `range (div_ω)` via
   orthogonality to parallel-transported or constant holonomy-fixed fields.
6. **Chung–Zhao–Kempton five-way spectral TFAE**: consistency of `(G, σ)` on a finite nonempty
   connected graph with symmetric positive weights is equivalent to `dim ker (L_σ) = d`,
   `charpoly (L_σ) = charpoly (Δ_w) ^ d` (equivalently eigenvalue multiset replication by `d`),
   existence of a parallel-transport-invariant vertex gauge, and switching equivalence to the
   trivial connection.

## Main declarations

- `SimpleGraph.OrthogonalConnection.basedHolonomySubspace`,
  `SimpleGraph.OrthogonalConnection.unbasedHolonomySubspace`,
  `SimpleGraph.constVertexFieldSubspace`, `SimpleGraph.constVertexFieldSubspaceEquiv`,
  `SimpleGraph.finrank_constVertexFieldSubspace`.
- `SimpleGraph.mem_ker_connGradLinearMap_walkAct`, `SimpleGraph.connGradKerEquivBasedHolonomy`,
  `SimpleGraph.finrank_ker_connGradLinearMap_eq`, `SimpleGraph.finrank_ker_connGradLinearMap_le`,
  `SimpleGraph.connLapKerEquivBasedHolonomy`, `SimpleGraph.finrank_ker_connLapLinearMap_eq`,
  `SimpleGraph.finrank_ker_connLapLinearMap_le`,
  `SimpleGraph.OrthogonalConnection.unbasedHolonomySubspace_eq_based_of_commute`,
  `SimpleGraph.OrthogonalConnection.unbasedHolonomySubspace_eq_based_of_le_one`.
- `SimpleGraph.k3UnbasedCounterexample`,
  `SimpleGraph.finrank_ker_connGradLinearMap_k3UnbasedCounterexample`,
  `SimpleGraph.finrank_basedHolonomySubspace_k3UnbasedCounterexample`,
  `SimpleGraph.unbasedHolonomySubspace_k3UnbasedCounterexample`.
- `SimpleGraph.spanningWalkGauge`, `SimpleGraph.walkProd_switch_spanningWalkGauge`,
  `SimpleGraph.walkAct_switch_spanningWalkGauge`,
  `SimpleGraph.basedHolonomySubspace_switch_spanningWalkGauge`,
  `SimpleGraph.unbasedHolonomySubspace_switch_spanningWalkGauge`,
  `SimpleGraph.unbasedHolonomySubspace_le_switch_spanningWalkGauge`,
  `SimpleGraph.constVertexFieldSubspace_switch_spanningWalkGauge_eq_ker`,
  `SimpleGraph.exists_gauge_constVertexFieldSubspace_eq_ker`.
- `SimpleGraph.mem_range_connDivLinearMap_iff_walkAct`,
  `SimpleGraph.mem_range_connDivLinearMap_switch_iff`,
  `SimpleGraph.mem_range_connDivLinearMap_switch_of_sum_eq_zero`,
  `SimpleGraph.range_connDivLinearMap_eq_ker_connLapLinearMap_orthogonal`.
- `SimpleGraph.charpoly_connLapMatrix_trivial`, `SimpleGraph.charpoly_connLapMatrix_switch`,
  `SimpleGraph.charpoly_connLapMatrix_eq_pow_iff_eigenvalues`,
  `SimpleGraph.connLapMatrix_consistency_tfae`,
  `SimpleGraph.isConsistent_iff_finrank_ker_toEuclideanLin`,
  `SimpleGraph.isConsistent_iff_eigenvalues_connLapMatrix`, and `K_3` consistency witnesses.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Based and Unbased Holonomy Fixed Subspaces and Constant Fields -/

namespace OrthogonalConnection

section HolonomySubspaces
variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The based holonomy fixed-point subspace at `v₀ : V`: vectors in `ℝ^d` fixed by
`σ.walkAct c` for every closed walk `c` based at `v₀`. -/
noncomputable def basedHolonomySubspace (σ : G.OrthogonalConnection d) (v₀ : V) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ c : G.Walk v₀ v₀, σ.walkAct c x = x}
  zero_mem' c := σ.walkAct_zero c
  add_mem' hx hy c := by rw [σ.walkAct_add, hx c, hy c]
  smul_mem' r x hx c := by rw [σ.walkAct_smul, hx c]

lemma basedHolonomySubspace_def (σ : G.OrthogonalConnection d) (v₀ : V) :
    (σ.basedHolonomySubspace v₀ : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ c : G.Walk v₀ v₀, σ.walkAct c x = x} := rfl

@[simp, grind =] lemma mem_basedHolonomySubspace_iff (σ : G.OrthogonalConnection d) (v₀ : V)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ σ.basedHolonomySubspace v₀ ↔ ∀ c : G.Walk v₀ v₀, σ.walkAct c x = x := Iff.rfl

@[simp] theorem basedHolonomySubspace_trivial (v₀ : V) :
    (trivial G d).basedHolonomySubspace v₀ = ⊤ := by
  ext x; simp

/-- `σ.basedHolonomySubspace v₀ = ⊤` if and only if every closed walk based at `v₀` has
trivial holonomy. -/
theorem basedHolonomySubspace_eq_top_iff (σ : G.OrthogonalConnection d) (v₀ : V) :
    σ.basedHolonomySubspace v₀ = ⊤ ↔ ∀ c : G.Walk v₀ v₀, σ.walkProd c = 1 := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun h c ↦ Subtype.ext ?_, fun h x c ↦ by rw [walkAct_def, h c]; simp⟩
  ext r s
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z r) (h (EuclideanSpace.single s 1) c)
  rw [walkAct_def] at hx
  change ((σ.walkProd c).1 *ᵥ (EuclideanSpace.single s (1 : ℝ)).ofLp) r = _ at hx
  simpa [EuclideanSpace.single, Matrix.mulVec_single, Matrix.one_apply] using hx

/-- The unbased holonomy fixed-point subspace: vectors in `ℝ^d` fixed by `σ.walkAct c` for
every closed walk `c` based at every vertex `u : V`. -/
noncomputable def unbasedHolonomySubspace (σ : G.OrthogonalConnection d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ (u : V) (c : G.Walk u u), σ.walkAct c x = x}
  zero_mem' u c := σ.walkAct_zero c
  add_mem' hx hy u c := by rw [σ.walkAct_add, hx u c, hy u c]
  smul_mem' r x hx u c := by rw [σ.walkAct_smul, hx u c]

lemma unbasedHolonomySubspace_def (σ : G.OrthogonalConnection d) :
    (σ.unbasedHolonomySubspace : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ (u : V) (c : G.Walk u u), σ.walkAct c x = x} := rfl

@[simp, grind =] lemma mem_unbasedHolonomySubspace_iff (σ : G.OrthogonalConnection d)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ σ.unbasedHolonomySubspace ↔ ∀ (u : V) (c : G.Walk u u), σ.walkAct c x = x := Iff.rfl

/-- The unbased holonomy fixed-point subspace is contained in every based holonomy fixed-point
subspace. -/
theorem unbasedHolonomySubspace_le_based (σ : G.OrthogonalConnection d) (v₀ : V) :
    σ.unbasedHolonomySubspace ≤ σ.basedHolonomySubspace v₀ :=
  fun _ hx c ↦ hx v₀ c

/-- `σ.unbasedHolonomySubspace` is the infimum of `σ.basedHolonomySubspace u` over all `u : V`. -/
theorem unbasedHolonomySubspace_eq_iInf (σ : G.OrthogonalConnection d) :
    σ.unbasedHolonomySubspace = ⨅ u : V, σ.basedHolonomySubspace u := by
  ext x; simp

@[simp] theorem unbasedHolonomySubspace_trivial : (trivial G d).unbasedHolonomySubspace = ⊤ := by
  ext x; simp
end HolonomySubspaces
end OrthogonalConnection

section ConstVertexField

/-- The subspace of constant `ℝ^d`-valued vertex fields on `V` taking values in `A`. -/
def constVertexFieldSubspace (V : Type*) {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (EuclideanField V d) where
  carrier := {f | ∃ a ∈ A, ∀ i : V, f i = a}
  zero_mem' := ⟨0, A.zero_mem, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨a, ha, hfa⟩ ⟨b, hb, hgb⟩
    exact ⟨a + b, A.add_mem ha hb, fun i ↦ by simp [hfa i, hgb i]⟩
  smul_mem' := by
    rintro r f ⟨a, ha, hfa⟩
    exact ⟨r • a, A.smul_mem r ha, fun i ↦ by simp [hfa i]⟩

lemma constVertexFieldSubspace_def (V : Type*) {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (constVertexFieldSubspace V A : Set (EuclideanField V d)) =
      {f | ∃ a ∈ A, ∀ i : V, f i = a} := rfl

@[simp, grind =] lemma mem_constVertexFieldSubspace_iff (V : Type*) {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : EuclideanField V d) :
    f ∈ constVertexFieldSubspace V A ↔ ∃ a ∈ A, ∀ i : V, f i = a := Iff.rfl

/-- `constVertexFieldSubspace V` is monotone in the target fiber subspace `A`. -/
theorem constVertexFieldSubspace_mono (V : Type*) {d : ℕ}
    {A B : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hAB : A ≤ B) :
    constVertexFieldSubspace V A ≤ constVertexFieldSubspace V B := by
  rintro f ⟨a, ha, hfa⟩; exact ⟨a, hAB ha, hfa⟩

/-- On a nonempty vertex type `V`, `constVertexFieldSubspace V A` is linearly equivalent to `A`
via evaluation at an arbitrary vertex. -/
noncomputable def constVertexFieldSubspaceEquiv (V : Type*) [Nonempty V] {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : constVertexFieldSubspace V A ≃ₗ[ℝ] A where
  toFun f :=
    ⟨f.1 (Classical.arbitrary V), by
      obtain ⟨a, ha, hfa⟩ := (mem_constVertexFieldSubspace_iff V A f.1).mp f.2
      rwa [hfa (Classical.arbitrary V)]⟩
  invFun a := ⟨WithLp.toLp 2 (fun _ : V ↦ a.1), ⟨a.1, a.2, fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext i r
    obtain ⟨a, _, hfa⟩ := (mem_constVertexFieldSubspace_iff V A f.1).mp f.2
    simp [hfa i, hfa (Classical.arbitrary V)]
  right_inv a := rfl

@[simp, grind =] lemma constVertexFieldSubspaceEquiv_apply (V : Type*) [Nonempty V] {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : constVertexFieldSubspace V A) :
    (constVertexFieldSubspaceEquiv V A f).1 = f.1 (Classical.arbitrary V) := rfl

@[simp, grind =] lemma constVertexFieldSubspaceEquiv_symm_apply (V : Type*) [Nonempty V] {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a : A) (i : V) :
    ((constVertexFieldSubspaceEquiv V A).symm a).1 i = a.1 := rfl

/-- On a nonempty vertex type `V`, `constVertexFieldSubspace V A` has the same dimension as `A`. -/
theorem finrank_constVertexFieldSubspace (V : Type*) [Nonempty V] {d : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (constVertexFieldSubspace V A) = Module.finrank ℝ A :=
  (constVertexFieldSubspaceEquiv V A).finrank_eq
end ConstVertexField

/-! ### 2. Evaluation Isomorphism Onto the Based Holonomy Fixed Subspace -/

section KernelHolonomyIso

/-- Any vector field in `ker (G.connGradLinearMap σ)` transports along every walk `p : G.Walk u v`
via `f u = σ.walkAct p (f v)`. -/
theorem mem_ker_connGradLinearMap_walkAct {V : Type*} {d : ℕ} [LinearOrder V]
    {G : SimpleGraph V} {σ : G.OrthogonalConnection d} {f : EuclideanField V d}
    (hf : f ∈ LinearMap.ker (G.connGradLinearMap σ)) {u v : V} (p : G.Walk u v) :
    f u = σ.walkAct p (f v) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [OrthogonalConnection.walkAct_cons, ← ih, (G.mem_ker_connGradLinearMap_iff σ f).mp hf h]

private lemma walkAct_eq_of_mem_basedHolonomySubspace {V : Type*} {d : ℕ} {G : SimpleGraph V}
    {σ : G.OrthogonalConnection d} {v₀ : V} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ σ.basedHolonomySubspace v₀) {i : V} (p q : G.Walk i v₀) :
    σ.walkAct p x = σ.walkAct q x := by
  have hloop : σ.walkAct (p.reverse.append q) x = x :=
    (σ.mem_basedHolonomySubspace_iff v₀ x).mp hx (p.reverse.append q)
  rw [σ.walkAct_append] at hloop
  calc σ.walkAct p x = σ.walkAct p (σ.walkAct p.reverse (σ.walkAct q x)) := by rw [hloop]
    _ = σ.walkAct q x := σ.walkAct_walkAct_reverse p _

section GradIso
variable {V : Type*} {d : ℕ} [LinearOrder V] (G : SimpleGraph V) (σ : G.OrthogonalConnection d)

/-- On a preconnected graph `G`, evaluation at a basepoint `v₀` is a linear equivalence
`LinearMap.ker (G.connGradLinearMap σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀`. -/
noncomputable def connGradKerEquivBasedHolonomy (hconn : G.Preconnected) (v₀ : V) :
    LinearMap.ker (G.connGradLinearMap σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀ where
  toFun f :=
    ⟨f.1 v₀, (σ.mem_basedHolonomySubspace_iff v₀ (f.1 v₀)).mpr fun c ↦
      (mem_ker_connGradLinearMap_walkAct f.2 c).symm⟩
  invFun x :=
    ⟨WithLp.toLp 2 (fun i : V ↦ σ.walkAct (hconn i v₀).some x.1), by
      rw [G.mem_ker_connGradLinearMap_iff]
      intro i j hadj
      have hind := walkAct_eq_of_mem_basedHolonomySubspace x.2
        (hconn i v₀).some (Walk.cons hadj (hconn j v₀).some)
      simpa [σ.walkAct_cons] using hind⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext i r
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z r)
      (mem_ker_connGradLinearMap_walkAct f.2 (hconn i v₀).some).symm
  right_inv x := by
    ext r
    have hind := walkAct_eq_of_mem_basedHolonomySubspace x.2 (hconn v₀ v₀).some Walk.nil
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z r) hind

@[simp, grind =] lemma connGradKerEquivBasedHolonomy_apply (hconn : G.Preconnected) (v₀ : V)
    (f : LinearMap.ker (G.connGradLinearMap σ)) :
    (G.connGradKerEquivBasedHolonomy σ hconn v₀ f).1 = f.1 v₀ := rfl

@[simp, grind =] lemma connGradKerEquivBasedHolonomy_symm_apply (hconn : G.Preconnected) (v₀ : V)
    (x : σ.basedHolonomySubspace v₀) (i : V) :
    ((G.connGradKerEquivBasedHolonomy σ hconn v₀).symm x).1 i =
      σ.walkAct (hconn i v₀).some x.1 := rfl

/-- On a preconnected graph, `finrank (ker (G.connGradLinearMap σ))` equals
`finrank (σ.basedHolonomySubspace v₀)`. -/
theorem finrank_ker_connGradLinearMap_eq (hconn : G.Preconnected) (v₀ : V) :
    Module.finrank ℝ (LinearMap.ker (G.connGradLinearMap σ)) =
      Module.finrank ℝ (σ.basedHolonomySubspace v₀) :=
  (G.connGradKerEquivBasedHolonomy σ hconn v₀).finrank_eq

/-- On a preconnected graph, `finrank (ker (G.connGradLinearMap σ)) ≤ d`. -/
theorem finrank_ker_connGradLinearMap_le (hconn : G.Preconnected) (v₀ : V) :
    Module.finrank ℝ (LinearMap.ker (G.connGradLinearMap σ)) ≤ d := by
  rw [G.finrank_ker_connGradLinearMap_eq σ hconn v₀]
  exact (Submodule.finrank_le (σ.basedHolonomySubspace v₀)).trans (by simp)
end GradIso

section LapIso
@[instance_reducible]
private noncomputable def liftLinearOrder {V : Type*} [Fintype V] [DecidableEq V] :
    LinearOrder V :=
  let src := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  { src with
    toDecidableEq := inferInstance
    compare a b := @compareOfLessAndEq V a b src.toLT (src.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq _ _ := rfl }
variable {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (hwpos : ∀ i j, G.Adj i j → 0 < w i j)
  (σ : G.OrthogonalConnection d)

/-- On a finite preconnected graph with symmetric positive edge weights, evaluation at `v₀` gives
a linear equivalence `LinearMap.ker (G.connLapLinearMap w σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀`. -/
noncomputable def connLapKerEquivBasedHolonomy (hconn : G.Preconnected) (v₀ : V) :
    LinearMap.ker (G.connLapLinearMap w σ) ≃ₗ[ℝ] σ.basedHolonomySubspace v₀ where
  toFun f :=
    ⟨f.1 v₀, by
      let _ : LinearOrder V := liftLinearOrder
      have hf : f.1 ∈ LinearMap.ker (G.connGradLinearMap σ) := by
        rw [← G.ker_connLapLinearMap_eq_ker_connGradLinearMap hw hwpos σ]; exact f.2
      exact (G.connGradKerEquivBasedHolonomy σ hconn v₀ ⟨f.1, hf⟩).2⟩
  invFun x :=
    ⟨WithLp.toLp 2 (fun i : V ↦ σ.walkAct (hconn i v₀).some x.1), by
      let _ : LinearOrder V := liftLinearOrder
      rw [G.ker_connLapLinearMap_eq_ker_connGradLinearMap hw hwpos σ]
      exact ((G.connGradKerEquivBasedHolonomy σ hconn v₀).symm x).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    let _ : LinearOrder V := liftLinearOrder
    have hf : f.1 ∈ LinearMap.ker (G.connGradLinearMap σ) := by
      rw [← G.ker_connLapLinearMap_eq_ker_connGradLinearMap hw hwpos σ]; exact f.2
    ext i r
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z r)
      (mem_ker_connGradLinearMap_walkAct hf (hconn i v₀).some).symm
  right_inv x := by
    let _ : LinearOrder V := liftLinearOrder
    exact (G.connGradKerEquivBasedHolonomy σ hconn v₀).right_inv x

@[simp, grind =] lemma connLapKerEquivBasedHolonomy_apply (hconn : G.Preconnected) (v₀ : V)
    (f : LinearMap.ker (G.connLapLinearMap w σ)) :
    (G.connLapKerEquivBasedHolonomy hw hwpos σ hconn v₀ f).1 = f.1 v₀ := rfl

@[simp, grind =] lemma connLapKerEquivBasedHolonomy_symm_apply (hconn : G.Preconnected) (v₀ : V)
    (x : σ.basedHolonomySubspace v₀) (i : V) :
    ((G.connLapKerEquivBasedHolonomy hw hwpos σ hconn v₀).symm x).1 i =
      σ.walkAct (hconn i v₀).some x.1 := rfl

include hw hwpos in
/-- On a finite preconnected graph with symmetric positive weights,
`finrank (ker (G.connLapLinearMap w σ))` equals `finrank (σ.basedHolonomySubspace v₀)`. -/
theorem finrank_ker_connLapLinearMap_eq (hconn : G.Preconnected) (v₀ : V) :
    Module.finrank ℝ (LinearMap.ker (G.connLapLinearMap w σ)) =
      Module.finrank ℝ (σ.basedHolonomySubspace v₀) :=
  (G.connLapKerEquivBasedHolonomy hw hwpos σ hconn v₀).finrank_eq

include hw hwpos in
/-- On a finite preconnected graph with symmetric positive weights,
`finrank (ker (G.connLapLinearMap w σ)) ≤ d`. -/
theorem finrank_ker_connLapLinearMap_le (hconn : G.Preconnected) (v₀ : V) :
    Module.finrank ℝ (LinearMap.ker (G.connLapLinearMap w σ)) ≤ d := by
  rw [G.finrank_ker_connLapLinearMap_eq hw hwpos σ hconn v₀]
  exact (Submodule.finrank_le (σ.basedHolonomySubspace v₀)).trans (by simp)
end LapIso

namespace OrthogonalConnection

/-- If every vertex `u` has a walk `p : G.Walk u v₀` whose holonomy commutes with every closed
walk holonomy at `u`, then the unbased and based holonomy fixed-point subspaces coincide. -/
theorem unbasedHolonomySubspace_eq_based_of_commute {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (σ : G.OrthogonalConnection d) (v₀ : V)
    (hcomm : ∀ u : V, ∃ p : G.Walk u v₀, ∀ c : G.Walk u u, Commute (σ.walkProd p) (σ.walkProd c)) :
    σ.unbasedHolonomySubspace = σ.basedHolonomySubspace v₀ := by
  refine le_antisymm (σ.unbasedHolonomySubspace_le_based v₀) fun x hx u c ↦ ?_
  obtain ⟨p, hp⟩ := hcomm u
  have hloop : σ.walkAct (p.reverse.append (c.append p)) x = x :=
    (σ.mem_basedHolonomySubspace_iff v₀ x).mp hx (p.reverse.append (c.append p))
  have hprod : σ.walkProd (p.reverse.append (c.append p)) = σ.walkProd c := by
    rw [walkProd_append, walkProd_append, walkProd_reverse, ← mul_assoc, (hp c).inv_left.eq,
      mul_assoc, inv_mul_cancel, mul_one]
  rwa [walkAct_def, hprod, ← walkAct_def] at hloop

/-- In fiber dimension `d ≤ 1` on a preconnected graph, the unbased and based holonomy fixed-point
subspaces coincide. -/
theorem unbasedHolonomySubspace_eq_based_of_le_one {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (σ : G.OrthogonalConnection d) (hconn : G.Preconnected) (hd : d ≤ 1) (v₀ : V) :
    σ.unbasedHolonomySubspace = σ.basedHolonomySubspace v₀ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · refine le_antisymm (σ.unbasedHolonomySubspace_le_based v₀) fun x _ _ _ ↦ Subsingleton.elim _ _
  · refine σ.unbasedHolonomySubspace_eq_based_of_commute v₀ fun u ↦ ?_
    refine ⟨(hconn u v₀).some, fun c ↦ Subtype.ext ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
end OrthogonalConnection
end KernelHolonomyIso

/-! ### 3. Two-Dimensional Counterexample on $K_3$ -/

section K3Counterexample
private def k3Rot90Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s : Fin 2 ↦
    if r = 0 then (if s = 0 then 0 else -1) else (if s = 0 then 1 else 0)

private def k3ReflMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s : Fin 2 ↦ if r = s then (if r = 0 then 1 else -1) else 0

private def k3Rot90 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨k3Rot90Mat, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k3Rot90Mat, Matrix.mul_apply, Fin.sum_univ_two, Function.swap])⟩

private def k3Refl : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨k3ReflMat, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k3ReflMat, Matrix.mul_apply, Function.swap])⟩

/-- Explicit `O(2)`-connection on `K_3` sending `(0, 1)` and `(0, 2)` to the 90-degree rotation
and `(1, 2)` to reflection across the first coordinate axis. -/
def k3UnbasedCounterexample : (completeGraph (Fin 3)).OrthogonalConnection 2 :=
  (completeGraph (Fin 3)).orientedEdgeConnectionEquiv 2 fun e ↦
    if e.1.1 = 0 then
      ⟨Matrix.of fun r s : Fin 2 ↦
        if r = 0 then (if s = 0 then 0 else -1) else (if s = 0 then 1 else 0),
        (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap])⟩
    else
      ⟨Matrix.of fun r s : Fin 2 ↦ if r = s then (if r = 0 then 1 else -1) else 0,
        (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Function.swap])⟩

private lemma k3UnbasedCounterexample_toMatrix_zero_one :
    k3UnbasedCounterexample.toMatrix (by decide : (completeGraph (Fin 3)).Adj 0 1) = k3Rot90 := by
  rw [k3UnbasedCounterexample,
    orientedEdgeConnectionEquiv_toMatrix_of_lt (completeGraph (Fin 3)) 2 _
      (by decide : (0 : Fin 3) < 1) (by decide)]
  rfl

private lemma k3UnbasedCounterexample_toMatrix_zero_two :
    k3UnbasedCounterexample.toMatrix (by decide : (completeGraph (Fin 3)).Adj 0 2) = k3Rot90 := by
  rw [k3UnbasedCounterexample,
    orientedEdgeConnectionEquiv_toMatrix_of_lt (completeGraph (Fin 3)) 2 _
      (by decide : (0 : Fin 3) < 2) (by decide)]
  rfl

private lemma k3UnbasedCounterexample_toMatrix_one_two :
    k3UnbasedCounterexample.toMatrix (by decide : (completeGraph (Fin 3)).Adj 1 2) = k3Refl := by
  rw [k3UnbasedCounterexample,
    orientedEdgeConnectionEquiv_toMatrix_of_lt (completeGraph (Fin 3)) 2 _
      (by decide : (1 : Fin 3) < 2) (by decide)]
  rfl

private noncomputable def k3BasisVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun r : Fin 2 ↦ if r = 0 then (0 : ℝ) else 1)

private noncomputable def k3BasisVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun r : Fin 2 ↦ if r = 0 then (1 : ℝ) else 0)

private noncomputable def k3HarmonicField : EuclideanField (Fin 3) 2 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then k3BasisVec0 else k3BasisVec1)

private lemma k3HarmonicField_mem_ker :
    k3HarmonicField ∈
      LinearMap.ker ((completeGraph (Fin 3)).connGradLinearMap k3UnbasedCounterexample) := by
  rw [mem_ker_connGradLinearMap_iff]; intro i j hadj; ext r
  fin_cases i <;> fin_cases j
  · exact absurd hadj (by decide)
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      k3UnbasedCounterexample_toMatrix_zero_one, k3Rot90, k3Rot90Mat, Matrix.mulVec, dotProduct]
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      k3UnbasedCounterexample_toMatrix_zero_two, k3Rot90, k3Rot90Mat, Matrix.mulVec, dotProduct]
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      OrthogonalConnection.coe_toMatrix_symm, k3UnbasedCounterexample_toMatrix_zero_one,
      k3Rot90, k3Rot90Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap]
  · exact absurd hadj (by decide)
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      k3UnbasedCounterexample_toMatrix_one_two, k3Refl, k3ReflMat, Matrix.mulVec, dotProduct]
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      OrthogonalConnection.coe_toMatrix_symm, k3UnbasedCounterexample_toMatrix_zero_two,
      k3Rot90, k3Rot90Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap]
  · fin_cases r <;> simp [k3HarmonicField, k3BasisVec0, k3BasisVec1, OrthogonalConnection.act_def,
      OrthogonalConnection.coe_toMatrix_symm, k3UnbasedCounterexample_toMatrix_one_two,
      k3Refl, k3ReflMat, Matrix.mulVec, dotProduct, Function.swap]
  · exact absurd hadj (by decide)

private def k3Cycle0 : (completeGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 3)) (by decide)
    (Walk.cons (v := (2 : Fin 3)) (by decide) (Walk.cons (v := (0 : Fin 3)) (by decide) Walk.nil))

private def k3Cycle1 : (completeGraph (Fin 3)).Walk 1 1 :=
  Walk.cons (v := (2 : Fin 3)) (by decide)
    (Walk.cons (v := (0 : Fin 3)) (by decide) (Walk.cons (v := (1 : Fin 3)) (by decide) Walk.nil))

private lemma walkAct_k3Cycle0_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    k3UnbasedCounterexample.walkAct k3Cycle0 x 0 = -x 0 := by
  have h10 : k3UnbasedCounterexample.toMatrix (by decide : (completeGraph (Fin 3)).Adj 2 0) =
      k3Rot90⁻¹ := by
    simpa [k3UnbasedCounterexample_toMatrix_zero_two] using
      k3UnbasedCounterexample.symm_eq (by decide : (completeGraph (Fin 3)).Adj 0 2)
  change ((k3UnbasedCounterexample.walkProd k3Cycle0).1 *ᵥ x.ofLp) 0 = -x 0
  rw [k3Cycle0, OrthogonalConnection.walkProd_cons, OrthogonalConnection.walkProd_cons,
    OrthogonalConnection.walkProd_cons, OrthogonalConnection.walkProd_nil, mul_one,
    k3UnbasedCounterexample_toMatrix_zero_one, k3UnbasedCounterexample_toMatrix_one_two, h10]
  simp [k3Rot90, k3Refl, k3Rot90Mat, k3ReflMat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two]

private lemma walkAct_k3Cycle1_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    k3UnbasedCounterexample.walkAct k3Cycle1 x 1 = -x 1 := by
  have h20 : k3UnbasedCounterexample.toMatrix (by decide : (completeGraph (Fin 3)).Adj 2 0) =
      k3Rot90⁻¹ := by
    simpa [k3UnbasedCounterexample_toMatrix_zero_two] using
      k3UnbasedCounterexample.symm_eq (by decide : (completeGraph (Fin 3)).Adj 0 2)
  change ((k3UnbasedCounterexample.walkProd k3Cycle1).1 *ᵥ x.ofLp) 1 = -x 1
  rw [k3Cycle1, OrthogonalConnection.walkProd_cons, OrthogonalConnection.walkProd_cons,
    OrthogonalConnection.walkProd_cons, OrthogonalConnection.walkProd_nil, mul_one,
    k3UnbasedCounterexample_toMatrix_one_two, h20, k3UnbasedCounterexample_toMatrix_zero_one]
  simp [k3Rot90, k3Refl, k3Rot90Mat, k3ReflMat, Matrix.mulVec, dotProduct]

/-- The based holonomy fixed-point subspace of `k3UnbasedCounterexample` at `0` has dimension
`1`. -/
theorem finrank_basedHolonomySubspace_k3UnbasedCounterexample :
    Module.finrank ℝ (k3UnbasedCounterexample.basedHolonomySubspace 0) = 1 := by
  have hmem : k3BasisVec0 ∈ k3UnbasedCounterexample.basedHolonomySubspace 0 := by
    have h0 := ((completeGraph (Fin 3)).connGradKerEquivBasedHolonomy k3UnbasedCounterexample
      connected_top.preconnected 0 ⟨k3HarmonicField, k3HarmonicField_mem_ker⟩).2
    simpa [k3HarmonicField] using h0
  have hle : k3UnbasedCounterexample.basedHolonomySubspace 0 ≤ Submodule.span ℝ {k3BasisVec0} := by
    intro x hx
    have hx0 : x 0 = 0 := by
      have hact := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        ((k3UnbasedCounterexample.mem_basedHolonomySubspace_iff 0 x).mp hx k3Cycle0)
      rw [walkAct_k3Cycle0_apply_zero] at hact
      linarith
    have hxeq : x = x 1 • k3BasisVec0 := by
      ext r; fin_cases r <;> simp [k3BasisVec0, hx0]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hspan_le :
      Submodule.span ℝ {k3BasisVec0} ≤ k3UnbasedCounterexample.basedHolonomySubspace 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  rw [le_antisymm hle hspan_le, finrank_span_singleton]
  intro h0
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
  simp [k3BasisVec0] at h1

/-- The connection gradient kernel of `k3UnbasedCounterexample` on `K_3` has dimension `1`. -/
theorem finrank_ker_connGradLinearMap_k3UnbasedCounterexample :
    Module.finrank ℝ
      (LinearMap.ker ((completeGraph (Fin 3)).connGradLinearMap k3UnbasedCounterexample)) = 1 := by
  rw [(completeGraph (Fin 3)).finrank_ker_connGradLinearMap_eq k3UnbasedCounterexample
    connected_top.preconnected 0, finrank_basedHolonomySubspace_k3UnbasedCounterexample]

/-- The unbased holonomy fixed-point subspace of `k3UnbasedCounterexample` is trivial (`⊥`). -/
theorem unbasedHolonomySubspace_k3UnbasedCounterexample :
    k3UnbasedCounterexample.unbasedHolonomySubspace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : x 0 = 0 := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      ((k3UnbasedCounterexample.mem_unbasedHolonomySubspace_iff x).mp hx 0 k3Cycle0)
    rw [walkAct_k3Cycle0_apply_zero] at h
    linarith
  have hx1 : x 1 = 0 := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      ((k3UnbasedCounterexample.mem_unbasedHolonomySubspace_iff x).mp hx 1 k3Cycle1)
    rw [walkAct_k3Cycle1_apply_one] at h
    linarith
  ext r; fin_cases r <;> simp [hx0, hx1]
end K3Counterexample

/-! ### 4. Spanning-Walk Gauge Normalization -/

section SpanningWalkGauge
variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- Vertex gauge `τ(i) = σ.walkProd (P i)` associated to a family of walks `P i : G.Walk i v₀`. -/
def spanningWalkGauge (σ : G.OrthogonalConnection d) (v₀ : V) (P : ∀ i : V, G.Walk i v₀) :
    V → Matrix.orthogonalGroup (Fin d) ℝ :=
  fun i ↦ σ.walkProd (P i)

lemma spanningWalkGauge_def (σ : G.OrthogonalConnection d) (v₀ : V) (P : ∀ i : V, G.Walk i v₀) :
    spanningWalkGauge σ v₀ P = fun i ↦ σ.walkProd (P i) := rfl

@[simp, grind =] lemma spanningWalkGauge_apply (σ : G.OrthogonalConnection d) (v₀ : V)
    (P : ∀ i : V, G.Walk i v₀) (i : V) :
    spanningWalkGauge σ v₀ P i = σ.walkProd (P i) := rfl

section AnchoredWalk
variable (σ : G.OrthogonalConnection d) {v₀ : V} (P : ∀ i : V, G.Walk i v₀)
  (hPv₀ : P v₀ = Walk.nil)
include hPv₀

/-- Switching by `spanningWalkGauge σ v₀ P` trivializes the walk holonomy along every `P i`. -/
theorem walkProd_switch_spanningWalkGauge (i : V) :
    (σ.switch (spanningWalkGauge σ v₀ P)).walkProd (P i) = 1 := by
  rw [OrthogonalConnection.walkProd_switch, spanningWalkGauge_apply, spanningWalkGauge_apply,
    hPv₀, OrthogonalConnection.walkProd_nil]
  group

/-- Switching by `spanningWalkGauge σ v₀ P` makes parallel transport along `P i` the identity. -/
theorem walkAct_switch_spanningWalkGauge (i : V) (x : EuclideanSpace ℝ (Fin d)) :
    (σ.switch (spanningWalkGauge σ v₀ P)).walkAct (P i) x = x := by
  rw [OrthogonalConnection.walkAct_def, walkProd_switch_spanningWalkGauge σ P hPv₀ i]
  simp

/-- Switching by `spanningWalkGauge σ v₀ P` preserves the based holonomy fixed subspace at
`v₀`. -/
theorem basedHolonomySubspace_switch_spanningWalkGauge :
    (σ.switch (spanningWalkGauge σ v₀ P)).basedHolonomySubspace v₀ =
      σ.basedHolonomySubspace v₀ := by
  ext x
  simp only [OrthogonalConnection.mem_basedHolonomySubspace_iff]
  refine forall_congr' fun c ↦ ?_
  rw [OrthogonalConnection.walkAct_def, OrthogonalConnection.walkAct_def,
    OrthogonalConnection.walkProd_switch, spanningWalkGauge_apply, hPv₀,
    OrthogonalConnection.walkProd_nil]
  simp

/-- Switching by `spanningWalkGauge σ v₀ P` forces the unbased holonomy fixed subspace to
equal `σ.basedHolonomySubspace v₀`. -/
theorem unbasedHolonomySubspace_switch_spanningWalkGauge :
    (σ.switch (spanningWalkGauge σ v₀ P)).unbasedHolonomySubspace =
      σ.basedHolonomySubspace v₀ := by
  let ω := σ.switch (spanningWalkGauge σ v₀ P)
  have hcomm : ω.unbasedHolonomySubspace = ω.basedHolonomySubspace v₀ :=
    ω.unbasedHolonomySubspace_eq_based_of_commute v₀ fun u ↦
      ⟨P u, fun c ↦ by rw [walkProd_switch_spanningWalkGauge σ P hPv₀ u]; exact Commute.one_left _⟩
  rw [hcomm, basedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀]

/-- The unbased holonomy fixed subspace of `σ` is contained in that of the gauge-normalized
connection `σ.switch (spanningWalkGauge σ v₀ P)`. -/
theorem unbasedHolonomySubspace_le_switch_spanningWalkGauge :
    σ.unbasedHolonomySubspace ≤
      (σ.switch (spanningWalkGauge σ v₀ P)).unbasedHolonomySubspace := by
  rw [unbasedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀]
  exact σ.unbasedHolonomySubspace_le_based v₀

/-- After spanning-walk gauge normalization, the gradient kernel coincides with the constant
vertex-field subspace valued in `ω.unbasedHolonomySubspace`. -/
theorem constVertexFieldSubspace_switch_spanningWalkGauge_eq_ker [LinearOrder V] :
    constVertexFieldSubspace V (σ.switch (spanningWalkGauge σ v₀ P)).unbasedHolonomySubspace =
      LinearMap.ker (G.connGradLinearMap (σ.switch (spanningWalkGauge σ v₀ P))) := by
  let ω := σ.switch (spanningWalkGauge σ v₀ P)
  ext f
  simp only [mem_constVertexFieldSubspace_iff, G.mem_ker_connGradLinearMap_iff]
  constructor
  · rintro ⟨a, ha, hfa⟩ i j hadj
    have ha' : a ∈ ω.basedHolonomySubspace v₀ :=
      ω.unbasedHolonomySubspace_le_based v₀ ha
    have hind := walkAct_eq_of_mem_basedHolonomySubspace ha' (Walk.cons hadj (P j)) (P i)
    rw [ω.walkAct_cons, walkAct_switch_spanningWalkGauge σ P hPv₀ j,
      walkAct_switch_spanningWalkGauge σ P hPv₀ i] at hind
    rw [hfa i, hfa j, hind]
  · intro hf
    have hmem : f ∈ LinearMap.ker (G.connGradLinearMap ω) :=
      (G.mem_ker_connGradLinearMap_iff ω f).mpr hf
    have hfconst : ∀ i : V, f i = f v₀ := fun i ↦ by
      rw [mem_ker_connGradLinearMap_walkAct hmem (P i),
        walkAct_switch_spanningWalkGauge σ P hPv₀ i]
    have hf0 : f v₀ ∈ ω.unbasedHolonomySubspace := by
      rw [unbasedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀,
        ← basedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀]
      intro c
      exact (mem_ker_connGradLinearMap_walkAct hmem c).symm
    exact ⟨f v₀, hf0, hfconst⟩
end AnchoredWalk

/-- On a preconnected graph, there exists a vertex gauge `τ` whose switched connection `ω = σ.switch
τ` satisfies `ω.unbasedHolonomySubspace = σ.basedHolonomySubspace v₀`,
`σ.unbasedHolonomySubspace ≤ ω.unbasedHolonomySubspace`, and
`constVertexFieldSubspace V ω.unbasedHolonomySubspace = LinearMap.ker (G.connGradLinearMap ω)`. -/
theorem exists_gauge_constVertexFieldSubspace_eq_ker [LinearOrder V] (σ : G.OrthogonalConnection d)
    (hconn : G.Preconnected) (v₀ : V) :
    ∃ τ : V → Matrix.orthogonalGroup (Fin d) ℝ,
      (σ.switch τ).unbasedHolonomySubspace = σ.basedHolonomySubspace v₀ ∧
      σ.unbasedHolonomySubspace ≤ (σ.switch τ).unbasedHolonomySubspace ∧
      constVertexFieldSubspace V (σ.switch τ).unbasedHolonomySubspace =
        LinearMap.ker (G.connGradLinearMap (σ.switch τ)) := by
  classical
  let P : ∀ i : V, G.Walk i v₀ := fun i ↦ if h : i = v₀ then h ▸ Walk.nil else (hconn i v₀).some
  have hPv₀ : P v₀ = Walk.nil := by simp [P]
  exact ⟨spanningWalkGauge σ v₀ P,
    unbasedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀,
    unbasedHolonomySubspace_le_switch_spanningWalkGauge σ P hPv₀,
    constVertexFieldSubspace_switch_spanningWalkGauge_eq_ker σ P hPv₀⟩
end SpanningWalkGauge

/-! ### 5. Solvability of Connection Divergence and Zero-Sum Criterion -/

section DivergenceSolvability
variable {V : Type*} {d : ℕ} [Fintype V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.OrthogonalConnection d)

/-- A vertex field `c` lies in `range (G.connDivLinearMap σ)` if and only if it is orthogonal to
all parallel-transported fields `i ↦ σ.walkAct (P i) x` for `x ∈ σ.basedHolonomySubspace v₀`. -/
theorem mem_range_connDivLinearMap_iff_walkAct {v₀ : V} (P : ∀ i : V, G.Walk i v₀)
    (c : EuclideanField V d) :
    c ∈ LinearMap.range (G.connDivLinearMap σ) ↔
      ∀ x ∈ σ.basedHolonomySubspace v₀, ∑ i : V, ⟪c i, σ.walkAct (P i) x⟫_ℝ = 0 := by
  rw [G.range_connDivLinearMap_eq_ker_connGradLinearMap_orthogonal σ, Submodule.mem_orthogonal]
  constructor
  · intro hc x hx
    let f : EuclideanField V d := WithLp.toLp 2 (fun i : V ↦ σ.walkAct (P i) x)
    have hf : f ∈ LinearMap.ker (G.connGradLinearMap σ) := by
      rw [G.mem_ker_connGradLinearMap_iff]
      intro i j hadj
      have hind := walkAct_eq_of_mem_basedHolonomySubspace hx (P i) (Walk.cons hadj (P j))
      simpa [f, σ.walkAct_cons] using hind
    have hinner := hc f hf
    rw [PiLp.inner_apply] at hinner
    simpa [f, real_inner_comm] using hinner
  · intro hc f hf
    have hfx : f v₀ ∈ σ.basedHolonomySubspace v₀ := fun loop ↦
      (mem_ker_connGradLinearMap_walkAct hf loop).symm
    have hsum := hc (f v₀) hfx
    have hfi : ∀ i : V, σ.walkAct (P i) (f v₀) = f i := fun i ↦
      (mem_ker_connGradLinearMap_walkAct hf (P i)).symm
    simp_rw [hfi] at hsum
    rw [PiLp.inner_apply]
    simpa [real_inner_comm] using hsum

/-- After spanning-walk gauge normalization `ω = σ.switch (spanningWalkGauge σ v₀ P)`, a vertex
field `c` lies in `range (G.connDivLinearMap ω)` if and only if `∑ i : V, c i` is orthogonal to
`σ.basedHolonomySubspace v₀`. -/
theorem mem_range_connDivLinearMap_switch_iff {v₀ : V} (P : ∀ i : V, G.Walk i v₀)
    (hPv₀ : P v₀ = Walk.nil) (c : EuclideanField V d) :
    c ∈ LinearMap.range (G.connDivLinearMap (σ.switch (spanningWalkGauge σ v₀ P))) ↔
      ∑ i : V, c i ∈ (σ.basedHolonomySubspace v₀)ᗮ := by
  let ω := σ.switch (spanningWalkGauge σ v₀ P)
  rw [mem_range_connDivLinearMap_iff_walkAct G ω P c,
    basedHolonomySubspace_switch_spanningWalkGauge σ P hPv₀, Submodule.mem_orthogonal]
  refine forall₂_congr fun x _ ↦ ?_
  have hsum : ∑ i : V, ⟪c i, ω.walkAct (P i) x⟫_ℝ = ⟪x, ∑ i : V, c i⟫_ℝ := by
    have hact : ∀ i : V, ⟪c i, ω.walkAct (P i) x⟫_ℝ = ⟪x, c i⟫_ℝ := fun i ↦ by
      rw [walkAct_switch_spanningWalkGauge σ P hPv₀ i x, real_inner_comm]
    simp_rw [hact, ← inner_sum]
  rw [hsum]

/-- After spanning-walk gauge normalization, every zero-sum vertex field lies in
`range (G.connDivLinearMap (σ.switch (spanningWalkGauge σ v₀ P)))`. -/
theorem mem_range_connDivLinearMap_switch_of_sum_eq_zero {v₀ : V} (P : ∀ i : V, G.Walk i v₀)
    (hPv₀ : P v₀ = Walk.nil) {c : EuclideanField V d} (hc : ∑ i : V, c i = 0) :
    c ∈ LinearMap.range (G.connDivLinearMap (σ.switch (spanningWalkGauge σ v₀ P))) := by
  rw [mem_range_connDivLinearMap_switch_iff G σ P hPv₀ c, hc]
  exact Submodule.zero_mem _

/-- For symmetric positive edge weights, `range (G.connDivLinearMap σ)` is the orthogonal
complement of `ker (G.connLapLinearMap w σ)`. -/
theorem range_connDivLinearMap_eq_ker_connLapLinearMap_orthogonal {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hwpos : ∀ i j, G.Adj i j → 0 < w i j) :
    LinearMap.range (G.connDivLinearMap σ) = (LinearMap.ker (G.connLapLinearMap w σ))ᗮ := by
  rw [G.range_connDivLinearMap_eq_ker_connGradLinearMap_orthogonal σ,
    G.ker_connLapLinearMap_eq_ker_connGradLinearMap hw hwpos σ]
end DivergenceSolvability

/-! ### 6. Chung–Zhao–Kempton Spectral Characterization of Consistency -/

section SpectralConsistency

section CharpolyHelpers
variable {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
private lemma connLapMatrix_trivial_eq_blockDiagonal {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    G.connLapMatrix w (OrthogonalConnection.trivial G d) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ G.weightedLapMatrix w) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [G.connLapMatrix_trivial_apply hw, Matrix.blockDiagonal_apply]

private lemma charmatrix_blockDiagonal {o n R : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun k ↦ (M k).charmatrix) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hrs : r = s
  · subst hrs
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · have hne : (i, r) ≠ (j, r) := fun h ↦ hij (Prod.mk.inj h).1
      simp [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ hij]
  · have hne : (i, r) ≠ (j, s) := fun h ↦ hrs (Prod.mk.inj h).2
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal_apply,
      Matrix.blockDiagonal_apply]
    simp [hrs]

/-- The characteristic polynomial of the trivial connection Laplacian equals the `d`-th power of
the characteristic polynomial of the weighted combinatorial Laplacian `G.weightedLapMatrix w`. -/
theorem charpoly_connLapMatrix_trivial {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (G.connLapMatrix w (OrthogonalConnection.trivial G d)).charpoly =
      (G.weightedLapMatrix w).charpoly ^ d := by
  rw [connLapMatrix_trivial_eq_blockDiagonal G hw, Matrix.charpoly, charmatrix_blockDiagonal,
    Matrix.det_blockDiagonal]
  simp [Matrix.charpoly]

/-- Gauge switching preserves the characteristic polynomial of `SimpleGraph.connLapMatrix`. -/
theorem charpoly_connLapMatrix_switch (w : V → V → ℝ) (σ : G.OrthogonalConnection d)
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    (G.connLapMatrix w (σ.switch τ)).charpoly = (G.connLapMatrix w σ).charpoly := by
  rw [G.connLapMatrix_switch w σ τ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (V × Fin d) ℝ).mp (gaugeBlockMatrix_mem_orthogonalGroup τ),
    Matrix.one_mul]

private lemma roots_charpoly_real_eq_eigenvalues {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
  simpa using hA.roots_charpoly_eq_eigenvalues

private lemma charpoly_real_eq_prod_eigenvalues {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHermitian) :
    A.charpoly =
      (Multiset.map (fun x : ℝ ↦ Polynomial.X - Polynomial.C x)
        (Multiset.map hA.eigenvalues Finset.univ.val)).prod := by
  rw [hA.charpoly_eq, Multiset.map_map]
  rfl

/-- For symmetric edge weights `w`, `(G.connLapMatrix w σ).charpoly = (G.weightedLapMatrix
w).charpoly ^ d` holds if and only if the multiset of eigenvalues of `G.connLapMatrix w σ` equals
the multiset of eigenvalues of `G.weightedLapMatrix w` repeated `d` times (`d • ...`). -/
theorem charpoly_connLapMatrix_eq_pow_iff_eigenvalues {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    (G.connLapMatrix w σ).charpoly = (G.weightedLapMatrix w).charpoly ^ d ↔
      Multiset.map (G.isHermitian_connLapMatrix hw σ).eigenvalues Finset.univ.val =
        d • Multiset.map
          (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedLapMatrix hw)).eigenvalues
          Finset.univ.val := by
  have hL := G.isHermitian_connLapMatrix hw σ
  have hΔ := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedLapMatrix hw)
  constructor
  · intro hchar
    rw [← roots_charpoly_real_eq_eigenvalues hL, ← roots_charpoly_real_eq_eigenvalues hΔ, hchar,
      Polynomial.roots_pow]
  · intro hmult
    rw [charpoly_real_eq_prod_eigenvalues hL, charpoly_real_eq_prod_eigenvalues hΔ, hmult,
      Multiset.map_nsmul, Multiset.prod_nsmul]

private lemma multiset_bind_replicate_eq_nsmul {α : Type*} (m : Multiset α) (d : ℕ) :
    m.bind (Multiset.replicate d) = d • m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, ih, ← Multiset.singleton_add, smul_add, add_comm,
      Multiset.nsmul_singleton, add_comm]

/-- Multiset-bind formulation of `charpoly_connLapMatrix_eq_pow_iff_eigenvalues`: each eigenvalue
of `G.weightedLapMatrix w` is replicated `d` times in `G.connLapMatrix w σ`. -/
theorem charpoly_connLapMatrix_eq_pow_iff_eigenvalues_bind {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    (G.connLapMatrix w σ).charpoly = (G.weightedLapMatrix w).charpoly ^ d ↔
      Multiset.map (G.isHermitian_connLapMatrix hw σ).eigenvalues Finset.univ.val =
        (Multiset.map
          (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedLapMatrix hw)).eigenvalues
          Finset.univ.val).bind (Multiset.replicate d) := by
  rw [charpoly_connLapMatrix_eq_pow_iff_eigenvalues G hw σ, multiset_bind_replicate_eq_nsmul]

private lemma finrank_ker_toEuclideanLin_eq_count_zero {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHermitian) :
    Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = A.charpoly.roots.count 0 := by
  classical
  have hle : Fintype.card {i : q // hA.eigenvalues i ≠ 0} ≤ Fintype.card q :=
    Fintype.card_subtype_le _
  have hcompl : Fintype.card {i : q // hA.eigenvalues i = 0} =
      Fintype.card q - Fintype.card {i : q // hA.eigenvalues i ≠ 0} := by
    have hsub := Fintype.card_subtype_compl (fun i : q ↦ hA.eigenvalues i ≠ 0)
    simpa [not_ne_iff] using hsub
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = A.rank := by
    have hconj : A.toEuclideanLin =
        (EuclideanSpace.equiv q ℝ).symm.toLinearMap ∘ₗ
          A.toLin' ∘ₗ (EuclideanSpace.equiv q ℝ).toLinearMap := by
      ext x i
      rfl
    have hrange : LinearMap.range A.toEuclideanLin =
        (LinearMap.range A.toLin').map (EuclideanSpace.equiv q ℝ).symm.toLinearMap := by
      rw [hconj, LinearMap.range_comp, LinearMap.range_comp,
        (EuclideanSpace.equiv q ℝ).toLinearEquiv.range, Submodule.map_top]
    rw [hrange]
    exact LinearEquiv.finrank_map_eq (EuclideanSpace.equiv q ℝ).symm.toLinearEquiv
      (LinearMap.range A.toLin')
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [finrank_euclideanSpace, hrank, hA.rank_eq_card_non_zero_eigs] at hrn
  have hker_card : Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) =
      Fintype.card {i : q // hA.eigenvalues i = 0} := by
    omega
  rw [hker_card, roots_charpoly_real_eq_eigenvalues hA, Multiset.count_map, Fintype.card_subtype,
    Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr (p := fun i ↦ hA.eigenvalues i = 0)
    (q := fun a ↦ 0 = hA.eigenvalues a) fun _ _ ↦ eq_comm)

private lemma finrank_ker_connLapLinearMap_eq_finrank_toEuclideanLin {w : V → V → ℝ}
    (σ : G.OrthogonalConnection d) :
    Module.finrank ℝ (LinearMap.ker (G.connLapLinearMap w σ)) =
      Module.finrank ℝ (LinearMap.ker (G.connLapMatrix w σ).toEuclideanLin) := by
  let e : LinearMap.ker (G.connLapLinearMap w σ) ≃ₗ[ℝ]
      LinearMap.ker (G.connLapMatrix w σ).toEuclideanLin :=
    { toFun := fun f ↦
        ⟨euclideanFieldEquivFlat d f.1, by
          rw [LinearMap.mem_ker, ← G.euclideanFieldEquivFlat_connLapLinearMap,
            LinearMap.mem_ker.mp f.2, map_zero]⟩
      invFun := fun g ↦
        ⟨(euclideanFieldEquivFlat d).symm g.1, by
          rw [LinearMap.mem_ker]
          apply (euclideanFieldEquivFlat d).injective
          rw [G.euclideanFieldEquivFlat_connLapLinearMap,
            (euclideanFieldEquivFlat d).apply_symm_apply, LinearMap.mem_ker.mp g.2, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ Subtype.ext ((euclideanFieldEquivFlat d).symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext ((euclideanFieldEquivFlat d).apply_symm_apply g.1) }
  exact e.finrank_eq

private lemma finrank_ker_connLapLinearMap_eq_count_zero {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    Module.finrank ℝ (LinearMap.ker (G.connLapLinearMap w σ)) =
      (G.connLapMatrix w σ).charpoly.roots.count 0 := by
  rw [finrank_ker_connLapLinearMap_eq_finrank_toEuclideanLin]
  exact finrank_ker_toEuclideanLin_eq_count_zero (G.isHermitian_connLapMatrix hw σ)
end CharpolyHelpers

section TFAE
variable {V : Type*} {d : ℕ} [Fintype V] [Nonempty V] [DecidableEq V]
  (G : SimpleGraph V) (hconn : G.Preconnected) {w : V → V → ℝ}
  (hw : ∀ i j, w i j = w j i) (hwpos : ∀ i j, G.Adj i j → 0 < w i j)
  (σ : G.OrthogonalConnection d)
include hconn hw hwpos in
/-- **Chung–Zhao–Kempton Spectral Characterization of Consistency**: on a finite nonempty
preconnected simple graph with symmetric positive edge weights, consistency of `σ`,
`finrank (ker (L_σ)) = d`, `charpoly (L_σ) = charpoly (Δ_w) ^ d`, existence of a
parallel-transport-invariant vertex gauge, and switching equivalence to the trivial connection are
all equivalent. -/
theorem connLapMatrix_consistency_tfae :
    List.TFAE [
      σ.IsConsistent,
      Module.finrank ℝ (LinearMap.ker (G.connLapLinearMap w σ)) = d,
      (G.connLapMatrix w σ).charpoly = (G.weightedLapMatrix w).charpoly ^ d,
      ∃ τ : V → Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ ⦃i j : V⦄ (hadj : G.Adj i j), τ i = σ.toMatrix hadj * τ j,
      σ.SwitchingEquiv (OrthogonalConnection.trivial G d)
    ] := by
  tfae_have 1 → 4 := by
    intro hcons
    classical
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun i ↦ σ.walkProd (hconn i v₀).some, fun i j hadj ↦ ?_⟩
    have hc := hcons v₀ ((hconn i v₀).some.reverse.append (Walk.cons hadj (hconn j v₀).some))
    rw [OrthogonalConnection.walkProd_append, OrthogonalConnection.walkProd_reverse,
      OrthogonalConnection.walkProd_cons] at hc
    calc σ.walkProd (hconn i v₀).some
        = σ.walkProd (hconn i v₀).some *
            ((σ.walkProd (hconn i v₀).some)⁻¹ *
              (σ.toMatrix hadj * σ.walkProd (hconn j v₀).some)) := by rw [hc, mul_one]
      _ = σ.toMatrix hadj * σ.walkProd (hconn j v₀).some := by group
  tfae_have 4 → 5 := by
    rintro ⟨τ, hτ⟩
    have htriv : OrthogonalConnection.trivial G d = σ.switch τ := by
      ext i j hadj
      rw [OrthogonalConnection.trivial_toMatrix, OrthogonalConnection.toMatrix_switch]
      have h1 : (1 : Matrix.orthogonalGroup (Fin d) ℝ) = (τ i)⁻¹ * σ.toMatrix hadj * τ j := by
        rw [mul_assoc, ← hτ hadj, inv_mul_cancel]
      rw [← h1]
    exact OrthogonalConnection.SwitchingEquiv.symm ⟨τ, htriv⟩
  tfae_have 5 → 3 := by
    rintro ⟨τ, rfl⟩
    rw [charpoly_connLapMatrix_switch, charpoly_connLapMatrix_trivial G hw]
  tfae_have 3 → 2 := by
    intro hchar
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcount1 : (G.weightedLapMatrix w).charpoly.roots.count 0 = 1 := by
      have hc1 : (G.connLapMatrix w (OrthogonalConnection.trivial G 1)).charpoly =
          (G.weightedLapMatrix w).charpoly := by
        simpa using charpoly_connLapMatrix_trivial (d := 1) G hw
      rw [← hc1,
        ← finrank_ker_connLapLinearMap_eq_count_zero G hw (OrthogonalConnection.trivial G 1),
        G.finrank_ker_connLapLinearMap_eq hw hwpos (OrthogonalConnection.trivial G 1) hconn v₀,
        OrthogonalConnection.basedHolonomySubspace_trivial, finrank_top, finrank_euclideanSpace_fin]
    rw [finrank_ker_connLapLinearMap_eq_count_zero G hw σ, hchar, Polynomial.roots_pow,
      Multiset.count_nsmul, hcount1, mul_one]
  tfae_have 2 → 1 := by
    intro hdim
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hfin : Module.finrank ℝ (σ.basedHolonomySubspace v₀) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [← G.finrank_ker_connLapLinearMap_eq hw hwpos σ hconn v₀, hdim, finrank_euclideanSpace_fin]
    have htop := Submodule.eq_top_of_finrank_eq hfin
    rw [OrthogonalConnection.basedHolonomySubspace_eq_top_iff] at htop
    exact (OrthogonalConnection.isConsistent_iff_based hconn v₀).mpr htop
  tfae_finish

include hconn hw hwpos in
/-- Consistency of `σ` is equivalent to `Module.finrank ℝ (LinearMap.ker (G.connLapMatrix w
σ).toEuclideanLin) = d`. -/
theorem isConsistent_iff_finrank_ker_toEuclideanLin :
    σ.IsConsistent ↔
      Module.finrank ℝ (LinearMap.ker (G.connLapMatrix w σ).toEuclideanLin) = d := by
  rw [← finrank_ker_connLapLinearMap_eq_finrank_toEuclideanLin G σ]
  exact (connLapMatrix_consistency_tfae G hconn hw hwpos σ).out 1 2

include hconn hw hwpos in
/-- Consistency of `σ` is equivalent to the eigenvalue multiset of `G.connLapMatrix w σ`
repeating each eigenvalue of `G.weightedLapMatrix w` `d` times. -/
theorem isConsistent_iff_eigenvalues_connLapMatrix :
    σ.IsConsistent ↔
      Multiset.map (G.isHermitian_connLapMatrix hw σ).eigenvalues Finset.univ.val =
        (Multiset.map
          (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedLapMatrix hw)).eigenvalues
          Finset.univ.val).bind (Multiset.replicate d) := by
  rw [← charpoly_connLapMatrix_eq_pow_iff_eigenvalues_bind G hw σ]
  exact (connLapMatrix_consistency_tfae G hconn hw hwpos σ).out 1 3
end TFAE
end SpectralConsistency

/-! ### 7. Spectral Consistency Witnesses on $K_3$ -/

section SpectralWitnesses
private lemma completeGraph_fin_three_unit_pos :
    ∀ _i _j : Fin 3, (completeGraph (Fin 3)).Adj _i _j → (0 : ℝ) < 1 :=
  fun _ _ _ ↦ zero_lt_one

/-- Positive spectral consistency witness on `K_3`: for the trivial `O(2)`-connection with unit
weights, `finrank (ker L) = 2` and `(connLapMatrix ...).charpoly = (weightedLapMatrix ...) ^ 2`. -/
theorem connLapMatrix_trivial_completeGraph_fin_three_witness :
    let K3 := completeGraph (Fin 3)
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let ι := OrthogonalConnection.trivial K3 2
    ι.IsConsistent ∧
      Module.finrank ℝ (LinearMap.ker (K3.connLapLinearMap w ι)) = 2 ∧
      (K3.connLapMatrix w ι).charpoly = (K3.weightedLapMatrix w).charpoly ^ 2 := by
  intro K3 w ι
  have htfae := connLapMatrix_consistency_tfae K3 connected_top.preconnected
    (fun _ _ ↦ rfl) completeGraph_fin_three_unit_pos ι
  have hcons : ι.IsConsistent := OrthogonalConnection.isConsistent_trivial
  exact ⟨hcons, (htfae.out 1 2).mp hcons, (htfae.out 1 3).mp hcons⟩

/-- Negative spectral consistency witness on `K_3`: `k3UnbasedCounterexample` has
`finrank (ker L) = 1 ≠ 2`, so it is inconsistent, not switching equivalent to `trivial`, and its
characteristic polynomial is not `(weightedLapMatrix ...) ^ 2`. -/
theorem k3UnbasedCounterexample_spectral_witness :
    let K3 := completeGraph (Fin 3)
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    Module.finrank ℝ (LinearMap.ker (K3.connLapLinearMap w k3UnbasedCounterexample)) = 1 ∧
      ¬ k3UnbasedCounterexample.IsConsistent ∧
      (K3.connLapMatrix w k3UnbasedCounterexample).charpoly ≠
        (K3.weightedLapMatrix w).charpoly ^ 2 ∧
      ¬ k3UnbasedCounterexample.SwitchingEquiv (OrthogonalConnection.trivial K3 2) := by
  intro K3 w
  have htfae := connLapMatrix_consistency_tfae K3 connected_top.preconnected
    (fun _ _ ↦ rfl) completeGraph_fin_three_unit_pos k3UnbasedCounterexample
  have hdim : Module.finrank ℝ
      (LinearMap.ker (K3.connLapLinearMap w k3UnbasedCounterexample)) = 1 := by
    rw [K3.finrank_ker_connLapLinearMap_eq (fun _ _ ↦ rfl)
      completeGraph_fin_three_unit_pos k3UnbasedCounterexample connected_top.preconnected 0]
    exact finrank_basedHolonomySubspace_k3UnbasedCounterexample
  have hne2 : Module.finrank ℝ
      (LinearMap.ker (K3.connLapLinearMap w k3UnbasedCounterexample)) ≠ 2 := by
    omega
  exact ⟨hdim, fun h ↦ hne2 ((htfae.out 1 2).mp h), fun h ↦ hne2 ((htfae.out 3 2).mp h),
    fun h ↦ hne2 ((htfae.out 5 2).mp h)⟩
end SpectralWitnesses
end SimpleGraph
