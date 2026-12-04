/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.RigidMotion
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarLaman

/-!
# Bar-Joint Frameworks, the Rigidity Matrix, Maxwell Counts, and Laman–Henneberg Rigidity

This module develops the canonical matrix-theoretic and combinatorial interface for Euclidean
bar-joint frameworks `F = (G, p)` in `ℝ^d` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bar-joint frameworks and the `|E| × d|V|` rigidity matrix**:
   We package a simple graph `G` and vertex configuration `p : V → EuclideanSpace ℝ (Fin d)` as
   `PaperLib.Combinatorics.Rigidity.BarJointFramework V d`, construct the explicit undirected
   `|E| × d|V|` rigidity matrix `PaperLib.Combinatorics.Rigidity.rigidityMatrix F`, and establish
   its linear-algebraic equivalence with `EuclideanGeometry.asimowRothRigidityMap` and
   `EuclideanGeometry.undirectedRigidityRow` via `flattenVelocityEquiv`.
2. **Trivial Euclidean flexes and infinitesimal rigidity**:
   We define `PaperLib.Combinatorics.Rigidity.IsInfinitesimallyRigid F`, prove its monotonicity
   under graph inclusion and invariance under Euclidean affine isometries and graph isomorphisms,
   and characterize infinitesimal rigidity for affinely spanning configurations via
   `rank R(F) + d(d+1)/2 = d|V|`.
3. **Equilibrium self-stresses and Maxwell–Calladine duality**:
   We establish a linear isomorphism between `ker R(F)ᵀ` and the space of equilibrium self-stresses
   `EuclideanGeometry.equilibriumStressSubmodule F.graph F.pos`, and prove the Maxwell–Calladine
   rank-nullity count in both natural-number and signed-integer form.
4. **Maxwell's necessary `(d, C(d+1, 2))`-sparsity and tightness theorem**:
   We prove `PaperLib.Combinatorics.Rigidity.maxwell_sparsity_count_necessary`, showing that every
   minimally infinitesimally rigid framework on `|V| ≥ d` vertices in `ℝ^d` has a
   `(d, C(d+1, 2))`-tight graph, full row rank `rank R(F) = |E|`, and zero equilibrium
   self-stresses `ker R(F)ᵀ = ⊥`.
5. **Henneberg type-0 / type-1 preservation, generic Laman characterization, and witnesses**:
   We prove `PaperLib.Combinatorics.Rigidity.henneberg_zeroOne_preserves_lamanRigidity`, deduce
   the generic planar Laman characterization `laman_generic_minimalRigidity_iff`, and exhibit
   canonical planar realizations (`K₃`, the flexible unit square `C₄`, the stressed complete graph
   `K₄`, and the diamond `K₄ - e` obtained by a Henneberg type-0 extension from `K₃`).

## Main definitions

* `PaperLib.Combinatorics.Rigidity.BarJointFramework`,
  `PaperLib.Combinatorics.Rigidity.BarJointFramework.deleteEdge`,
  `PaperLib.Combinatorics.Rigidity.BarJointFramework.compAffineIsometry`,
  `PaperLib.Combinatorics.Rigidity.BarJointFramework.comapIso`: Euclidean bar-joint framework
  carrier and structural operations.
* `PaperLib.Combinatorics.Rigidity.flattenVelocityEquiv`,
  `PaperLib.Combinatorics.Rigidity.rigidityMatrix`,
  `PaperLib.Combinatorics.Rigidity.kerRigidityMatrixEquivFlex`: velocity flattening and explicit
  `|E| × d|V|` rigidity matrix.
* `PaperLib.Combinatorics.Rigidity.IsInfinitesimallyRigid`,
  `PaperLib.Combinatorics.Rigidity.trivialFlexSpace`,
  `PaperLib.Combinatorics.Rigidity.IsMinimallyInfinitesimallyRigid`: infinitesimal and minimal
  infinitesimal rigidity.
* `PaperLib.Combinatorics.Rigidity.edgeStressToSymStress`,
  `PaperLib.Combinatorics.Rigidity.symStressToEdgeStress`,
  `PaperLib.Combinatorics.Rigidity.kerTransposeRigidityMatrixEquivStress`: edge-indexed vs.
  symmetric self-stress correspondence.
* `PaperLib.Combinatorics.Rigidity.triangleConfig`,
  `PaperLib.Combinatorics.Rigidity.triangleFramework`,
  `PaperLib.Combinatorics.Rigidity.unitSquareCycleFramework`,
  `PaperLib.Combinatorics.Rigidity.unitSquareCompleteFramework`,
  `PaperLib.Combinatorics.Rigidity.diamondFramework`: canonical planar frameworks.

## Main results

* `PaperLib.Combinatorics.Rigidity.rigidityMatrix_mulVec_flattenVelocityEquiv`,
  `PaperLib.Combinatorics.Rigidity.rank_rigidityMatrix_eq_finrank_range_asimowRoth`: equivalence
  between `rigidityMatrix` and `EuclideanGeometry.asimowRothRigidityMap`.
* `PaperLib.Combinatorics.Rigidity.IsInfinitesimallyRigid.mono`,
  `PaperLib.Combinatorics.Rigidity.isInfinitesimallyRigid_compAffineIsometry_iff`,
  `PaperLib.Combinatorics.Rigidity.isInfinitesimallyRigid_comapIso_iff`,
  `PaperLib.Combinatorics.Rigidity.isInfinitesimallyRigid_iff_rank_rigidityMatrix`: invariance
  and rank characterization of infinitesimal rigidity.
* `PaperLib.Combinatorics.Rigidity.maxwell_calladine_count`,
  `PaperLib.Combinatorics.Rigidity.maxwell_calladine_int_of_affineSpan_eq_top`: Maxwell–Calladine
  rank-nullity and signed index formulas.
* Under `PaperLib.Combinatorics.Rigidity`: `maxwell_sparsity_count_necessary`,
  `rank_rigidityMatrix_eq_card_edgeSet_of_isMinimallyInfinitesimallyRigid`,
  `ker_transpose_rigidityMatrix_eq_bot_of_isMinimallyInfinitesimallyRigid`:
  Maxwell's necessary sparsity count, full row rank, and absence of self-stresses.
* `PaperLib.Combinatorics.Rigidity.henneberg_zeroOne_preserves_lamanRigidity`,
  `PaperLib.Combinatorics.Rigidity.laman_generic_minimalRigidity_iff`: Henneberg preservation and
  Laman's generic planar characterization.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press, Ch. 1--2 & Ch. 6,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 9780198566946.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Ch. 0, ISBN
  978-0-521-54823-6.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1,
  doi:10.1007/978-3-662-70107-2.
* J. C. Maxwell, *On the calculation of the equilibrium and stiffness of frames*, Philos. Mag. (4)
  **27** (1864), 294--299.
* L. Henneberg, *Die graphische Statik der starren Systeme*, B. G. Teubner, Leipzig (1911).
* G. Laman, *On graphs and rigidity of plane skeletal structures*, J. Engrg. Math. **4** (1970),
  331--340.
* L. Asimow and B. Roth, *The rigidity of graphs*, Trans. Amer. Math. Soc. **245** (1978),
  279--289.
* C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk Maxwell's rules for the
  construction of stiff frames*, Internat. J. Solids Structures **14** (1978), 161--172.
* J. Graver, B. Servatius, and H. Servatius, *Combinatorial Rigidity*, Graduate Studies in
  Mathematics **2**, American Mathematical Society, Providence, RI (1993), Ch. 2--3.

## Tags

bar-joint framework, rigidity matrix, Maxwell rule, Calladine index, Henneberg extension,
Laman graph, infinitesimal rigidity, self-stress
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.Combinatorics.Rigidity

/-! ### Section 1: Bar-Joint Frameworks & the `|E| × d|V|` Rigidity Matrix -/

/-- A bar-joint framework in `ℝ^d`, consisting of a simple graph of joints and bars together with
a vertex placement in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure BarJointFramework (V : Type*) (d : ℕ) where
  /-- The underlying simple graph of joints and bars. -/
  graph : SimpleGraph V
  /-- The placement of vertices in `ℝ^d`. -/
  pos : V → EuclideanSpace ℝ (Fin d)

/-- Canonical trivial bar-joint framework with empty edge set placed at the origin. -/
instance instInhabitedBarJointFramework (V : Type*) (d : ℕ) :
    Inhabited (BarJointFramework V d) :=
  ⟨⟨⊥, 0⟩⟩

/-- Delete a single bar `e` from a bar-joint framework without changing its vertex positions. -/
def BarJointFramework.deleteEdge {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (e : Sym2 V) : BarJointFramework V d :=
  ⟨F.graph.deleteEdges {e}, F.pos⟩

/-- Definitional unfolding of `BarJointFramework.deleteEdge`. -/
theorem BarJointFramework.deleteEdge_def {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (e : Sym2 V) :
    F.deleteEdge e = ⟨F.graph.deleteEdges {e}, F.pos⟩ := by
  rfl

/-- The graph of `F.deleteEdge e` is `F.graph.deleteEdges {e}`. -/
@[simp]
theorem BarJointFramework.deleteEdge_graph {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (e : Sym2 V) :
    (F.deleteEdge e).graph = F.graph.deleteEdges {e} := by
  rfl

/-- Deleting a bar leaves vertex positions unchanged. -/
@[simp]
theorem BarJointFramework.deleteEdge_pos {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (e : Sym2 V) :
    (F.deleteEdge e).pos = F.pos := by
  rfl

/-- Transport a bar-joint framework by an ambient Euclidean affine isometry `Ψ`. -/
def BarJointFramework.compAffineIsometry {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) : BarJointFramework V d :=
  ⟨F.graph, Ψ ∘ F.pos⟩

/-- Definitional unfolding of `BarJointFramework.compAffineIsometry`. -/
theorem BarJointFramework.compAffineIsometry_def {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    F.compAffineIsometry Ψ = ⟨F.graph, Ψ ∘ F.pos⟩ := by
  rfl

/-- Transporting by an ambient affine isometry preserves the underlying graph. -/
@[simp]
theorem BarJointFramework.compAffineIsometry_graph {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (F.compAffineIsometry Ψ).graph = F.graph := by
  rfl

/-- Vertex positions of `F.compAffineIsometry Ψ` are given by `Ψ ∘ F.pos`. -/
@[simp]
theorem BarJointFramework.compAffineIsometry_pos {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (F.compAffineIsometry Ψ).pos = Ψ ∘ F.pos := by
  rfl

/-- Pull back a bar-joint framework along a simple-graph isomorphism `σ : G ≃g F.graph`. -/
def BarJointFramework.comapIso {V W : Type*} {d : ℕ} (F : BarJointFramework W d)
    {G : SimpleGraph V} (σ : G ≃g F.graph) : BarJointFramework V d :=
  ⟨G, F.pos ∘ σ⟩

/-- Definitional unfolding of `BarJointFramework.comapIso`. -/
theorem BarJointFramework.comapIso_def {V W : Type*} {d : ℕ} (F : BarJointFramework W d)
    {G : SimpleGraph V} (σ : G ≃g F.graph) :
    F.comapIso σ = ⟨G, F.pos ∘ σ⟩ := by
  rfl

/-- Pulling back along `σ : G ≃g F.graph` gives underlying graph `G`. -/
@[simp]
theorem BarJointFramework.comapIso_graph {V W : Type*} {d : ℕ} (F : BarJointFramework W d)
    {G : SimpleGraph V} (σ : G ≃g F.graph) :
    (F.comapIso σ).graph = G := by
  rfl

/-- Pulling back along `σ : G ≃g F.graph` composes vertex positions with `σ`. -/
@[simp]
theorem BarJointFramework.comapIso_pos {V W : Type*} {d : ℕ} (F : BarJointFramework W d)
    {G : SimpleGraph V} (σ : G ≃g F.graph) :
    (F.comapIso σ).pos = F.pos ∘ σ := by
  rfl

/-- The canonical linear equivalence flattening a vertex velocity field
`u : V → EuclideanSpace ℝ (Fin d)` into a coordinate vector `V × Fin d → ℝ`. -/
def flattenVelocityEquiv (V : Type*) (d : ℕ) :
    (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) where
  toFun u wk := u wk.1 wk.2
  invFun w v := WithLp.toLp 2 fun k ↦ w (v, k)
  left_inv u := by
    funext v
    ext k
    rfl
  right_inv w := by
    funext ⟨v, k⟩
    rfl
  map_add' u₁ u₂ := by
    funext ⟨v, k⟩
    rfl
  map_smul' c u := by
    funext ⟨v, k⟩
    rfl

/-- Definitional unfolding of `flattenVelocityEquiv`. -/
theorem flattenVelocityEquiv_def (V : Type*) (d : ℕ) :
    (flattenVelocityEquiv V d : (V → EuclideanSpace ℝ (Fin d)) → (V × Fin d → ℝ)) =
      fun u wk ↦ u wk.1 wk.2 := by
  rfl

/-- Forward evaluation of `flattenVelocityEquiv` at `(v, k)`. -/
@[simp]
theorem flattenVelocityEquiv_apply {V : Type*} {d : ℕ}
    (u : V → EuclideanSpace ℝ (Fin d)) (wk : V × Fin d) :
    flattenVelocityEquiv V d u wk = u wk.1 wk.2 := by
  rfl

/-- Inverse evaluation of `flattenVelocityEquiv` at vertex `v` and coordinate `k`. -/
@[simp]
theorem flattenVelocityEquiv_symm_apply {V : Type*} {d : ℕ}
    (w : V × Fin d → ℝ) (v : V) (k : Fin d) :
    (flattenVelocityEquiv V d).symm w v k = w (v, k) := by
  rfl

/-- The explicit `|E| × d|V|` rigidity matrix of a bar-joint framework `F = (G, p)` in `ℝ^d`.
On row `e = {u, v}` and column `(w, k)`, the entry is `p(u)_k - p(v)_k` for `w = u`,
`p(v)_k - p(u)_k` for `w = v`, and `0` otherwise. -/
def rigidityMatrix {V : Type*} [DecidableEq V] {d : ℕ} (F : BarJointFramework V d) :
    Matrix F.graph.edgeSet (V × Fin d) ℝ :=
  Matrix.of fun e wk ↦
    Sym2.lift
      ⟨fun u v ↦
        ((if wk.1 = u then (1 : ℝ) else 0) - (if wk.1 = v then 1 else 0)) *
          (F.pos u wk.2 - F.pos v wk.2),
        fun u v ↦ by ring⟩
      e.1

/-- Definitional unfolding of `rigidityMatrix`. -/
theorem rigidityMatrix_def {V : Type*} [DecidableEq V] {d : ℕ} (F : BarJointFramework V d) :
    rigidityMatrix F =
      Matrix.of fun e wk ↦
        Sym2.lift
          ⟨fun u v ↦
            ((if wk.1 = u then (1 : ℝ) else 0) - (if wk.1 = v then 1 else 0)) *
              (F.pos u wk.2 - F.pos v wk.2),
            fun u v ↦ by ring⟩
          e.1 := by
  rfl

/-- Entry of `rigidityMatrix F` at row `{u, v}` and left endpoint column `(u, k)`. -/
@[simp]
theorem rigidityMatrix_apply_left {V : Type*} [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) {u v : V} (huv : F.graph.Adj u v) (k : Fin d) :
    rigidityMatrix F ⟨s(u, v), huv⟩ (u, k) = F.pos u k - F.pos v k := by
  simp [rigidityMatrix, huv.ne]

/-- Entry of `rigidityMatrix F` at row `{u, v}` and right endpoint column `(v, k)`. -/
@[simp]
theorem rigidityMatrix_apply_right {V : Type*} [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) {u v : V} (huv : F.graph.Adj u v) (k : Fin d) :
    rigidityMatrix F ⟨s(u, v), huv⟩ (v, k) = F.pos v k - F.pos u k := by
  simp [rigidityMatrix, huv.ne.symm]

/-- Entries of `rigidityMatrix F` vanish on columns `(w, k)` with `w` not incident to row `e`. -/
@[simp]
theorem rigidityMatrix_apply_of_not_mem {V : Type*} [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) (e : F.graph.edgeSet) {w : V} (hw : w ∉ e.1) (k : Fin d) :
    rigidityMatrix F e (w, k) = 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hwu : w ≠ u := fun h ↦ hw (h ▸ Sym2.mem_mk_left u v)
    have hwv : w ≠ v := fun h ↦ hw (h ▸ Sym2.mem_mk_right u v)
    simp [rigidityMatrix, hwu, hwv]

/-- Multiplying `rigidityMatrix F` by a flattened velocity field evaluates each row via the
undirected rigidity functional `EuclideanGeometry.undirectedRigidityRow`. -/
theorem rigidityMatrix_mulVec_flattenVelocityEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (F : BarJointFramework V d) (u : V → EuclideanSpace ℝ (Fin d))
    (e : F.graph.edgeSet) :
    (rigidityMatrix F *ᵥ flattenVelocityEquiv V d u) e =
      EuclideanGeometry.undirectedRigidityRow F.pos e.1 u := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : F.graph.Adj a b := he
    rw [EuclideanGeometry.undirectedRigidityRow_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    have hrow :
        ∀ w : V, ∑ k : Fin d,
            rigidityMatrix F ⟨s(a, b), hab⟩ (w, k) * flattenVelocityEquiv V d u (w, k) =
          (if w = a then ∑ k : Fin d, (F.pos a k - F.pos b k) * u a k else 0) -
          (if w = b then ∑ k : Fin d, (F.pos a k - F.pos b k) * u b k else 0) := by
      intro w
      by_cases hwa : w = a
      · subst hwa
        simp [rigidityMatrix_apply_left F hab, hab.ne]
      · by_cases hwb : w = b
        · subst hwb
          simp only [rigidityMatrix_apply_right F hab, flattenVelocityEquiv_apply, hwa,
            ↓reduceIte, zero_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        · have hnot : w ∉ s(a, b) := by
            simp [Sym2.mem_iff, hwa, hwb]
          simp [rigidityMatrix_apply_of_not_mem F ⟨s(a, b), hab⟩ hnot, hwa, hwb]
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, ← Finset.sum_sub_distrib]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring

/-- Membership in `ker (rigidityMatrix F)` corresponds under `flattenVelocityEquiv` to
membership in `EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos`. -/
theorem mem_ker_rigidityMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) (w : V × Fin d → ℝ) :
    w ∈ LinearMap.ker (rigidityMatrix F).mulVecLin ↔
      (flattenVelocityEquiv V d).symm w ∈
        EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos := by
  rw [LinearMap.mem_ker, EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  constructor
  · intro hw a b hab
    have h0 := congr_fun hw ⟨s(a, b), hab⟩
    have hmul := rigidityMatrix_mulVec_flattenVelocityEquiv F
      ((flattenVelocityEquiv V d).symm w) ⟨s(a, b), hab⟩
    rw [LinearEquiv.apply_symm_apply, EuclideanGeometry.undirectedRigidityRow_mk] at hmul
    simpa [Matrix.mulVecLin_apply, hmul] using h0
  · intro hu
    funext e
    have hmul := rigidityMatrix_mulVec_flattenVelocityEquiv F
      ((flattenVelocityEquiv V d).symm w) e
    rw [LinearEquiv.apply_symm_apply] at hmul
    rw [Matrix.mulVecLin_apply, hmul]
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [EuclideanGeometry.undirectedRigidityRow_mk]
      exact hu a b he

/-- The canonical linear equivalence between the nullspace of `rigidityMatrix F` and the
infinitesimal flex submodule `EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos`. -/
def kerRigidityMatrixEquivFlex {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (F : BarJointFramework V d) :
    LinearMap.ker (rigidityMatrix F).mulVecLin ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos where
  toFun w := ⟨(flattenVelocityEquiv V d).symm w.1, (mem_ker_rigidityMatrix_iff F w.1).mp w.2⟩
  invFun u := ⟨flattenVelocityEquiv V d u.1,
    (mem_ker_rigidityMatrix_iff F (flattenVelocityEquiv V d u.1)).mpr (by simp [u.2])⟩
  left_inv w := by
    ext wk
    simp
  right_inv u := by
    ext v k
    simp
  map_add' w₁ w₂ := by
    ext v k
    simp
  map_smul' c w := by
    ext v k
    simp

/-- Forward evaluation of `kerRigidityMatrixEquivFlex` returns the unflattened velocity field. -/
@[simp]
theorem kerRigidityMatrixEquivFlex_apply {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (F : BarJointFramework V d)
    (w : LinearMap.ker (rigidityMatrix F).mulVecLin) :
    (kerRigidityMatrixEquivFlex F w : V → EuclideanSpace ℝ (Fin d)) =
      (flattenVelocityEquiv V d).symm w.1 := by
  rfl

/-- Inverse evaluation of `kerRigidityMatrixEquivFlex` returns the flattened velocity vector. -/
@[simp]
theorem kerRigidityMatrixEquivFlex_symm_apply {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (F : BarJointFramework V d)
    (u : EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos) :
    ((kerRigidityMatrixEquivFlex F).symm u : V × Fin d → ℝ) =
      flattenVelocityEquiv V d u.1 := by
  rfl

/-- The rank of `rigidityMatrix F` coincides with the dimension of the range of the Asimow–Roth
rigidity map `EuclideanGeometry.asimowRothRigidityMap F.graph F.pos`. -/
theorem rank_rigidityMatrix_eq_finrank_range_asimowRoth {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (F : BarJointFramework V d) :
    (rigidityMatrix F).rank =
      Module.finrank ℝ
        (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap F.graph F.pos)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix F).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (EuclideanGeometry.asimowRothRigidityMap F.graph F.pos)
  have hker :
      Module.finrank ℝ (LinearMap.ker (rigidityMatrix F).mulVecLin) =
        Module.finrank ℝ (EuclideanGeometry.infinitesimalFlexSubmodule F.graph F.pos) :=
    (kerRigidityMatrixEquivFlex F).finrank_eq
  rw [EuclideanGeometry.infinitesimalFlexSubmodule_def] at hker
  have hdom :
      Module.finrank ℝ (V × Fin d → ℝ) = Module.finrank ℝ (V → EuclideanSpace ℝ (Fin d)) :=
    (flattenVelocityEquiv V d).symm.finrank_eq
  have hrk : (rigidityMatrix F).rank =
      Module.finrank ℝ (LinearMap.range (rigidityMatrix F).mulVecLin) := rfl
  omega

/-! ### Section 2: Trivial Euclidean Flex Subspace & Infinitesimal Rigidity -/

/-- A bar-joint framework `F = (G, p)` in `ℝ^d` is infinitesimally rigid if every infinitesimal
flex of `F` is the restriction of an infinitesimal rigid motion of `ℝ^d`. -/
def IsInfinitesimallyRigid {V : Type*} {d : ℕ} (F : BarJointFramework V d) : Prop :=
  EuclideanGeometry.IsInfinitesimallyRigid F.graph F.pos

/-- Definitional unfolding of `IsInfinitesimallyRigid`. -/
theorem isInfinitesimallyRigid_def {V : Type*} {d : ℕ} (F : BarJointFramework V d) :
    IsInfinitesimallyRigid F = EuclideanGeometry.IsInfinitesimallyRigid F.graph F.pos := by
  rfl

/-- Characterization of `IsInfinitesimallyRigid F` in terms of
`EuclideanGeometry.IsInfinitesimallyRigid F.graph F.pos`. -/
@[simp]
theorem isInfinitesimallyRigid_iff {V : Type*} {d : ℕ} {F : BarJointFramework V d} :
    IsInfinitesimallyRigid F ↔ EuclideanGeometry.IsInfinitesimallyRigid F.graph F.pos := by
  rfl

/-- Adding bars to a framework preserves infinitesimal rigidity. -/
theorem IsInfinitesimallyRigid.mono {V : Type*} {d : ℕ} {F₁ F₂ : BarJointFramework V d}
    (hG : F₁.graph ≤ F₂.graph) (hp : F₁.pos = F₂.pos) (h₁ : IsInfinitesimallyRigid F₁) :
    IsInfinitesimallyRigid F₂ := by
  rw [isInfinitesimallyRigid_iff, EuclideanGeometry.isInfinitesimallyRigid_iff] at h₁ ⊢
  apply le_antisymm
  · intro u hu
    rw [← hp, ← h₁]
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu ⊢
    intro i j hij
    rw [hp]
    exact hu i j (hG hij)
  · exact EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap F₂.graph F₂.pos

private theorem isInfinitesimallyRigid_compAffineIsometry {V : Type*} {d : ℕ}
    (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hF : IsInfinitesimallyRigid F) :
    IsInfinitesimallyRigid (F.compAffineIsometry Ψ) := by
  rw [isInfinitesimallyRigid_iff, EuclideanGeometry.isInfinitesimallyRigid_iff] at hF ⊢
  apply le_antisymm
  · intro u hu
    let L := Ψ.linearIsometryEquiv
    have hu' : (fun i ↦ L.symm (u i)) ∈
        LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap F.graph F.pos) := by
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu ⊢
      intro i j hij
      have hsub : Ψ (F.pos i) - Ψ (F.pos j) = L (F.pos i - F.pos j) :=
        (Ψ.map_vsub (F.pos i) (F.pos j)).symm
      have hij' := hu i j hij
      rw [BarJointFramework.compAffineIsometry_pos, Function.comp_apply, Function.comp_apply,
        hsub] at hij'
      have hmap : ⟪L (F.pos i - F.pos j), L (L.symm (u i) - L.symm (u j))⟫_ℝ = 0 := by
        simpa [map_sub] using hij'
      rwa [L.inner_map_map] at hmap
    rw [hF, EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hu'
    rcases hu' with ⟨v, hv, hvp⟩
    rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]
    refine ⟨fun x ↦ L (v (Ψ.symm x)), ?_, ?_⟩
    · rw [EuclideanGeometry.isInfinitesimalRigidMotion_iff] at hv ⊢
      intro x y
      have hsub : x - y = L (Ψ.symm x - Ψ.symm y) := by
        have h1 : Ψ (Ψ.symm x) - Ψ (Ψ.symm y) = L (Ψ.symm x - Ψ.symm y) :=
          (Ψ.map_vsub (Ψ.symm x) (Ψ.symm y)).symm
        simpa using h1
      rw [← map_sub, hsub, L.inner_map_map]
      exact hv (Ψ.symm x) (Ψ.symm y)
    · funext i
      have hi : v (F.pos i) = L.symm (u i) := congr_fun hvp i
      simp [L, hi]
  · exact EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _

/-- Infinitesimal rigidity is invariant under ambient Euclidean affine isometries. -/
theorem isInfinitesimallyRigid_compAffineIsometry_iff {V : Type*} {d : ℕ}
    (F : BarJointFramework V d)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsInfinitesimallyRigid (F.compAffineIsometry Ψ) ↔ IsInfinitesimallyRigid F := by
  constructor
  · intro h
    have hback := isInfinitesimallyRigid_compAffineIsometry (F.compAffineIsometry Ψ) Ψ.symm h
    have heq : (F.compAffineIsometry Ψ).compAffineIsometry Ψ.symm = F := by
      refine BarJointFramework.ext rfl ?_
      funext v
      simp
    rwa [heq] at hback
  · exact isInfinitesimallyRigid_compAffineIsometry F Ψ

private theorem isInfinitesimallyRigid_comapIso {V W : Type*} {d : ℕ}
    (F : BarJointFramework W d) {G : SimpleGraph V} (σ : G ≃g F.graph)
    (hF : IsInfinitesimallyRigid F) :
    IsInfinitesimallyRigid (F.comapIso σ) := by
  rw [isInfinitesimallyRigid_iff, EuclideanGeometry.isInfinitesimallyRigid_iff] at hF ⊢
  apply le_antisymm
  · intro u hu
    have hu' : (u ∘ σ.symm) ∈
        LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap F.graph F.pos) := by
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu ⊢
      intro i j hij
      have hij' : G.Adj (σ.symm i) (σ.symm j) := by
        simpa using (σ.map_rel_iff (a := σ.symm i) (b := σ.symm j)).mp (by simpa using hij)
      simpa using hu (σ.symm i) (σ.symm j) hij'
    rw [hF, EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hu'
    rcases hu' with ⟨v, hv, hvp⟩
    rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]
    refine ⟨v, hv, ?_⟩
    funext i
    have hi := congr_fun hvp (σ i)
    simpa using hi
  · exact EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _

/-- Infinitesimal rigidity is invariant under simple-graph isomorphisms. -/
theorem isInfinitesimallyRigid_comapIso_iff {V W : Type*} {d : ℕ}
    (F : BarJointFramework W d) {G : SimpleGraph V} (σ : G ≃g F.graph) :
    IsInfinitesimallyRigid (F.comapIso σ) ↔ IsInfinitesimallyRigid F := by
  constructor
  · intro h
    have hback := isInfinitesimallyRigid_comapIso (F.comapIso σ) σ.symm h
    have heq : (F.comapIso σ).comapIso σ.symm = F := by
      refine BarJointFramework.ext rfl ?_
      funext v
      exact congr_arg F.pos (σ.apply_symm_apply v)
    rwa [heq] at hback
  · exact isInfinitesimallyRigid_comapIso F σ

/-- The subspace of trivial infinitesimal flexes of `F`, flattened into `V × Fin d → ℝ`. -/
noncomputable def trivialFlexSpace {V : Type*} {d : ℕ} (F : BarJointFramework V d) :
    Submodule ℝ (V × Fin d → ℝ) :=
  (EuclideanGeometry.trivialFlexSubmodule F.pos).map (flattenVelocityEquiv V d).toLinearMap

/-- Definitional unfolding of `trivialFlexSpace`. -/
theorem trivialFlexSpace_def {V : Type*} {d : ℕ} (F : BarJointFramework V d) :
    trivialFlexSpace F =
      (EuclideanGeometry.trivialFlexSubmodule F.pos).map
        (flattenVelocityEquiv V d).toLinearMap := by
  rfl

/-- Membership in `trivialFlexSpace F` corresponds under `(flattenVelocityEquiv V d).symm` to
membership in `EuclideanGeometry.trivialFlexSubmodule F.pos`. -/
theorem mem_trivialFlexSpace_iff {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (w : V × Fin d → ℝ) :
    w ∈ trivialFlexSpace F ↔
      (flattenVelocityEquiv V d).symm w ∈ EuclideanGeometry.trivialFlexSubmodule F.pos := by
  rw [trivialFlexSpace, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro hw
    exact ⟨(flattenVelocityEquiv V d).symm w, hw, by simp⟩

/-- Every trivial infinitesimal flex lies in the kernel of the rigidity matrix. -/
theorem trivialFlexSpace_le_ker_rigidityMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) :
    trivialFlexSpace F ≤ LinearMap.ker (rigidityMatrix F).mulVecLin := by
  intro w hw
  rw [mem_trivialFlexSpace_iff] at hw
  rw [mem_ker_rigidityMatrix_iff]
  exact EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap F.graph F.pos hw

/-- For an affinely spanning framework in `ℝ^d`, the flattened trivial flex space has dimension
`d(d + 1) / 2`. -/
theorem finrank_trivialFlexSpace_of_affineSpan_eq_top {V : Type*} {d : ℕ}
    {F : BarJointFramework V d} (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    Module.finrank ℝ (trivialFlexSpace F) = d * (d + 1) / 2 := by
  rw [trivialFlexSpace, LinearEquiv.finrank_map_eq]
  exact EuclideanGeometry.finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp

/-- Binomial-coefficient form of the trivial flex dimension for affinely spanning frameworks. -/
theorem finrank_trivialFlexSpace_of_affineSpan_eq_top_eq_choose {V : Type*} {d : ℕ}
    {F : BarJointFramework V d} (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    Module.finrank ℝ (trivialFlexSpace F) = (d + 1).choose 2 := by
  rw [trivialFlexSpace, LinearEquiv.finrank_map_eq,
    ← (EuclideanGeometry.trivialFlexLinearEquivOfAffineSpanEqTop hp).finrank_eq]
  exact EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose d

/-- Rank upper bound `rank R(F) + C(d + 1, 2) ≤ d|V|` for any affinely spanning framework. -/
theorem rank_rigidityMatrix_add_choose_le_of_affineSpan_eq_top {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {F : BarJointFramework V d}
    (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    (rigidityMatrix F).rank + (d + 1).choose 2 ≤ d * Fintype.card V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix F).mulVecLin
  have hle : Module.finrank ℝ (trivialFlexSpace F) ≤
      Module.finrank ℝ (LinearMap.ker (rigidityMatrix F).mulVecLin) :=
    Submodule.finrank_mono (trivialFlexSpace_le_ker_rigidityMatrix F)
  rw [finrank_trivialFlexSpace_of_affineSpan_eq_top_eq_choose hp] at hle
  have hdom : Module.finrank ℝ (V × Fin d → ℝ) = d * Fintype.card V := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_prod, mul_comm]
  have hrk : (rigidityMatrix F).rank =
      Module.finrank ℝ (LinearMap.range (rigidityMatrix F).mulVecLin) := rfl
  omega

/-- A framework is infinitesimally rigid iff the kernel of its rigidity matrix equals the
flattened trivial flex space. -/
theorem isInfinitesimallyRigid_iff_ker_rigidityMatrix_eq_trivialFlexSpace {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (F : BarJointFramework V d) :
    IsInfinitesimallyRigid F ↔
      LinearMap.ker (rigidityMatrix F).mulVecLin = trivialFlexSpace F := by
  rw [isInfinitesimallyRigid_iff, EuclideanGeometry.isInfinitesimallyRigid_iff]
  constructor
  · intro h
    ext w
    rw [mem_ker_rigidityMatrix_iff, mem_trivialFlexSpace_iff,
      EuclideanGeometry.infinitesimalFlexSubmodule_def, h]
  · intro h
    ext u
    have hu : flattenVelocityEquiv V d u ∈ LinearMap.ker (rigidityMatrix F).mulVecLin ↔
        flattenVelocityEquiv V d u ∈ trivialFlexSpace F := by
      rw [h]
    rw [mem_ker_rigidityMatrix_iff, mem_trivialFlexSpace_iff, LinearEquiv.symm_apply_apply,
      EuclideanGeometry.infinitesimalFlexSubmodule_def] at hu
    exact hu

/-- Rank characterization of infinitesimal rigidity for affinely spanning frameworks in `ℝ^d`:
`F` is infinitesimally rigid iff `rank R(F) + d(d + 1)/2 = d|V|`. -/
theorem isInfinitesimallyRigid_iff_rank_rigidityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : BarJointFramework V d} (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    IsInfinitesimallyRigid F ↔
      (rigidityMatrix F).rank + d * (d + 1) / 2 = d * Fintype.card V := by
  rw [isInfinitesimallyRigid_iff,
    EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq F.graph hp,
    ← rank_rigidityMatrix_eq_finrank_range_asimowRoth F]
  have hle := EuclideanGeometry.rigidMotionDim_le_configDim_of_affineSpan_eq_top hp
  have hcomm : Fintype.card V * d = d * Fintype.card V := mul_comm _ _
  omega

/-- Binomial-coefficient form of the rigidity-matrix rank criterion for affinely spanning
frameworks. -/
theorem isInfinitesimallyRigid_iff_rank_rigidityMatrix_choose {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {F : BarJointFramework V d}
    (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    IsInfinitesimallyRigid F ↔
      (rigidityMatrix F).rank + (d + 1).choose 2 = d * Fintype.card V := by
  have hchoose : (d + 1).choose 2 = d * (d + 1) / 2 := by
    rw [← EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose d,
      EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule d]
  rw [hchoose, isInfinitesimallyRigid_iff_rank_rigidityMatrix hp]

/-! ### Section 3: Equilibrium Self-Stresses (`ker Rᵀ`) & Maxwell–Calladine Duality -/

/-- Convert an edge-indexed stress vector `ω : F.graph.edgeSet → ℝ` into a symmetric vertex-pair
stress function `V → V → ℝ` supported on the edges of `F.graph`. -/
noncomputable def edgeStressToSymStress {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : F.graph.edgeSet → ℝ) : V → V → ℝ := by
  classical
  exact fun i j ↦ if h : F.graph.Adj i j then ω ⟨s(i, j), h⟩ else 0

/-- Evaluation of `edgeStressToSymStress F ω` on an adjacent vertex pair. -/
theorem edgeStressToSymStress_apply_of_adj {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : F.graph.edgeSet → ℝ) {i j : V} (hij : F.graph.Adj i j) :
    edgeStressToSymStress F ω i j = ω ⟨s(i, j), hij⟩ := by
  classical
  simp [edgeStressToSymStress, hij]

/-- Evaluation of `edgeStressToSymStress F ω` vanishes on non-adjacent vertex pairs. -/
theorem edgeStressToSymStress_apply_of_not_adj {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : F.graph.edgeSet → ℝ) {i j : V} (hij : ¬ F.graph.Adj i j) :
    edgeStressToSymStress F ω i j = 0 := by
  classical
  simp [edgeStressToSymStress, hij]

/-- The symmetric extension `edgeStressToSymStress F ω` is a graph-supported framework stress on
`F.graph`. -/
theorem isFrameworkStress_edgeStressToSymStress {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : F.graph.edgeSet → ℝ) :
    EuclideanGeometry.IsFrameworkStress F.graph (edgeStressToSymStress F ω) := by
  rw [EuclideanGeometry.isFrameworkStress_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ edgeStressToSymStress_apply_of_not_adj F ω hij⟩
  by_cases hij : F.graph.Adj i j
  · have hji : F.graph.Adj j i := hij.symm
    rw [edgeStressToSymStress_apply_of_adj F ω hij, edgeStressToSymStress_apply_of_adj F ω hji]
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · have hji : ¬ F.graph.Adj j i := fun h ↦ hij h.symm
    rw [edgeStressToSymStress_apply_of_not_adj F ω hij,
      edgeStressToSymStress_apply_of_not_adj F ω hji]

/-- Restrict a symmetric vertex-pair stress function `ω : V → V → ℝ` to an edge-indexed vector on
`F.graph.edgeSet`. -/
def symStressToEdgeStress {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : V → V → ℝ) (hω : ∀ i j : V, ω i j = ω j i) : F.graph.edgeSet → ℝ :=
  fun e ↦ Sym2.lift ⟨ω, hω⟩ e.1

/-- Evaluation of `symStressToEdgeStress` on an edge `{u, v}`. -/
@[simp]
theorem symStressToEdgeStress_apply_mk {V : Type*} {d : ℕ} (F : BarJointFramework V d)
    (ω : V → V → ℝ) (hω : ∀ i j : V, ω i j = ω j i) {u v : V} (huv : F.graph.Adj u v) :
    symStressToEdgeStress F ω hω ⟨s(u, v), huv⟩ = ω u v := by
  rfl

/-- Restricting the symmetric extension of an edge stress `ω` recovers `ω`. -/
theorem symStressToEdgeStress_edgeStressToSymStress {V : Type*} {d : ℕ}
    (F : BarJointFramework V d) (ω : F.graph.edgeSet → ℝ) :
    symStressToEdgeStress F (edgeStressToSymStress F ω)
      (isFrameworkStress_edgeStressToSymStress F ω).symm = ω := by
  funext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    exact edgeStressToSymStress_apply_of_adj F ω he

/-- Extending the edge restriction of a framework stress `ω` recovers `ω`. -/
theorem edgeStressToSymStress_symStressToEdgeStress {V : Type*} {d : ℕ}
    (F : BarJointFramework V d) {ω : V → V → ℝ}
    (hω : EuclideanGeometry.IsFrameworkStress F.graph ω) :
    edgeStressToSymStress F (symStressToEdgeStress F ω hω.symm) = ω := by
  funext i j
  by_cases hij : F.graph.Adj i j
  · rw [edgeStressToSymStress_apply_of_adj F _ hij, symStressToEdgeStress_apply_mk]
  · rw [edgeStressToSymStress_apply_of_not_adj F _ hij, hω.eq_zero_of_not_adj hij]

/-- Evaluating `(rigidityMatrix F)ᵀ *ᵥ ω` at `(v, k)` yields the `k`-th coordinate of the net
equilibrium force `∑ j, ω_{vj} (p_v - p_j)` at vertex `v`. -/
theorem transpose_rigidityMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) [Fintype F.graph.edgeSet] (ω : F.graph.edgeSet → ℝ)
    (v : V) (k : Fin d) :
    ((rigidityMatrix F)ᵀ *ᵥ ω) (v, k) =
      (∑ j : V, edgeStressToSymStress F ω v j • (F.pos v - F.pos j)) k := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply]
  -- Step 1: Restrict the matrix-vector product to edges incident to `v`.
  have hfilter :
      ∑ e : F.graph.edgeSet, rigidityMatrix F e (v, k) * ω e =
        ∑ e ∈ Finset.univ.filter (fun e : F.graph.edgeSet ↦ v ∈ e.1),
          rigidityMatrix F e (v, k) * ω e := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [rigidityMatrix_apply_of_not_mem F e he k, zero_mul]
  -- Step 2: Restrict the equilibrium sum to neighbors of `v`.
  have hrhs :
      (∑ j : V, edgeStressToSymStress F ω v j • (F.pos v - F.pos j)) k =
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ F.graph.Adj v j),
          edgeStressToSymStress F ω v j * (F.pos v k - F.pos j k) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ F.graph.Adj v j)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ F.graph.Adj v j),
          edgeStressToSymStress F ω v j * (F.pos v k - F.pos j k) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [edgeStressToSymStress_apply_of_not_adj F ω hj, zero_mul]
    rw [hzero, add_zero]
  -- Step 3: Biject edges incident to `v` with neighbors `j` of `v`.
  rw [hfilter, hrhs]
  symm
  refine Finset.sum_bij
    (i := fun j hj ↦ (⟨s(v, j), (Finset.mem_filter.mp hj).2⟩ : F.graph.edgeSet))
    (hi := fun j hj ↦ ?_)
    (i_inj := fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (i_surj := fun e he ↦ ?_)
    (h := fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Sym2.mem_mk_left v j
  · have h1 : F.graph.Adj v j₁ := (Finset.mem_filter.mp hj₁).2
    have hs : s(v, j₁) = s(v, j₂) := congr_arg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨_, h21⟩
    · rfl
    · exact (h1.ne h21.symm).elim
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at he
      rcases he with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact he'
      · refine ⟨a, ?_, Subtype.ext Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact he'.symm
  · have hij : F.graph.Adj v j := (Finset.mem_filter.mp hj).2
    rw [edgeStressToSymStress_apply_of_adj F ω hij, rigidityMatrix_apply_left F hij, mul_comm]

/-- A stress vector `ω : F.graph.edgeSet → ℝ` lies in `ker (rigidityMatrix F)ᵀ` iff its
symmetric extension `edgeStressToSymStress F ω` is an equilibrium stress of `(F.graph, F.pos)`. -/
theorem mem_ker_transpose_rigidityMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) [Fintype F.graph.edgeSet] (ω : F.graph.edgeSet → ℝ) :
    ω ∈ LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin ↔
      EuclideanGeometry.IsEquilibriumStress F.graph F.pos (edgeStressToSymStress F ω) := by
  rw [LinearMap.mem_ker, EuclideanGeometry.isEquilibriumStress_iff]
  constructor
  · intro hω
    refine ⟨isFrameworkStress_edgeStressToSymStress F ω, fun v ↦ ?_⟩
    ext k
    have hvk := congr_fun hω (v, k)
    rw [Matrix.mulVecLin_apply, transpose_rigidityMatrix_mulVec_apply] at hvk
    simpa using hvk
  · rintro ⟨_, heq⟩
    funext ⟨v, k⟩
    rw [Matrix.mulVecLin_apply, transpose_rigidityMatrix_mulVec_apply, heq v]
    rfl

/-- The canonical linear equivalence between `ker (rigidityMatrix F)ᵀ` and the equilibrium
self-stress submodule `EuclideanGeometry.equilibriumStressSubmodule F.graph F.pos`. -/
noncomputable def kerTransposeRigidityMatrixEquivStress {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (F : BarJointFramework V d) [Fintype F.graph.edgeSet] :
    LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin ≃ₗ[ℝ]
      EuclideanGeometry.equilibriumStressSubmodule F.graph F.pos where
  toFun ω := ⟨edgeStressToSymStress F ω.1,
    (EuclideanGeometry.mem_equilibriumStressSubmodule_iff).mpr
      ((mem_ker_transpose_rigidityMatrix_iff F ω.1).mp ω.2)⟩
  invFun σ :=
    have hσ : EuclideanGeometry.IsEquilibriumStress F.graph F.pos σ.1 :=
      (EuclideanGeometry.mem_equilibriumStressSubmodule_iff).mp σ.2
    ⟨symStressToEdgeStress F σ.1 hσ.isFrameworkStress.symm,
      (mem_ker_transpose_rigidityMatrix_iff F _).mpr
        (by rwa [edgeStressToSymStress_symStressToEdgeStress F hσ.isFrameworkStress])⟩
  left_inv ω := by
    ext e
    exact congr_fun (symStressToEdgeStress_edgeStressToSymStress F ω.1) e
  right_inv σ := by
    have hσ : EuclideanGeometry.IsEquilibriumStress F.graph F.pos σ.1 :=
      (EuclideanGeometry.mem_equilibriumStressSubmodule_iff).mp σ.2
    ext i j
    exact congr_fun (congr_fun
      (edgeStressToSymStress_symStressToEdgeStress F hσ.isFrameworkStress) i) j
  map_add' ω₁ ω₂ := by
    ext i j
    by_cases hij : F.graph.Adj i j
    · simp [edgeStressToSymStress_apply_of_adj F _ hij]
    · simp [edgeStressToSymStress_apply_of_not_adj F _ hij]
  map_smul' c ω := by
    ext i j
    by_cases hij : F.graph.Adj i j
    · simp [edgeStressToSymStress_apply_of_adj F _ hij]
    · simp [edgeStressToSymStress_apply_of_not_adj F _ hij]

/-- Forward evaluation of `kerTransposeRigidityMatrixEquivStress` returns the symmetric
extension `edgeStressToSymStress F ω.1`. -/
@[simp]
theorem kerTransposeRigidityMatrixEquivStress_apply {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (F : BarJointFramework V d) [Fintype F.graph.edgeSet]
    (ω : LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin) :
    (kerTransposeRigidityMatrixEquivStress F ω : V → V → ℝ) =
      edgeStressToSymStress F ω.1 := by
  rfl

/-- Rank-nullity identity for the transpose rigidity matrix:
`dim (ker R(F)ᵀ) + rank R(F) = |E|`. -/
theorem finrank_ker_transpose_add_rank_rigidityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (F : BarJointFramework V d) [Fintype F.graph.edgeSet] :
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin) + (rigidityMatrix F).rank =
      Fintype.card F.graph.edgeSet := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix F)ᵀ.mulVecLin
  have htr : Module.finrank ℝ (LinearMap.range (rigidityMatrix F)ᵀ.mulVecLin) =
      (rigidityMatrix F).rank := by
    change (rigidityMatrix F)ᵀ.rank = (rigidityMatrix F).rank
    exact Matrix.rank_transpose (rigidityMatrix F)
  have hdom : Module.finrank ℝ (F.graph.edgeSet → ℝ) = Fintype.card F.graph.edgeSet := by
    rw [Module.finrank_pi_fintype]
    simp
  omega

/-- Maxwell–Calladine rank-nullity count (natural-number form):
`dim (ker R(F)) + |E| = dim (ker R(F)ᵀ) + d|V|`. -/
theorem maxwell_calladine_count {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (F : BarJointFramework V d) [Fintype F.graph.edgeSet] :
    Module.finrank ℝ (LinearMap.ker (rigidityMatrix F).mulVecLin) +
        Fintype.card F.graph.edgeSet =
      Module.finrank ℝ (LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin) + d * Fintype.card V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix F).mulVecLin
  have h2 := finrank_ker_transpose_add_rank_rigidityMatrix F
  have hdom : Module.finrank ℝ (V × Fin d → ℝ) = d * Fintype.card V := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_prod, mul_comm]
  have hrk : (rigidityMatrix F).rank =
      Module.finrank ℝ (LinearMap.range (rigidityMatrix F).mulVecLin) := rfl
  omega

/-- Signed integer Maxwell–Calladine index theorem for affinely spanning frameworks in `ℝ^d`:
if `m = dim(ker R) - C(d + 1, 2)` is the number of internal mechanisms and `s = dim(ker Rᵀ)` is
the number of independent self-stresses, then `m - s = d|V| - |E| - C(d + 1, 2)`. -/
theorem maxwell_calladine_int_of_affineSpan_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : BarJointFramework V d} [Fintype F.graph.edgeSet]
    (hp : affineSpan ℝ (Set.range F.pos) = ⊤) :
    ((Module.finrank ℝ (LinearMap.ker (rigidityMatrix F).mulVecLin) -
          (d + 1).choose 2 : ℕ) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin) : ℤ) =
      (d * Fintype.card V : ℤ) - (Fintype.card F.graph.edgeSet : ℤ) - ((d + 1).choose 2 : ℤ) := by
  have htriv : (d + 1).choose 2 ≤
      Module.finrank ℝ (LinearMap.ker (rigidityMatrix F).mulVecLin) := by
    rw [← finrank_trivialFlexSpace_of_affineSpan_eq_top_eq_choose hp]
    exact Submodule.finrank_mono (trivialFlexSpace_le_ker_rigidityMatrix F)
  have hmc := maxwell_calladine_count F
  omega

/-! ### Section 4: Maxwell's Necessary `(d, C(d+1, 2))`-Sparsity & Tightness Condition -/

/-- A bar-joint framework `F` is minimally infinitesimally rigid if it is infinitesimally rigid
and deleting any single edge destroys infinitesimal rigidity. -/
def IsMinimallyInfinitesimallyRigid {V : Type*} {d : ℕ} (F : BarJointFramework V d) : Prop :=
  IsInfinitesimallyRigid F ∧ ∀ e ∈ F.graph.edgeSet, ¬ IsInfinitesimallyRigid (F.deleteEdge e)

/-- Definitional unfolding of `IsMinimallyInfinitesimallyRigid`. -/
theorem isMinimallyInfinitesimallyRigid_def {V : Type*} {d : ℕ} (F : BarJointFramework V d) :
    IsMinimallyInfinitesimallyRigid F =
      (IsInfinitesimallyRigid F ∧
        ∀ e ∈ F.graph.edgeSet, ¬ IsInfinitesimallyRigid (F.deleteEdge e)) := by
  rfl

/-- Unfolding equivalence for `IsMinimallyInfinitesimallyRigid`. -/
theorem isMinimallyInfinitesimallyRigid_iff {V : Type*} {d : ℕ} {F : BarJointFramework V d} :
    IsMinimallyInfinitesimallyRigid F ↔
      IsInfinitesimallyRigid F ∧
        ∀ e ∈ F.graph.edgeSet, ¬ IsInfinitesimallyRigid (F.deleteEdge e) := by
  rfl

/-- Every minimally infinitesimally rigid framework is infinitesimally rigid. -/
theorem IsMinimallyInfinitesimallyRigid.isInfinitesimallyRigid {V : Type*} {d : ℕ}
    {F : BarJointFramework V d} (h : IsMinimallyInfinitesimallyRigid F) :
    IsInfinitesimallyRigid F :=
  h.1

/-- Deleting any edge from a minimally infinitesimally rigid framework destroys infinitesimal
rigidity. -/
theorem IsMinimallyInfinitesimallyRigid.not_isInfinitesimallyRigid_deleteEdge {V : Type*} {d : ℕ}
    {F : BarJointFramework V d} (h : IsMinimallyInfinitesimallyRigid F) {e : Sym2 V}
    (he : e ∈ F.graph.edgeSet) :
    ¬ IsInfinitesimallyRigid (F.deleteEdge e) :=
  h.2 e he

/-- **Maxwell's Necessary Sparsity and Tightness Theorem (1864)**:
Every minimally infinitesimally rigid bar-joint framework on `|V| ≥ d` vertices in `ℝ^d` has a
`(d, C(d + 1, 2))`-tight underlying graph. -/
theorem maxwell_sparsity_count_necessary {V : Type*} [Fintype V] {d : ℕ}
    (hV : d ≤ Fintype.card V) {F : BarJointFramework V d}
    (hmin : IsMinimallyInfinitesimallyRigid F) :
    F.graph.IsRigidityTight d :=
  EuclideanGeometry.isRigidityTight_of_isInfinitesimallyRigid_minimal hV hmin.1 hmin.2

/-- Expanded combinatorial form of Maxwell's necessary count: every vertex subset `S` of size at
least `d` spans at most `d|S| - C(d + 1, 2)` edges, with equality on `V`. -/
theorem maxwell_sparsity_count_necessary_expanded {V : Type*} [Fintype V] {d : ℕ}
    (hV : d ≤ Fintype.card V) {F : BarJointFramework V d}
    (hmin : IsMinimallyInfinitesimallyRigid F) :
    (∀ S : Finset V, d ≤ S.card →
        Nat.card (F.graph.induce (S : Set V)).edgeSet + (d + 1).choose 2 ≤ d * S.card) ∧
      Nat.card F.graph.edgeSet + (d + 1).choose 2 = d * Fintype.card V := by
  have htight := maxwell_sparsity_count_necessary hV hmin
  rw [SimpleGraph.isRigidityTight_iff, SimpleGraph.isRigiditySparse_iff] at htight
  exact htight

/-- A minimally infinitesimally rigid framework on `|V| ≥ d` vertices in `ℝ^d` has full row rank:
`rank R(F) = |E|`. -/
theorem rank_rigidityMatrix_eq_card_edgeSet_of_isMinimallyInfinitesimallyRigid {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} (hV : d ≤ Fintype.card V)
    {F : BarJointFramework V d} [Fintype F.graph.edgeSet]
    (hmin : IsMinimallyInfinitesimallyRigid F) :
    (rigidityMatrix F).rank = Fintype.card F.graph.edgeSet := by
  have htight := maxwell_sparsity_count_necessary hV hmin
  rw [SimpleGraph.isRigidityTight_iff] at htight
  have hrk := EuclideanGeometry.finrank_range_add_choose_of_isInfinitesimallyRigid hV hmin.1
  rw [← rank_rigidityMatrix_eq_finrank_range_asimowRoth F] at hrk
  have hcard : Nat.card F.graph.edgeSet = Fintype.card F.graph.edgeSet := Nat.card_eq_fintype_card
  omega

/-- A minimally infinitesimally rigid framework on `|V| ≥ d` vertices in `ℝ^d` carries no nonzero
equilibrium self-stress: `ker R(F)ᵀ = ⊥`. -/
theorem ker_transpose_rigidityMatrix_eq_bot_of_isMinimallyInfinitesimallyRigid {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} (hV : d ≤ Fintype.card V)
    {F : BarJointFramework V d} [Fintype F.graph.edgeSet]
    (hmin : IsMinimallyInfinitesimallyRigid F) :
    LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin = ⊥ := by
  have h1 := finrank_ker_transpose_add_rank_rigidityMatrix F
  have h2 := rank_rigidityMatrix_eq_card_edgeSet_of_isMinimallyInfinitesimallyRigid hV hmin
  have hzero : Module.finrank ℝ (LinearMap.ker (rigidityMatrix F)ᵀ.mulVecLin) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp hzero

/-! ### Section 5: Henneberg Type-0 & Type-1 Moves, Laman Sufficiency & Concrete Witnesses -/

/-- **Henneberg Type-0 and Type-1 Preservation of Laman Infinitesimal Rigidity**:
Given a planar infinitesimally rigid Laman framework `F` on `|V| ≥ 2` vertices:
- Every Henneberg type-0 extension attaching a new vertex at a point `xStar` not collinear with
  `p(a), p(b)` produces a Laman graph and an infinitesimally rigid framework.
- Every Henneberg type-1 extension subdividing an edge `{a, b}` and connecting to a third vertex
  `c` with `p(a), p(b), p(c)` non-collinear produces a Laman graph and admits an infinitesimally
  rigid planar realization. -/
theorem henneberg_zeroOne_preserves_lamanRigidity {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) {F : BarJointFramework V 2}
    (hL : F.graph.IsLamanGraph) (hrig : IsInfinitesimallyRigid F) :
    (∀ a b : V, a ≠ b → ∀ xStar : EuclideanSpace ℝ (Fin 2),
      ¬ Collinear ℝ ({F.pos a, F.pos b, xStar} : Set (EuclideanSpace ℝ (Fin 2))) →
      (F.graph.hennebergZeroExt a b).IsLamanGraph ∧
        IsInfinitesimallyRigid
          ⟨F.graph.hennebergZeroExt a b, EuclideanGeometry.extendConfig F.pos xStar⟩) ∧
    (∀ a b c : V, F.graph.Adj a b → a ≠ c → b ≠ c →
      ¬ Collinear ℝ ({F.pos a, F.pos b, F.pos c} : Set (EuclideanSpace ℝ (Fin 2))) →
      (F.graph.hennebergOneExt a b c).IsLamanGraph ∧
        ∃ q : Option V → EuclideanSpace ℝ (Fin 2),
          IsInfinitesimallyRigid ⟨F.graph.hennebergOneExt a b c, q⟩) := by
  constructor
  · intro a b hab xStar hnc
    refine ⟨(SimpleGraph.isLamanGraph_hennebergZeroExt_iff F.graph hV hab).mpr hL, ?_⟩
    exact (EuclideanGeometry.isInfinitesimallyRigid_hennebergZeroExt_iff_of_not_collinear
      F.graph F.pos hnc).mpr hrig
  · intro a b c hab hac hbc hnc
    refine ⟨hL.hennebergOneExt hab hac hbc, ?_⟩
    refine ⟨EuclideanGeometry.extendConfig F.pos
      (AffineMap.lineMap (F.pos a) (F.pos b) (1 / 2 : ℝ)), ?_⟩
    exact hrig.hennebergOneExt_lineMap_of_not_collinear a b c (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) hnc

/-- **Laman's Theorem for Generic Planar Frameworks (1970)**:
For a generic planar realization `p : V → ℝ²` of a finite graph `G` with `|V| ≥ 2`, the framework
`(G, p)` is minimally infinitesimally rigid iff `G` is a `(2, 3)`-tight Laman graph. -/
theorem laman_generic_minimalRigidity_iff {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    IsMinimallyInfinitesimallyRigid ⟨G, p⟩ ↔ G.IsLamanGraph := by
  constructor
  · intro hmin
    have htight := maxwell_sparsity_count_necessary hV hmin
    exact (SimpleGraph.isRigidityTight_two_iff_isLamanGraph).mp htight
  · intro hL
    have hind : G.IsRigidityIndep 2 :=
      SimpleGraph.IsLamanGraph.isRigidityIndep_two (Fintype.card V) rfl hL
    have hrk : G.rigidityRank 2 = Nat.card G.edgeSet :=
      (SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet G 2).mp hind
    have hedge : Nat.card G.edgeSet = 2 * Fintype.card V - 3 :=
      (SimpleGraph.isLamanGraph_iff.mp hL).2.2
    have hrigid : G.IsRigidGraph 2 := by
      rw [SimpleGraph.isRigidGraph_iff_rigidityRank hV]
      have hchoose : (2 + 1).choose 2 = 3 := by decide
      omega
    have hminG : G.IsMinimallyRigidGraph 2 :=
      (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mpr
        ⟨hrigid, hind⟩
    rw [isMinimallyInfinitesimallyRigid_iff]
    refine ⟨(SimpleGraph.isRigidGraph_iff_forall_isGenericConfig.mp hrigid) p hp, ?_⟩
    intro e he hdel
    exact hminG.not_isRigidGraph_deleteEdges_singleton he
      (SimpleGraph.isRigidGraph_iff.mpr ⟨p, hdel⟩)

/-! #### Concrete Planar Witnesses -/

private theorem natCard_edgeSet_deleteEdges_singleton {V : Type*} [Finite V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card]
  have hdel : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext x
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
  rw [hdel]
  have he' : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  exact Finset.card_erase_add_one he'

/-- Standard non-degenerate right-triangle configuration in `ℝ²`: `(0, 0), (1, 0), (0, 1)`. -/
@[expose] def triangleConfig : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

/-- Definitional unfolding of `triangleConfig`. -/
theorem triangleConfig_def :
    triangleConfig = ![!₂[0, 0], !₂[1, 0], !₂[0, 1]] := by
  rfl

/-- First vertex of `triangleConfig` at `(0, 0)`. -/
@[simp]
theorem triangleConfig_zero : triangleConfig 0 = !₂[0, 0] := by
  rfl

/-- Second vertex of `triangleConfig` at `(1, 0)`. -/
@[simp]
theorem triangleConfig_one : triangleConfig 1 = !₂[1, 0] := by
  rfl

/-- Third vertex of `triangleConfig` at `(0, 1)`. -/
@[simp]
theorem triangleConfig_two : triangleConfig 2 = !₂[0, 1] := by
  rfl

/-- The complete triangle framework `K₃` placed at `triangleConfig`. -/
abbrev triangleFramework : BarJointFramework (Fin 3) 2 :=
  ⟨⊤, triangleConfig⟩

/-- Definitional unfolding of `triangleFramework`. -/
theorem triangleFramework_def :
    triangleFramework = ⟨⊤, triangleConfig⟩ := by
  rfl

/-- The three vertices of `triangleConfig` affinely span `ℝ²`. -/
theorem affineSpan_range_triangleConfig :
    affineSpan ℝ (Set.range triangleConfig) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hp0 : triangleConfig 0 ∈ affineSpan ℝ (Set.range triangleConfig) :=
    subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hp1 : triangleConfig 1 ∈ affineSpan ℝ (Set.range triangleConfig) :=
    subset_affineSpan ℝ _ ⟨1, rfl⟩
  have hp2 : triangleConfig 2 ∈ affineSpan ℝ (Set.range triangleConfig) :=
    subset_affineSpan ℝ _ ⟨2, rfl⟩
  have hv1 : triangleConfig 1 -ᵥ triangleConfig 0 ∈
      (affineSpan ℝ (Set.range triangleConfig)).direction :=
    AffineSubspace.vsub_mem_direction hp1 hp0
  have hv2 : triangleConfig 2 -ᵥ triangleConfig 0 ∈
      (affineSpan ℝ (Set.range triangleConfig)).direction :=
    AffineSubspace.vsub_mem_direction hp2 hp0
  have hdir :
      (x 0) • (triangleConfig 1 -ᵥ triangleConfig 0) +
        (x 1) • (triangleConfig 2 -ᵥ triangleConfig 0) ∈
        (affineSpan ℝ (Set.range triangleConfig)).direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
  have hx :
      x = ((x 0) • (triangleConfig 1 -ᵥ triangleConfig 0) +
        (x 1) • (triangleConfig 2 -ᵥ triangleConfig 0)) +ᵥ triangleConfig 0 := by
    ext k
    fin_cases k <;> simp [vsub_eq_sub, vadd_eq_add]
  rw [hx]
  exact AffineSubspace.vadd_mem_of_mem_direction hdir hp0

/-- The triangle `K₃` is infinitesimally rigid in `ℝ²`. -/
theorem isInfinitesimallyRigid_triangleFramework :
    IsInfinitesimallyRigid triangleFramework :=
  EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top triangleConfig
    affineSpan_range_triangleConfig

/-- The triangle `K₃` is a Laman graph. -/
theorem isLamanGraph_triangleFramework :
    triangleFramework.graph.IsLamanGraph :=
  SimpleGraph.isLamanGraph_top_fin_three

/-- The triangle `K₃` is minimally infinitesimally rigid in `ℝ²`. -/
theorem isMinimallyInfinitesimallyRigid_triangleFramework :
    IsMinimallyInfinitesimallyRigid triangleFramework := by
  refine ⟨isInfinitesimallyRigid_triangleFramework, fun e he hdel ↦ ?_⟩
  have hge := EuclideanGeometry.IsInfinitesimallyRigid.card_edgeSet_ge_two_mul_sub_three
    affineSpan_range_triangleConfig hdel
  have hsub := natCard_edgeSet_deleteEdges_singleton (⊤ : SimpleGraph (Fin 3)) he
  have hcard : Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 :=
    (SimpleGraph.isLamanGraph_iff.mp SimpleGraph.isLamanGraph_top_fin_three).2.2
  simp only [BarJointFramework.deleteEdge_graph, Fintype.card_fin] at hge
  omega

/-- The rigidity matrix of the triangle `K₃` has rank `3`. -/
theorem rank_rigidityMatrix_triangleFramework :
    (rigidityMatrix triangleFramework).rank = 3 := by
  have h := (isInfinitesimallyRigid_iff_rank_rigidityMatrix
    affineSpan_range_triangleConfig).mp isInfinitesimallyRigid_triangleFramework
  simp only [Fintype.card_fin] at h
  omega

/-- The triangle `K₃` has no nonzero equilibrium self-stresses (`ker Rᵀ = ⊥`). -/
theorem ker_transpose_rigidityMatrix_triangleFramework :
    LinearMap.ker (rigidityMatrix triangleFramework)ᵀ.mulVecLin = ⊥ :=
  ker_transpose_rigidityMatrix_eq_bot_of_isMinimallyInfinitesimallyRigid (by decide)
    isMinimallyInfinitesimallyRigid_triangleFramework

/-- The 4-cycle bar-joint framework `C₄` placed on the unit square in `ℝ²`. -/
noncomputable abbrev unitSquareCycleFramework : BarJointFramework (Fin 4) 2 :=
  ⟨SimpleGraph.cycleGraph 4, EuclideanGeometry.unitSquareConfig⟩

/-- Definitional unfolding of `unitSquareCycleFramework`. -/
theorem unitSquareCycleFramework_def :
    unitSquareCycleFramework = ⟨SimpleGraph.cycleGraph 4, EuclideanGeometry.unitSquareConfig⟩ := by
  rfl

/-- The unit square `C₄` is not infinitesimally rigid. -/
theorem not_isInfinitesimallyRigid_unitSquareCycleFramework :
    ¬ IsInfinitesimallyRigid unitSquareCycleFramework :=
  EuclideanGeometry.not_isInfinitesimallyRigid_cycleGraph_four_unitSquareConfig

/-- The 4-cycle `C₄` is not a Laman graph. -/
theorem not_isLamanGraph_unitSquareCycleFramework :
    ¬ unitSquareCycleFramework.graph.IsLamanGraph :=
  SimpleGraph.not_isLamanGraph_cycleGraph_four

/-- The horizontal shear velocity field `unitSquareShear` is a nontrivial infinitesimal flex of
the unit square `C₄`: it lies in `ker R(C₄)` but not in `trivialFlexSpace C₄`. -/
theorem unitSquareShear_mem_ker_rigidityMatrix_and_not_trivialFlexSpace :
    flattenVelocityEquiv (Fin 4) 2 EuclideanGeometry.unitSquareShear ∈
        LinearMap.ker (rigidityMatrix unitSquareCycleFramework).mulVecLin ∧
      flattenVelocityEquiv (Fin 4) 2 EuclideanGeometry.unitSquareShear ∉
        trivialFlexSpace unitSquareCycleFramework := by
  rw [mem_ker_rigidityMatrix_iff, mem_trivialFlexSpace_iff, LinearEquiv.symm_apply_apply]
  constructor
  · rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro i j hij
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      first
      | (dsimp only at hij; rw [SimpleGraph.cycleGraph_adj] at hij; exact absurd hij (by decide))
      | simp [EuclideanGeometry.unitSquareConfig_def, EuclideanGeometry.unitSquareShear_def]
  · intro htriv
    rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff] at htriv
    rcases htriv with ⟨v, hv, hvp⟩
    have h02 := (EuclideanGeometry.isInfinitesimalRigidMotion_iff.mp hv)
      (EuclideanGeometry.unitSquareConfig 2) (EuclideanGeometry.unitSquareConfig 0)
    have hv0 : v (EuclideanGeometry.unitSquareConfig 0) = EuclideanGeometry.unitSquareShear 0 :=
      congr_fun hvp 0
    have hv2 : v (EuclideanGeometry.unitSquareConfig 2) = EuclideanGeometry.unitSquareShear 2 :=
      congr_fun hvp 2
    rw [hv2, hv0, PiLp.inner_apply, Fin.sum_univ_two] at h02
    simp [EuclideanGeometry.unitSquareConfig_def, EuclideanGeometry.unitSquareShear_def] at h02

/-- The complete framework `K₄` placed on the unit square in `ℝ²`. -/
noncomputable abbrev unitSquareCompleteFramework : BarJointFramework (Fin 4) 2 :=
  ⟨⊤, EuclideanGeometry.unitSquareConfig⟩

/-- Definitional unfolding of `unitSquareCompleteFramework`. -/
theorem unitSquareCompleteFramework_def :
    unitSquareCompleteFramework = ⟨⊤, EuclideanGeometry.unitSquareConfig⟩ := by
  rfl

/-- The braced unit square `K₄` is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_unitSquareCompleteFramework :
    IsInfinitesimallyRigid unitSquareCompleteFramework :=
  EuclideanGeometry.isInfinitesimallyRigid_top_unitSquareConfig

/-- The Cauchy self-stress on the braced unit square `K₄` yields a nonzero vector in
`ker R(K₄)ᵀ`. -/
theorem unitSquareCauchyStress_mem_ker_transpose_and_ne_zero :
    let ω := symStressToEdgeStress unitSquareCompleteFramework
      EuclideanGeometry.unitSquareCauchyStress
      EuclideanGeometry.isFrameworkStress_unitSquareCauchyStress.symm
    ω ∈ LinearMap.ker (rigidityMatrix unitSquareCompleteFramework)ᵀ.mulVecLin ∧ ω ≠ 0 := by
  intro ω
  constructor
  · rw [mem_ker_transpose_rigidityMatrix_iff,
      edgeStressToSymStress_symStressToEdgeStress unitSquareCompleteFramework
        EuclideanGeometry.isFrameworkStress_unitSquareCauchyStress]
    exact EuclideanGeometry.isEquilibriumStress_unitSquareCauchyStress
  · intro h0
    have h01 : (⊤ : SimpleGraph (Fin 4)).Adj (0 : Fin 4) 1 := by decide
    have hval : ω ⟨s((0 : Fin 4), 1), h01⟩ = 0 := congr_fun h0 ⟨s((0 : Fin 4), 1), h01⟩
    rw [show ω ⟨s((0 : Fin 4), 1), h01⟩ = EuclideanGeometry.unitSquareCauchyStress 0 1 from rfl,
      EuclideanGeometry.unitSquareCauchyStress_def] at hval
    norm_num at hval

/-- The braced unit square `K₄` is overbraced and not minimally infinitesimally rigid. -/
theorem not_isMinimallyInfinitesimallyRigid_unitSquareCompleteFramework :
    ¬ IsMinimallyInfinitesimallyRigid unitSquareCompleteFramework := by
  intro hmin
  have hbot := ker_transpose_rigidityMatrix_eq_bot_of_isMinimallyInfinitesimallyRigid
    (by decide) hmin
  rcases unitSquareCauchyStress_mem_ker_transpose_and_ne_zero with ⟨hmem, hne⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

/-- The planar diamond framework `K₄ - e` constructed from the triangle `K₃` via a Henneberg
type-0 extension attaching a degree-2 vertex at `(1, 1)` to vertices `1` and `2`. -/
abbrev diamondFramework : BarJointFramework (Option (Fin 3)) 2 :=
  ⟨triangleFramework.graph.hennebergZeroExt 1 2,
    EuclideanGeometry.extendConfig triangleConfig !₂[1, 1]⟩

/-- Definitional unfolding of `diamondFramework`. -/
theorem diamondFramework_def :
    diamondFramework =
      ⟨triangleFramework.graph.hennebergZeroExt 1 2,
        EuclideanGeometry.extendConfig triangleConfig !₂[1, 1]⟩ := by
  rfl

/-- The diamond `K₄ - e` is both Laman and infinitesimally rigid via Henneberg type-0
preservation from the triangle `K₃`. -/
theorem isLamanGraph_and_isInfinitesimallyRigid_diamondFramework :
    diamondFramework.graph.IsLamanGraph ∧ IsInfinitesimallyRigid diamondFramework := by
  have hpres := (henneberg_zeroOne_preserves_lamanRigidity (by decide)
    isLamanGraph_triangleFramework isInfinitesimallyRigid_triangleFramework).1
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hnc : ¬ Collinear ℝ
      ({triangleFramework.pos 1, triangleFramework.pos 2, !₂[1, 1]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [EuclideanGeometry.not_collinear_iff_linearIndependent_sub]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply,
      triangleConfig_one, triangleConfig_two] at h0 h1
    fin_cases i
    · exact (by linarith : g 0 = 0)
    · exact (by linarith : g 1 = 0)
  exact hpres 1 2 h12 !₂[1, 1] hnc

/-- The diamond `K₄ - e` is minimally infinitesimally rigid in `ℝ²`. -/
theorem isMinimallyInfinitesimallyRigid_diamondFramework :
    IsMinimallyInfinitesimallyRigid diamondFramework := by
  have hspan : affineSpan ℝ (Set.range diamondFramework.pos) = ⊤ := by
    rw [eq_top_iff, ← affineSpan_range_triangleConfig]
    refine affineSpan_mono ℝ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  refine ⟨isLamanGraph_and_isInfinitesimallyRigid_diamondFramework.2, fun e he hdel ↦ ?_⟩
  have hge := EuclideanGeometry.IsInfinitesimallyRigid.card_edgeSet_ge_two_mul_sub_three
    hspan hdel
  have hsub := natCard_edgeSet_deleteEdges_singleton diamondFramework.graph he
  have hcard : Nat.card diamondFramework.graph.edgeSet = 5 :=
    (SimpleGraph.isLamanGraph_iff.mp
      isLamanGraph_and_isInfinitesimallyRigid_diamondFramework.1).2.2
  simp only [BarJointFramework.deleteEdge_graph, Fintype.card_option, Fintype.card_fin] at hge
  dsimp only [diamondFramework, triangleFramework] at hge hsub hcard
  omega

end PaperLib.Combinatorics.Rigidity
