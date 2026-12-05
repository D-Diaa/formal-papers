/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal Connection Graphs, Holonomy, Gauge Switching, and Connection Laplacians

Algebraic, combinatorial, and Hilbert-space theory for $\mathrm{O}(d)$-connection graphs on
`SimpleGraph V`: Euclidean vector fields, orthogonal connections, oriented edges, walk holonomy,
consistency, gauge switching, incidence and Laplacian matrices ($B_\sigma W_G B_\sigma^\top =
L_\sigma$), Hilbert-space operators, Dirichlet form, harmonic kernel, Hodge orthogonality, and $K_3$
witnesses.

## Main declarations
- `SimpleGraph.EuclideanField`, `SimpleGraph.euclideanFieldEquivFlat`.
- `SimpleGraph.OrthogonalConnection`, `SimpleGraph.OrthogonalConnection.trivial`,
  `SimpleGraph.OrthogonalConnection.allNeg`, `SimpleGraph.OrthogonalConnection.act`,
  `SimpleGraph.OrientedEdge`, `SimpleGraph.isGraphOrientation_orientedEdge`,
  `SimpleGraph.orientedEdgeConnectionEquiv`.
- `SimpleGraph.OrthogonalConnection.walkProd`, `SimpleGraph.OrthogonalConnection.walkAct`,
  `SimpleGraph.OrthogonalConnection.IsConsistent`, `SimpleGraph.OrthogonalConnection.switch`,
  `SimpleGraph.OrthogonalConnection.SwitchingEquiv`,
  `SimpleGraph.OrthogonalConnection.equivalence_switchingEquiv`.
- `SimpleGraph.connIncMatrix`, `SimpleGraph.connWeightDiag`, `SimpleGraph.connLapMatrix`,
  `SimpleGraph.isSymm_connLapMatrix`, `SimpleGraph.isHermitian_connLapMatrix`,
  `SimpleGraph.connIncMatrix_mul_connWeightDiag_mul_transpose`,
  `SimpleGraph.connLapMatrix_trivial_apply`, `SimpleGraph.gaugeBlockMatrix`,
  `SimpleGraph.gaugeBlockMatrix_mem_orthogonalGroup`, `SimpleGraph.connLapMatrix_switch`.
- `SimpleGraph.connGradLinearMap`, `SimpleGraph.connDivLinearMap`, `SimpleGraph.connLapLinearMap`,
  `SimpleGraph.inner_connDivLinearMap_left`, `SimpleGraph.adjoint_connDivLinearMap`,
  `SimpleGraph.inner_connLapLinearMap_right`, `SimpleGraph.posSemidef_connLapMatrix`,
  `SimpleGraph.mem_ker_connGradLinearMap_iff`,
  `SimpleGraph.ker_connLapLinearMap_eq_ker_connGradLinearMap`,
  `SimpleGraph.range_connDivLinearMap_eq_ker_connGradLinearMap_orthogonal`.
- `SimpleGraph.isConsistent_trivial_completeGraph_fin_three`,
  `SimpleGraph.not_isConsistent_allNeg_completeGraph_fin_three`.
-/

@[expose] public section
open Matrix
open scoped BigOperators InnerProductSpace Matrix
namespace SimpleGraph

/-! ### 1. Euclidean Vertex and Edge Vector Fields and Orthogonal Fiber Action -/
section EuclideanField
/-- The $\ell^2$ space of $\mathbb{R}^d$-valued vector fields over an index type `ι`. -/
abbrev EuclideanField (ι : Type*) (d : ℕ) : Type _ := PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin d))

/-- Canonical linear isometry flattening `EuclideanField ι d` to `EuclideanSpace ℝ (ι × Fin d)`. -/
noncomputable def euclideanFieldEquivFlat {ι : Type*} [Fintype ι] (d : ℕ) :
    EuclideanField ι d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin d) where
  toFun f := WithLp.toLp 2 (fun p : ι × Fin d ↦ (f p.1).ofLp p.2)
  invFun g := WithLp.toLp 2 (fun i : ι ↦ WithLp.toLp 2 (fun r : Fin d ↦ g.ofLp (i, r)))
  left_inv f := by ext i r; rfl
  right_inv g := by ext ⟨i, r⟩; rfl
  map_add' f₁ f₂ := by ext ⟨i, r⟩; rfl
  map_smul' c f := by ext ⟨i, r⟩; rfl
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.real_norm_sq_eq (f i)).symm

lemma euclideanFieldEquivFlat_def {ι : Type*} [Fintype ι] (d : ℕ) (f : EuclideanField ι d) :
    euclideanFieldEquivFlat d f = WithLp.toLp 2 (fun p : ι × Fin d ↦ (f p.1).ofLp p.2) := rfl

@[simp, grind =] lemma euclideanFieldEquivFlat_apply {ι : Type*} [Fintype ι] (d : ℕ)
    (f : EuclideanField ι d) (p : ι × Fin d) : euclideanFieldEquivFlat d f p = f p.1 p.2 := rfl

@[simp, grind =] lemma euclideanFieldEquivFlat_symm_apply {ι : Type*} [Fintype ι] (d : ℕ)
    (g : EuclideanSpace ℝ (ι × Fin d)) (i : ι) (r : Fin d) :
    (euclideanFieldEquivFlat d).symm g i r = g (i, r) := rfl
section OrthogonalHelpers
variable {d : ℕ}
private lemma coe_inv_orthogonalGroup (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    (O⁻¹).1 = O.1ᵀ := by
  have h1 : (O⁻¹).1 * O.1 = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (inv_mul_cancel O)
  have h2 : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp O.2
  calc (O⁻¹).1 = (O⁻¹).1 * (O.1 * O.1ᵀ) := by rw [h2, Matrix.mul_one]
    _ = ((O⁻¹).1 * O.1) * O.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = O.1ᵀ := by rw [h1, Matrix.one_mul]

private lemma toEuclideanLin_one_orthogonalGroup (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix.orthogonalGroup (Fin d) ℝ).1.toEuclideanLin x = x := by simp

private lemma toEuclideanLin_mul_orthogonalGroup (O₁ O₂ : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (O₁ * O₂).1.toEuclideanLin x = O₁.1.toEuclideanLin (O₂.1.toEuclideanLin x) := by
  rw [Submonoid.coe_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_toEuclideanLin_transpose_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ n) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_orthogonalGroup_toEuclideanLin (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪O.1.toEuclideanLin x, O.1.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp O.2, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_orthogonalGroup_toEuclideanLin (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖O.1.toEuclideanLin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_orthogonalGroup_toEuclideanLin]
end OrthogonalHelpers
end EuclideanField

/-! ### 2. Orthogonal Connections and Index-Oriented Edges -/

/-- An orthogonal connection of rank `d` on `G` assigns `σ_{ij} ∈ O(d)` with `σ_{ji} = σ_{ij}⁻¹`. -/
structure OrthogonalConnection {V : Type*} (G : SimpleGraph V) (d : ℕ) where
  /-- Parallel-transport orthogonal matrix assigned to an adjacency `G.Adj i j`. -/
  toMatrix : ∀ ⦃i j : V⦄, G.Adj i j → Matrix.orthogonalGroup (Fin d) ℝ
  /-- Reversing the edge inverts the orthogonal transport matrix. -/
  symm_eq : ∀ ⦃i j : V⦄ (h : G.Adj i j), toMatrix h.symm = (toMatrix h)⁻¹

namespace OrthogonalConnection
section Basic
variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
@[ext] theorem ext {σ₁ σ₂ : G.OrthogonalConnection d}
    (h : ∀ ⦃i j : V⦄ (hadj : G.Adj i j), σ₁.toMatrix hadj = σ₂.toMatrix hadj) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr; funext i j hadj; exact h hadj

/-- The underlying matrix along a reversed adjacency is the transpose of the forward matrix. -/
theorem coe_toMatrix_symm (σ : G.OrthogonalConnection d) {i j : V} (h : G.Adj i j) :
    (σ.toMatrix h.symm).1 = (σ.toMatrix h).1ᵀ := by rw [σ.symm_eq h, coe_inv_orthogonalGroup]

/-- The trivial $\mathrm{O}(d)$-connection assigning `1` to every adjacency. -/
def trivial (G : SimpleGraph V) (d : ℕ) : G.OrthogonalConnection d :=
  ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ inv_one.symm⟩

@[simp, grind =] lemma trivial_toMatrix {i j : V} (h : G.Adj i j) :
    (trivial G d).toMatrix h = 1 := rfl

/-- The all-negative $\mathrm{O}(d)$-connection assigning `-1` to every adjacency. -/
def allNeg (G : SimpleGraph V) (d : ℕ) : G.OrthogonalConnection d :=
  ⟨fun _ _ _ ↦ -1, fun _ _ _ ↦ eq_inv_of_mul_eq_one_left (by rw [neg_mul_neg, one_mul])⟩

@[simp, grind =] lemma allNeg_toMatrix {i j : V} (h : G.Adj i j) :
    (allNeg G d).toMatrix h = -1 := rfl

/-- Parallel-transport action of `σ` along `h : G.Adj i j` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def act (σ : G.OrthogonalConnection d) {i j : V} (h : G.Adj i j)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (σ.toMatrix h).1.toEuclideanLin x

@[simp, grind =] lemma act_trivial {i j : V} (h : G.Adj i j) (x : EuclideanSpace ℝ (Fin d)) :
    (trivial G d).act h x = x := by simp [act]
section ActLemmas
variable (σ : G.OrthogonalConnection d) {i j : V} (h : G.Adj i j)
lemma act_def (x : EuclideanSpace ℝ (Fin d)) : σ.act h x = (σ.toMatrix h).1.toEuclideanLin x := rfl

@[simp, grind =] lemma act_zero : σ.act h 0 = 0 := map_zero _

@[simp, grind =] lemma act_add (x y : EuclideanSpace ℝ (Fin d)) :
    σ.act h (x + y) = σ.act h x + σ.act h y := map_add _ x y

@[simp, grind =] lemma act_neg (x : EuclideanSpace ℝ (Fin d)) : σ.act h (-x) = -σ.act h x :=
  map_neg _ x

@[simp, grind =] lemma act_sub (x y : EuclideanSpace ℝ (Fin d)) :
    σ.act h (x - y) = σ.act h x - σ.act h y := map_sub _ x y

@[simp, grind =] lemma act_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    σ.act h (c • x) = c • σ.act h x := map_smul _ c x

@[simp, grind =] lemma norm_act (x : EuclideanSpace ℝ (Fin d)) : ‖σ.act h x‖ = ‖x‖ :=
  norm_orthogonalGroup_toEuclideanLin (σ.toMatrix h) x

@[simp, grind =] lemma inner_act (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪σ.act h x, σ.act h y⟫_ℝ = ⟪x, y⟫_ℝ := inner_orthogonalGroup_toEuclideanLin (σ.toMatrix h) x y

@[simp, grind =] lemma act_symm_act (x : EuclideanSpace ℝ (Fin d)) :
    σ.act h.symm (σ.act h x) = x := by
  rw [act_def, act_def, σ.symm_eq h, ← toEuclideanLin_mul_orthogonalGroup, inv_mul_cancel,
    toEuclideanLin_one_orthogonalGroup]

/-- Transport along a reversed edge is the Hilbert-space adjoint of forward transport. -/
theorem inner_act_symm_left (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪σ.act h.symm x, y⟫_ℝ = ⟪x, σ.act h y⟫_ℝ := by
  rw [act_def, act_def, σ.coe_toMatrix_symm, inner_toEuclideanLin_transpose_left]
end ActLemmas
end Basic
end OrthogonalConnection

section OrientedEdge
/-- The type of index-oriented edges `(i, j)` of `G` with `i < j` and `G.Adj i j`. -/
abbrev OrientedEdge {V : Type*} [LT V] (G : SimpleGraph V) : Type _ :=
  {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2}
section LinearOrder
variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) (d : ℕ)
/-- `SimpleGraph.OrientedEdge` forms a canonical `SimpleGraph.IsGraphOrientation`. -/
theorem isGraphOrientation_orientedEdge :
    G.IsGraphOrientation (fun e : G.OrientedEdge ↦ e.1.1) (fun e ↦ e.1.2) := by
  rw [isGraphOrientation_iff]; refine ⟨fun e ↦ e.2.2, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact False.elim (lt_asymm e₁.2.1 (h1 ▸ h2 ▸ e₂.2.1))
  · rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact ⟨⟨(u, v), hlt, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), hgt, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Bijection between assignments `G.OrientedEdge → O(d)` and `G.OrthogonalConnection d`. -/
def orientedEdgeConnectionEquiv :
    (G.OrientedEdge → Matrix.orthogonalGroup (Fin d) ℝ) ≃ G.OrthogonalConnection d where
  toFun σ₀ :=
    { toMatrix := fun {i j} h ↦
        if hlt : i < j then σ₀ ⟨(i, j), hlt, h⟩
        else (σ₀ ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm⟩)⁻¹
      symm_eq := fun {i j} h ↦ by
        by_cases hlt : i < j <;>
          simp [hlt, lt_asymm, lt_of_le_of_ne (not_lt.mp _) h.ne.symm] }
  invFun σ e := σ.toMatrix e.2.2
  left_inv σ₀ := by funext e; dsimp; simp only [e.2.1, ↓reduceDIte]
  right_inv σ := OrthogonalConnection.ext fun i j h ↦ by
    dsimp; split_ifs with hlt <;> [rfl; rw [σ.symm_eq h, inv_inv]]

@[simp] lemma orientedEdgeConnectionEquiv_toMatrix_of_lt
    (σ₀ : G.OrientedEdge → Matrix.orthogonalGroup (Fin d) ℝ) {i j : V} (hij : i < j)
    (h : G.Adj i j) : (G.orientedEdgeConnectionEquiv d σ₀).toMatrix h = σ₀ ⟨(i, j), hij, h⟩ := by
  dsimp [orientedEdgeConnectionEquiv]; simp [hij]

@[simp] lemma orientedEdgeConnectionEquiv_toMatrix_of_gt
    (σ₀ : G.OrientedEdge → Matrix.orthogonalGroup (Fin d) ℝ) {i j : V} (hji : j < i)
    (h : G.Adj i j) :
    (G.orientedEdgeConnectionEquiv d σ₀).toMatrix h = (σ₀ ⟨(j, i), hji, h.symm⟩)⁻¹ := by
  dsimp [orientedEdgeConnectionEquiv]; simp [lt_asymm hji]

@[simp, grind =] lemma orientedEdgeConnectionEquiv_symm_apply
    (σ : G.OrthogonalConnection d) (e : G.OrientedEdge) :
    (G.orientedEdgeConnectionEquiv d).symm σ e = σ.toMatrix e.2.2 := rfl
end LinearOrder
end OrientedEdge

/-! ### 3. Walk Holonomy, Consistency, and Gauge Switching -/

namespace OrthogonalConnection
section WalkHolonomy
variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
/-- Right-multiplicative walk holonomy product along `p : G.Walk u v`. -/
def walkProd (σ : G.OrthogonalConnection d) :
    ∀ {u v : V}, G.Walk u v → Matrix.orthogonalGroup (Fin d) ℝ
  | _, _, .nil => 1
  | _, _, .cons h p => σ.toMatrix h * σ.walkProd p

lemma walkProd_def (σ : G.OrthogonalConnection d) {u v : V} (p : G.Walk u v) :
    σ.walkProd p = match p with | .nil => 1 | .cons h q => σ.toMatrix h * σ.walkProd q := by
  cases p <;> rfl

@[simp, grind =] lemma walkProd_nil (σ : G.OrthogonalConnection d) (u : V) :
    σ.walkProd (Walk.nil : G.Walk u u) = 1 := rfl

@[simp, grind =] lemma walkProd_cons (σ : G.OrthogonalConnection d) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    σ.walkProd (Walk.cons h p) = σ.toMatrix h * σ.walkProd p := rfl

@[simp, grind =] lemma walkProd_append (σ : G.OrthogonalConnection d) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    σ.walkProd (p.append q) = σ.walkProd p * σ.walkProd q := by
  induction p with | nil => simp | cons h p ih => simp [ih, mul_assoc]

@[simp, grind =] lemma walkProd_reverse (σ : G.OrthogonalConnection d) {u v : V} (p : G.Walk u v) :
    σ.walkProd p.reverse = (σ.walkProd p)⁻¹ := by
  induction p with | nil => simp | cons h p ih => simp [ih, σ.symm_eq h]

@[simp, grind =] lemma walkProd_trivial {u v : V} (p : G.Walk u v) :
    (trivial G d).walkProd p = 1 := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- Walk holonomy along `p.concat h` multiplies on the right by `σ.toMatrix h`. -/
theorem walkProd_concat (σ : G.OrthogonalConnection d) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) : σ.walkProd (p.concat h) = σ.walkProd p * σ.toMatrix h := by
  rw [Walk.concat_eq_append]; simp

/-- Parallel-transport action along `p : G.Walk u v` from the fiber at `v` to the fiber at `u`. -/
noncomputable def walkAct (σ : G.OrthogonalConnection d) {u v : V} (p : G.Walk u v)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (σ.walkProd p).1.toEuclideanLin x

@[simp, grind =] lemma walkAct_nil (σ : G.OrthogonalConnection d) (u : V)
    (x : EuclideanSpace ℝ (Fin d)) : σ.walkAct (Walk.nil : G.Walk u u) x = x := by
  simp [walkAct]

@[simp, grind =] lemma walkAct_trivial {u v : V} (p : G.Walk u v)
    (x : EuclideanSpace ℝ (Fin d)) : (trivial G d).walkAct p x = x := by simp [walkAct]
section WalkActLemmas
variable (σ : G.OrthogonalConnection d) {u v : V} (p : G.Walk u v)
lemma walkAct_def (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p x = (σ.walkProd p).1.toEuclideanLin x := rfl

@[simp, grind =] lemma walkAct_reverse_walkAct (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p.reverse (σ.walkAct p x) = x := by
  rw [walkAct_def, walkAct_def, walkProd_reverse, ← toEuclideanLin_mul_orthogonalGroup,
    inv_mul_cancel, toEuclideanLin_one_orthogonalGroup]

@[simp, grind =] lemma walkAct_walkAct_reverse (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p (σ.walkAct p.reverse x) = x := by
  rw [walkAct_def, walkAct_def, walkProd_reverse, ← toEuclideanLin_mul_orthogonalGroup,
    mul_inv_cancel, toEuclideanLin_one_orthogonalGroup]

@[simp, grind =] lemma norm_walkAct (x : EuclideanSpace ℝ (Fin d)) : ‖σ.walkAct p x‖ = ‖x‖ :=
  norm_orthogonalGroup_toEuclideanLin (σ.walkProd p) x

@[simp, grind =] lemma inner_walkAct (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪σ.walkAct p x, σ.walkAct p y⟫_ℝ = ⟪x, y⟫_ℝ :=
  inner_orthogonalGroup_toEuclideanLin (σ.walkProd p) x y

@[simp, grind =] lemma walkAct_zero : σ.walkAct p 0 = 0 := map_zero _

@[simp, grind =] lemma walkAct_add (x y : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p (x + y) = σ.walkAct p x + σ.walkAct p y := map_add _ x y

@[simp, grind =] lemma walkAct_neg (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p (-x) = -σ.walkAct p x := map_neg _ x

@[simp, grind =] lemma walkAct_sub (x y : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p (x - y) = σ.walkAct p x - σ.walkAct p y := map_sub _ x y

@[simp, grind =] lemma walkAct_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct p (c • x) = c • σ.walkAct p x := map_smul _ c x
end WalkActLemmas
@[simp, grind =] lemma walkAct_cons (σ : G.OrthogonalConnection d) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct (Walk.cons h p) x = σ.act h (σ.walkAct p x) := by
  rw [walkAct_def, walkProd_cons, toEuclideanLin_mul_orthogonalGroup, ← act_def, ← walkAct_def]

@[simp, grind =] lemma walkAct_append (σ : G.OrthogonalConnection d) {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct (p.append q) x = σ.walkAct p (σ.walkAct q x) := by
  rw [walkAct_def, walkProd_append, toEuclideanLin_mul_orthogonalGroup, ← walkAct_def,
    ← walkAct_def]

/-- Consistency (flatness) of `σ`: every closed walk at every vertex has holonomy `1`. -/
def IsConsistent (σ : G.OrthogonalConnection d) : Prop :=
  ∀ (u : V) (c : G.Walk u u), σ.walkProd c = 1

lemma isConsistent_def (σ : G.OrthogonalConnection d) :
    σ.IsConsistent ↔ ∀ (u : V) (c : G.Walk u u), σ.walkProd c = 1 := Iff.rfl

@[simp, grind =] lemma isConsistent_iff (σ : G.OrthogonalConnection d) :
    σ.IsConsistent ↔ ∀ (u : V) (c : G.Walk u u), σ.walkProd c = 1 := Iff.rfl

/-- The trivial connection is consistent on every simple graph. -/
theorem isConsistent_trivial : (trivial G d).IsConsistent := by simp

/-- On a preconnected graph, consistency reduces to closed walks based at a single vertex `v₀`. -/
theorem isConsistent_iff_based {σ : G.OrthogonalConnection d} (hconn : G.Preconnected) (v₀ : V) :
    σ.IsConsistent ↔ ∀ c : G.Walk v₀ v₀, σ.walkProd c = 1 := by
  rw [isConsistent_iff]; refine ⟨fun h c ↦ h v₀ c, fun h u c ↦ ?_⟩
  obtain ⟨γ⟩ := hconn v₀ u; have hc := h (γ.append (c.append γ.reverse))
  rw [walkProd_append, walkProd_append, walkProd_reverse] at hc
  calc σ.walkProd c = (σ.walkProd γ)⁻¹ * (σ.walkProd γ * (σ.walkProd c * (σ.walkProd γ)⁻¹)) *
        σ.walkProd γ := by group
    _ = 1 := by rw [hc]; group

/-- Vertex gauge switching of `σ` by `τ : V → O(d)`: `σ_{ij} ↦ (τ i)⁻¹ * σ_{ij} * τ j`. -/
def switch (σ : G.OrthogonalConnection d)
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) : G.OrthogonalConnection d where
  toMatrix {i j} h := (τ i)⁻¹ * σ.toMatrix h * τ j
  symm_eq {i j} h := by rw [σ.symm_eq h]; group

lemma switch_def (σ : G.OrthogonalConnection d) (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    σ.switch τ = { toMatrix := fun {i j} h ↦ (τ i)⁻¹ * σ.toMatrix h * τ j
                   symm_eq := fun {i j} h ↦ by rw [σ.symm_eq h]; group } := rfl

@[simp, grind =] lemma toMatrix_switch (σ : G.OrthogonalConnection d)
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) {i j : V} (h : G.Adj i j) :
    (σ.switch τ).toMatrix h = (τ i)⁻¹ * σ.toMatrix h * τ j := rfl

@[simp] lemma switch_one (σ : G.OrthogonalConnection d) : σ.switch 1 = σ := by ext i j h; simp

@[simp, grind =] lemma walkProd_switch (σ : G.OrthogonalConnection d)
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) {u v : V} (p : G.Walk u v) :
    (σ.switch τ).walkProd p = (τ u)⁻¹ * σ.walkProd p * τ v := by
  induction p with
  | nil => simp
  | cons h p ih => rw [walkProd_cons, ih, toMatrix_switch, walkProd_cons]; group

/-- Parallel transport under a gauge-switched connection conjugates by the vertex gauges. -/
theorem act_switch (σ : G.OrthogonalConnection d) (τ : V → Matrix.orthogonalGroup (Fin d) ℝ)
    {i j : V} (h : G.Adj i j) (x : EuclideanSpace ℝ (Fin d)) :
    (σ.switch τ).act h x = (τ i)⁻¹.1.toEuclideanLin (σ.act h ((τ j).1.toEuclideanLin x)) := by
  rw [act_def, toMatrix_switch, mul_assoc, toEuclideanLin_mul_orthogonalGroup,
    toEuclideanLin_mul_orthogonalGroup, ← act_def]

/-- Iterative gauge switching composes via pointwise multiplication in `V → O(d)`. -/
theorem switch_switch (σ : G.OrthogonalConnection d)
    (τ₁ τ₂ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    (σ.switch τ₁).switch τ₂ = σ.switch (τ₁ * τ₂) := by
  ext i j h; simp only [toMatrix_switch, Pi.mul_apply]; group

/-- Consistency is invariant under vertex gauge switching. -/
theorem isConsistent_switch_iff (σ : G.OrthogonalConnection d)
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) : (σ.switch τ).IsConsistent ↔ σ.IsConsistent := by
  simp only [isConsistent_iff, walkProd_switch]
  refine forall_congr' fun u ↦ forall_congr' fun c ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; group⟩
  calc σ.walkProd c = τ u * ((τ u)⁻¹ * σ.walkProd c * τ u) * (τ u)⁻¹ := by group
    _ = 1 := by rw [h]; group

/-- Switching equivalence of orthogonal connections: `ρ = σ.switch τ` for some `τ : V → O(d)`. -/
def SwitchingEquiv (ρ σ : G.OrthogonalConnection d) : Prop :=
  ∃ τ : V → Matrix.orthogonalGroup (Fin d) ℝ, ρ = σ.switch τ

lemma switchingEquiv_def (ρ σ : G.OrthogonalConnection d) :
    ρ.SwitchingEquiv σ ↔ ∃ τ : V → Matrix.orthogonalGroup (Fin d) ℝ, ρ = σ.switch τ := Iff.rfl

@[simp, grind =] lemma switchingEquiv_iff (ρ σ : G.OrthogonalConnection d) :
    ρ.SwitchingEquiv σ ↔ ∃ τ : V → Matrix.orthogonalGroup (Fin d) ℝ, ρ = σ.switch τ := Iff.rfl

/-- Reflexivity of `SwitchingEquiv`. -/
theorem SwitchingEquiv.refl (σ : G.OrthogonalConnection d) : σ.SwitchingEquiv σ :=
  ⟨1, σ.switch_one.symm⟩

/-- Symmetry of `SwitchingEquiv`. -/
theorem SwitchingEquiv.symm {ρ σ : G.OrthogonalConnection d} (h : ρ.SwitchingEquiv σ) :
    σ.SwitchingEquiv ρ := by
  obtain ⟨τ, rfl⟩ := h; exact ⟨τ⁻¹, by rw [switch_switch, mul_inv_cancel, switch_one]⟩

/-- Transitivity of `SwitchingEquiv`. -/
theorem SwitchingEquiv.trans {ρ σ η : G.OrthogonalConnection d}
    (h₁ : ρ.SwitchingEquiv σ) (h₂ : σ.SwitchingEquiv η) : ρ.SwitchingEquiv η := by
  obtain ⟨τ₁, rfl⟩ := h₁; obtain ⟨τ₂, rfl⟩ := h₂; exact ⟨τ₂ * τ₁, switch_switch η τ₂ τ₁⟩

/-- `SwitchingEquiv` is an equivalence relation on `G.OrthogonalConnection d`. -/
theorem equivalence_switchingEquiv : Equivalence (@SwitchingEquiv V G d) :=
  ⟨SwitchingEquiv.refl, SwitchingEquiv.symm, SwitchingEquiv.trans⟩

/-- Switching-equivalent connections are simultaneously consistent or inconsistent. -/
theorem SwitchingEquiv.isConsistent_iff {ρ σ : G.OrthogonalConnection d}
    (h : ρ.SwitchingEquiv σ) : ρ.IsConsistent ↔ σ.IsConsistent := by
  obtain ⟨τ, rfl⟩ := h; exact σ.isConsistent_switch_iff τ
end WalkHolonomy
end OrthogonalConnection

/-! ### 4. Connection Incidence Matrix, Connection Laplacian, and Hilbert-Space Operators -/

section IncidenceAndWeights
variable {V : Type*} {d : ℕ} [LinearOrder V]
/-- Block connection incidence matrix $B_\sigma$ with $I_d$ at `e.1.1` and $-\sigma_e^\top$ at
`e.1.2`. -/
def connIncMatrix (G : SimpleGraph V) (σ : G.OrthogonalConnection d) :
    Matrix (V × Fin d) (G.OrientedEdge × Fin d) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1.1.1 then (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
    else if p.1 = q.1.1.2 then -((σ.toMatrix q.1.2.2).1ᵀ p.2 q.2) else 0

lemma connIncMatrix_def (G : SimpleGraph V) (σ : G.OrthogonalConnection d) :
    G.connIncMatrix σ = Matrix.of fun p q ↦
      if p.1 = q.1.1.1 then (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
      else if p.1 = q.1.1.2 then -((σ.toMatrix q.1.2.2).1ᵀ p.2 q.2) else 0 := rfl

@[simp, grind =] lemma connIncMatrix_apply (G : SimpleGraph V) (σ : G.OrthogonalConnection d)
    (i : V) (r : Fin d) (e : G.OrientedEdge) (s : Fin d) : G.connIncMatrix σ (i, r) (e, s) =
      if i = e.1.1 then (1 : Matrix (Fin d) (Fin d) ℝ) r s
      else if i = e.1.2 then -((σ.toMatrix e.2.2).1ᵀ r s) else 0 := rfl

/-- Diagonal edge-weight matrix $W_G$ repeating `w e.1.1 e.1.2` across all `d` fiber coordinates. -/
def connWeightDiag (G : SimpleGraph V) (w : V → V → ℝ) :
    Matrix (G.OrientedEdge × Fin d) (G.OrientedEdge × Fin d) ℝ :=
  Matrix.diagonal fun p : G.OrientedEdge × Fin d ↦ w p.1.1.1 p.1.1.2

lemma connWeightDiag_def (G : SimpleGraph V) (w : V → V → ℝ) :
    (G.connWeightDiag w : Matrix (G.OrientedEdge × Fin d) (G.OrientedEdge × Fin d) ℝ) =
      Matrix.diagonal fun p : G.OrientedEdge × Fin d ↦ w p.1.1.1 p.1.1.2 := rfl

@[simp, grind =] lemma connWeightDiag_apply_same (G : SimpleGraph V) (w : V → V → ℝ)
    (e : G.OrientedEdge) (r : Fin d) :
    G.connWeightDiag w (e, r) (e, r) = w e.1.1 e.1.2 := by simp [connWeightDiag_def]
end IncidenceAndWeights

section ConnLapMatrix
variable {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V]
/-- Weighted connection Laplacian matrix $L_\sigma$ on `V × Fin d`. -/
noncomputable def connLapMatrix (G : SimpleGraph V) (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) : Matrix (V × Fin d) (V × Fin d) ℝ := by
  classical exact Matrix.of fun p q ↦
    if p.1 = q.1 then if p.2 = q.2 then ∑ k : V, if G.Adj p.1 k then w p.1 k else 0 else 0
    else if h : G.Adj p.1 q.1 then -w p.1 q.1 * (σ.toMatrix h).1 p.2 q.2 else 0

/-- Explicit formula for `SimpleGraph.connLapMatrix` given decidable adjacency. -/
theorem connLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) : G.connLapMatrix w σ = Matrix.of fun p q ↦
      if p.1 = q.1 then if p.2 = q.2 then ∑ k : V, if G.Adj p.1 k then w p.1 k else 0 else 0
      else if h : G.Adj p.1 q.1 then -w p.1 q.1 * (σ.toMatrix h).1 p.2 q.2 else 0 := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp only [connLapMatrix, of_apply]

@[simp, grind =] theorem connLapMatrix_apply_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (σ : G.OrthogonalConnection d) (i : V) (r s : Fin d) :
    G.connLapMatrix w σ (i, r) (i, s) =
      if r = s then ∑ k : V, if G.Adj i k then w i k else 0 else 0 := by
  rw [connLapMatrix_def]; simp

/-- Off-diagonal vertex-block entry of `SimpleGraph.connLapMatrix` with decidable adjacency. -/
theorem connLapMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) {i j : V} (hij : i ≠ j) (r s : Fin d) :
    G.connLapMatrix w σ (i, r) (j, s) =
      if h : G.Adj i j then -w i j * (σ.toMatrix h).1 r s else 0 := by
  rw [connLapMatrix_def]; simp [hij]

/-- Entry of `SimpleGraph.connLapMatrix` on an adjacent vertex pair `G.Adj i j`. -/
theorem connLapMatrix_apply_of_adj (G : SimpleGraph V) (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) {i j : V} (h : G.Adj i j) (r s : Fin d) :
    G.connLapMatrix w σ (i, r) (j, s) = -w i j * (σ.toMatrix h).1 r s := by
  classical simp [connLapMatrix_apply_of_ne G w σ h.ne, h]

/-- Entry of `SimpleGraph.connLapMatrix` on a distinct non-adjacent vertex pair. -/
theorem connLapMatrix_apply_of_not_adj (G : SimpleGraph V) (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) {i j : V} (hij : i ≠ j) (h : ¬ G.Adj i j) (r s : Fin d) :
    G.connLapMatrix w σ (i, r) (j, s) = 0 := by
  classical simp [connLapMatrix_apply_of_ne G w σ hij, h]

/-- For symmetric edge weights `w`, `SimpleGraph.connLapMatrix` is a symmetric matrix. -/
theorem isSymm_connLapMatrix (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    (G.connLapMatrix w σ).IsSymm := by
  classical
  ext ⟨i, r⟩ ⟨j, s⟩; rw [transpose_apply]
  by_cases hij : i = j
  · subst hij; simp [connLapMatrix_apply_same, eq_comm]
  · by_cases hadj : G.Adj i j
    · rw [connLapMatrix_apply_of_adj G w σ hadj.symm, connLapMatrix_apply_of_adj G w σ hadj,
        σ.coe_toMatrix_symm, transpose_apply, hw j i]
    · rw [connLapMatrix_apply_of_not_adj G w σ (Ne.symm hij) (fun h ↦ hadj h.symm),
        connLapMatrix_apply_of_not_adj G w σ hij hadj]

/-- For symmetric edge weights `w`, `SimpleGraph.connLapMatrix` is Hermitian. -/
theorem isHermitian_connLapMatrix (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    (G.connLapMatrix w σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_connLapMatrix hw σ

/-- At `trivial`, `connLapMatrix` reduces to Kronecker-inflated `SimpleGraph.weightedLapMatrix`. -/
theorem connLapMatrix_trivial_apply (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (i j : V) (r s : Fin d) :
    G.connLapMatrix w (OrthogonalConnection.trivial G d) (i, r) (j, s) =
      if r = s then G.weightedLapMatrix w i j else 0 := by
  classical
  by_cases hij : i = j
  · subst hij; rw [connLapMatrix_apply_same, weightedLapMatrix_apply_same]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [G.adj_comm, hw i k]
    · simp [hrs]
  · by_cases hadj : G.Adj i j
    · rw [connLapMatrix_apply_of_adj G w _ hadj, weightedLapMatrix_apply_of_adj G w hadj]
      simp [Matrix.one_apply]
    · rw [connLapMatrix_apply_of_not_adj G w _ hij hadj,
        weightedLapMatrix_apply_of_not_adj G w hij hadj]; simp
end ConnLapMatrix

section Factorization
private lemma connIncMatrix_mul_eq_zero_of_ne {V : Type*} {d : ℕ} [LinearOrder V]
    (G : SimpleGraph V) (σ : G.OrthogonalConnection d) {i j : V} (hij : i ≠ j) (r s t : Fin d)
    (e : G.OrientedEdge) (h1 : ¬ (i = e.1.1 ∧ j = e.1.2)) (h2 : ¬ (i = e.1.2 ∧ j = e.1.1)) :
    G.connIncMatrix σ (i, r) (e, t) * G.connIncMatrix σ (j, s) (e, t) = 0 := by
  simp only [connIncMatrix_apply]
  by_cases hi1 : i = e.1.1
  · simp [hi1, show j ≠ e.1.2 from fun hj2 ↦ h1 ⟨hi1, hj2⟩, hi1 ▸ hij.symm]
  · by_cases hi2 : i = e.1.2
    · simp [hi2, show j ≠ e.1.1 from fun hj1 ↦ h2 ⟨hi2, hj1⟩, hi2 ▸ hij.symm]
    · simp [hi1, hi2]

/-- Exact incidence factorization $B_\sigma W_G B_\sigma^\top = L_\sigma$ for symmetric weights. -/
theorem connIncMatrix_mul_connWeightDiag_mul_transpose {V : Type*} {d : ℕ}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d) :
    G.connIncMatrix σ * G.connWeightDiag w * (G.connIncMatrix σ)ᵀ = G.connLapMatrix w σ := by
  ext ⟨i, r⟩ ⟨j, s⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner (e : G.OrientedEdge) (t : Fin d) :
      (G.connIncMatrix σ * G.connWeightDiag (d := d) w) (i, r) (e, t) *
          (G.connIncMatrix σ)ᵀ (e, t) (j, s) =
        w e.1.1 e.1.2 * (G.connIncMatrix σ (i, r) (e, t) * G.connIncMatrix σ (j, s) (e, t)) := by
    rw [connWeightDiag_def, Matrix.mul_diagonal, transpose_apply]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij; rw [connLapMatrix_apply_same]
    have hedge (e : G.OrientedEdge) : w e.1.1 e.1.2 * (∑ t : Fin d,
          G.connIncMatrix σ (i, r) (e, t) * G.connIncMatrix σ (i, s) (e, t)) =
        if i = e.1.1 ∨ i = e.1.2 then
          (if r = s then (if i = e.1.1 then w i e.1.2 else w i e.1.1) else 0) else 0 := by
      by_cases h1 : i = e.1.1
      · subst h1; simp only [true_or, ↓reduceIte, connIncMatrix_apply, Matrix.one_apply]
        by_cases hrs : r = s <;> simp [hrs]
      · by_cases h2 : i = e.1.2
        · subst h2; simp only [h1, false_or, ↓reduceIte, connIncMatrix_apply]
          have horth : ∑ t : Fin d, (-((σ.toMatrix e.2.2).1ᵀ r t)) * (-((σ.toMatrix e.2.2).1ᵀ s t))
              = ((σ.toMatrix e.2.2).1ᵀ * (σ.toMatrix e.2.2).1) r s := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun t _ ↦ by
              rw [transpose_apply (σ.toMatrix e.2.2).1 s t]; ring
          rw [horth, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (σ.toMatrix e.2.2).2,
            Matrix.one_apply, hw e.1.1 e.1.2]
          by_cases hrs : r = s <;> simp [hrs]
        · simp [h1, h2, connIncMatrix_apply]
    simp_rw [hedge]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]; symm; rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun k hk ↦
          have hadj : G.Adj i k := (Finset.mem_filter.mp hk).2
          if hik : i < k then ⟨(i, k), hik, hadj⟩
          else ⟨(k, i), lt_of_le_of_ne (not_lt.mp hik) hadj.ne.symm, hadj.symm⟩) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; split_ifs <;> simp
      · intro k₁ hk₁ k₂ hk₂ heq
        have hadj₁ : G.Adj i k₁ := (Finset.mem_filter.mp hk₁).2
        have hadj₂ : G.Adj i k₂ := (Finset.mem_filter.mp hk₂).2
        by_cases h1 : i < k₁ <;> by_cases h2 : i < k₂ <;>
          simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at heq
        · exact heq.2
        · exact False.elim (hadj₁.ne heq.2.symm)
        · exact False.elim (hadj₂.ne heq.2)
        · exact heq.1
      · intro e he; rcases (Finset.mem_filter.mp he).2 with h1 | h2
        · subst h1; exact ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩, by simp [e.2.1]⟩
        · subst h2
          exact ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2.symm⟩,
            by simp [lt_asymm e.2.1]⟩
      · intro k hk; have hadj : G.Adj i k := (Finset.mem_filter.mp hk).2
        by_cases hik : i < k <;> simp [hik, hadj.ne]
    · simp [hrs]
  · rw [connLapMatrix_apply_of_ne G w σ hij]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceDIte]; rcases lt_or_gt_of_ne hij with hlt | hgt
      · let e₀ : G.OrientedEdge := ⟨(i, j), hlt, hadj⟩
        rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
            simp_rw [connIncMatrix_mul_eq_zero_of_ne G σ hij r s _ e
              (fun ⟨h1, h2⟩ ↦ hne (Subtype.ext (Prod.ext h1.symm h2.symm)))
              (fun ⟨h1, h2⟩ ↦ lt_asymm hlt (h2 ▸ h1 ▸ e.2.1))]; simp)
          (fun hm ↦ False.elim (hm (Finset.mem_univ e₀)))]
        simp only [e₀, connIncMatrix_apply, Ne.symm hij, ↓reduceIte, Matrix.one_apply,
          transpose_apply]
        rw [Finset.sum_eq_single r (fun t _ htr ↦ by simp [Ne.symm htr])
          (fun hm ↦ False.elim (hm (Finset.mem_univ r)))]; simp
      · let e₀ : G.OrientedEdge := ⟨(j, i), hgt, hadj.symm⟩
        rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
            simp_rw [connIncMatrix_mul_eq_zero_of_ne G σ hij r s _ e
              (fun ⟨h1, h2⟩ ↦ lt_asymm hgt (h1 ▸ h2 ▸ e.2.1))
              (fun ⟨h1, h2⟩ ↦ hne (Subtype.ext (Prod.ext h2.symm h1.symm)))]; simp)
          (fun hm ↦ False.elim (hm (Finset.mem_univ e₀)))]
        simp only [e₀, connIncMatrix_apply, hij, ↓reduceIte, Matrix.one_apply]
        rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts])
          (fun hm ↦ False.elim (hm (Finset.mem_univ s))), hw j i]; simp [σ.coe_toMatrix_symm hadj]
    · simp only [hadj, ↓reduceDIte]; refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp_rw [connIncMatrix_mul_eq_zero_of_ne G σ hij r s _ e
        (fun ⟨h1, h2⟩ ↦ hadj (h1 ▸ h2 ▸ e.2.2))
        (fun ⟨h1, h2⟩ ↦ hadj (h2 ▸ h1 ▸ e.2.2.symm))]; simp
end Factorization

section GaugeBlockMatrix
variable {V : Type*} {d : ℕ} [DecidableEq V]

/-- Block-diagonal gauge matrix $\mathrm{diag}(\tau_v)_{v \in V}$ for `τ : V → O(d)`. -/
def gaugeBlockMatrix (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (τ p.1).1 p.2 q.2 else 0

lemma gaugeBlockMatrix_def (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    gaugeBlockMatrix τ = Matrix.of fun p q ↦ if p.1 = q.1 then (τ p.1).1 p.2 q.2 else 0 := rfl

@[simp, grind =] lemma gaugeBlockMatrix_apply (τ : V → Matrix.orthogonalGroup (Fin d) ℝ)
    (i j : V) (r s : Fin d) : gaugeBlockMatrix τ (i, r) (j, s) = if i = j then (τ i).1 r s else 0 :=
  rfl

/-- For finite `V`, `SimpleGraph.gaugeBlockMatrix τ` lies in `Matrix.orthogonalGroup`. -/
theorem gaugeBlockMatrix_mem_orthogonalGroup [Fintype V]
    (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    gaugeBlockMatrix τ ∈ Matrix.orthogonalGroup (V × Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (V × Fin d) ℝ]; ext ⟨i, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · have horth : ∑ t : Fin d, (τ i).1 r t * (τ i).1 s t = ((τ i).1 * (τ i).1ᵀ) r s := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun t _ ↦ by rw [transpose_apply]
      simp only [gaugeBlockMatrix_apply, ↓reduceIte, transpose_apply, horth,
        (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (τ i).2, Matrix.one_apply,
        Prod.mk.injEq, true_and]
    · intro k _ hki
      exact Finset.sum_eq_zero fun t _ ↦ by simp [gaugeBlockMatrix_apply, Ne.symm hki]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  · simp only [Prod.mk.injEq, hij, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [gaugeBlockMatrix_apply, Ne.symm hij]
    · simp [gaugeBlockMatrix_apply, hik]

/-- Gauge switching conjugates `connLapMatrix`: $L_{\sigma.\mathrm{switch}(\tau)} = D_\tau^\top
L_\sigma D_\tau$. -/
theorem connLapMatrix_switch [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) (τ : V → Matrix.orthogonalGroup (Fin d) ℝ) :
    G.connLapMatrix w (σ.switch τ) =
      (gaugeBlockMatrix τ)ᵀ * G.connLapMatrix w σ * gaugeBlockMatrix τ := by
  classical
  ext ⟨i, r⟩ ⟨j, s⟩
  have hmul : ((gaugeBlockMatrix τ)ᵀ * G.connLapMatrix w σ * gaugeBlockMatrix τ) (i, r) (j, s) =
      ∑ u : Fin d, ∑ v : Fin d,
        (τ i).1ᵀ r u * G.connLapMatrix w σ (i, u) (j, v) * (τ j).1 v s := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j
      (fun k _ hkj ↦ Finset.sum_eq_zero fun v _ ↦ by simp [gaugeBlockMatrix_apply, hkj])
      (fun hm ↦ False.elim (hm (Finset.mem_univ j))), ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [gaugeBlockMatrix_apply, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [transpose_apply, gaugeBlockMatrix_apply, hki])
      (fun hm ↦ False.elim (hm (Finset.mem_univ i))), Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [transpose_apply, gaugeBlockMatrix_apply]
  rw [hmul]
  by_cases hij : i = j
  · subst hij; simp only [connLapMatrix_apply_same]
    set deg : ℝ := ∑ k : V, if G.Adj i k then w i k else 0
    have hdiag : ∑ u : Fin d, ∑ v : Fin d,
          (τ i).1ᵀ r u * (if u = v then deg else 0) * (τ i).1 v s =
        deg * ((τ i).1ᵀ * (τ i).1) r s := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [Ne.symm hvu])
        (fun hm ↦ False.elim (hm (Finset.mem_univ u)))]; simp; ring
    rw [hdiag, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (τ i).2, Matrix.one_apply]
    by_cases hrs : r = s <;> simp [hrs]
  · by_cases hadj : G.Adj i j
    · simp only [connLapMatrix_apply_of_adj G w _ hadj, OrthogonalConnection.toMatrix_switch,
        Submonoid.coe_mul, coe_inv_orthogonalGroup, Matrix.mul_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring).symm
    · simp [connLapMatrix_apply_of_not_adj G w _ hij hadj]
end GaugeBlockMatrix

/-! #### Bundled Hilbert-Space Linear Operators -/

section ConnGrad
variable {V : Type*} {d : ℕ} [LinearOrder V]
/-- Bundled connection gradient $\nabla_\sigma = B_\sigma^\top$ mapping vertex fields to edge
fields via $(\nabla_\sigma f)(e) = f(e_1) - \sigma_{e_1 e_2} f(e_2)$. -/
noncomputable def connGradLinearMap (G : SimpleGraph V) (σ : G.OrthogonalConnection d) :
    EuclideanField V d →ₗ[ℝ] EuclideanField G.OrientedEdge d where
  toFun f := WithLp.toLp 2 fun e : G.OrientedEdge ↦ f e.1.1 - σ.act e.2.2 (f e.1.2)
  map_add' f₁ f₂ := by
    ext e r; simp only [PiLp.add_apply, PiLp.sub_apply, OrthogonalConnection.act_add]; ring
  map_smul' c f := by
    ext e r
    simp only [RingHom.id_apply, PiLp.smul_apply, PiLp.sub_apply, OrthogonalConnection.act_smul,
      smul_eq_mul]; ring

lemma connGradLinearMap_def (G : SimpleGraph V) (σ : G.OrthogonalConnection d)
    (f : EuclideanField V d) : G.connGradLinearMap σ f =
      WithLp.toLp 2 fun e : G.OrientedEdge ↦ f e.1.1 - σ.act e.2.2 (f e.1.2) := rfl

@[simp, grind =] lemma connGradLinearMap_apply (G : SimpleGraph V) (σ : G.OrthogonalConnection d)
    (f : EuclideanField V d) (e : G.OrientedEdge) :
    G.connGradLinearMap σ f e = f e.1.1 - σ.act e.2.2 (f e.1.2) := rfl

/-- Kernel characterization: $f \in \ker(\nabla_\sigma)$ iff $f_i = \sigma_{ij} f_j$ on edges. -/
theorem mem_ker_connGradLinearMap_iff (G : SimpleGraph V) (σ : G.OrthogonalConnection d)
    (f : EuclideanField V d) : f ∈ LinearMap.ker (G.connGradLinearMap σ) ↔
      ∀ ⦃i j : V⦄ (h : G.Adj i j), f i = σ.act h (f j) := by
  rw [LinearMap.mem_ker]; refine ⟨fun hf i j h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_gt_of_ne h.ne with hij | hji
    · simpa [connGradLinearMap_apply, sub_eq_zero] using
        congrArg (fun g : EuclideanField G.OrientedEdge d ↦ g ⟨(i, j), hij, h⟩) hf
    · have hfj : f j = σ.act h.symm (f i) := by
        simpa [connGradLinearMap_apply, sub_eq_zero] using
          congrArg (fun g : EuclideanField G.OrientedEdge d ↦ g ⟨(j, i), hji, h.symm⟩) hf
      rw [hfj, σ.act_symm_act]
  · ext e r; simp [connGradLinearMap_apply, h e.2.2]
end ConnGrad

section ConnLapLinearMap
variable {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V]
/-- Bundled connection Laplacian operator on `EuclideanField V d`. -/
noncomputable def connLapLinearMap (G : SimpleGraph V) (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) : EuclideanField V d →ₗ[ℝ] EuclideanField V d :=
  (euclideanFieldEquivFlat d).symm.toLinearMap ∘ₗ
    (G.connLapMatrix w σ).toEuclideanLin ∘ₗ (euclideanFieldEquivFlat d).toLinearMap

lemma connLapLinearMap_def (G : SimpleGraph V) (w : V → V → ℝ) (σ : G.OrthogonalConnection d) :
    G.connLapLinearMap w σ = (euclideanFieldEquivFlat d).symm.toLinearMap ∘ₗ
      (G.connLapMatrix w σ).toEuclideanLin ∘ₗ (euclideanFieldEquivFlat d).toLinearMap := rfl

/-- Flat-coordinate bridge for `SimpleGraph.connLapLinearMap`. -/
@[simp, grind =] theorem euclideanFieldEquivFlat_connLapLinearMap (G : SimpleGraph V)
    (w : V → V → ℝ) (σ : G.OrthogonalConnection d) (f : EuclideanField V d) :
    euclideanFieldEquivFlat d (G.connLapLinearMap w σ f) =
      (G.connLapMatrix w σ).toEuclideanLin (euclideanFieldEquivFlat d f) := by
  simp [connLapLinearMap_def]

/-- Vertex evaluation $(L_\sigma f)(i) = \sum_{j : i \sim j} w_{ij}(f_i - \sigma_{ij} f_j)$. -/
theorem connLapLinearMap_apply (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (σ : G.OrthogonalConnection d) (f : EuclideanField V d) (i : V) :
    G.connLapLinearMap w σ f i =
      ∑ j : V, if h : G.Adj i j then w i j • (f i - σ.act h (f j)) else 0 := by
  ext r; have hlhs : (G.connLapLinearMap w σ f i) r =
      ∑ j : V, ∑ s : Fin d, G.connLapMatrix w σ (i, r) (j, s) * f j s := by
    rw [← euclideanFieldEquivFlat_apply d _ (i, r), euclideanFieldEquivFlat_connLapLinearMap]
    change ((G.connLapMatrix w σ) *ᵥ (euclideanFieldEquivFlat d f).ofLp) (i, r) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; rfl
  rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ s : Fin d, G.connLapMatrix w σ (i, r) (i, s) * f i s =
      (∑ k : V, if G.Adj i k then w i k * f i r else 0) := by
    simp only [connLapMatrix_apply_same]
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [Ne.symm hsr])
      (fun hm ↦ False.elim (hm (Finset.mem_univ r)))]; simp [Finset.sum_mul, ite_mul]
  have hoff : ∑ j ∈ Finset.univ.erase i, ∑ s : Fin d, G.connLapMatrix w σ (i, r) (j, s) * f j s =
      ∑ j : V, if h : G.Adj i j then -(w i j * (σ.act h (f j)) r) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if h : G.Adj i j then -(w i j * (σ.act h (f j)) r) else 0) (Finset.mem_univ i)]
    simp only [G.loopless.irrefl i, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceDIte, connLapMatrix_apply_of_adj G w σ hadj,
        OrthogonalConnection.act_def]
      change ∑ s : Fin d, -w i j * (σ.toMatrix hadj).1 r s * f j s =
        -(w i j * (((σ.toMatrix hadj).1 *ᵥ (f j).ofLp) r))
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    · simp [hadj, connLapMatrix_apply_of_not_adj G w σ hij hadj]
  rw [hdiag, hoff, ← Finset.sum_add_distrib,
    show (∑ j : V, if h : G.Adj i j then w i j • (f i - σ.act h (f j)) else 0) r =
      ∑ j : V, (if h : G.Adj i j then w i j • (f i - σ.act h (f j)) else 0) r from
      map_sum (EuclideanSpace.projₗ r) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte, ↓reduceDIte, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · simp [hadj]
end ConnLapLinearMap
section DivAndHodge
variable {V : Type*} {d : ℕ} [Fintype V] [LinearOrder V]
/-- Bundled connection divergence $\mathrm{div}_\sigma = B_\sigma$ from edge to vertex fields. -/
noncomputable def connDivLinearMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) :
    EuclideanField G.OrientedEdge d →ₗ[ℝ] EuclideanField V d where
  toFun J := WithLp.toLp 2 fun i : V ↦ ∑ e : G.OrientedEdge,
    ((if i = e.1.1 then J e else 0) - (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0))
  map_add' J₁ J₂ := by
    ext i; simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x _) (Finset.sum_congr rfl fun e _ ↦ by
      simp only [OrthogonalConnection.act_add]; split_ifs <;> abel)
  map_smul' c J := by
    ext i r; simp only [RingHom.id_apply, PiLp.smul_apply]
    have hsum : (∑ e : G.OrientedEdge, ((if i = e.1.1 then c • J e else 0) -
          (if i = e.1.2 then σ.act e.2.2.symm (c • J e) else 0))) = c • ∑ e : G.OrientedEdge,
          ((if i = e.1.1 then J e else 0) - (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0)) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [OrthogonalConnection.act_smul, smul_sub]; split_ifs <;> simp
    rw [hsum, PiLp.smul_apply]

lemma connDivLinearMap_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) (J : EuclideanField G.OrientedEdge d) :
    G.connDivLinearMap σ J = WithLp.toLp 2 fun i : V ↦ ∑ e : G.OrientedEdge,
      ((if i = e.1.1 then J e else 0) - (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0)) := rfl

@[simp, grind =] lemma connDivLinearMap_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) (J : EuclideanField G.OrientedEdge d) (i : V) :
    G.connDivLinearMap σ J i = ∑ e : G.OrientedEdge,
      ((if i = e.1.1 then J e else 0) - (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0)) := rfl

/-- Flat-coordinate bridge intertwining `connGradLinearMap` with `(connIncMatrix σ)ᵀ`. -/
theorem euclideanFieldEquivFlat_connGradLinearMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) (f : EuclideanField V d) :
    euclideanFieldEquivFlat d (G.connGradLinearMap σ f) =
      (G.connIncMatrix σ)ᵀ.toEuclideanLin (euclideanFieldEquivFlat d f) := by
  ext ⟨e, s⟩; rw [euclideanFieldEquivFlat_apply, connGradLinearMap_apply, PiLp.sub_apply]
  change f e.1.1 s - (σ.act e.2.2 (f e.1.2)) s =
    ((G.connIncMatrix σ)ᵀ *ᵥ (euclideanFieldEquivFlat d f).ofLp) (e, s)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm (i : V) (r : Fin d) :
      (G.connIncMatrix σ)ᵀ (e, s) (i, r) * (euclideanFieldEquivFlat d f).ofLp (i, r) =
        (if i = e.1.1 then (if r = s then f i r else 0) else 0) -
          (if i = e.1.2 then (σ.toMatrix e.2.2).1 s r * f i r else 0) := by
    rw [transpose_apply, connIncMatrix_apply]
    by_cases h1 : i = e.1.1
    · subst h1; simp [e.2.1.ne, Matrix.one_apply, eq_comm, euclideanFieldEquivFlat_apply]
    · by_cases h2 : i = e.1.2
      · subst h2; simp [e.2.1.ne.symm, transpose_apply, euclideanFieldEquivFlat_apply]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_eq_single e.1.1 (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp
  · rw [Finset.sum_eq_single e.1.2 (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    simp only [↓reduceIte, OrthogonalConnection.act_def]; rfl

/-- Flat-coordinate bridge intertwining `connDivLinearMap` with `connIncMatrix σ`. -/
theorem euclideanFieldEquivFlat_connDivLinearMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) (J : EuclideanField G.OrientedEdge d) :
    euclideanFieldEquivFlat d (G.connDivLinearMap σ J) =
      (G.connIncMatrix σ).toEuclideanLin (euclideanFieldEquivFlat d J) := by
  ext ⟨i, r⟩; rw [euclideanFieldEquivFlat_apply, connDivLinearMap_apply]
  have hlhs : (∑ e : G.OrientedEdge, ((if i = e.1.1 then J e else 0) -
        (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0))) r =
      ∑ e : G.OrientedEdge, ((if i = e.1.1 then J e r else 0) -
        (if i = e.1.2 then (σ.act e.2.2.symm (J e)) r else 0)) := by
    refine (map_sum (EuclideanSpace.projₗ r) _ _).trans (Finset.sum_congr rfl fun e _ ↦ ?_)
    change ((if i = e.1.1 then J e else 0) -
      (if i = e.1.2 then σ.act e.2.2.symm (J e) else 0)) r = _
    rw [PiLp.sub_apply]; congr 1 <;> split_ifs <;> rfl
  rw [hlhs]; change _ = ((G.connIncMatrix σ) *ᵥ (euclideanFieldEquivFlat d J).ofLp) (i, r)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hterm (s : Fin d) :
      G.connIncMatrix σ (i, r) (e, s) * (euclideanFieldEquivFlat d J).ofLp (e, s) =
        (if i = e.1.1 then (if r = s then J e s else 0) else 0) -
          (if i = e.1.2 then (σ.toMatrix e.2.2.symm).1 r s * J e s else 0) := by
    rw [connIncMatrix_apply, ← σ.coe_toMatrix_symm]
    by_cases h1 : i = e.1.1
    · subst h1; simp [e.2.1.ne, Matrix.one_apply, euclideanFieldEquivFlat_apply]
    · by_cases h2 : i = e.1.2
      · subst h2; simp [e.2.1.ne.symm, euclideanFieldEquivFlat_apply]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
  · by_cases h1 : i = e.1.1 <;> simp [h1]
  · by_cases h2 : i = e.1.2
    · simp only [h2, ↓reduceIte, OrthogonalConnection.act_def]; rfl
    · simp [h2]

/-- Adjointness $\langle \mathrm{div}_\sigma J, f \rangle = \langle J, \nabla_\sigma f \rangle$. -/
theorem inner_connDivLinearMap_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) (J : EuclideanField G.OrientedEdge d)
    (f : EuclideanField V d) : ⟪G.connDivLinearMap σ J, f⟫_ℝ = ⟪J, G.connGradLinearMap σ f⟫_ℝ := by
  rw [← (euclideanFieldEquivFlat d).inner_map_map (G.connDivLinearMap σ J) f,
    ← (euclideanFieldEquivFlat d).inner_map_map J (G.connGradLinearMap σ f),
    G.euclideanFieldEquivFlat_connDivLinearMap, G.euclideanFieldEquivFlat_connGradLinearMap,
    real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]

/-- `SimpleGraph.connGradLinearMap` is the Hilbert-space adjoint of `connDivLinearMap`. -/
theorem adjoint_connDivLinearMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.OrthogonalConnection d) :
    LinearMap.adjoint (G.connDivLinearMap σ) = G.connGradLinearMap σ := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro f J
  rw [real_inner_comm, ← G.inner_connDivLinearMap_left, real_inner_comm]

/-- Dirichlet form $\langle f, L_\sigma f \rangle = \sum_e w_e \|(\nabla_\sigma f)_e\|^2$. -/
theorem inner_connLapLinearMap_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (σ : G.OrthogonalConnection d)
    (f : EuclideanField V d) : ⟪f, G.connLapLinearMap w σ f⟫_ℝ =
      ∑ e : G.OrientedEdge, w e.1.1 e.1.2 * ‖G.connGradLinearMap σ f e‖ ^ 2 := by
  rw [← (euclideanFieldEquivFlat d).inner_map_map f (G.connLapLinearMap w σ f),
    G.euclideanFieldEquivFlat_connLapLinearMap,
    ← G.connIncMatrix_mul_connWeightDiag_mul_transpose hw σ,
    Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
    ← G.euclideanFieldEquivFlat_connGradLinearMap, ← inner_toEuclideanLin_transpose_left,
    ← G.euclideanFieldEquivFlat_connGradLinearMap]
  set g := G.connGradLinearMap σ f
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    connWeightDiag_def, dotProduct, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [star_trivial, euclideanFieldEquivFlat_apply]; ring

/-- For symmetric positive edge weights, $\ker(L_\sigma) = \ker(\nabla_\sigma)$. -/
theorem ker_connLapLinearMap_eq_ker_connGradLinearMap (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) (hwpos : ∀ i j, G.Adj i j → 0 < w i j)
    (σ : G.OrthogonalConnection d) :
    LinearMap.ker (G.connLapLinearMap w σ) = LinearMap.ker (G.connGradLinearMap σ) := by
  classical
  ext f; simp only [LinearMap.mem_ker]; refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hdir : ∑ e : G.OrientedEdge, w e.1.1 e.1.2 * ‖G.connGradLinearMap σ f e‖ ^ 2 = 0 := by
      rw [← G.inner_connLapLinearMap_right hw σ f, hf, inner_zero_right]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (hwpos e.1.1 e.1.2 e.2.2).le (sq_nonneg _)).mp hdir
    ext e r; have hnorm : ‖G.connGradLinearMap σ f e‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hzero e (Finset.mem_univ e))).resolve_left (hwpos e.1.1 e.1.2 e.2.2).ne'
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)]
  · have hpar := (G.mem_ker_connGradLinearMap_iff σ f).mp hf
    ext i r; have hi : G.connLapLinearMap w σ f i = 0 := by
      rw [G.connLapLinearMap_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h <;> [simp [hpar h]; rfl]
    simp [hi]

/-- Hodge-type decomposition $\mathrm{range}(\mathrm{div}_\sigma) = (\ker \nabla_\sigma)^\perp$. -/
theorem range_connDivLinearMap_eq_ker_connGradLinearMap_orthogonal (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.OrthogonalConnection d) :
    LinearMap.range (G.connDivLinearMap σ) = (LinearMap.ker (G.connGradLinearMap σ))ᗮ := by
  rw [LinearMap.orthogonal_ker, ← G.adjoint_connDivLinearMap σ, LinearMap.adjoint_adjoint]
end DivAndHodge
/-- For symmetric nonnegative edge weights, `SimpleGraph.connLapMatrix` is positive semidefinite. -/
theorem posSemidef_connLapMatrix {V : Type*} {d : ℕ} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (hwnn : ∀ i j, G.Adj i j → 0 ≤ w i j) (σ : G.OrthogonalConnection d) :
    (G.connLapMatrix w σ).PosSemidef := by
  classical
  let src := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ : LinearOrder V :=
    { src with
      toDecidableEq := inferInstance
      compare a b := @compareOfLessAndEq V a b src.toLT (src.toDecidableLT a b) inferInstance
      compare_eq_compareOfLessAndEq _ _ := rfl }
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (G.isHermitian_connLapMatrix hw σ) fun x ↦ ?_
  let f : EuclideanField V d := (euclideanFieldEquivFlat d).symm (WithLp.toLp 2 x)
  have hquad : star x ⬝ᵥ (G.connLapMatrix w σ *ᵥ x) = ⟪f, G.connLapLinearMap w σ f⟫_ℝ := by
    rw [← (euclideanFieldEquivFlat d).inner_map_map, G.euclideanFieldEquivFlat_connLapLinearMap,
      (euclideanFieldEquivFlat d).apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm]
  rw [hquad, G.inner_connLapLinearMap_right hw σ f]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hwnn _ _ e.2.2) (sq_nonneg _)

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Positive `[Nontrivial]` witness: `trivial` on `completeGraph (Fin 3)` is consistent. -/
theorem isConsistent_trivial_completeGraph_fin_three :
    (OrthogonalConnection.trivial (completeGraph (Fin 3)) 1).IsConsistent :=
  OrthogonalConnection.isConsistent_trivial

/-- Negative `[Nontrivial]` witness: `allNeg` on `completeGraph (Fin 3)` is inconsistent. -/
theorem not_isConsistent_allNeg_completeGraph_fin_three :
    ¬ (OrthogonalConnection.allNeg (completeGraph (Fin 3)) 1).IsConsistent := by
  intro hcons
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (completeGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (completeGraph (Fin 3)).Adj 2 0 := by decide
  have hc := hcons 0 (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)))
  simp only [OrthogonalConnection.walkProd_cons, OrthogonalConnection.walkProd_nil,
    OrthogonalConnection.allNeg_toMatrix, mul_one, neg_mul_neg] at hc
  have hentry := congrFun (congrFun (congrArg Subtype.val hc) 0) 0
  norm_num [Unitary.coe_neg] at hentry

/-- Non-vacuity witness: `completeGraph (Fin 3)` admits a consistent $\mathrm{O}(1)$-connection. -/
theorem exists_isConsistent_completeGraph_fin_three :
    ∃ σ : (completeGraph (Fin 3)).OrthogonalConnection 1, σ.IsConsistent :=
  ⟨_, isConsistent_trivial_completeGraph_fin_three⟩

/-- Separation witness: `completeGraph (Fin 3)` has an inconsistent $\mathrm{O}(1)$-connection. -/
theorem exists_not_isConsistent_completeGraph_fin_three :
    ∃ σ : (completeGraph (Fin 3)).OrthogonalConnection 1, ¬ σ.IsConsistent :=
  ⟨_, not_isConsistent_allNeg_completeGraph_fin_three⟩
end Witnesses
end SimpleGraph
