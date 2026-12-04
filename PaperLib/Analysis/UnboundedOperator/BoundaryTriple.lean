/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Linear Relations and Boundary Triples for Symmetric Operators

Theory of linear relations on complex Hilbert spaces, finite-dimensional orthogonal splitting of
self-adjoint linear relations into operator and multivalued parts, and boundary triples
parametrizing all closed and self-adjoint extensions of a densely defined closed symmetric operator.

## Main declarations

* `PaperLib.LinearPMap.LinearRelation`: linear relations (submodules of `K × K`) with `SetLike`,
  closedness `LinearRelation.IsClosed`, adjoint `LinearRelation.adjoint`, symmetry
  `LinearRelation.IsSymmetric`, and self-adjointness `LinearRelation.IsSelfAdjoint`.
* `PaperLib.LinearPMap.LinearRelation.adjoint_isClosed`,
  `PaperLib.LinearPMap.LinearRelation.adjoint_antitone`,
  `PaperLib.LinearPMap.LinearRelation.le_adjoint_adjoint`,
  `PaperLib.LinearPMap.LinearRelation.adjoint_adjoint`,
  `PaperLib.LinearPMap.graphRelation`, `PaperLib.LinearPMap.adjoint_graphRelation_eq`,
  `PaperLib.LinearPMap.isSelfAdjoint_iff_graphRelation_isSelfAdjoint`: adjoint calculus and
  identification with `LinearPMap` graphs.
* `PaperLib.LinearPMap.LinearRelation.dom`, `PaperLib.LinearPMap.LinearRelation.mul`,
  `PaperLib.LinearPMap.LinearRelation.mul_adjoint_eq_dom_orthogonal`,
  `PaperLib.LinearPMap.LinearRelation.IsSelfAdjoint.mul_eq_dom_orthogonal`,
  `PaperLib.LinearPMap.LinearRelation.op`, `PaperLib.LinearPMap.LinearRelation.op_isSymmetric`,
  `PaperLib.LinearPMap.LinearRelation.isSelfAdjoint_op`,
  `PaperLib.LinearPMap.LinearRelation.mem_iff_eq_op_add_mul`: domain, multivalued part, and
  finite-dimensional orthogonal splitting of self-adjoint linear relations.
* `PaperLib.LinearPMap.BoundaryTriple`, `PaperLib.LinearPMap.BoundaryTriple.extension`,
  `PaperLib.LinearPMap.BoundaryTriple.ker_Γ₀_inter_ker_Γ₁_eq_domain`,
  `PaperLib.LinearPMap.BoundaryTriple.le_extension`,
  `PaperLib.LinearPMap.BoundaryTriple.extension_le_adjoint`,
  `PaperLib.LinearPMap.BoundaryTriple.adjoint_extension_eq`,
  `PaperLib.LinearPMap.BoundaryTriple.isClosed_extension_iff`,
  `PaperLib.LinearPMap.BoundaryTriple.isSelfAdjoint_extension_iff`,
  `PaperLib.LinearPMap.BoundaryTriple.boundaryRelation`,
  `PaperLib.LinearPMap.BoundaryTriple.exists_extension_eq_of_between`,
  `PaperLib.LinearPMap.BoundaryTriple.exists_closed_extension_eq_of_between`,
  `PaperLib.LinearPMap.subsingleton_of_boundaryTriple_finiteDimensional`: boundary triples,
  complete parametrization of extensions between `S` and `S†`, and finite-dimensional obstruction.

## References

* J. Behrndt, S. Hassi, and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Birkhäuser (2020), Chapters 1–2.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 14.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap ComplexConjugate
open LinearPMap

namespace PaperLib.LinearPMap

/-! ### Linear relations on complex inner product spaces -/

/-- A linear relation on a complex vector space `K` is a linear subspace of `K × K`. -/
@[ext]
structure LinearRelation (K : Type*) [AddCommGroup K] [Module ℂ K] where
  /-- The underlying submodule of `K × K`. -/
  toSubmodule : Submodule ℂ (K × K)

namespace LinearRelation

section Basic

variable {K : Type*} [AddCommGroup K] [Module ℂ K]

/-- `SetLike` instance identifying a linear relation with its underlying submodule of `K × K`. -/
instance instSetLike : SetLike (LinearRelation K) (K × K) where
  coe Θ := Θ.toSubmodule
  coe_injective := fun Θ₁ Θ₂ h ↦ by
    ext x
    exact Set.ext_iff.mp h x

/-- Partial order on linear relations given by inclusion of their carriers in `K × K`. -/
instance instPartialOrder : PartialOrder (LinearRelation K) :=
  PartialOrder.ofSetLike (LinearRelation K)

@[simp]
theorem mem_toSubmodule {Θ : LinearRelation K} {p : K × K} :
    p ∈ Θ.toSubmodule ↔ p ∈ Θ := Iff.rfl

/-- Carrier coercion of `Θ.toSubmodule` agrees with `Θ` coerced to `Set (K × K)`. -/
theorem coe_toSubmodule (Θ : LinearRelation K) : (Θ.toSubmodule : Set (K × K)) = Θ := rfl

/-- Order on linear relations agrees with submodule inclusion. -/
theorem le_iff_toSubmodule_le {Θ₁ Θ₂ : LinearRelation K} :
    Θ₁ ≤ Θ₂ ↔ Θ₁.toSubmodule ≤ Θ₂.toSubmodule := Iff.rfl

/-- The domain `dom(Θ) = { x : K | ∃ y : K, (x, y) ∈ Θ }` of a linear relation `Θ`. -/
def dom (Θ : LinearRelation K) : Submodule ℂ K :=
  Θ.toSubmodule.map (LinearMap.fst ℂ K K)

/-- Definitional expansion of `LinearRelation.dom`. -/
theorem dom_def (Θ : LinearRelation K) :
    Θ.dom = Θ.toSubmodule.map (LinearMap.fst ℂ K K) := by
  rw [dom]

@[grind =]
theorem mem_dom_iff (Θ : LinearRelation K) (x : K) : x ∈ Θ.dom ↔ ∃ y : K, (x, y) ∈ Θ := by
  simp only [dom_def, Submodule.mem_map, LinearMap.fst_apply, Prod.exists, exists_and_right,
    exists_eq_right, mem_toSubmodule]

/-- The multivalued part `mul(Θ) = { y : K | (0, y) ∈ Θ }` of a linear relation `Θ`. -/
def mul (Θ : LinearRelation K) : Submodule ℂ K where
  carrier := { y : K | (0, y) ∈ Θ }
  zero_mem' := Θ.toSubmodule.zero_mem
  add_mem' {a b} ha hb := show (0, a + b) ∈ Θ.toSubmodule by
    simpa only [Prod.mk_add_mk, add_zero] using Θ.toSubmodule.add_mem ha hb
  smul_mem' c {a} ha := show (0, c • a) ∈ Θ.toSubmodule by
    simpa only [Prod.smul_mk, smul_zero] using Θ.toSubmodule.smul_mem c ha

/-- Definitional carrier characterization of `LinearRelation.mul`. -/
theorem mul_def (Θ : LinearRelation K) : (Θ.mul : Set K) = { y : K | (0, y) ∈ Θ } := by
  rw [mul]; rfl

@[simp, grind =]
theorem mem_mul_iff (Θ : LinearRelation K) (y : K) : y ∈ Θ.mul ↔ (0, y) ∈ Θ := Iff.rfl

end Basic

section Topological

variable {K : Type*} [AddCommGroup K] [Module ℂ K] [TopologicalSpace K]

/-- A linear relation `Θ` is closed if its carrier is closed in `K × K`. -/
def IsClosed (Θ : LinearRelation K) : Prop :=
  _root_.IsClosed (Θ : Set (K × K))

theorem isClosed_def (Θ : LinearRelation K) :
    Θ.IsClosed ↔ _root_.IsClosed (Θ : Set (K × K)) := Iff.rfl

end Topological

section FiniteDimClosed

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- Every linear relation on a finite-dimensional normed complex space is closed. -/
theorem isClosed_of_finiteDimensional (Θ : LinearRelation K) : Θ.IsClosed :=
  Submodule.isClosed_of_finiteDimensional Θ.toSubmodule

end FiniteDimClosed

section InnerProduct

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The adjoint linear relation
`Θ* = { (f, g) ∈ K × K | ∀ (h, k) ∈ Θ, ⟪f, k⟫_ℂ = ⟪g, h⟫_ℂ }`. -/
def adjoint (Θ : LinearRelation K) : LinearRelation K where
  toSubmodule := Θ.toSubmodule.adjoint

/-- Definitional expansion of `LinearRelation.adjoint` via `Submodule.adjoint`. -/
theorem adjoint_def (Θ : LinearRelation K) :
    Θ.adjoint.toSubmodule = Θ.toSubmodule.adjoint := by
  rw [adjoint]

/-- Star structure on linear relations given by the linear-relation adjoint `Θ.adjoint`. -/
instance instStar : Star (LinearRelation K) where
  star := adjoint

@[grind =]
theorem mem_adjoint_iff (Θ : LinearRelation K) (p : K × K) :
    p ∈ Θ.adjoint ↔ ∀ q ∈ Θ, ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ := by
  change p ∈ Θ.toSubmodule.adjoint ↔ _
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h q hq
    have h0 := sub_eq_zero.mp (h q.1 q.2 hq)
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h0
  · intro h a b hab
    have hconj := congrArg (starRingEnd ℂ) (h (a, b) hab)
    simp only [inner_conj_symm] at hconj
    exact sub_eq_zero.mpr hconj

/-- The adjoint of any linear relation is closed in `K × K`. -/
theorem adjoint_isClosed (Θ : LinearRelation K) : Θ.adjoint.IsClosed := by
  have hset : (Θ.adjoint : Set (K × K)) =
      ⋂ q : Θ, { p : K × K | ⟪p.1, (q : K × K).2⟫_ℂ - ⟪p.2, (q : K × K).1⟫_ℂ = 0 } := by
    ext p
    simp only [SetLike.mem_coe, mem_adjoint_iff, Set.mem_iInter, Set.mem_ofPred_eq, sub_eq_zero,
      Subtype.forall]
  rw [isClosed_def, hset]
  refine isClosed_iInter fun q ↦ isClosed_singleton.preimage ?_
  exact (continuous_fst.inner continuous_const).sub (continuous_snd.inner continuous_const)

/-- Taking adjoints of linear relations reverses inclusion. -/
theorem adjoint_antitone {Θ₁ Θ₂ : LinearRelation K} (h : Θ₁ ≤ Θ₂) :
    Θ₂.adjoint ≤ Θ₁.adjoint := fun p hp ↦ by
  rw [mem_adjoint_iff] at hp ⊢
  exact fun q hq ↦ hp q (h hq)

/-- Every linear relation is contained in its double adjoint. -/
theorem le_adjoint_adjoint (Θ : LinearRelation K) : Θ ≤ Θ.adjoint.adjoint :=
  Submodule.le_adjoint_adjoint Θ.toSubmodule

/-- For a closed linear relation `Θ` on a complex Hilbert space, `Θ** = Θ`. -/
theorem adjoint_adjoint [CompleteSpace K] {Θ : LinearRelation K} (hcl : Θ.IsClosed) :
    Θ.adjoint.adjoint = Θ :=
  LinearRelation.ext (Submodule.adjoint_adjoint Θ.toSubmodule hcl.isComplete)

/-- A linear relation `Θ` is *symmetric* if `Θ ≤ Θ.adjoint`. -/
def IsSymmetric (Θ : LinearRelation K) : Prop := Θ ≤ Θ.adjoint

theorem isSymmetric_def (Θ : LinearRelation K) : Θ.IsSymmetric ↔ Θ ≤ Θ.adjoint := Iff.rfl

theorem isSymmetric_iff (Θ : LinearRelation K) :
    Θ.IsSymmetric ↔ ∀ p ∈ Θ, ∀ q ∈ Θ, ⟪p.1, q.2⟫_ℂ = ⟪p.2, q.1⟫_ℂ := by
  simp only [isSymmetric_def, IsConcreteLE.le_iff, mem_adjoint_iff]

/-- A linear relation `Θ` is *self-adjoint* if `Θ = Θ.adjoint`. -/
def IsSelfAdjoint (Θ : LinearRelation K) : Prop := Θ = Θ.adjoint

theorem isSelfAdjoint_def (Θ : LinearRelation K) : Θ.IsSelfAdjoint ↔ Θ = Θ.adjoint := Iff.rfl

theorem isSelfAdjoint_iff_root (Θ : LinearRelation K) :
    _root_.IsSelfAdjoint Θ ↔ Θ.IsSelfAdjoint := eq_comm

/-- Every self-adjoint linear relation is symmetric. -/
theorem IsSelfAdjoint.isSymmetric {Θ : LinearRelation K} (hΘ : Θ.IsSelfAdjoint) :
    Θ.IsSymmetric := le_of_eq hΘ

/-- Every self-adjoint linear relation is closed. -/
theorem IsSelfAdjoint.isClosed {Θ : LinearRelation K} (hΘ : Θ.IsSelfAdjoint) :
    Θ.IsClosed := by
  rw [isSelfAdjoint_def] at hΘ
  rw [hΘ]
  exact adjoint_isClosed Θ

/-- The multivalued part of the adjoint relation equals the orthogonal complement of the domain:
`mul(Θ*) = dom(Θ)⊥`. -/
theorem mul_adjoint_eq_dom_orthogonal (Θ : LinearRelation K) : Θ.adjoint.mul = Θ.domᗮ := by
  ext y
  rw [mem_mul_iff, mem_adjoint_iff, Submodule.mem_orthogonal']
  constructor
  · intro h x hx
    obtain ⟨z, hz⟩ := (mem_dom_iff Θ x).mp hx
    have h0 := h (x, z) hz
    simpa only [inner_zero_left] using h0.symm
  · intro h q hq
    have hdom : q.1 ∈ Θ.dom := (mem_dom_iff Θ q.1).mpr ⟨q.2, hq⟩
    rw [inner_zero_left, eq_comm]
    exact h q.1 hdom

/-- For a self-adjoint linear relation `Θ`, the multivalued part equals the orthogonal complement
of the domain: `mul(Θ) = dom(Θ)⊥`. -/
theorem IsSelfAdjoint.mul_eq_dom_orthogonal {Θ : LinearRelation K} (hΘ : Θ.IsSelfAdjoint) :
    Θ.mul = Θ.domᗮ := by
  rw [isSelfAdjoint_def] at hΘ
  conv_lhs => rw [hΘ]
  exact mul_adjoint_eq_dom_orthogonal Θ

/-- For a symmetric linear relation `Θ`, `mul(Θ) ≤ dom(Θ)⊥`. -/
theorem IsSymmetric.mul_le_dom_orthogonal {Θ : LinearRelation K} (hΘ : Θ.IsSymmetric) :
    Θ.mul ≤ Θ.domᗮ := fun y hy ↦ by
  rw [← mul_adjoint_eq_dom_orthogonal Θ, mem_mul_iff]
  exact hΘ hy

end InnerProduct

section FiniteDimensionalSplitting

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

omit [FiniteDimensional ℂ K] in
private lemma proj_eq_of_mem {Θ : LinearRelation K} (hΘ : Θ.IsSymmetric)
    [CompleteSpace Θ.dom] {x y₁ y₂ : K} (h₁ : (x, y₁) ∈ Θ) (h₂ : (x, y₂) ∈ Θ) :
    Θ.dom.orthogonalProjectionOnto y₁ = Θ.dom.orthogonalProjectionOnto y₂ := by
  have hsub : y₁ - y₂ ∈ Θ.mul := by
    rw [mem_mul_iff]
    exact show (0, y₁ - y₂) ∈ Θ.toSubmodule by
      simpa only [Prod.mk_sub_mk, sub_self] using Θ.toSubmodule.sub_mem h₁ h₂
  have horth : y₁ - y₂ ∈ Θ.domᗮ := hΘ.mul_le_dom_orthogonal hsub
  rw [← sub_eq_zero, ← ContinuousLinearMap.map_sub]
  exact Subtype.ext (by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
    exact Submodule.eq_starProjection_of_mem_orthogonal Θ.dom.zero_mem
      (by simpa only [sub_zero] using horth))

/-- The single-valued operator part `Θ.op : Θ.dom →ₗ[ℂ] Θ.dom` of a self-adjoint linear relation
`Θ` on a finite-dimensional complex inner product space, defined by orthogonally projecting any `y`
with `(x, y) ∈ Θ` onto `Θ.dom`. -/
def op (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) : Θ.dom →ₗ[ℂ] Θ.dom where
  toFun x :=
    let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
    Θ.dom.orthogonalProjectionOnto ((mem_dom_iff Θ (x : K)).mp x.2).choose
  map_add' x₁ x₂ := by
    let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
    have h₁ := ((mem_dom_iff Θ (x₁ : K)).mp x₁.2).choose_spec
    have h₂ := ((mem_dom_iff Θ (x₂ : K)).mp x₂.2).choose_spec
    have h₁₂ := ((mem_dom_iff Θ ((x₁ + x₂ : Θ.dom) : K)).mp (x₁ + x₂).2).choose_spec
    have hsum : (((x₁ + x₂ : Θ.dom) : K),
        ((mem_dom_iff Θ (x₁ : K)).mp x₁.2).choose +
          ((mem_dom_iff Θ (x₂ : K)).mp x₂.2).choose) ∈ Θ :=
      show _ ∈ Θ.toSubmodule by
        simpa only [Submodule.coe_add, Prod.mk_add_mk] using Θ.toSubmodule.add_mem h₁ h₂
    rw [proj_eq_of_mem hΘ.isSymmetric h₁₂ hsum, ContinuousLinearMap.map_add]
  map_smul' c x := by
    let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
    have hx := ((mem_dom_iff Θ (x : K)).mp x.2).choose_spec
    have hcx := ((mem_dom_iff Θ ((c • x : Θ.dom) : K)).mp (c • x).2).choose_spec
    have hsmul : (((c • x : Θ.dom) : K),
        c • ((mem_dom_iff Θ (x : K)).mp x.2).choose) ∈ Θ :=
      show _ ∈ Θ.toSubmodule by
        simpa only [Submodule.coe_smul, Prod.smul_mk] using Θ.toSubmodule.smul_mem c hx
    rw [proj_eq_of_mem hΘ.isSymmetric hcx hsmul, ContinuousLinearMap.map_smul, RingHom.id_apply]

/-- Characterization of `Θ.op` in terms of orthogonal projection onto `Θ.dom`. -/
theorem op_apply_eq_orthogonalProjectionOnto (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint)
    [CompleteSpace Θ.dom] {x : Θ.dom} {y : K} (hxy : ((x : K), y) ∈ Θ) :
    Θ.op hΘ x = Θ.dom.orthogonalProjectionOnto y := by
  have h1 : Θ.op hΘ x =
      Θ.dom.orthogonalProjectionOnto ((mem_dom_iff Θ (x : K)).mp x.2).choose := rfl
  rw [h1]
  exact proj_eq_of_mem hΘ.isSymmetric ((mem_dom_iff Θ (x : K)).mp x.2).choose_spec hxy

/-- Characterization of `(Θ.op hΘ x : K)` via `Submodule.starProjection`. -/
theorem coe_op_apply_eq_starProjection (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint)
    [CompleteSpace Θ.dom] {x : Θ.dom} {y : K} (hxy : ((x : K), y) ∈ Θ) :
    (Θ.op hΘ x : K) = Θ.dom.starProjection y := by
  rw [op_apply_eq_orthogonalProjectionOnto Θ hΘ hxy, Submodule.coe_orthogonalProjectionOnto_apply]

/-- For every `x ∈ Θ.dom`, the difference `y - Θ.op hΘ x` for any `(x, y) ∈ Θ` lies in `Θ.mul`.
-/
theorem sub_op_mem_mul (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint)
    {x : Θ.dom} {y : K} (hxy : ((x : K), y) ∈ Θ) :
    y - (Θ.op hΘ x : K) ∈ Θ.mul := by
  let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
  rw [hΘ.mul_eq_dom_orthogonal, coe_op_apply_eq_starProjection Θ hΘ hxy]
  exact Θ.dom.sub_starProjection_mem_orthogonal y

/-- For every `x ∈ Θ.dom`, the pair `(x, Θ.op hΘ x)` belongs to `Θ`. -/
theorem mem_op (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) (x : Θ.dom) :
    ((x : K), (Θ.op hΘ x : K)) ∈ Θ := by
  obtain ⟨y, hy⟩ := (mem_dom_iff Θ (x : K)).mp x.2
  have hm : y - (Θ.op hΘ x : K) ∈ Θ.mul := sub_op_mem_mul Θ hΘ hy
  have h0m : (0, y - (Θ.op hΘ x : K)) ∈ Θ := (mem_mul_iff Θ _).mp hm
  exact show ((x : K), (Θ.op hΘ x : K)) ∈ Θ.toSubmodule by
    simpa only [Prod.mk_sub_mk, sub_zero, sub_sub_cancel] using Θ.toSubmodule.sub_mem hy h0m

/-- `Θ.op hΘ x` is the unique element `z : Θ.dom` such that `(x, z) ∈ Θ`. -/
theorem op_eq_of_mem (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) {x z : Θ.dom}
    (hxz : ((x : K), (z : K)) ∈ Θ) : Θ.op hΘ x = z := by
  let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
  rw [op_apply_eq_orthogonalProjectionOnto Θ hΘ hxz]
  exact Subtype.ext (by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact z.2)

/-- The operator part `Θ.op hΘ : Θ.dom →ₗ[ℂ] Θ.dom` is symmetric. -/
theorem op_isSymmetric (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) :
    (Θ.op hΘ).IsSymmetric := fun u v ↦ by
  have hu : ((u : K), (Θ.op hΘ u : K)) ∈ Θ := mem_op Θ hΘ u
  have hv : ((v : K), (Θ.op hΘ v : K)) ∈ Θ := mem_op Θ hΘ v
  have hsym := (isSymmetric_iff Θ).mp hΘ.isSymmetric
    ((u : K), (Θ.op hΘ u : K)) hu ((v : K), (Θ.op hΘ v : K)) hv
  dsimp only at hsym
  exact hsym.symm

/-- The operator part `Θ.op hΘ : Θ.dom →ₗ[ℂ] Θ.dom` is self-adjoint. -/
theorem isSelfAdjoint_op (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) :
    _root_.IsSelfAdjoint (Θ.op hΘ) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint (Θ.op hΘ)).mp (op_isSymmetric Θ hΘ)

/-- For a finite-dimensional self-adjoint linear relation `Θ`, `Θ.dom` and `Θ.mul` are
complementary subspaces of `K`. -/
theorem isCompl_dom_mul (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) :
    IsCompl Θ.dom Θ.mul := by
  let _ : CompleteSpace Θ.dom := FiniteDimensional.completeSpace ℂ Θ.dom
  rw [hΘ.mul_eq_dom_orthogonal]
  exact Θ.dom.isCompl_orthogonal

/-- **Orthogonal splitting of a finite-dimensional self-adjoint linear relation.** Every pair
`p ∈ Θ` splits as `(x, Θ.op hΘ x + m)` with `x ∈ Θ.dom` and `m ∈ Θ.mul`. -/
theorem mem_iff_eq_op_add_mul (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) (p : K × K) :
    p ∈ Θ ↔ ∃ hx : p.1 ∈ Θ.dom, ∃ m ∈ Θ.mul, p.2 = (Θ.op hΘ ⟨p.1, hx⟩ : K) + m := by
  constructor
  · intro hp
    have hx : p.1 ∈ Θ.dom := (mem_dom_iff Θ p.1).mpr ⟨p.2, hp⟩
    refine ⟨hx, p.2 - (Θ.op hΘ ⟨p.1, hx⟩ : K), sub_op_mem_mul Θ hΘ hp, by abel⟩
  · rintro ⟨hx, m, hm, hy⟩
    have h1 : (p.1, (Θ.op hΘ ⟨p.1, hx⟩ : K)) ∈ Θ := mem_op Θ hΘ ⟨p.1, hx⟩
    have h2 : (0, m) ∈ Θ := (mem_mul_iff Θ m).mp hm
    exact show p ∈ Θ.toSubmodule by
      simpa only [Prod.mk_add_mk, add_zero, ← hy] using Θ.toSubmodule.add_mem h1 h2

/-- Equivalent difference characterization of the orthogonal splitting of `Θ`. -/
theorem mem_iff_sub_op_mem_mul (Θ : LinearRelation K) (hΘ : Θ.IsSelfAdjoint) (p : K × K) :
    p ∈ Θ ↔ ∃ hx : p.1 ∈ Θ.dom, p.2 - (Θ.op hΘ ⟨p.1, hx⟩ : K) ∈ Θ.mul := by
  rw [mem_iff_eq_op_add_mul Θ hΘ]
  exact ⟨fun ⟨hx, m, hm, hy⟩ ↦ ⟨hx, by rw [hy, add_sub_cancel_left]; exact hm⟩,
    fun ⟨hx, hm⟩ ↦ ⟨hx, p.2 - (Θ.op hΘ ⟨p.1, hx⟩ : K), hm, by abel⟩⟩

end FiniteDimensionalSplitting

end LinearRelation

/-! ### Graph relation of a partial linear map -/

section GraphRelation

/-- The graph of a partial linear map `T : K →ₗ.[ℂ] K`, viewed as a linear relation on `K`. -/
def graphRelation {K : Type*} [AddCommGroup K] [Module ℂ K] (T : K →ₗ.[ℂ] K) :
    LinearRelation K where
  toSubmodule := T.graph

theorem graphRelation_def {K : Type*} [AddCommGroup K] [Module ℂ K] (T : K →ₗ.[ℂ] K) :
    (graphRelation T).toSubmodule = T.graph := by
  rw [graphRelation]

@[grind =]
theorem mem_graphRelation_iff {K : Type*} [AddCommGroup K] [Module ℂ K] (T : K →ₗ.[ℂ] K)
    (p : K × K) : p ∈ graphRelation T ↔ ∃ x : T.domain, (x : K) = p.1 ∧ T x = p.2 :=
  T.mem_graph_iff

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a densely defined partial linear map `T`, the adjoint of its graph relation equals the
graph relation of `T†`. -/
theorem adjoint_graphRelation_eq {T : K →ₗ.[ℂ] K} (hd : Dense (T.domain : Set K)) :
    (graphRelation T).adjoint = graphRelation T† :=
  LinearRelation.ext (adjoint_graph_eq_graph_adjoint hd).symm

/-- A partial linear map `T` on a complex Hilbert space is self-adjoint if and only if its graph
relation is self-adjoint (density of `T.domain` follows automatically from either side). -/
theorem isSelfAdjoint_iff_graphRelation_isSelfAdjoint (T : K →ₗ.[ℂ] K) :
    IsSelfAdjoint T ↔ (graphRelation T).IsSelfAdjoint := by
  constructor
  · intro hT
    rw [LinearRelation.isSelfAdjoint_def, adjoint_graphRelation_eq hT.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hT]
  · intro hrel
    have hd : Dense (T.domain : Set K) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro y hy
      have hadj : (0, y) ∈ (graphRelation T).adjoint := by
        rw [LinearRelation.mem_adjoint_iff]
        rintro p hp
        obtain ⟨x, hx1, _⟩ := (mem_graphRelation_iff T p).mp hp
        rw [inner_zero_left, ← hx1, eq_comm]
        exact (Submodule.mem_orthogonal' T.domain y).mp hy (x : K) x.2
      rw [← hrel] at hadj
      obtain ⟨x, hx1, hx2⟩ := (mem_graphRelation_iff T (0, y)).mp hadj
      have hx0 : x = 0 := Subtype.ext hx1
      rw [hx0, LinearPMap.map_zero] at hx2
      exact hx2.symm
    have hgraph : T†.graph = T.graph := by
      rw [← graphRelation_def, ← graphRelation_def, ← adjoint_graphRelation_eq hd, ← hrel]
    exact eq_of_eq_graph hgraph

/-- Equivalent `_root_.IsSelfAdjoint` formulation of
`isSelfAdjoint_iff_graphRelation_isSelfAdjoint`. -/
theorem graphRelation_isSelfAdjoint_iff_root (T : K →ₗ.[ℂ] K) :
    _root_.IsSelfAdjoint (graphRelation T) ↔ IsSelfAdjoint T := by
  rw [LinearRelation.isSelfAdjoint_iff_root]
  exact (isSelfAdjoint_iff_graphRelation_isSelfAdjoint T).symm

end GraphRelation

/-! ### Boundary triples and extension parametrization -/

/-- A boundary triple `(G, Γ₀, Γ₁)` for the adjoint `S†` of a partial linear map `S` on a
complex Hilbert space `H`. -/
@[ext]
structure BoundaryTriple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : H →ₗ.[ℂ] H) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] where
  /-- The first (Dirichlet-type) boundary map `Γ₀ : D(S†) → G`. -/
  Γ₀ : S†.domain →ₗ[ℂ] G
  /-- The second (Neumann-type) boundary map `Γ₁ : D(S†) → G`. -/
  Γ₁ : S†.domain →ₗ[ℂ] G
  /-- Abstract Green's identity relating the boundary pairing on `G` to `S†`. -/
  green : ∀ f g : S†.domain,
    ⟪S† f, (g : H)⟫_ℂ - ⟪(f : H), S† g⟫_ℂ = ⟪Γ₁ f, Γ₀ g⟫_ℂ - ⟪Γ₀ f, Γ₁ g⟫_ℂ
  /-- Surjectivity of the joint boundary map `(Γ₀, Γ₁) : D(S†) → G × G`. -/
  surjective : Function.Surjective (fun f : S†.domain ↦ (Γ₀ f, Γ₁ f))

namespace BoundaryTriple

section ExtensionTheory

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {S : H →ₗ.[ℂ] H}

/-- The domain submodule `{ f ∈ D(S†) | (Γ₀ f, Γ₁ f) ∈ Θ }` of the boundary-triple extension
`bt.extension Θ`. -/
def extensionDomain (bt : BoundaryTriple S G) (Θ : LinearRelation G) : Submodule ℂ H where
  carrier := { f : H | ∃ hf : f ∈ S†.domain, (bt.Γ₀ ⟨f, hf⟩, bt.Γ₁ ⟨f, hf⟩) ∈ Θ }
  zero_mem' := ⟨S†.domain.zero_mem, by
    have h0 : (⟨(0 : H), S†.domain.zero_mem⟩ : S†.domain) = 0 := rfl
    rw [h0, LinearMap.map_zero, LinearMap.map_zero]
    exact Θ.toSubmodule.zero_mem⟩
  add_mem' {f g} := fun ⟨hf, hfp⟩ ⟨hg, hgp⟩ ↦ ⟨S†.domain.add_mem hf hg, by
    have hadd : (⟨f + g, S†.domain.add_mem hf hg⟩ : S†.domain) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
    rw [hadd, LinearMap.map_add, LinearMap.map_add]
    exact Θ.toSubmodule.add_mem hfp hgp⟩
  smul_mem' c {f} := fun ⟨hf, hfp⟩ ↦ ⟨S†.domain.smul_mem c hf, by
    have hsmul : (⟨c • f, S†.domain.smul_mem c hf⟩ : S†.domain) = c • ⟨f, hf⟩ := rfl
    rw [hsmul, LinearMap.map_smul, LinearMap.map_smul]
    exact Θ.toSubmodule.smul_mem c hfp⟩

@[grind =]
theorem mem_extensionDomain_iff (bt : BoundaryTriple S G) (Θ : LinearRelation G) (f : H) :
    f ∈ bt.extensionDomain Θ ↔
      ∃ hf : f ∈ S†.domain, (bt.Γ₀ ⟨f, hf⟩, bt.Γ₁ ⟨f, hf⟩) ∈ Θ :=
  Iff.rfl

/-- The extension `A_Θ` of `S` associated with a linear relation `Θ` on `G`, obtained by
restricting `S†` to `{ f ∈ D(S†) | (Γ₀ f, Γ₁ f) ∈ Θ }`. -/
def extension (bt : BoundaryTriple S G) (Θ : LinearRelation G) : H →ₗ.[ℂ] H :=
  (S†).domRestrict (bt.extensionDomain Θ)

@[simp]
theorem extension_domain (bt : BoundaryTriple S G) (Θ : LinearRelation G) :
    (bt.extension Θ).domain = bt.extensionDomain Θ := by
  rw [extension, domRestrict_domain, inf_eq_left]
  exact fun _ ⟨hf, _⟩ ↦ hf

theorem mem_extension_domain_iff (bt : BoundaryTriple S G) (Θ : LinearRelation G) (f : H) :
    f ∈ (bt.extension Θ).domain ↔
      ∃ hf : f ∈ S†.domain, (bt.Γ₀ ⟨f, hf⟩, bt.Γ₁ ⟨f, hf⟩) ∈ Θ := by
  rw [extension_domain]; rfl

theorem mem_extension_domain_iff_of_mem (bt : BoundaryTriple S G) (Θ : LinearRelation G)
    (f : S†.domain) : (f : H) ∈ (bt.extension Θ).domain ↔ (bt.Γ₀ f, bt.Γ₁ f) ∈ Θ := by
  rw [mem_extension_domain_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨f.2, h⟩⟩

@[simp]
theorem extension_apply (bt : BoundaryTriple S G) (Θ : LinearRelation G)
    {f : (bt.extension Θ).domain} {g : S†.domain} (h : (f : H) = g) :
    bt.extension Θ f = S† g :=
  domRestrict_apply h

/-- Every boundary-triple extension `bt.extension Θ` is a restriction of `S†`. -/
theorem extension_le_adjoint (bt : BoundaryTriple S G) (Θ : LinearRelation G) :
    bt.extension Θ ≤ S† :=
  domRestrict_le

/-- Order-preserving correspondence between linear relations `Θ` and extensions `bt.extension Θ`.
-/
@[simp]
theorem extension_le_iff (bt : BoundaryTriple S G) {Θ₁ Θ₂ : LinearRelation G} :
    bt.extension Θ₁ ≤ bt.extension Θ₂ ↔ Θ₁ ≤ Θ₂ := by
  constructor
  · intro hle p hp
    obtain ⟨f, hf⟩ := bt.surjective p
    have hfp : (bt.Γ₀ f, bt.Γ₁ f) = p := hf
    rw [← hfp, ← bt.mem_extension_domain_iff_of_mem Θ₂]
    exact hle.1 ((bt.mem_extension_domain_iff_of_mem Θ₁ f).mpr (hfp ▸ hp))
  · intro hle
    refine ⟨fun f hf ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨hfS, hmem⟩ := (bt.mem_extension_domain_iff Θ₁ f).mp hf
      exact (bt.mem_extension_domain_iff Θ₂ f).mpr ⟨hfS, hle hmem⟩
    · have hxS : (x : H) ∈ S†.domain := (bt.extension_le_adjoint Θ₁).1 x.2
      have hyS : (y : H) ∈ S†.domain := (bt.extension_le_adjoint Θ₂).1 y.2
      rw [bt.extension_apply Θ₁ (g := ⟨(x : H), hxS⟩) rfl,
        bt.extension_apply Θ₂ (g := ⟨(y : H), hyS⟩) rfl]
      exact congrArg S† (Subtype.ext hxy)

/-- The boundary-triple extension map `Θ ↦ bt.extension Θ` is injective. -/
theorem extension_injective (bt : BoundaryTriple S G) : Function.Injective bt.extension :=
  fun _ _ h ↦ le_antisymm (bt.extension_le_iff.mp h.le) (bt.extension_le_iff.mp h.ge)

private lemma mem_ker_of_mem_domain (bt : BoundaryTriple S G)
    (hd : Dense (S.domain : Set H)) (hsym : S.IsFormalAdjoint S) {f : H} (hfS : f ∈ S.domain) :
    ∃ hf : f ∈ S†.domain, bt.Γ₀ ⟨f, hf⟩ = 0 ∧ bt.Γ₁ ⟨f, hf⟩ = 0 := by
  have hle : S ≤ S† := hsym.le_adjoint hd
  have hf : f ∈ S†.domain := hle.1 hfS
  have hSf : S† ⟨f, hf⟩ = S ⟨f, hfS⟩ :=
    (hle.2 (x := ⟨f, hfS⟩) (y := ⟨f, hf⟩) rfl).symm
  have hgreen0 : ∀ g : S†.domain,
      ⟪bt.Γ₁ ⟨f, hf⟩, bt.Γ₀ g⟫_ℂ - ⟪bt.Γ₀ ⟨f, hf⟩, bt.Γ₁ g⟫_ℂ = 0 := fun g ↦ by
    rw [← bt.green ⟨f, hf⟩ g, hSf, (adjoint_isFormalAdjoint hd).symm ⟨f, hfS⟩ g, sub_self]
  refine ⟨hf, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := bt.surjective (0, bt.Γ₀ ⟨f, hf⟩)
    have h := hgreen0 g
    rw [(Prod.mk.inj hg).1, (Prod.mk.inj hg).2, inner_zero_right, zero_sub, neg_eq_zero,
      inner_self_eq_zero] at h
    exact h
  · obtain ⟨g, hg⟩ := bt.surjective (bt.Γ₁ ⟨f, hf⟩, 0)
    have h := hgreen0 g
    rw [(Prod.mk.inj hg).1, (Prod.mk.inj hg).2, inner_zero_right, sub_zero,
      inner_self_eq_zero] at h
    exact h

/-- **Joint kernel characterization.** For a densely defined closed symmetric operator `S`,
`ker(Γ₀) ∩ ker(Γ₁) = D(S)`. -/
theorem ker_Γ₀_inter_ker_Γ₁_eq_domain (bt : BoundaryTriple S G)
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S) :
    (LinearMap.ker bt.Γ₀ ⊓ LinearMap.ker bt.Γ₁).map S†.domain.subtype = S.domain := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨g, hg⟩, hgker, rfl⟩
    obtain ⟨h0, h1⟩ := Submodule.mem_inf.mp hgker
    rw [LinearMap.mem_ker] at h0 h1
    have hpair : ∀ x : S†.domain, ⟪S† ⟨g, hg⟩, (x : H)⟫_ℂ = ⟪g, S† x⟫_ℂ := fun x ↦ by
      have hx := bt.green ⟨g, hg⟩ x
      rw [h0, h1, inner_zero_left, inner_zero_left, sub_self, sub_eq_zero] at hx
      exact hx
    have hf2 : g ∈ S††.domain := mem_adjoint_domain_of_exists g ⟨S† ⟨g, hg⟩, hpair⟩
    rwa [hcl.adjoint_adjoint hd] at hf2
  · intro hfS
    obtain ⟨hf, h0, h1⟩ := bt.mem_ker_of_mem_domain hd hsym hfS
    exact ⟨⟨f, hf⟩, Submodule.mem_inf.mpr ⟨h0, h1⟩, rfl⟩

/-- Every boundary-triple extension `bt.extension Θ` extends `S`. -/
theorem le_extension (bt : BoundaryTriple S G) (hd : Dense (S.domain : Set H))
    (hsym : S.IsFormalAdjoint S) (Θ : LinearRelation G) : S ≤ bt.extension Θ := by
  have hle : S ≤ S† := hsym.le_adjoint hd
  refine ⟨fun f hfS ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨hf, h0, h1⟩ := bt.mem_ker_of_mem_domain hd hsym hfS
    exact (bt.mem_extension_domain_iff Θ f).mpr ⟨hf, by rw [h0, h1]; exact Θ.toSubmodule.zero_mem⟩
  · have hyS : (y : H) ∈ S†.domain := (bt.extension_le_adjoint Θ).1 y.2
    rw [bt.extension_apply Θ (g := ⟨(y : H), hyS⟩) rfl]
    exact hle.2 hxy

/-- **Adjoint formula for boundary-triple extensions:** `(A_Θ)† = A_{Θ*}`. -/
theorem adjoint_extension_eq (bt : BoundaryTriple S G) (hd : Dense (S.domain : Set H))
    (hsym : S.IsFormalAdjoint S) (Θ : LinearRelation G) :
    (bt.extension Θ)† = bt.extension Θ.adjoint := by
  have hS_ext : S ≤ bt.extension Θ := bt.le_extension hd hsym Θ
  have hd_ext : Dense ((bt.extension Θ).domain : Set H) := hd.mono hS_ext.1
  have hadj_le : (bt.extension Θ)† ≤ S† := adjoint_antitone hd hS_ext
  have hdom : (bt.extension Θ)†.domain = (bt.extension Θ.adjoint).domain := by
    ext f
    constructor
    · intro hf_ext
      have hf : f ∈ S†.domain := hadj_le.1 hf_ext
      have hf_eq : (bt.extension Θ)† ⟨f, hf_ext⟩ = S† ⟨f, hf⟩ :=
        hadj_le.2 (x := ⟨f, hf_ext⟩) (y := ⟨f, hf⟩) rfl
      refine (bt.mem_extension_domain_iff Θ.adjoint f).mpr ⟨hf, ?_⟩
      rw [LinearRelation.mem_adjoint_iff]
      intro q hq
      obtain ⟨g, hg⟩ := bt.surjective q
      have hg_eq : (bt.Γ₀ g, bt.Γ₁ g) = q := hg
      have hg_ext : (g : H) ∈ (bt.extension Θ).domain :=
        (bt.mem_extension_domain_iff_of_mem Θ g).mpr (hg_eq ▸ hq)
      have hfa := (adjoint_isFormalAdjoint hd_ext) ⟨f, hf_ext⟩ ⟨(g : H), hg_ext⟩
      rw [hf_eq, bt.extension_apply Θ (g := g) rfl] at hfa
      have hgr := bt.green ⟨f, hf⟩ g
      rw [hfa, sub_self, (Prod.mk.inj hg).1, (Prod.mk.inj hg).2, eq_comm, sub_eq_zero] at hgr
      exact hgr.symm
    · intro hf_adj
      obtain ⟨hf, hmem⟩ := (bt.mem_extension_domain_iff Θ.adjoint f).mp hf_adj
      rw [LinearRelation.mem_adjoint_iff] at hmem
      refine mem_adjoint_domain_of_exists f ⟨S† ⟨f, hf⟩, fun g ↦ ?_⟩
      have hgS : (g : H) ∈ S†.domain := (bt.extension_le_adjoint Θ).1 g.2
      have hg_mem : (bt.Γ₀ ⟨(g : H), hgS⟩, bt.Γ₁ ⟨(g : H), hgS⟩) ∈ Θ :=
        (bt.mem_extension_domain_iff_of_mem Θ ⟨(g : H), hgS⟩).mp g.2
      have hq := hmem _ hg_mem
      have hgr := bt.green ⟨f, hf⟩ ⟨(g : H), hgS⟩
      rw [hq, sub_self, sub_eq_zero] at hgr
      rw [hgr, bt.extension_apply Θ (g := ⟨(g : H), hgS⟩) rfl]
  refine eq_of_le_of_domain_eq ⟨hdom.le, fun x y hxy ↦ ?_⟩ hdom
  have hxS : (x : H) ∈ S†.domain := hadj_le.1 x.2
  have hyS : (y : H) ∈ S†.domain := (bt.extension_le_adjoint Θ.adjoint).1 y.2
  rw [hadj_le.2 (x := x) (y := ⟨(x : H), hxS⟩) rfl,
    bt.extension_apply Θ.adjoint (g := ⟨(y : H), hyS⟩) rfl]
  exact congrArg S† (Subtype.ext hxy)

/-- **Closedness correspondence:** `A_Θ` is closed if and only if `Θ` is closed in `G × G`. -/
theorem isClosed_extension_iff (bt : BoundaryTriple S G) (hd : Dense (S.domain : Set H))
    (hsym : S.IsFormalAdjoint S) (Θ : LinearRelation G) :
    (bt.extension Θ).IsClosed ↔ Θ.IsClosed := by
  constructor
  · intro hcl
    have hd_ext : Dense ((bt.extension Θ).domain : Set H) :=
      hd.mono (bt.le_extension hd hsym Θ).1
    have heq : bt.extension Θ.adjoint.adjoint = bt.extension Θ := by
      rw [← bt.adjoint_extension_eq hd hsym Θ.adjoint, ← bt.adjoint_extension_eq hd hsym Θ,
        hcl.adjoint_adjoint hd_ext]
    rw [← bt.extension_injective heq]
    exact Θ.adjoint.adjoint_isClosed
  · intro hcl
    have hd_adj : Dense ((bt.extension Θ.adjoint).domain : Set H) :=
      hd.mono (bt.le_extension hd hsym Θ.adjoint).1
    have heq : (bt.extension Θ.adjoint)† = bt.extension Θ := by
      rw [bt.adjoint_extension_eq hd hsym Θ.adjoint, LinearRelation.adjoint_adjoint hcl]
    rw [← heq]
    exact adjoint_isClosed hd_adj

/-- **Self-adjointness correspondence:** `A_Θ` is self-adjoint if and only if `Θ` is
self-adjoint. -/
theorem isSelfAdjoint_extension_iff (bt : BoundaryTriple S G) (hd : Dense (S.domain : Set H))
    (hsym : S.IsFormalAdjoint S) (Θ : LinearRelation G) :
    IsSelfAdjoint (bt.extension Θ) ↔ Θ.IsSelfAdjoint := by
  rw [LinearPMap.isSelfAdjoint_def, bt.adjoint_extension_eq hd hsym Θ,
    bt.extension_injective.eq_iff, LinearRelation.isSelfAdjoint_def, eq_comm]

/-- The boundary linear relation `{ (Γ₀ f, Γ₁ f) | f ∈ D(A) ∩ D(S†) }` associated with an
operator `A`. -/
def boundaryRelation (bt : BoundaryTriple S G) (A : H →ₗ.[ℂ] H) : LinearRelation G where
  toSubmodule := (A.domain.comap S†.domain.subtype).map (bt.Γ₀.prod bt.Γ₁)

@[grind =]
theorem mem_boundaryRelation_iff (bt : BoundaryTriple S G) (A : H →ₗ.[ℂ] H) (p : G × G) :
    p ∈ bt.boundaryRelation A ↔
      ∃ (f : H) (hf : f ∈ S†.domain), f ∈ A.domain ∧ (bt.Γ₀ ⟨f, hf⟩, bt.Γ₁ ⟨f, hf⟩) = p := by
  rw [← LinearRelation.mem_toSubmodule]
  simp only [boundaryRelation, Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.prod_apply, Subtype.exists]
  exact ⟨fun ⟨f, hf, hfA, hp⟩ ↦ ⟨f, hf, hfA, hp⟩, fun ⟨f, hf, hfA, hp⟩ ↦ ⟨f, hf, hfA, hp⟩⟩

/-- Any intermediate extension `S ≤ A ≤ S†` equals `bt.extension (bt.boundaryRelation A)`. -/
theorem extension_boundaryRelation_eq (bt : BoundaryTriple S G)
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S)
    {A : H →ₗ.[ℂ] H} (hSA : S ≤ A) (hAS : A ≤ S†) :
    bt.extension (bt.boundaryRelation A) = A := by
  have hdom : (bt.extension (bt.boundaryRelation A)).domain = A.domain := by
    ext f
    rw [bt.mem_extension_domain_iff]
    constructor
    · rintro ⟨hf, hmem⟩
      obtain ⟨g, hgS, hgA, hgeq⟩ := (bt.mem_boundaryRelation_iff A _).mp hmem
      have hker : ⟨f, hf⟩ - ⟨g, hgS⟩ ∈ LinearMap.ker bt.Γ₀ ⊓ LinearMap.ker bt.Γ₁ := by
        rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.map_sub,
          LinearMap.map_sub, sub_eq_zero, sub_eq_zero]
        exact ⟨(Prod.mk.inj hgeq).1.symm, (Prod.mk.inj hgeq).2.symm⟩
      have hsubS : f - g ∈ S.domain := by
        rw [← bt.ker_Γ₀_inter_ker_Γ₁_eq_domain hd hcl hsym]
        exact ⟨⟨f, hf⟩ - ⟨g, hgS⟩, hker, rfl⟩
      have hfg : f = g + (f - g) := by abel
      rw [hfg]
      exact A.domain.add_mem hgA (hSA.1 hsubS)
    · intro hfA
      have hf : f ∈ S†.domain := hAS.1 hfA
      exact ⟨hf, (bt.mem_boundaryRelation_iff A _).mpr ⟨f, hf, hfA, rfl⟩⟩
  refine eq_of_le_of_domain_eq ⟨hdom.le, fun x y hxy ↦ ?_⟩ hdom
  have hxS : (x : H) ∈ S†.domain := (bt.extension_le_adjoint _).1 x.2
  rw [bt.extension_apply _ (g := ⟨(x : H), hxS⟩) rfl]
  exact (hAS.2 (x := y) (y := ⟨(x : H), hxS⟩) hxy.symm).symm

/-- **Boundary-triple parametrization of intermediate extensions.** Every operator `A` with
`S ≤ A ≤ S†` equals `bt.extension Θ` for a unique linear relation `Θ` on `G` (namely
`bt.boundaryRelation A`). -/
theorem exists_extension_eq_of_between (bt : BoundaryTriple S G)
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S)
    {A : H →ₗ.[ℂ] H} (hSA : S ≤ A) (hAS : A ≤ S†) :
    ∃! Θ : LinearRelation G, A = bt.extension Θ :=
  ⟨bt.boundaryRelation A, (bt.extension_boundaryRelation_eq hd hcl hsym hSA hAS).symm,
    fun _ hΘ ↦ bt.extension_injective (hΘ.symm.trans
      (bt.extension_boundaryRelation_eq hd hcl hsym hSA hAS).symm)⟩

/-- **Closed-extension parametrization.** Every closed extension `A` with `S ≤ A ≤ S†` equals
`bt.extension Θ` for a unique closed linear relation `Θ` on `G`. -/
theorem exists_closed_extension_eq_of_between (bt : BoundaryTriple S G)
    (hd : Dense (S.domain : Set H)) (hcl : S.IsClosed) (hsym : S.IsFormalAdjoint S)
    {A : H →ₗ.[ℂ] H} (hSA : S ≤ A) (hAS : A ≤ S†) (hAcl : A.IsClosed) :
    ∃! Θ : LinearRelation G, Θ.IsClosed ∧ A = bt.extension Θ := by
  refine ⟨bt.boundaryRelation A,
    ⟨?_, (bt.extension_boundaryRelation_eq hd hcl hsym hSA hAS).symm⟩,
    fun _ ⟨_, hΘ⟩ ↦ bt.extension_injective (hΘ.symm.trans
      (bt.extension_boundaryRelation_eq hd hcl hsym hSA hAS).symm)⟩
  rwa [← bt.isClosed_extension_iff hd hsym, bt.extension_boundaryRelation_eq hd hcl hsym hSA hAS]

end ExtensionTheory

end BoundaryTriple

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-! #### 1. Finite-dimensional splitting witness on `EuclideanSpace ℂ (Fin 2)` -/

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)`: there exists a self-adjoint linear
relation `Θ` with nontrivial domain `Θ.dom ≠ ⊥`, nontrivial multivalued part `Θ.mul ≠ ⊥`, and
nonzero self-adjoint operator part `Θ.op hΘ ≠ 0`, realizing the orthogonal splitting
`Θ = gr(Θ.op) ⊕ ({0} × Θ.mul)`. -/
private theorem exists_selfAdjoint_linearRelation_splitting_euclideanSpace :
    ∃ (Θ : LinearRelation (EuclideanSpace ℂ (Fin 2))) (hΘ : Θ.IsSelfAdjoint),
      Θ.IsClosed ∧
      Θ.dom ≠ ⊥ ∧
      Θ.dom ≠ ⊤ ∧
      Θ.mul ≠ ⊥ ∧
      Θ.op hΘ ≠ 0 ∧
      _root_.IsSelfAdjoint (Θ.op hΘ) := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : E₂ ↦ v 0) h
    simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : E₂ ↦ v 1) h
    simp [e₁] at h1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, _root_.map_zero]
  have he₀_norm : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have he₁_norm : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have hdecomp : ∀ u : E₂, u = u 0 • e₀ + u 1 • e₁ := fun u ↦ by
    apply PiLp.ext
    intro i
    change u i = (u 0 • e₀ + u 1 • e₁) i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · simp [e₀, e₁]
    · simp [e₀, e₁]
  let Θ : LinearRelation E₂ :=
    ⟨Submodule.span ℂ ({(e₀, (3 : ℂ) • e₀), ((0 : E₂), e₁)} : Set (E₂ × E₂))⟩
  have hg₁ : (e₀, (3 : ℂ) • e₀) ∈ Θ := Submodule.subset_span (by simp)
  have hg₂ : ((0 : E₂), e₁) ∈ Θ := Submodule.subset_span (by simp)
  have hsym : Θ.IsSymmetric := by
    rw [LinearRelation.isSymmetric_iff]
    intro p hp q hq
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hp
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hq
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofNat, he₀_norm, h01, h10, mul_one, mul_zero,
      add_zero]
    ring
  have hΘ : Θ.IsSelfAdjoint := by
    rw [LinearRelation.isSelfAdjoint_def]
    refine le_antisymm hsym fun ⟨u, v⟩ huv ↦ ?_
    rw [LinearRelation.mem_adjoint_iff] at huv
    have hu1 : u 1 = 0 := by
      have h := huv _ hg₂
      rw [inner_zero_right, EuclideanSpace.inner_single_right] at h
      simpa only [one_mul, map_eq_zero] using h
    have hv0 : v 0 = 3 * u 0 := by
      have h := huv _ hg₁
      rw [inner_smul_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right] at h
      have hconj := congrArg (starRingEnd ℂ) h
      simp only [map_mul, Complex.conj_ofNat, Complex.conj_conj, one_mul] at hconj
      exact hconj.symm
    have heq : (u, v) = u 0 • (e₀, (3 : ℂ) • e₀) + v 1 • ((0 : E₂), e₁) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      ext1
      · have hu := hdecomp u
        rw [hu1, zero_smul, add_zero] at hu
        exact hu
      · conv_lhs => rw [hdecomp v, hv0, mul_smul]
        rw [smul_comm (u 0) (3 : ℂ) e₀]
    rw [heq]
    exact Θ.toSubmodule.add_mem (Θ.toSubmodule.smul_mem _ hg₁) (Θ.toSubmodule.smul_mem _ hg₂)
  have hdom_ne_bot : Θ.dom ≠ ⊥ := fun h ↦ by
    have hmem : e₀ ∈ Θ.dom := (LinearRelation.mem_dom_iff Θ e₀).mpr ⟨(3 : ℂ) • e₀, hg₁⟩
    rw [h, Submodule.mem_bot] at hmem
    exact he₀_ne hmem
  have hmul_ne_bot : Θ.mul ≠ ⊥ := fun h ↦ by
    have hmem : e₁ ∈ Θ.mul := (LinearRelation.mem_mul_iff Θ e₁).mpr hg₂
    rw [h, Submodule.mem_bot] at hmem
    exact he₁_ne hmem
  have hdom_ne_top : Θ.dom ≠ ⊤ := fun h ↦ by
    have he₁_dom : e₁ ∈ Θ.dom := h.symm ▸ trivial
    have hmem : e₁ ∈ Θ.mul := (LinearRelation.mem_mul_iff Θ e₁).mpr hg₂
    rw [hΘ.mul_eq_dom_orthogonal] at hmem
    have hzero : ⟪e₁, e₁⟫_ℂ = 0 := (Submodule.mem_orthogonal _ e₁).mp hmem e₁ he₁_dom
    rw [he₁_norm] at hzero
    exact one_ne_zero hzero
  have he₀_dom : e₀ ∈ Θ.dom := (LinearRelation.mem_dom_iff Θ e₀).mpr ⟨(3 : ℂ) • e₀, hg₁⟩
  have hop_apply : Θ.op hΘ ⟨e₀, he₀_dom⟩ = (3 : ℂ) • ⟨e₀, he₀_dom⟩ :=
    Θ.op_eq_of_mem hΘ (x := ⟨e₀, he₀_dom⟩) (z := (3 : ℂ) • ⟨e₀, he₀_dom⟩) hg₁
  have hop_ne : Θ.op hΘ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Θ.dom →ₗ[ℂ] Θ.dom ↦ (f ⟨e₀, he₀_dom⟩ : E₂)) h
    rw [hop_apply] at h0
    simp only [LinearMap.zero_apply, Submodule.coe_zero, Submodule.coe_smul] at h0
    have h3 : ((3 : ℂ) • e₀) 0 = 0 := congrArg (fun v : E₂ ↦ v 0) h0
    change (3 : ℂ) * e₀ 0 = 0 at h3
    rw [show e₀ 0 = 1 by simp [e₀], mul_one] at h3
    norm_num at h3
  exact ⟨Θ, hΘ, Θ.isClosed_of_finiteDimensional, hdom_ne_bot, hdom_ne_top, hmul_ne_bot,
    hop_ne, Θ.isSelfAdjoint_op hΘ⟩

/-! #### 2. Finite-dimensional `BoundaryTriple` witness and obstruction -/

/-- On a finite-dimensional complex Hilbert space `H`, any boundary triple for a symmetric
operator `S` must have a subsingleton boundary space `G`. -/
theorem subsingleton_of_boundaryTriple_finiteDimensional {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {S : H →ₗ.[ℂ] H} (hsym : S.IsFormalAdjoint S) (bt : BoundaryTriple S G) :
    Subsingleton G := by
  have hgreen0 : ∀ f g : S†.domain, ⟪bt.Γ₁ f, bt.Γ₀ g⟫_ℂ - ⟪bt.Γ₀ f, bt.Γ₁ g⟫_ℂ = 0 := by
    intro f g
    rw [← bt.green f g]
    by_cases hd : Dense (S.domain : Set H)
    · have htop : S.domain = ⊤ := by
        rw [← S.domain.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
        exact Submodule.dense_iff_topologicalClosure_eq_top.mp hd
      have hdom_eq : S.domain = S†.domain :=
        htop.trans (top_le_iff.mp (htop ▸ (hsym.le_adjoint hd).1)).symm
      have hS_sa : IsSelfAdjoint S := by
        rw [LinearPMap.isSelfAdjoint_def]
        exact (eq_of_le_of_domain_eq (hsym.le_adjoint hd) hdom_eq).symm
      have hadj_le : S† ≤ S := le_of_eq (LinearPMap.isSelfAdjoint_def.mp hS_sa)
      rw [hS_sa.isFormalAdjoint.mono hadj_le hadj_le f g, sub_self]
    · rw [adjoint_apply_of_not_dense hd f, adjoint_apply_of_not_dense hd g,
        inner_zero_left, inner_zero_right, sub_self]
  refine ⟨fun x y ↦ ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨f, hf⟩ := bt.surjective (0, x - y)
  obtain ⟨g, hg⟩ := bt.surjective (x - y, 0)
  have h := hgreen0 f g
  rw [(Prod.mk.inj hf).1, (Prod.mk.inj hf).2, (Prod.mk.inj hg).1, (Prod.mk.inj hg).2,
    inner_zero_left, sub_zero, inner_self_eq_zero] at h
  exact h

/-- Concrete `BoundaryTriple` witness on `EuclideanSpace ℂ (Fin 2)` for `S = 0` with
`G = EuclideanSpace ℂ (Fin 0)`, verifying all hypotheses and conclusions of the boundary-triple
parametrization theorem. -/
private theorem exists_boundaryTriple_euclideanSpace :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (bt : BoundaryTriple S (EuclideanSpace ℂ (Fin 0))),
      Dense (S.domain : Set (EuclideanSpace ℂ (Fin 2))) ∧
      S.IsClosed ∧
      S.IsFormalAdjoint S ∧
      (∀ Θ : LinearRelation (EuclideanSpace ℂ (Fin 0)), IsSelfAdjoint (bt.extension Θ)) := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let G₀ := EuclideanSpace ℂ (Fin 0)
  let S : E₂ →ₗ.[ℂ] E₂ := 0
  have hd : Dense (S.domain : Set E₂) := isSelfAdjoint_zero.dense_domain
  have hcl : S.IsClosed := isSelfAdjoint_zero.isClosed
  have hsym : S.IsFormalAdjoint S := isSelfAdjoint_zero.isFormalAdjoint
  have hadj_le : S† ≤ S := le_of_eq (LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_zero)
  let bt : BoundaryTriple S G₀ :=
    { Γ₀ := 0
      Γ₁ := 0
      green := fun f g ↦ by
        simp only [LinearMap.zero_apply, inner_zero_left, sub_self]
        rw [hsym.mono hadj_le hadj_le f g, sub_self]
      surjective := fun ⟨x, y⟩ ↦ ⟨0, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩ }
  refine ⟨S, bt, hd, hcl, hsym, fun Θ ↦ ?_⟩
  rw [bt.isSelfAdjoint_extension_iff hd hsym Θ, LinearRelation.isSelfAdjoint_def]
  exact LinearRelation.ext (Submodule.ext fun p ↦ by
    have hp : p = 0 := Subsingleton.elim p 0
    rw [hp]
    exact ⟨fun _ ↦ Θ.adjoint.toSubmodule.zero_mem, fun _ ↦ Θ.toSubmodule.zero_mem⟩)

/-! #### 3. Genuine non-self-adjoint `(1, 1)` witness on `ℓ²(ℕ)` with `G = ℂ` -/

section L2BoundaryTripleWitness

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_inv_nat_succ_sq : Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    (@Real.summable_nat_pow_inv 2).mpr (by norm_num)
  exact ((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr h1).congr
    fun _ ↦ by simp

private def diagDom : Submodule ℂ SeqHilbert where
  carrier := { x : SeqHilbert | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2 }
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : SeqHilbert) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, mul_zero] using
      (zero_mem_ℓp' (E := fun _ : ℕ ↦ ℂ) (p := 2))
  add_mem' {x y} hx hy := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
    convert hx.add hy using 1
    ext n; simp [mul_add]
  smul_mem' c {x} hx := by
    change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
    convert hx.const_smul c using 1
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private def diagOp : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := diagDom
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (x.1 + y.1) n =
          ((n + 1 : ℕ) : ℂ) * x.1 n + ((n + 1 : ℕ) : ℂ) * y.1 n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n + 1 : ℕ) : ℂ) * (c • x.1) n = c * (((n + 1 : ℕ) : ℂ) * x.1 n)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }

private lemma diagOp_apply_coord (x : diagOp.domain) (n : ℕ) :
    diagOp x n = ((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n := rfl

private lemma diagOp_isFormalAdjoint : diagOp.IsFormalAdjoint diagOp := fun x y ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [diagOp_apply_coord, RCLike.inner_apply, map_mul, Complex.conj_natCast]; ring

private def diagOpInv (v : SeqHilbert) : SeqHilbert :=
  ⟨fun n : ℕ ↦ (v n : ℂ) / ((n + 1 : ℕ) : ℂ),
    Memℓp.mono' (g := ⇑v) v.2 fun n ↦ by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))⟩

private lemma diagOpInv_mem_diagDom (v : SeqHilbert) : diagOpInv v ∈ diagOp.domain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) 2
  have hEq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (v n / ((n + 1 : ℕ) : ℂ))) = ⇑v :=
    funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [hEq]; exact v.2

private lemma diagOp_diagOpInv (v : SeqHilbert) :
    diagOp ⟨diagOpInv v, diagOpInv_mem_diagDom v⟩ = v :=
  lp.ext <| funext fun n ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

private lemma inner_diagOpInv (u v : SeqHilbert) :
    ⟪diagOpInv u, v⟫_ℂ = ⟪u, diagOpInv v⟫_ℂ := by
  have h := diagOp_isFormalAdjoint ⟨diagOpInv u, diagOpInv_mem_diagDom u⟩
    ⟨diagOpInv v, diagOpInv_mem_diagDom v⟩
  simpa only [diagOp_diagOpInv] using h.symm

private lemma diagOp_dense : Dense (diagOp.domain : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  refine lp.ext (funext fun n ↦ ?_)
  have hen_mem : Memℓp (fun k : ℕ ↦ if k = n then (1 : ℂ) else 0) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hEq : (fun k : ℕ ↦ ‖if k = n then (1 : ℂ) else 0‖ ^ (2 : ENNReal).toReal) =
        fun k : ℕ ↦ if k = n then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hEq]
    exact (hasSum_ite_eq n (1 : ℝ)).summable
  let en : SeqHilbert := ⟨fun k : ℕ ↦ if k = n then (1 : ℂ) else 0, hen_mem⟩
  have hn : en ∈ diagOp.domain := by
    change Memℓp (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * en k) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hEq : (fun k : ℕ ↦ ‖((k + 1 : ℕ) : ℂ) * en k‖ ^ (2 : ENNReal).toReal) =
        fun k : ℕ ↦ if k = n then ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) else 0 := by
      ext k; by_cases hk : k = n
      · subst hk
        simp only [en, ite_true, mul_one, ENNReal.toReal_ofNat, Real.rpow_two,
          Complex.norm_natCast]
      · simp [en, hk]
    rw [hEq]
    exact (hasSum_ite_eq n (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))).summable
  have h0 : ⟪en, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).mp hy en hn
  rw [lp.inner_eq_tsum] at h0
  have hterm : (fun k : ℕ ↦ ⟪en k, y k⟫_ℂ) = fun k : ℕ ↦ if k = n then y n else 0 := by
    ext k; by_cases hk : k = n <;> simp [en, hk]
  rw [hterm, tsum_ite_eq] at h0
  exact h0

private lemma diagOp_isClosed : diagOp.IsClosed := by
  have hle : diagOp† ≤ diagOp := by
    have hdom : diagOp†.domain ≤ diagOp.domain := fun y hy ↦ by
      let z := diagOpInv (diagOp† ⟨y, hy⟩)
      have hz_eq : z = y := by
        refine ext_inner_right ℂ fun v ↦ ?_
        have h1 : ⟪z, v⟫_ℂ = ⟪diagOp† ⟨y, hy⟩, diagOpInv v⟫_ℂ := inner_diagOpInv _ v
        have h2 : ⟪diagOp† ⟨y, hy⟩, diagOpInv v⟫_ℂ = ⟪y, v⟫_ℂ := by
          have h := (adjoint_isFormalAdjoint diagOp_dense) ⟨y, hy⟩
            ⟨diagOpInv v, diagOpInv_mem_diagDom v⟩
          simpa only [diagOp_diagOpInv] using h
        rw [h1, h2]
      exact hz_eq ▸ diagOpInv_mem_diagDom _
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    have h1 := diagOp_isFormalAdjoint.le_adjoint diagOp_dense
    exact (h1.2 (x := y) (y := x) hxy.symm).symm
  have hsa : IsSelfAdjoint diagOp :=
    le_antisymm hle (diagOp_isFormalAdjoint.le_adjoint diagOp_dense)
  exact hsa.isClosed

private def w₀ : SeqHilbert :=
  ⟨fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ), by
    change Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact summable_inv_nat_succ_sq.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one, Complex.norm_natCast]⟩

private lemma w₀_ne_zero : w₀ ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : SeqHilbert ↦ x 0) h
  change (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) = 0 at h0
  norm_num at h0

private lemma smul_w₀_not_mem_diagDom {c : ℂ} (hc : c ≠ 0) : c • w₀ ∉ diagOp.domain := by
  intro hmem
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (c • w₀) n‖ ^ 2)
      Filter.atTop (nhds 0) :=
    (by simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem :
      Summable _).tendsto_atTop_zero
  have hconst : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) * (c • w₀) n‖ ^ 2 = ‖c‖ ^ 2 := fun n ↦ by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hw : (c • w₀) n = c * (1 / ((n + 1 : ℕ) : ℂ)) := rfl
    rw [hw, ← mul_assoc, mul_comm ((n + 1 : ℕ) : ℂ) c, mul_assoc,
      mul_one_div_cancel hne, mul_one]
  simp_rw [hconst] at htend
  exact hc (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds htend)))

private def restrictedDom1 : Submodule ℂ SeqHilbert where
  carrier := { x : SeqHilbert | ∃ hx : x ∈ diagOp.domain, ⟪w₀, diagOp ⟨x, hx⟩⟫_ℂ = 0 }
  zero_mem' := ⟨diagOp.domain.zero_mem, by
    change ⟪w₀, diagOp (0 : diagOp.domain)⟫_ℂ = 0
    rw [LinearPMap.map_zero, inner_zero_right]⟩
  add_mem' {x y} := fun ⟨hx, hx0⟩ ⟨hy, hy0⟩ ↦ ⟨diagOp.domain.add_mem hx hy, by
    change ⟪w₀, diagOp (⟨x, hx⟩ + ⟨y, hy⟩)⟫_ℂ = 0
    rw [LinearPMap.map_add, inner_add_right, hx0, hy0, add_zero]⟩
  smul_mem' c {x} := fun ⟨hx, hx0⟩ ↦ ⟨diagOp.domain.smul_mem c hx, by
    change ⟪w₀, diagOp (c • ⟨x, hx⟩)⟫_ℂ = 0
    rw [LinearPMap.map_smul, inner_smul_right, hx0, mul_zero]⟩

private def symOp1 : SeqHilbert →ₗ.[ℂ] SeqHilbert :=
  diagOp.domRestrict restrictedDom1

private lemma symOp1_domain : symOp1.domain = restrictedDom1 := by
  rw [symOp1, domRestrict_domain, inf_eq_left]
  exact fun _ hx ↦ hx.1

private lemma symOp1_le_diagOp : symOp1 ≤ diagOp := domRestrict_le

private lemma symOp1_apply (x : symOp1.domain) :
    symOp1 x = diagOp ⟨(x : SeqHilbert), symOp1_le_diagOp.1 x.2⟩ :=
  domRestrict_apply rfl

private lemma symOp1_isFormalAdjoint : symOp1.IsFormalAdjoint symOp1 :=
  diagOp_isFormalAdjoint.mono symOp1_le_diagOp symOp1_le_diagOp

private lemma symOp1_isClosed : symOp1.IsClosed := by
  have hgraph : (symOp1.graph : Set (SeqHilbert × SeqHilbert)) =
      (diagOp.graph : Set (SeqHilbert × SeqHilbert)) ∩
        ((fun p : SeqHilbert × SeqHilbert ↦ ⟪w₀, p.2⟫_ℂ) ⁻¹' {0}) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      have hu1 : (u : SeqHilbert) ∈ diagOp.domain := symOp1_le_diagOp.1 u.2
      have hu2 : (u : SeqHilbert) ∈ restrictedDom1 := symOp1_domain ▸ u.2
      refine ⟨⟨⟨(u : SeqHilbert), hu1⟩, rfl, (symOp1_apply u).symm⟩, ?_⟩
      have h_eq : diagOp ⟨(u : SeqHilbert), hu1⟩ = diagOp ⟨(u : SeqHilbert), hu2.1⟩ := rfl
      rw [symOp1_apply u, h_eq]
      exact hu2.2
    · rintro ⟨⟨u, rfl, rfl⟩, h0⟩
      have hu_sym : (u : SeqHilbert) ∈ symOp1.domain := by
        rw [symOp1_domain]; exact ⟨u.2, h0⟩
      exact ⟨⟨(u : SeqHilbert), hu_sym⟩, rfl, symOp1_apply ⟨(u : SeqHilbert), hu_sym⟩⟩
  rw [LinearPMap.IsClosed, hgraph]
  exact diagOp_isClosed.inter (isClosed_singleton.preimage (continuous_const.inner continuous_snd))

private lemma span_w₀_hasOrthogonalProjection :
    (Submodule.span ℂ ({w₀} : Set SeqHilbert)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({w₀} : Set SeqHilbert)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hcl : _root_.IsClosed ((Submodule.span ℂ ({w₀} : Set SeqHilbert)) : Set SeqHilbert) :=
    Submodule.isClosed_of_finiteDimensional _
  let _ : CompleteSpace (Submodule.span ℂ ({w₀} : Set SeqHilbert)) := hcl.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma symOp1_dense : Dense (symOp1.domain : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  let z := diagOpInv y
  have hz_orth : z ∈ (Submodule.span ℂ ({w₀} : Set SeqHilbert))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv0 : ⟪w₀, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (Set.mem_singleton w₀))
    have hrv_dom : diagOpInv v ∈ symOp1.domain := by
      rw [symOp1_domain]
      exact ⟨diagOpInv_mem_diagDom v, by simpa only [diagOp_diagOpInv] using hv0⟩
    have hyrv : ⟪y, diagOpInv v⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ y).mp hy _ hrv_dom
    rw [← inner_diagOpInv y v] at hyrv
    rw [← inner_conj_symm, hyrv, _root_.map_zero]
  let _ := span_w₀_hasOrthogonalProjection
  rw [Submodule.orthogonal_orthogonal] at hz_orth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_orth
  have hc0 : c = 0 := by
    by_contra hne
    exact smul_w₀_not_mem_diagDom hne (hc ▸ diagOpInv_mem_diagDom y)
  have hz0 : z = 0 := by rw [← hc, hc0, zero_smul]
  have hy_eq : y = diagOp ⟨z, diagOpInv_mem_diagDom y⟩ := (diagOp_diagOpInv y).symm
  rw [hy_eq]
  have hz_sub : (⟨z, diagOpInv_mem_diagDom y⟩ : diagOp.domain) = 0 := Subtype.ext hz0
  rw [hz_sub, LinearPMap.map_zero]

private def maxDom1 : Submodule ℂ SeqHilbert :=
  diagOp.domain ⊔ Submodule.span ℂ ({w₀} : Set SeqHilbert)

private lemma existsUnique_split_maxDom1 (f : maxDom1) :
    ∃! p : diagOp.domain × ℂ, (f : SeqHilbert) = (p.1 : SeqHilbert) + p.2 • w₀ := by
  obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp f.2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨(⟨x, hx⟩, c), hxz.symm, ?_⟩
  rintro ⟨y, d⟩ hyd
  have hsub : (d - c) • w₀ = (x : SeqHilbert) - (y : SeqHilbert) := by
    have hxy : (y : SeqHilbert) + d • w₀ = x + c • w₀ := by rw [← hyd, hxz]
    calc (d - c) • w₀ = d • w₀ - c • w₀ := sub_smul d c w₀
      _ = ((y : SeqHilbert) + d • w₀) - (y : SeqHilbert) - c • w₀ := by abel
      _ = (x + c • w₀) - (y : SeqHilbert) - c • w₀ := by rw [hxy]
      _ = x - (y : SeqHilbert) := by abel
  have hdc : d - c = 0 := by
    by_contra hne
    exact smul_w₀_not_mem_diagDom hne (hsub ▸ diagOp.domain.sub_mem hx y.2)
  have hd_eq : d = c := sub_eq_zero.mp hdc
  have hy_eq : (y : SeqHilbert) = x := by
    have h0 := hsub
    rw [hdc, zero_smul] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  exact Prod.ext (Subtype.ext hy_eq) hd_eq

private lemma mem_symOp1_adjoint_iff (f : SeqHilbert) :
    f ∈ symOp1†.domain ↔ f ∈ maxDom1 := by
  constructor
  · intro hf
    let g : SeqHilbert := symOp1† ⟨f, hf⟩
    let z : SeqHilbert := diagOpInv g
    have horth : f - z ∈ (Submodule.span ℂ ({w₀} : Set SeqHilbert))ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hv0 : ⟪w₀, v⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ v).mp hv w₀ (Submodule.subset_span (Set.mem_singleton w₀))
      have hrv_dom : diagOpInv v ∈ symOp1.domain := by
        rw [symOp1_domain]
        exact ⟨diagOpInv_mem_diagDom v, by simpa only [diagOp_diagOpInv] using hv0⟩
      have hadj : ⟪g, diagOpInv v⟫_ℂ = ⟪f, symOp1 ⟨diagOpInv v, hrv_dom⟩⟫_ℂ :=
        (adjoint_isFormalAdjoint symOp1_dense) ⟨f, hf⟩ ⟨diagOpInv v, hrv_dom⟩
      have hsym_val : symOp1 ⟨diagOpInv v, hrv_dom⟩ = v := by
        rw [symOp1_apply, diagOp_diagOpInv]
      rw [hsym_val, ← inner_diagOpInv g v] at hadj
      rw [← inner_conj_symm, inner_sub_left, hadj, sub_self, _root_.map_zero]
    let _ := span_w₀_hasOrthogonalProjection
    rw [Submodule.orthogonal_orthogonal] at horth
    have hsplit : f = z + (f - z) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup (diagOpInv_mem_diagDom g) horth
  · intro hf
    obtain ⟨p, hp, _⟩ := existsUnique_split_maxDom1 ⟨f, hf⟩
    refine mem_adjoint_domain_of_exists f ⟨diagOp p.1, fun x ↦ ?_⟩
    have hx_res : (x : SeqHilbert) ∈ restrictedDom1 := by rw [← symOp1_domain]; exact x.2
    have h0 : ⟪w₀, diagOp ⟨(x : SeqHilbert), symOp1_le_diagOp.1 x.2⟩⟫_ℂ = 0 := hx_res.2
    have hhp : f = (p.1 : SeqHilbert) + p.2 • w₀ := hp
    rw [symOp1_apply, hhp, inner_add_left, inner_smul_left, h0, mul_zero, add_zero]
    exact diagOp_isFormalAdjoint p.1 ⟨(x : SeqHilbert), symOp1_le_diagOp.1 x.2⟩

private lemma symOp1_adjoint_apply_split (f : symOp1†.domain) (f₀ : diagOp.domain) (c : ℂ)
    (hf : (f : SeqHilbert) = (f₀ : SeqHilbert) + c • w₀) :
    symOp1† f = diagOp f₀ := by
  refine adjoint_apply_eq symOp1_dense f fun x ↦ ?_
  have hx_res : (x : SeqHilbert) ∈ restrictedDom1 := by rw [← symOp1_domain]; exact x.2
  rw [symOp1_apply, hf, inner_add_left, inner_smul_left, hx_res.2, mul_zero, add_zero]
  exact diagOp_isFormalAdjoint f₀ ⟨(x : SeqHilbert), symOp1_le_diagOp.1 x.2⟩

/-- Genuine infinite-dimensional non-vacuity witness on `ℓ²(ℕ)`: there exists a densely defined,
closed, symmetric, non-self-adjoint operator `S` on `ℓ²(ℕ)` together with an explicit
`BoundaryTriple S ℂ` (boundary space `G = ℂ`) and a proper self-adjoint extension
`bt.extension Θ` strictly between `S` and `S†`. -/
private theorem exists_boundaryTriple_l2 :
    ∃ (S : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (bt : BoundaryTriple S ℂ)
      (Θ : LinearRelation ℂ),
      Dense (S.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      S.IsClosed ∧
      S.IsFormalAdjoint S ∧
      ¬ IsSelfAdjoint S ∧
      IsSelfAdjoint (bt.extension Θ) ∧
      S < bt.extension Θ ∧
      bt.extension Θ < S† := by
  let splitFun (f : symOp1†.domain) :=
    (existsUnique_split_maxDom1 ⟨(f : SeqHilbert), (mem_symOp1_adjoint_iff f.1).mp f.2⟩).choose
  have hsplit (f : symOp1†.domain) :
      (f : SeqHilbert) = ((splitFun f).1 : SeqHilbert) + (splitFun f).2 • w₀ :=
    (existsUnique_split_maxDom1
      ⟨(f : SeqHilbert), (mem_symOp1_adjoint_iff f.1).mp f.2⟩).choose_spec.1
  have hsplit_eq (f : symOp1†.domain) (p : diagOp.domain × ℂ)
      (hp : (f : SeqHilbert) = (p.1 : SeqHilbert) + p.2 • w₀) : p = splitFun f := by
    have hmem : (f : SeqHilbert) ∈ maxDom1 := (mem_symOp1_adjoint_iff f.1).mp f.2
    have hp1 : (⟨(f : SeqHilbert), hmem⟩ : maxDom1).1 = (p.1 : SeqHilbert) + p.2 • w₀ := hp
    have hp2 : (⟨(f : SeqHilbert), hmem⟩ : maxDom1).1 =
        ((splitFun f).1 : SeqHilbert) + (splitFun f).2 • w₀ := hsplit f
    exact (existsUnique_split_maxDom1 ⟨(f : SeqHilbert), hmem⟩).unique hp1 hp2
  let Γ₀ : symOp1†.domain →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (splitFun f).2
      map_add' := fun f g ↦ by
        have hsum : ((f + g : symOp1†.domain) : SeqHilbert) =
            (((splitFun f).1 + (splitFun g).1 : diagOp.domain) : SeqHilbert) +
              ((splitFun f).2 + (splitFun g).2) • w₀ := by
          rw [Submodule.coe_add, hsplit f, hsplit g, Submodule.coe_add, add_smul]
          abel
        exact (congrArg Prod.snd
          (hsplit_eq (f + g) ((splitFun f).1 + (splitFun g).1, (splitFun f).2 + (splitFun g).2)
            hsum)).symm
      map_smul' := fun a f ↦ by
        have hsmul : ((a • f : symOp1†.domain) : SeqHilbert) =
            ((a • (splitFun f).1 : diagOp.domain) : SeqHilbert) +
              (a * (splitFun f).2) • w₀ := by
          rw [Submodule.coe_smul, hsplit f, smul_add, Submodule.coe_smul, smul_smul]
        exact (congrArg Prod.snd
          (hsplit_eq (a • f) (a • (splitFun f).1, a * (splitFun f).2) hsmul)).symm }
  let Γ₁ : symOp1†.domain →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ⟪w₀, symOp1† f⟫_ℂ
      map_add' := fun f g ↦ by rw [LinearPMap.map_add, inner_add_right]
      map_smul' := fun a f ↦ by
        rw [LinearPMap.map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  let bt : BoundaryTriple symOp1 ℂ :=
    { Γ₀ := Γ₀
      Γ₁ := Γ₁
      green := fun f g ↦ by
        have hf := symOp1_adjoint_apply_split f (splitFun f).1 (splitFun f).2 (hsplit f)
        have hg := symOp1_adjoint_apply_split g (splitFun g).1 (splitFun g).2 (hsplit g)
        have hsym := diagOp_isFormalAdjoint (splitFun f).1 (splitFun g).1
        have hfg : ⟪symOp1† f, (g : SeqHilbert)⟫_ℂ - ⟪(f : SeqHilbert), symOp1† g⟫_ℂ =
            (splitFun g).2 * ⟪diagOp (splitFun f).1, w₀⟫_ℂ -
              conj (splitFun f).2 * ⟪w₀, diagOp (splitFun g).1⟫_ℂ := by
          conv_lhs => rw [hf, hg, hsplit f, hsplit g]
          rw [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, hsym]
          ring
        have hbound : ⟪Γ₁ f, Γ₀ g⟫_ℂ - ⟪Γ₀ f, Γ₁ g⟫_ℂ =
            (splitFun g).2 * ⟪diagOp (splitFun f).1, w₀⟫_ℂ -
              conj (splitFun f).2 * ⟪w₀, diagOp (splitFun g).1⟫_ℂ := by
          rw [RCLike.inner_apply, RCLike.inner_apply]
          simp only [Γ₀, Γ₁, LinearMap.coe_mk, AddHom.coe_mk, starRingEnd_apply]
          rw [hf, hg, ← inner_conj_symm (diagOp (splitFun f).1) w₀]
          simp only [Complex.star_def]
          ring
        exact hfg.trans hbound.symm
      surjective := fun ⟨a, b⟩ ↦ by
        have hwnorm : ⟪w₀, w₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr w₀_ne_zero
        let y : SeqHilbert := (b / ⟪w₀, w₀⟫_ℂ) • w₀
        let f₀ : diagOp.domain := ⟨diagOpInv y, diagOpInv_mem_diagDom y⟩
        have hf_max : (f₀ : SeqHilbert) + a • w₀ ∈ maxDom1 :=
          Submodule.add_mem_sup f₀.2 (Submodule.smul_mem _ a (Submodule.subset_span rfl))
        let f : symOp1†.domain :=
          ⟨(f₀ : SeqHilbert) + a • w₀, (mem_symOp1_adjoint_iff _).mpr hf_max⟩
        have hfa : Γ₀ f = a := (congrArg Prod.snd (hsplit_eq f (f₀, a) rfl)).symm
        have hfb : Γ₁ f = b := by
          change ⟪w₀, symOp1† f⟫_ℂ = b
          rw [symOp1_adjoint_apply_split f f₀ a rfl, diagOp_diagOpInv, inner_smul_right,
            div_mul_cancel₀ _ hwnorm]
        exact ⟨f, Prod.ext hfa hfb⟩ }
  let Θ : LinearRelation ℂ := graphRelation (0 : ℂ →ₗ.[ℂ] ℂ)
  have hΘsa : Θ.IsSelfAdjoint :=
    (isSelfAdjoint_iff_graphRelation_isSelfAdjoint (0 : ℂ →ₗ.[ℂ] ℂ)).mp isSelfAdjoint_zero
  have hExt_sa : IsSelfAdjoint (bt.extension Θ) :=
    (bt.isSelfAdjoint_extension_iff symOp1_dense symOp1_isFormalAdjoint Θ).mpr hΘsa
  have hS_nsa : ¬ IsSelfAdjoint symOp1 := fun hsa ↦ by
    have hw_adj : w₀ ∈ symOp1†.domain :=
      (mem_symOp1_adjoint_iff w₀).mpr (Submodule.mem_sup_right (Submodule.subset_span rfl))
    rw [LinearPMap.isSelfAdjoint_def.mp hsa] at hw_adj
    exact smul_w₀_not_mem_diagDom one_ne_zero (by simpa using symOp1_le_diagOp.1 hw_adj)
  have hS_lt : symOp1 < bt.extension Θ :=
    lt_of_le_of_ne (bt.le_extension symOp1_dense symOp1_isFormalAdjoint Θ)
      fun heq ↦ hS_nsa (heq ▸ hExt_sa)
  have hExt_lt : bt.extension Θ < symOp1† :=
    lt_of_le_of_ne (bt.extension_le_adjoint Θ) fun heq ↦ by
      obtain ⟨g, hg⟩ := bt.surjective (0, 1)
      have hdom_eq : (bt.extension Θ).domain = symOp1†.domain := congrArg LinearPMap.domain heq
      have hg_ext : (g : SeqHilbert) ∈ (bt.extension Θ).domain := hdom_eq.symm ▸ g.2
      obtain ⟨hg', hmem_g⟩ := (bt.mem_extension_domain_iff Θ g.1).mp hg_ext
      obtain ⟨y, _, hy⟩ := (mem_graphRelation_iff (0 : ℂ →ₗ.[ℂ] ℂ) _).mp hmem_g
      dsimp only at hy
      have hΓ1_g : Γ₁ ⟨(g : SeqHilbert), hg'⟩ = Γ₁ g := rfl
      have h10 : (1 : ℂ) = 0 := by
        rw [← (Prod.mk.inj hg).2, ← hΓ1_g, ← hy, LinearPMap.zero_apply]
      exact one_ne_zero h10
  exact ⟨symOp1, bt, Θ, symOp1_dense, symOp1_isClosed, symOp1_isFormalAdjoint,
    hS_nsa, hExt_sa, hS_lt, hExt_lt⟩

end L2BoundaryTripleWitness

end Witnesses

end PaperLib.LinearPMap

end
