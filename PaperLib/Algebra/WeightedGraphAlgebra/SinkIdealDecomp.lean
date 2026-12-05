module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.MatrixDecomp
public import PaperLib.RingTheory.TwoSidedIdeal.Mul

/-!
# Matrix Decomposition of the Sink Ideal and Disjointness from No-Exit Cycles

This module formalizes the matrix decomposition of the sink ideal `sinkIdeal k V` (Abrams–Ara–Siles
Molina, *Leavitt Path Algebras*, Corollary 2.7.5(i) for sinks) and its orthogonal combination with
the no-exit cycle ideal `noExitCycleIdeal k V` in an arbitrary unweighted Leavitt path algebra
`Quiver.RowFiniteLeavittPathAlgebra k V` over any commutative ring `k`:

1. **Sink vertices and target paths (`namespace Quiver`)**:
   `sinkVertices`, `SinkVertex`, and `SinkTargetPath s` (directed paths ending at a sink `s.val`),
   with `sigmaEquivPath` identifying `SinkTargetPath s ≃ Σ u : V, Path u s.val` and automatic
   avoidance of `s.val` at all strictly earlier positions.
2. **Sink matrix decomposition (`sinkIdeal`, `sinkMatrixHom`, `sinkRep`, `sinkMatrixEquiv`)**:
   `sinkMatrixHom k V` embeds `Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k)`
   injectively (via the explicit `k`-algebra representation `sinkRep k s` on
   `SinkTargetPath s →₀ k`) onto `sinkIdeal k V`, giving `sinkMatrixEquiv`.
3. **Orthogonality and combined decomposition with `noExitCycleIdeal`**:
   prefix trichotomy between sink-target paths and no-exit-cycle target paths yields
   `mul_eq_zero_of_mem_sinkIdeal_of_mem_noExitCycleIdeal`,
   `mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal`,
   `disjoint_sinkIdeal_noExitCycleIdeal`, `sinkIdeal_mul_noExitCycleIdeal_eq_bot`,
   `noExitCycleIdeal_mul_sinkIdeal_eq_bot`, and the combined isomorphism
   `sinkOrNoExitCycleMatrixEquiv` onto `sinkOrNoExitCycleSubalgebra k V`.
4. **Concrete witnesses**:
   explicit evaluations on `EdgelessPUnit`, `WeightedRoseQuiver 1`, and
   `InfiniteEmitterTwoQuiver`.

## Main declarations

* `Quiver.sinkVertices`, `Quiver.SinkVertex`, `Quiver.SinkTargetPath`,
  `Quiver.SinkTargetPath.sigmaEquivPath`.
* `Quiver.RowFiniteLeavittPathAlgebra.sinkIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.evalSinkComponent`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkRep`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkRep_matrixHom_apply`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkMatrixHom_injective`,
  `Quiver.RowFiniteLeavittPathAlgebra.range_sinkMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkSubalgebra`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkMatrixEquiv`.
* `Quiver.RowFiniteLeavittPathAlgebra.mul_eq_zero_of_mem_sinkIdeal_of_mem_noExitCycleIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.disjoint_sinkIdeal_noExitCycleIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkIdeal_mul_noExitCycleIdeal_eq_bot`,
  `Quiver.RowFiniteLeavittPathAlgebra.noExitCycleIdeal_mul_sinkIdeal_eq_bot`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkOrNoExitCycleIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkOrNoExitCycleSubalgebra`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkOrNoExitCycleMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkOrNoExitCycleMatrixHom_injective`,
  `Quiver.RowFiniteLeavittPathAlgebra.range_sinkOrNoExitCycleMatrixHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkOrNoExitCycleMatrixEquiv`.
* `Quiver.RowFiniteLeavittPathAlgebra.sinkIdeal_edgelessPUnit`,
  `Quiver.RowFiniteLeavittPathAlgebra.sinkIdeal_weightedRoseOne`,
  `Quiver.RowFiniteLeavittPathAlgebra.witness_infiniteEmitterTwoQuiver`.
-/

public section

namespace Quiver

universe u v w

/-! ### 1. Sink vertices and sink-target paths -/

section SinkCombinatorics

variable {V : Type u} [Quiver.{v} V]

variable (V) in
/-- The set of sink vertices in `V` (vertices with no outgoing arrows). -/
def sinkVertices : Set V := {v : V | TauCeti.Quiver.IsSink v}

variable (V) in
/-- Definitional unfolding of `Quiver.sinkVertices`. -/
theorem sinkVertices_def : sinkVertices V = {v : V | TauCeti.Quiver.IsSink v} := by rfl

@[simp, grind =] theorem mem_sinkVertices_iff {v : V} :
    v ∈ sinkVertices V ↔ TauCeti.Quiver.IsSink v := by rfl

variable (V) in
/-- A bundled sink vertex of `V`. -/
structure SinkVertex : Type u where
  /-- The underlying vertex in `V`. -/
  val : V
  /-- Proof that `val` is a sink. -/
  isSink : TauCeti.Quiver.IsSink val

namespace SinkVertex

/-- Extensionality for `SinkVertex V`. -/
@[ext] theorem ext {s₁ s₂ : SinkVertex V} (h : s₁.val = s₂.val) : s₁ = s₂ := by
  cases s₁; cases s₂; cases h; rfl

/-- Equivalence between `SinkVertex V` and the subtype `↥(sinkVertices V)`. -/
def equivSubtype : SinkVertex V ≃ sinkVertices V where
  toFun s := ⟨s.val, s.isSink⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (s : SinkVertex V) :
    (equivSubtype s : V) = s.val := by rfl

@[simp, grind =] theorem equivSubtype_symm_apply (s : sinkVertices V) :
    (equivSubtype.symm s).val = s.1 := by rfl

/-- The underlying vertex map `SinkVertex.val` is injective. -/
theorem val_injective : Function.Injective (val : SinkVertex V → V) :=
  fun _ _ h ↦ ext h

end SinkVertex

/-- Directed paths in `V` terminating at the sink `s.val`. Because `s.val` has no outgoing
arrows, any such path automatically visits `s.val` only at its terminal endpoint. -/
structure SinkTargetPath (s : SinkVertex V) : Type (max u v) where
  /-- Source vertex of the path. -/
  source : V
  /-- Directed path from `source` to `s.val`. -/
  path : Path source s.val

namespace SinkTargetPath

/-- Extensionality for `SinkTargetPath s` using heterogeneous path equality. -/
@[ext] theorem ext_heq {s : SinkVertex V} {p q : SinkTargetPath s}
    (hs : p.source = q.source) (hp : p.path ≍ q.path) : p = q := by
  cases p; cases q; cases hs; cases eq_of_heq hp; rfl

/-- The trivial length-`0` target path at the sink `s.val`. -/
@[expose] def nil (s : SinkVertex V) : SinkTargetPath s := ⟨s.val, Path.nil⟩

@[simp, grind =] theorem nil_source (s : SinkVertex V) : (nil s).source = s.val := rfl

@[simp, grind =] theorem nil_path (s : SinkVertex V) : (nil s).path = Path.nil := rfl

/-- Prepending an arrow `e : a ⟶ p.source` onto a sink-target path `p : SinkTargetPath s`. -/
@[expose] def prepend {s : SinkVertex V} {a : V} {p : SinkTargetPath s} (e : a ⟶ p.source) :
    SinkTargetPath s where
  source := a
  path := e.toPath.comp p.path

@[simp, grind =] theorem prepend_source {s : SinkVertex V} {a : V} {p : SinkTargetPath s}
    (e : a ⟶ p.source) : (prepend e).source = a := rfl

@[simp, grind =] theorem prepend_path {s : SinkVertex V} {a : V} {p : SinkTargetPath s}
    (e : a ⟶ p.source) : (prepend e).path = e.toPath.comp p.path := rfl

/-- A vertex emitting an arrow cannot equal a sink `s.val`. -/
theorem source_ne_of_hom {s : SinkVertex V} {a b : V} (e : a ⟶ b) : a ≠ s.val := by
  rintro rfl
  exact (s.isSink.isEmpty_hom b).elim e

/-- Every positive-length sink-target path starts at a vertex distinct from `s.val`. -/
theorem source_ne_of_length_pos {s : SinkVertex V} {p : SinkTargetPath s}
    (hp : 0 < p.path.length) : p.source ≠ s.val := by
  obtain ⟨_, e, _, _⟩ := Path.exists_toPath_comp_of_length_pos hp
  exact source_ne_of_hom e

/-- Every sink-target path avoids `s.val` strictly prior to its terminal vertex. -/
theorem notMem_dropLast {s : SinkVertex V} (p : SinkTargetPath s) :
    s.val ∉ p.path.vertices.dropLast := by
  rcases p with ⟨src, qp⟩
  dsimp only
  cases qp with
  | nil => simp
  | cons q e =>
    intro hmem
    have hdl : (q.cons e).vertices.dropLast = q.vertices := by
      rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    rw [hdl] at hmem
    obtain ⟨_, q₂, _⟩ := q.exists_eq_comp_of_mem_vertices hmem
    exact source_ne_of_hom e (s.isSink.eq_of_path q₂).symm

/-- Any sink-target path of length `0` equals `nil s`. -/
theorem eq_nil_of_length_eq_zero {s : SinkVertex V} {p : SinkTargetPath s}
    (h : p.path.length = 0) : p = nil s := by
  have hs : p.source = s.val := Path.eq_of_length_zero p.path h
  rcases p with ⟨src, qp⟩
  dsimp only at hs h; subst hs
  obtain rfl := Path.eq_nil_of_length_zero qp h
  rfl

/-- Any sink-target path of positive length decomposes uniquely as a `prepend`. -/
theorem exists_prepend_of_length_pos {s : SinkVertex V} {p : SinkTargetPath s}
    (hp : 0 < p.path.length) :
    ∃ (q : SinkTargetPath s) (e : p.source ⟶ q.source), p = prepend e := by
  obtain ⟨z, e, r, hr⟩ := Path.exists_toPath_comp_of_length_pos hp
  exact ⟨⟨z, r⟩, e, ext_heq rfl (heq_of_eq hr)⟩

/-- Canonical bijection between `SinkTargetPath s` and `Σ u : V, Path u s.val`. -/
def sigmaEquivPath (s : SinkVertex V) : SinkTargetPath s ≃ Σ u : V, Path u s.val where
  toFun p := ⟨p.source, p.path⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem sigmaEquivPath_apply (s : SinkVertex V) (p : SinkTargetPath s) :
    sigmaEquivPath s p = ⟨p.source, p.path⟩ := by rfl

@[simp, grind =] theorem sigmaEquivPath_symm_apply (s : SinkVertex V)
    (x : Σ u : V, Path u s.val) :
    (sigmaEquivPath s).symm x = ⟨x.1, x.2⟩ := by rfl

end SinkTargetPath

end SinkCombinatorics

/-! ### 2. Sink ideal matrix decomposition -/

namespace RowFiniteLeavittPathAlgebra

section SinkMatrixDecomposition

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

variable (k V) in
/-- The two-sided ideal of `RowFiniteLeavittPathAlgebra k V` generated by all sink vertices. -/
noncomputable def sinkIdeal : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
  TwoSidedIdeal.span (vertex '' sinkVertices V)

variable (k V) in
/-- Definitional unfolding of `RowFiniteLeavittPathAlgebra.sinkIdeal`. -/
theorem sinkIdeal_def : sinkIdeal k V = TwoSidedIdeal.span (vertex '' sinkVertices V) := by rfl

variable (k V) in
/-- Every sink vertex belongs to `sinkIdeal k V`. -/
theorem vertex_mem_sinkIdeal {v : V} (hv : TauCeti.Quiver.IsSink v) :
    vertex (k := k) v ∈ sinkIdeal k V :=
  TwoSidedIdeal.subset_span ⟨v, hv, rfl⟩

/-- Every product `ghostPath q.path * realPath p.path` vanishes unless `(s₁, q) = (s₂, p)`, in
which case it equals `vertex s₁.val`. -/
theorem ghostPath_mul_realPath_sinkTargetPath_of_ne {s₁ s₂ : SinkVertex V}
    (q : SinkTargetPath s₁) (p : SinkTargetPath s₂)
    (h : (⟨s₁, q⟩ : Σ s, SinkTargetPath s) ≠ ⟨s₂, p⟩) :
    ghostPath (k := k) q.path * realPath p.path = 0 := by
  by_cases hs : q.source = p.source
  · rcases q with ⟨s_q, qp⟩; rcases p with ⟨s_p, pp⟩
    dsimp only at hs h; subst hs
    rcases ghostPath_mul_realPath_trichotomy (k := k) qp pp with ⟨r, rfl⟩ | ⟨r, rfl⟩ | h0
    · exfalso
      have hs12 : s₁ = s₂ := SinkVertex.val_injective (s₁.isSink.eq_of_path r)
      subst hs12
      obtain rfl := s₁.isSink.path_self_eq_nil r
      rw [Path.comp_nil] at h
      exact h rfl
    · exfalso
      have hs21 : s₂ = s₁ := SinkVertex.val_injective (s₂.isSink.eq_of_path r)
      subst hs21
      obtain rfl := s₂.isSink.path_self_eq_nil r
      rw [Path.comp_nil] at h
      exact h rfl
    · exact h0
  · exact ghostPath_mul_realPath_of_source_ne hs q.path p.path

/-- Additive evaluation of a single finitely supported sink matrix component in
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def evalSinkComponent (s : SinkVertex V)
    (A : Matrix.FinSuppMatrix (SinkTargetPath s) k) : RowFiniteLeavittPathAlgebra k V :=
  A.toFinsupp.sum fun pq r ↦ r • (realPath pq.1.path * ghostPath pq.2.path)

/-- Definitional unfolding of `evalSinkComponent`. -/
theorem evalSinkComponent_def (s : SinkVertex V)
    (A : Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    evalSinkComponent (k := k) s A =
      A.toFinsupp.sum fun pq r ↦ r • (realPath pq.1.path * ghostPath pq.2.path) := by rfl

@[simp] theorem evalSinkComponent_zero (s : SinkVertex V) :
    evalSinkComponent (k := k) s 0 = 0 := by
  simp [evalSinkComponent_def]

/-- `evalSinkComponent s` is additive. -/
theorem evalSinkComponent_add (s : SinkVertex V)
    (A B : Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    evalSinkComponent (k := k) s (A + B) =
      evalSinkComponent s A + evalSinkComponent s B := by
  simp only [evalSinkComponent_def, Matrix.FinSuppMatrix.toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _)

/-- `evalSinkComponent s` commutes with scalar multiplication. -/
theorem evalSinkComponent_smul (s : SinkVertex V) (c : k)
    (A : Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    evalSinkComponent (k := k) s (c • A) = c • evalSinkComponent s A := by
  simp only [evalSinkComponent_def, Matrix.FinSuppMatrix.toFinsupp_smul, Finsupp.sum,
    Finset.smul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := c) (g := A.toFinsupp))]
  · refine Finset.sum_congr rfl fun pq _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]
  · intro pq _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

@[simp, grind =] theorem evalSinkComponent_single (s : SinkVertex V)
    (p q : SinkTargetPath s) (r : k) :
    evalSinkComponent (k := k) s (Matrix.FinSuppMatrix.single p q r) =
      r • (realPath p.path * ghostPath q.path) := by
  simp [evalSinkComponent_def, Matrix.FinSuppMatrix.toFinsupp_single]

/-- `evalSinkComponent s` commutes with finite sums. -/
theorem evalSinkComponent_sum {ι : Type*} (s : SinkVertex V) (S : Finset ι)
    (F : ι → Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    evalSinkComponent (k := k) s (∑ i ∈ S, F i) = ∑ i ∈ S, evalSinkComponent s (F i) := by
  classical
  induction S using Finset.induction with
  | empty => exact evalSinkComponent_zero s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalSinkComponent_add, ih]

/-- `evalSinkComponent s` is multiplicative on `Matrix.FinSuppMatrix (SinkTargetPath s) k`. -/
theorem evalSinkComponent_mul (s : SinkVertex V)
    (A B : Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    evalSinkComponent (k := k) s (A * B) =
      evalSinkComponent s A * evalSinkComponent s B := by
  classical
  conv_lhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B]
  conv_rhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B]
  rw [Finset.sum_mul, evalSinkComponent_sum, evalSinkComponent_sum, evalSinkComponent_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum, evalSinkComponent_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq₂ _ ↦ ?_
  rw [evalSinkComponent_single, evalSinkComponent_single]
  by_cases h : pq₁.2 = pq₂.1
  · rw [← h, Matrix.FinSuppMatrix.single_mul_single_same, evalSinkComponent_single]
    rw [smul_mul_smul_comm, mul_assoc (realPath pq₁.1.path),
      ← mul_assoc (ghostPath pq₁.2.path), ghostPath_mul_realPath_self,
      ← mul_assoc (realPath pq₁.1.path), realPath_mul_vertex]
  · rw [Matrix.FinSuppMatrix.single_mul_single_of_ne h, evalSinkComponent_zero]
    have hne : (⟨s, pq₁.2⟩ : Σ s', SinkTargetPath s') ≠ ⟨s, pq₂.1⟩ := fun heq ↦
      h (eq_of_heq (Sigma.mk.inj heq).2)
    rw [smul_mul_smul_comm, mul_assoc (realPath pq₁.1.path),
      ← mul_assoc (ghostPath pq₁.2.path),
      ghostPath_mul_realPath_sinkTargetPath_of_ne pq₁.2 pq₂.1 hne,
      zero_mul, mul_zero, smul_zero]

private theorem evalSinkComponent_mul_of_ne {s₁ s₂ : SinkVertex V} (h : s₁ ≠ s₂)
    (A : Matrix.FinSuppMatrix (SinkTargetPath s₁) k)
    (B : Matrix.FinSuppMatrix (SinkTargetPath s₂) k) :
    evalSinkComponent (k := k) s₁ A * evalSinkComponent s₂ B = 0 := by
  rw [← Matrix.FinSuppMatrix.sum_single_eq A, ← Matrix.FinSuppMatrix.sum_single_eq B,
    evalSinkComponent_sum, evalSinkComponent_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
  rw [evalSinkComponent_single, evalSinkComponent_single]
  have hne : (⟨s₁, pq₁.2⟩ : Σ s, SinkTargetPath s) ≠ ⟨s₂, pq₂.1⟩ := fun heq ↦
    h (Sigma.mk.inj heq).1
  rw [smul_mul_smul_comm, mul_assoc (realPath pq₁.1.path),
    ← mul_assoc (ghostPath pq₁.2.path),
    ghostPath_mul_realPath_sinkTargetPath_of_ne pq₁.2 pq₂.1 hne,
    zero_mul, mul_zero, smul_zero]

variable (k V) in
/-- Canonical `k`-algebra homomorphism from `⨁_{s ∈ Υ₁} M_{Λ_s}(k)` into
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def sinkMatrixHom :
    Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) →ₙₐ[k]
      RowFiniteLeavittPathAlgebra k V where
  toFun x := ∑ s ∈ x.support, evalSinkComponent s (x.component s)
  map_zero' := by simp
  map_add' x y := by
    classical
    let G := x.support ∪ y.support
    have hsum : ∀ z : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k),
        z.support ⊆ G →
        (∑ s ∈ z.support, evalSinkComponent (k := k) s (z.component s)) =
          ∑ s ∈ G, evalSinkComponent s (z.component s) := fun z hz ↦
      Finset.sum_subset hz fun s _ hnot ↦ by
        rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
          evalSinkComponent_zero]
    have hxy : (x + y).support ⊆ G := fun s hs ↦ by
      rw [Finset.mem_union, Matrix.DirectSumFinSupp.mem_support_iff,
        Matrix.DirectSumFinSupp.mem_support_iff]
      by_contra h; push Not at h
      exact (Matrix.DirectSumFinSupp.mem_support_iff.mp hs)
        (by rw [Matrix.DirectSumFinSupp.component_add, h.1, h.2, add_zero])
    rw [hsum (x + y) hxy, hsum x Finset.subset_union_left, hsum y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.DirectSumFinSupp.component_add, evalSinkComponent_add]
  map_smul' r x := by
    classical
    have hr : (r • x).support ⊆ x.support := fun s hs ↦ by
      rw [Matrix.DirectSumFinSupp.mem_support_iff] at hs ⊢
      intro h0; exact hs (by rw [Matrix.DirectSumFinSupp.component_smul, h0, smul_zero])
    rw [Finset.sum_subset hr (fun s _ hnot ↦ by
      rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
        evalSinkComponent_zero])]
    change (∑ s ∈ x.support, evalSinkComponent s ((r • x).component s)) =
      r • ∑ s ∈ x.support, evalSinkComponent s (x.component s)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.DirectSumFinSupp.component_smul, evalSinkComponent_smul]
  map_mul' x y := by
    classical
    let G := x.support ∪ y.support
    have hsum : ∀ z : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k),
        z.support ⊆ G →
        (∑ s ∈ z.support, evalSinkComponent (k := k) s (z.component s)) =
          ∑ s ∈ G, evalSinkComponent s (z.component s) := fun z hz ↦
      Finset.sum_subset hz fun s _ hnot ↦ by
        rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
          evalSinkComponent_zero]
    rw [hsum (x * y) ((Matrix.DirectSumFinSupp.support_mul_subset_left x y).trans
        Finset.subset_union_left),
      hsum x Finset.subset_union_left, hsum y Finset.subset_union_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single s₁]
    · rw [Matrix.DirectSumFinSupp.component_mul, evalSinkComponent_mul]
    · intro s₂ _ hne; exact evalSinkComponent_mul_of_ne hne.symm _ _
    · intro hnot; exact False.elim (hnot hs₁)

/-- Definitional expansion of `sinkMatrixHom k V x`. -/
theorem sinkMatrixHom_apply
    (x : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k)) :
    sinkMatrixHom k V x = ∑ s ∈ x.support, evalSinkComponent s (x.component s) := by rfl

/-- Evaluating `sinkMatrixHom` on a single summand `of s A`. -/
theorem sinkMatrixHom_of (s : SinkVertex V)
    (A : Matrix.FinSuppMatrix (SinkTargetPath s) k) :
    sinkMatrixHom k V (Matrix.DirectSumFinSupp.of (S := fun _ ↦ k) s A) =
      evalSinkComponent s A := by
  classical
  rw [sinkMatrixHom_apply]
  rw [Finset.sum_subset (Matrix.DirectSumFinSupp.support_of_subset (S := fun _ ↦ k) s A)
    (fun s' _ hnot ↦ by
      rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hnot,
        evalSinkComponent_zero])]
  rw [Finset.sum_singleton, Matrix.DirectSumFinSupp.component_of_same]

@[simp, grind =] theorem sinkMatrixHom_of_single (s : SinkVertex V)
    (p q : SinkTargetPath s) (r : k) :
    sinkMatrixHom k V
        (Matrix.DirectSumFinSupp.of (S := fun _ ↦ k) s (Matrix.FinSuppMatrix.single p q r)) =
      r • (realPath p.path * ghostPath q.path) := by
  rw [sinkMatrixHom_of, evalSinkComponent_single]

section SinkRepresentation

variable (k)

private noncomputable def sinkRepP (s : SinkVertex V) (u : V) :
    Module.End k (SinkTargetPath s →₀ k) :=
  Finsupp.linearCombination k fun p ↦ by
    classical exact if p.source = u then Finsupp.single p 1 else 0

private noncomputable def sinkRepS (s : SinkVertex V) ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End k (SinkTargetPath s →₀ k) :=
  Finsupp.linearCombination k fun p ↦ by
    classical exact if hpb : p.source = b then
      Finsupp.single (SinkTargetPath.prepend (hpb.symm ▸ e)) 1 else 0

private noncomputable def sinkRepT (s : SinkVertex V) ⦃a b : V⦄ (e : a ⟶ b) :
    Module.End k (SinkTargetPath s →₀ k) :=
  Finsupp.linearCombination k fun p ↦ by
    classical
    exact if hpa : p.source = a then
      if hlen : 0 < p.path.length then
        let h := SinkTargetPath.exists_prepend_of_length_pos hlen
        let q := h.choose
        let e' := h.choose_spec.choose
        if (⟨b, e⟩ : Star a) = ⟨q.source, hpa ▸ e'⟩ then Finsupp.single q 1 else 0
      else 0
    else 0

private theorem sinkRepEnd_ext {s : SinkVertex V}
    {f g : Module.End k (SinkTargetPath s →₀ k)}
    (h : ∀ p : SinkTargetPath s, f (Finsupp.single p 1) = g (Finsupp.single p 1)) : f = g :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simpa using h p)

private theorem sink_path_cons_eq_iff {u v₁ v₂ w : V} {p₁ : Path u v₁} {e₁ : v₁ ⟶ w}
    {p₂ : Path u v₂} {e₂ : v₂ ⟶ w} (h : p₁.cons e₁ = p₂.cons e₂) :
    v₁ = v₂ ∧ p₁ ≍ p₂ ∧ e₁ ≍ e₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem sink_toPath_comp_eq_iff {x y₁ y₂ z : V} (f₁ : x ⟶ y₁) (r₁ : Path y₁ z)
    (f₂ : x ⟶ y₂) (r₂ : Path y₂ z) (h : f₁.toPath.comp r₁ = f₂.toPath.comp r₂) :
    (⟨y₁, f₁⟩ : Star x) = ⟨y₂, f₂⟩ ∧ r₁ ≍ r₂ := by
  induction r₁ with
  | nil =>
    cases r₂ with
    | nil => simp only [Path.comp_nil] at h; cases h; exact ⟨rfl, HEq.rfl⟩
    | cons r₂' g =>
      have hlen := congrArg Path.length h
      simp only [Path.comp_nil, Path.comp_cons, Path.length_toPath, Path.length_cons,
        Path.length_comp] at hlen
      omega
  | @cons w₁ z₁ r₁' g₁ ih =>
    cases r₂ with
    | nil =>
      have hlen := congrArg Path.length h
      simp only [Path.comp_nil, Path.comp_cons, Path.length_toPath, Path.length_cons,
        Path.length_comp] at hlen
      omega
    | @cons w₂ _ r₂' g₂ =>
      rw [Path.comp_cons, Path.comp_cons] at h
      obtain ⟨rfl, hp, hg⟩ := sink_path_cons_eq_iff h
      obtain rfl := eq_of_heq hg
      obtain ⟨hs, hr⟩ := ih r₂' (eq_of_heq hp)
      obtain ⟨rfl, hf⟩ := Sigma.mk.inj hs
      obtain rfl := eq_of_heq hf
      obtain rfl := eq_of_heq hr
      exact ⟨rfl, HEq.rfl⟩

private theorem sinkRepP_single (s : SinkVertex V) (u : V) (p : SinkTargetPath s) :
    sinkRepP k s u (Finsupp.single p 1) =
      @ite _ (p.source = u) (Classical.propDecidable _) (Finsupp.single p 1) 0 := by
  simp only [sinkRepP, Finsupp.linearCombination_single, one_smul]

private theorem sinkRepS_single (s : SinkVertex V) {a b : V} (e : a ⟶ b)
    {p : SinkTargetPath s} (hpb : p.source = b) :
    sinkRepS k s e (Finsupp.single p 1) =
      Finsupp.single (SinkTargetPath.prepend (hpb.symm ▸ e)) 1 := by
  classical
  simp only [sinkRepS, Finsupp.linearCombination_single, one_smul, dite_eq_left hpb]

private theorem sinkRepS_single_of_ne (s : SinkVertex V) {a b : V} (e : a ⟶ b)
    {p : SinkTargetPath s} (hpb : p.source ≠ b) :
    sinkRepS k s e (Finsupp.single p 1) = 0 := by
  classical
  simp only [sinkRepS, Finsupp.linearCombination_single, one_smul, dite_eq_right hpb]

private theorem sinkRepT_single_of_ne (s : SinkVertex V) {a b : V} (e : a ⟶ b)
    {p : SinkTargetPath s} (hpa : p.source ≠ a) :
    sinkRepT k s e (Finsupp.single p 1) = 0 := by
  classical
  simp only [sinkRepT, Finsupp.linearCombination_single, one_smul, dite_eq_right hpa]

private theorem sinkRepT_single_prepend (s : SinkVertex V) {a b : V} (e : a ⟶ b)
    {q : SinkTargetPath s} (e' : a ⟶ q.source) :
    sinkRepT k s e (Finsupp.single (SinkTargetPath.prepend e') 1) =
      @ite _ ((⟨b, e⟩ : Star a) = ⟨q.source, e'⟩) (Classical.propDecidable _)
        (Finsupp.single q 1) 0 := by
  classical
  set p := SinkTargetPath.prepend e'
  have hsrc : p.source = a := rfl
  have hlen : 0 < p.path.length := by simp [p]
  rw [sinkRepT, Finsupp.linearCombination_single, one_smul, dite_eq_left hsrc, dite_eq_left hlen]
  dsimp only
  set h := SinkTargetPath.exists_prepend_of_length_pos hlen
  set q₀ := h.choose
  set e₀ : a ⟶ q₀.source := hsrc ▸ h.choose_spec.choose
  have hpeq : SinkTargetPath.prepend e' = SinkTargetPath.prepend e₀ := h.choose_spec.choose_spec
  have hpath : e'.toPath.comp q.path = e₀.toPath.comp q₀.path := by
    have hp := congrArg (fun r : SinkTargetPath s ↦ (⟨r.source, r.path⟩ : Σ x, Path x _)) hpeq
    exact eq_of_heq (Sigma.mk.inj hp).2
  have hsplit := sink_toPath_comp_eq_iff e' q.path e₀ q₀.path hpath
  have hstar : (⟨q.source, e'⟩ : Star a) = ⟨q₀.source, e₀⟩ := hsplit.1
  have hqeq : q = q₀ := SinkTargetPath.ext_heq (congrArg Sigma.fst hstar) hsplit.2
  change (if (⟨b, e⟩ : Star a) = ⟨q₀.source, e₀⟩ then Finsupp.single q₀ 1 else 0) = _
  rw [← hstar]
  by_cases hcond : (⟨b, e⟩ : Star a) = ⟨q.source, e'⟩
  · rw [ite_eq_left hcond, ite_eq_left hcond, hqeq]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem sinkRep_relations (s : SinkVertex V) :
    (∀ u, sinkRepP k s u * sinkRepP k s u = sinkRepP k s u) ∧
    (∀ u v, u ≠ v → sinkRepP k s u * sinkRepP k s v = 0) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b), sinkRepP k s a * sinkRepS k s e = sinkRepS k s e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b), sinkRepS k s e * sinkRepP k s b = sinkRepS k s e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b), sinkRepP k s b * sinkRepT k s e = sinkRepT k s e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b), sinkRepT k s e * sinkRepP k s a = sinkRepT k s e) ∧
    (∀ ⦃a b : V⦄ (e : a ⟶ b), sinkRepT k s e * sinkRepS k s e = sinkRepP k s b) ∧
    (∀ ⦃a : V⦄ (x y : Star a), x ≠ y → sinkRepT k s x.2 * sinkRepS k s y.2 = 0) ∧
    (∀ (u : V) (hu : IsRegularVertex u),
      ∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
        sinkRepS k s x.2 * sinkRepT k s x.2 = sinkRepP k s u) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepP k s u (sinkRepP k s u (Finsupp.single p 1)) =
      sinkRepP k s u (Finsupp.single p 1)
    rw [sinkRepP_single]; split_ifs with hp
    · rw [sinkRepP_single, ite_eq_left hp]
    · exact map_zero _
  · intro u v hne; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepP k s u (sinkRepP k s v (Finsupp.single p 1)) = 0
    rw [sinkRepP_single]; split_ifs with hp
    · rw [sinkRepP_single, ite_eq_right (hp ▸ hne.symm)]
    · exact map_zero _
  · intro a b e; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepP k s a (sinkRepS k s e (Finsupp.single p 1)) =
      sinkRepS k s e (Finsupp.single p 1)
    by_cases hpb : p.source = b
    · rw [sinkRepS_single k s e hpb, sinkRepP_single, SinkTargetPath.prepend_source,
        ite_eq_left rfl]
    · rw [sinkRepS_single_of_ne k s e hpb, map_zero]
  · intro a b e; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepS k s e (sinkRepP k s b (Finsupp.single p 1)) =
      sinkRepS k s e (Finsupp.single p 1)
    rw [sinkRepP_single]; split_ifs with hpb
    · rfl
    · rw [map_zero, sinkRepS_single_of_ne k s e hpb]
  · intro a b e; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepP k s b (sinkRepT k s e (Finsupp.single p 1)) =
      sinkRepT k s e (Finsupp.single p 1)
    by_cases hpa : p.source = a
    · have hlen : 0 < p.path.length := by
        by_contra h0
        have hp0 := SinkTargetPath.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
        rw [hp0, SinkTargetPath.nil_source] at hpa
        exact SinkTargetPath.source_ne_of_hom e hpa.symm
      obtain ⟨q, e', hp⟩ := SinkTargetPath.exists_prepend_of_length_pos hlen
      let e'' : a ⟶ q.source := hpa ▸ e'
      have hp' : p = SinkTargetPath.prepend e'' := by rw [hp]; cases hpa; rfl
      rw [hp', sinkRepT_single_prepend]
      split_ifs with hstar
      · have hqb : q.source = b := (congrArg Sigma.fst hstar).symm
        rw [sinkRepP_single, ite_eq_left hqb]
      · exact map_zero _
    · rw [sinkRepT_single_of_ne k s e hpa, map_zero]
  · intro a b e; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepT k s e (sinkRepP k s a (Finsupp.single p 1)) =
      sinkRepT k s e (Finsupp.single p 1)
    rw [sinkRepP_single]; split_ifs with hpa
    · rfl
    · rw [map_zero, sinkRepT_single_of_ne k s e hpa]
  · intro a b e; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepT k s e (sinkRepS k s e (Finsupp.single p 1)) =
      sinkRepP k s b (Finsupp.single p 1)
    rw [sinkRepP_single]
    by_cases hpb : p.source = b
    · rw [ite_eq_left hpb, sinkRepS_single k s e hpb, sinkRepT_single_prepend]
      have hst : (⟨b, e⟩ : Star a) = ⟨p.source, hpb.symm ▸ e⟩ := by cases hpb; rfl
      rw [ite_eq_left hst]
    · rw [ite_eq_right hpb, sinkRepS_single_of_ne k s e hpb, map_zero]
  · intro a x y hxy; refine sinkRepEnd_ext k fun p ↦ ?_
    change sinkRepT k s x.2 (sinkRepS k s y.2 (Finsupp.single p 1)) = 0
    by_cases hpb : p.source = y.1
    · rw [sinkRepS_single k s y.2 hpb, sinkRepT_single_prepend]
      have hne : (⟨x.1, x.2⟩ : Star a) ≠ ⟨p.source, hpb.symm ▸ y.2⟩ := by
        intro h; apply hxy
        have h1 : x.1 = y.1 := (congrArg Sigma.fst h).trans hpb
        have h2 : x.2 ≍ y.2 := by
          rcases y with ⟨y1, y2⟩; dsimp only at hpb h h1 ⊢; subst hpb
          exact (Sigma.mk.inj h).2
        exact Sigma.ext h1 h2
      rw [ite_eq_right hne]
    · rw [sinkRepS_single_of_ne k s y.2 hpb, map_zero]
  · intro u hu; refine sinkRepEnd_ext k fun p ↦ ?_
    rw [LinearMap.sum_apply, sinkRepP_single]
    by_cases hpu : p.source = u
    · rw [ite_eq_left hpu]
      have hlen : 0 < p.path.length := by
        by_contra h0
        have hp0 := SinkTargetPath.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
        rw [hp0, SinkTargetPath.nil_source] at hpu
        exact hu.not_isSink (hpu ▸ s.isSink)
      obtain ⟨q, e', hp⟩ := SinkTargetPath.exists_prepend_of_length_pos hlen
      let e'' : u ⟶ q.source := hpu ▸ e'
      have hp' : p = SinkTargetPath.prepend e'' := by rw [hp]; cases hpu; rfl
      rw [hp']
      let x₀ : Star u := ⟨q.source, e''⟩
      rw [Finset.sum_eq_single x₀]
      · change sinkRepS k s e''
          (sinkRepT k s e'' (Finsupp.single (SinkTargetPath.prepend e'') 1)) = _
        rw [sinkRepT_single_prepend, ite_eq_left rfl, sinkRepS_single k s e'' rfl]
      · intro x _ hne
        change sinkRepS k s x.2
          (sinkRepT k s x.2 (Finsupp.single (SinkTargetPath.prepend e'') 1)) = 0
        rw [sinkRepT_single_prepend, ite_eq_right hne, map_zero]
      · intro hnot; exact False.elim (hnot (by simp))
    · rw [ite_eq_right hpu]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change sinkRepS k s x.2 (sinkRepT k s x.2 (Finsupp.single p 1)) = 0
      rw [sinkRepT_single_of_ne k s x.2 hpu, map_zero]

/-- Explicit `k`-algebra representation of `RowFiniteLeavittPathAlgebra k V` on the free
`k`-module `SinkTargetPath s →₀ k` associated to a sink `s : SinkVertex V`. -/
noncomputable def sinkRep (s : SinkVertex V) :
    RowFiniteLeavittPathAlgebra k V →ₙₐ[k] Module.End k (SinkTargetPath s →₀ k) :=
  let h := sinkRep_relations k s
  lift (vp := sinkRepP k s) (ep := sinkRepS k s) (gp := sinkRepT k s)
    (h_idem := h.1) (h_orth := h.2.1) (h_ve := h.2.2.1) (h_ev := h.2.2.2.1)
    (h_vg := h.2.2.2.2.1) (h_gv := h.2.2.2.2.2.1) (h_ck1_diag := h.2.2.2.2.2.2.1)
    (h_ck1_off := h.2.2.2.2.2.2.2.1) (h_ck2 := h.2.2.2.2.2.2.2.2)

private theorem sinkRep_realPath_nil (s : SinkVertex V) (p : SinkTargetPath s) (r : k) :
    sinkRep k s (realPath p.path) (Finsupp.single (SinkTargetPath.nil s) r) =
      Finsupp.single p r := by
  have hmain : ∀ n (p : SinkTargetPath s), p.path.length = n →
      sinkRep k s (realPath p.path) (Finsupp.single (SinkTargetPath.nil s) r) =
        Finsupp.single p r := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain rfl := SinkTargetPath.eq_nil_of_length_eq_zero hp
      change sinkRep k s (vertex s.val) (Finsupp.single (SinkTargetPath.nil s) r) = _
      rw [sinkRep, lift_vertex]
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, sinkRepP_single,
        SinkTargetPath.nil_source, ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul, mul_one]
    | succ n ih =>
      intro p hp
      rcases p with ⟨src, qp⟩
      dsimp only at hp
      obtain ⟨q, e, hpeq⟩ :=
        SinkTargetPath.exists_prepend_of_length_pos (p := ⟨src, qp⟩) (by omega : 0 < qp.length)
      have hqp : qp = e.toPath.comp q.path :=
        eq_of_heq (Sigma.mk.inj (congrArg
          (fun r : SinkTargetPath s ↦ (⟨r.source, r.path⟩ : Σ x, Path x _)) hpeq)).2
      dsimp only at e hpeq
      have hq : q.path.length = n := by
        rw [hqp, Path.length_comp, Path.length_toPath] at hp; omega
      change sinkRep k s (realPath qp) (Finsupp.single (SinkTargetPath.nil s) r) = _
      rw [hpeq, hqp, realPath_comp, realPath_toPath, map_mul]
      change sinkRep k s (arrow e)
        (sinkRep k s (realPath q.path) (Finsupp.single (SinkTargetPath.nil s) r)) = _
      rw [ih q hq, sinkRep, lift_arrow]
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, sinkRepS_single k s e rfl,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  exact hmain p.path.length p rfl

private theorem sinkRep_ghostPath_single (s : SinkVertex V) (q r : SinkTargetPath s) (c : k) :
    sinkRep k s (ghostPath q.path) (Finsupp.single r c) =
      @ite _ (r = q) (Classical.propDecidable _) (Finsupp.single (SinkTargetPath.nil s) c) 0 := by
  rw [← sinkRep_realPath_nil k s r c]
  change (sinkRep k s (ghostPath q.path) * sinkRep k s (realPath r.path))
    (Finsupp.single (SinkTargetPath.nil s) c) = _
  rw [← map_mul]
  by_cases h : r = q
  · subst h
    rw [ite_eq_left rfl, ghostPath_mul_realPath_self]
    exact sinkRep_realPath_nil k s (SinkTargetPath.nil s) c
  · rw [ite_eq_right h,
      ghostPath_mul_realPath_sinkTargetPath_of_ne q r
        (fun heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2).symm),
      map_zero, LinearMap.zero_apply]

/-- Action of `sinkMatrixHom k V x` under `sinkRep k s` recovers the `(p, q)` entry
of `x.component s`. -/
theorem sinkRep_matrixHom_apply (s : SinkVertex V)
    (x : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k))
    (p q : SinkTargetPath s) :
    sinkRep k s (sinkMatrixHom k V x) (Finsupp.single q 1) p = (x.component s).entry p q := by
  classical
  have hsingle : ∀ (s' : SinkVertex V) (p' q' : SinkTargetPath s') (r : k),
      sinkRep k s (r • (realPath p'.path * ghostPath q'.path)) (Finsupp.single q 1) p =
      if hs : s' = s then if hs ▸ p' = p ∧ hs ▸ q' = q then r else 0 else 0 := fun s' p' q' r ↦ by
    by_cases hs : s' = s
    · subst hs
      rw [dite_eq_left rfl, map_smul, LinearMap.smul_apply, map_mul, Finsupp.smul_apply,
        smul_eq_mul]
      change r * (sinkRep k s' (realPath p'.path)
        (sinkRep k s' (ghostPath q'.path) (Finsupp.single q 1))) p = _
      rw [sinkRep_ghostPath_single]
      by_cases hq : q = q'
      · subst hq
        rw [ite_eq_left rfl, sinkRep_realPath_nil, Finsupp.single_apply]
        by_cases hp : p' = p
        · subst hp; simp
        · simp [hp]
      · rw [ite_eq_right hq, map_zero, Finsupp.zero_apply, mul_zero,
          ite_eq_right (fun hc ↦ hq hc.2.symm)]
    · rw [dite_eq_right hs, ← sinkRep_realPath_nil k s q 1]
      change (sinkRep k s (r • (realPath p'.path * ghostPath q'.path)) *
          sinkRep k s (realPath q.path)) (Finsupp.single (SinkTargetPath.nil s) 1) p = 0
      rw [← map_mul, smul_mul_assoc, mul_assoc,
        ghostPath_mul_realPath_sinkTargetPath_of_ne q' q (fun heq ↦ hs (Sigma.mk.inj heq).1),
        mul_zero, smul_zero, map_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  have hcomp : ∀ (s' : SinkVertex V) (A : Matrix.FinSuppMatrix (SinkTargetPath s') k),
      sinkRep k s (evalSinkComponent s' A) (Finsupp.single q 1) p =
      if hs : s' = s then (hs ▸ A).entry p q else 0 := fun s' A ↦ by
    conv_lhs => rw [← Matrix.FinSuppMatrix.sum_single_eq A]
    rw [evalSinkComponent_sum, map_sum, LinearMap.sum_apply]
    change (Finsupp.applyAddHom p) (∑ _ ∈ _, _) = _
    rw [map_sum]
    simp_rw [Finsupp.applyAddHom_apply, evalSinkComponent_single, hsingle]
    by_cases hs : s' = s
    · subst hs
      simp only [↓reduceDIte]
      by_cases hmem : (p, q) ∈ A.toFinsupp.support
      · rw [Finset.sum_eq_single (p, q)]
        · simp
        · intro pq _ hne; rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2))]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [show A.entry p q = 0 from Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun pq hmem' ↦ ?_
        rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hmem (by rwa [← h1, ← h2]))]
    · simp [hs]
  rw [sinkMatrixHom_apply, map_sum, LinearMap.sum_apply]
  change (Finsupp.applyAddHom p) (∑ _ ∈ _, _) = _
  rw [map_sum]
  simp_rw [Finsupp.applyAddHom_apply, hcomp]
  by_cases hs : s ∈ x.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hs)
  · rw [Matrix.DirectSumFinSupp.component_eq_zero_of_notMem_support hs,
      Matrix.FinSuppMatrix.entry_zero]
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun heq ↦ hs (heq ▸ hs')
    simp [hne]

end SinkRepresentation

/-- `sinkMatrixHom k V` is injective. -/
theorem sinkMatrixHom_injective : Function.Injective (sinkMatrixHom k V) := by
  intro x y hxy
  ext s p q
  rw [← sinkRep_matrixHom_apply k s x p q, ← sinkRep_matrixHom_apply k s y p q, hxy]

private theorem sink_twoSidedIdeal_sum_mem {ι : Type*}
    (I : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V))
    (S : Finset ι) (F : ι → RowFiniteLeavittPathAlgebra k V)
    (hF : ∀ i ∈ S, F i ∈ I) : (∑ i ∈ S, F i) ∈ I := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hF a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- The image of `sinkMatrixHom k V` coincides with `sinkIdeal k V`. -/
theorem range_sinkMatrixHom :
    Set.range (sinkMatrixHom k V) = (sinkIdeal k V : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, sinkMatrixHom_apply]
    refine sink_twoSidedIdeal_sum_mem _ _ _ fun s _ ↦ ?_
    rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component s), evalSinkComponent_sum]
    refine sink_twoSidedIdeal_sum_mem _ _ _ fun pq _ ↦ ?_
    rw [evalSinkComponent_single, ← realPath_mul_vertex]
    exact smul_mem_twoSidedIdeal (sinkIdeal k V) _
      (TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (vertex_mem_sinkIdeal k V s.isSink)))
  · let R : Set (RowFiniteLeavittPathAlgebra k V) := Set.range (sinkMatrixHom k V)
    have hzero : (0 : RowFiniteLeavittPathAlgebra k V) ∈ R := ⟨0, map_zero _⟩
    have hadd : ∀ {x y}, x ∈ R → y ∈ R → x + y ∈ R := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
    have hneg : ∀ {x}, x ∈ R → -x ∈ R := by
      rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg _ x⟩
    have hsmul : ∀ (c : k) {x}, x ∈ R → c • x ∈ R := by
      rintro c _ ⟨x, rfl⟩; exact ⟨c • x, map_smul _ c x⟩
    have hgen_unit : ∀ (s : SinkVertex V) (p q : SinkTargetPath s) (r : k),
        r • (realPath (k := k) p.path * ghostPath q.path) ∈ R :=
      fun s p q r ↦
        ⟨Matrix.DirectSumFinSupp.of (S := fun _ ↦ k) s (Matrix.FinSuppMatrix.single p q r),
          sinkMatrixHom_of_single s p q r⟩
    have hmul_left_unit : ∀ (a : RowFiniteLeavittPathAlgebra k V),
        (∀ (s : SinkVertex V) (p q : SinkTargetPath s) (r : k),
          a * (r • (realPath p.path * ghostPath q.path)) ∈ R) →
        ∀ y ∈ R, a * y ∈ R := by
      rintro a ha _ ⟨x, rfl⟩
      rw [sinkMatrixHom_apply, Finset.mul_sum]
      refine Finset.sum_induction _ (· ∈ R) (fun _ _ h₁ h₂ ↦ hadd h₁ h₂) hzero fun s _ ↦ ?_
      rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component s), evalSinkComponent_sum,
        Finset.mul_sum]
      refine Finset.sum_induction _ (· ∈ R) (fun _ _ h₁ h₂ ↦ hadd h₁ h₂) hzero fun pq _ ↦ ?_
      rw [evalSinkComponent_single]
      exact ha s pq.1 pq.2 _
    have hinvol : ∀ {y}, y ∈ R → invol k V y ∈ R := by
      rintro _ ⟨x, rfl⟩
      rw [sinkMatrixHom_apply, map_sum]
      refine Finset.sum_induction _ (· ∈ R) (fun _ _ h₁ h₂ ↦ hadd h₁ h₂) hzero fun s _ ↦ ?_
      rw [← Matrix.FinSuppMatrix.sum_single_eq (x.component s), evalSinkComponent_sum, map_sum]
      refine Finset.sum_induction _ (· ∈ R) (fun _ _ h₁ h₂ ↦ hadd h₁ h₂) hzero fun pq _ ↦ ?_
      rw [evalSinkComponent_single, map_smul, invol_mul, invol_ghostPath, invol_realPath]
      exact hgen_unit s pq.2 pq.1 _
    have hleft : ∀ {a y : RowFiniteLeavittPathAlgebra k V}, y ∈ R → a * y ∈ R := by
      let S : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) :=
        { carrier := {a | ∀ y ∈ R, a * y ∈ R}
          zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact hzero
          add_mem' := fun hx hy y hR ↦ by rw [add_mul]; exact hadd (hx y hR) (hy y hR)
          mul_mem' := fun hx hy y hR ↦ by rw [mul_assoc]; exact hx _ (hy y hR)
          smul_mem' := fun r _ hx y hR ↦ by rw [smul_mul_assoc]; exact hsmul r (hx y hR) }
      let incl : S →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
        { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hv_real_ne : ∀ {u a b : V} (h : u ≠ a) (p : Path a b),
          vertex (k := k) u * realPath p = 0 := fun h p ↦ by
        rw [← vertex_mul_realPath p, ← mul_assoc, vertex_mul_vertex_of_ne h, zero_mul]
      have hv_mem : ∀ u : V, vertex (k := k) u ∈ S := fun u ↦
        hmul_left_unit (vertex u) fun s p q r ↦ by
          rw [mul_smul_comm, ← mul_assoc]
          by_cases h : u = p.source
          · subst h; rw [vertex_mul_realPath]; exact hgen_unit s p q r
          · rw [hv_real_ne h p.path, zero_mul, smul_zero]; exact hzero
      have he_mem : ∀ {a b : V} (e : a ⟶ b), arrow (k := k) e ∈ S := fun {a b} e ↦
        hmul_left_unit (arrow e) fun s p q r ↦ by
          rw [mul_smul_comm, ← mul_assoc]
          by_cases hpb : b = p.source
          · subst hpb
            rw [← realPath_toPath, ← realPath_comp]
            exact hgen_unit s (SinkTargetPath.prepend e) q r
          · rw [← arrow_mul_vertex e, mul_assoc (arrow e), hv_real_ne hpb p.path, mul_zero,
              zero_mul, smul_zero]
            exact hzero
      have hg_mem : ∀ {a b : V} (e : a ⟶ b), ghost (k := k) e ∈ S := fun {a b} e ↦
        hmul_left_unit (ghost e) fun s p q r ↦ by
          rw [mul_smul_comm, ← mul_assoc]
          by_cases hpa : a = p.source
          · rcases p with ⟨src, qp⟩
            dsimp only at hpa; subst hpa
            have hlen : 0 < qp.length := by
              by_contra h0
              have hp0 := SinkTargetPath.eq_nil_of_length_eq_zero (p := ⟨a, qp⟩)
                (Nat.eq_zero_of_not_pos h0)
              have hs : a = s.val := congrArg SinkTargetPath.source hp0
              exact SinkTargetPath.source_ne_of_hom e hs
            obtain ⟨p', e', hpeq⟩ :=
              SinkTargetPath.exists_prepend_of_length_pos (p := ⟨a, qp⟩) hlen
            have hqp : qp = e'.toPath.comp p'.path :=
              eq_of_heq (Sigma.mk.inj (congrArg
                (fun t : SinkTargetPath s ↦ (⟨t.source, t.path⟩ : Σ x, Path x _)) hpeq)).2
            dsimp only at e'
            change r • (ghost e * realPath qp * ghostPath q.path) ∈ R
            rw [hqp, realPath_comp, realPath_toPath,
              ← mul_assoc (ghost e) (arrow e') (realPath p'.path)]
            by_cases hstar : (⟨b, e⟩ : Star a) = ⟨p'.source, e'⟩
            · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he
              rw [ghost_mul_arrow_self, vertex_mul_realPath]
              exact hgen_unit s p' q r
            · rw [ghost_mul_arrow_of_ne (x := ⟨b, e⟩) (y := ⟨p'.source, e'⟩) hstar,
                zero_mul, zero_mul, smul_zero]
              exact hzero
          · rw [← ghost_mul_vertex e, mul_assoc (ghost e), hv_real_ne hpa p.path, mul_zero,
              zero_mul, smul_zero]
            exact hzero
      let sec : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] S :=
        lift (vp := fun u ↦ (⟨vertex u, hv_mem u⟩ : S))
          (ep := fun _ _ e ↦ ⟨arrow e, he_mem e⟩) (gp := fun _ _ e ↦ ⟨ghost e, hg_mem e⟩)
          (h_idem := fun u ↦ Subtype.ext (vertex_mul_self u))
          (h_orth := fun _ _ h ↦ Subtype.ext (vertex_mul_vertex_of_ne h))
          (h_ve := fun _ _ e ↦ Subtype.ext (vertex_mul_arrow e))
          (h_ev := fun _ _ e ↦ Subtype.ext (arrow_mul_vertex e))
          (h_vg := fun _ _ e ↦ Subtype.ext (vertex_mul_ghost e))
          (h_gv := fun _ _ e ↦ Subtype.ext (ghost_mul_vertex e))
          (h_ck1_diag := fun _ _ e ↦ Subtype.ext (ghost_mul_arrow_self e))
          (h_ck1_off := fun _ _ _ h ↦ Subtype.ext (ghost_mul_arrow_of_ne h))
          (h_ck2 := fun u hu ↦ Subtype.ext (by
            change incl (∑ x ∈ _, _) = vertex u
            rw [map_sum]; exact sum_arrow_mul_ghost hu))
      have hcomp : incl.comp sec = NonUnitalAlgHom.id k _ := by
        apply hom_ext
        · intro u; simp [incl, sec]
        · intro _ _ e; simp [incl, sec]
        · intro _ _ e; simp [incl, sec]
      intro a y hy
      have ha : (sec a).1 = a := DFunLike.congr_fun hcomp a
      rw [← ha]
      exact (sec a).2 y hy
    have hright : ∀ {y a : RowFiniteLeavittPathAlgebra k V}, y ∈ R → y * a ∈ R := by
      intro y a hy
      have hinv : y * a = invol k V (invol k V a * invol k V y) := by
        rw [invol_mul, invol_invol, invol_invol]
      rw [hinv]
      exact hinvol (hleft (hinvol hy))
    let I_R : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
      TwoSidedIdeal.mk' R hzero hadd hneg hleft hright
    have hle : sinkIdeal k V ≤ I_R := by
      rw [sinkIdeal_def, TwoSidedIdeal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      let s : SinkVertex V := ⟨v, hv⟩
      refine ⟨Matrix.DirectSumFinSupp.of (S := fun _ ↦ k) s
        (Matrix.FinSuppMatrix.single (SinkTargetPath.nil s) (SinkTargetPath.nil s) 1), ?_⟩
      rw [sinkMatrixHom_of_single, one_smul]
      change realPath (Path.nil : Path v v) * ghostPath (Path.nil : Path v v) = vertex v
      rw [realPath_nil, ghostPath_nil, vertex_mul_self]
    intro x hx
    exact (TwoSidedIdeal.mem_mk' ..).mp (hle hx)

variable (k V) in
/-- The sink ideal `sinkIdeal k V` bundled as a `NonUnitalSubalgebra k` of
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def sinkSubalgebra : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) where
  carrier := (sinkIdeal k V : Set (RowFiniteLeavittPathAlgebra k V))
  zero_mem' := (sinkIdeal k V).zero_mem
  add_mem' hx hy := (sinkIdeal k V).add_mem hx hy
  mul_mem' hx _ := (sinkIdeal k V).mul_mem_right _ _ hx
  smul_mem' r _ hx := smul_mem_twoSidedIdeal (sinkIdeal k V) r hx

@[simp, grind =] theorem mem_sinkSubalgebra_iff {x : RowFiniteLeavittPathAlgebra k V} :
    x ∈ sinkSubalgebra k V ↔ x ∈ sinkIdeal k V := by rfl

variable (k V) in
/-- Matrix decomposition isomorphism: `sinkIdeal k V` is isomorphic as a non-unital
`k`-algebra to `⨁_{s ∈ Υ₁} M_{Λ_s}(k)`. -/
noncomputable def sinkMatrixEquiv :
    Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ≃ₙₐ[k]
      sinkSubalgebra k V :=
  let toSub :
      Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) →
        sinkSubalgebra k V :=
    fun x ↦ ⟨sinkMatrixHom k V x,
      (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) _).mp ⟨x, rfl⟩⟩
  let hbij : Function.Bijective toSub :=
    ⟨fun x y h ↦ sinkMatrixHom_injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, hx⟩ := (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) y).mpr hy
       exact ⟨x, Subtype.ext hx⟩⟩
  { Equiv.ofBijective toSub hbij with
    map_add' := fun x y ↦ Subtype.ext (map_add (sinkMatrixHom k V) x y)
    map_mul' := fun x y ↦ Subtype.ext (map_mul (sinkMatrixHom k V) x y)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (sinkMatrixHom k V) r x) }

@[simp, grind =] theorem sinkMatrixEquiv_apply_val
    (x : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k)) :
    (sinkMatrixEquiv k V x : RowFiniteLeavittPathAlgebra k V) = sinkMatrixHom k V x := by rfl

@[simp] theorem sinkMatrixHom_sinkMatrixEquiv_symm (y : sinkSubalgebra k V) :
    sinkMatrixHom k V ((sinkMatrixEquiv k V).symm y) = y.1 :=
  congrArg Subtype.val ((sinkMatrixEquiv k V).apply_symm_apply y)

end SinkMatrixDecomposition

/-! ### 3. Disjointness and orthogonal combination with `noExitCycleIdeal` -/

section DisjointAndCombined

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V]

private theorem ghostPath_sink_mul_realPath_noExit {s : SinkVertex V} (q : SinkTargetPath s)
    {γ : NoExitCycleClass V} (p : NoExitTargetPath γ) :
    ghostPath (k := k) q.path * realPath p.path = 0 := by
  by_cases hs : q.source = p.source
  · rcases q with ⟨sq, qp⟩; rcases p with ⟨sp, pp, hdl⟩
    dsimp only at hs; subst hs
    rcases ghostPath_mul_realPath_trichotomy (k := k) qp pp with ⟨r, _⟩ | ⟨r, _⟩ | h0
    · exfalso
      exact γ.isNoExitCycle_baseCycle.isCycle.not_isSink (s.isSink.eq_of_path r ▸ s.isSink)
    · exfalso
      have hmem := γ.isNoExitCycle_baseCycle.mem_vertices_of_path
        (Path.start_mem_vertices _) r
      exact (γ.isNoExitCycle_baseCycle.isRegularVertex_of_mem_vertices hmem).not_isSink s.isSink
    · exact h0
  · exact ghostPath_mul_realPath_of_source_ne hs q.path p.path

private theorem ghostPath_noExit_mul_realPath_sink {γ : NoExitCycleClass V}
    (q : NoExitTargetPath γ) {s : SinkVertex V} (p : SinkTargetPath s) :
    ghostPath (k := k) q.path * realPath p.path = 0 := by
  by_cases hs : q.source = p.source
  · rcases q with ⟨sq, qp, hdl⟩; rcases p with ⟨sp, pp⟩
    dsimp only at hs; subst hs
    rcases ghostPath_mul_realPath_trichotomy (k := k) qp pp with ⟨r, _⟩ | ⟨r, _⟩ | h0
    · exfalso
      have hmem := γ.isNoExitCycle_baseCycle.mem_vertices_of_path
        (Path.start_mem_vertices _) r
      exact (γ.isNoExitCycle_baseCycle.isRegularVertex_of_mem_vertices hmem).not_isSink s.isSink
    · exfalso
      exact γ.isNoExitCycle_baseCycle.isCycle.not_isSink (s.isSink.eq_of_path r ▸ s.isSink)
    · exact h0
  · exact ghostPath_mul_realPath_of_source_ne hs q.path p.path

/-- Every element of `sinkIdeal k V` annihilates every element of `noExitCycleIdeal k V` on the
left. -/
theorem mul_eq_zero_of_mem_sinkIdeal_of_mem_noExitCycleIdeal
    {x y : RowFiniteLeavittPathAlgebra k V}
    (hx : x ∈ sinkIdeal k V) (hy : y ∈ noExitCycleIdeal k V) : x * y = 0 := by
  obtain ⟨A, rfl⟩ := (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) x).mpr hx
  obtain ⟨M, rfl⟩ := (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) y).mpr hy
  rw [sinkMatrixHom_apply, noExitCycleMatrixHom_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [← Matrix.FinSuppMatrix.sum_single_eq (A.component s),
    ← Matrix.FinSuppMatrix.sum_single_eq (M.component γ),
    evalSinkComponent_sum, evalMatrixComponent_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
  rw [evalSinkComponent_single, evalMatrixComponent_single, smul_mul_assoc,
    mul_assoc (realPath pq₁.1.path), ← mul_assoc (ghostPath pq₁.2.path),
    ← mul_assoc (ghostPath pq₁.2.path), ghostPath_sink_mul_realPath_noExit,
    zero_mul, zero_mul, mul_zero, smul_zero]

/-- Every element of `noExitCycleIdeal k V` annihilates every element of `sinkIdeal k V` on the
left. -/
theorem mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal
    {x y : RowFiniteLeavittPathAlgebra k V}
    (hx : x ∈ noExitCycleIdeal k V) (hy : y ∈ sinkIdeal k V) : x * y = 0 := by
  obtain ⟨M, rfl⟩ := (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) x).mpr hx
  obtain ⟨A, rfl⟩ := (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) y).mpr hy
  rw [noExitCycleMatrixHom_apply, sinkMatrixHom_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Matrix.FinSuppMatrix.sum_single_eq (M.component γ),
    ← Matrix.FinSuppMatrix.sum_single_eq (A.component s),
    evalMatrixComponent_sum, evalSinkComponent_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
  rw [evalMatrixComponent_single, evalSinkComponent_single, mul_smul_comm,
    mul_assoc (realPath pq₁.1.path * evalLaurent γ _),
    ← mul_assoc (ghostPath pq₁.2.path) (realPath pq₂.1.path) (ghostPath pq₂.2.path),
    ghostPath_noExit_mul_realPath_sink, zero_mul, mul_zero, smul_zero]

/-- The sink ideal `sinkIdeal k V` and the no-exit cycle ideal `noExitCycleIdeal k V` are
disjoint (`sinkIdeal k V ⊓ noExitCycleIdeal k V = ⊥`). -/
theorem disjoint_sinkIdeal_noExitCycleIdeal :
    Disjoint (sinkIdeal k V) (noExitCycleIdeal k V) := by
  rw [disjoint_iff, eq_bot_iff]
  intro z hz
  rw [TwoSidedIdeal.mem_inf] at hz
  obtain ⟨M, hM⟩ :=
    (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) z).mpr hz.2
  subst hM
  have hzero : M = 0 := by
    refine Matrix.DirectSumFinSupp.ext fun γ ↦ Matrix.FinSuppMatrix.ext fun p q ↦ ?_
    let L := Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
      (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ) p 1)
    let R := Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
      (Matrix.FinSuppMatrix.single q (NoExitTargetPath.nil γ) 1)
    have hL_mem : noExitCycleMatrixHom k V L ∈ noExitCycleIdeal k V :=
      (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨L, rfl⟩
    have hprod0 : noExitCycleMatrixHom k V L * noExitCycleMatrixHom k V M *
        noExitCycleMatrixHom k V R = 0 := by
      rw [mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal hL_mem hz.1, zero_mul]
    have hsandwich :
        L * M * R = Matrix.DirectSumFinSupp.of (S := fun _ ↦ LaurentPolynomial k) γ
          (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ)
            (NoExitTargetPath.nil γ) ((M.component γ).entry p q)) := by
      refine Matrix.DirectSumFinSupp.ext fun γ' ↦ Matrix.FinSuppMatrix.ext fun a b ↦ ?_
      rw [Matrix.DirectSumFinSupp.component_mul, Matrix.DirectSumFinSupp.component_mul]
      by_cases hγ : γ' = γ
      · subst hγ
        simp only [L, R, Matrix.DirectSumFinSupp.component_of_same]
        conv_lhs =>
          rw [← Matrix.FinSuppMatrix.sum_single_eq (M.component γ'), Finset.mul_sum,
            Finset.sum_mul]
        simp_rw [Matrix.FinSuppMatrix.entry_sum]
        classical
        by_cases hmem : (p, q) ∈ (M.component γ').toFinsupp.support
        · rw [Finset.sum_eq_single (p, q)]
          · rw [Matrix.FinSuppMatrix.single_mul_single_same,
              Matrix.FinSuppMatrix.single_mul_single_same, one_mul, mul_one]
          · intro ij _ hij
            by_cases hp : p = ij.1
            · subst hp
              have hq : ij.2 ≠ q := fun h ↦ hij (Prod.ext rfl h)
              rw [Matrix.FinSuppMatrix.single_mul_single_same,
                Matrix.FinSuppMatrix.single_mul_single_of_ne hq,
                Matrix.FinSuppMatrix.entry_zero]
            · rw [Matrix.FinSuppMatrix.single_mul_single_of_ne hp, zero_mul,
                Matrix.FinSuppMatrix.entry_zero]
          · intro hnot; exact False.elim (hnot hmem)
        · have h0 : (M.component γ').entry p q = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [h0, Matrix.FinSuppMatrix.single_zero, Matrix.FinSuppMatrix.entry_zero]
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          have hij' : ij ≠ (p, q) := fun heq ↦ hmem (heq ▸ hij)
          by_cases hp : p = ij.1
          · subst hp
            have hq : ij.2 ≠ q := fun h ↦ hij' (Prod.ext rfl h)
            rw [Matrix.FinSuppMatrix.single_mul_single_same,
              Matrix.FinSuppMatrix.single_mul_single_of_ne hq,
              Matrix.FinSuppMatrix.entry_zero]
          · rw [Matrix.FinSuppMatrix.single_mul_single_of_ne hp, zero_mul,
              Matrix.FinSuppMatrix.entry_zero]
      · rw [Matrix.DirectSumFinSupp.component_of_ne hγ, zero_mul, zero_mul,
          Matrix.DirectSumFinSupp.component_of_ne hγ]
    have hhom : noExitCycleMatrixHom k V (Matrix.DirectSumFinSupp.of
        (S := fun _ ↦ LaurentPolynomial k) γ
        (Matrix.FinSuppMatrix.single (NoExitTargetPath.nil γ) (NoExitTargetPath.nil γ)
          ((M.component γ).entry p q))) = noExitCycleMatrixHom k V 0 := by
      rw [← hsandwich, map_mul, map_mul, hprod0, map_zero]
    have hinj := congrArg (fun x ↦ (x.component γ).entry
        (NoExitTargetPath.nil γ) (NoExitTargetPath.nil γ))
      (noExitCycleMatrixHom_injective hhom)
    simpa only [Matrix.DirectSumFinSupp.component_of_same,
      Matrix.FinSuppMatrix.entry_single_same, Matrix.DirectSumFinSupp.component_zero,
      Matrix.FinSuppMatrix.entry_zero] using hinj
  rw [hzero, map_zero, TwoSidedIdeal.mem_bot]

variable (k V) in
/-- Ideal product annihilation: `sinkIdeal k V * noExitCycleIdeal k V = ⊥`. -/
theorem sinkIdeal_mul_noExitCycleIdeal_eq_bot :
    sinkIdeal k V * noExitCycleIdeal k V = ⊥ :=
  le_bot_iff.mp <| TwoSidedIdeal.mul_le.mpr fun _ hx _ hy ↦
    mul_eq_zero_of_mem_sinkIdeal_of_mem_noExitCycleIdeal hx hy

variable (k V) in
/-- Ideal product annihilation: `noExitCycleIdeal k V * sinkIdeal k V = ⊥`. -/
theorem noExitCycleIdeal_mul_sinkIdeal_eq_bot :
    noExitCycleIdeal k V * sinkIdeal k V = ⊥ :=
  le_bot_iff.mp <| TwoSidedIdeal.mul_le.mpr fun _ hx _ hy ↦
    mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal hx hy

variable (k V) in
/-- Combined two-sided ideal generated by all sink vertices and all vertices on cycles without
exits. -/
noncomputable def sinkOrNoExitCycleIdeal : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
  sinkIdeal k V ⊔ noExitCycleIdeal k V

variable (k V) in
/-- Definitional unfolding of `sinkOrNoExitCycleIdeal`. -/
theorem sinkOrNoExitCycleIdeal_def :
    sinkOrNoExitCycleIdeal k V = sinkIdeal k V ⊔ noExitCycleIdeal k V := by rfl

variable (k V) in
/-- `sinkOrNoExitCycleIdeal k V` coincides with the two-sided ideal generated by
`vertex '' (sinkVertices V ∪ noExitCycleVertices V)`. -/
theorem sinkOrNoExitCycleIdeal_eq_span :
    sinkOrNoExitCycleIdeal k V =
      TwoSidedIdeal.span (vertex '' (sinkVertices V ∪ noExitCycleVertices V)) := by
  rw [sinkOrNoExitCycleIdeal_def, sinkIdeal_def, noExitCycleIdeal_def, Set.image_union]
  refine le_antisymm (sup_le (TwoSidedIdeal.span_mono Set.subset_union_left)
      (TwoSidedIdeal.span_mono Set.subset_union_right)) ?_
  rw [TwoSidedIdeal.span_le]
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact TwoSidedIdeal.mem_sup_left (vertex_mem_sinkIdeal k V hv)
  · exact TwoSidedIdeal.mem_sup_right (vertex_mem_noExitCycleIdeal k V hv)

variable (k V) in
/-- `sinkIdeal k V` is contained in `sinkOrNoExitCycleIdeal k V`. -/
theorem sinkIdeal_le_sinkOrNoExitCycleIdeal :
    sinkIdeal k V ≤ sinkOrNoExitCycleIdeal k V := le_sup_left

variable (k V) in
/-- `noExitCycleIdeal k V` is contained in `sinkOrNoExitCycleIdeal k V`. -/
theorem noExitCycleIdeal_le_sinkOrNoExitCycleIdeal :
    noExitCycleIdeal k V ≤ sinkOrNoExitCycleIdeal k V := le_sup_right

variable (k V) in
/-- `sinkOrNoExitCycleIdeal k V` bundled as a `NonUnitalSubalgebra k` of
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def sinkOrNoExitCycleSubalgebra :
    NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) where
  carrier := (sinkOrNoExitCycleIdeal k V : Set (RowFiniteLeavittPathAlgebra k V))
  zero_mem' := (sinkOrNoExitCycleIdeal k V).zero_mem
  add_mem' hx hy := (sinkOrNoExitCycleIdeal k V).add_mem hx hy
  mul_mem' hx _ := (sinkOrNoExitCycleIdeal k V).mul_mem_right _ _ hx
  smul_mem' r _ hx := smul_mem_twoSidedIdeal (sinkOrNoExitCycleIdeal k V) r hx

@[simp, grind =] theorem mem_sinkOrNoExitCycleSubalgebra_iff {x : RowFiniteLeavittPathAlgebra k V} :
    x ∈ sinkOrNoExitCycleSubalgebra k V ↔ x ∈ sinkOrNoExitCycleIdeal k V := by rfl

variable (k V) in
/-- Canonical `k`-algebra homomorphism from
`(⨁_{s ∈ Υ₁} M_{Λ_s}(k)) × (⨁_{γ ∈ Γ} M_{Λ_γ}(k[x, x⁻¹]))` into
`RowFiniteLeavittPathAlgebra k V`. -/
noncomputable def sinkOrNoExitCycleMatrixHom :
    Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ×
      Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)
      →ₙₐ[k] RowFiniteLeavittPathAlgebra k V where
  toFun p := sinkMatrixHom k V p.1 + noExitCycleMatrixHom k V p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, MonoidHom.id_apply]
  map_mul' p q := by
    have h12 : sinkMatrixHom k V p.1 * noExitCycleMatrixHom k V q.2 = 0 :=
      mul_eq_zero_of_mem_sinkIdeal_of_mem_noExitCycleIdeal
        ((Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) _).mp ⟨p.1, rfl⟩)
        ((Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨q.2, rfl⟩)
    have h21 : noExitCycleMatrixHom k V p.2 * sinkMatrixHom k V q.1 = 0 :=
      mul_eq_zero_of_mem_noExitCycleIdeal_of_mem_sinkIdeal
        ((Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨p.2, rfl⟩)
        ((Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) _).mp ⟨q.1, rfl⟩)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, h12, h21, add_zero, zero_add]

/-- Definitional expansion of `sinkOrNoExitCycleMatrixHom k V p`. -/
theorem sinkOrNoExitCycleMatrixHom_apply
    (p : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ×
      Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)) :
    sinkOrNoExitCycleMatrixHom k V p = sinkMatrixHom k V p.1 + noExitCycleMatrixHom k V p.2 := by
  rfl

/-- `sinkOrNoExitCycleMatrixHom k V` is injective. -/
theorem sinkOrNoExitCycleMatrixHom_injective :
    Function.Injective (sinkOrNoExitCycleMatrixHom k V) := by
  intro p q hpq
  have hdiff : sinkMatrixHom k V (p.1 - q.1) = noExitCycleMatrixHom k V (q.2 - p.2) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
    have hsum : sinkMatrixHom k V p.1 + noExitCycleMatrixHom k V p.2 =
        sinkMatrixHom k V q.1 + noExitCycleMatrixHom k V q.2 := hpq
    rw [hsum, add_comm]
  have hmem : sinkMatrixHom k V (p.1 - q.1) ∈ sinkIdeal k V ⊓ noExitCycleIdeal k V :=
    (TwoSidedIdeal.mem_inf _).mpr
      ⟨(Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) _).mp ⟨p.1 - q.1, rfl⟩,
        hdiff ▸ (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp
          ⟨q.2 - p.2, rfl⟩⟩
  rw [disjoint_sinkIdeal_noExitCycleIdeal.eq_bot, TwoSidedIdeal.mem_bot] at hmem
  have h1 : p.1 = q.1 := sub_eq_zero.mp (sinkMatrixHom_injective (hmem.trans (map_zero _).symm))
  have h2 : q.2 = p.2 :=
    sub_eq_zero.mp
      (noExitCycleMatrixHom_injective ((hdiff.symm.trans hmem).trans (map_zero _).symm))
  exact Prod.ext h1 h2.symm

/-- The image of `sinkOrNoExitCycleMatrixHom k V` coincides with `sinkOrNoExitCycleIdeal k V`. -/
theorem range_sinkOrNoExitCycleMatrixHom :
    Set.range (sinkOrNoExitCycleMatrixHom k V) = (sinkOrNoExitCycleIdeal k V : Set _) := by
  ext z
  rw [Set.mem_range, SetLike.mem_coe, sinkOrNoExitCycleIdeal_def, TwoSidedIdeal.mem_sup]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨sinkMatrixHom k V p.1,
      (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) _).mp ⟨p.1, rfl⟩,
      noExitCycleMatrixHom k V p.2,
      (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨p.2, rfl⟩, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨x, hx⟩ := (Set.ext_iff.mp (range_sinkMatrixHom (k := k) (V := V)) a).mpr ha
    obtain ⟨y, hy⟩ := (Set.ext_iff.mp (range_noExitCycleMatrixHom (k := k) (V := V)) b).mpr hb
    exact ⟨(x, y), by rw [sinkOrNoExitCycleMatrixHom_apply, hx, hy]⟩

variable (k V) in
/-- Combined matrix decomposition isomorphism: `sinkOrNoExitCycleIdeal k V` is isomorphic as a
non-unital `k`-algebra to `(⨁_{s ∈ Υ₁} M_{Λ_s}(k)) × (⨁_{γ ∈ Γ} M_{Λ_γ}(k[x, x⁻¹]))`. -/
noncomputable def sinkOrNoExitCycleMatrixEquiv :
    Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ×
      Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath (fun _ ↦ LaurentPolynomial k)
      ≃ₙₐ[k] sinkOrNoExitCycleSubalgebra k V :=
  let toSub :
      Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ×
        Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
          (fun _ ↦ LaurentPolynomial k) →
        sinkOrNoExitCycleSubalgebra k V :=
    fun p ↦ ⟨sinkOrNoExitCycleMatrixHom k V p,
      (Set.ext_iff.mp (range_sinkOrNoExitCycleMatrixHom (k := k) (V := V)) _).mp ⟨p, rfl⟩⟩
  let hbij : Function.Bijective toSub :=
    ⟨fun p q h ↦ sinkOrNoExitCycleMatrixHom_injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨p, hp⟩ :=
         (Set.ext_iff.mp (range_sinkOrNoExitCycleMatrixHom (k := k) (V := V)) y).mpr hy
       exact ⟨p, Subtype.ext hp⟩⟩
  { Equiv.ofBijective toSub hbij with
    map_add' := fun p q ↦ Subtype.ext (map_add (sinkOrNoExitCycleMatrixHom k V) p q)
    map_mul' := fun p q ↦ Subtype.ext (map_mul (sinkOrNoExitCycleMatrixHom k V) p q)
    map_smul' := fun r p ↦ Subtype.ext (map_smul (sinkOrNoExitCycleMatrixHom k V) r p) }

@[simp, grind =] theorem sinkOrNoExitCycleMatrixEquiv_apply_val
    (p : Matrix.DirectSumFinSupp (SinkVertex V) SinkTargetPath (fun _ ↦ k) ×
      Matrix.DirectSumFinSupp (NoExitCycleClass V) NoExitTargetPath
        (fun _ ↦ LaurentPolynomial k)) :
    (sinkOrNoExitCycleMatrixEquiv k V p : RowFiniteLeavittPathAlgebra k V) =
      sinkOrNoExitCycleMatrixHom k V p := by rfl

@[simp] theorem sinkOrNoExitCycleMatrixHom_symm (y : sinkOrNoExitCycleSubalgebra k V) :
    sinkOrNoExitCycleMatrixHom k V ((sinkOrNoExitCycleMatrixEquiv k V).symm y) = y.1 :=
  congrArg Subtype.val ((sinkOrNoExitCycleMatrixEquiv k V).apply_symm_apply y)

end DisjointAndCombined

/-! ### 4. Concrete witnesses -/

section Witnesses

variable (k : Type w) [CommRing k]

/-- On `EdgelessPUnit`, the unique vertex is a sink, so `sinkIdeal k EdgelessPUnit = ⊤`. -/
theorem sinkIdeal_edgelessPUnit :
    sinkIdeal k EdgelessPUnit = ⊤ := by
  have hs : TauCeti.Quiver.IsSink EdgelessPUnit.base :=
    isSink_iff_isEmpty_star.mpr ⟨fun ⟨_, e⟩ ↦ PEmpty.elim e⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨F, hL, -⟩ := exists_finsetVertexSum_mul_eq k EdgelessPUnit x
  rw [← hL]
  refine (sinkIdeal k EdgelessPUnit).mul_mem_right _ _ ?_
  rw [finsetVertexSum_def]
  exact sink_twoSidedIdeal_sum_mem _ F _ fun v _ ↦ by
    cases v; exact vertex_mem_sinkIdeal k EdgelessPUnit hs

/-- On `WeightedRoseQuiver 1`, the unique vertex emits a loop, so
`sinkIdeal k (WeightedRoseQuiver 1) = ⊥`. -/
theorem sinkIdeal_weightedRoseOne :
    sinkIdeal k (WeightedRoseQuiver 1) = ⊥ := by
  rw [eq_bot_iff, sinkIdeal_def, TwoSidedIdeal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exfalso
  exact (hv.isEmpty_hom v).elim (0 : Fin 1)

/-- Concrete witness on `InfiniteEmitterTwoQuiver`: `sinkIdeal ℚ InfiniteEmitterTwoQuiver` is
strictly between `⊥` and `⊤`, is isomorphic to its matrix summand via `sinkMatrixEquiv`, and
separates the sink `true` (`vertex true ∈ sinkIdeal`) from the infinite emitter `false`
(`vertex false ∉ sinkIdeal`). -/
theorem witness_infiniteEmitterTwoQuiver :
    sinkIdeal ℚ InfiniteEmitterTwoQuiver ≠ ⊥ ∧
      sinkIdeal ℚ InfiniteEmitterTwoQuiver ≠ ⊤ ∧
      vertex (k := ℚ) (V := InfiniteEmitterTwoQuiver) true ∈ sinkIdeal ℚ InfiniteEmitterTwoQuiver ∧
      vertex (k := ℚ) (V := InfiniteEmitterTwoQuiver) false ∉ sinkIdeal ℚ InfiniteEmitterTwoQuiver ∧
      Nonempty (Matrix.DirectSumFinSupp (SinkVertex InfiniteEmitterTwoQuiver) SinkTargetPath
        (fun _ ↦ ℚ) ≃ₙₐ[ℚ] sinkSubalgebra ℚ InfiniteEmitterTwoQuiver) := by
  have htrue : vertex (k := ℚ) (V := InfiniteEmitterTwoQuiver) true ∈
      sinkIdeal ℚ InfiniteEmitterTwoQuiver :=
    vertex_mem_sinkIdeal ℚ InfiniteEmitterTwoQuiver isSink_infiniteEmitterTwoQuiver_true
  have hne_bot : sinkIdeal ℚ InfiniteEmitterTwoQuiver ≠ ⊥ := fun hbot ↦ by
    have hmem := hbot ▸ htrue
    rw [TwoSidedIdeal.mem_bot] at hmem
    exact vertex_ne_zero (k := ℚ) (V := InfiniteEmitterTwoQuiver) true hmem
  let vpFn : InfiniteEmitterTwoQuiver → ℚ := fun v ↦
    match (v : Bool) with
    | true => 0
    | false => 1
  let φ : RowFiniteLeavittPathAlgebra ℚ InfiniteEmitterTwoQuiver →ₙₐ[ℚ] ℚ :=
    lift (vp := vpFn)
      (ep := fun _ _ _ ↦ 0) (gp := fun _ _ _ ↦ 0)
      (h_idem := fun v ↦ by change Bool at v; cases v <;> simp [vpFn])
      (h_orth := fun u v huv ↦ by
        change Bool at u v
        cases u <;> cases v
        · exact absurd rfl huv
        · simp [vpFn]
        · simp [vpFn]
        · exact absurd rfl huv)
      (h_ve := fun _ _ _ ↦ mul_zero _)
      (h_ev := fun _ _ _ ↦ zero_mul _)
      (h_vg := fun _ _ _ ↦ mul_zero _)
      (h_gv := fun _ _ _ ↦ zero_mul _)
      (h_ck1_diag := fun {a b} e ↦ by
        change Bool at a b
        cases a <;> cases b
        · exact PEmpty.elim e
        · simp [vpFn]
        · exact PEmpty.elim e
        · exact PEmpty.elim e)
      (h_ck1_off := fun _ _ _ _ ↦ zero_mul _)
      (h_ck2 := fun u hu ↦ by
        exfalso
        change Bool at u
        cases u
        · exact hu.not_isInfiniteEmitter isInfiniteEmitter_infiniteEmitterTwoQuiver_false
        · exact hu.not_isSink isSink_infiniteEmitterTwoQuiver_true)
  have hfalse : vertex (k := ℚ) (V := InfiniteEmitterTwoQuiver) false ∉
      sinkIdeal ℚ InfiniteEmitterTwoQuiver := by
    have hle : sinkIdeal ℚ InfiniteEmitterTwoQuiver ≤ TwoSidedIdeal.ker φ := by
      rw [sinkIdeal_def, TwoSidedIdeal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, lift_vertex]
      change Bool at v
      cases v
      · exact False.elim (isInfiniteEmitter_infiniteEmitterTwoQuiver_false.not_isSink hv)
      · simp [vpFn]
    intro hmem
    let vFalse : InfiniteEmitterTwoQuiver := false
    have hker : φ (vertex (k := ℚ) (V := InfiniteEmitterTwoQuiver) vFalse) = 0 :=
      (TwoSidedIdeal.mem_ker _).mp (hle hmem)
    rw [lift_vertex] at hker
    simp [vpFn, vFalse] at hker
  have hne_top : sinkIdeal ℚ InfiniteEmitterTwoQuiver ≠ ⊤ := fun htop ↦
    hfalse (htop ▸ TwoSidedIdeal.mem_top _)
  exact ⟨hne_bot, hne_top, htrue, hfalse, ⟨sinkMatrixEquiv ℚ InfiniteEmitterTwoQuiver⟩⟩

end Witnesses

end RowFiniteLeavittPathAlgebra

end Quiver
