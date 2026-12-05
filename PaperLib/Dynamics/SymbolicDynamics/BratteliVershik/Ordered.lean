module

public import PaperLib.Dynamics.SymbolicDynamics.BratteliVershik.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered Bratteli Diagrams: Edge Orderings, Colexicographic Rank, and Extremal Sets

This module develops incoming-edge orderings `PaperLib.Dynamics.EdgeOrdering` on graded Bratteli
diagrams, opposite orderings `EdgeOrdering.op`, the recursive colexicographic root-path rank
bijection `EdgeOrdering.lexEquiv`, minimal/maximal finite paths `EdgeOrdering.minFinPath` and
`EdgeOrdering.maxFinPath`, and the extremal, eventually extremal, non-dense, and generic path loci
together with their measurability and tail-invariance properties.

## Main declarations

- `PaperLib.Dynamics.EdgeOrdering`, `PaperLib.Dynamics.EdgeOrdering.edgeRank`,
  `PaperLib.Dynamics.EdgeOrdering.IsMinEdge`, `PaperLib.Dynamics.EdgeOrdering.IsMaxEdge`,
  `PaperLib.Dynamics.EdgeOrdering.minInEdge`, `PaperLib.Dynamics.EdgeOrdering.maxInEdge`,
  `PaperLib.Dynamics.EdgeOrdering.minEdge`, `PaperLib.Dynamics.EdgeOrdering.maxEdge`,
  `PaperLib.Dynamics.EdgeOrdering.op`: incoming-edge orderings and opposite orderings.
- `PaperLib.Dynamics.EdgeOrdering.lexEquiv`, `PaperLib.Dynamics.EdgeOrdering.minFinPath`,
  `PaperLib.Dynamics.EdgeOrdering.maxFinPath`, `PaperLib.Dynamics.EdgeOrdering.lexEquiv_op`,
  `PaperLib.Dynamics.EdgeOrdering.lexEquiv_succ_lt_of_edgeRank_lt`: recursive colexicographic path
  rank bijection, extremal root paths, opposite-ordering reversal, and last-edge monotonicity.
- `PaperLib.Dynamics.BratteliDiagram.nonDensePaths`, `PaperLib.Dynamics.EdgeOrdering.minPaths`,
  `PaperLib.Dynamics.EdgeOrdering.maxPaths`, `PaperLib.Dynamics.EdgeOrdering.evMinPaths`,
  `PaperLib.Dynamics.EdgeOrdering.evMaxPaths`, `PaperLib.Dynamics.EdgeOrdering.exceptionalMinMax`,
  `PaperLib.Dynamics.EdgeOrdering.genericPaths`: extremal, eventually extremal, non-dense, and
  generic path loci with closedness, Borel measurability, and `tailSetoid`-invariance.
-/

public section

open Function MeasureTheory Set
open scoped Topology BigOperators

universe u v

namespace PaperLib.Dynamics

/-! ### 1. Edge orderings, opposite orderings, and colexicographic path rank -/

/-- An incoming-edge ordering on a graded Bratteli diagram `B`, assigning to every level `n : ℕ`
and target vertex `w : B.V (n + 1)` a bijection between `B.inEdges n w` and `Fin (B.inDeg n w)`. -/
@[ext]
structure EdgeOrdering (B : BratteliDiagram.{u, v}) : Type (max u v) where
  /-- Bijection labeling the incoming edges at vertex `w` by `Fin (B.inDeg n w)`. -/
  label : ∀ (n : ℕ) (w : B.V (n + 1)), B.inEdges n w ≃ Fin (B.inDeg n w)

/-- Every graded Bratteli diagram admits at least one incoming-edge ordering. -/
noncomputable instance instNonemptyEdgeOrdering (B : BratteliDiagram.{u, v}) :
    Nonempty (EdgeOrdering B) :=
  ⟨⟨fun n w ↦ (Finite.equivFin (B.inEdges n w)).trans (finCongr (B.inDeg_def n w).symm)⟩⟩

namespace EdgeOrdering

section EdgeAndPathOrder

variable {B : BratteliDiagram.{u, v}}

theorem ext_label {ξ₁ ξ₂ : EdgeOrdering B}
    (h : ∀ (n : ℕ) (w : B.V (n + 1)) (e : B.inEdges n w), ξ₁.label n w e = ξ₂.label n w e) :
    ξ₁ = ξ₂ :=
  EdgeOrdering.ext (funext fun n ↦ funext fun w ↦ Equiv.ext (h n w))

/-- Incoming-edge rank of `e : B.E n` inside `Fin (B.inDeg n (B.tgt n e))`. -/
def edgeRank (ξ : EdgeOrdering B) {n : ℕ} (e : B.E n) : Fin (B.inDeg n (B.tgt n e)) :=
  ξ.label n (B.tgt n e) ⟨e, rfl⟩

theorem edgeRank_def (ξ : EdgeOrdering B) {n : ℕ} (e : B.E n) :
    ξ.edgeRank e = ξ.label n (B.tgt n e) ⟨e, rfl⟩ := by rfl

@[simp, grind =]
theorem label_symm_edgeRank (ξ : EdgeOrdering B) {n : ℕ} (e : B.E n) :
    (ξ.label n (B.tgt n e)).symm (ξ.edgeRank e) = ⟨e, rfl⟩ :=
  (ξ.label n (B.tgt n e)).symm_apply_apply ⟨e, rfl⟩

@[simp, grind =]
theorem edgeRank_val_of_tgt_eq (ξ : EdgeOrdering B) {n : ℕ} {w : B.V (n + 1)}
    (e : B.inEdges n w) : (ξ.edgeRank e.1).val = (ξ.label n w e).val := by
  rcases e with ⟨e, rfl⟩; rfl

@[grind =]
theorem edgeRank_val_label_symm (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1))
    (i : Fin (B.inDeg n w)) : (ξ.edgeRank ((ξ.label n w).symm i).1).val = i.val := by
  rw [ξ.edgeRank_val_of_tgt_eq ((ξ.label n w).symm i), (ξ.label n w).apply_symm_apply]

theorem edgeRank_val_eq_iff (ξ : EdgeOrdering B) {n : ℕ} {e₁ e₂ : B.E n}
    (ht : B.tgt n e₁ = B.tgt n e₂) :
    (ξ.edgeRank e₁).val = (ξ.edgeRank e₂).val ↔ e₁ = e₂ := by
  refine ⟨fun hval ↦ ?_, fun h ↦ h ▸ rfl⟩
  let w := B.tgt n e₁
  have h1 : (ξ.label n w ⟨e₁, rfl⟩).val = (ξ.label n w ⟨e₂, ht.symm⟩).val := by
    rw [← ξ.edgeRank_val_of_tgt_eq ⟨e₁, rfl⟩, ← ξ.edgeRank_val_of_tgt_eq ⟨e₂, ht.symm⟩, hval]
  exact congrArg Subtype.val ((ξ.label n w).injective (Fin.ext h1))

/-- An edge `e : B.E n` is `ξ`-minimal if its incoming rank at `B.tgt n e` is `0`. -/
def IsMinEdge (ξ : EdgeOrdering B) (n : ℕ) (e : B.E n) : Prop :=
  (ξ.edgeRank e).val = 0

theorem isMinEdge_def (ξ : EdgeOrdering B) (n : ℕ) (e : B.E n) :
    ξ.IsMinEdge n e = ((ξ.edgeRank e).val = 0) := by rfl

theorem isMinEdge_iff {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.IsMinEdge n e ↔ (ξ.edgeRank e).val = 0 := by rfl

/-- An edge `e : B.E n` is `ξ`-maximal if its incoming rank at `B.tgt n e` is
`B.inDeg n (B.tgt n e) - 1`. -/
def IsMaxEdge (ξ : EdgeOrdering B) (n : ℕ) (e : B.E n) : Prop :=
  (ξ.edgeRank e).val + 1 = B.inDeg n (B.tgt n e)

theorem isMaxEdge_def (ξ : EdgeOrdering B) (n : ℕ) (e : B.E n) :
    ξ.IsMaxEdge n e = ((ξ.edgeRank e).val + 1 = B.inDeg n (B.tgt n e)) := by rfl

theorem isMaxEdge_iff {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.IsMaxEdge n e ↔ (ξ.edgeRank e).val + 1 = B.inDeg n (B.tgt n e) := by rfl

/-- The `ξ`-minimal incoming edge in `B.inEdges n w` at vertex `w : B.V (n + 1)`. -/
noncomputable def minInEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) : B.inEdges n w :=
  (ξ.label n w).symm ⟨0, B.inDeg_pos n w⟩

theorem minInEdge_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.minInEdge n w = (ξ.label n w).symm ⟨0, B.inDeg_pos n w⟩ := by rfl

/-- The `ξ`-maximal incoming edge in `B.inEdges n w` at vertex `w : B.V (n + 1)`. -/
noncomputable def maxInEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) : B.inEdges n w :=
  (ξ.label n w).symm ⟨B.inDeg n w - 1, Nat.sub_lt (B.inDeg_pos n w) Nat.one_pos⟩

theorem maxInEdge_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.maxInEdge n w =
      (ξ.label n w).symm ⟨B.inDeg n w - 1, Nat.sub_lt (B.inDeg_pos n w) Nat.one_pos⟩ := by rfl

/-- Underlying `ξ`-minimal incoming edge in `B.E n` with target `w : B.V (n + 1)`. -/
noncomputable def minEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) : B.E n :=
  (ξ.minInEdge n w).1

theorem minEdge_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.minEdge n w = (ξ.minInEdge n w).1 := by rfl

/-- Underlying `ξ`-maximal incoming edge in `B.E n` with target `w : B.V (n + 1)`. -/
noncomputable def maxEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) : B.E n :=
  (ξ.maxInEdge n w).1

theorem maxEdge_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.maxEdge n w = (ξ.maxInEdge n w).1 := by rfl

@[simp, grind =]
theorem tgt_minEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    B.tgt n (ξ.minEdge n w) = w := (ξ.minInEdge n w).2

@[simp, grind =]
theorem tgt_maxEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    B.tgt n (ξ.maxEdge n w) = w := (ξ.maxInEdge n w).2

@[simp]
theorem isMinEdge_minEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.IsMinEdge n (ξ.minEdge n w) := by
  rw [isMinEdge_iff, minEdge_def, minInEdge_def, ξ.edgeRank_val_label_symm]

@[simp]
theorem isMaxEdge_maxEdge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.IsMaxEdge n (ξ.maxEdge n w) := by
  rw [isMaxEdge_iff]
  have hv : (ξ.edgeRank (ξ.maxEdge n w)).val = B.inDeg n w - 1 := by
    rw [maxEdge_def, maxInEdge_def, ξ.edgeRank_val_label_symm]
  rw [hv, ξ.tgt_maxEdge]
  exact Nat.sub_add_cancel (B.inDeg_pos n w)

/-- An edge `e : B.E n` is `ξ`-minimal if and only if it equals `ξ.minEdge n (B.tgt n e)`. -/
theorem isMinEdge_iff_eq_minEdge {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.IsMinEdge n e ↔ e = ξ.minEdge n (B.tgt n e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (ξ.edgeRank_val_eq_iff (ξ.tgt_minEdge n (B.tgt n e)).symm).1 ?_
    rw [isMinEdge_iff.1 h, minEdge_def, minInEdge_def, ξ.edgeRank_val_label_symm]
  · rw [isMinEdge_iff]
    have hval := (ξ.edgeRank_val_eq_iff (ξ.tgt_minEdge n (B.tgt n e)).symm).2 h
    rwa [minEdge_def, minInEdge_def, ξ.edgeRank_val_label_symm] at hval

/-- An edge `e : B.E n` is `ξ`-maximal if and only if it equals `ξ.maxEdge n (B.tgt n e)`. -/
theorem isMaxEdge_iff_eq_maxEdge {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.IsMaxEdge n e ↔ e = ξ.maxEdge n (B.tgt n e) := by
  have hpos := B.inDeg_pos n (B.tgt n e)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (ξ.edgeRank_val_eq_iff (ξ.tgt_maxEdge n (B.tgt n e)).symm).1 ?_
    rw [maxEdge_def, maxInEdge_def, ξ.edgeRank_val_label_symm]; dsimp only
    have hm := isMaxEdge_iff.1 h; omega
  · rw [isMaxEdge_iff]
    have hval := (ξ.edgeRank_val_eq_iff (ξ.tgt_maxEdge n (B.tgt n e)).symm).2 h
    rw [maxEdge_def, maxInEdge_def, ξ.edgeRank_val_label_symm] at hval; dsimp only at hval
    omega

/-- Opposite incoming-edge ordering `ξ.op`, reversing the incoming-edge order at every vertex via
`Fin.revPerm`. -/
noncomputable def op (ξ : EdgeOrdering B) : EdgeOrdering B where
  label n w := (ξ.label n w).trans Fin.revPerm

theorem op_def (ξ : EdgeOrdering B) :
    ξ.op = ⟨fun n w ↦ (ξ.label n w).trans Fin.revPerm⟩ := by rfl

@[simp, grind =]
theorem op_label_apply (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) (e : B.inEdges n w) :
    ξ.op.label n w e = (ξ.label n w e).rev := by rfl

@[simp, grind =]
theorem op_label_symm_apply (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1))
    (i : Fin (B.inDeg n w)) : (ξ.op.label n w).symm i = (ξ.label n w).symm i.rev := by rfl

@[simp, grind =]
theorem op_op (ξ : EdgeOrdering B) : ξ.op.op = ξ :=
  ext_label fun _ _ _ ↦ Fin.rev_rev _

@[simp, grind =]
theorem edgeRank_op (ξ : EdgeOrdering B) {n : ℕ} (e : B.E n) :
    ξ.op.edgeRank e = (ξ.edgeRank e).rev := by rfl

@[simp, grind =]
theorem isMinEdge_op_iff {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.op.IsMinEdge n e ↔ ξ.IsMaxEdge n e := by
  rw [isMinEdge_iff, isMaxEdge_iff, edgeRank_op, Fin.val_rev]
  have hlt := (ξ.edgeRank e).isLt
  omega

@[simp, grind =]
theorem isMaxEdge_op_iff {ξ : EdgeOrdering B} {n : ℕ} {e : B.E n} :
    ξ.op.IsMaxEdge n e ↔ ξ.IsMinEdge n e := by
  rw [← isMinEdge_op_iff, op_op]

@[simp, grind =]
theorem minInEdge_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.op.minInEdge n w = ξ.maxInEdge n w := by
  rw [minInEdge_def, maxInEdge_def, op_label_symm_apply]
  congr 1

@[simp, grind =]
theorem maxInEdge_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.op.maxInEdge n w = ξ.minInEdge n w := by
  simpa using (ξ.op.minInEdge_op n w).symm

@[simp, grind =]
theorem minEdge_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.op.minEdge n w = ξ.maxEdge n w :=
  congrArg Subtype.val (ξ.minInEdge_op n w)

@[simp, grind =]
theorem maxEdge_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    ξ.op.maxEdge n w = ξ.minEdge n w :=
  congrArg Subtype.val (ξ.maxInEdge_op n w)

private lemma dim_succ_eq_sum_label (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) :
    B.dim (n + 1) w =
      ∑ i : Fin (B.inDeg n w), B.dim n (B.src n ((ξ.label n w).symm i).1) := by
  let _ : Fintype (B.inEdges n w) := Fintype.ofFinite (B.inEdges n w)
  rw [B.dim_succ_eq_sum n w]
  exact ((ξ.label n w).symm.sum_comp (fun e : B.inEdges n w ↦ B.dim n (B.src n e.1))).symm

private lemma sum_fin_castLE_eq_sum_Iio {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    (∑ j : Fin i.1, d (Fin.castLE i.2.le j)) = ∑ j ∈ Finset.Iio i, d j := by
  refine Finset.sum_bij (fun (j : Fin i.1) _ ↦ Fin.castLE i.2.le j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Iio.2 j.2
  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk; exact ⟨⟨k.1, Fin.lt_def.1 (Finset.mem_Iio.1 hk)⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma sum_univ_eq_Iio_add_self_add_Ioi {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    (∑ j : Fin m, d j) = (∑ j ∈ Finset.Iio i, d j) + d i + (∑ j ∈ Finset.Ioi i, d j) := by
  have hdisj₁ : Disjoint (Finset.Iio i) {i} := by simp
  have hdisj₂ : Disjoint (Finset.Iio i ∪ {i}) (Finset.Ioi i) := by
    rw [Finset.disjoint_left]
    intro j hj hgt
    rcases Finset.mem_union.1 hj with hlt | heq
    · exact lt_asymm (Finset.mem_Iio.1 hlt) (Finset.mem_Ioi.1 hgt)
    · rw [Finset.mem_singleton.1 heq] at hgt; exact lt_irrefl _ (Finset.mem_Ioi.1 hgt)
  have huniv : (Finset.univ : Finset (Fin m)) = (Finset.Iio i ∪ {i}) ∪ Finset.Ioi i := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
      Finset.mem_Ioi, true_iff, or_assoc]
    exact lt_trichotomy j i
  rw [huniv, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, Finset.sum_singleton]

/-- Recursive colexicographic rank bijection `B.FinPath n w ≃ Fin (B.dim n w)` induced by an
incoming-edge ordering `ξ : EdgeOrdering B`. -/
noncomputable def lexEquiv (ξ : EdgeOrdering B) :
    ∀ (n : ℕ) (w : B.V n), B.FinPath n w ≃ Fin (B.dim n w)
  | 0, w =>
    { toFun := fun _ ↦ ⟨0, B.dim_pos 0 w⟩
      invFun := fun _ ↦ (B.finPathZeroUnique w).default
      left_inv := fun p ↦ ((B.finPathZeroUnique w).uniq p).symm
      right_inv := fun i ↦ Fin.ext (Nat.lt_one_iff.1 (by simpa using i.2)).symm }
  | n + 1, w =>
    let stepLabel :
        (Σ e : B.inEdges n w, Fin (B.dim n (B.src n e.1))) ≃
          (Σ i : Fin (B.inDeg n w), Fin (B.dim n (B.src n ((ξ.label n w).symm i).1))) :=
      { toFun := fun er ↦ ⟨ξ.label n w er.1, er.2.cast (by simp)⟩
        invFun := fun ir ↦ ⟨(ξ.label n w).symm ir.1, ir.2⟩
        left_inv := fun ⟨e, r⟩ ↦ Sigma.ext ((ξ.label n w).symm_apply_apply e)
          ((Fin.heq_ext_iff (by simp)).2 rfl)
        right_inv := fun ⟨i, r⟩ ↦ Sigma.ext ((ξ.label n w).apply_symm_apply i)
          ((Fin.heq_ext_iff (by simp)).2 rfl) }
    ((B.finPathSuccEquiv n w).trans
      (Equiv.sigmaCongrRight fun e ↦ ξ.lexEquiv n (B.src n e.1))).trans
      ((stepLabel.trans finSigmaFinEquiv).trans
        (finCongr (dim_succ_eq_sum_label ξ n w).symm))

@[simp, grind =]
theorem lexEquiv_zero_val (ξ : EdgeOrdering B) (w : B.V 0) (p : B.FinPath 0 w) :
    (ξ.lexEquiv 0 w p).val = 0 := by rfl

theorem lexEquiv_succ_val (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1))
    (p : B.FinPath (n + 1) w) :
    (ξ.lexEquiv (n + 1) w p).val =
      (∑ j ∈ Finset.Iio (ξ.label n w (B.finPathSuccEquiv n w p).1),
        B.dim n (B.src n ((ξ.label n w).symm j).1)) +
        (ξ.lexEquiv n (B.src n (B.finPathSuccEquiv n w p).1.1)
          (B.finPathSuccEquiv n w p).2).val := by
  simp only [lexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
    Equiv.sigmaCongrRight_apply, Equiv.coe_fn_mk]
  exact congrArg (· + _)
    (sum_fin_castLE_eq_sum_Iio (fun j ↦ B.dim n (B.src n ((ξ.label n w).symm j).1))
      (ξ.label n w (B.finPathSuccEquiv n w p).1))

/-- Transporting `ξ.lexEquiv n` along `w₁ = w₂` preserves the underlying `ℕ` rank. -/
theorem lexEquiv_val_heq (ξ : EdgeOrdering B) {n : ℕ} {w₁ w₂ : B.V n} (hw : w₁ = w₂)
    {p₁ : B.FinPath n w₁} {p₂ : B.FinPath n w₂} (hp : p₁.1 = p₂.1) :
    (ξ.lexEquiv n w₁ p₁).val = (ξ.lexEquiv n w₂ p₂).val := by
  subst hw
  have : p₁ = p₂ := Subtype.ext hp
  subst this
  rfl

/-- The unique `ξ`-minimal finite root path terminating at `w : B.V n`. -/
noncomputable def minFinPath (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) : B.FinPath n w :=
  (ξ.lexEquiv n w).symm ⟨0, B.dim_pos n w⟩

theorem minFinPath_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    ξ.minFinPath n w = (ξ.lexEquiv n w).symm ⟨0, B.dim_pos n w⟩ := by rfl

@[simp, grind =]
theorem lexEquiv_minFinPath_val (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    (ξ.lexEquiv n w (ξ.minFinPath n w)).val = 0 := by
  rw [minFinPath_def, (ξ.lexEquiv n w).apply_symm_apply]

theorem lexEquiv_val_eq_zero_iff {ξ : EdgeOrdering B} {n : ℕ} {w : B.V n} {p : B.FinPath n w} :
    (ξ.lexEquiv n w p).val = 0 ↔ p = ξ.minFinPath n w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ξ.lexEquiv_minFinPath_val n w⟩
  rw [minFinPath_def, ← (ξ.lexEquiv n w).symm_apply_apply p]
  exact congrArg (ξ.lexEquiv n w).symm (Fin.ext h)

private lemma lexEquiv_val_eq_zero_iff_forall_isMinEdge (ξ : EdgeOrdering B) :
    ∀ (n : ℕ) (w : B.V n) (p : B.FinPath n w),
      (ξ.lexEquiv n w p).val = 0 ↔ ∀ k : Fin n, ξ.IsMinEdge k.1 (p.1.edge k)
  | 0, _, _ => ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ rfl⟩
  | n + 1, w, p => by
    rw [ξ.lexEquiv_succ_val n w p, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
      ξ.lexEquiv_val_eq_zero_iff_forall_isMinEdge n _ (B.finPathSuccEquiv n w p).2,
      Fin.forall_fin_succ']
    let e := (B.finPathSuccEquiv n w p).1
    let i := ξ.label n w e
    have hi_zero :
        (∀ j ∈ Finset.Iio i, B.dim n (B.src n ((ξ.label n w).symm j).1) = 0) ↔
          ξ.IsMinEdge n e.1 := by
      rw [isMinEdge_iff, ξ.edgeRank_val_of_tgt_eq e]
      refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
      · by_contra hne
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
        have hlt : (⟨0, hpos.trans i.2⟩ : Fin (B.inDeg n w)) < i := Fin.lt_def.2 hpos
        exact (B.dim_pos n _).ne' (h _ (Finset.mem_Iio.2 hlt))
      · exact absurd (Finset.mem_Iio.1 hj) (by change ¬ j.val < i.val; omega)
    rw [hi_zero, and_comm]
    rfl

theorem eq_minFinPath_iff {ξ : EdgeOrdering B} {n : ℕ} {w : B.V n} {p : B.FinPath n w} :
    p = ξ.minFinPath n w ↔ ∀ k : Fin n, ξ.IsMinEdge k.1 (p.1.edge k) :=
  ξ.lexEquiv_val_eq_zero_iff.symm.trans (ξ.lexEquiv_val_eq_zero_iff_forall_isMinEdge n w p)

@[simp]
theorem isMinEdge_minFinPath_edge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) (k : Fin n) :
    ξ.IsMinEdge k.1 ((ξ.minFinPath n w).1.edge k) :=
  ξ.eq_minFinPath_iff.1 rfl k

theorem lexEquiv_op_val_add (ξ : EdgeOrdering B) :
    ∀ (n : ℕ) (w : B.V n) (p : B.FinPath n w),
      (ξ.op.lexEquiv n w p).val + (ξ.lexEquiv n w p).val + 1 = B.dim n w
  | 0, w, _ => by simp
  | n + 1, w, p => by
    rw [ξ.op.lexEquiv_succ_val n w p, ξ.lexEquiv_succ_val n w p, dim_succ_eq_sum_label ξ n w]
    let e := (B.finPathSuccEquiv n w p).1
    let q := (B.finPathSuccEquiv n w p).2
    let i := ξ.label n w e
    let d : Fin (B.inDeg n w) → ℕ := fun j ↦ B.dim n (B.src n ((ξ.label n w).symm j).1)
    have hsum_op :
        (∑ j ∈ Finset.Iio (ξ.op.label n w e),
          B.dim n (B.src n ((ξ.op.label n w).symm j).1)) = ∑ j ∈ Finset.Ioi i, d j := by
      rw [op_label_apply]
      refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ioi.2 (Fin.lt_rev_iff.1 (Finset.mem_Iio.1 hj))
      · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
      · intro k hk
        exact ⟨k.rev, Finset.mem_Iio.2 (Fin.rev_lt_rev.2 (Finset.mem_Ioi.1 hk)), Fin.rev_rev k⟩
      · intro j _; rw [op_label_symm_apply]
    have hdi : B.dim n (B.src n e.1) = d i := by
      dsimp only [d, i]; rw [(ξ.label n w).symm_apply_apply]
    have hih := ξ.lexEquiv_op_val_add n (B.src n e.1) q
    rw [hsum_op, sum_univ_eq_Iio_add_self_add_Ioi d i, ← hdi]
    change (∑ j ∈ Finset.Ioi i, d j) + (ξ.op.lexEquiv n (B.src n e.1) q).val +
        ((∑ j ∈ Finset.Iio i, d j) + (ξ.lexEquiv n (B.src n e.1) q).val) + 1 =
      (∑ j ∈ Finset.Iio i, d j) + B.dim n (B.src n e.1) + (∑ j ∈ Finset.Ioi i, d j)
    omega

@[simp, grind =]
theorem lexEquiv_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) (p : B.FinPath n w) :
    ξ.op.lexEquiv n w p = (ξ.lexEquiv n w p).rev := by
  ext
  rw [Fin.val_rev]
  have h := ξ.lexEquiv_op_val_add n w p
  omega

/-- The unique `ξ`-maximal finite root path terminating at `w : B.V n`. -/
noncomputable def maxFinPath (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) : B.FinPath n w :=
  (ξ.lexEquiv n w).symm ⟨B.dim n w - 1, Nat.sub_lt (B.dim_pos n w) Nat.one_pos⟩

theorem maxFinPath_def (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    ξ.maxFinPath n w =
      (ξ.lexEquiv n w).symm ⟨B.dim n w - 1, Nat.sub_lt (B.dim_pos n w) Nat.one_pos⟩ := by rfl

@[simp, grind =]
theorem lexEquiv_maxFinPath_val (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    (ξ.lexEquiv n w (ξ.maxFinPath n w)).val = B.dim n w - 1 := by
  rw [maxFinPath_def, (ξ.lexEquiv n w).apply_symm_apply]

@[simp, grind =]
theorem minFinPath_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    ξ.op.minFinPath n w = ξ.maxFinPath n w := by
  apply (ξ.op.lexEquiv n w).injective
  ext
  rw [ξ.op.lexEquiv_minFinPath_val, ξ.lexEquiv_op, Fin.val_rev, ξ.lexEquiv_maxFinPath_val]
  have hpos := B.dim_pos n w
  omega

@[simp, grind =]
theorem maxFinPath_op (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) :
    ξ.op.maxFinPath n w = ξ.minFinPath n w := by
  simpa using (ξ.op.minFinPath_op n w).symm

theorem lexEquiv_val_succ_eq_dim_iff {ξ : EdgeOrdering B} {n : ℕ} {w : B.V n}
    {p : B.FinPath n w} :
    (ξ.lexEquiv n w p).val + 1 = B.dim n w ↔ p = ξ.maxFinPath n w := by
  have hpos := B.dim_pos n w
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [maxFinPath_def, ← (ξ.lexEquiv n w).symm_apply_apply p]
    exact congrArg (ξ.lexEquiv n w).symm (Fin.ext (by dsimp only; omega))
  · rw [h, ξ.lexEquiv_maxFinPath_val]
    omega

theorem eq_maxFinPath_iff {ξ : EdgeOrdering B} {n : ℕ} {w : B.V n} {p : B.FinPath n w} :
    p = ξ.maxFinPath n w ↔ ∀ k : Fin n, ξ.IsMaxEdge k.1 (p.1.edge k) := by
  rw [← ξ.minFinPath_op, ξ.op.eq_minFinPath_iff]
  exact forall_congr' fun k ↦ ξ.isMinEdge_op_iff

@[simp]
theorem isMaxEdge_maxFinPath_edge (ξ : EdgeOrdering B) (n : ℕ) (w : B.V n) (k : Fin n) :
    ξ.IsMaxEdge k.1 ((ξ.maxFinPath n w).1.edge k) :=
  ξ.eq_maxFinPath_iff.1 rfl k

theorem lexEquiv_succ_lt_of_edgeRank_lt (ξ : EdgeOrdering B) {n : ℕ} {w : B.V (n + 1)}
    {p₁ p₂ : B.FinPath (n + 1) w}
    (hlt : (ξ.edgeRank (p₁.1.edge (Fin.last n))).val <
      (ξ.edgeRank (p₂.1.edge (Fin.last n))).val) :
    (ξ.lexEquiv (n + 1) w p₁).val < (ξ.lexEquiv (n + 1) w p₂).val := by
  rw [ξ.lexEquiv_succ_val n w p₁, ξ.lexEquiv_succ_val n w p₂]
  let e₁ := (B.finPathSuccEquiv n w p₁).1
  let e₂ := (B.finPathSuccEquiv n w p₂).1
  let q₁ := (B.finPathSuccEquiv n w p₁).2
  let i₁ := ξ.label n w e₁
  let i₂ := ξ.label n w e₂
  let d : Fin (B.inDeg n w) → ℕ := fun j ↦ B.dim n (B.src n ((ξ.label n w).symm j).1)
  have hi : i₁ < i₂ := by
    change i₁.val < i₂.val
    rw [← ξ.edgeRank_val_of_tgt_eq e₁, ← ξ.edgeRank_val_of_tgt_eq e₂]
    exact hlt
  have hsub : insert i₁ (Finset.Iio i₁) ⊆ Finset.Iio i₂ := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact Finset.mem_Iio.2 hi
    · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hj').trans hi)
  have hle_sum : (∑ j ∈ Finset.Iio i₁, d j) + d i₁ ≤ ∑ j ∈ Finset.Iio i₂, d j := by
    rw [add_comm, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset hsub
  have hr₁ : (ξ.lexEquiv n (B.src n e₁.1) q₁).val < d i₁ := by
    have hlt' := (ξ.lexEquiv n (B.src n e₁.1) q₁).2
    dsimp only [d, i₁]; rwa [(ξ.label n w).symm_apply_apply]
  change (∑ j ∈ Finset.Iio i₁, d j) + (ξ.lexEquiv n (B.src n e₁.1) q₁).val <
    (∑ j ∈ Finset.Iio i₂, d j) + _
  omega

theorem edgeRank_lt_of_ne_of_lexEquiv_succ_le (ξ : EdgeOrdering B) {n : ℕ} {w : B.V (n + 1)}
    {p₁ p₂ : B.FinPath (n + 1) w}
    (hne : p₁.1.edge (Fin.last n) ≠ p₂.1.edge (Fin.last n))
    (hle : (ξ.lexEquiv (n + 1) w p₁).val ≤ (ξ.lexEquiv (n + 1) w p₂).val) :
    (ξ.edgeRank (p₁.1.edge (Fin.last n))).val <
      (ξ.edgeRank (p₂.1.edge (Fin.last n))).val := by
  let e₁ := (B.finPathSuccEquiv n w p₁).1
  let e₂ := (B.finPathSuccEquiv n w p₂).1
  have hval_ne :
      (ξ.edgeRank (p₁.1.edge (Fin.last n))).val ≠ (ξ.edgeRank (p₂.1.edge (Fin.last n))).val :=
    fun heq ↦ hne ((ξ.edgeRank_val_eq_iff (e₁.2.trans e₂.2.symm)).1 heq)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hlt
  · exact absurd (ξ.lexEquiv_succ_lt_of_edgeRank_lt hgt) (not_lt.2 hle)

theorem exists_finPath_src_last_eq (B : BratteliDiagram.{u, v}) {n : ℕ} {w : B.V (n + 1)}
    {u : B.V n} (hu : u ∈ B.sourceSet w) :
    ∃ p : B.FinPath (n + 1) w, B.src n (p.1.edge (Fin.last n)) = u := by
  obtain ⟨e, he_src, he_tgt⟩ := B.mem_sourceSet_iff.1 hu
  obtain ⟨q⟩ := B.instNonemptyFinPath n u
  let q' : B.FinPath n (B.src n e) := ⟨q.1, q.2.trans he_src.symm⟩
  refine ⟨(B.finPathSuccEquiv n w).symm ⟨⟨e, he_tgt⟩, q'⟩, ?_⟩
  simpa using he_src

end EdgeAndPathOrder

end EdgeOrdering

/-! ### 2. Extremal, eventually extremal, non-dense, and generic path loci -/

namespace BratteliDiagram

/-- Set of infinite paths whose tail orbit is not dense in `B.PathSpace`. -/
def nonDensePaths (B : BratteliDiagram.{u, v}) : Set B.PathSpace :=
  {x | ¬ Dense (B.tailOrbit x)}

theorem nonDensePaths_def (B : BratteliDiagram.{u, v}) :
    B.nonDensePaths = {x | ¬ Dense (B.tailOrbit x)} := by rfl

@[simp, grind =]
theorem mem_nonDensePaths_iff {B : BratteliDiagram.{u, v}} {x : B.PathSpace} :
    x ∈ B.nonDensePaths ↔ ¬ Dense (B.tailOrbit x) := by rfl

/-- `B.nonDensePaths` is invariant under `B.tailSetoid`. -/
theorem isInvariantSet_nonDensePaths (B : BratteliDiagram.{u, v}) :
    B.tailSetoid.IsInvariantSet B.nonDensePaths := by
  intro x y hxy hx hy
  have horb : B.tailOrbit y = B.tailOrbit x := by
    ext z
    simp only [BratteliDiagram.mem_tailOrbit_iff]
    exact ⟨fun hyz ↦ B.tailSetoid.trans hxy hyz,
      fun hxz ↦ B.tailSetoid.trans (B.tailSetoid.symm hxy) hxz⟩
  exact hx (horb ▸ hy)

end BratteliDiagram

namespace EdgeOrdering

section ExtremalSets

variable {B : BratteliDiagram.{u, v}}

/-- Set of all-`ξ`-minimal infinite paths in `B.PathSpace`. -/
def minPaths (ξ : EdgeOrdering B) : Set B.PathSpace :=
  {x | ∀ n : ℕ, ξ.IsMinEdge n (x.edge n)}

theorem minPaths_def (ξ : EdgeOrdering B) :
    ξ.minPaths = {x | ∀ n : ℕ, ξ.IsMinEdge n (x.edge n)} := by rfl

@[grind =]
theorem mem_minPaths_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.minPaths ↔ ∀ n : ℕ, ξ.IsMinEdge n (x.edge n) := by rfl

/-- Set of all-`ξ`-maximal infinite paths in `B.PathSpace`. -/
def maxPaths (ξ : EdgeOrdering B) : Set B.PathSpace :=
  {x | ∀ n : ℕ, ξ.IsMaxEdge n (x.edge n)}

theorem maxPaths_def (ξ : EdgeOrdering B) :
    ξ.maxPaths = {x | ∀ n : ℕ, ξ.IsMaxEdge n (x.edge n)} := by rfl

@[grind =]
theorem mem_maxPaths_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.maxPaths ↔ ∀ n : ℕ, ξ.IsMaxEdge n (x.edge n) := by rfl

/-- Set of eventually `ξ`-minimal infinite paths in `B.PathSpace`. -/
def evMinPaths (ξ : EdgeOrdering B) : Set B.PathSpace :=
  {x | ∃ N : ℕ, ∀ n ≥ N, ξ.IsMinEdge n (x.edge n)}

theorem evMinPaths_def (ξ : EdgeOrdering B) :
    ξ.evMinPaths = {x | ∃ N : ℕ, ∀ n ≥ N, ξ.IsMinEdge n (x.edge n)} := by rfl

@[grind =]
theorem mem_evMinPaths_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.evMinPaths ↔ ∃ N : ℕ, ∀ n ≥ N, ξ.IsMinEdge n (x.edge n) := by rfl

/-- Set of eventually `ξ`-maximal infinite paths in `B.PathSpace`. -/
def evMaxPaths (ξ : EdgeOrdering B) : Set B.PathSpace :=
  {x | ∃ N : ℕ, ∀ n ≥ N, ξ.IsMaxEdge n (x.edge n)}

theorem evMaxPaths_def (ξ : EdgeOrdering B) :
    ξ.evMaxPaths = {x | ∃ N : ℕ, ∀ n ≥ N, ξ.IsMaxEdge n (x.edge n)} := by rfl

@[grind =]
theorem mem_evMaxPaths_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.evMaxPaths ↔ ∃ N : ℕ, ∀ n ≥ N, ξ.IsMaxEdge n (x.edge n) := by rfl

/-- Exceptional set `X'_ξ = E_min(ξ) ∪ E_max(ξ)` of eventually `ξ`-extremal paths. -/
def exceptionalMinMax (ξ : EdgeOrdering B) : Set B.PathSpace :=
  ξ.evMinPaths ∪ ξ.evMaxPaths

theorem exceptionalMinMax_def (ξ : EdgeOrdering B) :
    ξ.exceptionalMinMax = ξ.evMinPaths ∪ ξ.evMaxPaths := by rfl

@[simp, grind =]
theorem mem_exceptionalMinMax_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.exceptionalMinMax ↔ x ∈ ξ.evMinPaths ∨ x ∈ ξ.evMaxPaths := by rfl

/-- Generic locus `X(ξ)` of paths with dense tail orbit outside `ξ.exceptionalMinMax`. -/
def genericPaths (ξ : EdgeOrdering B) : Set B.PathSpace :=
  {x | Dense (B.tailOrbit x) ∧ x ∉ ξ.exceptionalMinMax}

theorem genericPaths_def (ξ : EdgeOrdering B) :
    ξ.genericPaths = {x | Dense (B.tailOrbit x) ∧ x ∉ ξ.exceptionalMinMax} := by rfl

@[simp, grind =]
theorem mem_genericPaths_iff {ξ : EdgeOrdering B} {x : B.PathSpace} :
    x ∈ ξ.genericPaths ↔ Dense (B.tailOrbit x) ∧ x ∉ ξ.exceptionalMinMax := by rfl

@[simp] theorem op_minPaths (ξ : EdgeOrdering B) : ξ.op.minPaths = ξ.maxPaths := by
  ext; simp [mem_minPaths_iff, mem_maxPaths_iff]

@[simp] theorem op_maxPaths (ξ : EdgeOrdering B) : ξ.op.maxPaths = ξ.minPaths := by
  ext; simp [mem_maxPaths_iff, mem_minPaths_iff]

@[simp] theorem op_evMinPaths (ξ : EdgeOrdering B) : ξ.op.evMinPaths = ξ.evMaxPaths := by
  ext; simp [mem_evMinPaths_iff, mem_evMaxPaths_iff]

@[simp] theorem op_evMaxPaths (ξ : EdgeOrdering B) : ξ.op.evMaxPaths = ξ.evMinPaths := by
  ext; simp [mem_evMaxPaths_iff, mem_evMinPaths_iff]

@[simp] theorem op_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.op.exceptionalMinMax = ξ.exceptionalMinMax := by ext; simp [or_comm]

@[simp] theorem op_genericPaths (ξ : EdgeOrdering B) : ξ.op.genericPaths = ξ.genericPaths := by
  ext; simp

theorem minPaths_subset_evMinPaths (ξ : EdgeOrdering B) : ξ.minPaths ⊆ ξ.evMinPaths :=
  fun _ hx ↦ ⟨0, fun n _ ↦ hx n⟩

theorem maxPaths_subset_evMaxPaths (ξ : EdgeOrdering B) : ξ.maxPaths ⊆ ξ.evMaxPaths :=
  fun _ hx ↦ ⟨0, fun n _ ↦ hx n⟩

theorem evMinPaths_subset_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.evMinPaths ⊆ ξ.exceptionalMinMax := subset_union_left

theorem evMaxPaths_subset_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.evMaxPaths ⊆ ξ.exceptionalMinMax := subset_union_right

theorem minPaths_subset_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.minPaths ⊆ ξ.exceptionalMinMax :=
  ξ.minPaths_subset_evMinPaths.trans ξ.evMinPaths_subset_exceptionalMinMax

theorem maxPaths_subset_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.maxPaths ⊆ ξ.exceptionalMinMax :=
  ξ.maxPaths_subset_evMaxPaths.trans ξ.evMaxPaths_subset_exceptionalMinMax

theorem genericPaths_subset_compl_exceptionalMinMax (ξ : EdgeOrdering B) :
    ξ.genericPaths ⊆ ξ.exceptionalMinMaxᶜ := fun _ hx ↦ hx.2

lemma isOpen_edge_prop (B : BratteliDiagram.{u, v}) (k : ℕ) (P : B.E k → Prop) :
    IsOpen {x : B.PathSpace | P (x.edge k)} := by
  rw [B.isOpen_iff_forall_exists_cylinder]
  intro x hx
  refine ⟨k + 1, fun z hz ↦ ?_⟩
  have hzk : z.edge k = x.edge k := by
    have he := congrArg (fun r : B.RootPath (k + 1) ↦ r.edge (Fin.last k))
      (BratteliDiagram.mem_cylinder_iff.1 hz)
    simpa using he
  simpa [hzk] using hx

/-- The set `ξ.minPaths` of all-`ξ`-minimal infinite paths is closed in `B.PathSpace`. -/
theorem isClosed_minPaths (ξ : EdgeOrdering B) : IsClosed ξ.minPaths := by
  rw [← isOpen_compl_iff]
  have hcompl : ξ.minPathsᶜ = ⋃ k : ℕ, {x : B.PathSpace | ¬ ξ.IsMinEdge k (x.edge k)} := by
    ext x; simp [mem_minPaths_iff]
  rw [hcompl]
  exact isOpen_iUnion fun k ↦ isOpen_edge_prop B k (fun e ↦ ¬ ξ.IsMinEdge k e)

/-- The set `ξ.maxPaths` of all-`ξ`-maximal infinite paths is closed in `B.PathSpace`. -/
theorem isClosed_maxPaths (ξ : EdgeOrdering B) : IsClosed ξ.maxPaths := by
  rw [← ξ.op_minPaths]; exact ξ.op.isClosed_minPaths

@[measurability]
theorem measurableSet_minPaths (ξ : EdgeOrdering B) : MeasurableSet ξ.minPaths :=
  ξ.isClosed_minPaths.measurableSet

@[measurability]
theorem measurableSet_maxPaths (ξ : EdgeOrdering B) : MeasurableSet ξ.maxPaths :=
  ξ.isClosed_maxPaths.measurableSet

@[measurability]
theorem measurableSet_evMinPaths (ξ : EdgeOrdering B) : MeasurableSet ξ.evMinPaths := by
  have heq : ξ.evMinPaths =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : B.PathSpace | ξ.IsMinEdge k (x.edge k)} := by
    ext x; simp [mem_evMinPaths_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (isOpen_edge_prop B k (fun e ↦ ξ.IsMinEdge k e)).measurableSet

@[measurability]
theorem measurableSet_evMaxPaths (ξ : EdgeOrdering B) : MeasurableSet ξ.evMaxPaths := by
  rw [← ξ.op_evMinPaths]; exact ξ.op.measurableSet_evMinPaths

@[measurability]
theorem measurableSet_exceptionalMinMax (ξ : EdgeOrdering B) :
    MeasurableSet ξ.exceptionalMinMax :=
  ξ.measurableSet_evMinPaths.union ξ.measurableSet_evMaxPaths

theorem isInvariantSet_evMinPaths (ξ : EdgeOrdering B) :
    B.tailSetoid.IsInvariantSet ξ.evMinPaths := by
  rintro x y hxy ⟨N₁, hx⟩
  obtain ⟨N₀, hxy⟩ := B.tailSetoid_iff.1 hxy
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [← hxy n ((le_max_left _ _).trans hn)]
  exact hx n ((le_max_right _ _).trans hn)

theorem isInvariantSet_evMaxPaths (ξ : EdgeOrdering B) :
    B.tailSetoid.IsInvariantSet ξ.evMaxPaths := by
  rw [← ξ.op_evMinPaths]; exact ξ.op.isInvariantSet_evMinPaths

theorem isInvariantSet_exceptionalMinMax (ξ : EdgeOrdering B) :
    B.tailSetoid.IsInvariantSet ξ.exceptionalMinMax := by
  rintro x y hxy (hx | hx)
  · exact Or.inl (ξ.isInvariantSet_evMinPaths hxy hx)
  · exact Or.inr (ξ.isInvariantSet_evMaxPaths hxy hx)

theorem isInvariantSet_genericPaths (ξ : EdgeOrdering B) :
    B.tailSetoid.IsInvariantSet ξ.genericPaths := by
  rintro x y hxy ⟨hd, hnx⟩
  refine ⟨?_, fun hy ↦ hnx (ξ.isInvariantSet_exceptionalMinMax (B.tailSetoid.symm hxy) hy)⟩
  have hnd : x ∉ B.nonDensePaths := by simpa using hd
  have hy_nd : y ∉ B.nonDensePaths := fun hy ↦
    hnd (B.isInvariantSet_nonDensePaths (B.tailSetoid.symm hxy) hy)
  simpa using hy_nd

end ExtremalSets

end EdgeOrdering

end PaperLib.Dynamics
