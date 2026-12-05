module

public import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Gluing
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The Dagger Category of Unoriented Dotted One-Cobordisms with Boundary

This module constructs the skeletal dagger category `PaperLib.DottedCobordism.CobOne` of
unoriented dotted 1-cobordisms with partitioned inner and outer boundary, modeled combinatorially
by outer-boundary involutions, arc-invariant dot weights, and finitely supported closed-component
histograms.

Sequential gluing composition `PaperLib.DottedCobordism.CobOne.comp` and dagger reflection
`PaperLib.DottedCobordism.CobOne.refl` are defined via `PaperLib.DottedCobordism.TwoInvGluing`
and verified to satisfy the contravariant reflection anti-involution laws, left and right unit
laws, and associative gluing composition.

## Main definitions

* `PaperLib.DottedCobordism.CobBoundary`, `PaperLib.DottedCobordism.CobOne`,
  `PaperLib.DottedCobordism.CobOne.isOneArc`, `PaperLib.DottedCobordism.CobOne.isTwoArc`,
  `PaperLib.DottedCobordism.CobOne.recast`, `PaperLib.DottedCobordism.CobOne.openPart`,
  `PaperLib.DottedCobordism.CobOne.closedPart`.
* `PaperLib.DottedCobordism.CobOne.id`, `PaperLib.DottedCobordism.CobOne.refl`,
  `PaperLib.DottedCobordism.CobOne.gluingSystem`, `PaperLib.DottedCobordism.CobOne.compOuterEquiv`,
  `PaperLib.DottedCobordism.CobOne.comp`.

## Main results

* `PaperLib.DottedCobordism.CobOne.refl_refl`, `PaperLib.DottedCobordism.CobOne.refl_id`,
  `PaperLib.DottedCobordism.CobOne.refl_comp`, `PaperLib.DottedCobordism.CobOne.id_comp`,
  `PaperLib.DottedCobordism.CobOne.comp_id`, `PaperLib.DottedCobordism.CobOne.comp_assoc`.

## References

* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts 59, Cambridge University Press, 2003. `doi:10.1017/cbo9780511615443`
* P. Selinger, *A Survey of Graphical Languages for Monoidal Categories*, in *New Structures for
  Physics*, Lecture Notes in Physics 813, Springer, 2010. `doi:10.1007/978-3-642-12821-9_4`
* G. I. Lehrer and R. B. Zhang, *The Brauer category and invariant theory*, J. Eur. Math. Soc. 17
  (2015). `doi:10.4171/jems/558`
* M. Khovanov, *Decorated one-dimensional cobordisms and tensor envelopes of noncommutative
  recognizable power series*, J. Pure Appl. Algebra (2024). `doi:10.1016/j.jpaa.2024.107689`
-/
public section

namespace PaperLib.DottedCobordism

/-! ### 1. Unoriented dotted 1-cobordisms with boundary -/

/-- The outer boundary index set `Fin n ⊕ Fin m` of a dotted 1-cobordism from `n` source points
(`Sum.inl i`) to `m` target points (`Sum.inr j`). -/
abbrev CobBoundary (n m : ℕ) : Type := Fin n ⊕ Fin m

/-- An unoriented dotted 1-cobordism from `n` source points to `m` target points, represented
combinatorially by its outer-boundary involution `arc`, `arc`-invariant dot count `dots`, and
finitely supported multiplicities `closedIntervals` and `closedCircles` of `k`-dotted closed
intervals and closed circles. -/
@[ext]
structure CobOne (n m : ℕ) where
  /-- Outer-boundary involution pairing 2-arc endpoints and fixing 1-arc endpoints. -/
  arc : Equiv.Perm (Fin n ⊕ Fin m)
  /-- The outer-boundary permutation `arc` is involutive. -/
  arc_involutive : Function.Involutive arc
  /-- Number of dots on the boundary component meeting each outer endpoint. -/
  dots : Fin n ⊕ Fin m → ℕ
  /-- Paired 2-arc endpoints carry equal dot multiplicity. -/
  dots_arc : ∀ x, dots (arc x) = dots x
  /-- Multiplicity histogram of `k`-dotted closed intervals. -/
  closedIntervals : ℕ →₀ ℕ
  /-- Multiplicity histogram of `k`-dotted closed circles. -/
  closedCircles : ℕ →₀ ℕ

namespace CobOne

/-- Involutivity of `Equiv.sumComm α α`. -/
lemma sumComm_involutive (α : Type*) : Function.Involutive ⇑(Equiv.sumComm α α) := by
  rintro (a | b) <;> rfl

/-- Decomposition of an index `i : Fin (a + b)` into a left block `Fin.castAdd b i₁` or a right
block `Fin.natAdd a i₂`. -/
lemma fin_add_cases {a b : ℕ} (i : Fin (a + b)) :
    (∃ i₁ : Fin a, i = Fin.castAdd b i₁) ∨ (∃ i₂ : Fin b, i = Fin.natAdd a i₂) := by
  rcases h : finSumFinEquiv.symm i with i₁ | i₂
  · exact Or.inl ⟨i₁, finSumFinEquiv.symm.injective (by simp [h])⟩
  · exact Or.inr ⟨i₂, finSumFinEquiv.symm.injective (by simp [h])⟩

section Basic
variable {n m : ℕ} (M : CobOne n m)
@[simp, grind =] theorem arc_apply_arc (x : Fin n ⊕ Fin m) : M.arc (M.arc x) = x :=
  M.arc_involutive x

@[simp] theorem arc_inv : M.arc⁻¹ = M.arc :=
  Equiv.ext fun x ↦ M.arc.symm_apply_eq.mpr (M.arc_apply_arc x).symm

@[simp, grind =] theorem dots_arc_apply (x : Fin n ⊕ Fin m) : M.dots (M.arc x) = M.dots x :=
  M.dots_arc x

/-- Predicate that outer endpoint `x` belongs to a 1-arc (`M.arc x = x`). -/
@[expose] def isOneArc (x : Fin n ⊕ Fin m) : Prop := M.arc x = x

/-- Unfolding characterization of `CobOne.isOneArc`. -/
theorem isOneArc_def (x : Fin n ⊕ Fin m) : M.isOneArc x ↔ M.arc x = x := Iff.rfl

/-- Predicate that outer endpoint `x` belongs to a 2-arc (`M.arc x ≠ x`). -/
@[expose] def isTwoArc (x : Fin n ⊕ Fin m) : Prop := M.arc x ≠ x

/-- Unfolding characterization of `CobOne.isTwoArc`. -/
theorem isTwoArc_def (x : Fin n ⊕ Fin m) : M.isTwoArc x ↔ M.arc x ≠ x := Iff.rfl

/-- Two closed cobordisms in `CobOne 0 0` coincide iff their closed-interval and closed-circle
histograms are equal. -/
theorem ext_zero {M₁ M₂ : CobOne 0 0} (hi : M₁.closedIntervals = M₂.closedIntervals)
    (hc : M₁.closedCircles = M₂.closedCircles) : M₁ = M₂ := by
  ext x <;> [exact Fin.elim0 (Sum.elim id id x); exact Fin.elim0 (Sum.elim id id x);
    exact DFunLike.congr_fun hi x; exact DFunLike.congr_fun hc x]

/-- Transport of `CobOne n₁ m₁` along index equalities `n₁ = n₂` and `m₁ = m₂`. -/
@[expose] def recast {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    CobOne n₁ m₁ ≃ CobOne n₂ m₂ where
  toFun M :=
    let e := Equiv.sumCongr (finCongr hn) (finCongr hm)
    { arc := e.permCongr M.arc, arc_involutive := fun x ↦ by simp [Equiv.permCongr_apply],
      dots := fun x ↦ M.dots (e.symm x), dots_arc := fun x ↦ by simp [Equiv.permCongr_apply],
      closedIntervals := M.closedIntervals, closedCircles := M.closedCircles }
  invFun N :=
    let e := Equiv.sumCongr (finCongr hn) (finCongr hm)
    { arc := e.symm.permCongr N.arc, arc_involutive := fun x ↦ by simp [Equiv.permCongr_apply],
      dots := fun x ↦ N.dots (e x), dots_arc := fun x ↦ by simp [Equiv.permCongr_apply],
      closedIntervals := N.closedIntervals, closedCircles := N.closedCircles }
  left_inv M := by
    ext x <;> [simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply];
      simp only [Equiv.symm_apply_apply]; rfl; rfl]
  right_inv N := by
    ext x <;> [simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply];
      simp only [Equiv.apply_symm_apply]; rfl; rfl]

@[simp] theorem recast_rfl (M : CobOne n m) : recast rfl rfl M = M := by
  ext x <;> [simp [recast]; simp [recast]; rfl; rfl]

@[simp] theorem recast_closedIntervals {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : CobOne n₁ m₁) : (recast hn hm M).closedIntervals = M.closedIntervals := rfl

@[simp] theorem recast_closedCircles {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : CobOne n₁ m₁) : (recast hn hm M).closedCircles = M.closedCircles := rfl
end Basic

/-! ### 2. Open/closed parts, identity cobordisms, and reflection -/

section BasicOps
/-- The open (boundary) part of `M`, forgetting all closed intervals and closed circles. -/
@[expose] def openPart {n m : ℕ} (M : CobOne n m) : CobOne n m where
  arc := M.arc; arc_involutive := M.arc_involutive; dots := M.dots; dots_arc := M.dots_arc
  closedIntervals := 0; closedCircles := 0

/-- Unfolding formula for `CobOne.openPart`. -/
theorem openPart_def {n m : ℕ} (M : CobOne n m) :
    M.openPart = ⟨M.arc, M.arc_involutive, M.dots, M.dots_arc, 0, 0⟩ := rfl

@[simp] theorem openPart_arc {n m : ℕ} (M : CobOne n m) : M.openPart.arc = M.arc := rfl

@[simp] theorem openPart_dots {n m : ℕ} (M : CobOne n m) : M.openPart.dots = M.dots := rfl

@[simp] theorem openPart_closedIntervals {n m : ℕ} (M : CobOne n m) :
    M.openPart.closedIntervals = 0 := rfl

@[simp] theorem openPart_closedCircles {n m : ℕ} (M : CobOne n m) :
    M.openPart.closedCircles = 0 := rfl

@[simp] theorem openPart_openPart {n m : ℕ} (M : CobOne n m) :
    M.openPart.openPart = M.openPart := rfl

/-- The closed part of `M`, retaining its closed interval and circle multiplicities in
`CobOne 0 0`. -/
@[expose] def closedPart {n m : ℕ} (M : CobOne n m) : CobOne 0 0 where
  arc := 1; arc_involutive _ := rfl; dots := 0; dots_arc _ := rfl
  closedIntervals := M.closedIntervals; closedCircles := M.closedCircles

/-- Unfolding formula for `CobOne.closedPart`. -/
theorem closedPart_def {n m : ℕ} (M : CobOne n m) :
    M.closedPart = ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, M.closedIntervals, M.closedCircles⟩ := rfl

@[simp] theorem closedPart_arc {n m : ℕ} (M : CobOne n m) : M.closedPart.arc = 1 := rfl

@[simp] theorem closedPart_dots {n m : ℕ} (M : CobOne n m) : M.closedPart.dots = 0 := rfl

@[simp] theorem closedPart_closedIntervals {n m : ℕ} (M : CobOne n m) :
    M.closedPart.closedIntervals = M.closedIntervals := rfl

@[simp] theorem closedPart_closedCircles {n m : ℕ} (M : CobOne n m) :
    M.closedPart.closedCircles = M.closedCircles := rfl

@[simp] theorem closedPart_closedPart {n m : ℕ} (M : CobOne n m) :
    M.closedPart.closedPart = M.closedPart := rfl

/-- The identity dotted 1-cobordism `id n : CobOne n n`, pairing `Sum.inl i ↔ Sum.inr i` with zero
dots and zero closed components. -/
@[expose] def id (n : ℕ) : CobOne n n where
  arc := Equiv.sumComm (Fin n) (Fin n); arc_involutive := sumComm_involutive (Fin n)
  dots _ := 0; dots_arc _ := rfl; closedIntervals := 0; closedCircles := 0

/-- Unfolding formula for `CobOne.id`. -/
theorem id_def (n : ℕ) :
    id n = ⟨Equiv.sumComm (Fin n) (Fin n), (id n).arc_involutive,
      fun _ ↦ 0, fun _ ↦ rfl, 0, 0⟩ := rfl

theorem id_arc (n : ℕ) : (id n).arc = Equiv.sumComm (Fin n) (Fin n) := rfl

@[simp, grind =] theorem id_arc_inl (n : ℕ) (i : Fin n) : (id n).arc (Sum.inl i) = Sum.inr i := rfl

@[simp, grind =] theorem id_arc_inr (n : ℕ) (i : Fin n) : (id n).arc (Sum.inr i) = Sum.inl i := rfl

@[simp, grind =] theorem id_dots (n : ℕ) (x : Fin n ⊕ Fin n) : (id n).dots x = 0 := rfl

@[simp] theorem id_closedIntervals (n : ℕ) : (id n).closedIntervals = 0 := rfl

@[simp] theorem id_closedCircles (n : ℕ) : (id n).closedCircles = 0 := rfl

/-- Reflection `refl M : CobOne m n` obtained by conjugating `M : CobOne n m` along
`Equiv.sumComm (Fin m) (Fin n)`. -/
@[expose] def refl {n m : ℕ} (M : CobOne n m) : CobOne m n where
  arc := (Equiv.sumComm (Fin n) (Fin m)).permCongr M.arc
  arc_involutive x := by simp [Equiv.permCongr_apply]
  dots x := M.dots (Equiv.sumComm (Fin m) (Fin n) x)
  dots_arc x := by simp [Equiv.permCongr_apply]
  closedIntervals := M.closedIntervals; closedCircles := M.closedCircles

/-- Unfolding formula for `CobOne.refl`. -/
theorem refl_def {n m : ℕ} (M : CobOne n m) :
    refl M = ⟨(Equiv.sumComm (Fin n) (Fin m)).permCongr M.arc,
      fun x ↦ by simp [Equiv.permCongr_apply], fun x ↦ M.dots (Equiv.sumComm (Fin m) (Fin n) x),
      fun x ↦ by simp [Equiv.permCongr_apply], M.closedIntervals, M.closedCircles⟩ := rfl

@[simp, grind =] theorem refl_arc_apply {n m : ℕ} (M : CobOne n m) (x : Fin m ⊕ Fin n) :
    (refl M).arc x = Equiv.sumComm (Fin n) (Fin m) (M.arc (Equiv.sumComm (Fin m) (Fin n) x)) := rfl

@[simp, grind =] theorem refl_dots_apply {n m : ℕ} (M : CobOne n m) (x : Fin m ⊕ Fin n) :
    (refl M).dots x = M.dots (Equiv.sumComm (Fin m) (Fin n) x) := rfl

@[simp] theorem refl_closedIntervals {n m : ℕ} (M : CobOne n m) :
    (refl M).closedIntervals = M.closedIntervals := rfl

@[simp] theorem refl_closedCircles {n m : ℕ} (M : CobOne n m) :
    (refl M).closedCircles = M.closedCircles := rfl

@[simp] theorem refl_refl {n m : ℕ} (M : CobOne n m) : refl (refl M) = M := by
  ext x <;> [rcases x with i | j <;> simp; rcases x with i | j <;> rfl; rfl; rfl]

@[simp] theorem refl_id (n : ℕ) : refl (id n) = id n := by ext x <;> rcases x with i | i <;> rfl

@[simp] theorem refl_openPart {n m : ℕ} (M : CobOne n m) :
    refl M.openPart = (refl M).openPart := rfl

@[simp] theorem closedPart_refl {n m : ℕ} (M : CobOne n m) :
    (refl M).closedPart = M.closedPart := rfl

@[simp] theorem refl_eq_self_of_zero (M : CobOne 0 0) : refl M = M := ext_zero rfl rfl
end BasicOps

/-! ### 3. Sequential gluing composition -/

section Composition
/-- Interface gluing involution on `(Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)` exchanging
`Sum.inl (Sum.inr j) ↔ Sum.inr (Sum.inl j)` and fixing all outer endpoints. -/
@[expose] def interfaceSwap (n m p : ℕ) : Equiv.Perm ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :=
  Function.Involutive.toPerm
    (fun v ↦ match v with
      | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i) | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
      | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j) | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l))
    (by rintro ((i | j) | (j | l)) <;> rfl)

theorem interfaceSwap_involutive (n m p : ℕ) : Function.Involutive (interfaceSwap n m p) :=
  fun v ↦ (interfaceSwap n m p).left_inv v

@[simp, grind =] theorem interfaceSwap_inl_inl (n m p : ℕ) (i : Fin n) :
    interfaceSwap n m p (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) := rfl

@[simp, grind =] theorem interfaceSwap_inl_inr (n m p : ℕ) (j : Fin m) :
    interfaceSwap n m p (Sum.inl (Sum.inr j)) = Sum.inr (Sum.inl j) := rfl

@[simp, grind =] theorem interfaceSwap_inr_inl (n m p : ℕ) (j : Fin m) :
    interfaceSwap n m p (Sum.inr (Sum.inl j)) = Sum.inl (Sum.inr j) := rfl

@[simp, grind =] theorem interfaceSwap_inr_inr (n m p : ℕ) (l : Fin p) :
    interfaceSwap n m p (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr l) := rfl

/-- Weighted two-involution system `gluingSystem M₂ M₁` for sequential composition
`M₂ ∘ M₁ : n → p` of `M₁ : CobOne n m` and `M₂ : CobOne m p`. -/
@[expose] def gluingSystem {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    TwoInvGluing ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) where
  arc := Equiv.Perm.sumCongr M₁.arc M₂.arc; arc_involutive := by rintro (x | y) <;> simp
  glue := interfaceSwap n m p; glue_involutive := interfaceSwap_involutive n m p
  dots := Sum.elim M₁.dots M₂.dots; dots_arc := by rintro (x | y) <;> simp

/-- Unfolding formula for `CobOne.gluingSystem`. -/
theorem gluingSystem_def {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    gluingSystem M₂ M₁ =
      ⟨Equiv.Perm.sumCongr M₁.arc M₂.arc, by rintro (x | y) <;> simp, interfaceSwap n m p,
        interfaceSwap_involutive n m p, Sum.elim M₁.dots M₂.dots, by rintro (x | y) <;> simp⟩ := rfl

@[simp] theorem gluingSystem_arc {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (gluingSystem M₂ M₁).arc = Equiv.Perm.sumCongr M₁.arc M₂.arc := rfl

@[simp] theorem gluingSystem_glue {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (gluingSystem M₂ M₁).glue = interfaceSwap n m p := rfl

@[simp] theorem gluingSystem_dots {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (gluingSystem M₂ M₁).dots = Sum.elim M₁.dots M₂.dots := rfl

/-- Canonical identification `(Fin n ⊕ Fin p) ≃ (gluingSystem M₂ M₁).Outer` of the external
boundary endpoints under composition. -/
@[expose] def compOuterEquiv {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (Fin n ⊕ Fin p) ≃ (gluingSystem M₂ M₁).Outer where
  toFun | Sum.inl i => ⟨Sum.inl (Sum.inl i), rfl⟩ | Sum.inr l => ⟨Sum.inr (Sum.inr l), rfl⟩
  invFun
    | ⟨Sum.inl (Sum.inl i), _⟩ => Sum.inl i
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim (by cases h)
    | ⟨Sum.inr (Sum.inl _), h⟩ => False.elim (by cases h)
    | ⟨Sum.inr (Sum.inr l), _⟩ => Sum.inr l
  left_inv := by rintro (i | l) <;> rfl
  right_inv := by rintro ⟨(i | j) | (j | l), h⟩ <;> [rfl; cases h; cases h; rfl]

@[simp, grind =] theorem compOuterEquiv_inl {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (i : Fin n) : compOuterEquiv M₂ M₁ (Sum.inl i) = ⟨Sum.inl (Sum.inl i), rfl⟩ := rfl

@[simp, grind =] theorem compOuterEquiv_inr {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (l : Fin p) : compOuterEquiv M₂ M₁ (Sum.inr l) = ⟨Sum.inr (Sum.inr l), rfl⟩ := rfl

@[simp, grind =] theorem compOuterEquiv_symm_inl_inl {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (i : Fin n) (h : (gluingSystem M₂ M₁).glue (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i)) :
    (compOuterEquiv M₂ M₁).symm ⟨Sum.inl (Sum.inl i), h⟩ = Sum.inl i := rfl

@[simp, grind =] theorem compOuterEquiv_symm_inr_inr {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (l : Fin p) (h : (gluingSystem M₂ M₁).glue (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr l)) :
    (compOuterEquiv M₂ M₁).symm ⟨Sum.inr (Sum.inr l), h⟩ = Sum.inr l := rfl

/-- Sequential gluing composition `comp M₂ M₁ : CobOne n p` of `M₁ : CobOne n m` followed by
`M₂ : CobOne m p`. -/
@[expose] noncomputable def comp {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) : CobOne n p where
  arc := (compOuterEquiv M₂ M₁).symm.permCongr (gluingSystem M₂ M₁).inducedArc
  arc_involutive x := by simp [Equiv.permCongr_apply]
  dots x := (gluingSystem M₂ M₁).inducedDots (compOuterEquiv M₂ M₁ x)
  dots_arc x := by simp [Equiv.permCongr_apply]
  closedIntervals := M₁.closedIntervals + M₂.closedIntervals + (gluingSystem M₂ M₁).newIntervals
  closedCircles := M₁.closedCircles + M₂.closedCircles + (gluingSystem M₂ M₁).newCircles

/-- Unfolding formula for `CobOne.comp`. -/
theorem comp_def {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    comp M₂ M₁ = ⟨(compOuterEquiv M₂ M₁).symm.permCongr (gluingSystem M₂ M₁).inducedArc,
        fun x ↦ by simp [Equiv.permCongr_apply],
        fun x ↦ (gluingSystem M₂ M₁).inducedDots (compOuterEquiv M₂ M₁ x),
        fun x ↦ by simp [Equiv.permCongr_apply],
        M₁.closedIntervals + M₂.closedIntervals + (gluingSystem M₂ M₁).newIntervals,
        M₁.closedCircles + M₂.closedCircles + (gluingSystem M₂ M₁).newCircles⟩ := rfl

@[simp, grind =] theorem comp_arc_apply {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (x : Fin n ⊕ Fin p) :
    (comp M₂ M₁).arc x =
      (compOuterEquiv M₂ M₁).symm ((gluingSystem M₂ M₁).inducedArc (compOuterEquiv M₂ M₁ x)) := rfl

@[simp, grind =] theorem comp_dots_apply {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m)
    (x : Fin n ⊕ Fin p) :
    (comp M₂ M₁).dots x = (gluingSystem M₂ M₁).inducedDots (compOuterEquiv M₂ M₁ x) := rfl

@[simp] theorem comp_closedIntervals {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (comp M₂ M₁).closedIntervals =
      M₁.closedIntervals + M₂.closedIntervals + (gluingSystem M₂ M₁).newIntervals := rfl

@[simp] theorem comp_closedCircles {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    (comp M₂ M₁).closedCircles =
      M₁.closedCircles + M₂.closedCircles + (gluingSystem M₂ M₁).newCircles := rfl

private lemma comp_invariants_of_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {S : TwoInvGluing V} {n m p : ℕ} {M₂ : CobOne m p} {M₁ : CobOne n m}
    (e : V ≃ ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
    (harc : ∀ v, (gluingSystem M₂ M₁).arc (e v) = e (S.arc v))
    (hglue : ∀ v, (gluingSystem M₂ M₁).glue (e v) = e (S.glue v))
    (hdots : ∀ v, (gluingSystem M₂ M₁).dots (e v) = S.dots v)
    (ψ : (Fin n ⊕ Fin p) ≃ S.Outer)
    (hψ : ∀ x, TwoInvGluing.outerMap e hglue (ψ x) = compOuterEquiv M₂ M₁ x) :
    (∀ x, S.inducedArc (ψ x) = ψ ((comp M₂ M₁).arc x)) ∧
      (∀ x, S.inducedDots (ψ x) = (comp M₂ M₁).dots x) ∧
      S.newIntervals = (gluingSystem M₂ M₁).newIntervals ∧
      S.newCircles = (gluingSystem M₂ M₁).newCircles := by
  refine ⟨fun x ↦ (TwoInvGluing.outerMap e hglue).injective ?_, fun x ↦ ?_,
    TwoInvGluing.newIntervals_eq_of_equiv e harc hglue hdots,
    TwoInvGluing.newCircles_eq_of_equiv e harc hglue hdots⟩
  · rw [← TwoInvGluing.inducedArc_outerMap e harc hglue, hψ, hψ, comp_arc_apply,
      Equiv.apply_symm_apply]
  · rw [← TwoInvGluing.inducedDots_outerMap e harc hglue hdots, hψ, comp_dots_apply]
end Composition

/-! ### 4. Dagger-reflection anti-involution, unit, and associativity laws -/

section CategoryLaws

/-- Reflection is a contravariant anti-involution with respect to composition:
`refl (comp M₂ M₁) = comp (refl M₁) (refl M₂)`. -/
theorem refl_comp {n m p : ℕ} (M₂ : CobOne m p) (M₁ : CobOne n m) :
    refl (comp M₂ M₁) = comp (refl M₁) (refl M₂) := by
  let G := gluingSystem M₂ M₁
  let φ : ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ≃ ((Fin p ⊕ Fin m) ⊕ (Fin m ⊕ Fin n)) :=
    (Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin m)) (Equiv.sumComm (Fin m) (Fin p))).trans
      (Equiv.sumComm (Fin m ⊕ Fin n) (Fin p ⊕ Fin m))
  let ψ : (Fin p ⊕ Fin n) ≃ G.Outer := (Equiv.sumComm (Fin p) (Fin n)).trans (compOuterEquiv M₂ M₁)
  obtain ⟨hinv_arc, hinv_dots, hinv_int, hinv_cir⟩ :=
    comp_invariants_of_equiv (M₂ := refl M₁) (M₁ := refl M₂) φ
      (by rintro ((i | j) | (j | l)) <;> rfl) (by rintro ((i | j) | (j | l)) <;> rfl)
      (by rintro ((i | j) | (j | l)) <;> rfl) ψ (by rintro (l | i) <;> rfl)
  ext x
  · have ha : (compOuterEquiv M₂ M₁).symm
        (G.inducedArc (compOuterEquiv M₂ M₁ (Equiv.sumComm (Fin p) (Fin n) x))) =
        Equiv.sumComm (Fin p) (Fin n) ((comp (refl M₁) (refl M₂)).arc x) := by
      have h1 := hinv_arc x
      dsimp only [ψ, Equiv.trans_apply] at h1
      rw [h1, Equiv.symm_apply_apply]
    dsimp only [refl_arc_apply, comp_arc_apply]
    rw [ha]; simp
  · exact hinv_dots x
  · dsimp only [refl_closedIntervals, comp_closedIntervals]; congr 1; rw [hinv_int]; abel
  · dsimp only [refl_closedCircles, comp_closedCircles]; congr 1; rw [hinv_cir]; abel

/-- Characterize `Function.minimalPeriod f v = d` from `(f ^ d) v = v` and absence of smaller
positive periods. -/
lemma minimalPeriod_eq_of_lt {V : Type*} [Finite V] (f : Equiv.Perm V) (v : V)
    {d : ℕ} (hd0 : 0 < d) (hd : (f ^ d) v = v) (hmin : ∀ k, 0 < k → k < d → (f ^ k) v ≠ v) :
    Function.minimalPeriod f v = d := by
  have hper : Function.IsPeriodicPt f d v := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] using hd
  have hle : Function.minimalPeriod f v ≤ d := hper.minimalPeriod_le hd0
  have hpos : 0 < Function.minimalPeriod f v :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts v)
  by_contra hne
  apply hmin _ hpos (Nat.lt_of_le_of_ne hle hne)
  rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod

private lemma arcDotSum_singleton_union_zero {V : Type*} [DecidableEq V]
    (S : TwoInvGluing V) (u : V) (R : Finset V) (hdisj : Disjoint {u} R)
    (hu : S.arc u = u) (hR_inv : ∀ v ∈ R, S.arc v ∈ R) (hR_zero : ∀ v ∈ R, S.halfWeight v = 0) :
    S.arcDotSum ({u} ∪ R) = S.dots u := by
  have hu_inv : ∀ v ∈ ({u} : Finset V), S.arc v ∈ ({u} : Finset V) := by
    rintro v hv; rw [Finset.mem_singleton.mp hv, Finset.mem_singleton, hu]
  rw [S.arcDotSum_union hdisj hu_inv hR_inv, S.arcDotSum_def, Finset.sum_singleton,
    TwoInvGluing.halfWeight_def, S.arcDotSum_def, Finset.sum_eq_zero hR_zero]
  split_ifs; omega

private lemma arcDotSum_pair_union_zero {V : Type*} [DecidableEq V]
    (S : TwoInvGluing V) (u : V) (R : Finset V) (hdisj : Disjoint {u, S.arc u} R)
    (hR_inv : ∀ v ∈ R, S.arc v ∈ R) (hR_zero : ∀ v ∈ R, S.halfWeight v = 0) :
    S.arcDotSum ({u, S.arc u} ∪ R) = S.dots u := by
  have hp_inv : ∀ v ∈ ({u, S.arc u} : Finset V), S.arc v ∈ ({u, S.arc u} : Finset V) := by
    rintro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl; exacts [Or.inr rfl, Or.inl (S.arc_apply_arc u)]
  rw [S.arcDotSum_union hdisj hp_inv hR_inv, S.arcDotSum_pair, S.arcDotSum_def,
    Finset.sum_eq_zero hR_zero]
  simp

/-- If every dihedral component of `S` meets the outer boundary, then `S` produces zero closed
intervals and zero closed circles. -/
lemma no_closed_of_all_outer {V : Type*} [Fintype V] [DecidableEq V]
    (S : TwoInvGluing V) (hall : ∀ c : S.Comp, S.hasOuter c) :
    S.newIntervals = 0 ∧ S.newCircles = 0 := by
  refine ⟨?_, ?_⟩
  · ext d; rw [S.newIntervals_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro c _ ⟨hci, _⟩; rw [S.isClosedInterval_def] at hci; exact hci.1 (hall c)
  · ext d; rw [S.newCircles_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro c _ ⟨hcc, _⟩; rw [S.isClosedCircle_def] at hcc; exact hcc.1 (hall c)

/-- Evaluate `S.inducedDots u` when the `S.walkPerm`-orbit of `u` decomposes as `{a} ∪ R` with
`S.arc a = a` and zero half-weights on `R`. -/
lemma inducedDots_of_period_single {V : Type*} [Fintype V] [DecidableEq V]
    (S : TwoInvGluing V) (u : S.Outer) {d : ℕ} (hd : Function.minimalPeriod S.walkPerm u.1 = d)
    (a : V) (R : Finset V) (horb : (Finset.range d).image (fun k ↦ (S.walkPerm ^ k) u.1) = {a} ∪ R)
    (hdisj : Disjoint {a} R) (ha : S.arc a = a)
    (hR_inv : ∀ v ∈ R, S.arc v ∈ R) (hR_zero : ∀ v ∈ R, S.halfWeight v = 0) :
    S.inducedDots u = S.dots a := by
  rw [S.inducedDots_def, S.compDots_def, S.compFinset_mk_outer, hd, horb]
  exact arcDotSum_singleton_union_zero S a R hdisj ha hR_inv hR_zero

/-- Evaluate `S.inducedDots u` when the `S.walkPerm`-orbit of `u` decomposes as `{a, S.arc a} ∪ R`
with zero half-weights on `R`. -/
lemma inducedDots_of_period_pair {V : Type*} [Fintype V] [DecidableEq V]
    (S : TwoInvGluing V) (u : S.Outer) {d : ℕ} (hd : Function.minimalPeriod S.walkPerm u.1 = d)
    (a : V) (R : Finset V)
    (horb : (Finset.range d).image (fun k ↦ (S.walkPerm ^ k) u.1) = {a, S.arc a} ∪ R)
    (hdisj : Disjoint {a, S.arc a} R)
    (hR_inv : ∀ v ∈ R, S.arc v ∈ R) (hR_zero : ∀ v ∈ R, S.halfWeight v = 0) :
    S.inducedDots u = S.dots a := by
  rw [S.inducedDots_def, S.compDots_def, S.compFinset_mk_outer, hd, horb]
  exact arcDotSum_pair_union_zero S a R hdisj hR_inv hR_zero

private lemma id_comp_pair_inv {n m : ℕ} (M : CobOne n m) (j : Fin m) :
    ∀ u ∈ ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} :
      Finset ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))),
      (gluingSystem (id m) M).arc u ∈ ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} :
        Finset ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))) := by
  rintro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  rcases hu with rfl | rfl; exacts [Or.inr rfl, Or.inl rfl]

private lemma id_comp_pair_zero {n m : ℕ} (M : CobOne n m) (j : Fin m) :
    ∀ u ∈ ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} :
      Finset ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))), (gluingSystem (id m) M).halfWeight u = 0 := by
  rintro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · simp [TwoInvGluing.halfWeight_def]
  · simp [TwoInvGluing.halfWeight_def]

/-- Left identity law: `comp (id m) M = M`. -/
@[simp] theorem id_comp {n m : ℕ} (M : CobOne n m) : comp (id m) M = M := by
  let G := gluingSystem (id m) M; let θ := compOuterEquiv (id m) M; let w := G.walkPerm
  have hstep : ∀ (k : ℕ) (x y z : (Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)),
      (w ^ k) x = y → w y = z → (w ^ (k + 1)) x = z := fun k x y z hk hw ↦ by
    rw [add_comm k 1, pow_add, pow_one, Equiv.Perm.mul_apply]; exact (congrArg (⇑w) hk).trans hw
  have hw_inl_inl : ∀ i : Fin n, w (Sum.inl (Sum.inl i)) = match M.arc (Sum.inl i) with
      | Sum.inl i' => Sum.inl (Sum.inl i') | Sum.inr j => Sum.inr (Sum.inl j) := by
    intro i; dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]; rcases M.arc (Sum.inl i) with i' | j <;> rfl
  have hw_inl_inr : ∀ j : Fin m, w (Sum.inl (Sum.inr j)) = match M.arc (Sum.inr j) with
      | Sum.inl i => Sum.inl (Sum.inl i) | Sum.inr j' => Sum.inr (Sum.inl j') := by
    intro j; dsimp only [w, TwoInvGluing.walkPerm_apply, G, gluingSystem_arc, gluingSystem_glue]
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]; rcases M.arc (Sum.inr j) with i | j' <;> rfl
  obtain ⟨hclosed_int, hclosed_cir⟩ := no_closed_of_all_outer G <| by
    refine Quotient.ind fun v ↦ ?_; rcases v with (i | j) | (j | j)
    · exact G.hasOuter_mk_outer (θ (Sum.inl i))
    · rw [(G.mk_compSetoid_glue (Sum.inl (Sum.inr j))).symm]
      change G.hasOuter ⟦Sum.inr (Sum.inl j)⟧
      rw [(G.mk_compSetoid_arc (Sum.inr (Sum.inl j))).symm]
      exact G.hasOuter_mk_outer (θ (Sum.inr j))
    · rw [(G.mk_compSetoid_arc (Sum.inr (Sum.inl j))).symm]
      exact G.hasOuter_mk_outer (θ (Sum.inr j))
    · exact G.hasOuter_mk_outer (θ (Sum.inr j))
  have hwalk_arc : ∀ x : Fin n ⊕ Fin m,
      G.inducedArc (θ x) = θ (M.arc x) ∧ G.inducedDots (θ x) = M.dots x := by
    intro x; rcases x with i | j
    · cases hM : M.arc (Sum.inl i) with
      | inl i' =>
        have hw1 : w (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i') := by simp [hw_inl_inl, hM]
        by_cases hii' : i' = i
        · subst i'
          have hper : Function.minimalPeriod w (Sum.inl (Sum.inl i)) = 1 :=
            minimalPeriod_eq_of_lt w _ (by omega) (by simpa [pow_one] using hw1)
              (fun _ _ _ ↦ by omega)
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inl]
            change (if Even (Function.minimalPeriod w (Sum.inl (Sum.inl i))) then
              (w ^ (Function.minimalPeriod w (Sum.inl (Sum.inl i)) / 2))
                (Sum.inl (Sum.inl i)) else Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i)
            rw [hper]; simp [Nat.not_even_one]
          · rw [G.inducedDots_def, G.compDots_def, G.compFinset_mk_outer]
            change G.arcDotSum
              ((Finset.range (Function.minimalPeriod w (Sum.inl (Sum.inl i)))).image
                (fun k ↦ (w ^ k) (Sum.inl (Sum.inl i)))) = M.dots (Sum.inl i)
            rw [hper]; simp [G.arcDotSum_def, TwoInvGluing.halfWeight_def, hM, G]
        · have hM' : M.arc (Sum.inl i') = Sum.inl i := by rw [← hM, M.arc_apply_arc]
          have hw1' : w (Sum.inl (Sum.inl i')) = Sum.inl (Sum.inl i) := by simp [hw_inl_inl, hM']
          have hw2 : (w ^ 2) (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) :=
            hstep 1 _ _ _ (by simpa [pow_one] using hw1) hw1'
          have hper : Function.minimalPeriod w (Sum.inl (Sum.inl i)) = 2 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw2 fun k _ _ ↦ by
              rcases k with _ | _ | k
              · omega
              · simp [hw1, hii']
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inl]
            change (if Even (Function.minimalPeriod w (Sum.inl (Sum.inl i))) then
              (w ^ (Function.minimalPeriod w (Sum.inl (Sum.inl i)) / 2))
                (Sum.inl (Sum.inl i)) else Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i')
            rw [hper]; exact hw1
          · have hr2 : Finset.range 2 = {0, 1} := by decide
            rw [G.inducedDots_def, G.compDots_def, G.compFinset_mk_outer]
            change G.arcDotSum
              ((Finset.range (Function.minimalPeriod w (Sum.inl (Sum.inl i)))).image
                (fun k ↦ (w ^ k) (Sum.inl (Sum.inl i)))) = M.dots (Sum.inl i)
            rw [hper, hr2]
            simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
              Equiv.Perm.coe_one, id_eq, hw1]
            have hpair : ({Sum.inl (Sum.inl i), Sum.inl (Sum.inl i')} :
                Finset ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))) =
                {Sum.inl (Sum.inl i), G.arc (Sum.inl (Sum.inl i))} := by
              simp [G, gluingSystem_arc, hM]
            rw [hpair, G.arcDotSum_pair]; rfl
      | inr j =>
        have hM' : M.arc (Sum.inr j) = Sum.inl i := by rw [← hM, M.arc_apply_arc]
        have hw1 : w (Sum.inl (Sum.inl i)) = Sum.inr (Sum.inl j) := by simp [hw_inl_inl, hM]
        have hw2 : (w ^ 2) (Sum.inl (Sum.inl i)) = Sum.inr (Sum.inr j) :=
          hstep 1 _ _ (Sum.inr (Sum.inr j)) (by simpa [pow_one] using hw1) rfl
        have hw3 : (w ^ 3) (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inr j) :=
          hstep 2 _ _ (Sum.inl (Sum.inr j)) hw2 rfl
        have hw4 : (w ^ 4) (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) :=
          hstep 3 _ _ (Sum.inl (Sum.inl i)) hw3 (by rw [hw_inl_inr, hM'])
        have hper : Function.minimalPeriod w (Sum.inl (Sum.inl i)) = 4 :=
          minimalPeriod_eq_of_lt w _ (by omega) hw4 fun k _ _ ↦ by
            rcases k with _ | _ | _ | _ | k
            · omega
            · simp [hw1]
            · simp [hw2]
            · simp [hw3]
            · omega
        refine ⟨Subtype.ext ?_, ?_⟩
        · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inl, compOuterEquiv_inr]
          change (if Even (Function.minimalPeriod w (Sum.inl (Sum.inl i))) then
            (w ^ (Function.minimalPeriod w (Sum.inl (Sum.inl i)) / 2))
              (Sum.inl (Sum.inl i)) else Sum.inl (Sum.inl i)) = Sum.inr (Sum.inr j)
          rw [hper]; exact hw2
        · have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
          refine inducedDots_of_period_pair G (θ (Sum.inl i)) hper (Sum.inl (Sum.inl i))
            {Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} ?_
            (Finset.disjoint_left.mpr (by simp [G, gluingSystem_arc]))
            (id_comp_pair_inv M j) (id_comp_pair_zero M j)
          change (Finset.range 4).image (fun k ↦ (w ^ k) (Sum.inl (Sum.inl i))) = _
          rw [hr4]
          simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
            Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3]
          ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
            gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inl, hM]; tauto
    · cases hM : M.arc (Sum.inr j) with
      | inl i =>
        have hM' : M.arc (Sum.inl i) = Sum.inr j := by rw [← hM, M.arc_apply_arc]
        have hw1 : w (Sum.inr (Sum.inr j)) = Sum.inl (Sum.inr j) := rfl
        have hw2 : (w ^ 2) (Sum.inr (Sum.inr j)) = Sum.inl (Sum.inl i) :=
          hstep 1 _ _ (Sum.inl (Sum.inl i)) (by simpa [pow_one] using hw1) (by rw [hw_inl_inr, hM])
        have hw3 : (w ^ 3) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inl j) :=
          hstep 2 _ _ (Sum.inr (Sum.inl j)) hw2 (by simp [hw_inl_inl, hM'])
        have hw4 : (w ^ 4) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j) :=
          hstep 3 _ _ (Sum.inr (Sum.inr j)) hw3 rfl
        have hper : Function.minimalPeriod w (Sum.inr (Sum.inr j)) = 4 :=
          minimalPeriod_eq_of_lt w _ (by omega) hw4 fun k _ _ ↦ by
            rcases k with _ | _ | _ | _ | k
            · omega
            · simp [hw1]
            · simp [hw2]
            · simp [hw3]
            · omega
        refine ⟨Subtype.ext ?_, ?_⟩
        · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inl, compOuterEquiv_inr]
          change (if Even (Function.minimalPeriod w (Sum.inr (Sum.inr j))) then
            (w ^ (Function.minimalPeriod w (Sum.inr (Sum.inr j)) / 2))
              (Sum.inr (Sum.inr j)) else Sum.inr (Sum.inr j)) = Sum.inl (Sum.inl i)
          rw [hper]; exact hw2
        · have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
          suffices G.inducedDots (θ (Sum.inr j)) = M.dots (Sum.inl i) from
            this.trans (by rw [← hM', M.dots_arc])
          refine inducedDots_of_period_pair G (θ (Sum.inr j)) hper (Sum.inl (Sum.inl i))
            {Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} ?_
            (Finset.disjoint_left.mpr (by simp [G, gluingSystem_arc]))
            (id_comp_pair_inv M j) (id_comp_pair_zero M j)
          change (Finset.range 4).image (fun k ↦ (w ^ k) (Sum.inr (Sum.inr j))) = _
          rw [hr4]
          simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
            Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3]
          ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
            gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inl, hM']; tauto
      | inr j' =>
        have hw1 : w (Sum.inr (Sum.inr j)) = Sum.inl (Sum.inr j) := rfl
        have hw2 : (w ^ 2) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inl j') :=
          hstep 1 _ _ (Sum.inr (Sum.inl j')) (by simpa [pow_one] using hw1) (by rw [hw_inl_inr, hM])
        have hw3 : (w ^ 3) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j') :=
          hstep 2 _ _ (Sum.inr (Sum.inr j')) hw2 rfl
        by_cases hjj' : j' = j
        · subst j'
          have hper : Function.minimalPeriod w (Sum.inr (Sum.inr j)) = 3 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw3 fun k _ _ ↦ by
              rcases k with _ | _ | _ | k
              · omega
              · simp [hw1]
              · simp [hw2]
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr]
            change (if Even (Function.minimalPeriod w (Sum.inr (Sum.inr j))) then
              (w ^ (Function.minimalPeriod w (Sum.inr (Sum.inr j)) / 2))
                (Sum.inr (Sum.inr j)) else Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j)
            rw [hper, ite_eq_right (by decide : ¬Even 3)]
          · have hr3 : Finset.range 3 = {0, 1, 2} := by decide
            refine inducedDots_of_period_single G (θ (Sum.inr j)) hper (Sum.inl (Sum.inr j))
              {Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} ?_
              (Finset.disjoint_left.mpr (by simp))
              (by simp [G, gluingSystem_arc, hM]) (id_comp_pair_inv M j) (id_comp_pair_zero M j)
            change (Finset.range 3).image (fun k ↦ (w ^ k) (Sum.inr (Sum.inr j))) = _
            rw [hr3]
            simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
              Equiv.Perm.coe_one, id_eq, hw1, hw2]
            ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        · have hM' : M.arc (Sum.inr j') = Sum.inr j := by rw [← hM, M.arc_apply_arc]
          have hw4 : (w ^ 4) (Sum.inr (Sum.inr j)) = Sum.inl (Sum.inr j') :=
            hstep 3 _ _ (Sum.inl (Sum.inr j')) hw3 rfl
          have hw5 : (w ^ 5) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inl j) :=
            hstep 4 _ _ (Sum.inr (Sum.inl j)) hw4 (by rw [hw_inl_inr, hM'])
          have hw6 : (w ^ 6) (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j) :=
            hstep 5 _ _ (Sum.inr (Sum.inr j)) hw5 rfl
          have hper : Function.minimalPeriod w (Sum.inr (Sum.inr j)) = 6 :=
            minimalPeriod_eq_of_lt w _ (by omega) hw6 fun k _ _ ↦ by
              rcases k with _ | _ | _ | _ | _ | _ | k
              · omega
              · simp [hw1]
              · simp [hw2]
              · simp [hw3, hjj']
              · simp [hw4]
              · simp [hw5]
              · omega
          refine ⟨Subtype.ext ?_, ?_⟩
          · dsimp only [G.coe_inducedArc_apply, θ, compOuterEquiv_inr]
            change (if Even (Function.minimalPeriod w (Sum.inr (Sum.inr j))) then
              (w ^ (Function.minimalPeriod w (Sum.inr (Sum.inr j)) / 2))
                (Sum.inr (Sum.inr j)) else Sum.inr (Sum.inr j)) = Sum.inr (Sum.inr j')
            rw [hper]; exact hw3
          · have hr6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
            refine inducedDots_of_period_pair G (θ (Sum.inr j)) hper (Sum.inl (Sum.inr j))
              ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} ∪
                {Sum.inr (Sum.inl j'), Sum.inr (Sum.inr j')}) ?_
              (Finset.disjoint_left.mpr (by simp [G, gluingSystem_arc])) ?_ ?_
            · change (Finset.range 6).image (fun k ↦ (w ^ k) (Sum.inr (Sum.inr j))) = _
              rw [hr6]
              simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one,
                Equiv.Perm.coe_one, id_eq, hw1, hw2, hw3, hw4, hw5]
              ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, G,
                gluingSystem_arc, Equiv.Perm.sumCongr_apply, Sum.map_inl, hM]
              grind
            · rintro u hu; rcases Finset.mem_union.mp hu with h | h
              exacts [Finset.mem_union_left _ (id_comp_pair_inv M j u h),
                Finset.mem_union_right _ (id_comp_pair_inv M j' u h)]
            · rintro u hu; rcases Finset.mem_union.mp hu with h | h
              exacts [id_comp_pair_zero M j u h, id_comp_pair_zero M j' u h]
  ext x
  · rw [comp_arc_apply, (hwalk_arc x).1, θ.symm_apply_apply]
  · rw [comp_dots_apply, (hwalk_arc x).2]
  · rw [comp_closedIntervals, hclosed_int]; simp
  · rw [comp_closedCircles, hclosed_cir]; simp

/-- Right identity law: `comp M (id n) = M`. -/
@[simp] theorem comp_id {n m : ℕ} (M : CobOne n m) : comp M (id n) = M := by
  calc
    comp M (id n) = refl (refl (comp M (id n))) := (refl_refl _).symm
    _ = refl (comp (refl (id n)) (refl M)) := by rw [refl_comp]
    _ = refl (comp (id n) (refl M)) := by rw [refl_id]
    _ = refl (refl M) := by rw [id_comp]
    _ = M := refl_refl M

/-- Trivial weighted two-involution system on `Fin n ⊕ Fin m` with `glue = 1`. -/
@[expose] def trivialGluing {n m : ℕ} (M : CobOne n m) : TwoInvGluing (Fin n ⊕ Fin m) where
  arc := M.arc; arc_involutive := M.arc_involutive
  glue := 1; glue_involutive _ := rfl; dots := M.dots; dots_arc := M.dots_arc

/-- Canonical identification `(Fin n ⊕ Fin m) ≃ (trivialGluing M).Outer`. -/
@[expose] def trivialOuterEquiv {n m : ℕ} (M : CobOne n m) :
    (Fin n ⊕ Fin m) ≃ (trivialGluing M).Outer where
  toFun x := ⟨x, rfl⟩; invFun y := y.1; left_inv _ := rfl; right_inv _ := rfl

/-- Induced arc involution on `G.sum (trivialGluing M)` transported along `trivialOuterEquiv M`. -/
lemma sum_trivial_right_inducedArc {V : Type*} [Finite V]
    (G : TwoInvGluing V) {n m : ℕ} (M : CobOne n m) (u : (G.sum (trivialGluing M)).Outer) :
    ((G.sumOuterEquiv (trivialGluing M)).trans
      (Equiv.sumCongr (Equiv.refl _) (trivialOuterEquiv M).symm))
        ((G.sum (trivialGluing M)).inducedArc u) = Equiv.Perm.sumCongr G.inducedArc M.arc
        (((G.sumOuterEquiv (trivialGluing M)).trans
          (Equiv.sumCongr (Equiv.refl _) (trivialOuterEquiv M).symm)) u) := by
  have : Fintype V := Fintype.ofFinite V
  simp only [Equiv.trans_apply, TwoInvGluing.sumOuterEquiv_inducedArc, Equiv.sumCongr_apply]
  rcases G.sumOuterEquiv (trivialGluing M) u with x | y
  · rfl
  · simp only [Sum.map_inr, trivialOuterEquiv]
    exact congrArg Sum.inr ((trivialGluing M).coe_inducedArc_of_glue_eq_one rfl y)

/-- Induced dot weights on `G.sum (trivialGluing M)` transported along `trivialOuterEquiv M`. -/
lemma sum_trivial_right_inducedDots {V : Type*} [Fintype V] [DecidableEq V]
    (G : TwoInvGluing V) {n m : ℕ} (M : CobOne n m) (u : (G.sum (trivialGluing M)).Outer) :
    (G.sum (trivialGluing M)).inducedDots u = Sum.elim G.inducedDots M.dots
        (((G.sumOuterEquiv (trivialGluing M)).trans
          (Equiv.sumCongr (Equiv.refl _) (trivialOuterEquiv M).symm)) u) := by
  rw [G.inducedDots_sum (trivialGluing M)]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
  rcases G.sumOuterEquiv (trivialGluing M) u with x | y
  · rfl
  · dsimp only [trivialOuterEquiv, Sum.elim_inr]
    exact (trivialGluing M).inducedDots_of_glue_eq_one rfl _

/-- Induced arc involution on `(trivialGluing M).sum G` transported along `trivialOuterEquiv M`. -/
lemma trivial_left_sum_inducedArc {n m : ℕ} (M : CobOne n m) {V : Type*} [Finite V]
    (G : TwoInvGluing V) (u : ((trivialGluing M).sum G).Outer) :
    (((trivialGluing M).sumOuterEquiv G).trans
      (Equiv.sumCongr (trivialOuterEquiv M).symm (Equiv.refl _)))
        (((trivialGluing M).sum G).inducedArc u) = Equiv.Perm.sumCongr M.arc G.inducedArc
        ((((trivialGluing M).sumOuterEquiv G).trans
          (Equiv.sumCongr (trivialOuterEquiv M).symm (Equiv.refl _))) u) := by
  have : Fintype V := Fintype.ofFinite V
  simp only [Equiv.trans_apply, TwoInvGluing.sumOuterEquiv_inducedArc, Equiv.sumCongr_apply]
  rcases (trivialGluing M).sumOuterEquiv G u with x | y
  · simp only [Sum.map_inl, trivialOuterEquiv]
    exact congrArg Sum.inl ((trivialGluing M).coe_inducedArc_of_glue_eq_one rfl x)
  · rfl

/-- Induced dot weights on `(trivialGluing M).sum G` transported along `trivialOuterEquiv M`. -/
lemma trivial_left_sum_inducedDots {n m : ℕ} (M : CobOne n m) {V : Type*} [Fintype V]
    [DecidableEq V] (G : TwoInvGluing V) (u : ((trivialGluing M).sum G).Outer) :
    ((trivialGluing M).sum G).inducedDots u = Sum.elim M.dots G.inducedDots
        ((((trivialGluing M).sumOuterEquiv G).trans
          (Equiv.sumCongr (trivialOuterEquiv M).symm (Equiv.refl _))) u) := by
  rw [(trivialGluing M).inducedDots_sum G]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
  rcases (trivialGluing M).sumOuterEquiv G u with x | y
  · dsimp only [trivialOuterEquiv, Sum.elim_inl]
    exact (trivialGluing M).inducedDots_of_glue_eq_one rfl _
  · rfl

/-- Closed-component bridge comparing two two-stage contractions via an equivariant bijection of
their total gluing systems. -/
lemma two_stage_closed_bridge {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {S₁ : TwoInvGluing V₁} {S₂ : TwoInvGluing V₂}
    {g₁ : Equiv.Perm V₁} (hg₁ : Function.Involutive g₁) (hdisj₁ : ∀ v, S₁.glue v = v ∨ g₁ v = v)
    {g₂ : Equiv.Perm V₂} (hg₂ : Function.Involutive g₂) (hdisj₂ : ∀ v, S₂.glue v = v ∨ g₂ v = v)
    (α : V₁ ≃ V₂)
    (hα_arc : ∀ v, (S₂.totalGluing hg₂ hdisj₂).arc (α v) = α ((S₁.totalGluing hg₁ hdisj₁).arc v))
    (hα_glue : ∀ v, (S₂.totalGluing hg₂ hdisj₂).glue (α v) = α ((S₁.totalGluing hg₁ hdisj₁).glue v))
    (hα_dots : ∀ v, (S₂.totalGluing hg₂ hdisj₂).dots (α v) = (S₁.totalGluing hg₁ hdisj₁).dots v) :
    S₁.newIntervals + (S₁.stageTwo hg₁ hdisj₁).newIntervals =
      S₂.newIntervals + (S₂.stageTwo hg₂ hdisj₂).newIntervals ∧
    S₁.newCircles + (S₁.stageTwo hg₁ hdisj₁).newCircles =
      S₂.newCircles + (S₂.stageTwo hg₂ hdisj₂).newCircles := by
  refine ⟨?_, ?_⟩
  · rw [S₁.newIntervals_add_stageTwo hg₁ hdisj₁,
      TwoInvGluing.newIntervals_eq_of_equiv α hα_arc hα_glue hα_dots,
      S₂.newIntervals_add_stageTwo hg₂ hdisj₂]
  · rw [S₁.newCircles_add_stageTwo hg₁ hdisj₁,
      TwoInvGluing.newCircles_eq_of_equiv α hα_arc hα_glue hα_dots,
      S₂.newCircles_add_stageTwo hg₂ hdisj₂]

private lemma add_five_comm {M : Type*} [AddCommMonoid M] (a b c d e : M) :
    a + (b + c + (d + e)) = a + b + d + c + e := by abel

/-- Associativity of sequential gluing composition:
`comp (comp M₃ M₂) M₁ = comp M₃ (comp M₂ M₁)`. -/
theorem comp_assoc {n m p q : ℕ} (M₃ : CobOne p q) (M₂ : CobOne m p) (M₁ : CobOne n m) :
    comp (comp M₃ M₂) M₁ = comp M₃ (comp M₂ M₁) := by
  let S₁ := (gluingSystem M₂ M₁).sum (trivialGluing M₃)
  let g₂₃ : Equiv.Perm (((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ⊕ (Fin p ⊕ Fin q)) :=
    Function.Involutive.toPerm (fun v ↦ match v with
      | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
      | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr (Sum.inl j))
      | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inl l)
      | Sum.inr (Sum.inl l) => Sum.inl (Sum.inr (Sum.inr l))
      | Sum.inr (Sum.inr r) => Sum.inr (Sum.inr r))
      (by rintro (((i | j) | (j | l)) | (l | r)) <;> rfl)
  have hg₂₃ : Function.Involutive g₂₃ := fun v ↦ g₂₃.left_inv v
  have hdisj₁ : ∀ v, S₁.glue v = v ∨ g₂₃ v = v := by
    rintro (((i | j) | (j | l)) | (l | r)) <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl;
       exact Or.inl rfl; exact Or.inl rfl]
  let b₁ : S₁.Outer ≃ (gluingSystem M₂ M₁).Outer ⊕ (Fin p ⊕ Fin q) :=
    ((gluingSystem M₂ M₁).sumOuterEquiv (trivialGluing M₃)).trans
      (Equiv.sumCongr (Equiv.refl _) (trivialOuterEquiv M₃).symm)
  let e₁ : S₁.Outer ≃ ((Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin q)) :=
    b₁.trans (Equiv.sumCongr (compOuterEquiv M₂ M₁).symm (Equiv.refl _))
  have h₁_arc : ∀ u, (gluingSystem M₃ (comp M₂ M₁)).arc (e₁ u) =
      e₁ ((S₁.stageTwo hg₂₃ hdisj₁).arc u) := by
    intro u; dsimp only [e₁, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_arc]
    rw [sum_trivial_right_inducedArc (gluingSystem M₂ M₁) M₃ u]; rcases b₁ u with x | y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, gluingSystem_arc, comp_arc_apply]
      congr 1; apply (compOuterEquiv M₂ M₁).injective; simp only [Equiv.apply_symm_apply]
    · rfl
  have h₁_glue : ∀ u, (gluingSystem M₃ (comp M₂ M₁)).glue (e₁ u) =
      e₁ ((S₁.stageTwo hg₂₃ hdisj₁).glue u) := by
    rintro ⟨((i | j) | (j | l)) | (l | r), hu⟩ <;> [rfl; cases hu; cases hu; rfl; rfl; rfl]
  have h₁_dots : ∀ u, (gluingSystem M₃ (comp M₂ M₁)).dots (e₁ u) =
      (S₁.stageTwo hg₂₃ hdisj₁).dots u := by
    intro u; dsimp only [e₁, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_dots]
    rw [sum_trivial_right_inducedDots (gluingSystem M₂ M₁) M₃ u]; rcases b₁ u with x | y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, gluingSystem_dots, Sum.elim_inl,
        comp_dots_apply, Equiv.apply_symm_apply]
    · rfl
  let ψ₁ : (Fin n ⊕ Fin q) ≃ (S₁.stageTwo hg₂₃ hdisj₁).Outer :=
    (compOuterEquiv M₃ (comp M₂ M₁)).trans (TwoInvGluing.outerMap e₁ h₁_glue).symm
  obtain ⟨h1a, h1d, h1i, h1c⟩ :=
    comp_invariants_of_equiv e₁ h₁_arc h₁_glue h₁_dots ψ₁ fun x ↦ by
      rcases x with i | r <;> exact Subtype.ext rfl
  let S₂ := (trivialGluing M₁).sum (gluingSystem M₃ M₂)
  let g₁₂ : Equiv.Perm ((Fin n ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) :=
    Function.Involutive.toPerm (fun v ↦ match v with
      | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
      | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl (Sum.inl j))
      | Sum.inr (Sum.inl (Sum.inl j)) => Sum.inl (Sum.inr j)
      | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inl (Sum.inr l))
      | Sum.inr (Sum.inr y) => Sum.inr (Sum.inr y))
      (by rintro ((i | j) | ((j | l) | (l | r))) <;> rfl)
  have hg₁₂ : Function.Involutive g₁₂ := fun v ↦ g₁₂.left_inv v
  have hdisj₂ : ∀ v, S₂.glue v = v ∨ g₁₂ v = v := by
    rintro ((i | j) | ((j | l) | (l | r))) <;>
      [exact Or.inl rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl;
       exact Or.inr rfl; exact Or.inl rfl]
  let b₂ : S₂.Outer ≃ (Fin n ⊕ Fin m) ⊕ (gluingSystem M₃ M₂).Outer :=
    ((trivialGluing M₁).sumOuterEquiv (gluingSystem M₃ M₂)).trans
      (Equiv.sumCongr (trivialOuterEquiv M₁).symm (Equiv.refl _))
  let e₂ : S₂.Outer ≃ ((Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin q)) :=
    b₂.trans (Equiv.sumCongr (Equiv.refl _) (compOuterEquiv M₃ M₂).symm)
  have h₂_arc : ∀ u, (gluingSystem (comp M₃ M₂) M₁).arc (e₂ u) =
      e₂ ((S₂.stageTwo hg₁₂ hdisj₂).arc u) := by
    intro u; dsimp only [e₂, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_arc]
    rw [trivial_left_sum_inducedArc M₁ (gluingSystem M₃ M₂) u]; rcases b₂ u with x | y
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, gluingSystem_arc, comp_arc_apply]
      congr 1; apply (compOuterEquiv M₃ M₂).injective; simp only [Equiv.apply_symm_apply]
  have h₂_glue : ∀ u, (gluingSystem (comp M₃ M₂) M₁).glue (e₂ u) =
      e₂ ((S₂.stageTwo hg₁₂ hdisj₂).glue u) := by
    rintro ⟨(i | j) | ((j | l) | (l | r)), hu⟩ <;> [rfl; rfl; rfl; cases hu; cases hu; rfl]
  have h₂_dots : ∀ u, (gluingSystem (comp M₃ M₂) M₁).dots (e₂ u) =
      (S₂.stageTwo hg₁₂ hdisj₂).dots u := by
    intro u; dsimp only [e₂, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_dots]
    rw [trivial_left_sum_inducedDots M₁ (gluingSystem M₃ M₂) u]; rcases b₂ u with x | y
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, gluingSystem_dots, Sum.elim_inr,
        comp_dots_apply, Equiv.apply_symm_apply]
  let ψ₂ : (Fin n ⊕ Fin q) ≃ (S₂.stageTwo hg₁₂ hdisj₂).Outer :=
    (compOuterEquiv (comp M₃ M₂) M₁).trans (TwoInvGluing.outerMap e₂ h₂_glue).symm
  obtain ⟨h2a, h2d, h2i, h2c⟩ :=
    comp_invariants_of_equiv e₂ h₂_arc h₂_glue h₂_dots ψ₂ fun x ↦ by
      rcases x with i | r <;> exact Subtype.ext rfl
  let α := Equiv.sumAssoc (Fin n ⊕ Fin m) (Fin m ⊕ Fin p) (Fin p ⊕ Fin q)
  have hα_arc : ∀ v, (S₂.totalGluing hg₁₂ hdisj₂).arc (α v) =
      α ((S₁.totalGluing hg₂₃ hdisj₁).arc v) := by rintro (((i | j) | (j | l)) | (l | r)) <;> rfl
  have hα_glue : ∀ v, (S₂.totalGluing hg₁₂ hdisj₂).glue (α v) =
      α ((S₁.totalGluing hg₂₃ hdisj₁).glue v) := by rintro (((i | j) | (j | l)) | (l | r)) <;> rfl
  have hα_dots : ∀ v, (S₂.totalGluing hg₁₂ hdisj₂).dots (α v) =
      (S₁.totalGluing hg₂₃ hdisj₁).dots v := by rintro (((i | j) | (j | l)) | (l | r)) <;> rfl
  obtain ⟨hbr_i, hbr_c⟩ := two_stage_closed_bridge hg₂₃ hdisj₁ hg₁₂ hdisj₂ α hα_arc hα_glue hα_dots
  let Φ : (S₁.stageTwo hg₂₃ hdisj₁).Outer ≃ (S₂.stageTwo hg₁₂ hdisj₂).Outer :=
    ((S₁.stageOuterEquiv hg₂₃ hdisj₁).trans (TwoInvGluing.outerMap α hα_glue)).trans
      (S₂.stageOuterEquiv hg₁₂ hdisj₂).symm
  have hΦ_arc : ∀ u, (S₂.stageTwo hg₁₂ hdisj₂).inducedArc (Φ u) =
      Φ ((S₁.stageTwo hg₂₃ hdisj₁).inducedArc u) := by
    intro u; apply (S₂.stageOuterEquiv hg₁₂ hdisj₂).injective
    simp only [Φ, Equiv.trans_apply]
    rw [TwoInvGluing.stageOuterEquiv_inducedArc S₂ hg₁₂ hdisj₂, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, TwoInvGluing.inducedArc_outerMap α hα_arc hα_glue,
      TwoInvGluing.stageOuterEquiv_inducedArc S₁ hg₂₃ hdisj₁]
  have hΦ_dots : ∀ u, (S₂.stageTwo hg₁₂ hdisj₂).inducedDots (Φ u) =
      (S₁.stageTwo hg₂₃ hdisj₁).inducedDots u := by
    intro u
    simp only [Φ, Equiv.trans_apply]
    rw [TwoInvGluing.inducedDots_stageTwo S₂ hg₁₂ hdisj₂, Equiv.apply_symm_apply,
      TwoInvGluing.inducedDots_outerMap α hα_arc hα_glue hα_dots,
      TwoInvGluing.inducedDots_stageTwo S₁ hg₂₃ hdisj₁]
  have hΦ_ψ : ∀ x : Fin n ⊕ Fin q, Φ (ψ₁ x) = ψ₂ x := by rintro (i | r) <;> rfl
  ext x
  · apply ψ₂.injective
    rw [← h2a x, ← hΦ_ψ, hΦ_arc, h1a, hΦ_ψ]
  · rw [← h2d x, ← hΦ_ψ, hΦ_dots, h1d]
  · dsimp only [comp_closedIntervals]
    refine DFunLike.congr_fun ?_ x
    rw [← h2i, ← h1i,
      ← zero_add (gluingSystem M₃ M₂).newIntervals,
      ← TwoInvGluing.newIntervals_of_glue_eq_one (S := trivialGluing M₁) rfl,
      ← TwoInvGluing.newIntervals_sum (trivialGluing M₁) (gluingSystem M₃ M₂),
      ← TwoInvGluing.newIntervals_sum_of_glue_eq_one_right (gluingSystem M₂ M₁) (trivialGluing M₃)
        rfl,
      add_assoc M₁.closedIntervals,
      add_assoc (M₂.closedIntervals + M₃.closedIntervals),
      add_right_comm _ M₃.closedIntervals,
      add_right_comm M₂.closedIntervals _ M₃.closedIntervals,
      hbr_i.symm]
    exact add_five_comm _ _ _ _ _
  · dsimp only [comp_closedCircles]
    refine DFunLike.congr_fun ?_ x
    rw [← h2c, ← h1c,
      ← zero_add (gluingSystem M₃ M₂).newCircles,
      ← TwoInvGluing.newCircles_of_glue_eq_one (S := trivialGluing M₁) rfl,
      ← TwoInvGluing.newCircles_sum (trivialGluing M₁) (gluingSystem M₃ M₂),
      ← TwoInvGluing.newCircles_sum_of_glue_eq_one_right (gluingSystem M₂ M₁) (trivialGluing M₃)
        rfl,
      add_assoc M₁.closedCircles,
      add_assoc (M₂.closedCircles + M₃.closedCircles),
      add_right_comm _ M₃.closedCircles,
      add_right_comm M₂.closedCircles _ M₃.closedCircles,
      hbr_c.symm]
    exact add_five_comm _ _ _ _ _

end CategoryLaws

end CobOne
end PaperLib.DottedCobordism
