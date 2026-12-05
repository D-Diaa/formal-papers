module

public import PaperLib.GroupTheory.Growth.Exponential
public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup

/-!
# Trace Monoids, Rigid Words, Free Subsemigroup Pairs, and Trace Semigroups

General theory of **trace monoids** (free partially commutative monoids) and **trace semigroups**
associated to a simple graph `Γ : SimpleGraph V`, built canonically over `PresentedMonoid`,
`PaperLib.FreeMonoid.ThueEquiv`, `PresentedSemigroup`, `Subsemigroup`, and
`Monoid.IsFreeSubsemigroupPair`.

## Main declarations

- `SimpleGraph.traceRel`, `SimpleGraph.traceRel_symm`, `SimpleGraph.rewriteStep_traceRel_symm`,
  `SimpleGraph.thueEquiv_traceRel_iff_rewritesTo`.
- `SimpleGraph.TraceMonoid`, `SimpleGraph.TraceMonoid.mk`, `SimpleGraph.TraceMonoid.of`,
  `SimpleGraph.TraceMonoid.lift`, `SimpleGraph.TraceMonoid.liftEquiv`,
  `SimpleGraph.TraceMonoid.mk_eq_mk_iff_thueEquiv`, `SimpleGraph.TraceMonoid.lengthHom`,
  `SimpleGraph.TraceMonoid.length`, `SimpleGraph.TraceMonoid.length_eq_zero_iff`,
  `SimpleGraph.TraceMonoid.countHom`, `SimpleGraph.TraceMonoid.count`,
  `SimpleGraph.TraceMonoid.of_injective`, `SimpleGraph.TraceMonoid.mulOppositeEquiv`,
  `SimpleGraph.TraceMonoid.commute_of_iff`.
- `SimpleGraph.IsTraceRigidWord`, `SimpleGraph.not_rewriteStep_of_isTraceRigidWord`,
  `SimpleGraph.not_rewriteStep_to_of_isTraceRigidWord`,
  `SimpleGraph.isTraceRigidWord_iff_isRewriteIrreducible`,
  `SimpleGraph.eq_of_mk_eq_of_isTraceRigidWord`,
  `SimpleGraph.TraceMonoid.isFreeSubsemigroupPair_of_not_adj`,
  `SimpleGraph.TraceMonoid.mulEquivFreeMonoidBot`, `SimpleGraph.TraceMonoid.commMonoidTop`.
- `SimpleGraph.TraceMonoid.nonemptySubsemigroup`, `SimpleGraph.traceSemigroupRel`,
  `SimpleGraph.TraceSemigroup`, `SimpleGraph.TraceSemigroup.mulEquivNonemptySubsemigroup`.
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-! ### 1. Commutation Relations and Trace Monoids -/

section TraceRel
variable {V : Type u}

/-- Defining commutation relation of `TraceMonoid Γ`: adjacent vertices satisfy `x * y = y * x`. -/
def traceRel (Γ : SimpleGraph V) (u v : FreeMonoid V) : Prop :=
  ∃ x y : V, Γ.Adj x y ∧ u = FreeMonoid.of x * FreeMonoid.of y ∧
    v = FreeMonoid.of y * FreeMonoid.of x

theorem traceRel_def (Γ : SimpleGraph V) (u v : FreeMonoid V) :
    traceRel Γ u v = (∃ x y : V, Γ.Adj x y ∧ u = FreeMonoid.of x * FreeMonoid.of y ∧
      v = FreeMonoid.of y * FreeMonoid.of x) := rfl

@[simp, grind =] theorem traceRel_iff {Γ : SimpleGraph V} {u v : FreeMonoid V} :
    traceRel Γ u v ↔ ∃ x y : V, Γ.Adj x y ∧ u = FreeMonoid.of x * FreeMonoid.of y ∧
      v = FreeMonoid.of y * FreeMonoid.of x := Iff.rfl

/-- Symmetry of `SimpleGraph.traceRel`. -/
theorem traceRel_symm {Γ : SimpleGraph V} {u v : FreeMonoid V} (h : traceRel Γ u v) :
    traceRel Γ v u := let ⟨x, y, hadj, hu, hv⟩ := h; ⟨y, x, hadj.symm, hv, hu⟩

/-- On the edgeless graph `⊥`, `traceRel ⊥` is empty. -/
theorem traceRel_bot (u v : FreeMonoid V) : ¬ traceRel (⊥ : SimpleGraph V) u v :=
  fun ⟨_, _, h, _, _⟩ ↦ h

/-- Symmetry of one-step rewriting under `SimpleGraph.traceRel`. -/
theorem rewriteStep_traceRel_symm {Γ : SimpleGraph V} {u v : FreeMonoid V}
    (h : PaperLib.FreeMonoid.RewriteStep (traceRel Γ) u v) :
    PaperLib.FreeMonoid.RewriteStep (traceRel Γ) v u := by
  rcases PaperLib.FreeMonoid.rewriteStep_iff.mp h with ⟨p, q, l, r, hlr, hu, hv⟩
  exact PaperLib.FreeMonoid.rewriteStep_iff.mpr ⟨p, q, r, l, traceRel_symm hlr, hv, hu⟩

private lemma rewritesTo_traceRel_symm {Γ : SimpleGraph V} {u v : FreeMonoid V}
    (h : PaperLib.FreeMonoid.RewritesTo (traceRel Γ) u v) :
    PaperLib.FreeMonoid.RewritesTo (traceRel Γ) v u := by
  rw [PaperLib.FreeMonoid.rewritesTo_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single (rewriteStep_traceRel_symm hstep)).trans ih

/-- Because `traceRel Γ` is symmetric, Thue equivalence coincides with multi-step rewriting. -/
theorem thueEquiv_traceRel_iff_rewritesTo {Γ : SimpleGraph V} {u v : FreeMonoid V} :
    PaperLib.FreeMonoid.ThueEquiv (traceRel Γ) u v ↔
      PaperLib.FreeMonoid.RewritesTo (traceRel Γ) u v := by
  refine ⟨fun h ↦ ?_, PaperLib.FreeMonoid.ThueEquiv.of_rewritesTo⟩
  rw [PaperLib.FreeMonoid.thueEquiv_iff_eqvGen] at h
  induction h with
  | rel _ _ hstep => exact .single hstep
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact rewritesTo_traceRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end TraceRel

/-- The trace monoid (free partially commutative monoid) associated to a simple graph `Γ`,
defined as `PresentedMonoid (traceRel Γ)`. -/
def TraceMonoid {V : Type u} (Γ : SimpleGraph V) : Type u := PresentedMonoid (traceRel Γ)

namespace TraceMonoid

section Basic
variable {V : Type u} (Γ : SimpleGraph V)

theorem def_eq : TraceMonoid Γ = PresentedMonoid (traceRel Γ) := rfl

/-- Monoid structure on `SimpleGraph.TraceMonoid Γ`. -/
instance instMonoid : Monoid (TraceMonoid Γ) :=
  inferInstanceAs <| Monoid (PresentedMonoid (traceRel Γ))

/-- The canonical quotient monoid homomorphism `FreeMonoid V →* TraceMonoid Γ`. -/
def mk : FreeMonoid V →* TraceMonoid Γ := PresentedMonoid.mk (traceRel Γ)

theorem mk_def : mk Γ = PresentedMonoid.mk (traceRel Γ) := rfl

/-- The canonical generator map `V → TraceMonoid Γ`. -/
def of (x : V) : TraceMonoid Γ := mk Γ (FreeMonoid.of x)

theorem of_def (x : V) : of Γ x = mk Γ (FreeMonoid.of x) := rfl

@[simp, grind =] theorem mk_of (x : V) : mk Γ (FreeMonoid.of x) = of Γ x := rfl

/-- Induction principle for `SimpleGraph.TraceMonoid Γ` along `TraceMonoid.mk Γ`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : TraceMonoid Γ → Prop} (m : TraceMonoid Γ)
    (h : ∀ w : FreeMonoid V, C (mk Γ w)) : C m := PresentedMonoid.inductionOn m h

/-- The canonical quotient map `TraceMonoid.mk Γ` is surjective. -/
theorem surjective_mk : Function.Surjective (mk Γ) := PresentedMonoid.surjective_mk

variable {Γ}

/-- Two monoid homomorphisms out of `TraceMonoid Γ` agree if they agree on all generators. -/
@[ext] theorem ext {M : Type v} [Monoid M] {φ ψ : TraceMonoid Γ →* M}
    (h : ∀ x : V, φ (of Γ x) = ψ (of Γ x)) : φ = ψ := PresentedMonoid.ext (traceRel Γ) h

/-- Adjacent vertices in `Γ` map to commuting generators in `TraceMonoid Γ`. -/
theorem commute_of_adj {x y : V} (h : Γ.Adj x y) : Commute (of Γ x) (of Γ y) := by
  change of Γ x * of Γ y = of Γ y * of Γ x
  rw [← mk_of, ← mk_of, ← map_mul, ← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel ⟨x, y, h, rfl, rfl⟩

/-- **Word-problem equivalence**:
`mk Γ u = mk Γ v ↔ PaperLib.FreeMonoid.ThueEquiv (traceRel Γ) u v`. -/
theorem mk_eq_mk_iff_thueEquiv {u v : FreeMonoid V} :
    mk Γ u = mk Γ v ↔ PaperLib.FreeMonoid.ThueEquiv (traceRel Γ) u v :=
  PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv

/-- Universal lift of `f : V → M` sending adjacent vertices to commuting elements. -/
def lift {M : Type v} [Monoid M] (f : V → M) (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y)) :
    TraceMonoid Γ →* M :=
  PresentedMonoid.lift f fun _ _ ⟨x, y, hadj, hu, hv⟩ ↦ by
    rw [hu, hv, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
    exact (hf x y hadj).eq

theorem lift_mk {M : Type v} [Monoid M] (f : V → M) (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y))
    (w : FreeMonoid V) : lift f hf (mk Γ w) = FreeMonoid.lift f w := rfl

@[simp, grind =] theorem lift_of {M : Type v} [Monoid M] (f : V → M)
    (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y)) (x : V) : lift f hf (of Γ x) = f x := rfl

@[simp] theorem lift_comp_mk {M : Type v} [Monoid M] (f : V → M)
    (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y)) :
    (lift f hf).comp (mk Γ) = FreeMonoid.lift f := FreeMonoid.hom_eq fun _ ↦ rfl

/-- Universal bijection between `TraceMonoid Γ →* M` and maps `V → M` respecting `Γ.Adj`. -/
def liftEquiv {M : Type v} [Monoid M] :
    (TraceMonoid Γ →* M) ≃ {f : V → M // ∀ x y, Γ.Adj x y → Commute (f x) (f y)} where
  toFun φ := ⟨fun x ↦ φ (of Γ x), fun _ _ hadj ↦ (commute_of_adj hadj).map φ⟩
  invFun f := lift f.1 f.2
  left_inv _ := TraceMonoid.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem liftEquiv_apply {M : Type v} [Monoid M] (φ : TraceMonoid Γ →* M)
    (x : V) : (liftEquiv φ).1 x = φ (of Γ x) := rfl

@[simp, grind =] theorem liftEquiv_symm_apply_of {M : Type v} [Monoid M]
    (f : {f : V → M // ∀ x y, Γ.Adj x y → Commute (f x) (f y)}) (x : V) :
    liftEquiv.symm f (of Γ x) = f.1 x := rfl

end Basic

section Invariants
variable {V : Type u} (Γ : SimpleGraph V)

/-- Bundled word-length monoid homomorphism `TraceMonoid Γ →* Multiplicative ℕ`. -/
def lengthHom : TraceMonoid Γ →* Multiplicative ℕ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) fun _ _ _ ↦ Commute.all _ _

/-- The word length of a trace `m : TraceMonoid Γ`, invariant under all defining commutations. -/
def length (m : TraceMonoid Γ) : ℕ := Multiplicative.toAdd (lengthHom Γ m)

theorem length_def (m : TraceMonoid Γ) : length Γ m = Multiplicative.toAdd (lengthHom Γ m) := rfl

@[simp, grind =] theorem length_one : length Γ 1 = 0 := by simp [length_def]

@[simp, grind =] theorem length_mul (m₁ m₂ : TraceMonoid Γ) :
    length Γ (m₁ * m₂) = length Γ m₁ + length Γ m₂ := by simp [length_def]

@[simp, grind =] theorem length_of (x : V) : length Γ (of Γ x) = 1 := rfl

@[simp, grind =] theorem length_mk (w : FreeMonoid V) : length Γ (mk Γ w) = w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x u ih =>
    rw [map_mul, mk_of, length_mul, length_of, ih, FreeMonoid.toList_of_mul, List.length_cons]
    omega

/-- A trace has word length zero if and only if it is the identity element `1`. -/
theorem length_eq_zero_iff {Γ : SimpleGraph V} {m : TraceMonoid Γ} : length Γ m = 0 ↔ m = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, length_one]⟩
  induction m using TraceMonoid.inductionOn with
  | h w =>
    rw [length_mk, List.length_eq_zero_iff] at h
    rw [show w = 1 from FreeMonoid.ext h, map_one]

theorem mk_eq_one_iff {Γ : SimpleGraph V} {w : FreeMonoid V} : mk Γ w = 1 ↔ w = 1 := by
  rw [← length_eq_zero_iff, length_mk, List.length_eq_zero_iff, FreeMonoid.ext_iff,
    FreeMonoid.toList_one]

theorem mul_eq_one_iff {Γ : SimpleGraph V} {a b : TraceMonoid Γ} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rw [← length_eq_zero_iff, ← length_eq_zero_iff, ← length_eq_zero_iff, length_mul,
    Nat.add_eq_zero_iff]

@[simp, grind .] theorem of_ne_one (x : V) : of Γ x ≠ 1 := fun h ↦ by
  have h0 := length_eq_zero_iff.mpr h; rw [length_of] at h0; exact Nat.one_ne_zero h0

/-- Bundled letter-multiplicity homomorphism `TraceMonoid Γ →* Multiplicative ℕ`. -/
noncomputable def countHom (x : V) : TraceMonoid Γ →* Multiplicative ℕ := by
  classical
  exact lift (fun y ↦ Multiplicative.ofAdd (if y = x then 1 else 0)) fun _ _ _ ↦ Commute.all _ _

/-- The multiplicity of a generator `x : V` in a trace `m : TraceMonoid Γ`. -/
noncomputable def count (x : V) (m : TraceMonoid Γ) : ℕ := Multiplicative.toAdd (countHom Γ x m)

theorem count_def (x : V) (m : TraceMonoid Γ) :
    count Γ x m = Multiplicative.toAdd (countHom Γ x m) := rfl

@[simp, grind =] theorem count_one (x : V) : count Γ x 1 = 0 := by simp [count_def]

@[simp, grind =] theorem count_mul (x : V) (m₁ m₂ : TraceMonoid Γ) :
    count Γ x (m₁ * m₂) = count Γ x m₁ + count Γ x m₂ := by simp [count_def]

@[simp, grind =] theorem count_of_self (x : V) : count Γ x (of Γ x) = 1 := by
  classical
  change Multiplicative.toAdd (Multiplicative.ofAdd (if x = x then 1 else 0)) = 1; simp

theorem count_of_ne {x y : V} (h : x ≠ y) : count Γ x (of Γ y) = 0 := by
  classical
  change Multiplicative.toAdd (Multiplicative.ofAdd (if y = x then 1 else 0)) = 0; simp [h.symm]

@[simp, grind =] theorem count_mk [DecidableEq V] (x : V) (w : FreeMonoid V) :
    count Γ x (mk Γ w) = w.toList.count x := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul y u ih =>
    rw [map_mul, mk_of, count_mul, ih, FreeMonoid.toList_of_mul, List.count_cons]
    by_cases h : x = y
    · subst h; simp only [count_of_self, beq_self_eq_true, ↓reduceIte, Nat.add_comm]
    · rw [count_of_ne Γ h, beq_false_of_ne (Ne.symm h)]; simp

/-- The generator map `TraceMonoid.of Γ : V → TraceMonoid Γ` is injective. -/
theorem of_injective : Function.Injective (of Γ) := fun x y h ↦ by
  by_contra hne
  have h1 := congrArg (count Γ x) h
  rw [count_of_self, count_of_ne Γ hne] at h1; exact Nat.one_ne_zero h1

private lemma lift_op_eq_op_mk_reverse (w : FreeMonoid V) :
    FreeMonoid.lift (fun x ↦ MulOpposite.op (of Γ x)) w =
      MulOpposite.op (mk Γ (FreeMonoid.ofList w.toList.reverse)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x u ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih, FreeMonoid.toList_of_mul, List.reverse_cons,
      FreeMonoid.ofList_append, FreeMonoid.ofList_singleton, map_mul, mk_of, MulOpposite.op_mul]

/-- Canonical monoid isomorphism `(TraceMonoid Γ)ᵐᵒᵖ ≃* TraceMonoid Γ` sending
`MulOpposite.op (of Γ x)` to `of Γ x`, reflecting palindromicity of commutation relations. -/
def mulOppositeEquiv : (TraceMonoid Γ)ᵐᵒᵖ ≃* TraceMonoid Γ :=
  let bwd : TraceMonoid Γ →* (TraceMonoid Γ)ᵐᵒᵖ :=
    lift (fun x ↦ MulOpposite.op (of Γ x)) fun _ _ hadj ↦ (commute_of_adj hadj).op
  let fwd : (TraceMonoid Γ)ᵐᵒᵖ →* TraceMonoid Γ :=
    { toFun := fun q ↦ MulOpposite.unop (bwd (MulOpposite.unop q))
      map_one' := by simp only [MulOpposite.unop_one, map_one]
      map_mul' := fun _ _ ↦ by simp only [MulOpposite.unop_mul, map_mul] }
  have hfb : fwd.comp bwd = MonoidHom.id (TraceMonoid Γ) := TraceMonoid.ext fun _ ↦ rfl
  MonoidHom.toMulEquiv fwd bwd (by
    ext q; induction q using MulOpposite.rec' with | h m =>
    exact MulOpposite.unop_injective (by simpa [fwd, bwd] using DFunLike.congr_fun hfb m)) hfb

@[simp, grind =] theorem mulOppositeEquiv_apply_op_of (x : V) :
    mulOppositeEquiv Γ (MulOpposite.op (of Γ x)) = of Γ x := rfl

@[simp, grind =] theorem mulOppositeEquiv_symm_apply_of (x : V) :
    (mulOppositeEquiv Γ).symm (of Γ x) = MulOpposite.op (of Γ x) := rfl

@[simp, grind =] theorem mulOppositeEquiv_apply_op_mk (w : FreeMonoid V) :
    mulOppositeEquiv Γ (MulOpposite.op (mk Γ w)) = mk Γ (FreeMonoid.ofList w.toList.reverse) := by
  change MulOpposite.unop (FreeMonoid.lift (fun x ↦ MulOpposite.op (of Γ x)) w) = _
  rw [lift_op_eq_op_mk_reverse, MulOpposite.unop_op]

@[simp, grind =] theorem mulOppositeEquiv_symm_apply_mk (w : FreeMonoid V) :
    (mulOppositeEquiv Γ).symm (mk Γ w) =
      MulOpposite.op (mk Γ (FreeMonoid.ofList w.toList.reverse)) := lift_op_eq_op_mk_reverse Γ w

end Invariants

end TraceMonoid

/-! ### 2. Trace-Rigid Words, Free Subsemigroup Pairs, and Extremes -/

section RigidWords
variable {V : Type u}

/-- A word `w : List V` is **trace-rigid** with respect to `Γ` if no two consecutive letters of
`w` are adjacent in `Γ`. -/
def IsTraceRigidWord (Γ : SimpleGraph V) (w : List V) : Prop := w.IsChain (fun x y ↦ ¬ Γ.Adj x y)

theorem isTraceRigidWord_def (Γ : SimpleGraph V) (w : List V) :
    IsTraceRigidWord Γ w = w.IsChain (fun x y ↦ ¬ Γ.Adj x y) := rfl

@[simp, grind =] theorem isTraceRigidWord_iff {Γ : SimpleGraph V} {w : List V} :
    IsTraceRigidWord Γ w ↔ w.IsChain (fun x y ↦ ¬ Γ.Adj x y) := Iff.rfl

theorem isTraceRigidWord_nil (Γ : SimpleGraph V) : IsTraceRigidWord Γ [] := List.IsChain.nil

theorem isTraceRigidWord_singleton (Γ : SimpleGraph V) (x : V) : IsTraceRigidWord Γ [x] :=
  List.IsChain.singleton x

theorem isTraceRigidWord_cons_cons {Γ : SimpleGraph V} {x y : V} {w : List V} :
    IsTraceRigidWord Γ (x :: y :: w) ↔ ¬ Γ.Adj x y ∧ IsTraceRigidWord Γ (y :: w) :=
  List.isChain_cons_cons

/-- Trace-rigidity is inherited by contiguous subwords (infixes). -/
theorem IsTraceRigidWord.of_infix {Γ : SimpleGraph V} {u w : List V}
    (hw : IsTraceRigidWord Γ w) (h : u <:+: w) : IsTraceRigidWord Γ u := List.IsChain.infix hw h

/-- Trace-rigidity is inherited by tails. -/
theorem IsTraceRigidWord.tail {Γ : SimpleGraph V} {w : List V} (hw : IsTraceRigidWord Γ w) :
    IsTraceRigidWord Γ w.tail := List.IsChain.tail hw

/-- Trace-rigidity is inherited by `dropLast`. -/
theorem IsTraceRigidWord.dropLast {Γ : SimpleGraph V} {w : List V} (hw : IsTraceRigidWord Γ w) :
    IsTraceRigidWord Γ w.dropLast := List.IsChain.dropLast hw

/-- Trace-rigidity is invariant under word reversal. -/
theorem IsTraceRigidWord.reverse {Γ : SimpleGraph V} {w : List V} (hw : IsTraceRigidWord Γ w) :
    IsTraceRigidWord Γ w.reverse := by
  rw [isTraceRigidWord_iff, List.isChain_reverse]; exact hw.imp fun _ _ h hadj ↦ h hadj.symm

/-- A trace-rigid word admits no outgoing one-step commutation rewrite. -/
theorem not_rewriteStep_of_isTraceRigidWord {Γ : SimpleGraph V} {w : List V}
    (hw : IsTraceRigidWord Γ w) (v : FreeMonoid V) :
    ¬ PaperLib.FreeMonoid.RewriteStep (traceRel Γ) (FreeMonoid.ofList w) v := by
  intro hstep
  rcases PaperLib.FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, hu, _⟩
  rcases hlr with ⟨x, y, hadj, rfl, _⟩
  have hinf : [x, y] <:+: w := ⟨p.toList, q.toList, by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
      List.singleton_append] using (congrArg FreeMonoid.toList hu).symm⟩
  exact (isTraceRigidWord_cons_cons.mp (hw.of_infix hinf)).1 hadj

/-- A trace-rigid word admits no incoming one-step commutation rewrite. -/
theorem not_rewriteStep_to_of_isTraceRigidWord {Γ : SimpleGraph V} {w : List V}
    (hw : IsTraceRigidWord Γ w) (v : FreeMonoid V) :
    ¬ PaperLib.FreeMonoid.RewriteStep (traceRel Γ) v (FreeMonoid.ofList w) :=
  fun hstep ↦ not_rewriteStep_of_isTraceRigidWord hw v (rewriteStep_traceRel_symm hstep)

/-- A word is trace-rigid iff `FreeMonoid.ofList w` is irreducible under `traceRel Γ`. -/
theorem isTraceRigidWord_iff_isRewriteIrreducible {Γ : SimpleGraph V} {w : List V} :
    IsTraceRigidWord Γ w ↔
      PaperLib.FreeMonoid.IsRewriteIrreducible (traceRel Γ) (FreeMonoid.ofList w) := by
  refine ⟨fun hw ↦
    PaperLib.FreeMonoid.isRewriteIrreducible_iff.mpr (not_rewriteStep_of_isTraceRigidWord hw),
    fun hirr ↦ ?_⟩
  rw [isTraceRigidWord_iff, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ hw hadj
  have hstep : PaperLib.FreeMonoid.RewriteStep (traceRel Γ) (FreeMonoid.ofList w)
      (FreeMonoid.ofList l₁ * (FreeMonoid.of b * FreeMonoid.of a) * FreeMonoid.ofList l₂) := by
    refine PaperLib.FreeMonoid.rewriteStep_iff.mpr ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂,
      FreeMonoid.of a * FreeMonoid.of b, FreeMonoid.of b * FreeMonoid.of a,
      ⟨a, b, hadj, rfl, rfl⟩, ?_, rfl⟩
    rw [hw]; apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
      List.cons_append, List.nil_append]
  exact (PaperLib.FreeMonoid.isRewriteIrreducible_iff.mp hirr) _ hstep

/-- **Rigidity uniqueness**: a trace-rigid word is the unique word in `FreeMonoid V` representing
its image in `TraceMonoid Γ`. -/
theorem eq_of_mk_eq_of_isTraceRigidWord {Γ : SimpleGraph V} {u : FreeMonoid V} {w : List V}
    (h : TraceMonoid.mk Γ u = TraceMonoid.mk Γ (FreeMonoid.ofList w))
    (hw : IsTraceRigidWord Γ w) : u = FreeMonoid.ofList w := by
  have hrew : PaperLib.FreeMonoid.RewritesTo (traceRel Γ) (FreeMonoid.ofList w) u :=
    thueEquiv_traceRel_iff_rewritesTo.mp (TraceMonoid.mk_eq_mk_iff_thueEquiv.mp h.symm)
  exact ((isTraceRigidWord_iff_isRewriteIrreducible.mp hw).eq_of_rewritesTo hrew).symm

end RigidWords

namespace TraceMonoid

section CommutationAndExtremes
variable {V : Type u} {Γ : SimpleGraph V}

/-- Two generators `of Γ x` and `of Γ y` commute in `TraceMonoid Γ` iff `x = y` or `Γ.Adj x y`. -/
theorem commute_of_iff {x y : V} : Commute (of Γ x) (of Γ y) ↔ x = y ∨ Γ.Adj x y := by
  refine ⟨fun hcomm ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ Commute.refl _) commute_of_adj⟩
  by_contra hnot; push Not at hnot
  have hrig : IsTraceRigidWord Γ [x, y] :=
    isTraceRigidWord_cons_cons.mpr ⟨hnot.2, isTraceRigidWord_singleton Γ y⟩
  have hmk : mk Γ (FreeMonoid.of y * FreeMonoid.of x) = mk Γ (FreeMonoid.ofList [x, y]) := by
    rw [map_mul, mk_of, mk_of, ← hcomm.eq]; simp [FreeMonoid.ofList_cons]
  have hEq := congrArg FreeMonoid.toList (eq_of_mk_eq_of_isTraceRigidWord hmk hrig)
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at hEq
  exact hnot.1 hEq.1.symm

private lemma boolWordEval_of_eq_mk (x y : V) (w : List Bool) :
    Monoid.boolWordEval (of Γ x) (of Γ y) w =
      mk Γ (FreeMonoid.ofList (w.map fun b ↦ cond b x y)) := by
  induction w with
  | nil => simp [Monoid.boolWordEval_nil]
  | cons b tl ih =>
    rw [Monoid.boolWordEval_cons, ih, List.map_cons, FreeMonoid.ofList_cons, map_mul, mk_of]
    cases b <;> rfl

/-- Distinct non-adjacent vertices `x` and `y` in `Γ` generate a free subsemigroup pair
`(of Γ x, of Γ y)` in `TraceMonoid Γ`. -/
theorem isFreeSubsemigroupPair_of_not_adj {x y : V} (hxy : x ≠ y) (hnadj : ¬ Γ.Adj x y) :
    Monoid.IsFreeSubsemigroupPair (of Γ x) (of Γ y) := by
  rw [Monoid.isFreeSubsemigroupPair_iff]; intro w₁ w₂ heq
  rw [boolWordEval_of_eq_mk, boolWordEval_of_eq_mk] at heq
  have hrig : IsTraceRigidWord Γ (w₂.map fun b ↦ cond b x y) := by
    rw [isTraceRigidWord_iff, List.isChain_map]
    refine List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun a b _ _ _ ↦ ?_
    cases a <;> cases b
    exacts [Γ.loopless.irrefl y, fun h ↦ hnadj h.symm, hnadj, Γ.loopless.irrefl x]
  have hlist := congrArg FreeMonoid.toList (eq_of_mk_eq_of_isTraceRigidWord heq hrig)
  refine List.map_injective_iff.mpr (fun a b hab ↦ ?_) hlist
  cases a <;> cases b; exacts [rfl, (hxy hab.symm).elim, (hxy hab).elim, rfl]

/-- On the edgeless graph `⊥`, `TraceMonoid (⊥ : SimpleGraph V)` is canonically isomorphic to
`FreeMonoid V`. -/
def mulEquivFreeMonoidBot : TraceMonoid (⊥ : SimpleGraph V) ≃* FreeMonoid V :=
  MonoidHom.toMulEquiv (lift FreeMonoid.of fun _ _ h ↦ h.elim) (mk (⊥ : SimpleGraph V))
    (TraceMonoid.ext fun _ ↦ rfl) (FreeMonoid.hom_eq fun _ ↦ rfl)

@[simp, grind =] theorem mulEquivFreeMonoidBot_of (x : V) :
    mulEquivFreeMonoidBot (of (⊥ : SimpleGraph V) x) = FreeMonoid.of x := rfl

@[simp, grind =] theorem mulEquivFreeMonoidBot_mk (w : FreeMonoid V) :
    mulEquivFreeMonoidBot (mk (⊥ : SimpleGraph V) w) = w := mulEquivFreeMonoidBot.apply_symm_apply w

@[simp, grind =] theorem mulEquivFreeMonoidBot_symm_apply (w : FreeMonoid V) :
    mulEquivFreeMonoidBot.symm w = mk (⊥ : SimpleGraph V) w := rfl

/-- On the complete graph `⊤`, multiplication in `TraceMonoid (⊤ : SimpleGraph V)` is
commutative. -/
theorem mul_comm_of_top (a b : TraceMonoid (⊤ : SimpleGraph V)) : a * b = b * a := by
  have hof : ∀ x : V, Commute (of (⊤ : SimpleGraph V) x) b := fun x ↦ by
    induction b using TraceMonoid.inductionOn with | h v =>
    induction v using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact Commute.one_right _
    | of_mul y v ihv =>
      rw [map_mul, mk_of]; exact Commute.mul_right (commute_of_iff.mpr (eq_or_ne x y)) ihv
  change Commute a b
  induction a using TraceMonoid.inductionOn with | h u =>
  induction u using FreeMonoid.inductionOn' with
  | one => rw [map_one]; exact Commute.one_left b
  | of_mul x u ihu => rw [map_mul, mk_of]; exact Commute.mul_left (hof x) ihu

/-- On the complete graph `⊤`, `TraceMonoid (⊤ : SimpleGraph V)` is a commutative monoid. -/
@[instance_reducible] def commMonoidTop : CommMonoid (TraceMonoid (⊤ : SimpleGraph V)) :=
  { instMonoid (⊤ : SimpleGraph V) with mul_comm := mul_comm_of_top }

/-- Multiplication on `TraceMonoid (⊤ : SimpleGraph V)` is commutative. -/
instance instIsMulCommutativeTop : IsMulCommutative (TraceMonoid (⊤ : SimpleGraph V)) :=
  ⟨⟨mul_comm_of_top⟩⟩

/-- The subsemigroup of non-identity elements `{m : TraceMonoid Γ | m ≠ 1}`. -/
def nonemptySubsemigroup (Γ : SimpleGraph V) : Subsemigroup (TraceMonoid Γ) where
  carrier := {m | m ≠ 1}
  mul_mem' := fun ha _ hab ↦ ha (mul_eq_one_iff.mp hab).1

theorem nonemptySubsemigroup_def (Γ : SimpleGraph V) :
    (nonemptySubsemigroup Γ : Set (TraceMonoid Γ)) = {m | m ≠ 1} := rfl

@[simp, grind =] theorem mem_nonemptySubsemigroup_iff {m : TraceMonoid Γ} :
    m ∈ nonemptySubsemigroup Γ ↔ m ≠ 1 := Iff.rfl

end CommutationAndExtremes

end TraceMonoid

/-! ### 3. Nonempty Trace Semigroups -/

section TraceSemigroupRel
variable {V : Type u}

/-- The defining positive semigroup commutation relations of `TraceSemigroup Γ`. -/
def traceSemigroupRel (Γ : SimpleGraph V) : Set (FreeSemigroup V × FreeSemigroup V) :=
  {p | ∃ x y : V, Γ.Adj x y ∧
    p = (FreeSemigroup.of x * FreeSemigroup.of y, FreeSemigroup.of y * FreeSemigroup.of x)}

theorem traceSemigroupRel_def (Γ : SimpleGraph V) :
    traceSemigroupRel Γ = {p | ∃ x y : V, Γ.Adj x y ∧
      p = (FreeSemigroup.of x * FreeSemigroup.of y, FreeSemigroup.of y * FreeSemigroup.of x)} := rfl

@[simp, grind =] theorem mem_traceSemigroupRel_iff {Γ : SimpleGraph V}
    {p : FreeSemigroup V × FreeSemigroup V} : p ∈ traceSemigroupRel Γ ↔ ∃ x y : V, Γ.Adj x y ∧
      p = (FreeSemigroup.of x * FreeSemigroup.of y, FreeSemigroup.of y * FreeSemigroup.of x) :=
  Iff.rfl

end TraceSemigroupRel

/-- The trace semigroup (nonempty free partially commutative semigroup) associated to a simple
graph `Γ`, defined as `PresentedSemigroup (traceSemigroupRel Γ)`. -/
def TraceSemigroup {V : Type u} (Γ : SimpleGraph V) : Type u :=
  PresentedSemigroup (traceSemigroupRel Γ)

namespace TraceSemigroup

section Basic
variable {V : Type u} (Γ : SimpleGraph V)

theorem def_eq : TraceSemigroup Γ = PresentedSemigroup (traceSemigroupRel Γ) := rfl

/-- Semigroup structure on `SimpleGraph.TraceSemigroup Γ`. -/
instance instSemigroup : Semigroup (TraceSemigroup Γ) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (traceSemigroupRel Γ))

/-- The canonical quotient semigroup homomorphism `FreeSemigroup V →ₙ* TraceSemigroup Γ`. -/
def mk : FreeSemigroup V →ₙ* TraceSemigroup Γ := PresentedSemigroup.mk (traceSemigroupRel Γ)

theorem mk_def : mk Γ = PresentedSemigroup.mk (traceSemigroupRel Γ) := rfl

/-- The canonical generator map `V → TraceSemigroup Γ`. -/
def of (x : V) : TraceSemigroup Γ := mk Γ (FreeSemigroup.of x)

theorem of_def (x : V) : of Γ x = mk Γ (FreeSemigroup.of x) := rfl

@[simp, grind =] theorem mk_of (x : V) : mk Γ (FreeSemigroup.of x) = of Γ x := rfl

/-- Induction principle for `SimpleGraph.TraceSemigroup Γ` along `TraceSemigroup.mk Γ`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : TraceSemigroup Γ → Prop} (s : TraceSemigroup Γ)
    (h : ∀ w : FreeSemigroup V, C (mk Γ w)) : C s :=
  PresentedSemigroup.inductionOn (traceSemigroupRel Γ) s h

/-- The canonical quotient map `TraceSemigroup.mk Γ` is surjective. -/
theorem surjective_mk : Function.Surjective (mk Γ) := PresentedSemigroup.surjective_mk _

variable {Γ}

/-- Two semigroup homomorphisms out of `TraceSemigroup Γ` agree if they agree on generators. -/
@[ext] theorem ext {S : Type v} [Semigroup S] {φ ψ : TraceSemigroup Γ →ₙ* S}
    (h : ∀ x : V, φ (of Γ x) = ψ (of Γ x)) : φ = ψ := PresentedSemigroup.ext h

/-- Adjacent vertices in `Γ` map to commuting generators in `TraceSemigroup Γ`. -/
theorem commute_of_adj {x y : V} (h : Γ.Adj x y) : Commute (of Γ x) (of Γ y) := by
  change of Γ x * of Γ y = of Γ y * of Γ x
  rw [← mk_of, ← mk_of, ← map_mul, ← map_mul]
  exact PresentedSemigroup.mk_eq_mk_of_mem ⟨x, y, h, rfl⟩

/-- Universal lift of `f : V → S` sending adjacent vertices to commuting elements. -/
def lift {S : Type v} [Semigroup S] (f : V → S)
    (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y)) : TraceSemigroup Γ →ₙ* S :=
  PresentedSemigroup.lift f fun _ _ ⟨x, y, hadj, hEq⟩ ↦ by
    cases hEq; simp only [map_mul, FreeSemigroup.lift_of]; exact (hf x y hadj).eq

@[simp, grind =] theorem lift_of {S : Type v} [Semigroup S] (f : V → S)
    (hf : ∀ x y, Γ.Adj x y → Commute (f x) (f y)) (x : V) : lift f hf (of Γ x) = f x := rfl

/-- Universal bijection between `TraceSemigroup Γ →ₙ* S` and maps `V → S` respecting `Γ.Adj`. -/
def liftEquiv {S : Type v} [Semigroup S] :
    (TraceSemigroup Γ →ₙ* S) ≃ {f : V → S // ∀ x y, Γ.Adj x y → Commute (f x) (f y)} where
  toFun φ := ⟨fun x ↦ φ (of Γ x), fun _ _ hadj ↦ (commute_of_adj hadj).map φ⟩
  invFun f := lift f.1 f.2
  left_inv _ := TraceSemigroup.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem liftEquiv_apply {S : Type v} [Semigroup S] (φ : TraceSemigroup Γ →ₙ* S)
    (x : V) : (liftEquiv φ).1 x = φ (of Γ x) := rfl

@[simp, grind =] theorem liftEquiv_symm_apply_of {S : Type v} [Semigroup S]
    (f : {f : V → S // ∀ x y, Γ.Adj x y → Commute (f x) (f y)}) (x : V) :
    liftEquiv.symm f (of Γ x) = f.1 x := rfl

/-- Canonical semigroup isomorphism `TraceSemigroup Γ ≃* TraceMonoid.nonemptySubsemigroup Γ`
identifying `TraceSemigroup Γ` with the non-identity traces in `TraceMonoid Γ`. -/
def mulEquivNonemptySubsemigroup (Γ : SimpleGraph V) :
    TraceSemigroup Γ ≃* TraceMonoid.nonemptySubsemigroup Γ :=
  let fwd : TraceSemigroup Γ →ₙ* TraceMonoid.nonemptySubsemigroup Γ :=
    lift (fun x ↦ ⟨TraceMonoid.of Γ x, TraceMonoid.of_ne_one Γ x⟩) fun _ _ hadj ↦
      Subtype.ext (TraceMonoid.commute_of_adj hadj).eq
  have hcoe_fwd : ∀ w : FreeSemigroup V,
      (fwd (mk Γ w) : TraceMonoid Γ) = TraceMonoid.mk Γ (FreeSemigroup.toFreeMonoid w) := fun w ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => rfl
    | ih2 _ _ _ ih =>
      simp only [map_mul, mk_of, FreeSemigroup.toFreeMonoid_of, TraceMonoid.mk_of,
        MulMemClass.coe_mul, ih]; rfl
  let toWithOne : TraceMonoid Γ →* WithOne (TraceSemigroup Γ) :=
    TraceMonoid.lift (fun x ↦ WithOne.coe (of Γ x)) fun x y hadj ↦ by
      change WithOne.coe (of Γ x) * WithOne.coe (of Γ y) =
        WithOne.coe (of Γ y) * WithOne.coe (of Γ x)
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, (commute_of_adj hadj).eq]
  have hwithOne : ∀ w : FreeSemigroup V,
      toWithOne (TraceMonoid.mk Γ (FreeSemigroup.toFreeMonoid w)) =
        WithOne.coe (mk Γ w) := fun w ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => rfl
    | ih2 _ _ _ ih =>
      simp only [map_mul, FreeSemigroup.toFreeMonoid_of, TraceMonoid.mk_of, mk_of, ih,
        WithOne.coe_mul]; rfl
  have hne : ∀ {m : TraceMonoid Γ}, m ≠ 1 → toWithOne m ≠ 1 := fun {m} hm ↦ by
    induction m using TraceMonoid.inductionOn with | h w =>
    rcases FreeSemigroup.eq_one_or_toFreeMonoid w with rfl | ⟨s, rfl⟩
    · exact (hm (map_one _)).elim
    · rw [hwithOne]; exact WithOne.coe_ne_one
  let bwd : TraceMonoid.nonemptySubsemigroup Γ →ₙ* TraceSemigroup Γ :=
    { toFun := fun m ↦ WithOne.unone (hne m.2)
      map_mul' := fun _ _ ↦ WithOne.coe_injective <| by
        rw [WithOne.coe_mul, WithOne.coe_unone, WithOne.coe_unone, WithOne.coe_unone,
          MulMemClass.coe_mul, map_mul] }
  have hleft : ∀ s : TraceSemigroup Γ, bwd (fwd s) = s := fun s ↦ by
    induction s using TraceSemigroup.inductionOn with | h w =>
    apply WithOne.coe_injective
    change WithOne.coe (WithOne.unone (hne (fwd (mk Γ w)).2)) = WithOne.coe (mk Γ w)
    rw [WithOne.coe_unone, hcoe_fwd, hwithOne]
  MulHom.toMulEquiv fwd bwd (MulHom.ext hleft) (MulHom.ext fun m ↦ by
    obtain ⟨w, hw⟩ := TraceMonoid.surjective_mk Γ m.1
    rcases FreeSemigroup.eq_one_or_toFreeMonoid w with rfl | ⟨s, rfl⟩
    · exact (m.2 (hw.symm.trans (map_one _))).elim
    · have hm : m = fwd (mk Γ s) := Subtype.ext (hw.symm.trans (hcoe_fwd s).symm)
      rw [hm, MulHom.comp_apply, MulHom.id_apply, hleft])

@[simp, grind =] theorem mulEquivNonemptySubsemigroup_apply_of (Γ : SimpleGraph V) (x : V) :
    mulEquivNonemptySubsemigroup Γ (of Γ x) =
      ⟨TraceMonoid.of Γ x, TraceMonoid.of_ne_one Γ x⟩ := rfl

@[simp, grind =] theorem coe_mulEquivNonemptySubsemigroup_apply_mk (Γ : SimpleGraph V)
    (w : FreeSemigroup V) : (mulEquivNonemptySubsemigroup Γ (mk Γ w) : TraceMonoid Γ) =
      TraceMonoid.mk Γ (FreeSemigroup.toFreeMonoid w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ih =>
    simp only [map_mul, mk_of, FreeSemigroup.toFreeMonoid_of, TraceMonoid.mk_of,
      MulMemClass.coe_mul, mulEquivNonemptySubsemigroup_apply_of, ih]

@[simp, grind =] theorem mulEquivNonemptySubsemigroup_symm_apply_of (Γ : SimpleGraph V) (x : V) :
    (mulEquivNonemptySubsemigroup Γ).symm ⟨TraceMonoid.of Γ x, TraceMonoid.of_ne_one Γ x⟩ =
      of Γ x := (mulEquivNonemptySubsemigroup Γ).symm_apply_apply (of Γ x)

end Basic

end TraceSemigroup

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Witnesses

/-- `[Nontrivial]` witness: `TraceMonoid (⊥ : SimpleGraph (Fin 3))` is nontrivial. -/
theorem nontrivial_traceMonoid_bot_fin3 : Nontrivial (TraceMonoid (⊥ : SimpleGraph (Fin 3))) :=
  ⟨⟨TraceMonoid.of ⊥ 0, TraceMonoid.of ⊥ 1, fun h ↦
    (by decide : (0 : Fin 3) ≠ 1) (TraceMonoid.of_injective _ h)⟩⟩

/-- `[Nontrivial]` witness: `TraceMonoid (⊤ : SimpleGraph (Fin 3))` is nontrivial. -/
theorem nontrivial_traceMonoid_top_fin3 : Nontrivial (TraceMonoid (⊤ : SimpleGraph (Fin 3))) :=
  ⟨⟨TraceMonoid.of ⊤ 0, TraceMonoid.of ⊤ 1, fun h ↦
    (by decide : (0 : Fin 3) ≠ 1) (TraceMonoid.of_injective _ h)⟩⟩

/-- `[Nontrivial]` witness: `TraceSemigroup (⊥ : SimpleGraph (Fin 3))` is nontrivial. -/
theorem nontrivial_traceSemigroup_bot_fin3 :
    Nontrivial (TraceSemigroup (⊥ : SimpleGraph (Fin 3))) := by
  refine ⟨⟨TraceSemigroup.of ⊥ 0, TraceSemigroup.of ⊥ 1, fun h ↦ ?_⟩⟩
  have hcoe := congrArg (fun s ↦ (TraceSemigroup.mulEquivNonemptySubsemigroup ⊥ s).1) h
  exact (by decide : (0 : Fin 3) ≠ 1) (TraceMonoid.of_injective _ hcoe)

/-- Positive commutation witness on `⊤ : SimpleGraph (Fin 3)`: generators `0` and `1` commute. -/
theorem commute_of_top_fin3 :
    Commute (TraceMonoid.of (⊤ : SimpleGraph (Fin 3)) 0)
      (TraceMonoid.of (⊤ : SimpleGraph (Fin 3)) 1) := TraceMonoid.commute_of_adj (by decide)

/-- Negative commutation witness on `⊥ : SimpleGraph (Fin 3)`: `0` and `1` do not commute. -/
theorem not_commute_of_bot_fin3 :
    ¬ Commute (TraceMonoid.of (⊥ : SimpleGraph (Fin 3)) 0)
      (TraceMonoid.of (⊥ : SimpleGraph (Fin 3)) 1) := by
  rw [TraceMonoid.commute_of_iff]; rintro (h | h); exacts [(by decide : (0 : Fin 3) ≠ 1) h, h]

/-- Positive `IsTraceRigidWord` witness on `⊥ : SimpleGraph (Fin 3)`: `[0, 1, 2]` is rigid. -/
theorem isTraceRigidWord_bot_fin3 : IsTraceRigidWord (⊥ : SimpleGraph (Fin 3)) [0, 1, 2] :=
  isTraceRigidWord_cons_cons.mpr ⟨id, isTraceRigidWord_cons_cons.mpr
    ⟨id, isTraceRigidWord_singleton _ 2⟩⟩

/-- Negative `IsTraceRigidWord` witness on `⊤ : SimpleGraph (Fin 3)`: `[0, 1, 2]` is not rigid. -/
theorem not_isTraceRigidWord_top_fin3 : ¬ IsTraceRigidWord (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] :=
  fun h ↦ (isTraceRigidWord_cons_cons.mp h).1 (by decide)

/-- Positive `Monoid.IsFreeSubsemigroupPair` witness on `⊥ : SimpleGraph (Fin 3)`. -/
theorem isFreeSubsemigroupPair_bot_fin3 :
    Monoid.IsFreeSubsemigroupPair (TraceMonoid.of (⊥ : SimpleGraph (Fin 3)) 0)
      (TraceMonoid.of (⊥ : SimpleGraph (Fin 3)) 1) :=
  TraceMonoid.isFreeSubsemigroupPair_of_not_adj (by decide) id

/-- Negative `Monoid.IsFreeSubsemigroupPair` witness on `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isFreeSubsemigroupPair_top_fin3 :
    ¬ Monoid.IsFreeSubsemigroupPair (TraceMonoid.of (⊤ : SimpleGraph (Fin 3)) 0)
      (TraceMonoid.of (⊤ : SimpleGraph (Fin 3)) 1) :=
  Monoid.not_isFreeSubsemigroupPair_commute commute_of_top_fin3

end Witnesses

end SimpleGraph
