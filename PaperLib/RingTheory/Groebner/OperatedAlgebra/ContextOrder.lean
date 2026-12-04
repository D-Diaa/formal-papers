module

public import PaperLib.RingTheory.Groebner.OperatedAlgebra.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFounded

/-!
# Star-Bracketed Operated Contexts, Monomial Orders, and the Guo–Sit–Zhang Order

This module develops star-bracketed operated contexts, the explicit context-substitution
characterization of generated operated ideals, monomial operated orders, and the Guo–Sit–Zhang
monomial well-order on free operated semigroups:

1. **Star-bracketed operated contexts (`OperatedContext`)**: formal single-hole operated contexts
   (`hole`, `leftMul`, `rightMul`, `op`) over an alphabet `X`, equipped with word substitution
   `substWord`, context composition `comp` forming a `Monoid`, operator degree `rDegree`, and
   `R`-linear algebra substitution `subst : FreeOperatedAlgebra R X →ₗ[R] FreeOperatedAlgebra R X`.
2. **Span characterization of generated operated ideals (`OperatedIdeal.span_eq_submodule_span`,
   `OperatedIdeal.mem_span_iff`)**: over any commutative semiring `R`, the operated ideal
   `OperatedIdeal.span R FreeOperatedAlgebra.op S` equals the `R`-submodule spanned by all context
   substitutions `q.subst s` with `q : OperatedContext X` and `s ∈ S`.
3. **Monomial operated orders (`IsMonomialOperatedOrder`)**: well-orders on `OperatedWord X`
   strictly compatible with left multiplication, right multiplication, and `op`, together with
   strict monotonicity `lt_substWord` and strict expansiveness `lt_substWord_self` under
   non-trivial operated contexts.
4. **Guo–Sit–Zhang monomial well-order (`OperatedLetter.gszLt`, `OperatedWord.gszLt`)**: given a
   well-order `r` on `X`, the graded length-lexicographic order on `OperatedWord X` comparing
   operator degree `rDegree`, top-level word length `wordLength`, and `List.Lex` on `toLetters`,
   together with proofs of well-orderedness (`isWellOrder_gszLt`) and monomial compatibility
   (`isMonomialOperatedOrder_gszLt`).

## Main declarations

- `OperatedContext`, `OperatedContext.substWord`, `OperatedContext.substWord_injective`,
  `OperatedContext.comp`, `OperatedContext.instMonoid`, `OperatedContext.comp_substWord`,
  `OperatedContext.rDegree`, `OperatedContext.rDegree_substWord`, `OperatedContext.subst`:
  single-hole operated contexts, word and linear algebra substitution, and monoid composition.
- `OperatedIdeal.span_eq_submodule_span`, `OperatedIdeal.mem_span_iff`: explicit `R`-linear span
  characterization of generated operated ideals in `FreeOperatedAlgebra R X`.
- `IsMonomialOperatedOrder`, `IsMonomialOperatedOrder.lt_mul_left_self`,
  `IsMonomialOperatedOrder.lt_mul_right_self`, `IsMonomialOperatedOrder.lt_op_self`,
  `IsMonomialOperatedOrder.lt_substWord`, `IsMonomialOperatedOrder.lt_substWord_self`: monomial
  operated well-orders and strict context substitution inequalities.
- `OperatedLetter.gszLt`, `OperatedWord.gszLt`, `OperatedWord.gszLt_iff`,
  `OperatedWord.isWellOrder_gszLt`, `OperatedWord.isMonomialOperatedOrder_gszLt`: the
  Guo–Sit–Zhang monomial well-order on `OperatedWord X` and concrete witnesses.
-/

public section

universe u v w

namespace PaperLib.OperatedAlgebra

/-! ### 1. Star-bracketed operated contexts and substitution -/

/-- Single-hole star-bracketed operated contexts over an alphabet `X`, built inductively from the
empty context `hole` (`★`) via left word multiplication, right word multiplication, and the unary
operator `op`. -/
inductive OperatedContext (X : Type u) : Type u
  /-- The trivial empty context `★`. -/
  | hole : OperatedContext X
  /-- Left multiplication `a * q` by a formal operated word `a`. -/
  | leftMul (a : OperatedWord X) (q : OperatedContext X) : OperatedContext X
  /-- Right multiplication `q * b` by a formal operated word `b`. -/
  | rightMul (q : OperatedContext X) (b : OperatedWord X) : OperatedContext X
  /-- Application of the formal unary operator `op q`. -/
  | op (q : OperatedContext X) : OperatedContext X
  deriving DecidableEq

namespace OperatedContext

section WordSubst

variable {X : Type u}

/-- The trivial context `.hole` provides a canonical `Inhabited` instance. -/
instance instInhabited : Inhabited (OperatedContext X) := ⟨.hole⟩

/-- Substitute an operated word `u` into the unique hole of an operated context `q`. -/
def substWord : OperatedContext X → OperatedWord X → OperatedWord X
  | .hole, u => u
  | .leftMul a q, u => a * q.substWord u
  | .rightMul q b, u => q.substWord u * b
  | .op q, u => .op (q.substWord u)

lemma substWord_def (q : OperatedContext X) (u : OperatedWord X) :
    q.substWord u = match q with
      | .hole => u
      | .leftMul a q' => a * q'.substWord u
      | .rightMul q' b => q'.substWord u * b
      | .op q' => .op (q'.substWord u) := by
  cases q <;> rfl

@[simp, grind =]
lemma substWord_hole (u : OperatedWord X) : (.hole : OperatedContext X).substWord u = u := by rfl

@[simp, grind =]
lemma substWord_leftMul (a : OperatedWord X) (q : OperatedContext X) (u : OperatedWord X) :
    (OperatedContext.leftMul a q).substWord u = a * q.substWord u := by rfl

@[simp, grind =]
lemma substWord_rightMul (q : OperatedContext X) (b : OperatedWord X) (u : OperatedWord X) :
    (OperatedContext.rightMul q b).substWord u = q.substWord u * b := by rfl

@[simp, grind =]
lemma substWord_op (q : OperatedContext X) (u : OperatedWord X) :
    (OperatedContext.op q).substWord u = .op (q.substWord u) := by rfl

/-- Word substitution into a fixed operated context `q` is injective. -/
lemma substWord_injective (q : OperatedContext X) : Function.Injective q.substWord := by
  induction q with
  | hole => exact fun _ _ h ↦ h
  | leftMul a q ih => exact fun _ _ h ↦ ih (mul_left_cancel h)
  | rightMul q b ih => exact fun _ _ h ↦ ih (mul_right_cancel h)
  | op q ih => exact fun _ _ h ↦ ih (OperatedWord.op_injective h)

@[simp]
lemma substWord_inj (q : OperatedContext X) {u v : OperatedWord X} :
    q.substWord u = q.substWord v ↔ u = v :=
  q.substWord_injective.eq_iff

/-- Composition `q₁.comp q₂` of operated contexts obtained by substituting `q₂` into the hole of
`q₁`. -/
def comp : OperatedContext X → OperatedContext X → OperatedContext X
  | .hole, q₂ => q₂
  | .leftMul a q₁, q₂ => .leftMul a (q₁.comp q₂)
  | .rightMul q₁ b, q₂ => .rightMul (q₁.comp q₂) b
  | .op q₁, q₂ => .op (q₁.comp q₂)

lemma comp_def (q₁ q₂ : OperatedContext X) :
    q₁.comp q₂ = match q₁ with
      | .hole => q₂
      | .leftMul a q' => .leftMul a (q'.comp q₂)
      | .rightMul q' b => .rightMul (q'.comp q₂) b
      | .op q' => .op (q'.comp q₂) := by
  cases q₁ <;> rfl

@[simp, grind =]
lemma hole_comp (q : OperatedContext X) : (.hole : OperatedContext X).comp q = q := by rfl

@[simp, grind =]
lemma leftMul_comp (a : OperatedWord X) (q₁ q₂ : OperatedContext X) :
    (OperatedContext.leftMul a q₁).comp q₂ = .leftMul a (q₁.comp q₂) := by rfl

@[simp, grind =]
lemma rightMul_comp (q₁ : OperatedContext X) (b : OperatedWord X) (q₂ : OperatedContext X) :
    (OperatedContext.rightMul q₁ b).comp q₂ = .rightMul (q₁.comp q₂) b := by rfl

@[simp, grind =]
lemma op_comp (q₁ q₂ : OperatedContext X) :
    (OperatedContext.op q₁).comp q₂ = .op (q₁.comp q₂) := by rfl

@[simp, grind =]
lemma comp_hole (q : OperatedContext X) : q.comp .hole = q := by
  induction q with
  | hole => rfl
  | leftMul _ _ ih | rightMul _ _ ih | op _ ih => simp [ih]

lemma comp_assoc (q₁ q₂ q₃ : OperatedContext X) :
    (q₁.comp q₂).comp q₃ = q₁.comp (q₂.comp q₃) := by
  induction q₁ with
  | hole => rfl
  | leftMul _ _ ih | rightMul _ _ ih | op _ ih => simp [ih]

@[simp, grind =]
lemma comp_eq_hole_iff {q₁ q₂ : OperatedContext X} :
    q₁.comp q₂ = .hole ↔ q₁ = .hole ∧ q₂ = .hole := by
  cases q₁ <;> simp [comp]

/-- Composition of operated contexts corresponds to composition of word substitutions. -/
@[simp, grind =]
lemma comp_substWord (q₁ q₂ : OperatedContext X) (u : OperatedWord X) :
    (q₁.comp q₂).substWord u = q₁.substWord (q₂.substWord u) := by
  induction q₁ with
  | hole => rfl
  | leftMul _ _ ih | rightMul _ _ ih | op _ ih => simp [ih]

/-- Monoid structure on `OperatedContext X` with unit `.hole` and multiplication `comp`. -/
instance instMonoid : Monoid (OperatedContext X) where
  one := .hole
  mul := comp
  one_mul := hole_comp
  mul_one := comp_hole
  mul_assoc := comp_assoc

lemma one_def : (1 : OperatedContext X) = .hole := by rfl

lemma mul_def (q₁ q₂ : OperatedContext X) : q₁ * q₂ = q₁.comp q₂ := by rfl

@[simp]
lemma mul_substWord (q₁ q₂ : OperatedContext X) (u : OperatedWord X) :
    (q₁ * q₂).substWord u = q₁.substWord (q₂.substWord u) :=
  comp_substWord q₁ q₂ u

/-- Total number of occurrences of the formal operator `op` in an operated context. -/
def rDegree : OperatedContext X → ℕ
  | .hole => 0
  | .leftMul a q => a.rDegree + q.rDegree
  | .rightMul q b => q.rDegree + b.rDegree
  | .op q => q.rDegree + 1

lemma rDegree_def (q : OperatedContext X) :
    q.rDegree = match q with
      | .hole => 0
      | .leftMul a q' => a.rDegree + q'.rDegree
      | .rightMul q' b => q'.rDegree + b.rDegree
      | .op q' => q'.rDegree + 1 := by
  cases q <;> rfl

@[simp, grind =] lemma rDegree_hole : (.hole : OperatedContext X).rDegree = 0 := by rfl

@[simp, grind =]
lemma rDegree_leftMul (a : OperatedWord X) (q : OperatedContext X) :
    (OperatedContext.leftMul a q).rDegree = a.rDegree + q.rDegree := by rfl

@[simp, grind =]
lemma rDegree_rightMul (q : OperatedContext X) (b : OperatedWord X) :
    (OperatedContext.rightMul q b).rDegree = q.rDegree + b.rDegree := by rfl

@[simp, grind =]
lemma rDegree_op (q : OperatedContext X) : (OperatedContext.op q).rDegree = q.rDegree + 1 := by rfl

/-- Substituting `u` into `q` adds the operator degrees of `q` and `u`. -/
@[simp, grind =]
lemma rDegree_substWord (q : OperatedContext X) (u : OperatedWord X) :
    (q.substWord u).rDegree = q.rDegree + u.rDegree := by
  induction q with
  | hole => simp
  | leftMul _ _ ih => simp [ih, add_assoc]
  | rightMul _ _ ih => simp [ih, add_right_comm]
  | op _ ih => simp [ih, add_right_comm]

/-- Operator degree is additive under context composition. -/
@[simp, grind =]
lemma rDegree_comp (q₁ q₂ : OperatedContext X) :
    (q₁.comp q₂).rDegree = q₁.rDegree + q₂.rDegree := by
  induction q₁ with
  | hole => simp
  | leftMul _ _ ih => simp [ih, add_assoc]
  | rightMul _ _ ih => simp [ih, add_right_comm]
  | op _ ih => simp [ih, add_right_comm]

end WordSubst

section AlgebraSubst

variable {R : Type u} {X : Type v} [Semiring R]

/-- Linear extension of word substitution `q.substWord` to an `R`-linear endomorphism of
`FreeOperatedAlgebra R X`. -/
noncomputable def subst (q : OperatedContext X) :
    FreeOperatedAlgebra R X →ₗ[R] FreeOperatedAlgebra R X :=
  MonoidAlgebra.mapDomainLinearMap R R q.substWord

lemma subst_def (q : OperatedContext X) :
    q.subst (R := R) = MonoidAlgebra.mapDomainLinearMap R R q.substWord := by rfl

@[simp, grind =]
lemma subst_monomial (q : OperatedContext X) (u : OperatedWord X) (r : R) :
    q.subst (FreeOperatedAlgebra.monomial u r) =
      FreeOperatedAlgebra.monomial (q.substWord u) r := by
  rw [subst_def, FreeOperatedAlgebra.monomial_def, FreeOperatedAlgebra.monomial_def]
  exact MonoidAlgebra.mapDomainLinearMap_single q.substWord r u

@[simp, grind =]
lemma subst_hole (f : FreeOperatedAlgebra R X) :
    (.hole : OperatedContext X).subst f = f := by
  refine MonoidAlgebra.induction_linear f (by simp) (fun a b iha ihb ↦ by simp [iha, ihb]) ?_
  intro u r
  rw [← FreeOperatedAlgebra.monomial_def, subst_monomial, substWord_hole]

@[simp, grind =]
lemma subst_leftMul (a : OperatedWord X) (q : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (OperatedContext.leftMul a q).subst f = FreeOperatedAlgebra.monomial a 1 * q.subst f := by
  refine MonoidAlgebra.induction_linear f (by simp)
    (fun x y ihx ihy ↦ by simp [mul_add, ihx, ihy]) ?_
  intro u r
  rw [← FreeOperatedAlgebra.monomial_def, subst_monomial, subst_monomial, substWord_leftMul,
    FreeOperatedAlgebra.monomial_mul_monomial, one_mul]

@[simp, grind =]
lemma subst_rightMul (q : OperatedContext X) (b : OperatedWord X) (f : FreeOperatedAlgebra R X) :
    (OperatedContext.rightMul q b).subst f = q.subst f * FreeOperatedAlgebra.monomial b 1 := by
  refine MonoidAlgebra.induction_linear f (by simp)
    (fun x y ihx ihy ↦ by simp [add_mul, ihx, ihy]) ?_
  intro u r
  rw [← FreeOperatedAlgebra.monomial_def, subst_monomial, subst_monomial, substWord_rightMul,
    FreeOperatedAlgebra.monomial_mul_monomial, mul_one]

@[simp, grind =]
lemma subst_op (q : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (OperatedContext.op q).subst f = FreeOperatedAlgebra.op (q.subst f) := by
  refine MonoidAlgebra.induction_linear f (by simp) (fun x y ihx ihy ↦ by simp [ihx, ihy]) ?_
  intro u r
  rw [← FreeOperatedAlgebra.monomial_def, subst_monomial, subst_monomial, substWord_op,
    FreeOperatedAlgebra.op_monomial]

@[simp, grind =]
lemma subst_comp (q₁ q₂ : OperatedContext X) (f : FreeOperatedAlgebra R X) :
    (q₁.comp q₂).subst f = q₁.subst (q₂.subst f) := by
  refine MonoidAlgebra.induction_linear f (by simp) (fun x y ihx ihy ↦ by simp [ihx, ihy]) ?_
  intro u r
  rw [← FreeOperatedAlgebra.monomial_def, subst_monomial, subst_monomial, subst_monomial,
    comp_substWord]

/-- Linear context substitution `q.subst` on `FreeOperatedAlgebra R X` is injective. -/
lemma subst_injective (q : OperatedContext X) : Function.Injective (q.subst (R := R)) := by
  intro f g h
  have h' : MonoidAlgebra.mapDomain q.substWord f = MonoidAlgebra.mapDomain q.substWord g := by
    ext u; exact DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h) u
  exact MonoidAlgebra.mapDomain_injective q.substWord_injective h'

@[simp]
lemma subst_eq_zero (q : OperatedContext X) {f : FreeOperatedAlgebra R X} :
    q.subst f = 0 ↔ f = 0 :=
  ⟨fun h ↦ q.subst_injective (by simp [h]), fun h ↦ by simp [h]⟩

/-- The coefficient of `q.substWord u` in `q.subst f` equals `f.coeff u`. -/
@[simp, grind =]
lemma coeff_subst_substWord (q : OperatedContext X) (f : FreeOperatedAlgebra R X)
    (u : OperatedWord X) : (q.subst f).coeff (q.substWord u) = f.coeff u := by
  rw [subst_def, MonoidAlgebra.coeff_mapDomainLinearMap]
  exact Finsupp.mapDomain_apply_of_injective q.substWord_injective f.coeff u

end AlgebraSubst

end OperatedContext

/-! ### 2. Span characterization of generated operated ideals -/

namespace OperatedIdeal

section SpanCharacterization

variable {R : Type u} {X : Type v} [CommSemiring R]

private lemma subst_mem_span (S : Set (FreeOperatedAlgebra R X))
    (q : OperatedContext X) {s : FreeOperatedAlgebra R X} (hs : s ∈ S) :
    q.subst s ∈ span R FreeOperatedAlgebra.op S := by
  induction q with
  | hole =>
    rw [OperatedContext.subst_hole]
    exact subset_span hs
  | leftMul a q ih =>
    rw [OperatedContext.subst_leftMul]
    exact (span R FreeOperatedAlgebra.op S).mul_mem_left ih
  | rightMul q b ih =>
    rw [OperatedContext.subst_rightMul]
    exact (span R FreeOperatedAlgebra.op S).mul_mem_right ih
  | op q ih =>
    rw [OperatedContext.subst_op]
    exact (span R FreeOperatedAlgebra.op S).op_mem ih

private lemma isOperatedIdeal_contextSpan (S : Set (FreeOperatedAlgebra R X)) :
    IsOperatedIdeal FreeOperatedAlgebra.op
      (Submodule.span R { g : FreeOperatedAlgebra R X |
        ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X), s ∈ S ∧ q.subst s = g }) := by
  let M : Submodule R (FreeOperatedAlgebra R X) :=
    Submodule.span R { g : FreeOperatedAlgebra R X |
      ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X), s ∈ S ∧ q.subst s = g }
  change IsOperatedIdeal FreeOperatedAlgebra.op M
  rw [isOperatedIdeal_iff]
  refine ⟨fun x hx a ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨q, s, hs, rfl⟩
      refine MonoidAlgebra.induction_linear a (by simp)
        (fun b₁ b₂ ih₁ ih₂ ↦ by rw [mul_add]; exact M.add_mem ih₁ ih₂) ?_
      intro u r
      have hterm : q.subst s * MonoidAlgebra.single u r =
          r • ((OperatedContext.rightMul q u).subst s) := by
        have hsingle : MonoidAlgebra.single u r = r • FreeOperatedAlgebra.monomial u 1 := by
          simp [FreeOperatedAlgebra.monomial_def]
        rw [hsingle, mul_smul_comm, OperatedContext.subst_rightMul]
      rw [hterm]
      exact M.smul_mem r (Submodule.subset_span ⟨.rightMul q u, s, hs, rfl⟩)
    | zero => rw [zero_mul]; exact M.zero_mem
    | add x y _ _ ihx ihy => rw [add_mul]; exact M.add_mem ihx ihy
    | smul r x _ ihx => rw [smul_mul_assoc]; exact M.smul_mem r ihx
  · induction hx using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨q, s, hs, rfl⟩
      refine MonoidAlgebra.induction_linear a (by simp)
        (fun b₁ b₂ ih₁ ih₂ ↦ by rw [add_mul]; exact M.add_mem ih₁ ih₂) ?_
      intro u r
      have hterm : MonoidAlgebra.single u r * q.subst s =
          r • ((OperatedContext.leftMul u q).subst s) := by
        have hsingle : MonoidAlgebra.single u r = r • FreeOperatedAlgebra.monomial u 1 := by
          simp [FreeOperatedAlgebra.monomial_def]
        rw [hsingle, smul_mul_assoc, OperatedContext.subst_leftMul]
      rw [hterm]
      exact M.smul_mem r (Submodule.subset_span ⟨.leftMul u q, s, hs, rfl⟩)
    | zero => rw [mul_zero]; exact M.zero_mem
    | add x y _ _ ihx ihy => rw [mul_add]; exact M.add_mem ihx ihy
    | smul r x _ ihx => rw [mul_smul_comm]; exact M.smul_mem r ihx
  · induction hx using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨q, s, hs, rfl⟩
      rw [← OperatedContext.subst_op]
      exact Submodule.subset_span ⟨.op q, s, hs, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact M.add_mem ihx ihy
    | smul r x _ ihx => rw [map_smul]; exact M.smul_mem r ihx

/-- The operated ideal generated by a subset `S ⊆ FreeOperatedAlgebra R X` has underlying
`R`-submodule equal to the `R`-linear span of all operated context substitutions `q.subst s` with
`q : OperatedContext X` and `s ∈ S`. -/
theorem span_eq_submodule_span (S : Set (FreeOperatedAlgebra R X)) :
    (span R FreeOperatedAlgebra.op S).toSubmodule =
      Submodule.span R { g : FreeOperatedAlgebra R X |
        ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X), s ∈ S ∧ q.subst s = g } := by
  apply le_antisymm
  · have hle : span R FreeOperatedAlgebra.op S ≤
        ofIsOperatedIdeal (isOperatedIdeal_contextSpan S) := by
      rw [span_le]
      intro s hs
      exact (mem_ofIsOperatedIdeal _).mpr <|
        Submodule.subset_span ⟨.hole, s, hs, OperatedContext.subst_hole s⟩
    intro x hx
    exact (mem_ofIsOperatedIdeal _).mp (hle hx)
  · rw [Submodule.span_le]
    rintro _ ⟨q, s, hs, rfl⟩
    exact subst_mem_span S q hs

/-- Membership characterization for the operated ideal generated by `S` in
`FreeOperatedAlgebra R X`: `f ∈ OperatedIdeal.span R FreeOperatedAlgebra.op S` if and only if
`f` lies in the `R`-submodule spanned by `{ q.subst s | q : OperatedContext X, s ∈ S }`. -/
theorem mem_span_iff {S : Set (FreeOperatedAlgebra R X)} {f : FreeOperatedAlgebra R X} :
    f ∈ span R FreeOperatedAlgebra.op S ↔
      f ∈ Submodule.span R { g : FreeOperatedAlgebra R X |
        ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X), s ∈ S ∧ q.subst s = g } := by
  rw [← mem_toSubmodule, span_eq_submodule_span]

end SpanCharacterization

end OperatedIdeal

/-! ### 3. Monomial operated orders and context inequalities -/

/-- A strict relation `lt` on `OperatedWord X` is a *monomial operated order* if it is a
well-order strictly compatible with left multiplication, right multiplication, and the unary
operator `op`. -/
class IsMonomialOperatedOrder {X : Type u} (lt : OperatedWord X → OperatedWord X → Prop) : Prop
    extends IsWellOrder (OperatedWord X) lt where
  /-- Strict compatibility with left word multiplication. -/
  mul_left_strictMono : ∀ (a : OperatedWord X) {u v : OperatedWord X}, lt u v → lt (a * u) (a * v)
  /-- Strict compatibility with right word multiplication. -/
  mul_right_strictMono : ∀ {u v : OperatedWord X} (b : OperatedWord X), lt u v → lt (u * b) (v * b)
  /-- Strict compatibility with the formal unary operator `op`. -/
  op_strictMono : ∀ {u v : OperatedWord X}, lt u v → lt (.op u) (.op v)

namespace IsMonomialOperatedOrder

section Properties

variable {X : Type u} {lt : OperatedWord X → OperatedWord X → Prop} [IsMonomialOperatedOrder lt]

private lemma lt_apply_of_strictMono {f : OperatedWord X → OperatedWord X}
    (hmono : ∀ {u v}, lt u v → lt (f u) (f v)) (hne : ∀ u, f u ≠ u) (u : OperatedWord X) :
    lt u (f u) := by
  rcases trichotomous_of lt u (f u) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm (hne u)
  · exfalso
    have hdesc : ∀ n : ℕ, lt ((f^[n + 1]) u) ((f^[n]) u) := by
      intro n
      induction n with
      | zero => exact hgt
      | succ n ih =>
        rw [Function.iterate_succ_apply' f (n + 1) u]
        conv_rhs => rw [Function.iterate_succ_apply' f n u]
        exact hmono ih
    exact (wellFounded_iff_isEmpty_descending_chain.mp IsWellOrder.wf).false
      ⟨fun n ↦ (f^[n]) u, hdesc⟩

/-- Every operated word is strictly smaller than any left multiple `a * u` under a monomial
operated order. -/
lemma lt_mul_left_self (a u : OperatedWord X) : lt u (a * u) :=
  lt_apply_of_strictMono (mul_left_strictMono a) (OperatedWord.mul_ne_self_right a) u

/-- Every operated word is strictly smaller than any right multiple `u * b` under a monomial
operated order. -/
lemma lt_mul_right_self (u b : OperatedWord X) : lt u (u * b) :=
  lt_apply_of_strictMono (fun h ↦ mul_right_strictMono b h)
    (fun w ↦ OperatedWord.mul_ne_self_left w b) u

/-- Every operated word `u` is strictly smaller than `.op u` under a monomial operated order. -/
lemma lt_op_self (u : OperatedWord X) : lt u (.op u) :=
  lt_apply_of_strictMono op_strictMono OperatedWord.op_ne_self u

/-- Substitution into any operated context `q` is strictly monotone with respect to a monomial
operated order. -/
theorem lt_substWord {q : OperatedContext X} {u v : OperatedWord X} (h : lt u v) :
    lt (q.substWord u) (q.substWord v) := by
  induction q with
  | hole => exact h
  | leftMul a q ih => exact mul_left_strictMono a ih
  | rightMul q b ih => exact mul_right_strictMono b ih
  | op q ih => exact op_strictMono ih

/-- Every non-trivial operated context `q ≠ .hole` strictly increases any operated word `u` under
a monomial operated order. -/
theorem lt_substWord_self {q : OperatedContext X} (hq : q ≠ .hole) (u : OperatedWord X) :
    lt u (q.substWord u) := by
  induction q with
  | hole => exact absurd rfl hq
  | leftMul a q ih =>
    by_cases hq' : q = .hole
    · subst hq'; exact lt_mul_left_self a u
    · exact trans_of lt (ih hq') (lt_mul_left_self a (q.substWord u))
  | rightMul q b ih =>
    by_cases hq' : q = .hole
    · subst hq'; exact lt_mul_right_self u b
    · exact trans_of lt (ih hq') (lt_mul_right_self (q.substWord u) b)
  | op q ih =>
    by_cases hq' : q = .hole
    · subst hq'; exact lt_op_self u
    · exact trans_of lt (ih hq') (lt_op_self (q.substWord u))

/-- Weak context expansiveness: for every context `q` and word `u`, either `u = q.substWord u`
(when `q = .hole`) or `lt u (q.substWord u)`. -/
lemma le_substWord_self (q : OperatedContext X) (u : OperatedWord X) :
    u = q.substWord u ∨ lt u (q.substWord u) := by
  by_cases hq : q = .hole
  · subst hq; exact .inl rfl
  · exact .inr (lt_substWord_self hq u)

/-- Strict inequality `lt u v` implies `lt u (q.substWord v)` for any non-trivial context
`q ≠ .hole`. -/
lemma lt_substWord_of_ne_hole {q : OperatedContext X} (hq : q ≠ .hole)
    {u v : OperatedWord X} (h : lt u v) : lt u (q.substWord v) :=
  trans_of lt h (lt_substWord_self hq v)

end Properties

end IsMonomialOperatedOrder

/-! ### 4. The Guo–Sit–Zhang monomial well-order -/

section GuoSitZhang

private lemma rDegree_le_of_mem_toLetters {X : Type u} {u : OperatedWord X}
    {a : OperatedLetter X} (ha : a ∈ u.toLetters) : a.rDegree ≤ u.rDegree := by
  induction u with
  | gen _ =>
    simp only [OperatedWord.toLetters_gen, List.mem_singleton] at ha
    subst ha; simp
  | op _ =>
    simp only [OperatedWord.toLetters_op, List.mem_singleton] at ha
    subst ha; simp
  | consGen _ _ ih =>
    simp only [OperatedWord.toLetters_consGen, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact (ih ha).trans (by simp)
  | consOp _ _ _ ih₂ =>
    simp only [OperatedWord.toLetters_consOp, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact (ih₂ ha).trans (by simp)

private lemma listLex_iff_of_forall_mem {α : Type*} {r₁ r₂ : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, ∀ b ∈ l₂, r₁ a b ↔ r₂ a b) →
      (List.Lex r₁ l₁ l₂ ↔ List.Lex r₂ l₁ l₂)
  | [], [], _ => ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
  | [], _ :: _, _ => ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | _ :: _, [], _ => ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
  | a :: l₁, b :: l₂, h => by
    have hab := h a List.mem_cons_self b List.mem_cons_self
    have htl := listLex_iff_of_forall_mem (l₁ := l₁) (l₂ := l₂) fun x hx y hy ↦
      h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem b hy)
    refine ⟨?_, ?_⟩
    · rintro (_ | hrel | hcons)
      · exact .rel (hab.mp hrel)
      · exact .cons (htl.mp hcons)
    · rintro (_ | hrel | hcons)
      · exact .rel (hab.mpr hrel)
      · exact .cons (htl.mpr hcons)

/-- Auxiliary `n`-bounded letter comparison used to define the Guo–Sit–Zhang order by structural
recursion on operator degree. -/
def OperatedLetter.gszLtAux {X : Type u} (r : X → X → Prop) :
    ℕ → OperatedLetter X → OperatedLetter X → Prop
  | 0, .gen x, .gen y => r x y
  | 0, .gen _, .op _ => True
  | 0, .op _, _ => False
  | _ + 1, .gen x, .gen y => r x y
  | _ + 1, .gen _, .op _ => True
  | _ + 1, .op _, .gen _ => False
  | n + 1, .op u', .op v' =>
    u'.rDegree < v'.rDegree ∨
      (u'.rDegree = v'.rDegree ∧
        (u'.wordLength < v'.wordLength ∨
          (u'.wordLength = v'.wordLength ∧
            List.Lex (OperatedLetter.gszLtAux r n) u'.toLetters v'.toLetters)))

/-- Auxiliary `n`-bounded word comparison used to define the Guo–Sit–Zhang order by structural
recursion on operator degree. -/
def OperatedWord.gszLtAux {X : Type u} (r : X → X → Prop) (n : ℕ)
    (u v : OperatedWord X) : Prop :=
  u.rDegree < v.rDegree ∨
    (u.rDegree = v.rDegree ∧
      (u.wordLength < v.wordLength ∨
        (u.wordLength = v.wordLength ∧
          List.Lex (OperatedLetter.gszLtAux r n) u.toLetters v.toLetters)))

private lemma letterGszLtAux_iff_of_rDegree_le {X : Type u} (r : X → X → Prop) :
    ∀ {n m : ℕ} {a b : OperatedLetter X},
      a.rDegree ≤ n → a.rDegree ≤ m →
        (OperatedLetter.gszLtAux r n a b ↔ OperatedLetter.gszLtAux r m a b)
  | 0, 0, _, _, _, _ => Iff.rfl
  | 0, _ + 1, .gen _, .gen _, _, _ => Iff.rfl
  | 0, _ + 1, .gen _, .op _, _, _ => Iff.rfl
  | 0, _ + 1, .op _, _, ha0, _ => by simp at ha0
  | _ + 1, 0, .gen _, .gen _, _, _ => Iff.rfl
  | _ + 1, 0, .gen _, .op _, _, _ => Iff.rfl
  | _ + 1, 0, .op _, _, _, ha0 => by simp at ha0
  | _ + 1, _ + 1, .gen _, .gen _, _, _ => Iff.rfl
  | _ + 1, _ + 1, .gen _, .op _, _, _ => Iff.rfl
  | _ + 1, _ + 1, .op _, .gen _, _, _ => Iff.rfl
  | n + 1, m + 1, .op u', .op v', han, ham => by
    simp only [OperatedLetter.rDegree_op, Nat.add_le_add_iff_right] at han ham
    simp only [OperatedLetter.gszLtAux]
    refine or_congr_right (and_congr_right fun _ ↦ or_congr_right (and_congr_right fun _ ↦ ?_))
    exact listLex_iff_of_forall_mem fun a ha b _ ↦
      letterGszLtAux_iff_of_rDegree_le r
        ((rDegree_le_of_mem_toLetters ha).trans han)
        ((rDegree_le_of_mem_toLetters ha).trans ham)

/-- Guo–Sit–Zhang strict letter comparison on `OperatedLetter X` induced by a strict relation `r`
on `X`: generators compare via `r`, every generator precedes every `op`-letter, and `op`-letters
compare via `OperatedWord.gszLt r` on their arguments. -/
def OperatedLetter.gszLt {X : Type u} (r : X → X → Prop)
    (a b : OperatedLetter X) : Prop :=
  OperatedLetter.gszLtAux r a.rDegree a b

/-- Guo–Sit–Zhang strict monomial well-order on `OperatedWord X` induced by a strict well-order
`r` on `X`, comparing operated words first by operator degree `rDegree`, then by top-level word
length `wordLength`, and finally lexicographically on `toLetters` via `OperatedLetter.gszLt r`. -/
def OperatedWord.gszLt {X : Type u} (r : X → X → Prop)
    (u v : OperatedWord X) : Prop :=
  OperatedWord.gszLtAux r u.rDegree u v

namespace OperatedLetter

section GszSimp

variable {X : Type u} (r : X → X → Prop)

@[simp, grind =]
lemma gszLt_gen_gen (x y : X) : gszLt r (.gen x) (.gen y) ↔ r x y := by
  simp [gszLt, gszLtAux]

@[simp]
lemma gszLt_gen_op (x : X) (u : OperatedWord X) : gszLt r (.gen x) (.op u) := by
  simp [gszLt, gszLtAux]

@[simp]
lemma gszLt_op_gen (u : OperatedWord X) (y : X) : ¬ gszLt r (.op u) (.gen y) := by
  simp [gszLt, gszLtAux]

@[simp, grind =]
lemma gszLt_op_op (u v : OperatedWord X) :
    gszLt r (.op u) (.op v) ↔ OperatedWord.gszLt r u v := by
  simp [gszLt, gszLtAux, OperatedWord.gszLt, OperatedWord.gszLtAux]

end GszSimp

end OperatedLetter

namespace OperatedWord

section GszOrder

variable {X : Type u}

/-- Unfolding characterization of the Guo–Sit–Zhang strict order `OperatedWord.gszLt r`. -/
lemma gszLt_iff (r : X → X → Prop) (u v : OperatedWord X) :
    gszLt r u v ↔
      u.rDegree < v.rDegree ∨
        (u.rDegree = v.rDegree ∧
          (u.wordLength < v.wordLength ∨
            (u.wordLength = v.wordLength ∧
              List.Lex (OperatedLetter.gszLt r) u.toLetters v.toLetters))) := by
  unfold gszLt gszLtAux
  refine or_congr_right (and_congr_right fun _ ↦ or_congr_right (and_congr_right fun _ ↦ ?_))
  exact listLex_iff_of_forall_mem fun a ha b _ ↦
    letterGszLtAux_iff_of_rDegree_le r (rDegree_le_of_mem_toLetters ha) le_rfl

private lemma listLex_eq_of_trichotomous {α : Type*} {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (∀ a ∈ l₁, ∀ b ∈ l₂, ¬ r a b → ¬ r b a → a = b) →
      ¬ List.Lex r l₁ l₂ → ¬ List.Lex r l₂ l₁ → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | a :: l₁, b :: l₂, hlen, htri, h₁₂, h₂₁ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hab : a = b := htri a List.mem_cons_self b List.mem_cons_self
      (fun h ↦ h₁₂ (.rel h)) (fun h ↦ h₂₁ (.rel h))
    subst hab
    congr 1
    exact listLex_eq_of_trichotomous hlen
      (fun x hx y hy ↦ htri x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      (fun h ↦ h₁₂ (.cons h)) (fun h ↦ h₂₁ (.cons h))

private lemma gszLt_eq_of_rDegree_le {r : X → X → Prop} [Std.Trichotomous r] :
    ∀ (n : ℕ) {u v : OperatedWord X},
      u.rDegree ≤ n → v.rDegree ≤ n → ¬ gszLt r u v → ¬ gszLt r v u → u = v := by
  intro n
  induction n with
  | zero =>
    intro u v hu hv huv hvu
    have hur : u.rDegree = 0 := Nat.eq_zero_of_le_zero hu
    have hvr : v.rDegree = 0 := Nat.eq_zero_of_le_zero hv
    have hul : u.wordLength = v.wordLength := by
      rcases Nat.lt_trichotomy u.wordLength v.wordLength with hlt | heq | hgt
      · exact absurd ((gszLt_iff r u v).mpr (.inr ⟨hur.trans hvr.symm, .inl hlt⟩)) huv
      · exact heq
      · exact absurd ((gszLt_iff r v u).mpr (.inr ⟨hvr.trans hur.symm, .inl hgt⟩)) hvu
    have hlex₁ : ¬ List.Lex (OperatedLetter.gszLt r) u.toLetters v.toLetters :=
      fun h ↦ huv ((gszLt_iff r u v).mpr (.inr ⟨hur.trans hvr.symm, .inr ⟨hul, h⟩⟩))
    have hlex₂ : ¬ List.Lex (OperatedLetter.gszLt r) v.toLetters u.toLetters :=
      fun h ↦ hvu ((gszLt_iff r v u).mpr (.inr ⟨hvr.trans hur.symm, .inr ⟨hul.symm, h⟩⟩))
    have hlen : u.toLetters.length = v.toLetters.length := by simp [hul]
    have htri : ∀ a ∈ u.toLetters, ∀ b ∈ v.toLetters,
        ¬ OperatedLetter.gszLt r a b → ¬ OperatedLetter.gszLt r b a → a = b := by
      intro a ha b hb hab hba
      have har := rDegree_le_of_mem_toLetters ha
      cases a with
      | gen x =>
        cases b with
        | gen y =>
          rw [OperatedLetter.gszLt_gen_gen] at hab hba
          rcases trichotomous_of r x y with hxy | rfl | hyx
          · exact absurd hxy hab
          · rfl
          · exact absurd hyx hba
        | op v' => exact absurd (OperatedLetter.gszLt_gen_op r x v') hab
      | op _ =>
        simp only [OperatedLetter.rDegree_op] at har; omega
    exact toLetters_injective (listLex_eq_of_trichotomous hlen htri hlex₁ hlex₂)
  | succ n ih =>
    intro u v _ hv huv hvu
    have hrdeg : u.rDegree = v.rDegree := by
      rcases Nat.lt_trichotomy u.rDegree v.rDegree with hlt | heq | hgt
      · exact absurd ((gszLt_iff r u v).mpr (.inl hlt)) huv
      · exact heq
      · exact absurd ((gszLt_iff r v u).mpr (.inl hgt)) hvu
    have hul : u.wordLength = v.wordLength := by
      rcases Nat.lt_trichotomy u.wordLength v.wordLength with hlt | heq | hgt
      · exact absurd ((gszLt_iff r u v).mpr (.inr ⟨hrdeg, .inl hlt⟩)) huv
      · exact heq
      · exact absurd ((gszLt_iff r v u).mpr (.inr ⟨hrdeg.symm, .inl hgt⟩)) hvu
    have hlex₁ : ¬ List.Lex (OperatedLetter.gszLt r) u.toLetters v.toLetters :=
      fun h ↦ huv ((gszLt_iff r u v).mpr (.inr ⟨hrdeg, .inr ⟨hul, h⟩⟩))
    have hlex₂ : ¬ List.Lex (OperatedLetter.gszLt r) v.toLetters u.toLetters :=
      fun h ↦ hvu ((gszLt_iff r v u).mpr (.inr ⟨hrdeg.symm, .inr ⟨hul.symm, h⟩⟩))
    have hlen : u.toLetters.length = v.toLetters.length := by simp [hul]
    have htri : ∀ a ∈ u.toLetters, ∀ b ∈ v.toLetters,
        ¬ OperatedLetter.gszLt r a b → ¬ OperatedLetter.gszLt r b a → a = b := by
      intro a ha b hb hab hba
      have har := rDegree_le_of_mem_toLetters ha
      have hbr := rDegree_le_of_mem_toLetters hb
      cases a with
      | gen x =>
        cases b with
        | gen y =>
          rw [OperatedLetter.gszLt_gen_gen] at hab hba
          rcases trichotomous_of r x y with hxy | rfl | hyx
          · exact absurd hxy hab
          · rfl
          · exact absurd hyx hba
        | op v' => exact absurd (OperatedLetter.gszLt_gen_op r x v') hab
      | op u' =>
        cases b with
        | gen y => exact absurd (OperatedLetter.gszLt_gen_op r y u') hba
        | op v' =>
          simp only [OperatedLetter.rDegree_op] at har hbr
          rw [OperatedLetter.gszLt_op_op] at hab hba
          exact congrArg OperatedLetter.op (ih (by omega) (by omega) hab hba)
    exact toLetters_injective (listLex_eq_of_trichotomous hlen htri hlex₁ hlex₂)

/-- Trichotomy of `OperatedWord.gszLt r` whenever `r` is trichotomous on `X`. -/
theorem trichotomous_gszLt (r : X → X → Prop) [Std.Trichotomous r] :
    Std.Trichotomous (gszLt r) where
  trichotomous u v huv hvu :=
    gszLt_eq_of_rDegree_le (max u.rDegree v.rDegree)
      (le_max_left _ _) (le_max_right _ _) huv hvu

private lemma wellFounded_fixedLength_listLex {α : Type*} {r : α → α → Prop} (hr : WellFounded r) :
    ∀ (n : ℕ) (l : List α), l.length = n →
      Acc (fun l₁ l₂ : List α ↦ l₁.length = n ∧ l₂.length = n ∧ List.Lex r l₁ l₂) l
  | 0, [], _ =>
    Acc.intro [] fun _ h ↦ by cases h.2.2
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, a :: t, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    refine hr.induction (C := fun a ↦ ∀ t : List α, t.length = n →
      Acc (fun l₁ l₂ : List α ↦ l₁.length = n + 1 ∧ l₂.length = n + 1 ∧ List.Lex r l₁ l₂)
        (a :: t)) a (fun a iha t ht ↦ ?_) t hlen
    induction (wellFounded_fixedLength_listLex hr n t ht) with
    | intro t _ iht =>
      refine Acc.intro (a :: t) fun l₁ hl₁ ↦ ?_
      rcases hl₁ with ⟨hl₁_len, _, hlex⟩
      cases l₁ with
      | nil => simp at hl₁_len
      | cons b t₁ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁_len
        cases hlex with
        | rel hba => exact iha b hba t₁ hl₁_len
        | cons hlex' => exact iht t₁ ⟨hl₁_len, ht, hlex'⟩ hl₁_len

private lemma acc_gen_letterGszLt {r : X → X → Prop} (hr : WellFounded r) (n : ℕ)
    (x : X) (hx : (OperatedLetter.gen x).rDegree ≤ n) :
    Acc (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
      OperatedLetter.gszLt r a.1 b.1) ⟨.gen x, hx⟩ := by
  refine hr.induction (C := fun x ↦ ∀ hx : (OperatedLetter.gen x).rDegree ≤ n,
    Acc (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
      OperatedLetter.gszLt r a.1 b.1) ⟨.gen x, hx⟩) x (fun x ihx hx ↦ ?_) hx
  refine Acc.intro (⟨.gen x, hx⟩ : { a : OperatedLetter X // a.rDegree ≤ n }) fun b hba ↦ ?_
  rcases b with ⟨b, hb⟩
  cases b with
  | gen y =>
    rw [OperatedLetter.gszLt_gen_gen] at hba
    exact ihx y hba hb
  | op u' =>
    exact absurd hba (OperatedLetter.gszLt_op_gen r u' x)

private lemma wellFounded_letterGszLt_rDegree_le {r : X → X → Prop} (hr : WellFounded r)
    (n : ℕ) (ih : ∀ w : OperatedWord X, w.rDegree < n → Acc (gszLt r) w) :
    WellFounded (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
      OperatedLetter.gszLt r a.1 b.1) := by
  refine ⟨fun a ↦ ?_⟩
  rcases a with ⟨a, ha⟩
  cases a with
  | gen x => exact acc_gen_letterGszLt hr n x ha
  | op u' =>
    have hu' : u'.rDegree < n := by simp only [OperatedLetter.rDegree_op] at ha; omega
    revert ha
    induction (ih u' hu') with
    | intro u' _ ihu' =>
      intro ha
      refine Acc.intro (⟨.op u', ha⟩ : { a : OperatedLetter X // a.rDegree ≤ n }) fun b hba ↦ ?_
      rcases b with ⟨b, hb⟩
      cases b with
      | gen y => exact acc_gen_letterGszLt hr n y hb
      | op v' =>
        rw [OperatedLetter.gszLt_op_op] at hba
        have hv' : v'.rDegree < n := by simp only [OperatedLetter.rDegree_op] at hb; omega
        exact ihu' v' hba hv' hb

private lemma acc_gszLt_of_rDegree_le {r : X → X → Prop} (hr : WellFounded r) :
    ∀ (n : ℕ) (u : OperatedWord X), u.rDegree ≤ n → Acc (gszLt r) u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    have hletter : WellFounded (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
        OperatedLetter.gszLt r a.1 b.1) :=
      wellFounded_letterGszLt_rDegree_le hr n fun w hw ↦ ihn w.rDegree hw w le_rfl
    intro u hun
    have hdeg_eq : ∀ (d : ℕ), d ≤ n → ∀ u : OperatedWord X, u.rDegree = d → Acc (gszLt r) u := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ihd =>
        intro hdn u hud
        have hlen_eq : ∀ (k : ℕ) (u : OperatedWord X),
            u.rDegree = d → u.wordLength = k → Acc (gszLt r) u := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro u hud huk
            let toSubList (w : OperatedWord X) (hw : w.rDegree ≤ n) :
                List { a : OperatedLetter X // a.rDegree ≤ n } :=
              w.toLetters.attach.map fun x ↦
                ⟨x.1, (rDegree_le_of_mem_toLetters x.2).trans hw⟩
            have hsub_len (w : OperatedWord X) (hw : w.rDegree ≤ n) :
                (toSubList w hw).length = w.wordLength := by
              simp [toSubList]
            have hun' : u.rDegree ≤ n := hud ▸ hdn
            have hacc_list := wellFounded_fixedLength_listLex hletter k
              (toSubList u hun') ((hsub_len u hun').trans huk)
            generalize hl : toSubList u hun' = l at hacc_list
            induction hacc_list generalizing u with
            | intro l _ ihl =>
              refine Acc.intro u fun v hvu ↦ ?_
              rcases (gszLt_iff r v u).mp hvu with hlt_deg | ⟨heq_deg, hrest⟩
              · exact ihd v.rDegree (hud ▸ hlt_deg) (by omega) v rfl
              · rcases hrest with hlt_len | ⟨heq_len, hlex⟩
                · exact ihk v.wordLength (huk ▸ hlt_len) v (heq_deg.trans hud) rfl
                · have hvn' : v.rDegree ≤ n := (heq_deg.trans hud) ▸ hdn
                  have hlex_sub : List.Lex
                      (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
                        OperatedLetter.gszLt r a.1 b.1)
                      (toSubList v hvn') (toSubList u hun') := by
                    have haux : ∀ {l₁' l₂' : List { a : OperatedLetter X // a.rDegree ≤ n }},
                        List.Lex (OperatedLetter.gszLt r)
                          (l₁'.map Subtype.val) (l₂'.map Subtype.val) →
                          List.Lex
                            (fun a b : { a : OperatedLetter X // a.rDegree ≤ n } ↦
                              OperatedLetter.gszLt r a.1 b.1) l₁' l₂' := by
                      intro l₁' l₂'
                      induction l₁' generalizing l₂' with
                      | nil =>
                        intro h
                        cases l₂' with
                        | nil => cases h
                        | cons _ _ => exact .nil
                      | cons a l₁' ih₁ =>
                        intro h
                        cases l₂' with
                        | nil => cases h
                        | cons b' l₂' =>
                          simp only [List.map_cons] at h
                          have hcases : ∀ {x y : OperatedLetter X}
                              {m₁ m₂ : List (OperatedLetter X)},
                              List.Lex (OperatedLetter.gszLt r) (x :: m₁) (y :: m₂) →
                                OperatedLetter.gszLt r x y ∨
                                  (x = y ∧ List.Lex (OperatedLetter.gszLt r) m₁ m₂) := by
                            intro x y m₁ m₂ h'
                            rcases h' with _ | hab | htl
                            · exact .inl hab
                            · exact .inr ⟨rfl, htl⟩
                          rcases hcases h with hab | ⟨heq, htl⟩
                          · exact .rel hab
                          · obtain rfl : b' = a := Subtype.ext heq.symm
                            exact .cons (ih₁ htl)
                    have hmap_val (w : OperatedWord X) (hw : w.rDegree ≤ n) :
                        (toSubList w hw).map Subtype.val = w.toLetters := by
                      simp [toSubList]
                    exact haux (by rw [hmap_val v hvn', hmap_val u hun']; exact hlex)
                  rw [hl] at hlex_sub
                  exact ihl (toSubList v hvn')
                    ⟨(hsub_len v hvn').trans (heq_len.trans huk),
                      hl ▸ (hsub_len u hun').trans huk, hlex_sub⟩
                    v (heq_deg.trans hud) (heq_len.trans huk) hvn' rfl
        exact hlen_eq u.wordLength u hud rfl
    exact hdeg_eq u.rDegree hun u rfl

/-- Well-foundedness of `OperatedWord.gszLt r` whenever `r` is well-founded on `X`. -/
theorem wellFounded_gszLt (r : X → X → Prop) [hr : WellFounded r] :
    WellFounded (gszLt r) :=
  ⟨fun u ↦ acc_gszLt_of_rDegree_le hr u.rDegree u le_rfl⟩

/-- The Guo–Sit–Zhang order `OperatedWord.gszLt r` is a well-order on `OperatedWord X` whenever
`r` is a well-order on `X`. -/
theorem isWellOrder_gszLt (r : X → X → Prop) [IsWellOrder X r] :
    IsWellOrder (OperatedWord X) (gszLt r) where
  trichotomous := (trichotomous_gszLt r).trichotomous
  wf := wellFounded_gszLt r

private lemma listLex_append_right_of_length_eq {α : Type*} {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α} (t : List α), l₁.length = l₂.length →
      List.Lex r l₁ l₂ → List.Lex r (l₁ ++ t) (l₂ ++ t)
  | [], [], _, _, h => nomatch h
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, .rel hab => .rel hab
  | _ :: l₁, _ :: l₂, t, hlen, .cons htl =>
    .cons (listLex_append_right_of_length_eq t (Nat.add_right_cancel hlen) htl)

/-- The Guo–Sit–Zhang order `OperatedWord.gszLt r` is a monomial operated well-order on
`OperatedWord X` whenever `r` is a well-order on `X`. -/
theorem isMonomialOperatedOrder_gszLt (r : X → X → Prop) [IsWellOrder X r] :
    IsMonomialOperatedOrder (gszLt r) where
  toIsWellOrder := isWellOrder_gszLt r
  mul_left_strictMono a {u v} huv := by
    rw [gszLt_iff] at huv ⊢
    simp only [rDegree_mul, wordLength_mul, toLetters_mul]
    rcases huv with hdeg | ⟨hdeg, hlen | ⟨hlen, hlex⟩⟩
    · exact .inl (Nat.add_lt_add_left hdeg a.rDegree)
    · exact .inr ⟨congrArg (a.rDegree + ·) hdeg, .inl (Nat.add_lt_add_left hlen a.wordLength)⟩
    · exact .inr ⟨congrArg (a.rDegree + ·) hdeg,
        .inr ⟨congrArg (a.wordLength + ·) hlen, List.Lex.append_left _ hlex a.toLetters⟩⟩
  mul_right_strictMono {u v} b huv := by
    rw [gszLt_iff] at huv ⊢
    simp only [rDegree_mul, wordLength_mul, toLetters_mul]
    rcases huv with hdeg | ⟨hdeg, hlen | ⟨hlen, hlex⟩⟩
    · exact .inl (Nat.add_lt_add_right hdeg b.rDegree)
    · exact .inr ⟨congrArg (· + b.rDegree) hdeg, .inl (Nat.add_lt_add_right hlen b.wordLength)⟩
    · have hlen_letters : u.toLetters.length = v.toLetters.length := by simp [hlen]
      exact .inr ⟨congrArg (· + b.rDegree) hdeg,
        .inr ⟨congrArg (· + b.wordLength) hlen,
          listLex_append_right_of_length_eq b.toLetters hlen_letters hlex⟩⟩
  op_strictMono {u v} huv := by
    rw [gszLt_iff]
    rcases (gszLt_iff r u v).mp huv with hdeg | ⟨hdeg, _⟩
    · exact .inl (by simp [hdeg])
    · refine .inr ⟨by simp [hdeg], .inr ⟨by simp, ?_⟩⟩
      simp only [toLetters_op]
      exact .rel ((OperatedLetter.gszLt_op_op r u v).mpr huv)

/-- Canonical `IsMonomialOperatedOrder` instance for `OperatedWord.gszLt r` when
`IsWellOrder X r`. -/
instance instIsMonomialOperatedOrderGszLt (r : X → X → Prop) [IsWellOrder X r] :
    IsMonomialOperatedOrder (gszLt r) :=
  isMonomialOperatedOrder_gszLt r

/-! ### 5. Concrete witnesses for the Guo–Sit–Zhang order -/

/-- For any relation `r` on `X` and any generator `x : X`, `gen x < op (gen x)` in `gszLt r`
because `rDegree` increases from `0` to `1`. -/
theorem gszLt_gen_op_self (r : X → X → Prop) (x : X) :
    gszLt r (.gen x) (.op (.gen x)) :=
  (gszLt_iff r _ _).mpr (.inl (by simp))

/-- Operator degree takes precedence over top-level word length in `gszLt r`:
`gen x * gen y < op (gen z)` since `0 < 1`. -/
theorem gszLt_gen_mul_gen_op (r : X → X → Prop) (x y z : X) :
    gszLt r (.gen x * .gen y) (.op (.gen z)) :=
  (gszLt_iff r _ _).mpr (.inl (by simp))

/-- At equal operator degree (`1`) and equal word length (`2`), generator letters precede
`op`-letters in `gszLt r`: `gen x * op (gen y) < op (gen z) * gen w`. -/
theorem gszLt_gen_mul_op_gen_op_gen_mul_gen (r : X → X → Prop) (x y z w : X) :
    gszLt r (.gen x * .op (.gen y)) (.op (.gen z) * .gen w) := by
  rw [gszLt_iff]
  refine .inr ⟨by simp, .inr ⟨by simp, ?_⟩⟩
  simp only [gen_mul, op_mul, toLetters_consGen, toLetters_consOp]
  exact .rel (OperatedLetter.gszLt_gen_op r x (.gen z))

/-- Nested `op`-letters compare recursively via `r`: `r x y → op (gen x) < op (gen y)`. -/
theorem gszLt_op_gen_of_lt {r : X → X → Prop} {x y : X} (h : r x y) :
    gszLt r (.op (.gen x)) (.op (.gen y)) := by
  have hinner : gszLt r (.gen x) (.gen y) := by
    rw [gszLt_iff]
    refine .inr ⟨by simp, .inr ⟨by simp, ?_⟩⟩
    simp only [toLetters_gen]
    exact .rel ((OperatedLetter.gszLt_gen_gen r x y).mpr h)
  rw [gszLt_iff]
  refine .inr ⟨by simp, .inr ⟨by simp, ?_⟩⟩
  simp only [toLetters_op]
  exact .rel ((OperatedLetter.gszLt_op_op r _ _).mpr hinner)

/-- Concrete witness on `ℕ`: `OperatedWord.gszLt (· < ·)` is a monomial operated well-order on
`OperatedWord ℕ`. -/
theorem isMonomialOperatedOrder_gszLt_nat :
    IsMonomialOperatedOrder (gszLt (X := ℕ) (· < ·)) :=
  isMonomialOperatedOrder_gszLt (· < ·)

end GszOrder

end OperatedWord

end GuoSitZhang

end PaperLib.OperatedAlgebra
