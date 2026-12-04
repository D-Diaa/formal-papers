module

public import TauCeti.Logic.Equiv.Sum

/-!
# Punctured Disjoint Unions on Left and Right Summands

This module complements `TauCeti.Logic.Equiv.Sum` (`Equiv.sumSubtypeNe`) with summand-wise forward
and inverse evaluation lemmas for `Equiv.sumSubtypeNe`, the symmetric right-punctured sum
equivalence `PaperLib.Equiv.sumSubtypeNeInr` with its conjugation bridge to `Equiv.sumSubtypeNe`,
and the pointed `Option` recovery equivalences `PaperLib.Equiv.optionSumSubtypeNe` (requiring only
`[DecidableEq α]`) and `PaperLib.Equiv.optionSumSubtypeNeInr` (requiring only `[DecidableEq β]`),
proved under standard Lean axioms.

## Main definitions

* `PaperLib.Equiv.sumSubtypeNeInr`: canonical equivalence
  `(α ⊕ {y : β // y ≠ b}) ≃ {j : α ⊕ β // j ≠ Sum.inr b}`.
* `PaperLib.Equiv.optionSumSubtypeNe`: pointed recovery equivalence
  `Option ({x : α // x ≠ a} ⊕ β) ≃ α ⊕ β` sending `none` to `Sum.inl a`.
* `PaperLib.Equiv.optionSumSubtypeNeInr`: pointed recovery equivalence
  `Option (α ⊕ {y : β // y ≠ b}) ≃ α ⊕ β` sending `none` to `Sum.inr b`.

## Main results

* `PaperLib.Equiv.sumSubtypeNe_inl`, `PaperLib.Equiv.sumSubtypeNe_inr`,
  `PaperLib.Equiv.sumSubtypeNe_symm_inl`, `PaperLib.Equiv.sumSubtypeNe_symm_inr`: forward and
  inverse summand evaluation for `Equiv.sumSubtypeNe`.
* `PaperLib.Equiv.coe_sumSubtypeNeInr_apply`, `PaperLib.Equiv.sumSubtypeNeInr_inl`,
  `PaperLib.Equiv.sumSubtypeNeInr_inr`, `PaperLib.Equiv.sumSubtypeNeInr_symm_inl`,
  `PaperLib.Equiv.sumSubtypeNeInr_symm_inr`, `PaperLib.Equiv.sumSubtypeNeInr_eq_sumComm_trans`:
  coercion, summand evaluation, inverse, and conjugation laws for `PaperLib.Equiv.sumSubtypeNeInr`.
* `PaperLib.Equiv.optionSumSubtypeNe_none`, `PaperLib.Equiv.optionSumSubtypeNe_some_inl`,
  `PaperLib.Equiv.optionSumSubtypeNe_some_inr`,
  `PaperLib.Equiv.optionSumSubtypeNe_symm_inl_self`,
  `PaperLib.Equiv.optionSumSubtypeNe_symm_inl_of_ne`,
  `PaperLib.Equiv.optionSumSubtypeNe_symm_inr`,
  `PaperLib.Equiv.optionSumSubtypeNe_eq_optionCongr_trans`: `Option` evaluation, inverse, and
  `Equiv.optionSubtypeNe` bridge for `PaperLib.Equiv.optionSumSubtypeNe`.
* `PaperLib.Equiv.optionSumSubtypeNeInr_none`, `PaperLib.Equiv.optionSumSubtypeNeInr_some_inl`,
  `PaperLib.Equiv.optionSumSubtypeNeInr_some_inr`,
  `PaperLib.Equiv.optionSumSubtypeNeInr_symm_inl`,
  `PaperLib.Equiv.optionSumSubtypeNeInr_symm_inr_self`,
  `PaperLib.Equiv.optionSumSubtypeNeInr_symm_inr_of_ne`,
  `PaperLib.Equiv.optionSumSubtypeNeInr_eq_optionCongr_trans`: `Option` evaluation, inverse, and
  `Equiv.optionSubtypeNe` bridge for `PaperLib.Equiv.optionSumSubtypeNeInr`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions) & Ch. 6 (Cardinal Numbers), ISBN 978-0-12-238440-0.

## Tags

equiv, sum, option, subtype, bijection, punctured union
-/

public section

namespace PaperLib.Equiv

section PuncturedSum

variable {α β : Type*}

/-- `Equiv.sumSubtypeNe a` sends `Sum.inl x` (with `x ≠ a`) to `Sum.inl x.1` in the punctured
disjoint union. -/
theorem sumSubtypeNe_inl (a : α) (x : {x : α // x ≠ a}) :
    _root_.Equiv.sumSubtypeNe (β := β) a (Sum.inl x) =
      ⟨Sum.inl x.1, Sum.inl.inj_iff.not.mpr x.2⟩ :=
  Subtype.ext (_root_.Equiv.coe_sumSubtypeNe_apply a (Sum.inl x))

/-- `Equiv.sumSubtypeNe a` sends `Sum.inr y` to `Sum.inr y` in the punctured disjoint union. -/
theorem sumSubtypeNe_inr (a : α) (y : β) :
    _root_.Equiv.sumSubtypeNe a (Sum.inr y) = ⟨Sum.inr y, Sum.inr_ne_inl⟩ :=
  Subtype.ext (_root_.Equiv.coe_sumSubtypeNe_apply a (Sum.inr y))

/-- `(Equiv.sumSubtypeNe a).symm` sends `Sum.inl x ≠ Sum.inl a` to `Sum.inl ⟨x, _⟩`. -/
@[scoped simp, scoped grind =]
theorem sumSubtypeNe_symm_inl (a : α) (x : α) (h : (Sum.inl x : α ⊕ β) ≠ Sum.inl a) :
    (_root_.Equiv.sumSubtypeNe a).symm ⟨Sum.inl x, h⟩ =
      Sum.inl ⟨x, fun hxa ↦ h (congrArg Sum.inl hxa)⟩ := by
  apply (_root_.Equiv.sumSubtypeNe a).injective
  ext
  simp

/-- `(Equiv.sumSubtypeNe a).symm` sends `Sum.inr y` to `Sum.inr y`. -/
@[scoped simp, scoped grind =]
theorem sumSubtypeNe_symm_inr (a : α) (y : β) (h : (Sum.inr y : α ⊕ β) ≠ Sum.inl a) :
    (_root_.Equiv.sumSubtypeNe a).symm ⟨Sum.inr y, h⟩ = Sum.inr y := by
  apply (_root_.Equiv.sumSubtypeNe a).injective
  ext
  simp

/-- The disjoint union of `α` and the elements of `β` other than `b`, identified with the subtype
of `α ⊕ β` consisting of elements other than `Sum.inr b`. -/
def sumSubtypeNeInr (b : β) : (α ⊕ {y : β // y ≠ b}) ≃ {j : α ⊕ β // j ≠ Sum.inr b} :=
  ((_root_.Equiv.subtypeSum (p := (· ≠ Sum.inr b))).trans
    (_root_.Equiv.sumCongr (_root_.Equiv.subtypeUnivEquiv fun _ ↦ Sum.inl_ne_inr)
      (_root_.Equiv.subtypeEquivRight fun _ ↦ Sum.inr.inj_iff.not))).symm

/-- `PaperLib.Equiv.sumSubtypeNeInr b` acts on underlying points of `α ⊕ β` via
`Sum.map id Subtype.val`. -/
@[simp, grind =]
theorem coe_sumSubtypeNeInr_apply (b : β) (x : α ⊕ {y : β // y ≠ b}) :
    (sumSubtypeNeInr b x : α ⊕ β) = Sum.map id Subtype.val x := by
  rcases x with x | y <;> simp [sumSubtypeNeInr, _root_.Equiv.subtypeSum]

/-- `PaperLib.Equiv.sumSubtypeNeInr b` sends `Sum.inl x` to `Sum.inl x` in the punctured disjoint
union. -/
theorem sumSubtypeNeInr_inl (b : β) (x : α) :
    sumSubtypeNeInr b (Sum.inl x) = ⟨Sum.inl x, Sum.inl_ne_inr⟩ :=
  Subtype.ext (coe_sumSubtypeNeInr_apply b (Sum.inl x))

/-- `PaperLib.Equiv.sumSubtypeNeInr b` sends `Sum.inr y` (with `y ≠ b`) to `Sum.inr y.1` in the
punctured disjoint union. -/
theorem sumSubtypeNeInr_inr (b : β) (y : {y : β // y ≠ b}) :
    sumSubtypeNeInr (α := α) b (Sum.inr y) = ⟨Sum.inr y.1, Sum.inr.inj_iff.not.mpr y.2⟩ :=
  Subtype.ext (coe_sumSubtypeNeInr_apply b (Sum.inr y))

/-- `(PaperLib.Equiv.sumSubtypeNeInr b).symm` sends `Sum.inl x` to `Sum.inl x`. -/
@[simp, grind =]
theorem sumSubtypeNeInr_symm_inl (b : β) (x : α) (h : (Sum.inl x : α ⊕ β) ≠ Sum.inr b) :
    (sumSubtypeNeInr b).symm ⟨Sum.inl x, h⟩ = Sum.inl x := by
  apply (sumSubtypeNeInr b).injective
  ext
  simp

/-- `(PaperLib.Equiv.sumSubtypeNeInr b).symm` sends `Sum.inr y ≠ Sum.inr b` to
`Sum.inr ⟨y, _⟩`. -/
@[simp, grind =]
theorem sumSubtypeNeInr_symm_inr (b : β) (y : β) (h : (Sum.inr y : α ⊕ β) ≠ Sum.inr b) :
    (sumSubtypeNeInr b).symm ⟨Sum.inr y, h⟩ =
      Sum.inr ⟨y, fun hyb ↦ h (congrArg Sum.inr hyb)⟩ := by
  apply (sumSubtypeNeInr b).injective
  ext
  simp

/-- `PaperLib.Equiv.sumSubtypeNeInr b` is conjugate to `Equiv.sumSubtypeNe b` under
`Equiv.sumComm`. -/
theorem sumSubtypeNeInr_eq_sumComm_trans (b : β) :
    sumSubtypeNeInr (α := α) b =
      (_root_.Equiv.sumComm α {y : β // y ≠ b}).trans
        ((_root_.Equiv.sumSubtypeNe b).trans
          ((_root_.Equiv.sumComm β α).subtypeEquiv
            fun _ ↦ ((_root_.Equiv.sumComm β α).injective.ne_iff' rfl).symm)) := by
  refine _root_.Equiv.ext fun x ↦ Subtype.ext ?_
  rcases x with x | y
  · exact (coe_sumSubtypeNeInr_apply b (Sum.inl x)).trans
      (congrArg (_root_.Equiv.sumComm β α)
        (_root_.Equiv.coe_sumSubtypeNe_apply b (Sum.inr x))).symm
  · exact (coe_sumSubtypeNeInr_apply b (Sum.inr y)).trans
      (congrArg (_root_.Equiv.sumComm β α)
        (_root_.Equiv.coe_sumSubtypeNe_apply b (Sum.inl y))).symm

end PuncturedSum

section OptionRecovery

variable {α β : Type*}

/-- Adjoining an isolated basepoint `none` to `{x : α // x ≠ a} ⊕ β` recovers `α ⊕ β` by sending
`none` to `Sum.inl a`, `some (Sum.inl x)` to `Sum.inl x.1`, and `some (Sum.inr y)` to
`Sum.inr y`. -/
def optionSumSubtypeNe [DecidableEq α] (a : α) :
    Option ({x : α // x ≠ a} ⊕ β) ≃ α ⊕ β where
  toFun
    | none => Sum.inl a
    | some (Sum.inl x) => Sum.inl x.1
    | some (Sum.inr y) => Sum.inr y
  invFun
    | Sum.inl x => if hx : x = a then none else some (Sum.inl ⟨x, hx⟩)
    | Sum.inr y => some (Sum.inr y)
  left_inv z := by
    rcases z with _ | (x | y)
    · simp
    · simp [x.2]
    · rfl
  right_inv z := by
    rcases z with x | y
    · by_cases hx : x = a <;> simp [hx]
    · rfl

/-- `PaperLib.Equiv.optionSumSubtypeNe a` sends `none` to `Sum.inl a`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_none [DecidableEq α] (a : α) :
    optionSumSubtypeNe (β := β) a none = Sum.inl a := by
  rfl

/-- `PaperLib.Equiv.optionSumSubtypeNe a` sends `some (Sum.inl x)` to `Sum.inl x.1`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_some_inl [DecidableEq α] (a : α) (x : {x : α // x ≠ a}) :
    optionSumSubtypeNe (β := β) a (some (Sum.inl x)) = Sum.inl x.1 := by
  rfl

/-- `PaperLib.Equiv.optionSumSubtypeNe a` sends `some (Sum.inr y)` to `Sum.inr y`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_some_inr [DecidableEq α] (a : α) (y : β) :
    optionSumSubtypeNe a (some (Sum.inr y)) = Sum.inr y := by
  rfl

/-- `(PaperLib.Equiv.optionSumSubtypeNe a).symm` sends `Sum.inl a` to `none`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_symm_inl_self [DecidableEq α] (a : α) :
    (optionSumSubtypeNe (β := β) a).symm (Sum.inl a) = none := by
  apply (optionSumSubtypeNe a).injective
  simp

/-- For `x ≠ a`, `(PaperLib.Equiv.optionSumSubtypeNe a).symm` sends `Sum.inl x` to
`some (Sum.inl ⟨x, hx⟩)`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_symm_inl_of_ne [DecidableEq α] (a : α) {x : α} (hx : x ≠ a) :
    (optionSumSubtypeNe (β := β) a).symm (Sum.inl x) = some (Sum.inl ⟨x, hx⟩) := by
  apply (optionSumSubtypeNe a).injective
  simp

/-- `(PaperLib.Equiv.optionSumSubtypeNe a).symm` sends `Sum.inr y` to `some (Sum.inr y)`. -/
@[simp, grind =]
theorem optionSumSubtypeNe_symm_inr [DecidableEq α] (a : α) (y : β) :
    (optionSumSubtypeNe a).symm (Sum.inr y) = some (Sum.inr y) := by
  apply (optionSumSubtypeNe a).injective
  simp

/-- When `β` also has decidable equality, `PaperLib.Equiv.optionSumSubtypeNe a` agrees with
composing `Equiv.optionCongr (Equiv.sumSubtypeNe a)` with `Equiv.optionSubtypeNe (Sum.inl a)`. -/
theorem optionSumSubtypeNe_eq_optionCongr_trans [DecidableEq α] [DecidableEq β] (a : α) :
    optionSumSubtypeNe (β := β) a =
      (_root_.Equiv.optionCongr (_root_.Equiv.sumSubtypeNe a)).trans
        (_root_.Equiv.optionSubtypeNe (Sum.inl a)) := by
  refine _root_.Equiv.ext fun z ↦ ?_
  rcases z with _ | (x | y) <;> simp

/-- Adjoining an isolated basepoint `none` to `α ⊕ {y : β // y ≠ b}` recovers `α ⊕ β` by sending
`none` to `Sum.inr b`, `some (Sum.inl x)` to `Sum.inl x`, and `some (Sum.inr y)` to `Sum.inr y.1`.
-/
def optionSumSubtypeNeInr [DecidableEq β] (b : β) :
    Option (α ⊕ {y : β // y ≠ b}) ≃ α ⊕ β :=
  (_root_.Equiv.optionCongr (_root_.Equiv.sumComm α {y : β // y ≠ b})).trans
    ((optionSumSubtypeNe b).trans (_root_.Equiv.sumComm β α))

/-- `PaperLib.Equiv.optionSumSubtypeNeInr b` sends `none` to `Sum.inr b`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_none [DecidableEq β] (b : β) :
    optionSumSubtypeNeInr (α := α) b none = Sum.inr b := by
  rfl

/-- `PaperLib.Equiv.optionSumSubtypeNeInr b` sends `some (Sum.inl x)` to `Sum.inl x`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_some_inl [DecidableEq β] (b : β) (x : α) :
    optionSumSubtypeNeInr b (some (Sum.inl x)) = Sum.inl x := by
  rfl

/-- `PaperLib.Equiv.optionSumSubtypeNeInr b` sends `some (Sum.inr y)` to `Sum.inr y.1`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_some_inr [DecidableEq β] (b : β) (y : {y : β // y ≠ b}) :
    optionSumSubtypeNeInr (α := α) b (some (Sum.inr y)) = Sum.inr y.1 := by
  rfl

/-- `(PaperLib.Equiv.optionSumSubtypeNeInr b).symm` sends `Sum.inl x` to `some (Sum.inl x)`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_symm_inl [DecidableEq β] (b : β) (x : α) :
    (optionSumSubtypeNeInr b).symm (Sum.inl x) = some (Sum.inl x) := by
  apply (optionSumSubtypeNeInr b).injective
  simp

/-- `(PaperLib.Equiv.optionSumSubtypeNeInr b).symm` sends `Sum.inr b` to `none`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_symm_inr_self [DecidableEq β] (b : β) :
    (optionSumSubtypeNeInr (α := α) b).symm (Sum.inr b) = none := by
  apply (optionSumSubtypeNeInr b).injective
  simp

/-- For `y ≠ b`, `(PaperLib.Equiv.optionSumSubtypeNeInr b).symm` sends `Sum.inr y` to
`some (Sum.inr ⟨y, hy⟩)`. -/
@[simp, grind =]
theorem optionSumSubtypeNeInr_symm_inr_of_ne [DecidableEq β] (b : β) {y : β} (hy : y ≠ b) :
    (optionSumSubtypeNeInr (α := α) b).symm (Sum.inr y) = some (Sum.inr ⟨y, hy⟩) := by
  apply (optionSumSubtypeNeInr b).injective
  simp

/-- When `α` also has decidable equality, `PaperLib.Equiv.optionSumSubtypeNeInr b` agrees with
composing `Equiv.optionCongr (PaperLib.Equiv.sumSubtypeNeInr b)` with
`Equiv.optionSubtypeNe (Sum.inr b)`. -/
theorem optionSumSubtypeNeInr_eq_optionCongr_trans [DecidableEq α] [DecidableEq β] (b : β) :
    optionSumSubtypeNeInr (α := α) b =
      (_root_.Equiv.optionCongr (sumSubtypeNeInr b)).trans
        (_root_.Equiv.optionSubtypeNe (Sum.inr b)) := by
  refine _root_.Equiv.ext fun z ↦ ?_
  rcases z with _ | (x | y) <;> simp

end OptionRecovery

section Examples

-- Non-vacuity sanity checks on concrete nontrivial sum types `Bool ⊕ Fin 3` and `Bool ⊕ ℤ`.
example :
    (sumSubtypeNeInr (α := Bool) (1 : Fin 3) (Sum.inr ⟨2, by decide⟩) : Bool ⊕ Fin 3) =
        Sum.inr 2 ∧
      (sumSubtypeNeInr (α := Bool) (1 : Fin 3)).symm
          ⟨Sum.inl true, Sum.inl_ne_inr⟩ = Sum.inl true := by
  simp

example :
    optionSumSubtypeNe (β := Fin 3) false none = Sum.inl false ∧
      (optionSumSubtypeNe (β := Fin 3) false).symm (Sum.inl true) =
        some (Sum.inl ⟨true, by decide⟩) ∧
      optionSumSubtypeNeInr (α := Bool) (0 : ℤ) (some (Sum.inr ⟨5, by decide⟩)) =
        Sum.inr (5 : ℤ) ∧
      (optionSumSubtypeNeInr (α := Bool) (0 : ℤ)).symm (Sum.inr 0) = none := by
  simp

end Examples

end PaperLib.Equiv
