module

public import PaperLib.Order.Lattice.ProductBilattice
public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Algebra.MVAlgebra.Completeness

/-!
# Syntax, Algebraic Semantics, and Hilbert Calculi for Łukasiewicz Logics

This module formalizes the syntax, unit-interval and twisted-bilattice evaluation semantics,
Hilbert-style deductive calculi, structural properties, and soundness theorems for four
interconnected Łukasiewicz propositional logics:

1. Standard infinite-valued Łukasiewicz logic `Ł` (`LukFormula`, `evalLuk`, `evalWajsberg`,
   `LukDeriv`) with axioms `(w)`, `(sf)`, `(waj)`, `(co)` and rule `(MP)`.
2. Baaz-delta Łukasiewicz logic `Ł△` (`LukDeltaFormula`, `lukDelta`, `evalLukDelta`,
   `IsLukDeltaAxiom`, `LukDeltaDeriv`) with `(△1)`–`(△5)` and `(Nec)`, including the
   delta-deduction theorem `lukDeltaDeriv_insert_iff` (`Γ, α ⊢_{Ł△} β ↔ Γ ⊢_{Ł△} △α → β`).
3. Two-dimensional Belnapian Łukasiewicz logic `Ł²` (`Luk2Formula`, `evalLuk2`) into
   `ProductBilattice unitInterval unitInterval`, supporting both `(1, 0)`-designated provability
   with the conflation rule `(Conf)` (`Luk2Deriv`) and `(1, 1)^↑`-designated provability without
   `(Conf)` (`Luk2OneDeriv`), sharing `IsLuk2Axiom`.
4. Nelson-style paraconsistent Łukasiewicz logic `NŁ` (`NLukFormula`, `evalNLuk`, `IsNLukAxiom`,
   `NLukDeriv`) into `ProductBilattice unitInterval unitInterval` with weak implication `→△`,
   twisted meet `∧`, and `(1, 1)^↑`-designation.

## Main declarations

- `LukFormula`, `LukFormula.or`, `LukFormula.oplus`, `LukFormula.mul`, `LukFormula.and`,
  `LukFormula.ominus`, `LukFormula.iff`, `LukFormula.botOf`, `LukFormula.topOf`,
  `evalLuk`, `evalWajsberg`, `LukDeriv`, `LukSemConseq`, `LukDeriv.sound`.
- `LukDeltaFormula`, `lukDelta`, `evalLukDelta`, `IsLukDeltaAxiom`, `LukDeltaDeriv`,
  `lukDeltaDeriv_insert_iff`, `LukDeltaSemConseq`, `LukDeltaDeriv.sound`.
- `Luk2Formula`, `Luk2Formula.conflation`, `Luk2Formula.triangletop`, `evalLuk2`, `IsLuk2Axiom`,
  `Luk2Deriv`, `Luk2OneDeriv`, `Luk2SemConseq`, `Luk2OneSemConseq`, `Luk2Deriv.sound`,
  `Luk2OneDeriv.sound`.
- `NLukFormula`, `NLukFormula.mul`, `NLukFormula.strongImp`, `NLukFormula.wiff`,
  `NLukFormula.strongIff`, `NLukFormula.oplus`, `NLukFormula.ominus`, `NLukFormula.or`,
  `evalNLuk`, `IsNLukAxiom`, `NLukDeriv`, `NLukSemConseq`, `NLukDeriv.sound`.
- `top_eq_one_unitInterval`, `bot_eq_zero_unitInterval` (unit-interval boundary lemmas).
-/

@[expose] public section

namespace Lukasiewicz

open PaperLib (ProductBilattice)

/-! ### Unit-Interval MV-Algebra Bridge Lemmas -/

section UnitIntervalHelpers

lemma mvZero_eq_zero_unitInterval : (MVAlgebra.mvZero : unitInterval) = 0 := rfl
lemma mvOne_eq_one_unitInterval : (MVAlgebra.mvOne : unitInterval) = 1 :=
  Subtype.ext (sub_zero 1)
lemma mvNeg_zero_unitInterval : MVAlgebra.mvNeg (0 : unitInterval) = 1 :=
  Subtype.ext (sub_zero 1)
lemma mvNeg_one_unitInterval : MVAlgebra.mvNeg (1 : unitInterval) = 0 :=
  Subtype.ext (sub_self 1)
lemma top_eq_one_unitInterval : (⊤ : unitInterval) = 1 := rfl
lemma bot_eq_zero_unitInterval : (⊥ : unitInterval) = 0 := rfl
private lemma unitInterval_nonneg (x : unitInterval) : (0 : unitInterval) ≤ x := x.2.1
private lemma unitInterval_le_one (x : unitInterval) : x ≤ (1 : unitInterval) := x.2.2

lemma mvSup_eq_sup_unitInterval (x y : unitInterval) : MVAlgebra.mvSup x y = x ⊔ y :=
  Subtype.ext (coe_mvSup_icc x y)
lemma mvInf_eq_inf_unitInterval (x y : unitInterval) : MVAlgebra.mvInf x y = x ⊓ y :=
  Subtype.ext (coe_mvInf_icc x y)
lemma mvImp_eq_one_iff_le {x y : unitInterval} : MVAlgebra.mvImp x y = 1 ↔ x ≤ y := by
  rw [← mvOne_eq_one_unitInterval, ← MVAlgebra.mvLe_iff_mvImp_eq_one, mvLe_icc_iff]
lemma mvSub_eq_zero_iff_le {x y : unitInterval} : MVAlgebra.mvSub x y = 0 ↔ x ≤ y := by
  rw [← mvZero_eq_zero_unitInterval, ← MVAlgebra.mvLe_iff_mvSub_eq_zero, mvLe_icc_iff]
lemma mvNeg_eq_one_iff {x : unitInterval} : MVAlgebra.mvNeg x = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, mvNeg_zero_unitInterval]⟩
  have h' := congrArg MVAlgebra.mvNeg h
  simpa only [MVAlgebra.mvNeg_neg, mvNeg_one_unitInterval] using h'
lemma inf_eq_one_iff {a b : unitInterval} : a ⊓ b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h ↦ ⟨le_antisymm a.2.2 (h ▸ inf_le_left), le_antisymm b.2.2 (h ▸ inf_le_right)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, inf_idem]⟩

lemma coe_mvImp_unitInterval (x y : unitInterval) :
    ((MVAlgebra.mvImp x y : unitInterval) : ℝ) = ((1 - (x : ℝ)) + (y : ℝ)) ⊓ 1 := by
  rw [MVAlgebra.mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc]
lemma coe_mvSub_unitInterval (x y : unitInterval) :
    ((MVAlgebra.mvSub x y : unitInterval) : ℝ) = ((x : ℝ) + (1 - (y : ℝ)) - 1) ⊔ 0 := by
  rw [MVAlgebra.mvSub_def, coe_mvMul_icc, coe_mvNeg_icc]

end UnitIntervalHelpers

/-! ### Section 1: Standard Łukasiewicz Logic `Ł` -/

section StandardLukasiewicz

/-- Propositional formulas of infinite-valued Łukasiewicz logic `Ł` over variable type `V`. -/
inductive LukFormula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/
  | var (v : V) : LukFormula V
  /-- Łukasiewicz implication `α → β`. -/
  | imp (α β : LukFormula V) : LukFormula V
  /-- Łukasiewicz negation `~α`. -/
  | neg (α : LukFormula V) : LukFormula V
  deriving DecidableEq

namespace LukFormula
variable {V W U : Type*}

/-- Lattice disjunction `α ∨ β := (α → β) → β`. -/
def or (α β : LukFormula V) : LukFormula V := (α.imp β).imp β
lemma or_def (α β : LukFormula V) : or α β = (α.imp β).imp β := rfl
/-- Strong Łukasiewicz disjunction `α ⊕ β := ~α → β`. -/
def oplus (α β : LukFormula V) : LukFormula V := α.neg.imp β
lemma oplus_def (α β : LukFormula V) : oplus α β = α.neg.imp β := rfl
/-- Strong Łukasiewicz conjunction `α & β := ~(α → ~β)`. -/
def mul (α β : LukFormula V) : LukFormula V := (α.imp β.neg).neg
lemma mul_def (α β : LukFormula V) : mul α β = (α.imp β.neg).neg := rfl
/-- Lattice conjunction `α ∧ β := (α → β) & α`. -/
def and (α β : LukFormula V) : LukFormula V := (α.imp β).mul α
lemma and_def (α β : LukFormula V) : and α β = (α.imp β).mul α := rfl
/-- Truncated difference `α ⊖ β := ~(α → β)`. -/
def ominus (α β : LukFormula V) : LukFormula V := (α.imp β).neg
lemma ominus_def (α β : LukFormula V) : ominus α β = (α.imp β).neg := rfl
/-- Bi-implication `α ↔ β := (α → β) ∧ (β → α)`. -/
def iff (α β : LukFormula V) : LukFormula V := (α.imp β).and (β.imp α)
lemma iff_def (α β : LukFormula V) : iff α β = (α.imp β).and (β.imp α) := rfl
/-- Syntactic truth constant `⊤_v := v → v` anchored at `v : V`. -/
def topOf (v : V) : LukFormula V := (var v).imp (var v)
lemma topOf_def (v : V) : topOf v = (var v).imp (var v) := rfl
/-- Syntactic falsity constant `⊥_v := ~(v → v)` anchored at `v : V`. -/
def botOf (v : V) : LukFormula V := ((var v).imp (var v)).neg
lemma botOf_def (v : V) : botOf v = ((var v).imp (var v)).neg := rfl

instance instNontrivial [Nonempty V] : Nontrivial (LukFormula V) :=
  let v := Classical.arbitrary V; ⟨⟨var v, (var v).neg, nofun⟩⟩

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) : LukFormula V → LukFormula W
  | .var v => .var (f v) | .imp α β => .imp (map f α) (map f β) | .neg α => .neg (map f α)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : map f (.var v) = .var (f v) := rfl
@[simp, grind =] lemma map_imp (f : V → W) (α β : LukFormula V) :
    map f (.imp α β) = .imp (map f α) (map f β) := rfl
@[simp, grind =] lemma map_neg (f : V → W) (α : LukFormula V) :
    map f (.neg α) = .neg (map f α) := rfl
@[simp, grind =] lemma map_or (f : V → W) (α β : LukFormula V) :
    map f (or α β) = or (map f α) (map f β) := rfl
@[simp, grind =] lemma map_mul (f : V → W) (α β : LukFormula V) :
    map f (mul α β) = mul (map f α) (map f β) := rfl
@[simp, grind =] lemma map_topOf (f : V → W) (v : V) : map f (topOf v) = topOf (f v) := rfl
@[simp, grind =] lemma map_id (φ : LukFormula V) : map _root_.id φ = φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma map_comp (g : W → U) (f : V → W) (φ : LukFormula V) :
    map (g ∘ f) φ = map g (map f φ) := by induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : V → LukFormula W`. -/
def bind (σ : V → LukFormula W) : LukFormula V → LukFormula W
  | .var v => σ v | .imp α β => .imp (bind σ α) (bind σ β) | .neg α => .neg (bind σ α)

@[simp, grind =] lemma bind_var (σ : V → LukFormula W) (v : V) : bind σ (.var v) = σ v := rfl
@[simp, grind =] lemma bind_imp (σ : V → LukFormula W) (α β : LukFormula V) :
    bind σ (.imp α β) = .imp (bind σ α) (bind σ β) := rfl
@[simp, grind =] lemma bind_neg (σ : V → LukFormula W) (α : LukFormula V) :
    bind σ (.neg α) = .neg (bind σ α) := rfl
lemma map_eq_bind (f : V → W) (φ : LukFormula V) : map f φ = bind (.var ∘ f) φ := by
  induction φ <;> simp [*]

end LukFormula

/-- Standard unit-interval evaluation of `LukFormula V` in `unitInterval = [0, 1]`. -/
noncomputable def evalLuk {V : Type*} (v : V → unitInterval) : LukFormula V → unitInterval
  | .var x => v x
  | .imp α β => MVAlgebra.mvImp (evalLuk v α) (evalLuk v β)
  | .neg α => MVAlgebra.mvNeg (evalLuk v α)

lemma evalLuk_def {V : Type*} (v : V → unitInterval) (φ : LukFormula V) :
    evalLuk v φ = LukFormula.rec v
      (fun _ _ a b ↦ MVAlgebra.mvImp a b) (fun _ a ↦ MVAlgebra.mvNeg a) φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => exact congrArg₂ MVAlgebra.mvImp ih₁ ih₂
  | neg _ ih => exact congrArg MVAlgebra.mvNeg ih

section EvalLukAPI
variable {V W : Type*} (v : V → unitInterval)

@[simp, grind =] lemma evalLuk_var (x : V) : evalLuk v (.var x) = v x := rfl
@[simp, grind =] lemma evalLuk_imp (α β : LukFormula V) :
    evalLuk v (.imp α β) = MVAlgebra.mvImp (evalLuk v α) (evalLuk v β) := rfl
@[simp, grind =] lemma evalLuk_neg (α : LukFormula V) :
    evalLuk v (.neg α) = MVAlgebra.mvNeg (evalLuk v α) := rfl
@[simp, grind =] lemma evalLuk_or (α β : LukFormula V) :
    evalLuk v (α.or β) = evalLuk v α ⊔ evalLuk v β := by
  rw [LukFormula.or_def, evalLuk_imp, evalLuk_imp, MVAlgebra.mvImp_def, MVAlgebra.mvImp_def,
    ← MVAlgebra.mvSup_def, mvSup_eq_sup_unitInterval]
@[simp, grind =] lemma evalLuk_oplus (α β : LukFormula V) :
    evalLuk v (α.oplus β) = MVAlgebra.mvAdd (evalLuk v α) (evalLuk v β) := by
  rw [LukFormula.oplus_def, evalLuk_imp, evalLuk_neg, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg]
@[simp, grind =] lemma evalLuk_mul (α β : LukFormula V) :
    evalLuk v (α.mul β) = MVAlgebra.mvMul (evalLuk v α) (evalLuk v β) := by
  rw [LukFormula.mul_def, evalLuk_neg, evalLuk_imp, evalLuk_neg, MVAlgebra.mvImp_def,
    ← MVAlgebra.mvMul_def]
@[simp, grind =] lemma evalLuk_and (α β : LukFormula V) :
    evalLuk v (α.and β) = evalLuk v α ⊓ evalLuk v β := by
  rw [LukFormula.and_def, evalLuk_mul, evalLuk_imp, MVAlgebra.mvMul_comm,
    ← MVAlgebra.mvInf_eq_mvMul_mvImp, mvInf_eq_inf_unitInterval]
@[simp, grind =] lemma evalLuk_ominus (α β : LukFormula V) :
    evalLuk v (α.ominus β) = MVAlgebra.mvSub (evalLuk v α) (evalLuk v β) := by
  rw [LukFormula.ominus_def, evalLuk_neg, evalLuk_imp, MVAlgebra.mvNeg_mvImp]
@[simp, grind =] lemma evalLuk_iff (α β : LukFormula V) :
    evalLuk v (α.iff β) =
      MVAlgebra.mvImp (evalLuk v α) (evalLuk v β) ⊓
        MVAlgebra.mvImp (evalLuk v β) (evalLuk v α) := by
  rw [LukFormula.iff_def, evalLuk_and, evalLuk_imp, evalLuk_imp]
@[simp, grind =] lemma evalLuk_topOf (x : V) : evalLuk v (LukFormula.topOf x) = 1 := by
  rw [LukFormula.topOf_def, evalLuk_imp, MVAlgebra.mvImp_self, mvOne_eq_one_unitInterval]
@[simp, grind =] lemma evalLuk_botOf (x : V) : evalLuk v (LukFormula.botOf x) = 0 := by
  rw [LukFormula.botOf_def, evalLuk_neg, evalLuk_imp, MVAlgebra.mvImp_self, MVAlgebra.mvNeg_one,
    mvZero_eq_zero_unitInterval]
@[simp, grind =] lemma evalLuk_map (f : V → W) (w : W → unitInterval) (φ : LukFormula V) :
    evalLuk w (φ.map f) = evalLuk (w ∘ f) φ := by induction φ <;> simp [*]
@[simp, grind =] lemma evalLuk_bind (σ : V → LukFormula W) (w : W → unitInterval)
    (φ : LukFormula V) : evalLuk w (φ.bind σ) = evalLuk (fun x ↦ evalLuk w (σ x)) φ := by
  induction φ <;> simp [*]
lemma evalLuk_imp_eq_one_iff (α β : LukFormula V) :
    evalLuk v (α.imp β) = 1 ↔ evalLuk v α ≤ evalLuk v β := by
  rw [evalLuk_imp, mvImp_eq_one_iff_le]
lemma evalLuk_iff_eq_one_iff (α β : LukFormula V) :
    evalLuk v (α.iff β) = 1 ↔ evalLuk v α = evalLuk v β := by
  rw [evalLuk_iff, inf_eq_one_iff, mvImp_eq_one_iff_le, mvImp_eq_one_iff_le]
  exact le_antisymm_iff.symm

end EvalLukAPI

/-- Algebraic evaluation of `LukFormula V` in any `WajsbergAlgebra W`. -/
def evalWajsberg {V W : Type*} [WajsbergAlgebra W] (v : V → W) : LukFormula V → W
  | .var x => v x
  | .imp α β => WajsbergAlgebra.wImp (evalWajsberg v α) (evalWajsberg v β)
  | .neg α => WajsbergAlgebra.wNeg (evalWajsberg v α)

lemma evalWajsberg_def {V W : Type*} [WajsbergAlgebra W] (v : V → W) (φ : LukFormula V) :
    evalWajsberg v φ = LukFormula.rec v (fun _ _ a b ↦ WajsbergAlgebra.wImp a b)
      (fun _ a ↦ WajsbergAlgebra.wNeg a) φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => exact congrArg₂ WajsbergAlgebra.wImp ih₁ ih₂
  | neg _ ih => exact congrArg WajsbergAlgebra.wNeg ih

section EvalWajsbergAPI
variable {V W U : Type*} [WajsbergAlgebra W]

@[simp, grind =] lemma evalWajsberg_var (v : V → W) (x : V) : evalWajsberg v (.var x) = v x := rfl
@[simp, grind =] lemma evalWajsberg_imp (v : V → W) (α β : LukFormula V) :
    evalWajsberg v (.imp α β) = WajsbergAlgebra.wImp (evalWajsberg v α) (evalWajsberg v β) := rfl
@[simp, grind =] lemma evalWajsberg_neg (v : V → W) (α : LukFormula V) :
    evalWajsberg v (.neg α) = WajsbergAlgebra.wNeg (evalWajsberg v α) := rfl
@[simp, grind =] lemma evalWajsberg_topOf (v : V → W) (x : V) :
    evalWajsberg v (LukFormula.topOf x) = WajsbergAlgebra.wOne := WajsbergAlgebra.wImp_self (v x)
@[simp, grind =] lemma evalWajsberg_botOf (v : V → W) (x : V) :
    evalWajsberg v (LukFormula.botOf x) = WajsbergAlgebra.wNeg WajsbergAlgebra.wOne := by
  rw [LukFormula.botOf_def, evalWajsberg_neg, evalWajsberg_imp, evalWajsberg_var,
    WajsbergAlgebra.wImp_self]
@[simp, grind =] lemma evalWajsberg_map (f : V → U) (v : U → W) (φ : LukFormula V) :
    evalWajsberg v (φ.map f) = evalWajsberg (v ∘ f) φ := by induction φ <;> simp [*]
@[simp, grind =] lemma evalWajsberg_bind (σ : V → LukFormula U) (v : U → W) (φ : LukFormula V) :
    evalWajsberg v (φ.bind σ) = evalWajsberg (fun x ↦ evalWajsberg v (σ x)) φ := by
  induction φ <;> simp [*]

/-- Unit-interval evaluation `evalLuk` coincides with `evalWajsberg` under
`MVAlgebra.toWajsbergAlgebra unitInterval`. -/
theorem evalLuk_eq_evalWajsberg (v : V → unitInterval) (φ : LukFormula V) :
    evalLuk v φ = @evalWajsberg V unitInterval (MVAlgebra.toWajsbergAlgebra unitInterval) v φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => exact congrArg₂ MVAlgebra.mvImp ih₁ ih₂
  | neg _ ih => exact congrArg MVAlgebra.mvNeg ih

end EvalWajsbergAPI

/-- Hilbert-style derivability relation `Γ ⊢_{Ł} φ` for standard Łukasiewicz logic
(`(w)`, `(sf)`, `(waj)`, `(co)`, `(MP)`). -/
inductive LukDeriv {V : Type*} (Γ : Set (LukFormula V)) : LukFormula V → Prop where
  | hyp {φ : LukFormula V} (h : φ ∈ Γ) : LukDeriv Γ φ
  | w (α β : LukFormula V) : LukDeriv Γ (α.imp (β.imp α))
  | sf (α β γ : LukFormula V) : LukDeriv Γ ((α.imp β).imp ((β.imp γ).imp (α.imp γ)))
  | waj (α β : LukFormula V) : LukDeriv Γ (((α.imp β).imp β).imp ((β.imp α).imp α))
  | co (α β : LukFormula V) : LukDeriv Γ ((β.neg.imp α.neg).imp (α.imp β))
  | mp {α β : LukFormula V} (hα : LukDeriv Γ α) (hαβ : LukDeriv Γ (α.imp β)) : LukDeriv Γ β

/-- Unit-interval semantic consequence `Γ ⊨_{Ł} φ` for `LukFormula V`. -/
def LukSemConseq {V : Type*} (Γ : Set (LukFormula V)) (φ : LukFormula V) : Prop :=
  ∀ v : V → unitInterval, (∀ γ ∈ Γ, evalLuk v γ = 1) → evalLuk v φ = 1

lemma lukSemConseq_def {V : Type*} (Γ : Set (LukFormula V)) (φ : LukFormula V) :
    LukSemConseq Γ φ = ∀ v : V → unitInterval, (∀ γ ∈ Γ, evalLuk v γ = 1) → evalLuk v φ = 1 :=
  rfl
@[simp, grind =] lemma lukSemConseq_iff {V : Type*} (Γ : Set (LukFormula V)) (φ : LukFormula V) :
    LukSemConseq Γ φ ↔ ∀ v : V → unitInterval, (∀ γ ∈ Γ, evalLuk v γ = 1) → evalLuk v φ = 1 :=
  Iff.rfl

section LukDerivAPI
variable {V W : Type*} {Γ Δ : Set (LukFormula V)}

theorem LukDeriv.mono (hsub : Γ ⊆ Δ) {φ : LukFormula V} (h : LukDeriv Γ φ) : LukDeriv Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | w α β => exact .w α β | sf α β γ => exact .sf α β γ
  | waj α β => exact .waj α β | co α β => exact .co α β | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem LukDeriv.cut (hΔ : ∀ ψ ∈ Δ, LukDeriv Γ ψ) {φ : LukFormula V} (h : LukDeriv Δ φ) :
    LukDeriv Γ φ := by
  induction h with
  | hyp hm => exact hΔ _ hm | w α β => exact .w α β | sf α β γ => exact .sf α β γ
  | waj α β => exact .waj α β | co α β => exact .co α β | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem LukDeriv.bind (σ : V → LukFormula W) {φ : LukFormula V} (h : LukDeriv Γ φ) :
    LukDeriv (LukFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩ | w _ _ => exact .w _ _ | sf _ _ _ => exact .sf _ _ _
  | waj _ _ => exact .waj _ _ | co _ _ => exact .co _ _ | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem LukDeriv.map (f : V → W) {φ : LukFormula V} (h : LukDeriv Γ φ) :
    LukDeriv (LukFormula.map f '' Γ) (φ.map f) := by
  have heq : LukFormula.map f '' Γ = LukFormula.bind (.var ∘ f) '' Γ := by
    ext ψ; simp [LukFormula.map_eq_bind]
  rw [heq, LukFormula.map_eq_bind]; exact h.bind (.var ∘ f)

/-- Hypothetical syllogism in `LukDeriv`: from `α → β` and `β → γ` derive `α → γ`. -/
theorem LukDeriv.syllogism {α β γ : LukFormula V}
    (h₁ : LukDeriv Γ (α.imp β)) (h₂ : LukDeriv Γ (β.imp γ)) : LukDeriv Γ (α.imp γ) :=
  .mp h₂ (.mp h₁ (.sf α β γ))

private lemma lukDeriv_l1 (α β γ : LukFormula V) :
    LukDeriv Γ (((α.imp β).imp γ).imp (β.imp γ)) := .mp (.w β α) (.sf β (α.imp β) γ)

/-- Assertion theorem `α → ((α → β) → β)` in `LukDeriv`. -/
theorem LukDeriv.assert (α β : LukFormula V) : LukDeriv Γ (α.imp ((α.imp β).imp β)) :=
  .mp (.waj β α) (lukDeriv_l1 (β.imp α) α ((α.imp β).imp β))

/-- Reflexivity of implication `α → α` in `LukDeriv`. -/
theorem LukDeriv.imp_refl (α : LukFormula V) : LukDeriv Γ (α.imp α) := by
  let t : LukFormula V := α.imp (α.imp α)
  exact .mp (.mp (.w α α) (.w t (α.imp t))) (LukDeriv.syllogism (.waj α t) (lukDeriv_l1 t α α))

/-- Left elimination of a tautological antecedent: `((α → α) → β) → β`. -/
theorem LukDeriv.one_imp (α β : LukFormula V) : LukDeriv Γ (((α.imp α).imp β).imp β) :=
  .mp (.imp_refl α) (.assert (α.imp α) β)

private lemma lukDeriv_h7 (p q r w : LukFormula V) :
    LukDeriv Γ ((((q.imp r).imp (p.imp r)).imp w).imp ((p.imp q).imp w)) :=
  .mp (.sf p q r) (.sf (p.imp q) ((q.imp r).imp (p.imp r)) w)

private lemma lukDeriv_h40 (a b c d : LukFormula V) :
    LukDeriv Γ ((a.imp (b.imp c)).imp ((d.imp b).imp (a.imp (d.imp c)))) :=
  .mp (lukDeriv_h7 d b c (a.imp (d.imp c)))
    (lukDeriv_h7 a (b.imp c) (d.imp c) ((d.imp b).imp (a.imp (d.imp c))))

/-- Exchange principle `(α → (β → γ)) → (β → (α → γ))` in `LukDeriv`. -/
theorem LukDeriv.exchange (α β γ : LukFormula V) :
    LukDeriv Γ ((α.imp (β.imp γ)).imp (β.imp (α.imp γ))) :=
  .mp (.assert β γ) (lukDeriv_h40 β (β.imp γ) γ α)

/-- Prefixing `(α → β) → ((γ → α) → (γ → β))` in `LukDeriv`. -/
theorem LukDeriv.pref (α β γ : LukFormula V) :
    LukDeriv Γ ((α.imp β).imp ((γ.imp α).imp (γ.imp β))) :=
  .mp (.sf γ α β) (.exchange (γ.imp α) (α.imp β) (γ.imp β))

/-- Disjunction elimination `(α → γ) → ((β → γ) → ((α ∨ β) → γ))` in `LukDeriv`. -/
theorem LukDeriv.join_elim (α β γ : LukFormula V) :
    LukDeriv Γ ((α.imp γ).imp ((β.imp γ).imp ((α.or β).imp γ))) := by
  have h1 : LukDeriv Γ ((α.imp γ).imp ((γ.imp β).imp (α.imp β))) := .sf α γ β
  have h2 : LukDeriv Γ (((γ.imp β).imp (α.imp β)).imp
      (((α.imp β).imp β).imp ((γ.imp β).imp β))) := .sf (γ.imp β) (α.imp β) β
  have h4 : LukDeriv Γ ((α.imp γ).imp (((α.imp β).imp β).imp ((β.imp γ).imp γ))) :=
    .syllogism h1 (.syllogism h2 (.mp (.waj γ β)
      (.pref ((γ.imp β).imp β) ((β.imp γ).imp γ) ((α.imp β).imp β))))
  exact .syllogism h4 (.exchange ((α.imp β).imp β) (β.imp γ) γ)

/-- Ex contradictione / negation-implication `~α → (α → β)` in `LukDeriv`. -/
theorem LukDeriv.neg_imp_self (α β : LukFormula V) : LukDeriv Γ (α.neg.imp (α.imp β)) :=
  .syllogism (.w α.neg β.neg) (.co α β)

/-- Algebraic soundness: every `Γ`-derivable formula evaluates to `wOne` in any
`WajsbergAlgebra`. -/
theorem LukDeriv.evalWajsberg_eq_one {W : Type*} [WajsbergAlgebra W] {φ : LukFormula V}
    (h : LukDeriv Γ φ) (v : V → W) (hΓ : ∀ γ ∈ Γ, evalWajsberg v γ = WajsbergAlgebra.wOne) :
    evalWajsberg v φ = WajsbergAlgebra.wOne := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | w α β => exact WajsbergAlgebra.wLe_wImp_right (evalWajsberg v β) (evalWajsberg v α)
  | sf α β γ => exact WajsbergAlgebra.wImp_trans _ _ _
  | waj α β =>
    simp only [evalWajsberg_imp]
    rw [WajsbergAlgebra.wImp_comm_sup (evalWajsberg v α) (evalWajsberg v β),
      WajsbergAlgebra.wImp_self]
  | co α β => exact WajsbergAlgebra.wImp_wNeg _ _
  | mp _ _ ih₁ ih₂ =>
    simp only [evalWajsberg_imp] at ih₂
    rwa [ih₁, WajsbergAlgebra.one_wImp] at ih₂

/-- Soundness of `LukDeriv` with respect to `[0, 1]` semantic consequence `LukSemConseq`. -/
theorem LukDeriv.sound {φ : LukFormula V} (h : LukDeriv Γ φ) : LukSemConseq Γ φ := by
  intro v hv
  let _ : WajsbergAlgebra unitInterval := MVAlgebra.toWajsbergAlgebra unitInterval
  rw [evalLuk_eq_evalWajsberg, ← mvOne_eq_one_unitInterval]
  exact h.evalWajsberg_eq_one v fun γ hγ ↦ by
    rw [← evalLuk_eq_evalWajsberg]; exact (hv γ hγ).trans mvOne_eq_one_unitInterval.symm

end LukDerivAPI
end StandardLukasiewicz

/-! ### Section 2: Baaz-Delta Łukasiewicz Logic `Ł△` -/

section LukDeltaLogic

/-- Propositional formulas of Łukasiewicz logic expanded with Baaz's globalization operator `△`. -/
inductive LukDeltaFormula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/
  | var (v : V) : LukDeltaFormula V
  /-- Łukasiewicz implication `α → β`. -/
  | imp (α β : LukDeltaFormula V) : LukDeltaFormula V
  /-- Łukasiewicz negation `~α`. -/
  | neg (α : LukDeltaFormula V) : LukDeltaFormula V
  /-- Baaz's delta operator `△α`. -/
  | delta (α : LukDeltaFormula V) : LukDeltaFormula V
  deriving DecidableEq

namespace LukDeltaFormula
variable {V W U : Type*}

/-- Lattice disjunction `α ∨ β := (α → β) → β`. -/
def or (α β : LukDeltaFormula V) : LukDeltaFormula V := (α.imp β).imp β
lemma or_def (α β : LukDeltaFormula V) : or α β = (α.imp β).imp β := rfl
/-- Strong Łukasiewicz conjunction `α & β := ~(α → ~β)`. -/
def mul (α β : LukDeltaFormula V) : LukDeltaFormula V := (α.imp β.neg).neg
lemma mul_def (α β : LukDeltaFormula V) : mul α β = (α.imp β.neg).neg := rfl
/-- Lattice conjunction `α ∧ β := (α → β) & α`. -/
def and (α β : LukDeltaFormula V) : LukDeltaFormula V := (α.imp β).mul α
lemma and_def (α β : LukDeltaFormula V) : and α β = (α.imp β).mul α := rfl
/-- Syntactic truth constant `⊤_v := v → v`. -/
def topOf (v : V) : LukDeltaFormula V := (var v).imp (var v)
lemma topOf_def (v : V) : topOf v = (var v).imp (var v) := rfl
/-- Syntactic falsity constant `⊥_v := ~(v → v)`. -/
def botOf (v : V) : LukDeltaFormula V := ((var v).imp (var v)).neg
lemma botOf_def (v : V) : botOf v = ((var v).imp (var v)).neg := rfl

instance instNontrivial [Nonempty V] : Nontrivial (LukDeltaFormula V) :=
  let v := Classical.arbitrary V; ⟨⟨var v, (var v).neg, nofun⟩⟩

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) : LukDeltaFormula V → LukDeltaFormula W
  | .var v => .var (f v) | .imp α β => .imp (map f α) (map f β)
  | .neg α => .neg (map f α) | .delta α => .delta (map f α)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : map f (.var v) = .var (f v) := rfl
@[simp, grind =] lemma map_imp (f : V → W) (α β : LukDeltaFormula V) :
    map f (.imp α β) = .imp (map f α) (map f β) := rfl
@[simp, grind =] lemma map_neg (f : V → W) (α : LukDeltaFormula V) :
    map f (.neg α) = .neg (map f α) := rfl
@[simp, grind =] lemma map_delta (f : V → W) (α : LukDeltaFormula V) :
    map f (.delta α) = .delta (map f α) := rfl
@[simp, grind =] lemma map_or (f : V → W) (α β : LukDeltaFormula V) :
    map f (or α β) = or (map f α) (map f β) := rfl
@[simp, grind =] lemma map_id (φ : LukDeltaFormula V) : map _root_.id φ = φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma map_comp (g : W → U) (f : V → W) (φ : LukDeltaFormula V) :
    map (g ∘ f) φ = map g (map f φ) := by induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : V → LukDeltaFormula W`. -/
def bind (σ : V → LukDeltaFormula W) : LukDeltaFormula V → LukDeltaFormula W
  | .var v => σ v | .imp α β => .imp (bind σ α) (bind σ β)
  | .neg α => .neg (bind σ α) | .delta α => .delta (bind σ α)

@[simp, grind =] lemma bind_var (σ : V → LukDeltaFormula W) (v : V) :
    bind σ (.var v) = σ v := rfl
@[simp, grind =] lemma bind_imp (σ : V → LukDeltaFormula W) (α β : LukDeltaFormula V) :
    bind σ (.imp α β) = .imp (bind σ α) (bind σ β) := rfl
@[simp, grind =] lemma bind_neg (σ : V → LukDeltaFormula W) (α : LukDeltaFormula V) :
    bind σ (.neg α) = .neg (bind σ α) := rfl
@[simp, grind =] lemma bind_delta (σ : V → LukDeltaFormula W) (α : LukDeltaFormula V) :
    bind σ (.delta α) = .delta (bind σ α) := rfl
lemma map_eq_bind (f : V → W) (φ : LukDeltaFormula V) : map f φ = bind (.var ∘ f) φ := by
  induction φ <;> simp [*]

/-- Embed a standard Łukasiewicz formula `LukFormula V` into `LukDeltaFormula V`. -/
def ofLuk : LukFormula V → LukDeltaFormula V
  | .var v => .var v | .imp α β => .imp (ofLuk α) (ofLuk β) | .neg α => .neg (ofLuk α)

@[simp, grind =] lemma ofLuk_var (v : V) : ofLuk (.var v : LukFormula V) = .var v := rfl
@[simp, grind =] lemma ofLuk_imp (α β : LukFormula V) :
    ofLuk (.imp α β) = .imp (ofLuk α) (ofLuk β) := rfl
@[simp, grind =] lemma ofLuk_neg (α : LukFormula V) : ofLuk (.neg α) = .neg (ofLuk α) := rfl
@[simp, grind =] lemma ofLuk_or (α β : LukFormula V) :
    ofLuk (α.or β) = or (ofLuk α) (ofLuk β) := rfl

end LukDeltaFormula

/-- Baaz's globalization operator `△_L x := if x = 1 then 1 else 0` on `unitInterval`. -/
noncomputable def lukDelta (x : unitInterval) : unitInterval := if x = 1 then 1 else 0
lemma lukDelta_def (x : unitInterval) : lukDelta x = if x = 1 then 1 else 0 := rfl

@[simp, grind =] lemma lukDelta_one : lukDelta 1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
@[simp, grind =] lemma lukDelta_zero : lukDelta 0 = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) zero_ne_one
lemma lukDelta_of_ne_one {x : unitInterval} (h : x ≠ 1) : lukDelta x = 0 :=
  ite_eq_right_iff.mpr fun hx ↦ absurd hx h
@[simp, grind =] lemma lukDelta_eq_one_iff {x : unitInterval} : lukDelta x = 1 ↔ x = 1 := by
  by_cases hx : x = 1 <;> simp [hx, lukDelta_of_ne_one, zero_ne_one]
lemma lukDelta_eq_zero_iff {x : unitInterval} : lukDelta x = 0 ↔ x ≠ 1 := by
  by_cases hx : x = 1 <;> simp [hx, lukDelta_of_ne_one, one_ne_zero]
@[simp, grind =] lemma lukDelta_lukDelta (x : unitInterval) :
    lukDelta (lukDelta x) = lukDelta x := by by_cases hx : x = 1 <;> simp [hx, lukDelta_of_ne_one]
lemma lukDelta_le (x : unitInterval) : lukDelta x ≤ x := by
  by_cases hx : x = 1
  · simp [hx]
  · rw [lukDelta_of_ne_one hx]; exact unitInterval_nonneg x
lemma lukDelta_or_neg (x : unitInterval) : lukDelta x ⊔ MVAlgebra.mvNeg (lukDelta x) = 1 := by
  by_cases hx : x = 1 <;>
    simp [hx, lukDelta_of_ne_one, mvNeg_one_unitInterval, mvNeg_zero_unitInterval]

/-- Standard unit-interval evaluation of `LukDeltaFormula V` in `unitInterval = [0, 1]`. -/
noncomputable def evalLukDelta {V : Type*} (v : V → unitInterval) :
    LukDeltaFormula V → unitInterval
  | .var x => v x | .imp α β => MVAlgebra.mvImp (evalLukDelta v α) (evalLukDelta v β)
  | .neg α => MVAlgebra.mvNeg (evalLukDelta v α) | .delta α => lukDelta (evalLukDelta v α)

section EvalLukDeltaAPI
variable {V W : Type*} (v : V → unitInterval)

@[simp, grind =] lemma evalLukDelta_var (x : V) : evalLukDelta v (.var x) = v x := rfl
@[simp, grind =] lemma evalLukDelta_imp (α β : LukDeltaFormula V) :
    evalLukDelta v (.imp α β) = MVAlgebra.mvImp (evalLukDelta v α) (evalLukDelta v β) := rfl
@[simp, grind =] lemma evalLukDelta_neg (α : LukDeltaFormula V) :
    evalLukDelta v (.neg α) = MVAlgebra.mvNeg (evalLukDelta v α) := rfl
@[simp, grind =] lemma evalLukDelta_delta (α : LukDeltaFormula V) :
    evalLukDelta v (.delta α) = lukDelta (evalLukDelta v α) := rfl
@[simp, grind =] lemma evalLukDelta_or (α β : LukDeltaFormula V) :
    evalLukDelta v (α.or β) = evalLukDelta v α ⊔ evalLukDelta v β := by
  rw [LukDeltaFormula.or_def, evalLukDelta_imp, evalLukDelta_imp, MVAlgebra.mvImp_def,
    MVAlgebra.mvImp_def, ← MVAlgebra.mvSup_def, mvSup_eq_sup_unitInterval]
@[simp, grind =] lemma evalLukDelta_and (α β : LukDeltaFormula V) :
    evalLukDelta v (α.and β) = evalLukDelta v α ⊓ evalLukDelta v β := by
  rw [LukDeltaFormula.and_def, LukDeltaFormula.mul_def, evalLukDelta_neg, evalLukDelta_imp,
    evalLukDelta_neg, evalLukDelta_imp, MVAlgebra.mvImp_def, ← MVAlgebra.mvMul_def,
    MVAlgebra.mvMul_comm, ← MVAlgebra.mvInf_eq_mvMul_mvImp, mvInf_eq_inf_unitInterval]
@[simp, grind =] lemma evalLukDelta_ofLuk (φ : LukFormula V) :
    evalLukDelta v (LukDeltaFormula.ofLuk φ) = evalLuk v φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => rw [LukDeltaFormula.ofLuk_imp, evalLukDelta_imp, evalLuk_imp, ih₁, ih₂]
  | neg _ ih => rw [LukDeltaFormula.ofLuk_neg, evalLukDelta_neg, evalLuk_neg, ih]
@[simp, grind =] lemma evalLukDelta_map (f : V → W) (w : W → unitInterval)
    (φ : LukDeltaFormula V) : evalLukDelta w (φ.map f) = evalLukDelta (w ∘ f) φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma evalLukDelta_bind (σ : V → LukDeltaFormula W) (w : W → unitInterval)
    (φ : LukDeltaFormula V) :
    evalLukDelta w (φ.bind σ) = evalLukDelta (fun x ↦ evalLukDelta w (σ x)) φ := by
  induction φ <;> simp [*]

end EvalLukDeltaAPI

/-- Axiom schemas `(w)`, `(sf)`, `(waj)`, `(co)`, and `(△1)`–`(△5)` of `Ł△`. -/
inductive IsLukDeltaAxiom {V : Type*} : LukDeltaFormula V → Prop where
  | w (α β : LukDeltaFormula V) : IsLukDeltaAxiom (α.imp (β.imp α))
  | sf (α β γ : LukDeltaFormula V) : IsLukDeltaAxiom ((α.imp β).imp ((β.imp γ).imp (α.imp γ)))
  | waj (α β : LukDeltaFormula V) : IsLukDeltaAxiom (((α.imp β).imp β).imp ((β.imp α).imp α))
  | co (α β : LukDeltaFormula V) : IsLukDeltaAxiom ((β.neg.imp α.neg).imp (α.imp β))
  | delta1 (α : LukDeltaFormula V) : IsLukDeltaAxiom (α.delta.or α.delta.neg)
  | delta2 (α : LukDeltaFormula V) : IsLukDeltaAxiom (α.delta.imp α)
  | delta3 (α : LukDeltaFormula V) : IsLukDeltaAxiom (α.delta.imp α.delta.delta)
  | delta4 (α β : LukDeltaFormula V) : IsLukDeltaAxiom ((α.or β).delta.imp (α.delta.or β.delta))
  | delta5 (α β : LukDeltaFormula V) : IsLukDeltaAxiom ((α.imp β).delta.imp (α.delta.imp β.delta))

/-- Hilbert-style derivability `Γ ⊢_{Ł△} φ` with `(w, sf, waj, co, △1..△5, MP, Nec)`. -/
inductive LukDeltaDeriv {V : Type*} (Γ : Set (LukDeltaFormula V)) :
    LukDeltaFormula V → Prop where
  | hyp {φ : LukDeltaFormula V} (h : φ ∈ Γ) : LukDeltaDeriv Γ φ
  | ax {φ : LukDeltaFormula V} (h : IsLukDeltaAxiom φ) : LukDeltaDeriv Γ φ
  | mp {α β : LukDeltaFormula V} (hα : LukDeltaDeriv Γ α)
      (hαβ : LukDeltaDeriv Γ (α.imp β)) : LukDeltaDeriv Γ β
  | nec {α : LukDeltaFormula V} (hα : LukDeltaDeriv Γ α) : LukDeltaDeriv Γ α.delta

/-- Unit-interval semantic consequence `Γ ⊨_{Ł△} φ` for `LukDeltaFormula V`. -/
def LukDeltaSemConseq {V : Type*} (Γ : Set (LukDeltaFormula V)) (φ : LukDeltaFormula V) : Prop :=
  ∀ v : V → unitInterval, (∀ γ ∈ Γ, evalLukDelta v γ = 1) → evalLukDelta v φ = 1

@[simp, grind =] lemma lukDeltaSemConseq_iff {V : Type*} (Γ : Set (LukDeltaFormula V))
    (φ : LukDeltaFormula V) :
    LukDeltaSemConseq Γ φ ↔
      ∀ v : V → unitInterval, (∀ γ ∈ Γ, evalLukDelta v γ = 1) → evalLukDelta v φ = 1 := Iff.rfl

section LukDeltaDerivAPI
variable {V W : Type*} {Γ Δ : Set (LukDeltaFormula V)}

theorem IsLukDeltaAxiom.bind (σ : V → LukDeltaFormula W) {φ : LukDeltaFormula V}
    (h : IsLukDeltaAxiom φ) : IsLukDeltaAxiom (φ.bind σ) := by
  cases h <;> simp only [LukDeltaFormula.bind_imp, LukDeltaFormula.bind_neg,
    LukDeltaFormula.bind_delta, LukDeltaFormula.or_def] <;> constructor

theorem IsLukDeltaAxiom.evalLukDelta_eq_one {φ : LukDeltaFormula V} (h : IsLukDeltaAxiom φ)
    (v : V → unitInterval) : evalLukDelta v φ = 1 := by
  let _ : WajsbergAlgebra unitInterval := MVAlgebra.toWajsbergAlgebra unitInterval
  cases h with
  | w α β =>
    rw [evalLukDelta_imp, evalLukDelta_imp, mvImp_eq_one_iff_le]
    exact mvLe_icc_iff.mp (MVAlgebra.mvLe_mvAdd_right _ _)
  | sf α β γ => rw [← mvOne_eq_one_unitInterval]; exact WajsbergAlgebra.wImp_trans _ _ _
  | waj α β =>
    rw [← mvOne_eq_one_unitInterval]
    change WajsbergAlgebra.wImp (WajsbergAlgebra.wImp (WajsbergAlgebra.wImp _ _) _)
      (WajsbergAlgebra.wImp (WajsbergAlgebra.wImp _ _) _) = WajsbergAlgebra.wOne
    rw [WajsbergAlgebra.wImp_comm_sup, WajsbergAlgebra.wImp_self]
  | co α β => rw [← mvOne_eq_one_unitInterval]; exact WajsbergAlgebra.wImp_wNeg _ _
  | delta1 α => rw [evalLukDelta_or, evalLukDelta_neg, evalLukDelta_delta, lukDelta_or_neg]
  | delta2 α => rw [evalLukDelta_imp, evalLukDelta_delta, mvImp_eq_one_iff_le]; exact lukDelta_le _
  | delta3 α =>
    simp only [evalLukDelta_imp, evalLukDelta_delta, lukDelta_lukDelta, mvImp_eq_one_iff_le,
      le_refl]
  | delta4 α β =>
    simp only [evalLukDelta_imp, evalLukDelta_delta, evalLukDelta_or, mvImp_eq_one_iff_le]
    by_cases hα : evalLukDelta v α = 1
    · rw [hα, sup_of_le_left (unitInterval_le_one _), lukDelta_one]; exact le_sup_left
    · by_cases hβ : evalLukDelta v β = 1
      · rw [hβ, sup_of_le_right (unitInterval_le_one _), lukDelta_one]; exact le_sup_right
      · have hsup : evalLukDelta v α ⊔ evalLukDelta v β ≠ 1 := fun h1 ↦ by
          rcases le_total (evalLukDelta v α) (evalLukDelta v β) with hle' | hle'
          · rw [sup_eq_right.mpr hle'] at h1; exact hβ h1
          · rw [sup_eq_left.mpr hle'] at h1; exact hα h1
        rw [lukDelta_of_ne_one hsup]; exact bot_le
  | delta5 α β =>
    simp only [evalLukDelta_imp, evalLukDelta_delta, mvImp_eq_one_iff_le]
    by_cases hle : evalLukDelta v α ≤ evalLukDelta v β
    · rw [mvImp_eq_one_iff_le.mpr hle, lukDelta_one]
      by_cases hα : evalLukDelta v α = 1
      · have hβ : evalLukDelta v β = 1 := le_antisymm (unitInterval_le_one _) (hα ▸ hle)
        simp [hα, hβ, mvOne_eq_one_unitInterval]
      · rw [lukDelta_of_ne_one hα, ← mvZero_eq_zero_unitInterval, MVAlgebra.zero_mvImp,
          mvOne_eq_one_unitInterval]
    · have hne : MVAlgebra.mvImp (evalLukDelta v α) (evalLukDelta v β) ≠ 1 :=
        mt mvImp_eq_one_iff_le.mp hle
      rw [lukDelta_of_ne_one hne]; exact bot_le

theorem LukDeltaDeriv.mono (hsub : Γ ⊆ Δ) {φ : LukDeltaFormula V} (h : LukDeltaDeriv Γ φ) :
    LukDeltaDeriv Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | ax ha => exact .ax ha
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih

theorem LukDeltaDeriv.cut (hΔ : ∀ ψ ∈ Δ, LukDeltaDeriv Γ ψ) {φ : LukDeltaFormula V}
    (h : LukDeltaDeriv Δ φ) : LukDeltaDeriv Γ φ := by
  induction h with
  | hyp hm => exact hΔ _ hm | ax ha => exact .ax ha
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih

theorem LukDeltaDeriv.bind (σ : V → LukDeltaFormula W) {φ : LukDeltaFormula V}
    (h : LukDeltaDeriv Γ φ) : LukDeltaDeriv (LukDeltaFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩ | ax ha => exact .ax (ha.bind σ)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih

theorem LukDeltaDeriv.map (f : V → W) {φ : LukDeltaFormula V} (h : LukDeltaDeriv Γ φ) :
    LukDeltaDeriv (LukDeltaFormula.map f '' Γ) (φ.map f) := by
  have heq : LukDeltaFormula.map f '' Γ = LukDeltaFormula.bind (.var ∘ f) '' Γ := by
    ext ψ; simp [LukDeltaFormula.map_eq_bind]
  rw [heq, LukDeltaFormula.map_eq_bind]; exact h.bind (.var ∘ f)

/-- Lift any `LukFormula W` along `σ : W → LukDeltaFormula V`. -/
def substLukToDelta (σ : W → LukDeltaFormula V) : LukFormula W → LukDeltaFormula V
  | .var x => σ x
  | .imp α β => .imp (substLukToDelta σ α) (substLukToDelta σ β)
  | .neg α => .neg (substLukToDelta σ α)

theorem LukDeriv.subst_toLukDelta {Γ₀ : Set (LukFormula W)} (σ : W → LukDeltaFormula V)
    {φ : LukFormula W} (h : LukDeriv Γ₀ φ)
    (hΓ : ∀ γ ∈ Γ₀, LukDeltaDeriv Γ (substLukToDelta σ γ)) :
    LukDeltaDeriv Γ (substLukToDelta σ φ) := by
  induction h with
  | hyp hm => exact hΓ _ hm | w _ _ => exact .ax (.w _ _) | sf _ _ _ => exact .ax (.sf _ _ _)
  | waj _ _ => exact .ax (.waj _ _) | co _ _ => exact .ax (.co _ _)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

private lemma lukDelta_lift_empty {φ : LukFormula (Fin 3)} (h : LukDeriv ∅ φ)
    (a b c : LukDeltaFormula V) :
    LukDeltaDeriv Γ (substLukToDelta (fun i ↦ match i with | 0 => a | 1 => b | 2 => c) φ) :=
  h.subst_toLukDelta _ fun _ hm ↦ False.elim hm

theorem LukDeltaDeriv.syllogism {α β γ : LukDeltaFormula V}
    (h₁ : LukDeltaDeriv Γ (α.imp β)) (h₂ : LukDeltaDeriv Γ (β.imp γ)) :
    LukDeltaDeriv Γ (α.imp γ) := .mp h₂ (.mp h₁ (.ax (.sf α β γ)))
theorem LukDeltaDeriv.exchange (α β γ : LukDeltaFormula V) :
    LukDeltaDeriv Γ ((α.imp (β.imp γ)).imp (β.imp (α.imp γ))) :=
  lukDelta_lift_empty (LukDeriv.exchange (.var 0) (.var 1) (.var 2)) α β γ
theorem LukDeltaDeriv.join_elim (α β γ : LukDeltaFormula V) :
    LukDeltaDeriv Γ ((α.imp γ).imp ((β.imp γ).imp ((α.or β).imp γ))) :=
  lukDelta_lift_empty (LukDeriv.join_elim (.var 0) (.var 1) (.var 2)) α β γ
theorem LukDeltaDeriv.neg_imp_self (α β : LukDeltaFormula V) :
    LukDeltaDeriv Γ (α.neg.imp (α.imp β)) :=
  lukDelta_lift_empty (LukDeriv.neg_imp_self (.var 0) (.var 1)) α β β

/-- Contraction for `△`-formulas: `(△α → (△α → β)) → (△α → β)`. -/
theorem LukDeltaDeriv.delta_contraction (α β : LukDeltaFormula V) :
    LukDeltaDeriv Γ ((α.delta.imp (α.delta.imp β)).imp (α.delta.imp β)) := by
  have hj := LukDeltaDeriv.join_elim (Γ := Γ) α.delta α.delta.neg (α.delta.imp β)
  have hex1 := LukDeltaDeriv.mp hj
    (.exchange (α.delta.imp (α.delta.imp β)) (α.delta.neg.imp (α.delta.imp β))
      ((α.delta.or α.delta.neg).imp (α.delta.imp β)))
  have hex2 := LukDeltaDeriv.mp (.mp (.neg_imp_self α.delta β) hex1)
    (.exchange (α.delta.imp (α.delta.imp β)) (α.delta.or α.delta.neg) (α.delta.imp β))
  exact .mp (.ax (.delta1 α)) hex2

/-- Delta deduction theorem `DT_△`: `Γ, α ⊢_{Ł△} β ↔ Γ ⊢_{Ł△} △α → β`. -/
theorem lukDeltaDeriv_insert_iff (Γ : Set (LukDeltaFormula V)) (α β : LukDeltaFormula V) :
    LukDeltaDeriv (insert α Γ) β ↔ LukDeltaDeriv Γ (α.delta.imp β) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | @hyp φ hmem =>
      rcases hmem with rfl | hΓ
      · exact .ax (.delta2 φ)
      · exact .mp (.hyp hΓ) (.ax (.w φ α.delta))
    | @ax φ hax => exact .mp (.ax hax) (.ax (.w φ α.delta))
    | @mp φ ψ _ _ ih₁ ih₂ =>
      exact .mp (.syllogism ih₁ (LukDeltaDeriv.mp ih₂ (.exchange α.delta φ ψ)))
        (.delta_contraction α ψ)
    | @nec φ _ ih =>
      exact .syllogism (.ax (.delta3 α)) (LukDeltaDeriv.mp (.nec ih) (.ax (.delta5 α.delta φ)))
  · exact .mp (.nec (.hyp (Set.mem_insert α Γ))) (h.mono (Set.subset_insert α Γ))

/-- Soundness of `LukDeltaDeriv` with respect to `[0, 1]` semantic consequence
`LukDeltaSemConseq`. -/
theorem LukDeltaDeriv.sound {φ : LukDeltaFormula V} (h : LukDeltaDeriv Γ φ) :
    LukDeltaSemConseq Γ φ := by
  intro v hv
  induction h with
  | hyp hmem => exact hv _ hmem
  | ax hax => exact hax.evalLukDelta_eq_one v
  | mp _ _ ih₁ ih₂ =>
    rw [evalLukDelta_imp, mvImp_eq_one_iff_le, ih₁] at ih₂
    exact le_antisymm (unitInterval_le_one _) ih₂
  | nec _ ih => rw [evalLukDelta_delta, ih, lukDelta_one]

end LukDeltaDerivAPI
end LukDeltaLogic

/-! ### Section 3: Belnapian Two-Dimensional Łukasiewicz Logic `Ł²` -/

section Luk2Logic

/-- Propositional formulas of Belnapian two-dimensional Łukasiewicz logic `Ł²` over `V`. -/
inductive Luk2Formula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/
  | var (v : V) : Luk2Formula V
  /-- Łukasiewicz implication `α → β`. -/
  | imp (α β : Luk2Formula V) : Luk2Formula V
  /-- Classical / involutive truth-negation `~α`. -/
  | sim (α : Luk2Formula V) : Luk2Formula V
  /-- Baaz's globalization operator `△α`. -/
  | delta (α : Luk2Formula V) : Luk2Formula V
  /-- Belnapian De Morgan negation `¬α`. -/
  | neg (α : Luk2Formula V) : Luk2Formula V
  deriving DecidableEq

namespace Luk2Formula
variable {V W U : Type*}

/-- Lattice disjunction `α ∨ β := (α → β) → β`. -/
def or (α β : Luk2Formula V) : Luk2Formula V := (α.imp β).imp β
lemma or_def (α β : Luk2Formula V) : or α β = (α.imp β).imp β := rfl
/-- Strong disjunction `α ⊕ β := ~α → β`. -/
def oplus (α β : Luk2Formula V) : Luk2Formula V := α.sim.imp β
lemma oplus_def (α β : Luk2Formula V) : oplus α β = α.sim.imp β := rfl
/-- Strong conjunction `α & β := ~(α → ~β)`. -/
def mul (α β : Luk2Formula V) : Luk2Formula V := (α.imp β.sim).sim
lemma mul_def (α β : Luk2Formula V) : mul α β = (α.imp β.sim).sim := rfl
/-- Lattice conjunction `α ∧ β := (α → β) & α`. -/
def and (α β : Luk2Formula V) : Luk2Formula V := (α.imp β).mul α
lemma and_def (α β : Luk2Formula V) : and α β = (α.imp β).mul α := rfl
/-- Truncated difference `α ⊖ β := ~(α → β)`. -/
def ominus (α β : Luk2Formula V) : Luk2Formula V := (α.imp β).sim
lemma ominus_def (α β : Luk2Formula V) : ominus α β = (α.imp β).sim := rfl
/-- Bi-implication `α ↔ β := (α → β) ∧ (β → α)`. -/
def iff (α β : Luk2Formula V) : Luk2Formula V := (α.imp β).and (β.imp α)
lemma iff_def (α β : Luk2Formula V) : iff α β = (α.imp β).and (β.imp α) := rfl
/-- Conflation operator `~¬α`. -/
def conflation (α : Luk2Formula V) : Luk2Formula V := α.neg.sim
lemma conflation_def (α : Luk2Formula V) : conflation α = α.neg.sim := rfl
/-- `(1, 0)`-detecting operator `△^⊤ α := △α ∧ ~¬△α`. -/
def triangletop (α : Luk2Formula V) : Luk2Formula V := α.delta.and α.delta.neg.sim
lemma triangletop_def (α : Luk2Formula V) : triangletop α = α.delta.and α.delta.neg.sim := rfl

instance instNontrivial [Nonempty V] : Nontrivial (Luk2Formula V) :=
  let v := Classical.arbitrary V; ⟨⟨var v, (var v).sim, nofun⟩⟩

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) : Luk2Formula V → Luk2Formula W
  | .var v => .var (f v) | .imp α β => .imp (map f α) (map f β) | .sim α => .sim (map f α)
  | .delta α => .delta (map f α) | .neg α => .neg (map f α)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : map f (.var v) = .var (f v) := rfl
@[simp, grind =] lemma map_imp (f : V → W) (α β : Luk2Formula V) :
    map f (.imp α β) = .imp (map f α) (map f β) := rfl
@[simp, grind =] lemma map_sim (f : V → W) (α : Luk2Formula V) :
    map f (.sim α) = .sim (map f α) := rfl
@[simp, grind =] lemma map_delta (f : V → W) (α : Luk2Formula V) :
    map f (.delta α) = .delta (map f α) := rfl
@[simp, grind =] lemma map_neg (f : V → W) (α : Luk2Formula V) :
    map f (.neg α) = .neg (map f α) := rfl
@[simp, grind =] lemma map_id (φ : Luk2Formula V) : map _root_.id φ = φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma map_comp (g : W → U) (f : V → W) (φ : Luk2Formula V) :
    map (g ∘ f) φ = map g (map f φ) := by induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : V → Luk2Formula W`. -/
def bind (σ : V → Luk2Formula W) : Luk2Formula V → Luk2Formula W
  | .var v => σ v | .imp α β => .imp (bind σ α) (bind σ β) | .sim α => .sim (bind σ α)
  | .delta α => .delta (bind σ α) | .neg α => .neg (bind σ α)

@[simp, grind =] lemma bind_var (σ : V → Luk2Formula W) (v : V) : bind σ (.var v) = σ v := rfl
@[simp, grind =] lemma bind_imp (σ : V → Luk2Formula W) (α β : Luk2Formula V) :
    bind σ (.imp α β) = .imp (bind σ α) (bind σ β) := rfl
@[simp, grind =] lemma bind_sim (σ : V → Luk2Formula W) (α : Luk2Formula V) :
    bind σ (.sim α) = .sim (bind σ α) := rfl
@[simp, grind =] lemma bind_delta (σ : V → Luk2Formula W) (α : Luk2Formula V) :
    bind σ (.delta α) = .delta (bind σ α) := rfl
@[simp, grind =] lemma bind_neg (σ : V → Luk2Formula W) (α : Luk2Formula V) :
    bind σ (.neg α) = .neg (bind σ α) := rfl
lemma map_eq_bind (f : V → W) (φ : Luk2Formula V) : map f φ = bind (.var ∘ f) φ := by
  induction φ <;> simp [*]

/-- Embed a `LukDeltaFormula V` into `Luk2Formula V` (sending `~` to `.sim`). -/
def ofLukDelta : LukDeltaFormula V → Luk2Formula V
  | .var v => .var v | .imp α β => .imp (ofLukDelta α) (ofLukDelta β)
  | .neg α => .sim (ofLukDelta α) | .delta α => .delta (ofLukDelta α)

@[simp, grind =] lemma ofLukDelta_var (v : V) :
    ofLukDelta (.var v : LukDeltaFormula V) = .var v := rfl
@[simp, grind =] lemma ofLukDelta_imp (α β : LukDeltaFormula V) :
    ofLukDelta (.imp α β) = .imp (ofLukDelta α) (ofLukDelta β) := rfl
@[simp, grind =] lemma ofLukDelta_neg (α : LukDeltaFormula V) :
    ofLukDelta (.neg α) = .sim (ofLukDelta α) := rfl
@[simp, grind =] lemma ofLukDelta_delta (α : LukDeltaFormula V) :
    ofLukDelta (.delta α) = .delta (ofLukDelta α) := rfl

end Luk2Formula

/-- Twisted-bilattice evaluation of `Luk2Formula V` in
`ProductBilattice unitInterval unitInterval`. -/
noncomputable def evalLuk2 {V : Type*}
    (v : V → ProductBilattice unitInterval unitInterval) :
    Luk2Formula V → ProductBilattice unitInterval unitInterval
  | .var x => v x
  | .imp α β =>
    ⟨MVAlgebra.mvImp (evalLuk2 v α).fst (evalLuk2 v β).fst,
      MVAlgebra.mvSub (evalLuk2 v β).snd (evalLuk2 v α).snd⟩
  | .sim α => ⟨MVAlgebra.mvNeg (evalLuk2 v α).fst, MVAlgebra.mvNeg (evalLuk2 v α).snd⟩
  | .delta α =>
    ⟨lukDelta (evalLuk2 v α).fst,
      MVAlgebra.mvNeg (lukDelta (MVAlgebra.mvNeg (evalLuk2 v α).snd))⟩
  | .neg α => ⟨(evalLuk2 v α).snd, (evalLuk2 v α).fst⟩

section EvalLuk2API
variable {V W : Type*} (v : V → ProductBilattice unitInterval unitInterval)

@[simp, grind =] lemma evalLuk2_var (x : V) : evalLuk2 v (.var x) = v x := rfl
@[simp, grind =] lemma evalLuk2_imp (α β : Luk2Formula V) :
    evalLuk2 v (.imp α β) =
      ⟨MVAlgebra.mvImp (evalLuk2 v α).fst (evalLuk2 v β).fst,
        MVAlgebra.mvSub (evalLuk2 v β).snd (evalLuk2 v α).snd⟩ := rfl
@[simp, grind =] lemma evalLuk2_sim (α : Luk2Formula V) :
    evalLuk2 v (.sim α) =
      ⟨MVAlgebra.mvNeg (evalLuk2 v α).fst, MVAlgebra.mvNeg (evalLuk2 v α).snd⟩ := rfl
@[simp, grind =] lemma evalLuk2_delta (α : Luk2Formula V) :
    evalLuk2 v (.delta α) =
      ⟨lukDelta (evalLuk2 v α).fst,
        MVAlgebra.mvNeg (lukDelta (MVAlgebra.mvNeg (evalLuk2 v α).snd))⟩ := rfl
@[simp, grind =] lemma evalLuk2_neg (α : Luk2Formula V) :
    evalLuk2 v (.neg α) = ⟨(evalLuk2 v α).snd, (evalLuk2 v α).fst⟩ := rfl
@[simp, grind =] lemma evalLuk2_conflation (α : Luk2Formula V) :
    evalLuk2 v α.conflation =
      ⟨MVAlgebra.mvNeg (evalLuk2 v α).snd, MVAlgebra.mvNeg (evalLuk2 v α).fst⟩ := rfl

@[simp, grind =] lemma evalLuk2_or (α β : Luk2Formula V) :
    evalLuk2 v (α.or β) = evalLuk2 v α ⊔ evalLuk2 v β := by
  rw [Luk2Formula.or_def, evalLuk2_imp, evalLuk2_imp]
  ext <;> dsimp only [ProductBilattice.fst_sup, ProductBilattice.snd_sup]
  · rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, ← MVAlgebra.mvSup_def, mvSup_eq_sup_unitInterval]
  · rw [MVAlgebra.mvSub_def, MVAlgebra.mvNeg_mvSub, ← MVAlgebra.mvInf_eq_mvMul_mvImp,
      mvInf_eq_inf_unitInterval, inf_comm]
@[simp, grind =] lemma evalLuk2_oplus (α β : Luk2Formula V) :
    evalLuk2 v (α.oplus β) =
      ⟨MVAlgebra.mvAdd (evalLuk2 v α).fst (evalLuk2 v β).fst,
        MVAlgebra.mvMul (evalLuk2 v α).snd (evalLuk2 v β).snd⟩ := by
  rw [Luk2Formula.oplus_def, evalLuk2_imp, evalLuk2_sim]
  ext <;> dsimp only
  · rw [MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg]
  · rw [MVAlgebra.mvSub_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvMul_comm]
@[simp, grind =] lemma evalLuk2_mul (α β : Luk2Formula V) :
    evalLuk2 v (α.mul β) =
      ⟨MVAlgebra.mvMul (evalLuk2 v α).fst (evalLuk2 v β).fst,
        MVAlgebra.mvAdd (evalLuk2 v α).snd (evalLuk2 v β).snd⟩ := by
  rw [Luk2Formula.mul_def, evalLuk2_sim, evalLuk2_imp, evalLuk2_sim]
  ext <;> dsimp only
  · rw [MVAlgebra.mvImp_def, ← MVAlgebra.mvMul_def]
  · rw [MVAlgebra.mvSub_def, MVAlgebra.mvNeg_mvMul, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg,
      MVAlgebra.mvAdd_comm]
@[simp, grind =] lemma evalLuk2_and (α β : Luk2Formula V) :
    evalLuk2 v (α.and β) = evalLuk2 v α ⊓ evalLuk2 v β := by
  rw [Luk2Formula.and_def, evalLuk2_mul, evalLuk2_imp]
  ext <;> dsimp only [ProductBilattice.fst_inf, ProductBilattice.snd_inf]
  · rw [MVAlgebra.mvMul_comm, ← MVAlgebra.mvInf_eq_mvMul_mvImp, mvInf_eq_inf_unitInterval]
  · rw [← MVAlgebra.mvSup_eq_mvSub_mvAdd, mvSup_eq_sup_unitInterval, sup_comm]
@[simp, grind =] lemma evalLuk2_ominus (α β : Luk2Formula V) :
    evalLuk2 v (α.ominus β) =
      ⟨MVAlgebra.mvSub (evalLuk2 v α).fst (evalLuk2 v β).fst,
        MVAlgebra.mvImp (evalLuk2 v β).snd (evalLuk2 v α).snd⟩ := by
  rw [Luk2Formula.ominus_def, evalLuk2_sim, evalLuk2_imp]
  ext <;> simp [MVAlgebra.mvNeg_mvImp, MVAlgebra.mvNeg_mvSub]
@[simp, grind =] lemma evalLuk2_triangletop (α : Luk2Formula V) :
    evalLuk2 v α.triangletop = if evalLuk2 v α = ⊤ then ⊤ else ⊥ := by
  rw [Luk2Formula.triangletop_def, evalLuk2_and, evalLuk2_sim, evalLuk2_neg, evalLuk2_delta]
  have htop : evalLuk2 v α = ⊤ ↔ (evalLuk2 v α).fst = 1 ∧ (evalLuk2 v α).snd = 0 := by
    rw [ProductBilattice.ext_iff, ProductBilattice.fst_top, ProductBilattice.snd_top]; rfl
  by_cases h : evalLuk2 v α = ⊤
  · simp only [h, ↓reduceIte, MVAlgebra.mvNeg_neg, ProductBilattice.mk_inf_mk]
    rw [ProductBilattice.ext_iff]
    constructor <;> simp [top_eq_one_unitInterval, bot_eq_zero_unitInterval,
      mvNeg_zero_unitInterval, mvNeg_one_unitInterval]
  · simp only [h, ↓reduceIte]
    rw [htop, not_and_or] at h
    rcases h with h1 | h2
    · rw [ProductBilattice.ext_iff]; constructor
      · simp [lukDelta_of_ne_one h1, bot_eq_zero_unitInterval]
      · apply Subtype.ext; simp [lukDelta_of_ne_one h1, sub_le_self 1 (lukDelta _).2.1]
    · have hne : MVAlgebra.mvNeg (evalLuk2 v α).snd ≠ 1 := fun hn ↦ h2 (mvNeg_eq_one_iff.mp hn)
      rw [ProductBilattice.ext_iff]; constructor
      · simp [lukDelta_of_ne_one hne, bot_eq_zero_unitInterval]
      · apply Subtype.ext; simp [lukDelta_of_ne_one hne, sub_le_self 1 (lukDelta _).2.1]
lemma evalLuk2_triangletop_eq_top_iff (α : Luk2Formula V) :
    evalLuk2 v α.triangletop = ⊤ ↔ evalLuk2 v α = ⊤ := by
  rw [evalLuk2_triangletop]
  by_cases h : evalLuk2 v α = ⊤
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    intro hbot; exact zero_ne_one (congrArg Subtype.val (congrArg ProductBilattice.fst hbot))
@[simp, grind =] lemma evalLuk2_map (f : V → W)
    (w : W → ProductBilattice unitInterval unitInterval) (φ : Luk2Formula V) :
    evalLuk2 w (φ.map f) = evalLuk2 (w ∘ f) φ := by induction φ <;> simp [*]
@[simp, grind =] lemma evalLuk2_bind (σ : V → Luk2Formula W)
    (w : W → ProductBilattice unitInterval unitInterval) (φ : Luk2Formula V) :
    evalLuk2 w (φ.bind σ) = evalLuk2 (fun x ↦ evalLuk2 w (σ x)) φ := by
  induction φ <;> simp [*]

end EvalLuk2API

/-- Axiom schemas shared by `Ł²` and `Ł²_{(1,1)^↑}(→, △)`. -/
inductive IsLuk2Axiom {V : Type*} : Luk2Formula V → Prop where
  | w (α β : Luk2Formula V) : IsLuk2Axiom (α.imp (β.imp α))
  | sf (α β γ : Luk2Formula V) : IsLuk2Axiom ((α.imp β).imp ((β.imp γ).imp (α.imp γ)))
  | waj (α β : Luk2Formula V) : IsLuk2Axiom (((α.imp β).imp β).imp ((β.imp α).imp α))
  | co (α β : Luk2Formula V) : IsLuk2Axiom ((β.sim.imp α.sim).imp (α.imp β))
  | delta1 (α : Luk2Formula V) : IsLuk2Axiom (α.delta.or α.delta.sim)
  | delta2 (α : Luk2Formula V) : IsLuk2Axiom (α.delta.imp α)
  | delta3 (α : Luk2Formula V) : IsLuk2Axiom (α.delta.imp α.delta.delta)
  | delta4 (α β : Luk2Formula V) : IsLuk2Axiom ((α.or β).delta.imp (α.delta.or β.delta))
  | delta5 (α β : Luk2Formula V) : IsLuk2Axiom ((α.imp β).delta.imp (α.delta.imp β.delta))
  | dnNeg_lr (α : Luk2Formula V) : IsLuk2Axiom (α.neg.neg.imp α)
  | dnNeg_rl (α : Luk2Formula V) : IsLuk2Axiom (α.imp α.neg.neg)
  | negSim_lr (α : Luk2Formula V) : IsLuk2Axiom (α.sim.neg.imp α.neg.sim)
  | negSim_rl (α : Luk2Formula V) : IsLuk2Axiom (α.neg.sim.imp α.sim.neg)
  | kSimNeg_lr (α β : Luk2Formula V) :
      IsLuk2Axiom ((α.neg.sim.imp β.neg.sim).imp (α.imp β).neg.sim)
  | kSimNeg_rl (α β : Luk2Formula V) :
      IsLuk2Axiom ((α.imp β).neg.sim.imp (α.neg.sim.imp β.neg.sim))
  | negDelta_lr (α : Luk2Formula V) : IsLuk2Axiom (α.delta.neg.imp α.neg.sim.delta.sim)
  | negDelta_rl (α : Luk2Formula V) : IsLuk2Axiom (α.neg.sim.delta.sim.imp α.delta.neg)

/-- Hilbert-style derivability `Γ ⊢_{Ł²} φ` for `(1, 0)`-designated Belnapian Łukasiewicz
logic (includes `(Conf)`). -/
inductive Luk2Deriv {V : Type*} (Γ : Set (Luk2Formula V)) : Luk2Formula V → Prop where
  | hyp {φ : Luk2Formula V} (h : φ ∈ Γ) : Luk2Deriv Γ φ
  | ax {φ : Luk2Formula V} (h : IsLuk2Axiom φ) : Luk2Deriv Γ φ
  | mp {α β : Luk2Formula V} (hα : Luk2Deriv Γ α) (hαβ : Luk2Deriv Γ (α.imp β)) :
      Luk2Deriv Γ β
  | nec {α : Luk2Formula V} (hα : Luk2Deriv Γ α) : Luk2Deriv Γ α.delta
  | conf {α : Luk2Formula V} (hα : Luk2Deriv Γ α) : Luk2Deriv Γ α.conflation

/-- Hilbert-style derivability `Γ ⊢_{Ł²_{(1,1)^↑}} φ` for `(1, 1)^↑`-designated Belnapian
Łukasiewicz logic (omits `(Conf)`). -/
inductive Luk2OneDeriv {V : Type*} (Γ : Set (Luk2Formula V)) : Luk2Formula V → Prop where
  | hyp {φ : Luk2Formula V} (h : φ ∈ Γ) : Luk2OneDeriv Γ φ
  | ax {φ : Luk2Formula V} (h : IsLuk2Axiom φ) : Luk2OneDeriv Γ φ
  | mp {α β : Luk2Formula V} (hα : Luk2OneDeriv Γ α) (hαβ : Luk2OneDeriv Γ (α.imp β)) :
      Luk2OneDeriv Γ β
  | nec {α : Luk2Formula V} (hα : Luk2OneDeriv Γ α) : Luk2OneDeriv Γ α.delta

/-- `(1, 0)`-designated semantic consequence `Γ ⊨_{Ł²} φ`. -/
def Luk2SemConseq {V : Type*} (Γ : Set (Luk2Formula V)) (φ : Luk2Formula V) : Prop :=
  ∀ v : V → ProductBilattice unitInterval unitInterval,
    (∀ γ ∈ Γ, evalLuk2 v γ = ⊤) → evalLuk2 v φ = ⊤

/-- `(1, 1)^↑`-designated semantic consequence `Γ ⊨_{Ł²_{(1,1)^↑}} φ`. -/
def Luk2OneSemConseq {V : Type*} (Γ : Set (Luk2Formula V)) (φ : Luk2Formula V) : Prop :=
  ∀ v : V → ProductBilattice unitInterval unitInterval,
    (∀ γ ∈ Γ, (evalLuk2 v γ).fst = 1) → (evalLuk2 v φ).fst = 1

@[simp, grind =] lemma luk2SemConseq_iff {V : Type*} (Γ : Set (Luk2Formula V))
    (φ : Luk2Formula V) : Luk2SemConseq Γ φ ↔
      ∀ v : V → ProductBilattice unitInterval unitInterval,
        (∀ γ ∈ Γ, evalLuk2 v γ = ⊤) → evalLuk2 v φ = ⊤ := Iff.rfl

@[simp, grind =] lemma luk2OneSemConseq_iff {V : Type*} (Γ : Set (Luk2Formula V))
    (φ : Luk2Formula V) : Luk2OneSemConseq Γ φ ↔
      ∀ v : V → ProductBilattice unitInterval unitInterval,
        (∀ γ ∈ Γ, (evalLuk2 v γ).fst = 1) → (evalLuk2 v φ).fst = 1 := Iff.rfl

section Luk2DerivAPI
variable {V W : Type*} {Γ Δ : Set (Luk2Formula V)}

theorem IsLuk2Axiom.bind (σ : V → Luk2Formula W) {φ : Luk2Formula V} (h : IsLuk2Axiom φ) :
    IsLuk2Axiom (φ.bind σ) := by
  cases h <;> simp only [Luk2Formula.bind_imp, Luk2Formula.bind_sim, Luk2Formula.bind_delta,
    Luk2Formula.bind_neg, Luk2Formula.or_def] <;> constructor

private def toDeltaTerm : Luk2Formula V → LukDeltaFormula (Luk2Formula V)
  | .var x => .var (.var x) | .imp α β => .imp (toDeltaTerm α) (toDeltaTerm β)
  | .sim α => .neg (toDeltaTerm α) | .delta α => .delta (toDeltaTerm α) | .neg α => .var (.neg α)

private lemma evalLukDelta_fst_toDeltaTerm (v : V → ProductBilattice unitInterval unitInterval)
    (φ : Luk2Formula V) :
    evalLukDelta (fun ψ ↦ (evalLuk2 v ψ).fst) (toDeltaTerm φ) = (evalLuk2 v φ).fst := by
  induction φ <;> simp [toDeltaTerm, *]

private lemma evalLukDelta_neg_snd_toDeltaTerm
    (v : V → ProductBilattice unitInterval unitInterval) (φ : Luk2Formula V) :
    evalLukDelta (fun ψ ↦ MVAlgebra.mvNeg (evalLuk2 v ψ).snd) (toDeltaTerm φ) =
      MVAlgebra.mvNeg (evalLuk2 v φ).snd := by
  induction φ with
  | var _ | neg _ => rfl
  | imp α β ih₁ ih₂ =>
    simp only [toDeltaTerm, evalLukDelta_imp, ih₁, ih₂, evalLuk2_imp]
    rw [MVAlgebra.mvNeg_mvSub, MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg,
      MVAlgebra.mvAdd_comm]
  | sim _ ih => simp [toDeltaTerm, ih]
  | delta _ ih => simp [toDeltaTerm, ih, MVAlgebra.mvNeg_neg]

/-- Every `IsLuk2Axiom` evaluates to `⊤ = (1, 0)` in
`ProductBilattice unitInterval unitInterval`. -/
theorem IsLuk2Axiom.evalLuk2_eq_top {φ : Luk2Formula V} (h : IsLuk2Axiom φ)
    (v : V → ProductBilattice unitInterval unitInterval) : evalLuk2 v φ = ⊤ := by
  have of_delta : ∀ {ψ : LukDeltaFormula (Luk2Formula V)},
      IsLukDeltaAxiom ψ → ∀ a : Luk2Formula V, ψ = toDeltaTerm a → evalLuk2 v a = ⊤ := by
    intro ψ hψ a ha
    have h1 := hψ.evalLukDelta_eq_one (fun b ↦ (evalLuk2 v b).fst)
    have h2 := hψ.evalLukDelta_eq_one (fun b ↦ MVAlgebra.mvNeg (evalLuk2 v b).snd)
    rw [ha, evalLukDelta_fst_toDeltaTerm] at h1
    rw [ha, evalLukDelta_neg_snd_toDeltaTerm] at h2
    exact ProductBilattice.ext h1 (mvNeg_eq_one_iff.mp h2)
  have himp_eq : ∀ {a b : Luk2Formula V},
      evalLuk2 v a = evalLuk2 v b → evalLuk2 v (a.imp b) = ⊤ := fun heq ↦ by
    ext <;> simp [heq]
  cases h with
  | w α β => exact of_delta (.w (toDeltaTerm α) (toDeltaTerm β)) _ rfl
  | sf α β γ => exact of_delta (.sf (toDeltaTerm α) (toDeltaTerm β) (toDeltaTerm γ)) _ rfl
  | waj α β => exact of_delta (.waj (toDeltaTerm α) (toDeltaTerm β)) _ rfl
  | co α β => exact of_delta (.co (toDeltaTerm α) (toDeltaTerm β)) _ rfl
  | delta1 α => exact of_delta (.delta1 (toDeltaTerm α)) _ rfl
  | delta2 α => exact of_delta (.delta2 (toDeltaTerm α)) _ rfl
  | delta3 α => exact of_delta (.delta3 (toDeltaTerm α)) _ rfl
  | delta4 α β => exact of_delta (.delta4 (toDeltaTerm α) (toDeltaTerm β)) _ rfl
  | delta5 α β => exact of_delta (.delta5 (toDeltaTerm α) (toDeltaTerm β)) _ rfl
  | dnNeg_lr α | dnNeg_rl α | negSim_lr α | negSim_rl α => exact himp_eq (by ext <;> rfl)
  | kSimNeg_lr α β | kSimNeg_rl α β =>
    exact himp_eq (by
      ext
      · simp [coe_mvImp_unitInterval, add_comm]
      · simp [MVAlgebra.mvSub_mvNeg, MVAlgebra.mvNeg_mvImp])
  | negDelta_lr α | negDelta_rl α => exact himp_eq (by ext <;> simp [MVAlgebra.mvNeg_neg])

theorem Luk2Deriv.mono (hsub : Γ ⊆ Δ) {φ : Luk2Formula V} (h : Luk2Deriv Γ φ) :
    Luk2Deriv Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | ax ha => exact .ax ha | mp _ _ i₁ i₂ => exact .mp i₁ i₂
  | nec _ ih => exact .nec ih | conf _ ih => exact .conf ih
theorem Luk2Deriv.cut (hΔ : ∀ ψ ∈ Δ, Luk2Deriv Γ ψ) {φ : Luk2Formula V}
    (h : Luk2Deriv Δ φ) : Luk2Deriv Γ φ := by
  induction h with
  | hyp hm => exact hΔ _ hm | ax ha => exact .ax ha | mp _ _ i₁ i₂ => exact .mp i₁ i₂
  | nec _ ih => exact .nec ih | conf _ ih => exact .conf ih
theorem Luk2Deriv.bind (σ : V → Luk2Formula W) {φ : Luk2Formula V} (h : Luk2Deriv Γ φ) :
    Luk2Deriv (Luk2Formula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩ | ax ha => exact .ax (ha.bind σ)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih | conf _ ih => exact .conf ih
theorem Luk2Deriv.map (f : V → W) {φ : Luk2Formula V} (h : Luk2Deriv Γ φ) :
    Luk2Deriv (Luk2Formula.map f '' Γ) (φ.map f) := by
  have heq : Luk2Formula.map f '' Γ = Luk2Formula.bind (.var ∘ f) '' Γ := by
    ext ψ; simp [Luk2Formula.map_eq_bind]
  rw [heq, Luk2Formula.map_eq_bind]; exact h.bind (.var ∘ f)

theorem Luk2OneDeriv.mono (hsub : Γ ⊆ Δ) {φ : Luk2Formula V} (h : Luk2OneDeriv Γ φ) :
    Luk2OneDeriv Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | ax ha => exact .ax ha
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih
theorem Luk2OneDeriv.cut (hΔ : ∀ ψ ∈ Δ, Luk2OneDeriv Γ ψ) {φ : Luk2Formula V}
    (h : Luk2OneDeriv Δ φ) : Luk2OneDeriv Γ φ := by
  induction h with
  | hyp hm => exact hΔ _ hm | ax ha => exact .ax ha
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih
theorem Luk2OneDeriv.bind (σ : V → Luk2Formula W) {φ : Luk2Formula V} (h : Luk2OneDeriv Γ φ) :
    Luk2OneDeriv (Luk2Formula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩ | ax ha => exact .ax (ha.bind σ)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih
theorem Luk2OneDeriv.map (f : V → W) {φ : Luk2Formula V} (h : Luk2OneDeriv Γ φ) :
    Luk2OneDeriv (Luk2Formula.map f '' Γ) (φ.map f) := by
  have heq : Luk2Formula.map f '' Γ = Luk2Formula.bind (.var ∘ f) '' Γ := by
    ext ψ; simp [Luk2Formula.map_eq_bind]
  rw [heq, Luk2Formula.map_eq_bind]; exact h.bind (.var ∘ f)

/-- Every `Luk2OneDeriv` derivation is also a `Luk2Deriv` derivation. -/
theorem Luk2OneDeriv.toLuk2Deriv {φ : Luk2Formula V} (h : Luk2OneDeriv Γ φ) : Luk2Deriv Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm | ax ha => exact .ax ha
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | nec _ ih => exact .nec ih

/-- Lift a `LukDeltaDeriv` derivation along `σ : W → Luk2Formula V`. -/
def substDeltaToLuk2 (σ : W → Luk2Formula V) : LukDeltaFormula W → Luk2Formula V
  | .var x => σ x | .imp α β => .imp (substDeltaToLuk2 σ α) (substDeltaToLuk2 σ β)
  | .neg α => .sim (substDeltaToLuk2 σ α) | .delta α => .delta (substDeltaToLuk2 σ α)

theorem LukDeltaDeriv.subst_toLuk2One {Γ₀ : Set (LukDeltaFormula W)} (σ : W → Luk2Formula V)
    {φ : LukDeltaFormula W} (h : LukDeltaDeriv Γ₀ φ)
    (hΓ : ∀ γ ∈ Γ₀, Luk2OneDeriv Γ (substDeltaToLuk2 σ γ)) :
    Luk2OneDeriv Γ (substDeltaToLuk2 σ φ) := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | ax ha => cases ha <;> simp only [substDeltaToLuk2, LukDeltaFormula.or_def] <;> exact .ax (by
      first | exact .w _ _ | exact .sf _ _ _ | exact .waj _ _ | exact .co _ _ |
        exact .delta1 _ | exact .delta2 _ | exact .delta3 _ | exact .delta4 _ _ | exact .delta5 _ _)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂
  | nec _ ih => exact .nec ih

private lemma prod_eq_top_iff {x : ProductBilattice unitInterval unitInterval} :
    x = ⊤ ↔ x.fst = 1 ∧ x.snd = 0 := by
  rw [ProductBilattice.ext_iff, ProductBilattice.fst_top, ProductBilattice.snd_top]; rfl

/-- Soundness of `Luk2Deriv` with respect to `(1, 0)`-designated semantics `Luk2SemConseq`. -/
theorem Luk2Deriv.sound {φ : Luk2Formula V} (h : Luk2Deriv Γ φ) : Luk2SemConseq Γ φ := by
  intro v hv
  induction h with
  | hyp hmem => exact hv _ hmem
  | ax hax => exact hax.evalLuk2_eq_top v
  | mp _ _ ih₁ ih₂ =>
    rw [evalLuk2_imp, prod_eq_top_iff] at ih₂; rw [prod_eq_top_iff] at ih₁
    rw [ih₁.1, mvImp_eq_one_iff_le] at ih₂; rw [ih₁.2, mvSub_eq_zero_iff_le] at ih₂
    exact prod_eq_top_iff.mpr ⟨le_antisymm (unitInterval_le_one _) ih₂.1,
      le_antisymm ih₂.2 (unitInterval_nonneg _)⟩
  | nec _ ih =>
    rw [prod_eq_top_iff] at ih
    ext <;> simp [ih.1, ih.2, mvNeg_zero_unitInterval, top_eq_one_unitInterval,
      bot_eq_zero_unitInterval]
  | conf _ ih => rw [prod_eq_top_iff] at ih; ext <;> simp [ih.1, ih.2]

/-- Soundness of `Luk2OneDeriv` with respect to `(1, 1)^↑`-designated semantics
`Luk2OneSemConseq`. -/
theorem Luk2OneDeriv.sound {φ : Luk2Formula V} (h : Luk2OneDeriv Γ φ) : Luk2OneSemConseq Γ φ := by
  intro v hv
  induction h with
  | hyp hmem => exact hv _ hmem
  | ax hax => exact congrArg ProductBilattice.fst (hax.evalLuk2_eq_top v)
  | mp _ _ ih₁ ih₂ =>
    rw [evalLuk2_imp, ih₁, mvImp_eq_one_iff_le] at ih₂
    exact le_antisymm (unitInterval_le_one _) ih₂
  | nec _ ih => rw [evalLuk2_delta, ih, lukDelta_one]

end Luk2DerivAPI
end Luk2Logic

/-! ### Section 4: Nelson-Style Paraconsistent Łukasiewicz Logic `NŁ` -/

section NLukLogic

/-- Propositional formulas of Nelson-style Łukasiewicz logic `NŁ` over `V`. -/
inductive NLukFormula (V : Type*) : Type _ where
  /-- Atomic propositional variable. -/
  | var (v : V) : NLukFormula V
  /-- Twisted lattice conjunction `α ∧ β`. -/
  | and (α β : NLukFormula V) : NLukFormula V
  /-- Nelson weak implication `α →△ β`. -/
  | wimp (α β : NLukFormula V) : NLukFormula V
  /-- Classical truth-negation `~α`. -/
  | sim (α : NLukFormula V) : NLukFormula V
  /-- Paraconsistent De Morgan negation `¬α`. -/
  | neg (α : NLukFormula V) : NLukFormula V
  deriving DecidableEq

namespace NLukFormula
variable {V W U : Type*}

/-- Strong Łukasiewicz conjunction `α & β := ~(α →△ ~β)`. -/
def mul (α β : NLukFormula V) : NLukFormula V := (α.wimp β.sim).sim
lemma mul_def (α β : NLukFormula V) : mul α β = (α.wimp β.sim).sim := rfl
/-- Strong implication `α ⇒ β := (α →△ β) ∧ (¬β →△ ¬α)`. -/
def strongImp (α β : NLukFormula V) : NLukFormula V := (α.wimp β).and (β.neg.wimp α.neg)
lemma strongImp_def (α β : NLukFormula V) :
    strongImp α β = (α.wimp β).and (β.neg.wimp α.neg) := rfl
/-- Weak equivalence `α ↔△ β := (α →△ β) ∧ (β →△ α)`. -/
def wiff (α β : NLukFormula V) : NLukFormula V := (α.wimp β).and (β.wimp α)
lemma wiff_def (α β : NLukFormula V) : wiff α β = (α.wimp β).and (β.wimp α) := rfl
/-- Strong (congruential) equivalence `α ⇔ β := (α ↔△ β) ∧ (¬α ↔△ ¬β)`. -/
def strongIff (α β : NLukFormula V) : NLukFormula V := (α.wiff β).and (α.neg.wiff β.neg)
lemma strongIff_def (α β : NLukFormula V) :
    strongIff α β = (α.wiff β).and (α.neg.wiff β.neg) := rfl
/-- Strong disjunction `α ⊕ β := ~α →△ β`. -/
def oplus (α β : NLukFormula V) : NLukFormula V := α.sim.wimp β
lemma oplus_def (α β : NLukFormula V) : oplus α β = α.sim.wimp β := rfl
/-- Truncated difference `α ⊖ β := ~(α →△ β)`. -/
def ominus (α β : NLukFormula V) : NLukFormula V := (α.wimp β).sim
lemma ominus_def (α β : NLukFormula V) : ominus α β = (α.wimp β).sim := rfl
/-- De Morgan lattice disjunction `α ∨ β := ¬(¬α ∧ ¬β)`. -/
def or (α β : NLukFormula V) : NLukFormula V := (α.neg.and β.neg).neg
lemma or_def (α β : NLukFormula V) : or α β = (α.neg.and β.neg).neg := rfl

instance instNontrivial [Nonempty V] : Nontrivial (NLukFormula V) :=
  let v := Classical.arbitrary V; ⟨⟨var v, (var v).sim, nofun⟩⟩

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) : NLukFormula V → NLukFormula W
  | .var v => .var (f v) | .and α β => .and (map f α) (map f β)
  | .wimp α β => .wimp (map f α) (map f β) | .sim α => .sim (map f α) | .neg α => .neg (map f α)

@[simp, grind =] lemma map_var (f : V → W) (v : V) : map f (.var v) = .var (f v) := rfl
@[simp, grind =] lemma map_and (f : V → W) (α β : NLukFormula V) :
    map f (.and α β) = .and (map f α) (map f β) := rfl
@[simp, grind =] lemma map_wimp (f : V → W) (α β : NLukFormula V) :
    map f (.wimp α β) = .wimp (map f α) (map f β) := rfl
@[simp, grind =] lemma map_sim (f : V → W) (α : NLukFormula V) :
    map f (.sim α) = .sim (map f α) := rfl
@[simp, grind =] lemma map_neg (f : V → W) (α : NLukFormula V) :
    map f (.neg α) = .neg (map f α) := rfl
@[simp, grind =] lemma map_id (φ : NLukFormula V) : map _root_.id φ = φ := by
  induction φ <;> simp [*]
@[simp, grind =] lemma map_comp (g : W → U) (f : V → W) (φ : NLukFormula V) :
    map (g ∘ f) φ = map g (map f φ) := by induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : V → NLukFormula W`. -/
def bind (σ : V → NLukFormula W) : NLukFormula V → NLukFormula W
  | .var v => σ v | .and α β => .and (bind σ α) (bind σ β)
  | .wimp α β => .wimp (bind σ α) (bind σ β)
  | .sim α => .sim (bind σ α) | .neg α => .neg (bind σ α)

@[simp, grind =] lemma bind_var (σ : V → NLukFormula W) (v : V) : bind σ (.var v) = σ v := rfl
@[simp, grind =] lemma bind_and (σ : V → NLukFormula W) (α β : NLukFormula V) :
    bind σ (.and α β) = .and (bind σ α) (bind σ β) := rfl
@[simp, grind =] lemma bind_wimp (σ : V → NLukFormula W) (α β : NLukFormula V) :
    bind σ (.wimp α β) = .wimp (bind σ α) (bind σ β) := rfl
@[simp, grind =] lemma bind_sim (σ : V → NLukFormula W) (α : NLukFormula V) :
    bind σ (.sim α) = .sim (bind σ α) := rfl
@[simp, grind =] lemma bind_neg (σ : V → NLukFormula W) (α : NLukFormula V) :
    bind σ (.neg α) = .neg (bind σ α) := rfl
lemma map_eq_bind (f : V → W) (φ : NLukFormula V) : map f φ = bind (.var ∘ f) φ := by
  induction φ <;> simp [*]

end NLukFormula

/-- Twisted-bilattice evaluation of `NLukFormula V` in
`ProductBilattice unitInterval unitInterval`. -/
noncomputable def evalNLuk {V : Type*}
    (v : V → ProductBilattice unitInterval unitInterval) :
    NLukFormula V → ProductBilattice unitInterval unitInterval
  | .var x => v x
  | .and α β => evalNLuk v α ⊓ evalNLuk v β
  | .wimp α β =>
    ⟨MVAlgebra.mvImp (evalNLuk v α).fst (evalNLuk v β).fst,
      MVAlgebra.mvMul (evalNLuk v α).fst (evalNLuk v β).snd⟩
  | .sim α => ⟨MVAlgebra.mvNeg (evalNLuk v α).fst, (evalNLuk v α).fst⟩
  | .neg α => ⟨(evalNLuk v α).snd, (evalNLuk v α).fst⟩

section EvalNLukAPI
variable {V W : Type*} (v : V → ProductBilattice unitInterval unitInterval)

@[simp, grind =] lemma evalNLuk_var (x : V) : evalNLuk v (.var x) = v x := rfl
@[simp, grind =] lemma evalNLuk_and (α β : NLukFormula V) :
    evalNLuk v (.and α β) = evalNLuk v α ⊓ evalNLuk v β := rfl
@[simp, grind =] lemma evalNLuk_wimp (α β : NLukFormula V) :
    evalNLuk v (.wimp α β) =
      ⟨MVAlgebra.mvImp (evalNLuk v α).fst (evalNLuk v β).fst,
        MVAlgebra.mvMul (evalNLuk v α).fst (evalNLuk v β).snd⟩ := rfl
@[simp, grind =] lemma evalNLuk_sim (α : NLukFormula V) :
    evalNLuk v (.sim α) = ⟨MVAlgebra.mvNeg (evalNLuk v α).fst, (evalNLuk v α).fst⟩ := rfl
@[simp, grind =] lemma evalNLuk_neg (α : NLukFormula V) :
    evalNLuk v (.neg α) = ⟨(evalNLuk v α).snd, (evalNLuk v α).fst⟩ := rfl
@[simp, grind =] lemma evalNLuk_or (α β : NLukFormula V) :
    evalNLuk v (α.or β) = evalNLuk v α ⊔ evalNLuk v β := by
  rw [NLukFormula.or_def, evalNLuk_neg, evalNLuk_and, evalNLuk_neg, evalNLuk_neg]; ext <;> simp
@[simp, grind =] lemma evalNLuk_mul (α β : NLukFormula V) :
    evalNLuk v (α.mul β) =
      ⟨MVAlgebra.mvMul (evalNLuk v α).fst (evalNLuk v β).fst,
        MVAlgebra.mvImp (evalNLuk v α).fst (MVAlgebra.mvNeg (evalNLuk v β).fst)⟩ := by
  rw [NLukFormula.mul_def, evalNLuk_sim, evalNLuk_wimp, evalNLuk_sim]
  ext <;> dsimp only; rw [MVAlgebra.mvImp_def, ← MVAlgebra.mvMul_def]
@[simp, grind =] lemma evalNLuk_oplus (α β : NLukFormula V) :
    evalNLuk v (α.oplus β) =
      ⟨MVAlgebra.mvAdd (evalNLuk v α).fst (evalNLuk v β).fst,
        MVAlgebra.mvMul (MVAlgebra.mvNeg (evalNLuk v α).fst) (evalNLuk v β).snd⟩ := by
  rw [NLukFormula.oplus_def, evalNLuk_wimp, evalNLuk_sim]
  ext <;> simp [MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg]
@[simp, grind =] lemma evalNLuk_ominus (α β : NLukFormula V) :
    evalNLuk v (α.ominus β) =
      ⟨MVAlgebra.mvSub (evalNLuk v α).fst (evalNLuk v β).fst,
        MVAlgebra.mvImp (evalNLuk v α).fst (evalNLuk v β).fst⟩ := by
  rw [NLukFormula.ominus_def, evalNLuk_sim, evalNLuk_wimp]; ext <;> simp [MVAlgebra.mvNeg_mvImp]
@[simp, grind =] lemma evalNLuk_map (f : V → W)
    (w : W → ProductBilattice unitInterval unitInterval) (φ : NLukFormula V) :
    evalNLuk w (φ.map f) = evalNLuk (w ∘ f) φ := by induction φ <;> simp [*]
@[simp, grind =] lemma evalNLuk_bind (σ : V → NLukFormula W)
    (w : W → ProductBilattice unitInterval unitInterval) (φ : NLukFormula V) :
    evalNLuk w (φ.bind σ) = evalNLuk (fun x ↦ evalNLuk w (σ x)) φ := by
  induction φ <;> simp [*]

end EvalNLukAPI

/-- Axiom schemas of Nelson-style Łukasiewicz logic `NŁ`. -/
inductive IsNLukAxiom {V : Type*} : NLukFormula V → Prop where
  | w (α β : NLukFormula V) : IsNLukAxiom (α.wimp (β.wimp α))
  | sf (α β γ : NLukFormula V) : IsNLukAxiom ((α.wimp β).wimp ((β.wimp γ).wimp (α.wimp γ)))
  | waj (α β : NLukFormula V) : IsNLukAxiom (((α.wimp β).wimp β).wimp ((β.wimp α).wimp α))
  | co (α β : NLukFormula V) : IsNLukAxiom ((β.sim.wimp α.sim).wimp (α.wimp β))
  | or_lr (α β : NLukFormula V) : IsNLukAxiom (((α.wimp β).wimp β).wimp (α.or β))
  | or_rl (α β : NLukFormula V) : IsNLukAxiom ((α.or β).wimp ((α.wimp β).wimp β))
  | and_lr (α β : NLukFormula V) : IsNLukAxiom ((α.and β).wimp ((α.wimp β).mul α))
  | and_rl (α β : NLukFormula V) : IsNLukAxiom (((α.wimp β).mul α).wimp (α.and β))
  | dnNeg_lr (α : NLukFormula V) : IsNLukAxiom (α.neg.neg.wimp α)
  | dnNeg_rl (α : NLukFormula V) : IsNLukAxiom (α.wimp α.neg.neg)
  | negAnd_lr (α β : NLukFormula V) : IsNLukAxiom ((α.and β).neg.wimp (α.neg.or β.neg))
  | negAnd_rl (α β : NLukFormula V) : IsNLukAxiom ((α.neg.or β.neg).wimp (α.and β).neg)
  | negAndNeg_lr (α β : NLukFormula V) :
      IsNLukAxiom ((α.and β).neg.neg.wimp (α.neg.or β.neg).neg)
  | negAndNeg_rl (α β : NLukFormula V) :
      IsNLukAxiom ((α.neg.or β.neg).neg.wimp (α.and β).neg.neg)
  | negOr_lr (α β : NLukFormula V) : IsNLukAxiom ((α.or β).neg.wimp (α.neg.and β.neg))
  | negOr_rl (α β : NLukFormula V) : IsNLukAxiom ((α.neg.and β.neg).wimp (α.or β).neg)
  | negOrNeg_lr (α β : NLukFormula V) :
      IsNLukAxiom ((α.or β).neg.neg.wimp (α.neg.and β.neg).neg)
  | negOrNeg_rl (α β : NLukFormula V) :
      IsNLukAxiom ((α.neg.and β.neg).neg.wimp (α.or β).neg.neg)
  | negWimp_lr (α β : NLukFormula V) : IsNLukAxiom ((α.wimp β).neg.wimp (α.mul β.neg))
  | negWimp_rl (α β : NLukFormula V) : IsNLukAxiom ((α.mul β.neg).wimp (α.wimp β).neg)
  | negSim_lr (α : NLukFormula V) : IsNLukAxiom (α.sim.neg.wimp α)
  | negSim_rl (α : NLukFormula V) : IsNLukAxiom (α.wimp α.sim.neg)

/-- Hilbert-style derivability `Γ ⊢_{NŁ} φ` for Nelson-style Łukasiewicz logic. -/
inductive NLukDeriv {V : Type*} (Γ : Set (NLukFormula V)) : NLukFormula V → Prop where
  | hyp {φ : NLukFormula V} (h : φ ∈ Γ) : NLukDeriv Γ φ
  | ax {φ : NLukFormula V} (h : IsNLukAxiom φ) : NLukDeriv Γ φ
  | mp {α β : NLukFormula V} (hα : NLukDeriv Γ α) (hαβ : NLukDeriv Γ (α.wimp β)) :
      NLukDeriv Γ β

/-- `(1, 1)^↑`-designated semantic consequence `Γ ⊨_{NŁ} φ`. -/
def NLukSemConseq {V : Type*} (Γ : Set (NLukFormula V)) (φ : NLukFormula V) : Prop :=
  ∀ v : V → ProductBilattice unitInterval unitInterval,
    (∀ γ ∈ Γ, (evalNLuk v γ).fst = 1) → (evalNLuk v φ).fst = 1

@[simp, grind =] lemma nlukSemConseq_iff {V : Type*} (Γ : Set (NLukFormula V))
    (φ : NLukFormula V) : NLukSemConseq Γ φ ↔
      ∀ v : V → ProductBilattice unitInterval unitInterval,
        (∀ γ ∈ Γ, (evalNLuk v γ).fst = 1) → (evalNLuk v φ).fst = 1 := Iff.rfl

section NLukDerivAPI
variable {V W : Type*} {Γ Δ : Set (NLukFormula V)}

theorem IsNLukAxiom.bind (σ : V → NLukFormula W) {φ : NLukFormula V} (h : IsNLukAxiom φ) :
    IsNLukAxiom (φ.bind σ) := by
  cases h with
  | w _ _ => exact .w _ _ | sf _ _ _ => exact .sf _ _ _ | waj _ _ => exact .waj _ _
  | co _ _ => exact .co _ _ | or_lr _ _ => exact .or_lr _ _ | or_rl _ _ => exact .or_rl _ _
  | and_lr _ _ => exact .and_lr _ _ | and_rl _ _ => exact .and_rl _ _
  | dnNeg_lr _ => exact .dnNeg_lr _ | dnNeg_rl _ => exact .dnNeg_rl _
  | negAnd_lr _ _ => exact .negAnd_lr _ _ | negAnd_rl _ _ => exact .negAnd_rl _ _
  | negAndNeg_lr _ _ => exact .negAndNeg_lr _ _ | negAndNeg_rl _ _ => exact .negAndNeg_rl _ _
  | negOr_lr _ _ => exact .negOr_lr _ _ | negOr_rl _ _ => exact .negOr_rl _ _
  | negOrNeg_lr _ _ => exact .negOrNeg_lr _ _ | negOrNeg_rl _ _ => exact .negOrNeg_rl _ _
  | negWimp_lr _ _ => exact .negWimp_lr _ _ | negWimp_rl _ _ => exact .negWimp_rl _ _
  | negSim_lr _ => exact .negSim_lr _ | negSim_rl _ => exact .negSim_rl _

private def toLukTerm : NLukFormula V → LukFormula (NLukFormula V)
  | .var x => .var (.var x) | .wimp α β => .imp (toLukTerm α) (toLukTerm β)
  | .sim α => .neg (toLukTerm α) | .and α β => .var (.and α β) | .neg α => .var (.neg α)

private lemma evalLuk_toLukTerm (v : V → ProductBilattice unitInterval unitInterval)
    (φ : NLukFormula V) :
    evalLuk (fun ψ ↦ (evalNLuk v ψ).fst) (toLukTerm φ) = (evalNLuk v φ).fst := by
  induction φ <;> simp [toLukTerm, *]

theorem IsNLukAxiom.evalNLuk_fst_eq_one {φ : NLukFormula V} (h : IsNLukAxiom φ)
    (v : V → ProductBilattice unitInterval unitInterval) : (evalNLuk v φ).fst = 1 := by
  have of_luk : ∀ {ψ : LukFormula (NLukFormula V)},
      LukDeriv ∅ ψ → ∀ a : NLukFormula V, ψ = toLukTerm a → (evalNLuk v a).fst = 1 := by
    intro ψ hψ a ha
    have hs := hψ.sound (fun b ↦ (evalNLuk v b).fst) fun _ hm ↦ False.elim hm
    rwa [ha, evalLuk_toLukTerm] at hs
  have hfst_eq : ∀ {a b : NLukFormula V},
      (evalNLuk v a).fst = (evalNLuk v b).fst → (evalNLuk v (a.wimp b)).fst = 1 := by
    intro a b heq; simp [heq, mvOne_eq_one_unitInterval]
  cases h with
  | w α β => exact of_luk (.w (toLukTerm α) (toLukTerm β)) _ rfl
  | sf α β γ => exact of_luk (.sf (toLukTerm α) (toLukTerm β) (toLukTerm γ)) _ rfl
  | waj α β => exact of_luk (.waj (toLukTerm α) (toLukTerm β)) _ rfl
  | co α β => exact of_luk (.co (toLukTerm α) (toLukTerm β)) _ rfl
  | or_lr α β | or_rl α β =>
    exact hfst_eq (by
      simp only [evalNLuk_wimp, evalNLuk_or, ProductBilattice.fst_sup]
      rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, ← MVAlgebra.mvSup_def,
        mvSup_eq_sup_unitInterval])
  | and_lr α β | and_rl α β =>
    exact hfst_eq (by
      simp only [evalNLuk_and, evalNLuk_mul, evalNLuk_wimp, ProductBilattice.fst_inf]
      rw [MVAlgebra.mvMul_comm, ← MVAlgebra.mvInf_eq_mvMul_mvImp, mvInf_eq_inf_unitInterval])
  | dnNeg_lr _ | dnNeg_rl _ | negSim_lr _ | negSim_rl _ => exact hfst_eq rfl
  | negAnd_lr _ _ | negAnd_rl _ _ | negAndNeg_lr _ _ | negAndNeg_rl _ _ => exact hfst_eq (by simp)
  | negOr_lr _ _ | negOr_rl _ _ | negOrNeg_lr _ _ | negOrNeg_rl _ _ => exact hfst_eq (by simp)
  | negWimp_lr _ _ | negWimp_rl _ _ => exact hfst_eq (by simp)

theorem NLukDeriv.mono (hsub : Γ ⊆ Δ) {φ : NLukFormula V} (h : NLukDeriv Γ φ) :
    NLukDeriv Δ φ := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | ax ha => exact .ax ha | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem NLukDeriv.cut (hΔ : ∀ ψ ∈ Δ, NLukDeriv Γ ψ) {φ : NLukFormula V}
    (h : NLukDeriv Δ φ) : NLukDeriv Γ φ := by
  induction h with
  | hyp hm => exact hΔ _ hm | ax ha => exact .ax ha | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem NLukDeriv.bind (σ : V → NLukFormula W) {φ : NLukFormula V} (h : NLukDeriv Γ φ) :
    NLukDeriv (NLukFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩ | ax ha => exact .ax (ha.bind σ)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

theorem NLukDeriv.map (f : V → W) {φ : NLukFormula V} (h : NLukDeriv Γ φ) :
    NLukDeriv (NLukFormula.map f '' Γ) (φ.map f) := by
  have heq : NLukFormula.map f '' Γ = NLukFormula.bind (.var ∘ f) '' Γ := by
    ext ψ; simp [NLukFormula.map_eq_bind]
  rw [heq, NLukFormula.map_eq_bind]; exact h.bind (.var ∘ f)

/-- Lift a `LukDeriv` derivation along `σ : W → NLukFormula V`. -/
def substLukToNLuk (σ : W → NLukFormula V) : LukFormula W → NLukFormula V
  | .var x => σ x | .imp α β => .wimp (substLukToNLuk σ α) (substLukToNLuk σ β)
  | .neg α => .sim (substLukToNLuk σ α)

theorem LukDeriv.subst_toNLuk {Γ₀ : Set (LukFormula W)} (σ : W → NLukFormula V)
    {φ : LukFormula W} (h : LukDeriv Γ₀ φ)
    (hΓ : ∀ γ ∈ Γ₀, NLukDeriv Γ (substLukToNLuk σ γ)) :
    NLukDeriv Γ (substLukToNLuk σ φ) := by
  induction h with
  | hyp hm => exact hΓ _ hm | w _ _ => exact .ax (.w _ _) | sf _ _ _ => exact .ax (.sf _ _ _)
  | waj _ _ => exact .ax (.waj _ _) | co _ _ => exact .ax (.co _ _)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Soundness of `NLukDeriv` with respect to `(1, 1)^↑`-designated semantics `NLukSemConseq`. -/
theorem NLukDeriv.sound {φ : NLukFormula V} (h : NLukDeriv Γ φ) : NLukSemConseq Γ φ := by
  intro v hv
  induction h with
  | hyp hmem => exact hv _ hmem
  | ax hax => exact hax.evalNLuk_fst_eq_one v
  | mp _ _ ih₁ ih₂ =>
    rw [evalNLuk_wimp, ih₁, mvImp_eq_one_iff_le] at ih₂
    exact le_antisymm (unitInterval_le_one _) ih₂

end NLukDerivAPI
end NLukLogic
end Lukasiewicz
