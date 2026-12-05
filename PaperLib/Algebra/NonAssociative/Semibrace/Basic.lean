module

public import PaperLib.Algebra.YangBaxter.SkewBrace
public import PaperLib.GroupTheory.Semigroup.RightGroup.Constructions

/-!
# Left Cancellative Semibraces, Skew Brace Inclusion, and Right-Zero Semibraces

This module formalizes left cancellative semibraces (Catino, Colazzo, and Stefanelli), their
automatic upgrade to additive right groups, their left translation automorphism action and left
non-degenerate set-theoretic Yang--Baxter braid solutions (via `AddRightGroup.ConjSpindle` from
`PaperLib.GroupTheory.Semigroup.RightGroup.Constructions`), bidirectional characterizations of skew
left braces inside left cancellative semibraces, bundled homomorphisms and automorphism groups, and
right-zero semibraces on arbitrary groups.

## Main declarations

- `PaperLib.LeftCancelSemibrace`, `PaperLib.LeftCancelSemibrace.one_add`,
  `PaperLib.LeftCancelSemibrace.toAddRightGroup`, `PaperLib.LeftCancelSemibrace.lambdaFun`,
  `PaperLib.LeftCancelSemibrace.lambdaAddAut`, `PaperLib.LeftCancelSemibrace.lambda`,
  `PaperLib.LeftCancelSemibrace.lambdaPerm`, `PaperLib.LeftCancelSemibrace.rhoFun`,
  `PaperLib.LeftCancelSemibrace.toBraidSolution`,
  `PaperLib.LeftCancelSemibrace.isLeftNondegenerate_toBraidSolution`,
  `PaperLib.LeftCancelSemibrace.isYBESolution_toBraidSolution`,
  `PaperLib.LeftCancelSemibrace.solIndex_toBraidSolution_eq`,
  `PaperLib.LeftCancelSemibrace.solPeriod_toBraidSolution_eq`,
  `PaperLib.LeftCancelSemibrace.solOrder_toBraidSolution_eq`: left cancellative semibrace
  typeclass, automatic `AddRightGroup` instance, additive automorphism action, left non-degenerate
  braid solution, and transport of index, period, and order to `prodSol`.
- `PaperLib.SkewLeftBrace.toLeftCancelSemibrace`,
  `PaperLib.SkewLeftBrace.leftCancelSemibrace_lambdaFun`,
  `PaperLib.SkewLeftBrace.leftCancelSemibrace_toBraidSolution`,
  `PaperLib.LeftCancelSemibrace.one_eq_zero_of_semibrace`,
  `PaperLib.LeftCancelSemibrace.toSkewLeftBraceOfAddGroup`,
  `PaperLib.LeftCancelSemibrace.semibrace_distrib_iff_skewBrace_distrib`,
  `PaperLib.LeftCancelSemibrace.isAddGroup_iff_idempotents_eq_singleton`,
  `PaperLib.LeftCancelSemibrace.exists_skewLeftBrace_iff_idempotents_eq_singleton`: canonical
  inclusion of skew left braces and idempotent/additive-group characterizations.
- `PaperLib.LeftCancelSemibraceHom`,
  `PaperLib.LeftCancelSemibraceHom.isSolHom_toBraidSolution`, `PaperLib.LeftCancelSemibraceEquiv`,
  `PaperLib.LeftCancelSemibraceEquiv.ofBijective`, `PaperLib.LeftCancelSemibraceEquiv.instGroup`:
  bundled morphisms, solution functoriality, isomorphisms, and automorphism groups.
- `PaperLib.RightZeroSemibrace`, `PaperLib.RightZeroSemibrace.instLeftCancelSemibrace`,
  `PaperLib.RightZeroSemibrace.mulEquiv`, `PaperLib.RightZeroSemibrace.autMulEquiv`,
  `PaperLib.LeftCancelSemibrace.exists_nontrivial_rightZeroSemibrace_not_skewLeftBrace`: right-zero
  semibraces on arbitrary groups, automorphism group isomorphism with `MulAut G`, and nontrivial
  separation from skew left braces.
-/

public section

namespace PaperLib

open scoped Quandles AddRightGroup

/-! ### Section 1: Left Cancellative Semibraces and Associated Braidings -/

/-- A **left cancellative semibrace** (Catino, Colazzo, and Stefanelli) is a type `B` equipped with
a left cancellative additive semigroup structure `(B, +)` and a multiplicative group structure
`(B, *)` satisfying `a * (b + c) = a * b + a * (a⁻¹ + c)` for all `a, b, c : B`. -/
class LeftCancelSemibrace (B : Type*) [AddSemigroup B] [IsLeftCancelAdd B] [Group B] where
  /-- Semibrace left distributivity law `a * (b + c) = a * b + a * (a⁻¹ + c)`. -/
  mul_add : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)
  /-- Additive left division `a \+ d`, defaulting to `a * (a⁻¹ + a⁻¹ * d)` and overridden to
  `-a + d` on `SkewLeftBrace` for definitional coherence with `AddGroup.toAddRightGroup`. -/
  addLdiv : B → B → B := fun a d ↦ a * (a⁻¹ + a⁻¹ * d)
  /-- Compatibility of `addLdiv` with `a * (a⁻¹ + a⁻¹ * d)`. -/
  addLdiv_eq : ∀ a d : B, addLdiv a d = a * (a⁻¹ + a⁻¹ * d) := by intros; rfl

namespace LeftCancelSemibrace
section Basic
section Ops
variable {B : Type*} [Add B] [Group B]

/-- Left translation action map `λ_a(b) = a * (a⁻¹ + b)` of a left cancellative semibrace. -/
@[expose] def lambdaFun (a b : B) : B := a * (a⁻¹ + b)

theorem lambdaFun_def (a : B) : lambdaFun a = fun b ↦ a * (a⁻¹ + b) := rfl

@[simp, grind =] theorem lambdaFun_apply (a b : B) : lambdaFun a b = a * (a⁻¹ + b) := rfl

end Ops

variable {B : Type*} [AddSemigroup B] [IsLeftCancelAdd B] [Group B] [LeftCancelSemibrace B]

/-- In any left cancellative semibrace, the multiplicative identity `1` is a left identity of
`(B, +)`: `1 + c = c`. -/
@[simp, grind =] theorem one_add (c : B) : (1 : B) + c = c := by
  have h := mul_add (1 : B) 1 c; rw [one_mul, mul_one, inv_one, one_mul] at h
  exact add_left_cancel h.symm

/-- The multiplicative identity `1` of a left cancellative semibrace is additively idempotent. -/
theorem isAddIdempotentElem_one : IsAddIdempotentElem (1 : B) := one_add (1 : B)

/-- `Fact` instance witnessing that `(1 : B)` is additively idempotent, enabling automatic
`AddGroup` synthesis on `AddRightGroup.groupPart (1 : B)`. -/
local instance instFactIsAddIdempotentElemOne : Fact (IsAddIdempotentElem (1 : B)) :=
  ⟨isAddIdempotentElem_one⟩

/-- Fundamental additive-multiplicative relation `a + λ_a(c) = a * c` in a left cancellative
semibrace. -/
@[grind =] theorem add_lambdaFun (a c : B) : a + lambdaFun a c = a * c := by
  have h := mul_add a 1 c; rw [one_add, mul_one] at h; exact h.symm

/-- Companion form `a * c = a + λ_a(c)` of `PaperLib.LeftCancelSemibrace.add_lambdaFun`. -/
theorem mul_eq_add_lambdaFun (a c : B) : a * c = a + lambdaFun a c := (add_lambdaFun a c).symm

/-- For every `a : B`, `PaperLib.LeftCancelSemibrace.lambdaFun a` preserves addition:
`λ_a(x + y) = λ_a(x) + λ_a(y)`. -/
@[grind =] theorem lambdaFun_add (a x y : B) :
    lambdaFun a (x + y) = lambdaFun a x + lambdaFun a y :=
  calc
    lambdaFun a (x + y) = a * (a⁻¹ + (x + y)) := rfl
    _ = a * ((a⁻¹ + x) + y) := by rw [← add_assoc]
    _ = a * (a⁻¹ + x) + a * (a⁻¹ + y) := mul_add a (a⁻¹ + x) y
    _ = lambdaFun a x + lambdaFun a y := rfl

/-- At `1 : B`, `PaperLib.LeftCancelSemibrace.lambdaFun 1` is the identity map. -/
@[grind =] theorem lambdaFun_one (b : B) : lambdaFun 1 b = b := by
  rw [lambdaFun_apply, inv_one, one_mul, one_add]

/-- Multiplicative action law `λ_{a * b}(c) = λ_a(λ_b(c))` for
`PaperLib.LeftCancelSemibrace.lambdaFun`. -/
@[grind =] theorem lambdaFun_mul (a b c : B) :
    lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  apply add_left_cancel (a := a * b)
  calc
    a * b + lambdaFun (a * b) c = (a * b) * c := add_lambdaFun (a * b) c
    _ = a * (b * c) := mul_assoc a b c
    _ = a * (b + lambdaFun b c) := by rw [← add_lambdaFun b c]
    _ = a * b + lambdaFun a (lambdaFun b c) := mul_add a b (lambdaFun b c)
section
omit [IsLeftCancelAdd B] [LeftCancelSemibrace B]
/-- Recovery of addition from multiplication and `lambdaFun`: `a + b = a * λ_{a⁻¹}(b)`. -/
theorem add_eq_mul_lambdaFun_inv (a b : B) : a + b = a * lambdaFun a⁻¹ b := by
  rw [lambdaFun_apply, inv_inv, mul_inv_cancel_left]
end

/-- Every left cancellative semibrace is automatically an `AddRightGroup` with unique additive left
division `PaperLib.LeftCancelSemibrace.addLdiv`. -/
instance (priority := 100) toAddRightGroup : AddRightGroup B where
  addLdiv := LeftCancelSemibrace.addLdiv
  add_addLdiv_cancel a d := by
    rw [LeftCancelSemibrace.addLdiv_eq, ← lambdaFun_apply, add_lambdaFun, mul_inv_cancel_left]
  addLdiv_add_cancel a d := add_left_cancel (a := a)
    (by rw [LeftCancelSemibrace.addLdiv_eq, ← lambdaFun_apply, add_lambdaFun, mul_inv_cancel_left])
  nonempty' := ⟨1⟩

/-- Expression of `AddRightGroup.addLdiv` via `PaperLib.LeftCancelSemibrace.lambdaFun`:
`addLdiv a d = λ_a(a⁻¹ * d)`. -/
theorem addLdiv_eq_lambdaFun (a d : B) : AddRightGroup.addLdiv a d = lambdaFun a (a⁻¹ * d) :=
  LeftCancelSemibrace.addLdiv_eq a d

/-- Expression of `PaperLib.LeftCancelSemibrace.lambdaFun` via `AddRightGroup.addLdiv`:
`λ_a(b) = addLdiv a (a * b)`. -/
theorem lambdaFun_eq_addLdiv (a b : B) : lambdaFun a b = AddRightGroup.addLdiv a (a * b) :=
  AddRightGroup.eq_addLdiv_iff.mpr (add_lambdaFun a b)

/-- Division form `a * (b + c) = a * b + addLdiv a (a * c)` of the semibrace distributivity law. -/
theorem mul_add_eq_addLdiv (a b c : B) :
    a * (b + c) = a * b + AddRightGroup.addLdiv a (a * c) := by
  rw [mul_add, ← lambdaFun_apply, lambdaFun_eq_addLdiv]

/-- In a left cancellative semibrace, the canonical additive idempotent projection
`AddRightGroup.idemProj a = addLdiv a a` equals `λ_a(1)`. -/
theorem idemProj_eq_lambdaFun_one (a : B) : AddRightGroup.idemProj a = lambdaFun a 1 := by
  rw [AddRightGroup.idemProj_def, addLdiv_eq_lambdaFun, inv_mul_cancel]

/-- For every `a : B`, `λ_a(1)` is additively idempotent. -/
theorem isAddIdempotentElem_lambdaFun_one (a : B) : IsAddIdempotentElem (lambdaFun a 1) := by
  rw [← idemProj_eq_lambdaFun_one]; exact AddRightGroup.isAddIdempotentElem_idemProj a

/-- Relative to the idempotent basepoint `1 : B`, `AddRightGroup.groupNeg 1 a` equals
`λ_a(a⁻¹) = a * (a⁻¹ + a⁻¹)`. -/
theorem groupNeg_one_eq (a : B) : AddRightGroup.groupNeg (1 : B) a = lambdaFun a a⁻¹ := by
  rw [AddRightGroup.groupNeg_def, addLdiv_eq_lambdaFun, mul_one]

variable (B) in
/-- Canonical additive decomposition `(B, +) ≃+ (B + 1) × E(B)` of a left cancellative semibrace
into its additive subgroup `AddRightGroup.groupPart (1 : B)` and right-zero idempotent subsemigroup
`AddRightGroup.idempotentsAddSubsemigroup B`. -/
@[expose] def addEquivGroupPartProdIdempotents :
    B ≃+ AddRightGroup.groupPart (1 : B) × AddRightGroup.idempotentsAddSubsemigroup B :=
  AddRightGroup.addEquivProd isAddIdempotentElem_one

/-- For each `a : B`, `PaperLib.LeftCancelSemibrace.lambdaAddAut a` is the additive automorphism
`λ_a` of `(B, +)` with inverse `λ_{a⁻¹}`. -/
@[expose] def lambdaAddAut (a : B) : AddAut B where
  toFun := lambdaFun a; invFun := lambdaFun a⁻¹
  left_inv b := by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
  right_inv b := by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
  map_add' := lambdaFun_add a

theorem lambdaAddAut_def (a : B) :
    lambdaAddAut a =
      { toFun := lambdaFun a, invFun := lambdaFun a⁻¹
        left_inv := fun b ↦ by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
        right_inv := fun b ↦ by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
        map_add' := lambdaFun_add a } := rfl

@[simp, grind =] theorem lambdaAddAut_apply (a b : B) : lambdaAddAut a b = a * (a⁻¹ + b) := rfl

@[simp, grind =] theorem lambdaAddAut_symm_apply (a b : B) :
    (lambdaAddAut a).symm b = a⁻¹ * (a + b) := by
  change lambdaFun a⁻¹ b = a⁻¹ * (a + b); rw [lambdaFun_apply, inv_inv]

/-- Group homomorphism `λ : B →* Multiplicative (AddAut B)` sending `a : B` to the additive
automorphism `PaperLib.LeftCancelSemibrace.lambdaAddAut a`. -/
@[expose] def lambda : B →* Multiplicative (AddAut B) where
  toFun a := Multiplicative.ofAdd (lambdaAddAut a)
  map_one' := Multiplicative.toAdd.injective (AddEquiv.ext lambdaFun_one)
  map_mul' a b := Multiplicative.toAdd.injective (AddEquiv.ext (lambdaFun_mul a b))

theorem lambda_def (a : B) : lambda a = Multiplicative.ofAdd (lambdaAddAut a) := rfl

@[grind =] theorem toAdd_lambda (a : B) : (lambda a).toAdd = lambdaAddAut a := rfl

@[simp, grind =] theorem lambda_apply (a b : B) : (lambda a).toAdd b = a * (a⁻¹ + b) := rfl

/-- Group homomorphism `B →* Equiv.Perm B` sending `a : B` to the underlying permutation of
`PaperLib.LeftCancelSemibrace.lambdaAddAut a`. -/
@[expose] def lambdaPerm : B →* Equiv.Perm B where
  toFun a := (lambdaAddAut a).toEquiv
  map_one' := Equiv.ext lambdaFun_one; map_mul' a b := Equiv.ext (lambdaFun_mul a b)

theorem lambdaPerm_def (a : B) : lambdaPerm a = (lambdaAddAut a).toEquiv := rfl

@[simp, grind =] theorem lambdaPerm_apply (a b : B) : lambdaPerm a b = a * (a⁻¹ + b) := rfl

@[simp, grind =] theorem lambdaPerm_symm_apply (a b : B) :
    (lambdaPerm a).symm b = a⁻¹ * (a + b) := lambdaAddAut_symm_apply a b

section
omit [IsLeftCancelAdd B] [LeftCancelSemibrace B]
/-- Right component map `ρ_b(a) = (λ_a(b))⁻¹ * a * b` of a left cancellative semibrace. -/
@[expose] def rhoFun (b a : B) : B := (lambdaFun a b)⁻¹ * a * b

theorem rhoFun_def (b : B) : rhoFun b = fun a ↦ (lambdaFun a b)⁻¹ * a * b := rfl

@[grind =] theorem rhoFun_apply (b a : B) : rhoFun b a = (lambdaFun a b)⁻¹ * a * b := rfl

/-- Associative grouping `ρ_b(a) = (λ_a(b))⁻¹ * (a * b)` for
`PaperLib.LeftCancelSemibrace.rhoFun`. -/
theorem rhoFun_eq_lambdaFun_inv_mul (a b : B) : rhoFun b a = (lambdaFun a b)⁻¹ * (a * b) := by
  rw [rhoFun_apply, mul_assoc]

/-- Fundamental multiplicative factorization `λ_a(b) * ρ_b(a) = a * b`. -/
theorem lambdaFun_mul_rhoFun (a b : B) : lambdaFun a b * rhoFun b a = a * b := by
  rw [rhoFun_eq_lambdaFun_inv_mul, mul_inv_cancel_left]
end
/-- Twisted right-multiplicativity `λ_a(b * c) = λ_a(b) * λ_{ρ_b(a)}(c)`. -/
theorem lambdaFun_mul_right (a b c : B) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun (rhoFun b a) c := by
  calc
    lambdaFun a (b * c) = lambdaFun a (b + lambdaFun b c) := by rw [← add_lambdaFun b c]
    _ = lambdaFun a b + lambdaFun a (lambdaFun b c) := lambdaFun_add a b (lambdaFun b c)
    _ = lambdaFun a b + lambdaFun (a * b) c := by rw [← lambdaFun_mul]
    _ = lambdaFun a b + lambdaFun (lambdaFun a b * rhoFun b a) c := by rw [← lambdaFun_mul_rhoFun]
    _ = lambdaFun a b + lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) := by
      rw [lambdaFun_mul]
    _ = lambdaFun a b * lambdaFun (rhoFun b a) c := add_lambdaFun _ _

/-- Semigroup anti-homomorphism law `ρ_{b * c}(a) = ρ_c(ρ_b(a))` for
`PaperLib.LeftCancelSemibrace.rhoFun`. -/
theorem rhoFun_mul (a b c : B) : rhoFun (b * c) a = rhoFun c (rhoFun b a) := by
  apply mul_left_cancel (a := lambdaFun a (b * c))
  calc
    lambdaFun a (b * c) * rhoFun (b * c) a = (a * b) * c := by rw [lambdaFun_mul_rhoFun, mul_assoc]
    _ = lambdaFun a b * (rhoFun b a * c) := by rw [← lambdaFun_mul_rhoFun a b, mul_assoc]
    _ = (lambdaFun a b * lambdaFun (rhoFun b a) c) * rhoFun c (rhoFun b a) := by
      rw [← lambdaFun_mul_rhoFun (rhoFun b a) c, mul_assoc]
    _ = lambdaFun a (b * c) * rhoFun c (rhoFun b a) := by rw [← lambdaFun_mul_right]
section
omit [IsLeftCancelAdd B] [LeftCancelSemibrace B]
/-- Formula `ρ_1(a) = (λ_a(1))⁻¹ * a` for the action of `1` under
`PaperLib.LeftCancelSemibrace.rhoFun`. -/
theorem rhoFun_one (a : B) : rhoFun 1 a = (lambdaFun a 1)⁻¹ * a := by rw [rhoFun_apply, mul_one]
end
/-- The map `PaperLib.LeftCancelSemibrace.rhoFun 1` is idempotent: `ρ_1(ρ_1(a)) = ρ_1(a)`. -/
@[simp, grind =] theorem rhoFun_one_idem (a : B) : rhoFun 1 (rhoFun 1 a) = rhoFun 1 a := by
  rw [← rhoFun_mul, mul_one]

/-- `ρ_1(a) = a` holds for all `a : B` if and only if `1` is a right additive identity of `B`. -/
theorem rhoFun_one_eq_self_iff : (∀ a : B, rhoFun 1 a = a) ↔ ∀ a : B, a + 1 = a := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · have ha : (lambdaFun a 1)⁻¹ * a = 1 * a := by rw [← rhoFun_one, h a, one_mul]
    have hl : lambdaFun a 1 = 1 := inv_eq_one.mp (mul_right_cancel ha)
    calc
      a + 1 = a + lambdaFun a 1 := by rw [hl]
      _ = a * 1 := add_lambdaFun a 1
      _ = a := mul_one a
  · have hl : lambdaFun a 1 = 1 := by rw [lambdaFun_apply, h a⁻¹, mul_inv_cancel]
    rw [rhoFun_one, hl, inv_one, one_mul]

variable (B) in
/-- Set-theoretic braiding `r_B(a, b) = (λ_a(b), ρ_b(a))` associated to a left cancellative
semibrace `B`. -/
@[expose] def toBraidSolution : B × B → B × B := fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1)
section ToBraidSolutionLemmas
omit [IsLeftCancelAdd B] [LeftCancelSemibrace B]
variable (B) in
theorem toBraidSolution_def :
    toBraidSolution B = fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1) := rfl

@[simp, grind =] theorem toBraidSolution_apply (a b : B) :
    toBraidSolution B (a, b) = (lambdaFun a b, rhoFun b a) := rfl

@[grind =] theorem ybeLeft_toBraidSolution (a : B) :
    _root_.YangBaxter.ybeLeft (toBraidSolution B) a = lambdaFun a := rfl

@[grind =] theorem ybeRight_toBraidSolution (b : B) :
    _root_.YangBaxter.ybeRight (toBraidSolution B) b = rhoFun b := rfl
end ToBraidSolutionLemmas
/-- For every left cancellative semibrace `B`, `PaperLib.LeftCancelSemibrace.toBraidSolution B` is
left non-degenerate. -/
theorem isLeftNondegenerate_toBraidSolution :
    _root_.YangBaxter.IsLeftNondegenerate (toBraidSolution B) :=
  (_root_.YangBaxter.isLeftNondegenerate_iff _).mpr fun a ↦ (lambdaAddAut a).bijective

/-- Transport of `PaperLib.LeftCancelSemibrace.lambdaPerm` to the conjugation spindle
`AddRightGroup.ConjSpindle B`. -/
@[expose] def conjTwist (a : AddRightGroup.ConjSpindle B) :
    Equiv.Perm (AddRightGroup.ConjSpindle B) where
  toFun b := .of (lambdaFun a.val b.val); invFun b := .of (lambdaFun a.val⁻¹ b.val)
  left_inv b := AddRightGroup.ConjSpindle.ext <| by
    dsimp only; rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
  right_inv b := AddRightGroup.ConjSpindle.ext <| by
    dsimp only; rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]

theorem conjTwist_def (a : AddRightGroup.ConjSpindle B) :
    conjTwist a =
      { toFun := fun b ↦ .of (lambdaFun a.val b.val)
        invFun := fun b ↦ .of (lambdaFun a.val⁻¹ b.val)
        left_inv := fun b ↦ AddRightGroup.ConjSpindle.ext <| by
          dsimp only; rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
        right_inv := fun b ↦ AddRightGroup.ConjSpindle.ext <| by
          dsimp only; rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one] } := rfl

@[simp, grind =] theorem conjTwist_apply_val (a b : AddRightGroup.ConjSpindle B) :
    (conjTwist a b).val = a.val * (a.val⁻¹ + b.val) := rfl

@[simp, grind =] theorem conjTwist_symm_apply_val (a b : AddRightGroup.ConjSpindle B) :
    ((conjTwist a).symm b).val = a.val⁻¹ * (a.val + b.val) := by
  change (lambdaFun a.val⁻¹ b.val) = a.val⁻¹ * (a.val + b.val); rw [lambdaFun_apply, inv_inv]

/-- Underlying value of `PaperLib.Shelf.twistRight` for `PaperLib.LeftCancelSemibrace.conjTwist`
recovers `PaperLib.LeftCancelSemibrace.rhoFun`. -/
theorem twistRight_conjTwist_val (b a : AddRightGroup.ConjSpindle B) :
    (Shelf.twistRight (AddRightGroup.ConjSpindle B) conjTwist b a).val = rhoFun b.val a.val := by
  set u := lambdaFun a.val b.val
  change lambdaFun u⁻¹ (AddRightGroup.addLdiv u (a.val + u)) = rhoFun b.val a.val
  rw [show a.val + u = a.val * b.val from add_lambdaFun a.val b.val, addLdiv_eq_lambdaFun,
    ← lambdaFun_mul, inv_mul_cancel, lambdaFun_one, rhoFun_eq_lambdaFun_inv_mul]

/-- The map `PaperLib.LeftCancelSemibrace.conjTwist` is a Doikou--Rybołowicz--Stefanelli twist of
the conjugation spindle `AddRightGroup.ConjSpindle B`. -/
theorem isTwist_conjTwist :
    Shelf.IsTwist (AddRightGroup.ConjSpindle B) (conjTwist (B := B)) := by
  rw [Shelf.isTwist_iff]
  refine ⟨fun x y z ↦ AddRightGroup.ConjSpindle.ext ?_, fun a b ↦ Equiv.ext fun z ↦
    AddRightGroup.ConjSpindle.ext ?_⟩
  · change lambdaAddAut x.val (AddRightGroup.addLdiv y.val (z.val + y.val)) =
      AddRightGroup.addLdiv (lambdaAddAut x.val y.val)
        (lambdaAddAut x.val z.val + lambdaAddAut x.val y.val)
    rw [AddEquiv.map_addLdiv, map_add]
  · have hrho := twistRight_conjTwist_val b a
    change lambdaFun a.val (lambdaFun b.val z.val) =
      lambdaFun (lambdaFun a.val b.val)
        (lambdaFun (Shelf.twistRight (AddRightGroup.ConjSpindle B) conjTwist b a).val z.val)
    rw [hrho, ← lambdaFun_mul, ← lambdaFun_mul_rhoFun, lambdaFun_mul]

variable (B) in
/-- Solution isomorphism identifying `PaperLib.LeftCancelSemibrace.toBraidSolution B` with the
shelf-twist braiding `PaperLib.Shelf.twistBraiding (AddRightGroup.ConjSpindle B) conjTwist`. -/
@[expose] def conjTwistSolEquiv :
    _root_.YangBaxter.SolEquiv (toBraidSolution B)
      (Shelf.twistBraiding (AddRightGroup.ConjSpindle B) (conjTwist (B := B))) where
  toEquiv := (AddRightGroup.ConjSpindle.equiv B).symm
  map_sol a b := Prod.ext rfl (AddRightGroup.ConjSpindle.ext (twistRight_conjTwist_val
    (.of b) (.of a)))

/-- For every left cancellative semibrace `B`, `PaperLib.LeftCancelSemibrace.toBraidSolution B`
satisfies the set-theoretic Yang--Baxter braid equation. -/
theorem isYBESolution_toBraidSolution : _root_.YangBaxter.IsYBESolution (toBraidSolution B) :=
  (conjTwistSolEquiv B).isYBESolution_iff.mpr
    ((Shelf.isYBESolution_twistBraiding_iff (AddRightGroup.ConjSpindle B) conjTwist).mpr
      isTwist_conjTwist)

/-- Finiteness of index and period for `PaperLib.LeftCancelSemibrace.toBraidSolution B` agrees with
that of
`prodSol (addConjBraiding (groupPart 1)) (rightZeroBraiding (idempotentsAddSubsemigroup B))`. -/
theorem hasFiniteIndexPeriod_toBraidSolution_iff :
    YangBaxter.HasFiniteIndexPeriod (toBraidSolution B) ↔
      YangBaxter.HasFiniteIndexPeriod
        (_root_.YangBaxter.prodSol
          (YangBaxter.addConjBraiding (AddRightGroup.groupPart (1 : B)))
          (YangBaxter.rightZeroBraiding (AddRightGroup.idempotentsAddSubsemigroup B))) := by
  have h1 := YangBaxter.hasFiniteIndexPeriod_iff_of_conj
    (Equiv.prodCongr (conjTwistSolEquiv B).toEquiv (conjTwistSolEquiv B).toEquiv)
    fun ⟨x, y⟩ ↦ ((conjTwistSolEquiv B).map_sol x y).symm
  have h2 := Shelf.hasFiniteIndexPeriod_twistBraiding_iff (AddRightGroup.ConjSpindle B)
    (conjTwist (B := B))
  let eSol := AddRightGroup.ConjSpindle.derivedBraidingSolEquiv (1 : B)
  have h3 := YangBaxter.hasFiniteIndexPeriod_iff_of_conj
    (Equiv.prodCongr eSol.toEquiv eSol.toEquiv) fun ⟨x, y⟩ ↦ (eSol.map_sol x y).symm
  exact h1.trans (h2.trans h3)

/-- Index identity relating `PaperLib.LeftCancelSemibrace.toBraidSolution B` to the product
braiding on `AddRightGroup.groupPart (1 : B) × AddRightGroup.idempotentsAddSubsemigroup B`. -/
theorem solIndex_toBraidSolution_eq :
    YangBaxter.solIndex (toBraidSolution B) =
      YangBaxter.solIndex
        (_root_.YangBaxter.prodSol
          (YangBaxter.addConjBraiding (AddRightGroup.groupPart (1 : B)))
          (YangBaxter.rightZeroBraiding (AddRightGroup.idempotentsAddSubsemigroup B))) := by
  rw [YangBaxter.SolEquiv.solIndex_eq (conjTwistSolEquiv B), Shelf.solIndex_twistBraiding,
    YangBaxter.SolEquiv.solIndex_eq
      (AddRightGroup.ConjSpindle.derivedBraidingSolEquiv (1 : B))]

/-- Period identity relating `PaperLib.LeftCancelSemibrace.toBraidSolution B` to the product
braiding on `AddRightGroup.groupPart (1 : B) × AddRightGroup.idempotentsAddSubsemigroup B`. -/
theorem solPeriod_toBraidSolution_eq :
    YangBaxter.solPeriod (toBraidSolution B) =
      YangBaxter.solPeriod
        (_root_.YangBaxter.prodSol
          (YangBaxter.addConjBraiding (AddRightGroup.groupPart (1 : B)))
          (YangBaxter.rightZeroBraiding (AddRightGroup.idempotentsAddSubsemigroup B))) := by
  rw [YangBaxter.SolEquiv.solPeriod_eq (conjTwistSolEquiv B), Shelf.solPeriod_twistBraiding,
    YangBaxter.SolEquiv.solPeriod_eq
      (AddRightGroup.ConjSpindle.derivedBraidingSolEquiv (1 : B))]

/-- Order identity relating `PaperLib.LeftCancelSemibrace.toBraidSolution B` to the product
braiding on `AddRightGroup.groupPart (1 : B) × AddRightGroup.idempotentsAddSubsemigroup B`. -/
theorem solOrder_toBraidSolution_eq :
    YangBaxter.solOrder (toBraidSolution B) =
      YangBaxter.solOrder
        (_root_.YangBaxter.prodSol
          (YangBaxter.addConjBraiding (AddRightGroup.groupPart (1 : B)))
          (YangBaxter.rightZeroBraiding (AddRightGroup.idempotentsAddSubsemigroup B))) := by
  rw [YangBaxter.SolEquiv.solOrder_eq (conjTwistSolEquiv B), Shelf.solOrder_twistBraiding,
    YangBaxter.SolEquiv.solOrder_eq
      (AddRightGroup.ConjSpindle.derivedBraidingSolEquiv (1 : B))]

end Basic
end LeftCancelSemibrace

/-! ### Section 3: Bridges with `SkewLeftBrace` -/

/-- Coordinatewise left cancellative semibrace structure on `C₁ × C₂`, with `addLdiv` defined
coordinatewise via `AddRightGroup.addLdiv` for definitional coherence with `Prod.instAddRightGroup`.
-/
instance Prod.instLeftCancelSemibrace {C₁ C₂ : Type*}
    [AddSemigroup C₁] [IsLeftCancelAdd C₁] [Group C₁] [LeftCancelSemibrace C₁]
    [AddSemigroup C₂] [IsLeftCancelAdd C₂] [Group C₂] [LeftCancelSemibrace C₂] :
    @LeftCancelSemibrace (C₁ × C₂) _ AddRightGroup.instIsLeftCancelAdd _ where
  mul_add a b c :=
    _root_.Prod.ext (LeftCancelSemibrace.mul_add a.1 b.1 c.1)
      (LeftCancelSemibrace.mul_add a.2 b.2 c.2)
  addLdiv p q := (AddRightGroup.addLdiv p.1 q.1, AddRightGroup.addLdiv p.2 q.2)
  addLdiv_eq p q :=
    _root_.Prod.ext (LeftCancelSemibrace.addLdiv_eq p.1 q.1)
      (LeftCancelSemibrace.addLdiv_eq p.2 q.2)

/-- Definitional `AddRightGroup` diamond-freedom on `C₁ × C₂`. -/
theorem Prod.leftCancelSemibrace_toAddRightGroup_eq (C₁ C₂ : Type*)
    [AddSemigroup C₁] [IsLeftCancelAdd C₁] [Group C₁] [LeftCancelSemibrace C₁]
    [AddSemigroup C₂] [IsLeftCancelAdd C₂] [Group C₂] [LeftCancelSemibrace C₂] :
    (@LeftCancelSemibrace.toAddRightGroup (C₁ × C₂) _ AddRightGroup.instIsLeftCancelAdd _ _) =
      PaperLib.Prod.instAddRightGroup := rfl

/-- Every skew left brace is canonically a left cancellative semibrace with the same addition,
multiplication, and additive left division `addLdiv a d = -a + d`. -/
instance (priority := 100) SkewLeftBrace.toLeftCancelSemibrace {A : Type*}
    [_root_.SkewLeftBrace A] : LeftCancelSemibrace A where
  mul_add a b c := by
    have h1 : a * (a⁻¹ + c) = -a + a * c := by
      rw [_root_.SkewLeftBrace.mul_add, mul_inv_cancel, _root_.SkewLeftBrace.one_eq_zero, zero_sub]
    rw [h1, _root_.SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc]
  addLdiv a d := -a + d
  addLdiv_eq a d := by
    rw [_root_.SkewLeftBrace.mul_add, mul_inv_cancel, _root_.SkewLeftBrace.one_eq_zero, zero_sub,
      mul_inv_cancel_left]

/-- Definitional `AddRightGroup` diamond-freedom on any `SkewLeftBrace`. -/
theorem SkewLeftBrace.toAddRightGroup_eq (A : Type*) [_root_.SkewLeftBrace A] :
    (@AddGroup.toAddRightGroup A _) =
      (@LeftCancelSemibrace.toAddRightGroup A _ AddRightGroup.instIsLeftCancelAdd _ _) := rfl

/-- Definitional `AddRightGroup` diamond-freedom on any `LeftBrace`. -/
theorem LeftBrace.toAddRightGroup_eq (A : Type*) [_root_.LeftBrace A] :
    (@AddGroup.toAddRightGroup A _) =
      (@LeftCancelSemibrace.toAddRightGroup A _ AddRightGroup.instIsLeftCancelAdd _ _) := rfl

/-- On any skew left brace `A`, `PaperLib.LeftCancelSemibrace.lambdaFun` agrees with
`SkewLeftBrace.lambdaFun`. -/
theorem SkewLeftBrace.leftCancelSemibrace_lambdaFun {A : Type*} [_root_.SkewLeftBrace A]
    (a b : A) : LeftCancelSemibrace.lambdaFun a b = _root_.SkewLeftBrace.lambdaFun a b := by
  rw [LeftCancelSemibrace.lambdaFun_apply, _root_.SkewLeftBrace.lambdaFun_apply,
    _root_.SkewLeftBrace.mul_add, mul_inv_cancel, _root_.SkewLeftBrace.one_eq_zero, zero_sub]

/-- On any skew left brace `A`, `PaperLib.LeftCancelSemibrace.rhoFun` agrees with
`SkewLeftBrace.rhoFun`. -/
theorem SkewLeftBrace.leftCancelSemibrace_rhoFun {A : Type*} [_root_.SkewLeftBrace A] (b a : A) :
    LeftCancelSemibrace.rhoFun b a = _root_.SkewLeftBrace.rhoFun b a := by
  rw [LeftCancelSemibrace.rhoFun_apply, _root_.SkewLeftBrace.rhoFun_apply,
    SkewLeftBrace.leftCancelSemibrace_lambdaFun, _root_.SkewLeftBrace.lambdaFun_apply]

/-- On any skew left brace `A`, `PaperLib.LeftCancelSemibrace.toBraidSolution A` agrees with
`SkewLeftBrace.toBraidSolution A`. -/
theorem SkewLeftBrace.leftCancelSemibrace_toBraidSolution (A : Type*) [_root_.SkewLeftBrace A] :
    LeftCancelSemibrace.toBraidSolution A = _root_.SkewLeftBrace.toBraidSolution A :=
  funext fun ⟨a, b⟩ ↦ _root_.Prod.ext (SkewLeftBrace.leftCancelSemibrace_lambdaFun a b)
    (SkewLeftBrace.leftCancelSemibrace_rhoFun b a)

namespace LeftCancelSemibrace
section SkewLeftBraceBridge
/-- If `(B, +)` and `(B, *)` are groups satisfying the semibrace left distributivity law
`a * (b + c) = a * b + a * (a⁻¹ + c)`, then `1 = 0`. -/
theorem one_eq_zero_of_semibrace {B : Type*} [AddGroup B] [Group B]
    (h : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) : (1 : B) = 0 := by
  have h1 := h 1 1 0; rw [add_zero, one_mul, inv_one, add_zero, one_mul] at h1
  exact (add_left_cancel (a := (1 : B)) (by rw [add_zero]; exact h1)).symm

/-- Constructs a `SkewLeftBrace B` from `[AddGroup B]`, `[Group B]`, and the semibrace left
distributivity law `a * (b + c) = a * b + a * (a⁻¹ + c)`. -/
@[expose, instance_reducible] def toSkewLeftBraceOfAddGroup {B : Type*} [AddGroup B] [Group B]
    (h : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) : _root_.SkewLeftBrace B where
  mul_add a b c := by
    have h10 : (1 : B) = 0 := one_eq_zero_of_semibrace h
    have hac : a * c = a + a * (a⁻¹ + c) := by
      have hm := h a 1 c; rwa [h10, zero_add, ← h10, mul_one] at hm
    have hlam : a * (a⁻¹ + c) = -a + a * c := eq_neg_add_of_add_eq hac.symm
    rw [h a b c, hlam, sub_eq_add_neg, add_assoc]

/-- On a type `B` carrying `[AddGroup B]` and `[Group B]`, the semibrace left distributivity law
holds if and only if the skew left brace distributivity law holds. -/
theorem semibrace_distrib_iff_skewBrace_distrib {B : Type*} [AddGroup B] [Group B] :
    (∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) ↔
      (∀ a b c : B, a * (b + c) = a * b - a + a * c) :=
  ⟨fun h ↦ (toSkewLeftBraceOfAddGroup h).mul_add, fun h ↦ by
    let inst : _root_.SkewLeftBrace B := { mul_add := h }
    exact (@SkewLeftBrace.toLeftCancelSemibrace B inst).mul_add⟩

variable {B : Type*} [AddSemigroup B] [IsLeftCancelAdd B] [Group B] [LeftCancelSemibrace B]
/-- In a left cancellative semibrace `B`, `AddRightGroup.idempotents B = {1}` iff `1` is the unique
additive idempotent of `B`. -/
theorem idempotents_eq_singleton_iff_forall_isAddIdempotentElem :
    AddRightGroup.idempotents B = {1} ↔ ∀ e : B, IsAddIdempotentElem e → e = 1 := by
  refine ⟨fun h e he ↦ ?_, fun h ↦ Set.ext fun e ↦ ?_⟩
  · have hm : e ∈ AddRightGroup.idempotents B := he; rwa [h, Set.mem_singleton_iff] at hm
  · rw [AddRightGroup.mem_idempotents_iff, Set.mem_singleton_iff]
    exact ⟨h e, fun h1 ↦ h1 ▸ isAddIdempotentElem_one⟩

/-- In a left cancellative semibrace `B`, `AddRightGroup.idempotents B = {1}` iff `1` is a
right additive identity (`∀ a : B, a + 1 = a`). -/
theorem idempotents_eq_singleton_iff_add_one :
    AddRightGroup.idempotents B = {1} ↔ ∀ a : B, a + 1 = a := by
  rw [idempotents_eq_singleton_iff_forall_isAddIdempotentElem]
  refine ⟨fun h a ↦ ?_, fun h e he ↦ ?_⟩
  · have hi : AddRightGroup.idemProj a = 1 := h _ (AddRightGroup.isAddIdempotentElem_idemProj a)
    rw [← hi, AddRightGroup.add_idemProj]
  · have h1 := AddRightGroup.add_of_isAddIdempotentElem he (1 : B); rw [h e] at h1; exact h1

/-- A left cancellative semibrace `B` admits an `AddGroup` structure extending its `AddSemigroup`
if and only if `AddRightGroup.idempotents B = {1}`. -/
theorem isAddGroup_iff_idempotents_eq_singleton :
    (∃ inst : AddGroup B, inst.toAddSemigroup = ‹AddSemigroup B›) ↔
      AddRightGroup.idempotents B = {1} := by
  refine (AddRightGroup.isAddGroup_iff_subsingleton_idempotents B).trans ?_
  rw [idempotents_eq_singleton_iff_forall_isAddIdempotentElem]
  refine ⟨fun hsub e he ↦ ?_, fun h ↦ ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩⟩
  · exact congrArg Subtype.val (hsub.elim ⟨e, he⟩ ⟨1, isAddIdempotentElem_one⟩)
  · exact (h e₁ he₁).trans (h e₂ he₂).symm

/-- A left cancellative semibrace `B` admits an `AddGroup` structure extending its `AddSemigroup`
if and only if every additive idempotent of `B` equals `1`. -/
theorem isAddGroup_iff_forall_isAddIdempotentElem :
    (∃ inst : AddGroup B, inst.toAddSemigroup = ‹AddSemigroup B›) ↔
      ∀ e : B, IsAddIdempotentElem e → e = 1 :=
  isAddGroup_iff_idempotents_eq_singleton.trans
    idempotents_eq_singleton_iff_forall_isAddIdempotentElem

/-- A left cancellative semibrace `B` admits an `AddGroup` structure extending its `AddSemigroup`
if and only if `1` is a two-sided additive identity (`∀ a : B, a + 1 = a`). -/
theorem isAddGroup_iff_add_one :
    (∃ inst : AddGroup B, inst.toAddSemigroup = ‹AddSemigroup B›) ↔
      ∀ a : B, a + 1 = a :=
  isAddGroup_iff_idempotents_eq_singleton.trans idempotents_eq_singleton_iff_add_one

/-- A left cancellative semibrace `B` admits a `SkewLeftBrace` structure extending both its
`AddSemigroup` and its `Group` if and only if `AddRightGroup.idempotents B = {1}`. -/
theorem exists_skewLeftBrace_iff_idempotents_eq_singleton :
    (∃ inst : _root_.SkewLeftBrace B,
      inst.toAddSemigroup = ‹AddSemigroup B› ∧ inst.toGroup = ‹Group B›) ↔
      AddRightGroup.idempotents B = {1} := by
  rw [← isAddGroup_iff_idempotents_eq_singleton]
  refine ⟨fun ⟨inst, hadd, _⟩ ↦ ⟨inst.toAddGroup, hadd⟩, fun ⟨instAG, hadd⟩ ↦ ?_⟩
  have hadd_op : instAG.toAdd = ‹AddSemigroup B›.toAdd :=
    congrArg (@AddSemigroup.toAdd B) hadd
  have hdist : ∀ a b c : B,
      a * @HAdd.hAdd B B B (@instHAdd B instAG.toAdd) b c =
        @HAdd.hAdd B B B (@instHAdd B instAG.toAdd) (a * b)
          (a * @HAdd.hAdd B B B (@instHAdd B instAG.toAdd) a⁻¹ c) := by
    rw [hadd_op]; exact LeftCancelSemibrace.mul_add
  exact ⟨@toSkewLeftBraceOfAddGroup B instAG ‹Group B› hdist, hadd, rfl⟩

end SkewLeftBraceBridge
end LeftCancelSemibrace

/-! ### Section 4: Bundled Morphisms, Isomorphisms, and Automorphism Groups -/

/-- A bundled homomorphism between left cancellative semibraces `B` and `C`: a map preserving both
addition `(B, +) → (C, +)` and multiplication `(B, *) → (C, *)`. -/
@[ext] structure LeftCancelSemibraceHom (B C : Type*) [AddSemigroup B] [IsLeftCancelAdd B]
    [Group B] [LeftCancelSemibrace B] [AddSemigroup C] [IsLeftCancelAdd C] [Group C]
    [LeftCancelSemibrace C] extends B →ₙ+ C, B →* C

/-- Reinterprets a `PaperLib.LeftCancelSemibraceHom` as an additive semigroup homomorphism
`B →ₙ+ C`. -/
add_decl_doc LeftCancelSemibraceHom.toAddHom
/-- Reinterprets a `PaperLib.LeftCancelSemibraceHom` as a multiplicative `MonoidHom` `B →* C`. -/
add_decl_doc LeftCancelSemibraceHom.toMonoidHom

namespace LeftCancelSemibraceHom

variable {B C D E : Type*}
  [AddSemigroup B] [IsLeftCancelAdd B] [Group B] [LeftCancelSemibrace B]
  [AddSemigroup C] [IsLeftCancelAdd C] [Group C] [LeftCancelSemibrace C]
  [AddSemigroup D] [IsLeftCancelAdd D] [Group D] [LeftCancelSemibrace D]
  [AddSemigroup E] [IsLeftCancelAdd E] [Group E] [LeftCancelSemibrace E]

/-- `FunLike` instance on `PaperLib.LeftCancelSemibraceHom B C`. -/
instance instFunLike : FunLike (LeftCancelSemibraceHom B C) B C where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddHomClass` instance on `PaperLib.LeftCancelSemibraceHom B C`. -/
instance instAddHomClass : AddHomClass (LeftCancelSemibraceHom B C) B C where
  map_add f := f.map_add'

/-- `MonoidHomClass` instance on `PaperLib.LeftCancelSemibraceHom B C`. -/
instance instMonoidHomClass : MonoidHomClass (LeftCancelSemibraceHom B C) B C where
  map_mul f := f.map_mul'; map_one f := f.map_one'

@[simp, grind =] theorem toAddHom_apply (f : LeftCancelSemibraceHom B C) (x : B) :
    f.toAddHom x = f x := rfl

@[simp, grind =] theorem toMonoidHom_apply (f : LeftCancelSemibraceHom B C) (x : B) :
    f.toMonoidHom x = f x := rfl

/-- Constructs a `PaperLib.LeftCancelSemibraceHom B C` from preservation of `+` and `*` alone
(`f 1 = 1` follows automatically since `(B, *)` and `(C, *)` are groups). -/
@[expose] def mk' (f : B → C) (hadd : ∀ x y : B, f (x + y) = f x + f y)
    (hmul : ∀ x y : B, f (x * y) = f x * f y) : LeftCancelSemibraceHom B C where
  toFun := f; map_add' := hadd; map_one' := (MonoidHom.mk' f hmul).map_one; map_mul' := hmul

@[simp, grind =] theorem mk'_apply (f : B → C) (hadd : ∀ x y : B, f (x + y) = f x + f y)
    (hmul : ∀ x y : B, f (x * y) = f x * f y) (x : B) : mk' f hadd hmul x = f x := rfl

variable (B) in
/-- Identity semibrace homomorphism on `B`. -/
@[expose] def id : LeftCancelSemibraceHom B B where
  toFun x := x; map_add' _ _ := rfl; map_one' := rfl; map_mul' _ _ := rfl

variable (B) in
theorem id_def : LeftCancelSemibraceHom.id B =
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem id_apply (x : B) : LeftCancelSemibraceHom.id B x = x := rfl

/-- Composition of semibrace homomorphisms `g : C → D` and `f : B → C`. -/
@[expose] def comp (g : LeftCancelSemibraceHom C D) (f : LeftCancelSemibraceHom B C) :
    LeftCancelSemibraceHom B D where
  toFun x := g (f x)
  map_add' x y := by rw [map_add, map_add]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

theorem comp_def (g : LeftCancelSemibraceHom C D) (f : LeftCancelSemibraceHom B C) :
    g.comp f =
      { toFun := fun x ↦ g (f x)
        map_add' := fun x y ↦ by rw [map_add, map_add]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun x y ↦ by rw [map_mul, map_mul] } := rfl

@[simp, grind =] theorem comp_apply (g : LeftCancelSemibraceHom C D)
    (f : LeftCancelSemibraceHom B C) (x : B) : (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : LeftCancelSemibraceHom B C) :
    f.comp (LeftCancelSemibraceHom.id B) = f := DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : LeftCancelSemibraceHom B C) :
    (LeftCancelSemibraceHom.id C).comp f = f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of composition of semibrace homomorphisms. -/
theorem comp_assoc (h : LeftCancelSemibraceHom D E) (g : LeftCancelSemibraceHom C D)
    (f : LeftCancelSemibraceHom B C) : h.comp (g.comp f) = (h.comp g).comp f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Every semibrace homomorphism preserves `AddRightGroup.addLdiv`. -/
@[simp, grind =] theorem map_addLdiv (f : LeftCancelSemibraceHom B C) (x y : B) :
    f (AddRightGroup.addLdiv x y) = AddRightGroup.addLdiv (f x) (f y) :=
  AddHom.map_addLdiv f.toAddHom x y

/-- Every semibrace homomorphism intertwines `PaperLib.LeftCancelSemibrace.lambdaFun`. -/
@[grind =] theorem map_lambdaFun (f : LeftCancelSemibraceHom B C) (a b : B) :
    f (LeftCancelSemibrace.lambdaFun a b) = LeftCancelSemibrace.lambdaFun (f a) (f b) := by
  rw [LeftCancelSemibrace.lambdaFun_apply, LeftCancelSemibrace.lambdaFun_apply, map_mul, map_add,
    map_inv]

/-- Every semibrace homomorphism intertwines `PaperLib.LeftCancelSemibrace.rhoFun`. -/
@[simp, grind =] theorem map_rhoFun (f : LeftCancelSemibraceHom B C) (b a : B) :
    f (LeftCancelSemibrace.rhoFun b a) = LeftCancelSemibrace.rhoFun (f b) (f a) := by
  rw [LeftCancelSemibrace.rhoFun_apply, LeftCancelSemibrace.rhoFun_apply, map_mul, map_mul,
    map_inv, map_lambdaFun]

/-- Every semibrace homomorphism `f : B → C` is a morphism of the associated set-theoretic braid
solutions (`YangBaxter.IsSolHom`). -/
theorem isSolHom_toBraidSolution (f : LeftCancelSemibraceHom B C) :
    _root_.YangBaxter.IsSolHom (LeftCancelSemibrace.toBraidSolution B)
      (LeftCancelSemibrace.toBraidSolution C) f :=
  (_root_.YangBaxter.isSolHom_iff _ _ _).mpr fun a b ↦
    _root_.Prod.ext (f.map_lambdaFun a b).symm (f.map_rhoFun b a).symm

end LeftCancelSemibraceHom

/-- A bundled isomorphism between left cancellative semibraces `B` and `C`: a bijection that is
simultaneously an additive equivalence `B ≃+ C` and a multiplicative equivalence `B ≃* C`. -/
structure LeftCancelSemibraceEquiv (B C : Type*) [AddSemigroup B] [IsLeftCancelAdd B]
    [Group B] [LeftCancelSemibrace B] [AddSemigroup C] [IsLeftCancelAdd C] [Group C]
    [LeftCancelSemibrace C] extends B ≃+ C, B ≃* C

/-- Reinterprets a `PaperLib.LeftCancelSemibraceEquiv` as an `AddEquiv`. -/
add_decl_doc LeftCancelSemibraceEquiv.toAddEquiv
/-- Reinterprets a `PaperLib.LeftCancelSemibraceEquiv` as a `MulEquiv`. -/
add_decl_doc LeftCancelSemibraceEquiv.toMulEquiv

namespace LeftCancelSemibraceEquiv

variable {B C D : Type*}
  [AddSemigroup B] [IsLeftCancelAdd B] [Group B] [LeftCancelSemibrace B]
  [AddSemigroup C] [IsLeftCancelAdd C] [Group C] [LeftCancelSemibrace C]
  [AddSemigroup D] [IsLeftCancelAdd D] [Group D] [LeftCancelSemibrace D]

/-- `EquivLike` instance on `PaperLib.LeftCancelSemibraceEquiv B C`. -/
instance instEquivLike : EquivLike (LeftCancelSemibraceEquiv B C) B C where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact AddEquiv.ext (congr_fun h₁)

/-- `AddEquivClass` instance on `PaperLib.LeftCancelSemibraceEquiv B C`. -/
instance instAddEquivClass : AddEquivClass (LeftCancelSemibraceEquiv B C) B C where
  map_add e := e.map_add'

/-- `MulEquivClass` instance on `PaperLib.LeftCancelSemibraceEquiv B C`. -/
instance instMulEquivClass : MulEquivClass (LeftCancelSemibraceEquiv B C) B C where
  map_mul e := e.map_mul'

/-- Extensionality for `PaperLib.LeftCancelSemibraceEquiv`. -/
@[ext] theorem ext {e₁ e₂ : LeftCancelSemibraceEquiv B C} (h : ∀ x : B, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toAddEquiv_apply (e : LeftCancelSemibraceEquiv B C) (x : B) :
    e.toAddEquiv x = e x := rfl

@[simp, grind =] theorem toMulEquiv_apply (e : LeftCancelSemibraceEquiv B C) (x : B) :
    e.toMulEquiv x = e x := rfl

/-- Underlying `PaperLib.LeftCancelSemibraceHom` of a semibrace isomorphism. -/
@[expose] def toLeftCancelSemibraceHom (e : LeftCancelSemibraceEquiv B C) :
    LeftCancelSemibraceHom B C where
  toFun := e; map_add' := map_add e; map_one' := map_one e; map_mul' := map_mul e

theorem toLeftCancelSemibraceHom_def (e : LeftCancelSemibraceEquiv B C) :
    e.toLeftCancelSemibraceHom =
      { toFun := e, map_add' := map_add e, map_one' := map_one e, map_mul' := map_mul e } := rfl

@[simp, grind =] theorem toLeftCancelSemibraceHom_apply (e : LeftCancelSemibraceEquiv B C)
    (x : B) : e.toLeftCancelSemibraceHom x = e x := rfl

/-- Every semibrace isomorphism intertwines `PaperLib.LeftCancelSemibrace.lambdaFun`. -/
@[grind =] theorem map_lambdaFun (e : LeftCancelSemibraceEquiv B C) (a b : B) :
    e (LeftCancelSemibrace.lambdaFun a b) = LeftCancelSemibrace.lambdaFun (e a) (e b) :=
  e.toLeftCancelSemibraceHom.map_lambdaFun a b

/-- Every semibrace isomorphism intertwines `PaperLib.LeftCancelSemibrace.rhoFun`. -/
@[simp, grind =] theorem map_rhoFun (e : LeftCancelSemibraceEquiv B C) (b a : B) :
    e (LeftCancelSemibrace.rhoFun b a) = LeftCancelSemibrace.rhoFun (e b) (e a) :=
  e.toLeftCancelSemibraceHom.map_rhoFun b a

/-- Every semibrace isomorphism induces a `YangBaxter.SolEquiv` on associated braid solutions. -/
@[expose] def toSolEquiv (e : LeftCancelSemibraceEquiv B C) :
    _root_.YangBaxter.SolEquiv (LeftCancelSemibrace.toBraidSolution B)
      (LeftCancelSemibrace.toBraidSolution C) where
  toEquiv := e.toAddEquiv.toEquiv
  map_sol :=
    (_root_.YangBaxter.isSolHom_iff _ _ _).mp e.toLeftCancelSemibraceHom.isSolHom_toBraidSolution

@[simp, grind =] theorem toSolEquiv_apply (e : LeftCancelSemibraceEquiv B C) (x : B) :
    e.toSolEquiv x = e x := rfl

variable (B) in
/-- Identity semibrace isomorphism on `B`. -/
@[expose] def refl : LeftCancelSemibraceEquiv B B where
  toAddEquiv := AddEquiv.refl B; map_mul' _ _ := rfl

variable (B) in
theorem refl_def : LeftCancelSemibraceEquiv.refl B =
    { toAddEquiv := AddEquiv.refl B, map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem refl_apply (x : B) : LeftCancelSemibraceEquiv.refl B x = x := rfl

/-- Inverse of a semibrace isomorphism `e : B ≃ C`. -/
@[expose] def symm (e : LeftCancelSemibraceEquiv B C) : LeftCancelSemibraceEquiv C B where
  toAddEquiv := e.toAddEquiv.symm; map_mul' := e.toMulEquiv.symm.map_mul'

theorem symm_def (e : LeftCancelSemibraceEquiv B C) :
    e.symm = { toAddEquiv := e.toAddEquiv.symm, map_mul' := e.toMulEquiv.symm.map_mul' } := rfl

@[simp, grind =] theorem toAddEquiv_symm_apply (e : LeftCancelSemibraceEquiv B C) (y : C) :
    e.toAddEquiv.symm y = e.symm y := rfl

@[grind =] theorem toMulEquiv_symm_apply (e : LeftCancelSemibraceEquiv B C) (y : C) :
    e.toMulEquiv.symm y = e.symm y := rfl

@[simp, grind =] theorem apply_symm_apply (e : LeftCancelSemibraceEquiv B C) (y : C) :
    e (e.symm y) = y := e.toAddEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : LeftCancelSemibraceEquiv B C) (x : B) :
    e.symm (e x) = x := e.toAddEquiv.symm_apply_apply x

@[simp, grind =] theorem symm_symm (e : LeftCancelSemibraceEquiv B C) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of semibrace isomorphisms `e₁ : B ≃ C` and `e₂ : C ≃ D`. -/
@[expose] def trans (e₁ : LeftCancelSemibraceEquiv B C) (e₂ : LeftCancelSemibraceEquiv C D) :
    LeftCancelSemibraceEquiv B D where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'

theorem trans_def (e₁ : LeftCancelSemibraceEquiv B C) (e₂ : LeftCancelSemibraceEquiv C D) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul' } := rfl

@[simp, grind =] theorem trans_apply (e₁ : LeftCancelSemibraceEquiv B C)
    (e₂ : LeftCancelSemibraceEquiv C D) (x : B) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem trans_symm_apply (e₁ : LeftCancelSemibraceEquiv B C)
    (e₂ : LeftCancelSemibraceEquiv C D) (z : D) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Upgrades a bijective semibrace homomorphism `f : B → C` to a
`PaperLib.LeftCancelSemibraceEquiv B C`. -/
@[expose] noncomputable def ofBijective (f : LeftCancelSemibraceHom B C)
    (hf : Function.Bijective f) : LeftCancelSemibraceEquiv B C where
  toAddEquiv := AddEquiv.ofBijective f hf; map_mul' := f.map_mul'

@[simp, grind =] theorem ofBijective_apply (f : LeftCancelSemibraceHom B C)
    (hf : Function.Bijective f) (x : B) : ofBijective f hf x = f x := rfl

/-- Automorphism group structure on `PaperLib.LeftCancelSemibraceEquiv B B` with
`(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (LeftCancelSemibraceEquiv B B) where
  one := refl B; mul e₁ e₂ := e₂.trans e₁; inv := symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel e := ext e.symm_apply_apply

@[simp, grind =] theorem one_apply (x : B) : (1 : LeftCancelSemibraceEquiv B B) x = x := rfl

@[simp, grind =] theorem mul_apply (e₁ e₂ : LeftCancelSemibraceEquiv B B) (x : B) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp, grind =] theorem inv_apply (e : LeftCancelSemibraceEquiv B B) (x : B) :
    e⁻¹ x = e.symm x := rfl

end LeftCancelSemibraceEquiv

/-! ### Section 5: Right-Zero Semibraces and Nontrivial Separation -/

/-- Type wrapper equipping a group `G` with the right-zero addition `x + y = y` while retaining its
group multiplication, forming the **right-zero semibrace** on `G`. -/
structure RightZeroSemibrace (G : Type*) where
  /-- Wraps an element of `G` into `PaperLib.RightZeroSemibrace G`. -/
  of ::
  /-- Extracts the underlying element of `G`. -/
  val : G
  deriving DecidableEq

namespace RightZeroSemibrace

section CarrierAPI
variable {G : Type*}

/-- Extensionality for `PaperLib.RightZeroSemibrace`. -/
@[ext] theorem ext {x y : RightZeroSemibrace G} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Canonical bijection between `PaperLib.RightZeroSemibrace G` and `G`. -/
@[expose] def equiv : RightZeroSemibrace G ≃ G := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
theorem equiv_def : equiv G = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : RightZeroSemibrace G) : equiv G x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = of g := rfl

/-- `Nonempty` instance on `PaperLib.RightZeroSemibrace G`. -/
instance instNonempty [Nonempty G] : Nonempty (RightZeroSemibrace G) :=
  Nonempty.map of (inferInstance : Nonempty G)

/-- `Nontrivial` instance on `PaperLib.RightZeroSemibrace G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (RightZeroSemibrace G) :=
  (equiv G).symm.injective.nontrivial

/-- `Subsingleton` instance on `PaperLib.RightZeroSemibrace G`. -/
instance instSubsingleton [Subsingleton G] : Subsingleton (RightZeroSemibrace G) :=
  (equiv G).injective.subsingleton

/-- `Finite` instance on `PaperLib.RightZeroSemibrace G`. -/
instance instFinite [Finite G] : Finite (RightZeroSemibrace G) :=
  Finite.of_equiv G (equiv G).symm

/-- `Fintype` instance on `PaperLib.RightZeroSemibrace G`. -/
instance instFintype [Fintype G] : Fintype (RightZeroSemibrace G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- Right-zero additive semigroup structure `x + y = y` on `PaperLib.RightZeroSemibrace G`. -/
instance instAddSemigroup : AddSemigroup (RightZeroSemibrace G) where
  add _ y := y; add_assoc _ _ _ := rfl

@[simp, grind =] theorem add_eq (x y : RightZeroSemibrace G) : x + y = y := rfl

/-- `PaperLib.RightZeroSemibrace G` satisfies `AddSemigroup.IsAddRightZeroSemigroup`. -/
theorem isAddRightZeroSemigroup (G : Type*) :
    AddSemigroup.IsAddRightZeroSemigroup (RightZeroSemibrace G) := fun _ _ ↦ rfl

/-- Left cancellativity of addition on `PaperLib.RightZeroSemibrace G` (`y = z → y = z`). -/
instance instIsLeftCancelAdd : IsLeftCancelAdd (RightZeroSemibrace G) where
  add_left_cancel _ _ _ h := h

end CarrierAPI

section GroupAPI
variable {G : Type*} [Group G]

/-- Group structure on `PaperLib.RightZeroSemibrace G` inherited from `G`. -/
instance instGroup : Group (RightZeroSemibrace G) where
  one := of 1; mul x y := of (x.val * y.val); inv x := of x.val⁻¹
  div x y := of (x.val / y.val); npow n x := of (x.val ^ n); zpow n x := of (x.val ^ n)
  mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
  one_mul x := ext (one_mul x.val); mul_one x := ext (mul_one x.val)
  inv_mul_cancel x := ext (inv_mul_cancel x.val); div_eq_mul_inv _ _ := ext (div_eq_mul_inv _ _)
  npow_zero x := ext (pow_zero x.val); npow_succ n x := ext (pow_succ x.val n)
  zpow_zero' x := ext (zpow_zero x.val); zpow_succ' n x := ext (DivInvMonoid.zpow_succ' n x.val)
  zpow_neg' n x := ext (DivInvMonoid.zpow_neg' n x.val)

@[simp, grind =] theorem val_one : (1 : RightZeroSemibrace G).val = 1 := rfl

@[simp, grind =] theorem val_mul (x y : RightZeroSemibrace G) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem val_inv (x : RightZeroSemibrace G) : x⁻¹.val = x.val⁻¹ := rfl

@[simp, grind =] theorem val_div (x y : RightZeroSemibrace G) : (x / y).val = x.val / y.val := rfl

@[simp, grind =] theorem val_pow (x : RightZeroSemibrace G) (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

@[simp, grind =] theorem val_zpow (x : RightZeroSemibrace G) (n : ℤ) :
    (x ^ n).val = x.val ^ n := rfl

variable (G) in
/-- Canonical multiplicative group isomorphism `PaperLib.RightZeroSemibrace G ≃* G`. -/
@[expose] def mulEquiv : RightZeroSemibrace G ≃* G where toEquiv := equiv G; map_mul' _ _ := rfl

variable (G) in
theorem mulEquiv_def : mulEquiv G = { toEquiv := equiv G, map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem mulEquiv_apply (x : RightZeroSemibrace G) : mulEquiv G x = x.val := rfl

@[simp, grind =] theorem mulEquiv_symm_apply (g : G) : (mulEquiv G).symm g = of g := rfl

/-- Left cancellative semibrace structure on `PaperLib.RightZeroSemibrace G` with `x + y = y` and
`addLdiv _ y = y`. -/
instance instLeftCancelSemibrace : LeftCancelSemibrace (RightZeroSemibrace G) where
  mul_add _ _ _ := rfl
  addLdiv _ d := d
  addLdiv_eq a d := (mul_inv_cancel_left a d).symm

/-- On `PaperLib.RightZeroSemibrace G`, `PaperLib.LeftCancelSemibrace.lambdaFun a b = a * b`. -/
@[grind =] theorem lambdaFun_eq (a b : RightZeroSemibrace G) :
    LeftCancelSemibrace.lambdaFun a b = a * b := rfl

/-- On `PaperLib.RightZeroSemibrace G`, `PaperLib.LeftCancelSemibrace.rhoFun b a = 1`. -/
@[simp, grind =] theorem rhoFun_eq (b a : RightZeroSemibrace G) :
    LeftCancelSemibrace.rhoFun b a = 1 := by
  rw [LeftCancelSemibrace.rhoFun_eq_lambdaFun_inv_mul, lambdaFun_eq, inv_mul_cancel]

variable (G) in
/-- On `PaperLib.RightZeroSemibrace G`, `PaperLib.LeftCancelSemibrace.toBraidSolution` sends
`(a, b) ↦ (a * b, 1)`. -/
theorem toBraidSolution_eq :
    LeftCancelSemibrace.toBraidSolution (RightZeroSemibrace G) = fun p ↦ (p.1 * p.2, 1) :=
  funext fun ⟨a, b⟩ ↦ _root_.Prod.ext rfl (rhoFun_eq b a)

/-- Pointwise evaluation `toBraidSolution (RightZeroSemibrace G) (a, b) = (a * b, 1)`. -/
theorem toBraidSolution_apply_eq (a b : RightZeroSemibrace G) :
    LeftCancelSemibrace.toBraidSolution (RightZeroSemibrace G) (a, b) = (a * b, 1) :=
  _root_.Prod.ext rfl (rhoFun_eq b a)

omit [Group G] in
variable (G) in
/-- Every element of `PaperLib.RightZeroSemibrace G` is additively idempotent. -/
theorem idempotents_eq_univ :
    AddRightGroup.idempotents (RightZeroSemibrace G) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ rfl

variable (G) in
/-- When `G` is nontrivial, `PaperLib.RightZeroSemibrace G` admits no compatible `AddGroup`
structure. -/
theorem not_exists_addGroup_of_nontrivial [Nontrivial G] :
    ¬ ∃ inst : AddGroup (RightZeroSemibrace G),
      inst.toAddSemigroup = RightZeroSemibrace.instAddSemigroup := by
  rw [LeftCancelSemibrace.isAddGroup_iff_idempotents_eq_singleton, idempotents_eq_univ]
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : RightZeroSemibrace G)
  have hx_mem : x ∈ (Set.univ : Set (RightZeroSemibrace G)) := trivial
  rw [h, Set.mem_singleton_iff] at hx_mem
  exact hx hx_mem

variable (G) in
/-- When `G` is nontrivial, `PaperLib.RightZeroSemibrace G` admits no compatible `SkewLeftBrace`
structure. -/
theorem not_exists_skewLeftBrace_of_nontrivial [Nontrivial G] :
    ¬ ∃ inst : _root_.SkewLeftBrace (RightZeroSemibrace G),
      inst.toAddSemigroup = RightZeroSemibrace.instAddSemigroup ∧
        inst.toGroup = RightZeroSemibrace.instGroup := by
  rintro ⟨inst, hadd, _⟩
  exact not_exists_addGroup_of_nontrivial G ⟨inst.toAddGroup, hadd⟩

variable (G) in
/-- Canonical group isomorphism `Aut(RightZeroSemibrace G) ≃* MulAut G`: because every map on a
right-zero semigroup preserves addition, semibrace automorphisms of `RightZeroSemibrace G` coincide
with multiplicative automorphisms of `G`. -/
@[expose] def autMulEquiv :
    LeftCancelSemibraceEquiv (RightZeroSemibrace G) (RightZeroSemibrace G) ≃* MulAut G where
  toFun e := (mulEquiv G).symm.trans (e.toMulEquiv.trans (mulEquiv G))
  invFun α :=
    { toAddEquiv :=
        { toFun := fun x ↦ of (α x.val), invFun := fun x ↦ of (α.symm x.val)
          left_inv := fun x ↦ ext (α.symm_apply_apply x.val)
          right_inv := fun x ↦ ext (α.apply_symm_apply x.val), map_add' := fun _ _ ↦ rfl }
      map_mul' := fun x y ↦ ext (α.map_mul x.val y.val) }
  left_inv _ := LeftCancelSemibraceEquiv.ext fun _ ↦ rfl
  right_inv _ := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem autMulEquiv_apply_apply
    (e : LeftCancelSemibraceEquiv (RightZeroSemibrace G) (RightZeroSemibrace G)) (g : G) :
    autMulEquiv G e g = (e (of g)).val := rfl

@[simp, grind =] theorem autMulEquiv_symm_apply_val (α : MulAut G) (x : RightZeroSemibrace G) :
    ((autMulEquiv G).symm α x).val = α x.val := rfl

end GroupAPI
end RightZeroSemibrace

/-- Nontrivial separation witness: `PaperLib.RightZeroSemibrace (Multiplicative (ZMod 2))` is a
nontrivial left cancellative semibrace whose underlying operations admit no compatible
`SkewLeftBrace` (or even `AddGroup`) structure. -/
theorem LeftCancelSemibrace.exists_nontrivial_rightZeroSemibrace_not_skewLeftBrace :
    ∃ (B : Type) (instAdd : AddSemigroup B) (instLC : IsLeftCancelAdd B) (instGrp : Group B)
      (_ : @LeftCancelSemibrace B instAdd instLC instGrp),
      Nontrivial B ∧
        (¬ ∃ sb : _root_.SkewLeftBrace B,
          sb.toAddSemigroup = instAdd ∧ sb.toGroup = instGrp) ∧
        ¬ ∃ ag : AddGroup B, ag.toAddSemigroup = instAdd :=
  ⟨RightZeroSemibrace (Multiplicative (ZMod 2)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    RightZeroSemibrace.not_exists_skewLeftBrace_of_nontrivial (Multiplicative (ZMod 2)),
    RightZeroSemibrace.not_exists_addGroup_of_nontrivial (Multiplicative (ZMod 2))⟩

end PaperLib

end
