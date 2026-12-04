module

public import PaperLib.LinearAlgebra.OperatorScaling.GenericDivisionAlgebra

/-!
# Amitsur's Universal Free Skew Field and Hua's Identity

Constructs Amitsur's universal free skew field `FreeSkewField F X` (`F ⧏ X ⧐`) over any
characteristic-zero field `F` and variable set `X` as the quotient of non-degenerate rational
expressions modulo agreement on common matrix invertibility domains over `AlgebraicClosure F`
(`\label{thm:la-opscaling-skewfield}(1)`). Establishes its `DivisionRing` and `Algebra F`
structures, rational identity characterization, Hua's identity, and the injective `F`-algebra
embedding `FreeAlgebra F X →ₐ[F] FreeSkewField F X`.

## Main declarations

- `amitsurSetoid`, `FreeSkewField`, `toFreeSkewField`, `scalarRingHom`,
  `toFreeSkewField_eq_zero_iff_isRatIdentity`, `zero_ne_one_freeSkewField`, `var`,
  `hua_identity`.

## Source correspondence

- `thm:la-opscaling-skewfield`(1) in `OperatorScaling.tex`.
-/

@[expose] public section

namespace NoncommRatExpr

private lemma evalMatrix_const_eq {F X K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (c : F) :
    (const c : NoncommRatExpr F X).evalMatrix K B =
      some (algebraMap F K c • (1 : Matrix (Fin d) (Fin d) K)) := by
  rw [evalMatrix_def]

private lemma evalMatrix_var_eq {F X K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (x : X) :
    (var x : NoncommRatExpr F X).evalMatrix K B = some (B x) := by
  rw [evalMatrix_def]

private lemma evalMatrix_neg_eq {F X K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    (neg r).evalMatrix K B = (r.evalMatrix K B).map Neg.neg := by
  rw [evalMatrix_def]

private lemma evalMatrix_add_eq {F X K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r₁ r₂ : NoncommRatExpr F X) :
    (add r₁ r₂).evalMatrix K B = match r₁.evalMatrix K B, r₂.evalMatrix K B with
      | some M₁, some M₂ => some (M₁ + M₂) | _, _ => none := by
  rw [evalMatrix_def]; rfl

private lemma evalMatrix_mul_eq {F X K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r₁ r₂ : NoncommRatExpr F X) :
    (mul r₁ r₂).evalMatrix K B = match r₁.evalMatrix K B, r₂.evalMatrix K B with
      | some M₁, some M₂ => some (M₁ * M₂) | _, _ => none := by
  rw [evalMatrix_def]; rfl

/-- Amitsur's equivalence setoid on non-degenerate rational expressions: two expressions are
equivalent when they agree at every common matrix domain point over `AlgebraicClosure F`. -/
def amitsurSetoid (F X : Type*) [Field F] [CharZero F] :
    Setoid { r : NoncommRatExpr F X // r.IsNonDegenerate } where
  r a b := ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), ∀ M₁ M₂,
    a.1.evalMatrix (AlgebraicClosure F) B = some M₁ →
    b.1.evalMatrix (AlgebraicClosure F) B = some M₂ → M₁ = M₂
  iseqv := {
    refl := fun _ _ _ _ _ _ h₁ h₂ ↦ Option.some.inj (h₁.symm.trans h₂)
    symm := fun hab d hd B M₁ M₂ h₁ h₂ ↦ (hab d hd B M₂ M₁ h₂ h₁).symm
    trans := fun h₁₂ h₂₃ ↦ amitsur_rel_trans h₁₂ h₂₃
  }

/-- Definitional expansion of `NoncommRatExpr.amitsurSetoid`. -/
theorem amitsurSetoid_def (F X : Type*) [Field F] [CharZero F] :
    amitsurSetoid F X = {
      r := fun a b ↦ ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), ∀ M₁ M₂,
        a.1.evalMatrix (AlgebraicClosure F) B = some M₁ →
        b.1.evalMatrix (AlgebraicClosure F) B = some M₂ → M₁ = M₂
      iseqv := {
        refl := fun _ _ _ _ _ _ h₁ h₂ ↦ Option.some.inj (h₁.symm.trans h₂)
        symm := fun hab d hd B M₁ M₂ h₁ h₂ ↦ (hab d hd B M₂ M₁ h₂ h₁).symm
        trans := fun h₁₂ h₂₃ ↦ amitsur_rel_trans h₁₂ h₂₃
      }
    } := rfl

end NoncommRatExpr

/-- **Amitsur's Universal Free Skew Field** `F ⧏ X ⧐`,
realized as the quotient of non-degenerate rational expressions over `F` and `X` modulo agreement
on common matrix invertibility domains across `AlgebraicClosure F`. -/
def FreeSkewField (F X : Type*) [Field F] [CharZero F] : Type _ :=
  Quotient (NoncommRatExpr.amitsurSetoid F X)

/-- Definitional expansion of `FreeSkewField`. -/
theorem FreeSkewField_def (F X : Type*) [Field F] [CharZero F] :
    FreeSkewField F X = Quotient (NoncommRatExpr.amitsurSetoid F X) := rfl

namespace NoncommRatExpr

/-- Canonical projection of a non-degenerate rational expression into `FreeSkewField F X`. -/
def toFreeSkewField {F X : Type*} [Field F] [CharZero F]
    (r : { r : NoncommRatExpr F X // r.IsNonDegenerate }) : FreeSkewField F X :=
  Quotient.mk (amitsurSetoid F X) r

/-- Definitional expansion of `NoncommRatExpr.toFreeSkewField`. -/
theorem toFreeSkewField_def {F X : Type*} [Field F] [CharZero F]
    (r : { r : NoncommRatExpr F X // r.IsNonDegenerate }) :
    toFreeSkewField r = Quotient.mk (amitsurSetoid F X) r := rfl

end NoncommRatExpr

namespace FreeSkewField

private lemma isRatIdentity_iff_of_rel {F X : Type*} [Field F] [CharZero F]
    {a b : { r : NoncommRatExpr F X // r.IsNonDegenerate }}
    (hab : (NoncommRatExpr.amitsurSetoid F X).r a b) :
    a.1.IsRatIdentity ↔ b.1.IsRatIdentity :=
  ⟨fun ha d hd B M₂ h₂ ↦ by
      have h12 : (NoncommRatExpr.amitsurSetoid F X).r b
          ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩ :=
        NoncommRatExpr.amitsur_rel_trans
          (r₁ := b) (r₂ := a) (r₃ := ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩)
          ((NoncommRatExpr.amitsurSetoid F X).symm hab)
          (fun d' hd' B' M₁' M₃' h₁' h₃' ↦ by
            rw [NoncommRatExpr.evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₃'
            rw [ha d' hd' B' M₁' h₁', h₃'])
      exact h12 d hd B M₂ 0 h₂ (by simp),
    fun hb d hd B M₁ h₁ ↦ by
      have h12 : (NoncommRatExpr.amitsurSetoid F X).r a
          ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩ :=
        NoncommRatExpr.amitsur_rel_trans
          (r₁ := a) (r₂ := b) (r₃ := ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩) hab
          (fun d' hd' B' M₂' M₃' h₂' h₃' ↦ by
            rw [NoncommRatExpr.evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₃'
            rw [hb d' hd' B' M₂' h₂', h₃'])
      exact h12 d hd B M₁ 0 h₁ (by simp)⟩

/-- Zero element of `FreeSkewField F X`, represented by `NoncommRatExpr.const 0`. -/
instance instZero {F X : Type*} [Field F] [CharZero F] : Zero (FreeSkewField F X) :=
  ⟨Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
    ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩⟩

/-- Multiplicative identity of `FreeSkewField F X`, represented by `NoncommRatExpr.const 1`. -/
instance instOne {F X : Type*} [Field F] [CharZero F] : One (FreeSkewField F X) :=
  ⟨Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
    ⟨.const 1, NoncommRatExpr.isNonDegenerate_const 1⟩⟩

/-- Negation on `FreeSkewField F X`, lifted from `NoncommRatExpr.neg`. -/
instance instNeg {F X : Type*} [Field F] [CharZero F] : Neg (FreeSkewField F X) :=
  ⟨Quotient.map' (fun a ↦ ⟨.neg a.1, a.2.neg⟩) fun a b hab d hd B M₁ M₂ h₁ h₂ ↦ by
    rw [NoncommRatExpr.evalMatrix_neg_eq, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨N₁, hN₁, rfl⟩ := h₁; obtain ⟨N₂, hN₂, rfl⟩ := h₂; rw [hab d hd B N₁ N₂ hN₁ hN₂]⟩

/-- Addition on `FreeSkewField F X`, lifted from `NoncommRatExpr.add`. -/
instance instAdd {F X : Type*} [Field F] [CharZero F] : Add (FreeSkewField F X) :=
  ⟨Quotient.map₂' (fun a b ↦ ⟨.add a.1 b.1, a.2.add b.2⟩)
    fun a₁ a₂ ha b₁ b₂ hb d hd B M₁ M₂ h₁ h₂ ↦ by
      rw [NoncommRatExpr.evalMatrix_add_eq] at h₁ h₂
      cases ha₁ : a₁.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb₁ : b₁.1.evalMatrix (AlgebraicClosure F) B <;>
          rw [ha₁, hb₁] at h₁ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁
      cases ha₂ : a₂.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb₂ : b₂.1.evalMatrix (AlgebraicClosure F) B <;>
          rw [ha₂, hb₂] at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₂
      rw [← h₁, ← h₂, ha d hd B _ _ ha₁ ha₂, hb d hd B _ _ hb₁ hb₂]⟩

/-- Multiplication on `FreeSkewField F X`, lifted from `NoncommRatExpr.mul`. -/
instance instMul {F X : Type*} [Field F] [CharZero F] : Mul (FreeSkewField F X) :=
  ⟨Quotient.map₂' (fun a b ↦ ⟨.mul a.1 b.1, a.2.mul b.2⟩)
    fun a₁ a₂ ha b₁ b₂ hb d hd B M₁ M₂ h₁ h₂ ↦ by
      rw [NoncommRatExpr.evalMatrix_mul_eq] at h₁ h₂
      cases ha₁ : a₁.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb₁ : b₁.1.evalMatrix (AlgebraicClosure F) B <;>
          rw [ha₁, hb₁] at h₁ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁
      cases ha₂ : a₂.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb₂ : b₂.1.evalMatrix (AlgebraicClosure F) B <;>
          rw [ha₂, hb₂] at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₂
      rw [← h₁, ← h₂, ha d hd B _ _ ha₁ ha₂, hb d hd B _ _ hb₁ hb₂]⟩

/-- Unitary associative ring structure on `FreeSkewField F X` with aligned scalar casts. -/
instance instRing {F X : Type*} [Field F] [CharZero F] : Ring (FreeSkewField F X) where
  toZero := instZero; toOne := instOne; toNeg := instNeg; toAdd := instAdd; toMul := instMul
  add_assoc := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
      cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : b.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hc : c.1.evalMatrix (AlgebraicClosure F) B <;> simp_all [add_assoc]
  zero_add := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  add_zero := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  add_comm := Quotient.ind₂ fun a b ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;>
      cases hb : b.1.evalMatrix (AlgebraicClosure F) B <;> simp_all [add_comm]
  neg_add_cancel := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  mul_assoc := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
      cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : b.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hc : c.1.evalMatrix (AlgebraicClosure F) B <;> simp_all [Matrix.mul_assoc]
  one_mul := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  mul_one := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  left_distrib := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
      cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : b.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hc : c.1.evalMatrix (AlgebraicClosure F) B <;> simp_all [Matrix.mul_add]
  right_distrib := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
      cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : b.1.evalMatrix (AlgebraicClosure F) B <;>
        cases hc : c.1.evalMatrix (AlgebraicClosure F) B <;> simp_all [Matrix.add_mul]
  zero_mul := Quotient.ind fun a ↦ Quotient.sound fun _ _ B M₁ M₂ h₁ h₂ ↦ by
    rw [NoncommRatExpr.evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₂; subst h₂
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  mul_zero := Quotient.ind fun a ↦ Quotient.sound fun _ _ B M₁ M₂ h₁ h₂ ↦ by
    rw [NoncommRatExpr.evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₂; subst h₂
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  natCast n := Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
    ⟨.const (n : F), NoncommRatExpr.isNonDegenerate_const (n : F)⟩
  natCast_zero := by simp only [Nat.cast_zero]; rfl
  natCast_succ _ := Quotient.sound fun _ _ _ _ _ h₁ h₂ ↦ by simp_all [add_smul]
  intCast z := Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
    ⟨.const (z : F), NoncommRatExpr.isNonDegenerate_const (z : F)⟩
  intCast_ofNat _ := by simp only [Int.cast_natCast]; rfl
  intCast_negSucc _ := Quotient.sound fun _ _ _ _ _ h₁ h₂ ↦ by
    rw [NoncommRatExpr.evalMatrix_const_eq, Int.cast_negSucc, map_neg, Option.some.injEq] at h₁
    rw [NoncommRatExpr.evalMatrix_neg_eq, NoncommRatExpr.evalMatrix_const_eq, Option.map_some,
      Option.some.injEq] at h₂
    rw [← h₁, ← h₂, neg_smul]
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Embedding of scalars `F →+* FreeSkewField F X`. -/
noncomputable def scalarRingHom (F X : Type*) [Field F] [CharZero F] :
    F →+* FreeSkewField F X where
  toFun c := Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
    ⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩
  map_zero' := rfl; map_one' := rfl
  map_add' _ _ := Quotient.sound fun _ _ _ _ _ h₁ h₂ ↦ by simp_all [add_smul]
  map_mul' _ _ := Quotient.sound fun _ _ _ _ _ h₁ h₂ ↦ by
    rw [NoncommRatExpr.evalMatrix_const_eq, map_mul, Option.some.injEq] at h₁
    rw [NoncommRatExpr.evalMatrix_mul_eq, NoncommRatExpr.evalMatrix_const_eq,
      NoncommRatExpr.evalMatrix_const_eq, Option.some.injEq] at h₂
    rw [← h₁, ← h₂, smul_mul_smul_comm, mul_one]

/-- Definitional expansion of `FreeSkewField.scalarRingHom`. -/
theorem scalarRingHom_def (F X : Type*) [Field F] [CharZero F] (c : F) :
    scalarRingHom F X c =
      Quotient.mk (NoncommRatExpr.amitsurSetoid F X)
        ⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩ := rfl

/-- Central `F`-algebra structure on `FreeSkewField F X` via `scalarRingHom`. -/
noncomputable instance instAlgebra {F X : Type*} [Field F] [CharZero F] :
    Algebra F (FreeSkewField F X) where
  algebraMap.toFun c := NoncommRatExpr.toFreeSkewField
    ⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩
  algebraMap.map_zero' := rfl
  algebraMap.map_one' := rfl
  algebraMap.map_add' := (scalarRingHom F X).map_add'
  algebraMap.map_mul' := (scalarRingHom F X).map_mul'
  commutes' _ := Quotient.ind fun a ↦ Quotient.sound fun _ _ B _ _ h₁ h₂ ↦ by
    cases ha : a.1.evalMatrix (AlgebraicClosure F) B <;> simp_all
  smul c x := NoncommRatExpr.toFreeSkewField
    ⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩ * x
  smul_def' _ _ := rfl

/-- Totalized multiplicative inversion on `FreeSkewField F X`, sending `0` to `0`. -/
noncomputable instance instInv {F X : Type*} [Field F] [CharZero F] :
    Inv (FreeSkewField F X) :=
  ⟨Quotient.map'
    (fun a : { r : NoncommRatExpr F X // r.IsNonDegenerate } ↦
      @dite _ a.1.IsRatIdentity (Classical.propDecidable _)
        (fun _ ↦ ⟨.const 0, NoncommRatExpr.isNonDegenerate_const 0⟩)
        (fun h ↦ ⟨.inv a.1, NoncommRatExpr.isNonDegenerate_inv_of_not_isRatIdentity h⟩))
    fun a b hab ↦ by
      change (NoncommRatExpr.amitsurSetoid F X).r
        (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate } a.1.IsRatIdentity
          (Classical.propDecidable _) _ _)
        (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate } b.1.IsRatIdentity
          (Classical.propDecidable _) _ _)
      by_cases ha : a.1.IsRatIdentity
      · rw [dite_eq_left ha, dite_eq_left ((isRatIdentity_iff_of_rel hab).mp ha)]
      · rw [dite_eq_right ha, dite_eq_right (fun h ↦ ha ((isRatIdentity_iff_of_rel hab).mpr h))]
        intro d hd B N₁ N₂ h₁ h₂
        obtain ⟨M₁, hM₁, _, rfl⟩ := (NoncommRatExpr.evalMatrix_inv_eq_some_iff _ _ _ _).mp h₁
        obtain ⟨M₂, hM₂, _, rfl⟩ := (NoncommRatExpr.evalMatrix_inv_eq_some_iff _ _ _ _).mp h₂
        rw [hab d hd B M₁ M₂ hM₁ hM₂]⟩

private lemma scalarRingHom_inv_eq {F X : Type*} [Field F] [CharZero F] (c : F) :
    scalarRingHom F X c⁻¹ = (scalarRingHom F X c)⁻¹ := by
  by_cases hc : c = 0
  · subst hc; rw [inv_zero, map_zero]
    have hz : (NoncommRatExpr.const 0 : NoncommRatExpr F X).IsRatIdentity := by
      rw [NoncommRatExpr.isRatIdentity_def]; intro _ _ _ _ hM; simpa using hM.symm
    apply Quotient.sound
    change (NoncommRatExpr.amitsurSetoid F X).r ⟨.const 0, _⟩
      (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate }
        (NoncommRatExpr.const 0 : NoncommRatExpr F X).IsRatIdentity (Classical.propDecidable _) _ _)
    rw [dite_eq_left hz]
  · have hnot : ¬ (NoncommRatExpr.const c : NoncommRatExpr F X).IsRatIdentity := fun hid ↦ by
      rw [NoncommRatExpr.isRatIdentity_def] at hid
      have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (AlgebraicClosure F) ↦ M 0 0)
        (hid 1 le_rfl (fun _ ↦ 0) (algebraMap F (AlgebraicClosure F) c • 1) (by simp))
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
        map_eq_zero] at h1
      exact hc h1
    apply Quotient.sound
    change (NoncommRatExpr.amitsurSetoid F X).r ⟨.const c⁻¹, _⟩
      (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate }
        (NoncommRatExpr.const c : NoncommRatExpr F X).IsRatIdentity (Classical.propDecidable _) _ _)
    rw [dite_eq_right hnot]
    intro d _ B M₁ M₂ h₁ h₂
    rw [NoncommRatExpr.evalMatrix_const_eq, map_inv₀, Option.some.injEq] at h₁
    obtain ⟨M', hM', _, rfl⟩ := (NoncommRatExpr.evalMatrix_inv_eq_some_iff _ _ _ _).mp h₂
    rw [NoncommRatExpr.evalMatrix_const_eq, Option.some.injEq] at hM'
    subst h₁; subst hM'
    have hmul : (algebraMap F (AlgebraicClosure F) c)⁻¹ •
        (1 : Matrix (Fin d) (Fin d) (AlgebraicClosure F)) *
        (algebraMap F (AlgebraicClosure F) c • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ ((map_ne_zero _).mpr hc), one_smul]
    exact Matrix.inv_eq_left_inv hmul ▸ rfl

/-- Division ring structure on Amitsur's universal free skew field `FreeSkewField F X`, aligned
so that `DivisionRing.toRatAlgebra` agrees definitionally with `instAlgebra` at `F = ℚ`. -/
noncomputable instance instDivisionRing {F X : Type*} [Field F] [CharZero F] :
    DivisionRing (FreeSkewField F X) where
  toRing := instRing
  toInv := instInv
  exists_pair_ne := ⟨0, 1, fun h01 ↦ by
    have hrel := Quotient.exact h01
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (AlgebraicClosure F) ↦ M 0 0)
      (hrel 1 le_rfl (fun _ ↦ 0) 0 1 (by simp) (by simp))
    simp at h1⟩
  mul_inv_cancel := Quotient.ind fun a ha_ne ↦ by
    have hnot : ¬ a.1.IsRatIdentity := fun hid ↦ ha_ne <| Quotient.sound fun d hd B M₁ M₂ h₁ h₂ ↦ by
      rw [NoncommRatExpr.isRatIdentity_def] at hid
      rw [NoncommRatExpr.evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₂
      rw [hid d hd B M₁ h₁, h₂]
    apply Quotient.sound
    change (NoncommRatExpr.amitsurSetoid F X).r
      ⟨a.1.mul (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate } a.1.IsRatIdentity
        (Classical.propDecidable _) _ _).1, _⟩ _
    intro d _ B P₁ P₂ h₁ h₂; dsimp only at h₁
    rw [dite_eq_right hnot, NoncommRatExpr.evalMatrix_mul_eq] at h₁
    cases hMa : a.1.evalMatrix (AlgebraicClosure F) B <;>
      cases hInv : (NoncommRatExpr.inv a.1).evalMatrix (AlgebraicClosure F) B <;>
      rw [hMa, hInv] at h₁ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁
    obtain ⟨M', hM', hu, rfl⟩ := (NoncommRatExpr.evalMatrix_inv_eq_some_iff _ _ _ _).mp hInv
    cases Option.some.inj (hMa.symm.trans hM')
    rw [NoncommRatExpr.evalMatrix_const_eq, map_one, one_smul, Option.some.injEq] at h₂
    rw [← h₁, ← h₂, Matrix.mul_nonsing_inv _ hu]
  inv_zero := by
    simpa only [map_zero, inv_zero] using (scalarRingHom_inv_eq (F := F) (X := X) 0).symm
  nnratCast q := NoncommRatExpr.toFreeSkewField
    ⟨.const (q : F), NoncommRatExpr.isNonDegenerate_const (q : F)⟩
  nnratCast_def q := by
    change scalarRingHom F X q = (q.num : FreeSkewField F X) * (q.den : FreeSkewField F X)⁻¹
    rw [NNRat.cast_def, div_eq_mul_inv, map_mul, map_natCast, scalarRingHom_inv_eq, map_natCast]
  ratCast q := NoncommRatExpr.toFreeSkewField
    ⟨.const (q : F), NoncommRatExpr.isNonDegenerate_const (q : F)⟩
  ratCast_def q := by
    change scalarRingHom F X q = (q.num : FreeSkewField F X) * (q.den : FreeSkewField F X)⁻¹
    rw [Rat.cast_def, div_eq_mul_inv, map_mul, map_intCast, scalarRingHom_inv_eq, map_natCast]
  nnqsmul q x := NoncommRatExpr.toFreeSkewField
    ⟨.const (q : F), NoncommRatExpr.isNonDegenerate_const (q : F)⟩ * x
  nnqsmul_def _ _ := rfl
  qsmul q x := NoncommRatExpr.toFreeSkewField
    ⟨.const (q : F), NoncommRatExpr.isNonDegenerate_const (q : F)⟩ * x
  qsmul_def _ _ := rfl

end FreeSkewField

namespace NoncommRatExpr

/-- **Rational Identity Criterion**: a non-degenerate
rational expression vanishes in `FreeSkewField F X` if and only if it is a rational matrix identity
across all `d ≥ 1` over `AlgebraicClosure F`. -/
theorem toFreeSkewField_eq_zero_iff_isRatIdentity {F X : Type*} [Field F] [CharZero F]
    (r : { r : NoncommRatExpr F X // r.IsNonDegenerate }) :
    toFreeSkewField r = 0 ↔ r.1.IsRatIdentity := by
  change Quotient.mk (amitsurSetoid F X) r =
      Quotient.mk (amitsurSetoid F X) ⟨.const 0, isNonDegenerate_const 0⟩ ↔ r.1.IsRatIdentity
  rw [Quotient.eq, isRatIdentity_def]
  refine ⟨fun h0 d hd B M hM ↦ h0 d hd B M 0 hM (by simp), fun hr d hd B M₁ M₂ h₁ h₂ ↦ ?_⟩
  rw [evalMatrix_const_eq, map_zero, zero_smul, Option.some.injEq] at h₂; rw [hr d hd B M₁ h₁, h₂]

end NoncommRatExpr

namespace FreeSkewField

/-- `0 ≠ 1` in `FreeSkewField F X`. -/
theorem zero_ne_one_freeSkewField (F X : Type*) [Field F] [CharZero F] :
    (0 : FreeSkewField F X) ≠ (1 : FreeSkewField F X) := zero_ne_one

/-- Characteristic-zero instance on `FreeSkewField F X` inherited from `F`. -/
instance instCharZero {F X : Type*} [Field F] [CharZero F] : CharZero (FreeSkewField F X) :=
  (RingHom.charZero_iff (algebraMap F (FreeSkewField F X)).injective).mp inferInstance

-- Over `ℚ`, `FreeSkewField.instAlgebra` and `DivisionRing.toRatAlgebra` are definitionally equal.
example (X : Type*) :
    (DivisionRing.toRatAlgebra : Algebra ℚ (FreeSkewField ℚ X)) = instAlgebra := by
  with_implicit rfl

/-- Canonical variable generator `x ↦ var x` in `FreeSkewField F X`. -/
def var (F : Type*) {X : Type*} [Field F] [CharZero F] (x : X) : FreeSkewField F X :=
  NoncommRatExpr.toFreeSkewField ⟨.var x, NoncommRatExpr.isNonDegenerate_var x⟩

/-- Definitional expansion of `FreeSkewField.var`. -/
theorem var_def (F : Type*) {X : Type*} [Field F] [CharZero F] (x : X) :
    var F x = NoncommRatExpr.toFreeSkewField ⟨.var x, NoncommRatExpr.isNonDegenerate_var x⟩ := rfl

/-- **Hua's Identity** in `FreeSkewField F X`:
`(x + x * y⁻¹ * x)⁻¹ = x⁻¹ - (x + y)⁻¹` whenever `x`, `y`, `x + y`, and `x + x * y⁻¹ * x` are
nonzero. -/
theorem hua_identity {F X : Type*} [Field F] [CharZero F] {x y : FreeSkewField F X}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) (h : x + x * y⁻¹ * x ≠ 0) :
    (x + x * y⁻¹ * x)⁻¹ = x⁻¹ - (x + y)⁻¹ := by
  have hprod : (x + x * y⁻¹ * x) * (x⁻¹ - (x + y)⁻¹) = 1 := by
    have hfactor : x + x * y⁻¹ * x = x * y⁻¹ * (x + y) := by
      rw [mul_add, mul_assoc x y⁻¹ y, inv_mul_cancel₀ hy, mul_one, add_comm]
    calc (x + x * y⁻¹ * x) * (x⁻¹ - (x + y)⁻¹)
        = (x + x * y⁻¹ * x) * x⁻¹ - (x * y⁻¹ * (x + y)) * (x + y)⁻¹ := by rw [mul_sub, ← hfactor]
      _ = (x * x⁻¹ + x * y⁻¹ * (x * x⁻¹)) - x * y⁻¹ * ((x + y) * (x + y)⁻¹) := by
          rw [add_mul, mul_assoc (x * y⁻¹) x x⁻¹, mul_assoc (x * y⁻¹) (x + y) (x + y)⁻¹]
      _ = 1 := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ hxy, mul_one, add_sub_cancel_right]
  exact (mul_left_cancel₀ h (hprod.trans (mul_inv_cancel₀ h).symm)).symm

end FreeSkewField

namespace FreeAlgebra

/-- Canonical `F`-algebra homomorphism `FreeAlgebra F X →ₐ[F] FreeSkewField F X`. -/
noncomputable def toFreeSkewField {F X : Type*} [Field F] [CharZero F] :
    FreeAlgebra F X →ₐ[F] FreeSkewField F X :=
  FreeAlgebra.lift F (FreeSkewField.var F)

/-- Definitional expansion of `FreeAlgebra.toFreeSkewField`. -/
theorem toFreeSkewField_def {F X : Type*} [Field F] [CharZero F] :
    (toFreeSkewField : FreeAlgebra F X →ₐ[F] FreeSkewField F X) =
      FreeAlgebra.lift F (FreeSkewField.var F) := rfl

@[simp] theorem toFreeSkewField_ι {F X : Type*} [Field F] [CharZero F] (x : X) :
    toFreeSkewField (FreeAlgebra.ι F x) = FreeSkewField.var F x :=
  FreeAlgebra.lift_ι_apply _ x

private lemma exists_ratExpr_of_freeAlgebra {F X : Type*} [Field F] [CharZero F]
    (p : FreeAlgebra F X) :
    ∃ r : { r : NoncommRatExpr F X // r.IsNonDegenerate },
      NoncommRatExpr.toFreeSkewField r = toFreeSkewField p ∧
      ∀ d (B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)),
        r.1.evalMatrix (AlgebraicClosure F) B = some (FreeAlgebra.lift F B p) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨⟨.const c, NoncommRatExpr.isNonDegenerate_const c⟩,
      (AlgHom.commutes toFreeSkewField c).symm, fun d B ↦ ?_⟩
    rw [NoncommRatExpr.evalMatrix_const_eq, Option.some.injEq]
    ext i j; by_cases hij : i = j <;> simp [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, hij]
  | grade1 x =>
    exact ⟨⟨.var x, NoncommRatExpr.isNonDegenerate_var x⟩,
      by rw [toFreeSkewField_ι]; rfl, fun _ _ ↦ by simp⟩
  | add p₁ p₂ ih1 ih2 =>
    obtain ⟨r₁, hr₁_eq, hr₁_ev⟩ := ih1; obtain ⟨r₂, hr₂_eq, hr₂_ev⟩ := ih2
    exact ⟨⟨.add r₁.1 r₂.1, r₁.2.add r₂.2⟩,
      (map_add toFreeSkewField p₁ p₂ ▸ hr₁_eq ▸ hr₂_eq ▸ rfl),
      fun d B ↦ by rw [NoncommRatExpr.evalMatrix_add_eq, hr₁_ev, hr₂_ev, map_add]⟩
  | mul p₁ p₂ ih1 ih2 =>
    obtain ⟨r₁, hr₁_eq, hr₁_ev⟩ := ih1; obtain ⟨r₂, hr₂_eq, hr₂_ev⟩ := ih2
    exact ⟨⟨.mul r₁.1 r₂.1, r₁.2.mul r₂.2⟩,
      (map_mul toFreeSkewField p₁ p₂ ▸ hr₁_eq ▸ hr₂_eq ▸ rfl),
      fun d B ↦ by rw [NoncommRatExpr.evalMatrix_mul_eq, hr₁_ev, hr₂_ev, map_mul]⟩

/-- **Faithful Embedding of `FreeAlgebra F X` into `FreeSkewField F X`**. -/
theorem toFreeSkewField_injective {F X : Type*} [Field F] [CharZero F] :
    Function.Injective (toFreeSkewField : FreeAlgebra F X →ₐ[F] FreeSkewField F X) := by
  rw [injective_iff_map_eq_zero]; intro p hp0; by_contra hp_ne
  let d := p.totalDegree + 1
  obtain ⟨B₀, hB₀⟩ :=
    Matrix.exists_matrix_eval_ne_zero_of_gt_half_degree (d := d) (by omega) hp_ne le_rfl
  let B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F) :=
    fun x ↦ (B₀ x).map (algebraMap F (AlgebraicClosure F))
  let mapMat : Matrix (Fin d) (Fin d) F →ₐ[F] Matrix (Fin d) (Fin d) (AlgebraicClosure F) := {
    toRingHom := RingHom.mapMatrix (algebraMap F (AlgebraicClosure F))
    commutes' := fun c ↦ by
      ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
  }
  have hcomp : FreeAlgebra.lift F B = mapMat.comp (FreeAlgebra.lift F B₀) := by
    apply FreeAlgebra.hom_ext; ext x i j; simp [B, mapMat]
  have hB_ne : FreeAlgebra.lift F B p ≠ 0 := by
    rw [hcomp, AlgHom.comp_apply]; intro h0; apply hB₀
    ext i j; apply (algebraMap F (AlgebraicClosure F)).injective
    simpa [mapMat] using congrArg (fun M ↦ M i j) h0
  obtain ⟨r, hr_eq, hr_ev⟩ := exists_ratExpr_of_freeAlgebra p
  rw [← hr_eq, NoncommRatExpr.toFreeSkewField_eq_zero_iff_isRatIdentity,
    NoncommRatExpr.isRatIdentity_def] at hp0
  exact hB_ne (hp0 d (by omega) B _ (hr_ev d B))

end FreeAlgebra

namespace NoncommRatExpr

/-- Projection of a scalar constant into `FreeSkewField F X`. -/
theorem toFreeSkewField_const {F X : Type*} [Field F] [CharZero F] (c : F)
    (h : (const c : NoncommRatExpr F X).IsNonDegenerate) :
    toFreeSkewField ⟨const c, h⟩ = algebraMap F (FreeSkewField F X) c := rfl

/-- Projection of a formal negation into `FreeSkewField F X`. -/
theorem toFreeSkewField_neg {F X : Type*} [Field F] [CharZero F] {s : NoncommRatExpr F X}
    (hs : s.IsNonDegenerate) (h : (neg s).IsNonDegenerate) :
    toFreeSkewField ⟨neg s, h⟩ = -toFreeSkewField ⟨s, hs⟩ := rfl

/-- Projection of a formal sum into `FreeSkewField F X`. -/
theorem toFreeSkewField_add {F X : Type*} [Field F] [CharZero F]
    {s₁ s₂ : NoncommRatExpr F X} (h₁ : s₁.IsNonDegenerate) (h₂ : s₂.IsNonDegenerate)
    (h : (add s₁ s₂).IsNonDegenerate) :
    toFreeSkewField ⟨add s₁ s₂, h⟩ =
      toFreeSkewField ⟨s₁, h₁⟩ + toFreeSkewField ⟨s₂, h₂⟩ := rfl

/-- Projection of a formal product into `FreeSkewField F X`. -/
theorem toFreeSkewField_mul {F X : Type*} [Field F] [CharZero F]
    {s₁ s₂ : NoncommRatExpr F X} (h₁ : s₁.IsNonDegenerate) (h₂ : s₂.IsNonDegenerate)
    (h : (mul s₁ s₂).IsNonDegenerate) :
    toFreeSkewField ⟨mul s₁ s₂, h⟩ =
      toFreeSkewField ⟨s₁, h₁⟩ * toFreeSkewField ⟨s₂, h₂⟩ := rfl

/-- Projection of a formal inverse into `FreeSkewField F X`. -/
theorem toFreeSkewField_inv {F X : Type*} [Field F] [CharZero F] {s : NoncommRatExpr F X}
    (hs : s.IsNonDegenerate) (hnot : ¬ s.IsRatIdentity) (h : (inv s).IsNonDegenerate) :
    (toFreeSkewField ⟨s, hs⟩)⁻¹ = toFreeSkewField ⟨inv s, h⟩ := by
  apply Quotient.sound
  change (amitsurSetoid F X).r
    (@dite { r : NoncommRatExpr F X // r.IsNonDegenerate } s.IsRatIdentity
      (Classical.propDecidable _) _ _) ⟨inv s, h⟩
  rw [dite_eq_right hnot]

end NoncommRatExpr

-- Verify `FreeAlgebra.toFreeSkewField_ι` rewrites cleanly at `F = ℚ` with no `Algebra ℚ` diamond.
example {X : Type*} (x : X) :
    FreeAlgebra.toFreeSkewField (FreeAlgebra.ι ℚ x) = FreeSkewField.var ℚ x := by
  rw [FreeAlgebra.toFreeSkewField_ι]
