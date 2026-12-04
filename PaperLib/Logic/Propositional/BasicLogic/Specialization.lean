module

public import PaperLib.Logic.Propositional.BasicLogic.TAlgebra
public import PaperLib.Logic.NonClassical.MVAlgebra

import Mathlib.Algebra.Group.Ext

/-!
# MV-Algebra, Gödel-Algebra, and Boolean Specializations of BL-Algebras

This module develops the principal subvarieties of Hájek's Basic Logic algebras (`BLAlgebra`):
involutive BL-algebras (`BLAlgebra.IsMVAlgebra`), idempotent BL-algebras
(`BLAlgebra.IsGodelAlgebra`), and their Boolean intersection. We introduce the induced Łukasiewicz
sum `BLAlgebra.blAdd`, prove the order and residuation characterizations of `BLAlgebra.IsMVAlgebra`
and `BLAlgebra.IsGodelAlgebra` together with invariance under `BLEquiv`, establish the bidirectional
algebraic equivalence with Chang's `MVAlgebra` (both on `MVAlgebra.AsResiduatedLattice` with
homomorphism equivalence `MVAlgebra.mvHomEquivBLHom` and directly via `MVAlgebra.toBLAlgebra` with
mutual-inverse round-trip identities), bridge Gödel BL-algebras to prelinear `HeytingAlgebra`s and
involutive Gödel BL-algebras to `BooleanAlgebra`s, and separate the subvarieties via the Łukasiewicz
and Gödel `t`-algebras on `[0, 1]`.

## Main declarations

- `BLAlgebra.ext`: extensionality of `BLAlgebra` structures with identical order and multiplication.
- `BLAlgebra.IsMVAlgebra`, `BLAlgebra.blAdd`, `BLAlgebra.IsGodelAlgebra`: involutive negation
  predicate, induced Łukasiewicz sum `a ⊕ b = neg (neg a * neg b)`, and idempotent multiplication
  predicate on a `BLAlgebra`.
- `BLAlgebra.isMVAlgebra_iff_neg_neg_le`, `BLAlgebra.isMVAlgebra_iff_resid_resid_eq_sup`,
  `BLEquiv.isMVAlgebra_iff`, `BLEquiv.isGodelAlgebra_iff`: equational characterizations and
  isomorphism invariance.
- `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.instZeroAsResiduatedLattice`,
  `MVAlgebra.instBLAlgebraAsResiduatedLattice`, `MVAlgebra.toBLAlgebra`,
  `MVAlgebra.toMVAlgebra_toBLAlgebra`, `BLAlgebra.IsMVAlgebra.toBLAlgebra_toMVAlgebra`,
  `MVAlgebra.mvHomEquivBLHom`: bidirectional equivalence between involutive `BLAlgebra`s and Chang
  `MVAlgebra`s, together with the bijection between `MVHom` and `BLHom`.
- `BLAlgebra.isGodelAlgebra_iff_mul_eq_inf`, `BLAlgebra.isGodelAlgebra_iff_le_mul_self`,
  `BLAlgebra.IsGodelAlgebra.toHeytingAlgebra`, `BLAlgebra.isGodelAlgebra_toBLAlgebra`:
  characterizations of Gödel BL-algebras and bidirectional bridge to prelinear `HeytingAlgebra`s.
- `BLAlgebra.isMVAlgebra_and_isGodelAlgebra_iff_sup_neg_eq_one`,
  `BLAlgebra.IsMVAlgebra.toBooleanAlgebra`, `BLAlgebra.isMVAlgebra_booleanAlgebra`,
  `BLAlgebra.isGodelAlgebra_booleanAlgebra`: Boolean intersection of the MV and Gödel subvarieties.
- `BLAlgebra.isMVAlgebra_tAlgebra_lukasiewicz`, `BLAlgebra.not_isGodelAlgebra_tAlgebra_lukasiewicz`,
  `BLAlgebra.isGodelAlgebra_tAlgebra_godel`, `BLAlgebra.not_isMVAlgebra_tAlgebra_godel`:
  unit-interval separation and `[Nontrivial]` witnesses.
-/

public section

namespace PaperLib

section Extensionality
namespace BLAlgebra

/-- Two `BLAlgebra` structures on the same carrier `L` are equal whenever they induce the same
lattice order `≤` and the same monoid multiplication `*`. -/
@[ext]
theorem ext {L : Type*} {B₁ B₂ : BLAlgebra L}
    (hle : ∀ a b : L, B₁.le a b ↔ B₂.le a b)
    (hmul : ∀ a b : L, B₁.mul a b = B₂.mul a b) : B₁ = B₂ := by
  have hlat : B₁.toLattice = B₂.toLattice := Lattice.ext hle
  cases B₁ with | @mk lat₁ bdd₁ mon₁ z₁ hzb₁ _ res₁ hres₁ _ _ =>
  cases B₂ with | @mk lat₂ bdd₂ mon₂ z₂ hzb₂ _ res₂ hres₂ _ _ =>
  dsimp only at hlat hmul
  subst hlat
  let _ := lat₁.toPartialOrder
  have hbdd : bdd₁ = bdd₂ := Subsingleton.elim bdd₁ bdd₂
  subst hbdd
  have hz : z₁ = z₂ := by cases z₁; cases z₂; exact congrArg Zero.mk (hzb₁.trans hzb₂.symm)
  subst hz
  have hmon : mon₁ = mon₂ := CommMonoid.ext (funext fun a ↦ funext fun b ↦ hmul a b)
  subst hmon
  have hres : res₁ = res₂ := funext fun a ↦ funext fun b ↦
    le_antisymm
      ((hres₂ a b (res₁ a b)).mpr ((hres₁ a b (res₁ a b)).mp le_rfl))
      ((hres₁ a b (res₂ a b)).mpr ((hres₂ a b (res₂ a b)).mp le_rfl))
  subst hres; rfl

end BLAlgebra
end Extensionality

section SpecializationsAndCharacterizations
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

variable (L) in
/-- A BL-algebra `L` is an MV-algebra (in the BL-algebra presentation) if its residual negation
`neg a = a ↠ 0` is involutive: `neg (neg a) = a` for all `a ∈ L`. -/
@[expose]
def IsMVAlgebra : Prop := ∀ a : L, neg (neg a) = a

/-- Unfolding characterization of `BLAlgebra.IsMVAlgebra` as involutivity `neg (neg a) = a` for all
`a : L`. -/
@[grind =]
lemma isMVAlgebra_iff : IsMVAlgebra L ↔ ∀ a : L, neg (neg a) = a := Iff.rfl

/-- Induced Łukasiewicz sum `a ⊕ b = neg (neg a * neg b)` in a BL-algebra. -/
@[expose]
def blAdd (a b : L) : L := neg (neg a * neg b)

/-- Definitional unfolding of the induced Łukasiewicz sum `BLAlgebra.blAdd`:
`blAdd a b = neg (neg a * neg b)`. -/
@[grind =]
lemma blAdd_def (a b : L) : blAdd a b = neg (neg a * neg b) := rfl

variable (L) in
/-- A BL-algebra `L` is a Gödel algebra (prelinear Heyting algebra) if its monoid multiplication is
idempotent: `a * a = a` for all `a ∈ L`. -/
@[expose]
def IsGodelAlgebra : Prop := ∀ a : L, a * a = a

/-- Unfolding characterization of `BLAlgebra.IsGodelAlgebra` as multiplicative idempotence
`a * a = a` for all `a : L`. -/
@[grind =]
lemma isGodelAlgebra_iff : IsGodelAlgebra L ↔ ∀ a : L, a * a = a := Iff.rfl

/-- A BL-algebra `L` is an MV-algebra if and only if `neg (neg a) ≤ a` for all `a ∈ L`. -/
theorem isMVAlgebra_iff_neg_neg_le : IsMVAlgebra L ↔ ∀ a : L, neg (neg a) ≤ a :=
  ⟨fun h a ↦ (h a).le, fun h a ↦ le_antisymm (h a) (le_neg_neg a)⟩

/-- In an involutive BL-algebra, residual negation reverses order: `neg a ≤ neg b ↔ b ≤ a`. -/
theorem IsMVAlgebra.neg_le_neg_iff (h : IsMVAlgebra L) {a b : L} : neg a ≤ neg b ↔ b ≤ a :=
  ⟨fun hab ↦ by rw [← h b, ← h a]; exact neg_anti hab, neg_anti⟩

/-- In an involutive BL-algebra, `a ↠ b = neg (a * neg b)` for all `a, b ∈ L`. -/
theorem IsMVAlgebra.resid_eq_neg_mul_neg (h : IsMVAlgebra L) (a b : L) :
    (a ↠ b) = neg (a * neg b) := by
  rw [eq_neg_iff]; intro c; rw [le_resid_iff, ← mul_assoc, ← le_neg_iff, h b]

/-- De Morgan law for lattice meet in an involutive BL-algebra: `neg (a ⊓ b) = neg a ⊔ neg b`. -/
theorem IsMVAlgebra.neg_inf (h : IsMVAlgebra L) (a b : L) : neg (a ⊓ b) = neg a ⊔ neg b := by
  have hsup : neg (neg a ⊔ neg b) = a ⊓ b := by rw [neg_sup, h a, h b]
  rw [← hsup, h]

private lemma IsMVAlgebra.neg_resid_neg (h : IsMVAlgebra L) (a b : L) :
    (neg b ↠ neg a) = (a ↠ b) := by
  rw [h.resid_eq_neg_mul_neg (neg b) (neg a), h a, mul_comm, ← h.resid_eq_neg_mul_neg]

/-- Wajsberg–Łukasiewicz join identity `(a ↠ b) ↠ b = a ⊔ b` in an involutive BL-algebra. -/
theorem IsMVAlgebra.resid_resid_eq_sup (h : IsMVAlgebra L) (a b : L) : (a ↠ b) ↠ b = a ⊔ b := by
  calc
    (a ↠ b) ↠ b = neg ((a ↠ b) * neg b) := h.resid_eq_neg_mul_neg (a ↠ b) b
    _ = neg (neg b * (neg b ↠ neg a)) := by rw [← h.neg_resid_neg a b, mul_comm]
    _ = neg (neg b ⊓ neg a) := by rw [← inf_eq_mul_resid]
    _ = neg (neg b) ⊔ neg (neg a) := h.neg_inf (neg b) (neg a)
    _ = a ⊔ b := by rw [h b, h a, sup_comm]

/-- Any BL-algebra satisfying `(a ↠ b) ↠ b = a ⊔ b` for all `a, b ∈ L` is an MV-algebra. -/
theorem isMVAlgebra_of_resid_resid_eq_sup (h : ∀ a b : L, (a ↠ b) ↠ b = a ⊔ b) :
    IsMVAlgebra L := fun a ↦ by
  have h0 := h a 0; rwa [← neg_def, ← neg_def, zero_eq_bot, sup_bot_eq] at h0

/-- A BL-algebra `L` is an MV-algebra if and only if `(a ↠ b) ↠ b = a ⊔ b` for all `a, b ∈ L`. -/
theorem isMVAlgebra_iff_resid_resid_eq_sup : IsMVAlgebra L ↔ ∀ a b : L, (a ↠ b) ↠ b = a ⊔ b :=
  ⟨fun h ↦ h.resid_resid_eq_sup, isMVAlgebra_of_resid_resid_eq_sup⟩

/-- Commutativity of the induced Łukasiewicz sum `blAdd` in any BL-algebra. -/
lemma blAdd_comm (a b : L) : blAdd a b = blAdd b a := by rw [blAdd_def, blAdd_def, mul_comm]

/-- Absorbing law `blAdd a (neg 0) = neg 0` for the induced Łukasiewicz sum in any BL-algebra. -/
lemma blAdd_neg_zero (a : L) : blAdd a (neg 0) = neg 0 := by
  rw [blAdd_def, neg_zero, neg_one, mul_zero, neg_zero]

/-- Associativity of the induced Łukasiewicz sum `blAdd` in an involutive BL-algebra. -/
lemma IsMVAlgebra.blAdd_assoc (h : IsMVAlgebra L) (a b c : L) :
    blAdd (blAdd a b) c = blAdd a (blAdd b c) := by
  rw [blAdd_def, blAdd_def, h (neg a * neg b), blAdd_def, blAdd_def, h (neg b * neg c), mul_assoc]

/-- Left identity law `blAdd 0 a = a` for `blAdd` in an involutive BL-algebra. -/
lemma IsMVAlgebra.zero_blAdd (h : IsMVAlgebra L) (a : L) : blAdd 0 a = a := by
  rw [blAdd_def, neg_zero, one_mul, h a]

/-- Right identity law `blAdd a 0 = a` for `blAdd` in an involutive BL-algebra. -/
lemma IsMVAlgebra.blAdd_zero (h : IsMVAlgebra L) (a : L) : blAdd a 0 = a := by
  rw [blAdd_comm, h.zero_blAdd]

/-- In an involutive BL-algebra, `blAdd (neg a) b` equals residuation `a ↠ b`. -/
lemma IsMVAlgebra.blAdd_neg_left (h : IsMVAlgebra L) (a b : L) : blAdd (neg a) b = (a ↠ b) := by
  rw [blAdd_def, h a, ← h.resid_eq_neg_mul_neg]

/-- Łukasiewicz join law `blAdd (neg (blAdd (neg a) b)) b = a ⊔ b` in an involutive BL-algebra. -/
theorem IsMVAlgebra.lukasiewicz_blAdd (h : IsMVAlgebra L) (a b : L) :
    blAdd (neg (blAdd (neg a) b)) b = a ⊔ b := by
  rw [h.blAdd_neg_left a b, h.blAdd_neg_left (a ↠ b) b, h.resid_resid_eq_sup a b]

end BLAlgebra

namespace BLEquiv
variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- Isomorphism invariance of `BLAlgebra.IsMVAlgebra`: if `L ≃ M` as BL-algebras, then `L` is an
MV-algebra if and only if `M` is an MV-algebra. -/
theorem isMVAlgebra_iff (e : BLEquiv L M) :
    BLAlgebra.IsMVAlgebra L ↔ BLAlgebra.IsMVAlgebra M :=
  ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← e.map_neg, ← e.map_neg, h (e.symm y)],
    fun h x ↦ by rw [← e.symm_apply_apply x, ← e.symm.map_neg, ← e.symm.map_neg, h (e x)]⟩

/-- Isomorphism invariance of `BLAlgebra.IsGodelAlgebra`: if `L ≃ M` as BL-algebras, then `L` is a
Gödel algebra if and only if `M` is a Gödel algebra. -/
theorem isGodelAlgebra_iff (e : BLEquiv L M) :
    BLAlgebra.IsGodelAlgebra L ↔ BLAlgebra.IsGodelAlgebra M :=
  ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← e.map_mul, h (e.symm y)],
    fun h x ↦ by rw [← e.symm_apply_apply x, ← e.symm.map_mul, h (e x)]⟩

end BLEquiv
end SpecializationsAndCharacterizations

section ChangMVAlgebraBridge
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

/-- Every involutive BL-algebra `L` (`neg (neg a) = a`) forms a Chang `MVAlgebra` with
`mvAdd := blAdd`, `mvNeg := neg`, and `mvZero := 0`. -/
@[expose, instance_reducible]
def IsMVAlgebra.toMVAlgebra (h : IsMVAlgebra L) : MVAlgebra L where
  mvAdd := blAdd
  mvNeg := neg
  mvZero := 0
  mvAdd_assoc := h.blAdd_assoc
  mvAdd_comm := blAdd_comm
  mvAdd_zero := h.blAdd_zero
  mvNeg_neg := h
  mvAdd_neg_zero := blAdd_neg_zero
  lukasiewicz x y :=
    (h.lukasiewicz_blAdd x y).trans ((sup_comm x y).trans (h.lukasiewicz_blAdd y x).symm)

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvAdd` agrees with `BLAlgebra.blAdd`. -/
@[simp, grind =] lemma IsMVAlgebra.mvAdd_toMVAlgebra (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvAdd L h.toMVAlgebra a b = blAdd a b := rfl

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvNeg` agrees with `BLAlgebra.neg`. -/
@[simp, grind =] lemma IsMVAlgebra.mvNeg_toMVAlgebra (h : IsMVAlgebra L) (a : L) :
    @MVAlgebra.mvNeg L h.toMVAlgebra a = neg a := rfl

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvZero` agrees with `0 : L`. -/
@[simp, grind =] lemma IsMVAlgebra.mvZero_toMVAlgebra (h : IsMVAlgebra L) :
    @MVAlgebra.mvZero L h.toMVAlgebra = 0 := rfl

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvOne` agrees with `1 : L`. -/
@[simp, grind =] theorem IsMVAlgebra.mvOne_toMVAlgebra (h : IsMVAlgebra L) :
    @MVAlgebra.mvOne L h.toMVAlgebra = 1 := by
  let _ : MVAlgebra L := h.toMVAlgebra; rw [MVAlgebra.mvOne_def]; exact neg_zero

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvMul` agrees with `a * b`. -/
@[simp, grind =] theorem IsMVAlgebra.mvMul_toMVAlgebra (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvMul L h.toMVAlgebra a b = a * b := by
  let _ : MVAlgebra L := h.toMVAlgebra; rw [MVAlgebra.mvMul_def]
  change neg (blAdd (neg a) (neg b)) = a * b; rw [blAdd_def, h a, h b, h (a * b)]

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvImp` agrees with `a ↠ b`. -/
@[simp, grind =] theorem IsMVAlgebra.mvImp_toMVAlgebra (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvImp L h.toMVAlgebra a b = (a ↠ b) := by
  let _ : MVAlgebra L := h.toMVAlgebra; rw [MVAlgebra.mvImp_def]; exact h.blAdd_neg_left a b

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvLe` coincides with `≤`. -/
@[simp, grind =] theorem IsMVAlgebra.mvLe_toMVAlgebra_iff (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvLe L h.toMVAlgebra a b ↔ a ≤ b := by
  let _ : MVAlgebra L := h.toMVAlgebra
  rw [MVAlgebra.mvLe_iff_mvImp_eq_one, h.mvImp_toMVAlgebra a b, h.mvOne_toMVAlgebra,
    resid_eq_one_iff]

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvSup` agrees with `a ⊔ b`. -/
@[simp, grind =] theorem IsMVAlgebra.mvSup_toMVAlgebra (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvSup L h.toMVAlgebra a b = a ⊔ b := by
  let _ : MVAlgebra L := h.toMVAlgebra; rw [MVAlgebra.mvSup_def]; exact h.lukasiewicz_blAdd a b

/-- In `BLAlgebra.IsMVAlgebra.toMVAlgebra`, `MVAlgebra.mvInf` agrees with `a ⊓ b`. -/
@[simp, grind =] theorem IsMVAlgebra.mvInf_toMVAlgebra (h : IsMVAlgebra L) (a b : L) :
    @MVAlgebra.mvInf L h.toMVAlgebra a b = a ⊓ b := by
  rw [@MVAlgebra.mvInf_def L h.toMVAlgebra, h.mvNeg_toMVAlgebra a, h.mvNeg_toMVAlgebra b,
    h.mvSup_toMVAlgebra (neg a) (neg b), h.mvNeg_toMVAlgebra, neg_sup, h a, h b]

end BLAlgebra

namespace MVAlgebra
open _root_.MVAlgebra

section PrelinearityAndAsResiduatedLattice
variable {A : Type*} [_root_.MVAlgebra A]

private lemma mvLe_mvAdd_iff (a b c : A) : mvLe (mvMul (mvNeg c) a) b ↔ mvLe a (mvAdd b c) := by
  rw [mvLe_mvMul_iff_mvLe_mvImp, mvImp_def, mvNeg_neg, mvAdd_comm c b]

private lemma mvAdd_mvInf_right (a b c : A) : mvAdd (mvInf a b) c = mvInf (mvAdd a c) (mvAdd b c) :=
  mvLe_antisymm
    (le_mvInf (mvAdd_mono (mvInf_le_left a b) (mvLe_refl c))
      (mvAdd_mono (mvInf_le_right a b) (mvLe_refl c)))
    (by
      rw [← mvLe_mvAdd_iff, le_mvInf_iff, mvLe_mvAdd_iff, mvLe_mvAdd_iff]
      exact ⟨mvInf_le_left _ _, mvInf_le_right _ _⟩)

private lemma mvAdd_mvNeg_mvMul (a b : A) : mvAdd (mvNeg a) (mvMul a b) = mvSup (mvNeg a) b := by
  rw [mvSup_comm, mvSup_def, mvAdd_comm (mvNeg b) (mvNeg a), ← mvMul_def, mvAdd_comm]

private lemma mvMul_mvInf (a b c : A) : mvMul a (mvInf b c) = mvInf (mvMul a b) (mvMul a c) := by
  let d := mvInf (mvMul a b) (mvMul a c)
  have hmul_le : mvLe (mvMul a b) a := by
    simpa only [mvMul_one] using mvMul_mono (mvLe_refl a) (mvLe_one b)
  have had : mvInf a d = d :=
    mvLe_antisymm (mvInf_le_right a d) (le_mvInf (mvLe_trans (mvInf_le_left _ _) hmul_le)
      (mvLe_refl d))
  have hstep : mvAdd (mvNeg a) d = mvSup (mvNeg a) (mvInf b c) := by
    rw [mvAdd_comm (mvNeg a) d, mvAdd_mvInf_right, mvAdd_comm (mvMul a b) (mvNeg a),
      mvAdd_comm (mvMul a c) (mvNeg a), mvAdd_mvNeg_mvMul, mvAdd_mvNeg_mvMul, ← mvSup_mvInf_left]
  calc
    mvMul a (mvInf b c)
      = mvSup mvZero (mvMul a (mvInf b c)) := (mvSup_eq_right_of_mvLe (zero_mvLe _)).symm
    _ = mvSup (mvMul a (mvNeg a)) (mvMul a (mvInf b c)) := by rw [← mvSub_def, mvSub_self]
    _ = mvMul a (mvSup (mvNeg a) (mvInf b c)) := (mvMul_mvSup a (mvNeg a) (mvInf b c)).symm
    _ = mvMul a (mvAdd (mvNeg a) d) := by rw [← hstep]
    _ = mvInf a d := by rw [← mvImp_def, ← mvInf_eq_mvMul_mvImp]
    _ = d := had

private lemma mvAdd_mvSup_right (a b c : A) :
    mvAdd (mvSup a b) c = mvSup (mvAdd a c) (mvAdd b c) := by
  have hsup_eq : ∀ x y : A, mvSup x y = mvNeg (mvInf (mvNeg x) (mvNeg y)) := fun x y ↦ by
    rw [mvInf_def, mvNeg_neg, mvNeg_neg, mvNeg_neg]
  have hadd_eq : ∀ x y : A, mvAdd x y = mvNeg (mvMul (mvNeg x) (mvNeg y)) := fun x y ↦ by
    rw [mvMul_def, mvNeg_neg, mvNeg_neg, mvNeg_neg]
  calc
    mvAdd (mvSup a b) c = mvNeg (mvMul (mvNeg (mvSup a b)) (mvNeg c)) := hadd_eq (mvSup a b) c
    _ = mvNeg (mvMul (mvNeg c) (mvInf (mvNeg a) (mvNeg b))) := by
          rw [mvMul_comm, hsup_eq a b, mvNeg_neg]
    _ = mvNeg (mvInf (mvMul (mvNeg c) (mvNeg a)) (mvMul (mvNeg c) (mvNeg b))) := by
          rw [mvMul_mvInf]
    _ = mvSup (mvNeg (mvMul (mvNeg c) (mvNeg a))) (mvNeg (mvMul (mvNeg c) (mvNeg b))) := by
          rw [hsup_eq, mvNeg_neg, mvNeg_neg]
    _ = mvSup (mvAdd a c) (mvAdd b c) := by
          rw [← hadd_eq c a, ← hadd_eq c b, mvAdd_comm c a, mvAdd_comm c b]

/-- Chang's prelinearity law `(x →_W y) ∨ (y →_W x) = 1` in any `MVAlgebra`. -/
theorem mvSup_mvImp_mvImp (x y : A) : mvSup (mvImp x y) (mvImp y x) = mvOne := by
  let m := mvInf x y
  have hm : mvOne = mvSup (mvImp x m) (mvImp y m) := by
    calc
      (mvOne : A) = mvImp m m := (mvImp_self m).symm
      _ = mvAdd (mvNeg (mvInf x y)) m := by rw [mvImp_def]
      _ = mvAdd (mvSup (mvNeg x) (mvNeg y)) m := by rw [mvInf_def, mvNeg_neg]
      _ = mvSup (mvAdd (mvNeg x) m) (mvAdd (mvNeg y) m) := mvAdd_mvSup_right _ _ _
      _ = mvSup (mvImp x m) (mvImp y m) := by rw [← mvImp_def, ← mvImp_def]
  have hle₁ : mvLe (mvImp x m) (mvImp x y) := by
    rw [mvImp_def, mvImp_def]; exact mvAdd_mono (mvLe_refl _) (mvInf_le_right x y)
  have hle₂ : mvLe (mvImp y m) (mvImp y x) := by
    rw [mvImp_def, mvImp_def]; exact mvAdd_mono (mvLe_refl _) (mvInf_le_left x y)
  refine mvLe_antisymm (mvLe_one _) ?_
  have hle : mvLe (mvSup (mvImp x m) (mvImp y m)) (mvSup (mvImp x y) (mvImp y x)) :=
    mvSup_le (mvLe_trans hle₁ (mvLe_mvSup_left _ _)) (mvLe_trans hle₂ (mvLe_mvSup_right _ _))
  rwa [← hm] at hle

/-- Canonical zero element `0` on `MVAlgebra.AsResiduatedLattice A` induced by `mvZero`. -/
instance instZeroAsResiduatedLattice : Zero (AsResiduatedLattice A) :=
  ⟨toAsResiduatedLattice mvZero⟩

/-- `MVAlgebra.ofAsResiduatedLattice` maps `0` in `AsResiduatedLattice A` to `mvZero`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_zero :
    ofAsResiduatedLattice (0 : AsResiduatedLattice A) = mvZero := rfl

/-- `MVAlgebra.toAsResiduatedLattice` maps `mvZero` to `0` in `MVAlgebra.AsResiduatedLattice A`. -/
theorem toAsResiduatedLattice_mvZero_eq_zero : toAsResiduatedLattice (mvZero : A) = 0 := rfl

/-- Canonical `BLAlgebra` structure on `MVAlgebra.AsResiduatedLattice A`, inheriting its
`DistribLattice`, `BoundedOrder`, `CommResiduatedLattice`, and `Zero` instances definitionally with
`a ↠ b = a ⇨ b`. -/
instance instBLAlgebraAsResiduatedLattice : BLAlgebra (AsResiduatedLattice A) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := (· ⇨ ·)
  le_resid_iff _ _ _ := by rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm]
  inf_eq_mul_resid _ _ := ofAsResiduatedLattice.injective <| by
    rw [ofAsResiduatedLattice_inf, ofAsResiduatedLattice_mul, ofAsResiduatedLattice_himp,
      mvInf_eq_mvMul_mvImp]
  resid_sup_resid _ _ := ofAsResiduatedLattice.injective <| by
    rw [ofAsResiduatedLattice_sup, ofAsResiduatedLattice_himp, ofAsResiduatedLattice_himp,
      ofAsResiduatedLattice_one, mvSup_mvImp_mvImp]

/-- `MVAlgebra.ofAsResiduatedLattice` maps BL-algebra residuation to MV-algebra implication
`mvImp`. -/
@[simp, grind =] theorem ofAsResiduatedLattice_resid (x y : AsResiduatedLattice A) :
    ofAsResiduatedLattice (BLAlgebra.resid x y) =
      mvImp (ofAsResiduatedLattice x) (ofAsResiduatedLattice y) := rfl

/-- Residuation in `MVAlgebra.AsResiduatedLattice A` on `toAsResiduatedLattice x` and
`toAsResiduatedLattice y` agrees with `toAsResiduatedLattice (mvImp x y)`. -/
theorem toAsResiduatedLattice_mvImp_eq_resid (x y : A) :
    BLAlgebra.resid (toAsResiduatedLattice x) (toAsResiduatedLattice y) =
      toAsResiduatedLattice (mvImp x y) := rfl

end PrelinearityAndAsResiduatedLattice

/-- Every Chang `MVAlgebra` directly carries an involutive `BLAlgebra` structure with `le := mvLe`,
`sup := mvSup`, `inf := mvInf`, `zero := mvZero`, `one := mvOne`, `mul := mvMul`, and
`resid := mvImp`. -/
@[expose, instance_reducible]
def toBLAlgebra (A : Type*) [_root_.MVAlgebra A] : BLAlgebra A where
  le := mvLe
  sup := mvSup
  inf := mvInf
  le_refl := mvLe_refl
  le_trans _ _ _ := mvLe_trans
  le_antisymm _ _ := mvLe_antisymm
  le_sup_left := mvLe_mvSup_left
  le_sup_right := mvLe_mvSup_right
  sup_le _ _ _ := mvSup_le
  inf_le_left := mvInf_le_left
  inf_le_right := mvInf_le_right
  le_inf _ _ _ := le_mvInf
  top := mvOne
  le_top := mvLe_one
  bot := mvZero
  bot_le := zero_mvLe
  zero := mvZero
  one := mvOne
  mul := mvMul
  mul_assoc := mvMul_assoc
  one_mul := one_mvMul
  mul_one := mvMul_one
  mul_comm := mvMul_comm
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := mvImp
  le_resid_iff a _ c := mvLe_mvMul_iff_mvLe_mvImp.symm.trans (mvMul_comm a c ▸ Iff.rfl)
  inf_eq_mul_resid := mvInf_eq_mvMul_mvImp
  resid_sup_resid := mvSup_mvImp_mvImp

end MVAlgebra

namespace BLAlgebra

/-- Residual negation on `MVAlgebra.AsResiduatedLattice A` coincides with `MVAlgebra.mvNeg` across
`toAsResiduatedLattice` and `ofAsResiduatedLattice`. -/
theorem neg_asResiduatedLattice {A : Type*} [MVAlgebra A] (x : MVAlgebra.AsResiduatedLattice A) :
    neg x =
      MVAlgebra.toAsResiduatedLattice (MVAlgebra.mvNeg (MVAlgebra.ofAsResiduatedLattice x)) := by
  apply MVAlgebra.ofAsResiduatedLattice.injective
  rw [neg_def, MVAlgebra.ofAsResiduatedLattice_resid, MVAlgebra.ofAsResiduatedLattice_zero,
    MVAlgebra.mvImp_zero, MVAlgebra.ofAsResiduatedLattice_toAsResiduatedLattice]

/-- `MVAlgebra.ofAsResiduatedLattice` maps BL-algebra residual negation to `MVAlgebra.mvNeg`. -/
@[simp, grind =] lemma ofAsResiduatedLattice_neg {A : Type*} [MVAlgebra A]
    (x : MVAlgebra.AsResiduatedLattice A) :
    MVAlgebra.ofAsResiduatedLattice (neg x) =
      MVAlgebra.mvNeg (MVAlgebra.ofAsResiduatedLattice x) := by
  rw [neg_asResiduatedLattice, MVAlgebra.ofAsResiduatedLattice_toAsResiduatedLattice]

/-- The `BLAlgebra` structure on `MVAlgebra.AsResiduatedLattice A` satisfies `IsMVAlgebra`. -/
theorem isMVAlgebra_asResiduatedLattice (A : Type*) [MVAlgebra A] :
    IsMVAlgebra (MVAlgebra.AsResiduatedLattice A) := fun x ↦ by
  apply MVAlgebra.ofAsResiduatedLattice.injective
  rw [ofAsResiduatedLattice_neg, ofAsResiduatedLattice_neg, MVAlgebra.mvNeg_neg]

/-- Residual negation in `MVAlgebra.toBLAlgebra A` equals `MVAlgebra.mvNeg`. -/
theorem neg_toBLAlgebra {A : Type*} [MVAlgebra A] (a : A) :
    @neg A (MVAlgebra.toBLAlgebra A) a = MVAlgebra.mvNeg a := by
  let _ : BLAlgebra A := MVAlgebra.toBLAlgebra A; rw [neg_def]; exact MVAlgebra.mvImp_zero a

/-- Induced Łukasiewicz sum in `MVAlgebra.toBLAlgebra A` equals `MVAlgebra.mvAdd`. -/
theorem blAdd_toBLAlgebra {A : Type*} [MVAlgebra A] (a b : A) :
    @blAdd A (MVAlgebra.toBLAlgebra A) a b = MVAlgebra.mvAdd a b := by
  let _ : BLAlgebra A := MVAlgebra.toBLAlgebra A
  rw [blAdd_def, neg_toBLAlgebra, neg_toBLAlgebra, neg_toBLAlgebra]
  change MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.mvNeg a) (MVAlgebra.mvNeg b)) = _
  rw [MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg]

/-- The direct `BLAlgebra` induced by any Chang `MVAlgebra` satisfies `IsMVAlgebra`. -/
theorem isMVAlgebra_toBLAlgebra (A : Type*) [MVAlgebra A] :
    @IsMVAlgebra A (MVAlgebra.toBLAlgebra A) := fun a ↦ by
  rw [neg_toBLAlgebra, neg_toBLAlgebra, MVAlgebra.mvNeg_neg]

/-- Passing from an involutive `BLAlgebra` to `MVAlgebra` via `IsMVAlgebra.toMVAlgebra` and back via
`MVAlgebra.toBLAlgebra` recovers the original `BLAlgebra` structure. -/
@[simp, grind =] theorem IsMVAlgebra.toBLAlgebra_toMVAlgebra {L : Type*} [instBL : BLAlgebra L]
    (h : IsMVAlgebra L) : @MVAlgebra.toBLAlgebra L h.toMVAlgebra = instBL :=
  BLAlgebra.ext (fun a b ↦ h.mvLe_toMVAlgebra_iff a b) (fun a b ↦ h.mvMul_toMVAlgebra a b)

end BLAlgebra

namespace MVAlgebra

open _root_.MVAlgebra

private lemma mvAlgebra_ext {A : Type*} (M₁ M₂ : _root_.MVAlgebra A)
    (hadd : ∀ x y : A, M₁.mvAdd x y = M₂.mvAdd x y)
    (hneg : ∀ x : A, M₁.mvNeg x = M₂.mvNeg x)
    (hzero : M₁.mvZero = M₂.mvZero) : M₁ = M₂ := by
  cases M₁; cases M₂; dsimp only at hadd hneg hzero
  have ha := funext fun x ↦ funext fun y ↦ hadd x y
  have hn := funext hneg
  subst ha hn hzero; rfl

/-- Passing from a Chang `MVAlgebra` to `BLAlgebra` via `MVAlgebra.toBLAlgebra` and back via
`BLAlgebra.IsMVAlgebra.toMVAlgebra` recovers the original `MVAlgebra` structure. -/
@[simp, grind =] theorem toMVAlgebra_toBLAlgebra (A : Type*) [instMV : _root_.MVAlgebra A] :
    @BLAlgebra.IsMVAlgebra.toMVAlgebra A (MVAlgebra.toBLAlgebra A)
      (BLAlgebra.isMVAlgebra_toBLAlgebra A) = instMV :=
  mvAlgebra_ext _ _ BLAlgebra.blAdd_toBLAlgebra BLAlgebra.neg_toBLAlgebra rfl

/-- Canonical bijection between Chang MV-algebra homomorphisms `MVHom A B` and BL-algebra
homomorphisms `BLHom (AsResiduatedLattice A) (AsResiduatedLattice B)` on the induced BL-algebras. -/
@[expose]
def mvHomEquivBLHom (A B : Type*) [_root_.MVAlgebra A] [_root_.MVAlgebra B] :
    MVHom A B ≃ BLHom (AsResiduatedLattice A) (AsResiduatedLattice B) where
  toFun f :=
    { toFun x := toAsResiduatedLattice (f (ofAsResiduatedLattice x))
      map_zero' := by
        rw [ofAsResiduatedLattice_zero, f.map_mvZero, toAsResiduatedLattice_mvZero_eq_zero]
      map_mul' _ _ := by rw [ofAsResiduatedLattice_mul, f.map_mvMul, toAsResiduatedLattice_mvMul]
      map_resid' _ _ := by
        rw [ofAsResiduatedLattice_resid, f.map_mvImp, toAsResiduatedLattice_mvImp_eq_resid] }
  invFun g :=
    { toFun a := ofAsResiduatedLattice (g (toAsResiduatedLattice a))
      map_mvZero' := by
        rw [toAsResiduatedLattice_mvZero_eq_zero, g.map_zero, ofAsResiduatedLattice_zero]
      map_mvNeg' a := by
        have hneg : toAsResiduatedLattice (mvNeg a) = BLAlgebra.neg (toAsResiduatedLattice a) := by
          rw [BLAlgebra.neg_asResiduatedLattice, ofAsResiduatedLattice_toAsResiduatedLattice]
        rw [hneg, g.map_neg, BLAlgebra.ofAsResiduatedLattice_neg]
      map_mvAdd' a b := by
        have haddA : mvAdd a b = mvImp (mvNeg a) b := by rw [mvImp_def, mvNeg_neg]
        have hneg : toAsResiduatedLattice (mvNeg a) = BLAlgebra.neg (toAsResiduatedLattice a) := by
          rw [BLAlgebra.neg_asResiduatedLattice, ofAsResiduatedLattice_toAsResiduatedLattice]
        rw [haddA, ← toAsResiduatedLattice_mvImp_eq_resid, hneg, g.map_resid, g.map_neg,
          ofAsResiduatedLattice_resid, BLAlgebra.ofAsResiduatedLattice_neg, mvImp_def, mvNeg_neg] }
  left_inv f := MVHom.ext fun _ ↦ by
    simp only [BLHom.mk_apply, MVHom.coe_mk, ofAsResiduatedLattice_toAsResiduatedLattice]
  right_inv g := BLHom.ext fun _ ↦ by
    simp only [BLHom.mk_apply, MVHom.coe_mk, toAsResiduatedLattice_ofAsResiduatedLattice]

/-- Evaluation of the BL-algebra homomorphism `MVAlgebra.mvHomEquivBLHom A B f`. -/
@[simp, grind =] theorem mvHomEquivBLHom_apply {A B : Type*} [_root_.MVAlgebra A]
    [_root_.MVAlgebra B] (f : MVHom A B) (x : AsResiduatedLattice A) :
    mvHomEquivBLHom A B f x = toAsResiduatedLattice (f (ofAsResiduatedLattice x)) := rfl

/-- Evaluation of the inverse MV-algebra homomorphism `(MVAlgebra.mvHomEquivBLHom A B).symm g`. -/
@[simp, grind =] theorem mvHomEquivBLHom_symm_apply {A B : Type*} [_root_.MVAlgebra A]
    [_root_.MVAlgebra B] (g : BLHom (AsResiduatedLattice A) (AsResiduatedLattice B)) (a : A) :
    (mvHomEquivBLHom A B).symm g a = ofAsResiduatedLattice (g (toAsResiduatedLattice a)) := rfl

/-- `MVAlgebra.mvHomEquivBLHom` preserves identity homomorphisms. -/
@[simp, grind =] theorem mvHomEquivBLHom_id (A : Type*) [_root_.MVAlgebra A] :
    mvHomEquivBLHom A A (MVHom.id A) = BLHom.id (AsResiduatedLattice A) := by ext; simp

/-- `MVAlgebra.mvHomEquivBLHom` commutes with homomorphism composition. -/
@[simp, grind =] theorem mvHomEquivBLHom_comp {A B C : Type*}
    [_root_.MVAlgebra A] [_root_.MVAlgebra B] [_root_.MVAlgebra C]
    (g : MVHom B C) (f : MVHom A B) :
    mvHomEquivBLHom A C (g.comp f) = (mvHomEquivBLHom B C g).comp (mvHomEquivBLHom A B f) := by
  ext; simp

end MVAlgebra
end ChangMVAlgebraBridge

section GodelAndBooleanBridges
namespace BLAlgebra
variable {L : Type*} [BLAlgebra L]

/-- A BL-algebra `L` is a Gödel algebra if and only if `a * b = a ⊓ b` for all `a, b ∈ L`. -/
theorem isGodelAlgebra_iff_mul_eq_inf : IsGodelAlgebra L ↔ ∀ a b : L, a * b = a ⊓ b := by
  refine ⟨fun h a b ↦ le_antisymm (mul_le_inf a b) ?_, fun h a ↦ by rw [h a a, inf_idem]⟩
  exact (h (a ⊓ b)).symm.trans_le (mul_le_mul inf_le_left inf_le_right)

/-- A BL-algebra `L` is a Gödel algebra if and only if `a ≤ a * a` for all `a ∈ L`. -/
theorem isGodelAlgebra_iff_le_mul_self : IsGodelAlgebra L ↔ ∀ a : L, a ≤ a * a :=
  ⟨fun h a ↦ (h a).ge, fun h a ↦ le_antisymm (mul_le_left a a) (h a)⟩

/-- Every Gödel BL-algebra (`a * a = a`) forms a `HeytingAlgebra` with implication `a ⇨ b = a ↠ b`
and pseudocomplement `aᶜ = neg a`, sharing its `Lattice` and `BoundedOrder` structures
definitionally. -/
@[expose, instance_reducible]
def IsGodelAlgebra.toHeytingAlgebra (h : IsGodelAlgebra L) : HeytingAlgebra L where
  himp := resid
  compl := neg
  le_himp_iff a b c := by rw [le_resid_iff b c a, isGodelAlgebra_iff_mul_eq_inf.mp h a b]
  himp_bot _ := by rw [← zero_eq_bot, ← neg_def]

/-- Heyting implication in `BLAlgebra.IsGodelAlgebra.toHeytingAlgebra` equals `BLAlgebra.resid`. -/
@[simp, grind =] theorem IsGodelAlgebra.himp_toHeytingAlgebra (h : IsGodelAlgebra L) (a b : L) :
    @HImp.himp L h.toHeytingAlgebra.toHImp a b = (a ↠ b) := rfl

/-- Pseudocomplementation in `BLAlgebra.IsGodelAlgebra.toHeytingAlgebra` equals `BLAlgebra.neg`. -/
@[simp, grind =] theorem IsGodelAlgebra.compl_toHeytingAlgebra (h : IsGodelAlgebra L) (a : L) :
    @Compl.compl L h.toHeytingAlgebra.toCompl a = neg a := rfl

/-- `BLAlgebra.IsGodelAlgebra.toHeytingAlgebra` satisfies prelinearity `(a ⇨ b) ⊔ (b ⇨ a) = ⊤`. -/
theorem IsGodelAlgebra.himp_sup_himp_toHeytingAlgebra (h : IsGodelAlgebra L) (a b : L) :
    (@HImp.himp L h.toHeytingAlgebra.toHImp a b) ⊔
      (@HImp.himp L h.toHeytingAlgebra.toHImp b a) = ⊤ :=
  (resid_sup_resid a b).trans one_eq_top

/-- The canonical BL-algebra induced by any prelinear `HeytingAlgebra` is a Gödel algebra. -/
theorem isGodelAlgebra_toBLAlgebra {H : Type*} [HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) :
    @IsGodelAlgebra H (HeytingAlgebra.toBLAlgebra hpre) :=
  inf_idem

/-- A BL-algebra `L` is simultaneously an MV-algebra and a Gödel algebra if and only if it satisfies
the law of excluded middle `a ⊔ neg a = 1` for all `a ∈ L`. -/
theorem isMVAlgebra_and_isGodelAlgebra_iff_sup_neg_eq_one :
    IsMVAlgebra L ∧ IsGodelAlgebra L ↔ ∀ a : L, a ⊔ neg a = 1 := by
  refine ⟨fun ⟨hMV, hG⟩ a ↦ ?_, fun hsup ↦ ?_⟩
  · have hinf : neg a ⊓ a = 0 := by rw [← isGodelAlgebra_iff_mul_eq_inf.mp hG, neg_mul_self]
    calc
      a ⊔ neg a = neg (neg a) ⊔ neg a := by rw [hMV a]
      _ = neg (neg a ⊓ a) := (hMV.neg_inf (neg a) a).symm
      _ = neg 0 := by rw [hinf]
      _ = 1 := neg_zero
  · have hG : IsGodelAlgebra L := fun a ↦ by
      calc
        a * a = (a * a) ⊔ 0 := by rw [zero_eq_bot, sup_bot_eq]
        _ = (a * a) ⊔ (a * neg a) := by rw [mul_neg_self]
        _ = a * (a ⊔ neg a) := (mul_sup a a (neg a)).symm
        _ = a * 1 := by rw [hsup a]
        _ = a := mul_one a
    refine ⟨isMVAlgebra_iff_neg_neg_le.mpr fun a ↦ ?_, hG⟩
    calc
      neg (neg a) = neg (neg a) ⊓ 1 := by rw [one_eq_top, inf_top_eq]
      _ = neg (neg a) ⊓ (a ⊔ neg a) := by rw [hsup a]
      _ = (neg (neg a) ⊓ a) ⊔ (neg (neg a) ⊓ neg a) := inf_sup_left' _ _ _
      _ = (neg (neg a) ⊓ a) ⊔ 0 := by
        rw [← isGodelAlgebra_iff_mul_eq_inf.mp hG (neg (neg a)) (neg a), neg_mul_self]
      _ = neg (neg a) ⊓ a := by rw [zero_eq_bot, sup_bot_eq]
      _ ≤ a := inf_le_right

/-- In a BL-algebra that is both an MV-algebra and a Gödel algebra, residuation reduces to classical
material implication `a ↠ b = neg a ⊔ b`. -/
theorem IsMVAlgebra.resid_eq_neg_sup_of_isGodelAlgebra (hMV : IsMVAlgebra L) (hG : IsGodelAlgebra L)
    (a b : L) : (a ↠ b) = neg a ⊔ b := by
  rw [hMV.resid_eq_neg_mul_neg, isGodelAlgebra_iff_mul_eq_inf.mp hG, hMV.neg_inf, hMV b]

/-- Every BL-algebra that is both an MV-algebra and a Gödel algebra forms a `BooleanAlgebra` with
`compl := neg`, `himp := resid`, and `sdiff a b := a ⊓ neg b`, sharing its `Lattice` and
`BoundedOrder` structures definitionally. -/
@[expose, instance_reducible]
def IsMVAlgebra.toBooleanAlgebra (hMV : IsMVAlgebra L) (hG : IsGodelAlgebra L) :
    BooleanAlgebra L where
  __ := toDistribLattice L
  __ := (inferInstance : BoundedOrder L)
  compl := neg
  sdiff a b := a ⊓ neg b
  himp := resid
  inf_compl_le_bot a := by rw [← isGodelAlgebra_iff_mul_eq_inf.mp hG, mul_neg_self, zero_eq_bot]
  top_le_sup_compl a := by
    rw [← one_eq_top, isMVAlgebra_and_isGodelAlgebra_iff_sup_neg_eq_one.mp ⟨hMV, hG⟩ a]
  sdiff_eq _ _ := rfl
  himp_eq a b := by rw [hMV.resid_eq_neg_sup_of_isGodelAlgebra hG a b, sup_comm]

/-- Complementation in `BLAlgebra.IsMVAlgebra.toBooleanAlgebra` equals `BLAlgebra.neg`. -/
@[simp, grind =] lemma IsMVAlgebra.compl_toBooleanAlgebra (hMV : IsMVAlgebra L)
    (hG : IsGodelAlgebra L) (a : L) :
    @Compl.compl L (hMV.toBooleanAlgebra hG).toCompl a = neg a := rfl

/-- Heyting implication in `BLAlgebra.IsMVAlgebra.toBooleanAlgebra` equals `BLAlgebra.resid`. -/
@[simp, grind =] lemma IsMVAlgebra.himp_toBooleanAlgebra (hMV : IsMVAlgebra L)
    (hG : IsGodelAlgebra L) (a b : L) :
    @HImp.himp L (hMV.toBooleanAlgebra hG).toHImp a b = (a ↠ b) := rfl

/-- Set difference in `BLAlgebra.IsMVAlgebra.toBooleanAlgebra` equals `a ⊓ neg b`. -/
@[simp, grind =] lemma IsMVAlgebra.sdiff_toBooleanAlgebra (hMV : IsMVAlgebra L)
    (hG : IsGodelAlgebra L) (a b : L) :
    @SDiff.sdiff L (hMV.toBooleanAlgebra hG).toSDiff a b = a ⊓ neg b := rfl

/-- Every `BooleanAlgebra` is an MV-algebra under its canonical BL-algebra structure
`BooleanAlgebra.toBLAlgebra`. -/
theorem isMVAlgebra_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    @IsMVAlgebra B (BooleanAlgebra.toBLAlgebra B) := fun a ↦
  (congrArg (@neg B (BooleanAlgebra.toBLAlgebra B)) (himp_bot a)).trans
    ((himp_bot aᶜ).trans (compl_compl a))

/-- Every `BooleanAlgebra` is a Gödel algebra under its canonical BL-algebra structure
`BooleanAlgebra.toBLAlgebra`. -/
theorem isGodelAlgebra_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    @IsGodelAlgebra B (BooleanAlgebra.toBLAlgebra B) :=
  inf_idem

/-- The two-element Boolean BL-algebra `Bool` is an MV-algebra. -/
theorem isMVAlgebra_bool : IsMVAlgebra Bool := fun a ↦ by cases a <;> rfl

/-- The two-element Boolean BL-algebra `Bool` is a Gödel algebra. -/
theorem isGodelAlgebra_boolBL : IsGodelAlgebra Bool := fun a ↦ by cases a <;> rfl

end BLAlgebra
end GodelAndBooleanBridges

section UnitIntervalSeparation
open unitInterval
open scoped TAlgebra
namespace BLAlgebra

/-- Residual negation in the Łukasiewicz `t`-algebra `TAlgebra TNorm.lukasiewicz` on `[0, 1]` is the
order-reversing involution `1 - x` (`σ`). -/
theorem neg_tAlgebra_lukasiewicz (a : TAlgebra TNorm.lukasiewicz) : neg a = ⟨σ a.val⟩ := by
  apply le_antisymm
  · have h := congrArg (fun x : TAlgebra TNorm.lukasiewicz ↦ (x.val : ℝ)) (neg_mul_self a)
    simp only [TAlgebra.val_mul, TNorm.coe_lukasiewicz, TAlgebra.val_zero,
      Set.Icc.coe_zero, max_eq_left_iff] at h
    rwa [← TAlgebra.val_le_val_iff, ← Subtype.coe_le_coe, coe_symm_eq, le_sub_iff_add_le,
      ← sub_nonpos]
  · rw [le_neg_iff]
    apply TAlgebra.ext; apply Subtype.ext
    simp only [TAlgebra.val_mul, TNorm.coe_lukasiewicz, coe_symm_eq, TAlgebra.val_zero,
      Set.Icc.coe_zero]
    rw [sub_add_cancel, sub_self, max_self]

/-- The Łukasiewicz `t`-algebra on `[0, 1]` is an MV-algebra. -/
theorem isMVAlgebra_tAlgebra_lukasiewicz : IsMVAlgebra (TAlgebra TNorm.lukasiewicz) := fun a ↦ by
  rw [neg_tAlgebra_lukasiewicz, neg_tAlgebra_lukasiewicz]; exact TAlgebra.ext (symm_symm a.val)

/-- The Łukasiewicz `t`-algebra on `[0, 1]` is not a Gödel algebra (`(1/2) * (1/2) = 0 ≠ 1/2`). -/
theorem not_isGodelAlgebra_tAlgebra_lukasiewicz :
    ¬ IsGodelAlgebra (TAlgebra TNorm.lukasiewicz) := fun h ↦ by
  have hmul : (⟨halfUnitInterval⟩ : TAlgebra TNorm.lukasiewicz) * ⟨halfUnitInterval⟩ = 0 := by
    apply TAlgebra.ext; apply Subtype.ext
    simp only [TAlgebra.val_mul, TNorm.coe_lukasiewicz, coe_halfUnitInterval, TAlgebra.val_zero,
      Set.Icc.coe_zero]
    rw [add_halves, sub_self, max_self]
  exact halfUnitInterval_ne_zero
    (congrArg TAlgebra.val (hmul.symm.trans (h ⟨halfUnitInterval⟩))).symm

/-- The Gödel `t`-algebra on `[0, 1]` is a Gödel algebra. -/
theorem isGodelAlgebra_tAlgebra_godel : IsGodelAlgebra (TAlgebra TNorm.godel) := fun a ↦
  TAlgebra.ext (min_self a.val)

/-- The Gödel `t`-algebra on `[0, 1]` is not an MV-algebra (`neg (neg (1/2)) = 1 ≠ 1/2`). -/
theorem not_isMVAlgebra_tAlgebra_godel : ¬ IsMVAlgebra (TAlgebra TNorm.godel) := fun h ↦ by
  have hm := congrArg TAlgebra.val (neg_mul_self (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel))
  rw [TAlgebra.val_mul, TAlgebra.val_zero, TNorm.godel_apply, min_eq_zero_iff] at hm
  have hneg : neg (⟨halfUnitInterval⟩ : TAlgebra TNorm.godel) = 0 :=
    TAlgebra.ext (hm.resolve_right halfUnitInterval_ne_zero)
  have hhalf := h ⟨halfUnitInterval⟩; rw [hneg, neg_zero] at hhalf
  exact halfUnitInterval_ne_one (congrArg TAlgebra.val hhalf).symm

/-- There exists a nontrivial BL-algebra that is an MV-algebra. -/
theorem exists_isMVAlgebra : ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L), IsMVAlgebra L :=
  ⟨TAlgebra TNorm.lukasiewicz, inferInstance, inferInstance, isMVAlgebra_tAlgebra_lukasiewicz⟩

/-- There exists a nontrivial BL-algebra that is not an MV-algebra. -/
theorem exists_not_isMVAlgebra :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L), ¬ IsMVAlgebra L :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, not_isMVAlgebra_tAlgebra_godel⟩

/-- There exists a nontrivial BL-algebra that is a Gödel algebra. -/
theorem exists_isGodelAlgebra :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L), IsGodelAlgebra L :=
  ⟨TAlgebra TNorm.godel, inferInstance, inferInstance, isGodelAlgebra_tAlgebra_godel⟩

/-- There exists a nontrivial BL-algebra that is not a Gödel algebra. -/
theorem exists_not_isGodelAlgebra :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L), ¬ IsGodelAlgebra L :=
  ⟨TAlgebra TNorm.lukasiewicz, inferInstance, inferInstance,
    not_isGodelAlgebra_tAlgebra_lukasiewicz⟩

end BLAlgebra
end UnitIntervalSeparation

end PaperLib
