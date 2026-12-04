module

public import PaperLib.Algebra.Order.EffectAlgebra.Basic
public import PaperLib.Algebra.Order.EffectAlgebra.Homogeneous

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.TFAE

/-!
# Sequential Effect Algebras, Sequential Independence, Powers, Sharp Elements, and Models

A *sequential effect algebra* (Gudder and Greechie, 2002) equips an effect algebra
$(E, 0, 1, \oplus)$ with a binary sequential product `seqProd` ($a \circ b$) modeling sequential
measurement conditioning and satisfying additivity in the second argument, left unit
$1 \circ a = a$, symmetry of zero products ($a \circ b = 0 \implies a \circ b = b \circ a$), and
compatibility of commuting pairs ($a \circ b = b \circ a$) with orthosupplements, associativity,
products, and sums.

This module develops:
- `PaperLib.SequentialEffectAlgebra`, `PaperLib.SequentialEffectAlgebra.ext_inst`,
  `PaperLib.SequentialEffectAlgebra.SeqIndep`: typeclass axioms, instance extensionality,
  sequential independence ($a \mid b$), elementary zero/unit/order laws, and closure under
  orthosupplementation, orthogonal sums, and sequential products.
- `PaperLib.SequentialEffectAlgebra.seqPow`, `PaperLib.SequentialEffectAlgebra.IsNthRoot`,
  `PaperLib.SequentialEffectAlgebra.IsSquareRoot`: sequential powers $a^n$ and $n$-th / square
  roots, with additive and multiplicative exponent laws and antitonicity.
- Sharp element characterizations on canonical `PaperLib.EffectAlgebra.IsSharp`:
  `PaperLib.SequentialEffectAlgebra.isSharp_tfae` ($a \in E_S \iff a \circ a' = 0 \iff
  a' \circ a = 0 \iff a \circ a = a$), plus `PaperLib.EffectAlgebra.IsSharp` dominance and
  projection laws.
- `PaperLib.SequentialEffectHom`, `PaperLib.SequentialEffectEquiv`: bundled morphisms and
  isomorphisms preserving `1`, partial addition, and `seqProd`, automatically preserving sequential
  powers, roots, independence, and sharp elements.
- Canonical concrete models on `BooleanAlgebra` (`seqProd := (· ⊓ ·)`), `Bool`
  (`seqProd := (· && ·)`), and `unitInterval` (`seqProd := (· * ·)`), with unique $n$-th roots
  and non-isomorphism between `unitInterval` and any Boolean algebra.

## Main declarations

- `PaperLib.SequentialEffectAlgebra`, `PaperLib.SequentialEffectAlgebra.ext_inst`,
  `PaperLib.SequentialEffectAlgebra.SeqIndep`
- `PaperLib.SequentialEffectAlgebra.seqPow`, `PaperLib.SequentialEffectAlgebra.IsNthRoot`,
  `PaperLib.SequentialEffectAlgebra.IsSquareRoot`
- `PaperLib.SequentialEffectAlgebra.isSharp_iff_seqProd_orthCompl`,
  `PaperLib.SequentialEffectAlgebra.isSharp_iff_orthCompl_seqProd`,
  `PaperLib.SequentialEffectAlgebra.isSharp_iff_idempotent`,
  `PaperLib.SequentialEffectAlgebra.isSharp_tfae`
- `PaperLib.EffectAlgebra.IsSharp.seqIndep_of_le`,
  `PaperLib.EffectAlgebra.IsSharp.seqProd_eq_of_le`,
  `PaperLib.EffectAlgebra.IsSharp.seqProd_eq_of_le_left`,
  `PaperLib.EffectAlgebra.IsSharp.seqProd_self`, `PaperLib.EffectAlgebra.IsSharp.seqPow_eq`,
  `PaperLib.EffectAlgebra.IsSharp.orthCompl_seqProd_self`,
  `PaperLib.EffectAlgebra.IsSharp.seqProd_eq_zero_of_orthogonal`
- `PaperLib.SequentialEffectHom`, `PaperLib.SequentialEffectEquiv`
- `PaperLib.BooleanAlgebra.toSequentialEffectAlgebra`, `PaperLib.Bool.toSequentialEffectAlgebra`,
  `PaperLib.unitInterval.toSequentialEffectAlgebra`, `PaperLib.unitInterval.nthRoot`,
  `PaperLib.unitInterval.existsUnique_nthRoot_toSequentialEffectAlgebra`,
  `PaperLib.unitInterval.isEmpty_sequentialEffectEquiv_booleanAlgebra`
-/

public section

namespace PaperLib

/-- A *sequential effect algebra* (Gudder and Greechie, 2002) is an effect algebra `E` equipped
with a sequential product `seqProd : E → E → E` satisfying additivity in the second argument
(`sea1`), left identity `1 ∘ a = a` (`sea2`), symmetry of zero products (`sea3`), compatibility
with orthosupplements (`sea4_orthCompl`) and associativity for commuting pairs (`sea4_assoc`),
and closure of commutants under sequential products (`sea5_seqProd`) and partial sums
(`sea5_padd`). -/
class SequentialEffectAlgebra (E : Type*) extends EffectAlgebra E where
  /-- Sequential product `a ∘ b`. -/
  seqProd : E → E → E
  /-- Axiom (SEA1): `seqProd a` preserves partial orthogonal addition in its second argument. -/
  sea1 : ∀ (a : E) {b c s : E}, EffectAlgebra.padd b c = some s →
    EffectAlgebra.padd (seqProd a b) (seqProd a c) = some (seqProd a s)
  /-- Axiom (SEA2): `1` is a left identity for `seqProd`. -/
  sea2 : ∀ a : E, seqProd (1 : E) a = a
  /-- Axiom (SEA3): if `seqProd a b = 0`, then `seqProd a b = seqProd b a`. -/
  sea3 : ∀ a b : E, seqProd a b = 0 → seqProd a b = seqProd b a
  /-- Axiom (SEA4i): sequential commutativity passes to orthosupplements. -/
  sea4_orthCompl : ∀ a b : E, seqProd a b = seqProd b a →
    seqProd a (EffectAlgebra.orthCompl b) = seqProd (EffectAlgebra.orthCompl b) a
  /-- Axiom (SEA4ii): sequential commutativity of `a` and `b` implies associativity
  `a ∘ (b ∘ c) = (a ∘ b) ∘ c`. -/
  sea4_assoc : ∀ a b c : E, seqProd a b = seqProd b a →
    seqProd a (seqProd b c) = seqProd (seqProd a b) c
  /-- Axiom (SEA5i): if `c` commutes sequentially with `a` and `b`, then `c` commutes sequentially
  with `seqProd a b`. -/
  sea5_seqProd : ∀ a b c : E, seqProd c a = seqProd a c → seqProd c b = seqProd b c →
    seqProd c (seqProd a b) = seqProd (seqProd a b) c
  /-- Axiom (SEA5ii): if `a ⊕ b = ab` and `c` commutes sequentially with `a` and `b`, then `c`
  commutes sequentially with `ab`. -/
  sea5_padd : ∀ a b ab c : E, EffectAlgebra.padd a b = some ab →
    seqProd c a = seqProd a c → seqProd c b = seqProd b c → seqProd c ab = seqProd ab c

namespace EffectAlgebra

/-- Left multiplication by `a` preserves orthogonality in a sequential effect algebra. -/
theorem Orthogonal.seqProd_right {E : Type*} [SequentialEffectAlgebra E]
    {b c : E} (h : Orthogonal b c) (a : E) :
    Orthogonal (SequentialEffectAlgebra.seqProd a b) (SequentialEffectAlgebra.seqProd a c) :=
  orthogonal_of_padd_eq_some (SequentialEffectAlgebra.sea1 a (padd_eq_some_oadd h))

end EffectAlgebra

namespace SequentialEffectAlgebra

open EffectAlgebra

section Ext

/-- Two `SequentialEffectAlgebra` instances on the same carrier `E` with the same `0`, `1`,
`padd`, and `seqProd` are equal. -/
@[ext]
theorem ext_inst {E : Type*} {A B : SequentialEffectAlgebra E}
    (h0 : @Zero.zero E A.toZero = @Zero.zero E B.toZero)
    (h1 : @One.one E A.toOne = @One.one E B.toOne)
    (hp : ∀ x y : E, @EffectAlgebra.padd E A.toEffectAlgebra x y =
      @EffectAlgebra.padd E B.toEffectAlgebra x y)
    (hs : ∀ x y : E, @seqProd E A x y = @seqProd E B x y) : A = B := by
  have hea : A.toEffectAlgebra = B.toEffectAlgebra := EffectAlgebra.ext_inst h0 h1 hp
  cases A with | @mk eaA spA _ _ _ _ _ _ _ =>
  cases B with | @mk eaB spB _ _ _ _ _ _ _ =>
  dsimp only at hea hs
  subst hea
  have hsp : spA = spB := funext₂ hs
  subst hsp
  rfl

end Ext

section Core

variable {E : Type*} [SequentialEffectAlgebra E]

/-- Two elements `a` and `b` of a sequential effect algebra are *sequentially independent*
(`SeqIndep a b`, denoted $a \mid b$) if `seqProd a b = seqProd b a`. -/
def SeqIndep (a b : E) : Prop := seqProd a b = seqProd b a

/-- Definitional unfolding of `SequentialEffectAlgebra.SeqIndep`. -/
lemma seqIndep_def (a b : E) : SeqIndep a b = (seqProd a b = seqProd b a) := (rfl)

/-- Characterization of `SequentialEffectAlgebra.SeqIndep`. -/
@[simp, grind =]
theorem seqIndep_iff {a b : E} : SeqIndep a b ↔ seqProd a b = seqProd b a := Iff.rfl

/-- Symmetry of sequential independence. -/
@[symm]
theorem SeqIndep.symm {a b : E} (h : SeqIndep a b) : SeqIndep b a :=
  seqIndep_iff.mpr (seqIndep_iff.mp h).symm

/-- Symmetric equivalence for sequential independence. -/
theorem seqIndep_comm {a b : E} : SeqIndep a b ↔ SeqIndep b a :=
  ⟨SeqIndep.symm, SeqIndep.symm⟩

/-- Symmetry typeclass instance for `SequentialEffectAlgebra.SeqIndep`. -/
instance instSymmSeqIndep : Std.Symm (SeqIndep (E := E)) := ⟨fun _ _ ↦ SeqIndep.symm⟩

/-- Reflexivity of sequential independence. -/
theorem SeqIndep.refl (a : E) : SeqIndep a a := seqIndep_iff.mpr rfl

/-- Reflexivity typeclass instance for `SequentialEffectAlgebra.SeqIndep`. -/
instance instReflSeqIndep : Std.Refl (SeqIndep (E := E)) := ⟨SeqIndep.refl⟩

/-- Right annihilation: `seqProd a 0 = 0`. -/
@[simp, grind =]
theorem seqProd_zero_right (a : E) : seqProd a (0 : E) = 0 :=
  eq_of_padd_eq_left (sea1 a (one_padd_zero (E := E))) (padd_zero (seqProd a (1 : E)))

/-- Left annihilation: `seqProd 0 a = 0`. -/
@[simp, grind =]
theorem seqProd_zero_left (a : E) : seqProd (0 : E) a = 0 :=
  (sea3 a 0 (seqProd_zero_right a)).symm.trans (seqProd_zero_right a)

/-- Left unit law: `seqProd 1 a = a`. -/
@[simp, grind =]
theorem seqProd_one_left (a : E) : seqProd (1 : E) a = a := sea2 a

/-- Right unit law: `seqProd a 1 = a`. -/
@[simp, grind =]
theorem seqProd_one_right (a : E) : seqProd a (1 : E) = a := by
  have h0 : seqProd a (0 : E) = seqProd (0 : E) a := by
    rw [seqProd_zero_right, seqProd_zero_left]
  have h1 : seqProd a (orthCompl (0 : E)) = seqProd (orthCompl (0 : E)) a :=
    sea4_orthCompl a 0 h0
  rw [orthCompl_zero, seqProd_one_left] at h1
  exact h1

/-- `0` is sequentially independent of every element on the left. -/
theorem SeqIndep.zero_left (a : E) : SeqIndep (0 : E) a := by
  rw [seqIndep_iff, seqProd_zero_left, seqProd_zero_right]

/-- `0` is sequentially independent of every element on the right. -/
theorem SeqIndep.zero_right (a : E) : SeqIndep a (0 : E) :=
  (SeqIndep.zero_left a).symm

/-- `1` is sequentially independent of every element on the left. -/
theorem SeqIndep.one_left (a : E) : SeqIndep (1 : E) a := by
  rw [seqIndep_iff, seqProd_one_left, seqProd_one_right]

/-- `1` is sequentially independent of every element on the right. -/
theorem SeqIndep.one_right (a : E) : SeqIndep a (1 : E) :=
  (SeqIndep.one_left a).symm

/-- Sequential independence passes to the orthosupplement on the right. -/
theorem SeqIndep.orthCompl_right {a b : E} (h : SeqIndep a b) : SeqIndep a (orthCompl b) :=
  seqIndep_iff.mpr (sea4_orthCompl a b (seqIndep_iff.mp h))

/-- Sequential independence passes to the orthosupplement on the left. -/
theorem SeqIndep.orthCompl_left {a b : E} (h : SeqIndep a b) : SeqIndep (orthCompl a) b :=
  h.symm.orthCompl_right.symm

/-- Equivalence for sequential independence with an orthosupplement on the right. -/
theorem seqIndep_orthCompl_right_iff {a b : E} : SeqIndep a (orthCompl b) ↔ SeqIndep a b :=
  ⟨fun h ↦ by simpa only [orthCompl_orthCompl] using h.orthCompl_right, SeqIndep.orthCompl_right⟩

/-- Equivalence for sequential independence with an orthosupplement on the left. -/
theorem seqIndep_orthCompl_left_iff {a b : E} : SeqIndep (orthCompl a) b ↔ SeqIndep a b :=
  ⟨fun h ↦ by simpa only [orthCompl_orthCompl] using h.orthCompl_left, SeqIndep.orthCompl_left⟩

/-- Sequential independence is closed under `seqProd` on the right. -/
theorem SeqIndep.seqProd_right {c a b : E} (hca : SeqIndep c a) (hcb : SeqIndep c b) :
    SeqIndep c (seqProd a b) :=
  seqIndep_iff.mpr (sea5_seqProd a b c (seqIndep_iff.mp hca) (seqIndep_iff.mp hcb))

/-- Sequential independence is closed under `seqProd` on the left. -/
theorem SeqIndep.seqProd_left {a b c : E} (hac : SeqIndep a c) (hbc : SeqIndep b c) :
    SeqIndep (seqProd a b) c :=
  (SeqIndep.seqProd_right hac.symm hbc.symm).symm

/-- Sequential independence is closed under `padd` on the right. -/
theorem SeqIndep.padd_right {a b ab c : E} (hab : padd a b = some ab)
    (hca : SeqIndep c a) (hcb : SeqIndep c b) : SeqIndep c ab :=
  seqIndep_iff.mpr (sea5_padd a b ab c hab (seqIndep_iff.mp hca) (seqIndep_iff.mp hcb))

/-- Sequential independence is closed under `oadd` on the right. -/
theorem SeqIndep.oadd_right {c a b : E} (hab : Orthogonal a b)
    (hca : SeqIndep c a) (hcb : SeqIndep c b) : SeqIndep c (oadd a b) :=
  SeqIndep.padd_right (padd_eq_some_oadd hab) hca hcb

/-- Sequential independence is closed under `oadd` on the left. -/
theorem SeqIndep.oadd_left {a b c : E} (hab : Orthogonal a b)
    (hac : SeqIndep a c) (hbc : SeqIndep b c) : SeqIndep (oadd a b) c :=
  (SeqIndep.oadd_right hab hac.symm hbc.symm).symm

/-- Associativity `a ∘ (b ∘ c) = (a ∘ b) ∘ c` whenever `SeqIndep a b`. -/
theorem SeqIndep.assoc {a b : E} (h : SeqIndep a b) (c : E) :
    seqProd a (seqProd b c) = seqProd (seqProd a b) c :=
  sea4_assoc a b c (seqIndep_iff.mp h)

/-- Left distributivity over totalized orthogonal sums: `a ∘ (b ⊕ c) = (a ∘ b) ⊕ (a ∘ c)`
whenever `Orthogonal b c`. -/
theorem seqProd_oadd (a : E) {b c : E} (hbc : Orthogonal b c) :
    seqProd a (oadd b c) = oadd (seqProd a b) (seqProd a c) :=
  (oadd_eq_of_padd_eq_some (sea1 a (padd_eq_some_oadd hbc))).symm

/-- Orthosupplement decomposition for sequential products:
`padd (seqProd a b) (seqProd a (orthCompl b)) = some a`. -/
theorem padd_seqProd_orthCompl (a b : E) :
    padd (seqProd a b) (seqProd a (orthCompl b)) = some a := by
  have h := sea1 a (padd_orthCompl b)
  rwa [seqProd_one_right] at h

/-- `seqProd a b` and `seqProd a (orthCompl b)` are orthogonal. -/
theorem orthogonal_seqProd_orthCompl (a b : E) :
    Orthogonal (seqProd a b) (seqProd a (orthCompl b)) :=
  orthogonal_of_padd_eq_some (padd_seqProd_orthCompl a b)

/-- `oadd (seqProd a b) (seqProd a (orthCompl b)) = a`. -/
theorem oadd_seqProd_orthCompl (a b : E) :
    oadd (seqProd a b) (seqProd a (orthCompl b)) = a :=
  oadd_eq_of_padd_eq_some (padd_seqProd_orthCompl a b)

/-- Every sequential product is bounded on the left: `seqProd a b ≤ a`. -/
theorem seqProd_le_left (a b : E) : seqProd a b ≤ a :=
  le_of_padd_eq_some (padd_seqProd_orthCompl a b)

/-- If `SeqIndep a b`, then `seqProd a b ≤ b`. -/
theorem seqProd_le_right_of_seqIndep {a b : E} (h : SeqIndep a b) : seqProd a b ≤ b := by
  rw [seqIndep_iff.mp h]
  exact seqProd_le_left b a

/-- Monotonicity of `seqProd` in its second argument: `b ≤ c → seqProd a b ≤ seqProd a c`. -/
theorem seqProd_mono_right (a : E) {b c : E} (hbc : b ≤ c) : seqProd a b ≤ seqProd a c := by
  obtain ⟨d, hd⟩ := exists_padd_of_le hbc
  exact le_of_padd_eq_some (sea1 a hd)

/-- Partial-sum decomposition of `seqProd` under `b ≤ c`:
`padd (seqProd a b) (seqProd a (orthCompl (oadd b (orthCompl c)))) = some (seqProd a c)`. -/
theorem padd_seqProd_of_le (a : E) {b c : E} (hbc : b ≤ c) :
    padd (seqProd a b) (seqProd a (orthCompl (oadd b (orthCompl c)))) = some (seqProd a c) :=
  sea1 a (orthCompl_oadd_orthCompl_padd hbc)

/-! ### Sequential Powers and Roots -/

/-- Iterated sequential power `seqPow a n`: `seqPow a 0 = 1` and
`seqPow a (n + 1) = seqProd a (seqPow a n)`. -/
def seqPow (a : E) : ℕ → E
  | 0 => 1
  | n + 1 => seqProd a (seqPow a n)

/-- Zeroth sequential power `seqPow a 0 = 1`. -/
@[simp, grind =]
theorem seqPow_zero (a : E) : seqPow a 0 = 1 := (rfl)

/-- Successor step for sequential powers: `seqPow a (n + 1) = seqProd a (seqPow a n)`. -/
@[simp, grind =]
theorem seqPow_succ (a : E) (n : ℕ) : seqPow a (n + 1) = seqProd a (seqPow a n) := (rfl)

/-- First sequential power `seqPow a 1 = a`. -/
@[grind =]
theorem seqPow_one (a : E) : seqPow a 1 = a := by
  rw [seqPow_succ, seqPow_zero, seqProd_one_right]

/-- Second sequential power `seqPow a 2 = seqProd a a`. -/
@[grind =]
theorem seqPow_two (a : E) : seqPow a 2 = seqProd a a := by
  rw [seqPow_succ, seqPow_one]

/-- Sequential independence propagates to powers on the right. -/
theorem SeqIndep.seqPow_right {a b : E} (h : SeqIndep a b) (n : ℕ) : SeqIndep a (seqPow b n) := by
  induction n with
  | zero => rw [seqPow_zero]; exact SeqIndep.one_right a
  | succ n ih => rw [seqPow_succ]; exact h.seqProd_right ih

/-- Sequential independence propagates to powers on the left. -/
theorem SeqIndep.seqPow_left {a b : E} (h : SeqIndep a b) (n : ℕ) : SeqIndep (seqPow a n) b :=
  (h.symm.seqPow_right n).symm

/-- Sequential independence propagates to powers in both arguments. -/
theorem SeqIndep.seqPow_seqPow {a b : E} (h : SeqIndep a b) (m n : ℕ) :
    SeqIndep (seqPow a m) (seqPow b n) :=
  (h.seqPow_left m).seqPow_right n

/-- Additive exponent law: `seqPow a (m + n) = seqProd (seqPow a m) (seqPow a n)`. -/
theorem seqPow_add (a : E) (m n : ℕ) :
    seqPow a (m + n) = seqProd (seqPow a m) (seqPow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, seqPow_zero, seqProd_one_left]
  | succ m ih =>
    rw [Nat.succ_add, seqPow_succ, ih, seqPow_succ]
    exact ((SeqIndep.refl a).seqPow_right m).assoc (seqPow a n)

/-- Multiplicative exponent law: `seqPow a (m * n) = seqPow (seqPow a m) n`. -/
theorem seqPow_mul (a : E) (m n : ℕ) : seqPow a (m * n) = seqPow (seqPow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, seqPow_zero, seqPow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, seqPow_add, ih, seqPow_succ]

/-- When `SeqIndep a b`, powers distribute over `seqProd`:
`seqPow (seqProd a b) n = seqProd (seqPow a n) (seqPow b n)`. -/
theorem SeqIndep.seqPow_seqProd {a b : E} (h : SeqIndep a b) (n : ℕ) :
    seqPow (seqProd a b) n = seqProd (seqPow a n) (seqPow b n) := by
  induction n with
  | zero => rw [seqPow_zero, seqPow_zero, seqPow_zero, seqProd_one_left]
  | succ n ih =>
    rw [seqPow_succ, ih, seqPow_succ, seqPow_succ]
    have h1 : SeqIndep b (seqPow a n) := h.symm.seqPow_right n
    have h2 : SeqIndep a (seqPow a n) := (SeqIndep.refl a).seqPow_right n
    calc
      seqProd (seqProd a b) (seqProd (seqPow a n) (seqPow b n))
          = seqProd a (seqProd b (seqProd (seqPow a n) (seqPow b n))) := (h.assoc _).symm
      _ = seqProd a (seqProd (seqProd b (seqPow a n)) (seqPow b n)) := by rw [h1.assoc]
      _ = seqProd a (seqProd (seqProd (seqPow a n) b) (seqPow b n)) := by
            rw [seqIndep_iff.mp h1]
      _ = seqProd a (seqProd (seqPow a n) (seqProd b (seqPow b n))) := by
            rw [← h1.symm.assoc]
      _ = seqProd (seqProd a (seqPow a n)) (seqProd b (seqPow b n)) := h2.assoc _

/-- Sequential powers of `a` are antitone in the exponent: `m ≤ n → seqPow a n ≤ seqPow a m`. -/
theorem seqPow_antitone (a : E) : Antitone (seqPow a) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [seqPow_succ]
  exact seqProd_le_right_of_seqIndep ((SeqIndep.refl a).seqPow_right n)

/-- Every positive sequential power satisfies `seqPow a n ≤ a`. -/
theorem seqPow_le_self (a : E) {n : ℕ} (hn : 1 ≤ n) : seqPow a n ≤ a :=
  (seqPow_antitone a hn).trans_eq (seqPow_one a)

/-- If `seqPow a m = 0` and `m ≤ n`, then `seqPow a n = 0`. -/
theorem seqPow_eq_zero_of_le {a : E} {m n : ℕ} (h : seqPow a m = 0) (hmn : m ≤ n) :
    seqPow a n = 0 :=
  EffectAlgebra.le_zero_iff.mp ((seqPow_antitone a hmn).trans h.le)

/-- `b` is an *`n`-th sequential root* of `a` (`IsNthRoot n b a`) if `seqPow b n = a`. -/
def IsNthRoot (n : ℕ) (b a : E) : Prop := seqPow b n = a

/-- Definitional unfolding of `SequentialEffectAlgebra.IsNthRoot`. -/
lemma isNthRoot_def (n : ℕ) (b a : E) : IsNthRoot n b a = (seqPow b n = a) := (rfl)

/-- Characterization of `SequentialEffectAlgebra.IsNthRoot`. -/
@[simp, grind =]
theorem isNthRoot_iff {n : ℕ} {b a : E} : IsNthRoot n b a ↔ seqPow b n = a := Iff.rfl

/-- `b` is a *sequential square root* of `a` (`IsSquareRoot b a`) if `IsNthRoot 2 b a`. -/
def IsSquareRoot (b a : E) : Prop := IsNthRoot 2 b a

/-- Definitional unfolding of `SequentialEffectAlgebra.IsSquareRoot`. -/
lemma isSquareRoot_def (b a : E) : IsSquareRoot b a = IsNthRoot 2 b a := (rfl)

/-- Characterization of `SequentialEffectAlgebra.IsSquareRoot`:
`IsSquareRoot b a ↔ seqProd b b = a`. -/
@[simp, grind =]
theorem isSquareRoot_iff {b a : E} : IsSquareRoot b a ↔ seqProd b b = a := by
  rw [isSquareRoot_def, isNthRoot_iff, seqPow_two]

/-! ### Characterizations of Sharp Elements -/

/-- Four-way equivalence characterizing sharp elements in a sequential effect algebra:
`IsSharp a`, `seqProd a (orthCompl a) = 0`, `seqProd (orthCompl a) a = 0`, and
`seqProd a a = a`. -/
theorem isSharp_tfae (a : E) :
    List.TFAE
      [EffectAlgebra.IsSharp a,
       seqProd a (orthCompl a) = 0,
       seqProd (orthCompl a) a = 0,
       seqProd a a = a] := by
  tfae_have 1 → 2 := fun h ↦ by
    exact isSharp_iff.mp h (seqProd a (orthCompl a)) (seqProd_le_left a (orthCompl a))
      (seqProd_le_right_of_seqIndep (SeqIndep.refl a).orthCompl_right)
  tfae_have 2 → 3 := fun h ↦ (sea3 a (orthCompl a) h).symm.trans h
  tfae_have 3 → 2 := fun h ↦ (sea3 (orthCompl a) a h).symm.trans h
  tfae_have 2 → 4 := fun h ↦ by
    have hp := padd_seqProd_orthCompl a a
    rw [h, padd_zero] at hp
    exact Option.some.inj hp
  tfae_have 4 → 2 := fun h ↦ by
    have hp := padd_seqProd_orthCompl a a
    rw [h] at hp
    exact eq_of_padd_eq_left hp (padd_zero a)
  tfae_have 2 → 1 := fun h ↦ by
    have h' : seqProd (orthCompl a) a = 0 := (sea3 a (orthCompl a) h).symm.trans h
    refine isSharp_iff.mpr fun z hza hzac ↦ ?_
    have haz : seqProd a z = 0 :=
      EffectAlgebra.le_zero_iff.mp ((seqProd_mono_right a hzac).trans_eq h)
    have hza0 : seqProd z a = 0 := (sea3 a z haz).symm.trans haz
    have hacz : seqProd (orthCompl a) z = 0 :=
      EffectAlgebra.le_zero_iff.mp ((seqProd_mono_right (orthCompl a) hza).trans_eq h')
    have hzac0 : seqProd z (orthCompl a) = 0 := (sea3 (orthCompl a) z hacz).symm.trans hacz
    have hp := padd_seqProd_orthCompl z a
    rw [hza0, hzac0, zero_padd] at hp
    exact (Option.some.inj hp).symm
  tfae_finish

/-- An element `a` is sharp if and only if `seqProd a (orthCompl a) = 0`. -/
theorem isSharp_iff_seqProd_orthCompl {a : E} :
    EffectAlgebra.IsSharp a ↔ seqProd a (orthCompl a) = 0 :=
  (isSharp_tfae a).out 1 2

/-- An element `a` is sharp if and only if `seqProd (orthCompl a) a = 0`. -/
theorem isSharp_iff_orthCompl_seqProd {a : E} :
    EffectAlgebra.IsSharp a ↔ seqProd (orthCompl a) a = 0 :=
  (isSharp_tfae a).out 1 3

/-- An element `a` is sharp if and only if `a` is idempotent: `seqProd a a = a`. -/
theorem isSharp_iff_idempotent {a : E} :
    EffectAlgebra.IsSharp a ↔ seqProd a a = a :=
  (isSharp_tfae a).out 1 4

end Core

end SequentialEffectAlgebra

namespace EffectAlgebra.IsSharp

open SequentialEffectAlgebra

variable {E : Type*} [SequentialEffectAlgebra E]

/-- Any element `b ≤ a` below a sharp element `a` is sequentially independent of `a`. -/
theorem seqIndep_of_le {a b : E} (ha : IsSharp a) (hba : b ≤ a) : SeqIndep a b := by
  have h0 : seqProd (orthCompl a) b = 0 :=
    le_zero_iff.mp ((seqProd_mono_right (orthCompl a) hba).trans_eq
      (isSharp_iff_orthCompl_seqProd.mp ha))
  have hcomm : SeqIndep (orthCompl a) b :=
    seqIndep_iff.mpr (sea3 (orthCompl a) b h0)
  exact seqIndep_orthCompl_left_iff.mp hcomm

/-- If `a` is sharp and `b ≤ a`, then `seqProd b a = b`. -/
theorem seqProd_eq_of_le_left {a b : E} (ha : IsSharp a) (hba : b ≤ a) : seqProd b a = b := by
  have h0 : seqProd (orthCompl a) b = 0 :=
    le_zero_iff.mp ((seqProd_mono_right (orthCompl a) hba).trans_eq
      (isSharp_iff_orthCompl_seqProd.mp ha))
  have h0' : seqProd b (orthCompl a) = 0 := (sea3 (orthCompl a) b h0).symm.trans h0
  have hp := padd_seqProd_orthCompl b a
  rw [h0', padd_zero] at hp
  exact Option.some.inj hp

/-- If `a` is sharp and `b ≤ a`, then `seqProd a b = b`. -/
theorem seqProd_eq_of_le {a b : E} (ha : IsSharp a) (hba : b ≤ a) : seqProd a b = b := by
  rw [seqIndep_iff.mp (ha.seqIndep_of_le hba)]
  exact ha.seqProd_eq_of_le_left hba

/-- Every sharp element is sequentially idempotent: `seqProd a a = a`. -/
theorem seqProd_self {a : E} (ha : IsSharp a) : seqProd a a = a :=
  isSharp_iff_idempotent.mp ha

/-- Every positive sequential power of a sharp element equals itself. -/
theorem seqPow_eq {a : E} (ha : IsSharp a) {n : ℕ} (hn : 1 ≤ n) : seqPow a n = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact seqPow_one a
    | succ m =>
      rw [seqPow_succ, ih (by omega), ha.seqProd_self]

/-- For a sharp element `a`, `seqProd (orthCompl a) a = 0`. -/
theorem orthCompl_seqProd_self {a : E} (ha : IsSharp a) : seqProd (orthCompl a) a = 0 :=
  isSharp_iff_orthCompl_seqProd.mp ha

/-- If `a` is sharp and `Orthogonal a b`, then `seqProd a b = 0`. -/
theorem seqProd_eq_zero_of_orthogonal {a b : E} (ha : IsSharp a) (hab : Orthogonal a b) :
    seqProd a b = 0 :=
  le_zero_iff.mp ((seqProd_mono_right a (orthogonal_iff_le_orthCompl.mp hab.symm)).trans_eq
    (isSharp_iff_seqProd_orthCompl.mp ha))

end EffectAlgebra.IsSharp

/-! ### Sequential Effect Algebra Morphisms and Isomorphisms -/

/-- A *sequential effect algebra morphism* `φ : E₁ → E₂` is an `EffectAlgHom` preserving the
sequential product `seqProd`. -/
structure SequentialEffectHom (E₁ E₂ : Type*)
    [SequentialEffectAlgebra E₁] [SequentialEffectAlgebra E₂]
    extends EffectAlgebra.EffectAlgHom E₁ E₂ where
  /-- Preservation of the sequential product `seqProd`. -/
  map_seqProd' : ∀ a b : E₁, toFun (SequentialEffectAlgebra.seqProd a b) =
    SequentialEffectAlgebra.seqProd (toFun a) (toFun b)

/-- A *sequential effect algebra isomorphism* `φ : E₁ ≃ E₂` is an `EffectAlgIso` preserving the
sequential product `seqProd`. -/
structure SequentialEffectEquiv (E₁ E₂ : Type*)
    [SequentialEffectAlgebra E₁] [SequentialEffectAlgebra E₂]
    extends EffectAlgebra.EffectAlgIso E₁ E₂ where
  /-- Preservation of the sequential product `seqProd`. -/
  map_seqProd' : ∀ a b : E₁, toFun (SequentialEffectAlgebra.seqProd a b) =
    SequentialEffectAlgebra.seqProd (toFun a) (toFun b)

namespace SequentialEffectHom

section

variable {E₁ E₂ : Type*} [SequentialEffectAlgebra E₁] [SequentialEffectAlgebra E₂]

/-- `FunLike` coercion viewing a `SequentialEffectHom` as a map `E₁ → E₂`. -/
instance instFunLike : FunLike (SequentialEffectHom E₁ E₂) E₁ E₂ where
  coe f := f.toEffectAlgHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Pointwise extensionality for `SequentialEffectHom`. -/
@[ext]
theorem ext {f g : SequentialEffectHom E₁ E₂} (h : ∀ x : E₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Preservation of `1`. -/
@[simp, grind =]
theorem map_one (f : SequentialEffectHom E₁ E₂) : f 1 = 1 :=
  f.toEffectAlgHom.map_one

/-- Preservation of `padd`. -/
theorem map_padd (f : SequentialEffectHom E₁ E₂) {a b s : E₁}
    (h : EffectAlgebra.padd a b = some s) :
    EffectAlgebra.padd (f a) (f b) = some (f s) :=
  f.toEffectAlgHom.map_padd h

/-- Preservation of `Orthogonal`. -/
theorem map_orthogonal (f : SequentialEffectHom E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) : EffectAlgebra.Orthogonal (f a) (f b) :=
  f.toEffectAlgHom.map_orthogonal h

/-- Preservation of `oadd`. -/
theorem map_oadd (f : SequentialEffectHom E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) :
    f (EffectAlgebra.oadd a b) = EffectAlgebra.oadd (f a) (f b) :=
  f.toEffectAlgHom.map_oadd h

/-- Preservation of `0`. -/
@[simp, grind =]
theorem map_zero (f : SequentialEffectHom E₁ E₂) : f 0 = 0 :=
  f.toEffectAlgHom.map_zero

/-- Preservation of `orthCompl`. -/
@[simp, grind =]
theorem map_orthCompl (f : SequentialEffectHom E₁ E₂) (a : E₁) :
    f (EffectAlgebra.orthCompl a) = EffectAlgebra.orthCompl (f a) :=
  f.toEffectAlgHom.map_orthCompl a

/-- Monotonicity of a `SequentialEffectHom`. -/
theorem mono (f : SequentialEffectHom E₁ E₂) {a b : E₁} (h : a ≤ b) : f a ≤ f b :=
  f.toEffectAlgHom.mono h

/-- Preservation of `seqProd`. -/
@[simp, grind =]
theorem map_seqProd (f : SequentialEffectHom E₁ E₂) (a b : E₁) :
    f (SequentialEffectAlgebra.seqProd a b) = SequentialEffectAlgebra.seqProd (f a) (f b) :=
  f.map_seqProd' a b

/-- Preservation of sequential independence `SeqIndep`. -/
theorem map_seqIndep (f : SequentialEffectHom E₁ E₂) {a b : E₁}
    (h : SequentialEffectAlgebra.SeqIndep a b) :
    SequentialEffectAlgebra.SeqIndep (f a) (f b) := by
  rw [SequentialEffectAlgebra.seqIndep_iff, ← f.map_seqProd, ← f.map_seqProd,
    SequentialEffectAlgebra.seqIndep_iff.mp h]

/-- Preservation of sequential powers `seqPow`. -/
theorem map_seqPow (f : SequentialEffectHom E₁ E₂) (a : E₁) (n : ℕ) :
    f (SequentialEffectAlgebra.seqPow a n) = SequentialEffectAlgebra.seqPow (f a) n := by
  induction n with
  | zero => rw [SequentialEffectAlgebra.seqPow_zero, SequentialEffectAlgebra.seqPow_zero,
      f.map_one]
  | succ n ih =>
    rw [SequentialEffectAlgebra.seqPow_succ, f.map_seqProd, ih,
      SequentialEffectAlgebra.seqPow_succ]

/-- Preservation of $n$-th sequential roots `IsNthRoot`. -/
theorem map_isNthRoot (f : SequentialEffectHom E₁ E₂) {n : ℕ} {b a : E₁}
    (h : SequentialEffectAlgebra.IsNthRoot n b a) :
    SequentialEffectAlgebra.IsNthRoot n (f b) (f a) := by
  rw [SequentialEffectAlgebra.isNthRoot_iff, ← f.map_seqPow,
    SequentialEffectAlgebra.isNthRoot_iff.mp h]

/-- Preservation of sequential square roots `IsSquareRoot`. -/
theorem map_isSquareRoot (f : SequentialEffectHom E₁ E₂) {b a : E₁}
    (h : SequentialEffectAlgebra.IsSquareRoot b a) :
    SequentialEffectAlgebra.IsSquareRoot (f b) (f a) :=
  f.map_isNthRoot h

/-- Preservation of sharp elements `EffectAlgebra.IsSharp`. -/
theorem map_isSharp (f : SequentialEffectHom E₁ E₂) {a : E₁}
    (h : EffectAlgebra.IsSharp a) : EffectAlgebra.IsSharp (f a) := by
  rw [SequentialEffectAlgebra.isSharp_iff_idempotent] at h ⊢
  rw [← f.map_seqProd, h]

/-- Identity morphism of a sequential effect algebra. -/
def id (E : Type*) [SequentialEffectAlgebra E] : SequentialEffectHom E E where
  toFun := fun x ↦ x
  map_one' := rfl
  map_padd' := fun h ↦ h
  map_seqProd' _ _ := rfl

/-- Evaluation of `SequentialEffectHom.id`. -/
@[simp, grind =]
theorem id_apply (E : Type*) [SequentialEffectAlgebra E] (x : E) : id E x = x := (rfl)

/-- Composition of sequential effect algebra morphisms. -/
def comp {E₃ : Type*} [SequentialEffectAlgebra E₃]
    (g : SequentialEffectHom E₂ E₃) (f : SequentialEffectHom E₁ E₂) :
    SequentialEffectHom E₁ E₃ where
  toFun := fun x ↦ g (f x)
  map_one' := by rw [f.map_one, g.map_one]
  map_padd' h := g.map_padd (f.map_padd h)
  map_seqProd' a b := by rw [f.map_seqProd, g.map_seqProd]

/-- Evaluation of `SequentialEffectHom.comp`. -/
@[simp, grind =]
theorem comp_apply {E₃ : Type*} [SequentialEffectAlgebra E₃]
    (g : SequentialEffectHom E₂ E₃) (f : SequentialEffectHom E₁ E₂) (x : E₁) :
    g.comp f x = g (f x) := (rfl)

end

end SequentialEffectHom

namespace SequentialEffectEquiv

section

variable {E₁ E₂ : Type*} [SequentialEffectAlgebra E₁] [SequentialEffectAlgebra E₂]

/-- `EquivLike` instance viewing a `SequentialEffectEquiv` as a bijection `E₁ ≃ E₂`. -/
instance instEquivLike : EquivLike (SequentialEffectEquiv E₁ E₂) E₁ E₂ where
  coe f := f.toEffectAlgIso
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h1 _ := by
    cases f with | mk e₁ _ =>
    cases g with | mk e₂ _ =>
    congr
    exact DFunLike.coe_injective h1

/-- Pointwise extensionality for `SequentialEffectEquiv`. -/
@[ext]
theorem ext {f g : SequentialEffectEquiv E₁ E₂} (h : ∀ x : E₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying `SequentialEffectHom` of a `SequentialEffectEquiv`. -/
def toHom (f : SequentialEffectEquiv E₁ E₂) : SequentialEffectHom E₁ E₂ where
  toEffectAlgHom := f.toEffectAlgIso.toHom
  map_seqProd' a b := f.map_seqProd' a b

/-- Evaluation of `SequentialEffectEquiv.toHom`. -/
@[simp, grind =]
theorem toHom_apply (f : SequentialEffectEquiv E₁ E₂) (x : E₁) : f.toHom x = f x := (rfl)

/-- Preservation of `1`. -/
@[simp, grind =]
theorem map_one (f : SequentialEffectEquiv E₁ E₂) : f 1 = 1 :=
  f.toEffectAlgIso.map_one

/-- Preservation and reflection of `Orthogonal`. -/
theorem map_orthogonal_iff (f : SequentialEffectEquiv E₁ E₂) {a b : E₁} :
    EffectAlgebra.Orthogonal (f a) (f b) ↔ EffectAlgebra.Orthogonal a b :=
  f.toEffectAlgIso.map_orthogonal_iff

/-- Preservation of `oadd`. -/
theorem map_oadd (f : SequentialEffectEquiv E₁ E₂) {a b : E₁}
    (h : EffectAlgebra.Orthogonal a b) :
    f (EffectAlgebra.oadd a b) = EffectAlgebra.oadd (f a) (f b) :=
  f.toEffectAlgIso.map_oadd h

/-- Preservation of `0`. -/
@[simp, grind =]
theorem map_zero (f : SequentialEffectEquiv E₁ E₂) : f 0 = 0 :=
  f.toEffectAlgIso.map_zero

/-- Preservation of `orthCompl`. -/
@[simp, grind =]
theorem map_orthCompl (f : SequentialEffectEquiv E₁ E₂) (a : E₁) :
    f (EffectAlgebra.orthCompl a) = EffectAlgebra.orthCompl (f a) :=
  f.toEffectAlgIso.map_orthCompl a

/-- Preservation of `seqProd`. -/
@[simp, grind =]
theorem map_seqProd (f : SequentialEffectEquiv E₁ E₂) (a b : E₁) :
    f (SequentialEffectAlgebra.seqProd a b) = SequentialEffectAlgebra.seqProd (f a) (f b) :=
  f.map_seqProd' a b

/-- Preservation and reflection of sequential independence `SeqIndep`. -/
theorem map_seqIndep_iff (f : SequentialEffectEquiv E₁ E₂) {a b : E₁} :
    SequentialEffectAlgebra.SeqIndep (f a) (f b) ↔ SequentialEffectAlgebra.SeqIndep a b := by
  rw [SequentialEffectAlgebra.seqIndep_iff, SequentialEffectAlgebra.seqIndep_iff,
    ← f.map_seqProd, ← f.map_seqProd, (EquivLike.injective f).eq_iff]

/-- Preservation of sequential powers `seqPow`. -/
theorem map_seqPow (f : SequentialEffectEquiv E₁ E₂) (a : E₁) (n : ℕ) :
    f (SequentialEffectAlgebra.seqPow a n) = SequentialEffectAlgebra.seqPow (f a) n :=
  f.toHom.map_seqPow a n

/-- Preservation and reflection of $n$-th sequential roots `IsNthRoot`. -/
theorem map_isNthRoot_iff (f : SequentialEffectEquiv E₁ E₂) {n : ℕ} {b a : E₁} :
    SequentialEffectAlgebra.IsNthRoot n (f b) (f a) ↔
      SequentialEffectAlgebra.IsNthRoot n b a := by
  rw [SequentialEffectAlgebra.isNthRoot_iff, SequentialEffectAlgebra.isNthRoot_iff,
    ← f.map_seqPow, (EquivLike.injective f).eq_iff]

/-- Preservation and reflection of sequential square roots `IsSquareRoot`. -/
theorem map_isSquareRoot_iff (f : SequentialEffectEquiv E₁ E₂) {b a : E₁} :
    SequentialEffectAlgebra.IsSquareRoot (f b) (f a) ↔
      SequentialEffectAlgebra.IsSquareRoot b a :=
  f.map_isNthRoot_iff

/-- Preservation and reflection of sharp elements `EffectAlgebra.IsSharp`. -/
theorem map_isSharp_iff (f : SequentialEffectEquiv E₁ E₂) {a : E₁} :
    EffectAlgebra.IsSharp (f a) ↔ EffectAlgebra.IsSharp a := by
  rw [SequentialEffectAlgebra.isSharp_iff_idempotent,
    SequentialEffectAlgebra.isSharp_iff_idempotent, ← f.map_seqProd,
    (EquivLike.injective f).eq_iff]

/-- Identity isomorphism of a sequential effect algebra. -/
def refl (E : Type*) [SequentialEffectAlgebra E] : SequentialEffectEquiv E E where
  toEffectAlgIso := EffectAlgebra.EffectAlgIso.refl E
  map_seqProd' _ _ := rfl

/-- Evaluation of `SequentialEffectEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (E : Type*) [SequentialEffectAlgebra E] (x : E) : refl E x = x := (rfl)

/-- Inverse isomorphism `φ⁻¹ : E₂ ≃ E₁` of a sequential effect algebra isomorphism. -/
@[expose] def symm (f : SequentialEffectEquiv E₁ E₂) : SequentialEffectEquiv E₂ E₁ where
  toEffectAlgIso := f.toEffectAlgIso.symm
  map_seqProd' x y := by
    change f.toEquiv.symm (SequentialEffectAlgebra.seqProd x y) =
      SequentialEffectAlgebra.seqProd (f.toEquiv.symm x) (f.toEquiv.symm y)
    apply f.toEquiv.injective
    have hx : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have hy : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have hxy : f (f.toEquiv.symm (SequentialEffectAlgebra.seqProd x y)) =
        SequentialEffectAlgebra.seqProd x y := f.toEquiv.apply_symm_apply _
    change f (f.toEquiv.symm (SequentialEffectAlgebra.seqProd x y)) =
      f (SequentialEffectAlgebra.seqProd (f.toEquiv.symm x) (f.toEquiv.symm y))
    rw [hxy, f.map_seqProd, hx, hy]

/-- Composition of sequential effect algebra isomorphisms. -/
def trans {E₃ : Type*} [SequentialEffectAlgebra E₃]
    (f : SequentialEffectEquiv E₁ E₂) (g : SequentialEffectEquiv E₂ E₃) :
    SequentialEffectEquiv E₁ E₃ where
  toEffectAlgIso := f.toEffectAlgIso.trans g.toEffectAlgIso
  map_seqProd' a b := by
    change g (f (SequentialEffectAlgebra.seqProd a b)) =
      SequentialEffectAlgebra.seqProd (g (f a)) (g (f b))
    rw [f.map_seqProd, g.map_seqProd]

/-- Evaluation of `SequentialEffectEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply {E₃ : Type*} [SequentialEffectAlgebra E₃]
    (f : SequentialEffectEquiv E₁ E₂) (g : SequentialEffectEquiv E₂ E₃) (x : E₁) :
    f.trans g x = g (f x) := (rfl)

/-- Construct a `SequentialEffectEquiv` from a bijective `SequentialEffectHom` that reflects
orthogonality. -/
noncomputable def ofBijective (f : SequentialEffectHom E₁ E₂) (hf : Function.Bijective f)
    (horth : ∀ {a b : E₁}, EffectAlgebra.Orthogonal (f a) (f b) →
      EffectAlgebra.Orthogonal a b) :
    SequentialEffectEquiv E₁ E₂ where
  toEquiv := Equiv.ofBijective f hf
  map_one' := f.map_one
  map_orthogonal_iff' := ⟨horth, f.map_orthogonal⟩
  map_oadd' hab := f.map_oadd hab
  map_seqProd' := f.map_seqProd

/-- Evaluation of `SequentialEffectEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : SequentialEffectHom E₁ E₂) (hf : Function.Bijective f)
    (horth : ∀ {a b : E₁}, EffectAlgebra.Orthogonal (f a) (f b) →
      EffectAlgebra.Orthogonal a b) (x : E₁) :
    ofBijective f hf horth x = f x := (rfl)

end

end SequentialEffectEquiv

/-! ### Concrete Sequential Effect Algebra Models and Root Uniqueness -/

namespace BooleanAlgebra

section SequentialBridge

/-- Every Boolean algebra carries a canonical sequential effect algebra structure extending
`PaperLib.BooleanAlgebra.toEffectAlgebra` with `seqProd := (· ⊓ ·)`. Kept as a `def` rather than a
global instance to avoid diamonds with `BooleanAlgebra` and `EffectAlgebra` structures. -/
@[expose, instance_reducible]
noncomputable def toSequentialEffectAlgebra (B : Type*) [_root_.BooleanAlgebra B] :
    SequentialEffectAlgebra B where
  toEffectAlgebra := BooleanAlgebra.toEffectAlgebra B
  seqProd := (· ⊓ ·)
  sea1 a {b c s} h := by
    rw [padd_toEffectAlgebra_eq_some_iff] at h ⊢
    exact ⟨h.1.mono inf_le_right inf_le_right, by rw [← inf_sup_left, h.2]⟩
  sea2 a := top_inf_eq a
  sea3 a b _ := inf_comm a b
  sea4_orthCompl a b _ := inf_comm a _
  sea4_assoc a b c _ := (inf_assoc a b c).symm
  sea5_seqProd a b c _ _ := inf_comm c (a ⊓ b)
  sea5_padd a b ab c _ _ _ := inf_comm c ab

/-- Evaluation of `seqProd` in `PaperLib.BooleanAlgebra.toSequentialEffectAlgebra`. -/
theorem seqProd_toSequentialEffectAlgebra {B : Type*} [_root_.BooleanAlgebra B] (a b : B) :
    @SequentialEffectAlgebra.seqProd B (toSequentialEffectAlgebra B) a b = a ⊓ b := rfl

/-- Every positive sequential power in `PaperLib.BooleanAlgebra.toSequentialEffectAlgebra` equals
its base. -/
theorem seqPow_toSequentialEffectAlgebra {B : Type*} [_root_.BooleanAlgebra B] (a : B)
    {n : ℕ} (hn : 1 ≤ n) :
    @SequentialEffectAlgebra.seqPow B (toSequentialEffectAlgebra B) a n = a := by
  let _ : SequentialEffectAlgebra B := toSequentialEffectAlgebra B
  exact (isSharp_toEffectAlgebra a).seqPow_eq hn

/-- Every element of a Boolean algebra has a unique $n$-th sequential root for $n \ge 1$
(namely itself). -/
theorem existsUnique_nthRoot_toSequentialEffectAlgebra {B : Type*} [_root_.BooleanAlgebra B]
    {n : ℕ} (hn : 1 ≤ n) (a : B) :
    ∃! b : B,
      @SequentialEffectAlgebra.IsNthRoot B (toSequentialEffectAlgebra B) n b a := by
  let _ : SequentialEffectAlgebra B := toSequentialEffectAlgebra B
  refine ⟨a, seqPow_toSequentialEffectAlgebra a hn, fun b hb ↦ ?_⟩
  dsimp only at hb
  rw [SequentialEffectAlgebra.isNthRoot_iff, seqPow_toSequentialEffectAlgebra b hn] at hb
  exact hb

end SequentialBridge

end BooleanAlgebra

namespace Bool

section SequentialBridge

/-- `Bool` carries a canonical sequential effect algebra structure extending
`PaperLib.BooleanAlgebra.toEffectAlgebra Bool` with `seqProd := (· && ·)`. Kept as a `def` rather
than a global instance to avoid diamonds with
`PaperLib.BooleanAlgebra.toSequentialEffectAlgebra`. -/
@[expose, instance_reducible]
noncomputable def toSequentialEffectAlgebra : SequentialEffectAlgebra _root_.Bool where
  toEffectAlgebra := BooleanAlgebra.toEffectAlgebra _root_.Bool
  seqProd := (· && ·)
  sea1 a {b c s} h := by
    have h1 := (BooleanAlgebra.toSequentialEffectAlgebra _root_.Bool).sea1 a h
    rw [BooleanAlgebra.seqProd_toSequentialEffectAlgebra,
      BooleanAlgebra.seqProd_toSequentialEffectAlgebra,
      BooleanAlgebra.seqProd_toSequentialEffectAlgebra] at h1
    have hinf : ∀ x y : _root_.Bool, (x ⊓ y) = (x && y) := fun x y ↦ by
      cases x <;> cases y <;> rfl
    simpa only [hinf] using h1
  sea2 a := by cases a <;> rfl
  sea3 a b _ := _root_.Bool.and_comm a b
  sea4_orthCompl a b _ := _root_.Bool.and_comm a _
  sea4_assoc a b c _ := (_root_.Bool.and_assoc a b c).symm
  sea5_seqProd a b c _ _ := _root_.Bool.and_comm c (a && b)
  sea5_padd a b ab c _ _ _ := _root_.Bool.and_comm c ab

/-- Evaluation of `seqProd` in `PaperLib.Bool.toSequentialEffectAlgebra`. -/
theorem seqProd_toSequentialEffectAlgebra (a b : _root_.Bool) :
    @SequentialEffectAlgebra.seqProd _root_.Bool toSequentialEffectAlgebra a b = (a && b) := rfl

/-- `PaperLib.Bool.toSequentialEffectAlgebra` coincides with
`PaperLib.BooleanAlgebra.toSequentialEffectAlgebra Bool`. -/
theorem toSequentialEffectAlgebra_eq_booleanAlgebra :
    toSequentialEffectAlgebra = BooleanAlgebra.toSequentialEffectAlgebra _root_.Bool :=
  SequentialEffectAlgebra.ext_inst rfl rfl (fun _ _ ↦ rfl) fun x y ↦ by
    cases x <;> cases y <;> rfl

end SequentialBridge

end Bool

namespace unitInterval

section SequentialBridge

/-- The real unit interval `[0, 1]` carries a canonical sequential effect algebra structure
extending `PaperLib.unitInterval.toEffectAlgebra` with `seqProd := (· * ·)`. Kept as a `def`
rather than a global instance to avoid diamonds. -/
@[expose, instance_reducible]
noncomputable def toSequentialEffectAlgebra :
    SequentialEffectAlgebra _root_.unitInterval where
  toEffectAlgebra := unitInterval.toEffectAlgebra
  seqProd := (· * ·)
  sea1 a {b c s} h := by
    rw [padd_toEffectAlgebra_eq_some_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [Set.Icc.coe_mul, Set.Icc.coe_mul]
      nlinarith [a.2.1, a.2.2, h.1]
    · rw [Set.Icc.coe_mul, Set.Icc.coe_mul, Set.Icc.coe_mul, ← mul_add, h.2]
  sea2 a := one_mul a
  sea3 a b _ := mul_comm a b
  sea4_orthCompl a b _ := mul_comm a _
  sea4_assoc a b c _ := (mul_assoc a b c).symm
  sea5_seqProd a b c _ _ := mul_comm c (a * b)
  sea5_padd a b ab c _ _ _ := mul_comm c ab

/-- Evaluation of `seqProd` in `PaperLib.unitInterval.toSequentialEffectAlgebra`. -/
theorem seqProd_toSequentialEffectAlgebra (a b : _root_.unitInterval) :
    @SequentialEffectAlgebra.seqProd _root_.unitInterval toSequentialEffectAlgebra a b = a * b :=
  rfl

/-- Coercion of `seqPow` in `PaperLib.unitInterval.toSequentialEffectAlgebra` to `ℝ` equals the
ordinary real power `(a : ℝ) ^ n`. -/
theorem coe_seqPow_toSequentialEffectAlgebra (a : _root_.unitInterval) (n : ℕ) :
    ((@SequentialEffectAlgebra.seqPow _root_.unitInterval toSequentialEffectAlgebra a n :
        _root_.unitInterval) : ℝ) = (a : ℝ) ^ n := by
  let _ : SequentialEffectAlgebra _root_.unitInterval := toSequentialEffectAlgebra
  induction n with
  | zero => rw [SequentialEffectAlgebra.seqPow_zero, Set.Icc.coe_one, pow_zero]
  | succ n ih => rw [SequentialEffectAlgebra.seqPow_succ, seqProd_toSequentialEffectAlgebra,
      Set.Icc.coe_mul, ih, pow_succ']

/-- Principal $n$-th root `(a : ℝ) ^ (n⁻¹ : ℝ)` in `unitInterval`. -/
noncomputable def nthRoot (n : ℕ) (a : _root_.unitInterval) : _root_.unitInterval :=
  ⟨(a : ℝ) ^ (n : ℝ)⁻¹,
    Real.rpow_nonneg a.2.1 _,
    Real.rpow_le_one a.2.1 a.2.2 (inv_nonneg.mpr n.cast_nonneg)⟩

/-- Definitional unfolding of `PaperLib.unitInterval.nthRoot`. -/
lemma nthRoot_def (n : ℕ) (a : _root_.unitInterval) :
    nthRoot n a = ⟨(a : ℝ) ^ (n : ℝ)⁻¹,
      Real.rpow_nonneg a.2.1 _,
      Real.rpow_le_one a.2.1 a.2.2 (inv_nonneg.mpr n.cast_nonneg)⟩ := (rfl)

/-- Real coercion of `PaperLib.unitInterval.nthRoot`. -/
@[simp, grind =]
theorem coe_nthRoot (n : ℕ) (a : _root_.unitInterval) :
    (nthRoot n a : ℝ) = (a : ℝ) ^ (n : ℝ)⁻¹ := (rfl)

/-- `nthRoot n a` is an $n$-th sequential root of `a` in `unitInterval` for every `1 ≤ n`. -/
theorem isNthRoot_nthRoot {n : ℕ} (hn : 1 ≤ n) (a : _root_.unitInterval) :
    @SequentialEffectAlgebra.IsNthRoot _root_.unitInterval toSequentialEffectAlgebra
      n (nthRoot n a) a := by
  let _ : SequentialEffectAlgebra _root_.unitInterval := toSequentialEffectAlgebra
  rw [SequentialEffectAlgebra.isNthRoot_iff]
  ext
  rw [coe_seqPow_toSequentialEffectAlgebra, coe_nthRoot]
  exact Real.rpow_inv_natCast_pow a.2.1 (by omega)

/-- Uniqueness characterization of $n$-th sequential roots in `unitInterval` for `1 ≤ n`. -/
theorem isNthRoot_toSequentialEffectAlgebra_iff {n : ℕ} (hn : 1 ≤ n)
    {b a : _root_.unitInterval} :
    @SequentialEffectAlgebra.IsNthRoot _root_.unitInterval toSequentialEffectAlgebra n b a ↔
      b = nthRoot n a := by
  let _ : SequentialEffectAlgebra _root_.unitInterval := toSequentialEffectAlgebra
  rw [SequentialEffectAlgebra.isNthRoot_iff]
  constructor
  · intro h
    have hcoe : (b : ℝ) ^ n = (a : ℝ) := by
      simpa [coe_seqPow_toSequentialEffectAlgebra] using congrArg Subtype.val h
    ext
    rw [coe_nthRoot, ← hcoe, Real.pow_rpow_inv_natCast b.2.1 (by omega)]
  · rintro rfl
    exact isNthRoot_nthRoot hn a

/-- Every element of `unitInterval` has a unique $n$-th sequential root for $n \ge 1$. -/
theorem existsUnique_nthRoot_toSequentialEffectAlgebra {n : ℕ} (hn : 1 ≤ n)
    (a : _root_.unitInterval) :
    ∃! b : _root_.unitInterval,
      @SequentialEffectAlgebra.IsNthRoot _root_.unitInterval toSequentialEffectAlgebra n b a := by
  refine ⟨nthRoot n a, isNthRoot_nthRoot hn a, fun b hb ↦ ?_⟩
  exact (isNthRoot_toSequentialEffectAlgebra_iff hn).mp hb

/-- `unitInterval` is not sequentially effect isomorphic to any Boolean algebra. -/
theorem isEmpty_sequentialEffectEquiv_booleanAlgebra (B : Type*) [_root_.BooleanAlgebra B] :
    IsEmpty (@SequentialEffectEquiv _root_.unitInterval B
      toSequentialEffectAlgebra (BooleanAlgebra.toSequentialEffectAlgebra B)) := by
  let _ : SequentialEffectAlgebra _root_.unitInterval := toSequentialEffectAlgebra
  let _ : SequentialEffectAlgebra B := BooleanAlgebra.toSequentialEffectAlgebra B
  refine ⟨fun φ ↦ ?_⟩
  let x : _root_.unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hx : EffectAlgebra.IsSharp x :=
    φ.map_isSharp_iff.mp (BooleanAlgebra.isSharp_toEffectAlgebra (φ x))
  exact not_isSharp_half_toEffectAlgebra hx

end SequentialBridge

end unitInterval

end PaperLib
