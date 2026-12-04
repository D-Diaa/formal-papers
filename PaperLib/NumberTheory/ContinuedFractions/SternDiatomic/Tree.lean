module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Order.Field.Basic

/-!
# The Positive Rational Stern–Brocot Binary Tree and Euclidean Word Bijection

This module constructs the child and parent maps on the positive rational numbers
$\mathbb{Q}_{>0} = \{q \in \mathbb{Q} \mid 0 < q\}$, establishes their exact reduced numerator and
denominator formulas and Euclidean parent descent to the root $1$, builds the explicit binary word
bijection `PaperLib.Rat.sternDiatomicEquiv : List Bool ≃ {q : ℚ // 0 < q}` and its $2 \times 2$
matrix bridge to `PaperLib.sternWordMatrix` and `PaperLib.Nat.fusc`, and constructs the rooted
binary tree graph isomorphism
`PaperLib.SimpleGraph.sternBrocotGraphIso :`
`PaperLib.SimpleGraph.binaryWordGraph ≃g PaperLib.SimpleGraph.sternBrocotGraph`.

## Main declarations

* `PaperLib.Rat.sternBrocotLeft`, `PaperLib.Rat.sternBrocotRight`, `PaperLib.Rat.sternBrocotStep`,
  `PaperLib.Rat.sternBrocotParent`: left child $L(q) = q / (q + 1)$, right child $R(q) = q + 1$,
  single-bit child step, and Euclidean parent map $P(q)$ on `{q : ℚ // 0 < q}`, with exact reduced
  fraction formulas, image trichotomy, injectivity, branch surjectivity, strict weight descent
  `PaperLib.Rat.sternBrocotParent_num_add_den_lt`, and root accessibility
  `PaperLib.Rat.exists_sternBrocotParent_iterate_eq_one`.
* `PaperLib.Rat.sternBrocotEval`, `PaperLib.Rat.sternBrocotCode`,
  `PaperLib.Rat.sternDiatomicEquiv`: binary word evaluation, well-founded Euclidean coding, and the
  bundled equivalence `List Bool ≃ {q : ℚ // 0 < q}`.
* `PaperLib.Rat.vecMul_one_one_sternWordMatrix_nat`,
  `PaperLib.Rat.coprime_vecMul_one_one_sternWordMatrix_nat`,
  `PaperLib.Rat.num_sternDiatomicEquiv_eq_vecMul`,
  `PaperLib.Rat.den_sternDiatomicEquiv_eq_vecMul`,
  `PaperLib.Rat.coe_sternDiatomicEquiv_sternBinaryWord`: exact row-vector matrix representation of
  numerators and denominators via `PaperLib.sternWordMatrix ℕ` and specialization to consecutive
  `PaperLib.Nat.fusc` ratios.
* `PaperLib.SimpleGraph.binaryWordGraph`, `PaperLib.SimpleGraph.sternBrocotGraph`,
  `PaperLib.SimpleGraph.sternBrocotGraphIso`, `PaperLib.SimpleGraph.isTree_binaryWordGraph`,
  `PaperLib.SimpleGraph.instLocallyFiniteBinaryWordGraph`,
  `PaperLib.SimpleGraph.isTree_sternBrocotGraph`,
  `PaperLib.SimpleGraph.instLocallyFiniteSternBrocotGraph`: locally finite rooted binary tree
  graphs on `List Bool` and `{q : ℚ // 0 < q}` and their explicit graph isomorphism.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison–Wesley,
  1994, ISBN `978-0-201-55802-9`.
* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, `doi:10.1080/00029890.2000.12005205`.
-/

public section

namespace PaperLib

namespace Rat

/-! ### 1. Child and Parent Operations on Positive Rationals -/

section ChildrenAndParent

private lemma rat_num_den_of_coprime {q : ℚ} {a b : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.num = a ∧ q.den = b := by
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have habZ : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hab
  have hqZ : q = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by simpa using hq
  have hnum : q.num = (a : ℤ) := by rw [hqZ, Rat.num_div_eq_of_coprime hbZ habZ]
  have hden : (q.den : ℤ) = (b : ℤ) := by rw [hqZ, Rat.den_div_eq_of_coprime hbZ habZ]
  exact ⟨hnum, Nat.cast_injective hden⟩

private lemma posRat_num_pos (q : {q : ℚ // 0 < q}) : 0 < q.1.num :=
  Rat.num_pos.mpr q.2

private lemma posRat_natAbs_num_pos (q : {q : ℚ // 0 < q}) : 0 < q.1.num.natAbs :=
  Int.natAbs_pos.mpr (posRat_num_pos q).ne'

private lemma posRat_int_natAbs_num (q : {q : ℚ // 0 < q}) :
    (q.1.num.natAbs : ℤ) = q.1.num :=
  Int.natAbs_of_nonneg (posRat_num_pos q).le

private lemma posRat_eq_natAbs_div_den (q : {q : ℚ // 0 < q}) :
    q.1 = (q.1.num.natAbs : ℚ) / (q.1.den : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den q.1, ← posRat_int_natAbs_num q]
  simp

/-- Left child map $L(q) = q / (q + 1)$ on positive rational numbers `{q : ℚ // 0 < q}`, sending
a reduced positive fraction $a / b$ to $a / (a + b) < 1$. -/
@[expose]
def sternBrocotLeft (q : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  ⟨q.1 / (q.1 + 1), div_pos q.2 (add_pos q.2 one_pos)⟩

/-- Definitional unfolding of `sternBrocotLeft`. -/
theorem sternBrocotLeft_def (q : {q : ℚ // 0 < q}) :
    sternBrocotLeft q = ⟨q.1 / (q.1 + 1), div_pos q.2 (add_pos q.2 one_pos)⟩ := rfl

theorem coe_sternBrocotLeft (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeft q).1 = q.1 / (q.1 + 1) := rfl

/-- Right child map $R(q) = q + 1$ on positive rational numbers `{q : ℚ // 0 < q}`, sending a
reduced positive fraction $a / b$ to $(a + b) / b > 1$. -/
@[expose]
def sternBrocotRight (q : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  ⟨q.1 + 1, add_pos q.2 one_pos⟩

/-- Definitional unfolding of `sternBrocotRight`. -/
theorem sternBrocotRight_def (q : {q : ℚ // 0 < q}) :
    sternBrocotRight q = ⟨q.1 + 1, add_pos q.2 one_pos⟩ := rfl

theorem coe_sternBrocotRight (q : {q : ℚ // 0 < q}) :
    (sternBrocotRight q).1 = q.1 + 1 := rfl

/-- Single-bit Stern–Brocot child step on `{q : ℚ // 0 < q}`: `false ↦ sternBrocotLeft`,
`true ↦ sternBrocotRight`. -/
@[expose]
def sternBrocotStep : Bool → {q : ℚ // 0 < q} → {q : ℚ // 0 < q}
  | false, q => sternBrocotLeft q
  | true, q => sternBrocotRight q

/-- Definitional characterization of `sternBrocotStep`. -/
theorem sternBrocotStep_def (b : Bool) (q : {q : ℚ // 0 < q}) :
    sternBrocotStep b q = if b then sternBrocotRight q else sternBrocotLeft q := by
  cases b <;> rfl

@[simp, grind =]
theorem sternBrocotStep_false (q : {q : ℚ // 0 < q}) :
    sternBrocotStep false q = sternBrocotLeft q := rfl

@[simp, grind =]
theorem sternBrocotStep_true (q : {q : ℚ // 0 < q}) :
    sternBrocotStep true q = sternBrocotRight q := rfl

private lemma num_den_sternBrocotLeft (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeft q).1.num = q.1.num.natAbs ∧
      (sternBrocotLeft q).1.den = q.1.num.natAbs + q.1.den := by
  apply rat_num_den_of_coprime (Nat.add_pos_right _ q.1.den_pos)
    (Nat.coprime_self_add_right.mpr q.1.reduced)
  have hden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_ne_zero
  have hsum : (q.1.num.natAbs : ℚ) + (q.1.den : ℚ) ≠ 0 := by positivity
  conv_lhs => rw [coe_sternBrocotLeft, posRat_eq_natAbs_div_den q]
  rw [Nat.cast_add]
  field_simp

/-- Reduced numerator of `sternBrocotLeft q`: $(L(q)).\mathrm{num} = q.\mathrm{num}$. -/
@[simp, grind =]
theorem num_sternBrocotLeft (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeft q).1.num = q.1.num := by
  rw [(num_den_sternBrocotLeft q).1, posRat_int_natAbs_num]

/-- Absolute reduced numerator of `sternBrocotLeft q`. -/
theorem natAbs_num_sternBrocotLeft (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeft q).1.num.natAbs = q.1.num.natAbs := by
  rw [num_sternBrocotLeft]

/-- Reduced denominator of `sternBrocotLeft q`:
$(L(q)).\mathrm{den} = |q.\mathrm{num}| + q.\mathrm{den}$. -/
@[simp, grind =]
theorem den_sternBrocotLeft (q : {q : ℚ // 0 < q}) :
    (sternBrocotLeft q).1.den = q.1.num.natAbs + q.1.den :=
  (num_den_sternBrocotLeft q).2

private lemma num_den_sternBrocotRight (q : {q : ℚ // 0 < q}) :
    (sternBrocotRight q).1.num = (q.1.num.natAbs + q.1.den : ℕ) ∧
      (sternBrocotRight q).1.den = q.1.den := by
  apply rat_num_den_of_coprime q.1.den_pos (Nat.coprime_add_self_left.mpr q.1.reduced)
  have hden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_ne_zero
  conv_lhs => rw [coe_sternBrocotRight, posRat_eq_natAbs_div_den q]
  rw [Nat.cast_add]
  field_simp

/-- Reduced numerator of `sternBrocotRight q`:
$(R(q)).\mathrm{num} = q.\mathrm{num} + q.\mathrm{den}$. -/
@[simp, grind =]
theorem num_sternBrocotRight (q : {q : ℚ // 0 < q}) :
    (sternBrocotRight q).1.num = q.1.num + q.1.den := by
  rw [(num_den_sternBrocotRight q).1, Nat.cast_add, posRat_int_natAbs_num]

/-- Absolute reduced numerator of `sternBrocotRight q`. -/
theorem natAbs_num_sternBrocotRight (q : {q : ℚ // 0 < q}) :
    (sternBrocotRight q).1.num.natAbs = q.1.num.natAbs + q.1.den := by
  rw [(num_den_sternBrocotRight q).1, Int.natAbs_natCast]

/-- Reduced denominator of `sternBrocotRight q`: $(R(q)).\mathrm{den} = q.\mathrm{den}$. -/
@[simp, grind =]
theorem den_sternBrocotRight (q : {q : ℚ // 0 < q}) :
    (sternBrocotRight q).1.den = q.1.den :=
  (num_den_sternBrocotRight q).2

/-- Every left child lies strictly below $1$: $L(q) < 1$. -/
theorem sternBrocotLeft_lt_one (q : {q : ℚ // 0 < q}) : (sternBrocotLeft q).1 < 1 := by
  rw [coe_sternBrocotLeft, div_lt_one (add_pos q.2 one_pos)]
  linarith

/-- Every right child lies strictly above $1$: $1 < R(q)$. -/
theorem one_lt_sternBrocotRight (q : {q : ℚ // 0 < q}) : 1 < (sternBrocotRight q).1 := by
  rw [coe_sternBrocotRight]
  linarith [q.2]

@[simp]
theorem sternBrocotLeft_ne_one (q : {q : ℚ // 0 < q}) :
    sternBrocotLeft q ≠ ⟨1, one_pos⟩ := by
  intro h
  have hlt := sternBrocotLeft_lt_one q
  rw [h] at hlt
  exact lt_irrefl 1 hlt

@[simp]
theorem sternBrocotRight_ne_one (q : {q : ℚ // 0 < q}) :
    sternBrocotRight q ≠ ⟨1, one_pos⟩ := by
  intro h
  have hgt := one_lt_sternBrocotRight q
  rw [h] at hgt
  exact lt_irrefl 1 hgt

/-- Left and right child branches are disjoint: $L(q_1) \ne R(q_2)$ for all $q_1, q_2$. -/
@[simp]
theorem sternBrocotLeft_ne_sternBrocotRight (q₁ q₂ : {q : ℚ // 0 < q}) :
    sternBrocotLeft q₁ ≠ sternBrocotRight q₂ := by
  intro h
  have hlt := (sternBrocotLeft_lt_one q₁).trans (one_lt_sternBrocotRight q₂)
  rw [h] at hlt
  exact lt_irrefl _ hlt

@[simp]
theorem sternBrocotStep_ne_one (b : Bool) (q : {q : ℚ // 0 < q}) :
    sternBrocotStep b q ≠ ⟨1, one_pos⟩ := by
  cases b <;> simp

/-- `sternBrocotLeft` has no fixed points. -/
theorem sternBrocotLeft_ne_self (q : {q : ℚ // 0 < q}) : sternBrocotLeft q ≠ q := by
  intro h
  have hden := congrArg (fun x : {q : ℚ // 0 < q} ↦ x.1.den) h
  rw [den_sternBrocotLeft] at hden
  have hpos := posRat_natAbs_num_pos q
  omega

/-- `sternBrocotRight` has no fixed points. -/
theorem sternBrocotRight_ne_self (q : {q : ℚ // 0 < q}) : sternBrocotRight q ≠ q := by
  intro h
  have hval := congrArg Subtype.val h
  rw [coe_sternBrocotRight] at hval
  linarith

/-- Euclidean parent map $P : \mathbb{Q}_{>0} \to \mathbb{Q}_{>0}$ on `{q : ℚ // 0 < q}`, sending
$q > 1$ to $q - 1$, $q < 1$ to $q / (1 - q)$, and fixing the root $1$. -/
@[expose]
def sternBrocotParent (q : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  if h₁ : 1 < q.1 then
    ⟨q.1 - 1, sub_pos.mpr h₁⟩
  else if h₂ : q.1 < 1 then
    ⟨q.1 / (1 - q.1), div_pos q.2 (sub_pos.mpr h₂)⟩
  else
    ⟨1, one_pos⟩

/-- Definitional unfolding of `sternBrocotParent`. -/
theorem sternBrocotParent_def (q : {q : ℚ // 0 < q}) :
    sternBrocotParent q =
      if h₁ : 1 < q.1 then
        ⟨q.1 - 1, sub_pos.mpr h₁⟩
      else if h₂ : q.1 < 1 then
        ⟨q.1 / (1 - q.1), div_pos q.2 (sub_pos.mpr h₂)⟩
      else
        ⟨1, one_pos⟩ := rfl

/-- Value of `sternBrocotParent q` when $1 < q$: $P(q) = q - 1$. -/
theorem coe_sternBrocotParent_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    (sternBrocotParent q).1 = q.1 - 1 := by
  simp [sternBrocotParent_def, hq]

/-- Value of `sternBrocotParent q` when $q < 1$: $P(q) = q / (1 - q)$. -/
theorem coe_sternBrocotParent_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    (sternBrocotParent q).1 = q.1 / (1 - q.1) := by
  have hnot : ¬ 1 < q.1 := not_lt_of_gt hq
  simp [sternBrocotParent_def, hnot, hq]

/-- The root $1$ is fixed by `sternBrocotParent`. -/
@[simp, grind =]
theorem sternBrocotParent_one : sternBrocotParent ⟨1, one_pos⟩ = ⟨1, one_pos⟩ := by
  simp [sternBrocotParent_def]

/-- `sternBrocotParent` is a left inverse to `sternBrocotLeft`. -/
@[simp, grind =]
theorem sternBrocotParent_left (q : {q : ℚ // 0 < q}) :
    sternBrocotParent (sternBrocotLeft q) = q := by
  ext
  rw [coe_sternBrocotParent_of_lt_one (sternBrocotLeft_lt_one q), coe_sternBrocotLeft]
  have hpos : q.1 + 1 ≠ 0 := (add_pos q.2 one_pos).ne'
  field_simp
  ring

/-- `sternBrocotParent` is a left inverse to `sternBrocotRight`. -/
@[simp, grind =]
theorem sternBrocotParent_right (q : {q : ℚ // 0 < q}) :
    sternBrocotParent (sternBrocotRight q) = q := by
  ext
  rw [coe_sternBrocotParent_of_one_lt (one_lt_sternBrocotRight q), coe_sternBrocotRight]
  ring

/-- `sternBrocotParent` is a left inverse to `sternBrocotStep b` for each $b \in \mathrm{Bool}$. -/
@[simp, grind =]
theorem sternBrocotParent_step (b : Bool) (q : {q : ℚ // 0 < q}) :
    sternBrocotParent (sternBrocotStep b q) = q := by
  cases b <;> simp

/-- `sternBrocotLeft` is injective on `{q : ℚ // 0 < q}`. -/
theorem sternBrocotLeft_injective : Function.Injective sternBrocotLeft :=
  Function.LeftInverse.injective sternBrocotParent_left

/-- `sternBrocotRight` is injective on `{q : ℚ // 0 < q}`. -/
theorem sternBrocotRight_injective : Function.Injective sternBrocotRight :=
  Function.LeftInverse.injective sternBrocotParent_right

@[simp, grind =]
theorem sternBrocotLeft_inj {q₁ q₂ : {q : ℚ // 0 < q}} :
    sternBrocotLeft q₁ = sternBrocotLeft q₂ ↔ q₁ = q₂ :=
  sternBrocotLeft_injective.eq_iff

@[simp, grind =]
theorem sternBrocotRight_inj {q₁ q₂ : {q : ℚ // 0 < q}} :
    sternBrocotRight q₁ = sternBrocotRight q₂ ↔ q₁ = q₂ :=
  sternBrocotRight_injective.eq_iff

/-- Every positive rational $q < 1$ is the left child of its parent: $L(P(q)) = q$. -/
theorem sternBrocotLeft_parent_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    sternBrocotLeft (sternBrocotParent q) = q := by
  ext
  rw [coe_sternBrocotLeft, coe_sternBrocotParent_of_lt_one hq]
  have hsub : 1 - q.1 ≠ 0 := (sub_pos.mpr hq).ne'
  field_simp
  ring

/-- Every positive rational $q > 1$ is the right child of its parent: $R(P(q)) = q$. -/
theorem sternBrocotRight_parent_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    sternBrocotRight (sternBrocotParent q) = q := by
  ext
  rw [coe_sternBrocotRight, coe_sternBrocotParent_of_one_lt hq]
  ring

/-- Surjectivity of `sternBrocotLeft` onto `{q : {q : ℚ // 0 < q} | q.1 < 1}`. -/
theorem exists_sternBrocotLeft_eq_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    ∃ p : {q : ℚ // 0 < q}, sternBrocotLeft p = q :=
  ⟨sternBrocotParent q, sternBrocotLeft_parent_of_lt_one hq⟩

/-- Surjectivity of `sternBrocotRight` onto `{q : {q : ℚ // 0 < q} | 1 < q.1}`. -/
theorem exists_sternBrocotRight_eq_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    ∃ p : {q : ℚ // 0 < q}, sternBrocotRight p = q :=
  ⟨sternBrocotParent q, sternBrocotRight_parent_of_one_lt hq⟩

private lemma natAbs_num_lt_den_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    q.1.num.natAbs < q.1.den := by
  rw [posRat_eq_natAbs_div_den q, div_lt_one (Nat.cast_pos.mpr q.1.den_pos)] at hq
  exact_mod_cast hq

private lemma den_lt_natAbs_num_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    q.1.den < q.1.num.natAbs := by
  rw [posRat_eq_natAbs_div_den q, one_lt_div (Nat.cast_pos.mpr q.1.den_pos)] at hq
  exact_mod_cast hq

private lemma num_den_sternBrocotParent_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    (sternBrocotParent q).1.num = q.1.num.natAbs ∧
      (sternBrocotParent q).1.den = q.1.den - q.1.num.natAbs := by
  have hlt : q.1.num.natAbs < q.1.den := natAbs_num_lt_den_of_lt_one hq
  have hcop : Nat.Coprime q.1.num.natAbs (q.1.den - q.1.num.natAbs) := by
    rw [← Nat.coprime_self_add_right, Nat.add_sub_of_le hlt.le]
    exact q.1.reduced
  apply rat_num_den_of_coprime (Nat.sub_pos_of_lt hlt) hcop
  have hden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_ne_zero
  have hsub : (q.1.den : ℚ) - (q.1.num.natAbs : ℚ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_lt.mpr hlt).ne'
  conv_lhs => rw [coe_sternBrocotParent_of_lt_one hq, posRat_eq_natAbs_div_den q]
  rw [Nat.cast_sub hlt.le]
  field_simp

/-- Reduced numerator of `sternBrocotParent q` for $q < 1$:
$(P(q)).\mathrm{num} = q.\mathrm{num}$. -/
theorem num_sternBrocotParent_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    (sternBrocotParent q).1.num = q.1.num := by
  rw [(num_den_sternBrocotParent_of_lt_one hq).1, posRat_int_natAbs_num]

/-- Reduced denominator of `sternBrocotParent q` for $q < 1$:
$(P(q)).\mathrm{den} = q.\mathrm{den} - |q.\mathrm{num}|$. -/
theorem den_sternBrocotParent_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    (sternBrocotParent q).1.den = q.1.den - q.1.num.natAbs :=
  (num_den_sternBrocotParent_of_lt_one hq).2

private lemma num_den_sternBrocotParent_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    (sternBrocotParent q).1.num = (q.1.num.natAbs - q.1.den : ℕ) ∧
      (sternBrocotParent q).1.den = q.1.den := by
  have hlt : q.1.den < q.1.num.natAbs := den_lt_natAbs_num_of_one_lt hq
  have hcop : Nat.Coprime (q.1.num.natAbs - q.1.den) q.1.den := by
    rw [← Nat.coprime_add_self_left, Nat.sub_add_cancel hlt.le]
    exact q.1.reduced
  apply rat_num_den_of_coprime q.1.den_pos hcop
  have hden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_ne_zero
  conv_lhs => rw [coe_sternBrocotParent_of_one_lt hq, posRat_eq_natAbs_div_den q]
  rw [Nat.cast_sub hlt.le]
  field_simp

/-- Reduced numerator of `sternBrocotParent q` for $1 < q$:
$(P(q)).\mathrm{num} = q.\mathrm{num} - q.\mathrm{den}$. -/
theorem num_sternBrocotParent_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    (sternBrocotParent q).1.num = q.1.num - q.1.den := by
  have hlt : q.1.den < q.1.num.natAbs := den_lt_natAbs_num_of_one_lt hq
  rw [(num_den_sternBrocotParent_of_one_lt hq).1, Nat.cast_sub hlt.le, posRat_int_natAbs_num]

/-- Reduced denominator of `sternBrocotParent q` for $1 < q$:
$(P(q)).\mathrm{den} = q.\mathrm{den}$. -/
theorem den_sternBrocotParent_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    (sternBrocotParent q).1.den = q.1.den :=
  (num_den_sternBrocotParent_of_one_lt hq).2

/-- Strict Euclidean descent under `sternBrocotParent`: for every non-root positive rational
$q \ne 1$, $|(P(q)).\mathrm{num}| + (P(q)).\mathrm{den} < |q.\mathrm{num}| + q.\mathrm{den}$. -/
theorem sternBrocotParent_num_add_den_lt {q : {q : ℚ // 0 < q}} (hq : q ≠ ⟨1, one_pos⟩) :
    (sternBrocotParent q).1.num.natAbs + (sternBrocotParent q).1.den <
      q.1.num.natAbs + q.1.den := by
  have hne : q.1 ≠ 1 := fun h ↦ hq (Subtype.ext h)
  rcases lt_trichotomy q.1 1 with hlt | heq | hgt
  · have hnd := num_den_sternBrocotParent_of_lt_one hlt
    have hlt' : q.1.num.natAbs < q.1.den := natAbs_num_lt_den_of_lt_one hlt
    have hpos : 0 < q.1.num.natAbs := posRat_natAbs_num_pos q
    rw [hnd.1, Int.natAbs_natCast, hnd.2]
    omega
  · exact absurd heq hne
  · have hnd := num_den_sternBrocotParent_of_one_lt hgt
    have hgt' : q.1.den < q.1.num.natAbs := den_lt_natAbs_num_of_one_lt hgt
    have hpos : 0 < q.1.den := q.1.den_pos
    rw [hnd.1, Int.natAbs_natCast, hnd.2]
    omega

end ChildrenAndParent

/-! ### 2. Binary Word Evaluation, Euclidean Coding, and Matrix Representation -/

section WordBijectionAndMatrixBridge

/-- Binary word evaluation `List Bool → {q : ℚ // 0 < q}` starting at the root $1$ and applying
`sternBrocotStep b` from left to right along the word `w`. -/
@[expose]
def sternBrocotEval (w : List Bool) : {q : ℚ // 0 < q} :=
  w.foldl (fun q b ↦ sternBrocotStep b q) ⟨1, one_pos⟩

/-- Definitional unfolding of `sternBrocotEval`. -/
theorem sternBrocotEval_def (w : List Bool) :
    sternBrocotEval w = w.foldl (fun q b ↦ sternBrocotStep b q) ⟨1, one_pos⟩ := rfl

@[simp, grind =]
theorem sternBrocotEval_nil : sternBrocotEval [] = ⟨1, one_pos⟩ := rfl

/-- Evaluating a concatenated binary word continues folding from `sternBrocotEval w₁`. -/
theorem sternBrocotEval_append (w₁ w₂ : List Bool) :
    sternBrocotEval (w₁ ++ w₂) = w₂.foldl (fun q b ↦ sternBrocotStep b q) (sternBrocotEval w₁) := by
  simp [sternBrocotEval_def]

@[simp, grind =]
theorem sternBrocotEval_append_singleton (w : List Bool) (b : Bool) :
    sternBrocotEval (w ++ [b]) = sternBrocotStep b (sternBrocotEval w) := by
  simp [sternBrocotEval_def]

theorem sternBrocotEval_append_false (w : List Bool) :
    sternBrocotEval (w ++ [false]) = sternBrocotLeft (sternBrocotEval w) := by
  simp

theorem sternBrocotEval_append_true (w : List Bool) :
    sternBrocotEval (w ++ [true]) = sternBrocotRight (sternBrocotEval w) := by
  simp

/-- Well-founded Euclidean coding `{q : ℚ // 0 < q} → List Bool` recording the sequence of left
(`false`) and right (`true`) branch steps from the root $1$ to $q$. -/
@[expose]
def sternBrocotCode (q : {q : ℚ // 0 < q}) : List Bool :=
  if q = ⟨1, one_pos⟩ then
    []
  else if q.1 < 1 then
    sternBrocotCode (sternBrocotParent q) ++ [false]
  else
    sternBrocotCode (sternBrocotParent q) ++ [true]
termination_by q.1.num.natAbs + q.1.den
decreasing_by
  all_goals exact sternBrocotParent_num_add_den_lt ‹_›

@[simp, grind =]
theorem sternBrocotCode_one : sternBrocotCode ⟨1, one_pos⟩ = [] := by
  rw [sternBrocotCode]
  simp

/-- Unfolding `sternBrocotCode q` for $q < 1$. -/
theorem sternBrocotCode_of_lt_one {q : {q : ℚ // 0 < q}} (hq : q.1 < 1) :
    sternBrocotCode q = sternBrocotCode (sternBrocotParent q) ++ [false] := by
  have hne : q ≠ ⟨1, one_pos⟩ := fun h ↦ by rw [h] at hq; exact lt_irrefl 1 hq
  rw [sternBrocotCode]
  simp [hne, hq]

/-- Unfolding `sternBrocotCode q` for $1 < q$. -/
theorem sternBrocotCode_of_one_lt {q : {q : ℚ // 0 < q}} (hq : 1 < q.1) :
    sternBrocotCode q = sternBrocotCode (sternBrocotParent q) ++ [true] := by
  have hne : q ≠ ⟨1, one_pos⟩ := fun h ↦ by rw [h] at hq; exact lt_irrefl 1 hq
  have hnot : ¬ q.1 < 1 := not_lt_of_gt hq
  rw [sternBrocotCode]
  simp [hne, hnot]

@[simp, grind =]
theorem sternBrocotCode_left (q : {q : ℚ // 0 < q}) :
    sternBrocotCode (sternBrocotLeft q) = sternBrocotCode q ++ [false] := by
  rw [sternBrocotCode_of_lt_one (sternBrocotLeft_lt_one q), sternBrocotParent_left]

@[simp, grind =]
theorem sternBrocotCode_right (q : {q : ℚ // 0 < q}) :
    sternBrocotCode (sternBrocotRight q) = sternBrocotCode q ++ [true] := by
  rw [sternBrocotCode_of_one_lt (one_lt_sternBrocotRight q), sternBrocotParent_right]

theorem sternBrocotCode_step (b : Bool) (q : {q : ℚ // 0 < q}) :
    sternBrocotCode (sternBrocotStep b q) = sternBrocotCode q ++ [b] := by
  cases b <;> simp

/-- `sternBrocotCode` is a left inverse to `sternBrocotEval`. -/
@[simp, grind =]
theorem sternBrocotCode_eval (w : List Bool) :
    sternBrocotCode (sternBrocotEval w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [sternBrocotEval_append_singleton, sternBrocotCode_step, ih]

/-- `sternBrocotEval` is a left inverse to `sternBrocotCode`. -/
@[simp, grind =]
theorem sternBrocotEval_code (q : {q : ℚ // 0 < q}) :
    sternBrocotEval (sternBrocotCode q) = q := by
  induction q using sternBrocotCode.induct with
  | case1 => simp
  | case2 q _ hlt ih =>
    rw [sternBrocotCode_of_lt_one hlt, sternBrocotEval_append_false, ih,
      sternBrocotLeft_parent_of_lt_one hlt]
  | case3 q hne hnot ih =>
    have hgt : 1 < q.1 := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hne (Subtype.ext h.symm)
    rw [sternBrocotCode_of_one_lt hgt, sternBrocotEval_append_true, ih,
      sternBrocotRight_parent_of_one_lt hgt]

/-- Explicit bijection `List Bool ≃ {q : ℚ // 0 < q}` between finite binary words and positive
rational numbers via `sternBrocotEval` and `sternBrocotCode`. -/
@[expose]
def sternDiatomicEquiv : List Bool ≃ {q : ℚ // 0 < q} where
  toFun := sternBrocotEval
  invFun := sternBrocotCode
  left_inv := sternBrocotCode_eval
  right_inv := sternBrocotEval_code

/-- Definitional characterization of the forward map of `sternDiatomicEquiv`. -/
theorem sternDiatomicEquiv_def :
    (sternDiatomicEquiv : List Bool → {q : ℚ // 0 < q}) = sternBrocotEval := rfl

@[simp, grind =]
theorem sternDiatomicEquiv_apply (w : List Bool) :
    sternDiatomicEquiv w = sternBrocotEval w := rfl

@[simp, grind =]
theorem sternDiatomicEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    sternDiatomicEquiv.symm q = sternBrocotCode q := rfl

/-- The empty word maps to the root $1$ under `sternDiatomicEquiv`. -/
theorem sternDiatomicEquiv_nil : sternDiatomicEquiv [] = ⟨1, one_pos⟩ := rfl

/-- Applying `sternBrocotParent` strips the trailing bit of `sternDiatomicEquiv (w ++ [b])`. -/
theorem sternBrocotParent_equiv_append_singleton (w : List Bool) (b : Bool) :
    sternBrocotParent (sternDiatomicEquiv (w ++ [b])) = sternDiatomicEquiv w := by
  simp

private lemma sternBrocotParent_iterate_eval_append (w₁ w₂ : List Bool) :
    sternBrocotParent^[w₂.length] (sternBrocotEval (w₁ ++ w₂)) = sternBrocotEval w₁ := by
  induction w₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton w₂ b ih =>
    rw [List.length_append, List.length_singleton, Function.iterate_add_apply,
      Function.iterate_one, ← List.append_assoc, sternBrocotEval_append_singleton,
      sternBrocotParent_step, ih]

/-- Iterating `sternBrocotParent` `(sternBrocotCode q).length` times reaches the root $1$. -/
theorem sternBrocotParent_iterate_length_code (q : {q : ℚ // 0 < q}) :
    sternBrocotParent^[(sternBrocotCode q).length] q = ⟨1, one_pos⟩ := by
  have h := sternBrocotParent_iterate_eval_append [] (sternBrocotCode q)
  simpa using h

/-- Every positive rational number reaches the root $1$ under finitely many iterations of
`sternBrocotParent`. -/
theorem exists_sternBrocotParent_iterate_eq_one (q : {q : ℚ // 0 < q}) :
    ∃ n : ℕ, sternBrocotParent^[n] q = ⟨1, one_pos⟩ :=
  ⟨(sternBrocotCode q).length, sternBrocotParent_iterate_length_code q⟩

/-- Exact matrix-action formula for `(sternDiatomicEquiv w).1`: multiplying `![1, 1]` on the right
by `sternWordMatrix ℕ w` yields the reduced pair `![|num|, den]` of `sternDiatomicEquiv w`. -/
theorem vecMul_one_one_sternWordMatrix_nat (w : List Bool) :
    Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) =
      ![(sternDiatomicEquiv w).1.num.natAbs, (sternDiatomicEquiv w).1.den] := by
  induction w using List.reverseRecOn with
  | nil =>
    ext i
    fin_cases i <;> simp
  | append_singleton w b ih =>
    rw [vecMul_sternWordMatrix_append, ih, sternWordMatrix_singleton]
    cases b
    · rw [sternLetterMatrix_false, vecMul_sternMatrixL]
      ext i
      fin_cases i <;> simp
    · rw [sternLetterMatrix_true, vecMul_sternMatrixR]
      ext i
      fin_cases i
      · dsimp
        rw [sternBrocotEval_append_singleton, sternBrocotStep_true, natAbs_num_sternBrocotRight]
      · simp

/-- Coprimality of the two entries of `Matrix.vecMul ![1, 1] (sternWordMatrix ℕ w)` for every
binary word `w : List Bool`. -/
theorem coprime_vecMul_one_one_sternWordMatrix_nat (w : List Bool) :
    Nat.Coprime (Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 0)
      (Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 1) := by
  rw [vecMul_one_one_sternWordMatrix_nat]
  exact (sternDiatomicEquiv w).1.reduced

/-- The reduced numerator of `(sternDiatomicEquiv w).1` equals entry `0` of
`Matrix.vecMul ![1, 1] (sternWordMatrix ℕ w)`. -/
theorem num_sternDiatomicEquiv_eq_vecMul (w : List Bool) :
    (sternDiatomicEquiv w).1.num =
      ((Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 0 : ℕ) : ℤ) := by
  rw [vecMul_one_one_sternWordMatrix_nat, Matrix.cons_val_zero, posRat_int_natAbs_num]

/-- The reduced denominator of `(sternDiatomicEquiv w).1` equals entry `1` of
`Matrix.vecMul ![1, 1] (sternWordMatrix ℕ w)`. -/
theorem den_sternDiatomicEquiv_eq_vecMul (w : List Bool) :
    (sternDiatomicEquiv w).1.den = Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 1 := by
  simp [vecMul_one_one_sternWordMatrix_nat]

/-- Quotient representation of `(sternDiatomicEquiv w).1` as the ratio of the two entries of
`Matrix.vecMul ![1, 1] (sternWordMatrix ℕ w)`. -/
theorem coe_sternDiatomicEquiv_eq_vecMul_div (w : List Bool) :
    (sternDiatomicEquiv w).1 =
      ((Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 0 : ℕ) : ℚ) /
        ((Matrix.vecMul ![(1 : ℕ), 1] (sternWordMatrix ℕ w) 1 : ℕ) : ℚ) := by
  rw [vecMul_one_one_sternWordMatrix_nat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, ← posRat_eq_natAbs_div_den]

/-- Bridge to Dijkstra's `Nat.fusc` on the $n$-th binary level ($k < 2^n$): the reduced numerator
of `sternDiatomicEquiv (sternBinaryWord n k)` is `Nat.fusc (2 ^ n + k)`. -/
theorem num_sternDiatomicEquiv_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    (sternDiatomicEquiv (sternBinaryWord n k)).1.num = Nat.fusc (2 ^ n + k) := by
  rw [num_sternDiatomicEquiv_eq_vecMul, ← sternBinaryMatrix_def,
    vecMul_one_one_sternBinaryMatrix_nat n k hk, Matrix.cons_val_zero]

/-- Bridge to Dijkstra's `Nat.fusc` on the $n$-th binary level ($k < 2^n$): the reduced denominator
of `sternDiatomicEquiv (sternBinaryWord n k)` is `Nat.fusc (2 ^ n + k + 1)`. -/
theorem den_sternDiatomicEquiv_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    (sternDiatomicEquiv (sternBinaryWord n k)).1.den = Nat.fusc (2 ^ n + k + 1) := by
  rw [den_sternDiatomicEquiv_eq_vecMul, ← sternBinaryMatrix_def,
    vecMul_one_one_sternBinaryMatrix_nat n k hk]
  simp

/-- Bridge to Dijkstra's `Nat.fusc` on the $n$-th binary level ($k < 2^n$):
`(sternDiatomicEquiv (sternBinaryWord n k)).1 = Nat.fusc (2 ^ n + k) / Nat.fusc (2 ^ n + k + 1)`. -/
theorem coe_sternDiatomicEquiv_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    (sternDiatomicEquiv (sternBinaryWord n k)).1 =
      (Nat.fusc (2 ^ n + k) : ℚ) / (Nat.fusc (2 ^ n + k + 1) : ℚ) := by
  rw [coe_sternDiatomicEquiv_eq_vecMul_div, ← sternBinaryMatrix_def,
    vecMul_one_one_sternBinaryMatrix_nat n k hk]
  simp

end WordBijectionAndMatrixBridge

end Rat

/-! ### 3. Rooted Binary Tree `SimpleGraph` Isomorphism -/

namespace SimpleGraph

open _root_.PaperLib.Rat _root_.SimpleGraph

section BinaryTreeGraphs

private lemma exists_bool_eq_append_singleton_iff {u v : List Bool} :
    (∃ b : Bool, v = u ++ [b]) ↔ v ≠ [] ∧ v.dropLast = u := by
  refine ⟨fun ⟨b, hv⟩ ↦ hv ▸ ⟨by simp, by simp⟩, ?_⟩
  rintro ⟨hv, rfl⟩
  exact ⟨v.getLast hv, (List.dropLast_append_getLast hv).symm⟩

/-- The rooted binary Ulam–Harris word graph on `List Bool`, where two binary words are adjacent
if and only if one is obtained from the other by appending a single bit. -/
@[expose]
def binaryWordGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b : Bool, v = u ++ [b]) ∨ (∃ b : Bool, u = v ++ [b])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      { have hlen := congrArg List.length hb; simp at hlen }⟩

@[simp, grind =]
theorem binaryWordGraph_adj {u v : List Bool} :
    binaryWordGraph.Adj u v ↔
      (∃ b : Bool, v = u ++ [b]) ∨ (∃ b : Bool, u = v ++ [b]) := Iff.rfl

/-- Characterization of adjacency in `binaryWordGraph` via `List.dropLast`. -/
theorem binaryWordGraph_adj_iff_dropLast {u v : List Bool} :
    binaryWordGraph.Adj u v ↔
      (v ≠ [] ∧ v.dropLast = u) ∨ (u ≠ [] ∧ u.dropLast = v) := by
  rw [binaryWordGraph_adj, exists_bool_eq_append_singleton_iff, exists_bool_eq_append_singleton_iff]

/-- Computable decidability of adjacency in `binaryWordGraph`. -/
instance instDecidableRelBinaryWordGraphAdj : DecidableRel binaryWordGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ binaryWordGraph_adj_iff_dropLast.symm

/-- Every binary word `u` is adjacent to `u ++ [b]` in `binaryWordGraph`. -/
theorem binaryWordGraph_adj_snoc (u : List Bool) (b : Bool) :
    binaryWordGraph.Adj u (u ++ [b]) :=
  Or.inl ⟨b, rfl⟩

private lemma length_lt_of_bool_dropLast_eq {u v : List Bool} (hv : v ≠ [])
    (hpar : v.dropLast = u) : u.length < v.length := by
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  rw [← hpar, List.length_dropLast]
  omega

private lemma length_le_add_binaryWordGraph_walk_length {u v : List Bool}
    (p : binaryWordGraph.Walk u v) : v.length ≤ u.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    rw [Walk.length_cons]
    rcases hadj with ⟨bit, rfl⟩ | ⟨bit, rfl⟩ <;> simp at ih ⊢ <;> omega

private lemma binaryWordGraph_walk_length_ge_of_edges_nodup {z v : List Bool}
    (p : binaryWordGraph.Walk z v) (hnodup : p.edges.Nodup)
    (hnot : s(z, z.dropLast) ∉ p.edges) : z.length ≤ v.length := by
  induction p with
  | nil => exact le_rfl
  | @cons z y v hadj rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨_, hnodup_rest⟩
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    rcases binaryWordGraph_adj_iff_dropLast.mp hadj with ⟨hy, hpar⟩ | ⟨_, hpar⟩
    · exact (length_lt_of_bool_dropLast_eq hy hpar).le.trans
        (ih hnodup_rest (by rwa [hpar, Sym2.eq_swap]))
    · exact (hnot.1 (by rw [hpar])).elim

private lemma binaryWordGraph_walk_length_ge_of_notMem_parentEdge {z v : List Bool}
    (p : binaryWordGraph.Walk z v) (hnot : s(z, z.dropLast) ∉ p.edges) :
    z.length ≤ v.length :=
  binaryWordGraph_walk_length_ge_of_edges_nodup p.bypass p.bypass_isPath.edges_nodup
    fun h ↦ hnot (p.edges_bypass_subset_edges h)

/-- `binaryWordGraph` is acyclic. -/
theorem isAcyclic_binaryWordGraph : binaryWordGraph.IsAcyclic := by
  intro u p hp
  cases p with
  | nil => exact hp.not_nil Walk.Nil.nil
  | @cons u y _ hadj rest =>
    have hnot_rest := (List.nodup_cons.mp hp.edges_nodup).1
    rcases binaryWordGraph_adj_iff_dropLast.mp hadj with ⟨hy, hpar⟩ | ⟨hu, hpar⟩
    · exact (not_le_of_gt (length_lt_of_bool_dropLast_eq hy hpar))
        (binaryWordGraph_walk_length_ge_of_notMem_parentEdge rest (by rwa [hpar, Sym2.eq_swap]))
    · have hrev_not : s(u, u.dropLast) ∉ rest.reverse.edges := by
        rwa [Walk.edges_reverse, List.mem_reverse, hpar]
      exact (not_le_of_gt (length_lt_of_bool_dropLast_eq hu hpar))
        (binaryWordGraph_walk_length_ge_of_notMem_parentEdge rest.reverse hrev_not)

private def binaryWordRootWalk (u : List Bool) :
    {p : binaryWordGraph.Walk [] u // p.length = u.length} :=
  List.reverseRecOn u
    (motive := fun w ↦ {p : binaryWordGraph.Walk [] w // p.length = w.length})
    ⟨Walk.nil, rfl⟩
    fun w b ih ↦
      ⟨ih.1.append (Walk.cons (binaryWordGraph_adj_snoc w b) Walk.nil), by simp [ih.2]⟩

/-- `binaryWordGraph` is connected. -/
theorem connected_binaryWordGraph : binaryWordGraph.Connected where
  preconnected u v := ((binaryWordRootWalk u).1.reverse.append (binaryWordRootWalk v).1).reachable
  nonempty := ⟨[]⟩

/-- `binaryWordGraph` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_binaryWordGraph : binaryWordGraph.IsTree :=
  ⟨connected_binaryWordGraph, isAcyclic_binaryWordGraph⟩

/-- Explicit finite neighbor set of `u` in `binaryWordGraph`. -/
@[expose]
def binaryWordNeighborFinset (u : List Bool) : Finset (List Bool) :=
  if u = [] then {[false], [true]} else {u.dropLast, u ++ [false], u ++ [true]}

/-- Definitional unfolding of `binaryWordNeighborFinset`. -/
theorem binaryWordNeighborFinset_def (u : List Bool) :
    binaryWordNeighborFinset u =
      if u = [] then {[false], [true]} else {u.dropLast, u ++ [false], u ++ [true]} := rfl

theorem mem_binaryWordNeighborFinset {u v : List Bool} :
    v ∈ binaryWordNeighborFinset u ↔ binaryWordGraph.Adj u v := by
  rw [binaryWordNeighborFinset_def]
  split_ifs with hu
  · subst hu
    simp only [Finset.mem_insert, Finset.mem_singleton, binaryWordGraph_adj, List.nil_append]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inl ⟨true, rfl⟩
    · rcases h with ⟨b, rfl⟩ | ⟨b, hb⟩
      · cases b <;> simp
      · simp at hb
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact binaryWordGraph_adj_iff_dropLast.mpr (Or.inr ⟨hu, rfl⟩)
      · exact Or.inl ⟨false, rfl⟩
      · exact Or.inl ⟨true, rfl⟩
    · rcases h with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · cases b <;> simp
      · simp

/-- Computable `LocallyFinite` instance on `binaryWordGraph`. -/
instance instLocallyFiniteBinaryWordGraph : LocallyFinite binaryWordGraph :=
  fun u ↦ Fintype.ofFinset (binaryWordNeighborFinset u) fun _ ↦ mem_binaryWordNeighborFinset

@[simp]
theorem neighborFinset_binaryWordGraph (u : List Bool) :
    binaryWordGraph.neighborFinset u = binaryWordNeighborFinset u := by
  ext v
  rw [mem_neighborFinset, mem_binaryWordNeighborFinset]

/-- The root `[]` has degree $2$ in `binaryWordGraph`. -/
@[simp, grind =]
theorem degree_binaryWordGraph_nil : binaryWordGraph.degree [] = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_binaryWordGraph, binaryWordNeighborFinset_def]
  decide

/-- Every non-root binary word `u ≠ []` has degree $3$ in `binaryWordGraph`. -/
theorem degree_binaryWordGraph_of_ne_nil {u : List Bool} (hu : u ≠ []) :
    binaryWordGraph.degree u = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_binaryWordGraph, binaryWordNeighborFinset_def]
  simp only [hu, ↓reduceIte]
  have hlt : u.dropLast.length < u.length := length_lt_of_bool_dropLast_eq hu rfl
  have h1 : u.dropLast ∉ ({u ++ [false], u ++ [true]} : Finset (List Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { have hlen := congrArg List.length h
        rw [List.length_append, List.length_singleton] at hlen
        omega }
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair (by simp)]

/-- Geodesic distance from the root `[]` to `u` in `binaryWordGraph` equals `u.length`. -/
@[simp, grind =]
theorem dist_binaryWordGraph_nil (u : List Bool) :
    binaryWordGraph.dist [] u = u.length := by
  apply le_antisymm
  · simpa [(binaryWordRootWalk u).2] using dist_le (binaryWordRootWalk u).1
  · obtain ⟨p, hp⟩ := connected_binaryWordGraph.exists_walk_length_eq_dist [] u
    have hlen := length_le_add_binaryWordGraph_walk_length p
    simpa [hp] using hlen

/-- The positive rational Stern–Brocot tree graph on `{q : ℚ // 0 < q}`, in which two positive
rationals are adjacent if and only if one is `sternBrocotLeft` or `sternBrocotRight` of the
other. -/
@[expose]
def sternBrocotGraph : SimpleGraph {q : ℚ // 0 < q} where
  Adj x y :=
    y = sternBrocotLeft x ∨ y = sternBrocotRight x ∨
      x = sternBrocotLeft y ∨ x = sternBrocotRight y
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h | h | h
    · exact sternBrocotLeft_ne_self x h.symm
    · exact sternBrocotRight_ne_self x h.symm
    · exact sternBrocotLeft_ne_self x h.symm
    · exact sternBrocotRight_ne_self x h.symm⟩

@[simp, grind =]
theorem sternBrocotGraph_adj {x y : {q : ℚ // 0 < q}} :
    sternBrocotGraph.Adj x y ↔
      y = sternBrocotLeft x ∨ y = sternBrocotRight x ∨
        x = sternBrocotLeft y ∨ x = sternBrocotRight y := Iff.rfl

/-- Computable decidability of adjacency in `sternBrocotGraph`. -/
instance instDecidableRelSternBrocotGraphAdj : DecidableRel sternBrocotGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Step-based characterization of adjacency in `sternBrocotGraph`. -/
theorem sternBrocotGraph_adj_iff_step {x y : {q : ℚ // 0 < q}} :
    sternBrocotGraph.Adj x y ↔
      (∃ b : Bool, y = sternBrocotStep b x) ∨ (∃ b : Bool, x = sternBrocotStep b y) := by
  rw [sternBrocotGraph_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact Or.inl ⟨false, h⟩
    · exact Or.inl ⟨true, h⟩
    · exact Or.inr ⟨false, h⟩
    · exact Or.inr ⟨true, h⟩
  · rcases h with ⟨b, h⟩ | ⟨b, h⟩
    · cases b
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · cases b
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

/-- Explicit graph isomorphism `binaryWordGraph ≃g sternBrocotGraph` induced by
`sternDiatomicEquiv`. -/
@[expose]
def sternBrocotGraphIso : binaryWordGraph ≃g sternBrocotGraph where
  toFun := sternBrocotEval
  invFun := sternBrocotCode
  left_inv := sternBrocotCode_eval
  right_inv := sternBrocotEval_code
  map_rel_iff' {u v} := by
    change sternBrocotGraph.Adj (sternBrocotEval u) (sternBrocotEval v) ↔
      binaryWordGraph.Adj u v
    rw [sternBrocotGraph_adj_iff_step, binaryWordGraph_adj]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨b, h⟩; exact ⟨b, sternDiatomicEquiv.injective (by simpa using h)⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, by simp⟩
    · rintro ⟨b, h⟩; exact ⟨b, sternDiatomicEquiv.injective (by simpa using h)⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, by simp⟩

/-- Underlying equivalence of `sternBrocotGraphIso` is `sternDiatomicEquiv`. -/
theorem sternBrocotGraphIso_def :
    sternBrocotGraphIso.toEquiv = sternDiatomicEquiv := rfl

@[simp, grind =]
theorem sternBrocotGraphIso_apply (w : List Bool) :
    sternBrocotGraphIso w = sternBrocotEval w := rfl

@[simp, grind =]
theorem sternBrocotGraphIso_symm_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotGraphIso.symm q = sternBrocotCode q := rfl

/-- `sternBrocotGraph` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_sternBrocotGraph : sternBrocotGraph.IsTree :=
  sternBrocotGraphIso.isTree_iff.mp isTree_binaryWordGraph

/-- `sternBrocotGraph` is connected. -/
theorem connected_sternBrocotGraph : sternBrocotGraph.Connected :=
  isTree_sternBrocotGraph.connected

/-- `sternBrocotGraph` is acyclic. -/
theorem isAcyclic_sternBrocotGraph : sternBrocotGraph.IsAcyclic :=
  isTree_sternBrocotGraph.isAcyclic

/-- Explicit finite neighbor set of `q` in `sternBrocotGraph`. -/
@[expose]
def sternBrocotNeighborFinset (q : {q : ℚ // 0 < q}) : Finset {q : ℚ // 0 < q} :=
  if q = ⟨1, one_pos⟩ then {sternBrocotLeft q, sternBrocotRight q}
  else {sternBrocotParent q, sternBrocotLeft q, sternBrocotRight q}

/-- Definitional unfolding of `sternBrocotNeighborFinset`. -/
theorem sternBrocotNeighborFinset_def (q : {q : ℚ // 0 < q}) :
    sternBrocotNeighborFinset q =
      if q = ⟨1, one_pos⟩ then {sternBrocotLeft q, sternBrocotRight q}
      else {sternBrocotParent q, sternBrocotLeft q, sternBrocotRight q} := rfl

theorem mem_sternBrocotNeighborFinset {q r : {q : ℚ // 0 < q}} :
    r ∈ sternBrocotNeighborFinset q ↔ sternBrocotGraph.Adj q r := by
  rw [sternBrocotNeighborFinset_def]
  split_ifs with hq
  · subst hq
    simp only [Finset.mem_insert, Finset.mem_singleton, sternBrocotGraph_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases h with rfl | rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (sternBrocotLeft_ne_one r h.symm).elim
      · exact (sternBrocotRight_ne_one r h.symm).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton, sternBrocotGraph_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · have hne : q.1 ≠ 1 := fun h ↦ hq (Subtype.ext h)
        rcases lt_trichotomy q.1 1 with hlt | heq | hgt
        · exact Or.inr (Or.inr (Or.inl (sternBrocotLeft_parent_of_lt_one hlt).symm))
        · exact absurd heq hne
        · exact Or.inr (Or.inr (Or.inr (sternBrocotRight_parent_of_one_lt hgt).symm))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (sternBrocotParent_left r).symm
      · exact Or.inl (sternBrocotParent_right r).symm

/-- Computable `LocallyFinite` instance on `sternBrocotGraph`. -/
instance instLocallyFiniteSternBrocotGraph : LocallyFinite sternBrocotGraph :=
  fun q ↦ Fintype.ofFinset (sternBrocotNeighborFinset q) fun _ ↦ mem_sternBrocotNeighborFinset

@[simp]
theorem neighborFinset_sternBrocotGraph (q : {q : ℚ // 0 < q}) :
    sternBrocotGraph.neighborFinset q = sternBrocotNeighborFinset q := by
  ext r; rw [mem_neighborFinset, mem_sternBrocotNeighborFinset]

/-- The root `⟨1, one_pos⟩` has degree $2$ in `sternBrocotGraph`. -/
@[simp, grind =]
theorem degree_sternBrocotGraph_one : sternBrocotGraph.degree ⟨1, one_pos⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sternBrocotGraph,
    sternBrocotNeighborFinset_def]
  simp only [↓reduceIte]
  exact Finset.card_pair (sternBrocotLeft_ne_sternBrocotRight _ _)

/-- Every non-root positive rational `q ≠ ⟨1, one_pos⟩` has degree $3$ in `sternBrocotGraph`. -/
theorem degree_sternBrocotGraph_of_ne_one {q : {q : ℚ // 0 < q}} (hq : q ≠ ⟨1, one_pos⟩) :
    sternBrocotGraph.degree q = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sternBrocotGraph,
    sternBrocotNeighborFinset_def]
  simp only [hq, ↓reduceIte]
  have hlt := sternBrocotParent_num_add_den_lt hq
  have h1 : sternBrocotParent q ∉
      ({sternBrocotLeft q, sternBrocotRight q} : Finset {q : ℚ // 0 < q}) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, natAbs_num_sternBrocotLeft, den_sternBrocotLeft] at hlt; omega
    · rw [h, natAbs_num_sternBrocotRight, den_sternBrocotRight] at hlt; omega
  rw [Finset.card_insert_of_notMem h1,
    Finset.card_pair (sternBrocotLeft_ne_sternBrocotRight q q)]

/-- Geodesic distance from the root `⟨1, one_pos⟩` to `q` in `sternBrocotGraph` equals
`(sternBrocotCode q).length`. -/
@[simp, grind =]
theorem dist_sternBrocotGraph_one (q : {q : ℚ // 0 < q}) :
    sternBrocotGraph.dist ⟨1, one_pos⟩ q = (sternBrocotCode q).length := by
  have h0 : sternBrocotGraphIso [] = ⟨1, one_pos⟩ := rfl
  have h1 : sternBrocotGraphIso (sternBrocotCode q) = q := sternBrocotEval_code q
  conv_lhs => rw [← h0, ← h1]
  rw [sternBrocotGraphIso.dist_eq, dist_binaryWordGraph_nil]

end BinaryTreeGraphs

end SimpleGraph

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

namespace Rat

section Witnesses

/-- `{q : ℚ // 0 < q}` is nontrivial, witnessed by $1 \ne 2$. -/
theorem nontrivial_posRat : Nontrivial {q : ℚ // 0 < q} :=
  ⟨⟨1, one_pos⟩, ⟨2, two_pos⟩, fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num at hval⟩

/-- Concrete evaluation: `sternDiatomicEquiv [false, true] = 3 / 2`. -/
theorem coe_sternDiatomicEquiv_false_true :
    (sternDiatomicEquiv [false, true]).1 = 3 / 2 := by
  change (sternBrocotRight (sternBrocotLeft ⟨1, one_pos⟩)).1 = 3 / 2
  rw [coe_sternBrocotRight, coe_sternBrocotLeft]
  norm_num

/-- Concrete evaluation: `sternDiatomicEquiv [true, false] = 2 / 3`. -/
theorem coe_sternDiatomicEquiv_true_false :
    (sternDiatomicEquiv [true, false]).1 = 2 / 3 := by
  change (sternBrocotLeft (sternBrocotRight ⟨1, one_pos⟩)).1 = 2 / 3
  rw [coe_sternBrocotLeft, coe_sternBrocotRight]
  norm_num

/-- Concrete distinct-branch witness:
`sternDiatomicEquiv [false, true] ≠ sternDiatomicEquiv [true, false]`. -/
theorem sternDiatomicEquiv_false_true_ne_true_false :
    sternDiatomicEquiv [false, true] ≠ sternDiatomicEquiv [true, false] := by
  intro h
  have hval := congrArg Subtype.val h
  rw [coe_sternDiatomicEquiv_false_true, coe_sternDiatomicEquiv_true_false] at hval
  norm_num at hval

/-- Concrete evaluation: `sternDiatomicEquiv [false, true, false] = 3 / 5`. -/
theorem coe_sternDiatomicEquiv_false_true_false :
    (sternDiatomicEquiv [false, true, false]).1 = 3 / 5 := by
  change (sternBrocotLeft (sternBrocotRight (sternBrocotLeft ⟨1, one_pos⟩))).1 = 3 / 5
  rw [coe_sternBrocotLeft, coe_sternBrocotRight, coe_sternBrocotLeft]
  norm_num

/-- Concrete Euclidean coding witness: the positive rational $3 / 5$ has binary code
`[false, true, false]`. -/
theorem sternBrocotCode_three_fifths :
    sternBrocotCode ⟨3 / 5, by norm_num⟩ = [false, true, false] := by
  have h : (⟨3 / 5, by norm_num⟩ : {q : ℚ // 0 < q}) =
      sternBrocotEval [false, true, false] := by
    ext
    exact coe_sternDiatomicEquiv_false_true_false.symm
  rw [h, sternBrocotCode_eval]

/-- Concrete adjacency witness in `SimpleGraph.sternBrocotGraph`: $1 / 2$ and $3 / 2$ are
adjacent. -/
theorem adj_sternBrocotGraph_one_half_three_halves :
    SimpleGraph.sternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨3 / 2, by norm_num⟩ := by
  refine Or.inr (Or.inl ?_)
  ext
  rw [coe_sternBrocotRight]
  norm_num

/-- Concrete non-adjacency witness in `SimpleGraph.binaryWordGraph`: the sibling words `[false]`
and `[true]` are not adjacent. -/
theorem not_adj_binaryWordGraph_false_true :
    ¬ SimpleGraph.binaryWordGraph.Adj [false] [true] := by
  decide

/-- Concrete non-adjacency witness in `SimpleGraph.sternBrocotGraph`: the sibling rationals
$1 / 2$ and $2$ are not adjacent. -/
theorem not_adj_sternBrocotGraph_one_half_two :
    ¬ SimpleGraph.sternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨2, by norm_num⟩ := by
  rw [SimpleGraph.sternBrocotGraph_adj]
  rintro (h | h | h | h) <;>
    { have hval := congrArg Subtype.val h
      simp only [coe_sternBrocotLeft, coe_sternBrocotRight] at hval
      norm_num at hval }

/-- Concrete non-adjacency witness in `SimpleGraph.sternBrocotGraph`: the root $1$ and $3 / 5$
are not adjacent. -/
theorem not_adj_sternBrocotGraph_one_three_fifths :
    ¬ SimpleGraph.sternBrocotGraph.Adj ⟨1, one_pos⟩ ⟨3 / 5, by norm_num⟩ := by
  rw [SimpleGraph.sternBrocotGraph_adj]
  rintro (h | h | h | h) <;>
    { have hval := congrArg Subtype.val h
      simp only [coe_sternBrocotLeft, coe_sternBrocotRight] at hval
      norm_num at hval }

end Witnesses

end Rat

end PaperLib
