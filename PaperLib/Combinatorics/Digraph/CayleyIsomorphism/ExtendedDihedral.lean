module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Extended Dihedral Groups and Coprime Indecomposability

Formalization of $\widehat{D}_{4m}$ (`ExtendedDihedralGroup m`) and coprime-indecomposable groups
(`Group.IsCoprimeIndecomposable`):

1. **Extended dihedral groups (`ExtendedDihedralGroup m`)**: pairs
   `(rotExp : ZMod m, stepExp : ZMod 4)` with `(i₁, j₁) * (i₂, j₂) = (i₁ + signAct j₁ i₂, j₁ + j₂)`,
   `Group` instance, `equivProd`, cardinality `4 * m` (`card`, `nat_card`), generators `a m` and
   `b m`, central quotient `quotientCenterTwoMulEquivDihedral`, semidirect recognition `liftHom` /
   `mulEquivOfSemidirect` (with `DihedralGroup.mulEquivOfSemidirect`), and
   `mulEquivQuaternionGroup` for odd `m`.
2. **Coprime-indecomposable groups (`Group.IsCoprimeIndecomposable`)**: nontrivial groups with no
   nontrivial internal coprime direct-product decomposition, `MulEquiv` invariance, proper-subgroup
   and external-product characterizations, finite `p`-group / odd `DihedralGroup m` / odd
   `ExtendedDihedralGroup m` (`m > 1`) / `alternatingGroup (Fin 4)` indecomposability, two-prime
   nilpotency dichotomy, and finite pairwise-coprime product factorization.

## Main declarations

* `ExtendedDihedralGroup`, `ExtendedDihedralGroup.signAct`, `ExtendedDihedralGroup.equivProd`,
  `ExtendedDihedralGroup.card`, `ExtendedDihedralGroup.nat_card`, `ExtendedDihedralGroup.a`,
  `ExtendedDihedralGroup.b`, `ExtendedDihedralGroup.orderOf_a`, `ExtendedDihedralGroup.orderOf_b`,
  `ExtendedDihedralGroup.orderOf_b_sq`, `ExtendedDihedralGroup.mem_center_b_sq`,
  `ExtendedDihedralGroup.rotSubgroup`, `ExtendedDihedralGroup.closure_a_b`,
  `ExtendedDihedralGroup.centerTwoSubgroup`, `ExtendedDihedralGroup.toDihedralHom`,
  `ExtendedDihedralGroup.ker_toDihedralHom`,
  `ExtendedDihedralGroup.quotientCenterTwoMulEquivDihedral`, `ExtendedDihedralGroup.liftHom`,
  `ExtendedDihedralGroup.mulEquivOfSemidirect`, `DihedralGroup.mulEquivOfSemidirect`,
  `ExtendedDihedralGroup.mulEquivQuaternionGroup`.
* `Group.IsCoprimeIndecomposable`, `Group.isCoprimeIndecomposable_def`,
  `Group.isCoprimeIndecomposable_iff`, `Group.IsCoprimeIndecomposable.nontrivial`,
  `MulEquiv.isCoprimeIndecomposable_iff`, `Group.isCoprimeIndecomposable_iff_proper`,
  `Group.isCoprimeIndecomposable_iff_forall_mulEquiv_prod`,
  `Group.isCoprimeIndecomposable_of_isPGroup`, `DihedralGroup.isCoprimeIndecomposable`,
  `ExtendedDihedralGroup.isCoprimeIndecomposable`,
  `Group.isCoprimeIndecomposable_alternatingGroup_fin_four`,
  `Group.not_isCoprimeIndecomposable_of_isNilpotent_of_two_le_card_primeFactors`,
  `Group.isCoprimeIndecomposable_iff_not_isNilpotent_of_card_primeFactors_eq_two`,
  `Group.exists_mulEquiv_pi_isCoprimeIndecomposable`,
  `ExtendedDihedralGroup.isCoprimeIndecomposable_three`,
  `Group.not_isCoprimeIndecomposable_zmod_two_prod_three`.
-/

@[expose] public section

universe u

/-! ### 1. Extended Dihedral Group `ExtendedDihedralGroup` -/

/-- The **extended dihedral group** $\widehat{D}_{4m}$ with presentation
$\langle a, b \mid a^m = 1, b^4 = 1, b^{-1} a b = a^{-1} \rangle$, modeled on pairs
`(rotExp : ZMod m, stepExp : ZMod 4)`. -/
@[ext] structure ExtendedDihedralGroup (m : ℕ) : Type where
  /-- Exponent of the normal cyclic generator `a` in `ZMod m`. -/
  rotExp : ZMod m
  /-- Exponent of the order-`4` generator `b` in `ZMod 4`. -/
  stepExp : ZMod 4
  deriving DecidableEq

namespace ExtendedDihedralGroup

section SignAction
private lemma zmod4_cases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

private lemma step_add_even_iff : ∀ j₁ j₂ : ZMod 4,
    (j₁ + j₂ = 0 ∨ j₁ + j₂ = 2) ↔ ((j₁ = 0 ∨ j₁ = 2) ↔ (j₂ = 0 ∨ j₂ = 2)) := by decide

private lemma step_neg_even_iff : ∀ j : ZMod 4, (-j = 0 ∨ -j = 2) ↔ (j = 0 ∨ j = 2) := by
  decide

/-- Conjugation sign action of `ZMod 4` on `ZMod m`: `0` and `2` act trivially while `1` and `3`
act by additive negation. -/
def signAct {m : ℕ} (j : ZMod 4) (x : ZMod m) : ZMod m := if j = 0 ∨ j = 2 then x else -x

/-- Definitional expansion of `ExtendedDihedralGroup.signAct`. -/
theorem signAct_def {m : ℕ} (j : ZMod 4) (x : ZMod m) :
    signAct j x = if j = 0 ∨ j = 2 then x else -x := rfl

@[simp, grind =] theorem signAct_zero {m : ℕ} (x : ZMod m) : signAct 0 x = x := rfl

@[simp, grind =] theorem signAct_one {m : ℕ} (x : ZMod m) : signAct 1 x = -x :=
  by rw [signAct_def, ite_eq_right (by decide)]

@[simp, grind =] theorem signAct_two {m : ℕ} (x : ZMod m) : signAct 2 x = x := rfl

@[simp, grind =] theorem signAct_three {m : ℕ} (x : ZMod m) : signAct 3 x = -x :=
  by rw [signAct_def, ite_eq_right (by decide)]

@[simp, grind =] theorem signAct_zero_right {m : ℕ} (j : ZMod 4) : signAct j (0 : ZMod m) = 0 := by
  by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h]

/-- `signAct j` distributes over addition in `ZMod m`. -/
theorem signAct_add {m : ℕ} (j : ZMod 4) (x y : ZMod m) :
    signAct j (x + y) = signAct j x + signAct j y := by
  by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h, add_comm]

/-- `signAct j` commutes with negation in `ZMod m`. -/
theorem signAct_neg {m : ℕ} (j : ZMod 4) (x : ZMod m) : signAct j (-x) = -signAct j x := by
  by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h]

/-- `signAct` is a monoid action of additive `ZMod 4` on `ZMod m`. -/
theorem signAct_add_left {m : ℕ} (j₁ j₂ : ZMod 4) (x : ZMod m) :
    signAct (j₁ + j₂) x = signAct j₁ (signAct j₂ x) := by
  simp only [signAct_def, step_add_even_iff]
  by_cases h₁ : j₁ = 0 ∨ j₁ = 2 <;> by_cases h₂ : j₂ = 0 ∨ j₂ = 2 <;> simp [h₁, h₂]

/-- Negating the `ZMod 4` exponent leaves `signAct` unchanged. -/
theorem signAct_neg_left {m : ℕ} (j : ZMod 4) (x : ZMod m) : signAct (-j) x = signAct j x := by
  simp only [signAct_def, step_neg_even_iff]

@[simp, grind =] theorem signAct_self {m : ℕ} (j : ZMod 4) (x : ZMod m) :
    signAct j (signAct j x) = x := by by_cases h : j = 0 ∨ j = 2 <;> simp [signAct_def, h]
end SignAction

section GroupInstance
variable {m : ℕ}

/-- Multiplication on `ExtendedDihedralGroup m`. -/
instance : Mul (ExtendedDihedralGroup m) where
  mul x y := ⟨x.rotExp + signAct x.stepExp y.rotExp, x.stepExp + y.stepExp⟩

/-- Identity element `(0, 0)` of `ExtendedDihedralGroup m`. -/
instance : One (ExtendedDihedralGroup m) where one := ⟨0, 0⟩

/-- Inversion on `ExtendedDihedralGroup m`. -/
instance : Inv (ExtendedDihedralGroup m) where inv x := ⟨-signAct x.stepExp x.rotExp, -x.stepExp⟩

/-- Default element `1` of `ExtendedDihedralGroup m`. -/
instance : Inhabited (ExtendedDihedralGroup m) := ⟨1⟩

/-- The group structure on `ExtendedDihedralGroup m`. -/
instance : Group (ExtendedDihedralGroup m) where
  mul_assoc x y z := by
    ext
    · change (x.rotExp + signAct x.stepExp y.rotExp) + signAct (x.stepExp + y.stepExp) z.rotExp =
        x.rotExp + signAct x.stepExp (y.rotExp + signAct y.stepExp z.rotExp)
      rw [signAct_add, signAct_add_left, add_assoc]
    · exact add_assoc x.stepExp y.stepExp z.stepExp
  one_mul x := by
    ext
    · change (0 : ZMod m) + signAct 0 x.rotExp = x.rotExp; rw [signAct_zero, zero_add]
    · exact zero_add x.stepExp
  mul_one x := by
    ext
    · change x.rotExp + signAct x.stepExp 0 = x.rotExp; rw [signAct_zero_right, add_zero]
    · exact add_zero x.stepExp
  inv_mul_cancel x := by
    ext
    · change -signAct x.stepExp x.rotExp + signAct (-x.stepExp) x.rotExp = 0
      rw [signAct_neg_left, neg_add_cancel]
    · exact neg_add_cancel x.stepExp

/-- Unfolding formula for the identity `1` of `ExtendedDihedralGroup m`. -/
theorem one_def (m : ℕ) : (1 : ExtendedDihedralGroup m) = ⟨0, 0⟩ := rfl

/-- Unfolding formula for multiplication in `ExtendedDihedralGroup m`. -/
theorem mul_def (x y : ExtendedDihedralGroup m) :
    x * y = ⟨x.rotExp + signAct x.stepExp y.rotExp, x.stepExp + y.stepExp⟩ := rfl

/-- Unfolding formula for inversion in `ExtendedDihedralGroup m`. -/
theorem inv_def (x : ExtendedDihedralGroup m) :
    x⁻¹ = ⟨-signAct x.stepExp x.rotExp, -x.stepExp⟩ := rfl

@[simp, grind =] theorem mk_zero_zero : (⟨0, 0⟩ : ExtendedDihedralGroup m) = 1 := rfl

@[simp, grind =] theorem rotExp_one : (1 : ExtendedDihedralGroup m).rotExp = 0 := rfl

@[simp, grind =] theorem stepExp_one : (1 : ExtendedDihedralGroup m).stepExp = 0 := rfl

@[simp, grind =] theorem mk_mul_mk (i₁ i₂ : ZMod m) (j₁ j₂ : ZMod 4) :
    (⟨i₁, j₁⟩ : ExtendedDihedralGroup m) * ⟨i₂, j₂⟩ = ⟨i₁ + signAct j₁ i₂, j₁ + j₂⟩ := rfl

@[simp, grind =] theorem rotExp_mul (x y : ExtendedDihedralGroup m) :
    (x * y).rotExp = x.rotExp + signAct x.stepExp y.rotExp := rfl

@[simp, grind =] theorem stepExp_mul (x y : ExtendedDihedralGroup m) :
    (x * y).stepExp = x.stepExp + y.stepExp := rfl

@[simp, grind =] theorem inv_mk (i : ZMod m) (j : ZMod 4) :
    (⟨i, j⟩ : ExtendedDihedralGroup m)⁻¹ = ⟨-signAct j i, -j⟩ := rfl

@[simp, grind =] theorem rotExp_inv (x : ExtendedDihedralGroup m) :
    (x⁻¹).rotExp = -signAct x.stepExp x.rotExp := rfl

@[simp, grind =] theorem stepExp_inv (x : ExtendedDihedralGroup m) :
    (x⁻¹).stepExp = -x.stepExp := rfl

/-- Underlying coordinate equivalence between `ExtendedDihedralGroup m` and `ZMod m × ZMod 4`. -/
@[simps] def equivProd (m : ℕ) : ExtendedDihedralGroup m ≃ ZMod m × ZMod 4 where
  toFun x := (x.rotExp, x.stepExp); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- `Fintype` instance on `ExtendedDihedralGroup m` when `m ≠ 0`. -/
instance [NeZero m] : Fintype (ExtendedDihedralGroup m) := Fintype.ofEquiv _ (equivProd m).symm

/-- `Finite` instance on `ExtendedDihedralGroup m` when `m ≠ 0`. -/
instance [NeZero m] : Finite (ExtendedDihedralGroup m) := inferInstance

/-- `ExtendedDihedralGroup 0` is infinite. -/
instance : Infinite (ExtendedDihedralGroup 0) := (equivProd 0).symm.infinite_iff.mp inferInstance

/-- `ExtendedDihedralGroup m` is nontrivial for every `m : ℕ`. -/
instance : Nontrivial (ExtendedDihedralGroup m) :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ by have h' : (0 : ZMod 4) = 1 := congrArg stepExp h; revert h'; decide⟩⟩

/-- For `m ≠ 0`, `ExtendedDihedralGroup m` has `4 * m` elements. -/
theorem card [NeZero m] : Fintype.card (ExtendedDihedralGroup m) = 4 * m := by
  rw [← Fintype.card_eq.mpr ⟨(equivProd m).symm⟩, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

/-- For every `m : ℕ`, `Nat.card (ExtendedDihedralGroup m) = 4 * m` (taking `0` at `m = 0`). -/
theorem nat_card (m : ℕ) : Nat.card (ExtendedDihedralGroup m) = 4 * m := by
  cases m <;> simp [Nat.card_eq_zero_of_infinite, Nat.card_eq_fintype_card, card]
end GroupInstance

section GeneratorsAndSubgroups
/-- Canonical generator `a = (1, 0)` of the normal cyclic subgroup of `ExtendedDihedralGroup m`. -/
def a (m : ℕ) : ExtendedDihedralGroup m := ⟨1, 0⟩

/-- Unfolding formula for `ExtendedDihedralGroup.a`. -/
theorem a_def (m : ℕ) : a m = ⟨1, 0⟩ := rfl

@[simp, grind =] theorem rotExp_a (m : ℕ) : (a m).rotExp = 1 := rfl

@[simp, grind =] theorem stepExp_a (m : ℕ) : (a m).stepExp = 0 := rfl

/-- Canonical generator `b = (0, 1)` of order `4` in `ExtendedDihedralGroup m`. -/
def b (m : ℕ) : ExtendedDihedralGroup m := ⟨0, 1⟩

/-- Unfolding formula for `ExtendedDihedralGroup.b`. -/
theorem b_def (m : ℕ) : b m = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem rotExp_b (m : ℕ) : (b m).rotExp = 0 := rfl

@[simp, grind =] theorem stepExp_b (m : ℕ) : (b m).stepExp = 1 := rfl

@[simp, grind =] theorem a_pow (m k : ℕ) : (a m) ^ k = ⟨k, 0⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, a_def, mk_mul_mk, signAct_zero, add_zero, Nat.cast_add, Nat.cast_one]

@[simp, grind =] theorem a_zpow (m : ℕ) (k : ℤ) : (a m) ^ k = ⟨k, 0⟩ := by
  cases k with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, a_pow, inv_mk, signAct_zero, neg_zero, Int.cast_negSucc]

/-- The generator `a m` satisfies `(a m) ^ m = 1`. -/
theorem a_pow_self (m : ℕ) : (a m) ^ m = 1 := by rw [a_pow, ZMod.natCast_self, mk_zero_zero]

/-- The generator `a m` has order `m` in `ExtendedDihedralGroup m`. -/
@[simp] theorem orderOf_a (m : ℕ) : orderOf (a m) = m := by
  rcases eq_zero_or_neZero m with rfl | hm
  · rw [orderOf_eq_zero_iff']; intro n hn h; rw [a_pow, one_def] at h
    have hr := congrArg rotExp h; change (n : ℤ) = 0 at hr; omega
  · refine (Nat.le_of_dvd (NeZero.pos m) <|
      orderOf_dvd_of_pow_eq_one <| a_pow_self m).lt_or_eq.resolve_left fun hlt ↦ ?_
    have h1 : (a m) ^ orderOf (a m) = 1 := pow_orderOf_eq_one (a m)
    rw [a_pow, one_def] at h1; have hr := congrArg rotExp h1
    change ((orderOf (a m) : ℕ) : ZMod m) = 0 at hr
    rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hr
    exact absurd hr.symm (orderOf_pos (a m)).ne

@[simp, grind =] theorem b_pow (m k : ℕ) : (b m) ^ k = ⟨0, k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, b_def, mk_mul_mk, signAct_zero_right, zero_add, Nat.cast_add, Nat.cast_one]

@[simp, grind =] theorem b_zpow (m : ℕ) (k : ℤ) : (b m) ^ k = ⟨0, k⟩ := by
  cases k with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, b_pow, inv_mk, signAct_zero_right, neg_zero, Int.cast_negSucc]

/-- The generator `b m` satisfies `(b m) ^ 4 = 1`. -/
theorem b_pow_four (m : ℕ) : (b m) ^ 4 = 1 := by rw [b_pow]; rfl

/-- Explicit coordinates of `(b m) ^ 2`. -/
theorem b_sq (m : ℕ) : (b m) ^ 2 = ⟨0, 2⟩ := by rw [b_pow]; rfl

/-- The generator `b m` has order `4` in `ExtendedDihedralGroup m`. -/
@[simp] theorem orderOf_b (m : ℕ) : orderOf (b m) = 4 := by
  change _ = 2 ^ 2; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (fun h ↦ ?_) (b_pow_four m)
  rw [pow_one, b_sq, one_def] at h
  have h' : (2 : ZMod 4) = 0 := congrArg stepExp h; revert h'; decide

/-- The central element `(b m) ^ 2` has order `2` in `ExtendedDihedralGroup m`. -/
@[grind =] theorem orderOf_b_sq (m : ℕ) : orderOf ((b m) ^ 2) = 2 := by
  refine orderOf_eq_prime (by rw [← pow_mul, b_pow_four]) fun h ↦ ?_
  rw [b_sq, one_def] at h; have h' : (2 : ZMod 4) = 0 := congrArg stepExp h; revert h'; decide

/-- Conjugating `a m` by `b m` inverts `a m`: `(b m)⁻¹ * a m * b m = (a m)⁻¹`. -/
theorem b_inv_mul_a_mul_b (m : ℕ) : (b m)⁻¹ * a m * b m = (a m)⁻¹ := by
  ext <;> simp [signAct_neg_left]

/-- Conjugating `a m` by `(b m)⁻¹` inverts `a m`: `b m * a m * (b m)⁻¹ = (a m)⁻¹`. -/
theorem b_mul_a_mul_b_inv (m : ℕ) : b m * a m * (b m)⁻¹ = (a m)⁻¹ := by ext <;> simp

/-- The square `(b m) ^ 2` lies in the center of `ExtendedDihedralGroup m`. -/
theorem mem_center_b_sq (m : ℕ) : (b m) ^ 2 ∈ Subgroup.center (ExtendedDihedralGroup m) := by
  rw [Subgroup.mem_center_iff]; intro ⟨i, j⟩; rw [b_sq]; ext <;> simp [add_comm]

/-- The normal cyclic rotation subgroup `⟨a m⟩ ≤ ExtendedDihedralGroup m`. -/
def rotSubgroup (m : ℕ) : Subgroup (ExtendedDihedralGroup m) := Subgroup.zpowers (a m)

/-- Definitional expansion of `ExtendedDihedralGroup.rotSubgroup`. -/
theorem rotSubgroup_def (m : ℕ) : rotSubgroup m = Subgroup.zpowers (a m) := rfl

@[simp, grind =] theorem mem_rotSubgroup_iff {m : ℕ} {g : ExtendedDihedralGroup m} :
    g ∈ rotSubgroup m ↔ g.stepExp = 0 :=
  ⟨fun ⟨k, hk⟩ ↦ by subst hk; simp, fun hg ↦ ⟨ZMod.cast g.rotExp, by ext <;> simp [hg]⟩⟩

/-- `rotSubgroup m` is normal in `ExtendedDihedralGroup m`. -/
instance instNormalRotSubgroup (m : ℕ) : (rotSubgroup m).Normal where
  conj_mem n hn g := by rw [mem_rotSubgroup_iff] at hn ⊢; simp [hn]

/-- The normal cyclic subgroup `rotSubgroup m` has natural-number cardinality `m`. -/
theorem natCard_rotSubgroup (m : ℕ) : Nat.card (rotSubgroup m) = m := by
  rw [rotSubgroup, Nat.card_zpowers, orderOf_a]

@[simp, grind =] theorem mem_zpowers_b_iff {m : ℕ} {g : ExtendedDihedralGroup m} :
    g ∈ Subgroup.zpowers (b m) ↔ g.rotExp = 0 :=
  ⟨fun ⟨k, hk⟩ ↦ by subst hk; simp, fun hg ↦ ⟨ZMod.cast g.stepExp, by ext <;> simp [hg]⟩⟩

/-- `rotSubgroup m` and `Subgroup.zpowers (b m)` are complementary subgroups of
`ExtendedDihedralGroup m`. -/
theorem isComplement'_rotSubgroup_zpowers_b (m : ℕ) :
    (rotSubgroup m).IsComplement' (Subgroup.zpowers (b m)) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_def.mpr fun {g} hg1 hg2 ↦ ?_)
    (Set.eq_univ_of_forall fun g ↦ Set.mem_mul.mpr ?_)
  · rw [mem_rotSubgroup_iff] at hg1; rw [mem_zpowers_b_iff] at hg2; ext <;> simp [hg1, hg2]
  · refine ⟨⟨g.rotExp, 0⟩, mem_rotSubgroup_iff.mpr rfl, ⟨0, g.stepExp⟩,
      mem_zpowers_b_iff.mpr rfl, ?_⟩; ext <;> simp

/-- The canonical generators `a m` and `b m` generate `ExtendedDihedralGroup m`. -/
theorem closure_a_b (m : ℕ) :
    Subgroup.closure ({a m, b m} : Set (ExtendedDihedralGroup m)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  rw [show g = (a m) ^ (ZMod.cast g.rotExp : ℤ) * (b m) ^ (ZMod.cast g.stepExp : ℤ) by
    ext <;> simp]
  exact Subgroup.mul_mem _ (zpow_mem (Subgroup.subset_closure (by simp)) _)
    (zpow_mem (Subgroup.subset_closure (by simp)) _)
end GeneratorsAndSubgroups

section CentralQuotient
/-- The central order-`2` subgroup `⟨b^2⟩ ≤ ExtendedDihedralGroup m`. -/
def centerTwoSubgroup (m : ℕ) : Subgroup (ExtendedDihedralGroup m) :=
  Subgroup.zpowers ((b m) ^ 2)

/-- Definitional expansion of `ExtendedDihedralGroup.centerTwoSubgroup`. -/
theorem centerTwoSubgroup_def (m : ℕ) :
    centerTwoSubgroup m = Subgroup.zpowers ((b m) ^ 2) := rfl

@[simp, grind =] theorem mem_centerTwoSubgroup_iff {m : ℕ} {g : ExtendedDihedralGroup m} :
    g ∈ centerTwoSubgroup m ↔ g = 1 ∨ g = (b m) ^ 2 :=
  Subgroup.mem_zpowers_iff_of_orderOf_eq_two (orderOf_b_sq m)

/-- `centerTwoSubgroup m` is normal in `ExtendedDihedralGroup m`. -/
instance instNormalCenterTwoSubgroup (m : ℕ) : (centerTwoSubgroup m).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (mem_center_b_sq m))

/-- The central subgroup `centerTwoSubgroup m` has cardinality `2`. -/
theorem natCard_centerTwoSubgroup (m : ℕ) : Nat.card (centerTwoSubgroup m) = 2 := by
  rw [centerTwoSubgroup, Nat.card_zpowers, orderOf_b_sq]

/-- Canonical central quotient homomorphism `ExtendedDihedralGroup m →* DihedralGroup m`,
sending `a ↦ r 1` and `b ↦ sr 0`. -/
def toDihedralHom (m : ℕ) : ExtendedDihedralGroup m →* DihedralGroup m where
  toFun g := if g.stepExp = 0 ∨ g.stepExp = 2 then DihedralGroup.r g.rotExp
    else DihedralGroup.sr (-g.rotExp)
  map_one' := rfl
  map_mul' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    dsimp only [mk_mul_mk]
    by_cases h₁ : j₁ = 0 ∨ j₁ = 2 <;> by_cases h₂ : j₂ = 0 ∨ j₂ = 2
    · rw [ite_eq_left ((step_add_even_iff j₁ j₂).mpr (iff_of_true h₁ h₂)), ite_eq_left h₁,
        ite_eq_left h₂, signAct_def, ite_eq_left h₁, DihedralGroup.r_mul_r]
    · have h12 : ¬(j₁ + j₂ = 0 ∨ j₁ + j₂ = 2) := by rw [step_add_even_iff]; simp [h₁, h₂]
      rw [ite_eq_right h12, ite_eq_left h₁, ite_eq_right h₂, signAct_def, ite_eq_left h₁,
        DihedralGroup.r_mul_sr]; congr 1; ring
    · have h12 : ¬(j₁ + j₂ = 0 ∨ j₁ + j₂ = 2) := by rw [step_add_even_iff]; simp [h₁, h₂]
      rw [ite_eq_right h12, ite_eq_right h₁, ite_eq_left h₂, signAct_def, ite_eq_right h₁,
        DihedralGroup.sr_mul_r]; congr 1; ring
    · rw [ite_eq_left ((step_add_even_iff j₁ j₂).mpr (iff_of_false h₁ h₂)), ite_eq_right h₁,
        ite_eq_right h₂, signAct_def, ite_eq_right h₁, DihedralGroup.sr_mul_sr]; congr 1; ring

/-- Definitional expansion of `ExtendedDihedralGroup.toDihedralHom`. -/
theorem toDihedralHom_def (m : ℕ) (g : ExtendedDihedralGroup m) :
    toDihedralHom m g = if g.stepExp = 0 ∨ g.stepExp = 2 then DihedralGroup.r g.rotExp
      else DihedralGroup.sr (-g.rotExp) := rfl

@[simp, grind =] theorem toDihedralHom_mk (m : ℕ) (i : ZMod m) (j : ZMod 4) :
    toDihedralHom m ⟨i, j⟩ =
      if j = 0 ∨ j = 2 then DihedralGroup.r i else DihedralGroup.sr (-i) := rfl

@[simp, grind =] theorem toDihedralHom_a (m : ℕ) : toDihedralHom m (a m) = DihedralGroup.r 1 := rfl

@[simp, grind =] theorem toDihedralHom_b (m : ℕ) : toDihedralHom m (b m) = DihedralGroup.sr 0 := by
  rw [b_def, toDihedralHom_mk, ite_eq_right (by decide), neg_zero]

/-- The central quotient homomorphism `toDihedralHom m` is surjective. -/
theorem toDihedralHom_surjective (m : ℕ) : Function.Surjective (toDihedralHom m) := by
  rintro (i | i)
  · exact ⟨⟨i, 0⟩, by rw [toDihedralHom_mk, ite_eq_left (by decide)]⟩
  · exact ⟨⟨-i, 1⟩, by rw [toDihedralHom_mk, ite_eq_right (by decide), neg_neg]⟩

/-- The kernel of `toDihedralHom m` is `centerTwoSubgroup m = ⟨b^2⟩`. -/
theorem ker_toDihedralHom (m : ℕ) : (toDihedralHom m).ker = centerTwoSubgroup m := by
  ext ⟨i, j⟩; rw [MonoidHom.mem_ker, toDihedralHom_mk, mem_centerTwoSubgroup_iff, b_sq]
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  by_cases hj : j = 0 ∨ j = 2
  · rw [ite_eq_left hj, DihedralGroup.one_def, DihedralGroup.r.injEq, ← mk_zero_zero,
      ExtendedDihedralGroup.mk.injEq, ExtendedDihedralGroup.mk.injEq]
    rcases hj with rfl | rfl <;> simp [h02, h02.symm]
  · rw [ite_eq_right hj, DihedralGroup.one_def, ← mk_zero_zero,
      ExtendedDihedralGroup.mk.injEq, ExtendedDihedralGroup.mk.injEq]
    rcases not_or.mp hj with ⟨h0, h2⟩; simp [h0, h2]

/-- Central quotient isomorphism
`ExtendedDihedralGroup m ⧸ centerTwoSubgroup m ≃* DihedralGroup m`. -/
def quotientCenterTwoMulEquivDihedral (m : ℕ) :
    ExtendedDihedralGroup m ⧸ centerTwoSubgroup m ≃* DihedralGroup m :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toDihedralHom m).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (toDihedralHom m)
      (fun | .r i => ⟨i, 0⟩ | .sr i => ⟨-i, 1⟩)
      (by
        rintro (i | i)
        · rw [toDihedralHom_mk, ite_eq_left (by decide)]
        · rw [toDihedralHom_mk, ite_eq_right (by decide), neg_neg]))

@[simp, grind =] theorem quotientCenterTwoMulEquivDihedral_mk (m : ℕ)
    (g : ExtendedDihedralGroup m) :
    quotientCenterTwoMulEquivDihedral m (QuotientGroup.mk g) = toDihedralHom m g := rfl
end CentralQuotient

section Recognition
private lemma pow_mod_eq_pow {G : Type*} [Monoid G] {x : G} {m : ℕ} (hx : x ^ m = 1) (k : ℕ) :
    x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]; rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma pow_mul_pow_conj {G : Type*} [Group G] {m : ℕ} [NeZero m] {x y : G}
    (hx : x ^ m = 1) (hconj : y⁻¹ * x * y = x⁻¹) (j : ZMod 4) (i : ZMod m) :
    y ^ j.val * x ^ i.val = x ^ (signAct j i).val * y ^ j.val := by
  have hpow_neg (t : ZMod m) : x ^ (-t).val = (x ^ t.val)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_add, ← pow_mod_eq_pow hx, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero])
  have hconj' : MulAut.conj y x = x⁻¹ := by
    have hx' : x = y * x⁻¹ * y⁻¹ := by calc x = y * (y⁻¹ * x * y) * y⁻¹ := by group
      _ = y * x⁻¹ * y⁻¹ := by rw [hconj]
    calc y * x * y⁻¹ = (y * x⁻¹ * y⁻¹)⁻¹ := by group
      _ = x⁻¹ := congrArg Inv.inv hx'.symm
  have hyx (k : ℕ) : y * x ^ k = (x ^ k)⁻¹ * y := by
    have hpow := map_pow (MulAut.conj y) x k; rw [hconj', inv_pow] at hpow
    calc y * x ^ k = (MulAut.conj y (x ^ k)) * y := by simp [MulAut.conj_apply]
      _ = (x ^ k)⁻¹ * y := by rw [hpow]
  have hy2x (k : ℕ) : y ^ 2 * x ^ k = x ^ k * y ^ 2 := by
    have hconj2 : MulAut.conj (y ^ 2) x = x := by
      rw [pow_two, map_mul, MulAut.mul_apply, hconj', map_inv, hconj', inv_inv]
    have hpow' : y ^ 2 * x ^ k * (y ^ 2)⁻¹ = x ^ k := by
      have h := map_pow (MulAut.conj (y ^ 2)) x k; rwa [hconj2] at h
    calc y ^ 2 * x ^ k = (y ^ 2 * x ^ k * (y ^ 2)⁻¹) * y ^ 2 := by group
      _ = x ^ k * y ^ 2 := by rw [hpow']
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · simp [show (0 : ZMod 4).val = 0 from rfl]
  · simpa [show (1 : ZMod 4).val = 1 from rfl, hpow_neg] using hyx i.val
  · rw [signAct_two, show (2 : ZMod 4).val = 2 from rfl, hy2x i.val]
  · rw [signAct_three, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 1 + 2 by rfl,
      pow_add, pow_one, mul_assoc, hy2x i.val, ← mul_assoc, hyx i.val, mul_assoc, hpow_neg]

/-- Universal homomorphism out of `ExtendedDihedralGroup m`: given elements `x, y ∈ G` with
`x ^ m = 1`, `y ^ 4 = 1`, and `y⁻¹ * x * y = x⁻¹`, `liftHom x y hx hy hconj` maps
`⟨i, j⟩ ↦ x ^ i.val * y ^ j.val`. -/
def liftHom {m : ℕ} [NeZero m] {G : Type*} [Group G] (x y : G)
    (hx : x ^ m = 1) (hy : y ^ 4 = 1) (hconj : y⁻¹ * x * y = x⁻¹) :
    ExtendedDihedralGroup m →* G where
  toFun g := x ^ g.rotExp.val * y ^ g.stepExp.val
  map_one' := by simp
  map_mul' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    dsimp only [mk_mul_mk]
    rw [ZMod.val_add, pow_mod_eq_pow hx, pow_add, ZMod.val_add, pow_mod_eq_pow hy, pow_add]
    calc x ^ i₁.val * x ^ (signAct j₁ i₂).val * (y ^ j₁.val * y ^ j₂.val)
        = x ^ i₁.val * (x ^ (signAct j₁ i₂).val * y ^ j₁.val) * y ^ j₂.val := by group
      _ = x ^ i₁.val * (y ^ j₁.val * x ^ i₂.val) * y ^ j₂.val := by
          rw [pow_mul_pow_conj hx hconj j₁ i₂]
      _ = (x ^ i₁.val * y ^ j₁.val) * (x ^ i₂.val * y ^ j₂.val) := by group

@[simp, grind =] theorem liftHom_mk {m : ℕ} [NeZero m] {G : Type*} [Group G] (x y : G)
    (hx : x ^ m = 1) (hy : y ^ 4 = 1) (hconj : y⁻¹ * x * y = x⁻¹) (i : ZMod m) (j : ZMod 4) :
    liftHom x y hx hy hconj ⟨i, j⟩ = x ^ i.val * y ^ j.val := rfl

@[simp, grind =] theorem liftHom_a {m : ℕ} [NeZero m] {G : Type*} [Group G] (x y : G)
    (hx : x ^ m = 1) (hy : y ^ 4 = 1) (hconj : y⁻¹ * x * y = x⁻¹) :
    liftHom x y hx hy hconj (a m) = x := by
  rw [a_def, liftHom_mk, show (0 : ZMod 4).val = 0 from rfl, pow_zero, mul_one,
    ZMod.val_one_eq_one_mod, pow_mod_eq_pow hx, pow_one]

@[simp, grind =] theorem liftHom_b {m : ℕ} [NeZero m] {G : Type*} [Group G] (x y : G)
    (hx : x ^ m = 1) (hy : y ^ 4 = 1) (hconj : y⁻¹ * x * y = x⁻¹) :
    liftHom x y hx hy hconj (b m) = y := by
  rw [b_def, liftHom_mk, ZMod.val_zero, pow_zero, one_mul, show (1 : ZMod 4).val = 1 from rfl,
    pow_one]

/-- **Universal recognition isomorphism for `ExtendedDihedralGroup m`**: a finite group `G`
decomposing as a semidirect product of a normal cyclic subgroup `N = ⟨x⟩` of order `m` and a
complementary cyclic subgroup `⟨y⟩` of order `4` with `y⁻¹ * x * y = x⁻¹` is isomorphic to
`ExtendedDihedralGroup m`. -/
noncomputable def mulEquivOfSemidirect {m : ℕ} [NeZero m] {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (x y : G) (hN : N = Subgroup.zpowers x)
    (hx : orderOf x = m) (hy : orderOf y = 4)
    (hcompl : N.IsComplement' (Subgroup.zpowers y)) (hconj : y⁻¹ * x * y = x⁻¹) :
    ExtendedDihedralGroup m ≃* G := by
  refine MulEquiv.ofBijective
    (liftHom x y (hx ▸ pow_orderOf_eq_one x) (hy ▸ pow_orderOf_eq_one y) hconj)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · rw [injective_iff_map_eq_one]; rintro ⟨i, j⟩ h; change x ^ i.val * y ^ j.val = 1 at h
    have hpair : (⟨x ^ i.val, hN ▸ pow_mem (Subgroup.mem_zpowers x) i.val⟩,
        ⟨y ^ j.val, pow_mem (Subgroup.mem_zpowers y) j.val⟩) =
        ((1 : N), (1 : Subgroup.zpowers y)) := hcompl.1 (by simpa using h)
    have hi0 : i = 0 := by
      have hd := orderOf_dvd_iff_pow_eq_one.mpr (congrArg (fun p ↦ (p.1 : G)) hpair)
      rw [hx] at hd; rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt hd i.val_lt
    have hj0 : j = 0 := by
      have hd := orderOf_dvd_iff_pow_eq_one.mpr (congrArg (fun p ↦ (p.2 : G)) hpair)
      rw [hy] at hd; rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt hd j.val_lt
    rw [hi0, hj0, mk_zero_zero]
  · rw [nat_card, ← N.card_mul_index, Subgroup.index_eq_card,
      ← Nat.card_congr hcompl.symm.QuotientMulEquiv.toEquiv.symm, hN, Nat.card_zpowers,
      Nat.card_zpowers, hx, hy, mul_comm]

section SemidirectSimp
variable {m : ℕ} [NeZero m] {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
  (x y : G) (hN : N = Subgroup.zpowers x) (hx : orderOf x = m) (hy : orderOf y = 4)
  (hcompl : N.IsComplement' (Subgroup.zpowers y)) (hconj : y⁻¹ * x * y = x⁻¹)
@[simp, grind =] theorem mulEquivOfSemidirect_apply (g : ExtendedDihedralGroup m) :
    mulEquivOfSemidirect x y hN hx hy hcompl hconj g =
      liftHom x y (hx ▸ pow_orderOf_eq_one x) (hy ▸ pow_orderOf_eq_one y) hconj g :=
  MulEquiv.ofBijective_apply _ _ g

@[grind =] theorem mulEquivOfSemidirect_a :
    mulEquivOfSemidirect x y hN hx hy hcompl hconj (a m) = x := by simp

@[grind =] theorem mulEquivOfSemidirect_b :
    mulEquivOfSemidirect x y hN hx hy hcompl hconj (b m) = y := by simp
end SemidirectSimp
end Recognition
end ExtendedDihedralGroup

namespace DihedralGroup
/-- **Semidirect recognition isomorphism for `DihedralGroup m`**: a finite group `G`
decomposing as a semidirect product of a normal cyclic subgroup `N = ⟨x⟩` of order `m` and a
complementary subgroup `⟨y⟩` of order `2` with `y⁻¹ * x * y = x⁻¹` is isomorphic to
`DihedralGroup m`. -/
noncomputable def mulEquivOfSemidirect {m : ℕ} {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (x y : G) (hN : N = Subgroup.zpowers x)
    (hx : orderOf x = m) (hy : orderOf y = 2)
    (hcompl : N.IsComplement' (Subgroup.zpowers y)) (hconj : y⁻¹ * x * y = x⁻¹) :
    DihedralGroup m ≃* G := by
  have hy2 : y * y = 1 := by rw [← sq, ← hy, pow_orderOf_eq_one]
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
  have hy1 : y ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hy; exact absurd hy (by decide)
  have hyx2 : (y * x) * (y * x) = 1 := by
    calc (y * x) * (y * x) = (y⁻¹ * x * y) * x := by rw [hy_inv]; group
      _ = x⁻¹ * x := by rw [hconj]
      _ = 1 := inv_mul_cancel x
  have hyx1 : y * x ≠ 1 := fun h1 ↦ by
    have hyN : y ∈ N := by
      rw [eq_inv_of_mul_eq_one_left h1, hN]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x)
    exact hy1 (Subgroup.disjoint_def.mp hcompl.disjoint hyN (Subgroup.mem_zpowers y))
  have hprod : y * (y * x) = x := by rw [← mul_assoc, hy2, one_mul]
  refine MulEquiv.ofBijective
    (TauCeti.dihedralHom (n := m) hy2 hyx2 (by rw [hprod, ← hx]; exact pow_orderOf_eq_one x))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · exact TauCeti.dihedralHom_injective hy2 hyx2 hy1 hyx1 (by rw [hprod, hx])
  · rw [DihedralGroup.nat_card, ← N.card_mul_index, Subgroup.index_eq_card,
      ← Nat.card_congr hcompl.symm.QuotientMulEquiv.toEquiv.symm, hN, Nat.card_zpowers,
      Nat.card_zpowers, hx, hy, mul_comm]

section DihedralSemidirectSimp
variable {m : ℕ} {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
  (x y : G) (hN : N = Subgroup.zpowers x) (hx : orderOf x = m) (hy : orderOf y = 2)
  (hcompl : N.IsComplement' (Subgroup.zpowers y)) (hconj : y⁻¹ * x * y = x⁻¹)
@[simp, grind =] theorem mulEquivOfSemidirect_r (i : ZMod m) :
    mulEquivOfSemidirect x y hN hx hy hcompl hconj (r i) = x ^ (ZMod.cast i : ℤ) := by
  change TauCeti.dihedralHom _ _ _ (r i) = _
  rw [TauCeti.dihedralHom_r,
    show y * (y * x) = x by rw [← mul_assoc, ← sq, ← hy, pow_orderOf_eq_one, one_mul]]

@[simp, grind =] theorem mulEquivOfSemidirect_sr (i : ZMod m) :
    mulEquivOfSemidirect x y hN hx hy hcompl hconj (sr i) = y * x ^ (ZMod.cast i : ℤ) := by
  change TauCeti.dihedralHom _ _ _ (sr i) = _
  rw [TauCeti.dihedralHom_sr,
    show y * (y * x) = x by rw [← mul_assoc, ← sq, ← hy, pow_orderOf_eq_one, one_mul]]
end DihedralSemidirectSimp
end DihedralGroup

namespace ExtendedDihedralGroup
/-- For odd `m`, the extended dihedral group `ExtendedDihedralGroup m` is isomorphic to the
dicyclic / generalized quaternion group `QuaternionGroup m`. -/
noncomputable def mulEquivQuaternionGroup {m : ℕ} (hm : Odd m) :
    ExtendedDihedralGroup m ≃* QuaternionGroup m := by
  have hm0 : m ≠ 0 := hm.pos.ne'; have : NeZero m := ⟨hm0⟩
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm0⟩
  let x : QuaternionGroup m := QuaternionGroup.a 2
  let y : QuaternionGroup m := QuaternionGroup.xa 0
  let N : Subgroup (QuaternionGroup m) := Subgroup.zpowers x
  have hxa_inv (j : ZMod (2 * m)) : (QuaternionGroup.xa j : QuaternionGroup m)⁻¹ =
      QuaternionGroup.xa ((m : ZMod (2 * m)) + j) := inv_eq_of_mul_eq_one_right (by
    rw [QuaternionGroup.xa_mul_xa,
      show (m : ZMod (2 * m)) + (m + j) - j = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring,
      ZMod.natCast_self, QuaternionGroup.a_zero])
  have hx : orderOf x = m := by
    dsimp only [x]; rw [QuaternionGroup.orderOf_a]
    by_cases hm1 : m = 1
    · subst hm1; decide
    · rw [ZMod.val_ofNat_of_lt (by omega : 2 < 2 * m), Nat.gcd_eq_right (dvd_mul_right 2 m),
        Nat.mul_div_cancel_left m two_pos]
  have hy : orderOf y = 4 := QuaternionGroup.orderOf_xa 0
  have hN_normal : N.Normal := ⟨fun n hn g ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [show g * x ^ k * g⁻¹ = (g * x * g⁻¹) ^ k from map_zpow (MulAut.conj g) x k]
    rcases g with j | j
    · have hcomm : QuaternionGroup.a j * x * (QuaternionGroup.a j)⁻¹ = x := by
        have hjinv : (QuaternionGroup.a j)⁻¹ = QuaternionGroup.a (-j) := inv_eq_of_mul_eq_one_right
          (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
        dsimp only [x]; rw [hjinv, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]; congr 1; ring
      rw [hcomm]; exact zpow_mem (Subgroup.mem_zpowers x) k
    · have hconj_xa : QuaternionGroup.xa j * x * (QuaternionGroup.xa j)⁻¹ = x⁻¹ := by
        dsimp only [x]; rw [hxa_inv, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [QuaternionGroup.a_mul_a, show ((m : ZMod (2 * m)) + ((m : ZMod (2 * m)) + j) -
            (j + 2)) + 2 = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring,
          ZMod.natCast_self, QuaternionGroup.a_zero]
      rw [hconj_xa, inv_zpow]; exact Subgroup.inv_mem _ (zpow_mem (Subgroup.mem_zpowers x) k)⟩
  have hcompl : N.IsComplement' (Subgroup.zpowers y) := Subgroup.isComplement'_of_coprime
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy, Nat.card_eq_fintype_card,
      QuaternionGroup.card, mul_comm])
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy]; exact hm.coprime_two_right.pow_right 2)
  have hconj : y⁻¹ * x * y = x⁻¹ := by
    dsimp only [x, y]; rw [hxa_inv, add_zero, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [QuaternionGroup.a_mul_a,
      show ((m : ZMod (2 * m)) + 0 - ((m : ZMod (2 * m)) + 2)) + 2 = 0 by ring,
      QuaternionGroup.a_zero]
  exact mulEquivOfSemidirect x y rfl hx hy hcompl hconj
end ExtendedDihedralGroup

/-! ### 2. Coprime Indecomposable Groups `Group.IsCoprimeIndecomposable` -/

namespace Group
/-- A group `G` is *coprime indecomposable* (`Group.IsCoprimeIndecomposable G`) if `G` is
nontrivial and admits no nontrivial internal direct-product decomposition `H ⊓ K = ⊥`, `H ⊔ K = ⊤`
with elementwise-commuting subgroups `H, K ≤ G` of coprime finite cardinalities. -/
def IsCoprimeIndecomposable (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧
    ∀ H K : Subgroup G, Nat.Coprime (Nat.card H) (Nat.card K) →
      (∀ h ∈ H, ∀ k ∈ K, Commute h k) → H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥

/-- Definitional expansion of `Group.IsCoprimeIndecomposable`. -/
theorem isCoprimeIndecomposable_def (G : Type*) [Group G] :
    IsCoprimeIndecomposable G =
      (Nontrivial G ∧
        ∀ H K : Subgroup G, Nat.Coprime (Nat.card H) (Nat.card K) →
          (∀ h ∈ H, ∀ k ∈ K, Commute h k) → H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥) := rfl

@[simp, grind =] theorem isCoprimeIndecomposable_iff (G : Type*) [Group G] :
    IsCoprimeIndecomposable G ↔
      Nontrivial G ∧
        ∀ H K : Subgroup G, Nat.Coprime (Nat.card H) (Nat.card K) →
          (∀ h ∈ H, ∀ k ∈ K, Commute h k) → H ⊓ K = ⊥ → H ⊔ K = ⊤ → H = ⊥ ∨ K = ⊥ := Iff.rfl

/-- Every coprime-indecomposable group is nontrivial. -/
theorem IsCoprimeIndecomposable.nontrivial {G : Type*} [Group G]
    (hG : IsCoprimeIndecomposable G) : Nontrivial G := hG.1
end Group

namespace MulEquiv
private lemma isCoprimeIndecomposable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : Group.IsCoprimeIndecomposable G) : Group.IsCoprimeIndecomposable H := by
  rcases hG with ⟨_, hind⟩; let oIso := e.comapSubgroup
  refine ⟨e.symm.toEquiv.nontrivial, fun M₁ M₂ hcop hcomm hinf hsup ↦ ?_⟩
  have hcard_comap (M : Subgroup H) : Nat.card (oIso M) = Nat.card M := Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by simp [oIso]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hcomm' : ∀ x ∈ oIso M₁, ∀ y ∈ oIso M₂, Commute x y := fun x hx y hy ↦ by
    rw [commute_iff_eq]; exact e.injective (by rw [map_mul, map_mul, (hcomm (e x) hx (e y) hy).eq])
  rcases hind (oIso M₁) (oIso M₂) (by rw [hcard_comap, hcard_comap]; exact hcop) hcomm'
      (by rw [← oIso.map_inf, hinf, oIso.map_bot])
      (by rw [← oIso.map_sup, hsup, oIso.map_top]) with h0 | h0
  · exact Or.inl (oIso.injective (h0.trans oIso.map_bot.symm))
  · exact Or.inr (oIso.injective (h0.trans oIso.map_bot.symm))

/-- Coprime indecomposability is invariant under multiplicative group isomorphisms. -/
theorem isCoprimeIndecomposable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCoprimeIndecomposable G ↔ Group.IsCoprimeIndecomposable H :=
  ⟨fun h ↦ isCoprimeIndecomposable_of_mulEquiv e h,
    fun h ↦ isCoprimeIndecomposable_of_mulEquiv e.symm h⟩
end MulEquiv

namespace Group
private lemma exists_mul_eq_of_commute {G : Type*} [Group G] {H K : Subgroup G}
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  rw [Subgroup.sup_eq_closure] at hx; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y (hyH | hyK)
    · exact ⟨y, hyH, 1, K.one_mem, mul_one y⟩
    · exact ⟨1, H.one_mem, y, hyK, one_mul y⟩
  · exact ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
  · rintro _ _ _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
    rw [mul_assoc, ← mul_assoc h₂ k₁ k₂, (hcomm h₂ hh₂ k₁ hk₁).eq]; simp only [mul_assoc]
  · rintro _ _ ⟨h, hh, k, hk, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [mul_inv_rev, (hcomm h hh k hk).inv_inv.eq]⟩

private noncomputable def prodMulEquivOfCommute {G : Type*} [Group G] {H K : Subgroup G}
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hinf : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤) :
    H × K ≃* G :=
  let φ : H × K →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun p q ↦ by
        dsimp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        rw [mul_assoc, ← mul_assoc q.1.1 p.2.1 q.2.1, (hcomm q.1.1 q.1.2 p.2.1 p.2.2).eq]
        simp only [mul_assoc] }
  MulEquiv.ofBijective φ
    ⟨(injective_iff_map_eq_one φ).mpr fun ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ heq ↦ by
      change h * k = 1 at heq
      have hmem : h ∈ H ⊓ K := ⟨hh, mul_eq_one_iff_eq_inv.mp heq ▸ K.inv_mem hk⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      exact Prod.ext (Subtype.ext hmem) (Subtype.ext (by simpa [hmem] using heq)),
    fun g ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ := exists_mul_eq_of_commute hcomm (hsup ▸ Subgroup.mem_top g)
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩⟩

/-- Proper-subgroup characterization of coprime indecomposability for finite groups. -/
theorem isCoprimeIndecomposable_iff_proper {G : Type*} [Group G] [Finite G] :
    IsCoprimeIndecomposable G ↔
      Nontrivial G ∧
        ¬ ∃ H K : Subgroup G, H < ⊤ ∧ K < ⊤ ∧ Nat.Coprime (Nat.card H) (Nat.card K) ∧
          (∀ h ∈ H, ∀ k ∈ K, Commute h k) ∧ H ⊔ K = ⊤ := by
  refine ⟨fun ⟨hnt, hind⟩ ↦ ⟨hnt, ?_⟩, fun ⟨hnt, hno⟩ ↦ ⟨hnt, ?_⟩⟩
  · rintro ⟨H, K, hH, hK, hcop, hcomm, hsup⟩
    have hinf : H ⊓ K = ⊥ := disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
    have hmul : Nat.card H * Nat.card K = Nat.card G := by
      have hc := Nat.card_congr (prodMulEquivOfCommute hcomm hinf hsup).toEquiv
      rwa [Nat.card_prod] at hc
    rcases hind H K hcop hcomm hinf hsup with rfl | rfl
    · have hlt : Nat.card K < Nat.card G := by
        rw [← K.card_mul_index]
        exact lt_mul_of_one_lt_right Nat.card_pos (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
          ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.index_eq_one.mp hK.ne⟩)
      rw [Subgroup.card_bot, one_mul] at hmul; omega
    · have hlt : Nat.card H < Nat.card G := by
        rw [← H.card_mul_index]
        exact lt_mul_of_one_lt_right Nat.card_pos (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
          ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.index_eq_one.mp hH.ne⟩)
      rw [Subgroup.card_bot, mul_one] at hmul; omega
  · intro H K hcop hcomm hinf hsup; by_contra! hne
    exact hno ⟨H, K,
      lt_top_iff_ne_top.mpr fun htop ↦ hne.2 (by rw [htop, top_inf_eq] at hinf; exact hinf),
      lt_top_iff_ne_top.mpr fun htop ↦ hne.1 (by rw [htop, inf_top_eq] at hinf; exact hinf),
      hcop, hcomm, hsup⟩

private lemma card_comap_prod_left {G A B : Type u} [Group G] [Group A] [Group B]
    (e : G ≃* A × B) :
    Nat.card ((MonoidHom.inl A B).range.comap e.toMonoidHom) = Nat.card A := Nat.card_congr
  { toFun := fun x ↦ (e x.1).1, invFun := fun a ↦ ⟨e.symm (a, 1), a, (e.apply_symm_apply _).symm⟩
    left_inv := fun ⟨x, a, ha⟩ ↦ Subtype.ext <| e.injective (by
      change e (e.symm ((e x).1, 1)) = e x; rw [e.apply_symm_apply]
      change (a, 1) = e x at ha; rw [← ha])
    right_inv := fun _ ↦ by simp }

private lemma card_comap_prod_right {G A B : Type u} [Group G] [Group A] [Group B]
    (e : G ≃* A × B) :
    Nat.card ((MonoidHom.inr A B).range.comap e.toMonoidHom) = Nat.card B := Nat.card_congr
  { toFun := fun x ↦ (e x.1).2, invFun := fun b ↦ ⟨e.symm (1, b), b, (e.apply_symm_apply _).symm⟩
    left_inv := fun ⟨x, b, hb⟩ ↦ Subtype.ext <| e.injective (by
      change e (e.symm (1, (e x).2)) = e x; rw [e.apply_symm_apply]
      change (1, b) = e x at hb; rw [← hb])
    right_inv := fun _ ↦ by simp }

/-- External direct-product characterization of coprime indecomposability for finite groups. -/
theorem isCoprimeIndecomposable_iff_forall_mulEquiv_prod {G : Type u} [Group G] [Finite G] :
    IsCoprimeIndecomposable G ↔
      Nontrivial G ∧
        ∀ (A B : Type u) [Group A] [Group B] [Finite A] [Finite B],
          Nat.Coprime (Nat.card A) (Nat.card B) →
            Nonempty (G ≃* A × B) → Subsingleton A ∨ Subsingleton B := by
  refine ⟨fun ⟨hnt, hind⟩ ↦ ⟨hnt, fun A B _ _ _ _ hcop ⟨e⟩ ↦ ?_⟩,
    fun ⟨hnt, hprod⟩ ↦ ⟨hnt, fun H K hcop hcomm hinf hsup ↦ ?_⟩⟩
  · let H : Subgroup G := (MonoidHom.inl A B).range.comap e.toMonoidHom
    let K : Subgroup G := (MonoidHom.inr A B).range.comap e.toMonoidHom
    have hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := fun h ⟨a, ha⟩ k ⟨b, hb⟩ ↦ by
      rw [commute_iff_eq]; apply e.injective
      have ha' : e h = (a, 1) := ha.symm; have hb' : e k = (1, b) := hb.symm
      rw [map_mul, map_mul, ha', hb']; ext <;> simp
    have hinf : H ⊓ K = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rw [Subgroup.mem_bot]; apply e.injective
      exact (Prod.ext (by simpa using congrArg Prod.fst hb.symm)
        (by simpa using congrArg Prod.snd ha.symm)).trans (map_one e).symm
    have hsup : H ⊔ K = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x = e.symm (MonoidHom.inl A B (e x).1) * e.symm (MonoidHom.inr A B (e x).2) := by
        rw [← map_mul]; apply e.injective; rw [e.apply_symm_apply]; ext <;> simp
      rw [hx]; exact Subgroup.mul_mem_sup ⟨(e x).1, (e.apply_symm_apply _).symm⟩
        ⟨(e x).2, (e.apply_symm_apply _).symm⟩
    rcases hind H K (by rw [card_comap_prod_left e, card_comap_prod_right e]; exact hcop)
        hcomm hinf hsup with hH | hK
    · left; refine ⟨fun a₁ a₂ ↦ ?_⟩
      have hmem : ∀ a : A, e.symm (a, 1) = 1 := fun a ↦
        Subgroup.mem_bot.mp (hH ▸ (⟨a, (e.apply_symm_apply _).symm⟩ : e.symm (a, 1) ∈ H))
      exact congrArg Prod.fst (e.symm.injective ((hmem a₁).trans (hmem a₂).symm))
    · right; refine ⟨fun b₁ b₂ ↦ ?_⟩
      have hmem : ∀ b : B, e.symm (1, b) = 1 := fun b ↦
        Subgroup.mem_bot.mp (hK ▸ (⟨b, (e.apply_symm_apply _).symm⟩ : e.symm (1, b) ∈ K))
      exact congrArg Prod.snd (e.symm.injective ((hmem b₁).trans (hmem b₂).symm))
  · rcases hprod H K hcop ⟨(prodMulEquivOfCommute hcomm hinf hsup).symm⟩ with hH | hK
    · exact Or.inl (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1)))
    · exact Or.inr (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)))

/-- Every nontrivial finite `p`-group (`p` prime) is coprime indecomposable. -/
theorem isCoprimeIndecomposable_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    [Finite G] [Nontrivial G] (hP : IsPGroup p G) : IsCoprimeIndecomposable G := by
  have : Fact p.Prime := ⟨hp⟩; refine ⟨inferInstance, fun H K hcop _ _ _ ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hP.to_subgroup H)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hP.to_subgroup K)
  rw [ha, hb] at hcop
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · exact Or.inl (Subgroup.card_eq_one.mp (by simpa using ha))
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · exact Or.inr (Subgroup.card_eq_one.mp (by simpa using hb))
    · exact False.elim (hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p ha_pos.ne')
        (dvd_pow_self p hb_pos.ne')))
end Group

namespace DihedralGroup
private lemma eq_bot_of_even_card_left {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    {H K : Subgroup (DihedralGroup m)} (hcop : Nat.Coprime (Nat.card H) (Nat.card K))
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (heven : 2 ∣ Nat.card H) : K = ⊥ := by
  have : NeZero m := ⟨by omega⟩
  have hnot2K : ¬ 2 ∣ Nat.card K := fun h2K ↦
    Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd heven h2K)
  obtain ⟨h, hh_ord⟩ := exists_prime_orderOf_dvd_card' 2 heven
  have hh_sr : ∃ j : ZMod m, h.1 = sr j := by
    rcases h1 : h.1 with j | j
    · exfalso; have hpow : (h : DihedralGroup m) ^ m = 1 := by
        rw [h1, r_pow, ZMod.natCast_self, mul_zero, r_zero]
      exact hodd.not_two_dvd_nat
        (by rw [← hh_ord, ← Subgroup.orderOf_coe h]; exact orderOf_dvd_of_pow_eq_one hpow)
    · exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := hh_sr; rw [Subgroup.eq_bot_iff_forall]; intro k hk
  have hk_r : ∃ i : ZMod m, k = r i := by
    rcases k with i | i
    · exact ⟨i, rfl⟩
    · exfalso; have hdvd : 2 ∣ Nat.card K := by
        rw [← (by rw [Subgroup.orderOf_mk, orderOf_sr] : orderOf (⟨sr i, hk⟩ : K) = 2)]
        exact orderOf_dvd_natCard (⟨sr i, hk⟩ : K)
      exact hnot2K hdvd
  obtain ⟨i, rfl⟩ := hk_r
  have hsr_comm : sr j * r i = r i * sr j := by rw [← hj]; exact (hcomm h.1 h.2 (r i) hk).eq
  have hcenter : r i ∈ Subgroup.center (DihedralGroup m) := by
    rw [Subgroup.mem_center_iff]; rintro (t | t)
    · rw [r_mul_r, r_mul_r, add_comm]
    · have hsr_t : sr t = sr j * r (t - j) := by rw [sr_mul_r, add_sub_cancel]
      rw [hsr_t, mul_assoc, r_mul_r, add_comm (t - j) i, ← r_mul_r, ← mul_assoc, hsr_comm,
        mul_assoc]
  rw [DihedralGroup.center_eq_bot_of_odd_ne_one hodd hm.ne', Subgroup.mem_bot] at hcenter
  exact hcenter

/-- For every odd `m > 1`, `DihedralGroup m` is coprime indecomposable. -/
theorem isCoprimeIndecomposable {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    Group.IsCoprimeIndecomposable (DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩; refine ⟨inferInstance, fun H K hcop hcomm hinf hsup ↦ ?_⟩
  have heq : Nat.card H * Nat.card K = 2 * m := by
    have hmul := Nat.card_congr (Group.prodMulEquivOfCommute hcomm hinf hsup).toEquiv
    rwa [Nat.card_prod, DihedralGroup.nat_card] at hmul
  rcases Nat.prime_two.dvd_mul.mp ⟨m, heq⟩ with h2H | h2K
  · exact Or.inr (eq_bot_of_even_card_left hm hodd hcop hcomm h2H)
  · exact Or.inl (eq_bot_of_even_card_left hm hodd hcop.symm
      (fun k hk h hh ↦ (hcomm h hh k hk).symm) h2K)
end DihedralGroup

namespace ExtendedDihedralGroup
private lemma eq_bot_of_odd_card_right {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    {H K : Subgroup (ExtendedDihedralGroup m)}
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K))
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hinf : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤)
    (hoddK : ¬ 2 ∣ Nat.card K) : K = ⊥ := by
  have : NeZero m := ⟨by omega⟩; let q := toDihedralHom m
  have hdisj : Disjoint K q.ker := by
    apply Subgroup.disjoint_of_coprime_natCard; rw [ker_toDihedralHom, natCard_centerTwoSubgroup]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hoddK).symm
  have hcop' : Nat.Coprime (Nat.card (H.map q)) (Nat.card (K.map q)) :=
    (hcop.coprime_dvd_left (H.card_map_dvd q)).coprime_dvd_right (K.card_map_dvd q)
  have hcomm' : ∀ x ∈ H.map q, ∀ y ∈ K.map q, Commute x y := by
    rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩; exact (hcomm h hh k hk).map q
  have hinf' : H.map q ⊓ K.map q = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop')
  have hsup' : H.map q ⊔ K.map q = ⊤ := by
    rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective q (toDihedralHom_surjective m)]
  rcases (DihedralGroup.isCoprimeIndecomposable hm hodd).2 (H.map q) (K.map q)
      hcop' hcomm' hinf' hsup' with hH0 | hK0
  · exfalso
    have hH_le : H ≤ centerTwoSubgroup m := by
      rw [← ker_toDihedralHom]; intro h hh; change q h = 1
      rw [← Subgroup.mem_bot, ← hH0]; exact Subgroup.mem_map_of_mem q hh
    have hH_dvd_two : Nat.card H ∣ 2 := by
      rw [← natCard_centerTwoSubgroup m]; exact Subgroup.card_dvd_of_le hH_le
    have hmul : Nat.card H * Nat.card K = 4 * m := by
      have hcard := Nat.card_congr (Group.prodMulEquivOfCommute hcomm hinf hsup).toEquiv
      rwa [Nat.card_prod, nat_card] at hcard
    have hcop4 : Nat.Coprime 4 (Nat.card K) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hoddK).pow_left 2
    exact absurd (hcop4.dvd_of_dvd_mul_right ⟨m, hmul⟩ |>.trans hH_dvd_two) (by decide)
  · rw [Subgroup.eq_bot_iff_forall]; intro k hk
    have hker : k ∈ q.ker := by
      change q k = 1; rw [← Subgroup.mem_bot, ← hK0]; exact Subgroup.mem_map_of_mem q hk
    exact Subgroup.disjoint_def.mp hdisj hk hker

/-- For every odd `m > 1`, `ExtendedDihedralGroup m` is coprime indecomposable. -/
theorem isCoprimeIndecomposable {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    Group.IsCoprimeIndecomposable (ExtendedDihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩; refine ⟨inferInstance, fun H K hcop hcomm hinf hsup ↦ ?_⟩
  have heq : Nat.card H * Nat.card K = 4 * m := by
    have hmul := Nat.card_congr (Group.prodMulEquivOfCommute hcomm hinf hsup).toEquiv
    rwa [Nat.card_prod, nat_card] at hmul
  rcases Nat.prime_two.dvd_mul.mp ⟨2 * m, by rw [heq]; ring⟩ with h2H | h2K
  · exact Or.inr (eq_bot_of_odd_card_right hm hodd hcop hcomm hinf hsup
      (fun h ↦ Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2H h)))
  · exact Or.inl (eq_bot_of_odd_card_right hm hodd hcop.symm
      (fun k hk h hh ↦ (hcomm h hh k hk).symm) (inf_comm H K ▸ hinf) (sup_comm H K ▸ hsup)
      (fun h ↦ Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h h2K)))
end ExtendedDihedralGroup

namespace Group
private lemma isMulCommutative_of_card_three {A : Type*} [Group A] (hA : Nat.card A = 3) :
    IsMulCommutative A := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega); have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (@isCyclic_of_prime_card A _ 3 _ hA).isMulCommutative

private lemma isMulCommutative_of_card_four {B : Type*} [Group B] (hB : Nat.card B = 4) :
    IsMulCommutative B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hB]; decide)

private lemma coprime_mul_eq_twelve {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) (hmul : a * b = 12) : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  by_cases h2a : 2 ∣ a
  · have hnot2b : ¬ 2 ∣ b := fun h2b ↦ Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2a h2b)
    have hcop4b : Nat.Coprime 4 b := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2b).pow_left 2
    obtain ⟨k, rfl⟩ := hcop4b.dvd_of_dvd_mul_right (by rw [hmul]; decide)
    have hk : k = 1 := by nlinarith
    subst hk; exact Or.inr ⟨rfl, by omega⟩
  · have hcop4a : Nat.Coprime 4 a := (Nat.prime_two.coprime_iff_not_dvd.mpr h2a).pow_left 2
    have ha3 : a ∣ 3 := hcop4a.symm.dvd_of_dvd_mul_left
      (by rw [show 4 * 3 = 12 by rfl, ← hmul]; exact ⟨b, rfl⟩)
    have ha3' : a = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha3 |>.resolve_left (by omega)
    exact Or.inl ⟨ha3', by rw [ha3'] at hmul; omega⟩

/-- The alternating group `alternatingGroup (Fin 4)` of order `12` is coprime indecomposable. -/
theorem isCoprimeIndecomposable_alternatingGroup_fin_four :
    IsCoprimeIndecomposable (alternatingGroup (Fin 4)) := by
  refine ⟨inferInstance, fun H K hcop hcomm hinf hsup ↦ ?_⟩
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  let e := prodMulEquivOfCommute hcomm hinf hsup
  have hmul : Nat.card H * Nat.card K = 12 := by
    have hc := Nat.card_congr e.toEquiv; rwa [Nat.card_prod, hcardA4] at hc
  by_contra! hne
  have hcomm_prod : IsMulCommutative (H × K) := by
    rcases coprime_mul_eq_twelve ((Subgroup.one_lt_card_iff_ne_bot H).mpr hne.1)
        ((Subgroup.one_lt_card_iff_ne_bot K).mpr hne.2) hcop hmul with ⟨h3, h4⟩ | ⟨h4, h3⟩
    · have : IsMulCommutative H := isMulCommutative_of_card_three h3
      have : IsMulCommutative K := isMulCommutative_of_card_four h4; infer_instance
    · have : IsMulCommutative H := isMulCommutative_of_card_four h4
      have : IsMulCommutative K := isMulCommutative_of_card_three h3; infer_instance
  have hcomm_A4 : IsMulCommutative (alternatingGroup (Fin 4)) := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hcomm_prod.is_comm.comm a b]⟩⟩
  have hle3 : Nat.card (Fin 4) ≤ 3 :=
    alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm_A4
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle3; omega

/-- A finite nilpotent group whose order has at least two distinct prime divisors is not coprime
indecomposable. -/
theorem not_isCoprimeIndecomposable_of_isNilpotent_of_two_le_card_primeFactors
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (hcard : 2 ≤ (Nat.card G).primeFactors.card) : ¬ IsCoprimeIndecomposable G := by
  intro hG; let ps := (Nat.card G).primeFactors
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  have hp₁' : Fact p₁.Prime := ⟨Nat.prime_of_mem_primeFactors hp₁⟩
  have hp₂' : Fact p₂.Prime := ⟨Nat.prime_of_mem_primeFactors hp₂⟩
  have : ∀ p : ps, Fact p.1.Prime := fun p ↦ ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let eSylow : (∀ p : ps, ∀ P : Sylow p.1 G, P) ≃* G :=
    Sylow.directProductOfNormal (G := G) (fun P ↦ inferInstance)
  let qps := { q : ps // q ≠ ⟨p₁, hp₁⟩ }
  let A := ∀ P : Sylow p₁ G, P; let B := ∀ q : qps, ∀ P : Sylow q.1.1 G, P
  let e_split : G ≃* A × B := eSylow.symm.trans
    { toFun := fun f ↦ (f ⟨p₁, hp₁⟩, fun q ↦ f q.1)
      invFun := fun ab p ↦ if hp : p = ⟨p₁, hp₁⟩ then hp ▸ ab.1 else ab.2 ⟨p, hp⟩
      left_inv := fun f ↦ funext fun p ↦ by
        by_cases hp : p = ⟨p₁, hp₁⟩
        · subst hp; simp
        · simp [hp]
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by simp) (funext fun ⟨q, hq⟩ ↦ by simp [hq])
      map_mul' := fun _ _ ↦ rfl }
  have hcard_sylow : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (∀ P : Sylow p G, P) = p ^ (Nat.card G).factorization p := fun p _ ↦ by
    let P₀ : Sylow p G := default
    have : Unique (Sylow p G) := Sylow.unique_of_normal P₀ inferInstance
    let eP : (∀ P : Sylow p G, P) ≃ P₀ :=
      { toFun := fun f ↦ f P₀, invFun := fun x Q ↦ Subsingleton.elim P₀ Q ▸ x
        left_inv := fun f ↦ funext fun Q ↦ by cases Subsingleton.elim P₀ Q; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eP]; exact Sylow.card_eq_multiplicity P₀
  have hcardA : Nat.card A = p₁ ^ (Nat.card G).factorization p₁ := hcard_sylow p₁
  have hcardB : Nat.card B = ∏ q : qps, q.1.1 ^ (Nat.card G).factorization q.1.1 := by
    rw [Nat.card_pi]; exact Finset.prod_congr rfl fun q _ ↦ hcard_sylow q.1.1
  have hcop : Nat.Coprime (Nat.card A) (Nat.card B) := by
    rw [hcardA, hcardB]; refine Nat.Coprime.prod_right fun q _ ↦ ((Nat.coprime_primes hp₁'.out
      (Nat.prime_of_mem_primeFactors q.1.2)).mpr (fun h ↦ q.2 (Subtype.ext h.symm))).pow _ _
  have hA_nt : 1 < Nat.card A := by
    rw [hcardA]; exact one_lt_pow₀ hp₁'.out.one_lt ((hp₁'.out.factorization_pos_of_dvd
      Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hp₁)).ne')
  have hB_nt : 1 < Nat.card B := by
    have hdvd : p₂ ^ (Nat.card G).factorization p₂ ∣ Nat.card B := by
      rw [hcardB]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨⟨p₂, hp₂⟩,
        fun h ↦ hpne (congrArg Subtype.val h).symm⟩ : qps))
    exact lt_of_lt_of_le (one_lt_pow₀ hp₂'.out.one_lt ((hp₂'.out.factorization_pos_of_dvd
      Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hp₂)).ne')) (Nat.le_of_dvd Nat.card_pos hdvd)
  rcases (isCoprimeIndecomposable_iff_forall_mulEquiv_prod.mp hG).2 A B hcop ⟨e_split⟩ with
    hA | hB
  · exact absurd (Nat.card_unique (α := A)) (by omega)
  · exact absurd (Nat.card_unique (α := B)) (by omega)

private lemma isNilpotent_of_card_primeFactors_eq_one {G : Type*} [Group G] [Finite G]
    (hcard : (Nat.card G).primeFactors.card = 1) : Group.IsNilpotent G := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
  have : Fact p.Prime := ⟨hp_prime⟩
  exact (isPGroup_iff_primeFactors_card_subset hp_prime.ne_zero |>.mpr
    (hp ▸ Finset.singleton_subset_iff.mpr hp_prime.mem_primeFactors_self)).isNilpotent

/-- For a finite group `G` whose order has exactly two distinct prime divisors, `G` is coprime
indecomposable if and only if `G` is not nilpotent. -/
theorem isCoprimeIndecomposable_iff_not_isNilpotent_of_card_primeFactors_eq_two
    {G : Type*} [Group G] [Finite G] (hcard : (Nat.card G).primeFactors.card = 2) :
    IsCoprimeIndecomposable G ↔ ¬ Group.IsNilpotent G := by
  refine ⟨fun hG _ ↦
    not_isCoprimeIndecomposable_of_isNilpotent_of_two_le_card_primeFactors (by omega) hG, ?_⟩
  contrapose; intro hnot_ci
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial]; by_contra! hle
    have h1 : Nat.card G = 1 := Nat.le_antisymm hle Nat.card_pos
    rw [h1, Nat.primeFactors_one, Finset.card_empty] at hcard; omega
  rw [isCoprimeIndecomposable_iff] at hnot_ci; push Not at hnot_ci
  obtain ⟨H, K, hcop, hcomm, hinf, hsup, hH_ne, hK_ne⟩ := hnot_ci hnt
  let e := prodMulEquivOfCommute hcomm hinf hsup
  have hmul : Nat.card H * Nat.card K = Nat.card G := by
    have hc := Nat.card_congr e.toEquiv; rwa [Nat.card_prod] at hc
  have hsum : (Nat.card H).primeFactors.card + (Nat.card K).primeFactors.card = 2 := by
    rw [← Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      ← Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne', hmul, hcard]
  have hH_gt : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_ne
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne
  have hH_pos : 1 ≤ (Nat.card H).primeFactors.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt Nat.primeFactors_eq_empty.mp (by omega)))
  have hK_pos : 1 ≤ (Nat.card K).primeFactors.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt Nat.primeFactors_eq_empty.mp (by omega)))
  have : Group.IsNilpotent H := isNilpotent_of_card_primeFactors_eq_one (by omega)
  have : Group.IsNilpotent K := isNilpotent_of_card_primeFactors_eq_one (by omega)
  exact Group.nilpotent_of_mulEquiv e

private lemma exists_mulEquiv_pi_isCoprimeIndecomposable_aux :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      ∃ (k : ℕ) (F : Fin k → Type u) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i)),
        (∀ i, IsCoprimeIndecomposable (F i)) ∧
        Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))) ∧
        Nonempty (G ≃* ∀ i, F i) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · let F0 : Fin 0 → Type u := Fin.elim0
      let instG0 : ∀ i, Group (F0 i) := fun i ↦ i.elim0
      let instFin0 : ∀ i, Finite (F0 i) := fun i ↦ i.elim0
      refine ⟨0, F0, instG0, instFin0, fun i ↦ i.elim0, fun i ↦ i.elim0, ⟨?_⟩⟩
      exact
        { toFun := fun _ i ↦ i.elim0, invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ funext fun i ↦ i.elim0
          map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0 }
    · by_cases hci : IsCoprimeIndecomposable G
      · refine ⟨1, fun _ ↦ G, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ hci,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
          ⟨(MulEquiv.piUnique (fun _ : Fin 1 ↦ G)).symm⟩⟩
      · have hno := isCoprimeIndecomposable_iff_proper.not.mp hci; rw [not_and_or] at hno
        obtain ⟨H, K, hH_lt, hK_lt, hcop, hcomm, hsup⟩ :=
          not_not.mp (hno.resolve_left (not_not.mpr hnt))
        have hinf : H ⊓ K = ⊥ := disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
        have hH_ne : H ≠ ⊥ := fun hbot ↦ by rw [hbot, bot_sup_eq] at hsup; exact hK_lt.ne hsup
        have hK_ne : K ≠ ⊥ := fun hbot ↦ by rw [hbot, sup_bot_eq] at hsup; exact hH_lt.ne hsup
        let e₀ : G ≃* H × K := (prodMulEquivOfCommute hcomm hinf hsup).symm
        have hmul : Nat.card H * Nat.card K = n := by
          have hc := Nat.card_congr e₀.symm.toEquiv; rwa [Nat.card_prod, hn] at hc
        have hH_gt : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_ne
        have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne
        obtain ⟨k₁, F₁, hG₁, hFin₁, hci₁, hpair₁, ⟨e₁⟩⟩ := ih (Nat.card H) (by nlinarith) H rfl
        obtain ⟨k₂, F₂, hG₂, hFin₂, hci₂, hpair₂, ⟨e₂⟩⟩ := ih (Nat.card K) (by nlinarith) K rfl
        let eSum : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
        let F : Fin (k₁ + k₂) → Type u := fun idx ↦ Sum.elim F₁ F₂ (eSum idx)
        have hdvd₁ : ∀ a : Fin k₁, Nat.card (F₁ a) ∣ Nat.card H := fun a ↦ by
          rw [Nat.card_congr e₁.toEquiv, Nat.card_pi]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
        have hdvd₂ : ∀ b : Fin k₂, Nat.card (F₂ b) ∣ Nat.card K := fun b ↦ by
          rw [Nat.card_congr e₂.toEquiv, Nat.card_pi]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
        have hpair : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))) := by
          intro i j hij
          change Nat.Coprime (Nat.card (Sum.elim F₁ F₂ (eSum i)))
            (Nat.card (Sum.elim F₁ F₂ (eSum j)))
          generalize hs₁ : eSum i = s₁; generalize hs₂ : eSum j = s₂
          rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
          · exact hpair₁ fun h ↦
              hij (eSum.injective (hs₁.trans (congrArg Sum.inl h) |>.trans hs₂.symm))
          · exact (hcop.coprime_dvd_left (hdvd₁ a₁)).coprime_dvd_right (hdvd₂ b₂)
          · exact (hcop.symm.coprime_dvd_left (hdvd₂ b₁)).coprime_dvd_right (hdvd₁ a₂)
          · exact hpair₂ fun h ↦
              hij (eSum.injective (hs₁.trans (congrArg Sum.inr h) |>.trans hs₂.symm))
        let instG_sum : ∀ s : Fin k₁ ⊕ Fin k₂, Group (Sum.elim F₁ F₂ s) := Sum.rec hG₁ hG₂
        let instFin_sum : ∀ s : Fin k₁ ⊕ Fin k₂, Finite (Sum.elim F₁ F₂ s) :=
          Sum.rec hFin₁ hFin₂
        let hci_sum : ∀ s : Fin k₁ ⊕ Fin k₂, IsCoprimeIndecomposable (Sum.elim F₁ F₂ s) :=
          Sum.rec hci₁ hci₂
        let e_prod_sum : (∀ i, F₁ i) × (∀ j, F₂ j) ≃* ∀ s : Fin k₁ ⊕ Fin k₂, Sum.elim F₁ F₂ s :=
          { toFun := fun p s ↦ match s with | .inl i => p.1 i | .inr j => p.2 j
            invFun := fun f ↦ (fun i ↦ f (.inl i), fun j ↦ f (.inr j))
            left_inv := fun _ ↦ rfl, right_inv := fun f ↦ funext fun s ↦ by cases s <;> rfl
            map_mul' := fun p q ↦ funext fun s ↦ by cases s <;> rfl }
        let e_sum_fin : (∀ s : Fin k₁ ⊕ Fin k₂, Sum.elim F₁ F₂ s) ≃* ∀ idx, F idx :=
          { Equiv.piCongrLeft' (Sum.elim F₁ F₂) finSumFinEquiv with map_mul' := fun _ _ ↦ rfl }
        exact ⟨k₁ + k₂, F, fun idx ↦ instG_sum (eSum idx), fun idx ↦ instFin_sum (eSum idx),
          fun idx ↦ hci_sum (eSum idx), hpair,
          ⟨e₀.trans ((e₁.prodCongr e₂).trans (e_prod_sum.trans e_sum_fin))⟩⟩

/-- **Finite coprime-indecomposable factorization**: every finite group `G : Type u` is
isomorphic to a finite direct product of pairwise-coprime-order coprime-indecomposable groups in
`Type u` (allowing `k = 0` for the trivial group). -/
theorem exists_mulEquiv_pi_isCoprimeIndecomposable (G : Type u) [Group G] [Finite G] :
    ∃ (k : ℕ) (F : Fin k → Type u) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i)),
      (∀ i, IsCoprimeIndecomposable (F i)) ∧
      Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))) ∧
      Nonempty (G ≃* ∀ i, F i) :=
  exists_mulEquiv_pi_isCoprimeIndecomposable_aux (Nat.card G) G rfl

end Group

section Witnesses

/-- Nontrivial positive witness: `ExtendedDihedralGroup 3` (order `12`) is coprime
indecomposable. -/
theorem ExtendedDihedralGroup.isCoprimeIndecomposable_three :
    Group.IsCoprimeIndecomposable (ExtendedDihedralGroup 3) :=
  ExtendedDihedralGroup.isCoprimeIndecomposable (by decide) ⟨1, rfl⟩

/-- Nontrivial negative witness: `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)` is not
coprime indecomposable (it is nilpotent of order `6 = 2 * 3`). -/
theorem Group.not_isCoprimeIndecomposable_zmod_two_prod_three :
    ¬ Group.IsCoprimeIndecomposable (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) := by
  refine Group.not_isCoprimeIndecomposable_of_isNilpotent_of_two_le_card_primeFactors ?_
  have hc : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) = 6 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
  rw [hc]
  have h2 : 2 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  exact Finset.one_lt_card.mpr ⟨2, h2, 3, h3, by decide⟩

end Witnesses
