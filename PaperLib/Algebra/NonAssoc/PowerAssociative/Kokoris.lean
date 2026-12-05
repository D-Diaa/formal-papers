module

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic

/-!
# Kokoris Sharpness Counterexamples in Characteristics `2`, `3`, and `5`

Explicit finite-dimensional commutative nonassociative algebras demonstrating that each of the three
prime invertibility hypotheses (`2`, `3`, and `5`) in Albert's fourth-power theorem is independently
indispensable, together with a non-vacuity separation witness failing third-power associativity:

1. `KokorisCharTwo`: `3`-dimensional commutative `ZMod 2`-algebra on `Fin 3 → ZMod 2` in which `3`
   and `5` are invertible and `IsFourthPowerAssociative` holds, yet
   `e₁^{⟨2⟩} * e₁^{⟨3⟩} ≠ e₁^{⟨5⟩}`.
2. `KokorisCharThree`: `5`-dimensional commutative `ZMod 3`-algebra on `Fin 5 → ZMod 3` in which `2`
   and `5` are invertible and `IsFourthPowerAssociative` holds, yet
   `e₁^{⟨2⟩} * e₁^{⟨3⟩} ≠ e₁^{⟨5⟩}`.
3. `KokorisCharFive`: `6`-dimensional commutative `ZMod 5`-algebra on `Fin 6 → ZMod 5` in which `2`
   and `3` are invertible and `IsFourthPowerAssociative` holds, yet
   `e₁^{⟨2⟩} * e₁^{⟨4⟩} ≠ e₁^{⟨6⟩}`.
4. `not_isThirdPowerAssociative_nonAltRing_int`, `not_isFourthPowerAssociative_nonAltRing_int`,
   and `exists_commRing_isThirdPowerAssociative_not_isFourthPowerAssociative`: non-vacuity
   separation witnesses showing that a nontrivial nonassociative ring can fail
   `IsThirdPowerAssociative` (and hence `IsFourthPowerAssociative`), and that a nontrivial
   commutative third-power associative ring can still fail `IsFourthPowerAssociative`.

## Main declarations

- `KokorisCharTwo`, `KokorisCharTwo.instIsFourthPowerAssociative`,
  `KokorisCharTwo.invertible_three_and_five`, `KokorisCharTwo.not_isPowerAssociative`
- `KokorisCharThree`, `KokorisCharThree.instIsFourthPowerAssociative`,
  `KokorisCharThree.invertible_two_and_five`, `KokorisCharThree.not_isPowerAssociative`
- `KokorisCharFive`, `KokorisCharFive.instIsFourthPowerAssociative`,
  `KokorisCharFive.invertible_two_and_three`, `KokorisCharFive.not_isPowerAssociative`
- `not_isThirdPowerAssociative_nonAltRing_int`, `not_isFourthPowerAssociative_nonAltRing_int`,
  `exists_commRing_isThirdPowerAssociative_not_isFourthPowerAssociative`
-/

public section

/-! ### Kokoris prime sharpness counterexamples in characteristics `2`, `3`, and `5` -/

section KokorisSharpness

/-- **Kokoris characteristic-`2` counterexample**: `3`-dimensional commutative `ZMod 2`-algebra on
`Fin 3 → ZMod 2` (with `0`-indexed basis `e₀, e₁, e₂`) in which `3` and `5` are invertible and
`IsFourthPowerAssociative` holds, yet `e₁^{⟨2⟩} * e₁^{⟨3⟩} = 0 ≠ e₂ = e₁^{⟨5⟩}`. -/
@[ext]
structure KokorisCharTwo where
  /-- Underlying coordinate tuple in `Fin 3 → ZMod 2`. -/
  val : Fin 3 → ZMod 2

namespace KokorisCharTwo

/-- Coordinate equivalence between `KokorisCharTwo` and `Fin 3 → ZMod 2`. -/
def equivFun : KokorisCharTwo ≃ (Fin 3 → ZMod 2) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `equivFun` extracts the coordinate tuple `u.val`. -/
@[simp, grind =] theorem equivFun_apply (u : KokorisCharTwo) : equivFun u = u.val := (rfl)

/-- Applying `equivFun.symm` restores a coordinate tuple `f : Fin 3 → ZMod 2`. -/
@[simp, grind =] theorem equivFun_symm_apply (f : Fin 3 → ZMod 2) :
    (equivFun.symm f).val = f := (rfl)

/-- Zero vector of `KokorisCharTwo`. -/
instance instZero : Zero KokorisCharTwo := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `KokorisCharTwo`. -/
instance instAdd : Add KokorisCharTwo := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Coordinatewise negation on `KokorisCharTwo`. -/
instance instNeg : Neg KokorisCharTwo := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Coordinatewise subtraction on `KokorisCharTwo`. -/
instance instSub : Sub KokorisCharTwo := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Coordinatewise scalar action on `KokorisCharTwo`. -/
instance instSMul {S : Type*} [SMul S (ZMod 2)] : SMul S KokorisCharTwo :=
  ⟨fun s u ↦ ⟨s • u.val⟩⟩

/-- Coordinate tuple of `0 : KokorisCharTwo`. -/
@[simp, grind =] theorem zero_val : (0 : KokorisCharTwo).val = 0 := (rfl)

/-- Coordinate tuple of `u + v` in `KokorisCharTwo`. -/
@[simp, grind =] theorem add_val (u v : KokorisCharTwo) : (u + v).val = u.val + v.val := (rfl)

/-- Coordinate tuple of `-u` in `KokorisCharTwo`. -/
@[simp, grind =] theorem neg_val (u : KokorisCharTwo) : (-u).val = -u.val := (rfl)

/-- Coordinate tuple of `u - v` in `KokorisCharTwo`. -/
@[simp, grind =] theorem sub_val (u v : KokorisCharTwo) : (u - v).val = u.val - v.val := (rfl)

/-- Coordinate tuple of `s • u` in `KokorisCharTwo`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S (ZMod 2)] (s : S) (u : KokorisCharTwo) :
    (s • u).val = s • u.val := (rfl)

/-- Coordinatewise additive abelian group structure on `KokorisCharTwo`. -/
instance instAddCommGroup : AddCommGroup KokorisCharTwo where
  add_assoc u v w := KokorisCharTwo.ext (add_assoc u.val v.val w.val)
  zero_add u := KokorisCharTwo.ext (zero_add u.val)
  add_zero u := KokorisCharTwo.ext (add_zero u.val)
  nsmul := (· • ·)
  nsmul_zero u := KokorisCharTwo.ext (zero_nsmul u.val)
  nsmul_succ n u := KokorisCharTwo.ext (succ_nsmul u.val n)
  zsmul := (· • ·)
  zsmul_zero' u := KokorisCharTwo.ext (zero_zsmul u.val)
  zsmul_succ' n u := KokorisCharTwo.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := KokorisCharTwo.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := KokorisCharTwo.ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := KokorisCharTwo.ext (sub_eq_add_neg u.val v.val)
  add_comm u v := KokorisCharTwo.ext (add_comm u.val v.val)

/-- Coordinatewise `ZMod 2`-module structure on `KokorisCharTwo`. -/
instance instModule : Module (ZMod 2) KokorisCharTwo where
  one_smul u := KokorisCharTwo.ext (one_smul (ZMod 2) u.val)
  mul_smul r s u := KokorisCharTwo.ext (mul_smul r s u.val)
  smul_zero r := KokorisCharTwo.ext (smul_zero r)
  smul_add r u v := KokorisCharTwo.ext (smul_add r u.val v.val)
  add_smul r s u := KokorisCharTwo.ext (add_smul r s u.val)
  zero_smul u := KokorisCharTwo.ext (zero_smul (ZMod 2) u.val)

/-- Commutative bilinear product on `KokorisCharTwo`:
`e₀ * e₀ = e₀`, `e₁ * e₁ = e₀`, `e₀ * e₁ = e₂`, `e₁ * e₂ = e₀`, and `e₀ * e₂ = e₂ * e₂ = 0`. -/
instance instMul : Mul KokorisCharTwo where
  mul u v := ⟨![u.val 0 * v.val 0 + u.val 1 * v.val 1 + u.val 1 * v.val 2 + u.val 2 * v.val 1,
    0, u.val 0 * v.val 1 + u.val 1 * v.val 0]⟩

/-- Coordinate `0` of the product `u * v` in `KokorisCharTwo`. -/
@[simp, grind =] theorem mul_val_0 (u v : KokorisCharTwo) :
    (u * v).val 0 =
      u.val 0 * v.val 0 + u.val 1 * v.val 1 + u.val 1 * v.val 2 + u.val 2 * v.val 1 := (rfl)

/-- Coordinate `1` of the product `u * v` in `KokorisCharTwo`. -/
@[simp, grind =] theorem mul_val_1 (u v : KokorisCharTwo) : (u * v).val 1 = 0 := (rfl)

/-- Coordinate `2` of the product `u * v` in `KokorisCharTwo`. -/
@[simp, grind =] theorem mul_val_2 (u v : KokorisCharTwo) :
    (u * v).val 2 = u.val 0 * v.val 1 + u.val 1 * v.val 0 := (rfl)

/-- Second basis vector `e₁ = (0, 1, 0)` of `KokorisCharTwo`. -/
def e₁ : KokorisCharTwo := ⟨![0, 1, 0]⟩

/-- `KokorisCharTwo` is nontrivial (`0 ≠ e₁`). -/
instance instNontrivial : Nontrivial KokorisCharTwo :=
  ⟨⟨0, e₁, fun h ↦ absurd (congrFun (congrArg val h) 1) (by decide)⟩⟩

/-- Commutative non-unital nonassociative ring structure on `KokorisCharTwo`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing KokorisCharTwo where
  left_distrib u v w := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  right_distrib u v w := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  zero_mul u := by ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  mul_zero u := by ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  mul_comm u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Right `ZMod 2`-linearity of multiplication on `KokorisCharTwo`. -/
instance instSMulCommClass : SMulCommClass (ZMod 2) KokorisCharTwo KokorisCharTwo where
  smul_comm r u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Left `ZMod 2`-linearity of multiplication on `KokorisCharTwo`. -/
instance instIsScalarTower : IsScalarTower (ZMod 2) KokorisCharTwo KokorisCharTwo where
  smul_assoc r u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Both `3` and `5` are invertible in `ZMod 2`. -/
theorem invertible_three_and_five :
    Nonempty (Invertible (3 : ZMod 2)) ∧ Nonempty (Invertible (5 : ZMod 2)) :=
  ⟨⟨⟨1, by decide, by decide⟩⟩, ⟨⟨1, by decide, by decide⟩⟩⟩

/-- `KokorisCharTwo` satisfies `(u * u) * (u * u) = u * (u * (u * u))` for every `u`. -/
instance instIsFourthPowerAssociative : IsFourthPowerAssociative KokorisCharTwo where
  sq_mul_sq u := by
    have heq : u = ⟨![u.val 0, u.val 1, u.val 2]⟩ := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    have hfin : ∀ (a b c : ZMod 2) (i : Fin 3),
        ((⟨![a, b, c]⟩ * ⟨![a, b, c]⟩) * (⟨![a, b, c]⟩ * ⟨![a, b, c]⟩) : KokorisCharTwo).val i =
          (⟨![a, b, c]⟩ * (⟨![a, b, c]⟩ * (⟨![a, b, c]⟩ * ⟨![a, b, c]⟩)) : KokorisCharTwo).val i :=
      by decide
    exact KokorisCharTwo.ext (funext (hfin (u.val 0) (u.val 1) (u.val 2)))

/-- `KokorisCharTwo` fails degree-`5` power-associativity at `e₁`:
`e₁^{⟨2⟩} * e₁^{⟨3⟩} ≠ e₁^{⟨5⟩}`. -/
theorem rightMulPow_one_mul_two_ne :
    rightMulPow e₁ 1 * rightMulPow e₁ 2 ≠ rightMulPow e₁ 4 := by
  intro h
  have h2 := congrFun (congrArg val h) 2
  dsimp only [e₁] at h2
  simp only [rightMulPow_succ, rightMulPow_zero, mul_val_0, mul_val_1, mul_val_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h2
  exact absurd h2 (by decide)

/-- `KokorisCharTwo` is fourth-power associative over `ZMod 2` yet not power-associative. -/
theorem not_isPowerAssociative : ¬ IsPowerAssociative KokorisCharTwo := fun h ↦
  rightMulPow_one_mul_two_ne (h.rightMulPow_mul e₁ 1 2)

end KokorisCharTwo

/-- **Kokoris characteristic-`3` counterexample**: `5`-dimensional commutative `ZMod 3`-algebra on
`Fin 5 → ZMod 3` (with `1`-indexed basis `e₁, ..., e₅`) in which `2` and `5` are invertible and
`IsFourthPowerAssociative` holds, yet `e₁^{⟨2⟩} * e₁^{⟨3⟩} = 0 ≠ e₅ = e₁^{⟨5⟩}`. -/
@[ext]
structure KokorisCharThree where
  /-- Underlying coordinate tuple in `Fin 5 → ZMod 3`. -/
  val : Fin 5 → ZMod 3

namespace KokorisCharThree

/-- Coordinate equivalence between `KokorisCharThree` and `Fin 5 → ZMod 3`. -/
def equivFun : KokorisCharThree ≃ (Fin 5 → ZMod 3) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `equivFun` extracts the coordinate tuple `u.val`. -/
@[simp, grind =] theorem equivFun_apply (u : KokorisCharThree) : equivFun u = u.val := (rfl)

/-- Applying `equivFun.symm` restores a coordinate tuple `f : Fin 5 → ZMod 3`. -/
@[simp, grind =] theorem equivFun_symm_apply (f : Fin 5 → ZMod 3) :
    (equivFun.symm f).val = f := (rfl)

/-- Zero vector of `KokorisCharThree`. -/
instance instZero : Zero KokorisCharThree := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `KokorisCharThree`. -/
instance instAdd : Add KokorisCharThree := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Coordinatewise negation on `KokorisCharThree`. -/
instance instNeg : Neg KokorisCharThree := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Coordinatewise subtraction on `KokorisCharThree`. -/
instance instSub : Sub KokorisCharThree := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Coordinatewise scalar action on `KokorisCharThree`. -/
instance instSMul {S : Type*} [SMul S (ZMod 3)] : SMul S KokorisCharThree :=
  ⟨fun s u ↦ ⟨s • u.val⟩⟩

/-- Coordinate tuple of `0 : KokorisCharThree`. -/
@[simp, grind =] theorem zero_val : (0 : KokorisCharThree).val = 0 := (rfl)

/-- Coordinate tuple of `u + v` in `KokorisCharThree`. -/
@[simp, grind =] theorem add_val (u v : KokorisCharThree) : (u + v).val = u.val + v.val := (rfl)

/-- Coordinate tuple of `-u` in `KokorisCharThree`. -/
@[simp, grind =] theorem neg_val (u : KokorisCharThree) : (-u).val = -u.val := (rfl)

/-- Coordinate tuple of `u - v` in `KokorisCharThree`. -/
@[simp, grind =] theorem sub_val (u v : KokorisCharThree) : (u - v).val = u.val - v.val := (rfl)

/-- Coordinate tuple of `s • u` in `KokorisCharThree`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S (ZMod 3)] (s : S) (u : KokorisCharThree) :
    (s • u).val = s • u.val := (rfl)

/-- Coordinatewise additive abelian group structure on `KokorisCharThree`. -/
instance instAddCommGroup : AddCommGroup KokorisCharThree where
  add_assoc u v w := KokorisCharThree.ext (add_assoc u.val v.val w.val)
  zero_add u := KokorisCharThree.ext (zero_add u.val)
  add_zero u := KokorisCharThree.ext (add_zero u.val)
  nsmul := (· • ·)
  nsmul_zero u := KokorisCharThree.ext (zero_nsmul u.val)
  nsmul_succ n u := KokorisCharThree.ext (succ_nsmul u.val n)
  zsmul := (· • ·)
  zsmul_zero' u := KokorisCharThree.ext (zero_zsmul u.val)
  zsmul_succ' n u := KokorisCharThree.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := KokorisCharThree.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := KokorisCharThree.ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := KokorisCharThree.ext (sub_eq_add_neg u.val v.val)
  add_comm u v := KokorisCharThree.ext (add_comm u.val v.val)

/-- Coordinatewise `ZMod 3`-module structure on `KokorisCharThree`. -/
instance instModule : Module (ZMod 3) KokorisCharThree where
  one_smul u := KokorisCharThree.ext (one_smul (ZMod 3) u.val)
  mul_smul r s u := KokorisCharThree.ext (mul_smul r s u.val)
  smul_zero r := KokorisCharThree.ext (smul_zero r)
  smul_add r u v := KokorisCharThree.ext (smul_add r u.val v.val)
  add_smul r s u := KokorisCharThree.ext (add_smul r s u.val)
  zero_smul u := KokorisCharThree.ext (zero_smul (ZMod 3) u.val)

/-- Commutative graded product on `KokorisCharThree` setting `e₂ * e₃ = 0` in weight `5`. -/
instance instMul : Mul KokorisCharThree where
  mul u v := ⟨![0,
    u.val 0 * v.val 0,
    u.val 0 * v.val 1 + u.val 1 * v.val 0,
    u.val 0 * v.val 2 + u.val 1 * v.val 1 + u.val 2 * v.val 0,
    u.val 0 * v.val 3 + u.val 3 * v.val 0]⟩

/-- Coordinate `0` of the product `u * v` in `KokorisCharThree`. -/
@[simp, grind =] theorem mul_val_0 (u v : KokorisCharThree) : (u * v).val 0 = 0 := (rfl)

/-- Coordinate `1` of the product `u * v` in `KokorisCharThree`. -/
@[simp, grind =] theorem mul_val_1 (u v : KokorisCharThree) :
    (u * v).val 1 = u.val 0 * v.val 0 := (rfl)

/-- Coordinate `2` of the product `u * v` in `KokorisCharThree`. -/
@[simp, grind =] theorem mul_val_2 (u v : KokorisCharThree) :
    (u * v).val 2 = u.val 0 * v.val 1 + u.val 1 * v.val 0 := (rfl)

/-- Coordinate `3` of the product `u * v` in `KokorisCharThree`. -/
@[simp, grind =] theorem mul_val_3 (u v : KokorisCharThree) :
    (u * v).val 3 = u.val 0 * v.val 2 + u.val 1 * v.val 1 + u.val 2 * v.val 0 := (rfl)

/-- Coordinate `4` of the product `u * v` in `KokorisCharThree`. -/
@[simp, grind =] theorem mul_val_4 (u v : KokorisCharThree) :
    (u * v).val 4 = u.val 0 * v.val 3 + u.val 3 * v.val 0 := (rfl)

/-- First basis vector `e₁ = (1, 0, 0, 0, 0)` of `KokorisCharThree`. -/
def e₁ : KokorisCharThree := ⟨![1, 0, 0, 0, 0]⟩

/-- `KokorisCharThree` is nontrivial (`0 ≠ e₁`). -/
instance instNontrivial : Nontrivial KokorisCharThree :=
  ⟨⟨0, e₁, fun h ↦ absurd (congrFun (congrArg val h) 0) (by decide)⟩⟩

/-- Commutative non-unital nonassociative ring structure on `KokorisCharThree`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing KokorisCharThree where
  left_distrib u v w := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  right_distrib u v w := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  zero_mul u := by ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  mul_zero u := by ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  mul_comm u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Right `ZMod 3`-linearity of multiplication on `KokorisCharThree`. -/
instance instSMulCommClass : SMulCommClass (ZMod 3) KokorisCharThree KokorisCharThree where
  smul_comm r u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Left `ZMod 3`-linearity of multiplication on `KokorisCharThree`. -/
instance instIsScalarTower : IsScalarTower (ZMod 3) KokorisCharThree KokorisCharThree where
  smul_assoc r u v := by
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Both `2` and `5` are invertible in `ZMod 3`. -/
theorem invertible_two_and_five :
    Nonempty (Invertible (2 : ZMod 3)) ∧ Nonempty (Invertible (5 : ZMod 3)) :=
  ⟨⟨⟨2, by decide, by decide⟩⟩, ⟨⟨2, by decide, by decide⟩⟩⟩

/-- `KokorisCharThree` satisfies `(u * u) * (u * u) = u * (u * (u * u))` for every `u`, because
the weight-`5` discrepancy `-3 * u₀^3 * u₁` vanishes in `ZMod 3`. -/
instance instIsFourthPowerAssociative : IsFourthPowerAssociative KokorisCharThree where
  sq_mul_sq u := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    ext i
    fin_cases i
    · simp [Fin.zero_eta]
    · simp [Fin.mk_one]
    · simp [Fin.reduceFinMk]
    · simp [Fin.reduceFinMk]; ring
    · simp only [Fin.reduceFinMk, mul_val_0, mul_val_1, mul_val_2, mul_val_3, mul_val_4]
      apply sub_eq_zero.mp
      calc
        _ = -(3 : ZMod 3) * (u.val 0 ^ 3 * u.val 1) := by ring
        _ = 0 := by rw [h3]; ring

/-- `KokorisCharThree` fails degree-`5` power-associativity at `e₁`:
`e₁^{⟨2⟩} * e₁^{⟨3⟩} ≠ e₁^{⟨5⟩}`. -/
theorem rightMulPow_one_mul_two_ne :
    rightMulPow e₁ 1 * rightMulPow e₁ 2 ≠ rightMulPow e₁ 4 := by
  intro h
  have h4 := congrFun (congrArg val h) 4
  dsimp only [e₁] at h4
  simp only [rightMulPow_succ, rightMulPow_zero, mul_val_0, mul_val_1, mul_val_2, mul_val_3,
    mul_val_4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h4
  exact absurd h4 (by decide)

/-- `KokorisCharThree` is fourth-power associative over `ZMod 3` yet not power-associative. -/
theorem not_isPowerAssociative : ¬ IsPowerAssociative KokorisCharThree := fun h ↦
  rightMulPow_one_mul_two_ne (h.rightMulPow_mul e₁ 1 2)

end KokorisCharThree

/-- **Kokoris characteristic-`5` counterexample**: `6`-dimensional commutative `ZMod 5`-algebra on
`Fin 6 → ZMod 5` (with `1`-indexed basis `e₁, ..., e₆`) in which `2` and `3` are invertible and
`IsFourthPowerAssociative` holds, yet `e₁^{⟨2⟩} * e₁^{⟨4⟩} = 0 ≠ e₆ = e₁^{⟨6⟩}`. -/
@[ext]
structure KokorisCharFive where
  /-- Underlying coordinate tuple in `Fin 6 → ZMod 5`. -/
  val : Fin 6 → ZMod 5

namespace KokorisCharFive

/-- Coordinate equivalence between `KokorisCharFive` and `Fin 6 → ZMod 5`. -/
def equivFun : KokorisCharFive ≃ (Fin 6 → ZMod 5) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `equivFun` extracts the coordinate tuple `u.val`. -/
@[simp, grind =] theorem equivFun_apply (u : KokorisCharFive) : equivFun u = u.val := (rfl)

/-- Applying `equivFun.symm` restores a coordinate tuple `f : Fin 6 → ZMod 5`. -/
@[simp, grind =] theorem equivFun_symm_apply (f : Fin 6 → ZMod 5) :
    (equivFun.symm f).val = f := (rfl)

/-- Zero vector of `KokorisCharFive`. -/
instance instZero : Zero KokorisCharFive := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `KokorisCharFive`. -/
instance instAdd : Add KokorisCharFive := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Coordinatewise negation on `KokorisCharFive`. -/
instance instNeg : Neg KokorisCharFive := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Coordinatewise subtraction on `KokorisCharFive`. -/
instance instSub : Sub KokorisCharFive := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Coordinatewise scalar action on `KokorisCharFive`. -/
instance instSMul {S : Type*} [SMul S (ZMod 5)] : SMul S KokorisCharFive :=
  ⟨fun s u ↦ ⟨s • u.val⟩⟩

/-- Coordinate tuple of `0 : KokorisCharFive`. -/
@[simp, grind =] theorem zero_val : (0 : KokorisCharFive).val = 0 := (rfl)

/-- Coordinate tuple of `u + v` in `KokorisCharFive`. -/
@[simp, grind =] theorem add_val (u v : KokorisCharFive) : (u + v).val = u.val + v.val := (rfl)

/-- Coordinate tuple of `-u` in `KokorisCharFive`. -/
@[simp, grind =] theorem neg_val (u : KokorisCharFive) : (-u).val = -u.val := (rfl)

/-- Coordinate tuple of `u - v` in `KokorisCharFive`. -/
@[simp, grind =] theorem sub_val (u v : KokorisCharFive) : (u - v).val = u.val - v.val := (rfl)

/-- Coordinate tuple of `s • u` in `KokorisCharFive`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S (ZMod 5)] (s : S) (u : KokorisCharFive) :
    (s • u).val = s • u.val := (rfl)

/-- Coordinatewise additive abelian group structure on `KokorisCharFive`. -/
instance instAddCommGroup : AddCommGroup KokorisCharFive where
  add_assoc u v w := KokorisCharFive.ext (add_assoc u.val v.val w.val)
  zero_add u := KokorisCharFive.ext (zero_add u.val)
  add_zero u := KokorisCharFive.ext (add_zero u.val)
  nsmul := (· • ·)
  nsmul_zero u := KokorisCharFive.ext (zero_nsmul u.val)
  nsmul_succ n u := KokorisCharFive.ext (succ_nsmul u.val n)
  zsmul := (· • ·)
  zsmul_zero' u := KokorisCharFive.ext (zero_zsmul u.val)
  zsmul_succ' n u := KokorisCharFive.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := KokorisCharFive.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := KokorisCharFive.ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := KokorisCharFive.ext (sub_eq_add_neg u.val v.val)
  add_comm u v := KokorisCharFive.ext (add_comm u.val v.val)

/-- Coordinatewise `ZMod 5`-module structure on `KokorisCharFive`. -/
instance instModule : Module (ZMod 5) KokorisCharFive where
  one_smul u := KokorisCharFive.ext (one_smul (ZMod 5) u.val)
  mul_smul r s u := KokorisCharFive.ext (mul_smul r s u.val)
  smul_zero r := KokorisCharFive.ext (smul_zero r)
  smul_add r u v := KokorisCharFive.ext (smul_add r u.val v.val)
  add_smul r s u := KokorisCharFive.ext (add_smul r s u.val)
  zero_smul u := KokorisCharFive.ext (zero_smul (ZMod 5) u.val)

/-- Commutative graded product on `KokorisCharFive` setting `e₂ * e₄ = 0` and `e₃ * e₃ = 2 e₆` in
weight `6`. -/
instance instMul : Mul KokorisCharFive where
  mul u v := ⟨![0,
    u.val 0 * v.val 0,
    u.val 0 * v.val 1 + u.val 1 * v.val 0,
    u.val 0 * v.val 2 + u.val 1 * v.val 1 + u.val 2 * v.val 0,
    u.val 0 * v.val 3 + u.val 1 * v.val 2 + u.val 2 * v.val 1 + u.val 3 * v.val 0,
    u.val 0 * v.val 4 + u.val 4 * v.val 0 + 2 * (u.val 2 * v.val 2)]⟩

/-- Coordinate `0` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_0 (u v : KokorisCharFive) : (u * v).val 0 = 0 := (rfl)

/-- Coordinate `1` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_1 (u v : KokorisCharFive) :
    (u * v).val 1 = u.val 0 * v.val 0 := (rfl)

/-- Coordinate `2` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_2 (u v : KokorisCharFive) :
    (u * v).val 2 = u.val 0 * v.val 1 + u.val 1 * v.val 0 := (rfl)

/-- Coordinate `3` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_3 (u v : KokorisCharFive) :
    (u * v).val 3 = u.val 0 * v.val 2 + u.val 1 * v.val 1 + u.val 2 * v.val 0 := (rfl)

/-- Coordinate `4` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_4 (u v : KokorisCharFive) :
    (u * v).val 4 =
      u.val 0 * v.val 3 + u.val 1 * v.val 2 + u.val 2 * v.val 1 + u.val 3 * v.val 0 := (rfl)

/-- Coordinate `5` of the product `u * v` in `KokorisCharFive`. -/
@[simp, grind =] theorem mul_val_5 (u v : KokorisCharFive) :
    (u * v).val 5 = u.val 0 * v.val 4 + u.val 4 * v.val 0 + 2 * (u.val 2 * v.val 2) := (rfl)

/-- First basis vector `e₁ = (1, 0, 0, 0, 0, 0)` of `KokorisCharFive`. -/
def e₁ : KokorisCharFive := ⟨![1, 0, 0, 0, 0, 0]⟩

/-- `KokorisCharFive` is nontrivial (`0 ≠ e₁`). -/
instance instNontrivial : Nontrivial KokorisCharFive :=
  ⟨⟨0, e₁, fun h ↦ absurd (congrFun (congrArg val h) 0) (by decide)⟩⟩

/-- Commutative non-unital nonassociative ring structure on `KokorisCharFive`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing KokorisCharFive where
  left_distrib u v w := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)] <;>
      ring
  right_distrib u v w := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)] <;>
      ring
  zero_mul u := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)]
  mul_zero u := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)]
  mul_comm u v := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)] <;>
      ring

/-- Right `ZMod 5`-linearity of multiplication on `KokorisCharFive`. -/
instance instSMulCommClass : SMulCommClass (ZMod 5) KokorisCharFive KokorisCharFive where
  smul_comm r u v := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)] <;>
      ring

/-- Left `ZMod 5`-linearity of multiplication on `KokorisCharFive`. -/
instance instIsScalarTower : IsScalarTower (ZMod 5) KokorisCharFive KokorisCharFive where
  smul_assoc r u v := by
    ext i
    fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (show (⟨5, by omega⟩ : Fin 6) = 5 from rfl)] <;>
      ring

/-- Both `2` and `3` are invertible in `ZMod 5`. -/
theorem invertible_two_and_three :
    Nonempty (Invertible (2 : ZMod 5)) ∧ Nonempty (Invertible (3 : ZMod 5)) :=
  ⟨⟨⟨3, by decide, by decide⟩⟩, ⟨⟨2, by decide, by decide⟩⟩⟩

/-- `KokorisCharFive` satisfies `(u * u) * (u * u) = u * (u * (u * u))` for every `u`, because
the weight-`6` discrepancy `5 * (u₀^2 * u₁^2 - u₀^3 * u₂)` vanishes in `ZMod 5`. -/
instance instIsFourthPowerAssociative : IsFourthPowerAssociative KokorisCharFive where
  sq_mul_sq u := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    ext i
    fin_cases i
    · simp [Fin.zero_eta]
    · simp [Fin.mk_one]
    · simp [Fin.reduceFinMk]
    · simp [Fin.reduceFinMk]; ring
    · simp [Fin.reduceFinMk]; ring
    · change ((u * u) * (u * u)).val 5 = (u * (u * (u * u))).val 5
      simp only [mul_val_0, mul_val_1, mul_val_2, mul_val_3, mul_val_4, mul_val_5]
      apply sub_eq_zero.mp
      calc
        _ = (5 : ZMod 5) * (u.val 0 ^ 2 * u.val 1 ^ 2 - u.val 0 ^ 3 * u.val 2) := by ring
        _ = 0 := by rw [h5]; ring

/-- `KokorisCharFive` fails degree-`6` power-associativity at `e₁`:
`e₁^{⟨2⟩} * e₁^{⟨4⟩} ≠ e₁^{⟨6⟩}`. -/
theorem rightMulPow_one_mul_three_ne :
    rightMulPow e₁ 1 * rightMulPow e₁ 3 ≠ rightMulPow e₁ 5 := by
  intro h
  have h5 := congrFun (congrArg val h) 5
  dsimp only [e₁] at h5
  simp only [rightMulPow_succ, rightMulPow_zero, mul_val_0, mul_val_1, mul_val_2, mul_val_3,
    mul_val_4, mul_val_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons] at h5
  exact absurd h5 (by decide)

/-- `KokorisCharFive` is fourth-power associative over `ZMod 5` yet not power-associative. -/
theorem not_isPowerAssociative : ¬ IsPowerAssociative KokorisCharFive := fun h ↦
  rightMulPow_one_mul_three_ne (h.rightMulPow_mul e₁ 1 3)

end KokorisCharFive

/-- Non-vacuity separation witness on `ℤ × ℤ` showing that a nontrivial nonassociative ring can
fail even `IsThirdPowerAssociative`. -/
theorem not_isThirdPowerAssociative_nonAltRing_int :
    ¬ IsThirdPowerAssociative (NonAssocRing.NonAltRing ℤ) := by
  intro h
  have h1 := h.mul_self_assoc ⟨1, 1⟩
  have hfst := congrArg NonAssocRing.NonAltRing.fst h1
  simp at hfst

/-- Non-vacuity separation witness on `ℤ × ℤ` showing that a nontrivial nonassociative ring can
fail `IsFourthPowerAssociative`. -/
theorem not_isFourthPowerAssociative_nonAltRing_int :
    ¬ IsFourthPowerAssociative (NonAssocRing.NonAltRing ℤ) := fun h ↦
  not_isThirdPowerAssociative_nonAltRing_int h.toIsThirdPowerAssociative

/-- There exists a nontrivial commutative non-unital nonassociative ring that is third-power
associative yet not fourth-power associative, witnessing that `IsFourthPowerAssociative` is
strictly stronger than `IsThirdPowerAssociative`. -/
theorem exists_commRing_isThirdPowerAssociative_not_isFourthPowerAssociative :
    ∃ (A : Type) (_ : NonUnitalNonAssocCommRing A),
      Nontrivial A ∧ IsThirdPowerAssociative A ∧ ¬ IsFourthPowerAssociative A := by
  let m : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun a b ↦ (a.1 * b.2 + a.2 * b.1, a.1 * b.1)
  let instR : NonUnitalNonAssocCommRing (ℤ × ℤ) :=
    { (inferInstance : AddCommGroup (ℤ × ℤ)) with
      mul := m
      left_distrib := fun a b c ↦
        Prod.ext
          (by change a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) =
              (a.1 * b.2 + a.2 * b.1) + (a.1 * c.2 + a.2 * c.1); ring)
          (by change a.1 * (b.1 + c.1) = a.1 * b.1 + a.1 * c.1; ring)
      right_distrib := fun a b c ↦
        Prod.ext
          (by change (a.1 + b.1) * c.2 + (a.2 + b.2) * c.1 =
              (a.1 * c.2 + a.2 * c.1) + (b.1 * c.2 + b.2 * c.1); ring)
          (by change (a.1 + b.1) * c.1 = a.1 * c.1 + b.1 * c.1; ring)
      zero_mul := fun a ↦
        Prod.ext (by change (0 : ℤ) * a.2 + 0 * a.1 = 0; ring)
          (by change (0 : ℤ) * a.1 = 0; ring)
      mul_zero := fun a ↦
        Prod.ext (by change a.1 * 0 + a.2 * 0 = 0; ring)
          (by change a.1 * 0 = 0; ring)
      mul_comm := fun a b ↦
        Prod.ext (by change a.1 * b.2 + a.2 * b.1 = b.1 * a.2 + b.2 * a.1; ring)
          (by change a.1 * b.1 = b.1 * a.1; ring) }
  refine ⟨ℤ × ℤ, instR, inferInstance, @CommMagma.instIsThirdPowerAssociative _ instR.toCommMagma,
    fun h ↦ ?_⟩
  have hsq := @IsFourthPowerAssociative.sq_mul_sq _ instR.toMul h (1, 0)
  have h2 : (m (m (1, 0) (1, 0)) (m (1, 0) (1, 0))).2 =
      (m (1, 0) (m (1, 0) (m (1, 0) (1, 0)))).2 := congrArg Prod.snd hsq
  norm_num [m] at h2

end KokorisSharpness
