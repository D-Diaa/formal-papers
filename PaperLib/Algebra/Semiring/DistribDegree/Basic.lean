module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Distributive Triples, Distribution Degrees, and Distributive Subgroups

This module develops the foundational theory of distributive triples, finite distribution counts
and rational distribution degrees, and additive distributive defect fibers on structures equipped
with addition and multiplication:

- Left- and right-distributive triples (`IsLeftDistribTriple`, `IsRightDistribTriple`), their
  characterizations of `LeftDistribClass` and `RightDistribClass`, duality under `MulOpposite`,
  invariance under `RingEquiv`, and componentwise decomposition on `Prod`.
- Distributive triple counts (`leftDistribCount`, `rightDistribCount`, via `Nat.card`) and rational
  distribution degrees (`leftDistribDegree`, `rightDistribDegree`), sharp `[0, 1]` bounds on
  nonempty finite carriers, `= 1` and `< 1` characterizations, opposite duality, ring-isomorphism
  invariance, and product multiplicativity.
- Under `[AddCommGroup R] [Mul R] [RightDistribClass R]`, the additive defect endomorphisms
  (`leftDistribDefectHom`), fiber subgroups (`leftDistribFiber`), global left-distributive
  subgroup (`leftDistribSubgroup`), fiber-cardinality sum formula, and the sharp positive lower
  bound `(Nat.card R : ℚ)⁻¹ ≤ leftDistribDegree R` (and `(Fintype.card R : ℚ)⁻¹ ≤
  leftDistribDegree R`) on finite carriers.
- Domain-authentic `[Nontrivial]` positive and negative witnesses on `ZMod 2`, including the
  left-projection multiplication wrapper `LeftProjMul R` (`a * b = a`) realizing `c_L = 4` and
  rational left distribution degree `1 / 2 < 1` on `LeftProjMul (ZMod 2)`.

## Main declarations

- `DistribDegree.IsLeftDistribTriple`, `DistribDegree.IsRightDistribTriple`: left- and
  right-distributive triples in `R`.
- `DistribDegree.leftDistribCount`, `DistribDegree.rightDistribCount`,
  `DistribDegree.leftDistribDegree`, `DistribDegree.rightDistribDegree`: distributive triple counts
  and rational distribution degrees.
- `DistribDegree.leftDistribDegree_eq_one_iff`, `DistribDegree.leftDistribDegree_lt_one_iff`,
  `DistribDegree.rightDistribDegree_eq_one_iff`, `DistribDegree.rightDistribDegree_lt_one_iff`:
  characterizations of full and defective distributivity on nonempty finite carriers.
- `DistribDegree.leftDistribDefectHom`, `DistribDegree.leftDistribFiber`,
  `DistribDegree.leftDistribSubgroup`: additive defect homomorphisms, pointwise distributive fiber
  subgroups, and the left-distributive subgroup.
- `DistribDegree.leftDistribCount_eq_sum_card_fiber`,
  `DistribDegree.card_sq_le_leftDistribCount`, `DistribDegree.inv_card_le_leftDistribDegree`,
  `DistribDegree.leftDistribDegree_pos`: fiber sum identity and sharp `|R|⁻¹` lower bound.
- `DistribDegree.LeftProjMul`, `DistribDegree.LeftProjMul.equiv`,
  `DistribDegree.leftProjMul_mul`: canonical type synonym equipping `R` with the right-distributive
  left-projection multiplication `a * b = a` alongside the transferred additive structure of `R`.
- `DistribDegree.isLeftDistribTriple_zmodTwo`, `DistribDegree.isRightDistribTriple_zmodTwo`,
  `DistribDegree.not_isLeftDistribTriple_leftProjMul_zmodTwo`,
  `DistribDegree.not_isRightDistribTriple_mulOpposite_leftProjMul_zmodTwo`,
  `DistribDegree.leftDistribDegree_zmod_two`,
  `DistribDegree.not_leftDistribClass_leftProjMul_zmod_two`,
  `DistribDegree.leftDistribCount_leftProjMul_zmod_two`,
  `DistribDegree.leftDistribDegree_leftProjMul_zmod_two`,
  `DistribDegree.leftDistribDegree_leftProjMul_zmod_two_lt_one`,
  `DistribDegree.exists_nontrivial_leftDistribDegree_eq_one`,
  `DistribDegree.exists_nontrivial_leftDistribDegree_lt_one`: explicit order-`2` evaluations on
  `ZMod 2` and `LeftProjMul (ZMod 2)`, together with nontrivial positive and negative witnesses.
-/
@[expose] public section

namespace DistribDegree

section DistribTriples

variable {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]

/-- A triple $(a, b, c)$ in a type $R$ with addition and multiplication is a left-distributive
triple if $a (b + c) = a b + a c$. -/
def IsLeftDistribTriple (a b c : R) : Prop :=
  a * (b + c) = a * b + a * c

/-- Definitional equality for `IsLeftDistribTriple`. -/
lemma isLeftDistribTriple_def (a b c : R) :
    IsLeftDistribTriple a b c = (a * (b + c) = a * b + a * c) :=
  rfl

/-- Unfolding equivalence characterizing `IsLeftDistribTriple a b c`. -/
@[simp, grind =]
lemma isLeftDistribTriple_iff {a b c : R} :
    IsLeftDistribTriple a b c ↔ a * (b + c) = a * b + a * c :=
  Iff.rfl

/-- In a structure satisfying `LeftDistribClass`, every triple is left-distributive. -/
lemma LeftDistribClass.isLeftDistribTriple [LeftDistribClass R] (a b c : R) :
    IsLeftDistribTriple a b c :=
  left_distrib a b c

/-- Multiplication on $R$ is left-distributive over addition if and only if every triple in $R$ is
left-distributive. -/
lemma leftDistribClass_iff_forall_isLeftDistribTriple :
    LeftDistribClass R ↔ ∀ a b c : R, IsLeftDistribTriple a b c :=
  ⟨fun h a b c ↦ h.left_distrib a b c, fun h ↦ ⟨h⟩⟩

/-- A triple $(a, b, c)$ in a type $R$ with addition and multiplication is a right-distributive
triple if $(a + b) c = a c + b c$. -/
def IsRightDistribTriple (a b c : R) : Prop :=
  (a + b) * c = a * c + b * c

/-- Definitional equality for `IsRightDistribTriple`. -/
lemma isRightDistribTriple_def (a b c : R) :
    IsRightDistribTriple a b c = ((a + b) * c = a * c + b * c) :=
  rfl

/-- Unfolding equivalence characterizing `IsRightDistribTriple a b c`. -/
@[simp, grind =]
lemma isRightDistribTriple_iff {a b c : R} :
    IsRightDistribTriple a b c ↔ (a + b) * c = a * c + b * c :=
  Iff.rfl

/-- In a structure satisfying `RightDistribClass`, every triple is right-distributive. -/
lemma RightDistribClass.isRightDistribTriple [RightDistribClass R] (a b c : R) :
    IsRightDistribTriple a b c :=
  right_distrib a b c

/-- Multiplication on $R$ is right-distributive over addition if and only if every triple in $R$ is
right-distributive. -/
lemma rightDistribClass_iff_forall_isRightDistribTriple :
    RightDistribClass R ↔ ∀ a b c : R, IsRightDistribTriple a b c :=
  ⟨fun h a b c ↦ h.right_distrib a b c, fun h ↦ ⟨h⟩⟩

/-- Left-distributivity of $(\mathrm{op}(c), \mathrm{op}(a), \mathrm{op}(b))$ in $R^{\mathrm{op}}$
is equivalent to right-distributivity of $(a, b, c)$ in $R$. -/
lemma isLeftDistribTriple_op_iff {a b c : R} :
    IsLeftDistribTriple (MulOpposite.op c) (MulOpposite.op a) (MulOpposite.op b) ↔
      IsRightDistribTriple a b c := by
  simp only [isLeftDistribTriple_iff, isRightDistribTriple_iff, ← MulOpposite.op_add,
    ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- Right-distributivity of $(\mathrm{op}(b), \mathrm{op}(c), \mathrm{op}(a))$ in $R^{\mathrm{op}}$
is equivalent to left-distributivity of $(a, b, c)$ in $R$. -/
lemma isRightDistribTriple_op_iff {a b c : R} :
    IsRightDistribTriple (MulOpposite.op b) (MulOpposite.op c) (MulOpposite.op a) ↔
      IsLeftDistribTriple a b c := by
  simp only [isRightDistribTriple_iff, isLeftDistribTriple_iff, ← MulOpposite.op_add,
    ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- An additive and multiplicative equivalence preserves and reflects left-distributive triples. -/
lemma RingEquiv.isLeftDistribTriple_iff (e : R ≃+* S) {a b c : R} :
    IsLeftDistribTriple (e a) (e b) (e c) ↔ IsLeftDistribTriple a b c := by
  simp only [DistribDegree.isLeftDistribTriple_iff, ← map_add, ← map_mul, e.injective.eq_iff]

/-- An additive and multiplicative equivalence preserves and reflects right-distributive
triples. -/
lemma RingEquiv.isRightDistribTriple_iff (e : R ≃+* S) {a b c : R} :
    IsRightDistribTriple (e a) (e b) (e c) ↔ IsRightDistribTriple a b c := by
  simp only [DistribDegree.isRightDistribTriple_iff, ← map_add, ← map_mul, e.injective.eq_iff]

/-- A triple in a direct product $R \times S$ is left-distributive if and only if both coordinate
triples are left-distributive. -/
lemma Prod.isLeftDistribTriple_iff {a b c : R × S} :
    IsLeftDistribTriple a b c ↔
      IsLeftDistribTriple a.1 b.1 c.1 ∧ IsLeftDistribTriple a.2 b.2 c.2 := by
  simp only [DistribDegree.isLeftDistribTriple_iff, Prod.ext_iff, Prod.fst_mul, Prod.fst_add,
    Prod.snd_mul, Prod.snd_add]

/-- A triple in a direct product $R \times S$ is right-distributive if and only if both coordinate
triples are right-distributive. -/
lemma Prod.isRightDistribTriple_iff {a b c : R × S} :
    IsRightDistribTriple a b c ↔
      IsRightDistribTriple a.1 b.1 c.1 ∧ IsRightDistribTriple a.2 b.2 c.2 := by
  simp only [DistribDegree.isRightDistribTriple_iff, Prod.ext_iff, Prod.fst_mul, Prod.fst_add,
    Prod.snd_mul, Prod.snd_add]

end DistribTriples

section DistribCountsAndDegrees

/-- Cardinality (`Nat.card`) of the subtype of left-distributive triples $(a, b, c) \in R^3$
(counting left-distributive triples when $R$ is finite, and $0$ if infinitely many exist). -/
noncomputable def leftDistribCount (R : Type*) [Add R] [Mul R] : ℕ :=
  Nat.card {t : R × R × R // IsLeftDistribTriple t.1 t.2.1 t.2.2}

/-- Definitional equality for `leftDistribCount`. -/
lemma leftDistribCount_def (R : Type*) [Add R] [Mul R] :
    leftDistribCount R = Nat.card {t : R × R × R // IsLeftDistribTriple t.1 t.2.1 t.2.2} :=
  rfl

/-- Cardinality (`Nat.card`) of the subtype of right-distributive triples $(a, b, c) \in R^3$
(counting right-distributive triples when $R$ is finite, and $0$ if infinitely many exist). -/
noncomputable def rightDistribCount (R : Type*) [Add R] [Mul R] : ℕ :=
  Nat.card {t : R × R × R // IsRightDistribTriple t.1 t.2.1 t.2.2}

/-- Definitional equality for `rightDistribCount`. -/
lemma rightDistribCount_def (R : Type*) [Add R] [Mul R] :
    rightDistribCount R = Nat.card {t : R × R × R // IsRightDistribTriple t.1 t.2.1 t.2.2} :=
  rfl

/-- The left distribution degree of $R$, defined as `leftDistribCount R / (Nat.card R)^3` in
$\mathbb{Q}$. When $R$ is nonempty and finite ($|R| > 0$), this is the exact rational proportion of
triples in $R^3$ that are left-distributive. -/
noncomputable def leftDistribDegree (R : Type*) [Add R] [Mul R] : ℚ :=
  (leftDistribCount R : ℚ) / (Nat.card R : ℚ) ^ 3

/-- Definitional equality for `leftDistribDegree`. -/
lemma leftDistribDegree_def (R : Type*) [Add R] [Mul R] :
    leftDistribDegree R = (leftDistribCount R : ℚ) / (Nat.card R : ℚ) ^ 3 :=
  rfl

/-- On a `Fintype` carrier $R$, `leftDistribDegree R` equals
`(leftDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3`. -/
lemma leftDistribDegree_eq_div_fintypeCard (R : Type*) [Add R] [Mul R] [Fintype R] :
    leftDistribDegree R = (leftDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3 := by
  rw [leftDistribDegree_def, Nat.card_eq_fintype_card]

/-- The right distribution degree of $R$, defined as `rightDistribCount R / (Nat.card R)^3` in
$\mathbb{Q}$. When $R$ is nonempty and finite ($|R| > 0$), this is the exact rational proportion of
triples in $R^3$ that are right-distributive. -/
noncomputable def rightDistribDegree (R : Type*) [Add R] [Mul R] : ℚ :=
  (rightDistribCount R : ℚ) / (Nat.card R : ℚ) ^ 3

/-- Definitional equality for `rightDistribDegree`. -/
lemma rightDistribDegree_def (R : Type*) [Add R] [Mul R] :
    rightDistribDegree R = (rightDistribCount R : ℚ) / (Nat.card R : ℚ) ^ 3 :=
  rfl

/-- On a `Fintype` carrier $R$, `rightDistribDegree R` equals
`(rightDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3`. -/
lemma rightDistribDegree_eq_div_fintypeCard (R : Type*) [Add R] [Mul R] [Fintype R] :
    rightDistribDegree R = (rightDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3 := by
  rw [rightDistribDegree_def, Nat.card_eq_fintype_card]

private lemma natCard_triple_eq_card_pow_three (R : Type*) [Fintype R] :
    Nat.card (R × R × R) = Fintype.card R ^ 3 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private lemma card_pow_three_pos (R : Type*) [Fintype R] [Nonempty R] :
    (0 : ℚ) < (Fintype.card R : ℚ) ^ 3 :=
  pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3

section DualityIsoProd

variable {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]

/-- Passing to the multiplicative opposite swaps left and right distributive counts. -/
@[simp]
lemma leftDistribCount_mulOpposite : leftDistribCount Rᵐᵒᵖ = rightDistribCount R := by
  rw [leftDistribCount_def, rightDistribCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨⟨c, a, b⟩, h⟩ ↦
        ⟨⟨a.unop, b.unop, c.unop⟩, isLeftDistribTriple_op_iff.mp h⟩
      invFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨MulOpposite.op c, MulOpposite.op a, MulOpposite.op b⟩,
          isLeftDistribTriple_op_iff.mpr h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

/-- Passing to the multiplicative opposite swaps right and left distributive counts. -/
@[simp]
lemma rightDistribCount_mulOpposite : rightDistribCount Rᵐᵒᵖ = leftDistribCount R := by
  rw [rightDistribCount_def, leftDistribCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨⟨b, c, a⟩, h⟩ ↦
        ⟨⟨a.unop, b.unop, c.unop⟩, isRightDistribTriple_op_iff.mp h⟩
      invFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨MulOpposite.op b, MulOpposite.op c, MulOpposite.op a⟩,
          isRightDistribTriple_op_iff.mpr h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

/-- Passing to the multiplicative opposite swaps left and right distribution degrees. -/
@[simp]
lemma leftDistribDegree_mulOpposite : leftDistribDegree Rᵐᵒᵖ = rightDistribDegree R := by
  have hcard : Nat.card Rᵐᵒᵖ = Nat.card R := Nat.card_congr MulOpposite.opEquiv.symm
  rw [leftDistribDegree_def, rightDistribDegree_def, leftDistribCount_mulOpposite, hcard]

/-- Passing to the multiplicative opposite swaps right and left distribution degrees. -/
@[simp]
lemma rightDistribDegree_mulOpposite : rightDistribDegree Rᵐᵒᵖ = leftDistribDegree R := by
  have hcard : Nat.card Rᵐᵒᵖ = Nat.card R := Nat.card_congr MulOpposite.opEquiv.symm
  rw [rightDistribDegree_def, leftDistribDegree_def, rightDistribCount_mulOpposite, hcard]

/-- Additive-multiplicative equivalences preserve `leftDistribCount`. -/
lemma RingEquiv.leftDistribCount_eq (e : R ≃+* S) :
    leftDistribCount R = leftDistribCount S := by
  rw [leftDistribCount_def, leftDistribCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨e a, e b, e c⟩, (RingEquiv.isLeftDistribTriple_iff e).mpr h⟩
      invFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨e.symm a, e.symm b, e.symm c⟩, (RingEquiv.isLeftDistribTriple_iff e.symm).mpr h⟩
      left_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ by simp only [RingEquiv.symm_apply_apply]
      right_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ by simp only [RingEquiv.apply_symm_apply] }

/-- Additive-multiplicative equivalences preserve `rightDistribCount`. -/
lemma RingEquiv.rightDistribCount_eq (e : R ≃+* S) :
    rightDistribCount R = rightDistribCount S := by
  rw [rightDistribCount_def, rightDistribCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨e a, e b, e c⟩, (RingEquiv.isRightDistribTriple_iff e).mpr h⟩
      invFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨e.symm a, e.symm b, e.symm c⟩, (RingEquiv.isRightDistribTriple_iff e.symm).mpr h⟩
      left_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ by simp only [RingEquiv.symm_apply_apply]
      right_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ by simp only [RingEquiv.apply_symm_apply] }

/-- Additive-multiplicative equivalences preserve `leftDistribDegree`. -/
lemma RingEquiv.leftDistribDegree_eq (e : R ≃+* S) :
    leftDistribDegree R = leftDistribDegree S := by
  rw [leftDistribDegree_def, leftDistribDegree_def, RingEquiv.leftDistribCount_eq e,
    Nat.card_congr e.toEquiv]

/-- Additive-multiplicative equivalences preserve `rightDistribDegree`. -/
lemma RingEquiv.rightDistribDegree_eq (e : R ≃+* S) :
    rightDistribDegree R = rightDistribDegree S := by
  rw [rightDistribDegree_def, rightDistribDegree_def, RingEquiv.rightDistribCount_eq e,
    Nat.card_congr e.toEquiv]

/-- `leftDistribCount` is multiplicative across direct products. -/
@[simp]
lemma leftDistribCount_prod :
    leftDistribCount (R × S) = leftDistribCount R * leftDistribCount S := by
  rw [leftDistribCount_def, leftDistribCount_def, leftDistribCount_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨⟨a.1, b.1, c.1⟩, (Prod.isLeftDistribTriple_iff.mp h).1⟩,
          ⟨⟨a.2, b.2, c.2⟩, (Prod.isLeftDistribTriple_iff.mp h).2⟩⟩
      invFun := fun ⟨⟨⟨a₁, b₁, c₁⟩, h₁⟩, ⟨⟨a₂, b₂, c₂⟩, h₂⟩⟩ ↦
        ⟨⟨(a₁, a₂), (b₁, b₂), (c₁, c₂)⟩, Prod.isLeftDistribTriple_iff.mpr ⟨h₁, h₂⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨⟨_, _, _⟩, _⟩⟩ ↦ rfl }

/-- `rightDistribCount` is multiplicative across direct products. -/
@[simp]
lemma rightDistribCount_prod :
    rightDistribCount (R × S) = rightDistribCount R * rightDistribCount S := by
  rw [rightDistribCount_def, rightDistribCount_def, rightDistribCount_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b, c⟩, h⟩ ↦
        ⟨⟨⟨a.1, b.1, c.1⟩, (Prod.isRightDistribTriple_iff.mp h).1⟩,
          ⟨⟨a.2, b.2, c.2⟩, (Prod.isRightDistribTriple_iff.mp h).2⟩⟩
      invFun := fun ⟨⟨⟨a₁, b₁, c₁⟩, h₁⟩, ⟨⟨a₂, b₂, c₂⟩, h₂⟩⟩ ↦
        ⟨⟨(a₁, a₂), (b₁, b₂), (c₁, c₂)⟩, Prod.isRightDistribTriple_iff.mpr ⟨h₁, h₂⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨⟨_, _, _⟩, _⟩⟩ ↦ rfl }

/-- `leftDistribDegree` is multiplicative across direct products. -/
@[simp]
lemma leftDistribDegree_prod :
    leftDistribDegree (R × S) = leftDistribDegree R * leftDistribDegree S := by
  rw [leftDistribDegree_def, leftDistribDegree_def, leftDistribDegree_def, leftDistribCount_prod,
    Nat.card_prod, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

/-- `rightDistribDegree` is multiplicative across direct products. -/
@[simp]
lemma rightDistribDegree_prod :
    rightDistribDegree (R × S) = rightDistribDegree R * rightDistribDegree S := by
  rw [rightDistribDegree_def, rightDistribDegree_def, rightDistribDegree_def,
    rightDistribCount_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul, mul_pow,
    div_mul_div_comm]

end DualityIsoProd

section FiniteBounds

variable {R : Type*} [Add R] [Mul R] [Fintype R]

/-- The number of left-distributive triples in a finite structure $R$ is at most $|R|^3$. -/
lemma leftDistribCount_le_card_pow_three : leftDistribCount R ≤ Fintype.card R ^ 3 := by
  rw [leftDistribCount_def, ← natCard_triple_eq_card_pow_three R]
  exact Finite.card_subtype_le _

/-- The number of right-distributive triples in a finite structure $R$ is at most $|R|^3$. -/
lemma rightDistribCount_le_card_pow_three : rightDistribCount R ≤ Fintype.card R ^ 3 := by
  rw [rightDistribCount_def, ← natCard_triple_eq_card_pow_three R]
  exact Finite.card_subtype_le _

/-- In a finite structure $R$, every triple in $R^3$ is left-distributive (so
`leftDistribCount R = |R|^3`) if and only if $R$ satisfies `LeftDistribClass`. -/
lemma leftDistribCount_eq_card_pow_three_iff :
    leftDistribCount R = Fintype.card R ^ 3 ↔ LeftDistribClass R := by
  rw [leftDistribCount_def, ← natCard_triple_eq_card_pow_three R,
    leftDistribClass_iff_forall_isLeftDistribTriple]
  constructor
  · intro h a b c
    by_contra habc
    exact (Finite.card_subtype_lt (x := (a, b, c)) habc).ne h
  · intro h
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun t ↦ h t.1 t.2.1 t.2.2)

/-- In a finite structure $R$, every triple in $R^3$ is right-distributive (so
`rightDistribCount R = |R|^3`) if and only if $R$ satisfies `RightDistribClass`. -/
lemma rightDistribCount_eq_card_pow_three_iff :
    rightDistribCount R = Fintype.card R ^ 3 ↔ RightDistribClass R := by
  rw [rightDistribCount_def, ← natCard_triple_eq_card_pow_three R,
    rightDistribClass_iff_forall_isRightDistribTriple]
  constructor
  · intro h a b c
    by_contra habc
    exact (Finite.card_subtype_lt (x := (a, b, c)) habc).ne h
  · intro h
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun t ↦ h t.1 t.2.1 t.2.2)

end FiniteBounds

section DegreeProperties

variable {R : Type*} [Add R] [Mul R] [Finite R] [Nonempty R]

/-- On a nonempty finite structure $R$, the left distribution degree is nonnegative. -/
lemma leftDistribDegree_nonneg : 0 ≤ leftDistribDegree R := by
  let _ := Fintype.ofFinite R
  rw [leftDistribDegree_eq_div_fintypeCard]
  exact div_nonneg (Nat.cast_nonneg _) (card_pow_three_pos R).le

/-- On a nonempty finite structure $R$, the right distribution degree is nonnegative. -/
lemma rightDistribDegree_nonneg : 0 ≤ rightDistribDegree R := by
  let _ := Fintype.ofFinite R
  rw [rightDistribDegree_eq_div_fintypeCard]
  exact div_nonneg (Nat.cast_nonneg _) (card_pow_three_pos R).le

/-- On a nonempty finite structure $R$, the left distribution degree is at most $1$. -/
lemma leftDistribDegree_le_one : leftDistribDegree R ≤ 1 := by
  let _ := Fintype.ofFinite R
  rw [leftDistribDegree_eq_div_fintypeCard, div_le_one (card_pow_three_pos R)]
  exact_mod_cast leftDistribCount_le_card_pow_three (R := R)

/-- On a nonempty finite structure $R$, the right distribution degree is at most $1$. -/
lemma rightDistribDegree_le_one : rightDistribDegree R ≤ 1 := by
  let _ := Fintype.ofFinite R
  rw [rightDistribDegree_eq_div_fintypeCard, div_le_one (card_pow_three_pos R)]
  exact_mod_cast rightDistribCount_le_card_pow_three (R := R)

/-- On a nonempty finite structure $R$, the left distribution degree equals $1$ if and only if $R$
is left-distributive. -/
lemma leftDistribDegree_eq_one_iff : leftDistribDegree R = 1 ↔ LeftDistribClass R := by
  let _ := Fintype.ofFinite R
  rw [leftDistribDegree_eq_div_fintypeCard, div_eq_one_iff_eq (card_pow_three_pos R).ne',
    ← Nat.cast_pow, Nat.cast_inj, leftDistribCount_eq_card_pow_three_iff]

/-- On a nonempty finite structure $R$, the left distribution degree is strictly less than $1$ if
and only if $R$ is not left-distributive. -/
lemma leftDistribDegree_lt_one_iff : leftDistribDegree R < 1 ↔ ¬ LeftDistribClass R := by
  rw [lt_iff_le_and_ne, and_iff_right leftDistribDegree_le_one, Ne, leftDistribDegree_eq_one_iff]

/-- On a nonempty finite structure $R$, the right distribution degree equals $1$ if and only if $R$
is right-distributive. -/
lemma rightDistribDegree_eq_one_iff : rightDistribDegree R = 1 ↔ RightDistribClass R := by
  let _ := Fintype.ofFinite R
  rw [rightDistribDegree_eq_div_fintypeCard, div_eq_one_iff_eq (card_pow_three_pos R).ne',
    ← Nat.cast_pow, Nat.cast_inj, rightDistribCount_eq_card_pow_three_iff]

/-- On a nonempty finite structure $R$, the right distribution degree is strictly less than $1$ if
and only if $R$ is not right-distributive. -/
lemma rightDistribDegree_lt_one_iff : rightDistribDegree R < 1 ↔ ¬ RightDistribClass R := by
  rw [lt_iff_le_and_ne, and_iff_right rightDistribDegree_le_one, Ne, rightDistribDegree_eq_one_iff]

end DegreeProperties

end DistribCountsAndDegrees

section DefectAndFibers

variable {R : Type*} [AddCommGroup R] [Mul R] [RightDistribClass R]

private lemma zero_mul_of_rightDistrib (x : R) : 0 * x = 0 := by
  have h : 0 * x + 0 * x = 0 * x + 0 := by rw [← add_mul, add_zero, add_zero]
  exact add_left_cancel h

/-- For fixed $b, c \in R$ in an additive commutative group with right-distributive
multiplication, the map $a \mapsto a(b + c) - (ab + ac)$ is an additive group endomorphism
measuring the left-distributivity defect at $(b, c)$. -/
def leftDistribDefectHom (b c : R) : R →+ R where
  toFun a := a * (b + c) - (a * b + a * c)
  map_zero' := by simp only [zero_mul_of_rightDistrib, add_zero, sub_self]
  map_add' a₁ a₂ := by
    simp only [add_mul]
    abel

/-- Definitional equality for `leftDistribDefectHom`. -/
lemma leftDistribDefectHom_def (b c : R) :
    (leftDistribDefectHom b c : R → R) = fun a ↦ a * (b + c) - (a * b + a * c) :=
  rfl

/-- Evaluation of `leftDistribDefectHom b c` at $a \in R$. -/
@[simp, grind =]
lemma leftDistribDefectHom_apply (b c a : R) :
    leftDistribDefectHom b c a = a * (b + c) - (a * b + a * c) :=
  rfl

/-- The additive subgroup of elements $a \in R$ forming a left-distributive triple $(a, b, c)$
with a fixed pair $(b, c) \in R^2$, realized as the kernel of `leftDistribDefectHom b c`. -/
def leftDistribFiber (b c : R) : AddSubgroup R :=
  (leftDistribDefectHom b c).ker

/-- Definitional equality for `leftDistribFiber`. -/
lemma leftDistribFiber_def (b c : R) :
    leftDistribFiber b c = (leftDistribDefectHom b c).ker :=
  rfl

/-- Membership in `leftDistribFiber b c` is equivalent to `IsLeftDistribTriple a b c`. -/
@[simp, grind =]
lemma mem_leftDistribFiber_iff {b c a : R} :
    a ∈ leftDistribFiber b c ↔ IsLeftDistribTriple a b c := by
  rw [leftDistribFiber_def, AddMonoidHom.mem_ker, leftDistribDefectHom_apply, sub_eq_zero,
    isLeftDistribTriple_iff]

end DefectAndFibers

/-- The global left-distributive subgroup of $R$, consisting of elements $a \in R$ such that
$a(b + c) = ab + ac$ for all $b, c \in R$. -/
def leftDistribSubgroup (R : Type*) [AddCommGroup R] [Mul R] [RightDistribClass R] :
    AddSubgroup R :=
  ⨅ p : R × R, leftDistribFiber p.1 p.2

/-- Definitional equality for `leftDistribSubgroup`. -/
lemma leftDistribSubgroup_def (R : Type*) [AddCommGroup R] [Mul R] [RightDistribClass R] :
    leftDistribSubgroup R = ⨅ p : R × R, leftDistribFiber p.1 p.2 :=
  rfl

section DefectAndFibers

variable {R : Type*} [AddCommGroup R] [Mul R] [RightDistribClass R]

/-- An element $a \in R$ belongs to `leftDistribSubgroup R` if and only if $(a, b, c)$ is
left-distributive for all $b, c \in R$. -/
@[simp, grind =]
lemma mem_leftDistribSubgroup_iff {a : R} :
    a ∈ leftDistribSubgroup R ↔ ∀ b c : R, IsLeftDistribTriple a b c := by
  rw [leftDistribSubgroup_def, AddSubgroup.mem_iInf]
  simp only [Prod.forall, mem_leftDistribFiber_iff]

/-- The global left-distributive subgroup is contained in every pointwise fiber subgroup. -/
lemma leftDistribSubgroup_le_leftDistribFiber (b c : R) :
    leftDistribSubgroup R ≤ leftDistribFiber b c :=
  iInf_le (fun p : R × R ↦ leftDistribFiber p.1 p.2) (b, c)

/-- The left-distributive subgroup equals $\top$ if and only if $R$ satisfies
`LeftDistribClass`. -/
lemma leftDistribSubgroup_eq_top_iff : leftDistribSubgroup R = ⊤ ↔ LeftDistribClass R := by
  rw [AddSubgroup.eq_top_iff', leftDistribClass_iff_forall_isLeftDistribTriple]
  simp only [mem_leftDistribSubgroup_iff]

section FiniteFiberBounds

variable [Fintype R]

/-- In a finite right-distributive additive commutative group $R$, the number of left-distributive
triples equals the sum of the cardinalities of the fiber subgroups `leftDistribFiber b c` over all
$(b, c) \in R \times R$. -/
lemma leftDistribCount_eq_sum_card_fiber :
    leftDistribCount R = ∑ p : R × R, Nat.card (leftDistribFiber p.1 p.2) := by
  rw [leftDistribCount_def, ← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b, c⟩, h⟩ ↦ ⟨(b, c), ⟨a, mem_leftDistribFiber_iff.mpr h⟩⟩
      invFun := fun ⟨⟨b, c⟩, ⟨a, h⟩⟩ ↦ ⟨(a, b, c), mem_leftDistribFiber_iff.mp h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

/-- Every finite right-distributive additive commutative group $R$ has at least $|R|^2$
left-distributive triples. -/
lemma card_sq_le_leftDistribCount : Fintype.card R ^ 2 ≤ leftDistribCount R := by
  rw [leftDistribCount_eq_sum_card_fiber]
  calc
    Fintype.card R ^ 2 = ∑ p : R × R, 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul, mul_one, sq]
    _ ≤ ∑ p : R × R, Nat.card (leftDistribFiber p.1 p.2) :=
      Finset.sum_le_sum fun p _ ↦ Nat.succ_le_of_lt Nat.card_pos

/-- In any finite right-distributive additive commutative group $R$, the left distribution degree
is bounded below by $|R|^{-1}$. -/
lemma inv_card_le_leftDistribDegree : (Fintype.card R : ℚ)⁻¹ ≤ leftDistribDegree R := by
  have hcard : (0 : ℚ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  rw [leftDistribDegree_eq_div_fintypeCard]
  calc
    (Fintype.card R : ℚ)⁻¹ = (Fintype.card R : ℚ) ^ 2 / (Fintype.card R : ℚ) ^ 3 := by
      rw [eq_div_iff (pow_ne_zero 3 hcard.ne'),
        show (Fintype.card R : ℚ) ^ 3 = (Fintype.card R : ℚ) * (Fintype.card R : ℚ) ^ 2 by ring,
        inv_mul_cancel_left₀ hcard.ne']
    _ ≤ (leftDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3 := by
      refine div_le_div_of_nonneg_right ?_ (pow_pos hcard 3).le
      exact_mod_cast card_sq_le_leftDistribCount (R := R)

end FiniteFiberBounds

/-- In any finite right-distributive additive commutative group $R$, the left distribution degree
is strictly positive. -/
lemma leftDistribDegree_pos [Finite R] : 0 < leftDistribDegree R := by
  let _ := Fintype.ofFinite R
  exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    inv_card_le_leftDistribDegree

end DefectAndFibers

section DistribWitnesses

/-- Type synonym for $R$ equipped with the left-projection multiplication $a * b = a$, retaining
the underlying additive structure of $R$. -/
structure LeftProjMul (R : Type*) where
  /-- Wraps an element of $R$ into `LeftProjMul R`. -/
  toLeftProj ::
  /-- Unwraps an element of `LeftProjMul R` back to $R$. -/
  ofLeftProj : R

namespace LeftProjMul

section Equiv

variable {R : Type*}

/-- Unwrapping `toLeftProj x` recovers $x$. -/
lemma ofLeftProj_toLeftProj (x : R) : (toLeftProj x : LeftProjMul R).ofLeftProj = x :=
  rfl

/-- Wrapping `x.ofLeftProj` recovers `x`. -/
@[simp, grind =]
lemma toLeftProj_ofLeftProj (x : LeftProjMul R) : toLeftProj x.ofLeftProj = x :=
  rfl

/-- The unwrapping projection `ofLeftProj` is injective. -/
lemma ofLeftProj_injective : Function.Injective (ofLeftProj : LeftProjMul R → R) :=
  Function.LeftInverse.injective toLeftProj_ofLeftProj

/-- Extensionality for `LeftProjMul R` via the underlying carrier $R$. -/
@[ext]
protected theorem ext {x y : LeftProjMul R} (h : x.ofLeftProj = y.ofLeftProj) : x = y :=
  ofLeftProj_injective h

/-- Canonical equivalence between `LeftProjMul R` and the underlying type $R$. -/
def equiv (R : Type*) : LeftProjMul R ≃ R where
  toFun := ofLeftProj
  invFun := toLeftProj
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `LeftProjMul.equiv R` unwraps via `ofLeftProj`. -/
@[simp]
lemma equiv_apply (x : LeftProjMul R) : equiv R x = x.ofLeftProj :=
  rfl

/-- Applying `(LeftProjMul.equiv R).symm` wraps via `toLeftProj`. -/
@[simp]
lemma equiv_symm_apply (x : R) : (equiv R).symm x = toLeftProj x :=
  rfl

/-- `LeftProjMul R` inherits nonemptiness from $R$. -/
instance instNonempty [Nonempty R] : Nonempty (LeftProjMul R) :=
  Nonempty.map toLeftProj inferInstance

/-- `LeftProjMul R` inherits nontriviality from $R$. -/
instance instNontrivial [Nontrivial R] : Nontrivial (LeftProjMul R) :=
  (equiv R).nontrivial

/-- `LeftProjMul R` inherits `Subsingleton` from $R$. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (LeftProjMul R) :=
  (equiv R).subsingleton

/-- `LeftProjMul R` inherits `Unique` from $R$. -/
instance instUnique [Unique R] : Unique (LeftProjMul R) :=
  (equiv R).unique

/-- `LeftProjMul R` inherits decidable equality from $R$. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (LeftProjMul R) :=
  (equiv R).decidableEq

/-- `LeftProjMul R` inherits `Fintype` structure from $R$. -/
instance instFintype [Fintype R] : Fintype (LeftProjMul R) :=
  Fintype.ofEquiv R (equiv R).symm

/-- `LeftProjMul R` inherits `Finite` from $R$. -/
instance instFinite [Finite R] : Finite (LeftProjMul R) :=
  Finite.of_equiv R (equiv R).symm

/-- `LeftProjMul R` has the same `Fintype.card` as $R$. -/
@[simp]
lemma card_eq [Fintype R] : Fintype.card (LeftProjMul R) = Fintype.card R :=
  Fintype.card_congr (equiv R)

/-- `LeftProjMul R` has the same `Nat.card` as $R$. -/
@[simp]
lemma natCard_eq : Nat.card (LeftProjMul R) = Nat.card R :=
  Nat.card_congr (equiv R)

end Equiv

section Additive

variable {R : Type*}

/-- `LeftProjMul R` inherits `Zero` from $R$. -/
instance instZero [Zero R] : Zero (LeftProjMul R) where
  zero := toLeftProj 0

/-- `LeftProjMul R` inherits `Add` from $R$. -/
instance instAdd [Add R] : Add (LeftProjMul R) where
  add x y := toLeftProj (x.ofLeftProj + y.ofLeftProj)

/-- `LeftProjMul R` inherits `Neg` from $R$. -/
instance instNeg [Neg R] : Neg (LeftProjMul R) where
  neg x := toLeftProj (-x.ofLeftProj)

/-- `LeftProjMul R` inherits `Sub` from $R$. -/
instance instSub [Sub R] : Sub (LeftProjMul R) where
  sub x y := toLeftProj (x.ofLeftProj - y.ofLeftProj)

/-- `LeftProjMul R` inherits scalar multiplication from $R$. -/
instance instSMul {M : Type*} [SMul M R] : SMul M (LeftProjMul R) where
  smul c x := toLeftProj (c • x.ofLeftProj)

/-- `LeftProjMul R` inherits `AddMonoid` from $R$. -/
instance instAddMonoid [AddMonoid R] : AddMonoid (LeftProjMul R) :=
  ofLeftProj_injective.addMonoid ofLeftProj rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `LeftProjMul R` inherits `AddCommMonoid` from $R$. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (LeftProjMul R) :=
  ofLeftProj_injective.addCommMonoid ofLeftProj rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `LeftProjMul R` inherits `AddGroup` from $R$. -/
instance instAddGroup [AddGroup R] : AddGroup (LeftProjMul R) :=
  ofLeftProj_injective.addGroup ofLeftProj rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `LeftProjMul R` inherits `AddCommGroup` from $R$. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (LeftProjMul R) :=
  ofLeftProj_injective.addCommGroup ofLeftProj rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unwrapping `0` in `LeftProjMul R` yields `0` in $R$. -/
@[simp, grind =]
lemma ofLeftProj_zero [Zero R] : (0 : LeftProjMul R).ofLeftProj = 0 :=
  rfl

/-- Wrapping `0` from $R$ yields `0` in `LeftProjMul R`. -/
@[simp, grind =]
lemma toLeftProj_zero [Zero R] : toLeftProj (0 : R) = 0 :=
  rfl

/-- `ofLeftProj` preserves addition. -/
@[simp, grind =]
lemma ofLeftProj_add [Add R] (x y : LeftProjMul R) :
    (x + y).ofLeftProj = x.ofLeftProj + y.ofLeftProj :=
  rfl

/-- `toLeftProj` preserves addition. -/
@[simp, grind =]
lemma toLeftProj_add [Add R] (x y : R) :
    toLeftProj (x + y) = toLeftProj x + toLeftProj y :=
  rfl

/-- `ofLeftProj` preserves negation. -/
@[simp, grind =]
lemma ofLeftProj_neg [Neg R] (x : LeftProjMul R) : (-x).ofLeftProj = -x.ofLeftProj :=
  rfl

/-- `toLeftProj` preserves negation. -/
@[simp, grind =]
lemma toLeftProj_neg [Neg R] (x : R) : toLeftProj (-x) = -toLeftProj x :=
  rfl

/-- `ofLeftProj` preserves subtraction. -/
@[simp, grind =]
lemma ofLeftProj_sub [Sub R] (x y : LeftProjMul R) :
    (x - y).ofLeftProj = x.ofLeftProj - y.ofLeftProj :=
  rfl

/-- `toLeftProj` preserves subtraction. -/
@[simp, grind =]
lemma toLeftProj_sub [Sub R] (x y : R) :
    toLeftProj (x - y) = toLeftProj x - toLeftProj y :=
  rfl

/-- `ofLeftProj` commutes with scalar multiplication. -/
@[simp, grind =]
lemma ofLeftProj_smul {M : Type*} [SMul M R] (c : M) (x : LeftProjMul R) :
    (c • x).ofLeftProj = c • x.ofLeftProj :=
  rfl

/-- `toLeftProj` commutes with scalar multiplication. -/
@[simp, grind =]
lemma toLeftProj_smul {M : Type*} [SMul M R] (c : M) (x : R) :
    toLeftProj (c • x) = c • toLeftProj x :=
  rfl

end Additive

section Multiplication

variable {R : Type*}

/-- Left-projection multiplication on `LeftProjMul R`, defined by $a * b = a$. -/
instance instMul : Mul (LeftProjMul R) where
  mul a _ := a

/-- Left-projection multiplication on `LeftProjMul R` is right-distributive over any addition on
$R$, since $(a + b) * c = a + b = a * c + b * c$. -/
instance instRightDistribClass [Add R] : RightDistribClass (LeftProjMul R) where
  right_distrib _ _ _ := rfl

end Multiplication

end LeftProjMul

/-- Multiplication in `LeftProjMul R` projects onto the left factor: $a * b = a$. -/
@[simp, grind =]
lemma leftProjMul_mul {R : Type*} (a b : LeftProjMul R) : a * b = a :=
  rfl

/-- Positive witness on the nontrivial ring $\mathbb{Z}/2\mathbb{Z}$: $(1, 1, 1)$ is a
left-distributive triple. -/
theorem isLeftDistribTriple_zmodTwo : IsLeftDistribTriple (1 : ZMod 2) 1 1 :=
  LeftDistribClass.isLeftDistribTriple 1 1 1

/-- Positive witness on the nontrivial ring $\mathbb{Z}/2\mathbb{Z}$: $(1, 1, 1)$ is a
right-distributive triple. -/
theorem isRightDistribTriple_zmodTwo : IsRightDistribTriple (1 : ZMod 2) 1 1 :=
  RightDistribClass.isRightDistribTriple 1 1 1

/-- Negative witness on the nontrivial right-distributive structure `LeftProjMul (ZMod 2)`:
the triple `(toLeftProj 1, 0, 0)` fails left distributivity. -/
theorem not_isLeftDistribTriple_leftProjMul_zmodTwo :
    ¬ IsLeftDistribTriple (LeftProjMul.toLeftProj (1 : ZMod 2)) 0 0 := by
  intro h100
  rw [isLeftDistribTriple_iff, leftProjMul_mul, leftProjMul_mul, LeftProjMul.ext_iff,
    LeftProjMul.ofLeftProj_add, LeftProjMul.ofLeftProj_toLeftProj] at h100
  exact absurd h100 (by decide)

/-- Negative witness on the nontrivial left-distributive structure `(LeftProjMul (ZMod 2))ᵐᵒᵖ`:
the opposite triple `(op 0, op 0, op (toLeftProj 1))` fails right distributivity. -/
theorem not_isRightDistribTriple_mulOpposite_leftProjMul_zmodTwo :
    ¬ IsRightDistribTriple
      (MulOpposite.op (0 : LeftProjMul (ZMod 2)))
      (MulOpposite.op (0 : LeftProjMul (ZMod 2)))
      (MulOpposite.op (LeftProjMul.toLeftProj (1 : ZMod 2))) := by
  rw [isRightDistribTriple_op_iff]
  exact not_isLeftDistribTriple_leftProjMul_zmodTwo

/-- The ring $\mathbb{Z}/2\mathbb{Z}$ has left distribution degree equal to $1$. -/
theorem leftDistribDegree_zmod_two : leftDistribDegree (ZMod 2) = 1 :=
  leftDistribDegree_eq_one_iff.mpr inferInstance

/-- Equipping $\mathbb{Z}/2\mathbb{Z}$ with left-projection multiplication $a * b = a$ yields a
right-distributive structure that fails left distributivity. -/
theorem not_leftDistribClass_leftProjMul_zmod_two :
    ¬ LeftDistribClass (LeftProjMul (ZMod 2)) :=
  fun _ ↦ not_isLeftDistribTriple_leftProjMul_zmodTwo
    (LeftDistribClass.isLeftDistribTriple _ _ _)

/-- Equipping $\mathbb{Z}/2\mathbb{Z}$ with left-projection multiplication $a * b = a$ yields
exactly $4$ left-distributive triples out of $8$. -/
theorem leftDistribCount_leftProjMul_zmod_two :
    leftDistribCount (LeftProjMul (ZMod 2)) = 4 := by
  rw [leftDistribCount_eq_sum_card_fiber]
  have hxx : ∀ x : ZMod 2, x = x + x ↔ x = 0 := by decide
  have hfiber : ∀ p : LeftProjMul (ZMod 2) × LeftProjMul (ZMod 2),
      Nat.card (leftDistribFiber p.1 p.2) = 1 := by
    intro p
    have hbot : leftDistribFiber p.1 p.2 = ⊥ := by
      ext a
      simp only [mem_leftDistribFiber_iff, AddSubgroup.mem_bot, isLeftDistribTriple_iff,
        leftProjMul_mul, LeftProjMul.ext_iff, LeftProjMul.ofLeftProj_add,
        LeftProjMul.ofLeftProj_zero, hxx]
    rw [hbot]
    exact Nat.card_unique
  calc
    ∑ p : LeftProjMul (ZMod 2) × LeftProjMul (ZMod 2), Nat.card (leftDistribFiber p.1 p.2)
      = ∑ p : LeftProjMul (ZMod 2) × LeftProjMul (ZMod 2), 1 :=
          Finset.sum_congr rfl fun p _ ↦ hfiber p
    _ = 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            LeftProjMul.card_eq, ZMod.card 2, smul_eq_mul]

/-- Equipping $\mathbb{Z}/2\mathbb{Z}$ with left-projection multiplication $a * b = a$ yields left
distribution degree equal to $1 / 2$. -/
theorem leftDistribDegree_leftProjMul_zmod_two :
    leftDistribDegree (LeftProjMul (ZMod 2)) = 1 / 2 := by
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_leftProjMul_zmod_two,
    LeftProjMul.card_eq, ZMod.card 2]
  push_cast
  ring

/-- Equipping $\mathbb{Z}/2\mathbb{Z}$ with left-projection multiplication $a * b = a$ yields left
distribution degree strictly less than $1$. -/
theorem leftDistribDegree_leftProjMul_zmod_two_lt_one :
    leftDistribDegree (LeftProjMul (ZMod 2)) < 1 :=
  leftDistribDegree_lt_one_iff.mpr not_leftDistribClass_leftProjMul_zmod_two

/-- Positive witness: there exists a nontrivial finite additive-multiplicative structure whose
left distribution degree equals $1$. -/
theorem exists_nontrivial_leftDistribDegree_eq_one :
    ∃ (R : Type) (instAdd : Add R) (instMul : Mul R) (instFin : Fintype R),
      @Fintype.card R instFin = 2 ∧ Nontrivial R ∧
        @leftDistribDegree R instAdd instMul = 1 :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, ZMod.card 2, inferInstance,
    leftDistribDegree_zmod_two⟩

/-- Negative witness: there exists a nontrivial finite additive commutative group of cardinality
$2$ equipped with a right-distributive multiplication having $4$ left-distributive triples and
left distribution degree equal to $1 / 2 < 1$. -/
theorem exists_nontrivial_leftDistribDegree_lt_one :
    ∃ (R : Type) (instAdd : AddCommGroup R) (instMul : Mul R) (instFin : Fintype R),
      @RightDistribClass R instMul instAdd.toAdd ∧
      @Fintype.card R instFin = 2 ∧ Nontrivial R ∧
      @leftDistribCount R instAdd.toAdd instMul = 4 ∧
      @leftDistribDegree R instAdd.toAdd instMul = 1 / 2 ∧
      @leftDistribDegree R instAdd.toAdd instMul < 1 :=
  ⟨LeftProjMul (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance,
    LeftProjMul.card_eq.trans (ZMod.card 2), inferInstance,
    leftDistribCount_leftProjMul_zmod_two, leftDistribDegree_leftProjMul_zmod_two,
    leftDistribDegree_leftProjMul_zmod_two_lt_one⟩

end DistribWitnesses

end DistribDegree
