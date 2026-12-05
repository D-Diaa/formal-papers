module

public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive

/-!
# Lattice-Ordered Algebras, Relative Uniform Convergence, and Kelley Subnets

General theory of lattice-ordered algebras ($l$-algebras, $d$-algebras, left/right/two-sided
straight $l$-algebras, trivial multiplication `WithZeroMul`, opposite multiplication `MulOpposite`,
and left/right/two-sided order-continuous multiplication), nilpotent-free associative rings,
relative uniform ($\mathrm{r}$-) convergence and continuity, Kelley subnets and compactness subnet
extraction, sequential order continuity, convergence of order-bounded pairwise disjoint sequences,
Archimedean normed vector lattices, and automatic order boundedness of order-continuous linear
operators.

## Main declarations

- `VectorLattice.IsLAlgebra`, `VectorLattice.IsDAlgebra`,
  `VectorLattice.IsRightStraightLAlgebra`, `VectorLattice.IsLeftStraightLAlgebra`,
  `VectorLattice.IsStraightLAlgebra`, `VectorLattice.WithZeroMul`
- `VectorLattice.npowPlus`, `VectorLattice.forall_npowPlus_eq_zero_iff_mul_self`,
  `VectorLattice.isReduced_iff_mul_self_eq_zero`
- `VectorLattice.IsRightOrderContinuousMul`, `VectorLattice.IsLeftOrderContinuousMul`,
  `VectorLattice.IsOrderContinuousMul`, `VectorLattice.OrderTendsto.mul_const`,
  `VectorLattice.OrderTendsto.const_mul`
- `VectorLattice.RelUniformTendsto`, `VectorLattice.RelUniformTendsto.orderTendsto`,
  `VectorLattice.IsRelUniformContinuous`, `PositiveLinearMap.isRelUniformContinuous`,
  `LinearMap.IsRegular.isRelUniformContinuous`
- `VectorLattice.IsKelleySubnet`, `IsCompact.exists_kelleySubnet_tendsto`,
  `VectorLattice.IsSeqOrderContinuous`, `VectorLattice.orderTendsto_zero_of_sum_abs_le`,
  `VectorLattice.orderTendsto_zero_of_disjoint_bdd`, `HasSolidNorm.toIsArchimedeanLatticeGroup`,
  `VectorLattice.le_zero_of_forall_le_of_orderTendsto_zero`,
  `VectorLattice.isOrderBounded_of_isOrderContinuous_linearMap`,
  `LinearMap.isOrderBounded_of_isOrderContinuous`
-/

@[expose] public section
open scoped Function

namespace MulOpposite
section LatticeLift
variable {α : Type*}
/-- Binary supremum on `αᵐᵒᵖ` lifted from `α`. -/
instance instSup [Max α] : Max αᵐᵒᵖ := ⟨fun a b ↦ op (a.unop ⊔ b.unop)⟩

/-- Binary infimum on `αᵐᵒᵖ` lifted from `α`. -/
instance instInf [Min α] : Min αᵐᵒᵖ := ⟨fun a b ↦ op (a.unop ⊓ b.unop)⟩

@[simp, grind =] lemma unop_sup [Max α] (a b : αᵐᵒᵖ) : (a ⊔ b).unop = a.unop ⊔ b.unop := rfl

@[simp, grind =] lemma op_sup [Max α] (a b : α) : op (a ⊔ b) = op a ⊔ op b := rfl

@[simp, grind =] lemma unop_inf [Min α] (a b : αᵐᵒᵖ) : (a ⊓ b).unop = a.unop ⊓ b.unop := rfl

@[simp, grind =] lemma op_inf [Min α] (a b : α) : op (a ⊓ b) = op a ⊓ op b := rfl

/-- Lattice structure on `αᵐᵒᵖ` extending `MulOpposite`'s lifted `PartialOrder`. -/
instance instLattice [Lattice α] : Lattice αᵐᵒᵖ :=
  { (inferInstance : PartialOrder αᵐᵒᵖ) with
    sup := fun a b ↦ op (a.unop ⊔ b.unop), inf := fun a b ↦ op (a.unop ⊓ b.unop)
    le_sup_left := fun _ _ ↦ unop_le_unop.mp le_sup_left
    le_sup_right := fun _ _ ↦ unop_le_unop.mp le_sup_right
    sup_le := fun _ _ _ h₁ h₂ ↦
      unop_le_unop.mp (sup_le (unop_le_unop.mpr h₁) (unop_le_unop.mpr h₂))
    inf_le_left := fun _ _ ↦ unop_le_unop.mp inf_le_left
    inf_le_right := fun _ _ ↦ unop_le_unop.mp inf_le_right
    le_inf := fun _ _ _ h₁ h₂ ↦
      unop_le_unop.mp (le_inf (unop_le_unop.mpr h₁) (unop_le_unop.mpr h₂)) }

@[simp, grind =] lemma unop_posPart [AddGroup α] [Lattice α] (a : αᵐᵒᵖ) : a⁺.unop = a.unop⁺ := by
  rw [posPart_def, posPart_def, unop_sup, unop_zero]

@[simp, grind =] lemma op_posPart [AddGroup α] [Lattice α] (a : α) : op a⁺ = (op a)⁺ :=
  unop_injective (unop_posPart (op a)).symm

@[simp, grind =] lemma unop_negPart [AddGroup α] [Lattice α] (a : αᵐᵒᵖ) : a⁻.unop = a.unop⁻ := by
  rw [negPart_def, negPart_def, unop_sup, unop_neg, unop_zero]

@[simp, grind =] lemma op_negPart [AddGroup α] [Lattice α] (a : α) : op a⁻ = (op a)⁻ :=
  unop_injective (unop_negPart (op a)).symm

@[simp, grind =] lemma unop_abs [AddGroup α] [Lattice α] (a : αᵐᵒᵖ) : |a|.unop = |a.unop| := by
  rw [abs, abs, unop_sup, unop_neg]

@[simp, grind =] lemma op_abs [AddGroup α] [Lattice α] (a : α) : op |a| = |op a| :=
  unop_injective (unop_abs (op a)).symm

/-- Nonnegative scalar monotonicity lifts from `α` to `αᵐᵒᵖ`. -/
instance instPosSMulMono {R : Type*} [Zero R] [Preorder R] [Preorder α] [SMul R α]
    [PosSMulMono R α] : PosSMulMono R αᵐᵒᵖ where
  smul_le_smul_of_nonneg_left _ hr _ _ hab :=
    unop_le_unop.mp (smul_le_smul_of_nonneg_left (unop_le_unop.mpr hab) hr)

/-- `ZeroLEOneClass` lifts from `α` to `αᵐᵒᵖ`. -/
instance instZeroLEOneClass [Zero α] [One α] [Preorder α] [ZeroLEOneClass α] :
    ZeroLEOneClass αᵐᵒᵖ := ⟨unop_le_unop.mp (zero_le_one (α := α))⟩

/-- `IsArchimedeanLatticeGroup` lifts from `α` to `αᵐᵒᵖ`. -/
instance instIsArchimedeanLatticeGroup [AddMonoid α] [Preorder α] [IsArchimedeanLatticeGroup α] :
    IsArchimedeanLatticeGroup αᵐᵒᵖ where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb := unop_injective <|
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (unop_le_unop.mpr hx) (unop_le_unop.mpr hy) fun n ↦ unop_le_unop.mpr (hb n)
end LatticeLift
end MulOpposite

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### $l$-Algebras, $d$-Algebras, and Straight $l$-Algebras -/

section LAlgebra
/-- A (not necessarily unital) lattice-ordered ring `E` is an *$l$-algebra* if products of
nonnegative elements are nonnegative. -/
class IsLAlgebra (E : Type*) [NonUnitalRing E] [Lattice E] : Prop where
  /-- Products of nonnegative elements are nonnegative. -/
  mul_nonneg : ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y

@[simp, grind =] theorem isLAlgebra_iff {E : Type*} [NonUnitalRing E] [Lattice E] :
    IsLAlgebra E ↔ ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y :=
  ⟨fun h ↦ h.mul_nonneg, fun h ↦ ⟨h⟩⟩

/-- `ℝ` is an $l$-algebra under its standard order and multiplication. -/
instance instIsLAlgebraReal : IsLAlgebra ℝ := ⟨fun _ _ hx hy ↦ _root_.mul_nonneg hx hy⟩

/-- Binary products of $l$-algebras are $l$-algebras under coordinatewise operations. -/
instance instIsLAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F] [IsLAlgebra F]
    [NonUnitalRing G] [Lattice G] [IsLAlgebra G] : IsLAlgebra (F × G) where
  mul_nonneg _ _ hx hy := ⟨IsLAlgebra.mul_nonneg hx.1 hy.1, IsLAlgebra.mul_nonneg hx.2 hy.2⟩

/-- Every $f$-algebra is an $l$-algebra. -/
instance (priority := 100) IsFAlgebra.toIsLAlgebra {F : Type*} [NonUnitalRing F] [Lattice F]
    [IsFAlgebra F] : IsLAlgebra F := ⟨IsFAlgebra.mul_nonneg⟩

/-- The multiplicative opposite `Eᵐᵒᵖ` of an $l$-algebra `E` is an $l$-algebra. -/
instance _root_.MulOpposite.instIsLAlgebra {E : Type*} [NonUnitalRing E] [Lattice E]
    [IsLAlgebra E] : IsLAlgebra Eᵐᵒᵖ where
  mul_nonneg _ _ hx hy := MulOpposite.unop_nonneg.mp
    (IsLAlgebra.mul_nonneg (MulOpposite.unop_nonneg.mpr hy) (MulOpposite.unop_nonneg.mpr hx))

namespace IsLAlgebra
variable {E : Type*} [NonUnitalRing E] [Lattice E] [IsOrderedAddMonoid E] [IsLAlgebra E]
/-- Left multiplication by a nonnegative element in an $l$-algebra is monotone. -/
theorem mul_mono_left {a b c : E} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h := IsLAlgebra.mul_nonneg ha (sub_nonneg.mpr hbc); rwa [mul_sub, sub_nonneg] at h

/-- Right multiplication by a nonnegative element in an $l$-algebra is monotone. -/
theorem mul_mono_right {a b c : E} (hbc : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := by
  have h := IsLAlgebra.mul_nonneg (sub_nonneg.mpr hbc) ha; rwa [sub_mul, sub_nonneg] at h

/-- Two-sided monotonicity of multiplication in an $l$-algebra. -/
theorem mul_le_mul {a b c d : E} (hac : a ≤ c) (hbd : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ≤ c * d := (mul_mono_right hac hb).trans (mul_mono_left hc hbd)

/-- Submultiplicativity of the lattice modulus `|x * y| ≤ |x| * |y|` in any $l$-algebra. -/
theorem abs_mul_le (x y : E) : |x * y| ≤ |x| * |y| := by
  set u := x⁺ * y⁺ + x⁻ * y⁻; set v := x⁺ * y⁻ + x⁻ * y⁺
  have hu : 0 ≤ u := add_nonneg (mul_nonneg (posPart_nonneg x) (posPart_nonneg y))
    (mul_nonneg (negPart_nonneg x) (negPart_nonneg y))
  have hv : 0 ≤ v := add_nonneg (mul_nonneg (posPart_nonneg x) (negPart_nonneg y))
    (mul_nonneg (negPart_nonneg x) (posPart_nonneg y))
  have hxy : x * y = u - v := by
    conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
    rw [sub_mul, mul_sub, mul_sub]; dsimp only [u, v]; abel
  have habs : |x| * |y| = u + v := by
    rw [← posPart_add_negPart x, ← posPart_add_negPart y, add_mul, mul_add, mul_add]
    dsimp only [u, v]; abel
  rw [hxy, habs]
  exact abs_le'.mpr ⟨(sub_le_self u hv).trans (le_add_of_nonneg_right hv),
    (neg_sub u v).trans_le ((sub_le_self v hu).trans (le_add_of_nonneg_left hu))⟩
end IsLAlgebra
end LAlgebra

section DAlgebra
/-- A *$d$-algebra* is an $l$-algebra in which left and right multiplication by nonnegative
elements distribute over binary infima. -/
class IsDAlgebra (E : Type*) [NonUnitalRing E] [Lattice E] : Prop extends IsLAlgebra E where
  /-- Left multiplication by `u ≥ 0` distributes over `⊓`. -/
  mul_inf_of_nonneg : ∀ ⦃u x y : E⦄, 0 ≤ u → u * (x ⊓ y) = (u * x) ⊓ (u * y)
  /-- Right multiplication by `u ≥ 0` distributes over `⊓`. -/
  inf_mul_of_nonneg : ∀ ⦃u x y : E⦄, 0 ≤ u → (x ⊓ y) * u = (x * u) ⊓ (y * u)

@[simp, grind =] theorem isDAlgebra_iff {E : Type*} [NonUnitalRing E] [Lattice E] :
    IsDAlgebra E ↔ IsLAlgebra E ∧
      (∀ ⦃u x y : E⦄, 0 ≤ u → u * (x ⊓ y) = (u * x) ⊓ (u * y)) ∧
      (∀ ⦃u x y : E⦄, 0 ≤ u → (x ⊓ y) * u = (x * u) ⊓ (y * u)) :=
  ⟨fun h ↦ ⟨h.toIsLAlgebra, h.mul_inf_of_nonneg, h.inf_mul_of_nonneg⟩,
   fun ⟨hL, h₁, h₂⟩ ↦ { toIsLAlgebra := hL, mul_inf_of_nonneg := h₁, inf_mul_of_nonneg := h₂ }⟩

/-- `ℝ` is a $d$-algebra. -/
instance instIsDAlgebraReal : IsDAlgebra ℝ where
  mul_inf_of_nonneg _ _ _ hu := mul_min_of_nonneg _ _ hu
  inf_mul_of_nonneg _ _ _ hu := min_mul_of_nonneg _ _ hu

/-- Binary products of $d$-algebras are $d$-algebras. -/
instance instIsDAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F] [IsDAlgebra F]
    [NonUnitalRing G] [Lattice G] [IsDAlgebra G] : IsDAlgebra (F × G) where
  mul_inf_of_nonneg _ _ _ hu :=
    Prod.ext (IsDAlgebra.mul_inf_of_nonneg hu.1) (IsDAlgebra.mul_inf_of_nonneg hu.2)
  inf_mul_of_nonneg _ _ _ hu :=
    Prod.ext (IsDAlgebra.inf_mul_of_nonneg hu.1) (IsDAlgebra.inf_mul_of_nonneg hu.2)

/-- The multiplicative opposite `Eᵐᵒᵖ` of a $d$-algebra `E` is a $d$-algebra. -/
instance _root_.MulOpposite.instIsDAlgebra {E : Type*} [NonUnitalRing E] [Lattice E]
    [IsDAlgebra E] : IsDAlgebra Eᵐᵒᵖ where
  mul_inf_of_nonneg _ _ _ hu :=
    MulOpposite.unop_injective (IsDAlgebra.inf_mul_of_nonneg (MulOpposite.unop_nonneg.mpr hu))
  inf_mul_of_nonneg _ _ _ hu :=
    MulOpposite.unop_injective (IsDAlgebra.mul_inf_of_nonneg (MulOpposite.unop_nonneg.mpr hu))

/-- Every $f$-algebra is a $d$-algebra. -/
instance (priority := 100) IsFAlgebra.toIsDAlgebra {F : Type*} [NonUnitalRing F] [Lattice F]
    [IsOrderedAddMonoid F] [IsFAlgebra F] : IsDAlgebra F where
  mul_inf_of_nonneg _ _ _ hu := VectorLattice.mul_inf_of_nonneg hu
  inf_mul_of_nonneg _ _ _ hu := VectorLattice.inf_mul_of_nonneg hu

namespace IsDAlgebra
variable {E : Type*} [NonUnitalRing E] [Lattice E] [IsOrderedAddMonoid E] [IsDAlgebra E]
/-- Left multiplication by `u ≥ 0` distributes over binary suprema in a $d$-algebra. -/
theorem mul_sup_of_nonneg {u : E} (hu : 0 ≤ u) (x y : E) : u * (x ⊔ y) = (u * x) ⊔ (u * y) :=
  neg_injective <| by rw [← mul_neg, neg_sup, mul_inf_of_nonneg hu, mul_neg, mul_neg, neg_sup]

/-- Right multiplication by `u ≥ 0` distributes over binary suprema in a $d$-algebra. -/
theorem sup_mul_of_nonneg {u : E} (hu : 0 ≤ u) (x y : E) : (x ⊔ y) * u = (x * u) ⊔ (y * u) :=
  neg_injective <| by rw [← neg_mul, neg_sup, inf_mul_of_nonneg hu, neg_mul, neg_mul, neg_sup]

/-- Multiplicativity of the lattice modulus `|x * y| = |x| * |y|` in any $d$-algebra. -/
theorem abs_mul (x y : E) : |x * y| = |x| * |y| := by
  set u := x⁺ * y⁺ + x⁻ * y⁻; set v := x⁺ * y⁻ + x⁻ * y⁺
  have hpp := IsLAlgebra.mul_nonneg (posPart_nonneg x) (posPart_nonneg y)
  have hnn := IsLAlgebra.mul_nonneg (negPart_nonneg x) (negPart_nonneg y)
  have hpn := IsLAlgebra.mul_nonneg (posPart_nonneg x) (negPart_nonneg y)
  have hnp := IsLAlgebra.mul_nonneg (negPart_nonneg x) (posPart_nonneg y)
  have huv : u ⊓ v = 0 := le_antisymm ((inf_add_le_add_inf hpp hnn (add_nonneg hpn hnp)).trans <|
    (add_le_add (by simpa only [inf_comm _ (x⁺ * y⁺)] using inf_add_le_add_inf hpn hnp hpp)
      (by simpa only [inf_comm _ (x⁻ * y⁻)] using inf_add_le_add_inf hpn hnp hnn)).trans_eq (by
        rw [← mul_inf_of_nonneg (posPart_nonneg x), ← inf_mul_of_nonneg (posPart_nonneg y),
          ← inf_mul_of_nonneg (negPart_nonneg y), ← mul_inf_of_nonneg (negPart_nonneg x),
          inf_comm x⁻, inf_comm y⁻, posPart_inf_negPart_eq_zero, posPart_inf_negPart_eq_zero]
        simp only [mul_zero, zero_mul, add_zero]))
    (le_inf (add_nonneg hpp hnn) (add_nonneg hpn hnp))
  obtain ⟨hpos, hneg⟩ := (posPart_and_negPart_eq_iff (g := x * y) (a := u) (b := v)).mp ⟨huv, by
    conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
    rw [sub_mul, mul_sub, mul_sub]; dsimp only [u, v]; abel⟩
  rw [← posPart_add_negPart (x * y), ← hpos, ← hneg, ← posPart_add_negPart x,
    ← posPart_add_negPart y, add_mul, mul_add, mul_add]; dsimp only [u, v]; abel
end IsDAlgebra
end DAlgebra

section StraightLAlgebra
/-- An $l$-algebra `E` is *right straight* if `∀ u ≥ 0, 0 ≤ x * u` implies `0 ≤ x`. -/
class IsRightStraightLAlgebra (E : Type*) [NonUnitalRing E] [Lattice E] : Prop
    extends IsLAlgebra E where
  /-- Nonnegativity reflection from right multiplication on the positive cone. -/
  nonneg_of_forall_mul_nonneg : ∀ ⦃x : E⦄, (∀ u : E, 0 ≤ u → 0 ≤ x * u) → 0 ≤ x

@[simp, grind =] theorem isRightStraightLAlgebra_iff {E : Type*} [NonUnitalRing E] [Lattice E] :
    IsRightStraightLAlgebra E ↔
      IsLAlgebra E ∧ ∀ ⦃x : E⦄, (∀ u : E, 0 ≤ u → 0 ≤ x * u) → 0 ≤ x :=
  ⟨fun h ↦ ⟨h.toIsLAlgebra, h.nonneg_of_forall_mul_nonneg⟩,
   fun ⟨hL, hr⟩ ↦ { toIsLAlgebra := hL, nonneg_of_forall_mul_nonneg := hr }⟩

/-- An $l$-algebra `E` is *left straight* if `∀ u ≥ 0, 0 ≤ u * x` implies `0 ≤ x`. -/
class IsLeftStraightLAlgebra (E : Type*) [NonUnitalRing E] [Lattice E] : Prop
    extends IsLAlgebra E where
  /-- Nonnegativity reflection from left multiplication on the positive cone. -/
  nonneg_of_forall_nonneg_mul : ∀ ⦃x : E⦄, (∀ u : E, 0 ≤ u → 0 ≤ u * x) → 0 ≤ x

@[simp, grind =] theorem isLeftStraightLAlgebra_iff {E : Type*} [NonUnitalRing E] [Lattice E] :
    IsLeftStraightLAlgebra E ↔
      IsLAlgebra E ∧ ∀ ⦃x : E⦄, (∀ u : E, 0 ≤ u → 0 ≤ u * x) → 0 ≤ x :=
  ⟨fun h ↦ ⟨h.toIsLAlgebra, h.nonneg_of_forall_nonneg_mul⟩,
   fun ⟨hL, hl⟩ ↦ { toIsLAlgebra := hL, nonneg_of_forall_nonneg_mul := hl }⟩

/-- A *straight* (two-sided straight) $l$-algebra is both right straight and left straight. -/
class IsStraightLAlgebra (E : Type*) [NonUnitalRing E] [Lattice E] : Prop
    extends IsRightStraightLAlgebra E, IsLeftStraightLAlgebra E

@[simp, grind =] theorem isStraightLAlgebra_iff {E : Type*} [NonUnitalRing E] [Lattice E] :
    IsStraightLAlgebra E ↔ IsRightStraightLAlgebra E ∧ IsLeftStraightLAlgebra E :=
  ⟨fun h ↦ ⟨h.toIsRightStraightLAlgebra, h.toIsLeftStraightLAlgebra⟩,
   fun ⟨hr, hl⟩ ↦ { toIsRightStraightLAlgebra := hr,
                    nonneg_of_forall_nonneg_mul := hl.nonneg_of_forall_nonneg_mul }⟩

/-- Every unital $l$-algebra with `0 ≤ 1` is straight. -/
theorem IsLAlgebra.toIsStraightLAlgebra_of_zeroLEOne {E : Type*} [Ring E] [Lattice E]
    [IsLAlgebra E] [ZeroLEOneClass E] : IsStraightLAlgebra E where
  nonneg_of_forall_mul_nonneg _ hx := by simpa only [mul_one] using hx 1 zero_le_one
  nonneg_of_forall_nonneg_mul _ hx := by simpa only [one_mul] using hx 1 zero_le_one

/-- `ℝ` is a straight $l$-algebra. -/
instance instIsStraightLAlgebraReal : IsStraightLAlgebra ℝ :=
  IsLAlgebra.toIsStraightLAlgebra_of_zeroLEOne

/-- Binary products preserve `IsRightStraightLAlgebra`. -/
instance instIsRightStraightLAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F]
    [IsRightStraightLAlgebra F] [NonUnitalRing G] [Lattice G] [IsRightStraightLAlgebra G] :
    IsRightStraightLAlgebra (F × G) where
  nonneg_of_forall_mul_nonneg _ hx :=
    ⟨IsRightStraightLAlgebra.nonneg_of_forall_mul_nonneg fun u hu ↦ (hx (u, 0) ⟨hu, le_rfl⟩).1,
     IsRightStraightLAlgebra.nonneg_of_forall_mul_nonneg fun v hv ↦ (hx (0, v) ⟨le_rfl, hv⟩).2⟩

/-- Binary products preserve `IsLeftStraightLAlgebra`. -/
instance instIsLeftStraightLAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F]
    [IsLeftStraightLAlgebra F] [NonUnitalRing G] [Lattice G] [IsLeftStraightLAlgebra G] :
    IsLeftStraightLAlgebra (F × G) where
  nonneg_of_forall_nonneg_mul _ hx :=
    ⟨IsLeftStraightLAlgebra.nonneg_of_forall_nonneg_mul fun u hu ↦ (hx (u, 0) ⟨hu, le_rfl⟩).1,
     IsLeftStraightLAlgebra.nonneg_of_forall_nonneg_mul fun v hv ↦ (hx (0, v) ⟨le_rfl, hv⟩).2⟩

/-- Binary products preserve `IsStraightLAlgebra`. -/
instance instIsStraightLAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F]
    [IsStraightLAlgebra F] [NonUnitalRing G] [Lattice G] [IsStraightLAlgebra G] :
    IsStraightLAlgebra (F × G) where

/-- Left straightness of `E` becomes right straightness of `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsRightStraightLAlgebra {E : Type*} [NonUnitalRing E] [Lattice E]
    [IsLeftStraightLAlgebra E] : IsRightStraightLAlgebra Eᵐᵒᵖ where
  nonneg_of_forall_mul_nonneg x hx := MulOpposite.unop_nonneg.mp <|
    IsLeftStraightLAlgebra.nonneg_of_forall_nonneg_mul (x := x.unop) fun u hu ↦
      MulOpposite.unop_nonneg.mpr (hx (MulOpposite.op u) (MulOpposite.op_nonneg.mpr hu))

/-- Right straightness of `E` becomes left straightness of `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsLeftStraightLAlgebra {E : Type*} [NonUnitalRing E] [Lattice E]
    [IsRightStraightLAlgebra E] : IsLeftStraightLAlgebra Eᵐᵒᵖ where
  nonneg_of_forall_nonneg_mul x hx := MulOpposite.unop_nonneg.mp <|
    IsRightStraightLAlgebra.nonneg_of_forall_mul_nonneg (x := x.unop) fun u hu ↦
      MulOpposite.unop_nonneg.mpr (hx (MulOpposite.op u) (MulOpposite.op_nonneg.mpr hu))

/-- Two-sided straightness lifts to `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsStraightLAlgebra {E : Type*} [NonUnitalRing E] [Lattice E]
    [IsStraightLAlgebra E] : IsStraightLAlgebra Eᵐᵒᵖ where

namespace IsRightStraightLAlgebra
variable {E : Type*} [NonUnitalRing E] [Lattice E] [IsOrderedAddMonoid E]
  [IsRightStraightLAlgebra E]
/-- Order reflection for right multiplication in a right straight $l$-algebra. -/
theorem le_of_forall_mul_le {x y : E} (h : ∀ u : E, 0 ≤ u → x * u ≤ y * u) : x ≤ y :=
  sub_nonneg.mp <| nonneg_of_forall_mul_nonneg fun u hu ↦ by rw [sub_mul, sub_nonneg]; exact h u hu

/-- Equality reflection for right multiplication in a right straight $l$-algebra. -/
theorem eq_of_forall_mul_eq {x y : E} (h : ∀ u : E, 0 ≤ u → x * u = y * u) : x = y :=
  le_antisymm (le_of_forall_mul_le fun u hu ↦ (h u hu).le)
    (le_of_forall_mul_le fun u hu ↦ (h u hu).ge)
end IsRightStraightLAlgebra

namespace IsLeftStraightLAlgebra
variable {E : Type*} [NonUnitalRing E] [Lattice E] [IsOrderedAddMonoid E]
  [IsLeftStraightLAlgebra E]
/-- Order reflection for left multiplication in a left straight $l$-algebra. -/
theorem le_of_forall_mul_le {x y : E} (h : ∀ u : E, 0 ≤ u → u * x ≤ u * y) : x ≤ y :=
  sub_nonneg.mp <| nonneg_of_forall_nonneg_mul fun u hu ↦ by rw [mul_sub, sub_nonneg]; exact h u hu

/-- Equality reflection for left multiplication in a left straight $l$-algebra. -/
theorem eq_of_forall_mul_eq {x y : E} (h : ∀ u : E, 0 ≤ u → u * x = u * y) : x = y :=
  le_antisymm (le_of_forall_mul_le fun u hu ↦ (h u hu).le)
    (le_of_forall_mul_le fun u hu ↦ (h u hu).ge)
end IsLeftStraightLAlgebra

/-- `ZeroMulReal` is not a right straight $l$-algebra. -/
theorem ZeroMulReal.not_isRightStraightLAlgebra : ¬ IsRightStraightLAlgebra ZeroMulReal :=
  fun h ↦ by
    have hle := ZeroMulReal.le_iff.mp (h.nonneg_of_forall_mul_nonneg (x := ⟨-1⟩) fun _ _ ↦ le_rfl)
    simp only [ZeroMulReal.zero_toReal] at hle; linarith

/-- `ZeroMulReal` is not a left straight $l$-algebra. -/
theorem ZeroMulReal.not_isLeftStraightLAlgebra : ¬ IsLeftStraightLAlgebra ZeroMulReal :=
  fun h ↦ by
    have hle := ZeroMulReal.le_iff.mp (h.nonneg_of_forall_nonneg_mul (x := ⟨-1⟩) fun _ _ ↦ le_rfl)
    simp only [ZeroMulReal.zero_toReal] at hle; linarith

/-- `ZeroMulReal` is not a straight $l$-algebra. -/
theorem ZeroMulReal.not_isStraightLAlgebra : ¬ IsStraightLAlgebra ZeroMulReal :=
  fun h ↦ ZeroMulReal.not_isRightStraightLAlgebra h.toIsRightStraightLAlgebra
end StraightLAlgebra

/-! ### Trivial Multiplication Wrapper `WithZeroMul` -/

section WithZeroMul
/-- Type wrapper equipping an additive group or vector lattice `X` with `x * y = 0`. -/
@[ext] structure WithZeroMul (X : Type*) where
  /-- Wrap an element of `X` into `WithZeroMul X`. -/
  ofVal ::
  /-- Extract the underlying element of `X`. -/
  toVal : X

namespace WithZeroMul
@[simp] lemma toVal_ofVal {X : Type*} (x : X) : (ofVal x).toVal = x := rfl

@[simp] lemma ofVal_toVal {X : Type*} (x : WithZeroMul X) : ofVal x.toVal = x := rfl

@[grind =] lemma ofVal_inj {X : Type*} {x y : X} : ofVal x = ofVal y ↔ x = y :=
  ⟨congrArg toVal, congrArg ofVal⟩

section RingAndModule
variable {R X : Type*} [AddCommGroup X]
/-- Non-unital commutative ring structure on `WithZeroMul X` with `x * y = 0`. -/
instance instNonUnitalCommRing : NonUnitalCommRing (WithZeroMul X) :=
  let _ : Zero (WithZeroMul X) := ⟨⟨0⟩⟩
  let _ : Add (WithZeroMul X) := ⟨fun x y ↦ ⟨x.toVal + y.toVal⟩⟩
  let _ : Neg (WithZeroMul X) := ⟨fun x ↦ ⟨-x.toVal⟩⟩
  let _ : Sub (WithZeroMul X) := ⟨fun x y ↦ ⟨x.toVal - y.toVal⟩⟩
  let _ : SMul ℕ (WithZeroMul X) := ⟨fun n x ↦ ⟨n • x.toVal⟩⟩
  let _ : SMul ℤ (WithZeroMul X) := ⟨fun z x ↦ ⟨z • x.toVal⟩⟩
  { Function.Injective.addCommGroup toVal (fun _ _ ↦ WithZeroMul.ext)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    mul := fun _ _ ↦ ⟨0⟩, left_distrib := fun _ _ _ ↦ WithZeroMul.ext (add_zero (0 : X)).symm,
    right_distrib := fun _ _ _ ↦ WithZeroMul.ext (add_zero (0 : X)).symm,
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl,
    mul_assoc := fun _ _ _ ↦ rfl, mul_comm := fun _ _ ↦ rfl }

@[simp, grind =] lemma zero_toVal : (0 : WithZeroMul X).toVal = 0 := rfl

@[simp, grind =] lemma ofVal_zero : ofVal (0 : X) = 0 := rfl

@[simp, grind =] lemma add_toVal (x y : WithZeroMul X) : (x + y).toVal = x.toVal + y.toVal := rfl

@[simp, grind =] lemma ofVal_add (x y : X) : ofVal (x + y) = ofVal x + ofVal y := rfl

@[simp, grind =] lemma neg_toVal (x : WithZeroMul X) : (-x).toVal = -x.toVal := rfl

@[simp, grind =] lemma ofVal_neg (x : X) : ofVal (-x) = -ofVal x := rfl

@[simp, grind =] lemma sub_toVal (x y : WithZeroMul X) : (x - y).toVal = x.toVal - y.toVal := rfl

@[simp, grind =] lemma ofVal_sub (x y : X) : ofVal (x - y) = ofVal x - ofVal y := rfl

@[simp, grind =] lemma nsmul_toVal (n : ℕ) (x : WithZeroMul X) : (n • x).toVal = n • x.toVal := rfl

@[simp, grind =] lemma zsmul_toVal (z : ℤ) (x : WithZeroMul X) : (z • x).toVal = z • x.toVal := rfl

@[simp, grind =] lemma mul_eq_zero (x y : WithZeroMul X) : x * y = 0 := rfl

/-- Scalar action on `WithZeroMul X` lifted from `X`. -/
instance instModule [Semiring R] [Module R X] : Module R (WithZeroMul X) where
  smul r x := ⟨r • x.toVal⟩
  one_smul x := WithZeroMul.ext (one_smul R x.toVal)
  mul_smul r s x := WithZeroMul.ext (mul_smul r s x.toVal)
  smul_zero r := WithZeroMul.ext (smul_zero r)
  smul_add r x y := WithZeroMul.ext (smul_add r x.toVal y.toVal)
  add_smul r s x := WithZeroMul.ext (add_smul r s x.toVal)
  zero_smul x := WithZeroMul.ext (zero_smul R x.toVal)

@[simp, grind =] lemma smul_toVal [Semiring R] [Module R X] (r : R) (x : WithZeroMul X) :
    (r • x).toVal = r • x.toVal := rfl

@[simp, grind =] lemma ofVal_smul [Semiring R] [Module R X] (r : R) (x : X) :
    ofVal (r • x) = r • ofVal x := rfl

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `WithZeroMul X`. -/
instance instIsScalarTower [Semiring R] [Module R X] :
    IsScalarTower R (WithZeroMul X) (WithZeroMul X) :=
  ⟨fun _ _ _ ↦ WithZeroMul.ext (smul_zero _).symm⟩

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `WithZeroMul X`. -/
instance instSMulCommClass [Semiring R] [Module R X] :
    SMulCommClass R (WithZeroMul X) (WithZeroMul X) :=
  ⟨fun _ _ _ ↦ WithZeroMul.ext (smul_zero _)⟩
end RingAndModule

section LatticeStructure
variable {R X : Type*} [Lattice X]
/-- Lattice structure on `WithZeroMul X` lifted from `X`. -/
instance instLattice : Lattice (WithZeroMul X) :=
  { PartialOrder.lift (toVal : WithZeroMul X → X) fun _ _ ↦ WithZeroMul.ext with
    sup := fun x y ↦ ⟨x.toVal ⊔ y.toVal⟩, inf := fun x y ↦ ⟨x.toVal ⊓ y.toVal⟩,
    le_sup_left := fun _ _ ↦ le_sup_left (α := X), le_sup_right := fun _ _ ↦ le_sup_right (α := X),
    sup_le := fun _ _ _ h₁ h₂ ↦ sup_le (α := X) h₁ h₂,
    inf_le_left := fun _ _ ↦ inf_le_left (α := X), inf_le_right := fun _ _ ↦ inf_le_right (α := X),
    le_inf := fun _ _ _ h₁ h₂ ↦ le_inf (α := X) h₁ h₂ }

@[simp, grind =] lemma le_iff {x y : WithZeroMul X} : x ≤ y ↔ x.toVal ≤ y.toVal := Iff.rfl

@[grind =] lemma ofVal_le_ofVal {x y : X} : ofVal x ≤ ofVal y ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma sup_toVal (x y : WithZeroMul X) : (x ⊔ y).toVal = x.toVal ⊔ y.toVal := rfl

@[simp, grind =] lemma ofVal_sup (x y : X) : ofVal (x ⊔ y) = ofVal x ⊔ ofVal y := rfl

@[simp, grind =] lemma inf_toVal (x y : WithZeroMul X) : (x ⊓ y).toVal = x.toVal ⊓ y.toVal := rfl

@[simp, grind =] lemma ofVal_inf (x y : X) : ofVal (x ⊓ y) = ofVal x ⊓ ofVal y := rfl

/-- Ordered additive monoid structure on `WithZeroMul X`. -/
instance instIsOrderedAddMonoid [AddCommGroup X] [IsOrderedAddMonoid X] :
    IsOrderedAddMonoid (WithZeroMul X) where
  add_le_add_left _ _ hab c := add_le_add_left (α := X) hab c.toVal

/-- Nonnegative scalar monotonicity on `WithZeroMul X`. -/
instance instPosSMulMono [Semiring R] [Preorder R] [AddCommGroup X] [Module R X]
    [PosSMulMono R X] : PosSMulMono R (WithZeroMul X) where
  smul_le_smul_of_nonneg_left _ hr _ _ hab :=
    le_iff.mpr (smul_le_smul_of_nonneg_left (le_iff.mp hab) hr)

/-- `WithZeroMul X` inherits `IsArchimedeanLatticeGroup` from `X`. -/
instance instIsArchimedeanLatticeGroup [AddCommGroup X] [IsArchimedeanLatticeGroup X] :
    IsArchimedeanLatticeGroup (WithZeroMul X) where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb := WithZeroMul.ext <|
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx hy fun n ↦ hb n

/-- Every lattice-ordered abelian group `X` becomes a commutative $f$-algebra under `x * y = 0`. -/
instance instIsFAlgebra [AddCommGroup X] : IsFAlgebra (WithZeroMul X) where
  mul_nonneg _ _ _ _ := le_rfl
  mul_left_inf_eq_zero _ y _ hxy _ := by
    simpa only [mul_eq_zero] using inf_of_le_left (hxy ▸ inf_le_right : 0 ≤ y)
  mul_right_inf_eq_zero _ y _ hxy _ := by
    simpa only [mul_eq_zero] using inf_of_le_left (hxy ▸ inf_le_right : 0 ≤ y)
end LatticeStructure
end WithZeroMul
end WithZeroMul

/-! ### Square-Zero Characterization of Nilpotent-Free Associative Rings -/

section NilpotentFree
/-- Positive-exponent associative power `npowPlus n x = x ^ (n + 1)` defined without `1` so it
applies to arbitrary non-unital semigroups and rings. -/
def npowPlus {R : Type*} [Mul R] : ℕ → R → R
  | 0, x => x
  | n + 1, x => npowPlus n x * x

lemma npowPlus_def {R : Type*} [Mul R] (n : ℕ) (x : R) :
    npowPlus n x = Nat.rec x (fun _ acc ↦ acc * x) n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (· * x) ih

@[simp, grind =] lemma npowPlus_zero {R : Type*} [Mul R] (x : R) : npowPlus 0 x = x := rfl

@[simp, grind =] lemma npowPlus_succ {R : Type*} [Mul R] (n : ℕ) (x : R) :
    npowPlus (n + 1) x = npowPlus n x * x := rfl

@[simp, grind =] lemma npowPlus_one {R : Type*} [Mul R] (x : R) : npowPlus 1 x = x * x := rfl

/-- On a unital `Monoid`, `npowPlus n x` agrees with `x ^ (n + 1)`. -/
theorem npowPlus_eq_pow {R : Type*} [Monoid R] (n : ℕ) (x : R) : npowPlus n x = x ^ (n + 1) := by
  induction n with
  | zero => exact (pow_one x).symm
  | succ _ ih => rw [npowPlus_succ, ih, ← pow_succ]

/-- Addition law `npowPlus (m + n + 1) x = npowPlus m x * npowPlus n x` in any `Semigroup`. -/
theorem npowPlus_add {R : Type*} [Semigroup R] (m n : ℕ) (x : R) :
    npowPlus (m + n + 1) x = npowPlus m x * npowPlus n x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, npowPlus_succ, ih, npowPlus_succ,
      mul_assoc]

/-- In any (not necessarily unital) associative ring or semigroup with zero, absence of nonzero
nilpotent elements is equivalent to `∀ x, x * x = 0 → x = 0`. -/
theorem forall_npowPlus_eq_zero_iff_mul_self {R : Type*} [SemigroupWithZero R] :
    (∀ x : R, (∃ n : ℕ, npowPlus n x = 0) → x = 0) ↔ ∀ x : R, x * x = 0 → x = 0 := by
  refine ⟨fun h x hx ↦ h x ⟨1, hx⟩, fun hsq x ⟨n, hn⟩ ↦ ?_⟩
  have hpow2 : ∀ k : ℕ, ∀ y : R, npowPlus (2 ^ k - 1) y = 0 → y = 0 := fun k ↦ by
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [hexp, npowPlus_add] at hy; exact ih y (hsq _ hy)
  have hlt : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_pow_self one_lt_two).le
  rcases eq_or_lt_of_le hlt with hEq | hstrict
  · exact hpow2 (n + 1) x (by rwa [← hEq, Nat.add_sub_cancel])
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 ^ (n + 1) - 1 = n + r + 1 := ⟨2 ^ (n + 1) - n - 2, by omega⟩
    exact hpow2 (n + 1) x (by rw [hr, npowPlus_add, hn, zero_mul])

/-- Contrapositive formulation (`∀ x ≠ 0, ∀ n, npowPlus n x ≠ 0`) of
`forall_npowPlus_eq_zero_iff_mul_self`. -/
theorem forall_ne_zero_npowPlus_ne_zero_iff_mul_self {R : Type*} [SemigroupWithZero R] :
    (∀ x : R, x ≠ 0 → ∀ n : ℕ, npowPlus n x ≠ 0) ↔ ∀ x : R, x * x = 0 → x = 0 := by
  rw [← forall_npowPlus_eq_zero_iff_mul_self]
  exact ⟨fun h x ⟨n, hn⟩ ↦ by_contra fun hx ↦ h x hx n hn, fun h x hx n hn ↦ hx (h x ⟨n, hn⟩)⟩

/-- In any unital ring or `MonoidWithZero`, `IsReduced R ↔ ∀ x : R, x * x = 0 → x = 0`. -/
theorem isReduced_iff_mul_self_eq_zero {R : Type*} [MonoidWithZero R] :
    IsReduced R ↔ ∀ x : R, x * x = 0 → x = 0 := by
  rw [← forall_npowPlus_eq_zero_iff_mul_self, isReduced_iff]
  refine ⟨fun h x ⟨n, hn⟩ ↦ h x ⟨n + 1, by rwa [← npowPlus_eq_pow]⟩, fun h x ⟨m, hm⟩ ↦ ?_⟩
  rcases m with _ | n
  · rw [pow_zero] at hm; simpa [hm] using (mul_one x).symm
  · exact h x ⟨n, by rwa [npowPlus_eq_pow]⟩
end NilpotentFree

/-! ### Order-Continuous Multiplication -/

section OrderContinuousMul
universe u v w
/-- Right multiplication in `E` is *order continuous* if `x_α →^o 0` implies `x_α * y →^o 0` for
every `y : E` and every nonempty directed net indexed in `Type u`. -/
class IsRightOrderContinuousMul (E : Type u) [NonUnitalRing E] [Lattice E] : Prop where
  /-- Right multiplication by a fixed element preserves order convergence to `0`. -/
  orderTendsto_mul_zero :
    ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (y : E),
      OrderTendsto x 0 → OrderTendsto (fun α ↦ x α * y) 0

@[simp, grind =] theorem isRightOrderContinuousMul_iff {E : Type u} [NonUnitalRing E] [Lattice E] :
    IsRightOrderContinuousMul E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (y : E),
        OrderTendsto x 0 → OrderTendsto (fun α ↦ x α * y) 0 :=
  ⟨fun h ↦ h.orderTendsto_mul_zero, fun h ↦ ⟨h⟩⟩

/-- Left multiplication in `E` is *order continuous* if `x_α →^o 0` implies `y * x_α →^o 0` for
every `y : E` and every nonempty directed net indexed in `Type u`. -/
class IsLeftOrderContinuousMul (E : Type u) [NonUnitalRing E] [Lattice E] : Prop where
  /-- Left multiplication by a fixed element preserves order convergence to `0`. -/
  orderTendsto_zero_mul :
    ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (y : E) (x : Γ → E),
      OrderTendsto x 0 → OrderTendsto (fun α ↦ y * x α) 0

@[simp, grind =] theorem isLeftOrderContinuousMul_iff {E : Type u} [NonUnitalRing E] [Lattice E] :
    IsLeftOrderContinuousMul E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (y : E) (x : Γ → E),
        OrderTendsto x 0 → OrderTendsto (fun α ↦ y * x α) 0 :=
  ⟨fun h ↦ h.orderTendsto_zero_mul, fun h ↦ ⟨h⟩⟩

/-- Two-sided order-continuous multiplication in a lattice-ordered ring `E`. -/
class IsOrderContinuousMul (E : Type u) [NonUnitalRing E] [Lattice E] : Prop
    extends IsRightOrderContinuousMul E, IsLeftOrderContinuousMul E

@[simp, grind =] theorem isOrderContinuousMul_iff {E : Type u} [NonUnitalRing E] [Lattice E] :
    IsOrderContinuousMul E ↔ IsRightOrderContinuousMul E ∧ IsLeftOrderContinuousMul E :=
  ⟨fun h ↦ ⟨h.toIsRightOrderContinuousMul, h.toIsLeftOrderContinuousMul⟩,
   fun ⟨hr, hl⟩ ↦ { toIsRightOrderContinuousMul := hr,
                    orderTendsto_zero_mul := hl.orderTendsto_zero_mul }⟩

private lemma orderTendsto_sub_zero_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} : OrderTendsto (fun α ↦ x α - a) 0 ↔ OrderTendsto x a := by
  simp only [orderTendsto_iff, sub_zero]

/-- Right multiplication `(· * y)` is order continuous under `IsRightOrderContinuousMul E`. -/
theorem isOrderContinuous_mul_right {E : Type u} [NonUnitalRing E] [Lattice E]
    [IsRightOrderContinuousMul E] (y : E) : IsOrderContinuous (fun x : E ↦ x * y) :=
  fun _ _ _ _ x a hx ↦ by
    simpa only [Function.comp_def, sub_mul, orderTendsto_sub_zero_iff] using
      IsRightOrderContinuousMul.orderTendsto_mul_zero (fun α ↦ x α - a) y
        (orderTendsto_sub_zero_iff.mpr hx)

/-- Left multiplication `(y * ·)` is order continuous under `IsLeftOrderContinuousMul E`. -/
theorem isOrderContinuous_mul_left {E : Type u} [NonUnitalRing E] [Lattice E]
    [IsLeftOrderContinuousMul E] (y : E) : IsOrderContinuous (fun x : E ↦ y * x) :=
  fun _ _ _ _ x a hx ↦ by
    simpa only [Function.comp_def, mul_sub, orderTendsto_sub_zero_iff] using
      IsLeftOrderContinuousMul.orderTendsto_zero_mul y (fun α ↦ x α - a)
        (orderTendsto_sub_zero_iff.mpr hx)

/-- **Universe-polymorphic right multiplication of order limits**: `x_α →^o a` implies
`x_α * y →^o a * y` for nets in any universe. -/
theorem OrderTendsto.mul_const {E : Type u} {Γ : Type w} [NonUnitalRing E] [Lattice E]
    [IsRightOrderContinuousMul E] [Preorder Γ] {x : Γ → E} {a : E}
    (hx : OrderTendsto x a) (y : E) : OrderTendsto (fun α ↦ x α * y) (a * y) :=
  (isOrderContinuous_mul_right y).orderTendsto hx

/-- **Universe-polymorphic left multiplication of order limits**: `x_α →^o a` implies
`y * x_α →^o y * a` for nets in any universe. -/
theorem OrderTendsto.const_mul {E : Type u} {Γ : Type w} [NonUnitalRing E] [Lattice E]
    [IsLeftOrderContinuousMul E] [Preorder Γ] {x : Γ → E} {a : E}
    (y : E) (hx : OrderTendsto x a) : OrderTendsto (fun α ↦ y * x α) (y * a) :=
  (isOrderContinuous_mul_left y).orderTendsto hx

private lemma op_orderTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    OrderTendsto (fun α ↦ MulOpposite.op (x α)) (MulOpposite.op a) ↔ OrderTendsto x a := by
  refine ⟨fun ⟨S, hne, hdir, hglb, hb⟩ ↦ ⟨MulOpposite.unop '' S, hne.image _, ?_, ⟨?_, ?_⟩, ?_⟩,
    fun ⟨S, hne, hdir, hglb, hb⟩ ↦ ⟨MulOpposite.op '' S, hne.image _, ?_, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ hs₁ _ hs₂
    exact ⟨s₃.unop, ⟨s₃, hs₃, rfl⟩, MulOpposite.unop_le_unop.mpr h₁,
      MulOpposite.unop_le_unop.mpr h₂⟩
  · rintro _ ⟨s, hs, rfl⟩; exact MulOpposite.unop_nonneg.mpr (hglb.1 hs)
  · intro w hw; exact MulOpposite.op_nonpos.mp <| hglb.2 fun s hs ↦
      MulOpposite.unop_le_unop.mp (hw ⟨s, hs, rfl⟩)
  · rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hb s hs
    exact ⟨α₀, fun α hα ↦ by simpa using MulOpposite.unop_le_unop.mpr (hα₀ α hα)⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ hs₁ _ hs₂
    exact ⟨MulOpposite.op s₃, ⟨s₃, hs₃, rfl⟩, MulOpposite.op_le_op.mpr h₁,
      MulOpposite.op_le_op.mpr h₂⟩
  · rintro _ ⟨s, hs, rfl⟩; exact MulOpposite.op_nonneg.mpr (hglb.1 hs)
  · intro w hw; exact MulOpposite.unop_nonpos.mp <| hglb.2 fun s hs ↦
      MulOpposite.op_le_op.mp (hw ⟨s, hs, rfl⟩)
  · rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hb s hs
    exact ⟨α₀, fun α hα ↦ by simpa using MulOpposite.op_le_op.mpr (hα₀ α hα)⟩

/-- Left order continuity of multiplication on `E` gives right order continuity on `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsRightOrderContinuousMul {E : Type u} [NonUnitalRing E]
    [Lattice E] [IsLeftOrderContinuousMul E] : IsRightOrderContinuousMul Eᵐᵒᵖ where
  orderTendsto_mul_zero _ _ _ _ x y hx := by
    simpa using op_orderTendsto_iff.mpr (IsLeftOrderContinuousMul.orderTendsto_zero_mul y.unop
      (fun α ↦ (x α).unop) (op_orderTendsto_iff.mp (by simpa using hx)))

/-- Right order continuity of multiplication on `E` gives left order continuity on `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsLeftOrderContinuousMul {E : Type u} [NonUnitalRing E]
    [Lattice E] [IsRightOrderContinuousMul E] : IsLeftOrderContinuousMul Eᵐᵒᵖ where
  orderTendsto_zero_mul _ _ _ _ y x hx := by
    simpa using op_orderTendsto_iff.mpr (IsRightOrderContinuousMul.orderTendsto_mul_zero
      (fun α ↦ (x α).unop) y.unop (op_orderTendsto_iff.mp (by simpa using hx)))

/-- Two-sided order continuity of multiplication lifts to `Eᵐᵒᵖ`. -/
instance _root_.MulOpposite.instIsOrderContinuousMul {E : Type u} [NonUnitalRing E]
    [Lattice E] [IsOrderContinuousMul E] : IsOrderContinuousMul Eᵐᵒᵖ where

section ArchimedeanFAlgebraMul
private lemma orderTendsto_map_zero_of_isGLB {Γ F : Type*} [Preorder Γ] [AddCommGroup F]
    [Lattice F] (x : Γ → F) (hx : OrderTendsto x 0) (g : F → F) (hmono : Monotone g)
    (habs : ∀ z : F, |g z| ≤ g |z|) (hglb : ∀ ⦃S : Set F⦄, IsGLB S 0 → IsGLB (g '' S) 0) :
    OrderTendsto (fun α ↦ g (x α)) 0 := by
  obtain ⟨S, hne, hdir, hg0, hb⟩ := hx
  refine ⟨g '' S, hne.image _, hdir.mono_comp (fun _ _ h ↦ hmono h), hglb hg0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hb s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  simpa only [sub_zero] using
    (habs (x α)).trans (hmono (by simpa only [sub_zero] using hα₀ α hα))

variable {F : Type u} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
  [IsArchimedeanLatticeGroup F] [IsFAlgebra F] [Module ℝ F] [PosSMulMono ℝ F]

/-- Every Archimedean real $f$-algebra with left scalar tower compatibility has right
order-continuous multiplication. -/
instance (priority := 100) IsFAlgebra.toIsRightOrderContinuousMul [IsScalarTower ℝ F F] :
    IsRightOrderContinuousMul F where
  orderTendsto_mul_zero _ _ _ _ x y hx := by
    have hnn : ∀ ⦃w : F⦄, 0 ≤ w → OrderTendsto (fun α ↦ x α * w) 0 := fun w hw ↦
      orderTendsto_map_zero_of_isGLB x hx (· * w)
        (fun _ _ h ↦ VectorLattice.mul_mono_right h hw)
        (fun z ↦ by rw [VectorLattice.abs_mul, abs_of_nonneg hw])
        (fun _ hS ↦ by simpa only [zero_mul] using IsFAlgebra.isGLB_mul_right hS hw)
    simpa only [← mul_sub, posPart_sub_negPart, sub_zero] using
      (hnn (posPart_nonneg y)).sub (hnn (negPart_nonneg y))

/-- Every Archimedean real $f$-algebra with right scalar commutativity has left order-continuous
multiplication. -/
instance (priority := 100) IsFAlgebra.toIsLeftOrderContinuousMul [SMulCommClass ℝ F F] :
    IsLeftOrderContinuousMul F where
  orderTendsto_zero_mul _ _ _ _ y x hx := by
    have hnn : ∀ ⦃w : F⦄, 0 ≤ w → OrderTendsto (fun α ↦ w * x α) 0 := fun w hw ↦
      orderTendsto_map_zero_of_isGLB x hx (w * ·)
        (fun _ _ h ↦ VectorLattice.mul_mono_left hw h)
        (fun z ↦ by rw [VectorLattice.abs_mul, abs_of_nonneg hw])
        (fun _ hS ↦ by simpa only [mul_zero] using IsFAlgebra.isGLB_mul_left hS hw)
    simpa only [← sub_mul, posPart_sub_negPart, sub_zero] using
      (hnn (posPart_nonneg y)).sub (hnn (negPart_nonneg y))

/-- Every Archimedean real $f$-algebra with bilinear scalar multiplication has two-sided
order-continuous multiplication. -/
instance (priority := 100) IsFAlgebra.toIsOrderContinuousMul [IsScalarTower ℝ F F]
    [SMulCommClass ℝ F F] : IsOrderContinuousMul F where
end ArchimedeanFAlgebraMul

/-- `ℝ` has two-sided order-continuous multiplication. -/
instance instIsOrderContinuousMulReal : IsOrderContinuousMul ℝ := inferInstance
end OrderContinuousMul

/-! ### Relative Uniform Convergence and Continuity -/

section RelUniformConvergence
universe u v w
/-- Relative uniform ($\mathrm{r}$-) convergence of a net `x : Γ → X` to `a : X`, witnessed by a
regulator `u ≥ 0` such that `|x α - a| ≤ n⁻¹ • u` eventually for every integer `n > 0`. -/
def RelUniformTendsto {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Γ → X) (a : X) : Prop :=
  ∃ u : X, 0 ≤ u ∧ ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ (n : ℝ)⁻¹ • u

lemma relUniformTendsto_def {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Γ → X) (a : X) :
    RelUniformTendsto x a =
      (∃ u : X, 0 ≤ u ∧ ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ (n : ℝ)⁻¹ • u) := rfl

@[simp, grind =] lemma relUniformTendsto_iff {Γ X : Type*} [Preorder Γ] [AddCommGroup X]
    [Lattice X] [Module ℝ X] {x : Γ → X} {a : X} :
    RelUniformTendsto x a ↔
      ∃ u : X, 0 ≤ u ∧ ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ (n : ℝ)⁻¹ • u := Iff.rfl

section Calculus
variable {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X] [Module ℝ X]
/-- Relative uniform convergence is preserved by negation. -/
theorem RelUniformTendsto.neg {x : Γ → X} {a : X} (hx : RelUniformTendsto x a) :
    RelUniformTendsto (fun α ↦ -x α) (-a) := by
  obtain ⟨u, hu, hb⟩ := hx; refine ⟨u, hu, fun n hn ↦ ?_⟩; obtain ⟨α₀, hα₀⟩ := hb n hn
  exact ⟨α₀, fun α hα ↦ by rw [show -x α - -a = -(x α - a) by abel, abs_neg]; exact hα₀ α hα⟩

/-- Relative uniform convergence is preserved by real scalar multiplication. -/
theorem RelUniformTendsto.smul [PosSMulMono ℝ X] {x : Γ → X} {a : X} (c : ℝ)
    (hx : RelUniformTendsto x a) : RelUniformTendsto (fun α ↦ c • x α) (c • a) := by
  obtain ⟨u, hu, hbound⟩ := hx; refine ⟨|c| • u, smul_nonneg (abs_nonneg c) hu, fun n hn ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound n hn; refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [← smul_sub, VectorLattice.abs_smul, smul_comm (n : ℝ)⁻¹ |c| u]
  exact smul_le_smul_of_nonneg_left (hα₀ α hα) (abs_nonneg c)

variable [IsOrderedAddMonoid X]
/-- In an Archimedean real vector lattice, $\mathrm{r}$-convergence implies order convergence. -/
theorem RelUniformTendsto.orderTendsto [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]
    {x : Γ → X} {a : X} (h : RelUniformTendsto x a) : OrderTendsto x a :=
  let ⟨_, hu, hb⟩ := h; OrderTendsto.of_forall_pos_nat_inv_smul hu hb

/-- Every constant net on a nonempty preorder $\mathrm{r}$-converges to its value. -/
theorem relUniformTendsto_const [Nonempty Γ] (a : X) : RelUniformTendsto (fun _ : Γ ↦ a) a :=
  ⟨0, le_rfl, fun _ _ ↦ ⟨Classical.arbitrary Γ, fun _ _ ↦ by simp⟩⟩

/-- Relative uniform limits of directed nets in an Archimedean real vector lattice are unique. -/
theorem RelUniformTendsto.unique [IsDirectedOrder Γ] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X] {x : Γ → X} {a b : X}
    (ha : RelUniformTendsto x a) (hb : RelUniformTendsto x b) : a = b :=
  ha.orderTendsto.unique hb.orderTendsto

/-- Relative uniform convergence is preserved by addition on a directed index set. -/
theorem RelUniformTendsto.add [IsDirectedOrder Γ] {x y : Γ → X} {a b : X}
    (hx : RelUniformTendsto x a) (hy : RelUniformTendsto y b) :
    RelUniformTendsto (fun α ↦ x α + y α) (a + b) := by
  obtain ⟨u₁, hu₁, hb₁⟩ := hx; obtain ⟨u₂, hu₂, hb₂⟩ := hy
  refine ⟨u₁ + u₂, add_nonneg hu₁ hu₂, fun n hn ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := hb₁ n hn; obtain ⟨α₂, hα₂⟩ := hb₂ n hn
  obtain ⟨α₀, h₁, h₂⟩ := exists_ge_ge α₁ α₂; refine ⟨α₀, fun α hα ↦ ?_⟩
  calc |x α + y α - (a + b)| = |(x α - a) + (y α - b)| := by abel_nf
    _ ≤ |x α - a| + |y α - b| := abs_add_le _ _
    _ ≤ (n : ℝ)⁻¹ • u₁ + (n : ℝ)⁻¹ • u₂ := add_le_add (hα₁ α (h₁.trans hα)) (hα₂ α (h₂.trans hα))
    _ = (n : ℝ)⁻¹ • (u₁ + u₂) := (smul_add _ _ _).symm

/-- Relative uniform convergence is preserved by subtraction on a directed index set. -/
theorem RelUniformTendsto.sub [IsDirectedOrder Γ] {x y : Γ → X} {a b : X}
    (hx : RelUniformTendsto x a) (hy : RelUniformTendsto y b) :
    RelUniformTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Relative uniform convergence is preserved by lattice modulus `|·|`. -/
theorem RelUniformTendsto.abs {x : Γ → X} {a : X} (hx : RelUniformTendsto x a) :
    RelUniformTendsto (fun α ↦ |x α|) |a| := by
  obtain ⟨u, hu, hbound⟩ := hx; refine ⟨u, hu, fun n hn ↦ ?_⟩; obtain ⟨α₀, hα₀⟩ := hbound n hn
  exact ⟨α₀, fun α hα ↦ (abs_abs_sub_abs_le (x α) a).trans (hα₀ α hα)⟩

/-- Squeeze theorem for relative uniform convergence under eventual order bounds. -/
theorem RelUniformTendsto.squeeze_eventually [IsDirectedOrder Γ] {x y z : Γ → X} {a : X}
    (hx : RelUniformTendsto x a) (hz : RelUniformTendsto z a)
    (h : ∃ α₀ : Γ, ∀ α ≥ α₀, x α ≤ y α ∧ y α ≤ z α) : RelUniformTendsto y a := by
  obtain ⟨α₀, hα₀⟩ := h; obtain ⟨u₁, hu₁, hb₁⟩ := hx; obtain ⟨u₂, hu₂, hb₂⟩ := hz
  refine ⟨u₁ + u₂, add_nonneg hu₁ hu₂, fun n hn ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := hb₁ n hn; obtain ⟨α₂, hα₂⟩ := hb₂ n hn
  obtain ⟨β, h₀, h₁⟩ := exists_ge_ge α₀ α₁; obtain ⟨γ, hβ, h₂⟩ := exists_ge_ge β α₂
  refine ⟨γ, fun α hα ↦ ?_⟩
  have hxy := (hα₀ α (h₀.trans (hβ.trans hα))).1; have hyz := (hα₀ α (h₀.trans (hβ.trans hα))).2
  have hmod : |y α - a| ≤ |x α - a| + |z α - a| := abs_le'.mpr
    ⟨(sub_le_sub_right hyz a).trans <| (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)),
     (by simpa [neg_sub] using sub_le_sub_left hxy a : -(y α - a) ≤ -(x α - a)).trans <|
      (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  exact hmod.trans <| (add_le_add (hα₁ α (h₁.trans (hβ.trans hα)))
    (hα₂ α (h₂.trans hα))).trans_eq (smul_add _ _ _).symm

/-- Squeeze theorem for relative uniform convergence: if `x_α ≤ y_α ≤ z_α` and `x_α, z_α →^r a`,
then `y_α →^r a`. -/
theorem RelUniformTendsto.squeeze [IsDirectedOrder Γ] {x y z : Γ → X} {a : X}
    (hx : RelUniformTendsto x a) (hz : RelUniformTendsto z a)
    (hxy : ∀ α, x α ≤ y α) (hyz : ∀ α, y α ≤ z α) : RelUniformTendsto y a :=
  let ⟨_, _, hb₁⟩ := hx; let ⟨α₁, _⟩ := hb₁ 1 Nat.one_pos
  hx.squeeze_eventually hz ⟨α₁, fun α _ ↦ ⟨hxy α, hyz α⟩⟩
end Calculus

/-- A map `f : X → Y` between real vector lattices is *relatively uniformly continuous*
($\mathrm{r}$-continuous) if it preserves $\mathrm{r}$-convergence of nonempty directed nets. -/
def IsRelUniformContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] (f : X → Y) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
    RelUniformTendsto x a → RelUniformTendsto (f ∘ x) (f a)

lemma isRelUniformContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [Module ℝ Y] (f : X → Y) :
    IsRelUniformContinuous f =
      (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
        RelUniformTendsto x a → RelUniformTendsto (f ∘ x) (f a)) := rfl

@[simp, grind =] lemma isRelUniformContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X]
    [Lattice X] [Module ℝ X] [AddCommGroup Y] [Lattice Y] [Module ℝ Y] {f : X → Y} :
    IsRelUniformContinuous f ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
        RelUniformTendsto x a → RelUniformTendsto (f ∘ x) (f a) := Iff.rfl

/-- The identity map is relatively uniformly continuous. -/
theorem IsRelUniformContinuous.id {X : Type u} [AddCommGroup X] [Lattice X] [Module ℝ X] :
    IsRelUniformContinuous (id : X → X) := fun _ _ _ _ _ _ hx ↦ hx

private structure RelUniformKelleyIndex {X : Type u} (P : ℕ → X → Prop) : Type u where
  step : ℕ
  val : X
  mem : P step val

/-- **Universe-polymorphic lift for relative uniform continuity**: an $\mathrm{r}$-continuous map
`f : X → Y` preserves $\mathrm{r}$-convergence of directed nets `x : Γ → X` in any universe. -/
theorem IsRelUniformContinuous.relUniformTendsto.{u', v', w'}
    {X : Type u'} {Y : Type v'} {Γ : Type w'} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [Preorder Γ] [IsDirectedOrder Γ]
    {f : X → Y} (hf : IsRelUniformContinuous f) {x : Γ → X} {a : X}
    (hx : RelUniformTendsto x a) : RelUniformTendsto (f ∘ x) (f a) := by
  obtain ⟨u, hu, hbound⟩ := hx
  let αraw : ℕ → Γ := fun k ↦
    if hk : 0 < k then (hbound k hk).choose else (hbound 1 Nat.one_pos).choose
  let αmono : ℕ → Γ := fun n ↦ Nat.rec (αraw 1)
    (fun k prev ↦ (exists_ge_ge prev (αraw (k + 1))).choose) n
  have hmono : Monotone αmono := monotone_nat_of_le_succ fun k ↦
    (exists_ge_ge (αmono k) (αraw (k + 1))).choose_spec.1
  have hdom : ∀ k : ℕ, 0 < k → αraw k ≤ αmono k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (exists_ge_ge (αmono m) (αraw (m + 1))).choose_spec.2
  let Δ : Type u' := RelUniformKelleyIndex (fun n e ↦ ∃ α : Γ, αmono n ≤ α ∧ x α = e)
  let _ : Preorder Δ := { le := fun δ₁ δ₂ ↦ δ₁.step ≤ δ₂.step, le_refl := fun _ ↦ le_rfl,
                          le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }
  have _ : Nonempty Δ := ⟨⟨1, x (αmono 1), ⟨αmono 1, le_rfl, rfl⟩⟩⟩
  have _ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦
    ⟨⟨max δ₁.step δ₂.step, x (αmono (max δ₁.step δ₂.step)), ⟨_, le_rfl, rfl⟩⟩,
      le_max_left δ₁.step δ₂.step, le_max_right δ₁.step δ₂.step⟩⟩
  have hy : RelUniformTendsto (fun δ : Δ ↦ δ.val) a := by
    refine ⟨u, hu, fun n hn ↦ ⟨⟨n, x (αmono n), ⟨αmono n, le_rfl, rfl⟩⟩, fun δ hδ ↦ ?_⟩⟩
    obtain ⟨α, hα, hEq⟩ := δ.mem
    have hraw : (hbound n hn).choose ≤ α := by
      simpa [αraw, hn] using (hdom n hn).trans ((hmono hδ).trans hα)
    dsimp only; rw [← hEq]; exact (hbound n hn).choose_spec α hraw
  obtain ⟨v, hv, hvb⟩ := hf (fun δ : Δ ↦ δ.val) a hy
  refine ⟨v, hv, fun n hn ↦ ?_⟩; obtain ⟨δ₀, hδ₀⟩ := hvb n hn
  exact ⟨αmono δ₀.step, fun α hα ↦ hδ₀ ⟨δ₀.step, x α, ⟨α, hα, rfl⟩⟩ (le_refl δ₀.step)⟩

/-- Composition of relatively uniformly continuous maps is relatively uniformly continuous across
arbitrary universes. -/
theorem IsRelUniformContinuous.comp {X : Type u} {Y : Type v} {Z : Type w}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [AddCommGroup Y] [Lattice Y] [Module ℝ Y]
    [AddCommGroup Z] [Lattice Z] [Module ℝ Z] {f : X → Y} {g : Y → Z}
    (hg : IsRelUniformContinuous g) (hf : IsRelUniformContinuous f) :
    IsRelUniformContinuous (g ∘ f) := fun _ _ _ _ x a hx ↦ hg.relUniformTendsto (hf x a hx)
end RelUniformConvergence
end VectorLattice

namespace PositiveLinearMap
/-- Every positive real linear map `T : X →ₚ[ℝ] Y` between real vector lattices is relatively
uniformly continuous. -/
theorem isRelUniformContinuous {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y]
    (T : X →ₚ[ℝ] Y) : VectorLattice.IsRelUniformContinuous T := by
  intro _ _ _ _ x a ⟨u, hu, hbound⟩; refine ⟨T u, T.map_nonneg hu, fun n hn ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound n hn; refine ⟨α₀, fun α hα ↦ ?_⟩
  have hmod : |T (x α) - T a| ≤ T |x α - a| := by
    rw [← map_sub]
    exact sup_le (OrderHomClass.mono T (le_abs_self _))
      ((map_neg T _).symm.trans_le (OrderHomClass.mono T (neg_le_abs _)))
  exact hmod.trans ((OrderHomClass.mono T (hα₀ α hα)).trans_eq (map_smul T (n : ℝ)⁻¹ u))
end PositiveLinearMap

namespace LinearMap
/-- Every regular real linear map `T : X →ₗ[ℝ] Y` between real vector lattices is relatively
uniformly continuous. -/
theorem IsRegular.isRelUniformContinuous {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {T : X →ₗ[ℝ] Y} (hT : PaperLib.LinearMap.IsRegular T) :
    VectorLattice.IsRelUniformContinuous T := by
  obtain ⟨T₁, T₂, rfl⟩ := PaperLib.LinearMap.isRegular_iff.mp hT
  exact fun _ _ _ _ _ _ hx ↦
    (T₁.isRelUniformContinuous.relUniformTendsto hx).sub
      (T₂.isRelUniformContinuous.relUniformTendsto hx)
end LinearMap

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Kelley Subnets and Compactness Subnet Extraction -/

section KelleySubnets
universe u v w
/-- A map `φ : Δ → Γ` between preordered index sets is a *Kelley subnet map* if every threshold
`α₀ : Γ` is eventually dominated by `φ β`. -/
def IsKelleySubnet {Γ : Type u} {Δ : Type v} [Preorder Γ] [Preorder Δ] (φ : Δ → Γ) : Prop :=
  ∀ α₀ : Γ, ∃ β₀ : Δ, ∀ β ≥ β₀, α₀ ≤ φ β

lemma isKelleySubnet_def {Γ : Type u} {Δ : Type v} [Preorder Γ] [Preorder Δ] (φ : Δ → Γ) :
    IsKelleySubnet φ = (∀ α₀ : Γ, ∃ β₀ : Δ, ∀ β ≥ β₀, α₀ ≤ φ β) := rfl

@[simp, grind =] lemma isKelleySubnet_iff {Γ : Type u} {Δ : Type v} [Preorder Γ] [Preorder Δ]
    {φ : Δ → Γ} : IsKelleySubnet φ ↔ ∀ α₀ : Γ, ∃ β₀ : Δ, ∀ β ≥ β₀, α₀ ≤ φ β := Iff.rfl

/-- Bridge between `VectorLattice.IsKelleySubnet` and `Filter.Tendsto φ Filter.atTop Filter.atTop`
on a nonempty directed domain `Δ`. -/
theorem isKelleySubnet_iff_tendsto_atTop {Γ : Type u} {Δ : Type v} [Preorder Γ] [Preorder Δ]
    [Nonempty Δ] [IsDirectedOrder Δ] {φ : Δ → Γ} :
    IsKelleySubnet φ ↔ Filter.Tendsto φ Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.symm

/-- The identity map is a Kelley subnet map. -/
theorem IsKelleySubnet.id {Γ : Type u} [Preorder Γ] : IsKelleySubnet (id : Γ → Γ) :=
  fun α₀ ↦ ⟨α₀, fun _ hβ ↦ hβ⟩

/-- Composition of Kelley subnet maps is a Kelley subnet map. -/
theorem IsKelleySubnet.comp {Γ : Type u} {Δ : Type v} {Ξ : Type w}
    [Preorder Γ] [Preorder Δ] [Preorder Ξ] {ψ : Δ → Γ} {φ : Ξ → Δ}
    (hψ : IsKelleySubnet ψ) (hφ : IsKelleySubnet φ) : IsKelleySubnet (ψ ∘ φ) := fun α₀ ↦
  let ⟨β₀, hβ₀⟩ := hψ α₀; let ⟨ξ₀, hξ₀⟩ := hφ β₀; ⟨ξ₀, fun ξ hξ ↦ hβ₀ (φ ξ) (hξ₀ ξ hξ)⟩

/-- Any monotone cofinal map between preordered sets is a Kelley subnet map. -/
theorem IsKelleySubnet.of_monotone_cofinal {Γ : Type u} {Δ : Type v} [Preorder Γ] [Preorder Δ]
    {φ : Δ → Γ} (hmono : Monotone φ) (hcof : ∀ α : Γ, ∃ β : Δ, α ≤ φ β) :
    IsKelleySubnet φ := fun α₀ ↦ let ⟨β₀, hβ₀⟩ := hcof α₀; ⟨β₀, fun _ hβ ↦ hβ₀.trans (hmono hβ)⟩

/-- Every strictly increasing sequence `φ : ℕ → ℕ` is a Kelley subnet map. -/
theorem _root_.StrictMono.isKelleySubnet {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsKelleySubnet φ :=
  IsKelleySubnet.of_monotone_cofinal hφ.monotone fun n ↦ ⟨n, hφ.id_le n⟩

/-- Passing to a Kelley subnet preserves order convergence. -/
theorem OrderTendsto.comp_kelleySubnet {Γ : Type u} {Δ : Type v} {E : Type w}
    [Preorder Γ] [Preorder Δ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} (hx : OrderTendsto x a) {φ : Δ → Γ} (hφ : IsKelleySubnet φ) :
    OrderTendsto (x ∘ φ) a := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx; refine ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; obtain ⟨β₀, hβ₀⟩ := hφ α₀
  exact ⟨β₀, fun β hβ ↦ hα₀ (φ β) (hβ₀ β hβ)⟩

/-- Passing to a Kelley subnet preserves relative uniform convergence. -/
theorem RelUniformTendsto.comp_kelleySubnet {Γ : Type u} {Δ : Type v} {X : Type w}
    [Preorder Γ] [Preorder Δ] [AddCommGroup X] [Lattice X] [Module ℝ X]
    {x : Γ → X} {a : X} (hx : RelUniformTendsto x a) {φ : Δ → Γ} (hφ : IsKelleySubnet φ) :
    RelUniformTendsto (x ∘ φ) a := by
  obtain ⟨u, hu, hbound⟩ := hx; refine ⟨u, hu, fun n hn ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound n hn; obtain ⟨β₀, hβ₀⟩ := hφ α₀
  exact ⟨β₀, fun β hβ ↦ hα₀ (φ β) (hβ₀ β hβ)⟩

private structure CompactSubnetIndex (Γ : Type u) {K : Type v}
    (x : Γ → K) (y : K) [TopologicalSpace K] : Type (max u v) where
  idx : Γ
  nbhd : {U : Set K // U ∈ nhds y}
  mem : x idx ∈ nbhd.1

/-- **Compactness Kelley Subnet Extraction**: every net `x : Γ → K` valued in a compact subset
`s ⊆ K` admits a limit `y ∈ s`, a nonempty directed preorder `Δ : Type (max u v)`, and a monotone
Kelley subnet map `φ : Δ → Γ` such that `x ∘ φ` converges topologically to `y`. -/
theorem _root_.IsCompact.exists_kelleySubnet_tendsto {Γ : Type u} {K : Type v}
    [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] [TopologicalSpace K]
    {s : Set K} (hs : IsCompact s) {x : Γ → K} (hx : ∀ α, x α ∈ s) :
    ∃ y ∈ s, ∃ (Δ : Type (max u v)) (_ : Preorder Δ) (_ : Nonempty Δ) (_ : IsDirectedOrder Δ)
      (φ : Δ → Γ), Monotone φ ∧ IsKelleySubnet φ ∧
        Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y) := by
  have hle : Filter.map x Filter.atTop ≤ Filter.principal s :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hx)
  obtain ⟨y, hys, hcl⟩ := hs hle
  have hfreq : ∀ U ∈ nhds y, ∀ α₀ : Γ, ∃ α : Γ, α₀ ≤ α ∧ x α ∈ U :=
    Filter.inf_map_atTop_neBot_iff.mp hcl
  let Δ : Type (max u v) := CompactSubnetIndex Γ x y
  let _ : Preorder Δ :=
    { le := fun δ₁ δ₂ ↦ δ₁.idx ≤ δ₂.idx ∧ δ₂.nbhd.1 ⊆ δ₁.nbhd.1
      le_refl := fun _ ↦ ⟨le_rfl, Set.Subset.rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }
  obtain ⟨α_init, _, hmem_init⟩ := hfreq Set.univ Filter.univ_mem (Classical.arbitrary Γ)
  have hneΔ : Nonempty Δ := ⟨⟨α_init, ⟨Set.univ, Filter.univ_mem⟩, hmem_init⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦ by
    obtain ⟨α₀, h₁, h₂⟩ := exists_ge_ge δ₁.idx δ₂.idx
    have hU : δ₁.nbhd.1 ∩ δ₂.nbhd.1 ∈ nhds y := Filter.inter_mem δ₁.nbhd.2 δ₂.nbhd.2
    obtain ⟨α₃, hα₃, hx₃⟩ := hfreq _ hU α₀
    exact ⟨⟨α₃, ⟨_, hU⟩, hx₃⟩, ⟨h₁.trans hα₃, Set.inter_subset_left⟩,
      ⟨h₂.trans hα₃, Set.inter_subset_right⟩⟩⟩
  refine ⟨y, hys, Δ, inferInstance, hneΔ, hdirΔ, CompactSubnetIndex.idx, fun _ _ h ↦ h.1, ?_, ?_⟩
  · intro α₀; obtain ⟨α₁, hα₁, hx₁⟩ := hfreq Set.univ Filter.univ_mem α₀
    exact ⟨⟨α₁, ⟨Set.univ, Filter.univ_mem⟩, hx₁⟩, fun _ hβ ↦ hα₁.trans hβ.1⟩
  · rw [Filter.tendsto_atTop']; intro U hU
    obtain ⟨α₁, _, hx₁⟩ := hfreq U hU (Classical.arbitrary Γ)
    exact ⟨⟨α₁, ⟨U, hU⟩, hx₁⟩, fun β hβ ↦ hβ.2 β.mem⟩
end KelleySubnets

/-! ### Sequential Order Continuity, Disjoint Convergence, Solid Norms, and Automatic Boundedness -/

section SeqDisjointAndBounded
/-- A map `f : X → Y` between lattice-ordered abelian groups is *sequentially order continuous*
($\sigma$-order continuous) if it preserves order convergence of sequences `ℕ → X`. -/
def IsSeqOrderContinuous {X Y : Type*} [AddCommGroup X] [Lattice X] [AddCommGroup Y] [Lattice Y]
    (f : X → Y) : Prop :=
  ∀ (x : ℕ → X) (a : X), OrderTendsto x a → OrderTendsto (f ∘ x) (f a)

lemma isSeqOrderContinuous_def {X Y : Type*} [AddCommGroup X] [Lattice X]
    [AddCommGroup Y] [Lattice Y] (f : X → Y) :
    IsSeqOrderContinuous f =
      (∀ (x : ℕ → X) (a : X), OrderTendsto x a → OrderTendsto (f ∘ x) (f a)) := rfl

@[simp, grind =] lemma isSeqOrderContinuous_iff {X Y : Type*} [AddCommGroup X] [Lattice X]
    [AddCommGroup Y] [Lattice Y] {f : X → Y} :
    IsSeqOrderContinuous f ↔
      ∀ (x : ℕ → X) (a : X), OrderTendsto x a → OrderTendsto (f ∘ x) (f a) := Iff.rfl

/-- Every order-continuous map is sequentially order continuous. -/
theorem IsOrderContinuous.isSeqOrderContinuous {X Y : Type*} [AddCommGroup X] [Lattice X]
    [AddCommGroup Y] [Lattice Y] {f : X → Y} (hf : IsOrderContinuous f) :
    IsSeqOrderContinuous f := fun _ _ hx ↦ hf.orderTendsto hx

/-- Constant lower-bound principle at zero: if `z_α →^o 0` and `c ≤ z α` for all `α`, then
`c ≤ 0`. -/
theorem le_zero_of_forall_le_of_orderTendsto_zero {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] {z : Γ → E} {c : E}
    (hz : OrderTendsto z 0) (hc : ∀ α : Γ, c ≤ z α) : c ≤ 0 := by
  obtain ⟨S, _, _, hglb, hbound⟩ := hz; refine hglb.2 fun s hs ↦ ?_
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  exact (hc α₀).trans ((le_abs_self (z α₀)).trans (by simpa only [sub_zero] using hα₀ α₀ le_rfl))

/-- **Order convergence from bounded finite modulus sums**: in any Archimedean lattice-ordered
abelian group `Z`, if `∑ n ∈ Finset.range M, |x n| ≤ u` for all `M : ℕ`, then `x_n →^o 0`. -/
theorem orderTendsto_zero_of_sum_abs_le {Z : Type*} [AddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [IsArchimedeanLatticeGroup Z] {x : ℕ → Z} {u : Z}
    (hsum : ∀ M : ℕ, ∑ n ∈ Finset.range M, |x n| ≤ u) : OrderTendsto x 0 := by
  have hu : 0 ≤ u := by simpa using hsum 0
  have hfin : ∀ F : Finset ℕ, ∑ j ∈ F, |x j| ≤ u := fun F ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hj)))
      fun _ _ _ ↦ abs_nonneg _).trans (hsum (F.sup (· + 1)))
  let S : Set Z := {s : Z | 0 ≤ s ∧ ∃ N : ℕ, ∀ n ≥ N, |x n| ≤ s}
  refine ⟨S, ⟨u, hu, 0, fun n _ ↦ by simpa using hfin {n}⟩, ?_, ⟨fun _ hs ↦ hs.1, ?_⟩, ?_⟩
  · rintro s₁ ⟨hs₁, N₁, h₁⟩ s₂ ⟨hs₂, N₂, h₂⟩
    exact ⟨s₁ ⊓ s₂, ⟨le_inf hs₁ hs₂, max N₁ N₂, fun n hn ↦
      le_inf (h₁ n ((le_max_left _ _).trans hn)) (h₂ n ((le_max_right _ _).trans hn))⟩,
      inf_le_left, inf_le_right⟩
  · intro w hw; set v := w⁺
    have hv_le : ∀ s ∈ S, v ≤ s := fun s hs ↦ sup_le (hw hs) hs.1
    have hind : ∀ (k : ℕ) (F : Finset ℕ), u - (∑ j ∈ F, |x j|) - k • v ∈ S := fun k ↦ by
      induction k with
      | zero =>
        intro F; rw [zero_nsmul, sub_zero]
        refine ⟨sub_nonneg.mpr (hfin F), F.sup (· + 1), fun n hn ↦ ?_⟩
        have hnF : n ∉ F := fun hmem ↦ by have := Finset.le_sup (f := (· + 1)) hmem; omega
        have hins := hfin (insert n F); rw [Finset.sum_insert hnF, add_comm] at hins
        exact le_sub_left_of_add_le hins
      | succ k ih =>
        intro F
        refine ⟨by rw [succ_nsmul, ← sub_sub]; exact sub_nonneg.mpr (hv_le _ (ih F)),
          F.sup (· + 1), fun n hn ↦ ?_⟩
        have hnF : n ∉ F := fun hmem ↦ by have := Finset.le_sup (f := (· + 1)) hmem; omega
        have hkn : v ≤ u - (|x n| + ∑ j ∈ F, |x j|) - k • v := by
          simpa [Finset.sum_insert hnF] using hv_le _ (ih (insert n F))
        rw [show u - (|x n| + ∑ j ∈ F, |x j|) - k • v =
          (u - (∑ j ∈ F, |x j|) - k • v) - |x n| by abel] at hkn
        rw [succ_nsmul, ← sub_sub]
        exact le_sub_iff_add_le.mpr (by simpa [add_comm] using le_sub_iff_add_le.mp hkn)
    have hv0 : v = 0 := IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (posPart_nonneg w) hu fun k ↦ sub_nonneg.mp (by simpa using (hind k ∅).1)
    exact (le_posPart w).trans_eq hv0
  · rintro s ⟨_, N, hN⟩; exact ⟨N, fun n hn ↦ by simpa only [sub_zero] using hN n hn⟩

/-- **Order convergence of order-bounded pairwise disjoint sequences**: in any Archimedean
lattice-ordered abelian group `Z`, every order-bounded pairwise disjoint sequence `x : ℕ → Z`
order-converges to `0`. -/
theorem orderTendsto_zero_of_disjoint_bdd {Z : Type*} [AddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [IsArchimedeanLatticeGroup Z] {x : ℕ → Z}
    (hbdd : IsOrderBoundedSet (Set.range x)) (hdisj : Pairwise (Disjoint on x)) :
    OrderTendsto x 0 := by
  obtain ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  refine orderTendsto_zero_of_sum_abs_le (u := u) fun M ↦ ?_
  have hdisj_sum : ∀ m : ℕ, (0 ≤ ∑ n ∈ Finset.range m, |x n|) ∧
      (∑ n ∈ Finset.range m, |x n| ≤ u) ∧
      ∀ k : ℕ, m ≤ k → Disjoint (∑ n ∈ Finset.range m, |x n|) |x k| := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨le_rfl, hu0, fun k _ ↦ by
        rw [Finset.range_zero, Finset.sum_empty]; exact disjoint_zero_left |x k|⟩
    | succ m ih =>
      obtain ⟨hnn, hle, hd⟩ := ih; rw [Finset.sum_range_succ]
      refine ⟨add_nonneg hnn (abs_nonneg _), ?_, fun k hk ↦ ?_⟩
      · rw [add_eq_sup_of_disjoint_of_nonneg hnn (abs_nonneg _) (hd m le_rfl)]
        exact sup_le hle (hu _ ⟨m, rfl⟩)
      · exact disjoint_add_left (hd k (by omega))
          (disjoint_abs_left.mpr (disjoint_abs_right.mpr (hdisj (by omega))))
  exact (hdisj_sum M).2.1
end SeqDisjointAndBounded
end VectorLattice

/-- Every normed real vector lattice (`[NormedSpace ℝ X] [HasSolidNorm X]`) is Archimedean. -/
theorem HasSolidNorm.toIsArchimedeanLatticeGroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] :
    IsArchimedeanLatticeGroup X where
  eq_zero_of_forall_nsmul_le x y hx hy hbound := by
    have hnorm : ∀ n : ℕ, n • ‖x‖ ≤ ‖y‖ := fun n ↦ by
      have hle : |(n : ℝ) • x| ≤ |y| := by
        rw [Nat.cast_smul_eq_nsmul, abs_of_nonneg (nsmul_nonneg hx n), abs_of_nonneg hy]
        exact hbound n
      simpa only [norm_smul, Real.norm_natCast, nsmul_eq_mul] using HasSolidNorm.solid hle
    exact norm_eq_zero.mp <|
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (norm_nonneg x) (norm_nonneg y) hnorm

namespace VectorLattice
open PaperLib.VectorLattice
section AutomaticOrderBoundedness
private structure UnboundedIntervalIndex (Y : Type*) [Zero Y] [LE Y] where
  step : {n : ℕ // 0 < n}
  bound : {b : Y // 0 ≤ b}

/-- **Aliprantis–Burkinshaw automatic order boundedness**: every order-continuous linear map
`T : X →ₗ[ℝ] Y` from an Archimedean real vector lattice `X` to a lattice-ordered real vector space
`Y` is order bounded (`VectorLattice.IsOrderBounded T`). -/
theorem isOrderBounded_of_isOrderContinuous_linearMap {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    (T : X →ₗ[ℝ] Y) (hT : IsOrderContinuous T) : IsOrderBounded T := by
  rw [isOrderBounded_iff_Icc_neg_self]; intro e he
  have hIcc0 : ∀ ⦃w : X⦄, 0 ≤ w → IsOrderBoundedSet (T '' Set.Icc 0 w) := fun w hw ↦ by
    by_contra hunb
    have hex : ∀ (n : ℕ), 0 < n → ∀ (b : Y), 0 ≤ b →
        ∃ z ∈ Set.Icc 0 ((n : ℝ)⁻¹ • w), ¬ |T z| ≤ b := fun n hn b hb ↦ by
      by_contra hall; push Not at hall
      refine hunb (isOrderBoundedSet_iff_exists_abs_le.mpr ⟨n • b, nsmul_nonneg hb n, ?_⟩)
      rintro _ ⟨x, ⟨hx0, hxw⟩, rfl⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hz_mem : (n : ℝ)⁻¹ • x ∈ Set.Icc 0 ((n : ℝ)⁻¹ • w) :=
        ⟨smul_nonneg (inv_nonneg.mpr hn_pos.le) hx0,
         smul_le_smul_of_nonneg_left hxw (inv_nonneg.mpr hn_pos.le)⟩
      have hTx : T x = n • T ((n : ℝ)⁻¹ • x) := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne',
          one_smul]
      rw [hTx, abs_nsmul_of_addGroup]; exact nsmul_le_nsmul_right (hall _ hz_mem) n
    let Γ := UnboundedIntervalIndex Y
    let _ : Preorder Γ := { le := fun γ₁ γ₂ ↦ γ₁.step.1 ≤ γ₂.step.1 ∧ γ₁.bound.1 ≤ γ₂.bound.1,
                            le_refl := fun _ ↦ ⟨le_rfl, le_rfl⟩,
                            le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩ }
    have _ : Nonempty Γ := ⟨⟨⟨1, Nat.one_pos⟩, ⟨0, le_rfl⟩⟩⟩
    have _ : IsDirectedOrder Γ := ⟨fun γ₁ γ₂ ↦
      ⟨⟨⟨max γ₁.step.1 γ₂.step.1, lt_of_lt_of_le γ₁.step.2 (le_max_left _ _)⟩,
        ⟨γ₁.bound.1 ⊔ γ₂.bound.1, le_sup_of_le_left γ₁.bound.2⟩⟩,
       ⟨le_max_left _ _, le_sup_left⟩, ⟨le_max_right _ _, le_sup_right⟩⟩⟩
    let z : Γ → X := fun γ ↦ (hex γ.step.1 γ.step.2 γ.bound.1 γ.bound.2).choose
    have hz_spec : ∀ γ : Γ, z γ ∈ Set.Icc 0 ((γ.step.1 : ℝ)⁻¹ • w) ∧ ¬ |T (z γ)| ≤ γ.bound.1 :=
      fun γ ↦ (hex γ.step.1 γ.step.2 γ.bound.1 γ.bound.2).choose_spec
    have hz_tendsto : OrderTendsto z 0 := OrderTendsto.of_forall_pos_nat_inv_smul hw fun m hm ↦
      ⟨⟨⟨m, hm⟩, ⟨0, le_rfl⟩⟩, fun γ hγ ↦ by
        rw [sub_zero, abs_of_nonneg (hz_spec γ).1.1]
        exact (hz_spec γ).1.2.trans <| smul_le_smul_of_nonneg_right
          ((inv_le_inv₀ (Nat.cast_pos.mpr γ.step.2) (Nat.cast_pos.mpr hm)).mpr
            (Nat.cast_le.mpr hγ.1)) hw⟩
    have hTz : OrderTendsto (T ∘ z) 0 := by simpa only [map_zero] using hT.orderTendsto hz_tendsto
    obtain ⟨γ₀, c, hc0, hcb⟩ := hTz.eventually_bdd
    let γ₁ : Γ := ⟨γ₀.step, ⟨γ₀.bound.1 ⊔ c, le_sup_of_le_right hc0⟩⟩
    exact (hz_spec γ₁).2 ((hcb γ₁ ⟨le_rfl, le_sup_left⟩).trans le_sup_right)
  obtain ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
    (hIcc0 (add_nonneg he he : 0 ≤ e + e))
  refine isOrderBoundedSet_iff_exists_abs_le.mpr ⟨u + |T e|, add_nonneg hu0 (abs_nonneg _), ?_⟩
  rintro _ ⟨x, ⟨hxe, hex'⟩, rfl⟩
  have hmem : x + e ∈ Set.Icc 0 (e + e) :=
    ⟨by simpa using add_le_add_left hxe e, add_le_add_left hex' e⟩
  rw [show T x = T (x + e) + (-T e) by rw [map_add, add_neg_cancel_right]]
  exact (abs_add_le _ _).trans
    (by rw [abs_neg]; exact add_le_add (hu _ ⟨x + e, hmem, rfl⟩) le_rfl)
end AutomaticOrderBoundedness
end VectorLattice

namespace LinearMap
/-- Bridge between `PaperLib.LinearMap.IsOrderBounded` and `VectorLattice.IsOrderBounded` for
linear maps between lattice-ordered modules. -/
theorem isOrderBounded_iff_vectorLattice_isOrderBounded {R X Y : Type*} [Semiring R]
    [AddCommGroup X] [Lattice X] [Module R X]
    [AddCommGroup Y] [Lattice Y] [Module R Y] {T : X →ₗ[R] Y} :
    PaperLib.LinearMap.IsOrderBounded T ↔ VectorLattice.IsOrderBounded T := by
  rw [PaperLib.LinearMap.isOrderBounded_iff]
  refine ⟨fun hT S ⟨a, b, hS⟩ ↦ ?_, fun hT a b _ ↦
    VectorLattice.isOrderBoundedSet_iff_bddBelow_and_bddAbove.mp
      (hT (VectorLattice.isOrderBoundedSet_Icc a b))⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (VectorLattice.isOrderBoundedSet_iff_bddBelow_and_bddAbove.mpr
      (hT ((hS hx).1.trans (hS hx).2))).subset (Set.image_mono hS)

/-- `PaperLib.LinearMap.IsOrderBounded` form of Aliprantis–Burkinshaw automatic order boundedness.
-/
theorem isOrderBounded_of_isOrderContinuous {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanLatticeGroup X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {T : X →ₗ[ℝ] Y} (hT : PaperLib.VectorLattice.IsOrderContinuous T) :
    PaperLib.LinearMap.IsOrderBounded T :=
  isOrderBounded_iff_vectorLattice_isOrderBounded.mpr
    (VectorLattice.isOrderBounded_of_isOrderContinuous_linearMap T hT)
end LinearMap

/-- `EventuallyConstSeq` is an Archimedean lattice-ordered abelian group. -/
instance EventuallyConstSeq.instIsArchimedeanLatticeGroup :
    IsArchimedeanLatticeGroup PaperLib.EventuallyConstSeq where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb := Subtype.ext <| funext fun k ↦
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hx k) (hy k) fun m ↦ hb m k

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Non-Vacuity and Separation Benchmarks -/

section Benchmarks
/-- `RightFAlgebraProd` is a non-commutative Archimedean $d$-algebra (yet not an $f$-algebra). -/
instance _root_.VectorLattice.RightFAlgebraProd.instIsDAlgebra : IsDAlgebra RightFAlgebraProd where
  mul_nonneg := RightFAlgebraProd.mul_nonneg
  mul_inf_of_nonneg _ _ _ hu :=
    RightFAlgebraProd.ext (mul_min_of_nonneg _ _ hu.1) (mul_min_of_nonneg _ _ hu.2)
  inf_mul_of_nonneg _ _ _ hu :=
    RightFAlgebraProd.ext (min_mul_of_nonneg _ _ hu.1) (min_mul_of_nonneg _ _ hu.1)

/-- `RightFAlgebraProd` is right straight. -/
instance _root_.VectorLattice.RightFAlgebraProd.instIsRightStraightLAlgebra :
    IsRightStraightLAlgebra RightFAlgebraProd where
  nonneg_of_forall_mul_nonneg _ hx :=
    let h1 := hx ⟨1, 0⟩ ⟨zero_le_one, le_rfl⟩; ⟨by simpa using h1.1, by simpa using h1.2⟩

/-- Separation witness: `RightFAlgebraProd` is right straight but not left straight. -/
theorem RightFAlgebraProd.not_isLeftStraightLAlgebra :
    ¬ IsLeftStraightLAlgebra RightFAlgebraProd := fun h ↦ by
  have hle := (RightFAlgebraProd.le_iff.mp <|
    h.nonneg_of_forall_nonneg_mul (x := ⟨0, -1⟩) fun u _ ↦ by
      change 0 ≤ u.fst * 0 ∧ 0 ≤ u.snd * 0; simp).2
  simp only [RightFAlgebraProd.zero_snd] at hle; linarith

/-- Opposite separation witness: `RightFAlgebraProdᵐᵒᵖ` is left straight but not right straight. -/
theorem not_isRightStraightLAlgebra_op_rightFAlgebraProd :
    ¬ IsRightStraightLAlgebra RightFAlgebraProdᵐᵒᵖ := fun h ↦
  RightFAlgebraProd.not_isLeftStraightLAlgebra
    ⟨fun x hx ↦ MulOpposite.op_nonneg.mp <|
      h.nonneg_of_forall_mul_nonneg (x := MulOpposite.op x) fun u hu ↦
        MulOpposite.op_nonneg.mpr (hx u.unop (MulOpposite.unop_nonneg.mpr hu))⟩

/-- Positive witness: `((n + 1 : ℕ) : ℝ)⁻¹` converges relatively uniformly to `0` in `ℝ`. -/
theorem relUniformTendsto_inv_succ_real :
    RelUniformTendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 := by
  refine ⟨1, zero_le_one, fun n hn ↦ ⟨n, fun m hm ↦ ?_⟩⟩
  rw [sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul, mul_one]
  exact (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos m)) (Nat.cast_pos.mpr hn)).mpr
    (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))

/-- Sharpness witness: in the non-Archimedean space `ℝ ×ₗ ℝ`, relative uniform limits are not
unique (`0` converges relatively uniformly to both `0` and `toLex (0, 1)`). -/
theorem exists_relUniformTendsto_ne_realLexProd :
    ∃ a b : ℝ ×ₗ ℝ, a ≠ b ∧ RelUniformTendsto (fun _ : ℕ ↦ (0 : ℝ ×ₗ ℝ)) a ∧
      RelUniformTendsto (fun _ : ℕ ↦ (0 : ℝ ×ₗ ℝ)) b := by
  refine ⟨0, toLex (0, 1), fun h ↦ zero_ne_one (congrArg (fun p : ℝ ×ₗ ℝ ↦ (ofLex p).2) h),
    relUniformTendsto_const 0, toLex (1, 0), Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one),
    fun n hn ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
  have habs : |(0 : ℝ ×ₗ ℝ) - toLex (0, 1)| = toLex (0, 1) := by
    rw [zero_sub, abs_neg]
    exact abs_of_nonneg (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, zero_le_one⟩))
  have hsmul : (n : ℝ)⁻¹ • (toLex ((1 : ℝ), (0 : ℝ)) : ℝ ×ₗ ℝ) = toLex ((n : ℝ)⁻¹, 0) := by
    change toLex ((n : ℝ)⁻¹ • (1 : ℝ), (n : ℝ)⁻¹ • (0 : ℝ)) = _; simp
  rw [habs, hsmul]
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (inv_pos.mpr (Nat.cast_pos.mpr hn)))

/-- Infinite-dimensional disjoint convergence witness: `n ↦ Pi.single n (1 : ℝ)` order-converges
to `0` in `ℕ → ℝ`. -/
theorem orderTendsto_pi_single_one_zero :
    OrderTendsto (fun n : ℕ ↦ Pi.single n (1 : ℝ)) 0 := by
  classical
  refine orderTendsto_zero_of_disjoint_bdd
    (isOrderBoundedSet_iff_exists_abs_le.mpr ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩) ?_
  · rintro _ ⟨n, rfl⟩ k; by_cases h : k = n <;> simp [h]
  · intro m n hmn
    change Disjoint (Pi.single (M := fun _ : ℕ ↦ ℝ) m 1) (Pi.single (M := fun _ : ℕ ↦ ℝ) n 1)
    rw [disjoint_iff]; funext k
    by_cases hkm : k = m
    · subst hkm; simp [hmn]
    · simp [hkm]

/-- Infinite-dimensional automatic-order-boundedness witness: `eventuallyConstTailSum` on
`EventuallyConstSeq` is a linear functional that is not order continuous. -/
theorem not_isOrderContinuous_eventuallyConstTailSum :
    ¬ IsOrderContinuous PaperLib.eventuallyConstTailSum := fun h ↦
  PaperLib.not_isOrderBounded_eventuallyConstTailSum
    (LinearMap.isOrderBounded_of_isOrderContinuous h)
end Benchmarks
end VectorLattice
