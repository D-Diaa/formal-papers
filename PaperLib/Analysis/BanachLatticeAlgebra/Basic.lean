module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Banach Lattice Algebras, Lattice-Algebra Ideals, and the Kakutani–Martignon Theorem

This module develops real Banach lattice algebras, lattice-algebra ideals and quotients, principal
order-unit ideals, and the Kakutani–Martignon isometric representation theorem for `AM`-algebras
with unit:

1. **Lattice-ordered rings and positivity of the identity**:
   `BanachLatticeAlgebra.IsLatticeOrderedRing`, `BanachLatticeAlgebra.abs_mul_le`,
   Bernau–Huijsmans identity positivity (`BanachLatticeAlgebra.one_nonneg_of_norm_one_le`,
   `BanachLatticeAlgebra.one_nonneg`), `BanachLatticeAlgebra.IsNonnegElem`, and
   `BanachLatticeAlgebra.IsAMAlgebraWithUnit` with `instIsAMAlgebraWithUnitContinuousMap`.
2. **Principal order-unit ideals (`BanachLatticeAlgebra.OrderUnitIdeal u`)**: order-unit gauge
   norm, `NormedAddCommGroup`, `NormedSpace ℝ`, `HasSolidNorm`, `HasAMNorm`, `CompleteSpace`,
   Riesz-homomorphism separation (`BanachLatticeAlgebra.OrderUnitIdeal.le_iff_forall_rieszHom`),
   and Kakutani's isometric Banach-lattice representation
   (`BanachLatticeAlgebra.OrderUnitIdeal.exists_linearIsometryEquiv_continuousMap`).
3. **Lattice-algebra ideals and quotients**: `BanachLatticeAlgebra.IsIdeal`,
   `BanachLatticeAlgebra.IsMaximalIdeal`, `BanachLatticeAlgebra.principalIdeal`, closure stability,
   unit-ball separation `1 ≤ ‖1 - x‖`, Zorn existence and closedness of maximal ideals, and the
   normed lattice-algebra quotient `BanachLatticeAlgebra.Quotient I`.
4. **Martignon uniqueness and Kakutani–Martignon representation**:
   `ContinuousMap.eq_mul_of_bilinear_nonneg_one`,
   `BanachLatticeAlgebra.exists_linearIsometryEquiv_continuousMap_mul`,
   `BanachLatticeAlgebra.exists_algEquiv_continuousMap`, and `BanachLatticeAlgebra.mul_comm`.

## Main declarations

- `BanachLatticeAlgebra.IsLatticeOrderedRing`, `BanachLatticeAlgebra.isLatticeOrderedRing_iff`,
  `BanachLatticeAlgebra.abs_mul_le`, `BanachLatticeAlgebra.one_nonneg_of_norm_one_le`,
  `BanachLatticeAlgebra.one_nonneg`, `BanachLatticeAlgebra.IsNonnegElem`
- `BanachLatticeAlgebra.IsAMAlgebraWithUnit`, `BanachLatticeAlgebra.isAMAlgebraWithUnit_iff`,
  `BanachLatticeAlgebra.abs_le_norm_smul_one`, `BanachLatticeAlgebra.abs_le_smul_one_iff`,
  `BanachLatticeAlgebra.instIsAMAlgebraWithUnitContinuousMap`
- `BanachLatticeAlgebra.orderUnitSubmodule`, `BanachLatticeAlgebra.OrderUnitIdeal`,
  `BanachLatticeAlgebra.OrderUnitIdeal.unit`,
  `BanachLatticeAlgebra.OrderUnitIdeal.abs_val_le_norm_smul`,
  `BanachLatticeAlgebra.OrderUnitIdeal.norm_val_le`,
  `BanachLatticeAlgebra.OrderUnitIdeal.norm_unit`,
  `BanachLatticeAlgebra.OrderUnitIdeal.le_iff_forall_rieszHom`,
  `BanachLatticeAlgebra.OrderUnitIdeal.exists_linearIsometryEquiv_continuousMap`
- `BanachLatticeAlgebra.IsIdeal`, `BanachLatticeAlgebra.IsMaximalIdeal`,
  `BanachLatticeAlgebra.principalIdeal`, `BanachLatticeAlgebra.IsIdeal.topologicalClosure`,
  `BanachLatticeAlgebra.IsIdeal.exists_isMaximalIdeal_le`,
  `BanachLatticeAlgebra.IsMaximalIdeal.isClosed`, `BanachLatticeAlgebra.Quotient`
- `ContinuousMap.eq_mul_of_bilinear_nonneg_one`,
  `BanachLatticeAlgebra.exists_linearIsometryEquiv_continuousMap_mul`,
  `BanachLatticeAlgebra.exists_algEquiv_continuousMap`, `BanachLatticeAlgebra.mul_comm`
-/

@[expose] public section

open Filter Metric Topology
open scoped ENNReal

universe u

namespace BanachLatticeAlgebra

/-! ### Section 1: Lattice-Ordered Rings, Positivity of Identity, and AM-Algebras with Unit -/

/-- A (not necessarily unital or commutative) ring `A` equipped with a lattice structure is a
*lattice-ordered ring* if the product of two nonnegative elements is nonnegative. -/
class IsLatticeOrderedRing (A : Type*) [NonUnitalRing A] [Lattice A] : Prop where
  /-- Products of nonnegative elements are nonnegative. -/
  mul_nonneg : ∀ ⦃x y : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y

@[simp, grind =]
theorem isLatticeOrderedRing_iff (A : Type*) [NonUnitalRing A] [Lattice A] :
    IsLatticeOrderedRing A ↔ ∀ ⦃x y : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y :=
  ⟨fun h ↦ h.mul_nonneg, fun h ↦ ⟨h⟩⟩

instance instIsLatticeOrderedRingReal : IsLatticeOrderedRing ℝ where
  mul_nonneg _ _ hx hy := _root_.mul_nonneg hx hy

instance instIsLatticeOrderedRingProd {A B : Type*} [NonUnitalRing A] [Lattice A]
    [IsLatticeOrderedRing A] [NonUnitalRing B] [Lattice B] [IsLatticeOrderedRing B] :
    IsLatticeOrderedRing (A × B) where
  mul_nonneg _ _ hx hy :=
    ⟨IsLatticeOrderedRing.mul_nonneg hx.1 hy.1, IsLatticeOrderedRing.mul_nonneg hx.2 hy.2⟩

instance instIsLatticeOrderedRingPi {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalRing (A i)]
    [∀ i, Lattice (A i)] [∀ i, IsLatticeOrderedRing (A i)] : IsLatticeOrderedRing (∀ i, A i) where
  mul_nonneg _ _ hx hy i := IsLatticeOrderedRing.mul_nonneg (hx i) (hy i)

instance instIsLatticeOrderedRingContinuousMap {K A : Type*} [TopologicalSpace K]
    [NonUnitalRing A] [TopologicalSpace A] [IsTopologicalRing A] [Lattice A]
    [TopologicalLattice A] [IsLatticeOrderedRing A] : IsLatticeOrderedRing C(K, A) where
  mul_nonneg _ _ hf hg t := IsLatticeOrderedRing.mul_nonneg (hf t) (hg t)

/-- Every $f$-algebra is a lattice-ordered ring. -/
instance (priority := 100) instIsLatticeOrderedRingOfIsFAlgebra {A : Type*}
    [NonUnitalRing A] [Lattice A] [VectorLattice.IsFAlgebra A] : IsLatticeOrderedRing A where
  mul_nonneg := VectorLattice.IsFAlgebra.mul_nonneg

/-- Every normed Riesz space is an Archimedean $\ell$-group. -/
theorem isArchimedeanLatticeGroup_of_hasSolidNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    IsArchimedeanLatticeGroup E where
  eq_zero_of_forall_nsmul_le x y hx _ hb := by
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg x))
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ / ‖x‖)
    have hle : ‖n • x‖ ≤ ‖y‖ := norm_le_norm_of_nonneg_of_le (nsmul_nonneg hx n) (hb n)
    rw [← Nat.cast_smul_eq_nsmul ℝ n x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)] at hle
    exact ((div_lt_iff₀ hpos).mp hn).not_ge hle

/-- Left multiplication by a nonnegative element is monotone in a lattice-ordered ring. -/
theorem mul_le_mul_of_nonneg_left {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
    [IsLatticeOrderedRing A] {a b c : A} (hbc : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  rw [← sub_nonneg, ← mul_sub]; exact IsLatticeOrderedRing.mul_nonneg ha (sub_nonneg.mpr hbc)

/-- Right multiplication by a nonnegative element is monotone in a lattice-ordered ring. -/
theorem mul_le_mul_of_nonneg_right {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
    [IsLatticeOrderedRing A] {a b c : A} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [← sub_nonneg, ← sub_mul]; exact IsLatticeOrderedRing.mul_nonneg (sub_nonneg.mpr hab) hc

/-- The self-product `x * x` of a nonnegative element is nonnegative. -/
theorem sq_nonneg_of_nonneg {A : Type*} [NonUnitalRing A] [Lattice A] [IsLatticeOrderedRing A]
    {x : A} (hx : 0 ≤ x) : 0 ≤ x * x :=
  IsLatticeOrderedRing.mul_nonneg hx hx

/-- Natural powers of a nonnegative element are nonnegative for positive exponents `1 ≤ n`. -/
theorem pow_nonneg_of_nonneg {R : Type*} [Ring R] [Lattice R] [IsLatticeOrderedRing R]
    {x : R} (hx : 0 ≤ x) : ∀ {n : ℕ}, 1 ≤ n → 0 ≤ x ^ n
  | 0, hn => (Nat.not_succ_le_zero 0 hn).elim
  | 1, _ => by simpa only [pow_one] using hx
  | n + 2, _ => pow_succ x (n + 1) ▸
      IsLatticeOrderedRing.mul_nonneg (pow_nonneg_of_nonneg hx (Nat.succ_pos n)) hx

/-- **Modulus submultiplicativity**: in any lattice-ordered ring, `|x * y| ≤ |x| * |y|`. -/
theorem abs_mul_le {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
    [IsLatticeOrderedRing A] (x y : A) : |x * y| ≤ |x| * |y| := by
  set p := x⁺ * y⁺ + x⁻ * y⁻
  set q := x⁺ * y⁻ + x⁻ * y⁺
  have hp : 0 ≤ p := add_nonneg
    (IsLatticeOrderedRing.mul_nonneg (posPart_nonneg x) (posPart_nonneg y))
    (IsLatticeOrderedRing.mul_nonneg (negPart_nonneg x) (negPart_nonneg y))
  have hq : 0 ≤ q := add_nonneg
    (IsLatticeOrderedRing.mul_nonneg (posPart_nonneg x) (negPart_nonneg y))
    (IsLatticeOrderedRing.mul_nonneg (negPart_nonneg x) (posPart_nonneg y))
  have hxy : x * y = p - q := by
    conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
    simp only [p, q, sub_mul, mul_sub]; abel
  have habs : |x| * |y| = p + q := by
    rw [← posPart_add_negPart x, ← posPart_add_negPart y]
    simp only [p, q, add_mul, mul_add]; abel
  change (x * y) ⊔ -(x * y) ≤ |x| * |y|
  rw [hxy, habs]
  exact sup_le ((sub_le_self p hq).trans (le_add_of_nonneg_right hq))
    (by rw [neg_sub]; exact (sub_le_self q hp).trans (le_add_of_nonneg_left hp))

/-- **Bernau–Huijsmans Theorem**: in any normed lattice-ordered real algebra `A`, if
`‖(1 : A)‖ ≤ 1`, then the multiplicative identity is nonnegative (`0 ≤ (1 : A)`). -/
theorem one_nonneg_of_norm_one_le {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [HasSolidNorm A] [IsLatticeOrderedRing A] (h1 : ‖(1 : A)‖ ≤ 1) :
    (0 : A) ≤ 1 := by
  set u : A := (1 : A)⁺
  set v : A := (1 : A)⁻
  have hu0 : 0 ≤ u := posPart_nonneg 1
  have hv0 : 0 ≤ v := negPart_nonneg 1
  have hu_eq : u = 1 + v := eq_add_of_sub_eq (posPart_sub_negPart (1 : A))
  have hu_norm : ‖u‖ ≤ 1 :=
    (norm_le_norm_of_nonneg_of_le hu0
      (posPart_add_negPart (1 : A) ▸ le_add_of_nonneg_right hv0)).trans
      ((norm_abs_eq_norm (1 : A)).trans_le h1)
  have hu_sq : u + v ≤ u ^ 2 := by
    have hexp : u ^ 2 = (u + v) + v * v := by
      rw [sq, hu_eq]; simp only [add_mul, mul_add, mul_one, one_mul]; abel
    exact hexp ▸ le_add_of_nonneg_right (IsLatticeOrderedRing.mul_nonneg hv0 hv0)
  have hind : ∀ n : ℕ, u + n • v ≤ u ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hexp : (u + n • v) * u = u ^ 2 + n • v + (n • v) * v := by
        conv_lhs => rw [add_mul, ← sq]
        conv_lhs => rhs; rw [hu_eq, mul_add, mul_one]
        abel
      calc u + (n + 1) • v = (u + v) + n • v := by rw [succ_nsmul]; abel
        _ ≤ u ^ 2 + n • v := add_le_add_left hu_sq _
        _ ≤ u ^ 2 + n • v + (n • v) * v :=
            le_add_of_nonneg_right (IsLatticeOrderedRing.mul_nonneg (nsmul_nonneg hv0 n) hv0)
        _ = (u + n • v) * u := hexp.symm
        _ ≤ u ^ (n + 2) := pow_succ u (n + 1) ▸ mul_le_mul_of_nonneg_right ih hu0
  have hv_norm : ‖v‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg v)
    by_contra! hv_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖v‖)
    have hnorm_le : ‖n • v‖ ≤ 1 :=
      (norm_le_norm_of_nonneg_of_le (nsmul_nonneg hv0 n)
        ((le_add_of_nonneg_left hu0).trans (hind n))).trans
        ((norm_pow_le' u (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg u) hu_norm))
    rw [← Nat.cast_smul_eq_nsmul ℝ n v, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)] at hnorm_le
    exact ((div_lt_iff₀ hv_pos).mp hn).not_ge hnorm_le
  have h1_eq : (1 : A) = u := by
    rw [← posPart_sub_negPart (1 : A)]; change u - v = u; rw [norm_eq_zero.mp hv_norm, sub_zero]
  exact h1_eq ▸ hu0

/-- In any normed lattice-ordered real algebra `A` with `NormOneClass A`, `(0 : A) ≤ 1`. -/
theorem one_nonneg {A : Type*} [NormedRing A] [NormOneClass A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [HasSolidNorm A] [IsLatticeOrderedRing A] : (0 : A) ≤ 1 :=
  one_nonneg_of_norm_one_le norm_one.le

/-- Domain predicate typeclass recording that `u : X` is nonnegative (`0 ≤ u`). -/
class IsNonnegElem {X : Type*} [Zero X] [LE X] (u : X) : Prop where
  /-- Positivity witness `0 ≤ u`. -/
  nonneg : 0 ≤ u

@[simp, grind =]
theorem isNonnegElem_iff {X : Type*} [Zero X] [LE X] {u : X} : IsNonnegElem u ↔ 0 ≤ u :=
  ⟨fun h ↦ h.nonneg, fun h ↦ ⟨h⟩⟩

/-- In any normed lattice-ordered real algebra `A` with `NormOneClass A`, `(1 : A)` is a
nonnegative element. -/
instance instIsNonnegElemOne {A : Type*} [NormedRing A] [NormOneClass A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [HasSolidNorm A] [IsLatticeOrderedRing A] :
    IsNonnegElem (1 : A) :=
  ⟨one_nonneg⟩

/-- A normed lattice-ordered real algebra `A` is an *`AM`-algebra with unit* if `‖(1 : A)‖ = 1`,
`(1 : A)` is a strong order unit, and `‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • 1}`. -/
class IsAMAlgebraWithUnit (A : Type*) [NormedRing A] [Module ℝ A] [Lattice A] : Prop
    extends NormOneClass A, IsLatticeOrderedRing A where
  /-- Every element is bounded in modulus by a nonnegative real multiple of `1`. -/
  exists_abs_le_smul_one : ∀ x : A, ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • (1 : A)
  /-- The norm coincides with the order-unit gauge associated with `1`. -/
  norm_eq_sInf : ∀ x : A, ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • (1 : A)}

@[simp, grind =]
theorem isAMAlgebraWithUnit_iff (A : Type*) [NormedRing A] [Module ℝ A] [Lattice A] :
    IsAMAlgebraWithUnit A ↔
      NormOneClass A ∧ IsLatticeOrderedRing A ∧
        (∀ x : A, ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • (1 : A)) ∧
        (∀ x : A, ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • (1 : A)}) :=
  ⟨fun h ↦ ⟨h.toNormOneClass, h.toIsLatticeOrderedRing, h.exists_abs_le_smul_one, h.norm_eq_sInf⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦
     { toNormOneClass := h1, toIsLatticeOrderedRing := h2
       exists_abs_le_smul_one := h3, norm_eq_sInf := h4 }⟩

/-- In an `AM`-algebra with unit, every element satisfies `|x| ≤ ‖x‖ • 1`. -/
theorem abs_le_norm_smul_one {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsAMAlgebraWithUnit A] (x : A) :
    |x| ≤ ‖x‖ • (1 : A) := by
  let _ : IsArchimedeanLatticeGroup A := isArchimedeanLatticeGroup_of_hasSolidNorm
  obtain ⟨r₀, _, hrx₀⟩ := IsAMAlgebraWithUnit.exists_abs_le_smul_one x
  have hne : {r : ℝ | 0 < r ∧ |x| ≤ r • (1 : A)}.Nonempty :=
    ⟨r₀ + 1, by linarith, hrx₀.trans
      (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right one_nonneg)⟩
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul one_nonneg fun ε hε ↦ ?_
  have hlt : sInf {r : ℝ | 0 < r ∧ |x| ≤ r • (1 : A)} < ‖x‖ + ε :=
    IsAMAlgebraWithUnit.norm_eq_sInf x ▸ lt_add_of_pos_right ‖x‖ hε
  obtain ⟨r, ⟨_, hrx⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact hrx.trans ((smul_le_smul_of_nonneg_right hr_lt.le one_nonneg).trans_eq (add_smul ‖x‖ ε 1))

/-- In an `AM`-algebra with unit, `|x| ≤ r • 1 ↔ ‖x‖ ≤ r` for every `0 ≤ r`. -/
theorem abs_le_smul_one_iff {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsAMAlgebraWithUnit A]
    {x : A} {r : ℝ} (hr : 0 ≤ r) : |x| ≤ r • (1 : A) ↔ ‖x‖ ≤ r :=
  ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ IsAMAlgebraWithUnit.norm_eq_sInf x ▸
      csInf_le ⟨0, fun _ hr' ↦ hr'.1.le⟩
        ⟨by positivity,
          h.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hε.le) one_nonneg)⟩,
    fun h ↦ (abs_le_norm_smul_one x).trans (smul_le_smul_of_nonneg_right h one_nonneg)⟩

/-- Every `AM`-algebra with unit carries an abstract `M`-norm (`HasAMNorm`). -/
theorem hasAMNorm_of_isAMAlgebraWithUnit {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsAMAlgebraWithUnit A] :
    HasAMNorm A where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    rw [← abs_le_smul_one_iff (le_max_of_le_left (norm_nonneg x)),
      abs_of_nonneg (le_sup_of_le_left hx)]
    exact sup_le
      ((le_abs_self x).trans ((abs_le_norm_smul_one x).trans
        (smul_le_smul_of_nonneg_right (le_max_left _ _) one_nonneg)))
      ((le_abs_self y).trans ((abs_le_norm_smul_one y).trans
        (smul_le_smul_of_nonneg_right (le_max_right _ _) one_nonneg)))

instance instIsAMAlgebraWithUnitReal : IsAMAlgebraWithUnit ℝ where
  exists_abs_le_smul_one x := ⟨|x|, abs_nonneg x, by simp⟩
  norm_eq_sInf x := by
    rw [Real.norm_eq_abs]
    refine le_antisymm
      (le_csInf ⟨|x| + 1, by positivity, by simp⟩ fun r hr ↦ by simpa using hr.2) ?_
    exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
      ⟨by positivity, by simp [le_of_lt hε]⟩

namespace Instances
/-- Solid norm on `C(K, E)` for compact `K` (scoped in `BanachLatticeAlgebra.Instances`). -/
scoped instance instHasSolidNormContinuousMap {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [Lattice E] [TopologicalLattice E] [HasSolidNorm E] :
    HasSolidNorm C(K, E) where
  solid _ g hfg := (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun t ↦
    (HasSolidNorm.solid (hfg t)).trans (ContinuousMap.norm_coe_le_norm g t)
end Instances

/-- `C(K, ℝ)` on any nonempty compact topological space `K` is an `AM`-algebra with unit `1`. -/
instance instIsAMAlgebraWithUnitContinuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] : IsAMAlgebraWithUnit C(K, ℝ) where
  exists_abs_le_smul_one f := ⟨‖f‖, norm_nonneg f, fun t ↦ by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t⟩
  norm_eq_sInf f := by
    let S : Set ℝ := {r : ℝ | 0 < r ∧ |f| ≤ r • (1 : C(K, ℝ))}
    have hne : S.Nonempty := ⟨‖f‖ + 1, by positivity, fun t ↦ by
      change |f t| ≤ (‖f‖ + 1) * 1
      linarith [Real.norm_eq_abs (f t) ▸ ContinuousMap.norm_coe_le_norm f t]⟩
    refine le_antisymm (le_csInf hne fun r hr ↦
      (ContinuousMap.norm_le f hr.1.le).mpr fun t ↦ by simpa [Real.norm_eq_abs] using hr.2 t) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by positivity, ?_⟩
    intro t; change |f t| ≤ (‖f‖ + ε) * 1
    linarith [Real.norm_eq_abs (f t) ▸ ContinuousMap.norm_coe_le_norm f t]

/-! ### Section 2: Principal Order-Unit Ideals and Kakutani's AM-Space Representation -/

section OrderUnitSubmodule
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

/-- The principal order-unit submodule `{x : X | ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • u}` generated by `u`. -/
def orderUnitSubmodule (u : X) : Submodule ℝ X where
  carrier := {x : X | ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • u}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨r₁, hr₁, hx⟩ ⟨r₂, hr₂, hy⟩
    exact ⟨r₁ + r₂, add_nonneg hr₁ hr₂,
      (abs_add_le x y).trans ((add_le_add hx hy).trans_eq (add_smul r₁ r₂ u).symm)⟩
  smul_mem' := by
    rintro c x ⟨r, hr, hx⟩
    exact ⟨|c| * r, _root_.mul_nonneg (abs_nonneg c) hr,
      VectorLattice.abs_smul c x ▸ mul_smul |c| r u ▸ smul_le_smul_of_nonneg_left hx (abs_nonneg c)⟩

lemma orderUnitSubmodule_def (u : X) :
    (orderUnitSubmodule u : Set X) = {x : X | ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • u} := rfl

@[simp, grind =] theorem mem_orderUnitSubmodule_iff {u x : X} :
    x ∈ orderUnitSubmodule u ↔ ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • u := Iff.rfl

theorem isOrderIdeal_orderUnitSubmodule (u : X) :
    VectorLattice.IsOrderIdeal (orderUnitSubmodule u) := by
  rintro x y hxy ⟨r, hr, hy⟩; exact ⟨r, hr, hxy.trans hy⟩

theorem mem_orderUnitSubmodule_self {u : X} (hu : 0 ≤ u) : u ∈ orderUnitSubmodule u :=
  ⟨1, zero_le_one, by rw [one_smul, abs_of_nonneg hu]⟩
end OrderUnitSubmodule

/-- The principal order-unit ideal generated by `u : X`, packaged as a dedicated type so that its
order-unit gauge norm does not conflict with the ambient norm on `X`. -/
@[ext]
structure OrderUnitIdeal {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] (u : X) where
  /-- Underlying vector in the ambient space `X`. -/
  val : X
  /-- Certificate that `|val| ≤ r • u` for some `r ≥ 0`. -/
  exists_abs_le' : ∃ r : ℝ, 0 ≤ r ∧ |val| ≤ r • u

namespace OrderUnitIdeal

theorem val_injective {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] {u : X} :
    Function.Injective (val (u := u)) := fun _ _ ↦ OrderUnitIdeal.ext

section AlgebraicAndOrder
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] {u : X}

/-- Canonical equivalence between `OrderUnitIdeal u` and `orderUnitSubmodule u`. -/
def equivSubmodule : OrderUnitIdeal u ≃ orderUnitSubmodule u where
  toFun x := ⟨x.val, x.exists_abs_le'⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (OrderUnitIdeal u) := equivSubmodule.addCommGroup

/-- Canonical additive equivalence between `OrderUnitIdeal u` and `orderUnitSubmodule u`. -/
def addEquivSubmodule : OrderUnitIdeal u ≃+ orderUnitSubmodule u where
  __ := equivSubmodule; map_add' _ _ := rfl

instance instModule : Module ℝ (OrderUnitIdeal u) := addEquivSubmodule.module ℝ

@[simp, grind =] theorem val_zero : (0 : OrderUnitIdeal u).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : OrderUnitIdeal u) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : OrderUnitIdeal u) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : OrderUnitIdeal u) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_nsmul (n : ℕ) (x : OrderUnitIdeal u) : (n • x).val = n • x.val := rfl

@[simp, grind =] theorem val_zsmul (z : ℤ) (x : OrderUnitIdeal u) : (z • x).val = z • x.val := rfl

@[simp, grind =] theorem val_smul (c : ℝ) (x : OrderUnitIdeal u) : (c • x).val = c • x.val := rfl

instance instLattice : Lattice (OrderUnitIdeal u) :=
  let _ : AddSubgroup.IsConvexLatticeSubgroup X (orderUnitSubmodule u).toAddSubgroup :=
    AddSubgroup.isConvexLatticeSubgroup_iff_abs_le.mpr
      (fun _ _ hab hb ↦ isOrderIdeal_orderUnitSubmodule u hab hb)
  { le := fun x y ↦ x.val ≤ y.val, lt := fun x y ↦ x.val < y.val
    le_refl := fun x ↦ le_refl x.val, le_trans := fun _ _ _ ↦ le_trans
    lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
    le_antisymm := fun _ _ h1 h2 ↦ OrderUnitIdeal.ext (le_antisymm h1 h2)
    sup := fun x y ↦ ⟨x.val ⊔ y.val,
      (AddSubgroup.isConvexLatticeSubgroup_iff_abs_le.mpr
        (fun _ _ hab hb ↦ isOrderIdeal_orderUnitSubmodule u hab hb)).sup_mem
        (show x.val ∈ (orderUnitSubmodule u).toAddSubgroup from x.2)
        (show y.val ∈ (orderUnitSubmodule u).toAddSubgroup from y.2)⟩
    inf := fun x y ↦ ⟨x.val ⊓ y.val,
      (AddSubgroup.isConvexLatticeSubgroup_iff_abs_le.mpr
        (fun _ _ hab hb ↦ isOrderIdeal_orderUnitSubmodule u hab hb)).inf_mem
        (show x.val ∈ (orderUnitSubmodule u).toAddSubgroup from x.2)
        (show y.val ∈ (orderUnitSubmodule u).toAddSubgroup from y.2)⟩
    le_sup_left := fun _ _ ↦ le_sup_left, le_sup_right := fun _ _ ↦ le_sup_right
    sup_le := fun _ _ _ ↦ sup_le, inf_le_left := fun _ _ ↦ inf_le_left
    inf_le_right := fun _ _ ↦ inf_le_right, le_inf := fun _ _ _ ↦ le_inf }

@[simp, grind =] theorem le_iff {x y : OrderUnitIdeal u} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =] theorem val_sup (x y : OrderUnitIdeal u) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =] theorem val_inf (x y : OrderUnitIdeal u) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp, grind =] theorem val_abs (x : OrderUnitIdeal u) : |x|.val = |x.val| := rfl

@[simp, grind =] theorem val_posPart (x : OrderUnitIdeal u) : x⁺.val = x.val⁺ := rfl

@[simp, grind =] theorem val_negPart (x : OrderUnitIdeal u) : x⁻.val = x.val⁻ := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderUnitIdeal u) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ ↦ rfl) .rfl

instance instPosSMulMono : PosSMulMono ℝ (OrderUnitIdeal u) :=
  PosSMulMono.lift val .rfl (fun _ _ ↦ rfl)

/-- The canonical order unit `u` inside `OrderUnitIdeal u` when `0 ≤ u`. -/
def unit (u : X) [hu : IsNonnegElem u] : OrderUnitIdeal u :=
  ⟨u, mem_orderUnitSubmodule_self hu.nonneg⟩

lemma unit_def (u : X) [hu : IsNonnegElem u] :
    unit u = ⟨u, mem_orderUnitSubmodule_self hu.nonneg⟩ := rfl

@[simp, grind =] theorem val_unit (u : X) [IsNonnegElem u] : (unit u).val = u := rfl

theorem unit_nonneg (u : X) [hu : IsNonnegElem u] : 0 ≤ unit u := le_iff.mpr hu.nonneg
end AlgebraicAndOrder

section GaugeNormDef
variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] {u : X}

/-- Order-unit gauge norm `‖x‖ = sInf {r : ℝ | 0 < r ∧ |x.val| ≤ r • u}` on `OrderUnitIdeal u`. -/
noncomputable instance instNorm : Norm (OrderUnitIdeal u) where
  norm x := sInf {r : ℝ | 0 < r ∧ |x.val| ≤ r • u}

theorem norm_def (x : OrderUnitIdeal u) :
    ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x.val| ≤ r • u} := rfl
end GaugeNormDef

section GaugeNorm
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] {u : X} [hu : IsNonnegElem u]

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma gaugeSet_nonempty_aux (x : OrderUnitIdeal u) :
    {r : ℝ | 0 < r ∧ |x.val| ≤ r • u}.Nonempty := by
  obtain ⟨r, _, hrx⟩ := x.exists_abs_le'
  exact ⟨r + 1, by linarith,
    hrx.trans (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right hu.nonneg)⟩

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma norm_nonneg_aux (x : OrderUnitIdeal u) : 0 ≤ ‖x‖ :=
  le_csInf (gaugeSet_nonempty_aux x) fun _ hr ↦ hr.1.le

/-- Every element `x : OrderUnitIdeal u` satisfies `|x.val| ≤ ‖x‖ • u`. -/
theorem abs_val_le_norm_smul (x : OrderUnitIdeal u) : |x.val| ≤ ‖x‖ • u := by
  let _ : IsArchimedeanLatticeGroup X := isArchimedeanLatticeGroup_of_hasSolidNorm
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hu.nonneg fun ε hε ↦ ?_
  obtain ⟨r, ⟨_, hrx⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt (gaugeSet_nonempty_aux x) (lt_add_of_pos_right ‖x‖ hε)
  exact hrx.trans ((smul_le_smul_of_nonneg_right hr_lt.le hu.nonneg).trans_eq (add_smul ‖x‖ ε u))

/-- Order-unit norm characterization: for `0 ≤ r`, `|x.val| ≤ r • u ↔ ‖x‖ ≤ r`. -/
theorem abs_val_le_smul_iff {x : OrderUnitIdeal u} {r : ℝ} (hr : 0 ≤ r) :
    |x.val| ≤ r • u ↔ ‖x‖ ≤ r :=
  ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ hr' ↦ hr'.1.le⟩
    ⟨by positivity,
      h.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hε.le) hu.nonneg)⟩,
    fun h ↦ (abs_val_le_norm_smul x).trans (smul_le_smul_of_nonneg_right h hu.nonneg)⟩

/-- Ambient norm comparison: `‖x.val‖ ≤ ‖x‖ * ‖u‖` for every `x : OrderUnitIdeal u`. -/
theorem norm_val_le (x : OrderUnitIdeal u) : ‖x.val‖ ≤ ‖x‖ * ‖u‖ := by
  have h1 := norm_le_norm_of_nonneg_of_le (abs_nonneg x.val) (abs_val_le_norm_smul x)
  rwa [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg_aux x)] at h1

private lemma norm_zero_aux : ‖(0 : OrderUnitIdeal u)‖ = 0 :=
  le_antisymm ((abs_val_le_smul_iff le_rfl).mp (by simp)) (norm_nonneg_aux 0)

private lemma norm_add_le_aux (x y : OrderUnitIdeal u) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  rw [← abs_val_le_smul_iff (add_nonneg (norm_nonneg_aux x) (norm_nonneg_aux y)), val_add, add_smul]
  exact (abs_add_le x.val y.val).trans
    (add_le_add (abs_val_le_norm_smul x) (abs_val_le_norm_smul y))

private lemma norm_smul_aux (c : ℝ) (x : OrderUnitIdeal u) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  have hle : ∀ (a : ℝ) (v : OrderUnitIdeal u), ‖a • v‖ ≤ |a| * ‖v‖ := fun a v ↦ by
    rw [← abs_val_le_smul_iff (_root_.mul_nonneg (abs_nonneg a) (norm_nonneg_aux v)), val_smul,
      VectorLattice.abs_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left (abs_val_le_norm_smul v) (abs_nonneg a)
  rw [Real.norm_eq_abs]; refine le_antisymm (hle c x) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_zero_aux]
  · have hinv := hle c⁻¹ (c • x); rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

lemma normedSpaceCore : NormedSpace.Core ℝ (OrderUnitIdeal u) where
  norm_nonneg := norm_nonneg_aux
  norm_eq_zero_iff x :=
    ⟨fun h ↦ OrderUnitIdeal.ext <| norm_eq_zero.mp <|
      le_antisymm ((norm_val_le x).trans (by rw [h, zero_mul])) (norm_nonneg x.val),
     fun h ↦ h ▸ norm_zero_aux⟩
  norm_smul := norm_smul_aux
  norm_triangle := norm_add_le_aux

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OrderUnitIdeal u) :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpace : NormedSpace ℝ (OrderUnitIdeal u) :=
  NormedSpace.ofCore normedSpaceCore

instance instHasSolidNorm : HasSolidNorm (OrderUnitIdeal u) where
  solid x y hxy := (abs_val_le_smul_iff (norm_nonneg y)).mp <| by
    have hxy' : |x.val| ≤ |y.val| := by simpa only [val_abs] using le_iff.mp hxy
    exact hxy'.trans (abs_val_le_norm_smul y)

instance instHasAMNorm : HasAMNorm (OrderUnitIdeal u) where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    rw [← abs_val_le_smul_iff (le_max_of_le_left (norm_nonneg x)), val_sup,
      abs_of_nonneg (le_sup_of_le_left (le_iff.mp hx))]
    exact sup_le
      ((le_abs_self x.val).trans ((abs_val_le_norm_smul x).trans
        (smul_le_smul_of_nonneg_right (le_max_left _ _) hu.nonneg)))
      ((le_abs_self y.val).trans ((abs_val_le_norm_smul y).trans
        (smul_le_smul_of_nonneg_right (le_max_right _ _) hu.nonneg)))

/-- When `u ≠ 0`, the canonical order unit `OrderUnitIdeal.unit u` has gauge norm `1`. -/
theorem norm_unit (hne : u ≠ 0) : ‖unit u‖ = 1 := by
  refine le_antisymm
    ((abs_val_le_smul_iff zero_le_one).mp (by rw [val_unit, one_smul, abs_of_nonneg hu.nonneg])) ?_
  by_contra! hlt
  have hle : u ≤ ‖unit u‖ • u := by
    simpa [val_unit, abs_of_nonneg hu.nonneg] using abs_val_le_norm_smul (unit u)
  have h0 : (1 - ‖unit u‖) • u = 0 :=
    le_antisymm (by rw [sub_smul, one_smul, sub_nonpos]; exact hle)
      (smul_nonneg (sub_pos.mpr hlt).le hu.nonneg)
  exact hne ((smul_eq_zero.mp h0).resolve_left (sub_pos.mpr hlt).ne')

/-- `(OrderUnitIdeal u, ‖·‖)` is a complete Banach lattice whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (OrderUnitIdeal u) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf_val : CauchySeq (fun n ↦ (f n).val) := by
    rw [Metric.cauchySeq_iff] at hf ⊢; intro ε hε
    rcases eq_or_ne ‖u‖ 0 with hu0 | hu_ne
    · refine ⟨0, fun m _ n _ ↦ ?_⟩; rw [dist_eq_norm, ← val_sub]
      exact ((norm_val_le (f m - f n)).trans (by rw [hu0, mul_zero])).trans_lt hε
    · have hu_pos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu_ne
      obtain ⟨N, hN⟩ := hf (ε / ‖u‖) (div_pos hε hu_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← val_sub]
      have hmn : ‖f m - f n‖ < ε / ‖u‖ := dist_eq_norm (f m) (f n) ▸ hN m hm n hn
      exact (norm_val_le (f m - f n)).trans_lt
        ((mul_lt_mul_of_pos_right hmn hu_pos).trans_eq (div_mul_cancel₀ ε hu_ne))
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hf_val
  have habs_cont : Continuous (fun z : X ↦ |z|) := continuous_id.sup continuous_neg
  have hlim_bound : ∀ {n : ℕ} {c : ℝ}, 0 ≤ c →
      (∀ m ≥ n, ‖f m - f n‖ ≤ c) → |x₀ - (f n).val| ≤ c • u := fun {n c} hc hbd ↦ by
    have htend : Tendsto (fun m ↦ |(f m).val - (f n).val|) atTop (𝓝 |x₀ - (f n).val|) :=
      (habs_cont.tendsto _).comp (hx₀.sub tendsto_const_nhds)
    refine (isClosed_le continuous_id continuous_const).mem_of_tendsto htend
      (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    change |(f m - f n).val| ≤ c • u; exact (abs_val_le_smul_iff hc).mpr (hbd m hm)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  have hx₀_mem : ∃ r : ℝ, 0 ≤ r ∧ |x₀| ≤ r • u := by
    have h1 : |x₀ - (f N₀).val| ≤ (1 : ℝ) • u := hlim_bound zero_le_one fun m hm ↦ by
      rw [← dist_eq_norm]; exact (hN₀ m hm N₀ le_rfl).le
    refine ⟨1 + ‖f N₀‖, add_nonneg zero_le_one (norm_nonneg (f N₀)), ?_⟩
    calc |x₀| = |(x₀ - (f N₀).val) + (f N₀).val| := by abel_nf
      _ ≤ |x₀ - (f N₀).val| + |(f N₀).val| := abs_add_le _ _
      _ ≤ (1 : ℝ) • u + ‖f N₀‖ • u := add_le_add h1 (abs_val_le_norm_smul (f N₀))
      _ = (1 + ‖f N₀‖) • u := (add_smul 1 ‖f N₀‖ u).symm
  let L : OrderUnitIdeal u := ⟨x₀, hx₀_mem⟩
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖L - f n‖ ≤ ε / 2 := (abs_val_le_smul_iff (half_pos hε).le).mp <|
    hlim_bound (half_pos hε).le fun m hm ↦ by
      rw [← dist_eq_norm]; exact (hN m (hn.trans hm) n hn).le
  linarith

end GaugeNorm

end OrderUnitIdeal

/-! #### Kakutani AM-Space Riesz Character & Representation Engine -/

section AMRepresentationEngine

private def latticeAddMonoidHomToLinearMap {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    (f : LatticeAddMonoidHom E ℝ) : E →ₗ[ℝ] ℝ where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by
    have hrat : ∀ (q : ℚ) (y : E), f ((q : ℝ) • y) = (q : ℝ) * f y := fun q y ↦ by
      have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hmul : q.den • ((q : ℝ) • y) = q.num • y := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
          q.cast_def, mul_div_cancel₀ _ hden]
      have hf := congrArg f hmul
      rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hf
      rw [q.cast_def, div_mul_eq_mul_div, eq_div_iff hden, mul_comm, ← q.cast_def]; exact hf
    have hnonneg : ∀ {y : E}, 0 ≤ y → f (r • y) = r * f y := fun {y} hy ↦ by
      have hfy : 0 ≤ f y := by simpa only [map_zero] using OrderHomClass.mono f hy
      rcases hfy.eq_or_lt with hfy0 | hfy_pos
      · obtain ⟨n, hn⟩ := exists_nat_ge |r|
        have hf1 := OrderHomClass.mono f
          (smul_le_smul_of_nonneg_right (neg_le.mp ((neg_le_abs r).trans (by exact_mod_cast hn)) :
            -((n : ℚ) : ℝ) ≤ r) hy)
        have hf2 := OrderHomClass.mono f
          (smul_le_smul_of_nonneg_right ((le_abs_self r).trans (by exact_mod_cast hn) :
            r ≤ ((n : ℚ) : ℝ)) hy)
        rw [neg_smul, map_neg, hrat, ← hfy0, mul_zero, neg_zero] at hf1
        rw [hrat, ← hfy0, mul_zero] at hf2
        rw [← hfy0, mul_zero]; exact le_antisymm hf2 hf1
      · refine le_antisymm ?_ ?_
        · by_contra! hgt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((lt_div_iff₀ hfy_pos).mpr hgt)
          have hle := OrderHomClass.mono f (smul_le_smul_of_nonneg_right hq1.le hy)
          rw [hrat] at hle; linarith [(lt_div_iff₀ hfy_pos).mp hq2]
        · by_contra! hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_iff₀ hfy_pos).mpr hlt)
          have hle := OrderHomClass.mono f (smul_le_smul_of_nonneg_right hq2.le hy)
          rw [hrat] at hle; linarith [(div_lt_iff₀ hfy_pos).mp hq1]
    simp only [RingHom.id_apply, smul_eq_mul]
    conv_lhs => rw [← posPart_sub_negPart x, smul_sub, map_sub]
    rw [hnonneg (posPart_nonneg x), hnonneg (negPart_nonneg x), ← mul_sub, ← map_sub,
      posPart_sub_negPart]

private theorem exists_unital_rieszHom_ge {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {e : E}
    (he0 : 0 ≤ e) (hunit : ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • e)
    {x : E} {c : ℝ} (hnot : ¬ |x| ≤ c • e) :
    ∃ φ : E →ₗ[ℝ] ℝ, (∀ a b : E, φ (a ⊔ b) = max (φ a) (φ b)) ∧ φ e = 1 ∧ c ≤ |φ x| := by
  have hstrong : Order.IsStrongOrderUnit e := ⟨he0, fun g ↦ by
    obtain ⟨r, _, hrg⟩ := hunit g; obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, hrg.trans (Nat.cast_smul_eq_nsmul ℝ n e ▸ smul_le_smul_of_nonneg_right hn he0)⟩⟩
  set u' : E := (|x| - c • e)⁺; set v' : E := (|x| - c • e)⁻
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hnot (sub_nonpos.mp (posPart_eq_zero.mp h0))
  have he_notMem : e ∉ AddSubgroup.principalLatticeIdeal v' := by
    rintro ⟨n, hn⟩
    rw [abs_of_nonneg he0, abs_of_nonneg (negPart_nonneg _)] at hn
    obtain ⟨m, hm⟩ := hstrong.2 u'; rw [abs_of_nonneg (posPart_nonneg _)] at hm
    have hle : u' ≤ (m * n) • v' :=
      hm.trans ((nsmul_le_nsmul_right hn m).trans_eq (mul_nsmul' v' m n).symm)
    have horth : u' ⊓ ((m * n) • v') = 0 := by
      simpa using nsmul_inf_nsmul_eq_zero (posPart_inf_negPart_eq_zero (|x| - c • e)) 1 (m * n)
    exact hu'_ne ((inf_eq_left.mpr hle).symm.trans horth)
  obtain ⟨M, hM, hv'M, _⟩ :=
    AddSubgroup.exists_isMaximalLatticeIdeal_notMem_of_isStrongOrderUnit hstrong he_notMem
  let _ : AddSubgroup.IsMaximalLatticeIdeal E M := hM
  obtain ⟨f, ⟨hf_ker, hfe⟩, _⟩ :=
    AddSubgroup.IsMaximalLatticeIdeal.existsUnique_latticeAddMonoidHom_real_of_isStrongOrderUnit
      hstrong M
  let φ : E →ₗ[ℝ] ℝ := latticeAddMonoidHomToLinearMap f
  have hfv' : φ v' = 0 := show v' ∈ (f : E →+ ℝ).ker from
    hf_ker.symm ▸ hv'M (AddSubgroup.mem_principalLatticeIdeal_self v')
  have hfu' : 0 ≤ φ u' := by
    change 0 ≤ f u'
    simpa only [map_zero] using OrderHomClass.mono f (posPart_nonneg (|x| - c • e))
  have hsub : φ (|x| - c • e) = φ u' - φ v' := by rw [← map_sub, posPart_sub_negPart]
  have hφ_abs : φ |x| = |φ x| := LatticeHomClass.map_abs f x
  rw [map_sub, map_smul, show φ e = 1 from hfe, smul_eq_mul, mul_one, hφ_abs, hfv',
    sub_zero] at hsub
  exact ⟨φ, fun a b ↦ map_sup f a b, hfe, by linarith⟩

private def rieszUnitSpectrum (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] (e : E) :
    Set (E → ℝ) :=
  {φ | φ e = 1} ∩ ({φ | ∀ x y : E, φ (x + y) = φ x + φ y} ∩
    ({φ | ∀ (c : ℝ) (x : E), φ (c • x) = c * φ x} ∩
      {φ | ∀ x y : E, φ (x ⊔ y) = max (φ x) (φ y)}))

lemma exists_amSpace_continuousMap_equiv {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {e : E} (he0 : 0 ≤ e) (he_ne : e ≠ 0)
    (hunit : ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • e)
    (hnorm : ∀ x : E, ‖x‖ = sInf {r : ℝ | 0 < r ∧ |x| ≤ r • e}) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Φ : E ≃ₗᵢ[ℝ] C(K, ℝ)),
      Φ e = 1 ∧ (∀ x y : E, Φ (x ⊔ y) = Φ x ⊔ Φ y) ∧ (∀ x y : E, Φ (x ⊓ y) = Φ x ⊓ Φ y) := by
  let _ : HasSolidNorm E := ⟨fun x y hxy ↦ by
    rw [hnorm x, hnorm y]; obtain ⟨r₀, hr₀, hry₀⟩ := hunit y
    refine le_csInf ⟨r₀ + 1, by linarith, hry₀.trans
      (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right he0)⟩ fun r ⟨hr, hry⟩ ↦ ?_
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hxy.trans hry⟩⟩
  let _ : IsArchimedeanLatticeGroup E := isArchimedeanLatticeGroup_of_hasSolidNorm
  have habs_le_norm : ∀ x : E, |x| ≤ ‖x‖ • e := fun x ↦ by
    refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul he0 fun ε hε ↦ ?_
    obtain ⟨r₀, _, hrx₀⟩ := hunit x
    have hne : {r : ℝ | 0 < r ∧ |x| ≤ r • e}.Nonempty :=
      ⟨r₀ + 1, by linarith,
        hrx₀.trans (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right he0)⟩
    have hlt : sInf {r : ℝ | 0 < r ∧ |x| ≤ r • e} < ‖x‖ + ε :=
      hnorm x ▸ lt_add_of_pos_right ‖x‖ hε
    obtain ⟨r, ⟨_, hrx⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact hrx.trans ((smul_le_smul_of_nonneg_right hr_lt.le he0).trans_eq (add_smul ‖x‖ ε e))
  let S : Set (E → ℝ) := rieszUnitSpectrum E e
  have hS_closed : IsClosed S := by
    refine (isClosed_eq (continuous_apply e) continuous_const).inter
      ((?_ : IsClosed _).inter ((?_ : IsClosed _).inter ?_))
    · simp_rw [Set.ofPred_forall]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · simp_rw [Set.ofPred_forall]; exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
    · simp_rw [Set.ofPred_forall]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x ⊔ y)) ((continuous_apply x).max (continuous_apply y))
  have hS_bound : ∀ φ ∈ S, ∀ x : E, |φ x| ≤ ‖x‖ := fun φ ⟨hφe, _, hφsmul, hφsup⟩ x ↦ by
    have hφneg : ∀ z : E, φ (-z) = -φ z := fun z ↦ by simpa using hφsmul (-1) z
    have hφmono : ∀ {a b : E}, a ≤ b → φ a ≤ φ b := fun {a b} hab ↦
      le_of_max_le_left ((sup_eq_right.mpr hab ▸ hφsup a b).symm.le)
    have hφabs : φ |x| = |φ x| := by
      change φ (x ⊔ -x) = |φ x|; rw [hφsup, hφneg, ← abs_eq_max_neg]
    exact hφabs ▸ (hφmono (habs_le_norm x)).trans_eq (by rw [hφsmul, hφe, mul_one])
  have hS_compact : IsCompact S := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun x : E ↦ isCompact_Icc (a := -‖x‖) (b := ‖x‖))
    hS_closed fun φ hφ x _ ↦ abs_le.mp (hS_bound φ hφ x)
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS_compact
  have hS_nonempty : Nonempty ↥S := by
    have hnot0 : ¬ |e| ≤ (0 : ℝ) • e := by
      rw [zero_smul, abs_of_nonneg he0]; exact fun h ↦ he_ne (le_antisymm h he0)
    obtain ⟨φ, hφsup, hφe, _⟩ := exists_unital_rieszHom_ge he0 hunit hnot0
    exact ⟨⟨φ, hφe, φ.map_add, fun c x ↦ φ.map_smul c x, hφsup⟩⟩
  let evalLinear : E →ₗ[ℝ] C(↥S, ℝ) :=
    { toFun := fun x ↦ ⟨fun φ ↦ φ.1 x, (continuous_apply x).comp continuous_subtype_val⟩
      map_add' := fun x y ↦ by ext φ; exact φ.2.2.1 x y
      map_smul' := fun c x ↦ by ext φ; exact φ.2.2.2.1 c x }
  have heval_sup : ∀ x y : E, evalLinear (x ⊔ y) = evalLinear x ⊔ evalLinear y :=
    fun x y ↦ by ext φ; exact φ.2.2.2.2 x y
  have heval_inf : ∀ x y : E, evalLinear (x ⊓ y) = evalLinear x ⊓ evalLinear y := fun x y ↦ by
    ext φ; change (evalLinear (x ⊓ y)) φ = min ((evalLinear x) φ) ((evalLinear y) φ)
    have hid_E : x ⊓ y = -((-x) ⊔ (-y)) := by rw [← neg_inf, neg_neg]
    have hsup_pt : ∀ a b : E, (evalLinear (a ⊔ b)) φ = max ((evalLinear a) φ) ((evalLinear b) φ) :=
      fun a b ↦ φ.2.2.2.2 a b
    rw [hid_E, map_neg, ContinuousMap.neg_apply, hsup_pt, map_neg, map_neg,
      ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sup, neg_neg, neg_neg]
  have heval_one : evalLinear e = 1 := by ext φ; exact φ.2.1
  have heval_norm : ∀ x : E, ‖evalLinear x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun φ ↦ ?_) ?_
    · change |φ.1 x| ≤ ‖x‖; exact hS_bound φ.1 φ.2 x
    · by_contra! hlt
      have hc_pos : 0 ≤ ‖evalLinear x‖ := norm_nonneg _
      let c : ℝ := (‖evalLinear x‖ + ‖x‖) / 2
      have hc_def : c = (‖evalLinear x‖ + ‖x‖) / 2 := rfl
      have hnot : ¬ |x| ≤ c • e := fun hle ↦ by
        have hle_sInf : ‖x‖ ≤ c := by
          rw [hnorm x]; exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩
            ⟨by linarith [hc_def],
              hle.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hε.le) he0)⟩
        linarith [hc_def]
      obtain ⟨φ, hφsup, hφe, hφc⟩ := exists_unital_rieszHom_ge he0 hunit hnot
      let pt : ↥S := ⟨φ, hφe, φ.map_add, fun r y ↦ φ.map_smul r y, hφsup⟩
      have hpt_le : |φ x| ≤ ‖evalLinear x‖ := by
        simpa [evalLinear, pt, Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm (evalLinear x) pt
      linarith [hc_def]
  let evalLI : E →ₗᵢ[ℝ] C(↥S, ℝ) := ⟨evalLinear, heval_norm⟩
  have hsurj : Function.Surjective evalLI := by
    let L : Set C(↥S, ℝ) := Set.range evalLI
    have hL_closed : IsClosed L := evalLI.isometry.isUniformInducing.isComplete_range.isClosed
    have hL_sep : L.SeparatesPointsStrongly := fun f φ₁ φ₂ ↦ by
      by_cases hEq : φ₁ = φ₂
      · subst hEq
        exact ⟨evalLI ((f φ₁) • e), ⟨(f φ₁) • e, rfl⟩,
          by simp [evalLI, map_smul, heval_one], by simp [evalLI, map_smul, heval_one]⟩
      · have hex : ∃ x : E, φ₁.1 x ≠ φ₂.1 x := by
          by_contra! hall; exact hEq (Subtype.ext (funext hall))
        obtain ⟨x, hx⟩ := hex; have hd : φ₁.1 x - φ₂.1 x ≠ 0 := sub_ne_zero.mpr hx
        let y : E := (f φ₂) • e + ((f φ₁ - f φ₂) / (φ₁.1 x - φ₂.1 x)) • (x - (φ₂.1 x) • e)
        refine ⟨evalLI y, ⟨y, rfl⟩, ?_, ?_⟩
        · change (evalLinear y) φ₁ = f φ₁
          simp only [y, map_add, map_smul, map_sub, heval_one, ContinuousMap.add_apply,
            ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
            smul_eq_mul, mul_one]
          change f φ₂ + (f φ₁ - f φ₂) / (φ₁.1 x - φ₂.1 x) * (φ₁.1 x - φ₂.1 x) = f φ₁
          rw [div_mul_cancel₀ _ hd, add_sub_cancel]
        · change (evalLinear y) φ₂ = f φ₂
          simp only [y, map_add, map_smul, map_sub, heval_one, ContinuousMap.add_apply,
            ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
            smul_eq_mul, mul_one]
          change f φ₂ + (f φ₁ - f φ₂) / (φ₁.1 x - φ₂.1 x) * (φ₂.1 x - φ₂.1 x) = f φ₂; simp
    have hclosure : closure L = (⊤ : Set C(↥S, ℝ)) :=
      ContinuousMap.sublattice_closure_eq_top L ⟨evalLI 0, 0, rfl⟩
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, heval_inf a b⟩)
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊔ b, heval_sup a b⟩) hL_sep
    rw [hL_closed.closure_eq] at hclosure
    intro f; have hf_mem : f ∈ (⊤ : Set C(↥S, ℝ)) := trivial; rwa [← hclosure] at hf_mem
  exact ⟨↥S, inferInstance, inferInstance, inferInstance, hS_nonempty,
    LinearIsometryEquiv.ofSurjective evalLI hsurj, heval_one, heval_sup, heval_inf⟩

end AMRepresentationEngine

namespace OrderUnitIdeal

section KakutaniAndSeparation

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] {u : X} [hu : IsNonnegElem u]

/-- **Riesz-Homomorphism Separation on `OrderUnitIdeal u`**: `x ≤ y` holds iff `φ x ≤ φ y` for
every unital real Riesz homomorphism `φ : OrderUnitIdeal u →ₗ[ℝ] ℝ` with `φ (unit u) = 1`. -/
theorem le_iff_forall_rieszHom {x y : OrderUnitIdeal u} :
    x ≤ y ↔ ∀ φ : OrderUnitIdeal u →ₗ[ℝ] ℝ,
      (∀ a b : OrderUnitIdeal u, φ (a ⊔ b) = max (φ a) (φ b)) →
      φ (unit u) = 1 → φ x ≤ φ y := by
  refine ⟨fun hxy φ hsup _ ↦ le_of_max_le_left ((sup_eq_right.mpr hxy ▸ hsup x y).symm.le),
    fun hall ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | _
  · have hzero : ∀ z : OrderUnitIdeal (0 : X), z = 0 := fun z ↦ by
      obtain ⟨r, _, hrz⟩ := z.exists_abs_le'; rw [smul_zero] at hrz
      exact OrderUnitIdeal.ext <| le_antisymm ((le_abs_self z.val).trans hrz)
        (neg_nonpos.mp ((neg_le_abs z.val).trans hrz))
    rw [hzero x, hzero y]
  · by_contra hnot_le
    set w : OrderUnitIdeal u := (x - y)⁺
    have hw_pos : 0 < ‖w‖ :=
      norm_pos_iff.mpr fun h0 ↦ hnot_le (sub_nonpos.mp (posPart_eq_zero.mp h0))
    have hnot_bd : ¬ |w| ≤ (‖w‖ / 2) • unit u := fun hbd ↦
      not_le_of_gt (half_lt_self hw_pos)
        ((abs_val_le_smul_iff (half_pos hw_pos).le).mp (val_abs w ▸ le_iff.mp hbd))
    obtain ⟨φ, hφsup, hφu, hφw⟩ := exists_unital_rieszHom_ge (unit_nonneg u)
      (fun z ↦ ⟨‖z‖, norm_nonneg z, le_iff.mpr (val_abs z ▸ abs_val_le_norm_smul z)⟩) hnot_bd
    have hφw_eq : φ w = 0 := by
      change φ ((x - y) ⊔ 0) = 0; rw [hφsup, map_sub, map_zero]
      exact max_eq_right (sub_nonpos.mpr (hall φ hφsup hφu))
    rw [hφw_eq, abs_zero] at hφw; linarith

/-- **Kakutani's Representation Theorem for `OrderUnitIdeal u`**: when `X` is a real Banach lattice
and `u ≥ 0` is nonzero, `(OrderUnitIdeal u, ‖·‖)` is linearly, lattice-wise, and isometrically
isomorphic to `C(K, ℝ)` for a nonempty compact Hausdorff space `K`, sending `unit u ↦ 1`. -/
theorem exists_linearIsometryEquiv_continuousMap [CompleteSpace X] (hne : u ≠ 0) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Φ : OrderUnitIdeal u ≃ₗᵢ[ℝ] C(K, ℝ)),
      Φ (unit u) = 1 ∧
      (∀ x y : OrderUnitIdeal u, Φ (x ⊔ y) = Φ x ⊔ Φ y) ∧
      (∀ x y : OrderUnitIdeal u, Φ (x ⊓ y) = Φ x ⊓ Φ y) :=
  exists_amSpace_continuousMap_equiv (unit_nonneg u) (fun h ↦ hne (congrArg val h))
    (fun z ↦ ⟨‖z‖, norm_nonneg z, le_iff.mpr (val_abs z ▸ abs_val_le_norm_smul z)⟩)
    (fun z ↦ by rw [norm_def]; rfl)

end KakutaniAndSeparation

end OrderUnitIdeal

/-! ### Section 3: Lattice-Algebra Ideals, Closures, Maximal Ideals, and Quotients -/

section Ideals

/-- A real linear subspace `I : Submodule ℝ A` of a lattice-ordered algebra `A` is a
*lattice-algebra ideal* if it is both an order ideal and a two-sided algebraic ideal. -/
class IsIdeal {A : Type*} [NonUnitalRing A] [Lattice A] [Module ℝ A]
    (I : Submodule ℝ A) : Prop where
  /-- Order-ideal solidity (`|x| ≤ |y| → y ∈ I → x ∈ I`). -/
  isOrderIdeal : VectorLattice.IsOrderIdeal I
  /-- Left algebraic ideal absorption (`x ∈ I → z * x ∈ I`). -/
  mul_mem_left : ∀ ⦃z x : A⦄, x ∈ I → z * x ∈ I
  /-- Right algebraic ideal absorption (`x ∈ I → x * z ∈ I`). -/
  mul_mem_right : ∀ ⦃z x : A⦄, x ∈ I → x * z ∈ I

@[simp, grind =]
theorem isIdeal_iff {A : Type*} [NonUnitalRing A] [Lattice A] [Module ℝ A]
    {I : Submodule ℝ A} :
    IsIdeal I ↔ VectorLattice.IsOrderIdeal I ∧
      (∀ ⦃z x : A⦄, x ∈ I → z * x ∈ I) ∧ (∀ ⦃z x : A⦄, x ∈ I → x * z ∈ I) :=
  ⟨fun h ↦ ⟨h.isOrderIdeal, h.mul_mem_left, h.mul_mem_right⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A lattice-algebra ideal `M : Submodule ℝ A` is *maximal* if `M ≠ ⊤` and every lattice-algebra
ideal containing `M` equals either `M` or `⊤`. -/
class IsMaximalIdeal {A : Type*} [NonUnitalRing A] [Lattice A] [Module ℝ A]
    (M : Submodule ℝ A) : Prop extends IsIdeal M where
  /-- Properness `M ≠ ⊤`. -/
  ne_top : M ≠ ⊤
  /-- Maximality among proper lattice-algebra ideals. -/
  eq_or_eq_top : ∀ ⦃J : Submodule ℝ A⦄ [IsIdeal J], M ≤ J → J = M ∨ J = ⊤

@[simp, grind =]
theorem isMaximalIdeal_iff {A : Type*} [NonUnitalRing A] [Lattice A] [Module ℝ A]
    {M : Submodule ℝ A} :
    IsMaximalIdeal M ↔
      IsIdeal M ∧ M ≠ ⊤ ∧ ∀ ⦃J : Submodule ℝ A⦄ [IsIdeal J], M ≤ J → J = M ∨ J = ⊤ :=
  ⟨fun h ↦ ⟨h.toIsIdeal, h.ne_top, fun _ _ hMJ ↦ h.eq_or_eq_top hMJ⟩,
   fun ⟨hI, hne, hm⟩ ↦ { toIsIdeal := hI, ne_top := hne, eq_or_eq_top := hm }⟩

instance instIsIdealTop {A : Type*} [NonUnitalRing A] [Lattice A] [Module ℝ A] :
    IsIdeal (⊤ : Submodule ℝ A) where
  isOrderIdeal := VectorLattice.isOrderIdeal_top
  mul_mem_left _ _ _ := trivial
  mul_mem_right _ _ _ := trivial

instance instIsIdealBot {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A]
    [Module ℝ A] : IsIdeal (⊥ : Submodule ℝ A) where
  isOrderIdeal x y hxy hy := by
    rw [Submodule.mem_bot] at hy ⊢; rw [hy, abs_zero] at hxy
    exact le_antisymm ((le_abs_self x).trans hxy) (neg_nonpos.mp ((neg_le_abs x).trans hxy))
  mul_mem_left _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero]
  mul_mem_right _ _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]

section PrincipalIdeal
variable {A : Type*} [NonUnitalRing A] [Lattice A] [IsOrderedAddMonoid A] [IsLatticeOrderedRing A]
  [Module ℝ A] [PosSMulMono ℝ A] [IsScalarTower ℝ A A]

/-- Two-sided lattice-algebra ideal `{x : A | ∃ r r' : A, 0 ≤ r ∧ 0 ≤ r' ∧ |x| ≤ r * |a| * r'}`
generated by `a : A`. -/
def principalIdeal (a : A) : Submodule ℝ A where
  carrier := {x : A | ∃ r r' : A, 0 ≤ r ∧ 0 ≤ r' ∧ |x| ≤ r * |a| * r'}
  zero_mem' := ⟨0, 0, le_rfl, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨r, r', hr, hr', hx⟩ ⟨s, s', hs, hs', hy⟩
    refine ⟨r + s, r' + s', add_nonneg hr hs, add_nonneg hr' hs',
      (abs_add_le x y).trans ((add_le_add hx hy).trans ?_)⟩
    have hexp : (r + s) * |a| * (r' + s') =
        (r * |a| * r' + s * |a| * s') + (r * |a| * s' + s * |a| * r') := by
      simp only [add_mul, mul_add]; abel
    rw [hexp]; exact le_add_of_nonneg_right (add_nonneg
      (IsLatticeOrderedRing.mul_nonneg (IsLatticeOrderedRing.mul_nonneg hr (abs_nonneg a)) hs')
      (IsLatticeOrderedRing.mul_nonneg (IsLatticeOrderedRing.mul_nonneg hs (abs_nonneg a)) hr'))
  smul_mem' := by
    rintro c x ⟨r, r', hr, hr', hx⟩
    refine ⟨|c| • r, r', smul_nonneg (abs_nonneg c) hr, hr', ?_⟩
    rw [VectorLattice.abs_smul, smul_mul_assoc, smul_mul_assoc]
    exact smul_le_smul_of_nonneg_left hx (abs_nonneg c)

lemma principalIdeal_def (a : A) :
    (principalIdeal a : Set A) = {x : A | ∃ r r' : A, 0 ≤ r ∧ 0 ≤ r' ∧ |x| ≤ r * |a| * r'} := rfl

@[simp, grind =] theorem mem_principalIdeal_iff {a x : A} :
    x ∈ principalIdeal a ↔ ∃ r r' : A, 0 ≤ r ∧ 0 ≤ r' ∧ |x| ≤ r * |a| * r' := Iff.rfl

instance instIsIdealPrincipalIdeal (a : A) : IsIdeal (principalIdeal a) where
  isOrderIdeal _ _ hxy := by rintro ⟨r, r', hr, hr', hy⟩; exact ⟨r, r', hr, hr', hxy.trans hy⟩
  mul_mem_left z x := by
    rintro ⟨r, r', hr, hr', hx⟩
    refine ⟨|z| * r, r', IsLatticeOrderedRing.mul_nonneg (abs_nonneg z) hr, hr', ?_⟩
    exact (abs_mul_le z x).trans
      ((mul_le_mul_of_nonneg_left hx (abs_nonneg z)).trans_eq (by simp only [mul_assoc]))
  mul_mem_right z x := by
    rintro ⟨r, r', hr, hr', hx⟩
    refine ⟨r, r' * |z|, hr, IsLatticeOrderedRing.mul_nonneg hr' (abs_nonneg z), ?_⟩
    exact (abs_mul_le x z).trans
      ((mul_le_mul_of_nonneg_right hx (abs_nonneg z)).trans_eq (by simp only [mul_assoc]))
end PrincipalIdeal

section UnitalPrincipalIdeal
variable {A : Type*} [Ring A] [Lattice A] [IsOrderedAddMonoid A] [IsLatticeOrderedRing A]
  [Module ℝ A] [PosSMulMono ℝ A] [IsScalarTower ℝ A A]

theorem mem_principalIdeal_self (h1 : (0 : A) ≤ 1) (a : A) : a ∈ principalIdeal a :=
  ⟨1, 1, h1, h1, by simp⟩

theorem principalIdeal_le_iff (h1 : (0 : A) ≤ 1) {a : A} {I : Submodule ℝ A} [hI : IsIdeal I] :
    principalIdeal a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (mem_principalIdeal_self h1 a), fun ha _ ⟨_, _, _, _, hx⟩ ↦
    hI.isOrderIdeal (hx.trans (le_abs_self _))
      (hI.mul_mem_right (hI.mul_mem_left (hI.isOrderIdeal (by rw [abs_abs]) ha)))⟩
end UnitalPrincipalIdeal

/-- The topological closure of any lattice-algebra ideal in a normed lattice-ordered real algebra
is again a lattice-algebra ideal. -/
instance IsIdeal.topologicalClosure {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A] [HasSolidNorm A] (I : Submodule ℝ A) [hI : IsIdeal I] :
    IsIdeal I.topologicalClosure where
  isOrderIdeal := by
    rw [VectorLattice.isOrderIdeal_iff_isSolid, Submodule.topologicalClosure_coe]
    exact LatticeOrderedAddCommGroup.IsSolid.closure
      (VectorLattice.isOrderIdeal_iff_isSolid.mp hI.isOrderIdeal)
  mul_mem_left _ _ hx := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    exact (Set.MapsTo.closure (s := (I : Set A)) (t := (I : Set A))
      (fun _ hw ↦ hI.mul_mem_left hw) (continuous_const.mul continuous_id)) hx
  mul_mem_right _ _ hx := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    exact (Set.MapsTo.closure (s := (I : Set A)) (t := (I : Set A))
      (fun _ hw ↦ hI.mul_mem_right hw) (continuous_id.mul continuous_const)) hx

/-- A proper lattice-algebra ideal `I ≠ ⊤` contains no invertible element of `A`. -/
theorem IsIdeal.notMem_of_isUnit {A : Type*} [Ring A] [Lattice A] [Module ℝ A]
    {I : Submodule ℝ A} [hI : IsIdeal I] (hne : I ≠ ⊤) {u : A} (hu : IsUnit u) : u ∉ I := by
  intro huI; obtain ⟨v, rfl⟩ := hu
  have h1 : (1 : A) ∈ I := by simpa using hI.mul_mem_left (z := ↑v⁻¹) huI
  exact hne (eq_top_iff.mpr fun y _ ↦ by simpa using hI.mul_mem_right (z := y) h1)

/-- In a complete unital Banach lattice algebra, every element `x` of a proper lattice-algebra
ideal `I ≠ ⊤` satisfies `1 ≤ ‖(1 : A) - x‖`. -/
theorem IsIdeal.one_le_norm_one_sub {A : Type*} [NormedRing A] [CompleteSpace A] [Lattice A]
    [Module ℝ A] {I : Submodule ℝ A} [IsIdeal I] (hne : I ≠ ⊤) {x : A} (hx : x ∈ I) :
    1 ≤ ‖(1 : A) - x‖ := by
  by_contra! hlt
  have hunit : IsUnit ((1 : A) - ((1 : A) - x)) := (Units.oneSub ((1 : A) - x) hlt).isUnit
  exact IsIdeal.notMem_of_isUnit hne (sub_sub_cancel (1 : A) x ▸ hunit) hx

/-- The topological closure of any proper lattice-algebra ideal `I ≠ ⊤` remains proper. -/
theorem IsIdeal.topologicalClosure_ne_top {A : Type*} [NormedRing A] [NormedSpace ℝ A]
    [CompleteSpace A] [Lattice A] {I : Submodule ℝ A} [IsIdeal I] (hne : I ≠ ⊤) :
    I.topologicalClosure ≠ ⊤ := by
  intro htop
  have h1 : (1 : A) ∈ closure (I : Set A) := by
    rw [← Submodule.topologicalClosure_coe, htop]; trivial
  obtain ⟨x, hxI, hdist⟩ := Metric.mem_closure_iff.mp h1 1 zero_lt_one
  exact (dist_eq_norm (1 : A) x ▸ hdist).not_ge (IsIdeal.one_le_norm_one_sub hne hxI)

/-- Every proper lattice-algebra ideal `I ≠ ⊤` in a unital lattice-ordered algebra is contained in
a maximal lattice-algebra ideal `M`. -/
theorem IsIdeal.exists_isMaximalIdeal_le {A : Type*} [Ring A] [Lattice A] [Module ℝ A]
    {I : Submodule ℝ A} [IsIdeal I] (hne : I ≠ ⊤) :
    ∃ M : Submodule ℝ A, IsMaximalIdeal M ∧ I ≤ M := by
  let S : Set (Submodule ℝ A) := {J | IsIdeal J ∧ I ≤ J ∧ (1 : A) ∉ J}
  have h1_notMem : (1 : A) ∉ I := IsIdeal.notMem_of_isUnit hne isUnit_one
  obtain ⟨M, hMmax⟩ := zorn_le₀ S fun C hCS hchain ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨I, ⟨inferInstance, le_rfl, h1_notMem⟩, fun _ h ↦ h.elim⟩
    · refine ⟨sSup C, ?_, fun _ hJ ↦ le_sSup hJ⟩
      have hdir : DirectedOn (· ≤ ·) C := hchain.directedOn
      have hne' : C.Nonempty := hCne; rcases hCne with ⟨J₀, hJ₀⟩
      have hIdeal : IsIdeal (sSup C) :=
        { isOrderIdeal := fun _ _ hxy hy ↦ by
            rw [Submodule.mem_sSup_of_directed hne' hdir] at hy ⊢
            obtain ⟨J, hJC, hyJ⟩ := hy; exact ⟨J, hJC, (hCS hJC).1.isOrderIdeal hxy hyJ⟩
          mul_mem_left := fun _ _ hx ↦ by
            rw [Submodule.mem_sSup_of_directed hne' hdir] at hx ⊢
            obtain ⟨J, hJC, hxJ⟩ := hx; exact ⟨J, hJC, (hCS hJC).1.mul_mem_left hxJ⟩
          mul_mem_right := fun _ _ hx ↦ by
            rw [Submodule.mem_sSup_of_directed hne' hdir] at hx ⊢
            obtain ⟨J, hJC, hxJ⟩ := hx; exact ⟨J, hJC, (hCS hJC).1.mul_mem_right hxJ⟩ }
      refine ⟨hIdeal, (hCS hJ₀).2.1.trans (le_sSup hJ₀), fun h1_mem ↦ ?_⟩
      rw [Submodule.mem_sSup_of_directed hne' hdir] at h1_mem
      obtain ⟨J, hJC, h1J⟩ := h1_mem; exact (hCS hJC).2.2 h1J
  obtain ⟨hM_ideal, hIM, h1M⟩ := hMmax.prop; let _ : IsIdeal M := hM_ideal
  refine ⟨M, { ne_top := fun htop ↦ h1M (htop ▸ trivial), eq_or_eq_top := fun {J} _ hMJ ↦ ?_ }, hIM⟩
  by_cases h1J : (1 : A) ∈ J
  · exact Or.inr (eq_top_iff.mpr fun y _ ↦ by simpa using IsIdeal.mul_mem_right (z := y) h1J)
  · exact Or.inl (le_antisymm (hMmax.le_of_ge ⟨inferInstance, hIM.trans hMJ, h1J⟩ hMJ) hMJ)

/-- Every maximal lattice-algebra ideal `M` in a unital Banach lattice algebra is norm-closed. -/
theorem IsMaximalIdeal.isClosed {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    [Lattice A] [IsOrderedAddMonoid A] [HasSolidNorm A] (M : Submodule ℝ A)
    [hM : IsMaximalIdeal M] : IsClosed (M : Set A) := by
  have hEq : M.topologicalClosure = M :=
    (hM.eq_or_eq_top M.le_topologicalClosure).resolve_right
      (IsIdeal.topologicalClosure_ne_top hM.ne_top)
  rw [← closure_eq_iff_isClosed, ← Submodule.topologicalClosure_coe, hEq]

end Ideals

section Quotient

/-- Quotient of a Banach lattice algebra `A` by a closed lattice-algebra ideal `I : Submodule ℝ A`,
wrapped as a dedicated type to carry non-commutative ring, norm, and Riesz lattice instances. -/
@[ext]
structure Quotient {A : Type*} [AddCommGroup A] [Module ℝ A] (I : Submodule ℝ A) where
  /-- Construct an element of `BanachLatticeAlgebra.Quotient I` from `A ⧸ I`. -/
  ofQuot ::
  /-- Underlying `Submodule.Quotient I` coset. -/
  toQuot : A ⧸ I

namespace Quotient

section LinearAndNorm
variable {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A] (I : Submodule ℝ A)

/-- Canonical quotient map `A → BanachLatticeAlgebra.Quotient I`. -/
def mk (x : A) : Quotient I := ⟨Submodule.Quotient.mk x⟩

lemma mk_def (x : A) : mk I x = ⟨Submodule.Quotient.mk x⟩ := rfl

@[simp, grind =] theorem toQuot_mk (x : A) : (mk I x).toQuot = Submodule.Quotient.mk x := rfl

theorem mk_surjective : Function.Surjective (mk I) := fun ⟨q⟩ ↦
  let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective I q; ⟨x, congrArg ofQuot hx⟩

/-- Canonical equivalence between `BanachLatticeAlgebra.Quotient I` and `A ⧸ I`. -/
def equivSubmoduleQuotient : Quotient I ≃ (A ⧸ I) where
  toFun := toQuot; invFun := ofQuot; left_inv _ := rfl; right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (Quotient I) := (equivSubmoduleQuotient I).addCommGroup

/-- Canonical additive equivalence between `BanachLatticeAlgebra.Quotient I` and `A ⧸ I`. -/
def addEquivSubmoduleQuotient : Quotient I ≃+ (A ⧸ I) where
  __ := equivSubmoduleQuotient I; map_add' _ _ := rfl

instance instModule : Module ℝ (Quotient I) := (addEquivSubmoduleQuotient I).module ℝ

noncomputable instance instNormedAddCommGroup [IsClosed (I : Set A)] :
    NormedAddCommGroup (Quotient I) :=
  NormedAddCommGroup.induced (Quotient I) (A ⧸ I) (addEquivSubmoduleQuotient I).toAddMonoidHom
    fun _ _ ↦ Quotient.ext

/-- Canonical isometric equivalence between `BanachLatticeAlgebra.Quotient I` and `A ⧸ I`. -/
noncomputable def isometryEquivSubmoduleQuotient [IsClosed (I : Set A)] :
    Quotient I ≃ᵢ (A ⧸ I) where
  toEquiv := equivSubmoduleQuotient I; isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

instance instCompleteSpace [IsClosed (I : Set A)] [CompleteSpace A] :
    CompleteSpace (Quotient I) :=
  (isometryEquivSubmoduleQuotient I).completeSpace_iff.mpr inferInstance

instance instNormedSpace [IsClosed (I : Set A)] : NormedSpace ℝ (Quotient I) where
  norm_smul_le c q := norm_smul_le c q.toQuot

@[simp, grind =] theorem mk_zero : mk I (0 : A) = 0 := rfl

@[simp, grind =] theorem mk_add (x y : A) : mk I (x + y) = mk I x + mk I y := rfl

@[simp, grind =] theorem mk_neg (x : A) : mk I (-x) = -mk I x := rfl

@[simp, grind =] theorem mk_sub (x y : A) : mk I (x - y) = mk I x - mk I y := rfl

@[simp, grind =] theorem mk_smul (c : ℝ) (x : A) : mk I (c • x) = c • mk I x := rfl

@[simp] theorem mk_eq_zero_iff {x : A} : mk I x = 0 ↔ x ∈ I := by
  rw [← (equivSubmoduleQuotient I).injective.eq_iff]; exact Submodule.Quotient.mk_eq_zero I

theorem norm_mk_le [IsClosed (I : Set A)] (x : A) : ‖mk I x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le I x

theorem le_norm_iff [IsClosed (I : Set A)] {r : ℝ} {q : Quotient I} :
    r ≤ ‖q‖ ↔ ∀ x : A, mk I x = q → r ≤ ‖x‖ :=
  ⟨fun h x hx ↦ h.trans (hx ▸ norm_mk_le I x), fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨x, hx, hlt⟩ := Submodule.Quotient.norm_mk_lt q.toQuot hε
    exact (h x (Quotient.ext hx)).trans hlt.le⟩
end LinearAndNorm

section NonUnitalRingQuotient
variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A] [Lattice A]
  (I : Submodule ℝ A) [hI : IsIdeal I]

lemma mul_rel_aux {a₁ a₂ b₁ b₂ : A} (ha : -a₁ + a₂ ∈ I) (hb : -b₁ + b₂ ∈ I) :
    -(a₁ * b₁) + a₂ * b₂ ∈ I := by
  have heq : -(a₁ * b₁) + a₂ * b₂ = (-a₁ + a₂) * b₁ + a₂ * (-b₁ + b₂) := by
    simp only [add_mul, mul_add, neg_mul, mul_neg]; abel
  exact heq ▸ I.add_mem (hI.mul_mem_right ha) (hI.mul_mem_left hb)

instance instMul : Mul (Quotient I) where
  mul q₁ q₂ := ⟨_root_.Quotient.map₂ (· * ·) (fun _ _ ha _ _ hb ↦
    QuotientAddGroup.leftRel_apply.mpr (mul_rel_aux I
      (QuotientAddGroup.leftRel_apply.mp ha) (QuotientAddGroup.leftRel_apply.mp hb)))
    q₁.toQuot q₂.toQuot⟩

@[simp, grind =] theorem mk_mul (x y : A) : mk I (x * y) = mk I x * mk I y := rfl

noncomputable instance instNonUnitalNormedRing [IsClosed (I : Set A)] :
    NonUnitalNormedRing (Quotient I) :=
  { instNormedAddCommGroup I,
    (mk_surjective I).nonUnitalRing (mk I) rfl (mk_add I) (mk_mul I) (mk_neg I) (mk_sub I)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    norm_mul_le := fun q₁ q₂ ↦ by
      have hstep : ∀ a : A, mk I a = q₁ → ‖q₁ * q₂‖ ≤ ‖a‖ * ‖q₂‖ := fun a ha ↦ by
        rcases (norm_nonneg a).eq_or_lt with ha0 | ha_pos
        · obtain ⟨b, rfl⟩ := mk_surjective I q₂; subst ha
          have hle : ‖mk I a * mk I b‖ ≤ ‖a‖ * ‖b‖ := (norm_mk_le I (a * b)).trans (norm_mul_le a b)
          rw [← ha0, zero_mul] at hle ⊢; exact hle
        · rw [← div_le_iff₀' ha_pos, le_norm_iff]
          intro b hb; rw [div_le_iff₀' ha_pos]; subst ha; subst hb
          exact (norm_mk_le I (a * b)).trans (norm_mul_le a b)
      rcases (norm_nonneg q₂).eq_or_lt with hq₂0 | hq₂_pos
      · obtain ⟨a, ha⟩ := mk_surjective I q₁; have h := hstep a ha
        rw [← hq₂0, mul_zero] at h ⊢; exact h
      · rw [← div_le_iff₀ hq₂_pos, le_norm_iff]
        intro a ha; rw [div_le_iff₀ hq₂_pos]; exact hstep a ha }

instance instIsScalarTower [IsClosed (I : Set A)] [IsScalarTower ℝ A A] :
    IsScalarTower ℝ (Quotient I) (Quotient I) where
  smul_assoc c q₁ q₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective I q₁; obtain ⟨b, rfl⟩ := mk_surjective I q₂
    change mk I (c • a) * mk I b = c • (mk I a * mk I b)
    rw [← mk_mul, ← mk_mul, ← mk_smul, smul_mul_assoc]

instance instSMulCommClass [IsClosed (I : Set A)] [SMulCommClass ℝ A A] :
    SMulCommClass ℝ (Quotient I) (Quotient I) where
  smul_comm c q₁ q₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective I q₁; obtain ⟨b, rfl⟩ := mk_surjective I q₂
    change c • (mk I a * mk I b) = mk I a * (c • mk I b)
    rw [← mk_mul, ← mk_smul, ← mk_smul, ← mk_mul, mul_smul_comm]
end NonUnitalRingQuotient

section LatticeQuotient
variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A] [Lattice A]
  [IsOrderedAddMonoid A] (I : Submodule ℝ A) [hI : IsIdeal I]

lemma isLatticeIdeal_toAddSubgroup : AddSubgroup.IsLatticeIdeal A I.toAddSubgroup :=
  (AddSubgroup.isConvexLatticeSubgroup_iff_abs_le.mpr
    (fun _ _ hxy hy ↦ hI.isOrderIdeal hxy hy)).toIsLatticeIdeal I.toAddSubgroup

instance instLattice : Lattice (Quotient I) :=
  let _ : AddSubgroup.IsLatticeIdeal A I.toAddSubgroup := isLatticeIdeal_toAddSubgroup I
  let qL : Lattice (A ⧸ I.toAddSubgroup) := QuotientAddGroup.instLattice I.toAddSubgroup
  { le := fun q₁ q₂ ↦ @LE.le (A ⧸ I.toAddSubgroup) qL.toLE q₁.toQuot q₂.toQuot
    lt := fun q₁ q₂ ↦ @LT.lt (A ⧸ I.toAddSubgroup) qL.toLT q₁.toQuot q₂.toQuot
    le_refl := fun q ↦ qL.le_refl q.toQuot, le_trans := fun _ _ _ ↦ qL.le_trans _ _ _
    lt_iff_le_not_ge := fun _ _ ↦ qL.lt_iff_le_not_ge _ _
    le_antisymm := fun _ _ h1 h2 ↦ Quotient.ext (qL.le_antisymm _ _ h1 h2)
    sup := fun q₁ q₂ ↦ ⟨qL.sup q₁.toQuot q₂.toQuot⟩
    inf := fun q₁ q₂ ↦ ⟨qL.inf q₁.toQuot q₂.toQuot⟩
    le_sup_left := fun _ _ ↦ qL.le_sup_left _ _, le_sup_right := fun _ _ ↦ qL.le_sup_right _ _
    sup_le := fun _ _ _ ↦ qL.sup_le _ _ _, inf_le_left := fun _ _ ↦ qL.inf_le_left _ _
    inf_le_right := fun _ _ ↦ qL.inf_le_right _ _, le_inf := fun _ _ _ ↦ qL.le_inf _ _ _ }

@[simp, grind =] theorem mk_sup (x y : A) : mk I (x ⊔ y) = mk I x ⊔ mk I y := rfl

@[simp, grind =] theorem mk_inf (x y : A) : mk I (x ⊓ y) = mk I x ⊓ mk I y := rfl

@[simp, grind =] theorem mk_abs (x : A) : mk I |x| = |mk I x| := by
  change mk I (x ⊔ -x) = (mk I x) ⊔ -(mk I x); rw [mk_sup, mk_neg]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Quotient I) where
  add_le_add_left q₁ q₂ hq q₃ := by
    obtain ⟨a, rfl⟩ := mk_surjective I q₁; obtain ⟨b, rfl⟩ := mk_surjective I q₂
    obtain ⟨c, rfl⟩ := mk_surjective I q₃; rw [← sup_eq_right] at hq ⊢
    rw [← mk_add, ← mk_add, ← mk_sup, ← sup_add, mk_add, mk_sup, hq, mk_add]

/-- The positive cone of `Quotient I` equals the image `mk I '' {x : A | 0 ≤ x}` of `A_+`. -/
theorem nonneg_eq_image : {q : Quotient I | 0 ≤ q} = mk I '' {x : A | 0 ≤ x} := by
  ext q; refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := mk_surjective I q
    exact ⟨x⁺, posPart_nonneg x, by rw [posPart_def, mk_sup, mk_zero, sup_eq_left.mpr hq]⟩
  · rintro ⟨x, hx, rfl⟩
    change mk I 0 ≤ mk I x; rw [← sup_eq_right, ← mk_sup, sup_eq_right.mpr hx]

instance instPosSMulMono [PosSMulMono ℝ A] : PosSMulMono ℝ (Quotient I) where
  smul_le_smul_of_nonneg_left c hc q₁ q₂ hq := by
    rw [← sub_nonneg, ← smul_sub]
    obtain ⟨x, hx, hxeq⟩ := (Set.ext_iff.mp (nonneg_eq_image I) (q₂ - q₁)).mp (sub_nonneg.mpr hq)
    exact (Set.ext_iff.mp (nonneg_eq_image I) (c • (q₂ - q₁))).mpr
      ⟨c • x, smul_nonneg hc hx, by rw [mk_smul, hxeq]⟩

instance instIsLatticeOrderedRing [IsLatticeOrderedRing A] [IsClosed (I : Set A)] :
    IsLatticeOrderedRing (Quotient I) where
  mul_nonneg q₁ q₂ hq₁ hq₂ := by
    obtain ⟨x, hx, rfl⟩ := (Set.ext_iff.mp (nonneg_eq_image I) q₁).mp hq₁
    obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.mp (nonneg_eq_image I) q₂).mp hq₂
    exact (Set.ext_iff.mp (nonneg_eq_image I) _).mpr
      ⟨x * y, IsLatticeOrderedRing.mul_nonneg hx hy, mk_mul I x y⟩

instance instHasSolidNorm [HasSolidNorm A] [IsClosed (I : Set A)] :
    HasSolidNorm (Quotient I) where
  solid q₁ q₂ hq := by
    obtain ⟨x, rfl⟩ := mk_surjective I q₁; obtain ⟨y, rfl⟩ := mk_surjective I q₂
    rw [le_norm_iff]; intro z hz
    let w : A := (x ⊓ |z|) ⊔ -|z|
    have hmk_w : mk I w = mk I x := by
      simp only [w, mk_sup, mk_inf, mk_neg, mk_abs, hz]
      rw [inf_eq_left.mpr ((le_abs_self (mk I x)).trans hq),
        sup_eq_left.mpr (neg_le.mp ((neg_le_abs (mk I x)).trans hq))]
    have habs_w : |w| ≤ |z| := by
      change w ⊔ -w ≤ |z|
      refine sup_le (sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg z)).trans (abs_nonneg z))) ?_
      rw [neg_sup, neg_neg]; exact inf_le_right
    exact hmk_w ▸ (norm_mk_le I w).trans (HasSolidNorm.solid habs_w)
end LatticeQuotient

section UnitalLatticeAlgebraQuotient
variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [Lattice A]
  (I : Submodule ℝ A) [IsIdeal I] [IsClosed (I : Set A)]

instance instOne : One (Quotient I) := ⟨mk I 1⟩

instance instPow : Pow (Quotient I) ℕ := ⟨fun q n ↦ _root_.Quotient.liftOn q.toQuot
  (fun a ↦ mk I (a ^ n)) fun a b hab ↦ by
    induction n with
    | zero => simp [mk_def]
    | succ n ih =>
        have hrel : mk I a = mk I b := Quotient.ext (Quotient.sound hab)
        rw [pow_succ, pow_succ, mk_mul, mk_mul, ih, hrel]⟩

instance instNatCast : NatCast (Quotient I) := ⟨fun n ↦ mk I n⟩

instance instIntCast : IntCast (Quotient I) := ⟨fun z ↦ mk I z⟩

omit [Lattice A] [IsIdeal I] [IsClosed (I : Set A)] in
@[simp, grind =] theorem mk_one : mk I (1 : A) = 1 := rfl

noncomputable instance instNormedRing : NormedRing (Quotient I) :=
  { instNonUnitalNormedRing I,
    (mk_surjective I).ring (mk I) rfl rfl (mk_add I) (mk_mul I) (mk_neg I) (mk_sub I)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) with }

noncomputable instance instNormedAlgebra {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [Lattice B] (J : Submodule ℝ B) [IsIdeal J] [IsClosed (J : Set B)] :
    NormedAlgebra ℝ (Quotient J) where
  norm_smul_le := norm_smul_le
  algebraMap :=
    { toFun := fun r ↦ mk J (algebraMap ℝ B r), map_one' := by rw [map_one, mk_one]
      map_mul' := fun r s ↦ by rw [map_mul, mk_mul], map_zero' := by rw [map_zero, mk_zero]
      map_add' := fun r s ↦ by rw [map_add, mk_add] }
  commutes' r q := by
    obtain ⟨b, rfl⟩ := mk_surjective J q
    change mk J (algebraMap ℝ B r) * mk J b = mk J b * mk J (algebraMap ℝ B r)
    rw [← mk_mul, ← mk_mul, Algebra.commutes]
  smul_def' r q := by
    obtain ⟨b, rfl⟩ := mk_surjective J q
    change r • mk J b = (mk J (algebraMap ℝ B r)) * mk J b
    rw [← mk_smul, Algebra.smul_def, mk_mul]
end UnitalLatticeAlgebraQuotient

end Quotient
end Quotient
end BanachLatticeAlgebra

/-! ### Section 4: Martignon Uniqueness and the Kakutani–Martignon Representation Theorem -/

/-- **Martignon's Uniqueness Theorem**: on `C(K, ℝ)` for a compact space `K`, any real-bilinear
multiplication `starMul : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] C(K, ℝ)` that preserves nonnegativity
(`0 ≤ f → 0 ≤ g → 0 ≤ starMul f g`) and has the constant function `1` as a two-sided identity
coincides with the pointwise product `f * g`. -/
theorem ContinuousMap.eq_mul_of_bilinear_nonneg_one {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (starMul : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (hpos : ∀ ⦃f g : C(K, ℝ)⦄, 0 ≤ f → 0 ≤ g → 0 ≤ starMul f g)
    (hone_left : ∀ g : C(K, ℝ), starMul 1 g = g)
    (hone_right : ∀ f : C(K, ℝ), starMul f 1 = f) (f g : C(K, ℝ)) :
    starMul f g = f * g := by
  have habs : ∀ u v : C(K, ℝ), |starMul u v| ≤ starMul |u| |v| := fun u v ↦ by
    set p := starMul u⁺ v⁺ + starMul u⁻ v⁻; set q := starMul u⁺ v⁻ + starMul u⁻ v⁺
    have hp : 0 ≤ p :=
      add_nonneg (hpos (posPart_nonneg u) (posPart_nonneg v))
        (hpos (negPart_nonneg u) (negPart_nonneg v))
    have hq : 0 ≤ q :=
      add_nonneg (hpos (posPart_nonneg u) (negPart_nonneg v))
        (hpos (negPart_nonneg u) (posPart_nonneg v))
    have huv : starMul u v = p - q := by
      conv_lhs => rw [← posPart_sub_negPart u, ← posPart_sub_negPart v]
      simp only [p, q, map_sub, LinearMap.sub_apply]; abel
    have habs_uv : starMul |u| |v| = p + q := by
      rw [← posPart_add_negPart u, ← posPart_add_negPart v]
      simp only [p, q, map_add, LinearMap.add_apply]; abel
    change (starMul u v) ⊔ -(starMul u v) ≤ starMul |u| |v|
    rw [huv, habs_uv]
    exact sup_le ((sub_le_self p hq).trans (le_add_of_nonneg_right hq))
      (by rw [neg_sub]; exact (sub_le_self q hp).trans (le_add_of_nonneg_left hp))
  ext t; set h : C(K, ℝ) := f - (f t) • (1 : C(K, ℝ))
  have hht : h t = 0 := by simp [h]
  have hg_bd : |g| ≤ ‖g‖ • (1 : C(K, ℝ)) := fun s ↦ by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g s
  have hhg_le : |starMul h g| ≤ ‖g‖ • |h| := by
    have hmono : starMul |h| |g| ≤ starMul |h| (‖g‖ • 1) := by
      rw [← sub_nonneg, ← map_sub]; exact hpos (abs_nonneg h) (sub_nonneg.mpr hg_bd)
    exact (habs h g).trans (hmono.trans_eq (by rw [map_smul, hone_right]))
  have hhg_t : (starMul h g) t = 0 := abs_nonpos_iff.mp (by simpa [hht] using hhg_le t)
  have hf_eq : f = h + (f t) • (1 : C(K, ℝ)) := by simp [h]
  calc (starMul f g) t = (starMul (h + (f t) • 1) g) t := by rw [← hf_eq]
    _ = (starMul h g) t + f t * g t := by
        simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone_left]
    _ = (f * g) t := by rw [hhg_t, zero_add, ContinuousMap.mul_apply]

namespace BanachLatticeAlgebra
section KakutaniMartignon

/-- **Kakutani–Martignon Theorem (Linear-Isometric Form)**: every complete real `AM`-algebra `A`
with unit is isometrically isomorphic as both a Banach lattice and a unital real algebra to
`C(K, ℝ)` for a nonempty compact Hausdorff space `K`. -/
theorem exists_linearIsometryEquiv_continuousMap_mul {A : Type u} [NormedRing A]
    [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    [IsAMAlgebraWithUnit A] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Φ : A ≃ₗᵢ[ℝ] C(K, ℝ)),
      Φ 1 = 1 ∧ (∀ x y : A, Φ (x * y) = Φ x * Φ y) ∧
      (∀ x y : A, Φ (x ⊔ y) = Φ x ⊔ Φ y) ∧ (∀ x y : A, Φ (x ⊓ y) = Φ x ⊓ Φ y) := by
  have h1_ne : (1 : A) ≠ 0 := fun h0 ↦ by
    have h := norm_one (α := A); rw [h0, norm_zero] at h; norm_num at h
  obtain ⟨K, tK, cK, hK, neK, Φ, hΦ1, hΦsup, hΦinf⟩ :=
    exists_amSpace_continuousMap_equiv one_nonneg h1_ne
      IsAMAlgebraWithUnit.exists_abs_le_smul_one IsAMAlgebraWithUnit.norm_eq_sInf
  let starMul : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ Φ (Φ.symm f * Φ.symm g)
          map_add' := fun _ _ ↦ by rw [map_add, mul_add, map_add]
          map_smul' := fun _ _ ↦ by rw [map_smul, mul_smul_comm, map_smul]; rfl }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        change Φ (Φ.symm (f₁ + f₂) * Φ.symm g) =
          Φ (Φ.symm f₁ * Φ.symm g) + Φ (Φ.symm f₂ * Φ.symm g)
        rw [map_add, add_mul, map_add]
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        change Φ (Φ.symm (c • f) * Φ.symm g) = c • Φ (Φ.symm f * Φ.symm g)
        rw [map_smul, smul_mul_assoc, map_smul] }
  have hΦ_nonneg_iff : ∀ x : A, 0 ≤ Φ x ↔ 0 ≤ x := fun x ↦ by
    rw [← sup_eq_right, ← map_zero Φ, ← hΦsup, Φ.injective.eq_iff, sup_eq_right]
  have hsymm1 : Φ.symm 1 = 1 := Φ.injective (by rw [Φ.apply_symm_apply, hΦ1])
  have hpos : ∀ ⦃f g : C(K, ℝ)⦄, 0 ≤ f → 0 ≤ g → 0 ≤ starMul f g := fun f g hf hg ↦ by
    change 0 ≤ Φ (Φ.symm f * Φ.symm g); rw [hΦ_nonneg_iff]
    exact IsLatticeOrderedRing.mul_nonneg
      ((hΦ_nonneg_iff _).mp (by simpa using hf)) ((hΦ_nonneg_iff _).mp (by simpa using hg))
  have hone_left : ∀ g : C(K, ℝ), starMul 1 g = g := fun g ↦ by
    change Φ (Φ.symm 1 * Φ.symm g) = g; rw [hsymm1, one_mul, Φ.apply_symm_apply]
  have hone_right : ∀ f : C(K, ℝ), starMul f 1 = f := fun f ↦ by
    change Φ (Φ.symm f * Φ.symm 1) = f; rw [hsymm1, mul_one, Φ.apply_symm_apply]
  have hmul : ∀ x y : A, Φ (x * y) = Φ x * Φ y := fun x y ↦ by
    simpa [starMul] using
      ContinuousMap.eq_mul_of_bilinear_nonneg_one starMul hpos hone_left hone_right (Φ x) (Φ y)
  exact ⟨K, tK, cK, hK, neK, Φ, hΦ1, hmul, hΦsup, hΦinf⟩

/-- **Kakutani–Martignon Theorem (`AlgEquiv` Form)**: every complete real `AM`-algebra `A` with
unit is isometrically lattice- and `ℝ`-algebra isomorphic to `C(K, ℝ)` for a nonempty compact
Hausdorff space `K`. -/
theorem exists_algEquiv_continuousMap {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A]
    [IsAMAlgebraWithUnit A] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Ψ : A ≃ₐ[ℝ] C(K, ℝ)),
      (∀ x : A, ‖Ψ x‖ = ‖x‖) ∧
      (∀ x y : A, Ψ (x ⊔ y) = Ψ x ⊔ Ψ y) ∧ (∀ x y : A, Ψ (x ⊓ y) = Ψ x ⊓ Ψ y) := by
  obtain ⟨K, tK, cK, hK, neK, Φ, hΦ1, hΦmul, hΦsup, hΦinf⟩ :=
    exists_linearIsometryEquiv_continuousMap_mul (A := A)
  let Ψ : A ≃ₐ[ℝ] C(K, ℝ) := AlgEquiv.ofLinearEquiv Φ.toLinearEquiv hΦ1 hΦmul
  exact ⟨K, tK, cK, hK, neK, Ψ, Φ.norm_map, hΦsup, hΦinf⟩

/-- **Commutativity of `AM`-Algebras with Unit**: every complete real `AM`-algebra with unit is
commutative. -/
theorem mul_comm {A : Type u} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A]
    [HasSolidNorm A] [IsAMAlgebraWithUnit A] (x y : A) : x * y = y * x := by
  obtain ⟨K, _, _, _, _, Φ, _, hΦmul, _, _⟩ :=
    exists_linearIsometryEquiv_continuousMap_mul (A := A)
  exact Φ.injective (by rw [hΦmul, _root_.mul_comm, ← hΦmul])

end KakutaniMartignon

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete witness: `C(Bool, ℝ)` is a nontrivial `AM`-algebra with unit. -/
theorem isAMAlgebraWithUnit_continuousMap_bool : IsAMAlgebraWithUnit C(Bool, ℝ) := inferInstance

/-- Concrete witness: the evaluation-at-`true` kernel `{f : C(Bool, ℝ) | f true = 0}` as a real
submodule of `C(Bool, ℝ)`. -/
def evalTrueKerSubmodule : Submodule ℝ C(Bool, ℝ) where
  carrier := {f | f true = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by change f true + g true = 0; rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by change c * f true = 0; rw [hf, mul_zero]

/-- `evalTrueKerSubmodule` is a maximal lattice-algebra ideal of `C(Bool, ℝ)`. -/
theorem isMaximalIdeal_evalTrueKerSubmodule : IsMaximalIdeal evalTrueKerSubmodule where
  isOrderIdeal f g hfg hg := by
    change f true = 0; have h := hfg true; change |f true| ≤ |g true| at h
    rw [show g true = 0 from hg, abs_zero] at h; exact abs_nonpos_iff.mp h
  mul_mem_left z x hx := by change z true * x true = 0; rw [show x true = 0 from hx, mul_zero]
  mul_mem_right z x hx := by change x true * z true = 0; rw [show x true = 0 from hx, zero_mul]
  ne_top h := by
    have h1 : (1 : C(Bool, ℝ)) ∈ (⊤ : Submodule ℝ C(Bool, ℝ)) := trivial
    rw [← h] at h1; change (1 : ℝ) = 0 at h1; norm_num at h1
  eq_or_eq_top {J} _ hle := by
    by_cases hmem : ∀ g ∈ J, g true = 0
    · exact Or.inl (le_antisymm (fun g hg ↦ hmem g hg) hle)
    · push Not at hmem; obtain ⟨g, hgJ, hg0⟩ := hmem
      right; refine eq_top_iff.mpr fun h _ ↦ ?_
      let k : C(Bool, ℝ) := ⟨fun b ↦ if b then 0 else h false, continuous_of_discreteTopology⟩
      have hk : k ∈ evalTrueKerSubmodule := rfl
      have hdecomp : h = (h true / g true) • g + (k - (h true / g true) •
          ⟨fun b ↦ if b then 0 else g false, continuous_of_discreteTopology⟩) := by
        ext b; cases b <;> simp [k, div_mul_cancel₀ _ hg0]
      rw [hdecomp]
      exact J.add_mem (J.smul_mem _ hgJ)
        (hle (evalTrueKerSubmodule.sub_mem hk (evalTrueKerSubmodule.smul_mem _ rfl)))

end Witnesses
end BanachLatticeAlgebra
end
