module

public import PaperLib.Algebra.Semiring.DistribDegree.AdditiveDefect
public import PaperLib.Algebra.Semiring.DistribDegree.Basic
public import PaperLib.Algebra.Semiring.DistribDegree.ClayNearRing

import PaperLib.Algebra.Semiring.DistribDegree.CyclicFormula
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Bounds, Order-Two Rigidity, and Asymptotic Density Near One

This module establishes fixed-order extremal upper bounds for left distribution degrees on
non-distributive right-distributive finite groups, proves order-two zero-symmetric rigidity
contrasted with a non-zero-symmetric associative Clay near-ring of degree $1 / 2$, and constructs
an explicit family of finite cyclic associative zero-symmetric Clay near-rings whose left
distribution degrees approach $1$ asymptotically:

- On any finite additive commutative group `R` equipped with a right-distributive multiplication,
  every proper distributive fiber subgroup `leftDistribFiber b c ≠ ⊤` has index at least `2`, so
  `2 * Nat.card (leftDistribFiber b c) ≤ Fintype.card R`
  (`PaperLib.DistribDegree.two_mul_card_leftDistribFiber_le_card`). When `R` fails
  `LeftDistribClass`, combining this Lagrange bound with the linear additive defect bound
  `|R| ≤ 4 * nonAdditivePairCount` yields `8 * leftDistribCount R + Fintype.card R ^ 2 ≤
  8 * Fintype.card R ^ 3` (`PaperLib.DistribDegree.eight_mul_leftDistribCount_add_card_sq_le`)
  and `leftDistribDegree R ≤ 1 - (8 * (Fintype.card R : ℚ))⁻¹`
  (`PaperLib.DistribDegree.leftDistribDegree_le_one_sub_inv_eight_mul_card`).
- At cardinality `Fintype.card R = 2`, any finite (not necessarily abelian) additive group `R`
  equipped with a right-distributive `MulZeroClass` multiplication is automatically
  left-distributive (`PaperLib.DistribDegree.leftDistribClass_of_card_eq_two`) and has
  `leftDistribDegree R = 1` (`PaperLib.DistribDegree.leftDistribDegree_eq_one_of_card_eq_two`).
  Dropping right zero-absorption via the constant-`1` Clay map on `ZMod 2` gives a finite
  associative right near-ring failing left distributivity with `leftDistribCount = 4` and
  `leftDistribDegree = 1 / 2`
  (`PaperLib.DistribDegree.ClayNearRing.not_leftDistribClass_zmod_two_const_one`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmod_two_const_one`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmod_two_const_one`).
- For every nonzero `k : ℕ`, the Clay coupling map
  `PaperLib.DistribDegree.ClayNearRing.zmodFourMulClayMap k` on `ZMod (4 * k)` sending `1` to
  `((2 * k : ℕ) : ZMod (4 * k))` and all other residues to `0` defines a finite cyclic associative
  zero-symmetric right near-ring failing left distributivity, with exact count
  `64 * k ^ 3 - 24 * k ^ 2 + 12 * k` and rational distribution degree
  `1 - (6 * k - 3) / (16 * k ^ 2)`
  (`PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmodFourMulClayMap`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmodFourMulClayMap`, equal to `13 / 16` at
  `k = 1`). Consequently, for every rational `ε > 0`, there exists a non-left-distributive cyclic
  zero-symmetric Clay near-ring in this family whose left distribution degree lies strictly between
  `1 - ε` and `1`
  (`PaperLib.DistribDegree.ClayNearRing.exists_cyclic_clayNearRing_leftDistribDegree_gt`),
  contrasting with the uniform `5 / 8` commutativity-degree gap for finite groups and rings.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.DistribDegree.ClayNearRing.zmodFourMulClayMap`: explicit Clay coupling map on
  `ZMod (4 * k)` sending `1` to `((2 * k : ℕ) : ZMod (4 * k))` and all other residues to `0`.
- `PaperLib.DistribDegree.ClayNearRing.instIsClayMapZmodFourMulClayMap`: scoped `IsClayMap`
  instance certifying associativity of `ClayNearRing (zmodFourMulClayMap k)`.

## Main results

- `PaperLib.DistribDegree.two_mul_card_leftDistribFiber_le_card`: proper distributive fiber
  subgroups have cardinality at most `Fintype.card R / 2`.
- `PaperLib.DistribDegree.eight_mul_leftDistribCount_add_card_sq_le`,
  `PaperLib.DistribDegree.leftDistribDegree_le_one_sub_inv_eight_mul_card`: fixed-order gap bounds
  away from `1` for non-left-distributive finite right-distributive additive commutative groups.
- `PaperLib.DistribDegree.leftDistribClass_of_card_eq_two`,
  `PaperLib.DistribDegree.leftDistribDegree_eq_one_of_card_eq_two`: order-`2` zero-symmetric
  rigidity on finite additive groups.
- `PaperLib.DistribDegree.ClayNearRing.not_leftDistribClass_zmod_two_const_one`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmod_two_const_one`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmod_two_const_one`: non-zero-symmetric
  order-`2` Clay near-ring attaining degree `1 / 2`.
- `PaperLib.DistribDegree.ClayNearRing.not_leftDistribClass_zmodFourMulClayMap`: failure of left
  distributivity for `ClayNearRing (zmodFourMulClayMap k)` (`k ≠ 0`).
- `PaperLib.DistribDegree.ClayNearRing.defect_zmodFourMulClayMap_eq_zero_or_two_mul`,
  `PaperLib.DistribDegree.ClayNearRing.defect_zmodFourMulClayMap_eq_two_mul_of_ne_zero`,
  `PaperLib.DistribDegree.ClayNearRing.val_two_mul_zmodFourMul`,
  `PaperLib.DistribDegree.ClayNearRing.gcd_val_two_mul_zmodFourMul`,
  `PaperLib.DistribDegree.ClayNearRing.card_nonzero_defect_pairs_zmodFourMulClayMap`,
  `PaperLib.DistribDegree.ClayNearRing.nonAdditivePairCount_zmodFourMulClayMap`: additive defect
  dichotomy, canonical residue and greatest common divisor of `2 * k`, and exact `12 * k - 6`
  count of nonzero-defect and non-additive pairs for `zmodFourMulClayMap k`.
- `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmodFourMulClayMap`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmodFourMulClayMap`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmodFourMulClayMap_one`,
  `PaperLib.DistribDegree.ClayNearRing.exists_cyclic_clayNearRing_leftDistribDegree_gt`: exact
  polynomial count, rational degree formula, `k = 1` specialization (`13 / 16`), and asymptotic
  density near `1`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  Ch. II, Section 1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  2–3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

distributive triple, distribution degree, near-ring, Clay coupling, extremal bound, cyclic group
-/

public section

open DistribDegree
open DistribDegree.ClayNearRing (card_eq leftDistribClass_iff_map_add)

namespace PaperLib.DistribDegree

section FixedOrderUpperBound

variable {R : Type*} [AddCommGroup R] [Mul R] [RightDistribClass R] [Fintype R]

/-- On a finite additive commutative group $R$ equipped with a right-distributive multiplication,
any proper left-distributive fiber subgroup $L_{b,c} \neq R$ has index at least $2$, so
$2 |L_{b,c}| \le |R|$. -/
theorem two_mul_card_leftDistribFiber_le_card {b c : R} (hne : leftDistribFiber b c ≠ ⊤) :
    2 * Nat.card (leftDistribFiber b c) ≤ Fintype.card R := by
  have hidx2 : 2 ≤ (leftDistribFiber b c).index := AddSubgroup.one_lt_index_of_ne_top hne
  calc
    2 * Nat.card (leftDistribFiber b c)
      ≤ (leftDistribFiber b c).index * Nat.card (leftDistribFiber b c) :=
        Nat.mul_le_mul_right (Nat.card (leftDistribFiber b c)) hidx2
    _ = Fintype.card R := by rw [AddSubgroup.index_mul_card, Nat.card_eq_fintype_card]

/-- Fixed-order distributive count upper bound: if a finite additive commutative group $R$ with a
right-distributive multiplication is not left-distributive, then
$8 c_L(R) + |R|^2 \le 8 |R|^3$. -/
theorem eight_mul_leftDistribCount_add_card_sq_le (hnd : ¬ LeftDistribClass R) :
    8 * leftDistribCount R + Fintype.card R ^ 2 ≤ 8 * Fintype.card R ^ 3 := by
  classical
  -- Step 1: Extract a witnessing non-distributive element `a₀` and bound its non-additive pairs.
  have hnot_all : ¬ ∀ a b c : R, IsLeftDistribTriple a b c :=
    mt leftDistribClass_iff_forall_isLeftDistribTriple.mpr hnd
  push Not at hnot_all
  obtain ⟨a₀, b₀, c₀, habc₀⟩ := hnot_all
  rw [isLeftDistribTriple_iff] at habc₀
  let f : R → R := fun x ↦ a₀ * x
  have hbd_B : Fintype.card R ≤ 4 * nonAdditivePairCount f :=
    card_le_four_mul_nonAdditivePairCount ⟨b₀, c₀, habc₀⟩
  let B : Finset (R × R) := Finset.univ.filter fun p : R × R ↦ ¬ IsAdditivePair f p.1 p.2
  have hB_card : B.card = nonAdditivePairCount f := by
    rw [nonAdditivePairCount_def]
    exact (Nat.subtype_card B fun p ↦
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))).symm
  have hB_le : B.card ≤ Fintype.card R ^ 2 := by
    calc
      B.card ≤ (Finset.univ : Finset (R × R)).card := Finset.card_le_univ B
      _ = Fintype.card R ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  -- Step 2: Split `2 * leftDistribCount R` across defective pairs `B` and additive pairs `Bᶜ`.
  have hsum_split :
      2 * leftDistribCount R =
        ∑ p ∈ B, 2 * Nat.card (leftDistribFiber p.1 p.2) +
          ∑ p ∈ Bᶜ, 2 * Nat.card (leftDistribFiber p.1 p.2) := by
    rw [leftDistribCount_eq_sum_card_fiber, Finset.mul_sum, ← Finset.sum_add_sum_compl B]
  have hsum_B : ∑ p ∈ B, 2 * Nat.card (leftDistribFiber p.1 p.2) ≤ B.card * Fintype.card R := by
    calc
      ∑ p ∈ B, 2 * Nat.card (leftDistribFiber p.1 p.2)
        ≤ ∑ p ∈ B, Fintype.card R := by
          refine Finset.sum_le_sum fun p hp ↦ two_mul_card_leftDistribFiber_le_card ?_
          intro htop
          have ha₀ : a₀ ∈ leftDistribFiber p.1 p.2 := by
            rw [htop]
            exact AddSubgroup.mem_top a₀
          exact (Finset.mem_filter.mp hp).2
            (isAdditivePair_iff.mpr (isLeftDistribTriple_iff.mp (mem_leftDistribFiber_iff.mp ha₀)))
      _ = B.card * Fintype.card R := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_Bc :
      ∑ p ∈ Bᶜ, 2 * Nat.card (leftDistribFiber p.1 p.2) ≤
        (Fintype.card R ^ 2 - B.card) * (2 * Fintype.card R) := by
    calc
      ∑ p ∈ Bᶜ, 2 * Nat.card (leftDistribFiber p.1 p.2)
        ≤ ∑ p ∈ Bᶜ, 2 * Fintype.card R := by
          refine Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_left 2 ?_
          rw [← Nat.card_eq_fintype_card]
          exact Finite.card_subtype_le fun a ↦ a ∈ leftDistribFiber p.1 p.2
      _ = Bᶜ.card * (2 * Fintype.card R) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card R ^ 2 - B.card) * (2 * Fintype.card R) := by
          rw [Finset.card_compl, Fintype.card_prod, sq]
  -- Step 3: Combine the fiber estimates with `|R| ≤ 4 * B.card`.
  have h2count : 2 * leftDistribCount R + B.card * Fintype.card R ≤ 2 * Fintype.card R ^ 3 := by
    have hmul_sub :
        (Fintype.card R ^ 2 - B.card) * (2 * Fintype.card R) + B.card * (2 * Fintype.card R) =
          Fintype.card R ^ 2 * (2 * Fintype.card R) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hB_le]
    have hpow3 : Fintype.card R ^ 2 * (2 * Fintype.card R) = 2 * Fintype.card R ^ 3 := by ring
    linarith
  have h4B : Fintype.card R ^ 2 ≤ 4 * B.card * Fintype.card R := by
    rw [hB_card]
    calc
      Fintype.card R ^ 2 = Fintype.card R * Fintype.card R := sq (Fintype.card R)
      _ ≤ (4 * nonAdditivePairCount f) * Fintype.card R :=
          Nat.mul_le_mul_right (Fintype.card R) hbd_B
  linarith

/-- Fixed-order distribution degree gap bound: if a finite additive commutative group $R$ with a
right-distributive multiplication is not left-distributive, then
$\mathrm{dd}_L(R) \le 1 - (8 |R|)^{-1}$. -/
theorem leftDistribDegree_le_one_sub_inv_eight_mul_card (hnd : ¬ LeftDistribClass R) :
    leftDistribDegree R ≤ 1 - (8 * (Fintype.card R : ℚ))⁻¹ := by
  have hcard_pos : (0 : ℚ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℚ) < 8 * (Fintype.card R : ℚ) ^ 3 := by positivity
  have hnat :
      (8 : ℚ) * (leftDistribCount R : ℚ) + (Fintype.card R : ℚ) ^ 2 ≤
        8 * (Fintype.card R : ℚ) ^ 3 := by
    exact_mod_cast eight_mul_leftDistribCount_add_card_sq_le hnd
  rw [leftDistribDegree_eq_div_fintypeCard]
  have hrhs :
      1 - (8 * (Fintype.card R : ℚ))⁻¹ =
        (8 * (Fintype.card R : ℚ) ^ 3 - (Fintype.card R : ℚ) ^ 2) /
          (8 * (Fintype.card R : ℚ) ^ 3) := by
    field_simp
  have hlhs :
      (leftDistribCount R : ℚ) / (Fintype.card R : ℚ) ^ 3 =
        (8 * (leftDistribCount R : ℚ)) / (8 * (Fintype.card R : ℚ) ^ 3) := by
    field_simp
  rw [hlhs, hrhs]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  linarith

end FixedOrderUpperBound

section OrderTwoRigidity

variable {R : Type*} [AddGroup R] [Fintype R] [MulZeroClass R] [RightDistribClass R]

/-- Order-$2$ zero-symmetric rigidity: every finite additive group $R$ of cardinality $2$ equipped
with a right-distributive `MulZeroClass` multiplication is automatically left-distributive. -/
theorem leftDistribClass_of_card_eq_two (hcard : Fintype.card R = 2) : LeftDistribClass R := by
  rw [leftDistribClass_iff_forall_isLeftDistribTriple]
  let zeroAdd : R := @Zero.zero R AddZeroClass.toZero
  let zeroMul : R := @Zero.zero R MulZeroClass.toZero
  have haz : ∀ x : R, x + zeroAdd = x := @add_zero R AddMonoid.toAddZeroClass
  have h0_eq : zeroMul = zeroAdd := by
    have h1 : (zeroMul + zeroAdd) * zeroMul = zeroMul * zeroMul + zeroAdd * zeroMul :=
      right_distrib zeroMul zeroAdd zeroMul
    have hzz : zeroMul * zeroMul = zeroMul := mul_zero zeroMul
    have hazm : zeroAdd * zeroMul = zeroMul := mul_zero zeroAdd
    rw [haz zeroMul, hzz, hazm] at h1
    exact add_left_cancel (h1.symm.trans (haz zeroMul).symm)
  have htwo : ∀ x : R, x + x = zeroAdd := fun x ↦ by
    rw [← @two_nsmul R _ x, ← hcard]
    exact @card_nsmul_eq_zero R _ _ x
  intro a b c
  rw [isLeftDistribTriple_iff, ← isAdditivePair_iff (f := fun x : R ↦ a * x)]
  refine isAdditivePair_of_card_eq_two hcard ?_ (fun y ↦ htwo (a * y)) b c
  change a * zeroAdd = zeroAdd
  rw [← h0_eq]
  exact mul_zero a

/-- Every finite additive group $R$ of cardinality $2$ equipped with a right-distributive
`MulZeroClass` multiplication has left distribution degree equal to $1$. -/
theorem leftDistribDegree_eq_one_of_card_eq_two (hcard : Fintype.card R = 2) :
    leftDistribDegree R = 1 :=
  leftDistribDegree_eq_one_iff.mpr (leftDistribClass_of_card_eq_two hcard)

end OrderTwoRigidity

namespace ClayNearRing

section OrderTwoConstOne

/-- On $\mathbb{Z}/2\mathbb{Z}$, the constant-$1$ Clay coupling near-ring
`ClayNearRing (Function.const (ZMod 2) 1)` (which violates right zero-absorption) is not
left-distributive. -/
theorem not_leftDistribClass_zmod_two_const_one :
    ¬ LeftDistribClass (ClayNearRing (Function.const (ZMod 2) (1 : ZMod 2))) := by
  rw [leftDistribClass_iff_map_add]
  intro h
  exact absurd (h 0 0) (by decide)

/-- The constant-$1$ Clay coupling near-ring on $\mathbb{Z}/2\mathbb{Z}$ has exactly $4$
left-distributive triples. -/
theorem leftDistribCount_zmod_two_const_one :
    leftDistribCount (ClayNearRing (Function.const (ZMod 2) (1 : ZMod 2))) = 4 := by
  rw [leftDistribCount_zmod]
  decide

/-- The constant-$1$ Clay coupling near-ring on $\mathbb{Z}/2\mathbb{Z}$ has left distribution
degree equal to $1 / 2$. -/
theorem leftDistribDegree_zmod_two_const_one :
    leftDistribDegree (ClayNearRing (Function.const (ZMod 2) (1 : ZMod 2))) = 1 / 2 := by
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_zmod_two_const_one,
    card_eq, ZMod.card 2]
  norm_num

end OrderTwoConstOne

section CyclicNearRingFamily

/-- Explicit Clay coupling map $f_k : \mathbb{Z}/(4k)\mathbb{Z} \to \mathbb{Z}/(4k)\mathbb{Z}$
sending $\overline{1}$ to $\overline{2k}$ and every $x \neq \overline{1}$ to $\overline{0}$. -/
@[expose]
def zmodFourMulClayMap (k : ℕ) (x : ZMod (4 * k)) : ZMod (4 * k) :=
  if x = 1 then ((2 * k : ℕ) : ZMod (4 * k)) else 0

/-- Definitional equality for `zmodFourMulClayMap`. -/
lemma zmodFourMulClayMap_def (k : ℕ) (x : ZMod (4 * k)) :
    zmodFourMulClayMap k x = if x = 1 then ((2 * k : ℕ) : ZMod (4 * k)) else 0 :=
  rfl

/-- `zmodFourMulClayMap k` maps $\overline{1}$ to $\overline{2k}$. -/
@[simp, grind =]
lemma zmodFourMulClayMap_one (k : ℕ) :
    zmodFourMulClayMap k 1 = ((2 * k : ℕ) : ZMod (4 * k)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `zmodFourMulClayMap k` vanishes at every residue $x \neq \overline{1}$. -/
lemma zmodFourMulClayMap_of_ne_one {k : ℕ} {x : ZMod (4 * k)} (hx : x ≠ 1) :
    zmodFourMulClayMap k x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma neZero_four_mul (k : ℕ) [NeZero k] : NeZero (4 * k) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩

private lemma natCast_ne_of_lt (k a b : ℕ) (ha : a < 4 * k) (hb : b < 4 * k) (hne : a ≠ b) :
    (a : ZMod (4 * k)) ≠ b := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hne hv

private lemma one_ne_zero_zmod_four_mul (k : ℕ) [NeZero k] :
    (1 : ZMod (4 * k)) ≠ 0 := by
  have hk := NeZero.pos k
  simpa only [Nat.cast_one, Nat.cast_zero] using
    natCast_ne_of_lt k 1 0 (by omega) (by omega) (by decide)

/-- For $k \neq 0$, `zmodFourMulClayMap k` preserves zero, so
`ClayNearRing (zmodFourMulClayMap k)` is zero-symmetric. -/
@[simp, grind =]
lemma zmodFourMulClayMap_zero (k : ℕ) [NeZero k] :
    zmodFourMulClayMap k 0 = 0 :=
  zmodFourMulClayMap_of_ne_one (one_ne_zero_zmod_four_mul k).symm

private lemma two_mul_natCast_ne_zero_zmod_four_mul (k : ℕ) [NeZero k] :
    ((2 * k : ℕ) : ZMod (4 * k)) ≠ 0 := by
  have hk := NeZero.pos k
  simpa only [Nat.cast_zero] using
    natCast_ne_of_lt k (2 * k) 0 (by omega) (by omega) (by omega)

private lemma two_mul_natCast_add_self_zmod_four_mul (k : ℕ) :
    ((2 * k : ℕ) : ZMod (4 * k)) + ((2 * k : ℕ) : ZMod (4 * k)) = 0 := by
  rw [← Nat.cast_add, show 2 * k + 2 * k = 4 * k by omega, ZMod.natCast_self]

private lemma neg_two_mul_natCast_zmod_four_mul (k : ℕ) :
    -((2 * k : ℕ) : ZMod (4 * k)) = ((2 * k : ℕ) : ZMod (4 * k)) :=
  neg_eq_iff_add_eq_zero.mpr (two_mul_natCast_add_self_zmod_four_mul k)

private lemma two_ne_one_zmod_four_mul (k : ℕ) [NeZero k] :
    (2 : ZMod (4 * k)) ≠ 1 := by
  have hk := NeZero.pos k
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    natCast_ne_of_lt k 2 1 (by omega) (by omega) (by decide)

/-- For every $k \in \mathbb{N}$, `zmodFourMulClayMap k` satisfies Clay's coupling equation,
making `ClayNearRing (zmodFourMulClayMap k)` an associative right near-ring. -/
scoped instance instIsClayMapZmodFourMulClayMap (k : ℕ) :
    IsClayMap (zmodFourMulClayMap k) where
  mul_apply_eq b c := by
    have hdvd : 2 ∣ 4 * k := ⟨2 * k, by ring⟩
    let φ : ZMod (4 * k) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
    have hφ2k : φ ((2 * k : ℕ) : ZMod (4 * k)) = 0 := by
      rw [map_natCast]
      have h2 : ((2 * k : ℕ) : ZMod 2) = (2 : ZMod 2) * k := by push_cast; rfl
      rw [h2, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have hmul_ne_one : b * zmodFourMulClayMap k c ≠ 1 := by
      intro h1
      have hmap := congrArg φ h1
      rw [map_mul, map_one] at hmap
      by_cases hc : c = 1
      · rw [hc, zmodFourMulClayMap_one, hφ2k, mul_zero] at hmap
        exact absurd hmap (by decide)
      · rw [zmodFourMulClayMap_of_ne_one hc, map_zero, mul_zero] at hmap
        exact absurd hmap (by decide)
    rw [zmodFourMulClayMap_of_ne_one hmul_ne_one]
    by_cases hb : b = 1
    · by_cases hc : c = 1
      · rw [hb, hc, zmodFourMulClayMap_one, ← Nat.cast_mul,
          show (2 * k) * (2 * k) = (4 * k) * k by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · rw [zmodFourMulClayMap_of_ne_one hc, mul_zero]
    · rw [zmodFourMulClayMap_of_ne_one hb, zero_mul]

/-- For every nonzero $k \in \mathbb{N}$, the cyclic Clay near-ring
`ClayNearRing (zmodFourMulClayMap k)` is not left-distributive. -/
theorem not_leftDistribClass_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    ¬ LeftDistribClass (ClayNearRing (zmodFourMulClayMap k)) := by
  rw [leftDistribClass_iff_map_add]
  intro h
  have hk := NeZero.pos k
  have h12 := h 1 2
  have h2_ne_1 : (2 : ZMod (4 * k)) ≠ 1 := two_ne_one_zmod_four_mul k
  have h3_ne_1 : (1 : ZMod (4 * k)) + 2 ≠ 1 := by
    rw [show (1 : ZMod (4 * k)) + 2 = ((3 : ℕ) : ZMod (4 * k)) from by norm_num]
    simpa only [Nat.cast_one] using
      natCast_ne_of_lt k 3 1 (by omega) (by omega) (by decide)
  rw [zmodFourMulClayMap_of_ne_one h3_ne_1, zmodFourMulClayMap_one,
    zmodFourMulClayMap_of_ne_one h2_ne_1, add_zero] at h12
  exact two_mul_natCast_ne_zero_zmod_four_mul k h12.symm

/-- For every nonzero $k \in \mathbb{N}$, the canonical residue of $\overline{2k}$ in
$\mathbb{Z}/(4k)\mathbb{Z}$ equals $2k$. -/
theorem val_two_mul_zmodFourMul (k : ℕ) [NeZero k] :
    (((2 * k : ℕ) : ZMod (4 * k))).val = 2 * k :=
  ZMod.val_natCast_of_lt (by have := NeZero.pos k; omega)

/-- For every nonzero $k \in \mathbb{N}$, the canonical residue of $\overline{2k}$ in
$\mathbb{Z}/(4k)\mathbb{Z}$ has greatest common divisor $2k$ with $4k$. -/
theorem gcd_val_two_mul_zmodFourMul (k : ℕ) [NeZero k] :
    Nat.gcd (((2 * k : ℕ) : ZMod (4 * k))).val (4 * k) = 2 * k := by
  rw [val_two_mul_zmodFourMul]
  exact Nat.gcd_eq_left ⟨2, by ring⟩

/-- For every $k \in \mathbb{N}$ and $b, c \in \mathbb{Z}/(4k)\mathbb{Z}$, the additive defect
$f_k(b + c) - (f_k(b) + f_k(c))$ of `zmodFourMulClayMap k` equals either $\overline{0}$ or
$\overline{2k}$. -/
theorem defect_zmodFourMulClayMap_eq_zero_or_two_mul (k : ℕ) (b c : ZMod (4 * k)) :
    zmodFourMulClayMap k (b + c) - (zmodFourMulClayMap k b + zmodFourMulClayMap k c) = 0 ∨
      zmodFourMulClayMap k (b + c) - (zmodFourMulClayMap k b + zmodFourMulClayMap k c) =
        ((2 * k : ℕ) : ZMod (4 * k)) := by
  have hval : ∀ x : ZMod (4 * k),
      zmodFourMulClayMap k x = 0 ∨ zmodFourMulClayMap k x = ((2 * k : ℕ) : ZMod (4 * k)) := by
    intro x
    by_cases hx : x = 1
    · exact Or.inr (by rw [hx, zmodFourMulClayMap_one])
    · exact Or.inl (zmodFourMulClayMap_of_ne_one hx)
  rcases hval (b + c) with hbc | hbc <;>
    rcases hval b with hb | hb <;>
    rcases hval c with hc | hc
  · left; rw [hbc, hb, hc, add_zero, sub_self]
  · right; rw [hbc, hb, hc, zero_add, zero_sub, neg_two_mul_natCast_zmod_four_mul]
  · right; rw [hbc, hb, hc, add_zero, zero_sub, neg_two_mul_natCast_zmod_four_mul]
  · left; rw [hbc, hb, hc, two_mul_natCast_add_self_zmod_four_mul, sub_self]
  · right; rw [hbc, hb, hc, add_zero, sub_zero]
  · left; rw [hbc, hb, hc, zero_add, sub_self]
  · left; rw [hbc, hb, hc, add_zero, sub_self]
  · right; rw [hbc, hb, hc, two_mul_natCast_add_self_zmod_four_mul, sub_zero]

/-- For every $k \in \mathbb{N}$, if $(b, c) \in (\mathbb{Z}/(4k)\mathbb{Z})^2$ has nonzero
additive defect under `zmodFourMulClayMap k`, that defect equals $\overline{2k}$. -/
theorem defect_zmodFourMulClayMap_eq_two_mul_of_ne_zero {k : ℕ} {b c : ZMod (4 * k)}
    (hne : zmodFourMulClayMap k (b + c) - (zmodFourMulClayMap k b + zmodFourMulClayMap k c) ≠ 0) :
    zmodFourMulClayMap k (b + c) - (zmodFourMulClayMap k b + zmodFourMulClayMap k c) =
      ((2 * k : ℕ) : ZMod (4 * k)) :=
  (defect_zmodFourMulClayMap_eq_zero_or_two_mul k b c).resolve_left hne

private lemma defect_zmodFourMulClayMap_ne_zero_iff (k : ℕ) [NeZero k] (b c : ZMod (4 * k)) :
    zmodFourMulClayMap k (b + c) - (zmodFourMulClayMap k b + zmodFourMulClayMap k c) ≠ 0 ↔
      (b = 1 ∧ c ≠ 0 ∧ c ≠ 1) ∨
        (c = 1 ∧ b ≠ 0 ∧ b ≠ 1) ∨
        (b ≠ 0 ∧ b ≠ 1 ∧ b + c = 1) := by
  have h2k_ne : ((2 * k : ℕ) : ZMod (4 * k)) ≠ 0 := two_mul_natCast_ne_zero_zmod_four_mul k
  have h21 : (2 : ZMod (4 * k)) ≠ 1 := two_ne_one_zmod_four_mul k
  by_cases hb : b = 1
  · subst hb
    by_cases hc : c = 1
    · subst hc
      have h11 : (1 : ZMod (4 * k)) + 1 = 2 := by ring
      rw [h11, zmodFourMulClayMap_of_ne_one h21, zmodFourMulClayMap_one,
        two_mul_natCast_add_self_zmod_four_mul, sub_self]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, or_self]
    · rw [zmodFourMulClayMap_one, zmodFourMulClayMap_of_ne_one hc, add_zero]
      by_cases hc0 : c = 0
      · subst hc0
        rw [add_zero, zmodFourMulClayMap_one, sub_self]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, or_self]
      · have h1c : (1 : ZMod (4 * k)) + c ≠ 1 := fun heq ↦
          hc0 (add_left_cancel (heq.trans (add_zero 1).symm))
        rw [zmodFourMulClayMap_of_ne_one h1c, zero_sub, neg_two_mul_natCast_zmod_four_mul]
        exact iff_of_true h2k_ne (Or.inl ⟨rfl, hc0, hc⟩)
  · by_cases hc : c = 1
    · subst hc
      rw [zmodFourMulClayMap_of_ne_one hb, zmodFourMulClayMap_one, zero_add]
      by_cases hb0 : b = 0
      · subst hb0
        rw [zero_add, zmodFourMulClayMap_one, sub_self]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, or_self]
      · have hb1 : b + (1 : ZMod (4 * k)) ≠ 1 := fun heq ↦
          hb0 (add_right_cancel (heq.trans (zero_add 1).symm))
        rw [zmodFourMulClayMap_of_ne_one hb1, zero_sub, neg_two_mul_natCast_zmod_four_mul]
        exact iff_of_true h2k_ne (Or.inr (Or.inl ⟨rfl, hb0, hb⟩))
    · rw [zmodFourMulClayMap_of_ne_one hb, zmodFourMulClayMap_of_ne_one hc, add_zero, sub_zero]
      by_cases hbc : b + c = 1
      · have hb0 : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_add] at hbc
          exact hc hbc
        have hdef : zmodFourMulClayMap k (b + c) = ((2 * k : ℕ) : ZMod (4 * k)) := by
          rw [hbc, zmodFourMulClayMap_one]
        rw [hdef]
        exact iff_of_true h2k_ne (Or.inr (Or.inr ⟨hb0, hb, hbc⟩))
      · rw [zmodFourMulClayMap_of_ne_one hbc]
        constructor
        · intro h
          exact absurd rfl h
        · intro hdisj
          rcases hdisj with h1 | h2 | h3
          · exact absurd h1.1 hb
          · exact absurd h2.1 hc
          · exact absurd h3.2.2 hbc

private lemma card_defective_pairs_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    (Finset.univ.filter fun p : ZMod (4 * k) × ZMod (4 * k) ↦
      zmodFourMulClayMap k (p.1 + p.2) -
        (zmodFourMulClayMap k p.1 + zmodFourMulClayMap k p.2) ≠ 0).card = 12 * k - 6 := by
  have hk := NeZero.pos k
  have : NeZero (4 * k) := neZero_four_mul k
  have h10 : (1 : ZMod (4 * k)) ≠ 0 := one_ne_zero_zmod_four_mul k
  -- Step 1: Parameterize the excluded residues `U = (ZMod (4 * k)) \ {0, 1}` of size `4 * k - 2`.
  let U : Finset (ZMod (4 * k)) := (Finset.univ.erase 0).erase 1
  have hU_mem : ∀ x : ZMod (4 * k), x ∈ U ↔ x ≠ 0 ∧ x ≠ 1 := fun x ↦ by
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm
  have hU_card : U.card = 4 * k - 2 := by
    have h1_mem : (1 : ZMod (4 * k)) ∈ (Finset.univ : Finset (ZMod (4 * k))).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
    have h0_mem : (0 : ZMod (4 * k)) ∈ (Finset.univ : Finset (ZMod (4 * k))) := Finset.mem_univ 0
    rw [Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem h0_mem,
      Finset.card_univ, ZMod.card]
    omega
  -- Step 2: Partition defective pairs into three disjoint injective images of `U`.
  let S₁ : Finset (ZMod (4 * k) × ZMod (4 * k)) := U.image fun c ↦ (1, c)
  let S₂ : Finset (ZMod (4 * k) × ZMod (4 * k)) := U.image fun b ↦ (b, 1)
  let S₃ : Finset (ZMod (4 * k) × ZMod (4 * k)) := U.image fun b ↦ (b, 1 - b)
  have hS₁_card : S₁.card = 4 * k - 2 := by
    rw [Finset.card_image_of_injective U (fun _ _ h ↦ (Prod.mk.inj h).2), hU_card]
  have hS₂_card : S₂.card = 4 * k - 2 := by
    rw [Finset.card_image_of_injective U (fun _ _ h ↦ (Prod.mk.inj h).1), hU_card]
  have hS₃_card : S₃.card = 4 * k - 2 := by
    rw [Finset.card_image_of_injective U (fun _ _ h ↦ (Prod.mk.inj h).1), hU_card]
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨c, hcU, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact ((hU_mem c).mp hcU).2 (Prod.mk.inj heq).2.symm
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    rcases Finset.mem_image.mp hp3 with ⟨b, hbU, rfl⟩
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨_, _, heq⟩
      exact ((hU_mem b).mp hbU).2 (Prod.mk.inj heq).1.symm
    · rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      have hsub : (1 : ZMod (4 * k)) - b = 1 := (Prod.mk.inj heq).2.symm
      have hb0 : b = 0 := by
        have h := congrArg (1 - ·) hsub
        simpa only [sub_sub_cancel, sub_self] using h
      exact ((hU_mem b).mp hbU).1 hb0
  -- Step 3: Identify the filtered defective pairs with `S₁ ∪ S₂ ∪ S₃` and sum cardinalities.
  have hfilter_eq :
      (Finset.univ.filter fun p : ZMod (4 * k) × ZMod (4 * k) ↦
        zmodFourMulClayMap k (p.1 + p.2) -
          (zmodFourMulClayMap k p.1 + zmodFourMulClayMap k p.2) ≠ 0) = S₁ ∪ S₂ ∪ S₃ := by
    ext ⟨b, c⟩
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ (b, c)),
      defect_zmodFourMulClayMap_ne_zero_iff]
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_image, hU_mem, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, hc0, hc1⟩ | ⟨rfl, hb0, hb1⟩ | ⟨hb0, hb1, hbc⟩)
      · exact Or.inl (Or.inl ⟨c, ⟨hc0, hc1⟩, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨b, ⟨hb0, hb1⟩, rfl, rfl⟩)
      · refine Or.inr ⟨b, ⟨hb0, hb1⟩, rfl, ?_⟩
        rw [← hbc, add_sub_cancel_left]
    · rintro ((⟨c', ⟨hc0, hc1⟩, hb1, rfl⟩ | ⟨b', ⟨hb0, hb1⟩, rfl, hc1⟩) |
          ⟨b', ⟨hb0, hb1⟩, rfl, hc_eq⟩)
      · exact Or.inl ⟨hb1.symm, hc0, hc1⟩
      · exact Or.inr (Or.inl ⟨hc1.symm, hb0, hb1⟩)
      · refine Or.inr (Or.inr ⟨hb0, hb1, ?_⟩)
        rw [← hc_eq, add_sub_cancel]
  rw [hfilter_eq, Finset.card_union_of_disjoint hdisj12_3,
    Finset.card_union_of_disjoint hdisj12, hS₁_card, hS₂_card, hS₃_card]
  omega

/-- For every nonzero $k \in \mathbb{N}$, exactly $12k - 6$ ordered pairs
$(b, c) \in (\mathbb{Z}/(4k)\mathbb{Z})^2$ have nonzero additive defect
$f_k(b + c) - (f_k(b) + f_k(c))$ under `zmodFourMulClayMap k`. -/
theorem card_nonzero_defect_pairs_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    Nat.card {p : ZMod (4 * k) × ZMod (4 * k) //
      zmodFourMulClayMap k (p.1 + p.2) -
        (zmodFourMulClayMap k p.1 + zmodFourMulClayMap k p.2) ≠ 0} = 12 * k - 6 := by
  have : NeZero (4 * k) := neZero_four_mul k
  rw [Nat.subtype_card (Finset.univ.filter fun p : ZMod (4 * k) × ZMod (4 * k) ↦
    zmodFourMulClayMap k (p.1 + p.2) -
      (zmodFourMulClayMap k p.1 + zmodFourMulClayMap k p.2) ≠ 0) fun p ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))]
  exact card_defective_pairs_zmodFourMulClayMap k

/-- For every nonzero $k \in \mathbb{N}$, the Clay coupling map `zmodFourMulClayMap k` on
$\mathbb{Z}/(4k)\mathbb{Z}$ has `nonAdditivePairCount` equal to $12k - 6$. -/
theorem nonAdditivePairCount_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    nonAdditivePairCount (zmodFourMulClayMap k) = 12 * k - 6 := by
  rw [nonAdditivePairCount_def, ← card_nonzero_defect_pairs_zmodFourMulClayMap k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [isAdditivePair_iff, sub_ne_zero])

/-- For every nonzero $k \in \mathbb{N}$, the cyclic Clay near-ring
`ClayNearRing (zmodFourMulClayMap k)` has exactly $64 k^3 - 24 k^2 + 12 k$ left-distributive
triples. -/
theorem leftDistribCount_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    leftDistribCount (ClayNearRing (zmodFourMulClayMap k)) =
      64 * k ^ 3 - 24 * k ^ 2 + 12 * k := by
  have hk := NeZero.pos k
  have : NeZero (4 * k) := neZero_four_mul k
  -- Step 1: Express `leftDistribCount` via the modular Clay GCD formula and split across
  -- nonzero-defect pairs `D` and zero-defect pairs `Dᶜ`.
  rw [leftDistribCount_zmod]
  let D : Finset (ZMod (4 * k) × ZMod (4 * k)) :=
    Finset.univ.filter fun q ↦
      zmodFourMulClayMap k (q.1 + q.2) -
        (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2) ≠ 0
  have hD_card : D.card = 12 * k - 6 := card_defective_pairs_zmodFourMulClayMap k
  have hDc_card : Dᶜ.card = 16 * k ^ 2 - (12 * k - 6) := by
    rw [Finset.card_compl, Fintype.card_prod, ZMod.card, hD_card]
    ring_nf
  -- Step 2: Evaluate each GCD fiber summand on `D` (`2 * k`) and on `Dᶜ` (`4 * k`).
  have hsum_D :
      ∑ q ∈ D, Nat.gcd (zmodFourMulClayMap k (q.1 + q.2) -
          (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2)).val (4 * k) =
        (12 * k - 6) * (2 * k) := by
    calc
      ∑ q ∈ D, Nat.gcd (zmodFourMulClayMap k (q.1 + q.2) -
          (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2)).val (4 * k)
        = ∑ _q ∈ D, 2 * k := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [defect_zmodFourMulClayMap_eq_two_mul_of_ne_zero (Finset.mem_filter.mp hq).2,
            gcd_val_two_mul_zmodFourMul]
      _ = D.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (12 * k - 6) * (2 * k) := by rw [hD_card]
  have hsum_Dc :
      ∑ q ∈ Dᶜ, Nat.gcd (zmodFourMulClayMap k (q.1 + q.2) -
          (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2)).val (4 * k) =
        (16 * k ^ 2 - (12 * k - 6)) * (4 * k) := by
    calc
      ∑ q ∈ Dᶜ, Nat.gcd (zmodFourMulClayMap k (q.1 + q.2) -
          (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2)).val (4 * k)
        = ∑ _q ∈ Dᶜ, 4 * k := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have h0 : zmodFourMulClayMap k (q.1 + q.2) -
              (zmodFourMulClayMap k q.1 + zmodFourMulClayMap k q.2) = 0 := by
            simpa only [D, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_not] using hq
          rw [h0, ZMod.val_zero, Nat.gcd_zero_left]
      _ = Dᶜ.card * (4 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (16 * k ^ 2 - (12 * k - 6)) * (4 * k) := by rw [hDc_card]
  -- Step 3: Combine both regions via `zify` and `ring`.
  rw [← Finset.sum_add_sum_compl D, hsum_D, hsum_Dc]
  have hk6 : 6 ≤ 12 * k := by omega
  have hle1 : 12 * k - 6 ≤ 16 * k ^ 2 := (Nat.sub_le (12 * k) 6).trans (by nlinarith)
  have hle2 : 24 * k ^ 2 ≤ 64 * k ^ 3 := by nlinarith
  zify [hk6, hle1, hle2]
  ring

/-- For every nonzero $k \in \mathbb{N}$, the left distribution degree of the cyclic Clay near-ring
`ClayNearRing (zmodFourMulClayMap k)` equals $1 - (6k - 3) / (16k^2)$. -/
theorem leftDistribDegree_zmodFourMulClayMap (k : ℕ) [NeZero k] :
    leftDistribDegree (ClayNearRing (zmodFourMulClayMap k)) =
      1 - (6 * (k : ℚ) - 3) / (16 * (k : ℚ) ^ 2) := by
  have hk := NeZero.pos k
  have : NeZero (4 * k) := neZero_four_mul k
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hle2 : 24 * k ^ 2 ≤ 64 * k ^ 3 := by nlinarith
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_zmodFourMulClayMap,
    card_eq, ZMod.card]
  push_cast [hle2]
  field_simp
  ring

/-- At $k = 1$, the order-$4$ cyclic Clay near-ring `ClayNearRing (zmodFourMulClayMap 1)` has left
distribution degree $13 / 16$. -/
theorem leftDistribDegree_zmodFourMulClayMap_one :
    leftDistribDegree (ClayNearRing (zmodFourMulClayMap 1)) = 13 / 16 := by
  rw [leftDistribDegree_zmodFourMulClayMap 1]
  norm_num

/-- Asymptotic density of left distribution degrees near $1$: for every rational $\varepsilon > 0$,
there exists a nonzero natural number $k$ such that the finite cyclic associative zero-symmetric
Clay near-ring `ClayNearRing (zmodFourMulClayMap k)` is not left-distributive and satisfies
$1 - \varepsilon < \mathrm{dd}_L((\mathbb{Z}/(4k)\mathbb{Z})_{f_k}) < 1$. -/
theorem exists_cyclic_clayNearRing_leftDistribDegree_gt {ε : ℚ} (hε : 0 < ε) :
    ∃ (k : ℕ), NeZero k ∧
      ¬ LeftDistribClass (ClayNearRing (zmodFourMulClayMap k)) ∧
      1 - ε < leftDistribDegree (ClayNearRing (zmodFourMulClayMap k)) ∧
      leftDistribDegree (ClayNearRing (zmodFourMulClayMap k)) < 1 := by
  let k : ℕ := ε.den
  have hk_inst : NeZero k := ⟨ε.den_nz⟩
  refine ⟨k, hk_inst, not_leftDistribClass_zmodFourMulClayMap k, ?_, ?_⟩
  · rw [leftDistribDegree_zmodFourMulClayMap k]
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr ε.pos
    have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε
    have hnum_ge : (1 : ℚ) ≤ ε.num := by exact_mod_cast hnum_pos
    have hε_eq : ε = (ε.num : ℚ) / (k : ℚ) := (Rat.num_div_den ε).symm
    have hfrac_lt : (6 * (k : ℚ) - 3) / (16 * (k : ℚ) ^ 2) < (1 : ℚ) / (k : ℚ) := by
      rw [div_lt_div_iff₀ (by positivity) hk_pos]
      nlinarith
    have hinv_le : (1 : ℚ) / (k : ℚ) ≤ ε := by
      rw [hε_eq]
      exact div_le_div_of_nonneg_right hnum_ge hk_pos.le
    linarith
  · exact leftDistribDegree_lt_one_iff.mpr (not_leftDistribClass_zmodFourMulClayMap k)

end CyclicNearRingFamily

end ClayNearRing

end PaperLib.DistribDegree
