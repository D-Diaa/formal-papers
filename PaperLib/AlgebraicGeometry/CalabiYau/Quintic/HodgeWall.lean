module

public import TauCeti.Geometry.Hodge.Dimension

/-!
# Strict Calabi–Yau Threefold Hodge Diamonds, Quintic Mirrors, and Wall's Intersection Calculus

This module develops the Hodge-theoretic and arithmetic intersection-theoretic infrastructure for
strict Calabi–Yau threefolds and smooth quintic/mirror quintic threefolds:

1. **Strict Calabi–Yau threefold Hodge diamonds, mirror exchange, and weight-`3` Hodge types**:
   for Hodge parameters `h11, h21 : ℕ`, we define `calabiYauThreefoldHodgeDiamond`, prove Hodge
   conjugation, Serre duality, and `90°` mirror rotation, package `calabiYauWeightThreeNumbers` as
   `calabiYauWeightThreeHodgeType` of total dimension `2 + 2 * h21`, compute all Betti numbers
   `b_0, …, b_6` with Poincaré duality, prove `χ_𝒪 = 0` alongside
   `e = 2 * ((h11 : ℤ) - (h21 : ℤ))`, mirror negation, and rigid nonnegativity, and record the
   Hodge invariants of `quinticHodgeDiamond` and `mirrorQuinticHodgeDiamond`.
2. **Wall's Calabi–Yau intersection calculus**:
   on canonical Mathlib linear maps `C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ` and `c2 : L →ₗ[ℤ] ℤ` over an
   additive commutative group `L`, we define `IsWallCalabiYauIntersection`, `calabiYauCubicForm`,
   and `calabiYauRiemannRochEuler`, prove six-fold polarization, `2 ∣ c2 x`, oddness, and unique
   integer liftability, and exhibit nontrivial positive and negative witnesses on `ℤ`.

## Main declarations

- `AlgebraicGeometry.calabiYauThreefoldHodgeDiamond`,
  `AlgebraicGeometry.calabiYauThreefoldHodgeDiamond_symm`,
  `AlgebraicGeometry.calabiYauThreefoldHodgeDiamond_serre_duality`,
  `AlgebraicGeometry.calabiYauThreefoldHodgeDiamond_mirror`,
  `AlgebraicGeometry.calabiYauWeightThreeNumbers`,
  `AlgebraicGeometry.calabiYauWeightThreeHodgeType`,
  `AlgebraicGeometry.isEffective_calabiYauWeightThreeHodgeType_apply`,
  `AlgebraicGeometry.finsum_calabiYauWeightThreeNumbers`,
  `AlgebraicGeometry.calabiYauThreefoldBetti`,
  `AlgebraicGeometry.calabiYauHolomorphicEulerChar`,
  `AlgebraicGeometry.calabiYauTopologicalEulerChar`,
  `AlgebraicGeometry.quinticHodgeDiamond`,
  `AlgebraicGeometry.mirrorQuinticHodgeDiamond`.
- `AlgebraicGeometry.IsWallCalabiYauIntersection`,
  `AlgebraicGeometry.calabiYauCubicForm`,
  `AlgebraicGeometry.calabiYauRiemannRochEuler`,
  `AlgebraicGeometry.six_mul_eq_calabiYauCubicForm_polarization`,
  `AlgebraicGeometry.IsWallCalabiYauIntersection.two_dvd_c2`,
  `AlgebraicGeometry.IsWallCalabiYauIntersection.existsUnique_int_eq_calabiYauRiemannRochEuler`,
  `AlgebraicGeometry.quinticTripleForm`,
  `AlgebraicGeometry.quinticSecondChern`,
  `AlgebraicGeometry.isWallCalabiYauIntersection_quintic`,
  `AlgebraicGeometry.unitTripleForm`,
  `AlgebraicGeometry.not_isWallCalabiYauIntersection_unit`.
-/

@[expose] public section

namespace AlgebraicGeometry

section CalabiYauThreefoldHodgeDiamond

/-- The strict Calabi–Yau threefold Hodge diamond `h_{CY}(h11, h21; p, q)` (`h11, h21 : ℕ`,
`p, q : ℤ`), equal to `1` on `{(0, 0), (3, 0), (0, 3), (3, 3)}`, `h11` on `{(1, 1), (2, 2)}`,
`h21` on `{(2, 1), (1, 2)}`, and `0` otherwise. -/
def calabiYauThreefoldHodgeDiamond (h11 h21 : ℕ) (p q : ℤ) : ℕ :=
  if (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 0) ∨ (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 3) then 1
  else if (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 2) then h11
  else if (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) then h21
  else 0

/-- Definitional unfolding of `calabiYauThreefoldHodgeDiamond h11 h21 p q`. -/
theorem calabiYauThreefoldHodgeDiamond_def (h11 h21 : ℕ) (p q : ℤ) :
    calabiYauThreefoldHodgeDiamond h11 h21 p q =
      if (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 0) ∨ (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 3) then 1
      else if (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 2) then h11
      else if (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) then h21
      else 0 := rfl

/-- Evaluation `h^{0,0} = 1` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_zero_zero (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 0 0 = 1 := rfl

/-- Evaluation `h^{3,0} = 1` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_three_zero (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 3 0 = 1 := rfl

/-- Evaluation `h^{0,3} = 1` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_zero_three (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 0 3 = 1 := rfl

/-- Evaluation `h^{3,3} = 1` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_three_three (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 3 3 = 1 := rfl

/-- Evaluation `h^{1,1} = h11` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_one_one (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 1 1 = h11 := rfl

/-- Evaluation `h^{2,2} = h11` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_two_two (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 2 2 = h11 := rfl

/-- Evaluation `h^{2,1} = h21` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_two_one (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 2 1 = h21 := rfl

/-- Evaluation `h^{1,2} = h21` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_one_two (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 1 2 = h21 := rfl

/-- Evaluation `h^{1,0} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_one_zero (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 1 0 = 0 := rfl

/-- Evaluation `h^{0,1} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_zero_one (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 0 1 = 0 := rfl

/-- Evaluation `h^{2,0} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_two_zero (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 2 0 = 0 := rfl

/-- Evaluation `h^{0,2} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_zero_two (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 0 2 = 0 := rfl

/-- Evaluation `h^{3,1} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_three_one (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 3 1 = 0 := rfl

/-- Evaluation `h^{1,3} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_one_three (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 1 3 = 0 := rfl

/-- Evaluation `h^{3,2} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_three_two (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 3 2 = 0 := rfl

/-- Evaluation `h^{2,3} = 0` of the strict Calabi–Yau threefold Hodge diamond. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_two_three (h11 h21 : ℕ) :
    calabiYauThreefoldHodgeDiamond h11 h21 2 3 = 0 := rfl

/-- Vanishing of `calabiYauThreefoldHodgeDiamond h11 h21 p q` whenever `q < 0`. -/
theorem calabiYauThreefoldHodgeDiamond_eq_zero_of_lt_zero_right (h11 h21 : ℕ) {p q : ℤ}
    (hq : q < 0) : calabiYauThreefoldHodgeDiamond h11 h21 p q = 0 := by
  rw [calabiYauThreefoldHodgeDiamond_def]; split_ifs <;> omega

/-- Vanishing of `calabiYauThreefoldHodgeDiamond h11 h21 p q` whenever `3 < q`. -/
theorem calabiYauThreefoldHodgeDiamond_eq_zero_of_gt_three_right (h11 h21 : ℕ) {p q : ℤ}
    (hq : 3 < q) : calabiYauThreefoldHodgeDiamond h11 h21 p q = 0 := by
  rw [calabiYauThreefoldHodgeDiamond_def]; split_ifs <;> omega

/-- **Hodge conjugation symmetry** `h_{CY}(h11, h21; p, q) = h_{CY}(h11, h21; q, p)`. -/
theorem calabiYauThreefoldHodgeDiamond_symm (h11 h21 : ℕ) (p q : ℤ) :
    calabiYauThreefoldHodgeDiamond h11 h21 p q = calabiYauThreefoldHodgeDiamond h11 h21 q p := by
  rw [calabiYauThreefoldHodgeDiamond_def, calabiYauThreefoldHodgeDiamond_def]; split_ifs <;> omega

/-- **Trivial-canonical Serre duality**
`h_{CY}(h11, h21; p, q) = h_{CY}(h11, h21; 3 - p, 3 - q)`. -/
theorem calabiYauThreefoldHodgeDiamond_serre_duality (h11 h21 : ℕ) (p q : ℤ) :
    calabiYauThreefoldHodgeDiamond h11 h21 p q =
      calabiYauThreefoldHodgeDiamond h11 h21 (3 - p) (3 - q) := by
  rw [calabiYauThreefoldHodgeDiamond_def, calabiYauThreefoldHodgeDiamond_def]; split_ifs <;> omega

/-- **`90°` mirror rotation** `h_{CY}(h21, h11; p, q) = h_{CY}(h11, h21; 3 - p, q)` exchanging
Kähler and complex-structure Hodge parameters. -/
theorem calabiYauThreefoldHodgeDiamond_mirror (h11 h21 : ℕ) (p q : ℤ) :
    calabiYauThreefoldHodgeDiamond h21 h11 p q =
      calabiYauThreefoldHodgeDiamond h11 h21 (3 - p) q := by
  rw [calabiYauThreefoldHodgeDiamond_def, calabiYauThreefoldHodgeDiamond_def]; split_ifs <;> omega

/-- The weight-`3` Hodge number function `h^{(3)}_{CY}(h21; p)` (`p : ℤ`) of `H³(X, ℂ)` on a
strict Calabi–Yau threefold: `1` at `p = 0, 3`, `h21` at `p = 1, 2`, and `0` outside `[0, 3]`. -/
def calabiYauWeightThreeNumbers (h21 : ℕ) (p : ℤ) : ℕ :=
  if p = 0 then 1 else if p = 1 then h21 else if p = 2 then h21 else if p = 3 then 1 else 0

/-- Definitional unfolding of `calabiYauWeightThreeNumbers h21 p`. -/
theorem calabiYauWeightThreeNumbers_def (h21 : ℕ) (p : ℤ) :
    calabiYauWeightThreeNumbers h21 p =
      if p = 0 then 1 else if p = 1 then h21 else if p = 2 then h21 else if p = 3 then 1 else 0 :=
  rfl

/-- Evaluation `h^{(3)}_{CY}(h21; 0) = 1`. -/
@[simp, grind =] theorem calabiYauWeightThreeNumbers_zero (h21 : ℕ) :
    calabiYauWeightThreeNumbers h21 0 = 1 := rfl

/-- Evaluation `h^{(3)}_{CY}(h21; 1) = h21`. -/
@[simp, grind =] theorem calabiYauWeightThreeNumbers_one (h21 : ℕ) :
    calabiYauWeightThreeNumbers h21 1 = h21 := rfl

/-- Evaluation `h^{(3)}_{CY}(h21; 2) = h21`. -/
@[simp, grind =] theorem calabiYauWeightThreeNumbers_two (h21 : ℕ) :
    calabiYauWeightThreeNumbers h21 2 = h21 := rfl

/-- Evaluation `h^{(3)}_{CY}(h21; 3) = 1`. -/
@[simp, grind =] theorem calabiYauWeightThreeNumbers_three (h21 : ℕ) :
    calabiYauWeightThreeNumbers h21 3 = 1 := rfl

/-- Along `p + q = 3`, `calabiYauThreefoldHodgeDiamond h11 h21 p (3 - p)` agrees with
`calabiYauWeightThreeNumbers h21 p` independently of `h11`. -/
@[simp, grind =] theorem calabiYauThreefoldHodgeDiamond_weight_three (h11 h21 : ℕ) (p : ℤ) :
    calabiYauThreefoldHodgeDiamond h11 h21 p (3 - p) = calabiYauWeightThreeNumbers h21 p := by
  rw [calabiYauThreefoldHodgeDiamond_def, calabiYauWeightThreeNumbers_def]; split_ifs <;> omega

/-- Support of `calabiYauWeightThreeNumbers h21` is contained in `Set.Icc (0 : ℤ) 3`. -/
theorem mem_Icc_of_calabiYauWeightThreeNumbers_ne_zero {h21 : ℕ} {p : ℤ}
    (hp : calabiYauWeightThreeNumbers h21 p ≠ 0) : p ∈ Set.Icc (0 : ℤ) 3 := by
  rw [calabiYauWeightThreeNumbers_def] at hp; split_ifs at hp <;> constructor <;> omega

/-- Hodge symmetry `h^{(3)}_{CY}(h21; p) = h^{(3)}_{CY}(h21; 3 - p)` on weight `3`. -/
theorem calabiYauWeightThreeNumbers_symm (h21 : ℕ) (p : ℤ) :
    calabiYauWeightThreeNumbers h21 p = calabiYauWeightThreeNumbers h21 (3 - p) := by
  rw [calabiYauWeightThreeNumbers_def, calabiYauWeightThreeNumbers_def]; split_ifs <;> omega

/-- The canonical weight-`3` `TauCeti.Hodge.HodgeType` of `H³(X, ℂ)` for a strict Calabi–Yau
threefold with parameter `h21`. -/
def calabiYauWeightThreeHodgeType (h21 : ℕ) : TauCeti.Hodge.HodgeType where
  weight := 3
  h := calabiYauWeightThreeNumbers h21
  finite_support := (Set.finite_Icc (0 : ℤ) 3).subset fun _ hp ↦
    mem_Icc_of_calabiYauWeightThreeNumbers_ne_zero hp
  symm := calabiYauWeightThreeNumbers_symm h21

/-- The weight of `calabiYauWeightThreeHodgeType h21` is `3`. -/
@[simp, grind =] theorem calabiYauWeightThreeHodgeType_weight (h21 : ℕ) :
    (calabiYauWeightThreeHodgeType h21).weight = 3 := rfl

/-- The Hodge number function of `calabiYauWeightThreeHodgeType h21` is
`calabiYauWeightThreeNumbers h21`. -/
@[simp, grind =] theorem calabiYauWeightThreeHodgeType_h (h21 : ℕ) (p : ℤ) :
    (calabiYauWeightThreeHodgeType h21).h p = calabiYauWeightThreeNumbers h21 p := rfl

/-- The weight-`3` Calabi–Yau Hodge type satisfies the effective support condition
`∀ p, (calabiYauWeightThreeHodgeType h21).h p ≠ 0 → p ∈ Set.Icc 0 weight`. -/
theorem isEffective_calabiYauWeightThreeHodgeType_apply (h21 : ℕ) (p : ℤ)
    (hp : (calabiYauWeightThreeHodgeType h21).h p ≠ 0) :
    p ∈ Set.Icc 0 (calabiYauWeightThreeHodgeType h21).weight :=
  mem_Icc_of_calabiYauWeightThreeNumbers_ne_zero hp

private lemma sum_Icc_zero_three {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ p ∈ Finset.Icc (0 : ℤ) 3, f p = f 0 + f 1 + f 2 + f 3 := by
  rw [(by decide : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3})]; simp [add_assoc]

private lemma sum_Icc_zero_six {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (0 : ℤ) 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [(by decide : Finset.Icc (0 : ℤ) 6 = {0, 1, 2, 3, 4, 5, 6})]; simp [add_assoc]

/-- The weight-`3` Hodge numbers of a strict Calabi–Yau threefold sum to `2 + 2 * h21`. -/
@[simp, grind =] theorem finsum_calabiYauWeightThreeNumbers (h21 : ℕ) :
    (∑ᶠ p : ℤ, calabiYauWeightThreeNumbers h21 p) = 2 + 2 * h21 := by
  have hsupp : Function.support (calabiYauWeightThreeNumbers h21) ⊆
      (Finset.Icc (0 : ℤ) 3 : Set ℤ) := fun p hp ↦ by
    simpa using mem_Icc_of_calabiYauWeightThreeNumbers_ne_zero hp
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_Icc_zero_three]
  simp only [calabiYauWeightThreeNumbers_zero, calabiYauWeightThreeNumbers_one,
    calabiYauWeightThreeNumbers_two, calabiYauWeightThreeNumbers_three]; omega

/-- The `k`-th Betti number `b_k(h11, h21) := ∑_{p = 0}^3 h_{CY}(h11, h21; p, k - p)` (`k : ℤ`)
of a strict Calabi–Yau threefold. -/
def calabiYauThreefoldBetti (h11 h21 : ℕ) (k : ℤ) : ℕ :=
  ∑ p ∈ Finset.Icc (0 : ℤ) 3, calabiYauThreefoldHodgeDiamond h11 h21 p (k - p)

/-- Definitional unfolding of `calabiYauThreefoldBetti h11 h21 k`. -/
theorem calabiYauThreefoldBetti_def (h11 h21 : ℕ) (k : ℤ) :
    calabiYauThreefoldBetti h11 h21 k =
      ∑ p ∈ Finset.Icc (0 : ℤ) 3, calabiYauThreefoldHodgeDiamond h11 h21 p (k - p) := rfl

/-- Evaluation `b_0(h11, h21) = 1` of the `0`-th Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_zero (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 0 = 1 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_lt_zero_right]

/-- Evaluation `b_1(h11, h21) = 0` of the `1`-st Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_one (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 1 = 0 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_lt_zero_right]

/-- Evaluation `b_2(h11, h21) = h11` of the `2`-nd Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_two (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 2 = h11 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_lt_zero_right]

/-- Evaluation `b_3(h11, h21) = 2 + 2 * h21` of the `3`-rd Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_three (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 3 = 2 + 2 * h21 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp only [sub_zero, (by decide : (3 : ℤ) - 1 = 2), (by decide : (3 : ℤ) - 2 = 1), sub_self,
    calabiYauThreefoldHodgeDiamond_zero_three, calabiYauThreefoldHodgeDiamond_one_two,
    calabiYauThreefoldHodgeDiamond_two_one, calabiYauThreefoldHodgeDiamond_three_zero]; omega

/-- Evaluation `b_4(h11, h21) = h11` of the `4`-th Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_four (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 4 = h11 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_gt_three_right]

/-- Evaluation `b_5(h11, h21) = 0` of the `5`-th Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_five (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 5 = 0 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_gt_three_right]

/-- Evaluation `b_6(h11, h21) = 1` of the `6`-th Betti number. -/
@[simp, grind =] theorem calabiYauThreefoldBetti_six (h11 h21 : ℕ) :
    calabiYauThreefoldBetti h11 h21 6 = 1 := by
  rw [calabiYauThreefoldBetti_def, sum_Icc_zero_three]
  simp [calabiYauThreefoldHodgeDiamond_eq_zero_of_gt_three_right]

/-- Vanishing of `calabiYauThreefoldBetti h11 h21 k` in negative degree `k < 0`. -/
theorem calabiYauThreefoldBetti_eq_zero_of_lt_zero (h11 h21 : ℕ) {k : ℤ} (hk : k < 0) :
    calabiYauThreefoldBetti h11 h21 k = 0 :=
  Finset.sum_eq_zero fun p hp ↦
    calabiYauThreefoldHodgeDiamond_eq_zero_of_lt_zero_right h11 h21
      (by rw [Finset.mem_Icc] at hp; omega)

/-- Vanishing of `calabiYauThreefoldBetti h11 h21 k` above top degree `6 < k`. -/
theorem calabiYauThreefoldBetti_eq_zero_of_gt_six (h11 h21 : ℕ) {k : ℤ} (hk : 6 < k) :
    calabiYauThreefoldBetti h11 h21 k = 0 :=
  Finset.sum_eq_zero fun p hp ↦
    calabiYauThreefoldHodgeDiamond_eq_zero_of_gt_three_right h11 h21
      (by rw [Finset.mem_Icc] at hp; omega)

/-- **Poincaré duality** `b_k(h11, h21) = b_{6 - k}(h11, h21)` for all `k : ℤ`. -/
theorem calabiYauThreefoldBetti_poincare_duality (h11 h21 : ℕ) (k : ℤ) :
    calabiYauThreefoldBetti h11 h21 k = calabiYauThreefoldBetti h11 h21 (6 - k) := by
  rw [calabiYauThreefoldBetti_def, calabiYauThreefoldBetti_def]
  refine Finset.sum_bij (fun p _ ↦ 3 - p) (fun p hp ↦ by rw [Finset.mem_Icc] at hp ⊢; omega)
    (fun _ _ _ _ h ↦ by omega) (fun q hq ↦ ⟨3 - q, by rw [Finset.mem_Icc] at hq ⊢; omega, by omega⟩)
    fun p _ ↦ ?_
  rw [show 6 - k - (3 - p) = 3 - (k - p) by omega]
  exact calabiYauThreefoldHodgeDiamond_serre_duality h11 h21 p (k - p)

/-- The holomorphic Euler characteristic
`χ_𝒪(h11, h21) := ∑_{q = 0}^3 (-1)^q h_{CY}(h11, h21; 0, q)` of a strict Calabi–Yau threefold. -/
def calabiYauHolomorphicEulerChar (h11 h21 : ℕ) : ℤ :=
  ∑ q ∈ Finset.Icc (0 : ℤ) 3,
    (-1 : ℤ) ^ q.toNat * (calabiYauThreefoldHodgeDiamond h11 h21 0 q : ℤ)

/-- Definitional unfolding of `calabiYauHolomorphicEulerChar h11 h21`. -/
theorem calabiYauHolomorphicEulerChar_def (h11 h21 : ℕ) :
    calabiYauHolomorphicEulerChar h11 h21 =
      ∑ q ∈ Finset.Icc (0 : ℤ) 3,
        (-1 : ℤ) ^ q.toNat * (calabiYauThreefoldHodgeDiamond h11 h21 0 q : ℤ) := rfl

/-- Every strict Calabi–Yau threefold has vanishing holomorphic Euler characteristic
`χ_𝒪(h11, h21) = 0`. -/
@[simp, grind =] theorem calabiYauHolomorphicEulerChar_eq_zero (h11 h21 : ℕ) :
    calabiYauHolomorphicEulerChar h11 h21 = 0 := by
  rw [calabiYauHolomorphicEulerChar_def, sum_Icc_zero_three]; simp

/-- The topological Euler characteristic `e_{CY}(h11, h21) := ∑_{k = 0}^6 (-1)^k b_k(h11, h21)`
of a strict Calabi–Yau threefold. -/
def calabiYauTopologicalEulerChar (h11 h21 : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) 6, (-1 : ℤ) ^ k.toNat * (calabiYauThreefoldBetti h11 h21 k : ℤ)

/-- Definitional unfolding of `calabiYauTopologicalEulerChar h11 h21`. -/
theorem calabiYauTopologicalEulerChar_def (h11 h21 : ℕ) :
    calabiYauTopologicalEulerChar h11 h21 =
      ∑ k ∈ Finset.Icc (0 : ℤ) 6,
        (-1 : ℤ) ^ k.toNat * (calabiYauThreefoldBetti h11 h21 k : ℤ) := rfl

/-- **Topological Euler characteristic formula**:
`e_{CY}(h11, h21) = 2 * ((h11 : ℤ) - (h21 : ℤ))`. -/
@[simp, grind =] theorem calabiYauTopologicalEulerChar_eq (h11 h21 : ℕ) :
    calabiYauTopologicalEulerChar h11 h21 = 2 * ((h11 : ℤ) - (h21 : ℤ)) := by
  rw [calabiYauTopologicalEulerChar_def, sum_Icc_zero_six]
  simp only [Int.toNat_zero, pow_zero, one_mul, calabiYauThreefoldBetti_zero, Nat.cast_one,
    calabiYauThreefoldBetti_one, Nat.cast_zero, mul_zero,
    (by decide : (-1 : ℤ) ^ (2 : ℤ).toNat = 1), calabiYauThreefoldBetti_two,
    (by decide : (-1 : ℤ) ^ (3 : ℤ).toNat = -1), calabiYauThreefoldBetti_three,
    (by decide : (-1 : ℤ) ^ (4 : ℤ).toNat = 1), calabiYauThreefoldBetti_four,
    calabiYauThreefoldBetti_five,
    (by decide : (-1 : ℤ) ^ (6 : ℤ).toNat = 1), calabiYauThreefoldBetti_six,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Mirror negation of Euler characteristic**: exchanging `(h11, h21)` negates `e_{CY}`. -/
theorem calabiYauTopologicalEulerChar_mirror (h11 h21 : ℕ) :
    calabiYauTopologicalEulerChar h21 h11 = -calabiYauTopologicalEulerChar h11 h21 := by
  simp only [calabiYauTopologicalEulerChar_eq]; ring

/-- Rigid strict Calabi–Yau threefolds (`h21 = 0`) have nonnegative Euler characteristic. -/
theorem calabiYauTopologicalEulerChar_nonneg_of_rigid (h11 : ℕ) :
    0 ≤ calabiYauTopologicalEulerChar h11 0 := by
  rw [calabiYauTopologicalEulerChar_eq]; omega

end CalabiYauThreefoldHodgeDiamond

section QuinticAndMirrorHodgeDiamonds

/-- The Hodge diamond `h_{quin}(p, q) := h_{CY}(1, 101; p, q)` of a smooth quintic in `ℙ⁴`. -/
def quinticHodgeDiamond (p q : ℤ) : ℕ := calabiYauThreefoldHodgeDiamond 1 101 p q

/-- Definitional unfolding of `quinticHodgeDiamond p q`. -/
theorem quinticHodgeDiamond_def (p q : ℤ) :
    quinticHodgeDiamond p q = calabiYauThreefoldHodgeDiamond 1 101 p q := rfl

/-- Evaluation `h_{quin}^{1,1} = 1` for a smooth quintic threefold in `ℙ⁴`. -/
@[simp, grind =] theorem quinticHodgeDiamond_one_one : quinticHodgeDiamond 1 1 = 1 := rfl

/-- Evaluation `h_{quin}^{2,1} = 101` for a smooth quintic threefold in `ℙ⁴`. -/
@[simp, grind =] theorem quinticHodgeDiamond_two_one : quinticHodgeDiamond 2 1 = 101 := rfl

/-- Evaluation `h_{quin}^{1,2} = 101` for a smooth quintic threefold in `ℙ⁴`. -/
@[simp, grind =] theorem quinticHodgeDiamond_one_two : quinticHodgeDiamond 1 2 = 101 := rfl

/-- Evaluation `h_{quin}^{2,2} = 1` for a smooth quintic threefold in `ℙ⁴`. -/
@[simp, grind =] theorem quinticHodgeDiamond_two_two : quinticHodgeDiamond 2 2 = 1 := rfl

/-- The mirror quintic Hodge diamond `h_{quin}^∨(p, q) := h_{CY}(101, 1; p, q)`. -/
def mirrorQuinticHodgeDiamond (p q : ℤ) : ℕ := calabiYauThreefoldHodgeDiamond 101 1 p q

/-- Definitional unfolding of `mirrorQuinticHodgeDiamond p q`. -/
theorem mirrorQuinticHodgeDiamond_def (p q : ℤ) :
    mirrorQuinticHodgeDiamond p q = calabiYauThreefoldHodgeDiamond 101 1 p q := rfl

/-- Evaluation `(h_{quin}^∨)^{1,1} = 101` for the mirror quintic threefold. -/
@[simp, grind =] theorem mirrorQuinticHodgeDiamond_one_one :
    mirrorQuinticHodgeDiamond 1 1 = 101 := rfl

/-- Evaluation `(h_{quin}^∨)^{2,1} = 1` for the mirror quintic threefold. -/
@[simp, grind =] theorem mirrorQuinticHodgeDiamond_two_one :
    mirrorQuinticHodgeDiamond 2 1 = 1 := rfl

/-- Evaluation `(h_{quin}^∨)^{1,2} = 1` for the mirror quintic threefold. -/
@[simp, grind =] theorem mirrorQuinticHodgeDiamond_one_two :
    mirrorQuinticHodgeDiamond 1 2 = 1 := rfl

/-- Evaluation `(h_{quin}^∨)^{2,2} = 101` for the mirror quintic threefold. -/
@[simp, grind =] theorem mirrorQuinticHodgeDiamond_two_two :
    mirrorQuinticHodgeDiamond 2 2 = 101 := rfl

/-- `90°` mirror rotation relates `mirrorQuinticHodgeDiamond` and `quinticHodgeDiamond`. -/
theorem mirrorQuinticHodgeDiamond_eq_quinticHodgeDiamond (p q : ℤ) :
    mirrorQuinticHodgeDiamond p q = quinticHodgeDiamond (3 - p) q :=
  calabiYauThreefoldHodgeDiamond_mirror 1 101 p q

/-- Numerical Hodge invariants of the quintic: `h^{1,1} = 1`, `h^{2,1} = 101`, `b_3 = 204`,
`χ_𝒪 = 0`, and `e = -200`. -/
theorem quinticHodgeDiamond_invariants :
    quinticHodgeDiamond 1 1 = 1 ∧ quinticHodgeDiamond 2 1 = 101 ∧
      calabiYauThreefoldBetti 1 101 3 = 204 ∧ calabiYauHolomorphicEulerChar 1 101 = 0 ∧
      calabiYauTopologicalEulerChar 1 101 = -200 := by
  simp

/-- Numerical Hodge invariants of the mirror quintic: `h^{1,1} = 101`, `h^{2,1} = 1`, `b_3 = 4`,
`χ_𝒪 = 0`, and `e = 200`. -/
theorem mirrorQuinticHodgeDiamond_invariants :
    mirrorQuinticHodgeDiamond 1 1 = 101 ∧ mirrorQuinticHodgeDiamond 2 1 = 1 ∧
      calabiYauThreefoldBetti 101 1 3 = 4 ∧ calabiYauHolomorphicEulerChar 101 1 = 0 ∧
      calabiYauTopologicalEulerChar 101 1 = 200 := by
  simp

end QuinticAndMirrorHodgeDiamonds

section WallIntersectionCalculus

section GeneralLinearForms

variable {L : Type*} [AddCommGroup L]

/-- **Wall's Calabi–Yau intersection predicate** on `C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ` and
`c2 : L →ₗ[ℤ] ℤ`: total symmetry of `C`, Wu–Wall parity `2 ∣ (C x x y - C x y y)`, and
Hirzebruch–Riemann–Roch integrality `12 ∣ (2 * C x x x + c2 x)`. -/
def IsWallCalabiYauIntersection (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) : Prop :=
  (∀ x y z : L, C x y z = C y x z ∧ C x y z = C x z y) ∧
    (∀ x y : L, (2 : ℤ) ∣ (C x x y - C x y y)) ∧
    (∀ x : L, (12 : ℤ) ∣ (2 * C x x x + c2 x))

/-- Definitional unfolding of `IsWallCalabiYauIntersection C c2`. -/
theorem isWallCalabiYauIntersection_def (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) :
    IsWallCalabiYauIntersection C c2 =
      ((∀ x y z : L, C x y z = C y x z ∧ C x y z = C x z y) ∧
        (∀ x y : L, (2 : ℤ) ∣ (C x x y - C x y y)) ∧
        (∀ x : L, (12 : ℤ) ∣ (2 * C x x x + c2 x))) := rfl

/-- Unfolding characterization of `IsWallCalabiYauIntersection C c2`. -/
@[grind =] theorem isWallCalabiYauIntersection_iff
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) :
    IsWallCalabiYauIntersection C c2 ↔
      (∀ x y z : L, C x y z = C y x z ∧ C x y z = C x z y) ∧
        (∀ x y : L, (2 : ℤ) ∣ (C x x y - C x y y)) ∧
        (∀ x : L, (12 : ℤ) ∣ (2 * C x x x + c2 x)) := Iff.rfl

/-- Projection extracting the Hirzebruch–Riemann–Roch integrality condition
`12 ∣ (2 * C x x x + c2 x)` from `IsWallCalabiYauIntersection C c2`. -/
theorem IsWallCalabiYauIntersection.twelve_dvd_two_mul_add_c2
    {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) : (12 : ℤ) ∣ (2 * C x x x + c2 x) := h.2.2 x

/-- The homogeneous cubic self-intersection form `Q(x) := C x x x` associated to `C`. -/
def calabiYauCubicForm (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) : ℤ := C x x x

/-- Evaluation `calabiYauCubicForm C x = C x x x`. -/
@[simp, grind =] theorem calabiYauCubicForm_apply (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauCubicForm C x = C x x x := rfl

/-- The rational Hirzebruch–Riemann–Roch Euler characteristic
`χ_{CY}(C, c2; x) := (2 * C x x x + c2 x) / 12 ∈ ℚ` of a divisor class `x : L`. -/
def calabiYauRiemannRochEuler (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) : ℚ :=
  (2 * (C x x x : ℚ) + (c2 x : ℚ)) / 12

/-- Definitional unfolding of `calabiYauRiemannRochEuler C c2 x`. -/
theorem calabiYauRiemannRochEuler_def
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauRiemannRochEuler C c2 x = (2 * (C x x x : ℚ) + (c2 x : ℚ)) / 12 := rfl

/-- Vanishing `χ_{CY}(C, c2; 0) = 0` at the trivial divisor class `0`. -/
@[simp, grind =] theorem calabiYauRiemannRochEuler_zero
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) :
    calabiYauRiemannRochEuler C c2 0 = 0 := by simp [calabiYauRiemannRochEuler_def]

/-- Oddness `χ_{CY}(C, c2; -x) = -χ_{CY}(C, c2; x)` of `calabiYauRiemannRochEuler`. -/
@[simp, grind =] theorem calabiYauRiemannRochEuler_neg
    (C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (c2 : L →ₗ[ℤ] ℤ) (x : L) :
    calabiYauRiemannRochEuler C c2 (-x) = -calabiYauRiemannRochEuler C c2 x := by
  rw [calabiYauRiemannRochEuler_def, calabiYauRiemannRochEuler_def]
  simp only [map_neg, LinearMap.neg_apply, Int.cast_neg]; ring

private lemma cubic_add_symm {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hsym : ∀ u v w : L, C u v w = C v u w ∧ C u v w = C u w v) (a b : L) :
    C (a + b) (a + b) (a + b) = C a a a + 3 * C a a b + 3 * C a b b + C b b b := by
  simp only [map_add, LinearMap.add_apply]
  have h1 : C a b a = C a a b := (hsym a b a).2
  have h2 : C b a a = C a a b := ((hsym b a a).1).trans h1
  have h3 : C b a b = C a b b := (hsym b a b).1
  have h4 : C b b a = C a b b := ((hsym b b a).2).trans h3
  rw [h2, h1, h3, h4]; ring

/-- **Polarization of the cubic self-intersection form**: for any totally symmetric `ℤ`-trilinear
form `C`, `6 * C x y z` is recovered from `Q := calabiYauCubicForm C` via
`Q(x + y + z) - Q(x + y) - Q(x + z) - Q(y + z) + Q(x) + Q(y) + Q(z)`. -/
theorem six_mul_eq_calabiYauCubicForm_polarization {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ}
    (hsym : ∀ u v w : L, C u v w = C v u w ∧ C u v w = C u w v) (x y z : L) :
    6 * C x y z =
      calabiYauCubicForm C (x + y + z) - calabiYauCubicForm C (x + y) -
        calabiYauCubicForm C (x + z) - calabiYauCubicForm C (y + z) +
        calabiYauCubicForm C x + calabiYauCubicForm C y + calabiYauCubicForm C z := by
  simp only [calabiYauCubicForm_apply]
  rw [cubic_add_symm hsym (x + y) z, cubic_add_symm hsym x y, cubic_add_symm hsym x z,
    cubic_add_symm hsym y z]
  have h1 : C (x + y) (x + y) z = C x x z + 2 * C x y z + C y y z := by
    simp only [map_add, LinearMap.add_apply]
    have hyxz : C y x z = C x y z := (hsym y x z).1
    rw [hyxz]; ring
  have h2 : C (x + y) z z = C x z z + C y z z := by simp only [map_add, LinearMap.add_apply]
  rw [h1, h2]; ring

/-- Under `IsWallCalabiYauIntersection C c2`, `c2 x` is even for every `x : L`. -/
theorem IsWallCalabiYauIntersection.two_dvd_c2 {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) : (2 : ℤ) ∣ c2 x := by
  obtain ⟨m, hm⟩ := h.twelve_dvd_two_mul_add_c2 x
  exact ⟨6 * m - C x x x, by omega⟩

/-- **Wall–Riemann–Roch integrality**: under `IsWallCalabiYauIntersection C c2`, for every `x : L`
there exists a unique integer `m : ℤ` such that `(m : ℚ) = calabiYauRiemannRochEuler C c2 x`. -/
theorem IsWallCalabiYauIntersection.existsUnique_int_eq_calabiYauRiemannRochEuler
    {C : L →ₗ[ℤ] L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {c2 : L →ₗ[ℤ] ℤ}
    (h : IsWallCalabiYauIntersection C c2) (x : L) :
    ∃! m : ℤ, (m : ℚ) = calabiYauRiemannRochEuler C c2 x := by
  obtain ⟨m, hm⟩ := h.twelve_dvd_two_mul_add_c2 x
  have hm_eq : (m : ℚ) = calabiYauRiemannRochEuler C c2 x := by
    rw [calabiYauRiemannRochEuler_def]
    have hq : (2 * (C x x x : ℚ) + (c2 x : ℚ)) = 12 * (m : ℚ) := by exact_mod_cast hm
    rw [hq]; ring
  exact ⟨m, hm_eq, fun m' hm' ↦ Int.cast_injective (hm'.trans hm_eq.symm)⟩

end GeneralLinearForms

section QuinticAndUnitWitnesses

/-- The unit `ℤ`-trilinear form `(x, y, z) ↦ x * y * z` on `ℤ`. -/
def unitTripleForm : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ LinearMap.mulLeft ℤ (x * y))
    (fun x₁ x₂ y ↦ by ext; simp [add_mul])
    (fun c x y ↦ by ext; simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext; simp [mul_add])
    (fun c x y ↦ by ext; simp; ring)

/-- Evaluation `unitTripleForm x y z = x * y * z`. -/
@[simp, grind =] theorem unitTripleForm_apply (x y z : ℤ) : unitTripleForm x y z = x * y * z := rfl

/-- The positive `ℤ`-trilinear intersection form `C_{quin}(x, y, z) = 5 * x * y * z` on `ℤ`. -/
def quinticTripleForm : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := (5 : ℤ) • unitTripleForm

/-- Definitional unfolding of `quinticTripleForm`. -/
theorem quinticTripleForm_def : quinticTripleForm = (5 : ℤ) • unitTripleForm := rfl

/-- Evaluation `quinticTripleForm x y z = 5 * x * y * z`. -/
@[simp, grind =] theorem quinticTripleForm_apply (x y z : ℤ) :
    quinticTripleForm x y z = 5 * x * y * z := by
  simp only [quinticTripleForm_def, LinearMap.smul_apply, unitTripleForm_apply, smul_eq_mul]; ring

/-- The second-Chern linear form `c_{2, quin}(x) = 50 * x` of a smooth quintic threefold in `ℙ⁴`. -/
def quinticSecondChern : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 50

/-- Definitional unfolding of `quinticSecondChern`. -/
theorem quinticSecondChern_def : quinticSecondChern = LinearMap.mulLeft ℤ 50 := rfl

/-- Evaluation `quinticSecondChern x = 50 * x`. -/
@[simp, grind =] theorem quinticSecondChern_apply (x : ℤ) : quinticSecondChern x = 50 * x := rfl

private lemma twelve_dvd_ten_cube_add_fifty (m : ℤ) :
    (12 : ℤ) ∣ (2 * (5 * m * m * m) + 50 * m) := by
  have hmod : (2 * (5 * m * m * m) + 50 * m) % 12 = 0 := by
    have h1 : (2 * (5 * m * m * m) + 50 * m) % 12 =
        (2 * (5 * (m % 12) * (m % 12) * (m % 12)) + 50 * (m % 12)) % 12 := by
      have hm : m = 12 * (m / 12) + m % 12 := (Int.mul_ediv_add_emod m 12).symm
      conv_lhs => rw [hm]
      have hfactor :
          2 * (5 * (12 * (m / 12) + m % 12) * (12 * (m / 12) + m % 12) *
              (12 * (m / 12) + m % 12)) + 50 * (12 * (m / 12) + m % 12) =
          (2 * (5 * (m % 12) * (m % 12) * (m % 12)) + 50 * (m % 12)) +
            12 * ((m / 12) * (1440 * (m / 12) * (m / 12) + 360 * (m / 12) * (m % 12) +
              30 * (m % 12) * (m % 12) + 50)) := by ring
      rw [hfactor, Int.add_mul_emod_self_left]
    rw [h1]
    have h0 : 0 ≤ m % 12 := Int.emod_nonneg m (by decide)
    have hlt : m % 12 < 12 := Int.emod_lt_of_pos m (by decide)
    set r := m % 12
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> · rw [h]; decide
  exact Int.dvd_of_emod_eq_zero hmod

/-- **Nontrivial positive witness**: `(quinticTripleForm, quinticSecondChern)` on `ℤ` satisfies
`IsWallCalabiYauIntersection`. -/
theorem isWallCalabiYauIntersection_quintic :
    IsWallCalabiYauIntersection quinticTripleForm quinticSecondChern := by
  rw [isWallCalabiYauIntersection_iff]
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun m ↦ ?_⟩
  · simp only [quinticTripleForm_apply]; constructor <;> ring
  · simp only [quinticTripleForm_apply]
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨5 * k * y * (k + k - y), by ring⟩
    · rcases Int.even_or_odd y with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨5 * (2 * k + 1) * l * (2 * k + 1 - 2 * l), by ring⟩
      · exact ⟨5 * (2 * k + 1) * (2 * l + 1) * (k - l), by ring⟩
  · simp only [quinticTripleForm_apply, quinticSecondChern_apply]
    exact twelve_dvd_ten_cube_add_fifty m

/-- Closed rational polynomial formula
`χ_{CY}(C_{quin}, c_{2, quin}; m) = (5 * m³ + 25 * m) / 6` for `𝒪_X(m H)` on a smooth quintic. -/
@[simp, grind =] theorem calabiYauRiemannRochEuler_quintic (m : ℤ) :
    calabiYauRiemannRochEuler quinticTripleForm quinticSecondChern m =
      (5 * (m : ℚ) ^ 3 + 25 * (m : ℚ)) / 6 := by
  rw [calabiYauRiemannRochEuler_def, quinticTripleForm_apply, quinticSecondChern_apply]
  push_cast; ring

/-- Evaluation `χ(X, 𝒪_X(H)) = 5` at `m = 1`. -/
theorem calabiYauRiemannRochEuler_quintic_one :
    calabiYauRiemannRochEuler quinticTripleForm quinticSecondChern 1 = 5 := by norm_num

/-- Evaluation `χ(X, 𝒪_X(2 H)) = 15` at `m = 2`. -/
theorem calabiYauRiemannRochEuler_quintic_two :
    calabiYauRiemannRochEuler quinticTripleForm quinticSecondChern 2 = 15 := by norm_num

/-- Evaluation `χ(X, 𝒪_X(3 H)) = 35` at `m = 3`. -/
theorem calabiYauRiemannRochEuler_quintic_three :
    calabiYauRiemannRochEuler quinticTripleForm quinticSecondChern 3 = 35 := by norm_num

/-- **Nontrivial negative witness**: `(unitTripleForm, 0)` on `ℤ` violates Wall's integrality
condition `12 ∣ (2 * C x x x + c2 x)` at `x = 1`. -/
theorem not_isWallCalabiYauIntersection_unit :
    ¬ IsWallCalabiYauIntersection unitTripleForm (0 : ℤ →ₗ[ℤ] ℤ) := by
  intro h; have h12 := h.twelve_dvd_two_mul_add_c2 1
  simp only [unitTripleForm_apply, LinearMap.zero_apply] at h12; omega

end QuinticAndUnitWitnesses

end WallIntersectionCalculus

end AlgebraicGeometry
