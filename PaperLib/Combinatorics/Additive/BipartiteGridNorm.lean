module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bipartite Grid Norms and Cauchy–Schwarz Decoupling

This module develops bipartite expectations `Finset.bipartiteAvg`, rectangle indicators
`Finset.rectIndicator`, `(l, k)`-bipartite grid moments `Finset.gridMoment`, and grid norms
`Finset.gridNorm` for real-valued kernels `f : X → Z → ℝ` on finite types, proves monotonicity
in the grid dimensions `(l, k)`, and establishes the Cauchy–Schwarz decoupling inequality.

## Main declarations

* `Finset.rectIndicator`, `Finset.rectIndicator_def`, `Finset.rectIndicator_apply`,
  `Finset.rectIndicator_of_mem`, `Finset.rectIndicator_of_notMem_left`,
  `Finset.rectIndicator_of_notMem_right`, `Finset.rectIndicator_nonneg`,
  `Finset.rectIndicator_le_one`: combinatorial rectangle indicator `1_{A ×ˢ B}` and its basic API.
* `Finset.bipartiteAvg`, `Finset.bipartiteAvg_def`, `Finset.bipartiteAvg_zero`,
  `Finset.bipartiteAvg_const`, `Finset.bipartiteAvg_nonneg`, `Finset.bipartiteAvg_le_one`,
  `Finset.bipartiteAvg_mono`, `Finset.bipartiteAvg_transpose`, `Finset.bipartiteAvg_linear_comb`,
  `Finset.bipartiteAvg_sub_const_mul`, `Finset.bipartiteAvg_rectIndicator`,
  `Finset.bipartiteAvg_rectIndicator_mul`: uniform bipartite expectation
  `(|X| |Y|)⁻¹ ∑_{x, y} f x y` with linearity and rectangle average formulas.
* `Finset.gridMoment`, `Finset.gridMoment_def`, `Finset.gridMoment_eq_avg_prod`,
  `Finset.gridMoment_eq_avg_cols`, `Finset.gridMoment_transpose`,
  `Finset.gridMoment_nonneg_of_even`, `Finset.gridMoment_two_nonneg`,
  `Finset.gridMoment_nonneg_of_even_right`, `Finset.gridMoment_nonneg_of_nonneg`,
  `Finset.gridMoment_one_one`, `Finset.gridMoment_le_of_le`, `Finset.gridMoment_le_one`:
  `(l, k)`-grid moment of `f : X → Z → ℝ`, row/column duality, and nonnegativity for even
  dimensions or nonnegative kernels.
* `Finset.gridNorm`, `Finset.gridNorm_def`, `Finset.gridNorm_nonneg`, `Finset.gridNorm_transpose`,
  `Finset.gridNorm_pow`, `Finset.gridNorm_pow_of_nonneg`, `Finset.gridNorm_pow_of_even`,
  `Finset.gridNorm_one_one`, `Finset.gridNorm_one_one_of_nonneg`, `Finset.gridNorm_const_mul`,
  `Finset.gridNorm_le_of_le`, `Finset.gridNorm_le_one`: bipartite `(l, k)`-grid norm
  `|gridMoment l k f| ^ ((l * k : ℝ)⁻¹)` and basic bounds.
* `Finset.gridNorm_mono_right`, `Finset.gridNorm_mono_left`, `Finset.gridNorm_mono`,
  `Finset.gridNorm_mono_right_of_even`, `Finset.gridNorm_mono_left_of_even`: monotonicity in
  `(l, k)`.
* `Finset.gridMoment_decoupling`, `Finset.gridNorm_decoupling`: Cauchy–Schwarz decoupling bound
  for inner-product moments `E_{x, y}[(E_z f(x, z) g(y, z)) ^ k]`, proved under standard Lean
  axioms.
-/

public section

open scoped BigOperators

namespace Finset

section BipartiteAvg

variable {X Y : Type*}

/-- Indicator function `1_{A ×ˢ B} : X → Y → ℝ` of a combinatorial rectangle `A ×ˢ B`. -/
noncomputable def rectIndicator (A : Finset X) (B : Finset Y) (x : X) (y : Y) : ℝ := by
  classical exact if x ∈ A ∧ y ∈ B then 1 else 0

/-- Definitional unfolding of `Finset.rectIndicator` under decidable membership. -/
theorem rectIndicator_def [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (x : X) (y : Y) :
    rectIndicator A B x y = if x ∈ A ∧ y ∈ B then 1 else 0 := by
  rw [rectIndicator]; congr

@[simp]
theorem rectIndicator_apply [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (x : X) (y : Y) :
    rectIndicator A B x y = if x ∈ A ∧ y ∈ B then 1 else 0 :=
  rectIndicator_def A B x y

@[simp]
theorem rectIndicator_of_mem {A : Finset X} {B : Finset Y} {x : X} {y : Y}
    (hx : x ∈ A) (hy : y ∈ B) :
    rectIndicator A B x y = 1 := by
  classical simp [rectIndicator, hx, hy]

@[simp]
theorem rectIndicator_of_notMem_left {A : Finset X} {B : Finset Y} {x : X} (hx : x ∉ A) (y : Y) :
    rectIndicator A B x y = 0 := by
  classical simp [rectIndicator, hx]

@[simp]
theorem rectIndicator_of_notMem_right {A : Finset X} {B : Finset Y} (x : X) {y : Y} (hy : y ∉ B) :
    rectIndicator A B x y = 0 := by
  classical simp [rectIndicator, hy]

/-- Nonnegativity of `Finset.rectIndicator`. -/
theorem rectIndicator_nonneg (A : Finset X) (B : Finset Y) (x : X) (y : Y) :
    0 ≤ rectIndicator A B x y := by
  classical
  rw [rectIndicator]
  split_ifs <;> norm_num

/-- Upper bound `rectIndicator A B x y ≤ 1`. -/
theorem rectIndicator_le_one (A : Finset X) (B : Finset Y) (x : X) (y : Y) :
    rectIndicator A B x y ≤ 1 := by
  classical
  rw [rectIndicator]
  split_ifs <;> norm_num

variable [Fintype X] [Fintype Y]

/-- The uniform bipartite expectation `(|X| |Y|)⁻¹ ∑_{x, y} f x y` of a real-valued function
`f : X → Y → ℝ` on finite sets `X` and `Y` (taking the totalized value `0` when `X` or `Y` is
empty). -/
noncomputable def bipartiteAvg (f : X → Y → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * ∑ x : X, ∑ y : Y, f x y

/-- Definitional unfolding of `Finset.bipartiteAvg`. -/
theorem bipartiteAvg_def (f : X → Y → ℝ) :
    bipartiteAvg f =
      (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * ∑ x : X, ∑ y : Y, f x y :=
  (rfl)

@[simp]
theorem bipartiteAvg_zero : bipartiteAvg (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) = 0 := by
  simp [bipartiteAvg_def]

@[simp]
theorem bipartiteAvg_const [Nonempty X] [Nonempty Y] (c : ℝ) :
    bipartiteAvg (fun (_ : X) (_ : Y) ↦ c) = c := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [bipartiteAvg_def, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hX, hY]

/-- Nonnegativity of `Finset.bipartiteAvg` for pointwise nonnegative functions. -/
theorem bipartiteAvg_nonneg {f : X → Y → ℝ} (hf : ∀ x y, 0 ≤ f x y) :
    0 ≤ bipartiteAvg f := by
  rw [bipartiteAvg_def]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ hf x y)

/-- Pointwise upper bound `f ≤ 1` implies `bipartiteAvg f ≤ 1`. -/
theorem bipartiteAvg_le_one {f : X → Y → ℝ} (hf : ∀ x y, f x y ≤ 1) :
    bipartiteAvg f ≤ 1 := by
  by_cases hX : Nonempty X
  · by_cases hY : Nonempty Y
    · have hle : bipartiteAvg f ≤ bipartiteAvg (fun (_ : X) (_ : Y) ↦ (1 : ℝ)) := by
        rw [bipartiteAvg_def, bipartiteAvg_def]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hf x y) ?_
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
      simpa using hle
    · rw [not_nonempty_iff] at hY
      simp [bipartiteAvg_def]
  · rw [not_nonempty_iff] at hX
    simp [bipartiteAvg_def]

/-- Monotonicity of `Finset.bipartiteAvg`. -/
theorem bipartiteAvg_mono {f g : X → Y → ℝ} (hfg : ∀ x y, f x y ≤ g x y) :
    bipartiteAvg f ≤ bipartiteAvg g := by
  rw [bipartiteAvg_def, bipartiteAvg_def]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hfg x y) ?_
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Transpose symmetry of `Finset.bipartiteAvg`. -/
theorem bipartiteAvg_transpose (f : X → Y → ℝ) :
    bipartiteAvg (fun y x ↦ f x y) = bipartiteAvg f := by
  rw [bipartiteAvg_def, bipartiteAvg_def, sum_comm]
  ring

/-- Linearity of `Finset.bipartiteAvg` over finite linear combinations. -/
theorem bipartiteAvg_linear_comb {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (F : ι → X → Y → ℝ) :
    bipartiteAvg (fun x y ↦ ∑ i ∈ s, w i * F i x y) = ∑ i ∈ s, w i * bipartiteAvg (F i) := by
  rw [bipartiteAvg_def]
  have h1 : ∀ x : X, (∑ y : Y, ∑ i ∈ s, w i * F i x y) = ∑ i ∈ s, w i * ∑ y : Y, F i x y := by
    intro x
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum]
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, bipartiteAvg_def]
  ring

/-- Linearity of `Finset.bipartiteAvg` under differences `f - c * g`. -/
theorem bipartiteAvg_sub_const_mul (f g : X → Y → ℝ) (c : ℝ) :
    bipartiteAvg (fun x y ↦ f x y - c * g x y) = bipartiteAvg f - c * bipartiteAvg g := by
  rw [bipartiteAvg_def, bipartiteAvg_def, bipartiteAvg_def]
  have h1 : ∀ x : X,
      (∑ y : Y, (f x y - c * g x y)) = (∑ y : Y, f x y) - c * ∑ y : Y, g x y := by
    intro x
    rw [sum_sub_distrib, ← mul_sum]
  simp_rw [h1]
  rw [sum_sub_distrib, ← mul_sum]
  ring

/-- Average of a combinatorial rectangle indicator `1_{A ×ˢ B}`. -/
theorem bipartiteAvg_rectIndicator (A : Finset X) (B : Finset Y) :
    bipartiteAvg (rectIndicator A B) =
      ((#A : ℝ) * (#B : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  rw [bipartiteAvg_def]
  have hsum : (∑ x : X, ∑ y : Y, rectIndicator A B x y) = (#A : ℝ) * (#B : ℝ) := by
    have hrow : ∀ x : X, (∑ y : Y, rectIndicator A B x y) = if x ∈ A then (#B : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [hrow]
    simp
  rw [hsum, div_eq_mul_inv, mul_inv]
  ring

/-- Average of a rectangle indicator weighted by `D : X → Y → ℝ`. -/
theorem bipartiteAvg_rectIndicator_mul (A : Finset X) (B : Finset Y) (D : X → Y → ℝ) :
    bipartiteAvg (fun x y ↦ rectIndicator A B x y * D x y) =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ * ∑ x ∈ A, ∑ y ∈ B, D x y := by
  classical
  rw [bipartiteAvg_def]
  have hsum :
      (∑ x : X, ∑ y : Y, rectIndicator A B x y * D x y) = ∑ x ∈ A, ∑ y ∈ B, D x y := by
    have hrow : ∀ x : X,
        (∑ y : Y, rectIndicator A B x y * D x y) = if x ∈ A then ∑ y ∈ B, D x y else 0 := by
      intro x
      by_cases hx : x ∈ A
      · have hfilt : (∑ y : Y, rectIndicator A B x y * D x y) =
            ∑ y : Y, if y ∈ B then D x y else 0 := by
          refine sum_congr rfl fun y _ ↦ ?_
          by_cases hy : y ∈ B <;> simp [hx, hy]
        rw [hfilt, sum_ite_mem, univ_inter, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      · simp [hx]
    simp_rw [hrow]
    rw [sum_ite_mem, univ_inter]
  rw [hsum, mul_inv]

end BipartiteAvg

section GridMomentAndNorm

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The `(l, k)`-bipartite grid moment of `f : X → Z → ℝ`, defined as the uniform average over
`l`-tuples `x : Fin l → X` of the `k`-th power of the column average of `∏ i, f (x i) z`. -/
noncomputable def gridMoment (l k : ℕ) (f : X → Z → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ ^ l *
    ∑ x : Fin l → X, ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k

/-- Definitional unfolding of `Finset.gridMoment`. -/
theorem gridMoment_def (l k : ℕ) (f : X → Z → ℝ) :
    gridMoment l k f =
      (Fintype.card X : ℝ)⁻¹ ^ l *
        ∑ x : Fin l → X, ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k :=
  (rfl)

/-- Expansion of `Finset.gridMoment` as a double uniform average over `(Fin l → X) × (Fin k → Z)`
of the complete bipartite grid product `∏ i, ∏ j, f (x i) (z j)`. -/
theorem gridMoment_eq_avg_prod (l k : ℕ) (f : X → Z → ℝ) :
    gridMoment l k f =
      (Fintype.card X : ℝ)⁻¹ ^ l * (Fintype.card Z : ℝ)⁻¹ ^ k *
        ∑ x : Fin l → X, ∑ z : Fin k → Z, ∏ i : Fin l, ∏ j : Fin k, f (x i) (z j) := by
  rw [gridMoment_def]
  have hpow : ∀ x : Fin l → X,
      ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k =
        (Fintype.card Z : ℝ)⁻¹ ^ k *
          ∑ z : Fin k → Z, ∏ i : Fin l, ∏ j : Fin k, f (x i) (z j) := by
    intro x
    rw [mul_pow, Fintype.sum_pow]
    congr 1
    refine sum_congr rfl fun z _ ↦ ?_
    rw [prod_comm]
  simp_rw [hpow, ← mul_sum]
  ring

/-- Row/column duality for `Finset.gridMoment`: averaging over `l`-tuples of rows and raising
column averages to the `k`-th power equals averaging over `k`-tuples of columns and raising row
averages to the `l`-th power. -/
theorem gridMoment_eq_avg_cols (l k : ℕ) (f : X → Z → ℝ) :
    gridMoment l k f =
      (Fintype.card Z : ℝ)⁻¹ ^ k *
        ∑ z : Fin k → Z, ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∏ j : Fin k, f x (z j)) ^ l := by
  rw [gridMoment_eq_avg_prod, sum_comm]
  have hpow : ∀ z : Fin k → Z,
      ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∏ j : Fin k, f x (z j)) ^ l =
        (Fintype.card X : ℝ)⁻¹ ^ l *
          ∑ x : Fin l → X, ∏ i : Fin l, ∏ j : Fin k, f (x i) (z j) := by
    intro z
    rw [mul_pow, Fintype.sum_pow]
  simp_rw [hpow, ← mul_sum]
  ring

/-- Transposing the arguments of `f` swaps the grid dimensions `(l, k)` in `Finset.gridMoment`. -/
theorem gridMoment_transpose (l k : ℕ) (f : X → Z → ℝ) :
    gridMoment l k (fun z x ↦ f x z) = gridMoment k l f := by
  rw [gridMoment_eq_avg_cols, gridMoment_def]

/-- Positive semidefiniteness of `Finset.gridMoment` for even `l`: for any `Even l` and any
real-valued `f : X → Z → ℝ`, `0 ≤ gridMoment l k f`. -/
theorem gridMoment_nonneg_of_even {l : ℕ} (hl : Even l) (k : ℕ) (f : X → Z → ℝ) :
    0 ≤ gridMoment l k f := by
  rw [gridMoment_eq_avg_cols]
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) ?_
  exact sum_nonneg fun z _ ↦ hl.pow_nonneg _

/-- Nonnegativity of `Finset.gridMoment 2 k f` for every real-valued `f : X → Z → ℝ`. -/
theorem gridMoment_two_nonneg (k : ℕ) (f : X → Z → ℝ) :
    0 ≤ gridMoment 2 k f :=
  gridMoment_nonneg_of_even even_two k f

/-- Nonnegativity of `Finset.gridMoment l k f` for even `k` and arbitrary `f : X → Z → ℝ`. -/
theorem gridMoment_nonneg_of_even_right (l : ℕ) {k : ℕ} (hk : Even k) (f : X → Z → ℝ) :
    0 ≤ gridMoment l k f := by
  rw [← gridMoment_transpose (l := k) (k := l) f]
  exact gridMoment_nonneg_of_even hk l _

/-- Nonnegativity of `Finset.gridMoment l k f` for pointwise nonnegative `f`. -/
theorem gridMoment_nonneg_of_nonneg (l k : ℕ) {f : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z) :
    0 ≤ gridMoment l k f := by
  rw [gridMoment_def]
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) ?_
  refine sum_nonneg fun x _ ↦ pow_nonneg ?_ _
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun z _ ↦ prod_nonneg fun i _ ↦ hf (x i) z)

/-- At `(l, k) = (1, 1)`, `Finset.gridMoment` equals `Finset.bipartiteAvg`. -/
theorem gridMoment_one_one (f : X → Z → ℝ) :
    gridMoment 1 1 f = bipartiteAvg f := by
  rw [gridMoment_def, bipartiteAvg_def]
  simp only [pow_one]
  have hsum :
      (∑ x : Fin 1 → X, (Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin 1, f (x i) z) =
        ∑ x : X, (Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, f x z := by
    rw [← (Equiv.funUnique (Fin 1) X).sum_comp]
    refine sum_congr rfl fun x _ ↦ ?_
    simp
  rw [hsum, ← mul_sum]
  ring

/-- Pointwise monotonicity of `Finset.gridMoment` for nonnegative kernels. -/
theorem gridMoment_le_of_le (l k : ℕ) {f g : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z)
    (hfg : ∀ x z, f x z ≤ g x z) :
    gridMoment l k f ≤ gridMoment l k g := by
  rw [gridMoment_def, gridMoment_def]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_)
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  refine pow_le_pow_left₀ ?_ ?_ k
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg fun z _ ↦ prod_nonneg fun i _ ↦ hf (x i) z)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.prod_le_prod₀ (fun i _ ↦ hf (x i) z) (fun i _ ↦ hfg (x i) z)

/-- `[0, 1]`-bounded kernels satisfy `gridMoment l k f ≤ 1`. -/
theorem gridMoment_le_one (l k : ℕ) {f : X → Z → ℝ} (hf₀ : ∀ x z, 0 ≤ f x z)
    (hf₁ : ∀ x z, f x z ≤ 1) :
    gridMoment l k f ≤ 1 := by
  calc
    gridMoment l k f ≤ gridMoment l k (fun (_ : X) (_ : Z) ↦ (1 : ℝ)) :=
      gridMoment_le_of_le l k hf₀ hf₁
    _ ≤ 1 := by
      rw [gridMoment_def]
      by_cases hX : Nonempty X
      · have hX0 : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hX_inv : (Fintype.card X : ℝ)⁻¹ ^ l * ↑(Fintype.card X ^ l) = 1 := by
          rw [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ hX0, one_pow]
        by_cases hZ : Nonempty Z
        · have hZ0 : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [prod_const_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one, inv_mul_cancel₀ hZ0, one_pow]
          exact hX_inv.le
        · rw [not_nonempty_iff] at hZ
          by_cases hk : k = 0
          · subst hk
            simp only [pow_zero, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            exact hX_inv.le
          · simp [hk]
      · rw [not_nonempty_iff] at hX
        by_cases hl : l = 0
        · subst hl
          by_cases hZ : Nonempty Z
          · simp
          · rw [not_nonempty_iff] at hZ
            by_cases hk : k = 0
            · subst hk; simp
            · simp [hk]
        · have : IsEmpty (Fin l → X) := ⟨fun x ↦ hX.false (x ⟨0, Nat.pos_of_ne_zero hl⟩)⟩
          simp

/-- The `(l, k)`-bipartite grid norm of `f : X → Z → ℝ`, defined as
`|gridMoment l k f| ^ ((l * k : ℝ)⁻¹)`. -/
noncomputable def gridNorm (l k : ℕ) (f : X → Z → ℝ) : ℝ :=
  |gridMoment l k f| ^ ((l * k : ℝ)⁻¹)

/-- Definitional unfolding of `Finset.gridNorm`. -/
theorem gridNorm_def (l k : ℕ) (f : X → Z → ℝ) :
    gridNorm l k f = |gridMoment l k f| ^ ((l * k : ℝ)⁻¹) :=
  (rfl)

/-- Nonnegativity of `Finset.gridNorm`. -/
theorem gridNorm_nonneg (l k : ℕ) (f : X → Z → ℝ) :
    0 ≤ gridNorm l k f :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- Transposing the arguments of `f` swaps `(l, k)` in `Finset.gridNorm`. -/
theorem gridNorm_transpose (l k : ℕ) (f : X → Z → ℝ) :
    gridNorm l k (fun z x ↦ f x z) = gridNorm k l f := by
  rw [gridNorm_def, gridNorm_def, gridMoment_transpose, mul_comm (l : ℝ) (k : ℝ)]

/-- Raising `gridNorm l k f` to the `(l * k)`-th power recovers `|gridMoment l k f|` for `l, k > 0`.
-/
theorem gridNorm_pow {l k : ℕ} (hl : 0 < l) (hk : 0 < k) (f : X → Z → ℝ) :
    gridNorm l k f ^ (l * k) = |gridMoment l k f| := by
  rw [gridNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  have hlk : (l * k : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, inv_mul_cancel₀ hlk, Real.rpow_one]

/-- Raising `gridNorm l k f` to the `(l * k)`-th power recovers `gridMoment l k f` when `f ≥ 0`. -/
theorem gridNorm_pow_of_nonneg {l k : ℕ} (hl : 0 < l) (hk : 0 < k) {f : X → Z → ℝ}
    (hf : ∀ x z, 0 ≤ f x z) :
    gridNorm l k f ^ (l * k) = gridMoment l k f := by
  rw [gridNorm_pow hl hk, abs_of_nonneg (gridMoment_nonneg_of_nonneg l k hf)]

/-- Raising `gridNorm l k f` to the `(l * k)`-th power recovers `gridMoment l k f` when `l` is even.
-/
theorem gridNorm_pow_of_even {l k : ℕ} (hl : Even l) (hl0 : 0 < l) (hk : 0 < k) (f : X → Z → ℝ) :
    gridNorm l k f ^ (l * k) = gridMoment l k f := by
  rw [gridNorm_pow hl0 hk, abs_of_nonneg (gridMoment_nonneg_of_even hl k f)]

/-- At `(l, k) = (1, 1)`, `Finset.gridNorm` equals `|bipartiteAvg f|`. -/
theorem gridNorm_one_one (f : X → Z → ℝ) :
    gridNorm 1 1 f = |bipartiteAvg f| := by
  rw [gridNorm_def, gridMoment_one_one]
  simp

/-- At `(l, k) = (1, 1)`, `Finset.gridNorm` equals `bipartiteAvg f` for nonnegative `f`. -/
theorem gridNorm_one_one_of_nonneg {f : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z) :
    gridNorm 1 1 f = bipartiteAvg f := by
  rw [gridNorm_one_one, abs_of_nonneg (bipartiteAvg_nonneg hf)]

/-- Positive homogeneity of `Finset.gridNorm` under scalar multiplication. -/
theorem gridNorm_const_mul {l k : ℕ} (hl : 0 < l) (hk : 0 < k) (c : ℝ) (f : X → Z → ℝ) :
    gridNorm l k (fun x z ↦ c * f x z) = |c| * gridNorm l k f := by
  rw [gridNorm_def, gridNorm_def, gridMoment_def, gridMoment_def]
  have hprod : ∀ (x : Fin l → X) (z : Z),
      (∏ i : Fin l, c * f (x i) z) = c ^ l * ∏ i : Fin l, f (x i) z := by
    intro x z
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpow : ∀ x : Fin l → X,
      ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, c ^ l * ∏ i : Fin l, f (x i) z) ^ k =
        c ^ (l * k) * ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k := by
    intro x
    rw [← mul_sum, ← mul_assoc, mul_comm _ (c ^ l), mul_assoc, mul_pow, ← pow_mul]
  simp_rw [hprod, hpow, ← mul_sum]
  have hcomm :
      (Fintype.card X : ℝ)⁻¹ ^ l *
          (c ^ (l * k) *
            ∑ x : Fin l → X,
              ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k) =
        c ^ (l * k) *
          ((Fintype.card X : ℝ)⁻¹ ^ l *
            ∑ x : Fin l → X,
              ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z) ^ k) := by
    ring
  rw [hcomm, abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (abs_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  have hlk : (l * k : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, mul_inv_cancel₀ hlk, Real.rpow_one]

/-- Pointwise monotonicity of `Finset.gridNorm` for nonnegative kernels. -/
theorem gridNorm_le_of_le (l k : ℕ) {f g : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z)
    (hfg : ∀ x z, f x z ≤ g x z) :
    gridNorm l k f ≤ gridNorm l k g := by
  rw [gridNorm_def, gridNorm_def, abs_of_nonneg (gridMoment_nonneg_of_nonneg l k hf),
    abs_of_nonneg (gridMoment_nonneg_of_nonneg l k fun x z ↦ (hf x z).trans (hfg x z))]
  exact Real.rpow_le_rpow (gridMoment_nonneg_of_nonneg l k hf)
    (gridMoment_le_of_le l k hf hfg) (inv_nonneg.mpr (by positivity))

/-- `[0, 1]`-bounded kernels satisfy `gridNorm l k f ≤ 1`. -/
theorem gridNorm_le_one (l k : ℕ) {f : X → Z → ℝ} (hf₀ : ∀ x z, 0 ≤ f x z)
    (hf₁ : ∀ x z, f x z ≤ 1) :
    gridNorm l k f ≤ 1 := by
  rw [gridNorm_def, abs_of_nonneg (gridMoment_nonneg_of_nonneg l k hf₀)]
  exact Real.rpow_le_one (gridMoment_nonneg_of_nonneg l k hf₀)
    (gridMoment_le_one l k hf₀ hf₁) (inv_nonneg.mpr (by positivity))

end GridMomentAndNorm

section MonotonicityAndDecoupling

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private lemma rpow_mean_le_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) {k k' : ℕ} (hk : 0 < k) (hkk' : k ≤ k') :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i ^ k) ^ ((k : ℝ)⁻¹) ≤
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i ^ k') ^ ((k' : ℝ)⁻¹) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkk')
  have hp : (1 : ℝ) ≤ (k' : ℝ) / (k : ℝ) :=
    (one_le_div hk_pos).mpr (Nat.cast_le.mpr hkk')
  have hw : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hcard.le
  have hw' : ∑ _i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have hz : ∀ i ∈ (univ : Finset ι), 0 ≤ u i ^ k := fun i _ ↦ pow_nonneg (hu i) k
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow univ
    (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (fun i ↦ u i ^ k) hw hw' hz hp
  have hsimp_lhs :
      (∑ i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ * u i ^ k) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i ^ k := by
    rw [← mul_sum]
  have hsimp_rhs :
      (∑ i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ * (u i ^ k) ^ ((k' : ℝ) / (k : ℝ))) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i ^ k' := by
    rw [← mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (u i) k, ← Real.rpow_mul (hu i),
      mul_div_cancel₀ _ hk_pos.ne', Real.rpow_natCast]
  rw [hsimp_lhs, hsimp_rhs] at hjensen
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u i ^ k :=
    mul_nonneg (inv_nonneg.mpr hcard.le) (sum_nonneg fun i _ ↦ pow_nonneg (hu i) k)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hjensen
    (inv_nonneg.mpr hk'_pos.le)
  rw [← Real.rpow_mul hnonneg] at hrpow
  have hexp : (k' : ℝ) / (k : ℝ) * (k' : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
    field_simp [hk_pos.ne', hk'_pos.ne']
  rwa [hexp] at hrpow

/-- Right monotonicity of `Finset.gridNorm` for nonnegative kernels:
`gridNorm l k f ≤ gridNorm l k' f` whenever `0 < l`, `0 < k ≤ k'`, and `0 ≤ f`. -/
theorem gridNorm_mono_right {l k k' : ℕ} (hl : 0 < l) (hk : 0 < k) (hkk' : k ≤ k')
    {f : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z) :
    gridNorm l k f ≤ gridNorm l k' f := by
  by_cases hX : Nonempty X
  · have : Nonempty (Fin l → X) := ⟨fun _ ↦ Classical.arbitrary X⟩
    let u : (Fin l → X) → ℝ := fun x ↦ (Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z
    have hu : ∀ x, 0 ≤ u x := fun x ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg fun z _ ↦ prod_nonneg fun i _ ↦ hf (x i) z)
    have hmean := rpow_mean_le_of_nonneg u hu hk hkk'
    have hcard : (Fintype.card (Fin l → X) : ℝ)⁻¹ = (Fintype.card X : ℝ)⁻¹ ^ l := by
      simp [Fintype.card_fin, inv_pow]
    rw [hcard] at hmean
    have hmom_k : gridMoment l k f = (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k := rfl
    have hmom_k' :
        gridMoment l k' f = (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k' := rfl
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hk_base : 0 ≤ (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
        (sum_nonneg fun x _ ↦ pow_nonneg (hu x) k)
    have hk'_base : 0 ≤ (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k' :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
        (sum_nonneg fun x _ ↦ pow_nonneg (hu x) k')
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hk_base _) hmean (inv_nonneg.mpr hl_pos.le)
    rw [← Real.rpow_mul hk_base, ← Real.rpow_mul hk'_base] at hrpow
    have hlk : (k : ℝ)⁻¹ * (l : ℝ)⁻¹ = ((l : ℝ) * (k : ℝ))⁻¹ := by
      rw [mul_inv, mul_comm]
    have hlk' : (k' : ℝ)⁻¹ * (l : ℝ)⁻¹ = ((l : ℝ) * (k' : ℝ))⁻¹ := by
      rw [mul_inv, mul_comm]
    rw [gridNorm_def, gridNorm_def,
      abs_of_nonneg (gridMoment_nonneg_of_nonneg l k hf),
      abs_of_nonneg (gridMoment_nonneg_of_nonneg l k' hf), hmom_k, hmom_k', ← hlk, ← hlk']
    exact hrpow
  · rw [not_nonempty_iff] at hX
    have : IsEmpty (Fin l → X) := ⟨fun x ↦ hX.false (x ⟨0, hl⟩)⟩
    have hm1 : gridMoment l k f = 0 := by simp [gridMoment_def]
    have hm2 : gridMoment l k' f = 0 := by simp [gridMoment_def]
    have hlk0 : ((l : ℝ) * (k : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hk.ne'))
    have hlk'0 : ((l : ℝ) * (k' : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne')
        (Nat.cast_ne_zero.mpr (hk.trans_le hkk').ne'))
    rw [gridNorm_def, gridNorm_def, hm1, hm2, abs_zero,
      Real.zero_rpow hlk0, Real.zero_rpow hlk'0]

/-- Left monotonicity of `Finset.gridNorm` for nonnegative kernels:
`gridNorm l k f ≤ gridNorm l' k f` whenever `0 < l ≤ l'`, `0 < k`, and `0 ≤ f`. -/
theorem gridNorm_mono_left {l l' k : ℕ} (hl : 0 < l) (hll' : l ≤ l') (hk : 0 < k)
    {f : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z) :
    gridNorm l k f ≤ gridNorm l' k f := by
  rw [← gridNorm_transpose (l := k) (k := l) f, ← gridNorm_transpose (l := k) (k := l') f]
  exact gridNorm_mono_right hk hl hll' fun z x ↦ hf x z

/-- Joint monotonicity of `Finset.gridNorm` in `(l, k)` for nonnegative kernels. -/
theorem gridNorm_mono {l l' k k' : ℕ} (hl : 0 < l) (hll' : l ≤ l') (hk : 0 < k) (hkk' : k ≤ k')
    {f : X → Z → ℝ} (hf : ∀ x z, 0 ≤ f x z) :
    gridNorm l k f ≤ gridNorm l' k' f :=
  (gridNorm_mono_left hl hll' hk hf).trans (gridNorm_mono_right (hl.trans_le hll') hk hkk' hf)

/-- Right monotonicity of `Finset.gridNorm` for arbitrary real-valued kernels when `k` and `k'`
are even. -/
theorem gridNorm_mono_right_of_even {l k k' : ℕ} (hl : 0 < l) (hk : 0 < k) (hkk' : k ≤ k')
    (hek : Even k) (hek' : Even k') (f : X → Z → ℝ) :
    gridNorm l k f ≤ gridNorm l k' f := by
  by_cases hX : Nonempty X
  · have : Nonempty (Fin l → X) := ⟨fun _ ↦ Classical.arbitrary X⟩
    let u : (Fin l → X) → ℝ :=
      fun x ↦ |(Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, ∏ i : Fin l, f (x i) z|
    have hu : ∀ x, 0 ≤ u x := fun _ ↦ abs_nonneg _
    have hmean := rpow_mean_le_of_nonneg u hu hk hkk'
    have hcard : (Fintype.card (Fin l → X) : ℝ)⁻¹ = (Fintype.card X : ℝ)⁻¹ ^ l := by
      simp [Fintype.card_fin, inv_pow]
    rw [hcard] at hmean
    have hmom_k : gridMoment l k f = (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k := by
      rw [gridMoment_def]
      congr 1
      refine sum_congr rfl fun x _ ↦ (hek.pow_abs _).symm
    have hmom_k' :
        gridMoment l k' f = (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k' := by
      rw [gridMoment_def]
      congr 1
      refine sum_congr rfl fun x _ ↦ (hek'.pow_abs _).symm
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hk_base : 0 ≤ (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
        (sum_nonneg fun x _ ↦ pow_nonneg (hu x) k)
    have hk'_base : 0 ≤ (Fintype.card X : ℝ)⁻¹ ^ l * ∑ x : Fin l → X, u x ^ k' :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
        (sum_nonneg fun x _ ↦ pow_nonneg (hu x) k')
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hk_base _) hmean (inv_nonneg.mpr hl_pos.le)
    rw [← Real.rpow_mul hk_base, ← Real.rpow_mul hk'_base] at hrpow
    have hlk : (k : ℝ)⁻¹ * (l : ℝ)⁻¹ = ((l : ℝ) * (k : ℝ))⁻¹ := by
      rw [mul_inv, mul_comm]
    have hlk' : (k' : ℝ)⁻¹ * (l : ℝ)⁻¹ = ((l : ℝ) * (k' : ℝ))⁻¹ := by
      rw [mul_inv, mul_comm]
    rw [gridNorm_def, gridNorm_def,
      abs_of_nonneg (gridMoment_nonneg_of_even_right l hek f),
      abs_of_nonneg (gridMoment_nonneg_of_even_right l hek' f), hmom_k, hmom_k', ← hlk, ← hlk']
    exact hrpow
  · rw [not_nonempty_iff] at hX
    have : IsEmpty (Fin l → X) := ⟨fun x ↦ hX.false (x ⟨0, hl⟩)⟩
    have hm1 : gridMoment l k f = 0 := by simp [gridMoment_def]
    have hm2 : gridMoment l k' f = 0 := by simp [gridMoment_def]
    have hlk0 : ((l : ℝ) * (k : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hk.ne'))
    have hlk'0 : ((l : ℝ) * (k' : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne')
        (Nat.cast_ne_zero.mpr (hk.trans_le hkk').ne'))
    rw [gridNorm_def, gridNorm_def, hm1, hm2, abs_zero,
      Real.zero_rpow hlk0, Real.zero_rpow hlk'0]

/-- Left monotonicity of `Finset.gridNorm` for arbitrary real-valued kernels when `l` and `l'`
are even. -/
theorem gridNorm_mono_left_of_even {l l' k : ℕ} (hl : 0 < l) (hll' : l ≤ l')
    (hel : Even l) (hel' : Even l') (hk : 0 < k) (f : X → Z → ℝ) :
    gridNorm l k f ≤ gridNorm l' k f := by
  rw [← gridNorm_transpose (l := k) (k := l) f, ← gridNorm_transpose (l := k) (k := l') f]
  exact gridNorm_mono_right_of_even hk hl hll' hel hel' _

/-- **Bipartite Cauchy–Schwarz decoupling inequality** for grid moments: for any `f : X → Z → ℝ`,
`g : Y → Z → ℝ`, and `k : ℕ`,
`|E_{x, y}[(E_z f(x, z) g(y, z)) ^ k]| ≤ √(gridMoment 2 k f) * √(gridMoment 2 k g)`. -/
theorem gridMoment_decoupling (f : X → Z → ℝ) (g : Y → Z → ℝ) (k : ℕ) :
    |bipartiteAvg (fun x y ↦ ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, f x z * g y z) ^ k)| ≤
      Real.sqrt (gridMoment 2 k f) * Real.sqrt (gridMoment 2 k g) := by
  let A : (Fin k → Z) → ℝ := fun z ↦ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∏ j : Fin k, f x (z j)
  let B : (Fin k → Z) → ℝ := fun z ↦ (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, ∏ j : Fin k, g y (z j)
  have hrewrite :
      bipartiteAvg (fun x y ↦ ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, f x z * g y z) ^ k) =
        (Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, A z * B z := by
    rw [bipartiteAvg_def]
    have hinner : ∀ (x : X) (y : Y),
        ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, f x z * g y z) ^ k =
          (Fintype.card Z : ℝ)⁻¹ ^ k *
            ∑ z : Fin k → Z, (∏ j : Fin k, f x (z j)) * (∏ j : Fin k, g y (z j)) := by
      intro x y
      rw [mul_pow, Fintype.sum_pow]
      congr 1
      refine sum_congr rfl fun z _ ↦ ?_
      rw [prod_mul_distrib]
    simp_rw [hinner]
    have hfactor :
        (∑ x : X, ∑ y : Y,
            (Fintype.card Z : ℝ)⁻¹ ^ k *
              ∑ z : Fin k → Z, (∏ j : Fin k, f x (z j)) * (∏ j : Fin k, g y (z j))) =
          (Fintype.card Z : ℝ)⁻¹ ^ k *
            ∑ z : Fin k → Z,
              (∑ x : X, ∏ j : Fin k, f x (z j)) * (∑ y : Y, ∏ j : Fin k, g y (z j)) := by
      have h1 : ∀ x : X,
          (∑ y : Y, (Fintype.card Z : ℝ)⁻¹ ^ k *
            ∑ z : Fin k → Z, (∏ j : Fin k, f x (z j)) * (∏ j : Fin k, g y (z j))) =
          (Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z,
            (∏ j : Fin k, f x (z j)) * (∑ y : Y, ∏ j : Fin k, g y (z j)) := by
        intro x
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [← mul_sum]
      simp_rw [h1]
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← sum_mul]
    rw [hfactor]
    have hAB : ∀ z : Fin k → Z,
        (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
            ((∑ x : X, ∏ j : Fin k, f x (z j)) * (∑ y : Y, ∏ j : Fin k, g y (z j))) =
          A z * B z := by
      intro z
      dsimp [A, B]
      ring
    calc
      (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
          ((Fintype.card Z : ℝ)⁻¹ ^ k *
            ∑ z : Fin k → Z,
              (∑ x : X, ∏ j : Fin k, f x (z j)) * (∑ y : Y, ∏ j : Fin k, g y (z j)))
        = (Fintype.card Z : ℝ)⁻¹ ^ k *
            ∑ z : Fin k → Z,
              (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
                ((∑ x : X, ∏ j : Fin k, f x (z j)) * (∑ y : Y, ∏ j : Fin k, g y (z j))) := by
          rw [mul_left_comm ((Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹), mul_sum]
      _ = (Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, A z * B z := by
          simp_rw [hAB]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k → Z)) A B
  have hscale : (0 : ℝ) ≤ ((Fintype.card Z : ℝ)⁻¹ ^ k) ^ 2 := sq_nonneg _
  have hsq :
      ((Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, A z * B z) ^ 2 ≤
        gridMoment 2 k f * gridMoment 2 k g := by
    rw [gridMoment_eq_avg_cols, gridMoment_eq_avg_cols]
    calc
      ((Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, A z * B z) ^ 2
        = ((Fintype.card Z : ℝ)⁻¹ ^ k) ^ 2 * (∑ z : Fin k → Z, A z * B z) ^ 2 := by ring
      _ ≤ ((Fintype.card Z : ℝ)⁻¹ ^ k) ^ 2 *
            ((∑ z : Fin k → Z, A z ^ 2) * (∑ z : Fin k → Z, B z ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hscale
      _ = ((Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, A z ^ 2) *
            ((Fintype.card Z : ℝ)⁻¹ ^ k * ∑ z : Fin k → Z, B z ^ 2) := by ring
  rw [hrewrite, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (gridMoment_two_nonneg k f)]
  exact Real.sqrt_le_sqrt hsq

private lemma sqrt_gridMoment_two {W : Type*} [Fintype W] (h : W → Z → ℝ) {k : ℕ} (hk : 0 < k) :
    Real.sqrt (gridMoment 2 k h) = gridNorm 2 k h ^ k := by
  rw [Real.sqrt_eq_rpow, gridNorm_def, abs_of_nonneg (gridMoment_two_nonneg k h),
    ← Real.rpow_natCast, ← Real.rpow_mul (gridMoment_two_nonneg k h)]
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp [hk_ne]

/-- **Bipartite Cauchy–Schwarz decoupling inequality** in grid-norm form for `0 < k`. -/
theorem gridNorm_decoupling (f : X → Z → ℝ) (g : Y → Z → ℝ) {k : ℕ} (hk : 0 < k) :
    |bipartiteAvg (fun x y ↦ ((Fintype.card Z : ℝ)⁻¹ * ∑ z : Z, f x z * g y z) ^ k)| ≤
      gridNorm 2 k f ^ k * gridNorm 2 k g ^ k := by
  rw [← sqrt_gridMoment_two f hk, ← sqrt_gridMoment_two g hk]
  exact gridMoment_decoupling f g k

end MonotonicityAndDecoupling

end Finset
