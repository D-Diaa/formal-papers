/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.NOFCubeNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Inner Product Discrepancy and Randomized NOF Lower Bounds

This module formalizes the Babai–Nisan–Szegedy (BNS) exponential discrepancy upper bound and
$\Omega(n / 4^k)$ deterministic and bounded-error public-coin randomized $k$-party NOF
communication lower bounds for the Generalized Inner Product function $\mathrm{GIP}_{k,n}$ on top
of `PaperLib.Computability.CommunicationComplexity.NOFCubeNorm`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Generalized Inner Product**:
   `gipBool k n x` (Boolean parity $\bigoplus_{j=0}^{n-1} \prod_{i=0}^{k-1} x_{i,j}$) and
   `gipSign k n x` (signed form $(-1)^{\sum_{j=0}^{n-1} \prod_{i=0}^{k-1} x_{i,j}}$), coinciding
   with `boolInnerProd` at $k = 2$.
2. **Cube-norm evaluation and exponential discrepancy bound**:
   `realCubeNorm_gipSign` evaluates the cube norm to the uniform bias `(1 - 2 / 2 ^ k) ^ n`
   (`realCubeNorm_gipSign_eq`), yielding `boolNofDiscrepancy_gipBool_pow_le` and the explicit
   exponential discrepancy bound `boolNofDiscrepancy_gipBool_le_exp`
   ($\mathrm{disc}(\mathrm{GIP}_{k,n}) \le \exp(-2n / 4^k)$).
3. **$\Omega(n / 4^k)$ deterministic and randomized NOF lower bounds**:
   `two_mul_le_four_pow_mul_nofComplexity_gipBool` ($2n \le 4^k C_k(\mathrm{GIP}_{k,n})$),
   `randomizedNOFComplexityWith_gipBool_lowerBound`
   ($2n / (\ln 2 \cdot 4^k) + \log_2(1 - 2\varepsilon) \le
   R^{\mathrm{pub}}_{k,\varepsilon}(\mathrm{GIP}_{k,n})$),
   and `two_mul_lt_four_pow_mul_randomizedNOFComplexity_gipBool`
   ($2n < 4^k (R^{\mathrm{pub}}_k(\mathrm{GIP}_{k,n}) + 2)$).

## Main definitions

- `PaperLib.CommunicationComplexity.gipBool`: Boolean $k$-party Generalized Inner Product on
  `Fin k → Fin n → Bool`.
- `PaperLib.CommunicationComplexity.gipSign`: $\pm 1$ signed $k$-party Generalized Inner Product.

## Main results

- `PaperLib.CommunicationComplexity.realCubeNorm_gipSign_eq`:
  `realCubeNorm (gipSign k n) = (1 - 2 / (2 : ℝ) ^ k) ^ n`.
- `PaperLib.CommunicationComplexity.boolNofDiscrepancy_gipBool_le_exp`:
  `boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool))
    (gipBool k n) ≤ Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k)` for `1 ≤ k`.
- `PaperLib.CommunicationComplexity.randomizedNOFComplexityWith_gipBool_lowerBound`,
  `PaperLib.CommunicationComplexity.two_mul_lt_four_pow_mul_randomizedNOFComplexity_gipBool`,
  `PaperLib.CommunicationComplexity.two_mul_le_four_pow_mul_nofComplexity_gipBool`:
  $\Omega(n / 4^k)$ randomized and deterministic $k$-party NOF lower bounds for
  $\mathrm{GIP}_{k,n}$.

## References

- L. Babai, N. Nisan, and M. Szegedy, *Multiparty protocols, pseudorandom generators for
  Logspace, and time-space trade-offs*, J. Comput. System Sci. **45** (1992), no. 2, 204–232,
  `doi:10.1016/0022-0000(92)90047-M`, `Zbl 0769.68040`.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  `ISBN 0-521-56067-5`, `Zbl 0869.68048`.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  `ISBN 978-3-642-24507-7`, `Zbl 1235.94005`.
- A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, `ISBN 978-1-108-49798-5`, `Zbl 1436.68005`.

## Tags

communication complexity, number-on-the-forehead, generalized inner product, discrepancy,
Babai-Nisan-Szegedy
-/

public section

open CommunicationComplexity Finset Function
open scoped BigOperators

namespace PaperLib.CommunicationComplexity

/-! ### Generalized Inner Product Definition and Elementary Properties -/

section GIPDef

/-- The Boolean $k$-party Generalized Inner Product $\mathrm{GIP}^{\mathrm{Bool}}_{k,n}(x)$:
the $\mathbb{F}_2$-parity of coordinates `j : Fin n` where `x i j = true` for every player
`i : Fin k`. -/
def gipBool (k n : ℕ) (x : Fin k → Fin n → Bool) : Bool :=
  decide ((∑ j : Fin n, if ∀ i : Fin k, x i j = true then (1 : ZMod 2) else 0) = 1)

/-- Definitional unfolding of `gipBool`. -/
lemma gipBool_def (k n : ℕ) (x : Fin k → Fin n → Bool) :
    gipBool k n x =
      decide ((∑ j : Fin n, if ∀ i : Fin k, x i j = true then (1 : ZMod 2) else 0) = 1) := by
  unfold gipBool; rfl

/-- At `n = 0`, `gipBool k 0 x = false`. -/
@[simp, grind =] lemma gipBool_zero_len (k : ℕ) (x : Fin k → Fin 0 → Bool) :
    gipBool k 0 x = false := by
  simp [gipBool_def]

/-- On all-`false` inputs, `gipBool k n` evaluates to `false` when `1 ≤ k`. -/
@[simp, grind =] lemma gipBool_false {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gipBool k n (fun _ _ ↦ false) = false := by
  have hnot : ¬ ∀ _ : Fin k, False := fun h ↦ h ⟨0, hk⟩
  simp [gipBool_def, hnot]

/-- At `k = 2`, `gipBool 2 n` coincides with `boolInnerProd n (x 0) (x 1)`. -/
@[simp, grind =] lemma gipBool_two_eq_boolInnerProd (n : ℕ) (x : Fin 2 → Fin n → Bool) :
    gipBool 2 n x = boolInnerProd n (x 0) (x 1) := by
  rw [gipBool_def, boolInnerProd_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (∀ i : Fin 2, x i j = true) ↔ (x 0 j && x 1 j) = true := by
    constructor
    · intro h; simp [h 0, h 1]
    · intro h i
      fin_cases i <;> simp_all
  simp [hiff]

/-- The signed $\pm 1$ Generalized Inner Product:
`gipSign k n x = boolSign (gipBool k n x) = (-1)^{∑_j ∏_i x_{i,j}}`. -/
def gipSign (k n : ℕ) (x : Fin k → Fin n → Bool) : ℝ :=
  boolSign (gipBool k n x)

/-- Definitional unfolding of `gipSign`. -/
lemma gipSign_def (k n : ℕ) (x : Fin k → Fin n → Bool) :
    gipSign k n x = boolSign (gipBool k n x) := by
  unfold gipSign; rfl

/-- Every value of `gipSign` has unit absolute value. -/
@[simp, grind =] lemma abs_gipSign (k n : ℕ) (x : Fin k → Fin n → Bool) :
    |gipSign k n x| = 1 :=
  abs_boolSign _

/-- Every value of `gipSign` lies in `[-1, 1]`. -/
lemma gipSign_mem_Icc (k n : ℕ) (x : Fin k → Fin n → Bool) :
    gipSign k n x ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_gipSign k n x).le

private lemma nat_prod_bool_eq_ite {k : ℕ} (v : Fin k → Bool) :
    (∏ i : Fin k, if v i then (1 : ℕ) else 0) = if ∀ i : Fin k, v i = true then 1 else 0 := by
  by_cases h : ∀ i : Fin k, v i = true
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i, hi⟩
    have hvi : v i = false := Bool.eq_false_iff.mpr hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi])

private lemma zmod2_prod_bool_eq_ite {k : ℕ} (v : Fin k → Bool) :
    (∏ i : Fin k, if v i then (1 : ZMod 2) else 0) =
      if ∀ i : Fin k, v i = true then (1 : ZMod 2) else 0 := by
  by_cases h : ∀ i : Fin k, v i = true
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i, hi⟩
    have hvi : v i = false := Bool.eq_false_iff.mpr hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi])

private lemma neg_one_pow_eq_boolSign_zmod2 (m : ℕ) :
    (-1 : ℝ) ^ m = boolSign (decide ((m : ZMod 2) = 1)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hz : ((r + r : ℕ) : ZMod 2) = 0 := by
      rw [← two_mul]
      push_cast
      rw [h2, zero_mul]
    rw [hz]
    have hpow : (-1 : ℝ) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
    simp [hpow, boolSign_def]
  · have hz : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hz]
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
    simp [hpow, boolSign_def]

/-- Exact power-of-`(-1)` formula for `gipSign`:
`gipSign k n x = (-1 : ℝ) ^ (∑ j : Fin n, ∏ i : Fin k, if x i j then (1 : ℕ) else 0)`. -/
theorem gipSign_eq_neg_one_pow (k n : ℕ) (x : Fin k → Fin n → Bool) :
    gipSign k n x =
      (-1 : ℝ) ^ (∑ j : Fin n, ∏ i : Fin k, if x i j then (1 : ℕ) else 0) := by
  rw [neg_one_pow_eq_boolSign_zmod2, gipSign_def, gipBool_def]
  congr 2
  refine congrArg (fun a : ZMod 2 ↦ a = 1) ?_
  simp_rw [nat_prod_bool_eq_ite]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

end GIPDef

/-! ### Cube-Norm Evaluation and Exponential Discrepancy Bound for GIP -/

section GIPDiscrepancy

private lemma zmod2_bit_bne (a b : Bool) :
    (if bne a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

private lemma neg_one_pow_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (-1 : ℝ) ^ (∑ j ∈ s, g j) = ∏ j ∈ s, (-1 : ℝ) ^ g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, ih]

private lemma gipBool_prod_cube_eq_xor (k n : ℕ) (a b : Fin k → Fin n → Bool) :
    (∏ S : Finset (Fin k), gipSign k n (S.piecewise b a)) =
      gipSign k n (fun i j ↦ bne (a i j) (b i j)) := by
  simp_rw [gipSign_eq_neg_one_pow]
  rw [← neg_one_pow_sum, neg_one_pow_eq_boolSign_zmod2, neg_one_pow_eq_boolSign_zmod2]
  congr 2
  refine congrArg (fun z : ZMod 2 ↦ z = 1) ?_
  simp_rw [nat_prod_bool_eq_ite]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ S : Finset (Fin k),
      (if ∀ i : Fin k, S.piecewise b a i j = true then (1 : ZMod 2) else 0) =
        ∏ i : Fin k, if S.piecewise b a i j then (1 : ZMod 2) else 0 := fun S ↦ by
    rw [zmod2_prod_bool_eq_ite]
  have h2 :
      (if ∀ i : Fin k, bne (a i j) (b i j) = true then (1 : ZMod 2) else 0) =
        ∏ i : Fin k, if bne (a i j) (b i j) then (1 : ZMod 2) else 0 := by
    rw [zmod2_prod_bool_eq_ite]
  simp_rw [h1, h2]
  simp_rw [zmod2_bit_bne, add_comm (if a _ j then (1 : ZMod 2) else 0)]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp hi)]

/-- **Cube-Norm / Bias Identity for $\mathrm{GIP}_{k,n}$**:
`realCubeNorm (gipSign k n) = 𝔼 c : Fin k → Fin n → Bool, gipSign k n c`. -/
theorem realCubeNorm_gipSign (k n : ℕ) :
    realCubeNorm (gipSign k n) = 𝔼 c : Fin k → Fin n → Bool, gipSign k n c := by
  rw [realCubeNorm_eq_powerset]
  have h1 :
      (𝔼 a : Fin k → Fin n → Bool, 𝔼 b : Fin k → Fin n → Bool,
        ∏ S : Finset (Fin k), gipSign k n (S.piecewise b a)) =
      𝔼 a : Fin k → Fin n → Bool, 𝔼 b : Fin k → Fin n → Bool,
        gipSign k n (fun i j ↦ bne (a i j) (b i j)) := by
    refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ ?_
    exact gipBool_prod_cube_eq_xor k n a b
  rw [h1]
  have heq : ∀ a : Fin k → Fin n → Bool,
      (𝔼 b : Fin k → Fin n → Bool, gipSign k n (fun i j ↦ bne (a i j) (b i j))) =
      𝔼 c : Fin k → Fin n → Bool, gipSign k n c := by
    intro a
    let e : (Fin k → Fin n → Bool) ≃ (Fin k → Fin n → Bool) :=
      { toFun := fun b i j ↦ bne (a i j) (b i j)
        invFun := fun c i j ↦ bne (a i j) (c i j)
        left_inv := fun b ↦ by funext i j; simp
        right_inv := fun c ↦ by funext i j; simp }
    exact Fintype.expect_equiv e _ _ fun _ ↦ rfl
  simp_rw [heq, Fintype.expect_const]

/-- **Uniform Bias of $\mathrm{GIP}_{k,n}$**:
`𝔼 c : Fin k → Fin n → Bool, gipSign k n c = (1 - 2 / (2 : ℝ) ^ k) ^ n`. -/
theorem expect_gipSign (k n : ℕ) :
    𝔼 c : Fin k → Fin n → Bool, gipSign k n c = (1 - 2 / (2 : ℝ) ^ k) ^ n := by
  have hprod_eq : ∀ c : Fin k → Fin n → Bool,
      gipSign k n c = ∏ j : Fin n, if ∀ i : Fin k, c i j = true then (-1 : ℝ) else 1 := by
    intro c
    rw [gipSign_eq_neg_one_pow, neg_one_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [nat_prod_bool_eq_ite]
    split_ifs <;> simp
  simp_rw [hprod_eq]
  rw [Fintype.expect_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin n) ↦ Bool)
    (fun c : Fin k → Fin n → Bool ↦
      ∏ j : Fin n, if ∀ i : Fin k, c i j = true then (-1 : ℝ) else 1)
    (fun c' : Fin n → Fin k → Bool ↦
      ∏ j : Fin n, if ∀ i : Fin k, c' j i = true then (-1 : ℝ) else 1)
    fun _ ↦ rfl]
  have hexp_prod : ∀ (h : (Fin k → Bool) → ℝ),
      (𝔼 c' : Fin n → Fin k → Bool, ∏ j : Fin n, h (c' j)) = (𝔼 v : Fin k → Bool, h v) ^ n := by
    intro h
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    congr 1
    have hp : (∑ v : Fin k → Bool, h v) ^ n = ∏ _ : Fin n, ∑ v : Fin k → Bool, h v := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp, Fintype.prod_sum]
  rw [hexp_prod fun v : Fin k → Bool ↦ if ∀ i : Fin k, v i = true then (-1 : ℝ) else 1]
  congr 1
  have hsub : ∀ v : Fin k → Bool,
      (if ∀ i : Fin k, v i = true then (-1 : ℝ) else 1) =
        1 - 2 * (if ∀ i : Fin k, v i = true then (1 : ℝ) else 0) := by
    intro v
    split_ifs <;> norm_num
  simp_rw [hsub, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have hexp_all :
      (𝔼 v : Fin k → Bool, if ∀ i : Fin k, v i = true then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ k := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum1 : (∑ v : Fin k → Bool, if ∀ i : Fin k, v i = true then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ true)]
      · simp
      · intro v _ hv
        have hnot : ¬ ∀ i : Fin k, v i = true := fun h ↦ hv (funext h)
        simp [hnot]
      · simp
    rw [hsum1, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hexp_all]
  ring

/-- **Exact Cube-Norm Evaluation for $\mathrm{GIP}_{k,n}$**:
`realCubeNorm (gipSign k n) = (1 - 2 / (2 : ℝ) ^ k) ^ n`. -/
theorem realCubeNorm_gipSign_eq (k n : ℕ) :
    realCubeNorm (gipSign k n) = (1 - 2 / (2 : ℝ) ^ k) ^ n :=
  (realCubeNorm_gipSign k n).trans (expect_gipSign k n)

/-- **BNS Power Discrepancy Bound for $\mathrm{GIP}_{k,n}$**: for `1 ≤ k`,
`boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype _) (gipBool k n) ^ (2 ^ k) ≤
  (1 - 2 / 2 ^ k) ^ n`. -/
theorem boolNofDiscrepancy_gipBool_pow_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool))
        (gipBool k n) ^ (2 ^ k) ≤
      (1 - 2 / (2 : ℝ) ^ k) ^ n := by
  rw [boolNofDiscrepancy_def]
  exact (nofDiscrepancy_uniform_pow_le_realCubeNorm hk (gipSign k n)).trans_eq
    (realCubeNorm_gipSign_eq k n)

/-- **Explicit BNS Exponential Discrepancy Bound for $\mathrm{GIP}_{k,n}$**: for `1 ≤ k`,
`boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype _) (gipBool k n) ≤
  Real.exp (-2 * n / 4 ^ k)`. -/
theorem boolNofDiscrepancy_gipBool_le_exp {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool))
        (gipBool k n) ≤
      Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k) := by
  have hnonneg : 0 ≤ 1 - 2 / (2 : ℝ) ^ k := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact le_self_pow₀ one_le_two (by omega)
  have h1 : (1 - 2 / (2 : ℝ) ^ k) ^ n ≤ Real.exp (-2 * (n : ℝ) / (2 : ℝ) ^ k) := by
    calc (1 - 2 / (2 : ℝ) ^ k) ^ n
        ≤ (Real.exp (-(2 / (2 : ℝ) ^ k))) ^ n :=
          pow_le_pow_left₀ hnonneg (Real.one_sub_le_exp_neg _) n
      _ = Real.exp ((n : ℝ) * -(2 / (2 : ℝ) ^ k)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-2 * (n : ℝ) / (2 : ℝ) ^ k) := by congr 1; ring
  have hpow_exp :
      Real.exp (-2 * (n : ℝ) / (2 : ℝ) ^ k) =
        (Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k)) ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [h4]
    push_cast
    field_simp
  have hpow :
      boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool))
          (gipBool k n) ^ (2 ^ k) ≤
        (Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k)) ^ (2 ^ k) :=
    (boolNofDiscrepancy_gipBool_pow_le hk n).trans (h1.trans_eq hpow_exp)
  exact le_of_pow_le_pow_left₀ (Nat.two_pow_pos k).ne' (Real.exp_pos _).le hpow

/-- Equivalent `2 ^ (2 * k - 1)` form of the BNS exponential discrepancy bound for `1 ≤ k`:
`boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype _) (gipBool k n) ≤
  Real.exp (-n / 2 ^ (2 * k - 1))`. -/
theorem boolNofDiscrepancy_gipBool_le_exp_two_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    boolNofDiscrepancy (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool))
        (gipBool k n) ≤
      Real.exp (-(n : ℝ) / (2 : ℝ) ^ (2 * k - 1)) := by
  have heq : -(n : ℝ) / (2 : ℝ) ^ (2 * k - 1) = -2 * (n : ℝ) / (4 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = 2 * (2 : ℝ) ^ (2 * k - 1) := by
      have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
      calc (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k := by norm_num
        _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ ((2 * k - 1) + 1) := by conv_lhs => rw [hk1]
        _ = 2 * (2 : ℝ) ^ (2 * k - 1) := by rw [pow_succ']
    rw [h4]
    field_simp
  rw [heq]
  exact boolNofDiscrepancy_gipBool_le_exp hk n

end GIPDiscrepancy

/-! ### $\Omega(n / 4^k)$ Deterministic and Randomized NOF Lower Bounds for GIP -/

section GIPLowerBounds

private lemma real_two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) real_two_le_exp_one
    _ = 1 := Real.log_exp 1

private lemma real_three_lt_exp_three_halves : (3 : ℝ) < Real.exp (3 / 2) := by
  have h34 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  rw [show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num, Real.exp_add]
  nlinarith

/-- **$\varepsilon$-Error Randomized NOF Lower Bound for $\mathrm{GIP}_{k,n}$**: if `1 ≤ k`,
`0 ≤ ε < 1 / 2`, and `gipBool k n` admits a $c$-bit public-coin randomized NOF protocol with error
at most `ε`, then `2 * n / (Real.log 2 * 4 ^ k) + Real.logb 2 (1 - 2 * ε) ≤ c`. -/
theorem hasRandomizedNOFComplexityWith_gipBool_lowerBound {k n c : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε < 1 / 2) (hf : HasRandomizedNOFComplexityWith (gipBool k n) ε c) :
    2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.logb 2 (1 - 2 * ε) ≤ (c : ℝ) := by
  have hdisc := two_pow_mul_boolNofDiscrepancy_ge_of_hasRandomizedNOFComplexityWith
    (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Bool)) hf
  have hexp := boolNofDiscrepancy_gipBool_le_exp hk n
  have h1 : 1 - 2 * ε ≤ (2 : ℝ) ^ c * Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k) :=
    hdisc.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hpos1 : 0 < 1 - 2 * ε := by linarith
  have hpos2 : 0 < (2 : ℝ) ^ c * Real.exp (-2 * (n : ℝ) / (4 : ℝ) ^ k) := by positivity
  have hlog := Real.log_le_log hpos1 h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
  rw [Real.logb]
  have hEq :
      ((c : ℝ) * Real.log 2 + -2 * (n : ℝ) / (4 : ℝ) ^ k) / Real.log 2 =
        (c : ℝ) - 2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) := by
    field_simp
    ring
  rw [hEq] at hdiv
  linarith

/-- **Randomized NOF Complexity Lower Bound for $\mathrm{GIP}_{k,n}$ (`k ≥ 2`)**:
for any `2 ≤ k` and `0 ≤ ε < 1 / 2`,
`2 * n / (Real.log 2 * 4 ^ k) + Real.logb 2 (1 - 2 * ε) ≤
  randomizedNOFComplexityWith (gipBool k n) ε`. -/
theorem randomizedNOFComplexityWith_gipBool_lowerBound {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.logb 2 (1 - 2 * ε) ≤
      (randomizedNOFComplexityWith (gipBool k n) ε : ℝ) := by
  rcases exists_hasRandomizedNOFComplexityWith_of_two_le hk (gipBool k n) hε0 with ⟨c₀, hc₀⟩
  let b : ℕ := Nat.ceil (2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.logb 2 (1 - 2 * ε))
  have hb : b ≤ randomizedNOFComplexityWith (gipBool k n) ε := by
    refine le_randomizedNOFComplexityWith_of_forall_not_computesWithError hc₀ fun c hc hcf ↦ ?_
    have hlog := hasRandomizedNOFComplexityWith_gipBool_lowerBound (by omega) hε hcf
    have hlt : (c : ℝ) < 2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.logb 2 (1 - 2 * ε) :=
      Nat.lt_ceil.mp hc
    linarith
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)

/-- **Deterministic NOF Lower Bound for $\mathrm{GIP}_{k,n}$**: for `1 ≤ k`, every $c$-bit
deterministic NOF protocol computing `gipBool k n` satisfies `2 * n ≤ 4 ^ k * c`. -/
theorem two_mul_le_four_pow_mul_of_hasNOFComplexity_gipBool {k n c : ℕ} (hk : 1 ≤ k)
    (hf : HasNOFComplexity (gipBool k n) c) :
    2 * n ≤ 4 ^ k * c := by
  have hr := hasRandomizedNOFComplexityWith_gipBool_lowerBound hk (ε := 0) (by norm_num)
    (hasRandomizedNOFComplexityWith_of_hasNOFComplexity hf le_rfl)
  simp only [mul_zero, sub_zero, Real.logb_one, add_zero] at hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 2 * (n : ℝ) ≤ (c : ℝ) * (Real.log 2 * (4 : ℝ) ^ k) :=
    (div_le_iff₀ (by positivity)).mp hr
  have hle : 2 * (n : ℝ) ≤ (4 : ℝ) ^ k * (c : ℝ) := by
    calc 2 * (n : ℝ) ≤ (c : ℝ) * (Real.log 2 * (4 : ℝ) ^ k) := hdiv
      _ ≤ (c : ℝ) * (1 * (4 : ℝ) ^ k) := by
          gcongr; exact real_log_two_le_one
      _ = (4 : ℝ) ^ k * (c : ℝ) := by ring
  exact_mod_cast hle

/-- **Deterministic NOF Complexity Lower Bound for $\mathrm{GIP}_{k,n}$ (`k ≥ 2`)**:
`2 * n ≤ 4 ^ k * nofComplexity (gipBool k n)`. -/
theorem two_mul_le_four_pow_mul_nofComplexity_gipBool {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 * n ≤ 4 ^ k * nofComplexity (gipBool k n) := by
  rcases exists_hasNOFComplexity_of_two_le hk (gipBool k n) with ⟨c₀, hc₀⟩
  have hmem : HasNOFComplexity (gipBool k n) (nofComplexity (gipBool k n)) :=
    Nat.sInf_mem (s := {c : ℕ | HasNOFComplexity (gipBool k n) c}) ⟨c₀, hc₀⟩
  exact two_mul_le_four_pow_mul_of_hasNOFComplexity_gipBool (by omega) hmem

/-- **Standard-Error ($1/3$) Randomized NOF Lower Bound for $\mathrm{GIP}_{k,n}$**: for `1 ≤ k`,
every $c$-bit public-coin NOF protocol computing `gipBool k n` with error at most `1 / 3` satisfies
`2 * n < 4 ^ k * (c + 2)`. -/
theorem two_mul_lt_four_pow_mul_of_hasRandomizedNOFComplexity_gipBool {k n c : ℕ} (hk : 1 ≤ k)
    (hf : HasRandomizedNOFComplexity (gipBool k n) c) :
    2 * n < 4 ^ k * (c + 2) := by
  have hr := hasRandomizedNOFComplexityWith_gipBool_lowerBound hk (ε := 1 / 3) (by norm_num)
    (hasRandomizedNOFComplexity_iff.mp hf)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : 1 - 2 * (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
  rw [hsub, Real.logb] at hr
  have hmul : 2 * (n : ℝ) / (4 : ℝ) ^ k + Real.log (3 : ℝ)⁻¹ ≤ (c : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hr hlog2_pos.le
    have hEq1 : (2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.log (3 : ℝ)⁻¹ / Real.log 2) *
        Real.log 2 = 2 * (n : ℝ) / (4 : ℝ) ^ k + Real.log (3 : ℝ)⁻¹ := by
      field_simp
    rwa [hEq1] at h1
  have hlog3 : -(3 / 2 : ℝ) < Real.log (3 : ℝ)⁻¹ := by
    rw [Real.log_inv]
    have hl : Real.log 3 < 3 / 2 := by
      calc Real.log 3 < Real.log (Real.exp (3 / 2)) :=
            Real.log_lt_log (by norm_num) real_three_lt_exp_three_halves
        _ = 3 / 2 := Real.log_exp (3 / 2)
    linarith
  have hlog_c : (c : ℝ) * Real.log 2 ≤ (c : ℝ) := by
    nlinarith [real_log_two_le_one, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hlt : 2 * (n : ℝ) / (4 : ℝ) ^ k < (c : ℝ) + 2 := by linarith
  have hlt_mul : 2 * (n : ℝ) < ((c : ℝ) + 2) * (4 : ℝ) ^ k :=
    (div_lt_iff₀ (by positivity)).mp hlt
  exact_mod_cast hlt_mul.trans_eq (mul_comm _ _)

/-- **Standard-Error ($1/3$) Randomized NOF Complexity Lower Bound for $\mathrm{GIP}_{k,n}$
(`k ≥ 2`)**: `2 * n < 4 ^ k * (randomizedNOFComplexity (gipBool k n) + 2)`. -/
theorem two_mul_lt_four_pow_mul_randomizedNOFComplexity_gipBool {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 * n < 4 ^ k * (randomizedNOFComplexity (gipBool k n) + 2) := by
  have h := randomizedNOFComplexityWith_gipBool_lowerBound hk n (ε := 1 / 3)
    (by norm_num) (by norm_num)
  rw [← randomizedNOFComplexity_def] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : 1 - 2 * (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
  rw [hsub, Real.logb] at h
  have hmul :
      2 * (n : ℝ) / (4 : ℝ) ^ k + Real.log (3 : ℝ)⁻¹ ≤
        (randomizedNOFComplexity (gipBool k n) : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right h hlog2_pos.le
    have hEq1 : (2 * (n : ℝ) / (Real.log 2 * (4 : ℝ) ^ k) + Real.log (3 : ℝ)⁻¹ / Real.log 2) *
        Real.log 2 = 2 * (n : ℝ) / (4 : ℝ) ^ k + Real.log (3 : ℝ)⁻¹ := by
      field_simp
    rwa [hEq1] at h1
  have hlog3 : -(3 / 2 : ℝ) < Real.log (3 : ℝ)⁻¹ := by
    rw [Real.log_inv]
    have hl : Real.log 3 < 3 / 2 := by
      calc Real.log 3 < Real.log (Real.exp (3 / 2)) :=
            Real.log_lt_log (by norm_num) real_three_lt_exp_three_halves
        _ = 3 / 2 := Real.log_exp (3 / 2)
    linarith
  have hlog_c :
      (randomizedNOFComplexity (gipBool k n) : ℝ) * Real.log 2 ≤
        (randomizedNOFComplexity (gipBool k n) : ℝ) := by
    nlinarith [real_log_two_le_one,
      (Nat.cast_nonneg (randomizedNOFComplexity (gipBool k n)) : (0 : ℝ) ≤ _)]
  have hlt : 2 * (n : ℝ) / (4 : ℝ) ^ k < (randomizedNOFComplexity (gipBool k n) : ℝ) + 2 := by
    linarith
  have hlt_mul :
      2 * (n : ℝ) < ((randomizedNOFComplexity (gipBool k n) : ℝ) + 2) * (4 : ℝ) ^ k :=
    (div_lt_iff₀ (by positivity)).mp hlt
  exact_mod_cast hlt_mul.trans_eq (mul_comm _ _)

end GIPLowerBounds

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate witness for `gipBool` and its NOF complexity bounds: at `k = 2, n = 0`,
`gipBool 2 0` is constant `false` with complexity `0` (while `2 * 0 ≤ 16 * 0` and `2 * 0 < 16 * 2`),
and at `k = 2, n = 17`, every `1 / 3`-error randomized `2`-party NOF protocol for `gipBool 2 17`
requires at least `1` bit of communication (`2 * 17 < 16 * (R + 2)` forces `R ≥ 1`). -/
example :
    nofComplexity (gipBool 2 0) = 0 ∧
      1 ≤ randomizedNOFComplexity (gipBool 2 17) := by
  refine ⟨?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero (nofComplexity_le_of_computes
      (P := { speaker := fun t _ ↦ Fin.elim0 t
              sendBit := fun t _ _ _ ↦ Fin.elim0 t
              out := fun _ ↦ false }) fun x ↦ ?_)
    simp [NOFProtocol.run_eq]
  · have h := two_mul_lt_four_pow_mul_randomizedNOFComplexity_gipBool (k := 2) (by norm_num) 17
    omega

end Witnesses

end PaperLib.CommunicationComplexity
