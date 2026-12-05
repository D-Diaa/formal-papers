module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Mixed-Radix Encoding, Carry-Free Freiman Isomorphisms, and Sharp Sphere Bases

This module develops anisotropic mixed-radix place-value encodings on finite coordinate boxes
`∏ i, {0, ..., d i - 1} ⊆ (Fin n → ℕ)`, proves the carry-free Freiman `s`-isomorphism theorem
(Tao–Vu, *Additive Combinatorics*, Definition 5.21 and Lemma 10.7), constructs Behrend's shifted
3-AP-free sphere subsets inside `Finset.Icc 1 N`, identifies `addRothNumber (Finset.Icc 1 N)` with
`rothNumberNat N`, and establishes the exact sharpness of the Behrend base `2 * d - 1` via an
explicit carry-induced three-term arithmetic progression on `Behrend.sphere 4 3 5` at the
sub-critical base `2 * d - 2 = 4`.

## Main declarations

* `Additive.PlaceRadix.mixedBox`, `Additive.PlaceRadix.mixedRadixWeight`,
  `Additive.PlaceRadix.mixedRadix_telescope`: Anisotropic digit boxes, place weights, and the
  exact mixed-radix telescope identity `1 + ∑ i, (b i - 1) * mixedRadixWeight b i = ∏ i, b i`.
* `Additive.PlaceRadix.mixedRadixEval`, `Additive.PlaceRadix.mixedRadixDigit`,
  `Additive.PlaceRadix.mixedRadixEquivRange`: Mixed-radix evaluation, digit extraction,
  signed `ℤ` carry-free uniqueness, and the bijection with `Finset.range (∏ i, b i)`.
* `Additive.PlaceRadix.sum_eq_of_sum_mixedRadixEval_eq`,
  `Additive.PlaceRadix.isAddFreimanIso_mixedRadixEval`,
  `Additive.PlaceRadix.threeAPFree_image_mixedRadixEval_iff`,
  `Additive.PlaceRadix.addRothNumber_image_mixedRadixEval`: Carry-free `s`-fold sum rigidity,
  `IsAddFreimanIso s` on `mixedBox d`, and `s = 2` invariance of `ThreeAPFree` and `addRothNumber`.
* `Additive.PlaceRadix.shiftedBehrendSet`, `Additive.PlaceRadix.addRothNumber_Icc_one`: Behrend's
  `[1, N]` shifted sphere subsets and `addRothNumber (Finset.Icc 1 N) = rothNumberNat N`.
* `Additive.PlaceRadix.not_threeAPFree_behrendMap_two_mul_sub_two`: Carry 3-AP `(6, 36, 66)`
  on `Behrend.sphere 4 3 5` at base `2 * 3 - 2 = 4`, proving sharpness of base `2 * d - 1`. -/

public section

open Finset Function
open scoped BigOperators Pointwise

namespace Additive.PlaceRadix

/-! ### 1. Anisotropic Coordinate Boxes and Mixed-Radix Place Weights -/
/-- The anisotropic coordinate box $\prod_{i < n} \{0, \dots, d_i - 1\}$ in $\mathbb{N}^n$. -/
@[expose] def mixedBox {n : ℕ} (d : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (d i)

/-- Definitional unfolding of `mixedBox`. -/
theorem mixedBox_def {n : ℕ} (d : Fin n → ℕ) :
    mixedBox d = Fintype.piFinset fun i ↦ Finset.range (d i) := rfl

/-- Coordinatewise membership characterization for `mixedBox`. -/
@[simp] theorem mem_mixedBox {n : ℕ} {d : Fin n → ℕ} {x : Fin n → ℕ} :
    x ∈ mixedBox d ↔ ∀ i, x i < d i := by
  simp only [mixedBox, Fintype.mem_piFinset, Finset.mem_range]

/-- The cardinality of `mixedBox d` is the product $\prod_{i < n} d_i$ of side lengths. -/
@[simp] theorem card_mixedBox {n : ℕ} (d : Fin n → ℕ) : #(mixedBox d) = ∏ i : Fin n, d i := by
  simp only [mixedBox, Fintype.card_piFinset, Finset.card_range]

/-- At constant side length $d$, `mixedBox` coincides with `Behrend.box n d`. -/
theorem mixedBox_const_eq_behrendBox (n d : ℕ) :
    mixedBox (fun _ : Fin n ↦ d) = Behrend.box n d := rfl

/-- Upward coordinatewise monotonicity of `mixedBox`. -/
theorem mixedBox_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    mixedBox d₁ ⊆ mixedBox d₂ := by
  intro x hx
  rw [mem_mixedBox] at hx ⊢
  exact fun i ↦ (hx i).trans_le (h i)

/-- The zero vector belongs to `mixedBox d` if and only if every side length is positive. -/
theorem zero_mem_mixedBox_iff {n : ℕ} {d : Fin n → ℕ} :
    (0 : Fin n → ℕ) ∈ mixedBox d ↔ ∀ i, 1 ≤ d i := by
  rw [mem_mixedBox]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.zero_apply]
  omega

/-- The zero vector belongs to `mixedBox d` whenever all side lengths satisfy `1 ≤ d i`. -/
theorem zero_mem_mixedBox {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) :
    (0 : Fin n → ℕ) ∈ mixedBox d := zero_mem_mixedBox_iff.mpr hd

/-- `mixedBox d` is nonempty if and only if every coordinate width satisfies `1 ≤ d i`. -/
theorem mixedBox_nonempty_iff {n : ℕ} {d : Fin n → ℕ} :
    (mixedBox d).Nonempty ↔ ∀ i, 1 ≤ d i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun hd ↦ ⟨0, zero_mem_mixedBox hd⟩⟩
  have hxi : x i < d i := mem_mixedBox.mp hx i
  omega

/-- `mixedBox d` is empty if and only if at least one coordinate width vanishes. -/
theorem mixedBox_eq_empty_iff {n : ℕ} {d : Fin n → ℕ} : mixedBox d = ∅ ↔ ∃ i, d i = 0 := by
  rw [← Finset.not_nonempty_iff_eq_empty, mixedBox_nonempty_iff]
  push Not
  refine exists_congr fun i ↦ ?_
  omega

/-- Splitting membership in `mixedBox` along `Fin.cons` at coordinate `0`. -/
theorem cons_mem_mixedBox_iff {n : ℕ} {d : Fin (n + 1) → ℕ} {x₀ : ℕ} {x : Fin n → ℕ} :
    Fin.cons x₀ x ∈ mixedBox d ↔ x₀ < d 0 ∧ x ∈ mixedBox (d ∘ Fin.succ) := by
  rw [mem_mixedBox, mem_mixedBox, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]

/-- Restricting a vector in `mixedBox d` to tail coordinates lands in `mixedBox (d ∘ Fin.succ)`. -/
theorem tail_mem_mixedBox {n : ℕ} {d : Fin (n + 1) → ℕ} {x : Fin (n + 1) → ℕ}
    (hx : x ∈ mixedBox d) :
    (x ∘ Fin.succ) ∈ mixedBox (d ∘ Fin.succ) := by
  rw [mem_mixedBox] at hx ⊢
  exact fun i ↦ hx i.succ

/-- The unit mixed box `mixedBox ![1, 1, 1]` is the singleton `{0}`. -/
theorem mixedBox_ones_eq_singleton_zero : mixedBox ![1, 1, 1] = {(0 : Fin 3 → ℕ)} := by
  ext x
  simp only [mem_mixedBox, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · ext i
    have hi := hx i
    fin_cases i
    · simpa using hi
    · simpa using hi
    · simpa using hi
  · rintro rfl i
    fin_cases i
    · decide
    · decide
    · decide

/-- `mixedBox ![2, 3, 5]` has cardinality `30` and contains `![1, 2, 4]`. -/
theorem card_mixedBox_two_three_five :
    #(mixedBox ![2, 3, 5]) = 30 ∧ ![1, 2, 4] ∈ mixedBox ![2, 3, 5] := by
  refine ⟨?_, ?_⟩
  · rw [card_mixedBox, Fin.prod_univ_three]
    norm_num
  · rw [mem_mixedBox]
    decide

/-- Boundary sharpness for `mixedBox`: reaching `d i` in a single coordinate exits the box. -/
theorem notMem_mixedBox_at_upper_bound :
    ![2, 0, 0] ∉ mixedBox ![2, 3, 5] ∧ mixedBox ![2, 0, 5] = ∅ := by
  refine ⟨?_, mixedBox_eq_empty_iff.mpr ⟨1, rfl⟩⟩
  rw [mem_mixedBox]
  intro h
  have h0 := h 0
  simp only [Matrix.cons_val_zero] at h0
  omega

/-- The anisotropic mixed-radix place weight $w_b(i) = \prod_{j < i} b_j$. -/
@[expose] def mixedRadixWeight {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), b j

/-- Definitional unfolding of `mixedRadixWeight`. -/
theorem mixedRadixWeight_def {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    mixedRadixWeight b i = ∏ j ∈ Finset.univ.filter (· < i), b j := rfl

/-- Reformulation of `mixedRadixWeight` as the product over the open initial segment `Iio i`. -/
theorem mixedRadixWeight_eq_prod_Iio {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    mixedRadixWeight b i = ∏ j ∈ Finset.Iio i, b j := by
  rw [mixedRadixWeight_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]

/-- The `0`-th mixed-radix place weight is always `1`. -/
@[simp] theorem mixedRadixWeight_zero {n : ℕ} (b : Fin (n + 1) → ℕ) :
    mixedRadixWeight b 0 = 1 := by
  rw [mixedRadixWeight_eq_prod_Iio]
  have hIio : (Finset.Iio (0 : Fin (n + 1))) = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.zero_le j
  rw [hIio, Finset.prod_empty]

/-- Inductive shift of `mixedRadixWeight` along `Fin.succ`:
`mixedRadixWeight b i.succ = b 0 * mixedRadixWeight (b ∘ Fin.succ) i`. -/
@[simp] theorem mixedRadixWeight_succ {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin n) :
    mixedRadixWeight b i.succ = b 0 * mixedRadixWeight (b ∘ Fin.succ) i := by
  rw [mixedRadixWeight_eq_prod_Iio, mixedRadixWeight_eq_prod_Iio]
  have hset : Finset.Iio i.succ = insert 0 ((Finset.Iio i).map (Fin.succEmb n)) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [Fin.succ_ne_zero]
    · simp only [Fin.succ_lt_succ_iff, Fin.succ_ne_zero, Fin.succ_inj, exists_eq_right, false_or]
  have hnotMem : (0 : Fin (n + 1)) ∉ (Finset.Iio i).map (Fin.succEmb n) := by
    simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false, exists_false,
      not_false_eq_true]
  rw [hset, Finset.prod_insert hnotMem, Finset.prod_map]
  rfl

/-- Prefix restriction of `mixedRadixWeight` along `Fin.castSucc`. -/
@[simp] theorem mixedRadixWeight_castSucc {n : ℕ} (b : Fin (n + 1) → ℕ) (i : Fin n) :
    mixedRadixWeight b (Fin.castSucc i) = mixedRadixWeight (b ∘ Fin.castSucc) i := by
  rw [mixedRadixWeight_eq_prod_Iio, mixedRadixWeight_eq_prod_Iio]
  have hset : Finset.Iio (Fin.castSucc i) = (Finset.Iio i).map Fin.castSuccEmb := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_map, Fin.coe_castSuccEmb]
    refine ⟨fun hj ↦ ⟨⟨j, lt_trans hj i.isLt⟩, hj, rfl⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr hk
  rw [hset, Finset.prod_map]
  rfl

/-- At the top coordinate `Fin.last n`, `mixedRadixWeight` equals the prefix product. -/
@[simp] theorem mixedRadixWeight_last {n : ℕ} (b : Fin (n + 1) → ℕ) :
    mixedRadixWeight b (Fin.last n) = ∏ i : Fin n, b (Fin.castSucc i) := by
  rw [mixedRadixWeight_eq_prod_Iio]
  have hset : Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ Fin.castSucc_lt_last k⟩
  rw [hset, Finset.prod_map]
  rfl

/-- For a constant base $B$, the mixed-radix weight reduces to the pure power $B^i$. -/
theorem mixedRadixWeight_const {n : ℕ} (B : ℕ) (i : Fin n) :
    mixedRadixWeight (fun _ : Fin n ↦ B) i = B ^ (i : ℕ) := by
  rw [mixedRadixWeight_eq_prod_Iio, Finset.prod_const, Fin.card_Iio]

/-- Every place weight is at least `1` when all radices satisfy `1 ≤ b j`. -/
theorem one_le_mixedRadixWeight {n : ℕ} {b : Fin n → ℕ} (hb : ∀ j, 1 ≤ b j) (i : Fin n) :
    1 ≤ mixedRadixWeight b i := by
  rw [mixedRadixWeight_def]
  exact Finset.one_le_prod fun j _ ↦ hb j

/-- Strict positivity of `mixedRadixWeight` when all radices are positive. -/
theorem mixedRadixWeight_pos {n : ℕ} {b : Fin n → ℕ} (hb : ∀ j, 1 ≤ b j) (i : Fin n) :
    0 < mixedRadixWeight b i :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_mixedRadixWeight hb i)

/-- Coordinatewise monotonicity of `mixedRadixWeight` with respect to the base vector `b`. -/
theorem mixedRadixWeight_mono {n : ℕ} {b₁ b₂ : Fin n → ℕ} (h : ∀ j, b₁ j ≤ b₂ j) (i : Fin n) :
    mixedRadixWeight b₁ i ≤ mixedRadixWeight b₂ i := by
  rw [mixedRadixWeight_def, mixedRadixWeight_def]
  exact Finset.prod_le_prod fun j _ ↦ h j

/-- The place weights for radices `![2, 3, 5]` are `1`, `2`, and `6`. -/
theorem mixedRadixWeight_two_three_five : mixedRadixWeight ![2, 3, 5] 0 = 1 ∧
      mixedRadixWeight ![2, 3, 5] 1 = 2 ∧
      mixedRadixWeight ![2, 3, 5] 2 = 6 := by
  refine ⟨mixedRadixWeight_zero _, ?_, ?_⟩
  · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, mixedRadixWeight_succ,
      mixedRadixWeight_zero]
    norm_num
  · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, mixedRadixWeight_succ,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, mixedRadixWeight_succ,
      mixedRadixWeight_zero]
    norm_num

/-- **Exact Mixed-Radix Telescope Identity**: for positive radices $b_i \ge 1$,
$1 + \sum_{i < n} (b_i - 1) w_b(i) = \prod_{i < n} b_i$. -/
theorem mixedRadix_telescope {n : ℕ} {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) :
    1 + ∑ i : Fin n, (b i - 1) * mixedRadixWeight b i = ∏ i : Fin n, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, mixedRadixWeight_zero, mul_one]
    have hb0 : 1 + (b 0 - 1) = b 0 := by
      have h0 := hb 0
      omega
    have htail : ∑ i : Fin n, (b i.succ - 1) * mixedRadixWeight b i.succ =
          b 0 * ∑ i : Fin n, ((b ∘ Fin.succ) i - 1) * mixedRadixWeight (b ∘ Fin.succ) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mixedRadixWeight_succ, Function.comp_apply]
      ring
    rw [← add_assoc, hb0, htail]
    have hfactor :
        b 0 + b 0 * ∑ i : Fin n, ((b ∘ Fin.succ) i - 1) * mixedRadixWeight (b ∘ Fin.succ) i =
          b 0 * (1 + ∑ i : Fin n, ((b ∘ Fin.succ) i - 1) * mixedRadixWeight (b ∘ Fin.succ) i) := by
      ring
    rw [hfactor, ih (b := b ∘ Fin.succ) (fun i ↦ hb i.succ)]
    rfl

/-- Strict upper bound for the maximal digit evaluation from the telescope identity. -/
theorem sum_pred_mul_mixedRadixWeight_lt_prod {n : ℕ} {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∑ i : Fin n, (b i - 1) * mixedRadixWeight b i < ∏ i : Fin n, b i := by
  have htel := mixedRadix_telescope hb
  omega

/-- The telescope identity at `b = ![2, 3, 5]`:
`1 + (1 * 1 + 2 * 2 + 4 * 6) = 30 = 2 * 3 * 5`. -/
theorem mixedRadix_telescope_two_three_five :
    1 + ∑ i : Fin 3, (![2, 3, 5] i - 1) * mixedRadixWeight ![2, 3, 5] i = 30 := by
  have hb : ∀ i : Fin 3, 1 ≤ ![2, 3, 5] i := by
    decide
  rw [mixedRadix_telescope hb, Fin.prod_univ_three]
  norm_num

/-- Sharpness of the positivity hypothesis `∀ i, 1 ≤ b i` in `mixedRadix_telescope`:
when `b = ![0, 2]`, the left-hand side equals `1` whereas `∏ i, b i = 0`. -/
theorem mixedRadix_telescope_zero_base_ne :
    1 + ∑ i : Fin 2, (![0, 2] i - 1) * mixedRadixWeight ![0, 2] i ≠
      ∏ i : Fin 2, ![0, 2] i := by
  rw [Fin.sum_univ_two, Fin.prod_univ_two, mixedRadixWeight_zero]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, mixedRadixWeight_succ,
    mixedRadixWeight_zero]
  norm_num

/-! ### 2. Mixed-Radix Digit Homomorphism, Signed Uniqueness, and Exact Box Bijection -/
/-- The anisotropic mixed-radix evaluation homomorphism sending $x \in \mathbb{N}^n$ to
$\sum_{i < n} x_i w_b(i)$. -/
@[expose] def mixedRadixEval {n : ℕ} (b : Fin n → ℕ) : (Fin n → ℕ) →+ ℕ where
  toFun x := ∑ i : Fin n, x i * mixedRadixWeight b i
  map_zero' := by simp
  map_add' x y := by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Definitional unfolding of `mixedRadixEval`. -/
theorem mixedRadixEval_def {n : ℕ} (b : Fin n → ℕ) (x : Fin n → ℕ) :
    mixedRadixEval b x = ∑ i : Fin n, x i * mixedRadixWeight b i := rfl

/-- At a constant radix $B$, `mixedRadixEval` coincides with Mathlib's `Behrend.map B`. -/
theorem mixedRadixEval_const_eq_behrendMap (n B : ℕ) :
    mixedRadixEval (fun _ : Fin n ↦ B) = Behrend.map B := by
  refine AddMonoidHom.ext fun x ↦ ?_
  rw [mixedRadixEval_def, Behrend.map_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mixedRadixWeight_const]

/-- Coordinatewise monotonicity of `mixedRadixEval b` on `Fin n → ℕ`. -/
theorem mixedRadixEval_mono {n : ℕ} (b : Fin n → ℕ) : Monotone (mixedRadixEval b) := by
  intro x y hxy
  rw [mixedRadixEval_def, mixedRadixEval_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hxy i)

/-- Evaluation of `mixedRadixEval` in dimension `0` is identically `0`. -/
@[simp] theorem mixedRadixEval_fin_zero (b : Fin 0 → ℕ) (x : Fin 0 → ℕ) :
    mixedRadixEval b x = 0 := by simp [mixedRadixEval_def]

/-- Horner step expansion of `mixedRadixEval` along `Fin.succ`:
`mixedRadixEval b x = x 0 + b 0 * mixedRadixEval (b ∘ Fin.succ) (x ∘ Fin.succ)`. -/
theorem mixedRadixEval_succ {n : ℕ} (b : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ) :
    mixedRadixEval b x = x 0 + b 0 * mixedRadixEval (b ∘ Fin.succ) (x ∘ Fin.succ) := by
  rw [mixedRadixEval_def, mixedRadixEval_def, Fin.sum_univ_succ, mixedRadixWeight_zero, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mixedRadixWeight_succ, Function.comp_apply]
  ring

/-- Horner step evaluation on `Fin.cons`. -/
@[simp] theorem mixedRadixEval_cons {n : ℕ} (b : Fin (n + 1) → ℕ) (x₀ : ℕ) (x : Fin n → ℕ) :
    mixedRadixEval b (Fin.cons x₀ x) = x₀ + b 0 * mixedRadixEval (b ∘ Fin.succ) x := by
  rw [mixedRadixEval_succ]
  simp only [Fin.cons_zero]
  rfl

/-- Least-significant residue of `mixedRadixEval` modulo `b 0`. -/
theorem mixedRadixEval_mod_zero {n : ℕ} (b : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ) :
    mixedRadixEval b x % b 0 = x 0 % b 0 := by
  rw [mixedRadixEval_succ, mul_comm (b 0), Nat.add_mul_mod_self_right]

/-- Exact quotient of `mixedRadixEval` upon dividing by `b 0` when `x 0 < b 0`. -/
theorem mixedRadixEval_div_zero {n : ℕ} (b : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ)
    (hx₀ : x 0 < b 0) :
    mixedRadixEval b x / b 0 = mixedRadixEval (b ∘ Fin.succ) (x ∘ Fin.succ) := by
  have hb₀ : 0 < b 0 := Nat.zero_lt_of_lt hx₀
  rw [mixedRadixEval_succ, mul_comm (b 0), Nat.add_mul_div_right _ _ hb₀,
    Nat.div_eq_of_lt hx₀, zero_add]

/-- Every vector in `mixedBox d` evaluates to at most `∑ i, (d i - 1) * mixedRadixWeight b i`. -/
theorem mixedRadixEval_le_of_mem_mixedBox {n : ℕ} {d b : Fin n → ℕ} {x : Fin n → ℕ}
    (hx : x ∈ mixedBox d) :
    mixedRadixEval b x ≤ ∑ i : Fin n, (d i - 1) * mixedRadixWeight b i := by
  rw [mixedRadixEval_def]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (mem_mixedBox.mp hx i))

/-- Whenever `∀ i, d i ≤ b i`, every `x ∈ mixedBox d` satisfies
`mixedRadixEval b x < ∏ i, b i`. -/
theorem mixedRadixEval_lt_prod_of_mem_mixedBox {n : ℕ} {d b : Fin n → ℕ}
    (hdb : ∀ i, d i ≤ b i) {x : Fin n → ℕ} (hx : x ∈ mixedBox d) :
    mixedRadixEval b x < ∏ i : Fin n, b i := by
  have hb : ∀ i, 1 ≤ b i := by
    intro i
    have hxi : x i < d i := mem_mixedBox.mp hx i
    have hdi : d i ≤ b i := hdb i
    omega
  have hle1 : mixedRadixEval b x ≤ ∑ i : Fin n, (d i - 1) * mixedRadixWeight b i :=
    mixedRadixEval_le_of_mem_mixedBox hx
  have hle2 : ∑ i : Fin n, (d i - 1) * mixedRadixWeight b i ≤
        ∑ i : Fin n, (b i - 1) * mixedRadixWeight b i := by
    refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ ?_
    have hdi := hdb i
    omega
  exact (hle1.trans hle2).trans_lt (sum_pred_mul_mixedRadixWeight_lt_prod hb)

/-- `mixedRadixEval b` maps `mixedBox d` into `Finset.range (∏ i, b i)` when `∀ i, d i ≤ b i`. -/
theorem mapsTo_mixedRadixEval_range {n : ℕ} {d b : Fin n → ℕ} (hdb : ∀ i, d i ≤ b i) :
    Set.MapsTo (mixedRadixEval b) (mixedBox d : Set (Fin n → ℕ))
      (Finset.range (∏ i : Fin n, b i) : Set ℕ) := by
  intro x hx
  rw [Finset.mem_coe, Finset.mem_range]
  exact mixedRadixEval_lt_prod_of_mem_mixedBox hdb (Finset.mem_coe.mp hx)

/-- Finset image containment of `mixedBox d` inside `Finset.range (∏ i, b i)`. -/
theorem image_mixedRadixEval_subset_range {n : ℕ} {d b : Fin n → ℕ} (hdb : ∀ i, d i ≤ b i) :
    (mixedBox d).image (mixedRadixEval b) ⊆ Finset.range (∏ i : Fin n, b i) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_range]
  exact mixedRadixEval_lt_prod_of_mem_mixedBox hdb hx

/-- **Signed Carry-Free Uniqueness in `ℤ`**: if an integer digit vector `c : Fin n → ℤ`
satisfies `|c i| < b i` for every `i` and `∑ i, c i * mixedRadixWeight b i = 0`, then
`c i = 0` for all `i`. -/
theorem eq_zero_of_abs_lt_of_sum_mul_mixedRadixWeight_eq_zero {n : ℕ} {b : Fin n → ℕ}
    {c : Fin n → ℤ} (hc : ∀ i, |c i| < (b i : ℤ))
    (hsum : ∑ i : Fin n, c i * (mixedRadixWeight b i : ℤ) = 0) :
    ∀ i, c i = 0 := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    have hb0 : (0 : ℤ) < (b 0 : ℤ) := lt_of_le_of_lt (abs_nonneg (c 0)) (hc 0)
    let Q : ℤ := ∑ i : Fin n, c i.succ * (mixedRadixWeight (b ∘ Fin.succ) i : ℤ)
    have hsplit : c 0 + (b 0 : ℤ) * Q = 0 := by
      have hs := hsum
      rw [Fin.sum_univ_succ, mixedRadixWeight_zero, Nat.cast_one, mul_one] at hs
      have htail : ∑ i : Fin n, c i.succ * (mixedRadixWeight b i.succ : ℤ) = (b 0 : ℤ) * Q := by
        dsimp only [Q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mixedRadixWeight_succ, Nat.cast_mul]
        ring
      rwa [htail] at hs
    have hQ : Q = 0 := by
      by_contra hQne
      have hQabs : (1 : ℤ) ≤ |Q| := Int.one_le_abs hQne
      have hc0_eq : c 0 = -((b 0 : ℤ) * Q) := by linarith
      have habs_eq : |c 0| = (b 0 : ℤ) * |Q| := by
        rw [hc0_eq, abs_neg, abs_mul, abs_of_pos hb0]
      have hge : (b 0 : ℤ) ≤ |c 0| := by
        rw [habs_eq]
        nlinarith
      exact not_lt_of_ge hge (hc 0)
    have hc0 : c 0 = 0 := by
      rw [hQ, mul_zero, add_zero] at hsplit
      exact hsplit
    exact fun i ↦ Fin.cases hc0 (ih (fun j ↦ hc j.succ) hQ) i

/-- Digit-wise equality of two nonnegative vectors bounded below `b` with equal evaluation. -/
theorem eq_of_lt_of_mixedRadixEval_eq {n : ℕ} {b x y : Fin n → ℕ}
    (hx : ∀ i, x i < b i) (hy : ∀ i, y i < b i)
    (heval : mixedRadixEval b x = mixedRadixEval b y) :
    x = y := by
  let c : Fin n → ℤ := fun i ↦ (x i : ℤ) - (y i : ℤ)
  have hc_abs : ∀ i, |c i| < (b i : ℤ) := by
    intro i
    dsimp only [c]
    rw [abs_lt]
    have hxi : (x i : ℤ) < (b i : ℤ) := Nat.cast_lt.mpr (hx i)
    have hyi : (y i : ℤ) < (b i : ℤ) := Nat.cast_lt.mpr (hy i)
    have hx0 : (0 : ℤ) ≤ (x i : ℤ) := Nat.cast_nonneg _
    have hy0 : (0 : ℤ) ≤ (y i : ℤ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hc_sum : ∑ i : Fin n, c i * (mixedRadixWeight b i : ℤ) = 0 := by
    have hevalZ : (mixedRadixEval b x : ℤ) = (mixedRadixEval b y : ℤ) :=
      congr_arg Nat.cast heval
    rw [mixedRadixEval_def, mixedRadixEval_def] at hevalZ
    push_cast at hevalZ
    have hsub : ∑ i : Fin n, c i * (mixedRadixWeight b i : ℤ) =
          (∑ i : Fin n, (x i : ℤ) * (mixedRadixWeight b i : ℤ)) -
            ∑ i : Fin n, (y i : ℤ) * (mixedRadixWeight b i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      ring
    rw [hsub, hevalZ, sub_self]
  have hc0 := eq_zero_of_abs_lt_of_sum_mul_mixedRadixWeight_eq_zero hc_abs hc_sum
  ext i
  have hci : (x i : ℤ) - (y i : ℤ) = 0 := hc0 i
  omega

/-- Whenever `∀ i, d i ≤ b i`, `mixedRadixEval b` is injective on `mixedBox d`. -/
theorem injOn_mixedRadixEval {n : ℕ} {d b : Fin n → ℕ} (hdb : ∀ i, d i ≤ b i) :
    Set.InjOn (mixedRadixEval b) (mixedBox d : Set (Fin n → ℕ)) := by
  intro x hx y hy heval
  have hxb : ∀ i, x i < b i := fun i ↦ (mem_mixedBox.mp (Finset.mem_coe.mp hx) i).trans_le (hdb i)
  have hyb : ∀ i, y i < b i := fun i ↦ (mem_mixedBox.mp (Finset.mem_coe.mp hy) i).trans_le (hdb i)
  exact eq_of_lt_of_mixedRadixEval_eq hxb hyb heval

/-- Explicit mixed-radix digit extraction sending $m \in \mathbb{N}$ to the coordinate vector
$i \mapsto \lfloor m / w_b(i) \rfloor \bmod b_i$. -/
@[expose] def mixedRadixDigit {n : ℕ} (b : Fin n → ℕ) (m : ℕ) : Fin n → ℕ :=
  fun i ↦ (m / mixedRadixWeight b i) % b i

/-- Definitional unfolding of `mixedRadixDigit`. -/
theorem mixedRadixDigit_def {n : ℕ} (b : Fin n → ℕ) (m : ℕ) (i : Fin n) :
    mixedRadixDigit b m i = (m / mixedRadixWeight b i) % b i := rfl

/-- At coordinate `0`, `mixedRadixDigit` extracts `m % b 0`. -/
@[simp] theorem mixedRadixDigit_zero {n : ℕ} (b : Fin (n + 1) → ℕ) (m : ℕ) :
    mixedRadixDigit b m 0 = m % b 0 := by
  rw [mixedRadixDigit_def, mixedRadixWeight_zero, Nat.div_one]

/-- At successor coordinates, `mixedRadixDigit` shifts `m` to `m / b 0` on tail radices. -/
@[simp] theorem mixedRadixDigit_succ {n : ℕ} (b : Fin (n + 1) → ℕ) (m : ℕ) (i : Fin n) :
    mixedRadixDigit b m i.succ = mixedRadixDigit (b ∘ Fin.succ) (m / b 0) i := by
  rw [mixedRadixDigit_def, mixedRadixDigit_def, mixedRadixWeight_succ, ← Nat.div_div_eq_div_mul,
    Function.comp_apply]

/-- For positive radices, `mixedRadixDigit b m` always lies inside `mixedBox b`. -/
theorem mixedRadixDigit_mem_mixedBox {n : ℕ} {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) (m : ℕ) :
    mixedRadixDigit b m ∈ mixedBox b := by
  rw [mem_mixedBox]
  exact fun i ↦ Nat.mod_lt _ (hb i)

/-- Left-inverse identity: decoding `mixedRadixEval b x` recovers every `x ∈ mixedBox b`. -/
@[simp] theorem mixedRadixDigit_mixedRadixEval {n : ℕ} {b : Fin n → ℕ} {x : Fin n → ℕ}
    (hx : x ∈ mixedBox b) :
    mixedRadixDigit b (mixedRadixEval b x) = x := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    have hx0 : x 0 < b 0 := mem_mixedBox.mp hx 0
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [mixedRadixDigit_zero, mixedRadixEval_mod_zero, Nat.mod_eq_of_lt hx0]
    · rw [mixedRadixDigit_succ, mixedRadixEval_div_zero b x hx0]
      exact congr_fun (ih (tail_mem_mixedBox hx)) j

/-- Right-inverse identity: evaluating `mixedRadixDigit b m` recovers every `m < ∏ i, b i`
when `∀ i, 1 ≤ b i`. -/
theorem mixedRadixEval_mixedRadixDigit {n : ℕ} {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i)
    {m : ℕ} (hm : m < ∏ i : Fin n, b i) :
    mixedRadixEval b (mixedRadixDigit b m) = m := by
  induction n generalizing m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hm
    have hm0 : m = 0 := by omega
    rw [hm0, mixedRadixEval_fin_zero]
  | succ n ih =>
    rw [Fin.prod_univ_succ] at hm
    have hm_div : m / b 0 < ∏ i : Fin n, (b ∘ Fin.succ) i := by
      rw [Nat.div_lt_iff_lt_mul (hb 0), mul_comm]
      exact hm
    rw [mixedRadixEval_succ, mixedRadixDigit_zero]
    have htail : (mixedRadixDigit b m ∘ Fin.succ) = mixedRadixDigit (b ∘ Fin.succ) (m / b 0) :=
      funext fun j ↦ mixedRadixDigit_succ b m j
    rw [htail, ih (b := b ∘ Fin.succ) (fun i ↦ hb i.succ) hm_div, Nat.mod_add_div]

/-- Explicit equivalence between `{x // x ∈ mixedBox b}` and `{m // m ∈ Finset.range (∏ i, b i)}`
for positive radices `∀ i, 1 ≤ b i`. -/
@[expose] def mixedRadixEquivRange {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 1 ≤ b i) :
    {x // x ∈ mixedBox b} ≃ {m // m ∈ Finset.range (∏ i : Fin n, b i)} where
  toFun x := ⟨mixedRadixEval b x.1,
    Finset.mem_range.mpr (mixedRadixEval_lt_prod_of_mem_mixedBox (fun _ ↦ le_rfl) x.2)⟩
  invFun m := ⟨mixedRadixDigit b m.1, mixedRadixDigit_mem_mixedBox hb m.1⟩
  left_inv x := Subtype.ext (mixedRadixDigit_mixedRadixEval x.2)
  right_inv m := Subtype.ext (mixedRadixEval_mixedRadixDigit hb (Finset.mem_range.mp m.2))

/-- Definitional unfolding of `mixedRadixEquivRange`. -/
theorem mixedRadixEquivRange_def {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 1 ≤ b i)
    (x : {x // x ∈ mixedBox b}) :
    ((mixedRadixEquivRange b hb x : {m // m ∈ Finset.range (∏ i : Fin n, b i)}) : ℕ) =
      mixedRadixEval b x.1 := rfl

/-- Coerced forward evaluation of `mixedRadixEquivRange`. -/
@[simp] theorem coe_mixedRadixEquivRange_apply {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 1 ≤ b i)
    (x : {x // x ∈ mixedBox b}) :
    ((mixedRadixEquivRange b hb x : {m // m ∈ Finset.range (∏ i : Fin n, b i)}) : ℕ) =
      mixedRadixEval b x.1 := rfl

/-- Coerced inverse evaluation of `mixedRadixEquivRange`. -/
@[simp] theorem coe_mixedRadixEquivRange_symm_apply {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 1 ≤ b i)
    (m : {m // m ∈ Finset.range (∏ i : Fin n, b i)}) :
    (((mixedRadixEquivRange b hb).symm m : {x // x ∈ mixedBox b}) : Fin n → ℕ) =
      mixedRadixDigit b m.1 := rfl

/-- `mixedRadixEval b` restricts to a set bijection between `mixedBox b` and
`Finset.range (∏ i, b i)` for every base vector `b : Fin n → ℕ`. -/
theorem bijOn_mixedRadixEval_mixedBox {n : ℕ} (b : Fin n → ℕ) :
    Set.BijOn (mixedRadixEval b) (mixedBox b : Set (Fin n → ℕ))
      (Finset.range (∏ i : Fin n, b i) : Set ℕ) := by
  refine ⟨mapsTo_mixedRadixEval_range (fun _ ↦ le_rfl),
    injOn_mixedRadixEval (fun _ ↦ le_rfl), ?_⟩
  intro m hm
  rw [Finset.mem_coe, Finset.mem_range] at hm
  have hb : ∀ i, 1 ≤ b i := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hb0 : b i = 0 := by omega
    have hprod : ∏ j : Fin n, b j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hb0
    omega
  exact ⟨mixedRadixDigit b m, Finset.mem_coe.mpr (mixedRadixDigit_mem_mixedBox hb m),
    mixedRadixEval_mixedRadixDigit hb hm⟩

/-- Exact finset image identity:
`(mixedBox b).image (mixedRadixEval b) = Finset.range (∏ i, b i)`. -/
@[simp] theorem image_mixedRadixEval_mixedBox {n : ℕ} (b : Fin n → ℕ) :
    (mixedBox b).image (mixedRadixEval b) = Finset.range (∏ i : Fin n, b i) := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact (bijOn_mixedRadixEval_mixedBox b).image_eq

/-- Decoding `23` in mixed radix `![2, 3, 5]` yields `![1, 2, 3]` and re-evaluates to `23`
(`1 * 1 + 2 * 2 + 3 * 6 = 23`). -/
theorem mixedRadixDigit_eval_witness_twenty_three : mixedRadixDigit ![2, 3, 5] 23 = ![1, 2, 3] ∧
      mixedRadixEval ![2, 3, 5] ![1, 2, 3] = 23 := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · decide
    · decide
    · decide
  · rw [mixedRadixEval_def, Fin.sum_univ_three]
    obtain ⟨hw0, hw1, hw2⟩ := mixedRadixWeight_two_three_five
    rw [hw0, hw1, hw2]
    norm_num

/-- `mixedBox ![2, 3]` maps onto `Finset.range 6` under `mixedRadixEval ![2, 3]`. -/
theorem image_mixedRadixEval_two_three :
    (mixedBox ![2, 3]).image (mixedRadixEval ![2, 3]) = Finset.range 6 := by
  rw [image_mixedRadixEval_mixedBox, Fin.prod_univ_two]
  norm_num

/-- Boundary sharpness for `mixedRadixEval_mixedRadixDigit`: at `m = ∏ i, b i = 6` for
`b = ![2, 3]`, digit wrap-around reduces `6` to `![0, 0]`, which evaluates to `0 ≠ 6`. -/
theorem mixedRadixEval_mixedRadixDigit_ne_at_prod : mixedRadixDigit ![2, 3] 6 = ![0, 0] ∧
      mixedRadixEval ![2, 3] (mixedRadixDigit ![2, 3] 6) ≠ 6 := by
  have hdig : mixedRadixDigit ![2, 3] 6 = ![0, 0] := by
    decide
  refine ⟨hdig, ?_⟩
  rw [hdig, mixedRadixEval_def, Fin.sum_univ_two]
  norm_num

/-! ### 3. Carry-Free Freiman `s`-Isomorphism Theorem (Tao–Vu Definition 5.21 & Lemma 10.7) -/
private lemma le_of_mul_sub_one_lt {s d b : ℕ} (hs : 1 ≤ s) (h : s * (d - 1) < b) :
    d ≤ b := by
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · exact Nat.zero_le b
  · have hmul : 1 * (d - 1) ≤ s * (d - 1) := Nat.mul_le_mul_right (d - 1) hs
    omega

private lemma two_mul_sub_one_lt_of_le {d b : ℕ} (hd : 1 ≤ d) (hb : 2 * d - 1 ≤ b) :
    2 * (d - 1) < b := by omega

/-- **Carry-Free Coordinatewise `s`-Fold Sum Rigidity**: if `∀ i, s * (d i - 1) < b i` and two
`s`-tuples `u, v : Fin s → (Fin n → ℕ)` in `mixedBox d` have equal `mixedRadixEval b` sums, then
their vector sums in `Fin n → ℕ` are equal coordinatewise. -/
theorem sum_eq_of_sum_mixedRadixEval_eq {n s : ℕ} {d b : Fin n → ℕ}
    (hcarry : ∀ i, s * (d i - 1) < b i)
    {u v : Fin s → (Fin n → ℕ)}
    (hu : ∀ k, u k ∈ mixedBox d) (hv : ∀ k, v k ∈ mixedBox d)
    (hsum : ∑ k : Fin s, mixedRadixEval b (u k) = ∑ k : Fin s, mixedRadixEval b (v k)) :
    ∑ k : Fin s, u k = ∑ k : Fin s, v k := by
  have hbound : ∀ (w : Fin s → (Fin n → ℕ)), (∀ k, w k ∈ mixedBox d) →
        ∀ i, ∑ k : Fin s, w k i ≤ s * (d i - 1) := by
    intro w hw i
    calc
      ∑ k : Fin s, w k i ≤ ∑ _k : Fin s, (d i - 1) :=
        Finset.sum_le_sum fun k _ ↦ Nat.le_sub_one_of_lt (mem_mixedBox.mp (hw k) i)
      _ = s * (d i - 1) := by simp [Finset.sum_const, smul_eq_mul]
  let c : Fin n → ℤ := fun i ↦ (∑ k : Fin s, u k i : ℕ) - (∑ k : Fin s, v k i : ℕ)
  have hc_abs : ∀ i, |c i| < (b i : ℤ) := by
    intro i
    dsimp only [c]
    rw [abs_lt]
    have hubZ : ((∑ k : Fin s, u k i : ℕ) : ℤ) < (b i : ℤ) :=
      Nat.cast_lt.mpr ((hbound u hu i).trans_lt (hcarry i))
    have hvbZ : ((∑ k : Fin s, v k i : ℕ) : ℤ) < (b i : ℤ) :=
      Nat.cast_lt.mpr ((hbound v hv i).trans_lt (hcarry i))
    have hu0 : (0 : ℤ) ≤ ((∑ k : Fin s, u k i : ℕ) : ℤ) := Nat.cast_nonneg _
    have hv0 : (0 : ℤ) ≤ ((∑ k : Fin s, v k i : ℕ) : ℤ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hc_sum : ∑ i : Fin n, c i * (mixedRadixWeight b i : ℤ) = 0 := by
    have heval : ∀ w : Fin s → (Fin n → ℕ),
        ∑ k : Fin s, mixedRadixEval b (w k) =
          ∑ i : Fin n, (∑ k : Fin s, w k i) * mixedRadixWeight b i := by
      intro w
      rw [← map_sum (mixedRadixEval b), mixedRadixEval_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_apply]
    have hZ : ((∑ i : Fin n, (∑ k : Fin s, u k i) * mixedRadixWeight b i : ℕ) : ℤ) =
          ((∑ i : Fin n, (∑ k : Fin s, v k i) * mixedRadixWeight b i : ℕ) : ℤ) := by
      rw [← heval u, ← heval v, hsum]
    push_cast at hZ
    have hdiff : ∑ i : Fin n, c i * (mixedRadixWeight b i : ℤ) =
          (∑ i : Fin n, ((∑ k : Fin s, u k i : ℕ) : ℤ) * (mixedRadixWeight b i : ℤ)) -
            ∑ i : Fin n, ((∑ k : Fin s, v k i : ℕ) : ℤ) * (mixedRadixWeight b i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      ring
    push_cast at hdiff
    rw [hdiff, hZ, sub_self]
  have hc0 := eq_zero_of_abs_lt_of_sum_mul_mixedRadixWeight_eq_zero hc_abs hc_sum
  ext i
  simp only [Finset.sum_apply]
  have hci : ((∑ k : Fin s, u k i : ℕ) : ℤ) - ((∑ k : Fin s, v k i : ℕ) : ℤ) = 0 := hc0 i
  omega

/-- Multiset version of carry-free `s`-fold sum rigidity on `mixedBox d`. -/
theorem multiset_sum_eq_of_sum_mixedRadixEval_eq {n s : ℕ} {d b : Fin n → ℕ}
    (hcarry : ∀ i, s * (d i - 1) < b i)
    {M₁ M₂ : Multiset (Fin n → ℕ)}
    (hM₁ : ∀ ⦃x⦄, x ∈ M₁ → x ∈ (mixedBox d : Set (Fin n → ℕ)))
    (hM₂ : ∀ ⦃x⦄, x ∈ M₂ → x ∈ (mixedBox d : Set (Fin n → ℕ)))
    (hc₁ : Multiset.card M₁ = s) (hc₂ : Multiset.card M₂ = s)
    (hsum : (M₁.map (mixedRadixEval b)).sum = (M₂.map (mixedRadixEval b)).sum) :
    M₁.sum = M₂.sum := by
  have hbound : ∀ (M : Multiset (Fin n → ℕ)),
        (∀ ⦃x⦄, x ∈ M → x ∈ (mixedBox d : Set (Fin n → ℕ))) →
        Multiset.card M = s →
        ∀ i : Fin n, M.sum i < b i := by
    intro M hM hcard i
    have hproj : M.sum i = (M.map fun x : Fin n → ℕ ↦ x i).sum := by
      simpa using map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℕ) i) M
    have hle : (M.map fun x : Fin n → ℕ ↦ x i).sum ≤
          Multiset.card (M.map fun x : Fin n → ℕ ↦ x i) • (d i - 1) := by
      refine Multiset.sum_le_card_nsmul _ (d i - 1) ?_
      intro a ha
      obtain ⟨x, hxM, rfl⟩ := Multiset.mem_map.mp ha
      exact Nat.le_sub_one_of_lt (mem_mixedBox.mp (Finset.mem_coe.mp (hM hxM)) i)
    rw [Multiset.card_map, hcard, smul_eq_mul] at hle
    rw [hproj]
    exact hle.trans_lt (hcarry i)
  have heval : mixedRadixEval b M₁.sum = mixedRadixEval b M₂.sum := by
    rw [map_multiset_sum (mixedRadixEval b) M₁, map_multiset_sum (mixedRadixEval b) M₂, hsum]
  exact eq_of_lt_of_mixedRadixEval_eq (hbound M₁ hM₁ hc₁) (hbound M₂ hM₂ hc₂) heval

/-- **Carry-Free Freiman `s`-Isomorphism Theorem** (Tao–Vu Definition 5.21 & Lemma 10.7):
for every order `s ≥ 1` and widths `d, b : Fin n → ℕ` satisfying `∀ i, s * (d i - 1) < b i`,
`mixedRadixEval b` restricts to an `IsAddFreimanIso s` from `mixedBox d` onto its image. -/
theorem isAddFreimanIso_mixedRadixEval {n s : ℕ} (hs : 1 ≤ s) {d b : Fin n → ℕ}
    (hcarry : ∀ i, s * (d i - 1) < b i) :
    IsAddFreimanIso s (mixedBox d : Set (Fin n → ℕ))
      (mixedRadixEval b '' (mixedBox d : Set (Fin n → ℕ))) (mixedRadixEval b) where
  bijOn := (injOn_mixedRadixEval fun i ↦ le_of_mul_sub_one_lt hs (hcarry i)).bijOn_image
  map_sum_eq_map_sum M₁ M₂ hM₁ hM₂ hc₁ hc₂ := by
    refine ⟨multiset_sum_eq_of_sum_mixedRadixEval_eq hcarry hM₁ hM₂ hc₁ hc₂, fun hEq ↦ ?_⟩
    rw [← map_multiset_sum (mixedRadixEval b) M₁, ← map_multiset_sum (mixedRadixEval b) M₂, hEq]

/-- Freiman `s`-homomorphism companion to `isAddFreimanIso_mixedRadixEval`. -/
theorem isAddFreimanHom_mixedRadixEval {n : ℕ} (s : ℕ) (d b : Fin n → ℕ) :
    IsAddFreimanHom s (mixedBox d : Set (Fin n → ℕ))
      (mixedRadixEval b '' (mixedBox d : Set (Fin n → ℕ))) (mixedRadixEval b) :=
  AddHomClass.isAddFreimanHom (mixedRadixEval b) (Set.mapsTo_image _ _)

/-- Restriction of `isAddFreimanIso_mixedRadixEval` to any subset `S ⊆ mixedBox d`. -/
theorem isAddFreimanIso_mixedRadixEval_subset {n s : ℕ} (hs : 1 ≤ s) {d b : Fin n → ℕ}
    (hcarry : ∀ i, s * (d i - 1) < b i) {S : Set (Fin n → ℕ)}
    (hS : S ⊆ (mixedBox d : Set (Fin n → ℕ))) :
    IsAddFreimanIso s S (mixedRadixEval b '' S) (mixedRadixEval b) := by
  have hinj : Set.InjOn (mixedRadixEval b) S :=
    (injOn_mixedRadixEval fun i ↦ le_of_mul_sub_one_lt hs (hcarry i)).mono hS
  exact (isAddFreimanIso_mixedRadixEval hs hcarry).subset hS hinj.bijOn_image

private lemma isAddFreimanIso_add_left_nat (s a : ℕ) (T : Set ℕ) :
    IsAddFreimanIso s T ((a + ·) '' T) (a + ·) where
  bijOn := (add_right_injective a).injOn.bijOn_image
  map_sum_eq_map_sum M₁ M₂ _hM₁ _hM₂ hc₁ hc₂ := by
    have hshift : ∀ M : Multiset ℕ, (M.map (a + ·)).sum = Multiset.card M * a + M.sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons x M ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
        ring
    rw [hshift M₁, hshift M₂, hc₁, hc₂]
    exact add_right_inj (s * a)

/-- Composing `mixedRadixEval b` with an additive translation `a + ·` preserves the Freiman
`s`-isomorphism property on `mixedBox d`. -/
theorem isAddFreimanIso_add_left_mixedRadixEval {n s : ℕ} (hs : 1 ≤ s) (a : ℕ)
    {d b : Fin n → ℕ} (hcarry : ∀ i, s * (d i - 1) < b i) :
    IsAddFreimanIso s (mixedBox d : Set (Fin n → ℕ))
      ((fun x ↦ a + mixedRadixEval b x) '' (mixedBox d : Set (Fin n → ℕ)))
      (fun x ↦ a + mixedRadixEval b x) := by
  have hcomp :=
    (isAddFreimanIso_add_left_nat s a
      (mixedRadixEval b '' (mixedBox d : Set (Fin n → ℕ)))).comp
      (isAddFreimanIso_mixedRadixEval hs hcarry)
  simpa only [Set.image_image, Function.comp_def] using hcomp

/-- Specialization of `isAddFreimanIso_mixedRadixEval` to order `s = 2` under the sharp Behrend
threshold `∀ i, 2 * d i - 1 ≤ b i` (for `∀ i, 1 ≤ d i`). -/
theorem isAddFreimanIso_two_mixedRadixEval {n : ℕ} {d b : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i) :
    IsAddFreimanIso 2 (mixedBox d : Set (Fin n → ℕ))
      (mixedRadixEval b '' (mixedBox d : Set (Fin n → ℕ))) (mixedRadixEval b) :=
  isAddFreimanIso_mixedRadixEval (by decide) fun i ↦ two_mul_sub_one_lt_of_le (hd i) (hb i)

/-- Under `∀ i, 1 ≤ d i` and `∀ i, 2 * d i - 1 ≤ b i`, `mixedRadixEval b` preserves and reflects
`ThreeAPFree` on every set `S ⊆ mixedBox d`. -/
theorem threeAPFree_image_mixedRadixEval_iff {n : ℕ} {d b : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i)
    {S : Set (Fin n → ℕ)} (hS : S ⊆ (mixedBox d : Set (Fin n → ℕ))) :
    ThreeAPFree (mixedRadixEval b '' S) ↔ ThreeAPFree S :=
  threeAPFree_image (isAddFreimanIso_two_mixedRadixEval hd hb) hS

/-- Finset version of `threeAPFree_image_mixedRadixEval_iff` for `S ⊆ mixedBox d`. -/
theorem threeAPFree_finset_image_mixedRadixEval_iff {n : ℕ} {d b : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i)
    {S : Finset (Fin n → ℕ)} (hS : S ⊆ mixedBox d) :
    ThreeAPFree ((S.image (mixedRadixEval b) : Finset ℕ) : Set ℕ) ↔
      ThreeAPFree (S : Set (Fin n → ℕ)) := by
  rw [Finset.coe_image]
  exact threeAPFree_image_mixedRadixEval_iff hd hb (Finset.coe_subset.mpr hS)

/-- Under `∀ i, 1 ≤ d i` and `∀ i, 2 * d i - 1 ≤ b i`, `mixedRadixEval b` preserves the additive
Roth number of any finset `S ⊆ mixedBox d`. -/
theorem addRothNumber_image_mixedRadixEval_of_subset {n : ℕ} {d b : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i)
    {S : Finset (Fin n → ℕ)} (hS : S ⊆ mixedBox d) :
    addRothNumber (S.image (mixedRadixEval b)) = addRothNumber S := by
  have hIso : IsAddFreimanIso 2 (S : Set (Fin n → ℕ))
        ((S.image (mixedRadixEval b) : Finset ℕ) : Set ℕ) (mixedRadixEval b) := by
    rw [Finset.coe_image]
    exact isAddFreimanIso_mixedRadixEval_subset (by decide)
      (fun i ↦ two_mul_sub_one_lt_of_le (hd i) (hb i)) (Finset.coe_subset.mpr hS)
  exact hIso.addRothNumber_congr.symm

/-- Exact additive Roth number invariance on the full mixed box `mixedBox d` when
`∀ i, 1 ≤ d i` and `∀ i, 2 * d i - 1 ≤ b i`. -/
theorem addRothNumber_image_mixedRadixEval {n : ℕ} {d b : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i) :
    addRothNumber ((mixedBox d).image (mixedRadixEval b)) = addRothNumber (mixedBox d) :=
  addRothNumber_image_mixedRadixEval_of_subset hd hb Subset.rfl

/-- For anisotropic widths `d = ![2, 3]` and carry-free bases `b = ![3, 5]`,
`mixedRadixEval ![3, 5]` is a Freiman `2`-isomorphism on `mixedBox ![2, 3]`. -/
theorem isAddFreimanIso_two_witness_anisotropic :
    IsAddFreimanIso 2 (mixedBox ![2, 3] : Set (Fin 2 → ℕ))
      (mixedRadixEval ![3, 5] '' (mixedBox ![2, 3] : Set (Fin 2 → ℕ)))
      (mixedRadixEval ![3, 5]) ∧
    addRothNumber ((mixedBox ![2, 3]).image (mixedRadixEval ![3, 5])) =
      addRothNumber (mixedBox ![2, 3]) := by
  have hd : ∀ i : Fin 2, 1 ≤ ![2, 3] i := by
    rw [Fin.forall_fin_two]
    decide
  have hb : ∀ i : Fin 2, 2 * ![2, 3] i - 1 ≤ ![3, 5] i := by
    rw [Fin.forall_fin_two]
    decide
  exact ⟨isAddFreimanIso_two_mixedRadixEval hd hb, addRothNumber_image_mixedRadixEval hd hb⟩

/-- For order `s = 3`, widths `d = ![2, 3]`, and bases `b = ![4, 7]`,
`mixedRadixEval ![4, 7]` is a Freiman `3`-isomorphism on `mixedBox ![2, 3]`. -/
theorem isAddFreimanIso_three_witness_anisotropic :
    IsAddFreimanIso 3 (mixedBox ![2, 3] : Set (Fin 2 → ℕ))
      (mixedRadixEval ![4, 7] '' (mixedBox ![2, 3] : Set (Fin 2 → ℕ)))
      (mixedRadixEval ![4, 7]) := by
  apply isAddFreimanIso_mixedRadixEval (by decide)
  rw [Fin.forall_fin_two]
  decide

/-- Sharpness of the carry-free threshold `s * (d i - 1) < b i` for every `s ≥ 1` and `d ≥ 2`:
at the critical base `B = s * (d - 1)` in dimension `2`, `mixedRadixEval ![B, B]` fails to be a
Freiman `s`-isomorphism on `mixedBox ![d, d]`. -/
theorem not_isAddFreimanIso_mixedRadixEval_at_threshold {s d : ℕ} (hs : 1 ≤ s) (hd : 2 ≤ d) :
    ¬ IsAddFreimanIso s (mixedBox ![d, d] : Set (Fin 2 → ℕ))
      (mixedRadixEval ![s * (d - 1), s * (d - 1)] '' (mixedBox ![d, d] : Set (Fin 2 → ℕ)))
      (mixedRadixEval ![s * (d - 1), s * (d - 1)]) := by
  intro hIso
  let x : Fin 2 → ℕ := ![d - 1, 0]
  let y : Fin 2 → ℕ := ![0, 1]
  have hx : x ∈ (mixedBox ![d, d] : Set (Fin 2 → ℕ)) := by
    rw [Finset.mem_coe, mem_mixedBox, Fin.forall_fin_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hy : y ∈ (mixedBox ![d, d] : Set (Fin 2 → ℕ)) := by
    rw [Finset.mem_coe, mem_mixedBox, Fin.forall_fin_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have h0 : (0 : Fin 2 → ℕ) ∈ (mixedBox ![d, d] : Set (Fin 2 → ℕ)) := by
    rw [Finset.mem_coe, zero_mem_mixedBox_iff, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  let M₁ : Multiset (Fin 2 → ℕ) := Multiset.replicate s x
  let M₂ : Multiset (Fin 2 → ℕ) := y ::ₘ Multiset.replicate (s - 1) 0
  have hM₁ : ∀ ⦃w⦄, w ∈ M₁ → w ∈ (mixedBox ![d, d] : Set (Fin 2 → ℕ)) :=
    fun _ hw ↦ (Multiset.eq_of_mem_replicate hw) ▸ hx
  have hM₂ : ∀ ⦃w⦄, w ∈ M₂ → w ∈ (mixedBox ![d, d] : Set (Fin 2 → ℕ)) := by
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | hw'
    · exact hy
    · exact (Multiset.eq_of_mem_replicate hw') ▸ h0
  have hc₁ : Multiset.card M₁ = s := Multiset.card_replicate s x
  have hc₂ : Multiset.card M₂ = s := by
    simp only [M₂, Multiset.card_cons, Multiset.card_replicate]
    omega
  have heval_x : mixedRadixEval ![s * (d - 1), s * (d - 1)] x = d - 1 := by
    rw [mixedRadixEval_succ, mixedRadixEval_succ, mixedRadixEval_fin_zero]
    simp [x]
  have heval_y : mixedRadixEval ![s * (d - 1), s * (d - 1)] y = s * (d - 1) := by
    rw [mixedRadixEval_succ, mixedRadixEval_succ, mixedRadixEval_fin_zero]
    simp [y]
  have hmapEq : (M₁.map (mixedRadixEval ![s * (d - 1), s * (d - 1)])).sum =
        (M₂.map (mixedRadixEval ![s * (d - 1), s * (d - 1)])).sum := by
    simp [M₁, M₂, heval_x, heval_y]
  have hsumEq : M₁.sum = M₂.sum :=
    (hIso.map_sum_eq_map_sum hM₁ hM₂ hc₁ hc₂).mp hmapEq
  have hcoord1 := congr_fun hsumEq 1
  simp [M₁, M₂, x, y] at hcoord1

/-! ### 4. Behrend's `[1, N]` Shifted Sphere Realization and Roth Number Translation -/
/-- Behrend's shifted sphere subset inside `{1, ..., (2 * d - 1) ^ n}`, obtained by encoding
`Behrend.sphere n d k` in base `2 * d - 1` and shifting upward by `1`. -/
@[expose] def shiftedBehrendSet (n d k : ℕ) : Finset ℕ :=
  (Behrend.sphere n d k).image (fun x ↦ 1 + Behrend.map (2 * d - 1) x)

/-- Definitional unfolding of `shiftedBehrendSet`. -/
theorem shiftedBehrendSet_def (n d k : ℕ) : shiftedBehrendSet n d k =
      (Behrend.sphere n d k).image (fun x ↦ 1 + Behrend.map (2 * d - 1) x) := rfl

/-- Reformulation of `shiftedBehrendSet` via `mixedRadixEval` at constant base `2 * d - 1`. -/
theorem shiftedBehrendSet_eq_image_mixedRadixEval (n d k : ℕ) : shiftedBehrendSet n d k =
      (Behrend.sphere n d k).image
        (fun x ↦ 1 + mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) x) := by
  rw [shiftedBehrendSet_def, mixedRadixEval_const_eq_behrendMap]

/-- At width `d = 0` in positive dimension `n + 1`, `shiftedBehrendSet` is empty. -/
@[simp] theorem shiftedBehrendSet_zero_right (n k : ℕ) :
    shiftedBehrendSet (n + 1) 0 k = ∅ := by simp [shiftedBehrendSet]

/-- `0` never belongs to `shiftedBehrendSet n d k`. -/
@[simp] theorem zero_notMem_shiftedBehrendSet (n d k : ℕ) : 0 ∉ shiftedBehrendSet n d k := by
  rw [shiftedBehrendSet_def, Finset.mem_image]
  rintro ⟨x, _, h0⟩
  omega

/-- Every element of `shiftedBehrendSet n d k` lies in `Finset.Icc 1 ((2 * d - 1) ^ n)`. -/
theorem shiftedBehrendSet_subset_Icc (n d k : ℕ) :
    shiftedBehrendSet n d k ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · intro m hm
    rw [shiftedBehrendSet_def, Finset.mem_image] at hm
    obtain ⟨x, _, rfl⟩ := hm
    rw [Behrend.map_zero, add_zero, pow_zero, Finset.mem_Icc]
    exact ⟨le_rfl, le_rfl⟩
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [shiftedBehrendSet_zero_right]
    exact Finset.empty_subset _
  intro m hm
  rw [shiftedBehrendSet_eq_image_mixedRadixEval, Finset.mem_image] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  have hx_box : x ∈ mixedBox (fun _ : Fin n ↦ d) := by
    rw [mixedBox_const_eq_behrendBox]
    exact Behrend.sphere_subset_box hx
  have hlt : mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) x < ∏ _i : Fin n, (2 * d - 1) :=
    mixedRadixEval_lt_prod_of_mem_mixedBox (fun _ ↦ by omega) hx_box
  rw [Finset.prod_const, Finset.card_fin] at hlt
  rw [Finset.mem_Icc]
  exact ⟨by omega, by omega⟩

/-- Monotone ambient inclusion: whenever `(2 * d - 1) ^ n ≤ N`, `shiftedBehrendSet n d k` lies
inside `Finset.Icc 1 N`. -/
theorem shiftedBehrendSet_subset_Icc_of_le {n d k N : ℕ} (hN : (2 * d - 1) ^ n ≤ N) :
    shiftedBehrendSet n d k ⊆ Finset.Icc 1 N :=
  (shiftedBehrendSet_subset_Icc n d k).trans (Finset.Icc_subset_Icc_right hN)

/-- `shiftedBehrendSet n d k` has the exact cardinality of `Behrend.sphere n d k`. -/
@[simp] theorem card_shiftedBehrendSet (n d k : ℕ) :
    #(shiftedBehrendSet n d k) = #(Behrend.sphere n d k) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rw [shiftedBehrendSet_def]
    exact Finset.card_image_of_injOn fun x _ y _ _ ↦ Subsingleton.elim x y
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [shiftedBehrendSet_zero_right, Behrend.sphere_zero_right]
    rfl
  rw [shiftedBehrendSet_eq_image_mixedRadixEval]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hEq
  dsimp only at hEq
  have heval : mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) x =
        mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) y := by
    omega
  have hinj : Set.InjOn (mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1))
        (mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) :=
    injOn_mixedRadixEval (fun _ ↦ by omega)
  have hx_box : x ∈ (mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
    rw [mixedBox_const_eq_behrendBox, Finset.mem_coe]
    exact Behrend.sphere_subset_box hx
  have hy_box : y ∈ (mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
    rw [mixedBox_const_eq_behrendBox, Finset.mem_coe]
    exact Behrend.sphere_subset_box hy
  exact hinj hx_box hy_box heval

/-- `shiftedBehrendSet n d k` is free of non-trivial three-term arithmetic progressions. -/
theorem threeAPFree_shiftedBehrendSet (n d k : ℕ) :
    ThreeAPFree (shiftedBehrendSet n d k : Set ℕ) := by
  let S₀ : Finset ℕ := (Behrend.sphere n d k).image (Behrend.map (2 * d - 1))
  have himg : (shiftedBehrendSet n d k : Set ℕ) = (1 : ℕ) +ᵥ (S₀ : Set ℕ) := by
    ext m
    simp only [S₀, shiftedBehrendSet_def, Finset.coe_image, Set.mem_image, Set.mem_vadd_set,
      vadd_eq_add]
    exact ⟨fun ⟨x, hx, hm⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, hm⟩, fun ⟨_, ⟨x, hx, rfl⟩, hm⟩ ↦ ⟨x, hx, hm⟩⟩
  rw [himg]
  exact Behrend.threeAPFree_image_sphere.vadd_set

/-- **Exact `[1, N]` Roth Number Identity**: for every `N : ℕ`, the largest 3-AP-free subset of
`{1, ..., N}` has the same size as the largest 3-AP-free subset of `{0, ..., N - 1}`. -/
@[scoped simp] theorem addRothNumber_Icc_one (N : ℕ) :
    addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, addRothNumber_Ico, Nat.add_sub_cancel]

/-- Lower bound on `addRothNumber (Finset.Icc 1 N)` from `shiftedBehrendSet n d k`. -/
theorem card_shiftedBehrendSet_le_addRothNumber_Icc {n d k N : ℕ}
    (hN : (2 * d - 1) ^ n ≤ N) :
    #(shiftedBehrendSet n d k) ≤ addRothNumber (Finset.Icc 1 N) :=
  (threeAPFree_shiftedBehrendSet n d k).le_addRothNumber (shiftedBehrendSet_subset_Icc_of_le hN)

/-- Lower bound on `addRothNumber (Finset.Icc 1 N)` directly in terms of
`#(Behrend.sphere n d k)`. -/
theorem card_sphere_le_addRothNumber_Icc {n d k N : ℕ} (hN : (2 * d - 1) ^ n ≤ N) :
    #(Behrend.sphere n d k) ≤ addRothNumber (Finset.Icc 1 N) := by
  rw [← card_shiftedBehrendSet n d k]
  exact card_shiftedBehrendSet_le_addRothNumber_Icc hN

/-- `shiftedBehrendSet 2 2 1` equals `{2, 4} ⊆ Finset.Icc 1 9` and is 3-AP-free. -/
theorem shiftedBehrendSet_two_two_one_witness :
    shiftedBehrendSet 2 2 1 = {2, 4} ∧
      shiftedBehrendSet 2 2 1 ⊆ Finset.Icc 1 9 ∧
      ThreeAPFree (shiftedBehrendSet 2 2 1 : Set ℕ) := by
  refine ⟨?_, shiftedBehrendSet_subset_Icc_of_le (by norm_num),
    threeAPFree_shiftedBehrendSet 2 2 1⟩
  have hsphere : Behrend.sphere 2 2 1 = {![1, 0], ![0, 1]} := by decide
  rw [shiftedBehrendSet_def, hsphere]
  ext m
  simp [Behrend.map, Fin.sum_univ_two]

private lemma sphere_four_three_five_triple :
    ![2, 0, 0, 1] ∈ Behrend.sphere 4 3 5 ∧
      ![0, 1, 2, 0] ∈ Behrend.sphere 4 3 5 ∧
      ![2, 1, 0, 0] ∈ Behrend.sphere 4 3 5 := by
  have hmem : ∀ {v : Fin 4 → ℕ},
      v 0 < 3 → v 1 < 3 → v 2 < 3 → v 3 < 3 →
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 5 → v ∈ Behrend.sphere 4 3 5 := by
    intro v h0 h1 h2 h3 hsq
    rw [Behrend.sphere, Finset.mem_filter, Behrend.mem_box]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · rw [Fin.sum_univ_four]
      exact hsq
  exact ⟨hmem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hmem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- On `Behrend.sphere 4 3 5` at the critical base `2 * 3 - 1 = 5`, `shiftedBehrendSet 4 3 5`
lies in `Finset.Icc 1 625`, is 3-AP-free, and maps `![2, 0, 0, 1]`, `![0, 1, 2, 0]`, and
`![2, 1, 0, 0]` to the non-progression values `128`, `56`, `8`. -/
theorem shiftedBehrendSet_four_three_five_witness :
    shiftedBehrendSet 4 3 5 ⊆ Finset.Icc 1 625 ∧
      ThreeAPFree (shiftedBehrendSet 4 3 5 : Set ℕ) ∧
      128 ∈ shiftedBehrendSet 4 3 5 ∧
      56 ∈ shiftedBehrendSet 4 3 5 ∧
      8 ∈ shiftedBehrendSet 4 3 5 := by
  obtain ⟨hx, hy, hz⟩ := sphere_four_three_five_triple
  refine ⟨shiftedBehrendSet_subset_Icc_of_le (by norm_num),
    threeAPFree_shiftedBehrendSet 4 3 5, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨![2, 0, 0, 1], hx, by simp [Behrend.map, Fin.sum_univ_four]⟩
  · exact Finset.mem_image.mpr ⟨![0, 1, 2, 0], hy, by simp [Behrend.map, Fin.sum_univ_four]⟩
  · exact Finset.mem_image.mpr ⟨![2, 1, 0, 0], hz, by simp [Behrend.map, Fin.sum_univ_four]⟩

/-! ### 5. Sharpness of Base `2 * d - 1`: Carry-Induced 3-AP on a Sphere at Base `2 * d - 2` -/
/-- **Sharpness of Base `2 * d - 1` on `Behrend.sphere`**:
at `n = 4, d = 3, k = 5` and sub-critical base `B = 2 * d - 2 = 4` (strictly `1` below
`2 * d - 1 = 5`), the three lattice sphere vectors `x = ![2, 0, 0, 1]`, `y = ![0, 1, 2, 0]`,
and `z = ![2, 1, 0, 0]` in `Behrend.sphere 4 3 5` evaluate under `Behrend.map 4` to `66`, `36`,
and `6` (`66 + 6 = 36 + 36`, `66 ≠ 36`), demonstrating that
`(Behrend.sphere 4 3 5).image (Behrend.map (2 * 3 - 2))` is NOT 3-AP-free. -/
theorem not_threeAPFree_behrendMap_two_mul_sub_two :
    let x : Fin 4 → ℕ := ![2, 0, 0, 1]
    let y : Fin 4 → ℕ := ![0, 1, 2, 0]
    let z : Fin 4 → ℕ := ![2, 1, 0, 0]
    x ∈ Behrend.sphere 4 3 5 ∧
      y ∈ Behrend.sphere 4 3 5 ∧
      z ∈ Behrend.sphere 4 3 5 ∧
      Behrend.map 4 x = 66 ∧
      Behrend.map 4 y = 36 ∧
      Behrend.map 4 z = 6 ∧
      ¬ ThreeAPFree
        (((Behrend.sphere 4 3 5).image (Behrend.map (2 * 3 - 2)) : Finset ℕ) : Set ℕ) := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := sphere_four_three_five_triple
  have hmx : Behrend.map 4 ![2, 0, 0, 1] = 66 := by simp [Behrend.map, Fin.sum_univ_four]
  have hmy : Behrend.map 4 ![0, 1, 2, 0] = 36 := by simp [Behrend.map, Fin.sum_univ_four]
  have hmz : Behrend.map 4 ![2, 1, 0, 0] = 6 := by simp [Behrend.map, Fin.sum_univ_four]
  refine ⟨hx, hy, hz, hmx, hmy, hmz, ?_⟩
  intro hFree
  rw [show 2 * 3 - 2 = 4 by norm_num] at hFree
  have h66 : (66 : ℕ) ∈ (((Behrend.sphere 4 3 5).image (Behrend.map 4) : Finset ℕ) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨![2, 0, 0, 1], hx, hmx⟩)
  have h36 : (36 : ℕ) ∈ (((Behrend.sphere 4 3 5).image (Behrend.map 4) : Finset ℕ) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨![0, 1, 2, 0], hy, hmy⟩)
  have h6 : (6 : ℕ) ∈ (((Behrend.sphere 4 3 5).image (Behrend.map 4) : Finset ℕ) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨![2, 1, 0, 0], hz, hmz⟩)
  have heq : (66 : ℕ) = 36 := hFree h66 h36 h6 (by norm_num)
  omega

/-- Direct negation corollary: `(Behrend.sphere 4 3 5).image (Behrend.map (2 * 3 - 2))` is not
`ThreeAPFree`. -/
theorem not_threeAPFree_image_behrendSphere_four : ¬ ThreeAPFree
      (((Behrend.sphere 4 3 5).image (Behrend.map (2 * 3 - 2)) : Finset ℕ) : Set ℕ) :=
  not_threeAPFree_behrendMap_two_mul_sub_two.2.2.2.2.2.2

/-- Although sub-critical for `2`-sums, base `B = 2 * 3 - 2 = 4` still satisfies `3 ≤ 4`, so
`Behrend.map 4` remains injective on the entire ambient box `Behrend.box 4 3`. -/
theorem injOn_behrendMap_four_box :
    Set.InjOn (Behrend.map (2 * 3 - 2)) (Behrend.box 4 3 : Set (Fin 4 → ℕ)) := by
  rw [show 2 * 3 - 2 = 4 by norm_num, ← mixedBox_const_eq_behrendBox,
    ← mixedRadixEval_const_eq_behrendMap]
  exact injOn_mixedRadixEval (fun _ ↦ by norm_num)

/-- Consequently, `Behrend.map (2 * 3 - 2)` is bijective onto its image on `Behrend.box 4 3` yet
fails to be a Freiman `2`-isomorphism. -/
theorem not_isAddFreimanIso_two_behrendMap_four :
    ¬ IsAddFreimanIso 2 (Behrend.box 4 3 : Set (Fin 4 → ℕ))
      (Behrend.map (2 * 3 - 2) '' (Behrend.box 4 3 : Set (Fin 4 → ℕ)))
      (Behrend.map (2 * 3 - 2)) := by
  intro hIso
  have hSub : (Behrend.sphere 4 3 5 : Set (Fin 4 → ℕ)) ⊆ (Behrend.box 4 3 : Set (Fin 4 → ℕ)) :=
    Finset.coe_subset.mpr Behrend.sphere_subset_box
  have hFreeSphere :
      ThreeAPFree (Behrend.map (2 * 3 - 2) '' (Behrend.sphere 4 3 5 : Set (Fin 4 → ℕ))) :=
    (threeAPFree_image hIso hSub).mpr Behrend.threeAPFree_sphere
  rw [← Finset.coe_image] at hFreeSphere
  exact not_threeAPFree_image_behrendSphere_four hFreeSphere

end Additive.PlaceRadix
