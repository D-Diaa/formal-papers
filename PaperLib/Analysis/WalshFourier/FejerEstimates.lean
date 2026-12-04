module

public import PaperLib.Analysis.WalshFourier.FejerBounds

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform $L^1(G)$ Bound and Pointwise Lower Estimates for Walsh–Fejér Kernels

This module proves the uniform $L^1(G)$ bound $\|K_n\|_{L^1(G)} \le 12$ on Walsh–Fejér kernels,
the bottom-endpoint and top-endpoint pointwise lower bounds on $E_{l_i}$ (for $l_i \ge 1$) and
$E_{t_i}$ (`corollary1`), and the explicit $n = 3$ counterexample showing why $l_i \ge 1$ is
needed on $E_{l_i}$.

## Main declarations

* `MeasureTheory.WalshFourier.integral_dirichletKernel_two_pow`,
  `MeasureTheory.WalshFourier.integral_fejerKernel_two_pow`: unit integral of $D_{2^k}$ and
  $K_{2^k}$ over `DyadicGroup`.
* `MeasureTheory.WalshFourier.integrable_fejerKernel`,
  `MeasureTheory.WalshFourier.integral_abs_fejerKernel_le`: uniform bound $\|K_n\|_{L^1(G)} \le 12$.
* `MeasureTheory.WalshFourier.mul_abs_fejerKernel_ge_on_blockTop`,
  `MeasureTheory.WalshFourier.mul_abs_fejerKernel_ge_on_blockBottom`: pointwise lower bounds on
  $E_{t_i}$ and $E_{l_i}$ (`corollary1`, for $l_i \ge 1$).
* `MeasureTheory.WalshFourier.counterexample_fejerKernel_three_bottom`: $n = 3$ counterexample at
  $l_1 = 0$ on $I_2(e_0 + e_1)$.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory.WalshFourier

namespace MeasureTheory.WalshFourier

/-! ### 1. Uniform $L^1(G)$ Bound on Fejér Kernels (`||K_n||_{L^1} ≤ 12`) -/

/-- Exact integral of `dirichletKernel (2 ^ k)` over `DyadicGroup` is `1`. -/
@[simp]
theorem integral_dirichletKernel_two_pow (k : ℕ) :
    ∫ x, dirichletKernel (2 ^ k) x ∂haarMeasure = 1 := by
  have hcongr : (fun x ↦ dirichletKernel (2 ^ k) x) =
      (originCylinder k).indicator (fun _ ↦ (2 : ℝ) ^ k) := by
    ext x
    classical
    rw [dirichletKernel_two_pow, Set.indicator_apply]
  rw [hcongr, integral_indicator (measurableSet_originCylinder k), setIntegral_const,
    haarMeasure_real_originCylinder, smul_eq_mul, inv_pow, inv_mul_cancel₀ (by positivity)]

/-- Exact integral of `fejerKernel (2 ^ k)` over `DyadicGroup` is `1`. -/
@[simp]
theorem integral_fejerKernel_two_pow (k : ℕ) :
    ∫ x, fejerKernel (2 ^ k) x ∂haarMeasure = 1 := by
  have hpos : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hmul : ((2 ^ k : ℕ) : ℝ) * ∫ x, fejerKernel (2 ^ k) x ∂haarMeasure = ((2 ^ k : ℕ) : ℝ) := by
    rw [← integral_const_mul]
    simp_rw [mul_fejerKernel_eq hpos, integral_finsetSum _ (fun j _ ↦ integrable_dirichletKernel j)]
    have hsum : ∀ j ∈ Finset.Icc 1 (2 ^ k), ∫ x, dirichletKernel j x ∂haarMeasure = 1 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hD_eq : (fun x ↦ dirichletKernel j x) = fun x ↦ ∑ m ∈ Finset.range j, walsh m x :=
        funext (dirichletKernel_def j)
      rw [hD_eq, integral_finsetSum _ (fun m _ ↦ integrable_walsh m)]
      have h0_mem : 0 ∈ Finset.range j := Finset.mem_range.2 hj1
      rw [← Finset.add_sum_erase _ _ h0_mem, integral_walsh, ite_eq_left rfl]
      have hrest : ∑ m ∈ (Finset.range j).erase 0, ∫ x, walsh m x ∂haarMeasure = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [integral_walsh, ite_eq_right (Finset.mem_erase.1 hm).1]
      rw [hrest, add_zero]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Nat.card_Icc,
      show 2 ^ k + 1 - 1 = 2 ^ k by omega, nsmul_eq_mul, mul_one]
  exact mul_left_cancel₀ (by positivity : ((2 ^ k : ℕ) : ℝ) ≠ 0) (by simpa using hmul)

/-- Integrability of `fejerKernel n` for every `n`. -/
theorem integrable_fejerKernel (n : ℕ) : Integrable (fejerKernel n) haarMeasure := by
  refine Integrable.of_bound (measurable_fejerKernel n).stronglyMeasurable.aestronglyMeasurable
    (n : ℝ) (ae_of_all _ fun x ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · rw [Real.norm_eq_abs, fejerKernel_def, ite_eq_right hn, abs_mul, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg n)]
    have hsum : |∑ k ∈ Finset.Icc 1 n, dirichletKernel k x| ≤ (n : ℝ) * n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ k ∈ Finset.Icc 1 n, |dirichletKernel k x| ≤ (n : ℝ) := fun k hk ↦
        (abs_dirichletKernel_le k x).trans (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2)
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
    calc
      (n : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 n, dirichletKernel k x|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * n) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = n := inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn) _

private lemma sum_two_pow_filter_testBit (n : ℕ) :
    ∑ k ∈ (Finset.range (leadingBit n + 1)).filter (fun k ↦ n.testBit k), 2 ^ k = n := by
  have hexpand : ∀ K n : ℕ, n < 2 ^ K →
      ∑ k ∈ (Finset.range K).filter (fun k ↦ n.testBit k), 2 ^ k = n := by
    intro K
    induction K with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; simp
    | succ K ih =>
      intro n hn
      have hdiv_lt : n / 2 < 2 ^ K := by
        rw [Nat.div_lt_iff_lt_mul two_pos]
        simpa [Nat.pow_succ] using hn
      have ih' := ih (n / 2) hdiv_lt
      have hrange : Finset.range (K + 1) =
          insert 0 (Finset.image (fun k ↦ k + 1) (Finset.range K)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hk
          rcases k with _ | k
          · exact Or.inl rfl
          · exact Or.inr ⟨k, by omega, rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
      rw [hrange, Finset.filter_insert]
      have hfilt_im :
          ((Finset.image (fun k ↦ k + 1) (Finset.range K)).filter (fun k ↦ n.testBit k)) =
            Finset.image (fun k ↦ k + 1)
              ((Finset.range K).filter (fun k ↦ (n / 2).testBit k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hbit⟩
          exact ⟨a, ⟨ha, by simpa [Nat.testBit_succ] using hbit⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hbit⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by simpa [Nat.testBit_succ] using hbit⟩
      have hnot0 : 0 ∉ Finset.image (fun k ↦ k + 1)
          ((Finset.range K).filter (fun k ↦ (n / 2).testBit k)) := by
        simp
      have hsum_shift :
          ∑ k ∈ Finset.image (fun k ↦ k + 1)
              ((Finset.range K).filter (fun k ↦ (n / 2).testBit k)), 2 ^ k =
            2 * ∑ k ∈ (Finset.range K).filter (fun k ↦ (n / 2).testBit k), 2 ^ k := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.pow_succ']
      by_cases h0 : n.testBit 0 = true
      · rw [ite_eq_left h0, Finset.sum_insert, hfilt_im, hsum_shift, ih']
        · have hmod : n % 2 = 1 := by
            have := congrArg Bool.toNat h0
            simpa [Nat.testBit_zero] using this
          omega
        · rw [hfilt_im]; exact hnot0
      · have h0f : n.testBit 0 = false := by
          cases h : n.testBit 0 <;> [rfl; exact False.elim (h0 h)]
        rw [ite_eq_right (by rw [h0f]; simp), hfilt_im, hsum_shift, ih']
        have hmod : n % 2 = 0 := by
          rw [Nat.testBit_zero] at h0f
          simp only [decide_eq_false_iff_not] at h0f
          omega
        omega
  exact hexpand (leadingBit n + 1) n (lt_two_pow_leadingBit_succ n)

/-- Uniform $L^1(G)$ bound on Walsh Fejér kernels:
$\int_G |K_n(x)|\, d\mu(x) \le 12$ for all `n`. -/
theorem integral_abs_fejerKernel_le (n : ℕ) :
    ∫ x, |fejerKernel n x| ∂haarMeasure ≤ 12 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hbound : ∀ x, |fejerKernel n x| ≤ (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
      ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
        (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
        (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x)) := fun x ↦ by
    have hmul := abs_mul_fejerKernel_le_four_mul n x
    rw [abs_mul, abs_of_pos hn_pos] at hmul
    exact (le_inv_mul_iff₀ hn_pos).2 (by simpa [mul_comm] using hmul)
  have hint_block : ∀ b : BitBlock, Integrable (fun x ↦
      (2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
        (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
        (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x) haarMeasure :=
    fun b ↦ (((integrable_fejerKernel (2 ^ b.lo)).const_mul ((2 : ℝ) ^ b.lo)).add
      ((integrable_fejerKernel (2 ^ b.hi)).const_mul ((2 : ℝ) ^ b.hi))).add
        ((integrable_finsetSum (Finset.Icc b.lo b.hi)
          fun k _ ↦ integrable_dirichletKernel (2 ^ k)).const_mul ((2 : ℝ) ^ b.lo))
  have hint_rhs : Integrable (fun x ↦ (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
      ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
        (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
        (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x))) haarMeasure :=
    (integrable_finsetSum _ fun b _ ↦ hint_block b).const_mul _ |>.const_mul _
  have hint_sum : ∫ x, (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
      ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
        (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
        (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x)) ∂haarMeasure =
      (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
        ((2 : ℝ) ^ b.lo + (2 : ℝ) ^ b.hi + (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ))) := by
    rw [integral_const_mul, integral_const_mul]
    congr 2
    rw [integral_finsetSum _ fun b _ ↦ hint_block b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h12 : Integrable (fun x ↦ (2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
        (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x) haarMeasure :=
      ((integrable_fejerKernel (2 ^ b.lo)).const_mul _).add
        ((integrable_fejerKernel (2 ^ b.hi)).const_mul _)
    have h3 : Integrable (fun x ↦ (2 : ℝ) ^ b.lo *
        ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x) haarMeasure :=
      (integrable_finsetSum _ fun k _ ↦ integrable_dirichletKernel (2 ^ k)).const_mul _
    rw [integral_add h12 h3,
      integral_add ((integrable_fejerKernel (2 ^ b.lo)).const_mul ((2 : ℝ) ^ b.lo))
        ((integrable_fejerKernel (2 ^ b.hi)).const_mul ((2 : ℝ) ^ b.hi))]
    rw [integral_const_mul, integral_fejerKernel_two_pow, mul_one,
      integral_const_mul, integral_fejerKernel_two_pow, mul_one,
      integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_dirichletKernel (2 ^ k)]
    simp_rw [integral_dirichletKernel_two_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    rw [(Nat.sub_add_comm b.lo_le_hi).symm]
  have hsum_blocks_le :
      ∑ b ∈ (bitBlocks n).toFinset,
        ((2 : ℝ) ^ b.lo + (2 : ℝ) ^ b.hi + (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ)) ≤
        3 * (n : ℝ) := by
    have hterm_le : ∀ b ∈ (bitBlocks n).toFinset,
        (2 : ℝ) ^ b.lo + (2 : ℝ) ^ b.hi + (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ) ≤
          3 * (2 : ℝ) ^ b.hi := fun b _ ↦ by
      have h1 : (2 : ℝ) ^ b.lo ≤ (2 : ℝ) ^ b.hi :=
        pow_le_pow_right₀ (by norm_num) b.lo_le_hi
      have h2 : (b.hi - b.lo + 1 : ℕ) ≤ 2 ^ (b.hi - b.lo) := by
        have hlt : ∀ d : ℕ, d + 1 ≤ 2 ^ d := fun d ↦ by
          induction d with
          | zero => norm_num
          | succ d ih => rw [Nat.pow_succ]; omega
        exact hlt (b.hi - b.lo)
      have h3 : (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b.hi := by
        calc
          (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ b.lo * ((2 ^ (b.hi - b.lo) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) (by positivity)
          _ = (2 : ℝ) ^ b.hi := by
            push_cast
            rw [← pow_add, Nat.add_sub_cancel' b.lo_le_hi]
      linarith
    have hsum_pow_le : ∑ b ∈ (bitBlocks n).toFinset, 2 ^ b.hi ≤ n := by
      let S_bit : Finset ℕ := (Finset.range (leadingBit n + 1)).filter (fun k ↦ n.testBit k)
      have hmap_le : ∑ b ∈ (bitBlocks n).toFinset, 2 ^ b.hi ≤ ∑ k ∈ S_bit, 2 ^ k := by
        calc
          ∑ b ∈ (bitBlocks n).toFinset, 2 ^ b.hi
              = ∑ k ∈ (bitBlocks n).toFinset.image (fun b ↦ b.hi), 2 ^ k := by
                refine (Finset.sum_image (fun b₁ hb₁ b₂ hb₂ hhi ↦ ?_)).symm
                have hb₁' : b₁ ∈ bitBlocks n := List.mem_toFinset.1 hb₁
                have hb₂' : b₂ ∈ bitBlocks n := List.mem_toFinset.1 hb₂
                have hbit : n.testBit b₁.hi = true :=
                  (mem_bitBlocks_iff.1 hb₁').1 b₁.hi (Finset.mem_Icc.2 ⟨b₁.lo_le_hi, le_rfl⟩)
                obtain ⟨b, _, hb_uniq⟩ := bitBlock_partition n hbit
                have heq1 := hb_uniq b₁ ⟨hb₁', Finset.mem_Icc.2 ⟨b₁.lo_le_hi, le_rfl⟩⟩
                have heq2 := hb_uniq b₂ ⟨hb₂', Finset.mem_Icc.2 ⟨hhi ▸ b₂.lo_le_hi, hhi.le⟩⟩
                exact heq1.trans heq2.symm
          _ ≤ ∑ k ∈ S_bit, 2 ^ k := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
                  (fun _ _ _ ↦ Nat.zero_le _)
                rcases Finset.mem_image.1 hk with ⟨b, hb, rfl⟩
                have hb_mem : b ∈ bitBlocks n := List.mem_toFinset.1 hb
                have hb_is := mem_bitBlocks_iff.1 hb_mem
                have hhi_bit : n.testBit b.hi = true :=
                  hb_is.1 b.hi (Finset.mem_Icc.2 ⟨b.lo_le_hi, le_rfl⟩)
                have hhi_le := BitBlock.hi_le_leadingBit hb_mem
                exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hhi_le), hhi_bit⟩
      exact hmap_le.trans_eq (sum_two_pow_filter_testBit n)
    have hsum_pow_real : ∑ b ∈ (bitBlocks n).toFinset, (2 : ℝ) ^ b.hi ≤ (n : ℝ) := by
      exact_mod_cast hsum_pow_le
    calc
      ∑ b ∈ (bitBlocks n).toFinset,
          ((2 : ℝ) ^ b.lo + (2 : ℝ) ^ b.hi + (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ))
          ≤ ∑ b ∈ (bitBlocks n).toFinset, 3 * (2 : ℝ) ^ b.hi := Finset.sum_le_sum hterm_le
      _ = 3 * ∑ b ∈ (bitBlocks n).toFinset, (2 : ℝ) ^ b.hi := by rw [← Finset.mul_sum]
      _ ≤ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_pow_real (by norm_num)
  calc
    ∫ x, |fejerKernel n x| ∂haarMeasure
        ≤ ∫ x, (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
            ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
              (2 : ℝ) ^ b.hi * fejerKernel (2 ^ b.hi) x +
              (2 : ℝ) ^ b.lo * ∑ k ∈ Finset.Icc b.lo b.hi, dirichletKernel (2 ^ k) x))
          ∂haarMeasure :=
      integral_mono ((integrable_fejerKernel n).abs) hint_rhs hbound
    _ = (n : ℝ)⁻¹ * (4 * ∑ b ∈ (bitBlocks n).toFinset,
          ((2 : ℝ) ^ b.lo + (2 : ℝ) ^ b.hi + (2 : ℝ) ^ b.lo * ((b.hi - b.lo + 1 : ℕ) : ℝ))) :=
      hint_sum
    _ ≤ (n : ℝ)⁻¹ * (4 * (3 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_blocks_le (by norm_num))
        (by positivity)
    _ = 12 := by
      have h12 : (n : ℝ)⁻¹ * (4 * (3 * (n : ℝ))) = ((n : ℝ)⁻¹ * (n : ℝ)) * 12 := by ring
      rw [h12, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-! ### 2. Lower Bounds on $E_{t_i}$ and $E_{l_i}$ (`corollary1`) and $n = 3$ Counterexample -/

private lemma two_mul_sum_Icc (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ihk]
    push_cast
    ring

/-- Exact value of `(n * K_n)(x)` when `x ∈ I_{l+1}(e_{l-1} + e_l)` (`1 ≤ l`) and
`[l, t]` is a maximal contiguous bit-block of `n` (`corollary1` bottom-endpoint identity). -/
theorem mul_fejerKernel_eq_on_blockBottom {n : ℕ} {b : BitBlock} (hb : b ∈ bitBlocks n)
    (hl : 1 ≤ b.lo) {x : DyadicGroup}
    (hx : x ∈ cylinder (b.lo + 1) (basisVec (b.lo - 1) + basisVec b.lo)) :
    (n : ℝ) * fejerKernel n x =
      gatSignAbove n b.lo x *
        ((2 : ℝ) ^ (2 * b.lo - 2) -
          (((n % 2 ^ (b.lo - 1) : ℕ) : ℝ) * (((n % 2 ^ (b.lo - 1) : ℕ) : ℝ) + 1) / 2)) := by
  have hb_is := mem_bitBlocks_iff.1 hb
  have hl_bit : n.testBit b.lo = true := hb_is.1 b.lo (Finset.mem_Icc.2 ⟨le_rfl, b.lo_le_hi⟩)
  have hprev_bit : n.testBit (b.lo - 1) = false := hb_is.2.1 hl
  have hx_l1 : x (b.lo - 1) = 1 := by
    have := hx (b.lo - 1) (by omega)
    simpa [basisVec_apply, show b.lo - 1 ≠ b.lo by omega] using this
  have hx_l : x b.lo = 1 := by
    have := hx b.lo (by omega)
    simpa [basisVec_apply, show b.lo ≠ b.lo - 1 by omega] using this
  have hx_low : ∀ j < b.lo - 1, x j = 0 := fun j hj ↦ by
    have := hx j (by omega)
    simpa [basisVec_apply, show j ≠ b.lo - 1 by omega, show j ≠ b.lo by omega] using this
  rw [mul_fejerKernel_eq_gat n x]
  have hgt_l : ∀ k ∈ Finset.Ioc b.lo (leadingBit n),
      (if n.testBit k then
        gatSignAbove n k x *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x + ((n % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
      else 0) = 0 := fun k hk ↦ by
    have hlk : b.lo < k := (Finset.mem_Ioc.1 hk).1
    have hnot0 : x ∉ originCylinder k := fun hx0 ↦ by
      have := hx0 b.lo hlk
      rw [hx_l] at this; exact one_ne_zero this
    have hnot1 : ∀ r < k, x ∉ cylinder k (basisVec r) := fun r _ hxr ↦ by
      by_cases hrl : r = b.lo
      · subst hrl
        have h := hxr (b.lo - 1) (by omega)
        rw [basisVec_apply, ite_eq_right (by omega), hx_l1] at h
        exact one_ne_zero h
      · have h := hxr b.lo hlk
        rw [basisVec_apply, ite_eq_right (Ne.symm hrl), hx_l] at h
        exact one_ne_zero h
    split_ifs
    · rw [fejerKernel_two_pow_of_notMem hnot0 hnot1, dirichletKernel_two_pow_of_notMem hnot0,
        mul_zero, mul_zero, add_zero, mul_zero]
    · rfl
  have hat_l :
      (if n.testBit b.lo then
        gatSignAbove n b.lo x *
          ((2 : ℝ) ^ b.lo * fejerKernel (2 ^ b.lo) x +
            ((n % 2 ^ b.lo : ℕ) : ℝ) * dirichletKernel (2 ^ b.lo) x)
      else 0) = gatSignAbove n b.lo x * (2 : ℝ) ^ (2 * b.lo - 2) := by
    rw [ite_eq_left hl_bit]
    have hnot0 : x ∉ originCylinder b.lo := fun hx0 ↦ by
      have := hx0 (b.lo - 1) (by omega)
      rw [hx_l1] at this; exact one_ne_zero this
    have hmem_l1 : x ∈ cylinder b.lo (basisVec (b.lo - 1)) := fun j hj ↦ by
      by_cases hj1 : j = b.lo - 1
      · subst hj1; simp [hx_l1]
      · rw [basisVec_ne hj1]
        exact hx_low j (by omega)
    rw [fejerKernel_two_pow_of_mem_cylinder_basisVec (by omega) hmem_l1,
      dirichletKernel_two_pow_of_notMem hnot0, mul_zero, add_zero]
    congr 1
    rw [← zpow_natCast (2 : ℝ) b.lo, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (b.lo : ℤ) + (((b.lo - 1 : ℕ) : ℤ) - 1) = ((2 * b.lo - 2 : ℕ) : ℤ) by omega,
      zpow_natCast]
  have hlow_sum :
      ∑ k ∈ Finset.range (b.lo - 1),
        (if n.testBit k then
          gatSignAbove n k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((n % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) =
      -(gatSignAbove n b.lo x *
        (((n % 2 ^ (b.lo - 1) : ℕ) : ℝ) * (((n % 2 ^ (b.lo - 1) : ℕ) : ℝ) + 1) / 2)) := by
    let m := n % 2 ^ (b.lo - 1)
    have hm_lt : m < 2 ^ (b.lo - 1) := Nat.mod_lt n (by positivity)
    have hmK0 : (m : ℝ) * fejerKernel m 0 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp
      · rw [mul_fejerKernel_eq hm0 0]
        have hD0 : ∀ j, dirichletKernel j 0 = (j : ℝ) := fun j ↦ by
          rw [dirichletKernel_def]
          simp
        simp_rw [hD0]
        linarith [two_mul_sum_Icc m]
    have hgat_m0 := mul_fejerKernel_eq_gat m 0
    rw [hmK0] at hgat_m0
    have hm_gat_simp :
        (m : ℝ) * ((m : ℝ) + 1) / 2 =
          ∑ k ∈ Finset.range (b.lo - 1),
            if m.testBit k then
              ((2 : ℝ) ^ k * fejerKernel (2 ^ k) 0 +
                ((m % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) 0)
            else 0 := by
      rw [hgat_m0]
      have hsign0 : ∀ k, gatSignAbove m k 0 = 1 := fun k ↦ by
        rw [gatSignAbove_def]
        exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> simp
      simp_rw [hsign0, one_mul]
      by_cases hm0 : m = 0
      · rw [hm0]
        simp
      · have hm_lead : leadingBit m + 1 ≤ b.lo - 1 := by
          have h1 : 2 ^ leadingBit m < 2 ^ (b.lo - 1) :=
            (two_pow_leadingBit_le (Nat.pos_of_ne_zero hm0)).trans_lt hm_lt
          have h2 : leadingBit m < b.lo - 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 h1
          omega
        refine Finset.sum_subset (Finset.range_mono hm_lead) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        rw [ite_eq_right (by rw [testBit_eq_false_of_leadingBit_lt (by omega)]; simp)]
    rw [hm_gat_simp, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < b.lo - 1 := Finset.mem_range.1 hk
    have hbit_eq : n.testBit k = m.testBit k := by
      dsimp [m]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk_lt, Bool.true_and]
    have hmod_eq : n % 2 ^ k = m % 2 ^ k := by
      dsimp [m]
      exact (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hk_lt.le)).symm
    have hK_eq : fejerKernel (2 ^ k) x = fejerKernel (2 ^ k) 0 := by
      have hx_k : x ∈ originCylinder k := fun j hj ↦ hx_low j (hj.trans hk_lt)
      rw [fejerKernel_two_pow_of_mem_originCylinder hx_k,
        fejerKernel_two_pow_of_mem_originCylinder (zero_mem_originCylinder k)]
    have hD_eq : dirichletKernel (2 ^ k) x = dirichletKernel (2 ^ k) 0 := by
      have hx_k : x ∈ originCylinder k := fun j hj ↦ hx_low j (hj.trans hk_lt)
      rw [dirichletKernel_two_pow_of_mem hx_k,
        dirichletKernel_two_pow_of_mem (zero_mem_originCylinder k)]
    have hgat_k : gatSignAbove n k x = -gatSignAbove n b.lo x := by
      have hl_top : b.lo ≤ leadingBit n := by
        by_contra hgt
        rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hl_bit
        exact Bool.false_ne_true hl_bit
      have hsplit : Finset.Icc (k + 1) (leadingBit n) =
          Finset.Icc (k + 1) b.lo ∪ Finset.Icc (b.lo + 1) (leadingBit n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (k + 1) b.lo) (Finset.Icc (b.lo + 1) (leadingBit n)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [gatSignAbove_def, hsplit, Finset.prod_union hdisj, ← gatSignAbove_def]
      have hmem_l : b.lo ∈ Finset.Icc (k + 1) b.lo := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
      rw [← Finset.mul_prod_erase _ _ hmem_l, ite_eq_left hl_bit, walsh_two_pow,
        rademacher_apply_one hx_l]
      have hmid_one : ∏ j ∈ (Finset.Icc (k + 1) b.lo).erase b.lo,
          (if n.testBit j then walsh (2 ^ j) x else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj_mem := Finset.mem_erase.1 hj
        have hjb : j < b.lo := by have := (Finset.mem_Icc.1 hj_mem.2).2; omega
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hjb) with hjeq | hjl
        · have hj_eq : j = b.lo - 1 := hjeq
          rw [hj_eq, ite_eq_right (by rw [hprev_bit]; simp)]
        · split_ifs
          · rw [walsh_two_pow, rademacher_apply_zero (hx_low j (by omega))]
          · rfl
      rw [hmid_one, mul_one]
      ring
    rw [hbit_eq, hmod_eq, hK_eq, hD_eq, hgat_k]
    split_ifs <;> ring
  have hl_top : b.lo ≤ leadingBit n := by
    by_contra hgt
    rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hl_bit
    exact Bool.false_ne_true hl_bit
  have hsplit_all : Finset.range (leadingBit n + 1) =
      (Finset.range (b.lo - 1) ∪ {b.lo - 1} ∪ {b.lo}) ∪ Finset.Ioc b.lo (leadingBit n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  rw [hsplit_all, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · rw [Finset.sum_singleton, Finset.sum_singleton, hlow_sum,
      ite_eq_right (by rw [hprev_bit]; simp), add_zero, hat_l, Finset.sum_eq_zero hgt_l, add_zero]
    ring
  · rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_singleton] at hk1 hk2; omega
  · rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hk1 hk2; omega
  · rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioc] at hk1 hk2
    omega

/-- Repaired lower bound on `E_{l_i} = I_{l_i + 1}(e_{l_i - 1} + e_{l_i})` (`corollary1`,
for `1 ≤ l_i`):
$$n |K_n(x)| \ge 2^{2 l_i - 5}.$$ -/
theorem mul_abs_fejerKernel_ge_on_blockBottom {n : ℕ} {b : BitBlock} (hb : b ∈ bitBlocks n)
    (hl : 1 ≤ b.lo) {x : DyadicGroup}
    (hx : x ∈ cylinder (b.lo + 1) (basisVec (b.lo - 1) + basisVec b.lo)) :
    (2 : ℝ) ^ ((2 * (b.lo : ℤ)) - 5) ≤ (n : ℝ) * |fejerKernel n x| := by
  have hval := mul_fejerKernel_eq_on_blockBottom hb hl hx
  have hn_pos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul_abs : (n : ℝ) * |fejerKernel n x| = |(n : ℝ) * fejerKernel n x| := by
    calc
      (n : ℝ) * |fejerKernel n x| = |(n : ℝ)| * |fejerKernel n x| := by
        rw [abs_of_nonneg hn_pos]
      _ = |(n : ℝ) * fejerKernel n x| := (abs_mul _ _).symm
  rw [hmul_abs, hval, abs_mul, abs_gatSignAbove, one_mul]
  set m : ℕ := n % 2 ^ (b.lo - 1)
  have hm_lt : m + 1 ≤ 2 ^ (b.lo - 1) := Nat.mod_lt n (by positivity)
  have hm1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (b.lo - 1) := by exact_mod_cast hm_lt
  have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ (b.lo - 1) := by linarith
  have hpow2 : ((2 : ℝ) ^ (b.lo - 1)) ^ 2 = (2 : ℝ) ^ (2 * b.lo - 2) := by
    rw [← pow_mul]
    congr 1; omega
  have hm_tri : (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (2 * b.lo - 2) / 2 := by
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hdiff_ge : (2 : ℝ) ^ (2 * b.lo - 2) / 2 ≤
      (2 : ℝ) ^ (2 * b.lo - 2) - (m : ℝ) * ((m : ℝ) + 1) / 2 := by linarith
  have hpow5_le : (2 : ℝ) ^ ((2 * (b.lo : ℤ)) - 5) ≤ (2 : ℝ) ^ (2 * b.lo - 2) / 2 := by
    have hdiv2 : (2 : ℝ) ^ (2 * b.lo - 2) / 2 = (2 : ℝ) ^ (((2 * (b.lo : ℤ)) - 2) - 1) := by
      rw [← zpow_natCast (2 : ℝ) (2 * b.lo - 2), zpow_sub₀ (by norm_num), zpow_one]
      congr 2; omega
    rw [hdiv2]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (hpow5_le.trans hdiff_ge).trans (le_abs_self _)

private lemma mul_fejerKernel_on_cylinder_basisVec {j t L : ℕ} (hj : j < 2 ^ L) (ht : t < L)
    {x : DyadicGroup} (hx : x ∈ cylinder L (basisVec t)) :
    let j_gt := j - j % 2 ^ (t + 1)
    let j_lt := j % 2 ^ t
    ((j : ℝ) * fejerKernel j x) =
      (2 : ℝ) ^ ((t : ℤ) - 1) * (j_gt : ℝ) +
        if j.testBit t then
          (2 : ℝ) ^ t * ((2 : ℝ) ^ t + 1) / 2 + (j_lt : ℝ) * (2 : ℝ) ^ t -
            (j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2
        else (j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2 := by
  intro j_gt j_lt
  have hx_lt_t : ∀ i < t, x i = 0 := fun i hi ↦ by
    have h := hx i (hi.trans ht)
    rw [basisVec_apply, ite_eq_right hi.ne] at h
    exact h
  have hxt1 : x t = 1 := by
    simpa [basisVec_self] using hx t ht
  have hx_gt_t : ∀ i, t < i → i < L → x i = 0 := fun i hit hiL ↦ by
    have h := hx i hiL
    rw [basisVec_apply, ite_eq_right hit.ne'] at h
    exact h
  have hmul0 : ∀ m : ℕ, (m : ℝ) * fejerKernel m 0 = (m : ℝ) * ((m : ℝ) + 1) / 2 := fun m ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [mul_fejerKernel_eq hm0 0]
      have hD0 : ∀ r, dirichletKernel r 0 = (r : ℝ) := fun r ↦ by
        rw [dirichletKernel_def]
        simp
      simp_rw [hD0]
      linarith [two_mul_sum_Icc m]
  have hgat_m0 : ∀ m : ℕ, m < 2 ^ t →
      ∑ k ∈ Finset.range t, (if m.testBit k then
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) 0 + ((m % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) 0)
      else 0) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m hm
    have h0 := mul_fejerKernel_eq_gat m 0
    rw [hmul0 m] at h0
    have hsign0 : ∀ k, gatSignAbove m k 0 = 1 := fun k ↦ by
      rw [gatSignAbove_def]
      exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> simp
    simp_rw [hsign0, one_mul] at h0
    rw [h0]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_lead : leadingBit m + 1 ≤ t := by
        have h1 : 2 ^ leadingBit m < 2 ^ t :=
          (two_pow_leadingBit_le (Nat.pos_of_ne_zero hm0)).trans_lt hm
        have h2 : leadingBit m < t := (Nat.pow_lt_pow_iff_right one_lt_two).1 h1
        omega
      refine (Finset.sum_subset (Finset.range_mono hm_lead) fun k hk hnot ↦ ?_).symm
      rw [Finset.mem_range] at hk hnot
      rw [ite_eq_right (by rw [testBit_eq_false_of_leadingBit_lt (by omega)]; simp)]
  by_cases hj0 : j = 0
  · subst hj0
    simp [j_gt, j_lt]
  have hj_lead : leadingBit j + 1 ≤ L := by
    have h1 : 2 ^ leadingBit j < 2 ^ L :=
      (two_pow_leadingBit_le (Nat.pos_of_ne_zero hj0)).trans_lt hj
    have h2 : leadingBit j < L := (Nat.pow_lt_pow_iff_right one_lt_two).1 h1
    omega
  rw [mul_fejerKernel_eq_gat j x]
  have hsum_L :
      ∑ k ∈ Finset.range (leadingBit j + 1),
        (if j.testBit k then
          gatSignAbove j k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((j % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) =
      ∑ k ∈ Finset.range L,
        (if j.testBit k then
          gatSignAbove j k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((j % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) := by
    refine Finset.sum_subset (Finset.range_mono hj_lead) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    rw [ite_eq_right (by rw [testBit_eq_false_of_leadingBit_lt (by omega)]; simp)]
  rw [hsum_L]
  have hsplit_L : Finset.range L = (Finset.range t ∪ {t}) ∪ Finset.Ioc t (L - 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have hdisj1 : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have hdisj2 : Disjoint (Finset.range t ∪ {t}) (Finset.Ioc t (L - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hsplit_L, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hgt_sum :
      ∑ k ∈ Finset.Ioc t (L - 1),
        (if j.testBit k then
          gatSignAbove j k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((j % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) = (2 : ℝ) ^ ((t : ℤ) - 1) * (j_gt : ℝ) := by
    have hgt_term : ∀ k ∈ Finset.Ioc t (L - 1),
        (if j.testBit k then
          gatSignAbove j k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((j % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) = (2 : ℝ) ^ ((t : ℤ) - 1) * (if j.testBit k then (2 : ℝ) ^ k else 0) := by
      intro k hk
      have htk : t < k := (Finset.mem_Ioc.1 hk).1
      have hkL : k < L := by have := (Finset.mem_Ioc.1 hk).2; omega
      have hsign1 : gatSignAbove j k x = 1 := by
        rw [gatSignAbove_def]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hki : k + 1 ≤ i := (Finset.mem_Icc.1 hi).1
        have hi_top : i ≤ leadingBit j := (Finset.mem_Icc.1 hi).2
        have hiL : i < L := hi_top.trans_lt hj_lead
        split_ifs
        · rw [walsh_two_pow, rademacher_apply_zero (hx_gt_t i (by omega) hiL)]
        · rfl
      have hnot0 : x ∉ originCylinder k := fun hx0 ↦ by
        have := hx0 t htk
        rw [hxt1] at this; exact one_ne_zero this
      have hmem_t : x ∈ cylinder k (basisVec t) := fun i hi ↦ hx i (hi.trans hkL)
      by_cases hbit : j.testBit k = true
      · rw [ite_eq_left hbit, ite_eq_left hbit, hsign1, one_mul,
          fejerKernel_two_pow_of_mem_cylinder_basisVec htk hmem_t,
          dirichletKernel_two_pow_of_notMem hnot0, mul_zero, add_zero]
        ring
      · have hbf : j.testBit k = false := by
          cases h : j.testBit k <;> [rfl; exact False.elim (hbit h)]
        rw [ite_eq_right (by rw [hbf]; simp), ite_eq_right (by rw [hbf]; simp), mul_zero]
    rw [Finset.sum_congr rfl hgt_term, ← Finset.mul_sum]
    congr 1
    have hfilter_gt : (Finset.Ioc t (L - 1)).filter (fun k ↦ j.testBit k) =
        (Finset.range (leadingBit j_gt + 1)).filter (fun k ↦ j_gt.testBit k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
      have hj_gt_div : j_gt = (j / 2 ^ (t + 1)) * 2 ^ (t + 1) := by
        dsimp [j_gt]
        have hdm := Nat.div_add_mod j (2 ^ (t + 1))
        rw [mul_comm (2 ^ (t + 1)) (j / 2 ^ (t + 1))] at hdm
        exact Nat.sub_eq_of_eq_add hdm.symm
      have htest_gt : ∀ i, j_gt.testBit i = if t + 1 ≤ i then j.testBit i else false := fun i ↦ by
        rw [hj_gt_div, Nat.mul_comm, Nat.testBit_two_pow_mul]
        by_cases hi : t + 1 ≤ i
        · rw [ite_eq_left hi]
          have hd : j.testBit i = (j / 2 ^ (t + 1)).testBit (i - (t + 1)) := by
            rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]
          simpa [hi, decide_eq_true hi] using hd.symm
        · rw [ite_eq_right hi]
          simp [show ¬t + 1 ≤ i by omega]
      constructor
      · rintro ⟨⟨htk, hkL⟩, hkbit⟩
        have hk_ge : t + 1 ≤ k := by omega
        have hk_bit_gt : j_gt.testBit k = true := by rw [htest_gt, ite_eq_left hk_ge]; exact hkbit
        have hj_gt_pos : 0 < j_gt := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0] at hk_bit_gt; simp at hk_bit_gt
        have hk_le : k ≤ leadingBit j_gt := by
          by_contra hlt
          rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hk_bit_gt
          exact Bool.false_ne_true hk_bit_gt
        exact ⟨by omega, hk_bit_gt⟩
      · rintro ⟨_, hkbit⟩
        rw [htest_gt] at hkbit
        by_cases hk_ge : t + 1 ≤ k
        · rw [ite_eq_left hk_ge] at hkbit
          have hk_le : k ≤ leadingBit j := by
            by_contra hlt
            rw [testBit_eq_false_of_leadingBit_lt (by omega)] at hkbit
            exact Bool.false_ne_true hkbit
          exact ⟨⟨by omega, by omega⟩, hkbit⟩
        · rw [ite_eq_right hk_ge] at hkbit
          exact Bool.false_ne_true hkbit |>.elim
    have hsum_iff : ∑ k ∈ Finset.Ioc t (L - 1), (if j.testBit k then (2 : ℝ) ^ k else 0) =
        ∑ k ∈ (Finset.Ioc t (L - 1)).filter (fun k ↦ j.testBit k), (2 : ℝ) ^ k := by
      rw [← Finset.sum_filter]
    rw [hsum_iff, hfilter_gt]
    exact_mod_cast sum_two_pow_filter_testBit j_gt
  have hgat_sign_low : ∀ k ∈ Finset.range t,
      gatSignAbove j k x = if j.testBit t then -1 else 1 := fun k hk ↦ by
    have hkt : k < t := Finset.mem_range.1 hk
    have ht_le : t ≤ leadingBit j ∨ leadingBit j < t := le_or_gt t (leadingBit j)
    rcases ht_le with htl | hlt_top
    · have hsplit : Finset.Icc (k + 1) (leadingBit j) =
          Finset.Icc (k + 1) t ∪ Finset.Ioc t (leadingBit j) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc (k + 1) t) (Finset.Ioc t (leadingBit j)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi1 hi2; omega
      rw [gatSignAbove_def, hsplit, Finset.prod_union hdisj]
      have hhi1 : ∏ i ∈ Finset.Ioc t (leadingBit j),
          (if j.testBit i then walsh (2 ^ i) x else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hti := (Finset.mem_Ioc.1 hi).1
        have hiL : i < L := (Finset.mem_Ioc.1 hi).2.trans_lt hj_lead
        split_ifs
        · rw [walsh_two_pow, rademacher_apply_zero (hx_gt_t i hti hiL)]
        · rfl
      have hmem_t : t ∈ Finset.Icc (k + 1) t := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
      rw [hhi1, mul_one, ← Finset.mul_prod_erase _ _ hmem_t]
      have hmid1 : ∏ i ∈ (Finset.Icc (k + 1) t).erase t,
          (if j.testBit i then walsh (2 ^ i) x else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hi_mem := Finset.mem_erase.1 hi
        have hit : i < t := lt_of_le_of_ne (Finset.mem_Icc.1 hi_mem.2).2 hi_mem.1
        split_ifs
        · rw [walsh_two_pow, rademacher_apply_zero (hx_lt_t i hit)]
        · rfl
      rw [hmid1, mul_one]
      split_ifs
      · rw [walsh_two_pow, rademacher_apply_one hxt1]
      · rfl
    · have hjt_f : j.testBit t = false := testBit_eq_false_of_leadingBit_lt hlt_top
      rw [ite_eq_right (by rw [hjt_f]; simp), gatSignAbove_def]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hit : i < t := (Finset.mem_Icc.1 hi).2.trans_lt hlt_top
      split_ifs
      · rw [walsh_two_pow, rademacher_apply_zero (hx_lt_t i hit)]
      · rfl
  have hlow_sum :
      ∑ k ∈ Finset.range t,
        (if j.testBit k then
          gatSignAbove j k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((j % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0) =
      (if j.testBit t then -1 else 1) * ((j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2) := by
    rw [← hgat_m0 j_lt (Nat.mod_lt j (by positivity)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.1 hk
    have hbit_eq : j.testBit k = j_lt.testBit k := by
      dsimp [j_lt]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hkt, Bool.true_and]
    have hmod_eq : j % 2 ^ k = j_lt % 2 ^ k := by
      dsimp [j_lt]
      exact (Nat.mod_mod_of_dvd j (Nat.pow_dvd_pow 2 hkt.le)).symm
    have hx_k : x ∈ originCylinder k := fun i hi ↦ hx_lt_t i (hi.trans hkt)
    have hK_eq : fejerKernel (2 ^ k) x = fejerKernel (2 ^ k) 0 := by
      rw [fejerKernel_two_pow_of_mem_originCylinder hx_k,
        fejerKernel_two_pow_of_mem_originCylinder (zero_mem_originCylinder k)]
    have hD_eq : dirichletKernel (2 ^ k) x = dirichletKernel (2 ^ k) 0 := by
      rw [dirichletKernel_two_pow_of_mem hx_k,
        dirichletKernel_two_pow_of_mem (zero_mem_originCylinder k)]
    rw [hbit_eq, hmod_eq, hK_eq, hD_eq, hgat_sign_low k hk]
    split_ifs <;> ring
  have hat_t :
      (if j.testBit t then
        gatSignAbove j t x *
          ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x + ((j % 2 ^ t : ℕ) : ℝ) * dirichletKernel (2 ^ t) x)
      else 0) =
      if j.testBit t then
        (2 : ℝ) ^ t * ((2 : ℝ) ^ t + 1) / 2 + (j_lt : ℝ) * (2 : ℝ) ^ t
      else 0 := by
    by_cases hjt : j.testBit t = true
    · rw [ite_eq_left hjt, ite_eq_left hjt]
      have hsign_t : gatSignAbove j t x = 1 := by
        rw [gatSignAbove_def]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hti : t < i := (Finset.mem_Icc.1 hi).1
        have hiL : i < L := (Finset.mem_Icc.1 hi).2.trans_lt hj_lead
        split_ifs
        · rw [walsh_two_pow, rademacher_apply_zero (hx_gt_t i hti hiL)]
        · rfl
      have hx_t : x ∈ originCylinder t := fun i hi ↦ hx_lt_t i hi
      rw [hsign_t, one_mul, fejerKernel_two_pow_of_mem_originCylinder hx_t,
        dirichletKernel_two_pow_of_mem hx_t]
      dsimp [j_lt]
      ring
    · have hjtf : j.testBit t = false := by
        cases h : j.testBit t <;> [rfl; exact False.elim (hjt h)]
      rw [ite_eq_right (by rw [hjtf]; simp), ite_eq_right (by rw [hjtf]; simp)]
  rw [hlow_sum, hat_t, hgt_sum]
  by_cases hjt : j.testBit t = true
  · rw [ite_eq_left hjt, ite_eq_left hjt, ite_eq_left hjt]
    ring
  · have hjtf : j.testBit t = false := by cases h : j.testBit t <;> [rfl; exact False.elim (hjt h)]
    rw [ite_eq_right (by rw [hjtf]; simp), ite_eq_right (by rw [hjtf]; simp),
      ite_eq_right (by rw [hjtf]; simp)]
    ring

/-- Stronger form of `corollary1` top-endpoint lower bound holding on the full cylinder
`I_{t_i + 1}(0)` (which contains `E_{t_i} = I_{t_i + 1}(e_{t_i + 1} + e_{t_i + 2})`):
$$n |K_n(x)| \ge 2^{2 t_i - 1}.$$ -/
private theorem mul_abs_fejerKernel_ge_two_pow_on_originCylinder_hi_succ :
    ∀ n : ℕ, ∀ b ∈ bitBlocks n, ∀ x ∈ originCylinder (b.hi + 1),
      (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ (n : ℝ) * |fejerKernel n x| := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb x hx
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hbit := (mem_bitBlocks_iff.1 hb).1 b.hi (Finset.mem_Icc.2 ⟨b.lo_le_hi, le_rfl⟩)
      simp at hbit
    set L := leadingBit n
    set j := n - 2 ^ L
    have hL_le : 2 ^ L ≤ n := two_pow_leadingBit_le hn_pos
    have hn_lt : n < 2 ^ (L + 1) := lt_two_pow_leadingBit_succ n
    have hj_lt : j < 2 ^ L := by rw [Nat.pow_succ] at hn_lt; omega
    have hn_eq : 2 ^ L + j = n := by omega
    have hhi_le : b.hi ≤ L := BitBlock.hi_le_leadingBit hb
    have hmul_abs : (n : ℝ) * |fejerKernel n x| = |(n : ℝ) * fejerKernel n x| := by
      rw [abs_mul]
      congr 1
      exact (abs_of_nonneg (Nat.cast_nonneg n)).symm
    rcases eq_or_lt_of_le hhi_le with hhi_eq | hhi_lt
    · have hx_L1 : x ∈ originCylinder (L + 1) := hhi_eq ▸ hx
      have hnK : (n : ℝ) * fejerKernel n x = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        rw [mul_fejerKernel_eq hn_pos.ne' x]
        have hD : ∀ k ∈ Finset.Icc 1 n, dirichletKernel k x = (k : ℝ) := fun k hk ↦ by
          rw [dirichletKernel_def]
          have hk_lt : k < 2 ^ (L + 1) := (Finset.mem_Icc.1 hk).2.trans_lt hn_lt
          have hterm : ∀ m ∈ Finset.range k, walsh m x = 1 := fun m hm ↦
            walsh_eq_one_of_mem_originCylinder ((Finset.mem_range.1 hm).trans hk_lt) hx_L1
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
        rw [Finset.sum_congr rfl hD]
        linarith [two_mul_sum_Icc n]
      rw [hmul_abs, hnK, abs_of_nonneg (by positivity)]
      have hn_real : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hL_le
      have hpow_ge : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L + 1) / 2 := by
        rw [hhi_eq]
        have h2pow : (2 : ℝ) ^ L * ((2 : ℝ) ^ L) = (2 : ℝ) ^ (2 * (L : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        have hhalf : (2 : ℝ) ^ ((2 * (L : ℤ)) - 1) = (2 : ℝ) ^ (2 * (L : ℤ)) / 2 := by
          rw [zpow_sub₀ (by norm_num), zpow_one]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
      have hmono : (2 : ℝ) ^ L * ((2 : ℝ) ^ L + 1) / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      exact hpow_ge.trans hmono
    · have hb_is := mem_bitBlocks_iff.1 hb
      have ht1_bit : n.testBit (b.hi + 1) = false := hb_is.2.2
      have hL_bit : n.testBit L = true := testBit_leadingBit hn_pos
      have hhi1_lt_L : b.hi + 1 < L := by
        rcases eq_or_lt_of_le (show b.hi + 1 ≤ L from hhi_lt) with heq | hlt
        · rw [heq, hL_bit] at ht1_bit
          exact Bool.false_ne_true ht1_bit.symm |>.elim
        · exact hlt
      have hb_j : b ∈ bitBlocks j := by
        rw [mem_bitBlocks_iff]
        have hbit_eq : ∀ k ≤ b.hi + 1, j.testBit k = n.testBit k := fun k hk ↦ by
          have hkL : k < L := hk.trans_lt hhi1_lt_L
          have hnL : n = 2 ^ L + j := by omega
          rw [hnL, Nat.testBit_two_pow_add_gt hkL]
        refine ⟨fun k hk ↦ ?_, fun hlpos ↦ ?_, ?_⟩
        · rw [hbit_eq k ((Finset.mem_Icc.1 hk).2.trans (Nat.le_succ b.hi))]
          exact hb_is.1 k hk
        · rw [hbit_eq (b.lo - 1) (by have := b.lo_le_hi; omega)]
          exact hb_is.2.1 hlpos
        · rw [hbit_eq (b.hi + 1) le_rfl]
          exact ht1_bit
      have hstep := mul_fejerKernel_add_two_pow hj_lt.le x
      rw [hn_eq] at hstep
      rw [hmul_abs, show ((n : ℝ) * fejerKernel n x) =
          ((2 : ℝ) ^ L * fejerKernel (2 ^ L) x + (j : ℝ) * dirichletKernel (2 ^ L) x) +
            walsh (2 ^ L) x * ((j : ℝ) * fejerKernel j x) by
          simpa [Nat.cast_add, Nat.cast_pow] using hstep]
      by_cases hx_L : x ∈ originCylinder L
      · have hK_L : (2 : ℝ) ^ L * fejerKernel (2 ^ L) x = (2 : ℝ) ^ L * ((2 : ℝ) ^ L + 1) / 2 := by
          rw [fejerKernel_two_pow_of_mem_originCylinder hx_L]
          ring
        have hD_L : dirichletKernel (2 ^ L) x = (2 : ℝ) ^ L := dirichletKernel_two_pow_of_mem hx_L
        have hj_bound : |(j : ℝ) * fejerKernel j x| ≤ (j : ℝ) * ((j : ℝ) + 1) / 2 := by
          by_cases hj0 : j = 0
          · rw [hj0]; simp
          · rw [mul_fejerKernel_eq hj0 x]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hle : ∀ k ∈ Finset.Icc 1 j, |dirichletKernel k x| ≤ (k : ℝ) := fun k _ ↦
              abs_dirichletKernel_le k x
            refine (Finset.sum_le_sum hle).trans ?_
            linarith [two_mul_sum_Icc j]
        have htri_diff : (2 : ℝ) ^ (2 * (L : ℤ) - 1) ≤
            ((2 : ℝ) ^ L * ((2 : ℝ) ^ L + 1) / 2 + (j : ℝ) * (2 : ℝ) ^ L) -
              (j : ℝ) * ((j : ℝ) + 1) / 2 := by
          have hj_le_real : (j : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hj_lt.le
          have hj_nonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
          have hpow2L : (2 : ℝ) ^ L * ((2 : ℝ) ^ L) = (2 : ℝ) ^ (2 * (L : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
          have hhalf : (2 : ℝ) ^ (2 * (L : ℤ) - 1) = (2 : ℝ) ^ (2 * (L : ℤ)) / 2 := by
            rw [zpow_sub₀ (by norm_num), zpow_one]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
        have hrev := abs_sub_abs_le_abs_add
          ((2 : ℝ) ^ L * fejerKernel (2 ^ L) x + (j : ℝ) * dirichletKernel (2 ^ L) x)
          (walsh (2 ^ L) x * ((j : ℝ) * fejerKernel j x))
        rw [abs_mul, abs_walsh, one_mul, hK_L, hD_L,
          abs_of_nonneg (by positivity)] at hrev
        have hpow_mono : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ (2 : ℝ) ^ (2 * (L : ℤ) - 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hsub : (2 : ℝ) ^ (2 * (L : ℤ) - 1) ≤
            |((2 : ℝ) ^ L * ((2 : ℝ) ^ L + 1) / 2 + (j : ℝ) * (2 : ℝ) ^ L) +
              walsh (2 ^ L) x * ((j : ℝ) * fejerKernel j x)| := by
          linarith [hj_bound, htri_diff, hrev]
        rw [hK_L, hD_L]
        exact hpow_mono.trans hsub
      · by_cases hx_t : ∃ t < L, x ∈ cylinder L (basisVec t)
        · obtain ⟨t, htL, hxt⟩ := hx_t
          have hbt : b.hi + 1 ≤ t := by
            by_contra hlt
            have h1 := hxt t htL
            have h0 : x t = 0 := hx t (by omega)
            rw [basisVec_self, h0] at h1
            exact one_ne_zero h1.symm
          have hK_L : (2 : ℝ) ^ L * fejerKernel (2 ^ L) x = (2 : ℝ) ^ (L + t - 1) := by
            rw [fejerKernel_two_pow_of_mem_cylinder_basisVec htL hxt,
              ← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show (L : ℤ) + ((t : ℤ) - 1) = ((L + t - 1 : ℕ) : ℤ) by omega, zpow_natCast]
          have hD_L : dirichletKernel (2 ^ L) x = 0 := dirichletKernel_two_pow_of_notMem hx_L
          have hjk := mul_fejerKernel_on_cylinder_basisVec hj_lt htL hxt
          dsimp only at hjk
          set j_gt := j - j % 2 ^ (t + 1)
          set j_lt := j % 2 ^ t
          have hj_gt_le : j_gt ≤ 2 ^ L - 2 ^ (t + 1) := by
            set q : ℕ := 2 ^ (t + 1)
            have hq_pos : 0 < q := by positivity
            have hpow_dvd : q ∣ 2 ^ L := Nat.pow_dvd_pow 2 htL
            have hj_gt_mul : j_gt = (j / q) * q := by
              dsimp [j_gt, q]
              have hdm := Nat.div_add_mod j (2 ^ (t + 1))
              rw [mul_comm (2 ^ (t + 1)) (j / 2 ^ (t + 1))] at hdm
              exact Nat.sub_eq_of_eq_add hdm.symm
            have hmul_lt : (j / q) * q < (2 ^ L / q) * q := by
              calc
                (j / q) * q ≤ j := Nat.div_mul_le_self j q
                _ < 2 ^ L := hj_lt
                _ = (2 ^ L / q) * q := (Nat.div_mul_cancel hpow_dvd).symm
            have hdiv_lt : j / q < 2 ^ L / q := Nat.lt_of_mul_lt_mul_right hmul_lt
            have hstep_le : j / q + 1 ≤ 2 ^ L / q := hdiv_lt
            calc
              j_gt = (j / q) * q := hj_gt_mul
              _ = (j / q + 1) * q - q := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
              _ ≤ (2 ^ L / q) * q - q := Nat.sub_le_sub_right (Nat.mul_le_mul_right q hstep_le) q
              _ = 2 ^ L - 2 ^ (t + 1) := by rw [Nat.div_mul_cancel hpow_dvd]
          have hj_nonneg : 0 ≤ (j : ℝ) * fejerKernel j x := by
            rw [hjk]
            by_cases hjt : j.testBit t = true
            · rw [ite_eq_left hjt]
              have h1 : 0 ≤ (2 : ℝ) ^ ((t : ℤ) - 1) * (j_gt : ℝ) := by positivity
              have hlt2 : j_lt < 2 ^ t := Nat.mod_lt j (by positivity)
              have hlt_real : (j_lt : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hlt2.le
              have hquad : 0 ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ t + 1) / 2 + (j_lt : ℝ) * (2 : ℝ) ^ t -
                  (j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2 := by
                nlinarith [show (0 : ℝ) ≤ (j_lt : ℝ) by positivity,
                  show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity]
              linarith
            · have hjtf : j.testBit t = false := by
                cases h : j.testBit t <;> [rfl; exact False.elim (hjt h)]
              rw [ite_eq_right (by rw [hjtf]; simp)]
              positivity
          have hj_upper : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤
              (2 : ℝ) ^ (L + t - 1) - (j : ℝ) * fejerKernel j x := by
            have hpow_gt : (2 : ℝ) ^ ((t : ℤ) - 1) * (j_gt : ℝ) ≤
                (2 : ℝ) ^ (L + t - 1) - (2 : ℝ) ^ (2 * t) := by
              have hgt_r : (j_gt : ℝ) ≤ (2 : ℝ) ^ L - (2 : ℝ) ^ (t + 1) := by
                have h2le : 2 ^ (t + 1) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos htL
                have := Nat.cast_le (α := ℝ).2 hj_gt_le
                rwa [Nat.cast_sub h2le, Nat.cast_pow, Nat.cast_pow] at this
              have hmul1 : (2 : ℝ) ^ ((t : ℤ) - 1) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + t - 1) := by
                rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                  show ((t : ℤ) - 1) + (L : ℤ) = ((L + t - 1 : ℕ) : ℤ) by omega, zpow_natCast]
              have hmul2 : (2 : ℝ) ^ ((t : ℤ) - 1) * (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ (2 * t) := by
                rw [← zpow_natCast (2 : ℝ) (t + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                  show ((t : ℤ) - 1) + ((t + 1 : ℕ) : ℤ) = ((2 * t : ℕ) : ℤ) by omega, zpow_natCast]
              have hle :=
                mul_le_mul_of_nonneg_left hgt_r (by positivity : 0 ≤ (2 : ℝ) ^ ((t : ℤ) - 1))
              rw [mul_sub, hmul1, hmul2] at hle
              exact hle
            rw [hjk]
            have hjb_eq : j.testBit (b.hi + 1) = false := by
              have hnL : n = 2 ^ L + j := by omega
              rw [hnL, Nat.testBit_two_pow_add_gt hhi1_lt_L] at ht1_bit
              exact ht1_bit
            by_cases hjt : j.testBit t = true
            · rw [ite_eq_left hjt]
              have hlt_t : b.hi + 1 < t := by
                by_contra hle
                have heq : t = b.hi + 1 := by omega
                rw [heq, hjb_eq] at hjt
                exact Bool.false_ne_true hjt
              have hjlt_bit : j_lt.testBit (b.hi + 1) = false := by
                dsimp [j_lt]
                rw [Nat.testBit_mod_two_pow, decide_eq_true hlt_t, Bool.true_and, hjb_eq]
              have hjlt_xor : j_lt + 2 ^ (b.hi + 1) < 2 ^ t := by
                set p : ℕ := b.hi + 1
                have hp_lt : p < t := hlt_t
                have hdiv_mod : j_lt = (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) + j_lt % 2 ^ (p + 1) := by
                  have h := Nat.div_add_mod j_lt (2 ^ (p + 1))
                  rw [mul_comm (2 ^ (p + 1)) (j_lt / 2 ^ (p + 1))] at h
                  exact h.symm
                have hmod_eq_p : j_lt % 2 ^ (p + 1) = j_lt % 2 ^ p := by
                  have hdiv0 : (j_lt % 2 ^ (p + 1)) / 2 ^ p = 0 := by
                    have hlt2 : (j_lt % 2 ^ (p + 1)) / 2 ^ p < 2 := by
                      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_succ']
                      exact Nat.mod_lt j_lt (by positivity)
                    have hbit1 : j_lt.testBit p = (j_lt % 2 ^ (p + 1)).testBit p := by
                      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
                        decide_eq_true (Nat.lt_succ_self p), decide_eq_true hp_lt]
                      simpa using hjb_eq.trans hjlt_bit.symm
                    have hbit2 : (j_lt % 2 ^ (p + 1)).testBit p =
                        decide ((j_lt % 2 ^ (p + 1)) / 2 ^ p = 1) := by
                      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hlt2]
                    have hdec : decide ((j_lt % 2 ^ (p + 1)) / 2 ^ p = 1) = false := by
                      have htb : (j_lt % 2 ^ (p + 1)).testBit p = false := by
                        rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self p),
                          Bool.true_and]
                        exact hjlt_bit
                      exact hbit2.symm.trans htb
                    have hne1 : (j_lt % 2 ^ (p + 1)) / 2 ^ p ≠ 1 := by
                      intro heq
                      rw [heq] at hdec
                      simp at hdec
                    rcases Nat.eq_zero_or_pos ((j_lt % 2 ^ (p + 1)) / 2 ^ p) with h0 | hpos
                    · exact h0
                    · exfalso
                      have hle1 : 1 ≤ (j_lt % 2 ^ (p + 1)) / 2 ^ p := hpos
                      exact hne1 (by omega)
                  have hrem : (j_lt % 2 ^ (p + 1)) % 2 ^ p = j_lt % 2 ^ p :=
                    Nat.mod_mod_of_dvd j_lt (Nat.pow_dvd_pow 2 (Nat.le_succ p))
                  have hdm := Nat.div_add_mod (j_lt % 2 ^ (p + 1)) (2 ^ p)
                  rw [hdiv0, mul_zero, zero_add, hrem] at hdm
                  exact hdm.symm
                have hmod_lt : j_lt % 2 ^ p < 2 ^ p := Nat.mod_lt j_lt (by positivity)
                have hpow_dvd : 2 ^ (p + 1) ∣ 2 ^ t := Nat.pow_dvd_pow 2 hp_lt
                have hq_lt : j_lt / 2 ^ (p + 1) < 2 ^ t / 2 ^ (p + 1) := by
                  have hjlt_lt : j_lt < 2 ^ t := Nat.mod_lt j (by positivity)
                  have hmul_lt : (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) <
                      (2 ^ t / 2 ^ (p + 1)) * 2 ^ (p + 1) := by
                    calc
                      (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) ≤ j_lt := Nat.div_mul_le_self _ _
                      _ < 2 ^ t := hjlt_lt
                      _ = (2 ^ t / 2 ^ (p + 1)) * 2 ^ (p + 1) := (Nat.div_mul_cancel hpow_dvd).symm
                  exact Nat.lt_of_mul_lt_mul_right hmul_lt
                have hdiv_step : j_lt / 2 ^ (p + 1) + 1 ≤ 2 ^ t / 2 ^ (p + 1) := hq_lt
                have h2p1 : 2 ^ p + 2 ^ p = 2 ^ (p + 1) := by rw [Nat.pow_succ]; ring
                have hj_sum_eq :
                    j_lt + 2 ^ p =
                      (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) + (j_lt % 2 ^ p + 2 ^ p) := by
                  conv_lhs => rw [hdiv_mod, hmod_eq_p, add_assoc]
                calc
                  j_lt + 2 ^ p
                      = (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) + (j_lt % 2 ^ p + 2 ^ p) := hj_sum_eq
                  _ < (j_lt / 2 ^ (p + 1)) * 2 ^ (p + 1) + 2 ^ (p + 1) := by omega
                  _ = (j_lt / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ (2 ^ t / 2 ^ (p + 1)) * 2 ^ (p + 1) :=
                        Nat.mul_le_mul_right _ hdiv_step
                  _ = 2 ^ t := Nat.div_mul_cancel hpow_dvd
              have hd_ge : (2 : ℝ) ^ (b.hi + 1) ≤ (2 : ℝ) ^ t - 1 - (j_lt : ℝ) := by
                have hle : j_lt + 2 ^ (b.hi + 1) ≤ 2 ^ t - 1 := by omega
                have hle_r : (j_lt : ℝ) + (2 : ℝ) ^ (b.hi + 1) ≤ (2 : ℝ) ^ t - 1 := by
                  have hcast := Nat.cast_le (α := ℝ).2 hle
                  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
                  rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
                    at hcast
                linarith
              set d : ℝ := (2 : ℝ) ^ t - 1 - (j_lt : ℝ)
              have hid : (2 : ℝ) ^ (2 * t) -
                  ((2 : ℝ) ^ t * ((2 : ℝ) ^ t + 1) / 2 + (j_lt : ℝ) * (2 : ℝ) ^ t -
                    (j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2) = d * (d + 1) / 2 := by
                have h2t2 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
                  rw [two_mul, pow_add]
                dsimp [d]
                nlinarith
              have hd_sq : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ d * (d + 1) / 2 := by
                have h1 :
                    (2 : ℝ) ^ (b.hi + 1) * ((2 : ℝ) ^ (b.hi + 1) + 1) / 2 ≤ d * (d + 1) / 2 := by
                  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (b.hi + 1) by positivity]
                have h2 : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤
                    (2 : ℝ) ^ (b.hi + 1) * ((2 : ℝ) ^ (b.hi + 1) + 1) / 2 := by
                  have hz : (2 : ℝ) ^ (b.hi + 1) * (2 : ℝ) ^ (b.hi + 1) =
                      (2 : ℝ) ^ ((2 * (b.hi : ℤ)) + 2) := by
                    rw [← zpow_natCast (2 : ℝ) (b.hi + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    congr 1; omega
                  have hz_le : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤
                      (2 : ℝ) ^ ((2 * (b.hi : ℤ)) + 2) / 2 := by
                    rw [show (2 : ℝ) ^ ((2 * (b.hi : ℤ)) + 2) / 2 =
                        (2 : ℝ) ^ (((2 * (b.hi : ℤ)) + 2) - 1) by
                      rw [zpow_sub₀ (by norm_num), zpow_one]]
                    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
                  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (b.hi + 1) by positivity]
                exact h2.trans h1
              linarith
            · have hjtf : j.testBit t = false := by
                cases h : j.testBit t <;> [rfl; exact False.elim (hjt h)]
              rw [ite_eq_right (by rw [hjtf]; simp)]
              have hlt_real : (j_lt : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
                have hlt2 : j_lt ≤ 2 ^ t - 1 := by
                  have := Nat.mod_lt j (by positivity : 0 < 2 ^ t)
                  omega
                have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
                have := Nat.cast_le (α := ℝ).2 hlt2
                rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at this
              have hquad_le : (j_lt : ℝ) * ((j_lt : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (2 * t) / 2 := by
                have h2t2 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
                  rw [two_mul, pow_add]
                nlinarith [show (0 : ℝ) ≤ (j_lt : ℝ) by positivity,
                  show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity]
              have hgap : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ (2 : ℝ) ^ (2 * t) / 2 := by
                have hdiv2 : (2 : ℝ) ^ (2 * t) / 2 = (2 : ℝ) ^ ((2 * (t : ℤ)) - 1) := by
                  rw [← zpow_natCast (2 : ℝ) (2 * t), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
                    zpow_one]
                  simp
                rw [hdiv2]
                exact zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith
          have hplus : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) ≤ (2 : ℝ) ^ (L + t - 1) := by
            rw [← zpow_natCast (2 : ℝ) (L + t - 1)]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          rw [hK_L, hD_L, mul_zero, add_zero]
          rcases eq_or_eq_neg_of_abs_eq (abs_walsh (2 ^ L) x) with hw | hw
          · have hnn : 0 ≤ (2 : ℝ) ^ (L + t - 1) + (j : ℝ) * fejerKernel j x := by
              linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (L + t - 1) by positivity]
            rw [hw, one_mul, abs_of_nonneg hnn]
            linarith
          · rw [hw, neg_one_mul, ← sub_eq_add_neg, abs_of_nonneg (by
                have h0 : (0 : ℝ) < (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) := by positivity
                linarith)]
            exact hj_upper
        · push Not at hx_t
          rw [fejerKernel_two_pow_of_notMem hx_L hx_t, dirichletKernel_two_pow_of_notMem hx_L,
            mul_zero, mul_zero, add_zero, zero_add, abs_mul, abs_walsh, one_mul]
          have hmul_j : |(j : ℝ) * fejerKernel j x| = (j : ℝ) * |fejerKernel j x| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
          rw [hmul_j]
          exact ih j (by omega) b hb_j x hx

/-- Lower bound on `E_{t_i} = I_{t_i + 1}(e_{t_i + 1} + e_{t_i + 2})` (`corollary1`, top endpoint):
$$n |K_n(x)| \ge 2^{2 t_i - 5}.$$ -/
theorem mul_abs_fejerKernel_ge_on_blockTop {n : ℕ} {b : BitBlock} (hb : b ∈ bitBlocks n)
    {x : DyadicGroup} (hx : x ∈ cylinder (b.hi + 1) (basisVec (b.hi + 1) + basisVec (b.hi + 2))) :
    (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 5) ≤ (n : ℝ) * |fejerKernel n x| := by
  have hx0 : x ∈ originCylinder (b.hi + 1) := fun j hj ↦ by
    have := hx j hj
    simpa [basisVec_apply, show j ≠ b.hi + 1 by omega, show j ≠ b.hi + 2 by omega] using this
  have h1 := mul_abs_fejerKernel_ge_two_pow_on_originCylinder_hi_succ n b hb x hx0
  have hle : (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 5) ≤ (2 : ℝ) ^ ((2 * (b.hi : ℤ)) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact hle.trans h1

/-- Explicit `n = 3` counterexample showing why `corollary1`'s `E_{l_i}` bound fails at `l_1 = 0`:
for `n = 3 = 2^0 + 2^1`, the sole maximal block has `l_1 = 0`, `t_1 = 1`, and on the interpreted set
`I_2(e_0 + e_1)` at `x = e_0 + e_1`, `3 * |K_3(x)| = 0 < 2^(-5)`. -/
theorem counterexample_fejerKernel_three_bottom :
    ∃ (b : BitBlock) (x : DyadicGroup),
      b ∈ bitBlocks 3 ∧ b.lo = 0 ∧
      x ∈ cylinder 2 (basisVec 0 + basisVec 1) ∧
      (3 : ℝ) * |fejerKernel 3 x| < (2 : ℝ) ^ (-5 : ℤ) := by
  refine ⟨⟨0, 1, by omega⟩, basisVec 0 + basisVec 1, ?_, rfl, self_mem_cylinder 2 _, ?_⟩
  · rw [mem_bitBlocks_iff]
    refine ⟨fun k hk ↦ ?_, fun h ↦ by exact False.elim ((Nat.lt_irrefl 0) h), ?_⟩
    · rw [Finset.mem_Icc] at hk
      have hk_le : k ≤ 1 := hk.2
      interval_cases k <;> decide
    · decide
  · have h3ne : (3 : ℕ) ≠ 0 := by omega
    have hK3 : (3 : ℝ) * fejerKernel 3 (basisVec 0 + basisVec 1) = 0 := by
      have hmul := mul_fejerKernel_eq h3ne (basisVec 0 + basisVec 1)
      norm_cast at hmul ⊢
      rw [hmul]
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hD1 : dirichletKernel 1 (basisVec 0 + basisVec 1) = 1 := dirichletKernel_one _
      have hD2 : dirichletKernel 2 (basisVec 0 + basisVec 1) = 0 := by
        change dirichletKernel (2 ^ 1) (basisVec 0 + basisVec 1) = 0
        refine dirichletKernel_two_pow_of_notMem fun h ↦ ?_
        have h0 := h 0 (by omega)
        simp [basisVec_apply] at h0
      have hD3 : dirichletKernel 3 (basisVec 0 + basisVec 1) = -1 := by
        change dirichletKernel (1 + 2 ^ 1) (basisVec 0 + basisVec 1) = -1
        rw [dirichletKernel_add_two_pow (by omega)]
        have hD2' : dirichletKernel (2 ^ 1) (basisVec 0 + basisVec 1) = 0 := hD2
        rw [hD2', zero_add, walsh_two_pow,
          rademacher_apply_one (by simp [basisVec_apply])]
        norm_num
      rw [hD1, hD2, hD3]
      norm_num
    have hK0 : fejerKernel 3 (basisVec 0 + basisVec 1) = 0 := by
      nlinarith
    rw [hK0, abs_zero, mul_zero]
    norm_num

end MeasureTheory.WalshFourier
