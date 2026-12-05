/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HypothesisTesting.IntervalConditionalLower.Oracle

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.LinarithCast

/-!
# Multi-Scale Block Mixture for Interval Conditional Lower Bounds

Formalization of the multi-scale shifted alternating block mixture `(μ_{j, s, σ})` on `Fin N`
for the Canonne–Ron–Servedio (2015) `Ω(log N / log log N)` lower bound on uniformity testing with
interval conditional samples (`INTCOND`), including scale and block-count bounds, total variation
distance from `uniformFin N`, likelihood-ratio formulas, short-interval shift invariance,
long-interval average weight bounds, and cyclic separation independence, proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- **Scale parameters**: `PaperLib.Statistics.HypothesisTesting.scaleR`,
  `PaperLib.Statistics.HypothesisTesting.scaleK`,
  `PaperLib.Statistics.HypothesisTesting.scaleM`,
  `PaperLib.Statistics.HypothesisTesting.blockSize`,
  `PaperLib.Statistics.HypothesisTesting.blockCount`.
- **Shifted alternating block distributions**:
  `PaperLib.Statistics.HypothesisTesting.cyclicOffset`,
  `PaperLib.Statistics.HypothesisTesting.pairBlock`,
  `PaperLib.Statistics.HypothesisTesting.remBlock`,
  `PaperLib.Statistics.HypothesisTesting.boolSign`,
  `PaperLib.Statistics.HypothesisTesting.blockWeight`,
  `PaperLib.Statistics.HypothesisTesting.blockDist`,
  `PaperLib.Statistics.HypothesisTesting.avgBlockWeight`,
  `PaperLib.Statistics.HypothesisTesting.boundaryShifts`,
  `PaperLib.Statistics.HypothesisTesting.cyclicDist`.

## Main results

- `PaperLib.Statistics.HypothesisTesting.scale_bounds`: scale hierarchy, remainder lower bound,
  and `PaperLib.Statistics.HypothesisTesting.disjoint_scale_bands`: pairwise disjointness of scale
  bands `[B_j / K, K B_j]`.
- `PaperLib.Statistics.HypothesisTesting.isFiniteProbDist_blockDist`,
  `PaperLib.Statistics.HypothesisTesting.one_eighth_lt_finiteTVDist_blockDist`,
  `PaperLib.Statistics.HypothesisTesting.intervalCondDist_blockDist_div_uniform`: normalization,
  total variation distance exceeding `1 / 8`, and conditional likelihood-ratio formula.
- `PaperLib.Statistics.HypothesisTesting.card_boundaryShifts_lt`,
  `PaperLib.Statistics.HypothesisTesting.blockWeight_eq_avgBlockWeight_of_notMem`,
  `PaperLib.Statistics.HypothesisTesting.avgBlockWeight_le_of_long`,
  `PaperLib.Statistics.HypothesisTesting.card_cyclicDist_lt`,
  `PaperLib.Statistics.HypothesisTesting.avg_prod_blockWeight_eq_one`: short-interval shift
  invariance, long-interval average density bound, and cyclic separation independence.

## References

- C. L. Canonne, D. Ron, and R. A. Servedio, *Testing probability distributions using conditional
  samples*, SIAM J. Comput. 44(3), 540–616, 2015.
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, New York, 2009,
  DOI `10.1007/b13794`.
- B. Yu, *Assouad, Fano, and Le Cam*, in *Festschrift for Lucien Le Cam*, Springer, 1997,
  DOI `10.1007/978-1-4612-1880-7_29`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace PaperLib.Statistics.HypothesisTesting

/-! ### 3. The Multi-Scale Block Mixture -/

/-- Number of geometric scales `r = 20 T`. -/
@[expose]
def scaleR (T : ℕ) : ℕ :=
  20 * T

/-- Scale separation factor `K = 120 T^2`. -/
@[expose]
def scaleK (T : ℕ) : ℕ :=
  120 * T ^ 2

/-- Geometric scale ratio `M = 2 K^2 = 28800 T^4`. -/
@[expose]
def scaleM (T : ℕ) : ℕ :=
  2 * (scaleK T) ^ 2

/-- Sub-block size `B_j = M^{r - j}` at scale `j`. -/
@[expose]
def blockSize (T j : ℕ) : ℕ :=
  (scaleM T) ^ (scaleR T - j)

/-- Number of alternating block pairs `m_j = ⌊N / (2 B_j)⌋` at scale `j`. -/
@[expose]
def blockCount (N T j : ℕ) : ℕ :=
  N / (2 * blockSize T j)

/-- Definitional unfolding of `scaleR`. -/
theorem scaleR_def (T : ℕ) : scaleR T = 20 * T :=
  rfl

/-- Definitional unfolding of `scaleK`. -/
theorem scaleK_def (T : ℕ) : scaleK T = 120 * T ^ 2 :=
  rfl

/-- Definitional unfolding of `scaleM`. -/
theorem scaleM_def (T : ℕ) : scaleM T = 2 * (scaleK T) ^ 2 :=
  rfl

/-- Explicit polynomial expression `scaleM T = 28800 * T ^ 4`. -/
theorem scaleM_eq (T : ℕ) : scaleM T = 28800 * T ^ 4 := by
  simp only [scaleM_def, scaleK_def]
  ring

/-- Definitional unfolding of `blockSize`. -/
theorem blockSize_def (T j : ℕ) : blockSize T j = (scaleM T) ^ (scaleR T - j) :=
  rfl

/-- Definitional unfolding of `blockCount`. -/
theorem blockCount_def (N T j : ℕ) : blockCount N T j = N / (2 * blockSize T j) :=
  rfl

/-- Lower bound `1 ≤ scaleR T` for `1 ≤ T`. -/
theorem one_le_scaleR {T : ℕ} (hT : 1 ≤ T) : 1 ≤ scaleR T := by
  rw [scaleR_def]; omega

/-- Lower bound `120 ≤ scaleK T` for `1 ≤ T`. -/
theorem scaleK_ge {T : ℕ} (hT : 1 ≤ T) : 120 ≤ scaleK T := by
  rw [scaleK_def]
  have : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
  omega

/-- Lower bound `28800 ≤ scaleM T` for `1 ≤ T`. -/
theorem scaleM_ge {T : ℕ} (hT : 1 ≤ T) : 28800 ≤ scaleM T := by
  rw [scaleM_eq]
  have : 1 ≤ T ^ 4 := Nat.one_le_pow 4 T hT
  omega

/-- Positivity of `blockSize T j` when `1 ≤ T`. -/
theorem blockSize_pos {T : ℕ} (hT : 1 ≤ T) (j : ℕ) : 0 < blockSize T j := by
  rw [blockSize_def]
  exact Nat.pow_pos (lt_of_lt_of_le (by norm_num) (scaleM_ge hT))

/-- Scale and block-count bounds (`lem:stat-ht-intcond-scale-bounds`). -/
theorem scale_bounds {N T j : ℕ} (hT : 1 ≤ T) (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N)
    (hj : j < scaleR T) :
    scaleM T ≤ blockSize T j ∧
      blockSize T j ≤ (scaleM T) ^ (scaleR T) ∧
      2 * blockSize T j ≤ N / 4 ∧
      4 ≤ blockCount N T j ∧
      (3 / 4 : ℝ) * N < 2 * (blockSize T j : ℝ) * (blockCount N T j : ℝ) ∧
      2 * blockSize T j * blockCount N T j ≤ N ∧
      (2 * blockCount N T j + 1 : ℝ) ≤ 2 * (N : ℝ) / (blockSize T j : ℝ) := by
  have hM1 : 1 ≤ scaleM T := by have := scaleM_ge hT; omega
  have hB_ge_M : scaleM T ≤ blockSize T j := by
    simpa [blockSize_def] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ scaleR T - j)
  have hB_le_Mr : blockSize T j ≤ (scaleM T) ^ (scaleR T) := by
    simpa [blockSize_def] using Nat.pow_le_pow_right hM1 (Nat.sub_le _ _)
  have h8B_le_N : 8 * blockSize T j ≤ N := le_trans (Nat.mul_le_mul_left 8 hB_le_Mr) hN
  have hBpos : 0 < blockSize T j := blockSize_pos hT j
  have hm_ge_4 : 4 ≤ blockCount N T j :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * blockSize T j)).mpr (by omega)
  have h2Bm_le_N : 2 * blockSize T j * blockCount N T j ≤ N := by
    rw [blockCount_def, mul_comm (2 * blockSize T j) _]
    exact Nat.div_mul_le_self N (2 * blockSize T j)
  have hN_lt : N < 2 * blockSize T j * (blockCount N T j + 1) := by
    have h1 := Nat.lt_mul_div_succ N (by omega : 0 < 2 * blockSize T j)
    rwa [← blockCount_def] at h1
  have h2Bm_real : (3 / 4 : ℝ) * N < 2 * (blockSize T j : ℝ) * (blockCount N T j : ℝ) := by
    have h1 : (N : ℝ) < 2 * (blockSize T j : ℝ) * ((blockCount N T j : ℝ) + 1) := by
      exact_mod_cast hN_lt
    have h2 : 8 * (blockSize T j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h8B_le_N
    linarith
  have h2m1_real : (2 * blockCount N T j + 1 : ℝ) ≤ 2 * (N : ℝ) / (blockSize T j : ℝ) := by
    have hBposR : (0 : ℝ) < blockSize T j := Nat.cast_pos.mpr hBpos
    have h1 : 2 * (blockSize T j : ℝ) * (blockCount N T j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast h2Bm_le_N
    have h2 : (blockSize T j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : blockSize T j ≤ N)
    exact (le_div_iff₀ hBposR).mpr (by linarith)
  exact ⟨hB_ge_M, hB_le_Mr, by omega, hm_ge_4, h2Bm_real, h2Bm_le_N, h2m1_real⟩

/-- Strictly separating scale inequality `K * B_{j'} < B_j / K` for `j < j' < r`. -/
theorem scaleK_mul_blockSize_lt_div {T j j' : ℕ} (hT : 1 ≤ T) (hjj' : j < j')
    (hj' : j' < scaleR T) :
    (scaleK T : ℝ) * (blockSize T j' : ℝ) < (blockSize T j : ℝ) / (scaleK T : ℝ) := by
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by have := scaleK_ge hT; omega)
  have hB'pos : (0 : ℝ) < blockSize T j' := Nat.cast_pos.mpr (blockSize_pos hT j')
  have hMpos : 0 < scaleM T := by have := scaleM_ge hT; omega
  have hsub : scaleR T - j' + 1 ≤ scaleR T - j := by omega
  have hpow : (scaleM T) ^ (scaleR T - j' + 1) ≤ (scaleM T) ^ (scaleR T - j) :=
    Nat.pow_le_pow_right hMpos hsub
  have hnat : blockSize T j' * scaleM T ≤ blockSize T j := by
    simpa [blockSize_def, pow_succ] using hpow
  have hreal : (blockSize T j' : ℝ) * (2 * (scaleK T : ℝ) ^ 2) ≤ (blockSize T j : ℝ) := by
    have hMeq : (scaleM T : ℝ) = 2 * (scaleK T : ℝ) ^ 2 := by exact_mod_cast scaleM_def T
    rw [← hMeq]
    exact_mod_cast hnat
  refine (lt_div_iff₀ hKpos).mpr ?_
  have hK2pos : (0 : ℝ) < (scaleK T : ℝ) ^ 2 := sq_pos_of_pos hKpos
  calc
    (scaleK T : ℝ) * (blockSize T j' : ℝ) * (scaleK T : ℝ)
      = (blockSize T j' : ℝ) * (scaleK T : ℝ) ^ 2 := by ring
    _ < (blockSize T j' : ℝ) * (2 * (scaleK T : ℝ) ^ 2) := by nlinarith
    _ ≤ (blockSize T j : ℝ) := hreal

/-- Pairwise disjointness of scale bands `[B_j / K, K B_j]` for distinct `j ≠ j'` in
`{0, ..., r - 1}`. -/
theorem disjoint_scale_bands {T j j' : ℕ} (hT : 1 ≤ T) (hj : j < scaleR T)
    (hj' : j' < scaleR T) (hne : j ≠ j') :
    Disjoint
      (Set.Icc ((blockSize T j : ℝ) / (scaleK T : ℝ)) ((scaleK T : ℝ) * (blockSize T j : ℝ)))
      (Set.Icc ((blockSize T j' : ℝ) / (scaleK T : ℝ))
        ((scaleK T : ℝ) * (blockSize T j' : ℝ))) := by
  rw [Set.disjoint_iff]
  intro x ⟨hxj, hxj'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := scaleK_mul_blockSize_lt_div hT hlt hj'
    linarith [hxj.left, hxj'.right]
  · have hsep := scaleK_mul_blockSize_lt_div hT hgt hj
    linarith [hxj'.left, hxj.right]

/-- Cyclic offset `d_s(x) = (x + N - s) mod N ∈ {0, ..., N - 1}` on `Fin N`. -/
@[expose]
def cyclicOffset {N : ℕ} (s x : Fin N) : ℕ :=
  (x.val + N - s.val) % N

/-- Definitional unfolding of `cyclicOffset`. -/
theorem cyclicOffset_def {N : ℕ} (s x : Fin N) :
    cyclicOffset s x = (x.val + N - s.val) % N :=
  rfl

/-- `cyclicOffset s x` equals the `Fin N` difference `(x - s).val`. -/
theorem cyclicOffset_eq_sub_val {N : ℕ} (s x : Fin N) :
    cyclicOffset s x = (x - s).val := by
  rw [cyclicOffset_def, Fin.sub_def]
  congr 1
  omega

/-- Strict upper bound `cyclicOffset s x < N`. -/
theorem cyclicOffset_lt {N : ℕ} (s x : Fin N) :
    cyclicOffset s x < N := by
  rw [cyclicOffset_eq_sub_val]
  exact (x - s).isLt

/-- Bijection between `Fin N` and `Fin N` induced by `x ↦ x - s`. -/
@[expose]
def cyclicOffsetEquiv {N : ℕ} [NeZero N] (s : Fin N) : Fin N ≃ Fin N where
  toFun x := x - s
  invFun y := y + s
  left_inv x := sub_add_cancel x s
  right_inv y := add_sub_cancel_right y s

/-- `cyclicOffset s x` equals `(cyclicOffsetEquiv s x).val`. -/
theorem cyclicOffset_eq_equiv_val {N : ℕ} [NeZero N] (s x : Fin N) :
    cyclicOffset s x = (cyclicOffsetEquiv s x).val :=
  cyclicOffset_eq_sub_val s x

private theorem card_filter_cyclicOffset_Ico {N : ℕ} [NeZero N] (s : Fin N) {a b : ℕ}
    (hb : b ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ cyclicOffset s x ∧ cyclicOffset s x < b).card =
      b - a := by
  have heq :
      (Finset.univ.filter fun x : Fin N ↦ a ≤ cyclicOffset s x ∧ cyclicOffset s x < b) =
        (Finset.univ.filter fun y : Fin N ↦ a ≤ y.val ∧ y.val < b).map
          (cyclicOffsetEquiv s).symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨cyclicOffsetEquiv s x, ?_, (cyclicOffsetEquiv s).left_inv x⟩
      simpa [cyclicOffset_eq_equiv_val] using hx
    · rintro ⟨y, hy, rfl⟩
      simpa [cyclicOffset_eq_equiv_val, (cyclicOffsetEquiv s).right_inv y] using hy
  rw [heq, Finset.card_map]
  have hval :
      ((Finset.univ.filter fun y : Fin N ↦ a ≤ y.val ∧ y.val < b).map Fin.valEmbedding) =
        Finset.Ico a b := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hn ↦ ⟨⟨n, lt_of_lt_of_le hn.right hb⟩, hn, rfl⟩⟩
  rw [← Finset.card_map (f := Fin.valEmbedding), hval, Nat.card_Ico]

/-- Block pair `P_{j, s, k} = {x ∈ Fin N | 2 k B_j ≤ d_s(x) < 2 (k + 1) B_j}`. -/
@[expose]
def pairBlock {N : ℕ} (T j : ℕ) (s : Fin N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦
    2 * k * blockSize T j ≤ cyclicOffset s x ∧ cyclicOffset s x < 2 * (k + 1) * blockSize T j

/-- Definitional unfolding of `pairBlock`. -/
theorem pairBlock_def {N : ℕ} (T j : ℕ) (s : Fin N) (k : ℕ) :
    pairBlock T j s k =
      Finset.univ.filter fun x : Fin N ↦
        2 * k * blockSize T j ≤ cyclicOffset s x ∧
          cyclicOffset s x < 2 * (k + 1) * blockSize T j :=
  rfl

/-- Remainder set `R_{j, s} = {x ∈ Fin N | 2 B_j m_j ≤ d_s(x)}`. -/
@[expose]
def remBlock (N T j : ℕ) (s : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦ 2 * blockSize T j * blockCount N T j ≤ cyclicOffset s x

/-- Pairwise disjointness of distinct `pairBlock`s. -/
theorem disjoint_pairBlock {N : ℕ} (T j : ℕ) (s : Fin N) {k k' : ℕ} (hne : k ≠ k') :
    Disjoint (pairBlock T j s k) (pairBlock T j s k') := by
  rw [Finset.disjoint_left]
  intro x hxk hxk'
  simp only [pairBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxk hxk'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : 2 * (k + 1) * blockSize T j ≤ 2 * k' * blockSize T j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlt)
    omega
  · have hstep : 2 * (k' + 1) * blockSize T j ≤ 2 * k * blockSize T j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hgt)
    omega

/-- Sign helper `sgn(true) = +1`, `sgn(false) = -1`. -/
@[expose]
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 :=
  rfl

/-- `boolSign true = 1`. -/
@[simp]
theorem boolSign_true : boolSign true = 1 :=
  rfl

/-- `boolSign false = -1`. -/
@[simp]
theorem boolSign_false : boolSign false = -1 :=
  rfl

/-- Alternating block weight `w_{j, s, σ}(x)` relative to uniform. -/
@[expose]
def blockWeight (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool)
    (x : Fin N) : ℝ :=
  let d := cyclicOffset s x
  let B := blockSize T j
  let m := blockCount N T j
  if hd : d < 2 * B * m then
    have hB2 : 0 < 2 * B := by
      by_contra h0
      have hz : 2 * B = 0 := by omega
      rw [hz, zero_mul] at hd
      omega
    have hk : d / (2 * B) < m :=
      (Nat.div_lt_iff_lt_mul hB2).mpr (by linarith [mul_comm (2 * B) m])
    let sgn := boolSign (σ ⟨d / (2 * B), hk⟩)
    if d % (2 * B) < B then 1 + (1 / 2 : ℝ) * sgn else 1 - (1 / 2 : ℝ) * sgn
  else 1

/-- Definitional unfolding of `blockWeight`. -/
theorem blockWeight_def (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool)
    (x : Fin N) :
    blockWeight N T j s σ x =
      let d := cyclicOffset s x
      let B := blockSize T j
      let m := blockCount N T j
      if hd : d < 2 * B * m then
        have hB2 : 0 < 2 * B := by
          by_contra h0
          have hz : 2 * B = 0 := by omega
          rw [hz, zero_mul] at hd
          omega
        have hk : d / (2 * B) < m :=
          (Nat.div_lt_iff_lt_mul hB2).mpr (by linarith [mul_comm (2 * B) m])
        let sgn := boolSign (σ ⟨d / (2 * B), hk⟩)
        if d % (2 * B) < B then 1 + (1 / 2 : ℝ) * sgn else 1 - (1 / 2 : ℝ) * sgn
      else 1 :=
  rfl

/-- Shifted alternating block distribution `μ_{j, s, σ}(x) = w_{j, s, σ}(x) / N`. -/
@[expose]
def blockDist (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool) (x : Fin N) : ℝ :=
  blockWeight N T j s σ x / (N : ℝ)

/-- Definitional unfolding of `blockDist`. -/
theorem blockDist_def (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    blockDist N T j s σ x = blockWeight N T j s σ x / (N : ℝ) :=
  rfl

/-- Average relative weight `w̄_{j, s, σ}(q) = |I(q)|⁻¹ ∑_{x ∈ I(q)} w_{j, s, σ}(x)`. -/
@[expose]
def avgBlockWeight (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool)
    (q : IntervalQuery N) : ℝ :=
  (∑ x ∈ q.interval, blockWeight N T j s σ x) / (q.interval.card : ℝ)

/-- Definitional unfolding of `avgBlockWeight`. -/
theorem avgBlockWeight_def (N T j : ℕ) (s : Fin N) (σ : Fin (blockCount N T j) → Bool)
    (q : IntervalQuery N) :
    avgBlockWeight N T j s σ q =
      (∑ x ∈ q.interval, blockWeight N T j s σ x) / (q.interval.card : ℝ) :=
  rfl

/-- Values of `blockWeight` lie in `{1/2, 1, 3/2}` (`lem:stat-ht-intcond-dist-props`(1)). -/
theorem blockWeight_mem_values (N T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    blockWeight N T j s σ x ∈ ({(1 / 2 : ℝ), 1, (3 / 2 : ℝ)} : Set ℝ) := by
  unfold blockWeight
  dsimp only
  split_ifs with hd hmod
  · cases σ ⟨cyclicOffset s x / (2 * blockSize T j), _⟩ <;> simp [boolSign] <;> norm_num
  · cases σ ⟨cyclicOffset s x / (2 * blockSize T j), _⟩ <;> simp [boolSign] <;> norm_num
  · simp

/-- Lower bound `1 / 2 ≤ blockWeight N T j s σ x`. -/
theorem half_le_blockWeight (N T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    (1 / 2 : ℝ) ≤ blockWeight N T j s σ x := by
  rcases blockWeight_mem_values N T j s σ x with h | h | h <;> rw [h] <;> norm_num

/-- Upper bound `blockWeight N T j s σ x ≤ 3 / 2`. -/
theorem blockWeight_le_three_halves (N T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    blockWeight N T j s σ x ≤ (3 / 2 : ℝ) := by
  rcases blockWeight_mem_values N T j s σ x with h | h | h <;> rw [h] <;> norm_num

/-- Positivity `0 < blockWeight N T j s σ x`. -/
theorem blockWeight_pos (N T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    0 < blockWeight N T j s σ x :=
  lt_of_lt_of_le (by norm_num) (half_le_blockWeight N T j s σ x)

/-- Positivity `0 < blockDist N T j s σ x` when `N ≥ 1`. -/
theorem blockDist_pos {N : ℕ} [NeZero N] (T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (x : Fin N) :
    0 < blockDist N T j s σ x :=
  div_pos (blockWeight_pos N T j s σ x) (Nat.cast_pos.mpr (NeZero.pos N))

/-- Positivity of `avgBlockWeight`. -/
theorem avgBlockWeight_pos (N T j : ℕ) (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (q : IntervalQuery N) :
    0 < avgBlockWeight N T j s σ q := by
  rw [avgBlockWeight_def]
  refine div_pos ?_ (Nat.cast_pos.mpr q.one_le_card_interval)
  exact Finset.sum_pos (fun x _ ↦ blockWeight_pos N T j s σ x) q.interval_nonempty

/-- `blockWeight x = 1` on the remainder `remBlock N T j s`. -/
theorem blockWeight_eq_one_of_mem_remBlock {N T j : ℕ} {s : Fin N}
    {σ : Fin (blockCount N T j) → Bool} {x : Fin N} (hx : x ∈ remBlock N T j s) :
    blockWeight N T j s σ x = 1 := by
  simp only [remBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hnot : ¬ cyclicOffset s x < 2 * blockSize T j * blockCount N T j := by omega
  unfold blockWeight
  dsimp only
  simp only [hnot, ↓reduceDIte]

/-- On block `pairBlock T j s k` with `k < m_j`, the excess weight `w(x) - 1` equals
`± 1/2 * sgn(σ_k)` depending on `d_s(x) < 2 k B_j + B_j`. -/
theorem blockWeight_sub_one_of_mem_pairBlock {N T j : ℕ} (hB : 0 < blockSize T j)
    {s : Fin N} (σ : Fin (blockCount N T j) → Bool) {k : ℕ} (hk : k < blockCount N T j)
    {x : Fin N} (hx : x ∈ pairBlock T j s k) :
    blockWeight N T j s σ x - 1 =
      if cyclicOffset s x < 2 * k * blockSize T j + blockSize T j
      then (1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩)
      else -((1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩)) := by
  simp only [pairBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨hlo, hhi⟩
  have hlt : cyclicOffset s x < 2 * blockSize T j * blockCount N T j := by
    have hk1 : k + 1 ≤ blockCount N T j := hk
    calc
      cyclicOffset s x < 2 * (k + 1) * blockSize T j := hhi
      _ ≤ 2 * blockCount N T j * blockSize T j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk1)
      _ = 2 * blockSize T j * blockCount N T j := by ring
  have hdiv : cyclicOffset s x / (2 * blockSize T j) = k := by
    rw [Nat.div_eq_of_lt_le] <;> nlinarith
  have hmod :
      cyclicOffset s x % (2 * blockSize T j) = cyclicOffset s x - 2 * k * blockSize T j := by
    have hdm := Nat.div_add_mod (cyclicOffset s x) (2 * blockSize T j)
    rw [hdiv] at hdm
    have hmul : 2 * blockSize T j * k = 2 * k * blockSize T j := by ring
    omega
  unfold blockWeight
  dsimp only
  simp only [hlt, ↓reduceDIte]
  have hfin : (⟨cyclicOffset s x / (2 * blockSize T j),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])⟩ :
      Fin (blockCount N T j)) = ⟨k, hk⟩ := by
    ext; exact hdiv
  have hsgn :
      boolSign (σ ⟨cyclicOffset s x / (2 * blockSize T j),
        (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])⟩) =
        boolSign (σ ⟨k, hk⟩) :=
    congrArg (fun z ↦ boolSign (σ z)) hfin
  rw [hsgn, hmod]
  split_ifs with h1 h2 <;> try omega
  · ring
  · ring

/-- Zero excess mass on block `P_{j, s, k}` (`k < m_j`) (`lem:stat-ht-intcond-dist-props`(2)). -/
theorem sum_pairBlock_blockWeight_sub_one {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) {k : ℕ} (hk : k < blockCount N T j) :
    ∑ x ∈ pairBlock T j s k, (blockWeight N T j s σ x - 1) = 0 := by
  rcases scale_bounds hT hN hj with ⟨_, _, _, _, _, h2Bm_le_N, _⟩
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have hhi_le : 2 * (k + 1) * blockSize T j ≤ N := by
    calc
      2 * (k + 1) * blockSize T j ≤ 2 * blockCount N T j * blockSize T j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)
      _ = 2 * blockSize T j * blockCount N T j := by ring
      _ ≤ N := h2Bm_le_N
  have hmul_eq : 2 * (k + 1) * blockSize T j = 2 * k * blockSize T j + 2 * blockSize T j := by
    ring
  let posHalf := Finset.univ.filter fun x : Fin N ↦
    2 * k * blockSize T j ≤ cyclicOffset s x ∧
      cyclicOffset s x < 2 * k * blockSize T j + blockSize T j
  let negHalf := Finset.univ.filter fun x : Fin N ↦
    2 * k * blockSize T j + blockSize T j ≤ cyclicOffset s x ∧
      cyclicOffset s x < 2 * (k + 1) * blockSize T j
  have hpart : pairBlock T j s k = posHalf ∪ negHalf := by
    ext x
    simp only [pairBlock, posHalf, negHalf, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint posHalf negHalf := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [posHalf, negHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  have hpos_card : posHalf.card = blockSize T j := by
    have hcard := card_filter_cyclicOffset_Ico s
      (a := 2 * k * blockSize T j) (b := 2 * k * blockSize T j + blockSize T j) (by omega)
    simpa [posHalf] using hcard.trans (Nat.add_sub_cancel_left (2 * k * blockSize T j) _)
  have hneg_card : negHalf.card = blockSize T j := by
    have hcard := card_filter_cyclicOffset_Ico s
      (a := 2 * k * blockSize T j + blockSize T j) (b := 2 * (k + 1) * blockSize T j) hhi_le
    simpa [negHalf] using hcard.trans (by omega)
  rw [hpart, Finset.sum_union hdisj]
  have hsum_pos : ∑ x ∈ posHalf, (blockWeight N T j s σ x - 1) =
      (blockSize T j : ℝ) * ((1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩)) := by
    have hcongr : ∀ x ∈ posHalf,
        blockWeight N T j s σ x - 1 = (1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩) := by
      intro x hx
      have hxpair : x ∈ pairBlock T j s k := by rw [hpart]; exact Finset.mem_union_left _ hx
      simp only [posHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [blockWeight_sub_one_of_mem_pairBlock hB σ hk hxpair]
      simp [show cyclicOffset s x < 2 * k * blockSize T j + blockSize T j from hx.right]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hpos_card, nsmul_eq_mul]
  have hsum_neg : ∑ x ∈ negHalf, (blockWeight N T j s σ x - 1) =
      (blockSize T j : ℝ) * -((1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩)) := by
    have hcongr : ∀ x ∈ negHalf,
        blockWeight N T j s σ x - 1 = -((1 / 2 : ℝ) * boolSign (σ ⟨k, hk⟩)) := by
      intro x hx
      have hxpair : x ∈ pairBlock T j s k := by rw [hpart]; exact Finset.mem_union_right _ hx
      simp only [negHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [blockWeight_sub_one_of_mem_pairBlock hB σ hk hxpair]
      simp [show ¬ cyclicOffset s x < 2 * k * blockSize T j + blockSize T j by omega]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hneg_card, nsmul_eq_mul]
  rw [hsum_pos, hsum_neg]
  ring

private theorem univ_eq_remBlock_union_biUnion {N T j : ℕ} (s : Fin N) :
    (Finset.univ : Finset (Fin N)) =
      remBlock N T j s ∪ (Finset.univ : Finset (Fin (blockCount N T j))).biUnion
        (fun k ↦ pairBlock T j s k.val) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff, remBlock,
    pairBlock, Finset.mem_filter, true_and]
  by_cases h : 2 * blockSize T j * blockCount N T j ≤ cyclicOffset s x
  · exact Or.inl h
  · right
    have hlt : cyclicOffset s x < 2 * blockSize T j * blockCount N T j := by omega
    have hB2 : 0 < 2 * blockSize T j := by
      by_contra h0
      have hz : 2 * blockSize T j = 0 := by omega
      rw [hz, zero_mul] at hlt
      omega
    have hk : cyclicOffset s x / (2 * blockSize T j) < blockCount N T j :=
      (Nat.div_lt_iff_lt_mul hB2).mpr
        (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])
    refine ⟨⟨cyclicOffset s x / (2 * blockSize T j), hk⟩, ?_, ?_⟩
    · calc 2 * (cyclicOffset s x / (2 * blockSize T j)) * blockSize T j
          = (cyclicOffset s x / (2 * blockSize T j)) * (2 * blockSize T j) := by ring
        _ ≤ cyclicOffset s x := Nat.div_mul_le_self (cyclicOffset s x) (2 * blockSize T j)
    · have hdm := Nat.lt_div_mul_add hB2 (a := cyclicOffset s x)
      nlinarith

private theorem disjoint_remBlock_biUnion {N T j : ℕ} (s : Fin N) :
    Disjoint (remBlock N T j s)
      ((Finset.univ : Finset (Fin (blockCount N T j))).biUnion
        (fun k ↦ pairBlock T j s k.val)) := by
  rw [Finset.disjoint_left]
  intro x hrem hbi
  simp only [remBlock, pairBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion] at hrem hbi
  rcases hbi with ⟨k, _, hhi⟩
  have hk1 : k.val + 1 ≤ blockCount N T j := k.isLt
  have hle : 2 * (k.val + 1) * blockSize T j ≤ 2 * blockSize T j * blockCount N T j := by
    calc
      2 * (k.val + 1) * blockSize T j ≤ 2 * blockCount N T j * blockSize T j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk1)
      _ = 2 * blockSize T j * blockCount N T j := by ring
  linarith

/-- Normalization `∑ x, w_{j, s, σ}(x) = N`. -/
theorem sum_blockWeight_eq {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) :
    ∑ x : Fin N, blockWeight N T j s σ x = (N : ℝ) := by
  have hzero : ∑ x : Fin N, (blockWeight N T j s σ x - 1) = 0 := by
    calc
      ∑ x : Fin N, (blockWeight N T j s σ x - 1)
        = ∑ x ∈ remBlock N T j s ∪
            (Finset.univ : Finset (Fin (blockCount N T j))).biUnion
              (fun k ↦ pairBlock T j s k.val), (blockWeight N T j s σ x - 1) := by
          rw [← univ_eq_remBlock_union_biUnion s]
      _ = ∑ x ∈ remBlock N T j s, (blockWeight N T j s σ x - 1) +
            ∑ k : Fin (blockCount N T j),
              ∑ x ∈ pairBlock T j s k.val, (blockWeight N T j s σ x - 1) := by
          rw [Finset.sum_union (disjoint_remBlock_biUnion s), Finset.sum_biUnion]
          intro k _ k' _ hne
          exact disjoint_pairBlock T j s (Fin.val_ne_of_ne hne)
      _ = 0 := by
          have hrem : ∑ x ∈ remBlock N T j s, (blockWeight N T j s σ x - 1) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rw [blockWeight_eq_one_of_mem_remBlock hx, sub_self]
          have hpair : ∑ k : Fin (blockCount N T j),
              ∑ x ∈ pairBlock T j s k.val, (blockWeight N T j s σ x - 1) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ sum_pairBlock_blockWeight_sub_one hT hN hj s σ k.isLt
          rw [hrem, hpair, add_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hzero
  linarith

/-- `blockDist N T j s σ` is a finite probability distribution on `Fin N`
(`lem:stat-ht-intcond-dist-props`(2)). -/
theorem isFiniteProbDist_blockDist {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) :
    _root_.Statistics.IsFiniteProbDist (blockDist N T j s σ) := by
  refine ⟨fun x ↦ le_of_lt (blockDist_pos T j s σ x), ?_⟩
  simp only [blockDist_def, ← Finset.sum_div, sum_blockWeight_eq hT hN hj s σ]
  exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- TV distance bound `3/16 < d_TV(μ_{j, s, σ}, U_N)` (`lem:stat-ht-intcond-dist-props`(3)). -/
theorem three_sixteenths_lt_finiteTVDist_blockDist {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) :
    (3 / 16 : ℝ) < _root_.Statistics.finiteTVDist (blockDist N T j s σ) (uniformFin N) := by
  rcases scale_bounds hT hN hj with ⟨_, _, _, _, h2Bm_real, h2Bm_le_N, _⟩
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [_root_.Statistics.finiteTVDist_def]
  have hsum_abs :
      ∑ x : Fin N, |blockDist N T j s σ x - uniformFin N x| =
        (1 / (N : ℝ)) * ∑ x : Fin N, |blockWeight N T j s σ x - 1| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [blockDist_def, uniformFin_apply, ← sub_div, abs_div, Nat.abs_cast]
    ring
  rw [hsum_abs]
  have hbi_eq :
      ∑ x : Fin N, |blockWeight N T j s σ x - 1| =
        ∑ k : Fin (blockCount N T j),
          ∑ x ∈ pairBlock T j s k.val, |blockWeight N T j s σ x - 1| := by
    calc
      ∑ x : Fin N, |blockWeight N T j s σ x - 1|
        = ∑ x ∈ remBlock N T j s ∪
            (Finset.univ : Finset (Fin (blockCount N T j))).biUnion
              (fun k ↦ pairBlock T j s k.val), |blockWeight N T j s σ x - 1| := by
          rw [← univ_eq_remBlock_union_biUnion s]
      _ = ∑ x ∈ remBlock N T j s, |blockWeight N T j s σ x - 1| +
            ∑ k : Fin (blockCount N T j),
              ∑ x ∈ pairBlock T j s k.val, |blockWeight N T j s σ x - 1| := by
          rw [Finset.sum_union (disjoint_remBlock_biUnion s), Finset.sum_biUnion]
          intro k _ k' _ hne
          exact disjoint_pairBlock T j s (Fin.val_ne_of_ne hne)
      _ = ∑ k : Fin (blockCount N T j),
            ∑ x ∈ pairBlock T j s k.val, |blockWeight N T j s σ x - 1| := by
          have hrem : ∑ x ∈ remBlock N T j s, |blockWeight N T j s σ x - 1| = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rw [blockWeight_eq_one_of_mem_remBlock hx, sub_self, abs_zero]
          rw [hrem, zero_add]
  have hpair_abs :
      ∀ k : Fin (blockCount N T j),
        ∑ x ∈ pairBlock T j s k.val, |blockWeight N T j s σ x - 1| = (blockSize T j : ℝ) := by
    intro k
    have hhi_le : 2 * (k.val + 1) * blockSize T j ≤ N := by
      calc
        2 * (k.val + 1) * blockSize T j ≤ 2 * blockCount N T j * blockSize T j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 k.isLt)
        _ = 2 * blockSize T j * blockCount N T j := by ring
        _ ≤ N := h2Bm_le_N
    have hmul_eq : 2 * (k.val + 1) * blockSize T j =
        2 * k.val * blockSize T j + 2 * blockSize T j := by ring
    have hcard : (pairBlock T j s k.val).card = 2 * blockSize T j := by
      have hcard0 := card_filter_cyclicOffset_Ico s
        (a := 2 * k.val * blockSize T j) (b := 2 * (k.val + 1) * blockSize T j) hhi_le
      simpa [pairBlock_def] using hcard0.trans (by omega)
    have hcongr : ∀ x ∈ pairBlock T j s k.val, |blockWeight N T j s σ x - 1| = (1 / 2 : ℝ) := by
      intro x hx
      rw [blockWeight_sub_one_of_mem_pairBlock hB σ k.isLt hx]
      split_ifs <;> cases σ k <;> norm_num [boolSign]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [hbi_eq, Finset.sum_congr rfl (fun k _ ↦ hpair_abs k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmul :
      (3 / 16 : ℝ) * (N : ℝ) <
        (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((blockCount N T j : ℝ) * (blockSize T j : ℝ))) *
          (N : ℝ) := by
    calc
      (3 / 16 : ℝ) * (N : ℝ) = (1 / 4 : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) := by ring
      _ < (1 / 4 : ℝ) * (2 * (blockSize T j : ℝ) * (blockCount N T j : ℝ)) := by linarith
      _ = (1 / 2 : ℝ) * ((1 / (N : ℝ)) * ((blockCount N T j : ℝ) * (blockSize T j : ℝ))) *
          (N : ℝ) := by
        field_simp [hNne]
        ring
  exact lt_of_mul_lt_mul_right hmul hNpos.le

/-- Strict lower bound `1 / 8 < d_TV(μ_{j, s, σ}, U_N)` (`lem:stat-ht-intcond-dist-props`(3)). -/
theorem one_eighth_lt_finiteTVDist_blockDist {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) :
    (1 / 8 : ℝ) < _root_.Statistics.finiteTVDist (blockDist N T j s σ) (uniformFin N) :=
  lt_trans (by norm_num) (three_sixteenths_lt_finiteTVDist_blockDist hT hN hj s σ)

/-- Conditional likelihood ratio `μ_{j, s, σ}(x | I(q)) / U_N(x | I(q)) = w(x) / w̄(q)` for
`x ∈ I(q)` (`lem:stat-ht-intcond-dist-props`(4)). -/
theorem intervalCondDist_blockDist_div_uniform {N T j : ℕ} [NeZero N] (s : Fin N)
    (σ : Fin (blockCount N T j) → Bool) (q : IntervalQuery N) {x : Fin N}
    (hx : x ∈ q.interval) :
    intervalCondDist (blockDist N T j s σ) q x / intervalCondDist (uniformFin N) q x =
      blockWeight N T j s σ x / avgBlockWeight N T j s σ q := by
  have hpos : ∀ y : Fin N, 0 < blockDist N T j s σ y := blockDist_pos T j s σ
  have hdiv := (intervalCondDist_eq_div_of_pos hpos q).right x hx
  rw [hdiv, intervalCondDist_uniformFin q x]
  simp only [hx, ↓reduceIte]
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hqpos : (q.interval.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := q.one_le_card_interval; omega)
  have hsum_pos : (∑ y ∈ q.interval, blockWeight N T j s σ y) ≠ 0 :=
    (Finset.sum_pos (fun y _ ↦ blockWeight_pos N T j s σ y) q.interval_nonempty).ne'
  simp only [blockDist_def, avgBlockWeight_def, ← Finset.sum_div]
  field_simp [hNpos, hqpos, hsum_pos]

/-- Boundary-crossing shift set `B_j(q)` for short interval queries `q`. -/
@[expose]
def boundaryShifts (N T j : ℕ) [NeZero N] (q : IntervalQuery N) : Finset (Fin N) :=
  Finset.univ.filter fun s : Fin N ↦
    ∃ x : Fin N, q.left ≤ x ∧ x < q.right ∧
      ∃ l ≤ 2 * blockCount N T j, cyclicOffset s (x + 1) = l * blockSize T j

/-- Definitional unfolding of `boundaryShifts`. -/
theorem boundaryShifts_def (N T j : ℕ) [NeZero N] (q : IntervalQuery N) :
    boundaryShifts N T j q =
      Finset.univ.filter fun s : Fin N ↦
        ∃ x : Fin N, q.left ≤ x ∧ x < q.right ∧
          ∃ l ≤ 2 * blockCount N T j, cyclicOffset s (x + 1) = l * blockSize T j :=
  rfl

/-- Bound `|B_j(q)| < 2 N / K` for short intervals `|I(q)| < B_j / K`
(`lem:stat-ht-intcond-short-long-indep`(1)). -/
theorem card_boundaryShifts_lt {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    {q : IntervalQuery N} (hq : (q.interval.card : ℝ) < (blockSize T j : ℝ) / (scaleK T : ℝ)) :
    ((boundaryShifts N T j q).card : ℝ) < 2 * (N : ℝ) / (scaleK T : ℝ) := by
  rcases scale_bounds hT hN hj with ⟨_, _, _, _, _, _, h2m1_real⟩
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by have := scaleK_ge hT; omega)
  have hBpos : (0 : ℝ) < blockSize T j := Nat.cast_pos.mpr (blockSize_pos hT j)
  let stepSet := Finset.univ.filter fun x : Fin N ↦ q.left ≤ x ∧ x < q.right
  let multSet := Finset.range (2 * blockCount N T j + 1)
  have hsub :
      boundaryShifts N T j q ⊆
        (stepSet ×ˢ multSet).image fun ⟨x, l⟩ ↦
          x + 1 - ⟨(l * blockSize T j) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
    intro s hs
    simp only [boundaryShifts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨x, hx1, hx2, l, hl, hcy⟩
    simp only [Finset.mem_image, Finset.mem_product, stepSet, multSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨⟨x, l⟩, ⟨⟨hx1, hx2⟩, Nat.lt_succ_of_le hl⟩, ?_⟩
    have hval : ((x + 1 - s).val) = l * blockSize T j := by
      rw [← cyclicOffset_eq_sub_val]; exact hcy
    have hlB_lt : l * blockSize T j < N := by rw [← hval]; exact (x + 1 - s).isLt
    have hmod : (⟨(l * blockSize T j) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = x + 1 - s := by
      ext; rw [Fin.val_mk, Nat.mod_eq_of_lt hlB_lt, ← hval]
    rw [hmod]
    abel
  have hstep_card : stepSet.card = q.interval.card - 1 := by
    have hsplit : q.interval = stepSet ∪ {q.right} := by
      ext x
      simp only [IntervalQuery.mem_interval_iff, Finset.mem_union, stepSet, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl ⟨h1, h⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun h ↦ by subst h; exact ⟨q.le, le_rfl⟩)⟩
    have hr_notMem : q.right ∉ stepSet := by simp [stepSet]
    rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hr_notMem),
      Finset.card_singleton]
    omega
  have hcard_le :
      (boundaryShifts N T j q).card ≤ (q.interval.card - 1) * (2 * blockCount N T j + 1) :=
    calc (boundaryShifts N T j q).card
      _ ≤ ((stepSet ×ˢ multSet).image _).card := Finset.card_le_card hsub
      _ ≤ (stepSet ×ˢ multSet).card := Finset.card_image_le
      _ = (q.interval.card - 1) * (2 * blockCount N T j + 1) := by
          rw [Finset.card_product, hstep_card, Finset.card_range]
  have hcard_real :
      ((boundaryShifts N T j q).card : ℝ) ≤
        ((q.interval.card : ℝ) - 1) * (2 * (blockCount N T j : ℝ) + 1) := by
    have hc : ((q.interval.card - 1 : ℕ) : ℝ) = (q.interval.card : ℝ) - 1 := by
      have h := Nat.cast_sub (R := ℝ) q.one_le_card_interval
      simpa only [Nat.cast_one] using h
    have hcr : ((boundaryShifts N T j q).card : ℝ) ≤
        (((q.interval.card - 1) * (2 * blockCount N T j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hc] at hcr
    exact hcr
  have hstep_lt : ((q.interval.card : ℝ) - 1) < (blockSize T j : ℝ) / (scaleK T : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < 2 * (blockCount N T j : ℝ) + 1 := by positivity
  calc
    ((boundaryShifts N T j q).card : ℝ)
      ≤ ((q.interval.card : ℝ) - 1) * (2 * (blockCount N T j : ℝ) + 1) := hcard_real
    _ < ((blockSize T j : ℝ) / (scaleK T : ℝ)) * (2 * (blockCount N T j : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hstep_lt hm_pos
    _ ≤ ((blockSize T j : ℝ) / (scaleK T : ℝ)) * (2 * (N : ℝ) / (blockSize T j : ℝ)) :=
        mul_le_mul_of_nonneg_left h2m1_real (div_nonneg hBpos.le hKpos.le)
    _ = 2 * (N : ℝ) / (scaleK T : ℝ) := by field_simp [hBpos.ne', hKpos.ne']

/-- Alternative form of `blockWeight` for `d < 2 * B * m` in terms of `d / B`. -/
private theorem blockWeight_eq_of_div {N T j : ℕ} {s : Fin N}
    {σ : Fin (blockCount N T j) → Bool} {x : Fin N}
    (hd : cyclicOffset s x < 2 * blockSize T j * blockCount N T j) :
    let qB := cyclicOffset s x / blockSize T j
    ∃ hq2 : qB / 2 < blockCount N T j,
      blockWeight N T j s σ x =
        if qB % 2 = 0
        then 1 + (1 / 2 : ℝ) * boolSign (σ ⟨qB / 2, hq2⟩)
        else 1 - (1 / 2 : ℝ) * boolSign (σ ⟨qB / 2, hq2⟩) := by
  have hB2 : 0 < 2 * blockSize T j := by
    by_contra h0
    have hz : 2 * blockSize T j = 0 := by omega
    rw [hz, zero_mul] at hd
    omega
  have hB : 0 < blockSize T j := by omega
  have hq2_eq : cyclicOffset s x / blockSize T j / 2 = cyclicOffset s x / (2 * blockSize T j) := by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hq2 : (cyclicOffset s x / blockSize T j) / 2 < blockCount N T j := by
    rw [hq2_eq]
    exact (Nat.div_lt_iff_lt_mul hB2).mpr
      (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])
  refine ⟨hq2, ?_⟩
  unfold blockWeight
  dsimp only
  simp only [hd, ↓reduceDIte]
  have hfin : (⟨cyclicOffset s x / (2 * blockSize T j),
      (Nat.div_lt_iff_lt_mul hB2).mpr
        (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])⟩ :
      Fin (blockCount N T j)) = ⟨(cyclicOffset s x / blockSize T j) / 2, hq2⟩ := by
    ext; exact hq2_eq.symm
  rw [hfin]
  have hpar : (cyclicOffset s x % (2 * blockSize T j) < blockSize T j) ↔
      (cyclicOffset s x / blockSize T j) % 2 = 0 := by
    set k := cyclicOffset s x / (2 * blockSize T j)
    set r := cyclicOffset s x % (2 * blockSize T j)
    have hdiv_mod := Nat.div_add_mod (cyclicOffset s x) (2 * blockSize T j)
    have hr : r < 2 * blockSize T j := Nat.mod_lt _ hB2
    have hq_eq : cyclicOffset s x / blockSize T j = 2 * k + r / blockSize T j := by
      have hdecomp : cyclicOffset s x = blockSize T j * (2 * k) + r := by
        calc cyclicOffset s x = 2 * blockSize T j * k + r := hdiv_mod.symm
          _ = blockSize T j * (2 * k) + r := by ring
      rw [hdecomp, Nat.mul_add_div hB]
    rw [hq_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    constructor
    · intro hlt; rw [Nat.div_eq_of_lt hlt]
    · intro hmod
      by_contra hge
      have : r / blockSize T j = 1 := by rw [Nat.div_eq_of_lt_le] <;> omega
      rw [this] at hmod
      omega
  simp only [hpar]

/-- When `s ∉ B_j(q)`, `blockWeight` is constant on `q.interval` and equals `avgBlockWeight`
(`lem:stat-ht-intcond-short-long-indep`(1)). -/
theorem blockWeight_eq_avgBlockWeight_of_notMem {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    {q : IntervalQuery N} {s : Fin N} (hs : s ∉ boundaryShifts N T j q)
    (σ : Fin (blockCount N T j) → Bool) {x : Fin N} (hx : x ∈ q.interval) :
    blockWeight N T j s σ x = avgBlockWeight N T j s σ q ∧
      blockWeight N T j s σ x / avgBlockWeight N T j s σ q = 1 := by
  have hstep : ∀ y : Fin N, q.left ≤ y → y < q.right →
      blockWeight N T j s σ (y + 1) = blockWeight N T j s σ y := by
    intro y hy1 hy2
    have hnot : ∀ l ≤ 2 * blockCount N T j, cyclicOffset s (y + 1) ≠ l * blockSize T j := by
      intro l hl heq
      apply hs
      simp only [boundaryShifts_def, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hy1, hy2, l, hl, heq⟩
    have hN1 : 1 < N := by
      have : y.val < q.right.val := hy2
      have : q.right.val < N := q.right.isLt
      omega
    have h1val : (1 : Fin N).val = 1 := by simp [Nat.mod_eq_of_lt hN1]
    have hy_add_val : (y + 1).val = y.val + 1 := by
      have hlt : y.val + 1 < N := lt_of_le_of_lt hy2 q.right.isLt
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hlt_Nm1 : cyclicOffset s y < N - 1 := by
      have hle : cyclicOffset s y < N := cyclicOffset_lt s y
      by_contra hge
      have heq : cyclicOffset s y = N - 1 := by omega
      have hzero : cyclicOffset s (y + 1) = 0 := by
        rw [cyclicOffset_def, hy_add_val]
        have hsum : y.val + 1 + N - s.val = (y.val + N - s.val) + 1 := by omega
        rw [hsum, Nat.add_mod, ← cyclicOffset_def, heq, Nat.mod_eq_of_lt hN1]
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
      exact hnot 0 (Nat.zero_le _) (by simpa using hzero)
    have hsucc : cyclicOffset s (y + 1) = cyclicOffset s y + 1 := by
      rw [cyclicOffset_def, hy_add_val]
      have hsum : y.val + 1 + N - s.val = (y.val + N - s.val) + 1 := by omega
      rw [hsum, Nat.add_mod, ← cyclicOffset_def, Nat.mod_eq_of_lt hN1]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hdy : cyclicOffset s y < 2 * blockSize T j * blockCount N T j
    · have hB : 0 < blockSize T j := blockSize_pos hT j
      have hdy1 : cyclicOffset s (y + 1) < 2 * blockSize T j * blockCount N T j := by
        rw [hsucc]
        by_contra hge
        have heq : cyclicOffset s y + 1 = 2 * blockCount N T j * blockSize T j := by linarith
        exact hnot (2 * blockCount N T j) le_rfl (by rw [hsucc, heq])
      have hdiv_eq : cyclicOffset s (y + 1) / blockSize T j = cyclicOffset s y / blockSize T j := by
        rw [hsucc]
        by_contra hne
        have hdiv_step : (cyclicOffset s y + 1) / blockSize T j =
            cyclicOffset s y / blockSize T j + 1 := by
          have hle_y : cyclicOffset s y ≤ cyclicOffset s y + 1 := by omega
          have hle_div := Nat.div_le_div_right (c := blockSize T j) hle_y
          have hdm := Nat.div_add_mod (cyclicOffset s y) (blockSize T j)
          have hm := Nat.mod_lt (cyclicOffset s y) hB
          have hle2 :
              (cyclicOffset s y + 1) / blockSize T j < cyclicOffset s y / blockSize T j + 2 :=
            (Nat.div_lt_iff_lt_mul hB).mpr (by nlinarith)
          omega
        have hdm1 := Nat.div_add_mod (cyclicOffset s y) (blockSize T j)
        have hdm2 := Nat.div_add_mod (cyclicOffset s y + 1) (blockSize T j)
        have hm1 := Nat.mod_lt (cyclicOffset s y) hB
        have hm2 := Nat.mod_lt (cyclicOffset s y + 1) hB
        rw [hdiv_step] at hdm2
        have hmul_eq : blockSize T j * (cyclicOffset s y / blockSize T j + 1) =
            blockSize T j * (cyclicOffset s y / blockSize T j) + blockSize T j := by ring
        have hmod0 : (cyclicOffset s y + 1) % blockSize T j = 0 := by omega
        have hdvd : cyclicOffset s y + 1 =
            (cyclicOffset s y / blockSize T j + 1) * blockSize T j := by nlinarith
        have hle2m : cyclicOffset s y / blockSize T j + 1 ≤ 2 * blockCount N T j := by
          have : cyclicOffset s y / blockSize T j < 2 * blockCount N T j :=
            (Nat.div_lt_iff_lt_mul hB).mpr (by linarith)
          omega
        exact hnot _ hle2m (by rw [hsucc]; exact hdvd)
      obtain ⟨_, hw1⟩ := blockWeight_eq_of_div hdy
      obtain ⟨_, hw2⟩ := blockWeight_eq_of_div hdy1
      rw [hw1, hw2]
      simp_rw [hdiv_eq]
    · have hdy1 : ¬ cyclicOffset s (y + 1) < 2 * blockSize T j * blockCount N T j := by
        rw [hsucc]; omega
      unfold blockWeight
      dsimp only
      simp only [hdy1, hdy, ↓reduceDIte]
  have hconst_aux : ∀ k : ℕ, (hk : q.left.val + k ≤ q.right.val) →
      blockWeight N T j s σ ⟨q.left.val + k, lt_of_le_of_lt hk q.right.isLt⟩ =
        blockWeight N T j s σ q.left := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfin : (⟨q.left.val + 0, lt_of_le_of_lt hk q.right.isLt⟩ : Fin N) = q.left := by
        ext; simp
      rw [hfin]
    | succ k ih =>
      intro hk
      have hk0 : q.left.val + k ≤ q.right.val := by omega
      have hlt : q.left.val + k < q.right.val := by omega
      let y : Fin N := ⟨q.left.val + k, lt_of_le_of_lt hk0 q.right.isLt⟩
      have hN1 : 1 < N := by have := q.right.isLt; omega
      have h1val : (1 : Fin N).val = 1 := by simp [Nat.mod_eq_of_lt hN1]
      have heq_y1 : (⟨q.left.val + (k + 1), lt_of_le_of_lt hk q.right.isLt⟩ : Fin N) = y + 1 := by
        ext
        have hltN : y.val + 1 < N := lt_of_le_of_lt hlt q.right.isLt
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hltN]
        dsimp [y]; ring
      rw [heq_y1, hstep y (by change q.left.val ≤ y.val; dsimp [y]; omega) hlt, ih hk0]
  have hconst : ∀ z ∈ q.interval, blockWeight N T j s σ z = blockWeight N T j s σ q.left := by
    intro z hz
    rw [IntervalQuery.mem_interval_iff] at hz
    have hk : q.left.val + (z.val - q.left.val) ≤ q.right.val := by
      have : q.left.val ≤ z.val := hz.left
      have : z.val ≤ q.right.val := hz.right
      omega
    have hfin :
        (⟨q.left.val + (z.val - q.left.val), lt_of_le_of_lt hk q.right.isLt⟩ : Fin N) = z := by
      ext; have : q.left.val ≤ z.val := hz.left; simp; omega
    simpa [hfin] using hconst_aux (z.val - q.left.val) hk
  have havg : avgBlockWeight N T j s σ q = blockWeight N T j s σ q.left := by
    rw [avgBlockWeight_def, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (q.interval.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := q.one_le_card_interval; omega)
    field_simp [hcard_ne]
  have hval : blockWeight N T j s σ x = avgBlockWeight N T j s σ q := by
    rw [hconst x hx, havg]
  refine ⟨hval, ?_⟩
  rw [hval, div_self (avgBlockWeight_pos N T j s σ q).ne']

/-- Helper: if `0 ∉ P_{j, s, k}`, `q.left ∉ P_{j, s, k}`, `q.right ∉ P_{j, s, k}`, and `P_{j, s, k}`
meets `q.interval`, then `P_{j, s, k} ⊆ q.interval`. -/
private theorem pairBlock_subset_of_notMem_endpoints {N T j : ℕ} [NeZero N]
    (hB : 0 < blockSize T j) (h2B : 2 * blockSize T j < N) (s : Fin N) {k : ℕ}
    (hk : k < blockCount N T j) (h2Bm : 2 * blockSize T j * blockCount N T j ≤ N)
    (q : IntervalQuery N) (hne : (q.interval ∩ pairBlock T j s k).Nonempty)
    (h0 : (0 : Fin N) ∉ pairBlock T j s k) (hL : q.left ∉ pairBlock T j s k)
    (hR : q.right ∉ pairBlock T j s k) :
    pairBlock T j s k ⊆ q.interval := by
  have hhi_le : 2 * (k + 1) * blockSize T j ≤ N := by
    calc
      2 * (k + 1) * blockSize T j ≤ 2 * blockCount N T j * blockSize T j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)
      _ = 2 * blockSize T j * blockCount N T j := by ring
      _ ≤ N := h2Bm
  have hmul_eq : 2 * (k + 1) * blockSize T j = 2 * k * blockSize T j + 2 * blockSize T j := by
    ring
  have h2kB_lt : 2 * k * blockSize T j < N := by omega
  let off₀ : Fin N := ⟨2 * k * blockSize T j, h2kB_lt⟩
  let u₀ : Fin N := s + off₀
  have hmem_of_r : ∀ r : ℕ, ∀ hr : r < 2 * blockSize T j,
      u₀ + ⟨r, lt_trans hr h2B⟩ ∈ pairBlock T j s k := by
    intro r hr
    simp only [pairBlock_def, Finset.mem_filter, Finset.mem_univ, true_and, cyclicOffset_eq_sub_val]
    have hsub : u₀ + ⟨r, lt_trans hr h2B⟩ - s = off₀ + ⟨r, lt_trans hr h2B⟩ := by
      dsimp [u₀]; abel
    have hval : (off₀ + ⟨r, lt_trans hr h2B⟩).val = 2 * k * blockSize T j + r := by
      rw [Fin.val_add]
      have hv1 : off₀.val = 2 * k * blockSize T j := rfl
      have hv2 : (⟨r, lt_trans hr h2B⟩ : Fin N).val = r := rfl
      rw [hv1, hv2, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, hval]
    omega
  have ha_le : u₀.val + 2 * blockSize T j ≤ N := by
    by_contra hgt
    have hlt : N - u₀.val < 2 * blockSize T j := by omega
    have hu : u₀.val < N := u₀.isLt
    have hz : u₀ + ⟨N - u₀.val, lt_trans hlt h2B⟩ = (0 : Fin N) := by
      ext
      simp only [Fin.val_add, Fin.val_zero]
      rw [Nat.add_sub_cancel' hu.le, Nat.mod_self]
    exact h0 (hz ▸ hmem_of_r (N - u₀.val) hlt)
  have hmem_iff : ∀ z : Fin N,
      z ∈ pairBlock T j s k ↔ u₀.val ≤ z.val ∧ z.val < u₀.val + 2 * blockSize T j := by
    intro z
    constructor
    · intro hz
      simp only [pairBlock_def, Finset.mem_filter, Finset.mem_univ, true_and,
        cyclicOffset_eq_sub_val] at hz
      let r : ℕ := (z - s).val - 2 * k * blockSize T j
      have hr : r < 2 * blockSize T j := by dsimp [r]; omega
      have hsub : z - s = off₀ + ⟨r, lt_trans hr h2B⟩ := by
        ext
        rw [Fin.val_add]
        have hv1 : off₀.val = 2 * k * blockSize T j := rfl
        have hv2 : (⟨r, lt_trans hr h2B⟩ : Fin N).val = r := rfl
        rw [hv1, hv2, Nat.mod_eq_of_lt (by dsimp [r]; omega)]
        dsimp [r]; omega
      have hz_eq : z = u₀ + ⟨r, lt_trans hr h2B⟩ := by
        calc
          z = s + (z - s) := (add_sub_cancel s z).symm
          _ = s + (off₀ + ⟨r, lt_trans hr h2B⟩) := by rw [hsub]
          _ = u₀ + ⟨r, lt_trans hr h2B⟩ := by dsimp [u₀]; abel
      have hrv : (⟨r, lt_trans hr h2B⟩ : Fin N).val = r := rfl
      have hval : z.val = u₀.val + r := by
        rw [hz_eq, Fin.val_add, hrv]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · rintro ⟨hz1, hz2⟩
      have hr : z.val - u₀.val < 2 * blockSize T j := by omega
      have hz_eq : z = u₀ + ⟨z.val - u₀.val, lt_trans hr h2B⟩ := by
        ext
        rw [Fin.val_add]
        have hv : (⟨z.val - u₀.val, lt_trans hr h2B⟩ : Fin N).val = z.val - u₀.val := rfl
        rw [hv, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hz_eq ▸ hmem_of_r (z.val - u₀.val) hr
  rcases hne with ⟨x, hx⟩
  rw [Finset.mem_inter, IntervalQuery.mem_interval_iff, hmem_iff] at hx
  have hL_lt : q.left.val < u₀.val := by
    by_contra hge
    exact hL ((hmem_iff q.left).mpr ⟨by omega, lt_of_le_of_lt hx.left.left hx.right.right⟩)
  have hR_ge : u₀.val + 2 * blockSize T j ≤ q.right.val := by
    by_contra hlt
    exact hR ((hmem_iff q.right).mpr ⟨le_trans hx.right.left hx.left.right, by omega⟩)
  intro y hy
  rw [hmem_iff] at hy
  rw [IntervalQuery.mem_interval_iff]
  exact ⟨by change q.left.val ≤ y.val; omega, by change y.val ≤ q.right.val; omega⟩

/-- Long-interval average relative density bound `w̄_{j, s, σ}(q) ≤ 1 + 2 / K` for
`|I(q)| > K B_j` (`lem:stat-ht-intcond-short-long-indep`(2)). -/
theorem avgBlockWeight_le_of_long {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T)
    (s : Fin N) (σ : Fin (blockCount N T j) → Bool) {q : IntervalQuery N}
    (hq : (scaleK T : ℝ) * (blockSize T j : ℝ) < (q.interval.card : ℝ)) :
    avgBlockWeight N T j s σ q ≤ 1 + 2 / (scaleK T : ℝ) := by
  rcases scale_bounds hT hN hj with ⟨_, _, h2B_le_N4, _, _, h2Bm_le_N, _⟩
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have h2B_lt_N : 2 * blockSize T j < N := by
    have h8 : 8 * blockSize T j ≤ N := by omega
    omega
  have hKpos : (0 : ℝ) < scaleK T := Nat.cast_pos.mpr (by have := scaleK_ge hT; omega)
  have hqpos : (0 : ℝ) < q.interval.card := Nat.cast_pos.mpr q.one_le_card_interval
  let m := blockCount N T j
  let kPart : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    q.left ∈ pairBlock T j s k.val ∨ q.right ∈ pairBlock T j s k.val ∨
      (0 : Fin N) ∈ pairBlock T j s k.val
  have hkPart_card : kPart.card ≤ 3 := by
    let pts : Finset (Fin N) := {q.left, q.right, (0 : Fin N)}
    have hsub : kPart ⊆ pts.biUnion fun z ↦
        (Finset.univ.filter fun k : Fin m ↦ z ∈ pairBlock T j s k.val) := by
      intro k hk
      simp only [kPart, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, pts,
        Finset.mem_insert, Finset.mem_singleton]
      rcases hk with h | h | h
      · exact ⟨q.left, Or.inl rfl, h⟩
      · exact ⟨q.right, Or.inr (Or.inl rfl), h⟩
      · exact ⟨0, Or.inr (Or.inr rfl), h⟩
    have hfib_le : ∀ z : Fin N,
        (Finset.univ.filter fun k : Fin m ↦ z ∈ pairBlock T j s k.val).card ≤ 1 := by
      intro z
      refine Finset.card_le_one.mpr fun k hk k' hk' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_pairBlock T j s (Fin.val_ne_of_ne hne)) hk hk'
    have hpts : pts.card ≤ 3 := by
      dsimp [pts]
      linarith [Finset.card_insert_le q.left {q.right, (0 : Fin N)},
        Finset.card_insert_le q.right {(0 : Fin N)}, Finset.card_singleton (0 : Fin N)]
    calc
      kPart.card
        ≤ (pts.biUnion fun z ↦
            Finset.univ.filter fun k : Fin m ↦ z ∈ pairBlock T j s k.val).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ pts, (Finset.univ.filter fun k : Fin m ↦ z ∈ pairBlock T j s k.val).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ pts, 1 := Finset.sum_le_sum fun z _ ↦ hfib_le z
      _ = pts.card := by simp
      _ ≤ 3 := hpts
  have hsum_decomp :
      ∑ x ∈ q.interval, (blockWeight N T j s σ x - 1) =
        ∑ k : Fin m, ∑ x ∈ q.interval ∩ pairBlock T j s k.val, (blockWeight N T j s σ x - 1) := by
    have hsplit : q.interval =
        (q.interval ∩ remBlock N T j s) ∪
          (Finset.univ : Finset (Fin m)).biUnion (fun k ↦ q.interval ∩ pairBlock T j s k.val) := by
      ext x
      have hx_univ : x ∈ remBlock N T j s ∪
          (Finset.univ : Finset (Fin m)).biUnion (fun k ↦ pairBlock T j s k.val) := by
        rw [← univ_eq_remBlock_union_biUnion s]; exact Finset.mem_univ x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx_univ ⊢
      exact ⟨fun hxq ↦ hx_univ.elim (fun hr ↦ Or.inl ⟨hxq, hr⟩) (fun ⟨k, hk⟩ ↦ Or.inr ⟨k, hxq, hk⟩),
        fun h ↦ h.elim (fun h1 ↦ h1.left) (fun ⟨_, h1, _⟩ ↦ h1)⟩
    have hdisj1 : Disjoint (q.interval ∩ remBlock N T j s)
        ((Finset.univ : Finset (Fin m)).biUnion (fun k ↦ q.interval ∩ pairBlock T j s k.val)) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx2 with ⟨k, _, hkp⟩
      exact Finset.disjoint_left.mp (disjoint_remBlock_biUnion s) hx1.right
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hkp⟩)
    have hdisj2 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ k' ∈ (Finset.univ : Finset (Fin m)),
        k ≠ k' → Disjoint (q.interval ∩ pairBlock T j s k.val)
          (q.interval ∩ pairBlock T j s k'.val) := fun k _ k' _ hne ↦
      Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right
          (disjoint_pairBlock T j s (Fin.val_ne_of_ne hne)))
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj1, Finset.sum_biUnion hdisj2]
    have hrem : ∑ x ∈ q.interval ∩ remBlock N T j s, (blockWeight N T j s σ x - 1) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [blockWeight_eq_one_of_mem_remBlock (Finset.mem_inter.mp hx).right, sub_self]
    rw [hrem, zero_add]
  have hterm_zero : ∀ k : Fin m, k ∉ kPart →
      ∑ x ∈ q.interval ∩ pairBlock T j s k.val, (blockWeight N T j s σ x - 1) = 0 := by
    intro k hknot
    by_cases hne : (q.interval ∩ pairBlock T j s k.val).Nonempty
    · simp only [kPart, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hknot
      have hsub := pairBlock_subset_of_notMem_endpoints hB h2B_lt_N s k.isLt h2Bm_le_N q hne
        hknot.right.right hknot.left hknot.right.left
      rw [Finset.inter_eq_right.mpr hsub]
      exact sum_pairBlock_blockWeight_sub_one hT hN hj s σ k.isLt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  have hterm_bound : ∀ k : Fin m,
      ∑ x ∈ q.interval ∩ pairBlock T j s k.val, (blockWeight N T j s σ x - 1) ≤
        (blockSize T j : ℝ) / 2 := by
    intro k
    let mid := 2 * k.val * blockSize T j + blockSize T j
    let half := Finset.univ.filter fun x : Fin N ↦
      if σ k then 2 * k.val * blockSize T j ≤ cyclicOffset s x ∧ cyclicOffset s x < mid
      else mid ≤ cyclicOffset s x ∧ cyclicOffset s x < 2 * (k.val + 1) * blockSize T j
    have hhalf_card : half.card = blockSize T j := by
      have hhi_le : 2 * (k.val + 1) * blockSize T j ≤ N := by
        calc
          2 * (k.val + 1) * blockSize T j ≤ 2 * blockCount N T j * blockSize T j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 k.isLt)
          _ = 2 * blockSize T j * blockCount N T j := by ring
          _ ≤ N := h2Bm_le_N
      have hmul_eq : 2 * (k.val + 1) * blockSize T j =
          2 * k.val * blockSize T j + 2 * blockSize T j := by ring
      cases hb : σ k
      · have heq : half = Finset.univ.filter (fun x : Fin N ↦
            mid ≤ cyclicOffset s x ∧ cyclicOffset s x < 2 * (k.val + 1) * blockSize T j) := by
          ext x; simp [half, hb]
        rw [heq]
        have hcard := card_filter_cyclicOffset_Ico s
          (a := mid) (b := 2 * (k.val + 1) * blockSize T j) hhi_le
        simpa [mid] using hcard.trans (by dsimp [mid]; omega)
      · have heq : half = Finset.univ.filter (fun x : Fin N ↦
            2 * k.val * blockSize T j ≤ cyclicOffset s x ∧ cyclicOffset s x < mid) := by
          ext x; simp [half, hb]
        rw [heq]
        have hcard := card_filter_cyclicOffset_Ico s (a := 2 * k.val * blockSize T j) (b := mid)
          (by dsimp [mid]; omega)
        simpa [mid] using hcard.trans (by dsimp [mid]; omega)
    have hle_ind : ∀ x ∈ q.interval ∩ pairBlock T j s k.val,
        blockWeight N T j s σ x - 1 ≤ if x ∈ half then (1 / 2 : ℝ) else 0 := by
      intro x hx
      have hxp : x ∈ pairBlock T j s k.val := (Finset.mem_inter.mp hx).right
      rw [blockWeight_sub_one_of_mem_pairBlock hB σ k.isLt hxp]
      simp only [pairBlock_def, Finset.mem_filter, Finset.mem_univ, true_and] at hxp
      cases hb : σ k <;> simp only [half, Finset.mem_filter, Finset.mem_univ, true_and, hb,
        Bool.false_eq_true, ↓reduceIte, boolSign_false, boolSign_true]
      · split_ifs with hlt hge
        · exfalso; omega
        · norm_num
        · norm_num
        · exfalso; omega
      · split_ifs with hlt hlt2
        · norm_num
        · exfalso; omega
        · exfalso; omega
        · norm_num
    calc
      ∑ x ∈ q.interval ∩ pairBlock T j s k.val, (blockWeight N T j s σ x - 1)
        ≤ ∑ x ∈ q.interval ∩ pairBlock T j s k.val, if x ∈ half then (1 / 2 : ℝ) else 0 :=
          Finset.sum_le_sum hle_ind
      _ = ∑ x ∈ (q.interval ∩ pairBlock T j s k.val).filter (· ∈ half), (1 / 2 : ℝ) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ x ∈ half, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ (Finset.mem_filter.mp hx).right) (fun _ _ _ ↦ by norm_num)
      _ = (blockSize T j : ℝ) / 2 := by
          rw [Finset.sum_const, hhalf_card, nsmul_eq_mul]; ring
  have hsum_le :
      ∑ x ∈ q.interval, (blockWeight N T j s σ x - 1) ≤ 3 * ((blockSize T j : ℝ) / 2) := by
    rw [hsum_decomp, ← Finset.sum_subset (Finset.subset_univ kPart) (fun k _ hk ↦ hterm_zero k hk)]
    calc
      ∑ k ∈ kPart, ∑ x ∈ q.interval ∩ pairBlock T j s k.val, (blockWeight N T j s σ x - 1)
        ≤ ∑ _k ∈ kPart, ((blockSize T j : ℝ) / 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm_bound k
      _ = (kPart.card : ℝ) * ((blockSize T j : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * ((blockSize T j : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkPart_card) (by positivity)
  have havg_eq :
      avgBlockWeight N T j s σ q =
        1 + (∑ x ∈ q.interval, (blockWeight N T j s σ x - 1)) / (q.interval.card : ℝ) := by
    rw [avgBlockWeight_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      sub_div, div_self hqpos.ne']
    ring
  rw [havg_eq]
  have hdiv :
      (∑ x ∈ q.interval, (blockWeight N T j s σ x - 1)) / (q.interval.card : ℝ) ≤
        (3 * ((blockSize T j : ℝ) / 2)) / (q.interval.card : ℝ) :=
    div_le_div_of_nonneg_right hsum_le hqpos.le
  have hfrac : (3 * ((blockSize T j : ℝ) / 2)) / (q.interval.card : ℝ) < 2 / (scaleK T : ℝ) := by
    rw [div_lt_div_iff₀ hqpos hKpos]
    have hBposR : (0 : ℝ) < blockSize T j := Nat.cast_pos.mpr hB
    nlinarith
  linarith

/-- Cyclic distance `d_cyc(x, y) = min(d_y(x), d_x(y))` on `Fin N`. -/
@[expose]
def cyclicDist {N : ℕ} (x y : Fin N) : ℕ :=
  min (cyclicOffset y x) (cyclicOffset x y)

/-- Definitional unfolding of `cyclicDist`. -/
theorem cyclicDist_def {N : ℕ} (x y : Fin N) :
    cyclicDist x y = min (cyclicOffset y x) (cyclicOffset x y) :=
  rfl

/-- Symmetry of `cyclicDist`. -/
theorem cyclicDist_comm {N : ℕ} (x y : Fin N) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist_def, min_comm]

/-- Neighborhood cardinality bound `|{y ∈ Fin N | d_cyc(x, y) < 2 B_j}| < 4 B_j`
(`lem:stat-ht-intcond-short-long-indep`(3)). -/
theorem card_cyclicDist_lt {N T j : ℕ} [NeZero N] (hT : 1 ≤ T)
    (hN : 8 * (scaleM T) ^ (scaleR T) ≤ N) (hj : j < scaleR T) (x : Fin N) :
    (Finset.univ.filter fun y : Fin N ↦ cyclicDist x y < 2 * blockSize T j).card <
      4 * blockSize T j := by
  rcases scale_bounds hT hN hj with ⟨_, _, h2B_le_N4, _, _, _, _⟩
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have h2B_le_N : 2 * blockSize T j ≤ N := by omega
  let A := Finset.univ.filter fun y : Fin N ↦ cyclicOffset y x < 2 * blockSize T j
  let C := Finset.univ.filter fun y : Fin N ↦ cyclicOffset x y < 2 * blockSize T j
  have hsub : (Finset.univ.filter fun y : Fin N ↦ cyclicDist x y < 2 * blockSize T j) ⊆ A ∪ C := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, C,
      cyclicDist_def, min_lt_iff] at hy ⊢
    exact hy
  have hxA : x ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, cyclicOffset_eq_sub_val, sub_self,
      Fin.val_zero]
    omega
  have hxC : x ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicOffset_eq_sub_val, sub_self,
      Fin.val_zero]
    omega
  have hinter : 1 ≤ (A ∩ C).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxC⟩⟩
  have hA_card : A.card ≤ 2 * blockSize T j := by
    have hmap : A ⊆ (Finset.univ.filter fun u : Fin N ↦ u.val < 2 * blockSize T j).map
        ⟨fun u ↦ x - u, fun _ _ h ↦ by simpa using congrArg (fun z ↦ x - z) h⟩ := by
      intro y hy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, cyclicOffset_eq_sub_val] at hy
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x - y, hy, sub_sub_cancel x y⟩
    have hU : (Finset.univ.filter fun u : Fin N ↦ u.val < 2 * blockSize T j).card =
        2 * blockSize T j := by
      have heq := card_filter_cyclicOffset_Ico (0 : Fin N) (a := 0) (b := 2 * blockSize T j)
        h2B_le_N
      simpa [cyclicOffset_eq_sub_val, sub_zero] using heq
    calc
      A.card ≤ _ := Finset.card_le_card hmap
      _ = 2 * blockSize T j := by rw [Finset.card_map, hU]
  have hC_card : C.card ≤ 2 * blockSize T j := by
    simpa [C] using (card_filter_cyclicOffset_Ico x (a := 0) (b := 2 * blockSize T j)
      h2B_le_N).le
  have hUC := Finset.card_union_add_card_inter A C
  have hle_all := Finset.card_le_card hsub
  omega

/-- Offset subtraction lemma: if `d_s(y) ≤ d_s(x)`, then `d_y(x) = d_s(x) - d_s(y)`. -/
private theorem cyclicOffset_sub_of_le {N : ℕ} [NeZero N] (s x y : Fin N)
    (hyx : cyclicOffset s y ≤ cyclicOffset s x) :
    cyclicOffset y x = cyclicOffset s x - cyclicOffset s y := by
  simp only [cyclicOffset_eq_sub_val] at hyx ⊢
  have hsub : x - y = (x - s) - (y - s) := by abel
  rw [hsub, Fin.sub_def]
  have hlt1 : (x - s).val < N := (x - s).isLt
  have hlt2 : (y - s).val < N := (y - s).isLt
  have heq : (N - (y - s).val + (x - s).val) % N = (x - s).val - (y - s).val := by
    rw [show N - (y - s).val + (x - s).val = N + ((x - s).val - (y - s).val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  exact heq

/-- Two elements falling in the same active block `P_{j, s, k}` have `d_cyc(x, y) < 2 B_j`. -/
private theorem cyclicDist_lt_of_same_block {N T j : ℕ} [NeZero N] (hT : 1 ≤ T) (s : Fin N)
    {x y : Fin N}
    (hsame : cyclicOffset s x / (2 * blockSize T j) = cyclicOffset s y / (2 * blockSize T j)) :
    cyclicDist x y < 2 * blockSize T j := by
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have h2B_pos : 0 < 2 * blockSize T j := by omega
  have hdx := Nat.div_add_mod (cyclicOffset s x) (2 * blockSize T j)
  have hdy := Nat.div_add_mod (cyclicOffset s y) (2 * blockSize T j)
  have hmx := Nat.mod_lt (cyclicOffset s x) h2B_pos
  have hmy := Nat.mod_lt (cyclicOffset s y) h2B_pos
  rw [← hsame] at hdy
  rcases le_total (cyclicOffset s y) (cyclicOffset s x) with hyx | hxy
  · have hsum_eq : cyclicOffset s x + cyclicOffset s y % (2 * blockSize T j) =
        cyclicOffset s y + cyclicOffset s x % (2 * blockSize T j) := by linarith
    have hdiff_lt : cyclicOffset s x - cyclicOffset s y < 2 * blockSize T j := by omega
    rw [cyclicDist_def, cyclicOffset_sub_of_le s x y hyx]
    exact lt_of_le_of_lt (min_le_left _ _) hdiff_lt
  · have hsum_eq : cyclicOffset s y + cyclicOffset s x % (2 * blockSize T j) =
        cyclicOffset s x + cyclicOffset s y % (2 * blockSize T j) := by linarith
    have hdiff_lt : cyclicOffset s y - cyclicOffset s x < 2 * blockSize T j := by omega
    rw [cyclicDist_def, cyclicOffset_sub_of_le s y x hxy]
    exact lt_of_le_of_lt (min_le_right _ _) hdiff_lt

/-- Sign-expectation factorization for pairwise `2 B_j`-separated points
(`lem:stat-ht-intcond-short-long-indep`(3)). -/
theorem avg_prod_blockWeight_eq_one {N T j u : ℕ} [NeZero N] (hT : 1 ≤ T)
    (s : Fin N) (pts : Fin u → Fin N)
    (hsep : ∀ a b : Fin u, a ≠ b → 2 * blockSize T j ≤ cyclicDist (pts a) (pts b)) :
    ((1 : ℝ) / (2 : ℝ) ^ (blockCount N T j)) *
        ∑ σ : Fin (blockCount N T j) → Bool, ∏ a : Fin u, blockWeight N T j s σ (pts a) = 1 := by
  have hB : 0 < blockSize T j := blockSize_pos hT j
  have h2B_pos : 0 < 2 * blockSize T j := by omega
  let m := blockCount N T j
  let blk : Fin u → Option (Fin m) := fun a ↦
    if hd : cyclicOffset s (pts a) < 2 * blockSize T j * m then
      some ⟨cyclicOffset s (pts a) / (2 * blockSize T j),
        (Nat.div_lt_iff_lt_mul h2B_pos).mpr (by linarith [mul_comm (2 * blockSize T j) m])⟩
    else none
  let halfInd : Fin u → Bool :=
    fun a ↦ decide (cyclicOffset s (pts a) % (2 * blockSize T j) < blockSize T j)
  let atom : Fin u → Bool → ℝ := fun a b ↦
    if halfInd a then 1 + (1 / 2 : ℝ) * boolSign b else 1 - (1 / 2 : ℝ) * boolSign b
  let factor : Fin m → Bool → ℝ := fun k b ↦
    ∏ a : Fin u, if blk a = some k then atom a b else 1
  have hprod_factor : ∀ σ : Fin m → Bool,
      ∏ a : Fin u, blockWeight N T j s σ (pts a) = ∏ k : Fin m, factor k (σ k) := by
    intro σ
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases hd : cyclicOffset s (pts a) < 2 * blockSize T j * m
    · have hk_lt : cyclicOffset s (pts a) / (2 * blockSize T j) < m :=
        (Nat.div_lt_iff_lt_mul h2B_pos).mpr (by linarith [mul_comm (2 * blockSize T j) m])
      let k₀ : Fin m := ⟨cyclicOffset s (pts a) / (2 * blockSize T j), hk_lt⟩
      have hblk : blk a = some k₀ := by simp [blk, hd, k₀]
      have hprod_k : (∏ k : Fin m, if blk a = some k then atom a (σ k) else 1) = atom a (σ k₀) := by
        rw [Finset.prod_eq_single k₀]
        · simp [hblk]
        · intro k _ hne
          simp [hblk, hne.symm]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hprod_k]
      unfold blockWeight
      dsimp only [m] at hd ⊢
      simp only [hd, ↓reduceDIte]
      have hfin : (⟨cyclicOffset s (pts a) / (2 * blockSize T j),
          (Nat.div_lt_iff_lt_mul h2B_pos).mpr
            (by linarith [mul_comm (2 * blockSize T j) (blockCount N T j)])⟩ :
          Fin (blockCount N T j)) = k₀ := rfl
      rw [hfin]
      dsimp [atom, halfInd]
      simp only [decide_eq_true_eq]
    · have hblk : blk a = none := by simp [blk, hd]
      have hw : blockWeight N T j s σ (pts a) = 1 := by
        unfold blockWeight; dsimp only [m] at hd ⊢; simp only [hd, ↓reduceDIte]
      rw [hw, Finset.prod_eq_one fun k _ ↦ by simp [hblk]]
  have hsum_factor : ∀ k : Fin m, ∑ b : Bool, factor k b = 2 := by
    intro k
    by_cases hex : ∃ a : Fin u, blk a = some k
    · rcases hex with ⟨a₀, ha₀⟩
      have huniq : ∀ a : Fin u, blk a = some k → a = a₀ := by
        intro a ha
        by_contra hne
        have ha_hd : cyclicOffset s (pts a) < 2 * blockSize T j * m := by
          by_contra hc; simp only [blk, hc, ↓reduceDIte] at ha; cases ha
        have ha₀_hd : cyclicOffset s (pts a₀) < 2 * blockSize T j * m := by
          by_contra hc; simp only [blk, hc, ↓reduceDIte] at ha₀; cases ha₀
        have hsame : cyclicOffset s (pts a) / (2 * blockSize T j) =
            cyclicOffset s (pts a₀) / (2 * blockSize T j) := by
          simp only [blk, ha_hd, ha₀_hd, ↓reduceDIte, Option.some.injEq] at ha ha₀
          exact (congrArg Fin.val ha).trans (congrArg Fin.val ha₀).symm
        have hlt := cyclicDist_lt_of_same_block hT s hsame
        have hge := hsep a a₀ hne
        omega
      have hfac : ∀ b : Bool, factor k b = atom a₀ b := fun b ↦ by
        dsimp [factor]
        rw [Finset.prod_eq_single a₀]
        · simp [ha₀]
        · intro a _ hne
          split_ifs with h
          · exact absurd (huniq a h) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [Fintype.sum_bool, hfac true, hfac false]
      dsimp [atom]
      split_ifs <;> norm_num [boolSign]
    · push Not at hex
      have hfac : ∀ b : Bool, factor k b = 1 := fun b ↦
        Finset.prod_eq_one fun a _ ↦ by simp [hex a]
      rw [Fintype.sum_bool, hfac true, hfac false]
      norm_num
  have hsum_eq :
      ∑ σ : Fin m → Bool, ∏ a : Fin u, blockWeight N T j s σ (pts a) = (2 : ℝ) ^ m := by
    calc
      ∑ σ : Fin m → Bool, ∏ a : Fin u, blockWeight N T j s σ (pts a)
        = ∑ σ : Fin m → Bool, ∏ k : Fin m, factor k (σ k) :=
          Finset.sum_congr rfl fun σ _ ↦ hprod_factor σ
      _ = ∏ k : Fin m, ∑ b : Bool, factor k b := (Fintype.prod_sum factor).symm
      _ = ∏ _k : Fin m, (2 : ℝ) := Finset.prod_congr rfl fun k _ ↦ hsum_factor k
      _ = (2 : ℝ) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum_eq, one_div_mul_cancel (by positivity)]

end PaperLib.Statistics.HypothesisTesting

end
