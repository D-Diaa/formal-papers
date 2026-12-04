module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import PaperLib.Analysis.OperatorIdeal.OperatorPowers
public import PaperLib.Analysis.PositiveDefinite.ConditionalMeanEmbedding
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.PositiveDefinite.MercerInterpolation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Polynomial Mercer Eigenvalue Decay, Effective Dimension, and Rank-One Non-Convexity

Spectral series bounds for polynomially decaying Mercer eigenvalues, effective dimension upper and
lower bounds (with sharpness on `(0, ∞)`), power-kernel embedding norm bounds, and Loewner /
Hilbert-Schmidt convexity and non-convexity theorems for rank-one operators, proved under standard
Lean axioms.

## Main declarations

* `RKHS.IsPolyEigenDecay`, `RKHS.tsum_rpow_div_add_sq_le_of_polyEigenDecay`,
  `RKHS.tsum_div_add_le_of_polyEigenDecay`, `RKHS.le_tsum_div_add_of_polyEigenDecay`,
  `RKHS.not_exists_tsum_div_add_lower_bound_all_pos`,
  `RKHS.MercerExpansion.norm_sqrt_posAddSmulInv_featureMap_le`,
  `RKHS.MercerExpansion.effectiveDimension_le_of_polyEigenDecay`,
  `RKHS.MercerExpansion.le_effectiveDimension_of_polyEigenDecay`,
  `RKHS.MercerExpansion.not_exists_effectiveDimension_lower_bound_all_pos`,
  `ContinuousLinearMap.loewner_convex_rankOne_self`, `ContinuousLinearMap.loewner_rankOne_self_le`,
  `RKHS.convexOn_norm_rpow_mul_inner_sq_real`, `RKHS.not_convexOn_norm_sq_mul_inner_sq_witness`,
  `RKHS.not_convexOn_norm_rpow_mul_inner_sq`,
  `ContinuousLinearMap.not_convexOn_hsNorm_rpow_mul_apply_norm_sq`,
  `ContinuousLinearMap.not_loewnerConvex_rankOne_pow`, `RKHS.exists_polyEigenDecay_witness`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace lp

namespace RKHS

/-! ### Section 1: Polynomial eigenvalue decay predicate -/

/-- Two-sided polynomial eigenvalue decay predicate for a sequence `μ : ℕ → ℝ` with decay
parameter `p ∈ (0, 1)` and constants `0 < c, C`, requiring
`c * (i + 1) ^ (-p⁻¹) ≤ μ i ≤ C * (i + 1) ^ (-p⁻¹)` for all `i : ℕ`. -/
structure IsPolyEigenDecay (μ : ℕ → ℝ) (p c C : ℝ) : Prop where
  /-- Positivity of the decay exponent `p`. -/
  hp0 : 0 < p
  /-- Trace-class condition `p < 1`. -/
  hp1 : p < 1
  /-- Positivity of the lower constant `c`. -/
  hc : 0 < c
  /-- Positivity of the upper constant `C`. -/
  hC : 0 < C
  /-- Lower polynomial bound `c * (i + 1) ^ (-p⁻¹) ≤ μ i`. -/
  lower : ∀ i : ℕ, c * ((i : ℝ) + 1) ^ (-p⁻¹) ≤ μ i
  /-- Upper polynomial bound `μ i ≤ C * (i + 1) ^ (-p⁻¹)`. -/
  upper : ∀ i : ℕ, μ i ≤ C * ((i : ℝ) + 1) ^ (-p⁻¹)

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-s)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))

namespace IsPolyEigenDecay

variable {μ : ℕ → ℝ} {p c C : ℝ}

/-- Every eigenvalue satisfying `IsPolyEigenDecay` is strictly positive. -/
theorem eigval_pos (hμ : IsPolyEigenDecay μ p c C) (i : ℕ) : 0 < μ i :=
  lt_of_lt_of_le (mul_pos hμ.hc (Real.rpow_pos_of_pos (by positivity) _)) (hμ.lower i)

/-- Every eigenvalue satisfying `IsPolyEigenDecay` is nonnegative. -/
theorem eigval_nonneg (hμ : IsPolyEigenDecay μ p c C) (i : ℕ) : 0 ≤ μ i :=
  (hμ.eigval_pos i).le

/-- Every eigenvalue sequence satisfying `IsPolyEigenDecay` is summable. -/
theorem summable (hμ : IsPolyEigenDecay μ p c C) : Summable μ :=
  Summable.of_nonneg_of_le hμ.eigval_nonneg hμ.upper
    ((summable_nat_add_one_rpow_neg ((one_lt_inv₀ hμ.hp0).mpr hμ.hp1)).mul_left C)

/-- For any `lam > 0`, the effective-dimension summand `μ i / (μ i + lam)` is summable. -/
theorem summable_div_add (hμ : IsPolyEigenDecay μ p c C) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ μ i / (μ i + lam)) :=
  Summable.of_nonneg_of_le (fun i ↦ div_nonneg (hμ.eigval_nonneg i)
    (add_pos (hμ.eigval_pos i) hlam).le) (fun i ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlam (le_add_of_nonneg_left (hμ.eigval_nonneg i)))
        (hμ.eigval_nonneg i)) (hμ.summable.mul_right lam⁻¹)

end IsPolyEigenDecay

/-! ### Section 2: Weighted spectral series and effective dimension bounds -/

private lemma tsum_nat_add_rpow_neg_le {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, ((N : ℝ) + (k : ℝ) + 1) ^ (-s) ≤ (s - 1)⁻¹ * (N : ℝ) ^ (1 - s) := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hstep (k : ℕ) : ((N : ℝ) + (k : ℝ) + 1) ^ (-s) ≤ (s - 1)⁻¹ *
      (((N : ℝ) + (k : ℝ)) ^ (1 - s) - ((N : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (1 - s)) := by
    set a : ℝ := (N : ℝ) + (k : ℝ); set b : ℝ := a + 1
    have ha0 : 0 < a := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hN, Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - s))
      (fun t : ℝ ↦ (1 - s) * t ^ (-s)) (lt_add_one a)
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le ha0 ht.1).ne')
      (fun t ht ↦ by simpa only [show (1 - s) - 1 = -s by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl (lt_of_lt_of_le ha0 ht.1.le).ne'))
    rw [show b - a = 1 by simp [b], div_one] at hslope
    have hpow : b ^ (-s) ≤ ξ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha0 hξ.1) hξ.2.le (by linarith)
    have hle := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hpow hs1.le).trans_eq
      (by linarith [hslope] : (s - 1) * ξ ^ (-s) = a ^ (1 - s) - b ^ (1 - s)))
      (inv_nonneg.mpr hs1.le)
    rw [← mul_assoc, inv_mul_cancel₀ hs1.ne', one_mul] at hle
    simpa [a, b, Nat.cast_add, Nat.cast_one, add_assoc] using hle
  refine Real.tsum_le_of_sum_range_le (fun k ↦ Real.rpow_nonneg (by positivity) _) fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, ((N : ℝ) + (k : ℝ) + 1) ^ (-s)
      ≤ (s - 1)⁻¹ * ∑ k ∈ Finset.range n,
          (((N : ℝ) + (k : ℝ)) ^ (1 - s) - ((N : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (1 - s)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (s - 1)⁻¹ * ((N : ℝ) ^ (1 - s) - ((N : ℝ) + (n : ℝ)) ^ (1 - s)) := by
        congr 1; simpa using Finset.sum_range_sub' (fun k : ℕ ↦ ((N : ℝ) + (k : ℝ)) ^ (1 - s)) n
    _ ≤ (s - 1)⁻¹ * (N : ℝ) ^ (1 - s) := by
        gcongr; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + (n : ℝ)) (1 - s)]

private lemma tsum_nat_add_one_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) ≤ 1 + (s - 1)⁻¹ := by
  rw [(summable_nat_add_one_rpow_neg hs).tsum_eq_zero_add]
  have h1 := tsum_nat_add_rpow_neg_le hs (N := 1) le_rfl
  rw [show (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1) ^ (-s)) =
      fun k : ℕ ↦ ((1 : ℝ) + (k : ℝ) + 1) ^ (-s) by ext k; push_cast; ring_nf,
    show (((0 : ℕ) : ℝ) + 1) ^ (-s) = 1 by simp]
  simp at h1; linarith

private lemma tsum_split_bound_of_rpow {f : ℕ → ℝ} (p s r a q A B lam : ℝ)
    (hp0 : 0 < p) (hs : 1 < s) (ha0 : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hq1 : -p * (1 + a) = q) (hq2 : -r + p * (s - 1) = q) (hf0 : ∀ i : ℕ, 0 ≤ f i)
    (hhead_pt : ∀ i : ℕ, i < ⌊lam ^ (-p)⌋₊ → f i ≤ A * (⌊lam ^ (-p)⌋₊ : ℝ) ^ a)
    (htail_pt : ∀ i : ℕ, f i ≤ B * lam ^ (-r) * ((i : ℝ) + 1) ^ (-s)) :
    Summable f ∧ ∑' i : ℕ, f i ≤ (A + B * (1 + (s - 1)⁻¹) * (2 : ℝ) ^ (s - 1)) * lam ^ q := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hinv1 : 0 < 1 + (s - 1)⁻¹ := add_pos zero_lt_one (inv_pos.mpr hs1)
  have hdom : Summable (fun i : ℕ ↦ B * lam ^ (-r) * ((i : ℝ) + 1) ^ (-s)) :=
    (summable_nat_add_one_rpow_neg hs).mul_left (B * lam ^ (-r))
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 htail_pt hdom
  refine ⟨hf_sum, ?_⟩
  let N : ℕ := ⌊lam ^ (-p)⌋₊
  by_cases hN0 : N = 0
  · have hlam1 : 1 ≤ lam := by
      by_contra hlt; exact absurd (Nat.floor_eq_zero.mp hN0) (not_lt.mpr
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam (lt_of_not_ge hlt).le (by linarith)))
    have hlam_pow := Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith [mul_pos hp0 hs1] : -r ≤ q)
    have htsum_le : ∑' i : ℕ, f i ≤ B * (1 + (s - 1)⁻¹) * lam ^ (-r) := by
      have h1 : ∑' i : ℕ, f i ≤ B * lam ^ (-r) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) :=
        tsum_mul_left (α := ℝ) ▸ hf_sum.tsum_le_tsum htail_pt hdom
      linarith [h1.trans (mul_le_mul_of_nonneg_left (tsum_nat_add_one_rpow_neg_le hs)
        (mul_nonneg hB (Real.rpow_nonneg hlam.le (-r))))]
    have hD_ge : B * (1 + (s - 1)⁻¹) ≤ A + B * (1 + (s - 1)⁻¹) * (2 : ℝ) ^ (s - 1) := by
      linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hs1.le)
        (mul_nonneg hB hinv1.le), mul_one (B * (1 + (s - 1)⁻¹))]
    exact htsum_le.trans ((mul_le_mul_of_nonneg_left hlam_pow (mul_nonneg hB hinv1.le)).trans
      (mul_le_mul_of_nonneg_right hD_ge (Real.rpow_nonneg hlam.le _)))
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hhead : ∑ i ∈ Finset.range N, f i ≤ A * lam ^ q := by
      have hsum_le : ∑ i ∈ Finset.range N, f i ≤ A * (N : ℝ) ^ (1 + a) :=
        (Finset.sum_le_sum fun i hi ↦ hhead_pt i (Finset.mem_range.mp hi)).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_add hN_pos,
            Real.rpow_one]; ring)
      have hN_pow : (N : ℝ) ^ (1 + a) ≤ lam ^ q := by
        rw [← hq1, Real.rpow_mul hlam.le]
        exact Real.rpow_le_rpow hN_pos.le (Nat.floor_le (Real.rpow_nonneg hlam.le _)) (by linarith)
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hN_pow hA)
    have htail_shift :
        ∑' k : ℕ, f (k + N) ≤ B * lam ^ (-r) * ∑' k : ℕ, ((N : ℝ) + (k : ℝ) + 1) ^ (-s) := by
      have hdom_shift : Summable (fun k : ℕ ↦ B * lam ^ (-r) * ((N : ℝ) + (k : ℝ) + 1) ^ (-s)) := by
        rw [show (fun k : ℕ ↦ B * lam ^ (-r) * ((N : ℝ) + (k : ℝ) + 1) ^ (-s)) =
            fun k : ℕ ↦ B * lam ^ (-r) * (((k + N : ℕ) : ℝ) + 1) ^ (-s)
          by ext k; push_cast; ring_nf]
        exact (summable_nat_add_iff N).mpr hdom
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff N).mpr hf_sum).tsum_le_tsum (fun k ↦ ?_) hdom_shift
      simpa only [show ((k + N : ℕ) : ℝ) + 1 = (N : ℝ) + (k : ℝ) + 1 by push_cast; ring]
        using htail_pt (k + N)
    have hN_ge : lam ^ (-p) / 2 < (N : ℝ) := by
      linarith [Nat.lt_floor_add_one (lam ^ (-p)), (Nat.one_le_cast (α := ℝ)).mpr hN1]
    have hN_rpow : (N : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * lam ^ (p * (s - 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos
        (div_pos (Real.rpow_pos_of_pos hlam _) (by norm_num)) hN_ge.le (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hlam.le _) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hlam.le,
        show -(1 - s) = s - 1 by ring, show -p * (1 - s) = p * (s - 1) by ring, mul_comm]
    have htail : ∑' k : ℕ, f (k + N) ≤ B * (s - 1)⁻¹ * (2 : ℝ) ^ (s - 1) * lam ^ q := by
      have hBlam : 0 ≤ B * lam ^ (-r) := mul_nonneg hB (Real.rpow_nonneg hlam.le _)
      calc ∑' k : ℕ, f (k + N) ≤ B * lam ^ (-r) * ((s - 1)⁻¹ * (N : ℝ) ^ (1 - s)) :=
            htail_shift.trans (mul_le_mul_of_nonneg_left (tsum_nat_add_rpow_neg_le hs hN1) hBlam)
        _ ≤ B * lam ^ (-r) * ((s - 1)⁻¹ * ((2 : ℝ) ^ (s - 1) * lam ^ (p * (s - 1)))) := by gcongr
        _ = B * (s - 1)⁻¹ * (2 : ℝ) ^ (s - 1) * lam ^ q := by
            rw [← show lam ^ (-r) * lam ^ (p * (s - 1)) = lam ^ q by rw [← Real.rpow_add hlam, hq2]]
            ring
    have hD_ge : A + B * (s - 1)⁻¹ * (2 : ℝ) ^ (s - 1) ≤
        A + B * (1 + (s - 1)⁻¹) * (2 : ℝ) ^ (s - 1) := by
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := Real.rpow_nonneg (by norm_num) _
      gcongr; linarith
    calc ∑' i : ℕ, f i = (∑ i ∈ Finset.range N, f i) + ∑' k : ℕ, f (k + N) :=
          (hf_sum.sum_add_tsum_nat_add N).symm
      _ ≤ (A + B * (s - 1)⁻¹ * (2 : ℝ) ^ (s - 1)) * lam ^ q := by linarith [add_le_add hhead htail]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD_ge (Real.rpow_nonneg hlam.le _)

/-- Weighted spectral series upper bound for a sequence with polynomial eigenvalue decay:
if `p < β ≤ 2`, then there exists `D > 0` such that for all `lam > 0`,
`∑' i, (μ i ^ (β / 2) / (μ i + lam)) ^ 2 ≤ D * lam ^ (β - p - 2)`. -/
theorem tsum_rpow_div_add_sq_le_of_polyEigenDecay {μ : ℕ → ℝ} {p c C β : ℝ}
    (hμ : IsPolyEigenDecay μ p c C) (hpβ : p < β) (hβ2 : β ≤ 2) :
    ∃ D > 0, ∀ lam > 0, Summable (fun i : ℕ ↦ (μ i ^ (β / 2) / (μ i + lam)) ^ 2) ∧
      (∑' i : ℕ, (μ i ^ (β / 2) / (μ i + lam)) ^ 2) ≤ D * lam ^ (β - p - 2) := by
  have hs : 1 < β / p := (one_lt_div hμ.hp0).mpr hpβ
  have hA : 0 < c ^ (β - 2) := Real.rpow_pos_of_pos hμ.hc _
  have hB : 0 < C ^ β := Real.rpow_pos_of_pos hμ.hC _
  refine ⟨c ^ (β - 2) + C ^ β * (1 + (β / p - 1)⁻¹) * (2 : ℝ) ^ (β / p - 1),
    add_pos hA (mul_pos (mul_pos hB (add_pos zero_lt_one (inv_pos.mpr (sub_pos.mpr hs))))
      (Real.rpow_pos_of_pos (by norm_num) _)), fun lam hlam ↦ ?_⟩
  have hnum (i : ℕ) : (μ i ^ (β / 2)) ^ 2 = μ i ^ β := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hμ.eigval_nonneg i), show β / 2 * 2 = β by ring]
  refine tsum_split_bound_of_rpow p (β / p) 2 ((2 - β) / p) (β - p - 2) (c ^ (β - 2)) (C ^ β)
    lam hμ.hp0 hs (div_nonneg (by linarith) hμ.hp0.le) hA.le hB.le hlam
    (by field_simp [hμ.hp0.ne']; ring) (by field_simp [hμ.hp0.ne']; ring)
    (fun i ↦ sq_nonneg _) (fun i hi ↦ ?_) (fun i ↦ ?_)
  · have hdiv : (μ i ^ (β / 2) / (μ i + lam)) ^ 2 ≤ μ i ^ (β - 2) := by
      rw [div_pow, hnum]
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (hμ.eigval_nonneg i) _)
        (sq_pos_of_pos (hμ.eigval_pos i)) (pow_le_pow_left₀ (hμ.eigval_nonneg i)
          (le_add_of_nonneg_right hlam.le) 2)).trans_eq
        (by rw [← Real.rpow_two (μ i), ← Real.rpow_sub (hμ.eigval_pos i)])
    have hlow : μ i ^ (β - 2) ≤ c ^ (β - 2) * ((i : ℝ) + 1) ^ ((2 - β) / p) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos hμ.hc (Real.rpow_pos_of_pos (by positivity) _)) (hμ.lower i) (sub_nonpos.mpr hβ2)
      rw [Real.mul_rpow hμ.hc.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity)] at h1
      simpa only [show -p⁻¹ * (β - 2) = (2 - β) / p by field_simp [hμ.hp0.ne']; ring] using h1
    exact hdiv.trans (hlow.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hi) (div_nonneg (by linarith) hμ.hp0.le)) hA.le))
  · have hdiv : (μ i ^ (β / 2) / (μ i + lam)) ^ 2 ≤ μ i ^ β * lam ^ (-2 : ℝ) := by
      rw [div_pow, hnum, div_eq_mul_inv, ← show (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) by
        rw [← Real.rpow_two lam, ← Real.rpow_neg hlam.le]]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hlam)
        (pow_le_pow_left₀ hlam.le (le_add_of_nonneg_left (hμ.eigval_nonneg i)) 2))
        (Real.rpow_nonneg (hμ.eigval_nonneg i) _)
    have hup : μ i ^ β ≤ C ^ β * ((i : ℝ) + 1) ^ (-(β / p)) := by
      have h1 := Real.rpow_le_rpow (hμ.eigval_nonneg i) (hμ.upper i) (lt_trans hμ.hp0 hpβ).le
      rw [Real.mul_rpow hμ.hC.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity)] at h1
      simpa only [show -p⁻¹ * β = -(β / p) by ring] using h1
    exact hdiv.trans ((mul_le_mul_of_nonneg_right hup
      (Real.rpow_nonneg hlam.le _)).trans_eq (by ring))

/-- Effective dimension upper bound for a sequence with polynomial eigenvalue decay:
there exists `M₁ > 0` such that `∑' i, μ i / (μ i + lam) ≤ M₁ * lam ^ (-p)` for all `lam > 0`. -/
theorem tsum_div_add_le_of_polyEigenDecay {μ : ℕ → ℝ} {p c C : ℝ}
    (hμ : IsPolyEigenDecay μ p c C) :
    ∃ M₁ > 0, ∀ lam > 0, Summable (fun i : ℕ ↦ μ i / (μ i + lam)) ∧
      (∑' i : ℕ, μ i / (μ i + lam)) ≤ M₁ * lam ^ (-p) := by
  have hs : 1 < p⁻¹ := (one_lt_inv₀ hμ.hp0).mpr hμ.hp1
  refine ⟨1 + C * (1 + (p⁻¹ - 1)⁻¹) * (2 : ℝ) ^ (p⁻¹ - 1),
    add_pos zero_lt_one (mul_pos (mul_pos hμ.hC (add_pos zero_lt_one
      (inv_pos.mpr (sub_pos.mpr hs)))) (Real.rpow_pos_of_pos (by norm_num) _)), fun lam hlam ↦ ?_⟩
  refine tsum_split_bound_of_rpow p p⁻¹ 1 0 (-p) 1 C lam hμ.hp0 hs le_rfl zero_le_one hμ.hC.le
    hlam (by ring) (by field_simp [hμ.hp0.ne']; ring)
    (fun i ↦ div_nonneg (hμ.eigval_nonneg i) (add_pos (hμ.eigval_pos i) hlam).le)
    (fun i _ ↦ by rw [Real.rpow_zero, mul_one,
      div_le_one (add_pos (hμ.eigval_pos i) hlam)]; linarith)
    (fun i ↦ ?_)
  rw [show (-1 : ℝ) = -1 from rfl, Real.rpow_neg_one]
  exact ((div_le_div_of_nonneg_left (hμ.eigval_nonneg i) hlam
    (le_add_of_nonneg_left (hμ.eigval_nonneg i))).trans
    (div_le_div_of_nonneg_right (hμ.upper i) hlam.le)).trans_eq (by ring)

/-- Effective dimension lower bound on `(0, lam₀]` for a sequence with polynomial eigenvalue decay:
for any `lam₀ > 0`, there exists `M₂ > 0` such that `M₂ * lam ^ (-p) ≤ ∑' i, μ i / (μ i + lam)`
for all `0 < lam ≤ lam₀`. -/
theorem le_tsum_div_add_of_polyEigenDecay {μ : ℕ → ℝ} {p c C lam₀ : ℝ}
    (hμ : IsPolyEigenDecay μ p c C) (hlam₀ : 0 < lam₀) :
    ∃ M₂ > 0, ∀ lam, 0 < lam → lam ≤ lam₀ → M₂ * lam ^ (-p) ≤ ∑' i : ℕ, μ i / (μ i + lam) := by
  let M₂ : ℝ := c * lam₀ ^ p / (2 * (c + lam₀))
  refine ⟨M₂, div_pos (mul_pos hμ.hc (Real.rpow_pos_of_pos hlam₀ _)) (by linarith [hμ.hc, hlam₀]),
    fun lam hlam hlam_le ↦ ?_⟩
  let K : ℕ := ⌊(lam₀ / lam) ^ p⌋₊
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt
    (Nat.floor_pos.mpr (Real.one_le_rpow ((one_le_div hlam).mpr hlam_le) hμ.hp0.le))
  have hK_ge : (lam₀ / lam) ^ p / 2 ≤ (K : ℝ) := by
    linarith [Nat.lt_floor_add_one ((lam₀ / lam) ^ p), (Nat.one_le_cast (α := ℝ)).mpr hK1]
  have hterm_ge (i : ℕ) (hi : i ∈ Finset.range K) : c / (c + lam₀) ≤ μ i / (μ i + lam) := by
    have hi_le : (i : ℝ) + 1 ≤ (lam₀ / lam) ^ p :=
      (by exact_mod_cast (Finset.mem_range.mp hi) : (i : ℝ) + 1 ≤ (K : ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg (div_nonneg hlam₀.le hlam.le) _))
    have hμ_ge : c * lam / lam₀ ≤ μ i := by
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hi_le
        (by linarith [inv_pos.mpr hμ.hp0]) : ((lam₀ / lam) ^ p) ^ (-p⁻¹) ≤ _) hμ.hc.le
      rw [← Real.rpow_mul (div_nonneg hlam₀.le hlam.le), mul_neg, mul_inv_cancel₀ hμ.hp0.ne',
        Real.rpow_neg_one, inv_div, ← mul_div_assoc] at h1
      exact h1.trans (hμ.lower i)
    rw [div_le_div_iff₀ (add_pos hμ.hc hlam₀) (add_pos (hμ.eigval_pos i) hlam)]
    linarith [(div_le_iff₀ hlam₀).mp hμ_ge]
  have hsum_range : (K : ℝ) * (c / (c + lam₀)) ≤ ∑ i ∈ Finset.range K, μ i / (μ i + lam) :=
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] : (K : ℝ) * (c / (c + lam₀)) =
      ∑ _i ∈ Finset.range K, (c / (c + lam₀))).le.trans (Finset.sum_le_sum hterm_ge)
  have hcomb : M₂ * lam ^ (-p) ≤ (K : ℝ) * (c / (c + lam₀)) := by
    have h2 : M₂ * lam ^ (-p) = (lam₀ / lam) ^ p / 2 * (c / (c + lam₀)) := by
      rw [Real.div_rpow hlam₀.le hlam.le, div_eq_mul_inv (lam₀ ^ p) (lam ^ p),
        ← Real.rpow_neg hlam.le]; dsimp only [M₂]; field_simp
    exact h2.le.trans (mul_le_mul_of_nonneg_right hK_ge
      (div_nonneg hμ.hc.le (add_pos hμ.hc hlam₀).le))
  exact hcomb.trans (hsum_range.trans ((hμ.summable_div_add hlam).sum_le_tsum (Finset.range K)
    fun i _ ↦ div_nonneg (hμ.eigval_nonneg i) (add_pos (hμ.eigval_pos i) hlam).le))

/-- Sharpness counterexample: the effective dimension lower bound `M₂ * lam ^ (-p)` fails on
`(0, ∞)` for every sequence satisfying `IsPolyEigenDecay`. -/
theorem not_exists_tsum_div_add_lower_bound_all_pos {μ : ℕ → ℝ} {p c C : ℝ}
    (hμ : IsPolyEigenDecay μ p c C) :
    ¬ ∃ M₂ > 0, ∀ lam > 0, M₂ * lam ^ (-p) ≤ ∑' i : ℕ, μ i / (μ i + lam) := by
  rintro ⟨M₂, hM₂, hbound⟩
  let S : ℝ := ∑' i : ℕ, μ i
  have hS_nonneg : 0 ≤ S := tsum_nonneg hμ.eigval_nonneg
  let lam : ℝ := ((S + 1) / M₂) ^ (1 - p)⁻¹
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos (by linarith) hM₂) _
  have hupper : ∑' i : ℕ, μ i / (μ i + lam) ≤ lam⁻¹ * S := by
    rw [← tsum_mul_left]
    refine (hμ.summable_div_add hlam).tsum_le_tsum (fun i ↦ ?_) (hμ.summable.mul_left lam⁻¹)
    rw [div_eq_mul_inv, mul_comm (μ i)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hlam (le_add_of_nonneg_left (hμ.eigval_nonneg i))) (hμ.eigval_nonneg i)
  have hmul := mul_le_mul_of_nonneg_left ((hbound lam hlam).trans hupper) hlam.le
  have hlhs : lam * (M₂ * lam ^ (-p)) = M₂ * lam ^ (1 - p) := by
    rw [← mul_assoc, mul_comm lam M₂, mul_assoc,
      ← Real.rpow_one_add' hlam.le (by linarith [hμ.hp1] : (1 : ℝ) + -p ≠ 0),
      show (1 : ℝ) + -p = 1 - p by ring]
  have hpow : lam ^ (1 - p) = (S + 1) / M₂ := by
    dsimp only [lam]; rw [← Real.rpow_mul (div_pos (by linarith) hM₂).le,
      inv_mul_cancel₀ (sub_pos.mpr hμ.hp1).ne', Real.rpow_one]
  rw [hlhs, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, hpow,
    mul_div_cancel₀ _ hM₂.ne'] at hmul; linarith

/-! ### Section 3: Mercer expansion embedding norm and effective dimension bounds -/

namespace MercerExpansion

variable {X ι : Type*} [MeasurableSpace X]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ] {ν : Measure X}

private lemma memℓp_inv_add (M : MercerExpansion H_K ν ι) {lam : ℝ} (hlam : 0 < lam) :
    Memℓp (fun i : ι ↦ (M.eigval i + lam)⁻¹) ⊤ := by
  rw [memℓp_infty_iff]; refine ⟨lam⁻¹, ?_⟩; rintro _ ⟨i, rfl⟩
  change ‖(M.eigval i + lam)⁻¹‖ ≤ lam⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_pos (M.eigval_pos i) hlam).le)]
  exact inv_anti₀ hlam (le_add_of_nonneg_left (M.eigval_nonneg i))

private lemma posAddSmulInv_diagCLM_eigvalLp_eq (M : MercerExpansion H_K ν ι)
    {lam : ℝ} (hlam : 0 < lam) :
    ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam =
      M.basis.diagCLM ⟨fun i ↦ (M.eigval i + lam)⁻¹, memℓp_inv_add M hlam⟩ := by
  let dInv : lp (fun _ : ι ↦ ℝ) ⊤ := ⟨fun i ↦ (M.eigval i + lam)⁻¹, memℓp_inv_add M hlam⟩
  have hpos : (M.basis.diagCLM M.eigvalLp).IsPositive :=
    M.basis.isPositive_diagCLM fun i ↦ by rw [M.eigvalLp_apply]; exact M.eigval_nonneg i
  have hright : (M.basis.diagCLM M.eigvalLp + lam • ContinuousLinearMap.id ℝ H_K) ∘L
      M.basis.diagCLM dInv = ContinuousLinearMap.id ℝ H_K := by
    refine ContinuousLinearMap.ext fun f ↦ ?_; apply M.basis.repr.injective; ext i
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      HilbertBasis.diagCLM_repr_apply, M.eigvalLp_apply]
    change M.eigval i * (dInv i * M.basis.repr f i) + lam * (dInv i * M.basis.repr f i) =
      M.basis.repr f i
    have hdi : dInv i = (M.eigval i + lam)⁻¹ := rfl
    rw [hdi]; field_simp [(add_pos (M.eigval_pos i) hlam).ne']
  have hcancel := congr_arg
    (fun T ↦ ContinuousLinearMap.posAddSmulInv (M.basis.diagCLM M.eigvalLp) lam ∘L T) hright
  simpa only [← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.posAddSmulInv_comp_self hpos hlam,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hcancel.symm

/-- Regularized feature map norm bound (`EMB`): for `0 ≤ α ≤ 1` and `lam > 0`,
`‖CFC.sqrt ((C_X + lam I)⁻¹) (featureMap H_K x)‖ ≤
  lam ^ (-α / 2) * sup_y (∑' i, μ_i^α ψ_i(y)^2)^{1/2}`. -/
theorem norm_sqrt_posAddSmulInv_featureMap_le (M : MercerExpansion H_K ν ι)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    (hser : ∀ x : X, Summable fun i : ι ↦ M.eigval i ^ α * M.eigfun i x ^ 2)
    (hbdd : BddAbove (Set.range fun x : X ↦
      Real.sqrt (∑' i : ι, M.eigval i ^ α * M.eigfun i x ^ 2))) (x : X) :
    ‖CFC.sqrt (ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam) (featureMap H_K x)‖ ≤
      lam ^ (-α / 2) * (⨆ y : X, Real.sqrt (∑' i : ι, M.eigval i ^ α * M.eigfun i y ^ 2)) := by
  let dInv : lp (fun _ : ι ↦ ℝ) ⊤ := ⟨fun i ↦ (M.eigval i + lam)⁻¹, memℓp_inv_add M hlam⟩
  let T : H_K →L[ℝ] H_K := CFC.sqrt (M.basis.diagCLM dInv)
  rw [show CFC.sqrt (ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam) = T by
    rw [M.kernelCovOp_eq_diagCLM hInt, posAddSmulInv_diagCLM_eigvalLp_eq M hlam]]
  have hT_symm : T.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (M.basis.diagCLM dInv))).isSymmetric
  have hdInv_nonneg : ∀ i : ι, 0 ≤ dInv i := fun i ↦
    inv_nonneg.mpr (add_pos (M.eigval_pos i) hlam).le
  have hcoord (i : ι) : ⟪T (featureMap H_K x), M.basis i⟫_ℝ * ⟪M.basis i, T (featureMap H_K x)⟫_ℝ =
      (M.eigval i / (M.eigval i + lam)) * M.eigfun i x ^ 2 := by
    have hinner : ⟪M.basis i, T (featureMap H_K x)⟫_ℝ =
        Real.sqrt ((M.eigval i + lam)⁻¹) * (Real.sqrt (M.eigval i) * M.eigfun i x) := by
      have hsym : ⟪M.basis i, T (featureMap H_K x)⟫_ℝ = ⟪T (M.basis i), featureMap H_K x⟫_ℝ :=
        (hT_symm (M.basis i) (featureMap H_K x)).symm
      rw [hsym, M.basis.cfc_sqrt_diagCLM_apply_basis hdInv_nonneg i, inner_smul_left,
        starRingEnd_apply, star_trivial, ← M.basis.repr_apply_apply, M.featureMap_repr]
    rw [show ⟪T (featureMap H_K x), M.basis i⟫_ℝ = ⟪M.basis i, T (featureMap H_K x)⟫_ℝ from
      real_inner_comm _ _, hinner,
      show Real.sqrt ((M.eigval i + lam)⁻¹) * (Real.sqrt (M.eigval i) * M.eigfun i x) *
          (Real.sqrt ((M.eigval i + lam)⁻¹) * (Real.sqrt (M.eigval i) * M.eigfun i x)) =
        (Real.sqrt ((M.eigval i + lam)⁻¹) * Real.sqrt ((M.eigval i + lam)⁻¹)) *
          (Real.sqrt (M.eigval i) * Real.sqrt (M.eigval i)) * M.eigfun i x ^ 2 by ring,
      Real.mul_self_sqrt (hdInv_nonneg i), Real.mul_self_sqrt (M.eigval_nonneg i),
      div_eq_mul_inv, mul_comm (M.eigval i)]
  have hparseval : HasSum (fun i : ι ↦ (M.eigval i / (M.eigval i + lam)) * M.eigfun i x ^ 2)
      (‖T (featureMap H_K x)‖ ^ 2) := by
    have hsum := M.basis.hasSum_inner_mul_inner (T (featureMap H_K x)) (T (featureMap H_K x))
    rw [real_inner_self_eq_norm_sq] at hsum; exact hsum.congr_fun fun i ↦ (hcoord i).symm
  have hpt (i : ι) : (M.eigval i / (M.eigval i + lam)) * M.eigfun i x ^ 2 ≤
      lam ^ (-α) * (M.eigval i ^ α * M.eigfun i x ^ 2) := by
    have hsplit : M.eigval i = M.eigval i ^ (1 - α) * M.eigval i ^ α := by
      rw [← Real.rpow_add (M.eigval_pos i), show (1 - α) + α = 1 by ring, Real.rpow_one]
    have hfilt : M.eigval i ^ (1 - α) / (M.eigval i + lam) ≤ lam ^ (-α) := by
      simpa only [show (1 - α) - 1 = -α by ring] using
        Real.rpow_div_add_le (M.eigval_nonneg i) hlam (sub_nonneg.mpr hα1) (sub_le_self 1 hα0)
    rw [show (M.eigval i / (M.eigval i + lam)) * M.eigfun i x ^ 2 =
      (M.eigval i ^ (1 - α) / (M.eigval i + lam)) * (M.eigval i ^ α * M.eigfun i x ^ 2) by
      conv_lhs => lhs; lhs; rw [hsplit]
      ring]
    exact mul_le_mul_of_nonneg_right hfilt
      (mul_nonneg (Real.rpow_nonneg (M.eigval_nonneg i) _) (sq_nonneg _))
  have hnorm_sq_le :
      ‖T (featureMap H_K x)‖ ^ 2 ≤ lam ^ (-α) * ∑' i : ι, M.eigval i ^ α * M.eigfun i x ^ 2 := by
    rw [hparseval.tsum_eq.symm, ← tsum_mul_left]
    exact hparseval.summable.tsum_le_tsum hpt ((hser x).mul_left _)
  have hsqrt_le : ‖T (featureMap H_K x)‖ ≤
      lam ^ (-α / 2) * Real.sqrt (∑' i : ι, M.eigval i ^ α * M.eigfun i x ^ 2) := by
    rw [← show Real.sqrt (lam ^ (-α)) = lam ^ (-α / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le, show -α * (1 / 2) = -α / 2 by ring],
      ← Real.sqrt_mul (Real.rpow_nonneg hlam.le _)]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hnorm_sq_le)
  exact hsqrt_le.trans (mul_le_mul_of_nonneg_left (le_ciSup hbdd x) (Real.rpow_nonneg hlam.le _))

/-- Effective dimension upper bound `M.effectiveDimension lam ≤ M₁ * lam ^ (-p)` for all `lam > 0`
when `M.eigval` satisfies `IsPolyEigenDecay`. -/
theorem effectiveDimension_le_of_polyEigenDecay (M : MercerExpansion H_K ν ℕ)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {p c C : ℝ} (hμ : IsPolyEigenDecay M.eigval p c C) :
    ∃ M₁ > 0, ∀ lam > 0, M.effectiveDimension lam ≤ M₁ * lam ^ (-p) :=
  let ⟨M₁, hM₁, hb⟩ := tsum_div_add_le_of_polyEigenDecay hμ
  ⟨M₁, hM₁, fun lam hlam ↦ (M.effectiveDimension_eq_tsum hInt hlam).symm ▸ (hb lam hlam).2⟩

/-- Effective dimension lower bound `M₂ * lam ^ (-p) ≤ M.effectiveDimension lam` on `(0, lam₀]`
when `M.eigval` satisfies `IsPolyEigenDecay`. -/
theorem le_effectiveDimension_of_polyEigenDecay (M : MercerExpansion H_K ν ℕ)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {p c C lam₀ : ℝ} (hμ : IsPolyEigenDecay M.eigval p c C) (hlam₀ : 0 < lam₀) :
    ∃ M₂ > 0, ∀ lam, 0 < lam → lam ≤ lam₀ → M₂ * lam ^ (-p) ≤ M.effectiveDimension lam :=
  let ⟨M₂, hM₂, hb⟩ := le_tsum_div_add_of_polyEigenDecay hμ hlam₀
  ⟨M₂, hM₂, fun lam hl hle ↦ (M.effectiveDimension_eq_tsum hInt hl).symm ▸ hb lam hl hle⟩

/-- Sharpness counterexample for `MercerExpansion.effectiveDimension`: no global lower bound
`M₂ * lam ^ (-p) ≤ M.effectiveDimension lam` can hold for all `lam > 0`. -/
theorem not_exists_effectiveDimension_lower_bound_all_pos (M : MercerExpansion H_K ν ℕ)
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {p c C : ℝ} (hμ : IsPolyEigenDecay M.eigval p c C) :
    ¬ ∃ M₂ > 0, ∀ lam > 0, M₂ * lam ^ (-p) ≤ M.effectiveDimension lam := by
  rintro ⟨M₂, hM₂, hb⟩
  exact not_exists_tsum_div_add_lower_bound_all_pos hμ
    ⟨M₂, hM₂, fun lam hlam ↦ (M.effectiveDimension_eq_tsum hInt hlam) ▸ hb lam hlam⟩

end MercerExpansion

end RKHS

/-! ### Section 4: Rank-one operator convexity and non-convexity -/

namespace ContinuousLinearMap

section RankOneConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise quadratic-form convexity of the rank-one map `u ↦ rankOne ℝ u u` on any real
inner product space. -/
theorem loewner_convex_rankOne_self (u v y : H) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ⟪y, InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v) y⟫_ℝ ≤
      a * ⟪y, InnerProductSpace.rankOne ℝ u u y⟫_ℝ +
        b * ⟪y, InnerProductSpace.rankOne ℝ v v y⟫_ℝ := by
  have hform (w : H) : ⟪y, InnerProductSpace.rankOne ℝ w w y⟫_ℝ = ⟪w, y⟫_ℝ ^ 2 := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, real_inner_comm y w, sq]
  rw [hform, hform, hform, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  nlinarith [mul_nonneg ha hb, sq_nonneg (⟪u, y⟫_ℝ - ⟪v, y⟫_ℝ), show
    a * ⟪u, y⟫_ℝ ^ 2 + b * ⟪v, y⟫_ℝ ^ 2 - (a * ⟪u, y⟫_ℝ + b * ⟪v, y⟫_ℝ) ^ 2 =
      a * b * (⟪u, y⟫_ℝ - ⟪v, y⟫_ℝ) ^ 2 by
    calc _ = (a + b) * (a * ⟪u, y⟫_ℝ ^ 2 + b * ⟪v, y⟫_ℝ ^ 2) -
            (a * ⟪u, y⟫_ℝ + b * ⟪v, y⟫_ℝ) ^ 2 := by rw [hab, one_mul]
      _ = _ := by ring]

/-- Loewner-order convexity of `u ↦ rankOne ℝ u u` on any real inner product space. -/
theorem loewner_rankOne_self_le (u v : H) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v) ≤
      a • InnerProductSpace.rankOne ℝ u u + b • InnerProductSpace.rankOne ℝ v v := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · change ⟪(a • InnerProductSpace.rankOne ℝ u u + b • InnerProductSpace.rankOne ℝ v v -
        InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v)) x, y⟫_ℝ =
      ⟪x, (a • InnerProductSpace.rankOne ℝ u u + b • InnerProductSpace.rankOne ℝ v v -
        InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v)) y⟫_ℝ
    simp only [sub_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, real_inner_comm x]; ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    simp only [sub_apply, add_apply, smul_apply, inner_sub_left, inner_add_left,
      inner_smul_left, starRingEnd_apply, star_trivial]
    have hconv := loewner_convex_rankOne_self u v y ha hb hab
    rw [real_inner_comm y (InnerProductSpace.rankOne ℝ u u y),
      real_inner_comm y (InnerProductSpace.rankOne ℝ v v y),
      real_inner_comm y (InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v) y)]
    linarith

end RankOneConvexity

end ContinuousLinearMap

namespace RKHS

private lemma euclideanFinTwo_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma euclideanFinTwo_inner (y z : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, z⟫_ℝ = y 0 * z 0 + y 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- On `ℝ`, the map `x ↦ ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2` is convex for all `p ≥ 0`. -/
theorem convexOn_norm_rpow_mul_inner_sq_real {p : ℝ} (hp : 0 ≤ p) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2) := by
  have hfun : (fun x : ℝ ↦ ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2) =
      fun x : ℝ ↦ (y ^ 2) • (‖x‖ ^ (2 * p + 2)) := by
    ext x; rw [smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, mul_pow]
    by_cases hx : x = 0
    · subst hx; simp [show (2 * p + 2 : ℝ) ≠ 0 by linarith]
    · rw [← sq_abs x, show |x| ^ (2 * p) * (|x| ^ 2 * y ^ 2) =
        y ^ 2 * (|x| ^ (2 * p) * |x| ^ (2 : ℝ)) by rw [Real.rpow_two]; ring,
        ← Real.rpow_add (abs_pos.mpr hx)]
  rw [hfun]; exact (TauCeti.convexOn_norm_rpow (E := ℝ) (by linarith)).smul (sq_nonneg y)

/-- Explicit rational refutation for `p = 1`: on `EuclideanSpace ℝ (Fin 2)` with `y = ![1, 10]`,
`x₁ = ![-6, 1]`, `x₂ = ![-4, 1]`, and midpoint `![-5, 1]`, we have `650 > 602`. -/
theorem not_convexOn_norm_sq_mul_inner_sq_witness :
    let y : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 10]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ (2 : ℝ) * ⟪y, x⟫_ℝ ^ 2
    ¬ ConvexOn ℝ Set.univ f := by
  intro y f hconv
  let x₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-6, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-4, 1]
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heval (z : EuclideanSpace ℝ (Fin 2)) :
      f z = ((z 0) ^ 2 + (z 1) ^ 2) * (y 0 * z 0 + y 1 * z 1) ^ 2 := by
    dsimp only [f]; rw [Real.rpow_two, euclideanFinTwo_norm_sq, euclideanFinTwo_inner]
  rw [heval, heval, heval] at hineq; norm_num [y, x₁, x₂] at hineq

/-- Universal non-convexity on `EuclideanSpace ℝ (Fin 2)`: for every `p > 0`, there exists `y`
such that `x ↦ ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2` is not convex on `Set.univ`. -/
theorem not_convexOn_norm_rpow_mul_inner_sq {p : ℝ} (hp : 0 < p) :
    ∃ y : EuclideanSpace ℝ (Fin 2),
      ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2) := by
  let y : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  refine ⟨y, fun hconv ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * (2 : ℝ) ^ p⁻¹, 0]
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm0 : m 0 = (2 : ℝ) ^ p⁻¹ := by
    change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ p⁻¹) = _; ring
  have hm1 : m 1 = 1 / 2 := by change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 0 = _; ring
  have hm_norm_sq : ((2 : ℝ) ^ p⁻¹) ^ 2 < ‖m‖ ^ 2 := by
    rw [euclideanFinTwo_norm_sq, hm0, hm1]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 2 by norm_num]
  have hm_rpow : 4 < ‖m‖ ^ (2 * p) := by
    have h1 := Real.rpow_lt_rpow (sq_nonneg _) hm_norm_sq hp
    have h2 : (((2 : ℝ) ^ p⁻¹) ^ 2) ^ p = 4 := by
      rw [← Real.rpow_two ((2 : ℝ) ^ p⁻¹), ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num), show p⁻¹ * (2 * p) = 2 by field_simp [hp.ne']]; norm_num
    rw [← Real.rpow_two ‖m‖, ← Real.rpow_mul (norm_nonneg m)] at h1; linarith
  have hx₁_norm : ‖x₁‖ = 1 := by
    nlinarith [norm_nonneg x₁, show ‖x₁‖ ^ 2 = 1 by rw [euclideanFinTwo_norm_sq]; norm_num [x₁]]
  have hf1 : ‖x₁‖ ^ (2 * p) * ⟪y, x₁⟫_ℝ ^ 2 = 1 := by
    rw [hx₁_norm, euclideanFinTwo_inner, Real.one_rpow]; norm_num [y, x₁]
  have hf2 : ‖x₂‖ ^ (2 * p) * ⟪y, x₂⟫_ℝ ^ 2 = 0 := by rw [euclideanFinTwo_inner]; norm_num [y, x₂]
  have hfm : 1 < ‖m‖ ^ (2 * p) * ⟪y, m⟫_ℝ ^ 2 := by
    rw [show ⟪y, m⟫_ℝ = 1 / 2 by rw [euclideanFinTwo_inner, hm0, hm1]; norm_num [y]]
    nlinarith [hm_rpow]
  change ‖m‖ ^ (2 * p) * ⟪y, m⟫_ℝ ^ 2 ≤ (1 / 2 : ℝ) * (‖x₁‖ ^ (2 * p) * ⟪y, x₁⟫_ℝ ^ 2) +
    (1 / 2 : ℝ) * (‖x₂‖ ^ (2 * p) * ⟪y, x₂⟫_ℝ ^ 2) at hineq
  rw [hf1, hf2] at hineq; linarith

end RKHS

namespace ContinuousLinearMap

/-- Universal non-convexity of `A ↦ A.hilbertSchmidtNorm ^ (2 * p) * ‖A y‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` for all `p > 0`. -/
theorem not_convexOn_hsNorm_rpow_mul_apply_norm_sq {p : ℝ} (hp : 0 < p) :
    ∃ y : EuclideanSpace ℝ (Fin 2), ¬ ConvexOn ℝ Set.univ
      (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        A.hilbertSchmidtNorm ^ (2 * p) * ‖A y‖ ^ 2) := by
  obtain ⟨y, hy⟩ := RKHS.not_convexOn_norm_rpow_mul_inner_sq hp
  refine ⟨y, fun hconv ↦ hy ?_⟩
  let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    { toFun := fun x ↦ innerSL ℝ x, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  refine (hconv.comp_linearMap Φ).congr fun x _ ↦ ?_
  change (innerSL ℝ x).hilbertSchmidtNorm ^ (2 * p) * ‖(innerSL ℝ x) y‖ ^ 2 =
    ‖x‖ ^ (2 * p) * ⟪y, x⟫_ℝ ^ 2
  rw [show (innerSL ℝ x).hilbertSchmidtNorm = ‖x‖ by
      rw [show innerSL ℝ x = InnerProductSpace.rankOne ℝ (1 : ℝ) x by ext z; simp,
        ContinuousLinearMap.hilbertSchmidtNorm_rankOne_real (1 : ℝ) x, norm_one, one_mul],
    show ‖(innerSL ℝ x) y‖ ^ 2 = ⟪y, x⟫_ℝ ^ 2 by
      rw [innerSL_apply_apply, real_inner_comm x y, Real.norm_eq_abs, sq_abs]]

/-- Universal failure of Loewner convexity for `u ↦ (rankOne ℝ u u) ^ p` whenever `p ≥ 2`. -/
theorem not_loewnerConvex_rankOne_pow {p : ℕ} (hp : 2 ≤ p) :
    ∃ (u v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      ¬ ((InnerProductSpace.rankOne ℝ (a • u + b • v) (a • u + b • v)) ^ p ≤
        a • (InnerProductSpace.rankOne ℝ u u) ^ p +
          b • (InnerProductSpace.rankOne ℝ v v) ^ p) := by
  let k : ℕ := p - 1
  obtain ⟨y, hy⟩ := RKHS.not_convexOn_norm_rpow_mul_inner_sq (Nat.cast_pos.mpr (by omega : 0 < k))
  have hfail : ∃ u v : EuclideanSpace ℝ (Fin 2), ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a * (‖u‖ ^ (2 * (k : ℝ)) * ⟪y, u⟫_ℝ ^ 2) + b * (‖v‖ ^ (2 * (k : ℝ)) * ⟪y, v⟫_ℝ ^ 2) <
        ‖a • u + b • v‖ ^ (2 * (k : ℝ)) * ⟪y, a • u + b • v⟫_ℝ ^ 2 := by
    by_contra h; push Not at h
    exact hy ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simpa only [smul_eq_mul] using h u v a b ha hb hab⟩
  obtain ⟨u, v, a, b, ha, hb, hab, hlt⟩ := hfail
  refine ⟨u, v, a, b, ha, hb, hab, fun hle ↦ ?_⟩
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at hle
  have hquad := hle.inner_nonneg_left y
  have heval (w : EuclideanSpace ℝ (Fin 2)) :
      ⟪((InnerProductSpace.rankOne ℝ w w) ^ p) y, y⟫_ℝ = ‖w‖ ^ (2 * (k : ℝ)) * ⟪y, w⟫_ℝ ^ 2 := by
    rw [show p = k + 1 by omega, ContinuousLinearMap.rankOne_self_pow_succ, smul_apply,
      InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [← sq, real_inner_comm w y, show ‖w‖ ^ (2 * k) = ‖w‖ ^ (2 * (k : ℝ)) by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring]
  simp only [sub_apply, add_apply, smul_apply, inner_sub_left, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial] at hquad
  rw [heval (a • u + b • v), heval u, heval v] at hquad; linarith

end ContinuousLinearMap

/-! ### Section 5: Non-vacuity witness -/

namespace RKHS

private lemma mercer_witness_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (b : HilbertBasis ℕ ℝ H)
    (hb : ∀ i x : ℕ, b i x = ((i : ℝ) + 1)⁻¹ * (if x = i then 1 else 0)) :
    ∃ (ν : Measure ℕ) (M : MercerExpansion H ν ℕ),
      IsPolyEigenDecay M.eigval (1 / 2) 1 1 ∧
      Integrable (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x)) ν ∧
      (∀ α : ℝ, 0 ≤ α →
        (∀ x : ℕ, Summable fun i : ℕ ↦ M.eigval i ^ α * M.eigfun i x ^ 2) ∧
        BddAbove (Set.range fun x : ℕ ↦
          Real.sqrt (∑' i : ℕ, M.eigval i ^ α * M.eigfun i x ^ 2))) := by
  let ν : Measure ℕ := Measure.count
  let lam : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ (-2 : ℝ)
  have hsqrt (i : ℕ) : Real.sqrt (lam i) = ((i : ℝ) + 1)⁻¹ := by
    rw [show lam i = ((i : ℝ) + 1) ^ ((-1 : ℝ) * 2) by norm_num [lam],
      Real.rpow_mul (by positivity), Real.rpow_two, Real.sqrt_sq (by positivity), Real.rpow_neg_one]
  have hlam_decay : IsPolyEigenDecay lam (1 / 2) 1 1 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun i ↦ by norm_num [lam], fun i ↦ by norm_num [lam]⟩
  let ψ : ℕ → ℕ → ℝ := fun i x ↦ if x = i then 1 else 0
  have hψ_memLp (i : ℕ) : MeasureTheory.MemLp (ψ i) 2 ν := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq
      (Measurable.aestronglyMeasurable Measurable.of_discrete), MeasureTheory.integrable_count_iff]
    refine (hasSum_ite_eq i (‖(1 : ℝ)‖ ^ 2)).summable.congr fun x ↦ ?_
    by_cases hxi : x = i <;> simp [ψ, hxi]
  have hψ_orth : Orthonormal ℝ (fun i : ℕ ↦ (hψ_memLp i).toLp (ψ i)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [L2.inner_def]
    have hcongr : (fun x : ℕ ↦ ⟪(hψ_memLp i).toLp (ψ i) x, (hψ_memLp j).toLp (ψ j) x⟫_ℝ) =ᵐ[ν]
        fun x : ℕ ↦ ψ i x * ψ j x := by
      filter_upwards [(hψ_memLp i).coeFn_toLp, (hψ_memLp j).coeFn_toLp] with x hxi hxj
      rw [hxi, hxj, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have hint_prod : Integrable (fun x : ℕ ↦ ψ i x * ψ j x) ν := by
      rw [MeasureTheory.integrable_count_iff]
      exact (hasSum_ite_eq i ‖ψ j i‖).summable.congr fun x ↦ by by_cases hxi : x =
        i <;> simp [ψ, hxi]
    rw [integral_congr_ae hcongr, MeasureTheory.integral_countable hint_prod,
      show (fun x : ℕ ↦ ν.real {x} • (ψ i x * ψ j x)) = fun x : ℕ ↦ if x = i then ψ j i else 0
      by ext x; rw [Measure.real_def, Measure.count_singleton' (MeasurableSet.singleton x),
          ENNReal.toReal_one, one_smul]; by_cases hxi : x = i <;> simp [ψ, hxi],
      tsum_ite_eq]
  let M : MercerExpansion H ν ℕ :=
    { eigval := lam, eigval_pos := hlam_decay.eigval_pos, eigval_summable := hlam_decay.summable,
      eigfun := ψ, eigfun_memLp := hψ_memLp, eigfun_orthonormal := hψ_orth, basis := b,
      basis_apply := fun i x ↦ by rw [hb i x, hsqrt i] }
  have hfeat_norm (x : ℕ) : ‖featureMap H x‖ = ((x : ℝ) + 1)⁻¹ := by
    have hsq : ‖featureMap H x‖ ^ 2 = (((x : ℝ) + 1)⁻¹) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        (M.basis.hasSum_inner_mul_inner (featureMap H x) (featureMap H x)).tsum_eq.symm]
      have hterm (i : ℕ) : ⟪featureMap H x, M.basis i⟫_ℝ * ⟪M.basis i, featureMap H x⟫_ℝ =
          if i = x then (((x : ℝ) + 1)⁻¹) ^ 2 else 0 := by
        rw [real_inner_comm (M.basis i) (featureMap H x), ← M.basis.repr_apply_apply,
          M.featureMap_repr, hsqrt i]
        by_cases hix : i = x
        · subst hix; simp only [↓reduceIte, mul_one, ψ, M]; rw [← sq]
        · simp [M, ψ, hix, Ne.symm hix]
      simp_rw [hterm, tsum_ite_eq]
    nlinarith [norm_nonneg (featureMap H x), show (0 : ℝ) ≤ ((x : ℝ) + 1)⁻¹ by positivity]
  have hInt : Integrable (fun x : ℕ ↦
      InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x)) ν := by
    rw [MeasureTheory.integrable_count_iff]
    have hle (x : ℕ) : ‖InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x)‖ =
        ((x : ℝ) + 1) ^ (-2 : ℝ) := by
      rw [show InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x) =
          (innerSL ℝ (featureMap H x)).smulRight (featureMap H x) by ext; simp,
        ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hfeat_norm, ← sq,
        ← Real.rpow_two, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    simpa only [Real.norm_of_nonneg (norm_nonneg _), hle] using hlam_decay.summable
  have hdiag (c : ℕ → ℝ) (y i : ℕ) :
      c i * M.eigfun i y ^ 2 = if i = y then c y else 0 := by
    by_cases hiy : i = y <;> [subst hiy; skip] <;> simp [M, ψ, *, Ne.symm]
  refine ⟨ν, M, hlam_decay, hInt, fun α hα ↦ ⟨fun x ↦ ((hasSum_ite_eq x
    (M.eigval x ^ α)).summable.congr fun i ↦ (hdiag (fun j ↦ M.eigval j ^ α) x i).symm),
    ⟨1, ?_⟩⟩⟩
  rintro _ ⟨y, rfl⟩
  simp_rw [hdiag (fun i ↦ M.eigval i ^ α) y, tsum_ite_eq]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, (Real.rpow_le_one (M.eigval_nonneg y)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) y])
      (by norm_num)) hα).trans (by norm_num)⟩

/-- Joint non-vacuity witness for `RKHS.IsPolyEigenDecay`, `RKHS.MercerExpansion`,
covariance integrability, and power-kernel summability on `ℓ²(ℕ)` over `(ℕ, Measure.count)`. -/
theorem exists_polyEigenDecay_witness :
    ∃ (_ : RKHS ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℕ ℝ) (ν : Measure ℕ)
      (M : MercerExpansion (lp (fun _ : ℕ ↦ ℝ) 2) ν ℕ),
      IsPolyEigenDecay M.eigval (1 / 2) 1 1 ∧
      Integrable (fun x ↦ InnerProductSpace.rankOne ℝ
        (featureMap (lp (fun _ : ℕ ↦ ℝ) 2) x) (featureMap (lp (fun _ : ℕ ↦ ℝ) 2) x)) ν ∧
      (∀ α : ℝ, 0 ≤ α →
        (∀ x : ℕ, Summable fun i : ℕ ↦ M.eigval i ^ α * M.eigfun i x ^ 2) ∧
        BddAbove (Set.range fun x : ℕ ↦
          Real.sqrt (∑' i : ℕ, M.eigval i ^ α * M.eigfun i x ^ 2))) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let evalCoord : ℕ → H →L[ℝ] ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹ • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i
  have heval_apply (i : ℕ) (f : H) : evalCoord i f = ((i : ℝ) + 1)⁻¹ * f i := by
    rw [smul_apply, lp.evalCLM_apply, smul_eq_mul]
  let coeCLM : H →L[ℝ] (ℕ → ℝ) :=
    ⟨{ toFun := fun f i ↦ evalCoord i f, map_add' := fun f g ↦ by ext i; simp [map_add],
       map_smul' := fun c f ↦ by ext i; simp [map_smul] },
     continuous_pi_iff.mpr fun i ↦ (evalCoord i).continuous⟩
  let inst : RKHS ℝ H ℕ ℝ := ⟨coeCLM, fun f g hfg ↦ by
    ext i; have hi : evalCoord i f = evalCoord i g := congr_fun hfg i
    rw [heval_apply, heval_apply] at hi
    exact mul_left_cancel₀ (inv_ne_zero (by positivity : (i : ℝ) + 1 ≠ 0)) hi⟩
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  refine ⟨inst, @mercer_witness_of_basis H _ _ _ inst b fun i x ↦ ?_⟩
  change evalCoord x (b i) = _; rw [heval_apply, show b i = lp.single 2 i (1 : ℝ) by
    simpa [b] using b.repr_self i, lp.single_apply]
  by_cases hxi : x = i <;> simp [hxi]

end RKHS

end

end
