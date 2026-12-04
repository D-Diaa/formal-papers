module

public import PaperLib.Analysis.Coagulation.TruncatedSystem
public import PaperLib.Analysis.Coagulation.Riccati

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Sequences

/-!
# Pre-Gelation Barriers, Diagonal Extraction, Fatou Moment Bounds, and Local $m_2$ Control

This module develops the compact-interval uniform equicontinuity, Cantor diagonal subsequence
extraction, Fatou moment inequalities, and local second-moment Gr\"onwall propagation underlying
pre-gelation existence for the discrete spatial multiplicative Smoluchowski coagulation system with
bounded nonnegative kernel $0 \le G(x, y) \le B$:

1. `Coagulation.preGelThreshold` and `Coagulation.m2Barrier`: universal pre-gelation threshold
   $T_* = (B M_2(0))^{-1}$ (or $\infty$ when $B = 0$) and Riccati upper barrier
   $M_2(0) / (1 - B M_2(0) t)$.
2. `Coagulation.spatialCoag_diagonal_subseq`: Arzel\`a--Ascoli and Cantor diagonal subsequence
   extraction on `Coagulation.truncSolSeq` converging uniformly on compact subintervals of
   $[0, T_*)$ at every $(i, x) \in \mathbb{N}_+ \times S$.
3. `Coagulation.fatou_globalMoment_le` and `Coagulation.fatou_localMoment_le`: Fatou lower
   semicontinuity bounds transferring uniform truncated moment estimates to pointwise limits.
4. `Coagulation.spatialCoag_local_m2_gronwall`: local second-moment Gr\"onwall inequality
   $m_2(x, t) \le m_2(x, 0) \exp\bigl(B \int_0^t M_2(s)\,ds\bigr)$ for classical solutions.

## Main declarations

* `Coagulation.preGelThreshold`, `Coagulation.m2Barrier`: pre-gelation threshold and Riccati
  second-moment barrier.
* `Coagulation.spatialCoag_diagonal_subseq`: diagonal subsequence uniform convergence on compact
  subintervals of $[0, T_*)$.
* `Coagulation.fatou_globalMoment_le`, `Coagulation.fatou_localMoment_le`: Fatou moment bounds for
  convergent cluster-density sequences.
* `Coagulation.spatialCoag_local_m2_gronwall`: local second-moment Gr\"onwall bound.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section SpatialGlobal

variable {S : Type*}

/-- Pre-gelation local existence horizon $T_* = (B M_2(0))^{-1}$ (or $\infty$ when $B = 0$). -/
noncomputable def preGelThreshold (B M20 : ℝ) : ℝ≥0∞ :=
  if B = 0 then ⊤ else ENNReal.ofReal (B * M20)⁻¹

theorem preGelThreshold_def (B M20 : ℝ) :
    preGelThreshold B M20 = if B = 0 then ⊤ else ENNReal.ofReal (B * M20)⁻¹ := rfl

/-- Riccati second-moment barrier $M_2(0) / (1 - B M_2(0) t)$ (or $M_2(0)$ when $B = 0$). -/
noncomputable def m2Barrier (B M20 t : ℝ) : ℝ :=
  if B = 0 then M20 else M20 / (1 - B * M20 * t)

theorem m2Barrier_def (B M20 t : ℝ) :
    m2Barrier B M20 t = if B = 0 then M20 else M20 / (1 - B * M20 * t) := rfl

lemma m2Barrier_nonneg {B M20 t : ℝ} (hB : 0 ≤ B) (hM : 0 < M20)
    (ht_lt : ENNReal.ofReal t < preGelThreshold B M20) : 0 ≤ m2Barrier B M20 t := by
  dsimp [m2Barrier]
  split_ifs with hB0
  · exact hM.le
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have ht_real : t < (B * M20)⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (mul_pos hBpos hM))).1
        (by simpa [preGelThreshold, hB0] using ht_lt)
    have hden : 0 < 1 - B * M20 * t := sub_pos.2 <| by
      calc B * M20 * t < (B * M20) * (B * M20)⁻¹ :=
            mul_lt_mul_of_pos_left ht_real (mul_pos hBpos hM)
        _ = 1 := mul_inv_cancel₀ (mul_pos hBpos hM).ne'
    exact div_nonneg hM.le hden.le

lemma m2Barrier_mono {B M20 s t : ℝ} (hB : 0 ≤ B) (hM : 0 < M20)
    (hst : s ≤ t) (ht_lt : ENNReal.ofReal t < preGelThreshold B M20) :
    m2Barrier B M20 s ≤ m2Barrier B M20 t := by
  dsimp [m2Barrier]
  split_ifs with hB0
  · exact le_rfl
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have ht_real : t < (B * M20)⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (mul_pos hBpos hM))).1
        (by simpa [preGelThreshold, hB0] using ht_lt)
    have hden_t : 0 < 1 - B * M20 * t := sub_pos.2 <| by
      calc B * M20 * t < (B * M20) * (B * M20)⁻¹ :=
            mul_lt_mul_of_pos_left ht_real (mul_pos hBpos hM)
        _ = 1 := mul_inv_cancel₀ (mul_pos hBpos hM).ne'
    have hden_le : 1 - B * M20 * t ≤ 1 - B * M20 * s := by nlinarith [mul_pos hBpos hM]
    exact div_le_div_of_nonneg_left hM.le hden_t hden_le

private lemma truncSolSeq_deriv_norm_le {G : S → S → ℝ} {B : ℝ} [Nonempty S]
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (N : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin N) (x : S) :
    let lamN := truncSolSeq N hG h0 hM2_loc hM2_glob
    ‖(∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
        (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
          G x y * lamN t i x * lamN t (truncSize j - i) y) -
      ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
        ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N,
          ((i : ℕ) : ℝ) * G x y * lamN t i y‖ ≤
      (((truncSize j : ℕ) : ℝ) + 1) * B *
        localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0 := by
  intro lamN
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hpkg := truncSol_props N hG h0 hM2_loc hM2_glob
  have hnn : ∀ k y, 0 ≤ lamN t k y := fun k y ↦ (hpkg.1.2.2.2.1 t ht k y).1
  have hm1_sum_loc (y : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 1 * lamN t k y := by
    have hgt : ∀ k : ℕ+, (k : ℕ) > N → ((k : ℕ) : ℝ) ^ 1 * lamN t k y = 0 := fun k hk ↦ by
      dsimp only [lamN]; rw [(hpkg.1.2.2.2.1 t ht k y).2 hk, mul_zero]
    exact summable_of_ne_finset_zero (s := Finset.Icc (1 : ℕ+) N) fun k hk ↦ by
      rw [Finset.mem_Icc, not_and_or] at hk
      rcases hk with h1 | h2
      · exfalso; exact h1 k.pos
      · exact hgt k (lt_of_not_ge h2)
  have hm1_y_le (y : S) : (∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lamN t i y) ≤
      localMoment lamN 1 y t := by
    rw [localMoment_def]
    simpa only [pow_one] using (hm1_sum_loc y).sum_le_tsum (Finset.Icc (1 : ℕ+) N)
      fun i _ ↦ mul_nonneg (by positivity) (hnn i y)
  have hm1_y_0 (y : S) : localMoment lamN 1 y t ≤ localMoment (fun _ ↦ lam0) 1 y 0 :=
    (hpkg.2.1 t ht y).1.trans (hpkg.2.1 t ht y).2.1
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ := truncSol_clamp_radius h0 hM2_glob
  have hm1_glob_sum : Summable fun y : S ↦ localMoment (fun _ ↦ lam0) 1 y 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hIC1).2
  have hloss_sum : Summable fun y : S ↦
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y := by
    refine (hm1_glob_sum.mul_left B).of_nonneg_of_le
      (fun y ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn i y)) fun y ↦ ?_
    calc ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, B * (((i : ℕ) : ℝ) * lamN t i y) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hG.le x y) (by positivity : (0 : ℝ) ≤ (i : ℕ)))
              (hnn i y)
            exact this.trans_eq (by ring)
      _ = B * ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lamN t i y :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B * localMoment (fun _ ↦ lam0) 1 y 0 :=
          mul_le_mul_of_nonneg_left ((hm1_y_le y).trans (hm1_y_0 y)) hB0
  have hloss_nn : 0 ≤ ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
      ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y :=
    mul_nonneg (mul_nonneg (by positivity) (hnn _ x))
      (tsum_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn i y))
  have hloss_le : ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
      ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y ≤
      localMoment (fun _ ↦ lam0) 1 x 0 * (B * globalMoment (fun _ ↦ lam0) 1 0) := by
    have h1 : ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x ≤
        localMoment (fun _ ↦ lam0) 1 x 0 := by
      have hmem : truncSize j ∈ Finset.Icc (1 : ℕ+) N :=
        Finset.mem_Icc.2 ⟨(truncSize j).pos, truncSize_le j⟩
      have hle_sum : ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x ≤
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lamN t i x :=
        Finset.single_le_sum (f := fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lamN t i x)
          (fun i _ ↦ mul_nonneg (by positivity) (hnn i x)) hmem
      exact hle_sum.trans ((hm1_y_le x).trans (hm1_y_0 x))
    have h2 : (∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y) ≤
        B * globalMoment (fun _ ↦ lam0) 1 0 := by
      rw [globalMoment_def, ← hm1_glob_sum.tsum_mul_left B]
      refine hloss_sum.tsum_le_tsum (fun y ↦ ?_) (hm1_glob_sum.mul_left B)
      calc ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y
          ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, B * (((i : ℕ) : ℝ) * lamN t i y) :=
            Finset.sum_le_sum fun i _ ↦ by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hG.le x y) (by positivity : (0 : ℝ) ≤ (i : ℕ)))
                (hnn i y)
              exact this.trans_eq (by ring)
        _ = B * ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * lamN t i y :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B * localMoment (fun _ ↦ lam0) 1 y 0 :=
            mul_le_mul_of_nonneg_left ((hm1_y_le y).trans (hm1_y_0 y)) hB0
    exact mul_le_mul h1 h2 (tsum_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn i y))
      (localMoment_nonneg fun k ↦ h0 k x)
  have hgain_term_le (y : S) (i : ℕ+) (hi : i ∈ Finset.Ico (1 : ℕ+) (truncSize j)) :
      (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
        (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
        G x y * lamN t i x * lamN t (truncSize j - i) y ≤
      B * (((i : ℕ) : ℝ) * lamN t i x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
    rw [Finset.mem_Ico] at hi
    have hdiv : ((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast hi.2.le)
    have hsub_nn : 0 ≤ (((truncSize j - i : ℕ+) : ℕ) : ℝ) * lamN t (truncSize j - i) y :=
      mul_nonneg (by positivity) (hnn _ y)
    have hsub_le : (((truncSize j - i : ℕ+) : ℕ) : ℝ) * lamN t (truncSize j - i) y ≤
        localMoment (fun _ ↦ lam0) 1 y 0 := by
      have h1 : (((truncSize j - i : ℕ+) : ℕ) : ℝ) * lamN t (truncSize j - i) y ≤
          localMoment lamN 1 y t := by
        rw [localMoment_def]
        simpa only [pow_one] using (hm1_sum_loc y).le_tsum (truncSize j - i)
          fun k _ ↦ mul_nonneg (by positivity) (hnn k y)
      exact h1.trans (hm1_y_0 y)
    have hG_nn : 0 ≤ G x y := hG.nonneg x y
    calc (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
          G x y * lamN t i x * lamN t (truncSize j - i) y
        ≤ 1 * (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
            B * lamN t i x * lamN t (truncSize j - i) y := by
          have := hG.le x y; have := hnn i x; have := hnn (truncSize j - i) y
          gcongr
      _ = B * (((i : ℕ) : ℝ) * lamN t i x) *
            ((((truncSize j - i : ℕ+) : ℕ) : ℝ) * lamN t (truncSize j - i) y) := by ring
      _ ≤ B * (((i : ℕ) : ℝ) * lamN t i x) * localMoment (fun _ ↦ lam0) 1 y 0 := by
          gcongr; exact mul_nonneg hB0 (mul_nonneg (by positivity) (hnn i x))
  have hgain_pt (y : S) :
      (∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
        (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
          G x y * lamN t i x * lamN t (truncSize j - i) y) ≤
      B * localMoment (fun _ ↦ lam0) 1 x 0 * localMoment (fun _ ↦ lam0) 1 y 0 := by
    calc _ ≤ ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
            B * (((i : ℕ) : ℝ) * lamN t i x) * localMoment (fun _ ↦ lam0) 1 y 0 :=
          Finset.sum_le_sum fun i hi ↦ hgain_term_le y i hi
      _ = B * (∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j), ((i : ℕ) : ℝ) * lamN t i x) *
            localMoment (fun _ ↦ lam0) 1 y 0 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ B * localMoment (fun _ ↦ lam0) 1 x 0 * localMoment (fun _ ↦ lam0) 1 y 0 := by
          have hsub : (∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j), ((i : ℕ) : ℝ) * lamN t i x) ≤
              localMoment (fun _ ↦ lam0) 1 x 0 := by
            have hle_icc : Finset.Ico (1 : ℕ+) (truncSize j) ⊆ Finset.Icc (1 : ℕ+) N :=
              fun i hi ↦ Finset.mem_Icc.2
                ⟨(Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2.le.trans (truncSize_le j)⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hle_icc fun i _ _ ↦
              mul_nonneg (by positivity) (hnn i x)).trans ((hm1_y_le x).trans (hm1_y_0 x))
          gcongr; exact localMoment_nonneg fun k ↦ h0 k y
  have hgain_sum : Summable fun y : S ↦
      ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
        (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
          G x y * lamN t i x * lamN t (truncSize j - i) y :=
    (hm1_glob_sum.mul_left (B * localMoment (fun _ ↦ lam0) 1 x 0)).of_nonneg_of_le
      (fun y ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hG.nonneg x y)) (hnn i x)) (hnn _ y))
      hgain_pt
  have hgain_nn : 0 ≤ ∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
      (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
        (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
        G x y * lamN t i x * lamN t (truncSize j - i) y :=
    tsum_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (hG.nonneg x y)) (hnn i x)) (hnn _ y)
  have hgain_le : (∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
      (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
        (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
        G x y * lamN t i x * lamN t (truncSize j - i) y) ≤
      B * localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0 := by
    rw [globalMoment_def, ← hm1_glob_sum.tsum_mul_left (B * localMoment (fun _ ↦ lam0) 1 x 0)]
    exact hgain_sum.tsum_le_tsum hgain_pt (hm1_glob_sum.mul_left _)
  have hij1 : (2 : ℝ) ≤ ((truncSize j : ℕ) : ℝ) + 1 := by
    have : (1 : ℝ) ≤ ((truncSize j : ℕ) : ℝ) := by exact_mod_cast (truncSize j).pos
    linarith
  have hbm_nn : 0 ≤ B * localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0 :=
    mul_nonneg (mul_nonneg hB0 (localMoment_nonneg fun k ↦ h0 k x))
      (globalMoment_nonneg fun k y ↦ h0 k y)
  rw [Real.norm_eq_abs]
  calc |∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
          (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
            (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
            G x y * lamN t i x * lamN t (truncSize j - i) y -
        ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
          ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y|
      ≤ (∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
          (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
            (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
            G x y * lamN t i x * lamN t (truncSize j - i) y) +
        ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
          ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * G x y * lamN t i y :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hgain_nn, abs_of_nonneg hloss_nn])
    _ ≤ B * localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0 +
          localMoment (fun _ ↦ lam0) 1 x 0 * (B * globalMoment (fun _ ↦ lam0) 1 0) :=
        add_le_add hgain_le hloss_le
    _ = 2 * (B * localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0) := by ring
    _ ≤ (((truncSize j : ℕ) : ℝ) + 1) *
          (B * localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0) :=
        mul_le_mul_of_nonneg_right hij1 hbm_nn
    _ = (((truncSize j : ℕ) : ℝ) + 1) * B *
          localMoment (fun _ ↦ lam0) 1 x 0 * globalMoment (fun _ ↦ lam0) 1 0 := by ring

private lemma truncSolSeq_lipschitz {G : S → S → ℝ} {B : ℝ} [Nonempty S]
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (N : ℕ+) {i : ℕ+} (hiN : (i : ℕ) ≤ N)
    (x : S) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖truncSolSeq N hG h0 hM2_loc hM2_glob s i x -
      truncSolSeq N hG h0 hM2_loc hM2_glob t i x‖ ≤
      (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 *
        globalMoment (fun _ ↦ lam0) 1 0 * ‖s - t‖ := by
  let j : Fin N := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
  have hj_eq : truncSize j = i := PNat.coe_inj.1 (by
    have := i.pos; rw [truncSize_coe]; dsimp [j]; omega)
  let L : ℝ := (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 *
    globalMoment (fun _ ↦ lam0) 1 0
  have hder : ∀ r : ℝ, ∃ f' : ℝ, r ∈ Ici (0 : ℝ) →
      HasDerivWithinAt (fun u ↦ truncSolSeq N hG h0 hM2_loc hM2_glob u i x) f' (Ici 0) r ∧
      ‖f'‖ ≤ L := by
    intro r
    by_cases hr : r ∈ Ici (0 : ℝ)
    · have hd := (truncSol_props N hG h0 hM2_loc hM2_glob).1.2.2.2.2.2.1 r hr j x
      rw [hj_eq] at hd
      refine ⟨_, fun _ ↦ ⟨hd.hasDerivWithinAt, ?_⟩⟩
      simpa only [hj_eq, L] using truncSolSeq_deriv_norm_le hG h0 hM2_loc hM2_glob N hr j x
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose f' hf' using hder
  exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hf' r hr).1) (fun r hr ↦ (hf' r hr).2) ht hs

lemma spatialCoag_diagonal_subseq [Countable S] [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    let hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hM2_glob.ne x
    ∃ (N : ℕ → ℕ+) (lam : ℝ → ℕ+ → S → ℝ),
      StrictMono N ∧
      (∀ t ≥ 0, ENNReal.ofReal t < preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0) →
        ∀ i x, 0 ≤ lam t i x) ∧
      (∀ i x, ∀ T₀ ≥ 0,
        ENNReal.ofReal T₀ < preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0) →
        TendstoUniformlyOn (fun r t ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x)
          (fun t ↦ lam t i x) atTop (Icc 0 T₀)) := by
  intro hM2_loc
  let M10 : ℝ := globalMoment (fun _ ↦ lam0) 1 0
  let M20 : ℝ := globalMoment (fun _ ↦ lam0) 2 0
  let Tstar : ℝ≥0∞ := preGelThreshold B M20
  have hIC1 : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ := truncSol_clamp_radius h0 hM2_glob
  have hM10_sum : Summable fun y : S ↦ localMoment (fun _ ↦ lam0) 1 y 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hIC1).2
  let ι := {p : ℕ+ × S × ℚ // 0 ≤ (p.2.2 : ℝ) ∧ ENNReal.ofReal (p.2.2 : ℝ) < Tstar}
  have hmem_Icc (N : ℕ+) (p : ι) :
      truncSolSeq N hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1 ∈ Icc 0 M10 := by
    have hpkg := truncSol_props N hG h0 hM2_loc hM2_glob
    refine ⟨(hpkg.1.2.2.2.1 (p.1.2.2 : ℝ) p.2.1 p.1.1 p.1.2.1).1, ?_⟩
    have h1 : truncSolSeq N hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1 ≤
        localMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) 1 p.1.2.1 (p.1.2.2 : ℝ) := by
      have hnn := fun k y ↦ (hpkg.1.2.2.2.1 (p.1.2.2 : ℝ) p.2.1 k y).1
      have hfin : Summable fun k : ℕ+ ↦
          ((k : ℕ) : ℝ) ^ 1 * truncSolSeq N hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) k p.1.2.1 :=
        summable_of_ne_finset_zero (s := Finset.Icc (1 : ℕ+) N) fun k hk ↦ by
          rw [Finset.mem_Icc, not_and_or] at hk
          rcases hk with h1 | h2
          · exfalso; exact h1 k.pos
          · rw [(hpkg.1.2.2.2.1 (p.1.2.2 : ℝ) p.2.1 k p.1.2.1).2 (lt_of_not_ge h2), mul_zero]
      have hle : truncSolSeq N hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1 ≤
          ((p.1.1 : ℕ) : ℝ) ^ 1 *
            truncSolSeq N hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1 := by
        have hp1 : (1 : ℝ) ≤ ((p.1.1 : ℕ) : ℝ) ^ 1 := by
          have : (1 : ℕ) ≤ (p.1.1 : ℕ) := p.1.1.pos
          simpa using (Nat.cast_le (α := ℝ)).2 this
        exact le_mul_of_one_le_left (hnn p.1.1 p.1.2.1) hp1
      rw [localMoment_def]
      exact hle.trans (hfin.le_tsum p.1.1 fun k _ ↦ mul_nonneg (by positivity) (hnn k p.1.2.1))
    have h2 : localMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) 1 p.1.2.1 (p.1.2.2 : ℝ) ≤
        localMoment (fun _ ↦ lam0) 1 p.1.2.1 0 :=
      (hpkg.2.1 (p.1.2.2 : ℝ) p.2.1 p.1.2.1).1.trans (hpkg.2.1 (p.1.2.2 : ℝ) p.2.1 p.1.2.1).2.1
    have h3 : localMoment (fun _ ↦ lam0) 1 p.1.2.1 0 ≤ M10 :=
      hM10_sum.le_tsum p.1.2.1 fun y _ ↦ localMoment_nonneg fun k ↦ h0 k y
    exact h1.trans (h2.trans h3)
  let seq : ℕ → (p : ι) → Icc (0 : ℝ) M10 := fun n p ↦
    ⟨truncSolSeq ⟨n + 1, Nat.succ_pos n⟩ hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1,
      hmem_Icc ⟨n + 1, Nat.succ_pos n⟩ p⟩
  have hcomp : IsCompact (univ : Set ((p : ι) → Icc (0 : ℝ) M10)) := isCompact_univ
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact fun n ↦ mem_univ (seq n)
  let N : ℕ → ℕ+ := fun r ↦ ⟨φ r + 1, Nat.succ_pos _⟩
  have hN_mono : StrictMono N := fun a b hab ↦
    (PNat.coe_lt_coe _ _).1 (Nat.succ_lt_succ (hφ_mono hab))
  have hN_ge (r : ℕ) : r + 1 ≤ (N r : ℕ) := Nat.succ_le_succ (hφ_mono.id_le r)
  have hq_lim (p : ι) :
      Tendsto (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob (p.1.2.2 : ℝ) p.1.1 p.1.2.1)
        atTop (𝓝 (g p : ℝ)) := by
    have hpt := (continuous_apply p).tendsto g |>.comp hφ_lim
    exact continuous_subtype_val.tendsto (g p) |>.comp hpt
  have hcauchy_on (i : ℕ+) (x : S) (T₀ : ℝ) (hT₀ : ENNReal.ofReal T₀ < Tstar) :
      UniformCauchySeqOn (fun r t ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x)
        atTop (Icc 0 T₀) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let L : ℝ := (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 * M10 + 1
    have hL_pos : 0 < L := by
      have hB0 : 0 ≤ B := hG.nonneg_bound
      have hm1_nn : 0 ≤ localMoment (fun _ ↦ lam0) 1 x 0 := localMoment_nonneg fun k ↦ h0 k x
      have hM10_nn : 0 ≤ M10 := globalMoment_nonneg fun k y ↦ h0 k y
      positivity
    obtain ⟨K, hK_pos, hK_lt⟩ :=
      exists_pos_rat_lt (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hL_pos))
    let δ : ℝ := (K : ℝ)
    have hδ_pos : 0 < δ := Rat.cast_pos.2 hK_pos
    have hL_lt : L * δ < ε / 4 := by
      calc L * δ < L * (ε / (4 * L)) := by gcongr
        _ = ε / 4 := by field_simp
    let M : ℕ := Nat.ceil (T₀ / δ) + 1
    let grid : Finset ι := (Finset.range (M + 1)).attach.filterMap
      (fun m ↦ if h : 0 ≤ (((m.1 : ℚ) * K : ℚ) : ℝ) ∧
          ENNReal.ofReal (((m.1 : ℚ) * K : ℚ) : ℝ) < Tstar
        then some ⟨(i, x, (m.1 : ℚ) * K), h⟩ else none)
      (fun a b c ha hb ↦ by
        split_ifs at ha
        · split_ifs at hb
          · rw [Option.mem_def] at ha hb
            have h := (Option.some.inj ha).trans (Option.some.inj hb).symm
            have h' := congrArg (fun p : ι ↦ p.1.2.2) h
            dsimp only at h'
            have ha0 : (a.1 : ℚ) = (b.1 : ℚ) := mul_right_cancel₀ hK_pos.ne' h'
            exact Subtype.ext (by exact_mod_cast ha0)
          · simp at hb
        · simp at ha)
    have hgrid_cov (t : ℝ) (ht : t ∈ Icc 0 T₀) :
        ∃ q ∈ grid, |t - (q.1.2.2 : ℝ)| ≤ δ := by
      rcases eq_or_lt_of_le ht.1 with rfl | _ht_pos
      · have h0_mem : 0 ≤ ((((0 : ℕ) : ℚ) * K : ℚ) : ℝ) ∧
            ENNReal.ofReal ((((0 : ℕ) : ℚ) * K : ℚ) : ℝ) < Tstar := by
          have hTstar_pos : (0 : ℝ≥0∞) < Tstar := bot_le.trans_lt hT₀
          simpa using hTstar_pos
        refine ⟨⟨(i, x, ((0 : ℕ) : ℚ) * K), h0_mem⟩, ?_, by simpa using hδ_pos.le⟩
        rw [Finset.mem_filterMap]
        refine ⟨⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩, Finset.mem_attach _ _, ?_⟩
        split_ifs <;> [rfl; contradiction]
      · let m : ℕ := Nat.floor (t / δ)
        have hm_le : (m : ℝ) * δ ≤ t := by
          calc (m : ℝ) * δ ≤ (t / δ) * δ :=
                mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht.1 hδ_pos.le)) hδ_pos.le
            _ = t := div_mul_cancel₀ t hδ_pos.ne'
        have hm_lt : t < ((m : ℝ) + 1) * δ := by
          calc t = (t / δ) * δ := (div_mul_cancel₀ t hδ_pos.ne').symm
            _ < ((m : ℝ) + 1) * δ :=
                mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hδ_pos
        have hm_bound : m ≤ M :=
          (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ_pos.le)).trans
            ((Nat.floor_le_ceil (T₀ / δ)).trans (Nat.le_succ _))
        have hq_mem : 0 ≤ (((m : ℚ) * K : ℚ) : ℝ) ∧
            ENNReal.ofReal (((m : ℚ) * K : ℚ) : ℝ) < Tstar := by
          refine ⟨by positivity, ?_⟩
          have hle_t : (((m : ℕ) : ℝ) * (K : ℝ)) ≤ t := hm_le
          have hle_t' : (((m : ℚ) * K : ℚ) : ℝ) ≤ t := by push_cast; exact hle_t
          exact (ENNReal.ofReal_le_ofReal hle_t').trans_lt
            ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hT₀)
        refine ⟨⟨(i, x, (m : ℚ) * K), hq_mem⟩, ?_, ?_⟩
        · rw [Finset.mem_filterMap]
          refine ⟨⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm_bound)⟩,
            Finset.mem_attach _ _, ?_⟩
          split_ifs <;> [rfl; contradiction]
        · push_cast
          rw [abs_of_nonneg (sub_nonneg.2 hm_le)]
          linarith
    have hq_cauchy (q : ι) : ∃ R₀ : ℕ, ∀ r₁ ≥ R₀, ∀ r₂ ≥ R₀,
        |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) q.1.1 q.1.2.1 -
          truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) q.1.1 q.1.2.1| < ε / 4 :=
      Metric.cauchySeq_iff.1 (hq_lim q).cauchySeq (ε / 4) (by positivity)
    choose R_q hR_q using hq_cauchy
    let R₀ : ℕ := max (i : ℕ) (grid.sup R_q)
    refine ⟨R₀, fun r₁ hr₁ r₂ hr₂ t ht ↦ ?_⟩
    obtain ⟨q, hq_grid, hq_dist⟩ := hgrid_cov t ht
    have hr₁_i : (i : ℕ) ≤ (N r₁ : ℕ) :=
      (le_max_left _ _ |>.trans hr₁).trans (Nat.le_of_succ_le (hN_ge r₁))
    have hr₂_i : (i : ℕ) ≤ (N r₂ : ℕ) :=
      (le_max_left _ _ |>.trans hr₂).trans (Nat.le_of_succ_le (hN_ge r₂))
    have hr₁_q : R_q q ≤ r₁ := (Finset.le_sup hq_grid).trans ((le_max_right _ _).trans hr₁)
    have hr₂_q : R_q q ≤ r₂ := (Finset.le_sup hq_grid).trans ((le_max_right _ _).trans hr₂)
    have hq_i : q.1.1 = i ∧ q.1.2.1 = x := by
      rw [Finset.mem_filterMap] at hq_grid
      obtain ⟨m, -, hm⟩ := hq_grid
      split_ifs at hm
      have heq := Option.some.inj hm
      rw [← heq]; exact ⟨rfl, rfl⟩
    have hlip1 := truncSolSeq_lipschitz hG h0 hM2_loc hM2_glob (N r₁) hr₁_i x ht.1 q.2.1
    have hlip2 := truncSolSeq_lipschitz hG h0 hM2_loc hM2_glob (N r₂) hr₂_i x q.2.1 ht.1
    have h1 : |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob t i x -
        truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x| ≤ L * δ := by
      rw [← Real.norm_eq_abs]
      refine hlip1.trans ?_
      have hL_le : (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 * M10 ≤ L := by
        dsimp [L]; linarith
      calc (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 * M10 *
            ‖t - (q.1.2.2 : ℝ)‖
          ≤ L * ‖t - (q.1.2.2 : ℝ)‖ := by gcongr
        _ ≤ L * δ := by gcongr; rwa [Real.norm_eq_abs]
    have h2 : |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x -
        truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x| < ε / 4 := by
      simpa only [hq_i.1, hq_i.2] using hR_q q r₁ hr₁_q r₂ hr₂_q
    have h3 : |truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x -
        truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob t i x| ≤ L * δ := by
      rw [← Real.norm_eq_abs]
      refine hlip2.trans ?_
      have hL_le : (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 * M10 ≤ L := by
        dsimp [L]; linarith
      calc (((i : ℕ) : ℝ) + 1) * B * localMoment (fun _ ↦ lam0) 1 x 0 * M10 *
            ‖(q.1.2.2 : ℝ) - t‖
          ≤ L * ‖(q.1.2.2 : ℝ) - t‖ := by gcongr
        _ ≤ L * δ := by gcongr; rw [Real.norm_eq_abs, abs_sub_comm]; exact hq_dist
    rw [Real.dist_eq]
    calc |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob t i x -
            truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob t i x|
        ≤ |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob t i x -
            truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x| +
          |truncSolSeq (N r₁) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x -
            truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x| +
          |truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob (q.1.2.2 : ℝ) i x -
            truncSolSeq (N r₂) hG h0 hM2_loc hM2_glob t i x| := by
          simp only [← Real.dist_eq]; exact dist_triangle4 _ _ _ _
      _ < L * δ + ε / 4 + L * δ := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h2) h3
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith
  let lam : ℝ → ℕ+ → S → ℝ := fun t i x ↦
    limUnder atTop (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x)
  have ht_conv (t : ℝ) (ht0 : 0 ≤ t) (ht_lt : ENNReal.ofReal t < Tstar) (i : ℕ+) (x : S) :
      Tendsto (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x) atTop (𝓝 (lam t i x)) := by
    have hc : CauchySeq (fun r ↦ truncSolSeq (N r) hG h0 hM2_loc hM2_glob t i x) :=
      (hcauchy_on i x t ht_lt).cauchySeq (right_mem_Icc.2 ht0)
    exact hc.tendsto_limUnder
  refine ⟨N, lam, hN_mono, fun t ht0 ht_lt i x ↦ ?_, fun i x T₀ _ hT₀ ↦ ?_⟩
  · exact ge_of_tendsto (ht_conv t ht0 ht_lt i x) (Eventually.of_forall fun r ↦
      ((truncSol_props (N r) hG h0 hM2_loc hM2_glob).1.2.2.2.1 t ht0 i x).1)
  · exact (hcauchy_on i x T₀ hT₀).tendstoUniformlyOn_of_tendsto fun t ht ↦
      ht_conv t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hT₀) i x

private lemma fatou_tsum_le {ι : Type*} {f_seq : ℕ → ι → ℝ} {f : ι → ℝ} {C : ℝ}
    (hf_seq_nn : ∀ r i, 0 ≤ f_seq r i)
    (hf_lim : ∀ i, Tendsto (fun r ↦ f_seq r i) atTop (𝓝 (f i)))
    (hf_sum : ∀ r, Summable (f_seq r)) (hC : ∀ r, ∑' i, f_seq r i ≤ C) :
    Summable f ∧ ∑' i, f i ≤ C := by
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦
    ge_of_tendsto (hf_lim i) (Eventually.of_forall fun r ↦ hf_seq_nn r i)
  have hfin (F : Finset ι) : ∑ i ∈ F, f i ≤ C := by
    have hlim : Tendsto (fun r ↦ ∑ i ∈ F, f_seq r i) atTop (𝓝 (∑ i ∈ F, f i)) :=
      tendsto_finsetSum F fun i _ ↦ hf_lim i
    exact le_of_tendsto hlim (Eventually.of_forall fun r ↦
      ((hf_sum r).sum_le_tsum F fun i _ ↦ hf_seq_nn r i).trans (hC r))
  exact ⟨summable_of_sum_le hf_nn hfin, Real.tsum_le_of_sum_le hf_nn hfin⟩

lemma fatou_globalMoment_le {lam_seq : ℕ → ℝ → ℕ+ → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    {m : ℕ} {t C : ℝ}
    (h_seq_nn : ∀ r k x, 0 ≤ lam_seq r t k x)
    (h_lim : ∀ k x, Tendsto (fun r ↦ lam_seq r t k x) atTop (𝓝 (lam t k x)))
    (h_seq_fin : ∀ r, globalMomentENN (lam_seq r) m t < ⊤)
    (hC : ∀ r, globalMoment (lam_seq r) m t ≤ C) :
    globalMomentENN lam m t < ⊤ ∧ globalMoment lam m t ≤ C := by
  have hf_sum (r : ℕ) : Summable fun p : S × ℕ+ ↦ ((p.2 : ℕ) : ℝ) ^ m * lam_seq r t p.2 p.1 := by
    have hglob := (globalMomentENN_lt_top_iff (fun k x ↦ h_seq_nn r k x)).1 (h_seq_fin r)
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (by positivity) (h_seq_nn r p.2 p.1)).2
      ⟨fun x ↦ hglob.1 x, ?_⟩
    simpa only [localMoment_def] using hglob.2
  have hf_tsum (r : ℕ) :
      ∑' p : S × ℕ+, ((p.2 : ℕ) : ℝ) ^ m * lam_seq r t p.2 p.1 ≤ C := by
    rw [(hf_sum r).tsum_prod' (fun x ↦
      ((globalMomentENN_lt_top_iff (fun k x ↦ h_seq_nn r k x)).1 (h_seq_fin r)).1 x)]
    simpa only [globalMoment_def, localMoment_def] using hC r
  have hf_lim (p : S × ℕ+) :
      Tendsto (fun r ↦ ((p.2 : ℕ) : ℝ) ^ m * lam_seq r t p.2 p.1) atTop
        (𝓝 (((p.2 : ℕ) : ℝ) ^ m * lam t p.2 p.1)) :=
    tendsto_const_nhds.mul (h_lim p.2 p.1)
  obtain ⟨hprod_sum, hprod_le⟩ := fatou_tsum_le
    (f_seq := fun (r : ℕ) (p : S × ℕ+) ↦ ((p.2 : ℕ) : ℝ) ^ m * lam_seq r t p.2 p.1)
    (fun r p ↦ mul_nonneg (by positivity) (h_seq_nn r p.2 p.1)) hf_lim hf_sum hf_tsum
  have hnn : ∀ k x, 0 ≤ lam t k x := fun k x ↦
    ge_of_tendsto (h_lim k x) (Eventually.of_forall fun r ↦ h_seq_nn r k x)
  have hloc_sum (x : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * lam t k x :=
    hprod_sum.prod_factor x
  have hsite_sum : Summable fun x : S ↦ localMoment lam m x t := by
    simpa only [localMoment_def] using hprod_sum.prod
  have hglob_fin : globalMomentENN lam m t < ⊤ :=
    (globalMomentENN_lt_top_iff hnn).2 ⟨hloc_sum, hsite_sum⟩
  refine ⟨hglob_fin, ?_⟩
  simpa only [globalMoment_def, localMoment_def, ← hprod_sum.tsum_prod' hloc_sum] using hprod_le

lemma fatou_localMoment_le {lam_seq : ℕ → ℝ → ℕ+ → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    {m : ℕ} {x : S} {t C : ℝ}
    (h_seq_nn : ∀ r k, 0 ≤ lam_seq r t k x)
    (h_lim : ∀ k, Tendsto (fun r ↦ lam_seq r t k x) atTop (𝓝 (lam t k x)))
    (h_seq_fin : ∀ r, localMomentENN (lam_seq r) m x t < ⊤)
    (hC : ∀ r, localMoment (lam_seq r) m x t ≤ C) :
    localMomentENN lam m x t < ⊤ ∧ localMoment lam m x t ≤ C := by
  have hf_sum (r : ℕ) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * lam_seq r t k x :=
    (localMomentENN_lt_top_iff (h_seq_nn r)).1 (h_seq_fin r)
  have hf_lim (k : ℕ+) :
      Tendsto (fun r ↦ ((k : ℕ) : ℝ) ^ m * lam_seq r t k x) atTop
        (𝓝 (((k : ℕ) : ℝ) ^ m * lam t k x)) :=
    tendsto_const_nhds.mul (h_lim k)
  obtain ⟨hsum, hle⟩ := fatou_tsum_le
    (f_seq := fun (r : ℕ) (k : ℕ+) ↦ ((k : ℕ) : ℝ) ^ m * lam_seq r t k x)
    (fun r k ↦ mul_nonneg (by positivity) (h_seq_nn r k)) hf_lim hf_sum
    (fun r ↦ by simpa only [localMoment_def] using hC r)
  have hnn : ∀ k, 0 ≤ lam t k x := fun k ↦
    ge_of_tendsto (h_lim k) (Eventually.of_forall fun r ↦ h_seq_nn r k)
  exact ⟨(localMomentENN_lt_top_iff hnn).2 hsum, by simpa only [localMoment_def] using hle⟩

private lemma aesm_globalMoment_two {lam : ℝ → ℕ+ → S → ℝ} {T₀ : ℝ}
    (hnn : ∀ s ∈ Icc 0 T₀, ∀ k x, 0 ≤ lam s k x)
    (hcont : ∀ k x, ContinuousOn (fun s ↦ lam s k x) (Icc 0 T₀))
    (hm1_le : ∀ s ∈ Icc 0 T₀, ∀ x, localMoment lam 1 x s ≤ localMoment lam 1 x 0)
    (hm1_sum : Summable fun x : S ↦ localMoment lam 1 x 0)
    (hM2_fin : ∀ s ∈ Icc 0 T₀, globalMomentENN lam 2 s < ⊤) :
    AEStronglyMeasurable (globalMoment lam 2) (volume.restrict (Icc 0 T₀)) := by
  let g : ℕ+ → ℝ → ℝ := fun K s ↦ ∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) K,
    ((k : ℕ) : ℝ) ^ 2 * lam s k x
  have hg_cont (K : ℕ+) : ContinuousOn (g K) (Icc 0 T₀) := by
    refine continuousOn_tsum (fun x ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul (hcont k x)) (hm1_sum.mul_left ((K : ℕ) : ℝ)) fun x s hs ↦ ?_
    have hsum_loc : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 1 * lam s k x := by
      have h2 := (localMomentENN_lt_top_iff (fun k ↦ hnn s hs k x)).1
        (ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs).ne x)
      simpa only [pow_one] using h2.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
        (hnn s hs k x)) fun k ↦ mul_le_mul_of_nonneg_right
        (by have := k.pos; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (k : ℕ))
        (hnn s hs k x)
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam s k x :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hnn s hs k x)
    rw [Real.norm_of_nonneg hnn_sum]
    calc ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam s k x
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((K : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkK : ((k : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.1 hk).2
            calc ((k : ℕ) : ℝ) ^ 2 * lam s k x
                = ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) := by ring
              _ ≤ ((K : ℕ) : ℝ) * (((k : ℕ) : ℝ) * lam s k x) := by
                  gcongr; exact mul_nonneg (by positivity) (hnn s hs k x)
      _ = ((K : ℕ) : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) * lam s k x :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((K : ℕ) : ℝ) * localMoment lam 1 x s := by
          gcongr; rw [localMoment_def]
          simpa only [pow_one] using hsum_loc.sum_le_tsum (Finset.Icc (1 : ℕ+) K)
            fun k _ ↦ mul_nonneg (by positivity) (hnn s hs k x)
      _ ≤ ((K : ℕ) : ℝ) * localMoment lam 1 x 0 := by gcongr; exact hm1_le s hs x
  have hg_lim : ∀ᵐ s ∂(volume.restrict (Icc 0 T₀)),
      Tendsto (fun K : ℕ+ ↦ g K s) atTop (𝓝 (globalMoment lam 2 s)) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
    have hglob := (globalMomentENN_lt_top_iff (fun k x ↦ hnn s hs k x)).1 (hM2_fin s hs)
    rw [globalMoment_def]
    refine tendsto_tsum_of_dominated_convergence hglob.2 (fun x ↦ ?_) ?_
    · rw [localMoment_def]
      exact tendsto_sum_Icc_pnat_tsum (hglob.1 x)
    · filter_upwards with K x
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam s k x :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hnn s hs k x)
      rw [Real.norm_of_nonneg hnn_sum, localMoment_def]
      exact (hglob.1 x).sum_le_tsum (Finset.Icc (1 : ℕ+) K)
        fun k _ ↦ mul_nonneg (by positivity) (hnn s hs k x)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ (hg_cont K).aestronglyMeasurable measurableSet_Icc) hg_lim

private lemma lipschitzOnWith_exp_neg_nonneg :
    LipschitzOnWith 1 (fun r : ℝ ↦ Real.exp (-r)) (Ici 0) := by
  refine (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun r _ ↦ (hasDerivAt_neg r).exp.hasDerivWithinAt) fun r hr ↦ ?_
  rw [nnNorm_mul, nnNorm_neg, nnNorm_one, mul_one, Real.nnNorm_of_nonneg (Real.exp_pos _).le]
  exact NNReal.coe_le_coe.1 <| by
    simpa [Real.exp_le_one_iff] using neg_nonpos.2 hr

lemma spatialCoag_local_m2_gronwall {G : S → S → ℝ} {B C₀ : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam : ℝ → ℕ+ → S → ℝ} {T₀ T₁ : ℝ}
    (hT₀ : 0 ≤ T₀) (hT : T₀ < T₁) (hsol : IsSpatialCoagSol G lam T₁)
    (hm1_le : ∀ s ∈ Icc 0 T₀, ∀ x, localMoment lam 1 x s ≤ localMoment lam 1 x 0)
    (hm1_sum : Summable fun x : S ↦ localMoment lam 1 x 0)
    (hM2_fin : ∀ s ∈ Icc 0 T₀, globalMomentENN lam 2 s < ⊤)
    (hM2_bdd : ∀ s ∈ Icc 0 T₀, globalMoment lam 2 s ≤ C₀)
    (hB_nn : 0 ≤ B) (x : S) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    localMoment lam 2 x t ≤
      localMoment lam 2 x 0 * Real.exp (B * ∫ s in (0 : ℝ)..t, globalMoment lam 2 s) := by
  have hnn : ∀ s ∈ Icc 0 T₀, ∀ k y, 0 ≤ lam s k y :=
    fun s hs k y ↦ hsol.1 s ⟨hs.1, hs.2.trans_lt hT⟩ k y
  have hcont : ∀ k y, ContinuousOn (fun s ↦ lam s k y) (Icc 0 T₀) := fun k y s hs ↦
    (hsol.2.2.2.2 s ⟨hs.1, hs.2.trans_lt hT⟩ k y).continuousWithinAt.mono
      (fun u hu ↦ ⟨hu.1, hu.2.trans_lt hT⟩)
  have hM2_aesm : AEStronglyMeasurable (globalMoment lam 2) (volume.restrict (Icc 0 T₀)) :=
    aesm_globalMoment_two hnn hcont hm1_le hm1_sum hM2_fin
  have hM2_int_T0 : IntervalIntegrable (fun s ↦ B * globalMoment lam 2 s) volume 0 T₀ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT₀]
    refine Integrable.mono'
      (integrableOn_const (C := B * C₀) (hs := isCompact_Icc.measure_lt_top.ne))
      (hM2_aesm.const_mul B) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    have hnn_M2 : 0 ≤ globalMoment lam 2 s := globalMoment_nonneg fun k y ↦ hnn s hs k y
    rw [Real.norm_of_nonneg (mul_nonneg hB_nn hnn_M2)]
    exact mul_le_mul_of_nonneg_left (hM2_bdd s hs) hB_nn
  have hM2_int : IntervalIntegrable (fun s ↦ B * globalMoment lam 2 s) volume 0 t :=
    hM2_int_T0.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT₀ ▸ ht))
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, B * globalMoment lam 2 s
  have hI_ac : AbsolutelyContinuousOnInterval I 0 t :=
    hM2_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hI_nonneg : MapsTo I (uIcc 0 t) (Ici 0) := by
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact intervalIntegral.integral_nonneg hr.1 fun s hs ↦
      mul_nonneg hB_nn
        (globalMoment_nonneg fun k y ↦ hnn s ⟨hs.1, (hs.2.trans hr.2).trans ht.2⟩ k y)
  have hexpI_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-I r)) 0 t :=
    lipschitzOnWith_exp_neg_nonneg.comp_absolutelyContinuousOnInterval hI_nonneg hI_ac
  suffices hK : ∀ K : ℕ+,
      (∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam t k x) ≤
        localMoment lam 2 x 0 * Real.exp (I t) by
    rw [localMoment_def]
    refine (le_of_tendsto (tendsto_sum_Icc_pnat_tsum
      (summable_pnat_of_sum_Icc_le
        (fun k ↦ mul_nonneg (by positivity) (hnn t ht k x)) hK))
      (Eventually.of_forall hK)).trans_eq ?_
    simp [I, intervalIntegral.integral_const_mul]
  intro K
  let m2K : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) K, ((k : ℕ) : ℝ) ^ 2 * lam s k x
  let m2K' : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) K,
    ((k : ℕ) : ℝ) ^ 2 * spatialCoagRHS G lam s k x
  have hm2K_der (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt m2K (m2K' s) (Icc 0 t) s := by
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.Icc (1 : ℕ+) K) fun k _ ↦
      ((hsol.2.2.2.2 s ⟨hs.1, (hs.2.trans ht.2).trans_lt hT⟩ k x).mono
        (Icc_subset_Ico_right (ht.2.trans_lt hT))).const_mul (((k : ℕ) : ℝ) ^ 2)
    simpa [m2K, m2K'] using hsum
  have hm2K_ineq (s : ℝ) (hs : s ∈ Icc 0 t) :
      m2K' s ≤ B * globalMoment lam 2 s * m2K s := by
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, (hs.2.trans ht.2).trans_lt hT⟩
    have hs'' : s ∈ Icc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
    have hgain := sum_Icc_pow_mul_spatialCoagGain hsol hs' (by omega : 1 ≤ 2) K x
    have hloss := sum_Icc_pow_mul_spatialCoagLoss hsol hs' 2 K x
    have hglob2 := ((globalMomentENN_lt_top_iff (fun k y ↦ hnn s hs'' k y)).1
      (hM2_fin s hs'')).2
    have hgain_sum_y : Summable fun y : S ↦
        ∑ j ∈ Finset.Icc (1 : ℕ+) K,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
            (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
              G x y * lam s j x * lam s z y := by
      have h_le_y (y : S) :
          (∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
                G x y * lam s j x * lam s z y) ≤
          ((K : ℕ) : ℝ) * B * m2K s * localMoment lam 2 y s := by
        have hm2y_sum := (localMomentENN_lt_top_iff (fun z ↦ hnn s hs'' z y)).1
          (ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs'').ne y)
        calc _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) K, ∑ z ∈ Finset.Icc (1 : ℕ+) K,
                ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * B * lam s j x * lam s z y :=
              Finset.sum_le_sum fun j _ ↦
                (Finset.sum_le_sum fun z hz ↦ by
                  rw [Finset.mem_filter] at hz
                  have hjz : (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) ≤ ((K : ℕ) : ℝ) := by
                    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
                    exact_mod_cast hz.2
                  have := hnn s hs'' j x; have := hnn s hs'' z y; have := hG.nonneg x y
                  have hG_le := hG.le x y
                  gcongr).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun z _ _ ↦ by
                      have := hnn s hs'' j x; have := hnn s hs'' z y; positivity)
          _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) K, ∑ z ∈ Finset.Icc (1 : ℕ+) K,
                ((K : ℕ) : ℝ) * B * (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
                  (((z : ℕ) : ℝ) ^ 2 * lam s z y) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun z _ ↦ by
                have hz1 : ((z : ℕ) : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2 := by
                  have : (1 : ℝ) ≤ ((z : ℕ) : ℝ) := by exact_mod_cast z.pos
                  nlinarith
                calc ((K : ℕ) : ℝ) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * B * lam s j x *
                      lam s z y
                    = ((K : ℕ) : ℝ) * B * (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
                        (((z : ℕ) : ℝ) * lam s z y) := by ring
                  _ ≤ ((K : ℕ) : ℝ) * B * (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
                        (((z : ℕ) : ℝ) ^ 2 * lam s z y) := by
                      have := hnn s hs'' j x; have := hnn s hs'' z y
                      gcongr
          _ = ((K : ℕ) : ℝ) * B * m2K s * ∑ z ∈ Finset.Icc (1 : ℕ+) K,
                ((z : ℕ) : ℝ) ^ 2 * lam s z y := by
              dsimp only [m2K]
              rw [mul_assoc (((K : ℕ) : ℝ) * B) _ _, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ ≤ ((K : ℕ) : ℝ) * B * m2K s * localMoment lam 2 y s := by
              gcongr
              · have : 0 ≤ m2K s := Finset.sum_nonneg fun j _ ↦
                  mul_nonneg (by positivity) (hnn s hs'' j x)
                positivity
              · rw [localMoment_def]
                exact hm2y_sum.sum_le_tsum _ fun z _ ↦ mul_nonneg (by positivity) (hnn s hs'' z y)
      refine (hglob2.mul_left (((K : ℕ) : ℝ) * B * m2K s)).of_nonneg_of_le (fun y ↦ ?_) h_le_y
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun z _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by positivity)) (hG.nonneg x y)) (hnn s hs'' j x)) (hnn s hs'' z y)
    have hloss_sum_y : Summable fun y : S ↦
        ∑ j ∈ Finset.Icc (1 : ℕ+) K,
          ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      have hm1_sum_loc (y : S) : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) ^ 1 * lam s z y := by
        have h2 := (localMomentENN_lt_top_iff (fun z ↦ hnn s hs'' z y)).1
          (ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs'').ne y)
        simpa only [pow_one] using h2.of_nonneg_of_le
          (fun z ↦ mul_nonneg (by positivity) (hnn s hs'' z y))
          fun z ↦ mul_le_mul_of_nonneg_right
            (by have := z.pos; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (z : ℕ))
            (hnn s hs'' z y)
      have h_le_y (y : S) :
          (∑ j ∈ Finset.Icc (1 : ℕ+) K, ∑' z : ℕ+,
            ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          ((K : ℕ) : ℝ) * B * m2K s * localMoment lam 1 y 0 := by
        have hrew (j : ℕ+) :
            (∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x *
              lam s z y) =
            ((j : ℕ) : ℝ) ^ 3 * G x y * lam s j x * localMoment lam 1 y s := by
          rw [localMoment_def, ← (hm1_sum_loc y).tsum_mul_left]
          refine tsum_congr fun z ↦ ?_; simp only [pow_one]; ring
        simp_rw [hrew, ← Finset.sum_mul]
        have hm2K_nn : 0 ≤ m2K s := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (by positivity) (hnn s hs'' j x)
        have hsum_j_le :
            (∑ j ∈ Finset.Icc (1 : ℕ+) K, ((j : ℕ) : ℝ) ^ 3 * G x y * lam s j x) ≤
            ((K : ℕ) : ℝ) * B * m2K s := by
          dsimp only [m2K]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjK : ((j : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) :=
            by exact_mod_cast (Finset.mem_Icc.1 hj).2
          have hnn_jx := hnn s hs'' j x
          have hGle := hG.le x y
          have hGnn := hG.nonneg x y
          calc ((j : ℕ) : ℝ) ^ 3 * G x y * lam s j x
              = ((j : ℕ) : ℝ) * G x y * (((j : ℕ) : ℝ) ^ 2 * lam s j x) := by ring
            _ ≤ ((K : ℕ) : ℝ) * B * (((j : ℕ) : ℝ) ^ 2 * lam s j x) := by gcongr
        exact mul_le_mul hsum_j_le (hm1_le s hs'' y)
          (localMoment_nonneg fun z ↦ hnn s hs'' z y) (by positivity)
      refine (hm1_sum.mul_left (((K : ℕ) : ℝ) * B * m2K s)).of_nonneg_of_le (fun y ↦ ?_) h_le_y
      exact Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun z ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hG.nonneg x y)) (hnn s hs'' j x)) (hnn s hs'' z y)
    have hm2K'_eq : m2K' s =
        ∑' y : S,
          ((∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
                G x y * lam s j x * lam s z y) -
          ∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) *
              G x y * lam s j x * lam s z y) := by
      dsimp [m2K']
      simp_rw [spatialCoagRHS_def, mul_sub, Finset.sum_sub_distrib, hgain, hloss]
      exact (hgain_sum_y.tsum_sub hloss_sum_y).symm
    have hpt_y (y : S) :
        ((∑ j ∈ Finset.Icc (1 : ℕ+) K,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
            (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
              G x y * lam s j x * lam s z y) -
        ∑ j ∈ Finset.Icc (1 : ℕ+) K,
          ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
        B * m2K s * localMoment lam 2 y s := by
      have hloss_ge :
          (∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          ∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hzs : Summable fun z : ℕ+ ↦
            ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y :=
          ((hsol.2.2.1 s hs' x y).mul_left (((j : ℕ) : ℝ) ^ (2 + 1) * lam s j x)).congr
            fun z ↦ by ring
        exact hzs.sum_le_tsum _ fun z _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (hG.nonneg x y)) (hnn s hs'' j x)) (hnn s hs'' z y)
      have hdiff_y :
          (∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              (((j + z : ℕ+) : ℕ) : ℝ) ^ (2 - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
                G x y * lam s j x * lam s z y) -
          (∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              ((j : ℕ) : ℝ) ^ (2 + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) =
          ∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 2 * G x y * lam s j x * lam s z y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hjz : (((j + z : ℕ+) : ℕ) : ℝ) = ((j : ℕ) : ℝ) + ((z : ℕ) : ℝ) := by
          push_cast; rfl
        have hsub : (2 - 1 : ℕ) = 1 := rfl
        rw [hsub, pow_one, hjz]
        ring
      have hle_full :
          (∑ j ∈ Finset.Icc (1 : ℕ+) K,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) K).filter (fun z : ℕ+ ↦ j + z ≤ K),
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 2 * G x y * lam s j x * lam s z y) ≤
          B * m2K s * localMoment lam 2 y s := by
        have hm2y_sum := (localMomentENN_lt_top_iff (fun z ↦ hnn s hs'' z y)).1
          (ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs'').ne y)
        calc _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) K, ∑ z ∈ Finset.Icc (1 : ℕ+) K,
                B * (((j : ℕ) : ℝ) ^ 2 * lam s j x) * (((z : ℕ) : ℝ) ^ 2 * lam s z y) :=
              Finset.sum_le_sum fun j _ ↦
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦ by
                  have := hnn s hs'' j x; have := hnn s hs'' z y; have := hG.nonneg x y
                  positivity).trans (Finset.sum_le_sum fun z _ ↦ by
                    have := hnn s hs'' j x; have := hnn s hs'' z y; have := hG.le x y
                    have : ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 2 * G x y * lam s j x * lam s z y ≤
                        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 2 * B * lam s j x * lam s z y := by
                      gcongr
                    exact this.trans_eq (by ring))
          _ = B * m2K s * ∑ z ∈ Finset.Icc (1 : ℕ+) K, ((z : ℕ) : ℝ) ^ 2 * lam s z y := by
              dsimp only [m2K]
              rw [mul_assoc B _ _, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ ≤ B * m2K s * localMoment lam 2 y s := by
              gcongr
              · have : 0 ≤ m2K s := Finset.sum_nonneg fun j _ ↦
                  mul_nonneg (by positivity) (hnn s hs'' j x)
                exact mul_nonneg hB_nn this
              · rw [localMoment_def]
                exact hm2y_sum.sum_le_tsum _ fun z _ ↦ mul_nonneg (by positivity) (hnn s hs'' z y)
      linarith
    rw [hm2K'_eq]
    calc _ ≤ ∑' y : S, B * m2K s * localMoment lam 2 y s :=
          (hgain_sum_y.sub hloss_sum_y).tsum_le_tsum hpt_y (hglob2.mul_left _)
      _ = B * m2K s * globalMoment lam 2 s := by
          rw [globalMoment_def, hglob2.tsum_mul_left]
      _ = B * globalMoment lam 2 s * m2K s := by ring
  let M_K : ℝ := ((K : ℕ) : ℝ) ^ 3 * (2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0) + 1
  have hM_K_pos : 0 < M_K := by
    have : 0 ≤ localMoment lam 1 x 0 := localMoment_nonneg fun k ↦ hnn 0 ⟨le_rfl, hT₀⟩ k x
    have : 0 ≤ globalMoment lam 1 0 := globalMoment_nonneg fun k y ↦ hnn 0 ⟨le_rfl, hT₀⟩ k y
    positivity
  let M_K_nn : ℝ≥0 := ⟨M_K, hM_K_pos.le⟩
  have hm2K_lip : LipschitzOnWith M_K_nn m2K (Icc 0 t) := by
    refine (convex_Icc 0 t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hm2K_der fun s hs ↦ ?_
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, (hs.2.trans ht.2).trans_lt hT⟩
    have hs'' : s ∈ Icc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
    have hrhs_le (k : ℕ+) (hk : k ∈ Finset.Icc (1 : ℕ+) K) :
        |spatialCoagRHS G lam s k x| ≤
          2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
      have hm1_y (y : S) : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) ^ 1 * lam s z y := by
        have h2 := (localMomentENN_lt_top_iff (fun z ↦ hnn s hs'' z y)).1
          (ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs'').ne y)
        simpa only [pow_one] using h2.of_nonneg_of_le
          (fun z ↦ mul_nonneg (by positivity) (hnn s hs'' z y))
          fun z ↦ mul_le_mul_of_nonneg_right
            (by have := z.pos; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (z : ℕ))
            (hnn s hs'' z y)
      have hloss_nn : 0 ≤ spatialCoagLoss G lam s k x := by
        rw [spatialCoagLoss_def]
        exact mul_nonneg (mul_nonneg (by positivity) (hnn s hs'' k x))
          (tsum_nonneg fun y ↦ tsum_nonneg fun z ↦
            mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn s hs'' z y))
      have hloss_le : spatialCoagLoss G lam s k x ≤
          B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
        rw [spatialCoagLoss_def]
        have hk_le : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x 0 := by
          have h1 : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x s := by
            rw [localMoment_def]
            simpa only [pow_one] using (hm1_y x).le_tsum k
              fun z _ ↦ mul_nonneg (by positivity) (hnn s hs'' z x)
          exact h1.trans (hm1_le s hs'' x)
        have hq_le : (∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y) ≤
            B * globalMoment lam 1 0 := by
          rw [globalMoment_def, ← hm1_sum.tsum_mul_left B]
          refine (hsol.2.2.2.1 s hs' x).tsum_le_tsum (fun y ↦ ?_) (hm1_sum.mul_left B)
          have heq_y : (∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y) =
              G x y * localMoment lam 1 y s := by
            rw [localMoment_def, ← (hm1_y y).tsum_mul_left (G x y)]
            refine tsum_congr fun z ↦ ?_; simp only [pow_one]; ring
          rw [heq_y]
          exact mul_le_mul (hG.le x y) (hm1_le s hs'' y)
            (localMoment_nonneg fun z ↦ hnn s hs'' z y) hB_nn
        calc ((k : ℕ) : ℝ) * lam s k x *
              ∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y
            ≤ localMoment lam 1 x 0 * (B * globalMoment lam 1 0) :=
              mul_le_mul hk_le hq_le
                (tsum_nonneg fun y ↦ tsum_nonneg fun z ↦
                  mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hnn s hs'' z y))
                (localMoment_nonneg fun z ↦ hnn 0 ⟨le_rfl, hT₀⟩ z x)
          _ = B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by ring
      have hgain_nn : 0 ≤ spatialCoagGain G lam s k x := by
        rw [spatialCoagGain_def]
        exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (hG.nonneg x y)) (hnn s hs'' j x)) (hnn s hs'' (k - j) y)
      have hgain_le : spatialCoagGain G lam s k x ≤
          B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
        rw [spatialCoagGain_def, globalMoment_def,
          ← hm1_sum.tsum_mul_left (B * localMoment lam 1 x 0)]
        refine (hsol.2.1 s hs' k x).tsum_le_tsum (fun y ↦ ?_) (hm1_sum.mul_left _)
        have hpt (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) :
            (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              G x y * lam s j x * lam s (k - j) y ≤
            B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
          rw [Finset.mem_Ico] at hj
          have hdiv : ((j : ℕ) : ℝ) / ((k : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).2 (by exact_mod_cast hj.2.le)
          have hsub_le : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y 0 := by
            have h1 : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y s := by
              rw [localMoment_def]
              simpa only [pow_one] using (hm1_y y).le_tsum (k - j)
                fun z _ ↦ mul_nonneg (by positivity) (hnn s hs'' z y)
            exact h1.trans (hm1_le s hs'' y)
          calc _ ≤ 1 * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                  B * lam s j x * lam s (k - j) y := by
                have := hnn s hs'' j x; have := hnn s hs'' (k - j) y; have := hG.nonneg x y
                have hGle := hG.le x y
                gcongr
            _ = B * (((j : ℕ) : ℝ) * lam s j x) *
                  ((((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y) := by ring
            _ ≤ B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
                gcongr
                exact mul_nonneg hB_nn (mul_nonneg (by positivity) (hnn s hs'' j x))
        calc (∑ j ∈ Finset.Ico (1 : ℕ+) k,
              (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lam s j x * lam s (k - j) y)
            ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) k,
                B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 :=
              Finset.sum_le_sum hpt
          _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x) *
                localMoment lam 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
              have hsum_j : (∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x) ≤
                  localMoment lam 1 x 0 := by
                have h1 : (∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x) ≤
                    localMoment lam 1 x s := by
                  rw [localMoment_def]
                  simpa only [pow_one] using (hm1_y x).sum_le_tsum (Finset.Ico (1 : ℕ+) k)
                    fun j _ ↦ mul_nonneg (by positivity) (hnn s hs'' j x)
                exact h1.trans (hm1_le s hs'' x)
              gcongr; exact localMoment_nonneg fun z ↦ hnn 0 ⟨le_rfl, hT₀⟩ z y
      rw [spatialCoagRHS_def]
      calc |spatialCoagGain G lam s k x - spatialCoagLoss G lam s k x|
          ≤ |spatialCoagGain G lam s k x| + |spatialCoagLoss G lam s k x| := abs_sub _ _
        _ = spatialCoagGain G lam s k x + spatialCoagLoss G lam s k x := by
            rw [abs_of_nonneg hgain_nn, abs_of_nonneg hloss_nn]
        _ ≤ 2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by linarith
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnNorm, Real.norm_eq_abs]
    change |m2K' s| ≤ M_K
    have hsum_abs : |m2K' s| ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K,
        ((k : ℕ) : ℝ) ^ 2 * |spatialCoagRHS G lam s k x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcard : ((Finset.Icc (1 : ℕ+) K).card : ℝ) ≤ (K : ℕ) := by
      have hsub : (Finset.Icc (1 : ℕ+) K).card ≤ (K : ℕ) := by
        calc (Finset.Icc (1 : ℕ+) K).card
            = ((Finset.Icc (1 : ℕ+) K).image (fun k : ℕ+ ↦ (k : ℕ))).card :=
              (Finset.card_image_of_injective _ PNat.coe_injective).symm
          _ ≤ (Finset.Icc 1 (K : ℕ)).card := by
              refine Finset.card_le_card fun n hn ↦ ?_
              rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
              rw [Finset.mem_Icc] at hk ⊢
              exact ⟨hk.1, hk.2⟩
          _ = (K : ℕ) := by simp
      exact_mod_cast hsub
    calc |m2K' s| ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) K,
            ((k : ℕ) : ℝ) ^ 2 * |spatialCoagRHS G lam s k x| := hsum_abs
      _ ≤ ∑ _k ∈ Finset.Icc (1 : ℕ+) K,
            ((K : ℕ) : ℝ) ^ 2 * (2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkK : ((k : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.1 hk).2
            exact mul_le_mul (by nlinarith) (hrhs_le k hk) (abs_nonneg _) (by positivity)
      _ = ((Finset.Icc (1 : ℕ+) K).card : ℝ) *
            (((K : ℕ) : ℝ) ^ 2 * (2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0)) := by
          simp
      _ ≤ ((K : ℕ) : ℝ) *
            (((K : ℕ) : ℝ) ^ 2 * (2 * B * localMoment lam 1 x 0 * globalMoment lam 1 0)) := by
          gcongr
          have : 0 ≤ localMoment lam 1 x 0 := localMoment_nonneg fun z ↦ hnn 0 ⟨le_rfl, hT₀⟩ z x
          have : 0 ≤ globalMoment lam 1 0 := globalMoment_nonneg fun z y ↦ hnn 0 ⟨le_rfl, hT₀⟩ z y
          positivity
      _ ≤ M_K := by dsimp [M_K]; linarith
  have hm2K_ac : AbsolutelyContinuousOnInterval m2K 0 t :=
    (uIcc_of_le ht.1 ▸ hm2K_lip).absolutelyContinuousOnInterval
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-I r) * m2K r
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t := hexpI_ac.mul hm2K_ac
  have hψ_deriv_ae : ∀ᵐ s ∂volume, s ∈ Icc 0 t → deriv ψ s ≤ 0 := by
    have hae_I := hM2_int.ae_hasDerivAt_integral
    have hae_ne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hae_net : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hae_I, hae_ne0, hae_net] with s hsI hs0 hst hs_mem
    have hs_ioo : s ∈ Ioo 0 t := ⟨lt_of_le_of_ne hs_mem.1 hs0.symm, lt_of_le_of_ne hs_mem.2 hst⟩
    have hI_der : HasDerivAt I (B * globalMoment lam 2 s) s :=
      hsI (uIoc_subset_uIcc (uIoc_of_le ht.1 ▸ ⟨hs_ioo.1, hs_ioo.2.le⟩)) 0 left_mem_uIcc
    have hm_der : HasDerivAt m2K (m2K' s) s :=
      (hm2K_der s hs_mem).hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
    have hI_neg : HasDerivAt (fun r ↦ -I r) (-(B * globalMoment lam 2 s)) s := hI_der.neg
    have hψ_der : HasDerivAt ψ
        (Real.exp (-I s) * (m2K' s - B * globalMoment lam 2 s * m2K s)) s :=
      (hI_neg.exp.mul hm_der).congr_deriv (by ring)
    rw [hψ_der.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.2 (hm2K_ineq s hs_mem))
  have hψ_int_le : ψ t - ψ 0 ≤ 0 := by
    rw [← hψ_ac.integral_deriv_eq_sub, ← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    change ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ -deriv ψ s
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hψ_deriv_ae] with s hs hs_icc
    exact neg_nonneg.2 (hs hs_icc)
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hψ0 : ψ 0 = m2K 0 := by simp [ψ, hI0]
  rw [hψ0] at hψ_int_le
  have hm2K_le : m2K t ≤ m2K 0 * Real.exp (I t) := by
    calc m2K t = Real.exp (I t) * ψ t := by
          dsimp [ψ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (I t) * m2K 0 := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = m2K 0 * Real.exp (I t) := by ring
  refine hm2K_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [localMoment_def]
  have hm2_0_sum := (localMomentENN_lt_top_iff (fun k ↦ hnn 0 ⟨le_rfl, hT₀⟩ k x)).1
    (ENNReal.lt_top_of_tsum_ne_top (hM2_fin 0 ⟨le_rfl, hT₀⟩).ne x)
  exact hm2_0_sum.sum_le_tsum _ fun k _ ↦ mul_nonneg (by positivity) (hnn 0 ⟨le_rfl, hT₀⟩ k x)

lemma m2Barrier_continuousOn {B M20 T₀ : ℝ} (hB : 0 ≤ B) (hM : 0 < M20)
    (hT₀_lt : ENNReal.ofReal T₀ < preGelThreshold B M20) :
    ContinuousOn (m2Barrier B M20) (Icc 0 T₀) := by
  change ContinuousOn (fun s ↦ m2Barrier B M20 s) (Icc 0 T₀)
  dsimp [m2Barrier]; split_ifs with hB0
  · exact continuousOn_const
  · refine continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun s hs ↦ ?_
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have ht_real : T₀ < (B * M20)⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 (mul_pos hBpos hM))).1
        (by simpa [preGelThreshold, hB0] using hT₀_lt)
    have hs_real : s < (B * M20)⁻¹ := hs.2.trans_lt ht_real
    have hmul : B * M20 * s < 1 := by
      calc B * M20 * s < (B * M20) * (B * M20)⁻¹ :=
            mul_lt_mul_of_pos_left hs_real (mul_pos hBpos hM)
        _ = 1 := mul_inv_cancel₀ (mul_pos hBpos hM).ne'
    exact ne_of_gt (sub_pos.2 hmul)

end SpatialGlobal

end Coagulation
