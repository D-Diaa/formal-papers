module

public import PaperLib.Analysis.Coagulation.SpatialGlobal
public import PaperLib.Analysis.Coagulation.SpatialLocal

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Fourth-Moment Gr\"onwall Propagation for Spatial Multiplicative Coagulation

This module proves global fourth-moment Gr\"onwall propagation for classical solutions of the
discrete spatial multiplicative Smoluchowski coagulation system with bounded nonnegative kernel
$0 \le G(x, y) \le B$: under local boundedness of $M_2$ and finite initial moments $M_1(0) < \infty$
and $M_4(0) < \infty$, the global fourth moment satisfies
$M_4(t) \le M_4(0) \exp\bigl(7 B \int_0^t M_2(s)\,ds\bigr) < \infty$ on $[0, T_1)$, preventing
fourth-moment blow-up prior to second-moment gelation.

## Main declarations

* `Coagulation.preGelThreshold_pos`, `Coagulation.m2Barrier_le_of_le`: positivity and monotonicity
  bounds for `Coagulation.preGelThreshold` and `Coagulation.m2Barrier`.
* `Coagulation.globalMomentENN_four_le`, `Coagulation.globalMoment_four_le`: global fourth-moment
  Gr\"onwall propagation on $[0, T_1)$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section SpatialMaximal

variable {S : Type*}

lemma preGelThreshold_pos {B M20 : ℝ} (hB : 0 ≤ B) (hM : 0 < M20) :
    0 < preGelThreshold B M20 := by
  rw [preGelThreshold_def]
  split_ifs with hB0
  · exact ENNReal.zero_lt_top
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    exact ENNReal.ofReal_pos.2 (inv_pos.2 (mul_pos hBpos hM))

lemma m2Barrier_le_of_le {B M20 T₀ t : ℝ} (hB : 0 ≤ B) (hM : 0 < M20)
    (htT : t ≤ T₀) (hT₀_lt : ENNReal.ofReal T₀ < preGelThreshold B M20) :
    m2Barrier B M20 t ≤ m2Barrier B M20 T₀ :=
  m2Barrier_mono hB hM htT hT₀_lt

/-! ### Section 1: Fourth-Moment Grönwall Propagation -/

private noncomputable def cutLocMom4 (lam : ℝ → ℕ+ → S → ℝ) (m : ℕ) (N : ℕ+)
    (x : S) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ m * lam s i x

private noncomputable def cutGlobMom4 (lam : ℝ → ℕ+ → S → ℝ) (m : ℕ) (N : ℕ+)
    (s : ℝ) : ℝ :=
  ∑' x : S, cutLocMom4 lam m N x s

private lemma cutLocMom4_le_localMoment {lam : ℝ → ℕ+ → S → ℝ} {m : ℕ} {N : ℕ+}
    {x : S} {s : ℝ} (hnn : ∀ i : ℕ+, 0 ≤ lam s i x) (hfin : localMomentENN lam m x s < ⊤) :
    cutLocMom4 lam m N x s ≤ localMoment lam m x s := by
  have hs := (localMomentENN_lt_top_iff hnn).1 hfin
  exact hs.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦ mul_nonneg (by positivity) (hnn i)

private lemma cutLocMom4_le_pow_mul {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC1_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤) {m : ℕ} (hm : 1 ≤ m) (N : ℕ+)
    (x : S) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    cutLocMom4 lam m N x s ≤ ((N : ℕ) : ℝ) ^ (m - 1) * localMoment lam 1 x 0 := by
  have hm1x := localMoment_one_le_init hsol hG hIC1_loc hs x
  have hm1xs : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i x := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 hm1x.1
  calc cutLocMom4 lam m N x s
      = ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) * lam s k x) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((N : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) * lam s k x) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hkN : ((k : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hk.2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkN _)
          (mul_nonneg (by positivity) (hsol.1 s hs k x))
    _ = ((N : ℕ) : ℝ) ^ (m - 1) * ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) * lam s k x := by
        rw [← Finset.mul_sum]
    _ ≤ ((N : ℕ) : ℝ) ^ (m - 1) * localMoment lam 1 x 0 := by
        have h1 : ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) * lam s k x ≤
            localMoment lam 1 x s := by
          rw [localMoment_def]
          simpa only [pow_one] using hm1xs.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun k _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs k x)
        exact mul_le_mul_of_nonneg_left (h1.trans hm1x.2) (by positivity)

private lemma summable_cutLocMom4 {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) {m : ℕ} (hm : 1 ≤ m) (N : ℕ+)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    Summable fun x : S ↦ cutLocMom4 lam m N x s := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  exact Summable.of_nonneg_of_le
    (fun x ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs k x))
    (fun x ↦ cutLocMom4_le_pow_mul hsol hG hIC_loc hm N x hs)
    (hIC_sum.mul_left (((N : ℕ) : ℝ) ^ (m - 1)))

private lemma norm_sum_cutRHS4_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (N : ℕ+) {s : ℝ} (hs : s ∈ Ico 0 T₁) (x : S) :
    ‖∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x‖ ≤
      ((N : ℕ) : ℝ) ^ 5 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hIC_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  have hm1_nn : 0 ≤ localMoment lam 1 x 0 := localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x
  have hM1_nn : 0 ≤ globalMoment lam 1 0 := globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
  have hcard : (Finset.Icc (1 : ℕ+) N).card ≤ (N : ℕ) := by
    calc (Finset.Icc (1 : ℕ+) N).card
        = ((Finset.Icc (1 : ℕ+) N).image PNat.val).card :=
          (Finset.card_image_of_injective _ PNat.coe_injective).symm
      _ ≤ (Finset.Icc 1 (N : ℕ)).card := Finset.card_le_card fun n hn ↦ by
          rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1, hk.2⟩
      _ = (N : ℕ) := by simp
  have hrhs (k : ℕ+) : ‖spatialCoagRHS G lam s k x‖ ≤
      2 * B * globalMoment lam 1 0 * localMoment lam 1 x 0 := by
    have hm1_x := localMoment_one_le_init hsol hG.1 hIC_loc hs x
    have hm1_xs : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i x := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 hm1_x.1
    have hgain_nn : 0 ≤ spatialCoagGain G lam s k x := by
      rw [spatialCoagGain_def]
      exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
          (hsol.1 s hs j x)) (hsol.1 s hs (k - j) y)
    have hloss_nn : 0 ≤ spatialCoagLoss G lam s k x := by
      rw [spatialCoagLoss_def]
      exact mul_nonneg (mul_nonneg (by positivity) (hsol.1 s hs k x))
        (tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
          mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs j y))
    have hgain_le : spatialCoagGain G lam s k x ≤
        B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
      rw [spatialCoagGain_def, globalMoment_def,
        ← hIC_sum.tsum_mul_left (B * localMoment lam 1 x 0)]
      refine (hsol.2.1 s hs k x).tsum_le_tsum (fun y ↦ ?_) (hIC_sum.mul_left _)
      have hm1_y := localMoment_one_le_init hsol hG.1 hIC_loc hs y
      have hm1_ys : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i y := by
        simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i y)).1 hm1_y.1
      calc (∑ j ∈ Finset.Ico (1 : ℕ+) k,
            (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              G x y * lam s j x * lam s (k - j) y)
          ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) k,
              B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hjk : ((j : ℕ) : ℝ) / ((k : ℕ) : ℝ) ≤ 1 :=
              (div_le_one (by positivity)).2 (Nat.cast_le.2 hj.2.le)
            have hkj_le : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y 0 := by
              have h1 : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y s := by
                rw [localMoment_def]
                simpa only [pow_one] using hm1_ys.le_tsum (k - j) fun i _ ↦
                  mul_nonneg (by positivity) (hsol.1 s hs i y)
              exact h1.trans hm1_y.2
            calc (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
                  (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                  G x y * lam s j x * lam s (k - j) y
                ≤ 1 * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                    B * lam s j x * lam s (k - j) y := by
                  have := hG.le x y; have := hG.nonneg x y
                  have := hsol.1 s hs j x; have := hsol.1 s hs (k - j) y
                  gcongr
              _ = B * (((j : ℕ) : ℝ) * lam s j x) *
                    ((((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y) := by ring
              _ ≤ B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
                  gcongr; exact mul_nonneg hB0 (mul_nonneg (by positivity) (hsol.1 s hs j x))
        _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x) *
              localMoment lam 1 y 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
            have hsum_j : ∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x ≤
                localMoment lam 1 x 0 := by
              have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x ≤
                  localMoment lam 1 x s := by
                rw [localMoment_def]
                simpa only [pow_one] using hm1_xs.sum_le_tsum (Finset.Ico (1 : ℕ+) k) fun j _ ↦
                  mul_nonneg (by positivity) (hsol.1 s hs j x)
              exact h1.trans hm1_x.2
            have hmy0 : 0 ≤ localMoment lam 1 y 0 :=
              localMoment_nonneg (k := 1) fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
            gcongr
    have hloss_le : spatialCoagLoss G lam s k x ≤
        B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
      rw [spatialCoagLoss_def]
      have hk_le : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x 0 := by
        have h1 : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x s := by
          rw [localMoment_def]
          simpa only [pow_one] using hm1_xs.le_tsum k fun i _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs i x)
        exact h1.trans hm1_x.2
      have hsum_y : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) ≤
          B * globalMoment lam 1 0 := by
        rw [globalMoment_def, ← hIC_sum.tsum_mul_left B]
        refine (hsol.2.2.2.1 s hs x).tsum_le_tsum (fun y ↦ ?_) (hIC_sum.mul_left B)
        have hm1_y := localMoment_one_le_init hsol hG.1 hIC_loc hs y
        have hm1_ys : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam s j y := by
          simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i y)).1 hm1_y.1
        have hrew : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) =
            G x y * localMoment lam 1 y s := by
          rw [localMoment_def]; simp_rw [pow_one, ← hm1_ys.tsum_mul_left (G x y)]
          exact tsum_congr fun j ↦ by ring
        rw [hrew]
        exact mul_le_mul (hG.le x y) hm1_y.2 (localMoment_nonneg fun i ↦ hsol.1 s hs i y) hB0
      calc ((k : ℕ) : ℝ) * lam s k x * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y
          ≤ localMoment lam 1 x 0 * (B * globalMoment lam 1 0) :=
            mul_le_mul hk_le hsum_y
              (tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
                mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs j y))
              hm1_nn
        _ = B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by ring
    rw [spatialCoagRHS_def, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x‖
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ‖((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (1 : ℕ+) N,
          ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hkN : ((k : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hk.2
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        calc ((k : ℕ) : ℝ) ^ 4 * ‖spatialCoagRHS G lam s k x‖
            ≤ ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0 * localMoment lam 1 x 0) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hkN 4) (hrhs k) (norm_nonneg _)
                (by positivity)
          _ = ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
              ring
    _ = ((Finset.Icc (1 : ℕ+) N).card : ℝ) *
          (((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℕ) : ℝ) *
          (((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0) := by
        have hcard' : ((Finset.Icc (1 : ℕ+) N).card : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hcard
        have hnn : 0 ≤ ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) *
            localMoment lam 1 x 0 := by positivity
        exact mul_le_mul_of_nonneg_right hcard' hnn
    _ = ((N : ℕ) : ℝ) ^ 5 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by ring

private lemma hasDerivWithinAt_cutGlobMom4 {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (N : ℕ+) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T₁) :
    HasDerivWithinAt (cutGlobMom4 lam 4 N)
      (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam t₀ k x)
      (Ico 0 T₁) t₀ := by
  have hT₁ : 0 < T₁ := ht₀.1.trans_lt ht₀.2
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  have hunif (T : ℝ) (hT : T ∈ Ico 0 T₁) :
      HasSumUniformlyOn
        (fun x s ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x)
        (fun s ↦ ∑' x : S,
          ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x)
        (Icc 0 T) := by
    by_cases hS : IsEmpty S
    · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Eventually.of_forall fun F s _ ↦ ?_
      have hF0 : F = ∅ := Finset.eq_empty_of_isEmpty F
      simp [hF0, hε]
    · rw [not_isEmpty_iff] at hS
      let C : ℝ := ((N : ℕ) : ℝ) ^ 5 * (2 * B * globalMoment lam 1 0)
      refine HasSumUniformlyOn.of_norm_le_summable (u := fun x ↦ C * localMoment lam 1 x 0)
        (hIC_sum.mul_left C) fun x s hs ↦
        norm_sum_cutRHS4_le hsol hG hIC1 N ⟨hs.1, hs.2.trans_lt hT.2⟩ x
  refine hasDerivWithinAt_Ico_of_hasSumUniformlyOn ht₀ hunif (fun x s hs ↦ ?_) fun s hs ↦
    (summable_cutLocMom4 hsol hG.1 hIC1 (by omega) N hs).hasSum
  exact HasDerivWithinAt.fun_sum fun k _ ↦ (hsol.2.2.2.2 s hs k x).const_mul _

private lemma deriv_cutGlobMom4_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (N : ℕ+) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x) ≤
      7 * B * globalMoment lam 2 s * cutGlobMom4 lam 4 N s := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  have hM2_loc : ∀ x, localMomentENN lam 2 x s < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs).ne x
  have hcut_sum (m : ℕ) (hm : 1 ≤ m) :
      Summable fun x : S ↦ cutLocMom4 lam m N x s :=
    summable_cutLocMom4 hsol hG.1 hIC1 hm N hs
  have hM2_N_le : cutGlobMom4 lam 2 N s ≤ globalMoment lam 2 s := by
    have hM2_sum := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 s hs i x)).1
      (hM2_fin s hs)).2
    exact (hcut_sum 2 (by omega)).tsum_le_tsum
      (fun x ↦ cutLocMom4_le_localMoment (fun k ↦ hsol.1 s hs k x) (hM2_loc x)) hM2_sum
  have hx_le (x : S) :
      (∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x) ≤
        B * ((9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutGlobMom4 lam 2 N s +
          (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutGlobMom4 lam 4 N s) := by
    simp only [spatialCoagRHS_def, mul_sub, Finset.sum_sub_distrib]
    rw [sum_Icc_pow_mul_spatialCoagGain hsol hs (by decide) N x,
      sum_Icc_pow_mul_spatialCoagLoss hsol hs 4 N x]
    have hgain_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          (((j + z : ℕ+) : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
            G x y * lam s j x * lam s z y := by
      have hterm (k : ℕ+) (y : S) :
          ((k : ℕ) : ℝ) ^ 4 * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
            (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              G x y * lam s j x * lam s (k - j) y =
            ∑ j ∈ Finset.Ico (1 : ℕ+) k,
              ((k : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) *
                G x y * lam s j x * lam s (k - j) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
        field_simp
      refine (hasSum_sum fun k (_ : k ∈ Finset.Icc (1 : ℕ+) N) ↦
          ((hsol.2.1 s hs k x).mul_left (((k : ℕ) : ℝ) ^ 4)).hasSum).summable.congr fun y ↦ ?_
      simp_rw [hterm _ y]
      have hsum_rel : ∀ k ∈ Finset.Icc (1 : ℕ+) N,
          (∑ j ∈ Finset.Ico (1 : ℕ+) k,
            ((k : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) *
              G x y * lam s j x * lam s (k - j) y) =
          ∑ j ∈ Finset.Ico (1 : ℕ+) k,
            (((j + (k - j) : ℕ+) : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 *
              (((k - j : ℕ+) : ℕ) : ℝ) * G x y * lam s j x * lam s (k - j) y := by
        intro k _
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        simp_rw [PNat.add_sub_of_lt hj.2]
      rw [Finset.sum_congr rfl hsum_rel, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p : Σ _ : ℕ+, ℕ+ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ+, ℕ+))
        (fun q : Σ _ : ℕ+, ℕ+ ↦ (⟨q.1 + q.2, q.1⟩ : Σ _ : ℕ+, ℕ+))
        (fun ⟨i, j⟩ hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨one_le, hp.2.2.le.trans hp.1.2⟩,
            ⟨one_le, (PNat.sub_le i j).trans hp.1.2⟩, ?_⟩
          change j + (i - j) ≤ N; rw [PNat.add_sub_of_lt hp.2.2]; exact hp.1.2)
        (fun ⟨j, z⟩ hq ↦ by
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hq
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
          exact ⟨⟨one_le, hq.2.2⟩, ⟨one_le, PNat.lt_add_right j z⟩⟩)
        (fun ⟨i, j⟩ hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_Ico] at hp
          ext; · simp only [PNat.add_sub_of_lt hp.2.2]
          · rfl)
        (fun ⟨j, z⟩ _ ↦ by
          ext; · rfl
          · simp only [add_comm j z, PNat.add_sub])
        (fun _ _ ↦ rfl)
    have hloss_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine (hasSum_sum fun j (_ : j ∈ Finset.Icc (1 : ℕ+) N) ↦
          ((hsol.2.2.2.1 s hs x).mul_left (((j : ℕ) : ℝ) ^ 5 * lam s j x)).hasSum).summable.congr
        fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (hsol.2.2.1 s hs x y).tsum_mul_left (((j : ℕ) : ℝ) ^ 5 * lam s j x)]
      exact tsum_congr fun z ↦ by ring
    have hloss_ge (y : S) :
        (∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
            ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          ∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hzs : Summable fun z : ℕ+ ↦
          ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y :=
        ((hsol.2.2.1 s hs x y).mul_left (((j : ℕ) : ℝ) ^ 5 * lam s j x)).congr fun z ↦ by ring
      exact hzs.sum_le_tsum _ fun z _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hG.nonneg x y)) (hsol.1 s hs j x)) (hsol.1 s hs z y)
    have hdiff_le (y : S) :
        ((∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
            (((j + z : ℕ+) : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
              G x y * lam s j x * lam s z y) -
          ∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          B * ((9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutLocMom4 lam 2 N y s +
            (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutLocMom4 lam 4 N y s) := by
      have hsub1 :
          ((∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
              (((j + z : ℕ+) : ℕ) : ℝ) ^ 3 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
                G x y * lam s j x * lam s z y) -
            ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 5 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
                (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                  3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
                  ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
                  G x y * lam s j x * lam s z y := by
        refine (sub_le_sub_left (hloss_ge y) _).trans_eq ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hjz : (((j + z : ℕ+) : ℕ) : ℝ) = ((j : ℕ) : ℝ) + ((z : ℕ) : ℝ) := by norm_cast
        simp only [hjz]
        ring
      have hdrop :
          (∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
              (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
                G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
              (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
                G x y * lam s j x * lam s z y :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun z _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
            (hsol.1 s hs j x)) (hsol.1 s hs z y)
      have hG_le :
          (∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
            (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
              3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
              G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
              B * ((9 / 2 : ℝ) * (((j : ℕ) : ℝ) ^ 4 * lam s j x) *
                  (((z : ℕ) : ℝ) ^ 2 * lam s z y) +
                (5 / 2 : ℝ) * (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
                  (((z : ℕ) : ℝ) ^ 4 * lam s z y)) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        have hsq : 2 * (((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3) ≤
            ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 + ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4 := by
          nlinarith [sq_nonneg (((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) -
            ((j : ℕ) : ℝ) * ((z : ℕ) : ℝ) ^ 2)]
        have hpoly : 3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
            3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4 ≤
            (9 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
            (5 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4 := by linarith
        have hnn_ljz : 0 ≤ G x y * lam s j x * lam s z y :=
          mul_nonneg (mul_nonneg (hG.nonneg x y) (hsol.1 s hs j x)) (hsol.1 s hs z y)
        calc (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
              3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) * G x y * lam s j x * lam s z y
            = (3 * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                3 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 3 +
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) * (G x y * lam s j x * lam s z y) := by
              ring
          _ ≤ ((9 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                (5 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
                (G x y * lam s j x * lam s z y) :=
              mul_le_mul_of_nonneg_right hpoly hnn_ljz
          _ ≤ ((9 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) ^ 2 +
                (5 / 2 : ℝ) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 4) *
                (B * lam s j x * lam s z y) := by
              have := hG.le x y; have := hsol.1 s hs j x; have := hsol.1 s hs z y
              gcongr
          _ = B * ((9 / 2 : ℝ) * (((j : ℕ) : ℝ) ^ 4 * lam s j x) *
                (((z : ℕ) : ℝ) ^ 2 * lam s z y) +
              (5 / 2 : ℝ) * (((j : ℕ) : ℝ) ^ 2 * lam s j x) *
                (((z : ℕ) : ℝ) ^ 4 * lam s z y)) := by ring
      refine (hsub1.trans (hdrop.trans hG_le)).trans_eq ?_
      dsimp only [cutLocMom4]
      simp only [Finset.mul_sum, Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.sum_comm]
    rw [← hgain_y.tsum_sub hloss_y]
    have hsum_inner : Summable fun y : S ↦
        (9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutLocMom4 lam 2 N y s +
          (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutLocMom4 lam 4 N y s :=
      ((hcut_sum 2 (by omega)).mul_left _).add ((hcut_sum 4 (by omega)).mul_left _)
    refine ((hgain_y.sub hloss_y).tsum_le_tsum hdiff_le (hsum_inner.mul_left B)).trans_eq ?_
    rw [hsum_inner.tsum_mul_left B,
      ((hcut_sum 2 (by omega)).mul_left _).tsum_add ((hcut_sum 4 (by omega)).mul_left _),
      (hcut_sum 2 (by omega)).tsum_mul_left, (hcut_sum 4 (by omega)).tsum_mul_left]
    rfl
  have hsum_lhs : Summable fun x : S ↦
      ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x :=
    Summable.of_norm_bounded (hIC_sum.mul_left (((N : ℕ) : ℝ) ^ 5 * (2 * B * globalMoment lam 1 0)))
      fun x ↦ norm_sum_cutRHS4_le hsol hG hIC1 N hs x
  have hsum_inner_x : Summable fun x : S ↦
      (9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutGlobMom4 lam 2 N s +
        (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutGlobMom4 lam 4 N s :=
    (((hcut_sum 4 (by omega)).mul_left (9 / 2 : ℝ)).mul_right _ |>.congr (fun x ↦ by ring)).add
      (((hcut_sum 2 (by omega)).mul_left (5 / 2 : ℝ)).mul_right _ |>.congr (fun x ↦ by ring))
  calc (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x)
      ≤ ∑' x : S, B * ((9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutGlobMom4 lam 2 N s +
          (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutGlobMom4 lam 4 N s) :=
        hsum_lhs.tsum_le_tsum hx_le (hsum_inner_x.mul_left B)
    _ = 7 * B * cutGlobMom4 lam 2 N s * cutGlobMom4 lam 4 N s := by
        rw [hsum_inner_x.tsum_mul_left B]
        have ha : Summable fun x : S ↦ (9 / 2 : ℝ) * cutLocMom4 lam 4 N x s *
            cutGlobMom4 lam 2 N s :=
          ((hcut_sum 4 (by omega)).mul_left (9 / 2 : ℝ)).mul_right _ |>.congr (fun x ↦ by ring)
        have hb : Summable fun x : S ↦ (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s *
            cutGlobMom4 lam 4 N s :=
          ((hcut_sum 2 (by omega)).mul_left (5 / 2 : ℝ)).mul_right _ |>.congr (fun x ↦ by ring)
        rw [ha.tsum_add hb]
        have ha' : (∑' x : S, (9 / 2 : ℝ) * cutLocMom4 lam 4 N x s * cutGlobMom4 lam 2 N s) =
            (9 / 2 : ℝ) * cutGlobMom4 lam 4 N s * cutGlobMom4 lam 2 N s := by
          simp_rw [mul_assoc]
          rw [((hcut_sum 4 (by omega)).mul_right _).tsum_mul_left (9 / 2 : ℝ),
            (hcut_sum 4 (by omega)).tsum_mul_right]
          rfl
        have hb' : (∑' x : S, (5 / 2 : ℝ) * cutLocMom4 lam 2 N x s * cutGlobMom4 lam 4 N s) =
            (5 / 2 : ℝ) * cutGlobMom4 lam 2 N s * cutGlobMom4 lam 4 N s := by
          simp_rw [mul_assoc]
          rw [((hcut_sum 2 (by omega)).mul_right _).tsum_mul_left (5 / 2 : ℝ),
            (hcut_sum 2 (by omega)).tsum_mul_right]
          rfl
        rw [ha', hb']
        ring
    _ ≤ 7 * B * globalMoment lam 2 s * cutGlobMom4 lam 4 N s := by
        have hM4_nn : 0 ≤ cutGlobMom4 lam 4 N s :=
          tsum_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs k x)
        gcongr

/-- **Fourth-moment Grönwall bound** (`ENNReal` and real forms): under condition (A1), finite
initial fourth moment $M_4(0) < \infty$, and local boundedness of $M_2$ on $[0, T_1)$, the global
fourth moment remains finite on $[0, T_1)$ and satisfies
$M_4(t) \le M_4(0) \exp\left(7 B \int_0^t M_2(s)\,ds\right)$. -/
theorem globalMomentENN_four_le {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC4 : globalMomentENN lam 4 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (hM2_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 4 t < ⊤ ∧
      globalMoment lam 4 t ≤
        globalMoment lam 4 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
  by_cases hS : IsEmpty S
  · simp [globalMomentENN_def, globalMoment_def]
  · rw [not_isEmpty_iff] at hS
    have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
    have hB0 : 0 ≤ B := hG.nonneg_bound
    have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
    have hIC4_loc : ∀ x, localMomentENN lam 4 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC4.ne x
    have hM2_int : IntegrableOn (fun s ↦ 7 * B * globalMoment lam 2 s) (Icc 0 t) := by
      have hM2_meas : AEStronglyMeasurable (globalMoment lam 2) (volume.restrict (Icc 0 t)) := by
        have hcontN (N : ℕ+) : ContinuousOn (cutGlobMom4 lam 2 N) (Icc 0 t) := by
          have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
            ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
          refine continuousOn_tsum (fun x ↦ continuousOn_finsetSum _ fun k _ ↦ ?_)
            (hIC_sum.mul_left ((N : ℕ) : ℝ)) fun x s hs ↦ ?_
          · exact continuousOn_const.mul (fun s hs ↦
              (hsol.2.2.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ k x).continuousWithinAt.mono
                (Icc_subset_Ico_right ht.2))
          · have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
            have hnn : 0 ≤ cutLocMom4 lam 2 N x s :=
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
            rw [Real.norm_of_nonneg hnn]
            simpa using cutLocMom4_le_pow_mul hsol hG.1 hIC_loc (m := 2) (by decide) N x hs'
        have hlim : ∀ s ∈ Icc 0 t, Tendsto (fun N : ℕ+ ↦ cutGlobMom4 lam 2 N s) atTop
            (𝓝 (globalMoment lam 2 s)) := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
          have hM2_s := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 s hs' i x)).1
            (hM2_fin s hs')).2
          have hloc_s (x : S) : localMomentENN lam 2 x s < ⊤ :=
            ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs').ne x
          rw [globalMoment_def]
          refine tendsto_tsum_of_dominated_convergence hM2_s (fun x ↦ ?_) ?_
          · have hsx := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hloc_s x)
            simpa [cutLocMom4, localMoment_def] using tendsto_sum_Icc_pnat_tsum hsx
          · filter_upwards with N x
            have hnn : 0 ≤ cutLocMom4 lam 2 N x s :=
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
            rw [Real.norm_of_nonneg hnn]
            exact cutLocMom4_le_localMoment (fun i ↦ hsol.1 s hs' i x) (hloc_s x)
        have hcomp : Tendsto (fun n : ℕ ↦ (n.succPNat : ℕ+)) atTop atTop :=
          tendsto_atTop_atTop.2 fun b ↦ ⟨(b : ℕ), fun n hn ↦ by
            change (b : ℕ) ≤ (n.succPNat : ℕ); rw [Nat.succPNat_coe]; omega⟩
        refine aestronglyMeasurable_of_tendsto_ae (μ := volume.restrict (Icc 0 t)) atTop
          (f := fun n : ℕ ↦ cutGlobMom4 lam 2 n.succPNat) ?_ ?_
        · exact fun n ↦ (hcontN n.succPNat).aestronglyMeasurable measurableSet_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hlim s hs).comp hcomp
      obtain ⟨C2, hC2⟩ := hM2_bdd t ht
      refine ⟨hM2_meas.const_mul (7 * B), HasFiniteIntegral.of_bounded (C := 7 * B * C2) ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hM2_nn : 0 ≤ globalMoment lam 2 s := globalMoment_nonneg fun i x ↦ hsol.1 s hs' i x
      have hM2_le : globalMoment lam 2 s ≤ C2 := hC2 ⟨s, hs, rfl⟩
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hM2_le (by positivity)
    have hN_le (N : ℕ+) :
        cutGlobMom4 lam 4 N t ≤
          globalMoment lam 4 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
      have hcut0_le : cutGlobMom4 lam 4 N 0 ≤ globalMoment lam 4 0 := by
        have hM4_0_sum := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1
          hIC4).2
        exact (summable_cutLocMom4 hsol hG.1 hIC1 (by omega) N ⟨le_rfl, hT₁⟩).tsum_le_tsum
          (fun x ↦ cutLocMom4_le_localMoment (fun k ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ k x)
            (hIC4_loc x)) hM4_0_sum
      have hM4_nn (s : ℝ) (hs : s ∈ Ico 0 T₁) : 0 ≤ cutGlobMom4 lam 4 N s :=
        tsum_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (hsol.1 s hs k x)
      have heps (ε : ℝ) (hε : 0 < ε) :
          cutGlobMom4 lam 4 N t + ε ≤
            (cutGlobMom4 lam 4 N 0 + ε) *
              Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
        let dM4 : ℝ → ℝ := fun s ↦ ∑' x : S,
          ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 4 * spatialCoagRHS G lam s k x
        have hcont : ContinuousOn (fun s ↦ Real.log (cutGlobMom4 lam 4 N s + ε))
            (Icc 0 t) := by
          refine ContinuousOn.log ?_ fun s hs ↦ ?_
          · refine ContinuousOn.add (fun s hs ↦ ?_) continuousOn_const
            have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
            have hd := hasDerivWithinAt_cutGlobMom4 hsol hG hIC1 N hs'
            exact hd.continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
          · have hnn := hM4_nn s ⟨hs.1, hs.2.trans_lt ht.2⟩
            linarith
        have hderiv : ∀ s ∈ Ico 0 t,
            HasDerivWithinAt (fun r ↦ Real.log (cutGlobMom4 lam 4 N r + ε))
              (dM4 s / (cutGlobMom4 lam 4 N s + ε)) (Ioi s) s := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
          have hd0 := hasDerivWithinAt_cutGlobMom4 hsol hG hIC1 N hs'
          have hd := (hd0.mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs'.2))
              fun u hu ↦ ⟨hs'.1.trans hu.1, hu.2⟩)).Ioi_of_Ici
          have hpos : cutGlobMom4 lam 4 N s + ε ≠ 0 := by
            have hnn := hM4_nn s hs'
            linarith
          exact ((hd.add_const ε).log hpos).congr_deriv (by simp [dM4])
        have hbound : ∀ s ∈ Ico 0 t,
            dM4 s / (cutGlobMom4 lam 4 N s + ε) ≤ 7 * B * globalMoment lam 2 s := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
          have hpos : 0 < cutGlobMom4 lam 4 N s + ε := by
            have hnn := hM4_nn s hs'
            linarith
          have hM2_nn : 0 ≤ globalMoment lam 2 s := globalMoment_nonneg fun i x ↦ hsol.1 s hs' i x
          rw [div_le_iff₀ hpos]
          calc dM4 s
              ≤ 7 * B * globalMoment lam 2 s * cutGlobMom4 lam 4 N s :=
                deriv_cutGlobMom4_le hsol hG hIC1 hM2_fin N hs'
            _ ≤ 7 * B * globalMoment lam 2 s * (cutGlobMom4 lam 4 N s + ε) := by
                gcongr
                linarith
        have hlog := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht.1 hcont
          hderiv hM2_int hbound
        rw [intervalIntegral.integral_const_mul] at hlog
        have hexp := Real.exp_le_exp.2 hlog
        have hpos0 : 0 < cutGlobMom4 lam 4 N 0 + ε := by
          have hnn := hM4_nn 0 ⟨le_rfl, hT₁⟩
          linarith
        have hpost : 0 < cutGlobMom4 lam 4 N t + ε := by
          have hnn := hM4_nn t ht
          linarith
        rw [Real.exp_sub, Real.exp_log hpost, Real.exp_log hpos0, div_le_iff₀ hpos0] at hexp
        simpa [mul_comm (Real.exp _)] using hexp
      have hlim : Tendsto (fun ε : ℝ ↦
          (cutGlobMom4 lam 4 N 0 + ε) *
            Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) - ε) (𝓝[>] 0)
          (𝓝 (cutGlobMom4 lam 4 N 0 *
            Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s))) := by
        have hc : ContinuousAt (fun ε : ℝ ↦
            (cutGlobMom4 lam 4 N 0 + ε) *
              Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) - ε) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hle_c0 : cutGlobMom4 lam 4 N t ≤
          cutGlobMom4 lam 4 N 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        linarith [heps ε hε]
      exact hle_c0.trans (mul_le_mul_of_nonneg_right hcut0_le (Real.exp_pos _).le)
    let C : ℝ := globalMoment lam 4 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s)
    have hloc_sum (x : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 4 * lam t k x := by
      refine summable_pnat_of_sum_Icc_le (C := C)
        (fun k ↦ mul_nonneg (by positivity) (hsol.1 t ht k x)) fun N ↦ ?_
      have h1 : cutLocMom4 lam 4 N x t ≤ cutGlobMom4 lam 4 N t :=
        (summable_cutLocMom4 hsol hG.1 hIC1 (by omega) N ht).le_tsum x fun y _ ↦
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 t ht k y)
      exact h1.trans (hN_le N)
    have hfinset_le (F : Finset S) : ∑ x ∈ F, localMoment lam 4 x t ≤ C := by
      have hlim : Tendsto (fun N : ℕ+ ↦ ∑ x ∈ F, cutLocMom4 lam 4 N x t) atTop
          (𝓝 (∑ x ∈ F, localMoment lam 4 x t)) := by
        refine tendsto_finsetSum F fun x _ ↦ ?_
        simpa [cutLocMom4, localMoment_def] using tendsto_sum_Icc_pnat_tsum (hloc_sum x)
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      exact ((summable_cutLocMom4 hsol hG.1 hIC1 (by omega) N ht).sum_le_tsum F
        fun y _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 t ht k y)).trans
        (hN_le N)
    have hglob_sum : Summable fun x : S ↦ localMoment lam 4 x t :=
      summable_of_sum_le (fun x ↦ localMoment_nonneg fun k ↦ hsol.1 t ht k x) hfinset_le
    refine ⟨(globalMomentENN_lt_top_iff (fun k x ↦ hsol.1 t ht k x)).2 ⟨hloc_sum, hglob_sum⟩, ?_⟩
    rw [globalMoment_def]
    exact hglob_sum.tsum_le_of_sum_le hfinset_le

/-- Real-valued fourth-moment Grönwall bound on $[0, T_1)$ under condition (A1). -/
theorem globalMoment_four_le {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC4 : globalMomentENN lam 4 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (hM2_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMoment lam 4 t ≤
      globalMoment lam 4 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) :=
  (globalMomentENN_four_le hsol hG hIC1 hIC4 hM2_fin hM2_bdd ht).2

end SpatialMaximal

end Coagulation
