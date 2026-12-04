module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Complemented
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complemented Isometric `ℓ^p` Copies inside `L^p([0, 1])` (`1 ≤ p < ∞`)

This module constructs pairwise disjoint dyadic shells `disjointDyadicShell n` and unit-norm
Haar-block functions `disjointHaarBlock 𝕜 p n` on `unitInterval`, producing an isometric linear
embedding `lpEmbedUnitInterval : ℓ^p(ℕ, 𝕜) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure unitInterval)` and a
contractive linear left-inverse surjection `lpSurjUnitInterval` (`1 ≤ p < ∞`), witnessing that the
isometric copy of `ℓ^p(ℕ, 𝕜)` is closed and complemented.

## Main declarations

* `MeasureTheory.unitInterval.disjointDyadicShell`,
  `MeasureTheory.unitInterval.volume_real_disjointDyadicShell`,
  `MeasureTheory.unitInterval.pairwise_disjoint_disjointDyadicShell`
* `MeasureTheory.unitInterval.disjointHaarBlock`,
  `MeasureTheory.unitInterval.norm_disjointHaarBlock`
* `MeasureTheory.unitInterval.lpEmbedUnitInterval`, `MeasureTheory.unitInterval.lpSurjUnitInterval`,
  `MeasureTheory.unitInterval.lpSurjUnitInterval_lpEmbedUnitInterval`,
  `MeasureTheory.unitInterval.norm_lpSurjUnitInterval_eq`,
  `MeasureTheory.unitInterval.exists_complemented_lp_surjection_unitInterval`
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp unitInterval

namespace MeasureTheory.unitInterval
open TauCeti.unitInterval
section ComplementedLp

/-- Pairwise disjoint dyadic shell `dyadicCell (2 ^ (n + 1) + 1)` of measure `2 ^ (-(n + 1))`. -/
@[expose] def disjointDyadicShell (n : ℕ) : Set I := dyadicCell (2 ^ (n + 1) + 1)

theorem disjointDyadicShell_def (n : ℕ) :
    disjointDyadicShell n = dyadicCell (2 ^ (n + 1) + 1) := (rfl)

@[measurability] theorem measurableSet_disjointDyadicShell (n : ℕ) :
    MeasurableSet (disjointDyadicShell n) := measurableSet_dyadicCell _

private lemma log_two_pow_succ_add_one (n : ℕ) : Nat.log 2 (2 ^ (n + 1) + 1) = n + 1 :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _)
    (by rw [pow_succ]; have : 1 < 2 ^ (n + 1) := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero n); omega)

theorem volume_real_disjointDyadicShell (n : ℕ) :
    volume.real (disjointDyadicShell n) = (2 : ℝ) ^ (-(n + 1 : ℝ)) := by
  rw [measureReal_def, disjointDyadicShell_def, volume_dyadicCell (by positivity),
    log_two_pow_succ_add_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
    Nat.cast_add, Nat.cast_one]

theorem volume_real_disjointDyadicShell_pos (n : ℕ) : 0 < volume.real (disjointDyadicShell n) := by
  rw [volume_real_disjointDyadicShell]; positivity

theorem pairwise_disjoint_disjointDyadicShell :
    Pairwise fun m n ↦ Disjoint (disjointDyadicShell m) (disjointDyadicShell n) := by
  have hlt : ∀ m n : ℕ, m < n → Disjoint (disjointDyadicShell m) (disjointDyadicShell n) := by
    intro m n hmn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    rw [disjointDyadicShell_def, disjointDyadicShell_def, Set.disjoint_left]
    intro x hxm hxn; rw [mem_dyadicCell, log_two_pow_succ_add_one] at hxm hxn
    have hdiv := dyadicNum_add_div (m + 1) (k + 1) x
    have hk_gt1 : 1 < 2 ^ (k + 1) := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k)
    have hq : (2 ^ (m + 1) * 2 ^ (k + 1) + 1) / 2 ^ (k + 1) = 2 ^ (m + 1) :=
      Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [show m + 1 + (k + 1) = m + k + 1 + 1 by omega, hxn,
      show m + k + 1 + 1 = (m + 1) + (k + 1) by omega, pow_add, hq] at hdiv
    exact Set.disjoint_left.1 (disjoint_dyadicCell (m := 2 ^ (m + 1)) (n := 2 ^ (m + 1) + 1)
      (by rw [Nat.log_pow one_lt_two, log_two_pow_succ_add_one]) (by omega))
      (mem_dyadicCell_iff.2 ⟨m + 1, hdiv.symm⟩) (mem_dyadicCell_iff.2 ⟨m + 1, hxm⟩)
  intro m n hmn; rcases lt_or_gt_of_ne hmn with h | h <;> [exact hlt m n h; exact (hlt n m h).symm]

/-- Unit-norm block in `Lp 𝕜 p (volume : Measure I)` supported on `disjointDyadicShell n`. -/
@[expose] def disjointHaarBlock (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    Lp 𝕜 p (volume : Measure I) :=
  indicatorConstLp p (measurableSet_disjointDyadicShell n) (measure_ne_top _ _)
    ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜)

theorem disjointHaarBlock_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    disjointHaarBlock 𝕜 p n = indicatorConstLp p (measurableSet_disjointDyadicShell n)
      (measure_ne_top _ _)
      ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜) := (rfl)

theorem norm_disjointHaarBlock (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (n : ℕ) : ‖disjointHaarBlock 𝕜 p n‖ = 1 := by
  rw [disjointHaarBlock_def, norm_indicatorConstLp (zero_lt_one.trans_le hp1).ne' hp_top,
    RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (volume_real_disjointDyadicShell_pos n).le _),
    ← Real.rpow_add (volume_real_disjointDyadicShell_pos n), neg_add_cancel, Real.rpow_zero]

private lemma norm_sum_disjointHaarBlock (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ s, a n • disjointHaarBlock 𝕜 p n‖ ^ p.toReal = ∑ n ∈ s, ‖a n‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hterm : ∀ n : ℕ, ⇑(a n • disjointHaarBlock 𝕜 p n) =ᵐ[volume]
      (disjointDyadicShell n).indicator fun _ ↦
        a n * ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜) := fun n ↦ by
    filter_upwards [Lp.coeFn_smul (a n) (disjointHaarBlock 𝕜 p n),
      indicatorConstLp_coeFn (p := p) (hs := measurableSet_disjointDyadicShell n)
        (hμs := measure_ne_top _ _)
        (c := ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜))] with x hs hi
    rw [hs, Pi.smul_apply, disjointHaarBlock_def, hi, smul_eq_mul]
    by_cases hx : x ∈ disjointDyadicShell n <;> simp [hx]
  have hae_sum : ⇑(∑ n ∈ s, a n • disjointHaarBlock 𝕜 p n) =ᵐ[volume]
      fun x : I ↦ ∑ n ∈ s, (disjointDyadicShell n).indicator (fun _ ↦
        a n * ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜)) x := by
    filter_upwards [Lp.coeFn_finsetSum s fun n ↦ a n • disjointHaarBlock 𝕜 p n,
      ae_all_iff.2 hterm] with x h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun n _ ↦ h2 n
  have hae_norm : (fun x : I ↦ ‖(∑ n ∈ s, a n • disjointHaarBlock 𝕜 p n) x‖ ^ p.toReal) =ᵐ[volume]
      fun x : I ↦ ∑ n ∈ s, (disjointDyadicShell n).indicator (fun _ ↦
        ‖a n‖ ^ p.toReal * volume.real (disjointDyadicShell n) ^ (-1 : ℝ)) x := by
    refine hae_sum.mono fun x hx ↦ ?_; dsimp only at hx ⊢; rw [hx]
    by_cases hmem : ∃ n ∈ s, x ∈ disjointDyadicShell n
    · obtain ⟨n₀, hn₀, hxn₀⟩ := hmem
      have hpos := (volume_real_disjointDyadicShell_pos n₀).le
      rw [Finset.sum_eq_single_of_mem n₀ hn₀ (fun n _ hnn₀ ↦
          Set.indicator_of_notMem (Set.disjoint_left.1
            (pairwise_disjoint_disjointDyadicShell hnn₀.symm) hxn₀) _),
        Finset.sum_eq_single_of_mem n₀ hn₀ (fun n _ hnn₀ ↦
          Set.indicator_of_notMem (Set.disjoint_left.1
            (pairwise_disjoint_disjointDyadicShell hnn₀.symm) hxn₀) _),
        Set.indicator_of_mem hxn₀, Set.indicator_of_mem hxn₀, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg hpos _), Real.mul_rpow (norm_nonneg _)
        (Real.rpow_nonneg hpos _), ← Real.rpow_mul hpos, neg_mul, one_div_mul_cancel hpr.ne']
    · push Not at hmem
      rw [Finset.sum_eq_zero (fun n hn ↦ Set.indicator_of_notMem (hmem n hn) _),
        Finset.sum_eq_zero (fun n hn ↦ Set.indicator_of_notMem (hmem n hn) _),
        norm_zero, Real.zero_rpow hpr.ne']
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top, integral_congr_ae hae_norm,
    MeasureTheory.integral_finsetSum _ fun n _ ↦
      (integrable_const _).indicator (measurableSet_disjointDyadicShell n)]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [integral_indicator (measurableSet_disjointDyadicShell n), setIntegral_const, smul_eq_mul,
      Real.rpow_neg_one, mul_left_comm, mul_inv_cancel₀ (volume_real_disjointDyadicShell_pos n).ne',
      mul_one]

/-- **Isometric embedding `ℓ^p(ℕ, 𝕜) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure unitInterval)`**
(`1 ≤ p < ∞`). -/
def lpEmbedUnitInterval (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ℓ^p(ℕ, 𝕜) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure I) :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let hs : ∀ a : ℓ^p(ℕ, 𝕜), Summable (fun n ↦ a n • disjointHaarBlock 𝕜 p n) := fun a ↦ by
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := (lp.memℓp a).summable hpr |>.vanishing
      (Metric.ball_mem_nhds 0 (Real.rpow_pos_of_pos hε p.toReal))
    refine ⟨s₀, fun t ht ↦ (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hpr).1 ?_⟩
    rw [norm_sum_disjointHaarBlock 𝕜 hp_top]
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] using hs₀ t ht
  { toFun := fun a ↦ ∑' n : ℕ, a n • disjointHaarBlock 𝕜 p n
    map_add' := fun a b ↦ by
      simp_rw [lp.coeFn_add, Pi.add_apply, add_smul]; exact (hs a).tsum_add (hs b)
    map_smul' := fun c a ↦ by
      simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← smul_smul, RingHom.id_apply]
      exact (hs a).tsum_const_smul c
    norm_map' := fun a ↦ by
      have ht1 : Tendsto (fun s : Finset ℕ ↦ ‖∑ n ∈ s, a n • disjointHaarBlock 𝕜 p n‖ ^ p.toReal)
          atTop (𝓝 (‖∑' n : ℕ, a n • disjointHaarBlock 𝕜 p n‖ ^ p.toReal)) :=
        (hs a).hasSum.norm.rpow_const (Or.inr hpr.le)
      have ht2 : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, ‖a n‖ ^ p.toReal)
          atTop (𝓝 (‖a‖ ^ p.toReal)) := by
        rw [lp.norm_rpow_eq_tsum hpr a]; exact ((lp.memℓp a).summable hpr).hasSum
      simp_rw [norm_sum_disjointHaarBlock 𝕜 hp_top] at ht1
      exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpr.ne').1
        (tendsto_nhds_unique ht1 ht2) }

theorem lpEmbedUnitInterval_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : ℓ^p(ℕ, 𝕜)) :
    lpEmbedUnitInterval 𝕜 p hp_top a = ∑' n : ℕ, a n • disjointHaarBlock 𝕜 p n := (rfl)

@[simp, grind =] theorem lpEmbedUnitInterval_single (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (n : ℕ) (c : 𝕜) :
    lpEmbedUnitInterval 𝕜 p hp_top (lp.single p n c) = c • disjointHaarBlock 𝕜 p n := by
  rw [lpEmbedUnitInterval_apply]
  refine (hasSum_ite_eq n (c • disjointHaarBlock 𝕜 p n)).congr_fun (fun m ↦ ?_) |>.tsum_eq
  by_cases hm : m = n
  · subst hm; simp
  · simp [hm]

private lemma lpSurjCoord_memℓp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) :
    Memℓp (fun n : ℕ ↦ (volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
      (⨍ y in disjointDyadicShell n, f y)) p ∧
    (∑' n : ℕ, ‖(volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
      (⨍ y in disjointDyadicShell n, f y)‖ ^ p.toReal) ≤ ‖f‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top Fact.out
  have hterm : ∀ n : ℕ,
      ‖(volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
        (⨍ y in disjointDyadicShell n, f y)‖ ^ p.toReal ≤
        ∫ y in disjointDyadicShell n, ‖f y‖ ^ p.toReal := fun n ↦ by
    let s := disjointDyadicShell n
    have hvol := volume_real_disjointDyadicShell_pos n
    have hho_enn := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict s) (u := fun y ↦ ‖f y‖ₑ) hpr1
    rw [Measure.restrict_apply_univ] at hho_enn
    have hlint1 : ∫⁻ y in s, ‖f y‖ₑ = ENNReal.ofReal (∫ y in s, ‖f y‖) :=
      (ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp f).integrable Fact.out).integrableOn).symm
    have hint_rpow : Integrable (fun y : I ↦ ‖f y‖ ^ p.toReal) (volume.restrict s) :=
      ((Lp.memLp f).integrable_norm_rpow hp0 hp_top).integrableOn
    have hlint2 : ∫⁻ y in s, ‖f y‖ₑ ^ p.toReal = ENNReal.ofReal (∫ y in s, ‖f y‖ ^ p.toReal) := by
      refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hint_rpow
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
      congr 1; ext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
    have hho_real : (∫ y in s, ‖f y‖) ^ p.toReal ≤
        volume.real s ^ (p.toReal - 1) * ∫ y in s, ‖f y‖ ^ p.toReal := by
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hvol.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).1 ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (μ := volume.restrict s)
          fun _ ↦ norm_nonneg _) hpr.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hvol.le _),
        ← ENNReal.ofReal_rpow_of_nonneg hvol.le (sub_nonneg.2 hpr1),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top volume s), ← hlint1, ← hlint2]
      exact hho_enn
    have hpow_s : volume.real s * volume.real s ^ (-p.toReal) = volume.real s ^ (1 - p.toReal) := by
      nth_rw 1 [← Real.rpow_one (volume.real s)]; rw [← Real.rpow_add hvol, ← sub_eq_add_neg]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hvol.le _),
      Real.mul_rpow (Real.rpow_nonneg hvol.le _) (norm_nonneg _),
      ← Real.rpow_mul hvol.le, one_div_mul_cancel hpr.ne', Real.rpow_one, setAverage_eq, norm_smul,
      norm_inv, Real.norm_of_nonneg hvol.le, Real.mul_rpow (inv_nonneg.2 hvol.le) (norm_nonneg _),
      Real.inv_rpow hvol.le, ← Real.rpow_neg hvol.le, ← mul_assoc, hpow_s]
    calc volume.real s ^ (1 - p.toReal) * ‖∫ y in s, f y‖ ^ p.toReal
        ≤ volume.real s ^ (1 - p.toReal) * (∫ y in s, ‖f y‖) ^ p.toReal :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hpr.le)
            (Real.rpow_nonneg hvol.le _)
      _ ≤ volume.real s ^ (1 - p.toReal) *
            (volume.real s ^ (p.toReal - 1) * ∫ y in s, ‖f y‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left hho_real (Real.rpow_nonneg hvol.le _)
      _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add hvol, show (1 - p.toReal) + (p.toReal - 1) = 0 by ring,
            Real.rpow_zero, one_mul]
  have hfin : ∀ A : Finset ℕ,
      ∑ n ∈ A, ‖(volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
        (⨍ y in disjointDyadicShell n, f y)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := fun A ↦ by
    calc ∑ n ∈ A, ‖(volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
            (⨍ y in disjointDyadicShell n, f y)‖ ^ p.toReal
        ≤ ∑ n ∈ A, ∫ y in disjointDyadicShell n, ‖f y‖ ^ p.toReal :=
          Finset.sum_le_sum fun n _ ↦ hterm n
      _ = ∫ y in ⋃ n ∈ A, disjointDyadicShell n, ‖f y‖ ^ p.toReal :=
          (integral_biUnion_finset A (fun n _ ↦ measurableSet_disjointDyadicShell n)
            (fun m _ n _ hmn ↦ pairwise_disjoint_disjointDyadicShell hmn)
            fun n _ ↦ ((Lp.memLp f).integrable_norm_rpow hp0 hp_top).integrableOn).symm
      _ ≤ ∫ y : I, ‖f y‖ ^ p.toReal :=
          setIntegral_le_integral ((Lp.memLp f).integrable_norm_rpow hp0 hp_top)
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖f‖ ^ p.toReal := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f
  have hs := summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
  exact ⟨(memℓp_gen_iff hpr).2 hs, hs.tsum_le_of_sum_le hfin⟩

/-- **Contractive linear surjection `Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] ℓ^p(ℕ, 𝕜)`**
(`1 ≤ p < ∞`). -/
def lpSurjUnitInterval (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure I) →L[𝕜] ℓ^p(ℕ, 𝕜) :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ (volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
        (⨍ y in disjointDyadicShell n, f y), (lpSurjCoord_memℓp 𝕜 hp_top f).1⟩
      map_add' := fun f g ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply, setAverage_eq]
        have hae : (fun y : I ↦ (⇑(f + g)) y) =ᵐ[volume.restrict (disjointDyadicShell n)]
            fun y ↦ f y + g y := ae_restrict_of_ae (Lp.coeFn_add f g)
        rw [integral_congr_ae hae, integral_add ((Lp.memLp f).integrable Fact.out).integrableOn
            ((Lp.memLp g).integrable Fact.out).integrableOn, smul_add, smul_add]
      map_smul' := fun c f ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, setAverage_eq]
        have hae : (fun y : I ↦ (⇑(c • f)) y) =ᵐ[volume.restrict (disjointDyadicShell n)]
            fun y ↦ c • f y := ae_restrict_of_ae (Lp.coeFn_smul c f)
        rw [integral_congr_ae hae, integral_smul, smul_comm c, smul_comm c] }
    1
    fun f ↦ by
      rw [one_mul]
      let g : ℓ^p(ℕ, 𝕜) := ⟨fun n ↦ (volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
        (⨍ y in disjointDyadicShell n, f y), (lpSurjCoord_memℓp 𝕜 hp_top f).1⟩
      have hts := (lpSurjCoord_memℓp 𝕜 hp_top f).2
      change (∑' n : ℕ, ‖g n‖ ^ p.toReal) ≤ ‖f‖ ^ p.toReal at hts
      rw [← lp.norm_rpow_eq_tsum hpr g] at hts
      exact (Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg f) hpr).1 hts

theorem lpSurjUnitInterval_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure I)) (n : ℕ) :
    lpSurjUnitInterval 𝕜 p hp_top f n =
      (volume.real (disjointDyadicShell n) ^ (1 / p.toReal) : ℝ) •
        (⨍ y in disjointDyadicShell n, f y) := (rfl)

theorem norm_lpSurjUnitInterval_le (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : ‖lpSurjUnitInterval 𝕜 p hp_top‖ ≤ 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hts := (lpSurjCoord_memℓp 𝕜 hp_top f).2
  change (∑' n : ℕ, ‖lpSurjUnitInterval 𝕜 p hp_top f n‖ ^ p.toReal) ≤ ‖f‖ ^ p.toReal at hts
  rw [← lp.norm_rpow_eq_tsum hpr (lpSurjUnitInterval 𝕜 p hp_top f)] at hts
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg f) hpr).1 hts

private lemma lpSurjUnitInterval_disjointHaarBlock (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (m n : ℕ) :
    lpSurjUnitInterval 𝕜 p hp_top (disjointHaarBlock 𝕜 p m) n = if n = m then 1 else 0 := by
  rw [lpSurjUnitInterval_apply]
  have hvol_pos := volume_real_disjointDyadicShell_pos m
  have hae : (disjointHaarBlock 𝕜 p m : I → 𝕜) =ᵐ[volume.restrict (disjointDyadicShell n)]
      (disjointDyadicShell m).indicator fun _ ↦
        ((volume.real (disjointDyadicShell m) ^ (-(1 / p.toReal)) : ℝ) : 𝕜) :=
    ae_restrict_of_ae (indicatorConstLp_coeFn (p := p)
      (hs := measurableSet_disjointDyadicShell m) (hμs := measure_ne_top _ _))
  rw [setAverage_eq, integral_congr_ae hae]
  split_ifs with hnm
  · subst hnm
    have hind : ∫ y in disjointDyadicShell n,
        (disjointDyadicShell n).indicator (fun _ ↦
          ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜)) y =
        volume.real (disjointDyadicShell n) •
          ((volume.real (disjointDyadicShell n) ^ (-(1 / p.toReal)) : ℝ) : 𝕜) := by
      rw [setIntegral_congr_fun (measurableSet_disjointDyadicShell n) fun y hy ↦
        Set.indicator_of_mem hy _, setIntegral_const]
    rw [hind, smul_smul, smul_smul, inv_mul_cancel_right₀ hvol_pos.ne',
      RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, ← Real.rpow_add hvol_pos,
      add_neg_cancel, Real.rpow_zero, RCLike.ofReal_one]
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ Set.indicator_of_notMem
      (Set.disjoint_left.1 (pairwise_disjoint_disjointDyadicShell hnm) hy) _, smul_zero, smul_zero]

/-- **Splitting identity**: `lpSurjUnitInterval 𝕜 p hp_top ∘ lpEmbedUnitInterval 𝕜 p hp_top = id`.
-/
@[simp, grind =] theorem lpSurjUnitInterval_lpEmbedUnitInterval (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : ℓ^p(ℕ, 𝕜)) :
    lpSurjUnitInterval 𝕜 p hp_top (lpEmbedUnitInterval 𝕜 p hp_top a) = a := by
  ext n
  have hhas_comp : HasSum (fun m : ℕ ↦
      (lpSurjUnitInterval 𝕜 p hp_top (lpEmbedUnitInterval 𝕜 p hp_top (lp.single p m (a m)))) n)
      ((lpSurjUnitInterval 𝕜 p hp_top (lpEmbedUnitInterval 𝕜 p hp_top a)) n) :=
    ((lp.hasSum_single hp_top a).map ((lpSurjUnitInterval 𝕜 p hp_top).comp
      (lpEmbedUnitInterval 𝕜 p hp_top).toContinuousLinearMap)
      (ContinuousLinearMap.continuous _)).map (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n)
      (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).continuous
  have hterm : ∀ m : ℕ,
      (lpSurjUnitInterval 𝕜 p hp_top (lpEmbedUnitInterval 𝕜 p hp_top (lp.single p m (a m)))) n =
        if m = n then a n else 0 := fun m ↦ by
    rw [lpEmbedUnitInterval_single, map_smul, lp.coeFn_smul, Pi.smul_apply,
      lpSurjUnitInterval_disjointHaarBlock]
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  simp_rw [hterm] at hhas_comp; exact hhas_comp.unique (hasSum_ite_eq n (a n))

theorem norm_lpSurjUnitInterval_eq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : ‖lpSurjUnitInterval 𝕜 p hp_top‖ = 1 := by
  refine le_antisymm (norm_lpSurjUnitInterval_le 𝕜 p hp_top) ?_
  have h1 := (lpSurjUnitInterval 𝕜 p hp_top).le_opNorm (disjointHaarBlock 𝕜 p 0)
  have heq : lpSurjUnitInterval 𝕜 p hp_top (disjointHaarBlock 𝕜 p 0) = lp.single p 0 (1 : 𝕜) := by
    ext n; rw [lpSurjUnitInterval_disjointHaarBlock, lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  rw [heq, lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one,
    norm_disjointHaarBlock 𝕜 Fact.out hp_top 0, mul_one] at h1
  exact h1

/-- **Complemented isometric copy of `ℓ^p(ℕ, 𝕜)` inside `Lp 𝕜 p (volume : Measure unitInterval)`**.
-/
theorem exists_complemented_lp_surjection_unitInterval (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (J : ℓ^p(ℕ, 𝕜) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure I))
      (Q : Lp 𝕜 p (volume : Measure I) →L[𝕜] ℓ^p(ℕ, 𝕜)),
      ‖Q‖ ≤ 1 ∧ (∀ a, Q (J a) = a) ∧ (J.toLinearMap.range).ClosedComplemented := by
  refine ⟨lpEmbedUnitInterval 𝕜 p hp_top, lpSurjUnitInterval 𝕜 p hp_top,
    norm_lpSurjUnitInterval_le 𝕜 p hp_top, lpSurjUnitInterval_lpEmbedUnitInterval 𝕜 hp_top, ?_⟩
  let J := lpEmbedUnitInterval 𝕜 p hp_top
  let Q := lpSurjUnitInterval 𝕜 p hp_top
  refine ⟨(J.toContinuousLinearMap.comp Q).codRestrict J.toLinearMap.range (fun f ↦ ⟨Q f, rfl⟩), ?_⟩
  rintro ⟨_, a, rfl⟩; apply Subtype.ext
  change (J.toContinuousLinearMap.comp Q) (J a) = J a
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    lpSurjUnitInterval_lpEmbedUnitInterval]

end ComplementedLp
end MeasureTheory.unitInterval
