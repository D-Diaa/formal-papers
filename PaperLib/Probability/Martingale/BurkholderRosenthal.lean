module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Discrete-Time Upper Burkholder–Rosenthal Inequality

While the Burkholder–Davis–Gundy inequality
(`MeasureTheory.Martingale.integral_abs_rpow_le_quadraticVariation`) bounds the $L^p$ norm of a
discrete-time martingale by its *optional* (sample) quadratic variation
$[M]_N = \sum_{k < N} (M_{k+1} - M_k)^2$, quantitative martingale central limit theorems for
unbounded increments require control in terms of the *predictable* quadratic variation
$\langle M \rangle_N = \sum_{k < N} \mathbb{E}[(M_{k+1} - M_k)^2 \mid \mathcal{F}_k]$ together with
individual $p$-th jump moments ($p \ge 2$).

This module proves the discrete-time upper **Burkholder–Rosenthal inequality** (Burkholder 1973,
Theorem 21.1) for all real exponents $p \ge 2$ on finite measure spaces by dyadic exponent-halving
induction: decomposing $[M]_N - \langle M \rangle_N$ as a martingale sum of centered squared
increments, handling $1 < p / 2 \le 2$ via the von Bahr–Esseen inequality
(`PaperLib.Probability.Martingale.VonBahrEsseen`), and reducing $p / 2 > 2$ to $p / 4$ via BDG
and dyadic conditional-moment interpolation.

## Main declarations

* `MeasureTheory.burkholderRosenthalSqConst`, `MeasureTheory.burkholderRosenthalConst`: explicit
  strictly positive universal constants depending only on the moment exponent.
* `MeasureTheory.integral_sum_sq_rpow_le_predictable`: optional-to-predictable quadratic-variation
  $L^q$ transfer inequality ($q \ge 1$) for adapted sequences with integrable $(2q)$-th moments.
* `MeasureTheory.integral_abs_sum_rpow_le_predictable`,
  `MeasureTheory.IsMartingaleDifference.integral_abs_martingaleSum_rpow_le_predictable`:
  Burkholder–Rosenthal $L^p$ inequalities ($p \ge 2$) for martingale difference sums.
* `MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_predictableQuadVariation`,
  `MeasureTheory.Martingale.integral_abs_rpow_le_predictableQuadVariation`: maximal and terminal
  Burkholder–Rosenthal inequalities in terms of `MeasureTheory.predictableQuadVariation`.
* `MeasureTheory.exists_nontrivial_burkholderRosenthal_bool`: fair-coin non-vacuity witness at
  $p \in \{3, 6\}$.
-/

public section

noncomputable section

open Filter Finset Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace MeasureTheory

/-! ### Explicit Burkholder–Rosenthal constants and scalar interpolation helpers -/

section ConstantsAndScalarHelpers

private def burkholderRosenthalSqConstAux : ℕ → ℝ → ℝ
  | 0, _ => 8
  | k + 1, q =>
    if q ≤ (2 : ℝ) ^ (k + 1) then burkholderRosenthalSqConstAux k q
    else (2 : ℝ) ^ (q - 1) *
      (1 + discreteBdgConst q * burkholderRosenthalSqConstAux k (q / 2) *
        ((12 : ℝ) ^ (q / 2) + 2))

private lemma burkholderRosenthalSqConstAux_pos (k : ℕ) (q : ℝ) :
    0 < burkholderRosenthalSqConstAux k q := by
  induction k generalizing q with
  | zero => simp [burkholderRosenthalSqConstAux]
  | succ k ih =>
    simp only [burkholderRosenthalSqConstAux]
    split_ifs
    · exact ih q
    · have hbdg := discreteBdgConst_pos q
      have hih := ih (q / 2)
      positivity

/-- Explicit strictly positive constant $C_{\mathrm{sq}}(q)$ bounding
$\int (\sum_{j < N} d_j^2)^q \, d\mu$ by $C_{\mathrm{sq}}(q)$ times the sum of the predictable
quadratic-variation $q$-th moment and $\sum_{j < N} \int |d_j|^{2q} \, d\mu$ for $q \ge 1$. -/
def burkholderRosenthalSqConst (q : ℝ) : ℝ :=
  if q ≤ 1 then 1 else burkholderRosenthalSqConstAux (Nat.clog 2 (Nat.ceil q)) q

/-- At exponent $q = 1$, `MeasureTheory.burkholderRosenthalSqConst` equals $1$. -/
@[simp, grind =]
theorem burkholderRosenthalSqConst_one : burkholderRosenthalSqConst 1 = 1 := by
  simp [burkholderRosenthalSqConst]

/-- `MeasureTheory.burkholderRosenthalSqConst` is strictly positive for every real $q$. -/
theorem burkholderRosenthalSqConst_pos (q : ℝ) : 0 < burkholderRosenthalSqConst q := by
  dsimp only [burkholderRosenthalSqConst]
  split_ifs
  · exact zero_lt_one
  · exact burkholderRosenthalSqConstAux_pos _ q

/-- Explicit strictly positive constant $C_{\mathrm{BR}}(p)$ in the discrete-time upper
Burkholder–Rosenthal inequality for real exponent $p \ge 2$. -/
def burkholderRosenthalConst (p : ℝ) : ℝ :=
  discreteBdgConst p * burkholderRosenthalSqConst (p / 2)

/-- Definitional equation for `MeasureTheory.burkholderRosenthalConst`. -/
theorem burkholderRosenthalConst_def (p : ℝ) :
    burkholderRosenthalConst p = discreteBdgConst p * burkholderRosenthalSqConst (p / 2) := by
  rfl

/-- `MeasureTheory.burkholderRosenthalConst` is strictly positive for every real $p$. -/
theorem burkholderRosenthalConst_pos (p : ℝ) : 0 < burkholderRosenthalConst p :=
  mul_pos (discreteBdgConst_pos p) (burkholderRosenthalSqConst_pos (p / 2))

private lemma add_rpow_le_two_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hmul

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha hs]

private lemma pow_four_le_zpow_two_mul_sq_add {t q : ℝ} (hq : 2 < q) (m : ℤ) :
    t ^ 4 ≤ (2 : ℝ) ^ m * t ^ 2 + ((2 : ℝ) ^ m) ^ (-(q - 2)) * |t| ^ (2 * q) := by
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hterm1 : 0 ≤ (2 : ℝ) ^ m * t ^ 2 := mul_nonneg ha_pos.le ht2
  have hterm2 : 0 ≤ ((2 : ℝ) ^ m) ^ (-(q - 2)) * |t| ^ (2 * q) := by positivity
  rcases le_or_gt (t ^ 2) ((2 : ℝ) ^ m) with hle | hgt
  · have h1 : t ^ 4 ≤ (2 : ℝ) ^ m * t ^ 2 := by
      rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hle ht2
    linarith
  · have ht_pos : 0 < |t| := by
      by_contra h0
      have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg t))
      rw [ht0, zero_pow two_ne_zero] at hgt
      linarith
    have hpow_ge : ((2 : ℝ) ^ m) ^ (q - 2) ≤ (t ^ 2) ^ (q - 2) :=
      Real.rpow_le_rpow ha_pos.le hgt.le (by linarith)
    have hsq_rpow : (t ^ 2) ^ (q - 2) * t ^ 4 = |t| ^ (2 * q) := by
      rw [← sq_abs t,
        show t ^ 4 = |t| ^ 4 by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring,
        ← Real.rpow_natCast |t| 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast |t| 4,
        ← Real.rpow_add ht_pos]
      congr 1; push_cast; ring
    have h2 : t ^ 4 ≤ ((2 : ℝ) ^ m) ^ (-(q - 2)) * |t| ^ (2 * q) := by
      rw [← hsq_rpow, Real.rpow_neg ha_pos.le, inv_mul_eq_div, le_div_iff₀ (by positivity),
        mul_comm]
      exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    linarith

private lemma exists_zpow_two_between {x : ℝ} (hx : 0 < x) :
    ∃ m : ℤ, x ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ 2 * x := by
  let m : ℤ := Int.ceil (Real.logb 2 x)
  refine ⟨m, ?_, ?_⟩
  · have hle : Real.logb 2 x ≤ (m : ℝ) := Int.le_ceil _
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = (2 : ℝ) ^ m := Real.rpow_intCast 2 m
  · have hlt : (m : ℝ) < Real.logb 2 x + 1 := Int.ceil_lt_add_one _
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_intCast 2 m).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x + 1) := Real.rpow_le_rpow_of_exponent_le one_le_two hlt.le
      _ = (2 : ℝ) ^ Real.logb 2 x * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add two_pos _ _
      _ = 2 * x := by rw [Real.rpow_logb two_pos (by norm_num) hx, Real.rpow_one]; ring

private lemma rpow_half_of_forall_zpow_le {q S V W : ℝ} (hq : 2 < q) (hS0 : 0 ≤ S)
    (hV0 : 0 ≤ V) (hW0 : 0 ≤ W)
    (hall : ∀ m : ℤ, S ≤ (2 : ℝ) ^ m * V + ((2 : ℝ) ^ m) ^ (-(q - 2)) * W) :
    S ^ (q / 2) ≤ (3 : ℝ) ^ (q / 2) * (V ^ q + W) := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  rcases eq_or_lt_of_le hV0 with rfl | hV_pos
  · have hS_eq : S = 0 := by
      refine le_antisymm ?_ hS0
      by_contra hgt; push Not at hgt
      rcases eq_or_lt_of_le hW0 with rfl | hW_pos
      · linarith [hall 0]
      · obtain ⟨m, hm, _⟩ := exists_zpow_two_between (x := (W / (S / 2)) ^ (1 / (q - 2)))
          (by positivity)
        have hm_pow : W / (S / 2) ≤ ((2 : ℝ) ^ m) ^ (q - 2) := by
          have h := Real.rpow_le_rpow (by positivity) hm hqm2.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hqm2.ne', Real.rpow_one] at h
        have hsmall : ((2 : ℝ) ^ m) ^ (-(q - 2)) * W ≤ S / 2 := by
          rw [Real.rpow_neg (zpow_pos two_pos m).le, inv_mul_eq_div,
            div_le_iff₀ (by positivity)]
          rwa [div_le_iff₀ (by positivity), mul_comm] at hm_pow
        have h0 := hall m
        rw [mul_zero, zero_add] at h0
        linarith
    rw [hS_eq, Real.zero_rpow (by positivity)]
    positivity
  · rcases eq_or_lt_of_le hW0 with rfl | hW_pos
    · have hS_eq : S = 0 := by
        refine le_antisymm ?_ hS0
        by_contra hgt; push Not at hgt
        obtain ⟨m, hm, _⟩ := exists_zpow_two_between (x := V / (S / 2)) (by positivity)
        have hsmall : (2 : ℝ) ^ (-m) * V ≤ S / 2 := by
          rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ (zpow_pos two_pos m)]
          rwa [div_le_iff₀ (by positivity), mul_comm] at hm
        have h0 := hall (-m)
        rw [mul_zero, add_zero] at h0
        linarith
      rw [hS_eq, Real.zero_rpow (by positivity)]
      positivity
    · set x : ℝ := (W / V) ^ (1 / (q - 1))
      obtain ⟨m, hxm, hmx⟩ := exists_zpow_two_between (x := x) (by positivity)
      have ht1 : (2 : ℝ) ^ m * V ≤ 2 * (V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1))) := by
        calc (2 : ℝ) ^ m * V ≤ (2 * x) * V := mul_le_mul_of_nonneg_right hmx hV_pos.le
          _ = 2 * (W ^ (1 / (q - 1)) * (V ^ (-(1 / (q - 1))) * V ^ (1 : ℝ))) := by
              dsimp only [x]
              rw [Real.div_rpow hW_pos.le hV_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hV_pos.le, Real.rpow_one]
              ring
          _ = 2 * (V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1))) := by
              rw [← Real.rpow_add hV_pos, show -(1 / (q - 1)) + 1 = (q - 2) / (q - 1) by
                field_simp [hqm1.ne']; ring]; ring
      have ht2 : ((2 : ℝ) ^ m) ^ (-(q - 2)) * W ≤
          V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1)) := by
        have hinv : ((2 : ℝ) ^ m) ^ (-(q - 2)) ≤ x ^ (-(q - 2)) := by
          rw [Real.rpow_neg (zpow_pos two_pos m).le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hxm hqm2.le)
        have hW_exp : W ^ (-((q - 2) / (q - 1))) * W = W ^ (1 / (q - 1)) := by
          nth_rw 2 [← Real.rpow_one W]
          rw [← Real.rpow_add hW_pos]
          congr 1; field_simp [hqm1.ne']; ring
        calc ((2 : ℝ) ^ m) ^ (-(q - 2)) * W ≤ x ^ (-(q - 2)) * W :=
              mul_le_mul_of_nonneg_right hinv hW_pos.le
          _ = V ^ ((q - 2) / (q - 1)) * (W ^ (-((q - 2) / (q - 1))) * W) := by
              dsimp only [x]
              rw [← Real.rpow_mul (by positivity),
                show 1 / (q - 1) * -(q - 2) = -((q - 2) / (q - 1)) by ring,
                Real.rpow_neg (by positivity),
                Real.div_rpow hW_pos.le hV_pos.le, inv_div, div_eq_mul_inv,
                ← Real.rpow_neg hW_pos.le]
              ring
          _ = V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1)) := by rw [hW_exp]
      have hS_le : S ≤ 3 * (V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1))) := by
        linarith [hall m]
      have hrpow : S ^ (q / 2) ≤
          (3 : ℝ) ^ (q / 2) * (V ^ (q * (q - 2) / (2 * (q - 1))) * W ^ (q / (2 * (q - 1)))) := by
        calc S ^ (q / 2)
            ≤ (3 * (V ^ ((q - 2) / (q - 1)) * W ^ (1 / (q - 1)))) ^ (q / 2) :=
              Real.rpow_le_rpow hS0 hS_le (by positivity)
          _ = (3 : ℝ) ^ (q / 2) *
              ((V ^ ((q - 2) / (q - 1))) ^ (q / 2) * (W ^ (1 / (q - 1))) ^ (q / 2)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ = (3 : ℝ) ^ (q / 2) *
              (V ^ (q * (q - 2) / (2 * (q - 1))) * W ^ (q / (2 * (q - 1)))) := by
              rw [← Real.rpow_mul hV_pos.le, ← Real.rpow_mul hW_pos.le]
              congr 2 <;> [congr 1; congr 1] <;> field_simp [hqm1.ne']
      set p₁ : ℝ := 2 * (q - 1) / (q - 2)
      set p₂ : ℝ := 2 * (q - 1) / q
      have hp₁_gt : 1 < p₁ := by
        dsimp only [p₁]; rw [one_lt_div hqm2]; linarith
      have hp₂_gt : 1 < p₂ := by
        dsimp only [p₂]; rw [one_lt_div hq0]; linarith
      have hconj : p₁.HolderConjugate p₂ :=
        Real.holderConjugate_iff.mpr ⟨hp₁_gt, by
          dsimp only [p₁, p₂]; field_simp [hq0.ne', hqm1.ne', hqm2.ne']; ring⟩
      have hy := Real.young_inequality_of_nonneg
        (a := V ^ (q * (q - 2) / (2 * (q - 1))))
        (b := W ^ (q / (2 * (q - 1)))) (by positivity) (by positivity) hconj
      have hy1 : (V ^ (q * (q - 2) / (2 * (q - 1)))) ^ p₁ / p₁ ≤ V ^ q :=
        (div_le_self (by positivity) hp₁_gt.le).trans_eq (by
          rw [← Real.rpow_mul hV_pos.le]
          congr 1; dsimp only [p₁]; field_simp [hqm1.ne', hqm2.ne'])
      have hy2 : (W ^ (q / (2 * (q - 1)))) ^ p₂ / p₂ ≤ W :=
        (div_le_self (by positivity) hp₂_gt.le).trans_eq (by
          rw [← Real.rpow_mul hW_pos.le,
            show q / (2 * (q - 1)) * p₂ = 1 by dsimp only [p₂]; field_simp [hq0.ne', hqm1.ne'],
            Real.rpow_one])
      exact hrpow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end ConstantsAndScalarHelpers

/-! ### Integrability helpers and inductive optional-to-predictable transfer -/

section CoreProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma memLp_of_integrable_abs_rpow {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_sm : StronglyMeasurable f) (hf_int : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine (integrable_norm_rpow_iff hf_sm.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp.le]
  exact hf_int.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])

private lemma integrable_abs_rpow_of_memLp {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).mpr hf
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])

private lemma integrable_abs_rpow_le_of_memLp [IsFiniteMeasure μ] {f : Ω → ℝ} {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (hf_sm : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    Integrable (fun ω ↦ |f ω| ^ r) μ := by
  have hlp := (memLp_of_integrable_abs_rpow (hr.trans_le hrp) hf_sm hf_int).mono_exponent
    (ENNReal.ofReal_le_ofReal hrp)
  exact integrable_abs_rpow_of_memLp hr hlp

private lemma memLp_finset_sum_fun_local {ι : Type*} {q : ℝ≥0∞} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ n ∈ s, MemLp (f n) q μ) :
    MemLp (fun ω ↦ ∑ n ∈ s, f n ω) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s has ih =>
    have heq : (fun ω ↦ ∑ n ∈ insert a s, f n ω) = f a + fun ω ↦ ∑ n ∈ s, f n ω := by
      ext ω; exact Finset.sum_insert has
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))

private lemma abs_sq_rpow_eq (x q : ℝ) : |(x ^ 2)| ^ q = |x| ^ (2 * q) := by
  rw [abs_of_nonneg (sq_nonneg x), ← sq_abs, ← Real.rpow_natCast |x| 2,
    ← Real.rpow_mul (abs_nonneg x)]
  congr 1

private lemma integrable_sum_sq_rpow {N : ℕ} {q : ℝ} (hq : 1 ≤ q) {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ j < N, StronglyMeasurable (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * q)) μ) :
    Integrable (fun ω ↦ (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hlp : ∀ j ∈ Finset.range N, MemLp (fun ω ↦ d j ω ^ 2) (ENNReal.ofReal q) μ := by
    intro j hj
    have hjN := Finset.mem_range.mp hj
    refine memLp_of_integrable_abs_rpow hq0 ((hd_sm j hjN).pow 2) ?_
    exact (hd_int j hjN).congr (.of_forall fun ω ↦ (abs_sq_rpow_eq (d j ω) q).symm)
  have hsum := memLp_finset_sum_fun_local (Finset.range N) hlp
  refine (integrable_abs_rpow_of_memLp hq0 hsum).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma integrable_sum_condExp_sq_rpow {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ j < N, StronglyMeasurable (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * q)) μ) :
    Integrable (fun ω ↦
      |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q) μ ∧
    (∀ j < N, Integrable (fun ω ↦ |μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω| ^ q) μ) ∧
    (∀ j < N, ∫ ω, |μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω| ^ q ∂μ ≤
      ∫ ω, |d j ω| ^ (2 * q) ∂μ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hsq_lp (j : ℕ) (hj : j < N) : MemLp (fun ω ↦ d j ω ^ 2) (ENNReal.ofReal q) μ := by
    refine memLp_of_integrable_abs_rpow hq0 ((hd_sm j hj).pow 2) ?_
    exact (hd_int j hj).congr (.of_forall fun ω ↦ (abs_sq_rpow_eq (d j ω) q).symm)
  have hcond_lp (j : ℕ) (hj : j < N) :
      MemLp (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) (ENNReal.ofReal q) μ :=
    (hsq_lp j hj).condExp hq1
  refine ⟨integrable_abs_rpow_of_memLp hq0
    (memLp_finset_sum_fun_local (Finset.range N) fun j hj ↦
      hcond_lp j (Finset.mem_range.mp hj)),
    fun j hj ↦ integrable_abs_rpow_of_memLp hq0 (hcond_lp j hj),
    fun j hj ↦ ?_⟩
  have hle_norm : eLpNorm (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω' ↦ d j ω' ^ 2) (ENNReal.ofReal q) μ :=
    eLpNorm_condExp_le_eLpNorm (m := ℱ j) (fun ω' ↦ d j ω' ^ 2) hq1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : ∫⁻ ω, ‖μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω‖ₑ ^ q ∂μ =
      eLpNorm (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) (ENNReal.ofReal q) μ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top (hcond_lp j hj).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have h2 : ∫⁻ ω, ‖d j ω ^ 2‖ₑ ^ q ∂μ =
      eLpNorm (fun ω' ↦ d j ω' ^ 2) (ENNReal.ofReal q) μ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top (hsq_lp j hj).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have hint_c := integrable_abs_rpow_of_memLp hq0 (hcond_lp j hj)
  have hint_d : Integrable (fun ω ↦ |(d j ω ^ 2)| ^ q) μ :=
    integrable_abs_rpow_of_memLp hq0 (hsq_lp j hj)
  have hof1 : ENNReal.ofReal (∫ ω, |μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω| ^ q ∂μ) =
      eLpNorm (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) (ENNReal.ofReal q) μ ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall fun _ ↦ by positivity), ← h1]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, Real.eNorm_eq_ofReal_abs]
  have hof2 : ENNReal.ofReal (∫ ω, |(d j ω ^ 2)| ^ q ∂μ) =
      eLpNorm (fun ω' ↦ d j ω' ^ 2) (ENNReal.ofReal q) μ ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_d (.of_forall fun _ ↦ by positivity), ← h2]
    exact lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, Real.eNorm_eq_ofReal_abs]
  have heq_d : ∫ ω, |(d j ω ^ 2)| ^ q ∂μ = ∫ ω, |d j ω| ^ (2 * q) ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ abs_sq_rpow_eq (d j ω) q)
  rw [← heq_d, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity), hof1, hof2]
  exact ENNReal.rpow_le_rpow hle_norm hq0.le

private def clampCondSq (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (N : ℕ) (d : ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) : ℝ :=
  if j < N then max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) else 0

private def sqCenteredDiff (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (N : ℕ) (d : ℕ → Ω → ℝ)
    (j : ℕ) (ω : Ω) : ℝ :=
  if j < N then d j ω ^ 2 - clampCondSq μ ℱ N d j ω else 0

private def sumClampCondSq (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (N : ℕ) (d : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range N, clampCondSq μ ℱ N d j ω

/-- Shared centered-square decomposition step for `integral_sum_sq_rpow_le_aux`. -/
private lemma sq_centered_decomp [IsFiniteMeasure μ] {q : ℝ} (hq1 : 1 < q)
    {N : ℕ} {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * q)) μ) :
    (∀ j, StronglyMeasurable[ℱ j] (clampCondSq μ ℱ N d j)) ∧
    (∀ j < N, clampCondSq μ ℱ N d j =ᵐ[μ] μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) ∧
    (∀ j < N, Integrable (fun ω ↦ d j ω ^ 2) μ) ∧
    IsMartingaleDifference (sqCenteredDiff μ ℱ N d) ℱ μ ∧
    (∀ j < N, Integrable (fun ω ↦ |sqCenteredDiff μ ℱ N d j ω| ^ q) μ ∧
      ∫ ω, |sqCenteredDiff μ ℱ N d j ω| ^ q ∂μ ≤ 2 * ∫ ω, |d j ω| ^ (2 * q) ∂μ) ∧
    Integrable (fun ω ↦ sumClampCondSq μ ℱ N d ω ^ q) μ ∧
    ((fun ω ↦ sumClampCondSq μ ℱ N d ω ^ q) =ᵐ[μ]
      fun ω ↦ |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q) ∧
    (∫ ω, (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ∂μ ≤
      (2 : ℝ) ^ (q - 1) * ((∫ ω, sumClampCondSq μ ℱ N d ω ^ q ∂μ) +
        ∫ ω, |martingaleSum (sqCenteredDiff μ ℱ N d) N ω| ^ q ∂μ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hd_amb (j : ℕ) (hj : j < N) : StronglyMeasurable (d j) := (hd_sm j hj).mono (ℱ.le _)
  obtain ⟨hV_int_abs, hv_abs_int, hv_le_d⟩ :=
    integrable_sum_condExp_sq_rpow (ℱ := ℱ) hq1.le hd_amb hd_int
  have hv_sm (j : ℕ) : StronglyMeasurable[ℱ j] (clampCondSq μ ℱ N d j) := by
    by_cases hj : j < N
    · rw [show clampCondSq μ ℱ N d j =
          fun ω ↦ max 0 (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) by ext ω; simp [clampCondSq, hj]]
      have hce : StronglyMeasurable[ℱ j] (μ[fun ω' ↦ d j ω' ^ 2 | ℱ j]) :=
        stronglyMeasurable_condExp
      let _ : MeasurableSpace Ω := ℱ j
      exact stronglyMeasurable_const.sup hce
    · rw [show clampCondSq μ ℱ N d j = fun _ ↦ (0 : ℝ) by ext ω; simp [clampCondSq, hj]]
      exact stronglyMeasurable_const
  have hv_ae (j : ℕ) (hj : j < N) :
      clampCondSq μ ℱ N d j =ᵐ[μ] μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] := by
    filter_upwards [condExp_nonneg (.of_forall fun ω' ↦ sq_nonneg (d j ω'))] with ω hω
    have h0 : 0 ≤ μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω := hω
    simp [clampCondSq, hj, max_eq_right h0]
  have hd2_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ d j ω ^ 2) μ := by
    have h := integrable_abs_rpow_le_of_memLp two_pos (by linarith : 2 ≤ 2 * q) (hd_amb j hj)
      (hd_int j hj)
    exact h.congr (.of_forall fun ω ↦ by
      change |d j ω| ^ (2 : ℝ) = d j ω ^ 2
      rw [Real.rpow_two, sq_abs])
  have hZ_md : IsMartingaleDifference (sqCenteredDiff μ ℱ N d) ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < N
      · rw [show sqCenteredDiff μ ℱ N d j =
            (fun ω ↦ d j ω ^ 2) - clampCondSq μ ℱ N d j by ext ω; simp [sqCenteredDiff, hj]]
        let _ : MeasurableSpace Ω := ℱ (j + 1)
        exact ((hd_sm j hj).pow 2).sub ((hv_sm j).mono (ℱ.mono (Nat.le_succ j)))
      · rw [show sqCenteredDiff μ ℱ N d j = fun _ ↦ (0 : ℝ) by ext ω; simp [sqCenteredDiff, hj]]
        exact stronglyMeasurable_const
    · by_cases hj : j < N
      · have hv_int : Integrable (clampCondSq μ ℱ N d j) μ :=
          integrable_condExp.congr (hv_ae j hj).symm
        rw [show sqCenteredDiff μ ℱ N d j =
          (fun ω ↦ d j ω ^ 2) - clampCondSq μ ℱ N d j by ext ω; simp [sqCenteredDiff, hj]]
        exact (hd2_int j hj).sub hv_int
      · rw [show sqCenteredDiff μ ℱ N d j = fun _ ↦ (0 : ℝ) by ext ω; simp [sqCenteredDiff, hj]]
        exact integrable_const 0
    · by_cases hj : j < N
      · rw [show sqCenteredDiff μ ℱ N d j =
          (fun ω ↦ d j ω ^ 2) - clampCondSq μ ℱ N d j by ext ω; simp [sqCenteredDiff, hj]]
        have hv_int : Integrable (clampCondSq μ ℱ N d j) μ :=
          integrable_condExp.congr (hv_ae j hj).symm
        have hc1 := condExp_sub (hd2_int j hj) hv_int (ℱ j)
        have hc2 := condExp_of_stronglyMeasurable (ℱ.le j) (hv_sm j) hv_int
        filter_upwards [hc1, hv_ae j hj] with ω h1 h2
        have h1' : μ[(fun ω' ↦ d j ω' ^ 2) - clampCondSq μ ℱ N d j | ℱ j] ω =
            μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω - μ[clampCondSq μ ℱ N d j | ℱ j] ω := h1
        have hc2' : μ[clampCondSq μ ℱ N d j | ℱ j] ω = clampCondSq μ ℱ N d j ω := congrFun hc2 ω
        change μ[(fun ω' ↦ d j ω' ^ 2) - clampCondSq μ ℱ N d j | ℱ j] ω = 0
        linarith
      · rw [show sqCenteredDiff μ ℱ N d j = 0 by ext ω; simp [sqCenteredDiff, hj]]
        exact condExp_zero.eventuallyEq
  have hZ_int_q (j : ℕ) (hj : j < N) :
      Integrable (fun ω ↦ |sqCenteredDiff μ ℱ N d j ω| ^ q) μ ∧
      ∫ ω, |sqCenteredDiff μ ℱ N d j ω| ^ q ∂μ ≤ 2 * ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
    have hv_q_int : Integrable (fun ω ↦ clampCondSq μ ℱ N d j ω ^ q) μ := by
      refine (hv_abs_int j hj).congr ?_
      filter_upwards [hv_ae j hj] with ω hω
      have hv0 : 0 ≤ clampCondSq μ ℱ N d j ω := by simp [clampCondSq, hj]
      change |μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω| ^ q = clampCondSq μ ℱ N d j ω ^ q
      rw [← hω, abs_of_nonneg hv0]
    have hd_2q := hd_int j hj
    have hpt (ω : Ω) :
        |sqCenteredDiff μ ℱ N d j ω| ^ q ≤
          |d j ω| ^ (2 * q) + clampCondSq μ ℱ N d j ω ^ q := by
      simp only [sqCenteredDiff, ite_eq_left hj]
      have hv0 : 0 ≤ clampCondSq μ ℱ N d j ω := by simp [clampCondSq, hj]
      have hmax : |d j ω ^ 2 - clampCondSq μ ℱ N d j ω| ≤
          max (d j ω ^ 2) (clampCondSq μ ℱ N d j ω) := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [le_max_left (d j ω ^ 2) (clampCondSq μ ℱ N d j ω)],
          by linarith [sq_nonneg (d j ω), le_max_right (d j ω ^ 2) (clampCondSq μ ℱ N d j ω)]⟩
      have hr := Real.rpow_le_rpow (abs_nonneg _) hmax hq0.le
      have h2q : (d j ω ^ 2) ^ q = |d j ω| ^ (2 * q) := by
        rw [← abs_of_nonneg (sq_nonneg (d j ω))]; exact abs_sq_rpow_eq (d j ω) q
      rcases le_total (d j ω ^ 2) (clampCondSq μ ℱ N d j ω) with hle | hle
      · rw [max_eq_right hle] at hr; linarith [Real.rpow_nonneg (abs_nonneg (d j ω)) (2 * q)]
      · rw [max_eq_left hle, h2q] at hr; linarith [Real.rpow_nonneg hv0 q]
    have hZq_sm : StronglyMeasurable (fun ω ↦ |sqCenteredDiff μ ℱ N d j ω| ^ q) :=
      ((Real.continuous_rpow_const hq0.le).comp continuous_abs).comp_stronglyMeasurable
        ((hZ_md.stronglyMeasurable_succ j).mono (ℱ.le _))
    have hZq_int : Integrable (fun ω ↦ |sqCenteredDiff μ ℱ N d j ω| ^ q) μ :=
      (hd_2q.add hv_q_int).mono' hZq_sm.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]; exact hpt ω)
    refine ⟨hZq_int, ?_⟩
    have hv_int_le : ∫ ω, clampCondSq μ ℱ N d j ω ^ q ∂μ ≤ ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
      refine (integral_congr_ae ?_).trans_le (hv_le_d j hj)
      filter_upwards [hv_ae j hj] with ω hω
      have hv0 : 0 ≤ clampCondSq μ ℱ N d j ω := by simp [clampCondSq, hj]
      rw [← hω, abs_of_nonneg hv0]
    have hm := integral_mono hZq_int (hd_2q.add hv_q_int) hpt
    have had := integral_add hd_2q hv_q_int
    simp only [Pi.add_apply] at hm had
    linarith
  have hV_nn (ω : Ω) : 0 ≤ sumClampCondSq μ ℱ N d ω :=
    Finset.sum_nonneg fun j hj ↦ by simp [clampCondSq, Finset.mem_range.mp hj]
  have hV_ae : (fun ω ↦ sumClampCondSq μ ℱ N d ω ^ q) =ᵐ[μ]
      fun ω ↦ |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q := by
    filter_upwards [eventually_all.mpr fun j : Fin N ↦ hv_ae j.1 j.2] with ω hω
    have heq : sumClampCondSq μ ℱ N d ω =
        ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω :=
      Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    rw [← heq, abs_of_nonneg (hV_nn ω)]
  have hVq_int : Integrable (fun ω ↦ sumClampCondSq μ ℱ N d ω ^ q) μ := hV_int_abs.congr hV_ae.symm
  have hZq_sum_int : Integrable (fun ω ↦ |martingaleSum (sqCenteredDiff μ ℱ N d) N ω| ^ q) μ := by
    have hsum_lp := memLp_finset_sum_fun_local (Finset.range N) fun j hj ↦
      memLp_of_integrable_abs_rpow hq0
        ((hZ_md.stronglyMeasurable_succ j).mono (ℱ.le _))
        (hZ_int_q j (Finset.mem_range.mp hj)).1
    exact (integrable_abs_rpow_of_memLp hq0 hsum_lp).congr
      (.of_forall fun ω ↦ by dsimp only; rw [martingaleSum_def])
  have hS_pt (ω : Ω) : (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ≤
      (2 : ℝ) ^ (q - 1) *
        (sumClampCondSq μ ℱ N d ω ^ q + |martingaleSum (sqCenteredDiff μ ℱ N d) N ω| ^ q) := by
    have hid : ∑ j ∈ Finset.range N, d j ω ^ 2 =
        sumClampCondSq μ ℱ N d ω + martingaleSum (sqCenteredDiff μ ℱ N d) N ω := by
      dsimp only [sumClampCondSq]; rw [martingaleSum_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [sqCenteredDiff, Finset.mem_range.mp hj]
    have hle : ∑ j ∈ Finset.range N, d j ω ^ 2 ≤
        sumClampCondSq μ ℱ N d ω + |martingaleSum (sqCenteredDiff μ ℱ N d) N ω| := by
      rw [hid]; linarith [le_abs_self (martingaleSum (sqCenteredDiff μ ℱ N d) N ω)]
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle hq0.le).trans
      (add_rpow_le_two_rpow hq1.le (hV_nn ω) (abs_nonneg _))
  have hS_int := integrable_sum_sq_rpow hq1.le hd_amb hd_int
  have hmono := integral_mono hS_int ((hVq_int.add hZq_sum_int).const_mul ((2 : ℝ) ^ (q - 1))) hS_pt
  have hadd := integral_add hVq_int hZq_sum_int
  rw [integral_const_mul] at hmono
  simp only [Pi.add_apply] at hmono hadd
  rw [hadd] at hmono
  exact ⟨hv_sm, hv_ae, hd2_int, hZ_md, hZ_int_q, hVq_int, hV_ae, hmono⟩

private lemma integral_sum_sq_rpow_le_aux [IsFiniteMeasure μ] (k : ℕ) {q : ℝ}
    (hq1 : 1 < q) (hqk : q ≤ (2 : ℝ) ^ (k + 1)) {N : ℕ} {ℱ : Filtration ℕ mΩ}
    {d : ℕ → Ω → ℝ} (hd_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * q)) μ) :
    ∫ ω, (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ∂μ ≤
      burkholderRosenthalSqConstAux k q *
        ((∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ) := by
  induction k generalizing q d with
  | zero =>
    rw [pow_one] at hqk
    obtain ⟨_, _, _, hZ_md, hZ_int_q, _, hV_ae, hmono⟩ :=
      sq_centered_decomp hq1 hd_sm hd_int
    set Z := sqCenteredDiff μ ℱ N d
    have hvbe := hZ_md.integral_abs_martingaleSum_rpow_le hq1 hqk (T := N)
      (fun j hj ↦ (hZ_int_q j hj).1)
    have h2_le : (2 : ℝ) ^ (q - 1) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have h2mq : (2 : ℝ) ^ (2 - q) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have hZ_sum_le : ∑ j ∈ Finset.range N, ∫ ω, |Z j ω| ^ q ∂μ ≤
        2 * ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (hZ_int_q j (Finset.mem_range.mp hj)).2
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
    have hvbe' : ∫ ω, |martingaleSum Z N ω| ^ q ∂μ ≤
        4 * ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
      have hZ_nn : 0 ≤ ∑ j ∈ Finset.range N, ∫ ω, |Z j ω| ^ q ∂μ :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
      calc ∫ ω, |martingaleSum Z N ω| ^ q ∂μ
          ≤ (2 : ℝ) ^ (2 - q) * ∑ j ∈ Finset.range N, ∫ ω, |Z j ω| ^ q ∂μ := hvbe
        _ ≤ 2 * (2 * ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ) :=
            mul_le_mul h2mq hZ_sum_le hZ_nn zero_le_two
        _ = 4 * ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ := by ring
    rw [integral_congr_ae hV_ae] at hmono
    have hV_nn_int : 0 ≤ ∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    have hZ_nn_int : 0 ≤ ∫ ω, |martingaleSum Z N ω| ^ q ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    simp only [burkholderRosenthalSqConstAux]
    nlinarith [Real.rpow_nonneg zero_le_two (q - 1)]
  | succ k ih =>
    simp only [burkholderRosenthalSqConstAux]
    split_ifs with hle
    · exact ih hq1 hle hd_sm hd_int
    · push Not at hle
      have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
        (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ one_le_two (Nat.succ_pos k))
      have hq2 : 2 < q := h2_le_pow.trans_lt hle
      have hq0 : 0 < q := by linarith
      have hqh1 : 1 < q / 2 := by linarith
      have hqh_le : q / 2 ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ'] at hqk; linarith
      have hd_amb (j : ℕ) (hj : j < N) : StronglyMeasurable (d j) := (hd_sm j hj).mono (ℱ.le _)
      obtain ⟨_, hv_abs_int, _⟩ :=
        integrable_sum_condExp_sq_rpow (ℱ := ℱ) hq1.le hd_amb hd_int
      set v := clampCondSq μ ℱ N d
      set Z := sqCenteredDiff μ ℱ N d
      set V_fn := sumClampCondSq μ ℱ N d
      obtain ⟨hv_sm, hv_ae, hd2_int, hZ_md, hZ_int_q, hVq_int, hV_ae, hmono⟩ :=
        sq_centered_decomp hq1 hd_sm hd_int
      have hd4_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ d j ω ^ 4) μ := by
        have h := integrable_abs_rpow_le_of_memLp four_pos (by linarith : 4 ≤ 2 * q) (hd_amb j hj)
          (hd_int j hj)
        exact h.congr (.of_forall fun ω ↦ by
          dsimp only
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show |d j ω| ^ 4 = (|d j ω| ^ 2) ^ 2 by ring, sq_abs]; ring)
      have hZ_int_2qh (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ |Z j ω| ^ (2 * (q / 2))) μ := by
        simpa [mul_div_cancel₀ q two_ne_zero] using (hZ_int_q j hj).1
      have hZ_qv_eq (ω : Ω) :
          quadraticVariation (martingaleSum Z) N ω = ∑ j ∈ Finset.range N, Z j ω ^ 2 := by
        simp only [quadraticVariation_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [martingaleSum_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
      have hZ_quad_int : Integrable (fun ω ↦
          quadraticVariation (martingaleSum Z) N ω ^ (q / 2)) μ := by
        simpa only [hZ_qv_eq] using integrable_sum_sq_rpow hqh1.le
          (fun j hj ↦ (hZ_md.stronglyMeasurable_succ j).mono (ℱ.le _)) hZ_int_2qh
      have hbdg_Z : ∫ ω, |martingaleSum Z N ω| ^ q ∂μ ≤
          discreteBdgConst q * ∫ ω, (∑ j ∈ Finset.range N, Z j ω ^ 2) ^ (q / 2) ∂μ := by
        dsimp only [Z] at hZ_qv_eq hZ_quad_int ⊢
        have hb := hZ_md.martingale_martingaleSum.integral_abs_rpow_le_quadraticVariation
          (.of_forall fun _ ↦ martingaleSum_zero _ _) hq1.le N hZ_quad_int
        simpa only [hZ_qv_eq] using hb
      have hih_Z := ih hqh1 hqh_le (fun j _ ↦ hZ_md.stronglyMeasurable_succ j) hZ_int_2qh
      simp only [mul_div_cancel₀ q two_ne_zero] at hih_Z
      let S4_fn : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 4 | ℱ j] ω
      let W_fn : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, μ[fun ω' ↦ |d j ω'| ^ (2 * q) | ℱ j] ω
      have hV_nn (ω : Ω) : 0 ≤ V_fn ω :=
        Finset.sum_nonneg fun j hj ↦ by simp [clampCondSq, Finset.mem_range.mp hj]
      have hW_int : Integrable W_fn μ := integrable_finsetSum _ fun _ _ ↦ integrable_condExp
      have hW_nn_ae : ∀ᵐ ω ∂μ, 0 ≤ W_fn ω := by
        have hall : ∀ j : Fin N, ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ |d j.1 ω'| ^ (2 * q) | ℱ j.1] ω :=
          fun j ↦ condExp_nonneg (.of_forall fun ω' ↦ by positivity)
        filter_upwards [eventually_all.mpr hall] with ω hω
        exact Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      have hS4_nn_ae : ∀ᵐ ω ∂μ, 0 ≤ S4_fn ω := by
        have hall : ∀ j : Fin N, ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ d j.1 ω' ^ 4 | ℱ j.1] ω :=
          fun j ↦ condExp_nonneg (.of_forall fun ω' ↦ by positivity)
        filter_upwards [eventually_all.mpr hall] with ω hω
        exact Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      have hS4_zpow_ae : ∀ᵐ ω ∂μ, ∀ m : ℤ,
          S4_fn ω ≤ (2 : ℝ) ^ m * V_fn ω + ((2 : ℝ) ^ m) ^ (-(q - 2)) * W_fn ω := by
        rw [ae_all_iff]
        intro m
        have hj_ae (j : Fin N) :
            μ[fun ω' ↦ d j.1 ω' ^ 4 | ℱ j.1] ≤ᵐ[μ]
              fun ω ↦ (2 : ℝ) ^ m * v j.1 ω +
                ((2 : ℝ) ^ m) ^ (-(q - 2)) * μ[fun ω' ↦ |d j.1 ω'| ^ (2 * q) | ℱ j.1] ω := by
          have hm1 := condExp_mono (hd4_int j.1 j.2)
            (((hd2_int j.1 j.2).const_mul ((2 : ℝ) ^ m)).add
              ((hd_int j.1 j.2).const_mul (((2 : ℝ) ^ m) ^ (-(q - 2)))))
            (.of_forall fun ω' ↦ pow_four_le_zpow_two_mul_sq_add hq2 m) (m := ℱ j.1)
          have had := condExp_add ((hd2_int j.1 j.2).const_mul ((2 : ℝ) ^ m))
            ((hd_int j.1 j.2).const_mul (((2 : ℝ) ^ m) ^ (-(q - 2)))) (ℱ j.1)
          have hsm1 := condExp_smul (μ := μ) ((2 : ℝ) ^ m) (fun ω' ↦ d j.1 ω' ^ 2) (ℱ j.1)
          have hsm2 := condExp_smul (μ := μ) (((2 : ℝ) ^ m) ^ (-(q - 2)))
            (fun ω' ↦ |d j.1 ω'| ^ (2 * q)) (ℱ j.1)
          filter_upwards [hm1, had, hsm1, hsm2, hv_ae j.1 j.2] with ω h1 h2 h3 h4 h5
          have h2' : μ[(fun ω' ↦ (2 : ℝ) ^ m * d j.1 ω' ^ 2) +
              (fun ω' ↦ ((2 : ℝ) ^ m) ^ (-(q - 2)) * |d j.1 ω'| ^ (2 * q)) | ℱ j.1] ω =
              μ[fun ω' ↦ (2 : ℝ) ^ m * d j.1 ω' ^ 2 | ℱ j.1] ω +
              μ[fun ω' ↦ ((2 : ℝ) ^ m) ^ (-(q - 2)) * |d j.1 ω'| ^ (2 * q) | ℱ j.1] ω := h2
          have h3' : μ[fun ω' ↦ (2 : ℝ) ^ m * d j.1 ω' ^ 2 | ℱ j.1] ω =
              (2 : ℝ) ^ m * μ[fun ω' ↦ d j.1 ω' ^ 2 | ℱ j.1] ω := h3
          have h4' : μ[fun ω' ↦ ((2 : ℝ) ^ m) ^ (-(q - 2)) * |d j.1 ω'| ^ (2 * q) | ℱ j.1] ω =
              ((2 : ℝ) ^ m) ^ (-(q - 2)) * μ[fun ω' ↦ |d j.1 ω'| ^ (2 * q) | ℱ j.1] ω := h4
          have h1' : μ[fun ω' ↦ d j.1 ω' ^ 4 | ℱ j.1] ω ≤ _ := h1
          rw [show v j.1 ω = μ[fun ω' ↦ d j.1 ω' ^ 2 | ℱ j.1] ω from h5]
          linarith
        filter_upwards [eventually_all.mpr hj_ae] with ω hω
        dsimp only [S4_fn, V_fn, sumClampCondSq, W_fn]
        calc ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 4 | ℱ j] ω
            ≤ ∑ j ∈ Finset.range N, ((2 : ℝ) ^ m * v j ω +
                ((2 : ℝ) ^ m) ^ (-(q - 2)) * μ[fun ω' ↦ |d j ω'| ^ (2 * q) | ℱ j] ω) :=
              Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
          _ = (2 : ℝ) ^ m * (∑ j ∈ Finset.range N, v j ω) +
              ((2 : ℝ) ^ m) ^ (-(q - 2)) *
                ∑ j ∈ Finset.range N, μ[fun ω' ↦ |d j ω'| ^ (2 * q) | ℱ j] ω := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hZ2_cond_ae : ∀ᵐ ω ∂μ,
          |(∑ j ∈ Finset.range N, μ[fun ω' ↦ Z j ω' ^ 2 | ℱ j] ω)| ^ (q / 2) ≤
            (12 : ℝ) ^ (q / 2) * (V_fn ω ^ q + W_fn ω) := by
        have hZ2_le (j : Fin N) :
            μ[fun ω' ↦ Z j.1 ω' ^ 2 | ℱ j.1] ≤ᵐ[μ]
              fun ω ↦ μ[fun ω' ↦ d j.1 ω' ^ 4 | ℱ j.1] ω + v j.1 ω ^ 2 := by
          have hvq_int : Integrable (fun ω ↦ |v j.1 ω| ^ q) μ := by
            refine (hv_abs_int j.1 j.2).congr ?_
            filter_upwards [hv_ae j.1 j.2] with ω hω
            dsimp only [v]; rw [← hω]
          have hv2_int : Integrable (fun ω ↦ v j.1 ω ^ 2) μ := by
            have h1 := integrable_abs_rpow_le_of_memLp two_pos hq2.le
              ((hv_sm j.1).mono (ℱ.le j.1)) hvq_int
            exact h1.congr (.of_forall fun ω ↦ by
              change |v j.1 ω| ^ (2 : ℝ) = v j.1 ω ^ 2
              rw [Real.rpow_two, sq_abs])
          have hZ2_int : Integrable (fun ω' ↦ Z j.1 ω' ^ 2) μ := by
            have h := integrable_abs_rpow_le_of_memLp two_pos hq2.le
              ((hZ_md.stronglyMeasurable_succ j.1).mono (ℱ.le _)) (hZ_int_q j.1 j.2).1
            exact h.congr (.of_forall fun ω ↦ by
              change |Z j.1 ω| ^ (2 : ℝ) = Z j.1 ω ^ 2
              rw [Real.rpow_two, sq_abs])
          have hm1 := condExp_mono hZ2_int ((hd4_int j.1 j.2).add hv2_int)
            (.of_forall fun ω' ↦ by
              change Z j.1 ω' ^ 2 ≤ d j.1 ω' ^ 4 + v j.1 ω' ^ 2
              simp only [Z, sqCenteredDiff, ite_eq_left j.2]
              have hv0 : 0 ≤ v j.1 ω' := by simp [v, clampCondSq, j.2]
              nlinarith [sq_nonneg (d j.1 ω'), mul_nonneg (sq_nonneg (d j.1 ω')) hv0])
            (m := ℱ j.1)
          have had := condExp_add (hd4_int j.1 j.2) hv2_int (ℱ j.1)
          have hcv := condExp_of_stronglyMeasurable (ℱ.le j.1) ((hv_sm j.1).pow 2) hv2_int
          filter_upwards [hm1, had] with ω h1 h2
          have h1' : μ[fun ω' ↦ Z j.1 ω' ^ 2 | ℱ j.1] ω ≤ _ := h1
          have h2' : μ[(fun ω' ↦ d j.1 ω' ^ 4) + (fun ω' ↦ v j.1 ω' ^ 2) | ℱ j.1] ω =
              μ[fun ω' ↦ d j.1 ω' ^ 4 | ℱ j.1] ω + μ[fun ω' ↦ v j.1 ω' ^ 2 | ℱ j.1] ω := h2
          have hcv' : μ[fun ω' ↦ v j.1 ω' ^ 2 | ℱ j.1] ω = v j.1 ω ^ 2 := congrFun hcv ω
          linarith
        have hZ2_nn (j : Fin N) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ Z j.1 ω' ^ 2 | ℱ j.1] ω :=
          condExp_nonneg (.of_forall fun ω' ↦ sq_nonneg _)
        filter_upwards [eventually_all.mpr hZ2_le, eventually_all.mpr hZ2_nn,
          hS4_nn_ae, hW_nn_ae, hS4_zpow_ae] with ω hle_j hnn_j hS4_0 hW_0 hzpow
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, μ[fun ω' ↦ Z j ω' ^ 2 | ℱ j] ω :=
          Finset.sum_nonneg fun j hj ↦ hnn_j ⟨j, Finset.mem_range.mp hj⟩
        have hv2_sum_le : ∑ j ∈ Finset.range N, v j ω ^ 2 ≤ V_fn ω ^ 2 :=
          sum_sq_le_sq_sum _ fun j hj ↦ by simp [v, clampCondSq, Finset.mem_range.mp hj]
        have hsum_le : ∑ j ∈ Finset.range N, μ[fun ω' ↦ Z j ω' ^ 2 | ℱ j] ω ≤
            S4_fn ω + V_fn ω ^ 2 := by
          calc ∑ j ∈ Finset.range N, μ[fun ω' ↦ Z j ω' ^ 2 | ℱ j] ω
              ≤ ∑ j ∈ Finset.range N, (μ[fun ω' ↦ d j ω' ^ 4 | ℱ j] ω + v j ω ^ 2) :=
                Finset.sum_le_sum fun j hj ↦ hle_j ⟨j, Finset.mem_range.mp hj⟩
            _ = S4_fn ω + ∑ j ∈ Finset.range N, v j ω ^ 2 := Finset.sum_add_distrib
            _ ≤ S4_fn ω + V_fn ω ^ 2 := add_le_add le_rfl hv2_sum_le
        have hS4_rpow := rpow_half_of_forall_zpow_le hq2 hS4_0 (hV_nn ω) hW_0 hzpow
        have hV2_rpow : (V_fn ω ^ 2) ^ (q / 2) = V_fn ω ^ q := by
          rw [← Real.rpow_natCast (V_fn ω) 2, ← Real.rpow_mul (hV_nn ω)]
          congr 1; push_cast; ring
        have h2_le_4 : (2 : ℝ) ^ (q / 2 - 1) ≤ (2 : ℝ) ^ (q / 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have hVq_nn : 0 ≤ V_fn ω ^ q := Real.rpow_nonneg (hV_nn ω) q
        have hcomb : (S4_fn ω + V_fn ω ^ 2) ^ (q / 2) ≤
            (12 : ℝ) ^ (q / 2) * (V_fn ω ^ q + W_fn ω) := by
          have h31 : (3 : ℝ) ^ (q / 2) + 1 ≤ (6 : ℝ) ^ (q / 2) := by
            have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (q / 2) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (q / 2) :=
              (Real.rpow_one 2).symm.trans_le
                (Real.rpow_le_rpow_of_exponent_le one_le_two hqh1.le)
            calc (3 : ℝ) ^ (q / 2) + 1 ≤ 2 * (3 : ℝ) ^ (q / 2) := by linarith
              _ ≤ (2 : ℝ) ^ (q / 2) * (3 : ℝ) ^ (q / 2) :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = (6 : ℝ) ^ (q / 2) := by
                  rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
          calc (S4_fn ω + V_fn ω ^ 2) ^ (q / 2)
              ≤ (2 : ℝ) ^ (q / 2 - 1) * (S4_fn ω ^ (q / 2) + (V_fn ω ^ 2) ^ (q / 2)) :=
                add_rpow_le_two_rpow hqh1.le hS4_0 (sq_nonneg _)
            _ ≤ (2 : ℝ) ^ (q / 2) * ((3 : ℝ) ^ (q / 2) * (V_fn ω ^ q + W_fn ω) + V_fn ω ^ q) := by
                rw [hV2_rpow]
                exact mul_le_mul h2_le_4 (add_le_add hS4_rpow le_rfl)
                  (add_nonneg (Real.rpow_nonneg hS4_0 _) hVq_nn) (by positivity)
            _ ≤ (2 : ℝ) ^ (q / 2) * (((3 : ℝ) ^ (q / 2) + 1) * (V_fn ω ^ q + W_fn ω)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith
            _ ≤ (2 : ℝ) ^ (q / 2) * ((6 : ℝ) ^ (q / 2) * (V_fn ω ^ q + W_fn ω)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h31 (add_nonneg hVq_nn hW_0)) (by positivity)
            _ = (12 : ℝ) ^ (q / 2) * (V_fn ω ^ q + W_fn ω) := by
                rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
        rw [abs_of_nonneg hsum_nn]
        exact (Real.rpow_le_rpow hsum_nn hsum_le (by positivity)).trans hcomb
      obtain ⟨hZ2_cond_int, _, _⟩ := integrable_sum_condExp_sq_rpow (ℱ := ℱ) hqh1.le
        (fun j hj ↦ (hZ_md.stronglyMeasurable_succ j).mono (ℱ.le _)) hZ_int_2qh
      have hW_int_eq : ∫ ω, W_fn ω ∂μ = ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
        dsimp only [W_fn]
        rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
        exact Finset.sum_congr rfl fun j _ ↦ integral_condExp (ℱ.le j)
      have hZ2_int_le :
          ∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ Z j ω' ^ 2 | ℱ j] ω)| ^ (q / 2) ∂μ ≤
            (12 : ℝ) ^ (q / 2) * ((∫ ω, V_fn ω ^ q ∂μ) +
              ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ) := by
        have hm := integral_mono_ae hZ2_cond_int
          ((hVq_int.add hW_int).const_mul ((12 : ℝ) ^ (q / 2))) hZ2_cond_ae
        have hadd := integral_add hVq_int hW_int
        rw [integral_const_mul] at hm
        simp only [Pi.add_apply] at hm hadd
        rw [hadd, hW_int_eq] at hm
        exact hm
      set A : ℝ := (∫ ω, V_fn ω ^ q ∂μ) + ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ
      have hV_int_nn : 0 ≤ ∫ ω, V_fn ω ^ q ∂μ :=
        integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) q
      have hZ_sum_le : ∑ j ∈ Finset.range N, ∫ ω, |Z j ω| ^ q ∂μ ≤ 2 * A := by
        have h1 : ∑ j ∈ Finset.range N, ∫ ω, |Z j ω| ^ q ∂μ ≤
            2 * ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj ↦ (hZ_int_q j (Finset.mem_range.mp hj)).2
        dsimp only [A]; linarith
      have hcih_pos := burkholderRosenthalSqConstAux_pos k (q / 2)
      have hbdg_pos := discreteBdgConst_pos q
      have hih_comb : ∫ ω, (∑ j ∈ Finset.range N, Z j ω ^ 2) ^ (q / 2) ∂μ ≤
          burkholderRosenthalSqConstAux k (q / 2) * ((12 : ℝ) ^ (q / 2) + 2) * A := by
        calc ∫ ω, (∑ j ∈ Finset.range N, Z j ω ^ 2) ^ (q / 2) ∂μ
            ≤ burkholderRosenthalSqConstAux k (q / 2) *
                ((12 : ℝ) ^ (q / 2) * A + 2 * A) :=
              hih_Z.trans (mul_le_mul_of_nonneg_left
                (add_le_add hZ2_int_le hZ_sum_le) hcih_pos.le)
          _ = burkholderRosenthalSqConstAux k (q / 2) * ((12 : ℝ) ^ (q / 2) + 2) * A := by ring
      have hZ_tot : ∫ ω, |martingaleSum Z N ω| ^ q ∂μ ≤
          discreteBdgConst q * burkholderRosenthalSqConstAux k (q / 2) *
            ((12 : ℝ) ^ (q / 2) + 2) * A :=
        hbdg_Z.trans ((mul_le_mul_of_nonneg_left hih_comb hbdg_pos.le).trans_eq (by ring))
      have htot : ∫ ω, (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ∂μ ≤
          (2 : ℝ) ^ (q - 1) *
            (1 + discreteBdgConst q * burkholderRosenthalSqConstAux k (q / 2) *
              ((12 : ℝ) ^ (q / 2) + 2)) * A := by
        have hV_le_A : ∫ ω, V_fn ω ^ q ∂μ ≤ A :=
          le_add_of_nonneg_right
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
        calc ∫ ω, (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ∂μ
            ≤ (2 : ℝ) ^ (q - 1) * (A +
                discreteBdgConst q * burkholderRosenthalSqConstAux k (q / 2) *
                  ((12 : ℝ) ^ (q / 2) + 2) * A) :=
              hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hV_le_A hZ_tot) (by positivity))
          _ = _ := by ring
      dsimp only [A] at htot
      rwa [integral_congr_ae hV_ae] at htot

/-- **Optional-to-predictable quadratic-variation $L^q$ transfer inequality** ($q \ge 1$): for any
finite measure space, filtration $\mathcal{F}$, horizon $N$, and sequence $(d_j)_{j < N}$ with
$d_j$ strongly $\mathcal{F}_{j+1}$-measurable and $|d_j|^{2q} \in L^1(\mu)$,
`∫ (∑ j < N, d j ^ 2) ^ q ∂μ ≤ burkholderRosenthalSqConst q *
  (∫ |∑ j < N, μ[d j ^ 2 | ℱ j]| ^ q ∂μ + ∑ j < N, ∫ |d j| ^ (2 * q) ∂μ)`. -/
theorem integral_sum_sq_rpow_le_predictable [IsFiniteMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    {N : ℕ} {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * q)) μ) :
    ∫ ω, (∑ j ∈ Finset.range N, d j ω ^ 2) ^ q ∂μ ≤
      burkholderRosenthalSqConst q *
        ((∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ q ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 * q) ∂μ) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [burkholderRosenthalSqConst_one, Real.rpow_one, one_mul, mul_one]
    have hd2_int (j : ℕ) (hj : j < N) : Integrable (fun ω ↦ d j ω ^ 2) μ :=
      (hd_int j hj).congr (.of_forall fun ω ↦ by
        change |d j ω| ^ (2 * (1 : ℝ)) = d j ω ^ 2
        rw [mul_one, Real.rpow_two, sq_abs])
    rw [integral_finsetSum _ fun j hj ↦ hd2_int j (Finset.mem_range.mp hj)]
    have hce_sum : ∑ j ∈ Finset.range N, ∫ ω, d j ω ^ 2 ∂μ =
        ∫ ω, (∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) ∂μ := by
      rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_condExp (ℱ.le j)).symm
    have hle_abs : ∫ ω, (∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) ∂μ ≤
        ∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ∂μ := by
      have hint_s : Integrable (fun ω ↦ ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω) μ :=
        integrable_finsetSum _ fun _ _ ↦ integrable_condExp
      exact integral_mono hint_s hint_s.abs fun _ ↦ le_abs_self _
    have hnn : 0 ≤ ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ (2 : ℝ) ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
    linarith
  · dsimp only [burkholderRosenthalSqConst]
    rw [ite_eq_right (not_le.mpr hq1)]
    set k : ℕ := Nat.clog 2 (Nat.ceil q)
    have hqk : q ≤ (2 : ℝ) ^ (k + 1) := by
      have h1 : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
      have h2 : Nat.ceil q ≤ 2 ^ k := Nat.le_pow_clog one_lt_two (Nat.ceil q)
      have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ one_le_two (Nat.le_succ k)
      exact h1.trans ((by exact_mod_cast h2 : (Nat.ceil q : ℝ) ≤ (2 : ℝ) ^ k).trans h3)
    exact integral_sum_sq_rpow_le_aux k hq1 hqk hd_sm hd_int

/-- **Finite-horizon upper Burkholder–Rosenthal inequality** ($p \ge 2$): for any finite measure
space, filtration $\mathcal{F}$, horizon $N$, and martingale difference sequence $(d_j)_{j < N}$
with $|d_j|^p \in L^1(\mu)$,
`∫ |∑ j < N, d j| ^ p ∂μ ≤ burkholderRosenthalConst p *
  (∫ |∑ j < N, μ[d j ^ 2 | ℱ j]| ^ (p / 2) ∂μ + ∑ j < N, ∫ |d j| ^ p ∂μ)`. -/
theorem integral_abs_sum_rpow_le_predictable [IsFiniteMeasure μ] {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (d j))
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ p) μ)
    (hd_zero : ∀ j < N, μ[d j | ℱ j] =ᵐ[μ] 0) :
    ∫ ω, |∑ j ∈ Finset.range N, d j ω| ^ p ∂μ ≤
      burkholderRosenthalConst p *
        ((∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ (p / 2) ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ p ∂μ) := by
  let d' : ℕ → Ω → ℝ := fun j ω ↦ if j < N then d j ω else 0
  have hd'_md : IsMartingaleDifference d' ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < N
      · rw [show d' j = d j by ext ω; simp [d', hj]]
        exact hd_sm j hj
      · rw [show d' j = fun _ ↦ (0 : ℝ) by ext ω; simp [d', hj]]
        exact stronglyMeasurable_const
    · by_cases hj : j < N
      · rw [show d' j = d j by ext ω; simp [d', hj]]
        have h1 := integrable_abs_rpow_le_of_memLp one_pos (by linarith : 1 ≤ p)
          ((hd_sm j hj).mono (ℱ.le _)) (hd_int j hj)
        have hlp1 := memLp_of_integrable_abs_rpow one_pos ((hd_sm j hj).mono (ℱ.le _)) h1
        rw [ENNReal.ofReal_one] at hlp1
        exact memLp_one_iff_integrable.mp hlp1
      · rw [show d' j = fun _ ↦ (0 : ℝ) by ext ω; simp [d', hj]]
        exact integrable_const 0
    · by_cases hj : j < N
      · rw [show d' j = d j by ext ω; simp [d', hj]]
        exact hd_zero j hj
      · rw [show d' j = 0 by ext ω; simp [d', hj]]
        exact condExp_zero.eventuallyEq
  have hqv_eq (ω : Ω) :
      quadraticVariation (martingaleSum d') N ω = ∑ j ∈ Finset.range N, d j ω ^ 2 := by
    simp only [quadraticVariation_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [martingaleSum_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
    simp [d', Finset.mem_range.mp hj]
  have hp_2qh : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * (p / 2))) μ := by
    intro j hj; simpa [mul_div_cancel₀ p two_ne_zero] using hd_int j hj
  have hquad_int : Integrable (fun ω ↦ quadraticVariation (martingaleSum d') N ω ^ (p / 2)) μ := by
    simpa only [hqv_eq] using integrable_sum_sq_rpow (by linarith : 1 ≤ p / 2)
      (fun j hj ↦ (hd_sm j hj).mono (ℱ.le _)) hp_2qh
  have hbdg := hd'_md.martingale_martingaleSum.integral_abs_rpow_le_quadraticVariation
    (.of_forall fun _ ↦ martingaleSum_zero d' _) (by linarith : 1 ≤ p) N hquad_int
  have hsum_eq (ω : Ω) : martingaleSum d' N ω = ∑ j ∈ Finset.range N, d j ω := by
    rw [martingaleSum_def]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [d', Finset.mem_range.mp hj]
  simp only [hsum_eq, hqv_eq] at hbdg
  have hsq := integral_sum_sq_rpow_le_predictable (by linarith : 1 ≤ p / 2) hd_sm hp_2qh
  simp only [mul_div_cancel₀ p two_ne_zero] at hsq
  exact hbdg.trans ((mul_le_mul_of_nonneg_left hsq (discreteBdgConst_pos p).le).trans_eq
    (by rw [burkholderRosenthalConst_def, mul_assoc]))

/-- **Burkholder–Rosenthal inequality for `MeasureTheory.IsMartingaleDifference`** ($p \ge 2$). -/
theorem IsMartingaleDifference.integral_abs_martingaleSum_rpow_le_predictable [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp : 2 ≤ p) (N : ℕ) (hd_int : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ p) μ) :
    ∫ ω, |martingaleSum d N ω| ^ p ∂μ ≤
      burkholderRosenthalConst p *
        ((∫ ω, |(∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ (p / 2) ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |d j ω| ^ p ∂μ) := by
  simp_rw [martingaleSum_def]
  exact integral_abs_sum_rpow_le_predictable hp (fun j _ ↦ hd.stronglyMeasurable_succ j) hd_int
    (fun j _ ↦ hd.condExp_ae_eq_zero j)

/-- **Maximal Burkholder–Rosenthal inequality** for martingales $M$ with $M_0 = 0$ $\mu$-a.e. and
$p \ge 2$ in terms of `MeasureTheory.predictableQuadVariation`:
`∫ (sup_{k ≤ N} |M k|) ^ p ∂μ ≤ burkholderRosenthalConst p *
  (∫ |⟨M⟩ N| ^ (p / 2) ∂μ + ∑ j < N, ∫ |M (j + 1) - M j| ^ p ∂μ)`. -/
theorem Martingale.integral_partialSups_abs_rpow_le_predictableQuadVariation [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |M (j + 1) ω - M j ω| ^ p) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      burkholderRosenthalConst p *
        ((∫ ω, |predictableQuadVariation M ℱ μ N ω| ^ (p / 2) ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |M (j + 1) ω - M j ω| ^ p ∂μ) := by
  let d : ℕ → Ω → ℝ := fun j ω ↦ M (j + 1) ω - M j ω
  have hd_sm (j : ℕ) (_ : j < N) : StronglyMeasurable[ℱ (j + 1)] (d j) :=
    (hM.stronglyMeasurable (j + 1)).sub ((hM.stronglyMeasurable j).mono (ℱ.mono (Nat.le_succ j)))
  have hp_2qh : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * (p / 2))) μ := by
    intro j hj; simpa [mul_div_cancel₀ p two_ne_zero] using hd_int j hj
  have hqv_eq (ω : Ω) : quadraticVariation M N ω = ∑ j ∈ Finset.range N, d j ω ^ 2 := by
    simp only [quadraticVariation_def, d, Real.norm_eq_abs, sq_abs]
  have hquad_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
    simpa only [hqv_eq] using integrable_sum_sq_rpow (by linarith : 1 ≤ p / 2)
      (fun j hj ↦ (hd_sm j hj).mono (ℱ.le _)) hp_2qh
  have hbdg := hM.integral_partialSups_abs_rpow_le_quadraticVariation hM0 (by linarith : 1 ≤ p) N
    hquad_int
  simp only [hqv_eq] at hbdg
  have hsq := integral_sum_sq_rpow_le_predictable (by linarith : 1 ≤ p / 2) hd_sm hp_2qh
  simp only [mul_div_cancel₀ p two_ne_zero] at hsq
  have hpqv (ω : Ω) : predictableQuadVariation M ℱ μ N ω =
      ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω := by
    simp only [predictableQuadVariation_def, d, Real.norm_eq_abs, sq_abs]
  simp_rw [← hpqv] at hsq
  exact hbdg.trans ((mul_le_mul_of_nonneg_left hsq (discreteBdgConst_pos p).le).trans_eq
    (by rw [burkholderRosenthalConst_def, mul_assoc]))

/-- **Terminal Burkholder–Rosenthal inequality** for martingales $M$ with $M_0 = 0$ $\mu$-a.e. and
$p \ge 2$ in terms of `MeasureTheory.predictableQuadVariation`. -/
theorem Martingale.integral_abs_rpow_le_predictableQuadVariation [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hd_int : ∀ j < N, Integrable (fun ω ↦ |M (j + 1) ω - M j ω| ^ p) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤
      burkholderRosenthalConst p *
        ((∫ ω, |predictableQuadVariation M ℱ μ N ω| ^ (p / 2) ∂μ) +
          ∑ j ∈ Finset.range N, ∫ ω, |M (j + 1) ω - M j ω| ^ p ∂μ) := by
  let d : ℕ → Ω → ℝ := fun j ω ↦ M (j + 1) ω - M j ω
  have hd_sm (j : ℕ) (_ : j < N) : StronglyMeasurable[ℱ (j + 1)] (d j) :=
    (hM.stronglyMeasurable (j + 1)).sub ((hM.stronglyMeasurable j).mono (ℱ.mono (Nat.le_succ j)))
  have hp_2qh : ∀ j < N, Integrable (fun ω ↦ |d j ω| ^ (2 * (p / 2))) μ := by
    intro j hj; simpa [mul_div_cancel₀ p two_ne_zero] using hd_int j hj
  have hqv_eq (ω : Ω) : quadraticVariation M N ω = ∑ j ∈ Finset.range N, d j ω ^ 2 := by
    simp only [quadraticVariation_def, d, Real.norm_eq_abs, sq_abs]
  have hquad_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
    simpa only [hqv_eq] using integrable_sum_sq_rpow (by linarith : 1 ≤ p / 2)
      (fun j hj ↦ (hd_sm j hj).mono (ℱ.le _)) hp_2qh
  have hbdg := hM.integral_abs_rpow_le_quadraticVariation hM0 (by linarith : 1 ≤ p) N hquad_int
  simp only [hqv_eq] at hbdg
  have hsq := integral_sum_sq_rpow_le_predictable (by linarith : 1 ≤ p / 2) hd_sm hp_2qh
  simp only [mul_div_cancel₀ p two_ne_zero] at hsq
  have hpqv (ω : Ω) : predictableQuadVariation M ℱ μ N ω =
      ∑ j ∈ Finset.range N, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω := by
    simp only [predictableQuadVariation_def, d, Real.norm_eq_abs, sq_abs]
  simp_rw [← hpqv] at hsq
  exact hbdg.trans ((mul_le_mul_of_nonneg_left hsq (discreteBdgConst_pos p).le).trans_eq
    (by rw [burkholderRosenthalConst_def, mul_assoc]))

end CoreProof

/-! ### Non-vacuity witness on `Bool` -/

section Witness

/-- Non-vacuity witness on `Bool`: a non-constant centered Rademacher step on `Bool` satisfies all
hypotheses of `MeasureTheory.IsMartingaleDifference.integral_abs_martingaleSum_rpow_le_predictable`
simultaneously across both the base regime ($p = 3$, $p / 2 = 3 / 2 \le 2$) and the recursive BDG
regime ($p = 6$, $p / 2 = 3 > 2$) with strictly positive $L^p$ norm. -/
theorem exists_nontrivial_burkholderRosenthal_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧
      (∃ b₁ b₂ : Bool, d 0 b₁ ≠ d 0 b₂) ∧
      ∀ p ∈ ({(3 : ℝ), (6 : ℝ)} : Set ℝ),
        0 < ∫ ω, |martingaleSum d 1 ω| ^ p ∂μ ∧
        ∫ ω, |martingaleSum d 1 ω| ^ p ∂μ ≤
          burkholderRosenthalConst p *
            ((∫ ω, |(∑ j ∈ Finset.range 1, μ[fun ω' ↦ d j ω' ^ 2 | ℱ j] ω)| ^ (p / 2) ∂μ) +
              ∑ j ∈ Finset.range 1, ∫ ω, |d j ω| ^ p ∂μ) := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ← two_mul, ENNReal.mul_inv_cancel]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let d : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  have hd_md : IsMartingaleDifference d ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun n ↦ ?_, fun _ ↦ .of_finite, fun n ↦ ?_⟩
    · have htop : ℱ (n + 1) = ⊤ := by simp [ℱ]
      rw [htop]; exact StronglyMeasurable.of_discrete
    · cases n with
      | zero =>
        change μ[d 0 | ⊥] =ᵐ[μ] 0
        rw [condExp_bot]
        have hint0 : ∫ b, d 0 b ∂μ = 0 := by
          rw [integral_fintype .of_finite, Fintype.sum_bool]
          simp [μ, d, Measure.real_def]
        rw [hint0]
        exact EventuallyEq.rfl
      | succ k =>
        have hzero : d (k + 1) = 0 := by ext b; simp [d]
        rw [hzero]; exact condExp_zero.eventuallyEq
  refine ⟨μ, ℱ, d, inferInstance, hprob, hd_md, ⟨true, false, by simp [d]; norm_num⟩, ?_⟩
  intro p hp
  have hp2 : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hfn_eq : (fun ω : Bool ↦ |martingaleSum d 1 ω| ^ p) = fun _ ↦ (1 : ℝ) := by
    ext b; cases b <;> simp [martingaleSum_def, d]
  have hval : ∫ ω, |martingaleSum d 1 ω| ^ p ∂μ = 1 := by
    rw [hfn_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨by rw [hval]; exact zero_lt_one,
    hd_md.integral_abs_martingaleSum_rpow_le_predictable hp2 1 fun _ _ ↦ .of_finite⟩

end Witness

end MeasureTheory

end
