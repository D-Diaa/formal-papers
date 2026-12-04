module

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $M$-Condition $N$-Functions, Inverse Scaling, and Legendre–Fenchel Conjugation

Multiplicative $M$-condition `PaperLib.MeasureTheory.HasMCondition U M` on real $N$-functions
(`MeasureTheory.IsNFunction`), global `Δ₂` doubling, polynomial growth at infinity, weighted
`L¹(0, 1)` integrability of `U (1 / s) * s ^ r`, stability under outer powers and composition,
inverse scaling `MeasureTheory.nFunctionInv (V ∘ U)`, the positive half-line Legendre–Fenchel
function `PaperLib.MeasureTheory.legendreConj`, Kalamajska monotonicity of
`s₁ / nFunctionInv U (s₁ / s₂)`, and concrete positive and negative witnesses.

## Main declarations
* `PaperLib.MeasureTheory.HasMCondition`, `PaperLib.MeasureTheory.hasMCondition_def`,
  `PaperLib.MeasureTheory.hasMCondition_iff`, `PaperLib.MeasureTheory.HasMCondition.pos`,
  `PaperLib.MeasureTheory.HasMCondition.le`,
  `PaperLib.MeasureTheory.HasMCondition.satisfiesDelta2`,
  `PaperLib.MeasureTheory.HasMCondition.rpow_of_one_le`,
  `PaperLib.MeasureTheory.HasMCondition.exists_integrableOn_comp_inv_mul_rpow`,
  `PaperLib.MeasureTheory.IsNFunction.rpow`,
  `PaperLib.MeasureTheory.HasMCondition.rpow_of_nonneg`,
  `PaperLib.MeasureTheory.HasMCondition.rpow`,
  `PaperLib.MeasureTheory.IsNFunction.comp`, `PaperLib.MeasureTheory.HasMCondition.comp`.
* `PaperLib.MeasureTheory.IsNFunction.nFunctionInv_mul_ge_min`,
  `PaperLib.MeasureTheory.IsNFunction.apply_comp_nFunctionInv`,
  `PaperLib.MeasureTheory.IsNFunction.nFunctionInv_comp_apply`,
  `PaperLib.MeasureTheory.legendreConj`, `PaperLib.MeasureTheory.legendreConj_def`,
  `PaperLib.MeasureTheory.legendreConj_zero_apply`,
  `PaperLib.MeasureTheory.IsNFunction.legendreConj_nonneg`,
  `PaperLib.MeasureTheory.IsNFunction.legendreConj_zero`,
  `PaperLib.MeasureTheory.legendreConj_eq_nComplement`,
  `PaperLib.MeasureTheory.IsNFunction.div_nFunctionInv_monotoneOn_left`,
  `PaperLib.MeasureTheory.IsNFunction.div_nFunctionInv_monotoneOn_right`,
  `PaperLib.MeasureTheory.IsNFunction.div_nFunctionInv_monotoneOn`.
* `PaperLib.MeasureTheory.hasMCondition_rpow_div`,
  `PaperLib.MeasureTheory.not_hasMCondition_exp_sub_one`,
  `PaperLib.MeasureTheory.not_isNFunction_exp_sub_one`,
  `PaperLib.MeasureTheory.isNFunction_exp_sq_sub_one`,
  `PaperLib.MeasureTheory.not_hasMCondition_exp_sq_sub_one`,
  `PaperLib.MeasureTheory.isNFunction_comp_rpow_div`,
  `PaperLib.MeasureTheory.hasMCondition_comp_rpow_div`,
  `PaperLib.MeasureTheory.not_hasMCondition_comp_sq_half_of_lt_eight`,
  `PaperLib.MeasureTheory.not_hasMCondition_comp_sq_half_four`.
-/

public section
noncomputable section

open Filter Set Topology intervalIntegral MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section MCondition

/-- A function `U : ℝ → ℝ` satisfies the multiplicative *$M$-condition* with constant `M` if
`0 < M` and `U (s₁ * s₂) ≤ M * U s₁ * U s₂` for all `s₁, s₂ ≥ 0`. -/
@[expose] def HasMCondition (U : ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, U (s₁ * s₂) ≤ M * U s₁ * U s₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasMCondition`. -/
theorem hasMCondition_def (U : ℝ → ℝ) (M : ℝ) : HasMCondition U M =
    (0 < M ∧ ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, U (s₁ * s₂) ≤ M * U s₁ * U s₂) := (rfl)

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasMCondition`. -/
theorem hasMCondition_iff {U : ℝ → ℝ} {M : ℝ} : HasMCondition U M ↔
    0 < M ∧ ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, U (s₁ * s₂) ≤ M * U s₁ * U s₂ := Iff.rfl

/-- Strict positivity of the $M$-condition constant. -/
theorem HasMCondition.pos {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M) : 0 < M := hM.1

/-- Multiplicative sub-homogeneity bound `U (s₁ * s₂) ≤ M * U s₁ * U s₂` for `s₁, s₂ ≥ 0`. -/
theorem HasMCondition.le {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) : U (s₁ * s₂) ≤ M * U s₁ * U s₂ :=
  hM.2 s₁ hs₁ s₂ hs₂

/-- Every $N$-function satisfying the $M$-condition satisfies the global `Δ₂` doubling condition
with doubling constant `max (M * U 2) 1`. -/
theorem HasMCondition.satisfiesDelta2 {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M)
    (hU : IsNFunction U) : SatisfiesDelta2 (toYoungFunction U) := by
  rw [satisfiesDelta2_toYoungFunction_iff hU]
  refine ⟨max (M * U 2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
  rw [← hU.abs (2 * t), ← hU.abs t, abs_mul, abs_of_pos zero_lt_two]
  exact (hM.le zero_le_two (abs_nonneg t)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hU.nonneg |t|))

private lemma HasMCondition.pow_two_le {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M)
    (hU : IsNFunction U) (n : ℕ) : U ((2 : ℝ) ^ n) ≤ (M * U 2) ^ n * U 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    have hmul := hM.le zero_le_two (pow_nonneg zero_le_two n)
    have hA : 0 ≤ M * U 2 := mul_nonneg hM.pos.le (hU.nonneg 2)
    calc
      U (2 * (2 : ℝ) ^ n) ≤ M * U 2 * U ((2 : ℝ) ^ n) := hmul
      _ ≤ M * U 2 * ((M * U 2) ^ n * U 1) := mul_le_mul_of_nonneg_left ih hA
      _ = (M * U 2) * (M * U 2) ^ n * U 1 := by ring

/-- **Polynomial growth at infinity**: any $N$-function satisfying the $M$-condition admits
`τ > 0` and `c > 0` such that `U s ≤ c * s ^ τ` for all `s ≥ 1`. -/
theorem HasMCondition.rpow_of_one_le {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M)
    (hU : IsNFunction U) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ c : ℝ, 0 < c ∧ ∀ s ≥ (1 : ℝ), U s ≤ c * s ^ τ := by
  classical
  set A : ℝ := M * U 2
  have hA : 0 < A := mul_pos hM.pos (hU.pos_of_ne_zero two_ne_zero)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A one_lt_two
  let m : ℕ := max k 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  have hAm : A ≤ (2 : ℝ) ^ m := hk.le.trans
    (pow_le_pow_right₀ one_le_two (le_max_left k 1))
  refine ⟨(m : ℝ), Nat.cast_pos.2 hm_pos, A * U 1, mul_pos hA (hU.pos_of_ne_zero one_ne_zero),
    fun s hs ↦ ?_⟩
  have hex : ∃ n : ℕ, s < (2 : ℝ) ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s one_lt_two
    exact ⟨n, hn.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n))⟩
  let n : ℕ := Nat.find hex
  have hn_lt : s < (2 : ℝ) ^ (n + 1) := Nat.find_spec hex
  have hn_le : (2 : ℝ) ^ n ≤ s := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simpa [hn0] using hs
    · have hmin := Nat.find_min hex (Nat.sub_lt hn_pos Nat.one_pos)
      rw [Nat.sub_add_cancel hn_pos, not_lt] at hmin
      exact hmin
  have hU_mono := hU.strictMonoOn_Ici.monotoneOn
    (le_trans zero_le_one hs) (pow_nonneg zero_le_two (n + 1)) hn_lt.le
  have hpow := hM.pow_two_le hU (n + 1)
  have hApow : A ^ n ≤ s ^ (m : ℝ) := by
    calc
      A ^ n ≤ ((2 : ℝ) ^ m) ^ n := pow_le_pow_left₀ hA.le hAm n
      _ = ((2 : ℝ) ^ n) ^ m := by rw [← pow_mul, mul_comm m n, pow_mul]
      _ ≤ s ^ m := pow_le_pow_left₀ (pow_nonneg zero_le_two n) hn_le m
      _ = s ^ (m : ℝ) := (Real.rpow_natCast s m).symm
  calc
    U s ≤ U ((2 : ℝ) ^ (n + 1)) := hU_mono
    _ ≤ A ^ (n + 1) * U 1 := hpow
    _ = (A * U 1) * A ^ n := by rw [pow_succ']; ring
    _ ≤ (A * U 1) * s ^ (m : ℝ) :=
      mul_le_mul_of_nonneg_left hApow (mul_nonneg hA.le (hU.nonneg 1))

/-- **Weighted `L¹(0, 1)` integrability**: for an $N$-function `U` satisfying `HasMCondition`,
there exists `r₀ ≥ 1` such that `s ↦ U (1 / s) * s ^ r` is integrable on `(0, 1]` for every
`r ≥ r₀`. -/
theorem HasMCondition.exists_integrableOn_comp_inv_mul_rpow {U : ℝ → ℝ} {M : ℝ}
    (hM : HasMCondition U M) (hU : IsNFunction U) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
      IntegrableOn (fun s : ℝ ↦ U (1 / s) * s ^ r) (Ioc 0 1) volume := by
  obtain ⟨τ, _, c, hc, hbound⟩ := hM.rpow_of_one_le hU
  refine ⟨max (1 : ℝ) τ, le_max_left (1 : ℝ) τ, fun r hr ↦ ?_⟩
  have hrτ : τ ≤ r := (le_max_right (1 : ℝ) τ).trans hr
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioc 0 1) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hcont : ContinuousOn (fun s : ℝ ↦ U (1 / s) * s ^ r) (Ioc 0 1) :=
    (hU.continuous.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦ ne_of_gt hx.1)).mul
      (ContinuousOn.rpow_const continuousOn_id
        fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦ Or.inl (ne_of_gt hx.1))
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ U (1 / s) * s ^ r)
      (volume.restrict (Ioc 0 1)) := hcont.aestronglyMeasurable measurableSet_Ioc
  refine hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
  have hs_pos : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hinv_ge : 1 ≤ 1 / s := (one_le_div hs_pos).2 hs1
  have hnn : 0 ≤ U (1 / s) * s ^ r :=
    mul_nonneg (hU.nonneg _) (Real.rpow_nonneg hs_pos.le _)
  rw [Real.norm_of_nonneg hnn]
  have hrpow : (1 / s) ^ τ * s ^ r = s ^ (r - τ) := by
    rw [one_div, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos,
      neg_add_eq_sub]
  calc
    U (1 / s) * s ^ r ≤ (c * (1 / s) ^ τ) * s ^ r :=
      mul_le_mul_of_nonneg_right (hbound (1 / s) hinv_ge) (Real.rpow_nonneg hs_pos.le _)
    _ = c * s ^ (r - τ) := by rw [mul_assoc, hrpow]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hs_pos.le hs1 (sub_nonneg.2 hrτ)) hc.le
    _ = c := mul_one c

/-- **Outer power stability of $N$-functions**: if `U` is an $N$-function and `1 ≤ p`, then
`fun s ↦ (U s) ^ p` is an $N$-function. -/
theorem IsNFunction.rpow {U : ℝ → ℝ} (hU : IsNFunction U) {p : ℝ} (hp : 1 ≤ p) :
    IsNFunction (fun s : ℝ ↦ (U s) ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [isNFunction_iff]
  refine ⟨fun s ↦ by dsimp only; rw [hU.map_neg],
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun t ↦ ?_, ?_, ?_⟩
  · simp only [smul_eq_mul]
    have hc := hU.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    have hpow := Real.rpow_le_rpow (hU.nonneg _) hc hp0.le
    have hcv := (convexOn_rpow hp).2 (mem_Ici.2 (hU.nonneg x)) (mem_Ici.2 (hU.nonneg y))
      ha hb hab
    simp only [smul_eq_mul] at hcv
    exact hpow.trans hcv
  · rw [Real.rpow_eq_zero (hU.nonneg t) hp0.ne', hU.eq_zero_iff]
  · rcases eq_or_lt_of_le hp with rfl | hp1
    · simpa using hU.tendsto_div_nhdsWithin_zero
    · have hsub : 0 < p - 1 := sub_pos.2 hp1
      have hU0 : Tendsto U (𝓝[>] 0) (𝓝 0) :=
        ((hU.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [hU.map_zero])
      have hpow0 : Tendsto (fun t : ℝ ↦ (U t) ^ (p - 1)) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hsub.le)).tendsto.comp hU0).trans_eq
          (by rw [Real.zero_rpow hsub.ne'])
      have hmul := hU.tendsto_div_nhdsWithin_zero.mul hpow0
      rw [mul_zero] at hmul
      refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      dsimp only
      have hUt : 0 < U t := hU.pos_of_ne_zero (ne_of_gt ht)
      have hmul_rpow : U t * U t ^ (p - 1) = U t ^ p := by
        rw [← Real.rpow_one_add' hUt.le (by linarith [hp]), add_sub_cancel]
      rw [div_mul_eq_mul_div, hmul_rpow]
  · refine tendsto_atTop_mono' atTop ?_ hU.tendsto_div_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hU.tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with t ht hUt
    have hUt_pos : 0 < U t := hU.pos_of_ne_zero ht.ne'
    have hge1 : 1 ≤ (U t) ^ (p - 1) := Real.one_le_rpow hUt (sub_nonneg.2 hp)
    have hdiv_nn : 0 ≤ U t / t := div_nonneg hUt_pos.le ht.le
    have hmul_rpow : U t * U t ^ (p - 1) = U t ^ p := by
      rw [← Real.rpow_one_add' hUt_pos.le (by linarith [hp]), add_sub_cancel]
    calc
      U t / t = (U t / t) * 1 := (mul_one _).symm
      _ ≤ (U t / t) * (U t) ^ (p - 1) := mul_le_mul_of_nonneg_left hge1 hdiv_nn
      _ = (U t) ^ p / t := by rw [div_mul_eq_mul_div, hmul_rpow]

/-- **Outer power stability of the $M$-condition (general nonnegativity form)**: if `U` is
nonnegative on `[0, ∞)` and satisfies `HasMCondition U M`, and `0 ≤ p`, then `fun s ↦ (U s) ^ p`
satisfies `HasMCondition` with constant `M ^ p`. -/
theorem HasMCondition.rpow_of_nonneg {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M)
    (hU : ∀ s ≥ 0, 0 ≤ U s) {p : ℝ} (hp : 0 ≤ p) :
    HasMCondition (fun s : ℝ ↦ (U s) ^ p) (M ^ p) := by
  refine ⟨Real.rpow_pos_of_pos hM.pos p, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hle := Real.rpow_le_rpow (hU (s₁ * s₂) (mul_nonneg hs₁ hs₂)) (hM.le hs₁ hs₂) hp
  rwa [Real.mul_rpow (mul_nonneg hM.pos.le (hU s₁ hs₁)) (hU s₂ hs₂),
    Real.mul_rpow hM.pos.le (hU s₁ hs₁)] at hle

/-- **Outer power stability of the $M$-condition**: if `U` is an $N$-function satisfying
`HasMCondition U M` and `0 ≤ p`, then `fun s ↦ (U s) ^ p` satisfies `HasMCondition` with
constant `M ^ p`. -/
theorem HasMCondition.rpow {U : ℝ → ℝ} {M : ℝ} (hM : HasMCondition U M) (hU : IsNFunction U)
    {p : ℝ} (hp : 0 ≤ p) : HasMCondition (fun s : ℝ ↦ (U s) ^ p) (M ^ p) :=
  hM.rpow_of_nonneg (fun s _ ↦ hU.nonneg s) hp

/-- **Composition stability of $N$-functions**: for any two $N$-functions `V, U`, `V ∘ U` is an
$N$-function. -/
theorem IsNFunction.comp {V U : ℝ → ℝ} (hV : IsNFunction V) (hU : IsNFunction U) :
    IsNFunction (V ∘ U) := by
  rw [isNFunction_iff]
  refine ⟨fun t ↦ by simp only [Function.comp_apply, hU.map_neg],
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun t ↦ by simp only [Function.comp_apply, hV.eq_zero_iff, hU.eq_zero_iff], ?_, ?_⟩
  · simp only [Function.comp_apply, smul_eq_mul]
    have hcU := hU.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hcU
    have hmono := hV.strictMonoOn_Ici.monotoneOn (hU.nonneg _)
      (add_nonneg (mul_nonneg ha (hU.nonneg x)) (mul_nonneg hb (hU.nonneg y))) hcU
    have hcV := hV.convexOn.2 (mem_univ (U x)) (mem_univ (U y)) ha hb hab
    simp only [smul_eq_mul] at hcV
    exact hmono.trans hcV
  · have hU_tend : Tendsto U (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((hU.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [hU.map_zero]))
        (eventually_nhdsWithin_of_forall fun t ht ↦ hU.pos_of_ne_zero (ne_of_gt ht))
    have hmul := (hV.tendsto_div_nhdsWithin_zero.comp hU_tend).mul hU.tendsto_div_nhdsWithin_zero
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (hU.pos_of_ne_zero (ne_of_gt ht)).ne']
  · have hmul := (hV.tendsto_div_atTop.comp hU.tendsto_atTop).atTop_mul_atTop₀
      hU.tendsto_div_atTop
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (hU.pos_of_ne_zero ht.ne').ne']

/-- **Composition stability of the $M$-condition**: if `V` and `U` are $N$-functions satisfying
`HasMCondition V M_V` and `HasMCondition U M_U`, then `V ∘ U` satisfies `HasMCondition` with
constant `M_V ^ 2 * V M_U`. -/
theorem HasMCondition.comp {V U : ℝ → ℝ} {M_V M_U : ℝ} (hMV : HasMCondition V M_V)
    (hMU : HasMCondition U M_U) (hV : IsNFunction V) (hU : IsNFunction U) :
    HasMCondition (V ∘ U) (M_V ^ 2 * V M_U) := by
  have hVMU_pos : 0 < V M_U := hV.pos_of_ne_zero hMU.pos.ne'
  refine ⟨mul_pos (sq_pos_of_pos hMV.pos) hVMU_pos, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  simp only [Function.comp_apply]
  have hU_mul := hMU.le hs₁ hs₂
  have hU12_nn : 0 ≤ U s₁ * U s₂ := mul_nonneg (hU.nonneg s₁) (hU.nonneg s₂)
  have hV_mono := hV.strictMonoOn_Ici.monotoneOn (hU.nonneg (s₁ * s₂))
    (mul_nonneg hMU.pos.le hU12_nn) (by rw [← mul_assoc]; exact hU_mul)
  have hV1 := hMV.le hMU.pos.le hU12_nn
  have hV2 := hMV.le (hU.nonneg s₁) (hU.nonneg s₂)
  have hVM : 0 ≤ M_V * V M_U := mul_nonneg hMV.pos.le hVMU_pos.le
  calc
    V (U (s₁ * s₂)) ≤ V (M_U * (U s₁ * U s₂)) := hV_mono
    _ ≤ M_V * V M_U * V (U s₁ * U s₂) := hV1
    _ ≤ M_V * V M_U * (M_V * V (U s₁) * V (U s₂)) := mul_le_mul_of_nonneg_left hV2 hVM
    _ = M_V ^ 2 * V M_U * V (U s₁) * V (U s₂) := by ring

end MCondition

section InverseScalingAndLegendre

/-- **Multiplicative lower scaling for `nFunctionInv`**: for any $N$-function `U`, `c > 0`, and
`y ≥ 0`, `min c 1 * nFunctionInv U y ≤ nFunctionInv U (c * y)`. -/
theorem IsNFunction.nFunctionInv_mul_ge_min {U : ℝ → ℝ} (hU : IsNFunction U) {c y : ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) : min c 1 * nFunctionInv U y ≤ nFunctionInv U (c * y) := by
  rcases le_or_gt 1 c with hc1 | hc1
  · rw [min_eq_right hc1, one_mul]
    exact hU.strictMonoOn_nFunctionInv.monotoneOn hy (mul_nonneg hc.le hy)
      (le_mul_of_one_le_left hy hc1)
  · rw [min_eq_left hc1.le]
    set x := nFunctionInv U y
    have hx : 0 ≤ x := hU.nFunctionInv_nonneg y
    have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
    have hUcx : U (c * x) ≤ c * y := by
      rcases eq_or_lt_of_le hx with hx0 | hx_pos
      · rw [← hx0, mul_zero, hU.map_zero]
        exact mul_nonneg hc.le hy
      · have hsec := hU.le_div_mul_of_le hcx (mul_le_of_le_one_left hx hc1.le) hx_pos
        rw [mul_div_cancel_right₀ c hx_pos.ne', hU.apply_nFunctionInv hy] at hsec
        exact hsec
    have hmono := hU.strictMonoOn_nFunctionInv.monotoneOn (hU.nonneg (c * x))
      (mul_nonneg hc.le hy) hUcx
    rwa [hU.nFunctionInv_apply, abs_of_nonneg hcx] at hmono

/-- **Right-inverse composition identity**: `(V ∘ U) (nFunctionInv U (nFunctionInv V y)) = y`
for `N`-functions `U, V` and `0 ≤ y`. -/
theorem IsNFunction.apply_comp_nFunctionInv {U V : ℝ → ℝ} (hU : IsNFunction U)
    (hV : IsNFunction V) {y : ℝ} (hy : 0 ≤ y) :
    (V ∘ U) (nFunctionInv U (nFunctionInv V y)) = y := by
  simp only [Function.comp_apply]
  rw [hU.apply_nFunctionInv (hV.nFunctionInv_nonneg y), hV.apply_nFunctionInv hy]

/-- **Inverse of a composition of $N$-functions**:
`nFunctionInv (V ∘ U) y = nFunctionInv U (nFunctionInv V y)` for all `y : ℝ`. -/
theorem IsNFunction.nFunctionInv_comp_apply {U V : ℝ → ℝ} (hU : IsNFunction U)
    (hV : IsNFunction V) (y : ℝ) :
    nFunctionInv (V ∘ U) y = nFunctionInv U (nFunctionInv V y) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [nFunctionInv_of_nonpos _ hy, nFunctionInv_of_nonpos _ hy, nFunctionInv_zero]
  · set x := nFunctionInv U (nFunctionInv V y)
    have hx : 0 ≤ x := hU.nFunctionInv_nonneg _
    have hVU : IsNFunction (V ∘ U) := IsNFunction.comp hV hU
    calc
      nFunctionInv (V ∘ U) y = nFunctionInv (V ∘ U) ((V ∘ U) x) := by
        rw [IsNFunction.apply_comp_nFunctionInv hU hV hy.le]
      _ = |x| := hVU.nFunctionInv_apply x
      _ = x := abs_of_nonneg hx

/-- The positive half-line **Legendre–Fenchel conjugate** `F^*(s) = sup_{t > 0} (s * t - F t)`. -/
@[expose] def legendreConj (F : ℝ → ℝ) (s : ℝ) : ℝ := sSup {y : ℝ | ∃ t > 0, y = s * t - F t}

/-- Definitional unfolding of `PaperLib.MeasureTheory.legendreConj`. -/
theorem legendreConj_def (F : ℝ → ℝ) (s : ℝ) :
    legendreConj F s = sSup {y : ℝ | ∃ t > 0, y = s * t - F t} := (rfl)

/-- For the identically zero function `0 : ℝ → ℝ`, `legendreConj 0 0 = 0`. -/
@[simp, grind =] theorem legendreConj_zero_apply : legendreConj (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
  have hset : {y : ℝ | ∃ t > 0, y = (0 : ℝ) * t - 0} = {(0 : ℝ)} := by
    ext y; simp only [Set.mem_ofPred_eq, zero_mul, sub_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨1, zero_lt_one, hy⟩⟩
  rw [legendreConj_def, hset, csSup_singleton]

private lemma bddAbove_legendreConjSet {F : ℝ → ℝ} (hF : IsNFunction F) (s : ℝ) :
    BddAbove {y : ℝ | ∃ t > 0, y = s * t - F t} := by
  refine ⟨nComplement F s, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hsub := hF.sub_le_nComplement ht.le s
  have hst : s * t ≤ t * |s| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self s) ht.le
  linarith

/-- Nonnegativity of `legendreConj F s` for any $N$-function `F` and `s : ℝ`. -/
theorem IsNFunction.legendreConj_nonneg {F : ℝ → ℝ} (hF : IsNFunction F) (s : ℝ) :
    0 ≤ legendreConj F s := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < -legendreConj F s := neg_pos.2 hlt
  have hcont : ContinuousAt (fun t : ℝ ↦ s * t - F t) 0 :=
    ((continuous_const.mul continuous_id).sub hF.continuous).continuousAt
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.1 hcont (-legendreConj F s) hε
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have h1 := hdist (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ)
  rw [Real.dist_eq, mul_zero, hF.map_zero, sub_zero, sub_zero, abs_lt] at h1
  have hsup : s * (δ / 2) - F (δ / 2) ≤ legendreConj F s :=
    le_csSup (bddAbove_legendreConjSet hF s) ⟨δ / 2, ht_pos, rfl⟩
  linarith [h1.1]

/-- **Exact identification with `nComplement` on `[0, ∞)`**: for any $N$-function `F` and `s ≥ 0`,
`legendreConj F s = nComplement F s`. -/
theorem legendreConj_eq_nComplement {F : ℝ → ℝ} (hF : IsNFunction F) {s : ℝ} (hs : 0 ≤ s) :
    legendreConj F s = nComplement F s := by
  refine le_antisymm ?_ ?_
  · rw [legendreConj_def]
    refine csSup_le ⟨s * 1 - F 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hsub := hF.sub_le_nComplement ht.le s
    rw [abs_of_nonneg hs, mul_comm t s] at hsub
    exact hsub
  · rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hF.map_zero]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [hF.map_zero] using IsNFunction.legendreConj_nonneg hF s
    · rw [abs_of_nonneg hs, mul_comm t s]
      exact le_csSup (bddAbove_legendreConjSet hF s) ⟨t, ht_pos, rfl⟩

/-- At `0`, `legendreConj F 0 = 0` for any $N$-function `F`. -/
theorem IsNFunction.legendreConj_zero {F : ℝ → ℝ} (hF : IsNFunction F) :
    legendreConj F 0 = 0 := by
  rw [legendreConj_eq_nComplement hF le_rfl, hF.nComplement_zero]

private lemma IsNFunction.nFunctionInv_pos {U : ℝ → ℝ} (hU : IsNFunction U) {s : ℝ} (hs : 0 < s) :
    0 < nFunctionInv U s := by
  simpa [nFunctionInv_zero] using hU.strictMonoOn_nFunctionInv le_rfl hs.le hs

/-- **Kalamajska monotonicity (first variable)**: for an $N$-function `U` and fixed `s₂ > 0`,
`s₁ ↦ s₁ / nFunctionInv U (s₁ / s₂)` is monotone increasing on `[0, ∞)`. At `s₁ = 0`, Lean's
division-by-zero convention yields `0`, matching the continuous extension `lim_{s₁ → 0⁺} = 0`. -/
theorem IsNFunction.div_nFunctionInv_monotoneOn_left {U : ℝ → ℝ} (hU : IsNFunction U)
    {s₂ : ℝ} (hs₂ : 0 < s₂) :
    MonotoneOn (fun s₁ : ℝ ↦ s₁ / nFunctionInv U (s₁ / s₂)) (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using div_nonneg hb (hU.nFunctionInv_nonneg (b / s₂))
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have has_pos : 0 < a / s₂ := div_pos ha_pos hs₂
    have hbs_pos : 0 < b / s₂ := div_pos hb_pos hs₂
    have hxa_pos : 0 < nFunctionInv U (a / s₂) := IsNFunction.nFunctionInv_pos hU has_pos
    have hxb_pos : 0 < nFunctionInv U (b / s₂) := IsNFunction.nFunctionInv_pos hU hbs_pos
    have hinv_le : nFunctionInv U (a / s₂) ≤ nFunctionInv U (b / s₂) :=
      hU.strictMonoOn_nFunctionInv.monotoneOn has_pos.le hbs_pos.le
        (div_le_div_of_nonneg_right hab hs₂.le)
    have hsec := hU.le_div_mul_of_le hxa_pos.le hinv_le hxb_pos
    rw [hU.apply_nFunctionInv has_pos.le, hU.apply_nFunctionInv hbs_pos.le] at hsec
    have hmul : a ≤ (nFunctionInv U (a / s₂) / nFunctionInv U (b / s₂)) * b := by
      have h1 := mul_le_mul_of_nonneg_right hsec hs₂.le
      rwa [div_mul_cancel₀ _ hs₂.ne', mul_assoc, div_mul_cancel₀ _ hs₂.ne'] at h1
    have hmul' : a * nFunctionInv U (b / s₂) ≤ b * nFunctionInv U (a / s₂) := by
      have h1 := mul_le_mul_of_nonneg_right hmul hxb_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hxb_pos.ne', mul_comm _ b] at h1
      exact h1
    exact (div_le_div_iff₀ hxa_pos hxb_pos).2 hmul'

/-- **Kalamajska monotonicity (second variable)**: for an $N$-function `U` and fixed `s₁ > 0`,
`s₂ ↦ s₁ / nFunctionInv U (s₁ / s₂)` is monotone increasing on `[0, ∞)`. At `s₂ = 0`, Lean's
division-by-zero convention yields `0`, matching the continuous extension `lim_{s₂ → 0⁺} = 0`. -/
theorem IsNFunction.div_nFunctionInv_monotoneOn_right {U : ℝ → ℝ} (hU : IsNFunction U)
    {s₁ : ℝ} (hs₁ : 0 < s₁) :
    MonotoneOn (fun s₂ : ℝ ↦ s₁ / nFunctionInv U (s₁ / s₂)) (Ici 0) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using div_nonneg hs₁.le (hU.nFunctionInv_nonneg (s₁ / b))
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hdiv_le : s₁ / b ≤ s₁ / a := div_le_div_of_nonneg_left hs₁.le ha_pos hab
    have hxb_pos : 0 < nFunctionInv U (s₁ / b) :=
      IsNFunction.nFunctionInv_pos hU (div_pos hs₁ hb_pos)
    have hinv_le : nFunctionInv U (s₁ / b) ≤ nFunctionInv U (s₁ / a) :=
      hU.strictMonoOn_nFunctionInv.monotoneOn (div_pos hs₁ hb_pos).le (div_pos hs₁ ha_pos).le
        hdiv_le
    exact div_le_div_of_nonneg_left hs₁.le hxb_pos hinv_le

/-- **Kalamajska monotonicity lemma**: for an $N$-function `U`, `s₁ ↦ s₁ / nFunctionInv U (s₁ / s₂)`
is monotone increasing on `[0, ∞)` for every `s₂ > 0`, and `s₂ ↦ s₁ / nFunctionInv U (s₁ / s₂)` is
monotone increasing on `[0, ∞)` for every `s₁ > 0` (at `0`, Lean's `x / 0 = 0` convention agrees
with the continuous extension `0`). -/
theorem IsNFunction.div_nFunctionInv_monotoneOn {U : ℝ → ℝ} (hU : IsNFunction U) :
    (∀ s₂ > 0, MonotoneOn (fun s₁ : ℝ ↦ s₁ / nFunctionInv U (s₁ / s₂)) (Ici 0)) ∧
      (∀ s₁ > 0, MonotoneOn (fun s₂ : ℝ ↦ s₁ / nFunctionInv U (s₁ / s₂)) (Ici 0)) :=
  ⟨fun _ hs₂ ↦ IsNFunction.div_nFunctionInv_monotoneOn_left hU hs₂,
    fun _ hs₁ ↦ IsNFunction.div_nFunctionInv_monotoneOn_right hU hs₁⟩

end InverseScalingAndLegendre

section Witnesses

/-- **Positive $M$-condition witness**: for `p > 1`, `t ↦ |t| ^ p / p` satisfies
`HasMCondition` with constant `M = p`. -/
theorem hasMCondition_rpow_div {p : ℝ} (hp : 1 < p) :
    HasMCondition (fun t : ℝ ↦ |t| ^ p / p) p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine ⟨hp0, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  dsimp only
  rw [abs_of_nonneg (mul_nonneg hs₁ hs₂), abs_of_nonneg hs₁, abs_of_nonneg hs₂,
    Real.mul_rpow hs₁ hs₂]
  have hcancel : p * (s₁ ^ p / p) * (s₂ ^ p / p) = s₁ ^ p * s₂ ^ p / p := by
    field_simp [hp0.ne']
  rw [hcancel]

/-- **Negative $M$-condition witness**: `t ↦ Real.exp |t| - 1` fails `HasMCondition` for every
constant `M : ℝ`. -/
theorem not_hasMCondition_exp_sub_one (M : ℝ) :
    ¬ HasMCondition (fun t : ℝ ↦ Real.exp |t| - 1) M := by
  intro hM
  let t : ℝ := max (M * (Real.exp 2 - 1)) 0 + 1
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) (by linarith)
  have hbound := hM.le zero_le_two ht_pos.le
  rw [abs_of_pos (mul_pos zero_lt_two ht_pos), abs_of_pos zero_lt_two, abs_of_pos ht_pos] at hbound
  have hexp_pos : 0 < Real.exp t - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 ht_pos)
  have h2t : Real.exp (2 * t) - 1 = (Real.exp t + 1) * (Real.exp t - 1) := by
    rw [two_mul, Real.exp_add]; ring
  rw [h2t] at hbound
  have hle : Real.exp t + 1 ≤ M * (Real.exp 2 - 1) := le_of_mul_le_mul_right hbound hexp_pos
  have hexp_ge := Real.add_one_le_exp t
  have ht_ge : M * (Real.exp 2 - 1) + 1 ≤ t := by
    dsimp [t]; linarith [le_max_left (M * (Real.exp 2 - 1)) 0]
  linarith

/-- `t ↦ Real.exp |t| - 1` is not a real $N$-function (`IsNFunction`) because its right
derivative at `0` is `1 ≠ 0` (even though `toYoungFunction (fun t ↦ Real.exp |t| - 1) = expYoung`
is an `IsYoungFunction`). -/
theorem not_isNFunction_exp_sub_one : ¬ IsNFunction (fun t : ℝ ↦ Real.exp |t| - 1) := by
  intro h
  have hslope : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_exp 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (mem_Ioi.1 ht))
    simpa [Real.exp_zero, div_eq_inv_mul] using hd
  have hcongr : Tendsto (fun t : ℝ ↦ (Real.exp |t| - 1) / t) (𝓝[>] 0) (𝓝 1) :=
    hslope.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by dsimp only; rw [abs_of_pos ht])
  exact one_ne_zero (tendsto_nhds_unique hcongr h.tendsto_div_nhdsWithin_zero)

/-- **Exponential $N$-function witness**: `t ↦ Real.exp (t ^ 2) - 1` is a real $N$-function. -/
theorem isNFunction_exp_sq_sub_one : IsNFunction (fun t : ℝ ↦ Real.exp (t ^ 2) - 1) := by
  let ϕ : ℝ → ℝ := fun s ↦ 2 * Real.exp (s ^ 2)
  have hdens : IsNFunctionDensity ϕ := by
    rw [isNFunctionDensity_iff]
    refine ⟨continuousOn_const.mul (Real.continuous_exp.comp (continuous_id.pow 2)).continuousOn,
      fun t _ ↦ mul_pos zero_lt_two (Real.exp_pos _), ?_, ?_, ?_⟩
    · intro a ha b hb hab
      dsimp only [ϕ]
      exact mul_le_mul hab (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (pow_le_pow_left₀ ha.le hab 2)) zero_le_two) (by positivity) hb.le
    · have hcont : ContinuousAt (fun t : ℝ ↦ t * (2 * Real.exp (t ^ 2))) 0 :=
        continuousAt_id.mul (continuousAt_const.mul
          (Real.continuous_exp.comp (continuous_id.pow 2)).continuousAt)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hexp : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
      dsimp only [ϕ, id_eq]
      nlinarith
  have heq : (fun t : ℝ ↦ Real.exp (t ^ 2) - 1) = nFunctionOfDensity ϕ := by
    ext t
    rw [nFunctionOfDensity_def]
    have hd : ∀ s ∈ uIcc (0 : ℝ) |t|,
        HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2) - 1) (s * ϕ s) s := fun s _ ↦ by
      have h1 := ((hasDerivAt_pow 2 s).exp).sub_const (1 : ℝ)
      convert h1 using 1
      dsimp only [ϕ]; ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ s * ϕ s) volume 0 |t| :=
      (continuous_id.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.pow 2)))).intervalIntegrable 0 |t|
    have hftc := integral_eq_sub_of_hasDerivAt hd hint
    rw [hftc, sq_abs]
    simp
  rw [heq]
  exact hdens.isNFunction

/-- **Negative $M$-condition witness among $N$-functions**: `t ↦ Real.exp (t ^ 2) - 1` fails
`HasMCondition` for every `M : ℝ`. -/
theorem not_hasMCondition_exp_sq_sub_one (M : ℝ) :
    ¬ HasMCondition (fun t : ℝ ↦ Real.exp (t ^ 2) - 1) M := by
  intro hM
  let t : ℝ := max (M * (Real.exp 4 - 1)) 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hbound := hM.le zero_le_two ht_pos.le
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hbound
  have hexp_pos : 0 < Real.exp (t ^ 2) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (sq_pos_of_pos ht_pos))
  have hle_2t : Real.exp (2 * t ^ 2) - 1 ≤ Real.exp ((2 * t) ^ 2) - 1 := by
    have hsq : 2 * t ^ 2 ≤ (2 * t) ^ 2 := by nlinarith [sq_nonneg t]
    linarith [Real.exp_le_exp.2 hsq]
  have h2t : Real.exp (2 * t ^ 2) - 1 = (Real.exp (t ^ 2) + 1) * (Real.exp (t ^ 2) - 1) := by
    rw [two_mul, Real.exp_add]; ring
  have hmul : (Real.exp (t ^ 2) + 1) * (Real.exp (t ^ 2) - 1) ≤
      M * (Real.exp 4 - 1) * (Real.exp (t ^ 2) - 1) := by
    linarith [hle_2t, hbound, h2t]
  have hle : Real.exp (t ^ 2) + 1 ≤ M * (Real.exp 4 - 1) := le_of_mul_le_mul_right hmul hexp_pos
  have hexp_ge := Real.add_one_le_exp (t ^ 2)
  have ht_sq : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
  have ht_ge : M * (Real.exp 4 - 1) ≤ t := le_max_left _ _
  linarith

/-- **Non-trivial composition witness**: for `p > 1` and `q > 1`, the composition
`(fun t ↦ |t| ^ q / q) ∘ (fun t ↦ |t| ^ p / p)` is an $N$-function. -/
theorem isNFunction_comp_rpow_div {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    IsNFunction ((fun t : ℝ ↦ |t| ^ q / q) ∘ (fun t : ℝ ↦ |t| ^ p / p)) :=
  IsNFunction.comp (isNFunction_rpow_div hq) (isNFunction_rpow_div hp)

/-- **Sharp composition $M$-condition witness**: for `p > 1` and `q > 1`,
`(fun t ↦ |t| ^ q / q) ∘ (fun t ↦ |t| ^ p / p)` satisfies `HasMCondition` with constant
`q ^ 2 * (|p| ^ q / q)`. -/
theorem hasMCondition_comp_rpow_div {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    HasMCondition ((fun t : ℝ ↦ |t| ^ q / q) ∘ (fun t : ℝ ↦ |t| ^ p / p))
      (q ^ 2 * (|p| ^ q / q)) :=
  (hasMCondition_rpow_div hq).comp (hasMCondition_rpow_div hp)
    (isNFunction_rpow_div hq) (isNFunction_rpow_div hp)

/-- **Sharpness of `M_V ^ 2 * V M_U` in `HasMCondition.comp`**: for `U = V = fun t ↦ |t| ^ 2 / 2`
(`M_U = M_V = 2`, `M_V ^ 2 * V M_U = 8`), `V ∘ U` fails `HasMCondition` for every `M < 8`. -/
theorem not_hasMCondition_comp_sq_half_of_lt_eight {M : ℝ} (hM : M < 8) :
    ¬ HasMCondition ((fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) ∘ (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) M := by
  intro h
  have h1 := h.le zero_le_one zero_le_one
  simp only [Function.comp_apply, mul_one, abs_one, Real.one_rpow] at h1
  norm_num at h1
  linarith

/-- **Concrete sharpness witness at `M = 4`**: for `U = V = fun t ↦ |t| ^ 2 / 2`
(`M_U = M_V = 2`, `M_V * V M_U = 4`, `M_V ^ 2 * V M_U = 8`), `V ∘ U` fails `HasMCondition` with
constant `4`. -/
theorem not_hasMCondition_comp_sq_half_four :
    ¬ HasMCondition ((fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) ∘ (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)) 4 :=
  not_hasMCondition_comp_sq_half_of_lt_eight (by norm_num)

end Witnesses

end PaperLib.MeasureTheory
