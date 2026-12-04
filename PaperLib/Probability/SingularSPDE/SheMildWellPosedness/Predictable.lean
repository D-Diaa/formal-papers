/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus

import PaperLib.Probability.SingularSPDE.SheWalshCalculus.BoxApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Predictability of Continuous Adapted Whole-Line Walsh Integrands

Establishes general `IsLinePredictableWalshIntegrand` criteria for continuous adapted space-time
processes multiplied by deterministic kernels on `(0, T]` and `[0, T]`, together with
spatial-pairing martingale integrand corollaries and (under standard Lean axioms) non-vacuity
witnesses.

## Main declarations

* `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_of_continuous_adapted_Ioc`:
  predictability of `K(s, y) Z(s, y)` for `Z : Ω → C(Ioc 0 T, C(ℝ, ℝ))` adapted and `K` supported
  on `(0, T] × ℝ`.
* `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_of_continuous_adapted_Icc`:
  corollary on `[0, T]` via `restrictContinuousToPos`.
* `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_spatialPairing_Icc`:
  predictability of `λ φ(y) Z(s, y)` under `HasExpGrowthBound` for compactly supported continuous
  `φ`.
* `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_spatialPairing_Ioc`:
  predictability of `1_{(ε, T]}(s) λ φ(y) Z(s, y)` under the narrow-wedge Gaussian heat-kernel
  second-moment envelope.
* `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_spatialPairing_lineCaloricExpPath`,
  `ProbabilityTheory.SheCore.exists_isLinePredictableWalshIntegrand_spatialPairing_nontrivial`:
  proved under standard Lean axioms, non-vacuity witnesses on `lineCaloricExpPath`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators ProbabilityTheory ProbabilityTheory.SheCore

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private noncomputable def clampFun (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_clampFun_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampFun M x| ≤ |x| := by
  dsimp [clampFun]; rw [abs_le]
  by_cases h1 : x ≤ M <;> by_cases h2 : -M ≤ x
  · simp [min_eq_right h1, max_eq_right h2, neg_abs_le x, le_abs_self x]
  · simp only [min_eq_right (le_trans (by linarith) hM), max_eq_left (by linarith : x ≤ -M)]
    exact ⟨by linarith [neg_abs_le x], by linarith [abs_nonneg x]⟩
  · have h1' : M ≤ x := (not_le.mp h1).le
    simp only [min_eq_left h1', max_eq_right (by linarith : -M ≤ M)]
    exact ⟨by linarith [abs_nonneg x], h1'.trans (le_abs_self x)⟩
  · linarith

private lemma abs_clampFun_le_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampFun M x| ≤ M := by
  dsimp [clampFun]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma continuous_clampFun (M : ℝ) : Continuous (clampFun M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampFun_eventually_eq (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, clampFun (n : ℝ) x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := abs_le.mp (hN.le.trans (Nat.cast_le.mpr hn))
  simp [clampFun, min_eq_right hle.2, max_eq_right hle.1]

private lemma tendsto_toLp_of_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Hn : ℕ → α → ℝ} {H : α → ℝ} (hHn : ∀ n, MemLp (Hn n) 2 ν) (hH : MemLp H 2 ν)
    (htend : Tendsto (fun n ↦ ∫ a, (Hn n a - H a) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hHn n).toLp (Hn n)) atTop (𝓝 (hH.toLp H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n, ‖(hHn n).toLp (Hn n) - hH.toLp H‖ ^ 2 = ∫ a, (Hn n a - H a) ^ 2 ∂ν :=
    fun n ↦ by
      have hsub : MemLp (fun a ↦ Hn n a - H a) 2 ν := (hHn n).sub hH
      have heq : (hHn n).toLp (Hn n) - hH.toLp H = hsub.toLp (fun a ↦ Hn n a - H a) := Lp.ext <| by
        filter_upwards [Lp.coeFn_sub ((hHn n).toLp _) (hH.toLp _), (hHn n).coeFn_toLp,
          hH.coeFn_toLp, hsub.coeFn_toLp] with a hs h1 h2 h3
        rw [hs, Pi.sub_apply, h1, h2, ← h3]
      rw [heq, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hsub.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp htend).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [← hnorm n, Real.sqrt_sq (norm_nonneg _)]

private lemma isLinePredictableWalshIntegrand_of_tendsto_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {Hn : ℕ → ℝ × ℝ → Ω → ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hHn : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n))
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (htend : Tendsto (fun n ↦ ∫ p, (Function.uncurry (Hn n) p - Function.uncurry H p) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0)) :
    IsLinePredictableWalshIntegrand μ ℱ T H :=
  ⟨hH, (Submodule.isClosed_topologicalClosure _ :
      IsClosed (lineWalshPredictableSubspace μ ℱ T : Set _)).mem_of_tendsto
    (tendsto_toLp_of_sq (fun n ↦ (hHn n).1) hH htend) (Eventually.of_forall fun n ↦ (hHn n).2)⟩

private lemma measurable_eval_Ioc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z) :
    Measurable (fun p : (ℝ × ℝ) × Ω ↦
      if hz : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, hz⟩ p.1.2 else 0) := by
  let S : Set ((ℝ × ℝ) × Ω) := {p | p.1.1 ∈ Ioc (0 : ℝ) T}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
  let Φ : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ioc (0 : ℝ) T × ℝ → ℝ := fun q ↦ q.1 q.2.1 q.2.2
  have hΦ_cont : Continuous Φ := continuous_eval.comp
    ((continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  let ψ : S → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ioc (0 : ℝ) T × ℝ :=
    fun p ↦ (Z p.1.2, ⟨p.1.1.1, p.2⟩, p.1.1.2)
  have hcoe : Measurable (fun p : S ↦ (p : (ℝ × ℝ) × Ω)) := measurable_subtype_coe
  have hψ : Measurable ψ := (hZm.comp (measurable_snd.comp hcoe)).prodMk
    ((measurable_fst.comp (measurable_fst.comp hcoe)).subtype_mk.prodMk
      (measurable_snd.comp (measurable_fst.comp hcoe)))
  exact Measurable.dite (hΦ_cont.measurable.comp hψ) measurable_const hS

private lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) (hfin : ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂ν < ∞) :
    MemLp f 2 ν := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top hf]
  simpa only [ENNReal.toReal_ofNat] using hfin

private lemma memLp_two_of_bdd_box {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a b c d C : ℝ) {H : (ℝ × ℝ) × Ω → ℝ}
    (hHm : AEStronglyMeasurable H (posHalfLineSpaceTimeMeasure.prod μ))
    (hHb : ∀ p : (ℝ × ℝ) × Ω, |H p| ≤ if p.1 ∈ Ioc a b ×ˢ Ioc c d then C else 0) :
    MemLp H 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  let S : Set ((ℝ × ℝ) × Ω) := (Ioc a b ×ˢ Ioc c d) ×ˢ (univ : Set Ω)
  have hS : MeasurableSet S := (measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ
  have hS_fin : (posHalfLineSpaceTimeMeasure.prod μ) S < ∞ := by
    rw [Measure.prod_prod, posHalfLineSpaceTimeMeasure_def, Measure.prod_prod, measure_univ,
      mul_one]
    exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  refine (memLp_indicator_const 2 hS.nullMeasurableSet C (Or.inr hS_fin.ne)).mono' hHm
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]; refine (hHb p).trans_eq ?_
  by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d <;> simp [S, hp]

private noncomputable def dyadicSubPt (lo hi : ℝ) (m : ℕ) (k : Fin (2 ^ m)) : ℝ :=
  lo + (k : ℝ) * (hi - lo) / (2 ^ m : ℝ)

private noncomputable def dyadicSubPtNext (lo hi : ℝ) (m : ℕ) (k : Fin (2 ^ m)) : ℝ :=
  lo + ((k : ℝ) + 1) * (hi - lo) / (2 ^ m : ℝ)

private lemma dyadicSubPt_bounds {lo hi : ℝ} (h : lo < hi) (m : ℕ) (k : Fin (2 ^ m)) :
    lo ≤ dyadicSubPt lo hi m k ∧ dyadicSubPt lo hi m k ≤ dyadicSubPtNext lo hi m k ∧
      dyadicSubPtNext lo hi m k ≤ hi := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hk1 : ((k : ℝ) + 1) ≤ (2 ^ m : ℝ) := by exact_mod_cast k.isLt
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h.le)) h2.le) _, ?_⟩
  have hdiv : ((k : ℝ) + 1) * (hi - lo) / (2 ^ m : ℝ) ≤ hi - lo := by rw [div_le_iff₀ h2]; nlinarith
  dsimp [dyadicSubPtNext]; linarith

private lemma dyadicSubPt_diff {lo hi : ℝ} (m : ℕ) (k : Fin (2 ^ m)) :
    dyadicSubPtNext lo hi m k - dyadicSubPt lo hi m k = (hi - lo) / (2 ^ m : ℝ) := by
  dsimp [dyadicSubPt, dyadicSubPtNext]; ring

private lemma dyadicSubPt_partition {lo hi : ℝ} (h : lo < hi) (m : ℕ) {x : ℝ}
    (hx : x ∈ Ioc lo hi) :
    ∃! k : Fin (2 ^ m), x ∈ Ioc (dyadicSubPt lo hi m k) (dyadicSubPtNext lo hi m k) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  let c : ℕ := Nat.ceil ((x - lo) * (2 ^ m : ℝ) / (hi - lo))
  have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (div_pos (mul_pos (sub_pos.mpr hx.1) h2) (sub_pos.mpr h))
  have hc_le : c ≤ 2 ^ m := Nat.ceil_le.mpr (by
    rw [div_le_iff₀ (sub_pos.mpr h)]; have := sub_le_sub_right hx.2 lo; push_cast; nlinarith)
  let k₀ : Fin (2 ^ m) := ⟨c - 1, by omega⟩
  have hk₀_mem : x ∈ Ioc (dyadicSubPt lo hi m k₀) (dyadicSubPtNext lo hi m k₀) := by
    have h1 := (lt_div_iff₀ (sub_pos.mpr h)).mp (Nat.lt_ceil.mp (by omega) :
      ((c - 1 : ℕ) : ℝ) < (x - lo) * (2 ^ m : ℝ) / (hi - lo))
    have h2' := (div_le_iff₀ (sub_pos.mpr h)).mp (Nat.le_ceil _ :
      (x - lo) * (2 ^ m : ℝ) / (hi - lo) ≤ (c : ℝ))
    have hcast : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc_pos
    refine ⟨?_, ?_⟩
    · dsimp [dyadicSubPt, k₀]; rw [← lt_sub_iff_add_lt', div_lt_iff₀ h2]; linarith
    · dsimp [dyadicSubPtNext, k₀]; rw [hcast, ← sub_le_iff_le_add', le_div_iff₀ h2]; linarith
  refine ⟨k₀, hk₀_mem, fun k hk ↦ ?_⟩
  by_contra hne
  have step : ∀ {i j : Fin (2 ^ m)}, i < j → dyadicSubPtNext lo hi m i ≤ dyadicSubPt lo hi m j :=
    fun {i j} hij ↦ by
      have hnat : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      exact add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnat (sub_nonneg.mpr h.le)) h2.le) _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hk.2, hk₀_mem.1, step hlt]
  · linarith [hk₀_mem.2, hk.1, step hlt]

/-- Step A: predictability of a bounded continuous adapted process on a positive-time space-time
box `(a, b] × (c, d]`. -/
private lemma isLinePredictableWalshIntegrand_box_clamp_Ioc {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {a b c d M : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T) (hcd : c < d) (hM : 0 ≤ M) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then
        if z ∈ Ioc a b ×ˢ Ioc c d then clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0
      else 0) := by
  classical
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let Htarget : ℝ × ℝ → Ω → ℝ := fun z ω ↦
    if hz : z.1 ∈ Ioc (0 : ℝ) T then
      if z ∈ Ioc a b ×ˢ Ioc c d then clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0
    else 0
  have hHt_eq : Function.uncurry Htarget = fun p : (ℝ × ℝ) × Ω ↦
      if p.1 ∈ Ioc a b ×ˢ Ioc c d then
        clampFun M (if hz : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, hz⟩ p.1.2 else 0)
      else 0 := by
    ext ⟨z, ω⟩
    dsimp only [Function.uncurry_apply_pair, Htarget]
    by_cases hp : z ∈ Ioc a b ×ˢ Ioc c d
    · have hp1 : z.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1.1, hp.1.2.trans hbT⟩
      rw [dite_eq_left hp1, ite_eq_left hp, ite_eq_left hp, dite_eq_left hp1]
    · rw [ite_eq_right hp]
      by_cases hp1 : z.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hp1, ite_eq_right hp]
      · rw [dite_eq_right hp1]
  have hHt_meas : Measurable (Function.uncurry Htarget) := by
    rw [hHt_eq]
    refine Measurable.ite ((measurableSet_Ioc.prod measurableSet_Ioc).preimage measurable_fst)
      ((continuous_clampFun M).measurable.comp (measurable_eval_Ioc hZm)) measurable_const
  have hHt_mem : MemLp (Function.uncurry Htarget) 2 ν :=
    memLp_two_of_bdd_box a b c d M hHt_meas.aestronglyMeasurable fun p ↦ by
      change |Htarget p.1 p.2| ≤ _
      dsimp only [Htarget]
      by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d
      · have hp1 : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1.1, hp.1.2.trans hbT⟩
        simp only [hp1, ↓reduceDIte, hp, ↓reduceIte]; exact abs_clampFun_le_bound hM _
      · by_cases hp1 : p.1.1 ∈ Ioc (0 : ℝ) T <;> simp [hp, hp1]
  have hSubPt_mem : ∀ (m : ℕ) (j : Fin (2 ^ m)), dyadicSubPt a b m j ∈ Ioc (0 : ℝ) T :=
    fun m j ↦ by
      rcases dyadicSubPt_bounds hab m j with ⟨h1, h2, h3⟩
      exact ⟨ha.trans_le h1, (h2.trans h3).trans hbT⟩
  let Y : (m : ℕ) → Fin (2 ^ m) → Fin (2 ^ m) → Ω → ℝ := fun m j k ↦
    Classical.choose (hZad ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k))
  have hY_meas : ∀ (m : ℕ) (j k : Fin (2 ^ m)), Measurable[ℱ (dyadicSubPt a b m j)] (Y m j k) :=
    fun m j k ↦ (Classical.choose_spec
      (hZad ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k))).1
  have hY_ae : ∀ (m : ℕ) (j k : Fin (2 ^ m)),
      (fun ω ↦ Z ω ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k)) =ᵐ[μ] Y m j k :=
    fun m j k ↦ (Classical.choose_spec
      (hZad ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k))).2
  let cell (m : ℕ) (p : Fin (2 ^ m) × Fin (2 ^ m)) : ℝ × ℝ → Ω → ℝ := fun z ω ↦
    if dyadicSubPt a b m p.1 < z.1 ∧ z.1 ≤ dyadicSubPtNext a b m p.1 then
      (Ioc (dyadicSubPt c d m p.2) (dyadicSubPtNext c d m p.2)).indicator (fun _ ↦ (1 : ℝ)) z.2 *
        clampFun M (Y m p.1 p.2 ω)
    else 0
  have hcell_pred : ∀ (m : ℕ) (p : Fin (2 ^ m) × Fin (2 ^ m)),
      IsLinePredictableWalshIntegrand μ ℱ T (cell m p) := fun m p ↦ by
    rcases dyadicSubPt_bounds hab m p.1 with ⟨h1, h2, h3⟩
    have hφ : MemLp ((Ioc (dyadicSubPt c d m p.2) (dyadicSubPtNext c d m p.2)).indicator
        (fun _ ↦ (1 : ℝ))) 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
        (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    have hYm : Measurable[ℱ (dyadicSubPt a b m p.1)] (fun ω ↦ clampFun M (Y m p.1 p.2 ω)) :=
      (continuous_clampFun M).measurable.comp (hY_meas m p.1 p.2)
    have hY2 : MemLp (fun ω ↦ clampFun M (Y m p.1 p.2 ω)) 2 μ :=
      (memLp_top_of_bound ((hYm.mono (ℱ.le _) le_rfl).aestronglyMeasurable) M (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_clampFun_le_bound hM _)).mono_exponent le_top
    exact isLinePredictableWalshIntegrand_rect_memLp_two
      (ha.le.trans h1) h2 (h3.trans hbT) hφ hYm hY2
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun m ↦ ∑ p : Fin (2 ^ m) × Fin (2 ^ m), cell m p
  have hHn_pred : ∀ m, IsLinePredictableWalshIntegrand μ ℱ T (Hn m) := fun m ↦
    isLinePredictableWalshIntegrand_finsetSum Finset.univ (cell m) fun p _ ↦ hcell_pred m p
  have hHn_eval_out : ∀ m z ω, z ∉ Ioc a b ×ˢ Ioc c d → Hn m z ω = 0 := fun m z ω hnot ↦ by
    dsimp only [Hn]; rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hab_b := dyadicSubPt_bounds hab m p.1; have hcd_b := dyadicSubPt_bounds hcd m p.2
    dsimp only [cell]
    by_cases ht : dyadicSubPt a b m p.1 < z.1 ∧ z.1 ≤ dyadicSubPtNext a b m p.1
    · have hny : z.2 ∉ Ioc (dyadicSubPt c d m p.2) (dyadicSubPtNext c d m p.2) := fun hy ↦
        hnot ⟨⟨hab_b.1.trans_lt ht.1, ht.2.trans hab_b.2.2⟩,
          ⟨hcd_b.1.trans_lt hy.1, hy.2.trans hcd_b.2.2⟩⟩
      simp [ht, indicator_of_notMem hny]
    · simp [ht]
  have hHn_eval_in : ∀ m z ω, z ∈ Ioc a b ×ˢ Ioc c d →
      ∃ j k : Fin (2 ^ m), z.1 ∈ Ioc (dyadicSubPt a b m j) (dyadicSubPtNext a b m j) ∧
        z.2 ∈ Ioc (dyadicSubPt c d m k) (dyadicSubPtNext c d m k) ∧
        Hn m z ω = clampFun M (Y m j k ω) := fun m z ω hz ↦ by
    obtain ⟨j, hj, hj_uniq⟩ := dyadicSubPt_partition hab m hz.1
    obtain ⟨k, hk, hk_uniq⟩ := dyadicSubPt_partition hcd m hz.2
    refine ⟨j, k, hj, hk, ?_⟩
    dsimp only [Hn]; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (j, k)]
    · simp [cell, hj.1, hj.2, indicator_of_mem hk]
    · intro p _ hne; dsimp only [cell]
      by_cases ht : dyadicSubPt a b m p.1 < z.1 ∧ z.1 ≤ dyadicSubPtNext a b m p.1
      · have hny : z.2 ∉ Ioc (dyadicSubPt c d m p.2) (dyadicSubPtNext c d m p.2) := fun hy ↦
          hne (Prod.ext (hj_uniq p.1 ht) (hk_uniq p.2 hy))
        simp [ht, indicator_of_notMem hny]
      · simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdom_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦
      if p.1 ∈ Ioc a b ×ˢ Ioc c d then (2 * M) ^ 2 else 0) ν := by
    have hmem : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if p.1 ∈ Ioc a b ×ˢ Ioc c d then 2 * M else 0) 2 ν :=
      memLp_two_of_bdd_box a b c d (2 * M)
        (measurable_const.ite ((measurableSet_Ioc.prod measurableSet_Ioc).preimage measurable_fst)
          measurable_const).aestronglyMeasurable
        fun p ↦ by by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d <;> simp [hp, abs_of_nonneg hM]
    exact hmem.integrable_sq.congr (.of_forall fun p ↦ by
      by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d <;> simp [hp])
  have hY_ae_all : ∀ᵐ ω ∂μ, ∀ (m : ℕ) (j k : Fin (2 ^ m)),
      Z ω ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k) = Y m j k ω := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro j; rw [ae_all_iff]; exact hY_ae m j
  have hprod_ae : ∀ᵐ p ∂ν, ∀ (m : ℕ) (j k : Fin (2 ^ m)),
      Z p.2 ⟨dyadicSubPt a b m j, hSubPt_mem m j⟩ (dyadicSubPt c d m k) = Y m j k p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hY_ae_all
  refine isLinePredictableWalshIntegrand_of_tendsto_sq hHn_pred hHt_mem ?_
  simpa only [integral_zero, Htarget] using tendsto_integral_of_dominated_convergence
    (F := fun (m : ℕ) (p : (ℝ × ℝ) × Ω) ↦
      (Function.uncurry (Hn m) p - Function.uncurry Htarget p) ^ 2)
    (f := fun _ : (ℝ × ℝ) × Ω ↦ (0 : ℝ))
    (fun p : (ℝ × ℝ) × Ω ↦ if p.1 ∈ Ioc a b ×ˢ Ioc c d then (2 * M) ^ 2 else 0)
    (fun m ↦ ((hHn_pred m).1.sub hHt_mem).integrable_sq.aestronglyMeasurable) hdom_int
    (fun m ↦ .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (Hn m p.1 p.2 - Htarget p.1 p.2) ^ 2 ≤ _
      by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d
      · obtain ⟨j, k, _, _, hEq⟩ := hHn_eval_in m p.1 p.2 hp
        have hp1 : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1.1, hp.1.2.trans hbT⟩
        have h1 : |Hn m p.1 p.2| ≤ M := by rw [hEq]; exact abs_clampFun_le_bound hM _
        have h2 : |Htarget p.1 p.2| ≤ M := by
          simp only [Htarget, hp1, ↓reduceDIte, hp, ↓reduceIte]; exact abs_clampFun_le_bound hM _
        have hdiff : |Hn m p.1 p.2 - Htarget p.1 p.2| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
        simp only [hp, ↓reduceIte]
        nlinarith [sq_abs (Hn m p.1 p.2 - Htarget p.1 p.2),
          abs_nonneg (Hn m p.1 p.2 - Htarget p.1 p.2)]
      · have h1 := hHn_eval_out m p.1 p.2 hp
        have h2 : Htarget p.1 p.2 = 0 := by
          dsimp only [Htarget]; by_cases hp1 : p.1.1 ∈ Ioc (0 : ℝ) T <;> simp [hp, hp1]
        simp [hp, h1, h2])
    (hprod_ae.mono fun p hω ↦ by
      change Tendsto (fun m : ℕ ↦ (Hn m p.1 p.2 - Htarget p.1 p.2) ^ 2) atTop (𝓝 0)
      by_cases hp : p.1 ∈ Ioc a b ×ˢ Ioc c d
      · have hp1 : p.1.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans hp.1.1, hp.1.2.trans hbT⟩
        let g : Ioc (0 : ℝ) T × ℝ → ℝ := fun q ↦ clampFun M (Z p.2 q.1 q.2)
        have hg_cont : Continuous g := (continuous_clampFun M).comp (Z p.2).uncurry.continuous
        have hseq : ∀ m : ℕ, ∃ q : Ioc (0 : ℝ) T × ℝ,
            |q.1.1 - p.1.1| ≤ (b - a) / (2 ^ m : ℝ) ∧ |q.2 - p.1.2| ≤ (d - c) / (2 ^ m : ℝ) ∧
              Hn m p.1 p.2 = g q := fun m ↦ by
          obtain ⟨j, k, hj, hk, hEq⟩ := hHn_eval_in m p.1 p.2 hp
          refine ⟨(⟨dyadicSubPt a b m j, hSubPt_mem m j⟩, dyadicSubPt c d m k), ?_, ?_, ?_⟩
          · rw [abs_le]; have := dyadicSubPt_diff (lo := a) (hi := b) m j
            have hdiv1 : 0 ≤ (b - a) / (2 ^ m : ℝ) := by positivity
            exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
          · rw [abs_le]; have := dyadicSubPt_diff (lo := c) (hi := d) m k
            have hdiv2 : 0 ≤ (d - c) / (2 ^ m : ℝ) := by positivity
            exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
          · rw [hEq, ← hω m j k]
        choose q hq1 hq2 hq_eq using hseq
        have hpow_zero : Tendsto (fun m : ℕ ↦ (2 ^ m : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        have hq1_tend : Tendsto (fun m : ℕ ↦ (q m).1.1) atTop (𝓝 p.1.1) := by
          rw [← tendsto_sub_nhds_zero_iff]
          refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_)
            (by simpa [div_eq_mul_inv, mul_zero] using hpow_zero.const_mul (b - a))
          simpa [Real.norm_eq_abs, div_eq_mul_inv] using hq1 m
        have hq2_tend : Tendsto (fun m : ℕ ↦ (q m).2) atTop (𝓝 p.1.2) := by
          rw [← tendsto_sub_nhds_zero_iff]
          refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_)
            (by simpa [div_eq_mul_inv, mul_zero] using hpow_zero.const_mul (d - c))
          simpa [Real.norm_eq_abs, div_eq_mul_inv] using hq2 m
        have hq_tend : Tendsto q atTop (𝓝 (⟨p.1.1, hp1⟩, p.1.2)) :=
          (tendsto_subtype_rng.mpr hq1_tend).prodMk_nhds hq2_tend
        have hlim : Tendsto (fun m : ℕ ↦ Hn m p.1 p.2) atTop (𝓝 (Htarget p.1 p.2)) := by
          have h0 : Tendsto (fun m : ℕ ↦ g (q m)) atTop (𝓝 (g (⟨p.1.1, hp1⟩, p.1.2))) :=
            (hg_cont.tendsto _).comp hq_tend
          simpa only [hq_eq, Htarget, hp1, ↓reduceDIte, hp, ↓reduceIte, g] using h0
        simpa using (hlim.sub_const (Htarget p.1 p.2)).pow 2
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        have h1 := hHn_eval_out m p.1 p.2 hp
        have h2 : Htarget p.1 p.2 = 0 := by
          dsimp only [Htarget]; by_cases hp1 : p.1.1 ∈ Ioc (0 : ℝ) T <;> simp [hp, hp1]
        simp [h1, h2])

/-- Step B: predictability of any deterministic `L²` kernel supported on `(0, T] × ℝ` multiplied
by a clamped continuous adapted process, via `detBoxApprox`. -/
private lemma isLinePredictableWalshIntegrand_memLp_kernel_clamp_Ioc {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 < T) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {K : ℝ × ℝ → ℝ} (hKm : Measurable K) (hKlp : MemLp K 2 posHalfLineSpaceTimeMeasure)
    (hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0) {M : ℝ} (hM : 0 ≤ M) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0) := by
  classical
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let Htarget : ℝ × ℝ → Ω → ℝ := fun z ω ↦
    if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0
  have hHt_eq : Function.uncurry Htarget = fun p : (ℝ × ℝ) × Ω ↦
      if p.1.1 ∈ Ioc (0 : ℝ) T then
        K p.1 * clampFun M (if hz : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, hz⟩ p.1.2 else 0)
      else 0 := by
    ext ⟨z, ω⟩; dsimp only [Function.uncurry_apply_pair, Htarget]
    by_cases hp : z.1 ∈ Ioc (0 : ℝ) T
    · rw [dite_eq_left hp, ite_eq_left hp, dite_eq_left hp]
    · rw [dite_eq_right hp, ite_eq_right hp]
  have hHt_meas : Measurable (Function.uncurry Htarget) := by
    rw [hHt_eq]
    exact Measurable.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
      ((hKm.comp measurable_fst).mul
        ((continuous_clampFun M).measurable.comp (measurable_eval_Ioc hZm)))
      measurable_const
  have hHt_mem : MemLp (Function.uncurry Htarget) 2 ν :=
    ((hKlp.comp_fst μ).const_mul M).of_le hHt_meas.aestronglyMeasurable (.of_forall fun ⟨z, ω⟩ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
      dsimp only [Function.uncurry_apply_pair, Htarget]
      by_cases hp : z.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hp, abs_mul, mul_comm M |K z|]
        exact mul_le_mul_of_nonneg_left (abs_clampFun_le_bound hM _) (abs_nonneg _)
      · rw [dite_eq_right hp, abs_zero, hKsupp z hp, abs_zero, mul_zero])
  let Gn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z ω ↦
    if hz : z.1 ∈ Ioc (0 : ℝ) T then detBoxApprox T n K z * clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0
  have hGn_pred : ∀ n : ℕ, IsLinePredictableWalshIntegrand μ ℱ T (Gn n) := fun n ↦ by
    let term : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) → ℝ × ℝ → Ω → ℝ := fun p z ω ↦
      if hk : 0 < (p.1 : ℕ) then
        detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 K *
          (if hz : z.1 ∈ Ioc (0 : ℝ) T then
            if z ∈ boxSet T n p.1 p.2 then clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0 else 0)
      else 0
    have hsum_eq : Gn n = ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), term p := by
      ext z ω; rw [Finset.sum_apply, Finset.sum_apply]; dsimp only [Gn]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hz]
        by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
            0 < (p.1 : ℕ) ∧ z ∈ boxSet T n p.1 p.2
        · rcases hmem with ⟨⟨k, j⟩, hk, hzB⟩
          rw [detBoxApprox_apply_of_mem hT.le n K hk hzB, Finset.sum_eq_single (k, j)]
          · dsimp only [term]; rw [dite_eq_left hk, dite_eq_left hz, ite_eq_left hzB]
          · intro p _ hne
            have hnot : z ∉ boxSet T n p.1 p.2 := Set.disjoint_left.mp
              (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p) hne.symm) hzB
            dsimp only [term]
            by_cases hp : 0 < (p.1 : ℕ)
            · rw [dite_eq_left hp, dite_eq_left hz, ite_eq_right hnot, mul_zero]
            · rw [dite_eq_right hp]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hmem
          rw [detBoxApprox_apply_of_notMem T n K fun k hk j ↦ hmem (k, j) hk, zero_mul]
          symm; refine Finset.sum_eq_zero fun p _ ↦ ?_; dsimp only [term]
          by_cases hp : 0 < (p.1 : ℕ)
          · rw [dite_eq_left hp, dite_eq_left hz, ite_eq_right (hmem p hp), mul_zero]
          · rw [dite_eq_right hp]
      · rw [dite_eq_right hz]; symm; refine Finset.sum_eq_zero fun p _ ↦ ?_; dsimp only [term]
        by_cases hp : 0 < (p.1 : ℕ)
        · rw [dite_eq_left hp, dite_eq_right hz, mul_zero]
        · rw [dite_eq_right hp]
    rw [hsum_eq]
    refine isLinePredictableWalshIntegrand_finsetSum Finset.univ term fun p _ ↦ ?_
    by_cases hk : 0 < (p.1 : ℕ)
    · have hterm_eq : term p =
          detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 K •
            (fun z ω ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then
              if z ∈ boxSet T n p.1 p.2 then clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0 else 0) := by
        ext z ω; dsimp only [term, Pi.smul_apply, smul_eq_mul]; rw [dite_eq_left hk]
      rw [hterm_eq]; refine isLinePredictableWalshIntegrand_smul _ ?_
      have ha : 0 < dyadicTime T n p.1.castSucc := by
        simp only [dyadicTime_def, Fin.val_castSucc]
        have hk_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hk
        positivity
      have hab : dyadicTime T n p.1.castSucc < dyadicTime T n p.1.succ := by
        have hdiff := dyadicTime_sub_succ T n p.1
        have hpos : (0 : ℝ) < T / (2 ^ n : ℝ) := by positivity
        linarith
      have hbT : dyadicTime T n p.1.succ ≤ T := dyadicTime_le hT.le n p.1.succ
      have hcd : spatialBoxLeft n p.2 < spatialBoxRight n p.2 := by
        have hdiff := spatialBox_width n p.2; have hpos : (0 : ℝ) < (2 ^ n : ℝ)⁻¹ := by positivity
        linarith
      have hbox_eq : (fun (z : ℝ × ℝ) (ω : Ω) ↦
          if hz : z.1 ∈ Ioc (0 : ℝ) T then
            if z ∈ boxSet T n p.1 p.2 then clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0 else 0) =
          fun z ω ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then
            if z ∈ Ioc (dyadicTime T n p.1.castSucc) (dyadicTime T n p.1.succ) ×ˢ
                Ioc (spatialBoxLeft n p.2) (spatialBoxRight n p.2) then
              clampFun M (Z ω ⟨z.1, hz⟩ z.2) else 0 else 0 := by
        ext z ω
        by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
        · rw [dite_eq_left hz, dite_eq_left hz]
          by_cases hmem : z ∈ boxSet T n p.1 p.2
          · rw [ite_eq_left hmem]; exact (ite_eq_left (hmem : z ∈ _)).symm
          · rw [ite_eq_right hmem]; exact (ite_eq_right (hmem : z ∉ _)).symm
        · rw [dite_eq_right hz, dite_eq_right hz]
      rw [hbox_eq]
      exact isLinePredictableWalshIntegrand_box_clamp_Ioc (μ := μ) hZm hZad ha hab hbT hcd hM
    · have hterm0 : term p = 0 := by
        ext z ω; dsimp only [term, Pi.zero_apply]; exact dite_eq_right hk
      rw [hterm0]; exact isLinePredictableWalshIntegrand_zero μ ℱ T
  refine isLinePredictableWalshIntegrand_of_tendsto_sq hGn_pred hHt_mem ?_
  have htend_eLp := tendsto_eLpNorm_detBoxApprox hT hKlp hKsupp
  have hdiff_lp : ∀ n, MemLp (detBoxApprox T n K - K) 2 posHalfLineSpaceTimeMeasure := fun n ↦
    ((eLpNorm_detBoxApprox_le hT n hKlp.aestronglyMeasurable).trans_lt
      (hKlp.eLpNorm_lt_top : eLpNorm K 2 _ < ∞) |> fun h ↦ (h : MemLp _ 2 _)).sub hKlp
  have htend_sq : Tendsto (fun n : ℕ ↦
      M ^ 2 * ∫ z, (detBoxApprox T n K z - K z) ^ 2 ∂posHalfLineSpaceTimeMeasure) atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun n : ℕ ↦
        (eLpNorm (detBoxApprox T n K - K) 2 posHalfLineSpaceTimeMeasure).toReal) atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp).congr fun _ ↦ rfl
    have hsq_eq : ∀ n : ℕ, ∫ z, (detBoxApprox T n K z - K z) ^ 2 ∂posHalfLineSpaceTimeMeasure =
        ((eLpNorm (detBoxApprox T n K - K) 2 posHalfLineSpaceTimeMeasure).toReal) ^ 2 := fun n ↦ by
      have heq := Lp.norm_def ((hdiff_lp n).toLp (detBoxApprox T n K - K))
      rw [eLpNorm_congr_ae (hdiff_lp n).coeFn_toLp] at heq
      rw [← heq, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((hdiff_lp n).coeFn_toLp.mono fun z hz ↦ by simp [hz, sq])
    simpa [hsq_eq, mul_zero] using (hnorm_tend.pow 2).const_mul (M ^ 2)
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) htend_sq
  have hdom : Integrable (fun p : (ℝ × ℝ) × Ω ↦ M ^ 2 * (detBoxApprox T n K p.1 - K p.1) ^ 2) ν :=
    (((hdiff_lp n).comp_fst μ).integrable_sq).const_mul (M ^ 2)
  have hle : ∫ p, (Function.uncurry (Gn n) p - Function.uncurry Htarget p) ^ 2 ∂ν ≤
      ∫ p, M ^ 2 * (detBoxApprox T n K p.1 - K p.1) ^ 2 ∂ν := by
    refine integral_mono (((hGn_pred n).1.sub hHt_mem).integrable_sq) hdom fun p ↦ ?_
    change (Gn n p.1 p.2 - Htarget p.1 p.2) ^ 2 ≤ _; dsimp only [Gn, Htarget]
    by_cases hp : p.1.1 ∈ Ioc (0 : ℝ) T
    · simp only [hp, ↓reduceDIte, ← sub_mul, mul_pow]
      have hcl : (clampFun M (Z p.2 ⟨p.1.1, hp⟩ p.1.2)) ^ 2 ≤ M ^ 2 := by
        have := abs_clampFun_le_bound hM (Z p.2 ⟨p.1.1, hp⟩ p.1.2)
        nlinarith [sq_abs (clampFun M (Z p.2 ⟨p.1.1, hp⟩ p.1.2)),
          abs_nonneg (clampFun M (Z p.2 ⟨p.1.1, hp⟩ p.1.2))]
      rw [mul_comm (M ^ 2)]; exact mul_le_mul_of_nonneg_left hcl (sq_nonneg _)
    · simp only [hp, ↓reduceDIte, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
  refine hle.trans_eq ?_
  rw [integral_prod _ hdom]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂μ) := by
  trans ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ
  · refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · exact
      (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma lineHeatKernel_le_of_ge {α ε s : ℝ} (hα : 0 < α) (hε : 0 < ε) (hεs : ε ≤ s)
    (y : ℝ) : lineHeatKernel α s y ≤ (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < s := hε.trans_le hεs; rw [lineHeatKernel_of_pos hα hs]
  have hexp : Real.exp (-(y ^ 2) / (2 * α * s)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
  have hrpow : (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hεs (by positivity))
      (by norm_num)
  calc (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / (2 * α * s))
      ≤ (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) := by simpa using hrpow

private lemma compactSupport_bound_and_radius {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    ∃ R B : ℝ, 0 ≤ R ∧ 0 ≤ B ∧ (∀ y : ℝ, R < |y| → φ y = 0) ∧ (∀ y : ℝ, |φ y| ≤ B) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hsupp
  refine ⟨max R₀ 0, B, le_max_right _ _, (norm_nonneg (φ 0)).trans (hB 0), ?_, hB⟩
  intro y hy; by_contra hne
  have hball := hR₀ (subset_tsupport φ (Function.mem_support.mpr hne))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball; linarith [le_max_left R₀ 0]

private lemma lintegral_const_mul_enorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫⁻ ω, ‖c * f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (c ^ 2 * ∫ ω, f ω ^ 2 ∂μ) := by
  have hinner : ∫⁻ ω, ‖c * f ω‖ₑ ^ (2 : ℝ) ∂μ = ‖c‖ₑ ^ (2 : ℝ) * ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun ω ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [hinner, lintegral_enorm_sq_eq_ofReal_integral_sq hf, ENNReal.rpow_two,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_mul (sq_nonneg _)]

end PrivateHelpers

/-! ### General Predictability of Continuous Adapted Processes -/

section ContinuousAdaptedPredictability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **General predictability on `(0, T]`**: if $Z : \Omega \to C((0, T], C(\mathbb{R}))$ is
measurable and almost surely $\mathcal{F}_t$-adapted, and $K : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ is measurable, supported in $(0, T] \times \mathbb{R}$, with
$K(s, y) Z(s, y) \in L^2((0, \infty) \times \mathbb{R} \times \Omega)$, then $K \cdot Z$ is a
predictable whole-line Walsh integrand on $(0, T]$. -/
theorem isLinePredictableWalshIntegrand_of_continuous_adapted_Ioc
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {K : ℝ × ℝ → ℝ} (hKm : Measurable K)
    (hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0)
    (hMem : MemLp (Function.uncurry fun (z : ℝ × ℝ) (ω : Ω) ↦
        if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0) := by
  by_cases hT : 0 < T
  · let ν := posHalfLineSpaceTimeMeasure.prod μ
    let H : ℝ × ℝ → Ω → ℝ := fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0
    let Kn : ℕ → ℝ × ℝ → ℝ := fun n z ↦ if |z.2| ≤ (n : ℝ) then clampFun (n : ℝ) (K z) else 0
    let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then Kn n z * clampFun (n : ℝ) (Z ω ⟨z.1, hz⟩ z.2) else 0
    have hKn_meas : ∀ n, Measurable (Kn n) := fun n ↦ Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
      ((continuous_clampFun (n : ℝ)).measurable.comp hKm) measurable_const
    have hKn_supp : ∀ n (z : ℝ × ℝ), z.1 ∉ Ioc 0 T → Kn n z = 0 := fun n z hz ↦ by
      dsimp only [Kn]
      by_cases hy : |z.2| ≤ (n : ℝ)
      · rw [ite_eq_left hy, hKsupp z hz]; simp [clampFun]
      · exact ite_eq_right hy
    have hKn_lp : ∀ n, MemLp (Kn n) 2 posHalfLineSpaceTimeMeasure := fun n ↦ by
      let B : Set (ℝ × ℝ) := Ioc (0 : ℝ) T ×ˢ Icc (-(n : ℝ)) (n : ℝ)
      have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Icc
      have hB_fin : posHalfLineSpaceTimeMeasure B < ∞ := by
        rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]
        exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      refine (memLp_indicator_const 2 hB.nullMeasurableSet (n : ℝ) (Or.inr hB_fin.ne)).mono'
        (hKn_meas n).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hz1 : z.1 ∈ Ioc (0 : ℝ) T
      · by_cases hy : |z.2| ≤ (n : ℝ)
        · dsimp only [Kn]; rw [ite_eq_left hy, indicator_of_mem (⟨hz1, abs_le.mp hy⟩ : z ∈ B)]
          exact abs_clampFun_le_bound (Nat.cast_nonneg n) _
        · have hzB : z ∉ B := fun h ↦ hy (abs_le.mpr h.2)
          dsimp only [Kn]; rw [ite_eq_right hy, indicator_of_notMem hzB, abs_zero]
      · rw [hKn_supp n z hz1, indicator_of_notMem (fun (h : z ∈ B) ↦ hz1 h.1), abs_zero]
    have hHn_pred : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) := fun n ↦
      isLinePredictableWalshIntegrand_memLp_kernel_clamp_Ioc hT hZm hZad
        (hKn_meas n) (hKn_lp n) (hKn_supp n) (Nat.cast_nonneg n)
    refine isLinePredictableWalshIntegrand_of_tendsto_sq hHn_pred hMem ?_
    have htend := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (p : (ℝ × ℝ) × Ω) ↦
        (Function.uncurry (Hn n) p - Function.uncurry H p) ^ 2)
      (f := fun _ : (ℝ × ℝ) × Ω ↦ (0 : ℝ))
      (fun p : (ℝ × ℝ) × Ω ↦ 4 * (Function.uncurry H p) ^ 2)
      (fun n ↦ ((hHn_pred n).1.sub hMem).integrable_sq.aestronglyMeasurable)
      (hMem.integrable_sq.const_mul 4)
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : |Function.uncurry (Hn n) p| ≤ |Function.uncurry H p| := by
          change |Hn n p.1 p.2| ≤ |H p.1 p.2|; dsimp only [Hn, H]
          by_cases hp : p.1.1 ∈ Ioc (0 : ℝ) T
          · rw [dite_eq_left hp, dite_eq_left hp, abs_mul, abs_mul]
            have hK_le : |Kn n p.1| ≤ |K p.1| := by
              dsimp only [Kn]
              by_cases hc : |p.1.2| ≤ (n : ℝ)
              · rw [ite_eq_left hc]; exact abs_clampFun_le (Nat.cast_nonneg n) _
              · rw [ite_eq_right hc, abs_zero]; exact abs_nonneg _
            exact mul_le_mul hK_le (abs_clampFun_le (Nat.cast_nonneg n) _)
              (abs_nonneg _) (abs_nonneg _)
          · rw [dite_eq_right hp, dite_eq_right hp]
        have hdiff : |Function.uncurry (Hn n) p - Function.uncurry H p| ≤
            2 * |Function.uncurry H p| := (abs_sub _ _).trans (by linarith)
        nlinarith [sq_abs (Function.uncurry (Hn n) p - Function.uncurry H p),
          sq_abs (Function.uncurry H p),
          abs_nonneg (Function.uncurry (Hn n) p - Function.uncurry H p),
          abs_nonneg (Function.uncurry H p)])
      (.of_forall fun p ↦ by
        change Tendsto (fun n : ℕ ↦ (Hn n p.1 p.2 - H p.1 p.2) ^ 2) atTop (𝓝 0)
        by_cases hp : p.1.1 ∈ Ioc (0 : ℝ) T
        · obtain ⟨N1, hN1⟩ := exists_nat_ge |p.1.2|
          obtain ⟨N2, hN2⟩ := clampFun_eventually_eq (K p.1)
          obtain ⟨N3, hN3⟩ := clampFun_eventually_eq (Z p.2 ⟨p.1.1, hp⟩ p.1.2)
          refine tendsto_const_nhds.congr'
            (eventually_atTop.mpr ⟨max N1 (max N2 N3), fun n hn ↦ ?_⟩)
          have hn1 : |p.1.2| ≤ (n : ℝ) :=
            hN1.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
          have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
          have hn3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
          dsimp only [Hn, H, Kn]
          rw [dite_eq_left hp, dite_eq_left hp, ite_eq_left hn1, hN2 n hn2, hN3 n hn3,
            sub_self, zero_pow two_ne_zero]
        · refine tendsto_const_nhds.congr fun n ↦ ?_; dsimp only [Hn, H]
          rw [dite_eq_right hp, dite_eq_right hp, sub_self, zero_pow two_ne_zero])
    simpa only [integral_zero, H] using htend
  · have hzero : (fun (z : ℝ × ℝ) (ω : Ω) ↦
        if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0) = 0 := by
      ext z ω
      have hz : z.1 ∉ Ioc (0 : ℝ) T := fun h ↦ hT (h.1.trans_le h.2)
      simp [hz]
    rw [hzero]; exact isLinePredictableWalshIntegrand_zero μ ℱ T

/-- **General predictability on `[0, T]`**: if $Z : \Omega \to C([0, T], C(\mathbb{R}))$ is
measurable and almost surely $\mathcal{F}_t$-adapted, and $K : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ is measurable, supported in $(0, T] \times \mathbb{R}$, with
$K(s, y) Z(s, y) \in L^2((0, \infty) \times \mathbb{R} \times \Omega)$, then $K \cdot Z$ is a
predictable whole-line Walsh integrand on $(0, T]$. -/
theorem isLinePredictableWalshIntegrand_of_continuous_adapted_Icc
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {K : ℝ × ℝ → ℝ} (hKm : Measurable K)
    (hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0)
    (hMem : MemLp (Function.uncurry fun (z : ℝ × ℝ) (ω : Ω) ↦
        if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) :=
  isLinePredictableWalshIntegrand_of_continuous_adapted_Ioc
    ((measurable_restrictContinuousToPos T).comp hZm)
    (fun t x ↦ hZad ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x) hKm hKsupp hMem

/-! ### Spatial-Pairing Martingale Integrand Corollaries -/

/-- Spatial-pairing predictability on `[0, T]`: for a continuous adapted process $Z$ satisfying
`HasExpGrowthBound μ T Z` and a continuous compactly supported test function $\varphi$, the
martingale integrand $\mathbf{1}_{(0, T]}(s)\,\lambda \varphi(y) Z(s, y)$ is a predictable
whole-line Walsh integrand. -/
theorem isLinePredictableWalshIntegrand_spatialPairing_Icc
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZgr : HasExpGrowthBound μ T Z) (lam : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then lam * φ z.2 * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) := by
  let K : ℝ × ℝ → ℝ := fun z ↦ if z.1 ∈ Ioc (0 : ℝ) T then lam * φ z.2 else 0
  have hKm : Measurable K :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      (measurable_const.mul (hφ.measurable.comp measurable_snd)) measurable_const
  have hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0 := fun z hz ↦ ite_eq_right hz
  have hEq : (fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then lam * φ z.2 * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) =
      fun z ω ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0 := by
    ext z ω
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
    · rw [dite_eq_left hz, dite_eq_left hz]; dsimp only [K]; rw [ite_eq_left hz]
    · rw [dite_eq_right hz, dite_eq_right hz]
  rw [hEq]
  refine isLinePredictableWalshIntegrand_of_continuous_adapted_Icc hZm hZad hKm hKsupp ?_
  have hHm_eq : Function.uncurry (fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) =
      fun p : (ℝ × ℝ) × Ω ↦
        if p.1.1 ∈ Ioc (0 : ℝ) T then
          K p.1 * (if hz : p.1.1 ∈ Ioc (0 : ℝ) T then
            restrictContinuousToPos T (Z p.2) ⟨p.1.1, hz⟩ p.1.2 else 0)
        else 0 := by
    ext ⟨z, ω⟩
    dsimp only [Function.uncurry_apply_pair]
    by_cases hp : z.1 ∈ Ioc (0 : ℝ) T
    · rw [dite_eq_left hp, ite_eq_left hp, dite_eq_left hp, restrictContinuousToPos_apply]
    · rw [dite_eq_right hp, ite_eq_right hp]
  have hHm : Measurable (Function.uncurry fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0) := by
    rw [hHm_eq]
    exact Measurable.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
      ((hKm.comp measurable_fst).mul
        (measurable_eval_Ioc ((measurable_restrictContinuousToPos T).comp hZm)))
      measurable_const
  refine memLp_two_of_lintegral_sq_lt_top hHm.aestronglyMeasurable ?_
  rcases hZgr with ⟨C, hC, a, ha, hbound⟩
  obtain ⟨R, B, _, hB_nn, hφ_out, hB⟩ := compactSupport_bound_and_radius hφ hsupp
  let Mbound : ℝ := (|lam| * B) ^ 2 * (C * Real.exp (a * R))
  rw [MeasureTheory.lintegral_prod (μ := posHalfLineSpaceTimeMeasure) (ν := μ) _
    (hHm.eNorm.pow_const (2 : ℝ)).aemeasurable]
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) T ×ˢ Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hle : ∫⁻ z, ∫⁻ ω, ‖Function.uncurry (fun (z : ℝ × ℝ) (ω : Ω) ↦
        if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0)
        (z, ω)‖ₑ ^ (2 : ℝ) ∂μ ∂posHalfLineSpaceTimeMeasure ≤
      ∫⁻ z, S.indicator (fun _ ↦ ENNReal.ofReal Mbound) z ∂posHalfLineSpaceTimeMeasure := by
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
    · by_cases hy : |z.2| ≤ R
      · rw [indicator_of_mem (⟨hz, abs_le.mp hy⟩ : z ∈ S)]
        simp only [Function.uncurry_apply_pair, hz, ↓reduceDIte]
        rw [lintegral_const_mul_enorm_sq _ (hbound ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2).1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hK_le : |K z| ≤ |lam| * B := by
          simp only [K, hz, ↓reduceIte, abs_mul]
          exact mul_le_mul_of_nonneg_left (hB z.2) (abs_nonneg _)
        have hKsq : K z ^ 2 ≤ (|lam| * B) ^ 2 := by
          nlinarith [sq_abs (K z), abs_nonneg (K z), mul_nonneg (abs_nonneg lam) hB_nn]
        have hZsq : ∫ ω, (Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2) ^ 2 ∂μ ≤ C * Real.exp (a * R) :=
          (hbound ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2).2.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy ha)) hC)
        exact mul_le_mul hKsq hZsq (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      · have hφ0 : φ z.2 = 0 := hφ_out z.2 (not_le.mp hy)
        simp [K, hφ0]
    · rw [indicator_of_notMem (fun (h : z ∈ S) ↦ hz h.1)]
      simp only [Function.uncurry_apply_pair, hz, ↓reduceDIte, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), lintegral_zero, le_refl]
  refine hle.trans_lt ?_
  rw [lintegral_indicator hS, setLIntegral_const, posHalfLineSpaceTimeMeasure_def,
    Measure.prod_prod]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ ?_)
  · exact (Measure.restrict_apply_le _ _).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- Spatial-pairing predictability on `(ε, T]` for narrow-wedge solutions: for a continuous adapted
process $Z$ on $(0, T]$ satisfying the Gaussian heat-kernel second-moment envelope
$\mathbb{E}[Z(t, x)^2] \le M G_\alpha(t, x)^2$ and a continuous compactly supported test function
$\varphi$, the martingale integrand $\mathbf{1}_{(\varepsilon, T]}(s)\,\lambda \varphi(y) Z(s, y)$
is a predictable whole-line Walsh integrand. -/
theorem isLinePredictableWalshIntegrand_spatialPairing_Ioc
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hεT : ε ≤ T) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZm : Measurable Z)
    (hZad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZgr : ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z ω t x) 2 μ ∧ ∫ ω, (Z ω t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.1 x ^ 2)
    (lam : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦
      if hz : ε < z.1 ∧ z.1 ≤ T then
        lam * φ z.2 * Z ω ⟨z.1, ⟨hε.trans hz.1, hz.2⟩⟩ z.2
      else 0) := by
  let K : ℝ × ℝ → ℝ := fun z ↦ if ε < z.1 ∧ z.1 ≤ T then lam * φ z.2 else 0
  have hKm : Measurable K :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst :
        MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc ε T})
      (measurable_const.mul (hφ.measurable.comp measurable_snd)) measurable_const
  have hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0 := fun z hz ↦
    ite_eq_right fun h ↦ hz ⟨hε.trans h.1, h.2⟩
  have hEq : (fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : ε < z.1 ∧ z.1 ≤ T then
        lam * φ z.2 * Z ω ⟨z.1, ⟨hε.trans hz.1, hz.2⟩⟩ z.2
      else 0) =
      fun z ω ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0 := by
    ext z ω
    by_cases hz : ε < z.1 ∧ z.1 ≤ T
    · have hz' : z.1 ∈ Ioc (0 : ℝ) T := ⟨hε.trans hz.1, hz.2⟩
      rw [dite_eq_left hz, dite_eq_left hz']; dsimp only [K]; rw [ite_eq_left hz]
    · by_cases hz' : z.1 ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_right hz, dite_eq_left hz']; dsimp only [K]; rw [ite_eq_right hz, zero_mul]
      · rw [dite_eq_right hz, dite_eq_right hz']
  rw [hEq]
  refine isLinePredictableWalshIntegrand_of_continuous_adapted_Ioc hZm hZad hKm hKsupp ?_
  have hHm_eq : Function.uncurry (fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0) =
      fun p : (ℝ × ℝ) × Ω ↦
        if p.1.1 ∈ Ioc (0 : ℝ) T then
          K p.1 * (if hz : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, hz⟩ p.1.2 else 0)
        else 0 := by
    ext ⟨z, ω⟩; dsimp only [Function.uncurry_apply_pair]
    by_cases hp : z.1 ∈ Ioc (0 : ℝ) T
    · rw [dite_eq_left hp, ite_eq_left hp, dite_eq_left hp]
    · rw [dite_eq_right hp, ite_eq_right hp]
  have hHm : Measurable (Function.uncurry fun (z : ℝ × ℝ) (ω : Ω) ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0) := by
    rw [hHm_eq]
    exact Measurable.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
      ((hKm.comp measurable_fst).mul (measurable_eval_Ioc hZm)) measurable_const
  refine memLp_two_of_lintegral_sq_lt_top hHm.aestronglyMeasurable ?_
  rcases hZgr with ⟨M, hM, hbound⟩
  obtain ⟨R, B, _, hB_nn, hφ_out, hB⟩ := compactSupport_bound_and_radius hφ hsupp
  let Gmax : ℝ := (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
  let Mbound : ℝ := (|lam| * B) ^ 2 * (M * Gmax ^ 2)
  rw [MeasureTheory.lintegral_prod (μ := posHalfLineSpaceTimeMeasure) (ν := μ) _
    (hHm.eNorm.pow_const (2 : ℝ)).aemeasurable]
  let S : Set (ℝ × ℝ) := Ioc ε T ×ˢ Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hle : ∫⁻ z, ∫⁻ ω, ‖Function.uncurry (fun (z : ℝ × ℝ) (ω : Ω) ↦
        if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * Z ω ⟨z.1, hz⟩ z.2 else 0)
        (z, ω)‖ₑ ^ (2 : ℝ) ∂μ ∂posHalfLineSpaceTimeMeasure ≤
      ∫⁻ z, S.indicator (fun _ ↦ ENNReal.ofReal Mbound) z ∂posHalfLineSpaceTimeMeasure := by
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : ε < z.1 ∧ z.1 ≤ T
    · have hz0 : z.1 ∈ Ioc (0 : ℝ) T := ⟨hε.trans hz.1, hz.2⟩
      by_cases hy : |z.2| ≤ R
      · rw [indicator_of_mem (⟨hz, abs_le.mp hy⟩ : z ∈ S)]
        simp only [Function.uncurry_apply_pair, hz0, ↓reduceDIte]
        rw [lintegral_const_mul_enorm_sq _ (hbound ⟨z.1, hz0⟩ z.2).1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hK_le : |K z| ≤ |lam| * B := by
          simp only [K, hz, and_self, ↓reduceIte, abs_mul]
          exact mul_le_mul_of_nonneg_left (hB z.2) (abs_nonneg _)
        have hKsq : K z ^ 2 ≤ (|lam| * B) ^ 2 := by
          nlinarith [sq_abs (K z), abs_nonneg (K z), mul_nonneg (abs_nonneg lam) hB_nn]
        have hG_le : lineHeatKernel α z.1 z.2 ≤ Gmax :=
          lineHeatKernel_le_of_ge hα hε hz.1.le z.2
        have hGsq : lineHeatKernel α z.1 z.2 ^ 2 ≤ Gmax ^ 2 :=
          pow_le_pow_left₀ (lineHeatKernel_nonneg α z.1 z.2) hG_le 2
        have hZsq : ∫ ω, (Z ω ⟨z.1, hz0⟩ z.2) ^ 2 ∂μ ≤ M * Gmax ^ 2 :=
          (hbound ⟨z.1, hz0⟩ z.2).2.trans (mul_le_mul_of_nonneg_left hGsq hM)
        exact mul_le_mul hKsq hZsq (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      · have hφ0 : φ z.2 = 0 := hφ_out z.2 (not_le.mp hy)
        simp [K, hz, hφ0]
    · by_cases hz0 : z.1 ∈ Ioc (0 : ℝ) T <;> simp [K, hz]
  refine hle.trans_lt ?_
  rw [lintegral_indicator hS, setLIntegral_const, posHalfLineSpaceTimeMeasure_def,
    Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (fun s (hs : s ∈ Ioc ε T) ↦ hε.trans hs.1),
    Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hεT)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end ContinuousAdaptedPredictability

/-! ### standard Lean axioms Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Under standard Lean axioms, witness applying
`isLinePredictableWalshIntegrand_spatialPairing_Icc` to the caloric
exponential path `lineCaloricExpPath α T` and any continuous compactly supported test function
$\varphi$. -/
theorem isLinePredictableWalshIntegrand_spatialPairing_lineCaloricExpPath
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T α : ℝ} (hα : 0 < α) (lam : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then
        lam * φ z.2 * lineCaloricExpPath α T ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2
      else 0) := by
  have hZgr : HasExpGrowthBound μ T (fun _ : Ω ↦ lineCaloricExpPath α T) := by
    refine ⟨Real.exp (α * max T 0), (Real.exp_pos _).le, 2, by norm_num, fun t x ↦
      ⟨memLp_const _, ?_⟩⟩
    simp only [lineCaloricExpPath_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← Real.exp_nat_mul]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htT := mul_le_mul_of_nonneg_left (t.2.2.trans (le_max_left T 0)) hα.le
    have hx := le_abs_self x
    push_cast; linarith
  exact isLinePredictableWalshIntegrand_spatialPairing_Icc
    (Z := fun _ : Ω ↦ lineCaloricExpPath α T) measurable_const
    (fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩) hZgr lam hφ hsupp

/-- Concrete `[Nontrivial]` witness under standard Lean axioms for
`isLinePredictableWalshIntegrand_spatialPairing_Icc` using `lineCaloricExpPath` and a smooth
compactly supported bump function $\varphi$ with $\varphi(0) = 1$. -/
theorem exists_isLinePredictableWalshIntegrand_spatialPairing_nontrivial
    {T α : ℝ} (hα : 0 < α) (lam : ℝ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ mΩ) (φ : ℝ → ℝ),
      Continuous φ ∧ HasCompactSupport φ ∧ φ 0 = 1 ∧
        IsLinePredictableWalshIntegrand μ ℱ T (fun z _ ↦
          if hz : z.1 ∈ Ioc (0 : ℝ) T then
            lam * φ z.2 * lineCaloricExpPath α T ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2
          else 0) := by
  obtain ⟨Ω, hnt, mΩ, μ, _, hW⟩ := exists_isLineSpaceTimeWhiteNoise_nontrivial
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨Ω, hnt, mΩ, μ, inferInstance, ⊥, χ, χ.continuous, χ.hasCompactSupport,
    χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
    isLinePredictableWalshIntegrand_spatialPairing_lineCaloricExpPath ⊥ hα lam
      χ.continuous χ.hasCompactSupport⟩

end NonVacuityWitnesses

end ProbabilityTheory.SheCore
