module

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# `C¹` Nemytskii Superposition Calculus and Nonlocal Choquard Energy

This module builds on `PaperLib.Analysis.FractionalSobolev.RieszChoquard` to prove `C¹`
Fréchet differentiability of two-exponent Nemytskii superposition operators for continuous
nonlinearities and the resulting `C¹` nonlocal Choquard energy functional:

1. **Shared `L^p` truncation and tail helpers**:
   `TauCeti.add_rpow_le_two_rpow_mul`, `TauCeti.integral_abs_rpow_le_of_eLpNorm_le`,
   `TauCeti.eLpNorm_le_ofReal_of_integral_rpow_le`, `TauCeti.measure_ge_lt_top_of_memLp`,
   and `TauCeti.tendsto_tail_integral_zero`.
2. **`C¹` Nemytskii superposition calculus**:
   For any real normed space `X` equipped with bounded linear embeddings
   `ιA : X →L[ℝ] Lp ℝ (r * a) μ` and `ιB : X →L[ℝ] Lp ℝ (r * b) μ` agreeing `μ`-almost
   everywhere, `TauCeti.nemytskiiPrimitive` is Fréchet differentiable
   (`TauCeti.hasFDerivAt_nemytskiiPrimitive`), continuous (`TauCeti.continuous_nemytskiiPrimitive`),
   and `C¹` (`TauCeti.contDiff_nemytskiiPrimitive`) for arbitrary continuous `f` satisfying the
   two-exponent growth bound (zero `C¹` assumption on `f`).
3. **`C¹` nonlocal Choquard energy**:
   Composing with `TauCeti.choquardQuad` gives `TauCeti.choquardEnergy`, its explicit Fréchet
   derivative `TauCeti.hasFDerivAt_choquardEnergy`, and `C¹` smoothness
   `TauCeti.contDiff_choquardEnergy`.

## Main declarations

* `TauCeti.nemytskiiPrimitive`, `TauCeti.nemytskiiPrimitive_coeFn`,
  `TauCeti.nemytskiiDeriv`, `TauCeti.nemytskiiDeriv_coeFn`,
  `TauCeti.hasFDerivAt_nemytskiiPrimitive`, `TauCeti.continuous_nemytskiiPrimitive`,
  `TauCeti.contDiff_nemytskiiPrimitive`.
* `TauCeti.choquardEnergy`, `TauCeti.choquardEnergy_def`, `TauCeti.choquardEnergy_eq_pairing`,
  `TauCeti.choquardEnergy_zero`, `TauCeti.hasFDerivAt_choquardEnergy`,
  `TauCeti.contDiff_choquardEnergy`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Shared real-analytic and `L^p` truncation helpers -/

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Elementary power-sum inequality `(x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s)` for `x, y, s ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
    (ENNReal.ofReal x) (ENNReal.ofReal y) hs
  rw [← ENNReal.ofReal_add hx hy, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hx hy) hs,
    ENNReal.ofReal_rpow_of_nonneg hx hs, ENNReal.ofReal_rpow_of_nonneg hy hs,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Real-integral upper bound `∫ |u| ^ q ≤ M.toReal ^ q` from `eLpNorm u (ofReal q) μ ≤ M`. -/
theorem integral_abs_rpow_le_of_eLpNorm_le {q : ℝ} (hq : 0 < q) {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ) {M : ℝ≥0∞} (hM : M < ∞)
    (hle : eLpNorm u (ENNReal.ofReal q) μ ≤ M) :
    ∫ x, |u x| ^ q ∂μ ≤ M.toReal ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hu_mem : MemLp u (ENNReal.ofReal q) μ := hle.trans_lt hM
  have hint : Integrable (fun x ↦ |u x| ^ q) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hu_mem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have hlin := ENNReal.rpow_le_rpow
    ((eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hu).symm.trans_le hle) hq.le
  rw [ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one] at hlin
  have hof : ∫⁻ x, ‖u x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |u x| ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hof] at hlin
  have hto := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hq.le hM.ne) hlin
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.toReal_rpow] at hto

/-- Single-exponent tail `eLpNorm` bound from an integral bound on `|w| ^ q`. -/
theorem eLpNorm_le_ofReal_of_integral_rpow_le {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ)
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    (hint : Integrable (fun x ↦ |w x| ^ q) μ) (hle : ∫ x, |w x| ^ q ∂μ ≤ τ ^ q) :
    eLpNorm w (ENNReal.ofReal q) μ ≤ ENNReal.ofReal τ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hw,
    ENNReal.toReal_ofReal hq.le]
  have hlin : ∫⁻ x, ‖w x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |w x| ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hlin]
  calc (ENNReal.ofReal (∫ x, |w x| ^ q ∂μ)) ^ (1 / q)
      ≤ (ENNReal.ofReal (τ ^ q)) ^ (1 / q) := by gcongr
    _ = ENNReal.ofReal τ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hτ.le _) (by positivity),
          ← Real.rpow_mul hτ.le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Markov finiteness of `{η ≤ |u|}` for `u ∈ L^q(μ)` with `q > 0` and `η > 0`. -/
theorem measure_ge_lt_top_of_memLp {q η : ℝ} (hq : 0 < q) (hη : 0 < η)
    {u : α → ℝ} (hu_meas : Measurable u) (hu : MemLp u (ENNReal.ofReal q) μ) :
    μ {x : α | η ≤ |u x|} < ∞ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hsub : {x : α | η ≤ |u x|} ⊆ {x : α | ENNReal.ofReal (η ^ q) ≤ ‖u x‖ₑ ^ q} := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hη.le hx hq.le)
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
    ((hu_meas.eNorm.aemeasurable (μ := μ)).pow_const q) (ENNReal.ofReal (η ^ q))
  have hlin_fin : ∫⁻ x, ‖u x‖ₑ ^ q ∂μ < ∞ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.ofReal_ne_top
      hu.aestronglyMeasurable).mp hu.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofReal hq.le] using this
  have hη0 : ENNReal.ofReal (η ^ q) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hη _)).ne'
  have hlt : μ {x : α | ENNReal.ofReal (η ^ q) ≤ ‖u x‖ₑ ^ q} < ∞ := by
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.mul_top hη0] at hmark
    exact hlin_fin.ne (top_le_iff.mp hmark)
  exact (measure_mono hsub).trans_lt hlt

/-- Dominated convergence to `0` of the tail integral on `{|u| < 1/(n+1) ∨ n+1 < |u|}` for any
nonnegative integrable function vanishing where `u = 0`. -/
theorem tendsto_tail_integral_zero {u g : α → ℝ} (hu_meas : Measurable u)
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) (hg_zero : ∀ x, |u x| = 0 → g x = 0) :
    Tendsto (fun n : ℕ ↦
      ∫ x, (if |u x| < (1 : ℝ) / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) < |u x| then g x else 0) ∂μ)
      atTop (𝓝 0) := by
  have hu_abs : Measurable fun x ↦ |u x| := continuous_abs.measurable.comp hu_meas
  let F : ℕ → α → ℝ := fun n x ↦
    if |u x| < (1 : ℝ) / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) < |u x| then g x else 0
  have h0 : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g (fun n ↦ ?_) hg
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [F]; split_ifs
        · rw [abs_of_nonneg (hg0 x)]
        · rw [abs_zero]; exact hg0 x)
      (.of_forall fun x ↦ ?_)
    · have hs : MeasurableSet {x : α | |u x| < (1 : ℝ) / ((n : ℝ) + 1) ∨
          ((n : ℝ) + 1) < |u x|} :=
        (measurableSet_lt hu_abs measurable_const).union (measurableSet_lt measurable_const hu_abs)
      exact (hg.aestronglyMeasurable.indicator hs).congr (.of_forall fun x ↦ by simp [F, indicator])
    · rcases (abs_nonneg (u x)).eq_or_lt with h0 | hpos
      · have hzero : ∀ n : ℕ, F n x = 0 := fun n ↦ by dsimp [F]; rw [hg_zero x h0.symm, ite_self]
        simp_rw [hzero]; exact tendsto_const_nhds
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|u x|⁻¹)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt |u x|
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ |u x| := by
          have hn1 : |u x|⁻¹ < (n : ℝ) + 1 :=
            hN₁.trans_le (by
              exact_mod_cast (le_max_left N₁ N₂ |>.trans hn |>.trans (Nat.le_succ n)))
          rw [div_le_iff₀ (by positivity)]
          have := mul_lt_mul_of_pos_left hn1 hpos
          rw [mul_inv_cancel₀ hpos.ne'] at this; linarith
        have h2 : |u x| ≤ (n : ℝ) + 1 :=
          hN₂.le.trans (by
            exact_mod_cast (le_max_right N₁ N₂ |>.trans hn |>.trans (Nat.le_succ n)))
        dsimp [F]; exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> linarith
  simpa [F] using h0

/-- Choosing `0 < η ≤ M` so the tail `w = 1_{|u| < η ∨ |u| > M} * |u|` has `L^{pA}` and `L^{pB}`
norms at most `τ`, while `{η ≤ |u| ≤ M}` has finite measure. -/
private lemma exists_tail_cutoffs {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {u : α → ℝ} (hu_meas : Measurable u)
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ M ∧
      eLpNorm (fun x ↦ if |u x| < η ∨ M < |u x| then |u x| else 0)
        (ENNReal.ofReal (r.toReal * a)) μ ≤ ENNReal.ofReal τ ∧
      eLpNorm (fun x ↦ if |u x| < η ∨ M < |u x| then |u x| else 0)
        (ENNReal.ofReal (r.toReal * b)) μ ≤ ENNReal.ofReal τ ∧
      μ {x : α | η ≤ |u x| ∧ |u x| ≤ M} < ∞ := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have hpA_pos : 0 < r.toReal * a := by positivity
  have hpB_pos : 0 < r.toReal * b := by positivity
  have hintA : Integrable (fun x ↦ |u x| ^ (r.toReal * a)) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpA_pos.le] using
      huA.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpA_pos).ne' ENNReal.ofReal_ne_top
  have hintB : Integrable (fun x ↦ |u x| ^ (r.toReal * b)) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpB_pos.le] using
      huB.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpB_pos).ne' ENNReal.ofReal_ne_top
  have hintAB : Integrable (fun x ↦ |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b)) μ :=
    hintA.add hintB
  have hseq_lim := tendsto_tail_integral_zero hu_meas hintAB
    (fun x ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun x h0 ↦ by rw [h0, Real.zero_rpow hpA_pos.ne', Real.zero_rpow hpB_pos.ne', add_zero])
  set σ : ℝ := min (τ ^ (r.toReal * a)) (τ ^ (r.toReal * b))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq_lim) σ
    (lt_min (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hτ _))
  set η : ℝ := 1 / ((N : ℝ) + 1)
  set M : ℝ := (N : ℝ) + 1
  have hN_int : ∫ x, (if |u x| < η ∨ M < |u x|
      then |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b) else 0) ∂μ < σ := by
    have h0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ by
      split_ifs
      · exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      · exact le_rfl)] at h0
  have hu_abs : Measurable fun x ↦ |u x| := continuous_abs.measurable.comp hu_meas
  have hS_tail : MeasurableSet {x : α | |u x| < η ∨ M < |u x|} :=
    (measurableSet_lt hu_abs measurable_const).union (measurableSet_lt measurable_const hu_abs)
  let w : α → ℝ := fun x ↦ if |u x| < η ∨ M < |u x| then |u x| else 0
  have hw_meas : AEStronglyMeasurable w μ :=
    (hu_abs.aestronglyMeasurable.indicator hS_tail).congr (.of_forall fun x ↦ by
      simp [w, indicator])
  have hseq_int : Integrable (fun x ↦ if |u x| < η ∨ M < |u x|
      then |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b) else 0) μ :=
    hintAB.mono'
      ((hintAB.aestronglyMeasurable.indicator hS_tail).congr
        (.of_forall fun x ↦ by simp [indicator]))
      (.of_forall fun x ↦ by
        have hnn : 0 ≤ |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b) :=
          add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        split_ifs
        · rw [Real.norm_of_nonneg hnn]
        · rw [norm_zero]; exact hnn)
  have hM : η ≤ M := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    dsimp [η, M]; linarith
  have hsub_S : {x : α | η ≤ |u x| ∧ |u x| ≤ M} ⊆ {x : α | η ≤ |u x|} := fun _ hx ↦ hx.1
  refine ⟨η, M, by positivity, hM, ?_, ?_,
    (measure_mono hsub_S).trans_lt (measure_ge_lt_top_of_memLp hpA_pos (by positivity)
      hu_meas huA)⟩
  · have hpow : ∀ x, |w x| ^ (r.toReal * a) ≤ (if |u x| < η ∨ M < |u x|
        then |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b) else 0) := fun x ↦ by
      dsimp [w]; split_ifs
      · rw [abs_of_nonneg (abs_nonneg _)]
        linarith [Real.rpow_nonneg (abs_nonneg (u x)) (r.toReal * b)]
      · rw [abs_zero, Real.zero_rpow hpA_pos.ne']
    have hw_int : Integrable (fun x ↦ |w x| ^ (r.toReal * a)) μ :=
      hseq_int.mono' (hw_meas.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpow x)
    exact eLpNorm_le_ofReal_of_integral_rpow_le hpA_pos hτ hw_meas hw_int
      ((integral_mono hw_int hseq_int hpow).trans (hN_int.le.trans (min_le_left _ _)))
  · have hpow : ∀ x, |w x| ^ (r.toReal * b) ≤ (if |u x| < η ∨ M < |u x|
        then |u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b) else 0) := fun x ↦ by
      dsimp [w]; split_ifs
      · rw [abs_of_nonneg (abs_nonneg _)]
        linarith [Real.rpow_nonneg (abs_nonneg (u x)) (r.toReal * a)]
      · rw [abs_zero, Real.zero_rpow hpB_pos.ne']
    have hw_int : Integrable (fun x ↦ |w x| ^ (r.toReal * b)) μ :=
      hseq_int.mono' (hw_meas.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpow x)
    exact eLpNorm_le_ofReal_of_integral_rpow_le hpB_pos hτ hw_meas hw_int
      ((integral_mono hw_int hseq_int hpow).trans (hN_int.le.trans (min_le_right _ _)))

end Helpers

/-! ### 2. `C¹` Nemytskii superposition calculus and Choquard energy functional -/

section NemytskiiCalculus

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise growth bound on a Nemytskii difference `|f (s + θ t) - f s|` for `θ ∈ [0, 1]`. -/
private lemma abs_f_add_mul_sub_le {f : ℝ → ℝ} {C a b : ℝ}
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (s t θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |f (s + θ * t) - f s| ≤
      C * ((2 ^ (a - 1) + 1) * |s| ^ (a - 1) + 2 ^ (a - 1) * |t| ^ (a - 1) +
        (2 ^ (b - 1) + 1) * |s| ^ (b - 1) + 2 ^ (b - 1) * |t| ^ (b - 1)) := by
  have hθt : |θ * t| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hθ0]; exact mul_le_of_le_one_left (abs_nonneg t) hθ1
  have hsum : |s + θ * t| ≤ |s| + |t| := (abs_add_le s (θ * t)).trans (add_le_add_right hθt _)
  have hpow_a : |s + θ * t| ^ (a - 1) ≤ 2 ^ (a - 1) * (|s| ^ (a - 1) + |t| ^ (a - 1)) :=
    (Real.rpow_le_rpow (abs_nonneg _) hsum (by linarith)).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg s) (abs_nonneg t) (by linarith))
  have hpow_b : |s + θ * t| ^ (b - 1) ≤ 2 ^ (b - 1) * (|s| ^ (b - 1) + |t| ^ (b - 1)) :=
    (Real.rpow_le_rpow (abs_nonneg _) hsum (by linarith)).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg s) (abs_nonneg t) (by linarith))
  calc |f (s + θ * t) - f s|
      ≤ |f (s + θ * t)| + |f s| := abs_sub _ _
    _ ≤ C * (|s + θ * t| ^ (a - 1) + |s + θ * t| ^ (b - 1)) +
          C * (|s| ^ (a - 1) + |s| ^ (b - 1)) := add_le_add (hbound _) (hbound _)
    _ ≤ C * (2 ^ (a - 1) * (|s| ^ (a - 1) + |t| ^ (a - 1)) +
            2 ^ (b - 1) * (|s| ^ (b - 1) + |t| ^ (b - 1))) +
          C * (|s| ^ (a - 1) + |s| ^ (b - 1)) := by gcongr
    _ = C * ((2 ^ (a - 1) + 1) * |s| ^ (a - 1) + 2 ^ (a - 1) * |t| ^ (a - 1) +
          (2 ^ (b - 1) + 1) * |s| ^ (b - 1) + 2 ^ (b - 1) * |t| ^ (b - 1)) := by ring

/-- Pointwise three-region estimate splitting `s` into `{|s| < η ∨ M < |s|}` and
`{η ≤ |s| ≤ M}`, and on the middle region splitting into `{|t| ≤ δ₀}` and `{|t| > δ₀}`. -/
private lemma pointwise_nemytskii_three_region {C a b η M ε₀ δ₀ s t y : ℝ}
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b) (hη : 0 < η) (hM : η ≤ M)
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 < δ₀)
    (hy : |y| ≤ C * ((2 ^ (a - 1) + 1) * |s| ^ (a - 1) + 2 ^ (a - 1) * |t| ^ (a - 1) +
        (2 ^ (b - 1) + 1) * |s| ^ (b - 1) + 2 ^ (b - 1) * |t| ^ (b - 1)))
    (hy_mid : η ≤ |s| → |s| ≤ M → |t| ≤ δ₀ → |y| ≤ ε₀) :
    let w : ℝ := if |s| < η ∨ M < |s| then |s| else 0
    let ind : ℝ := if η ≤ |s| ∧ |s| ≤ M then 1 else 0
    |y| ≤ ε₀ * ind +
      C * (2 ^ (a - 1) + 1) * w ^ (a - 1) + C * (2 ^ (b - 1) + 1) * w ^ (b - 1) +
      C * (2 ^ (a - 1) + (2 ^ (a - 1) + 1) * (M / δ₀) ^ (a - 1)) * |t| ^ (a - 1) +
      C * (2 ^ (b - 1) + (2 ^ (b - 1) + 1) * (M / δ₀) ^ (b - 1)) * |t| ^ (b - 1) := by
  intro w ind
  have hMpos : 0 < M := hη.trans_le hM
  have hwa : 0 ≤ w ^ (a - 1) := Real.rpow_nonneg (by dsimp [w]; split_ifs <;> positivity) _
  have hwb : 0 ≤ w ^ (b - 1) := Real.rpow_nonneg (by dsimp [w]; split_ifs <;> positivity) _
  have hind0 : 0 ≤ ind := by dsimp [ind]; split_ifs <;> norm_num
  by_cases htail : |s| < η ∨ M < |s|
  · have hw_eq : w = |s| := by dsimp [w]; exact ite_eq_left_iff.mpr fun h ↦ (h htail).elim
    have h1 : 0 ≤ ε₀ * ind := mul_nonneg hε₀ hind0
    have h2 : 0 ≤ C * ((2 ^ (a - 1) + 1) * (M / δ₀) ^ (a - 1)) * |t| ^ (a - 1) := by positivity
    have h3 : 0 ≤ C * ((2 ^ (b - 1) + 1) * (M / δ₀) ^ (b - 1)) * |t| ^ (b - 1) := by positivity
    rw [hw_eq]; linarith
  · push Not at htail
    have hind_eq : ind = 1 := by dsimp [ind]; exact ite_eq_left_iff.mpr fun h ↦ (h htail).elim
    by_cases ht : |t| ≤ δ₀
    · have hmid := hy_mid htail.1 htail.2 ht
      rw [hind_eq, mul_one]
      have h1 : 0 ≤ C * (2 ^ (a - 1) + 1) * w ^ (a - 1) := by positivity
      have h2 : 0 ≤ C * (2 ^ (b - 1) + 1) * w ^ (b - 1) := by positivity
      have h3 : 0 ≤ C * (2 ^ (a - 1) + (2 ^ (a - 1) + 1) * (M / δ₀) ^ (a - 1)) *
          |t| ^ (a - 1) := by positivity
      have h4 : 0 ≤ C * (2 ^ (b - 1) + (2 ^ (b - 1) + 1) * (M / δ₀) ^ (b - 1)) *
          |t| ^ (b - 1) := by positivity
      linarith
    · push Not at ht
      have hs_le : |s| ≤ (M / δ₀) * |t| := by
        have hdiv : 1 ≤ |t| / δ₀ := (one_le_div hδ₀).mpr ht.le
        calc |s| ≤ M := htail.2
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (|t| / δ₀) := mul_le_mul_of_nonneg_left hdiv hMpos.le
          _ = (M / δ₀) * |t| := by ring
      have hsa : |s| ^ (a - 1) ≤ (M / δ₀) ^ (a - 1) * |t| ^ (a - 1) :=
        (Real.rpow_le_rpow (abs_nonneg _) hs_le (by linarith)).trans_eq
          (Real.mul_rpow (div_nonneg hMpos.le hδ₀.le) (abs_nonneg t))
      have hsb : |s| ^ (b - 1) ≤ (M / δ₀) ^ (b - 1) * |t| ^ (b - 1) :=
        (Real.rpow_le_rpow (abs_nonneg _) hs_le (by linarith)).trans_eq
          (Real.mul_rpow (div_nonneg hMpos.le hδ₀.le) (abs_nonneg t))
      have h0 : 0 ≤ ε₀ * ind + C * (2 ^ (a - 1) + 1) * w ^ (a - 1) +
          C * (2 ^ (b - 1) + 1) * w ^ (b - 1) := by positivity
      have hstep : (2 ^ (a - 1) + 1) * |s| ^ (a - 1) + 2 ^ (a - 1) * |t| ^ (a - 1) +
            (2 ^ (b - 1) + 1) * |s| ^ (b - 1) + 2 ^ (b - 1) * |t| ^ (b - 1) ≤
          (2 ^ (a - 1) + 1) * ((M / δ₀) ^ (a - 1) * |t| ^ (a - 1)) +
            2 ^ (a - 1) * |t| ^ (a - 1) +
          (2 ^ (b - 1) + 1) * ((M / δ₀) ^ (b - 1) * |t| ^ (b - 1)) +
            2 ^ (b - 1) * |t| ^ (b - 1) := by gcongr
      have hmul := mul_le_mul_of_nonneg_left hstep hC
      linarith

/-- Indicator-Hölder bound: `eLpNorm (1_S * |v|) r μ ≤ (μ S) ^ ((a - 1) / (r a)) * ‖v‖_{r a}`. -/
private lemma eLpNorm_indicator_one_mul_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {a : ℝ} (ha : 1 < a) {S : Set α} (hS : MeasurableSet S)
    {v : α → ℝ} (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x * |v x|) r μ ≤
      (μ S) ^ ((a - 1) / (r.toReal * a)) * eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hapos : 0 < a := by linarith
  set p₁ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * a / (a - 1))
  set p₂ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * a)
  have htriple : ENNReal.HolderTriple p₁ p₂ r := by
    refine ⟨?_⟩
    have hp₁_pos : 0 < r.toReal * a / (a - 1) := by positivity
    have hp₂_pos : 0 < r.toReal * a := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_inv_of_pos hp₂_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hp₂_pos.le)]
    conv_rhs => rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_inv_of_pos hrpos]
    congr 1; field_simp [hrpos.ne', hapos.ne', ha1.ne']; ring
  have hv_abs : AEStronglyMeasurable (fun x ↦ |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hv.norm
  have hind_meas : AEStronglyMeasurable (S.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    (aestronglyMeasurable_const (b := (1 : ℝ))).indicator hS
  have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := p₁) (q := p₂) (r := r)
    (· * ·) (1 : ℝ≥0) (by fun_prop) hind_meas hv_abs
    (.of_forall fun x ↦ by simp [norm_mul])
  have hp₁_ne0 : p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hind_norm : eLpNorm (S.indicator (fun _ : α ↦ (1 : ℝ))) p₁ μ =
      (μ S) ^ ((a - 1) / (r.toReal * a)) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet hp₁_ne0 ENNReal.ofReal_ne_top,
      eNorm_one, one_mul]
    congr 1; rw [ENNReal.toReal_ofReal (by positivity), one_div, inv_div]
  have hnorm_v : eLpNorm (fun x ↦ |v x|) p₂ μ = eLpNorm v p₂ μ :=
    eLpNorm_congr_eNorm_ae hv_abs hv (.of_forall fun _ ↦ by simp)
  simpa only [ENNReal.coe_one, one_mul, hind_norm, hnorm_v] using hhold

/-- Single-term `L^r` bound for `K * (|w| ^ (q - 1) * |v|)` when `‖w‖_{rq}` is small. -/
private lemma eLpNorm_const_mul_abs_rpow_sub_one_mul_le
    {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ∞) {q K K' ε τ : ℝ}
    (hq : 1 < q) (hK : 0 ≤ K) (hKK' : K ≤ K') (hK' : 0 < K') (hε : 0 < ε) (hτ : 0 < τ)
    (hτ_le : τ ≤ (ε / (4 * K')) ^ (1 / (q - 1)))
    {w v : α → ℝ} (hw : AEStronglyMeasurable w μ) (hv : AEStronglyMeasurable v μ)
    (hw_le : eLpNorm w (ENNReal.ofReal (r.toReal * q)) μ ≤ ENNReal.ofReal τ) :
    eLpNorm (fun x ↦ K * (|w x| ^ (q - 1) * |v x|)) r μ ≤
      ENNReal.ofReal (ε / 4) * eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ := by
  have hv_abs : AEStronglyMeasurable (fun x ↦ |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hv.norm
  have hnorm_v : eLpNorm (fun x ↦ |v x|) (ENNReal.ofReal (r.toReal * q)) μ =
      eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ :=
    eLpNorm_congr_eNorm_ae hv_abs hv (.of_forall fun _ ↦ by simp)
  have hτq : τ ^ (q - 1) ≤ ε / (4 * K') := by
    calc τ ^ (q - 1) ≤ ((ε / (4 * K')) ^ (1 / (q - 1))) ^ (q - 1) :=
          Real.rpow_le_rpow hτ.le hτ_le (by linarith)
      _ = ε / (4 * K') := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  rw [show (fun x ↦ K * (|w x| ^ (q - 1) * |v x|)) =
    K • (fun x ↦ |w x| ^ (q - 1) * |v x|) from rfl,
    eLpNorm_const_smul, Real.eNorm_of_nonneg hK]
  calc ENNReal.ofReal K * eLpNorm (fun x ↦ |w x| ^ (q - 1) * |v x|) r μ
      ≤ ENNReal.ofReal K * (eLpNorm w (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1) *
          eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ) := by
        gcongr
        simpa only [hnorm_v] using eLpNorm_abs_rpow_sub_one_mul_le hr₀ hr_top hq hw hv_abs
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal τ ^ (q - 1) *
          eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ) := by gcongr
    _ = ENNReal.ofReal (K * τ ^ (q - 1)) * eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hτ.le (by linarith), ← mul_assoc,
          ← ENNReal.ofReal_mul hK]
    _ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ := by
        gcongr
        calc K * τ ^ (q - 1) ≤ K' * (ε / (4 * K')) :=
              mul_le_mul hKK' hτq (Real.rpow_nonneg hτ.le _) hK'.le
          _ = ε / 4 := by field_simp [hK'.ne']

/-- Master three-region `L^r` smallness estimate for both Fréchet differentiability and continuity
of the derivative of the Nemytskii operator `u ↦ F ∘ u`. -/
private lemma exists_delta_eLpNorm_nemytskii_diff_le
    {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    {u : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h g v : α → ℝ),
        AEStronglyMeasurable h μ → AEStronglyMeasurable g μ → AEStronglyMeasurable v μ →
        (∀ x, |g x| ≤ C * ((2 ^ (a - 1) + 1) * |u x| ^ (a - 1) + 2 ^ (a - 1) * |h x| ^ (a - 1) +
            (2 ^ (b - 1) + 1) * |u x| ^ (b - 1) + 2 ^ (b - 1) * |h x| ^ (b - 1))) →
        (∀ (x : α) (ε' δ' : ℝ),
          (∀ s₁ s₂, s₁ ∈ Icc (-(|u x| + |h x|)) (|u x| + |h x|) →
            s₂ ∈ Icc (-(|u x| + |h x|)) (|u x| + |h x|) →
            |s₁ - s₂| ≤ δ' → |f s₁ - f s₂| ≤ ε') →
          |h x| ≤ δ' → |g x| ≤ ε') →
        eLpNorm h (ENNReal.ofReal (r.toReal * a)) μ ≤ ENNReal.ofReal δ →
        eLpNorm h (ENNReal.ofReal (r.toReal * b)) μ ≤ ENNReal.ofReal δ →
        eLpNorm (fun x ↦ g x * v x) r μ ≤
          ENNReal.ofReal ε *
            (eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ +
              eLpNorm v (ENNReal.ofReal (r.toReal * b)) μ) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  set pA : ℝ≥0∞ := ENNReal.ofReal (r.toReal * a)
  set pB : ℝ≥0∞ := ENNReal.ofReal (r.toReal * b)
  let u₀ : α → ℝ := huA.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := huA.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu₀_abs : Measurable fun x ↦ |u₀ x| := continuous_abs.measurable.comp hu₀_meas
  have hu₀_ae : u =ᵐ[μ] u₀ := huA.aestronglyMeasurable.ae_eq_mk
  set Ca1 : ℝ := C * (2 ^ (a - 1) + 1)
  set Cb1 : ℝ := C * (2 ^ (b - 1) + 1)
  set Ka : ℝ := Ca1 + 1; set Kb : ℝ := Cb1 + 1
  set τ : ℝ := min ((ε / (4 * Ka)) ^ (1 / (a - 1))) ((ε / (4 * Kb)) ^ (1 / (b - 1)))
  have hτ : 0 < τ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨η, M, hη, hM, htailA, htailB, hS_fin⟩ :=
    exists_tail_cutoffs hr1 hr_top ha hb hu₀_meas (huA.ae_eq hu₀_ae) (huB.ae_eq hu₀_ae) hτ
  set S : Set α := {x : α | η ≤ |u₀ x| ∧ |u₀ x| ≤ M}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const hu₀_abs).inter (measurableSet_le hu₀_abs measurable_const)
  set mS : ℝ := ((μ S) ^ ((a - 1) / (r.toReal * a))).toReal + 1
  set ε₀ : ℝ := ε / (4 * mS)
  have huc := (isCompact_Icc (a := -(M + 1)) (b := M + 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, huc_δ₁⟩ := huc ε₀ (by positivity)
  set δ₀ : ℝ := min (δ₁ / 2) 1
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) zero_lt_one
  have hδ₀_lt : δ₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hMpos : 0 < M := hη.trans_le hM
  set Ca2 : ℝ := C * (2 ^ (a - 1) + (2 ^ (a - 1) + 1) * (M / δ₀) ^ (a - 1))
  set Cb2 : ℝ := C * (2 ^ (b - 1) + (2 ^ (b - 1) + 1) * (M / δ₀) ^ (b - 1))
  set La : ℝ := Ca2 + 1; set Lb : ℝ := Cb2 + 1
  set δ : ℝ := min ((ε / (4 * La)) ^ (1 / (a - 1))) ((ε / (4 * Lb)) ^ (1 / (b - 1)))
  have hδ : 0 < δ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ, hδ, fun h g v hh hg hv hg_grow hg_uc hhA hhB ↦ ?_⟩
  let w : α → ℝ := fun x ↦ if |u₀ x| < η ∨ M < |u₀ x| then |u₀ x| else 0
  let ind : α → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have htail_set : MeasurableSet {x : α | |u₀ x| < η ∨ M < |u₀ x|} :=
    (measurableSet_lt hu₀_abs measurable_const).union (measurableSet_lt measurable_const hu₀_abs)
  have hw_meas : AEStronglyMeasurable w μ :=
    (hu₀_abs.aestronglyMeasurable.indicator htail_set).congr (.of_forall fun x ↦ by
      simp [w, indicator])
  let t0 : α → ℝ := fun x ↦ ε₀ * (ind x * |v x|)
  let t1 : α → ℝ := fun x ↦ Ca1 * (|w x| ^ (a - 1) * |v x|)
  let t2 : α → ℝ := fun x ↦ Cb1 * (|w x| ^ (b - 1) * |v x|)
  let t3 : α → ℝ := fun x ↦ Ca2 * (|h x| ^ (a - 1) * |v x|)
  let t4 : α → ℝ := fun x ↦ Cb2 * (|h x| ^ (b - 1) * |v x|)
  have hdom_ae : ∀ᵐ x ∂μ, ‖g x * v x‖ ≤ (t0 x + t1 x + t2 x) + (t3 x + t4 x) := by
    filter_upwards [hu₀_ae] with x hxu
    rw [Real.norm_eq_abs, abs_mul]
    have hgrow_x : |g x| ≤ C * ((2 ^ (a - 1) + 1) * |u₀ x| ^ (a - 1) +
        2 ^ (a - 1) * |h x| ^ (a - 1) + (2 ^ (b - 1) + 1) * |u₀ x| ^ (b - 1) +
        2 ^ (b - 1) * |h x| ^ (b - 1)) := by simpa only [hxu] using hg_grow x
    have hmid_x : η ≤ |u₀ x| → |u₀ x| ≤ M → |h x| ≤ δ₀ → |g x| ≤ ε₀ := fun _ h2 h3 ↦ by
      refine hg_uc x ε₀ δ₀ (fun s₁ s₂ hs₁ hs₂ hdist ↦ ?_) h3
      have hbd : |u x| + |h x| ≤ M + 1 := by rw [hxu]; linarith [min_le_right (δ₁ / 2) (1 : ℝ)]
      have hdist' := huc_δ₁ s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
        (by rw [Real.dist_eq]; exact hdist.trans_lt hδ₀_lt)
      rw [Real.dist_eq] at hdist'
      exact hdist'.le
    have hpt := pointwise_nemytskii_three_region hC ha hb hη hM (by positivity) hδ₀ hgrow_x hmid_x
    have hind_eq : (if η ≤ |u₀ x| ∧ |u₀ x| ≤ M then (1 : ℝ) else 0) = ind x := by
      simp [ind, S, indicator]
    have hw_abs : |w x| = w x := abs_of_nonneg (by dsimp [w]; split_ifs <;> positivity)
    rw [hind_eq] at hpt
    have hmul := mul_le_mul_of_nonneg_right hpt (abs_nonneg (v x))
    dsimp only [t0, t1, t2, t3, t4, Ca1, Cb1, Ca2, Cb2]
    rw [hw_abs]; linarith
  have htri : eLpNorm (fun x ↦ g x * v x) r μ ≤
      eLpNorm t0 r μ + eLpNorm t1 r μ + eLpNorm t2 r μ + eLpNorm t3 r μ + eLpNorm t4 r μ := by
    have h01 := eLpNorm_mono_ae_real (p := r) (hg.mul hv) hdom_ae
    have h12 : eLpNorm ((t0 + t1 + t2) + (t3 + t4)) r μ ≤
        eLpNorm (t0 + t1 + t2) r μ + eLpNorm (t3 + t4) r μ := eLpNorm_add_le hr1
    have h23 : eLpNorm (t0 + t1 + t2) r μ ≤ eLpNorm (t0 + t1) r μ + eLpNorm t2 r μ :=
      eLpNorm_add_le hr1
    have h34 : eLpNorm (t0 + t1) r μ ≤ eLpNorm t0 r μ + eLpNorm t1 r μ := eLpNorm_add_le hr1
    have h45 : eLpNorm (t3 + t4) r μ ≤ eLpNorm t3 r μ + eLpNorm t4 r μ := eLpNorm_add_le hr1
    calc eLpNorm (fun x ↦ g x * v x) r μ
        ≤ eLpNorm ((t0 + t1 + t2) + (t3 + t4)) r μ := h01
      _ ≤ eLpNorm (t0 + t1 + t2) r μ + eLpNorm (t3 + t4) r μ := h12
      _ ≤ (eLpNorm (t0 + t1) r μ + eLpNorm t2 r μ) + (eLpNorm t3 r μ + eLpNorm t4 r μ) :=
          add_le_add h23 h45
      _ ≤ ((eLpNorm t0 r μ + eLpNorm t1 r μ) + eLpNorm t2 r μ) +
            (eLpNorm t3 r μ + eLpNorm t4 r μ) := by gcongr
      _ = eLpNorm t0 r μ + eLpNorm t1 r μ + eLpNorm t2 r μ + eLpNorm t3 r μ + eLpNorm t4 r μ := by
          ring
  have hb0 : eLpNorm t0 r μ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pA μ := by
    rw [show t0 = ε₀ • (fun x ↦ ind x * |v x|) from rfl,
      eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
    have hpow_le : (μ S) ^ ((a - 1) / (r.toReal * a)) ≤ ENNReal.ofReal mS := by
      rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_fin.ne)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [mS]; linarith)
    calc ENNReal.ofReal ε₀ * eLpNorm (fun x ↦ ind x * |v x|) r μ
        ≤ ENNReal.ofReal ε₀ * ((μ S) ^ ((a - 1) / (r.toReal * a)) * eLpNorm v pA μ) := by
          gcongr; exact eLpNorm_indicator_one_mul_le hr1 hr_top ha hS_meas hv
      _ ≤ ENNReal.ofReal ε₀ * (ENNReal.ofReal mS * eLpNorm v pA μ) := by gcongr
      _ = ENNReal.ofReal (ε₀ * mS) * eLpNorm v pA μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (ε / 4) * eLpNorm v pA μ := by
          congr 2; dsimp [ε₀]; field_simp [(by positivity : 0 < mS).ne']
  have hb1 : eLpNorm t1 r μ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pA μ :=
    eLpNorm_const_mul_abs_rpow_sub_one_mul_le hr₀ hr_top ha (by positivity)
      (by dsimp [Ka]; linarith) (by positivity) hε hτ (min_le_left _ _) hw_meas hv htailA
  have hb2 : eLpNorm t2 r μ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pB μ :=
    eLpNorm_const_mul_abs_rpow_sub_one_mul_le hr₀ hr_top hb (by positivity)
      (by dsimp [Kb]; linarith) (by positivity) hε hτ (min_le_right _ _) hw_meas hv htailB
  have hb3 : eLpNorm t3 r μ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pA μ :=
    eLpNorm_const_mul_abs_rpow_sub_one_mul_le hr₀ hr_top ha (by positivity)
      (by dsimp [La]; linarith) (by positivity) hε hδ (min_le_left _ _) hh hv hhA
  have hb4 : eLpNorm t4 r μ ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pB μ :=
    eLpNorm_const_mul_abs_rpow_sub_one_mul_le hr₀ hr_top hb (by positivity)
      (by dsimp [Lb]; linarith) (by positivity) hε hδ (min_le_right _ _) hh hv hhB
  have h3q : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≤
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2q : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm (fun x ↦ g x * v x) r μ
      ≤ ENNReal.ofReal (ε / 4) * eLpNorm v pA μ + ENNReal.ofReal (ε / 4) * eLpNorm v pA μ +
        ENNReal.ofReal (ε / 4) * eLpNorm v pB μ + ENNReal.ofReal (ε / 4) * eLpNorm v pA μ +
        ENNReal.ofReal (ε / 4) * eLpNorm v pB μ :=
        htri.trans (add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4)
    _ = (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) *
          eLpNorm v pA μ +
        (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) * eLpNorm v pB μ := by ring
    _ ≤ ENNReal.ofReal ε * eLpNorm v pA μ + ENNReal.ofReal ε * eLpNorm v pB μ := by gcongr
    _ = ENNReal.ofReal ε * (eLpNorm v pA μ + eLpNorm v pB μ) := by ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section NemytskiiOperators

variable {f : ℝ → ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {C a b : ℝ}
  [Fact (1 ≤ ENNReal.ofReal (r.toReal * a))] [Fact (1 ≤ ENNReal.ofReal (r.toReal * b))]

/-- The Nemytskii superposition operator `u ↦ F ∘ (ιA u)` into `Lp ℝ r μ`, for a real normed
space `X` equipped with bounded linear embeddings `ιA : X →L[ℝ] Lp ℝ (r * a) μ` and
`ιB : X →L[ℝ] Lp ℝ (r * b) μ` agreeing `μ`-almost everywhere. -/
def nemytskiiPrimitive (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    (u : X) : Lp ℝ r μ :=
  (memLp_primitiveFromZero_comp hf (Fact.out : 1 ≤ r) hr_top hC ha hb hbound
    (Lp.memLp (ιA u)) ((Lp.memLp (ιB u)).ae_eq (hι u).symm)).toLp
    (fun x ↦ primitiveFromZero f ((ιA u : α → ℝ) x))

/-- Almost-everywhere evaluation formula for `nemytskiiPrimitive`. -/
theorem nemytskiiPrimitive_coeFn (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    (u : X) :
    (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u : α → ℝ) =ᵐ[μ]
      fun x ↦ primitiveFromZero f ((ιA u : α → ℝ) x) :=
  MemLp.coeFn_toLp _

/-- The candidate Fréchet derivative `v ↦ (f ∘ (ιA u)) * (ιA v)` of `nemytskiiPrimitive` at `u`,
bundled as a continuous linear map `X →L[ℝ] Lp ℝ r μ`. -/
def nemytskiiDeriv (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    (u : X) : X →L[ℝ] Lp ℝ r μ :=
  let mem (v : X) : MemLp (fun x ↦ f ((ιA u : α → ℝ) x) * (ιA v : α → ℝ) x) r μ :=
    memLp_mul_comp hf (Fact.out : 1 ≤ r) hr_top hC ha hb hbound
      (Lp.memLp (ιA u)) ((Lp.memLp (ιB u)).ae_eq (hι u).symm)
      (Lp.memLp (ιA v)) ((Lp.memLp (ιB v)).ae_eq (hι v).symm)
  LinearMap.mkContinuous
    { toFun := fun v ↦ (mem v).toLp (fun x ↦ f ((ιA u : α → ℝ) x) * (ιA v : α → ℝ) x)
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [(mem (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((mem v₁).toLp _) ((mem v₂).toLp _),
          (mem v₁).coeFn_toLp, (mem v₂).coeFn_toLp,
          map_add ιA v₁ v₂ ▸ Lp.coeFn_add (ιA v₁) (ιA v₂)] with x hx1 hx2 hx3 hx4 hx5
        simp only [Pi.add_apply] at hx2 hx5 ⊢
        rw [hx1, hx2, hx3, hx4, hx5, mul_add]
      map_smul' := fun c v ↦ by
        apply Lp.ext
        filter_upwards [(mem (c • v)).coeFn_toLp, Lp.coeFn_smul c ((mem v).toLp _),
          (mem v).coeFn_toLp, map_smul ιA c v ▸ Lp.coeFn_smul c (ιA v)] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx2 hx4 ⊢
        rw [hx1, hx2, hx3, hx4]; ring }
    (C * (‖ιA u‖ ^ (a - 1) * ‖ιA‖ + ‖ιB u‖ ^ (b - 1) * ‖ιB‖))
    (fun v ↦ by
      change ‖(mem v).toLp (fun x ↦ f ((ιA u : α → ℝ) x) * (ιA v : α → ℝ) x)‖ ≤ _
      rw [Lp.norm_def, eLpNorm_congr_ae (mem v).coeFn_toLp]
      have hle := eLpNorm_mul_comp_le hf (Fact.out : 1 ≤ r) hr_top hC ha hb hbound
        (Lp.aestronglyMeasurable (ιA u)) (Lp.aestronglyMeasurable (ιA v))
      rw [eLpNorm_congr_ae (p := ENNReal.ofReal (r.toReal * b)) (hι u),
        eLpNorm_congr_ae (p := ENNReal.ofReal (r.toReal * b)) (hι v)] at hle
      have hfinA : eLpNorm (ιA u : α → ℝ) (ENNReal.ofReal (r.toReal * a)) μ ^ (a - 1) *
          eLpNorm (ιA v : α → ℝ) (ENNReal.ofReal (r.toReal * a)) μ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top _))
          (Lp.eLpNorm_ne_top _)
      have hfinB : eLpNorm (ιB u : α → ℝ) (ENNReal.ofReal (r.toReal * b)) μ ^ (b - 1) *
          eLpNorm (ιB v : α → ℝ) (ENNReal.ofReal (r.toReal * b)) μ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top _))
          (Lp.eLpNorm_ne_top _)
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfinA, hfinB⟩)) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_add hfinA hfinB,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def] at hreal
      calc (eLpNorm (fun x ↦ f ((ιA u : α → ℝ) x) * (ιA v : α → ℝ) x) r μ).toReal
          ≤ C * (‖ιA u‖ ^ (a - 1) * ‖ιA v‖ + ‖ιB u‖ ^ (b - 1) * ‖ιB v‖) := hreal
        _ ≤ C * (‖ιA u‖ ^ (a - 1) * (‖ιA‖ * ‖v‖) + ‖ιB u‖ ^ (b - 1) * (‖ιB‖ * ‖v‖)) := by
            gcongr; exacts [ιA.le_opNorm v, ιB.le_opNorm v]
        _ = C * (‖ιA u‖ ^ (a - 1) * ‖ιA‖ + ‖ιB u‖ ^ (b - 1) * ‖ιB‖) * ‖v‖ := by ring)

/-- Almost-everywhere evaluation formula for `nemytskiiDeriv`. -/
theorem nemytskiiDeriv_coeFn (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    (u v : X) :
    (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u v : α → ℝ) =ᵐ[μ]
      fun x ↦ f ((ιA u : α → ℝ) x) * (ιA v : α → ℝ) x :=
  (memLp_mul_comp hf (Fact.out : 1 ≤ r) hr_top hC ha hb hbound
    (Lp.memLp (ιA u)) ((Lp.memLp (ιB u)).ae_eq (hι u).symm)
    (Lp.memLp (ιA v)) ((Lp.memLp (ιB v)).ae_eq (hι v).symm)).coeFn_toLp

omit [Fact (1 ≤ r)] in
private lemma eLpNorm_le_ofReal_of_opNorm_le
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    {δ : ℝ} {h : X} (hh : ‖h‖ ≤ δ / (‖ιA‖ + ‖ιB‖ + 1)) :
    eLpNorm (ιA h : α → ℝ) (ENNReal.ofReal (r.toReal * a)) μ ≤ ENNReal.ofReal δ ∧
      eLpNorm (ιA h : α → ℝ) (ENNReal.ofReal (r.toReal * b)) μ ≤ ENNReal.ofReal δ := by
  set M_op : ℝ := ‖ιA‖ + ‖ιB‖ + 1
  have hM : 0 < M_op := by positivity
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (ιA h))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Lp.norm_def]
    calc ‖ιA h‖ ≤ ‖ιA‖ * ‖h‖ := ιA.le_opNorm h
      _ ≤ M_op * (δ / M_op) :=
          mul_le_mul (by dsimp [M_op]; linarith [norm_nonneg ιB]) hh (norm_nonneg h) hM.le
      _ = δ := mul_div_cancel₀ δ hM.ne'
  · rw [eLpNorm_congr_ae (hι h), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (ιB h))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Lp.norm_def]
    calc ‖ιB h‖ ≤ ‖ιB‖ * ‖h‖ := ιB.le_opNorm h
      _ ≤ M_op * (δ / M_op) :=
          mul_le_mul (by dsimp [M_op]; linarith [norm_nonneg ιA]) hh (norm_nonneg h) hM.le
      _ = δ := mul_div_cancel₀ δ hM.ne'

omit [Fact (1 ≤ r)] in
private lemma toReal_eLpNorm_mul_le_of_opNorm
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    {ε : ℝ} (hε : 0 < ε) {g : α → ℝ} (v : X)
    (hest : eLpNorm (fun x ↦ g x * (ιA v : α → ℝ) x) r μ ≤
      ENNReal.ofReal (ε / (‖ιA‖ + ‖ιB‖ + 1)) *
        (eLpNorm (ιA v : α → ℝ) (ENNReal.ofReal (r.toReal * a)) μ +
          eLpNorm (ιA v : α → ℝ) (ENNReal.ofReal (r.toReal * b)) μ)) :
    (eLpNorm (fun x ↦ g x * (ιA v : α → ℝ) x) r μ).toReal ≤ ε * ‖v‖ := by
  set M_op : ℝ := ‖ιA‖ + ‖ιB‖ + 1
  have hM : 0 < M_op := by positivity
  have hfinB : eLpNorm (ιA v : α → ℝ) (ENNReal.ofReal (r.toReal * b)) μ ≠ ∞ := by
    rw [eLpNorm_congr_ae (hι v)]; exact Lp.eLpNorm_ne_top (ιB v)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨Lp.eLpNorm_ne_top (ιA v), hfinB⟩)) hest
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (Lp.eLpNorm_ne_top (ιA v)) hfinB,
    eLpNorm_congr_ae (p := ENNReal.ofReal (r.toReal * b)) (hι v),
    ← Lp.norm_def, ← Lp.norm_def] at hreal
  calc (eLpNorm (fun x ↦ g x * (ιA v : α → ℝ) x) r μ).toReal
      ≤ (ε / M_op) * (‖ιA v‖ + ‖ιB v‖) := hreal
    _ ≤ (ε / M_op) * (‖ιA‖ * ‖v‖ + ‖ιB‖ * ‖v‖) := by
        gcongr; exacts [ιA.le_opNorm v, ιB.le_opNorm v]
    _ = (ε / M_op) * ((‖ιA‖ + ‖ιB‖) * ‖v‖) := by ring
    _ ≤ (ε / M_op) * (M_op * ‖v‖) := by gcongr; dsimp [M_op]; linarith
    _ = ε * ‖v‖ := by field_simp [hM.ne']

/-- **Fréchet differentiability of the Nemytskii superposition map** `nemytskiiPrimitive` at every
`u : X` for arbitrary continuous `f` satisfying the two-exponent growth bound. -/
theorem hasFDerivAt_nemytskiiPrimitive (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ))
    (u : X) :
    HasFDerivAt (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι)
      (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set M_op : ℝ := ‖ιA‖ + ‖ιB‖ + 1
  have hM_pos : 0 < M_op := by positivity
  obtain ⟨δ, hδ, hdiff⟩ := exists_delta_eLpNorm_nemytskii_diff_le hf (Fact.out : 1 ≤ r) hr_top
    hC ha hb (Lp.memLp (ιA u)) ((Lp.memLp (ιB u)).ae_eq (hι u).symm) (div_pos hε hM_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : X) (div_pos hδ hM_pos)] with h hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  let g : α → ℝ := fun x ↦
    ∫ θ in (0 : ℝ)..1, (f ((ιA u : α → ℝ) x + θ * (ιA h : α → ℝ) x) - f ((ιA u : α → ℝ) x))
  have hg_meas : AEStronglyMeasurable g μ := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        ∫ θ in (0 : ℝ)..1, (f (p.1 + θ * p.2) - f p.1) := by
      rw [continuous_iff_continuousAt]
      intro p₀
      have hcomp : IsCompact (closedBall p₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
        (isCompact_closedBall p₀ 1).prod isCompact_Icc
      have hcont_q : Continuous fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1 + q.2 * q.1.2) - f q.1.1 :=
        (hf.comp ((continuous_fst.comp continuous_fst).add
          (continuous_snd.mul (continuous_snd.comp continuous_fst)))).sub
          (hf.comp (continuous_fst.comp continuous_fst))
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_q.continuousOn
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B)
        (.of_forall fun p ↦ ((hf.comp (continuous_const.add
          (continuous_id.mul continuous_const))).sub continuous_const).aestronglyMeasurable)
        ?_ intervalIntegrable_const (.of_forall fun θ _ ↦
          ((hf.comp (continuous_fst.add (continuous_const.mul continuous_snd))).sub
            (hf.comp continuous_fst)).continuousAt)
      filter_upwards [closedBall_mem_nhds p₀ zero_lt_one] with p hp
      refine .of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      exact hB (p, θ) ⟨hp, hθ.1.le, hθ.2⟩
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (ιA u)).prodMk (Lp.aestronglyMeasurable (ιA h)))
  have hrem_ae :
      ((nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι (u + h) -
        nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u -
        nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u h : Lp ℝ r μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ g x * (ιA h : α → ℝ) x := by
    filter_upwards [Lp.coeFn_sub
        (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι (u + h) -
          nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u)
        (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u h),
      Lp.coeFn_sub (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι (u + h))
        (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u),
      nemytskiiPrimitive_coeFn hf hr_top hC ha hb hbound ιA ιB hι (u + h),
      nemytskiiPrimitive_coeFn hf hr_top hC ha hb hbound ιA ιB hι u,
      nemytskiiDeriv_coeFn hf hr_top hC ha hb hbound ιA ιB hι u h,
      map_add ιA u h ▸ Lp.coeFn_add (ιA u) (ιA h)] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h6 ⊢
    rw [h1, h2, h3, h4, h5, h6, primitiveFromZero_sub_eq_integral hf]
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ f ((ιA u : α → ℝ) x + θ * (ιA h : α → ℝ) x)) volume 0 1 :=
      (hf.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hsub_int : g x =
        (∫ θ in (0 : ℝ)..1, f ((ιA u : α → ℝ) x + θ * (ιA h : α → ℝ) x)) -
          f ((ιA u : α → ℝ) x) := by
      dsimp [g]
      rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub_int]; ring
  have hg_grow : ∀ x, |g x| ≤ C * ((2 ^ (a - 1) + 1) * |(ιA u : α → ℝ) x| ^ (a - 1) +
      2 ^ (a - 1) * |(ιA h : α → ℝ) x| ^ (a - 1) +
      (2 ^ (b - 1) + 1) * |(ιA u : α → ℝ) x| ^ (b - 1) +
      2 ^ (b - 1) * |(ιA h : α → ℝ) x| ^ (b - 1)) := fun x ↦ by
    simpa [g, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun θ : ℝ ↦ f ((ιA u : α → ℝ) x + θ * (ιA h : α → ℝ) x) - f ((ιA u : α → ℝ) x))
      (fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs]
        exact abs_f_add_mul_sub_le hC ha hb hbound _ _ θ hθ.1.le hθ.2)
  have hg_uc : ∀ (x : α) (ε' δ' : ℝ),
      (∀ s₁ s₂, s₁ ∈ Icc (-(|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|))
          (|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|) →
        s₂ ∈ Icc (-(|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|))
          (|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|) →
        |s₁ - s₂| ≤ δ' → |f s₁ - f s₂| ≤ ε') →
      |(ιA h : α → ℝ) x| ≤ δ' → |g x| ≤ ε' := fun x ε' δ' hmod hle_δ ↦ by
    simpa [g, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun θ : ℝ ↦ f ((ιA u : α → ℝ) x + θ * (ιA h : α → ℝ) x) - f ((ιA u : α → ℝ) x))
      (C := ε') (fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs]
        have hθh : |θ * (ιA h : α → ℝ) x| ≤ |(ιA h : α → ℝ) x| := by
          rw [abs_mul, abs_of_nonneg hθ.1.le]; exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
        exact hmod _ _ (abs_le.mp ((abs_add_le _ _).trans (add_le_add_right hθh _)))
          (abs_le.mp (le_add_of_nonneg_right (abs_nonneg _)))
          (by rw [add_sub_cancel_left]; exact hθh.trans hle_δ))
  obtain ⟨hhA_le, hhB_le⟩ := eLpNorm_le_ofReal_of_opNorm_le ιA ιB hι hh_ball.le
  rw [Lp.norm_def, eLpNorm_congr_ae hrem_ae]
  exact toReal_eLpNorm_mul_le_of_opNorm ιA ιB hι hε h
    (hdiff (ιA h) g (ιA h) (Lp.aestronglyMeasurable (ιA h)) hg_meas
      (Lp.aestronglyMeasurable (ιA h)) hg_grow hg_uc hhA_le hhB_le)

/-- Continuity of the Fréchet derivative `nemytskiiDeriv` in `u : X`. -/
private theorem continuous_nemytskiiDeriv (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ)) :
    Continuous (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set M_op : ℝ := ‖ιA‖ + ‖ιB‖ + 1
  have hM_pos : 0 < M_op := by positivity
  obtain ⟨δ, hδ, hdiff⟩ := exists_delta_eLpNorm_nemytskii_diff_le hf (Fact.out : 1 ≤ r) hr_top
    hC ha hb (Lp.memLp (ιA u)) ((Lp.memLp (ιB u)).ae_eq (hι u).symm)
    (div_pos (half_pos hε) hM_pos)
  refine ⟨δ / M_op, div_pos hδ hM_pos, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  set h : X := w - u
  have hw_ae : (ιA w : α → ℝ) =ᵐ[μ] fun x ↦ (ιA u : α → ℝ) x + (ιA h : α → ℝ) x := by
    have heq : ιA w = ιA u + ιA h := by rw [← map_add]; congr 1; simp [h]
    rw [heq]; exact Lp.coeFn_add (ιA u) (ιA h)
  let g₀ : α → ℝ := fun x ↦
    f ((ιA u : α → ℝ) x + (ιA h : α → ℝ) x) - f ((ιA u : α → ℝ) x)
  have hg₀_ae : (fun x ↦ f ((ιA w : α → ℝ) x) - f ((ιA u : α → ℝ) x)) =ᵐ[μ] g₀ :=
    hw_ae.mono fun x hx ↦ by dsimp [g₀]; rw [hx]
  have hg₀_meas : AEStronglyMeasurable g₀ μ :=
    ((hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ιA w))).sub
      (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (ιA u)))).congr hg₀_ae
  have hg₀_grow : ∀ x, |g₀ x| ≤ C * ((2 ^ (a - 1) + 1) * |(ιA u : α → ℝ) x| ^ (a - 1) +
      2 ^ (a - 1) * |(ιA h : α → ℝ) x| ^ (a - 1) +
      (2 ^ (b - 1) + 1) * |(ιA u : α → ℝ) x| ^ (b - 1) +
      2 ^ (b - 1) * |(ιA h : α → ℝ) x| ^ (b - 1)) := fun x ↦ by
    simpa only [g₀, one_mul] using
      abs_f_add_mul_sub_le hC ha hb hbound ((ιA u : α → ℝ) x) ((ιA h : α → ℝ) x) 1 zero_le_one
        le_rfl
  have hg₀_uc : ∀ (x : α) (ε' δ' : ℝ),
      (∀ s₁ s₂, s₁ ∈ Icc (-(|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|))
          (|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|) →
        s₂ ∈ Icc (-(|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|))
          (|(ιA u : α → ℝ) x| + |(ιA h : α → ℝ) x|) →
        |s₁ - s₂| ≤ δ' → |f s₁ - f s₂| ≤ ε') →
      |(ιA h : α → ℝ) x| ≤ δ' → |g₀ x| ≤ ε' := fun x ε' δ' hmod hle_δ ↦
    hmod _ _ (abs_le.mp (abs_add_le _ _))
      (abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))) (by rwa [add_sub_cancel_left])
  obtain ⟨hhA_le, hhB_le⟩ := eLpNorm_le_ofReal_of_opNorm_le ιA ιB hι hw.le
  have hop_le : ‖nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι w -
      nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_
    rw [sub_apply, Lp.norm_def]
    have hsub_ae :
        ((nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι w v -
          nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u v : Lp ℝ r μ) : α → ℝ) =ᵐ[μ]
        fun x ↦ g₀ x * (ιA v : α → ℝ) x := by
      filter_upwards [Lp.coeFn_sub
          (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι w v)
          (nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι u v),
        nemytskiiDeriv_coeFn hf hr_top hC ha hb hbound ιA ιB hι w v,
        nemytskiiDeriv_coeFn hf hr_top hC ha hb hbound ιA ιB hι u v, hg₀_ae] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3, ← sub_mul]
      exact congrArg (· * (ιA v : α → ℝ) x) h4
    rw [eLpNorm_congr_ae hsub_ae]
    exact toReal_eLpNorm_mul_le_of_opNorm ιA ιB hι (half_pos hε) v
      (hdiff (ιA h) g₀ (ιA v) (Lp.aestronglyMeasurable (ιA h)) hg₀_meas
        (Lp.aestronglyMeasurable (ιA v)) hg₀_grow hg₀_uc hhA_le hhB_le)
  linarith

/-- Continuity of the Nemytskii superposition map `nemytskiiPrimitive`. -/
theorem continuous_nemytskiiPrimitive (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ)) :
    Continuous (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasFDerivAt_nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u).continuousAt

/-- **`C¹` regularity of the Nemytskii superposition map** `nemytskiiPrimitive` from `X` to
`Lp ℝ r μ`, requiring only continuity and two-exponent growth of `f`. -/
theorem contDiff_nemytskiiPrimitive (hf : Continuous f) (hr_top : r ≠ ∞)
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal (r.toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : α → ℝ) =ᵐ[μ] (ιB u : α → ℝ)) :
    ContDiff ℝ 1 (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦
    (hasFDerivAt_nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι) =
      nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι := by
    ext u v
    rw [(hasFDerivAt_nemytskiiPrimitive hf hr_top hC ha hb hbound ιA ιB hι u).fderiv]
  rw [hfeq]
  exact continuous_nemytskiiDeriv hf hr_top hC ha hb hbound ιA ιB hι

end NemytskiiOperators

section ChoquardEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {α : ℝ} [Fact (1 ≤ hlsExp E α)] {f : ℝ → ℝ} {C a b : ℝ}
  [Fact (1 ≤ ENNReal.ofReal ((hlsExp E α).toReal * a))]
  [Fact (1 ≤ ENNReal.ofReal ((hlsExp E α).toReal * b))]

/-- The nonlocal Choquard energy functional
`Ψ(u) = (1 / 2) * choquardPairing μ α (F ∘ u) (F ∘ u)` on a real normed space `X` equipped with
continuous embeddings into `L^{r a}` and `L^{r b}` (`r = hlsExp E α`). -/
def choquardEnergy (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) (u : X) : ℝ :=
  choquardQuad E μ hα₀ hαN
    (nemytskiiPrimitive hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)

/-- Unfolded formula for `choquardEnergy`. -/
theorem choquardEnergy_def (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) (u : X) :
    choquardEnergy hα₀ hαN hf hC ha hb hbound ιA ιB hι u =
      choquardQuad E μ hα₀ hαN
        (nemytskiiPrimitive hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u) := by
  rfl

/-- Explicit integral formula for `choquardEnergy` via `choquardPairing`. -/
theorem choquardEnergy_eq_pairing (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) (u : X) :
    choquardEnergy hα₀ hαN hf hC ha hb hbound ιA ιB hι u =
      (1 / 2 : ℝ) * choquardPairing μ α
        (fun x ↦ primitiveFromZero f ((ιA u : E → ℝ) x))
        (fun x ↦ primitiveFromZero f ((ιA u : E → ℝ) x)) := by
  rw [choquardEnergy_def, choquardQuad_def, choquardBilinCLM_apply]
  congr 1
  exact choquardPairing_congr_ae
    (nemytskiiPrimitive_coeFn hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)
    (nemytskiiPrimitive_coeFn hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)

@[simp]
theorem choquardEnergy_zero (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) :
    choquardEnergy hα₀ hαN hf hC ha hb hbound ιA ιB hι 0 = 0 := by
  rw [choquardEnergy_eq_pairing]
  have hzero : (fun x ↦ primitiveFromZero f ((ιA 0 : E → ℝ) x)) =ᵐ[μ] (0 : E → ℝ) := by
    have h0 : (ιA 0 : E → ℝ) =ᵐ[μ] (0 : E → ℝ) := by
      rw [map_zero]; exact Lp.coeFn_zero ℝ _ μ
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, primitiveFromZero_zero]
  rw [choquardPairing_congr_ae hzero hzero, choquardPairing_zero_left, mul_zero]

/-- **Fréchet derivative of the nonlocal Choquard energy**: at every `u : X`, `choquardEnergy` has
Fréchet derivative `v ↦ choquardPairing μ α (F ∘ u) ((f ∘ u) * v)`. -/
theorem hasFDerivAt_choquardEnergy (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) (u : X) :
    HasFDerivAt (choquardEnergy hα₀ hαN hf hC ha hb hbound ιA ιB hι)
      ((choquardBilinCLM E μ hα₀ hαN
          (nemytskiiPrimitive hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)).comp
        (nemytskiiDeriv hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)) u :=
  (hasFDerivAt_choquardQuad E μ hα₀ hαN _).comp u
    (hasFDerivAt_nemytskiiPrimitive hf hlsExp_ne_top hC ha hb hbound ιA ιB hι u)

/-- **`C¹` smoothness of the nonlocal Choquard energy functional** `choquardEnergy`. -/
theorem contDiff_choquardEnergy (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hf : Continuous f) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    (ιA : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (ιB : X →L[ℝ] Lp ℝ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hι : ∀ u : X, (ιA u : E → ℝ) =ᵐ[μ] (ιB u : E → ℝ)) :
    ContDiff ℝ 1 (choquardEnergy hα₀ hαN hf hC ha hb hbound ιA ιB hι) :=
  ((contDiff_choquardQuad E μ hα₀ hαN).of_le le_top).comp
    (contDiff_nemytskiiPrimitive hf hlsExp_ne_top hC ha hb hbound ιA ιB hι)

end ChoquardEnergy

end NemytskiiCalculus

end TauCeti
