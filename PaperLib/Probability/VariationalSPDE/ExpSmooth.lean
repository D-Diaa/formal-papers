module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Causal Exponential Smoothing and Full-Measure Sequence Extraction

Provides the deterministic real and Bochner-analytic building blocks for the Krylov–Rozovskii
variational Itô formula (`VariationalIto.lean`):

1. Causal exponential smoothing `ProbabilityTheory.expSmooth` on `[0, T]`: factorization,
   continuity, 1D Fubini integral identities, `L^p` contraction, and `L^p` convergence as
   `λ → ∞`.
2. Pointwise full-measure sequence extraction
   `ProbabilityTheory.exists_seq_tendsto_mul_zero_of_integrableOn` for upgrading weak continuity
   plus a continuous energy identity to strong continuity in `H`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace ProbabilityTheory

/-! ### Causal exponential smoothing on `[0, T]` -/

section ExpSmooth

/-- Causal exponential smoothing `(expSmooth lam g)(t) = lam • ∫_0^t e^{-lam (t - s)} • g(s) ds`. -/
noncomputable def expSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  lam • ∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • g s

theorem expSmooth_eq_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (g : ℝ → E) (t : ℝ) :
    expSmooth lam g t =
      (lam * Real.exp (-lam * t)) • ∫ s in Icc (0 : ℝ) t, Real.exp (lam * s) • g s := by
  unfold expSmooth
  have hpt (s : ℝ) :
      Real.exp (-lam * (t - s)) • g s = Real.exp (-lam * t) • (Real.exp (lam * s) • g s) := by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  simp_rw [hpt, integral_smul, smul_smul]

theorem expSmooth_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (g : ℝ → E) : expSmooth lam g 0 = 0 := by
  simp [expSmooth, Icc_self]

theorem integral_exp_mul_Icc {lam a b : ℝ} (_hlam : 0 < lam) (hab : a ≤ b) :
    ∫ s in Icc a b, lam * Real.exp (-lam * (b - s)) = 1 - Real.exp (-lam * (b - a)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.exp (-lam * (b - x))) (lam * Real.exp (-lam * (b - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ -lam * (b - x)) lam s := by
      simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-lam)
    simpa [mul_comm] using h1.exp
  have hcont : ContinuousOn (fun s ↦ lam * Real.exp (-lam * (b - s))) (uIcc a b) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

theorem integral_exp_mul_right_Icc {lam a b : ℝ} (_hlam : 0 < lam) (hab : a ≤ b) :
    ∫ t in Icc a b, lam * Real.exp (-lam * (t - a)) = 1 - Real.exp (-lam * (b - a)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x ↦ -Real.exp (-lam * (x - a))) (lam * Real.exp (-lam * (t - a))) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ -lam * (x - a)) (-lam) t := by
      simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (-lam)
    simpa [mul_comm] using h1.exp.fun_neg
  have hcont : ContinuousOn (fun t ↦ lam * Real.exp (-lam * (t - a))) (uIcc a b) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp; ring

theorem expSmooth_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (c : E) :
    expSmooth lam (fun _ ↦ c) t = (1 - Real.exp (-lam * t)) • c := by
  unfold expSmooth
  rw [integral_smul_const, smul_smul, ← integral_const_mul]
  simpa [sub_zero] using congrArg (· • c) (integral_exp_mul_Icc hlam ht)

theorem integrableOn_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s ↦ Real.exp (lam * s) • g s) (Icc (0 : ℝ) T) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (Icc (0 : ℝ) T) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine (hg.norm.const_mul (max M 0)).mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (lam * s)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _)

theorem integrableOn_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) • g s) (Icc (0 : ℝ) t) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  refine (hg.mono_set hsub).norm.mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * (t - s))).aestronglyMeasurable.smul
      (hg.mono_set hsub).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : Real.exp (-lam * (t - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
  exact mul_le_of_le_one_left (norm_nonneg _) hle

theorem expSmooth_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {g₁ g₂ : ℝ → E} (hg₁ : IntegrableOn g₁ (Icc (0 : ℝ) T))
    (hg₂ : IntegrableOn g₂ (Icc (0 : ℝ) T)) :
    expSmooth lam (fun s ↦ g₁ s + g₂ s) t = expSmooth lam g₁ t + expSmooth lam g₂ t := by
  unfold expSmooth
  have h1 := integrableOn_exp_neg_smul hlam ht hg₁
  have h2 := integrableOn_exp_neg_smul hlam ht hg₂
  simp_rw [smul_add]
  rw [integral_add h1 h2, smul_add]

theorem expSmooth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {g₁ g₂ : ℝ → E} (hg₁ : IntegrableOn g₁ (Icc (0 : ℝ) T))
    (hg₂ : IntegrableOn g₂ (Icc (0 : ℝ) T)) :
    expSmooth lam (fun s ↦ g₁ s - g₂ s) t = expSmooth lam g₁ t - expSmooth lam g₂ t := by
  unfold expSmooth
  have h1 := integrableOn_exp_neg_smul hlam ht hg₁
  have h2 := integrableOn_exp_neg_smul hlam ht hg₂
  simp_rw [smul_sub]
  rw [integral_sub h1 h2, smul_sub]

theorem map_expSmooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    L (expSmooth lam g t) = expSmooth lam (fun s ↦ L (g s)) t := by
  unfold expSmooth
  rw [map_smul, ← L.integral_comp_comm (integrableOn_exp_neg_smul hlam ht hg)]
  simp only [map_smul]

theorem continuousOn_expSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (expSmooth lam g) (Icc (0 : ℝ) T) := by
  have heq : expSmooth lam g =
      fun t ↦ (lam * Real.exp (-lam * t)) • ∫ s in Icc (0 : ℝ) t, Real.exp (lam * s) • g s :=
    funext (expSmooth_eq_factor lam g)
  rw [heq]
  have hscal : ContinuousOn (fun t : ℝ ↦ lam * Real.exp (-lam * t)) (Icc (0 : ℝ) T) := by fun_prop
  have hint := integrableOn_exp_smul (lam := lam) hg
  have hint_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in Icc (0 : ℝ) t, Real.exp (lam * s) • g s)
      (Icc (0 : ℝ) T) := by
    have heq' : EqOn (fun t : ℝ ↦ ∫ s in Icc (0 : ℝ) t, Real.exp (lam * s) • g s)
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • g s) (Icc (0 : ℝ) T) := fun t ht ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine ContinuousOn.congr ?_ heq'
    by_cases hT : 0 ≤ T
    · have hi' : IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) • g s) (uIcc (0 : ℝ) T) := by
        rwa [uIcc_of_le hT]
      exact (intervalIntegral.continuousOn_primitive_interval hi').mono (by rw [uIcc_of_le hT])
    · intro x hx
      exfalso; linarith [hx.1, hx.2]
  exact hscal.smul hint_cont

/-- 1D Fubini identity for `expSmooth`:
`∫_0^t lam • (g s - expSmooth lam g s) ds = expSmooth lam g t`. -/
theorem integral_expSmooth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ∫ s in Icc (0 : ℝ) t, lam • (g s - expSmooth lam g s) = expSmooth lam g t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hg_t : IntegrableOn g (Icc (0 : ℝ) t) := hg.mono_set hsub
  have hexp_cont : ContinuousOn (expSmooth lam g) (Icc (0 : ℝ) t) :=
    (continuousOn_expSmooth hg).mono hsub
  have hexp_int : IntegrableOn (expSmooth lam g) (Icc (0 : ℝ) t) := hexp_cont.integrableOn_Icc
  let μt : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  have _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let K : ℝ × ℝ → E := fun p ↦
    if p.2 ≤ p.1 then (lam * Real.exp (-lam * (p.1 - p.2))) • g p.2 else 0
  have hK_int : Integrable K (μt.prod μt) := by
    have hK_asm : AEStronglyMeasurable K (μt.prod μt) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * (p.1 - p.2))) := by fun_prop
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (lam * Real.exp (-lam * (p.1 - p.2))) • g p.2) (μt.prod μt) :=
        hc.aestronglyMeasurable.smul (hg_t.aestronglyMeasurable.comp_snd)
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      exact (h1.indicator hset).congr (Eventually.of_forall fun p ↦ by
        by_cases h : p.2 ≤ p.1 <;> simp [K, Set.indicator, h])
    have hdom : Integrable (fun p : ℝ × ℝ ↦ lam * ‖g p.2‖) (μt.prod μt) :=
      (integrable_const lam).mul_prod hg_t.norm
    refine hdom.mono' hK_asm (Eventually.of_forall fun p ↦ ?_)
    dsimp only [K]
    split_ifs with h
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
      have hle : Real.exp (-lam * (p.1 - p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlam.le hle) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg hlam.le (norm_nonneg _)
  have hswap := integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int
  have hLHS : (∫ s, (∫ r, K (s, r) ∂μt) ∂μt) = ∫ s in Icc (0 : ℝ) t, expSmooth lam g s := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsub_s : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hs.2
    have h_eq : (∫ r, K (s, r) ∂μt) =
        ∫ r in Icc (0 : ℝ) s, (lam * Real.exp (-lam * (s - r))) • g r := by
      have hcongr : ∀ r ∈ Icc (0 : ℝ) t, K (s, r) =
          (Icc (0 : ℝ) s).indicator (fun r ↦ (lam * Real.exp (-lam * (s - r))) • g r) r := by
        intro r hr
        by_cases hle : r ≤ s
        · simp [K, hle, Set.indicator_of_mem (show r ∈ Icc (0 : ℝ) s from ⟨hr.1, hle⟩)]
        · simp [K, hle]
      dsimp only [μt]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_s]
    rw [h_eq]; unfold expSmooth; simp_rw [← smul_smul, integral_smul]
  have hRHS : (∫ r, (∫ s, K (s, r) ∂μt) ∂μt) =
      (∫ r in Icc (0 : ℝ) t, g r) - lam⁻¹ • expSmooth lam g t := by
    have hinner (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
        (∫ s, K (s, r) ∂μt) = (1 - Real.exp (-lam * (t - r))) • g r := by
      have hsub_r : Icc r t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hr.1
      have hcongr : ∀ s ∈ Icc (0 : ℝ) t, K (s, r) =
          (Icc r t).indicator (fun s ↦ (lam * Real.exp (-lam * (s - r))) • g r) s := by
        intro s hs
        by_cases hle : r ≤ s
        · simp [K, hle, Set.indicator_of_mem (show s ∈ Icc r t from ⟨hle, hs.2⟩)]
        · simp [K, hle]
      dsimp only [μt]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_r,
        integral_smul_const, integral_exp_mul_right_Icc hlam hr.2]
    have heq1 : (∫ r, (∫ s, K (s, r) ∂μt) ∂μt) =
        ∫ r in Icc (0 : ℝ) t, (g r - Real.exp (-lam * (t - r)) • g r) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      rw [hinner r hr, sub_smul, one_smul]
    rw [heq1, integral_sub hg_t (integrableOn_exp_neg_smul hlam ht hg)]
    unfold expSmooth
    rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hcomb : (∫ s in Icc (0 : ℝ) t, expSmooth lam g s) =
      (∫ r in Icc (0 : ℝ) t, g r) - lam⁻¹ • expSmooth lam g t := by
    rw [← hLHS, hswap, hRHS]
  rw [integral_smul, integral_sub hg_t hexp_int, hcomb, sub_sub_cancel, smul_smul,
    mul_inv_cancel₀ hlam.ne', one_smul]

/-- 1D Fubini identity for `expSmooth` applied to an indefinite integral `s ↦ ∫_0^s h r dr`. -/
theorem expSmooth_setIntegral_real {T lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (0 : ℝ) T)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Icc (0 : ℝ) T)) :
    expSmooth lam (fun s ↦ ∫ r in Icc (0 : ℝ) s, h r) t =
      (∫ r in Icc (0 : ℝ) t, h r) - ∫ r in Icc (0 : ℝ) t, Real.exp (-lam * (t - r)) * h r := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hh_t : IntegrableOn h (Icc (0 : ℝ) t) := hh.mono_set hsub
  let μt : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  have _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then (lam * Real.exp (-lam * (t - p.1))) * h p.2 else 0
  have hK_int : Integrable K (μt.prod μt) := by
    have hK_asm : AEStronglyMeasurable K (μt.prod μt) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * (t - p.1))) := by fun_prop
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (lam * Real.exp (-lam * (t - p.1))) * h p.2) (μt.prod μt) :=
        hc.aestronglyMeasurable.mul (hh_t.aestronglyMeasurable.comp_snd)
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      exact (h1.indicator hset).congr (Eventually.of_forall fun p ↦ by
        by_cases h : p.2 ≤ p.1 <;> simp [K, Set.indicator, h])
    have hdom : Integrable (fun p : ℝ × ℝ ↦ lam * ‖h p.2‖) (μt.prod μt) :=
      (integrable_const lam).mul_prod hh_t.norm
    have hae : ∀ᵐ p : ℝ × ℝ ∂μt.prod μt, p.1 ∈ Icc (0 : ℝ) t ∧ p.2 ∈ Icc (0 : ℝ) t := by
      dsimp only [μt]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    refine hdom.mono' hK_asm (hae.mono fun p hp ↦ ?_)
    dsimp only [K]
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le),
        ← Real.norm_eq_abs]
      have hexp : Real.exp (-lam * (t - p.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hp.1.2])
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlam.le hexp) (norm_nonneg (h p.2))
    · rw [norm_zero]; exact mul_nonneg hlam.le (norm_nonneg (h p.2))
  have hswap := integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int
  have hLHS : (∫ s, (∫ r, K (s, r) ∂μt) ∂μt) =
      expSmooth lam (fun s ↦ ∫ r in Icc (0 : ℝ) s, h r) t := by
    unfold expSmooth; rw [smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsub_s : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hs.2
    have hcongr : ∀ r ∈ Icc (0 : ℝ) t, K (s, r) =
        (Icc (0 : ℝ) s).indicator (fun r ↦ (lam * Real.exp (-lam * (t - s))) * h r) r := by
      intro r hr
      by_cases hle : r ≤ s
      · simp [K, hle, Set.indicator_of_mem (show r ∈ Icc (0 : ℝ) s from ⟨hr.1, hle⟩)]
      · simp [K, hle]
    dsimp only [μt]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_s,
      integral_const_mul, smul_eq_mul, mul_assoc]
  have hRHS : (∫ r, (∫ s, K (s, r) ∂μt) ∂μt) =
      (∫ r in Icc (0 : ℝ) t, h r) - ∫ r in Icc (0 : ℝ) t, Real.exp (-lam * (t - r)) * h r := by
    have hinner (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
        (∫ s, K (s, r) ∂μt) = (1 - Real.exp (-lam * (t - r))) * h r := by
      have hsub_r : Icc r t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hr.1
      have hcongr : ∀ s ∈ Icc (0 : ℝ) t, K (s, r) =
          (Icc r t).indicator (fun s ↦ (lam * Real.exp (-lam * (t - s))) * h r) s := by
        intro s hs
        by_cases hle : r ≤ s
        · simp [K, hle, Set.indicator_of_mem (show s ∈ Icc r t from ⟨hle, hs.2⟩)]
        · simp [K, hle]
      dsimp only [μt]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_r,
        integral_mul_const, integral_exp_mul_Icc hlam hr.2]
    have heq1 : (∫ r, (∫ s, K (s, r) ∂μt) ∂μt) =
        ∫ r in Icc (0 : ℝ) t, (h r - Real.exp (-lam * (t - r)) * h r) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      rw [hinner r hr]; ring
    have hexp_int : IntegrableOn (fun r ↦ Real.exp (-lam * (t - r)) * h r) (Icc (0 : ℝ) t) :=
      (integrableOn_exp_neg_smul hlam ht hh).congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
    rw [heq1, integral_sub hh_t hexp_int]
  rw [← hLHS, hswap, hRHS]

/-- Pointwise Jensen bound for causal exponential smoothing:
`‖expSmooth lam g t‖ ^ p ≤ ∫_0^t lam * exp(-lam (t - s)) * ‖g s‖ ^ p ds`. -/
theorem norm_expSmooth_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p lam t : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (ht : 0 ≤ t)
    {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) t))
    (hgp : IntegrableOn (fun s ↦ ‖g s‖ ^ p) (Icc (0 : ℝ) t)) :
    ‖expSmooth lam g t‖ ^ p ≤
      ∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * (t - s))) * ‖g s‖ ^ p := by
  let w : ℝ → ℝ := fun s ↦ lam * Real.exp (-lam * (t - s))
  have hw_pos (s : ℝ) : 0 < w s := mul_pos hlam (Real.exp_pos _)
  have hw_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : w s ≤ lam :=
    mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
  have hw_int : IntegrableOn w (Icc (0 : ℝ) t) :=
    (by fun_prop : Continuous w).continuousOn.integrableOn_Icc
  have hwg_int : IntegrableOn (fun s ↦ w s * ‖g s‖) (Icc (0 : ℝ) t) :=
    (hg.norm.const_mul lam).mono'
      ((by fun_prop : Continuous w).aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_pos s).le (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hw_le s hs) (norm_nonneg _))
  have hwgp_int : IntegrableOn (fun s ↦ w s * ‖g s‖ ^ p) (Icc (0 : ℝ) t) :=
    (hgp.const_mul lam).mono'
      ((by fun_prop : Continuous w).aestronglyMeasurable.mul hgp.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_pos s).le (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right (hw_le s hs) (Real.rpow_nonneg (norm_nonneg _) _))
  have hnorm_le : ‖expSmooth lam g t‖ ≤ ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ := by
    unfold expSmooth
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    calc lam * ‖∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • g s‖
        ≤ lam * ∫ s in Icc (0 : ℝ) t, ‖Real.exp (-lam * (t - s)) • g s‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hlam.le
      _ = ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simpa only [Real.rpow_one] using hnorm_le
  · have hp_pos : 0 < p := by linarith
    let q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
    let Ip : ℝ := ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ ^ p
    have hIp_nn : 0 ≤ Ip :=
      setIntegral_nonneg measurableSet_Icc fun s _ ↦
        mul_nonneg (hw_pos s).le (Real.rpow_nonneg (norm_nonneg _) _)
    have hJ_le : ∫ s in Icc (0 : ℝ) t, w s ≤ 1 := by
      rw [integral_exp_mul_Icc hlam ht]; linarith [Real.exp_pos (-lam * (t - 0))]
    rcases eq_or_lt_of_le hIp_nn with hIp0 | hIp_pos
    · have hae0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), w s * ‖g s‖ ^ p = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun s ↦ mul_nonneg (hw_pos s).le
            (Real.rpow_nonneg (norm_nonneg _) _)) hwgp_int).mp hIp0.symm
      have hg0 : ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ = 0 := by
        rw [integral_congr_ae (hae0.mono fun s hs ↦ ?_), integral_zero]
        have hnp : ‖g s‖ ^ p = 0 := (mul_eq_zero.mp hs).resolve_left (hw_pos s).ne'
        have hn0 : ‖g s‖ = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hnp
        simp [hn0]
      have h0 : ‖expSmooth lam g t‖ = 0 := le_antisymm (hnorm_le.trans_eq hg0) (norm_nonneg _)
      rw [h0, Real.zero_rpow hp_pos.ne']
      exact hIp_nn
    · let c : ℝ := Ip ^ (1 / p)
      have hc_pos : 0 < c := Real.rpow_pos_of_pos hIp_pos _
      have hcp : c ^ p = Ip := by
        dsimp only [c]
        rw [← Real.rpow_mul hIp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hdiv_le : (∫ s in Icc (0 : ℝ) t, w s * ‖g s‖) / c ≤ 1 := by
        rw [← integral_div]
        have hpt (s : ℝ) : w s * ‖g s‖ / c ≤
            (1 / (p * Ip)) * (w s * ‖g s‖ ^ p) + (1 / q) * w s := by
          have hy := Real.young_inequality_of_nonneg (div_nonneg (norm_nonneg (g s)) hc_pos.le)
            zero_le_one hconj
          rw [Real.one_rpow, Real.div_rpow (norm_nonneg _) hc_pos.le, hcp] at hy
          have hmul := mul_le_mul_of_nonneg_left hy (hw_pos s).le
          have hl : w s * (‖g s‖ / c) = w s * ‖g s‖ / c := by ring
          have hr : w s * (‖g s‖ ^ p / Ip / p + 1 / q) =
              (1 / (p * Ip)) * (w s * ‖g s‖ ^ p) + (1 / q) * w s := by ring
          linarith
        have hint_r : IntegrableOn
            (fun s ↦ (1 / (p * Ip)) * (w s * ‖g s‖ ^ p) + (1 / q) * w s) (Icc (0 : ℝ) t) :=
          (hwgp_int.const_mul _).fun_add (hw_int.const_mul _)
        calc ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ / c
            ≤ ∫ s in Icc (0 : ℝ) t, ((1 / (p * Ip)) * (w s * ‖g s‖ ^ p) + (1 / q) * w s) :=
                setIntegral_mono_on (hwg_int.div_const c) hint_r measurableSet_Icc fun s _ ↦ hpt s
          _ = (1 / (p * Ip)) * Ip + (1 / q) * (∫ s in Icc (0 : ℝ) t, w s) := by
                rw [integral_add (hwgp_int.const_mul _) (hw_int.const_mul _),
                  integral_const_mul, integral_const_mul]
          _ ≤ 1 / p + 1 / q := by
                have h1 : (1 / (p * Ip)) * Ip = 1 / p := by field_simp [hp_pos.ne', hIp_pos.ne']
                have h2 : (1 / q) * (∫ s in Icc (0 : ℝ) t, w s) ≤ 1 / q :=
                  mul_le_of_le_one_right (by positivity) hJ_le
                linarith
          _ = 1 := by
                have hinv := hconj.inv_add_inv_eq_one
                simpa only [one_div] using hinv
      have hint_le_c : ∫ s in Icc (0 : ℝ) t, w s * ‖g s‖ ≤ c :=
        (div_le_one hc_pos).mp hdiv_le
      calc ‖expSmooth lam g t‖ ^ p
          ≤ c ^ p := Real.rpow_le_rpow (norm_nonneg _) (hnorm_le.trans hint_le_c) hp_pos.le
        _ = Ip := hcp

/-- `L^p([0, T])` contraction of causal exponential smoothing for `1 ≤ p` and `0 < lam`. -/
theorem integral_norm_expSmooth_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T p lam : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p) (hlam : 0 < lam)
    {g : ℝ → E} (hg_asm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hgp : IntegrableOn (fun s ↦ ‖g s‖ ^ p) (Icc (0 : ℝ) T)) :
    IntegrableOn (fun t ↦ ‖expSmooth lam g t‖ ^ p) (Icc (0 : ℝ) T) ∧
      ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam g t‖ ^ p ≤ ∫ s in Icc (0 : ℝ) T, ‖g s‖ ^ p := by
  have _ := hT
  have hp_pos : 0 < p := by linarith
  have hg : IntegrableOn g (Icc (0 : ℝ) T) := by
    refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).fun_add hgp).mono'
      hg_asm (Eventually.of_forall fun s ↦ ?_)
    by_cases h1 : ‖g s‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (g s)) p]
    · have hgt : 1 ≤ ‖g s‖ := le_of_not_ge h1
      have hrp : ‖g s‖ ≤ ‖g s‖ ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le hgt hp
      linarith
  have hcont : ContinuousOn (fun t ↦ ‖expSmooth lam g t‖ ^ p) (Icc (0 : ℝ) T) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
      (continuousOn_expSmooth hg)
  have hint_lhs : IntegrableOn (fun t ↦ ‖expSmooth lam g t‖ ^ p) (Icc (0 : ℝ) T) :=
    hcont.integrableOn_Icc
  refine ⟨hint_lhs, ?_⟩
  let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have _ : IsFiniteMeasure μT := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let K : ℝ × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1 then (lam * Real.exp (-lam * (q.1 - q.2))) * ‖g q.2‖ ^ p else 0
  have hK_int : Integrable K (μT.prod μT) := by
    have hK_asm : AEStronglyMeasurable K (μT.prod μT) := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ lam * Real.exp (-lam * (q.1 - q.2))) := by fun_prop
      have h1 : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ (lam * Real.exp (-lam * (q.1 - q.2))) * ‖g q.2‖ ^ p) (μT.prod μT) :=
        hc.aestronglyMeasurable.mul (hgp.aestronglyMeasurable.comp_snd)
      have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
        measurableSet_le measurable_snd measurable_fst
      exact (h1.indicator hset).congr (Eventually.of_forall fun q ↦ by
        by_cases h : q.2 ≤ q.1 <;> simp [K, Set.indicator, h])
    have hdom : Integrable (fun q : ℝ × ℝ ↦ lam * ‖g q.2‖ ^ p) (μT.prod μT) :=
      (integrable_const lam).mul_prod hgp
    refine hdom.mono' hK_asm (Eventually.of_forall fun q ↦ ?_)
    dsimp only [K]
    split_ifs with hle
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)
        (Real.rpow_nonneg (norm_nonneg _) _))]
      have hexp : Real.exp (-lam * (q.1 - q.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlam.le hexp)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [norm_zero]; exact mul_nonneg hlam.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hswap := integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int
  have hLHS : ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam g t‖ ^ p ≤ ∫ t, (∫ s, K (t, s) ∂μT) ∂μT := by
    refine setIntegral_mono_on hint_lhs hK_int.integral_prod_left measurableSet_Icc fun t ht ↦ ?_
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hcongr : ∀ s ∈ Icc (0 : ℝ) T, K (t, s) =
        (Icc (0 : ℝ) t).indicator (fun s ↦ (lam * Real.exp (-lam * (t - s))) * ‖g s‖ ^ p) s := by
      intro s hs
      by_cases hle : s ≤ t
      · simp [K, hle, Set.indicator_of_mem (show s ∈ Icc (0 : ℝ) t from ⟨hs.1, hle⟩)]
      · simp [K, hle]
    dsimp only [μT]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
    exact norm_expSmooth_rpow_le hp hlam ht.1 (hg.mono_set hsub) (hgp.mono_set hsub)
  have hRHS : ∫ s, (∫ t, K (t, s) ∂μT) ∂μT ≤ ∫ s in Icc (0 : ℝ) T, ‖g s‖ ^ p := by
    refine setIntegral_mono_on hK_int.integral_prod_right hgp measurableSet_Icc fun s hs ↦ ?_
    have hsub : Icc s T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left hs.1
    have hcongr : ∀ t ∈ Icc (0 : ℝ) T, K (t, s) =
        (Icc s T).indicator (fun t ↦ (lam * Real.exp (-lam * (t - s))) * ‖g s‖ ^ p) t := by
      intro t ht
      by_cases hle : s ≤ t
      · simp [K, hle, Set.indicator_of_mem (show t ∈ Icc s T from ⟨hle, ht.2⟩)]
      · simp [K, hle]
    dsimp only [μT]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
      integral_mul_const, integral_exp_mul_right_Icc hlam hs.2]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
      (by linarith [Real.exp_pos (-lam * (T - s))])
  linarith [hLHS, hswap, hRHS]

/-- Pointwise convergence `expSmooth lam h t → h t` as `lam → ∞` for continuous `h` at `t > 0`. -/
theorem tendsto_expSmooth_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T t : ℝ} (ht_pos : 0 < t) (htT : t ≤ T)
    {h : ℝ → E} (hh : Continuous h) :
    Tendsto (fun lam : ℝ ↦ expSmooth lam h t) atTop (𝓝 (h t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := t)) (ε / 2)
    (by positivity)
  let δ' : ℝ := min (δ / 2) (t / 2)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_le_t : δ' ≤ t / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ / 2 := min_le_left _ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn (s := Icc (0 : ℝ) T))
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by dsimp only [M']; positivity
  have hbd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : ‖h s - h t‖ ≤ 2 * M' := by
    have h1 : ‖h s‖ ≤ M' :=
      (hM s ⟨hs.1, hs.2.trans htT⟩).trans (by dsimp only [M']; linarith [le_max_left M 0])
    have h2 : ‖h t‖ ≤ M' :=
      (hM t ⟨ht_pos.le, htT⟩).trans (by dsimp only [M']; linarith [le_max_left M 0])
    exact (norm_sub_le _ _).trans (by linarith)
  let L : ℝ := max 1 (Real.log (8 * M' / ε) / δ') + 1
  refine ⟨L, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by
    have : (1 : ℝ) ≤ max 1 (Real.log (8 * M' / ε) / δ') := le_max_left _ _
    linarith
  have hlam_gt : Real.log (8 * M' / ε) / δ' < lam := by
    have : Real.log (8 * M' / ε) / δ' ≤ max 1 (Real.log (8 * M' / ε) / δ') := le_max_right _ _
    linarith
  have hexp_small : Real.exp (-lam * δ') < ε / (8 * M') := by
    have h1 : Real.log (8 * M' / ε) < lam * δ' := (div_lt_iff₀ hδ'_pos).mp hlam_gt
    have h2 : Real.exp (Real.log (8 * M' / ε)) < Real.exp (lam * δ') := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    have h3 : (Real.exp (lam * δ'))⁻¹ < (8 * M' / ε)⁻¹ := inv_strictAnti₀ (by positivity) h2
    rw [← Real.exp_neg, inv_div] at h3
    simpa [neg_mul] using h3
  have hexp_t_small : Real.exp (-lam * t) ≤ Real.exp (-lam * δ') :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hdiff : expSmooth lam h t - h t =
      (lam • ∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • (h s - h t)) -
        Real.exp (-lam * t) • h t := by
    have hc := expSmooth_const hlam_pos ht_pos.le (h t)
    have hsub := expSmooth_sub hlam_pos (⟨ht_pos.le, htT⟩ : t ∈ Icc (0 : ℝ) T)
      hh.continuousOn.integrableOn_Icc (integrableOn_const (C := h t) (hs := measure_Icc_lt_top.ne))
    change expSmooth lam h t - h t =
      expSmooth lam (fun s ↦ h s - h t) t - Real.exp (-lam * t) • h t
    rw [hsub, hc, sub_smul, one_smul]
    abel
  rw [dist_eq_norm, hdiff]
  have hterm2 : ‖Real.exp (-lam * t) • h t‖ ≤ ε / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hht : ‖h t‖ ≤ M' :=
      (hM t ⟨ht_pos.le, htT⟩).trans (by dsimp only [M']; linarith [le_max_left M 0])
    calc Real.exp (-lam * t) * ‖h t‖
        ≤ (ε / (8 * M')) * M' :=
            mul_le_mul (hexp_t_small.trans hexp_small.le) hht (norm_nonneg _) (by positivity)
      _ = ε / 8 := by field_simp [hM'_pos.ne']
  have hterm1 : ‖lam • ∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • (h s - h t)‖ ≤
      ε / 4 + ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hI_le : lam * ‖∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • (h s - h t)‖ ≤
        ∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * (t - s))) * ‖h s - h t‖ := by
      calc lam * ‖∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • (h s - h t)‖
          ≤ lam * ∫ s in Icc (0 : ℝ) t, ‖Real.exp (-lam * (t - s)) • (h s - h t)‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hlam_pos.le
        _ = ∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * (t - s))) * ‖h s - h t‖ := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    refine hI_le.trans ?_
    let f : ℝ → ℝ := fun s ↦ (lam * Real.exp (-lam * (t - s))) * ‖h s - h t‖
    have hf_cont : Continuous f := by fun_prop
    have hsplit : (∫ s in Icc (0 : ℝ) t, f s) =
        (∫ s in Icc (0 : ℝ) (t - δ'), f s) + ∫ s in Icc (t - δ') t, f s := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht_pos.le,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have hpart1 : ∫ s in Icc (0 : ℝ) (t - δ'), f s ≤ ε / 4 := by
      have h1 : ∫ s in Icc (0 : ℝ) (t - δ'), f s ≤
          ∫ s in Icc (0 : ℝ) (t - δ'), (lam * Real.exp (-lam * (t - s))) * (2 * M') :=
        setIntegral_mono_on hf_cont.continuousOn.integrableOn_Icc
          (by fun_prop : Continuous fun s : ℝ ↦
            (lam * Real.exp (-lam * (t - s))) * (2 * M')).continuousOn.integrableOn_Icc
          measurableSet_Icc fun s hs ↦
            mul_le_mul_of_nonneg_left (hbd s ⟨hs.1, by linarith [hs.2]⟩)
              (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
      refine h1.trans ?_
      rw [integral_mul_const]
      have hint_exp : ∫ s in Icc (0 : ℝ) (t - δ'), lam * Real.exp (-lam * (t - s)) =
          Real.exp (-lam * δ') * ∫ s in Icc (0 : ℝ) (t - δ'),
            lam * Real.exp (-lam * ((t - δ') - s)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        have : -lam * (t - s) = (-lam * δ') + (-lam * ((t - δ') - s)) := by ring
        rw [this, Real.exp_add]; ring
      rw [hint_exp, integral_exp_mul_Icc hlam_pos (by linarith)]
      have hle1 : 1 - Real.exp (-lam * (t - δ' - 0)) ≤ 1 := by
        linarith [Real.exp_pos (-lam * (t - δ' - 0))]
      have hnonneg : 0 ≤ 1 - Real.exp (-lam * (t - δ' - 0)) := by
        have hle_exp : Real.exp (-lam * (t - δ' - 0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      calc Real.exp (-lam * δ') * (1 - Real.exp (-lam * (t - δ' - 0))) * (2 * M')
          ≤ Real.exp (-lam * δ') * 1 * (2 * M') := by gcongr
        _ ≤ (ε / (8 * M')) * 1 * (2 * M') := by gcongr
        _ = ε / 4 := by field_simp [hM'_pos.ne']; ring
    have hpart2 : ∫ s in Icc (t - δ') t, f s ≤ ε / 2 := by
      have h1 : ∫ s in Icc (t - δ') t, f s ≤
          ∫ s in Icc (t - δ') t, (lam * Real.exp (-lam * (t - s))) * (ε / 2) := by
        refine setIntegral_mono_on hf_cont.continuousOn.integrableOn_Icc
          (by fun_prop : Continuous fun s : ℝ ↦
            (lam * Real.exp (-lam * (t - s))) * (ε / 2)).continuousOn.integrableOn_Icc
          measurableSet_Icc fun s hs ↦ ?_
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          linarith [hs.1, hδ'_le_δ, hδ_pos]
        have hlt := hδ hdist
        rw [dist_eq_norm] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
      refine h1.trans ?_
      rw [integral_mul_const, integral_exp_mul_Icc hlam_pos (by linarith)]
      exact mul_le_of_le_one_left (by positivity)
        (by linarith [Real.exp_pos (-lam * (t - (t - δ')))])
    linarith
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- `L^p([0, T])` convergence `∫_0^T ‖expSmooth lam g t - g t‖ ^ p dt → 0` as `lam → ∞`
for any `g ∈ L^p([0, T]; E)` (`1 ≤ p`). -/
theorem tendsto_integral_norm_expSmooth_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T p : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p)
    {g : ℝ → E} (hg_asm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hgp : IntegrableOn (fun s ↦ ‖g s‖ ^ p) (Icc (0 : ℝ) T)) :
    Tendsto (fun lam : ℝ ↦ ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam g t - g t‖ ^ p)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hadd_rpow : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := fun {a b} ha hb ↦ by
    have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
    have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith [le_max_left a b, le_max_right a b]) hp_pos.le
    rw [Real.mul_rpow (by norm_num) hmax_nn] at h1
    have h2 : (max a b) ^ p ≤ a ^ p + b ^ p := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
      · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hg_mem : MemLp g (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) T)) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by positivity) ENNReal.ofReal_ne_top hg_asm).mpr ?_
    rw [ENNReal.toReal_ofReal hp_pos.le]
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hgp.2
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g s)) hp_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / (3 * (4 : ℝ) ^ p)) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδp : δ ^ p = ε / (3 * (4 : ℝ) ^ p) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  obtain ⟨h, _, hdist_lp, hh_cont, _⟩ :=
    hg_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hsub_int : IntegrableOn (fun s ↦ ‖g s - h s‖ ^ p) (Icc (0 : ℝ) T) := by
    have hhp_cont : Continuous (fun s ↦ ‖h s‖ ^ p) :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp hh_cont
    have hhp : IntegrableOn (fun s ↦ ‖h s‖ ^ p) (Icc (0 : ℝ) T) :=
      hhp_cont.continuousOn.integrableOn_Icc
    refine ((hgp.fun_add hhp).const_mul (2 ^ p)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (hg_asm.sub hh_cont.aestronglyMeasurable))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (hadd_rpow (norm_nonneg _) (norm_nonneg _)))
  have hsub_le : ∫ s in Icc (0 : ℝ) T, ‖g s - h s‖ ^ p ≤ δ ^ p := by
    have hlint : ∫⁻ s in Icc (0 : ℝ) T, ‖g s - h s‖ₑ ^ p ≤ ENNReal.ofReal (δ ^ p) := by
      have h1 := ENNReal.rpow_le_rpow hdist_lp hp_pos.le
      rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top
        (hg_asm.sub hh_cont.aestronglyMeasurable), ENNReal.toReal_ofReal hp_pos.le,
        ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_pos,
        ENNReal.ofReal_rpow_of_nonneg hδ_pos.le hp_pos.le] at h1
      simpa only [Pi.sub_apply] using h1
    have h2 : ∫ s in Icc (0 : ℝ) T, ‖g s - h s‖ ^ p =
        (∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (‖g s - h s‖ ^ p)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hsub_int.aestronglyMeasurable]
    rw [h2]
    have h3 : (∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (‖g s - h s‖ ^ p)) =
        ∫⁻ s in Icc (0 : ℝ) T, ‖g s - h s‖ₑ ^ p :=
      lintegral_congr fun s ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [h3]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hh_lim : Tendsto (fun lam : ℝ ↦ ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam h t - h t‖ ^ p)
      atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh_cont.continuousOn (s := Icc (0 : ℝ) T))
    let B : ℝ := (2 * max M 0) ^ p
    have hdom_lim : Tendsto (fun lam : ℝ ↦ ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam h t - h t‖ ^ p)
        atTop (𝓝 (∫ _ in Icc (0 : ℝ) T, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (Eventually.of_forall fun lam ↦
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
            ((continuousOn_expSmooth hh_cont.continuousOn.integrableOn_Icc).sub
              hh_cont.continuousOn)).aestronglyMeasurable measurableSet_Icc)
        (eventually_atTop.mpr ⟨1, fun lam hlam ↦ (ae_restrict_mem measurableSet_Icc).mono
          fun t ht ↦ ?_⟩)
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        ?_
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have h1 : ‖expSmooth lam h t‖ ≤ max M 0 := by
          have hlam_pos : 0 < lam := by linarith
          unfold expSmooth
          rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
          calc lam * ‖∫ s in Icc (0 : ℝ) t, Real.exp (-lam * (t - s)) • h s‖
              ≤ lam * ∫ s in Icc (0 : ℝ) t, ‖Real.exp (-lam * (t - s)) • h s‖ :=
                  mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hlam_pos.le
            _ = ∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * (t - s))) * ‖h s‖ := by
                  rw [← integral_const_mul]
                  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
                  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
            _ ≤ ∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * (t - s))) * max M 0 :=
                  setIntegral_mono_on
                    ((by fun_prop : Continuous fun s : ℝ ↦
                      (lam * Real.exp (-lam * (t - s))) * ‖h s‖).continuousOn.integrableOn_Icc)
                    ((by fun_prop : Continuous fun s : ℝ ↦
                      (lam * Real.exp (-lam * (t - s))) * max M 0).continuousOn.integrableOn_Icc)
                    measurableSet_Icc fun s hs ↦ mul_le_mul_of_nonneg_left
                      ((hM s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_left _ _))
                      (mul_nonneg hlam_pos.le (Real.exp_pos _).le)
            _ = (1 - Real.exp (-lam * (t - 0))) * max M 0 := by
                  rw [integral_mul_const, integral_exp_mul_Icc hlam_pos ht.1]
            _ ≤ max M 0 :=
                  mul_le_of_le_one_left (le_max_right _ _)
                    (by linarith [Real.exp_pos (-lam * (t - 0))])
        have h2 : ‖h t‖ ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
        exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) hp_pos.le
      · have hne0 : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0 : ℝ) T), t ≠ 0 := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
          filter_upwards [this] with t ht _
          exact ht
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with t ht ht0
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hpt := Filter.Tendsto.rpow_const
          (((tendsto_expSmooth_of_continuous ht_pos ht.2 hh_cont).sub_const (h t)).norm)
          (p := p) (Or.inr hp_pos.le)
        simpa [Real.zero_rpow hp_pos.ne'] using hpt
    simpa using hdom_lim
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hh_lim (ε / (3 * (2 : ℝ) ^ p)) (by positivity)
  refine ⟨max L 1, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right L 1).trans hlam)
  have hlam_L : L ≤ lam := (le_max_left L 1).trans hlam
  have hg_int : IntegrableOn g (Icc (0 : ℝ) T) := by
    refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).fun_add hgp).mono'
      hg_asm (Eventually.of_forall fun s ↦ ?_)
    by_cases h1 : ‖g s‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (g s)) p]
    · exact le_trans (by simpa using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hp)
        (by linarith)
  have hcontr := integral_norm_expSmooth_rpow_le (g := fun s ↦ g s - h s) hT hp hlam_pos
    (hg_asm.sub hh_cont.aestronglyMeasurable) hsub_int
  have hh_err_int : IntegrableOn (fun t ↦ ‖expSmooth lam h t - h t‖ ^ p) (Icc (0 : ℝ) T) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
      ((continuousOn_expSmooth hh_cont.continuousOn.integrableOn_Icc).sub
        hh_cont.continuousOn)).integrableOn_Icc
  have hg_err_int : IntegrableOn (fun t ↦ ‖expSmooth lam g t - g t‖ ^ p) (Icc (0 : ℝ) T) := by
    have he := (integral_norm_expSmooth_rpow_le hT hp hlam_pos hg_asm hgp).1
    refine ((he.fun_add hgp).const_mul (2 ^ p)).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (((continuousOn_expSmooth hg_int).aestronglyMeasurable measurableSet_Icc).sub hg_asm))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (hadd_rpow (norm_nonneg _) (norm_nonneg _)))
  have hsplit_pt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖expSmooth lam g t - g t‖ ^ p ≤
        (4 : ℝ) ^ p * ‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p +
        (4 : ℝ) ^ p * ‖g t - h t‖ ^ p +
        (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p := by
    have hlin : expSmooth lam g t - g t =
        (expSmooth lam (fun s ↦ g s - h s) t - (g t - h t)) + (expSmooth lam h t - h t) := by
      rw [expSmooth_sub hlam_pos ht hg_int hh_cont.continuousOn.integrableOn_Icc]; abel
    rw [hlin]
    have h1 := (Real.rpow_le_rpow (norm_nonneg _)
        (norm_add_le (expSmooth lam (fun s ↦ g s - h s) t - (g t - h t))
          (expSmooth lam h t - h t)) hp_pos.le).trans
      (hadd_rpow (norm_nonneg _) (norm_nonneg _))
    have h2 := (Real.rpow_le_rpow (norm_nonneg _)
        (norm_sub_le (expSmooth lam (fun s ↦ g s - h s) t) (g t - h t)) hp_pos.le).trans
      (hadd_rpow (norm_nonneg _) (norm_nonneg _))
    have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p)
    calc ‖expSmooth lam (fun s ↦ g s - h s) t - (g t - h t) + (expSmooth lam h t - h t)‖ ^ p
        ≤ (2 : ℝ) ^ p * ‖expSmooth lam (fun s ↦ g s - h s) t - (g t - h t)‖ ^ p +
            (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p := by linarith
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p +
            ‖g t - h t‖ ^ p)) + (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p := by linarith
      _ = (4 : ℝ) ^ p * ‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p +
            (4 : ℝ) ^ p * ‖g t - h t‖ ^ p + (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p := by
          rw [← mul_assoc, h4]; ring
  have hmaj : IntegrableOn (fun t ↦
      (4 : ℝ) ^ p * ‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p +
      (4 : ℝ) ^ p * ‖g t - h t‖ ^ p +
      (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p) (Icc (0 : ℝ) T) :=
    ((hcontr.1.const_mul _).fun_add (hsub_int.const_mul _)).fun_add (hh_err_int.const_mul _)
  have hdist_h : ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam h t - h t‖ ^ p < ε / (3 * (2 : ℝ) ^ p) := by
    have hlt := hL lam hlam_L
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)] at hlt
    exact hlt
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
  calc ∫ t in Icc (0 : ℝ) T, ‖expSmooth lam g t - g t‖ ^ p
      ≤ ∫ t in Icc (0 : ℝ) T,
          ((4 : ℝ) ^ p * ‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p +
          (4 : ℝ) ^ p * ‖g t - h t‖ ^ p +
          (2 : ℝ) ^ p * ‖expSmooth lam h t - h t‖ ^ p) :=
          setIntegral_mono_on hg_err_int hmaj measurableSet_Icc hsplit_pt
    _ = (4 : ℝ) ^ p * (∫ t in Icc (0 : ℝ) T, ‖expSmooth lam (fun s ↦ g s - h s) t‖ ^ p) +
          (4 : ℝ) ^ p * (∫ t in Icc (0 : ℝ) T, ‖g t - h t‖ ^ p) +
          (2 : ℝ) ^ p * (∫ t in Icc (0 : ℝ) T, ‖expSmooth lam h t - h t‖ ^ p) := by
          rw [integral_add ((hcontr.1.const_mul _).fun_add (hsub_int.const_mul _))
            (hh_err_int.const_mul _),
            integral_add (hcontr.1.const_mul _) (hsub_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ (4 : ℝ) ^ p * (δ ^ p) + (4 : ℝ) ^ p * (δ ^ p) +
          (2 : ℝ) ^ p * (∫ t in Icc (0 : ℝ) T, ‖expSmooth lam h t - h t‖ ^ p) := by
          gcongr; exact hcontr.2.trans hsub_le
    _ < (4 : ℝ) ^ p * (ε / (3 * (4 : ℝ) ^ p)) + (4 : ℝ) ^ p * (ε / (3 * (4 : ℝ) ^ p)) +
          (2 : ℝ) ^ p * (ε / (3 * (2 : ℝ) ^ p)) := by
          rw [hδp]; gcongr
    _ = ε := by
          have h4p : (4 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
          have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
          field_simp [h4p, h2p]; ring

end ExpSmooth

/-! ### Full-measure sequence extraction for strong continuity -/

section SequenceExtraction

/-- If `g ≥ 0` is integrable on `[0, T]` (`0 < T`) and `S ⊆ [0, T]` has full Lebesgue measure,
then for every `t₀ ∈ [0, T]` there is a sequence `t n ∈ S` converging to `t₀` with
`|t₀ - t n| * g (t n) → 0`. -/
theorem exists_seq_tendsto_mul_zero_of_integrableOn {T t₀ : ℝ} (hT : 0 < T)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) T) {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : IntegrableOn g (Icc (0 : ℝ) T)) {S : Set ℝ}
    (hS_sub : S ⊆ Icc (0 : ℝ) T) (hS_null : volume (Icc (0 : ℝ) T \ S) = 0) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ S) ∧ Tendsto t atTop (𝓝 t₀) ∧
      Tendsto (fun n ↦ |t₀ - t n| * g (t n)) atTop (𝓝 0) := by
  classical
  have _ := hS_sub
  have hstep : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ s ∈ S, |t₀ - s| ≤ δ ∧ |t₀ - s| * g s < ε := by
    intro ε δ hε hδ
    let I0 : ℝ := ∫ s in Icc (0 : ℝ) T, g s
    have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Icc fun s _ ↦ hg_nn s
    by_cases hlt : t₀ < T
    · let δ' : ℝ := min δ (T - t₀)
      have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
      by_contra hnone
      push Not at hnone
      let η : ℝ := δ' * Real.exp (-(1 + I0 / ε))
      have hη_pos : 0 < η := mul_pos hδ'_pos (Real.exp_pos _)
      have hη_lt : η < δ' := by
        have hexp : Real.exp (-(1 + I0 / ε)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [div_nonneg hI0_nn hε.le])
        dsimp only [η]; nlinarith
      have hsub : Ioc (t₀ + η) (t₀ + δ') ⊆ Icc (0 : ℝ) T := fun s hs ↦
        ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, min_le_right δ (T - t₀)]⟩
      have hlog : ∫ s in Ioc (t₀ + η) (t₀ + δ'), ε / (s - t₀) = ε * (1 + I0 / ε) := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ s ∈ uIcc (t₀ + η) (t₀ + δ'),
            HasDerivAt (fun x ↦ ε * Real.log (x - t₀)) (ε / (s - t₀)) s := by
          intro s hs
          rw [uIcc_of_le (by linarith)] at hs
          have hpos : s - t₀ ≠ 0 := by linarith [hs.1]
          simpa [div_eq_mul_inv] using
            ((hasDerivAt_id s).sub_const t₀).log hpos |>.const_mul ε
        have hcont : ContinuousOn (fun s ↦ ε / (s - t₀)) (uIcc (t₀ + η) (t₀ + δ')) := by
          rw [uIcc_of_le (by linarith)]
          exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
            fun s hs ↦ by linarith [hs.1]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        have h1 : t₀ + δ' - t₀ = δ' := by ring
        have h2 : t₀ + η - t₀ = δ' * Real.exp (-(1 + I0 / ε)) := by dsimp only [η]; ring
        rw [h1, h2, Real.log_mul hδ'_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hle_int : ∫ s in Ioc (t₀ + η) (t₀ + δ'), ε / (s - t₀) ≤ I0 := by
        have hint_l : IntegrableOn (fun s ↦ ε / (s - t₀)) (Ioc (t₀ + η) (t₀ + δ')) :=
          (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
            fun s (hs : s ∈ Icc (t₀ + η) (t₀ + δ')) ↦ by
              dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1]).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have hae_S : ∀ᵐ s ∂volume.restrict (Ioc (t₀ + η) (t₀ + δ')), s ∈ S := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hcompl : (Icc (0 : ℝ) T \ S)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact hS_null
          filter_upwards [hcompl] with s hs hmem
          by_contra hnot
          exact hs ⟨hsub hmem, hnot⟩
        calc ∫ s in Ioc (t₀ + η) (t₀ + δ'), ε / (s - t₀)
            ≤ ∫ s in Ioc (t₀ + η) (t₀ + δ'), g s := by
                refine setIntegral_mono_ae_restrict hint_l (hg_int.mono_set hsub) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_S] with s hs hsS
                have hdist : |t₀ - s| = s - t₀ := by rw [abs_of_nonpos (by linarith [hs.1])]; ring
                have hle_δ : |t₀ - s| ≤ δ := by
                  rw [hdist]; linarith [hs.2, min_le_left δ (T - t₀)]
                have hge := hnone s hsS hle_δ
                rw [hdist] at hge
                exact (div_le_iff₀ (by linarith [hs.1])).mpr (by linarith)
          _ ≤ I0 := setIntegral_mono_set hg_int (Eventually.of_forall hg_nn)
              (Eventually.of_forall hsub)
      have hcontra : ε + I0 ≤ I0 := by
        have : ε * (1 + I0 / ε) = ε + I0 := by field_simp [hε.ne']
        linarith
      linarith
    · have htT : t₀ = T := le_antisymm ht₀.2 (le_of_not_gt hlt)
      let δ' : ℝ := min δ T
      have hδ'_pos : 0 < δ' := lt_min hδ hT
      by_contra hnone
      push Not at hnone
      let η : ℝ := δ' * Real.exp (-(1 + I0 / ε))
      have hη_pos : 0 < η := mul_pos hδ'_pos (Real.exp_pos _)
      have hη_lt : η < δ' := by
        have hexp : Real.exp (-(1 + I0 / ε)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [div_nonneg hI0_nn hε.le])
        dsimp only [η]; nlinarith
      have hsub : Ioc (T - δ') (T - η) ⊆ Icc (0 : ℝ) T := fun s hs ↦
        ⟨by linarith [hs.1, min_le_right δ T], by linarith [hs.2]⟩
      have hlog : ∫ s in Ioc (T - δ') (T - η), ε / (T - s) = ε * (1 + I0 / ε) := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ s ∈ uIcc (T - δ') (T - η),
            HasDerivAt (fun x ↦ -ε * Real.log (T - x)) (ε / (T - s)) s := by
          intro s hs
          rw [uIcc_of_le (by linarith)] at hs
          have hpos : T - s ≠ 0 := by linarith [hs.2]
          have h1 : HasDerivAt (fun x ↦ T - x) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub T
          have h2 := (h1.log hpos).const_mul (-ε)
          convert h2 using 1; field_simp [hpos]
        have hcont : ContinuousOn (fun s ↦ ε / (T - s)) (uIcc (T - δ') (T - η)) := by
          rw [uIcc_of_le (by linarith)]
          exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ by linarith [hs.2]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        have h1 : T - (T - δ') = δ' := by ring
        have h2 : T - (T - η) = δ' * Real.exp (-(1 + I0 / ε)) := by dsimp only [η]; ring
        rw [h1, h2, Real.log_mul hδ'_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hle_int : ∫ s in Ioc (T - δ') (T - η), ε / (T - s) ≤ I0 := by
        have hint_l : IntegrableOn (fun s ↦ ε / (T - s)) (Ioc (T - δ') (T - η)) :=
          (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun s (hs : s ∈ Icc (T - δ') (T - η)) ↦ by
              dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have hae_S : ∀ᵐ s ∂volume.restrict (Ioc (T - δ') (T - η)), s ∈ S := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hcompl : (Icc (0 : ℝ) T \ S)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact hS_null
          filter_upwards [hcompl] with s hs hmem
          by_contra hnot
          exact hs ⟨hsub hmem, hnot⟩
        calc ∫ s in Ioc (T - δ') (T - η), ε / (T - s)
            ≤ ∫ s in Ioc (T - δ') (T - η), g s := by
                refine setIntegral_mono_ae_restrict hint_l (hg_int.mono_set hsub) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_S] with s hs hsS
                have hdist : |t₀ - s| = T - s := by
                  rw [htT, abs_of_nonneg (by linarith [hs.2])]
                have hle_δ : |t₀ - s| ≤ δ := by
                  rw [hdist]; linarith [hs.1, min_le_left δ T]
                have hge := hnone s hsS hle_δ
                rw [hdist] at hge
                exact (div_le_iff₀ (by linarith [hs.2])).mpr (by linarith)
          _ ≤ I0 := setIntegral_mono_set hg_int (Eventually.of_forall hg_nn)
              (Eventually.of_forall hsub)
      have hcontra : ε + I0 ≤ I0 := by
        have : ε * (1 + I0 / ε) = ε + I0 := by field_simp [hε.ne']
        linarith
      linarith
  choose t htS ht_dist ht_mul using fun n : ℕ ↦
    hstep ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) (by positivity) (by positivity)
  refine ⟨t, htS, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    refine (ht_dist n).trans_lt (lt_of_le_of_lt ?_ hN)
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  · refine squeeze_zero (fun n ↦ mul_nonneg (abs_nonneg _) (hg_nn (t n)))
      (fun n ↦ (ht_mul n).le) ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end SequenceExtraction

end ProbabilityTheory
