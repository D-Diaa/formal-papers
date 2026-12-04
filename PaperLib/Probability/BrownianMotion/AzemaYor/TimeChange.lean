module

public import PaperLib.Probability.BrownianMotion.AzemaYor.StoppingLaw

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Pareto.Scaling

/-!
# Azéma–Yor $L^p$ Moments, Time-Changed Martingale, and Sharp Doob Extremizers

This module builds on `PaperLib.Probability.BrownianMotion.AzemaYor.StoppingLaw` to derive
exact $L^p$ moments of the Azéma–Yor stopped Brownian motion, construct the finite-horizon
time-changed continuous martingale `azemaYorMartingale` attaining sharp Doob $L^p$ equality for
arbitrary `1 < p`, `0 < x₀ ≤ x₁`, and `0 < T`, and prove critical-threshold $L^p$ failure at
`α ≥ p / (p - 1)` together with concrete Wiener-space witnesses:

1. Exact $L^p$ integrability (`memLp_azemaYorTerminal`,
   `memLp_processRunningMax_azemaYorStoppingTime`) and closed-form moments and norms
   (`integral_rpow_azemaYorTerminal`, `eLpNorm_azemaYorTerminal`,
   `eLpNorm_processRunningMax_azemaYorStoppingTime`).
2. Time-changed `[0, T]` filtration and continuous positive martingale (`azemaYorTimeChange`,
   `timeChangedFiltration`, `azemaYorMartingale`, `martingale_azemaYorMartingale`,
   `memLp_azemaYorMartingale`, `sharp_doob_lp_eq_azemaYorMartingale`).
3. Unique parameter solvability (`existsUnique_azemaYor_alpha`), Wiener-space attainment of sharp
   Doob $L^p$ equality (`exists_continuous_pos_martingale_attaining_sharp_doob_lp`), critical
   failure (`not_memLp_azemaYorTerminal_of_le`, `not_memLp_azemaYorTerminal_critical`), and the
   concrete `gluedWienerProcess` witness (`exists_gluedWiener_azemaYor_witness`).

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_azemaYorTerminal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_rpow_azemaYorTerminal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_azemaYorTerminal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_processRunningMax_azemaYorStoppingTime`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_processRunningMax_azemaYorStoppingTime`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_azemaYorMartingale`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_azemaYorMartingale`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.sharp_doob_lp_eq_azemaYorMartingale`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.not_memLp_azemaYorTerminal_of_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.not_memLp_azemaYorTerminal_critical`.
* `ProbabilityTheory.azemaYorTimeChange`, `ProbabilityTheory.timeChangedFiltration`,
  `ProbabilityTheory.azemaYorMartingale`, `ProbabilityTheory.existsUnique_azemaYor_alpha`,
  `ProbabilityTheory.exists_continuous_pos_martingale_attaining_sharp_doob_lp`,
  `ProbabilityTheory.exists_gluedWiener_azemaYor_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

private lemma coe_untopA_eq {x : WithTop ℝ≥0} (hx : x ≠ ⊤) : (x.untopA : WithTop ℝ≥0) = x := by
  cases x with | top => exact False.elim (hx rfl) | coe _ => rfl

private lemma untopD_eq_untopA {x : WithTop ℝ≥0} (hx : x < ⊤) : x.untopD 0 = x.untopA := by
  cases x with | top => exact False.elim (hx.ne rfl) | coe _ => rfl

private lemma coe_untopD_eq {x : WithTop ℝ≥0} (hx : x < ⊤) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with | top => exact False.elim (hx.ne rfl) | coe _ => rfl

private lemma rpow_sub_one_mul {x q : ℝ} (hx : 0 < x) : x ^ (q - 1) * x = x ^ q := by
  simpa [Real.rpow_one] using (Real.rpow_add hx (q - 1) 1).symm

private lemma martingale_const_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (x₀ : ℝ) :
    Martingale (fun t ω ↦ x₀ + W t ω) ℱ P := by
  have hm := hW.martingale
  refine ⟨fun t ↦ stronglyMeasurable_const.add (hm.stronglyAdapted t), fun i j hij ↦ ?_⟩
  have h1 := condExp_add (m := ℱ i) (integrable_const x₀) (hm.integrable j)
  have h2 := condExp_const (m := ℱ i) (μ := P) (ℱ.le i) x₀
  exact h1.trans ((Filter.EventuallyEq.add (Filter.EventuallyEq.of_eq h2) (hm.condExp_ae_eq hij)))

private lemma tendsto_stoppedProcess_azemaYor_nat {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ)
    {ω : Ω} (hfin : azemaYorStoppingTime W x₀ α ω < ⊤) (t : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
        stoppedProcess (fun s ω' ↦ x₀ + W s ω') (azemaYorStoppingTime W x₀ α) (t + N) ω)
      atTop (𝓝 (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)) := by
  cases hτ : azemaYorStoppingTime W x₀ α ω with
  | top => exact False.elim (hfin.ne hτ)
  | coe u =>
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
    have huN : u ≤ t + (N : ℝ≥0) :=
      le_trans (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))) le_add_self
    rw [stoppedProcess_eq_of_ge (show azemaYorStoppingTime W x₀ α ω ≤ (t + (N : ℝ≥0) : WithTop ℝ≥0)
      by rw [hτ]; exact WithTop.coe_le_coe.mpr huN),
      show (azemaYorStoppingTime W x₀ α ω).untopA = u by rw [hτ]; rfl, WithTop.untopD_coe]

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 3. $L^p$ Moments, Time-Changed Continuous Martingale, and Sharp Doob $L^p$ Equality -/

section LpMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma p_lt_shape {p α : ℝ} (hp : 1 < p) (hα : 1 < α) (hα_lt : α < p / (p - 1)) :
    p < α / (α - 1) :=
  (lt_div_iff₀ (sub_pos.mpr hα)).mpr (by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hα_lt])

/-- Under `1 < p` and `1 ≤ α < p / (p - 1)`, `x₀ + W_{τ_α}` belongs to `L^p(P)`. -/
theorem memLp_azemaYorTerminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1)) :
    MemLp (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) (ENNReal.ofReal p) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hα.eq_or_lt with rfl | hα_gt
  · exact (funext fun ω ↦ by simp [azemaYorStoppingTime_one, h0 ω] :
      (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ 1 ω).untopD 0) ω) = fun _ ↦ x₀) ▸
      memLp_const x₀
  · have hα0 : 0 < α := zero_lt_one.trans hα_gt; have hp_pos : 0 < p := zero_lt_one.trans hp
    have ht : 0 < x₀ / α := div_pos hx₀ hα0
    have hlaw := hW.hasLaw_azemaYorTerminal hcont h0 hx₀ hα_gt
    have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ p) (paretoMeasure (x₀ / α) (α / (α - 1))) :=
      ((integrable_rpow_paretoMeasure_iff ht (div_pos hα0 (sub_pos.mpr hα_gt)) p).mpr
        (p_lt_shape hp hα_gt hα_lt)).congr
        ((ae_paretoMeasure_mem_Ici _ _).mono fun x hx ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_pos (ht.trans_le hx)])
    exact (integrable_norm_rpow_iff hlaw.aemeasurable.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp
      (by simpa [ENNReal.toReal_ofReal hp_pos.le, Function.comp_def] using
        hlaw.integrable_comp hint)

/-- **Exact $p$-th moment of the Azéma–Yor terminal value**. -/
theorem integral_rpow_azemaYorTerminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1)) :
    ∫ ω, (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) ^ p ∂P =
      x₀ ^ p / (α ^ (p - 1) * (p - (p - 1) * α)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hα.eq_or_lt with rfl | hα_gt
  · rw [show (fun ω ↦ (x₀ + W ((azemaYorStoppingTime W x₀ 1 ω).untopD 0) ω) ^ p) =
        fun _ ↦ x₀ ^ p by ext ω; simp [azemaYorStoppingTime_one, h0 ω],
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      show (1 : ℝ) ^ (p - 1) * (p - (p - 1) * 1) = 1 by simp, div_one]
  · have hα0 : 0 < α := zero_lt_one.trans hα_gt
    have hp_lt_r : p < α / (α - 1) := p_lt_shape hp hα_gt hα_lt
    have hcomp := (hW.hasLaw_azemaYorTerminal hcont h0 hx₀ hα_gt).integral_comp
      (f := fun x : ℝ ↦ x ^ p) (by fun_prop)
    change ∫ ω, (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) ^ p ∂P =
      ∫ x, x ^ p ∂paretoMeasure (x₀ / α) (α / (α - 1)) at hcomp
    rw [hcomp, integral_rpow_paretoMeasure (div_pos hx₀ hα0) (div_pos hα0 (sub_pos.mpr hα_gt))
      hp_lt_r, Real.div_rpow hx₀.le hα0.le, ← rpow_sub_one_mul (q := p) hα0]
    have hden2 : p - (p - 1) * α ≠ 0 := by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hα_lt]
    field_simp [hα0.ne', sub_ne_zero.mpr hα_gt.ne', sub_ne_zero.mpr hp_lt_r.ne', hden2,
      (rpow_pos_of_pos hα0 (p - 1)).ne']
    ring

/-- **Exact $L^p$-norm formula for `x₀ + W_{τ_α}`**. -/
theorem eLpNorm_azemaYorTerminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1)) :
    (eLpNorm (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)
        (ENNReal.ofReal p) P).toReal =
      (x₀ ^ p / (α ^ (p - 1) * (p - (p - 1) * α))) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hmem := hW.memLp_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, one_div]
  have hcongr : (fun ω ↦ ‖x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω‖ ^ p) =ᵐ[P]
      fun ω ↦ (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) ^ p :=
    (hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα).mono fun ω hω ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_pos ((div_pos hx₀ (zero_lt_one.trans_le hα)).trans_le
        (div_le_azemaYorTerminal (hcont ω) (h0 ω) hx₀ hα hω))]
  rw [integral_congr_ae hcongr, hW.integral_rpow_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt]

/-- Under `1 < p` and `1 ≤ α < p / (p - 1)`, `M_{τ_α}` belongs to `L^p(P)`. -/
theorem memLp_processRunningMax_azemaYorStoppingTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1)) :
    MemLp (fun ω ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω')
        ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) (ENNReal.ofReal p) P :=
  ((hW.memLp_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt).const_smul α).ae_eq <|
    (hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα).mono fun ω hω ↦
      (processRunningMax_azemaYorStoppingTime_eq (hcont ω) (h0 ω) hx₀ hα hω).symm

/-- **Exact $L^p$-norm of `M_{τ_α}`**: equals `α * ‖x₀ + W_{τ_α}‖_p`. -/
theorem eLpNorm_processRunningMax_azemaYorStoppingTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (p : ℝ) (hα : 1 ≤ α) :
    (eLpNorm (fun ω ↦ processRunningMax (fun u ω' ↦ x₀ + W u ω')
        ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) (ENNReal.ofReal p) P).toReal =
      α * (eLpNorm (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)
        (ENNReal.ofReal p) P).toReal := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rw [eLpNorm_congr_ae (g := α • fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω)
      ((hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα).mono fun ω hω ↦
        processRunningMax_azemaYorStoppingTime_eq (hcont ω) (h0 ω) hx₀ hα hω),
    eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hα0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le]

end LpMoments

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section TimeChangeMartingale

variable {Ω : Type*}

private lemma nnreal_div_sub_mono {s t T : ℝ≥0} (hst : s ≤ t) (ht : t < T) :
    s / (T - s) ≤ t / (T - t) := by
  rw [div_le_div_iff₀ (tsub_pos_of_lt (hst.trans_lt ht)) (tsub_pos_of_lt ht)]; gcongr

private lemma nnreal_mobius_lt (s : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) : s * T / (s + 1) < T := by
  rw [div_lt_iff₀ (by positivity), mul_comm T]
  exact mul_lt_mul_of_pos_right (by change (s : ℝ) < s + 1; linarith) hT

private lemma nnreal_mobius_inv (s : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) :
    (s * T / (s + 1)) / (T - s * T / (s + 1)) = s := by
  apply NNReal.coe_injective
  have hTsub : (T : ℝ) - (s : ℝ) * T / (s + 1) = T / (s + 1) := by
    field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]; ring
  rw [NNReal.coe_div, NNReal.coe_sub (nnreal_mobius_lt s hT).le]
  push_cast; rw [hTsub]
  field_simp [(NNReal.coe_pos.mpr hT).ne', (by positivity : (s : ℝ) + 1 ≠ 0)]

/-- **Azéma–Yor time change** compressing `[0, ∞]` onto `[0, T]`. -/
noncomputable def azemaYorTimeChange (T t : ℝ≥0) : WithTop ℝ≥0 :=
  if t < T then ((t / (T - t) : ℝ≥0) : WithTop ℝ≥0) else ⊤

/-- Definitional unfolding of `azemaYorTimeChange`. -/
theorem azemaYorTimeChange_def (T t : ℝ≥0) :
    azemaYorTimeChange T t = if t < T then ((t / (T - t) : ℝ≥0) : WithTop ℝ≥0) else ⊤ := rfl

/-- For `0 < T`, `azemaYorTimeChange T 0 = 0`. -/
theorem azemaYorTimeChange_zero {T : ℝ≥0} (hT : 0 < T) :
    azemaYorTimeChange T 0 = (0 : WithTop ℝ≥0) := by simp [azemaYorTimeChange, hT]

/-- For `t < T`, `azemaYorTimeChange T t = ((t / (T - t) : ℝ≥0) : WithTop ℝ≥0)`. -/
@[simp, grind =]
theorem azemaYorTimeChange_of_lt {T t : ℝ≥0} (ht : t < T) :
    azemaYorTimeChange T t = ((t / (T - t) : ℝ≥0) : WithTop ℝ≥0) := ite_eq_left ht

/-- For `T ≤ t`, `azemaYorTimeChange T t = ⊤`. -/
@[simp, grind =]
theorem azemaYorTimeChange_of_ge {T t : ℝ≥0} (ht : T ≤ t) :
    azemaYorTimeChange T t = ⊤ := ite_eq_right (not_lt.mpr ht)

/-- Monotonicity of `t ↦ azemaYorTimeChange T t`. -/
theorem monotone_azemaYorTimeChange (T : ℝ≥0) : Monotone (azemaYorTimeChange T) := fun s t hst ↦ by
  rcases le_or_gt T t with ht | ht
  · rw [azemaYorTimeChange_of_ge ht]; exact le_top
  · rw [azemaYorTimeChange_of_lt (hst.trans_lt ht), azemaYorTimeChange_of_lt ht, WithTop.coe_le_coe]
    exact nnreal_div_sub_mono hst ht

/-- **Time-changed filtration on `Subtype p`**: pulls `ℱ (t / (T - t))` back along `Subtype.val`
for `t < T` and uses `⨆ s, (ℱ s).comap Subtype.val` for `t ≥ T`. -/
noncomputable def timeChangedFiltration {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) (p : Ω → Prop) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Subtype p)) where
  seq t :=
    if t < T then (ℱ (t / (T - t))).comap Subtype.val else ⨆ s : ℝ≥0, (ℱ s).comap Subtype.val
  mono' s t hst := by
    dsimp only
    rcases lt_or_ge s T with hs | hs
    · rcases lt_or_ge t T with ht | ht
      · rw [ite_eq_left hs, ite_eq_left ht]
        exact MeasurableSpace.comap_mono (ℱ.mono (nnreal_div_sub_mono hst ht))
      · rw [ite_eq_left hs, ite_eq_right (not_lt.mpr ht)]
        exact le_iSup (fun u : ℝ≥0 ↦ (ℱ u).comap Subtype.val) (s / (T - s))
    · rw [ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr (hs.trans hst))]
  le' t := by
    split_ifs
    · exact (MeasurableSpace.comap_mono (ℱ.le _)).trans measurable_subtype_coe.comap_le
    · exact iSup_le fun s ↦
        (MeasurableSpace.comap_mono (ℱ.le s)).trans measurable_subtype_coe.comap_le

/-- Definitional evaluation of `timeChangedFiltration`. -/
theorem timeChangedFiltration_apply {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) (p : Ω → Prop) (t : ℝ≥0) :
    timeChangedFiltration ℱ T p t =
      if t < T then (ℱ (t / (T - t))).comap Subtype.val
      else ⨆ s : ℝ≥0, (ℱ s).comap Subtype.val := rfl

@[simp, grind =]
theorem timeChangedFiltration_of_lt {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {T t : ℝ≥0} (p : Ω → Prop) (ht : t < T) :
    timeChangedFiltration ℱ T p t = (ℱ (t / (T - t))).comap Subtype.val := ite_eq_left ht

@[simp, grind =]
theorem timeChangedFiltration_of_ge {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {T t : ℝ≥0} (p : Ω → Prop) (ht : T ≤ t) :
    timeChangedFiltration ℱ T p t = ⨆ s : ℝ≥0, (ℱ s).comap Subtype.val :=
  ite_eq_right (not_lt.mpr ht)

/-- **Time-changed Azéma–Yor martingale** on `{ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}`. -/
noncomputable def azemaYorMartingale (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ) (T t : ℝ≥0)
    (ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}) : ℝ :=
  x₀ + W ((min (azemaYorTimeChange T t) (azemaYorStoppingTime W x₀ α ω'.1)).untopD 0) ω'.1

/-- Definitional unfolding of `azemaYorMartingale`. -/
theorem azemaYorMartingale_def (W : ℝ≥0 → Ω → ℝ) (x₀ α : ℝ) (T t : ℝ≥0)
    (ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}) :
    azemaYorMartingale W x₀ α T t ω' =
      x₀ + W ((min (azemaYorTimeChange T t) (azemaYorStoppingTime W x₀ α ω'.1)).untopD 0) ω'.1 :=
  rfl

/-- At `t = 0` (`0 < T`, `W 0 ω'.1 = 0`), `azemaYorMartingale W x₀ α T 0 ω' = x₀`. -/
@[simp]
theorem azemaYorMartingale_zero {W : ℝ≥0 → Ω → ℝ} {x₀ α : ℝ} {T : ℝ≥0} (hT : 0 < T)
    {ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}} (h0 : W 0 ω'.1 = 0) :
    azemaYorMartingale W x₀ α T 0 ω' = x₀ := by simp [azemaYorMartingale_def, hT, h0]

/-- For `t ≥ T`, `azemaYorMartingale W x₀ α T t ω'` equals `x₀ + W_{τ_α}(ω')`. -/
theorem azemaYorMartingale_of_ge {W : ℝ≥0 → Ω → ℝ} {x₀ α : ℝ} {T t : ℝ≥0} (ht : T ≤ t)
    (ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}) :
    azemaYorMartingale W x₀ α T t ω' =
      x₀ + W ((azemaYorStoppingTime W x₀ α ω'.1).untopD 0) ω'.1 := by
  simp [azemaYorMartingale_def, ht]

/-- Sample-path continuity of `t ↦ azemaYorMartingale W x₀ α T t ω'` on `[0, ∞)`. -/
theorem continuous_azemaYorMartingale {W : ℝ≥0 → Ω → ℝ} {x₀ α : ℝ} {T : ℝ≥0} (hT : 0 < T)
    {ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}} (hcont : Continuous (W · ω'.1)) :
    Continuous (fun t ↦ azemaYorMartingale W x₀ α T t ω') := by
  let u : ℝ≥0 := (azemaYorStoppingTime W x₀ α ω'.1).untopD 0
  have hτ_eq : azemaYorStoppingTime W x₀ α ω'.1 = (u : WithTop ℝ≥0) := (coe_untopD_eq ω'.2).symm
  have hleft : ContinuousOn (fun t ↦ azemaYorMartingale W x₀ α T t ω') (Iio T) := by
    refine ContinuousOn.congr (f := fun t ↦ x₀ + W (min (t / (T - t)) u) ω'.1) ?_ fun t ht ↦ by
      dsimp only [azemaYorMartingale]
      rw [azemaYorTimeChange_of_lt ht, hτ_eq, ← WithTop.coe_min, WithTop.untopD_coe]
    have hcoe : ContinuousOn (fun t : ℝ≥0 ↦ ((t / (T - t) : ℝ≥0) : ℝ)) (Iio T) :=
      (NNReal.continuous_coe.continuousOn.div
        (continuousOn_const.sub NNReal.continuous_coe.continuousOn)
        fun t ht ↦ sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr ht).ne').congr fun t ht ↦ by
          change ((t / (T - t) : ℝ≥0) : ℝ) = (t : ℝ) / ((T : ℝ) - (t : ℝ))
          rw [NNReal.coe_div, NNReal.coe_sub ht.le]
    exact continuousOn_const.add (hcont.comp_continuousOn
      ((NNReal.isClosedEmbedding_coe.isInducing.continuousOn_iff.mpr hcoe).inf
        continuousOn_const))
  have hright : ContinuousOn (fun t ↦ azemaYorMartingale W x₀ α T t ω')
      (Ioi ((u + 1) * T / ((u + 1) + 1))) :=
    continuousOn_const.congr fun t ht ↦ by
      dsimp only [azemaYorMartingale]
      have hle : (u : WithTop ℝ≥0) ≤ azemaYorTimeChange T t := by
        rcases le_or_gt T t with hTt | htT
        · rw [azemaYorTimeChange_of_ge hTt]; exact le_top
        · rw [azemaYorTimeChange_of_lt htT, WithTop.coe_le_coe]
          exact (le_add_right le_rfl : u ≤ u + 1).trans
            (nnreal_mobius_inv (u + 1) hT ▸ nnreal_div_sub_mono ht.le htT)
      rw [hτ_eq, min_eq_right hle, WithTop.untopD_coe]
  exact continuousOn_univ.mp ((Iio_union_Ioi_of_lt (nnreal_mobius_lt (u + 1) hT)) ▸
    hleft.union_of_isOpen hright isOpen_Iio isOpen_Ioi)

/-- Everywhere strict positivity lower bound `x₀ / α ≤ azemaYorMartingale W x₀ α T t ω'`. -/
theorem div_le_azemaYorMartingale {W : ℝ≥0 → Ω → ℝ} {x₀ α : ℝ} {T : ℝ≥0}
    (hx₀ : 0 < x₀) (hα : 1 ≤ α) {ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}}
    (hcont : Continuous (W · ω'.1)) (h0 : W 0 ω'.1 = 0) (t : ℝ≥0) :
    x₀ / α ≤ azemaYorMartingale W x₀ α T t ω' :=
  div_le_add_of_le_azemaYorStoppingTime hcont h0 hx₀ hα <|
    (coe_untopD_eq ((min_le_right _ _).trans_lt ω'.2)).trans_le (min_le_right _ _)

/-- **Pathwise terminal running-maximum relation**:
`processRunningMax (azemaYorMartingale W x₀ α T) T ω' = α * azemaYorMartingale W x₀ α T T ω'`. -/
theorem processRunningMax_azemaYorMartingale_eq {W : ℝ≥0 → Ω → ℝ} {x₀ α : ℝ} {T : ℝ≥0}
    (hT : 0 < T) (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    {ω' : {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}}
    (hcont : Continuous (W · ω'.1)) (h0 : W 0 ω'.1 = 0) :
    processRunningMax (azemaYorMartingale W x₀ α T) T ω' =
      α * azemaYorMartingale W x₀ α T T ω' := by
  let S := azemaYorMartingale W x₀ α T
  let u : ℝ≥0 := (azemaYorStoppingTime W x₀ α ω'.1).untopD 0
  have hτ_eq : azemaYorStoppingTime W x₀ α ω'.1 = (u : WithTop ℝ≥0) := (coe_untopD_eq ω'.2).symm
  have hS_cont : Continuous (S · ω') := continuous_azemaYorMartingale hT hcont
  have hB_cont : Continuous (fun s ↦ x₀ + W s ω'.1) := continuous_const.add hcont
  have hM_eq := processRunningMax_azemaYorStoppingTime_eq hcont h0 hx₀ hα ω'.2
  change processRunningMax (fun s ω ↦ x₀ + W s ω) u ω'.1 = α * (x₀ + W u ω'.1) at hM_eq
  rw [azemaYorMartingale_of_ge le_rfl ω', ← hM_eq]
  refine le_antisymm ((processRunningMax_le_iff hS_cont T _).mpr fun t _ ↦ ?_) ?_
  · rcases lt_or_ge t T with ht | ht
    · have hSt : S t ω' = x₀ + W (min (t / (T - t)) u) ω'.1 := by
        dsimp [S, azemaYorMartingale]
        rw [azemaYorTimeChange_of_lt ht, hτ_eq, ← WithTop.coe_min, WithTop.untopD_coe]
      exact hSt ▸ le_processRunningMax_of_mem_Icc (X := fun s ω ↦ x₀ + W s ω) hB_cont
        ⟨bot_le, min_le_right _ _⟩
    · change azemaYorMartingale W x₀ α T t ω' ≤ _
      rw [azemaYorMartingale_of_ge ht]
      exact le_processRunningMax_of_mem_Icc (X := fun s ω ↦ x₀ + W s ω) hB_cont ⟨bot_le, le_rfl⟩
  · obtain ⟨s_max, hs_mem, hs_eq⟩ :=
      exists_mem_Icc_eq_processRunningMax (X := fun s ω ↦ x₀ + W s ω) hB_cont u
    let t_max : ℝ≥0 := s_max * T / (s_max + 1)
    have ht_max_lt : t_max < T := nnreal_mobius_lt s_max hT
    have hSt_max : S t_max ω' = x₀ + W s_max ω'.1 := by
      dsimp [S, azemaYorMartingale]
      rw [azemaYorTimeChange_of_lt ht_max_lt, hτ_eq, ← WithTop.coe_min, WithTop.untopD_coe,
        nnreal_mobius_inv s_max hT, min_eq_left hs_mem.2]
    exact hs_eq ▸ hSt_max ▸ le_processRunningMax_of_mem_Icc hS_cont ⟨bot_le, ht_max_lt.le⟩

end TimeChangeMartingale

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section TimeChangedMartingaleProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma isProbabilityMeasure_comap_azemaYor (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    IsProbabilityMeasure (P.comap (Subtype.val : Ω' → Ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (MeasurableEmbedding.subtype_coe (measurableSet_lt
    (measurable_azemaYorStoppingTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont x₀ α)
    measurable_const)).isProbabilityMeasure_comap
    (by rw [Subtype.range_coe]; exact hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα)

private lemma measurePreserving_subtypeVal_azemaYor (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    MeasurePreserving (Subtype.val : Ω' → Ω) (P.comap Subtype.val) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨measurable_subtype_coe, ((MeasurableEmbedding.subtype_coe
    (s := {ω | azemaYorStoppingTime W x₀ α ω < ⊤}) (measurableSet_lt
      (measurable_azemaYorStoppingTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont x₀ α)
      measurable_const)).map_comap P).trans ?_⟩
  rw [Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα)

private lemma stoppedProcess_azemaYor_bound {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α)
    (hfin : azemaYorStoppingTime W x₀ α ω < ⊤) (t : ℝ≥0) :
    |stoppedProcess (fun s ω' ↦ x₀ + W s ω') (azemaYorStoppingTime W x₀ α) t ω| ≤
      α * (x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) := by
  let B : ℝ≥0 → Ω → ℝ := fun s ω' ↦ x₀ + W s ω'; let τα := azemaYorStoppingTime W x₀ α
  let v : ℝ≥0 := (min (t : WithTop ℝ≥0) (τα ω)).untopA
  have hv_le_τ : (v : WithTop ℝ≥0) ≤ τα ω :=
    (coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))).trans_le
      (min_le_right _ _)
  have hv_pos : 0 ≤ B v ω := (div_pos hx₀ (zero_lt_one.trans_le hα)).le.trans
    (div_le_add_of_le_azemaYorStoppingTime hcont h0 hx₀ hα hv_le_τ)
  have hu_le : v ≤ (τα ω).untopD 0 :=
    WithTop.coe_le_coe.mp (hv_le_τ.trans_eq (coe_untopD_eq hfin).symm)
  change |B v ω| ≤ α * B ((τα ω).untopD 0) ω
  rw [abs_of_nonneg hv_pos]
  exact (le_processRunningMax_of_mem_Icc (X := B) (continuous_const.add hcont)
    ⟨bot_le, hu_le⟩).trans_eq (processRunningMax_azemaYorStoppingTime_eq hcont h0 hx₀ hα hfin)

private lemma integrable_azemaYorTerminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) :
    Integrable (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hα.eq_or_lt with rfl | hα_gt
  · exact (funext fun ω ↦ by simp [azemaYorStoppingTime_one, h0 ω] :
      (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ 1 ω).untopD 0) ω) = fun _ ↦ x₀) ▸
      integrable_const x₀
  · have hα0 : 0 < α := zero_lt_one.trans hα_gt
    exact (hW.hasLaw_azemaYorTerminal hcont h0 hx₀ hα_gt).integrable
      ((integrable_id_paretoMeasure_iff (div_pos hx₀ hα0) (div_pos hα0 (sub_pos.mpr hα_gt))).mpr
        ((one_lt_div (sub_pos.mpr hα_gt)).mpr (by linarith)))

private lemma setIntegral_stoppedProcess_eq_terminal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
    let τα := azemaYorStoppingTime W x₀ α
    ∫ ω in A, stoppedProcess B τα s ω ∂P = ∫ ω in A, (x₀ + W ((τα ω).untopD 0) ω) ∂P := by
  intro B τα
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ x₀ + W ((τα ω).untopD 0) ω
  have hB_stop := (martingale_const_add hW x₀).stoppedProcess_of_continuous
    (fun ω ↦ continuous_const.add (hcont ω))
    (isStoppingTime_azemaYorStoppingTime hW.adapted hcont x₀ α)
  have hfin_ae := hW.ae_azemaYorStoppingTime_lt_top hcont h0 hx₀ hα
  have hint_tend : Tendsto (fun N : ℕ ↦ ∫ ω in A, stoppedProcess B τα (s + N) ω ∂P)
      atTop (𝓝 (∫ ω in A, Y ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ α * |Y ω|)
      (fun N : ℕ ↦ ((hB_stop.stronglyAdapted (s + N)).mono (ℱ.le _)).aestronglyMeasurable.restrict)
      ((hW.integrable_azemaYorTerminal hcont h0 hx₀ hα).abs.const_mul α).integrableOn
      (fun N ↦ (ae_restrict_of_ae hfin_ae).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos ((div_pos hx₀ (zero_lt_one.trans_le hα)).trans_le
          (div_le_azemaYorTerminal (hcont ω) (h0 ω) hx₀ hα hω))]
        exact stoppedProcess_azemaYor_bound (hcont ω) (h0 ω) hx₀ hα hω (s + N))
      ((ae_restrict_of_ae hfin_ae).mono fun ω hω ↦ tendsto_stoppedProcess_azemaYor_nat W x₀ α hω s)
  exact tendsto_nhds_unique tendsto_const_nhds
    (hint_tend.congr fun N : ℕ ↦
      (hB_stop.setIntegral_eq (le_self_add : s ≤ s + (N : ℝ≥0)) hA).symm)

private lemma azemaYorMartingale_eq_stoppedProcess_of_lt {T t : ℝ≥0} (ht : t < T) {x₀ α : ℝ} :
    azemaYorMartingale W x₀ α T t =
      (stoppedProcess (fun s ω ↦ x₀ + W s ω) (azemaYorStoppingTime W x₀ α)
        (t / (T - t))) ∘ Subtype.val := by
  ext ω'
  have hu : (min (azemaYorTimeChange T t) (azemaYorStoppingTime W x₀ α ω'.1)).untopD 0 =
      (min ((t / (T - t) : ℝ≥0) : WithTop ℝ≥0) (azemaYorStoppingTime W x₀ α ω'.1)).untopA := by
    rw [azemaYorTimeChange_of_lt ht]
    exact untopD_eq_untopA ((min_le_right _ _).trans_lt ω'.2)
  change x₀ + W ((min (azemaYorTimeChange T t) (azemaYorStoppingTime W x₀ α ω'.1)).untopD 0) ω'.1 =
    stoppedProcess (fun s ω ↦ x₀ + W s ω) (azemaYorStoppingTime W x₀ α) (t / (T - t)) ω'.1
  rw [hu, stoppedProcess_eq_stoppedValue_apply]; rfl

/-- **Martingale property of the time-changed Azéma–Yor process** on `{ω // τ_α ω < ⊤}`. -/
theorem martingale_azemaYorMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 ≤ α) (T : ℝ≥0) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    let P' : Measure Ω' := P.comap Subtype.val
    Martingale (azemaYorMartingale W x₀ α T)
      (timeChangedFiltration ℱ T (fun ω ↦ azemaYorStoppingTime W x₀ α ω < ⊤)) P' := by
  intro Ω' P'
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ := hW.isProbabilityMeasure_comap_azemaYor hcont h0 hx₀ hα
  have hmp := hW.measurePreserving_subtypeVal_azemaYor hcont h0 hx₀ hα
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ x₀ + W s ω; let τα := azemaYorStoppingTime W x₀ α
  let Y : Ω → ℝ := fun ω ↦ x₀ + W ((τα ω).untopD 0) ω
  let 𝒢 := timeChangedFiltration ℱ T (fun ω ↦ τα ω < ⊤)
  have hB_stop := (martingale_const_add hW x₀).stoppedProcess_of_continuous
    (fun ω ↦ continuous_const.add (hcont ω))
    (isStoppingTime_azemaYorStoppingTime hW.adapted hcont x₀ α)
  have hS_ge : ∀ {t : ℝ≥0}, T ≤ t → azemaYorMartingale W x₀ α T t = Y ∘ Subtype.val := fun ht ↦
    funext fun ω' ↦ azemaYorMartingale_of_ge ht ω'
  have hS_sa : StronglyAdapted 𝒢 (azemaYorMartingale W x₀ α T) := fun t ↦ by
    rcases lt_or_ge t T with ht | ht
    · rw [azemaYorMartingale_eq_stoppedProcess_of_lt ht, timeChangedFiltration_of_lt ℱ _ ht]
      exact (hB_stop.stronglyAdapted (t / (T - t))).comp_measurable (comap_measurable Subtype.val)
    · rw [hS_ge ht, timeChangedFiltration_of_ge ℱ _ ht]
      refine stronglyMeasurable_of_tendsto atTop
        (f := fun (n : ℕ) (ω' : Ω') ↦ stoppedProcess B τα (n : ℝ≥0) ω'.1)
        (fun n ↦ ((hB_stop.stronglyAdapted (n : ℝ≥0)).comp_measurable
          (comap_measurable Subtype.val)).mono
          (le_iSup (fun s : ℝ≥0 ↦ (ℱ s).comap Subtype.val) (n : ℝ≥0))) ?_
      rw [tendsto_pi_nhds]; intro ω'; dsimp only [Function.comp_apply, B, τα, Y]
      simpa only [zero_add] using tendsto_stoppedProcess_azemaYor_nat W x₀ α ω'.2 0
  have hemb : MeasurableEmbedding (Subtype.val : Ω' → Ω) :=
    MeasurableEmbedding.subtype_coe (s := {ω | τα ω < ⊤}) (measurableSet_lt
      (measurable_azemaYorStoppingTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont x₀ α)
      measurable_const)
  have hS_int : ∀ t : ℝ≥0, Integrable (azemaYorMartingale W x₀ α T t) P' := fun t ↦ by
    rcases lt_or_ge t T with ht | ht
    · rw [azemaYorMartingale_eq_stoppedProcess_of_lt ht]
      exact (hmp.integrable_comp_emb hemb).mpr (hB_stop.integrable _)
    · rw [hS_ge ht]
      exact (hmp.integrable_comp_emb hemb).mpr (hW.integrable_azemaYorTerminal hcont h0 hx₀ hα)
  refine ⟨hS_sa, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le s) (hS_int t)
    (fun _ _ _ ↦ (hS_int s).integrableOn) (fun A' hA' _ ↦ ?_)
    (hS_sa s).aestronglyMeasurable).symm⟩
  rcases le_or_gt T s with hs_ge | hs_lt
  · rw [hS_ge (hs_ge.trans hst), hS_ge hs_ge]
  · rw [show 𝒢 s = (ℱ (s / (T - s))).comap Subtype.val from timeChangedFiltration_of_lt ℱ _ hs_lt,
      MeasurableSpace.measurableSet_comap] at hA'
    obtain ⟨A, hA_ℱ, rfl⟩ := hA'
    rw [azemaYorMartingale_eq_stoppedProcess_of_lt hs_lt]; simp only [Function.comp_apply]
    rw [hmp.setIntegral_preimage_emb hemb (stoppedProcess B τα (s / (T - s))) A]
    rcases lt_or_ge t T with ht_lt | ht_ge
    · rw [azemaYorMartingale_eq_stoppedProcess_of_lt ht_lt]; simp only [Function.comp_apply]
      rw [hmp.setIntegral_preimage_emb hemb (stoppedProcess B τα (t / (T - t))) A,
        hB_stop.setIntegral_eq (nnreal_div_sub_mono hst ht_lt) hA_ℱ]
    · rw [hS_ge ht_ge]; simp only [Function.comp_apply]
      rw [hmp.setIntegral_preimage_emb hemb Y A]
      exact hW.setIntegral_stoppedProcess_eq_terminal hcont h0 hx₀ hα hA_ℱ

/-- For `1 < p` and `1 ≤ α < p / (p - 1)`, every marginal `azemaYorMartingale W x₀ α T t` belongs
to `L^p(P')`. -/
theorem memLp_azemaYorMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} {T : ℝ≥0} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1))
    (t : ℝ≥0) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    let P' : Measure Ω' := P.comap Subtype.val
    MemLp (azemaYorMartingale W x₀ α T t) (ENNReal.ofReal p) P' := by
  intro Ω' P'
  let _ := hW.isProbabilityMeasure_comap_azemaYor hcont h0 hx₀ hα
  have hY'_mem := (hW.memLp_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt).comp_measurePreserving
    (hW.measurePreserving_subtypeVal_azemaYor hcont h0 hx₀ hα)
  have hS_aem : AEStronglyMeasurable (azemaYorMartingale W x₀ α T t) P' :=
    (((hW.martingale_azemaYorMartingale hcont h0 hx₀ hα T).stronglyAdapted t).mono
      ((timeChangedFiltration ℱ T _).le t)).aestronglyMeasurable
  refine (hY'_mem.const_mul α).mono' hS_aem (.of_forall fun ω' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos ((div_pos hx₀ (zero_lt_one.trans_le hα)).trans_le
    (div_le_azemaYorMartingale hx₀ hα (hcont ω'.1) (h0 ω'.1) t))]
  rcases lt_or_ge t T with ht | ht
  · rw [congrFun (azemaYorMartingale_eq_stoppedProcess_of_lt (W := W) (x₀ := x₀) (α := α) ht) ω']
    exact (le_abs_self _).trans
      (stoppedProcess_azemaYor_bound (hcont ω'.1) (h0 ω'.1) hx₀ hα ω'.2 (t / (T - t)))
  · rw [azemaYorMartingale_of_ge ht]
    exact le_mul_of_one_le_left ((div_pos hx₀ (zero_lt_one.trans_le hα)).le.trans
      (div_le_azemaYorTerminal (hcont ω'.1) (h0 ω'.1) hx₀ hα ω'.2)) hα

private lemma eLpNorm_azemaYorMartingale_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} {T : ℝ≥0} (hx₀ : 0 < x₀) (hp : 0 < p) (hα : 1 ≤ α) (hT : 0 < T) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    (eLpNorm (azemaYorMartingale W x₀ α T 0) (ENNReal.ofReal p)
        (P.comap (Subtype.val : Ω' → Ω))).toReal = x₀ := by
  let hP' := hW.isProbabilityMeasure_comap_azemaYor hcont h0 hx₀ hα
  rw [show azemaYorMartingale W x₀ α T 0 = fun _ ↦ x₀ from
      funext fun ω' ↦ azemaYorMartingale_zero hT (h0 ω'.1),
    eLpNorm_const x₀ (ENNReal.ofReal_pos.mpr hp).ne' hP'.ne_zero, measure_univ,
    ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_pos hx₀,
    ENNReal.toReal_ofReal hx₀.le]

private lemma eLpNorm_azemaYorMartingale_T (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} {T : ℝ≥0} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1)) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    (eLpNorm (azemaYorMartingale W x₀ α T T) (ENNReal.ofReal p)
        (P.comap (Subtype.val : Ω' → Ω))).toReal =
      (x₀ ^ p / (α ^ (p - 1) * (p - (p - 1) * α))) ^ (1 / p) := by
  rw [show azemaYorMartingale W x₀ α T T =
      (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) ∘ Subtype.val from
        funext fun ω' ↦ azemaYorMartingale_of_ge le_rfl ω',
    eLpNorm_comp_measurePreserving
      (hW.memLp_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt).aestronglyMeasurable
      (hW.measurePreserving_subtypeVal_azemaYor hcont h0 hx₀ hα)]
  exact hW.eLpNorm_azemaYorTerminal hcont h0 hx₀ hp hα hα_lt

/-- **Exact attainment of the sharp Doob $L^p$ inequality** by `azemaYorMartingale W x₀ α T`. -/
theorem sharp_doob_lp_eq_azemaYorMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} {T : ℝ≥0} (hx₀ : 0 < x₀) (hp : 1 < p) (hα : 1 ≤ α) (hα_lt : α < p / (p - 1))
    (hT : 0 < T) :
    let Ω' := {ω : Ω // azemaYorStoppingTime W x₀ α ω < ⊤}
    let P' : Measure Ω' := P.comap Subtype.val
    let S := azemaYorMartingale W x₀ α T
    (p / (p - 1)) * (eLpNorm (S T) (ENNReal.ofReal p) P').toReal -
      (1 / (p - 1)) *
        ((eLpNorm (S 0) (ENNReal.ofReal p) P').toReal ^ p /
          (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P').toReal ^ (p - 1)) =
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P').toReal := by
  intro Ω' P' S
  have hp0 : 0 < p := zero_lt_one.trans hp; have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hST_norm := hW.eLpNorm_azemaYorMartingale_T (T := T) hcont h0 hx₀ hp hα hα_lt
  have hMT_norm : (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P').toReal =
      α * (eLpNorm (S T) (ENNReal.ofReal p) P').toReal := by
    rw [show processRunningMax S T = α • S T from
        funext fun ω' ↦ processRunningMax_azemaYorMartingale_eq hT hx₀ hα (hcont ω'.1) (h0 ω'.1),
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hα0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le]
  have hden_pos : 0 < α ^ (p - 1) * (p - (p - 1) * α) :=
    mul_pos (rpow_pos_of_pos hα0 _) (by linarith [(lt_div_iff₀ (sub_pos.mpr hp)).mp hα_lt])
  have hST_pos : 0 < (eLpNorm (S T) (ENNReal.ofReal p) P').toReal := by rw [hST_norm]; positivity
  have hST_rpow_p : (eLpNorm (S T) (ENNReal.ofReal p) P').toReal ^ p =
      x₀ ^ p / (α ^ (p - 1) * (p - (p - 1) * α)) := by
    rw [hST_norm, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hMT_norm, hW.eLpNorm_azemaYorMartingale_zero (T := T) hcont h0 hx₀ hp0 hα hT,
    Real.mul_rpow hα0.le hST_pos.le,
    show x₀ ^ p / (α ^ (p - 1) * (eLpNorm (S T) (ENNReal.ofReal p) P').toReal ^ (p - 1)) =
        (p - (p - 1) * α) * (eLpNorm (S T) (ENNReal.ofReal p) P').toReal by
      rw [show x₀ ^ p = (α ^ (p - 1) * (p - (p - 1) * α)) *
            (eLpNorm (S T) (ENNReal.ofReal p) P').toReal ^ p by
          rw [hST_rpow_p, mul_div_cancel₀ _ hden_pos.ne'],
        ← rpow_sub_one_mul hST_pos]
      field_simp [(rpow_pos_of_pos hα0 _).ne', (rpow_pos_of_pos hST_pos _).ne']]
  field_simp [(sub_pos.mpr hp).ne']; ring

end TimeChangedMartingaleProperties

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section ParameterSolvabilityAndWitnesses

/-- **Unique parameter solvability** for the Azéma–Yor sharp Doob $L^p$ extremizer: for `1 < p`
and `0 < x₀ ≤ x₁`, there exists a unique `α ∈ Ico 1 (p / (p - 1))` matching `x₁`. -/
theorem existsUnique_azemaYor_alpha {p x₀ x₁ : ℝ} (hp : 1 < p) (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) :
    ∃! α : ℝ, α ∈ Ico 1 (p / (p - 1)) ∧
      (x₀ ^ p / (α ^ (p - 1) * (p - (p - 1) * α))) ^ (1 / p) = x₁ := by
  let g : ℝ → ℝ := fun α ↦ α ^ (p - 1) * (p - (p - 1) * α)
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1_lt : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  have hg_cont : ContinuousOn g (Icc 1 (p / (p - 1))) := fun α hα ↦
    ((hasDerivAt_rpow_const (p := p - 1) (Or.inl (zero_lt_one.trans_le hα.1).ne')).continuousAt.mul
      (by fun_prop : ContinuousAt (fun u : ℝ ↦ p - (p - 1) * u) α)).continuousWithinAt
  have hg_anti : StrictAntiOn g (Icc 1 (p / (p - 1))) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 1 (p / (p - 1)))
      (f' := fun α ↦ p * (p - 1) * α ^ (p - 2) * (1 - α)) hg_cont (fun α hα ↦ ?_) fun α hα ↦ ?_
    · rw [interior_Icc] at hα; have hα0 : 0 < α := zero_lt_one.trans hα.1
      have heq : (fun u : ℝ ↦ p * u ^ (p - 1) - (p - 1) * u ^ p) =ᶠ[𝓝 α] g :=
        (eventually_gt_nhds hα0).mono fun u hu ↦ by
          dsimp only [g]; rw [← rpow_sub_one_mul (q := p) hu]; ring
      have hdg := (((hasDerivAt_rpow_const (p := p - 1) (Or.inl hα0.ne')).const_mul p).sub
        ((hasDerivAt_rpow_const (p := p) (Or.inl hα0.ne')).const_mul (p - 1))).congr_of_eventuallyEq
        heq.symm
      rw [show p * ((p - 1) * α ^ (p - 1 - 1)) - (p - 1) * (p * α ^ (p - 1)) =
          p * (p - 1) * α ^ (p - 2) * (1 - α) by
        rw [show p - 1 - 1 = p - 2 by ring,
          show α ^ (p - 1) = α ^ (p - 2) * α by
            simpa [show p - 1 - 1 = p - 2 by ring] using (rpow_sub_one_mul (q := p - 1) hα0).symm]
        ring] at hdg
      exact hdg.hasDerivWithinAt
    · rw [interior_Icc] at hα
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos hp0 hp1) (rpow_pos_of_pos (zero_lt_one.trans hα.1) _)) (sub_neg.mpr hα.1)
  have hg1 : g 1 = 1 := by dsimp [g]; simp
  have hgp : g (p / (p - 1)) = 0 := by
    dsimp [g]; rw [show p - (p - 1) * (p / (p - 1)) = 0 by field_simp [hp1.ne']; ring, mul_zero]
  have hx₁_pos : 0 < x₁ := hx₀.trans_le hx₁
  let target : ℝ := (x₀ / x₁) ^ p
  have htarget_pos : 0 < target := rpow_pos_of_pos (div_pos hx₀ hx₁_pos) p
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' h1_lt.le hg_cont
    (by rw [hgp, hg1]; exact ⟨htarget_pos.le, rpow_le_one (div_nonneg hx₀.le hx₁_pos.le)
      ((div_le_one hx₁_pos).mpr hx₁) hp0.le⟩)
  have hα_lt : α < p / (p - 1) := hα_Icc.2.lt_of_ne fun heq ↦ by
    rw [heq, hgp] at hα_eq; exact htarget_pos.ne' hα_eq.symm
  have hiff : ∀ β ∈ Ico 1 (p / (p - 1)), (x₀ ^ p / g β) ^ (1 / p) = x₁ ↔ g β = target :=
    fun β hβ ↦ by
      have hgβ_pos : 0 < g β := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le hβ.1) _)
        (by linarith [(lt_div_iff₀ hp1).mp hβ.2])
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hpow : x₀ ^ p / g β = x₁ ^ p := by
          rw [← heq, ← Real.rpow_mul (div_nonneg (rpow_nonneg hx₀.le _) hgβ_pos.le),
            one_div_mul_cancel hp0.ne', Real.rpow_one]
        dsimp [target]
        rw [Real.div_rpow hx₀.le hx₁_pos.le, eq_div_iff (rpow_pos_of_pos hx₁_pos _).ne']
        linarith [(div_eq_iff hgβ_pos.ne').mp hpow]
      · rw [heq, show x₀ ^ p / target = x₁ ^ p by
            dsimp [target]; rw [Real.div_rpow hx₀.le hx₁_pos.le, div_div_eq_mul_div,
              mul_div_cancel_left₀ _ (rpow_pos_of_pos hx₀ _).ne'],
          ← Real.rpow_mul hx₁_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  refine ⟨α, ⟨⟨hα_Icc.1, hα_lt⟩, (hiff α ⟨hα_Icc.1, hα_lt⟩).mpr hα_eq⟩, fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
  exact hg_anti.injOn ⟨hβ_mem.1, hβ_mem.2.le⟩ hα_Icc (((hiff β hβ_mem).mp hβ_eq).trans hα_eq.symm)

/-- **Concrete Wiener-space realization of an everywhere-continuous positive martingale attaining
sharp Doob $L^p$ equality** for arbitrary `1 < p`, `0 < x₀ ≤ x₁`, and `0 < T`. -/
theorem exists_continuous_pos_martingale_attaining_sharp_doob_lp {p x₀ x₁ : ℝ} {T : ℝ≥0}
    (hp : 1 < p) (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ) (α : ℝ),
      α ∈ Ico 1 (p / (p - 1)) ∧ (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
      (∀ ω, S 0 ω = x₀) ∧ Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal p) P) ∧
      (eLpNorm (S 0) (ENNReal.ofReal p) P).toReal = x₀ ∧
      (eLpNorm (S T) (ENNReal.ofReal p) P).toReal = x₁ ∧
      (∀ ω, processRunningMax S T ω = α * S T ω) ∧
      (p / (p - 1)) * (eLpNorm (S T) (ENNReal.ofReal p) P).toReal -
        (1 / (p - 1)) *
          ((eLpNorm (S 0) (ENNReal.ofReal p) P).toReal ^ p /
            (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal ^ (p - 1)) =
        (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal := by
  obtain ⟨α, ⟨hα_mem, hα_eq⟩, _⟩ := existsUnique_azemaYor_alpha hp hx₀ hx₁
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess; have h0 := gluedWienerProcess_zero
  let Ω' := {ω : ℕ → C(unitInterval, ℝ) //
    azemaYorStoppingTime gluedWienerProcess x₀ α ω < ⊤}
  refine ⟨Ω', inferInstance, stdWienerInfinitePi.comap Subtype.val,
    hfilt.isProbabilityMeasure_comap_azemaYor hcont h0 hx₀ hα_mem.1,
    timeChangedFiltration (Filtration.natural gluedWienerProcess hmeas) T
      (fun ω ↦ azemaYorStoppingTime gluedWienerProcess x₀ α ω < ⊤),
    azemaYorMartingale gluedWienerProcess x₀ α T, α, hα_mem,
    fun ω' ↦ continuous_azemaYorMartingale hT (hcont ω'.1),
    fun t ω' ↦ (div_pos hx₀ (zero_lt_one.trans_le hα_mem.1)).trans_le
      (div_le_azemaYorMartingale hx₀ hα_mem.1 (hcont ω'.1) (h0 ω'.1) t),
    fun ω' ↦ azemaYorMartingale_zero hT (h0 ω'.1),
    hfilt.martingale_azemaYorMartingale hcont h0 hx₀ hα_mem.1 T,
    fun t ↦ hfilt.memLp_azemaYorMartingale hcont h0 hx₀ hp hα_mem.1 hα_mem.2 t,
    hfilt.eLpNorm_azemaYorMartingale_zero hcont h0 hx₀ (zero_lt_one.trans hp) hα_mem.1 hT,
    (hfilt.eLpNorm_azemaYorMartingale_T hcont h0 hx₀ hp hα_mem.1 hα_mem.2).trans hα_eq,
    fun ω' ↦ processRunningMax_azemaYorMartingale_eq hT hx₀ hα_mem.1 (hcont ω'.1) (h0 ω'.1),
    hfilt.sharp_doob_lp_eq_azemaYorMartingale hcont h0 hx₀ hp hα_mem.1 hα_mem.2 hT⟩

end ParameterSolvabilityAndWitnesses

end ProbabilityTheory

/-! ### 4. Critical-Threshold Failure (`α ≥ p / (p - 1)`) and Wiener Witness -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section CriticalWitness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Critical-threshold non-$L^p$-integrability**: for `p / (p - 1) ≤ α`, `x₀ + W_{τ_α}` fails
`MemLp _ (ENNReal.ofReal p) P`. -/
theorem not_memLp_azemaYorTerminal_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ α p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) (hα_ge : p / (p - 1) ≤ α) :
    ¬ MemLp (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω) (ENNReal.ofReal p) P := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα : 1 < α := ((one_lt_div hp1).mpr (by linarith)).trans_le hα_ge
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hr_le_p : α / (α - 1) ≤ p := (div_le_iff₀ hα1).mpr (by linarith [(div_le_iff₀ hp1).mp hα_ge])
  have hlaw := hW.hasLaw_azemaYorTerminal hcont h0 hx₀ hα
  intro hmem
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hint_norm : Integrable
      (fun ω ↦ ‖x₀ + W ((azemaYorStoppingTime W x₀ α ω).untopD 0) ω‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hmap_int : Integrable (fun x : ℝ ↦ ‖x‖ ^ p) (paretoMeasure (x₀ / α) (α / (α - 1))) := by
    rw [← hlaw.map_eq]; exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mpr hint_norm
  have hrpow_int : Integrable (fun x : ℝ ↦ x ^ p) (paretoMeasure (x₀ / α) (α / (α - 1))) :=
    hmap_int.congr ((ae_paretoMeasure_mem_Ici _ _).mono fun x hx ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_pos ((div_pos hx₀ hα0).trans_le hx)])
  linarith [(integrable_rpow_paretoMeasure_iff (div_pos hx₀ hα0) (div_pos hα0 hα1) p).mp hrpow_int]

/-- At the critical ratio `α = p / (p - 1)`, `x₀ + W_{τ_α}` fails `MemLp _ (ENNReal.ofReal p) P`. -/
theorem not_memLp_azemaYorTerminal_critical (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ p : ℝ} (hx₀ : 0 < x₀) (hp : 1 < p) :
    ¬ MemLp (fun ω ↦ x₀ + W ((azemaYorStoppingTime W x₀ (p / (p - 1)) ω).untopD 0) ω)
        (ENNReal.ofReal p) P :=
  hW.not_memLp_azemaYorTerminal_of_le hcont h0 hx₀ hp le_rfl

end CriticalWitness

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section WienerWitness

/-- **Concrete Wiener-space witness for Azéma–Yor stopping** on `ℕ → C(unitInterval, ℝ)` under
`stdWienerInfinitePi`. -/
theorem exists_gluedWiener_azemaYor_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      stdWienerInfinitePi {ω | azemaYorStoppingTime gluedWienerProcess 1 2 ω < ⊤} = 1 ∧
      HasLaw (fun ω ↦ 1 + gluedWienerProcess
          ((azemaYorStoppingTime gluedWienerProcess 1 2 ω).untopD 0) ω)
        (paretoMeasure (1 / 2) 2) stdWienerInfinitePi ∧
      MemLp (fun ω ↦ 1 + gluedWienerProcess
          ((azemaYorStoppingTime gluedWienerProcess 1 (3 / 2) ω).untopD 0) ω)
        (ENNReal.ofReal 2) stdWienerInfinitePi ∧
      (eLpNorm (fun ω ↦ 1 + gluedWienerProcess
          ((azemaYorStoppingTime gluedWienerProcess 1 (3 / 2) ω).untopD 0) ω)
        (ENNReal.ofReal 2) stdWienerInfinitePi).toReal = √(4 / 3) ∧
      ¬ MemLp (fun ω ↦ 1 + gluedWienerProcess
          ((azemaYorStoppingTime gluedWienerProcess 1 2 ω).untopD 0) ω)
        (ENNReal.ofReal 2) stdWienerInfinitePi := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess; have h0 := gluedWienerProcess_zero
  have h12 : (1 : ℝ) < 3 / 2 := by norm_num
  have h32_lt : (3 / 2 : ℝ) < 2 / (2 - 1) := by norm_num
  refine ⟨inferInstance,
    hfilt.prob_azemaYorStoppingTime_lt_top hcont h0 one_pos (by norm_num), ?_,
    hfilt.memLp_azemaYorTerminal hcont h0 one_pos one_lt_two h12.le h32_lt, ?_, ?_⟩
  · simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using
      hfilt.hasLaw_azemaYorTerminal hcont h0 one_pos one_lt_two
  · rw [hfilt.eLpNorm_azemaYorTerminal hcont h0 one_pos one_lt_two h12.le h32_lt,
      Real.sqrt_eq_rpow]
    congr 1; norm_num
  · simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using
      hfilt.not_memLp_azemaYorTerminal_critical hcont h0 one_pos one_lt_two

end WienerWitness

end ProbabilityTheory

end
