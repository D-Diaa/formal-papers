/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BohlPerron.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Exponential Stability, the Bohl--Perron Theorem, and Forcing Inheritance

Develops uniform exponential stability, the Bohl--Perron theorem, and unit-interval forcing
inheritance for nonautonomous bounded-delay linear Carathéodory functional differential equations
$x'(t) = L(t) x + f(t)$ on arbitrary real normed and Banach spaces $E$.

## Main declarations

* Uniform exponential stability: `ODE.IsDelayLinearUES`, `ODE.isDelayLinearUES_def`,
  `ODE.isDelayLinearUES_iff`, `ODE.IsDelayLinearUES.mono`, `ODE.IsDelayLinearUES.tendsto_zero`.
* Bohl--Perron theorem: `ODE.isDelayLinearUES_of_forall_bounded`,
  `ODE.isDelayLinearUES_of_forall_bounded_of_aestronglyMeasurable`,
  `ODE.isDelayLinearUES_of_forall_memLp_top`,
  `ODE.isDelayLinearUES_of_forall_memLp_top_of_stronglyMeasurable`.
* Unit-interval forcing inheritance: `ODE.delayLinearSol_bounded_of_integral_unit_bounded`,
  `ODE.delayLinearSol_integral_unit_bounded_of_integral_unit_bounded`,
  `ODE.delayLinearSol_bounded_of_bounded`,
  `ODE.delayLinearSol_tendsto_zero_of_integral_unit_tendsto_zero`,
  `ODE.delayLinearSol_tendsto_zero_of_tendsto_zero`, `ODE.delayLinearSol_forcing_inheritance`.
* Non-vacuity and sharpness witnesses: `ODE.neg_id_isDelayLinearUES`,
  `ODE.exists_delayLinearUES_forcing_witness`, `ODE.zero_not_isDelayLinearUES`,
  `ODE.zero_unbounded_forcing_witness`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ODE

/-! ### Uniform exponential stability -/

section UniformExponentialStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A delay operator `L` with delay `τ` is **uniformly exponentially stable** (`IsDelayLinearUES`)
if there exist `H > 0` and `ν > 0` such that every homogeneous solution starting at any `t₀ ≥ 0`
from a strongly measurable bounded initial history `φ` bounded by `Φ₀ ≥ 0` on `[t₀ - τ, t₀]`
satisfies `‖x t‖ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀` for all `t ≥ t₀`. -/
@[expose] def IsDelayLinearUES (L : ℝ → (ℝ → E) → E) (τ : ℝ) : Prop :=
  ∃ H > 0, ∃ ν > 0, ∀ t₀ ≥ (0 : ℝ), ∀ φ x : ℝ → E, ∀ Φ₀ ≥ (0 : ℝ),
    StronglyMeasurable φ → (∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) →
    (∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) → IsDelayLinearSolFrom L φ 0 t₀ x →
    ∀ t ≥ t₀, ‖x t‖ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀

/-- Definitional unfolding of `ODE.IsDelayLinearUES`. -/
theorem isDelayLinearUES_def (L : ℝ → (ℝ → E) → E) (τ : ℝ) :
    IsDelayLinearUES L τ =
      (∃ H > 0, ∃ ν > 0, ∀ t₀ ≥ (0 : ℝ), ∀ φ x : ℝ → E, ∀ Φ₀ ≥ (0 : ℝ),
        StronglyMeasurable φ → (∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) →
        (∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) → IsDelayLinearSolFrom L φ 0 t₀ x →
        ∀ t ≥ t₀, ‖x t‖ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀) := rfl

@[simp, grind =]
theorem isDelayLinearUES_iff (L : ℝ → (ℝ → E) → E) (τ : ℝ) :
    IsDelayLinearUES L τ ↔
      (∃ H > 0, ∃ ν > 0, ∀ t₀ ≥ (0 : ℝ), ∀ φ x : ℝ → E, ∀ Φ₀ ≥ (0 : ℝ),
        StronglyMeasurable φ → (∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) →
        (∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) → IsDelayLinearSolFrom L φ 0 t₀ x →
        ∀ t ≥ t₀, ‖x t‖ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀) := Iff.rfl

/-- Monotonicity of `ODE.IsDelayLinearUES` with respect to enlarging the delay window `τ ≤ τ'`. -/
theorem IsDelayLinearUES.mono {L : ℝ → (ℝ → E) → E} {τ τ' : ℝ}
    (hUES : IsDelayLinearUES L τ) (hτ : τ ≤ τ') : IsDelayLinearUES L τ' := by
  obtain ⟨H, hH, ν, hν, hbound⟩ := hUES
  refine ⟨H, hH, ν, hν, fun t₀ ht₀ φ x Φ₀ hΦ₀ hφ_m hφ_b hΦ₀_le hx t ht ↦
    hbound t₀ ht₀ φ x Φ₀ hΦ₀ hφ_m hφ_b ?_ hx t ht⟩
  exact fun s hs ↦ hΦ₀_le s ⟨by linarith [hs.1], hs.2⟩

/-- Every homogeneous solution of a uniformly exponentially stable equation decays to `0` at `+∞`.
-/
theorem IsDelayLinearUES.tendsto_zero {L : ℝ → (ℝ → E) → E} {τ : ℝ}
    (hUES : IsDelayLinearUES L τ) {φ x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hx : IsDelayLinearSolFrom L φ 0 t₀ x) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨H, _, ν, hν, hbound⟩ := hUES
  obtain ⟨C, hC⟩ := hφ_b
  let Φ₀ : ℝ := max C 0
  have hΦ₀_le : ∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀ :=
    fun s hs ↦ (hC s hs.2).trans (le_max_left C 0)
  have harg : Tendsto (fun t : ℝ ↦ -ν * (t - t₀)) atTop atBot :=
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun t ht ↦ by linarith⟩).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hν)
  have hlim : Tendsto (fun t : ℝ ↦ H * Real.exp (-ν * (t - t₀)) * Φ₀) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_exp_atBot.comp harg).const_mul H).mul_const Φ₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact hbound t₀ ht₀ φ x Φ₀ (le_max_right C 0) hφ_m ⟨C, hC⟩ hΦ₀_le hx t ht

end UniformExponentialStability

/-! ### Closed Graph uniform $L^\infty$ bound and the Bohl--Perron theorem -/

section BohlPerronNormHelpers

private lemma exp_mul_sub_acOn (c t₀ a b : ℝ) (hc : 0 ≤ c) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (c * (s - t₀))) a b := by
  have hconv : Convex ℝ (uIcc a b) := convex_Icc _ _
  let C : ℝ≥0 := ⟨c * Real.exp (c * (b - t₀)), mul_nonneg hc (Real.exp_nonneg _)⟩
  refine LipschitzOnWith.absolutelyContinuousOnInterval (hconv.lipschitzOnWith_of_nnNorm_deriv_le
    (fun s _ ↦ ((hasDerivAt_id' s).sub_const t₀).const_mul c |>.exp.differentiableAt)
    (C := C) fun s hs ↦ ?_)
  rw [uIcc_of_le hab] at hs
  have hd : HasDerivAt (fun r ↦ Real.exp (c * (r - t₀))) (c * Real.exp (c * (s - t₀))) s := by
    simpa only [mul_one, mul_comm] using (((hasDerivAt_id' s).sub_const t₀).const_mul c).exp
  rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv,
    Real.norm_of_nonneg (mul_nonneg hc (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t₀) hc)) hc

variable {E : Type*} [NormedAddCommGroup E]

private lemma zero_mem_bdd_history (t₀ : ℝ) : ∃ C : ℝ, ∀ s ≤ t₀, ‖(0 : ℝ → E) s‖ ≤ C :=
  ⟨0, fun _ _ ↦ by simp⟩

private lemma exists_stronglyMeasurable_bdd_on_Icc_ae {f : ℝ → E} {a b K : ℝ}
    (hf_ae : AEStronglyMeasurable f (volume.restrict (Ici a))) (hK : 0 ≤ K)
    (hf_bnd : ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ K) :
    ∃ g : ℝ → E, StronglyMeasurable g ∧ (∀ t : ℝ, ‖g t‖ ≤ K) ∧
      (∀ t ∉ Icc a b, g t = 0) ∧ g =ᵐ[volume.restrict (Icc a b)] f := by
  let fsm : ℝ → E := hf_ae.mk f
  have hfsm_m : StronglyMeasurable fsm := hf_ae.stronglyMeasurable_mk
  let S : Set ℝ := Icc a b ∩ {t : ℝ | ‖fsm t‖ ≤ K}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_le hfsm_m.norm.measurable measurable_const)
  refine ⟨S.indicator fsm, hfsm_m.indicator hS_meas, fun t ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · by_cases hmem : t ∈ S
    · rw [indicator_of_mem hmem]; exact hmem.2
    · rw [indicator_of_notMem hmem, norm_zero]; exact hK
  · exact indicator_of_notMem (fun (h : t ∈ Icc a b ∩ {r : ℝ | ‖fsm r‖ ≤ K}) ↦ ht h.1) _
  · have hsub : f =ᵐ[volume.restrict (Icc a b)] fsm :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hf_ae.ae_eq_mk
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsub, hf_bnd] with t ht hfeq hfb
    have hfeq' : f t = hf_ae.mk f t := hfeq
    have hmem : t ∈ S := ⟨ht, show ‖hf_ae.mk f t‖ ≤ K by rw [← hfeq']; exact hfb⟩
    exact (indicator_of_mem hmem (hf_ae.mk f)).trans hfeq'.symm

private lemma exists_stronglyMeasurable_bdd_on_Ici_ae {f : ℝ → E} {a K : ℝ}
    (hf_ae : AEStronglyMeasurable f (volume.restrict (Ici a))) (hK : 0 ≤ K)
    (hf_bnd : ∀ᵐ t ∂volume.restrict (Ici a), ‖f t‖ ≤ K) :
    ∃ g : ℝ → E, StronglyMeasurable g ∧ (∀ t : ℝ, ‖g t‖ ≤ K) ∧
      g =ᵐ[volume.restrict (Ici a)] f := by
  let fsm : ℝ → E := hf_ae.mk f
  have hfsm_m : StronglyMeasurable fsm := hf_ae.stronglyMeasurable_mk
  let S : Set ℝ := {t : ℝ | ‖fsm t‖ ≤ K}
  have hS_meas : MeasurableSet S := measurableSet_le hfsm_m.norm.measurable measurable_const
  refine ⟨S.indicator fsm, hfsm_m.indicator hS_meas, fun t ↦ ?_, ?_⟩
  · by_cases hmem : t ∈ S
    · rw [indicator_of_mem hmem]; exact hmem
    · rw [indicator_of_notMem hmem, norm_zero]; exact hK
  · filter_upwards [hf_ae.ae_eq_mk, hf_bnd] with t hfeq hfb
    have hfeq' : f t = hf_ae.mk f t := hfeq
    have hmem : t ∈ S := show ‖hf_ae.mk f t‖ ≤ K by rw [← hfeq']; exact hfb
    exact (indicator_of_mem hmem (hf_ae.mk f)).trans hfeq'.symm

private lemma ae_norm_le_lp_norm {f : Lp E ∞ (volume.restrict (Ici (0 : ℝ)))} :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖f t‖ ≤ ‖f‖ := by
  have hlt : eLpNorm (⇑f) ∞ (volume.restrict (Ici (0 : ℝ))) < ∞ := Lp.eLpNorm_lt_top f
  have hess : eLpNormEssSup (⇑f) (volume.restrict (Ici (0 : ℝ))) = ENNReal.ofReal ‖f‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), Lp.norm_def,
      ENNReal.ofReal_toReal hlt.ne]
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := volume.restrict (Ici (0 : ℝ)))] with t ht
  rwa [hess, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at ht

private lemma integrableOn_Icc_of_lp_Ici (f : Lp E ∞ (volume.restrict (Ici (0 : ℝ))))
    (t₁ : ℝ) : IntegrableOn (⇑f) (Icc 0 t₁) := by
  refine (integrableOn_const (C := ‖f‖) (hs := measure_Icc_lt_top.ne)).mono'
    ((Lp.stronglyMeasurable f).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  exact ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self ae_norm_le_lp_norm

end BohlPerronNormHelpers

section BohlPerronSolHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma congr_forcing_ae {L : ℝ → (ℝ → E) → E} {φ f₁ f₂ x : ℝ → E} {t₀ : ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ici t₀)] f₂) (hx : IsDelayLinearSolFrom L φ f₁ t₀ x) :
    IsDelayLinearSolFrom L φ f₂ t₀ x := by
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.ae_hasDerivAt, hf] with t hd heq
  rwa [← heq]

private lemma bounded_Iic_of_isDelayLinearSolFrom {L : ℝ → (ℝ → E) → E} {φ f x : ℝ → E}
    {t₀ s : ℝ} (hφ_b : ∃ C : ℝ, ∀ r ≤ t₀, ‖φ r‖ ≤ C)
    (hx : IsDelayLinearSolFrom L φ f t₀ x) : ∃ C : ℝ, ∀ r ≤ s, ‖x r‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hφ_b
  obtain ⟨C₁, hC₁⟩ := hx.locallyBounded ⟨C₀, hC₀⟩ t₀ (max t₀ s)
  refine ⟨max C₀ C₁, fun r hr ↦ ?_⟩
  by_cases hrt₀ : r ≤ t₀
  · rw [hx.eq_of_le hrt₀]; exact (hC₀ r hrt₀).trans (le_max_left C₀ C₁)
  · exact (hC₁ r ⟨(not_le.mp hrt₀).le, hr.trans (le_max_right t₀ s)⟩).trans (le_max_right C₀ C₁)

private lemma isDelayLinearSolFrom_shift {L : ℝ → (ℝ → E) → E} {φ f x : ℝ → E} {t₀ s : ℝ}
    (hs : t₀ ≤ s) (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    IsDelayLinearSolFrom L x f s x := by
  refine ⟨fun _ _ ↦ rfl, fun t₁ ht₁ ↦ ?_,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) hx.ae_hasDerivAt⟩
  have hsub : uIcc s t₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le ht₁, uIcc_of_le (hs.trans ht₁)]
    exact Icc_subset_Icc_left hs
  exact (hx.acOn (hs.trans ht₁)).mono hsub

end BohlPerronSolHelpers

section BohlPerronCutoff

private noncomputable def bpCutoff (t₀ t : ℝ) : ℝ :=
  if t ≤ t₀ then 0 else if t ≤ t₀ + 1 then 3 * (t - t₀) ^ 2 - 2 * (t - t₀) ^ 3 else 1

private noncomputable def bpCutoffDeriv (t₀ t : ℝ) : ℝ :=
  if t ≤ t₀ then 0 else if t ≤ t₀ + 1 then 6 * (t - t₀) * (1 - (t - t₀)) else 0

private lemma bpCutoff_eq_zero {t₀ t : ℝ} (ht : t ≤ t₀) : bpCutoff t₀ t = 0 := by
  simp [bpCutoff, ht]

private lemma bpCutoff_eq_one {t₀ t : ℝ} (ht : t₀ + 1 ≤ t) : bpCutoff t₀ t = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [bpCutoff, show ¬ t₀ + 1 ≤ t₀ by linarith]; norm_num
  · simp [bpCutoff, show ¬ t ≤ t₀ by linarith, show ¬ t ≤ t₀ + 1 by linarith]

private lemma bpCutoff_nonneg (t₀ t : ℝ) : 0 ≤ bpCutoff t₀ t := by
  dsimp only [bpCutoff]; split_ifs with h1 h2
  · exact le_rfl
  · have : 0 ≤ t - t₀ := by linarith
    have : t - t₀ ≤ 1 := by linarith
    nlinarith [sq_nonneg (t - t₀)]
  · exact zero_le_one

private lemma bpCutoff_le_one (t₀ t : ℝ) : bpCutoff t₀ t ≤ 1 := by
  dsimp only [bpCutoff]; split_ifs with h1 h2
  · exact zero_le_one
  · have : 0 ≤ t - t₀ := by linarith
    have : t - t₀ ≤ 1 := by linarith
    nlinarith [sq_nonneg (1 - (t - t₀))]
  · exact le_rfl

private lemma bpCutoffDeriv_nonneg (t₀ t : ℝ) : 0 ≤ bpCutoffDeriv t₀ t := by
  dsimp only [bpCutoffDeriv]; split_ifs with h1 h2
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  · exact le_rfl

private lemma bpCutoffDeriv_le (t₀ t : ℝ) : bpCutoffDeriv t₀ t ≤ 3 / 2 := by
  dsimp only [bpCutoffDeriv]; split_ifs
  · norm_num
  · nlinarith [sq_nonneg (t - t₀ - 1 / 2)]
  · norm_num

private lemma hasDerivAt_bpCutoff (t₀ t : ℝ) :
    HasDerivAt (bpCutoff t₀) (bpCutoffDeriv t₀ t) t := by
  let p : ℝ → ℝ := fun s ↦ 3 * (s - t₀) ^ 2 - 2 * (s - t₀) ^ 3
  have hp_d (s : ℝ) : HasDerivAt p (6 * (s - t₀) * (1 - (s - t₀))) s := by
    have hd := (hasDerivAt_id' s).sub_const t₀
    exact (((hd.pow 2).const_mul 3).sub ((hd.pow 3).const_mul 2)).congr_deriv (by ring)
  have hp_eqOn : EqOn (bpCutoff t₀) p (Icc t₀ (t₀ + 1)) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp [bpCutoff, p]
    · simp [bpCutoff, p, not_le.mpr hgt, hs.2]
  rcases lt_trichotomy t t₀ with ht1 | ht1 | ht1
  · rw [show bpCutoffDeriv t₀ t = 0 by simp [bpCutoffDeriv, ht1.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht1) fun _ hs ↦ bpCutoff_eq_zero (le_of_lt hs))
  · rw [ht1, show bpCutoffDeriv t₀ t₀ = 0 by simp [bpCutoffDeriv]]
    have hL : HasDerivWithinAt (bpCutoff t₀) 0 (Iic t₀) t₀ :=
      (hasDerivWithinAt_const t₀ (Iic t₀) (0 : ℝ)).congr (fun _ hs ↦ bpCutoff_eq_zero hs)
        (bpCutoff_eq_zero le_rfl)
    have hR : HasDerivWithinAt (bpCutoff t₀) 0 (Ici t₀) t₀ := by
      have hp0 := ((hp_d t₀).hasDerivWithinAt (s := Ici t₀))
      rw [show (6 : ℝ) * (t₀ - t₀) * (1 - (t₀ - t₀)) = 0 by ring] at hp0
      have hsub : Icc t₀ (t₀ + 1) ∈ 𝓝[Ici t₀] t₀ :=
        mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, by norm_num, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
      exact hp0.congr_of_eventuallyEq (eventually_of_mem hsub fun _ hs ↦ hp_eqOn hs)
        ((bpCutoff_eq_zero le_rfl).trans (by dsimp only [p]; ring))
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hL.union hR)
  · rcases lt_trichotomy t (t₀ + 1) with ht2 | ht2 | ht2
    · rw [show bpCutoffDeriv t₀ t = 6 * (t - t₀) * (1 - (t - t₀)) by
        simp [bpCutoffDeriv, not_le.mpr ht1, ht2.le]]
      exact (hp_d t).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht1 ht2) fun _ hs ↦ hp_eqOn ⟨hs.1.le, hs.2.le⟩)
    · rw [ht2, show bpCutoffDeriv t₀ (t₀ + 1) = 0 by
        simp [bpCutoffDeriv, show ¬ t₀ + 1 ≤ t₀ by linarith]]
      have hL : HasDerivWithinAt (bpCutoff t₀) 0 (Iic (t₀ + 1)) (t₀ + 1) := by
        have hp1 := ((hp_d (t₀ + 1)).hasDerivWithinAt (s := Iic (t₀ + 1)))
        rw [show (6 : ℝ) * (t₀ + 1 - t₀) * (1 - (t₀ + 1 - t₀)) = 0 by ring] at hp1
        have hsub : Icc t₀ (t₀ + 1) ∈ 𝓝[Iic (t₀ + 1)] (t₀ + 1) :=
          mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, by norm_num, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        exact hp1.congr_of_eventuallyEq (eventually_of_mem hsub fun _ hs ↦ hp_eqOn hs)
          ((bpCutoff_eq_one le_rfl).trans (by dsimp only [p]; ring))
      have hR : HasDerivWithinAt (bpCutoff t₀) 0 (Ici (t₀ + 1)) (t₀ + 1) :=
        (hasDerivWithinAt_const (t₀ + 1) (Ici (t₀ + 1)) (1 : ℝ)).congr
          (fun _ hs ↦ bpCutoff_eq_one hs) (bpCutoff_eq_one le_rfl)
      exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hL.union hR)
    · rw [show bpCutoffDeriv t₀ t = 0 by
        simp [bpCutoffDeriv, show ¬ t ≤ t₀ by linarith, show ¬ t ≤ t₀ + 1 by linarith]]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht2) fun _ hs ↦ bpCutoff_eq_one (le_of_lt hs))

private lemma lipschitzWith_bpCutoff (t₀ : ℝ) : LipschitzWith (3 / 2) (bpCutoff t₀) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_bpCutoff t₀ t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_bpCutoff t₀ t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
    (bpCutoffDeriv_nonneg t₀ t)]
  exact bpCutoffDeriv_le t₀ t

private lemma cutoff_zero_history_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ x : ℝ → E} {t₀ Φ₀ : ℝ} (ht₀ : 0 ≤ t₀) (hφ_m : StronglyMeasurable φ)
    (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) (hΦ₀_nn : 0 ≤ Φ₀)
    (hΦ₀ : ∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) (hx : IsDelayLinearSolFrom L φ 0 t₀ x) :
    let y : ℝ → E := fun t ↦ bpCutoff t₀ t • x t
    let C_cut : ℝ := (3 / 2 + 2 * M) * Real.exp (M * (1 + τ))
    ∃ g : ℝ → E, StronglyMeasurable g ∧ (∀ t : ℝ, ‖g t‖ ≤ C_cut * Φ₀) ∧
      (∀ t ∉ Icc t₀ (t₀ + 1 + τ), g t = 0) ∧ IsDelayLinearSolFrom L 0 g t₀ y := by
  intro y C_cut
  have hy_m : StronglyMeasurable y :=
    (lipschitzWith_bpCutoff t₀).continuous.stronglyMeasurable.smul (hx.stronglyMeasurable hφ_m)
  have hy_b : ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖y s‖ ≤ C := fun a b ↦ by
    obtain ⟨C, hC⟩ := hx.locallyBounded hφ_b a b
    exact ⟨max C 0, fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg (bpCutoff_nonneg t₀ s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bpCutoff_le_one t₀ s)).trans
        ((hC s hs).trans (le_max_left C 0))⟩
  let g_raw : ℝ → E := fun t ↦ bpCutoffDeriv t₀ t • x t + bpCutoff t₀ t • L t x - L t y
  have hg_raw_ae : AEStronglyMeasurable g_raw (volume.restrict (Ici t₀)) := by
    have hηd : Measurable (bpCutoffDeriv t₀) := Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic ((measurable_const.mul (measurable_id.sub_const t₀)).mul
        (measurable_const.sub (measurable_id.sub_const t₀))) measurable_const)
    have hη : Measurable (bpCutoff t₀) := (lipschitzWith_bpCutoff t₀).continuous.measurable
    have hx_ae : AEStronglyMeasurable x (volume.restrict (Ici t₀)) :=
      (hx.stronglyMeasurable hφ_m).aestronglyMeasurable
    exact ((hηd.aestronglyMeasurable.smul hx_ae).add (hη.aestronglyMeasurable.smul
      (hL.aestronglyMeasurable ht₀ (hx.stronglyMeasurable hφ_m)
        (hx.locallyBounded hφ_b)))).sub (hL.aestronglyMeasurable ht₀ hy_m hy_b)
  have hx_gron : ∀ s ∈ Icc (t₀ - τ) (t₀ + 1 + τ),
      ‖x s‖ ≤ Φ₀ * Real.exp (M * (1 + τ)) := fun s hs ↦ by
    by_cases hst₀ : s ≤ t₀
    · rw [hx.eq_of_le hst₀]
      exact (hΦ₀ s ⟨hs.1, hst₀⟩).trans (le_mul_of_one_le_right hΦ₀_nn
        (Real.one_le_exp (mul_nonneg hL.bound_nonneg (by linarith [hL.tau_nonneg]))))
    · have hgr := norm_le_gronwall_of_isDelayLinearSolFrom_at hL ht₀ hφ_m hφ_b
        (fun _ _ ↦ integrableOn_zero) hx hΦ₀_nn hΦ₀ (not_le.mp hst₀).le
      simp only [norm_zero, intervalIntegral.integral_zero, add_zero] at hgr
      exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL.bound_nonneg)) hΦ₀_nn)
  have hg_bnd : ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + 1 + τ)), ‖g_raw t‖ ≤ C_cut * Φ₀ := by
    have hae := ae_restrict_of_ae_restrict_of_subset (s := Icc t₀ (t₀ + 1 + τ)) (t := Ici 0)
      (fun _ h ↦ ht₀.trans h.1) hL.ae_norm_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hnorm
    have hB : 0 ≤ Φ₀ * Real.exp (M * (1 + τ)) := mul_nonneg hΦ₀_nn (Real.exp_nonneg _)
    have hLxt : ‖L t x‖ ≤ M * (Φ₀ * Real.exp (M * (1 + τ))) :=
      hnorm x _ hB fun s hs ↦ hx_gron s ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
    have hLyt : ‖L t y‖ ≤ M * (Φ₀ * Real.exp (M * (1 + τ))) :=
      hnorm y _ hB fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (bpCutoff_nonneg t₀ s)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (bpCutoff_le_one t₀ s)).trans
          (hx_gron s ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩)
    have h1 : ‖bpCutoffDeriv t₀ t • x t‖ ≤ (3 / 2) * (Φ₀ * Real.exp (M * (1 + τ))) := by
      rw [norm_smul, Real.norm_of_nonneg (bpCutoffDeriv_nonneg t₀ t)]
      exact mul_le_mul (bpCutoffDeriv_le t₀ t)
        (hx_gron t ⟨by linarith [ht.1, hL.tau_nonneg], ht.2⟩) (norm_nonneg _) (by norm_num)
    have h2 : ‖bpCutoff t₀ t • L t x‖ ≤ M * (Φ₀ * Real.exp (M * (1 + τ))) := by
      rw [norm_smul, Real.norm_of_nonneg (bpCutoff_nonneg t₀ t)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bpCutoff_le_one t₀ t)).trans hLxt
    calc ‖g_raw t‖ ≤ ‖bpCutoffDeriv t₀ t • x t‖ + ‖bpCutoff t₀ t • L t x‖ + ‖L t y‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C_cut * Φ₀ := by dsimp only [C_cut]; linarith
  obtain ⟨g, hg_m, hg_bnd_all, hg_supp, hg_ae⟩ := exists_stronglyMeasurable_bdd_on_Icc_ae
    hg_raw_ae (mul_nonneg (mul_nonneg (by linarith [hL.bound_nonneg]) (Real.exp_nonneg _))
      hΦ₀_nn) hg_bnd
  refine ⟨g, hg_m, hg_bnd_all, hg_supp, fun t ht ↦ by simp [y, bpCutoff_eq_zero ht],
    fun _ ht₁ ↦ (((lipschitzWith_bpCutoff t₀).lipschitzOnWith).absolutelyContinuousOnInterval).smul
      (hx.acOn ht₁), ?_⟩
  have hsub_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), t ∈ Icc t₀ (t₀ + 1 + τ) → g t = g_raw t := by
    rw [← ae_restrict_iff' measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self]
    exact hg_ae
  have hcongr_tail : ∀ᵐ t ∂volume.restrict (Ici t₀),
      t₀ + 1 + τ < t → L t y + g t = L t y + g_raw t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₀)
      hL.congr_ae] with t hcongr hgt
    obtain ⟨Bx, hBx⟩ := hx.locallyBounded hφ_b (t - τ) t
    have hLyx : L t y = L t x := (hcongr x y (hx.stronglyMeasurable hφ_m) hy_m ⟨Bx, hBx⟩
      fun s hs ↦ by simp [y, bpCutoff_eq_one (by linarith [hs.1] : t₀ + 1 ≤ s)]).symm
    have hg0 : g t = 0 := hg_supp t (fun h ↦ by linarith [h.2])
    have hd0 : bpCutoffDeriv t₀ t = 0 := by
      simp [bpCutoffDeriv, show ¬ t ≤ t₀ by linarith [hL.tau_nonneg],
        show ¬ t ≤ t₀ + 1 by linarith [hL.tau_nonneg]]
    simp [g_raw, hg0, hd0, bpCutoff_eq_one (by linarith [hL.tau_nonneg] : t₀ + 1 ≤ t), hLyx]
  filter_upwards [ae_restrict_mem measurableSet_Ici, hx.ae_hasDerivAt, hsub_ae, hcongr_tail]
    with t ht hd heq_icc heq_tail
  simp only [Pi.zero_apply, add_zero] at hd
  have hdy : HasDerivAt y (L t y + g_raw t) t :=
    ((hasDerivAt_bpCutoff t₀ t).smul hd).congr_deriv (by dsimp only [g_raw]; abel)
  by_cases hle : t ≤ t₀ + 1 + τ
  · rwa [heq_icc ⟨ht, hle⟩]
  · rwa [heq_tail (not_le.mp hle)]

end BohlPerronCutoff

section BohlPerronProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_uniform_zero_history_bound
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (h_bdd : ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E, StronglyMeasurable f →
      (∃ K : ℝ, ∀ t ≥ t₀, ‖f t‖ ≤ K) → IsDelayLinearSolFrom L 0 f t₀ x →
      ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B) :
    ∃ K_bp ≥ (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E, StronglyMeasurable f →
      ∀ K ≥ (0 : ℝ), (∀ t ≥ t₀, ‖f t‖ ≤ K) → IsDelayLinearSolFrom L 0 f t₀ x →
      ∀ t ≥ t₀, ‖x t‖ ≤ K_bp * K := by
  let μ₀ : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  have h1top : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
  let solOfLp (F : Lp E ∞ μ₀) : ℝ → E :=
    delayLinearSol hL le_rfl stronglyMeasurable_zero (zero_mem_bdd_history 0)
      fun t₁ _ ↦ integrableOn_Icc_of_lp_Ici F t₁
  have hsol_spec (F : Lp E ∞ μ₀) : IsDelayLinearSolFrom L 0 (⇑F) 0 (solOfLp F) :=
    delayLinearSol_spec hL le_rfl stronglyMeasurable_zero (zero_mem_bdd_history 0) _
  have hsol_bdd (F : Lp E ∞ μ₀) : ∃ B : ℝ, ∀ t ≥ (0 : ℝ), ‖solOfLp F t‖ ≤ B := by
    obtain ⟨f_rep, hf_m, hf_bnd, hf_ae⟩ := exists_stronglyMeasurable_bdd_on_Ici_ae
      (Lp.aestronglyMeasurable F) (norm_nonneg F) ae_norm_le_lp_norm
    exact h_bdd 0 le_rfl f_rep (solOfLp F) hf_m ⟨‖F‖, fun t _ ↦ hf_bnd t⟩
      (congr_forcing_ae hf_ae.symm (hsol_spec F))
  let solMap (F : Lp E ∞ μ₀) : Ici (0 : ℝ) →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici (0 : ℝ) ↦ solOfLp F t.1)
      ((hsol_spec F).continuousOn.domRestrict) (hsol_bdd F).choose
      fun t ↦ (hsol_bdd F).choose_spec t.1 t.2
  have hsol_add (F G : Lp E ∞ μ₀) : solOfLp (F + G) = solOfLp F + solOfLp G := by
    have hadd := (hsol_spec F).add hL le_rfl stronglyMeasurable_zero (zero_mem_bdd_history 0)
      stronglyMeasurable_zero (zero_mem_bdd_history 0) (hsol_spec G)
    rw [add_zero] at hadd
    exact (eq_delayLinearSol_of_isDelayLinearSolFrom hL le_rfl stronglyMeasurable_zero
      (zero_mem_bdd_history 0) _ (congr_forcing_ae (Lp.coeFn_add F G).symm hadd)).symm
  have hsol_smul (c : ℝ) (F : Lp E ∞ μ₀) : solOfLp (c • F) = c • solOfLp F := by
    have hsm := (hsol_spec F).smul hL c
    rw [smul_zero] at hsm
    exact (eq_delayLinearSol_of_isDelayLinearSolFrom hL le_rfl stronglyMeasurable_zero
      (zero_mem_bdd_history 0) _ (congr_forcing_ae (Lp.coeFn_smul c F).symm hsm)).symm
  let solLin : Lp E ∞ μ₀ →ₗ[ℝ] (Ici (0 : ℝ) →ᵇ E) :=
    { toFun := solMap
      map_add' := fun F G ↦ BoundedContinuousFunction.ext fun t ↦ by
        change solOfLp (F + G) t.1 = solOfLp F t.1 + solOfLp G t.1; rw [hsol_add]; rfl
      map_smul' := fun c F ↦ BoundedContinuousFunction.ext fun t ↦ by
        change solOfLp (c • F) t.1 = c • solOfLp F t.1; rw [hsol_smul]; rfl }
  have hgraph : ∀ (u : ℕ → Lp E ∞ μ₀) (F : Lp E ∞ μ₀) (y : Ici (0 : ℝ) →ᵇ E),
      Tendsto u atTop (𝓝 F) → Tendsto (solLin ∘ u) atTop (𝓝 y) → y = solLin F := by
    intro u F y hu hy; ext t
    have hlim_y : Tendsto (fun n ↦ (solLin (u n)) t) atTop (𝓝 (y t)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun _ ↦ BoundedContinuousFunction.dist_coe_le_dist t)
        (tendsto_iff_dist_tendsto_zero.mp hy))
    have hlim_F : Tendsto (fun n ↦ (solLin (u n)) t) atTop (𝓝 ((solLin F) t)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun n ↦
        ((t : ℝ) * Real.exp (M * (t : ℝ))) * ‖u n - F‖) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_)
      · rw [dist_eq_norm]
        change ‖solOfLp (u n) t.1 - solOfLp F t.1‖ ≤ ((t : ℝ) * Real.exp (M * (t : ℝ))) * ‖u n - F‖
        have hdiff : solOfLp (u n) - solOfLp F = solOfLp (u n - F) := by
          have h1 := hsol_add (u n - F) F; rw [sub_add_cancel] at h1; rw [h1]; abel
        have hgron := norm_le_gronwall_of_isDelayLinearSolFrom_at hL le_rfl stronglyMeasurable_zero
          (zero_mem_bdd_history 0) (fun t₁ _ ↦ integrableOn_Icc_of_lp_Ici (u n - F) t₁)
          (hsol_spec (u n - F)) le_rfl (fun _ _ ↦ by simp) (mem_Ici.mp t.2)
        have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), ‖(u n - F) s‖ ≤ (t : ℝ) * ‖u n - F‖ := by
          have hae := ae_restrict_of_ae_restrict_of_subset (s := Icc 0 (t : ℝ)) (t := Ici 0)
            (fun _ h ↦ h.1) (ae_norm_le_lp_norm (f := u n - F))
          have hi1 : IntervalIntegrable (fun s ↦ ‖(u n - F) s‖) volume 0 (t : ℝ) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (mem_Ici.mp t.2)).mpr
              (integrableOn_Icc_of_lp_Ici (u n - F) (t : ℝ)).norm
          simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
            intervalIntegral.integral_mono_ae_restrict (mem_Ici.mp t.2) hi1 intervalIntegrable_const
              hae
        calc ‖solOfLp (u n) t.1 - solOfLp F t.1‖ = ‖solOfLp (u n - F) t.1‖ := by
              rw [← Pi.sub_apply, hdiff]
          _ ≤ (0 + ∫ s in (0 : ℝ)..(t : ℝ), ‖(u n - F) s‖) * Real.exp (M * ((t : ℝ) - 0)) := hgron
          _ ≤ ((t : ℝ) * Real.exp (M * (t : ℝ))) * ‖u n - F‖ := by
              rw [zero_add, sub_zero]
              exact (mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg _)).trans_eq (by ring)
      · simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr hu)).const_mul ((t : ℝ) * Real.exp (M * (t : ℝ)))
    exact tendsto_nhds_unique hlim_y hlim_F
  let T : Lp E ∞ μ₀ →L[ℝ] (Ici (0 : ℝ) →ᵇ E) := ContinuousLinearMap.ofSeqClosedGraph hgraph
  refine ⟨‖T‖, norm_nonneg T, fun t₀ ht₀ f x hf_m K hK hf_bnd hx t ht ↦ ?_⟩
  let f_ext : ℝ → E := (Ioi t₀).indicator f
  have hf_ext_m : StronglyMeasurable f_ext := hf_m.indicator measurableSet_Ioi
  have hf_ext_bnd : ∀ r : ℝ, ‖f_ext r‖ ≤ K := fun r ↦ by
    by_cases hr : t₀ < r
    · simpa [f_ext, hr] using hf_bnd r hr.le
    · simpa [f_ext, hr] using hK
  have hF_mem : MemLp f_ext ∞ μ₀ :=
    memLp_top_of_bound hf_ext_m.aestronglyMeasurable K (Eventually.of_forall hf_ext_bnd)
  let F : Lp E ∞ μ₀ := hF_mem.toLp f_ext
  have hF_norm : ‖F‖ ≤ K := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hK ?_
    rw [eLpNorm_exponent_top hf_ext_m.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hf_ext_bnd)
  have hf_ext_ae_t₀ : f_ext =ᵐ[volume.restrict (Ici t₀)] f := by
    have hdiff : ∀ᵐ r ∂volume.restrict (Ici t₀), r ≠ t₀ := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ici]
      exact measure_mono_null inter_subset_left (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ici, hdiff] with r hr hne
    exact indicator_of_mem (lt_of_le_of_ne hr (Ne.symm hne)) f
  let y : ℝ → E := solOfLp F
  have hy_sol0 : IsDelayLinearSolFrom L 0 f_ext 0 y :=
    congr_forcing_ae hF_mem.coeFn_toLp (hsol_spec F)
  have hy_init : ∀ r ≤ t₀, y r = 0 := fun r hr ↦ by
    by_cases hr0 : r ≤ 0
    · exact hy_sol0.eq_of_le hr0
    · have hae0 : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t₀), ‖f_ext s‖ = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp only [f_ext]; rw [indicator_of_notMem (not_lt.mpr hs.2), norm_zero]
      have hf_zero : ∫ s in (0 : ℝ)..t₀, ‖f_ext s‖ = 0 := by
        rw [intervalIntegral.integral_of_le ht₀,
          setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Ioc).mp hae0)]
      have hgr := norm_le_gronwall_of_isDelayLinearSolFrom hL le_rfl stronglyMeasurable_zero
        (zero_mem_bdd_history 0) (fun _ _ ↦ (integrableOn_const (C := K)
          (hs := measure_Icc_lt_top.ne)).mono' (hf_ext_m.aestronglyMeasurable.mono_measure
            Measure.restrict_le_self) (Eventually.of_forall hf_ext_bnd))
        hy_sol0 le_rfl (fun _ _ ↦ by simp) r ⟨(not_le.mp hr0).le, hr⟩
      simp only [zero_add, hf_zero, zero_mul] at hgr
      exact norm_le_zero_iff.mp hgr
  have hy_sol_t₀ : IsDelayLinearSolFrom L 0 f t₀ y := by
    refine congr_forcing_ae hf_ext_ae_t₀ ⟨hy_init, fun t₁ ht₁ ↦ ?_,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₀) hy_sol0.ae_hasDerivAt⟩
    exact (hy_sol0.acOn (ht₀.trans ht₁)).mono
      (by rw [uIcc_of_le ht₁, uIcc_of_le (ht₀.trans ht₁)]; exact Icc_subset_Icc_left ht₀)
  have hf_int_t₀ : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁) := fun _ _ ↦
    (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne)).mono'
      (hf_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hf_bnd s hs.1)
  have hy_eq_x : y = x := by
    rw [eq_delayLinearSol_of_isDelayLinearSolFrom hL ht₀ stronglyMeasurable_zero
      (zero_mem_bdd_history t₀) hf_int_t₀ hy_sol_t₀,
      eq_delayLinearSol_of_isDelayLinearSolFrom hL ht₀ stronglyMeasurable_zero
      (zero_mem_bdd_history t₀) hf_int_t₀ hx]
  have hcoe : (T F) ⟨t, ht₀.trans ht⟩ = x t := by
    change (solMap F) ⟨t, ht₀.trans ht⟩ = x t
    simp [solMap, y, hy_eq_x]
  calc ‖x t‖ = ‖(T F) ⟨t, ht₀.trans ht⟩‖ := by rw [hcoe]
    _ ≤ ‖T‖ * ‖F‖ := ((T F).norm_coe_le_norm _).trans (T.le_opNorm F)
    _ ≤ ‖T‖ * K := mul_le_mul_of_nonneg_left hF_norm (norm_nonneg T)

private lemma exp_tilt_bound_on_Icc
    {L : ℝ → (ℝ → E) → E} {τ M K_bp ν : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hν_pos : 0 < ν) (hcontr_half : K_bp * (ν + M * (Real.exp (ν * τ) - 1)) ≤ 1 / 2)
    (h_unif : ∀ t₀ ≥ (0 : ℝ), ∀ g w : ℝ → E, StronglyMeasurable g → ∀ G ≥ (0 : ℝ),
      (∀ t ≥ t₀, ‖g t‖ ≤ G) → IsDelayLinearSolFrom L 0 g t₀ w → ∀ t ≥ t₀, ‖w t‖ ≤ K_bp * G)
    {x g : ℝ → E} {t₀ Φ₀ C_cut T₁ : ℝ} (ht₀ : 0 ≤ t₀) (hT₁ : t₀ ≤ T₁)
    (hΦ₀_nn : 0 ≤ Φ₀) (hCcut_nn : 0 ≤ C_cut)
    (hg_m : StronglyMeasurable g) (hg_bnd : ∀ t : ℝ, ‖g t‖ ≤ C_cut * Φ₀)
    (hg_supp : ∀ t ∉ Icc t₀ (t₀ + 1 + τ), g t = 0)
    (hy_sol : IsDelayLinearSolFrom L 0 g t₀ (fun s ↦ bpCutoff t₀ s • x s)) :
    ∀ s ∈ Icc t₀ T₁, ‖Real.exp (ν * (s - t₀)) • (bpCutoff t₀ s • x s)‖ ≤
      2 * K_bp * Real.exp (ν * (1 + τ)) * C_cut * Φ₀ := by
  let y : ℝ → E := fun s ↦ bpCutoff t₀ s • x s
  let z : ℝ → E := fun s ↦ Real.exp (ν * (s - t₀)) • y s
  have hz_init : ∀ s ≤ t₀, z s = 0 := fun s hs ↦ by simp [z, y, bpCutoff_eq_zero hs]
  have hz_cont : ContinuousOn z (Ici t₀) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.smul
      hy_sol.continuousOn
  have hz_m : StronglyMeasurable z :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).stronglyMeasurable.smul
      (hy_sol.stronglyMeasurable stronglyMeasurable_zero)
  have hz_b : ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖z s‖ ≤ C := fun a b ↦ by
    obtain ⟨Cy, hCy⟩ := hy_sol.locallyBounded (zero_mem_bdd_history t₀) a b
    exact ⟨Real.exp (ν * (max b t₀ - t₀)) * max Cy 0, fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hs.2.trans (le_max_left b t₀)) t₀) hν_pos.le))
        ((hCy s hs).trans (le_max_left Cy 0)) (norm_nonneg _) (Real.exp_nonneg _)⟩
  let f_tilt : ℝ → E := fun s ↦
    ν • z s + (Real.exp (ν * (s - t₀)) • L s y - L s z) + Real.exp (ν * (s - t₀)) • g s
  have hf_tilt_ae : AEStronglyMeasurable f_tilt (volume.restrict (Ici t₀)) := by
    have hexp_m : Measurable (fun s ↦ Real.exp (ν * (s - t₀))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).measurable
    have hz_ae : AEStronglyMeasurable z (volume.restrict (Ici t₀)) :=
      hz_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hg_ae : AEStronglyMeasurable g (volume.restrict (Ici t₀)) :=
      hg_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    exact ((hz_ae.const_smul ν).add ((hexp_m.aestronglyMeasurable.smul
      (hL.aestronglyMeasurable ht₀ (hy_sol.stronglyMeasurable stronglyMeasurable_zero)
        (hy_sol.locallyBounded (zero_mem_bdd_history t₀)))).sub
      (hL.aestronglyMeasurable ht₀ hz_m hz_b))).add (hexp_m.aestronglyMeasurable.smul hg_ae)
  let Z : ℝ := sSup ((fun u ↦ ‖z u‖) '' Icc t₀ T₁)
  have hZ_bdd : BddAbove ((fun u ↦ ‖z u‖) '' Icc t₀ T₁) :=
    isCompact_Icc.bddAbove_image (hz_cont.norm.mono Icc_subset_Ici_self)
  have hZ_nn : 0 ≤ Z := (norm_nonneg (z t₀)).trans (le_csSup hZ_bdd ⟨t₀, ⟨le_rfl, hT₁⟩, rfl⟩)
  have hz_le_Z : ∀ u ∈ Icc t₀ T₁, ‖z u‖ ≤ Z := fun u hu ↦ le_csSup hZ_bdd ⟨u, hu, rfl⟩
  let B : ℝ := (ν + M * (Real.exp (ν * τ) - 1)) * Z + Real.exp (ν * (1 + τ)) * C_cut * Φ₀
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (add_nonneg hν_pos.le (mul_nonneg hL.bound_nonneg
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hν_pos.le hL.tau_nonneg))))) hZ_nn)
    (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hCcut_nn) hΦ₀_nn)
  have hf_tilt_bnd : ∀ᵐ s ∂volume.restrict (Icc t₀ T₁), ‖f_tilt s‖ ≤ B := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset (s := Icc t₀ T₁) (t := Ici 0)
      (fun _ h ↦ ht₀.trans h.1) hL.ae_map_sub
    have hae_norm := ae_restrict_of_ae_restrict_of_subset (s := Icc t₀ T₁) (t := Ici 0)
      (fun _ h ↦ ht₀.trans h.1) hL.ae_norm_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_sub, hae_norm] with s hs hsub hnorm
    have h1 : ‖ν • z s‖ ≤ ν * Z := by
      rw [norm_smul, Real.norm_of_nonneg hν_pos.le]
      exact mul_le_mul_of_nonneg_left (hz_le_Z s hs) hν_pos.le
    have h2 : ‖Real.exp (ν * (s - t₀)) • L s y - L s z‖ ≤
        M * (Real.exp (ν * τ) - 1) * Z := by
      let w : ℝ → E := Real.exp (ν * (s - t₀)) • y
      obtain ⟨Cw, hCw⟩ := hy_sol.locallyBounded (zero_mem_bdd_history t₀) (s - τ) s
      have hw_b : ∃ C : ℝ, ∀ r ∈ Icc (s - τ) s, ‖w r‖ ≤ C :=
        ⟨Real.exp (ν * (s - t₀)) * max Cw 0, fun r hr ↦ by
          simp only [w, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left ((hCw r hr).trans (le_max_left _ _))
            (Real.exp_nonneg _)⟩
      obtain ⟨Bz, hBz⟩ := hz_b (s - τ) s
      rw [← hL.map_smul s (Real.exp (ν * (s - t₀))) y, ← hsub w z
        ((hy_sol.stronglyMeasurable stronglyMeasurable_zero).const_smul _) hz_m hw_b ⟨Bz, hBz⟩]
      refine (hnorm (w - z) ((Real.exp (ν * τ) - 1) * Z) (mul_nonneg (sub_nonneg.mpr
        (Real.one_le_exp (mul_nonneg hν_pos.le hL.tau_nonneg))) hZ_nn) fun r hr ↦ ?_).trans_eq
        (by ring)
      by_cases hrt₀ : r ≤ t₀
      · simp only [Pi.sub_apply, w, Pi.smul_apply, z, y, bpCutoff_eq_zero hrt₀, zero_smul,
          smul_zero, sub_self, norm_zero]
        exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hν_pos.le hL.tau_nonneg))) hZ_nn
      · have hexp_eq : (w - z) r = (Real.exp (ν * (s - r)) - 1) • z r := by
          calc (w - z) r = Real.exp (ν * (s - t₀)) • y r - z r := rfl
            _ = (Real.exp (ν * (s - r)) * Real.exp (ν * (r - t₀))) • y r - z r := by
                rw [← Real.exp_add, show ν * (s - r) + ν * (r - t₀) = ν * (s - t₀) by ring]
            _ = Real.exp (ν * (s - r)) • z r - z r := by
                simp only [z, y, smul_smul, mul_assoc]
            _ = (Real.exp (ν * (s - r)) - 1) • z r := by rw [sub_smul, one_smul]
        rw [hexp_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hν_pos.le (sub_nonneg.mpr hr.2))))]
        exact mul_le_mul (sub_le_sub_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [hr.1] : s - r ≤ τ) hν_pos.le)) 1)
          (hz_le_Z r ⟨(not_le.mp hrt₀).le, hr.2.trans hs.2⟩) (norm_nonneg _)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hν_pos.le hL.tau_nonneg)))
    have h3 : ‖Real.exp (ν * (s - t₀)) • g s‖ ≤ Real.exp (ν * (1 + τ)) * C_cut * Φ₀ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      by_cases hs_supp : s ∈ Icc t₀ (t₀ + 1 + τ)
      · exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [hs_supp.2] : s - t₀ ≤ 1 + τ) hν_pos.le)) (hg_bnd s) (norm_nonneg _)
          (Real.exp_nonneg _)).trans_eq (by ring)
      · simp only [hg_supp s hs_supp, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hCcut_nn) hΦ₀_nn
    calc ‖f_tilt s‖ ≤ ‖ν • z s‖ + ‖Real.exp (ν * (s - t₀)) • L s y - L s z‖ +
          ‖Real.exp (ν * (s - t₀)) • g s‖ := (norm_add_le _ _).trans (add_le_add
          (norm_add_le _ _) le_rfl)
      _ ≤ B := by dsimp only [B]; linarith
  obtain ⟨f_trunc, hft_m, hft_bnd, _, hft_ae⟩ :=
    exists_stronglyMeasurable_bdd_on_Icc_ae hf_tilt_ae hB_nn hf_tilt_bnd
  have hft_int : ∀ t₂ : ℝ, t₀ ≤ t₂ → IntegrableOn f_trunc (Icc t₀ t₂) := fun _ _ ↦
    (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      (hft_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall hft_bnd)
  let w : ℝ → E := delayLinearSol hL ht₀ stronglyMeasurable_zero (zero_mem_bdd_history t₀) hft_int
  have hw_sol :=
    delayLinearSol_spec hL ht₀ stronglyMeasurable_zero (zero_mem_bdd_history t₀) hft_int
  have hw_unif := h_unif t₀ ht₀ f_trunc w hft_m B hB_nn (fun s _ ↦ hft_bnd s) hw_sol
  obtain ⟨x_loc, _, _, _, hx_loc_uniq⟩ := existsUnique_on_Icc_of_isDelayCaratheodoryLinearOp hL ht₀
    hT₁ stronglyMeasurable_zero (zero_mem_bdd_history t₀) hft_int
  have hw_eq_loc : EqOn w x_loc (Iic T₁) :=
    hx_loc_uniq w hw_sol.1 (hw_sol.continuousOn.mono Icc_subset_Ici_self)
      (hw_sol.stronglyMeasurable stronglyMeasurable_zero)
      (hw_sol.locallyBounded (zero_mem_bdd_history t₀))
      fun s hs ↦ delayLinearSol_eq_integral hL ht₀ stronglyMeasurable_zero
        (zero_mem_bdd_history t₀) hft_int hs.1
  have hz_deriv_trunc : ∀ᵐ s ∂volume.restrict (Icc t₀ T₁), HasDerivAt z (L s z + f_trunc s) s := by
    have hz_d := ae_restrict_of_ae_restrict_of_subset (s := Icc t₀ T₁) (t := Ici t₀)
      (fun _ h ↦ h.1) hy_sol.ae_hasDerivAt
    filter_upwards [hz_d, hft_ae] with s hdy heq
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (ν * (r - t₀))) (ν * Real.exp (ν * (s - t₀))) s := by
      simpa only [mul_one, mul_comm] using (((hasDerivAt_id' s).sub_const t₀).const_mul ν).exp
    rw [heq]
    refine (hexp_d.smul hdy).congr_deriv ?_
    change Real.exp (ν * (s - t₀)) • (L s y + g s) + (ν * Real.exp (ν * (s - t₀))) • y s =
      L s z + f_tilt s
    dsimp only [f_tilt, z]
    rw [smul_add, ← smul_smul ν (Real.exp (ν * (s - t₀))) (y s)]
    abel
  have hz_int_trunc : ∀ s ∈ Icc t₀ T₁, z s = 0 + ∫ r in t₀..s, (L r z + f_trunc r) := by
    have hz_ac : AbsolutelyContinuousOnInterval z t₀ T₁ :=
      (exp_mul_sub_acOn ν t₀ t₀ T₁ hν_pos.le hT₁).smul (hy_sol.acOn hT₁)
    have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT₁ ((hL.integrableOn_Icc ht₀ hz_m hz_b).add (hft_int T₁ hT₁))).mp
      ⟨hz_ac, hz_deriv_trunc⟩
    intro s hs
    simpa only [hz_init t₀ le_rfl, Pi.add_apply] using heq s hs
  have hz_eq_loc : EqOn z x_loc (Iic T₁) :=
    hx_loc_uniq z hz_init (hz_cont.mono Icc_subset_Ici_self) hz_m hz_b hz_int_trunc
  have hZ_le_KB : Z ≤ K_bp * B := csSup_le ⟨‖z t₀‖, t₀, ⟨le_rfl, hT₁⟩, rfl⟩ fun _ ⟨s, hs, hse⟩ ↦
    hse ▸ by
      have hzw : z s = w s := (hz_eq_loc hs.2).trans (hw_eq_loc hs.2).symm
      dsimp only; rw [hzw]; exact hw_unif s hs.1
  have hZ_le : Z ≤ 2 * K_bp * Real.exp (ν * (1 + τ)) * C_cut * Φ₀ := by
    have h1 : K_bp * B ≤ (1 / 2) * Z + K_bp * (Real.exp (ν * (1 + τ)) * C_cut * Φ₀) := by
      dsimp only [B]; rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hcontr_half hZ_nn) le_rfl
    linarith [hZ_le_KB.trans h1]
  exact fun s hs ↦ (hz_le_Z s hs).trans hZ_le

private lemma exp_tilt_bound
    {L : ℝ → (ℝ → E) → E} {τ M K_bp : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hK_bp : 0 ≤ K_bp)
    (h_unif : ∀ t₀ ≥ (0 : ℝ), ∀ g w : ℝ → E, StronglyMeasurable g → ∀ G ≥ (0 : ℝ),
      (∀ t ≥ t₀, ‖g t‖ ≤ G) → IsDelayLinearSolFrom L 0 g t₀ w → ∀ t ≥ t₀, ‖w t‖ ≤ K_bp * G) :
    ∃ H > 0, ∃ ν > 0, ∀ t₀ ≥ (0 : ℝ), ∀ φ x : ℝ → E, ∀ Φ₀ ≥ (0 : ℝ),
      StronglyMeasurable φ → (∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) →
      (∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) → IsDelayLinearSolFrom L φ 0 t₀ x →
      ∀ t ≥ t₀, ‖x t‖ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀ := by
  let ν : ℝ := min (1 / (τ + 1)) (1 / (2 * (K_bp + 1) * (1 + Real.exp 1 * M * τ)))
  have hτ1 : 0 < τ + 1 := by linarith [hL.tau_nonneg]
  have hMτ_nn : 0 ≤ Real.exp 1 * M * τ :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) hL.bound_nonneg) hL.tau_nonneg
  have h1Mτ_pos : 0 < 1 + Real.exp 1 * M * τ := by linarith
  have hden : 0 < 2 * (K_bp + 1) * (1 + Real.exp 1 * M * τ) := by positivity
  have hν_pos : 0 < ν := lt_min (one_div_pos.mpr hτ1) (one_div_pos.mpr hden)
  have hντ : ν * τ ≤ 1 := by
    calc ν * τ ≤ (1 / (τ + 1)) * τ := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.tau_nonneg
      _ = τ / (τ + 1) := by ring
      _ ≤ 1 := (div_le_one hτ1).mpr (by linarith)
  have hexp_sub : Real.exp (ν * τ) - 1 ≤ ν * τ * Real.exp 1 := by
    have h1 : 1 - ν * τ ≤ Real.exp (-(ν * τ)) := by linarith [Real.add_one_le_exp (-(ν * τ))]
    have h2 : (1 - ν * τ) * Real.exp (ν * τ) ≤ 1 := by
      calc (1 - ν * τ) * Real.exp (ν * τ) ≤ Real.exp (-(ν * τ)) * Real.exp (ν * τ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact (by linarith : Real.exp (ν * τ) - 1 ≤ ν * τ * Real.exp (ν * τ)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hντ) (mul_nonneg hν_pos.le hL.tau_nonneg))
  have hcontr_half : K_bp * (ν + M * (Real.exp (ν * τ) - 1)) ≤ 1 / 2 := by
    have h_inner : ν + M * (Real.exp (ν * τ) - 1) ≤ ν * (1 + Real.exp 1 * M * τ) := by
      nlinarith [hL.bound_nonneg, hexp_sub]
    have h_mul : (K_bp + 1) * (1 + Real.exp 1 * M * τ) * ν ≤ 1 / 2 := by
      calc (K_bp + 1) * (1 + Real.exp 1 * M * τ) * ν
        _ ≤ (K_bp + 1) * (1 + Real.exp 1 * M * τ) *
            (1 / (2 * (K_bp + 1) * (1 + Real.exp 1 * M * τ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (by linarith) h1Mτ_pos.le)
        _ = 1 / 2 := by field_simp [show K_bp + 1 ≠ 0 by linarith, h1Mτ_pos.ne']
    exact (mul_le_mul (by linarith) h_inner
      (add_nonneg hν_pos.le (mul_nonneg hL.bound_nonneg (sub_nonneg.mpr (Real.one_le_exp
        (mul_nonneg hν_pos.le hL.tau_nonneg))))) (by linarith)).trans
      ((by ring : (K_bp + 1) * (ν * (1 + Real.exp 1 * M * τ)) =
        (K_bp + 1) * (1 + Real.exp 1 * M * τ) * ν) ▸ h_mul)
  let C_cut : ℝ := (3 / 2 + 2 * M) * Real.exp (M * (1 + τ))
  let C_z : ℝ := 2 * K_bp * Real.exp (ν * (1 + τ)) * C_cut
  let H : ℝ := max (max C_z (Real.exp M * Real.exp ν)) 1
  refine ⟨H, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ν, hν_pos,
    fun t₀ ht₀ φ x Φ₀ hΦ₀_nn hφ_m hφ_b hΦ₀ hx t ht ↦ ?_⟩
  obtain ⟨g, hg_m, hg_bnd, hg_supp, hy_sol⟩ :=
    cutoff_zero_history_solution hL ht₀ hφ_m hφ_b hΦ₀_nn hΦ₀ hx
  by_cases ht1 : t₀ + 1 ≤ t
  · have hCcut_nn : 0 ≤ C_cut := mul_nonneg (by linarith [hL.bound_nonneg]) (Real.exp_nonneg _)
    have hz_t := exp_tilt_bound_on_Icc hL hν_pos hcontr_half h_unif ht₀ ht hΦ₀_nn
      hCcut_nn hg_m hg_bnd hg_supp hy_sol t ⟨ht, le_rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), bpCutoff_eq_one ht1, one_smul] at hz_t
    have hxt_le : ‖x t‖ ≤ C_z * Real.exp (-ν * (t - t₀)) * Φ₀ := by
      have hmul := mul_le_mul_of_nonneg_left hz_t (Real.exp_nonneg (-ν * (t - t₀)))
      have hcancel : Real.exp (-ν * (t - t₀)) * (Real.exp (ν * (t - t₀)) * ‖x t‖) = ‖x t‖ := by
        rw [← mul_assoc, ← Real.exp_add, show -ν * (t - t₀) + ν * (t - t₀) = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcancel] at hmul; exact hmul.trans_eq (by dsimp only [C_z]; ring)
    exact hxt_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)) hΦ₀_nn)
  · have hlt : t < t₀ + 1 := not_le.mp ht1
    have hgr := norm_le_gronwall_of_isDelayLinearSolFrom_at hL ht₀ hφ_m hφ_b
      (fun _ _ ↦ integrableOn_zero) hx hΦ₀_nn hΦ₀ ht
    simp only [norm_zero, intervalIntegral.integral_zero, add_zero] at hgr
    have hM_le : Real.exp (M * (t - t₀)) ≤ Real.exp M :=
      Real.exp_le_exp.mpr (by nlinarith [hL.bound_nonneg])
    have hν_le : 1 ≤ Real.exp ν * Real.exp (-ν * (t - t₀)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hν_pos])
    calc ‖x t‖ ≤ Φ₀ * Real.exp M := hgr.trans (mul_le_mul_of_nonneg_left hM_le hΦ₀_nn)
      _ = (Real.exp M * 1) * Φ₀ := by ring
      _ ≤ (Real.exp M * (Real.exp ν * Real.exp (-ν * (t - t₀)))) * Φ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν_le (Real.exp_nonneg _)) hΦ₀_nn
      _ = (Real.exp M * Real.exp ν) * Real.exp (-ν * (t - t₀)) * Φ₀ := by ring
      _ ≤ H * Real.exp (-ν * (t - t₀)) * Φ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)) hΦ₀_nn

end BohlPerronProof

section BohlPerronTheorems

private lemma norm_le_bdd_of_memLp_top_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {t₀ : ℝ} (hx_cont : ContinuousOn x (Ici t₀))
    (hx_lp : MemLp x ∞ (volume.restrict (Ici t₀))) :
    ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B := by
  let B : ℝ := ENNReal.toReal (eLpNorm x ∞ (volume.restrict (Ici t₀)))
  refine ⟨B, fun t ht ↦ ?_⟩
  by_contra hlt
  have hB_lt : B < ‖x t‖ := not_le.mp hlt
  obtain ⟨δ, hδ, huc⟩ := Metric.continuousWithinAt_iff.mp (hx_cont.norm t ht) ((‖x t‖ - B) / 2)
    (by linarith)
  have hsub : Ico t (t + δ) ⊆ Ici t₀ ∩ {s : ℝ | B < ‖x s‖} := fun s hs ↦ ⟨ht.trans hs.1, by
    have hdist_norm := huc (ht.trans hs.1) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist_norm
    change B < ‖x s‖
    linarith [hdist_norm.2]⟩
  have hmeas_pos : 0 < (volume.restrict (Ici t₀)) (Ico t (t + δ)) := by
    rw [Measure.restrict_apply' measurableSet_Ici,
      inter_eq_left.mpr (Ico_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)),
      Real.volume_Ico, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hδ
  have hmeas_zero : (volume.restrict (Ici t₀)) {s : ℝ | B < ‖x s‖} = 0 := by
    have hess : eLpNormEssSup x (volume.restrict (Ici t₀)) = ENNReal.ofReal B := by
      rw [← eLpNorm_exponent_top hx_lp.aestronglyMeasurable,
        ENNReal.ofReal_toReal hx_lp.eLpNorm_lt_top.ne]
    have hae : ∀ᵐ s ∂volume.restrict (Ici t₀), ‖x s‖ ≤ B := by
      filter_upwards [ae_le_eLpNormEssSup (f := x) (μ := volume.restrict (Ici t₀))] with s hs
      rwa [hess, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hs
    simpa only [ae_iff, not_le] using hae
  exact hmeas_pos.not_ge ((measure_mono hsub).trans ((measure_mono inter_subset_right).trans
    hmeas_zero.le))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bohl--Perron theorem (bounded forcing form):** on a real Banach space `E`, if `L` is a
delay Carathéodory linear operator and every zero-history solution starting at any `t₀ ≥ 0`
driven by a strongly measurable uniformly bounded forcing `f` on `[t₀, ∞)` stays bounded on
`[t₀, ∞)`, then `L` is uniformly exponentially stable (`IsDelayLinearUES L τ`). -/
theorem isDelayLinearUES_of_forall_bounded
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (h_bdd : ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E, StronglyMeasurable f →
      (∃ K : ℝ, ∀ t ≥ t₀, ‖f t‖ ≤ K) → IsDelayLinearSolFrom L 0 f t₀ x →
      ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B) :
    IsDelayLinearUES L τ := by
  obtain ⟨K_bp, hK_bp, h_unif⟩ := exists_uniform_zero_history_bound hL h_bdd
  exact exp_tilt_bound hL hK_bp h_unif

/-- **Bohl--Perron theorem (a.e. strongly measurable bounded forcing form).** -/
theorem isDelayLinearUES_of_forall_bounded_of_aestronglyMeasurable
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (h_bdd : ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E,
      AEStronglyMeasurable f (volume.restrict (Ici t₀)) →
      (∃ K : ℝ, ∀ t ≥ t₀, ‖f t‖ ≤ K) → IsDelayLinearSolFrom L 0 f t₀ x →
      ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B) :
    IsDelayLinearUES L τ :=
  isDelayLinearUES_of_forall_bounded hL fun t₀ ht₀ f x hf_m hf_b hx ↦
    h_bdd t₀ ht₀ f x hf_m.aestronglyMeasurable hf_b hx

/-- **Bohl--Perron theorem (`L^∞` strongly measurable forcing form):** if every zero-history
solution starting at `t₀ ≥ 0` with strongly measurable `f ∈ L^∞([t₀, ∞), E)` lies in
`L^∞([t₀, ∞), E)`, then `L` is uniformly exponentially stable. -/
theorem isDelayLinearUES_of_forall_memLp_top_of_stronglyMeasurable
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (h_lp : ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E, StronglyMeasurable f →
      MemLp f ∞ (volume.restrict (Ici t₀)) → IsDelayLinearSolFrom L 0 f t₀ x →
      MemLp x ∞ (volume.restrict (Ici t₀))) :
    IsDelayLinearUES L τ := by
  refine isDelayLinearUES_of_forall_bounded hL fun t₀ ht₀ f x hf_m ⟨K, hf_K⟩ hx ↦ ?_
  have hf_lp : MemLp f ∞ (volume.restrict (Ici t₀)) :=
    memLp_top_of_bound hf_m.aestronglyMeasurable K
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hf_K s hs)
  exact norm_le_bdd_of_memLp_top_continuousOn_Ici hx.continuousOn (h_lp t₀ ht₀ f x hf_m hf_lp hx)

/-- **Bohl--Perron theorem (`L^∞` form):** on a real Banach space `E`, if every zero-history
solution starting at any `t₀ ≥ 0` with forcing `f ∈ L^∞([t₀, ∞), E)` belongs to `L^∞([t₀, ∞), E)`,
then `L` is uniformly exponentially stable (`IsDelayLinearUES L τ`). -/
theorem isDelayLinearUES_of_forall_memLp_top
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (h_lp : ∀ t₀ ≥ (0 : ℝ), ∀ f x : ℝ → E, MemLp f ∞ (volume.restrict (Ici t₀)) →
      IsDelayLinearSolFrom L 0 f t₀ x → MemLp x ∞ (volume.restrict (Ici t₀))) :
    IsDelayLinearUES L τ :=
  isDelayLinearUES_of_forall_memLp_top_of_stronglyMeasurable hL fun t₀ ht₀ f x _ hf hx ↦
    h_lp t₀ ht₀ f x hf hx

end BohlPerronTheorems

/-! ### Unit-interval forcing inheritance -/

section ForcingInheritance

private lemma seq_bdd_of_step_half_add {M b : ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, M (k + 1) ≤ M k / 2 + b k) {B : ℝ} (hb_le : ∀ k, b k ≤ B) :
    ∀ k : ℕ, M k ≤ max (M 0) (2 * B) := by
  intro k
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hMmax : 0 ≤ max (M 0) (2 * B) := (hM_nn 0).trans (le_max_left _ _)
    calc M (k + 1) ≤ M k / 2 + b k := hstep k
      _ ≤ max (M 0) (2 * B) / 2 + B := add_le_add (div_le_div_of_nonneg_right ih (by norm_num))
          (hb_le k)
      _ ≤ max (M 0) (2 * B) := by linarith [le_max_right (M 0) (2 * B)]

private lemma seq_tendsto_zero_of_step_half_add {M b : ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, M (k + 1) ≤ M k / 2 + b k) (hb_lim : Tendsto b atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hb_lim (ε / 4) (by positivity)
  have hdec : ∀ n : ℕ, M (K₀ + n) ≤ (1 / 2 : ℝ) ^ n * M K₀ + ε / 2 := by
    intro n; induction n with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ n ih =>
      have hb_le : b (K₀ + n) ≤ ε / 4 := by
        have hdist := hK₀ (K₀ + n) (Nat.le_add_right K₀ n)
        rw [Real.dist_eq, sub_zero] at hdist; exact (le_abs_self _).trans hdist.le
      rw [← add_assoc]
      calc M (K₀ + n + 1) ≤ M (K₀ + n) / 2 + b (K₀ + n) := hstep (K₀ + n)
        _ ≤ ((1 / 2 : ℝ) ^ n * M K₀ + ε / 2) / 2 + ε / 4 :=
            add_le_add (div_le_div_of_nonneg_right ih (by norm_num)) hb_le
        _ = (1 / 2 : ℝ) ^ (n + 1) * M K₀ + ε / 2 := by ring
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * M K₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (M K₀)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨K₀ + N₁, fun k hk ↦ ?_⟩
  have hpow_lt := hN₁ (k - K₀) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (hM_nn K₀))] at hpow_lt
  have hmk := hdec (k - K₀)
  rw [Nat.add_sub_of_le (le_trans (Nat.le_add_right K₀ N₁) hk)] at hmk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn k)]
  linarith

private lemma mem_Icc_block_floor {t₀ t : ℝ} {T : ℕ} (hT1 : 1 ≤ T) (ht : t₀ ≤ t) :
    let k : ℕ := Nat.floor ((t - t₀) / (T : ℝ))
    t ∈ Icc (t₀ + (k : ℝ) * (T : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ) * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT1)
  have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hT_pos.le)
  have h2 := (Nat.lt_floor_add_one ((t - t₀) / (T : ℝ))).le
  rw [le_div_iff₀ hT_pos] at h1; rw [div_le_iff₀ hT_pos] at h2
  push_cast; exact ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma block_recurrence_of_isDelayLinearUES
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    ∃ (T : ℕ) (H : ℝ), 1 ≤ T ∧ 0 < H ∧
      let s : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * (T : ℝ)
      let M_seq : ℕ → ℝ := fun k ↦ sSup ((fun u ↦ ‖x u‖) '' Icc (s k - τ) (s k))
      let b_seq : ℕ → ℝ := fun k ↦
        Real.exp (M * (T : ℝ)) * ∑ j ∈ Finset.range T, ∫ r in (s k + j)..(s k + j + 1), ‖f r‖
      (∀ k : ℕ, 0 ≤ M_seq k) ∧ (∀ k : ℕ, 0 ≤ b_seq k) ∧
        (∀ k : ℕ, M_seq (k + 1) ≤ M_seq k / 2 + b_seq k) ∧
        (∀ k : ℕ, ∀ t ∈ Icc (s k) (s (k + 1)), ‖x t‖ ≤ H * M_seq k + b_seq k) := by
  obtain ⟨H, hH, ν, hν, hbound⟩ := hUES
  have hlim : Tendsto (fun n : ℕ ↦ H * Real.exp (-ν * ((n : ℝ) - τ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) - τ) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b + τ), fun n hn ↦ by
        have := (Nat.le_ceil (b + τ)).trans (Nat.cast_le (α := ℝ).mpr hn)
        linarith⟩
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hnat.const_mul_atTop_of_neg (neg_lt_zero.mpr hν))).const_mul H
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ τ ≤ (n : ℝ) ∧ H * Real.exp (-ν * ((n : ℝ) - τ)) ≤ 1 / 2 :=
    (eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop τ).and
      (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨T, hT1, hTτ, hT_half⟩ := hev.exists
  refine ⟨T, H, hT1, hH, ?_⟩
  intro s M_seq b_seq
  have hM_nn : ∀ k : ℕ, 0 ≤ M_seq k := fun k ↦ by
    obtain ⟨C, hC⟩ := hx.locallyBounded hφ_b (s k - τ) (s k)
    exact (norm_nonneg (x (s k))).trans (le_csSup ⟨C, by rintro _ ⟨u, hu, rfl⟩; exact hC u hu⟩
      ⟨s k, ⟨by linarith [hL.tau_nonneg], le_rfl⟩, rfl⟩)
  have hb_nn : ∀ k : ℕ, 0 ≤ b_seq k := fun k ↦ mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ intervalIntegral.integral_nonneg (by linarith)
      fun _ _ ↦ norm_nonneg _)
  have hsplit : ∀ k : ℕ, (M_seq (k + 1) ≤ M_seq k / 2 + b_seq k) ∧
      (∀ t ∈ Icc (s k) (s (k + 1)), ‖x t‖ ≤ H * M_seq k + b_seq k) := fun k ↦ by
    have hsk_t₀ : t₀ ≤ s k := by dsimp [s]; nlinarith
    have hsk_nn : 0 ≤ s k := ht₀.trans hsk_t₀
    have hsk_succ : s (k + 1) = s k + (T : ℝ) := by dsimp [s]; push_cast; ring
    have hx_m : StronglyMeasurable x := hx.stronglyMeasurable hφ_m
    have hx_b : ∃ C : ℝ, ∀ r ≤ s k, ‖x r‖ ≤ C := bounded_Iic_of_isDelayLinearSolFrom hφ_b hx
    have hf_sk : ∀ t₁ : ℝ, s k ≤ t₁ → IntegrableOn f (Icc (s k) t₁) := fun t₁ ht₁ ↦
      (hf t₁ (hsk_t₀.trans ht₁)).mono_set (Icc_subset_Icc_left hsk_t₀)
    let x_hom : ℝ → E := delayLinearSol hL hsk_nn hx_m hx_b (fun _ _ ↦ integrableOn_zero)
    let x_rem : ℝ → E := delayLinearSol hL hsk_nn stronglyMeasurable_zero
      (zero_mem_bdd_history (s k)) hf_sk
    have hx_hom_sol := delayLinearSol_spec hL hsk_nn hx_m hx_b (fun _ _ ↦ integrableOn_zero)
    have hx_rem_sol := delayLinearSol_spec hL hsk_nn stronglyMeasurable_zero
      (zero_mem_bdd_history (s k)) hf_sk
    have hx_decomp : x = x_hom + x_rem := by
      have hadd := hx_hom_sol.add hL hsk_nn hx_m hx_b stronglyMeasurable_zero
        (zero_mem_bdd_history (s k)) hx_rem_sol
      have hadd' : IsDelayLinearSolFrom L x f (s k) (x_hom + x_rem) := by
        rwa [show x + (0 : ℝ → E) = x from add_zero x,
          show (fun _ : ℝ ↦ (0 : E)) + f = f from funext fun _ ↦ zero_add _] at hadd
      rw [eq_delayLinearSol_of_isDelayLinearSolFrom hL hsk_nn hx_m hx_b hf_sk
        (isDelayLinearSolFrom_shift hsk_t₀ hx),
        eq_delayLinearSol_of_isDelayLinearSolFrom hL hsk_nn hx_m hx_b hf_sk hadd']
    have hM_le : ∀ u ∈ Icc (s k - τ) (s k), ‖x u‖ ≤ M_seq k := fun u hu ↦ by
      obtain ⟨C, hC⟩ := hx.locallyBounded hφ_b (s k - τ) (s k)
      exact le_csSup ⟨C, by rintro _ ⟨v, hv, rfl⟩; exact hC v hv⟩ ⟨u, hu, rfl⟩
    have hhom_le : ∀ t ≥ s k, ‖x_hom t‖ ≤ H * Real.exp (-ν * (t - s k)) * M_seq k :=
      fun t ht ↦ hbound (s k) hsk_nn x x_hom (M_seq k) (hM_nn k) hx_m hx_b hM_le hx_hom_sol t ht
    have hrem_int : ∫ r in (s k)..(s (k + 1)), ‖f r‖ =
        ∑ j ∈ Finset.range T, ∫ r in (s k + (j : ℝ))..(s k + (j : ℝ) + 1), ‖f r‖ := by
      let a : ℕ → ℝ := fun j ↦ s k + (j : ℝ)
      have ha_eq : (∑ j ∈ Finset.range T, ∫ r in a j..a (j + 1), ‖f r‖) =
          ∫ r in a 0..a T, ‖f r‖ := by
        refine intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ ?_
        have hj1 : a j ≤ a (j + 1) := by dsimp [a]; push_cast; linarith
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hj1).mpr
          ((hf (a (j + 1)) (hsk_t₀.trans (by dsimp [a]; linarith))).mono_set
            (Icc_subset_Icc_left (hsk_t₀.trans (by dsimp [a]; linarith)))).norm
      rw [show a 0 = s k by simp [a], show a T = s (k + 1) by dsimp [a]; rw [hsk_succ]] at ha_eq
      rw [← ha_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show a (j + 1) = s k + (j : ℝ) + 1 by dsimp [a]; push_cast; ring]
    have hrem_le : ∀ t ∈ Icc (s k) (s (k + 1)), ‖x_rem t‖ ≤ b_seq k := fun t ht ↦ by
      have hgr := norm_le_gronwall_of_isDelayLinearSolFrom hL hsk_nn stronglyMeasurable_zero
        (zero_mem_bdd_history (s k)) hf_sk hx_rem_sol le_rfl (fun _ _ ↦ by simp) t ht
      rw [zero_add, hrem_int] at hgr
      have hexp : Real.exp (M * (t - s k)) ≤ Real.exp (M * (T : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, hsk_succ])
          hL.bound_nonneg)
      exact hgr.trans ((mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun j _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)).trans_eq
        (mul_comm _ _))
    refine ⟨csSup_le ⟨‖x (s (k + 1))‖, s (k + 1), ⟨by linarith [hL.tau_nonneg], le_rfl⟩, rfl⟩
        fun _ ⟨t, ht, hte⟩ ↦ hte ▸ ?_, fun t ht ↦ ?_⟩
    · have ht_blk : t ∈ Icc (s k) (s (k + 1)) := ⟨by linarith [ht.1, hsk_succ], ht.2⟩
      have h2 : H * Real.exp (-ν * (t - s k)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (by linarith [ht.1, hsk_succ]) (neg_nonpos.mpr hν.le))) hH.le).trans hT_half
      calc ‖x t‖ ≤ ‖x_hom t‖ + ‖x_rem t‖ := by rw [hx_decomp, Pi.add_apply]; exact norm_add_le _ _
        _ ≤ M_seq k / 2 + b_seq k := add_le_add ((hhom_le t ht_blk.1).trans
            ((mul_le_mul_of_nonneg_right h2 (hM_nn k)).trans_eq (by ring))) (hrem_le t ht_blk)
    · have hexp1 : Real.exp (-ν * (t - s k)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (sub_nonneg.mpr ht.1))
      have hhom_blk : ‖x_hom t‖ ≤ H * M_seq k :=
        (hhom_le t ht.1).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp1 hH.le) (hM_nn k)).trans_eq (by ring))
      calc ‖x t‖ ≤ ‖x_hom t‖ + ‖x_rem t‖ := by rw [hx_decomp, Pi.add_apply]; exact norm_add_le _ _
        _ ≤ H * M_seq k + b_seq k := add_le_add hhom_blk (hrem_le t ht)
  exact ⟨hM_nn, hb_nn, fun k ↦ (hsplit k).1, fun k ↦ (hsplit k).2⟩

/-- **Forcing inheritance (boundedness branch):** if `L` is uniformly exponentially stable and
the unit-interval forcing integrals `∫ s in t..(t + 1), ‖f s‖` are uniformly bounded for `t ≥ t₀`,
then every solution starting at `t₀` is uniformly bounded on `[t₀, ∞)`. -/
theorem delayLinearSol_bounded_of_integral_unit_bounded
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hf_bdd : ∃ K : ℝ, ∀ t ≥ t₀, ∫ s in t..(t + 1), ‖f s‖ ≤ K) :
    ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B := by
  obtain ⟨K, hK⟩ := hf_bdd
  have hK_nn : 0 ≤ K :=
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _).trans (hK t₀ le_rfl)
  obtain ⟨T, H, hT1, hH, hM_nn, _, hstep, hblk⟩ :=
    block_recurrence_of_isDelayLinearUES hL hUES ht₀ hφ_m hφ_b hf hx
  let B_f : ℝ := Real.exp (M * (T : ℝ)) * ((T : ℝ) * K)
  have hb_le : ∀ k : ℕ, Real.exp (M * (T : ℝ)) *
      ∑ j ∈ Finset.range T, ∫ r in (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ))..
        (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ) + 1), ‖f r‖ ≤ B_f := fun k ↦ by
    have hsum_le : (∑ j ∈ Finset.range T, ∫ r in (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ))..
        (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ) + 1), ‖f r‖) ≤ (T : ℝ) * K := by
      calc (∑ j ∈ Finset.range T, ∫ r in (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ))..
            (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ) + 1), ‖f r‖)
        _ ≤ ∑ _j ∈ Finset.range T, K := Finset.sum_le_sum fun j _ ↦
            hK (t₀ + (k : ℝ) * (T : ℝ) + (j : ℝ)) (by nlinarith)
        _ = (T : ℝ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
  have hM_bdd := seq_bdd_of_step_half_add hM_nn hstep hb_le
  let M₀ := sSup ((fun u ↦ ‖x u‖) '' Icc (t₀ + (0 : ℕ) * (T : ℝ) - τ) (t₀ + (0 : ℕ) * (T : ℝ)))
  refine ⟨H * max M₀ (2 * B_f) + B_f, fun t ht ↦ ?_⟩
  exact (hblk (Nat.floor ((t - t₀) / (T : ℝ))) t (mem_Icc_block_floor hT1 ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hM_bdd _) hH.le) (hb_le _))

/-- **Forcing inheritance (asymptotic decay branch):** if `L` is uniformly exponentially stable and
`∫ s in t..(t + 1), ‖f s‖ → 0` as `t → +∞`, then `x t → 0` as `t → +∞`. -/
theorem delayLinearSol_tendsto_zero_of_integral_unit_tendsto_zero
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hf_lim : Tendsto (fun t ↦ ∫ s in t..(t + 1), ‖f s‖) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨T, H, hT1, _, hM_nn, _, hstep, hblk⟩ :=
    block_recurrence_of_isDelayLinearUES hL hUES ht₀ hφ_m hφ_b hf hx
  let s : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * (T : ℝ)
  let M_seq : ℕ → ℝ := fun k ↦ sSup ((fun u ↦ ‖x u‖) '' Icc (s k - τ) (s k))
  let b_seq : ℕ → ℝ := fun k ↦
    Real.exp (M * (T : ℝ)) * ∑ j ∈ Finset.range T, ∫ r in (s k + j)..(s k + j + 1), ‖f r‖
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT1)
  have hs_top : Tendsto s atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos)
  have hb_lim : Tendsto b_seq atTop (𝓝 0) := by
    have hfin : ∀ S : Finset ℕ,
        Tendsto (fun k : ℕ ↦ ∑ j ∈ S, ∫ r in (s k + (j : ℝ))..(s k + (j : ℝ) + 1), ‖f r‖)
          atTop (𝓝 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | insert a S ha ih =>
        simpa only [Finset.sum_insert ha, Function.comp_def, zero_add] using
          (hf_lim.comp (hs_top.atTop_add tendsto_const_nhds)).add ih
    simpa only [mul_zero] using (hfin (Finset.range T)).const_mul (Real.exp (M * (T : ℝ)))
  have hk_top : Tendsto (fun t : ℝ ↦ Nat.floor ((t - t₀) / (T : ℝ))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_atTop_atTop.mpr fun b ↦
      ⟨b + t₀, fun t ht ↦ by linarith⟩).atTop_div_const hT_pos)
  have hmaj_lim : Tendsto (fun t : ℝ ↦ H * M_seq (Nat.floor ((t - t₀) / (T : ℝ))) +
      b_seq (Nat.floor ((t - t₀) / (T : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (((seq_tendsto_zero_of_step_half_add hM_nn hstep hb_lim).comp hk_top).const_mul H).add
        (hb_lim.comp hk_top)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hmaj_lim)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact hblk (Nat.floor ((t - t₀) / (T : ℝ))) t (mem_Icc_block_floor hT1 ht)

/-- **Unit-interval forcing inheritance:** for a uniformly exponentially stable equation on a real
Banach space `E`, unit-interval $L^1$ boundedness of `f` implies global boundedness of `x`, and
unit-interval $L^1$ decay of `f` implies `x t → 0` as `t → +∞`. -/
theorem delayLinearSol_forcing_inheritance
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    ((∃ K : ℝ, ∀ t ≥ t₀, ∫ s in t..(t + 1), ‖f s‖ ≤ K) → ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B) ∧
      (Tendsto (fun t ↦ ∫ s in t..(t + 1), ‖f s‖) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)) :=
  ⟨delayLinearSol_bounded_of_integral_unit_bounded hL hUES ht₀ hφ_m hφ_b hf hx,
   delayLinearSol_tendsto_zero_of_integral_unit_tendsto_zero hL hUES ht₀ hφ_m hφ_b hf hx⟩

/-- Unit-interval $L^1$ boundedness of `x` inherited from unit-interval $L^1$ boundedness of `f`.
-/
theorem delayLinearSol_integral_unit_bounded_of_integral_unit_bounded
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hf_bdd : ∃ K : ℝ, ∀ t ≥ t₀, ∫ s in t..(t + 1), ‖f s‖ ≤ K) :
    ∃ B : ℝ, ∀ t ≥ t₀, ∫ s in t..(t + 1), ‖x s‖ ≤ B := by
  obtain ⟨B, hB⟩ :=
    delayLinearSol_bounded_of_integral_unit_bounded hL hUES ht₀ hφ_m hφ_b hf hx hf_bdd
  refine ⟨B, fun t ht ↦ ?_⟩
  have hxc : ContinuousOn (fun s ↦ ‖x s‖) (Icc t (t + 1)) :=
    (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).norm
  calc ∫ s in t..(t + 1), ‖x s‖
    _ ≤ ∫ _s in t..(t + 1), B := intervalIntegral.integral_mono_on (by linarith)
        (hxc.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
        fun s hs ↦ hB s (ht.trans hs.1)
    _ = B := by simp

/-- Global boundedness of `x` inherited from pointwise boundedness of `f` on `[t₀, ∞)`. -/
theorem delayLinearSol_bounded_of_bounded
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hf_bdd : ∃ K : ℝ, ∀ t ≥ t₀, ‖f t‖ ≤ K) :
    ∃ B : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ B := by
  obtain ⟨K, hK⟩ := hf_bdd
  refine delayLinearSol_bounded_of_integral_unit_bounded
    hL hUES ht₀ hφ_m hφ_b hf hx ⟨K, fun t ht ↦ ?_⟩
  have hfi : IntervalIntegrable (fun s ↦ ‖f s‖) volume t (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      ((hf (t + 1) (by linarith)).mono_set (Icc_subset_Icc_left ht)).norm
  calc ∫ s in t..(t + 1), ‖f s‖
    _ ≤ ∫ _s in t..(t + 1), K := intervalIntegral.integral_mono_on (by linarith) hfi
        intervalIntegrable_const fun s hs ↦ hK s (ht.trans hs.1)
    _ = K := by simp

/-- Asymptotic decay `x t → 0` inherited from `f t → 0` as `t → +∞`. -/
theorem delayLinearSol_tendsto_zero_of_tendsto_zero
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    (hUES : IsDelayLinearUES L τ) {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hf_lim : Tendsto f atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  refine delayLinearSol_tendsto_zero_of_integral_unit_tendsto_zero hL hUES ht₀ hφ_m hφ_b hf hx ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hf_lim)
    (ε / 2) (by positivity)
  refine ⟨max t₀ R, fun t ht ↦ ?_⟩
  have hfi : IntervalIntegrable (fun s ↦ ‖f s‖) volume t (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      ((hf (t + 1) (by linarith [(le_max_left t₀ R).trans ht])).mono_set
        (Icc_subset_Icc_left ((le_max_left t₀ R).trans ht))).norm
  have hle : ∫ s in t..(t + 1), ‖f s‖ ≤ ε / 2 := by
    calc ∫ s in t..(t + 1), ‖f s‖
      _ ≤ ∫ _s in t..(t + 1), (ε / 2) := intervalIntegral.integral_mono_on (by linarith) hfi
          intervalIntegrable_const fun s hs ↦ by
            have hnorm := hR s (((le_max_right t₀ R).trans ht).trans hs.1)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnorm
            exact hnorm.le
      _ = ε / 2 := by simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
    fun _ _ ↦ norm_nonneg _)]
  linarith

end ForcingInheritance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive UES witness** on any real normed space `E`: `L t x := -x t` is uniformly
exponentially stable at delay `0` with `H = 1` and `ν = 1`. -/
theorem neg_id_isDelayLinearUES (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsDelayLinearUES (fun t (x : ℝ → E) ↦ -x t) 0 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t₀ _ φ x Φ₀ _ _ _ hΦ₀ hx t ht ↦ ?_⟩
  let w : ℝ → E := fun s ↦ Real.exp (s - t₀) • x s
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (s - t₀)) t₀ t := by
    simpa only [one_mul] using exp_mul_sub_acOn 1 t₀ t₀ t zero_le_one ht
  have hw_deriv : ∀ᵐ s, s ∈ uIcc t₀ t → HasDerivAt w 0 s := by
    rw [uIcc_of_le ht, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      hx.ae_hasDerivAt] with s hdx
    simp only [Pi.zero_apply, add_zero] at hdx
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (r - t₀)) (Real.exp (s - t₀)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).exp
    exact (hexp_d.smul hdx).congr_deriv (by rw [smul_neg, neg_add_cancel])
  obtain ⟨C, hC⟩ := (hexp_ac.smul (hx.acOn ht)).const_of_ae_hasDerivAt_zero hw_deriv
  have hwt : w t = w t₀ := (hC t (uIcc_of_le ht ▸ ⟨ht, le_rfl⟩)).trans
    (hC t₀ (uIcc_of_le ht ▸ ⟨le_rfl, ht⟩)).symm
  have hxt : x t = Real.exp (-(t - t₀)) • φ t₀ := by
    have h1 : Real.exp (t - t₀) • x t = φ t₀ := by simpa [w, hx.eq_init] using hwt
    calc x t = Real.exp (-(t - t₀)) • (Real.exp (t - t₀) • x t) := by
          rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      _ = Real.exp (-(t - t₀)) • φ t₀ := by rw [h1]
  rw [hxt, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    show -(t - t₀) = -1 * (t - t₀) by ring]
  exact (mul_le_mul_of_nonneg_left (hΦ₀ t₀ ⟨by linarith, le_rfl⟩) (Real.exp_nonneg _)).trans_eq
    (by ring)

/-- **Joint Banach-space non-vacuity witness** exercising `ODE.IsDelayLinearUES` and
`ODE.delayLinearSol_forcing_inheritance`: on any nontrivial real Banach space `E`, `L t x := -x t`
with nonzero constant history `φ ≡ v` and decaying forcing `f t := exp (-t) • v` admits a
globally bounded solution decaying to `0` at `+∞`. -/
theorem exists_delayLinearUES_forcing_witness (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (L : ℝ → (ℝ → E) → E) (φ f x : ℝ → E),
      IsDelayCaratheodoryLinearOp L 0 1 ∧ IsDelayLinearUES L 0 ∧
      IsDelayLinearSolFrom L φ f 0 x ∧ φ 0 ≠ 0 ∧ (∀ t ≥ (0 : ℝ), ‖f t‖ ≤ ‖φ 0‖) ∧
      (∃ B : ℝ, ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B) ∧
      Tendsto (fun t ↦ ∫ s in t..(t + 1), ‖f s‖) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  let L : ℝ → (ℝ → E) → E := fun t x ↦ (-ContinuousLinearMap.id ℝ E) (x t)
  have hL : IsDelayCaratheodoryLinearOp L 0 1 :=
    IsDelayCaratheodoryLinearOp.delayApply aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
      zero_le_one measurable_id.aemeasurable (Eventually.of_forall fun t ↦ ⟨by linarith, le_rfl⟩)
  have hUES : IsDelayLinearUES L 0 := by
    simpa [L] using neg_id_isDelayLinearUES E
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let φ : ℝ → E := fun _ ↦ v
  let f : ℝ → E := fun t ↦ Real.exp (-t) • v
  have hf_int : ∀ t₁ : ℝ, 0 ≤ t₁ → IntegrableOn f (Icc 0 t₁) := fun _ _ ↦
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn.integrableOn_Icc
  let x : ℝ → E := delayLinearSol hL le_rfl stronglyMeasurable_const ⟨‖v‖, fun _ _ ↦ le_rfl⟩ hf_int
  have hx_sol : IsDelayLinearSolFrom L φ f 0 x :=
    delayLinearSol_spec hL le_rfl stronglyMeasurable_const ⟨‖v‖, fun _ _ ↦ le_rfl⟩ hf_int
  have hf_bnd : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ ‖φ 0‖ := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hf_unit_lim : Tendsto (fun t ↦ ∫ s in t..(t + 1), ‖f s‖) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t ↦ ∫ s in t..(t + 1), Real.exp (-s) * ‖v‖) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖v‖) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖v‖
      refine squeeze_zero' (Eventually.of_forall fun t ↦ intervalIntegral.integral_nonneg
        (by linarith) fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (Eventually.of_forall fun t ↦ ?_) hexp
      calc ∫ s in t..(t + 1), Real.exp (-s) * ‖v‖
        _ ≤ ∫ _s in t..(t + 1), Real.exp (-t) * ‖v‖ := intervalIntegral.integral_mono_on
            (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
            fun s hs ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.1]))
              (norm_nonneg _)
        _ = Real.exp (-t) * ‖v‖ := by simp
    refine hnorm.congr fun t ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [f, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hinh := delayLinearSol_forcing_inheritance hL hUES le_rfl stronglyMeasurable_const
    ⟨‖v‖, fun _ _ ↦ le_rfl⟩ hf_int hx_sol
  exact ⟨L, φ, f, x, hL, hUES, hx_sol, hv, hf_bnd,
    delayLinearSol_bounded_of_bounded hL hUES le_rfl stronglyMeasurable_const
      ⟨‖v‖, fun _ _ ↦ le_rfl⟩ hf_int hx_sol ⟨‖φ 0‖, hf_bnd⟩,
    hf_unit_lim, hinh.2 hf_unit_lim⟩

/-- **Negative sharpness witness on `ℝ`:** the zero operator `L = 0` (`M = 0`) fails
`ODE.IsDelayLinearUES 0 τ` for every delay `τ : ℝ`, since the constant curve `x ≡ 1` solves the
homogeneous problem without decaying. -/
theorem zero_not_isDelayLinearUES (τ : ℝ) : ¬ IsDelayLinearUES (0 : ℝ → (ℝ → ℝ) → ℝ) τ := by
  intro hUES
  obtain ⟨H, _, ν, hν, hbound⟩ := hUES
  have hx_sol : IsDelayLinearSolFrom (0 : ℝ → (ℝ → ℝ) → ℝ) (fun _ ↦ 1) 0 0 (fun _ ↦ 1) :=
    ⟨fun _ _ ↦ rfl,
     fun _ _ ↦ (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
     Eventually.of_forall fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ)⟩
  have hev : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ H * Real.exp (-ν * t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      simpa using hbound 0 le_rfl (fun _ ↦ 1) (fun _ ↦ 1) 1 zero_le_one stronglyMeasurable_const
        ⟨1, fun _ _ ↦ by norm_num⟩ (fun _ _ ↦ by norm_num) hx_sol t ht
  have hlim : Tendsto (fun t : ℝ ↦ H * Real.exp (-ν * t)) atTop (𝓝 0) := by
    have harg := (tendsto_id : Tendsto id atTop atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr hν)
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp harg).const_mul H
  have hge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hev
  norm_num at hge1

/-- **Negative forcing-inheritance sharpness witness on `ℝ`:** for `L = 0`
(`IsDelayCaratheodoryLinearOp 0 0 0`), constant unit forcing `f ≡ 1` produces the unbounded linear
ramp `x(t) = max 0 t`. -/
theorem zero_unbounded_forcing_witness :
    IsDelayCaratheodoryLinearOp (0 : ℝ → (ℝ → ℝ) → ℝ) 0 0 ∧
      ¬ IsDelayLinearUES (0 : ℝ → (ℝ → ℝ) → ℝ) 0 ∧
      ∃ x : ℝ → ℝ, IsDelayLinearSolFrom (0 : ℝ → (ℝ → ℝ) → ℝ) 0 (fun _ ↦ 1) 0 x ∧
        ∀ B : ℝ, ∃ t ≥ (0 : ℝ), B < ‖x t‖ := by
  refine ⟨isDelayCaratheodoryLinearOp_zero le_rfl le_rfl, zero_not_isDelayLinearUES 0,
    fun t ↦ max t 0, ⟨fun t ht ↦ by simp [ht], fun _ _ ↦ ?_, ?_⟩, fun B ↦ ?_⟩
  · have hlip : LipschitzWith 1 (fun t : ℝ ↦ max t 0) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
          simp only [ha, hb, max_eq_left, max_eq_right]
        all_goals rcases le_total a b with hab | hab <;>
          simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, hab] <;>
          constructor <;> linarith
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  · have hpos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), (0 : ℝ) < t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ici]
      exact measure_mono_null (fun t ht ↦ by
        simp only [mem_inter_iff, mem_Ici, mem_ofPred_eq, not_lt] at ht
        exact mem_singleton_iff.mpr (le_antisymm ht.2 ht.1).symm) (by simp)
    filter_upwards [hpos] with t ht
    refine ((hasDerivAt_id t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht)
      fun _ hs ↦ max_eq_left (le_of_lt hs))).congr_deriv ?_
    simp
  · refine ⟨max B 0 + 1, by linarith [le_max_right B 0], ?_⟩
    have hnn : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
    dsimp only; rw [max_eq_left hnn, Real.norm_of_nonneg hnn]
    linarith [le_max_left B 0]

end Witnesses

end ODE
