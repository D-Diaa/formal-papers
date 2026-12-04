/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauRegularity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Regularized Nonautonomous Moreau–Yosida ODE Solutions and Uniform Estimates

Existence of solutions to the Moreau–Yosida regularized evolution equation
`u'(t) + A_{t,τ}(u(t)) = g(t)` on `[0, T]` for a Yotsutani potential family `φ`, together with
the complete-the-square Cauchy estimate between two regularized solutions and uniform-in-`τ`
`L∞`/`L¹` bounds, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.GradientFlow.IsMoreauODESolution` and `PaperLib.GradientFlow.isMoreauODESolution_iff`:
  regularized ODE solution predicate on `[0, T]`.

## Main results

* `PaperLib.GradientFlow.IsMoreauODESolution.norm_sub_sq_le_of_eq_zero`: complete-the-square Cauchy
  bound between two regularized solutions sharing `(φ, T, g, v₀)`.
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_moreauODE_solution`: Picard–Lindelöf
  existence of regularized solutions on `[0, T]` for `0 < τ ≤ 1` and `g ∈ L²(0, T; H)`.
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_norm_and_L1_bound`:
  uniform `L∞` norm and `L¹` Moreau-envelope bounds independent of `τ ∈ (0, 1]` and `φ 0 v₀`.

## References

* S. Yotsutani, *Evolution equations associated with the subdifferentials*, J. Math. Soc. Japan
  31 (1979), 623–646.
-/

public section

noncomputable section

open Filter GradientFlow MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.GradientFlow

/-! ### Regularized Moreau–Yosida ODE solutions -/

section Definition

/-- A curve `u : ℝ → H` is a *Moreau–Yosida ODE solution* on `[0, T]` with step parameter `τ`,
forcing `g`, and initial datum `v₀` if `u 0 = v₀`, `u` is continuous and absolutely continuous on
`[0, T]`, the Yosida approximation `t ↦ τ⁻¹ • (u t - J_{t,τ}(u t))` and derivative
`t ↦ g t - τ⁻¹ • (u t - J_{t,τ}(u t))` lie in `L²(0, T; H)`, and `u` satisfies the integral and
a.e. differential forms of `u'(t) + A_{t,τ}(u(t)) = g(t)`. -/
structure IsMoreauODESolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : ℝ → H → EReal) (T : ℝ) (τ : ℝ≥0) (g : ℝ → H) (v₀ : H)
    (u : ℝ → H) : Prop where
  /-- Initial condition `u 0 = v₀`. -/
  apply_zero : u 0 = v₀
  /-- Continuity on `[0, T]`. -/
  continuousOn : ContinuousOn u (Icc 0 T)
  /-- Absolute continuity on `[0, T]`. -/
  ac : AbsolutelyContinuousOnInterval u 0 T
  /-- `L²` integrability of the slicewise Yosida approximation on `(0, T)`. -/
  memLp_yosida : MemLp (fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) 2
    (volume.restrict (Ioo 0 T))
  /-- `L²` integrability of the velocity `g - A_{·,τ}(u)` on `(0, T)`. -/
  memLp_deriv : MemLp (fun t ↦ g t - (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) 2
    (volume.restrict (Ioo 0 T))
  /-- Integral representation on `[0, T]`. -/
  integral_eq : ∀ t ∈ Icc 0 T,
    u t = v₀ + ∫ s in (0 : ℝ)..t, (g s - (τ : ℝ)⁻¹ • (u s - proximalMap (φ s) τ (u s)))
  /-- Almost-everywhere differentiability with the ODE right-hand side on `(0, T)`. -/
  ae_hasDerivAt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    HasDerivAt u (g t - (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) t

/-- Conjunction characterization of `PaperLib.GradientFlow.IsMoreauODESolution`. -/
theorem isMoreauODESolution_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : ℝ → H → EReal} {T : ℝ} {τ : ℝ≥0} {g : ℝ → H} {v₀ : H} {u : ℝ → H} :
    IsMoreauODESolution φ T τ g v₀ u ↔
      u 0 = v₀ ∧ ContinuousOn u (Icc 0 T) ∧ AbsolutelyContinuousOnInterval u 0 T ∧
      MemLp (fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) 2
        (volume.restrict (Ioo 0 T)) ∧
      MemLp (fun t ↦ g t - (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) 2
        (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T,
        u t = v₀ + ∫ s in (0 : ℝ)..t, (g s - (τ : ℝ)⁻¹ • (u s - proximalMap (φ s) τ (u s)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt u (g t - (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))) t) :=
  ⟨fun h ↦ ⟨h.apply_zero, h.continuousOn, h.ac, h.memLp_yosida, h.memLp_deriv, h.integral_eq,
      h.ae_hasDerivAt⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

end Definition

/-! ### Private analytic helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integral_sq_eq_norm_toLp_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∫ s in Ioo 0 T, ‖f s‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  have h1 : ∫ s in Ioo 0 T, ‖(hf.toLp f) s‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq _).symm)
  rw [← h1]
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with s hs; rw [hs])

private lemma intervalIntegrable_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable f volume 0 T := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact hf.integrable one_le_two

private lemma intervalIntegrable_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {T a b : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Ioo 0 T) volume)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact hf.mono_set (Ioo_subset_Ioo ha hb)

private lemma exists_mem_Ioo_sdiff_null {a b : ℝ} {Z : Set ℝ} (hab : a < b) (hZ : volume Z = 0) :
    ∃ s ∈ Ioo a b, s ∉ Z := by
  by_contra h; push Not at h
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  exact hpos.ne' (le_antisymm ((measure_mono h).trans hZ.le) zero_le)

private lemma exists_seq_Ioo_sdiff_tendsto_right {a b : ℝ} {Z : Set ℝ} (hab : a < b)
    (hZ : volume Z = 0) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b \ Z) ∧ Monotone s ∧ Tendsto s atTop (𝓝 b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hpick : ∀ n : ℕ, ∃ x ∈ Ioo (max a (b - (b - a) / ((n : ℝ) + 2)))
      (b - (b - a) / ((n : ℝ) + 3)), x ∉ Z := fun n ↦ by
    have h1 : (b - a) / ((n : ℝ) + 3) < b - a :=
      div_lt_self hba (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : (b - a) / ((n : ℝ) + 3) < (b - a) / ((n : ℝ) + 2) :=
      div_lt_div_of_pos_left hba (by positivity) (by linarith)
    exact exists_mem_Ioo_sdiff_null (max_lt (by linarith) (by linarith)) hZ
  choose s hm hZ' using hpick
  refine ⟨s, fun n ↦ ⟨⟨(le_max_left _ _).trans_lt (hm n).1,
    (hm n).2.trans (by linarith [div_pos hba (show (0 : ℝ) < (n : ℝ) + 3 by positivity)])⟩, hZ' n⟩,
    monotone_nat_of_le_succ fun n ↦ ((hm n).2.trans_le (le_max_right _ _ |>.trans_eq' (by
      congr 2; push_cast; ring))).trans (hm (n + 1)).1 |>.le, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ ↦ b - (b - a) / ((n : ℝ) + 2)) (h := fun _ ↦ b) ?_ tendsto_const_nhds
    (fun n ↦ (le_max_right _ _).trans (hm n).1.le)
    (fun n ↦ (hm n).2.le.trans (sub_le_self b (by positivity)))
  have ht0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      mul_one_div, mul_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul (b - a)
  simpa only [sub_zero] using tendsto_const_nhds.sub ht0

private lemma exists_seq_Ioo_sdiff_tendsto_left {a b : ℝ} {Z : Set ℝ} (hab : a < b)
    (hZ : volume Z = 0) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b \ Z) ∧ Tendsto s atTop (𝓝 a) := by
  have hpick : ∀ n : ℕ, ∃ x ∈ Ioo a (min b (a + (b - a) / ((n : ℝ) + 1))), x ∉ Z := fun n ↦ by
    have hpos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.2 hab) (by positivity)
    exact exists_mem_Ioo_sdiff_null (lt_min hab (by linarith)) hZ
  choose s hm hZ' using hpick
  refine ⟨s, fun n ↦ ⟨⟨(hm n).1, (hm n).2.trans_le (min_le_left _ _)⟩, hZ' n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ a)
      (h := fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 1)) tendsto_const_nhds ?_
      (fun n ↦ (hm n).1.le) (fun n ↦ (hm n).2.le.trans (min_le_right _ _))⟩
  simpa only [mul_one_div, mul_zero, add_zero] using tendsto_const_nhds.add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a))

end Helpers

/-! ### Complete-the-square Cauchy bound -/

section CauchyBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- **Complete-the-square Cauchy bound.** Any two Moreau–Yosida ODE solutions `u₁, u₂` with steps
`τ₁, τ₂ > 0` sharing the same potential family `φ`, forcing `g`, and initial value `v₀`
satisfy `‖u₁ t - u₂ t‖² ≤ (τ₂ / 2) ‖A₁‖_{L²}² + (τ₁ / 2) ‖A₂‖_{L²}²` for all `t ∈ [0, T]`. -/
theorem IsMoreauODESolution.norm_sub_sq_le_of_eq_zero
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) {g : ℝ → H} {v₀ : H} {u₁ u₂ : ℝ → H}
    (hu₁ : IsMoreauODESolution φ T τ₁ g v₀ u₁) (hu₂ : IsMoreauODESolution φ T τ₂ g v₀ u₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u₁ t - u₂ t‖ ^ 2 ≤
      ((τ₂ : ℝ) / 2) *
        (∫ s in Ioo 0 T, ‖(τ₁ : ℝ)⁻¹ • (u₁ s - proximalMap (φ s) τ₁ (u₁ s))‖ ^ 2) +
      ((τ₁ : ℝ) / 2) *
        (∫ s in Ioo 0 T, ‖(τ₂ : ℝ)⁻¹ • (u₂ s - proximalMap (φ s) τ₂ (u₂ s))‖ ^ 2) := by
  set A₁ : ℝ → H := fun s ↦ (τ₁ : ℝ)⁻¹ • (u₁ s - proximalMap (φ s) τ₁ (u₁ s))
  set A₂ : ℝ → H := fun s ↦ (τ₂ : ℝ)⁻¹ • (u₂ s - proximalMap (φ s) τ₂ (u₂ s))
  have hτ₁_pos : (0 : ℝ) < (τ₁ : ℝ) := hτ₁
  have hτ₂_pos : (0 : ℝ) < (τ₂ : ℝ) := hτ₂
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ ‖u₁ s - u₂ s‖ ^ 2 / 2) 0 t :=
    ((hu₁.ac.sub hu₂.ac).mono (by
      rw [uIcc_of_le ht.1,
        uIcc_of_le hφ.T_pos.le]; exact Icc_subset_Icc_right ht.2)).comp_of_contDiffAt
      fun _ _ ↦ ((contDiff_norm_sq ℝ).div_const 2).contDiffAt
  have hsq₁ : IntegrableOn (fun s ↦ ‖A₁ s‖ ^ 2) (Ioo 0 T) volume :=
    hu₁.memLp_yosida.norm.integrable_sq
  have hsq₂ : IntegrableOn (fun s ↦ ‖A₂ s‖ ^ 2) (Ioo 0 T) volume :=
    hu₂.memLp_yosida.norm.integrable_sq
  have hrhs_int := intervalIntegrable_of_integrableOn_Ioo
    ((hsq₁.const_mul ((τ₂ : ℝ) / 4)).add (hsq₂.const_mul ((τ₁ : ℝ) / 4))) le_rfl ht.1 ht.2
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      deriv (fun r ↦ ‖u₁ r - u₂ r‖ ^ 2 / 2) s ≤
        ((τ₂ : ℝ) / 4) * ‖A₁ s‖ ^ 2 + ((τ₁ : ℝ) / 4) * ‖A₂ s‖ ^ 2 := by
    have hle : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    filter_upwards [ae_mono hle hφ.ae_mem_sdiff, ae_mono hle hu₁.ae_hasDerivAt,
      ae_mono hle hu₂.ae_hasDerivAt] with s hs hd₁ hd₂
    have hdf : HasDerivAt (fun r ↦ ‖u₁ r - u₂ r‖ ^ 2 / 2)
        ⟪u₁ s - u₂ s, (g s - A₁ s) - (g s - A₂ s)⟫_ℝ s :=
      ((hd₁.sub hd₂).norm_sq.div_const 2).congr_deriv
        (by change (2 * ⟪u₁ s - u₂ s, (g s - A₁ s) - (g s - A₂ s)⟫_ℝ) / 2 = _; ring)
    rw [hdf.deriv, show (g s - A₁ s) - (g s - A₂ s) = -(A₁ s - A₂ s) by abel, inner_neg_right,
      real_inner_comm]
    set J₁ : H := proximalMap (φ s) τ₁ (u₁ s)
    set J₂ : H := proximalMap (φ s) τ₂ (u₂ s)
    have hmono : 0 ≤ ⟪A₁ s - A₂ s, J₁ - J₂⟫_ℝ := by
      have h := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
        (TauCeti.smul_sub_proximalMap_mem_subdifferential
          (IsYotsutaniPotentialFamily.isProper hφ hs)
          (hφ.convex_epigraph s hs) (hφ.lsc s hs) hτ₁ (u₁ s) : A₁ s ∈ subdifferential (innerₗ H)
            (φ s) J₁)
        (TauCeti.smul_sub_proximalMap_mem_subdifferential
          (IsYotsutaniPotentialFamily.isProper hφ hs)
          (hφ.convex_epigraph s hs) (hφ.lsc s hs) hτ₂ (u₂ s) : A₂ s ∈ subdifferential (innerₗ H)
            (φ s) J₂)
      simp only [innerₗ_apply_apply] at h
      rw [show J₂ - J₁ = -(J₁ - J₂) by abel, inner_neg_left, inner_neg_left] at h
      rw [real_inner_comm, inner_sub_right]; linarith
    have hu₁_eq : u₁ s = J₁ + (τ₁ : ℝ) • A₁ s := by
      simp only [A₁, J₁, smul_smul, mul_inv_cancel₀ hτ₁_pos.ne', one_smul, add_sub_cancel]
    have hu₂_eq : u₂ s = J₂ + (τ₂ : ℝ) • A₂ s := by
      simp only [A₂, J₂, smul_smul, mul_inv_cancel₀ hτ₂_pos.ne', one_smul, add_sub_cancel]
    rw [show u₁ s - u₂ s = (J₁ - J₂) + ((τ₁ : ℝ) • A₁ s - (τ₂ : ℝ) • A₂ s) by
      rw [hu₁_eq, hu₂_eq]; abel, inner_add_right]
    have hexp : ∀ a₁ a₂ : H, ⟪a₁ - a₂, (τ₁ : ℝ) • a₁ - (τ₂ : ℝ) • a₂⟫_ℝ =
        (τ₁ : ℝ) * ‖a₁‖ ^ 2 + (τ₂ : ℝ) * ‖a₂‖ ^ 2 - ((τ₁ : ℝ) + (τ₂ : ℝ)) * ⟪a₁, a₂⟫_ℝ :=
      fun a₁ a₂ ↦ by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq,
          real_inner_comm a₂ a₁]; ring
    nlinarith [hexp (A₁ s) (A₂ s), real_inner_le_norm (A₁ s) (A₂ s), hmono,
      show 0 ≤ (τ₁ : ℝ) * (‖A₁ s‖ - ‖A₂ s‖ / 2) ^ 2 + (τ₂ : ℝ) * (‖A₂ s‖ - ‖A₁ s‖ / 2) ^ 2 by
        positivity]
  have hint_le : ‖u₁ t - u₂ t‖ ^ 2 / 2 - ‖u₁ 0 - u₂ 0‖ ^ 2 / 2 ≤
      ∫ s in (0 : ℝ)..t, (((τ₂ : ℝ) / 4) * ‖A₁ s‖ ^ 2 + ((τ₁ : ℝ) / 4) * ‖A₂ s‖ ^ 2) := by
    rw [← hac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv hrhs_int ?_
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hzero : ‖u₁ 0 - u₂ 0‖ ^ 2 / 2 = 0 := by rw [hu₁.apply_zero, hu₂.apply_zero, sub_self]; simp
  have hint_mono : (∫ s in (0 : ℝ)..t,
        (((τ₂ : ℝ) / 4) * ‖A₁ s‖ ^ 2 + ((τ₁ : ℝ) / 4) * ‖A₂ s‖ ^ 2)) ≤
      ((τ₂ : ℝ) / 4) * (∫ s in Ioo 0 T, ‖A₁ s‖ ^ 2) +
      ((τ₁ : ℝ) / 4) * (∫ s in Ioo 0 T, ‖A₂ s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    have hle := setIntegral_mono_set ((hsq₁.const_mul _).add (hsq₂.const_mul _))
      (Eventually.of_forall fun _ ↦ add_nonneg
        (mul_nonneg (div_nonneg hτ₂_pos.le (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _))
        (mul_nonneg (div_nonneg hτ₁_pos.le (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)))
      (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
    simp only [Pi.add_apply] at hle
    rwa [integral_add (hsq₁.const_mul _) (hsq₂.const_mul _), integral_const_mul,
      integral_const_mul] at hle
  linarith

end CauchyBound

/-! ### Picard–Lindelöf existence of regularized ODE solutions -/

section Existence

private def extendIcc {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, H)) : ℝ → H := fun s ↦ f (Set.projIcc 0 T hT s)

private lemma continuous_extendIcc {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, H)) : Continuous (extendIcc hT f) :=
  f.continuous.comp continuous_projIcc

private lemma extendIcc_eq_of_mem {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc 0 T, H)) {s : ℝ} (hs : s ∈ Icc 0 T) : extendIcc hT f s = f ⟨s, hs⟩ := by
  simp only [extendIcc, Set.projIcc_of_mem hT hs]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- **Existence of Moreau–Yosida ODE solutions.** For every Yotsutani potential family `φ` on
`[0, T]`, step `0 < τ ≤ 1`, initial datum `v₀ : H`, and forcing `g ∈ L²(0, T; H)`, there exists
a solution `u : ℝ → H` satisfying `IsMoreauODESolution φ T τ g v₀ u`. -/
theorem IsYotsutaniPotentialFamily.exists_moreauODE_solution
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (v₀ : H)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ u : ℝ → H, IsMoreauODESolution φ T τ g v₀ u := by
  have hT_le : 0 ≤ T := hφ.T_pos.le
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  obtain ⟨_, _, C₃, _, _, _, _, hC₃, _, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  let A : C(Icc 0 T, H) → ℝ → H := fun f s ↦
    (τ : ℝ)⁻¹ • (extendIcc hT_le f s - proximalMap (φ s) τ (extendIcc hT_le f s))
  have hA_memLp : ∀ f : C(Icc 0 T, H), MemLp (A f) 2 (volume.restrict (Ioo 0 T)) := fun f ↦ by
    let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
    refine MemLp.of_bound
      (IsYotsutaniPotentialFamily.aestronglyMeasurable_yosidaApprox_comp hφ hτ hτ1 le_rfl le_rfl
        (continuous_extendIcc hT_le f).aestronglyMeasurable)
      ((τ : ℝ)⁻¹ * (‖f‖ + C₃ * (‖f‖ + 1))) ?_
    filter_upwards [hφ.ae_mem_sdiff] with s hs
    simp only [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le)]
    have hf_le : ‖extendIcc hT_le f s‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
    have hp_le : ‖proximalMap (φ s) τ (extendIcc hT_le f s)‖ ≤ C₃ * (‖f‖ + 1) :=
      (hbdd s hs τ hτ hτ1 _).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₃)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (inv_nonneg.2 hτ_pos.le)
  have hRHS_int : ∀ f : C(Icc 0 T, H), IntervalIntegrable (fun s ↦ g s - A f s) volume 0 T :=
    fun f ↦ intervalIntegrable_of_memLp_two hT_le (hg.sub (hA_memLp f))
  let Φ : C(Icc 0 T, H) → C(Icc 0 T, H) := fun f ↦
    ⟨fun t ↦ v₀ + ∫ s in (0 : ℝ)..t.1, (g s - A f s), by
      have hc := ((hRHS_int f).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc).continuousOn
      rw [uIcc_of_le hT_le] at hc
      exact continuous_const.add (hc.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩
  have hΦ_diff : ∀ (f₁ f₂ : C(Icc 0 T, H)) (t : Icc 0 T),
      ‖Φ f₁ t - Φ f₂ t‖ ≤ (τ : ℝ)⁻¹ * ∫ s in (0 : ℝ)..t.1, ‖extendIcc hT_le f₁ s -
        extendIcc hT_le f₂ s‖ := fun f₁ f₂ t ↦ by
    have ht_u : t.1 ∈ uIcc 0 T := by rw [uIcc_of_le hT_le]; exact t.2
    have hsub : Φ f₁ t - Φ f₂ t = ∫ s in (0 : ℝ)..t.1, (A f₂ s - A f₁ s) := by
      simp only [Φ, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
      rw [← intervalIntegral.integral_sub
        ((hRHS_int f₁).mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u))
        ((hRHS_int f₂).mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u))]
      congr 1; ext s; abel
    rw [hsub]
    have h2 := intervalIntegral.integral_mono_ae_restrict t.2.1
      ((intervalIntegrable_of_memLp_two hT_le ((hA_memLp f₂).sub (hA_memLp f₁))).norm.mono_set
        (uIcc_subset_uIcc left_mem_uIcc ht_u))
      ((((continuous_extendIcc hT_le f₁).sub (continuous_extendIcc hT_le f₂)).norm.const_mul
        (τ : ℝ)⁻¹).intervalIntegrable _ _) (by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl)
          hφ.ae_mem_sdiff] with s hs
        have hd := (TauCeti.lipschitzWith_smul_sub_proximalMap
          (IsYotsutaniPotentialFamily.isProper hφ hs)
          (hφ.convex_epigraph s hs) (hφ.lsc s hs) hτ).dist_le_mul (extendIcc hT_le f₂ s)
          (extendIcc hT_le f₁ s)
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (extendIcc hT_le f₂ s)] at hd
        simpa only [A, Pi.sub_apply, NNReal.coe_inv] using hd)
    rw [intervalIntegral.integral_const_mul] at h2
    exact (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s ↦ A f₂ s - A f₁ s) t.2.1).trans h2
  have hΦ_cont : Continuous Φ := Metric.continuous_iff.2 fun f ε hε ↦
    ⟨ε / ((τ : ℝ)⁻¹ * T + 1), by positivity, fun f' hf' ↦ by
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro t
      have h2 : (∫ s in (0 : ℝ)..t.1, ‖extendIcc hT_le f' s - extendIcc hT_le f s‖) ≤
          T * ‖f' - f‖ := by
        have hc := intervalIntegral.integral_mono_on (μ := volume) t.2.1
          (((continuous_extendIcc hT_le f').sub
            (continuous_extendIcc hT_le f)).norm.intervalIntegrable 0 t.1)
          (intervalIntegrable_const (μ := volume) (c := ‖f' - f‖)) fun s hs ↦ by
            simp only [Pi.sub_apply]
            rw [extendIcc_eq_of_mem hT_le f' ⟨hs.1, hs.2.trans t.2.2⟩,
              extendIcc_eq_of_mem hT_le f ⟨hs.1, hs.2.trans t.2.2⟩]
            exact ContinuousMap.norm_coe_le_norm (f' - f) _
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hc
        exact hc.trans (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _))
      have h3 : ‖Φ f' t - Φ f t‖ ≤ (τ : ℝ)⁻¹ * T * ‖f' - f‖ :=
        ((hΦ_diff f' f t).trans
          (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hτ_pos.le))).trans_eq (by ring)
      rw [dist_eq_norm] at hf'
      have hnn : (0 : ℝ) ≤ (τ : ℝ)⁻¹ * T := mul_nonneg (inv_nonneg.2 hτ_pos.le) hT_le
      have hpos : (0 : ℝ) < (τ : ℝ)⁻¹ * T + 1 := by linarith
      have h4 : (τ : ℝ)⁻¹ * T * ‖f' - f‖ <
          ((τ : ℝ)⁻¹ * T + 1) * (ε / ((τ : ℝ)⁻¹ * T + 1)) := by
        nlinarith [norm_nonneg (f' - f)]
      rw [mul_div_cancel₀ _ hpos.ne'] at h4
      exact h3.trans_lt h4⟩
  let f₀ : C(Icc 0 T, H) := ContinuousMap.const _ v₀
  set C₀ : ℝ := ‖Φ f₀ - f₀‖
  have hpicard : ∀ (n : ℕ) (t : Icc 0 T),
      ‖(Φ^[n + 1] f₀) t - (Φ^[n] f₀) t‖ ≤ C₀ * ((τ : ℝ)⁻¹ * t.1) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t; rw [Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply]
      simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (Φ f₀ - f₀) t
    | succ n ih =>
      intro t
      have hstep : ‖(Φ^[n + 1 + 1] f₀) t - (Φ^[n + 1] f₀) t‖ =
          ‖Φ (Φ^[n + 1] f₀) t - Φ (Φ^[n] f₀) t‖ := by
        rw [Function.iterate_succ_apply' Φ (n + 1) f₀]; congr 3
        exact Function.iterate_succ_apply' Φ n f₀
      rw [hstep]
      have h2 := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun s ↦ ‖extendIcc hT_le (Φ^[n + 1] f₀) s - extendIcc hT_le (Φ^[n] f₀) s‖)
        (g := fun s ↦ C₀ * ((τ : ℝ)⁻¹ * s) ^ n / (n.factorial : ℝ)) t.2.1
        ((((continuous_extendIcc hT_le (Φ^[n + 1] f₀)).sub
          (continuous_extendIcc hT_le (Φ^[n] f₀))).norm).intervalIntegrable 0 t.1)
        (Continuous.intervalIntegrable (by fun_prop) 0 t.1) fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
          rw [extendIcc_eq_of_mem hT_le _ hsT, extendIcc_eq_of_mem hT_le _ hsT]; exact ih ⟨s, hsT⟩
      have hpow : ∫ s in (0 : ℝ)..t.1, s ^ n = t.1 ^ (n + 1) / ((n : ℝ) + 1) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t.1)
          (f := fun s : ℝ ↦ s ^ (n + 1) / ((n : ℝ) + 1)) (f' := fun s : ℝ ↦ s ^ n)
          (fun s _ ↦ ((hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)).congr_deriv (by
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp [hne]))
          (Continuous.intervalIntegrable (by fun_prop) 0 t.1)
        simpa only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] using hftc
      have h3 : ∫ s in (0 : ℝ)..t.1, C₀ * ((τ : ℝ)⁻¹ * s) ^ n / (n.factorial : ℝ) =
          C₀ * ((τ : ℝ)⁻¹) ^ n / (n.factorial : ℝ) * (t.1 ^ (n + 1) / ((n : ℝ) + 1)) := by
        rw [show (fun s : ℝ ↦ C₀ * ((τ : ℝ)⁻¹ * s) ^ n / (n.factorial : ℝ)) =
          fun s ↦ (C₀ * ((τ : ℝ)⁻¹) ^ n / (n.factorial : ℝ)) * s ^ n from by
            ext s; rw [mul_pow]; ring,
          intervalIntegral.integral_const_mul, hpow]
      refine ((hΦ_diff _ _ t).trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3)
        (inv_nonneg.2 hτ_pos.le))).trans_eq ?_
      have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ, pow_succ]
      push_cast; field_simp [hfac0, hn1]
  have hcauchy : CauchySeq (fun n ↦ Φ^[n] f₀) := cauchySeq_of_summable_dist <|
    Summable.of_nonneg_of_le (f := fun n ↦ C₀ * ((τ : ℝ)⁻¹ * T) ^ n / (n.factorial : ℝ))
      (fun _ ↦ dist_nonneg) (fun n ↦ by
      rw [dist_comm, dist_eq_norm, ContinuousMap.norm_le _ (div_nonneg
        (mul_nonneg (norm_nonneg (Φ f₀ - f₀))
          (pow_nonneg (mul_nonneg (inv_nonneg.2 hτ_pos.le) hT_le) n))
        (Nat.cast_nonneg _))]
      intro t
      exact (hpicard n t).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hτ_pos.le) t.2.1)
          (mul_le_mul_of_nonneg_left t.2.2 (inv_nonneg.2 hτ_pos.le)) n)
        (norm_nonneg (Φ f₀ - f₀)))
        (Nat.cast_nonneg _)))
      (by
        simpa only [mul_div_assoc] using
          (Real.summable_pow_div_factorial ((τ : ℝ)⁻¹ * T)).mul_left C₀)
  obtain ⟨u_star, hu_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfix : Φ u_star = u_star := tendsto_nhds_unique
    (by
      have h1 : Tendsto (fun n ↦ Φ (Φ^[n] f₀)) atTop (𝓝 (Φ u_star)) :=
        (hΦ_cont.tendsto u_star).comp hu_tendsto
      rwa [show (fun n ↦ Φ (Φ^[n] f₀)) = (fun n ↦ Φ^[n + 1] f₀) from
        funext fun n ↦ (Function.iterate_succ_apply' Φ n f₀).symm] at h1)
    (hu_tendsto.comp (tendsto_add_atTop_nat 1))
  let u : ℝ → H := fun t ↦ v₀ + ∫ s in (0 : ℝ)..t, (g s - A u_star s)
  have hu_eq : ∀ t ∈ Icc 0 T, u t = extendIcc hT_le u_star t := fun t ht ↦ by
    rw [extendIcc_eq_of_mem hT_le u_star ht, ← hfix]; rfl
  have hA_congr : (fun s ↦ (τ : ℝ)⁻¹ • (u s -
    proximalMap (φ s) τ (u s))) =ᵐ[volume.restrict (Ioo 0 T)]
      A u_star := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [A, hu_eq s (Ioo_subset_Icc_self hs)]
  have hD_congr : (fun s ↦ g s - (τ : ℝ)⁻¹ • (u s -
    proximalMap (φ s) τ (u s))) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun s ↦ g s - A u_star s) := by filter_upwards [hA_congr] with s hs; rw [hs]
  refine ⟨u, by simp [u], (continuous_extendIcc hT_le u_star).continuousOn.congr hu_eq,
    (LipschitzWith.const v₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hRHS_int u_star).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc),
    (hA_memLp u_star).ae_eq hA_congr.symm, (hg.sub (hA_memLp u_star)).ae_eq hD_congr.symm,
    fun t ht ↦ ?_, ?_⟩
  · simp only [u]; congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact (integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      hD_congr)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hRHS_int u_star).ae_hasDerivAt_integral, hA_congr] with t ht hd hAt
    rw [hAt]
    exact (hd (by rw [uIcc_of_le hT_le]; exact Ioo_subset_Icc_self ht) 0 left_mem_uIcc).const_add v₀

end Existence

/-! ### Uniform-in-`τ` `L∞` norm and `L¹` Moreau-envelope bounds -/

section UniformNormAndL1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

private abbrev YotsutaniReg (T : ℝ) (Z : Set ℝ) (α : ℝ) (φ : ℝ → H → EReal)
    (r K : ℝ) (g_r h_r : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T \ Z,
    ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
      0 ≤ (φ t w).toReal + K ∧
      ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
        ‖w' - w‖ ≤ |g_r s - g_r t| * ((φ t w).toReal + K) ^ α ∧
        (φ s w').toReal ≤ (φ t w).toReal + |h_r s - h_r t| * ((φ t w).toReal + K)

private lemma integrableOn_moreauEnvelope_of_sol (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {g : ℝ → H} {v₀ : H} {u : ℝ → H}
    (hu : IsMoreauODESolution φ T τ g v₀ u) :
    IntegrableOn (fun t ↦ moreauEnvelope (φ t) τ (u t)) (Ioo 0 T) volume := by
  obtain ⟨C₁, C₂, _, M₀, R₀, hC₁, _, _, hR₀, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  set R' : ℝ := max R 0
  set B : ℝ := max (C₁ * R' + C₂) (|M₀| + (R' + R₀) ^ 2 / (2 * (τ : ℝ)))
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hmeas := IsYotsutaniPotentialFamily.aestronglyMeasurable_moreauEnvelope_comp
    hφ hτ hτ1 le_rfl le_rfl
    ((hu.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  refine (integrable_const B).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ.ae_mem_sdiff] with t ht hts
  have hu_le : ‖u t‖ ≤ R' := (hR t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  have h1 := (hbdd t hts τ hτ hτ1 (u t)).1
  have h2 := (hbdd t hts τ hτ hτ1 (u t)).2.1
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
  have hsq : (‖u t‖ + R₀) ^ 2 ≤ (R' + R₀) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hR₀) (by linarith) 2
  have hdiv : (‖u t‖ + R₀) ^ 2 / (2 * (τ : ℝ)) ≤ (R' + R₀) ^ 2 / (2 * (τ : ℝ)) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have hlb : -(C₁ * R' + C₂) ≤ -C₁ * ‖u t‖ - C₂ := by nlinarith
    linarith [le_max_left (C₁ * R' + C₂) (|M₀| + (R' + R₀) ^ 2 / (2 * (τ : ℝ)))]
  · linarith [le_abs_self M₀, le_max_right (C₁ * R' + C₂) (|M₀| + (R' + R₀) ^ 2 / (2 * (τ : ℝ)))]

private lemma exists_partition_nat {a b : ℝ} {Z : Set ℝ} (hab : a < b) (hZ : volume Z = 0)
    (ha : a ∉ Z) (N : ℕ) (hN : 0 < N) :
    ∃ s : ℕ → ℝ, s 0 = a ∧ s N = b ∧ (∀ k < N, s k ∈ Ico a b \ Z) ∧
      (∀ k < N, s k < s (k + 1)) ∧ (∀ k < N, s (k + 1) - s k ≤ 2 * (b - a) / (N : ℝ)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hq : (0 : ℝ) ≤ (1 / 4 : ℝ) * (b - a) / (N : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hba.le) hN_pos.le
  have hpick : ∀ k : ℕ, ∃ x ∈ Ioo (a + ((k : ℝ) - 1 / 4) * (b - a) / (N : ℝ))
      (a + ((k : ℝ) + 1 / 4) * (b - a) / (N : ℝ)), x ∉ Z := fun k ↦
    exists_mem_Ioo_sdiff_null (by
      have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (show (k : ℝ) - 1 / 4 <
        (k : ℝ) + 1 / 4 by linarith) hba) hN_pos
      linarith) hZ
  choose p hp_mem hp_notZ using hpick
  let s : ℕ → ℝ := fun k ↦ if k = 0 then a else if k = N then b else p k
  have hpos : ∀ k ≤ N, a + ((k : ℝ) - 1 / 4) * (b - a) / (N : ℝ) ≤ s k ∧
      s k ≤ a + ((k : ℝ) + 1 / 4) * (b - a) / (N : ℝ) := fun k _ ↦ by
    simp only [s]
    split_ifs with h0 hN'
    · subst h0
      have hlo : a + ((0 : ℝ) - 1 / 4) * (b - a) / (N : ℝ) = a - (1 / 4) * (b - a) / (N : ℝ) := by
        ring
      have hhi : a + ((0 : ℝ) + 1 / 4) * (b - a) / (N : ℝ) = a + (1 / 4) * (b - a) / (N : ℝ) := by
        ring
      rw [Nat.cast_zero, hlo, hhi]; constructor <;> linarith
    · rw [hN']
      have hmul : (N : ℝ) * (b - a) / (N : ℝ) = b - a := mul_div_cancel_left₀ _ hN_pos.ne'
      have hlo : a + ((N : ℝ) - 1 / 4) * (b - a) / (N : ℝ) = b - (1 / 4) * (b - a) / (N : ℝ) := by
        rw [sub_mul, sub_div, hmul]; ring
      have hhi : a + ((N : ℝ) + 1 / 4) * (b - a) / (N : ℝ) = b + (1 / 4) * (b - a) / (N : ℝ) := by
        rw [add_mul, add_div, hmul]; ring
      rw [hlo, hhi]; constructor <;> linarith
    · exact ⟨(hp_mem k).1.le, (hp_mem k).2.le⟩
  have hstep : ∀ k < N, s k < s (k + 1) := fun k hk ↦ by
    have h1 := (hpos k hk.le).2
    have h2 := (hpos (k + 1) hk).1
    have hgap := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (show (k : ℝ) + 1 / 4 < ((k + 1 : ℕ) : ℝ) - 1 / 4 by push_cast; linarith) hba) hN_pos
    linarith
  have hmono : ∀ i j, i ≤ j → j ≤ N → s i ≤ s j := by
    intro i j hij hj
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstep m hj).le
  refine ⟨s, by simp [s], by simp [s, hN.ne'], fun k hk ↦ ?_, hstep, fun k hk ↦ ?_⟩
  · have ha_le : a ≤ s k := (by simp [s] : s 0 = a) ▸ hmono 0 k (Nat.zero_le k) hk.le
    have hlt_b : s k < b := (by simp [s, hN.ne'] : s N = b) ▸
      (hstep k hk).trans_le (hmono (k + 1) N hk le_rfl)
    refine ⟨⟨ha_le, hlt_b⟩, ?_⟩
    simp only [s]; split_ifs with h0 hN'
    · exact ha
    · exact absurd hN' hk.ne
    · exact hp_notZ k
  · have h1 := (hpos k hk.le).1
    have h2 := (hpos (k + 1) hk).2
    have hdiff : (((k + 1 : ℕ) : ℝ) + 1 / 4) * (b - a) / (N : ℝ) -
        ((k : ℝ) - 1 / 4) * (b - a) / (N : ℝ) = (3 / 2 : ℝ) * (b - a) / (N : ℝ) := by
      push_cast; ring
    have hle : (3 / 2 : ℝ) * (b - a) / (N : ℝ) ≤ 2 * (b - a) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith

private lemma abs_sub_le_sqrt_mul_L2 {g_r : ℝ → ℝ} {T : ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    |g_r b - g_r a| ≤ ∫ r in a..b, |deriv g_r r| ∧
      (∫ r in a..b, |deriv g_r r|) ≤ Real.sqrt (b - a) * ‖hg_lp2.toLp (deriv g_r)‖ := by
  have hsub : AbsolutelyContinuousOnInterval g_r a b :=
    hg_ac.mono (by rw [uIcc_of_le hab,
      uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb)
  have h1 : |g_r b - g_r a| ≤ ∫ r in a..b, |deriv g_r r| := by
    rw [← hsub.integral_deriv_eq_sub]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv g_r) hab
  have hsq_full : IntegrableOn (fun r ↦ |deriv g_r r| ^ 2) (Ioo 0 T) volume := by
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs] using hg_lp2.norm.integrable_sq
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab
    (intervalIntegrable_of_integrableOn_Ioo hsq_full ha hab hb)
  have hsq_le : (∫ r in a..b, |deriv g_r r| ^ 2) ≤ ‖hg_lp2.toLp (deriv g_r)‖ ^ 2 := by
    rw [← integral_sq_eq_norm_toLp_sq hg_lp2, intervalIntegral.integral_of_le hab,
      ← restrict_Ioo_eq_restrict_Ioc]
    have h := setIntegral_mono_set hsq_full (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo ha hb))
    simpa only [Real.norm_eq_abs] using h
  exact ⟨h1, hcs.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _))⟩

private lemma exists_reference_chain_nat (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {R₀ M₀ K : ℝ} (hK : 0 < K) {g_r h_r : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T)) (hreg : YotsutaniReg T Z α φ (R₀ + 1) K g_r h_r)
    {N : ℕ} {s : ℕ → ℝ} (hs_mem : ∀ k ≤ N, s k ∈ Icc 0 T \ Z)
    (hs_step : ∀ k < N, s k ≤ s (k + 1))
    (hsmall : ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T)) ^ α *
      (Real.sqrt (s N - s 0) * ‖hg_lp2.toLp (deriv g_r)‖) ≤ 1 / 2)
    {w₀ : H} (hw₀_top : φ (s 0) w₀ ≠ ⊤) (hw₀_norm : ‖w₀‖ ≤ R₀) (hw₀_val : (φ (s 0) w₀).toReal ≤
      M₀) :
    ∃ w : ℕ → H, w 0 = w₀ ∧
      (∀ k ≤ N, φ (s k) (w k) ≠ ⊤ ∧ ‖w k‖ ≤ R₀ + 1 ∧
        (φ (s k) (w k)).toReal + K ≤ (max M₀ 0 + K) * Real.exp (variationOnZero h_r T)) ∧
      (∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖) ≤ 1 / 2 := by
  set M₁ : ℝ := (max M₀ 0 + K) * Real.exp (variationOnZero h_r T)
  have hM₁_pos : 0 < M₁ := mul_pos (by linarith [le_max_right M₀ 0]) (Real.exp_pos _)
  have hs_mono : ∀ i j, i ≤ j → j ≤ N → s i ≤ s j := by
    intro i j hij hj
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (hs_step m hj)
  have hV_le : ∀ k ≤ N, variationOnZero h_r (s k) - variationOnZero h_r (s 0) ≤
      variationOnZero h_r T := fun k hk ↦ by
    have h1 := monotoneOn_variationOnZero hh_bv (hs_mem k hk).1 ⟨hφ.T_pos.le,
      le_rfl⟩ (hs_mem k hk).1.2
    linarith [variationOnZero_nonneg h_r (s 0)]
  have hdg_int : IntervalIntegrable (fun r ↦ |deriv g_r r|) volume 0 T :=
    (intervalIntegrable_of_memLp_two hφ.T_pos.le hg_lp2).norm
  have hdg_half : ∀ k ≤ N, M₁ ^ α * ∫ r in s 0..s k, |deriv g_r r| ≤ 1 / 2 := fun k hk ↦ by
    have hcs := (abs_sub_le_sqrt_mul_L2 hg_ac hg_lp2 (hs_mem 0 (Nat.zero_le N)).1.1
      (hs_mono 0 k (Nat.zero_le k) hk) (hs_mem k hk).1.2).2
    have hsqrt : Real.sqrt (s k - s 0) ≤ Real.sqrt (s N - s 0) :=
      Real.sqrt_le_sqrt (by linarith [hs_mono k N hk le_rfl])
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)))
      (Real.rpow_nonneg hM₁_pos.le _)).trans hsmall
  let P : ℕ → H → Prop := fun k x ↦
    φ (s k) x ≠ ⊤ ∧ ‖x - w₀‖ ≤ M₁ ^ α * ∫ r in s 0..s k, |deriv g_r r| ∧
    (φ (s k) x).toReal + K ≤ (max M₀ 0 + K) *
      Real.exp (variationOnZero h_r (s k) - variationOnZero h_r (s 0))
  have hnext : ∀ k < N, ∀ x : H, P k x → ∃ y : H, P (k + 1) y ∧
      ‖y - x‖ ≤ M₁ ^ α * ∫ r in s k..s (k + 1), |deriv g_r r| :=
        fun k hk x ⟨hx_top, hx_d, hx_v⟩ ↦ by
    have hx_norm : ‖x‖ ≤ R₀ + 1 := by
      have hd : ‖x - w₀‖ ≤ 1 / 2 := hx_d.trans (hdg_half k hk.le)
      calc ‖x‖ = ‖w₀ + (x - w₀)‖ := by abel_nf
        _ ≤ ‖w₀‖ + ‖x - w₀‖ := norm_add_le _ _
        _ ≤ R₀ + 1 := by linarith
    obtain ⟨hx_nn, hst⟩ := hreg (s k) (hs_mem k hk.le) x
      ⟨hx_top, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    obtain ⟨y, hy_top, hy_d, hy_v⟩ := hst (s (k + 1)) ⟨⟨hs_step k hk, (hs_mem (k + 1) hk).1.2⟩,
      (hs_mem (k + 1) hk).2⟩
    have hx_M₁ : (φ (s k) x).toReal + K ≤ M₁ :=
      hx_v.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hV_le k hk.le))
        (by linarith [le_max_right M₀ 0]))
    have hdg_s := (abs_sub_le_sqrt_mul_L2 hg_ac hg_lp2 (hs_mem k hk.le).1.1 (hs_step k hk)
      (hs_mem (k + 1) hk).1.2).1
    have hyx : ‖y - x‖ ≤ M₁ ^ α * ∫ r in s k..s (k + 1), |deriv g_r r| := by
      have h1 := hy_d.trans (mul_le_mul hdg_s (Real.rpow_le_rpow hx_nn hx_M₁ hφ.alpha_mem.1)
        (Real.rpow_nonneg hx_nn _)
          (intervalIntegral.integral_nonneg (hs_step k hk) fun _ _ ↦ abs_nonneg _))
      linarith
    have hy_d0 : ‖y - w₀‖ ≤ M₁ ^ α * ∫ r in s 0..s (k + 1), |deriv g_r r| := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hdg_int.mono_set (by
          rw [uIcc_of_le (hs_mono 0 k (Nat.zero_le k) hk.le), uIcc_of_le hφ.T_pos.le]
          exact Icc_subset_Icc (hs_mem 0 (Nat.zero_le N)).1.1 (hs_mem k hk.le).1.2))
        (hdg_int.mono_set (by
          rw [uIcc_of_le (hs_step k hk), uIcc_of_le hφ.T_pos.le]
          exact Icc_subset_Icc (hs_mem k hk.le).1.1 (hs_mem (k + 1) hk).1.2))
      calc ‖y - w₀‖ = ‖(y - x) + (x - w₀)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - w₀‖ := norm_add_le _ _
        _ ≤ M₁ ^ α * (∫ r in s 0..s k, |deriv g_r r|) +
            M₁ ^ α * (∫ r in s k..s (k + 1), |deriv g_r r|) := by linarith
        _ = M₁ ^ α * ∫ r in s 0..s (k + 1), |deriv g_r r| := by rw [← mul_add, hadd]
    have hy_v' : (φ (s (k + 1)) y).toReal + K ≤ (max M₀ 0 + K) *
        Real.exp (variationOnZero h_r (s (k + 1)) - variationOnZero h_r (s 0)) := by
      have hdh := abs_sub_le_variationOnZero_sub hh_bv (hs_mem k hk.le).1.1 (hs_step k hk)
        (hs_mem (k + 1) hk).1.2
      have h1 : (φ (s (k + 1)) y).toReal + K ≤ ((φ (s k) x).toReal + K) *
          Real.exp (variationOnZero h_r (s (k + 1)) - variationOnZero h_r (s k)) :=
        (by nlinarith [mul_le_mul_of_nonneg_right hdh hx_nn] : (φ (s (k + 1)) y).toReal + K ≤
          ((φ (s k) x).toReal + K) * (1 + (variationOnZero h_r (s (k + 1)) -
            variationOnZero h_r (s k)))).trans (mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (variationOnZero h_r (s (k + 1)) -
                variationOnZero h_r (s k))]) hx_nn)
      refine (h1.trans (mul_le_mul_of_nonneg_right hx_v (Real.exp_pos _).le)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact ⟨y, ⟨hy_top, hy_d0, hy_v'⟩, hyx⟩
  classical
  let stepFn : ℕ → H → H := fun k x ↦
    if h : k < N ∧ P k x then Classical.choose (hnext k h.1 x h.2) else x
  let w : ℕ → H := fun k ↦ Nat.rec w₀ stepFn k
  have hPw : ∀ k ≤ N, P k (w k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨hw₀_top, ?_, ?_⟩
      · simp [w, intervalIntegral.integral_same]
      · change (φ (s 0) w₀).toReal + K ≤ _
        simp only [sub_self, Real.exp_zero, mul_one]; linarith [le_max_left M₀ 0]
    | succ k ih =>
      have hk_lt : k < N := hk
      have hpk := ih hk_lt.le
      have hspec := Classical.choose_spec (hnext k hk_lt (w k) hpk)
      change P (k + 1) (stepFn k (w k))
      simp only [stepFn, hk_lt, hpk, and_self, ↓reduceDIte]
      exact hspec.1
  have hstep_w : ∀ k < N, ‖w (k + 1) - w k‖ ≤ M₁ ^ α * ∫ r in s k..s (k + 1), |deriv g_r r| := by
    intro k hk
    have hpk := hPw k hk.le
    have hspec := Classical.choose_spec (hnext k hk (w k) hpk)
    change ‖stepFn k (w k) - w k‖ ≤ _
    simp only [stepFn, hk, hpk, and_self, ↓reduceDIte]
    exact hspec.2
  refine ⟨w, rfl, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨htop, hd, hv⟩ := hPw k hk
    have hd_half : ‖w k - w₀‖ ≤ 1 / 2 := hd.trans (hdg_half k hk)
    refine ⟨htop, ?_, hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hV_le k hk))
      (by linarith [le_max_right M₀ 0]))⟩
    calc ‖w k‖ = ‖w₀ + (w k - w₀)‖ := by abel_nf
      _ ≤ ‖w₀‖ + ‖w k - w₀‖ := norm_add_le _ _
      _ ≤ R₀ + 1 := by linarith
  · calc ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖
        ≤ ∑ k ∈ Finset.range N, M₁ ^ α * ∫ r in s k..s (k + 1), |deriv g_r r| :=
          Finset.sum_le_sum fun k hk ↦ hstep_w k (Finset.mem_range.1 hk)
      _ = M₁ ^ α * ∑ k ∈ Finset.range N, ∫ r in s k..s (k + 1), |deriv g_r r| :=
          (Finset.mul_sum _ _ _).symm
      _ = M₁ ^ α * ∫ r in s 0..s N, |deriv g_r r| := by
          rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hdg_int.mono_set (by
            rw [uIcc_of_le (hs_step k hk), uIcc_of_le hφ.T_pos.le]
            exact Icc_subset_Icc (hs_mem k hk.le).1.1 (hs_mem (k + 1) hk).1.2)]
      _ ≤ 1 / 2 := hdg_half N le_rfl

private lemma moreauODE_one_mesh_step (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {R₀ K V_T M₁ R_ab ω : ℝ} (hK : 0 < K) (hV_nn : 0 ≤ V_T)
    {g_r h_r : ℝ → ℝ} (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T)) (hreg : YotsutaniReg T Z α φ (R₀ + 1) K g_r h_r)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {v₀ : H} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {u : ℝ → H} (hu : IsMoreauODESolution φ T τ g v₀ u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T \ Z) (ht₂ : t₂ ∈ Icc 0 T \ Z) (ht₁₂ : t₁ ≤ t₂)
    (hu_le : ∀ t ∈ Icc t₁ t₂, ‖u t‖ ≤ R_ab)
    (hω : M₁ ^ α * (Real.sqrt (t₂ - t₁) * ‖hg_lp2.toLp (deriv g_r)‖) ≤ ω)
    (hVT : variationOnZero h_r T ≤ V_T)
    {w₁ : H} (hw₁_top : φ t₁ w₁ ≠ ⊤) (hw₁_norm : ‖w₁‖ ≤ R₀ + 1)
    (hw₁_val : (φ t₁ w₁).toReal + K ≤ M₁) :
    ‖u t₂ - w₁‖ ^ 2 / 2 - ‖u t₁ - w₁‖ ^ 2 / 2 +
      ∫ t in t₁..t₂, moreauEnvelope (φ t) τ (u t) ≤
    (R_ab + R₀ + 1) * (∫ t in t₁..t₂, ‖g t‖) + M₁ * (1 + V_T) * (t₂ - t₁) +
    ω * ∫ t in t₁..t₂, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ := by
  set A_u : ℝ → H := fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))
  have hsub_uIcc : uIcc t₁ t₂ ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht₁₂, uIcc_of_le hφ.T_pos.le]; exact Icc_subset_Icc ht₁.1.1 ht₂.1.2
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ ‖u t - w₁‖ ^ 2 / 2) t₁ t₂ :=
    ((hu.ac.sub (LipschitzWith.const w₁).lipschitzOnWith.absolutelyContinuousOnInterval).mono
      hsub_uIcc).comp_of_contDiffAt fun _ _ ↦ ((contDiff_norm_sq ℝ).div_const 2).contDiffAt
  have h1_int := ((intervalIntegrable_of_memLp_two hφ.T_pos.le hg).norm.mono_set
    hsub_uIcc).const_mul (R_ab + R₀ + 1)
  have h2_int : IntervalIntegrable (fun _ : ℝ ↦ M₁ * (1 + V_T)) volume t₁ t₂ :=
    intervalIntegrable_const
  have h3_int := (intervalIntegrable_of_integrableOn_Ioo
    (integrableOn_moreauEnvelope_of_sol hφ hτ hτ1 hu) le_rfl hφ.T_pos.le le_rfl).mono_set hsub_uIcc
  have h4_int := ((intervalIntegrable_of_memLp_two hφ.T_pos.le hu.memLp_yosida).norm.mono_set
    hsub_uIcc).const_mul ω
  have hae : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
      deriv (fun r ↦ ‖u r - w₁‖ ^ 2 / 2) t ≤
        (R_ab + R₀ + 1) * ‖g t‖ + M₁ * (1 + V_T) - moreauEnvelope (φ t) τ (u t) +
          ω * ‖A_u t‖ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hle : volume.restrict (Ioo t₁ t₂) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo ht₁.1.1 ht₂.1.2) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hle hφ.ae_mem_sdiff,
      ae_mono hle hu.ae_hasDerivAt] with t ht hts hd
    have hdf : HasDerivAt (fun r ↦ ‖u r - w₁‖ ^ 2 / 2) ⟪u t - w₁, g t - A_u t⟫_ℝ t :=
      ((hd.sub_const w₁).norm_sq.div_const 2).congr_deriv
        (by change (2 * ⟪u t - w₁, g t - A_u t⟫_ℝ) / 2 = _; ring)
    rw [hdf.deriv, inner_sub_right]
    have hg_term : ⟪u t - w₁, g t⟫_ℝ ≤ (R_ab + R₀ + 1) * ‖g t‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith [hu_le t (Ioo_subset_Icc_self ht)])) (norm_nonneg _))
    obtain ⟨hw_nn, hreg_t⟩ :=
      hreg t₁ ht₁ w₁ ⟨hw₁_top, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    obtain ⟨w_t, hwt_top, hwt_dist, hwt_val⟩ := hreg_t t ⟨⟨ht.1.le, hts.1.2⟩, hts.2⟩
    have hwt_dist_ω : ‖w_t - w₁‖ ≤ ω := by
      have hdg := abs_sub_le_sqrt_mul_L2 hg_ac hg_lp2 ht₁.1.1 ht.1.le hts.1.2
      have h1 : |g_r t - g_r t₁| ≤ Real.sqrt (t₂ - t₁) * ‖hg_lp2.toLp (deriv g_r)‖ :=
        (hdg.1.trans hdg.2).trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (by linarith [ht.2])) (norm_nonneg _))
      have h2 := mul_le_mul h1 (Real.rpow_le_rpow hw_nn hw₁_val hφ.alpha_mem.1)
        (Real.rpow_nonneg hw_nn _) (by positivity)
      linarith [hwt_dist, h2, hω]
    have hwt_me : moreauEnvelope (φ t) τ w_t ≤ M₁ * (1 + V_T) := by
      have hle := TauCeti.moreauEnvelope_le_toReal_add_div
        (IsYotsutaniPotentialFamily.isProper hφ hts)
        (hφ.convex_epigraph t hts) (hφ.lsc t hts) hτ w_t hwt_top
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at hle
      have hdh : |h_r t - h_r t₁| ≤ V_T := by
        have h1 := abs_sub_le_variationOnZero_sub hh_bv ht₁.1.1 ht.1.le hts.1.2
        have h2 := monotoneOn_variationOnZero hh_bv hts.1 ⟨hφ.T_pos.le, le_rfl⟩ hts.1.2
        linarith [variationOnZero_nonneg h_r t₁]
      have hval1 : (φ t w_t).toReal ≤ (φ t₁ w₁).toReal + V_T * M₁ :=
        hwt_val.trans (add_le_add_right (mul_le_mul hdh hw₁_val hw_nn hV_nn) _)
      linarith
    have hconv_me : -⟪u t - w_t, A_u t⟫_ℝ ≤
        moreauEnvelope (φ t) τ w_t - moreauEnvelope (φ t) τ (u t) := by
      have hs := TauCeti.div_norm_sub_proximalMap_sq_le_moreauEnvelope_sub
        (IsYotsutaniPotentialFamily.isProper hφ hts)
        (hφ.convex_epigraph t hts) (hφ.lsc t hts) hτ (u t) (w_t - u t)
      rw [add_sub_cancel] at hs
      have hτ_pos : (0 : ℝ) < (τ : ℝ) := hτ
      have hnn : 0 ≤ ‖(u t - proximalMap (φ t) τ (u t)) -
          (w_t - proximalMap (φ t) τ w_t)‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
      have hcomm : ⟪(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t)), w_t - u t⟫_ℝ =
          -⟪u t - w_t, A_u t⟫_ℝ := by
        rw [real_inner_comm, show w_t - u t = -(u t - w_t) by abel, inner_neg_left]
      linarith
    have hdiff_w : -⟪w_t - w₁, A_u t⟫_ℝ ≤ ω * ‖A_u t‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans (by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_right hwt_dist_ω (norm_nonneg _))
    have hinner_split : ⟪u t - w₁, A_u t⟫_ℝ = ⟪u t - w_t, A_u t⟫_ℝ + ⟪w_t - w₁, A_u t⟫_ℝ := by
      rw [show u t - w₁ = (u t - w_t) + (w_t - w₁) by abel, inner_add_left]
    linarith
  have hint := intervalIntegral.integral_mono_ae_restrict ht₁₂ hac.intervalIntegrable_deriv
    (((h1_int.add h2_int).sub h3_int).add h4_int) hae
  rw [hac.integral_deriv_eq_sub,
    intervalIntegral.integral_add ((h1_int.add h2_int).sub h3_int) h4_int,
    intervalIntegral.integral_sub (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const,
      smul_eq_mul] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  have hmul_eq : (t₂ - t₁) * (M₁ * (1 + V_T)) = M₁ * (1 + V_T) * (t₂ - t₁) := by ring
  linarith only [hint, hmul_eq]

private lemma moreauODE_short_interval_bound (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {R₀ M₀ C₁ C₂ K M_g : ℝ} (hR₀ : 0 ≤ R₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 < K)
    (hMg : 0 ≤ M_g)
    (href : ∀ t ∈ Icc 0 T \ Z, ∃ w : H, φ t w ≠ ⊤ ∧ ‖w‖ ≤ R₀ ∧ (φ t w).toReal ≤ M₀)
    {g_r h_r : ℝ → ℝ} (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T)) (hreg : YotsutaniReg T Z α φ (R₀ + 1) K g_r h_r)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {v₀ : H} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hg_le : ‖hg.toLp g‖ ≤ M_g)
    {u : ℝ → H} (hu : IsMoreauODESolution φ T τ g v₀ u)
    {a b R_ab : ℝ} (ha : a ∈ Icc 0 T \ Z) (hb : b ∈ Icc 0 T \ Z) (hab : a ≤ b)
    (hR_ab : 0 ≤ R_ab) (hu_le : ∀ t ∈ Icc a b, ‖u t‖ ≤ R_ab)
    (hsmall : ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T)) ^ α *
      (Real.sqrt (b - a) * ‖hg_lp2.toLp (deriv g_r)‖) ≤ 1 / 2) :
    ‖u b‖ ^ 2 / 4 + ∫ t in a..b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) ≤
      (‖u a‖ + R₀) ^ 2 / 2 + (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 +
      (R₀ + 1) * (Real.sqrt T * M_g) +
      ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T) * (1 + variationOnZero h_r T) + C₂) * T +
      (1 / 2 + Real.sqrt T * M_g + C₁ * T) * R_ab := by
  have hT_pos : 0 < T := hφ.T_pos
  set V_T : ℝ := variationOnZero h_r T
  set M₁ : ℝ := (max M₀ 0 + K) * Real.exp V_T
  have hV_nn : 0 ≤ V_T := variationOnZero_nonneg h_r T
  have hM₁_pos : 0 < M₁ := mul_pos (by linarith [le_max_right M₀ 0]) (Real.exp_pos _)
  set RHS : ℝ := (‖u a‖ + R₀) ^ 2 / 2 + (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 +
    (R₀ + 1) * (Real.sqrt T * M_g) + (M₁ * (1 + V_T) + C₂) * T +
    (1 / 2 + Real.sqrt T * M_g + C₁ * T) * R_ab
  change ‖u b‖ ^ 2 / 4 + ∫ t in a..b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) ≤ RHS
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [intervalIntegral.integral_same, add_zero]
    have h1 : 0 ≤ (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 + (R₀ + 1) * (Real.sqrt T * M_g) +
        (M₁ * (1 + V_T) + C₂) * T + (1 / 2 + Real.sqrt T * M_g + C₁ * T) * R_ab := by positivity
    simp only [RHS]; nlinarith [norm_nonneg (u a), sq_nonneg ‖u a‖]
  obtain ⟨w₀, hw₀_top, hw₀_norm, hw₀_val⟩ := href a ha
  set A_u : ℝ → H := fun t ↦ (τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))
  have hme_int : IntervalIntegrable (fun t ↦ moreauEnvelope (φ t) τ (u t)) volume 0 T :=
    intervalIntegrable_of_integrableOn_Ioo (integrableOn_moreauEnvelope_of_sol hφ hτ hτ1 hu)
      le_rfl hT_pos.le le_rfl
  have hAu_int : IntervalIntegrable (fun t ↦ ‖A_u t‖) volume 0 T :=
    (intervalIntegrable_of_memLp_two hT_pos.le hu.memLp_yosida).norm
  have hg_int : IntervalIntegrable (fun t ↦ ‖g t‖) volume 0 T :=
    (intervalIntegrable_of_memLp_two hT_pos.le hg).norm
  have hg_le_ab : (∫ t in a..b, ‖g t‖) ≤ Real.sqrt T * M_g := by
    have hsq_full : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Ioo 0 T) volume := hg.norm.integrable_sq
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab
      (intervalIntegrable_of_integrableOn_Ioo hsq_full ha.1.1 hab hb.1.2)
    have hsq_le : (∫ t in a..b, ‖g t‖ ^ 2) ≤ M_g ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
      have h1 := setIntegral_mono_set hsq_full (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo ha.1.1 hb.1.2))
      rw [integral_sq_eq_norm_toLp_sq hg] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hg_le 2)
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith [ha.1.1, hb.1.2]))
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hMg)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  set C_err : ℝ := M₁ ^ α * ‖hg_lp2.toLp (deriv g_r)‖ * ∫ t in a..b, ‖A_u t‖
  have hN_bound : ∀ N : ℕ, 0 < N →
      ‖u b‖ ^ 2 / 4 + ∫ t in a..b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) ≤
        RHS + C_err * Real.sqrt (2 * (b - a) / (N : ℝ)) := fun N hN ↦ by
    obtain ⟨s, hs0, hsN, hs_ico, hs_step, hs_mesh⟩ :=
      exists_partition_nat hab_lt hφ.measure_null ha.2 N hN
    have hs_mem : ∀ k ≤ N, s k ∈ Icc 0 T \ Z := fun k hk ↦ by
      rcases hk.eq_or_lt with rfl | hlt
      · rwa [hsN]
      · have hm := hs_ico k hlt
        exact ⟨⟨ha.1.1.trans hm.1.1, hm.1.2.le.trans hb.1.2⟩, hm.2⟩
    have hs_ab : ∀ k ≤ N, s k ∈ Icc a b := fun k hk ↦ by
      rcases hk.eq_or_lt with rfl | hlt
      · rw [hsN]; exact ⟨hab, le_rfl⟩
      · exact ⟨(hs_ico k hlt).1.1, (hs_ico k hlt).1.2.le⟩
    obtain ⟨w, hw0, hw_prop, hw_sum⟩ := exists_reference_chain_nat hφ hK hg_ac hg_lp2 hh_bv hreg
      hs_mem (fun k hk ↦ (hs_step k hk).le) (by rwa [hs0, hsN]) (by rwa [hs0]) hw₀_norm
      (by rwa [hs0])
    set ω : ℝ := M₁ ^ α * (Real.sqrt (2 * (b - a) / (N : ℝ)) * ‖hg_lp2.toLp (deriv g_r)‖)
    have hstep_k : ∀ k ∈ Finset.range N,
        (‖u (s (k + 1)) - w (k + 1)‖ ^ 2 / 2 - ‖u (s k) - w k‖ ^ 2 / 2) +
          ∫ t in s k..s (k + 1), moreauEnvelope (φ t) τ (u t) ≤
        (R_ab + R₀ + 3 / 2) * ‖w (k + 1) - w k‖ +
        (R_ab + R₀ + 1) * (∫ t in s k..s (k + 1), ‖g t‖) +
        M₁ * (1 + V_T) * (s (k + 1) - s k) + ω * ∫ t in s k..s (k + 1), ‖A_u t‖ := fun k hk ↦ by
      have hk_lt : k < N := Finset.mem_range.1 hk
      have hjump : ‖u (s (k + 1)) - w (k + 1)‖ ^ 2 / 2 - ‖u (s (k + 1)) - w k‖ ^ 2 / 2 ≤
          (R_ab + R₀ + 3 / 2) * ‖w (k + 1) - w k‖ := by
        have hid : ‖u (s (k + 1)) - w (k + 1)‖ ^ 2 - ‖u (s (k + 1)) - w k‖ ^ 2 =
            -2 * ⟪u (s (k + 1)) - w k, w (k + 1) - w k⟫_ℝ + ‖w (k + 1) - w k‖ ^ 2 := by
          rw [show u (s (k + 1)) - w (k + 1) = (u (s (k + 1)) - w k) - (w (k + 1) - w k) by abel,
            norm_sub_sq_real]; ring
        have hcs : -⟪u (s (k + 1)) - w k, w (k + 1) - w k⟫_ℝ ≤
            ‖u (s (k + 1)) - w k‖ * ‖w (k + 1) - w k‖ := by
          rw [← inner_neg_left]; simpa only [norm_neg] using
            real_inner_le_norm (-(u (s (k + 1)) - w k)) _
        have hn1 : ‖u (s (k + 1)) - w k‖ ≤ R_ab + R₀ + 1 :=
          (norm_sub_le _ _).trans (by linarith [hu_le _ (hs_ab (k +
            1) hk_lt), (hw_prop k hk_lt.le).2.1])
        have hd1 : ‖w (k + 1) - w k‖ ≤ 1 := by
          have h1 := Finset.single_le_sum (f :=
            fun i ↦ ‖w (i + 1) - w i‖) (fun _ _ ↦ norm_nonneg _) hk
          linarith
        nlinarith [norm_nonneg (w (k + 1) - w k)]
      have hmesh := moreauODE_one_mesh_step hφ hK hV_nn hg_ac hg_lp2 hh_bv hreg hτ hτ1 hg hu
        (hs_mem k hk_lt.le) (hs_mem (k + 1) hk_lt) (hs_step k hk_lt).le
        (fun t ht ↦ hu_le t ⟨(hs_ab k hk_lt.le).1.trans ht.1, ht.2.trans (hs_ab (k + 1) hk_lt).2⟩)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hs_mesh k hk_lt)) (norm_nonneg _)) (Real.rpow_nonneg hM₁_pos.le _))
        le_rfl (hw_prop k hk_lt.le).1 (hw_prop k hk_lt.le).2.1 (hw_prop k hk_lt.le).2.2
      linarith
    have hsum := Finset.sum_le_sum hstep_k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_range_sub (fun k ↦ ‖u (s k) - w k‖ ^ 2 / 2) N, Finset.sum_range_sub s N] at hsum
    have hsum_i : ∀ (f : ℝ → ℝ), IntervalIntegrable f volume 0 T →
        ∑ k ∈ Finset.range N, (∫ t in s k..s (k + 1), f t) = ∫ t in a..b, f t := fun f hf ↦ by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hf.mono_set (by
        rw [uIcc_of_le (hs_step k hk).le, uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc (hs_mem k hk.le).1.1 (hs_mem (k + 1) hk).1.2), hs0, hsN]
    rw [hs0, hsN, hw0, hsum_i _ hme_int, hsum_i _ hg_int, hsum_i _ hAu_int] at hsum
    have hstart : ‖u a - w₀‖ ^ 2 / 2 ≤ (‖u a‖ + R₀) ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2) (by norm_num)
    have hend : ‖u b‖ ^ 2 / 4 - (R₀ + 1) ^ 2 / 2 ≤ ‖u b - w N‖ ^ 2 / 2 := by
      have htri : ‖u b‖ ≤ ‖u b - w N‖ + ‖w N‖ := by
        calc ‖u b‖ = ‖(u b - w N) + w N‖ := by abel_nf
          _ ≤ ‖u b - w N‖ + ‖w N‖ := norm_add_le _ _
      have hwN : ‖w N‖ ≤ R₀ + 1 := (hw_prop N le_rfl).2.1
      nlinarith [norm_nonneg (u b), norm_nonneg (u b - w N), norm_nonneg (w N), hR₀,
        sq_nonneg (‖u b - w N‖ - ‖w N‖)]
    have hadd_C : (∫ t in a..b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂)) ≤
        (∫ t in a..b, moreauEnvelope (φ t) τ (u t)) + (C₁ * R_ab + C₂) * T := by
      have hu_n_int : IntervalIntegrable (fun t ↦ C₁ * ‖u t‖ + C₂) volume a b := by
        have hc : ContinuousOn (fun t ↦ C₁ * ‖u t‖ + C₂) (uIcc a b) := by
          rw [uIcc_of_le hab]
          exact ((hu.continuousOn.mono (Icc_subset_Icc ha.1.1 hb.1.2)).norm.const_mul C₁).add
            continuousOn_const
        exact hc.intervalIntegrable
      have hsub_ab : uIcc a b ⊆ uIcc 0 T := by
        rw [uIcc_of_le hab, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc ha.1.1 hb.1.2
      rw [show (fun t ↦ moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) =
        fun t ↦ moreauEnvelope (φ t) τ (u t) + (C₁ * ‖u t‖ + C₂) from by ext t; ring,
        intervalIntegral.integral_add (hme_int.mono_set hsub_ab) hu_n_int]
      have hc_le := intervalIntegral.integral_mono_on hab hu_n_int
        (intervalIntegrable_const (c := C₁ * R_ab + C₂)) fun t ht ↦ by nlinarith [hu_le t ht]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hc_le
      have hba_T : b - a ≤ T := by linarith [ha.1.1, hb.1.2]
      have hprod : (b - a) * (C₁ * R_ab + C₂) ≤ (C₁ * R_ab + C₂) * T := by
        have hnn : 0 ≤ C₁ * R_ab + C₂ := by positivity
        nlinarith
      linarith only [hc_le, hprod]
    have hjump_tot : (R_ab + R₀ + 3 / 2) * (∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖) ≤
        (R_ab + R₀ + 3 / 2) / 2 :=
      (mul_le_mul_of_nonneg_left hw_sum (by positivity)).trans_eq (by ring)
    have hg_tot : (R_ab + R₀ + 1) * (∫ t in a..b, ‖g t‖) ≤ (R_ab + R₀ + 1) * (Real.sqrt T * M_g) :=
      mul_le_mul_of_nonneg_left hg_le_ab (by positivity)
    have hba_T : M₁ * (1 + V_T) * (b - a) ≤ M₁ * (1 + V_T) * T :=
      mul_le_mul_of_nonneg_left (by linarith [ha.1.1, hb.1.2]) (by positivity)
    have herr_eq : ω * (∫ t in a..b, ‖A_u t‖) = C_err * Real.sqrt (2 * (b - a) / (N : ℝ)) := by
      simp only [ω, C_err]; ring
    have hrhs_eq : (‖u a‖ + R₀) ^ 2 / 2 + (R₀ + 1) ^ 2 / 2 + (R_ab + R₀ + 3 / 2) / 2 +
        (R_ab + R₀ + 1) * (Real.sqrt T * M_g) + M₁ * (1 + V_T) * T + (C₁ * R_ab + C₂) * T =
          RHS := by
      dsimp only [RHS]; ring
    have hstep1 : ‖u b‖ ^ 2 / 4 - (R₀ + 1) ^ 2 / 2 - (‖u a‖ + R₀) ^ 2 / 2 +
        ∫ t in a..b, moreauEnvelope (φ t) τ (u t) ≤
        ‖u b - w N‖ ^ 2 / 2 - ‖u a - w₀‖ ^ 2 / 2 + ∫ t in a..b, moreauEnvelope (φ t) τ (u t) := by
      linarith only [hstart, hend]
    have hstep2 : ((R_ab + R₀ + 3 / 2) * ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖ +
        (R_ab + R₀ + 1) * ∫ t in a..b, ‖g t‖) + M₁ * (1 + V_T) * (b - a) +
        ω * ∫ t in a..b, ‖A_u t‖ ≤
        (R_ab + R₀ + 3 / 2) / 2 + (R_ab + R₀ + 1) * (Real.sqrt T * M_g) +
        M₁ * (1 + V_T) * T + C_err * Real.sqrt (2 * (b - a) / (N : ℝ)) := by
      linarith only [hjump_tot, hg_tot, hba_T, herr_eq]
    have hstep3 := (hstep1.trans hsum).trans hstep2
    linarith only [hstep3, hadd_C, hrhs_eq]
  have htend : Tendsto (fun n : ℕ ↦ RHS + C_err * Real.sqrt (2 * (b - a) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 RHS) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (b - a))
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (b - a) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h1
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (h2.const_mul C_err)
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hN_bound (n + 1) (Nat.succ_pos n))

private lemma moreauODE_subinterval_norm_and_L1 (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {R₀ M₀ C₁ C₂ K M_g : ℝ} (hR₀ : 0 ≤ R₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 < K)
    (hMg : 0 ≤ M_g)
    (href : ∀ t ∈ Icc 0 T \ Z, ∃ w : H, φ t w ≠ ⊤ ∧ ‖w‖ ≤ R₀ ∧ (φ t w).toReal ≤ M₀)
    (hlow : ∀ t ∈ Icc 0 T \ Z, ∀ τ : ℝ≥0, 0 < τ → τ ≤ 1 → ∀ x : H,
      -C₁ * ‖x‖ - C₂ ≤ moreauEnvelope (φ t) τ x)
    {g_r h_r : ℝ → ℝ} (hg_ac : AbsolutelyContinuousOnInterval g_r 0 T)
    (hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)))
    (hh_bv : BoundedVariationOn h_r (Icc 0 T)) (hreg : YotsutaniReg T Z α φ (R₀ + 1) K g_r h_r)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {v₀ : H} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hg_le : ‖hg.toLp g‖ ≤ M_g)
    {u : ℝ → H} (hu : IsMoreauODESolution φ T τ g v₀ u)
    {a b A_a B₀ : ℝ} (ha : a ∈ Ico 0 T \ Z) (hb_le : b ≤ T) (hab : a < b)
    (hA_eq : A_a = (‖u a‖ + R₀) ^ 2 / 2 + (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 +
      (R₀ + 1) * (Real.sqrt T * M_g) +
      ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T) * (1 + variationOnZero h_r T) + C₂) * T)
    (hB_eq : B₀ = 1 / 2 + Real.sqrt T * M_g + C₁ * T)
    (hsmall : ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T)) ^ α *
      (Real.sqrt (b - a) * ‖hg_lp2.toLp (deriv g_r)‖) ≤ 1 / 2) :
    (∀ t ∈ Icc a b, ‖u t‖ ≤ 4 * B₀ + A_a + 1) ∧
      (∫ t in Ioo a b, |moreauEnvelope (φ t) τ (u t)|) ≤
        A_a + B₀ * (4 * B₀ + A_a + 1) + (C₁ * (4 * B₀ + A_a + 1) + C₂) * T := by
  have hT_pos : 0 < T := hφ.T_pos
  have hV_nn : 0 ≤ variationOnZero h_r T := variationOnZero_nonneg h_r T
  have hM₁_pos : 0 < (max M₀ 0 + K) * Real.exp (variationOnZero h_r T) :=
    mul_pos (by linarith [le_max_right M₀ 0]) (Real.exp_pos _)
  have hA_nn : 0 ≤ A_a := by rw [hA_eq]; positivity
  have hB_nn : 0 ≤ B₀ := by rw [hB_eq]; positivity
  set R_next : ℝ := 4 * B₀ + A_a + 1
  have hu_cont : ContinuousOn (fun t ↦ ‖u t‖) (Icc a b) :=
    (hu.continuousOn.mono (Icc_subset_Icc ha.1.1 hb_le)).norm
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hu_cont
  set R_ab : ℝ := ‖u t_max‖
  have hu_le_Rab : ∀ t ∈ Icc a b, ‖u t‖ ≤ R_ab := fun t ht ↦ ht_max ht
  have hme_int := integrableOn_moreauEnvelope_of_sol hφ hτ hτ1 hu
  have hstep_at : ∀ t₁ ∈ Icc a b \ Z,
      ‖u t₁‖ ^ 2 / 4 + ∫ t in a..t₁, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) ≤
        A_a + B₀ * R_ab := fun t₁ ht₁ ↦ by
    have hsm : ((max M₀ 0 + K) * Real.exp (variationOnZero h_r T)) ^ α *
        (Real.sqrt (t₁ - a) * ‖hg_lp2.toLp (deriv g_r)‖) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [ht₁.1.2])) (norm_nonneg _))
        (Real.rpow_nonneg hM₁_pos.le _)).trans hsmall
    have hst := moreauODE_short_interval_bound hφ hR₀ hC₁ hC₂ hK hMg href hg_ac hg_lp2 hh_bv hreg
      hτ hτ1 hg hg_le hu ⟨⟨ha.1.1, ha.1.2.le⟩, ha.2⟩
      ⟨⟨ha.1.1.trans ht₁.1.1, ht₁.1.2.trans hb_le⟩, ht₁.2⟩ ht₁.1.1 (norm_nonneg _)
      (fun t ht ↦ hu_le_Rab t ⟨ht.1, ht.2.trans ht₁.1.2⟩) hsm
    rw [hA_eq, hB_eq]; exact hst
  have hint_nn : ∀ t₁ ∈ Icc a b,
      0 ≤ ∫ t in a..t₁, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) := fun t₁ ht₁ ↦ by
    rw [intervalIntegral.integral_of_le ht₁.1, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.1.1 (ht₁.2.trans hb_le))
      le_rfl) hφ.ae_mem_sdiff] with t hts
    have h := hlow t hts τ hτ hτ1 (u t)
    change 0 ≤ moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂
    linarith
  have hR_ab_sq : R_ab ^ 2 / 4 ≤ A_a + B₀ * R_ab := by
    have hseq : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Icc a b \ Z) ∧ Tendsto s atTop (𝓝 t_max) := by
      rcases ht_max_mem.2.eq_or_lt with h_eq | h_lt
      · obtain ⟨s, hsm, _, hst⟩ := exists_seq_Ioo_sdiff_tendsto_right hab hφ.measure_null
        exact ⟨s, fun n ↦ ⟨Ioo_subset_Icc_self (hsm n).1, (hsm n).2⟩, h_eq ▸ hst⟩
      · obtain ⟨s, hsm, hst⟩ := exists_seq_Ioo_sdiff_tendsto_left h_lt hφ.measure_null
        exact ⟨s, fun n ↦ ⟨⟨ht_max_mem.1.trans (hsm n).1.1.le, (hsm n).1.2.le⟩, (hsm n).2⟩, hst⟩
    obtain ⟨s, hsm, hst⟩ := hseq
    have htend : Tendsto (fun n ↦ ‖u (s n)‖ ^ 2 / 4) atTop (𝓝 (R_ab ^ 2 / 4)) :=
      (((hu_cont t_max ht_max_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hst
          (Eventually.of_forall fun n ↦ (hsm n).1))).pow 2).div_const 4
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦ by
      linarith [hstep_at (s n) (hsm n), hint_nn (s n) (hsm n).1])
  have hR_ab_le : R_ab ≤ R_next := by
    by_contra hgt; push Not at hgt
    have h1 : (R_ab - 2 * B₀) ^ 2 ≤ 4 * A_a + 4 * B₀ ^ 2 := by nlinarith
    have h2 : 2 * B₀ + A_a + 1 < R_ab - 2 * B₀ := by linarith
    nlinarith [sq_nonneg (A_a - 1)]
  refine ⟨fun t ht ↦ (hu_le_Rab t ht).trans hR_ab_le, ?_⟩
  obtain ⟨b_n, hb_n_mem, hb_n_mono, hb_n_tend⟩ :=
    exists_seq_Ioo_sdiff_tendsto_right hab hφ.measure_null
  have hpos_int : IntegrableOn (fun t ↦ moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂)
      (Ioo a b) volume := by
    have hrew : (fun t ↦ moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) =
        fun t ↦ moreauEnvelope (φ t) τ (u t) + (C₁ * ‖u t‖ + C₂) := by ext t; ring
    rw [hrew]
    exact (hme_int.mono_set (Ioo_subset_Ioo ha.1.1 hb_le)).add
      (((hu_cont.const_mul C₁).add continuousOn_const).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
  have hiUnion : ⋃ n : ℕ, Ioo a (b_n n) = Ioo a b := by
    ext x; simp only [mem_iUnion, mem_Ioo]
    exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans (hb_n_mem n).1.2⟩, fun ⟨h1, h2⟩ ↦
      let ⟨n, hn⟩ := ((tendsto_order.1 hb_n_tend).1 x h2).exists; ⟨n, h1, hn⟩⟩
  have hpos_bound : (∫ t in Ioo a b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂)) ≤
      A_a + B₀ * R_next := by
    have htend_int : Tendsto (fun n ↦ ∫ t in Ioo a (b_n n),
          (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂)) atTop
        (𝓝 (∫ t in Ioo a b, (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂))) := by
      rw [← hiUnion]
      exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioo)
        (fun m n hmn ↦ Ioo_subset_Ioo_right (hb_n_mono hmn)) (by rwa [hiUnion])
    refine le_of_tendsto htend_int (Eventually.of_forall fun n ↦ ?_)
    have h1 := hstep_at (b_n n) ⟨Ioo_subset_Icc_self (hb_n_mem n).1, (hb_n_mem n).2⟩
    rw [intervalIntegral.integral_of_le (hb_n_mem n).1.1.le, ← restrict_Ioo_eq_restrict_Ioc] at h1
    nlinarith [sq_nonneg ‖u (b_n n)‖]
  have habs_le : ∀ᵐ t ∂volume.restrict (Ioo a b),
      |moreauEnvelope (φ t) τ (u t)| ≤
        (moreauEnvelope (φ t) τ (u t) + C₁ * ‖u t‖ + C₂) + (C₁ * R_next + C₂) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.1.1 hb_le) le_rfl) hφ.ae_mem_sdiff] with
      t ht hts
    have hlb := hlow t hts τ hτ hτ1 (u t)
    have hut : ‖u t‖ ≤ R_next := (hu_le_Rab t (Ioo_subset_Icc_self ht)).trans hR_ab_le
    have hRnn : 0 ≤ R_next := by linarith
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg (u t)]
  have h_const_int : IntegrableOn (fun _ : ℝ ↦ C₁ * R_next + C₂) (Ioo a b) volume :=
    integrableOn_const (by simp)
  have hint_abs := integral_mono_ae (hme_int.mono_set (Ioo_subset_Ioo ha.1.1 hb_le)).abs
    (hpos_int.add h_const_int) habs_le
  simp only [Pi.add_apply] at hint_abs
  rw [integral_add hpos_int h_const_int, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hab.le] at hint_abs
  have hconst_le : (b - a) * (C₁ * R_next + C₂) ≤ (C₁ * R_next + C₂) * T := by
    have hnn : 0 ≤ C₁ * R_next + C₂ := by positivity
    nlinarith [ha.1.1, hb_le]
  linarith

/-- **Uniform-in-`τ` `L∞` norm and `L¹` Moreau-envelope bounds.** For any Yotsutani potential family
`φ` and bounds `R_v, M_g ≥ 0`, there exist constants `R_u, C_L ≥ 0` independent of `τ ∈ (0, 1]` and
of `φ 0 v₀` such that every Moreau–Yosida ODE solution with `‖v₀‖ ≤ R_v` and `‖g‖_{L²} ≤ M_g`
satisfies `‖u t‖ ≤ R_u` on `[0, T]` and `∫_{Ioo 0 T} |φ_{t,τ}(u t)| ≤ C_L`. -/
theorem IsYotsutaniPotentialFamily.exists_uniform_moreauODE_norm_and_L1_bound
    (hφ : IsYotsutaniPotentialFamily T Z α φ) {R_v M_g : ℝ} (hRv : 0 ≤ R_v) (hMg : 0 ≤ M_g) :
    ∃ R_u C_L : ℝ, 0 ≤ R_u ∧ 0 ≤ C_L ∧
      ∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 →
      ∀ {v₀ : H}, ‖v₀‖ ≤ R_v →
      ∀ {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))), ‖hg.toLp g‖ ≤ M_g →
      ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) ∧
        IntegrableOn (fun t ↦ moreauEnvelope (φ t) τ (u t)) (Ioo 0 T) volume ∧
        (∫ t in Ioo 0 T, |moreauEnvelope (φ t) τ (u t)|) ≤ C_L := by
  have hT_pos : 0 < T := hφ.T_pos
  obtain ⟨R₀, M₀, hR₀, href⟩ := IsYotsutaniPotentialFamily.exists_reference_curve hφ
  obtain ⟨C₁, C₂, _, _, _, hC₁, hC₂, _, _, hbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  have hlow : ∀ t ∈ Icc 0 T \ Z, ∀ τ : ℝ≥0, 0 < τ → τ ≤ 1 → ∀ x : H,
      -C₁ * ‖x‖ - C₂ ≤ moreauEnvelope (φ t) τ x := fun t ht τ hτ hτ1 x ↦ (hbdd t ht τ hτ hτ1 x).1
  obtain ⟨K, hK, g_r, h_r, hg_ac, hg_lp, hh_bv, hreg⟩ := hφ.regularity (R₀ + 1) (by linarith)
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hg_lp2 : MemLp (deriv g_r) 2 (volume.restrict (Ioo 0 T)) :=
    hg_lp.mono_exponent (two_le_yotsutaniExponent α)
  set V_T : ℝ := variationOnZero h_r T
  set M₁ : ℝ := (max M₀ 0 + K) * Real.exp V_T
  have hV_nn : 0 ≤ V_T := variationOnZero_nonneg h_r T
  have hM₁_pos : 0 < M₁ := mul_pos (by linarith [le_max_right M₀ 0]) (Real.exp_pos _)
  set G_2 : ℝ := ‖hg_lp2.toLp (deriv g_r)‖
  set δ₀ : ℝ := (1 / (2 * M₁ ^ α * (G_2 + 1))) ^ 2
  have hδ₀_pos : 0 < δ₀ := sq_pos_of_pos (div_pos one_pos
    (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hM₁_pos α))
      (by linarith [norm_nonneg (hg_lp2.toLp (deriv g_r))])))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * T / δ₀)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    subst hN0; simp only [Nat.cast_zero] at hN_gt
    linarith [div_pos (mul_pos two_pos hT_pos) hδ₀_pos]
  obtain ⟨a, ha0, haN, ha_ico, ha_step, ha_mesh⟩ :=
    exists_partition_nat hT_pos hφ.measure_null hφ.zero_mem_sdiff.2 N hN_pos
  have ha_mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j := by
    intro i j hij hj
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (ha_step m hj).le
  have ha_small : ∀ k < N, M₁ ^ α * (Real.sqrt (a (k + 1) - a k) * G_2) ≤ 1 / 2 := fun k hk ↦ by
    have hstep_le : a (k + 1) - a k ≤ δ₀ := by
      have h1 : 2 * T / (N : ℝ) ≤ δ₀ := by
        rw [div_le_iff₀ (Nat.cast_pos.2 hN_pos)]
        have h2 := (div_lt_iff₀ hδ₀_pos).1 hN_gt; linarith
      have hm := ha_mesh k hk; rw [sub_zero] at hm; exact hm.trans h1
    have hpos1 : 0 < 2 * M₁ ^ α * (G_2 + 1) := by positivity
    have hG1 : G_2 + 1 ≠ 0 := by linarith [norm_nonneg (hg_lp2.toLp (deriv g_r))]
    have hsqrt_le : Real.sqrt (a (k + 1) - a k) ≤ 1 / (2 * M₁ ^ α * (G_2 + 1)) :=
      (Real.sqrt_le_sqrt hstep_le).trans_eq (Real.sqrt_sq (by positivity))
    calc M₁ ^ α * (Real.sqrt (a (k + 1) - a k) * G_2)
        ≤ M₁ ^ α * (1 / (2 * M₁ ^ α * (G_2 + 1)) * (G_2 + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_le (by linarith) (norm_nonneg _) (by positivity))
            (Real.rpow_nonneg hM₁_pos.le _)
      _ = 1 / 2 := by field_simp [hpos1.ne', hG1]
  set A₀ : ℝ → ℝ := fun r ↦ (r + R₀) ^ 2 / 2 + (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 +
    (R₀ + 1) * (Real.sqrt T * M_g) + (M₁ * (1 + V_T) + C₂) * T
  set B₀ : ℝ := 1 / 2 + Real.sqrt T * M_g + C₁ * T
  have hB₀_nn : 0 ≤ B₀ := by simp only [B₀]; positivity
  have hA₀_mono : MonotoneOn A₀ (Ici 0) := fun x hx y hy hxy ↦ by
    simp only [A₀]; nlinarith [mem_Ici.1 hx, mem_Ici.1 hy]
  let stepR : ℝ → ℝ := fun r ↦ 4 * B₀ + A₀ r + 1
  have hstepR_ge : ∀ r ≥ 0, r ≤ stepR r := fun r hr ↦ by
    have h1 : 0 ≤ (R₀ + 1) ^ 2 / 2 + (R₀ + 3 / 2) / 2 + (R₀ + 1) * (Real.sqrt T * M_g) +
        (M₁ * (1 + V_T) + C₂) * T := by positivity
    simp only [stepR, A₀]; nlinarith [sq_nonneg (r - 1)]
  have hstepR_mono : MonotoneOn stepR (Ici 0) := fun x hx y hy hxy ↦ by
    simp only [stepR]; linarith [hA₀_mono hx hy hxy]
  let R_seq : ℕ → ℝ := fun k ↦ stepR^[k] R_v
  have hR_seq_nn : ∀ k, 0 ≤ R_seq k := fun k ↦ by
    induction k with
    | zero => exact hRv
    | succ k ih =>
      change 0 ≤ stepR^[k + 1] R_v
      rw [Function.iterate_succ_apply']; exact ih.trans (hstepR_ge _ ih)
  have hR_seq_mono : Monotone R_seq := monotone_nat_of_le_succ fun k ↦ by
    change R_seq k ≤ stepR^[k + 1] R_v
    rw [Function.iterate_succ_apply']; exact hstepR_ge _ (hR_seq_nn k)
  set R_u : ℝ := R_seq N
  set C_step : ℝ := A₀ R_u + B₀ * stepR R_u + (C₁ * stepR R_u + C₂) * T
  set C_L : ℝ := (N : ℝ) * max C_step 0
  refine ⟨R_u, C_L, hR_seq_nn N, mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _),
    fun {τ} hτ hτ1 {v₀} hv₀ {g} hg hg_le {u} hu ↦ ?_⟩
  have hme_int := integrableOn_moreauEnvelope_of_sol hφ hτ hτ1 hu
  have hstep_ind : ∀ k ≤ N, ∀ t ∈ Icc 0 (a k), ‖u t‖ ≤ R_seq k := by
    intro k hk
    induction k with
    | zero =>
      intro t ht
      rw [ha0] at ht; rw [le_antisymm ht.2 ht.1, hu.apply_zero]; exact hv₀
    | succ k ih =>
      intro t ht
      by_cases hle : t ≤ a k
      · exact (ih (Nat.le_of_succ_le hk) t ⟨ht.1, hle⟩).trans (hR_seq_mono (Nat.le_succ k))
      · push Not at hle
        have hsub := moreauODE_subinterval_norm_and_L1 (A_a := A₀ ‖u (a k)‖) (B₀ := B₀)
          hφ hR₀ hC₁ hC₂ hK hMg href hlow hg_ac hg_lp2 hh_bv hreg hτ hτ1 hg hg_le hu (ha_ico k hk)
          (haN ▸ ha_mono (k + 1) N hk le_rfl) (ha_step k hk) rfl rfl (ha_small k hk)
        have hua_le : ‖u (a k)‖ ≤ R_seq k :=
          ih (Nat.le_of_succ_le hk) (a k) ⟨(ha_ico k hk).1.1, le_rfl⟩
        have hstep_le : stepR ‖u (a k)‖ ≤ R_seq (k + 1) := by
          rw [show R_seq (k + 1) = stepR (R_seq k) from Function.iterate_succ_apply' stepR k R_v]
          exact hstepR_mono (norm_nonneg _) (hR_seq_nn k) hua_le
        exact (hsub.1 t ⟨hle.le, ht.2⟩).trans hstep_le
  have hu_bound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u := fun t ht ↦ hstep_ind N le_rfl t (haN.symm ▸ ht)
  refine ⟨hu_bound, hme_int, ?_⟩
  have habs_int : IntervalIntegrable (fun t ↦ |moreauEnvelope (φ t) τ (u t)|) volume 0 T :=
    intervalIntegrable_of_integrableOn_Ioo hme_int.abs le_rfl hT_pos.le le_rfl
  have hsum_abs : ∫ t in Ioo 0 T, |moreauEnvelope (φ t) τ (u t)| =
      ∑ k ∈ Finset.range N, ∫ t in Ioo (a k) (a (k + 1)), |moreauEnvelope (φ t) τ (u t)| := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT_pos.le, ← ha0, ← haN,
      ← intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ habs_int.mono_set (by
        rw [uIcc_of_le (ha_step k hk).le, uIcc_of_le hT_pos.le]
        exact Icc_subset_Icc (ha0 ▸ ha_mono 0 k (Nat.zero_le k) hk.le)
          (haN ▸ ha_mono (k + 1) N hk le_rfl))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [intervalIntegral.integral_of_le (ha_step k (Finset.mem_range.1 hk)).le,
      ← restrict_Ioo_eq_restrict_Ioc]
  rw [hsum_abs]
  have hterm_le : ∀ k ∈ Finset.range N,
      (∫ t in Ioo (a k) (a (k + 1)), |moreauEnvelope (φ t) τ (u t)|) ≤ max C_step 0 := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.1 hk
    have hsub := moreauODE_subinterval_norm_and_L1 (A_a := A₀ ‖u (a k)‖) (B₀ := B₀)
      hφ hR₀ hC₁ hC₂ hK hMg href hlow hg_ac hg_lp2 hh_bv hreg hτ hτ1 hg hg_le hu (ha_ico k hk_lt)
      (haN ▸ ha_mono (k + 1) N hk_lt le_rfl) (ha_step k hk_lt) rfl rfl (ha_small k hk_lt)
    have hua_le : ‖u (a k)‖ ≤ R_u := hu_bound (a k) ⟨(ha_ico k hk_lt).1.1, (ha_ico k hk_lt).1.2.le⟩
    have hA_le : A₀ ‖u (a k)‖ ≤ A₀ R_u := hA₀_mono (norm_nonneg _) (hR_seq_nn N) hua_le
    have hR_le : stepR ‖u (a k)‖ ≤ stepR R_u := hstepR_mono (norm_nonneg _) (hR_seq_nn N) hua_le
    have h1 : B₀ * stepR ‖u (a k)‖ ≤ B₀ * stepR R_u := mul_le_mul_of_nonneg_left hR_le hB₀_nn
    have h2 : (C₁ * stepR ‖u (a k)‖ + C₂) * T ≤ (C₁ * stepR R_u + C₂) * T :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hR_le hC₁]) hT_pos.le
    exact (hsub.2.trans (by simp only [C_step, stepR] at h1 h2 ⊢; linarith)).trans (le_max_left _ _)
  calc ∑ k ∈ Finset.range N, ∫ t in Ioo (a k) (a (k + 1)), |moreauEnvelope (φ t) τ (u t)|
      ≤ ∑ _ ∈ Finset.range N, max C_step 0 := Finset.sum_le_sum hterm_le
    _ = C_L := by simp [C_L]

end UniformNormAndL1

end PaperLib.GradientFlow

end
