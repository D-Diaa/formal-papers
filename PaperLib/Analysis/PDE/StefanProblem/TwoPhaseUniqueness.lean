module

public import PaperLib.Analysis.PDE.StefanProblem.Conservation
public import PaperLib.Analysis.PDE.StefanProblem.Defs
public import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseBarriers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import PaperLib.Analysis.PDE.StefanProblem.PhaseLayerPotentials

/-!
# Monotone Comparison, Majorants, and Uniqueness for the Two-Phase Stefan Problem

Strict finite-horizon monotone comparison, smallness-preserving Cannon–Primicerio majorants, and
global physical-domain uniqueness for classical two-phase Stefan solutions under standard Lean
axioms.

## Main results

* `PaperLib.StefanProblem.twoPhase_strict_comparison_horizon`: strict finite-horizon monotone
  comparison via tilted-sine parabolic Hopf barriers and two-phase enthalpy conservation.
* `PaperLib.StefanProblem.exists_cannonPrimicerio_majorant`: smallness-preserving `δ`-majorant
  family preserving Cannon–Primicerio exponential barriers and strict enthalpy containment.
* `PaperLib.StefanProblem.twoPhaseHorizonSol_unique_of_exists`: finite-horizon physical-domain
  uniqueness from a finite-horizon existence hypothesis.
* `PaperLib.StefanProblem.twoPhaseClassicalSol_unique_of_horizon_exists`: global physical-domain
  uniqueness for `StefanProblem.IsTwoPhaseClassicalSol` under Cannon–Primicerio hypotheses.

## References

* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Addison-Wesley, 1984.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.StefanProblem

/-! ### 1. Boundary Derivative, Enthalpy Difference, and Phase Comparison Helpers -/

section ComparisonHelpers

private theorem derivWithin_Icc_right_nonpos_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) b)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) b) : g' ≤ 0 := by
  have hne : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)
  have hpt : ∀ x ∈ Set.Ioo a b, slope g b x ≤ 0 := fun x hx ↦ by
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩))
      (sub_neg.mpr hx.2).le
  exact le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono b fun x (hx : x ∈ Set.Ioo a b) ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩))
    (Filter.eventually_of_mem self_mem_nhdsWithin hpt)

private theorem latentHeatVol_mul_twoPhaseAsymptoticInterface
    (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ) (Tl₀ Ts₀ : ℝ → ℝ) :
    M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ =
      _root_.StefanProblem.twoPhaseEnthalpy M s₀ Tl₀ Ts₀ := by
  rw [_root_.StefanProblem.twoPhaseAsymptoticInterface_def,
    _root_.StefanProblem.twoPhaseEnthalpy_def]
  field_simp [M.latentHeatVol_ne_zero, M.liquidDiffusivity_ne_zero, M.solidDiffusivity_ne_zero]
  ring

private theorem horizon_liquid_slice_cont {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContinuousOn (fun x ↦ Tl x t) (Set.Icc 0 (s t)) :=
  (hsol.liquid_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨ht, hx⟩).congr fun _ _ ↦ rfl

private theorem horizon_solid_slice_cont {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun x ↦ Ts x t) (Set.Icc (s t) M.domainLength) :=
  (hsol.solid_continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨ht, hx⟩).congr fun _ _ ↦ rfl

private theorem twoPhaseEnthalpy_sub_of_le (M : _root_.StefanProblem.TwoPhaseMaterial)
    {s₁ s₂ : ℝ} {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ M.domainLength)
    (hTl₁ : ContinuousOn Tl₁ (Set.Icc 0 s₁)) (hTl₂ : ContinuousOn Tl₂ (Set.Icc 0 s₂))
    (hTs₁ : ContinuousOn Ts₁ (Set.Icc s₁ M.domainLength))
    (hTs₂ : ContinuousOn Ts₂ (Set.Icc s₂ M.domainLength)) :
    _root_.StefanProblem.twoPhaseEnthalpy M s₂ Tl₂ Ts₂ -
        _root_.StefanProblem.twoPhaseEnthalpy M s₁ Tl₁ Ts₁ =
      M.latentHeatVol * (s₂ - s₁) +
      (M.liquidConductivity / M.liquidDiffusivity) *
        ((∫ x in (0 : ℝ)..s₁, (Tl₂ x - Tl₁ x)) + (∫ x in s₁..s₂, (Tl₂ x - M.meltingTemp))) +
      (M.solidConductivity / M.solidDiffusivity) *
        ((∫ x in s₁..s₂, (M.meltingTemp - Ts₁ x)) +
          (∫ x in s₂..M.domainLength, (Ts₂ x - Ts₁ x))) := by
  have hi_l1 : IntervalIntegrable (fun x ↦ Tl₁ x - M.meltingTemp) volume 0 s₁ :=
    (hTl₁.sub continuousOn_const).intervalIntegrable_of_Icc hs₁
  have hi_l2a : IntervalIntegrable (fun x ↦ Tl₂ x - M.meltingTemp) volume 0 s₁ :=
    ((hTl₂.sub continuousOn_const).mono (Icc_subset_Icc_right hs₁₂)).intervalIntegrable_of_Icc hs₁
  have hi_l2b : IntervalIntegrable (fun x ↦ Tl₂ x - M.meltingTemp) volume s₁ s₂ :=
    ((hTl₂.sub continuousOn_const).mono (Icc_subset_Icc_left hs₁)).intervalIntegrable_of_Icc hs₁₂
  have hi_s1a : IntervalIntegrable (fun x ↦ Ts₁ x - M.meltingTemp) volume s₁ s₂ :=
    ((hTs₁.sub continuousOn_const).mono (Icc_subset_Icc_right hs₂)).intervalIntegrable_of_Icc hs₁₂
  have hi_s1b : IntervalIntegrable (fun x ↦ Ts₁ x - M.meltingTemp) volume s₂ M.domainLength :=
    ((hTs₁.sub continuousOn_const).mono (Icc_subset_Icc_left hs₁₂)).intervalIntegrable_of_Icc hs₂
  have hi_s2 : IntervalIntegrable (fun x ↦ Ts₂ x - M.meltingTemp) volume s₂ M.domainLength :=
    (hTs₂.sub continuousOn_const).intervalIntegrable_of_Icc hs₂
  have hliq_split :
      (∫ x in (0 : ℝ)..s₂, (Tl₂ x - M.meltingTemp)) -
          (∫ x in (0 : ℝ)..s₁, (Tl₁ x - M.meltingTemp)) =
        (∫ x in (0 : ℝ)..s₁, (Tl₂ x - Tl₁ x)) + (∫ x in s₁..s₂, (Tl₂ x - M.meltingTemp)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l2a hi_l2b]
    have hsub := intervalIntegral.integral_sub hi_l2a hi_l1
    have hc : (∫ x in (0 : ℝ)..s₁, ((Tl₂ x - M.meltingTemp) - (Tl₁ x - M.meltingTemp))) =
        ∫ x in (0 : ℝ)..s₁, (Tl₂ x - Tl₁ x) := intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  have hsol_split : (∫ x in s₂..M.domainLength, (Ts₂ x - M.meltingTemp)) -
        (∫ x in s₁..M.domainLength, (Ts₁ x - M.meltingTemp)) =
      (∫ x in s₁..s₂, (M.meltingTemp - Ts₁ x)) + (∫ x in s₂..M.domainLength, (Ts₂ x - Ts₁ x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_s1a hi_s1b]
    have hsub := intervalIntegral.integral_sub hi_s2 hi_s1b
    have hc : (∫ x in s₂..M.domainLength, ((Ts₂ x - M.meltingTemp) - (Ts₁ x - M.meltingTemp))) =
        ∫ x in s₂..M.domainLength, (Ts₂ x - Ts₁ x) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hneg : (∫ x in s₁..s₂, (M.meltingTemp - Ts₁ x)) =
        -(∫ x in s₁..s₂, (Ts₁ x - M.meltingTemp)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  rw [_root_.StefanProblem.twoPhaseEnthalpy_def, _root_.StefanProblem.twoPhaseEnthalpy_def]
  have hl_mul := congrArg ((M.liquidConductivity / M.liquidDiffusivity) * ·) hliq_split
  have hs_mul := congrArg ((M.solidConductivity / M.solidDiffusivity) * ·) hsol_split
  linarith

private theorem horizon_liquid_ge_melting {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hTl₀ : ∀ x ∈ Set.Icc 0 s₀, M.meltingTemp ≤ Tl₀ x)
    (hqc : ∀ t ∈ Set.Ioo 0 T, 0 ≤ q_c t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s t), M.meltingTemp ≤ Tl x t := by
  have hds : ∀ t, deriv (fun y ↦ Tl y t - M.meltingTemp) = deriv (fun y ↦ Tl y t) :=
    fun _ ↦ funext fun _ ↦ deriv_sub_const M.meltingTemp
  have hnn := _root_.StefanProblem.moving_neumann_dirichlet_min_principle
    (u := fun x t ↦ Tl x t - M.meltingTemp) M.liquidDiffusivity_pos hsol.T_pos
    hsol.interface_continuousOn (fun t ht ↦ (hsol.interface_mem_Ioo t ht).1)
    ((hsol.liquid_continuousOn.sub continuousOn_const).congr fun _ _ ↦ rfl)
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.liquid_init x hx]
      exact sub_nonneg.mpr (hTl₀ x hx))
    (fun t ht ↦ by rw [hsol.liquid_interface t ht, sub_self])
    (fun t ht x hx ↦ (hsol.liquid_diff_space_interior t ht x hx).sub_const _)
    (fun t ht x hx ↦ by rw [hds]; exact hsol.liquid_diff2_space_interior t ht x hx)
    (fun t ht x hx ↦ (hsol.liquid_diff_time_interior t ht x hx).sub_const _)
    (fun t ht x hx ↦ by rw [deriv_sub_const, hds, hsol.liquid_heat_eq t ht x hx])
    (fun t ht ↦ (hsol.liquid_diffOn_space t ⟨ht.1, ht.2.le⟩ 0
      (left_mem_Icc.mpr (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2.le⟩).1.le)).sub_const _)
    (fun t ht ↦ by
      have hsp := (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2.le⟩).1
      have hdw := ((hsol.liquid_diffOn_space t ⟨ht.1, ht.2.le⟩ 0
        (left_mem_Icc.mpr hsp.le)).hasDerivWithinAt.sub_const M.meltingTemp).derivWithin
        (uniqueDiffOn_Icc hsp 0 (left_mem_Icc.mpr hsp.le))
      rw [hdw, hsol.liquid_left_neumann t ⟨ht.1, ht.2.le⟩]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hqc t ht)) M.liquidConductivity_pos.le)
  exact fun t ht x hx ↦ sub_nonneg.mp (hnn t ht x hx)

private theorem horizon_solid_le_melting {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hTs₀ : ∀ x ∈ Set.Icc s₀ M.domainLength, Ts₀ x ≤ M.meltingTemp)
    (hqf : ∀ t ∈ Set.Ioo 0 T, 0 ≤ q_f t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (s t) M.domainLength, Ts x t ≤ M.meltingTemp := by
  have hd1 : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (fun y ↦ M.meltingTemp - Ts y t) (-deriv (fun y ↦ Ts y t) x) x :=
    fun t ht x hx ↦ ((hasDerivAt_const x M.meltingTemp).sub
      (hsol.solid_diff_space_interior t ht x hx).hasDerivAt).congr_deriv (zero_sub _)
  have hd2 : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (deriv (fun y ↦ M.meltingTemp - Ts y t)) (-deriv (deriv (fun y ↦ Ts y t)) x) x :=
    fun t ht x hx ↦ (hsol.solid_diff2_space_interior t ht x hx).hasDerivAt.neg.congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hd1 t ht y hy).deriv)
  have hdt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (fun r ↦ M.meltingTemp - Ts x r) (-deriv (fun r ↦ Ts x r) t) t :=
    fun t ht x hx ↦ ((hasDerivAt_const t M.meltingTemp).sub
      (hsol.solid_diff_time_interior t ht x hx).hasDerivAt).congr_deriv (zero_sub _)
  have hdwL : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt (fun y ↦ M.meltingTemp - Ts y t)
      (-derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) M.domainLength)
      (Set.Icc (s t) M.domainLength) M.domainLength := fun t ht ↦
    ((hasDerivWithinAt_const M.domainLength (Set.Icc (s t) M.domainLength) M.meltingTemp).sub
      (hsol.solid_diffOn_space t ⟨ht.1, ht.2.le⟩ M.domainLength
        (right_mem_Icc.mpr (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2.le⟩).2.le)).hasDerivWithinAt
      ).congr_deriv (zero_sub _)
  have hnn := _root_.StefanProblem.moving_dirichlet_neumann_min_principle
    (v := fun x t ↦ M.meltingTemp - Ts x t) M.solidDiffusivity_pos hsol.T_pos
    hsol.interface_continuousOn (fun t ht ↦ (hsol.interface_mem_Ioo t ht).2)
    ((continuousOn_const.sub hsol.solid_continuousOn).congr fun _ _ ↦ rfl)
    (fun x hx ↦ by rw [hsol.interface_init] at hx; rw [hsol.solid_init x hx]; linarith [hTs₀ x hx])
    (fun t ht ↦ by rw [hsol.solid_interface t ht, sub_self])
    (fun t ht x hx ↦ (hd1 t ht x hx).differentiableAt)
    (fun t ht x hx ↦ (hd2 t ht x hx).differentiableAt)
    (fun t ht x hx ↦ (hdt t ht x hx).differentiableAt)
    (fun t ht x hx ↦ by
      rw [(hd2 t ht x hx).deriv, (hdt t ht x hx).deriv, hsol.solid_heat_eq t ht x hx]; linarith)
    (fun t ht ↦ (hdwL t ht).differentiableWithinAt)
    (fun t ht ↦ by
      have hsl := (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2.le⟩).2
      rw [(hdwL t ht).derivWithin (uniqueDiffOn_Icc hsl M.domainLength (right_mem_Icc.mpr hsl.le)),
        hsol.solid_right_neumann t ⟨ht.1, ht.2.le⟩, neg_div, neg_neg]
      exact div_nonneg (hqf t ht) M.solidConductivity_pos.le)
  exact fun t ht x hx ↦ sub_nonneg.mp (hnn t ht x hx)

private theorem liquid_diff_continuousOn {T t₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀₁ s₀₂ : ℝ} {Tl₀₁ Ts₀₁ Tl₀₂ Ts₀₂ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀₁ Tl₀₁ Ts₀₁ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀₂ Tl₀₂ Ts₀₂ q_c q_f Tl₂ Ts₂ s₂)
    (ht₀_le : t₀ ≤ T) (hs_le : ∀ t ∈ Set.Icc 0 t₀, s₁ t ≤ s₂ t) :
    ContinuousOn (Function.uncurry fun x t ↦ Tl₂ x t - Tl₁ x t)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t₀ ∧ p.1 ∈ Set.Icc 0 (s₁ p.2)} := by
  let Q : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 t₀ ∧ p.1 ∈ Set.Icc 0 (s₁ p.2)}
  have hsub₂ : Q ⊆ {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s₂ p.2)} := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans ht₀_le⟩, hp.2.1, hp.2.2.trans (hs_le p.2 hp.1)⟩
  have hsub₁ : Q ⊆ {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s₁ p.2)} := fun _ hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans ht₀_le⟩, hp.2⟩
  exact (hsol₂.liquid_continuousOn.mono hsub₂).sub (hsol₁.liquid_continuousOn.mono hsub₁)

private theorem solid_refl_diff_continuousOn {T t₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀₁ s₀₂ : ℝ} {Tl₀₁ Ts₀₁ Tl₀₂ Ts₀₂ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀₁ Tl₀₁ Ts₀₁ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀₂ Tl₀₂ Ts₀₂ q_c q_f Tl₂ Ts₂ s₂)
    (ht₀_le : t₀ ≤ T) (hs_le : ∀ t ∈ Set.Icc 0 t₀, s₁ t ≤ s₂ t) :
    ContinuousOn
      (Function.uncurry fun y t ↦ Ts₂ (M.domainLength - y) t - Ts₁ (M.domainLength - y) t)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t₀ ∧ p.1 ∈ Set.Icc 0 (M.domainLength - s₂ p.2)} := by
  let Q : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 t₀ ∧ p.1 ∈ Set.Icc 0 (M.domainLength - s₂ p.2)}
  have hrefl_c : Continuous fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2) := by fun_prop
  have hmap₂ : MapsTo (fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2)) Q
      {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc (s₂ p.2) M.domainLength} := fun _ hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans ht₀_le⟩, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hmap₁ : MapsTo (fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2)) Q
      {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc (s₁ p.2) M.domainLength} := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans ht₀_le⟩, by linarith [hp.2.2, hs_le p.2 hp.1], by linarith [hp.2.1]⟩
  exact (hsol₂.solid_continuousOn.comp hrefl_c.continuousOn hmap₂).sub
    (hsol₁.solid_continuousOn.comp hrefl_c.continuousOn hmap₁)

private theorem horizon_liquid_le_of_s_le {T t₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀₁ s₀₂ : ℝ} {Tl₀₁ Ts₀₁ Tl₀₂ Ts₀₂ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀₁ Tl₀₁ Ts₀₁ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀₂ Tl₀₂ Ts₀₂ q_c q_f Tl₂ Ts₂ s₂)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hs_le : ∀ t ∈ Set.Icc 0 t₀, s₁ t ≤ s₂ t)
    (hTl₀_le : ∀ x ∈ Set.Icc 0 s₀₁, Tl₀₁ x ≤ Tl₀₂ x)
    (hright : ∀ t ∈ Set.Ioc 0 t₀, M.meltingTemp ≤ Tl₂ (s₁ t) t) :
    ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (s₁ t), Tl₁ x t ≤ Tl₂ x t := by
  have hsubT : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Icc_subset_Icc_right ht₀_le
  have hnn := moving_strip_min_principle (α := M.liquidDiffusivity) (T := t₀) (c := 0)
    (a := fun _ ↦ 0) (b := s₁) (u := fun x t ↦ Tl₂ x t - Tl₁ x t)
    (ux := fun x t ↦ deriv (fun y ↦ Tl₂ y t) x - deriv (fun y ↦ Tl₁ y t) x)
    (uxx := fun x t ↦ deriv (deriv (fun y ↦ Tl₂ y t)) x - deriv (deriv (fun y ↦ Tl₁ y t)) x)
    M.liquidDiffusivity_pos ht₀_pos le_rfl continuousOn_const
    (hsol₁.interface_continuousOn.mono hsubT)
    (fun t ht ↦ (hsol₁.interface_mem_Ioo t (hsubT ht)).1)
    (liquid_diff_continuousOn hsol₁ hsol₂ ht₀_le hs_le)
    (fun x hx ↦ by
      rw [hsol₁.interface_init] at hx
      have hs0 : s₀₁ ≤ s₀₂ := by
        simpa [hsol₁.interface_init, hsol₂.interface_init] using hs_le 0 ⟨le_rfl, ht₀_pos.le⟩
      rw [hsol₁.liquid_init x hx, hsol₂.liquid_init x ⟨hx.1, hx.2.trans hs0⟩]
      exact sub_nonneg.mpr (hTl₀_le x hx))
    (fun t ht ↦ by
      refine Or.inr ?_
      have htT : t ∈ Set.Ioc 0 T := ⟨ht.1, ht.2.trans ht₀_le⟩
      have hs1p : 0 < s₁ t := (hsol₁.interface_mem_Ioo t (hsubT ⟨ht.1.le, ht.2⟩)).1
      have hs2p : 0 < s₂ t := (hsol₂.interface_mem_Ioo t (hsubT ⟨ht.1.le, ht.2⟩)).1
      have hd1 := (hsol₁.liquid_diffOn_space t htT 0 (left_mem_Icc.mpr hs1p.le)).hasDerivWithinAt
      have hsub_s : Set.Icc 0 (s₁ t) ⊆ Set.Icc 0 (s₂ t) :=
        Icc_subset_Icc_right (hs_le t ⟨ht.1.le, ht.2⟩)
      have hd2 := ((hsol₂.liquid_diffOn_space t htT 0
        (left_mem_Icc.mpr hs2p.le)).hasDerivWithinAt).mono hsub_s
      refine (hd2.sub hd1).congr_deriv ?_
      rw [hsol₁.liquid_left_neumann t htT, hsol₂.liquid_left_neumann t htT, sub_self])
    (fun t ht ↦ by
      rw [hsol₁.liquid_interface t ⟨ht.1, ht.2.trans ht₀_le⟩]
      exact sub_nonneg.mpr (hright t ht))
    (fun t ht x hx ↦ by
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le ht₀_le⟩
      have hx2 : x ∈ Set.Ioo 0 (s₂ t) := ⟨hx.1, hx.2.trans_le (hs_le t ⟨ht.1.le, ht.2.le⟩)⟩
      refine ⟨(hsol₂.liquid_diff_space_interior t htT x hx2).hasDerivAt.sub
          (hsol₁.liquid_diff_space_interior t htT x hx).hasDerivAt,
        (hsol₂.liquid_diff2_space_interior t htT x hx2).hasDerivAt.sub
          (hsol₁.liquid_diff2_space_interior t htT x hx).hasDerivAt,
        deriv (fun r ↦ Tl₂ x r) t - deriv (fun r ↦ Tl₁ x r) t,
        (hsol₂.liquid_diff_time_interior t htT x hx2).hasDerivAt.sub
          (hsol₁.liquid_diff_time_interior t htT x hx).hasDerivAt, ?_⟩
      rw [hsol₁.liquid_heat_eq t htT x hx, hsol₂.liquid_heat_eq t htT x hx2]; linarith)
  exact fun t ht x hx ↦ sub_nonneg.mp (hnn t ht x hx)

private theorem solid_refl_derivWithin {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {y : ℝ} (hy : y ∈ Set.Icc 0 (M.domainLength - s t)) :
    HasDerivWithinAt (fun z ↦ Ts (M.domainLength - z) t)
      (-derivWithin (fun x ↦ Ts x t) (Set.Icc (s t) M.domainLength) (M.domainLength - y))
      (Set.Icc 0 (M.domainLength - s t)) y := by
  have hrefl : HasDerivWithinAt (fun z ↦ M.domainLength - z) (-1)
      (Set.Icc 0 (M.domainLength - s t)) y :=
    (((hasDerivAt_const y M.domainLength).sub (hasDerivAt_id' y)).congr_deriv
      (zero_sub 1)).hasDerivWithinAt
  have hmaps : MapsTo (fun z ↦ M.domainLength - z) (Set.Icc 0 (M.domainLength - s t))
      (Set.Icc (s t) M.domainLength) := fun _ hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact ((hsol.solid_diffOn_space t ht (M.domainLength - y)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivWithinAt.comp y hrefl hmaps).congr_deriv
    (by ring)

private theorem solid_refl_interior_derivs {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {y : ℝ} (hy : y ∈ Set.Ioo 0 (M.domainLength - s t)) :
    HasDerivAt (fun z ↦ Ts (M.domainLength - z) t)
      (-deriv (fun x ↦ Ts x t) (M.domainLength - y)) y ∧
    HasDerivAt (fun z ↦ -deriv (fun x ↦ Ts x t) (M.domainLength - z))
      (deriv (deriv (fun x ↦ Ts x t)) (M.domainLength - y)) y ∧
    HasDerivAt (fun r ↦ Ts (M.domainLength - y) r)
      (M.solidDiffusivity * deriv (deriv (fun x ↦ Ts x t)) (M.domainLength - y)) t := by
  have hrefl : HasDerivAt (fun w ↦ M.domainLength - w) (-1) y :=
    ((hasDerivAt_const y M.domainLength).sub (hasDerivAt_id' y)).congr_deriv (zero_sub 1)
  have hLy : M.domainLength - y ∈ Set.Ioo (s t) M.domainLength :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  exact ⟨((hsol.solid_diff_space_interior t ht _ hLy).hasDerivAt.comp y hrefl).congr_deriv
      (by ring),
    (((hsol.solid_diff2_space_interior t ht _ hLy).hasDerivAt.comp y hrefl).neg).congr_deriv
      (by ring),
    by rw [← hsol.solid_heat_eq t ht _ hLy]
       exact (hsol.solid_diff_time_interior t ht _ hLy).hasDerivAt⟩

private theorem horizon_solid_le_of_s_le {T t₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀₁ s₀₂ : ℝ} {Tl₀₁ Ts₀₁ Tl₀₂ Ts₀₂ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀₁ Tl₀₁ Ts₀₁ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀₂ Tl₀₂ Ts₀₂ q_c q_f Tl₂ Ts₂ s₂)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hs_le : ∀ t ∈ Set.Icc 0 t₀, s₁ t ≤ s₂ t)
    (hTs₀_le : ∀ x ∈ Set.Icc s₀₂ M.domainLength, Ts₀₁ x ≤ Ts₀₂ x)
    (hleft : ∀ t ∈ Set.Ioc 0 t₀, Ts₁ (s₂ t) t ≤ M.meltingTemp) :
    ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc (s₂ t) M.domainLength, Ts₁ x t ≤ Ts₂ x t := by
  have hsubT : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Icc_subset_Icc_right ht₀_le
  have hnn := moving_strip_min_principle (α := M.solidDiffusivity) (T := t₀) (c := 0)
    (a := fun _ ↦ 0) (b := fun t ↦ M.domainLength - s₂ t)
    (u := fun y t ↦ Ts₂ (M.domainLength - y) t - Ts₁ (M.domainLength - y) t)
    (ux := fun y t ↦ -deriv (fun x ↦ Ts₂ x t) (M.domainLength - y) -
      (-deriv (fun x ↦ Ts₁ x t) (M.domainLength - y)))
    (uxx := fun y t ↦ deriv (deriv (fun x ↦ Ts₂ x t)) (M.domainLength - y) -
      deriv (deriv (fun x ↦ Ts₁ x t)) (M.domainLength - y))
    M.solidDiffusivity_pos ht₀_pos le_rfl continuousOn_const
    (continuousOn_const.sub (hsol₂.interface_continuousOn.mono hsubT))
    (fun t ht ↦ sub_pos.mpr (hsol₂.interface_mem_Ioo t (hsubT ht)).2)
    (solid_refl_diff_continuousOn hsol₁ hsol₂ ht₀_le hs_le)
    (fun y hy ↦ by
      rw [hsol₂.interface_init] at hy
      have hs0 : s₀₁ ≤ s₀₂ := by
        simpa [hsol₁.interface_init, hsol₂.interface_init] using hs_le 0 ⟨le_rfl, ht₀_pos.le⟩
      have hLy : M.domainLength - y ∈ Set.Icc s₀₂ M.domainLength :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hsol₂.solid_init _ hLy, hsol₁.solid_init _ ⟨hs0.trans hLy.1, hLy.2⟩]
      exact sub_nonneg.mpr (hTs₀_le _ hLy))
    (fun t ht ↦ by
      refine Or.inr ?_
      have htT : t ∈ Set.Ioc 0 T := ⟨ht.1, ht.2.trans ht₀_le⟩
      have hr1p : 0 < M.domainLength - s₁ t :=
        sub_pos.mpr (hsol₁.interface_mem_Ioo t (hsubT ⟨ht.1.le, ht.2⟩)).2
      have hr2p : 0 < M.domainLength - s₂ t :=
        sub_pos.mpr (hsol₂.interface_mem_Ioo t (hsubT ⟨ht.1.le, ht.2⟩)).2
      have hd2 := solid_refl_derivWithin hsol₂ htT (left_mem_Icc.mpr hr2p.le)
      have hsub_r : Set.Icc 0 (M.domainLength - s₂ t) ⊆ Set.Icc 0 (M.domainLength - s₁ t) :=
        Icc_subset_Icc_right (by linarith [hs_le t ⟨ht.1.le, ht.2⟩])
      have hd1 := (solid_refl_derivWithin hsol₁ htT (left_mem_Icc.mpr hr1p.le)).mono hsub_r
      refine (hd2.sub hd1).congr_deriv ?_
      rw [sub_zero, hsol₁.solid_right_neumann t htT, hsol₂.solid_right_neumann t htT, sub_self])
    (fun t ht ↦ by
      rw [sub_sub_cancel, hsol₂.solid_interface t ⟨ht.1, ht.2.trans ht₀_le⟩]
      exact sub_nonneg.mpr (hleft t ht))
    (fun t ht y hy ↦ by
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le ht₀_le⟩
      have hy1 : y ∈ Set.Ioo 0 (M.domainLength - s₁ t) :=
        ⟨hy.1, by linarith [hy.2, hs_le t ⟨ht.1.le, ht.2.le⟩]⟩
      obtain ⟨h2x, h2xx, h2t⟩ := solid_refl_interior_derivs hsol₂ htT hy
      obtain ⟨h1x, h1xx, h1t⟩ := solid_refl_interior_derivs hsol₁ htT hy1
      exact ⟨h2x.sub h1x, h2xx.sub h1xx, _, h2t.sub h1t, by linarith⟩)
  intro t ht x hx
  have h := hnn t ht (M.domainLength - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  rw [sub_sub_cancel] at h; linarith

end ComparisonHelpers

/-! ### 2. Tilted-Sine Parabolic Hopf Barrier and Strict Monotone Comparison -/

section StrictComparison

private theorem exists_tiltedSine_barrier {α c r μ x₀ t₁ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hr : 0 < r) (hμ : 0 < μ) :
    let γ := fun t ↦ x₀ + c * (t - t₁)
    ∃ ψ ψx ψxx : ℝ → ℝ → ℝ,
      Continuous (Function.uncurry ψ) ∧
      (∀ x ∈ Set.Icc (x₀ - r) x₀, ψ x t₁ ≤ μ / 2) ∧
      (∀ t : ℝ, ψ (γ t) t = 0 ∧ ψ (γ t - r) t = 0 ∧ ψx (γ t) t < 0) ∧
      ∀ x t : ℝ,
        HasDerivAt (fun y ↦ ψ y t) (ψx x t) x ∧
        HasDerivAt (fun y ↦ ψx y t) (ψxx x t) x ∧
        HasDerivAt (fun τ ↦ ψ x τ) (α * ψxx x t) t := by
  intro γ
  let k_w := Real.pi / r
  let lam_t := -(c ^ 2 / (4 * α) + α * k_w ^ 2)
  let ε₀ := (μ / 2) * Real.exp (-(c / (2 * α)) * r)
  let F := fun ξ ↦ Real.exp ((c / (2 * α)) * ξ) * Real.sin (k_w * ξ)
  let F' := fun ξ ↦ Real.exp ((c / (2 * α)) * ξ) *
    ((c / (2 * α)) * Real.sin (k_w * ξ) + k_w * Real.cos (k_w * ξ))
  let F'' := fun ξ ↦ Real.exp ((c / (2 * α)) * ξ) *
    (((c / (2 * α)) ^ 2 - k_w ^ 2) * Real.sin (k_w * ξ) + (c / α) * k_w * Real.cos (k_w * ξ))
  let ψ := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F (γ t - x)
  let ψx := fun x t ↦ -ε₀ * Real.exp (lam_t * (t - t₁)) * F' (γ t - x)
  let ψxx := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F'' (γ t - x)
  have he_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp ((c / (2 * α)) * z))
      (Real.exp ((c / (2 * α)) * ξ) * (c / (2 * α))) ξ := fun ξ ↦
    (Real.hasDerivAt_exp _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul (c / (2 * α)))
  have hs_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.sin (k_w * z))
      (Real.cos (k_w * ξ) * k_w) ξ := fun ξ ↦
    (Real.hasDerivAt_sin _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul k_w)
  have hc_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.cos (k_w * z))
      (-Real.sin (k_w * ξ) * k_w) ξ := fun ξ ↦
    (Real.hasDerivAt_cos _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul k_w)
  have hdF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ := fun ξ ↦
    ((he_d ξ).mul (hs_d ξ)).congr_deriv <| by dsimp only [F']; ring
  have hdF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ := fun ξ ↦
    ((he_d ξ).mul (((hs_d ξ).const_mul (c / (2 * α))).add
      ((hc_d ξ).const_mul k_w))).congr_deriv <| by
        dsimp only [F'', Pi.add_apply]; field_simp [hα.ne']; ring
  refine ⟨ψ, ψx, ψxx, ?_, ?_, fun t ↦ ⟨?_, ?_, ?_⟩, fun x t ↦ ?_⟩
  · have hξ : Continuous (fun p : ℝ × ℝ ↦ γ p.2 - p.1) :=
      (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).sub
        continuous_fst
    have hF_c : Continuous F :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const)))).mul
      (hF_c.comp hξ)
  · intro x hx
    dsimp only [ψ, F, ε₀, γ]
    rw [sub_self, mul_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
    have hexp_le : Real.exp ((c / (2 * α)) * (x₀ - x)) ≤ Real.exp ((c / (2 * α)) * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity))
    have h1 : Real.exp ((c / (2 * α)) * (x₀ - x)) * Real.sin (k_w * (x₀ - x)) ≤
        Real.exp ((c / (2 * α)) * r) * 1 := by
      rcases le_or_gt (Real.sin (k_w * (x₀ - x))) 0 with hnp | hsp
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp).trans (by positivity)
      · exact mul_le_mul hexp_le (Real.sin_le_one _) hsp.le (Real.exp_pos _).le
    calc
      (μ / 2) * Real.exp (-(c / (2 * α)) * r) *
          (Real.exp ((c / (2 * α)) * (x₀ - x)) * Real.sin (k_w * (x₀ - x)))
        ≤ (μ / 2) * Real.exp (-(c / (2 * α)) * r) * (Real.exp ((c / (2 * α)) * r) * 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = μ / 2 := by
          rw [mul_one, mul_assoc, ← Real.exp_add,
            show -(c / (2 * α)) * r + (c / (2 * α)) * r = 0 by ring, Real.exp_zero, mul_one]
  · dsimp only [ψ, F]; rw [sub_self, mul_zero, mul_zero, Real.sin_zero, mul_zero, mul_zero]
  · dsimp only [ψ, F, k_w]
    rw [sub_sub_cancel, div_mul_cancel₀ Real.pi hr.ne', Real.sin_pi, mul_zero, mul_zero]
  · dsimp only [ψx, F']
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
    have hε₀ : 0 < ε₀ := mul_pos (half_pos hμ) (Real.exp_pos _)
    have hk_w : 0 < k_w := div_pos Real.pi_pos hr
    have hexp : 0 < Real.exp (lam_t * (t - t₁)) := Real.exp_pos _
    nlinarith [mul_pos hε₀ hk_w]
  · have hsub_x : HasDerivAt (fun y : ℝ ↦ γ t - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (γ t)
    have hx1 : HasDerivAt (fun y ↦ ψ y t) (ψx x t) x :=
      (((hdF (γ t - x)).comp x hsub_x).const_mul
        (ε₀ * Real.exp (lam_t * (t - t₁)))).congr_deriv <| by dsimp only [ψx]; ring
    have hx2 : HasDerivAt (fun y ↦ ψx y t) (ψxx x t) x :=
      (((hdF' (γ t - x)).comp x hsub_x).const_mul
        (-ε₀ * Real.exp (lam_t * (t - t₁)))).congr_deriv <| by dsimp only [ψxx]; ring
    have he_t : HasDerivAt (fun τ : ℝ ↦ ε₀ * Real.exp (lam_t * (τ - t₁)))
        (ε₀ * Real.exp (lam_t * (t - t₁)) * lam_t) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ lam_t * (τ - t₁)) lam_t t := by
        simpa using ((hasDerivAt_id t).sub_const t₁).const_mul lam_t
      exact ((Real.hasDerivAt_exp _).comp t h1 |>.const_mul ε₀).congr_deriv (by ring)
    have hγ_t : HasDerivAt (fun τ : ℝ ↦ γ τ - x) c t := by
      dsimp only [γ]
      simpa using (((hasDerivAt_id t).sub_const t₁).const_mul c |>.const_add x₀).sub_const x
    have ht1 : HasDerivAt (fun τ ↦ ψ x τ) (α * ψxx x t) t := by
      refine (he_t.mul ((hdF (γ t - x)).comp t hγ_t)).congr_deriv ?_
      dsimp only [ψxx, lam_t, F, F', F'', Function.comp_apply]
      field_simp [hα.ne']; ring
    exact ⟨hx1, hx2, ht1⟩

private theorem tiltedSine_hopf_right_deriv_neg {α t_hit wr' : ℝ} {K : NNReal}
    {r : ℝ → ℝ} {w wx wxx : ℝ → ℝ → ℝ}
    (hα : 0 < α) (ht_hit : 0 < t_hit)
    (hr_pos : ∀ t ∈ Set.Icc 0 t_hit, 0 < r t)
    (hr_lip : LipschitzOnWith K r (Set.Icc (t_hit / 2) t_hit))
    (hw_cont : ContinuousOn (Function.uncurry w)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t_hit ∧ p.1 ∈ Set.Icc 0 (r p.2)})
    (hw_nn : ∀ t ∈ Set.Icc 0 t_hit, ∀ x ∈ Set.Icc 0 (r t), 0 ≤ w x t)
    (hw_hit_zero : w (r t_hit) t_hit = 0)
    (hw_pde : ∀ t ∈ Set.Ioo 0 t_hit, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (fun y ↦ w y t) (wx x t) x ∧
      HasDerivAt (fun y ↦ wx y t) (wxx x t) x ∧
      HasDerivAt (fun τ ↦ w x τ) (α * wxx x t) t)
    (hw_deriv_hit : HasDerivWithinAt (fun y ↦ w y t_hit) wr'
      (Set.Icc 0 (r t_hit)) (r t_hit))
    (hint_pos : 0 < ∫ x in (0 : ℝ)..(r t_hit), w x t_hit) : wr' < 0 := by
  have hr_hit_pos : 0 < r t_hit := hr_pos t_hit ⟨ht_hit.le, le_rfl⟩
  have hw_slice_cont : ContinuousOn (fun x ↦ w x t_hit) (Set.Icc 0 (r t_hit)) :=
    hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨ht_hit.le, le_rfl⟩, hx⟩
  have hex_x₀ : ∃ x₀ ∈ Set.Ioo 0 (r t_hit), 0 < w x₀ t_hit := by
    by_contra! hall_le
    have hall_zero_oo : ∀ x ∈ Set.Ioo 0 (r t_hit), w x t_hit = 0 := fun x hx ↦
      le_antisymm (hall_le x hx) (hw_nn t_hit ⟨ht_hit.le, le_rfl⟩ x ⟨hx.1.le, hx.2.le⟩)
    have hall_zero : ∀ x ∈ Set.Icc 0 (r t_hit), w x t_hit = 0 := fun x hx ↦ by
      have hne : (𝓝[Set.Ioo 0 (r t_hit)] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hr_hit_pos.ne ▸ hx)
      exact tendsto_nhds_unique ((hw_slice_cont x hx).mono Set.Ioo_subset_Icc_self)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun y hy ↦ (hall_zero_oo y hy).symm)))
    have hint_zero : ∫ x in (0 : ℝ)..(r t_hit), w x t_hit = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦
        hall_zero x (uIcc_of_le hr_hit_pos.le ▸ hx)).trans intervalIntegral.integral_zero
    linarith
  obtain ⟨x₀, hx₀_mem, hw_x₀_pos⟩ := hex_x₀
  set μ : ℝ := w x₀ t_hit / 2
  have hμ_pos : 0 < μ := half_pos hw_x₀_pos
  obtain ⟨δ_w, hδ_w_pos, hw_osc⟩ := Metric.continuousWithinAt_iff.mp
    (hw_cont (x₀, t_hit) ⟨⟨ht_hit.le, le_rfl⟩, hx₀_mem.1.le, hx₀_mem.2.le⟩) μ hμ_pos
  set r_w : ℝ := min (x₀ / 2) (min ((r t_hit - x₀) / 2) (δ_w / 2))
  have hrw_pos : 0 < r_w :=
    lt_min (half_pos hx₀_mem.1) (lt_min (half_pos (sub_pos.mpr hx₀_mem.2)) (half_pos hδ_w_pos))
  have hrw_le_half : r_w ≤ x₀ / 2 := min_le_left _ _
  have hxr_pos : 0 < x₀ - r_w := by linarith [hx₀_mem.1]
  set M_s : ℝ := (K : ℝ)
  have : 0 ≤ M_s := K.coe_nonneg
  have hr_lower : ∀ t ∈ Set.Icc (t_hit / 2) t_hit, r t_hit - M_s * (t_hit - t) ≤ r t := by
    intro t ht
    have hdist := hr_lip.dist_le_mul t ht t_hit ⟨by linarith, le_rfl⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hdist
    have hle := (neg_le_abs (r t - r t_hit)).trans hdist
    dsimp only [M_s]; linarith
  set δ₁ : ℝ := min (t_hit / 2) (min (δ_w / 2) ((r t_hit - x₀) / (M_s + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos ht_hit)
    (lt_min (half_pos hδ_w_pos) (div_pos (sub_pos.mpr hx₀_mem.2) (by positivity)))
  set t₁ : ℝ := t_hit - δ₁
  have hδ₁_le_half : δ₁ ≤ t_hit / 2 := min_le_left _ _
  have ht₁_ge_half : t_hit / 2 ≤ t₁ := by dsimp only [t₁]; linarith
  have ht₁_pos : 0 < t₁ := (half_pos ht_hit).trans_le ht₁_ge_half
  have ht₁_lt : t₁ < t_hit := by dsimp only [t₁]; linarith
  set c : ℝ := (r t_hit - x₀) / δ₁
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hx₀_mem.2) hδ₁_pos
  have hc_ge_M : M_s ≤ c := by
    have h1 : δ₁ ≤ (r t_hit - x₀) / (M_s + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < M_s + 1)).mp h1
    have h3 : M_s + 1 ≤ c := (le_div_iff₀ hδ₁_pos).mpr (by linarith)
    linarith
  let γ : ℝ → ℝ := fun t ↦ x₀ + c * (t - t₁)
  have hγ_t₁ : γ t₁ = x₀ := by simp [γ]
  have hγ_hit : γ t_hit = r t_hit := by
    dsimp only [γ, c]
    rw [show t_hit - t₁ = δ₁ by dsimp only [t₁]; ring, div_mul_cancel₀ _ hδ₁_pos.ne']; ring
  have hγ_le_r : ∀ t ∈ Set.Icc t₁ t_hit, γ t ≤ r t := fun t ht ↦ by
    have : γ t = r t_hit - c * (t_hit - t) := by rw [← hγ_hit]; dsimp only [γ]; ring
    have hmul : M_s * (t_hit - t) ≤ c * (t_hit - t) :=
      mul_le_mul_of_nonneg_right hc_ge_M (sub_nonneg.mpr ht.2)
    linarith [hr_lower t ⟨ht₁_ge_half.trans ht.1, ht.2⟩]
  have hγ_ge_x₀ : ∀ t ∈ Set.Icc t₁ t_hit, x₀ ≤ γ t := fun t ht ↦ by
    dsimp only [γ]; linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr ht.1)]
  have hw_init_t₁ : ∀ x ∈ Set.Icc (x₀ - r_w) x₀, μ ≤ w x t₁ := fun x hx ↦ by
    have hx_slab : (x, t₁) ∈ {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t_hit ∧ p.1 ∈ Set.Icc 0 (r p.2)} :=
      ⟨⟨ht₁_pos.le, ht₁_lt.le⟩, hxr_pos.le.trans hx.1,
        hx.2.trans (hγ_t₁ ▸ hγ_le_r t₁ ⟨le_rfl, ht₁_lt.le⟩)⟩
    have hdist : dist (x, t₁) (x₀, t_hit) < δ_w := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr ht₁_lt.le)]
      have hr_d : r_w ≤ δ_w / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hδ₁_d : δ₁ ≤ δ_w / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [t₁]; exact ⟨by linarith [hx.1], by linarith⟩
    have hd_lt : |w x t₁ - w x₀ t_hit| < μ := by
      simpa only [Function.uncurry, Real.dist_eq] using hw_osc hx_slab hdist
    dsimp only [μ] at hd_lt ⊢; linarith [(abs_lt.mp hd_lt).1]
  obtain ⟨ψ, ψx, ψxx, hψ_cont, hψ_init, hψ_bd, hψ_pde⟩ :=
    exists_tiltedSine_barrier (x₀ := x₀) (t₁ := t₁) hα hc_pos hrw_pos hμ_pos
  have hshift_c : Continuous fun p : ℝ × ℝ ↦ (p.1, t₁ + p.2) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hγ_c : Continuous fun τ : ℝ ↦ γ (t₁ + τ) := by dsimp only [γ]; fun_prop
  have hd_nn : ∀ τ ∈ Set.Icc 0 δ₁, ∀ x ∈ Set.Icc (γ (t₁ + τ) - r_w) (γ (t₁ + τ)),
      0 ≤ w x (t₁ + τ) - ψ x (t₁ + τ) := by
    refine moving_strip_min_principle (α := α) (T := δ₁) (c := 0)
      (a := fun τ ↦ γ (t₁ + τ) - r_w) (b := fun τ ↦ γ (t₁ + τ))
      (u := fun x τ ↦ w x (t₁ + τ) - ψ x (t₁ + τ))
      (ux := fun x τ ↦ wx x (t₁ + τ) - ψx x (t₁ + τ))
      (uxx := fun x τ ↦ wxx x (t₁ + τ) - ψxx x (t₁ + τ))
      hα hδ₁_pos le_rfl (hγ_c.sub continuous_const).continuousOn hγ_c.continuousOn
      (fun _ _ ↦ by linarith) ?_ ?_ ?_ ?_ ?_
    · refine (hw_cont.comp hshift_c.continuousOn fun p hp ↦ ?_).sub
        (hψ_cont.comp hshift_c).continuousOn
      have ht_m : t₁ + p.2 ∈ Set.Icc t₁ t_hit := ⟨by linarith [hp.1.1], by
        dsimp only [t₁] at *; linarith [hp.1.2]⟩
      exact ⟨⟨ht₁_pos.le.trans ht_m.1, ht_m.2⟩,
        (hxr_pos.le.trans (sub_le_sub_right (hγ_ge_x₀ _ ht_m) r_w)).trans hp.2.1,
        hp.2.2.trans (hγ_le_r _ ht_m)⟩
    · intro x hx
      rw [add_zero, hγ_t₁] at hx; rw [add_zero]
      linarith [hw_init_t₁ x hx, hψ_init x hx]
    · intro τ hτ
      refine Or.inl ?_
      rw [(hψ_bd (t₁ + τ)).2.1, sub_zero]
      have ht_m : t₁ + τ ∈ Set.Icc t₁ t_hit := ⟨by linarith [hτ.1], by
        dsimp only [t₁]; linarith [hτ.2]⟩
      exact hw_nn (t₁ + τ) ⟨ht₁_pos.le.trans ht_m.1, ht_m.2⟩ (γ (t₁ + τ) - r_w)
        ⟨hxr_pos.le.trans (sub_le_sub_right (hγ_ge_x₀ _ ht_m) r_w),
          (by linarith : γ (t₁ + τ) - r_w ≤ γ (t₁ + τ)).trans (hγ_le_r _ ht_m)⟩
    · intro τ hτ
      rw [(hψ_bd (t₁ + τ)).1, sub_zero]
      have ht_m : t₁ + τ ∈ Set.Icc t₁ t_hit := ⟨by linarith [hτ.1], by
        dsimp only [t₁]; linarith [hτ.2]⟩
      exact hw_nn (t₁ + τ) ⟨ht₁_pos.le.trans ht_m.1, ht_m.2⟩ (γ (t₁ + τ))
        ⟨(hxr_pos.le.trans (by linarith : x₀ - r_w ≤ x₀)).trans (hγ_ge_x₀ _ ht_m), hγ_le_r _ ht_m⟩
    · intro τ hτ x hx
      have ht_Ioo : t₁ + τ ∈ Set.Ioo 0 t_hit := ⟨by linarith [hτ.1], by
        dsimp only [t₁]; linarith [hτ.2]⟩
      have ht_m : t₁ + τ ∈ Set.Icc t₁ t_hit := ⟨by linarith [hτ.1], ht_Ioo.2.le⟩
      have hx_Ioo : x ∈ Set.Ioo 0 (r (t₁ + τ)) :=
        ⟨hxr_pos.trans_le ((sub_le_sub_right (hγ_ge_x₀ _ ht_m) r_w).trans hx.1.le),
          hx.2.trans_le (hγ_le_r _ ht_m)⟩
      obtain ⟨hwx, hwxx, hwt⟩ := hw_pde (t₁ + τ) ht_Ioo x hx_Ioo
      obtain ⟨hψx, hψxx, hψt⟩ := hψ_pde x (t₁ + τ)
      have hsh : HasDerivAt (fun s : ℝ ↦ t₁ + s) 1 τ := (hasDerivAt_id' τ).const_add t₁
      exact ⟨hwx.sub hψx, hwxx.sub hψxx, α * wxx x (t₁ + τ) - α * ψxx x (t₁ + τ),
        ((hwt.comp τ hsh).congr_deriv (mul_one _)).sub ((hψt.comp τ hsh).congr_deriv (mul_one _)),
        by linarith⟩
  have hhit_ge : ∀ x ∈ Set.Icc (r t_hit - r_w) (r t_hit), 0 ≤ w x t_hit - ψ x t_hit := fun x hx ↦ by
    have h := hd_nn δ₁ ⟨hδ₁_pos.le, le_rfl⟩ x
    have ht_eq : t₁ + δ₁ = t_hit := by dsimp only [t₁]; ring
    rw [ht_eq, hγ_hit] at h; exact h hx
  have hsub_dom : Set.Icc (r t_hit - r_w) (r t_hit) ⊆ Set.Icc 0 (r t_hit) := fun y hy ↦
    ⟨(hxr_pos.le.trans (sub_le_sub_right hx₀_mem.2.le r_w)).trans hy.1, hy.2⟩
  have hmin : IsMinOn (fun y ↦ w y t_hit - ψ y t_hit)
      (Set.Icc (r t_hit - r_w) (r t_hit)) (r t_hit) := fun y hy ↦ by
    change w (r t_hit) t_hit - ψ (r t_hit) t_hit ≤ w y t_hit - ψ y t_hit
    rw [hw_hit_zero, ← hγ_hit, (hψ_bd t_hit).1, sub_self]; exact hhit_ge y hy
  have hd_diff : HasDerivWithinAt (fun y ↦ w y t_hit - ψ y t_hit)
      (wr' - ψx (r t_hit) t_hit) (Set.Icc (r t_hit - r_w) (r t_hit)) (r t_hit) :=
    (hw_deriv_hit.mono hsub_dom).sub (hψ_pde (r t_hit) t_hit).1.hasDerivWithinAt
  have hle0 := derivWithin_Icc_right_nonpos_of_isMinOn (by linarith : r t_hit - r_w < r t_hit)
    hmin hd_diff
  have hneg : ψx (r t_hit) t_hit < 0 := by rw [← hγ_hit]; exact (hψ_bd t_hit).2.2
  linarith

/-- **Two-phase strict monotone comparison on a finite horizon**: for any two finite-horizon
classical two-phase Stefan solutions on `[0, T]` sharing the same nonnegative continuous boundary
fluxes `(q_c, q_f)` with `s₀₁ < s₀₂`, `Tl₀₁ ≤ Tl₀₂` on `[0, s₀₁]`, `T_m ≤ Tl₀₂` on `[0, s₀₂]`,
`Ts₀₁ ≤ Ts₀₂` on `[s₀₂, L]`, and `Ts₀₁ ≤ T_m` on `[s₀₁, L]`, we have `s₁(t) < s₂(t)`,
`Tl₁(x, t) ≤ Tl₂(x, t)` on `[0, s₁(t)]`, and `Ts₁(x, t) ≤ Ts₂(x, t)` on `[s₂(t), L]` for all
`t ∈ [0, T]`. -/
theorem twoPhase_strict_comparison_horizon {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀₁ s₀₂ : ℝ} {Tl₀₁ Ts₀₁ Tl₀₂ Ts₀₂ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀₁ Tl₀₁ Ts₀₁ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀₂ Tl₀₂ Ts₀₂ q_c q_f Tl₂ Ts₂ s₂)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q_c t) (hqf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q_f t)
    (hs₀_lt : s₀₁ < s₀₂)
    (hTl₀_le : ∀ x ∈ Set.Icc 0 s₀₁, Tl₀₁ x ≤ Tl₀₂ x)
    (hTl₀₂_ge : ∀ x ∈ Set.Icc 0 s₀₂, M.meltingTemp ≤ Tl₀₂ x)
    (hTs₀_le : ∀ x ∈ Set.Icc s₀₂ M.domainLength, Ts₀₁ x ≤ Ts₀₂ x)
    (hTs₀₁_le : ∀ x ∈ Set.Icc s₀₁ M.domainLength, Ts₀₁ x ≤ M.meltingTemp) :
    (∀ t ∈ Set.Icc 0 T, s₁ t < s₂ t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s₁ t), Tl₁ x t ≤ Tl₂ x t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (s₂ t) M.domainLength, Ts₁ x t ≤ Ts₂ x t) := by
  have hTl₂_ge : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s₂ t), M.meltingTemp ≤ Tl₂ x t :=
    horizon_liquid_ge_melting hsol₂ hTl₀₂_ge fun t ht ↦ hqc_nn t ⟨ht.1.le, ht.2.le⟩
  have hTs₁_le : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (s₁ t) M.domainLength,
      Ts₁ x t ≤ M.meltingTemp :=
    horizon_solid_le_melting hsol₁ hTs₀₁_le fun t ht ↦ hqf_nn t ⟨ht.1.le, ht.2.le⟩
  have hs_strict : ∀ t ∈ Set.Icc 0 T, s₁ t < s₂ t := by
    by_contra! hbad
    obtain ⟨t_bad, ht_bad_Icc, hbad_le⟩ := hbad
    let S_bad : Set ℝ := Set.Icc 0 T ∩ (fun t ↦ s₂ t - s₁ t) ⁻¹' Set.Iic 0
    have hS_closed : IsClosed S_bad :=
      (hsol₂.interface_continuousOn.sub hsol₁.interface_continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t_hit : ℝ := sInf S_bad
    have ht_hit_mem : t_hit ∈ S_bad :=
      hS_closed.csInf_mem ⟨t_bad, ht_bad_Icc, sub_nonpos.mpr hbad_le⟩ hS_bdd
    have ht_hit_Icc : t_hit ∈ Set.Icc 0 T := ht_hit_mem.1
    have hs_hit_le : s₂ t_hit ≤ s₁ t_hit := sub_nonpos.mp ht_hit_mem.2
    have ht_hit_pos : 0 < t_hit := lt_of_le_of_ne ht_hit_Icc.1 fun h0 ↦ by
      rw [← h0, hsol₁.interface_init, hsol₂.interface_init] at hs_hit_le; linarith
    have ht_hit_Ioc : t_hit ∈ Set.Ioc 0 T := ⟨ht_hit_pos, ht_hit_Icc.2⟩
    have hs_lt_before : ∀ t ∈ Set.Ico 0 t_hit, s₁ t < s₂ t := fun t ht ↦ by
      by_contra! hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_hit_Icc.2⟩,
        sub_nonpos.mpr hge⟩) ht.2
    have hs_le_Icc : ∀ t ∈ Set.Icc 0 t_hit, s₁ t ≤ s₂ t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hne : (𝓝[Set.Ioo 0 t_hit] t_hit).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (closure_Ioo ht_hit_pos.ne ▸ right_mem_Icc.mpr ht_hit_pos.le)
        have hc := ((hsol₂.interface_continuousOn.sub hsol₁.interface_continuousOn) t_hit
          ht_hit_Icc).mono fun _ (hτ : _ ∈ Set.Ioo 0 t_hit) ↦ ⟨hτ.1.le, hτ.2.le.trans ht_hit_Icc.2⟩
        have hge0 : 0 ≤ s₂ t_hit - s₁ t_hit := ge_of_tendsto hc.tendsto
          (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦
            sub_nonneg.mpr (hs_lt_before τ ⟨hτ.1.le, hτ.2⟩).le))
        linarith
      · exact (hs_lt_before t ⟨ht.1, hlt⟩).le
    have hs_hit_eq : s₁ t_hit = s₂ t_hit :=
      le_antisymm (hs_le_Icc t_hit ⟨ht_hit_pos.le, le_rfl⟩) hs_hit_le
    have hTl_le := horizon_liquid_le_of_s_le hsol₁ hsol₂ ht_hit_pos ht_hit_Icc.2 hs_le_Icc hTl₀_le
      fun t ht ↦ hTl₂_ge t ⟨ht.1.le, ht.2.trans ht_hit_Icc.2⟩ (s₁ t)
        ⟨(hsol₁.interface_mem_Ioo t ⟨ht.1.le, ht.2.trans ht_hit_Icc.2⟩).1.le,
          hs_le_Icc t ⟨ht.1.le, ht.2⟩⟩
    have hTs_le := horizon_solid_le_of_s_le hsol₁ hsol₂ ht_hit_pos ht_hit_Icc.2 hs_le_Icc hTs₀_le
      fun t ht ↦ hTs₁_le t ⟨ht.1.le, ht.2.trans ht_hit_Icc.2⟩ (s₂ t)
        ⟨hs_le_Icc t ⟨ht.1.le, ht.2⟩,
          (hsol₂.interface_mem_Ioo t ⟨ht.1.le, ht.2.trans ht_hit_Icc.2⟩).2.le⟩
    let dTl₁ := derivWithin (fun y ↦ Tl₁ y t_hit) (Set.Icc 0 (s₁ t_hit)) (s₁ t_hit)
    let dTl₂ := derivWithin (fun y ↦ Tl₂ y t_hit) (Set.Icc 0 (s₂ t_hit)) (s₂ t_hit)
    let dTs₁ := derivWithin (fun y ↦ Ts₁ y t_hit) (Set.Icc (s₁ t_hit) M.domainLength) (s₁ t_hit)
    let dTs₂ := derivWithin (fun y ↦ Ts₂ y t_hit) (Set.Icc (s₂ t_hit) M.domainLength) (s₂ t_hit)
    let v₁ := (-M.liquidConductivity * dTl₁ + M.solidConductivity * dTs₁) / M.latentHeatVol
    let v₂ := (-M.liquidConductivity * dTl₂ + M.solidConductivity * dTs₂) / M.latentHeatVol
    have hv_sub_np : v₂ - v₁ ≤ 0 := derivWithin_Icc_right_nonpos_of_isMinOn ht_hit_pos
      (fun t ht ↦ by
        change s₂ t_hit - s₁ t_hit ≤ s₂ t - s₁ t
        rw [hs_hit_eq, sub_self]; exact sub_nonneg.mpr (hs_le_Icc t ht))
      (((hsol₂.interface_hasDerivWithinAt t_hit ht_hit_Ioc).sub
        (hsol₁.interface_hasDerivWithinAt t_hit ht_hit_Ioc)).mono
        (Icc_subset_Icc_right ht_hit_Icc.2))
    have hs1_hit_Ioo := hsol₁.interface_mem_Ioo t_hit ht_hit_Icc
    have hd1_l := (hsol₁.liquid_diffOn_space t_hit ht_hit_Ioc (s₁ t_hit)
      (right_mem_Icc.mpr hs1_hit_Ioo.1.le)).hasDerivWithinAt
    have hd2_l : HasDerivWithinAt (fun y ↦ Tl₂ y t_hit) dTl₂ (Set.Icc 0 (s₁ t_hit)) (s₁ t_hit) := by
      rw [hs_hit_eq]
      exact (hsol₂.liquid_diffOn_space t_hit ht_hit_Ioc (s₂ t_hit)
        (right_mem_Icc.mpr (hs_hit_eq ▸ hs1_hit_Ioo.1).le)).hasDerivWithinAt
    have hdTl_np : dTl₂ - dTl₁ ≤ 0 := by
      have hmin_l : IsMinOn (fun y ↦ Tl₂ y t_hit - Tl₁ y t_hit)
          (Set.Icc 0 (s₁ t_hit)) (s₁ t_hit) := fun y hy ↦ by
        change Tl₂ (s₁ t_hit) t_hit - Tl₁ (s₁ t_hit) t_hit ≤ Tl₂ y t_hit - Tl₁ y t_hit
        rw [hsol₁.liquid_interface t_hit ht_hit_Ioc, hs_hit_eq,
          hsol₂.liquid_interface t_hit ht_hit_Ioc, sub_self]
        exact sub_nonneg.mpr (hTl_le t_hit ⟨ht_hit_pos.le, le_rfl⟩ y hy)
      exact derivWithin_Icc_right_nonpos_of_isMinOn hs1_hit_Ioo.1 hmin_l (hd2_l.sub hd1_l)
    have hr_hit_pos : 0 < M.domainLength - s₂ t_hit := by linarith [hs1_hit_Ioo.2, hs_hit_eq]
    have hd2_s : HasDerivWithinAt (fun z ↦ Ts₂ (M.domainLength - z) t_hit) (-dTs₂)
        (Set.Icc 0 (M.domainLength - s₂ t_hit)) (M.domainLength - s₂ t_hit) := by
      simpa only [sub_sub_cancel] using
        solid_refl_derivWithin hsol₂ ht_hit_Ioc (right_mem_Icc.mpr hr_hit_pos.le)
    have hd1_s : HasDerivWithinAt (fun z ↦ Ts₁ (M.domainLength - z) t_hit) (-dTs₁)
        (Set.Icc 0 (M.domainLength - s₂ t_hit)) (M.domainLength - s₂ t_hit) := by
      rw [← hs_hit_eq]
      simpa only [sub_sub_cancel] using
        solid_refl_derivWithin hsol₁ ht_hit_Ioc (right_mem_Icc.mpr (by linarith [hs1_hit_Ioo.2]))
    have hdTs_nn : 0 ≤ dTs₂ - dTs₁ := by
      have hmin_s : IsMinOn (fun z ↦ Ts₂ (M.domainLength - z) t_hit -
          Ts₁ (M.domainLength - z) t_hit)
          (Set.Icc 0 (M.domainLength - s₂ t_hit)) (M.domainLength - s₂ t_hit) := fun z hz ↦ by
        change Ts₂ (M.domainLength - (M.domainLength - s₂ t_hit)) t_hit -
            Ts₁ (M.domainLength - (M.domainLength - s₂ t_hit)) t_hit ≤
          Ts₂ (M.domainLength - z) t_hit - Ts₁ (M.domainLength - z) t_hit
        rw [sub_sub_cancel, hsol₂.solid_interface t_hit ht_hit_Ioc, ← hs_hit_eq,
          hsol₁.solid_interface t_hit ht_hit_Ioc, sub_self]
        exact sub_nonneg.mpr (hTs_le t_hit ⟨ht_hit_pos.le, le_rfl⟩ (M.domainLength - z)
          ⟨by linarith [hz.2, hs_hit_eq], by linarith [hz.1]⟩)
      linarith [derivWithin_Icc_right_nonpos_of_isMinOn hr_hit_pos hmin_s (hd2_s.sub hd1_s)]
    have hs₀₁_Ioo := hsol₁.interface_init ▸ hsol₁.interface_mem_Ioo 0 ⟨le_rfl, hsol₁.T_pos.le⟩
    have hs₀₂_Ioo := hsol₂.interface_init ▸ hsol₂.interface_mem_Ioo 0 ⟨le_rfl, hsol₂.T_pos.le⟩
    have hbal1 := hsol₁.enthalpy_balance hqc_cont hqf_cont ht_hit_Icc
    have hbal2 := hsol₂.enthalpy_balance hqc_cont hqf_cont ht_hit_Icc
    rw [latentHeatVol_mul_twoPhaseAsymptoticInterface] at hbal1 hbal2
    have hdiff_0 := twoPhaseEnthalpy_sub_of_le M hs₀₁_Ioo.1.le hs₀_lt.le hs₀₂_Ioo.2.le
      ((hsol₁.interface_init ▸ horizon_liquid_slice_cont hsol₁ ⟨le_rfl, hsol₁.T_pos.le⟩).congr
        fun x hx ↦ (hsol₁.liquid_init x hx).symm)
      ((hsol₂.interface_init ▸ horizon_liquid_slice_cont hsol₂ ⟨le_rfl, hsol₂.T_pos.le⟩).congr
        fun x hx ↦ (hsol₂.liquid_init x hx).symm)
      ((hsol₁.interface_init ▸ horizon_solid_slice_cont hsol₁ ⟨le_rfl, hsol₁.T_pos.le⟩).congr
        fun x hx ↦ (hsol₁.solid_init x hx).symm)
      ((hsol₂.interface_init ▸ horizon_solid_slice_cont hsol₂ ⟨le_rfl, hsol₂.T_pos.le⟩).congr
        fun x hx ↦ (hsol₂.solid_init x hx).symm)
    have hdiff_hit := twoPhaseEnthalpy_sub_of_le M hs1_hit_Ioo.1.le hs_hit_eq.le
      (hs_hit_eq ▸ hs1_hit_Ioo.2).le
      (horizon_liquid_slice_cont hsol₁ ht_hit_Icc) (horizon_liquid_slice_cont hsol₂ ht_hit_Icc)
      (horizon_solid_slice_cont hsol₁ ht_hit_Icc) (horizon_solid_slice_cont hsol₂ ht_hit_Icc)
    rw [hs_hit_eq, sub_self, mul_zero, intervalIntegral.integral_same,
      intervalIntegral.integral_same, add_zero, zero_add, zero_add] at hdiff_hit
    have hklα : 0 < M.liquidConductivity / M.liquidDiffusivity :=
      div_pos M.liquidConductivity_pos M.liquidDiffusivity_pos
    have hksα : 0 < M.solidConductivity / M.solidDiffusivity :=
      div_pos M.solidConductivity_pos M.solidDiffusivity_pos
    have hor : 0 < (∫ x in (0 : ℝ)..(s₁ t_hit), (Tl₂ x t_hit - Tl₁ x t_hit)) ∨
        0 < (∫ x in (s₂ t_hit)..M.domainLength, (Ts₂ x t_hit - Ts₁ x t_hit)) := by
      have hi1 : 0 ≤ ∫ x in (0 : ℝ)..s₀₁, (Tl₀₂ x - Tl₀₁ x) :=
        intervalIntegral.integral_nonneg hs₀₁_Ioo.1.le fun x hx ↦ sub_nonneg.mpr (hTl₀_le x hx)
      have hi2 : 0 ≤ ∫ x in s₀₁..s₀₂, (Tl₀₂ x - M.meltingTemp) :=
        intervalIntegral.integral_nonneg hs₀_lt.le fun x hx ↦
          sub_nonneg.mpr (hTl₀₂_ge x ⟨hs₀₁_Ioo.1.le.trans hx.1, hx.2⟩)
      have hi3 : 0 ≤ ∫ x in s₀₁..s₀₂, (M.meltingTemp - Ts₀₁ x) :=
        intervalIntegral.integral_nonneg hs₀_lt.le fun x hx ↦
          sub_nonneg.mpr (hTs₀₁_le x ⟨hx.1, hx.2.trans hs₀₂_Ioo.2.le⟩)
      have hi4 : 0 ≤ ∫ x in s₀₂..M.domainLength, (Ts₀₂ x - Ts₀₁ x) :=
        intervalIntegral.integral_nonneg hs₀₂_Ioo.2.le fun x hx ↦ sub_nonneg.mpr (hTs₀_le x hx)
      have hlat : 0 < M.latentHeatVol * (s₀₂ - s₀₁) :=
        mul_pos M.latentHeatVol_pos (sub_pos.mpr hs₀_lt)
      by_contra! hboth; rw [← hs_hit_eq] at hbal2 hdiff_hit hboth; nlinarith
    have hkl := M.liquidConductivity_pos; have hks := M.solidConductivity_pos
    have hγ := M.latentHeatVol_pos
    have hv_rel : M.latentHeatVol * (v₂ - v₁) =
        -M.liquidConductivity * (dTl₂ - dTl₁) + M.solidConductivity * (dTs₂ - dTs₁) := by
      dsimp only [v₁, v₂]; field_simp [hγ.ne']; ring
    rcases hor with hliq_pos | hsol_pos
    · obtain ⟨K₁, hK₁⟩ := hsol₁.interface_locally_lipschitz (t_hit / 2) t_hit
        (half_pos ht_hit_pos) (by linarith) ht_hit_Icc.2
      have hdTl_neg : dTl₂ - dTl₁ < 0 :=
        tiltedSine_hopf_right_deriv_neg (α := M.liquidDiffusivity) (r := s₁)
          (w := fun x t ↦ Tl₂ x t - Tl₁ x t)
          (wx := fun x t ↦ deriv (fun y ↦ Tl₂ y t) x - deriv (fun y ↦ Tl₁ y t) x)
          (wxx := fun x t ↦ deriv (deriv (fun y ↦ Tl₂ y t)) x - deriv (deriv (fun y ↦ Tl₁ y t)) x)
          M.liquidDiffusivity_pos ht_hit_pos
          (fun t ht ↦ (hsol₁.interface_mem_Ioo t ⟨ht.1, ht.2.trans ht_hit_Icc.2⟩).1) hK₁
          (liquid_diff_continuousOn hsol₁ hsol₂ ht_hit_Icc.2 hs_le_Icc)
          (fun t ht x hx ↦ sub_nonneg.mpr (hTl_le t ht x hx))
          (by rw [hsol₁.liquid_interface t_hit ht_hit_Ioc, hs_hit_eq,
            hsol₂.liquid_interface t_hit ht_hit_Ioc, sub_self])
          (fun t ht x hx ↦ by
            have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le ht_hit_Icc.2⟩
            have hx2 : x ∈ Set.Ioo 0 (s₂ t) :=
              ⟨hx.1, hx.2.trans_le (hs_le_Icc t ⟨ht.1.le, ht.2.le⟩)⟩
            refine ⟨(hsol₂.liquid_diff_space_interior t htT x hx2).hasDerivAt.sub
                (hsol₁.liquid_diff_space_interior t htT x hx).hasDerivAt,
              (hsol₂.liquid_diff2_space_interior t htT x hx2).hasDerivAt.sub
                (hsol₁.liquid_diff2_space_interior t htT x hx).hasDerivAt, ?_⟩
            refine ((hsol₂.liquid_diff_time_interior t htT x hx2).hasDerivAt.sub
              (hsol₁.liquid_diff_time_interior t htT x hx).hasDerivAt).congr_deriv ?_
            rw [hsol₁.liquid_heat_eq t htT x hx, hsol₂.liquid_heat_eq t htT x hx2]; ring)
          (hd2_l.sub hd1_l) hliq_pos
      nlinarith
    · obtain ⟨K₂, hK₂⟩ := hsol₂.interface_locally_lipschitz (t_hit / 2) t_hit
        (half_pos ht_hit_pos) (by linarith) ht_hit_Icc.2
      have hK₂_refl : LipschitzOnWith K₂ (fun t ↦ M.domainLength - s₂ t)
          (Set.Icc (t_hit / 2) t_hit) :=
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
          rw [Real.dist_eq, Real.dist_eq,
            show M.domainLength - s₂ a - (M.domainLength - s₂ b) = -(s₂ a - s₂ b) by ring, abs_neg]
          simpa [Real.dist_eq] using hK₂.dist_le_mul a ha b hb
      have hint_refl : 0 < ∫ y in (0 : ℝ)..(M.domainLength - s₂ t_hit),
          (Ts₂ (M.domainLength - y) t_hit - Ts₁ (M.domainLength - y) t_hit) := by
        have hcov := intervalIntegral.integral_comp_sub_left
          (fun x ↦ Ts₂ x t_hit - Ts₁ x t_hit) M.domainLength
          (a := 0) (b := M.domainLength - s₂ t_hit)
        simp only [sub_sub_cancel, sub_zero] at hcov; linarith
      have hneg_lt : (-dTs₂) - (-dTs₁) < 0 :=
        tiltedSine_hopf_right_deriv_neg (α := M.solidDiffusivity)
          (r := fun t ↦ M.domainLength - s₂ t)
          (w := fun y t ↦ Ts₂ (M.domainLength - y) t - Ts₁ (M.domainLength - y) t)
          (wx := fun y t ↦ -deriv (fun x ↦ Ts₂ x t) (M.domainLength - y) -
            (-deriv (fun x ↦ Ts₁ x t) (M.domainLength - y)))
          (wxx := fun y t ↦ deriv (deriv (fun x ↦ Ts₂ x t)) (M.domainLength - y) -
            deriv (deriv (fun x ↦ Ts₁ x t)) (M.domainLength - y))
          M.solidDiffusivity_pos ht_hit_pos
          (fun t ht ↦ sub_pos.mpr (hsol₂.interface_mem_Ioo t ⟨ht.1, ht.2.trans ht_hit_Icc.2⟩).2)
          hK₂_refl (solid_refl_diff_continuousOn hsol₁ hsol₂ ht_hit_Icc.2 hs_le_Icc)
          (fun t ht y hy ↦ sub_nonneg.mpr (hTs_le t ht (M.domainLength - y)
            ⟨by linarith [hy.2], by linarith [hy.1]⟩))
          (by rw [sub_sub_cancel, hsol₂.solid_interface t_hit ht_hit_Ioc, ← hs_hit_eq,
            hsol₁.solid_interface t_hit ht_hit_Ioc, sub_self])
          (fun t ht y hy ↦ by
            have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, ht.2.trans_le ht_hit_Icc.2⟩
            have hy1 : y ∈ Set.Ioo 0 (M.domainLength - s₁ t) :=
              ⟨hy.1, by linarith [hy.2, hs_le_Icc t ⟨ht.1.le, ht.2.le⟩]⟩
            obtain ⟨h2x, h2xx, h2t⟩ := solid_refl_interior_derivs hsol₂ htT hy
            obtain ⟨h1x, h1xx, h1t⟩ := solid_refl_interior_derivs hsol₁ htT hy1
            exact ⟨h2x.sub h1x, h2xx.sub h1xx, (h2t.sub h1t).congr_deriv (by ring)⟩)
          (hd2_s.sub hd1_s) hint_refl
      nlinarith
  refine ⟨hs_strict,
    horizon_liquid_le_of_s_le hsol₁ hsol₂ hsol₁.T_pos le_rfl (fun t ht ↦ (hs_strict t ht).le)
      hTl₀_le (fun t ht ↦ hTl₂_ge t ⟨ht.1.le, ht.2⟩ (s₁ t)
        ⟨(hsol₁.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1.le, (hs_strict t ⟨ht.1.le, ht.2⟩).le⟩),
    horizon_solid_le_of_s_le hsol₁ hsol₂ hsol₁.T_pos le_rfl (fun t ht ↦ (hs_strict t ht).le)
      hTs₀_le (fun t ht ↦ hTs₁_le t ⟨ht.1.le, ht.2⟩ (s₂ t)
        ⟨(hs_strict t ⟨ht.1.le, ht.2⟩).le,
          (hsol₂.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2.le⟩)⟩

end StrictComparison

/-! ### 3. Smallness-Preserving Cannon–Primicerio Majorants -/

section Majorants

private theorem continuousOn_netFluxIntegral {T : ℝ} {q_c q_f : ℝ → ℝ} (hT : 0 < T)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)) (Set.Icc 0 T) := by
  have hsub_c : ContinuousOn (fun τ ↦ q_c τ - q_f τ) (Set.Icc 0 T) := hqc_cont.sub hqf_cont
  obtain ⟨rM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hsub_c)
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨|q_c rM - q_f rM|, abs_nonneg _⟩)
    fun x hx y hy ↦ ?_).continuousOn
  have hsub_i : (∫ τ in (0 : ℝ)..x, (q_c τ - q_f τ)) - ∫ τ in (0 : ℝ)..y, (q_c τ - q_f τ) =
      ∫ τ in y..x, (q_c τ - q_f τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hsub_c.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hy)).intervalIntegrable)
      ((hsub_c.mono (uIcc_subset_Icc hy hx)).intervalIntegrable)]; ring
  rw [Real.dist_eq, hsub_i, Real.dist_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (C := |q_c rM - q_f rM|) fun r hr ↦
      (Real.norm_eq_abs _).trans_le (hmax (uIcc_subset_Icc hy hx (uIoc_subset_uIcc hr)))
  rwa [Real.norm_eq_abs] at hle

private theorem majorant_liquid_props {L Tm s₀ TlBar μl δ : ℝ} {Tl₀ : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 L) (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTl₀_s₀ : Tl₀ s₀ = Tm) (hTlBar : 0 < TlBar) (hμl : 0 < μl)
    (hδ : δ ∈ Set.Ioo 0 (L - s₀))
    (hTl₀_bar : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - Tm ∈ Set.Icc 0 (TlBar * (1 - Real.exp (μl * (x - s₀))))) :
    let c_δ := TlBar * Real.exp (-μl * L) * (1 - Real.exp (-μl * δ))
    let Tl₀_δ : ℝ → ℝ := fun x ↦ if x ≤ s₀ then Tl₀ x + c_δ else Tm + c_δ * ((s₀ + δ - x) / δ)
    ContinuousOn Tl₀_δ (Set.Icc 0 (s₀ + δ)) ∧
    Tl₀_δ (s₀ + δ) = Tm ∧
    (∀ x ∈ Set.Icc 0 (s₀ + δ),
      Tl₀_δ x - Tm ∈ Set.Icc 0 (TlBar * (1 - Real.exp (μl * (x - (s₀ + δ)))))) ∧
    (∀ x ∈ Set.Icc 0 s₀, Tl₀ x ≤ Tl₀_δ x) ∧
    (0 ≤ ∫ x in (0 : ℝ)..s₀, (Tl₀_δ x - Tl₀ x)) ∧
    (∫ x in (0 : ℝ)..s₀, (Tl₀_δ x - Tl₀ x)) ≤ TlBar * μl * L * δ ∧
    (0 ≤ ∫ x in s₀..(s₀ + δ), (Tl₀_δ x - Tm)) ∧
    (∫ x in s₀..(s₀ + δ), (Tl₀_δ x - Tm)) ≤ TlBar * δ := by
  intro c_δ Tl₀_δ
  have hL_pos : 0 < L := hs₀.1.trans hs₀.2
  have h1m_nn : 0 ≤ 1 - Real.exp (-μl * δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hδ.1]))
  have hcδ_pos : 0 < c_δ := mul_pos (mul_pos hTlBar (Real.exp_pos _))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hδ.1])))
  have hexp_L_le : Real.exp (-μl * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcδ_le_lin : c_δ ≤ TlBar * μl * δ := by
    have h1m_le : 1 - Real.exp (-μl * δ) ≤ μl * δ := by linarith [Real.add_one_le_exp (-μl * δ)]
    have h1 := mul_le_mul hexp_L_le h1m_le h1m_nn zero_le_one
    dsimp only [c_δ]; nlinarith
  have hcont : ContinuousOn Tl₀_δ (Set.Icc 0 (s₀ + δ)) := by
    rw [← Set.Icc_union_Icc_eq_Icc hs₀.1.le (by linarith [hδ.1])]
    have hl : ContinuousOn Tl₀_δ (Set.Icc 0 s₀) :=
      (hTl₀_cont.add continuousOn_const).congr fun x hx ↦ by
        dsimp only [Tl₀_δ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
    have hr : ContinuousOn Tl₀_δ (Set.Icc s₀ (s₀ + δ)) := by
      have hlin : Continuous (fun x : ℝ ↦ Tm + c_δ * ((s₀ + δ - x) / δ)) := by fun_prop
      refine hlin.continuousOn.congr fun x hx ↦ ?_
      dsimp only [Tl₀_δ]
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hTl₀_s₀]
        have h1 : (s₀ + δ - s₀) / δ = 1 := by field_simp [hδ.1.ne']; ring
        rw [h1, mul_one]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
    exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
  have hs₀δ : Tl₀_δ (s₀ + δ) = Tm := by
    dsimp only [Tl₀_δ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith [hδ.1])),
      sub_self, zero_div, mul_zero, add_zero]
  have hbar : ∀ x ∈ Set.Icc 0 (s₀ + δ),
      Tl₀_δ x - Tm ∈ Set.Icc 0 (TlBar * (1 - Real.exp (μl * (x - (s₀ + δ))))) := by
    intro x hx
    by_cases hxs : x ≤ s₀
    · dsimp only [Tl₀_δ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxs h]
      have hxb := hTl₀_bar x ⟨hx.1, hxs⟩
      refine ⟨by linarith [hxb.1], ?_⟩
      have hexp_ge : Real.exp (-μl * L) ≤ Real.exp (μl * (x - s₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1, hs₀.2])
      have hmul : c_δ ≤ TlBar * Real.exp (μl * (x - s₀)) * (1 - Real.exp (-μl * δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hTlBar.le) h1m_nn
      have hid : Real.exp (μl * (x - s₀)) * Real.exp (-μl * δ) =
          Real.exp (μl * (x - (s₀ + δ))) := by rw [← Real.exp_add]; congr 1; ring
      linarith [hxb.2, show TlBar * Real.exp (μl * (x - s₀)) * (1 - Real.exp (-μl * δ)) =
        TlBar * Real.exp (μl * (x - s₀)) - TlBar * Real.exp (μl * (x - (s₀ + δ))) by
          rw [← hid]; ring]
    · dsimp only [Tl₀_δ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxs, add_sub_cancel_left]
      set θ : ℝ := (s₀ + δ - x) / δ
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.2) hδ.1.le
      have hθ1 : θ ≤ 1 := (div_le_one hδ.1).mpr (by linarith [not_le.mp hxs])
      refine ⟨mul_nonneg hcδ_pos.le hθ0, ?_⟩
      have hconv := convexOn_exp.2 (mem_univ (-μl * δ)) (mem_univ (0 : ℝ)) hθ0
        (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
      have harg : θ * (-μl * δ) = μl * (x - (s₀ + δ)) := by
        dsimp only [θ]; field_simp [hδ.1.ne']; ring
      rw [harg] at hconv
      have h1m_ge : θ * (1 - Real.exp (-μl * δ)) ≤ 1 - Real.exp (μl * (x - (s₀ + δ))) := by linarith
      have hcδ_le : c_δ ≤ TlBar * (1 - Real.exp (-μl * δ)) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_L_le hTlBar.le) h1m_nn
        dsimp only [c_δ]; linarith
      calc
        c_δ * θ ≤ (TlBar * (1 - Real.exp (-μl * δ))) * θ := mul_le_mul_of_nonneg_right hcδ_le hθ0
        _ = TlBar * (θ * (1 - Real.exp (-μl * δ))) := by ring
        _ ≤ TlBar * (1 - Real.exp (μl * (x - (s₀ + δ)))) :=
          mul_le_mul_of_nonneg_left h1m_ge hTlBar.le
  have hdom : ∀ x ∈ Set.Icc 0 s₀, Tl₀ x ≤ Tl₀_δ x := fun x hx ↦ by
    dsimp only [Tl₀_δ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]; linarith
  have hI1_nn : 0 ≤ ∫ x in (0 : ℝ)..s₀, (Tl₀_δ x - Tl₀ x) :=
    intervalIntegral.integral_nonneg hs₀.1.le fun x hx ↦ sub_nonneg.mpr (hdom x hx)
  have hI1_hi : (∫ x in (0 : ℝ)..s₀, (Tl₀_δ x - Tl₀ x)) ≤ TlBar * μl * L * δ := by
    have hcongr : (∫ x in (0 : ℝ)..s₀, (Tl₀_δ x - Tl₀ x)) = ∫ _ in (0 : ℝ)..s₀, c_δ :=
      intervalIntegral.integral_congr fun x hx ↦ by
        have hxs : x ≤ s₀ := (uIcc_of_le hs₀.1.le ▸ hx).2
        dsimp only [Tl₀_δ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxs h]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc
      s₀ * c_δ ≤ L * (TlBar * μl * δ) := mul_le_mul hs₀.2.le hcδ_le_lin hcδ_pos.le hL_pos.le
      _ = TlBar * μl * L * δ := by ring
  have hsle : s₀ ≤ s₀ + δ := by linarith [hδ.1]
  have hI2_nn : 0 ≤ ∫ x in s₀..(s₀ + δ), (Tl₀_δ x - Tm) :=
    intervalIntegral.integral_nonneg hsle fun x hx ↦ (hbar x ⟨hs₀.1.le.trans hx.1, hx.2⟩).1
  have hI2_hi : (∫ x in s₀..(s₀ + δ), (Tl₀_δ x - Tm)) ≤ TlBar * δ := by
    have hc : ContinuousOn (fun x ↦ Tl₀_δ x - Tm) (Set.Icc s₀ (s₀ + δ)) :=
      (hcont.mono (Icc_subset_Icc_left hs₀.1.le)).sub continuousOn_const
    have hle := intervalIntegral.integral_mono_on (μ := volume) hsle
      (hc.mono (uIcc_of_le hsle ▸ Subset.rfl)).intervalIntegrable
      (intervalIntegrable_const (c := TlBar)) fun x hx ↦ by
        nlinarith [(hbar x ⟨hs₀.1.le.trans hx.1, hx.2⟩).2,
          Real.exp_pos (μl * (x - (s₀ + δ)))]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] using
      hle
  exact ⟨hcont, hs₀δ, hbar, hdom, hI1_nn, hI1_hi, hI2_nn, hI2_hi⟩

private theorem majorant_solid_props {L Tm s₀ TsBar μs δ : ℝ} {Ts₀ : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 L) (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ L))
    (hTsBar : 0 < TsBar) (hμs : 0 < μs) (hδ : δ ∈ Set.Ioo 0 (L - s₀))
    (hTs₀_bar : ∀ x ∈ Set.Icc s₀ L,
      Ts₀ x - Tm ∈ Set.Icc (-TsBar * (1 - Real.exp (-μs * (x - s₀)))) 0) :
    let Ts₀_δ : ℝ → ℝ := fun x ↦ max (Ts₀ x) (Tm - TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ)))))
    ContinuousOn Ts₀_δ (Set.Icc (s₀ + δ) L) ∧
    Ts₀_δ (s₀ + δ) = Tm ∧
    (∀ x ∈ Set.Icc (s₀ + δ) L,
      Ts₀_δ x - Tm ∈ Set.Icc (-TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ))))) 0) ∧
    (∀ x ∈ Set.Icc (s₀ + δ) L, Ts₀ x ≤ Ts₀_δ x) ∧
    (0 ≤ ∫ x in s₀..(s₀ + δ), (Tm - Ts₀ x)) ∧
    (∫ x in s₀..(s₀ + δ), (Tm - Ts₀ x)) ≤ TsBar * δ ∧
    (0 ≤ ∫ x in (s₀ + δ)..L, (Ts₀_δ x - Ts₀ x)) ∧
    (∫ x in (s₀ + δ)..L, (Ts₀_δ x - Ts₀ x)) ≤ TsBar * μs * L * δ := by
  intro Ts₀_δ
  have hsle : s₀ ≤ s₀ + δ := by linarith [hδ.1]
  have hsδ_lt : s₀ + δ < L := by linarith [hδ.2]
  have hcont : ContinuousOn Ts₀_δ (Set.Icc (s₀ + δ) L) := by
    have hbar_c : Continuous (fun x : ℝ ↦ Tm - TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ))))) := by
      fun_prop
    exact (hTs₀_cont.mono (Icc_subset_Icc_left hsle)).sup hbar_c.continuousOn
  have hs₀δ : Ts₀_δ (s₀ + δ) = Tm := by
    dsimp only [Ts₀_δ]
    rw [sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero, sub_zero]
    exact max_eq_right (by linarith [(hTs₀_bar (s₀ + δ) ⟨hsle, hsδ_lt.le⟩).2])
  have hbar : ∀ x ∈ Set.Icc (s₀ + δ) L,
      Ts₀_δ x - Tm ∈ Set.Icc (-TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ))))) 0 := fun x hx ↦ by
    have hxb := hTs₀_bar x ⟨hsle.trans hx.1, hx.2⟩
    have h1m_nn : 0 ≤ 1 - Real.exp (-μs * (x - (s₀ + δ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    have hmr := le_max_right (Ts₀ x) (Tm - TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ)))))
    have hmax_le : max (Ts₀ x) (Tm - TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ))))) ≤ Tm :=
      max_le (by linarith [hxb.2]) (by nlinarith)
    exact ⟨by dsimp only [Ts₀_δ]; linarith, by dsimp only [Ts₀_δ]; linarith⟩
  have hdom : ∀ x ∈ Set.Icc (s₀ + δ) L, Ts₀ x ≤ Ts₀_δ x := fun _ _ ↦ le_max_left _ _
  have hI3_nn : 0 ≤ ∫ x in s₀..(s₀ + δ), (Tm - Ts₀ x) :=
    intervalIntegral.integral_nonneg hsle fun x hx ↦
      by linarith [(hTs₀_bar x ⟨hx.1, hx.2.trans hsδ_lt.le⟩).2]
  have hI3_hi : (∫ x in s₀..(s₀ + δ), (Tm - Ts₀ x)) ≤ TsBar * δ := by
    have hc : ContinuousOn (fun x ↦ Tm - Ts₀ x) (Set.Icc s₀ (s₀ + δ)) :=
      continuousOn_const.sub (hTs₀_cont.mono (Icc_subset_Icc_right hsδ_lt.le))
    have hle := intervalIntegral.integral_mono_on (μ := volume) hsle
      (hc.mono (uIcc_of_le hsle ▸ Subset.rfl)).intervalIntegrable
      (intervalIntegrable_const (c := TsBar)) fun x hx ↦ by
        nlinarith [(hTs₀_bar x ⟨hx.1, hx.2.trans hsδ_lt.le⟩).1,
          Real.exp_pos (-μs * (x - s₀))]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] using
      hle
  have hI4_nn : 0 ≤ ∫ x in (s₀ + δ)..L, (Ts₀_δ x - Ts₀ x) :=
    intervalIntegral.integral_nonneg hsδ_lt.le fun x hx ↦ sub_nonneg.mpr (hdom x hx)
  have hI4_hi : (∫ x in (s₀ + δ)..L, (Ts₀_δ x - Ts₀ x)) ≤ TsBar * μs * L * δ := by
    have hc : ContinuousOn (fun x ↦ Ts₀_δ x - Ts₀ x) (Set.Icc (s₀ + δ) L) :=
      hcont.sub (hTs₀_cont.mono (Icc_subset_Icc_left hsle))
    have h1m_s : 1 - Real.exp (-μs * δ) ≤ μs * δ := by linarith [Real.add_one_le_exp (-μs * δ)]
    have h1m_snn : 0 ≤ 1 - Real.exp (-μs * δ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hδ.1]))
    have hδ_pos : 0 < δ := hδ.1
    have hle := intervalIntegral.integral_mono_on (μ := volume) hsδ_lt.le
      (hc.mono (uIcc_of_le hsδ_lt.le ▸ Subset.rfl)).intervalIntegrable
      (intervalIntegrable_const (c := TsBar * μs * δ)) fun x hx ↦ by
        dsimp only [Ts₀_δ]
        have hpos_rhs : 0 ≤ TsBar * μs * δ := by positivity
        refine sub_le_iff_le_add.mpr (max_le (by linarith) ?_)
        have hxb := (hTs₀_bar x ⟨hsle.trans hx.1, hx.2⟩).1
        have hexp_le1 : Real.exp (-μs * (x - (s₀ + δ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
        have hprod : Real.exp (-μs * (x - (s₀ + δ))) * (1 - Real.exp (-μs * δ)) ≤ μs * δ := by
          have := mul_le_mul hexp_le1 h1m_s h1m_snn zero_le_one; linarith
        have hid : Real.exp (-μs * (x - (s₀ + δ))) * Real.exp (-μs * δ) =
            Real.exp (-μs * (x - s₀)) := by rw [← Real.exp_add]; congr 1; ring
        have : Real.exp (-μs * (x - (s₀ + δ))) - Real.exp (-μs * (x - s₀)) ≤ μs * δ := by
          linarith [show Real.exp (-μs * (x - (s₀ + δ))) * (1 - Real.exp (-μs * δ)) =
            Real.exp (-μs * (x - (s₀ + δ))) - Real.exp (-μs * (x - s₀)) by rw [← hid]; ring]
        nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc
      (∫ x in (s₀ + δ)..L, (Ts₀_δ x - Ts₀ x))
        ≤ (L - (s₀ + δ)) * (TsBar * μs * δ) := hle
      _ ≤ L * (TsBar * μs * δ) :=
        mul_le_mul_of_nonneg_right (by linarith [hs₀.1, hδ_pos]) (by positivity)
      _ = TsBar * μs * L * δ := by ring
  exact ⟨hcont, hs₀δ, hbar, hdom, hI3_nn, hI3_hi, hI4_nn, hI4_hi⟩

/-- **Smallness-preserving Cannon–Primicerio majorants**: given Cannon–Primicerio initial data
`(s₀, Tl₀, Ts₀)` and continuous fluxes `(q_c, q_f)` satisfying strict enthalpy containment on
`[0, T]`, there exist `C_maj > 0` and `δ₀ ∈ (0, L - s₀]` such that for every `δ ∈ (0, δ₀)`, the
shifted profiles `(s₀ + δ, Tl₀_δ, Ts₀_δ)` satisfy the identical continuity, melting-temperature,
and exponential initial barrier hypotheses with the same parameters `(TlBar, TsBar, ηl, ηs)`,
dominate `(Tl₀, Ts₀)` pointwise, shift the asymptotic interface by `0 ≤ s_∞(δ) - s_∞ ≤ C_maj * δ`,
and preserve strict enthalpy containment in `(0, γ * L)` on `[0, T]`. -/
theorem exists_cannonPrimicerio_majorant {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hE_open : ∀ t ∈ Set.Icc 0 T,
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) :
    ∃ (C_maj δ₀ : ℝ), 0 < C_maj ∧ 0 < δ₀ ∧ δ₀ ≤ M.domainLength - s₀ ∧
      ∀ δ ∈ Set.Ioo 0 δ₀, ∃ Tl₀_δ Ts₀_δ : ℝ → ℝ,
        s₀ + δ ∈ Set.Ioo 0 M.domainLength ∧
        ContinuousOn Tl₀_δ (Set.Icc 0 (s₀ + δ)) ∧
        ContinuousOn Ts₀_δ (Set.Icc (s₀ + δ) M.domainLength) ∧
        Tl₀_δ (s₀ + δ) = M.meltingTemp ∧
        Ts₀_δ (s₀ + δ) = M.meltingTemp ∧
        (∀ x ∈ Set.Icc 0 (s₀ + δ),
          Tl₀_δ x - M.meltingTemp ∈ Set.Icc 0
            (TlBar * (1 - Real.exp
              (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - (s₀ + δ)))))) ∧
        (∀ x ∈ Set.Icc (s₀ + δ) M.domainLength,
          Ts₀_δ x - M.meltingTemp ∈ Set.Icc
            (-TsBar * (1 - Real.exp
              (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - (s₀ + δ))))) 0) ∧
        (∀ x ∈ Set.Icc 0 s₀, Tl₀ x ≤ Tl₀_δ x) ∧
        (∀ x ∈ Set.Icc (s₀ + δ) M.domainLength, Ts₀ x ≤ Ts₀_δ x) ∧
        0 ≤ _root_.StefanProblem.twoPhaseAsymptoticInterface M (s₀ + δ) Tl₀_δ Ts₀_δ -
            _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ ∧
        _root_.StefanProblem.twoPhaseAsymptoticInterface M (s₀ + δ) Tl₀_δ Ts₀_δ -
            _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ ≤ C_maj * δ ∧
        (∀ t ∈ Set.Icc 0 T,
          M.latentHeatVol *
              _root_.StefanProblem.twoPhaseAsymptoticInterface M (s₀ + δ) Tl₀_δ Ts₀_δ +
            ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) := by
  let μl : ℝ := M.domainLength * ηl * M.liquidDiffusivity⁻¹
  let μs : ℝ := M.domainLength * ηs * M.solidDiffusivity⁻¹
  have hμl_pos : 0 < μl := mul_pos (mul_pos M.domainLength_pos hηl)
    (inv_pos.mpr M.liquidDiffusivity_pos)
  have hμs_pos : 0 < μs := mul_pos (mul_pos M.domainLength_pos hηs)
    (inv_pos.mpr M.solidDiffusivity_pos)
  let C_maj : ℝ := 1 +
    (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
      (TlBar * μl * M.domainLength + TlBar) +
    (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
      (TsBar * μs * M.domainLength + TsBar)
  have hC_pos : 0 < C_maj := by
    dsimp only [C_maj]
    have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
    have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
    have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
    positivity
  let E : ℝ → ℝ := fun t ↦
    M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
      ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    continuousOn_const.add (continuousOn_netFluxIntegral hT hqc_cont hqf_cont)
  obtain ⟨tM, htM_mem, hE_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hE_cont
  have hgap_pos : 0 < M.latentHeatVol * M.domainLength - E tM := sub_pos.mpr (hE_open tM htM_mem).2
  set δ₀ : ℝ := min (M.domainLength - s₀)
    ((M.latentHeatVol * M.domainLength - E tM) / (M.latentHeatVol * C_maj))
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hs₀.2)
    (div_pos hgap_pos (mul_pos M.latentHeatVol_pos hC_pos))
  refine ⟨C_maj, δ₀, hC_pos, hδ₀_pos, min_le_left _ _, fun δ hδ ↦ ?_⟩
  have hδ_Ioo : δ ∈ Set.Ioo 0 (M.domainLength - s₀) := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hδ_lt_gap : M.latentHeatVol * (C_maj * δ) < M.latentHeatVol * M.domainLength - E tM := by
    have hmul := (lt_div_iff₀ (mul_pos M.latentHeatVol_pos hC_pos)).mp
      (hδ.2.trans_le (min_le_right _ _))
    linarith
  have hneg_μs : ∀ z : ℝ, -M.domainLength * ηs * M.solidDiffusivity⁻¹ * z = -μs * z :=
    fun z ↦ by dsimp only [μs]; ring
  obtain ⟨hTl₀δ_c, hTl₀δ_s, hTl₀δ_b, hTl₀_dom, hI1_nn, hI1_hi, hI2_nn, hI2_hi⟩ :=
    majorant_liquid_props hs₀ hTl₀_cont hTl₀_s₀ hTlBar hμl_pos hδ_Ioo hTl₀_barrier
  obtain ⟨hTs₀δ_c, hTs₀δ_s, hTs₀δ_b, hTs₀_dom, hI3_nn, hI3_hi, hI4_nn, hI4_hi⟩ :=
    majorant_solid_props hs₀ hTs₀_cont hTsBar hμs_pos hδ_Ioo
      (fun x hx ↦ by simpa only [hneg_μs] using hTs₀_barrier x hx)
  let c_δ : ℝ := TlBar * Real.exp (-μl * M.domainLength) * (1 - Real.exp (-μl * δ))
  let Tl₀_δ : ℝ → ℝ := fun x ↦
    if x ≤ s₀ then Tl₀ x + c_δ else M.meltingTemp + c_δ * ((s₀ + δ - x) / δ)
  let Ts₀_δ : ℝ → ℝ := fun x ↦
    max (Ts₀ x) (M.meltingTemp - TsBar * (1 - Real.exp (-μs * (x - (s₀ + δ)))))
  have hs₀δ_Ioo : s₀ + δ ∈ Set.Ioo 0 M.domainLength :=
    ⟨by linarith [hs₀.1, hδ.1], by linarith [hδ_Ioo.2]⟩
  have hdiff_E := twoPhaseEnthalpy_sub_of_le M hs₀.1.le (by linarith [hδ.1]) hs₀δ_Ioo.2.le
    hTl₀_cont hTl₀δ_c hTs₀_cont hTs₀δ_c
  rw [← latentHeatVol_mul_twoPhaseAsymptoticInterface,
    ← latentHeatVol_mul_twoPhaseAsymptoticInterface] at hdiff_E
  have hγ := M.latentHeatVol_pos
  have hklα := div_pos M.liquidConductivity_pos M.liquidDiffusivity_pos
  have hksα := div_pos M.solidConductivity_pos M.solidDiffusivity_pos
  have hshift_nn :
      0 ≤ _root_.StefanProblem.twoPhaseAsymptoticInterface M (s₀ + δ) Tl₀_δ Ts₀_δ -
          _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ := by nlinarith [hδ.1]
  have hshift_hi :
      _root_.StefanProblem.twoPhaseAsymptoticInterface M (s₀ + δ) Tl₀_δ Ts₀_δ -
          _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ ≤ C_maj * δ := by
    have hγ_mul : M.latentHeatVol * (C_maj * δ) = M.latentHeatVol * δ +
        (M.liquidConductivity / M.liquidDiffusivity) *
          (TlBar * μl * M.domainLength * δ + TlBar * δ) +
        (M.solidConductivity / M.solidDiffusivity) *
          (TsBar * μs * M.domainLength * δ + TsBar * δ) := by
      dsimp only [C_maj]
      field_simp [hγ.ne', M.liquidDiffusivity_ne_zero, M.solidDiffusivity_ne_zero]
    nlinarith
  refine ⟨Tl₀_δ, Ts₀_δ, hs₀δ_Ioo, hTl₀δ_c, hTs₀δ_c, hTl₀δ_s, hTs₀δ_s, hTl₀δ_b,
    fun x hx ↦ by simpa only [hneg_μs] using hTs₀δ_b x hx,
    hTl₀_dom, hTs₀_dom, hshift_nn, hshift_hi, fun t ht ↦ ?_⟩
  have hEt := hE_open t ht; have hEt_le : E t ≤ E tM := isMaxOn_iff.mp hE_max t ht
  dsimp only [E] at hEt_le hδ_lt_gap; exact ⟨by nlinarith [hEt.1], by nlinarith⟩

end Majorants

/-! ### 4. Finite-Horizon and Global Physical-Domain Uniqueness -/

section Uniqueness

/-- **Finite-horizon physical-domain uniqueness for two-phase Cannon–Primicerio solutions**:
assuming that finite-horizon classical solutions exist on `[0, T]` for every initial dataset
`(s₀', Tl₀', Ts₀')` satisfying the same Cannon–Primicerio exponential barriers and strict enthalpy
containment on `[0, T]`, any two finite-horizon classical solutions `(Tl₁, Ts₁, s₁)` and
`(Tl₂, Ts₂, s₂)` for `(s₀, Tl₀, Ts₀, q_c, q_f)` coincide identically on `[0, T]`, `[0, s₁(t)]`,
and `[s₁(t), L]`. -/
theorem twoPhaseHorizonSol_unique_of_exists {T : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q_c t) (hqf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q_f t)
    (hE_open : ∀ t ∈ Set.Icc 0 T,
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength))
    (hexists : ∀ (s₀' : ℝ) (Tl₀' Ts₀' : ℝ → ℝ),
      s₀' ∈ Set.Ioo 0 M.domainLength →
      ContinuousOn Tl₀' (Set.Icc 0 s₀') →
      ContinuousOn Ts₀' (Set.Icc s₀' M.domainLength) →
      Tl₀' s₀' = M.meltingTemp → Ts₀' s₀' = M.meltingTemp →
      (∀ x ∈ Set.Icc 0 s₀', Tl₀' x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀'))))) →
      (∀ x ∈ Set.Icc s₀' M.domainLength, Ts₀' x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀')))) 0) →
      (∀ t ∈ Set.Icc 0 T,
        M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀' Tl₀' Ts₀' +
          ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) →
      ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
        IsTwoPhaseHorizonSol T M s₀' Tl₀' Ts₀' q_c q_f Tl Ts s)
    (hsol₁ : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl₁ Ts₁ s₁)
    (hsol₂ : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl₂ Ts₂ s₂) :
    (∀ t ∈ Set.Icc 0 T, s₁ t = s₂ t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s₁ t), Tl₁ x t = Tl₂ x t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (s₁ t) M.domainLength, Ts₁ x t = Ts₂ x t) := by
  obtain ⟨C_maj, δ₀, hC_pos, hδ₀_pos, _, hmaj⟩ := exists_cannonPrimicerio_majorant hsol₁.T_pos hs₀
    hTl₀_cont hTs₀_cont hTl₀_s₀ hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier
    hqc_cont hqf_cont hE_open
  have hTs₁_le := horizon_solid_le_melting hsol₁ (fun x hx ↦ by linarith [(hTs₀_barrier x hx).2])
    fun t ht ↦ hqf_nn t ⟨ht.1.le, ht.2.le⟩
  have hTs₂_le := horizon_solid_le_melting hsol₂ (fun x hx ↦ by linarith [(hTs₀_barrier x hx).2])
    fun t ht ↦ hqf_nn t ⟨ht.1.le, ht.2.le⟩
  have hs_eq : ∀ t ∈ Set.Icc 0 T, s₁ t = s₂ t := fun t ht ↦ by
    by_contra hne
    set ε : ℝ := |s₁ t - s₂ t|
    have hε_pos : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    set δ : ℝ := min (δ₀ / 2) (ε / (2 * C_maj))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (div_pos hε_pos (by positivity))
    have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    obtain ⟨Tl₀_δ, Ts₀_δ, hs₀δ_Ioo, hTl₀δ_c, hTs₀δ_c, hTl₀δ_s, hTs₀δ_s, hTl₀δ_b, hTs₀δ_b,
      hTl₀_dom, hTs₀_dom, _, hshift_hi, hEδ_open⟩ := hmaj δ ⟨hδ_pos, hδ_lt⟩
    obtain ⟨Tl_δ, Ts_δ, s_δ, hsol_δ⟩ := hexists (s₀ + δ) Tl₀_δ Ts₀_δ hs₀δ_Ioo hTl₀δ_c hTs₀δ_c
      hTl₀δ_s hTs₀δ_s hTl₀δ_b hTs₀δ_b hEδ_open
    have hTl_δ_ge := horizon_liquid_ge_melting hsol_δ (fun x hx ↦ sub_nonneg.mp (hTl₀δ_b x hx).1)
      fun τ hτ ↦ hqc_nn τ ⟨hτ.1.le, hτ.2.le⟩
    have hgap : ∀ (Tl_i Ts_i : ℝ → ℝ → ℝ) (s_i : ℝ → ℝ),
        IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl_i Ts_i s_i →
        (∀ τ ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (s_i τ) M.domainLength, Ts_i x τ ≤ M.meltingTemp) →
        0 < s_δ t - s_i t ∧ s_δ t - s_i t ≤ C_maj * δ := fun Tl_i Ts_i s_i hsol_i hTs_i_le ↦ by
      obtain ⟨hsi_lt, hTli_le, hTsi_le⟩ := twoPhase_strict_comparison_horizon hsol_i hsol_δ
        hqc_cont hqf_cont hqc_nn hqf_nn (by linarith : s₀ < s₀ + δ) hTl₀_dom
        (fun x hx ↦ sub_nonneg.mp (hTl₀δ_b x hx).1) hTs₀_dom
        (fun x hx ↦ by linarith [(hTs₀_barrier x hx).2])
      have hbal_i := hsol_i.enthalpy_balance hqc_cont hqf_cont ht
      have hbal_δ := hsol_δ.enthalpy_balance hqc_cont hqf_cont ht
      have hsub_E := twoPhaseEnthalpy_sub_of_le M (hsol_i.interface_mem_Ioo t ht).1.le
        (hsi_lt t ht).le (hsol_δ.interface_mem_Ioo t ht).2.le
        (horizon_liquid_slice_cont hsol_i ht) (horizon_liquid_slice_cont hsol_δ ht)
        (horizon_solid_slice_cont hsol_i ht) (horizon_solid_slice_cont hsol_δ ht)
      have hi1 : 0 ≤ ∫ x in (0 : ℝ)..(s_i t), (Tl_δ x t - Tl_i x t) :=
        intervalIntegral.integral_nonneg (hsol_i.interface_mem_Ioo t ht).1.le
          fun x hx ↦ sub_nonneg.mpr (hTli_le t ht x hx)
      have hi2 : 0 ≤ ∫ x in (s_i t)..(s_δ t), (Tl_δ x t - M.meltingTemp) :=
        intervalIntegral.integral_nonneg (hsi_lt t ht).le fun x hx ↦
          sub_nonneg.mpr (hTl_δ_ge t ht x ⟨(hsol_i.interface_mem_Ioo t ht).1.le.trans hx.1, hx.2⟩)
      have hi3 : 0 ≤ ∫ x in (s_i t)..(s_δ t), (M.meltingTemp - Ts_i x t) :=
        intervalIntegral.integral_nonneg (hsi_lt t ht).le fun x hx ↦
          sub_nonneg.mpr (hTs_i_le t ht x ⟨hx.1, hx.2.trans (hsol_δ.interface_mem_Ioo t ht).2.le⟩)
      have hi4 : 0 ≤ ∫ x in (s_δ t)..M.domainLength, (Ts_δ x t - Ts_i x t) :=
        intervalIntegral.integral_nonneg (hsol_δ.interface_mem_Ioo t ht).2.le
          fun x hx ↦ sub_nonneg.mpr (hTsi_le t ht x hx)
      have hklα := div_pos M.liquidConductivity_pos M.liquidDiffusivity_pos
      have hksα := div_pos M.solidConductivity_pos M.solidDiffusivity_pos
      have hγ := M.latentHeatVol_pos
      exact ⟨sub_pos.mpr (hsi_lt t ht), by nlinarith⟩
    obtain ⟨h1_pos, h1_hi⟩ := hgap Tl₁ Ts₁ s₁ hsol₁ hTs₁_le
    obtain ⟨h2_pos, h2_hi⟩ := hgap Tl₂ Ts₂ s₂ hsol₂ hTs₂_le
    have hle : δ ≤ ε / (2 * C_maj) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C_maj)).mp hle
    have habs_le : |s₁ t - s₂ t| ≤ C_maj * δ := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [ε] at hmul; linarith
  have hTl_12 := horizon_liquid_le_of_s_le hsol₁ hsol₂ hsol₁.T_pos le_rfl
    (fun t ht ↦ (hs_eq t ht).le) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by rw [hs_eq t ⟨ht.1.le, ht.2⟩, hsol₂.liquid_interface t ht])
  have hTl_21 := horizon_liquid_le_of_s_le hsol₂ hsol₁ hsol₂.T_pos le_rfl
    (fun t ht ↦ (hs_eq t ht).ge) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by rw [← hs_eq t ⟨ht.1.le, ht.2⟩, hsol₁.liquid_interface t ht])
  have hTs_12 := horizon_solid_le_of_s_le hsol₁ hsol₂ hsol₁.T_pos le_rfl
    (fun t ht ↦ (hs_eq t ht).le) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by rw [← hs_eq t ⟨ht.1.le, ht.2⟩, hsol₁.solid_interface t ht])
  have hTs_21 := horizon_solid_le_of_s_le hsol₂ hsol₁ hsol₂.T_pos le_rfl
    (fun t ht ↦ (hs_eq t ht).ge) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by rw [hs_eq t ⟨ht.1.le, ht.2⟩, hsol₂.solid_interface t ht])
  refine ⟨hs_eq,
    fun t ht x hx ↦ le_antisymm (hTl_12 t ht x hx) (hTl_21 t ht x (hs_eq t ht ▸ hx)),
    fun t ht x hx ↦ le_antisymm (hTs_12 t ht x (hs_eq t ht ▸ hx)) (hTs_21 t ht x hx)⟩

/-- **Global physical-domain uniqueness for two-phase Cannon–Primicerio classical solutions**:
assuming finite-horizon existence on every `[0, T]` (`T > 0`) for Cannon–Primicerio datasets
sharing `(M, TlBar, TsBar, ηl, ηs, q_c, q_f)`, any two global classical solutions `(Tl₁, Ts₁, s₁)`
and `(Tl₂, Ts₂, s₂)` with empty jump set coincide on `[0, ∞)`, `[0, s₁(t)]`, and `[s₁(t), L]`. -/
theorem twoPhaseClassicalSol_unique_of_horizon_exists
    (M : _root_.StefanProblem.TwoPhaseMaterial) {s₀ TlBar TsBar ηl ηs : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Ici 0)) (hqf_cont : ContinuousOn q_f (Set.Ici 0))
    (hqc_nn : ∀ t ≥ 0, 0 ≤ q_c t) (hqf_nn : ∀ t ≥ 0, 0 ≤ q_f t)
    (henthalpy :
      let s_inf := s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
      ∀ t ≥ 0, M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈
        Set.Ioo 0 (M.latentHeatVol * M.domainLength))
    (hexists : ∀ (T : ℝ), 0 < T → ∀ (s₀' : ℝ) (Tl₀' Ts₀' : ℝ → ℝ),
      s₀' ∈ Set.Ioo 0 M.domainLength →
      ContinuousOn Tl₀' (Set.Icc 0 s₀') →
      ContinuousOn Ts₀' (Set.Icc s₀' M.domainLength) →
      Tl₀' s₀' = M.meltingTemp → Ts₀' s₀' = M.meltingTemp →
      (∀ x ∈ Set.Icc 0 s₀', Tl₀' x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀'))))) →
      (∀ x ∈ Set.Icc s₀' M.domainLength, Ts₀' x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀')))) 0) →
      (∀ t ∈ Set.Icc 0 T,
        M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀' Tl₀' Ts₀' +
          ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) →
      ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
        IsTwoPhaseHorizonSol T M s₀' Tl₀' Ts₀' q_c q_f Tl Ts s)
    {Tl₁ Ts₁ Tl₂ Ts₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hsol₁ : _root_.StefanProblem.IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl₁ Ts₁ s₁)
    (hsol₂ : _root_.StefanProblem.IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl₂ Ts₂ s₂) :
    (∀ t ≥ 0, s₁ t = s₂ t) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s₁ t), Tl₁ x t = Tl₂ x t) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Icc (s₁ t) M.domainLength, Ts₁ x t = Ts₂ x t) := by
  have hhor : ∀ t ≥ 0, s₁ t = s₂ t ∧
      (∀ x ∈ Set.Icc 0 (s₁ t), Tl₁ x t = Tl₂ x t) ∧
      (∀ x ∈ Set.Icc (s₁ t) M.domainLength, Ts₁ x t = Ts₂ x t) := by
    intro t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨hs, hTl, hTs⟩ := twoPhaseHorizonSol_unique_of_exists hs₀ hTl₀_cont hTs₀_cont
      hTl₀_s₀ hTlBar hTsBar hηl hηs hTl₀_barrier hTs₀_barrier
      (hqc_cont.mono fun _ hτ ↦ hτ.1) (hqf_cont.mono fun _ hτ ↦ hτ.1)
      (fun τ hτ ↦ hqc_nn τ hτ.1) (fun τ hτ ↦ hqf_nn τ hτ.1)
      (fun τ hτ ↦ henthalpy τ hτ.1) (hexists (t + 1) hT)
      (IsTwoPhaseHorizonSol.of_classicalSol hT hsol₁)
      (IsTwoPhaseHorizonSol.of_classicalSol hT hsol₂)
    exact ⟨hs t ⟨ht, by linarith⟩, hTl t ⟨ht, by linarith⟩, hTs t ⟨ht, by linarith⟩⟩
  exact ⟨fun t ht ↦ (hhor t ht).1, fun t ht ↦ (hhor t ht).2.1, fun t ht ↦ (hhor t ht).2.2⟩

end Uniqueness

end PaperLib.StefanProblem
