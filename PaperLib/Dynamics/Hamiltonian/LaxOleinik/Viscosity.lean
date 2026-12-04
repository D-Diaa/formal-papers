module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Basic

import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Semigroup
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak KAM Viscosity Theory and Uniqueness of Mañé's Critical Value

This module establishes the Crandall–Lions viscosity characterization of backward weak KAM
solutions, calibrated supersolution inequalities, classical equivalence on open domains, nontrivial
kinetic viscosity witnesses, and uniqueness of Mañé's critical value:

- Every backward weak KAM solution `(u, c)` for a continuous, bounded-below Lagrangian `L` is a
  global Crandall–Lions viscosity subsolution of `tonelliDualHamiltonian L x (d_x u) = c`
  (`Dynamics.IsBackwardWeakKAM.isHJViscositySubsolution`).
- Along any piecewise-`C¹` (or globally `C¹`) calibrated curve differentiable at `0`, every
  differentiable lower test function satisfies the viscosity supersolution inequality
  (`Dynamics.le_tonelliDualHamiltonian_of_calibrated_isLocalMin`,
  `Dynamics.le_tonelliDualHamiltonian_of_contDiff_calibrated_isLocalMin`).
- Classical equivalence between viscosity and pointwise classical solutions for differentiable
  functions (`Dynamics.isHJViscositySolution_iff_of_differentiableAt`,
  `Dynamics.isHJViscositySolution_iff_of_isOpen_differentiableOn`), together with nontrivial
  positive linear-potential and negative norm-corner witnesses on real inner product spaces
  (`Dynamics.isHJViscositySolution_inner`, `Dynamics.not_isHJViscositySolution_norm`,
  `Dynamics.exists_isHJViscositySolution_and_not`).
- Uniqueness of Mañé's critical value across any two backward weak KAM solutions with uniformly
  bounded difference (`Dynamics.IsBackwardWeakKAM.eq_of_abs_sub_le`).

## Main declarations

- `Dynamics.IsBackwardWeakKAM.isHJViscositySubsolution`: backward weak KAM solutions are global
  viscosity subsolutions.
- `Dynamics.le_tonelliDualHamiltonian_of_calibrated_isLocalMin`,
  `Dynamics.le_tonelliDualHamiltonian_of_contDiff_calibrated_isLocalMin`: viscosity supersolution
  inequality at a piecewise-`C¹` or `C¹` calibrated curve.
- `Dynamics.isHJViscositySolution_iff_of_differentiableAt`,
  `Dynamics.isHJViscositySolution_iff_of_isOpen_differentiableOn`: equivalence of viscosity and
  classical solutions for differentiable functions.
- `Dynamics.IsBackwardWeakKAM.eq_of_abs_sub_le`: uniqueness of Mañé's critical value for
  bounded-difference weak KAM solutions.
- `Dynamics.isHJViscositySolution_inner`, `Dynamics.not_isHJViscositySolution_norm`,
  `Dynamics.exists_isHJViscositySolution_and_not`: kinetic positive and corner non-solution
  viscosity witnesses.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Weak KAM viscosity correspondence and uniqueness of Mañé's critical value -/

section WeakKAMViscosity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak KAM solutions are viscosity subsolutions.** Every backward weak KAM solution `(u, c)`
for a continuous, bounded-below Lagrangian `L` is a Crandall–Lions viscosity subsolution of
`tonelliDualHamiltonian L x (d_x u) = c` on `Set.univ`. -/
theorem IsBackwardWeakKAM.isHJViscositySubsolution {L : E × E → ℝ} {u : E → ℝ} {c : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (hKAM : IsBackwardWeakKAM L u c) :
    IsHJViscositySubsolution (tonelliDualHamiltonian L) Set.univ u c := by
  intro x₀ _ φ hφ hmax
  rw [tonelliDualHamiltonian_apply]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨v, rfl⟩
  set g : ℝ → ℝ := fun τ ↦ L (x₀ - τ • v, v)
  have hg_cont : Continuous g :=
    hL_cont.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
      continuous_const)
  have hI_deriv : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, g τ) (L (x₀, v)) 0 := by
    simpa [g] using (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hI_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, g τ) (𝓝[>] 0) (𝓝 (L (x₀, v))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hI_deriv).mono_left (nhdsGT_le_nhdsNE 0)
    simpa [smul_eq_mul] using h0
  have hφ_deriv : HasDerivAt (fun t : ℝ ↦ φ x₀ - φ (x₀ - t • v)) (fderiv ℝ φ x₀ v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ - t • v) (-v) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x₀
    have hφ' : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ - (0 : ℝ) • v) := by
      simpa only [zero_smul, sub_zero] using hφ.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x₀ - t • v)) (fderiv ℝ φ x₀ (-v)) 0 :=
      hφ'.comp_hasDerivAt 0 hline
    simpa only [map_neg, neg_neg] using hcomp.const_sub (φ x₀)
  have hφ_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ x₀ - φ (x₀ - t • v)))
      (𝓝[>] 0) (𝓝 (fderiv ℝ φ x₀ v)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left (nhdsGT_le_nhdsNE 0)
    simpa [smul_eq_mul] using h0
  have htend_line : Tendsto (fun t : ℝ ↦ x₀ - t • v) (𝓝[>] 0) (𝓝 x₀) := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ - t • v) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (φ x₀ - φ (x₀ - t • v)) - t⁻¹ * (∫ τ in (0 : ℝ)..t, g τ) ≤ c := by
    filter_upwards [self_mem_nhdsWithin, htend_line.eventually hmax] with t ht hmax_t
    have ht_pos : 0 < t := ht
    set γ : ℝ → E := fun s ↦ x₀ + (s - t) • v
    have hγ_diff : ContDiff ℝ 1 γ :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 t :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hγ_diff.contDiffOn
    have hγ_end : γ t = x₀ := by simp [γ]
    have hγ_zero : γ 0 = x₀ - t • v := by
      simp [γ, sub_eq_add_neg, neg_smul]
    have hγ_deriv : ∀ s : ℝ, deriv γ s = v := fun s ↦ by
      have hd : HasDerivAt γ v s := by
        simpa only [γ, one_smul] using (((hasDerivAt_id' s).sub_const t).smul_const v).const_add x₀
      exact hd.deriv
    have hact_le : backwardLaxOleinik L t u x₀ ≤
        u (x₀ - t • v) + ∫ s in (0 : ℝ)..t, L (γ s, v) := by
      rw [backwardLaxOleinik_of_pos ht_pos]
      have hmem : u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) ∈
          laxOleinikActionSet L u t x₀ := ⟨γ, hγ_pw, hγ_end, rfl⟩
      simpa only [hγ_zero, hγ_deriv] using
        csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hKAM.bddBelow ht_pos.le x₀) hmem
    have hint_eq : ∫ s in (0 : ℝ)..t, L (γ s, v) = ∫ τ in (0 : ℝ)..t, g τ := by
      have hrew : ∀ s : ℝ, L (γ s, v) = g (t - s) := fun s ↦ by
        congr 1
        ext1
        · dsimp only [γ, g]
          rw [sub_smul, sub_smul]
          abel
        · rfl
      simp_rw [hrew]
      rw [intervalIntegral.integral_comp_sub_left g t, sub_self, sub_zero]
    have hkam_t := hKAM.apply_add_mul_eq ht_pos.le x₀
    have hphi_u : φ x₀ - φ (x₀ - t • v) ≤ u x₀ - u (x₀ - t • v) := by
      linarith [show u (x₀ - t • v) - φ (x₀ - t • v) ≤ u x₀ - φ x₀ from hmax_t]
    have hcomb : (φ x₀ - φ (x₀ - t • v)) - ∫ τ in (0 : ℝ)..t, g τ ≤ c * t := by
      rw [hint_eq] at hact_le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht_pos.le)
    have htc : t⁻¹ * (c * t) = c := by field_simp [ht_pos.ne']
    linarith
  exact le_of_tendsto (hφ_slope.sub hI_slope) hev

/-- **Viscosity supersolution inequality at a calibrated curve.** Suppose `L` is continuous and
uniformly fiberwise convex, `γ : ℝ → E` satisfies `TauCeti.IsPiecewiseC1On γ (-t₀) 0` (`0 < t₀`)
and is differentiable at `0` with `γ 0 = x₀`, `γ` is calibrated for `(u, L, c)` on small backward
times (`∀ᶠ t in 𝓝[>] 0, u (γ (-t)) + (∫ s in (-t)..0, L (γ s, deriv γ s)) + c * t = u x₀`), and
`u - ψ` has a local minimum at `x₀` with `ψ` differentiable at `x₀`. Then
`c ≤ tonelliDualHamiltonian L x₀ (fderiv ℝ ψ x₀)`. -/
theorem le_tonelliDualHamiltonian_of_calibrated_isLocalMin {α₀ : ℝ} {L : E × E → ℝ} {u ψ : E → ℝ}
    {c : ℝ} {x₀ : E} {γ : ℝ → E} {t₀ : ℝ} (hL : IsUniformConvexLagrangian α₀ L)
    (hL_cont : Continuous L) (ht₀ : 0 < t₀) (hγpw : TauCeti.IsPiecewiseC1On γ (-t₀) 0)
    (hγdiff0 : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = x₀)
    (hcal : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (γ (-t)) + (∫ s in (-t)..(0 : ℝ), L (γ s, deriv γ s)) + c * t = u x₀)
    (hψ : DifferentiableAt ℝ ψ x₀) (hmin : IsLocalMin (fun x ↦ u x - ψ x) x₀) :
    c ≤ tonelliDualHamiltonian L x₀ (fderiv ℝ ψ x₀) := by
  obtain ⟨δ, hδ_pos, hc1⟩ : ∃ δ > 0, ContDiffOn ℝ 1 γ (Icc (-δ) 0) := by
    obtain ⟨p, hp_sub, hp_c1⟩ := hγpw.exists_breakpoints
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hp_sub
    by_cases hp : p.Nonempty
    · refine ⟨-p.max' hp, neg_pos.mpr (hp_sub (p.max'_mem hp)).2, ?_⟩
      rw [neg_neg]
      refine hp_c1 (p.max' hp) 0 ?_ (Set.disjoint_left.mpr fun x hxp hx ↦
        hx.1.not_ge (p.le_max' x (Finset.mem_coe.mp hxp)))
      rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (hp_sub (p.max'_mem hp)).1.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      exact ⟨t₀, ht₀, hp_c1 (-t₀) 0 (by rw [uIcc_of_le (by linarith)]) (by simp [hp])⟩
  have hneg_δ : -δ < 0 := neg_lt_zero.mpr hδ_pos
  set w : ℝ → E := derivWithin γ (Icc (-δ) 0)
  have hw_cont : ContinuousOn w (Icc (-δ) 0) :=
    hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hneg_δ) le_rfl
  have hw0 : w 0 = deriv γ 0 :=
    hγdiff0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hneg_δ 0 ⟨hneg_δ.le, le_rfl⟩)
  set cl : ℝ → ℝ := fun τ ↦ -(max 0 (min τ δ))
  have hcl_cont : Continuous cl :=
    continuous_neg.comp (continuous_const.max (continuous_id.min continuous_const))
  have hcl_mem : ∀ τ : ℝ, cl τ ∈ Icc (-δ) 0 := fun τ ↦
    ⟨neg_le_neg (max_le hδ_pos.le (min_le_right _ _)), neg_nonpos.mpr (le_max_left _ _)⟩
  set g : ℝ → ℝ := fun τ ↦ L (γ (cl τ), w (cl τ))
  have hg_cont : Continuous g := hL_cont.comp ((hc1.continuousOn.comp_continuous hcl_cont
    hcl_mem).prodMk (hw_cont.comp_continuous hcl_cont hcl_mem))
  have hI_deriv : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, g τ) (L (x₀, deriv γ 0)) 0 := by
    simpa [g, cl, min_eq_left hδ_pos.le, hγ0, hw0] using
      (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hI_slope :
      Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, g τ) (𝓝[>] 0) (𝓝 (L (x₀, deriv γ 0))) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hI_deriv).mono_left (nhdsGT_le_nhdsNE 0)
  have hψ_deriv : HasDerivAt (fun t : ℝ ↦ ψ x₀ - ψ (γ (-t))) (fderiv ℝ ψ x₀ (deriv γ 0)) 0 := by
    have hγ_at : HasDerivAt (fun t : ℝ ↦ γ (-t)) (-deriv γ 0) 0 := by
      simpa only [zero_sub] using HasDerivAt.comp_const_sub (0 : ℝ) (0 : ℝ)
        (by simpa only [sub_self] using hγdiff0.hasDerivAt)
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ x₀) (γ (-0)) := by
      simpa only [neg_zero, hγ0] using hψ.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (γ (-t))) (fderiv ℝ ψ x₀ (-deriv γ 0)) 0 :=
      hψ'.comp_hasDerivAt (f := fun t ↦ γ (-t)) 0 hγ_at
    simpa only [map_neg, neg_neg] using hcomp.const_sub (ψ x₀)
  have hψ_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ x₀ - ψ (γ (-t))))
      (𝓝[>] 0) (𝓝 (fderiv ℝ ψ x₀ (deriv γ 0))) := by
    simpa [smul_eq_mul, hγ0] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv).mono_left (nhdsGT_le_nhdsNE 0)
  have htend_γ : Tendsto (fun t : ℝ ↦ γ (-t)) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : ContinuousAt γ (-0) := by simpa only [neg_zero] using hγdiff0.continuousAt
    have hc' : ContinuousAt (fun t : ℝ ↦ γ (-t)) 0 := hc.comp continuous_neg.continuousAt
    simpa [hγ0] using hc'.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      c ≤ t⁻¹ * (ψ x₀ - ψ (γ (-t))) - t⁻¹ * (∫ τ in (0 : ℝ)..t, g τ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hcal, htend_γ.eventually hmin] with t ht hcal_t hmin_t
    have hint_eq : ∫ s in (-t)..(0 : ℝ), L (γ s, deriv γ s) = ∫ τ in (0 : ℝ)..t, g τ := by
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
        (fun s ↦ L (γ s, deriv γ s))
      rw [neg_zero] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1.le] at hτ
      have hcl_eq : cl τ = -τ := by simp [cl, min_eq_left (hτ.2.trans ht.2.le), max_eq_right hτ.1]
      have hw_eq : w (-τ) = deriv γ (-τ) := hτ.1.eq_or_lt.elim (fun h0 ↦ by simp [← h0, hw0])
        fun hpos ↦ derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hτ.2, ht.2]) (by linarith))
      simp only [g, hcl_eq, hw_eq]
    have hcomb : c * t ≤ (ψ x₀ - ψ (γ (-t))) - ∫ τ in (0 : ℝ)..t, g τ := by
      linarith [hcal_t, hint_eq, show u x₀ - ψ x₀ ≤ u (γ (-t)) - ψ (γ (-t)) from hmin_t]
    have htc : t⁻¹ * (c * t) = c := by field_simp [ht.1.ne']
    linarith [mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht.1.le)]
  linarith [ge_of_tendsto (hψ_slope.sub hI_slope) hev,
    hL.apply_le_add_tonelliDualHamiltonian x₀ (fderiv ℝ ψ x₀) (deriv γ 0)]

/-- **Global `C¹` specialization of the calibrated supersolution inequality.** -/
theorem le_tonelliDualHamiltonian_of_contDiff_calibrated_isLocalMin {α₀ : ℝ} {L : E × E → ℝ}
    {u ψ : E → ℝ} {c : ℝ} {x₀ : E} {γ : ℝ → E} (hL : IsUniformConvexLagrangian α₀ L)
    (hL_cont : Continuous L) (hγdiff : ContDiff ℝ 1 γ) (hγ0 : γ 0 = x₀)
    (hcal : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (γ (-t)) + (∫ s in (-t)..(0 : ℝ), L (γ s, deriv γ s)) + c * t = u x₀)
    (hψ : DifferentiableAt ℝ ψ x₀) (hmin : IsLocalMin (fun x ↦ u x - ψ x) x₀) :
    c ≤ tonelliDualHamiltonian L x₀ (fderiv ℝ ψ x₀) :=
  le_tonelliDualHamiltonian_of_calibrated_isLocalMin hL hL_cont one_pos
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hγdiff.contDiffOn)
    (hγdiff.differentiable one_ne_zero 0) hγ0 hcal hψ hmin

/-- **Classical equivalence for pointwise differentiable functions.** If `u : E → ℝ` is
differentiable at every point of `Ω : Set E`, then `u` is a viscosity solution of `H (x, d_x u) = c`
on `Ω` if and only if `H x (fderiv ℝ u x) = c` for all `x ∈ Ω`. -/
theorem isHJViscositySolution_iff_of_differentiableAt {H : E → StrongDual ℝ E → ℝ} {Ω : Set E}
    {u : E → ℝ} {c : ℝ} (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    IsHJViscositySolution H Ω u c ↔ ∀ x ∈ Ω, H x (fderiv ℝ u x) = c := by
  constructor
  · intro hvisc x hx
    have hmax : IsLocalMax (fun y ↦ u y - u y) x :=
      Eventually.of_forall fun y ↦ by simp
    have hmin : IsLocalMin (fun y ↦ u y - u y) x :=
      Eventually.of_forall fun y ↦ by simp
    exact le_antisymm (hvisc.1 x hx u (hu x hx) hmax) (hvisc.2 x hx u (hu x hx) hmin)
  · intro hclass
    refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_, fun x₀ hx₀ ψ hψ hmin ↦ ?_⟩
    · have hzero := hmax.hasFDerivAt_eq_zero ((hu x₀ hx₀).hasFDerivAt.sub hφ.hasFDerivAt)
      rw [← sub_eq_zero.mp hzero, hclass x₀ hx₀]
    · have hzero := hmin.hasFDerivAt_eq_zero ((hu x₀ hx₀).hasFDerivAt.sub hψ.hasFDerivAt)
      rw [← sub_eq_zero.mp hzero, hclass x₀ hx₀]

/-- **Classical equivalence on open sets.** On an open set `Ω : Set E`, a `DifferentiableOn ℝ u Ω`
function is a Crandall–Lions viscosity solution of `H (x, d_x u) = c` on `Ω` if and only if it
solves `H x (fderiv ℝ u x) = c` classically on `Ω`. -/
theorem isHJViscositySolution_iff_of_isOpen_differentiableOn {H : E → StrongDual ℝ E → ℝ}
    {Ω : Set E} {u : E → ℝ} {c : ℝ} (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω) :
    IsHJViscositySolution H Ω u c ↔ ∀ x ∈ Ω, H x (fderiv ℝ u x) = c :=
  isHJViscositySolution_iff_of_differentiableAt fun x hx ↦
    (hu x hx).differentiableAt (hΩ.mem_nhds hx)

/-- **Uniqueness of Mañé's critical value.** If `(u₁, c₁)` and `(u₂, c₂)` are backward weak KAM
solutions for a continuous, bounded-below Lagrangian `L` whose difference `u₁ - u₂` is uniformly
bounded on `E`, then `c₁ = c₂`. -/
theorem IsBackwardWeakKAM.eq_of_abs_sub_le {L : E × E → ℝ} {u₁ u₂ : E → ℝ} {c₁ c₂ : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (h₁ : IsBackwardWeakKAM L u₁ c₁) (h₂ : IsBackwardWeakKAM L u₂ c₂)
    (hB : ∃ B : ℝ, ∀ x : E, |u₁ x - u₂ x| ≤ B) :
    c₁ = c₂ := by
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  by_contra hne
  have hpos : 0 < |c₂ - c₁| := abs_sub_pos.mpr (Ne.symm hne)
  set t : ℝ := (2 * B + 1) / |c₂ - c₁|
  have ht0 : 0 ≤ t := by positivity
  have hlip := abs_backwardLaxOleinik_sub_le hL_cont hL_bdd h₁.bddBelow hB (t := t) 0
  rw [h₁.backwardLaxOleinik_eq ht0 0, h₂.backwardLaxOleinik_eq ht0 0] at hlip
  have htri : |(c₂ - c₁) * t| ≤ |u₁ 0 - c₁ * t - (u₂ 0 - c₂ * t)| + |u₁ 0 - u₂ 0| := by
    have heq : (c₂ - c₁) * t = (u₁ 0 - c₁ * t - (u₂ 0 - c₂ * t)) - (u₁ 0 - u₂ 0) := by ring
    rw [heq]
    exact abs_sub _ _
  have habs_mul : |(c₂ - c₁) * t| = 2 * B + 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    dsimp only [t]
    field_simp [hpos.ne']
  have h0 := hB 0
  linarith

end WeakKAMViscosity

section ViscosityInnerWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the kinetic Lagrangian `L (q, v) = (1 / 2) ‖v‖²` on a real inner product space, every
linear potential `x ↦ ⟪v₀, x⟫` is a global viscosity solution at critical value `(1 / 2) ‖v₀‖²`. -/
theorem isHJViscositySolution_inner (v₀ : E) :
    IsHJViscositySolution
      (tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2))
      Set.univ (fun x : E ↦ ⟪v₀, x⟫) ((1 / 2 : ℝ) * ‖v₀‖ ^ 2) := by
  have hdiff : ∀ x ∈ (Set.univ : Set E), DifferentiableAt ℝ (fun y : E ↦ ⟪v₀, y⟫) x :=
    fun x _ ↦ (innerSL ℝ v₀).differentiableAt
  rw [isHJViscositySolution_iff_of_differentiableAt hdiff]
  intro x _
  have hfd_u : fderiv ℝ (fun y : E ↦ ⟪v₀, y⟫) x = innerSL ℝ v₀ :=
    (innerSL ℝ v₀).hasFDerivAt.fderiv
  have hfd_L : fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) v₀ = innerSL ℝ v₀ := by
    rw [((hasStrictFDerivAt_norm_sq v₀).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hfd_u, ← hfd_L, isUniformConvexLagrangian_half_norm_sq.tonelliDualHamiltonian_fderiv_eq]
  rw [lagrangianEnergy_apply, hfd_L, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- **Corner non-solution witness.** On any nontrivial real inner product space, the norm function
`x ↦ ‖x‖` fails to be a global viscosity solution of the kinetic eikonal equation
`tonelliDualHamiltonian (fun x ↦ (1 / 2) ‖x.2‖²) x (d_x u) = c` for every `c : ℝ` (supersolution
testing at `0` forces `c ≤ 0`, while differentiability away from `0` forces `c ≤ 1 / 2` and
`1 / 2 ≤ c`). -/
theorem not_isHJViscositySolution_norm [Nontrivial E] (c : ℝ) :
    ¬ IsHJViscositySolution
      (tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2))
      Set.univ (fun x : E ↦ ‖x‖) c := by
  intro hvisc
  have hc_nonpos : c ≤ 0 := by
    have hmin : IsLocalMin (fun x : E ↦ ‖x‖ - (0 : ℝ)) 0 :=
      Eventually.of_forall fun x ↦ by simp
    have hsup := hvisc.supersolution 0 (mem_univ 0) (fun _ ↦ 0) (differentiableAt_const 0) hmin
    have hf0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) 0 = 0 := (hasFDerivAt_const (0 : ℝ) (0 : E)).fderiv
    rw [hf0] at hsup
    have hH0 : tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2) 0 0 = 0 := by
      have hfd0 : fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) 0 = 0 := by
        rw [((hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
        ext u
        simp
      rw [← hfd0, isUniformConvexLagrangian_half_norm_sq.tonelliDualHamiltonian_fderiv_eq]
      simp [lagrangianEnergy_apply]
    linarith
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hdiff_v₀ : DifferentiableAt ℝ (fun x : E ↦ ‖x‖) v₀ :=
    (contDiffAt_norm ℝ hv₀).differentiableAt one_ne_zero
  have hfd_norm : fderiv ℝ (fun x : E ↦ ‖x‖) v₀ =
      fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (‖v₀‖⁻¹ • v₀) := by
    have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ v₀) v₀ :=
      (hasStrictFDerivAt_norm_sq v₀).hasFDerivAt
    have hnorm_fd : HasFDerivAt (fun x : E ↦ ‖x‖)
        ((1 / (2 * ‖v₀‖)) • (2 • innerSL ℝ v₀)) v₀ := by
      have hcomp :=
        (Real.hasStrictDerivAt_sqrt (pow_pos hnorm_pos 2).ne').hasDerivAt.comp_hasFDerivAt v₀ hsq
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hcomp
    rw [hnorm_fd.fderiv,
      ((hasStrictFDerivAt_norm_sq (‖v₀‖⁻¹ • v₀)).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    ext u
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    field_simp [hnorm_pos.ne']
  have hmax : IsLocalMax (fun x : E ↦ ‖x‖ - ‖x‖) v₀ :=
    Eventually.of_forall fun _ ↦ by simp
  have hc_ge : tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2)
      v₀ (fderiv ℝ (fun x : E ↦ ‖x‖) v₀) ≤ c :=
    hvisc.subsolution v₀ (mem_univ v₀) _ hdiff_v₀ hmax
  have hH_val : tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2)
      v₀ (fderiv ℝ (fun x : E ↦ ‖x‖) v₀) = 1 / 2 := by
    rw [hfd_norm, isUniformConvexLagrangian_half_norm_sq.tonelliDualHamiltonian_fderiv_eq]
    rw [lagrangianEnergy_apply,
      ((hasStrictFDerivAt_norm_sq (‖v₀‖⁻¹ • v₀)).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      smul_eq_mul]
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    field_simp [hnorm_pos.ne']
    ring
  linarith

/-- On any nontrivial real inner product space, there exist both a global viscosity solution with
strictly positive critical value and a continuous function admitting no global viscosity critical
value. -/
theorem exists_isHJViscositySolution_and_not [Nontrivial E] :
    ∃ (u₁ u₂ : E → ℝ) (c₁ : ℝ), 0 < c₁ ∧
      IsHJViscositySolution
        (tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2)) Set.univ u₁ c₁ ∧
      ∀ c : ℝ, ¬ IsHJViscositySolution
        (tonelliDualHamiltonian (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2)) Set.univ u₂ c := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hpos : 0 < (1 / 2 : ℝ) * ‖v₀‖ ^ 2 := by
    have hn : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    positivity
  exact ⟨fun x ↦ ⟪v₀, x⟫, fun x ↦ ‖x‖, (1 / 2 : ℝ) * ‖v₀‖ ^ 2, hpos,
    isHJViscositySolution_inner v₀, not_isHJViscositySolution_norm⟩

end ViscosityInnerWitnesses

end Dynamics
