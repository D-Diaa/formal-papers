/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicElliptic.Basic

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Periodic

/-!
# Existence of Periodic Principal Eigenpairs and Adjoint Invariance

Building on `PaperLib.Analysis.PDE.PeriodicElliptic.Basic`, this module proves existence of
$T$-periodic positive principal eigenpairs of $L_{a,b,c} u = a u'' + b u' + c u$ via Floquet
resolvent inversion, Arzelà–Ascoli compactness, strong positivity, and Amann's Krein–Rutman
theorem, defines the canonical eigenvalue/eigenfunction pair, and establishes quantitative stability
and formal-adjoint invariance:

1. **Resolvent compactness and principal eigenpair existence**:
   `PeriodicElliptic.exists_isPeriodicEllipticEigenpair`, `PeriodicElliptic.periodicEigenvalue`,
   `PeriodicElliptic.periodicEigenfunction`.
2. **Comparison, Lipschitz stability, rescaling, and reflection**:
   `PeriodicElliptic.periodicEigenvalue_add_const`,
   `PeriodicElliptic.periodicEigenvalue_mono_potential`,
   `PeriodicElliptic.periodicEigenvalue_strict_mono_potential`,
   `PeriodicElliptic.abs_periodicEigenvalue_sub_le`,
   `PeriodicElliptic.periodicEigenvalue_rescale`,
   `PeriodicElliptic.periodicEigenvalue_reflect`.
3. **Formal adjoint invariance**:
   `PeriodicElliptic.periodicEigenvalue_adjoint_eq`.

## Main declarations

* `PeriodicElliptic.exists_isPeriodicEllipticEigenpair`
* `PeriodicElliptic.periodicEigenvalue`, `PeriodicElliptic.periodicEigenfunction`,
  `PeriodicElliptic.isPeriodicEllipticEigenpair_periodicEigenvalue`,
  `PeriodicElliptic.periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.periodicEigenfunction_eq_of_isPeriodicEllipticEigenpair`.
* `PeriodicElliptic.periodicEigenvalue_const`, `PeriodicElliptic.periodicEigenvalue_add_const`,
  `PeriodicElliptic.periodicEigenvalue_mono_potential`,
  `PeriodicElliptic.periodicEigenvalue_strict_mono_potential`,
  `PeriodicElliptic.periodicEigenvalue_le_of_le`, `PeriodicElliptic.le_periodicEigenvalue_of_le`,
  `PeriodicElliptic.abs_periodicEigenvalue_sub_le`,
  `PeriodicElliptic.periodicEigenvalue_rescale`, `PeriodicElliptic.periodicEigenvalue_reflect`.
* `PeriodicElliptic.periodicEigenvalue_adjoint_eq`.
-/

public section

noncomputable section

namespace PeriodicElliptic

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### 1. Existence of Periodic Principal Eigenpairs via Floquet Resolvent and Krein–Rutman -/

section Existence

private lemma continuous_mat_of_coeffs {a b c₀ : ℝ → ℝ} (ha_cont : Continuous a)
    (hb_cont : Continuous b) (hc₀_cont : Continuous c₀) (ha : ∀ x, 0 < a x) :
    let e1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let e2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let K1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((1 : ℝ), (0 : ℝ))
    let K2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((0 : ℝ), (1 : ℝ))
    let K3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e1.smulRight ((0 : ℝ), (1 : ℝ))
    Continuous fun t ↦ K1 + (-(b t / a t)) • K2 + (-(c₀ t / a t)) • K3 := by
  intro e1 e2 K1 K2 K3
  have hbdiv : Continuous fun t ↦ -(b t / a t) :=
    (hb_cont.div ha_cont fun t ↦ (ha t).ne').neg
  have hcdiv : Continuous fun t ↦ -(c₀ t / a t) :=
    (hc₀_cont.div ha_cont fun t ↦ (ha t).ne').neg
  exact (continuous_const.add (hbdiv.smul continuous_const)).add (hcdiv.smul continuous_const)

private lemma solves_of_twisted_system {T : ℝ} {a b c₀ f : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc₀_cont : Continuous c₀)
    (hf_cont : Continuous f) (ha : ∀ x, 0 < a x)
    (w : ℝ → ℝ × ℝ) (hw_per : Function.Periodic w T)
    (hw_deriv : ∀ t, HasDerivAt w
      ((w t).2, -(b t / a t) * (w t).2 - (c₀ t / a t) * (w t).1 - f t / a t) t) :
    let u : ℝ → ℝ := fun t ↦ (w t).1
    ContDiff ℝ 2 u ∧ Function.Periodic u T ∧ (∀ t, deriv u t = (w t).2) ∧
      ∀ t, periodicEllipticOp a b c₀ u t = -f t := by
  intro u
  let v : ℝ → ℝ := fun t ↦ (w t).2
  have hu_deriv : ∀ t, HasDerivAt u (v t) t := fun t ↦ by
    simpa only [u, v, Function.comp_def, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
  have hv_deriv : ∀ t,
      HasDerivAt v (-(b t / a t) * v t - (c₀ t / a t) * u t - f t / a t) t := fun t ↦ by
    simpa only [u, v, Function.comp_def, ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu_deriv t).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.2 fun t ↦ (hv_deriv t).continuousAt
  have hdv_cont : Continuous (deriv v) := by
    have hdv_eq : deriv v = fun t ↦ -(b t / a t) * v t - (c₀ t / a t) * u t - f t / a t :=
      funext fun t ↦ (hv_deriv t).deriv
    rw [hdv_eq]
    exact (((hb_cont.div ha_cont fun t ↦ (ha t).ne').neg.mul hv_cont).sub
      ((hc₀_cont.div ha_cont fun t ↦ (ha t).ne').mul hu_cont)).sub
      (hf_cont.div ha_cont fun t ↦ (ha t).ne')
  have hv_cd1 : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hv_deriv t).differentiableAt, hdv_cont⟩
  have hdu_eq : deriv u = v := funext fun t ↦ (hu_deriv t).deriv
  have hu_cd2 : ContDiff ℝ 2 u := by
    have hu_cd : ContDiff ℝ ((1 : ℕ∞) + 1) u := by
      refine contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hu_deriv t).differentiableAt, by simp, ?_⟩
      rw [hdu_eq]
      exact_mod_cast hv_cd1
    exact_mod_cast hu_cd
  have hu_per : Function.Periodic u T := fun t ↦ by dsimp only [u]; rw [hw_per t]
  refine ⟨hu_cd2, hu_per, fun t ↦ (hu_deriv t).deriv, fun t ↦ ?_⟩
  rw [periodicEllipticOp_apply, hdu_eq, (hv_deriv t).deriv]
  have ha0 : a t ≠ 0 := (ha t).ne'
  field_simp [ha0]
  ring

private lemma mat_apply_add_rhs {a b c₀ f : ℝ → ℝ} (t : ℝ) (p : ℝ × ℝ) :
    let e1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let e2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let K1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((1 : ℝ), (0 : ℝ))
    let K2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((0 : ℝ), (1 : ℝ))
    let K3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e1.smulRight ((0 : ℝ), (1 : ℝ))
    (K1 + (-(b t / a t)) • K2 + (-(c₀ t / a t)) • K3) p + ((0 : ℝ), -f t / a t) =
      (p.2, -(b t / a t) * p.2 - (c₀ t / a t) * p.1 - f t / a t) := by
  ext
  · simp
  · simp; ring

/-- **Existence of a `T`-periodic principal eigenpair** (`T > 0`, `a, b, c` continuous and
`T`-periodic with `a > 0`): there exist `k : ℝ` and `φ : ℝ → ℝ` satisfying
`IsPeriodicEllipticEigenpair T a b c k φ`. -/
theorem exists_isPeriodicEllipticEigenpair {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) :
    ∃ k : ℝ, ∃ φ : ℝ → ℝ, IsPeriodicEllipticEigenpair T a b c k φ := by
  have hT_fact : Fact (0 < T) := ⟨hT⟩
  obtain ⟨xc, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    hc_cont.continuousOn
  have hc_bdd : ∀ x, c x ≤ c xc := fun x ↦ by
    let m : ℤ := ⌊x / T⌋
    let z : ℝ := x - (m : ℝ) * T
    have hz : z ∈ Icc 0 T := by
      have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
      have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have hx_eq : c x = c z := by
      have hs := hc_per.int_mul m z
      rwa [show z + (m : ℝ) * T = x by ring] at hs
    rw [hx_eq]; exact hc_max hz
  let M : ℝ := max (c xc) 0 + 1
  let c₀ : ℝ → ℝ := fun x ↦ c x - M
  have hc₀_cont : Continuous c₀ := hc_cont.sub continuous_const
  have hc₀_per : Function.Periodic c₀ T := fun x ↦ by simp [c₀, hc_per x]
  have hc₀ : ∀ x, c₀ x < 0 := fun x ↦ by
    have h1 := hc_bdd x
    have h2 : c xc ≤ max (c xc) 0 := le_max_left _ _
    dsimp only [c₀, M]
    linarith
  obtain ⟨xa, _, ha_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le)
    ha_cont.continuousOn
  let aMin : ℝ := a xa
  have haMin_pos : 0 < aMin := ha xa
  have ha_ge_aMin : ∀ x, aMin ≤ a x := fun x ↦ by
    let m : ℤ := ⌊x / T⌋
    let z : ℝ := x - (m : ℝ) * T
    have hz : z ∈ Icc 0 T := by
      have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
      have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have hx_eq : a x = a z := by
      have hs := ha_per.int_mul m z
      rwa [show z + (m : ℝ) * T = x by ring] at hs
    rw [hx_eq]; exact ha_min hz
  let e1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e2 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let K1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((1 : ℝ), (0 : ℝ))
  let K2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e2.smulRight ((0 : ℝ), (1 : ℝ))
  let K3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e1.smulRight ((0 : ℝ), (1 : ℝ))
  let mat : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun t ↦ K1 + (-(b t / a t)) • K2 + (-(c₀ t / a t)) • K3
  have hmat_cont : Continuous mat := continuous_mat_of_coeffs ha_cont hb_cont hc₀_cont ha
  have hmat_per : Function.Periodic mat T := fun t ↦ by
    apply ContinuousLinearMap.ext
    intro p
    simp [mat, K1, K2, K3, e1, e2, ha_per t, hb_per t, hc₀_per t]
  let L_ode := TauCeti.twistedLinearOperator hmat_cont hmat_per 1
  have hker : LinearMap.ker L_ode = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hw_ode := (TauCeti.mem_ker_twistedLinearOperator_iff hmat_cont hmat_per w).mp hw
    have hw_per : Function.Periodic (w : ℝ → ℝ × ℝ) T := fun t ↦ by
      simpa using (TauCeti.mem_twistedContDiff.mp w.2).2 t
    have hw_deriv : ∀ t, HasDerivAt (w : ℝ → ℝ × ℝ)
        (((w : ℝ → ℝ × ℝ) t).2, -(b t / a t) * ((w : ℝ → ℝ × ℝ) t).2 -
          (c₀ t / a t) * ((w : ℝ → ℝ × ℝ) t).1 - (0 : ℝ) / a t) t := fun t ↦ by
      have h0 := hw_ode t
      have hm' : mat t ((w : ℝ → ℝ × ℝ) t) =
          (((w : ℝ → ℝ × ℝ) t).2, -(b t / a t) * ((w : ℝ → ℝ × ℝ) t).2 -
            (c₀ t / a t) * ((w : ℝ → ℝ × ℝ) t).1) := by
        ext
        · simp [mat, K1, K2, K3, e1, e2]
        · simp [mat, K1, K2, K3, e1, e2]; ring
      simp only [zero_div, sub_zero]
      rwa [hm'] at h0
    obtain ⟨hu_cd, hu_per, hdu, hLu⟩ := solves_of_twisted_system ha_cont hb_cont hc₀_cont
      continuous_const ha (w : ℝ → ℝ × ℝ) hw_per hw_deriv
    have hu_zero : (fun t ↦ ((w : ℝ → ℝ × ℝ) t).1) = 0 :=
      eq_zero_of_periodicEllipticOp_eq_zero hT hu_cd hu_per ha hc₀ fun t ↦ by
        simpa using hLu t
    ext t
    · simpa using congrFun hu_zero t
    · have h0 := hdu t
      rw [hu_zero] at h0
      change deriv (fun _ : ℝ ↦ (0 : ℝ)) t = ((w : ℝ → ℝ × ℝ) t).2 at h0
      rw [deriv_const] at h0
      simpa using h0.symm
  have hdet : LinearMap.det ((1 : ℝ) • 1 -
      (↑(TauCeti.dysonSeriesLeft mat T) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) ≠ 0 :=
    (TauCeti.ker_twistedLinearOperator_eq_bot_iff_det_ne_zero hmat_cont hmat_per).mp hker
  have hbij : Function.Bijective L_ode :=
    (TauCeti.bijective_twistedLinearOperator_iff_det_ne_zero hmat_cont hmat_per hT one_ne_zero).mpr
      hdet
  have hunit : IsUnit ((1 : ℝ) • 1 - TauCeti.dysonSeriesLeft mat T) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hbij_lm :=
      (TauCeti.bijective_twistedLinearOperator_iff hmat_cont hmat_per hT one_ne_zero).mp hbij
    exact hbij_lm
  obtain ⟨C₀, hC₀_nonneg, hC₀_est⟩ :=
    TauCeti.exists_forall_norm_le_mul_integral_norm hmat_cont hT.le hunit
  let L_equiv : TauCeti.twistedContDiff (ℝ × ℝ) T 1 ≃ₗ[ℝ]
      TauCeti.twistedContinuous (ℝ × ℝ) T 1 := LinearEquiv.ofBijective L_ode hbij
  let liftCirc : ℝ → AddCircle T := fun t ↦ (t : AddCircle T)
  have hlift_cont : Continuous liftCirc := AddCircle.continuous_mk' T
  have hlift_per : ∀ t, liftCirc (t + T) = liftCirc t := fun t ↦ by
    simp [liftCirc]
  let gMap : C(AddCircle T, ℝ) →ₗ[ℝ] TauCeti.twistedContinuous (ℝ × ℝ) T 1 :=
    { toFun := fun f ↦
        ⟨fun t ↦ (0, -f (liftCirc t) / a t),
          TauCeti.mem_twistedContinuous.mpr
            ⟨continuous_const.prodMk
              ((f.continuous.comp hlift_cont).neg.div ha_cont fun t ↦ (ha t).ne'),
             fun t ↦ by simp [hlift_per t, ha_per t]⟩⟩
      map_add' := fun f g ↦ by
        ext t
        · simp
        · simp [add_div]; ring
      map_smul' := fun r f ↦ by
        ext t
        · simp
        · simp; ring }
  let solOf (f : C(AddCircle T, ℝ)) : TauCeti.twistedContDiff (ℝ × ℝ) T 1 :=
    L_equiv.symm (gMap f)
  have hsol_ode (f : C(AddCircle T, ℝ)) (t : ℝ) :
      HasDerivAt (solOf f : ℝ → ℝ × ℝ)
        (mat t ((solOf f : ℝ → ℝ × ℝ) t) + (gMap f : ℝ → ℝ × ℝ) t) t := by
    have heq : L_ode (solOf f) = gMap f := L_equiv.apply_symm_apply (gMap f)
    exact (TauCeti.twistedLinearOperator_eq_iff hmat_cont hmat_per (solOf f) (gMap f)).mp heq t
  have hsol_per (f : C(AddCircle T, ℝ)) : Function.Periodic (solOf f : ℝ → ℝ × ℝ) T := fun t ↦ by
    simpa using (TauCeti.mem_twistedContDiff.mp (solOf f).2).2 t
  have hsol_pde (f : C(AddCircle T, ℝ)) :
      let u : ℝ → ℝ := fun t ↦ ((solOf f : ℝ → ℝ × ℝ) t).1
      ContDiff ℝ 2 u ∧ Function.Periodic u T ∧ (∀ t, deriv u t = ((solOf f : ℝ → ℝ × ℝ) t).2) ∧
        ∀ t, periodicEllipticOp a b c₀ u t = -f (liftCirc t) := by
    refine solves_of_twisted_system ha_cont hb_cont hc₀_cont
      (f.continuous.comp hlift_cont) ha (solOf f : ℝ → ℝ × ℝ) (hsol_per f) fun t ↦ ?_
    have h0 := hsol_ode f t
    have hm := mat_apply_add_rhs (a := a) (b := b) (c₀ := c₀) (f := fun s ↦ f (liftCirc s)) t
      ((solOf f : ℝ → ℝ × ℝ) t)
    change mat t ((solOf f : ℝ → ℝ × ℝ) t) + (0, -f (liftCirc t) / a t) = _ at hm
    change HasDerivAt (solOf f : ℝ → ℝ × ℝ)
      (mat t ((solOf f : ℝ → ℝ × ℝ) t) + (0, -f (liftCirc t) / a t)) t at h0
    rwa [hm] at h0
  let C_res : ℝ := C₀ * (T / aMin)
  have hC_res_nonneg : 0 ≤ C_res := by positivity
  have hsol_bound (f : C(AddCircle T, ℝ)) (t : ℝ) :
      ‖(solOf f : ℝ → ℝ × ℝ) t‖ ≤ C_res * ‖f‖ := by
    have hT_eq : (solOf f : ℝ → ℝ × ℝ) T = (1 : ℝ) • (solOf f : ℝ → ℝ × ℝ) 0 := by
      simpa using (TauCeti.mem_twistedContDiff.mp (solOf f).2).2 0
    have hg_cont : Continuous (gMap f : ℝ → ℝ × ℝ) :=
      (TauCeti.mem_twistedContinuous.mp (gMap f).2).1
    have hIcc : ∀ s ∈ Icc 0 T, ‖(solOf f : ℝ → ℝ × ℝ) s‖ ≤ C₀ * ∫ r in (0 : ℝ)..T,
        ‖(gMap f : ℝ → ℝ × ℝ) r‖ :=
      fun s hs ↦ hC₀_est hg_cont (hsol_ode f) hT_eq s hs
    have hint_le : ∫ r in (0 : ℝ)..T, ‖(gMap f : ℝ → ℝ × ℝ) r‖ ≤ (T / aMin) * ‖f‖ := by
      have hg_pt : ∀ r : ℝ, ‖(gMap f : ℝ → ℝ × ℝ) r‖ ≤ ‖f‖ / aMin := fun r ↦ by
        have hnr : ‖(gMap f : ℝ → ℝ × ℝ) r‖ = |f (liftCirc r)| / a r := by
          change ‖((0 : ℝ), -f (liftCirc r) / a r)‖ = _
          rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, neg_div, abs_neg, abs_div,
            abs_of_pos (ha r), max_eq_right (div_nonneg (abs_nonneg _) (ha r).le)]
        rw [hnr]
        have hf_le : |f (liftCirc r)| ≤ ‖f‖ := by
          simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (liftCirc r)
        exact div_le_div₀ (norm_nonneg f) hf_le haMin_pos (ha_ge_aMin r)
      calc ∫ r in (0 : ℝ)..T, ‖(gMap f : ℝ → ℝ × ℝ) r‖
          ≤ ∫ _ in (0 : ℝ)..T, ‖f‖ / aMin :=
            intervalIntegral.integral_mono_on hT.le (hg_cont.norm.intervalIntegrable 0 T)
              intervalIntegrable_const fun r _ ↦ hg_pt r
        _ = (T / aMin) * ‖f‖ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    let m : ℤ := ⌊t / T⌋
    let z : ℝ := t - (m : ℝ) * T
    have hz : z ∈ Icc 0 T := by
      have h1 : (m : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : t / T < (m : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have ht_eq : (solOf f : ℝ → ℝ × ℝ) t = (solOf f : ℝ → ℝ × ℝ) z := by
      have hs := (hsol_per f).int_mul m z
      rwa [show z + (m : ℝ) * T = t by ring] at hs
    rw [ht_eq]
    calc ‖(solOf f : ℝ → ℝ × ℝ) z‖ ≤ C₀ * ∫ r in (0 : ℝ)..T, ‖(gMap f : ℝ → ℝ × ℝ) r‖ := hIcc z hz
      _ ≤ C₀ * ((T / aMin) * ‖f‖) := mul_le_mul_of_nonneg_left hint_le hC₀_nonneg
      _ = C_res * ‖f‖ := by dsimp only [C_res]; ring
  let Rfun (f : C(AddCircle T, ℝ)) : C(AddCircle T, ℝ) :=
    ⟨(hsol_pde f).2.1.lift, continuous_quot_lift _ (hsol_pde f).1.continuous⟩
  have hRfun_coe (f : C(AddCircle T, ℝ)) (t : ℝ) :
      Rfun f (liftCirc t) = ((solOf f : ℝ → ℝ × ℝ) t).1 := (hsol_pde f).2.1.lift_coe t
  let R_lin : C(AddCircle T, ℝ) →ₗ[ℝ] C(AddCircle T, ℝ) :=
    { toFun := Rfun
      map_add' := fun f g ↦ by
        ext p
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
        change Rfun (f + g) (liftCirc t) = Rfun f (liftCirc t) + Rfun g (liftCirc t)
        rw [hRfun_coe, hRfun_coe, hRfun_coe]
        change ((L_equiv.symm (gMap (f + g)) : ℝ → ℝ × ℝ) t).1 =
          ((L_equiv.symm (gMap f) : ℝ → ℝ × ℝ) t).1 + ((L_equiv.symm (gMap g) : ℝ → ℝ × ℝ) t).1
        rw [map_add, map_add]
        rfl
      map_smul' := fun r f ↦ by
        ext p
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
        change Rfun (r • f) (liftCirc t) = r • Rfun f (liftCirc t)
        rw [hRfun_coe, hRfun_coe]
        change ((L_equiv.symm (gMap (r • f)) : ℝ → ℝ × ℝ) t).1 =
          r * ((L_equiv.symm (gMap f) : ℝ → ℝ × ℝ) t).1
        rw [map_smul, map_smul]
        rfl }
  let R : C(AddCircle T, ℝ) →L[ℝ] C(AddCircle T, ℝ) :=
    LinearMap.mkContinuous R_lin C_res fun f ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg hC_res_nonneg (norm_nonneg f))]
      intro p
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
      change |Rfun f (liftCirc t)| ≤ C_res * ‖f‖
      rw [hRfun_coe f t]
      exact (le_max_left _ _).trans (hsol_bound f t)
  have hR_cpt : IsCompactOperator R := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall R.toLinearMap
      one_pos).2 ?_
    let iso : C(AddCircle T, ℝ) ≃ᵢ (AddCircle T →ᵇ ℝ) :=
      ContinuousMap.isometryEquivBoundedOfCompact (AddCircle T) ℝ
    let A : Set (AddCircle T →ᵇ ℝ) := iso '' (R '' closedBall 0 1)
    have hA_cpt : IsCompact (closure A) := by
      refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) C_res)
        (isCompact_closedBall 0 C_res) A ?_ ?_
      · rintro _ p ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        rw [mem_closedBall_zero_iff]
        have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
        have hRf : ‖R f‖ ≤ C_res * ‖f‖ := R.le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ hC_res_nonneg _) f
        exact ((R f).norm_coe_le_norm p).trans
          (hRf.trans (mul_le_of_le_one_right hC_res_nonneg hf1))
      · have hmod : Tendsto (fun t : ℝ ↦ C_res * t) (𝓝 0) (𝓝 0) := by
          simpa [mul_zero] using (continuous_const_mul C_res).tendsto 0
        refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ C_res * t) hmod _
          fun p₁ p₂ ↦ ?_
        rintro ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩
        have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ p₁
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ p₂
        let k : ℤ := round (T⁻¹ * (x - y))
        let y' : ℝ := y + (k : ℝ) * T
        have hy'_eq : (y' : AddCircle T) = (y : AddCircle T) := by
          simp [y']
        have hu_lip : ∀ a b : ℝ, |((solOf f : ℝ → ℝ × ℝ) a).1 -
            ((solOf f : ℝ → ℝ × ℝ) b).1| ≤ C_res * |a - b| := fun a b ↦ by
          have hd_le : ∀ s : ℝ, ‖deriv (fun z ↦ ((solOf f : ℝ → ℝ × ℝ) z).1) s‖ ≤ C_res :=
            fun s ↦ by
              rw [(hsol_pde f).2.2.1 s]
              calc ‖((solOf f : ℝ → ℝ × ℝ) s).2‖ ≤ ‖(solOf f : ℝ → ℝ × ℝ) s‖ := le_max_right _ _
                _ ≤ C_res * ‖f‖ := hsol_bound f s
                _ ≤ C_res := mul_le_of_le_one_right hC_res_nonneg hf1
          have hlip := lipschitzWith_of_nnNorm_deriv_le (C := ⟨C_res, hC_res_nonneg⟩)
            ((hsol_pde f).1.differentiable two_ne_zero) hd_le
          have hdm : dist ((solOf f : ℝ → ℝ × ℝ) a).1 ((solOf f : ℝ → ℝ × ℝ) b).1 ≤
              C_res * dist a b := hlip.dist_le_mul a b
          simpa [Real.dist_eq] using hdm
        have hdist_eq : |x - y'| = dist (x : AddCircle T) (y : AddCircle T) := by
          rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
          simp [y', k]; ring_nf
        change dist (Rfun f (liftCirc x)) (Rfun f (liftCirc y)) ≤
          C_res * dist (x : AddCircle T) (y : AddCircle T)
        rw [show liftCirc y = liftCirc y' from hy'_eq.symm, hRfun_coe f x, hRfun_coe f y',
          Real.dist_eq, ← hdist_eq]
        exact hu_lip x y'
    have hcomp_img : IsCompact (iso.symm '' closure A) := hA_cpt.image iso.symm.continuous
    refine IsCompact.of_isClosed_subset hcomp_img isClosed_closure
      (closure_minimal ?_ hcomp_img.isClosed)
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨iso (R f), subset_closure ⟨R f, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
    exact iso.left_inv (R f)
  let K : Set (C(AddCircle T, ℝ)) := {f | ∀ p, 0 ≤ f p}
  have hK : IsSolidCone K := nonnegCone_continuousMap_isSolidCone (AddCircle T)
  have hsp : IsStronglyPositiveOp K R := by
    intro f hfK hf0
    have hex_pos : ∃ x₀, 0 < f (liftCirc x₀) := by
      by_contra! hall
      apply hf0
      ext p
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
      exact le_antisymm (hall t) (hfK (t : AddCircle T))
    obtain ⟨x₀, hx₀⟩ := hex_pos
    have hu_le : ∀ t, periodicEllipticOp a b c₀ (fun s ↦ ((solOf f : ℝ → ℝ × ℝ) s).1) t ≤ 0 :=
      fun t ↦ by
        rw [(hsol_pde f).2.2.2 t]
        linarith [hfK (liftCirc t)]
    have hu_nonneg : ∀ t, 0 ≤ ((solOf f : ℝ → ℝ × ℝ) t).1 :=
      fun t ↦ nonneg_of_periodicEllipticOp_le_zero hT (hsol_pde f).1 (hsol_pde f).2.1 ha hc₀ hu_le t
    have hu_ex : ∃ x₁, 0 < ((solOf f : ℝ → ℝ × ℝ) x₁).1 := by
      by_contra! hall
      have hu_z : (fun s ↦ ((solOf f : ℝ → ℝ × ℝ) s).1) = 0 :=
        funext fun s ↦ le_antisymm (hall s) (hu_nonneg s)
      have heq0 := (hsol_pde f).2.2.2 x₀
      rw [hu_z, periodicEllipticOp_zero_right] at heq0
      simp only [Pi.zero_apply] at heq0
      linarith
    have hu_pos : ∀ t, 0 < ((solOf f : ℝ → ℝ × ℝ) t).1 :=
      fun t ↦ strict_pos_of_periodicEllipticOp_le_zero hT ha_cont hb_cont hc₀_cont
        (hsol_pde f).1 (hsol_pde f).2.1 ha hc₀ hu_le hu_ex t
    have hRf_pos : ∀ p : AddCircle T, 0 < R f p := fun p ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
      change 0 < Rfun f (liftCirc t)
      rw [hRfun_coe f t]
      exact hu_pos t
    obtain ⟨pm, _, hpm_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (R f).continuous.continuousOn
    let δ : ℝ := R f pm
    have hδ : 0 < δ := hRf_pos pm
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun g hg p ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hg
    have hle : |g p - R f p| ≤ ‖g - R f‖ := by
      simpa [Real.norm_eq_abs] using (g - R f).norm_coe_le_norm p
    have hlt : |g p - R f p| < δ := hle.trans_lt hg
    have hmin : δ ≤ R f p := hpm_min (mem_univ p)
    linarith [(abs_lt.mp hlt).1]
  obtain ⟨hr, ⟨φc, hφc_int, hRφc, _, _⟩, _⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hK hR_cpt hsp
  let r : ℝ := gelfandRadius R
  change 0 < r at hr
  change R φc = r • φc at hRφc
  have hφc_pos : ∀ p, 0 < φc p := fun p ↦ by
    have hφc_K : φc ∈ K := interior_subset hφc_int
    have hφc_ne : φc ≠ 0 := fun h0 ↦ hK.1.zero_notMem_interior (h0 ▸ hφc_int)
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ p
    have hR_eq : R φc (t : AddCircle T) = r * φc (t : AddCircle T) := by
      have h := DFunLike.congr_fun hRφc (t : AddCircle T)
      simpa using h
    have hRf_pos : ∀ q : AddCircle T, 0 < R φc q := fun q ↦ by
      have hu_le : ∀ s, periodicEllipticOp a b c₀
          (fun y ↦ ((solOf φc : ℝ → ℝ × ℝ) y).1) s ≤ 0 := fun s ↦ by
        rw [(hsol_pde φc).2.2.2 s]
        linarith [hφc_K (liftCirc s)]
      have hu_nonneg : ∀ s, 0 ≤ ((solOf φc : ℝ → ℝ × ℝ) s).1 :=
        fun s ↦ nonneg_of_periodicEllipticOp_le_zero hT (hsol_pde φc).1 (hsol_pde φc).2.1
          ha hc₀ hu_le s
      have hex : ∃ s₀, 0 < ((solOf φc : ℝ → ℝ × ℝ) s₀).1 := by
        by_contra! hall
        have huz : (fun y ↦ ((solOf φc : ℝ → ℝ × ℝ) y).1) = 0 :=
          funext fun y ↦ le_antisymm (hall y) (hu_nonneg y)
        obtain ⟨q₀, hq₀⟩ : ∃ q₀, 0 < φc q₀ := by
          by_contra! hle
          apply hφc_ne
          ext q'
          exact le_antisymm (hle q') (hφc_K q')
        obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₀
        have heq0 := (hsol_pde φc).2.2.2 s₀
        rw [huz, periodicEllipticOp_zero_right] at heq0
        simp only [Pi.zero_apply] at heq0
        have hq₀' : 0 < φc (liftCirc s₀) := hq₀
        linarith
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      change 0 < Rfun φc (liftCirc s)
      rw [hRfun_coe φc s]
      exact strict_pos_of_periodicEllipticOp_le_zero hT ha_cont hb_cont hc₀_cont
        (hsol_pde φc).1 (hsol_pde φc).2.1 ha hc₀ hu_le hex s
    have hpos_r : 0 < r * φc (t : AddCircle T) := hR_eq ▸ hRf_pos (t : AddCircle T)
    exact pos_of_mul_pos_right hpos_r hr.le
  let φ : ℝ → ℝ := fun t ↦ φc (liftCirc t)
  have hφ_eq_u : ∀ t, φ t = r⁻¹ * ((solOf φc : ℝ → ℝ × ℝ) t).1 := fun t ↦ by
    have h := DFunLike.congr_fun hRφc (liftCirc t)
    have h1 : ((solOf φc : ℝ → ℝ × ℝ) t).1 = r * φ t := by
      rw [← hRfun_coe φc t]
      simpa [R, R_lin, φ] using h
    rw [h1, inv_mul_cancel_left₀ hr.ne']
  refine ⟨M - r⁻¹, φ, (isPeriodicEllipticEigenpair_iff T a b c (M - r⁻¹) φ).mpr
    ⟨hT, ?_, fun t ↦ by simp [φ, hlift_per t], fun t ↦ hφc_pos (liftCirc t), fun t ↦ ?_⟩⟩
  · have heq : φ = fun t ↦ r⁻¹ * ((solOf φc : ℝ → ℝ × ℝ) t).1 := funext hφ_eq_u
    rw [heq]
    exact contDiff_const.mul (hsol_pde φc).1
  · have heq : φ = fun t ↦ r⁻¹ * ((solOf φc : ℝ → ℝ × ℝ) t).1 := funext hφ_eq_u
    have hc_eq : c = fun x ↦ c₀ x + M := funext fun x ↦ by simp [c₀]
    rw [heq, periodicEllipticOp_const_mul, hc_eq]
    have hLp := (hsol_pde φc).2.2.2 t
    simp only [periodicEllipticOp_apply] at hLp ⊢
    have hmul : a t * deriv (deriv fun y ↦ ((solOf φc : ℝ → ℝ × ℝ) y).1) t +
        b t * deriv (fun y ↦ ((solOf φc : ℝ → ℝ × ℝ) y).1) t +
        c₀ t * ((solOf φc : ℝ → ℝ × ℝ) t).1 = -(r⁻¹ * ((solOf φc : ℝ → ℝ × ℝ) t).1) := by
      rw [← hφ_eq_u t]
      exact hLp
    linear_combination r⁻¹ * hmul

end Existence

/-! ### 2. Canonical Principal Eigenvalue and Normalized Eigenfunction -/

section CanonicalEigenpair

private def EigenCond (T : ℝ) (a b c : ℝ → ℝ) : Prop :=
  0 < T ∧ Continuous a ∧ Continuous b ∧ Continuous c ∧
    Function.Periodic a T ∧ Function.Periodic b T ∧ Function.Periodic c T ∧ ∀ x, 0 < a x

/-- Canonical `T`-periodic principal eigenvalue of `L_{a,b,c}` (returning `0` outside the
regular/elliptic/periodic domain). -/
def periodicEigenvalue (T : ℝ) (a b c : ℝ → ℝ) : ℝ := by
  classical
  exact if h : EigenCond T a b c then
    (exists_isPeriodicEllipticEigenpair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose
  else 0

/-- Canonical `T`-periodic positive principal eigenfunction of `L_{a,b,c}`, normalized by
`φ 0 = 1` (returning `fun _ ↦ 1` outside the regular/elliptic/periodic domain). -/
def periodicEigenfunction (T : ℝ) (a b c : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : EigenCond T a b c then
    let φ₀ := (exists_isPeriodicEllipticEigenpair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose_spec.choose
    fun x ↦ (φ₀ 0)⁻¹ * φ₀ x
  else fun _ ↦ 1

/-- Unconditional normalization `periodicEigenfunction T a b c 0 = 1`. -/
@[simp]
theorem periodicEigenfunction_zero (T : ℝ) (a b c : ℝ → ℝ) :
    periodicEigenfunction T a b c 0 = 1 := by
  classical
  by_cases h : EigenCond T a b c
  · rw [periodicEigenfunction, dite_eq_left_of_eq_true (eq_true h)]
    have hex := (exists_isPeriodicEllipticEigenpair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose_spec.choose_spec
    exact inv_mul_cancel₀ (hex.pos 0).ne'
  · rw [periodicEigenfunction, dite_eq_right_of_eq_false (eq_false h)]

/-- Under standard periodicity, continuity, and uniform ellipticity (`T > 0`, `a > 0`),
`(periodicEigenvalue T a b c, periodicEigenfunction T a b c)` is a `T`-periodic principal
eigenpair of `L_{a,b,c}`. -/
theorem isPeriodicEllipticEigenpair_periodicEigenvalue {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) :
    IsPeriodicEllipticEigenpair T a b c (periodicEigenvalue T a b c)
      (periodicEigenfunction T a b c) := by
  classical
  have h : EigenCond T a b c := ⟨hT, ha_cont, hb_cont, hc_cont, ha_per, hb_per, hc_per, ha⟩
  rw [periodicEigenvalue, periodicEigenfunction, dite_eq_left_of_eq_true (eq_true h),
    dite_eq_left_of_eq_true (eq_true h)]
  have hex := (exists_isPeriodicEllipticEigenpair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose_spec.choose_spec
  exact hex.const_mul (inv_pos.mpr (hex.pos 0))

/-- Any `T`-periodic principal eigenpair `(k, φ)` of `L_{a,b,c}` has
`k = periodicEigenvalue T a b c` under the standard coefficient hypotheses. -/
theorem periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair {T : ℝ} (hT : 0 < T)
    {a b c : ℝ → ℝ} (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x)
    {k : ℝ} {φ : ℝ → ℝ} (hφ : IsPeriodicEllipticEigenpair T a b c k φ) :
    k = periodicEigenvalue T a b c :=
  eq_of_isPeriodicEllipticEigenpair ha hφ
    (isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont ha_per hb_per hc_per
      ha)

/-- Any `T`-periodic principal eigenfunction `φ` of `L_{a,b,c}` satisfies
`φ x = φ 0 * periodicEigenfunction T a b c x`. -/
theorem periodicEigenfunction_eq_of_isPeriodicEllipticEigenpair {T : ℝ} (hT : 0 < T)
    {a b c : ℝ → ℝ} (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x)
    {k : ℝ} {φ : ℝ → ℝ} (hφ : IsPeriodicEllipticEigenpair T a b c k φ) (x : ℝ) :
    φ x = φ 0 * periodicEigenfunction T a b c x := by
  have heig := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont ha_per
    hb_per hc_per ha
  obtain ⟨_, C, _, hC⟩ := exists_pos_smul_eq_of_isPeriodicEllipticEigenpair ha_cont hb_cont hc_cont
    ha hc_per heig hφ
  have hC0 : C = φ 0 := by simpa [periodicEigenfunction_zero] using (hC 0).symm
  rw [hC x, hC0]

/-- For a constant zeroth-order coefficient `c₀`, `periodicEigenvalue T a b (fun _ ↦ c₀) = c₀`. -/
theorem periodicEigenvalue_const {T : ℝ} (hT : 0 < T) {a b : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (ha : ∀ x, 0 < a x) (c₀ : ℝ) :
    periodicEigenvalue T a b (fun _ ↦ c₀) = c₀ :=
  (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair hT ha_cont hb_cont continuous_const
    ha_per hb_per (fun _ ↦ rfl) ha (isPeriodicEllipticEigenpair_const hT a b c₀)).symm

/-- Shifting `c` by a constant `κ` shifts `periodicEigenvalue` by `κ`. -/
theorem periodicEigenvalue_add_const {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) (κ : ℝ) :
    periodicEigenvalue T a b (fun x ↦ c x + κ) = periodicEigenvalue T a b c + κ := by
  have heig := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont ha_per
    hb_per hc_per ha
  exact (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair hT ha_cont hb_cont
    (hc_cont.add continuous_const) ha_per hb_per (fun x ↦ by simp [hc_per x]) ha
    (heig.add_potential κ)).symm

/-- Monotonicity in the potential `c`: if `c₁ ≤ c₂` pointwise, then
`periodicEigenvalue T a b c₁ ≤ periodicEigenvalue T a b c₂`. -/
theorem periodicEigenvalue_mono_potential {T : ℝ} (hT : 0 < T) {a b c₁ c₂ : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc₁_cont : Continuous c₁)
    (hc₂_cont : Continuous c₂) (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc₁_per : Function.Periodic c₁ T) (hc₂_per : Function.Periodic c₂ T) (ha : ∀ x, 0 < a x)
    (hle : ∀ x, c₁ x ≤ c₂ x) :
    periodicEigenvalue T a b c₁ ≤ periodicEigenvalue T a b c₂ := by
  have h₁ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc₁_cont ha_per
    hb_per hc₁_per ha
  have h₂ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc₂_cont ha_per
    hb_per hc₂_per ha
  refine ge_of_supersol_periodicElliptic ha h₂ h₁.contDiff h₁.periodic h₁.pos fun x ↦ ?_
  have hdiff := h₁.eigen_eq x
  simp only [periodicEllipticOp_apply] at hdiff ⊢
  have hmul : c₁ x * periodicEigenfunction T a b c₁ x ≤ c₂ x * periodicEigenfunction T a b c₁ x :=
    mul_le_mul_of_nonneg_right (hle x) (h₁.pos x).le
  linarith

/-- Strict monotonicity in the potential `c`: if `c₁ ≤ c₂` everywhere and `c₁ x₀ < c₂ x₀` at some
point `x₀`, then `periodicEigenvalue T a b c₁ < periodicEigenvalue T a b c₂`. -/
theorem periodicEigenvalue_strict_mono_potential {T : ℝ} (hT : 0 < T) {a b c₁ c₂ : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc₁_cont : Continuous c₁)
    (hc₂_cont : Continuous c₂) (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc₁_per : Function.Periodic c₁ T) (hc₂_per : Function.Periodic c₂ T) (ha : ∀ x, 0 < a x)
    (hle : ∀ x, c₁ x ≤ c₂ x) (hlt : ∃ x₀, c₁ x₀ < c₂ x₀) :
    periodicEigenvalue T a b c₁ < periodicEigenvalue T a b c₂ := by
  have hmono := periodicEigenvalue_mono_potential hT ha_cont hb_cont hc₁_cont hc₂_cont ha_per
    hb_per hc₁_per hc₂_per ha hle
  refine lt_of_le_of_ne hmono fun heq ↦ ?_
  have h₁ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc₁_cont ha_per
    hb_per hc₁_per ha
  have h₂ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc₂_cont ha_per
    hb_per hc₂_per ha
  let φ₁ := periodicEigenfunction T a b c₁
  let φ₂ := periodicEigenfunction T a b c₂
  let k := periodicEigenvalue T a b c₁
  have hφ₁p : Function.Periodic φ₁ T := h₁.periodic
  have hφ₂p : Function.Periodic φ₂ T := h₂.periodic
  let w : ℝ → ℝ := fun y ↦ φ₂ y / φ₁ y
  have hw_cont : Continuous w := h₂.continuous.div h₁.continuous fun y ↦ (h₁.pos y).ne'
  have hw_per : Function.Periodic w T := fun y ↦ by
    change φ₂ (y + T) / φ₁ (y + T) = φ₂ y / φ₁ y
    rw [hφ₂p y, hφ₁p y]
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hw_cont.continuousOn
  have hw_min : ∀ y, w x₁ ≤ w y := fun y ↦ by
    let n : ℤ := ⌊y / T⌋
    let z : ℝ := y - (n : ℝ) * T
    have hz : z ∈ Icc 0 T := by
      have h1 : (n : ℝ) ≤ y / T := Int.floor_le (y / T)
      have h2 : y / T < (n : ℝ) + 1 := Int.lt_floor_add_one (y / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have hy_eq : w y = w z := by
      have hs := hw_per.int_mul n z
      rwa [show z + (n : ℝ) * T = y by ring] at hs
    rw [hy_eq]; exact hx₁ hz
  let m : ℝ := w x₁
  have hm_pos : 0 < m := div_pos (h₂.pos x₁) (h₁.pos x₁)
  let u : ℝ → ℝ := fun y ↦ φ₂ y - m * φ₁ y
  have hu_cd : ContDiff ℝ 2 u := h₂.contDiff.sub (contDiff_const.mul h₁.contDiff)
  have hu_per : Function.Periodic u T := fun y ↦ by
    change φ₂ (y + T) - m * φ₁ (y + T) = φ₂ y - m * φ₁ y
    rw [hφ₂p y, hφ₁p y]
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ by
    have hle_w : m * φ₁ y ≤ φ₂ y := (le_div_iff₀ (h₁.pos y)).mp (hw_min y)
    dsimp only [u]; linarith
  have hu_x₁ : u x₁ = 0 := by
    dsimp only [u, m, w]; rw [div_mul_cancel₀ _ (h₁.pos x₁).ne', sub_self]
  obtain ⟨xc, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    hc₂_cont.continuousOn
  have hc_bdd : ∀ y, c₂ y ≤ c₂ xc := fun y ↦ by
    let n : ℤ := ⌊y / T⌋
    let z : ℝ := y - (n : ℝ) * T
    have hz : z ∈ Icc 0 T := by
      have h1 : (n : ℝ) ≤ y / T := Int.floor_le (y / T)
      have h2 : y / T < (n : ℝ) + 1 := Int.lt_floor_add_one (y / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have hy_eq : c₂ y = c₂ z := by
      have hs := hc₂_per.int_mul n z
      rwa [show z + (n : ℝ) * T = y by ring] at hs
    rw [hy_eq]; exact hc_max hz
  let M : ℝ := max (c₂ xc) k + 1
  have hcM : ∀ y, c₂ y - M < 0 := fun y ↦ by
    have h1 := hc_bdd y
    have h2 : c₂ xc ≤ max (c₂ xc) k := le_max_left _ _
    dsimp only [M]; linarith
  have hLu_eq : ∀ y, periodicEllipticOp a b (fun z ↦ c₂ z - M) u y =
      (k - M) * u y - m * (c₂ y - c₁ y) * φ₁ y := fun y ↦ by
    have hsub : u = φ₂ - fun z ↦ m * φ₁ z := rfl
    have he₁ := h₁.eigen_eq y
    have he₂ := h₂.eigen_eq y
    rw [← heq] at he₂
    change periodicEllipticOp a b c₁ φ₁ y = k * φ₁ y at he₁
    change periodicEllipticOp a b c₂ φ₂ y = k * φ₂ y at he₂
    have hdiff : periodicEllipticOp a b c₂ u y = periodicEllipticOp a b c₂ φ₂ y -
        m * periodicEllipticOp a b c₂ φ₁ y := by
      rw [hsub, periodicEllipticOp_sub a b c₂ h₂.contDiff.contDiffAt
        (contDiff_const.mul h₁.contDiff).contDiffAt, periodicEllipticOp_const_mul]
    simp only [periodicEllipticOp_apply] at he₁ he₂ hdiff ⊢
    calc a y * deriv (deriv u) y + b y * deriv u y + (c₂ y - M) * u y
        = (a y * deriv (deriv u) y + b y * deriv u y + c₂ y * u y) - M * u y := by ring
      _ = (a y * deriv (deriv φ₂) y + b y * deriv φ₂ y + c₂ y * φ₂ y) -
            m * (a y * deriv (deriv φ₁) y + b y * deriv φ₁ y + c₂ y * φ₁ y) - M * u y := by
          rw [hdiff]
      _ = k * φ₂ y - m * (k * φ₁ y + (c₂ y - c₁ y) * φ₁ y) - M * u y := by
          have hadd : a y * deriv (deriv φ₁) y + b y * deriv φ₁ y + c₂ y * φ₁ y =
              (a y * deriv (deriv φ₁) y + b y * deriv φ₁ y + c₁ y * φ₁ y) +
                (c₂ y - c₁ y) * φ₁ y := by ring
          rw [hadd, he₁, he₂]
      _ = (k - M) * u y - m * (c₂ y - c₁ y) * φ₁ y := by dsimp only [u]; ring
  have hLu_le : ∀ y, periodicEllipticOp a b (fun z ↦ c₂ z - M) u y ≤ 0 := fun y ↦ by
    rw [hLu_eq y]
    have hkM : k - M ≤ 0 := by
      have h2 : k ≤ max (c₂ xc) k := le_max_right _ _; dsimp only [M]; linarith
    have h1 : (k - M) * u y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkM (hu_nonneg y)
    have h2 : 0 ≤ m * (c₂ y - c₁ y) * φ₁ y :=
      mul_nonneg (mul_nonneg hm_pos.le (sub_nonneg.mpr (hle y))) (h₁.pos y).le
    linarith
  obtain ⟨x₀, hx₀⟩ := hlt
  have hu_pos_ex : ∃ y, 0 < u y := by
    by_contra! hall
    have huz : u = 0 := funext fun y ↦ le_antisymm (hall y) (hu_nonneg y)
    have heq0 := hLu_eq x₀
    rw [huz, periodicEllipticOp_zero_right] at heq0
    simp only [Pi.zero_apply, mul_zero, zero_sub] at heq0
    have hpos : 0 < m * (c₂ x₀ - c₁ x₀) * φ₁ x₀ :=
      mul_pos (mul_pos hm_pos (sub_pos.mpr hx₀)) (h₁.pos x₀)
    linarith
  obtain ⟨y₀, hy₀⟩ := hu_pos_ex
  have hstrict := strict_pos_of_periodicEllipticOp_le_zero hT ha_cont hb_cont
    (hc₂_cont.sub continuous_const) hu_cd hu_per ha hcM hLu_le ⟨y₀, hy₀⟩ x₁
  linarith [hu_x₁]

/-- Upper bound by a constant majorant `c ≤ C`: `periodicEigenvalue T a b c ≤ C`. -/
theorem periodicEigenvalue_le_of_le {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) {C : ℝ} (hle : ∀ x, c x ≤ C) :
    periodicEigenvalue T a b c ≤ C := by
  calc periodicEigenvalue T a b c
      ≤ periodicEigenvalue T a b (fun _ ↦ C) :=
        periodicEigenvalue_mono_potential hT ha_cont hb_cont hc_cont continuous_const ha_per hb_per
          hc_per (fun _ ↦ rfl) ha hle
    _ = C := periodicEigenvalue_const hT ha_cont hb_cont ha_per hb_per ha C

/-- Lower bound by a constant minorant `C ≤ c`: `C ≤ periodicEigenvalue T a b c`. -/
theorem le_periodicEigenvalue_of_le {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) {C : ℝ} (hle : ∀ x, C ≤ c x) :
    C ≤ periodicEigenvalue T a b c := by
  calc C = periodicEigenvalue T a b (fun _ ↦ C) :=
        (periodicEigenvalue_const hT ha_cont hb_cont ha_per hb_per ha C).symm
    _ ≤ periodicEigenvalue T a b c :=
        periodicEigenvalue_mono_potential hT ha_cont hb_cont continuous_const hc_cont ha_per hb_per
          (fun _ ↦ rfl) hc_per ha hle

/-- Sup-norm Lipschitz stability of `periodicEigenvalue` with respect to the potential `c`:
if `∀ x, |c₁ x - c₂ x| ≤ C`, then
`|periodicEigenvalue T a b c₁ - periodicEigenvalue T a b c₂| ≤ C`. -/
theorem abs_periodicEigenvalue_sub_le {T : ℝ} (hT : 0 < T) {a b c₁ c₂ : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc₁_cont : Continuous c₁)
    (hc₂_cont : Continuous c₂) (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc₁_per : Function.Periodic c₁ T) (hc₂_per : Function.Periodic c₂ T) (ha : ∀ x, 0 < a x)
    {C : ℝ} (hC : ∀ x, |c₁ x - c₂ x| ≤ C) :
    |periodicEigenvalue T a b c₁ - periodicEigenvalue T a b c₂| ≤ C := by
  have h1 : periodicEigenvalue T a b c₁ ≤ periodicEigenvalue T a b c₂ + C := by
    rw [← periodicEigenvalue_add_const hT ha_cont hb_cont hc₂_cont ha_per hb_per hc₂_per ha C]
    exact periodicEigenvalue_mono_potential hT ha_cont hb_cont hc₁_cont
      (hc₂_cont.add continuous_const) ha_per hb_per hc₁_per (fun x ↦ by simp [hc₂_per x]) ha
      fun x ↦ by linarith [(abs_le.mp (hC x)).2]
  have h2 : periodicEigenvalue T a b c₂ ≤ periodicEigenvalue T a b c₁ + C := by
    rw [← periodicEigenvalue_add_const hT ha_cont hb_cont hc₁_cont ha_per hb_per hc₁_per ha C]
    exact periodicEigenvalue_mono_potential hT ha_cont hb_cont hc₂_cont
      (hc₁_cont.add continuous_const) ha_per hb_per hc₂_per (fun x ↦ by simp [hc₁_per x]) ha
      fun x ↦ by linarith [(abs_le.mp (hC x)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Spatial rescaling invariance of `periodicEigenvalue`: for `L > 0`,
`periodicEigenvalue (T / L) (a(L·) / L²) (b(L·) / L) (c(L·)) = periodicEigenvalue T a b c`. -/
theorem periodicEigenvalue_rescale {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) {L : ℝ} (hL : 0 < L) :
    periodicEigenvalue (T / L) (fun x ↦ a (L * x) / L ^ 2) (fun x ↦ b (L * x) / L)
      (fun x ↦ c (L * x)) = periodicEigenvalue T a b c := by
  have heig := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont ha_per
    hb_per hc_per ha
  have hres := heig.rescale hL
  have hper_res : ∀ {f : ℝ → ℝ}, Function.Periodic f T →
      Function.Periodic (fun x ↦ f (L * x)) (T / L) := fun hf x ↦ by
    dsimp only; rw [mul_add, mul_div_cancel₀ _ hL.ne', hf (L * x)]
  exact (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair (div_pos hT hL)
    ((ha_cont.comp (continuous_const.mul continuous_id)).div_const (L ^ 2))
    ((hb_cont.comp (continuous_const.mul continuous_id)).div_const L)
    (hc_cont.comp (continuous_const.mul continuous_id))
    (fun x ↦ by
      have ha_r := hper_res ha_per x
      change a (L * (x + T / L)) / L ^ 2 = a (L * x) / L ^ 2
      change a (L * (x + T / L)) = a (L * x) at ha_r
      rw [ha_r])
    (fun x ↦ by
      have hb_r := hper_res hb_per x
      change b (L * (x + T / L)) / L = b (L * x) / L
      change b (L * (x + T / L)) = b (L * x) at hb_r
      rw [hb_r])
    (hper_res hc_per)
    (fun x ↦ div_pos (ha (L * x)) (sq_pos_of_pos hL)) hres).symm

/-- Spatial reflection invariance of `periodicEigenvalue`:
`periodicEigenvalue T (a(-·)) (-b(-·)) (c(-·)) = periodicEigenvalue T a b c`. -/
theorem periodicEigenvalue_reflect {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) :
    periodicEigenvalue T (fun x ↦ a (-x)) (fun x ↦ -b (-x)) (fun x ↦ c (-x)) =
      periodicEigenvalue T a b c := by
  have heig := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont ha_per
    hb_per hc_per ha
  have href := heig.reflect
  have hper_ref : ∀ {f : ℝ → ℝ}, Function.Periodic f T →
      Function.Periodic (fun x ↦ f (-x)) T := fun hf x ↦ by
    dsimp only; rw [neg_add, ← sub_eq_add_neg, hf.sub_eq (-x)]
  exact (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair hT
    (ha_cont.comp continuous_neg) (hb_cont.comp continuous_neg).neg (hc_cont.comp continuous_neg)
    (hper_ref ha_per)
    (fun x ↦ by
      have hb_r : b (-(x + T)) = b (-x) := hper_ref hb_per x
      change -b (-(x + T)) = -b (-x)
      rw [hb_r])
    (hper_ref hc_per) (fun x ↦ ha (-x)) href).symm

end CanonicalEigenpair

/-! ### 3. Formal Adjoint Eigenvalue Invariance -/

section AdjointInvariance

/-- **Formal adjoint principal eigenvalue invariance**: if `a ∈ C²(ℝ)`, `b ∈ C¹(ℝ)`, and
`c ∈ C⁰(ℝ)` are `T`-periodic (`T > 0`, `a > 0`), then the formal adjoint
`L^*_{a,b,c} ψ = (a ψ)'' - (b ψ)' + c ψ = L_{a, 2 a' - b, a'' - b' + c} ψ` has the same
`T`-periodic principal eigenvalue as `L_{a,b,c}`. -/
theorem periodicEigenvalue_adjoint_eq {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hb_cd : ContDiff ℝ 1 b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) :
    periodicEigenvalue T a (fun x ↦ 2 * deriv a x - b x)
        (fun x ↦ deriv (deriv a) x - deriv b x + c x) =
      periodicEigenvalue T a b c := by
  have ha1 : Differentiable ℝ a := ha_cd.differentiable two_ne_zero
  have ha' : ContDiff ℝ 1 (deriv a) :=
    (contDiff_succ_iff_deriv.mp (by exact_mod_cast ha_cd : ContDiff ℝ ((1 : ℕ) + 1) a)).2.2
  have ha2 : Differentiable ℝ (deriv a) := ha'.differentiable one_ne_zero
  have ha''_cont : Continuous (deriv (deriv a)) := (contDiff_one_iff_deriv.mp ha').2
  have hb1 : Differentiable ℝ b := hb_cd.differentiable one_ne_zero
  have hb'_cont : Continuous (deriv b) := (contDiff_one_iff_deriv.mp hb_cd).2
  have hb_adj_cont : Continuous (fun x ↦ 2 * deriv a x - b x) :=
    (continuous_const.mul ha'.continuous).sub hb_cd.continuous
  have hc_adj_cont : Continuous (fun x ↦ deriv (deriv a) x - deriv b x + c x) :=
    (ha''_cont.sub hb'_cont).add hc_cont
  have hb_adj_per : Function.Periodic (fun x ↦ 2 * deriv a x - b x) T := fun x ↦ by
    dsimp only; rw [ha_per.deriv x, hb_per x]
  have hc_adj_per : Function.Periodic (fun x ↦ deriv (deriv a) x - deriv b x + c x) T :=
    fun x ↦ by dsimp only; rw [ha_per.deriv.deriv x, hb_per.deriv x, hc_per x]
  have hφ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cd.continuous hb_cd.continuous
    hc_cont ha_per hb_per hc_per ha
  have hψ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cd.continuous hb_adj_cont
    hc_adj_cont ha_per hb_adj_per hc_adj_per ha
  let k := periodicEigenvalue T a b c
  let k_adj := periodicEigenvalue T a (fun x ↦ 2 * deriv a x - b x)
    (fun x ↦ deriv (deriv a) x - deriv b x + c x)
  let φ := periodicEigenfunction T a b c
  let ψ := periodicEigenfunction T a (fun x ↦ 2 * deriv a x - b x)
    (fun x ↦ deriv (deriv a) x - deriv b x + c x)
  have hφ1 : Differentiable ℝ φ := hφ.contDiff.differentiable two_ne_zero
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hφ.contDiff : ContDiff ℝ ((1 : ℕ) + 1) φ)).2.2
  have hφ2 : Differentiable ℝ (deriv φ) := hφ'.differentiable one_ne_zero
  have hψ1 : Differentiable ℝ ψ := hψ.contDiff.differentiable two_ne_zero
  have hψ' : ContDiff ℝ 1 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hψ.contDiff : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2
  have hψ2 : Differentiable ℝ (deriv ψ) := hψ'.differentiable one_ne_zero
  let F : ℝ → ℝ := fun x ↦
    a x * (ψ x * deriv φ x - φ x * deriv ψ x) + (b x - deriv a x) * φ x * ψ x
  have hF_deriv : ∀ x, HasDerivAt F ((k - k_adj) * (φ x * ψ x)) x := fun x ↦ by
    have hD1 : HasDerivAt (fun y ↦ ψ y * deriv φ y - φ y * deriv ψ y)
        ((deriv ψ x * deriv φ x + ψ x * deriv (deriv φ) x) -
          (deriv φ x * deriv ψ x + φ x * deriv (deriv ψ) x)) x :=
      ((hψ1 x).hasDerivAt.mul (hφ2 x).hasDerivAt).sub
        ((hφ1 x).hasDerivAt.mul (hψ2 x).hasDerivAt)
    have hD2 : HasDerivAt (fun y ↦ a y * (ψ y * deriv φ y - φ y * deriv ψ y))
        (deriv a x * (ψ x * deriv φ x - φ x * deriv ψ x) +
          a x * ((deriv ψ x * deriv φ x + ψ x * deriv (deriv φ) x) -
            (deriv φ x * deriv ψ x + φ x * deriv (deriv ψ) x))) x :=
      (ha1 x).hasDerivAt.mul hD1
    have hD3 : HasDerivAt (fun y ↦ (b y - deriv a y) * φ y * ψ y)
        (((deriv b x - deriv (deriv a) x) * φ x + (b x - deriv a x) * deriv φ x) * ψ x +
          ((b x - deriv a x) * φ x) * deriv ψ x) x :=
      (((hb1 x).hasDerivAt.sub (ha2 x).hasDerivAt).mul (hφ1 x).hasDerivAt).mul (hψ1 x).hasDerivAt
    refine (hD2.add hD3).congr_deriv ?_
    have heφ := hφ.eigen_eq x
    have heψ := hψ.eigen_eq x
    simp only [periodicEllipticOp_apply] at heφ heψ
    change _ = (k - k_adj) * (φ x * ψ x)
    calc deriv a x * (ψ x * deriv φ x - φ x * deriv ψ x) +
          a x * ((deriv ψ x * deriv φ x + ψ x * deriv (deriv φ) x) -
            (deriv φ x * deriv ψ x + φ x * deriv (deriv ψ) x)) +
          (((deriv b x - deriv (deriv a) x) * φ x + (b x - deriv a x) * deriv φ x) * ψ x +
            (b x - deriv a x) * φ x * deriv ψ x)
        = (a x * deriv (deriv φ) x + b x * deriv φ x + c x * φ x) * ψ x -
            φ x * (a x * deriv (deriv ψ) x + (2 * deriv a x - b x) * deriv ψ x +
              (deriv (deriv a) x - deriv b x + c x) * ψ x) := by ring
      _ = (k * φ x) * ψ x - φ x * (k_adj * ψ x) := by rw [heφ, heψ]
      _ = (k - k_adj) * (φ x * ψ x) := by ring
  have hF_per : Function.Periodic F T := fun x ↦ by
    have hφ_p : φ (x + T) = φ x := hφ.periodic x
    have hψ_p : ψ (x + T) = ψ x := hψ.periodic x
    have hφ'_p : deriv φ (x + T) = deriv φ x := hφ.periodic.deriv x
    have hψ'_p : deriv ψ (x + T) = deriv ψ x := hψ.periodic.deriv x
    change a (x + T) * (ψ (x + T) * deriv φ (x + T) - φ (x + T) * deriv ψ (x + T)) +
        (b (x + T) - deriv a (x + T)) * φ (x + T) * ψ (x + T) =
      a x * (ψ x * deriv φ x - φ x * deriv ψ x) + (b x - deriv a x) * φ x * ψ x
    rw [ha_per x, hb_per x, ha_per.deriv x, hφ_p, hψ_p, hφ'_p, hψ'_p]
  have hint_zero : ∫ x in (0 : ℝ)..T, (k - k_adj) * (φ x * ψ x) = 0 := by
    have hint_cont : Continuous (fun x ↦ (k - k_adj) * (φ x * ψ x)) :=
      continuous_const.mul (hφ.continuous.mul hψ.continuous)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hint_cont.intervalIntegrable 0 T)]
    have hFT : F T = F 0 := by simpa using hF_per 0
    linarith
  rw [intervalIntegral.integral_const_mul] at hint_zero
  have hint_pos : 0 < ∫ x in (0 : ℝ)..T, φ x * ψ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hφ.continuous.mul hψ.continuous).intervalIntegrable 0 T)
      (fun x _ ↦ mul_pos (hφ.pos x) (hψ.pos x)) hT
  have hk_eq : k - k_adj = 0 := (mul_eq_zero.mp hint_zero).resolve_right hint_pos.ne'
  linarith

end AdjointInvariance

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ Real.sin (2 * π * x))` at
potential `3` equals `3`. -/
theorem periodicEigenvalue_sin_drift_witness :
    periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ Real.sin (2 * Real.pi * x)) (fun _ ↦ 3) = 3 :=
  periodicEigenvalue_const one_pos continuous_const (by fun_prop) (fun _ ↦ rfl)
    (fun x ↦ by
      rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
        Real.sin_add_two_pi])
    (fun _ ↦ zero_lt_one) 3

/-- Sharpness witness: `c₁ = 0 ≤ c₂ = 1 + cos (2 * π * x)` gives strict eigenvalue increase
`0 < periodicEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun x ↦ 1 + Real.cos (2 * π * x))`. -/
theorem periodicEigenvalue_strict_mono_witness :
    0 < periodicEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun x ↦ 1 + Real.cos (2 * Real.pi * x)) := by
  have hc₀ := periodicEigenvalue_const (a := fun _ ↦ (1 : ℝ)) (b := fun _ ↦ (0 : ℝ)) one_pos
    continuous_const continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) 0
  calc (0 : ℝ)
      = periodicEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := hc₀.symm
    _ < periodicEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun x ↦ 1 + Real.cos (2 * Real.pi * x)) :=
      periodicEigenvalue_strict_mono_potential (c₁ := fun _ ↦ 0)
        (c₂ := fun x ↦ 1 + Real.cos (2 * Real.pi * x))
        one_pos continuous_const continuous_const continuous_const (by fun_prop) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun x ↦ by
          dsimp only
          rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
            Real.cos_add_two_pi])
        (fun _ ↦ zero_lt_one)
        (fun x ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * x)])
        ⟨0, by norm_num⟩

end Witnesses

end PeriodicElliptic
