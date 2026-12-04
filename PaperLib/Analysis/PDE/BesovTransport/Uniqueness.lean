/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BesovTransport.Composition
public import PaperLib.Analysis.PDE.BesovTransport.Existence
public import PaperLib.Analysis.PDE.BesovTransport.Flow
public import PaperLib.Analysis.PDE.BesovTransport.Friedrichs

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Friedrichs $L^2$ Uniqueness, Duhamel Stability, and Logarithmic Besov Transport

This module establishes the inhomogeneous Friedrichs commutator energy estimate, homogeneous $L^2$
uniqueness and exact identification with the Lagrangian characteristic pullback evolution, and the
Vishik–Cobb–Fanelli logarithmic Besov transport theorem for weak $L^2$ solutions of
$\partial_t u + (v \cdot \nabla) u = 0$ driven by incompressible $L^1$-Carathéodory–Lipschitz
velocity fields on finite-dimensional real inner product spaces:

1. **Inhomogeneous Friedrichs $L^2$ energy estimate**:
   `IsIncompressibleCaratheodoryOn.norm_le_add_integral_of_inhomogeneousWeakTransport` proves
   $\|u(t)\|_{L^2} \le \|a_0\|_{L^2} + \int_a^t \|F(s)\|_{L^2}\,ds$ for weak $L^2$ solutions of
   $\partial_t u + (v \cdot \nabla) u = F$.
2. **Homogeneous $L^2$ uniqueness, Lagrangian identification, and $L^2$ conservation**:
   `IsIncompressibleCaratheodoryOn.eq_zero_of_isWeakTransportSolutionOn_zero`,
   `IsIncompressibleCaratheodoryOn.eq_transportEvolution_of_isWeakTransportSolutionOn`, and
   `IsIncompressibleCaratheodoryOn.norm_eq_initial_of_isWeakTransportSolutionOn`.
3. **Vishik–Cobb–Fanelli logarithmic Besov transport bound**:
   `TauCeti.PDE.besov_transport_estimate` proves
   $\|u(t)\|_{B^0_{\infty, r}} \le C \|u_0\|_{B^0_{\infty, r}} \bigl(1 + \int_a^t L(s)\,ds\bigr)$
   uniformly in $r \in [1, \infty]$, $v$, $a$, $b$, $L$, $a_0$, $u$, and $t \in [a, b]$.
4. **Planar Couette shear transport witness**:
   `TauCeti.PDE.exists_planarShear_weakTransport_and_besov_bound` provides an explicit nonzero
   weak $L^2$ and $B^0_{\infty, r}$ transport witness on $\mathbb{R}^2$.

## Main declarations

* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.norm_le_add_integral_of_inhomogeneousWeakTransport`
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.eq_zero_of_isWeakTransportSolutionOn_zero`
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.eq_transportEvolution_of_isWeakTransportSolutionOn`
* `TauCeti.PDE.IsIncompressibleCaratheodoryOn.norm_eq_initial_of_isWeakTransportSolutionOn`
* `TauCeti.PDE.besov_transport_estimate`
* `TauCeti.PDE.exists_planarShear_weakTransport_and_besov_bound`
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.BesovTransport
open ContinuousLinearMap Filter Function MeasureTheory Metric Module SchwartzMap Set
  TemperedDistribution TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal FourierTransform Gradient
  InnerProductSpace NNReal Pointwise SchwartzMap Topology

section FriedrichsUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Helper Lemmas for Spatial Cutoff and Mollified Time-Slice Energy Identities -/

/-- Joint `AEStronglyMeasurable` on `(volume.restrict (Icc a t)).prod volume` for `H : ℝ → E → G`
when each time slice `s ↦ H s x` is measurable and `x ↦ H s x` is continuous for a.e. `s`. -/
private lemma aestronglyMeasurable_uncurry_of_ae_continuous {G : Type*} [NormedAddCommGroup G]
    {a t : ℝ} {H : ℝ → E → G}
    (hslice : ∀ x : E, AEStronglyMeasurable (fun s ↦ H s x) (volume.restrict (Icc a t)))
    (hcont : ∀ᵐ s ∂volume.restrict (Icc a t), Continuous (H s)) :
    AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Icc a t)).prod volume) := by
  have hsm_id : StronglyMeasurable (id : E → E) := stronglyMeasurable_id
  let sf := hsm_id.approx
  have happrox : ∀ m : ℕ, AEStronglyMeasurable (fun p : ℝ × E ↦ H p.1 (sf m p.2))
      ((volume.restrict (Icc a t)).prod volume) := fun m ↦ by
    have heq : (fun p : ℝ × E ↦ H p.1 (sf m p.2)) = fun p ↦
        ∑ y ∈ (sf m).range,
          (univ ×ˢ (sf m ⁻¹' {y})).indicator (fun q : ℝ × E ↦ H q.1 y) p := by
      ext p
      rw [Finset.sum_eq_single (sf m p.2)]
      · simp
      · intro y _ hne
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        rw [Set.mem_prod] at hm
        exact hne (mem_singleton_iff.mp hm.2).symm
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self (sf m) p.2) hnot
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
      ((hslice y).comp_fst).indicator (MeasurableSet.univ.prod ((sf m).measurableSet_fiber y))
  have hae : ∀ᵐ p : ℝ × E ∂((volume.restrict (Icc a t)).prod volume), Continuous (H p.1) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hcont
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox ?_
  filter_upwards [hae] with p hp
  exact (hp.tendsto p.2).comp (hsm_id.tendsto_approx p.2)

/-- Pointwise time-derivative identity for the squared norm
`s ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2` at each fixed `x ∈ E` along an
inhomogeneous weak transport solution. -/
private lemma norm_sq_mollifyFun_sub_eq_intervalIntegral
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L)
    {a₀ : Lp ℂ 2 (volume : Measure E)} {u F : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu_init : u a = a₀) (hu_cont : ContinuousOn u (Icc a b))
    (hweak : ∀ t ∈ Icc a b, ∀ ψ : 𝓢(E, ℂ),
      IntervalIntegrable
        (fun s ↦ (∫ y : E, (u s : E → ℂ) y * fderiv ℝ (ψ : E → ℂ) y (v s y)) +
          ∫ y : E, (F s : E → ℂ) y * ψ y) volume a t ∧
      (∫ y : E, ((u t : E → ℂ) y - (a₀ : E → ℂ) y) * ψ y) =
        ∫ s in a..t,
          ((∫ y : E, (u s : E → ℂ) y * fderiv ℝ (ψ : E → ℂ) y (v s y)) +
            ∫ y : E, (F s : E → ℂ) y * ψ y))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    IntegrableOn
      (fun s ↦ 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
        -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
          friedrichsComm n (v s) (u s : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)
      (Icc a t) volume ∧
    ‖mollifyFun (mollifyBump one_pos n) volume (u t) x‖ ^ 2 -
        ‖mollifyFun (mollifyBump one_pos n) volume a₀ x‖ ^ 2 =
      ∫ s in a..t, 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
        -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
          friedrichsComm n (v s) (u s : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ := by
  set ψ_x : 𝓢(E, ℂ) := mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x
  let g_x : ℝ → ℂ := fun s ↦
    (∫ y : E, (u s : E → ℂ) y * fderiv ℝ (ψ_x : E → ℂ) y (v s y)) +
      ∫ y : E, (F s : E → ℂ) y * ψ_x y
  have hgx_int : IntegrableOn g_x (Icc a t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp (hweak t ht ψ_x).1
  have hux_eq : ∀ s ∈ Icc a t,
      mollifyFun (mollifyBump one_pos n) volume (u s) x =
        mollifyFun (mollifyBump one_pos n) volume (u a) x + ∫ r in a..s, g_x r := by
    intro s hs
    have hw_s := (hweak s ⟨hs.1, hs.2.trans ht.2⟩ ψ_x).2
    have hlhs : (∫ y : E, ((u s : E → ℂ) y - (a₀ : E → ℂ) y) * ψ_x y) =
        mollifyFun (mollifyBump one_pos n) volume (u s) x -
          mollifyFun (mollifyBump one_pos n) volume a₀ x := by
      have hi1 : Integrable (fun y : E ↦ (u s : E → ℂ) y * ψ_x y) volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp (u s)).mul (ψ_x.memLp 2 volume))
      have hi2 : Integrable (fun y : E ↦ (a₀ : E → ℂ) y * ψ_x y) volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp a₀).mul (ψ_x.memLp 2 volume))
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2, mollifyFun_apply, mollifyFun_apply]
    rw [hlhs, ← hu_init] at hw_s
    exact sub_eq_iff_eq_add'.mp hw_s
  obtain ⟨hux_ac, hux_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht.1 hgx_int).mpr hux_eq
  have hsq_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2) a t := by
    have hcd_sq : ContDiff ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) := by
      have heq_sq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ ⟪z, z⟫_ℝ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [heq_sq]
      exact (contDiff_inner (𝕜 := ℝ)).comp (contDiff_id.prodMk contDiff_id)
    exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt hux_ac fun _ _ ↦ hcd_sq.contDiffAt
  have hae_rhs_eq : ∀ᵐ s ∂volume.restrict (Icc a t),
      g_x s = -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
        friedrichsComm n (v s) (u s : E → ℂ) x +
        mollifyFun (mollifyBump one_pos n) volume (F s) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      (hv.ae_nonneg.and hv.ae_lipschitz)] with s ⟨hL0, hlip⟩
    dsimp only [g_x, ψ_x]
    rw [integral_mul_fderiv_mollifySchwartz_eq n hL0 hlip (u s) x, mollifyFun_apply]
  have hsq_deriv : ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt (fun r ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u r) x‖ ^ 2)
        (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
          -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
            friedrichsComm n (v s) (u s : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ) s := by
    filter_upwards [hux_deriv, hae_rhs_eq] with s hds hrhs
    have hd_inner := hds.inner ℝ hds
    have hsym : ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x, g_x s⟫_ℝ +
        ⟪g_x s, mollifyFun (mollifyBump one_pos n) volume (u s) x⟫_ℝ =
        2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x, g_x s⟫_ℝ := by
      rw [real_inner_comm (g_x s), two_mul]
    rw [hsym, hrhs] at hd_inner
    exact hd_inner.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (real_inner_self_eq_norm_sq _).symm)
  obtain ⟨C_n, hCn_nn, hCn⟩ :=
    norm_mollifyFun_le (E := E) (F := ℂ) (p := 2) (q := 2) (mollifyBump one_pos n) volume
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hux_cont : ContinuousOn
      (fun s ↦ mollifyFun (mollifyBump one_pos n) volume (u s) x) (Icc a t) :=
    hux_ac.continuousOn.mono (by rw [uIcc_of_le ht.1])
  have hint_prod : IntegrableOn
      (fun s ↦ 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
        -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
          friedrichsComm n (v s) (u s : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)
      (Icc a t) volume := by
    have hint_g : IntegrableOn
        (fun s ↦ 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x, g_x s⟫_ℝ)
        (Icc a t) volume := by
      have hmeas : AEStronglyMeasurable
          (fun s ↦ 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x, g_x s⟫_ℝ)
          (volume.restrict (Icc a t)) :=
        aestronglyMeasurable_const.mul
          ((hux_cont.aestronglyMeasurable measurableSet_Icc).inner hgx_int.aestronglyMeasurable)
      refine (hgx_int.norm.const_mul (2 * (C_n * max M_u 0))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      calc 2 * |⟪mollifyFun (mollifyBump one_pos n) volume (u s) x, g_x s⟫_ℝ|
          ≤ 2 * (‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ * ‖g_x s‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ ≤ 2 * ((C_n * max M_u 0) * ‖g_x s‖) := by
            gcongr
            exact (hCn (u s) x).trans
              (mul_le_mul_of_nonneg_left ((hM_u s hs_ab).trans (le_max_left _ _)) hCn_nn)
        _ = 2 * (C_n * max M_u 0) * ‖g_x s‖ := by ring
    exact hint_g.congr (hae_rhs_eq.mono fun s hs ↦ by dsimp only; rw [hs])
  refine ⟨hint_prod, ?_⟩
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.1 hint_prod).mp ⟨hsq_ac, hsq_deriv⟩ t ⟨ht.1, le_rfl⟩
  rw [hu_init] at hftc
  exact sub_eq_iff_eq_add'.mpr hftc

/-- Joint product integrability on `(volume.restrict (uIoc a t)).prod volume` of the cutoff
mollified energy derivative integrand. -/
private lemma integrable_cutoff_energy_integrand
    {v : ℝ → E → E} {a b : ℝ} {L M_F : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L)
    {u F : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu_cont : ContinuousOn u (Icc a b))
    (hM_int : IntegrableOn M_F (Icc a b) volume)
    (hF_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖F s‖ ≤ M_F s)
    (n : ℕ) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc a b)
    (hslice_s : ∀ x : E, IntegrableOn
      (fun s ↦ 2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
        -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
          friedrichsComm n (v s) (u s : E → ℂ) x +
          mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)
      (Icc a t) volume) :
    Integrable
      (Function.uncurry fun s x ↦ cutoffFun R x *
        (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
          -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
            friedrichsComm n (v s) (u s : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ))
      ((volume.restrict (uIoc a t)).prod volume) := by
  let Φ_int : ℝ → E → ℝ := fun s x ↦
    cutoffFun R x * (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
      -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
        friedrichsComm n (v s) (u s : E → ℂ) x +
        mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)
  have hsub_uIoc : uIoc a t ⊆ Icc a t := by rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self
  have hsub_ab : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hmeas_Icc : AEStronglyMeasurable (Function.uncurry Φ_int)
      ((volume.restrict (Icc a t)).prod volume) := by
    refine aestronglyMeasurable_uncurry_of_ae_continuous
      (fun x ↦ aestronglyMeasurable_const.mul (hslice_s x).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab
      (hv.ae_nonneg.and hv.ae_lipschitz)] with s ⟨hL0, hlip⟩
    have hvs_cont : Continuous (v s) :=
      (LipschitzWith.of_dist_le_mul (K := (L s).toNNReal) fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hlip x y).continuous
    exact (contDiff_cutoffFun R).continuous.mul <| continuous_const.mul <|
      (contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).continuous.inner <|
        ((((((contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).of_le
          (by simp)).continuous_fderiv one_ne_zero).clm_apply hvs_cont).neg).sub
          (continuous_friedrichsComm n hL0 hlip (u s))).add
          (contDiff_mollifyFun (mollifyBump one_pos n) volume (F s)).continuous
  have hmeas_uIoc : AEStronglyMeasurable (Function.uncurry Φ_int)
      ((volume.restrict (uIoc a t)).prod volume) :=
    hmeas_Icc.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_uIoc le_rfl) le_rfl)
  rw [integrable_prod_iff hmeas_uIoc]
  obtain ⟨C_u, hCu_nn, hCu⟩ :=
    norm_mollifyFun_le (E := E) (F := ℂ) (p := 2) (q := 2) (mollifyBump one_pos n) volume
  obtain ⟨C_du, hCdu_nn, hCdu⟩ :=
    norm_fderiv_mollifyFun_le (E := E) (F := ℂ) (p := 2) (q := 2) (mollifyBump one_pos n) volume
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  set V_R : ℝ := volume.real (closedBall (0 : E) (2 * R))
  set U_max : ℝ := max M_u 0
  have hae_bound : ∀ᵐ s ∂volume.restrict (uIoc a t),
      Integrable (Φ_int s) volume ∧
      (∫ x : E, ‖Φ_int s x‖) ≤
        2 * C_u * U_max * V_R *
          (C_du * U_max * (‖v s 0‖ + L s * (2 * R)) + C_u * M_F s) +
        2 * (U_max * (friedrichsKernelConst E * L s * U_max)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae_restrict_of_subset (hsub_uIoc.trans hsub_ab)
        ((hv.ae_nonneg.and hv.ae_lipschitz).and hF_norm)] with s hs_mem ⟨⟨hL0, hlip⟩, hFs⟩
    have hs_ab : s ∈ Icc a b := hsub_ab (hsub_uIoc hs_mem)
    exact integrable_and_integral_norm_cutoff_energy_le n hR hL0 hlip hCu_nn hCu hCdu_nn hCdu
      (le_max_right _ _) ((hM_u s hs_ab).trans (le_max_left _ _)) hFs
  refine ⟨hae_bound.mono fun _ h ↦ h.1, ?_⟩
  have hv0_int : Integrable (fun s ↦ ‖v s 0‖) (volume.restrict (uIoc a t)) :=
    IntegrableOn.mono_set hv.integrableOn_zero.norm (hsub_uIoc.trans hsub_ab)
  have hL_int : Integrable L (volume.restrict (uIoc a t)) :=
    hv.integrableOn_bound.mono_set (hsub_uIoc.trans hsub_ab)
  have hMF_int : Integrable M_F (volume.restrict (uIoc a t)) :=
    hM_int.mono_set (hsub_uIoc.trans hsub_ab)
  have hmaj : Integrable
      (fun s ↦ 2 * C_u * U_max * V_R *
          (C_du * U_max * (‖v s 0‖ + L s * (2 * R)) + C_u * M_F s) +
        2 * (U_max * (friedrichsKernelConst E * L s * U_max)))
      (volume.restrict (uIoc a t)) := by
    have hlin1 := (hv0_int.add (hL_int.mul_const (2 * R))).const_mul (C_du * U_max)
    have hlin2 := (hlin1.add (hMF_int.const_mul C_u)).const_mul (2 * C_u * U_max * V_R)
    have hlin3 := ((hL_int.const_mul (friedrichsKernelConst E)).mul_const U_max).const_mul
      (2 * U_max)
    exact (hlin2.add hlin3).congr (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply]; ring)
  refine hmaj.mono' (hmeas_uIoc.norm.integral_prod_right') ?_
  filter_upwards [hae_bound] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hs.2

/-- **Brezis quadratic Grönwall inequality**: if `0 ≤ α` is continuous on `Icc a t`, `0 ≤ β` a.e.
is integrable on `Icc a t`, and `α r ^ 2 ≤ α a ^ 2 + ∫ s in a..r, 2 * α s * β s` for all
`r ∈ Icc a t`, then `α t ≤ α a + ∫ s in a..t, β s`. -/
private lemma le_add_integral_of_sq_le_add_two_mul_integral
    {a t : ℝ} (ht : a ≤ t) {α β : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a t))
    (hα_nn : ∀ r ∈ Icc a t, 0 ≤ α r)
    (hβ_int : IntegrableOn β (Icc a t) volume)
    (hβ_nn : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ β s)
    (hle : ∀ r ∈ Icc a t, α r ^ 2 ≤ α a ^ 2 + ∫ s in a..r, 2 * α s * β s) :
    α t ≤ α a + ∫ s in a..t, β s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M_α, hM_α⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  have hint_2αβ : IntegrableOn (fun s ↦ 2 * α s * β s) (Icc a t) volume := by
    have hmeas : AEStronglyMeasurable (fun s ↦ 2 * α s * β s) (volume.restrict (Icc a t)) :=
      (((continuousOn_const.mul hα_cont).aestronglyMeasurable measurableSet_Icc).mul
        hβ_int.aestronglyMeasurable)
    refine (hβ_int.norm.const_mul (2 * max M_α 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
      ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hM_α s hs).trans (le_max_left _ _)) zero_le_two)
      (norm_nonneg (β s))
  let H : ℝ → ℝ := fun r ↦ (α a ^ 2 + ε ^ 2) + ∫ s in a..r, 2 * α s * β s
  have hH_pos_and_le : ∀ r ∈ Icc a t, 0 < H r ∧ α r ≤ √(H r) := fun r hr ↦ by
    have hint_nn : 0 ≤ ∫ s in a..r, 2 * α s * β s := by
      rw [intervalIntegral.integral_of_le hr.1]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)) hβ_nn] with s hs hβs
      exact mul_nonneg (mul_nonneg zero_le_two (hα_nn s ⟨hs.1.le, hs.2.trans hr.2⟩)) hβs
    have hpos : 0 < H r := by dsimp only [H]; positivity
    exact ⟨hpos, Real.le_sqrt_of_sq_le (by dsimp only [H]; linarith [hle r hr, sq_nonneg ε])⟩
  obtain ⟨hH_ac, hH_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := H)
      ht hint_2αβ).mpr fun r _ ↦ by simp [H]
  let S : ℝ → ℝ := fun r ↦ √(H r)
  have hS_ac : AbsolutelyContinuousOnInterval S a t :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hH_ac fun y hy ↦ by
      rcases hy with ⟨r, hr, rfl⟩
      rw [uIcc_of_le ht] at hr
      exact Real.contDiffAt_sqrt ((hH_pos_and_le r hr).1.ne')
  have hS_deriv : ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt S ((α s / √(H s)) * β s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hH_deriv] with s hs hdH
    have hsqrt_pos : 0 < √(H s) := Real.sqrt_pos.mpr (hH_pos_and_le s hs).1
    have hcomp := (Real.hasDerivAt_sqrt (hH_pos_and_le s hs).1.ne').comp s hdH
    have hval : 1 / (2 * √(H s)) * (2 * α s * β s) = (α s / √(H s)) * β s := by
      field_simp [hsqrt_pos.ne']
    rwa [hval] at hcomp
  have hint_S' : IntegrableOn (fun s ↦ (α s / √(H s)) * β s) (Icc a t) volume := by
    have hS_cont : ContinuousOn S (Icc a t) := hS_ac.continuousOn.mono (by rw [uIcc_of_le ht])
    have hq_cont : ContinuousOn (fun s ↦ α s / S s) (Icc a t) :=
      hα_cont.div hS_cont fun s hs ↦ (Real.sqrt_pos.mpr (hH_pos_and_le s hs).1).ne'
    refine hβ_int.norm.mono'
      ((hq_cont.aestronglyMeasurable measurableSet_Icc).mul hβ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hq_nn : 0 ≤ α s / √(H s) :=
      div_nonneg (hα_nn s hs) (Real.sqrt_nonneg _)
    have hq_le : α s / √(H s) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (hH_pos_and_le s hs).1)).mpr (hH_pos_and_le s hs).2
    rw [norm_mul, Real.norm_of_nonneg hq_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) hq_le
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht hint_S').mp ⟨hS_ac, hS_deriv⟩ t ⟨ht, le_rfl⟩
  have hSa_le : S a ≤ α a + ε := by
    have hSa_eq : S a = √(α a ^ 2 + ε ^ 2) := by simp [S, H]
    rw [hSa_eq, Real.sqrt_le_iff]
    exact ⟨by linarith [hα_nn a ⟨le_rfl, ht⟩], by nlinarith [hα_nn a ⟨le_rfl, ht⟩]⟩
  have hint_le : (∫ s in a..t, (α s / √(H s)) * β s) ≤ ∫ s in a..t, β s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_mono_ae (hint_S'.mono_set Ioc_subset_Icc_self)
      (hβ_int.mono_set Ioc_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ_nn] with s hs hβs
    have hs_icc : s ∈ Icc a t := Ioc_subset_Icc_self hs
    have hq_le : α s / √(H s) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (hH_pos_and_le s hs_icc).1)).mpr (hH_pos_and_le s hs_icc).2
    exact mul_le_of_le_one_left hβs hq_le
  linarith [(hH_pos_and_le t ⟨ht, le_rfl⟩).2, hftc]

/-- Time integrability of `s ↦ (eLpNorm (friedrichsComm n (v s) (u s)) 2 volume).toReal` on
`Icc a b` for continuous `u : ℝ → Lp ℂ 2 volume`. -/
private lemma integrableOn_eLpNorm_friedrichsComm
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L)
    {u : ℝ → Lp ℂ 2 (volume : Measure E)} (hu_cont : ContinuousOn u (Icc a b)) (n : ℕ) :
    IntegrableOn
      (fun s ↦ (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 (volume : Measure E)).toReal)
      (Icc a b) volume := by
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hslice : ∀ x : E, AEStronglyMeasurable
      (fun s ↦ friedrichsComm n (v s) (u s : E → ℂ) x) (volume.restrict (Icc a b)) := fun x ↦ by
    have hm1 : AEStronglyMeasurable
        (fun s ↦ -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x))
        (volume.restrict (Icc a b)) :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((((continuous_fderiv_mollifyFun_eval (mollifyBump one_pos n) volume x).comp_continuousOn
          hu_cont).aestronglyMeasurable measurableSet_Icc).prodMk
          (hv.aestronglyMeasurable x))).neg
    have hm2 : AEStronglyMeasurable
        (fun s ↦ ∫ y : E, (u s : E → ℂ) y *
          fderiv ℝ (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x : E → ℂ)
            y (v s y))
        (volume.restrict (Icc a b)) :=
      (integrableOn_convective_pairing hv hu_cont
        (mollifySchwartz (𝕜 := ℂ) (mollifyBump one_pos n) volume x)).1.aestronglyMeasurable
    refine (hm1.sub hm2).congr ?_
    filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
    rw [Pi.sub_apply, integral_mul_fderiv_mollifySchwartz_eq n hL0 hlip (u s) x]
    ring
  have hjoint : AEStronglyMeasurable
      (Function.uncurry fun s x ↦ friedrichsComm n (v s) (u s : E → ℂ) x)
      ((volume.restrict (Icc a b)).prod volume) :=
    aestronglyMeasurable_uncurry_of_ae_continuous hslice <| by
      filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
      exact continuous_friedrichsComm n hL0 hlip (u s)
  have hmeas_norm : AEStronglyMeasurable
      (fun s ↦ (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 (volume : Measure E)).toReal)
      (volume.restrict (Icc a b)) := by
    have hsqrt_m : AEStronglyMeasurable
        (fun s ↦ √(∫ x : E, ‖friedrichsComm n (v s) (u s : E → ℂ) x‖ ^ 2))
        (volume.restrict (Icc a b)) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable ((hjoint.norm.pow 2).integral_prod_right')
    refine hsqrt_m.congr ?_
    filter_upwards [hv.ae_nonneg, hv.ae_lipschitz] with s hL0 hlip
    have hm := (memLp_friedrichsComm_and_norm_le n hL0 hlip (u s)).1
    have heLp : eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume =
        ENNReal.ofReal
          ((∫ x : E, ‖friedrichsComm n (v s) (u s : E → ℂ) x‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
      simpa using hm.eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofNat_ne_top
    change √(∫ x : E, ‖friedrichsComm n (v s) (u s : E → ℂ) x‖ ^ 2) = _
    rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      Real.sqrt_eq_rpow]
    norm_num
  refine ((hv.integrableOn_bound.const_mul (friedrichsKernelConst E)).mul_const
    (max M_u 0)).mono' hmeas_norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hv.ae_nonneg, hv.ae_lipschitz]
    with s hs hL0 hlip
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (memLp_friedrichsComm_and_norm_le n hL0 hlip (u s)).2.trans
    (mul_le_mul_of_nonneg_left ((hM_u s hs).trans (le_max_left _ _))
      (mul_nonneg (friedrichsKernelConst_nonneg E) hL0))

/-- Integrability and vanishing as `k → ∞` of the cutoff annulus tail error integrated over
`Ioc a r`. -/
private lemma integrable_and_tendsto_cutoff_tail_err
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : ODE.IsCaratheodoryLipschitzOn v a b L)
    {u : ℝ → Lp ℂ 2 (volume : Measure E)} (hu_cont : ContinuousOn u (Icc a b))
    {C_χ : ℝ} (hCχ_nn : 0 ≤ C_χ) (n : ℕ) {r : ℝ} (hr : r ∈ Icc a b) :
    let err (k : ℕ) (s : ℝ) : ℝ :=
      (C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s)) *
        ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
          ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2
    (∀ k : ℕ, Integrable (err k) (volume.restrict (Ioc a r))) ∧
      Tendsto (fun k : ℕ ↦ ∫ s in Ioc a r, err k s) atTop (𝓝 0) := by
  let err (k : ℕ) (s : ℝ) : ℝ :=
    (C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s)) *
      ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
        ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  set U_max : ℝ := max M_u 0
  have hsub_ab : Ioc a r ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)
  have hjoint_sq : AEStronglyMeasurable
      (Function.uncurry fun s x ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2)
      ((volume.restrict (Icc a r)).prod volume) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun x ↦ ((((continuous_mollifyFun_eval (mollifyBump one_pos n) volume x).comp_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right hr.2))).norm.pow 2).aestronglyMeasurable
          measurableSet_Icc))
      (Eventually.of_forall fun s ↦
        ((contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).continuous.norm.pow 2))
  have herr_meas : ∀ k : ℕ, AEStronglyMeasurable (err k) (volume.restrict (Ioc a r)) := fun k ↦ by
    have hcoef_m : AEStronglyMeasurable
        (fun s ↦ C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s)) (volume.restrict (Icc a r)) :=
      aestronglyMeasurable_const.mul
        ((aestronglyMeasurable_const.mul ((IntegrableOn.mono_set hv.integrableOn_zero.norm
          (Icc_subset_Icc_right hr.2))).aestronglyMeasurable).add
          (aestronglyMeasurable_const.mul (hv.integrableOn_bound.mono_set
            (Icc_subset_Icc_right hr.2)).aestronglyMeasurable))
    have htail_m : AEStronglyMeasurable
        (fun s ↦ ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
          ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2)
        (volume.restrict (Icc a r)) :=
      (hjoint_sq.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_right'
    exact (hcoef_m.mul htail_m).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have herr_dom : Integrable
      (fun s ↦ C_χ * (‖v s 0‖ + 2 * L s) * U_max ^ 2) (volume.restrict (Ioc a r)) := by
    have hv0 := IntegrableOn.mono_set hv.integrableOn_zero.norm hsub_ab
    have hL := hv.integrableOn_bound.mono_set hsub_ab
    exact ((hv0.add (hL.const_mul 2)).const_mul C_χ).mul_const (U_max ^ 2)
  have herr_bound : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioc a r),
      ‖err k s‖ ≤ C_χ * (‖v s 0‖ + 2 * L s) * U_max ^ 2 := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub_ab hv.ae_nonneg] with s hs hL0
    have hs_ab : s ∈ Icc a b := hsub_ab hs
    obtain ⟨hint_sq, heq_sq⟩ := integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume (u s)
    have htail_nn : 0 ≤ ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
        ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have htail_le : (∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
          ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2) ≤
        U_max ^ 2 := by
      let m_us : Lp ℂ 2 (volume : Measure E) :=
        mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)
      calc (∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
              ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2)
          ≤ ∫ x : E, ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2 :=
            setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ = ‖m_us‖ ^ 2 := heq_sq
        _ ≤ U_max ^ 2 := sq_le_sq'
            (by linarith [norm_nonneg m_us, (le_max_right M_u 0 : 0 ≤ U_max)])
            ((norm_mollifyLp_le (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)).trans
              ((hM_u s hs_ab).trans (le_max_left _ _)))
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hcoef_le : C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s) ≤ C_χ * (‖v s 0‖ + 2 * L s) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_of_le_one_left (norm_nonneg _) hinv_le) _) hCχ_nn
    dsimp only [err]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) htail_nn)]
    exact mul_le_mul hcoef_le htail_le htail_nn (by positivity)
  refine ⟨fun k ↦ herr_dom.mono' (herr_meas k) (herr_bound k), ?_⟩
  have ht0 := tendsto_integral_of_dominated_convergence _ herr_meas herr_dom herr_bound <| by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab hv.ae_nonneg] with s _
    have htail0 : Tendsto
        (fun k : ℕ ↦ ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
          ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2)
        atTop (𝓝 0) := by
      have hint_sq := (integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume (u s)).1
      have heq_ind : ∀ k : ℕ,
          (∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
            ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2) =
            ∫ x : E, (ball (0 : E) ((k : ℝ) + 1))ᶜ.indicator
              (fun y ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u s) y‖ ^ 2) x :=
        fun k ↦ (integral_indicator isOpen_ball.measurableSet.compl).symm
      simp_rw [heq_ind]
      have ht_ind := tendsto_integral_of_dominated_convergence
        (fun x : E ↦ ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2)
        (fun k ↦ hint_sq.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl)
        hint_sq
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
          exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
        (Eventually.of_forall fun x ↦ by
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N₀] with k hk
          have hlt : ‖x‖ < (k : ℝ) + 1 := by
            have hk' : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          exact (indicator_of_notMem (not_not.mpr (mem_ball_zero_iff.mpr hlt)) _).symm)
      simpa using ht_ind
    have hcoef_t : Tendsto (fun k : ℕ ↦ C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s))
        atTop (𝓝 (C_χ * (0 * ‖v s 0‖ + 2 * L s))) :=
      tendsto_const_nhds.mul (((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _).add
        tendsto_const_nhds)
    simpa only [err, mul_zero] using hcoef_t.mul htail0
  simpa using ht0

/-- Mollified squared-norm energy inequality obtained by passing the spatial cutoff radius
`R = (k : ℝ) → ∞` at fixed mollification scale `n`. -/
private lemma norm_sq_mollifyLp_le_add_integral
    {v : ℝ → E → E} {a b : ℝ} {L M_F : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L)
    {a₀ : Lp ℂ 2 (volume : Measure E)} {u F : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu_init : u a = a₀) (hu_cont : ContinuousOn u (Icc a b))
    (hM_int : IntegrableOn M_F (Icc a b) volume)
    (hF_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖F s‖ ≤ M_F s)
    (hweak : ∀ t ∈ Icc a b, ∀ ψ : 𝓢(E, ℂ),
      IntervalIntegrable
        (fun s ↦ (∫ y : E, (u s : E → ℂ) y * fderiv ℝ (ψ : E → ℂ) y (v s y)) +
          ∫ y : E, (F s : E → ℂ) y * ψ y) volume a t ∧
      (∫ y : E, ((u t : E → ℂ) y - (a₀ : E → ℂ) y) * ψ y) =
        ∫ s in a..t,
          ((∫ y : E, (u s : E → ℂ) y * fderiv ℝ (ψ : E → ℂ) y (v s y)) +
            ∫ y : E, (F s : E → ℂ) y * ψ y))
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc a b) :
    ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u r)‖ ^ 2 ≤
      ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume a₀‖ ^ 2 +
      ∫ s in a..r,
        2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ *
          ((eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal + M_F s) := by
  obtain ⟨C_χ, hCχ_nn, hdχ⟩ := exists_fderiv_cutoffFun_uniform_bound (E := E)
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  set U_max : ℝ := max M_u 0
  have hslice := fun x : E ↦
    norm_sq_mollifyFun_sub_eq_intervalIntegral hv.toCaratheodory hu_init hu_cont hweak n hr x
  let β_n : ℝ → ℝ := fun s ↦
    (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal + M_F s
  have hβ_int : IntegrableOn β_n (Icc a b) volume :=
    (integrableOn_eLpNorm_friedrichsComm hv.toCaratheodory hu_cont n).add hM_int
  have h2αβ_int : IntegrableOn
      (fun s ↦ 2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ *
        β_n s)
      (Icc a r) volume := by
    have hα_c : ContinuousOn
        (fun s ↦ 2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖)
        (Icc a r) :=
      continuousOn_const.mul
        ((mollifyLp (F := ℂ) (p := 2) (mollifyBump one_pos n)
          ENNReal.ofNat_ne_top volume).continuous.norm.comp_continuousOn
          (hu_cont.mono (Icc_subset_Icc_right hr.2)))
    refine ((hβ_int.mono_set (Icc_subset_Icc_right hr.2)).norm.const_mul (2 * U_max)).mono'
      ((hα_c.aestronglyMeasurable measurableSet_Icc).mul
        (hβ_int.mono_set (Icc_subset_Icc_right hr.2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
      abs_of_nonneg
        (norm_nonneg (mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s))),
      ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_mollifyLp_le (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)).trans
        ((hM_u s ⟨hs.1, hs.2.trans hr.2⟩).trans (le_max_left M_u 0)))
      (zero_le_two : (0 : ℝ) ≤ 2)) (norm_nonneg (β_n s))
  let err (k : ℕ) (s : ℝ) : ℝ :=
    (C_χ * (((k : ℝ) + 1)⁻¹ * ‖v s 0‖ + 2 * L s)) *
      ∫ x in (ball (0 : E) ((k : ℝ) + 1))ᶜ,
        ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2
  obtain ⟨herr_int, herr_tendsto⟩ :=
    integrable_and_tendsto_cutoff_tail_err hv.toCaratheodory hu_cont hCχ_nn n hr
  have hk_ineq : ∀ k : ℕ,
      (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          ‖mollifyFun (mollifyBump one_pos n) volume (u r) x‖ ^ 2) -
        (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          ‖mollifyFun (mollifyBump one_pos n) volume a₀ x‖ ^ 2) ≤
      (∫ s in Ioc a r, err k s) +
        ∫ s in a..r,
          2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ * β_n s :=
    fun k ↦ by
    have hR : 0 < (k : ℝ) + 1 := by positivity
    have hi_r : Integrable (fun x : E ↦ cutoffFun ((k : ℝ) + 1) x *
        ‖mollifyFun (mollifyBump one_pos n) volume (u r) x‖ ^ 2) volume :=
      ((contDiff_cutoffFun _).continuous.mul
        ((contDiff_mollifyFun (mollifyBump one_pos n) volume
          (u r)).continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_cutoffFun hR.ne').mul_right
    have hi_0 : Integrable (fun x : E ↦ cutoffFun ((k : ℝ) + 1) x *
        ‖mollifyFun (mollifyBump one_pos n) volume a₀ x‖ ^ 2) volume :=
      ((contDiff_cutoffFun _).continuous.mul
        ((contDiff_mollifyFun (mollifyBump one_pos n) volume
          a₀).continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_cutoffFun hR.ne').mul_right
    have hprod := integrable_cutoff_energy_integrand hv.toCaratheodory hu_cont hM_int hF_norm
      n hR hr (fun x ↦ (hslice x).1)
    have hlhs : (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
            ‖mollifyFun (mollifyBump one_pos n) volume (u r) x‖ ^ 2) -
          (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
            ‖mollifyFun (mollifyBump one_pos n) volume a₀ x‖ ^ 2) =
        ∫ s in Ioc a r, ∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
              friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ) := by
      rw [← integral_sub hi_r hi_0]
      have hcongr : (∫ x : E, (cutoffFun ((k : ℝ) + 1) x *
              ‖mollifyFun (mollifyBump one_pos n) volume (u r) x‖ ^ 2 -
            cutoffFun ((k : ℝ) + 1) x *
              ‖mollifyFun (mollifyBump one_pos n) volume a₀ x‖ ^ 2)) =
          ∫ x : E, ∫ s in a..r, cutoffFun ((k : ℝ) + 1) x *
            (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
              -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
                friedrichsComm n (v s) (u s : E → ℂ) x +
                mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← mul_sub, (hslice x).2, ← intervalIntegral.integral_const_mul]
      rw [hcongr, ← intervalIntegral_integral_swap hprod, intervalIntegral.integral_of_le hr.1]
    rw [hlhs, intervalIntegral.integral_of_le hr.1,
      ← integral_add (herr_int k) (h2αβ_int.mono_set Ioc_subset_Icc_self)]
    have hprod_ioc : Integrable
        (Function.uncurry fun s x ↦ cutoffFun ((k : ℝ) + 1) x *
          (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
              friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ))
        ((volume.restrict (Ioc a r)).prod volume) := by
      rwa [uIoc_of_le hr.1] at hprod
    refine integral_mono_ae hprod_ioc.integral_prod_left
      ((herr_int k).add (h2αβ_int.mono_set Ioc_subset_Icc_self)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
      (((hv.toCaratheodory.ae_nonneg.and hv.toCaratheodory.ae_lipschitz).and
        hv.ae_isWeakDivergenceFreeOn).and hF_norm)] with s ⟨⟨⟨hL0, hlip⟩, hdiv⟩, hFs⟩
    have hv_c : Continuous (v s) :=
      (LipschitzWith.of_dist_le_mul (K := (L s).toNNReal) fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hlip x y).continuous
    have hi_conv : Integrable (fun x : E ↦ cutoffFun ((k : ℝ) + 1) x *
        (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
          -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x)⟫_ℝ)) volume :=
      ((contDiff_cutoffFun _).continuous.mul <| continuous_const.mul <|
        (contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).continuous.inner
          ((((contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).of_le
            (by simp)).continuous_fderiv one_ne_zero).clm_apply hv_c).neg
        ).integrable_of_hasCompactSupport (hasCompactSupport_cutoffFun hR.ne').mul_right
    have hi_rem : Integrable (fun x : E ↦ 2 * (cutoffFun ((k : ℝ) + 1) x *
        ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
          -friedrichsComm n (v s) (u s : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)) volume :=
      (continuous_const.mul <| (contDiff_cutoffFun _).continuous.mul <|
        (contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)).continuous.inner
          ((continuous_friedrichsComm n hL0 hlip (u s)).neg.add
            (contDiff_mollifyFun (mollifyBump one_pos n) volume
              (F s)).continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_cutoffFun hR.ne').mul_right.mul_left
    have hsplit : (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
              friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ)) =
        (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          (2 * ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x)⟫_ℝ)) +
        2 * ∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ := by
      rw [← integral_const_mul, ← integral_add hi_conv hi_rem]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have heq_z : -fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x) -
            friedrichsComm n (v s) (u s : E → ℂ) x +
            mollifyFun (mollifyBump one_pos n) volume (F s) x =
          (-fderiv ℝ (mollifyFun (mollifyBump one_pos n) volume (u s)) x (v s x)) +
            (-friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x) := by abel
      rw [heq_z, inner_add_right]; ring
    have hibp := integral_cutoff_inner_fderiv_eq (contDiff_cutoffFun ((k : ℝ) + 1))
      (hasCompactSupport_cutoffFun hR.ne')
      (contDiff_mollifyFun (mollifyBump one_pos n) volume (u s)) hv_c hdiv
    have hw_bound : ∀ x : E, ‖v s x‖ ≤ ‖v s 0‖ + L s * ‖x‖ := fun x ↦ by
      calc ‖v s x‖ = ‖(v s x - v s 0) + v s 0‖ := by abel_nf
        _ ≤ ‖v s x - v s 0‖ + ‖v s 0‖ := norm_add_le _ _
        _ ≤ L s * ‖x - 0‖ + ‖v s 0‖ := add_le_add_left (hlip x 0) _
        _ = ‖v s 0‖ + L s * ‖x‖ := by rw [sub_zero, add_comm]
    have htail := abs_integral_fderiv_cutoffFun_mul_norm_sq_le hR
      (integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume (u s)).1
      (norm_nonneg (v s 0)) hL0 hw_bound hCχ_nn (hdχ hR)
    have hcs := norm_integral_cutoff_inner_comm_add_le n ((k : ℝ) + 1) hL0 hlip (u s) (F s)
    rw [hsplit, hibp]
    have h1 : (∫ x : E, fderiv ℝ (cutoffFun ((k : ℝ) + 1)) x (v s x) *
          ‖mollifyFun (mollifyBump one_pos n) volume (u s) x‖ ^ 2) ≤ err k s :=
      (le_abs_self _).trans htail
    have h2 : 2 * (∫ x : E, cutoffFun ((k : ℝ) + 1) x *
          ⟪mollifyFun (mollifyBump one_pos n) volume (u s) x,
            -friedrichsComm n (v s) (u s : E → ℂ) x +
              mollifyFun (mollifyBump one_pos n) volume (F s) x⟫_ℝ) ≤
        2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ * β_n s := by
      calc 2 * _ ≤
            2 * (‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ *
              ((eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal + ‖F s‖)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) zero_le_two
        _ ≤ 2 * ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u s)‖ *
              β_n s := by
            dsimp only [β_n]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add_right hFs _) (norm_nonneg _)) zero_le_two
    linarith
  have hr_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht_r := tendsto_integral_cutoffFun_mul_norm_sq
    (contDiff_mollifyFun (mollifyBump one_pos n) volume (u r)).continuous.aestronglyMeasurable
    (integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume (u r)).1 hr_tendsto
  rw [(integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume (u r)).2] at ht_r
  have ht_0 := tendsto_integral_cutoffFun_mul_norm_sq
    (contDiff_mollifyFun (mollifyBump one_pos n) volume a₀).continuous.aestronglyMeasurable
    (integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume a₀).1 hr_tendsto
  rw [(integral_norm_sq_mollifyFun (mollifyBump one_pos n) volume a₀).2] at ht_0
  have hlim := le_of_tendsto_of_tendsto (ht_r.sub ht_0)
    (herr_tendsto.add tendsto_const_nhds) (Eventually.of_forall hk_ineq)
  linarith

/-! ### Inhomogeneous Friedrichs Duhamel Inequality and Homogeneous $L^2$ Uniqueness -/

/-- **Inhomogeneous Friedrichs $L^2$ energy / Duhamel inequality**: if `v` is incompressible
$L^1$-Carathéodory–Lipschitz on `[a, b]` and `u : ℝ → Lp ℂ 2 volume` satisfies the weak
inhomogeneous transport identity $\partial_t u + (v \cdot \nabla) u = F$ on `[a, b]` with initial
datum `a₀`, continuous trajectory `u`, and forcing bound `‖F s‖ ≤ M_F s` a.e. on `Icc a b` for an
integrable scalar weight `M_F` (without requiring Bochner measurability of `F`), then
`‖u t‖ ≤ ‖a₀‖ + ∫ s in a..t, M_F s` for every `t ∈ Icc a b`. -/
theorem IsIncompressibleCaratheodoryOn.norm_le_add_integral_of_inhomogeneousWeakTransport
    {v : ℝ → E → E} {a b : ℝ} {L M_F : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L)
    {a₀ : Lp ℂ 2 (volume : Measure E)} {u F : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu_init : u a = a₀) (hu_cont : ContinuousOn u (Icc a b))
    (hM_int : IntegrableOn M_F (Icc a b) volume)
    (hF_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖F s‖ ≤ M_F s)
    (hweak : ∀ t ∈ Icc a b, ∀ ψ : 𝓢(E, ℂ),
      IntervalIntegrable
        (fun s ↦ (∫ x : E, (u s : E → ℂ) x * fderiv ℝ (ψ : E → ℂ) x (v s x)) +
          ∫ x : E, (F s : E → ℂ) x * ψ x) volume a t ∧
      (∫ x : E, ((u t : E → ℂ) x - (a₀ : E → ℂ) x) * ψ x) =
        ∫ s in a..t,
          ((∫ x : E, (u s : E → ℂ) x * fderiv ℝ (ψ : E → ℂ) x (v s x)) +
            ∫ x : E, (F s : E → ℂ) x * ψ x)) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ ‖a₀‖ + ∫ s in a..t, M_F s := by
  intro t ht
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hn_ineq : ∀ n : ℕ,
      ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u t)‖ ≤
        ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume a₀‖ +
          (∫ s in Ioc a t, (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal) +
          ∫ s in a..t, M_F s := fun n ↦ by
    let α_n : ℝ → ℝ := fun r ↦
      ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u r)‖
    let β_n : ℝ → ℝ := fun s ↦
      (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal + M_F s
    have hR_int := (integrableOn_eLpNorm_friedrichsComm hv.toCaratheodory hu_cont n).mono_set
      (Icc_subset_Icc_right ht.2)
    have hM_sub := hM_int.mono_set (Icc_subset_Icc_right ht.2)
    have hβ_nn : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ β_n s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hF_norm]
        with s hFs
      exact add_nonneg ENNReal.toReal_nonneg ((norm_nonneg _).trans hFs)
    have hgron := le_add_integral_of_sq_le_add_two_mul_integral (α := α_n) (β := β_n) ht.1
      ((mollifyLp (F := ℂ) (p := 2) (mollifyBump one_pos n)
        ENNReal.ofNat_ne_top volume).continuous.norm.comp_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right ht.2)))
      (fun _ _ ↦ norm_nonneg _) (hR_int.add hM_sub) hβ_nn
      (fun r hr ↦ by
        have hsq := norm_sq_mollifyLp_le_add_integral hv hu_init hu_cont hM_int hF_norm hweak
          n ⟨hr.1, hr.2.trans ht.2⟩
        simpa only [α_n, β_n, hu_init] using hsq)
    have hsplit : (∫ s in a..t, β_n s) =
        (∫ s in Ioc a t, (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal) +
          ∫ s in a..t, M_F s := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hR_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hM_sub),
        intervalIntegral.integral_of_le ht.1]
    change ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u t)‖ ≤
        ‖mollifyLp (mollifyBump one_pos n) ENNReal.ofNat_ne_top volume (u a)‖ +
          ∫ s in a..t, β_n s at hgron
    rw [hu_init, hsplit] at hgron
    linarith
  have hcomm_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ s in Ioc a t,
        (eLpNorm (friedrichsComm n (v s) (u s : E → ℂ)) 2 volume).toReal)
      atTop (𝓝 0) := by
    have hdom : Integrable
        (fun s ↦ friedrichsKernelConst E * L s * max M_u 0) (volume.restrict (Ioc a t)) :=
      ((hv.toCaratheodory.integrableOn_bound.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).const_mul
        (friedrichsKernelConst E)).mul_const (max M_u 0)
    have ht0 := tendsto_integral_of_dominated_convergence
      (fun s ↦ friedrichsKernelConst E * L s * max M_u 0)
      (fun n ↦ ((integrableOn_eLpNorm_friedrichsComm hv.toCaratheodory hu_cont n).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable)
      hdom
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
            (hv.toCaratheodory.ae_nonneg.and hv.toCaratheodory.ae_lipschitz)]
          with s hs ⟨hL0, hlip⟩
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (memLp_friedrichsComm_and_norm_le n hL0 hlip (u s)).2.trans
          (mul_le_mul_of_nonneg_left ((hM_u s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _))
            (mul_nonneg (friedrichsKernelConst_nonneg E) hL0)))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          ((hv.toCaratheodory.ae_nonneg.and hv.toCaratheodory.ae_lipschitz).and
            hv.ae_isWeakDivergenceFreeOn)] with s ⟨⟨hL0, hlip⟩, hdiv⟩
        exact tendsto_eLpNorm_friedrichsComm_zero hL0 hlip hdiv (u s))
    simpa using ht0
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_mollifyLp (tendsto_rOut_mollifyBump (E := E) one_pos)
      ENNReal.ofNat_ne_top volume (u t)).norm
    (((tendsto_mollifyLp (tendsto_rOut_mollifyBump (E := E) one_pos)
      ENNReal.ofNat_ne_top volume a₀).norm.add hcomm_tendsto).add tendsto_const_nhds)
    (Eventually.of_forall hn_ineq)
  linarith

/-- **Homogeneous Friedrichs $L^2$ uniqueness at zero**: any weak $L^2$ transport solution `u` on
`[a, b]` with zero initial datum vanishes identically on `Icc a b`. -/
theorem IsIncompressibleCaratheodoryOn.eq_zero_of_isWeakTransportSolutionOn_zero
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L)
    {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsWeakTransportSolutionOn v 0 a b u) :
    ∀ t ∈ Icc a b, u t = 0 := by
  have hnorm := hv.norm_le_add_integral_of_inhomogeneousWeakTransport (M_F := fun _ ↦ 0)
    (F := fun _ ↦ 0) hu.initial hu.continuousOn (integrableOn_zero (μ := volume))
    (Eventually.of_forall fun _ ↦ by simp) fun t ht ψ ↦ by
      have h0 : ∫ x : E, ((0 : Lp ℂ 2 volume) : E → ℂ) x * ψ x = 0 := by
        have hae : (fun x : E ↦ ((0 : Lp ℂ 2 volume) : E → ℂ) x * ψ x) =ᵐ[volume]
            fun _ : E ↦ (0 : ℂ) := by
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
          rw [hx, Pi.zero_apply, zero_mul]
        rw [integral_congr_ae hae, integral_zero]
      simp_rw [h0, add_zero]
      exact ⟨hu.intervalIntegrable ht ψ, hu.weak_eq ht ψ⟩
  intro t ht
  exact norm_le_zero_iff.mp ((hnorm t ht).trans_eq (by simp))

/-- **Exact Lagrangian identification (`\label{thm:pde-besov-transport-estimate}`(a))**: every weak
$L^2$ solution `u` of $\partial_t u + (v \cdot \nabla) u = 0$ on `[a, b]` with initial datum `a₀`
coincides on `Icc a b` with the characteristic pullback evolution `hv.transportEvolution a₀`. -/
theorem IsIncompressibleCaratheodoryOn.eq_transportEvolution_of_isWeakTransportSolutionOn
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L)
    {a₀ : Lp ℂ 2 (volume : Measure E)} {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsWeakTransportSolutionOn v a₀ a b u) :
    ∀ t ∈ Icc a b, u t = hv.transportEvolution a₀ t := by
  have hchar := hv.isWeakTransportSolutionOn_transportEvolution a₀
  let w : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ u s - hv.transportEvolution a₀ s
  have hw_sol : IsWeakTransportSolutionOn v 0 a b w := by
    rw [isWeakTransportSolutionOn_iff]
    refine ⟨hv.le, by simp [w, hu.initial], hu.continuousOn.sub hchar.continuousOn,
      fun t ht ψ ↦ ?_⟩
    obtain ⟨hw_int, _, _, _, hall_w⟩ :=
      integrableOn_convective_pairing hv.toCaratheodory (hu.continuousOn.sub hchar.continuousOn) ψ
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hw_int.mono_set (Icc_subset_Icc_right ht.2)), ?_⟩
    have hi_u : Integrable (fun x : E ↦ ((u t : E → ℂ) x - (a₀ : E → ℂ) x) * ψ x) volume :=
      memLp_one_iff_integrable.mp (((Lp.memLp (u t)).sub (Lp.memLp a₀)).mul (ψ.memLp 2 volume))
    have hi_c : Integrable (fun x : E ↦
        ((hv.transportEvolution a₀ t : E → ℂ) x - (a₀ : E → ℂ) x) * ψ x) volume :=
      memLp_one_iff_integrable.mp
        (((Lp.memLp (hv.transportEvolution a₀ t)).sub (Lp.memLp a₀)).mul (ψ.memLp 2 volume))
    have hlhs : (∫ x : E, ((w t : E → ℂ) x - ((0 : Lp ℂ 2 volume) : E → ℂ) x) * ψ x) =
        (∫ x : E, ((u t : E → ℂ) x - (a₀ : E → ℂ) x) * ψ x) -
          ∫ x : E, ((hv.transportEvolution a₀ t : E → ℂ) x - (a₀ : E → ℂ) x) * ψ x := by
      rw [← integral_sub hi_u hi_c]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u t) (hv.transportEvolution a₀ t),
        Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hsub h0
      dsimp only [w]
      rw [hsub, h0, Pi.sub_apply, Pi.zero_apply]
      ring
    rw [hlhs, hu.weak_eq ht ψ, hchar.weak_eq ht ψ,
      ← intervalIntegral.integral_sub (hu.intervalIntegrable ht ψ) (hchar.intervalIntegrable ht ψ)]
    refine Eq.symm (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hall_w] with s hsw hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hs_ab : s ∈ Icc a b := ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩
    rw [← integral_sub (hsw hs_ab (u s)).1 (hsw hs_ab (hv.transportEvolution a₀ s)).1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u s) (hv.transportEvolution a₀ s)] with x hx
    dsimp only [w]
    rw [hx, Pi.sub_apply, sub_mul]
  intro t ht
  exact sub_eq_zero.mp (hv.eq_zero_of_isWeakTransportSolutionOn_zero hw_sol t ht)

/-- **Conservation of the $L^2$ norm (`\label{thm:pde-besov-transport-estimate}`(a))**: every weak
$L^2$ transport solution `u` on `[a, b]` driven by an incompressible $L^1$-Carathéodory–Lipschitz
velocity field preserves `‖u t‖ = ‖a₀‖` for all `t ∈ Icc a b`. -/
theorem IsIncompressibleCaratheodoryOn.norm_eq_initial_of_isWeakTransportSolutionOn
    {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ}
    (hv : IsIncompressibleCaratheodoryOn v a b L)
    {a₀ : Lp ℂ 2 (volume : Measure E)} {u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsWeakTransportSolutionOn v a₀ a b u) :
    ∀ t ∈ Icc a b, ‖u t‖ = ‖a₀‖ := fun t ht ↦ by
  rw [hv.eq_transportEvolution_of_isWeakTransportSolutionOn hu t ht,
    hv.norm_transportEvolution_of_mem a₀ ht]

/-- **Vishik–Cobb–Fanelli logarithmic Besov transport estimate
(`\label{thm:pde-besov-transport-estimate}`(b) / `\label{Key Besov estimate}`)**: there exists a
constant `C > 0`, depending only on `E` and the Littlewood–Paley bump `φ`, such that for every
`1 ≤ r ≤ ∞`, every incompressible $L^1$-Carathéodory–Lipschitz velocity field `v` on `[a, b]` with
weight `L`, every `a₀ ∈ L²(E; ℂ) ∩ B^0_{∞, r}(E; ℂ)`, and every weak $L^2$ transport solution
`a_sol` on `[a, b]` with initial datum `a₀`, at each `t ∈ Icc a b` the state `a_sol t` belongs to
`B^0_{∞, r}(E; ℂ)` with `‖u_t‖ ≤ C * ‖u₀‖ * (1 + ∫ τ in a..t, L τ)`. -/
theorem besov_transport_estimate (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] {v : ℝ → E → E} {a b : ℝ} {L : ℝ → ℝ},
      IsIncompressibleCaratheodoryOn v a b L →
      ∀ (a₀ : Lp ℂ 2 (volume : Measure E)) (u₀ : TauCeti.BesovSpace ℂ φ 0 ∞ r)
        {a_sol : ℝ → Lp ℂ 2 (volume : Measure E)},
        u₀.toDistr = (a₀ : 𝓢'(E, ℂ)) →
        IsWeakTransportSolutionOn v a₀ a b a_sol →
        ∀ t ∈ Icc a b, ∃ u_t : TauCeti.BesovSpace ℂ φ 0 ∞ r,
          u_t.toDistr = (a_sol t : 𝓢'(E, ℂ)) ∧
          ‖u_t‖ ≤ C * ‖u₀‖ * (1 + ∫ τ in a..t, L τ) := by
  obtain ⟨C, hC, hcomp⟩ := besov_comp_measurePreserving_exp_norm_le (F := ℂ) φ
  refine ⟨C, hC, fun {r} _ {v a b L} hv a₀ u₀ {a_sol} hu₀ ha_sol t ht ↦ ?_⟩
  have hV_nn : 0 ≤ ∫ τ in a..t, L τ := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hv.toCaratheodory.ae_nonneg)
  obtain ⟨u_t, hut_dist, hut_norm⟩ := hcomp (hv.flowEquiv ht) hV_nn
    (hv.lipschitzWith_flowEquiv ht) (hv.lipschitzWith_flowEquiv_symm ht)
    (hv.measurePreserving_flowEquiv ht) (hv.measurePreserving_flowEquiv_symm ht) a₀ u₀ hu₀
  have hsol_eq : a_sol t =
      Lp.compMeasurePreserving (hv.flowEquiv ht).symm (hv.measurePreserving_flowEquiv_symm ht) a₀ :=
    (hv.eq_transportEvolution_of_isWeakTransportSolutionOn ha_sol t ht).trans
      (hv.transportEvolution_of_mem a₀ ht)
  exact ⟨u_t, hut_dist.trans (congrArg _ hsol_eq.symm), hut_norm⟩

end FriedrichsUniqueness

/-! ### Non-Vacuity Witness on $\mathbb{R}^2$: Planar Couette Shear Besov Transport -/

section PlanarShearBesovWitness

/-- **Positive transport witness (`\label{prop:pde-besov-transport-witnesses}`(a))**: on
`ℝ² = EuclideanSpace ℝ (Fin 2)`, for every `0 ≤ T`, every Littlewood–Paley bump `φ`, and every
`1 ≤ r ≤ ∞`, the planar Couette shear field `(t, x) ↦ planarShearVelocity id x = (x₁, 0)` admits an
explicit nonzero initial datum `a₀ ∈ L²(ℝ²; ℂ)` with `u₀ ∈ B^0_{∞, r}(ℝ²; ℂ)` and a nonzero weak
$L^2$ transport solution `a_sol` on `[0, T]` conserving `‖a_sol t‖ = ‖a₀‖` and satisfying the
linear-in-time Besov bound `‖u_t‖ ≤ C * ‖u₀‖ * (1 + t)`. -/
theorem exists_planarShear_weakTransport_and_besov_bound
    {T : ℝ} (hT : 0 ≤ T) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    ∃ (C : ℝ) (a₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (u₀ : TauCeti.BesovSpace ℂ φ 0 ∞ r)
      (a_sol : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      0 < C ∧ a₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      u₀.toDistr = (a₀ : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) ∧
      IsWeakTransportSolutionOn (fun _ x ↦ planarShearVelocity id x) a₀ 0 T a_sol ∧
      (∀ t ∈ Icc 0 T, a_sol t ≠ 0 ∧ ‖a_sol t‖ = ‖a₀‖ ∧
        ∃ u_t : TauCeti.BesovSpace ℂ φ 0 ∞ r,
          u_t.toDistr = (a_sol t : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) ∧
          u_t ≠ 0 ∧ ‖u_t‖ ≤ C * ‖u₀‖ * (1 + t)) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  obtain ⟨C, hC, hbesov⟩ := besov_transport_estimate (E := E₂) φ
  let χ : ContDiffBump (0 : E₂) :=
    { rIn := φ.rIn / 2
      rOut := φ.rIn
      rIn_pos := half_pos φ.rIn_pos
      rIn_lt_rOut := half_lt_self φ.rIn_pos }
  let ψ_freq : 𝓢(E₂, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hψ0 : ψ_freq 0 = 1 := by
    change ((χ 0 : ℝ) : ℂ) = 1
    rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le), Complex.ofReal_one]
  let f : 𝓢(E₂, ℂ) := 𝓕⁻ ψ_freq
  have hFf : 𝓕 f = ψ_freq := FourierTransform.fourier_fourierInv_eq ψ_freq
  let a₀ : Lp ℂ 2 (volume : Measure E₂) := f.toLp 2 volume
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha0
    have hae0 : (f : E₂ → ℂ) =ᵐ[volume] 0 := by
      have hc : (f.toLp 2 volume : E₂ → ℂ) =ᵐ[volume] 0 := by
        change (a₀ : E₂ → ℂ) =ᵐ[volume] 0
        rw [ha0]
        exact Lp.coeFn_zero ℂ 2 volume
      exact (f.coeFn_toLp 2 volume).symm.trans hc
    have hf0 : f = 0 := by
      ext x
      exact congrFun ((f.continuous.ae_eq_iff_eq volume continuous_zero).mp hae0) x
    have hψ_zero : ψ_freq 0 = 0 := by
      rw [← hFf, hf0, FourierTransform.fourier_zero]
      rfl
    exact one_ne_zero (hψ0.symm.trans hψ_zero)
  have hf_supp : ∀ ξ : E₂, 𝓕 f ξ ≠ 0 → ‖ξ‖ ≤ φ.rIn := fun ξ hξ ↦ by
    rw [hFf] at hξ
    have hχ_ne : χ ξ ≠ 0 := fun h0 ↦ hξ (by change ((χ ξ : ℝ) : ℂ) = 0; simp [h0])
    have hmem : ξ ∈ Function.support χ := hχ_ne
    rw [χ.support_eq, mem_ball_zero_iff] at hmem
    exact hmem.le
  obtain ⟨u₀, hu₀_f, _⟩ :=
    TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq_of_norm_le (p := ∞) (q := r) (s := 0) f
      hf_supp
  have hu₀_dist : u₀.toDistr = (a₀ : 𝓢'(E₂, ℂ)) :=
    hu₀_f.trans (Lp.toTemperedDistribution_toLp_eq f).symm
  have hne_of_dist : ∀ {g : Lp ℂ 2 (volume : Measure E₂)} {v : TauCeti.BesovSpace ℂ φ 0 ∞ r},
      g ≠ 0 → v.toDistr = (g : 𝓢'(E₂, ℂ)) → v ≠ 0 := fun {g v} hg hvg hv0 ↦ by
    apply hg
    refine LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp [← hvg, hv0]
  have hv_shear := isIncompressibleCaratheodoryOn_planarShear hT
  let a_sol : ℝ → Lp ℂ 2 (volume : Measure E₂) := hv_shear.transportEvolution a₀
  have hsol : IsWeakTransportSolutionOn (fun _ x ↦ planarShearVelocity id x) a₀ 0 T a_sol :=
    hv_shear.isWeakTransportSolutionOn_transportEvolution a₀
  refine ⟨C, a₀, u₀, a_sol, hC, ha₀_ne, hne_of_dist ha₀_ne hu₀_dist, hu₀_dist, hsol,
    fun t ht ↦ ?_⟩
  have hnorm_t : ‖a_sol t‖ = ‖a₀‖ :=
    hv_shear.norm_eq_initial_of_isWeakTransportSolutionOn hsol t ht
  have hat_ne : a_sol t ≠ 0 := fun h0 ↦ ha₀_ne (norm_eq_zero.mp (by rw [← hnorm_t, h0, norm_zero]))
  obtain ⟨u_t, hut_dist, hut_norm⟩ := hbesov hv_shear a₀ u₀ hu₀_dist hsol t ht
  have hint_t : (∫ τ in (0 : ℝ)..t, (1 : ℝ)) = t := by simp
  rw [hint_t] at hut_norm
  exact ⟨hat_ne, hnorm_t, u_t, hut_dist, hne_of_dist hat_ne hut_dist, hut_norm⟩

end PlanarShearBesovWitness

end TauCeti.PDE

end
