/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PeriodicElectricStress
public import PaperLib.Analysis.KineticTransport.PeriodicStrainEnergy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kinetic Pairing Evolution and Brenier's Periodic Modulated Energy Identity

In Lean with standard axioms, the kinetic momentum-pairing and reference-velocity evolution
identities and Brenier's exact modulated energy identity comparing classical periodic
Vlasov–Poisson solutions (`KineticTransport.IsPeriodicVlasovPoissonOn`) against classical periodic
pressureless Euler–Poisson solutions (`KineticTransport.IsPeriodicPressurelessEPOn`) on $[0, L]^d$:

1. **Kinetic pairing evolution**: `KineticTransport.hasDerivWithinAt_periodicBox_momentum_pairing`
   and `KineticTransport.hasDerivWithinAt_periodicBox_kinetic_ref`.
2. **Brenier's modulated energy identity**:
   `KineticTransport.hasDerivWithinAt_periodicModulatedEnergy`, proving
   $$\frac{d}{dt}\Big|_I \mathcal{H}(t) =
     -\int_{[0, L]^d}\int_{\mathbb{R}^d} \langle d(u_e)(v - u_e), v - u_e\rangle\, f\, dv\, dx
     + \int_{[0, L]^d} \Bigl(\langle d(u_e)\delta E, \delta E\rangle -
       \frac{1}{2}(\nabla \cdot u_e)\|\delta E\|^2\Bigr)\, dx.$$

## Main declarations

* `KineticTransport.spatialLaplacian_sub`.
* `KineticTransport.hasDerivWithinAt_periodicBox_momentum_pairing`,
  `KineticTransport.hasDerivWithinAt_periodicBox_kinetic_ref`.
* `KineticTransport.hasDerivWithinAt_periodicModulatedEnergy`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Linearity of Spatial Laplacian and Kinetic Pairing Evolution -/

section KineticEvolution

/-- Subtraction linearity of `spatialLaplacian` for $C^2$ potentials. -/
theorem spatialLaplacian_sub {d : ℕ} {φ ψ : Ed(d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : Ed(d)) :
    spatialLaplacian d (fun y ↦ φ y - ψ y) x =
      spatialLaplacian d φ x - spatialLaplacian d ψ x := by
  simp only [spatialLaplacian_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ φ z - ψ z) y (EuclideanSpace.single i 1)) =
      fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1) -
        fderiv ℝ ψ y (EuclideanSpace.single i 1) := funext fun y ↦ by
    rw [fderiv_fun_sub (hφ.differentiable (by norm_num) y) (hψ.differentiable (by norm_num) y)]
    rfl
  have hφ_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_spatialGrad hφ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable
      one_ne_zero x
  have hψ_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_spatialGrad hψ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable
      one_ne_zero x
  rw [h1, fderiv_fun_sub hφ_i hψ_i]
  rfl

/-- Time derivative of the periodic momentum pairing
$\int_{[0, L]^d} \langle J(s, x), u_e(s, x)\rangle\, dx$ along a classical
`IsPeriodicVlasovPoissonOn` solution and periodic $C^1$ velocity field $u_e$. -/
theorem hasDerivWithinAt_periodicBox_momentum_pairing {d : ℕ} {L : ℝ} (hL : 0 < L)
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {u_e : ℝ → Ed(d) → Ed(d)}
    (hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ u_e p.1 p.2) (I ×ˢ univ))
    (hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u_e p.1 p.2) (t, x))
    (hu_per : ∀ t ∈ I, IsBoxPeriodic d L (u_e t)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f s x, u_e s x⟫)
      (∫ x in periodicBox d L,
        ((∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) +
          vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫ +
          ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫)) I t := by
  by_cases hI_nt : I.Nontrivial
  · have hK := isCompact_periodicBox d L
    have hJ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMomentumDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      have hcoord : ∀ i : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ vlasovMomentumDensity d f p.1 p.2 i) (I ×ˢ univ) := fun i ↦ by
        have hg_mul : ContinuousOn (fun p : ℝ × Ed(d) × Ed(d) ↦ p.2.2 i * f p.1 p.2.1 p.2.2)
            (I ×ˢ univ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuous_snd.comp continuous_snd)).continuousOn.mul vp.hf_cd.continuousOn
        have hc := continuousOn_integral_vel_of_compactSupport
          (g := fun s x v ↦ v i * f s x v) vp.hI_conv hg_mul
          (fun K hKI hKc ↦ by
            obtain ⟨R, hR, hRs⟩ := vp.hf_supp K hKI hKc
            exact ⟨R, hR, fun s hs x v hv ↦ by simp [hRs s hs x v hv]⟩)
        refine hc.congr fun p hp ↦ ?_
        exact vlasovMomentumDensity_coord d f p.1 p.2 (integrable_vel_of_vp vp hp.1 p.2).2.1 i
      let eE := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv
      exact eE.continuous.comp_continuousOn (continuousOn_pi.mpr hcoord)
    have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      simpa [vlasovMacroscopicDensity_def] using
        continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
    have hgrad_cont := continuousOn_spatialGrad_of_vp vp hI_nt
    have hdt_u_cont := continuousOn_time_deriv_vec_c1 vp.hI_conv hI_nt hu_cd hu_diff
    have hM_deriv : ∀ i : Fin d, ContinuousOn
        (fun p : ℝ × Ed(d) ↦ ∑ j : Fin d,
          fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2 (EuclideanSpace.single j 1))
        (I ×ˢ univ) := fun i ↦ by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v i * v j)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
        (EuclideanSpace.single j 1)).congr fun p _ ↦ ?_
      simp [vlasovMomentumFlux_apply]
    have hM_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦
        ∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2
          (EuclideanSpace.single j 1) +
          vlasovMacroscopicDensity d f p.1 p.2 * (-spatialGrad d (φ p.1) p.2 i)) * u_e p.1 p.2 i)
        (I ×ˢ univ) := by
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      have hterm : ContinuousOn (fun p : ℝ × Ed(d) ↦
          (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f p.1 p.2 * (-spatialGrad d (φ p.1) p.2 i))) (I ×ˢ univ) :=
        (hM_deriv i).neg.add (hρ_cont.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hgrad_cont.neg))
      exact hterm.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu_cd.continuousOn)
    have hg'_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦
        (∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f p.1 y i j) p.2
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f p.1 p.2 * (-spatialGrad d (φ p.1) p.2 i)) *
              u_e p.1 p.2 i) +
          ⟪vlasovMomentumDensity d f p.1 p.2, deriv (fun s ↦ u_e s p.2) p.1⟫) (I ×ˢ univ) :=
      hM_cont.add (hJ_cont.inner hdt_u_cont)
    have hg_deriv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
        (fun r ↦ ⟪vlasovMomentumDensity d f r x, u_e r x⟫)
        ((∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f s y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f s x * (-spatialGrad d (φ s) x i)) * u_e s x i) +
          ⟪vlasovMomentumDensity d f s x, deriv (fun r ↦ u_e r x) s⟫) I s := by
      intro s hs x
      have hJ_d : HasDerivWithinAt (fun r ↦ vlasovMomentumDensity d f r x)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
            -∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f s y i j) x
              (EuclideanSpace.single j 1) +
              vlasovMacroscopicDensity d f s x * (-spatialGrad d (φ s) x i)) I s := by
        have hsum_eq : ∀ g : Ed(d), ∑ i : Fin d, g i • EuclideanSpace.single i (1 : ℝ) = g :=
          fun g ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hc := hasDerivWithinAt_finsetSum Finset.univ fun i _ ↦
          ((hasDerivWithinAt_vlasovMomentumDensity vp.hI_conv vp.hf_cd vp.hf_diff vp.hf_supp
            vp.h_vlasov hs x i).smul_const (EuclideanSpace.single i (1 : ℝ)))
        have hvec_eq : ∑ i : Fin d,
              (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f s y i j) x
                (EuclideanSpace.single j 1) +
                vlasovMacroscopicDensity d f s x * (-spatialGrad d (φ s) x i)) •
                EuclideanSpace.single i (1 : ℝ) =
            (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
              -∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f s y i j) x
                (EuclideanSpace.single j 1) +
                vlasovMacroscopicDensity d f s x * (-spatialGrad d (φ s) x i) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        exact hc.congr_deriv hvec_eq |>.congr (fun r _ ↦ (hsum_eq _).symm)
          (hsum_eq (vlasovMomentumDensity d f s x)).symm
      have hu_d := hasDerivWithinAt_c1_vec hu_diff hs x
      refine (hJ_d.inner ℝ hu_d).congr_deriv ?_
      rw [PiLp.inner_apply, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      rfl
    have hbox := hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv
      (hJ_cont.inner hu_cd.continuousOn) hg'_cont hg_deriv ht
    have hu_t : ContDiff ℝ 1 (u_e t) := by
      rw [← contDiffOn_univ]
      exact hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hm := contDiff_moments_of_vp vp ht
    have hm_per := isBoxPeriodic_moments_of_vp vp ht
    have hφ_t : ContDiff ℝ 2 (φ t) := by
      rw [← contDiffOn_univ]
      exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have h_vdot_int : IntegrableOn (fun x ↦ ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v)
        (periodicBox d L) := by
      have hcont_in : Continuous fun x ↦ ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v := by
        have hf_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦ f t p.2.1 p.2.2) :=
          (vp.hf_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨ht, mem_univ _⟩).comp continuous_snd
        have hu_df : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦
            ⟪fderiv ℝ (u_e t) p.2.1 p.2.2, p.2.2⟫) :=
          (((hu_t.continuous_fderiv one_ne_zero).comp
            (continuous_fst.comp continuous_snd)).clm_apply
            (continuous_snd.comp continuous_snd)).inner (continuous_snd.comp continuous_snd)
        have hg := continuousOn_integral_vel_of_compactSupport
          (g := fun _ x v ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) convex_univ
          ((hu_df.mul hf_c).continuousOn)
          (fun K _ _ ↦ by
            obtain ⟨R, hR, hRs⟩ := vp.hf_supp {t} (singleton_subset_iff.mpr ht)
              isCompact_singleton
            exact ⟨R, hR, fun _ _ x v hv ↦ by simp [hRs t rfl x v hv]⟩)
        exact hg.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦
          ⟨mem_univ (0 : ℝ), mem_univ x⟩
      exact hcont_in.continuousOn.integrableOn_compact hK
    have h_rhoE_int : IntegrableOn (fun x ↦
        vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫) (periodicBox d L) :=
      ((hm.1.continuous.mul ((contDiff_spatialGrad hφ_t
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg.inner
        hu_t.continuous))).continuousOn.integrableOn_compact hK
    have hibp_M : ∫ x in periodicBox d L,
        (∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i) =
        ∫ x in periodicBox d L,
          ((∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) +
            vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫) := by
      have hint_term : ∀ i ∈ Finset.univ, IntegrableOn (fun x ↦
          (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i)
          (periodicBox d L) := fun i _ ↦ by
        have hc : Continuous (fun x ↦
            (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
              (EuclideanSpace.single j 1) +
              vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i) :=
          (((continuous_finsetSum Finset.univ fun j _ ↦
            ((hm.2.2.1 i j).continuous_fderiv one_ne_zero).clm_apply
              continuous_const).neg).add (hm.1.continuous.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
              (contDiff_spatialGrad hφ_t
                (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_t.continuous)
        exact hc.continuousOn.integrableOn_compact hK
      have hint_flux : ∀ i j : Fin d, IntegrableOn (fun x ↦
          -(fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) *
            u_e t x i)) (periodicBox d L) := fun i j ↦ by
        have hc : Continuous (fun x ↦
            -(fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) *
              u_e t x i)) :=
          ((((hm.2.2.1 i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_t.continuous)).neg
        exact hc.continuousOn.integrableOn_compact hK
      have hint_rho : ∀ i : Fin d, IntegrableOn (fun x ↦
          vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i) * u_e t x i)
          (periodicBox d L) := fun i ↦
        ((hm.1.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (contDiff_spatialGrad hφ_t (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            hu_t.continuous)).continuousOn.integrableOn_compact hK
      have hterm_ibp : ∀ i j : Fin d,
          ∫ x in periodicBox d L,
            -(fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) *
              u_e t x i) =
          ∫ x in periodicBox d L,
            vlasovMomentumFlux d f t x i j *
              fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1) := fun i j ↦ by
        have hibp := setIntegral_periodicBox_mul_fderiv_eq_neg hL (hm.2.2.1 i j)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_t) (hm_per.2.2.1 i j)
          ((hu_per t ht).comp (fun w : Ed(d) ↦ w i)) j
        have h1 : ∫ x in periodicBox d L,
            -(fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) *
              u_e t x i) =
            -∫ x in periodicBox d L,
              fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x (EuclideanSpace.single j 1) *
                ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u_e t) x := by
          rw [integral_neg]
          congr 1
        have hibp' := congrArg Neg.neg hibp
        rw [neg_neg] at hibp'
        rw [h1, ← hibp', neg_neg]
        rfl
      have hsplit_sum : ∫ x in periodicBox d L, ∑ i : Fin d,
            (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
              (EuclideanSpace.single j 1) +
              vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i =
          (∑ i : Fin d, ∑ j : Fin d, ∫ x in periodicBox d L,
            vlasovMomentumFlux d f t x i j *
              fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)) +
          ∑ i : Fin d, ∫ x in periodicBox d L,
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i) * u_e t x i := by
        rw [integral_finsetSum _ hint_term]
        have hstep : ∀ i : Fin d,
            ∫ x in periodicBox d L,
              (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
                (EuclideanSpace.single j 1) +
                vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i =
            (∑ j : Fin d, ∫ x in periodicBox d L,
              vlasovMomentumFlux d f t x i j *
                fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)) +
            ∫ x in periodicBox d L,
              vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i) * u_e t x i :=
          fun i ↦ by
            have hcon : ∫ x in periodicBox d L,
                (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
                  (EuclideanSpace.single j 1) +
                  vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i =
                ∫ x in periodicBox d L,
                  ((∑ j : Fin d, -(fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
                    (EuclideanSpace.single j 1) * u_e t x i)) +
                  vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i) * u_e t x i) :=
              setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
                rw [add_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            rw [hcon, integral_add (integrable_finsetSum _ fun j _ ↦ hint_flux i j) (hint_rho i),
              integral_finsetSum _ fun j _ ↦ hint_flux i j]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ hterm_ibp i j
        simp_rw [hstep, Finset.sum_add_distrib]
      have hint_vf : ∀ i j : Fin d, IntegrableOn (fun x ↦
          vlasovMomentumFlux d f t x i j *
            fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)) (periodicBox d L) :=
        fun i j ↦ ((hm.2.2.1 i j).continuous.mul
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_t).continuous_fderiv
            one_ne_zero).clm_apply continuous_const)).continuousOn.integrableOn_compact hK
      have hpart1 : (∑ i : Fin d, ∑ j : Fin d, ∫ x in periodicBox d L,
          vlasovMomentumFlux d f t x i j *
            fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)) =
          ∫ x in periodicBox d L, ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v := by
        simp_rw [← integral_finsetSum _ fun j _ ↦ hint_vf _ j]
        rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_vf i j]
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
        obtain ⟨R, _, hR⟩ := vp.hf_supp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
        have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
          rw [← contDiffOn_univ]
          exact vp.hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
        have hv_int : ∀ i j : Fin d, Integrable (fun v : Ed(d) ↦
            (v i * v j * f t x v) * fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)) :=
          fun i j ↦ integrable_of_compact_vel ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
            (hft.continuous.comp (continuous_const.prodMk continuous_id))).mul_const _) R
            fun v hv ↦ by simp [hR t rfl x v hv]
        calc ∑ i : Fin d, ∑ j : Fin d, vlasovMomentumFlux d f t x i j *
              fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1)
            = ∑ i : Fin d, ∑ j : Fin d, ∫ v : Ed(d),
                (v i * v j * f t x v) *
                  fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [vlasovMomentumFlux_apply, ← integral_mul_const]
          _ = ∫ v : Ed(d), ∑ i : Fin d, ∑ j : Fin d,
                (v i * v j * f t x v) *
                  fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1) := by
              simp_rw [← integral_finsetSum _ fun j _ ↦ hv_int _ j]
              rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hv_int i j]
          _ = ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v := by
              refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
              dsimp only
              have hv_exp : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
                ext k; simp [Finset.sum_apply, Pi.single_apply]
              have hfd : ∀ i, fderiv ℝ (u_e t) x v i =
                  ∑ j : Fin d, v j * fderiv ℝ (fun y ↦ u_e t y i) x (EuclideanSpace.single j 1) :=
                fun i ↦ by
                  conv_lhs => rw [hv_exp]
                  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    fderiv_coord_apply (hu_t.differentiable one_ne_zero x)]
              have hin_v : ⟪fderiv ℝ (u_e t) x v, v⟫ = ∑ i : Fin d,
                  (∑ j : Fin d, v j * fderiv ℝ (fun y ↦ u_e t y i) x
                    (EuclideanSpace.single j 1)) * v i := by
                rw [PiLp.inner_apply]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [RCLike.inner_apply, conj_trivial, hfd]
                ring
              rw [hin_v, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hpart2 : (∑ i : Fin d, ∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i) * u_e t x i) =
          ∫ x in periodicBox d L,
            vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint_rho i]
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.neg_apply, RCLike.inner_apply, conj_trivial]; ring
      rw [hsplit_sum, hpart1, hpart2, ← integral_add h_vdot_int h_rhoE_int]
    have hsplit_main : ∫ x in periodicBox d L,
        ((∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i) +
          ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫) =
        ∫ x in periodicBox d L,
          ((∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) +
            vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫ +
            ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫) := by
      have hI_M : IntegrableOn (fun x ↦
          ∑ i : Fin d, (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
            (EuclideanSpace.single j 1) +
            vlasovMacroscopicDensity d f t x * (-spatialGrad d (φ t) x i)) * u_e t x i)
          (periodicBox d L) :=
        (hM_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact hK
      have hI_J : IntegrableOn (fun x ↦
          ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫) (periodicBox d L) :=
        ((hJ_cont.inner hdt_u_cont).comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact hK
      have ha_m := integral_add hI_M hI_J
      have ha_r := integral_add
        (f := fun x ↦ (∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) +
          vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫)
        (g := fun x ↦ ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫)
        (h_vdot_int.add h_rhoE_int) hI_J
      rw [ha_m, hibp_M, ← ha_r]
    rwa [hsplit_main] at hbox
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Time derivative of the periodic reference kinetic term
$\frac{1}{2}\int_{[0, L]^d} \|u_e(s, x)\|^2 \rho(s, x)\, dx$ along a classical
`IsPeriodicVlasovPoissonOn` solution and periodic $C^1$ velocity field $u_e$. -/
theorem hasDerivWithinAt_periodicBox_kinetic_ref {d : ℕ} {L : ℝ} (hL : 0 < L)
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {u_e : ℝ → Ed(d) → Ed(d)}
    (hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ u_e p.1 p.2) (I ×ˢ univ))
    (hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u_e p.1 p.2) (t, x))
    (hu_per : ∀ t ∈ I, IsBoxPeriodic d L (u_e t)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L,
        ‖u_e s x‖ ^ 2 * vlasovMacroscopicDensity d f s x)
      (∫ x in periodicBox d L,
        (vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ +
          ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫)) I t := by
  by_cases hI_nt : I.Nontrivial
  · have hK := isCompact_periodicBox d L
    have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      simpa [vlasovMacroscopicDensity_def] using
        continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
    have hdivJ_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovMomentumDensity d f p.1) p.2) (I ×ˢ univ) := by
      have hcoord : ∀ j : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovMomentumDensity d f p.1 y j) p.2
            (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
        refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v j)
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (EuclideanSpace.single j 1)).congr
          fun p hp ↦ ?_
        have heq : (fun y ↦ vlasovMomentumDensity d f p.1 y j) =
            fun y ↦ ∫ v : Ed(d), v j * f p.1 y v := funext fun y ↦
          vlasovMomentumDensity_coord d f p.1 y (integrable_vel_of_vp vp hp.1 y).2.1 j
        rw [heq]
      exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg
    have hdt_u_cont := continuousOn_time_deriv_vec_c1 vp.hI_conv hI_nt hu_cd hu_diff
    have hg_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦
        (1 / 2 : ℝ) * ‖u_e p.1 p.2‖ ^ 2 * vlasovMacroscopicDensity d f p.1 p.2) (I ×ˢ univ) :=
      (continuousOn_const.mul (hu_cd.continuousOn.norm.pow 2)).mul hρ_cont
    have hg'_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦
        vlasovMacroscopicDensity d f p.1 p.2 * ⟪u_e p.1 p.2, deriv (fun s ↦ u_e s p.2) p.1⟫ +
          (1 / 2 : ℝ) * ‖u_e p.1 p.2‖ ^ 2 *
            (-spatialDiv d (vlasovMomentumDensity d f p.1) p.2)) (I ×ˢ univ) :=
      (hρ_cont.mul (hu_cd.continuousOn.inner hdt_u_cont)).add
        ((continuousOn_const.mul (hu_cd.continuousOn.norm.pow 2)).mul hdivJ_cont)
    have hg_deriv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
        (fun r ↦ (1 / 2 : ℝ) * ‖u_e r x‖ ^ 2 * vlasovMacroscopicDensity d f r x)
        (vlasovMacroscopicDensity d f s x * ⟪u_e s x, deriv (fun r ↦ u_e r x) s⟫ +
          (1 / 2 : ℝ) * ‖u_e s x‖ ^ 2 *
            (-spatialDiv d (vlasovMomentumDensity d f s) x)) I s := by
      intro s hs x
      have hu_d := hasDerivWithinAt_c1_vec hu_diff hs x
      have hsq_d := (hu_d.norm_sq).const_mul (1 / 2 : ℝ)
      have hρ_d := hasDerivWithinAt_vlasovMacroscopicDensity vp.hI_conv vp.hf_cd vp.hf_diff
        vp.hf_supp vp.h_vlasov hs x
      refine (hsq_d.mul hρ_d).congr_deriv ?_
      rw [real_inner_comm]; ring
    have hbox :=
      hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv hg_cont hg'_cont hg_deriv ht
    have hu_t : ContDiff ℝ 1 (u_e t) := by
      rw [← contDiffOn_univ]
      exact hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hm := contDiff_moments_of_vp vp ht
    have hm_per := isBoxPeriodic_moments_of_vp vp ht
    have hibp : ∫ x in periodicBox d L,
        (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * (-spatialDiv d (vlasovMomentumDensity d f t) x) =
        ∫ x in periodicBox d L, ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫ := by
      have hu_sq_per : IsBoxPeriodic d L (fun x ↦ (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2) := fun x i ↦ by
        change (1 / 2 : ℝ) * ‖u_e t (x + L • EuclideanSpace.single i 1)‖ ^ 2 = _
        rw [hu_per t ht x i]
      have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad vp.hL
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hu_t)) hm.2.1 hu_sq_per hm_per.2.1
      have h1' : ∫ x in periodicBox d L,
            (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * spatialDiv d (vlasovMomentumDensity d f t) x =
          -∫ x in periodicBox d L,
            ⟪spatialGrad d (fun y ↦ (1 / 2 : ℝ) * ‖u_e t y‖ ^ 2) x,
              vlasovMomentumDensity d f t x⟫ := h1
      have hcon1 : ∫ x in periodicBox d L,
            (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * (-spatialDiv d (vlasovMomentumDensity d f t) x) =
          -∫ x in periodicBox d L,
            (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * spatialDiv d (vlasovMomentumDensity d f t) x := by
        rw [← integral_neg]
        exact setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring
      have hfd_norm : ∀ x, fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u_e t y‖ ^ 2) x =
          (innerSL ℝ (u_e t x)).comp (fderiv ℝ (u_e t) x) := fun x ↦ by
        have hnsq : (fun y ↦ (1 / 2 : ℝ) * ‖u_e t y‖ ^ 2) =
            fun y ↦ (1 / 2 : ℝ) * ⟪u_e t y, u_e t y⟫ :=
          funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
        have hu_d := (hu_t.differentiable one_ne_zero x).hasFDerivAt
        have hd := (hu_d.inner ℝ hu_d).const_mul (1 / 2 : ℝ)
        rw [hnsq, hd.fderiv]
        ext w
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
          real_inner_comm _ (u_e t x)]
        ring
      rw [hcon1, h1', neg_neg]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      have hs : ⟪spatialGrad d (fun y ↦ (1 / 2 : ℝ) * ‖u_e t y‖ ^ 2) x,
          vlasovMomentumDensity d f t x⟫ =
          fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u_e t y‖ ^ 2) x (vlasovMomentumDensity d f t x) := by
        rw [PiLp.inner_apply]
        have hv : vlasovMomentumDensity d f t x =
            ∑ i : Fin d, vlasovMomentumDensity d f t x i • EuclideanSpace.single i (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul, spatialGrad_apply, RCLike.inner_apply,
          conj_trivial]
      rw [hs, hfd_norm x]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (u_e t x)]
    have hI_1 : IntegrableOn (fun x ↦
        vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫)
        (periodicBox d L) := by
      have hc : Continuous (fun x ↦
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫) :=
        (hρ_cont.mul (hu_cd.continuousOn.inner hdt_u_cont)).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, mem_univ _⟩
      exact hc.continuousOn.integrableOn_compact hK
    have hI_2 : IntegrableOn (fun x ↦
        (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * (-spatialDiv d (vlasovMomentumDensity d f t) x))
        (periodicBox d L) := by
      have hdiv_t : Continuous (fun x ↦ spatialDiv d (vlasovMomentumDensity d f t) x) :=
        contDiff_spatialDiv hm.2.1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) |>.continuous
      have hc : Continuous (fun x ↦
          (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * (-spatialDiv d (vlasovMomentumDensity d f t) x)) :=
        (continuous_const.mul (hu_t.continuous.norm.pow 2)).mul hdiv_t.neg
      exact hc.continuousOn.integrableOn_compact hK
    have hI_2' : IntegrableOn (fun x ↦
        ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫) (periodicBox d L) :=
      (((hu_t.continuous_fderiv one_ne_zero).clm_apply hm.2.1.continuous).inner
        hu_t.continuous).continuousOn.integrableOn_compact hK
    have hsplit : ∫ x in periodicBox d L,
        (vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ +
          (1 / 2 : ℝ) * ‖u_e t x‖ ^ 2 * (-spatialDiv d (vlasovMomentumDensity d f t) x)) =
        ∫ x in periodicBox d L,
          (vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ +
            ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫) := by
      rw [integral_add hI_1 hI_2, hibp, ← integral_add hI_1 hI_2']
    rw [hsplit] at hbox
    refine hbox.congr (fun s _ ↦ ?_) ?_
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

end KineticEvolution

/-! ### 2. Brenier's Exact Modulated Energy Identity -/

section BrenierIdentity

/-- **Brenier's modulated energy identity** on $[0, L]^d$: along classical periodic
Vlasov–Poisson (`vp`) and pressureless Euler–Poisson (`hep`) solutions with matching initial mean
densities, the time derivative of `periodicModulatedEnergy d L f φ u_e ψ_e` equals
$-\int_{[0, L]^d} \int_{\mathbb{R}^d} \langle d(u_e)(x)(v - u_e), v - u_e\rangle f\, dv\, dx
+ \int_{[0, L]^d} \bigl(\langle d(u_e)(x)\delta E, \delta E\rangle - \frac{1}{2}(\nabla\cdot u_e)
\|\delta E\|^2\bigr)\, dx$. -/
theorem hasDerivWithinAt_periodicModulatedEnergy {d : ℕ} {L : ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I)
    (hc0 : (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y = periodicBackgroundDensity d L (f 0))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (periodicModulatedEnergy d L f φ u_e ψ_e)
      ((-∫ x in periodicBox d L, ∫ v : Ed(d),
          dotProduct (WithLp.ofLp (v - u_e t x))
            (strainMatrix d (u_e t) x *ᵥ WithLp.ofLp (v - u_e t x)) * f t x v) +
        ∫ x in periodicBox d L,
          (dotProduct (WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)))
            (strainMatrix d (u_e t) x *ᵥ
              WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x))) -
          (1 / 2 : ℝ) * spatialDiv d (u_e t) x *
            ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2)) I t := by
  have hK := isCompact_periodicBox d L
  have hu_t : ContDiff ℝ 1 (u_e t) := by
    rw [← contDiffOn_univ]
    exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hφ_t : ContDiff ℝ 2 (φ t) := by
    rw [← contDiffOn_univ]
    exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hψ_t : ContDiff ℝ 2 (ψ_e t) := by
    rw [← contDiffOn_univ]
    exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hρe_t : ContDiff ℝ 1 (ρ_e t) := by
    rw [← contDiffOn_univ]
    exact hep.hρ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hm := contDiff_moments_of_vp vp ht
  have h_exp : ∀ s ∈ I, periodicModulatedEnergy d L f φ u_e ψ_e s =
      periodicTotalVlasovEnergy d L f φ s -
        (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f s x, u_e s x⟫) +
        (1 / 2 : ℝ) * (∫ x in periodicBox d L, ‖u_e s x‖ ^ 2 * vlasovMacroscopicDensity d f s x) -
        (∫ x in periodicBox d L, ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e s) x⟫) +
        (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e s) x‖ ^ 2 := fun s hs ↦ by
    have hm_s := contDiff_moments_of_vp vp hs
    have hu_s : ContDiff ℝ 1 (u_e s) := by
      rw [← contDiffOn_univ]
      exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
    have hφ_s : ContDiff ℝ 2 (φ s) := by
      rw [← contDiffOn_univ]
      exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
    have hψ_s : ContDiff ℝ 2 (ψ_e s) := by
      rw [← contDiffOn_univ]
      exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩
    have hv_s := fun x ↦ integrable_vel_of_vp vp hs x
    have hEkin_s : IntegrableOn (vlasovKineticEnergyDensity d f s) (periodicBox d L) := by
      have hf_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦ f s p.2.1 p.2.2) :=
        (vp.hf_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨hs, mem_univ _⟩).comp continuous_snd
      have hg := continuousOn_integral_vel_of_compactSupport
        (g := fun _ x v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f s x v) convex_univ
        (((continuous_const.mul ((continuous_snd.comp continuous_snd).norm.pow 2)).mul
          hf_c).continuousOn)
        (fun K _ _ ↦ by
          obtain ⟨R, hR, hRs⟩ := vp.hf_supp {s} (singleton_subset_iff.mpr hs) isCompact_singleton
          exact ⟨R, hR, fun _ _ x v hv ↦ by simp [hRs s rfl x v hv]⟩)
      have hcont : Continuous (vlasovKineticEnergyDensity d f s) := by
        have hcomp : Continuous (fun x : Ed(d) ↦ ∫ v : Ed(d), (1 / 2 : ℝ) * ‖v‖ ^ 2 * f s x v) :=
          hg.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦
            ⟨mem_univ (0 : ℝ), mem_univ x⟩
        refine hcomp.congr fun x ↦ ?_
        rw [vlasovKineticEnergyDensity_apply, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
      exact hcont.continuousOn.integrableOn_compact hK
    have hρu_int : IntegrableOn
        (fun x ↦ (1 / 2 : ℝ) * ‖u_e s x‖ ^ 2 * vlasovMacroscopicDensity d f s x)
        (periodicBox d L) :=
      (((continuous_const.mul (hu_s.continuous.norm.pow 2)).mul
        hm_s.1.continuous)).continuousOn.integrableOn_compact hK
    have hφ_int : IntegrableOn (fun x ↦ ‖spatialGrad d (φ s) x‖ ^ 2) (periodicBox d L) :=
      (((contDiff_spatialGrad hφ_s
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.norm.pow
          2)).continuousOn.integrableOn_compact hK
    have hψ_int : IntegrableOn (fun x ↦ ‖spatialGrad d (ψ_e s) x‖ ^ 2) (periodicBox d L) :=
      (((contDiff_spatialGrad hψ_s
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.norm.pow
          2)).continuousOn.integrableOn_compact hK
    have hφψ_int : IntegrableOn (fun x ↦ ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e s) x⟫)
        (periodicBox d L) :=
      (((contDiff_spatialGrad hφ_s (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.inner
        (contDiff_spatialGrad hψ_s
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous)).continuousOn.integrableOn_compact
        hK
    exact periodicModulatedEnergy_eq_totalVlasovEnergy_sub hEkin_s
      ((hm_s.2.1.continuous.inner hu_s.continuous).continuousOn.integrableOn_compact hK)
      hρu_int hφ_int hψ_int hφψ_int
      (fun x ↦ (hv_s x).1) (fun x ↦ (hv_s x).2.1) (fun x ↦ (hv_s x).2.2.1)
  have h_tot_d := hasDerivWithinAt_periodicTotalVlasovEnergy vp ht
  have h_J_d := hasDerivWithinAt_periodicBox_momentum_pairing vp.hL vp hep.hu_cd hep.hu_diff
    hep.hu_per ht
  have h_ref_d := hasDerivWithinAt_periodicBox_kinetic_ref vp.hL vp hep.hu_cd hep.hu_diff
    hep.hu_per ht
  have h_cross_d := hasDerivWithinAt_periodicBox_electric_cross vp.hL vp hep ht
  have h_epself_d := hasDerivWithinAt_periodicBox_electric_ep_self vp.hL vp.hI_conv hep ht
  have hcomb_d := (((h_tot_d.sub h_J_d).add h_ref_d).sub h_cross_d).add h_epself_d
  have hfinal : HasDerivWithinAt (periodicModulatedEnergy d L f φ u_e ψ_e) _ I t :=
    hcomb_d.congr (fun s hs ↦ h_exp s hs) (h_exp t ht)
  by_cases hI_nt : I.Nontrivial
  · have hdt_u_cont : Continuous (fun x ↦ deriv (fun s ↦ u_e s x) t) :=
      (continuousOn_time_deriv_vec_c1 vp.hI_conv hI_nt hep.hu_cd hep.hu_diff).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, mem_univ _⟩
    have hgrad_φ_cont : Continuous (spatialGrad d (φ t)) :=
      (contDiff_spatialGrad hφ_t (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
    have hgrad_ψ_cont : Continuous (spatialGrad d (ψ_e t)) :=
      (contDiff_spatialGrad hψ_t (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
    have h_v_dot_cont : Continuous fun x ↦ ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v := by
      have hf_c : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦ f t p.2.1 p.2.2) :=
        ((vp.hf_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht, mem_univ _⟩).comp continuous_snd)
      have hu_df : Continuous (fun p : ℝ × Ed(d) × Ed(d) ↦
          ⟪fderiv ℝ (u_e t) p.2.1 p.2.2, p.2.2⟫) :=
        (((hu_t.continuous_fderiv one_ne_zero).comp
          (continuous_fst.comp continuous_snd)).clm_apply
          (continuous_snd.comp continuous_snd)).inner (continuous_snd.comp continuous_snd)
      have hg := continuousOn_integral_vel_of_compactSupport
        (g := fun _ x v ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) convex_univ
        ((hu_df.mul hf_c).continuousOn)
        (fun K _ _ ↦ by
          obtain ⟨R, hR, hRs⟩ := vp.hf_supp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
          exact ⟨R, hR, fun _ _ x v hv ↦ by simp [hRs t rfl x v hv]⟩)
      exact hg.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦
        ⟨mem_univ (0 : ℝ), mem_univ x⟩
    have hI_vdot : IntegrableOn (fun x ↦ ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v)
        (periodicBox d L) := h_v_dot_cont.continuousOn.integrableOn_compact hK
    have hI_rho_E : IntegrableOn
        (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫)
        (periodicBox d L) :=
      (hm.1.continuous.mul (hgrad_φ_cont.neg.inner
        hu_t.continuous)).continuousOn.integrableOn_compact hK
    have hI_J_dtu : IntegrableOn
        (fun x ↦ ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫)
        (periodicBox d L) :=
      (hm.2.1.continuous.inner hdt_u_cont).continuousOn.integrableOn_compact hK
    have hI_rho_udtu : IntegrableOn
        (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫)
        (periodicBox d L) :=
      (hm.1.continuous.mul (hu_t.continuous.inner hdt_u_cont)).continuousOn.integrableOn_compact hK
    have hI_Du_J : IntegrableOn
        (fun x ↦ ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫)
        (periodicBox d L) :=
      (((hu_t.continuous_fderiv one_ne_zero).clm_apply hm.2.1.continuous).inner
        hu_t.continuous).continuousOn.integrableOn_compact hK
    have hI_J_Eψ : IntegrableOn
        (fun x ↦ ⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫)
        (periodicBox d L) :=
      (hm.2.1.continuous.inner hgrad_ψ_cont.neg).continuousOn.integrableOn_compact hK
    have hI_rhoe_Eφ : IntegrableOn
        (fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫) (periodicBox d L) :=
      (hρe_t.continuous.mul (hu_t.continuous.inner
        hgrad_φ_cont.neg)).continuousOn.integrableOn_compact hK
    have hI_rhoe_Eψ : IntegrableOn
        (fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫) (periodicBox d L) :=
      (hρe_t.continuous.mul (hu_t.continuous.inner
        hgrad_ψ_cont.neg)).continuousOn.integrableOn_compact hK
    have hI_rho_Eψ : IntegrableOn
        (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)
        (periodicBox d L) :=
      (hm.1.continuous.mul (hu_t.continuous.inner
        hgrad_ψ_cont.neg)).continuousOn.integrableOn_compact hK
    have hdt_u_eq : ∀ x, deriv (fun s ↦ u_e s x) t =
        -fderiv ℝ (u_e t) x (u_e t x) + (-spatialGrad d (ψ_e t) x) := fun x ↦ by
      have hu_dx := hu_t.differentiable one_ne_zero x
      have harg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hu_hd :=
        ((hep.hu_diff t ht x).hasFDerivAt :
          HasFDerivAt (fun p : ℝ × Ed(d) ↦ u_e p.1 p.2) _ (t, x)).comp_hasDerivAt t harg
      ext i
      have hui_hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu_hd
      have hdt_i : deriv (fun s ↦ u_e s x i) t = (deriv (fun s ↦ u_e s x) t) i :=
        hui_hd.deriv.trans (congrArg (fun v : Ed(d) ↦ v i) hu_hd.deriv.symm)
      have hdx_i : (fderiv ℝ (u_e t) x (u_e t x)) i =
          fderiv ℝ (fun y ↦ u_e t y i) x (u_e t x) := (fderiv_coord_apply hu_dx i (u_e t x)).symm
      simp only [PiLp.add_apply, PiLp.neg_apply]
      have h1 := hep.h_mom t ht x i
      linarith
    have hmom_rel : ∀ x, ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ =
        -⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫ + ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫ :=
      fun x ↦ by rw [hdt_u_eq x, inner_add_right, inner_neg_right]
    have hJ_dtu_rel : ∀ x, ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫ =
        -⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫ +
          ⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫ :=
      fun x ↦ by rw [hdt_u_eq x, inner_add_right, inner_neg_right]
    have hkin_quad : ∀ x,
        (∫ v : Ed(d), dotProduct (WithLp.ofLp (v - u_e t x))
          (strainMatrix d (u_e t) x *ᵥ WithLp.ofLp (v - u_e t x)) * f t x v) =
        (∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) -
          ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫ -
          ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫ +
          vlasovMacroscopicDensity d f t x * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫ := fun x ↦ by
      have hu_dx := hu_t.differentiable one_ne_zero x
      have hv_t := integrable_vel_of_vp vp ht x
      have hcon : (fun v : Ed(d) ↦ dotProduct (WithLp.ofLp (v - u_e t x))
            (strainMatrix d (u_e t) x *ᵥ WithLp.ofLp (v - u_e t x)) * f t x v) =
          fun v ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v -
            ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫ -
            ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫ +
            f t x v * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫ := funext fun v ↦ by
        rw [dotProduct_strainMatrix_mulVec hu_dx (v - u_e t x), map_sub, map_smul, inner_sub_left,
          inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (fderiv ℝ (u_e t) x (u_e t x)) v]
        ring
      obtain ⟨R, _, hR⟩ := vp.hf_supp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
      have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
        rw [← contDiffOn_univ]
        exact vp.hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have hft_c : Continuous (f t x) :=
        hft.continuous.comp (continuous_const.prodMk continuous_id)
      have hI_a : Integrable (fun v : Ed(d) ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) :=
        integrable_of_compact_vel
          ((((fderiv ℝ (u_e t) x).continuous).inner continuous_id).mul hft_c)
          R fun v hv ↦ by simp [hR t rfl x v hv]
      have hI_b : Integrable (fun v : Ed(d) ↦ ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫) :=
        ((innerSL ℝ (u_e t x)).comp (fderiv ℝ (u_e t) x)).integrable_comp hv_t.2.1 |>.congr
          (Eventually.of_forall fun v ↦ by simp [real_inner_comm, real_inner_smul_right])
      have hI_c : Integrable (fun v : Ed(d) ↦ ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫) :=
        (innerSL ℝ (fderiv ℝ (u_e t) x (u_e t x))).integrable_comp hv_t.2.1 |>.congr
          (Eventually.of_forall fun v ↦ by simp [real_inner_comm, real_inner_smul_left])
      have hI_d : Integrable (fun v : Ed(d) ↦ f t x v * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫) :=
        hv_t.1.mul_const _
      have hb_eq : ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫ =
          ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫ := by
        let T_L : Ed(d) →L[ℝ] ℝ := (innerSL ℝ (u_e t x)).comp (fderiv ℝ (u_e t) x)
        have hrew : (fun v : Ed(d) ↦ ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫) =
            fun v ↦ T_L (f t x v • v) := funext fun v ↦ by
          simp [T_L, real_inner_comm, real_inner_smul_right]
        rw [hrew, T_L.integral_comp_comm hv_t.2.1]
        simp [T_L, real_inner_comm, vlasovMomentumDensity_apply]
      have hc_eq : ∫ v : Ed(d), ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫ =
          ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫ := by
        let T_L : Ed(d) →L[ℝ] ℝ := innerSL ℝ (fderiv ℝ (u_e t) x (u_e t x))
        have hrew : (fun v : Ed(d) ↦ ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫) =
            fun v ↦ T_L (f t x v • v) := funext fun v ↦ by
          simp [T_L, real_inner_comm, real_inner_smul_left]
        rw [hrew, T_L.integral_comp_comm hv_t.2.1]
        simp [T_L, real_inner_comm, vlasovMomentumDensity_apply]
      have hd_eq : ∫ v : Ed(d), f t x v * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫ =
          vlasovMacroscopicDensity d f t x * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫ := by
        rw [integral_mul_const, vlasovMacroscopicDensity_apply]
      have ha1 := integral_add (f := fun v ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v -
          ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫ -
          ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫)
        (g := fun v ↦ f t x v * ⟪fderiv ℝ (u_e t) x (u_e t x), u_e t x⟫)
        ((hI_a.sub hI_b).sub hI_c) hI_d
      have hs1 := integral_sub (f := fun v ↦ ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v -
          ⟪fderiv ℝ (u_e t) x (f t x v • v), u_e t x⟫)
        (g := fun v ↦ ⟪f t x v • v, fderiv ℝ (u_e t) x (u_e t x)⟫) (hI_a.sub hI_b) hI_c
      have hs2 := integral_sub hI_a hI_b
      rw [hcon, ha1, hs1, hs2, hb_eq, hc_eq, hd_eq]
    have h_el_ibp := setIntegral_periodicBox_neg_laplacian_mul_inner_neg_grad vp.hL
      hu_t (hφ_t.sub hψ_t) (hep.hu_per t ht) ((vp.hφ_per t ht).sub (hep.hψ_per t ht))
    have h_el_lhs : ∀ x,
        (-spatialLaplacian d (fun y ↦ φ t y - ψ_e t y) x) *
          ⟪u_e t x, -spatialGrad d (fun y ↦ φ t y - ψ_e t y) x⟫ =
        (vlasovMacroscopicDensity d f t x - ρ_e t x) *
          ⟪u_e t x, (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)⟫ := fun x ↦ by
      have hlap_sub : -spatialLaplacian d (fun y ↦ φ t y - ψ_e t y) x =
          vlasovMacroscopicDensity d f t x - ρ_e t x := by
        rw [spatialLaplacian_sub hφ_t hψ_t x]
        have h1 := vp.h_poisson t ht x
        have h2 := hep.h_poisson t ht x
        rw [hc0] at h2
        linarith
      have hgrad_sub : -spatialGrad d (fun y ↦ φ t y - ψ_e t y) x =
          (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x) := by
        ext i; simp only [spatialGrad_apply, PiLp.neg_apply, PiLp.sub_apply]
        rw [fderiv_fun_sub (hφ_t.differentiable (by norm_num) x)
          (hψ_t.differentiable (by norm_num) x)]
        simp only [sub_apply]; ring
      rw [hlap_sub, hgrad_sub]
    have h_el_rhs : ∀ x,
        ⟪fderiv ℝ (u_e t) x (-spatialGrad d (fun y ↦ φ t y - ψ_e t y) x),
            -spatialGrad d (fun y ↦ φ t y - ψ_e t y) x⟫ -
          (1 / 2 : ℝ) * spatialDiv d (u_e t) x *
            ‖-spatialGrad d (fun y ↦ φ t y - ψ_e t y) x‖ ^ 2 =
        dotProduct (WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)))
          (strainMatrix d (u_e t) x *ᵥ
            WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x))) -
          (1 / 2 : ℝ) * spatialDiv d (u_e t) x *
            ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2 := fun x ↦ by
      have hgrad_sub : -spatialGrad d (fun y ↦ φ t y - ψ_e t y) x =
          (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x) := by
        ext i; simp only [spatialGrad_apply, PiLp.neg_apply, PiLp.sub_apply]
        rw [fderiv_fun_sub (hφ_t.differentiable (by norm_num) x)
          (hψ_t.differentiable (by norm_num) x)]
        simp only [sub_apply]; ring
      rw [hgrad_sub, dotProduct_strainMatrix_mulVec (hu_t.differentiable one_ne_zero x)]
    have h_el_eq : -∫ x in periodicBox d L, (vlasovMacroscopicDensity d f t x - ρ_e t x) *
          ⟪u_e t x, (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)⟫ =
        ∫ x in periodicBox d L,
          (dotProduct (WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)))
            (strainMatrix d (u_e t) x *ᵥ
              WithLp.ofLp ((-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x))) -
          (1 / 2 : ℝ) * spatialDiv d (u_e t) x *
            ‖(-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)‖ ^ 2) := by
      rw [← setIntegral_congr_fun (measurableSet_periodicBox d L) (fun x _ ↦ h_el_lhs x),
        ← setIntegral_congr_fun (measurableSet_periodicBox d L) (fun x _ ↦ h_el_rhs x)]
      exact h_el_ibp
    refine hfinal.congr_deriv ?_
    rw [← h_el_eq]
    have ha_j1 := integral_add (f := fun x ↦ (∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) +
        vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫)
      (g := fun x ↦ ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫)
      (hI_vdot.add hI_rho_E) hI_J_dtu
    have ha_j2 := integral_add hI_vdot hI_rho_E
    have ha_ref := integral_add hI_rho_udtu hI_Du_J
    have hs_cr := integral_sub
      (f := fun x ↦ -⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫)
      (g := fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)
      hI_J_Eψ.neg hI_rhoe_Eφ
    have hn_eps := integral_neg (μ := volume.restrict (periodicBox d L))
      (fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)
    have hn_cr1 := integral_neg (μ := volume.restrict (periodicBox d L))
      (fun x ↦ ⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫)
    rw [ha_j1, ha_j2, ha_ref, hs_cr, hn_cr1, hn_eps]
    have h1_c : ∫ x in periodicBox d L,
        ⟪vlasovMomentumDensity d f t x, deriv (fun s ↦ u_e s x) t⟫ =
        (-∫ x in periodicBox d L,
          ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫) +
        ∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫ := by
      have hI_3 : IntegrableOn
          (fun x ↦ ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
          (periodicBox d L) :=
        (hm.2.1.continuous.inner ((hu_t.continuous_fderiv one_ne_zero).clm_apply
          hu_t.continuous)).continuousOn.integrableOn_compact hK
      have ha_3 := integral_add
        (f := fun x ↦ -⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
        (g := fun x ↦ ⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫)
        hI_3.neg hI_J_Eψ
      rw [← integral_neg, ← ha_3]
      exact setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ hJ_dtu_rel x
    have h2_c : ∫ x in periodicBox d L,
        vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ =
        (-∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫) +
        ∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫ := by
      have hI_4 : IntegrableOn
          (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
          (periodicBox d L) :=
        (hm.1.continuous.mul (hu_t.continuous.inner ((hu_t.continuous_fderiv
          one_ne_zero).clm_apply hu_t.continuous))).continuousOn.integrableOn_compact hK
      have hcon_4 : ∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, deriv (fun s ↦ u_e s x) t⟫ =
          ∫ x in periodicBox d L,
            (-(vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫) +
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫) :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
          rw [hmom_rel x]; ring
      have ha_4 := integral_add
        (f := fun x ↦
          -(vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫))
        (g := fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)
        hI_4.neg hI_rho_Eψ
      rw [hcon_4, ha_4, integral_neg]
    have h_kin_split : ∫ x in periodicBox d L, ∫ v : Ed(d),
          dotProduct (WithLp.ofLp (v - u_e t x))
            (strainMatrix d (u_e t) x *ᵥ WithLp.ofLp (v - u_e t x)) * f t x v =
        (∫ x in periodicBox d L, ∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) -
          (∫ x in periodicBox d L, ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫) -
          (∫ x in periodicBox d L, ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫) +
          ∫ x in periodicBox d L,
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫ := by
      have hI_3 : IntegrableOn
          (fun x ↦ ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
          (periodicBox d L) :=
        (hm.2.1.continuous.inner ((hu_t.continuous_fderiv one_ne_zero).clm_apply
          hu_t.continuous)).continuousOn.integrableOn_compact hK
      have hI_4 : IntegrableOn
          (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
          (periodicBox d L) :=
        (hm.1.continuous.mul (hu_t.continuous.inner ((hu_t.continuous_fderiv
          one_ne_zero).clm_apply hu_t.continuous))).continuousOn.integrableOn_compact hK
      have hcon_k : ∫ x in periodicBox d L, ∫ v : Ed(d),
            dotProduct (WithLp.ofLp (v - u_e t x))
              (strainMatrix d (u_e t) x *ᵥ WithLp.ofLp (v - u_e t x)) * f t x v =
          ∫ x in periodicBox d L,
            ((∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) -
              ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫ -
              ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫ +
              vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫) :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
          rw [hkin_quad x, real_inner_comm (fderiv ℝ (u_e t) x (u_e t x)) (u_e t x)]
      have ka1 := integral_add (f := fun x ↦
          (∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) -
            ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫ -
            ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
        (g := fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
        ((hI_vdot.sub hI_Du_J).sub hI_3) hI_4
      have ks1 := integral_sub (f := fun x ↦
          (∫ v : Ed(d), ⟪fderiv ℝ (u_e t) x v, v⟫ * f t x v) -
            ⟪fderiv ℝ (u_e t) x (vlasovMomentumDensity d f t x), u_e t x⟫)
        (g := fun x ↦ ⟪vlasovMomentumDensity d f t x, fderiv ℝ (u_e t) x (u_e t x)⟫)
        (hI_vdot.sub hI_Du_J) hI_3
      have ks2 := integral_sub hI_vdot hI_Du_J
      rw [hcon_k, ka1, ks1, ks2]
    have h_el_split : ∫ x in periodicBox d L, (vlasovMacroscopicDensity d f t x - ρ_e t x) *
          ⟪u_e t x, (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)⟫ =
        (∫ x in periodicBox d L,
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫) -
          (∫ x in periodicBox d L,
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫) -
          (∫ x in periodicBox d L, ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫) +
          ∫ x in periodicBox d L, ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫ := by
      have hI_rho_Eφ : IntegrableOn
          (fun x ↦ vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)
          (periodicBox d L) :=
        (hm.1.continuous.mul (hu_t.continuous.inner
          hgrad_φ_cont.neg)).continuousOn.integrableOn_compact hK
      have hcon_e : ∫ x in periodicBox d L, (vlasovMacroscopicDensity d f t x - ρ_e t x) *
            ⟪u_e t x, (-spatialGrad d (φ t) x) - (-spatialGrad d (ψ_e t) x)⟫ =
          ∫ x in periodicBox d L,
            (vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫ -
              vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫ -
              ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫ +
              ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫) :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
          rw [inner_sub_right]; ring
      have ea1 := integral_add (f := fun x ↦
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫ -
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫ -
            ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)
        (g := fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)
        ((hI_rho_Eφ.sub hI_rho_Eψ).sub hI_rhoe_Eφ) hI_rhoe_Eψ
      have es1 := integral_sub (f := fun x ↦
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫ -
            vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)
        (g := fun x ↦ ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)
        (hI_rho_Eφ.sub hI_rho_Eψ) hI_rhoe_Eφ
      have es2 := integral_sub hI_rho_Eφ hI_rho_Eψ
      rw [hcon_e, ea1, es1, es2]
    have h_swap_rhoE : ∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * ⟪-spatialGrad d (φ t) x, u_e t x⟫ =
        ∫ x in periodicBox d L,
          vlasovMacroscopicDensity d f t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫ :=
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by
        rw [real_inner_comm]
    rw [h1_c, h2_c, h_kin_split, h_el_split, h_swap_rhoE]
    ring
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

end BrenierIdentity

end KineticTransport
