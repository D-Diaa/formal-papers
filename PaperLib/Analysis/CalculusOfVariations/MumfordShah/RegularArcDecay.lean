/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry

import Mathlib.MeasureTheory.Function.Jacobian
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.NeumannDecay
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Diffeomorphic Flattening and Two-Sided Morrey Gradient Decay

This module develops two reusable ingredients for planar Mumford–Shah regularity along an interior
$C^1$ regular arc:

1. **General diffeomorphic flattening of the weak Neumann equation**
   (`PaperLib.MumfordShah.flattening_pullback_neumann`): given any $C^1$ diffeomorphism `Φ` mapping
   `ball (0 : E2) R₁` into `complexToE2 '' ball (0 : ℂ) R₀` and taking `upperHalfBallE2 R₁` onto
   `upperHalfGraph R₀ φ`, pulling back a Dirichlet Mumford–Shah minimizer produces a `W^{1,2}`
   function on `upperHalfBallC R₁` solving the homogeneous weak Neumann problem for
   `TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)`. This lemma is reused both for the shear
   flattening below and for the orthogonalized $C^{1,1/2}$ flattening in `TwoSidedExtension`.
2. **Two-sided Morrey gradient energy decay**
   (`PaperLib.MumfordShah.exists_morrey_gradient_decay_of_c1_graph`): flattening a small-slope
   $C^1$ graph via the vertical shear `Φ(s, t) = (s, t + φ(s))`, reflecting evenly across `{t = 0}`
   (`PaperLib.MumfordShah.exists_w1p_evenReflection_neumann_complex`), applying the
   small-oscillation Morrey decay (`PaperLib.MumfordShah.exists_morrey_gradient_decay_smallOsc`),
   and repeating on the lower side via complex conjugation yields uniform gradient decay
   `∫_{ball (s, φ(s)) ρ \ K} ‖Du‖² ≤ C₁ * ρ^(3/2)`.

## Main results

- `PaperLib.MumfordShah.exists_weakFDeriv_of_isMSDirichletMinimizer`
- `PaperLib.MumfordShah.flattening_pullback_neumann`
- `PaperLib.MumfordShah.exists_morrey_gradient_decay_of_c1_graph`

## References

- C. De Lellis and M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the
  Plane*, EMS Monographs in Mathematics, EMS Press, 2025, Chapter 3.
- M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 5.
-/

public section

namespace PaperLib.MumfordShah

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Weak derivative extraction for Dirichlet Mumford–Shah minimizers -/

/-- Extract a weak Fréchet derivative `Du` on `Opens.interior Kᶜ` with `L²` integrability on
`B \ K` from any Dirichlet Mumford–Shah minimizer. -/
theorem exists_weakFDeriv_of_isMSDirichletMinimizer {B K : Set ℂ} {g u : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K) :
    ∃ Du : ℂ → ℂ →L[ℝ] ℝ,
      TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du ∧
      MemLp Du 2 (volume.restrict (B \ K)) := by
  classical
  have hadm := hmin.isMSDirichletAdmissible
  rw [isMSDirichletAdmissible_def] at hadm
  obtain ⟨hKcl, -, hW, hE⟩ := hadm
  have hKc_open : IsOpen Kᶜ := hKcl.isOpen_compl
  have hInt_eq : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc_open.interior_eq
  obtain ⟨-, Du, hDu, -⟩ :=
    (TauCeti.memWkpLoc_succ_iff_of_isOpen (Ω := Opens.interior Kᶜ)).1 (by rwa [hInt_eq])
  refine ⟨Du, hDu, ?_⟩
  have hsub : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    rw [hInt_eq]; exact fun z hz ↦ hz.2
  have hE_dir : dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) < ⊤ := by
    rw [msDirichletEnergy_def] at hE
    exact lt_of_le_of_lt le_self_add hE
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsub] at hE_dir
  have hmeas : AEStronglyMeasurable Du (volume.restrict (B \ K)) :=
    (hDu.locallyIntegrableOn_deriv.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
  have hpow : (∫⁻ z in B \ K, ‖Du z‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z in B \ K, ENNReal.ofReal (‖Du z‖ ^ 2) := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hpow]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE_dir.ne

/-! ### General diffeomorphic flattening of the weak Neumann equation -/

/-- The Euclidean-space gradient of a pulled-back scalar function `f ∘ complexToE2.symm ∘ Φ`
transforms by `(fderiv ℝ Φ x).adjoint`. -/
private theorem toDual_symm_comp_fderiv_eq_adjoint (L : E2 →L[ℝ] E2) (ℓ : ℂ →L[ℝ] ℝ) :
    complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm
      (ℓ.comp ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
        (L.comp (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))))) =
      L.adjoint (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm ℓ)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ⟪complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm
      (ℓ.comp ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
        (L.comp (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))))), v⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ ℂ).symm
        (ℓ.comp ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
          (L.comp (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2)))),
        complexToE2.symm v⟫_ℝ := by
    conv_lhs => rw [← complexToE2.apply_symm_apply v]
    exact complexToE2.inner_map_map _ _
  have h2 : ⟪complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm ℓ), L v⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ ℂ).symm ℓ, complexToE2.symm (L v)⟫_ℝ := by
    conv_lhs => rw [← complexToE2.apply_symm_apply (L v)]
    exact complexToE2.inner_map_map _ _
  rw [h1, h2, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  simp

/-- **General diffeomorphic flattening of the weak Neumann equation.** Let `(u, K)` be a Dirichlet
Mumford–Shah minimizer on `(B, g)` with `K ∩ ball 0 R₀ = {z | z.im = φ z.re}` and weak derivative
`Du`. Let `Φ : E2 → E2` be a `C¹` diffeomorphism from `ball (0 : E2) R₁` onto an open set
`V ⊆ complexToE2 '' ball (0 : ℂ) R₀` with `C¹` inverse `Ψ`, uniformly bounded derivative and
Jacobian bounded below on `ball 0 R₁`, such that `0 < x 1 ↔ φ ((Φ x) 0) < (Φ x) 1` on `ball 0 R₁`.
Then `v(z) := piecewise B u g (complexToE2.symm (Φ (complexToE2 z)))` lies in
`W^{1,2}_loc(upperHalfBallC R₁)` with `L²` weak derivative `Dv` and satisfies the homogeneous weak
Neumann equation on `upperHalfBallE2 R₁` for `TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)`. -/
theorem flattening_pullback_neumann {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K)
    {R₀ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hballB : ball (0 : ℂ) R₀ ⊆ B)
    (hK_eq : K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re})
    {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hDu : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
      (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du)
    (hDu_L2 : MemLp Du 2 (volume.restrict (B \ K)))
    {R₁ : ℝ} (hR₁ : 0 < R₁) {Φ Ψ : E2 → E2} {V : Set E2}
    (hV_open : IsOpen V) (hV_sub : V ⊆ complexToE2 '' ball (0 : ℂ) R₀)
    (hΦ_maps : MapsTo Φ (ball (0 : E2) R₁) V) (_hΨ_maps : MapsTo Ψ V (ball (0 : E2) R₁))
    (hΨΦ : LeftInvOn Ψ Φ (ball (0 : E2) R₁)) (hΦΨ : LeftInvOn Φ Ψ V)
    (hΦ_cd : ContDiffOn ℝ 1 Φ (ball (0 : E2) R₁)) (hΨ_cd : ContDiffOn ℝ 1 Ψ V)
    (hΦ_pos : ∀ x ∈ ball (0 : E2) R₁, 0 < x 1 ↔ φ ((Φ x) 0) < (Φ x) 1)
    {L_Φ c_Φ : ℝ} (hc_Φ : 0 < c_Φ)
    (hΦ_lip : ∀ x ∈ ball (0 : E2) R₁, ‖fderiv ℝ Φ x‖ ≤ L_Φ)
    (hΦ_det : ∀ x ∈ ball (0 : E2) R₁, c_Φ ≤ |(fderiv ℝ Φ x).det|) :
    let w := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
    let v : ℂ → ℝ := fun z ↦ w (complexToE2.symm (Φ (complexToE2 z)))
    let Dv : ℂ → ℂ →L[ℝ] ℝ := fun z ↦
      (Du (complexToE2.symm (Φ (complexToE2 z)))).comp
        ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
          ((fderiv ℝ Φ (complexToE2 z)).comp
            (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2)))
    TauCeti.MemWkpLoc 2 (upperHalfBallC R₁) 1 v ∧
    TauCeti.HasWeakFDerivOn volume ⟨upperHalfBallC R₁, isOpen_upperHalfBallC R₁⟩ v Dv ∧
    MemLp Dv 2 (volume.restrict (upperHalfBallC R₁)) ∧
    (∀ x ∈ upperHalfBallE2 R₁,
      complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x))) =
        (fderiv ℝ Φ x).adjoint
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Du (complexToE2.symm (Φ x)))))) ∧
    (∀ ψ : 𝓓((⟨ball (0 : E2) R₁, isOpen_ball⟩ : Opens E2), ℝ),
      ∫ x in upperHalfBallE2 R₁,
        TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) x)
          (∇ (ψ : E2 → ℝ) x)
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x)))) = 0) := by
  classical
  dsimp only
  set w : ℂ → ℝ := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
  set ΦC : ℂ → ℂ := fun z ↦ complexToE2.symm (Φ (complexToE2 z))
  set v : ℂ → ℝ := fun z ↦ w (ΦC z)
  set Dv : ℂ → ℂ →L[ℝ] ℝ := fun z ↦
    (Du (ΦC z)).comp
      ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
        ((fderiv ℝ Φ (complexToE2 z)).comp
          (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2)))
  have hKcl : IsClosed K := hmin.isMSDirichletAdmissible.isClosed
  have hInt_eq : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKcl.isOpen_compl.interior_eq
  -- Basic mapping properties of `Φ` and `ΦC`.
  have hΦ_inj : InjOn Φ (ball (0 : E2) R₁) := hΨΦ.injOn
  have hΦ_det_ne : ∀ x ∈ ball (0 : E2) R₁, (fderiv ℝ Φ x).det ≠ 0 := fun x hx ↦
    abs_pos.1 (lt_of_lt_of_le hc_Φ (hΦ_det x hx))
  have hΦ_ballC : ∀ x ∈ ball (0 : E2) R₁, complexToE2.symm (Φ x) ∈ ball (0 : ℂ) R₀ := by
    intro x hx
    obtain ⟨z, hz, hzeq⟩ := hV_sub (hΦ_maps hx)
    rw [← hzeq, complexToE2.symm_apply_apply]
    exact hz
  have hupperE2_sub : upperHalfBallE2 R₁ ⊆ ball (0 : E2) R₁ := fun _ hx ↦
    (mem_upperHalfBallE2.1 hx).1
  have hupperC_sub : upperHalfBallC R₁ ⊆ ball (0 : ℂ) R₁ := fun _ hz ↦
    (mem_upperHalfBallC.1 hz).1
  have hΦ_upper : ∀ x ∈ upperHalfBallE2 R₁, complexToE2.symm (Φ x) ∈ upperHalfGraph R₀ φ := by
    intro x hx
    rw [mem_upperHalfBallE2] at hx
    rw [mem_upperHalfGraph]
    refine ⟨hΦ_ballC x hx.1, ?_⟩
    simpa [complexToE2_symm_re, complexToE2_symm_im] using (hΦ_pos x hx.1).1 hx.2
  have hΦC_maps_upper : MapsTo ΦC (upperHalfBallC R₁) (upperHalfGraph R₀ φ) := by
    intro z hz
    rw [mem_upperHalfBallC] at hz
    have hx : complexToE2 z ∈ upperHalfBallE2 R₁ := by
      rw [mem_upperHalfBallE2]
      exact ⟨by simpa [mem_ball, dist_zero_right] using hz.1,
        by simpa [complexToE2_apply_one] using hz.2⟩
    exact hΦ_upper (complexToE2 z) hx
  have hU₁_sub_Kc : upperHalfGraph R₀ φ ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    rw [hInt_eq]
    intro z hz hzK
    rw [mem_upperHalfGraph] at hz
    have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hzK, hz.1⟩
    rw [hK_eq] at hmem
    linarith [hmem.2, hz.2]
  have hU₁_sub_BK : upperHalfGraph R₀ φ ⊆ B \ K := fun z hz ↦
    ⟨hballB (mem_upperHalfGraph.1 hz).1, by have := hU₁_sub_Kc hz; rwa [hInt_eq] at this⟩
  -- `ΦC` is `C¹` and injective on `ball (0 : ℂ) R₁`, with `fderiv ℝ ΦC z` matching the formula.
  have hΦC_cd : ContDiffOn ℝ 1 ΦC (ball (0 : ℂ) R₁) := by
    have h1 : ContDiffOn ℝ 1 (Φ ∘ complexToE2) (ball (0 : ℂ) R₁) :=
      hΦ_cd.comp complexToE2.toContinuousLinearEquiv.contDiff.contDiffOn
        (fun z hz ↦ by simpa [mem_ball, dist_zero_right] using hz)
    exact complexToE2.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  have hΦC_fderiv : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ ΦC z =
        (complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
          ((fderiv ℝ Φ (complexToE2 z)).comp
            (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2)) := by
    intro z hz
    have hx : complexToE2 z ∈ ball (0 : E2) R₁ := by simpa [mem_ball, dist_zero_right] using hz
    have hdiffΦ : DifferentiableAt ℝ Φ (complexToE2 z) :=
      (hΦ_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
    have h1 := (complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt).comp z
      (hdiffΦ.hasFDerivAt.comp z complexToE2.toContinuousLinearEquiv.hasFDerivAt)
    exact h1.fderiv
  have hΦC_det_ne : ∀ z ∈ ball (0 : ℂ) R₁, (fderiv ℝ ΦC z).det ≠ 0 := by
    intro z hz
    rw [hΦC_fderiv z hz]
    have hx : complexToE2 z ∈ ball (0 : E2) R₁ := by simpa [mem_ball, dist_zero_right] using hz
    have hdet_eq :
        ((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
          ((fderiv ℝ Φ (complexToE2 z)).comp
            (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))).det =
          (fderiv ℝ Φ (complexToE2 z)).det := by
      let e : E2 ≃ₗ[ℝ] ℂ := complexToE2.symm.toLinearEquiv
      have hconj :
          (((complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
            ((fderiv ℝ Φ (complexToE2 z)).comp
              (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))) : ℂ →ₗ[ℝ] ℂ) =
            (e : E2 →ₗ[ℝ] ℂ).comp (((fderiv ℝ Φ (complexToE2 z)) : E2 →ₗ[ℝ] E2).comp
              (e.symm : ℂ →ₗ[ℝ] E2)) := rfl
      change LinearMap.det _ = LinearMap.det _
      rw [hconj, LinearMap.det_conj]
    rw [hdet_eq]
    exact hΦ_det_ne _ hx
  have hΦC_inj : InjOn ΦC (ball (0 : ℂ) R₁) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 : Φ (complexToE2 z₁) = Φ (complexToE2 z₂) := complexToE2.symm.injective heq
    have h2 : complexToE2 z₁ = complexToE2 z₂ :=
      hΦ_inj (by simpa [mem_ball, dist_zero_right] using hz₁)
        (by simpa [mem_ball, dist_zero_right] using hz₂) h1
    exact complexToE2.injective h2
  -- (2) Weak derivative `Dv` of `v` on `upperHalfBallC R₁`.
  have hDv : TauCeti.HasWeakFDerivOn volume ⟨upperHalfBallC R₁, isOpen_upperHalfBallC R₁⟩ v Dv := by
    have hcomp := hDu.comp_contDiffOn_diffeo
      (U := ⟨upperHalfBallC R₁, isOpen_upperHalfBallC R₁⟩)
      (hΦC_cd.mono hupperC_sub)
      (hΦC_inj.mono hupperC_sub)
      (fun z hz ↦ hΦC_det_ne z (hupperC_sub hz))
      (fun z hz ↦ hU₁_sub_Kc (hΦC_maps_upper hz))
    refine hcomp.congr_ae_deriv ?_
    exact (ae_restrict_iff' (isOpen_upperHalfBallC R₁).measurableSet).2
      (Eventually.of_forall fun z hz ↦ by simp only [Dv, hΦC_fderiv z (hupperC_sub hz)])
  -- (3) `MemLp Dv 2 (volume.restrict (upperHalfBallC R₁))`.
  have hDv_L2 : MemLp Dv 2 (volume.restrict (upperHalfBallC R₁)) := by
    have hmeas : AEStronglyMeasurable Dv (volume.restrict (upperHalfBallC R₁)) :=
      hDv.locallyIntegrableOn_deriv.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
    have hL_nonneg : 0 ≤ L_Φ := by
      have h0 : (0 : E2) ∈ ball (0 : E2) R₁ := mem_ball_self hR₁
      exact (norm_nonneg _).trans (hΦ_lip 0 h0)
    have hDu_int : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (B \ K) volume :=
      hDu_L2.integrable_norm_pow two_ne_zero
    have hbound : ∫⁻ z in upperHalfBallC R₁, ‖Dv z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (L_Φ ^ 2 / c_Φ * ∫ z in B \ K, ‖Du z‖ ^ 2) := by
      have hpre : complexToE2.symm ⁻¹' upperHalfBallC R₁ = upperHalfBallE2 R₁ := by
        ext x; simp [mem_ball, dist_zero_right]
      have hmp := complexToE2.symm.measurePreserving
      have hemb := complexToE2.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hstep1 : ∫⁻ z in upperHalfBallC R₁, ‖Dv z‖ₑ ^ (2 : ℝ) =
          ∫⁻ x in upperHalfBallE2 R₁, ‖Dv (complexToE2.symm x)‖ₑ ^ (2 : ℝ) := by
        rw [← hpre]
        exact (hmp.setLIntegral_comp_preimage_emb hemb (fun z ↦ ‖Dv z‖ₑ ^ (2 : ℝ))
          (upperHalfBallC R₁)).symm
      rw [hstep1]
      have hpt : ∀ x ∈ upperHalfBallE2 R₁,
          ‖Dv (complexToE2.symm x)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              (ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                ENNReal.ofReal (‖Du (complexToE2.symm (Φ x))‖ ^ 2)) := by
        intro x hx
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hDv_le : ‖Dv (complexToE2.symm x)‖ ≤ L_Φ * ‖Du (complexToE2.symm (Φ x))‖ := by
          have h1 : ‖Dv (complexToE2.symm x)‖ ≤
              ‖Du (complexToE2.symm (Φ x))‖ *
                ‖(complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
                  ((fderiv ℝ Φ x).comp
                    (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))‖ := by
            simpa [Dv, ΦC] using ContinuousLinearMap.opNorm_comp_le _ _
          have h2 : ‖(complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).comp
              ((fderiv ℝ Φ x).comp
                (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2))‖ ≤ L_Φ := by
            refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun z ↦ ?_
            change ‖complexToE2.symm ((fderiv ℝ Φ x) (complexToE2 z))‖ ≤ L_Φ * ‖z‖
            rw [complexToE2.symm.norm_map]
            calc ‖(fderiv ℝ Φ x) (complexToE2 z)‖
                ≤ ‖fderiv ℝ Φ x‖ * ‖complexToE2 z‖ := (fderiv ℝ Φ x).le_opNorm _
              _ = ‖fderiv ℝ Φ x‖ * ‖z‖ := by rw [complexToE2.norm_map]
              _ ≤ L_Φ * ‖z‖ := mul_le_mul_of_nonneg_right (hΦ_lip x (hupperE2_sub hx))
                  (norm_nonneg z)
          calc ‖Dv (complexToE2.symm x)‖
              ≤ ‖Du (complexToE2.symm (Φ x))‖ * L_Φ := h1.trans (mul_le_mul_of_nonneg_left h2
                (norm_nonneg _))
            _ = L_Φ * ‖Du (complexToE2.symm (Φ x))‖ := mul_comm _ _
        have hsq : ‖Dv (complexToE2.symm x)‖ ^ 2 ≤
            L_Φ ^ 2 * ‖Du (complexToE2.symm (Φ x))‖ ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) hDv_le 2
          rwa [mul_pow] at h
        have hdet_ge : 1 ≤ |(fderiv ℝ Φ x).det| / c_Φ :=
          (one_le_div hc_Φ).2 (hΦ_det x (hupperE2_sub hx))
        calc ‖Dv (complexToE2.symm x)‖ ^ 2
            ≤ L_Φ ^ 2 * ‖Du (complexToE2.symm (Φ x))‖ ^ 2 := hsq
          _ = 1 * (L_Φ ^ 2 * ‖Du (complexToE2.symm (Φ x))‖ ^ 2) := (one_mul _).symm
          _ ≤ (|(fderiv ℝ Φ x).det| / c_Φ) * (L_Φ ^ 2 * ‖Du (complexToE2.symm (Φ x))‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hdet_ge (by positivity)
          _ = L_Φ ^ 2 / c_Φ * (|(fderiv ℝ Φ x).det| * ‖Du (complexToE2.symm (Φ x))‖ ^ 2) := by
              ring
      calc ∫⁻ x in upperHalfBallE2 R₁, ‖Dv (complexToE2.symm x)‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in upperHalfBallE2 R₁, ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              (ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                ENNReal.ofReal (‖Du (complexToE2.symm (Φ x))‖ ^ 2)) :=
            setLIntegral_mono' (isOpen_upperHalfBallE2 R₁).measurableSet hpt
        _ = ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              ∫⁻ x in upperHalfBallE2 R₁,
                ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                  ENNReal.ofReal (‖Du (complexToE2.symm (Φ x))‖ ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              ∫⁻ y in Φ '' upperHalfBallE2 R₁, ENNReal.ofReal (‖Du (complexToE2.symm y)‖ ^ 2) := by
            congr 1
            symm
            exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
              (isOpen_upperHalfBallE2 R₁).measurableSet
              (fun x hx ↦ ((hΦ_cd.differentiableOn one_ne_zero).differentiableAt
                (isOpen_ball.mem_nhds (hupperE2_sub hx))).hasFDerivAt.hasFDerivWithinAt)
              (hΦ_inj.mono hupperE2_sub)
              (fun y ↦ ENNReal.ofReal (‖Du (complexToE2.symm y)‖ ^ 2))
        _ ≤ ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              ∫⁻ y in complexToE2.symm ⁻¹' (B \ K),
                ENNReal.ofReal (‖Du (complexToE2.symm y)‖ ^ 2) := by
            gcongr
            rintro y ⟨x, hx, rfl⟩
            exact hU₁_sub_BK (hΦ_upper x hx)
        _ = ENNReal.ofReal (L_Φ ^ 2 / c_Φ) *
              ∫⁻ z in B \ K, ENNReal.ofReal (‖Du z‖ ^ 2) := by
            congr 1
            exact hmp.setLIntegral_comp_preimage_emb hemb
              (fun z ↦ ENNReal.ofReal (‖Du z‖ ^ 2)) (B \ K)
        _ = ENNReal.ofReal (L_Φ ^ 2 / c_Φ * ∫ z in B \ K, ‖Du z‖ ^ 2) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hDu_int
              (Eventually.of_forall fun _ ↦ sq_nonneg _),
              ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  -- (1) `MemWkpLoc 2 (upperHalfBallC R₁) 1 v`.
  have hv_wkp : TauCeti.MemWkpLoc 2 (upperHalfBallC R₁) 1 v := by
    have hW_u : TauCeti.MemWkpLoc 2 Kᶜ 1 w := by
      have hadm := hmin.isMSDirichletAdmissible
      rw [isMSDirichletAdmissible_def] at hadm
      exact hadm.2.2.1
    obtain ⟨hw_lp, -, -, -⟩ :=
      (TauCeti.memWkpLoc_succ_iff_of_isOpen (Ω := Opens.interior Kᶜ)).1 (by rwa [hInt_eq])
    refine (TauCeti.memWkpLoc_succ_iff_of_isOpen
      (Ω := ⟨upperHalfBallC R₁, isOpen_upperHalfBallC R₁⟩)).2 ⟨?_, Dv, hDv, ?_⟩
    · refine TauCeti.memLpLoc_iff.2 fun C hCU hCc ↦ ?_
      have hC_img_sub : ΦC '' C ⊆ (Opens.interior Kᶜ : Set ℂ) := by
        rintro _ ⟨z, hzC, rfl⟩
        exact hU₁_sub_Kc (hΦC_maps_upper (hCU hzC))
      have hC_img_c : IsCompact (ΦC '' C) :=
        hCc.image_of_continuousOn ((hΦC_cd.continuousOn).mono
          (hCU.trans hupperC_sub))
      have hw_C : MemLp w 2 (volume.restrict (ΦC '' C)) :=
        (TauCeti.memLpLoc_iff.1 hw_lp) (ΦC '' C) hC_img_sub hC_img_c
      have hw_int : IntegrableOn (fun z ↦ ‖w z‖ ^ 2) (ΦC '' C) volume :=
        hw_C.integrable_norm_pow two_ne_zero
      have hv_meas : AEStronglyMeasurable v (volume.restrict C) :=
        hDv.locallyIntegrableOn.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hCU le_rfl)
      rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hv_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
      have hC_m : MeasurableSet C := hCc.measurableSet
      have hbound : ∫⁻ z in C, ‖v z‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c_Φ⁻¹ * ∫ y in ΦC '' C, ‖w y‖ ^ 2) := by
        have hmp := complexToE2.symm.measurePreserving
        have hemb := complexToE2.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        set CE : Set E2 := complexToE2 '' C
        have hCE_pre : complexToE2.symm ⁻¹' C = CE := by
          ext x
          exact ⟨fun hx ↦ ⟨complexToE2.symm x, hx, complexToE2.apply_symm_apply x⟩,
            by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
        have hCE_m : MeasurableSet CE := by
          rw [← hCE_pre]; exact hC_m.preimage complexToE2.symm.continuous.measurable
        have hCE_sub : CE ⊆ ball (0 : E2) R₁ := by
          rintro _ ⟨z, hzC, rfl⟩
          simpa [mem_ball, dist_zero_right] using hupperC_sub (hCU hzC)
        have hstep1 : ∫⁻ z in C, ‖v z‖ₑ ^ (2 : ℝ) =
            ∫⁻ x in CE, ‖w (complexToE2.symm (Φ x))‖ₑ ^ (2 : ℝ) := by
          rw [← hCE_pre, ← hmp.setLIntegral_comp_preimage_emb hemb (fun z ↦ ‖v z‖ₑ ^ (2 : ℝ)) C]
          refine lintegral_congr fun x ↦ ?_
          simp [v, ΦC]
        rw [hstep1]
        have hpt : ∀ x ∈ CE, ‖w (complexToE2.symm (Φ x))‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal c_Φ⁻¹ *
              (ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                ENNReal.ofReal (‖w (complexToE2.symm (Φ x))‖ ^ 2)) := by
          intro x hx
          rw [← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ c_Φ⁻¹ * |(fderiv ℝ Φ x).det| := by
            rw [inv_mul_eq_div, one_le_div hc_Φ]
            exact hΦ_det x (hCE_sub hx)
          calc ‖w (complexToE2.symm (Φ x))‖ ^ 2
              = 1 * ‖w (complexToE2.symm (Φ x))‖ ^ 2 := (one_mul _).symm
            _ ≤ (c_Φ⁻¹ * |(fderiv ℝ Φ x).det|) * ‖w (complexToE2.symm (Φ x))‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = c_Φ⁻¹ * (|(fderiv ℝ Φ x).det| * ‖w (complexToE2.symm (Φ x))‖ ^ 2) :=
                mul_assoc _ _ _
        have himg_eq : complexToE2.symm ⁻¹' (ΦC '' C) = Φ '' CE := by
          ext y
          constructor
          · rintro ⟨z, hzC, hzeq⟩
            refine ⟨complexToE2 z, ⟨z, hzC, rfl⟩, ?_⟩
            exact complexToE2.symm.injective hzeq
          · rintro ⟨x, ⟨z, hzC, rfl⟩, rfl⟩
            exact ⟨z, hzC, rfl⟩
        calc ∫⁻ x in CE, ‖w (complexToE2.symm (Φ x))‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ x in CE, ENNReal.ofReal c_Φ⁻¹ *
                (ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                  ENNReal.ofReal (‖w (complexToE2.symm (Φ x))‖ ^ 2)) :=
              setLIntegral_mono' hCE_m hpt
          _ = ENNReal.ofReal c_Φ⁻¹ *
                ∫⁻ x in CE, ENNReal.ofReal |(fderiv ℝ Φ x).det| *
                  ENNReal.ofReal (‖w (complexToE2.symm (Φ x))‖ ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal c_Φ⁻¹ *
                ∫⁻ y in Φ '' CE, ENNReal.ofReal (‖w (complexToE2.symm y)‖ ^ 2) := by
              congr 1
              symm
              exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hCE_m
                (fun x hx ↦ ((hΦ_cd.differentiableOn one_ne_zero).differentiableAt
                  (isOpen_ball.mem_nhds (hCE_sub hx))).hasFDerivAt.hasFDerivWithinAt)
                (hΦ_inj.mono hCE_sub)
                (fun y ↦ ENNReal.ofReal (‖w (complexToE2.symm y)‖ ^ 2))
          _ = ENNReal.ofReal c_Φ⁻¹ *
                ∫⁻ y in ΦC '' C, ENNReal.ofReal (‖w y‖ ^ 2) := by
              congr 1
              rw [← himg_eq]
              exact hmp.setLIntegral_comp_preimage_emb hemb
                (fun y ↦ ENNReal.ofReal (‖w y‖ ^ 2)) (ΦC '' C)
          _ = ENNReal.ofReal (c_Φ⁻¹ * ∫ y in ΦC '' C, ‖w y‖ ^ 2) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hw_int
                (Eventually.of_forall fun _ ↦ sq_nonneg _),
                ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
    · refine TauCeti.memWkpLoc_zero_iff.2 (TauCeti.memLpLoc_iff.2 fun C hCU _ ↦ ?_)
      exact hDv_L2.mono_measure (Measure.restrict_mono hCU le_rfl)
  -- (4) Pointwise gradient pullback formula on `upperHalfBallE2 R₁`.
  have hgrad_eq : ∀ x ∈ upperHalfBallE2 R₁,
      complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x))) =
        (fderiv ℝ Φ x).adjoint
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Du (complexToE2.symm (Φ x))))) := by
    intro x _
    simpa [Dv, ΦC] using toDual_symm_comp_fderiv_eq_adjoint (fderiv ℝ Φ x)
      (Du (complexToE2.symm (Φ x)))
  -- (5) Weak Neumann equation for `pullbackPrincipal Φ (fun _ ↦ 1)`.
  refine ⟨hv_wkp, hDv, hDv_L2, hgrad_eq, fun ψ ↦ ?_⟩
  let ηE : E2 → ℝ := fun y ↦ if y ∈ V then ψ (Ψ y) else 0
  let η : ℂ → ℝ := fun z ↦ ηE (complexToE2 z)
  have hψ_supp_c : IsCompact (tsupport (ψ : E2 → ℝ)) := ψ.hasCompactSupport
  have hψ_supp_sub : tsupport (ψ : E2 → ℝ) ⊆ ball (0 : E2) R₁ := ψ.tsupport_subset
  have hKψ_c : IsCompact (Φ '' tsupport (ψ : E2 → ℝ)) :=
    hψ_supp_c.image_of_continuousOn (hΦ_cd.continuousOn.mono hψ_supp_sub)
  have hKψ_sub_V : Φ '' tsupport (ψ : E2 → ℝ) ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩; exact hΦ_maps (hψ_supp_sub hx)
  have hηE_zero : ∀ y ∉ Φ '' tsupport (ψ : E2 → ℝ), ηE y = 0 := by
    intro y hy
    by_cases hyV : y ∈ V
    · simp only [ηE, hyV, ↓reduceIte]
      have hnotin : Ψ y ∉ tsupport (ψ : E2 → ℝ) := fun hmem ↦
        hy ⟨Ψ y, hmem, hΦΨ hyV⟩
      exact image_eq_zero_of_notMem_tsupport hnotin
    · simp [ηE, hyV]
  have hηE_cd : ContDiff ℝ 1 ηE := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hyV : y ∈ V
    · have hev : ηE =ᶠ[𝓝 y] fun z ↦ ψ (Ψ z) := by
        filter_upwards [hV_open.mem_nhds hyV] with z hz
        simp [ηE, hz]
      have hψ_cd : ContDiffAt ℝ 1 (ψ : E2 → ℝ) (Ψ y) :=
        (ψ.contDiff.of_le (by simp)).contDiffAt
      have hΨ_at : ContDiffAt ℝ 1 Ψ y := (hΨ_cd y hyV).contDiffAt (hV_open.mem_nhds hyV)
      exact (hψ_cd.comp y hΨ_at).congr_of_eventuallyEq hev
    · have hnotin : y ∉ Φ '' tsupport (ψ : E2 → ℝ) := fun h ↦ hyV (hKψ_sub_V h)
      have hev : ηE =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hKψ_c.isClosed.isOpen_compl.mem_nhds hnotin] with z hz
        exact hηE_zero z hz
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hη_cd : ContDiff ℝ 1 η := hηE_cd.comp complexToE2.toContinuousLinearEquiv.contDiff
  have hη_tsupp : tsupport η ⊆ complexToE2.symm '' (Φ '' tsupport (ψ : E2 → ℝ)) := by
    refine closure_minimal (fun z hz ↦ ?_)
      (hKψ_c.image complexToE2.symm.continuous).isClosed
    have hmem : complexToE2 z ∈ Φ '' tsupport (ψ : E2 → ℝ) := by
      by_contra hnot; exact hz (hηE_zero _ hnot)
    exact ⟨complexToE2 z, hmem, complexToE2.symm_apply_apply z⟩
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact
      (hKψ_c.image complexToE2.symm.continuous) (subset_tsupport η |>.trans hη_tsupp)
  have hη_sub : tsupport η ⊆ ball (0 : ℂ) R₀ := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hη_tsupp hz
    obtain ⟨w, hw, hweq⟩ := hV_sub (hKψ_sub_V hy)
    rw [← hweq, complexToE2.symm_apply_apply]
    exact hw
  -- Apply `neumann_eq_upperHalfGraph` to `η`.
  have hN0 := neumann_eq_upperHalfGraph hBo hmin hφ hballB hK_eq hDu hη_cd hη_supp hη_sub
  -- Transport `hN0` to `E2` and restrict from `complexToE2 '' upperHalfGraph R₀ φ` to
  -- `Φ '' upperHalfBallE2 R₁`.
  have hmp := complexToE2.symm.measurePreserving
  have hemb := complexToE2.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre_U₁ : complexToE2.symm ⁻¹' upperHalfGraph R₀ φ =
      complexToE2 '' upperHalfGraph R₀ φ := by
    ext y
    exact ⟨fun hy ↦ ⟨complexToE2.symm y, hy, complexToE2.apply_symm_apply y⟩,
      by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
  have hfderiv_η : ∀ y : E2,
      complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ η (complexToE2.symm y))) =
        ∇ ηE y := by
    intro y
    refine ext_inner_right ℝ fun v ↦ ?_
    have h1 : ⟪complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ η (complexToE2.symm y))), v⟫_ℝ =
        fderiv ℝ η (complexToE2.symm y) (complexToE2.symm v) := by
      conv_lhs => rw [← complexToE2.apply_symm_apply v]
      rw [complexToE2.inner_map_map, InnerProductSpace.toDual_symm_apply]
    have h2 : ⟪∇ ηE y, v⟫_ℝ = fderiv ℝ ηE y v := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1, h2]
    have hfd : fderiv ℝ η (complexToE2.symm y) =
        (fderiv ℝ ηE y).comp (complexToE2.toContinuousLinearEquiv : ℂ →L[ℝ] E2) := by
      have h0 : HasFDerivAt ηE (fderiv ℝ ηE y) (complexToE2 (complexToE2.symm y)) := by
        simpa [complexToE2.apply_symm_apply] using (hηE_cd.differentiable one_ne_zero y).hasFDerivAt
      have h := h0.comp (complexToE2.symm y) complexToE2.toContinuousLinearEquiv.hasFDerivAt
      exact h.fderiv
    rw [hfd, ContinuousLinearMap.comp_apply]
    simp
  have hN1 : ∫ y in complexToE2 '' upperHalfGraph R₀ φ,
      ⟪complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Du (complexToE2.symm y))),
        ∇ ηE y⟫_ℝ = 0 := by
    rw [← hpre_U₁]
    have htr := hmp.setIntegral_preimage_emb hemb
      (fun z ↦ ⟪(InnerProductSpace.toDual ℝ ℂ).symm (Du z),
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ η z)⟫_ℝ) (upperHalfGraph R₀ φ)
    rw [hN0] at htr
    rw [← htr]
    refine setIntegral_congr_fun
      ((isOpen_upperHalfGraph hφ).measurableSet.preimage complexToE2.symm.continuous.measurable)
      fun y _ ↦ ?_
    rw [← hfderiv_η y, complexToE2.inner_map_map]
  -- Outside `Φ '' upperHalfBallE2 R₁`, `∇ ηE y = 0` on `complexToE2 '' upperHalfGraph R₀ φ`.
  have hsub_img : Φ '' upperHalfBallE2 R₁ ⊆ complexToE2 '' upperHalfGraph R₀ φ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨complexToE2.symm (Φ x), hΦ_upper x hx, complexToE2.apply_symm_apply _⟩
  have himg_open : IsOpen (Φ '' upperHalfBallE2 R₁) := by
    have heq : Φ '' upperHalfBallE2 R₁ = V ∩ Ψ ⁻¹' upperHalfBallE2 R₁ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hΦ_maps (hupperE2_sub hx), ?_⟩
        change Ψ (Φ x) ∈ upperHalfBallE2 R₁
        rwa [hΨΦ (hupperE2_sub hx)]
      · rintro ⟨hyV, hyΨ⟩
        exact ⟨Ψ y, hyΨ, hΦΨ hyV⟩
    rw [heq]
    exact hΨ_cd.continuousOn.isOpen_inter_preimage hV_open (isOpen_upperHalfBallE2 R₁)
  have hzero_outside : ∀ y ∈ complexToE2 '' upperHalfGraph R₀ φ,
      y ∉ Φ '' upperHalfBallE2 R₁ → ∇ ηE y = 0 := by
    intro y hy hnot
    have hnotin : y ∉ Φ '' tsupport (ψ : E2 → ℝ) := by
      rintro ⟨x, hx, rfl⟩
      apply hnot
      refine ⟨x, ?_, rfl⟩
      rw [mem_upperHalfBallE2]
      refine ⟨hψ_supp_sub hx, ?_⟩
      obtain ⟨z, hz, hzeq⟩ := hy
      have h1 : complexToE2.symm (Φ x) = z := by rw [← hzeq, complexToE2.symm_apply_apply]
      have h2 : φ ((Φ x) 0) < (Φ x) 1 := by
        have := (mem_upperHalfGraph.1 hz).2
        rw [← h1] at this
        simpa [complexToE2_symm_re, complexToE2_symm_im] using this
      exact (hΦ_pos x (hψ_supp_sub hx)).2 h2
    have hev : ηE =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hKψ_c.isClosed.isOpen_compl.mem_nhds hnotin] with w hw
      exact hηE_zero w hw
    rw [gradient, hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]
    simp
  have hN2 : ∫ y in Φ '' upperHalfBallE2 R₁,
      ⟪complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Du (complexToE2.symm y))),
        ∇ ηE y⟫_ℝ = 0 := by
    have hU₁_E2_m : MeasurableSet (complexToE2 '' upperHalfGraph R₀ φ) := by
      rw [← hpre_U₁]
      exact (isOpen_upperHalfGraph hφ).measurableSet.preimage complexToE2.symm.continuous.measurable
    rw [← hN1]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU₁_E2_m.nullMeasurableSet hsub_img ?_
    filter_upwards with y hy
    rw [hzero_outside y hy.1 hy.2, inner_zero_right]
  -- Apply `integral_image_eq_integral_abs_det_fderiv_smul` to `hN2`.
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_upperHalfBallE2 R₁).measurableSet
    (fun x hx ↦ ((hΦ_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hupperE2_sub hx))).hasFDerivAt.hasFDerivWithinAt)
    (hΦ_inj.mono hupperE2_sub)] at hN2
  rw [← hN2]
  refine setIntegral_congr_fun (isOpen_upperHalfBallE2 R₁).measurableSet fun x hx ↦ ?_
  have hgradψ : ∇ (ψ : E2 → ℝ) x = (fderiv ℝ Φ x).adjoint (∇ ηE (Φ x)) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, gradient, gradient,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 x] ηE ∘ Φ := by
      filter_upwards [isOpen_ball.mem_nhds (hupperE2_sub hx)] with w hw
      simp only [Function.comp_apply, ηE, hΦ_maps hw, ↓reduceIte, hΨΦ hw]
    rw [hev.fderiv_eq]
    have hdiffΦ : DifferentiableAt ℝ Φ x :=
      (hΦ_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hupperE2_sub hx))
    have hcomp := (hηE_cd.differentiable one_ne_zero (Φ x)).hasFDerivAt.comp x hdiffΦ.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  rw [hgradψ, hgrad_eq x hx,
    TauCeti.PDE.matrixBilinearForm_pullbackPrincipal (fun _ ↦ 1) (hΦ_det_ne x (hupperE2_sub hx)),
    TauCeti.PDE.matrixBilinearForm_one_apply, real_inner_comm]
  simp only [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-! ### Vertical shear flattening and small-oscillation bound -/

/-- The vertical shear `Φ(s, t) = (s, t + φ(s))` flattening the graph `{y = φ(s)}` onto
`{t = 0}`. -/
noncomputable def shearMap (φ : ℝ → ℝ) (x : E2) : E2 :=
  WithLp.toLp 2 ![x 0, x 1 + φ (x 0)]

/-- Inverse vertical shear `Ψ(s, y) = (s, y - φ(s))`. -/
noncomputable def shearInv (φ : ℝ → ℝ) (y : E2) : E2 :=
  WithLp.toLp 2 ![y 0, y 1 - φ (y 0)]

private theorem shearInv_shearMap (φ : ℝ → ℝ) (x : E2) : shearInv φ (shearMap φ x) = x := by
  ext i; fin_cases i <;> simp [shearMap, shearInv]

private theorem shearMap_shearInv (φ : ℝ → ℝ) (y : E2) : shearMap φ (shearInv φ y) = y := by
  ext i; fin_cases i <;> simp [shearMap, shearInv]

private theorem contDiff_shearMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (shearMap φ) := by
  have h0 : ContDiff ℝ 1 (fun x : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 (fun x : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x +
      φ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add (hφ.comp h0)
  let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : E2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have heq : shearMap φ = fun x ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x) • e0 +
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x +
        φ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x)) • e1 := by
    ext x i; fin_cases i <;> simp [shearMap, e0, e1]
  rw [heq]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private theorem contDiff_shearInv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (shearInv φ) := by
  have h := contDiff_shearMap hφ.neg
  convert h using 1
  ext y i; fin_cases i <;> simp [shearMap, shearInv, sub_eq_add_neg]

private theorem fderiv_shearMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E2) :
    fderiv ℝ (shearMap φ) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; deriv φ (x 0), 1] := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; deriv φ (x 0), 1]
  let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : E2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hL_apply : ∀ v : E2, L v = (v 0) • e0 + (v 1 + deriv φ (x 0) * v 0) • e1 := by
    intro v
    ext i
    fin_cases i <;> simp [L, e0, e1, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, add_comm]
  have h0 : HasFDerivAt (fun z : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hφ0 : HasFDerivAt (fun z : E2 ↦ φ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z))
      ((deriv φ (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    have hd := ((hφ.differentiable one_ne_zero) (x 0)).hasDerivAt
    exact hd.comp_hasFDerivAt x h0
  have h1 : HasFDerivAt (fun z : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z +
      φ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z))
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        (deriv φ (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add hφ0
  have heq : shearMap φ = fun z ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z) • e0 +
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z +
        φ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z)) • e1 := by
    ext z i; fin_cases i <;> simp [shearMap, e0, e1]
  have hfd : HasFDerivAt (shearMap φ) L x := by
    rw [heq]
    have h := (h0.smul_const e0).add (h1.smul_const e1)
    convert h using 1
    ext v i
    rw [hL_apply v]
    simp [ContinuousLinearMap.smulRight_apply]
  exact hfd.fderiv

private theorem det_fderiv_shearMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E2) :
    (fderiv ℝ (shearMap φ) x).det = 1 := by
  rw [fderiv_shearMap hφ x, Matrix.det_toEuclideanCLM, Matrix.det_fin_two]
  simp

private theorem pullbackPrincipal_shearMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E2) :
    TauCeti.PDE.pullbackPrincipal (shearMap φ) (fun _ ↦ 1) x =
      !![(1 : ℝ), -deriv φ (x 0); -deriv φ (x 0), 1 + (deriv φ (x 0)) ^ 2] := by
  set m : ℝ := deriv φ (x 0)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; m, 1]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; -m, 1]
  have hM_inv : M⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TauCeti.PDE.pullbackPrincipal_apply, det_fderiv_shearMap hφ x, abs_one, one_smul,
    fderiv_shearMap hφ x, StarAlgEquiv.symm_apply_apply]
  change M⁻¹ * 1 * M⁻¹.transpose = _
  rw [hM_inv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Minv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Minv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Minv, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Minv, Matrix.mul_apply, Fin.sum_univ_two, sq, add_comm]

/-- Hyperplane reflection preserves the operator-norm deviation from the identity bilinear form. -/
private theorem norm_matrixBilinearForm_reflectPrincipal_sub_one_le
    {a : E2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E2} {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ y : E2, ‖TauCeti.PDE.matrixBilinearForm (a y) -
      TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ε) :
    ‖TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.reflectPrincipal e2Unit 0 a x) -
      TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ε := by
  by_cases hx : ⟪x, e2Unit⟫_ℝ < 0
  · let R : E2 ≃ₗᵢ[ℝ] E2 := (Submodule.span ℝ {e2Unit})ᗮ.reflection
    let y : E2 := TauCeti.hyperplaneReflection e2Unit 0 x
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun η ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε (norm_nonneg η)) fun ξ ↦ ?_
    have h1 := TauCeti.PDE.energyIntegrand_pullback_hyperplaneReflection (a := a)
      (b := (0 : E2 → E2)) (c := (0 : E2 → ℝ)) (ν := e2Unit) (c₀ := 0) (x := x) (0, ξ) (0, η)
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, Pi.zero_apply, mul_zero, inner_zero_left, add_zero] at h1
    have h2 : (TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.reflectPrincipal e2Unit 0 a x) -
        TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)) η ξ =
        (TauCeti.PDE.matrixBilinearForm (a y) -
          TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)) (R η) (R ξ) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, TauCeti.PDE.reflectPrincipal_of_lt hx]
      rw [h1, TauCeti.PDE.matrixBilinearForm_one_apply, TauCeti.PDE.matrixBilinearForm_one_apply]
      have hdot : R η ⬝ᵥ R ξ = η ⬝ᵥ ξ := by
        have hi := R.inner_map_map η ξ
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hi
        exact hi
      rw [hdot]
    rw [h2]
    calc ‖(TauCeti.PDE.matrixBilinearForm (a y) -
            TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)) (R η) (R ξ)‖
        ≤ ‖TauCeti.PDE.matrixBilinearForm (a y) -
            TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖R η‖ * ‖R ξ‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = ‖TauCeti.PDE.matrixBilinearForm (a y) -
            TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖η‖ * ‖ξ‖ := by
          rw [R.norm_map, R.norm_map]
      _ ≤ ε * ‖η‖ * ‖ξ‖ := by gcongr; exact ha y
  · rw [TauCeti.PDE.reflectPrincipal_of_le (not_lt.1 hx)]
    exact ha x

/-! ### Two-sided Morrey gradient decay along a small-slope $C^1$ graph -/

/-- One-sided Morrey gradient energy decay on `upperHalfGraph R₀ φ`. -/
private theorem exists_upper_morrey_gradient_decay_of_c1_graph
    {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hballB : ball (0 : ℂ) R₀ ⊆ B)
    (hK_eq : K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re})
    {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hDu : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
      (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du)
    (hDu_L2 : MemLp Du 2 (volume.restrict (B \ K)))
    {ε₀ C₀ : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 0 < C₀)
    (hdecay : ∀ {Ω : Opens E2} {a : E2 → Matrix (Fin 2) (Fin 2) ℝ},
      AEStronglyMeasurable a (volume.restrict (Ω : Set E2)) →
      (∀ x ∈ (Ω : Set E2), ‖TauCeti.PDE.matrixBilinearForm (a x) -
        TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ε₀) →
      ∀ {w : TauCeti.W1p volume Ω 2},
        (∀ ψ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 w
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) = 0) →
        ∀ {y : E2} {r ρ : ℝ}, ball y r ⊆ (Ω : Set E2) → 0 < ρ → ρ ≤ r →
          ∫ x in ball y ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
            C₀ * (ρ / r) ^ (3 / 2 : ℝ) * ∫ x in ball y r, ‖TauCeti.W1p.gradient w x‖ ^ 2)
    (hφ_lip : ∀ s : ℝ, |deriv φ s| ≤ min (1 / 4 : ℝ) (ε₀ / 3)) :
    ∃ C_up ≥ (0 : ℝ), ∀ s ∈ Icc (-(R₀ / 16)) (R₀ / 16), ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ / 16 →
      ∫ z in ball (⟨s, φ s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ φ, ‖Du z‖ ^ 2 ≤
        C_up * ρ ^ (3 / 2 : ℝ) := by
  have hε_le_quarter : ∀ s : ℝ, |deriv φ s| ≤ 1 / 4 := fun s ↦
    (hφ_lip s).trans (min_le_left _ _)
  have hε_le_eps : ∀ s : ℝ, |deriv φ s| ≤ ε₀ / 3 := fun s ↦
    (hφ_lip s).trans (min_le_right _ _)
  have hφ_mvt : ∀ s₁ s₂ : ℝ, |φ s₁ - φ s₂| ≤ (1 / 4 : ℝ) * |s₁ - s₂| := by
    intro s₁ s₂
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := φ) (s := univ) (C := 1 / 4)
      (fun t _ ↦ (hφ_cd.differentiable one_ne_zero) t)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hε_le_quarter t)
      convex_univ (mem_univ s₂) (mem_univ s₁)
    simpa [Real.norm_eq_abs] using h
  let R₁ : ℝ := R₀ / 2
  have hR₁_def : R₁ = R₀ / 2 := rfl
  have hR₁ : 0 < R₁ := half_pos hR₀
  let Φ : E2 → E2 := shearMap φ
  let Ψ : E2 → E2 := shearInv φ
  let V : Set E2 := Ψ ⁻¹' ball (0 : E2) R₁
  have hV_open : IsOpen V := isOpen_ball.preimage (contDiff_shearInv hφ_cd).continuous
  have hΦ_maps : MapsTo Φ (ball (0 : E2) R₁) V := fun x hx ↦ by
    change shearInv φ (shearMap φ x) ∈ ball (0 : E2) R₁
    rwa [shearInv_shearMap]
  have hΨ_maps : MapsTo Ψ V (ball (0 : E2) R₁) := fun _ hy ↦ hy
  have hΨΦ : LeftInvOn Ψ Φ (ball (0 : E2) R₁) := fun x _ ↦ shearInv_shearMap φ x
  have hΦΨ : LeftInvOn Φ Ψ V := fun y _ ↦ shearMap_shearInv φ y
  have hV_sub : V ⊆ complexToE2 '' ball (0 : ℂ) R₀ := by
    intro y hy
    refine ⟨complexToE2.symm y, ?_, complexToE2.apply_symm_apply y⟩
    rw [mem_ball, dist_zero_right]
    have hx : Ψ y ∈ ball (0 : E2) R₁ := hy
    rw [mem_ball, dist_zero_right] at hx
    have hy0 : |y 0| ≤ ‖Ψ y‖ := by
      have := PiLp.norm_apply_le (Ψ y) 0
      simpa [Ψ, shearInv, Real.norm_eq_abs] using this
    have hφy : |φ (y 0)| ≤ (1 / 4 : ℝ) * |y 0| := by
      simpa [hφ0] using hφ_mvt (y 0) 0
    have hy_eq : y = Ψ y + (φ (y 0)) • e2Unit := by
      ext i; fin_cases i <;> simp [Ψ, shearInv]
    have hnorm_y : ‖y‖ < R₀ := by
      calc ‖y‖ = ‖Ψ y + (φ (y 0)) • e2Unit‖ := congrArg norm hy_eq
        _ ≤ ‖Ψ y‖ + ‖(φ (y 0)) • e2Unit‖ := norm_add_le _ _
        _ = ‖Ψ y‖ + |φ (y 0)| := by rw [norm_smul, Real.norm_eq_abs, norm_e2Unit, mul_one]
        _ ≤ ‖Ψ y‖ + (1 / 4 : ℝ) * ‖Ψ y‖ := by nlinarith
        _ < R₀ := by linarith
    simpa [complexToE2.symm.norm_map] using hnorm_y
  have hΦ_lip_bd : ∀ x ∈ ball (0 : E2) R₁, ‖fderiv ℝ Φ x‖ ≤ 3 := by
    intro x _
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [fderiv_shearMap hφ_cd x]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; deriv φ (x 0), 1] v‖ ^ 2 ≤
        (3 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hv0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; deriv φ (x 0), 1] v) 0 = v 0 := by
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hv1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; deriv φ (x 0), 1] v) 1 =
          deriv φ (x 0) * v 0 + v 1 := by
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, sq_abs]
      have hm : |deriv φ (x 0)| ≤ 1 / 4 := hε_le_quarter (x 0)
      have hm2 : (deriv φ (x 0)) ^ 2 ≤ 1 / 16 := by
        nlinarith [sq_abs (deriv φ (x 0)), abs_nonneg (deriv φ (x 0))]
      have hab : 2 * (deriv φ (x 0) * v 0 * v 1) ≤ (deriv φ (x 0) * v 0) ^ 2 + (v 1) ^ 2 := by
        nlinarith [sq_nonneg (deriv φ (x 0) * v 0 - v 1)]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hΦ_det_bd : ∀ x ∈ ball (0 : E2) R₁, (1 : ℝ) ≤ |(fderiv ℝ Φ x).det| := fun x _ ↦ by
    rw [det_fderiv_shearMap hφ_cd x, abs_one]
  -- Apply `flattening_pullback_neumann`.
  obtain ⟨hv_wkp, hDv, hDv_L2, hgrad_eq, hNeumann⟩ :=
    flattening_pullback_neumann hBo hmin hφ_cd.continuous hballB hK_eq hDu hDu_L2 hR₁
      hV_open hV_sub hΦ_maps hΨ_maps hΨΦ hΦΨ
      (contDiff_shearMap hφ_cd).contDiffOn (contDiff_shearInv hφ_cd).contDiffOn
      (fun x _ ↦ by simp [Φ, shearMap]) zero_lt_one hΦ_lip_bd hΦ_det_bd
  -- Coefficient oscillation bound for `a := pullbackPrincipal Φ 1`.
  set a : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)
  have ha_cont : Continuous a := by
    have heq : a = fun x ↦
        !![(1 : ℝ), -deriv φ (x 0); -deriv φ (x 0), 1 + (deriv φ (x 0)) ^ 2] :=
      funext fun x ↦ pullbackPrincipal_shearMap hφ_cd x
    rw [heq]
    have hd : Continuous (fun x : E2 ↦ deriv φ (x 0)) :=
      (hφ_cd.continuous_deriv le_rfl).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop
  have ha_sub_le : ∀ x : E2, ‖TauCeti.PDE.matrixBilinearForm (a x) -
      TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ε₀ := by
    intro x
    rw [← TauCeti.PDE.matrixBilinearForm_sub]
    refine (TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans ?_
    have hax : a x = !![(1 : ℝ), -deriv φ (x 0); -deriv φ (x 0), 1 + (deriv φ (x 0)) ^ 2] :=
      pullbackPrincipal_shearMap hφ_cd x
    rw [hax]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      sub_self, abs_zero, zero_add, sub_zero, abs_neg, add_sub_cancel_left]
    have hm1 : |deriv φ (x 0)| ≤ 1 / 4 := hε_le_quarter (x 0)
    have hm2 : |deriv φ (x 0)| ≤ ε₀ / 3 := hε_le_eps (x 0)
    have hsq : |(deriv φ (x 0)) ^ 2| ≤ |deriv φ (x 0)| := by
      rw [abs_pow]
      nlinarith [abs_nonneg (deriv φ (x 0))]
    linarith
  have ha_bd : ∀ x ∈ upperHalfBallE2 R₁, ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ ε₀ + 2 := by
    intro x _
    have h1 : ‖TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
      refine (TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans ?_
      simp [Fin.sum_univ_two]
      norm_num
    have hsub := ha_sub_le x
    linarith [norm_le_insert' (TauCeti.PDE.matrixBilinearForm (a x))
      (TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ))]
  -- Even reflection on `ball (0 : E2) R₁`.
  have ha_meas : AEStronglyMeasurable a (volume.restrict (upperHalfBallE2 R₁)) :=
    Continuous.aestronglyMeasurable (β := Fin 2 → Fin 2 → ℝ) ha_cont
  obtain ⟨W, -, hW_grad, hW_sol⟩ := exists_w1p_evenReflection_neumann_complex hv_wkp hDv hDv_L2
    ha_meas ha_bd hNeumann
  have haref_meas : AEStronglyMeasurable (TauCeti.PDE.reflectPrincipal e2Unit 0 a)
      (volume.restrict (ball (0 : E2) R₁)) := by
    let U : Opens E2 := ⟨ball (0 : E2) R₁, isOpen_ball⟩
    let H : Opens E2 := ⟨{x : E2 | 0 < x 1},
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous⟩
    refine TauCeti.PDE.aestronglyMeasurable_reflectPrincipal (U := U) (H := H) (c₀ := 0)
      e2Unit_ne_zero (fun x ↦ by simp [H, inner_e2Unit])
      (fun x hx ↦ ?_) (Continuous.aestronglyMeasurable (β := Fin 2 → Fin 2 → ℝ) ha_cont)
    change TauCeti.hyperplaneReflection e2Unit 0 x ∈ ball (0 : E2) R₁
    change x ∈ ball (0 : E2) R₁ at hx
    rw [mem_ball, dist_zero_right] at hx ⊢
    rw [hyperplaneReflection_e2Unit_apply]
    have hnorm : ‖WithLp.toLp 2 ![x 0, -x 1]‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, sq]
    rwa [hnorm]
  have haref_osc : ∀ x ∈ ball (0 : E2) R₁,
      ‖TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.reflectPrincipal e2Unit 0 a x) -
        TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ε₀ := fun x _ ↦
    norm_matrixBilinearForm_reflectPrincipal_sub_one_le hε₀.le ha_sub_le
  -- Total Dirichlet energy of `W` on `ball (0 : E2) R₁`.
  set EW : ℝ := ∫ x in ball (0 : E2) R₁, ‖TauCeti.W1p.gradient W x‖ ^ 2
  have hEW_nonneg : 0 ≤ EW := integral_nonneg fun _ ↦ sq_nonneg _
  have hW_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient W x‖ ^ 2) (ball (0 : E2) R₁) volume :=
    (Lp.memLp (TauCeti.W1p.gradient W)).integrable_norm_pow two_ne_zero
  refine ⟨2 * C₀ * (4 / R₁) ^ (3 / 2 : ℝ) * EW, by positivity, fun s hs ρ hρ hρ_le ↦ ?_⟩
  let p : ℂ := ⟨s, φ s⟩
  let y : E2 := WithLp.toLp 2 ![s, 0]
  have hs_abs : |s| ≤ R₀ / 16 := abs_le.2 hs
  have hy_norm : ‖y‖ = |s| := by
    rw [EuclideanSpace.norm_eq]
    simp [y, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have hball_y : ball y (R₁ / 2) ⊆ ball (0 : E2) R₁ := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ < R₁ / 2 + R₀ / 16 := by linarith
      _ < R₁ := by linarith
  have h2ρ_le : 2 * ρ ≤ R₁ / 2 := by linarith
  -- `complexToE2 '' (ball p ρ ∩ upperHalfGraph R₀ φ) ⊆ Φ '' (ball y (2 * ρ) ∩ upperHalfBallE2 R₁)`.
  have hsub_set : complexToE2 '' (ball p ρ ∩ upperHalfGraph R₀ φ) ⊆
      Φ '' (ball y (2 * ρ) ∩ upperHalfBallE2 R₁) := by
    rintro _ ⟨z, ⟨hzp, hzu⟩, rfl⟩
    let x : E2 := Ψ (complexToE2 z)
    have hxy : ‖x - y‖ < 2 * ρ := by
      have hdiff : x - y = complexToE2 (z - p) + (φ s - φ z.re) • e2Unit := by
        ext i; fin_cases i <;> simp [x, Ψ, shearInv, y, p]
      have hre : |z.re - s| ≤ ‖z - p‖ := by
        have := Complex.abs_re_le_norm (z - p)
        simpa [p] using this
      have hφ_diff : |φ s - φ z.re| ≤ (1 / 4 : ℝ) * ‖z - p‖ := by
        have h1 := hφ_mvt s z.re
        rw [abs_sub_comm s z.re] at h1
        exact h1.trans (by nlinarith)
      have hzp_norm : ‖z - p‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hzp
      calc ‖x - y‖ = ‖complexToE2 (z - p) + (φ s - φ z.re) • e2Unit‖ := congrArg norm hdiff
        _ ≤ ‖complexToE2 (z - p)‖ + ‖(φ s - φ z.re) • e2Unit‖ := norm_add_le _ _
        _ = ‖z - p‖ + |φ s - φ z.re| := by
            rw [complexToE2.norm_map, norm_smul, Real.norm_eq_abs, norm_e2Unit, mul_one]
        _ ≤ ‖z - p‖ + (1 / 4 : ℝ) * ‖z - p‖ := by linarith
        _ < 2 * ρ := by linarith
    refine ⟨x, ⟨?_, ?_⟩, shearMap_shearInv φ _⟩
    · simpa [mem_ball, dist_eq_norm] using hxy
    · rw [mem_upperHalfBallE2]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ < 2 * ρ + R₀ / 16 := by linarith
          _ < R₁ := by linarith
      · have : x 1 = z.im - φ z.re := by simp [x, Ψ, shearInv]
        linarith [(mem_upperHalfGraph.1 hzu).2]
  -- Pointwise norm bound `‖Du (complexToE2.symm (Φ x))‖ ^ 2 ≤ 2 * ‖∇W x‖ ^ 2` a.e.
  have hpt_W : ∀ᵐ x ∂volume.restrict (upperHalfBallE2 R₁),
      ‖Du (complexToE2.symm (Φ x))‖ ^ 2 ≤ 2 * ‖TauCeti.W1p.gradient W x‖ ^ 2 := by
    filter_upwards [hW_grad, ae_restrict_mem (isOpen_upperHalfBallE2 R₁).measurableSet]
      with x hxW hx
    rw [hxW, hgrad_eq x hx]
    set g_vec : E2 :=
      complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Du (complexToE2.symm (Φ x))))
    have hg_norm : ‖Du (complexToE2.symm (Φ x))‖ = ‖g_vec‖ := by simp [g_vec]
    rw [hg_norm]
    have hadj : (fderiv ℝ Φ x).adjoint g_vec =
        WithLp.toLp 2 ![g_vec 0 + deriv φ (x 0) * g_vec 1, g_vec 1] := by
      rw [fderiv_shearMap hφ_cd x, Matrix.adjoint_toEuclideanCLM,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i
      fin_cases i <;> simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hadj, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hm2 : (deriv φ (x 0)) ^ 2 ≤ 1 / 16 := by
      have hm := hε_le_quarter (x 0)
      nlinarith [sq_abs (deriv φ (x 0)), abs_nonneg (deriv φ (x 0))]
    have hsq1 : (g_vec 0 + deriv φ (x 0) * g_vec 1) ^ 2 ≥
        (1 / 2 : ℝ) * (g_vec 0) ^ 2 - (deriv φ (x 0) * g_vec 1) ^ 2 := by
      nlinarith [sq_nonneg (g_vec 0 + 2 * deriv φ (x 0) * g_vec 1)]
    nlinarith [sq_nonneg (g_vec 0), sq_nonneg (g_vec 1)]
  -- Chain the integrals together.
  have hmp := complexToE2.symm.measurePreserving
  have hemb := complexToE2.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hDu_int_BK : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (B \ K) volume :=
    hDu_L2.integrable_norm_pow two_ne_zero
  have hU₁_sub_BK : upperHalfGraph R₀ φ ⊆ B \ K := fun z hz ↦ by
    rw [mem_upperHalfGraph] at hz
    refine ⟨hballB hz.1, fun hzK ↦ ?_⟩
    have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hzK, hz.1⟩
    rw [hK_eq] at hmem; linarith [hmem.2, hz.2]
  have hΦ_img_int : IntegrableOn (fun v ↦ ‖Du (complexToE2.symm v)‖ ^ 2)
      (Φ '' (ball y (2 * ρ) ∩ upperHalfBallE2 R₁)) volume := by
    have hpre : complexToE2.symm ⁻¹' (B \ K) = complexToE2 '' (B \ K) := by
      ext v
      exact ⟨fun hv ↦ ⟨complexToE2.symm v, hv, complexToE2.apply_symm_apply v⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    have h1 : IntegrableOn (fun v ↦ ‖Du (complexToE2.symm v)‖ ^ 2)
        (complexToE2 '' (B \ K)) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).2 hDu_int_BK
    refine h1.mono_set ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxU : complexToE2.symm (Φ x) ∈ upperHalfGraph R₀ φ := by
      rw [mem_upperHalfGraph]
      have hx2 := mem_upperHalfBallE2.1 hx.2
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw, hweq⟩ := hV_sub (hΦ_maps hx2.1)
        rw [← hweq, complexToE2.symm_apply_apply]; exact hw
      · simpa [Φ, shearMap, complexToE2_symm_re, complexToE2_symm_im] using hx2.2
    exact ⟨complexToE2.symm (Φ x), hU₁_sub_BK hxU, complexToE2.apply_symm_apply _⟩
  have hstep1 : ∫ z in ball p ρ ∩ upperHalfGraph R₀ φ, ‖Du z‖ ^ 2 ≤
      ∫ v in Φ '' (ball y (2 * ρ) ∩ upperHalfBallE2 R₁), ‖Du (complexToE2.symm v)‖ ^ 2 := by
    have hpre : complexToE2.symm ⁻¹' (ball p ρ ∩ upperHalfGraph R₀ φ) =
        complexToE2 '' (ball p ρ ∩ upperHalfGraph R₀ φ) := by
      ext v
      exact ⟨fun hv ↦ ⟨complexToE2.symm v, hv, complexToE2.apply_symm_apply v⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    have heq := hmp.setIntegral_preimage_emb hemb (fun z ↦ ‖Du z‖ ^ 2)
      (ball p ρ ∩ upperHalfGraph R₀ φ)
    rw [← heq, hpre]
    exact setIntegral_mono_set hΦ_img_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub_set)
  have hstep2 : ∫ v in Φ '' (ball y (2 * ρ) ∩ upperHalfBallE2 R₁), ‖Du (complexToE2.symm v)‖ ^ 2 =
      ∫ x in ball y (2 * ρ) ∩ upperHalfBallE2 R₁, ‖Du (complexToE2.symm (Φ x))‖ ^ 2 := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_ball.inter (isOpen_upperHalfBallE2 R₁)).measurableSet
      (fun x _ ↦
        ((contDiff_shearMap hφ_cd).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun x₁ _ x₂ _ h ↦ by
        have := congrArg Ψ h; simpa [Ψ, Φ, shearInv_shearMap] using this)]
    refine setIntegral_congr_fun (isOpen_ball.inter (isOpen_upperHalfBallE2 R₁)).measurableSet
      fun x _ ↦ ?_
    rw [det_fderiv_shearMap hφ_cd x, abs_one, one_smul]
  have hstep3 : ∫ x in ball y (2 * ρ) ∩ upperHalfBallE2 R₁, ‖Du (complexToE2.symm (Φ x))‖ ^ 2 ≤
      2 * ∫ x in ball y (2 * ρ), ‖TauCeti.W1p.gradient W x‖ ^ 2 := by
    have hsub_ball : ball y (2 * ρ) ⊆ ball (0 : E2) R₁ :=
      (ball_subset_ball h2ρ_le).trans hball_y
    have hint_R : IntegrableOn (fun x ↦ 2 * ‖TauCeti.W1p.gradient W x‖ ^ 2)
        (ball y (2 * ρ) ∩ upperHalfBallE2 R₁) volume :=
      (hW_int.mono_set (inter_subset_left.trans hsub_ball)).const_mul 2
    have hint_L : IntegrableOn (fun x ↦ ‖Du (complexToE2.symm (Φ x))‖ ^ 2)
        (ball y (2 * ρ) ∩ upperHalfBallE2 R₁) volume := by
      have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
        (isOpen_ball.inter (isOpen_upperHalfBallE2 R₁)).measurableSet
        (fun x _ ↦
          ((contDiff_shearMap hφ_cd).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (fun x₁ _ x₂ _ h ↦ by
          have := congrArg Ψ h; simpa [Ψ, Φ, shearInv_shearMap] using this)
        (fun v ↦ ‖Du (complexToE2.symm v)‖ ^ 2)).1 hΦ_img_int
      refine h.congr_fun (fun x _ ↦ ?_)
        (isOpen_ball.inter (isOpen_upperHalfBallE2 R₁)).measurableSet
      dsimp only
      rw [det_fderiv_shearMap hφ_cd x, abs_one, one_smul]
    calc ∫ x in ball y (2 * ρ) ∩ upperHalfBallE2 R₁, ‖Du (complexToE2.symm (Φ x))‖ ^ 2
        ≤ ∫ x in ball y (2 * ρ) ∩ upperHalfBallE2 R₁, 2 * ‖TauCeti.W1p.gradient W x‖ ^ 2 :=
          integral_mono_ae hint_L hint_R
            (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hpt_W)
      _ = 2 * ∫ x in ball y (2 * ρ) ∩ upperHalfBallE2 R₁, ‖TauCeti.W1p.gradient W x‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ 2 * ∫ x in ball y (2 * ρ), ‖TauCeti.W1p.gradient W x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hW_int.mono_set hsub_ball)
              (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall inter_subset_left))
            (by norm_num)
  -- Apply small-oscillation Morrey decay on `ball y (R₁ / 2) ⊆ ball 0 R₁`.
  have hstep4 := hdecay haref_meas haref_osc hW_sol hball_y (by positivity : 0 < 2 * ρ) h2ρ_le
  have hstep5 : ∫ x in ball y (R₁ / 2), ‖TauCeti.W1p.gradient W x‖ ^ 2 ≤ EW :=
    setIntegral_mono_set hW_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hball_y)
  have hpow_eq : (2 * ρ / (R₁ / 2)) ^ (3 / 2 : ℝ) =
      (4 / R₁) ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) := by
    rw [show 2 * ρ / (R₁ / 2) = (4 / R₁) * ρ by ring,
      Real.mul_rpow (by positivity) hρ.le]
  calc ∫ z in ball p ρ ∩ upperHalfGraph R₀ φ, ‖Du z‖ ^ 2
      ≤ 2 * ∫ x in ball y (2 * ρ), ‖TauCeti.W1p.gradient W x‖ ^ 2 :=
        hstep1.trans (hstep2 ▸ hstep3)
    _ ≤ 2 * (C₀ * (2 * ρ / (R₁ / 2)) ^ (3 / 2 : ℝ) *
          ∫ x in ball y (R₁ / 2), ‖TauCeti.W1p.gradient W x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep4 (by norm_num)
    _ ≤ 2 * (C₀ * (2 * ρ / (R₁ / 2)) ^ (3 / 2 : ℝ) * EW) := by gcongr
    _ = (2 * C₀ * (4 / R₁) ^ (3 / 2 : ℝ) * EW) * ρ ^ (3 / 2 : ℝ) := by
        rw [hpow_eq]; ring

/-- **Two-sided Morrey gradient energy decay along a small-slope $C^1$ graph.** Given a Dirichlet
Mumford–Shah minimizer `(u, K)` on `(B, g)` whose jump set in `ball 0 R₀ ⊆ B` is the graph of a
$C^1$ function `φ` with `φ 0 = 0` and sufficiently small slope, there exist `δ₁ > 0` and `C₁ ≥ 0`
such that for every `s ∈ [-δ₁, δ₁]` and `0 < ρ ≤ δ₁`, `ball (s, φ(s)) (2 * ρ) ⊆ ball 0 R₀` and
`∫_{ball (s, φ(s)) ρ \ K} ‖Du‖² ≤ C₁ * ρ^(3/2)`. -/
theorem exists_morrey_gradient_decay_of_c1_graph :
    ∃ ε_slope > (0 : ℝ),
      ∀ {B K : Set ℂ}, IsOpen B → ∀ {g u : ℂ → ℝ}, IsMSDirichletMinimizer B g u K →
        ∀ {R₀ : ℝ}, 0 < R₀ → ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → φ 0 = 0 →
          (∀ s : ℝ, |deriv φ s| ≤ ε_slope) →
          ball (0 : ℂ) R₀ ⊆ B →
          K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re} →
          ∀ {Du : ℂ → ℂ →L[ℝ] ℝ},
            TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
              (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du →
            MemLp Du 2 (volume.restrict (B \ K)) →
            ∃ δ₁ > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ),
              ∀ s ∈ Icc (-δ₁) δ₁, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ₁ →
                ball (⟨s, φ s⟩ : ℂ) (2 * ρ) ⊆ ball (0 : ℂ) R₀ ∧
                ∫ z in ball (⟨s, φ s⟩ : ℂ) ρ \ K, ‖Du z‖ ^ 2 ≤ C₁ * ρ ^ (3 / 2 : ℝ) := by
  obtain ⟨ε₀, hε₀, C₀, hC₀, hdecay⟩ := exists_morrey_gradient_decay_smallOsc (n := 1) (A₀ := 1)
    (TauCeti.PDE.uniformlyEllipticOn_const_one_one _) (γ := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨min (1 / 4 : ℝ) (ε₀ / 3), lt_min (by norm_num) (by positivity), ?_⟩
  intro B K hBo g u hmin R₀ hR₀ φ hφ_cd hφ0 hφ_lip hballB hK_eq Du hDu hDu_L2
  -- Upper-side decay directly.
  obtain ⟨C_up, hC_up, hup⟩ := exists_upper_morrey_gradient_decay_of_c1_graph hBo hmin hR₀
    hφ_cd hφ0 hballB hK_eq hDu hDu_L2 hε₀ hC₀ hdecay hφ_lip
  -- Lower-side decay via complex conjugation `e_conj : ℂ ≃ᵃⁱ[ℝ] ℂ`.
  let e_conj : ℂ ≃ᵃⁱ[ℝ] ℂ := Complex.conjLIE.toAffineIsometryEquiv
  have he_conj_apply : ∀ z : ℂ, e_conj z = star z := fun _ ↦ rfl
  have hmin' : IsMSDirichletMinimizer (e_conj ⁻¹' B) (g ∘ e_conj) (u ∘ e_conj) (e_conj ⁻¹' K) :=
    isMSDirichletMinimizer_comp_affineIsometryEquiv e_conj hmin
  have hballB' : ball (0 : ℂ) R₀ ⊆ e_conj ⁻¹' B := fun z hz ↦
    hballB (by simpa [mem_ball, dist_zero_right, he_conj_apply] using hz)
  have hK_eq' : (e_conj ⁻¹' K) ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = (-φ) z.re} := by
    ext z
    constructor
    · rintro ⟨hzK, hzb⟩
      have hmem : e_conj z ∈ K ∩ ball (0 : ℂ) R₀ :=
        ⟨hzK, by simpa [mem_ball, dist_zero_right, he_conj_apply] using hzb⟩
      rw [hK_eq] at hmem
      refine ⟨hzb, ?_⟩
      have := hmem.2
      simp only [he_conj_apply, RCLike.star_def, Complex.conj_im, Complex.conj_re] at this
      change z.im = -φ z.re
      linarith
    · rintro ⟨hzb, hzim⟩
      have hmem : e_conj z ∈ {w ∈ ball (0 : ℂ) R₀ | w.im = φ w.re} := by
        refine ⟨by simpa [mem_ball, dist_zero_right, he_conj_apply] using hzb, ?_⟩
        simp only [he_conj_apply, RCLike.star_def, Complex.conj_im, Complex.conj_re]
        linarith [show z.im = -φ z.re from hzim]
      rw [← hK_eq] at hmem
      exact ⟨hmem.1, hzb⟩
  let A_equiv : ℂ ≃L[ℝ] ℂ := e_conj.linearIsometryEquiv.toContinuousLinearEquiv
  let A_conj : ℂ →L[ℝ] ℂ := A_equiv
  let Du' : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ (Du (e_conj z)).comp A_conj
  have hA_eq : ∀ z : ℂ, A_equiv z + e_conj 0 = e_conj z := fun z ↦ by
    change star z + star (0 : ℂ) = star z
    simp
  have hDu' : TauCeti.HasWeakFDerivOn volume (Opens.interior (e_conj ⁻¹' K)ᶜ)
      (@Set.piecewise ℂ (fun _ ↦ ℝ) (e_conj ⁻¹' B) (u ∘ e_conj) (g ∘ e_conj)
        (Classical.decPred (· ∈ e_conj ⁻¹' B))) Du' := by
    have hKcl : IsClosed K := hmin.isMSDirichletAdmissible.isClosed
    have hKcl' : IsClosed (e_conj ⁻¹' K) := hKcl.preimage e_conj.continuous
    have hmaps : MapsTo (fun z ↦ A_equiv z + e_conj 0)
        (Opens.interior (e_conj ⁻¹' K)ᶜ) (Opens.interior Kᶜ) := by
      intro z hz
      simp only [Opens.coe_interior, hKcl.isOpen_compl.interior_eq]
      simp only [Opens.coe_interior, hKcl'.isOpen_compl.interior_eq] at hz
      rwa [hA_eq z]
    have hcomp := hDu.comp_continuousLinearEquiv_add (U := Opens.interior (e_conj ⁻¹' K)ᶜ)
      A_equiv (e_conj 0) hmaps
    convert hcomp using 1
    · funext z
      rw [hA_eq z]
      by_cases hz : e_conj z ∈ B <;> simp [Set.piecewise, hz]
    · funext z
      rw [hA_eq z]
  have hDu'_L2 : MemLp Du' 2 (volume.restrict ((e_conj ⁻¹' B) \ (e_conj ⁻¹' K))) := by
    have hmp := measurePreserving_affineIsometryEquiv e_conj
    have hemb : MeasurableEmbedding e_conj :=
      e_conj.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpre : e_conj ⁻¹' (B \ K) = (e_conj ⁻¹' B) \ (e_conj ⁻¹' K) := rfl
    have hmpS : MeasurePreserving e_conj
        (volume.restrict ((e_conj ⁻¹' B) \ (e_conj ⁻¹' K))) (volume.restrict (B \ K)) := by
      simpa [hpre] using hmp.restrict_preimage_emb hemb (B \ K)
    have h2 : MemLp (Du ∘ e_conj) 2 (volume.restrict ((e_conj ⁻¹' B) \ (e_conj ⁻¹' K))) :=
      hDu_L2.comp_measurePreserving hmpS
    refine h2.norm.mono' ?_ (Eventually.of_forall fun z ↦ le_of_eq ?_)
    · exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip A_conj).continuous.comp_aestronglyMeasurable
        h2.aestronglyMeasurable
    · exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (Du (e_conj z))
        e_conj.linearIsometryEquiv
  obtain ⟨C_lo, hC_lo, hlo⟩ := exists_upper_morrey_gradient_decay_of_c1_graph
    (hBo.preimage e_conj.continuous) hmin' hR₀ hφ_cd.neg (by simp [hφ0]) hballB' hK_eq'
    hDu' hDu'_L2 hε₀ hC₀ hdecay (fun s ↦ by simpa [deriv.neg] using hφ_lip s)
  -- Combine upper and lower halves on `δ₁ := R₀ / 16`.
  refine ⟨R₀ / 16, by positivity, C_up + C_lo, by linarith, fun s hs ρ hρ hρ_le ↦ ?_⟩
  have hφ_mvt : ∀ s₁ s₂ : ℝ, |φ s₁ - φ s₂| ≤ (1 / 4 : ℝ) * |s₁ - s₂| := by
    intro s₁ s₂
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := univ) (C := 1 / 4)
      (fun t _ ↦ (hφ_cd.differentiable one_ne_zero) t)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using (hφ_lip t).trans (min_le_left _ _))
      convex_univ (mem_univ s₂) (mem_univ s₁)
    simpa [Real.norm_eq_abs] using h
  have hball_sub : ball (⟨s, φ s⟩ : ℂ) (2 * ρ) ⊆ ball (0 : ℂ) R₀ := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hz
    have hs_abs : |s| ≤ R₀ / 16 := abs_le.2 hs
    have hφs : |φ s| ≤ (1 / 4 : ℝ) * |s| := by simpa [hφ0] using hφ_mvt s 0
    have hp_norm : ‖(⟨s, φ s⟩ : ℂ)‖ ≤ |s| + |φ s| := by
      have h1 : (⟨s, φ s⟩ : ℂ) = (s : ℂ) + (φ s : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [h1]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs])
    calc ‖z‖ = ‖(z - ⟨s, φ s⟩) + ⟨s, φ s⟩‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - ⟨s, φ s⟩‖ + ‖(⟨s, φ s⟩ : ℂ)‖ := norm_add_le _ _
      _ < 2 * ρ + (|s| + |φ s|) := by linarith
      _ < R₀ := by linarith
  refine ⟨hball_sub, ?_⟩
  have hball_ρ_sub : ball (⟨s, φ s⟩ : ℂ) ρ ⊆ ball (0 : ℂ) R₀ :=
    (ball_subset_ball (by linarith)).trans hball_sub
  have hsplit : ball (⟨s, φ s⟩ : ℂ) ρ \ K =
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ φ) ∪
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ) := by
    ext z
    constructor
    · rintro ⟨hzb, hzK⟩
      have hzb0 : z ∈ ball (0 : ℂ) R₀ := hball_ρ_sub hzb
      have hne : z.im ≠ φ z.re := fun heq ↦ by
        have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := by rw [hK_eq]; exact ⟨hzb0, heq⟩
        exact hzK hmem.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hzb, mem_lowerHalfGraph.2 ⟨hzb0, hlt⟩⟩
      · exact Or.inl ⟨hzb, mem_upperHalfGraph.2 ⟨hzb0, hgt⟩⟩
    · rintro (⟨hzb, hzu⟩ | ⟨hzb, hzl⟩)
      · obtain ⟨hzb0, hgt⟩ := mem_upperHalfGraph.1 hzu
        refine ⟨hzb, fun hzK ↦ ?_⟩
        have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hzK, hzb0⟩
        rw [hK_eq] at hmem; linarith [hmem.2]
      · obtain ⟨hzb0, hlt⟩ := mem_lowerHalfGraph.1 hzl
        refine ⟨hzb, fun hzK ↦ ?_⟩
        have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hzK, hzb0⟩
        rw [hK_eq] at hmem; linarith [hmem.2]
  have hdisj : Disjoint (ball (⟨s, φ s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ φ)
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ) :=
    (disjoint_upperHalfGraph_lowerHalfGraph R₀ φ).mono inter_subset_right inter_subset_right
  have hDu_int_BK : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (B \ K) volume :=
    hDu_L2.integrable_norm_pow two_ne_zero
  have hsub_BK : ball (⟨s, φ s⟩ : ℂ) ρ \ K ⊆ B \ K :=
    sdiff_subset_sdiff_left (hball_ρ_sub.trans hballB)
  have hint_up : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2)
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ φ) volume :=
    hDu_int_BK.mono_set (by rw [hsplit] at hsub_BK; exact subset_union_left.trans hsub_BK)
  have hint_lo : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2)
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ) volume :=
    hDu_int_BK.mono_set (by rw [hsplit] at hsub_BK; exact subset_union_right.trans hsub_BK)
  -- Express the lower-half integral via `e_conj`.
  have hlo_eq : ∫ z in ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ, ‖Du z‖ ^ 2 =
      ∫ z in ball (⟨s, (-φ) s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ (-φ), ‖Du' z‖ ^ 2 := by
    have hmp := measurePreserving_affineIsometryEquiv e_conj
    have hemb : MeasurableEmbedding e_conj :=
      e_conj.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpre : e_conj ⁻¹' (ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ) =
        ball (⟨s, (-φ) s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ (-φ) := by
      ext z
      simp only [mem_preimage, mem_inter_iff, mem_ball, mem_lowerHalfGraph, mem_upperHalfGraph,
        Pi.neg_apply]
      have hdist : dist (e_conj z) ⟨s, φ s⟩ = dist z ⟨s, -φ s⟩ := by
        have h1 : e_conj ⟨s, -φ s⟩ = ⟨s, φ s⟩ := by
          apply Complex.ext <;> simp [he_conj_apply]
        rw [← h1, e_conj.dist_map]
      have hdist0 : dist (e_conj z) 0 = dist z 0 := by
        have h0 : e_conj 0 = 0 := by simp [he_conj_apply]
        have hd := e_conj.dist_map z 0
        rwa [h0] at hd
      rw [hdist, hdist0]
      simp only [he_conj_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩
    rw [← hmp.setIntegral_preimage_emb hemb (fun z ↦ ‖Du z‖ ^ 2)
      (ball (⟨s, φ s⟩ : ℂ) ρ ∩ lowerHalfGraph R₀ φ), hpre]
    refine setIntegral_congr_fun
      (isOpen_ball.inter (isOpen_upperHalfGraph hφ_cd.neg.continuous)).measurableSet fun z _ ↦ ?_
    congr 1
    exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (Du (e_conj z))
      e_conj.linearIsometryEquiv).symm
  rw [hsplit, setIntegral_union hdisj
    (isOpen_ball.inter (isOpen_lowerHalfGraph hφ_cd.continuous)).measurableSet hint_up hint_lo,
    hlo_eq]
  have h1 := hup s hs ρ hρ hρ_le
  have h2 : ∫ z in ball (⟨s, (-φ) s⟩ : ℂ) ρ ∩ upperHalfGraph R₀ (-φ), ‖Du' z‖ ^ 2 ≤
      C_lo * ρ ^ (3 / 2 : ℝ) := hlo s hs ρ hρ hρ_le
  linarith

end PaperLib.MumfordShah
