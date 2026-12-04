/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sTangentialCore

/-!
# Tangential Boundary `W^{4,s}` (`s > n`) Estimates in Flat Chart Coordinates

Combines `W4sTangentialCore` with the difference RHS `L^s` bounds (`W4sRhsBounds`) to obtain both
uniform and difference `L^s` bounds on tangential fourth-order derivatives in boundary charts.
-/

open PaperLib.PDE (exists_lpNorm_tangentialTwiceFullRhs_le
  exists_lpNorm_tangentialTwiceFullRhs_sub_le mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply mongeAmpereHessian_isSymm)
open PaperLib.Analysis.PDE.MongeAmpere.Sb (ordPartCardMax ordPartCard_le_max
  chartHessianInvEucCLM chartHessianInvBaseCLM chartHessianInvEllipticityLower
  halfSpaceCZConst halfSpaceCZDelta halfSpaceCZDelta_pos halfSpaceCZ_lpNorm_le
  norm_iteratedFDeriv_comp_chart_le_const exists_tangential_halfBall_chartHessian_inv_osc
  tangential_step_lpNorm_le zpq_contDiffOn_and_bound tangential_snd_deriv_lpNorm_unif_aux)
@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section TangentialEstimates

/-- Linearity of `D²(∂_q ∂_p ·)` on an open set `W` for `C⁴` functions agreeing with `f₁ - f₂`.
-/
theorem sndFDeriv_snd_partial_sub_on_open {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f f₁ f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : ContDiffOn ℝ 4 f₁ W) (hf₂ : ContDiffOn ℝ 4 f₂ W)
    (heq : ∀ x ∈ W, f x = f₁ x - f₂ x)
    (p q : Fin (m + 1)) {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ W) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
    let Z : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun h z ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w ep) z eq_
    fderiv ℝ (fderiv ℝ (Z f)) y =
      fderiv ℝ (fderiv ℝ (Z f₁)) y - fderiv ℝ (fderiv ℝ (Z f₂)) y := by
  intro ep eq_ Z
  have hd_f1 : ContDiffOn ℝ 3 (fderiv ℝ f₁) W := hf₁.fderiv_of_isOpen (m := 3) hW (by norm_num)
  have hd_f2 : ContDiffOn ℝ 3 (fderiv ℝ f₂) W := hf₂.fderiv_of_isOpen (m := 3) hW (by norm_num)
  have hwp1 : ContDiffOn ℝ 3 (fun w ↦ fderiv ℝ f₁ w ep) W :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn hd_f1
  have hwp2 : ContDiffOn ℝ 3 (fun w ↦ fderiv ℝ f₂ w ep) W :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn hd_f2
  have hz1_cd : ContDiffOn ℝ 2 (Z f₁) W :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hwp1.fderiv_of_isOpen (m := 2) hW (by norm_num))
  have hz2_cd : ContDiffOn ℝ 2 (Z f₂) W :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hwp2.fderiv_of_isOpen (m := 2) hW (by norm_num))
  have hZ_eq : ∀ z ∈ W, Z f z = Z f₁ z - Z f₂ z := fun z hz ↦ by
    have hd1 : (fun w ↦ fderiv ℝ f w ep) =ᶠ[𝓝 z]
        ((fun w ↦ fderiv ℝ f₁ w ep) - (fun w ↦ fderiv ℝ f₂ w ep)) := by
      filter_upwards [hW.mem_nhds hz] with w hw
      have hfev : f =ᶠ[𝓝 w] f₁ - f₂ := by
        filter_upwards [hW.mem_nhds hw] with a ha
        exact heq a ha
      have hfd1 := ((hf₁.differentiableOn (by norm_num) w hw).differentiableAt
        (hW.mem_nhds hw)).hasFDerivAt
      have hfd2 := ((hf₂.differentiableOn (by norm_num) w hw).differentiableAt
        (hW.mem_nhds hw)).hasFDerivAt
      change fderiv ℝ f w ep = fderiv ℝ f₁ w ep - fderiv ℝ f₂ w ep
      rw [hfev.fderiv_eq, (hfd1.sub hfd2).fderiv]
      rfl
    have h1 := ((hwp1.differentiableOn (by norm_num) z hz).differentiableAt
      (hW.mem_nhds hz)).hasFDerivAt
    have h2 := ((hwp2.differentiableOn (by norm_num) z hz).differentiableAt
      (hW.mem_nhds hz)).hasFDerivAt
    change fderiv ℝ (fun w ↦ fderiv ℝ f w ep) z eq_ =
      fderiv ℝ (fun w ↦ fderiv ℝ f₁ w ep) z eq_ - fderiv ℝ (fun w ↦ fderiv ℝ f₂ w ep) z eq_
    rw [hd1.fderiv_eq, (h1.sub h2).fderiv]
    rfl
  have hdZ : fderiv ℝ (Z f) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (Z f₁) z - fderiv ℝ (Z f₂) z := by
    filter_upwards [hW.mem_nhds hy] with w hw
    have hev : Z f =ᶠ[𝓝 w] Z f₁ - Z f₂ := by
      filter_upwards [hW.mem_nhds hw] with a ha
      exact hZ_eq a ha
    have h1 := ((hz1_cd.differentiableOn (by norm_num) w hw).differentiableAt
      (hW.mem_nhds hw)).hasFDerivAt
    have h2 := ((hz2_cd.differentiableOn (by norm_num) w hw).differentiableAt
      (hW.mem_nhds hw)).hasFDerivAt
    rw [hev.fderiv_eq, (h1.sub h2).fderiv]
  rw [hdZ.fderiv_eq]
  have h2_1 := (((hz1_cd.fderiv_of_isOpen (m := 1) hW (by norm_num)).differentiableOn one_ne_zero y
    hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have h2_2 := (((hz2_cd.fderiv_of_isOpen (m := 1) hW (by norm_num)).differentiableOn one_ne_zero y
    hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  exact (h2_1.sub h2_2).fderiv

private lemma chart_iteratedFDeriv_le_of_bounds {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m N Ω x₀)
    {r C2Φ C3Φ C4Φ : ℝ}
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {k : ℕ} (hk : k ≤ 4) :
    ∀ j, 2 ≤ j → j ≤ k → ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ max C2Φ (max C3Φ C4Φ) := by
  intro j hj2 hjk y hy
  have hj4 : j ≤ 4 := hjk.trans hk
  interval_cases j
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := c.Φ), norm_iteratedFDeriv_one]
    exact (hΦ2 y hy).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1), norm_iteratedFDeriv_one]
    exact (hΦ3 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 3) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1), norm_iteratedFDeriv_one]
    exact (hΦ4 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma abs_mongeAmpereHessian_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Mu : ℝ} (hu_bnd : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ Mu)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (i j : Fin (m + 1)) :
    |mongeAmpereHessian u x i j| ≤ Mu := by
  rw [mongeAmpereHessian_apply,
    show fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] by
      simp [iteratedFDeriv_two_apply]]
  calc |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 2 u x‖ *
          ∏ k : Fin 2, ‖![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] k‖ :=
        (iteratedFDeriv ℝ 2 u x).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
    _ ≤ Mu := hu_bnd x hx

private lemma abs_mongeAmpereHessian_sub_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {γ : ℝ≥0} {K2 : ℝ}
    (hu_hol : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ K2 * dist x y ^ (γ : ℝ))
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (i j : Fin (m + 1)) :
    |mongeAmpereHessian u x i j - mongeAmpereHessian u y i j| ≤ K2 * dist x y ^ (γ : ℝ) := by
  rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
  have hsub : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y)
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    simp [iteratedFDeriv_two_apply]
  rw [hsub]
  calc |(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y)
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ *
          ∏ k : Fin 2, ‖![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] k‖ :=
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
        simp [Fin.prod_univ_two, PiLp.norm_single]
    _ ≤ K2 * dist x y ^ (γ : ℝ) := hu_hol x hx y hy

private lemma tangential_snd_deriv_lpNorm_sub_aux {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0}
    {lam_H Lam_H Mu K2 Mφ c_g Mg1 Kg : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (_hMu : 0 ≤ Mu) (_hMφ : 0 ≤ Mφ)
    (hc_g : 0 < c_g) (_hMg1 : 0 ≤ Mg1) (_hKg : 0 ≤ Kg)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (_hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ)
    {r C2Φ C3Φ C4Φ C_unif F_diff M₁₁ M₁₂ : ℝ}
    (hr_pos : 0 < r) (h2r_lt : 2 * r < c.R)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {ζ₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ₁_cd : ContDiff ℝ ∞ ζ₁) (hζ₁_cpt : HasCompactSupport ζ₁)
    (hζ₁_sub : tsupport ζ₁ ⊆
      (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
    (hζ₁_rng : ∀ z, 0 ≤ ζ₁ z ∧ ζ₁ z ≤ 1)
    (hζ₁_one : ∀ z ∈ (halfBallEuc m (r / 2) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))), ζ₁ z = 1)
    (hζ₁_M1 : ∀ z, ‖∇ ζ₁ z‖ ≤ M₁₁) (hζ₁_M2 : ∀ z, ‖fderiv ℝ (∇ ζ₁) z‖ ≤ M₁₂)
    (hC_unif : 0 ≤ C_unif)
    (hunif_claim : ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
      0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
      (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ K2 * dist x y ^ (γ : ℝ)) →
      (∀ x ∈ Ω, c_g ≤ g x) → (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
      eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) → EqOn u φ (frontier Ω) →
      ∀ {p q : Fin (m + 1)}, p ≠ 0 → q ≠ 0 →
        lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
          fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1))) s
          (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C_unif)
    (hF_diff : 0 ≤ F_diff)
    (hRhs_diff : ∀ {δu δg0 δg1 δKg : ℝ} {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      0 ≤ δu → 0 ≤ δg0 → 0 ≤ δg1 → 0 ≤ δKg →
      ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
      ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
      UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
      UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu) →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu) →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu) →
      (∀ x ∈ Ω, c_g ≤ g₁ x) → (∀ x ∈ Ω, c_g ≤ g₂ x) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
      (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
      eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
      eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δKg →
      ∀ p q : Fin (m + 1),
        eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
            tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) s
          (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
          ENNReal.ofReal (F_diff * (δu + δg0 + δg1 + δKg)))
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 δu δg0 δg1 δKg : ℝ}
    (hMu4 : 0 ≤ Mu4) (hδu : 0 ≤ δu) (hδg0 : 0 ≤ δg0) (hδg1 : 0 ≤ δg1) (hδKg : 0 ≤ δKg)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁ : ContDiffOn ℝ 4 u₁ Ω) (hu₂ : ContDiffOn ℝ 4 u₂ Ω)
    (hg₁ : ContDiffOn ℝ 2 g₁ Ω) (hg₂ : ContDiffOn ℝ 2 g₂ Ω)
    (hu₁4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu4)
    (hu₂4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu4)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hu₁_bnd : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu)
    (hu₂_bnd : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu)
    (hu₂_hol : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤ K2 * dist x y ^ (γ : ℝ))
    (hdu : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu)
    (hA₀_quad : ∀ ξ, chartHessianInvEllipticityLower c Lam_H * ‖ξ‖ ^ 2 ≤
      ⟪chartHessianInvBaseCLM (mongeAmpereHessian u₁) c.Φ r ξ, ξ⟫_ℝ)
    (hA_osc : ∀ z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u₁) c.Φ z -
        chartHessianInvBaseCLM (mongeAmpereHessian u₁) c.Φ r‖ ≤
        halfSpaceCZDelta m s hs hs_top * chartHessianInvEllipticityLower c Lam_H)
    (hA_bnd : ∀ z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u₁) c.Φ z‖ ≤
        ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H))
    (hg₁_lo : ∀ x ∈ Ω, c_g ≤ g₁ x) (hg₂_lo : ∀ x ∈ Ω, c_g ≤ g₂ x)
    (hg₁_1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1)
    (hg₂_1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1)
    (hdg0 : ∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0)
    (hdg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1)
    (hg₂_2s : eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg)
    (hg_diff2s : eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δKg)
    (hdet₁ : ∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x)
    (hdet₂ : ∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x)
    (hbdry₁ : EqOn u₁ φ (frontier Ω)) (hbdry₂ : EqOn u₂ φ (frontier Ω))
    {p q : Fin (m + 1)} (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    let BΦ := max c.L (max C2Φ (max C3Φ C4Φ))
    let lam_M := (Lam_H * c.L ^ 2)⁻¹
    let Λ := ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H)
    let V₁ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹).toReal
    let C_inv_diff := ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2
    let F_tot_d := F_diff + ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif
    let M_z0_d := BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * V₁
    let M_z1_d := BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * V₁
    let C_diff := (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * F_tot_d +
      ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
        (2 * M₁₁ * M_z1_d + M₁₂ * M_z0_d)
    lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ (fun y ↦ u₁ (c.Φ y) - u₂ (c.Φ y)) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s
        (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      C_diff * (δu + δg0 + δg1 + δKg) := by
  intro BΦ lam_M Λ V₁ C_inv_diff F_tot_d M_z0_d M_z1_d C_diff
  have hr_lt : r < c.R := by linarith
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hlam_M : 0 < lam_M := inv_pos.2 (mul_pos hLam_pos (sq_pos_of_pos hL_pos))
  have hΛ : 0 ≤ Λ := by positivity
  have hBΦ : 0 ≤ BΦ := le_trans hL_pos.le (le_max_left _ _)
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let H₁ := (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH₁_maps : MapsTo c.Φ H₁ Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  have hbdry12 : EqOn u₁ u₂ (frontier Ω) := fun z hz ↦ (hbdry₁ hz).trans (hbdry₂ hz).symm
  let Mh4 : ℝ := BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * (2 * Mu4)
  have hBΦ_ge1 : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hh4_bnd : ∀ k ≤ 4, ∀ y ∈ H₁,
      ‖iteratedFDeriv ℝ k (fun w ↦ u₁ (c.Φ w) - u₂ (c.Φ w)) y‖ ≤ (Mh4.toNNReal : ℝ) := by
    intro k hk y hy
    have hy_ball : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 (2 * r) :=
      mem_halfBall.2 ⟨ball_subset_ball (by linarith) (mem_halfBallOpen.1 hy).1,
        (mem_halfBallOpen.1 hy).2⟩
    have h1 := norm_iteratedFDeriv_comp_chart_le_const hΩ_open c h2r_lt (2 * Mu4)
      (by exact_mod_cast (hk.trans (by norm_num) : k ≤ 5))
      (chart_iteratedFDeriv_le_of_bounds c hΦ2 hΦ3 hΦ4 hk)
      ((hu₁.sub hu₂).of_le (Nat.cast_le.2 hk)) (fun j hj x hx ↦ by
        change ‖iteratedFDeriv ℝ j (u₁ - u₂) x‖ ≤ 2 * Mu4
        rw [iteratedFDeriv_sub_apply
          ((hu₁.of_le (Nat.cast_le.2 (hj.trans hk))).contDiffAt (hΩ_open.mem_nhds hx))
          ((hu₂.of_le (Nat.cast_le.2 (hj.trans hk))).contDiffAt (hΩ_open.mem_nhds hx))]
        calc ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖
            ≤ ‖iteratedFDeriv ℝ j u₁ x‖ + ‖iteratedFDeriv ℝ j u₂ x‖ := norm_sub_le _ _
          _ ≤ Mu4 + Mu4 := add_le_add (hu₁4 j (hj.trans hk) x hx) (hu₂4 j (hj.trans hk) x hx)
          _ = 2 * Mu4 := by ring) hy_ball
    change ‖iteratedFDeriv ℝ k ((u₁ - u₂) ∘ c.Φ) y‖ ≤ (Mh4.toNNReal : ℝ)
    have hcard_le : Fintype.card (OrderedFinpartition k) ≤ ordPartCardMax 4 :=
      ordPartCard_le_max hk
    have hpow_le : BΦ ^ k ≤ BΦ ^ 4 := pow_le_pow_right₀ hBΦ_ge1 hk
    calc ‖iteratedFDeriv ℝ k ((u₁ - u₂) ∘ c.Φ) y‖
        ≤ BΦ ^ k * (Fintype.card (OrderedFinpartition k) : ℝ) * (2 * Mu4) := h1
      _ ≤ Mh4 := by dsimp only [Mh4]; gcongr
      _ ≤ (Mh4.toNNReal : ℝ) := Real.le_coe_toNNReal Mh4
  obtain ⟨zW, v0, hzW_ae, hv0_ae⟩ := exists_w1p0_tangential_snd_deriv_euc hΩ_open c
    hr_pos hr_lt hs_top hu₁_cont hu₁ hu₂_cont hu₂ hbdry12 hh4_bnd hζ₁_cd hζ₁_cpt hζ₁_sub hp0 hq0
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ u₁ (c.Φ y) - u₂ (c.Φ y)) w (EuclideanSpace.single p 1))
      z (EuclideanSpace.single q 1)
  have hdiff3_u : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u₁ - u₂) x‖ ≤ δu := fun k hk x hx ↦ by
    have hk4 : k ≤ 4 := hk.trans (by norm_num)
    rw [iteratedFDeriv_sub_apply
      ((hu₁.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))
      ((hu₂.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))]
    exact hdu k hk x hx
  obtain ⟨hzpq_cd, hzpq_b⟩ := zpq_contDiffOn_and_bound hΩ_open c δu (m₀ := 2) (n := 1)
    (by norm_num) (by norm_num) hr_lt (by linarith) h2r_lt
    (chart_iteratedFDeriv_le_of_bounds c hΦ2 hΦ3 hΦ4 (by norm_num : 1 + 2 ≤ 4))
    (hu₁.sub hu₂) hdiff3_u p q
  have hzpq_cd' : ContDiffOn ℝ 2 zpq H₁ := hzpq_cd
  have hV₁_ne : (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  have hz0_le : eLpNorm zpq s (volume.restrict H₁) ≤ ENNReal.ofReal (M_z0_d * δu) := by
    have hm : AEStronglyMeasurable zpq (volume.restrict H₁) :=
      hzpq_cd.continuousOn.aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet
    have hM0_nn : 0 ≤ BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * δu := by positivity
    obtain ⟨hlp, -⟩ := eLpNorm_le_of_halfBall (Fact.out : 1 ≤ s) hs_top hM0_nn hm
      fun y hy ↦ by
        have hy' : y ∈ H₁ := mem_halfBallOpen.2 (mem_halfBall.1 hy)
        have hpt := hzpq_b 0 (by norm_num) y hy'
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at hpt
        exact hpt
    refine hlp.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hV₁_ne, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [M_z0_d, V₁]; ring
  have hz1_le : eLpNorm (iteratedFDeriv ℝ 1 zpq) s (volume.restrict H₁) ≤
      ENNReal.ofReal (M_z1_d * δu) := by
    have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 1 zpq) (volume.restrict H₁) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hzpq_cd (halfBallOpen m r).isOpen
        (by simp)).aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet
    have hae : ∀ᵐ y ∂volume.restrict H₁, ‖iteratedFDeriv ℝ 1 zpq y‖ ≤
        BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * δu :=
      (ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet).mono fun y hy ↦
        hzpq_b 1 (by norm_num) y hy
    have he := eLpNorm_le_of_ae_bound (p := s) hm hae
    rw [Measure.restrict_apply_univ] at he
    have hvol : volume H₁ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
      measure_mono fun y hy ↦ (mem_halfBallOpen.1 hy).1
    calc eLpNorm (iteratedFDeriv ℝ 1 zpq) s (volume.restrict H₁)
        ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ *
            ENNReal.ofReal (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * δu) :=
          he.trans (by gcongr)
      _ = ENNReal.ofReal (M_z1_d * δu) := by
          rw [mul_comm, ← ENNReal.ofReal_toReal hV₁_ne, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [M_z1_d, V₁]; ring
  let z₂pq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ u₂ (c.Φ y) - φ (c.Φ y)) w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
  have hdiff3_2 : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u₂ - φ) x‖ ≤ Mu + Mφ :=
    fun k hk x hx ↦ by
      have hk4 : k ≤ 4 := hk.trans (by norm_num)
      rw [iteratedFDeriv_sub_apply
        ((hu₂.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))
        ((hφ.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))]
      exact (norm_sub_le _ _).trans (add_le_add (hu₂_bnd k hk x hx) (hφ_bnd k hk4 x hx))
  obtain ⟨hz₂pq_cd, _⟩ := zpq_contDiffOn_and_bound hΩ_open c (Mu + Mφ) (m₀ := 2) (n := 1)
    (by norm_num) (by norm_num) hr_lt (by linarith) h2r_lt
    (chart_iteratedFDeriv_le_of_bounds c hΦ2 hΦ3 hΦ4 (by norm_num : 1 + 2 ≤ 4))
    (hu₂.sub hφ) hdiff3_2 p q
  have hz₂pq_cd' : ContDiffOn ℝ 2 z₂pq H₁ := hz₂pq_cd
  obtain ⟨-, hz₂pq_b4⟩ := zpq_contDiffOn_and_bound hΩ_open c (Mu4 + Mφ) (m₀ := 2) (n := 2)
    le_rfl (by norm_num) hr_lt (by linarith) h2r_lt
    (chart_iteratedFDeriv_le_of_bounds c hΦ2 hΦ3 hΦ4 (by norm_num : 2 + 2 ≤ 4))
    (hu₂.sub hφ)
    (fun k hk x hx ↦ by
      change ‖iteratedFDeriv ℝ k (u₂ - φ) x‖ ≤ Mu4 + Mφ
      rw [iteratedFDeriv_sub_apply
        ((hu₂.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))
        ((hφ.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))]
      exact (norm_sub_le _ _).trans (add_le_add (hu₂4 k hk x hx) (hφ_bnd k hk x hx))) p q
  have hz₂_unif : lpNorm (iteratedFDeriv ℝ 2 z₂pq) s (volume.restrict H₁) ≤ C_unif :=
    hunif_claim hMu4 hu₂_cont hu₂ hg₂ hu₂4 hH₂ hu₂_bnd hu₂_hol hg₂_lo hg₂_1
      hg₂_2s hdet₂ hbdry₂ hp0 hq0
  have hz₂_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 z₂pq) (volume.restrict H₁) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hz₂pq_cd' (halfBallOpen m r).isOpen
      (by simp)).aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet
  have hz₂_ne_top : eLpNorm (iteratedFDeriv ℝ 2 z₂pq) s (volume.restrict H₁) ≠ ⊤ := by
    have hae : ∀ᵐ y ∂volume.restrict H₁, ‖iteratedFDeriv ℝ 2 z₂pq y‖ ≤
        BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * (Mu4 + Mφ) :=
      (ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet).mono fun y hy ↦ by
        have hpt := hz₂pq_b4 2 (by norm_num) y hy
        change ‖iteratedFDeriv ℝ 2 z₂pq y‖ ≤
          BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * (Mu4 + Mφ) at hpt
        exact hpt
    have he := eLpNorm_le_of_ae_bound (p := s) hz₂_meas hae
    have hvol_top : volume H₁ ≠ ⊤ := (isBounded_ball.subset fun y hy ↦
      (mem_halfBallOpen.1 hy).1).measure_lt_top.ne
    have h1_top : (volume.restrict H₁) univ ^ s.toReal⁻¹ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h1_top ENNReal.ofReal_ne_top) he
  have hz₂_e :
      eLpNorm (iteratedFDeriv ℝ 2 z₂pq) s (volume.restrict H₁) ≤ ENNReal.ofReal C_unif := by
    rw [← ENNReal.ofReal_toReal hz₂_ne_top]
    exact ENNReal.ofReal_le_ofReal hz₂_unif
  let extra : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j -
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j) *
        fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let f_diff : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
    (tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q - tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) +
      extra y
  have hg₁_pos : ∀ x ∈ Ω, 0 < g₁ x := fun x hx ↦ lt_of_lt_of_le hc_g (hg₁_lo x hx)
  have hg₂_pos : ∀ x ∈ Ω, 0 < g₂ x := fun x hx ↦ lt_of_lt_of_le hc_g (hg₂_lo x hx)
  have hH₁_sub : H₁ ⊆ halfBall 0 0 c.R := fun y hy ↦
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1,
      (mem_halfBallOpen.1 hy).2⟩
  have hPhi_c : ContinuousOn c.Φ H₁ :=
    c.contDiffOn_Φ.continuousOn.mono fun y hy ↦ ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hDPhi_c : ContinuousOn (fderiv ℝ c.Φ) H₁ :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      fun y hy ↦ ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hrhs_cont : ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, 0 < g x) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
      ContinuousOn (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) H₁ :=
    fun {u g} hu hg hg_pos hH_ell ↦ by
      have hlow := (continuousOn_tangentialTwiceRhsLow hΩ_open c hu hφ hg hg_pos hlam hLam hH_ell
        p q).mono hH₁_sub
      have hginv : ContinuousOn (fun y ↦ (g (c.Φ y))⁻¹) H₁ :=
        (hg.continuousOn.comp hPhi_c hH₁_maps).inv₀ fun y hy ↦ (hg_pos _ (hH₁_maps hy)).ne'
      have hD2g : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ g) (c.Φ y)) H₁ :=
        ((hg.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)).continuousOn_fderiv_of_isOpen
          hΩ_open le_rfl).comp hPhi_c hH₁_maps
      exact (hginv.mul ((hD2g.clm_apply (hDPhi_c.clm_apply continuousOn_const)).clm_apply
        (hDPhi_c.clm_apply continuousOn_const))).add hlow
  have hextra_cont : ContinuousOn extra H₁ := by
    have hz₂_d2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ z₂pq)) H₁ :=
      (hz₂pq_cd'.fderiv_of_isOpen (m := 1) (halfBallOpen m r).isOpen
        (by norm_num)).continuousOn_fderiv_of_isOpen (halfBallOpen m r).isOpen le_rfl
    refine continuousOn_sum_sb Finset.univ fun i _ ↦ continuousOn_sum_sb Finset.univ fun j _ ↦ ?_
    exact (((continuousOn_chartHessian_inv hΩ_open c (hu₂.of_le (by norm_num)) hlam hLam hH₂
        i j).mono hH₁_sub).sub
      ((continuousOn_chartHessian_inv hΩ_open c (hu₁.of_le (by norm_num)) hlam hLam hH₁
        i j).mono hH₁_sub)).mul
      ((hz₂_d2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hf_cont : ContinuousOn f_diff H₁ :=
    ((hrhs_cont hu₁ hg₁ hg₁_pos hH₁).sub (hrhs_cont hu₂ hg₂ hg₂_pos hH₂)).add hextra_cont
  have hf_meas : AEStronglyMeasurable f_diff (volume.restrict H₁) :=
    hf_cont.aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet
  have hextra_meas : AEStronglyMeasurable extra (volume.restrict H₁) :=
    hextra_cont.aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet
  have hdiff_le := hRhs_diff hδu hδg0 hδg1 hδKg hu₁ hu₂ hg₁ hg₂ hH₁ hH₂ hu₁_bnd hu₂_bnd
    hdu hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s p q
  have hextra_ae : ∀ᵐ y ∂volume.restrict H₁,
      ‖extra y‖ ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) * ‖iteratedFDeriv ℝ 2 z₂pq y‖ :=
    (ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet).mono fun y hy ↦ by
      have hy_R : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R := hH₁_sub hy
      have hdM : ∀ i j, |(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j -
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j| ≤ C_inv_diff * δu := fun i j ↦
        chartHessian_inv_sub_entry_le hΩ_open c (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))
          hlam hLam hδu hH₁ hH₂ (fun x hx ↦ hdu 2 (by norm_num) x hx) hy_R i j
      have hd2z : ∀ i j, |fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ ‖iteratedFDeriv ℝ 2 z₂pq y‖ := fun i j ↦ by
        rw [show fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            iteratedFDeriv ℝ 2 z₂pq y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] by
          simp [iteratedFDeriv_two_apply]]
        calc |iteratedFDeriv ℝ 2 z₂pq y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
            ≤ ‖iteratedFDeriv ℝ 2 z₂pq y‖ * ∏ k : Fin 2,
                ‖![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] k‖ :=
              (iteratedFDeriv ℝ 2 z₂pq y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 z₂pq y‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
      rw [Real.norm_eq_abs]
      refine (abs_sum2_mul_le _ _ (by positivity : 0 ≤ C_inv_diff * δu) (norm_nonneg _)
        hdM hd2z).trans_eq ?_
      ring
  have hextra_e : eLpNorm extra s (volume.restrict H₁) ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif * δu) := by
    have hcoeff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu := by positivity
    have h1 : eLpNorm extra s (volume.restrict H₁) ≤
        eLpNorm (fun y ↦ (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) •
          ‖iteratedFDeriv ℝ 2 z₂pq y‖) s (volume.restrict H₁) :=
      eLpNorm_mono_ae hextra_meas (hextra_ae.mono fun y hy ↦ by
        rw [Real.norm_eq_abs] at hy
        rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg hcoeff_nn,
          abs_of_nonneg (norm_nonneg _)]
        exact hy)
    calc eLpNorm extra s (volume.restrict H₁)
        ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
            eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ 2 z₂pq y‖) s (volume.restrict H₁) := by
          refine h1.trans_eq ?_
          have heq : (fun y ↦ (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) •
                ‖iteratedFDeriv ℝ 2 z₂pq y‖) =
              (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) •
                (fun y ↦ ‖iteratedFDeriv ℝ 2 z₂pq y‖) := rfl
          rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hcoeff_nn]
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
            eLpNorm (iteratedFDeriv ℝ 2 z₂pq) s (volume.restrict H₁) := by
          rw [eLpNorm_norm _ hz₂_meas]
      _ ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) * ENNReal.ofReal C_unif := by
          gcongr
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif * δu) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  have hf_le : eLpNorm f_diff s (volume.restrict H₁) ≤
      ENNReal.ofReal (F_tot_d * (δu + δg0 + δg1 + δKg)) := by
    have htri : eLpNorm f_diff s (volume.restrict H₁) ≤
        eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
          tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) s (volume.restrict H₁) +
        eLpNorm extra s (volume.restrict H₁) :=
      eLpNorm_add_le (Fact.out : 1 ≤ s)
    refine htri.trans ((add_le_add hdiff_le hextra_e).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_u : ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif * δu ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif * (δu + δg0 + δg1 + δKg) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have heq : F_diff * (δu + δg0 + δg1 + δKg) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif * (δu + δg0 + δg1 + δKg) =
        F_tot_d * (δu + δg0 + δg1 + δKg) := by
      dsimp only [F_tot_d]; ring
    linarith
  have hpde : ∀ y ∈ H₁,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = f_diff y := fun y hy ↦ by
    have hy_R : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R := hH₁_sub hy
    let z₁pq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun a ↦ u₁ (c.Φ a) - φ (c.Φ a)) w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
    have h1 := tangential_mongeAmpere_twice_full_identity hΩ_open c hu₁ hφ hg₁ hg₁_pos
      hdet₁ hy_R p q
    have h2 := tangential_mongeAmpere_twice_full_identity hΩ_open c hu₂ hφ hg₂ hg₂_pos
      hdet₂ hy_R p q
    have hH₁_open : IsOpen H₁ := (halfBallOpen m r).isOpen
    have hPhi_cd : ContDiffOn ℝ 4 c.Φ H₁ :=
      (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦
        ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hw).1
    have hf1 : ContDiffOn ℝ 4 ((u₁ - φ) ∘ c.Φ) H₁ := (hu₁.sub hφ).comp hPhi_cd hH₁_maps
    have hf2 : ContDiffOn ℝ 4 ((u₂ - φ) ∘ c.Φ) H₁ := (hu₂.sub hφ).comp hPhi_cd hH₁_maps
    have hfd_sub :
        fderiv ℝ (fderiv ℝ zpq) y = fderiv ℝ (fderiv ℝ z₁pq) y - fderiv ℝ (fderiv ℝ z₂pq) y :=
      sndFDeriv_snd_partial_sub_on_open hH₁_open hf1 hf2
        (fun x _ ↦ by
          simp only [Function.comp_apply, Pi.sub_apply]
          ring)
        p q hy
    have hderiv_eq : ∀ i j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          fderiv ℝ (fderiv ℝ z₁pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      fun i j ↦ by
        rw [hfd_sub, sub_apply, sub_apply]
    simp_rw [hderiv_eq, mul_sub, Finset.sum_sub_distrib]
    dsimp only at h1 h2
    have hid_sum :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₁pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₁pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        extra y := by
      dsimp only [extra]
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hid_sum]
    change (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ z₁pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ z₂pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      extra y = f_diff y
    rw [h1, h2]
  have hzW_ae' : (Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ)
      =ᵐ[volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
      (fun z ↦ zpq ((eucSplitEquiv m).symm z)) := hzW_ae
  have hF_tot_nn : 0 ≤ F_tot_d * (δu + δg0 + δg1 + δKg) :=
    mul_nonneg (add_nonneg hF_diff (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
      (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
        (sq_nonneg _)) (sq_nonneg _))) hC_unif)) (by linarith)
  have hMz0_d_nn : 0 ≤ M_z0_d * δu :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBΦ 2) (Nat.cast_nonneg _)) hV₁) hδu
  have hMz1_d_nn : 0 ≤ M_z1_d * δu :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBΦ 3) (Nat.cast_nonneg _)) hV₁) hδu
  have hH₁_cont : ContinuousOn (mongeAmpereHessian u₁) Ω :=
    continuousOn_mongeAmpereHessian hΩ_open (hu₁.of_le (by norm_num))
  have hH₁_symm : ∀ x ∈ Ω, (mongeAmpereHessian u₁ x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm ((hu₁.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
  have hstep := tangential_step_lpNorm_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5) c hs hs_top
    hr_pos hr_lt hH₁_cont hH₁_symm hlam hLam hH₁ hlam_M hA₀_quad hA_osc hΛ hA_bnd
    hζ₁_cd hζ₁_cpt hζ₁_sub hζ₁_rng hζ₁_one hζ₁_M1 hζ₁_M2 hzpq_cd' zW v0
    hzW_ae' hv0_ae hF_tot_nn hMz0_d_nn hMz1_d_nn hf_meas hf_le hpde hz0_le hz1_le
  refine hstep.trans ?_
  have hMz0_nn : 0 ≤ M_z0_d := mul_nonneg (mul_nonneg (pow_nonneg hBΦ 2) (Nat.cast_nonneg _)) hV₁
  have hMz1_nn : 0 ≤ M_z1_d := mul_nonneg (mul_nonneg (pow_nonneg hBΦ 3) (Nat.cast_nonneg _)) hV₁
  have hcoeff_nn : 0 ≤ ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
      (2 * M₁₁ * M_z1_d + M₁₂ * M_z0_d) :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (NNReal.coe_nonneg _)
      hlam_M.le) (Nat.cast_nonneg _)) hΛ) zero_le_one)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (le_trans (norm_nonneg _) (hζ₁_M1 0))) hMz1_nn)
        (mul_nonneg (le_trans (norm_nonneg _) (hζ₁_M2 0)) hMz0_nn))
  have hδ_le : δu ≤ δu + δg0 + δg1 + δKg := by linarith
  calc (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * (F_tot_d * (δu + δg0 + δg1 + δKg)) +
        ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
          (2 * M₁₁ * (M_z1_d * δu) + M₁₂ * (M_z0_d * δu))
      = (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * F_tot_d * (δu + δg0 + δg1 + δKg) +
          ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
            (2 * M₁₁ * M_z1_d + M₁₂ * M_z0_d) * δu := by ring
    _ ≤ (halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * F_tot_d * (δu + δg0 + δg1 + δKg) +
          ((halfSpaceCZConst m s hs hs_top : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) *
            (2 * M₁₁ * M_z1_d + M₁₂ * M_z0_d) * (δu + δg0 + δg1 + δKg) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ_le hcoeff_nn)
    _ = C_diff * (δu + δg0 + δg1 + δKg) := by dsimp only [C_diff]; ring

/-- **Uniform and difference tangential `L^s` fourth-order estimates** in a flat boundary chart.
Provides a chart radius `r > 0` (`2 * r ≤ c.R / 2`) depending only on `(c, s, γ, lam_H, Lam_H, Mu,
K2)` together with constants `C_unif, C_diff ≥ 0` bounding `D²(∂_q ∂_p ((u - φ) ∘ c.Φ))` on
`halfBallOpen m r` and `D²(∂_q ∂_p ((u₁ - u₂) ∘ c.Φ))` on `halfBallOpen m (r / 2)` for all
tangential directions `p ≠ 0, q ≠ 0`. -/
theorem exists_tangential_snd_deriv_lpNorm_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (hγ : 0 < γ)
    {lam_H Lam_H Mu K2 Mφ c_g Mg1 Kg : ℝ}
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hK2 : 0 ≤ K2) (hMφ : 0 ≤ Mφ)
    (hc_g : 0 < c_g) (hMg1 : 0 ≤ Mg1) (hKg : 0 ≤ Kg)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ) :
    ∃ (r C_unif C_diff : ℝ), 0 < r ∧ 2 * r ≤ c.R / 2 ∧ 0 ≤ C_unif ∧ 0 ≤ C_diff ∧
      (∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
        0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, c_g ≤ g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        EqOn u φ (frontier Ω) →
        ∀ {p q : Fin (m + 1)}, p ≠ 0 → q ≠ 0 →
          lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
            fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1))) s
            (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C_unif) ∧
      (∀ {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
          {Mu4 δu δg0 δg1 δKg : ℝ},
        0 ≤ Mu4 → 0 ≤ δu → 0 ≤ δg0 → 0 ≤ δg1 → 0 ≤ δKg →
        ContinuousOn u₁ (closure Ω) → ContinuousOn u₂ (closure Ω) →
        ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
        ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu4) →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu4) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu) →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₁ y‖ ≤ K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤ K2 * dist x y ^ (γ : ℝ)) →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu) →
        (∀ x ∈ Ω, c_g ≤ g₁ x) → (∀ x ∈ Ω, c_g ≤ g₂ x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δKg →
        (∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x) →
        (∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x) →
        EqOn u₁ φ (frontier Ω) → EqOn u₂ φ (frontier Ω) →
        ∀ {p q : Fin (m + 1)}, p ≠ 0 → q ≠ 0 →
          lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
            fderiv ℝ (fun y ↦ u₁ (c.Φ y) - u₂ (c.Φ y)) w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1))) s
            (volume.restrict (halfBallOpen m (r / 2) :
              Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C_diff * (δu + δg0 + δg1 + δKg)) := by
  let C_CZ := halfSpaceCZConst m s hs hs_top
  let δ_CZ := halfSpaceCZDelta m s hs hs_top
  have hδ_CZ : 0 < δ_CZ := halfSpaceCZDelta_pos m s hs hs_top
  obtain ⟨r, hr_pos, hr_le_R, hosc⟩ := exists_tangential_halfBall_chartHessian_inv_osc
    (by norm_num : (2 : WithTop ℕ∞) ≤ 5) c hγ hlam hLam hMu hK2 hδ_CZ
  have h2r_lt : 2 * r < c.R := hr_le_R.trans_lt (half_lt_self c.R_pos)
  have hr_lt : r < c.R := by linarith
  obtain ⟨ζ₂, M₂₁, M₂₂, hM₂₁, hM₂₂, hζ₂_cd, hζ₂_cpt, hζ₂_sub, hζ₂_rng, hζ₂_one, hζ₂_M1, hζ₂_M2⟩ :=
    exists_smooth_cutoff_euc m (show 0 < 2 * r by positivity)
  obtain ⟨ζ₁, M₁₁, M₁₂, hM₁₁, hM₁₂, hζ₁_cd, hζ₁_cpt, hζ₁_sub, hζ₁_rng, hζ₁_one, hζ₁_M1, hζ₁_M2⟩ :=
    exists_smooth_cutoff_euc m hr_pos
  obtain ⟨C2Φ, C3Φ, C4Φ, -, -, -, hΦ2, hΦ3, hΦ4⟩ := exists_chart_c4_bounds c h2r_lt
  have hΦ_bnd4 := chart_iteratedFDeriv_le_of_bounds c hΦ2 hΦ3 hΦ4 (k := 4) le_rfl
  obtain ⟨F_unif, hF_unif, hRhs_unif⟩ :=
    exists_lpNorm_tangentialTwiceFullRhs_le le_rfl hΩ_open c
      (Fact.out : 1 ≤ s) hs_top (show 0 < 2 * r by positivity) h2r_lt hlam hLam hMu hMφ hc_g
      hMg1 hKg hφ hφ_bnd
  obtain ⟨F_diff, hF_diff, hRhs_diff⟩ :=
    exists_lpNorm_tangentialTwiceFullRhs_sub_le le_rfl hΩ_open c
      (Fact.out : 1 ≤ s) hs_top hr_pos hr_lt hlam hLam hMu hMφ hc_g hMg1 hKg hφ hφ_bnd
  let lam_M : ℝ := (Lam_H * c.L ^ 2)⁻¹
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hlam_M : 0 < lam_M := inv_pos.2 (mul_pos hLam_pos (sq_pos_of_pos hL_pos))
  let Λ : ℝ := ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H)
  let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
  let V₂ : ℝ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r))) ^ s.toReal⁻¹).toReal
  let V₁ : ℝ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹).toReal
  let M_z0_u : ℝ := BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * (Mu + Mφ) * V₂
  let M_z1_u : ℝ := BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) * V₂
  let C_unif : ℝ := (C_CZ : ℝ) / lam_M * F_unif +
    ((C_CZ : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) * (2 * M₂₁ * M_z1_u + M₂₂ * M_z0_u)
  have hBΦ : 0 ≤ BΦ := le_trans hL_pos.le (le_max_left _ _)
  have hV₂ : 0 ≤ V₂ := ENNReal.toReal_nonneg
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hC_unif : 0 ≤ C_unif := by positivity
  let C_inv_diff : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2
  let F_tot_d : ℝ := F_diff + ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_unif
  let M_z0_d : ℝ := BΦ ^ 2 * (Fintype.card (OrderedFinpartition 2) : ℝ) * V₁
  let M_z1_d : ℝ := BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * V₁
  let C_diff : ℝ := (C_CZ : ℝ) / lam_M * F_tot_d +
    ((C_CZ : ℝ) / lam_M * ((m + 1 : ℕ) : ℝ) * Λ + 1) * (2 * M₁₁ * M_z1_d + M₁₂ * M_z0_d)
  have hC_diff : 0 ≤ C_diff := by positivity
  have hunif : ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
      0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
      (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ K2 * dist x y ^ (γ : ℝ)) →
      (∀ x ∈ Ω, c_g ≤ g x) → (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
      eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) → EqOn u φ (frontier Ω) →
      ∀ {p q : Fin (m + 1)}, p ≠ 0 → q ≠ 0 →
        lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
          fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1))) s
          (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C_unif := by
    intro u g Mu4 hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hu2_hol hg_lo hg1 hg_2s hdet hbdry
      p q hp0 hq0
    have hH_symm : ∀ x ∈ Ω, (mongeAmpereHessian u x).IsSymm := fun x hx ↦
      mongeAmpereHessian_isSymm ((hu.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
    have hH_bnd : ∀ x ∈ Ω, ∀ i j : Fin (m + 1), |mongeAmpereHessian u x i j| ≤ Mu :=
      fun x hx i j ↦ abs_mongeAmpereHessian_le (fun y hy ↦ hu_bnd 2 (by norm_num) y hy) hx i j
    have hH_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j : Fin (m + 1),
        |mongeAmpereHessian u x i j - mongeAmpereHessian u y i j| ≤ K2 * dist x y ^ (γ : ℝ) :=
      fun x hx y hy i j ↦ abs_mongeAmpereHessian_sub_le hu2_hol hx hy i j
    obtain ⟨-, hA₀_quad, hA_osc, hA_bnd⟩ := hosc hH_symm hH_ell hH_bnd hH_hol
    exact tangential_snd_deriv_lpNorm_unif_aux hΩ_open c hs hs_top hlam hLam hMu hMφ hc_g
      hφ_cont hφ hφ_bnd hr_pos h2r_lt hΦ_bnd4 hζ₂_cd hζ₂_cpt hζ₂_sub hζ₂_rng hζ₂_one hζ₂_M1
      hζ₂_M2 hF_unif hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hA₀_quad hA_osc hA_bnd
      (hRhs_unif hu hg hH_ell hu_bnd hg_lo hg1 hg_2s) hg_lo hdet hbdry hp0 hq0
  refine ⟨r, C_unif, C_diff, hr_pos, hr_le_R, hC_unif, hC_diff, hunif, ?_⟩
  intro u₁ u₂ g₁ g₂ Mu4 δu δg0 δg1 δKg hMu4 hδu hδg0 hδg1 hδKg hu₁_cont hu₂_cont hu₁ hu₂ hg₁ hg₂
    hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₁_hol hu₂_hol hdu hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1
    hg₂_2s hg_diff2s hdet₁ hdet₂ hbdry₁ hbdry₂ p q hp0 hq0
  have hH₁_symm : ∀ x ∈ Ω, (mongeAmpereHessian u₁ x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm ((hu₁.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
  have hH₁_bnd : ∀ x ∈ Ω, ∀ i j : Fin (m + 1), |mongeAmpereHessian u₁ x i j| ≤ Mu :=
    fun x hx i j ↦ abs_mongeAmpereHessian_le (fun y hy ↦ hu₁_bnd 2 (by norm_num) y hy) hx i j
  have hH₁_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j : Fin (m + 1),
      |mongeAmpereHessian u₁ x i j - mongeAmpereHessian u₁ y i j| ≤ K2 * dist x y ^ (γ : ℝ) :=
    fun x hx y hy i j ↦ abs_mongeAmpereHessian_sub_le hu₁_hol hx hy i j
  obtain ⟨-, hA₀_quad, hA_osc_2r, hA_bnd_2r⟩ := hosc hH₁_symm hH₁ hH₁_bnd hH₁_hol
  have hH₁_euc_sub : (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ⊆
      (halfBallEuc m (2 * r) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := fun z hz ↦ by
    rw [mem_halfBallEuc_iff, mem_halfBallOpen] at hz ⊢
    exact ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hA_osc : ∀ z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u₁) c.Φ z -
        chartHessianInvBaseCLM (mongeAmpereHessian u₁) c.Φ r‖ ≤
        halfSpaceCZDelta m s hs hs_top * chartHessianInvEllipticityLower c Lam_H :=
    fun z hz ↦ hA_osc_2r z (hH₁_euc_sub hz)
  have hA_bnd : ∀ z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      ‖chartHessianInvEucCLM (mongeAmpereHessian u₁) c.Φ z‖ ≤
        ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H) :=
    fun z hz ↦ hA_bnd_2r z (hH₁_euc_sub hz)
  exact tangential_snd_deriv_lpNorm_sub_aux hΩ_open c hs hs_top hlam hLam hMu hMφ hc_g hMg1 hKg
    hφ_cont hφ hφ_bnd hr_pos h2r_lt hΦ2 hΦ3 hΦ4 hζ₁_cd hζ₁_cpt hζ₁_sub hζ₁_rng hζ₁_one hζ₁_M1
    hζ₁_M2 hC_unif hunif hF_diff hRhs_diff hMu4 hδu hδg0 hδg1 hδKg hu₁_cont hu₂_cont hu₁ hu₂
    hg₁ hg₂ hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₂_hol hdu hA₀_quad hA_osc hA_bnd hg₁_lo hg₂_lo
    hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s hdet₁ hdet₂ hbdry₁ hbdry₂ hp0 hq0

end TangentialEstimates

end TauCeti.PDE

end
