/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import PaperLib.Analysis.PDE.StokesOseenExterior.StokesTransfer
import PaperLib.Analysis.StokesOseenExterior.HeywoodStokes
import PaperLib.Analysis.StokesOseenExterior.OseenResolvent
import PaperLib.Analysis.StokesOseenExterior.RotationalCommutator

/-!
# Heywood Invading-Domain Uniform Stokes Coercivity and Rotational Commutator Assembly

This module derives an $R$-independent rotational boundary-cutoff commutator estimate for steady
Dirichlet Stokes solutions on truncated exterior $C^{3,0}$ domains $\Omega_R = \Omega \cap B(0, R)$
(`PaperLib.Analysis.StokesOseenExterior.exists_uniform_rotational_commutator_bound`) from
`PaperLib.Analysis.StokesOseenExterior.RotationalCommutator` and
`PaperLib.Analysis.StokesOseenExterior.HeywoodStokes`, and assembles all three pillars of
`PaperLib.Analysis.StokesOseenExterior.heywood_invading_domain_stokes_coercivity_proved`:

1. $R$-uniform Sobolev embedding $L^6(\Omega_R) \hookrightarrow \dot{H}_0^1(\Omega_R)$
   (imported via `PaperLib.Analysis.StokesOseenExterior.ResolventSpaces` /
   `PaperLib.Analysis.StokesOseenExterior.HeywoodStokes`);
2. $R$-uniform invading-domain steady Dirichlet Stokes coercivity
   (`PaperLib.Analysis.StokesOseenExterior.HeywoodStokes`);
3. Bounded-domain rotating Oseen resolvent solvability with Helmholtz-projected Laplacian energy
   identities (`PaperLib.Analysis.StokesOseenExterior.OseenResolvent`) combined with the
   $R$-independent rotational commutator estimate.
-/

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE
open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Component Norm Helpers and Algebraic Collapse -/

private lemma sum_lpNorm_re_im_le {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) (fRe fIm : Fin 3 → Euclid3 → ℝ)
    (hmeas : ∀ j : Fin 3, AEStronglyMeasurable (fRe j) μ ∧ AEStronglyMeasurable (fIm j) μ)
    (hf : ∀ j : Fin 3, fRe j =ᵐ[μ] (fun x ↦ (F x j).re) ∧ fIm j =ᵐ[μ] (fun x ↦ (F x j).im)) :
    (∑ j : Fin 3, lpNorm (fRe j) 2 μ) ≤ 3 * lpNorm F 2 μ ∧
    (∑ j : Fin 3, lpNorm (fIm j) 2 μ) ≤ 3 * lpNorm F 2 μ := by
  have h1 : ∀ j : Fin 3, lpNorm (fRe j) 2 μ ≤ lpNorm F 2 μ ∧ lpNorm (fIm j) 2 μ ≤ lpNorm F 2 μ :=
    fun j ↦ by
      refine ⟨?_, ?_⟩ <;> rw [lpNorm, lpNorm] <;>
        refine ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_ae ?_ ?_)
      · exact (hmeas j).1
      · exact (hf j).1.mono fun x hx ↦ by
          rw [hx, Real.norm_eq_abs]
          exact (Complex.abs_re_le_norm (F x j)).trans (PiLp.norm_apply_le (F x) j)
      · exact (hmeas j).2
      · exact (hf j).2.mono fun x hx ↦ by
          rw [hx, Real.norm_eq_abs]
          exact (Complex.abs_im_le_norm (F x j)).trans (PiLp.norm_apply_le (F x) j)
  refine ⟨(Finset.sum_le_sum fun j _ ↦ (h1 j).1).trans (by simp),
    (Finset.sum_le_sum fun j _ ↦ (h1 j).2).trans (by simp)⟩

private lemma sum_lp_norm_re_im_le {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) (fRe fIm : Fin 3 → Lp ℝ 2 μ)
    (hf : ∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[μ] (fun x ↦ (F x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[μ] (fun x ↦ (F x j).im)) :
    (∑ j : Fin 3, ‖fRe j‖) ≤ 3 * lpNorm F 2 μ ∧ (∑ j : Fin 3, ‖fIm j‖) ≤ 3 * lpNorm F 2 μ := by
  have h := sum_lpNorm_re_im_le hF (fun j ↦ (fRe j : Euclid3 → ℝ))
    (fun j ↦ (fIm j : Euclid3 → ℝ))
    (fun j ↦ ⟨Lp.aestronglyMeasurable _, Lp.aestronglyMeasurable _⟩) hf
  have hrew : ∀ (g : Fin 3 → Lp ℝ 2 μ), ∑ j : Fin 3, ‖g j‖ =
      ∑ j : Fin 3, lpNorm (g j : Euclid3 → ℝ) 2 μ := fun g ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [Lp.norm_def, lpNorm]
  rw [hrew fRe, hrew fIm]
  exact h

private lemma sum_grad_norm_re_im_le {D : Opens Euclid3} {Dw : Euclid3 → Mat3C}
    (hDw : MemLp Dw 2 (volume.restrict (D : Set Euclid3))) (uRe uIm : Fin 3 → W1p volume D 2)
    (hgr : ∀ j : Fin 3,
      (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).re) ∧
      (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).im)) :
    (∑ j : Fin 3, ‖W1p.gradient (uRe j)‖) ≤
      3 * lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) ∧
    (∑ j : Fin 3, ‖W1p.gradient (uIm j)‖) ≤
      3 * lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) := by
  have hrow : ∀ (j : Fin 3) (x : Euclid3) (g : Fin 3 → ℝ),
      (∀ k, |g k| ≤ ‖Dw x (j, k)‖) → ‖WithLp.toLp 2 g‖ ≤ ‖Dw x‖ := fun j x g hg ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
      (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖Dw x (i, k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hg k)
  have h1 : ∀ j : Fin 3,
      ‖W1p.gradient (uRe j)‖ ≤ lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) ∧
      ‖W1p.gradient (uIm j)‖ ≤ lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) := fun j ↦ by
    refine ⟨?_, ?_⟩ <;> rw [Lp.norm_def, lpNorm] <;>
      refine ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    · exact (hgr j).1.mono fun x hx ↦ hx ▸ hrow j x _ fun k ↦ Complex.abs_re_le_norm _
    · exact (hgr j).2.mono fun x hx ↦ hx ▸ hrow j x _ fun k ↦ Complex.abs_im_le_norm _
  refine ⟨(Finset.sum_le_sum fun j _ ↦ (h1 j).1).trans (by simp),
    (Finset.sum_le_sum fun j _ ↦ (h1 j).2).trans (by simp)⟩

private lemma commutator_algebraic_collapse {r_A r_K N₀ M_h C_ψ C_A C_K cF cP D H : ℝ}
    (hr_A : 0 ≤ r_A) (hr_K : 0 ≤ r_K) (hN₀ : 0 ≤ N₀) (hM_h : 0 ≤ M_h) (hC_ψ : 0 ≤ C_ψ)
    (hC_A : 0 ≤ C_A) (_hC_K : 0 ≤ C_K) (hcF : 0 ≤ cF) (hcP : 0 ≤ cP) (hD : 0 ≤ D) (hH : 0 ≤ H)
    {sf sg sua suk pa : ℝ} (_hsf0 : 0 ≤ sf) (hsg0 : 0 ≤ sg) (hsua0 : 0 ≤ sua)
    (hsuk0 : 0 ≤ suk) (hpa0 : 0 ≤ pa)
    (hsf : sf ≤ cF * H) (hsg : sg ≤ 3 * D) (hsua : sua ≤ 3 * C_A * D)
    (hsuk : suk ≤ 3 * C_K * D) (hpa : pa ≤ cP * (H + D)) :
    2 * r_A * M_h * (sua + sg) * pa + sf * (suk + r_K * sg) +
      C_ψ * (sf + sg + sua + pa) * (suk + r_K * (sg + N₀ * sua)) ≤
      (2 * r_A * M_h * (3 * C_A + 3) * cP + cF * (3 * C_K + r_K * 3) +
        C_ψ * (cF + 3 + 3 * C_A + cP) * (3 * C_K + r_K * (3 + N₀ * (3 * C_A)))) *
        D * (H + D) := by
  have h1 : 2 * r_A * M_h * (sua + sg) * pa ≤
      2 * r_A * M_h * (3 * C_A + 3) * cP * D * (H + D) := by
    have h_ug : sua + sg ≤ (3 * C_A + 3) * D := by linarith
    calc 2 * r_A * M_h * (sua + sg) * pa
        ≤ 2 * r_A * M_h * ((3 * C_A + 3) * D) * (cP * (H + D)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_ug (by positivity)) hpa hpa0 (by positivity)
      _ = 2 * r_A * M_h * (3 * C_A + 3) * cP * D * (H + D) := by ring
  have h2 : sf * (suk + r_K * sg) ≤ cF * (3 * C_K + r_K * 3) * D * (H + D) := by
    have h_kg : suk + r_K * sg ≤ (3 * C_K + r_K * 3) * D := by nlinarith
    have hsf' : sf ≤ cF * (H + D) := by nlinarith
    calc sf * (suk + r_K * sg)
        ≤ (cF * (H + D)) * ((3 * C_K + r_K * 3) * D) :=
          mul_le_mul hsf' h_kg (by positivity) (by positivity)
      _ = cF * (3 * C_K + r_K * 3) * D * (H + D) := by ring
  have h3 : C_ψ * (sf + sg + sua + pa) * (suk + r_K * (sg + N₀ * sua)) ≤
      C_ψ * (cF + 3 + 3 * C_A + cP) * (3 * C_K + r_K * (3 + N₀ * (3 * C_A))) * D * (H + D) := by
    have h_tot : sf + sg + sua + pa ≤ (cF + 3 + 3 * C_A + cP) * (H + D) := by nlinarith
    have h_in : sg + N₀ * sua ≤ (3 + N₀ * (3 * C_A)) * D := by
      have := mul_le_mul_of_nonneg_left hsua hN₀; linarith
    have h_sec : suk + r_K * (sg + N₀ * sua) ≤ (3 * C_K + r_K * (3 + N₀ * (3 * C_A))) * D := by
      have := mul_le_mul_of_nonneg_left h_in hr_K; linarith
    calc C_ψ * (sf + sg + sua + pa) * (suk + r_K * (sg + N₀ * sua))
        ≤ C_ψ * ((cF + 3 + 3 * C_A + cP) * (H + D)) *
            ((3 * C_K + r_K * (3 + N₀ * (3 * C_A))) * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_tot hC_ψ) h_sec (by positivity) (by positivity)
      _ = C_ψ * (cF + 3 + 3 * C_A + cP) * (3 * C_K + r_K * (3 + N₀ * (3 * C_A))) * D * (H + D) :=
          by ring
  linarith

/-! ### Section 2: Per-Radius Commutator Bound and Uniform Assembly -/

private lemma rotational_commutator_at_R {A ΩR : Opens Euclid3} {R r_A r_K : ℝ}
    (hR_pos : 0 < R) (hAΩ : A ≤ ΩR) (hΩB : ΩR ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    (hΩR_bdd : Bornology.IsBounded (ΩR : Set Euclid3))
    (hA_bdd : Bornology.IsBounded (A : Set Euclid3))
    (hr_A : 0 ≤ r_A) (hr_K : 0 ≤ r_K)
    (hAr : (A : Set Euclid3) ⊆ closedBall (0 : Euclid3) r_A)
    (hKB : closedBall (0 : Euclid3) r_K ⊆ ball (0 : Euclid3) R)
    (hWΩ : ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K ⊆ (ΩR : Set Euclid3))
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N₀ M_h C_ψ C_nec : ℝ}
    (hN₀ : 0 ≤ N₀) (hM_h : 0 ≤ M_h) (hC_ψ : 0 ≤ C_ψ) (hC_nec : 0 ≤ C_nec)
    (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hψN : ∀ x, |ψ x| ≤ N₀) (hgψN : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgc : HasCompactSupport (∇ ψ)) (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    (hBψ : ball (0 : Euclid3) R ∩ tsupport ψ ⊆ ΩR)
    (hWψ : ∀ x ∈ ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K, ψ x = 1)
    (hMh_val : ∀ (j : Fin 3) (x : Euclid3),
      |⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ M_h)
    (hMh_grad : ∀ (j : Fin 3) (x : Euclid3),
      ‖∇ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ M_h)
    (htr : ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
      {u : Fin 3 → W1p volume ΩR 2} {p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))},
      IsWeakStokesOn ΩR f 0 u p → (∀ j : Fin 3, u j ∈ w1p0Submodule volume ΩR 2) →
      ∃ (fV : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
        (hV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
        (uV : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
        (pV : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))),
        IsWeakStokesOn ⟨ball (0 : Euclid3) R, isOpen_ball⟩ fV (W1p.value hV) uV pV ∧
        (∀ j : Fin 3, uV j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) ∧
        (∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
          ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x)) ∧
        ((pV : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
          ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) ∧
        (∑ l : Fin 3, ‖fV l‖ + ‖W1p.gradient hV‖ + ‖W1p.value hV‖ +
            ∑ l : Fin 3, ‖W1p.gradient (uV l)‖) ≤
          C_ψ * (∑ l : Fin 3, ‖f l‖ + ∑ l : Fin 3, ‖W1p.gradient (u l)‖ +
            ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (u l))‖ +
            ‖Wkp.restrictL hAΩ 0 p‖))
    {f v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {π_st : Euclid3 → ℂ} {Dπ_st : Euclid3 → Vec3C}
    (hs : IsDirichletStokesResolventOn (ΩR : Set Euclid3) 2 0 f v Dv D2v π_st Dπ_st)
    (hf_mem : MemLp f 2 (volume.restrict (ΩR : Set Euclid3)))
    (hDv_mem : MemLp Dv 2 (volume.restrict (ΩR : Set Euclid3)))
    (hDπ_mem : MemLp Dπ_st 2 (volume.restrict (ΩR : Set Euclid3)))
    {fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {uRe uIm : Fin 3 → W1p volume ΩR 2}
    {pRe pIm : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))} {cRe cIm : ℝ}
    (hu0 : ∀ j : Fin 3, uRe j ∈ w1p0Submodule volume ΩR 2 ∧ uIm j ∈ w1p0Submodule volume ΩR 2)
    (hf_ae : ∀ j : Fin 3,
      (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] (fun x ↦ (f x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] (fun x ↦ (f x j).im))
    (hu_ae : ∀ j : Fin 3,
      (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (v x j).re) ∧
      (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (v x j).im) ∧
      (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
      (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im))
    (hp_ae : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (π_st x).re - cRe) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (π_st x).im - cIm))
    (hsRe : IsWeakStokesOn ΩR fRe 0 uRe pRe) (hsIm : IsWeakStokesOn ΩR fIm 0 uIm pIm)
    (hpARe_bd : ‖Wkp.restrictL hAΩ 0 pRe‖ ≤
      C_nec * (lpNorm f 2 (volume.restrict (ΩR : Set Euclid3)) +
        lpNorm Dv 2 (volume.restrict (ΩR : Set Euclid3))))
    (hpAIm_bd : ‖Wkp.restrictL hAΩ 0 pIm‖ ≤
      C_nec * (lpNorm f 2 (volume.restrict (ΩR : Set Euclid3)) +
        lpNorm Dv 2 (volume.restrict (ΩR : Set Euclid3)))) :
    let μR := volume.restrict (ΩR : Set Euclid3)
    let C_A := (volume (A : Set Euclid3)).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst
    let C_K := (volume (closedBall (0 : Euclid3) r_K)).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst
    let C_comp := 2 * r_A * M_h * (3 * C_A + 3) * C_nec + 3 * (3 * C_K + r_K * 3) +
      C_ψ * (3 + 3 + 3 * C_A + C_nec) * (3 * C_K + r_K * (3 + N₀ * (3 * C_A)))
    |(∫ x in (ΩR : Set Euclid3), (∑ j : Fin 3,
      rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (f x j)).re)| ≤
      2 * C_comp * lpNorm Dv 2 μR * (lpNorm f 2 μR + lpNorm Dv 2 μR) := by
  intro μR C_A C_K C_comp
  let K : Set Euclid3 := closedBall (0 : Euclid3) r_K
  let D : ℝ := lpNorm Dv 2 μR
  let H : ℝ := lpNorm f 2 μR
  have hD_nn : 0 ≤ D := lpNorm_nonneg
  have hH_nn : 0 ≤ H := lpNorm_nonneg
  have hC_A_nn : 0 ≤ C_A :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) uniformSobolevConst_pos.le
  have hC_K_nn : 0 ≤ C_K :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) uniformSobolevConst_pos.le
  have hgRe_mem : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dπ_st x k).re) 2 μR := by
    refine hDπ_mem.norm.mono' (((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ Complex.continuous_re.comp
        (PiLp.continuous_apply 2 _ k))).comp_aestronglyMeasurable
      hDπ_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
  have hgIm_mem : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dπ_st x k).im) 2 μR := by
    refine hDπ_mem.norm.mono' (((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ Complex.continuous_im.comp
        (PiLp.continuous_apply 2 _ k))).comp_aestronglyMeasurable
      hDπ_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm _)
  obtain ⟨qRe, hqRe, -⟩ := exists_w1p_of_hasMultiIndexWeakDeriv_sub_const
    hgRe_mem (fun k ↦ (hs.2.2.2 k).1) cRe hp_ae.1
  obtain ⟨qIm, hqIm, -⟩ := exists_w1p_of_hasMultiIndexWeakDeriv_sub_const
    hgIm_mem (fun k ↦ (hs.2.2.2 k).2) cIm hp_ae.2
  have hvA_bd : lpNorm v 2 (volume.restrict (A : Set Euclid3)) ≤ C_A * D :=
    lpNorm_two_subset_le_of_hasZeroDirichletTraceOn hAΩ ΩR.isOpen hΩR_bdd hA_bdd hs.2.1 hDv_mem
  have hΩK_bdd : Bornology.IsBounded ((ΩR : Set Euclid3) ∩ K) :=
    isBounded_closedBall.subset inter_subset_right
  have hvK_bd : lpNorm v 2 (volume.restrict ((ΩR : Set Euclid3) ∩ K)) ≤ C_K * D := by
    have h1 := lpNorm_two_subset_le_of_hasZeroDirichletTraceOn inter_subset_left ΩR.isOpen hΩR_bdd
      hΩK_bdd hs.2.1 hDv_mem
    have hvol : (volume ((ΩR : Set Euclid3) ∩ K)).toReal ^ (1 / 3 : ℝ) ≤
        (volume K).toReal ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono isBounded_closedBall.measure_lt_top.ne
          (measure_mono inter_subset_right))
        (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hvol uniformSobolevConst_pos.le) lpNorm_nonneg)
  have hv6_mem : MemLp v (ENNReal.ofReal 6) μR :=
    (memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn ΩR.isOpen hΩR_bdd hs.2.1 hDv_mem).1
  have hv_mem_sub : ∀ {S : Set Euclid3}, S ⊆ (ΩR : Set Euclid3) → Bornology.IsBounded S →
      MemLp v 2 (volume.restrict S) := fun {S} hS hSb ↦ by
    have h6eq : ENNReal.ofReal 6 = (6 : ℝ≥0∞) := by norm_num
    have hfin : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hSb.measure_lt_top⟩
    exact ((h6eq ▸ hv6_mem).mono_measure (Measure.restrict_mono hS le_rfl)).mono_exponent
      (by norm_num)
  have hf_sum : (∑ j : Fin 3, ‖fRe j‖) ≤ 3 * H ∧ (∑ j : Fin 3, ‖fIm j‖) ≤ 3 * H :=
    sum_lp_norm_re_im_le hf_mem fRe fIm hf_ae
  have hg_sum : (∑ j : Fin 3, ‖W1p.gradient (uRe j)‖) ≤ 3 * D ∧
      (∑ j : Fin 3, ‖W1p.gradient (uIm j)‖) ≤ 3 * D :=
    sum_grad_norm_re_im_le (D := ΩR) hDv_mem uRe uIm
      (fun j ↦ ⟨(hu_ae j).2.2.1, (hu_ae j).2.2.2⟩)
  have huA_sum : (∑ j : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (uRe j))‖) ≤ 3 * C_A * D ∧
      (∑ j : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (uIm j))‖) ≤ 3 * C_A * D := by
    have h := sum_lp_norm_re_im_le (hv_mem_sub hAΩ hA_bdd)
      (fun j ↦ W1p.value (W1p.restrictL hAΩ (uRe j)))
      (fun j ↦ W1p.value (W1p.restrictL hAΩ (uIm j)))
      (fun j ↦ ⟨(W1p.value_restrictL_ae hAΩ (uRe j)).trans
          (ae_restrict_of_ae_restrict_of_subset hAΩ (hu_ae j).1),
        (W1p.value_restrictL_ae hAΩ (uIm j)).trans
          (ae_restrict_of_ae_restrict_of_subset hAΩ (hu_ae j).2.1)⟩)
    have hbd : 3 * lpNorm v 2 (volume.restrict (A : Set Euclid3)) ≤ 3 * C_A * D :=
      (mul_le_mul_of_nonneg_left hvA_bd (by norm_num)).trans_eq (by ring)
    exact ⟨h.1.trans hbd, h.2.trans hbd⟩
  have huK_sum : (∑ j : Fin 3, lpNorm (W1p.value (uRe j) : Euclid3 → ℝ) 2
        (volume.restrict ((ΩR : Set Euclid3) ∩ K))) ≤ 3 * C_K * D ∧
      (∑ j : Fin 3, lpNorm (W1p.value (uIm j) : Euclid3 → ℝ) 2
        (volume.restrict ((ΩR : Set Euclid3) ∩ K))) ≤ 3 * C_K * D := by
    have h := sum_lpNorm_re_im_le (hv_mem_sub inter_subset_left hΩK_bdd)
      (fun j ↦ (W1p.value (uRe j) : Euclid3 → ℝ))
      (fun j ↦ (W1p.value (uIm j) : Euclid3 → ℝ))
      (fun j ↦ ⟨(Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl),
        (Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl)⟩)
      (fun j ↦ ⟨ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu_ae j).1,
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu_ae j).2.1⟩)
    have hbd : 3 * lpNorm v 2 (volume.restrict ((ΩR : Set Euclid3) ∩ K)) ≤ 3 * C_K * D :=
      (mul_le_mul_of_nonneg_left hvK_bd (by norm_num)).trans_eq (by ring)
    exact ⟨h.1.trans hbd, h.2.trans hbd⟩
  have hRe_bd : |∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
      (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x| ≤ C_comp * D * (H + D) :=
    (real_rotational_commutator_bound hR_pos hAΩ hΩB hr_A hr_K hAr hKB hWΩ hψ hN₀ hM_h hC_ψ
      hψ01 hψN hgψN hgc hgs hBψ hWψ hMh_val hMh_grad hqRe hsRe
      (htr hsRe fun j ↦ (hu0 j).1)).trans
      (commutator_algebraic_collapse hr_A hr_K hN₀ hM_h hC_ψ hC_A_nn hC_K_nn
        (by norm_num) hC_nec hD_nn hH_nn
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg) (norm_nonneg _)
        hf_sum.1 hg_sum.1 huA_sum.1 huK_sum.1 hpARe_bd)
  have hIm_bd : |∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
      (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x| ≤ C_comp * D * (H + D) :=
    (real_rotational_commutator_bound hR_pos hAΩ hΩB hr_A hr_K hAr hKB hWΩ hψ hN₀ hM_h hC_ψ
      hψ01 hψN hgψN hgc hgs hBψ hWψ hMh_val hMh_grad hqIm hsIm
      (htr hsIm fun j ↦ (hu0 j).2)).trans
      (commutator_algebraic_collapse hr_A hr_K hN₀ hM_h hC_ψ hC_A_nn hC_K_nn
        (by norm_num) hC_nec hD_nn hH_nn
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg) (norm_nonneg _)
        hf_sum.2 hg_sum.2 huA_sum.2 huK_sum.2 hpAIm_bd)
  have hF_split : f =ᵐ[μR] complexVecOfLp fRe fIm :=
    ae_eq_complexVecOfLp_iff.mpr hf_ae
  have hv_split : v =ᵐ[μR] complexVecOfW1p uRe uIm :=
    ae_eq_complexVecOfW1p_iff.mpr fun j ↦ ⟨(hu_ae j).1, (hu_ae j).2.1⟩
  have hDv_split : Dv =ᵐ[μR] complexGradOfW1p uRe uIm :=
    ae_eq_complexGradOfW1p_iff.mpr fun j ↦ ⟨(hu_ae j).2.2.1, (hu_ae j).2.2.2⟩
  have hcmplx := integral_rotationalDrift_re_eq_real_sum (D := ΩR) hR_pos.le
    ((show (ΩR : Set Euclid3) ⊆ ball (0 : Euclid3) R from hΩB).trans ball_subset_closedBall)
    hF_split hv_split hDv_split
  rw [hcmplx]
  have htri : |(∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
        (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x) +
      (∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
        (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x)| ≤
      |∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
        (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x| +
      |∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3),
        (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x| :=
    abs_add_le _ _
  dsimp only [D, H] at hRe_bd hIm_bd
  linarith [htri, hRe_bd, hIm_bd]

/-- **$R$-Uniform Rotational Boundary-Cutoff Commutator Estimate**: for any exterior $C^{3,0}$
domain $\Omega \subset \mathbb{R}^3$ with $\Omega^c \subseteq B(0, R_0)$, there exists
$C_{\mathrm{rot}} > 0$ independent of $R \ge R_0 + 1$ such that every steady Dirichlet Stokes
solution $(f, v, Dv, D^2 v, \pi_{\mathrm{st}}, D\pi_{\mathrm{st}})$ on $\Omega_R = \Omega \cap
B(0, R)$ with $f, Dv, D\pi_{\mathrm{st}} \in L^2(\Omega_R)$ obeys
$\left|\mathrm{Re}\int_{\Omega_R} T^{\mathrm{rot}}(v, Dv) \cdot \overline{f}\right|
\le C_{\mathrm{rot}} \|Dv\|_{L^2(\Omega_R)} (\|f\|_{L^2(\Omega_R)} + \|Dv\|_{L^2(\Omega_R)})$.
-/
public theorem exists_uniform_rotational_commutator_bound {Ω : Set Euclid3} {R₀ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 3 0 Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀) :
    ∃ C_rot : ℝ, 0 < C_rot ∧
      ∀ (R : ℝ) (f v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
        (π_st : Euclid3 → ℂ) (Dπ_st : Euclid3 → Vec3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        IsDirichletStokesResolventOn ΩR 2 0 f v Dv D2v π_st Dπ_st →
        MemLp f 2 μR → MemLp Dv 2 μR → MemLp Dπ_st 2 μR →
        |(∫ x in ΩR, (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (f x j)).re)| ≤
          C_rot * lpNorm Dv 2 μR * (lpNorm f 2 μR + lpNorm Dv 2 μR) := by
  let r_A : ℝ := R₀ + 3 / 4
  let r_K : ℝ := R₀ + 5 / 8
  let A : Opens Euclid3 := ⟨sphericalShell 3 (R₀ + 1 / 4) r_A, isOpen_sphericalShell 3 _ _⟩
  let K : Set Euclid3 := closedBall (0 : Euclid3) r_K
  have hA_bdd : Bornology.IsBounded (A : Set Euclid3) :=
    (isBoundedLipschitzDomain_iff.mp
      (isBoundedLipschitzDomain_sphericalShell3 (by linarith) (by dsimp [r_A]; linarith))).1
  have hAr : (A : Set Euclid3) ⊆ closedBall (0 : Euclid3) r_A := fun x hx ↦ by
    change x ∈ sphericalShell 3 (R₀ + 1 / 4) r_A at hx
    rw [sphericalShell_def] at hx
    exact mem_closedBall_zero_iff.mpr hx.2.le
  obtain ⟨χ, hχ_cd, hχ_cs, _, hχ_01, hχ_one, hχ_zero, _⟩ :=
    exists_radial_smooth_cutoff (r₁ := R₀ + 3 / 8) (r₂ := r_K)
      (by linarith) (by dsimp [r_K]; linarith)
  obtain ⟨N₀', hN₀', _, hgχN⟩ :=
    (hχ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ_cs
  let ψ : Euclid3 → ℝ := fun x ↦ 1 - χ x
  let N₀ : ℝ := N₀' + 1
  have hN₀ : 0 ≤ N₀ := by dsimp [N₀]; linarith
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.sub hχ_cd
  have hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ by
    dsimp [ψ]; exact ⟨by linarith [(hχ_01 x).2], by linarith [(hχ_01 x).1]⟩
  have hψN : ∀ x, |ψ x| ≤ N₀ := fun x ↦ by
    rw [abs_of_nonneg (hψ01 x).1]; dsimp [N₀]; linarith [(hψ01 x).2]
  have hgψ_eq : ∇ ψ = -(∇ χ) := by
    ext x
    have h1 : fderiv ℝ ψ x = -(fderiv ℝ χ x) := by
      have hsub : HasFDerivAt ψ (0 - fderiv ℝ χ x) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub (hχ_cd.differentiable (by simp) x).hasFDerivAt
      simpa only [zero_sub] using hsub.fderiv
    simp [gradient, h1]
  have hgψN : ∀ x, ‖∇ ψ x‖ ≤ N₀ := fun x ↦ by
    rw [hgψ_eq, Pi.neg_apply, norm_neg]; dsimp [N₀]; linarith [hgχN x]
  have hgc : HasCompactSupport (∇ ψ) := by
    rw [hgψ_eq]; exact (HasCompactSupport.gradient hχ_cs).neg
  have hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3) := by
    rw [hgψ_eq, tsupport_neg]
    exact tsupport_grad_radial_cutoff_subset (by linarith) (by dsimp [r_A, r_K]; linarith)
      hχ_one hχ_zero
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hψ_cd.fderiv_right (m := ∞) (by simp))
  have hφ_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ ⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) :=
    fun j ↦ ContDiff.inner ℝ hgradψ contDiff_const
  have hφ_cs : ∀ j : Fin 3,
      HasCompactSupport (fun x ↦ ⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) :=
    fun j ↦ HasCompactSupport.of_support_subset_isCompact hgc.isCompact
      (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  choose Mj hMj hMj_val hMj_grad using fun j : Fin 3 ↦
    ((hφ_cd j).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hφ_cs j)
  let M_h : ℝ := ∑ j : Fin 3, Mj j
  have hM_h : 0 ≤ M_h := Finset.sum_nonneg fun j _ ↦ hMj j
  have hMh_val : ∀ (j : Fin 3) (x : Euclid3),
      |⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ M_h := fun j x ↦
    (hMj_val j x).trans (Finset.single_le_sum (fun k _ ↦ hMj k) (Finset.mem_univ j))
  have hMh_grad : ∀ (j : Fin 3) (x : Euclid3),
      ‖∇ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ M_h := fun j x ↦
    (hMj_grad j x).trans (Finset.single_le_sum (fun k _ ↦ hMj k) (Finset.mem_univ j))
  refine (exists_transfer_weakStokes (A := A) hψ_cd hN₀ hψN hgψN hgc hgs).elim fun C_ψ htr1 ↦ ?_
  rcases htr1 with ⟨hC_ψ, htr⟩
  refine (exists_necas_annulus_pressure_bound hΩ hR₀ hcompl (r₁ := R₀ + 1 / 4) (r₂ := r_A)
    (by linarith) (by dsimp [r_A]; linarith) (by dsimp [r_A]; linarith)).elim fun C_nec hnec1 ↦ ?_
  rcases hnec1 with ⟨hC_nec, hnec⟩
  let C_A : ℝ := (volume (A : Set Euclid3)).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst
  let C_K : ℝ := (volume K).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst
  let C_comp : ℝ :=
    2 * r_A * M_h * (3 * C_A + 3) * C_nec + 3 * (3 * C_K + r_K * 3) +
      C_ψ * (3 + 3 + 3 * C_A + C_nec) * (3 * C_K + r_K * (3 + N₀ * (3 * C_A)))
  have hC_comp_nn : 0 ≤ C_comp := by
    have hrA_nn : 0 ≤ r_A := by dsimp [r_A]; linarith
    have hrK_nn : 0 ≤ r_K := by dsimp [r_K]; linarith
    have hCA_nn : 0 ≤ C_A :=
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) uniformSobolevConst_pos.le
    have hCK_nn : 0 ≤ C_K :=
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) uniformSobolevConst_pos.le
    dsimp only [C_comp]; positivity
  refine ⟨2 * C_comp + 1, by positivity, fun R f v Dv D2v π_st Dπ_st hR ↦ ?_⟩
  intro ΩR_set μR hs hf_mem hDv_mem hDπ_mem
  let ΩR : Opens Euclid3 := ⟨ΩR_set, isOpen_truncatedDomain hΩ.isOpen R⟩
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hAΩ : A ≤ ΩR := sphericalShell_subset_truncatedDomain hcompl (by linarith)
    (by dsimp [r_A]; linarith)
  have hΩB : ΩR ≤ B := fun _ hx ↦ mem_ball_zero_iff.mpr (mem_truncatedDomain.mp hx).2
  have hAB : A ≤ B := hAΩ.trans hΩB
  have hKB : K ⊆ ball (0 : Euclid3) R := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by dsimp [r_K]; linarith))
  have hWΩ : ball (0 : Euclid3) R \ K ⊆ (ΩR : Set Euclid3) := fun x hx ↦ by
    refine mem_truncatedDomain.mpr ⟨?_, mem_ball_zero_iff.mp hx.1⟩
    by_contra hnot
    exact hx.2 (mem_closedBall_zero_iff.mpr
      (by dsimp [r_K]; linarith [mem_ball_zero_iff.mp (hcompl hnot)]))
  have hBψ : ball (0 : Euclid3) R ∩ tsupport ψ ⊆ ΩR := fun x hx ↦ by
    refine mem_truncatedDomain.mpr ⟨?_, mem_ball_zero_iff.mp hx.1⟩
    by_contra hnot
    have hlt : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hcompl hnot)
    have hnx : x ∉ tsupport ψ := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_ball.mem_nhds
        (show x ∈ ball (0 : Euclid3) (R₀ + 3 / 8) by rw [mem_ball_zero_iff]; linarith)] with y hy
      dsimp only [ψ]
      rw [hχ_one y (mem_ball_zero_iff.mp hy).le, sub_self]; rfl
    exact hnx hx.2
  have hΩψ : (ΩR : Set Euclid3) ∩ tsupport ψ ⊆ ball (0 : Euclid3) R := fun _ hx ↦ hΩB hx.1
  have hWψ : ∀ x ∈ ball (0 : Euclid3) R \ K, ψ x = 1 := fun x hx ↦ by
    dsimp only [ψ]
    rw [hχ_zero x (lt_of_not_ge fun h ↦ hx.2 (mem_closedBall_zero_iff.mpr h)).le, sub_zero]
  refine (hnec hR hs hf_mem hDv_mem hDπ_mem).elim fun fRe h1 ↦ h1.elim fun fIm h2 ↦
    h2.elim fun uRe h3 ↦ h3.elim fun uIm h4 ↦ h4.elim fun pRe h5 ↦ h5.elim fun pIm h6 ↦
    h6.elim fun cRe h7 ↦ h7.elim fun cIm h8 ↦ ?_
  rcases h8 with ⟨hu0, hf_ae, hu_ae, hp_ae, hsRe, hsIm, hpARe_bd, hpAIm_bd, _⟩
  have hbd := rotational_commutator_at_R (A := A) (ΩR := ΩR) (R := R) (r_A := r_A) (r_K := r_K)
    (by linarith) hAΩ hΩB (isBounded_truncatedDomain Ω R) hA_bdd (by dsimp [r_A]; linarith)
    (by dsimp [r_K]; linarith) hAr hKB hWΩ hψ_cd hN₀ hM_h hC_ψ.le hC_nec.le hψ01 hψN hgψN hgc
    hgs hBψ hWψ hMh_val hMh_grad (fun hst h0 ↦ htr hAΩ hAB hBψ hΩψ hst h0) hs hf_mem hDv_mem
    hDπ_mem hu0 hf_ae hu_ae hp_ae hsRe hsIm hpARe_bd hpAIm_bd
  have hDH_nn : 0 ≤ lpNorm Dv 2 μR * (lpNorm f 2 μR + lpNorm Dv 2 μR) :=
    mul_nonneg lpNorm_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have hbd' : |(∫ x in (ΩR : Set Euclid3), (∑ j : Fin 3,
      rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (f x j)).re)| ≤
      2 * C_comp * lpNorm Dv 2 μR * (lpNorm f 2 μR + lpNorm Dv 2 μR) := hbd
  change |(∫ x in (ΩR : Set Euclid3), _)| ≤ _
  linarith [hbd', hDH_nn]

/-- **Heywood Invading-Domain Uniform Stokes Coercivity and Rotating Oseen Assembly**: complete
proof under standard Lean axioms assembling the $R$-uniform Sobolev embedding
$H_0^1(\Omega_R) \hookrightarrow L^6(\Omega_R)$, $R$-uniform invading-domain steady Dirichlet
Stokes coercivity, bounded-domain rotating Oseen resolvent solvability with Helmholtz-projected
Laplacian energy identities, and the $R$-independent rotational boundary-cutoff commutator bound. -/
public theorem heywood_invading_domain_stokes_coercivity_proved
    {Ω : Set Euclid3} {R₀ : ℝ} (hΩ : IsExteriorCkHolderDomain 3 0 Ω)
    (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀) :
    ∃ C_H C_Sob C_rot : ℝ, 0 < C_H ∧ 0 < C_Sob ∧ 0 < C_rot ∧
      (∀ (R : ℝ) (w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        HasZeroDirichletTraceOn ΩR 2 w Dw → MemLp Dw 2 μR →
        MemLp w (ENNReal.ofReal 6) μR ∧
        lpNorm w (ENNReal.ofReal 6) μR ≤ C_Sob * lpNorm Dw 2 μR) ∧
      (∀ (R : ℝ) (F w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C)
          (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        IsDirichletStokesResolventOn ΩR 2 0 F w Dw D2w pi Dpi →
        MemLp F 2 μR → MemLp Dw 2 μR → MemLp D2w 2 μR → MemLp Dpi 2 μR →
        lpNorm D2w 2 μR + lpNorm Dpi 2 μR ≤ C_H * (lpNorm F 2 μR + lpNorm Dw 2 μR)) ∧
      (∀ (R lam om s : ℝ) (g : Euclid3 → Vec3C),
        R₀ + 1 ≤ R → 0 ≤ lam → 0 ≤ om →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        MemLp g 2 μR → MemLp g (ENNReal.ofReal (6 / 5)) μR →
        ∃ (v P_Δv : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
          (p π_st : Euclid3 → ℂ) (Dp Dπ_st : Euclid3 → Vec3C),
          IsDistributionalOseenResolventOn ΩR lam om s g v p ∧
          HasZeroDirichletTraceOn ΩR 2 v Dv ∧
          HasWeakSpatialHessVec ΩR v Dv D2v ∧
          HasWeakGradScalarOn ΩR p Dp ∧
          IsZeroMeanOn ΩR p ∧
          IsDirichletStokesResolventOn ΩR 2 0 (-P_Δv) v Dv D2v π_st Dπ_st ∧
          MemLp v 2 μR ∧ MemLp Dv 2 μR ∧ MemLp D2v 2 μR ∧
          MemLp p 2 μR ∧ MemLp Dp 2 μR ∧ MemLp P_Δv 2 μR ∧ MemLp Dπ_st 2 μR ∧
          (lpNorm Dv 2 μR ^ 2 +
            ∫ x in ΩR, (∑ j : Fin 3,
              (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
                (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re =
            ∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (v x j)).re) ∧
          (lpNorm P_Δv 2 μR ^ 2 -
            (∫ x in ΩR, ∑ k : Fin 3, (∑ j : Fin 3,
              ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
                starRingEnd ℂ (gradCol (Dv x) k j)).re) =
            om * (∫ x in ΩR, (∑ j : Fin 3,
              rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) -
            lam * (∫ x in ΩR, (∑ j : Fin 3,
              gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re) -
            (∫ x in ΩR, (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re)) ∧
          |(∫ x in ΩR, (∑ j : Fin 3,
            rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re)| ≤
            C_rot * lpNorm Dv 2 μR * (lpNorm D2v 2 μR + lpNorm Dv 2 μR)) := by
  refine (exists_uniform_stokes_coercivity hΩ hR₀ hcompl).elim fun C_H h1 ↦ ?_
  rcases h1 with ⟨hCH_pos, hcoer⟩
  refine (exists_uniform_rotational_commutator_bound hΩ hR₀ hcompl).elim fun C_rot' h2 ↦ ?_
  rcases h2 with ⟨hCrot'_pos, hrot⟩
  refine ⟨C_H, uniformSobolevConst, Real.sqrt 3 * C_rot', hCH_pos, uniformSobolevConst_pos,
    by positivity, ?_, hcoer, ?_⟩
  · intro R w Dw _ ΩR μR htr hDw
    exact memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn
      (isOpen_truncatedDomain hΩ.isOpen R) (isBounded_truncatedDomain Ω R) htr hDw
  · intro R lam om s g hR _ _ ΩR_set μR hg2 _
    let ΩR : Opens Euclid3 := ⟨ΩR_set, isOpen_truncatedDomain hΩ.isOpen R⟩
    have hR_gt : R₀ < R := by linarith
    have hlip : IsBoundedLipschitzDomain (ΩR : Set Euclid3) :=
      isBoundedLipschitzDomain_truncatedDomain hΩ hR₀ hcompl hR_gt
    have hconn : IsConnected (ΩR : Set Euclid3) :=
      isConnected_truncatedDomain hΩ hR₀ hcompl hR_gt
    refine (exists_hasCkHolderBoundary_truncatedDomain hΩ hR₀ hcompl hR_gt).elim
      fun r_R h3 ↦ h3.elim fun M_R hck ↦ ?_
    refine (exists_oseen_resolvent_solution_of_hasCkHolderBoundary (D := ΩR) hlip hconn hck
      lam om s hg2).elim fun v h4 ↦ h4.elim fun P_Δv h5 ↦ h5.elim fun Dv h6 ↦
      h6.elim fun D2v h7 ↦ h7.elim fun p h8 ↦ h8.elim fun π_st h9 ↦ h9.elim fun Dp h10 ↦
      h10.elim fun Dπ_st h11 ↦ ?_
    rcases h11 with ⟨hpde, htr, hhess, hgradp, hzero, hstokes, hv2, hDv2, hD2v2, hp2, hDp2,
      hP2, hDπ2, _, hP_bd, he1, he2⟩
    have hrot_neg := hrot R (-P_Δv) v Dv D2v π_st Dπ_st hR hstokes hP2.neg hDv2 hDπ2
    have hneg_int :
        (∫ x in ΩR_set, (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) =
        -(∫ x in ΩR_set, (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ ((-P_Δv) x j)).re) := by
      rw [← integral_neg]
      congr 1; ext x
      simp only [Pi.neg_apply, PiLp.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib,
        Complex.neg_re, neg_neg]
    have hrot_P :
        |(∫ x in ΩR_set, (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re)| ≤
        Real.sqrt 3 * C_rot' * lpNorm Dv 2 μR * (lpNorm D2v 2 μR + lpNorm Dv 2 μR) := by
      rw [hneg_int, abs_neg]
      have hnorm_neg : lpNorm (-P_Δv) 2 μR = lpNorm P_Δv 2 μR := by
        rw [lpNorm, lpNorm, eLpNorm_neg]
      have hsq1 : 1 ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hP_bd' : lpNorm P_Δv 2 μR ≤ Real.sqrt 3 * lpNorm D2v 2 μR := hP_bd
      have hsum : lpNorm (-P_Δv) 2 μR + lpNorm Dv 2 μR ≤
          Real.sqrt 3 * (lpNorm D2v 2 μR + lpNorm Dv 2 μR) := by
        rw [hnorm_neg]
        nlinarith [hP_bd', hsq1, (lpNorm_nonneg (f := Dv) (p := 2) (μ := μR)),
          (lpNorm_nonneg (f := D2v) (p := 2) (μ := μR))]
      calc |(∫ x in ΩR_set, (∑ j : Fin 3,
              rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ ((-P_Δv) x j)).re)|
          ≤ C_rot' * lpNorm Dv 2 μR * (lpNorm (-P_Δv) 2 μR + lpNorm Dv 2 μR) := hrot_neg
        _ ≤ C_rot' * lpNorm Dv 2 μR * (Real.sqrt 3 * (lpNorm D2v 2 μR + lpNorm Dv 2 μR)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hCrot'_pos.le lpNorm_nonneg)
        _ = Real.sqrt 3 * C_rot' * lpNorm Dv 2 μR * (lpNorm D2v 2 μR + lpNorm Dv 2 μR) := by ring
    exact ⟨v, P_Δv, Dv, D2v, p, π_st, Dp, Dπ_st, hpde, htr, hhess, hgradp, hzero, hstokes,
      hv2, hDv2, hD2v2, hp2, hDp2, hP2, hDπ2, he1, he2, hrot_P⟩

end PaperLib.Analysis.StokesOseenExterior
