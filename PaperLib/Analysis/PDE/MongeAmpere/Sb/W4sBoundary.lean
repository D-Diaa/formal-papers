/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sBoundaryCore
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Boundary-Chart Full `W^{4,s}` (`s > n`) Estimates for Monge–Ampère

Combines tangential fourth-order estimates (`W4sTangential`) with normal derivative recovery
(`W4sBoundaryCore`) to obtain full uniform and difference `L^s` bounds in flat chart
coordinates `halfBallOpen m (r / 2)`, then pushes them forward via `c.Ψ` to prove
`exists_boundary_chart_w4s_bounds` on `(c.Φ '' ball 0 r₀) ∩ Ω`.
-/

open PaperLib.PDE (exists_lpNorm_tangentialTwiceFullRhs_le
  exists_lpNorm_tangentialTwiceFullRhs_sub_le mongeAmpereDet mongeAmpereHessian)
open PaperLib.Analysis.PDE.MongeAmpere.Sb
  (ordPartCardMax ordPartCard_le_max norm_iteratedFDeriv_comp_chart_le_const)
@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

section FlatChartFull

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma flat_chart_unif_w4s_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {r C2Φ C3Φ C4Φ lam_H Lam_H Mφ F_unif C_unif : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMφ : 0 ≤ Mφ) (hFunif : 0 ≤ F_unif) (hCunif : 0 ≤ C_unif)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ} (hMu4 : 0 ≤ Mu4)
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hu4_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hRhs_u : ∀ p q : Fin (m + 1),
      eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal F_unif)
    (htan_u : ∀ p q : Fin (m + 1), p ≠ 0 → q ≠ 0 →
      lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C_unif) :
    let C_mix : ℝ := (Lam_H * c.L ^ 2) *
      (F_unif + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * C_unif)
    let C_norm : ℝ := (Lam_H * c.L ^ 2) *
      (F_unif + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * max C_unif C_mix)
    eLpNorm (iteratedFDeriv ℝ 4 ((u - φ) ∘ c.Φ)) s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 *
        (((m + 1 : ℕ) : ℝ) ^ 2 * C_unif + ((m + 1 : ℕ) : ℝ) * C_mix + C_norm)) := by
  intro C_mix C_norm
  let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH_open : IsOpen H := (halfBallOpen m r).isOpen
  have hH_maps : MapsTo c.Φ H Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  have hPhi_cd : ContDiffOn ℝ 4 c.Φ H :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun y hy ↦
      ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hcomp_cd : ContDiffOn ℝ 4 ((u - φ) ∘ c.Φ) H := (hu.sub hφ).comp hPhi_cd hH_maps
  have hdiff4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u - φ) x‖ ≤ Mu4 + Mφ :=
    fun k hk x hx ↦ by
      rw [iteratedFDeriv_sub_apply
        ((hu.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))
        ((hφ.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))]
      exact (norm_sub_le _ _).trans (add_le_add (hu4_bnd k hk x hx) (hφ_bnd k hk x hx))
  have htan_e : ∀ p q : Fin (m + 1), p ≠ 0 → q ≠ 0 →
      eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s (volume.restrict H) ≤ ENNReal.ofReal C_unif :=
    fun p q hp hq ↦
      eLpNorm_comp_two_le_of_lpNorm hΩ_open c hr_pos hr_lt (add_nonneg hMu4 hMφ) hCunif
        hΦ2 hΦ3 hΦ4 (hu.sub hφ) hdiff4 p q (htan_u p q hp hq)
  have hPhi_c : ContinuousOn c.Φ H :=
    c.contDiffOn_Φ.continuousOn.mono
      fun y hy ↦ ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hDPhi_c : ContinuousOn (fderiv ℝ c.Φ) H :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      fun y hy ↦ ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hH_sub : H ⊆ halfBall 0 0 c.R := fun y hy ↦
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1,
      (mem_halfBallOpen.1 hy).2⟩
  have hrhs_meas : ∀ p q : Fin (m + 1),
      AEStronglyMeasurable (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q)
        (volume.restrict H) :=
    fun p q ↦ (continuousOn_tangentialTwiceFullRhs hΩ_open c hH_sub hPhi_c hDPhi_c hu hφ hg
      hg_pos hlam hLam hH_ell p q).aestronglyMeasurable hH_open.measurableSet
  have hmix_e : ∀ p : Fin (m + 1), p ≠ 0 →
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s (volume.restrict H) ≤
        ENNReal.ofReal C_mix := fun p hp ↦ by
    refine eLpNorm_normal_diag_le_of_pde_eq hΩ_open c hr_pos hr_lt (hu.of_le (by norm_num))
      hlam hLam hH_ell hcomp_cd hFunif hCunif (hrhs_meas p 0) (hRhs_u p 0) p 0 ?_ ?_
    · intro y hy
      exact tangential_mongeAmpere_twice_full_identity hΩ_open c hu hφ hg hg_pos hdet
        (hH_sub hy) p 0
    · intro i j hij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h ↦ hij ⟨hi, h⟩
        have heq_f : ∀ᵐ y ∂volume.restrict H,
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single j 1)) z
              (EuclideanSpace.single p 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single 0 1) := by
          refine (ae_restrict_mem hH_open.measurableSet).mono fun y hy ↦ ?_
          rw [sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy p 0 i j,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy p j i 0]
        rw [eLpNorm_congr_ae heq_f]
        exact eLpNorm_eval_sndPartial_le_of_norm hH_open hcomp_cd j p i 0 (htan_e j p hj hp)
      · have heq_f : ∀ᵐ y ∂volume.restrict H,
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
              (EuclideanSpace.single p 1))) y (EuclideanSpace.single j 1)
              (EuclideanSpace.single 0 1) := by
          refine (ae_restrict_mem hH_open.measurableSet).mono fun y hy ↦ ?_
          rw [sndFDeriv_snd_partial_swap01 hH_open hcomp_cd hy p 0 i j,
            sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy p 0 j i,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy p i j 0]
        rw [eLpNorm_congr_ae heq_f]
        exact eLpNorm_eval_sndPartial_le_of_norm hH_open hcomp_cd i p j 0 (htan_e i p hi hp)
  have hC_mix_nn : 0 ≤ C_mix := by
    have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
    dsimp only [C_mix]
    exact mul_nonneg (mul_nonneg hLam_pos.le (sq_nonneg _))
      (add_nonneg hFunif (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
        (div_nonneg (sq_nonneg _) hlam.le)) hCunif))
  have hnorm_e :
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s (volume.restrict H) ≤
        ENNReal.ofReal C_norm := by
    refine eLpNorm_normal_diag_le_of_pde_eq hΩ_open c hr_pos hr_lt (hu.of_le (by norm_num))
      hlam hLam hH_ell hcomp_cd hFunif (le_trans hCunif (le_max_left _ _))
      (hrhs_meas 0 0) (hRhs_u 0 0) 0 0 ?_ ?_
    · intro y hy
      exact tangential_mongeAmpere_twice_full_identity hΩ_open c hu hφ hg hg_pos hdet
        (hH_sub hy) 0 0
    · intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact absurd ⟨hi, hj⟩ hij
      · have heq_f : ∀ᵐ y ∂volume.restrict H,
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single j 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 1) := by
          refine (ae_restrict_mem hH_open.measurableSet).mono fun y hy ↦ ?_
          rw [hi, sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy 0 0 0 j,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy 0 j 0 0]
        rw [eLpNorm_congr_ae heq_f]
        exact (hmix_e j hj).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      · have heq_f : ∀ᵐ y ∂volume.restrict H,
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 1) := by
          refine (ae_restrict_mem hH_open.measurableSet).mono fun y hy ↦ ?_
          rw [hj, sndFDeriv_snd_partial_swap01 hH_open hcomp_cd hy 0 0 i 0,
            sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy 0 0 0 i,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy 0 i 0 0]
        rw [eLpNorm_congr_ae heq_f]
        exact (hmix_e i hi).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      · have heq_f : ∀ᵐ y ∂volume.restrict H,
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
              (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
              fderiv ℝ ((u - φ) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
              (EuclideanSpace.single j 1))) y (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 1) := by
          refine (ae_restrict_mem hH_open.measurableSet).mono fun y hy ↦ ?_
          rw [sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy 0 0 i j,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy 0 j i 0,
            sndFDeriv_snd_partial_swap01 hH_open hcomp_cd hy j 0 i 0,
            sndFDeriv_snd_partial_swap12 hH_open hcomp_cd hy j 0 0 i,
            sndFDeriv_snd_partial_swap23 hH_open hcomp_cd hy j i 0 0]
        rw [eLpNorm_congr_ae heq_f]
        exact (eLpNorm_eval_sndPartial_le_of_norm hH_open hcomp_cd i j 0 0
          (htan_e i j hi hj)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hC_norm_nn : 0 ≤ C_norm := by
    have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
    dsimp only [C_norm]
    exact mul_nonneg (mul_nonneg hLam_pos.le (sq_nonneg _))
      (add_nonneg hFunif (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
        (div_nonneg (sq_nonneg _) hlam.le)) (le_trans hCunif (le_max_left _ _))))
  exact eLpNorm_full_flat_le_of_parts hr_pos hcomp_cd hCunif hC_mix_nn hC_norm_nn
    htan_e hmix_e hnorm_e

private lemma flat_chart_diff_w4s_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {r C2Φ C3Φ C4Φ lam_H Lam_H Mu4 Mφ F_diff C_flat_unif C_diff : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu4 : 0 ≤ Mu4) (_hMφ : 0 ≤ Mφ) (hFdiff : 0 ≤ F_diff)
    (hCflat : 0 ≤ C_flat_unif) (hCdiff : 0 ≤ C_diff)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    (_hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ)
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {δu δg0 δg1 δKg : ℝ}
    (hδu : 0 ≤ δu) (hδg0 : 0 ≤ δg0) (hδg1 : 0 ≤ δg1) (hδKg : 0 ≤ δKg)
    (hu₁ : ContDiffOn ℝ 4 u₁ Ω) (hu₂ : ContDiffOn ℝ 4 u₂ Ω)
    (hg₁ : ContDiffOn ℝ 2 g₁ Ω) (hg₂ : ContDiffOn ℝ 2 g₂ Ω)
    (hu₁4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₁ x‖ ≤ Mu4)
    (hu₂4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u₂ x‖ ≤ Mu4)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdu : ∀ k ≤ 3, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu)
    (hg₁_pos : ∀ x ∈ Ω, 0 < g₁ x) (hg₂_pos : ∀ x ∈ Ω, 0 < g₂ x)
    (hdet₁ : ∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x)
    (hdet₂ : ∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x)
    (hu₂_flat : eLpNorm (iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ)) s
      (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal C_flat_unif)
    (hRhs_d : ∀ p q : Fin (m + 1),
      eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
        tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) s
        (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal (F_diff * (δu + δg0 + δg1 + δKg)))
    (htan_d : ∀ p q : Fin (m + 1), p ≠ 0 → q ≠ 0 →
      lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ (fun y ↦ u₁ (c.Φ y) - u₂ (c.Φ y)) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s
        (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        C_diff * (δu + δg0 + δg1 + δKg)) :
    let C_inv_diff : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2
    let F_tot_d : ℝ := F_diff + ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_unif
    let C_mix : ℝ := (Lam_H * c.L ^ 2) *
      (F_tot_d + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * C_diff)
    let C_norm : ℝ := (Lam_H * c.L ^ 2) *
      (F_tot_d + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * max C_diff C_mix)
    eLpNorm (iteratedFDeriv ℝ 4 ((u₁ - u₂) ∘ c.Φ)) s
        (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) ^ 4 *
        (((m + 1 : ℕ) : ℝ) ^ 2 * C_diff + ((m + 1 : ℕ) : ℝ) * C_mix + C_norm)) *
        (δu + δg0 + δg1 + δKg)) := by
  intro C_inv_diff F_tot_d C_mix C_norm
  let H₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hr2_lt : r / 2 < c.R := by linarith
  have hH₂_open : IsOpen H₂ := (halfBallOpen m (r / 2)).isOpen
  have hH₂_meas : MeasurableSet H₂ := hH₂_open.measurableSet
  have hH₂_maps : MapsTo c.Φ H₂ Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hr2_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  have hH₂_sub : H₂ ⊆ halfBall 0 0 c.R := fun y hy ↦
    mem_halfBall.2 ⟨ball_subset_ball hr2_lt.le (mem_halfBallOpen.1 hy).1,
      (mem_halfBallOpen.1 hy).2⟩
  have hPhi_cd : ContDiffOn ℝ 4 c.Φ H₂ :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun y hy ↦
      ball_subset_ball hr2_lt.le (mem_halfBallOpen.1 hy).1
  have hPhi_c : ContinuousOn c.Φ H₂ :=
    c.contDiffOn_Φ.continuousOn.mono
      fun y hy ↦ ball_subset_ball hr2_lt.le (mem_halfBallOpen.1 hy).1
  have hDPhi_c : ContinuousOn (fderiv ℝ c.Φ) H₂ :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      fun y hy ↦ ball_subset_ball hr2_lt.le (mem_halfBallOpen.1 hy).1
  have hcomp_cd : ContDiffOn ℝ 4 ((u₁ - u₂) ∘ c.Φ) H₂ :=
    (hu₁.sub hu₂).comp hPhi_cd hH₂_maps
  have hdiff4 : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u₁ - u₂) x‖ ≤ 2 * Mu4 :=
    fun k hk x hx ↦ by
      rw [iteratedFDeriv_sub_apply
        ((hu₁.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))
        ((hu₂.of_le (Nat.cast_le.2 hk)).contDiffAt (hΩ_open.mem_nhds hx))]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hu₁4 k hk x hx) (hu₂4 k hk x hx)).trans_eq (by ring))
  have hδsum_nn : 0 ≤ δu + δg0 + δg1 + δKg := by linarith
  have htan_e : ∀ p q : Fin (m + 1), p ≠ 0 → q ≠ 0 →
      eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) s (volume.restrict H₂) ≤
        ENNReal.ofReal (C_diff * (δu + δg0 + δg1 + δKg)) :=
    fun p q hp hq ↦
      eLpNorm_comp_two_le_of_lpNorm hΩ_open c hr2_pos hr2_lt (by positivity)
        (mul_nonneg hCdiff hδsum_nn) hΦ2 hΦ3 hΦ4 (hu₁.sub hu₂) hdiff4 p q
        (htan_d p q hp hq)
  have hdiff2 :
      ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δu :=
    fun x hx ↦ hdu 2 (by norm_num) x hx
  have hcomp2_cd : ContDiffOn ℝ 4 ((u₂ - φ) ∘ c.Φ) H₂ :=
    (hu₂.sub hφ).comp hPhi_cd hH₂_maps
  have hcomp2_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ))
      (volume.restrict H₂) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hcomp2_cd hH₂_open (by simp)).aestronglyMeasurable
      hH₂_meas
  let extra : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun p q y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j -
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j) *
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
          fderiv ℝ ((u₂ - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1))) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let f_diff : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun p q y ↦ (tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
      tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) + extra p q y
  have hextra_meas : ∀ p q : Fin (m + 1),
      AEStronglyMeasurable (extra p q) (volume.restrict H₂) := fun p q ↦ by
    have hz2_cont : ∀ i j : Fin (m + 1), ContinuousOn (fun y ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
          fderiv ℝ ((u₂ - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1))) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) H₂ := fun i j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))).continuous.comp_continuousOn
        (((sndPartial_contDiffOn hH₂_open hcomp2_cd p q).fderiv_of_isOpen (m := 1) hH₂_open
          (by norm_num)).continuousOn_fderiv_of_isOpen hH₂_open le_rfl)
    have hcont : ContinuousOn (extra p q) H₂ :=
      continuousOn_sum_finset Finset.univ fun i _ ↦
        continuousOn_sum_finset Finset.univ fun j _ ↦
          (((continuousOn_chartHessian_inv hΩ_open c (hu₂.of_le (by norm_num)) hlam hLam
                hH₂ i j |>.mono hH₂_sub).sub
            (continuousOn_chartHessian_inv hΩ_open c (hu₁.of_le (by norm_num)) hlam hLam
                hH₁ i j |>.mono hH₂_sub))).mul (hz2_cont i j)
    exact hcont.aestronglyMeasurable hH₂_meas
  have hf_meas : ∀ p q : Fin (m + 1),
      AEStronglyMeasurable (f_diff p q) (volume.restrict H₂) := fun p q ↦ by
    have hrhs1 := continuousOn_tangentialTwiceFullRhs hΩ_open c hH₂_sub hPhi_c hDPhi_c hu₁ hφ
      hg₁ hg₁_pos hlam hLam hH₁ p q
    have hrhs2 := continuousOn_tangentialTwiceFullRhs hΩ_open c hH₂_sub hPhi_c hDPhi_c hu₂ hφ
      hg₂ hg₂_pos hlam hLam hH₂ p q
    exact ((hrhs1.sub hrhs2).aestronglyMeasurable hH₂_meas).add (hextra_meas p q)
  have hf_le : ∀ p q : Fin (m + 1),
      eLpNorm (f_diff p q) s (volume.restrict H₂) ≤
        ENNReal.ofReal (F_tot_d * (δu + δg0 + δg1 + δKg)) := fun p q ↦ by
    have hcoeff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu := by positivity
    have hextra_ae : ∀ᵐ y ∂volume.restrict H₂, ‖extra p q y‖ ≤
        (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
          ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖ :=
      (ae_restrict_mem hH₂_meas).mono fun y hy ↦ by
        rw [Real.norm_eq_abs]
        calc |extra p q y|
            ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                |(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j -
                  (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j| *
                |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                  fderiv ℝ ((u₂ - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
                  (EuclideanSpace.single q 1))) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
                rw [abs_mul]
          _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
                (C_inv_diff * δu) * ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖ :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                have hinv_d := chartHessian_inv_sub_entry_le hΩ_open c (hu₁.of_le (by norm_num))
                  (hu₂.of_le (by norm_num)) hlam hLam hδu hH₁ hH₂ hdiff2 (hH₂_sub hy) i j
                have h4_le := abs_snd_partial_two_comp_le c (hu₂.sub hφ) (hH₂_sub hy) p q i j
                exact mul_le_mul hinv_d h4_le (abs_nonneg _) (by positivity)
          _ = (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
                ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hextra_e : eLpNorm (extra p q) s (volume.restrict H₂) ≤
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_unif * δu) := by
      have hsm : (fun y ↦ (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
            ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖) =
          (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) •
            fun y ↦ ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖ := by
        ext y; simp [smul_eq_mul]
      calc eLpNorm (extra p q) s (volume.restrict H₂)
          ≤ eLpNorm (fun y ↦ (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
              ‖iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ) y‖) s (volume.restrict H₂) :=
            eLpNorm_mono_ae (hextra_meas p q)
              (hextra_ae.mono fun y hy ↦ hy.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
              eLpNorm (iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ)) s (volume.restrict H₂) := by
            rw [hsm, eLpNorm_const_smul, Real.eNorm_of_nonneg hcoeff_nn,
              eLpNorm_norm _ hcomp2_meas]
        _ ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * δu) *
              ENNReal.ofReal C_flat_unif := mul_le_mul_of_nonneg_left hu₂_flat zero_le
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_unif * δu) := by
            rw [← ENNReal.ofReal_mul hcoeff_nn]; congr 1; ring
    refine (eLpNorm_add_le Fact.out).trans ((add_le_add (hRhs_d p q) hextra_e).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hFdiff hδsum_nn) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_u : ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_unif * δu ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_unif * (δu + δg0 + δg1 + δKg) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp only [F_tot_d]; linarith
  have hpde : ∀ p q : Fin (m + 1), ∀ y ∈ H₂,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
            fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f_diff p q y := by
    intro p q y hy
    let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
      (EuclideanSpace.single q 1)
    let z₁pq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ ((u₁ - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
    let z₂pq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ ((u₂ - φ) ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
    have h1 := tangential_mongeAmpere_twice_full_identity hΩ_open c hu₁ hφ hg₁ hg₁_pos
      hdet₁ (hH₂_sub hy) p q
    have h2 := tangential_mongeAmpere_twice_full_identity hΩ_open c hu₂ hφ hg₂ hg₂_pos
      hdet₂ (hH₂_sub hy) p q
    have hf1 : ContDiffOn ℝ 4 ((u₁ - φ) ∘ c.Φ) H₂ :=
      (hu₁.sub hφ).comp hPhi_cd hH₂_maps
    have hf2 : ContDiffOn ℝ 4 ((u₂ - φ) ∘ c.Φ) H₂ :=
      (hu₂.sub hφ).comp hPhi_cd hH₂_maps
    have hfd_sub :
        fderiv ℝ (fderiv ℝ zpq) y =
          fderiv ℝ (fderiv ℝ z₁pq) y - fderiv ℝ (fderiv ℝ z₂pq) y :=
      sndFDeriv_snd_partial_sub_on_open hH₂_open hf1 hf2
        (fun x _ ↦ by simp only [Function.comp_apply, Pi.sub_apply]; ring) p q hy
    have hderiv_eq : ∀ i j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          fderiv ℝ (fderiv ℝ z₁pq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ z₂pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      fun i j ↦ by
        rw [hfd_sub, sub_apply, sub_apply]
    change ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ zpq) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f_diff p q y
    simp_rw [hderiv_eq, mul_sub, Finset.sum_sub_distrib]
    dsimp only at h1 h2
    have hid_sum :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₁pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₂pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₁pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₂pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        extra p q y := by
      dsimp only [extra, z₂pq]
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    have h1' :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₁pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q := h1
    have h2' :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j *
            fderiv ℝ (fderiv ℝ z₂pq) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q := h2
    rw [hid_sum, h1', h2']
  have hFtot_nn : 0 ≤ F_tot_d := by dsimp only [F_tot_d]; positivity
  have hmix_e : ∀ p : Fin (m + 1), p ≠ 0 →
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s (volume.restrict H₂) ≤
        ENNReal.ofReal (C_mix * (δu + δg0 + δg1 + δKg)) := fun p hp ↦ by
    have hle := eLpNorm_normal_diag_le_of_pde_eq hΩ_open c hr2_pos hr2_lt
      (hu₁.of_le (by norm_num)) hlam hLam hH₁ hcomp_cd (mul_nonneg hFtot_nn hδsum_nn)
      (mul_nonneg hCdiff hδsum_nn) (hf_meas p 0) (hf_le p 0) p 0 (hpde p 0)
      (fun i j hij ↦ by
        by_cases hi : i = 0
        · have hj : j ≠ 0 := fun h ↦ hij ⟨hi, h⟩
          have heq_f : ∀ᵐ y ∂volume.restrict H₂,
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single j 1)) z
                (EuclideanSpace.single p 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single 0 1) := by
            refine (ae_restrict_mem hH₂_meas).mono fun y hy ↦ ?_
            rw [sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy p 0 i j,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy p j i 0]
          rw [eLpNorm_congr_ae heq_f]
          exact eLpNorm_eval_sndPartial_le_of_norm hH₂_open hcomp_cd j p i 0 (htan_e j p hj hp)
        · have heq_f : ∀ᵐ y ∂volume.restrict H₂,
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single p 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
                (EuclideanSpace.single p 1))) y (EuclideanSpace.single j 1)
                (EuclideanSpace.single 0 1) := by
            refine (ae_restrict_mem hH₂_meas).mono fun y hy ↦ ?_
            rw [sndFDeriv_snd_partial_swap01 hH₂_open hcomp_cd hy p 0 i j,
              sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy p 0 j i,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy p i j 0]
          rw [eLpNorm_congr_ae heq_f]
          exact eLpNorm_eval_sndPartial_le_of_norm hH₂_open hcomp_cd i p j 0 (htan_e i p hi hp))
    refine hle.trans_eq ?_
    congr 1; dsimp only [C_mix]; ring
  have hCmix_nn : 0 ≤ C_mix := by
    have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
    dsimp only [C_mix]
    exact mul_nonneg (mul_nonneg hLam_pos.le (sq_nonneg _))
      (add_nonneg hFtot_nn (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
        (div_nonneg (sq_nonneg _) hlam.le)) hCdiff))
  have hnorm_e :
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
        fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s (volume.restrict H₂) ≤
        ENNReal.ofReal (C_norm * (δu + δg0 + δg1 + δKg)) := by
    have hle := eLpNorm_normal_diag_le_of_pde_eq hΩ_open c hr2_pos hr2_lt
      (hu₁.of_le (by norm_num)) hlam hLam hH₁ hcomp_cd (mul_nonneg hFtot_nn hδsum_nn)
      (mul_nonneg (le_trans hCdiff (le_max_left _ _)) hδsum_nn) (hf_meas 0 0) (hf_le 0 0) 0 0
      (hpde 0 0) (fun i j hij ↦ by
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · exact absurd ⟨hi, hj⟩ hij
        · have heq_f : ∀ᵐ y ∂volume.restrict H₂,
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single j 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single 0 1)
                (EuclideanSpace.single 0 1) := by
            refine (ae_restrict_mem hH₂_meas).mono fun y hy ↦ ?_
            rw [hi, sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy 0 0 0 j,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy 0 j 0 0]
          rw [eLpNorm_congr_ae heq_f]
          exact (hmix_e j hj).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hδsum_nn))
        · have heq_f : ∀ᵐ y ∂volume.restrict H₂,
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single 0 1)
                (EuclideanSpace.single 0 1) := by
            refine (ae_restrict_mem hH₂_meas).mono fun y hy ↦ ?_
            rw [hj, sndFDeriv_snd_partial_swap01 hH₂_open hcomp_cd hy 0 0 i 0,
              sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy 0 0 0 i,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy 0 i 0 0]
          rw [eLpNorm_congr_ae heq_f]
          exact (hmix_e i hi).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hδsum_nn))
        · have heq_f : ∀ᵐ y ∂volume.restrict H₂,
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single 0 1)) z
                (EuclideanSpace.single 0 1))) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
                fderiv ℝ ((u₁ - u₂) ∘ c.Φ) w (EuclideanSpace.single i 1)) z
                (EuclideanSpace.single j 1))) y (EuclideanSpace.single 0 1)
                (EuclideanSpace.single 0 1) := by
            refine (ae_restrict_mem hH₂_meas).mono fun y hy ↦ ?_
            rw [sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy 0 0 i j,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy 0 j i 0,
              sndFDeriv_snd_partial_swap01 hH₂_open hcomp_cd hy j 0 i 0,
              sndFDeriv_snd_partial_swap12 hH₂_open hcomp_cd hy j 0 0 i,
              sndFDeriv_snd_partial_swap23 hH₂_open hcomp_cd hy j i 0 0]
          rw [eLpNorm_congr_ae heq_f]
          exact (eLpNorm_eval_sndPartial_le_of_norm hH₂_open hcomp_cd i j 0 0
            (htan_e i j hi hj)).trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hδsum_nn)))
    refine hle.trans_eq ?_
    congr 1; dsimp only [C_norm]; ring
  have hCnorm_nn : 0 ≤ C_norm := by
    have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
    dsimp only [C_norm]
    exact mul_nonneg (mul_nonneg hLam_pos.le (sq_nonneg _))
      (add_nonneg hFtot_nn (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
        (div_nonneg (sq_nonneg _) hlam.le)) (le_trans hCdiff (le_max_left _ _))))
  refine (eLpNorm_full_flat_le_of_parts hr2_pos hcomp_cd (mul_nonneg hCdiff hδsum_nn)
    (mul_nonneg hCmix_nn hδsum_nn) (mul_nonneg hCnorm_nn hδsum_nn)
    htan_e hmix_e hnorm_e).trans_eq ?_
  congr 1; ring

end FlatChartFull

section PushforwardAndBoundary

private lemma exists_psi_c4_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {ρ : ℝ} (hρ_lt : ρ < c.R) :
    ∃ BΨ : ℝ, 1 ≤ BΨ ∧ ∀ j, 1 ≤ j → j ≤ 4 →
      ∀ x ∈ c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ‖iteratedFDeriv ℝ j c.Ψ x‖ ≤ BΨ := by
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ ⊆ ball 0 c.R :=
    closedBall_subset_ball hρ_lt
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 ρ).image_of_continuousOn
    (c.contDiffOn_Φ.continuousOn.mono hcb_sub)
  have hK_V : K ⊆ c.V := by
    rintro x ⟨y, hy, rfl⟩
    exact c.mapsTo_Φ (hcb_sub hy)
  have hc1 : ContinuousOn (iteratedFDeriv ℝ 1 c.Ψ) c.V :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Ψ c.isOpen_V (by norm_num)
  have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 c.Ψ) c.V :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Ψ c.isOpen_V (by norm_num)
  have hc3 : ContinuousOn (iteratedFDeriv ℝ 3 c.Ψ) c.V :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Ψ c.isOpen_V (by norm_num)
  have hc4 : ContinuousOn (iteratedFDeriv ℝ 4 c.Ψ) c.V :=
    ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_Ψ c.isOpen_V (by norm_num)
  obtain ⟨C1, hC1⟩ := hK_cpt.exists_bound_of_continuousOn (hc1.mono hK_V)
  obtain ⟨C2, hC2⟩ := hK_cpt.exists_bound_of_continuousOn (hc2.mono hK_V)
  obtain ⟨C3, hC3⟩ := hK_cpt.exists_bound_of_continuousOn (hc3.mono hK_V)
  obtain ⟨C4, hC4⟩ := hK_cpt.exists_bound_of_continuousOn (hc4.mono hK_V)
  let BΨ : ℝ := max 1 (max C1 (max C2 (max C3 C4)))
  refine ⟨BΨ, le_max_left _ _, fun j hj1 hj4 x hx ↦ ?_⟩
  interval_cases j
  · exact (hC1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 x hx).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hC3 x hx).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hC4 x hx).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _))

private lemma iteratedFDeriv_chart_le_max {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m N Ω x₀) {ρ C2Φ C3Φ C4Φ : ℝ}
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ) :
    ∀ j, 2 ≤ j → j ≤ 4 →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ max C2Φ (max C3Φ C4Φ) := by
  intro j hj2 hj4 y hy
  interval_cases j
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ2 y hy).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ3 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 3) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ4 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma eLpNorm_comp_Psi_four_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {ρ BΨ C2Φ C3Φ C4Φ Mv3 C_flat : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < c.R) (hBΨ : 1 ≤ BΨ)
    (hMv3 : 0 ≤ Mv3) (hCflat : 0 ≤ C_flat)
    (hΨ_bnd : ∀ j, 1 ≤ j → j ≤ 4 →
      ∀ x ∈ c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ‖iteratedFDeriv ℝ j c.Ψ x‖ ≤ BΨ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv : ContDiffOn ℝ 4 v Ω)
    (hv3 : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k v x‖ ≤ Mv3)
    (hflat : eLpNorm (iteratedFDeriv ℝ 4 (v ∘ c.Φ)) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal C_flat) :
    let BΦ := max c.L (max C2Φ (max C3Φ C4Φ))
    let JΨ := ((ENNReal.ofReal c.c₁)⁻¹ ^ (1 / s).toReal).toReal
    let V_U :=
      (volume (c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) ^ s.toReal⁻¹).toReal
    eLpNorm (iteratedFDeriv ℝ 4 v) s
        (volume.restrict (c.Φ '' (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))))) ≤
      ENNReal.ofReal (BΨ ^ 4 * (ordPartCardMax 4 : ℝ) *
        (JΨ * C_flat + BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * Mv3 * V_U)) := by
  intro BΦ JΨ V_U
  have _ := hρ_pos
  have _ := hs_top
  let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := c.Φ '' H
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ
  have hU_open : IsOpen U := Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ_open c hρ_lt.le
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_Ω : U ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact (c.mem_Ω_iff y (ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1)).2
      (mem_halfBallOpen.1 hy).2
  have hU_K : U ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, ball_subset_closedBall (mem_halfBallOpen.1 hy).1, rfl⟩
  have hK_V : K ⊆ c.V := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.mapsTo_Φ (closedBall_subset_ball hρ_lt hy)
  have hU_V : U ⊆ c.V := hU_K.trans hK_V
  have hPsi_img : c.Ψ '' U = H := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [c.leftInvOn (ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hw).1)]
    · intro hy
      exact ⟨c.Φ y, ⟨y, hy, rfl⟩,
        c.leftInvOn (ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1)⟩
  have hH_open : IsOpen H := (halfBallOpen m ρ).isOpen
  have hPhi_cd : ContDiffOn ℝ 4 c.Φ H :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun y hy ↦
      ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1
  have hH_maps : MapsTo c.Φ H Ω := fun y hy ↦ hU_Ω ⟨y, hy, rfl⟩
  have hcomp_cd : ContDiffOn ℝ 4 (v ∘ c.Φ) H := hv.comp hPhi_cd hH_maps
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hBΦ_ge1 : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hv_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 v) (volume.restrict U) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hv hΩ_open (by simp)).mono
      hU_Ω).aestronglyMeasurable hU_meas
  let M_low : ℝ := BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * Mv3
  have hM_low_nn : 0 ≤ M_low := by
    have hBΦ_nn : 0 ≤ BΦ := le_trans zero_le_one hBΦ_ge1
    exact mul_nonneg (mul_nonneg (pow_nonneg hBΦ_nn 4) (Nat.cast_nonneg _)) hMv3
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    BΨ ^ 4 * (ordPartCardMax 4 : ℝ) * (‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖ + M_low)
  have hpt : ∀ᵐ x ∂volume.restrict U, ‖iteratedFDeriv ℝ 4 v x‖ ≤ ‖B x‖ := by
    refine (ae_restrict_mem hU_meas).mono fun x hxU ↦ ?_
    obtain ⟨y, hyH, rfl⟩ := hxU
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
      ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hyH).1
    have hPsi_x : c.Ψ (c.Φ y) = y := c.leftInvOn hy_ball
    have hev_v : ((v ∘ c.Φ) ∘ c.Ψ) =ᶠ[𝓝 (c.Φ y)] v := by
      filter_upwards [hU_open.mem_nhds ⟨y, hyH, rfl⟩] with z hzU
      exact congrArg v (c.rightInvOn (hU_V hzU))
    have heq_fd : iteratedFDeriv ℝ 4 v (c.Φ y) =
        iteratedFDeriv ℝ 4 ((v ∘ c.Φ) ∘ c.Ψ) (c.Φ y) :=
      (hev_v.iteratedFDeriv ℝ 4).self_of_nhds.symm
    have hcomp_at : ContDiffAt ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y)) := by
      rw [hPsi_x]; exact hcomp_cd.contDiffAt (hH_open.mem_nhds hyH)
    have hPsi_at : ContDiffAt ℝ 4 c.Ψ (c.Φ y) :=
      (c.contDiffOn_Ψ.of_le (by norm_num)).contDiffAt
        (c.isOpen_V.mem_nhds (hU_V ⟨y, hyH, rfl⟩))
    have hB_cond :
        ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j c.Ψ (c.Φ y)‖ ≤ BΨ :=
      fun j hj1 hj4 ↦ hΨ_bnd j hj1 hj4 (c.Φ y) (hU_K ⟨y, hyH, rfl⟩)
    have hsum := hcomp_at.norm_iteratedFDeriv_comp_le_sum hPsi_at hB_cond
    rw [max_eq_right hBΨ] at hsum
    have hterm : ∀ p : OrderedFinpartition 4,
        ‖iteratedFDeriv ℝ p.length (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ ≤
          ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ + M_low := fun p ↦ by
      by_cases hp4 : p.length = 4
      · rw [hp4]; exact le_add_of_nonneg_right hM_low_nn
      · have hp3 : p.length ≤ 3 := Nat.lt_succ_iff.1 (lt_of_le_of_ne p.length_le hp4)
        have hy_hb : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 ρ :=
          mem_halfBall.2 (mem_halfBallOpen.1 hyH)
        have hlow := norm_iteratedFDeriv_comp_chart_le_const hΩ_open c hρ_lt Mv3
          (k := p.length) (hkN := by exact_mod_cast (hp3.trans (by norm_num) : p.length ≤ 5))
          (fun j hj2 hjk ↦ iteratedFDeriv_chart_le_max c hΦ2 hΦ3 hΦ4 j hj2
            (hjk.trans (hp3.trans (by norm_num))))
          (hv.of_le (by exact_mod_cast (hp3.trans (by norm_num))))
          (fun j hj z hz ↦ hv3 j (hj.trans hp3) z hz) hy_hb
        have hcard : Fintype.card (OrderedFinpartition p.length) ≤ ordPartCardMax 4 :=
          ordPartCard_le_max (hp3.trans (by norm_num))
        have hpow : BΦ ^ p.length ≤ BΦ ^ 4 :=
          pow_le_pow_right₀ hBΦ_ge1 (hp3.trans (by norm_num))
        have hBΦ_nn : 0 ≤ BΦ := le_trans zero_le_one hBΦ_ge1
        have hle_M : BΦ ^ p.length * (Fintype.card (OrderedFinpartition p.length) : ℝ) * Mv3 ≤
            M_low := by
          dsimp only [M_low]; gcongr
        rw [hPsi_x]
        exact (hlow.trans hle_M).trans (le_add_of_nonneg_left (norm_nonneg _))
    have hsum_le : ∑ p : OrderedFinpartition 4,
          ‖iteratedFDeriv ℝ p.length (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ ≤
        (ordPartCardMax 4 : ℝ) *
          (‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ + M_low) := by
      calc ∑ p : OrderedFinpartition 4,
              ‖iteratedFDeriv ℝ p.length (v ∘ c.Φ) (c.Ψ (c.Φ y))‖
          ≤ ∑ _p : OrderedFinpartition 4,
              (‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ + M_low) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (Fintype.card (OrderedFinpartition 4) : ℝ) *
              (‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ + M_low) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (ordPartCardMax 4 : ℝ) *
              (‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ (c.Φ y))‖ + M_low) := by
            have hcard4 : Fintype.card (OrderedFinpartition 4) ≤ ordPartCardMax 4 :=
              ordPartCard_le_max (le_rfl : 4 ≤ 4)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard4)
              (add_nonneg (norm_nonneg _) hM_low_nn)
    have hB_nn : 0 ≤ B (c.Φ y) := by
      dsimp only [B]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) 4) (Nat.cast_nonneg _))
        (add_nonneg (norm_nonneg _) hM_low_nn)
    rw [Real.norm_of_nonneg hB_nn, heq_fd]
    exact hsum.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
  have hPsi_diff : DifferentiableOn ℝ c.Ψ c.V :=
    c.contDiffOn_Ψ.differentiableOn (by norm_num)
  have hcomp_e : eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖) s
      (volume.restrict U) ≤ ENNReal.ofReal (JΨ * C_flat) := by
    have hcomp_meas : AEStronglyMeasurable (fun x ↦ iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x))
        (volume.restrict U) := by
      have hPsi_c : ContinuousOn c.Ψ U := c.contDiffOn_Ψ.continuousOn.mono hU_V
      have hmaps_U : MapsTo c.Ψ U H := fun x hx ↦ by
        rw [← hPsi_img]; exact mem_image_of_mem c.Ψ hx
      have hd_c : ContinuousOn (iteratedFDeriv ℝ 4 (v ∘ c.Φ)) H :=
        ContinuousOn.continuousOn_iteratedFDeriv hcomp_cd hH_open (by simp)
      exact (hd_c.comp hPsi_c hmaps_U).aestronglyMeasurable hU_meas
    have hjac := eLpNorm_comp_restrict_le (μ := volume) (p := s) c.isOpen_V hPsi_diff
      (c.rightInvOn.injOn.mono hU_V) hU_V hU_meas c.c₁_pos
      (fun x hx ↦ c.abs_det_fderiv_Ψ_ge x (hU_V hx)) (iteratedFDeriv ℝ 4 (v ∘ c.Φ))
    rw [hPsi_img] at hjac
    have hJΨ_ne : (ENNReal.ofReal c.c₁)⁻¹ ^ (1 / s).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 c.c₁_pos).ne')
    have hnorm_eq : eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖) s
          (volume.restrict U) =
        eLpNorm (fun x ↦ iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)) s (volume.restrict U) :=
      eLpNorm_norm _ hcomp_meas
    rw [hnorm_eq]
    calc eLpNorm (fun x ↦ iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)) s (volume.restrict U)
        ≤ (ENNReal.ofReal c.c₁)⁻¹ ^ (1 / s).toReal *
            eLpNorm (iteratedFDeriv ℝ 4 (v ∘ c.Φ)) s (volume.restrict H) := hjac
      _ ≤ ENNReal.ofReal JΨ * ENNReal.ofReal C_flat := by
          rw [ENNReal.ofReal_toReal hJΨ_ne]
          exact mul_le_mul_of_nonneg_left hflat zero_le
      _ = ENNReal.ofReal (JΨ * C_flat) := (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
  have hconst_e :
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ M_low) s (volume.restrict U) ≤
        ENNReal.ofReal (M_low * V_U) := by
    have hV_ne : volume K ^ s.toReal⁻¹ ≠ ⊤ := by
      have hK_cpt : IsCompact K := (isCompact_closedBall 0 ρ).image_of_continuousOn
        (c.contDiffOn_Φ.continuousOn.mono (closedBall_subset_ball hρ_lt))
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_cpt.measure_lt_top.ne
    calc eLpNorm (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ M_low) s (volume.restrict U)
        ≤ (volume.restrict U) univ ^ s.toReal⁻¹ * ENNReal.ofReal M_low :=
          eLpNorm_le_of_ae_bound (p := s) aestronglyMeasurable_const
            (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg hM_low_nn])
      _ ≤ volume K ^ s.toReal⁻¹ * ENNReal.ofReal M_low := by
          rw [Measure.restrict_apply_univ]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.rpow_le_rpow (measure_mono hU_K) (inv_nonneg.2 ENNReal.toReal_nonneg)) zero_le
      _ = ENNReal.ofReal (M_low * V_U) := by
          conv_lhs =>
            rw [mul_comm, ← ENNReal.ofReal_toReal hV_ne, ← ENNReal.ofReal_mul hM_low_nn]
  have hB_sm : B = (BΨ ^ 4 * (ordPartCardMax 4 : ℝ)) • fun x ↦
      ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖ + M_low := by
    ext x; simp [B, smul_eq_mul]
  calc eLpNorm (iteratedFDeriv ℝ 4 v) s (volume.restrict U)
      ≤ eLpNorm B s (volume.restrict U) := eLpNorm_mono_ae hv_meas hpt
    _ = ENNReal.ofReal (BΨ ^ 4 * (ordPartCardMax 4 : ℝ)) *
          eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖ + M_low) s
            (volume.restrict U) := by
        rw [hB_sm, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal (BΨ ^ 4 * (ordPartCardMax 4 : ℝ)) *
          (eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 4 (v ∘ c.Φ) (c.Ψ x)‖) s
              (volume.restrict U) +
            eLpNorm (fun _ ↦ M_low) s (volume.restrict U)) :=
        mul_le_mul_of_nonneg_left (eLpNorm_add_le Fact.out) zero_le
    _ ≤ ENNReal.ofReal (BΨ ^ 4 * (ordPartCardMax 4 : ℝ)) *
          (ENNReal.ofReal (JΨ * C_flat) + ENNReal.ofReal (M_low * V_U)) :=
        mul_le_mul_of_nonneg_left (add_le_add hcomp_e hconst_e) zero_le
    _ = ENNReal.ofReal (BΨ ^ 4 * (ordPartCardMax 4 : ℝ) *
          (JΨ * C_flat + BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * Mv3 * V_U)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hCflat)
            (mul_nonneg hM_low_nn ENNReal.toReal_nonneg),
          ← ENNReal.ofReal_mul (by positivity)]

private lemma eLpNorm_phi_restrict_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {s : ℝ≥0∞} {U K_cl : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_open : IsOpen U) (hU_Ω : U ⊆ Ω) (hU_K : U ⊆ K_cl)
    (hV_ne : volume K_cl ^ s.toReal⁻¹ ≠ ⊤)
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k φ x‖ ≤ Mφ) :
    eLpNorm (iteratedFDeriv ℝ 4 φ) s (volume.restrict U) ≤
      ENNReal.ofReal (Mφ * (volume K_cl ^ s.toReal⁻¹).toReal) := by
  have hphi_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 φ) (volume.restrict U) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hφ hΩ_open (by simp)).mono
      hU_Ω).aestronglyMeasurable hU_open.measurableSet
  have hae_phi : ∀ᵐ x ∂volume.restrict U, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ Mφ :=
    (ae_restrict_mem hU_open.measurableSet).mono fun x hx ↦ hφ_bnd 4 le_rfl x (hU_Ω hx)
  calc eLpNorm (iteratedFDeriv ℝ 4 φ) s (volume.restrict U)
      ≤ (volume.restrict U) univ ^ s.toReal⁻¹ * ENNReal.ofReal Mφ :=
        eLpNorm_le_of_ae_bound (p := s) hphi_meas hae_phi
    _ ≤ volume K_cl ^ s.toReal⁻¹ * ENNReal.ofReal Mφ := by
        rw [Measure.restrict_apply_univ]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (measure_mono hU_K) (inv_nonneg.2 ENNReal.toReal_nonneg)) zero_le
    _ = ENNReal.ofReal (Mφ * (volume K_cl ^ s.toReal⁻¹).toReal) := by
        conv_lhs => rw [mul_comm, ← ENNReal.ofReal_toReal hV_ne, ← ENNReal.ofReal_mul hMφ]

/-- **Boundary-chart full `W^{4,s}` (`s > n`) uniform and difference estimates.**
For any `C⁵` graph boundary chart `c` at `x₀ ∈ frontier Ω`, there exists a radius `r₀ > 0`
(`r₀ < c.R`) and constants `C_unif, C_diff ≥ 0` depending only on `(c, s, γ, lam_H, Lam_H, Mu,
K2, Mφ, c_g, Mg1, Kg)` (independent of `Mu4`!) such that on `U := (c.Φ '' ball 0 r₀) ∩ Ω`:
1. `lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict U) ≤ C_unif`, and
2. `lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict U) ≤`
   `C_diff * (δu + δg0 + δg1 + δKg)`.
-/
theorem exists_boundary_chart_w4s_bounds {m : ℕ}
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
    ∃ (r₀ C_unif C_diff : ℝ), 0 < r₀ ∧ r₀ < c.R ∧ 0 ≤ C_unif ∧ 0 ≤ C_diff ∧
      (∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
        0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω →
        ContDiffOn ℝ 2 g Ω →
        (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, c_g ≤ g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        EqOn u φ (frontier Ω) →
        lpNorm (iteratedFDeriv ℝ 4 u) s
          (volume.restrict ((c.Φ '' ball 0 r₀) ∩ Ω)) ≤ C_unif) ∧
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
          ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₁ y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤
            K2 * dist x y ^ (γ : ℝ)) →
        (∀ k ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ k u₁ x - iteratedFDeriv ℝ k u₂ x‖ ≤ δu) →
        (∀ x ∈ Ω, c_g ≤ g₁ x) → (∀ x ∈ Ω, c_g ≤ g₂ x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤
          ENNReal.ofReal δKg →
        (∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x) →
        (∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x) →
        EqOn u₁ φ (frontier Ω) → EqOn u₂ φ (frontier Ω) →
        lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s
          (volume.restrict ((c.Φ '' ball 0 r₀) ∩ Ω)) ≤
          C_diff * (δu + δg0 + δg1 + δKg)) := by
  obtain ⟨r, C_tan_u, C_tan_d, hr_pos, h2r_le, hCtu, hCtd, htan_unif, htan_diff⟩ :=
    exists_tangential_snd_deriv_lpNorm_bounds hΩ_open c hs hs_top hγ hlam hLam hMu hK2 hMφ
      hc_g hMg1 hKg hφ_cont hφ hφ_bnd
  have hr_lt : r < c.R := by linarith [c.R_pos]
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hr2_lt : r / 2 < c.R := by linarith
  obtain ⟨C2Φ, C3Φ, C4Φ, _hC2Φ, _hC3Φ, _hC4Φ, hΦ2, hΦ3, hΦ4⟩ :=
    exists_chart_c4_bounds c hr_lt
  obtain ⟨F_unif, hF_unif, hRhs_unif⟩ :=
    exists_lpNorm_tangentialTwiceFullRhs_le le_rfl hΩ_open c
      (Fact.out : 1 ≤ s) hs_top hr_pos hr_lt hlam hLam hMu hMφ hc_g hMg1 hKg hφ hφ_bnd
  obtain ⟨F_diff, hF_diff, hRhs_diff⟩ :=
    exists_lpNorm_tangentialTwiceFullRhs_sub_le le_rfl hΩ_open c
      (Fact.out : 1 ≤ s) hs_top hr2_pos hr2_lt hlam hLam hMu hMφ hc_g hMg1 hKg hφ hφ_bnd
  obtain ⟨BΨ, hBΨ, hΨ_bnd⟩ := exists_psi_c4_bound c hr2_lt
  let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
  let JΨ : ℝ := ((ENNReal.ofReal c.c₁)⁻¹ ^ (1 / s).toReal).toReal
  let K_cl : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2)
  let V_U : ℝ := (volume K_cl ^ s.toReal⁻¹).toReal
  let C_mix_u : ℝ := (Lam_H * c.L ^ 2) *
    (F_unif + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * C_tan_u)
  let C_norm_u : ℝ := (Lam_H * c.L ^ 2) *
    (F_unif + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * max C_tan_u C_mix_u)
  let C_flat_u : ℝ := ((m + 1 : ℕ) : ℝ) ^ 4 *
    (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan_u + ((m + 1 : ℕ) : ℝ) * C_mix_u + C_norm_u)
  let C_sub_u : ℝ := BΨ ^ 4 * (ordPartCardMax 4 : ℝ) *
    (JΨ * C_flat_u + BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * (Mu + Mφ) * V_U)
  let C_unif : ℝ := C_sub_u + Mφ * V_U
  let C_inv_diff : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2
  let F_tot_d : ℝ := F_diff + ((m + 1 : ℕ) : ℝ) ^ 2 * C_inv_diff * C_flat_u
  let C_mix_d : ℝ := (Lam_H * c.L ^ 2) *
    (F_tot_d + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * C_tan_d)
  let C_norm_d : ℝ := (Lam_H * c.L ^ 2) *
    (F_tot_d + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * max C_tan_d C_mix_d)
  let C_flat_d : ℝ := ((m + 1 : ℕ) : ℝ) ^ 4 *
    (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan_d + ((m + 1 : ℕ) : ℝ) * C_mix_d + C_norm_d)
  let C_diff : ℝ := BΨ ^ 4 * (ordPartCardMax 4 : ℝ) *
    (JΨ * C_flat_d + BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * V_U)
  have hBΦ_ge1 : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hBΦ_nn : 0 ≤ BΦ := le_trans zero_le_one hBΦ_ge1
  have hBΨ_nn : 0 ≤ BΨ := le_trans zero_le_one hBΨ
  have hJΨ : 0 ≤ JΨ := ENNReal.toReal_nonneg
  have hVU : 0 ≤ V_U := ENNReal.toReal_nonneg
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hCflat_u_nn : 0 ≤ C_flat_u := by dsimp only [C_flat_u, C_norm_u, C_mix_u]; positivity
  have hCsub_u_nn : 0 ≤ C_sub_u := by
    dsimp only [C_sub_u]
    exact mul_nonneg (mul_nonneg (pow_nonneg hBΨ_nn 4) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg hJΨ hCflat_u_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBΦ_nn 4) (Nat.cast_nonneg _))
          (add_nonneg hMu hMφ)) hVU))
  have hCunif_nn : 0 ≤ C_unif := add_nonneg hCsub_u_nn (mul_nonneg hMφ hVU)
  have hFtot_d_nn : 0 ≤ F_tot_d := by dsimp only [F_tot_d, C_inv_diff]; positivity
  have hCmix_d_nn : 0 ≤ C_mix_d := by dsimp only [C_mix_d]; positivity
  have hCnorm_d_nn : 0 ≤ C_norm_d := by dsimp only [C_norm_d]; positivity
  have hCflat_d_nn : 0 ≤ C_flat_d := by dsimp only [C_flat_d]; positivity
  have hCdiff_nn : 0 ≤ C_diff := by
    dsimp only [C_diff]
    exact mul_nonneg (mul_nonneg (pow_nonneg hBΨ_nn 4) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg hJΨ hCflat_d_nn)
        (mul_nonneg (mul_nonneg (pow_nonneg hBΦ_nn 4) (Nat.cast_nonneg _)) hVU))
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    c.Φ '' (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hU_eq : U = (c.Φ '' ball 0 (r / 2)) ∩ Ω :=
    Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr2_lt.le
  have hU_open : IsOpen U := Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ_open c hr2_lt.le
  have hU_Ω : U ⊆ Ω := hU_eq ▸ inter_subset_right
  have hU_K : U ⊆ K_cl := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, ball_subset_closedBall (mem_halfBallOpen.1 hy).1, rfl⟩
  have hV_ne : volume K_cl ^ s.toReal⁻¹ ≠ ⊤ := by
    have hK_cpt : IsCompact K_cl := (isCompact_closedBall 0 (r / 2)).image_of_continuousOn
      (c.contDiffOn_Φ.continuousOn.mono (closedBall_subset_ball hr2_lt))
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_cpt.measure_lt_top.ne
  have hΦ2_2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ := fun y hy ↦
    hΦ2 y (closedBall_subset_closedBall (by linarith) hy)
  have hΦ3_2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ := fun y hy ↦
    hΦ3 y (closedBall_subset_closedBall (by linarith) hy)
  have hΦ4_2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ := fun y hy ↦
    hΦ4 y (closedBall_subset_closedBall (by linarith) hy)
  have hunif_flat : ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu4 : ℝ},
      0 ≤ Mu4 → ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω →
      ContDiffOn ℝ 2 g Ω →
      (∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu4) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
      (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ Mu) →
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
          K2 * dist x y ^ (γ : ℝ)) →
      (∀ x ∈ Ω, c_g ≤ g x) → (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
      eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) → EqOn u φ (frontier Ω) →
      eLpNorm (iteratedFDeriv ℝ 4 ((u - φ) ∘ c.Φ)) s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_flat_u := by
    intro u g Mu4 hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hu2_hol hg_lo hg1 hg_2s hdet hbdry
    refine flat_chart_unif_w4s_le hΩ_open c hr_pos hr_lt hlam hLam hMφ hF_unif hCtu
      hΦ2 hΦ3 hΦ4 hφ hφ_bnd hMu4 hu hg hu4_bnd hH_ell
      (fun x hx ↦ lt_of_lt_of_le hc_g (hg_lo x hx)) hdet ?_ ?_
    · intro p q
      exact hRhs_unif hu hg hH_ell hu_bnd hg_lo hg1 hg_2s p q
    · intro p q hp0 hq0
      exact htan_unif hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hu2_hol hg_lo hg1 hg_2s hdet
        hbdry hp0 hq0
  refine ⟨r / 2, C_unif, C_diff, hr2_pos, hr2_lt, hCunif_nn, hCdiff_nn, ?_, ?_⟩
  · intro u g Mu4 hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hu2_hol hg_lo hg1 hg_2s hdet hbdry
    have hflat_r := hunif_flat hMu4 hu_cont hu hg hu4_bnd hH_ell hu_bnd hu2_hol hg_lo hg1 hg_2s
      hdet hbdry
    have hflat_r2 : eLpNorm (iteratedFDeriv ℝ 4 ((u - φ) ∘ c.Φ)) s
          (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_flat_u :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono
        (fun y hy ↦ mem_halfBallOpen.2
          ⟨ball_subset_ball (by linarith) (mem_halfBallOpen.1 hy).1,
           (mem_halfBallOpen.1 hy).2⟩) le_rfl)).trans hflat_r
    have hsub3 : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u - φ) x‖ ≤ Mu + Mφ :=
      fun k hk x hx ↦ by
        have hk4 : k ≤ 4 := hk.trans (by norm_num)
        rw [iteratedFDeriv_sub_apply
          ((hu.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))
          ((hφ.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))]
        exact (norm_sub_le _ _).trans (add_le_add (hu_bnd k hk x hx) (hφ_bnd k hk4 x hx))
    have he_sub : eLpNorm (iteratedFDeriv ℝ 4 (u - φ)) s (volume.restrict U) ≤
        ENNReal.ofReal C_sub_u :=
      eLpNorm_comp_Psi_four_le hΩ_open c hs_top hr2_pos hr2_lt hBΨ
        (add_nonneg hMu hMφ) hCflat_u_nn hΨ_bnd hΦ2_2 hΦ3_2 hΦ4_2 (hu.sub hφ) hsub3 hflat_r2
    have he_phi : eLpNorm (iteratedFDeriv ℝ 4 φ) s (volume.restrict U) ≤
        ENNReal.ofReal (Mφ * V_U) :=
      eLpNorm_phi_restrict_le hΩ_open hU_open hU_Ω hU_K hV_ne hMφ hφ hφ_bnd
    have he_u : eLpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict U) ≤
        ENNReal.ofReal C_unif := by
      have hu_eq : ∀ᵐ x ∂volume.restrict U,
          iteratedFDeriv ℝ 4 u x =
            iteratedFDeriv ℝ 4 (u - φ) x + iteratedFDeriv ℝ 4 φ x :=
        (ae_restrict_mem hU_open.measurableSet).mono fun x hx ↦ by
          have hadd : u = (u - φ) + φ := by ext z; simp
          have hcd1 := (hu.sub hφ).contDiffAt (hΩ_open.mem_nhds (hU_Ω hx))
          have hcd2 := hφ.contDiffAt (hΩ_open.mem_nhds (hU_Ω hx))
          conv_lhs => rw [hadd]
          exact iteratedFDeriv_add_apply hcd1 hcd2
      rw [eLpNorm_congr_ae hu_eq]
      calc eLpNorm (fun x ↦ iteratedFDeriv ℝ 4 (u - φ) x + iteratedFDeriv ℝ 4 φ x) s
              (volume.restrict U)
          ≤ eLpNorm (iteratedFDeriv ℝ 4 (u - φ)) s (volume.restrict U) +
              eLpNorm (iteratedFDeriv ℝ 4 φ) s (volume.restrict U) :=
            eLpNorm_add_le Fact.out
        _ ≤ ENNReal.ofReal C_sub_u + ENNReal.ofReal (Mφ * V_U) := add_le_add he_sub he_phi
        _ = ENNReal.ofReal C_unif := (ENNReal.ofReal_add hCsub_u_nn (mul_nonneg hMφ hVU)).symm
    rw [← hU_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_u).trans_eq
      (ENNReal.toReal_ofReal hCunif_nn)
  · intro u₁ u₂ g₁ g₂ Mu4 δu δg0 δg1 δKg hMu4 hδu hδg0 hδg1 hδKg hu₁_cont
      hu₂_cont hu₁ hu₂ hg₁ hg₂ hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₁_hol
      hu₂_hol hdu hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s hdet₁
      hdet₂ hbdry₁ hbdry₂
    have hflat_r := hunif_flat hMu4 hu₂_cont hu₂ hg₂ hu₂4 hH₂ hu₂_bnd hu₂_hol hg₂_lo
      hg₂_1 hg₂_2s hdet₂ hbdry₂
    have hu₂_flat : eLpNorm (iteratedFDeriv ℝ 4 ((u₂ - φ) ∘ c.Φ)) s
          (volume.restrict (halfBallOpen m (r / 2) : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_flat_u :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono
        (fun y hy ↦ mem_halfBallOpen.2
          ⟨ball_subset_ball (by linarith) (mem_halfBallOpen.1 hy).1,
           (mem_halfBallOpen.1 hy).2⟩) le_rfl)).trans hflat_r
    have hflat_d := flat_chart_diff_w4s_le hΩ_open c hr_pos hr_lt hlam hLam hMu4 hMφ hF_diff
      hCflat_u_nn hCtd hΦ2_2 hΦ3_2 hΦ4_2 hφ hφ_bnd hδu hδg0 hδg1 hδKg hu₁ hu₂ hg₁
      hg₂ hu₁4 hu₂4 hH₁ hH₂ hdu
      (fun x hx ↦ lt_of_lt_of_le hc_g (hg₁_lo x hx))
      (fun x hx ↦ lt_of_lt_of_le hc_g (hg₂_lo x hx))
      hdet₁ hdet₂ hu₂_flat
      (fun p q ↦ hRhs_diff hδu hδg0 hδg1 hδKg hu₁ hu₂ hg₁ hg₂ hH₁ hH₂ hu₁_bnd
        hu₂_bnd hdu hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s p q)
      (fun p q hp0 hq0 ↦ htan_diff hMu4 hδu hδg0 hδg1 hδKg hu₁_cont hu₂_cont hu₁
        hu₂ hg₁ hg₂ hu₁4 hu₂4 hH₁ hH₂ hu₁_bnd hu₂_bnd hu₁_hol hu₂_hol hdu
        hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s hdet₁ hdet₂ hbdry₁
        hbdry₂ hp0 hq0)
    have hdu_sub : ∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (u₁ - u₂) x‖ ≤ δu :=
      fun k hk x hx ↦ by
        have hk4 : k ≤ 4 := hk.trans (by norm_num)
        rw [iteratedFDeriv_sub_apply
          ((hu₁.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))
          ((hu₂.of_le (Nat.cast_le.2 hk4)).contDiffAt (hΩ_open.mem_nhds hx))]
        exact hdu k hk x hx
    have hδsum_nn : 0 ≤ δu + δg0 + δg1 + δKg := by linarith
    have he_diff := eLpNorm_comp_Psi_four_le hΩ_open c hs_top hr2_pos hr2_lt hBΨ hδu
      (mul_nonneg hCflat_d_nn hδsum_nn) hΨ_bnd hΦ2_2 hΦ3_2 hΦ4_2 (hu₁.sub hu₂)
      hdu_sub hflat_d
    have hδu_le : δu ≤ δu + δg0 + δg1 + δKg := by linarith
    have hterm_le : BΨ ^ 4 * (ordPartCardMax 4 : ℝ) *
          (JΨ * (C_flat_d * (δu + δg0 + δg1 + δKg)) +
            BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * δu * V_U) ≤
        C_diff * (δu + δg0 + δg1 + δKg) := by
      have h1 : BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * δu * V_U ≤
          BΦ ^ 4 * (ordPartCardMax 4 : ℝ) * (δu + δg0 + δg1 + δKg) * V_U :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδu_le
            (mul_nonneg (pow_nonneg hBΦ_nn 4) (Nat.cast_nonneg _))) hVU
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (JΨ * (C_flat_d * (δu + δg0 + δg1 + δKg)))) h1)
        (mul_nonneg (pow_nonneg hBΨ_nn 4) (Nat.cast_nonneg (ordPartCardMax 4)))
      exact h2.trans_eq (by dsimp only [C_diff]; ring)
    have hle_enn : eLpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict U) ≤
        ENNReal.ofReal (C_diff * (δu + δg0 + δg1 + δKg)) :=
      he_diff.trans (ENNReal.ofReal_le_ofReal hterm_le)
    rw [← hU_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCdiff_nn hδsum_nn))

end PushforwardAndBoundary

end TauCeti.PDE
