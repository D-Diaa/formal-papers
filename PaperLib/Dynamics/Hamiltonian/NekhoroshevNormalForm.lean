/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.NekhoroshevDomain
public import PaperLib.Dynamics.Hamiltonian.NekhoroshevFourier
public import PaperLib.Dynamics.Hamiltonian.NekhoroshevGeometry
import PaperLib.Dynamics.Hamiltonian.NekhoroshevFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Resonant Normal-Form Iteration and Cauchy Frequency Bounds

This module develops the normal-form iteration and analytic frequency estimates for the proof of
`Dynamics.nekhoroshev_exponential_stability`:

1. Lie-series averaging estimate along a complex Hamiltonian flow (`lie_averaging_identity`).
2. Symplectic invariance of real Hamiltonian integral curves (`hasDerivAt_comp_symplectic_inv`).
3. Cauchy gradient bounds and complex nonresonance extension (`cauchy_grad_bounds_on_compact`).
4. Single resonant normal-form step (`normal_form_step`) and $m$-step iteration
   (`normal_form_iterate`) producing an exponentially small nonresonant remainder $2^{-m} E_0$.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace Dynamics

section NormalFormStep

variable {ι : Type*}

private lemma sqrt_nat_le_add_one (n : ℕ) : Real.sqrt n ≤ (n : ℝ) + 1 := by
  have hsq : Real.sqrt n ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [Real.sqrt_nonneg n, Nat.cast_nonneg (α := ℝ) n]

/-- Lie-series averaging estimate along a complex Hamiltonian flow $\Phi(t, z)$ solving the
homological equation $\{H_0, \chi\} = -g_{\mathrm{nr}}$ on an open domain $W_q$. -/
private lemma lie_averaging_identity [Fintype ι]
    {W_q : Set ((ι → ℂ) × (ι → ℂ))} (hWq : IsOpen W_q)
    {H₀ Z g_res g_nr g_tail χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hH₀ : DifferentiableOn ℂ H₀ W_q) (hZ : DifferentiableOn ℂ Z W_q)
    (hgres : DifferentiableOn ℂ g_res W_q) (hgnr : DifferentiableOn ℂ g_nr W_q)
    (hgtail : DifferentiableOn ℂ g_tail W_q)
    {Φ : ℝ → (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ)}
    {z : (ι → ℂ) × (ι → ℂ)} {M_P1 M_P2 : ℝ}
    (hΦ0 : Φ 0 z = z)
    (hΦ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ t z ∈ W_q)
    (hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ Φ τ z) (complexHamVF χ (Φ t z)) t)
    (hhom : ∀ w ∈ W_q, complexPoisson H₀ χ w = -g_nr w)
    (hP1 : ∀ w ∈ W_q,
      ‖complexPoisson (fun u ↦ Z u + g_res u + g_tail u) χ w‖ ≤ M_P1)
    (hP2 : ∀ w ∈ W_q, ‖complexPoisson g_nr χ w‖ ≤ M_P2) :
    ‖(H₀ (Φ 1 z) + Z (Φ 1 z) + g_res (Φ 1 z) + g_nr (Φ 1 z) + g_tail (Φ 1 z)) -
        (H₀ z + Z z + g_res z)‖ ≤ ‖g_tail z‖ + M_P1 + M_P2 := by
  let F₁ : ℝ → ℂ := fun t ↦ H₀ (Φ t z) + (t : ℂ) * g_nr (Φ t z)
  let F₂ : ℝ → ℂ := fun t ↦ Z (Φ t z) + g_res (Φ t z) + g_tail (Φ t z)
  have hsplit : (H₀ (Φ 1 z) + Z (Φ 1 z) + g_res (Φ 1 z) + g_nr (Φ 1 z) + g_tail (Φ 1 z)) -
      (H₀ z + Z z + g_res z) = g_tail z + (F₁ 1 - F₁ 0) + (F₂ 1 - F₂ 0) := by
    simp only [F₁, F₂, hΦ0, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
      add_zero]
    ring
  have hF₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F₁ ((t : ℂ) * complexPoisson g_nr χ (Φ t z)) (Set.Icc 0 1) t := by
    intro t ht
    have hmem := hWq.mem_nhds (hΦ_in t ht)
    have hdH₀ := hasDerivAt_comp_complexHamVF (hH₀.differentiableAt hmem) (hΦ_deriv t ht)
    have hdnr := hasDerivAt_comp_complexHamVF (hgnr.differentiableAt hmem) (hΦ_deriv t ht)
    have hdt : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      have hfn : (⇑Complex.ofRealCLM ∘ id : ℝ → ℂ) = fun τ : ℝ ↦ (τ : ℂ) :=
        funext fun τ ↦ Complex.ofRealCLM_apply τ
      rw [hfn, Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have hd := hdH₀.add (hdt.mul hdnr)
    have hval : complexPoisson H₀ χ (Φ t z) +
        (1 * g_nr (Φ t z) + (t : ℂ) * complexPoisson g_nr χ (Φ t z)) =
        (t : ℂ) * complexPoisson g_nr χ (Φ t z) := by
      rw [hhom (Φ t z) (hΦ_in t ht)]; ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hF₁_bd : ‖F₁ 1 - F₁ 0‖ ≤ M_P2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M_P2)
      hF₁_deriv (fun t ht ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_mul ht.2 (hP2 (Φ t z) (hΦ_in t ht)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [sub_zero] using hmvt
  have hF₂_diff : DifferentiableOn ℂ (fun u ↦ Z u + g_res u + g_tail u) W_q :=
    (hZ.add hgres).add hgtail
  have hF₂_bd : ‖F₂ 1 - F₂ 0‖ ≤ M_P1 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M_P1)
      (fun t ht ↦ (hasDerivAt_comp_complexHamVF
        (hF₂_diff.differentiableAt (hWq.mem_nhds (hΦ_in t ht)))
        (hΦ_deriv t ht)).hasDerivWithinAt)
      (fun t ht ↦ hP1 (Φ t z) (hΦ_in t ht))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [sub_zero] using hmvt
  rw [hsplit]
  calc
    ‖g_tail z + (F₁ 1 - F₁ 0) + (F₂ 1 - F₂ 0)‖
        ≤ ‖g_tail z + (F₁ 1 - F₁ 0)‖ + ‖F₂ 1 - F₂ 0‖ := norm_add_le _ _
    _ ≤ (‖g_tail z‖ + ‖F₁ 1 - F₁ 0‖) + ‖F₂ 1 - F₂ 0‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖g_tail z‖ + M_P1 + M_P2 := by linarith

/-- Symplectic invariance of Hamiltonian integral curves under a local right-inverse $\psi$ of a
symplectic map $\varphi$. -/
theorem hasDerivAt_comp_symplectic_inv [Fintype ι]
    {φ ψ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {H H_tilde : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {t : ℝ}
    (hφψ : ∀ᶠ w in 𝓝 (γ t), φ (ψ w) = w)
    (hφ_diff : DifferentiableAt ℝ φ (ψ (γ t)))
    (hψ_diff : DifferentiableAt ℝ ψ (γ t))
    (hφ_symp : ∀ u v,
      TauCeti.stdSymplecticForm (fderiv ℝ φ (ψ (γ t)) u) (fderiv ℝ φ (ψ (γ t)) v) =
        TauCeti.stdSymplecticForm u v)
    (hH_diff : DifferentiableAt ℝ H (γ t))
    (hH_pull : ∀ᶠ w in 𝓝 (ψ (γ t)), H (φ w) = H_tilde w)
    (hγ_deriv : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        H (γ t)) t) :
    HasDerivAt (fun τ ↦ ψ (γ τ))
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        H_tilde (ψ (γ t))) t := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)
  let x := γ t
  let y := ψ x
  have hφy : φ y = x := hφψ.self_of_nhds
  have hcomp_id : (fderiv ℝ φ y).comp (fderiv ℝ ψ x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
    have h1 : HasFDerivAt (fun w ↦ φ (ψ w)) ((fderiv ℝ φ y).comp (fderiv ℝ ψ x)) x :=
      hφ_diff.hasFDerivAt.comp x hψ_diff.hasFDerivAt
    exact (h1.congr_of_eventuallyEq (hφψ.mono fun _ h ↦ h.symm)).unique (hasFDerivAt_id x)
  have hH_fd : fderiv ℝ H_tilde y = (fderiv ℝ H x).comp (fderiv ℝ φ y) := by
    have hHφ : DifferentiableAt ℝ H (φ y) := by rwa [hφy]
    have h1 : HasFDerivAt (fun w ↦ H (φ w)) ((fderiv ℝ H x).comp (fderiv ℝ φ y)) y := by
      have hc := hHφ.hasFDerivAt.comp y hφ_diff.hasFDerivAt
      rw [hφy] at hc
      exact hc
    exact (h1.congr_of_eventuallyEq (hH_pull.mono fun _ h ↦ h.symm)).fderiv
  have hpush : fderiv ℝ ψ x (ω.hamiltonianVectorField H x) =
      ω.hamiltonianVectorField H_tilde y := by
    rw [ω.eq_hamiltonianVectorField_iff]
    intro v
    have hcancel : fderiv ℝ φ y (fderiv ℝ ψ x (ω.hamiltonianVectorField H x)) =
        ω.hamiltonianVectorField H x := by
      have := congrArg (fun L ↦ L (ω.hamiltonianVectorField H x)) hcomp_id
      simpa using this
    calc
      ω (fderiv ℝ ψ x (ω.hamiltonianVectorField H x)) v
          = ω (fderiv ℝ φ y (fderiv ℝ ψ x (ω.hamiltonianVectorField H x)))
              (fderiv ℝ φ y v) := (hφ_symp _ v).symm
      _ = ω (ω.hamiltonianVectorField H x) (fderiv ℝ φ y v) := by rw [hcancel]
      _ = fderiv ℝ H x (fderiv ℝ φ y v) := ω.apply_hamiltonianVectorField H x _
      _ = fderiv ℝ H_tilde y v := by rw [hH_fd]; rfl
  have hd := hψ_diff.hasFDerivAt.comp_hasDerivAt t hγ_deriv
  change HasDerivAt (fun τ ↦ ψ (γ τ)) (fderiv ℝ ψ x (ω.hamiltonianVectorField H x)) t at hd
  rwa [hpush] at hd

/-- Cauchy gradient bound, frequency Lipschitz constant, and complex nonresonance extension from a
holomorphic extension `h_C` on `actionThick S₀ ρ_h`. -/
theorem cauchy_grad_bounds_on_compact [Fintype ι]
    {S₀ : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → ℝ}
    {ρ_h M_h ρ_dom : ℝ} (hM_h : 0 < M_h) (hρ_dom : 0 < ρ_dom) (h2ρ : 2 * ρ_dom ≤ ρ_h)
    {h_C : (ι → ℂ) → ℂ}
    (hhC : DifferentiableOn ℂ h_C (actionThick S₀ ρ_h))
    (hhC_bd : ∀ I ∈ actionThick S₀ ρ_h, ‖h_C I‖ ≤ M_h)
    (hhC_star : ∀ I ∈ actionThick S₀ ρ_h, h_C (star I) = star (h_C I))
    (hhC_real : ∀ I ∈ Metric.thickening ρ_h S₀, h_C (ofRealVecN I) = (h I : ℂ)) :
    ∃ M₁ L_C L_ω : ℝ,
      0 ≤ M₁ ∧ 0 < L_C ∧ 0 < L_ω ∧
      (∀ y ∈ S₀, ‖gradient h y‖ ≤ M₁) ∧
      (∀ y ∈ S₀, ∀ z ∈ S₀, ‖gradient h y - gradient h z‖ ≤ L_ω * ‖y - z‖) ∧
      (∀ (M_sub : Submodule ℝ (EuclideanSpace ℝ ι)) (G : Set (EuclideanSpace ℝ ι))
        (K β r : ℝ),
        G ⊆ nonresonantZone h S₀ M_sub K β → 0 < r → r ≤ ρ_dom / 2 →
        K * L_C * r ≤ β / 2 →
        ∀ I ∈ actionThick G r, ∀ k : ι → ℤ, intL1NormN k ≤ K → intVec k ∉ M_sub →
          β / 2 ≤ ‖freqDot h_C k I‖) := by
  let M₁ : ℝ := Real.sqrt (Fintype.card ι) * (2 * M_h / ρ_dom)
  let L_C : ℝ := 8 * M_h / ρ_dom ^ 2
  let L_ω : ℝ := max (Real.sqrt (Fintype.card ι) * L_C) (4 * M₁ / ρ_dom) + 1
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hLC_pos : 0 < L_C := by positivity
  have hLω_pos : 0 < L_ω := by
    have : 0 ≤ max (Real.sqrt (Fintype.card ι) * L_C) (4 * M₁ / ρ_dom) :=
      le_max_of_le_left (by positivity)
    linarith
  have hρ_h_pos : 0 < ρ_h := by linarith
  have hgrad_at : ∀ y ∈ S₀, ∀ j : ι,
      fderiv ℂ h_C (ofRealVecN y) (stdBasisC j) = ((gradient h y).ofLp j : ℂ) := by
    intro y hy j
    have hy_th : y ∈ Metric.thickening ρ_h S₀ :=
      Metric.self_subset_thickening hρ_h_pos S₀ hy
    have hy_act : ofRealVecN y ∈ actionThick S₀ ρ_h := ofRealVec_mem_actionThick hy hρ_h_pos
    have hev : ∀ᶠ I in 𝓝 y, h_C (ofRealVecN I) = (h I : ℂ) :=
      Filter.eventually_of_mem (Metric.isOpen_thickening.mem_nhds hy_th) hhC_real
    have hpa := (partialI_actionOnly_eq_gradient (isOpen_actionThick S₀ ρ_h)
      (fun _ ↦ star_mem_actionThick_iff) hhC hhC_star hy_act hev 0 j).2
    have hpa' := partialI_actionOnly (z := ofRealPhase ((0 : EuclideanSpace ℝ ι), y))
      (hhC.differentiableAt ((isOpen_actionThick S₀ ρ_h).mem_nhds hy_act)) j
    exact hpa'.symm.trans hpa
  have hg_diff : ∀ j : ι,
      DifferentiableOn ℂ (fun w : ι → ℂ ↦ fderiv ℂ h_C w (stdBasisC j))
        (actionThick S₀ ρ_h) := by
    intro j
    have hH₀ : DifferentiableOn ℂ (fun p : (ι → ℂ) × (ι → ℂ) ↦ h_C p.2)
        (Set.univ ×ˢ actionThick S₀ ρ_h) :=
      hhC.comp differentiableOn_snd (fun _ hp ↦ hp.2)
    have hpI := differentiableOn_partialI (isOpen_univ.prod (isOpen_actionThick S₀ ρ_h)) hH₀ j
    have hcomp : DifferentiableOn ℂ
        (fun w : ι → ℂ ↦
          partialI (fun p : (ι → ℂ) × (ι → ℂ) ↦ h_C p.2) j (0, w))
        (actionThick S₀ ρ_h) :=
      hpI.comp ((differentiableOn_const (0 : ι → ℂ)).prodMk differentiableOn_id)
        (fun w hw ↦ ⟨Set.mem_univ _, hw⟩)
    refine hcomp.congr fun w hw ↦ ?_
    exact (partialI_actionOnly (z := ((0 : ι → ℂ), w))
      (hhC.differentiableAt ((isOpen_actionThick S₀ ρ_h).mem_nhds hw)) j).symm
  have hderiv_bd : ∀ w ∈ actionThick S₀ (3 * ρ_dom / 2), ∀ j : ι,
      ‖fderiv ℂ h_C w (stdBasisC j)‖ ≤ 4 * M_h / ρ_dom := by
    intro w hw j
    have hball_sub : Metric.ball w (ρ_dom / 2) ⊆ actionThick S₀ ρ_h :=
      (ball_subset_actionThick (r := 2 * ρ_dom) (δr := ρ_dom / 2)
        (by
          have heq : 2 * ρ_dom - ρ_dom / 2 = 3 * ρ_dom / 2 := by ring
          rw [heq]; exact hw)).trans
        (actionThick_mono Subset.rfl h2ρ)
    have hc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hhC.mono hball_sub) (half_pos hρ_dom) (fun u hu ↦ hhC_bd u (hball_sub hu))
    calc
      ‖fderiv ℂ h_C w (stdBasisC j)‖ ≤ ‖fderiv ℂ h_C w‖ * ‖stdBasisC j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℂ h_C w‖ := by rw [norm_stdBasisC, mul_one]
      _ ≤ 2 * M_h / (ρ_dom / 2) := hc
      _ = 4 * M_h / ρ_dom := by ring
  have hlip_ball : ∀ y ∈ S₀, ∀ I ∈ Metric.ball (ofRealVecN y) (ρ_dom / 2), ∀ j : ι,
      ‖fderiv ℂ h_C I (stdBasisC j) - ((gradient h y).ofLp j : ℂ)‖ ≤
        L_C * ‖I - ofRealVecN y‖ := by
    intro y hy I hI j
    have hB_sub : Metric.ball (ofRealVecN y) (ρ_dom / 2) ⊆ actionThick S₀ (ρ_dom / 2) :=
      fun w hw ↦ mem_actionThick_iff.mpr ⟨y, hy, hw⟩
    have hB_sub_h : Metric.ball (ofRealVecN y) (ρ_dom / 2) ⊆ actionThick S₀ ρ_h :=
      hB_sub.trans (actionThick_mono Subset.rfl (by linarith))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun w : ι → ℂ ↦ fderiv ℂ h_C w (stdBasisC j)) (C := L_C)
      (fun w hw ↦ (hg_diff j).differentiableAt
        ((isOpen_actionThick S₀ ρ_h).mem_nhds (hB_sub_h hw)))
      (fun w hw ↦ by
        have hball2 : Metric.ball w ρ_dom ⊆ actionThick S₀ (3 * ρ_dom / 2) :=
          ball_subset_actionThick (r := 3 * ρ_dom / 2) (δr := ρ_dom)
            (by
              have heq : 3 * ρ_dom / 2 - ρ_dom = ρ_dom / 2 := by ring
              rw [heq]; exact hB_sub hw)
        have hball2_h : Metric.ball w ρ_dom ⊆ actionThick S₀ ρ_h :=
          hball2.trans (actionThick_mono Subset.rfl (by linarith))
        have hc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
          ((hg_diff j).mono hball2_h) hρ_dom (fun u hu ↦ hderiv_bd u (hball2 hu) j)
        exact hc.trans_eq (by dsimp only [L_C]; ring))
      (convex_ball (ofRealVecN y) (ρ_dom / 2))
      (Metric.mem_ball_self (half_pos hρ_dom)) hI
    rwa [hgrad_at y hy j] at hmvt
  have hgrad_bd : ∀ y ∈ S₀, ‖gradient h y‖ ≤ M₁ := by
    intro y hy
    have hcoord : ∀ j : ι, |(gradient h y).ofLp j| ≤ 2 * M_h / ρ_dom := fun j ↦ by
      have hball : Metric.ball (ofRealVecN y) ρ_dom ⊆ actionThick S₀ ρ_h :=
        fun w hw ↦ mem_actionThick_iff.mpr ⟨y, hy, Metric.ball_subset_ball (by linarith) hw⟩
      have hc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        (hhC.mono hball) hρ_dom (fun u hu ↦ hhC_bd u (hball hu))
      have hnorm : |(gradient h y).ofLp j| = ‖fderiv ℂ h_C (ofRealVecN y) (stdBasisC j)‖ := by
        rw [hgrad_at y hy j, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      calc
        ‖fderiv ℂ h_C (ofRealVecN y) (stdBasisC j)‖
            ≤ ‖fderiv ℂ h_C (ofRealVecN y)‖ * ‖stdBasisC j‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℂ h_C (ofRealVecN y)‖ := by rw [norm_stdBasisC, mul_one]
        _ ≤ 2 * M_h / ρ_dom := hc
    have hsq : ‖gradient h y‖ ^ 2 ≤ M₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : ι, ‖(gradient h y).ofLp j‖ ^ 2
            ≤ ∑ _j : ι, (2 * M_h / ρ_dom) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        _ = (Fintype.card ι : ℝ) * (2 * M_h / ρ_dom) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = M₁ ^ 2 := by
            dsimp only [M₁]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [norm_nonneg (gradient h y), hM₁_nn]
  have hgrad_lip : ∀ y ∈ S₀, ∀ z ∈ S₀,
      ‖gradient h y - gradient h z‖ ≤ L_ω * ‖y - z‖ := by
    intro y hy z hz
    by_cases hclose : ‖z - y‖ < ρ_dom / 2
    · have hz_ball : ofRealVecN z ∈ Metric.ball (ofRealVecN y) (ρ_dom / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, ← ofRealVecN_sub]
        exact (norm_ofRealVec_le (z - y)).trans_lt hclose
      have hcoord : ∀ j : ι,
          |(gradient h z - gradient h y).ofLp j| ≤ L_C * ‖z - y‖ := fun j ↦ by
        have hnorm : |(gradient h z - gradient h y).ofLp j| =
            ‖fderiv ℂ h_C (ofRealVecN z) (stdBasisC j) - ((gradient h y).ofLp j : ℂ)‖ := by
          rw [hgrad_at z hz j, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rfl
        rw [hnorm]
        refine (hlip_ball y hy (ofRealVecN z) hz_ball j).trans ?_
        rw [← ofRealVecN_sub]
        exact mul_le_mul_of_nonneg_left (norm_ofRealVec_le (z - y)) hLC_pos.le
      have hsq : ‖gradient h z - gradient h y‖ ^ 2 ≤
          (Real.sqrt (Fintype.card ι) * L_C * ‖z - y‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ j : ι, ‖(gradient h z - gradient h y).ofLp j‖ ^ 2
              ≤ ∑ _j : ι, (L_C * ‖z - y‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
          _ = (Fintype.card ι : ℝ) * (L_C * ‖z - y‖) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (Real.sqrt (Fintype.card ι) * L_C * ‖z - y‖) ^ 2 := by
              conv_rhs => rw [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hle : ‖gradient h z - gradient h y‖ ≤
          Real.sqrt (Fintype.card ι) * L_C * ‖z - y‖ := by
        nlinarith [norm_nonneg (gradient h z - gradient h y),
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Fintype.card ι)) hLC_pos.le)
            (norm_nonneg (z - y))]
      rw [norm_sub_rev y z, norm_sub_rev (gradient h y) (gradient h z)]
      have hcoeff : Real.sqrt (Fintype.card ι) * L_C ≤ L_ω := by
        dsimp only [L_ω]
        linarith [le_max_left (Real.sqrt (Fintype.card ι) * L_C) (4 * M₁ / ρ_dom)]
      exact hle.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
    · push Not at hclose
      rw [norm_sub_rev] at hclose
      have hcoeff : 4 * M₁ / ρ_dom ≤ L_ω := by
        dsimp only [L_ω]
        linarith [le_max_right (Real.sqrt (Fintype.card ι) * L_C) (4 * M₁ / ρ_dom)]
      calc
        ‖gradient h y - gradient h z‖
            ≤ ‖gradient h y‖ + ‖gradient h z‖ := norm_sub_le _ _
        _ ≤ M₁ + M₁ := add_le_add (hgrad_bd y hy) (hgrad_bd z hz)
        _ = (4 * M₁ / ρ_dom) * (ρ_dom / 2) := by field_simp [hρ_dom.ne']; ring
        _ ≤ L_ω * ‖y - z‖ := mul_le_mul hcoeff hclose (by positivity) hLω_pos.le
  refine ⟨M₁, L_C, L_ω, hM₁_nn, hLC_pos, hLω_pos, hgrad_bd, hgrad_lip, ?_⟩
  intro M_sub G K β r hG hr hr_dom hKL I hI k hkK hkM
  obtain ⟨y, hyG, hy_ball⟩ := mem_actionThick_iff.mp hI
  have hy_nr := mem_nonresonantZone.mp (hG hyG)
  have hI_ball : I ∈ Metric.ball (ofRealVecN y) (ρ_dom / 2) :=
    Metric.ball_subset_ball hr_dom hy_ball
  have hI_dist : ‖I - ofRealVecN y‖ ≤ r := by
    rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy_ball).le
  have hreal_dot : ((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ) =
      ∑ j : ι, (k j : ℂ) * ((gradient h y).ofLp j : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [intVec_apply, mul_comm]
  have hdiff_le :
      ‖freqDot h_C k I - ((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ)‖ ≤ β / 2 := by
    have hsub_eq : freqDot h_C k I - ((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ) =
        ∑ j : ι, (k j : ℂ) *
          (fderiv ℂ h_C I (stdBasisC j) - ((gradient h y).ofLp j : ℂ)) := by
      rw [hreal_dot]
      change (∑ j : ι, (k j : ℂ) * fderiv ℂ h_C I (stdBasisC j)) -
          (∑ j : ι, (k j : ℂ) * ((gradient h y).ofLp j : ℂ)) = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub_eq]
    calc
      ‖∑ j : ι, (k j : ℂ) *
          (fderiv ℂ h_C I (stdBasisC j) - ((gradient h y).ofLp j : ℂ))‖
          ≤ ∑ j : ι, ‖(k j : ℂ) *
              (fderiv ℂ h_C I (stdBasisC j) - ((gradient h y).ofLp j : ℂ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : ι, |(k j : ℝ)| * (L_C * r) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
            have h1 := (hlip_ball y hy_nr.1 I hI_ball j).trans
              (mul_le_mul_of_nonneg_left hI_dist hLC_pos.le)
            simpa [Int.cast_abs] using mul_le_mul_of_nonneg_left h1 (abs_nonneg (k j : ℝ))
      _ = intL1NormN k * (L_C * r) := by
            rw [← Finset.sum_mul]; rfl
      _ ≤ K * (L_C * r) := mul_le_mul_of_nonneg_right hkK (by positivity)
      _ = K * L_C * r := by ring
      _ ≤ β / 2 := hKL
  have hreal_ge : β ≤ ‖((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hy_nr.2 k hkK hkM
  have htri : ‖((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ)‖ ≤
      ‖freqDot h_C k I‖ +
        ‖freqDot h_C k I - ((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ)‖ := by
    have h1 := norm_sub_le (freqDot h_C k I)
      (freqDot h_C k I - ((⟪intVec k, gradient h y⟫_ℝ : ℝ) : ℂ))
    simpa [sub_sub_cancel] using h1
  linarith

/-- One resonant normal-form averaging step on `complexDom G r s`, shrinking the domain to
`complexDom G (r - 2 * δr) (s - 3 * δs)` via the time-$1$ flow of the homological generator. -/
private lemma normal_form_step [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs K α_nr M_Z E : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hs : 3 * δs < s)
    (hα : 0 < α_nr) (hMZ0 : 0 ≤ M_Z) (hE0 : 0 ≤ E)
    (hsmall : 192 * ((Fintype.card ι : ℝ) + 1) *
      ((E / α_nr) * (1 + 2 / δs) ^ Fintype.card ι) ≤ δr * δs)
    {h_C : (ι → ℂ) → ℂ}
    (hhC : DifferentiableOn ℂ h_C (actionThick G r))
    (hhCstar : ∀ I ∈ actionThick G r, h_C (star I) = star (h_C I))
    {M_sub : Submodule ℝ (EuclideanSpace ℝ ι)}
    {Z g : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hZ : DifferentiableOn ℂ Z (complexDom G r s))
    (hZper : IsTwoPiPeriodicC Z (complexDom G r s))
    (hZstar : IsRealSymmC Z (complexDom G r s))
    (hZbd : ∀ z ∈ complexDom G r s, ‖Z z‖ ≤ M_Z)
    (hZinv : IsResonantInvar M_sub Z (complexDom G r s))
    (hg : DifferentiableOn ℂ g (complexDom G r s))
    (hgper : IsTwoPiPeriodicC g (complexDom G r s))
    (hgstar : IsRealSymmC g (complexDom G r s))
    (hgbd : ∀ z ∈ complexDom G r s, ‖g z‖ ≤ E)
    (hnonres : ∀ I ∈ actionThick G r, ∀ k : ι → ℤ,
      0 < intL1NormN k → intL1NormN k ≤ K → intVec k ∉ M_sub →
      α_nr ≤ ‖freqDot h_C k I‖) :
    ∃ (Z_new g_new : (ι → ℂ) × (ι → ℂ) → ℂ)
      (φ ψ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
      let W_new := complexDom G (r - 2 * δr) (s - 3 * δs)
      let C_s := (1 + 2 / δs) ^ Fintype.card ι
      let C_s2 := (1 + 4 / δs) ^ Fintype.card ι
      let M_χ := (E / α_nr) * C_s
      DifferentiableOn ℂ Z_new W_new ∧
      IsTwoPiPeriodicC Z_new W_new ∧
      IsRealSymmC Z_new W_new ∧
      (∀ z ∈ W_new, ‖Z_new z‖ ≤ M_Z + E * C_s) ∧
      IsResonantInvar M_sub Z_new W_new ∧
      DifferentiableOn ℂ g_new W_new ∧
      IsTwoPiPeriodicC g_new W_new ∧
      IsRealSymmC g_new W_new ∧
      (∀ z ∈ W_new, ‖g_new z‖ ≤
        E * Real.exp (-(δs / 2) * K) * C_s2 +
          16 * (Fintype.card ι : ℝ) * (M_Z + 3 * E * C_s) * M_χ / (δr * δs)) ∧
      (∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        x.2 ∈ Metric.thickening (r - 2 * δr) G →
          DifferentiableAt ℝ φ x ∧
          DifferentiableAt ℝ ψ x ∧
          ‖(φ x).2 - x.2‖ ≤ δr / 32 ∧
          ‖(ψ x).2 - x.2‖ ≤ δr / 32 ∧
          φ (ψ x) = x ∧
          (h_C (ofRealVecN (φ x).2) + Z (ofRealPhase (φ x)) + g (ofRealPhase (φ x))).re =
            (h_C (ofRealVecN x.2) + Z_new (ofRealPhase x) + g_new (ofRealPhase x)).re ∧
          ∀ u v,
            TauCeti.stdSymplecticForm (fderiv ℝ φ x u) (fderiv ℝ φ x v) =
              TauCeti.stdSymplecticForm u v) := by
  let W := complexDom G r s
  let W₁ := complexDom G r (s - δs)
  let W_in := complexDom G (r - δr) ((s - δs) - δs)
  let W_q := complexDom G (r - 3 * δr / 4) ((s - δs) - 3 * δs / 4)
  let W_new := complexDom G (r - 2 * δr) (s - 3 * δs)
  let C_s : ℝ := (1 + 2 / δs) ^ Fintype.card ι
  let C_s2 : ℝ := (1 + 4 / δs) ^ Fintype.card ι
  let M_χ : ℝ := (E / α_nr) * C_s
  have hCs_ge1 : 1 ≤ C_s := one_le_pow₀ (by linarith [div_pos two_pos hδs])
  have hMχ_nn : 0 ≤ M_χ := by positivity
  have hs_pos : 0 < s := by linarith
  have hW₁_sub : W₁ ⊆ W := complexDom_mono Subset.rfl le_rfl (by linarith)
  have hWq_sub_W₁ : W_q ⊆ W₁ := complexDom_mono Subset.rfl (by linarith) (by linarith)
  have hWnew_eq : W_new = complexDom G (r - 2 * δr) ((s - δs) - 2 * δs) := by
    have : s - 3 * δs = (s - δs) - 2 * δs := by ring
    simp only [W_new, this]
  have hWnew_sub_in : W_new ⊆ W_in := by
    rw [hWnew_eq]; exact complexDom_mono Subset.rfl (by linarith) (by linarith)
  have hWnew_sub_W₁ : W_new ⊆ W₁ := hWnew_sub_in.trans
    (complexDom_mono Subset.rfl (by linarith) (by linarith))
  obtain ⟨g_res, g_nr, g_tail, χ, hdecomp, hgres_d, hgnr_d, hgtail_d, hχ_d,
      hgres_p, _, _, hχ_p, hgres_s, _, _, hχ_s, hhom, hgres_inv, hbounds⟩ :=
    exists_homological_decomposition hs_pos hE0 hα hhC hhCstar hg hgper hgstar hgbd M_sub hnonres
  have hχ_bd₁ : ∀ w ∈ W₁, ‖χ w‖ ≤ M_χ := fun w hw ↦
    (hbounds δs hδs (by linarith) w hw).2.2.1
  obtain ⟨Φ, hΦ_zero, _, hΦ_diff, hΦ_disp, hΦ_Wq, hΦ_deriv, hΦ_per, hΦ_star,
      hΦ_inv, hΦ_symp⟩ :=
    exists_complex_hamiltonian_flow (G := G) (r := r) (s := s - δs) (δr := δr) (δs := δs)
      (M := M_χ) hδr hδs hMχ_nn hsmall (hχ_d.mono hW₁_sub) (hχ_p.mono hW₁_sub)
      (hχ_s.mono hW₁_sub) hχ_bd₁
  let H₀ : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ h_C z.2
  have hH₀_d : DifferentiableOn ℂ H₀ W := hhC.comp differentiableOn_snd (fun _ hz ↦ hz.2)
  have hH₀_p : IsTwoPiPeriodicC H₀ W := fun _ _ _ ↦ rfl
  have hH₀_s : IsRealSymmC H₀ W := fun z hz ↦ hhCstar z.2 hz.2
  let Z_new : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ Z z + g_res z
  let g_new : (ι → ℂ) × (ι → ℂ) → ℂ :=
    fun z ↦ (H₀ (Φ 1 z) + Z (Φ 1 z) + g (Φ 1 z)) - (H₀ z + Z_new z)
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))
  let ψ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun x ↦ toRealPhase (Φ (-1) (ofRealPhase x))
  have h1J : (1 : ℝ) ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := ⟨by norm_num, by norm_num⟩
  have hm1J : (-1 : ℝ) ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := ⟨by norm_num, by norm_num⟩
  have hΦ1_maps : ∀ z ∈ W_new, Φ 1 z ∈ W := fun z hz ↦
    hW₁_sub (hWq_sub_W₁ (hΦ_Wq 1 h1J z (hWnew_sub_in hz)))
  have hZnew_d : DifferentiableOn ℂ Z_new W_new :=
    (hZ.mono (hWnew_sub_W₁.trans hW₁_sub)).add (hgres_d.mono (hWnew_sub_W₁.trans hW₁_sub))
  have hZnew_p : IsTwoPiPeriodicC Z_new W_new := fun z hz k ↦ by
    have hzW := hW₁_sub (hWnew_sub_W₁ hz)
    simp only [Z_new, hZper z hzW k, hgres_p z hzW k]
  have hZnew_s : IsRealSymmC Z_new W_new := fun z hz ↦ by
    have hzW := hW₁_sub (hWnew_sub_W₁ hz)
    simp only [Z_new, star_add, hZstar z hzW, hgres_s z hzW]
  have hZnew_bd : ∀ z ∈ W_new, ‖Z_new z‖ ≤ M_Z + E * C_s := fun z hz ↦
    (norm_add_le _ _).trans
      (add_le_add (hZbd z (hW₁_sub (hWnew_sub_W₁ hz)))
        (hbounds δs hδs (by linarith) z (hWnew_sub_W₁ hz)).1)
  have hZnew_inv : IsResonantInvar M_sub Z_new W_new :=
    isResonantInvar_add (isOpen_complexDom _ _ _)
      (hZ.mono (hWnew_sub_W₁.trans hW₁_sub)) (hgres_d.mono (hWnew_sub_W₁.trans hW₁_sub))
      (hZinv.mono (hWnew_sub_W₁.trans hW₁_sub))
      (hgres_inv.mono (hWnew_sub_W₁.trans hW₁_sub))
  have hgnew_d : DifferentiableOn ℂ g_new W_new := by
    have hcomp : DifferentiableOn ℂ (fun z ↦ H₀ (Φ 1 z) + Z (Φ 1 z) + g (Φ 1 z)) W_new :=
      ((hH₀_d.add hZ).add hg).comp ((hΦ_diff 1 h1J).mono hWnew_sub_in) hΦ1_maps
    exact hcomp.sub ((hH₀_d.mono (hWnew_sub_W₁.trans hW₁_sub)).add hZnew_d)
  have hgnew_p : IsTwoPiPeriodicC g_new W_new := fun z hz k ↦ by
    have hzW := hW₁_sub (hWnew_sub_W₁ hz)
    have hφz := hΦ1_maps z hz
    simp only [g_new, hΦ_per 1 h1J z (hWnew_sub_in hz) k, hH₀_p _ hφz k, hZper _ hφz k,
      hgper _ hφz k, hH₀_p z hzW k, hZnew_p z hz k]
  have hgnew_s : IsRealSymmC g_new W_new := fun z hz ↦ by
    have hzW := hW₁_sub (hWnew_sub_W₁ hz)
    have hφz := hΦ1_maps z hz
    simp only [g_new, hΦ_star 1 h1J z (hWnew_sub_in hz), star_sub, star_add, hH₀_s _ hφz,
      hZstar _ hφz, hgstar _ hφz, hH₀_s z hzW, hZnew_s z hz]
  have hgnew_bd : ∀ z ∈ W_new, ‖g_new z‖ ≤
      E * Real.exp (-(δs / 2) * K) * C_s2 +
        16 * (Fintype.card ι : ℝ) * (M_Z + 3 * E * C_s) * M_χ / (δr * δs) := by
    intro z hz
    have hrest_bd : ∀ w ∈ W₁,
        ‖Z w + g_res w + g_tail w‖ ≤ M_Z + 2 * E * C_s := fun w hw ↦ by
      have heq : Z w + g_res w + g_tail w = Z w + g w - g_nr w := by
        have := hdecomp w; linear_combination -this
      rw [heq]
      have h1 := hZbd w (hW₁_sub hw)
      have h2 : ‖g w‖ ≤ E * C_s := (hgbd w (hW₁_sub hw)).trans
        (le_mul_of_one_le_right hE0 hCs_ge1)
      have h3 := (hbounds δs hδs (by linarith) w hw).2.1
      have htri : ‖Z w + g w - g_nr w‖ ≤ ‖Z w‖ + ‖g w‖ + ‖g_nr w‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    have hP1 : ∀ w ∈ W_q,
        ‖complexPoisson (fun u ↦ Z u + g_res u + g_tail u) χ w‖ ≤
          16 * (Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ / (δr * δs) := fun w hw ↦ by
      have hb := norm_complexPoisson_le (r := r) (s := s - δs)
        (δr := 3 * δr / 4) (δs := 3 * δs / 4) (M₁ := M_Z + 2 * E * C_s) (M₂ := M_χ)
        (((hZ.add hgres_d).add hgtail_d).mono hW₁_sub) (hχ_d.mono hW₁_sub)
        hrest_bd hχ_bd₁ (by positivity) (by positivity) (by positivity) hw
      refine hb.trans ?_
      have hnum : 0 ≤ (Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ := by positivity
      have hden : 0 < δr * δs := mul_pos hδr hδs
      have hfrac : 8 * (Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ /
          (3 * δr / 4 * (3 * δs / 4)) =
          (128 / 9) * ((Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ / (δr * δs)) := by
        field_simp [hδr.ne', hδs.ne']; ring
      rw [hfrac]
      have h16 : 16 * (Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ / (δr * δs) =
          16 * ((Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ / (δr * δs)) := by ring
      rw [h16]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnum hden.le)
    have hP2 : ∀ w ∈ W_q, ‖complexPoisson g_nr χ w‖ ≤
        16 * (Fintype.card ι : ℝ) * (E * C_s) * M_χ / (δr * δs) := fun w hw ↦ by
      have hb := norm_complexPoisson_le (r := r) (s := s - δs)
        (δr := 3 * δr / 4) (δs := 3 * δs / 4) (M₁ := E * C_s) (M₂ := M_χ)
        (hgnr_d.mono hW₁_sub) (hχ_d.mono hW₁_sub)
        (fun u hu ↦ (hbounds δs hδs (by linarith) u hu).2.1) hχ_bd₁
        (by positivity) (by positivity) (by positivity) hw
      refine hb.trans ?_
      have hnum : 0 ≤ (Fintype.card ι : ℝ) * (E * C_s) * M_χ := by positivity
      have hden : 0 < δr * δs := mul_pos hδr hδs
      have hfrac : 8 * (Fintype.card ι : ℝ) * (E * C_s) * M_χ /
          (3 * δr / 4 * (3 * δs / 4)) =
          (128 / 9) * ((Fintype.card ι : ℝ) * (E * C_s) * M_χ / (δr * δs)) := by
        field_simp [hδr.ne', hδs.ne']; ring
      rw [hfrac]
      have h16 : 16 * (Fintype.card ι : ℝ) * (E * C_s) * M_χ / (δr * δs) =
          16 * ((Fintype.card ι : ℝ) * (E * C_s) * M_χ / (δr * δs)) := by ring
      rw [h16]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnum hden.le)
    have hlie := lie_averaging_identity (isOpen_complexDom _ _ _)
      (hH₀_d.mono (hWq_sub_W₁.trans hW₁_sub)) (hZ.mono (hWq_sub_W₁.trans hW₁_sub))
      (hgres_d.mono (hWq_sub_W₁.trans hW₁_sub)) (hgnr_d.mono (hWq_sub_W₁.trans hW₁_sub))
      (hgtail_d.mono (hWq_sub_W₁.trans hW₁_sub))
      (hΦ_zero z (hWnew_sub_in hz))
      (fun t ht ↦ hΦ_Wq t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z (hWnew_sub_in hz))
      (fun t ht ↦ hΦ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z (hWnew_sub_in hz))
      (fun w hw ↦ hhom w (hW₁_sub (hWq_sub_W₁ hw))) hP1 hP2
    have hgn_eq : g_new z =
        (H₀ (Φ 1 z) + Z (Φ 1 z) + g_res (Φ 1 z) + g_nr (Φ 1 z) + g_tail (Φ 1 z)) -
          (H₀ z + Z z + g_res z) := by
      simp only [g_new, Z_new, hdecomp (Φ 1 z)]; ring
    rw [hgn_eq]
    have htail_z := (hbounds δs hδs (by linarith) z (hWnew_sub_W₁ hz)).2.2.2
    have hcomb : 16 * (Fintype.card ι : ℝ) * (M_Z + 2 * E * C_s) * M_χ / (δr * δs) +
        16 * (Fintype.card ι : ℝ) * (E * C_s) * M_χ / (δr * δs) =
        16 * (Fintype.card ι : ℝ) * (M_Z + 3 * E * C_s) * M_χ / (δr * δs) := by ring
    linarith
  refine ⟨Z_new, g_new, φ, ψ, hZnew_d, hZnew_p, hZnew_s, hZnew_bd, hZnew_inv,
    hgnew_d, hgnew_p, hgnew_s, hgnew_bd, ?_⟩
  intro x hx
  have hx_new : ofRealPhase x ∈ W_new :=
    ⟨ofRealVec_mem_angleStrip x.1 (by linarith), ofRealVec_mem_actionThick_of_mem_thickening hx⟩
  have hx_in : ofRealPhase x ∈ W_in := hWnew_sub_in hx_new
  have hreal_t : ∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
      ofRealPhase (toRealPhase (Φ t (ofRealPhase x))) = Φ t (ofRealPhase x) := fun t ht ↦
    ofRealPhase_toRealPhase_of_star_eq
      (by rw [← hΦ_star t ht (ofRealPhase x) hx_in, star_ofRealPhase])
  have hdisp_t : ∀ t ∈ Set.Icc (-(1 : ℝ)) 1,
      ‖(toRealPhase (Φ t (ofRealPhase x))).2 - x.2‖ ≤ δr / 32 := fun t ht ↦ by
    have htJ : t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_eq : (toRealPhase (Φ t (ofRealPhase x))).2 - x.2 =
        toRealVec ((Φ t (ofRealPhase x)).2 - ofRealVecN x.2) := by simp
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    have hd2 := (hΦ_disp t htJ (ofRealPhase x) hx_in).2
    have hbd : ((Fintype.card ι : ℝ) + 1) * (4 * M_χ / δs) ≤ δr / 48 := by
      rw [mul_div_assoc', div_le_iff₀ hδs]; linarith
    rw [hsub_eq]
    exact (norm_toRealVec_le _).trans
      ((mul_le_mul (sqrt_nat_le_add_one (Fintype.card ι)) hd2 (norm_nonneg _)
        (by positivity)).trans (by nlinarith [abs_nonneg t]))
  refine ⟨?_, ?_, hdisp_t 1 ⟨by norm_num, le_rfl⟩,
    hdisp_t (-1) ⟨le_rfl, by norm_num⟩, ?_, ?_, ?_⟩
  · exact toRealPhaseCLM.differentiableAt.comp x
      (((hΦ_diff 1 h1J).differentiableAt ((isOpen_complexDom _ _ _).mem_nhds hx_in)
        |>.restrictScalars ℝ).comp x (ofRealPhaseCLM (ι := ι)).differentiableAt)
  · exact toRealPhaseCLM.differentiableAt.comp x
      (((hΦ_diff (-1) hm1J).differentiableAt ((isOpen_complexDom _ _ _).mem_nhds hx_in)
        |>.restrictScalars ℝ).comp x (ofRealPhaseCLM (ι := ι)).differentiableAt)
  · simp only [φ, ψ, hreal_t (-1) hm1J]
    rw [(hΦ_inv (ofRealPhase x) (by rwa [← hWnew_eq])).2]
    exact toRealPhase_ofRealPhase x
  · have hφ_real : ofRealPhase (φ x) = Φ 1 (ofRealPhase x) := hreal_t 1 h1J
    have hI_eq : ofRealVecN (φ x).2 = (Φ 1 (ofRealPhase x)).2 := congrArg Prod.snd hφ_real
    rw [hφ_real, hI_eq]
    have hpull : H₀ (Φ 1 (ofRealPhase x)) + Z (Φ 1 (ofRealPhase x)) + g (Φ 1 (ofRealPhase x)) =
        H₀ (ofRealPhase x) + Z_new (ofRealPhase x) + g_new (ofRealPhase x) := by
      dsimp only [g_new]; ring
    exact congrArg Complex.re hpull
  · exact hΦ_symp (by linarith) x (Metric.thickening_mono (by linarith) G hx)

/-- Inductive state after `k` steps of resonant normal-form averaging. -/
structure NFState [Fintype ι]
    (G : Set (EuclideanSpace ℝ ι)) (h_C : (ι → ℂ) → ℂ)
    (F_C : (ι → ℂ) × (ι → ℂ) → ℂ)
    (M_sub : Submodule ℝ (EuclideanSpace ℝ ι))
    (r₀ s₀ E₀ ε δr δs C_s : ℝ) (m k : ℕ) where
  /-- Resonant normal-form term after `k` averaging steps. -/
  Z : (ι → ℂ) × (ι → ℂ) → ℂ
  /-- Remaining nonresonant perturbation after `k` averaging steps. -/
  g : (ι → ℂ) × (ι → ℂ) → ℂ
  /-- Forward symplectic normalizing transformation after `k` steps. -/
  φ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  /-- Local right-inverse of `φ` on the real thickened domain. -/
  ψ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  hZ_d : DifferentiableOn ℂ Z (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hZ_p : IsTwoPiPeriodicC Z (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hZ_s : IsRealSymmC Z (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hZ_bd : ∀ z ∈ complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs),
    ‖Z z‖ ≤ 2 * (1 - (1 / 2 : ℝ) ^ k) * E₀ * C_s
  hZ_inv : IsResonantInvar M_sub Z (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hg_d : DifferentiableOn ℂ g (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hg_p : IsTwoPiPeriodicC g (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hg_s : IsRealSymmC g (complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs))
  hg_bd : ∀ z ∈ complexDom G (r₀ - 2 * k * δr) (s₀ - 3 * k * δs),
    ‖g z‖ ≤ (1 / 2 : ℝ) ^ k * E₀
  hφ_d : ∀ x, x.2 ∈ Metric.thickening (r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32)) G →
    DifferentiableAt ℝ φ x
  hφ_symp : ∀ x, x.2 ∈ Metric.thickening (r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32)) G →
    ∀ u v, TauCeti.stdSymplecticForm (fderiv ℝ φ x u) (fderiv ℝ φ x v) =
      TauCeti.stdSymplecticForm u v
  hφ_maps : ∀ x, x.2 ∈ Metric.thickening (r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32)) G →
    (φ x).2 ∈ Metric.thickening (r₀ / 3 + (m : ℝ) * (δr / 32)) G
  hφ_pull : ∀ x, x.2 ∈ Metric.thickening (r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32)) G →
    (h_C (ofRealVecN (φ x).2) + (ε : ℂ) * F_C (ofRealPhase (φ x))).re =
      (h_C (ofRealVecN x.2) + Z (ofRealPhase x) + g (ofRealPhase x)).re
  hψ_d : ∀ x, x.2 ∈ Metric.thickening (r₀ / 4) G → DifferentiableAt ℝ ψ x
  hψ_disp : ∀ x, x.2 ∈ Metric.thickening (r₀ / 4) G →
    ‖(ψ x).2 - x.2‖ ≤ (k : ℝ) * (δr / 32)
  hφψ : ∀ x, x.2 ∈ Metric.thickening (r₀ / 4) G → φ (ψ x) = x

/-- Iterated $m$-step resonant normal form reducing the nonresonant remainder to
$2^{-m} E_0$ on `complexDom G (r₀ / 2) (s₀ / 2)`. -/
theorem normal_form_iterate [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r₀ s₀ K α_nr E₀ ε : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hr₀ : 0 < r₀) (hs₀ : 0 < s₀) (hα : 0 < α_nr) (hE₀ : 0 ≤ E₀)
    (hA : Real.exp (-(s₀ / (6 * (m : ℝ)) / 2) * K) *
      (1 + 4 / (s₀ / (6 * (m : ℝ)))) ^ Fintype.card ι ≤ 1 / 4)
    (hB : 320 * ((Fintype.card ι : ℝ) + 1) * E₀ *
      ((1 + 2 / (s₀ / (6 * (m : ℝ)))) ^ Fintype.card ι) ^ 2 ≤
      α_nr * (r₀ / (4 * (m : ℝ))) * (s₀ / (6 * (m : ℝ))))
    {h_C : (ι → ℂ) → ℂ}
    (hhC : DifferentiableOn ℂ h_C (actionThick G r₀))
    (hhCstar : ∀ I ∈ actionThick G r₀, h_C (star I) = star (h_C I))
    {F_C : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hFC : DifferentiableOn ℂ F_C (complexDom G r₀ s₀))
    (hFCper : IsTwoPiPeriodicC F_C (complexDom G r₀ s₀))
    (hFCstar : IsRealSymmC F_C (complexDom G r₀ s₀))
    (hFCbd : ∀ z ∈ complexDom G r₀ s₀, ‖(ε : ℂ) * F_C z‖ ≤ E₀)
    {M_sub : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hnonres : ∀ I ∈ actionThick G r₀, ∀ k : ι → ℤ,
      0 < intL1NormN k → intL1NormN k ≤ K → intVec k ∉ M_sub →
      α_nr ≤ ‖freqDot h_C k I‖) :
    Nonempty (NFState G h_C F_C M_sub r₀ s₀ E₀ ε
      (r₀ / (4 * (m : ℝ))) (s₀ / (6 * (m : ℝ)))
      ((1 + 2 / (s₀ / (6 * (m : ℝ)))) ^ Fintype.card ι) m m) := by
  let δr : ℝ := r₀ / (4 * (m : ℝ))
  let δs : ℝ := s₀ / (6 * (m : ℝ))
  let C_s : ℝ := (1 + 2 / δs) ^ Fintype.card ι
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδr : 0 < δr := by positivity
  have hδs : 0 < δs := by positivity
  have hCs_ge1 : 1 ≤ C_s := one_le_pow₀ (by linarith [div_pos two_pos hδs])
  have hB' : 320 * ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 ≤ α_nr * δr * δs := hB
  have hmδr : (m : ℝ) * (δr / 32) = r₀ / 128 := by
    dsimp only [δr]; field_simp [hm_pos.ne']; ring
  have hind : ∀ k : ℕ, k ≤ m →
      Nonempty (NFState G h_C F_C M_sub r₀ s₀ E₀ ε δr δs C_s m k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{
        Z := 0
        g := fun z ↦ (ε : ℂ) * F_C z
        φ := id
        ψ := id
        hZ_d := by simp
        hZ_p := fun _ _ _ ↦ rfl
        hZ_s := fun _ _ ↦ by simp
        hZ_bd := fun _ _ ↦ by simp
        hZ_inv := isResonantInvar_zero M_sub _
        hg_d := by simpa using hFC.const_mul (ε : ℂ)
        hg_p := fun z hz l ↦ by
          have hz0 : z ∈ complexDom G r₀ s₀ := by simpa using hz
          simp only [hFCper z hz0 l]
        hg_s := fun z hz ↦ by
          have hz0 : z ∈ complexDom G r₀ s₀ := by simpa using hz
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm, hFCstar z hz0]
        hg_bd := fun z hz ↦ by simpa using hFCbd z (by simpa using hz)
        hφ_d := fun _ _ ↦ differentiableAt_id
        hφ_symp := fun _ _ u v ↦ by simp
        hφ_maps := fun _ hx ↦ by simpa using hx
        hφ_pull := fun _ _ ↦ by simp
        hψ_d := fun _ _ ↦ differentiableAt_id
        hψ_disp := fun _ _ ↦ by simp
        hφψ := fun _ _ ↦ rfl }⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨st⟩ := ih (Nat.le_of_succ_le hk_le)
      let rk : ℝ := r₀ - 2 * (k : ℝ) * δr
      let sk : ℝ := s₀ - 3 * (k : ℝ) * δs
      let MZk : ℝ := 2 * (1 - (1 / 2 : ℝ) ^ k) * E₀ * C_s
      let Ek : ℝ := (1 / 2 : ℝ) ^ k * E₀
      have hk1_le : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hk_le
      have hr_step : r₀ - 2 * ((k + 1 : ℕ) : ℝ) * δr = rk - 2 * δr := by
        dsimp only [rk]; push_cast; ring
      have hs_step : s₀ - 3 * ((k + 1 : ℕ) : ℝ) * δs = sk - 3 * δs := by
        dsimp only [sk]; push_cast; ring
      have hr_ge : r₀ / 2 ≤ rk - 2 * δr := by
        have h1 : 2 * ((k : ℝ) + 1) * δr ≤ 2 * (m : ℝ) * δr :=
          mul_le_mul_of_nonneg_right (by linarith) hδr.le
        have h2 : 2 * (m : ℝ) * δr = r₀ / 2 := by
          dsimp only [δr]; field_simp [hm_pos.ne']; ring
        dsimp only [rk]; linarith
      have hs_ge : s₀ / 2 ≤ sk - 3 * δs := by
        have h1 : 3 * ((k : ℝ) + 1) * δs ≤ 3 * (m : ℝ) * δs :=
          mul_le_mul_of_nonneg_right (by linarith) hδs.le
        have h2 : 3 * (m : ℝ) * δs = s₀ / 2 := by
          dsimp only [δs]; field_simp [hm_pos.ne']; ring
        dsimp only [sk]; linarith
      have hEk_le : Ek ≤ E₀ :=
        mul_le_of_le_one_left hE₀ (pow_le_one₀ (by norm_num) (by norm_num))
      have hMZk_nn : 0 ≤ MZk := by
        have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [MZk]; exact mul_nonneg (mul_nonneg (by linarith) hE₀) (by linarith)
      have hsmall_k : 192 * ((Fintype.card ι : ℝ) + 1) * ((Ek / α_nr) * C_s) ≤ δr * δs := by
        have h1 : 192 * ((Fintype.card ι : ℝ) + 1) * Ek * C_s ≤
            320 * ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 := by
          have hC2 : C_s ≤ C_s ^ 2 := by nlinarith
          have hEkC : Ek * C_s ≤ E₀ * C_s ^ 2 :=
            mul_le_mul hEk_le hC2 (by linarith) hE₀
          have hmul := mul_le_mul_of_nonneg_left hEkC
            (by positivity : 0 ≤ 192 * ((Fintype.card ι : ℝ) + 1))
          have hnn : 0 ≤ ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 := by positivity
          linarith
        have hdiv : 192 * ((Fintype.card ι : ℝ) + 1) * ((Ek / α_nr) * C_s) =
            (192 * ((Fintype.card ι : ℝ) + 1) * Ek * C_s) / α_nr := by ring
        rw [hdiv, div_le_iff₀ hα]
        linarith [hB']
      have hark_sub : actionThick G rk ⊆ actionThick G r₀ :=
        actionThick_mono Subset.rfl (by dsimp only [rk]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      obtain ⟨Z_new, g_new, φ_s, ψ_s, hZn_d, hZn_p, hZn_s, hZn_bd, hZn_inv,
          hgn_d, hgn_p, hgn_s, hgn_bd, hreal_s⟩ :=
        normal_form_step hδr hδs (by linarith) hα hMZk_nn (by positivity) hsmall_k
          (hhC.mono hark_sub) (fun I hI ↦ hhCstar I (hark_sub hI))
          st.hZ_d st.hZ_p st.hZ_s st.hZ_bd st.hZ_inv
          st.hg_d st.hg_p st.hg_s st.hg_bd
          (fun I hI l hl0 hlK hlM ↦ hnonres I (hark_sub hI) l hl0 hlK hlM)
      have hMZ_eq : MZk + Ek * C_s = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * E₀ * C_s := by
        dsimp only [MZk, Ek]; rw [pow_succ]; ring
      have hgn_le : ∀ z ∈ complexDom G (rk - 2 * δr) (sk - 3 * δs),
          ‖g_new z‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * E₀ := by
        intro z hz
        have hb := hgn_bd z hz
        have htail : Ek * Real.exp (-(δs / 2) * K) * (1 + 4 / δs) ^ Fintype.card ι ≤
            (1 / 4) * Ek := by
          have : Ek * (Real.exp (-(δs / 2) * K) * (1 + 4 / δs) ^ Fintype.card ι) ≤
              Ek * (1 / 4) := mul_le_mul_of_nonneg_left hA (by positivity)
          linarith
        have hpois : 16 * (Fintype.card ι : ℝ) * (MZk + 3 * Ek * C_s) *
            ((Ek / α_nr) * C_s) / (δr * δs) ≤ (1 / 4) * Ek := by
          have hM3 : MZk + 3 * Ek * C_s ≤ 3 * E₀ * C_s := by
            have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            dsimp only [MZk, Ek]
            nlinarith [mul_nonneg hE₀ (by linarith : 0 ≤ C_s)]
          have hnum : 16 * (Fintype.card ι : ℝ) * (MZk + 3 * Ek * C_s) *
              ((Ek / α_nr) * C_s) ≤
              (48 * ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 / α_nr) * Ek := by
            have h1 : 16 * (Fintype.card ι : ℝ) * (MZk + 3 * Ek * C_s) ≤
                16 * ((Fintype.card ι : ℝ) + 1) * (3 * E₀ * C_s) :=
              mul_le_mul (by linarith) hM3 (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Ek / α_nr) * C_s)
            exact h2.trans_eq (by ring)
          have hrat : 48 * ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 / α_nr ≤
              (1 / 4) * (δr * δs) := by
            rw [div_le_iff₀ hα]
            have hnn : 0 ≤ ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 := by positivity
            linarith [hB']
          rw [div_le_iff₀ (mul_pos hδr hδs)]
          calc
            16 * (Fintype.card ι : ℝ) * (MZk + 3 * Ek * C_s) * ((Ek / α_nr) * C_s)
                ≤ (48 * ((Fintype.card ι : ℝ) + 1) * E₀ * C_s ^ 2 / α_nr) * Ek := hnum
            _ ≤ ((1 / 4) * (δr * δs)) * Ek := mul_le_mul_of_nonneg_right hrat (by positivity)
            _ = (1 / 4) * Ek * (δr * δs) := by ring
        have hhalf : (1 / 4) * Ek + (1 / 4) * Ek = (1 / 2 : ℝ) ^ (k + 1) * E₀ := by
          dsimp only [Ek]; rw [pow_succ]; ring
        linarith
      have hsub_nat : ((m - (k + 1) : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by
        have : m - (k + 1) + 1 = m - k := by omega
        exact_mod_cast this
      have hρ_le_step : r₀ / 3 + ((m - (k + 1) : ℕ) : ℝ) * (δr / 32) ≤ rk - 2 * δr := by
        have hmk : ((m - (k + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.sub_le m (k + 1)
        have h1 : ((m - (k + 1) : ℕ) : ℝ) * (δr / 32) ≤ (m : ℝ) * (δr / 32) :=
          mul_le_mul_of_nonneg_right hmk (by positivity)
        linarith [hmδr, hr_ge]
      have hφs_step : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          x.2 ∈ Metric.thickening (r₀ / 3 + ((m - (k + 1) : ℕ) : ℝ) * (δr / 32)) G →
          (φ_s x).2 ∈ Metric.thickening (r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32)) G := by
        intro x hx
        have hx' := Metric.thickening_mono hρ_le_step G hx
        obtain ⟨I₀, hI₀, hdist⟩ := Metric.mem_thickening_iff.mp hx
        rw [Metric.mem_thickening_iff]
        have hdisp := (hreal_s x hx').2.2.1
        rw [← dist_eq_norm] at hdisp
        refine ⟨I₀, hI₀, (dist_triangle (φ_s x).2 x.2 I₀).trans_lt ?_⟩
        have heq : r₀ / 3 + ((m - k : ℕ) : ℝ) * (δr / 32) =
            r₀ / 3 + ((m - (k + 1) : ℕ) : ℝ) * (δr / 32) + δr / 32 := by
          rw [← hsub_nat]; ring
        linarith
      have hψk_step : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          x.2 ∈ Metric.thickening (r₀ / 4) G →
          (st.ψ x).2 ∈ Metric.thickening (rk - 2 * δr) G := by
        intro x hx
        obtain ⟨I₀, hI₀, hdist⟩ := Metric.mem_thickening_iff.mp hx
        rw [Metric.mem_thickening_iff]
        have hdisp := st.hψ_disp x hx
        rw [← dist_eq_norm] at hdisp
        have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk_le
        have hkm : (k : ℝ) * (δr / 32) ≤ r₀ / 128 := by
          linarith [mul_le_mul_of_nonneg_right hk_le_m (by positivity : 0 ≤ δr / 32), hmδr]
        exact ⟨I₀, hI₀, (dist_triangle (st.ψ x).2 x.2 I₀).trans_lt (by linarith [hr_ge])⟩
      refine ⟨{
        Z := Z_new
        g := g_new
        φ := st.φ ∘ φ_s
        ψ := ψ_s ∘ st.ψ
        hZ_d := by rwa [hr_step, hs_step]
        hZ_p := by rwa [hr_step, hs_step]
        hZ_s := by rwa [hr_step, hs_step]
        hZ_bd := fun z hz ↦ by
          rw [hr_step, hs_step] at hz
          rw [← hMZ_eq]; exact hZn_bd z hz
        hZ_inv := by rwa [hr_step, hs_step]
        hg_d := by rwa [hr_step, hs_step]
        hg_p := by rwa [hr_step, hs_step]
        hg_s := by rwa [hr_step, hs_step]
        hg_bd := fun z hz ↦ by
          rw [hr_step, hs_step] at hz; exact hgn_le z hz
        hφ_d := fun x hx ↦
          (st.hφ_d (φ_s x) (hφs_step x hx)).comp x
            (hreal_s x (Metric.thickening_mono hρ_le_step G hx)).1
        hφ_symp := fun x hx u v ↦ by
          have hd1 := (hreal_s x (Metric.thickening_mono hρ_le_step G hx)).1
          have hd2 := st.hφ_d (φ_s x) (hφs_step x hx)
          rw [fderiv_comp x hd2 hd1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          rw [st.hφ_symp (φ_s x) (hφs_step x hx)]
          exact (hreal_s x (Metric.thickening_mono hρ_le_step G hx)).2.2.2.2.2.2 u v
        hφ_maps := fun x hx ↦ st.hφ_maps (φ_s x) (hφs_step x hx)
        hφ_pull := fun x hx ↦ by
          simp only [Function.comp_apply]
          rw [st.hφ_pull (φ_s x) (hφs_step x hx)]
          exact (hreal_s x (Metric.thickening_mono hρ_le_step G hx)).2.2.2.2.2.1
        hψ_d := fun x hx ↦
          (hreal_s (st.ψ x) (hψk_step x hx)).2.1.comp x (st.hψ_d x hx)
        hψ_disp := fun x hx ↦ by
          simp only [Function.comp_apply]
          have h1 := (hreal_s (st.ψ x) (hψk_step x hx)).2.2.2.1
          have h2 := st.hψ_disp x hx
          have htri := norm_sub_le_norm_sub_add_norm_sub (ψ_s (st.ψ x)).2 (st.ψ x).2 x.2
          push_cast; linarith
        hφψ := fun x hx ↦ by
          simp only [Function.comp_apply]
          rw [(hreal_s (st.ψ x) (hψk_step x hx)).2.2.2.2.1, st.hφψ x hx] }⟩
  exact hind m le_rfl

end NormalFormStep

end Dynamics
