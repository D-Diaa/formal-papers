/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NekhoroshevDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

/-!
# Complex Hamiltonian Flows and Real Symplecticity

This module constructs the time-$t$ flow of a holomorphic, $2\pi$-periodic, conjugation-symmetric
Hamiltonian generator $\chi$ on shrunk complex action-angle domains via weighted Picard iteration,
establishes its exact time-$\pm 1$ inverse, and proves symplecticity of its real time-$1$ map via
compactly supported cutoff Hamiltonians.

## Main results

* `Dynamics.complexPoisson_add`: linearity of the complex Poisson bracket in the first argument.
* `Dynamics.exists_complex_hamiltonian_flow`: existence of a holomorphic, $2\pi$-periodic,
  conjugation-symmetric time-$t$ flow on $[-3/2, 3/2]$ with explicit displacement bounds, exact
  time-$\pm 1$ inverse, and symplectic real time-$1$ map.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace Dynamics

section WeightedEstimates

variable {ι : Type*}

/-- Weighted supremum norm $\max(\|\theta\|/\delta_s, \|I\|/\delta_r)$ on complex phase space. -/
private noncomputable def wNorm [Fintype ι] (δr δs : ℝ)
    (p : (ι → ℂ) × (ι → ℂ)) : ℝ :=
  max (‖p.1‖ / δs) (‖p.2‖ / δr)

private lemma wNorm_nonneg [Fintype ι] {δr δs : ℝ} (hδs : 0 < δs)
    (p : (ι → ℂ) × (ι → ℂ)) :
    0 ≤ wNorm δr δs p :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) hδs.le)

private lemma wNorm_le_of_bounds [Fintype ι] {δr δs C : ℝ} (hδr : 0 < δr) (hδs : 0 < δs)
    {p : (ι → ℂ) × (ι → ℂ)} (h1 : ‖p.1‖ ≤ C * δs) (h2 : ‖p.2‖ ≤ C * δr) :
    wNorm δr δs p ≤ C :=
  max_le ((div_le_iff₀ hδs).mpr h1) ((div_le_iff₀ hδr).mpr h2)

private lemma norm_fst_le_of_wNorm [Fintype ι] (δr δs : ℝ) (hδs : 0 < δs)
    (p : (ι → ℂ) × (ι → ℂ)) : ‖p.1‖ ≤ δs * wNorm δr δs p := by
  have h := (div_le_iff₀ hδs).mp (le_max_left (‖p.1‖ / δs) (‖p.2‖ / δr))
  rwa [mul_comm] at h

private lemma norm_snd_le_of_wNorm [Fintype ι] (δr δs : ℝ) (hδr : 0 < δr)
    (p : (ι → ℂ) × (ι → ℂ)) : ‖p.2‖ ≤ δr * wNorm δr δs p := by
  have h := (div_le_iff₀ hδr).mp (le_max_right (‖p.1‖ / δs) (‖p.2‖ / δr))
  rwa [mul_comm] at h

private lemma norm_le_max_mul_wNorm [Fintype ι] {δr δs : ℝ} (hδr : 0 < δr) (hδs : 0 < δs)
    (p : (ι → ℂ) × (ι → ℂ)) : ‖p‖ ≤ max δs δr * wNorm δr δs p :=
  max_le ((norm_fst_le_of_wNorm δr δs hδs p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (wNorm_nonneg hδs p)))
    ((norm_snd_le_of_wNorm δr δs hδr p).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (wNorm_nonneg hδs p)))

private lemma wNorm_le_div_min_mul_norm [Fintype ι] {δr δs : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs)
    (p : (ι → ℂ) × (ι → ℂ)) : wNorm δr δs p ≤ ‖p‖ / min δs δr :=
  max_le (div_le_div₀ (norm_nonneg p) (le_max_left _ _) (lt_min hδs hδr) (min_le_left _ _))
    (div_le_div₀ (norm_nonneg p) (le_max_right _ _) (lt_min hδs hδr) (min_le_right _ _))

/-- Linearity of `Dynamics.complexPoisson` in the first argument on an open domain. -/
theorem complexPoisson_add [Fintype ι] {W : Set ((ι → ℂ) × (ι → ℂ))}
    {F₁ F₂ G : (ι → ℂ) × (ι → ℂ) → ℂ} (hW : IsOpen W)
    (hF₁ : DifferentiableOn ℂ F₁ W) (hF₂ : DifferentiableOn ℂ F₂ W)
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ W) :
    complexPoisson (fun w ↦ F₁ w + F₂ w) G z =
      complexPoisson F₁ G z + complexPoisson F₂ G z := by
  have hd₁ : DifferentiableAt ℂ F₁ z := hF₁.differentiableAt (hW.mem_nhds hz)
  have hd₂ : DifferentiableAt ℂ F₂ z := hF₂.differentiableAt (hW.mem_nhds hz)
  simp only [complexPoisson_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt : partialTheta (fun w ↦ F₁ w + F₂ w) j z =
      partialTheta F₁ j z + partialTheta F₂ j z := by
    simp only [partialTheta_def]
    rw [fderiv_fun_add hd₁ hd₂, add_apply]
  have hpi : partialI (fun w ↦ F₁ w + F₂ w) j z =
      partialI F₁ j z + partialI F₂ j z := by
    simp only [partialI_def]
    rw [fderiv_fun_add hd₁ hd₂, add_apply]
  rw [hpt, hpi]
  ring

private lemma norm_complexHamVF_bounds [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M)
    (hM0 : 0 ≤ M) (hδr : 0 < δr) (hδs : 0 < δs)
    {w : (ι → ℂ) × (ι → ℂ)} (hw : w ∈ complexDom G (r - δr / 2) (s - δs / 2)) :
    ‖(complexHamVF χ w).1‖ ≤ 4 * M / δr ∧
      ‖(complexHamVF χ w).2‖ ≤ 4 * M / δs := by
  have hwr : w ∈ complexDom G (r - δr / 2) s :=
    complexDom_mono Subset.rfl le_rfl (by linarith) hw
  have hws : w ∈ complexDom G r (s - δs / 2) :=
    complexDom_mono Subset.rfl (by linarith) le_rfl hw
  constructor
  · rw [complexHamVF_def, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    calc
      ‖partialI χ j w‖ ≤ 2 * M / (δr / 2) := norm_partialI_le hχ hM (half_pos hδr) hwr j
      _ = 4 * M / δr := by ring
  · rw [complexHamVF_def, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [norm_neg]
    calc
      ‖partialTheta χ j w‖ ≤ 2 * M / (δs / 2) :=
        norm_partialTheta_le hχ hM (half_pos hδs) hws j
      _ = 4 * M / δs := by ring

/-- Coordinate-split Cauchy Lipschitz bound for a scalar holomorphic function bounded by `B`
on `complexDom G (r - δr / 2) (s - δs / 2)`. -/
private lemma norm_sub_le_of_slice_bound [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs B : ℝ}
    {F : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (complexDom G (r - δr / 2) (s - δs / 2)))
    (hB : ∀ w ∈ complexDom G (r - δr / 2) (s - δs / 2), ‖F w‖ ≤ B)
    (hδr : 0 < δr) (hδs : 0 < δs)
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ complexDom G (r - δr) (s - δs))
    {w₁ w₂ : (ι → ℂ) × (ι → ℂ)}
    (hw₁ : w₁ ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4))
    (hw₂ : w₂ ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4)) :
    ‖F w₁ - F w₂‖ ≤
      (8 * B / δs) * ‖w₁.1 - w₂.1‖ + (8 * B / δr) * ‖w₁.2 - w₂.2‖ := by
  have hstrip_sub : Metric.closedBall z.1 (δs / 4) ⊆ angleStrip (s - 3 * δs / 4) := by
    have hz1 : z.1 ∈ angleStrip ((s - 3 * δs / 4) - δs / 4) := by
      have heq : (s - 3 * δs / 4) - δs / 4 = s - δs := by ring
      rw [heq]; exact hz.1
    exact closedBall_subset_angleStrip hz1
  have hact_sub : Metric.closedBall z.2 (δr / 4) ⊆ actionThick G (r - 3 * δr / 4) := by
    have hz2 : z.2 ∈ actionThick G ((r - 3 * δr / 4) - δr / 4) := by
      have heq : (r - 3 * δr / 4) - δr / 4 = r - δr := by ring
      rw [heq]; exact hz.2
    exact closedBall_subset_actionThick hz2
  let g₁ : (ι → ℂ) → ℂ := fun θ ↦ F (θ, w₁.2)
  have h1 : ‖F (w₁.1, w₁.2) - F (w₂.1, w₁.2)‖ ≤
      (8 * B / δs) * ‖w₁.1 - w₂.1‖ := by
    have hw₁2_mid : w₁.2 ∈ actionThick G (r - δr / 2) :=
      actionThick_mono Subset.rfl (by linarith) (hact_sub hw₁.2)
    have hball_sub : ∀ θ ∈ Metric.closedBall z.1 (δs / 4),
        Metric.ball θ (δs / 4) ⊆
          {u | (u, w₁.2) ∈ complexDom G (r - δr / 2) (s - δs / 2)} := by
      intro θ hθ u hu
      have hθ' : θ ∈ angleStrip ((s - δs / 2) - δs / 4) := by
        have heq : (s - δs / 2) - δs / 4 = s - 3 * δs / 4 := by ring
        rw [heq]; exact hstrip_sub hθ
      exact ⟨ball_subset_angleStrip hθ' hu, hw₁2_mid⟩
    have hg₁_diff : ∀ θ ∈ Metric.closedBall z.1 (δs / 4),
        HasFDerivWithinAt g₁ (fderiv ℂ g₁ θ) (Metric.closedBall z.1 (δs / 4)) θ := by
      intro θ hθ
      have hdiff_ball : DifferentiableOn ℂ g₁ (Metric.ball θ (δs / 4)) :=
        hF.comp (differentiableOn_id.prodMk (differentiableOn_const w₁.2)) (hball_sub θ hθ)
      exact (hdiff_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).hasFDerivAt
        |>.hasFDerivWithinAt
    have hg₁_bd : ∀ θ ∈ Metric.closedBall z.1 (δs / 4),
        ‖fderiv ℂ g₁ θ‖ ≤ 8 * B / δs := by
      intro θ hθ
      have hdiff_ball : DifferentiableOn ℂ g₁ (Metric.ball θ (δs / 4)) :=
        hF.comp (differentiableOn_id.prodMk (differentiableOn_const w₁.2)) (hball_sub θ hθ)
      have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff_ball
        (by positivity : 0 < δs / 4) fun u hu ↦ hB _ (hball_sub θ hθ hu)
      calc
        ‖fderiv ℂ g₁ θ‖ ≤ 2 * B / (δs / 4) := hcauchy
        _ = 8 * B / δs := by ring
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg₁_diff hg₁_bd
      (convex_closedBall z.1 (δs / 4)) hw₂.1 hw₁.1
  let g₂ : (ι → ℂ) → ℂ := fun I ↦ F (w₂.1, I)
  have h2 : ‖F (w₂.1, w₁.2) - F (w₂.1, w₂.2)‖ ≤
      (8 * B / δr) * ‖w₁.2 - w₂.2‖ := by
    have hw₂1_mid : w₂.1 ∈ angleStrip (s - δs / 2) :=
      angleStrip_mono (by linarith) (hstrip_sub hw₂.1)
    have hball_sub : ∀ I ∈ Metric.closedBall z.2 (δr / 4),
        Metric.ball I (δr / 4) ⊆
          {u | (w₂.1, u) ∈ complexDom G (r - δr / 2) (s - δs / 2)} := by
      intro I hI u hu
      have hI' : I ∈ actionThick G ((r - δr / 2) - δr / 4) := by
        have heq : (r - δr / 2) - δr / 4 = r - 3 * δr / 4 := by ring
        rw [heq]; exact hact_sub hI
      exact ⟨hw₂1_mid, ball_subset_actionThick hI' hu⟩
    have hg₂_diff : ∀ I ∈ Metric.closedBall z.2 (δr / 4),
        HasFDerivWithinAt g₂ (fderiv ℂ g₂ I) (Metric.closedBall z.2 (δr / 4)) I := by
      intro I hI
      have hdiff_ball : DifferentiableOn ℂ g₂ (Metric.ball I (δr / 4)) :=
        hF.comp ((differentiableOn_const w₂.1).prodMk differentiableOn_id) (hball_sub I hI)
      exact (hdiff_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).hasFDerivAt
        |>.hasFDerivWithinAt
    have hg₂_bd : ∀ I ∈ Metric.closedBall z.2 (δr / 4),
        ‖fderiv ℂ g₂ I‖ ≤ 8 * B / δr := by
      intro I hI
      have hdiff_ball : DifferentiableOn ℂ g₂ (Metric.ball I (δr / 4)) :=
        hF.comp ((differentiableOn_const w₂.1).prodMk differentiableOn_id) (hball_sub I hI)
      have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff_ball
        (by positivity : 0 < δr / 4) fun u hu ↦ hB _ (hball_sub I hI hu)
      calc
        ‖fderiv ℂ g₂ I‖ ≤ 2 * B / (δr / 4) := hcauchy
        _ = 8 * B / δr := by ring
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg₂_diff hg₂_bd
      (convex_closedBall z.2 (δr / 4)) hw₂.2 hw₁.2
  have htri := norm_add_le (F (w₁.1, w₁.2) - F (w₂.1, w₁.2))
    (F (w₂.1, w₁.2) - F (w₂.1, w₂.2))
  have heq : F w₁ - F w₂ =
      (F (w₁.1, w₁.2) - F (w₂.1, w₁.2)) + (F (w₂.1, w₁.2) - F (w₂.1, w₂.2)) := by
    ring
  rw [heq]
  linarith

private lemma wNorm_complexHamVF_sub_le [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M)
    (hM0 : 0 ≤ M) (hδr : 0 < δr) (hδs : 0 < δs)
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ complexDom G (r - δr) (s - δs))
    {w₁ w₂ : (ι → ℂ) × (ι → ℂ)}
    (hw₁ : w₁ ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4))
    (hw₂ : w₂ ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4)) :
    wNorm δr δs (complexHamVF χ w₁ - complexHamVF χ w₂) ≤
      (64 * M / (δr * δs)) * wNorm δr δs (w₁ - w₂) := by
  have hmid_open : IsOpen (complexDom G (r - δr / 2) (s - δs / 2)) := isOpen_complexDom _ _ _
  have hχ_mid : DifferentiableOn ℂ χ (complexDom G (r - δr / 2) (s - δs / 2)) :=
    hχ.mono (complexDom_mono Subset.rfl (by linarith) (by linarith))
  have h1_le : ‖(w₁ - w₂).1‖ ≤ δs * wNorm δr δs (w₁ - w₂) :=
    norm_fst_le_of_wNorm δr δs hδs (w₁ - w₂)
  have h2_le : ‖(w₁ - w₂).2‖ ≤ δr * wNorm δr δs (w₁ - w₂) :=
    norm_snd_le_of_wNorm δr δs hδr (w₁ - w₂)
  refine wNorm_le_of_bounds hδr hδs ?_ ?_
  · rw [Prod.fst_sub, complexHamVF_def, complexHamVF_def,
      pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (wNorm_nonneg hδs _))
        hδs.le)]
    intro j
    have hbd_j : ∀ w ∈ complexDom G (r - δr / 2) (s - δs / 2),
        ‖partialI χ j w‖ ≤ 4 * M / δr := fun w hw ↦
      (norm_le_pi_norm _ j).trans (norm_complexHamVF_bounds hχ hM hM0 hδr hδs hw).1
    have hsl := norm_sub_le_of_slice_bound (differentiableOn_partialI hmid_open hχ_mid j)
      hbd_j hδr hδs hz hw₁ hw₂
    calc
      ‖partialI χ j w₁ - partialI χ j w₂‖
          ≤ (8 * (4 * M / δr) / δs) * ‖w₁.1 - w₂.1‖ +
              (8 * (4 * M / δr) / δr) * ‖w₁.2 - w₂.2‖ := hsl
      _ ≤ (8 * (4 * M / δr) / δs) * (δs * wNorm δr δs (w₁ - w₂)) +
            (8 * (4 * M / δr) / δr) * (δr * wNorm δr δs (w₁ - w₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1_le (by positivity))
          (mul_le_mul_of_nonneg_left h2_le (by positivity))
      _ = (64 * M / (δr * δs)) * wNorm δr δs (w₁ - w₂) * δs := by
        field_simp [hδr.ne', hδs.ne']; ring
  · rw [Prod.snd_sub, complexHamVF_def, complexHamVF_def,
      pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (wNorm_nonneg hδs _))
        hδr.le)]
    intro j
    have hbd_j : ∀ w ∈ complexDom G (r - δr / 2) (s - δs / 2),
        ‖-partialTheta χ j w‖ ≤ 4 * M / δs := fun w hw ↦ by
      have := (norm_le_pi_norm (complexHamVF χ w).2 j).trans
        (norm_complexHamVF_bounds hχ hM hM0 hδr hδs hw).2
      simpa [complexHamVF_def] using this
    have hsl := norm_sub_le_of_slice_bound (differentiableOn_partialTheta hmid_open hχ_mid j).neg
      hbd_j hδr hδs hz hw₁ hw₂
    calc
      ‖-partialTheta χ j w₁ - -partialTheta χ j w₂‖
          ≤ (8 * (4 * M / δs) / δs) * ‖w₁.1 - w₂.1‖ +
              (8 * (4 * M / δs) / δr) * ‖w₁.2 - w₂.2‖ := hsl
      _ ≤ (8 * (4 * M / δs) / δs) * (δs * wNorm δr δs (w₁ - w₂)) +
            (8 * (4 * M / δs) / δr) * (δr * wNorm δr δs (w₁ - w₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1_le (by positivity))
          (mul_le_mul_of_nonneg_left h2_le (by positivity))
      _ = (64 * M / (δr * δs)) * wNorm δr δs (w₁ - w₂) * δr := by
        field_simp [hδr.ne', hδs.ne']; ring

end WeightedEstimates

section IntegralRegularity

/-- Joint continuity of $(t, z) \mapsto \int_0^t F(\tau, z)\,d\tau$ for a bounded jointly
continuous integrand on a compact time interval times an open domain. -/
private lemma continuousOn_intervalIntegral
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b B : ℝ} {U : Set V} {F : ℝ → V → E}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hU : IsOpen U) (hB0 : 0 ≤ B)
    (hcont : ContinuousOn (fun p : ℝ × V ↦ F p.1 p.2) (Set.Icc a b ×ˢ U))
    (hB : ∀ τ ∈ Set.Icc a b, ∀ z ∈ U, ‖F τ z‖ ≤ B) :
    ContinuousOn (fun p : ℝ × V ↦ ∫ τ in (0 : ℝ)..p.1, F τ p.2)
      (Set.Icc a b ×ˢ U) := by
  intro ⟨t₀, z₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hp₀.2
  have hρ : 0 < R / 2 := half_pos hR
  have hcl_sub : Metric.closedBall z₀ (R / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hcomp : IsCompact (Set.Icc a b ×ˢ Metric.closedBall z₀ (R / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall z₀ (R / 2))
  have huc : UniformContinuousOn (fun p : ℝ × V ↦ F p.1 p.2)
      (Set.Icc a b ×ˢ Metric.closedBall z₀ (R / 2)) :=
    hcomp.uniformContinuousOn_of_continuous (hcont.mono (Set.prod_mono Subset.rfl hcl_sub))
  have hε₂ : 0 < ε / (2 * (|t₀| + 1)) := by positivity
  obtain ⟨η, hη, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (|t₀| + 1))) hε₂
  let δ : ℝ := min (R / 2) (min η (ε / (2 * (B + 1))))
  have hδ : 0 < δ := lt_min hρ (lt_min hη (by positivity))
  refine ⟨δ, hδ, fun ⟨t, z⟩ hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using hdist.1
  have hz_dist : dist z z₀ < δ := hdist.2
  have hz_cl : z ∈ Metric.closedBall z₀ (R / 2) :=
    Metric.mem_closedBall.mpr (hz_dist.le.trans (min_le_left _ _))
  have hz₀_cl : z₀ ∈ Metric.closedBall z₀ (R / 2) := Metric.mem_closedBall_self hρ.le
  have hint : ∀ (u v : ℝ) (w : V), u ∈ Set.Icc a b → v ∈ Set.Icc a b → w ∈ U →
      IntervalIntegrable (fun τ ↦ F τ w) MeasureTheory.volume u v := by
    intro u v w hu hv hw
    refine ContinuousOn.intervalIntegrable ?_
    have hsub : Set.uIcc u v ⊆ Set.Icc a b := Set.uIcc_subset_Icc hu hv
    exact (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun τ hτ ↦ ⟨hsub hτ, hw⟩))
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha, hb⟩
  have hsplit : (∫ τ in (0 : ℝ)..t, F τ z) - (∫ τ in (0 : ℝ)..t₀, F τ z₀) =
      (∫ τ in t₀..t, F τ z) + ∫ τ in (0 : ℝ)..t₀, (F τ z - F τ z₀) := by
    have h1 := intervalIntegral.integral_interval_sub_left
      (hint 0 t z h0_mem hp.1 hp.2) (hint 0 t₀ z h0_mem hp₀.1 hp.2)
    have h2 := intervalIntegral.integral_sub
      (hint 0 t₀ z h0_mem hp₀.1 hp.2) (hint 0 t₀ z₀ h0_mem hp₀.1 hp₀.2)
    rw [← h1, h2]
    abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ τ in t₀..t, F τ z‖ ≤ B * |t - t₀| := by
    have hsub : Set.uIoc t₀ t ⊆ Set.Icc a b :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hp₀.1 hp.1)
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hB τ (hsub hτ) z hp.2
  have hterm2 : ‖∫ τ in (0 : ℝ)..t₀, (F τ z - F τ z₀)‖ ≤
      (ε / (2 * (|t₀| + 1))) * |t₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc a b :=
      Set.uIcc_subset_Icc h0_mem hp₀.1 (Set.uIoc_subset_uIcc hτ)
    have hdp : dist (τ, z) (τ, z₀) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hlt := hη_uc (τ, z) ⟨hτ_mem, hz_cl⟩ (τ, z₀) ⟨hτ_mem, hz₀_cl⟩ hdp
    exact (by simpa [dist_eq_norm] using hlt :
      ‖F τ z - F τ z₀‖ < ε / (2 * (|t₀| + 1))).le
  have h1_lt : B * |t - t₀| < ε / 2 := by
    have ht_lt : |t - t₀| < ε / (2 * (B + 1)) :=
      ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc
      B * |t - t₀| ≤ (B + 1) * |t - t₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = ε / 2 := by field_simp
  have h2_lt : (ε / (2 * (|t₀| + 1))) * |t₀ - 0| < ε / 2 := by
    rw [sub_zero]
    have hlt : |t₀| < |t₀| + 1 := by linarith
    calc
      (ε / (2 * (|t₀| + 1))) * |t₀| < (ε / (2 * (|t₀| + 1))) * (|t₀| + 1) :=
        mul_lt_mul_of_pos_left hlt hε₂
      _ = ε / 2 := by field_simp
  have htri := norm_add_le (∫ τ in t₀..t, F τ z)
    (∫ τ in (0 : ℝ)..t₀, (F τ z - F τ z₀))
  linarith

/-- Holomorphicity of a parameterized interval integral $z \mapsto \int_0^t F(\tau, z)\,d\tau$
proved via uniform convergence of left Riemann sums on compact balls and
`TendstoUniformlyOn.differentiableOn`. -/
private lemma differentiableOn_intervalIntegral
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {t : ℝ} {U : Set V} {F : ℝ → V → E} (hU : IsOpen U)
    (hcont : ContinuousOn (fun p : ℝ × V ↦ F p.1 p.2) (Set.uIcc 0 t ×ˢ U))
    (hdiff : ∀ τ ∈ Set.uIcc 0 t, DifferentiableOn ℂ (F τ) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ τ in (0 : ℝ)..t, F τ z) U := by
  by_cases ht : t = 0
  · subst ht; simp
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  have hρ : 0 < R / 2 := half_pos hR
  have hcl_sub : Metric.closedBall x (R / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  let a : ℕ → ℕ → ℝ := fun N k ↦ t * ((k : ℝ) / ((N + 1 : ℕ) : ℝ))
  let Rsum : ℕ → V → E := fun N z ↦
    ∑ k ∈ Finset.range (N + 1), ((t / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) • F (a N k) z
  have ha_mem : ∀ N k, k ≤ N + 1 → a N k ∈ Set.uIcc 0 t := by
    intro N k hk
    have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h0 : 0 ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
    have h1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast hk
    dsimp only [a]
    rcases le_total 0 t with ht0 | ht0
    · rw [Set.uIcc_of_le ht0]; exact ⟨mul_nonneg ht0 h0, by nlinarith⟩
    · rw [Set.uIcc_of_ge ht0]; exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg ht0 h0⟩
  have hRsum_diff : ∀ N : ℕ, DifferentiableOn ℂ (Rsum N) (Metric.ball x (R / 2)) := by
    intro N
    refine DifferentiableOn.fun_sum fun k hk ↦ ?_
    have hk_le : k ≤ N + 1 := (Finset.mem_range.mp hk).le
    have hsub_ball : Metric.ball x (R / 2) ⊆ U := Metric.ball_subset_closedBall.trans hcl_sub
    exact ((hdiff (a N k) (ha_mem N k hk_le)).mono hsub_ball).const_smul _
  have hcomp : IsCompact (Set.uIcc 0 t ×ˢ Metric.closedBall x (R / 2)) :=
    isCompact_uIcc.prod (isCompact_closedBall x (R / 2))
  have huc : UniformContinuousOn (fun p : ℝ × V ↦ F p.1 p.2)
      (Set.uIcc 0 t ×ˢ Metric.closedBall x (R / 2)) :=
    hcomp.uniformContinuousOn_of_continuous (hcont.mono (Set.prod_mono Subset.rfl hcl_sub))
  have hunif : TendstoUniformlyOn Rsum (fun z ↦ ∫ τ in (0 : ℝ)..t, F τ z)
      atTop (Metric.ball x (R / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (ε / (2 * |t|)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t| / δ)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
    have hz_cl : z ∈ Metric.closedBall x (R / 2) := Metric.ball_subset_closedBall hz
    have hz_U : z ∈ U := hcl_sub hz_cl
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hstep_lt : |t| / ((N + 1 : ℕ) : ℝ) < δ := by
      have hgt : |t| / δ < ((N + 1 : ℕ) : ℝ) := by
        have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hδ).mp hgt
      linarith
    have ha_diff : ∀ k, a N (k + 1) - a N k = t / ((N + 1 : ℕ) : ℝ) := fun k ↦ by
      dsimp only [a]; push_cast; ring
    have hint_k : ∀ k < N + 1, IntervalIntegrable (fun τ ↦ F τ z)
        MeasureTheory.volume (a N k) (a N (k + 1)) := by
      intro k hk
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.uIcc (a N k) (a N (k + 1)) ⊆ Set.uIcc 0 t :=
        Set.uIcc_subset_uIcc (ha_mem N k hk.le) (ha_mem N (k + 1) hk)
      exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun τ hτ ↦ ⟨hsub hτ, hz_U⟩)
    have hsum_int : ∫ τ in (0 : ℝ)..t, F τ z =
        ∑ k ∈ Finset.range (N + 1), ∫ τ in a N k..a N (k + 1), F τ z := by
      have h0 : a N 0 = 0 := by simp [a]
      have h1 : a N (N + 1) = t := by dsimp only [a]; field_simp [hN_pos.ne']
      rw [← h0, ← h1]
      exact (intervalIntegral.sum_integral_adjacent_intervals hint_k).symm
    have hRsum_int : Rsum N z =
        ∑ k ∈ Finset.range (N + 1), ∫ _τ in a N k..a N (k + 1), F (a N k) z := by
      dsimp only [Rsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, ha_diff k]
      exact (algebraMap_smul ℂ (t / ((N + 1 : ℕ) : ℝ)) (F (a N k) z)).symm
    rw [dist_eq_norm, hsum_int, hRsum_int, ← Finset.sum_sub_distrib]
    have hsub_sum : (∑ k ∈ Finset.range (N + 1),
        ((∫ τ in a N k..a N (k + 1), F τ z) - ∫ _τ in a N k..a N (k + 1), F (a N k) z)) =
        ∑ k ∈ Finset.range (N + 1), ∫ τ in a N k..a N (k + 1), (F τ z - F (a N k) z) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact (intervalIntegral.integral_sub (hint_k k (Finset.mem_range.mp hk))
        intervalIntegrable_const).symm
    rw [hsub_sum]
    calc
      ‖∑ k ∈ Finset.range (N + 1), ∫ τ in a N k..a N (k + 1), (F τ z - F (a N k) z)‖
          ≤ ∑ k ∈ Finset.range (N + 1),
              ‖∫ τ in a N k..a N (k + 1), (F τ z - F (a N k) z)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (ε / (2 * |t|)) * |t / ((N + 1 : ℕ) : ℝ)| := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < N + 1 := Finset.mem_range.mp hk
        rw [← ha_diff k]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        have hτ_uIcc : τ ∈ Set.uIcc (a N k) (a N (k + 1)) := Set.uIoc_subset_uIcc hτ
        have hτ_mem : τ ∈ Set.uIcc 0 t :=
          Set.uIcc_subset_uIcc (ha_mem N k hk_lt.le) (ha_mem N (k + 1) hk_lt) hτ_uIcc
        have hdist_τ : dist (τ, z) (a N k, z) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have habs : |τ - a N k| ≤ |a N (k + 1) - a N k| := by
            rcases le_total (a N k) (a N (k + 1)) with hle | hle
            · rw [Set.uIcc_of_le hle] at hτ_uIcc
              rw [abs_of_nonneg (sub_nonneg.mpr hτ_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hτ_uIcc.2]
            · rw [Set.uIcc_of_ge hle] at hτ_uIcc
              rw [abs_of_nonpos (sub_nonpos.mpr hτ_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hτ_uIcc.1]
          rw [ha_diff k, abs_div, abs_of_pos hN_pos] at habs
          exact habs.trans_lt hstep_lt
        have hlt :=
          hδ_uc (τ, z) ⟨hτ_mem, hz_cl⟩ (a N k, z) ⟨ha_mem N k hk_lt.le, hz_cl⟩ hdist_τ
        exact (by simpa [dist_eq_norm] using hlt : ‖F τ z - F (a N k) z‖ < ε / (2 * |t|)).le
      _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_div, abs_of_pos hN_pos]
        field_simp [ht_pos.ne', hN_pos.ne']
      _ < ε := half_lt_self hε
  have hdiff_ball : DifferentiableOn ℂ (fun z ↦ ∫ τ in (0 : ℝ)..t, F τ z)
      (Metric.ball x (R / 2)) :=
    hunif.differentiableOn (Filter.Eventually.of_forall hRsum_diff) Metric.isOpen_ball
  exact (hdiff_ball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).differentiableWithinAt

/-- Complex conjugation on $(\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})$ as a continuous
$\mathbb{R}$-linear map. -/
private noncomputable def starPhaseCLM {ι : Type*} [Fintype ι] :
    ((ι → ℂ) × (ι → ℂ)) →L[ℝ] ((ι → ℂ) × (ι → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, star_smul, star_trivial] }
    1 (fun z ↦ by rw [one_mul]; exact (norm_star z).le)

private lemma star_intervalIntegral_phase {ι : Type*} [Fintype ι] {a b : ℝ}
    {f : ℝ → (ι → ℂ) × (ι → ℂ)}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    star (∫ τ in a..b, f τ) = ∫ τ in a..b, star (f τ) :=
  ((starPhaseCLM (ι := ι)).intervalIntegral_comp_comm hf).symm

private lemma wNorm_intervalIntegral_le {ι : Type*} [Fintype ι] {δr δs C a b : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs)
    {f : ℝ → (ι → ℂ) × (ι → ℂ)}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hbd : ∀ τ ∈ Set.uIoc a b, wNorm δr δs (f τ) ≤ C) :
    wNorm δr δs (∫ τ in a..b, f τ) ≤ |b - a| * C := by
  refine wNorm_le_of_bounds hδr hδs ?_ ?_
  · have hfst : (∫ τ in a..b, f τ).1 = ∫ τ in a..b, (f τ).1 :=
      ((ContinuousLinearMap.fst ℝ (ι → ℂ) (ι → ℂ)).intervalIntegral_comp_comm hf).symm
    rw [hfst]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := δs * C)
      fun τ hτ ↦ (norm_fst_le_of_wNorm δr δs hδs (f τ)).trans
        (mul_le_mul_of_nonneg_left (hbd τ hτ) hδs.le)
    linarith
  · have hsnd : (∫ τ in a..b, f τ).2 = ∫ τ in a..b, (f τ).2 :=
      ((ContinuousLinearMap.snd ℝ (ι → ℂ) (ι → ℂ)).intervalIntegral_comp_comm hf).symm
    rw [hsnd]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := δr * C)
      fun τ hτ ↦ (norm_snd_le_of_wNorm δr δs hδr (f τ)).trans
        (mul_le_mul_of_nonneg_left (hbd τ hτ) hδr.le)
    linarith

end IntegralRegularity

section PicardFlow

variable {ι : Type*}

/-- Picard iterates for a complex vector field `v` starting at `Φ₀(t, z) = z`. -/
private noncomputable def picardIter [Fintype ι]
    (v : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ)) :
    ℕ → ℝ → (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ)
  | 0, _, z => z
  | n + 1, t, z => z + ∫ τ in (0 : ℝ)..t, v (picardIter v n τ z)

private lemma sqrt_card_le_card_add_one [Fintype ι] :
    Real.sqrt (Fintype.card ι) ≤ (Fintype.card ι : ℝ) + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

private lemma closedBall_prod_subset_complexDom [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs : ℝ}
    {z : (ι → ℂ) × (ι → ℂ)} (hz : z ∈ complexDom G (r - δr) (s - δs)) :
    Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) ⊆
      complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4) := by
  intro w hw
  have hz1 : z.1 ∈ angleStrip ((s - 3 * δs / 4) - δs / 4) := by
    have heq : (s - 3 * δs / 4) - δs / 4 = s - δs := by ring
    rw [heq]; exact hz.1
  have hz2 : z.2 ∈ actionThick G ((r - 3 * δr / 4) - δr / 4) := by
    have heq : (r - 3 * δr / 4) - δr / 4 = r - δr := by ring
    rw [heq]; exact hz.2
  exact ⟨closedBall_subset_angleStrip hz1 hw.1, closedBall_subset_actionThick hz2 hw.2⟩

private lemma disp_bounds_sixteenth [Fintype ι]
    {δr δs M t : ℝ} (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M)
    (h192 : 192 * M ≤ δr * δs) (ht : t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2))
    {w z : (ι → ℂ) × (ι → ℂ)}
    (hd : ‖w.1 - z.1‖ ≤ |t| * (4 * M / δr) ∧ ‖w.2 - z.2‖ ≤ |t| * (4 * M / δs)) :
    (‖w.1 - z.1‖ ≤ δs / 16 ∧ ‖w.2 - z.2‖ ≤ δr / 16) ∧
      w ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) := by
  have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr ht
  have h1 : 4 * M / δr ≤ δs / 48 := by rw [div_le_iff₀ hδr]; linarith
  have h2 : 4 * M / δs ≤ δr / 48 := by rw [div_le_iff₀ hδs]; linarith
  have hm1 := mul_le_mul ht_abs h1 (by positivity) (by norm_num)
  have hm2 := mul_le_mul ht_abs h2 (by positivity) (by norm_num)
  exact ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩,
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hd.1]),
     Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hd.2])⟩⟩

/-- Regularity, ball containment, and uniform Cauchy rate for the Picard iterates of
`complexHamVF χ`. -/
private lemma picard_iter_bounds [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M)
    (h192 : 192 * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M) :
    (∀ n : ℕ,
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        wNorm δr δs (picardIter (complexHamVF χ) n t z - z) ≤ |t| * (4 * M / (δr * δs)) ∧
        picardIter (complexHamVF χ) n t z ∈
          Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4)) ∧
      ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦
          picardIter (complexHamVF χ) n p.1 p.2)
        (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
        DifferentiableOn ℂ (picardIter (complexHamVF χ) n t)
          (complexDom G (r - δr) (s - δs)))) ∧
    (∀ m n : ℕ, m ≤ n →
      ∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        ‖picardIter (complexHamVF χ) n t z - picardIter (complexHamVF χ) m t z‖ ≤
          max δs δr * ((1 / 2 : ℝ) ^ m * (1 / 16))) := by
  let v : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ) := complexHamVF χ
  let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in : Set ((ι → ℂ) × (ι → ℂ)) := complexDom G (r - δr) (s - δs)
  let W_q : Set ((ι → ℂ) × (ι → ℂ)) := complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4)
  let W_mid : Set ((ι → ℂ) × (ι → ℂ)) := complexDom G (r - δr / 2) (s - δs / 2)
  have hW_in_open : IsOpen W_in := isOpen_complexDom _ _ _
  have hW_mid_open : IsOpen W_mid := isOpen_complexDom _ _ _
  have hv_diff : DifferentiableOn ℂ v W_mid :=
    differentiableOn_complexHamVF hW_mid_open
      (hχ.mono (complexDom_mono Subset.rfl (by linarith) (by linarith)))
  have hv_bd_w : ∀ w ∈ W_mid, wNorm δr δs (v w) ≤ 4 * M / (δr * δs) := by
    intro w hw
    have hb := norm_complexHamVF_bounds hχ hM hM0 hδr hδs hw
    refine wNorm_le_of_bounds hδr hδs ?_ ?_
    · calc
        ‖(v w).1‖ ≤ 4 * M / δr := hb.1
        _ = 4 * M / (δr * δs) * δs := by field_simp [hδr.ne', hδs.ne']
    · calc
        ‖(v w).2‖ ≤ 4 * M / δs := hb.2
        _ = 4 * M / (δr * δs) * δr := by field_simp [hδr.ne', hδs.ne']
  have hv_bd_norm : ∀ w ∈ W_mid,
      ‖v w‖ ≤ max δs δr * (4 * M / (δr * δs)) := fun w hw ↦
    (norm_le_max_mul_wNorm hδr hδs (v w)).trans
      (mul_le_mul_of_nonneg_left (hv_bd_w w hw) (le_max_of_le_left hδs.le))
  have hbox_sub : ∀ z ∈ W_in,
      Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) ⊆ W_q :=
    fun _ hz ↦ closedBall_prod_subset_complexDom hz
  have hWq_sub_mid : W_q ⊆ W_mid := complexDom_mono Subset.rfl (by linarith) (by linarith)
  have hbox_mem_of_wNorm : ∀ (z w : (ι → ℂ) × (ι → ℂ)),
      wNorm δr δs (w - z) ≤ 1 / 4 →
      w ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) := by
    intro z w hw
    constructor
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_fst_le_of_wNorm δr δs hδs (w - z)
      calc
        ‖w.1 - z.1‖ ≤ δs * wNorm δr δs (w - z) := h1
        _ ≤ δs * (1 / 4) := mul_le_mul_of_nonneg_left hw hδs.le
        _ = δs / 4 := by ring
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h2 := norm_snd_le_of_wNorm δr δs hδr (w - z)
      calc
        ‖w.2 - z.2‖ ≤ δr * wNorm δr δs (w - z) := h2
        _ ≤ δr * (1 / 4) := mul_le_mul_of_nonneg_left hw hδr.le
        _ = δr / 4 := by ring
  have hpic_reg : ∀ n : ℕ,
      (∀ t ∈ J, ∀ z ∈ W_in,
        wNorm δr δs (picardIter v n t z - z) ≤ |t| * (4 * M / (δr * δs)) ∧
        picardIter v n t z ∈
          Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4)) ∧
      ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ picardIter v n p.1 p.2)
        (J ×ˢ W_in) ∧
      (∀ t ∈ J, DifferentiableOn ℂ (picardIter v n t) W_in) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t _ z _ ↦ ⟨by
          simp only [picardIter, sub_self, Prod.fst_zero, Prod.snd_zero, wNorm, norm_zero,
            zero_div, max_self]
          positivity,
        ⟨Metric.mem_closedBall_self (by positivity),
          Metric.mem_closedBall_self (by positivity)⟩⟩,
        continuous_snd.continuousOn, fun _ _ ↦ differentiableOn_id⟩
    | succ n ih =>
      obtain ⟨hmem_n, hcont_n, hdiff_n⟩ := ih
      have hv_comp_cont : ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦
          v (picardIter v n p.1 p.2)) (J ×ˢ W_in) :=
        hv_diff.continuousOn.comp hcont_n fun p hp ↦
          hWq_sub_mid (hbox_sub p.2 hp.2 (hmem_n p.1 hp.1 p.2 hp.2).2)
      have hmem_succ : ∀ t ∈ J, ∀ z ∈ W_in,
          wNorm δr δs (picardIter v (n + 1) t z - z) ≤ |t| * (4 * M / (δr * δs)) ∧
          picardIter v (n + 1) t z ∈
            Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) := by
        intro t ht z hz
        have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
        have hint : IntervalIntegrable (fun τ ↦ v (picardIter v n τ z))
            MeasureTheory.volume 0 t :=
          (hv_comp_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun τ hτ ↦ ⟨hsub hτ, hz⟩).intervalIntegrable
        have hw_le :
            wNorm δr δs (picardIter v (n + 1) t z - z) ≤ |t| * (4 * M / (δr * δs)) := by
          simp only [picardIter, add_sub_cancel_left]
          have h1 := wNorm_intervalIntegral_le hδr hδs hint fun τ hτ ↦
            hv_bd_w _ (hWq_sub_mid (hbox_sub z hz
              (hmem_n τ (hsub (Set.uIoc_subset_uIcc hτ)) z hz).2))
          simpa only [sub_zero] using h1
        have hw_quarter : wNorm δr δs (picardIter v (n + 1) t z - z) ≤ 1 / 4 := by
          have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr ht
          have h4M : 4 * M / (δr * δs) ≤ 1 / 48 := by
            rw [div_le_iff₀ (mul_pos hδr hδs)]; linarith
          calc
            wNorm δr δs (picardIter v (n + 1) t z - z)
                ≤ |t| * (4 * M / (δr * δs)) := hw_le
            _ ≤ (3 / 2) * (1 / 48) :=
              mul_le_mul ht_abs h4M (by positivity) (by norm_num)
            _ ≤ 1 / 4 := by norm_num
        exact ⟨hw_le, hbox_mem_of_wNorm z _ hw_quarter⟩
      have hcont_succ : ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦
          picardIter v (n + 1) p.1 p.2) (J ×ˢ W_in) := by
        refine continuous_snd.continuousOn.add ?_
        exact continuousOn_intervalIntegral (by norm_num) (by norm_num) hW_in_open
          (mul_nonneg (le_max_of_le_left hδs.le) (by positivity)) hv_comp_cont
          fun τ hτ z hz ↦ hv_bd_norm _ (hWq_sub_mid (hbox_sub z hz (hmem_n τ hτ z hz).2))
      have hdiff_succ : ∀ t ∈ J, DifferentiableOn ℂ (picardIter v (n + 1) t) W_in := by
        intro t ht
        have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
        refine differentiableOn_id.add (differentiableOn_intervalIntegral hW_in_open
          (hv_comp_cont.mono (Set.prod_mono hsub Subset.rfl)) fun τ hτ ↦ ?_)
        exact hv_diff.comp (hdiff_n τ (hsub hτ)) fun z hz ↦
          hWq_sub_mid (hbox_sub z hz (hmem_n τ (hsub hτ) z hz).2)
      exact ⟨hmem_succ, hcont_succ, hdiff_succ⟩
  have hstep : ∀ n : ℕ, ∀ t ∈ J, ∀ z ∈ W_in,
      wNorm δr δs (picardIter v (n + 1) t z - picardIter v n t z) ≤
        (1 / 2 : ℝ) ^ n * (1 / 32) := by
    intro n
    induction n with
    | zero =>
      intro t ht z hz
      have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr ht
      have h4M : 4 * M / (δr * δs) ≤ 1 / 48 := by
        rw [div_le_iff₀ (mul_pos hδr hδs)]; linarith
      calc
        wNorm δr δs (picardIter v 1 t z - picardIter v 0 t z)
            ≤ |t| * (4 * M / (δr * δs)) := (hpic_reg 1).1 t ht z hz |>.1
        _ ≤ (3 / 2) * (1 / 48) := mul_le_mul ht_abs h4M (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) ^ 0 * (1 / 32) := by norm_num
    | succ n ih =>
      intro t ht z hz
      have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
      have hint_k : ∀ k : ℕ, IntervalIntegrable (fun τ ↦ v (picardIter v k τ z))
          MeasureTheory.volume 0 t := fun k ↦
        (hv_diff.continuousOn.comp (hpic_reg k).2.1 (fun p hp ↦
          hWq_sub_mid (hbox_sub p.2 hp.2 ((hpic_reg k).1 p.1 hp.1 p.2 hp.2).2))
          |>.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun τ hτ ↦ ⟨hsub hτ, hz⟩)).intervalIntegrable
      have heq_sub : picardIter v (n + 2) t z - picardIter v (n + 1) t z =
          ∫ τ in (0 : ℝ)..t, (v (picardIter v (n + 1) τ z) - v (picardIter v n τ z)) := by
        simp only [picardIter, add_sub_add_left_eq_sub]
        exact (intervalIntegral.integral_sub (hint_k (n + 1)) (hint_k n)).symm
      rw [heq_sub]
      have h64 : 64 * M / (δr * δs) ≤ 1 / 3 := by
        rw [div_le_iff₀ (mul_pos hδr hδs)]; linarith
      have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr ht
      have h1 := wNorm_intervalIntegral_le hδr hδs
        (C := (64 * M / (δr * δs)) * ((1 / 2 : ℝ) ^ n * (1 / 32)))
        ((hint_k (n + 1)).sub (hint_k n)) fun τ hτ ↦ by
        have hτJ : τ ∈ J := hsub (Set.uIoc_subset_uIcc hτ)
        have hlip := wNorm_complexHamVF_sub_le hχ hM hM0 hδr hδs hz
          ((hpic_reg (n + 1)).1 τ hτJ z hz).2 ((hpic_reg n).1 τ hτJ z hz).2
        exact hlip.trans (mul_le_mul_of_nonneg_left (ih τ hτJ z hz) (by positivity))
      rw [sub_zero] at h1
      calc
        wNorm δr δs (∫ τ in (0 : ℝ)..t,
            (v (picardIter v (n + 1) τ z) - v (picardIter v n τ z)))
            ≤ |t| * ((64 * M / (δr * δs)) * ((1 / 2 : ℝ) ^ n * (1 / 32))) := h1
        _ ≤ (3 / 2) * ((1 / 3) * ((1 / 2 : ℝ) ^ n * (1 / 32))) :=
          mul_le_mul ht_abs (mul_le_mul_of_nonneg_right h64 (by positivity))
            (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * (1 / 32) := by ring
  let C_scale : ℝ := max δs δr
  have hC_pos : 0 < C_scale := lt_of_lt_of_le hδs (le_max_left _ _)
  refine ⟨hpic_reg, fun m n hmn t ht z hz ↦ ?_⟩
  have hsum : ∀ k : ℕ,
      ‖picardIter v (m + k) t z - picardIter v m t z‖ ≤
        C_scale * ((1 / 2 : ℝ) ^ m * (1 / 16) * (1 - (1 / 2 : ℝ) ^ k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hdiff_k : ‖picardIter v (m + (k + 1)) t z - picardIter v (m + k) t z‖ ≤
          C_scale * ((1 / 2 : ℝ) ^ (m + k) * (1 / 32)) := by
        have heq : m + (k + 1) = (m + k) + 1 := by omega
        rw [heq]
        exact (norm_le_max_mul_wNorm hδr hδs _).trans
          (mul_le_mul_of_nonneg_left (hstep (m + k) t ht z hz) hC_pos.le)
      have htri : ‖picardIter v (m + (k + 1)) t z - picardIter v m t z‖ ≤
          ‖picardIter v (m + (k + 1)) t z - picardIter v (m + k) t z‖ +
            ‖picardIter v (m + k) t z - picardIter v m t z‖ := by
        have heq : picardIter v (m + (k + 1)) t z - picardIter v m t z =
            (picardIter v (m + (k + 1)) t z - picardIter v (m + k) t z) +
              (picardIter v (m + k) t z - picardIter v m t z) := by abel
        rw [heq]; exact norm_add_le _ _
      have halg : C_scale * ((1 / 2 : ℝ) ^ (m + k) * (1 / 32)) +
          C_scale * ((1 / 2 : ℝ) ^ m * (1 / 16) * (1 - (1 / 2 : ℝ) ^ k)) =
          C_scale * ((1 / 2 : ℝ) ^ m * (1 / 16) * (1 - (1 / 2 : ℝ) ^ (k + 1))) := by
        rw [pow_add, pow_succ]; ring
      linarith
  have hsub := hsum (n - m)
  rw [Nat.add_sub_of_le hmn] at hsub
  have hle1 : 1 - (1 / 2 : ℝ) ^ (n - m) ≤ 1 := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n - m)]
  have hmul : (1 / 2 : ℝ) ^ m * (1 / 16) * (1 - (1 / 2 : ℝ) ^ (n - m)) ≤
      (1 / 2 : ℝ) ^ m * (1 / 16) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  exact hsub.trans (mul_le_mul_of_nonneg_left hmul hC_pos.le)

private noncomputable def picardFlow [Fintype ι] (χ : (ι → ℂ) × (ι → ℂ) → ℂ)
    (t : ℝ) (z : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  limUnder atTop (fun n ↦ picardIter (complexHamVF χ) n t z)

/-- Convergence, continuity, holomorphicity, and displacement bounds for `picardFlow χ`. -/
private lemma picard_flow_basic [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M) (h192 : 192 * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M) :
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      Tendsto (fun n ↦ picardIter (complexHamVF χ) n t z) atTop (𝓝 (picardFlow χ t z))) ∧
    TendstoUniformlyOn (fun n (p : ℝ × ((ι → ℂ) × (ι → ℂ))) ↦
        picardIter (complexHamVF χ) n p.1 p.2)
      (fun p ↦ picardFlow χ p.1 p.2) atTop
      (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)) ∧
    (∀ z ∈ complexDom G (r - δr) (s - δs), picardFlow χ 0 z = z) ∧
    ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ picardFlow χ p.1 p.2)
      (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)) ∧
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
      DifferentiableOn ℂ (picardFlow χ t) (complexDom G (r - δr) (s - δs))) ∧
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      ‖(picardFlow χ t z).1 - z.1‖ ≤ |t| * (4 * M / δr) ∧
      ‖(picardFlow χ t z).2 - z.2‖ ≤ |t| * (4 * M / δs)) ∧
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      picardFlow χ t z ∈ complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4)) := by
  let v := complexHamVF χ; let Φ := picardFlow χ
  let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in := complexDom G (r - δr) (s - δs)
  let C_scale : ℝ := max δs δr
  obtain ⟨hpic_reg, hcauchy_bound⟩ := picard_iter_bounds hδr hδs hM0 h192 hχ hM
  have htend0 :
      Tendsto (fun m : ℕ ↦ C_scale * ((1 / 2 : ℝ) ^ m * (1 / 16))) atTop (𝓝 0) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))
  have hΦ_tend : ∀ t ∈ J, ∀ z ∈ W_in,
      Tendsto (fun n ↦ picardIter v n t z) atTop (𝓝 (Φ t z)) := by
    intro t ht z hz
    have hc : CauchySeq (fun n ↦ picardIter v n t z) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hle | hle
      · rw [norm_sub_rev]; exact (hcauchy_bound m n hle t ht z hz).trans_lt (hN m hm)
      · exact (hcauchy_bound n m hle t ht z hz).trans_lt (hN n hn)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    simpa [Φ, picardFlow, v, hL.limUnder_eq] using hL
  have hΦ_unif : TendstoUniformlyOn (fun n (p : ℝ × ((ι → ℂ) × (ι → ℂ))) ↦
      picardIter v n p.1 p.2) (fun p ↦ Φ p.1 p.2) atTop (J ×ˢ W_in) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_⟩
    have hle : ‖Φ t z - picardIter v m t z‖ ≤ C_scale * ((1 / 2 : ℝ) ^ m * (1 / 16)) :=
      le_of_tendsto (((hΦ_tend t ht z hz).sub tendsto_const_nhds).norm)
        (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ hcauchy_bound m n hmn t ht z hz⟩)
    rw [dist_eq_norm]; exact lt_of_le_of_lt hle (hN m hm)
  have hΦ_zero : ∀ z ∈ W_in, Φ 0 z = z := fun z hz ↦
    tendsto_nhds_unique (hΦ_tend 0 ⟨by norm_num, by norm_num⟩ z hz) (by
      have hconst : ∀ n, picardIter v n 0 z = z := fun n ↦ by cases n <;> simp [picardIter]
      simp only [hconst]; exact tendsto_const_nhds)
  have hΦ_cont : ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ Φ p.1 p.2)
      (J ×ˢ W_in) :=
    hΦ_unif.continuousOn (Filter.Frequently.of_forall fun n ↦ (hpic_reg n).2.1)
  have hΦ_diff : ∀ t ∈ J, DifferentiableOn ℂ (Φ t) W_in := fun t ht ↦ by
    have hunif_t : TendstoUniformlyOn (fun n z ↦ picardIter v n t z) (Φ t) atTop W_in := by
      rw [Metric.tendstoUniformlyOn_iff] at hΦ_unif ⊢
      intro ε hε; filter_upwards [hΦ_unif ε hε] with n hn z hz; exact hn (t, z) ⟨ht, hz⟩
    exact hunif_t.differentiableOn (Filter.Eventually.of_forall fun n ↦ (hpic_reg n).2.2 t ht)
      (isOpen_complexDom _ _ _)
  have hΦ_disp : ∀ t ∈ J, ∀ z ∈ W_in,
      ‖(Φ t z).1 - z.1‖ ≤ |t| * (4 * M / δr) ∧
      ‖(Φ t z).2 - z.2‖ ≤ |t| * (4 * M / δs) := by
    intro t ht z hz
    refine ⟨le_of_tendsto
        ((((continuous_fst.tendsto _).comp (hΦ_tend t ht z hz)).sub tendsto_const_nhds).norm)
        (Filter.Eventually.of_forall fun n ↦ ?_),
      le_of_tendsto
        ((((continuous_snd.tendsto _).comp (hΦ_tend t ht z hz)).sub tendsto_const_nhds).norm)
        (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    · have h1 := norm_fst_le_of_wNorm δr δs hδs (picardIter v n t z - z)
      calc
        ‖(picardIter v n t z).1 - z.1‖
            ≤ δs * wNorm δr δs (picardIter v n t z - z) := h1
        _ ≤ δs * (|t| * (4 * M / (δr * δs))) :=
          mul_le_mul_of_nonneg_left ((hpic_reg n).1 t ht z hz).1 hδs.le
        _ = |t| * (4 * M / δr) := by field_simp [hδr.ne', hδs.ne']
    · have h2 := norm_snd_le_of_wNorm δr δs hδr (picardIter v n t z - z)
      calc
        ‖(picardIter v n t z).2 - z.2‖
            ≤ δr * wNorm δr δs (picardIter v n t z - z) := h2
        _ ≤ δr * (|t| * (4 * M / (δr * δs))) :=
          mul_le_mul_of_nonneg_left ((hpic_reg n).1 t ht z hz).1 hδr.le
        _ = |t| * (4 * M / δs) := by field_simp [hδr.ne', hδs.ne']
  have hΦ_Wq : ∀ t ∈ J, ∀ z ∈ W_in,
      Φ t z ∈ complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4) := fun t ht z hz ↦
    closedBall_prod_subset_complexDom hz
      (disp_bounds_sixteenth hδr hδs hM0 h192 ht (hΦ_disp t ht z hz)).2
  exact ⟨hΦ_tend, hΦ_unif, hΦ_zero, hΦ_cont, hΦ_diff, hΦ_disp, hΦ_Wq⟩

/-- Integral equation and ODE derivative of `picardFlow χ`. -/
private lemma picard_flow_deriv [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M) (h192 : 192 * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M) :
    ∀ t ∈ Set.Ioo (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      HasDerivAt (fun τ ↦ picardFlow χ τ z) (complexHamVF χ (picardFlow χ t z)) t := by
  let v := complexHamVF χ; let Φ := picardFlow χ
  let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in := complexDom G (r - δr) (s - δs)
  let W_mid := complexDom G (r - δr / 2) (s - δs / 2)
  let C_scale : ℝ := max δs δr
  have hC_pos : 0 < C_scale := lt_of_lt_of_le hδs (le_max_left _ _)
  have hv_diff : DifferentiableOn ℂ v W_mid :=
    differentiableOn_complexHamVF (isOpen_complexDom _ _ _)
      (hχ.mono (complexDom_mono Subset.rfl (by linarith) (by linarith)))
  have hWq_sub_mid : complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4) ⊆ W_mid :=
    complexDom_mono Subset.rfl (by linarith) (by linarith)
  obtain ⟨hpic_reg, _⟩ := picard_iter_bounds hδr hδs hM0 h192 hχ hM
  obtain ⟨hΦ_tend, hΦ_unif, _, hΦ_cont, _, hΦ_disp, hΦ_Wq⟩ :=
    picard_flow_basic hδr hδs hM0 h192 hχ hM
  have hv_comp_Φ : ContinuousOn
      (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ v (Φ p.1 p.2)) (J ×ˢ W_in) :=
    hv_diff.continuousOn.comp hΦ_cont fun p hp ↦ hWq_sub_mid (hΦ_Wq p.1 hp.1 p.2 hp.2)
  have hcont_v : ∀ z ∈ W_in, ContinuousOn (fun τ ↦ v (Φ τ z)) J := fun z hz ↦
    hv_comp_Φ.comp (f := fun τ : ℝ ↦ (τ, z))
      (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hz⟩
  have hΦ_int_eq : ∀ t ∈ J, ∀ z ∈ W_in,
      Φ t z = z + ∫ τ in (0 : ℝ)..t, v (Φ τ z) := by
    intro t ht z hz
    have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
    have hint_lim : IntervalIntegrable (fun τ ↦ v (Φ τ z)) MeasureTheory.volume 0 t :=
      ((hcont_v z hz).mono hsub).intervalIntegrable
    have hL_lip : ∀ τ ∈ Set.uIcc 0 t, ∀ n : ℕ,
        ‖v (picardIter v n τ z) - v (Φ τ z)‖ ≤
          C_scale * (64 * M / (δr * δs)) *
            (‖picardIter v n τ z - Φ τ z‖ / min δs δr) := by
      intro τ hτ n
      have hτJ : τ ∈ J := hsub hτ
      have hlip := wNorm_complexHamVF_sub_le hχ hM hM0 hδr hδs hz
        ((hpic_reg n).1 τ hτJ z hz).2
        (disp_bounds_sixteenth hδr hδs hM0 h192 hτJ (hΦ_disp τ hτJ z hz)).2
      have h1 := norm_le_max_mul_wNorm hδr hδs (v (picardIter v n τ z) - v (Φ τ z))
      have h2 := wNorm_le_div_min_mul_norm hδr hδs (picardIter v n τ z - Φ τ z)
      calc
        ‖v (picardIter v n τ z) - v (Φ τ z)‖
            ≤ C_scale * ((64 * M / (δr * δs)) *
                (‖picardIter v n τ z - Φ τ z‖ / min δs δr)) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC_pos.le)
        _ = C_scale * (64 * M / (δr * δs)) *
              (‖picardIter v n τ z - Φ τ z‖ / min δs δr) := by ring
    have htend_rhs : Tendsto (fun n ↦ picardIter v (n + 1) t z)
        atTop (𝓝 (z + ∫ τ in (0 : ℝ)..t, v (Φ τ z))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let K_int : ℝ := C_scale * (64 * M / (δr * δs)) / min δs δr * |t| + 1
      have hmin : 0 < min δs δr := lt_min hδs hδr
      have hK_pos : 0 < K_int := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hΦ_unif (ε / K_int) (div_pos hε hK_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hint_n : IntervalIntegrable (fun τ ↦ v (picardIter v n τ z))
          MeasureTheory.volume 0 t :=
        ((hv_diff.continuousOn.comp (hpic_reg n).2.1 (fun p hp ↦
            hWq_sub_mid (closedBall_prod_subset_complexDom hp.2
              ((hpic_reg n).1 p.1 hp.1 p.2 hp.2).2)))
          |>.comp (f := fun τ : ℝ ↦ (τ, z)) (continuousOn_id.prodMk continuousOn_const)
            (fun τ hτ ↦ ⟨hsub hτ, hz⟩)).intervalIntegrable
      rw [dist_eq_norm, picardIter, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hint_n hint_lim]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C_scale * (64 * M / (δr * δs)) * ((ε / K_int) / min δs δr)) fun τ hτ ↦ by
        have hτI : τ ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hτ
        have hdist_τ : ‖picardIter v n τ z - Φ τ z‖ < ε / K_int := by
          have := hN n hn (τ, z) ⟨hsub hτI, hz⟩; rwa [dist_comm, dist_eq_norm] at this
        exact (hL_lip τ hτI n).trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hdist_τ.le hmin.le) (by positivity))
      rw [sub_zero] at hbd
      have hmul_eq : C_scale * (64 * M / (δr * δs)) * (ε / K_int / min δs δr) * |t| =
          (C_scale * (64 * M / (δr * δs)) / min δs δr * |t|) * (ε / K_int) := by ring
      rw [hmul_eq] at hbd
      have hlt : (C_scale * (64 * M / (δr * δs)) / min δs δr * |t|) * (ε / K_int) <
          K_int * (ε / K_int) :=
        mul_lt_mul_of_pos_right (by dsimp only [K_int]; linarith) (div_pos hε hK_pos)
      have hcancel : K_int * (ε / K_int) = ε := mul_div_cancel₀ ε hK_pos.ne'
      linarith
    exact tendsto_nhds_unique ((hΦ_tend t ht z hz).comp (tendsto_add_atTop_nat 1)) htend_rhs
  intro t ht z hz
  have hsub : Set.uIcc 0 t ⊆ J :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩
  have hJ_nhds : J ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo
    ((hcont_v z hz).mono Set.Ioo_subset_Icc_self) t ht
  refine ((intervalIntegral.integral_hasDerivAt_right
    (((hcont_v z hz).mono hsub).intervalIntegrable)
    hmeas ((hcont_v z hz).continuousAt hJ_nhds)).const_add z).congr_of_eventuallyEq ?_
  filter_upwards [hJ_nhds] with τ hτ; exact hΦ_int_eq τ hτ z hz

/-- $2\pi$-periodicity and conjugation symmetry of `picardFlow χ`. -/
private lemma picard_flow_symm [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M) (h192 : 192 * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hχper : IsTwoPiPeriodicC χ (complexDom G r s))
    (hχstar : IsRealSymmC χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M) :
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      ∀ k : ι → ℤ, picardFlow χ t (z.1 + twoPiLatticeC k, z.2) =
        ((picardFlow χ t z).1 + twoPiLatticeC k, (picardFlow χ t z).2)) ∧
    (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
      picardFlow χ t (star z) = star (picardFlow χ t z)) := by
  let v := complexHamVF χ; let Φ := picardFlow χ
  let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in := complexDom G (r - δr) (s - δs)
  let W_mid := complexDom G (r - δr / 2) (s - δs / 2)
  have hv_diff : DifferentiableOn ℂ v W_mid :=
    differentiableOn_complexHamVF (isOpen_complexDom _ _ _)
      (hχ.mono (complexDom_mono Subset.rfl (by linarith) (by linarith)))
  have hWq_sub_mid : complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4) ⊆ W_mid :=
    complexDom_mono Subset.rfl (by linarith) (by linarith)
  obtain ⟨hpic_reg, _⟩ := picard_iter_bounds hδr hδs hM0 h192 hχ hM
  obtain ⟨hΦ_tend, _, _, _, _, _, _⟩ := picard_flow_basic hδr hδs hM0 h192 hχ hM
  constructor
  · have hpic_per : ∀ n : ℕ, ∀ t ∈ J, ∀ z ∈ W_in, ∀ k : ι → ℤ,
        picardIter v n t (z.1 + twoPiLatticeC k, z.2) =
          ((picardIter v n t z).1 + twoPiLatticeC k, (picardIter v n t z).2) := by
      intro n; induction n with
      | zero => intro _ _ _ _ _; rfl
      | succ n ih =>
        intro t ht z hz k
        have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
        have hint_eq : ∫ τ in (0 : ℝ)..t, v (picardIter v n τ (z.1 + twoPiLatticeC k, z.2)) =
            ∫ τ in (0 : ℝ)..t, v (picardIter v n τ z) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [ih τ (hsub hτ) z hz k]
          exact isTwoPiPeriodicC_complexHamVF hχ hχper _
            (complexDom_mono Subset.rfl (by linarith) (by linarith)
              (hWq_sub_mid (closedBall_prod_subset_complexDom hz
                ((hpic_reg n).1 τ (hsub hτ) z hz).2))) k
        simp only [picardIter, hint_eq]; ext i <;> simp [add_right_comm]
    intro t ht z hz k
    have hz' : (z.1 + twoPiLatticeC k, z.2) ∈ W_in :=
      ⟨(add_twoPiLatticeC_mem_angleStrip_iff k).mpr hz.1, hz.2⟩
    have h2 : Tendsto (fun n ↦ ((picardIter v n t z).1 + twoPiLatticeC k,
        (picardIter v n t z).2)) atTop (𝓝 ((Φ t z).1 + twoPiLatticeC k, (Φ t z).2)) :=
      (((continuous_fst.tendsto _).comp (hΦ_tend t ht z hz)).add tendsto_const_nhds).prodMk_nhds
        ((continuous_snd.tendsto _).comp (hΦ_tend t ht z hz))
    exact tendsto_nhds_unique (hΦ_tend t ht _ hz')
      (by simpa only [← hpic_per _ t ht z hz k] using h2)
  · have hpic_star : ∀ n : ℕ, ∀ t ∈ J, ∀ z ∈ W_in,
        picardIter v n t (star z) = star (picardIter v n t z) := by
      intro n; induction n with
      | zero => intro _ _ _ _; rfl
      | succ n ih =>
        intro t ht z hz
        have hsub : Set.uIcc 0 t ⊆ J := Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
        have hint : IntervalIntegrable (fun τ ↦ v (picardIter v n τ z))
            MeasureTheory.volume 0 t :=
          ((hv_diff.continuousOn.comp (hpic_reg n).2.1 (fun p hp ↦
              hWq_sub_mid (closedBall_prod_subset_complexDom hp.2
                ((hpic_reg n).1 p.1 hp.1 p.2 hp.2).2)))
            |>.comp (f := fun τ : ℝ ↦ (τ, z)) (continuousOn_id.prodMk continuousOn_const)
              (fun τ hτ ↦ ⟨hsub hτ, hz⟩)).intervalIntegrable
        have hint_eq : ∫ τ in (0 : ℝ)..t, v (picardIter v n τ (star z)) =
            star (∫ τ in (0 : ℝ)..t, v (picardIter v n τ z)) := by
          rw [star_intervalIntegral_phase hint]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [ih τ (hsub hτ) z hz]
          exact isRealSymmC_complexHamVF hχ hχstar _
            (complexDom_mono Subset.rfl (by linarith) (by linarith)
              (hWq_sub_mid (closedBall_prod_subset_complexDom hz
                ((hpic_reg n).1 τ (hsub hτ) z hz).2)))
        simp only [picardIter, hint_eq, star_add]
    intro t ht z hz
    have h2 : Tendsto (fun n ↦ star (picardIter v n t z)) atTop (𝓝 (star (Φ t z))) :=
      (continuous_star.tendsto _).comp (hΦ_tend t ht z hz)
    exact tendsto_nhds_unique (hΦ_tend t ht (star z) (star_mem_complexDom_iff.mpr hz))
      (by simpa only [← hpic_star _ t ht z hz] using h2)

/-- Exact time-$\pm 1$ inverse of the complex Hamiltonian flow on the doubly shrunk domain
`complexDom G (r - 2 * δr) (s - 2 * δs)`. -/
private lemma complex_flow_time_one_inv [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M) (h192 : 192 * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M)
    {Φ : ℝ → (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ)}
    (hΦ_zero : ∀ z ∈ complexDom G (r - δr) (s - δs), Φ 0 z = z)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ Φ p.1 p.2)
      (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)))
    (hΦ_disp : ∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
      ∀ z ∈ complexDom G (r - δr) (s - δs),
        ‖(Φ t z).1 - z.1‖ ≤ |t| * (4 * M / δr) ∧
        ‖(Φ t z).2 - z.2‖ ≤ |t| * (4 * M / δs))
    (hΦ_deriv : ∀ t ∈ Set.Ioo (-(3 / 2 : ℝ)) (3 / 2),
      ∀ z ∈ complexDom G (r - δr) (s - δs),
        HasDerivAt (fun τ ↦ Φ τ z) (complexHamVF χ (Φ t z)) t) :
    ∀ z ∈ complexDom G (r - 2 * δr) (s - 2 * δs),
      Φ (-1) (Φ 1 z) = z ∧ Φ 1 (Φ (-1) z) = z := by
  let v := complexHamVF χ; let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in := complexDom G (r - δr) (s - δs); let C_scale : ℝ := max δs δr
  have hC_pos : 0 < C_scale := lt_of_lt_of_le hδs (le_max_left _ _)
  have hΦ_box : ∀ t ∈ J, ∀ z ∈ W_in,
      Φ t z ∈ Metric.closedBall z.1 (δs / 4) ×ˢ Metric.closedBall z.2 (δr / 4) :=
    fun t ht z hz ↦ (disp_bounds_sixteenth hδr hδs hM0 h192 ht (hΦ_disp t ht z hz)).2
  intro z hz
  have hz_in : z ∈ W_in := complexDom_mono Subset.rfl (by linarith) (by linarith) hz
  have hshift_in : ∀ t ∈ J, Φ t z ∈ W_in := fun t ht ↦
    ⟨closedBall_subset_angleStrip (angleStrip_mono (by linarith) hz.1) (hΦ_box t ht z hz_in).1,
      closedBall_subset_actionThick
        (actionThick_mono Subset.rfl (by linarith) hz.2) (hΦ_box t ht z hz_in).2⟩
  have hsmall_box : ∀ t ∈ J,
      ‖(Φ t z).1 - z.1‖ ≤ δs / 16 ∧ ‖(Φ t z).2 - z.2‖ ≤ δr / 16 :=
    fun t ht ↦ (disp_bounds_sixteenth hδr hδs hM0 h192 ht (hΦ_disp t ht z hz_in)).1
  have hpair_box : ∀ s₁ ∈ J, ∀ s₂ ∈ J,
      Φ s₁ z ∈ Metric.closedBall (Φ s₂ z).1 (δs / 4) ×ˢ
        Metric.closedBall (Φ s₂ z).2 (δr / 4) := fun s₁ hs₁ s₂ hs₂ ↦ by
    have h1 := hsmall_box s₁ hs₁; have h2 := hsmall_box s₂ hs₂
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩ <;> rw [dist_eq_norm]
    · have := norm_sub_le_norm_sub_add_norm_sub (Φ s₁ z).1 z.1 (Φ s₂ z).1
      rw [norm_sub_rev z.1 (Φ s₂ z).1] at this; linarith [h1.1, h2.1]
    · have := norm_sub_le_norm_sub_add_norm_sub (Φ s₁ z).2 z.2 (Φ s₂ z).2
      rw [norm_sub_rev z.2 (Φ s₂ z).2] at this; linarith [h1.2, h2.2]
  let K_lip_r : ℝ := C_scale * (64 * M / (δr * δs)) / min δs δr
  have hK_nn : 0 ≤ K_lip_r := by have hmin : 0 < min δs δr := lt_min hδs hδr; positivity
  let K_lip : NNReal := ⟨K_lip_r, hK_nn⟩
  have hv_lip : ∀ w₀ ∈ W_in,
      LipschitzOnWith K_lip v
        (Metric.closedBall w₀.1 (δs / 4) ×ˢ Metric.closedBall w₀.2 (δr / 4)) := by
    intro w₀ hw₀; rw [lipschitzOnWith_iff_dist_le_mul]; intro w₁ hw₁ w₂ hw₂
    have h1 := norm_le_max_mul_wNorm hδr hδs (v w₁ - v w₂)
    have h2 := wNorm_complexHamVF_sub_le hχ hM hM0 hδr hδs hw₀ hw₁ hw₂
    have h3 := wNorm_le_div_min_mul_norm hδr hδs (w₁ - w₂)
    rw [dist_eq_norm, dist_eq_norm]; change ‖v w₁ - v w₂‖ ≤ K_lip_r * ‖w₁ - w₂‖
    calc
      ‖v w₁ - v w₂‖
          ≤ C_scale * ((64 * M / (δr * δs)) * (‖w₁ - w₂‖ / min δs δr)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hC_pos.le)
      _ = K_lip_r * ‖w₁ - w₂‖ := by dsimp only [K_lip_r]; ring
  constructor
  · let w₁ := Φ 1 z
    have hw₁_in : w₁ ∈ W_in := hshift_in 1 ⟨by norm_num, by norm_num⟩
    let B₁ := Metric.closedBall w₁.1 (δs / 4) ×ˢ Metric.closedBall w₁.2 (δr / 4)
    have hneg_lip : LipschitzOnWith K_lip (fun u ↦ -v u) B₁ := by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
      have hEq : -v a - -v b = -(v a - v b) := by abel
      rw [dist_eq_norm, dist_eq_norm, hEq, norm_neg]
      simpa only [dist_eq_norm] using
        lipschitzOnWith_iff_dist_le_mul.mp (hv_lip w₁ hw₁_in) a ha b hb
    have heq_on := ODE_solution_unique_of_mem_Icc
      (v := fun _ u ↦ -v u) (s := fun _ ↦ B₁) (K := K_lip)
      (a := -(1 / 4 : ℝ)) (b := 5 / 4) (t₀ := 0)
      (fun _ _ ↦ hneg_lip) ⟨by norm_num, by norm_num⟩
      (f := fun t ↦ Φ (1 - t) z) (g := fun t ↦ Φ (-t) w₁)
      (hΦ_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩, hz_in⟩)
      (fun t ht ↦ by
        have hd := (hΦ_deriv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ z hz_in).scomp t
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
        simpa [Function.comp_def, v] using hd)
      (fun t ht ↦ hpair_box (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        1 ⟨by norm_num, by norm_num⟩)
      (hΦ_cont.comp (continuous_neg.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩, hw₁_in⟩)
      (fun t ht ↦ by
        have hd :=
          (hΦ_deriv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w₁ hw₁_in).scomp t
            (hasDerivAt_neg t)
        simpa [Function.comp_def, v] using hd)
      (fun t ht ↦ hΦ_box (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w₁ hw₁_in)
      (by simp [w₁, hΦ_zero w₁ hw₁_in])
    simpa [w₁, hΦ_zero z hz_in] using (heq_on (x := 1) ⟨by norm_num, by norm_num⟩).symm
  · let w₂ := Φ (-1) z
    have hw₂_in : w₂ ∈ W_in := hshift_in (-1) ⟨by norm_num, by norm_num⟩
    let B₂ := Metric.closedBall w₂.1 (δs / 4) ×ˢ Metric.closedBall w₂.2 (δr / 4)
    have heq_on := ODE_solution_unique_of_mem_Icc
      (v := fun _ u ↦ v u) (s := fun _ ↦ B₂) (K := K_lip)
      (a := -(1 / 4 : ℝ)) (b := 5 / 4) (t₀ := 0)
      (fun _ _ ↦ hv_lip w₂ hw₂_in) ⟨by norm_num, by norm_num⟩
      (f := fun t ↦ Φ (t - 1) z) (g := fun t ↦ Φ t w₂)
      (hΦ_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩, hz_in⟩)
      (fun t ht ↦ by
        have hd := (hΦ_deriv (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz_in).scomp t
          ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ)))
        simpa [Function.comp_def, v] using hd)
      (fun t ht ↦ hpair_box (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (-1) ⟨by norm_num, by norm_num⟩)
      (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩, hw₂_in⟩)
      (fun t ht ↦ hΦ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w₂ hw₂_in)
      (fun t ht ↦ hΦ_box t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w₂ hw₂_in)
      (by simp [w₂, hΦ_zero w₂ hw₂_in])
    simpa [w₂, hΦ_zero z hz_in] using (heq_on (x := 1) ⟨by norm_num, by norm_num⟩).symm

/-- Symplecticity of the real time-$1$ map of a complex Hamiltonian flow, proved by local
agreement with the global flow of a compactly supported `C²` product bump cutoff of $\chi$. -/
private lemma complex_flow_time_one_symplectic [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs)
    (hsmall : 192 * ((Fintype.card ι : ℝ) + 1) * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hχstar : IsRealSymmC χ (complexDom G r s))
    {Φ : ℝ → (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ)}
    (hΦ_zero : ∀ z ∈ complexDom G (r - δr) (s - δs), Φ 0 z = z)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ Φ p.1 p.2)
      (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)))
    (hΦ_disp : ∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
      ∀ z ∈ complexDom G (r - δr) (s - δs),
        ‖(Φ t z).1 - z.1‖ ≤ |t| * (4 * M / δr) ∧
        ‖(Φ t z).2 - z.2‖ ≤ |t| * (4 * M / δs))
    (hΦ_deriv : ∀ t ∈ Set.Ioo (-(3 / 2 : ℝ)) (3 / 2),
      ∀ z ∈ complexDom G (r - δr) (s - δs),
        HasDerivAt (fun τ ↦ Φ τ z) (complexHamVF χ (Φ t z)) t)
    (hΦ_star : ∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
      ∀ z ∈ complexDom G (r - δr) (s - δs),
        Φ t (star z) = star (Φ t z))
    (hs_in : 0 < s - δs) (x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hx₀ : x₀.2 ∈ Metric.thickening (r - δr) G)
    (u_tan v_tan : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    TauCeti.stdSymplecticForm
      (fderiv ℝ (fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))) x₀ u_tan)
      (fderiv ℝ (fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))) x₀ v_tan) =
    TauCeti.stdSymplecticForm u_tan v_tan := by
  let v := complexHamVF χ; let J : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
  let W_in := complexDom G (r - δr) (s - δs)
  have hs_pos : 0 < s := by linarith
  obtain ⟨I₀, hI₀, hdist_x₀⟩ := Metric.mem_thickening_iff.mp hx₀
  let χ_R : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (χ (ofRealPhase x)).re
  let b_θ : ContDiffBump x₀.1 :=
    { rIn := δs / 2, rOut := δs, rIn_pos := half_pos hδs, rIn_lt_rOut := half_lt_self hδs }
  let b_I : ContDiffBump x₀.2 :=
    { rIn := δr / 2, rOut := 3 * δr / 4, rIn_pos := half_pos hδr, rIn_lt_rOut := by linarith }
  let H_cut : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ b_θ x.1 * b_I x.2 * χ_R x
  have hclI_sub :
      Metric.closedBall x₀.2 (3 * δr / 4) ⊆ Metric.thickening (r - δr / 4) G := by
    intro y hy; rw [Metric.mem_closedBall] at hy; rw [Metric.mem_thickening_iff]
    exact ⟨I₀, hI₀, by linarith [dist_triangle y x₀.2 I₀]⟩
  have hH_cut_C2 : ContDiff ℝ 2 H_cut := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y.2 ∈ Metric.thickening (r - δr / 8) G
    · have hy_dom : ofRealPhase y ∈ complexDom G r s :=
        ⟨ofRealVec_mem_angleStrip y.1 hs_pos,
          actionThick_mono Subset.rfl (by linarith)
            (ofRealVec_mem_actionThick_of_mem_thickening hy)⟩
      have hχ_at : ContDiffAt ℝ 2 χ (ofRealPhase y) :=
        ((hχ.contDiffOn_of_finiteDimensional (isOpen_complexDom G r s)).restrict_scalars ℝ
          |>.contDiffAt ((isOpen_complexDom G r s).mem_nhds hy_dom))
      have hχR_at : ContDiffAt ℝ 2 χ_R y :=
        Complex.reCLM.contDiff.contDiffAt.comp y
          (hχ_at.comp y ((ofRealPhaseCLM (ι := ι)).contDiff.contDiffAt :
            ContDiffAt ℝ 2 ofRealPhase y))
      exact ((b_θ.contDiff.comp contDiff_fst).contDiffAt.mul
        (b_I.contDiff.comp contDiff_snd).contDiffAt).mul hχR_at
    · have hnot_cl : y.2 ∉ Metric.closedBall x₀.2 (3 * δr / 4) := fun hmem ↦
        hy (Metric.thickening_mono (by linarith) G (hclI_sub hmem))
      have hev : H_cut =ᶠ[𝓝 y] 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl.preimage
          continuous_snd).mem_nhds hnot_cl] with w hw
        simp [H_cut, b_I.zero_of_le_dist (le_of_not_ge fun h ↦ hw (Metric.mem_closedBall.mpr h))]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hH_cut_supp : HasCompactSupport H_cut := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x₀.1 δs).prod (isCompact_closedBall x₀.2 (3 * δr / 4))) ?_
    intro y hy; by_contra hnot
    simp only [Set.mem_prod, not_and_or, Metric.mem_closedBall, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hy (by simp [H_cut, b_θ.zero_of_le_dist h1.le])
    · exact hy (by simp [H_cut, b_I.zero_of_le_dist h2.le])
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)
  obtain ⟨K_cut, hX_cut⟩ := ω.exists_lipschitzWith_hamiltonianVectorField hH_cut_C2 hH_cut_supp
  let Ψ_glob := ω.hamiltonianFlow H_cut hX_cut
  let V_one : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    Metric.ball x₀.1 (δs / 2) ×ˢ Metric.ball x₀.2 (δr / 2)
  have hV_one_vf : ∀ y ∈ V_one,
      ω.hamiltonianVectorField H_cut y = toRealPhase (v (ofRealPhase y)) := by
    intro y hy
    have hev_cut : H_cut =ᶠ[𝓝 y] χ_R :=
      Filter.eventually_of_mem ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hy)
        fun w hw ↦ by
          simp [H_cut, b_θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.1),
            b_I.one_of_mem_closedBall (Metric.ball_subset_closedBall hw.2)]
    rw [ω.hamiltonianVectorField_congr_of_eventuallyEq hev_cut]
    have hy_th : y.2 ∈ Metric.thickening (r - δr / 4) G :=
      hclI_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy.2))
    have hy_dom : ofRealPhase y ∈ complexDom G r s :=
      ⟨ofRealVec_mem_angleStrip y.1 hs_pos,
        actionThick_mono Subset.rfl (by linarith)
          (ofRealVec_mem_actionThick_of_mem_thickening hy_th)⟩
    have hev_χ : ∀ᶠ w in 𝓝 y, χ (ofRealPhase w) = (χ_R w : ℂ) := by
      filter_upwards [((isOpen_complexDom G r s).preimage
        continuous_ofRealPhase).mem_nhds hy_dom] with w hw
      have hst : star (χ (ofRealPhase w)) = χ (ofRealPhase w) := by
        have := hχstar (ofRealPhase w) hw; rw [star_ofRealPhase] at this; exact this.symm
      exact Complex.ext rfl (by simp [χ_R, Complex.conj_eq_iff_im.mp hst])
    exact (hamiltonianVectorField_eq_toRealPhase_complexHamVF (isOpen_complexDom G r s)
      (fun _ ↦ star_mem_complexDom_iff) hχ hχstar hy_dom hev_χ).1
  let ρ₁ : ℝ := min (δr / 8) ((r - δr - dist x₀.2 I₀) / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min (by positivity) (by linarith)
  let N : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    Metric.ball x₀.1 (δs / 8) ×ˢ Metric.ball x₀.2 ρ₁
  have hagree : ∀ x ∈ N, toRealPhase (Φ 1 (ofRealPhase x)) = Ψ_glob 1 x := by
    intro x hx
    have hx_th : x.2 ∈ Metric.thickening (r - δr) G := by
      rw [Metric.mem_thickening_iff]
      have hdx : dist x.2 x₀.2 < (r - δr - dist x₀.2 I₀) / 2 :=
        (Metric.mem_ball.mp hx.2).trans_le (min_le_right _ _)
      exact ⟨I₀, hI₀, by linarith [dist_triangle x.2 x₀.2 I₀]⟩
    have hx_in : ofRealPhase x ∈ W_in :=
      ⟨ofRealVec_mem_angleStrip x.1 hs_in, ofRealVec_mem_actionThick_of_mem_thickening hx_th⟩
    let Φ_R : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
      fun t ↦ toRealPhase (Φ t (ofRealPhase x))
    have hreal_eq : ∀ t ∈ J, ofRealPhase (Φ_R t) = Φ t (ofRealPhase x) := fun t ht ↦
      ofRealPhase_toRealPhase_of_star_eq
        (by rw [← hΦ_star t ht (ofRealPhase x) hx_in, star_ofRealPhase])
    have hΦ_R_Vone : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4), Φ_R t ∈ V_one := by
      intro t ht
      have htJ : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd := hΦ_disp t htJ (ofRealPhase x) hx_in
      have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr htJ
      have hsqrt : Real.sqrt (Fintype.card ι) ≤ (Fintype.card ι : ℝ) + 1 :=
        sqrt_card_le_card_add_one
      have hdisp1 : ‖(Φ_R t).1 - x.1‖ ≤ δs / 32 := by
        have hsub_eq : (Φ_R t).1 - x.1 =
            toRealVec ((Φ t (ofRealPhase x)).1 - ofRealVecN x.1) := by simp [Φ_R]
        have hbd1 : ((Fintype.card ι : ℝ) + 1) * (4 * M / δr) ≤ δs / 48 := by
          rw [mul_div_assoc', div_le_iff₀ hδr]; linarith
        rw [hsub_eq]
        exact (norm_toRealVec_le _).trans ((mul_le_mul hsqrt hd.1 (norm_nonneg _)
          (by positivity)).trans (by nlinarith [abs_nonneg t]))
      have hdisp2 : ‖(Φ_R t).2 - x.2‖ ≤ δr / 32 := by
        have hsub_eq : (Φ_R t).2 - x.2 =
            toRealVec ((Φ t (ofRealPhase x)).2 - ofRealVecN x.2) := by simp [Φ_R]
        have hbd2 : ((Fintype.card ι : ℝ) + 1) * (4 * M / δs) ≤ δr / 48 := by
          rw [mul_div_assoc', div_le_iff₀ hδs]; linarith
        rw [hsub_eq]
        exact (norm_toRealVec_le _).trans ((mul_le_mul hsqrt hd.2 (norm_nonneg _)
          (by positivity)).trans (by nlinarith [abs_nonneg t]))
      have hx1_lt : dist x.1 x₀.1 < δs / 8 := Metric.mem_ball.mp hx.1
      have hx2_lt : dist x.2 x₀.2 < δr / 8 :=
        (Metric.mem_ball.mp hx.2).trans_le (min_le_left _ _)
      exact ⟨Metric.mem_ball.mpr (by
          have := dist_triangle (Φ_R t).1 x.1 x₀.1
          rw [dist_eq_norm (Φ_R t).1 x.1] at this; linarith),
        Metric.mem_ball.mpr (by
          have := dist_triangle (Φ_R t).2 x.2 x₀.2
          rw [dist_eq_norm (Φ_R t).2 x.2] at this; linarith)⟩
    have heq_on := ODE_solution_unique_of_mem_Icc
      (v := fun _ y ↦ ω.hamiltonianVectorField H_cut y) (s := fun _ ↦ Set.univ) (K := K_cut)
      (a := -(1 / 4 : ℝ)) (b := 5 / 4) (t₀ := 0)
      (fun _ _ ↦ hX_cut.lipschitzOnWith) ⟨by norm_num, by norm_num⟩
      (f := Φ_R) (g := fun t ↦ Ψ_glob t x)
      (toRealPhaseCLM.continuous.comp_continuousOn
        (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩, hx_in⟩))
      (fun t ht ↦ by
        have htJ : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hd := toRealPhaseCLM.hasFDerivAt.comp_hasDerivAt t
          (hΦ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (ofRealPhase x) hx_in)
        have hvf := hV_one_vf (Φ_R t) (hΦ_R_Vone t ⟨ht.1.le, ht.2.le⟩)
        rw [hreal_eq t htJ] at hvf
        simpa only [Φ_R, Function.comp_def, toRealPhaseCLM_apply, hvf] using hd)
      (fun _ _ ↦ Set.mem_univ _)
      (fun t _ ↦
        (ω.hasDerivAt_hamiltonianFlow H_cut hX_cut x t).continuousAt.continuousWithinAt)
      (fun t _ ↦ ω.hasDerivAt_hamiltonianFlow H_cut hX_cut x t)
      (fun _ _ ↦ Set.mem_univ _)
      (by simp [Φ_R, hΦ_zero (ofRealPhase x) hx_in, Ψ_glob])
    exact heq_on (x := 1) ⟨by norm_num, by norm_num⟩
  have hev_φ : (fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))) =ᶠ[𝓝 x₀]
      (fun x ↦ Ψ_glob 1 x) :=
    Filter.eventually_of_mem
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self hρ₁_pos⟩)
      hagree
  rw [hev_φ.fderiv_eq]
  exact ω.apply_fderiv_hamiltonianFlow H_cut hX_cut hH_cut_C2 1 x₀ u_tan v_tan

/-- **Complex Hamiltonian flow and real symplecticity**: under the weighted smallness condition
$192 (|\iota| + 1) M \le \delta_r \delta_s$, the Hamiltonian vector field of $\chi$ generates a
holomorphic, $2\pi$-periodic, conjugation-symmetric flow $\Phi(t, z)$ for
$t \in [-3/2, 3/2]$ and $z \in \mathrm{complexDom}\,G\,(r - \delta_r)\,(s - \delta_s)$ with
explicit displacement bounds, exact time-$\pm 1$ inverse on
$\mathrm{complexDom}\,G\,(r - 2\delta_r)\,(s - 2\delta_s)$, and symplectic real time-$1$ map. -/
theorem exists_complex_hamiltonian_flow [Fintype ι]
    {G : Set (EuclideanSpace ℝ ι)} {r s δr δs M : ℝ}
    (hδr : 0 < δr) (hδs : 0 < δs) (hM0 : 0 ≤ M)
    (hsmall : 192 * ((Fintype.card ι : ℝ) + 1) * M ≤ δr * δs)
    {χ : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hχ : DifferentiableOn ℂ χ (complexDom G r s))
    (hχper : IsTwoPiPeriodicC χ (complexDom G r s))
    (hχstar : IsRealSymmC χ (complexDom G r s))
    (hM : ∀ w ∈ complexDom G r s, ‖χ w‖ ≤ M) :
    ∃ Φ : ℝ → (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ),
      (∀ z ∈ complexDom G (r - δr) (s - δs), Φ 0 z = z) ∧
      ContinuousOn (fun p : ℝ × ((ι → ℂ) × (ι → ℂ)) ↦ Φ p.1 p.2)
        (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ complexDom G (r - δr) (s - δs)) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2),
        DifferentiableOn ℂ (Φ t) (complexDom G (r - δr) (s - δs))) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        ‖(Φ t z).1 - z.1‖ ≤ |t| * (4 * M / δr) ∧
        ‖(Φ t z).2 - z.2‖ ≤ |t| * (4 * M / δs)) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        Φ t z ∈ complexDom G (r - 3 * δr / 4) (s - 3 * δs / 4)) ∧
      (∀ t ∈ Set.Ioo (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        HasDerivAt (fun τ ↦ Φ τ z) (complexHamVF χ (Φ t z)) t) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        ∀ k : ι → ℤ,
          Φ t (z.1 + twoPiLatticeC k, z.2) = ((Φ t z).1 + twoPiLatticeC k, (Φ t z).2)) ∧
      (∀ t ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), ∀ z ∈ complexDom G (r - δr) (s - δs),
        Φ t (star z) = star (Φ t z)) ∧
      (∀ z ∈ complexDom G (r - 2 * δr) (s - 2 * δs),
        Φ (-1) (Φ 1 z) = z ∧ Φ 1 (Φ (-1) z) = z) ∧
      (0 < s - δs → ∀ x₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        x₀.2 ∈ Metric.thickening (r - δr) G →
        ∀ u v,
          TauCeti.stdSymplecticForm
            (fderiv ℝ (fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))) x₀ u)
            (fderiv ℝ (fun x ↦ toRealPhase (Φ 1 (ofRealPhase x))) x₀ v) =
          TauCeti.stdSymplecticForm u v) := by
  have h192 : 192 * M ≤ δr * δs := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨_, _, hΦ_zero, hΦ_cont, hΦ_diff, hΦ_disp, hΦ_Wq⟩ :=
    picard_flow_basic hδr hδs hM0 h192 hχ hM
  have hΦ_deriv := picard_flow_deriv hδr hδs hM0 h192 hχ hM
  obtain ⟨hΦ_per, hΦ_star⟩ := picard_flow_symm hδr hδs hM0 h192 hχ hχper hχstar hM
  exact ⟨picardFlow χ, hΦ_zero, hΦ_cont, hΦ_diff, hΦ_disp, hΦ_Wq,
    hΦ_deriv, hΦ_per, hΦ_star,
    complex_flow_time_one_inv hδr hδs hM0 h192 hχ hM hΦ_zero hΦ_cont hΦ_disp hΦ_deriv,
    fun hs_in x₀ hx₀ u v ↦ complex_flow_time_one_symplectic hδr hδs hsmall hχ hχstar
      hΦ_zero hΦ_cont hΦ_disp hΦ_deriv hΦ_star hs_in x₀ hx₀ u v⟩
end PicardFlow
end Dynamics

