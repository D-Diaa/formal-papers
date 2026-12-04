/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.HybridControl.Bellman

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Barles Comparison Principle and Uniqueness for the Hybrid Bellman QVI

This module establishes the Barles-type viscosity comparison principle and value-function
uniqueness theorem for the discounted infinite-horizon hybrid Bellman quasi-variational
inequality (QVI) on finite-dimensional real inner product spaces with finite mode sets,
together with concrete non-vacuity and active-switching witnesses on `EuclideanSpace ℝ (Fin 1)`,
all proved under standard Lean axioms.

## Main results

* `PaperLib.Optimization.Control.HybridControl.le_of_isQVISubsol_isQVISupersol`: Barles-type
  QVI comparison principle for bounded continuous nonnegative viscosity sub- and supersolutions
  on a finite-dimensional real inner product space with finite mode set `Q`, assuming `0 < lam`,
  `0 < c₀ ≤ C`, and continuous `ℓ ≥ 0` and `C`.
* `PaperLib.Optimization.Control.HybridControl.eq_hybridValue_of_isQVISol`: uniqueness
  characterization identifying any bounded continuous nonnegative viscosity solution on `univ`
  (with `target = ∅`) with `PaperLib.Dynamics.hybridValue`.

## References

* G. Barles, *Deterministic impulse control problems*, SIAM J. Control Optim. (1985).
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, Boston, 1997.
* A. Bensoussan and J.-L. Lions, *Impulse Control and Quasi-Variational Inequalities*,
  Gauthier-Villars, Paris, 1984.
* W. H. Fleming and H. M. Soner, *Controlled Markov Processes and Viscosity Solutions*, 2nd ed.,
  Springer, New York, 2006.

## Tags

hybrid optimal control, quasi-variational inequality, viscosity solution, comparison principle,
Barles comparison, Bellman equation, uniqueness
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open PaperLib.Dynamics
open scoped Gradient Topology

namespace PaperLib.Optimization.Control.HybridControl

/-! ### Comparison principle and value-function uniqueness -/

section Comparison

variable {E A Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_half_norm_sq (z x : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - z‖ ^ 2) (x - z) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((TauCeti.hasGradientAt_norm_sq_sub z x).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma gradient_doubling_upper_test (u₀ θ ε β : ℝ) (yε xε : E) :
    ∇ (fun x : E ↦ u₀ +
      θ⁻¹ * (ε⁻¹ * ((1 / 2 : ℝ) * ‖x - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) +
        β * (‖x‖ ^ 2 - ‖xε‖ ^ 2))) xε =
      θ⁻¹ • (ε⁻¹ • (xε - yε) + (2 * β) • xε) := by
  have hg1 : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - yε‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (xε - yε)) xε :=
    hasGradientAt_half_norm_sq yε xε
  have hg2 : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • xε)) xε := by
    have h := TauCeti.hasGradientAt_norm_sq_sub (0 : E) xε
    simpa only [sub_zero] using h.hasFDerivAt
  have hsub1 := (hg1.sub_const ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2)).const_mul ε⁻¹
  have hsub2 := (hg2.sub_const (‖xε‖ ^ 2)).const_mul β
  have hadd := ((hsub1.add hsub2).const_mul θ⁻¹).const_add u₀
  have htot : HasGradientAt (fun x : E ↦ u₀ +
      θ⁻¹ * (ε⁻¹ * ((1 / 2 : ℝ) * ‖x - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) +
        β * (‖x‖ ^ 2 - ‖xε‖ ^ 2)))
      (θ⁻¹ • (ε⁻¹ • (xε - yε) + (2 * β) • xε)) xε := by
    refine HasFDerivAt.congr_fderiv hadd ?_
    ext v
    rw [mul_smul, two_smul, smul_add]
    simp only [two_smul, map_add, map_smul, smul_add]
  exact htot.gradient

private lemma gradient_doubling_lower_test (v₀ ε : ℝ) (xε yε : E) :
    ∇ (fun y : E ↦ v₀ +
      ε⁻¹ * ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖y - xε‖ ^ 2)) yε =
      ε⁻¹ • (xε - yε) := by
  have hg : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - xε‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (yε - xε)) yε :=
    hasGradientAt_half_norm_sq xε yε
  have hsub := ((hasFDerivAt_const ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) yε).sub hg).const_mul ε⁻¹
  have hadd := hsub.const_add v₀
  have htot : HasGradientAt (fun y : E ↦ v₀ +
      ε⁻¹ * ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖y - xε‖ ^ 2))
      (ε⁻¹ • (xε - yε)) yε := by
    refine HasFDerivAt.congr_fderiv hadd ?_
    ext v
    simp only [zero_sub, ← map_neg, neg_sub, ← map_smul]
  exact htot.gradient

private lemma exists_doubling_params {u₀ v₀ nx₀ M_f lam M_u : ℝ}
    (hlt : v₀ < u₀) (hlam : 0 < lam) :
    ∃ θ β : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < β ∧
      0 < θ * u₀ - v₀ ∧
      β * nx₀ ^ 2 < (θ * u₀ - v₀) / 2 ∧
      2 * Real.sqrt (β * (θ * M_u + 1)) * (|M_f| + 1) < lam * (θ * u₀ - v₀) / 16 := by
  have hθ_ex : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < θ * u₀ - v₀ := by
    let Δ : ℝ := u₀ - v₀
    have hΔ : 0 < Δ := by linarith
    have h1 : Tendsto (fun θ : ℝ ↦ θ * u₀ - v₀) (𝓝 1) (𝓝 Δ) := by
      have ht : Tendsto (fun θ : ℝ ↦ θ * u₀ - v₀) (𝓝 1) (𝓝 (1 * u₀ - v₀)) :=
        (tendsto_id.mul_const u₀).sub tendsto_const_nhds
      simpa [Δ] using ht
    obtain ⟨d1, hd1, hball1⟩ := Metric.eventually_nhds_iff.mp
      (h1.eventually (lt_mem_nhds (by linarith [hΔ] : Δ / 2 < Δ)))
    set d := min d1 (1 / 2 : ℝ)
    have hd : 0 < d := lt_min hd1 (by norm_num)
    set θ : ℝ := 1 - d / 2
    have hdist : dist θ 1 < d := by
      rw [Real.dist_eq, show θ - 1 = -(d / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      exact half_lt_self hd
    refine ⟨θ, by dsimp only [θ]; linarith [min_le_right d1 (1 / 2 : ℝ)],
      by dsimp only [θ]; linarith,
      by linarith [hball1 (hdist.trans_le (min_le_left _ _))]⟩
  rcases hθ_ex with ⟨θ, hθ0, hθ1, hΔθ⟩
  set Δ₀ : ℝ := θ * u₀ - v₀
  set err_β : ℝ := lam * Δ₀ / 16
  have herr_β : 0 < err_β := by positivity
  have h_lim : Tendsto (fun β : ℝ ↦ 2 * Real.sqrt (β * (θ * M_u + 1)) * (|M_f| + 1))
      (𝓝 0) (𝓝 0) := by
    simpa using
      (((Real.continuous_sqrt.comp (continuous_id.mul_const _)).tendsto 0).const_mul 2).mul_const
        (|M_f| + 1)
  obtain ⟨d1, hd1, hball1⟩ :=
    Metric.eventually_nhds_iff.mp (h_lim.eventually (gt_mem_nhds herr_β))
  set β := min (d1 / 2) (Δ₀ / (4 * (nx₀ ^ 2 + 1)))
  have hβ : 0 < β := lt_min (by positivity) (div_pos hΔθ (by positivity))
  refine ⟨θ, β, hθ0, hθ1, hβ, hΔθ, ?_, ?_⟩
  · have hle : β ≤ Δ₀ / (4 * (nx₀ ^ 2 + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 4 * (nx₀ ^ 2 + 1) := by positivity
    calc β * nx₀ ^ 2 ≤ (Δ₀ / (4 * (nx₀ ^ 2 + 1))) * (nx₀ ^ 2 + 1) :=
          mul_le_mul hle (by linarith) (sq_nonneg _) (div_nonneg hΔθ.le hpos.le)
      _ = Δ₀ / 4 := by field_simp
      _ < Δ₀ / 2 := by linarith
  · exact hball1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ]
      exact (min_le_left _ _).trans_lt (half_lt_self hd1))

omit [CompleteSpace E] in
private lemma exists_dist_lt_forall_closedBall {ι : Type*} [FiniteDimensional ℝ E] [Finite ι]
    [Nonempty ι] (g : ι → E → ℝ) (hg : ∀ i, Continuous (g i)) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x y : E, x ∈ closedBall 0 R → y ∈ closedBall 0 R →
      ‖x - y‖ < r → ∀ i : ι, |g i x - g i y| < δ := by
  classical
  let _ := Fintype.ofFinite ι
  have h_each : ∀ i : ι, ∃ r₁ > 0, ∀ x y : E, x ∈ closedBall 0 R → y ∈ closedBall 0 R →
      ‖x - y‖ < r₁ → |g i x - g i y| < δ := fun i ↦ by
    have huc := (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
      (hg i).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨r₁, hr₁, hspec⟩ := huc δ hδ
    exact ⟨r₁, hr₁, fun x y hx hy hxy ↦ by
      rw [← Real.dist_eq]
      exact hspec x hx y hy (by rwa [dist_eq_norm])⟩
  choose r_i hr_i hspec_i using h_each
  let r_min := Finset.univ.inf' Finset.univ_nonempty r_i
  have hr_min : 0 < r_min := by rw [Finset.lt_inf'_iff]; intro i _; exact hr_i i
  exact ⟨r_min, hr_min, fun x y hx hy hxy i ↦ hspec_i i x y hx hy
    (hxy.trans_le (Finset.inf'_le r_i (Finset.mem_univ i)))⟩

omit [CompleteSpace E] in
private lemma bellmanHam_sub_le {f : E → A → Q → E} {U : Set A} (hU : U.Nonempty)
    {ℓ : E → ℝ} {M_f L_f : ℝ} (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    (q : Q) (x y p₁ p₂ : E) :
    bellmanHam f U ℓ q y p₁ - bellmanHam f U ℓ q x p₂ ≤
      ‖p₁‖ * (L_f * ‖x - y‖) + ‖p₁ - p₂‖ * M_f + |ℓ x - ℓ y| := by
  have h_le : bellmanHam f U ℓ q y p₁ ≤ bellmanHam f U ℓ q x p₂ +
      (‖p₁‖ * (L_f * ‖x - y‖) + ‖p₁ - p₂‖ * M_f + |ℓ x - ℓ y|) := by
    rw [bellmanHam_le_iff hU hf_bound]
    intro a ha
    have hmem := le_bellmanHam_of_mem (ℓ := ℓ) hf_bound (q := q) (x := x) (p := p₂) ha
    have h1 : ⟪p₁, f x a q - f y a q⟫_ℝ ≤ ‖p₁‖ * (L_f * ‖x - y‖) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hf_lip x y a q) (norm_nonneg _)))
    have h2 : ⟪p₂ - p₁, f x a q⟫_ℝ ≤ ‖p₁ - p₂‖ * M_f := by
      have h2' : ⟪p₂ - p₁, f x a q⟫_ℝ ≤ ‖p₂ - p₁‖ * M_f :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hf_bound x a q) (norm_nonneg _)))
      rwa [norm_sub_rev] at h2'
    have h3 : ℓ x - ℓ y ≤ |ℓ x - ℓ y| := le_abs_self _
    rw [inner_sub_right] at h1
    rw [inner_sub_left] at h2
    linarith
  linarith

private lemma doubling_upper_visc_ineq
    {P : Q → Set Q} {f : E → A → Q → E} {M_f : ℝ}
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    {lam θ ε β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {u v : Q → E → ℝ} (hu_sub : IsQVISubsol P f U ℓ C lam univ u)
    {qε : Q} {xε yε : E}
    (hΦ_max : ∀ x,
      θ * u qε x - v qε yε - (2 * ε)⁻¹ * ‖x - yε‖ ^ 2 - β * ‖x‖ ^ 2 ≤
      θ * u qε xε - v qε yε - (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 - β * ‖xε‖ ^ 2) :
    lam * (θ * u qε xε) +
      bellmanHam f U ℓ qε xε (ε⁻¹ • (xε - yε) + (2 * β) • xε) ≤ 0 := by
  let pε : E := ε⁻¹ • (xε - yε)
  let ψ₁ : E → ℝ := fun x ↦ u qε xε +
    θ⁻¹ * (ε⁻¹ * ((1 / 2 : ℝ) * ‖x - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) +
      β * (‖x‖ ^ 2 - ‖xε‖ ^ 2))
  have hψ₁_cd : ContDiff ℝ ⊤ ψ₁ := by
    have h1 : ContDiff ℝ ⊤ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - yε‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have h2 : ContDiff ℝ ⊤ (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul (h1.sub contDiff_const)).add
      (contDiff_const.mul (h2.sub contDiff_const))))
  have hψ₁_touch : TouchesFromAboveOn univ (u qε) ψ₁ xε := by
    rw [touchesFromAboveOn_iff]
    refine ⟨mem_univ _, by simp [ψ₁], Eventually.of_forall fun x ↦ ?_⟩
    have hx := hΦ_max x
    have h_mul : θ * (u qε x - u qε xε) ≤
        ε⁻¹ * ((1 / 2 : ℝ) * ‖x - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) +
          β * (‖x‖ ^ 2 - ‖xε‖ ^ 2) := by
      have heq1 : (2 * ε)⁻¹ * ‖x - yε‖ ^ 2 = ε⁻¹ * ((1 / 2 : ℝ) * ‖x - yε‖ ^ 2) := by ring
      have heq2 : (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 = ε⁻¹ * ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) := by ring
      linarith
    have hdiv := mul_le_mul_of_nonneg_left h_mul (inv_nonneg.mpr hθ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at hdiv
    change u qε x ≤ u qε xε + _
    linarith only [hdiv]
  have hψ₁_grad : ∇ ψ₁ xε = θ⁻¹ • (pε + (2 * β) • xε) :=
    gradient_doubling_upper_test (u qε xε) θ ε β yε xε
  have hsub_ineq := (isQVISubsol_iff.mp hu_sub).2 qε xε (mem_univ _) ψ₁
    (hψ₁_cd.of_le le_top).contDiffAt hψ₁_touch
  rw [hψ₁_grad] at hsub_ineq
  have h1 := mul_le_mul_of_nonneg_left hsub_ineq hθ0.le
  have h1' : lam * (θ * u qε xε) +
      θ * bellmanHam f U ℓ qε xε (θ⁻¹ • (pε + (2 * β) • xε)) ≤ 0 := by
    have hdist : θ * (lam * u qε xε + bellmanHam f U ℓ qε xε (θ⁻¹ • (pε + (2 * β) • xε))) =
        lam * (θ * u qε xε) + θ * bellmanHam f U ℓ qε xε (θ⁻¹ • (pε + (2 * β) • xε)) := by
      ring
    linarith [h1, hdist]
  have h2 : bellmanHam f U ℓ qε xε (pε + (2 * β) • xε) ≤
      θ * bellmanHam f U ℓ qε xε (θ⁻¹ • (pε + (2 * β) • xε)) := by
    rw [bellmanHam_le_iff hU hf_bound]
    intro a ha
    have hmem := le_bellmanHam_of_mem (ℓ := ℓ) hf_bound (q := qε) (x := xε)
      (p := θ⁻¹ • (pε + (2 * β) • xε)) ha
    have hmul := mul_le_mul_of_nonneg_left hmem hθ0.le
    rw [inner_smul_left, RCLike.conj_to_real] at hmul
    have heq : θ * (-((θ⁻¹ * ⟪pε + (2 * β) • xε, f xε a qε⟫_ℝ) - ℓ xε)) =
        -⟪pε + (2 * β) • xε, f xε a qε⟫_ℝ + θ * ℓ xε := by
      field_simp [hθ0.ne']; ring
    have hℓ_sub : θ * ℓ xε ≤ ℓ xε := by nlinarith [hℓ_nonneg xε]
    linarith
  linarith only [h1', h2]

private lemma doubling_lower_visc_ineq
    {P : Q → Set Q} {f : E → A → Q → E} {U : Set A} {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    {lam θ ε β : ℝ}
    {u v : Q → E → ℝ} (hv_sup : IsQVISupersol P f U ℓ C lam univ v)
    {qε : Q} {xε yε : E}
    (hv_lt_M : v qε yε < interventionOp P C v qε yε)
    (hΦ_max : ∀ y,
      θ * u qε xε - v qε y - (2 * ε)⁻¹ * ‖xε - y‖ ^ 2 - β * ‖xε‖ ^ 2 ≤
      θ * u qε xε - v qε yε - (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 - β * ‖xε‖ ^ 2) :
    0 ≤ lam * v qε yε + bellmanHam f U ℓ qε yε (ε⁻¹ • (xε - yε)) := by
  let φ₂ : E → ℝ := fun y ↦ v qε yε +
    ε⁻¹ * ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2 - (1 / 2 : ℝ) * ‖y - xε‖ ^ 2)
  have hφ₂_cd : ContDiff ℝ ⊤ φ₂ := by
    have h1 : ContDiff ℝ ⊤ (fun y : E ↦ (1 / 2 : ℝ) * ‖y - xε‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub h1))
  have hφ₂_touch : TouchesFromBelowOn univ (v qε) φ₂ yε := by
    rw [touchesFromBelowOn_iff]
    refine ⟨mem_univ _, by dsimp only [φ₂]; rw [norm_sub_rev yε xε]; ring,
      Eventually.of_forall fun y ↦ ?_⟩
    have hy := hΦ_max y
    have heq1 : (2 * ε)⁻¹ * ‖xε - y‖ ^ 2 = ε⁻¹ * ((1 / 2 : ℝ) * ‖y - xε‖ ^ 2) := by
      rw [norm_sub_rev]; ring
    have heq2 : (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 = ε⁻¹ * ((1 / 2 : ℝ) * ‖xε - yε‖ ^ 2) := by ring
    dsimp only [φ₂]; linarith
  have hφ₂_grad : ∇ φ₂ yε = ε⁻¹ • (xε - yε) :=
    gradient_doubling_lower_test (v qε yε) ε xε yε
  have hsup_ineq := (isQVISupersol_iff.mp hv_sup) qε yε (mem_univ _) hv_lt_M φ₂
    (hφ₂_cd.of_le le_top).contDiffAt hφ₂_touch
  rwa [hφ₂_grad] at hsup_ineq

omit [CompleteSpace E] in
private lemma exists_doubling_global_max [FiniteDimensional ℝ E] [Finite Q]
    {u v : Q → E → ℝ} (hu_cont : ∀ q, Continuous (u q)) (hv_cont : ∀ q, Continuous (v q))
    {M_u : ℝ} (hu_nn : ∀ q x, 0 ≤ u q x) (hu_bd : ∀ q x, u q x ≤ M_u)
    (hv_nn : ∀ q x, 0 ≤ v q x)
    {θ β R_x R : ℝ} (hθ0 : 0 < θ) (hβ0 : 0 < β) (q₀ : Q) (x₀ : E)
    (hR_x : R_x = Real.sqrt ((θ * M_u + 1) / β))
    (hR : R = R_x + Real.sqrt (2 * (θ * M_u + 1)) + ‖x₀‖ + 1)
    (hval₀ : 0 ≤ θ * u q₀ x₀ - v q₀ x₀ - β * ‖x₀‖ ^ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ qε : Q, ∃ xε yε : E, xε ∈ closedBall (0 : E) R ∧ yε ∈ closedBall (0 : E) R ∧
      (∀ q : Q, ∀ x y : E,
        θ * u q x - v q y - (2 * ε)⁻¹ * ‖x - y‖ ^ 2 - β * ‖x‖ ^ 2 ≤
        θ * u qε xε - v qε yε - (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 - β * ‖xε‖ ^ 2) := by
  have hM_u_nn : 0 ≤ M_u := (hu_nn q₀ x₀).trans (hu_bd q₀ x₀)
  have hR_pos : 0 < R := by rw [hR, hR_x]; positivity
  have hK_c : IsCompact (closedBall (0 : E) R ×ˢ closedBall (0 : E) R) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have hK_ne : (closedBall (0 : E) R ×ˢ closedBall (0 : E) R).Nonempty :=
    ⟨(0, 0), mem_closedBall_self hR_pos.le, mem_closedBall_self hR_pos.le⟩
  let _ := Fintype.ofFinite Q
  let Φ : Q → E × E → ℝ := fun q p ↦
    θ * u q p.1 - v q p.2 - (2 * ε)⁻¹ * ‖p.1 - p.2‖ ^ 2 - β * ‖p.1‖ ^ 2
  have hΦ_cont : ∀ q, Continuous (Φ q) := fun q ↦
    (((continuous_const.mul ((hu_cont q).comp continuous_fst)).sub
      ((hv_cont q).comp continuous_snd)).sub
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).sub
      (continuous_const.mul (continuous_fst.norm.pow 2))
  have h_each : ∀ q : Q, ∃ p ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) R,
      ∀ p' ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) R, Φ q p' ≤ Φ q p := fun q ↦
    hK_c.exists_isMaxOn hK_ne (hΦ_cont q).continuousOn
  choose p_q hp_mem hp_max using h_each
  obtain ⟨qε, _, hq_max⟩ :=
    Finset.univ.exists_max_image (fun q ↦ Φ q (p_q q)) ⟨q₀, Finset.mem_univ _⟩
  refine ⟨qε, (p_q qε).1, (p_q qε).2, (hp_mem qε).1, (hp_mem qε).2, fun q x y ↦ ?_⟩
  have hx₀_K : (x₀, x₀) ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) R := by
    simp only [mem_prod, mem_closedBall, dist_zero_right]
    rw [hR, hR_x]
    exact ⟨by linarith [Real.sqrt_nonneg ((θ * M_u + 1) / β),
      Real.sqrt_nonneg (2 * (θ * M_u + 1)), norm_nonneg x₀],
      by linarith [Real.sqrt_nonneg ((θ * M_u + 1) / β),
        Real.sqrt_nonneg (2 * (θ * M_u + 1)), norm_nonneg x₀]⟩
  have hΦ_x₀ : 0 ≤ Φ qε (p_q qε) := by
    calc (0 : ℝ) ≤ θ * u q₀ x₀ - v q₀ x₀ - β * ‖x₀‖ ^ 2 := hval₀
      _ = Φ q₀ (x₀, x₀) := by simp [Φ]
      _ ≤ Φ q₀ (p_q q₀) := hp_max q₀ (x₀, x₀) hx₀_K
      _ ≤ Φ qε (p_q qε) := hq_max q₀ (Finset.mem_univ _)
  by_cases hxy : (x, y) ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) R
  · exact (hp_max q (x, y) hxy).trans (hq_max q (Finset.mem_univ _))
  · have hΦ_lt : Φ q (x, y) < 0 := by
      by_contra hge; push Not at hge
      have h_up : Φ q (x, y) ≤ θ * M_u - 0 - (2 * ε)⁻¹ * ‖x - y‖ ^ 2 - β * ‖x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hu_bd q x) hθ0.le
        have := hv_nn q y
        dsimp only [Φ]; linarith
      have h_βx : β * ‖x‖ ^ 2 ≤ θ * M_u := by
        have : 0 ≤ (2 * ε)⁻¹ * ‖x - y‖ ^ 2 := by positivity
        linarith
      have h_nx : ‖x‖ ≤ R_x := by
        rw [hR_x, ← Real.sqrt_sq (norm_nonneg x)]
        refine Real.sqrt_le_sqrt ?_
        rw [le_div_iff₀ hβ0]; linarith
      have h_xy : ‖x - y‖ ≤ Real.sqrt (2 * (θ * M_u + 1)) := by
        have : 0 ≤ β * ‖x‖ ^ 2 := by positivity
        have h1 : (2 * ε)⁻¹ * ‖x - y‖ ^ 2 ≤ θ * M_u + 1 := by linarith
        have h2 : ‖x - y‖ ^ 2 ≤ 2 * (θ * M_u + 1) := by
          have hinv : (2 : ℝ)⁻¹ ≤ (2 * ε)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
          calc ‖x - y‖ ^ 2 = 2 * ((2 : ℝ)⁻¹ * ‖x - y‖ ^ 2) := by ring
            _ ≤ 2 * ((2 * ε)⁻¹ * ‖x - y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (sq_nonneg _))
                  (by norm_num)
            _ ≤ 2 * (θ * M_u + 1) := by linarith [h1]
        rw [← Real.sqrt_sq (norm_nonneg (x - y))]
        exact Real.sqrt_le_sqrt h2
      have h_ny : ‖y‖ ≤ R := calc
        ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ R := by rw [hR]; linarith [norm_nonneg x₀]
      apply hxy
      simp only [mem_prod, mem_closedBall, dist_zero_right]
      exact ⟨by rw [hR]; linarith [Real.sqrt_nonneg (2 * (θ * M_u + 1)), norm_nonneg x₀], h_ny⟩
    exact hΦ_lt.le.trans hΦ_x₀

/-- **Barles-type QVI Comparison Principle**: on a finite-dimensional real inner product space `E`
with finite mode set `Q`, bounded continuous nonnegative QVI subsolutions lie pointwise below
bounded continuous nonnegative QVI supersolutions whenever `0 < lam`, `0 < c₀ ≤ C`, and `ℓ, C`
are continuous and `ℓ ≥ 0`. -/
theorem le_of_isQVISubsol_isQVISupersol [FiniteDimensional ℝ E] [Finite Q]
    {P : Q → Set Q} {f : E → A → Q → E} {M_f L_f : ℝ}
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    {lam c₀ M_u M_v : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀)
    (hℓ_cont : Continuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hC_ge : ∀ x q₁ q₂, c₀ ≤ C x q₁ q₂) (hC_cont : ∀ q₁ q₂, Continuous (fun x ↦ C x q₁ q₂))
    {u v : Q → E → ℝ} (hu_cont : ∀ q, Continuous (u q)) (hv_cont : ∀ q, Continuous (v q))
    (hu_nn : ∀ q x, 0 ≤ u q x) (hu_bd : ∀ q x, u q x ≤ M_u)
    (hv_nn : ∀ q x, 0 ≤ v q x) (hv_bd : ∀ q x, v q x ≤ M_v)
    (hu_sub : IsQVISubsol P f U ℓ C lam univ u)
    (hv_sup : IsQVISupersol P f U ℓ C lam univ v) :
    ∀ q x, u q x ≤ v q x := by
  by_contra hneg; push Not at hneg
  rcases hneg with ⟨q₀, x₀, hlt⟩
  have : 0 ≤ M_u := (hu_nn q₀ x₀).trans (hu_bd q₀ x₀)
  have hM_v_nn : 0 ≤ M_v := (hv_nn q₀ x₀).trans (hv_bd q₀ x₀)
  -- Step 1: Choose Barles scaling parameter `θ ∈ (0, 1)` and localization weight `β > 0`.
  obtain ⟨θ, β, hθ0, hθ1, hβ0, hΔθ, hβ_x₀, hβ_err⟩ :=
    exists_doubling_params (nx₀ := ‖x₀‖) (M_f := M_f) (M_u := M_u) hlt hlam
  set Δ₀ : ℝ := θ * u q₀ x₀ - v q₀ x₀
  set err_β : ℝ := lam * Δ₀ / 16 with herr_β_eq
  have herr_β : 0 < err_β := by positivity
  set val₀ : ℝ := θ * u q₀ x₀ - v q₀ x₀ - β * ‖x₀‖ ^ 2
  have hval₀ : Δ₀ / 2 < val₀ := by linarith
  set R_x : ℝ := Real.sqrt ((θ * M_u + 1) / β) with hR_x
  set R : ℝ := R_x + Real.sqrt (2 * (θ * M_u + 1)) + ‖x₀‖ + 1 with hR
  -- Step 2: Obtain uniform continuity moduli on `closedBall 0 R` and fix small doubling `ε > 0`.
  have : Nonempty Q := ⟨q₀⟩
  set η_obs : ℝ := ((1 - θ) * c₀) / 2 with hη_obs_eq
  have hη_obs : 0 < η_obs := div_pos (mul_pos (sub_pos.mpr hθ1) hc₀) two_pos
  obtain ⟨r_c, hr_c, hr_c_spec⟩ := exists_dist_lt_forall_closedBall
    (fun p : Q × Q ↦ fun x ↦ C x p.1 p.2) (fun p ↦ hC_cont p.1 p.2) R hη_obs
  obtain ⟨r_v, hr_v, hr_v_spec⟩ := exists_dist_lt_forall_closedBall v hv_cont R
    (show 0 < err_β / (2 * (|L_f| + 1)) by positivity)
  obtain ⟨r_ℓ, hr_ℓ, hr_ℓ_spec⟩ := exists_dist_lt_forall_closedBall
    (fun _ : Unit ↦ ℓ) (fun _ ↦ hℓ_cont) R herr_β
  set δ_v_target : ℝ := err_β / (2 * (|L_f| + 1)) with hδ_v_target_eq
  set r_step : ℝ := min (min r_c r_ℓ) r_v
  have hr_step : 0 < r_step := lt_min (lt_min hr_c hr_ℓ) hr_v
  set ε : ℝ := min 1 (r_step ^ 2 / (2 * (M_v + 1)))
  have hε0 : 0 < ε := lt_min one_pos (div_pos (sq_pos_of_pos hr_step) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  -- Step 3: Maximize the doubled functional on `Q × E × E` and bound `‖xε - yε‖`, `‖xε‖`.
  obtain ⟨qε, xε, yε, hxε_K, hyε_K, hΦ_max⟩ := exists_doubling_global_max
    hu_cont hv_cont hu_nn hu_bd hv_nn hθ0 hβ0 q₀ x₀ hR_x hR (by linarith) hε0 hε1
  have hΦ_diag := hΦ_max qε xε xε
  have h_diff_sq : (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 ≤ v qε xε - v qε yε := by
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hΦ_diag
    linarith
  have h_xy_lt : ‖xε - yε‖ < r_step := by
    have hv_le : v qε xε - v qε yε ≤ M_v := by linarith [hv_bd qε xε, hv_nn qε yε]
    have h1 : ‖xε - yε‖ ^ 2 ≤ 2 * M_v * ε := by
      have h2ε : 0 < 2 * ε := by positivity
      calc ‖xε - yε‖ ^ 2 = (2 * ε) * ((2 * ε)⁻¹ * ‖xε - yε‖ ^ 2) := by field_simp [h2ε.ne']
        _ ≤ (2 * ε) * M_v := mul_le_mul_of_nonneg_left (h_diff_sq.trans hv_le) h2ε.le
        _ = 2 * M_v * ε := by ring
    have h2 : 2 * M_v * ε < r_step ^ 2 := by
      have hε_le : ε ≤ r_step ^ 2 / (2 * (M_v + 1)) := min_le_right _ _
      calc 2 * M_v * ε ≤ 2 * M_v * (r_step ^ 2 / (2 * (M_v + 1))) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ < 2 * (M_v + 1) * (r_step ^ 2 / (2 * (M_v + 1))) := by
            have hq_pos : 0 < r_step ^ 2 / (2 * (M_v + 1)) :=
              div_pos (sq_pos_of_pos hr_step) (by positivity)
            nlinarith only [hq_pos]
        _ = r_step ^ 2 := mul_div_cancel₀ _ (by positivity)
    nlinarith only [h1, h2, norm_nonneg (xε - yε), hr_step]
  have h_pen_bd : ε⁻¹ * ‖xε - yε‖ ^ 2 * L_f ≤ err_β := by
    have hxy_rv : ‖xε - yε‖ < r_v := h_xy_lt.trans_le (min_le_right _ _)
    have hv_diff := hr_v_spec xε yε hxε_K hyε_K hxy_rv qε
    have h1 : ε⁻¹ * ‖xε - yε‖ ^ 2 ≤ 2 * δ_v_target := by
      have h2 := (abs_lt.mp hv_diff).2
      have h3 : (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 < δ_v_target := h_diff_sq.trans_lt h2
      have heq : ε⁻¹ * ‖xε - yε‖ ^ 2 = 2 * ((2 * ε)⁻¹ * ‖xε - yε‖ ^ 2) := by ring
      linarith [h3, heq]
    calc ε⁻¹ * ‖xε - yε‖ ^ 2 * L_f ≤ (2 * δ_v_target) * |L_f| := by
          rcases le_or_gt 0 L_f with hL | hL
          · rw [abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_right h1 hL
          · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL.le).trans (by positivity)
      _ ≤ (2 * δ_v_target) * (|L_f| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = err_β := by rw [hδ_v_target_eq]; field_simp
  have h_βx_bd : 2 * β * ‖xε‖ * M_f ≤ err_β := by
    have hΦ_0 : 0 ≤ θ * u qε xε - v qε yε - (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 - β * ‖xε‖ ^ 2 := by
      have := hΦ_max q₀ x₀ x₀
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at this
      linarith
    have h_β_sq : β * ‖xε‖ ^ 2 ≤ θ * M_u + 1 := by
      have h1 : 0 ≤ (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (hu_bd qε xε) hθ0.le
      have h3 := hv_nn qε yε
      linarith
    have h_βx : β * ‖xε‖ ≤ Real.sqrt (β * (θ * M_u + 1)) := by
      rw [← Real.sqrt_sq (mul_nonneg hβ0.le (norm_nonneg xε))]
      refine Real.sqrt_le_sqrt ?_
      calc (β * ‖xε‖) ^ 2 = β * (β * ‖xε‖ ^ 2) := by ring
        _ ≤ β * (θ * M_u + 1) := mul_le_mul_of_nonneg_left h_β_sq hβ0.le
    calc 2 * β * ‖xε‖ * M_f = 2 * (β * ‖xε‖) * M_f := by ring
      _ ≤ 2 * (β * ‖xε‖) * (|M_f| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self M_f).trans (le_add_of_nonneg_right zero_le_one))
            (by positivity)
      _ ≤ 2 * Real.sqrt (β * (θ * M_u + 1)) * (|M_f| + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_βx zero_le_two) (by positivity)
      _ ≤ err_β := by rw [herr_β_eq]; exact hβ_err.le
  -- Step 4: Rule out an active supersolution obstacle at `(qε, yε)` via `0 < c₀ ≤ C`.
  have hv_lt_M : v qε yε < interventionOp P C v qε yε := by
    by_contra h_le; push Not at h_le
    obtain ⟨q', hq', hq'_le⟩ := exists_mem_le_of_interventionOp_le h_le
    have hu_jump : u qε xε ≤ C xε qε q' + u q' xε := by
      have hM_le := (isQVISubsol_iff.mp hu_sub).1 qε xε (mem_univ _)
      by_cases hPne : (P qε).Nonempty
      · have hbdd : BddBelow ((fun r ↦ C xε qε r + u r xε) '' P qε) := ⟨0, by
          rintro _ ⟨r, _, rfl⟩; exact add_nonneg (hc₀.le.trans (hC_ge _ _ _)) (hu_nn _ _)⟩
        exact hM_le.trans (interventionOp_le_add hq' hbdd)
      · exact False.elim (hPne ⟨q', hq'⟩)
    have hΦ_q' := hΦ_max q' xε yε
    have hxy_rc : ‖xε - yε‖ < r_c :=
      h_xy_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hc_diff := hr_c_spec xε yε hxε_K hyε_K hxy_rc (qε, q')
    have h1 : θ * u qε xε ≤ θ * C xε qε q' + θ * u q' xε := by
      have := mul_le_mul_of_nonneg_left hu_jump hθ0.le; linarith
    have h2 : θ * C xε qε q' ≤ C xε qε q' - (1 - θ) * c₀ := by
      have := mul_le_mul_of_nonneg_left (hC_ge xε qε q') (sub_nonneg.mpr hθ1.le)
      linarith
    have hη_eq : (1 - θ) * c₀ = 2 * η_obs := by rw [hη_obs_eq]; ring
    linarith [h1, h2, hq'_le, hΦ_q', (abs_lt.mp hc_diff).2, hη_eq, hη_obs]
  -- Step 5: Subtract the subsolution and supersolution PDE inequalities for a contradiction.
  set pε : E := ε⁻¹ • (xε - yε) with hpε
  have hsub_scaled : lam * (θ * u qε xε) +
      bellmanHam f U ℓ qε xε (pε + (2 * β) • xε) ≤ 0 := by
    rw [hpε]
    exact doubling_upper_visc_ineq hf_bound hU hℓ_nonneg hθ0 hθ1 hu_sub
      (fun x ↦ hΦ_max qε x yε)
  have hsup_ineq : 0 ≤ lam * v qε yε + bellmanHam f U ℓ qε yε pε := by
    rw [hpε]
    exact doubling_lower_visc_ineq hv_sup hv_lt_M (fun y ↦ hΦ_max qε xε y)
  have h_ham_diff := bellmanHam_sub_le (ℓ := ℓ) hU hf_bound hf_lip qε xε yε pε (pε + (2 * β) • xε)
  have hp_norm : ‖pε‖ = ε⁻¹ * ‖xε - yε‖ := by
    rw [hpε, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0)]
  have hp_sub : ‖pε - (pε + (2 * β) • xε)‖ = 2 * β * ‖xε‖ := by
    rw [show pε - (pε + (2 * β) • xε) = -((2 * β) • xε) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  have hℓ_diff : |ℓ xε - ℓ yε| < err_β :=
    hr_ℓ_spec xε yε hxε_K hyε_K
      (h_xy_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) ()
  rw [hp_norm, hp_sub] at h_ham_diff
  have h_p_quad : ε⁻¹ * ‖xε - yε‖ * (L_f * ‖xε - yε‖) = ε⁻¹ * ‖xε - yε‖ ^ 2 * L_f := by ring
  rw [h_p_quad] at h_ham_diff
  have h_lam_u_v : lam * (θ * u qε xε - v qε yε) ≤ 3 * err_β := by
    linarith
  have h_val_le : val₀ ≤ θ * u qε xε - v qε yε := by
    have := hΦ_max q₀ x₀ x₀
    have h_pos1 : 0 ≤ (2 * ε)⁻¹ * ‖xε - yε‖ ^ 2 := by positivity
    have h_pos2 : 0 ≤ β * ‖xε‖ ^ 2 := by positivity
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at this
    linarith
  have h_lam_val : lam * (Δ₀ / 2) < lam * (θ * u qε xε - v qε yε) :=
    mul_lt_mul_of_pos_left (hval₀.trans_le h_val_le) hlam
  rw [herr_β_eq] at h_lam_u_v
  nlinarith only [h_lam_u_v, h_lam_val, hlam, hΔθ]

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- **Uniqueness theorem**: when `target = ∅`, any bounded continuous nonnegative viscosity
solution of the hybrid Bellman QVI equals `hybridValue`. -/
theorem eq_hybridValue_of_isQVISol [FiniteDimensional ℝ E] [Finite Q]
    {P : Q → Set Q} (qTerm : Q) {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {U : Set A} (hU : U.Nonempty) {ℓ : E → ℝ} {C : E → Q → Q → ℝ}
    {lam M_ℓ c₀ M_w : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀)
    (hℓ_uc : UniformContinuous ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x) (hℓ_bound : ∀ x, ℓ x ≤ M_ℓ)
    (hC_ge : ∀ x q₁ q₂, c₀ ≤ C x q₁ q₂)
    (hC_uc :
      ∀ ε > 0, ∃ δ > 0, ∀ x y : E, ∀ q₁ q₂ : Q, ‖x - y‖ < δ → |C x q₁ q₂ - C y q₁ q₂| < ε)
    {w : Q → E → ℝ} (hw_cont : ∀ q, Continuous (w q))
    (hw_nn : ∀ q x, 0 ≤ w q x) (hw_bd : ∀ q x, w q x ≤ M_w)
    (hw_sol : IsQVISol P f U ℓ C lam univ w) :
    ∀ q x, w q x = hybridValue P ∅ qTerm f U q x ℓ C lam := by
  have hC_nn : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂ := fun x q₁ q₂ ↦ hc₀.le.trans (hC_ge x q₁ q₂)
  have hC_cont : ∀ q₁ q₂, Continuous (fun x ↦ C x q₁ q₂) := fun q₁ q₂ ↦ by
    rw [Metric.continuous_iff]; intro x ε hε; obtain ⟨δ, hδ, hs⟩ := hC_uc ε hε
    exact ⟨δ, hδ, fun y hy ↦ by
      rw [Real.dist_eq]; exact hs y x q₁ q₂ (by simpa [dist_eq_norm] using hy)⟩
  let V : Q → E → ℝ := fun q x ↦ hybridValue P ∅ qTerm f U q x ℓ C lam
  have hV_cont : ∀ q, Continuous (V q) := fun q ↦
    (uniformContinuous_hybridValue qTerm hL₀ hf_cont hf_bound hf_lip hU q hlam hc₀
      hℓ_uc hℓ_nonneg hℓ_bound hC_ge hC_uc).continuous
  have hV_nn : ∀ q x, 0 ≤ V q x := fun q x ↦
    hybridValue_nonneg P ∅ qTerm f hU q x hℓ_nonneg hC_nn lam
  have hV_bd : ∀ q x, V q x ≤ M_ℓ / lam := fun q x ↦
    hybridValue_le_div P ∅ qTerm hL₀ hf_cont hf_bound hf_lip hU q x C hlam
      hℓ_uc.continuous.measurable hℓ_nonneg hℓ_bound hC_nn
  have hV_sol := isQVISol_hybridValue (P := P) qTerm hL₀ hf_cont hf_bound hf_lip hU hlam hc₀
    hℓ_uc hℓ_nonneg hℓ_bound hC_ge hC_uc
  rw [isQVISol_iff] at hw_sol hV_sol
  intro q x
  exact le_antisymm
    (le_of_isQVISubsol_isQVISupersol hf_bound hf_lip hU hlam hc₀ hℓ_uc.continuous hℓ_nonneg
      hC_ge hC_cont hw_cont hV_cont hw_nn hw_bd hV_nn hV_bd hw_sol.1 hV_sol.2 q x)
    (le_of_isQVISubsol_isQVISupersol hf_bound hf_lip hU hlam hc₀ hℓ_uc.continuous hℓ_nonneg
      hC_ge hC_cont hV_cont hw_cont hV_nn hV_bd hw_nn hw_bd hV_sol.1 hw_sol.2 q x)

end Comparison

/-! ### Non-vacuity and active-switching witnesses -/

section Witnesses

private lemma exitTime_false_nil_eq_top (α : ℝ → Unit) :
    let f : EuclideanSpace ℝ (Fin 1) → Unit → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    exitTime {(0 : EuclideanSpace ℝ (Fin 1))} true false
      (hybridTrajFrom f α false 0 0 []) [] = ⊤ := by
  rw [exitTime_eq_top_iff]
  rintro ⟨t, _, _, hq⟩
  simp at hq

-- Witness 1 (Global QVI viscosity solution & uniqueness): on `EuclideanSpace ℝ (Fin 1)` with
-- `Q = Bool`, `f ≡ 0`, `ℓ ≡ 1`, `C ≡ 1/2`, `λ = 1`, `target = ∅`, the constant function `V ≡ 1`
-- solves `IsQVISol` and equals `hybridValue` everywhere.
example :
    let P : Bool → Set Bool := fun _ ↦ Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → Unit → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let C : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun _ _ _ ↦ 1 / 2
    IsQVISol P f Set.univ ℓ C 1 Set.univ (fun _ _ ↦ 1) ∧
      ∀ q : Bool, ∀ x : EuclideanSpace ℝ (Fin 1),
        hybridValue P ∅ true f Set.univ q x ℓ C 1 = 1 := by
  intro P f ℓ C
  have hsol : IsQVISol P f Set.univ ℓ C 1 Set.univ (fun _ _ ↦ 1) := by
    have hM : ∀ q : Bool, ∀ x : EuclideanSpace ℝ (Fin 1),
        interventionOp P C (fun _ _ ↦ (1 : ℝ)) q x = (3 / 2 : ℝ) := fun q x ↦ by
      have hbdd : BddBelow ((fun q' : Bool ↦ C x q q' + (1 : ℝ)) '' P q) :=
        ⟨3 / 2, by rintro _ ⟨_, _, rfl⟩; norm_num [C]⟩
      refine le_antisymm ?_ ?_
      · exact (interventionOp_le_add (Set.mem_univ true) hbdd).trans (by norm_num [C])
      · rw [le_interventionOp_iff ⟨true, Set.mem_univ true⟩ hbdd]
        intro q' _; norm_num [C]
    have hH : ∀ q : Bool, ∀ x p : EuclideanSpace ℝ (Fin 1),
        bellmanHam f Set.univ ℓ q x p = -1 := fun q x p ↦ by
      have hf_bd : ∀ (x : EuclideanSpace ℝ (Fin 1)) (a : Unit) (q : Bool),
          ‖f x a q‖ ≤ (0 : ℝ) := by simp [f]
      refine le_antisymm ?_ ?_
      · rw [bellmanHam_le_iff ⟨(), Set.mem_univ ()⟩ hf_bd]
        intro _ _; simp [f, ℓ]
      · simpa [f, ℓ] using le_bellmanHam_of_mem (ℓ := ℓ) hf_bd (q := q) (x := x) (p := p)
          (Set.mem_univ ())
    rw [isQVISol_iff, isQVISubsol_iff, isQVISupersol_iff]
    refine ⟨⟨fun q x _ ↦ ?_, fun q x _ φ _ _ ↦ ?_⟩, fun q x _ _ φ _ _ ↦ ?_⟩
    · rw [hM]; norm_num
    · rw [hH]; norm_num
    · rw [hH]; norm_num
  refine ⟨hsol, fun q x ↦ ?_⟩
  have h_eq := eq_hybridValue_of_isQVISol (P := P) true (M_f := 0) (L_f := 0) le_rfl
    (fun _ ↦ continuous_const) (fun _ _ _ ↦ by simp [f])
    (fun _ _ _ _ ↦ by simp [f]) ⟨(), Set.mem_univ ()⟩ (M_ℓ := 1) (c₀ := 1 / 2)
    (M_w := 1) one_pos (by norm_num) uniformContinuous_const (fun _ ↦ by norm_num [ℓ])
    (fun _ ↦ by norm_num [ℓ]) (fun _ _ _ ↦ by norm_num [C])
    (fun _ _ ↦ ⟨1, one_pos, fun _ _ _ _ _ ↦ by simpa [C]⟩)
    (fun _ ↦ continuous_const) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hsol q x
  exact h_eq.symm

-- Witness 2 (Active switching strictly improves value): with `target = {0}`, `qTerm = true`,
-- `P false = {true}`, `P true = ∅`, `f ≡ 0`, `ℓ ≡ 1`, `C ≡ 1/2`, `λ = 1`: `V(true, 0) = 0`,
-- whereas `V(false, 0) = 1/2 < 1` (attained by the immediate jump `(0, true)`, strictly below
-- the no-switch cost `1`).
example :
    let P : Bool → Set Bool := fun q ↦ if q then ∅ else {true}
    let f : EuclideanSpace ℝ (Fin 1) → Unit → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let C : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun _ _ _ ↦ 1 / 2
    hybridValue P {(0 : EuclideanSpace ℝ (Fin 1))} true f Set.univ true 0 ℓ C 1 = 0 ∧
      hybridValue P {(0 : EuclideanSpace ℝ (Fin 1))} true f Set.univ false 0 ℓ C 1 = 1 / 2 ∧
      hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f (fun _ ↦ ()) false 0 [(0, true)] ℓ C 1 <
        hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f (fun _ ↦ ()) false 0 [] ℓ C 1 := by
  intro P f ℓ C
  -- Step 1: Evaluate `V(true, 0)`, the immediate jump cost `1/2`, and the no-switch cost `1`.
  have hV_true :
      hybridValue P {(0 : EuclideanSpace ℝ (Fin 1))} true f Set.univ true 0 ℓ C 1 = 0 :=
    hybridValue_eq_zero_of_mem P {(0 : EuclideanSpace ℝ (Fin 1))} true f ⟨(), Set.mem_univ ()⟩
      (Set.mem_singleton 0) (fun _ ↦ by norm_num [ℓ]) (fun _ _ _ ↦ by norm_num [C]) 1
  have hperm_jump : IsPermittedSchedule P 0 false [(0, true)] :=
    (isPermittedSchedule_cons P 0 false 0 true []).mpr ⟨le_rfl, by simp [P], by simp⟩
  have hcost_jump :
      hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f (fun _ ↦ ()) false 0
        [(0, true)] ℓ C 1 = 1 / 2 := by
    rw [hybridCost_cons_zero (P := P) {(0 : EuclideanSpace ℝ (Fin 1))} true (fun _ ↦ ())
      false true 0 (by simp) ℓ C 1]
    have hτ : exitTime {(0 : EuclideanSpace ℝ (Fin 1))} true true
        (hybridTrajFrom f (fun _ ↦ ()) true 0 0 []) [] = 0 :=
      exitTime_eq_zero_of_mem (by simp [hybridTrajFrom_nil]) (by simp)
    rw [hybridCost_eq, hτ, ← WithTop.coe_zero, runningCostIntegral_coe,
      intervalIntegral.integral_same, switchingCostSum_nil]
    norm_num [C]
  have hcost_nil :
      hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f (fun _ ↦ ()) false 0 [] ℓ C 1 = 1 := by
    rw [hybridCost_eq, exitTime_false_nil_eq_top (fun _ ↦ ()), runningCostIntegral_top,
      switchingCostSum_nil, add_zero]
    simpa [ℓ] using integral_exp_neg_Ioi one_pos
  -- Step 2: Bound `V(false, 0) ≤ 1/2` from above via the immediate jump schedule.
  have hV_false_le :
      hybridValue P {(0 : EuclideanSpace ℝ (Fin 1))} true f Set.univ false 0 ℓ C 1 ≤ 1 / 2 := by
    rw [← hcost_jump]
    exact hybridValue_le_hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f false 0
      (fun _ ↦ by norm_num [ℓ]) (fun _ _ _ ↦ by norm_num [C]) 1 measurable_const
      (fun _ ↦ Set.mem_univ ()) hperm_jump
  -- Step 3: Show every admissible pair `(α, σ)` from `(false, 0)` incurs cost at least `1/2`.
  have hV_false_ge :
      1 / 2 ≤ hybridValue P {(0 : EuclideanSpace ℝ (Fin 1))} true f Set.univ false 0 ℓ C 1 := by
    rw [le_hybridValue_iff ⟨(), Set.mem_univ ()⟩ (fun _ ↦ by norm_num [ℓ])
      (fun _ _ _ ↦ by norm_num [C])]
    intro α σ hα _ hσ
    cases σ with
    | nil =>
        rw [hybridCost_eq, exitTime_false_nil_eq_top α, runningCostIntegral_top,
          switchingCostSum_nil, add_zero]
        have heq : (∫ s in Ioi (0 : ℝ), Real.exp (-1 * s) *
            ℓ (hybridTrajFrom f α false 0 0 [] s)) = 1 := by
          simpa [ℓ] using integral_exp_neg_Ioi one_pos
        linarith
    | cons p σ' =>
        rcases p with ⟨s, q'⟩
        rw [isPermittedSchedule_cons] at hσ
        have hq' : q' = true := by simpa [P] using hσ.2.1
        subst hq'
        have hτ_ge : (s : WithTop ℝ) ≤ exitTime {(0 : EuclideanSpace ℝ (Fin 1))} true false
            (hybridTrajFrom f α false 0 0 ((s, true) :: σ')) ((s, true) :: σ') := by
          by_contra hlt
          push Not at hlt
          cases hτ : exitTime {(0 : EuclideanSpace ℝ (Fin 1))} true false
              (hybridTrajFrom f α false 0 0 ((s, true) :: σ')) ((s, true) :: σ') with
          | top => simp [hτ] at hlt
          | coe T =>
              have hT_lt : T < s := WithTop.coe_lt_coe.mp (hτ ▸ hlt)
              have hcont := continuousOn_hybridTrajFrom (f := f) (M_f := 0) (L_f := 0) le_rfl
                (fun _ ↦ continuous_const) (fun _ _ _ ↦ by simp [f])
                (fun _ _ _ _ ↦ by simp [f]) hα
                ((isPermittedSchedule_cons P 0 false s true σ').mpr hσ)
                (0 : EuclideanSpace ℝ (Fin 1))
              have hmem := mem_target_of_exitTime_eq_coe isClosed_singleton hcont hτ
              have hmode := hmem.2.2
              rw [activeMode_cons,
                ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hT_lt)] at hmode
              simp at hmode
        have hsp := hybridCost_split (f := f) (α := α) {(0 : EuclideanSpace ℝ (Fin 1))} true
          (M_f := 0) (L_f := 0) (M_ℓ := 1) le_rfl (fun _ ↦ continuous_const)
          (fun _ _ _ ↦ by simp [f]) (fun _ _ _ _ ↦ by simp [f]) hα
          ((isPermittedSchedule_cons P 0 false s true σ').mpr hσ) C one_pos
          (measurable_const : Measurable ℓ) (fun _ ↦ by norm_num [ℓ])
          (fun _ ↦ by norm_num [ℓ]) hσ.1 hτ_ge
        have hrun_eq : (∫ u in (0 : ℝ)..s, Real.exp (-1 * u) *
            ℓ (hybridTrajFrom f α false 0 0 ((s, true) :: σ') u)) = 1 - Real.exp (-1 * s) := by
          have hexp : ∀ u : ℝ, Real.exp (-1 * u) *
              ℓ (hybridTrajFrom f α false 0 0 ((s, true) :: σ') u) = Real.exp (-1 * u) :=
            fun u ↦ by simp [ℓ]
          simp_rw [hexp]
          have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ -Real.exp (-1 * x)) (Real.exp (-1 * u)) u :=
            fun u ↦ by simpa using ((hasDerivAt_id u).const_mul (-1)).exp.fun_neg
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).intervalIntegrable 0 s)]
          simp only [mul_zero, Real.exp_zero]
          ring
        have hsw_ge : Real.exp (-1 * s) * (1 / 2) ≤
            switchingCostSum (hybridTrajFrom f α false 0 0 ((s, true) :: σ')) C 1
              (s : WithTop ℝ) false (prefixSchedule s ((s, true) :: σ')) := by
          rw [prefixSchedule_cons]; dsimp only
          split_ifs
          · rw [switchingCostSum_cons]; dsimp only
            split_ifs
            · have hnn := switchingCostSum_nonneg
                (hybridTrajFrom f α false 0 0 ((s, true) :: σ'))
                (fun _ _ _ ↦ by norm_num [C] : ∀ x q₁ q₂, 0 ≤ C x q₁ q₂) 1 (s : WithTop ℝ)
                true (prefixSchedule s σ')
              norm_num [C] at hnn ⊢
              linarith
            · exact absurd le_rfl ‹_›
          · exact absurd le_rfl ‹_›
        have htail_nn : 0 ≤ Real.exp (-1 * s) *
            hybridCost {(0 : EuclideanSpace ℝ (Fin 1))} true f (fun r ↦ α (s + r))
              (activeMode false ((s, true) :: σ') s)
              (hybridTrajFrom f α false 0 0 ((s, true) :: σ') s)
              (suffixSchedule s ((s, true) :: σ')) ℓ C 1 :=
          mul_nonneg (Real.exp_pos _).le (hybridCost_nonneg {(0 : EuclideanSpace ℝ (Fin 1))} true f
            _ _ _ _ (fun _ ↦ by norm_num [ℓ]) (fun _ _ _ ↦ by norm_num [C]) 1)
        have hle1 : Real.exp (-1 * s) ≤ 1 := by
          simpa using Real.exp_le_exp.mpr (by linarith [hσ.1] : -1 * s ≤ 0)
        linarith
  refine ⟨hV_true, le_antisymm hV_false_le hV_false_ge, ?_⟩
  rw [hcost_jump, hcost_nil]
  norm_num

end Witnesses

end PaperLib.Optimization.Control.HybridControl
