/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.Regularity.Hessian.Lp
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Calderón–Zygmund `W^{2,p}` and Sobolev Bootstrap for Weak Laplacian Systems

This module proves elliptic `C¹` interior regularity for coupled weakly differentiable systems
whose distributional Laplacians lie in `L²_loc` with continuous forcing and continuous first-order
and zeroth-order couplings:

```
Δ u_a = F_a + ∑_b c_{a,b} u_b + ∑_b ⟪B_{a,b}, ∇ u_b⟫_ℝ.
```

## Main declarations

* `Complex.exists_hasWeakFDerivOn_gradient_ball_of_weak_laplacian`: Step 1 (single-step `W^{2,p}`
  gain). If `u, ∇u, Δu ∈ L^p(B_R)` (`1 < p < ∞`), then `∇u ∈ W^{1,p}(B_r)` for every `0 < r < R`.
  Proved via smooth cutoff localization, mollification by normalized bumps, the exact commutation
  identities `∇(u₀ ⋆ σ_k) = σ_k ⋆ g₀` and `Δ(u₀ ⋆ σ_k) = σ_k ⋆ f₀`, and the whole-space
  Calderón–Zygmund estimate `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real`.
* `Complex.exists_contDiffOn_one_ae_eq_of_weak_laplacian_system`: Step 2 (Sobolev–Morrey
  bootstrap). Iterating Step 1 with the interior subcritical Sobolev embedding along the exponent
  ladder `p_k = 2d / (d - k)` (`0 ≤ k ≤ d - 1`) raises `(u_a, ∇u_a)` from `L²_loc` to `L^{2d}_loc`
  and `∇u_a` into `W^{1,2d}_loc` with `2d > d`. Interior Morrey continuity of the canonical precise
  representative then makes `∇u_a` continuous globally on `Ω`, yielding global `C¹` representatives
  via `TauCeti.HasWeakFDerivOn.exists_contDiffOn_one_ae_eq`.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace ContinuousLinearMap Module
open InnerProductSpace Laplacian TauCeti TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped Convolution SchwartzMap

namespace Complex

section SingleStepW2p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_fderiv_gradient_le_iteratedFDeriv_two {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    ‖fderiv ℝ (∇ u) x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  have hcomp : HasFDerivAt (∇ u)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x)) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x hu.hasFDerivAt
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ u) x v)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun w ↦ ?_
  have h2 : fderiv ℝ (fderiv ℝ u) x v w = iteratedFDeriv ℝ 2 u x ![v, w] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [h2]
  have hle := (iteratedFDeriv ℝ 2 u x).le_opNorm ![v, w]
  simpa [Fin.prod_univ_two, mul_comm, mul_left_comm, mul_assoc] using hle

private lemma lintegral_restrict_ball_le_eLpNorm {F : Type*} [NormedAddCommGroup F]
    {x₀ : E} {r : ℝ} {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) ≤ p) {f : E → F}
    (hf : AEStronglyMeasurable f (volume.restrict (ball x₀ r))) :
    ∫⁻ x in ball x₀ r, ‖f x‖ₑ ∂volume ≤
      eLpNorm f p (volume.restrict (ball x₀ r)) * (volume (ball x₀ r)) ^ (1 - 1 / p.toReal) := by
  have h1 : ∫⁻ x in ball x₀ r, ‖f x‖ₑ ∂volume = eLpNorm f 1 (volume.restrict (ball x₀ r)) :=
    (eLpNorm_one_eq_lintegral_eNorm hf).symm
  rw [h1]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x₀ r)) hp hf
  simpa [Measure.restrict_apply_univ, one_div] using hcomp

private lemma memLp_compact_smul_of_memLp_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : E} {R : ℝ} {p : ℝ≥0∞} {ψ : E → ℝ} {f : E → F}
    (hψ_cont : Continuous ψ) (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ ball x₀ R)
    (hf : MemLp f p (volume.restrict (ball x₀ R))) :
    MemLp (fun x ↦ ψ x • f x) p volume := by
  obtain ⟨M, hM⟩ := hψ_cpt.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hM_all (x : E) : ‖ψ x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hmeas_ball : AEStronglyMeasurable (fun x ↦ ψ x • f x) (volume.restrict (ball x₀ R)) :=
    (hψ_cont.aestronglyMeasurable.restrict).smul hf.aestronglyMeasurable
  have hmem_ball : MemLp (fun x ↦ ψ x • f x) p (volume.restrict (ball x₀ R)) :=
    hf.of_le_mul (c := max M 0) hmeas_ball (.of_forall fun x ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM_all x) (norm_nonneg _))
  have hind : (fun x ↦ ψ x • f x) = (ball x₀ R).indicator (fun x ↦ ψ x • f x) := by
    ext x; by_cases hx : x ∈ ball x₀ R
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ_sub hm))]
  rw [hind]
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hmem_ball

private lemma integrable_compact_smul_of_memLp_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : E} {R : ℝ} {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) ≤ p) {ψ : E → ℝ} {f : E → F}
    (hψ_cont : Continuous ψ) (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ ball x₀ R)
    (hf : MemLp f p (volume.restrict (ball x₀ R))) :
    Integrable (fun x ↦ ψ x • f x) volume := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf1 : MemLp f 1 (volume.restrict (ball x₀ R)) := hf.mono_exponent hp
  exact (memLp_one_iff_integrable).1
    (memLp_compact_smul_of_memLp_ball hψ_cont hψ_cpt hψ_sub hf1)

private lemma memLp_compact_inner_of_memLp_ball {x₀ : E} {R : ℝ} {p : ℝ≥0∞}
    {V : E → E} {g : E → E} (hV_cont : Continuous V) (hV_cpt : HasCompactSupport V)
    (hV_sub : tsupport V ⊆ ball x₀ R) (hg : MemLp g p (volume.restrict (ball x₀ R))) :
    MemLp (fun x ↦ ⟪V x, g x⟫_ℝ) p volume := by
  obtain ⟨M, hM⟩ := hV_cpt.isCompact.exists_bound_of_continuousOn hV_cont.continuousOn
  have hM_all (x : E) : ‖V x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport V
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hmeas_ball : AEStronglyMeasurable (fun x ↦ ⟪V x, g x⟫_ℝ) (volume.restrict (ball x₀ R)) :=
    (hV_cont.aestronglyMeasurable.restrict).inner hg.aestronglyMeasurable
  have hmem_ball : MemLp (fun x ↦ ⟪V x, g x⟫_ℝ) p (volume.restrict (ball x₀ R)) :=
    hg.of_le_mul (c := max M 0) hmeas_ball (.of_forall fun x ↦
      (abs_real_inner_le_norm (V x) (g x)).trans
        (mul_le_mul_of_nonneg_right (hM_all x) (norm_nonneg _)))
  have hind : (fun x ↦ ⟪V x, g x⟫_ℝ) = (ball x₀ R).indicator (fun x ↦ ⟪V x, g x⟫_ℝ) := by
    ext x; by_cases hx : x ∈ ball x₀ R
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hV_sub hm))]
  rw [hind]
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hmem_ball

private lemma integrable_compact_inner_of_memLp_ball {x₀ : E} {R : ℝ} {p : ℝ≥0∞}
    (hp : (1 : ℝ≥0∞) ≤ p) {V : E → E} {g : E → E} (hV_cont : Continuous V)
    (hV_cpt : HasCompactSupport V) (hV_sub : tsupport V ⊆ ball x₀ R)
    (hg : MemLp g p (volume.restrict (ball x₀ R))) :
    Integrable (fun x ↦ ⟪V x, g x⟫_ℝ) volume := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (memLp_one_iff_integrable).1
    (memLp_compact_inner_of_memLp_ball hV_cont hV_cpt hV_sub (hg.mono_exponent hp))

/-- **Single-step interior `W^{2,p}` Calderón–Zygmund regularity on balls.**
If `1 < p < ∞`, `0 < r < R`, and `u, g, f ∈ L^p(B(x₀, R))` satisfy `∇u = g` weakly and `Δu = f`
distributionally on `B(x₀, R)`, then `g` admits a weak Fréchet derivative `H ∈ L^p(B(x₀, r))`. -/
theorem exists_hasWeakFDerivOn_gradient_ball_of_weak_laplacian
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {x₀ : E} {r R : ℝ} (hrR : r < R)
    {u f : E → ℝ} {g : E → E}
    (hu_mem : MemLp u p (volume.restrict (ball x₀ R)))
    (hg_mem : MemLp g p (volume.restrict (ball x₀ R)))
    (hf_mem : MemLp f p (volume.restrict (ball x₀ R)))
    (hu_weak : HasWeakFDerivOn volume ⟨ball x₀ R, isOpen_ball⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hu_lap : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x, Δ (φ : E → ℝ) x • u x ∂volume = ∫ x, (φ : E → ℝ) x • f x ∂volume) :
    ∃ H : E → E →L[ℝ] E,
      HasWeakFDerivOn volume ⟨ball x₀ r, isOpen_ball⟩ g H ∧
        MemLp H p (volume.restrict (ball x₀ r)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  let BR : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let Br : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  -- Step 1: Smooth cutoff `χ` with `χ ≡ 1` on a neighborhood of `closedBall x₀ r`,
  -- `tsupport χ ⊆ ball x₀ R`.
  obtain ⟨χ, hχ_sm, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball hrR)
  have hχ_grad_sm : ContDiff ℝ ∞ (∇ χ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hχ_sm.fderiv_right (m := ∞) (by simp))
  have hχ_grad_ts : tsupport (∇ χ) ⊆ tsupport χ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport χ)
    by_contra hnot
    have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hd0 : fderiv ℝ χ x = 0 := by rw [h0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0; rw [hd0, map_zero])
  have hχ_grad_cpt : HasCompactSupport (∇ χ) :=
    hχ_cpt.of_isClosed_subset (isClosed_tsupport _) hχ_grad_ts
  have hχ_lap_sm : ContDiff ℝ ∞ (Δ χ) := by
    let b := stdOrthonormalBasis ℝ E
    have heq : Δ χ = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i) :=
      funext fun x ↦ laplacian_eq_sum_fderiv_fderiv_apply b
        ((hχ_sm.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ?_
    have h1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ χ y (b i)) :=
      (hχ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hχ_lap_ts : tsupport (Δ χ) ⊆ tsupport χ := tsupport_laplacian_subset χ
  have hχ_lap_cpt : HasCompactSupport (Δ χ) :=
    hχ_cpt.of_isClosed_subset (isClosed_tsupport _) hχ_lap_ts
  -- Define localized global functions `u₀, g₀, f₀`.
  let u₀ : E → ℝ := fun x ↦ χ x * u x
  let g₀ : E → E := fun x ↦ χ x • g x + u x • ∇ χ x
  let f₀ : E → ℝ := fun x ↦ χ x * f x + 2 * ⟪∇ χ x, g x⟫_ℝ + Δ χ x * u x
  have hu₀_mem : MemLp u₀ p volume :=
    memLp_compact_smul_of_memLp_ball hχ_sm.continuous hχ_cpt hχ_ts hu_mem
  have hg₀_mem : MemLp g₀ p volume := by
    have h1 : MemLp (fun x ↦ χ x • g x) p volume :=
      memLp_compact_smul_of_memLp_ball hχ_sm.continuous hχ_cpt hχ_ts hg_mem
    have h2 : MemLp (fun x ↦ u x • ∇ χ x) p volume := by
      obtain ⟨M, hM⟩ := hχ_grad_cpt.isCompact.exists_bound_of_continuousOn
        hχ_grad_sm.continuous.continuousOn
      have hM_all (x : E) : ‖∇ χ x‖ ≤ max M 0 := by
        by_cases hx : x ∈ tsupport (∇ χ)
        · exact (hM x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
      have hmeas_b : AEStronglyMeasurable (fun x ↦ u x • ∇ χ x) (volume.restrict (ball x₀ R)) :=
        hu_mem.aestronglyMeasurable.smul hχ_grad_sm.continuous.aestronglyMeasurable.restrict
      have hmem_b : MemLp (fun x ↦ u x • ∇ χ x) p (volume.restrict (ball x₀ R)) :=
        hu_mem.of_le_mul (c := max M 0) hmeas_b (.of_forall fun x ↦ by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM_all x) (norm_nonneg _))
      have hind : (fun x ↦ u x • ∇ χ x) = (ball x₀ R).indicator (fun x ↦ u x • ∇ χ x) := by
        ext x; by_cases hx : x ∈ ball x₀ R
        · simp [Set.indicator_of_mem hx]
        · have h0 : ∇ χ x = 0 := image_eq_zero_of_notMem_tsupport
            (fun hm ↦ hx (hχ_ts (hχ_grad_ts hm)))
          simp [Set.indicator_of_notMem hx, h0]
      rw [hind]; exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hmem_b
    exact h1.add h2
  have hf₀_mem : MemLp f₀ p volume := by
    have h1 : MemLp (fun x ↦ χ x * f x) p volume :=
      memLp_compact_smul_of_memLp_ball hχ_sm.continuous hχ_cpt hχ_ts hf_mem
    have h2 : MemLp (fun x ↦ 2 * ⟪∇ χ x, g x⟫_ℝ) p volume :=
      (memLp_compact_inner_of_memLp_ball hχ_grad_sm.continuous hχ_grad_cpt
        (hχ_grad_ts.trans hχ_ts) hg_mem).const_mul 2
    have h3 : MemLp (fun x ↦ Δ χ x * u x) p volume :=
      memLp_compact_smul_of_memLp_ball hχ_lap_sm.continuous hχ_lap_cpt
        (hχ_lap_ts.trans hχ_ts) hu_mem
    exact (h1.add h2).add h3
  have hu₀_cpt : HasCompactSupport u₀ := hχ_cpt.mul_right
  have hu₀_loc : LocallyIntegrable u₀ volume := hu₀_mem.locallyIntegrable hp.le
  have hg₀_loc : LocallyIntegrable g₀ volume := hg₀_mem.locallyIntegrable hp.le
  have hf₀_loc : LocallyIntegrable f₀ volume := hf₀_mem.locallyIntegrable hp.le
  -- Step 2: Global weak gradient of `u₀` on `⊤`.
  have hu₀_weak_BR : HasWeakFDerivOn volume BR u₀ (fun x ↦ innerSL ℝ (g₀ x)) := by
    simpa only [u₀, g₀, smul_eq_mul] using hu_weak.contDiff_smul_gradient hχ_sm
  obtain ⟨η, hη_sm, _, hη_one, hη_cpt, hη_ts⟩ :=
    hχ_cpt.isCompact.exists_contDiff_cutoff isOpen_ball hχ_ts
  have hu₀_weak_top : HasWeakFDerivOn volume ⊤ u₀ (fun x ↦ innerSL ℝ (g₀ x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have hloc_g₀v : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g₀ x) v) (⊤ : Opens E) volume := by
      have heq : (fun x ↦ innerSL ℝ (g₀ x) v) = (innerSL ℝ v) ∘ g₀ :=
        funext fun x ↦ by simp [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ v).locallyIntegrableOn_comp (hg₀_loc.locallyIntegrableOn _)
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu₀_loc.locallyIntegrableOn _,
      hloc_g₀v, fun φ ↦ ?_⟩
    let ψ : 𝓓(BR, ℝ) := ⟨fun x ↦ η x * φ x, hη_sm.mul φ.contDiff, hη_cpt.mul_right,
      (tsupport_mul_subset_left).trans hη_ts⟩
    have hη_nhds (x : E) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] 1 :=
      Filter.eventually_iff_exists_mem.2 ⟨interior (η ⁻¹' {1}),
        isOpen_interior.mem_nhds (hη_one hx), fun y hy ↦ interior_subset hy⟩
    have h1 : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • u₀ x) =
        fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x v • u₀ x := by
      ext x; by_cases hx : x ∈ tsupport χ
      · have hψ_eq : (ψ : E → ℝ) =ᶠ[𝓝 x] (φ : E → ℝ) :=
          (hη_nhds x hx).mono fun y hy ↦ by
            have hy1 : η y = 1 := hy
            change η y * φ y = φ y; rw [hy1, one_mul]
        have hld : lineDeriv ℝ (ψ : E → ℝ) x v = lineDeriv ℝ (φ : E → ℝ) x v := by
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hψ_eq.fderiv_eq]
        rw [hld]
      · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [u₀, hχ0]
    have h2 : (fun x ↦ (φ : E → ℝ) x • innerSL ℝ (g₀ x) v) =
        fun x ↦ (ψ : E → ℝ) x • innerSL ℝ (g₀ x) v := by
      ext x; by_cases hx : x ∈ tsupport χ
      · have hη1 : η x = 1 := interior_subset (hη_one hx)
        change φ x • _ = (η x * φ x) • _; rw [hη1, one_mul]
      · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgrad0 : ∇ χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hχ_grad_ts hm))
        simp [g₀, hχ0, hgrad0]
    rw [h1, h2]
    exact (hu₀_weak_BR.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  -- Step 3: Global weak Laplacian of `u₀` on `⊤`: `∫ Δφ • u₀ = ∫ φ • f₀`.
  have hu₀_lap_top (φ : 𝓓(⊤, ℝ)) :
      ∫ x, Δ (φ : E → ℝ) x • u₀ x ∂volume = ∫ x, (φ : E → ℝ) x • f₀ x ∂volume := by
    let φχ : 𝓓(BR, ℝ) := ⟨fun x ↦ φ x * χ x, φ.contDiff.mul hχ_sm, hχ_cpt.mul_left,
      (tsupport_mul_subset_right).trans hχ_ts⟩
    have hlap_mul (x : E) :
        Δ (φχ : E → ℝ) x = φ x * Δ χ x + 2 * ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ + χ x * Δ (φ : E → ℝ) x :=
      (φ.contDiff.contDiffAt.of_le (by simp)).laplacian_fun_mul
        (hχ_sm.contDiffAt.of_le (by simp))
    -- 1st-order IBP: `∫ (⟪∇φ, ∇χ⟫ + φ * Δχ) * u = -∫ φ * ⟪∇χ, g⟫`.
    let b := stdOrthonormalBasis ℝ E
    have hderiv_χ_sm (i) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (b i)) :=
      (hχ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hderiv_χ_ts (i) : tsupport (fun x ↦ fderiv ℝ χ x (b i)) ⊆ tsupport χ :=
      closure_minimal (fun x hx ↦ by
        by_contra hnot
        have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        exact hx (by
          dsimp only; rw [h0.fderiv_eq]
          change fderiv ℝ (fun _ ↦ (0 : ℝ)) x (b i) = 0; simp))
        (isClosed_tsupport χ)
    have hderiv_χ_cpt (i) : HasCompactSupport (fun x ↦ fderiv ℝ χ x (b i)) :=
      hχ_cpt.of_isClosed_subset (isClosed_tsupport _) (hderiv_χ_ts i)
    have hibp_i (i) :
        ∫ x, (fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
            φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) * u x ∂volume =
          -∫ x, φ x * (fderiv ℝ χ x (b i) * ⟪g x, b i⟫_ℝ) ∂volume := by
      let ψi : 𝓓(BR, ℝ) := ⟨fun x ↦ φ x * fderiv ℝ χ x (b i),
        φ.contDiff.mul (hderiv_χ_sm i), (hderiv_χ_cpt i).mul_left,
        (tsupport_mul_subset_right).trans ((hderiv_χ_ts i).trans hχ_ts)⟩
      have hweak_i :=
        (hu_weak.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul ψi
      have hld (x : E) :
          lineDeriv ℝ (ψi : E → ℝ) x (b i) =
            fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
              φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i) := by
        rw [(ψi.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
        have hmul := (φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
          ((hderiv_χ_sm i).differentiable (by simp) x).hasFDerivAt
        change fderiv ℝ ((φ : E → ℝ) * fun y ↦ fderiv ℝ χ y (b i)) x (b i) = _
        rw [hmul.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]; ring
      simp_rw [hld] at hweak_i
      simpa only [ψi, TestFunction.coe_mk, smul_eq_mul, innerSL_apply_apply, mul_assoc] using
        hweak_i
    have hint_ibp_L (i) : Integrable (fun x ↦ (fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) * u x) volume := by
      have h1 : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
          φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) :=
        ((φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const |>.mul
          (hderiv_χ_sm i)).add (φ.contDiff.mul
            (((hderiv_χ_sm i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
      have hts : tsupport (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
          φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) ⊆ ball x₀ R := by
        refine (tsupport_add _ _).trans (union_subset ?_ ?_)
        · exact tsupport_mul_subset_right.trans ((hderiv_χ_ts i).trans hχ_ts)
        · refine tsupport_mul_subset_right.trans ?_
          have h2 : tsupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) ⊆
              tsupport (fun y ↦ fderiv ℝ χ y (b i)) :=
            closure_minimal (fun x hx ↦ by
              by_contra hnot
              have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
              exact hx (by
                dsimp only; rw [h0.fderiv_eq]
                change fderiv ℝ (fun _ ↦ (0 : ℝ)) x (b i) = 0; simp))
              (isClosed_tsupport _)
          exact h2.trans ((hderiv_χ_ts i).trans hχ_ts)
      have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
          φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) :=
        ((hderiv_χ_cpt i).mul_left).add
          ((((hderiv_χ_cpt i).fderiv (𝕜 := ℝ)).comp_left
            (g := fun L : E →L[ℝ] ℝ ↦ L (b i)) (zero_apply _)).mul_left)
      exact integrable_compact_smul_of_memLp_ball hp.le h1.continuous hcpt hts hu_mem
    have hint_ibp_R (i) :
        Integrable (fun x ↦ φ x * (fderiv ℝ χ x (b i) * ⟪g x, b i⟫_ℝ)) volume := by
      have h_eq : (fun x ↦ φ x * (fderiv ℝ χ x (b i) * ⟪g x, b i⟫_ℝ)) =
          fun x ↦ ⟪(φ x * fderiv ℝ χ x (b i)) • b i, g x⟫_ℝ := by
        ext x; rw [inner_smul_left, real_inner_comm (b i) (g x)]; simp [mul_assoc]
      rw [h_eq]
      exact integrable_compact_inner_of_memLp_ball hp.le
        ((φ.contDiff.continuous.mul (hderiv_χ_sm i).continuous).smul continuous_const)
        ((hderiv_χ_cpt i).mul_left.smul_right)
        ((tsupport_smul_subset_left _ _).trans
          (tsupport_mul_subset_right.trans ((hderiv_χ_ts i).trans hχ_ts)))
        hg_mem
    have hibp_sum :
        ∫ x, (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * u x ∂volume =
          -∫ x, φ x * ⟪∇ χ x, g x⟫_ℝ ∂volume := by
      have hL_pt (x : E) :
          (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * u x =
            ∑ i, (fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) +
              φ x * fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i)) * u x := by
        have h1 : ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ =
            ∑ i, fderiv ℝ (φ : E → ℝ) x (b i) * fderiv ℝ χ x (b i) := by
          rw [← b.sum_inner_mul_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (∇ χ x) (b i), inner_gradient_left, inner_gradient_left]
        have h2 : Δ χ x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ χ y (b i)) x (b i) :=
          laplacian_eq_sum_fderiv_fderiv_apply b
            ((hχ_sm.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
        rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      have hR_pt (x : E) :
          φ x * ⟪∇ χ x, g x⟫_ℝ = ∑ i, φ x * (fderiv ℝ χ x (b i) * ⟪g x, b i⟫_ℝ) := by
        have h1 : ⟪∇ χ x, g x⟫_ℝ = ∑ i, fderiv ℝ χ x (b i) * ⟪g x, b i⟫_ℝ := by
          rw [← b.sum_inner_mul_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_gradient_left, real_inner_comm (g x) (b i)]
        rw [h1, Finset.mul_sum]
      simp_rw [hL_pt, hR_pt]
      rw [integral_finsetSum _ fun i _ ↦ hint_ibp_L i,
        integral_finsetSum _ fun i _ ↦ hint_ibp_R i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hibp_i i
    -- Combine `hu_lap φχ`, `hlap_mul`, and `hibp_sum`.
    have hlap_φχ : ∫ x, Δ (φχ : E → ℝ) x * u x ∂volume = ∫ x, φ x * (χ x * f x) ∂volume := by
      simpa only [φχ, TestFunction.coe_mk, smul_eq_mul, mul_assoc] using hu_lap φχ
    have hint1 : Integrable (fun x ↦ φ x * (χ x * f x)) volume :=
      integrable_compact_smul_of_memLp_ball hp.le
        (φ.contDiff.continuous.mul hχ_sm.continuous) (hχ_cpt.mul_left)
        (tsupport_mul_subset_right.trans hχ_ts) hf_mem |>.congr (.of_forall fun x ↦ by
          simp [smul_eq_mul, mul_assoc])
    have hint2 : Integrable (fun x ↦ φ x * (2 * ⟪∇ χ x, g x⟫_ℝ)) volume :=
      (integrable_compact_inner_of_memLp_ball hp.le (V := fun x ↦ (2 * φ x) • ∇ χ x)
        ((continuous_const.mul φ.contDiff.continuous).smul hχ_grad_sm.continuous)
        (hχ_grad_cpt.smul_left)
        ((tsupport_smul_subset_right _ _).trans (hχ_grad_ts.trans hχ_ts)) hg_mem).congr
        (.of_forall fun x ↦ by dsimp only; rw [inner_smul_left]; simp; ring)
    have hint3 : Integrable (fun x ↦ (φ x * Δ χ x) * u x) volume :=
      integrable_compact_smul_of_memLp_ball hp.le
        (φ.contDiff.continuous.mul hχ_lap_sm.continuous) (hχ_lap_cpt.mul_left)
        (tsupport_mul_subset_right.trans (hχ_lap_ts.trans hχ_ts)) hu_mem
    have hint4 : Integrable (fun x ↦ ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x) volume := by
      have hφg : ContDiff ℝ ∞ (∇ (φ : E → ℝ)) :=
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
          (φ.contDiff.fderiv_right (m := ∞) (by simp))
      have hts : tsupport (fun x ↦ ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ) ⊆ tsupport (∇ χ) :=
        closure_minimal (fun x hx ↦ by
          by_contra hnot
          exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]))
          (isClosed_tsupport _)
      have hcpt : HasCompactSupport (fun x ↦ ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ) :=
        hχ_grad_cpt.of_isClosed_subset (isClosed_tsupport _) hts
      exact integrable_compact_smul_of_memLp_ball hp.le
        (hφg.continuous.inner hχ_grad_sm.continuous) hcpt (hts.trans (hχ_grad_ts.trans hχ_ts))
        hu_mem
    have hint5 : Integrable (fun x ↦ Δ (φ : E → ℝ) x * (χ x * u x)) volume := by
      have hφ_lap : ContDiff ℝ ∞ (Δ (φ : E → ℝ)) := by
        have heq : Δ (φ : E → ℝ) = fun x ↦ ∑ i,
            fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) :=
          funext fun x ↦ laplacian_eq_sum_fderiv_fderiv_apply b
            ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
        rw [heq]
        refine ContDiff.sum fun i _ ↦ ?_
        have h1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
          (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (integrable_compact_smul_of_memLp_ball hp.le
        (hφ_lap.continuous.mul hχ_sm.continuous) (hχ_cpt.mul_left)
        (tsupport_mul_subset_right.trans hχ_ts) hu_mem).congr
        (.of_forall fun x ↦ by simp [smul_eq_mul, mul_assoc])
    have hint_g : Integrable (fun x ↦ φ x * ⟪∇ χ x, g x⟫_ℝ) volume :=
      (hint2.const_mul (2 : ℝ)⁻¹).congr (.of_forall fun x ↦ by ring)
    have hsplit1 : ∫ x, Δ (φχ : E → ℝ) x * u x ∂volume =
        ∫ x, (φ x * Δ χ x) * u x ∂volume + 2 * ∫ x, ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x ∂volume +
          ∫ x, Δ (φ : E → ℝ) x * (χ x * u x) ∂volume := by
      have hpt (x : E) : Δ (φχ : E → ℝ) x * u x =
          ((φ x * Δ χ x) * u x + 2 * (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x)) +
            Δ (φ : E → ℝ) x * (χ x * u x) := by
        rw [hlap_mul]; ring
      have h34 : Integrable (fun x ↦ (φ x * Δ χ x) * u x +
          2 * (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x)) volume := hint3.add (hint4.const_mul 2)
      simp_rw [hpt]
      rw [integral_add h34 hint5, integral_add hint3 (hint4.const_mul 2), integral_const_mul]
    have hsplit2 : ∫ x, (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * u x ∂volume =
        ∫ x, ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x ∂volume +
          ∫ x, (φ x * Δ χ x) * u x ∂volume := by
      have hpt (x : E) : (⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ + φ x * Δ χ x) * u x =
          ⟪∇ (φ : E → ℝ) x, ∇ χ x⟫_ℝ * u x + (φ x * Δ χ x) * u x := by ring
      simp_rw [hpt]; exact integral_add hint4 hint3
    have hsplit3 : ∫ x, (φ : E → ℝ) x • f₀ x ∂volume =
        ∫ x, φ x * (χ x * f x) ∂volume + 2 * ∫ x, φ x * ⟪∇ χ x, g x⟫_ℝ ∂volume +
          ∫ x, (φ x * Δ χ x) * u x ∂volume := by
      have hpt (x : E) : (φ : E → ℝ) x • f₀ x =
          (φ x * (χ x * f x) + 2 * (φ x * ⟪∇ χ x, g x⟫_ℝ)) + (φ x * Δ χ x) * u x := by
        simp only [f₀, smul_eq_mul]; ring
      have h1g : Integrable (fun x ↦ φ x * (χ x * f x) +
          2 * (φ x * ⟪∇ χ x, g x⟫_ℝ)) volume := hint1.add (hint_g.const_mul 2)
      simp_rw [hpt]
      rw [integral_add h1g hint3, integral_add hint1 (hint_g.const_mul 2), integral_const_mul]
    have heq_main : ∫ x, Δ (φ : E → ℝ) x • u₀ x ∂volume =
        ∫ x, Δ (φ : E → ℝ) x * (χ x * u x) ∂volume := rfl
    rw [heq_main, hsplit3]
    linarith [hlap_φχ, hsplit1, hsplit2, hibp_sum]
  -- Step 4: Mollify `u₀` by shrinking normalized bumps `σ k`, prove exact identities
  -- `∇(w k) = σ k ⋆ g₀` and `Δ(w k) = σ k ⋆ f₀`, and apply whole-space Calderón–Zygmund!
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    { rIn := (2 * ((k : ℝ) + 1))⁻¹
      rOut := ((k : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := inv_strictAnti₀ (by positivity) (by linarith) }
  have hρ_lim : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let σ : ℕ → E → ℝ := fun k ↦ (ρ k).normed volume
  let w : ℕ → E → ℝ := fun k ↦ u₀ ⋆[lsmul ℝ ℝ, volume] σ k
  have hw_sm (k : ℕ) : ContDiff ℝ ∞ (w k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_right _ hu₀_loc (ρ k).contDiff_normed
  have hw_cpt (k : ℕ) : HasCompactSupport (w k) :=
    hu₀_cpt.convolution _ (ρ k).hasCompactSupport_normed
  let s : ℕ → 𝓢(E, ℝ) := fun k ↦ (hw_cpt k).toSchwartzMap (hw_sm k)
  have hs_coe (k : ℕ) : (s k : E → ℝ) = w k :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- Exact identity `Δ (w k) = σ k ⋆ f₀`.
  have hw_lap (k : ℕ) : Δ (w k) = σ k ⋆[lsmul ℝ ℝ, volume] f₀ := by
    rw [HasCompactSupport.laplacian_convolution_right _ (ρ k).hasCompactSupport_normed
      hu₀_loc ((ρ k).contDiff_normed (n := (2 : ℕ∞)))]
    ext x
    let ex : E ≃ᵃⁱ[ℝ] E :=
      (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ E x)
    have hex_apply (t : E) : ex t = x - t := by
      change x +ᵥ (-t) = x - t; rw [vadd_eq_add, sub_eq_add_neg]
    have hex_sm : ContDiff ℝ ∞ (fun t : E ↦ ex t) := by
      have : (fun t : E ↦ ex t) = fun t ↦ x - t := funext hex_apply
      rw [this]; exact contDiff_const.sub contDiff_id
    let φkx : 𝓓(⊤, ℝ) :=
      ⟨fun t ↦ σ k (ex t),
        (ρ k).contDiff_normed.comp hex_sm,
        (ρ k).hasCompactSupport_normed.comp_homeomorph ex.toHomeomorph,
        subset_univ _⟩
    have hlap_φ (t : E) : Δ (φkx : E → ℝ) t = Δ (σ k) (x - t) := by
      have heq : (φkx : E → ℝ) = σ k ∘ ex := rfl
      rw [heq, congrFun (laplacian_comp_affineIsometryEquiv_right ex (σ k)) t,
        Function.comp_apply, hex_apply]
    have h1 : (u₀ ⋆[lsmul ℝ ℝ, volume] Δ (σ k)) x =
        ∫ t, Δ (φkx : E → ℝ) t • u₀ t ∂volume := by
      simp only [convolution_def, lsmul_apply, smul_eq_mul, hlap_φ, mul_comm]
    rw [h1, hu₀_lap_top φkx]
    have h2 : ∫ t, (φkx : E → ℝ) t • f₀ t ∂volume = ∫ t, σ k (x - t) * f₀ t ∂volume := by
      simp only [φkx, TestFunction.coe_mk, hex_apply, smul_eq_mul]
    rw [h2, convolution_def]
    simpa only [lsmul_apply, smul_eq_mul, sub_sub_cancel] using
      (integral_sub_left_eq_self (fun t ↦ σ k (x - t) * f₀ t) volume x).symm
  -- Exact identity `∇ (w k) = σ k ⋆ g₀`.
  have hw_grad (k : ℕ) : ∇ (w k) = σ k ⋆[lsmul ℝ ℝ, volume] g₀ := by
    ext x
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left,
      (ρ k).hasCompactSupport_normed.fderiv_convolution_right_apply (lsmul ℝ ℝ)
        hu₀_loc ((ρ k).contDiff_normed (n := (1 : ℕ∞)))]
    let ex : E ≃ᵃⁱ[ℝ] E :=
      (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ E x)
    have hex_apply (t : E) : ex t = x - t := by
      change x +ᵥ (-t) = x - t; rw [vadd_eq_add, sub_eq_add_neg]
    have hex_sm : ContDiff ℝ ∞ (fun t : E ↦ ex t) := by
      have : (fun t : E ↦ ex t) = fun t ↦ x - t := funext hex_apply
      rw [this]; exact contDiff_const.sub contDiff_id
    let φkx : 𝓓(⊤, ℝ) :=
      ⟨fun t ↦ σ k (ex t),
        (ρ k).contDiff_normed.comp hex_sm,
        (ρ k).hasCompactSupport_normed.comp_homeomorph ex.toHomeomorph,
        subset_univ _⟩
    have hld (t : E) : lineDeriv ℝ (φkx : E → ℝ) t v = -fderiv ℝ (σ k) (x - t) v := by
      rw [(φkx.contDiff.differentiable (by simp) t).lineDeriv_eq_fderiv]
      have hsub : HasFDerivAt (fun y : E ↦ x - y) (-ContinuousLinearMap.id ℝ E) t := by
        simpa [Pi.sub_def] using (hasFDerivAt_const x t).sub (hasFDerivAt_id t)
      have hcomp : HasFDerivAt (fun y : E ↦ σ k (x - y))
          ((fderiv ℝ (σ k) (x - t)).comp (-ContinuousLinearMap.id ℝ E)) t := by
        have hσ := ((ρ k).contDiff_normed (μ := volume) (n := (1 : ℕ∞))).differentiable
          one_ne_zero (x - t)
        exact hσ.hasFDerivAt.comp t hsub
      have heq : (φkx : E → ℝ) = fun y ↦ σ k (x - y) :=
        funext fun y ↦ congrArg (σ k) (hex_apply y)
      rw [heq, hcomp.fderiv]
      simp
    have hweak := (hu₀_weak_top.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul
      φkx
    have h1 : (u₀ ⋆[lsmul ℝ ℝ, volume] fun y ↦ fderiv ℝ (σ k) y v) x =
        -∫ t, lineDeriv ℝ (φkx : E → ℝ) t v • u₀ t ∂volume := by
      rw [convolution_def, ← integral_neg]
      congr 1 with t
      simp only [lsmul_apply, smul_eq_mul, hld]; ring
    rw [h1, hweak, neg_neg]
    have h2 : ∫ t, (φkx : E → ℝ) t • innerSL ℝ (g₀ t) v ∂volume =
        ∫ t, ⟪σ k t • g₀ (x - t), v⟫_ℝ ∂volume := by
      have hpt : (fun t ↦ (φkx : E → ℝ) t • innerSL ℝ (g₀ t) v) =
          fun t ↦ ⟪σ k (x - t) • g₀ t, v⟫_ℝ := by
        ext t
        simp only [φkx, TestFunction.coe_mk, hex_apply, innerSL_apply_apply,
          inner_smul_left, smul_eq_mul, conj_trivial]
      rw [hpt]
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun t ↦ ⟪σ k (x - t) • g₀ t, v⟫_ℝ) volume x).symm
    rw [h2, convolution_def]
    have hint_conv : Integrable (fun t ↦ σ k t • g₀ (x - t)) volume :=
      (ρ k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        ((ρ k).contDiff_normed (n := (0 : ℕ∞))).continuous hg₀_loc x
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_conv
    simpa only [innerSL_apply_apply, real_inner_comm v, lsmul_apply] using hcomm
  -- Step 5: `Δ(w k)` is Cauchy in `L^p`, so by Calderón–Zygmund `fderiv ℝ (∇(w k))` is Cauchy
  -- in `Lp (E →L[ℝ] E) p volume` and converges to some `HL : Lp (E →L[ℝ] E) p volume`.
  have hlap_tendsto : Tendsto (fun k ↦ eLpNorm (Δ (w k) - f₀) p volume) atTop (𝓝 0) := by
    simpa only [hw_lap] using tendsto_eLpNorm_normed_convolution_sub hp_top hρ_lim hf₀_mem
  have hgrad_tendsto : Tendsto (fun k ↦ eLpNorm (∇ (w k) - g₀) p volume) atTop (𝓝 0) := by
    simpa only [hw_grad] using tendsto_eLpNorm_normed_convolution_sub hp_top hρ_lim hg₀_mem
  obtain ⟨C, hCZ⟩ := exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real (V := E) hp hp_top
  have hH_mem (k : ℕ) : MemLp (fderiv ℝ (∇ (w k))) p volume := by
    have hsm1 : ContDiff ℝ ∞ (∇ (w k)) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
        ((hw_sm k).fderiv_right (m := ∞) (by simp))
    have hsm2 : ContDiff ℝ ∞ (fderiv ℝ (∇ (w k))) := hsm1.fderiv_right (m := ∞) (by simp)
    have hts : tsupport (fderiv ℝ (∇ (w k))) ⊆ tsupport (w k) := by
      refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _))
      by_contra hnot
      have h0 : w k =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      have hg0 : ∇ (w k) =ᶠ[𝓝 x] 0 := h0.eventuallyEq_nhds.mono fun y hy ↦ by
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (w k) y) = 0
        rw [hy.fderiv_eq]
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun _ ↦ (0 : ℝ)) y) = 0
        simp
      exact hx (by
        rw [hg0.fderiv_eq]
        change fderiv ℝ (fun _ ↦ (0 : E)) x = 0
        simp)
    exact hsm2.continuous.memLp_of_hasCompactSupport
      ((hw_cpt k).of_isClosed_subset (isClosed_tsupport _) hts)
  let H_Lp : ℕ → Lp (E →L[ℝ] E) p volume := fun k ↦ (hH_mem k).toLp (fderiv ℝ (∇ (w k)))
  have hlap_mem (k : ℕ) : MemLp (Δ (w k)) p volume := by
    rw [hw_lap k]
    exact (Lp.memLp (normedBumpLp hp_top (ρ k) volume (hf₀_mem.toLp f₀))).ae_eq
      (normedBumpLp_ae_eq_convolution hp_top (ρ k) hf₀_mem)
  let lap_Lp : ℕ → Lp ℝ p volume := fun k ↦ (hlap_mem k).toLp (Δ (w k))
  have hlap_Lp_tendsto : Tendsto lap_Lp atTop (𝓝 (hf₀_mem.toLp f₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlap_tendsto.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hlap_mem k).coeFn_toLp, hf₀_mem.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, Pi.sub_apply, h1, h2]
  have hCZ_diff (k m : ℕ) :
      dist (H_Lp k) (H_Lp m) ≤ (C : ℝ) * dist (lap_Lp k) (lap_Lp m) := by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    have hdiff_H : eLpNorm (⇑(H_Lp k - H_Lp m)) p volume ≤
        eLpNorm (iteratedFDeriv ℝ 2 ⇑(s k - s m)) p volume := by
      have h1 : eLpNorm (⇑(H_Lp k - H_Lp m)) p volume =
          eLpNorm (fun x ↦ fderiv ℝ (∇ (w k - w m)) x) p volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (H_Lp k) (H_Lp m),
          (hH_mem k).coeFn_toLp, (hH_mem m).coeFn_toLp] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
        have hgrad_sub : ∇ (w k - w m) = ∇ (w k) - ∇ (w m) := by
          ext y
          change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (w k - w m) y) = _
          rw [fderiv_sub ((hw_sm k).differentiable (by simp) y)
            ((hw_sm m).differentiable (by simp) y), map_sub]; rfl
        rw [hgrad_sub, fderiv_sub]
        · exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
            ((hw_sm k).fderiv_right (m := ∞) (by simp))).differentiable (by simp) x
        · exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
            ((hw_sm m).fderiv_right (m := ∞) (by simp))).differentiable (by simp) x
      rw [h1]
      have hsm_sub : ContDiff ℝ ∞ (fderiv ℝ (∇ (w k - w m))) :=
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
          (((hw_sm k).sub (hw_sm m)).fderiv_right (m := ∞) (by simp))).fderiv_right
          (m := ∞) (by simp)
      refine eLpNorm_mono hsm_sub.continuous.aestronglyMeasurable fun x ↦ ?_
      have hcoe : (⇑(s k - s m) : E → ℝ) = w k - w m := by
        ext y; simp [hs_coe]
      rw [hcoe]
      exact norm_fderiv_gradient_le_iteratedFDeriv_two
        ((((hw_sm k).sub (hw_sm m)).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
    have hdiff_lap : eLpNorm (⇑(Δ (s k - s m) : 𝓢(E, ℝ))) p volume =
        eLpNorm (⇑(lap_Lp k - lap_Lp m)) p volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (lap_Lp k) (lap_Lp m),
        (hlap_mem k).coeFn_toLp, (hlap_mem m).coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, SchwartzMap.laplacian_apply]
      have hcoe : (⇑(s k - s m) : E → ℝ) = w k - w m := by ext y; simp [hs_coe]
      rw [hcoe]
      let b := stdOrthonormalBasis ℝ E
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w k - w m) b) x,
        congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w k) b) x,
        congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w m) b) x,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDeriv_sub_apply ((hw_sm k).contDiffAt.of_le (by simp))
        ((hw_sm m).contDiffAt.of_le (by simp))]; rfl
    have hle_enn : eLpNorm (⇑(H_Lp k - H_Lp m)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (⇑(lap_Lp k - lap_Lp m)) p volume :=
      hdiff_H.trans ((hCZ (s k - s m)).trans_eq (by rw [hdiff_lap]))
    have hfin : eLpNorm (⇑(lap_Lp k - lap_Lp m)) p volume ≠ ⊤ := (Lp.memLp _).eLpNorm_ne_top
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hto
  have hH_cauchy : CauchySeq H_Lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlap_Lp_tendsto.cauchySeq
      (ε / ((C : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    calc dist (H_Lp k) (H_Lp m)
        ≤ (C : ℝ) * dist (lap_Lp k) (lap_Lp m) := hCZ_diff k m
      _ ≤ ((C : ℝ) + 1) * dist (lap_Lp k) (lap_Lp m) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((C : ℝ) + 1) * (ε / ((C : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (hN k hk m hm) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨HL, hHL_lim⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  -- Step 6: Pass to the weak derivative limit on `ball x₀ r`.
  have hg_eq_g₀ (x : E) (hx : x ∈ ball x₀ r) : g₀ x = g x := by
    have hmem : x ∈ interior (χ ⁻¹' {1}) := hχ_one (ball_subset_closedBall hx)
    have hχ1 : χ =ᶠ[𝓝 x] 1 := Filter.eventually_iff_exists_mem.2
      ⟨interior (χ ⁻¹' {1}), isOpen_interior.mem_nhds hmem, fun y hy ↦ interior_subset hy⟩
    have hχx : χ x = 1 := hχ1.self_of_nhds
    have hgrad0 : ∇ χ x = 0 := by
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ χ x) = 0
      rw [hχ1.fderiv_eq]
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun _ ↦ (1 : ℝ)) x) = 0
      simp
    simp [g₀, hχx, hgrad0]
  have hvol_fin : (volume (ball x₀ r)) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp.le
      have : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith) measure_ball_lt_top.ne
  have hgrad_L1 : Tendsto (fun k ↦ ∫⁻ x in ball x₀ r, ‖∇ (w k) x - g x‖ₑ ∂volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k ↦ eLpNorm (∇ (w k) - g₀) p volume *
          (volume (ball x₀ r)) ^ (1 - 1 / p.toReal)) atTop (𝓝 0) by
        simpa using ENNReal.Tendsto.mul_const hgrad_tendsto (Or.inr hvol_fin))
      (fun _ ↦ bot_le) fun k ↦ ?_
    have h1 : ∫⁻ x in ball x₀ r, ‖∇ (w k) x - g x‖ₑ ∂volume =
        ∫⁻ x in ball x₀ r, ‖(∇ (w k) - g₀) x‖ₑ ∂volume :=
      setLIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        simp [Pi.sub_apply, hg_eq_g₀ x hx]
    rw [h1]
    have hsm_k : ContDiff ℝ ∞ (∇ (w k)) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
        ((hw_sm k).fderiv_right (m := ∞) (by simp))
    refine (lintegral_restrict_ball_le_eLpNorm hp.le
      (hsm_k.continuous.aestronglyMeasurable.sub hg₀_mem.aestronglyMeasurable).restrict).trans ?_
    gcongr
    exact Measure.restrict_le_self
  have hH_eLp_tendsto :
      Tendsto (fun k ↦ eLpNorm (fderiv ℝ (∇ (w k)) - (HL : E → E →L[ℝ] E)) p volume)
        atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' H_Lp HL).1 hHL_lim).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [(hH_mem k).coeFn_toLp] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, hx]
  have hH_L1 : Tendsto (fun k ↦
      ∫⁻ x in ball x₀ r, ‖fderiv ℝ (∇ (w k)) x - (HL : E → E →L[ℝ] E) x‖ₑ ∂volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k ↦ eLpNorm (fderiv ℝ (∇ (w k)) - (HL : E → E →L[ℝ] E)) p volume *
          (volume (ball x₀ r)) ^ (1 - 1 / p.toReal)) atTop (𝓝 0) by
        simpa using ENNReal.Tendsto.mul_const hH_eLp_tendsto (Or.inr hvol_fin))
      (fun _ ↦ bot_le) fun k ↦ ?_
    refine (lintegral_restrict_ball_le_eLpNorm hp.le
      ((hH_mem k).aestronglyMeasurable.sub (Lp.memLp HL).aestronglyMeasurable).restrict).trans ?_
    gcongr
    exact Measure.restrict_le_self
  have hweak_k (k : ℕ) : HasWeakFDerivOn volume Br (∇ (w k)) (fderiv ℝ (∇ (w k))) := by
    have hsm_k : ContDiff ℝ ∞ (∇ (w k)) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
        ((hw_sm k).fderiv_right (m := ∞) (by simp))
    exact hasWeakFDerivOn_of_differentiableOn
      ((hsm_k.fderiv_right (m := 1) (by simp)).continuous.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hsm_k.differentiable (by simp) x
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hHL_mem_Br : MemLp (HL : E → E →L[ℝ] E) p (volume.restrict (ball x₀ r)) :=
    (Lp.memLp HL).restrict (ball x₀ r)
  have hHL_loc_v (v : E) :
      LocallyIntegrableOn (fun x ↦ (HL : E → E →L[ℝ] E) x v) (ball x₀ r) volume := by
    have hv : MemLp (fun x ↦ (HL : E → E →L[ℝ] E) x v) p (volume.restrict (ball x₀ r)) :=
      (ContinuousLinearMap.apply ℝ E v).comp_memLp' hHL_mem_Br
    exact IntegrableOn.locallyIntegrableOn (hv.integrable hp.le)
  refine ⟨(HL : E → E →L[ℝ] E), ?_, hHL_mem_Br⟩
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (IntegrableOn.locallyIntegrableOn
      ((hg_mem.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)).integrable
        hp.le))
    hHL_loc_v hweak_k hgrad_L1 hH_L1

end SingleStepW2p

section SobolevBootstrap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
private lemma memLp_rhs_ball_of_memLp {ι : Type*} [Fintype ι] {Ω : Opens E}
    {u F : ι → E → ℝ} {g : ι → E → E} {c : ι → ι → E → ℝ} {B : ι → ι → E → E}
    (hF_cont : ∀ a, ContinuousOn (F a) Ω)
    (hc_cont : ∀ a b, ContinuousOn (c a b) Ω)
    (hB_cont : ∀ a b, ContinuousOn (B a b) Ω)
    {x₀ : E} {R : ℝ} (hBR : closedBall x₀ R ⊆ Ω) {p : ℝ≥0∞}
    (hu_p : ∀ a, MemLp (u a) p (volume.restrict (ball x₀ R)))
    (hg_p : ∀ a, MemLp (g a) p (volume.restrict (ball x₀ R))) (a : ι) :
    MemLp (fun x ↦ F a x + ∑ b : ι, c a b x * u b x + ∑ b : ι, ⟪B a b x, g b x⟫_ℝ)
      p (volume.restrict (ball x₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hBsub : ball x₀ R ⊆ closedBall x₀ R := ball_subset_closedBall
  have hF_m : MemLp (F a) p (volume.restrict (ball x₀ R)) := by
    obtain ⟨MF, hMF⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      ((hF_cont a).mono hBR)
    refine (memLp_const (max MF 0) (μ := volume.restrict (ball x₀ R))).of_le ?_
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx ↦ ?_))
    · exact ((hF_cont a).mono (hBsub.trans hBR)).aestronglyMeasurable measurableSet_ball
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact (hMF x (hBsub hx)).trans (le_max_left _ _)
  have hc_m (b : ι) : MemLp (fun x ↦ c a b x * u b x) p (volume.restrict (ball x₀ R)) := by
    obtain ⟨Mc, hMc⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      ((hc_cont a b).mono hBR)
    refine (hu_p b).of_le_mul (c := max Mc 0)
      ((((hc_cont a b).mono (hBsub.trans hBR)).aestronglyMeasurable measurableSet_ball).mul
        (hu_p b).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx ↦ ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMc x (hBsub hx)).trans (le_max_left _ _)) (norm_nonneg _)
  have hB_m (b : ι) : MemLp (fun x ↦ ⟪B a b x, g b x⟫_ℝ) p (volume.restrict (ball x₀ R)) := by
    obtain ⟨MB, hMB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      ((hB_cont a b).mono hBR)
    refine (hg_p b).of_le_mul (c := max MB 0)
      ((((hB_cont a b).mono (hBsub.trans hBR)).aestronglyMeasurable measurableSet_ball).inner
        (hg_p b).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx ↦ ?_))
    exact (abs_real_inner_le_norm (B a b x) (g b x)).trans
      (mul_le_mul_of_nonneg_right ((hMB x (hBsub hx)).trans (le_max_left _ _)) (norm_nonneg _))
  exact (hF_m.add (memLp_finsetSum Finset.univ fun b _ ↦ hc_m b)).add
    (memLp_finsetSum Finset.univ fun b _ ↦ hB_m b)

omit [Nontrivial E] in
private lemma sobolev_bootstrap_step {ι : Type*} [Fintype ι] {Ω : Opens E}
    {u F : ι → E → ℝ} {g : ι → E → E} {c : ι → ι → E → ℝ} {B : ι → ι → E → E}
    (hF_cont : ∀ a, ContinuousOn (F a) Ω)
    (hc_cont : ∀ a b, ContinuousOn (c a b) Ω)
    (hB_cont : ∀ a b, ContinuousOn (B a b) Ω)
    (hu_weak : ∀ a, HasWeakFDerivOn volume Ω (u a) (fun x ↦ innerSL ℝ (g a x)))
    (hu_lap : ∀ a (φ : 𝓓(Ω, ℝ)),
      ∫ x, Δ (φ : E → ℝ) x • u a x ∂volume =
        ∫ x, (φ : E → ℝ) x •
          (F a x + ∑ b : ι, c a b x * u b x + ∑ b : ι, ⟪B a b x, g b x⟫_ℝ) ∂volume)
    {x₀ : E} {r_in r_out : ℝ} (hr_lt : r_in < r_out)
    (hBout : closedBall x₀ r_out ⊆ Ω)
    {p q : ℝ≥0} (hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞)) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹)
    (hprev : ∀ b : ι, MemLp (u b) (p : ℝ≥0∞) (volume.restrict (ball x₀ r_out)) ∧
      MemLp (g b) (p : ℝ≥0∞) (volume.restrict (ball x₀ r_out))) :
    ∀ b : ι, MemLp (u b) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) ∧
      MemLp (g b) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) := ⟨hp1.le⟩
  let b_onb := stdOrthonormalBasis ℝ E
  let r_mid : ℝ := (r_in + r_out) / 2
  have hrm_gt : r_in < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt : r_mid < r_out := by dsimp only [r_mid]; linarith
  have hBout_ball : ball x₀ r_out ⊆ Ω := ball_subset_closedBall.trans hBout
  let Bmid : Opens E := ⟨ball x₀ r_mid, isOpen_ball⟩
  have hBmid_sub : (Bmid : Set E) ⊆ Ω := (ball_subset_ball hrm_lt.le).trans hBout_ball
  have hclos_cpt : IsCompact (closure (ball x₀ r_in)) :=
    (isCompact_closedBall x₀ r_in).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hclos_sub : closure (ball x₀ r_in) ⊆ Bmid :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hrm_gt)
  obtain ⟨Cs, hCs⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume)
    (Ω := Bmid) hpq hgap hclos_cpt hclos_sub
  intro b
  have hu_next : MemLp (u b) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) := by
    have hu_mid : MemLp (u b) (p : ℝ≥0∞) (volume.restrict Bmid) :=
      (hprev b).1.mono_measure (Measure.restrict_mono (ball_subset_ball hrm_lt.le) le_rfl)
    have hDu_mem : MemLp (fun x ↦ innerSL ℝ (g b x)) (p : ℝ≥0∞) (volume.restrict Bmid) :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp_memLp'
        ((hprev b).2.mono_measure (Measure.restrict_mono (ball_subset_ball hrm_lt.le) le_rfl))
    have hu_weak_mid : HasWeakFDerivOn volume Bmid (u b) (fun x ↦ innerSL ℝ (g b x)) :=
      (hu_weak b).mono hBmid_sub
    obtain ⟨w_u, hw_u, _⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mid hDu_mem hu_weak_mid
    have hw_ae : W1p.value w_u =ᵐ[volume.restrict (ball x₀ r_in)] u b :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrm_gt.le) hw_u
    have hfin : eLpNorm (u b) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) < ⊤ := by
      rw [← eLpNorm_congr_ae hw_ae]
      exact (hCs w_u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by finiteness))
    exact hfin
  obtain ⟨Hb, hHb_weak, hHb_mem⟩ := exists_hasWeakFDerivOn_gradient_ball_of_weak_laplacian
    hp1 ENNReal.coe_ne_top hrm_lt (hprev b).1 (hprev b).2
    (memLp_rhs_ball_of_memLp hF_cont hc_cont hB_cont hBout
      (fun c0 ↦ (hprev c0).1) (fun c0 ↦ (hprev c0).2) b)
    ((hu_weak b).mono hBout_ball) fun φ ↦ by
      let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
        φ.tsupport_subset.trans hBout_ball⟩
      exact hu_lap b φΩ
  have hg_coord_next (j) : MemLp (fun x ↦ ⟪g b x, b_onb j⟫_ℝ) (q : ℝ≥0∞)
      (volume.restrict (ball x₀ r_in)) := by
    let Lj : E →L[ℝ] ℝ := innerSL ℝ (b_onb j)
    have hgj_eq : (fun x ↦ ⟪g b x, b_onb j⟫_ℝ) = fun x ↦ Lj (g b x) := by
      ext x; simp [Lj, innerSL_apply_apply, real_inner_comm]
    rw [hgj_eq]
    have hgj_weak : HasWeakFDerivOn volume Bmid (fun x ↦ Lj (g b x))
        (fun x ↦ Lj.comp (Hb x)) := hHb_weak.clm_comp Lj
    have hgj_mem : MemLp (fun x ↦ Lj (g b x)) (p : ℝ≥0∞) (volume.restrict Bmid) :=
      Lj.comp_memLp'
        ((hprev b).2.mono_measure (Measure.restrict_mono (ball_subset_ball hrm_lt.le) le_rfl))
    have hDgj_mem : MemLp (fun x ↦ Lj.comp (Hb x)) (p : ℝ≥0∞) (volume.restrict Bmid) :=
      (ContinuousLinearMap.compL ℝ E E ℝ Lj).comp_memLp' hHb_mem
    obtain ⟨w_j, hw_j, _⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hgj_mem hDgj_mem hgj_weak
    have hw_ae : W1p.value w_j =ᵐ[volume.restrict (ball x₀ r_in)] fun x ↦ Lj (g b x) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrm_gt.le) hw_j
    have hfin : eLpNorm (fun x ↦ Lj (g b x)) (q : ℝ≥0∞)
        (volume.restrict (ball x₀ r_in)) < ⊤ := by
      rw [← eLpNorm_congr_ae hw_ae]
      exact (hCs w_j).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by finiteness))
    exact hfin
  have hg_next : MemLp (g b) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) := by
    have hsum_eq : g b = fun x ↦ ∑ j, ⟪g b x, b_onb j⟫_ℝ • b_onb j := by
      ext x; exact (b_onb.sum_repr' (g b x)).symm.trans (Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm])
    rw [hsum_eq]
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    have hsmul : MemLp (fun x ↦ (ContinuousLinearMap.smulRightL ℝ ℝ E 1 (b_onb j))
        ⟪g b x, b_onb j⟫_ℝ) (q : ℝ≥0∞) (volume.restrict (ball x₀ r_in)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E 1 (b_onb j)).comp_memLp' (hg_coord_next j)
    exact hsmul.ae_eq (.of_forall fun x ↦ by simp)
  exact ⟨hu_next, hg_next⟩

private lemma continuousAt_preciseRepresentative_gradient_coord {ι : Type*} [Fintype ι]
    {Ω : Opens E} {u F : ι → E → ℝ} {g : ι → E → E} {c : ι → ι → E → ℝ} {B : ι → ι → E → E}
    (hF_cont : ∀ a, ContinuousOn (F a) Ω)
    (hc_cont : ∀ a b, ContinuousOn (c a b) Ω)
    (hB_cont : ∀ a b, ContinuousOn (B a b) Ω)
    (hH1_loc : ∀ a (K : Set E), IsCompact K → K ⊆ Ω →
      MemLp (u a) 2 (volume.restrict K) ∧ MemLp (g a) 2 (volume.restrict K))
    (hu_weak : ∀ a, HasWeakFDerivOn volume Ω (u a) (fun x ↦ innerSL ℝ (g a x)))
    (hu_lap : ∀ a (φ : 𝓓(Ω, ℝ)),
      ∫ x, Δ (φ : E → ℝ) x • u a x ∂volume =
        ∫ x, (φ : E → ℝ) x •
          (F a x + ∑ b : ι, c a b x * u b x + ∑ b : ι, ⟪B a b x, g b x⟫_ℝ) ∂volume)
    (a : ι) (v₀ : E) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ContinuousAt (preciseRepresentative volume fun x ↦ ⟪g a x, v₀⟫_ℝ) x₀ := by
  let d : ℕ := finrank ℝ E
  have hd_pos : 0 < d := finrank_pos
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  obtain ⟨R, hR, hBR⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  let p_nn : ℕ → ℝ≥0 := fun k ↦
    ⟨(2 * (d : ℝ)) / max ((d : ℝ) - (k : ℝ)) 1, by positivity⟩
  let rad : ℕ → ℝ := fun k ↦ R * (1 - (k : ℝ) / (2 * (d : ℝ)))
  have hp_val {k : ℕ} (hk : k ≤ d - 1) :
      (p_nn k : ℝ) = (2 * (d : ℝ)) / ((d : ℝ) - (k : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) - (k : ℝ) := by
      have : k + 1 ≤ d := by omega
      have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    change (2 * (d : ℝ)) / max ((d : ℝ) - (k : ℝ)) 1 = _
    rw [max_eq_left hge1]
  have hp_ge_two {k : ℕ} (hk : k ≤ d - 1) : (2 : ℝ) ≤ (p_nn k : ℝ) := by
    rw [hp_val hk]
    have hpos : (0 : ℝ) < (d : ℝ) - (k : ℝ) := by
      have : k + 1 ≤ d := by omega
      have : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    rw [le_div_iff₀ hpos]
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hrad_pos {k : ℕ} (hk : k ≤ d - 1) : R / 2 < rad k := by
    have hlt : (k : ℝ) < (d : ℝ) := Nat.cast_lt.2 (by omega)
    have hdiv : (k : ℝ) / (2 * (d : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [rad]; nlinarith
  have hrad_le {k : ℕ} : rad k ≤ R := by
    dsimp only [rad]
    have : (0 : ℝ) ≤ (k : ℝ) / (2 * (d : ℝ)) := by positivity
    nlinarith
  have hrad_strict {k : ℕ} : rad (k + 1) < rad k := by
    dsimp only [rad]
    have hlt : (k : ℝ) / (2 * (d : ℝ)) < ((k + 1 : ℕ) : ℝ) / (2 * (d : ℝ)) := by
      gcongr; exact_mod_cast Nat.lt_succ_self k
    nlinarith
  have hind : ∀ k : ℕ, k ≤ d - 1 →
      ∀ b : ι, MemLp (u b) (p_nn k : ℝ≥0∞) (volume.restrict (ball x₀ (rad k))) ∧
        MemLp (g b) (p_nn k : ℝ≥0∞) (volume.restrict (ball x₀ (rad k))) := by
    intro k
    induction k with
    | zero =>
      intro hk b
      have hp0 : (p_nn 0 : ℝ≥0∞) = 2 := by
        have hv : (p_nn 0 : ℝ) = 2 := by
          rw [hp_val hk]; simp only [Nat.cast_zero, sub_zero]
          field_simp [hd_real_pos.ne']
        have hnn : p_nn 0 = 2 := by exact_mod_cast hv
        rw [hnn]; rfl
      have hr0 : rad 0 = R := by simp [rad]
      rw [hp0, hr0]
      have h2 := hH1_loc b (closedBall x₀ R) (isCompact_closedBall x₀ R) hBR
      exact ⟨h2.1.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
        h2.2.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ d - 1 := by omega
      have hpk_gt1 : (1 : ℝ≥0∞) < (p_nn k : ℝ≥0∞) := by
        have : (1 : ℝ) < (p_nn k : ℝ) := lt_of_lt_of_le (by norm_num) (hp_ge_two hk)
        exact_mod_cast this
      have hqs : p_nn k ≤ p_nn (k + 1) := by
        change (p_nn k : ℝ) ≤ (p_nn (k + 1) : ℝ)
        rw [hp_val hk, hp_val hk1]
        have hpos1 : (0 : ℝ) < (d : ℝ) - ((k + 1 : ℕ) : ℝ) := by
          have : k + 2 ≤ d := by omega
          have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        exact div_le_div_of_nonneg_left (by positivity) hpos1 (by push_cast; linarith)
      have hgap : (p_nn k : ℝ)⁻¹ - (p_nn (k + 1) : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
        rw [hp_val hk, hp_val hk1, inv_div, inv_div]
        have hsub : ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ)) -
            ((d : ℝ) - ((k + 1 : ℕ) : ℝ)) / (2 * (d : ℝ)) = 1 / (2 * (d : ℝ)) := by
          push_cast; ring
        rw [hsub, show (finrank ℝ E : ℝ) = (d : ℝ) from rfl, one_div]
        exact inv_strictAnti₀ hd_real_pos (by linarith)
      exact sobolev_bootstrap_step hF_cont hc_cont hB_cont hu_weak hu_lap hrad_strict
        ((closedBall_subset_closedBall hrad_le).trans hBR) hpk_gt1 hqs hgap (ih hk)
  have htop_step := hind (d - 1) le_rfl
  have hp_top_val : (p_nn (d - 1) : ℝ) = 2 * (d : ℝ) := by
    rw [hp_val le_rfl]
    have h1 : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      have : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
      linarith
    rw [h1, div_one]
  have hp_gt1 : (1 : ℝ≥0∞) < (p_nn (d - 1) : ℝ≥0∞) := by
    have : (1 : ℝ) < (p_nn (d - 1) : ℝ) := by linarith [hp_ge_two (k := d - 1) le_rfl]
    exact_mod_cast this
  have : Fact ((1 : ℝ≥0∞) ≤ (p_nn (d - 1) : ℝ≥0∞)) := ⟨hp_gt1.le⟩
  have hBtop_sub_Ω : closedBall x₀ (rad (d - 1)) ⊆ Ω :=
    (closedBall_subset_closedBall hrad_le).trans hBR
  have hBtop_ball_sub_Ω : ball x₀ (rad (d - 1)) ⊆ Ω := ball_subset_closedBall.trans hBtop_sub_Ω
  obtain ⟨Ha, hHa_weak, hHa_mem⟩ := exists_hasWeakFDerivOn_gradient_ball_of_weak_laplacian
    hp_gt1 ENNReal.coe_ne_top (hrad_pos le_rfl) (htop_step a).1 (htop_step a).2
    (memLp_rhs_ball_of_memLp hF_cont hc_cont hB_cont hBtop_sub_Ω
      (fun b ↦ (htop_step b).1) (fun b ↦ (htop_step b).2) a)
    ((hu_weak a).mono hBtop_ball_sub_Ω) fun φ ↦ by
      let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
        φ.tsupport_subset.trans hBtop_ball_sub_Ω⟩
      exact hu_lap a φΩ
  let Lv : E →L[ℝ] ℝ := innerSL ℝ v₀
  have hgv_eq : (fun x ↦ ⟪g a x, v₀⟫_ℝ) = fun x ↦ Lv (g a x) := by
    ext x; simp [Lv, innerSL_apply_apply, real_inner_comm]
  let Bhalf : Opens E := ⟨ball x₀ (R / 2), isOpen_ball⟩
  have hgv_mem : MemLp (fun x ↦ Lv (g a x)) (p_nn (d - 1) : ℝ≥0∞) (volume.restrict Bhalf) :=
    Lv.comp_memLp' ((htop_step a).2.mono_measure
      (Measure.restrict_mono (ball_subset_ball (hrad_pos le_rfl).le) le_rfl))
  have hDgv_mem : MemLp (fun x ↦ Lv.comp (Ha x)) (p_nn (d - 1) : ℝ≥0∞) (volume.restrict Bhalf) :=
    (ContinuousLinearMap.compL ℝ E E ℝ Lv).comp_memLp' hHa_mem
  have hgv_weak : HasWeakFDerivOn volume Bhalf (fun x ↦ Lv (g a x)) (fun x ↦ Lv.comp (Ha x)) :=
    hHa_weak.clm_comp Lv
  obtain ⟨wi, hwi_ae, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hgv_mem hDgv_mem hgv_weak
  have hp_gt_d : (finrank ℝ E : ℝ≥0∞) < (p_nn (d - 1) : ℝ≥0∞) := by
    have : (finrank ℝ E : ℝ) < (p_nn (d - 1) : ℝ) := by
      rw [hp_top_val, show (finrank ℝ E : ℝ) = (d : ℝ) from rfl]; linarith
    exact_mod_cast this
  have hwi_cont : ContinuousOn (preciseRepresentative volume (W1p.value wi)) Bhalf :=
    W1p.continuousOn_preciseRepresentative hp_gt_d wi
  have hpr_eq : ∀ x ∈ ball x₀ (R / 2),
      preciseRepresentative volume (fun y ↦ ⟪g a y, v₀⟫_ℝ) x =
        preciseRepresentative volume (W1p.value wi) x := fun x hx ↦ by
    rw [hgv_eq]
    exact preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds hx) hwi_ae.symm
  exact (hwi_cont.continuousAt (ball_mem_nhds x₀ (half_pos hR))).congr
    (Filter.eventually_iff_exists_mem.2
      ⟨ball x₀ (R / 2), ball_mem_nhds x₀ (half_pos hR), fun x hx ↦ (hpr_eq x hx).symm⟩)

/-- **Elliptic `C¹` interior regularity for coupled weak Laplacian systems.**
If `u_a, g_a ∈ L²_loc(Ω)` satisfy `∇ u_a = g_a` weakly and
`Δ u_a = F_a + ∑_b c_{a,b} u_b + ∑_b ⟪B_{a,b}, g_b⟫_ℝ` distributionally on an open set `Ω` with
continuous `F_a, c_{a,b}, B_{a,b}`, then every `u_a` has a `C¹` representative on `Ω`. -/
theorem exists_contDiffOn_one_ae_eq_of_weak_laplacian_system
    {ι : Type*} [Fintype ι] {Ω : Opens E}
    {u F : ι → E → ℝ} {g : ι → E → E} {c : ι → ι → E → ℝ} {B : ι → ι → E → E}
    (hF_cont : ∀ a, ContinuousOn (F a) Ω)
    (hc_cont : ∀ a b, ContinuousOn (c a b) Ω)
    (hB_cont : ∀ a b, ContinuousOn (B a b) Ω)
    (hH1_loc : ∀ a (K : Set E), IsCompact K → K ⊆ Ω →
      MemLp (u a) 2 (volume.restrict K) ∧ MemLp (g a) 2 (volume.restrict K))
    (hu_weak : ∀ a, HasWeakFDerivOn volume Ω (u a) (fun x ↦ innerSL ℝ (g a x)))
    (hu_lap : ∀ a (φ : 𝓓(Ω, ℝ)),
      ∫ x, Δ (φ : E → ℝ) x • u a x ∂volume =
        ∫ x, (φ : E → ℝ) x •
          (F a x + ∑ b : ι, c a b x * u b x + ∑ b : ι, ⟪B a b x, g b x⟫_ℝ) ∂volume) :
    ∃ u_c1 : ι → E → ℝ, ∀ a, ContDiffOn ℝ 1 (u_c1 a) Ω ∧ u a =ᵐ[volume.restrict Ω] u_c1 a := by
  let b_onb := stdOrthonormalBasis ℝ E
  have hex_c1 (a : ι) : ∃ u_c1 : E → ℝ,
      ContDiffOn ℝ 1 u_c1 Ω ∧ u a =ᵐ[volume.restrict Ω] u_c1 := by
    let g_tilde : E → E := fun x ↦
      ∑ i, preciseRepresentative volume (fun y ↦ ⟪g a y, b_onb i⟫_ℝ) x • b_onb i
    have hg_tilde_cont : ContinuousOn g_tilde Ω :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ContinuousOn.smul (fun x₀ hx₀ ↦ (continuousAt_preciseRepresentative_gradient_coord
          hF_cont hc_cont hB_cont hH1_loc hu_weak hu_lap a (b_onb i) hx₀).continuousWithinAt)
          continuousOn_const
    have hg_ae : g a =ᵐ[volume.restrict Ω] g_tilde := by
      have hcoord_ae (i) :
          (fun x ↦ ⟪g a x, b_onb i⟫_ℝ) =ᵐ[volume.restrict Ω]
            preciseRepresentative volume (fun y ↦ ⟪g a y, b_onb i⟫_ℝ) := by
        have hloc : LocallyIntegrableOn (fun x ↦ ⟪g a x, b_onb i⟫_ℝ) Ω volume := by
          have heq : (fun x ↦ ⟪g a x, b_onb i⟫_ℝ) = fun x ↦ innerSL ℝ (g a x) (b_onb i) :=
            funext fun x ↦ by simp [innerSL_apply_apply]
          rw [heq]
          exact ((hu_weak a).hasWeakLineDerivOn (b_onb i)).locallyIntegrableOn_deriv
        exact ae_eq_restrict_preciseRepresentative Ω.isOpen hloc
      have hall : ∀ᵐ x ∂volume.restrict Ω,
          ∀ i, ⟪g a x, b_onb i⟫_ℝ = preciseRepresentative volume (fun y ↦ ⟪g a y, b_onb i⟫_ℝ) x :=
        ae_all_iff.2 hcoord_ae
      filter_upwards [hall] with x hx
      calc g a x
          = ∑ i, ⟪g a x, b_onb i⟫_ℝ • b_onb i :=
            (b_onb.sum_repr' (g a x)).symm.trans (Finset.sum_congr rfl fun i _ ↦ by
              rw [real_inner_comm])
        _ = g_tilde x := Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
    have hweak_tilde : HasWeakFDerivOn volume Ω (u a) (fun x ↦ innerSL ℝ (g_tilde x)) :=
      (hu_weak a).congr_ae_deriv (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hD_cont : ContinuousOn (fun x ↦ innerSL ℝ (g_tilde x)) Ω :=
      (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hg_tilde_cont
    obtain ⟨u_c1, hu_c1, hu_ae, _⟩ := hweak_tilde.exists_contDiffOn_one_ae_eq hD_cont
    exact ⟨u_c1, hu_c1, hu_ae⟩
  choose u_c1 hu_c1 using hex_c1
  exact ⟨u_c1, hu_c1⟩

end SobolevBootstrap

end Complex
