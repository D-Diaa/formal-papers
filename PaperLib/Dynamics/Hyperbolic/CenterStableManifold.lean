module

public import PaperLib.Dynamics.Hyperbolic.SpectralSplitting
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Geometry.Manifold.Measure

import PaperLib.Dynamics.Hyperbolic.CenterStableGraph
import PaperLib.Geometry.Manifold.NullSetPullback
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Local Center-Stable Manifold Theorem and Escape Measure-Zero Theorem

This module derives the local `C¹` center-stable manifold theorem on finite-dimensional real normed
spaces and boundaryless `C¹` manifolds from the global Vanderbauwhede–Iooss graph theorem
(`Dynamics.exists_global_centerStableGraph`), together with the center-stable escape / measure-zero
null-set theorem (`TauCeti.IsNullSet`) for orbits converging to fixed points with at least one
unstable eigenvalue (`1 < ‖μ‖`).

## Main declarations

- `Dynamics.exists_local_centerStableManifold_normed`: local `C¹` center-stable manifold theorem
  on a finite-dimensional real normed space `E` around a fixed point `p` of a map `F` that is `C¹`
  at `p` with bijective derivative `fderiv ℝ F p`.
- `Dynamics.exists_local_centerStableManifold`: local `C¹` center-stable manifold theorem around a
  fixed point `p` of a map `φ : M → M` on a finite-dimensional boundaryless `C¹` manifold `M`.
- `Dynamics.isNullSet_tendsto_unstable_of_bijective`: for a `C¹` local diffeomorphism `φ : M → M`
  on a second-countable finite-dimensional boundaryless `C¹` manifold, the set of points whose
  forward orbit converges to a fixed point `p ∈ S` with
  `centerStableRootCount (mfderiv I I φ p).toLinearMap < finrank ℝ E` is chartwise Haar-null.
- `Dynamics.isNullSet_tendsto_fixed_of_eigenvalue_gt_one`: spectral-eigenvalue corollary when every
  `p ∈ S` has a complex characteristic root `μ` of `mfderiv I I φ p` with `1 < ‖μ‖`.
- `Dynamics.centerStableManifold_witness`: concrete nonlinear `C¹` diffeomorphism witness on
  `ℝ × ℝ` perturbing `(x, y) ↦ (x, 2 * y)` with a curved `1`-dimensional local center-stable
  manifold and Haar-null stable convergence set.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

/-! ### Section 1: Embedded submanifold pullback along local diffeomorphisms -/

section SubmanifoldPullback

private theorem isEmbeddedSubmanifold_preimage_inter_source
    {E H M H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {r : ℕ∞ω} {d : ℕ} {Z : Set M'} (hZ : Manifold.IsEmbeddedSubmanifold I' r d Z)
    (ψ : OpenPartialHomeomorph M M')
    (hψ : ContMDiffOn I I' r ψ ψ.source)
    (hψ_symm : ContMDiffOn I' I r ψ.symm ψ.target) :
    Manifold.IsEmbeddedSubmanifold I r d (ψ ⁻¹' Z ∩ ψ.source) := by
  rw [Manifold.isEmbeddedSubmanifold_iff] at hZ ⊢
  refine ⟨hZ.1, fun y ⟨hyZ, hy_src⟩ ↦ ?_⟩
  obtain ⟨e, hye, hslice, he, he_symm⟩ := hZ.2 (ψ y) hyZ
  let φ := ψ.trans e
  have hyφ : y ∈ φ.source := ⟨hy_src, hye⟩
  refine ⟨φ, hyφ, fun z hz ↦ ?_, ?_, ?_⟩
  · have hze : ψ z ∈ e.source := hz.2
    rw [mem_inter_iff, mem_preimage, hslice (ψ z) hze]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz.1⟩⟩
  · have hfun : (⇑φ : M → (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) = e ∘ ψ := rfl
    rw [hfun]
    exact he.comp (hψ.mono inter_subset_left) fun _ hz ↦ hz.2
  · have hfun : (⇑φ.symm : (Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ) → M) =
        ψ.symm ∘ e.symm := rfl
    rw [hfun]
    exact hψ_symm.comp (he_symm.mono inter_subset_left) fun _ hw ↦ hw.2

end SubmanifoldPullback

/-! ### Section 2: Local `C¹` center-stable manifold on normed spaces -/

section NormedLocal

private lemma fderiv_bump_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (χ₀ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ (χ₀ : E → ℝ) x‖ ≤ C := by
  have hcont : Continuous (fderiv ℝ (χ₀ : E → ℝ)) :=
    (χ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) (χ₀.rOut + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) (χ₀.rOut + 1)
  · exact (hC₀ x hx).trans (le_max_left _ _)
  · have hgt : χ₀.rOut < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      linarith
    have hev : (χ₀ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : E | χ₀.rOut < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact χ₀.zero_of_le_dist (by simpa only [dist_zero_right] using hy.le)
    rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

private lemma norm_smulRight_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (y : F) :
    ‖c.smulRight y‖ ≤ ‖c‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |c v| * ‖y‖ ≤ (‖c‖ * ‖v‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg y)
    _ = ‖c‖ * ‖y‖ * ‖v‖ := by ring

/-- **Local `C¹` Center-Stable Manifold Theorem (Normed Spaces).**
Let `F : E → E` be `C¹` at a fixed point `p` of a finite-dimensional real normed space `E`, with
`fderiv ℝ F p` bijective. Then there exist an open neighborhood `U` of `p` and a `C¹` embedded
submanifold `W ⊆ U` containing `p` of dimension `centerStableRootCount (fderiv ℝ F p).toLinearMap`
that is locally forward-invariant (`z ∈ W → F z ∈ U → F z ∈ W`) and contains every forward orbit
trapped in `U`. -/
theorem exists_local_centerStableManifold_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {p : E} (hp : F p = p) (hF : ContDiffAt ℝ 1 F p)
    (hbij : Function.Bijective (fderiv ℝ F p)) :
    ∃ (U W : Set E), IsOpen U ∧ p ∈ U ∧ W ⊆ U ∧ p ∈ W ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 1
        (centerStableRootCount (fderiv ℝ F p).toLinearMap) W ∧
      (∀ z ∈ W, F z ∈ U → F z ∈ W) ∧
      (∀ z : E, (∀ n : ℕ, F^[n] z ∈ U) → z ∈ W) := by
  let T : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ F p).toLinearMap hbij).toContinuousLinearEquiv
  have hT_coe : (T : E →L[ℝ] E) = fderiv ℝ F p := by
    ext v; rfl
  obtain ⟨P, hP, hTP, -, ε, hε, hglobal⟩ := exists_global_centerStableGraph T
  let F₀ : E → E := fun z ↦ F (p + z) - p
  have hF₀_zero : F₀ 0 = 0 := by simp [F₀, hp]
  have hF₀_cd : ContDiffAt ℝ 1 F₀ 0 := by
    have hshift : ContDiffAt ℝ 1 (fun z : E ↦ p + z) 0 := contDiffAt_const.add contDiffAt_id
    have hF' : ContDiffAt ℝ 1 F (p + 0) := by simpa only [add_zero] using hF
    exact (hF'.comp 0 hshift).sub contDiffAt_const
  have hF₀_fderiv : fderiv ℝ F₀ 0 = fderiv ℝ F p := by
    have h1 : HasFDerivAt (fun z : E ↦ p + z) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).const_add p
    have h2 : HasFDerivAt F (fderiv ℝ F p) (p + 0) := by
      simpa only [add_zero] using (hF.differentiableAt one_ne_zero).hasFDerivAt
    have h3' := (h2.comp 0 h1).sub_const p
    rw [ContinuousLinearMap.comp_id] at h3'
    have h3 : HasFDerivAt F₀ (fderiv ℝ F p) 0 :=
      h3'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h3.fderiv
  let g₀ : E → E := fun z ↦ F₀ z - T z
  have hg₀_zero : g₀ 0 = 0 := by simp [g₀, hF₀_zero]
  have hg₀_cd : ContDiffAt ℝ 1 g₀ 0 := hF₀_cd.sub T.contDiff.contDiffAt
  have hg₀_fderiv0 : fderiv ℝ g₀ 0 = 0 := by
    have hdg₀ : HasFDerivAt (F₀ - ⇑(T : E →L[ℝ] E)) (fderiv ℝ F₀ 0 - (T : E →L[ℝ] E)) 0 :=
      ((hF₀_cd.differentiableAt one_ne_zero).hasFDerivAt).sub (T : E →L[ℝ] E).hasFDerivAt
    have hdg₀' : HasFDerivAt g₀ (fderiv ℝ F₀ 0 - (T : E →L[ℝ] E)) 0 :=
      hdg₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hdg₀'.fderiv, hF₀_fderiv, hT_coe, sub_self]
  let χ₀ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨C, hC_nonneg, hC_bd⟩ := fderiv_bump_norm_bound χ₀
  let η : ℝ := ε / (1 + 2 * C)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  have hev_cd : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ 1 g₀ z := hg₀_cd.eventually (by simp)
  have hev_norm : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ g₀ z‖ < η := by
    have hcont : ContinuousAt (fderiv ℝ g₀) 0 := hg₀_cd.continuousAt_fderiv one_ne_zero
    have hmem : Metric.ball (0 : E →L[ℝ] E) η ∈ 𝓝 (fderiv ℝ g₀ 0) := by
      rw [hg₀_fderiv0]; exact Metric.ball_mem_nhds 0 hη_pos
    filter_upwards [hcont.preimage_mem_nhds hmem] with z hz
    simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨R, hR_pos, hR⟩ := Metric.mem_nhds_iff.1 (hev_cd.and hev_norm)
  let r₀ : ℝ := R / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have h2r₀_lt : 2 * r₀ < R := by dsimp [r₀]; linarith
  let χ : E → ℝ := fun z ↦ χ₀ (r₀⁻¹ • z)
  let g : E → E := fun z ↦ χ z • g₀ z
  have hχ_one : ∀ z ∈ Metric.closedBall (0 : E) r₀, χ z = 1 := fun z hz ↦ by
    apply χ₀.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos]
    exact (inv_mul_le_one₀ hr₀_pos).mpr (by simpa only [one_mul] using hz)
  have hχ_zero : ∀ z, 2 * r₀ ≤ ‖z‖ → χ z = 0 := fun z hz ↦ by
    apply χ₀.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos]
    exact (le_inv_mul_iff₀ hr₀_pos).mpr (by linarith)
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : E) (2 * r₀)
    · have hzR : z ∈ Metric.ball (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans_lt h2r₀_lt
      have hχ_cd : ContDiffAt ℝ 1 χ z :=
        (χ₀.contDiff.comp (contDiff_const.smul contDiff_id)).contDiffAt
      exact hχ_cd.smul (hR hzR).1
    · have hgt : 2 * r₀ < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz
      have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
        have hopen : IsOpen {y : E | 2 * r₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hgt] with y hy
        simp only [g, hχ_zero y hy.le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_zero : g 0 = 0 := by simp [g, hg₀_zero]
  have hg_bd : ∀ z : E, ‖fderiv ℝ g z‖ ≤ ε := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : E) (2 * r₀)
    · have hzR : z ∈ Metric.ball (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans_lt h2r₀_lt
      let S : E →L[ℝ] E := r₀⁻¹ • ContinuousLinearMap.id ℝ E
      have hχ_fderiv : HasFDerivAt χ ((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S) z := by
        have hχ₀_diff : DifferentiableAt ℝ (χ₀ : E → ℝ) (S z) :=
          (χ₀.contDiff (n := 1)).differentiable one_ne_zero _
        exact hχ₀_diff.hasFDerivAt.comp z S.hasFDerivAt
      have hg₀_fderiv : HasFDerivAt g₀ (fderiv ℝ g₀ z) z :=
        ((hR hzR).1.differentiableAt one_ne_zero).hasFDerivAt
      have hg_fderiv : fderiv ℝ g z =
          χ z • fderiv ℝ g₀ z + ((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S).smulRight (g₀ z) :=
        (hχ_fderiv.smul hg₀_fderiv).fderiv
      have hg₀_norm : ‖g₀ z‖ ≤ η * (2 * r₀) := by
        have hmvt := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ ((hR hy).1.differentiableAt one_ne_zero).hasFDerivAt.differentiableAt)
          (fun y hy ↦ (hR hy).2.le) (Metric.mem_ball_self hR_pos) hzR
        rw [hg₀_zero, sub_zero, sub_zero] at hmvt
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact hmvt.trans (mul_le_mul_of_nonneg_left hz hη_pos.le)
      have hS_norm : ‖S‖ ≤ r₀⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr₀_pos.le) fun v ↦ ?_
        simp [S, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      have hterm1 : ‖χ z • fderiv ℝ g₀ z‖ ≤ η := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ₀.nonneg]
        exact (mul_le_mul χ₀.le_one (hR hzR).2.le (norm_nonneg _) zero_le_one).trans_eq (one_mul η)
      have hterm2 : ‖((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S).smulRight (g₀ z)‖ ≤ 2 * C * η := by
        refine (norm_smulRight_le_mul _ _).trans ?_
        have hcomp : ‖(fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S‖ ≤ C * r₀⁻¹ :=
          ((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).opNorm_comp_le S).trans
            (mul_le_mul (hC_bd _) hS_norm (norm_nonneg _) hC_nonneg)
        calc ‖(fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S‖ * ‖g₀ z‖
            ≤ (C * r₀⁻¹) * (η * (2 * r₀)) :=
              mul_le_mul hcomp hg₀_norm (norm_nonneg _) (by positivity)
          _ = 2 * C * η * (r₀⁻¹ * r₀) := by ring
          _ = 2 * C * η := by rw [inv_mul_cancel₀ hr₀_pos.ne', mul_one]
      rw [hg_fderiv]
      calc ‖χ z • fderiv ℝ g₀ z +
              ((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S).smulRight (g₀ z)‖
          ≤ ‖χ z • fderiv ℝ g₀ z‖ +
              ‖((fderiv ℝ (χ₀ : E → ℝ) (r₀⁻¹ • z)).comp S).smulRight (g₀ z)‖ := norm_add_le _ _
        _ ≤ η + 2 * C * η := add_le_add hterm1 hterm2
        _ = ε := by
            dsimp [η]
            have hden : 1 + 2 * C ≠ 0 := by linarith
            field_simp [hden]
    · have hgt : 2 * r₀ < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz
      have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
        have hopen : IsOpen {y : E | 2 * r₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hgt] with y hy
        simp only [g, hχ_zero y hy.le, zero_smul]
      rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact hε.le
  obtain ⟨h, μ₁, _, _, _, _, _, h0_W₀, hW₀_sub, hW₀_inv, _, hW₀_bdd⟩ :=
    hglobal g hg_cd hg_zero hg_bd
  let e := idempotentSplittingCLE P hP
  let F_ext : E → E := fun z ↦ T z + g z
  let W₀ : Set E := {z : E | (e z).2 = h (e z).1}
  let τ : OpenPartialHomeomorph E E := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have hτ_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 τ τ.source :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
  have hτ_symm_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 τ.symm τ.target :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  let U : Set E := Metric.ball p r₀
  let W : Set E := (τ ⁻¹' W₀ ∩ τ.source) ∩ U
  have hF_ext_eq : ∀ z ∈ U, F_ext (z - p) = F z - p := fun z hz ↦ by
    have hzp : z - p ∈ Metric.closedBall (0 : E) r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact hz.le
    simp only [F_ext, g, hχ_one (z - p) hzp, one_smul, g₀, F₀, add_sub_cancel]
  have hW_mem : ∀ z, z ∈ W ↔ z - p ∈ W₀ ∧ z ∈ U := fun z ↦ by
    change (τ z ∈ W₀ ∧ z ∈ τ.source) ∧ z ∈ U ↔ z - p ∈ W₀ ∧ z ∈ U
    have hτ_src : z ∈ τ.source := mem_univ z
    have hτ_app : τ z = z - p := rfl
    simp only [hτ_src, hτ_app, and_true]
  refine ⟨U, W, Metric.isOpen_ball, Metric.mem_ball_self hr₀_pos, inter_subset_right,
      ?_, ?_, ?_, ?_⟩
  · rw [hW_mem, sub_self]; exact ⟨h0_W₀, Metric.mem_ball_self hr₀_pos⟩
  · have hW₀' : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 1
        (centerStableRootCount (fderiv ℝ F p).toLinearMap) W₀ := by
      have hW₀'' : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 1
          (centerStableRootCount (T : E →L[ℝ] E).toLinearMap) W₀ := hW₀_sub
      simpa only [hT_coe] using hW₀''
    exact Manifold.isEmbeddedSubmanifold_inter_isOpen
      (isEmbeddedSubmanifold_preimage_inter_source hW₀' τ hτ_cd hτ_symm_cd) Metric.isOpen_ball
  · intro z hzW hFzU
    rw [hW_mem] at hzW ⊢
    refine ⟨?_, hFzU⟩
    rw [← hF_ext_eq z hzW.2]
    exact hW₀_inv (z - p) hzW.1
  · intro z hzU
    have hiter : ∀ n : ℕ, F_ext^[n] (z - p) = F^[n] z - p := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hF_ext_eq _ (hzU k)]
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖F_ext^[n] (z - p)‖) := by
      refine ⟨r₀, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hiter n]
      have hmem := hzU n
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      exact hmem.le
    rw [hW_mem]
    exact ⟨hW₀_bdd (z - p) hbdd, by simpa only [Function.iterate_zero_apply] using hzU 0⟩

end NormedLocal

/-! ### Section 3: Local `C¹` center-stable manifold on boundaryless manifolds -/

section ManifoldLocal

/-- **Local `C¹` Center-Stable Manifold Theorem (Finite-Dimensional Manifolds).**
Let `M` be a finite-dimensional boundaryless `C¹` manifold modeled on `E`, and let `φ : M → M` be
`C¹` at a fixed point `p` with `mfderiv I I φ p` bijective. Then there exist an open neighborhood
`U` of `p` and a `C¹` embedded submanifold `W ⊆ U` containing `p` of dimension
`centerStableRootCount (mfderiv I I φ p).toLinearMap` that contains every forward orbit trapped in
`U`. -/
theorem exists_local_centerStableManifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {φ : M → M} {p : M} (hp : φ p = p) (hφ : ContMDiffAt I I 1 φ p)
    (hbij : Function.Bijective (mfderiv I I φ p)) :
    ∃ (U W : Set M), IsOpen U ∧ p ∈ U ∧ W ⊆ U ∧ p ∈ W ∧
      Manifold.IsEmbeddedSubmanifold I 1
        (centerStableRootCount (mfderiv I I φ p).toLinearMap) W ∧
      (∀ z : M, (∀ n : ℕ, φ^[n] z ∈ U) → z ∈ W) := by
  let ψ : OpenPartialHomeomorph M E := (chartAt H p).transHomeomorph I.toHomeomorph
  have hψ_src : ψ.source = (extChartAt I p).source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]
  have hψ_tgt : ψ.target = (extChartAt I p).target := by
    ext w
    simp only [ψ, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, I.range_eq_univ, mem_inter_iff,
      mem_univ, and_true]
  have hψ_coe : (⇑ψ : M → E) = ⇑(extChartAt I p) := rfl
  have hψ_symm_coe : (⇑ψ.symm : E → M) = ⇑(extChartAt I p).symm := rfl
  have hψ_cd : ContMDiffOn I 𝓘(ℝ, E) 1 ψ ψ.source := by
    rw [hψ_src, hψ_coe, extChartAt_source]
    exact contMDiffOn_extChartAt
  have hψ_symm_cd : ContMDiffOn 𝓘(ℝ, E) I 1 ψ.symm ψ.target := by
    rw [hψ_tgt, hψ_symm_coe]
    exact contMDiffOn_extChartAt_symm p
  let q : E := extChartAt I p p
  let F_loc : E → E := extChartAt I p ∘ φ ∘ (extChartAt I p).symm
  have hF_loc_q : F_loc q = q := by
    simp only [F_loc, q, Function.comp_apply,
      (extChartAt I p).left_inv (mem_extChartAt_source p), hp]
  have hF_loc_cd : ContDiffAt ℝ 1 F_loc q := by
    have hwr : writtenInExtChartAt I I p φ = F_loc := by
      simp only [writtenInExtChartAt, F_loc, hp]
    rw [← hwr]
    exact hφ.contDiffAt_writtenInExtChartAt
  have hmf : mfderiv I I φ p = fderiv ℝ F_loc q :=
    (hφ.mdifferentiableAt one_ne_zero).mfderiv_eq_fderiv_extChartAt_conj hp
  have hbij_loc : Function.Bijective (fderiv ℝ F_loc q) := by
    rwa [← hmf]
  obtain ⟨U₀, W₀, hU₀_open, hqU₀, hW₀U₀, hqW₀, hW₀_sub, -, htrap₀⟩ :=
    exists_local_centerStableManifold_normed hF_loc_q hF_loc_cd hbij_loc
  let U : Set M := ψ.source ∩ ψ ⁻¹' U₀
  let W : Set M := ψ.source ∩ ψ ⁻¹' W₀
  have hU_open : IsOpen U :=
    ψ.continuousOn.isOpen_inter_preimage ψ.open_source hU₀_open
  have hpU : p ∈ U := ⟨hψ_src ▸ mem_extChartAt_source p, hqU₀⟩
  have hWU : W ⊆ U := inter_subset_inter_right _ (preimage_mono hW₀U₀)
  have hpW : p ∈ W := ⟨hψ_src ▸ mem_extChartAt_source p, hqW₀⟩
  have hW_sub : Manifold.IsEmbeddedSubmanifold I 1
      (centerStableRootCount (mfderiv I I φ p).toLinearMap) W := by
    have hW_eq : W = ψ ⁻¹' W₀ ∩ ψ.source := inter_comm _ _
    have hmf_lm : (mfderiv I I φ p).toLinearMap = (fderiv ℝ F_loc q).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap hmf
    rw [hW_eq, congrArg centerStableRootCount hmf_lm]
    exact isEmbeddedSubmanifold_preimage_inter_source hW₀_sub ψ hψ_cd hψ_symm_cd
  refine ⟨U, W, hU_open, hpU, hWU, hpW, hW_sub, fun z hzU ↦ ?_⟩
  have hiter : ∀ n : ℕ, F_loc^[n] (ψ z) = ψ (φ^[n] z) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hmem_src : φ^[k] z ∈ (extChartAt I p).source := hψ_src ▸ (hzU k).1
      simp only [F_loc, hψ_coe, Function.comp_apply, (extChartAt I p).left_inv hmem_src]
  have hz₀ : ψ z ∈ W₀ := htrap₀ (ψ z) fun n ↦ by
    rw [hiter n]
    exact (hzU n).2
  exact ⟨(hzU 0).1, hz₀⟩

end ManifoldLocal

/-! ### Section 4: Center-stable escape / Haar-null convergence theorem -/

section EscapeNullSet

/-- **Center-Stable Escape / Measure-Zero Theorem.**
Let `φ : M → M` be a `C¹` map with everywhere bijective differential on a second-countable,
finite-dimensional, boundaryless `C¹` real manifold `M` modeled on `E`. If every `p ∈ S` is a fixed
point of `φ` with `centerStableRootCount (mfderiv I I φ p).toLinearMap < finrank ℝ E`, then the set
of points whose forward orbit converges to some point of `S` is chartwise Haar-null in `M`. -/
theorem isNullSet_tendsto_unstable_of_bijective
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [SecondCountableTopology M]
    {φ : M → M} (hφ : ContMDiff I I 1 φ)
    (hbij : ∀ x : M, Function.Bijective (mfderiv I I φ x))
    {S : Set M}
    (hS : ∀ p ∈ S, φ p = p ∧
      centerStableRootCount (mfderiv I I φ p).toLinearMap < Module.finrank ℝ E) :
    TauCeti.IsNullSet I
      {x : M | ∃ p ∈ S, Filter.Tendsto (fun n ↦ φ^[n] x) Filter.atTop (𝓝 p)} := by
  choose U W hU_open hpU hWU hpW hW_sub htrap using
    fun p : S ↦ exists_local_centerStableManifold (hS p.1 p.2).1 (hφ p.1) (hbij p.1)
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hsub : {x : M | ∃ p ∈ S, Filter.Tendsto (fun n ↦ φ^[n] x) Filter.atTop (𝓝 p)} ⊆
      ⋃ q ∈ T, ⋃ N : ℕ, (φ^[N]) ⁻¹' W q := by
    rintro x ⟨p, hpS, htend⟩
    have hp_cov : p ∈ ⋃ q ∈ T, U q := by
      rw [hT_cov]
      exact mem_iUnion.2 ⟨⟨p, hpS⟩, hpU ⟨p, hpS⟩⟩
    obtain ⟨q, hqT, hpUq⟩ := mem_iUnion₂.1 hp_cov
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htend ((hU_open q).mem_nhds hpUq))
    refine mem_biUnion hqT (mem_iUnion.2 ⟨N, mem_preimage.2 (htrap q (φ^[N] x) fun k ↦ ?_)⟩)
    rw [← Function.iterate_add_apply]
    exact hN (k + N) (Nat.le_add_left N k)
  refine TauCeti.IsNullSet.mono ?_ hsub
  refine TauCeti.IsNullSet.biUnion hT_count fun q _ ↦ ?_
  refine TauCeti.IsNullSet.iUnion fun N ↦ ?_
  have hW_null : TauCeti.IsNullSet I (W q) :=
    (hW_sub q).isNullSet_of_lt (le_refl 1) (hS q.1 q.2).2
  exact Manifold.isNullSet_preimage_iterate_of_bijective_mfderiv hφ hbij hW_null N

/-- **Spectral-Eigenvalue Center-Stable Escape / Measure-Zero Theorem.**
If every `p ∈ S` is a fixed point of a `C¹` local diffeomorphism `φ : M → M` whose differential
`mfderiv I I φ p` admits a complex characteristic root `μ` with `1 < ‖μ‖`, then the set of points
whose forward orbit converges to some point of `S` is chartwise Haar-null in `M`. -/
theorem isNullSet_tendsto_fixed_of_eigenvalue_gt_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [SecondCountableTopology M]
    {φ : M → M} (hφ : ContMDiff I I 1 φ)
    (hbij : ∀ x : M, Function.Bijective (mfderiv I I φ x))
    {S : Set M}
    (hS : ∀ p ∈ S, φ p = p ∧ ∃ μ : ℂ,
      Polynomial.aeval μ (mfderiv I I φ p).toLinearMap.charpoly = 0 ∧ 1 < ‖μ‖) :
    TauCeti.IsNullSet I
      {x : M | ∃ p ∈ S, Filter.Tendsto (fun n ↦ φ^[n] x) Filter.atTop (𝓝 p)} :=
  isNullSet_tendsto_unstable_of_bijective hφ hbij fun p hpS ↦
    ⟨(hS p hpS).1,
      let ⟨_, hμ, hnorm⟩ := (hS p hpS).2
      centerStableRootCount_lt_finrank_of_eigenvalue_gt_one _ hμ hnorm⟩

end EscapeNullSet

/-! ### Section 5: Concrete nonlinear witness on `ℝ × ℝ` -/

section Witness

/-- Concrete nonlinear `C¹` local-diffeomorphism witness `φ (x, y) = (x, 2 * y + x ^ 2)` on
`ℝ × ℝ`: `φ` is nonlinear with everywhere bijective differential, `(0, 0)` is a fixed point with
center-stable dimension `1`, its local center-stable manifold `W` is genuinely curved away from
`ℝ × {0}`, and the set of points converging to the fixed-point locus `{p | p.2 = -p.1 ^ 2}` (in
particular to `(0, 0)`) is chartwise Haar-null. -/
theorem centerStableManifold_witness :
    let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ (z.1, 2 * z.2 + z.1 ^ 2)
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 φ ∧
    (∀ z : ℝ × ℝ, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ z)) ∧
    (∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), (φ : (ℝ × ℝ) → (ℝ × ℝ)) ≠ L) ∧
    φ (0, 0) = (0, 0) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (0, 0)).toLinearMap.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) ∧
    centerStableRootCount (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (0, 0)).toLinearMap = 1 ∧
    ∃ (U W : Set (ℝ × ℝ)),
      IsOpen U ∧ (0, 0) ∈ U ∧ W ⊆ U ∧ (0, 0) ∈ W ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) 1 1 W ∧
      (∀ z : ℝ × ℝ, (∀ n : ℕ, φ^[n] z ∈ U) → z ∈ W) ∧
      (∃ z ∈ W, z ≠ (0, 0) ∧ z.2 ≠ 0) ∧
      TauCeti.IsNullSet 𝓘(ℝ, ℝ × ℝ)
        {z : ℝ × ℝ | Filter.Tendsto (fun n ↦ φ^[n] z) Filter.atTop (𝓝 (0, 0))} := by
  intro φ
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add (contDiff_fst.pow 2))
  have hφ_md : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 φ := hφ_cd.contMDiff
  let L_of : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 • ContinuousLinearMap.snd ℝ ℝ ℝ) + ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hfderiv_eq : ∀ z : ℝ × ℝ, fderiv ℝ φ z = L_of z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2y : HasFDerivAt (fun w : ℝ × ℝ ↦ (2 : ℝ) * w.2)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ)
    have h2x : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
        ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have hd : HasFDerivAt (fun x : ℝ ↦ x ^ 2)
          (((2 : ℕ) • z.1 ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ) z.1 := hasFDerivAt_pow 2
      have hcomp := hd.comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hder : (((2 : ℕ) • z.1 ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) = (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp [smul_eq_mul]
      rwa [hder] at hcomp
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ 2 * w.2 + w.1 ^ 2)
        ((2 • ContinuousLinearMap.snd ℝ ℝ ℝ) + ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))
        z := by
      have hadd := h2y.add h2x
      have hder : ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp [smul_eq_mul]
      rw [← hder]
      exact hadd
    exact (h1.prodMk h2).fderiv
  have hL_bij : ∀ z : ℝ × ℝ, Function.Bijective (L_of z) := fun z ↦ by
    constructor
    · intro u v huv
      have hu1 : u.1 = v.1 := by simpa [L_of] using congrArg Prod.fst huv
      have hu2 : 2 * u.2 + 2 * z.1 * u.1 = 2 * v.2 + 2 * z.1 * v.1 := by
        simpa [L_of, smul_eq_mul] using congrArg Prod.snd huv
      rw [hu1] at hu2
      exact Prod.ext hu1 (by linarith)
    · intro ⟨a, b⟩
      refine ⟨(a, (b - 2 * z.1 * a) / 2), ?_⟩
      apply Prod.ext
      · rfl
      · simp [L_of, smul_eq_mul]; ring
  have hφ_bij : ∀ z : ℝ × ℝ, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ z) := by
    intro z
    rw [mfderiv_eq_fderiv, hfderiv_eq z]
    exact (NormedSpace.fromTangentSpace (φ z)).symm.bijective.comp
      ((hL_bij z).comp (NormedSpace.fromTangentSpace z).bijective)
  have hnonlin : ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), (φ : (ℝ × ℝ) → (ℝ × ℝ)) ≠ L := fun L hEq ↦ by
    have h1 : φ (1, 0) = L (1, 0) := congrFun hEq (1, 0)
    have h2 : φ (2, 0) = L (2, 0) := congrFun hEq (2, 0)
    have hscale : L (2, 0) = (2 : ℝ) • L (1, 0) := by
      rw [← L.map_smul]; congr 1; ext <;> simp
    rw [← h2, ← h1] at hscale
    have hsnd := congrArg Prod.snd hscale
    simp only [φ, mul_zero, zero_add] at hsnd
    norm_num at hsnd
  have hp0 : φ (0, 0) = (0, 0) := by simp [φ]
  let b := (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then 0 else 2
  let e₀ : (ℝ × ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0, 0) : ℝ × ℝ) :=
    (NormedSpace.fromTangentSpace ((0, 0) : ℝ × ℝ)).symm.toLinearEquiv
  have hmf0 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (0, 0)).toLinearMap =
      e₀.conj (L_of (0, 0)).toLinearMap := by
    rw [mfderiv_eq_fderiv, hfderiv_eq (0, 0)]
    ext v; rfl
  have hcharL : (L_of (0, 0)).toLinearMap.charpoly = (Polynomial.X - 1) * (Polynomial.X - 2) := by
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hmat : LinearMap.toMatrix b b (L_of (0, 0)).toLinearMap = A := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [b, A, L_of, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
    rw [hmat, Matrix.charpoly_fin_two]
    simp [A, Matrix.trace, Matrix.det_fin_two, map_add, map_ofNat]
    ring
  have hchar0 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (0, 0)).toLinearMap.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) :=
    (congrArg LinearMap.charpoly hmf0).trans ((e₀.charpoly_conj _).trans hcharL)
  have hcnt0 : centerStableRootCount
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (0, 0)).toLinearMap = 1 := by
    have hdef1 := centerStableRootCount_def (e₀.conj (L_of (0, 0)).toLinearMap)
    have hdef2 := centerStableRootCount_def (L_of (0, 0)).toLinearMap
    have heq : centerStableRootCount (e₀.conj (L_of (0, 0)).toLinearMap) =
        centerStableRootCount (L_of (0, 0)).toLinearMap := by
      rw [hdef1, hdef2, e₀.charpoly_conj]
    refine (congrArg centerStableRootCount hmf0).trans (heq.trans ?_)
    rw [hdef2, hcharL, Polynomial.aroots_def]
    have hmap : ((Polynomial.X - 1) * (Polynomial.X - 2) : Polynomial ℝ).map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (2 : ℂ)) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_ofNat, Polynomial.C_1, map_ofNat]
    rw [hmap, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton]
    split_ifs with h1 h2
    · exfalso; have := norm_one (α := ℂ); norm_num at h2
    · simp
    · exfalso; simp [norm_one] at h1
    · exfalso; simp [norm_one] at h1
  obtain ⟨U, W, hU_open, hpU, hWU, hpW, hW_sub, htrap⟩ :=
    exists_local_centerStableManifold hp0 (hφ_md (0, 0)) (hφ_bij (0, 0))
  rw [hcnt0] at hW_sub
  have hcurved : ∃ z ∈ W, z ≠ (0, 0) ∧ z.2 ≠ 0 := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hU_open (0, 0) hpU
    let x : ℝ := min (r / 3) (1 / 2)
    have hx_pos : 0 < x := lt_min (by positivity) (by norm_num)
    have hx_lt1 : x ≤ 1 / 2 := min_le_right _ _
    have hx_ltr : x < r / 2 := (min_le_left _ _).trans_lt (by linarith [hr_pos])
    let z : ℝ × ℝ := (x, -x ^ 2)
    have hz_in : z ∈ U := hr_ball <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      change dist x 0 < r ∧ dist (-x ^ 2) 0 < r
      rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_neg, abs_pow, abs_of_pos hx_pos]
      have hxsq : x ^ 2 ≤ x := by nlinarith
      constructor <;> linarith
    have hfix : φ z = z := Prod.ext rfl (by change 2 * (-x ^ 2) + x ^ 2 = -x ^ 2; ring)
    have hzW : z ∈ W := htrap z fun n ↦ by
      rw [Function.iterate_fixed hfix n]
      exact hz_in
    refine ⟨z, hzW, fun h0 ↦ hx_pos.ne' (congrArg Prod.fst h0), ?_⟩
    change -x ^ 2 ≠ 0
    exact neg_ne_zero.mpr (pow_ne_zero 2 hx_pos.ne')
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, ℝ × ℝ)
      {z : ℝ × ℝ | Filter.Tendsto (fun n ↦ φ^[n] z) Filter.atTop (𝓝 (0, 0))} := by
    have hnull_S := isNullSet_tendsto_fixed_of_eigenvalue_gt_one hφ_md hφ_bij
      (S := {(0, 0)}) fun p hpS ↦ by
        rcases hpS with rfl
        refine ⟨hp0, (2 : ℂ), ?_, by norm_num⟩
        refine (congrArg (Polynomial.aeval (2 : ℂ)) hchar0).trans ?_
        simp only [map_mul, map_sub, Polynomial.aeval_X, map_one, map_ofNat]
        norm_num
    refine hnull_S.mono fun z hz ↦ ⟨(0, 0), mem_singleton _, hz⟩
  exact ⟨hφ_md, hφ_bij, hnonlin, hp0, hchar0, hcnt0, U, W, hU_open, hpU, hWU, hpW, hW_sub,
    htrap, hcurved, hnull⟩

end Witness

end Dynamics
