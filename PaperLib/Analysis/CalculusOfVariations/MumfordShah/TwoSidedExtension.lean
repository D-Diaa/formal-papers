/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.OrthogonalFlattening
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcDecay
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcHolder
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Local Two-Sided $C^1$ Extension Across an Interior Regular Arc

This module proves that for any normalized Dirichlet Mumford–Shah minimizer `(u, K)` on a disk
`ball c r` with smooth boundary datum `g`, and any interior $C^1$ regular arc point `x ∈ ball c r`
of `K`, the function `u` admits $C^1$ extensions across `K` from both sides of the arc near `x`.

The proof combines:
1. $C^{1, 1/2}$ graph regularity of the crack arc near `x` (`RegularArcHolder`).
2. Orthogonalized $C^{1, 1/2}$ boundary flattening (`OrthogonalFlattening`), yielding a globally
   `(1/2)`-Hölder, uniformly elliptic reflected divergence-form coefficient across `{t = 0}`.
3. Even reflection of the weak Neumann solution (`RegularArcGeometry`), interior divergence-form
   Schauder regularity, and continuous-weak-derivative upgrade to $C^1$ on a full neighborhood,
   applied on both sides of the arc.

## Main declarations

- `PaperLib.MumfordShah.exists_twoSided_contDiffOn_of_isC1RegularArcPoint_proof`: full proof of
  `MeasureTheory.exists_twoSided_contDiffOn_of_isC1RegularArcPoint` under standard Lean axioms.

## References

* C. De Lellis and M. Focardi, *The Mumford–Shah Conjecture in Dimension Two*, EMS Tracts in
  Mathematics, Vol. 39, European Mathematical Society, Berlin, 2025, Chapter 3, Section 3.1,
  Corollary 3.1.5.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Berlin, 2001, Chapter 8.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace PaperLib.MumfordShah

/-! ### Step 3: One-sided $C^1$ extension across a $C^{1, 1/2}$ regular arc -/

/-- **One-sided $C^1$ extension from the upper side of a $C^{1, 1/2}$ regular arc.**
Given a Dirichlet Mumford–Shah minimizer `(u, K)` on `(B, g)` whose crack set inside `ball 0 R₀ ⊆ B`
is the graph of a $C^{1, 1/2}$ function `φ` with `φ 0 = deriv φ 0 = 0`, there exist
`R_ext ∈ (0, R₀]`
and a function `f₁ : ℂ → ℝ` that is $C^1$ on `ball 0 R_ext` and agrees almost everywhere with `u`
on `upperHalfGraph R_ext φ`. -/
private theorem exists_upper_contDiffOn_of_c1Half_graph
    {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hballB : ball (0 : ℂ) R₀ ⊆ B)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) (hφ'0 : deriv φ 0 = 0)
    (hK_eq : K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re})
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) {Kφ : ℝ≥0}
    (hφ'_hol : HolderOnWith Kφ (1 / 2 : ℝ≥0) (deriv φ) (Icc (-δ₂) δ₂)) :
    ∃ R_ext > 0, R_ext ≤ R₀ ∧ ∃ f₁ : ℂ → ℝ,
      ContDiffOn ℝ 1 f₁ (ball (0 : ℂ) R_ext) ∧
      u =ᵐ[volume.restrict (upperHalfGraph R_ext φ)] f₁ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨θ, hθ_cd, hθ_nn, hθ_zero, hθ_int, hθ'_int, hθ'u_int⟩ := exists_normalized_smooth_mollifier
  obtain ⟨ε_flat, hε_flat, hflat⟩ :=
    exists_orthogonal_flattening_c1Half hθ_cd hθ_nn hθ_zero hθ_int hθ'_int hθ'u_int
  obtain ⟨δ₃, φg, K_glob, hδ₃_pos, -, hφg_cd, hφg0, hφg'0, hφg_eq, hφg'_bd, hφg'_hol⟩ :=
    exists_global_c1Half_cutoff hφ_cd hφ0 hφ'0 hδ₂ hφ'_hol hε_flat
  obtain ⟨Φ, Ψ, Ka, hΦ_cd, hΨ_cd, hΨΦ, hΦΨ, hΦ0, -, hΦ_norm, hΨ_norm, hΦ_op, hdet_ge, hΦ_pos,
    haref_ell, ha_bd, ha_cont, haref_hol⟩ := hflat hφg_cd hφg0 hφg'0 hφg'_bd hφg'_hol
  -- Pick `R₁` so `Φ '' ball 0 R₁ ⊆ complexToE2 '' ball 0 (min δ₃ R₀)`.
  set r₀ : ℝ := min δ₃ R₀
  have hr₀_pos : 0 < r₀ := lt_min hδ₃_pos hR₀
  set R₁ : ℝ := r₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hr₀_pos
  set V : Set E2 := Φ '' ball (0 : E2) R₁
  have hV_open : IsOpen V := by
    have hpre : V = Ψ ⁻¹' ball (0 : E2) R₁ := by
      ext y
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [hΨΦ] using hx, fun hy ↦ ⟨Ψ y, hy, hΦΨ y⟩⟩
    rw [hpre]; exact isOpen_ball.preimage hΨ_cd.continuous
  have hΦ_ball_r₀ : ∀ x ∈ ball (0 : E2) R₁, ‖Φ x‖ < r₀ := fun x hx ↦ by
    rw [mem_ball, dist_zero_right] at hx
    calc ‖Φ x‖ ≤ (5 / 4 : ℝ) * ‖x‖ := hΦ_norm x
      _ < (5 / 4 : ℝ) * (r₀ / 2) := by gcongr
      _ < r₀ := by linarith
  have hV_sub : V ⊆ complexToE2 '' ball (0 : ℂ) R₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨complexToE2.symm (Φ x), ?_, complexToE2.apply_symm_apply _⟩
    rw [mem_ball, dist_zero_right, complexToE2.symm.norm_map]
    exact (hΦ_ball_r₀ x hx).trans_le (min_le_right _ _)
  have hΦ_pos_ball : ∀ x ∈ ball (0 : E2) R₁, 0 < x 1 ↔ φ ((Φ x) 0) < (Φ x) 1 := fun x hx ↦ by
    have h0 : |(Φ x) 0| ≤ δ₃ :=
      ((by simpa using PiLp.norm_apply_le (Φ x) 0 : |(Φ x) 0| ≤ ‖Φ x‖).trans
        (hΦ_ball_r₀ x hx).le).trans (min_le_left _ _)
    rw [← hφg_eq _ h0]; exact hΦ_pos x
  -- Pull back weak Neumann equation and reflect evenly across `{x 1 = 0}`.
  obtain ⟨Du, hDu, hDu_L2⟩ := exists_weakFDeriv_of_isMSDirichletMinimizer hmin
  obtain ⟨hv_wkp, hDv, hDv_L2, -, hNeumann⟩ := flattening_pullback_neumann hBo hmin
    hφ_cd.continuous hballB hK_eq hDu hDu_L2 hR₁_pos hV_open hV_sub
    (mapsTo_image Φ _)
    (by rintro _ ⟨x, hx, rfl⟩; simpa [hΨΦ] using hx)
    (fun x _ ↦ hΨΦ x) (by rintro _ ⟨x, -, rfl⟩; exact congrArg Φ (hΨΦ x))
    hΦ_cd.contDiffOn hΨ_cd.contDiffOn hΦ_pos_ball (by norm_num : (0 : ℝ) < 1 / 2)
    (fun x _ ↦ hΦ_op x) (fun x _ ↦ hdet_ge x)
  set a : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1)
  set a_ref : E2 → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.PDE.reflectPrincipal e2Unit 0 a
  set w : ℂ → ℝ := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
  set v : ℂ → ℝ := fun z ↦ w (complexToE2.symm (Φ (complexToE2 z)))
  obtain ⟨W, hW_val, -, hW_pde⟩ := exists_w1p_evenReflection_neumann_complex hv_wkp hDv hDv_L2
    (Continuous.aestronglyMeasurable (β := Fin 2 → Fin 2 → ℝ) ha_cont) (fun x _ ↦ ha_bd x) hNeumann
  -- Interior Schauder regularity on `ball (0 : E2) (R₁ / 2)` with `R = R₁ / 4`.
  let B₁ : Opens E2 := ⟨ball (0 : E2) R₁, isOpen_ball⟩
  let B₂ : Opens E2 := ⟨ball (0 : E2) (R₁ / 2), isOpen_ball⟩
  open TauCeti.PDE in
  obtain ⟨C_sch, -, hsch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := 1) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      (lam := 8 / 25) (Lam := 25 / 9) (M := (Ka : ℝ) * (R₁ / 4) ^ ((1 / 2 : ℝ≥0) : ℝ))
  have hthick_sub : thickening (R₁ / 4) (B₂ : Set E2) ⊆ (B₁ : Set E2) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    change z ∈ ball (0 : E2) (R₁ / 2) at hz
    change y ∈ ball (0 : E2) R₁
    rw [mem_ball, dist_zero_right] at hz ⊢
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z + dist z 0 := dist_triangle _ _ _
      _ < R₁ / 4 + R₁ / 2 := add_lt_add hyz (by rwa [dist_zero_right])
      _ < R₁ := by linarith
  have hgrad_hol := hsch (Omega := B₁) (u := W) (a := a_ref) (G := (0 : E2 → E2))
    (Ka := Ka) (KG := 0) (S := (B₂ : Set E2)) (R := R₁ / 4)
    (haref_ell (R₁ / 2) (by positivity))
    (holderOnWith_univ.2 haref_hol |>.mono (subset_univ _))
    (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp)
    le_rfl
    (fun φ ↦ by simpa [Pi.zero_apply] using hW_pde φ)
    (by positivity : 0 < R₁ / 4) hthick_sub
  -- Upgrade `W1p.value W` to a `C¹` function `g_flat` on `ball (0 : E2) (R₁ / 2)`.
  set G_rep : E2 → E2 :=
    TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.gradient W : E2 → E2)
  have hG_ae : (TauCeti.W1p.gradient W : E2 → E2) =ᵐ[volume.restrict (B₂ : Set E2)] G_rep :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative isOpen_ball
      ((TauCeti.W1p.locallyIntegrableOn_gradient W).mono_set (ball_subset_ball (by linarith)))
  have hW_weak : TauCeti.HasWeakFDerivOn volume B₂ (TauCeti.W1p.value W)
      (fun x ↦ innerSL ℝ (G_rep x)) :=
    ((TauCeti.W1p.hasWeakFDerivOn W).mono (ball_subset_ball (by linarith))).congr_ae_deriv
      (hG_ae.mono fun x hx ↦ by simp [hx])
  have hG_cont : ContinuousOn (fun x : E2 ↦ innerSL ℝ (G_rep x)) (B₂ : Set E2) :=
    (innerSL ℝ).continuous.comp_continuousOn (hgrad_hol.continuousOn (by norm_num))
  obtain ⟨g_flat, hg_cd, hWg_ae, -⟩ := hW_weak.exists_contDiffOn_one_ae_eq hG_cont
  -- Pull back `g_flat` via `Ψ ∘ complexToE2` to `ball (0 : ℂ) R_ext`.
  set R_ext : ℝ := min (r₀ / 2) (R₁ / 8)
  have hR_ext_pos : 0 < R_ext := lt_min (half_pos hr₀_pos) (by positivity)
  have hR_ext_le : R_ext ≤ R₀ :=
    (min_le_left _ _).trans ((half_le_self hr₀_pos.le).trans (min_le_right _ _))
  have hΨ_maps : MapsTo (fun z : ℂ ↦ Ψ (complexToE2 z)) (ball (0 : ℂ) R_ext) (B₂ : Set E2) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    change Ψ (complexToE2 z) ∈ ball (0 : E2) (R₁ / 2)
    rw [mem_ball, dist_zero_right]
    calc ‖Ψ (complexToE2 z)‖ ≤ (4 / 3 : ℝ) * ‖complexToE2 z‖ := hΨ_norm _
      _ = (4 / 3 : ℝ) * ‖z‖ := by rw [complexToE2.norm_map]
      _ < (4 / 3 : ℝ) * (R₁ / 8) := by
          gcongr; exact hz.trans_le (min_le_right _ _)
      _ < R₁ / 2 := by linarith
  let f₁ : ℂ → ℝ := fun z ↦ g_flat (Ψ (complexToE2 z))
  have hf₁_cd : ContDiffOn ℝ 1 f₁ (ball (0 : ℂ) R_ext) :=
    hg_cd.comp (hΨ_cd.comp complexToE2.toContinuousLinearEquiv.contDiff).contDiffOn hΨ_maps
  -- Show `u =ᵐ[volume.restrict (upperHalfGraph R_ext φ)] f₁`.
  have hae_pos :
      (fun x : E2 ↦ v (complexToE2.symm x)) =ᵐ[volume.restrict (upperHalfBallE2 (R₁ / 2))]
      g_flat := by
    have hsub2 : upperHalfBallE2 (R₁ / 2) ⊆ (B₂ : Set E2) := fun x hx ↦ (mem_upperHalfBallE2.1 hx).1
    have hsub1 : upperHalfBallE2 (R₁ / 2) ⊆ ball (0 : E2) R₁ :=
      hsub2.trans (ball_subset_ball (by linarith))
    have h1 := ae_mono (Measure.restrict_mono hsub1 le_rfl) hW_val
    have h2 := ae_mono (Measure.restrict_mono hsub2 le_rfl) hWg_ae
    filter_upwards [h1, h2, ae_restrict_mem (isOpen_upperHalfBallE2 (R₁ / 2)).measurableSet] with
      x hx1 hx2 hx_pos
    have hpair : (⟨x 0, |x 1|⟩ : ℂ) = complexToE2.symm x := by
      apply Complex.ext
      · simp
      · simp [abs_of_pos (mem_upperHalfBallE2.1 hx_pos).2]
    rw [← hpair, ← hx1, hx2]
  have hae_u : u =ᵐ[volume.restrict (upperHalfGraph R_ext φ)] f₁ := by
    let S_bad : Set E2 := {x ∈ upperHalfBallE2 (R₁ / 2) | v (complexToE2.symm x) ≠ g_flat x}
    have hS_null : volume S_bad = 0 := by
      have h1 : volume.restrict (upperHalfBallE2 (R₁ / 2))
          {x : E2 | v (complexToE2.symm x) ≠ g_flat x} = 0 := ae_iff.1 hae_pos
      rwa [Measure.restrict_apply' (isOpen_upperHalfBallE2 (R₁ / 2)).measurableSet,
        inter_comm] at h1
    set N_E2 : Set E2 := toMeasurable volume S_bad
    have hN_meas : MeasurableSet N_E2 := measurableSet_toMeasurable volume S_bad
    have hN_null : volume N_E2 = 0 := by rwa [measure_toMeasurable]
    have hΦN_null : volume (Φ '' N_E2) = 0 := by
      have hlin := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hN_meas
        (fun x _ ↦ (hΦ_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (fun x₁ _ x₂ _ h ↦ by have := congrArg Ψ h; simpa [hΨΦ] using this) (fun _ ↦ (1 : ℝ≥0∞))
      simp only [setLIntegral_one, mul_one] at hlin
      rw [hlin, setLIntegral_measure_zero N_E2 _ hN_null]
    have himg_null : volume (complexToE2.symm '' (Φ '' N_E2)) = 0 := by
      have hpre : complexToE2 ⁻¹' (Φ '' N_E2) = complexToE2.symm '' (Φ '' N_E2) := by
        ext z
        exact ⟨fun hz ↦ ⟨complexToE2 z, hz, complexToE2.symm_apply_apply z⟩,
          by rintro ⟨y, hy, rfl⟩; simpa [complexToE2.apply_symm_apply] using hy⟩
      rw [← hpre]
      exact (complexToE2.measurePreserving.measure_preimage_emb
        complexToE2.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Φ '' N_E2)).trans hΦN_null
    rw [Filter.EventuallyEq,
      ae_restrict_iff' (isOpen_upperHalfGraph hφ_cd.continuous).measurableSet]
    refine measure_mono_null (fun z hz ↦ ?_) himg_null
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hz
    obtain ⟨hz_up, hne⟩ := hz
    obtain ⟨hz_up1, hz_up2⟩ := mem_upperHalfGraph.1 hz_up
    set x : E2 := Ψ (complexToE2 z)
    have hx_B2 : x ∈ ball (0 : E2) (R₁ / 2) := hΨ_maps hz_up1
    have hx_B1 : x ∈ ball (0 : E2) R₁ := ball_subset_ball (by linarith) hx_B2
    have hΦx : Φ x = complexToE2 z := hΦΨ (complexToE2 z)
    have hx_pos : 0 < x 1 := by
      rw [hΦ_pos_ball x hx_B1, hΦx]
      simpa using hz_up2
    have hzw : w z = u z := by
      have hzB : z ∈ B := hballB (ball_subset_ball hR_ext_le hz_up1)
      simp [w, hzB]
    have hx_bad : x ∈ S_bad := ⟨mem_upperHalfBallE2.2 ⟨hx_B2, hx_pos⟩, by
      change w (complexToE2.symm (Φ (complexToE2 (complexToE2.symm x)))) ≠ g_flat x
      rw [complexToE2.apply_symm_apply, hΦx, complexToE2.symm_apply_apply, hzw]
      exact hne⟩
    exact ⟨Φ x, ⟨x, subset_toMeasurable volume S_bad hx_bad, rfl⟩, by
      rw [hΦx, complexToE2.symm_apply_apply]⟩
  exact ⟨R_ext, hR_ext_pos, hR_ext_le, f₁, hf₁_cd, hae_u⟩

/-! ### Step 4: Two-sided $C^1$ extension across an interior regular arc -/

/-- Complex conjugation as a planar affine isometry equivalence. -/
private noncomputable def conjAIE : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  Complex.conjLIE.toAffineIsometryEquiv

/-- **Local two-sided $C^1$ extension across an interior regular arc (De Lellis–Focardi 2025,
Corollary 3.1.5).** Full proof under standard Lean axioms, combining $C^{1, 1/2}$ graph regularity
(`exists_c1Half_graph_of_isC1RegularArcPoint`), orthogonal flattening, even Neumann reflection,
and interior divergence-form Schauder regularity on both sides of the arc. -/
theorem exists_twoSided_contDiffOn_of_isC1RegularArcPoint_proof
    {c : ℂ} {r : ℝ} (_hr : 0 < r) {g u : ℂ → ℝ} {K : Set ℂ} (_hg : ContDiff ℝ ⊤ g)
    (hmin : IsNormalizedMSDirichletMinimizer (ball c r) g u K)
    {x : ℂ} (hx : x ∈ ball c r) (hreg : IsC1RegularArcPoint K x) :
    ∃ R > 0, ∃ U₁ U₂ : Set ℂ, ∃ f₁ f₂ : ℂ → ℝ,
      ball x R ⊆ ball c r ∧ IsOpen U₁ ∧ IsOpen U₂ ∧ Disjoint U₁ U₂ ∧
      IsConnected U₁ ∧ IsConnected U₂ ∧ ball x R \ K = U₁ ∪ U₂ ∧
      x ∈ frontier U₁ ∧ x ∈ frontier U₂ ∧
      ContDiffOn ℝ 1 f₁ (ball x R) ∧ ContDiffOn ℝ 1 f₂ (ball x R) ∧
      u =ᵐ[volume.restrict U₁] f₁ ∧ u =ᵐ[volume.restrict U₂] f₂ := by
  -- Obtain local $C^{1, 1/2}$ graph representation `y = φ(s)` in normalized coordinates via `e`.
  obtain ⟨e, R₀, φ, δ₂, Kφ, he0, hR₀, hballB, hφ_cd, hφ0, hφ'0, -, hK_eq, hδ₂, -, hφ'_hol⟩ :=
    exists_c1Half_graph_of_isC1RegularArcPoint isOpen_ball hmin.isMSDirichletMinimizer hx hreg
  have hmin_e : IsMSDirichletMinimizer (e ⁻¹' ball c r) (g ∘ e) (u ∘ e) (e ⁻¹' K) :=
    isMSDirichletMinimizer_comp_affineIsometryEquiv e hmin.isMSDirichletMinimizer
  have hBo_e : IsOpen (e ⁻¹' ball c r) := isOpen_ball.preimage e.continuous
  -- Upper side extension on `ball 0 R₁`.
  obtain ⟨R₁, hR₁, hR₁_le, F₁, hF₁_cd, hF₁_ae⟩ :=
    exists_upper_contDiffOn_of_c1Half_graph hBo_e hmin_e hR₀ hballB hφ_cd hφ0 hφ'0 hK_eq hδ₂
      hφ'_hol
  -- Lower side extension via complex conjugation `conjAIE` (which flips `φ` to `-φ`).
  have hmin_conj : IsMSDirichletMinimizer (conjAIE ⁻¹' (e ⁻¹' ball c r))
      ((g ∘ e) ∘ conjAIE) ((u ∘ e) ∘ conjAIE) (conjAIE ⁻¹' (e ⁻¹' K)) :=
    isMSDirichletMinimizer_comp_affineIsometryEquiv conjAIE hmin_e
  have hBo_conj : IsOpen (conjAIE ⁻¹' (e ⁻¹' ball c r)) := hBo_e.preimage conjAIE.continuous
  have hballB_conj : ball (0 : ℂ) R₀ ⊆ conjAIE ⁻¹' (e ⁻¹' ball c r) := fun z hz ↦ by
    refine hballB ?_
    simpa [conjAIE, mem_ball, dist_zero_right] using hz
  have hφ_neg_cd : ContDiff ℝ 1 (fun s : ℝ ↦ -φ s) := hφ_cd.neg
  have hφ_neg0 : (-φ 0 : ℝ) = 0 := by simp [hφ0]
  have hφ_neg'0 : deriv (fun s : ℝ ↦ -φ s) 0 = 0 := by simp [hφ'0]
  have hK_eq_conj : (conjAIE ⁻¹' (e ⁻¹' K)) ∩ ball (0 : ℂ) R₀ =
      {z ∈ ball (0 : ℂ) R₀ | z.im = -φ z.re} := by
    ext z
    have hnorm : conjAIE z ∈ ball (0 : ℂ) R₀ ↔ z ∈ ball (0 : ℂ) R₀ := by
      simp [conjAIE, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨hzK, hzB⟩
      have hmem : conjAIE z ∈ (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ := ⟨hzK, hnorm.2 hzB⟩
      rw [hK_eq] at hmem
      refine ⟨hzB, ?_⟩
      have him : -z.im = φ z.re := by simpa [conjAIE] using hmem.2
      linarith
    · rintro ⟨hzB, him⟩
      refine ⟨?_, hzB⟩
      have hmem : conjAIE z ∈ {w ∈ ball (0 : ℂ) R₀ | w.im = φ w.re} :=
        ⟨hnorm.2 hzB, by simp [conjAIE, him]⟩
      rw [← hK_eq] at hmem
      exact hmem.1
  have hφ_neg_hol : HolderOnWith Kφ (1 / 2 : ℝ≥0) (deriv (fun s : ℝ ↦ -φ s)) (Icc (-δ₂) δ₂) := by
    refine HolderOnWith.of_dist_le fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have h := hφ'_hol.dist_le hs₁ hs₂
    simpa [Real.dist_eq, deriv.neg, show -deriv φ s₁ - -deriv φ s₂ = -(deriv φ s₁ - deriv φ s₂) by
      ring, abs_neg] using h
  obtain ⟨R₂, hR₂, hR₂_le, F₂_conj, hF₂_conj_cd, hF₂_conj_ae⟩ :=
    exists_upper_contDiffOn_of_c1Half_graph hBo_conj hmin_conj hR₀ hballB_conj hφ_neg_cd hφ_neg0
      hφ_neg'0 hK_eq_conj hδ₂ hφ_neg_hol
  -- Cut off `φ` to a global small-slope `φ_sm` agreeing with `φ` on `[-δ_sm, δ_sm]`.
  obtain ⟨δ_sm, φ_sm, -, hδ_sm, -, hφ_sm_cd, hφ_sm0, -, hφ_sm_eq, hφ_sm_lip, -⟩ :=
    exists_global_c1Half_cutoff hφ_cd hφ0 hφ'0 hδ₂ hφ'_hol (by norm_num : (0 : ℝ) < 1 / 8)
  set R : ℝ := min (min R₁ R₂) δ_sm
  have hR_pos : 0 < R := lt_min (lt_min hR₁ hR₂) hδ_sm
  have hR_le_R₁ : R ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR_le_R₂ : R ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hR_le_R₀ : R ≤ R₀ := hR_le_R₁.trans hR₁_le
  have hR_le_δsm : R ≤ δ_sm := min_le_right _ _
  have hup_sm : upperHalfGraph R φ = upperHalfGraph R φ_sm := by
    ext z
    simp only [mem_upperHalfGraph]
    refine and_congr_right fun hz ↦ ?_
    have hre : |z.re| ≤ δ_sm :=
      (Complex.abs_re_le_norm z).trans ((mem_ball_zero_iff.1 hz).le.trans hR_le_δsm)
    rw [hφ_sm_eq z.re hre]
  have hlo_sm : lowerHalfGraph R φ = lowerHalfGraph R φ_sm := by
    ext z
    simp only [mem_lowerHalfGraph]
    refine and_congr_right fun hz ↦ ?_
    have hre : |z.re| ≤ δ_sm :=
      (Complex.abs_re_le_norm z).trans ((mem_ball_zero_iff.1 hz).le.trans hR_le_δsm)
    rw [hφ_sm_eq z.re hre]
  -- Transport `U₁, U₂, f₁, f₂` back to `ball x R` via `e`.
  let U₁ : Set ℂ := e '' upperHalfGraph R φ
  let U₂ : Set ℂ := e '' lowerHalfGraph R φ
  let f₁ : ℂ → ℝ := fun z ↦ F₁ (e.symm z)
  let f₂ : ℂ → ℝ := fun z ↦ F₂_conj (conjAIE (e.symm z))
  have he_ball : e '' ball (0 : ℂ) R = ball x R := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball, ← he0, e.dist_map]; exact mem_ball.1 hw
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [mem_ball, ← e.dist_map, e.apply_symm_apply, he0]; exact mem_ball.1 hz
  have hball_sub : ball x R ⊆ ball c r := by
    rw [← he_ball]
    rintro _ ⟨w, hw, rfl⟩
    exact hballB (ball_subset_ball hR_le_R₀ hw)
  have hU₁_open : IsOpen U₁ :=
    e.toHomeomorph.isOpenMap _ (isOpen_upperHalfGraph hφ_cd.continuous)
  have hU₂_open : IsOpen U₂ :=
    e.toHomeomorph.isOpenMap _ (isOpen_lowerHalfGraph hφ_cd.continuous)
  have hdisj : Disjoint U₁ U₂ :=
    (disjoint_upperHalfGraph_lowerHalfGraph R φ).image e.injective.injOn (subset_univ _)
      (subset_univ _)
  have hU₁_conn : IsConnected U₁ := by
    rw [show U₁ = e '' upperHalfGraph R φ_sm by rw [← hup_sm]]
    exact (isConnected_upperHalfGraph hR_pos hφ_sm_cd hφ_sm0 hφ_sm_lip).image e
      e.continuous.continuousOn
  have hU₂_conn : IsConnected U₂ := by
    have hconj_eq : lowerHalfGraph R φ_sm = conjAIE '' upperHalfGraph R (fun s ↦ -φ_sm s) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := mem_lowerHalfGraph.1 hz
        refine ⟨conjAIE z, mem_upperHalfGraph.2 ⟨?_, ?_⟩, by simp [conjAIE]⟩
        · simpa [conjAIE, mem_ball, dist_zero_right] using hz1
        · simp [conjAIE]; linarith
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw1, hw2⟩ := mem_upperHalfGraph.1 hw
        refine mem_lowerHalfGraph.2 ⟨by simpa [conjAIE, mem_ball, dist_zero_right] using hw1, ?_⟩
        simp [conjAIE]; linarith
    have hconn_lo : IsConnected (lowerHalfGraph R φ_sm) := by
      rw [hconj_eq]
      exact (isConnected_upperHalfGraph hR_pos hφ_sm_cd.neg (by simp [hφ_sm0])
        (fun s ↦ by simpa [deriv.neg] using hφ_sm_lip s)).image conjAIE
          conjAIE.continuous.continuousOn
    rw [show U₂ = e '' lowerHalfGraph R φ_sm by rw [← hlo_sm]]
    exact hconn_lo.image e e.continuous.continuousOn
  have hpart : ball x R \ K = U₁ ∪ U₂ := by
    ext z
    constructor
    · rintro ⟨hzB, hzK⟩
      set w : ℂ := e.symm z
      have hwB : w ∈ ball (0 : ℂ) R := by
        rw [mem_ball, ← e.dist_map, e.apply_symm_apply, he0]; exact mem_ball.1 hzB
      have hwK : w ∉ e ⁻¹' K := by simpa [w] using hzK
      have hne : w.im ≠ φ w.re := fun him ↦ by
        have hmem : w ∈ {y ∈ ball (0 : ℂ) R₀ | y.im = φ y.re} :=
          ⟨ball_subset_ball hR_le_R₀ hwB, him⟩
        rw [← hK_eq] at hmem; exact hwK hmem.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨w, mem_lowerHalfGraph.2 ⟨hwB, hlt⟩, e.apply_symm_apply z⟩
      · exact Or.inl ⟨w, mem_upperHalfGraph.2 ⟨hwB, hgt⟩, e.apply_symm_apply z⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨hw1, hw2⟩ := mem_upperHalfGraph.1 hw
        refine ⟨he_ball ▸ ⟨w, hw1, rfl⟩, fun hK ↦ ?_⟩
        have hmem : w ∈ (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ := ⟨hK, ball_subset_ball hR_le_R₀ hw1⟩
        rw [hK_eq] at hmem; exact hw2.ne' hmem.2
      · obtain ⟨hw1, hw2⟩ := mem_lowerHalfGraph.1 hw
        refine ⟨he_ball ▸ ⟨w, hw1, rfl⟩, fun hK ↦ ?_⟩
        have hmem : w ∈ (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ := ⟨hK, ball_subset_ball hR_le_R₀ hw1⟩
        rw [hK_eq] at hmem; exact hw2.ne hmem.2
  have hx_fr₁ : x ∈ frontier U₁ := by
    rw [← he0]
    change e.toHomeomorph 0 ∈ frontier (e.toHomeomorph '' upperHalfGraph R φ)
    rw [← e.toHomeomorph.image_frontier]
    exact ⟨0, zero_mem_frontier_upperHalfGraph hR_pos hφ_cd.continuous hφ0, rfl⟩
  have hx_fr₂ : x ∈ frontier U₂ := by
    have hconj_eq : lowerHalfGraph R φ = conjAIE '' upperHalfGraph R (fun s ↦ -φ s) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := mem_lowerHalfGraph.1 hz
        refine ⟨conjAIE z, mem_upperHalfGraph.2
          ⟨by simpa [conjAIE, mem_ball, dist_zero_right] using hz1, ?_⟩, by simp [conjAIE]⟩
        simp [conjAIE]; linarith
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw1, hw2⟩ := mem_upperHalfGraph.1 hw
        refine mem_lowerHalfGraph.2 ⟨by simpa [conjAIE, mem_ball, dist_zero_right] using hw1, ?_⟩
        simp [conjAIE]; linarith
    have h0_fr₂ : (0 : ℂ) ∈ frontier (lowerHalfGraph R φ) := by
      rw [hconj_eq]
      change (0 : ℂ) ∈ frontier (conjAIE.toHomeomorph '' upperHalfGraph R (fun s ↦ -φ s))
      rw [← conjAIE.toHomeomorph.image_frontier]
      exact ⟨0, zero_mem_frontier_upperHalfGraph hR_pos hφ_cd.continuous.neg (by simp [hφ0]),
        by simp [conjAIE]⟩
    rw [← he0]
    change e.toHomeomorph 0 ∈ frontier (e.toHomeomorph '' lowerHalfGraph R φ)
    rw [← e.toHomeomorph.image_frontier]
    exact ⟨0, h0_fr₂, rfl⟩
  have he_symm_cd : ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
    have heq : (e.symm : ℂ → ℂ) =
        fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv z + e.symm 0 :=
      funext fun z ↦ by simpa using e.symm.map_vadd 0 z
    rw [heq]
    exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
  have hconj_cd : ContDiff ℝ 1 (conjAIE : ℂ → ℂ) :=
    Complex.conjLIE.toContinuousLinearEquiv.contDiff
  have hf₁_cd : ContDiffOn ℝ 1 f₁ (ball x R) :=
    (hF₁_cd.mono (ball_subset_ball hR_le_R₁)).comp he_symm_cd.contDiffOn fun z hz ↦ by
      rw [mem_ball, ← e.dist_map, e.apply_symm_apply, he0]; exact mem_ball.1 hz
  have hf₂_cd : ContDiffOn ℝ 1 f₂ (ball x R) :=
    (hF₂_conj_cd.mono (ball_subset_ball hR_le_R₂)).comp (hconj_cd.comp he_symm_cd).contDiffOn
      fun z hz ↦ by
        have hw : e.symm z ∈ ball (0 : ℂ) R := by
          rw [mem_ball, ← e.dist_map, e.apply_symm_apply, he0]; exact mem_ball.1 hz
        simpa [conjAIE, mem_ball, dist_zero_right] using hw
  -- Transport `=ᵐ` from `upperHalfGraph R₁ φ` and `upperHalfGraph R₂ (-φ)` to `U₁` and `U₂`.
  have hu_f₁ : u =ᵐ[volume.restrict U₁] f₁ := by
    have h1 : (u ∘ e) =ᵐ[volume.restrict (upperHalfGraph R φ)] F₁ :=
      ae_mono (Measure.restrict_mono (fun z hz ↦
        mem_upperHalfGraph.2 ⟨ball_subset_ball hR_le_R₁ (mem_upperHalfGraph.1 hz).1,
          (mem_upperHalfGraph.1 hz).2⟩) le_rfl) hF₁_ae
    have hpre : e.symm ⁻¹' upperHalfGraph R φ = U₁ := by
      ext z
      exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    have hmp : MeasurePreserving e.symm (volume.restrict U₁)
        (volume.restrict (upperHalfGraph R φ)) := by
      rw [← hpre]
      exact (measurePreserving_affineIsometryEquiv e.symm).restrict_preimage_emb
        e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding (upperHalfGraph R φ)
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp h1
    exact hcomp.mono fun z hz ↦ by simpa [f₁] using hz
  have hu_f₂ : u =ᵐ[volume.restrict U₂] f₂ := by
    have h1 : ((u ∘ e) ∘ conjAIE) =ᵐ[volume.restrict (upperHalfGraph R (fun s ↦ -φ s))] F₂_conj :=
      ae_mono (Measure.restrict_mono (fun z hz ↦
        mem_upperHalfGraph.2 ⟨ball_subset_ball hR_le_R₂ (mem_upperHalfGraph.1 hz).1,
          (mem_upperHalfGraph.1 hz).2⟩) le_rfl) hF₂_conj_ae
    let Ψ₂ : ℂ ≃ᵃⁱ[ℝ] ℂ := e.symm.trans conjAIE
    have hpre : Ψ₂ ⁻¹' upperHalfGraph R (fun s ↦ -φ s) = U₂ := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := mem_upperHalfGraph.1 hz
        refine ⟨e.symm z, mem_lowerHalfGraph.2 ⟨?_, ?_⟩, e.apply_symm_apply z⟩
        · simpa [Ψ₂, conjAIE, mem_ball, dist_zero_right] using hz1
        · have : -φ (e.symm z).re < -(e.symm z).im := by simpa [Ψ₂, conjAIE] using hz2
          linarith
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw1, hw2⟩ := mem_lowerHalfGraph.1 hw
        refine mem_upperHalfGraph.2
          ⟨by simpa [Ψ₂, conjAIE, mem_ball, dist_zero_right] using hw1, ?_⟩
        simp [Ψ₂, conjAIE]; linarith
    have hmp : MeasurePreserving Ψ₂ (volume.restrict U₂)
        (volume.restrict (upperHalfGraph R (fun s ↦ -φ s))) := by
      rw [← hpre]
      exact (measurePreserving_affineIsometryEquiv Ψ₂).restrict_preimage_emb
        Ψ₂.toHomeomorph.toMeasurableEquiv.measurableEmbedding (upperHalfGraph R (fun s ↦ -φ s))
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp h1
    exact hcomp.mono fun z hz ↦ by
      have heq : e (conjAIE (conjAIE (e.symm z))) = z := by simp [conjAIE]
      simpa [f₂, Ψ₂, heq] using hz
  exact ⟨R, hR_pos, U₁, U₂, f₁, f₂, hball_sub, hU₁_open, hU₂_open, hdisj, hU₁_conn, hU₂_conn,
    hpart, hx_fr₁, hx_fr₂, hf₁_cd, hf₂_cd, hu_f₁, hu_f₂⟩

end PaperLib.MumfordShah
