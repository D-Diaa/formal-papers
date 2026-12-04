module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceAtlas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Data.SignType.Basic
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Homological Orientation and Orientation-Reversing Involution on `HandleSurface g`

Constructs the canonical homological orientation `handleSurfaceOrientation g` from the holomorphic
atlas of `HandleSurface g`, and builds the explicit orientation-reversing conjugation involution
`handleSurfaceConj g` with homological degree `-1`.

## Main declarations

- `TopologicalSpace.handleSurfaceOrientation`,
  `TopologicalSpace.nonempty_homologicalOrientation_handleSurface`,
  `TopologicalSpace.exists_homologicalOrientation_handleSurface`
- `TopologicalSpace.onePointConj`, `TopologicalSpace.handleSurfaceConj`,
  `TopologicalSpace.degree_handleSurfaceConj`
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section OrientationAndConj

/-- The real Jacobian determinant of multiplication by `c : ℂ` is `Complex.normSq c`. -/
private lemma det_mul_complex_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  change LinearMap.det L = Complex.normSq c
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [L, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.normSq_apply]

/-- A complex-differentiable map with nonzero derivative `c ≠ 0` has positive real Jacobian
determinant `Complex.normSq c > 0`. -/
private lemma sign_det_of_hasDerivAt {f : ℂ → ℂ} {z c : ℂ} (hf : HasDerivAt f c z) (hc : c ≠ 0) :
    ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ f'.det ≠ 0 ∧ (SignType.sign f'.det : ℤ) = 1 := by
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ,
    hf.hasFDerivAt.restrictScalars ℝ, ?_, ?_⟩
  · rw [det_mul_complex_restrictScalars]; exact (Complex.normSq_pos.mpr hc).ne'
  · rw [det_mul_complex_restrictScalars, sign_pos (Complex.normSq_pos.mpr hc)]; rfl

/-- Canonical orientation `Complex.basisOneI.orientation` on `ℂ`. -/
abbrev complexOrient : Orientation ℝ ℂ (Fin 2) := Complex.basisOneI.orientation

/-- Transition between `handleAmbientChart g` and `handleInftyChart g` is `z ↦ z⁻¹`, hence
orientation-preserving. -/
private lemma localOrient_ambient_eq_infty (g : ℕ) {a : HandleSurface g}
    (haA : a ∈ (handleAmbientChart g).source) (haI : a ∈ (handleInftyChart g).source) :
    (handleInftyChart g).localOrientationOfOrientedChart haI complexOrient
        finrank_real_complex =
      (handleAmbientChart g).localOrientationOfOrientedChart haA complexOrient
        finrank_real_complex := by
  set z₀ := handleAmbientChart g a
  have hz₀ : z₀ ∈ handleAmbientTarget g := (handleAmbientChart g).map_source haA
  set w₀ := handleInftyChart g a
  have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
    (handleInftyChart g).map_source haI
  have hrel : (z₀ : OnePoint ℂ) = inftyInvToOnePoint w₀ := by
    have hA : handleQuot g ⟨(z₀ : OnePoint ℂ), handleComplDisks_subset_handleDomain g
        ((coe_mem_handleComplDisks_iff g z₀).mpr hz₀)⟩ = a :=
      (handleAmbientChart_symm_apply g hz₀).symm.trans ((handleAmbientChart g).left_inv haA)
    have hI : handleQuot g ⟨inftyInvToOnePoint w₀, handleComplDisks_subset_handleDomain g
        (inftyInvToOnePoint_mem_handleComplDisks g hw₀)⟩ = a :=
      (handleInftyChart_symm_apply g hw₀).symm.trans ((handleInftyChart g).left_inv haI)
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z₀).mpr hz₀) (handleQuot_eq_iff.mp (hA.trans hI.symm))
    exact congrArg Subtype.val heq
  have hz₀_ne : z₀ ≠ 0 := by
    rw [inftyInvToOnePoint_def] at hrel
    split_ifs at hrel with h0
    · exact absurd hrel (OnePoint.coe_ne_infty z₀)
    · rw [OnePoint.coe_eq_coe.mp hrel]; exact inv_ne_zero h0
  have hV : (handleAmbientChart g).target ∩ (handleAmbientChart g).symm ⁻¹'
      (handleInftyChart g).source ∈ 𝓝 z₀ :=
    ((handleAmbientChart g).isOpen_inter_preimage_symm (handleInftyChart g).open_source).mem_nhds
      ⟨hz₀, by rw [mem_preimage, (handleAmbientChart g).left_inv haA]; exact haI⟩
  have htrans_eq : (handleInftyChart g ∘ (handleAmbientChart g).symm) =ᶠ[𝓝 z₀] Inv.inv := by
    filter_upwards [hV] with z ⟨hzT, hzI⟩
    change handleInftyChart g ((handleAmbientChart g).symm z) = z⁻¹
    set w := handleInftyChart g ((handleAmbientChart g).symm z)
    have hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
      (handleInftyChart g).map_source hzI
    have hA : handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
        ((coe_mem_handleComplDisks_iff g z).mpr hzT)⟩ = (handleAmbientChart g).symm z :=
      (handleAmbientChart_symm_apply g hzT).symm
    have hI : handleQuot g ⟨inftyInvToOnePoint w, handleComplDisks_subset_handleDomain g
        (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ = (handleAmbientChart g).symm z :=
      (handleInftyChart_symm_apply g hw).symm.trans ((handleInftyChart g).left_inv hzI)
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z).mpr hzT) (handleQuot_eq_iff.mp (hA.trans hI.symm))
    have hz1 : (z : OnePoint ℂ) = inftyInvToOnePoint w := congrArg Subtype.val heq
    rw [inftyInvToOnePoint_def] at hz1
    split_ifs at hz1 with h0
    · exact absurd hz1 (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_eq_coe.mp hz1, inv_inv]
  have hderiv : HasDerivAt (handleInftyChart g ∘ (handleAmbientChart g).symm) (-(z₀ ^ 2)⁻¹) z₀ :=
    (hasDerivAt_inv hz₀_ne).congr_of_eventuallyEq htrans_eq
  obtain ⟨f', hf', hdet, hsign⟩ :=
    sign_det_of_hasDerivAt hderiv (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz₀_ne)))
  apply Subtype.ext
  rw [(handleAmbientChart g).coe_localOrientationOfOrientedChart_eq_sign_det_smul complexOrient
      finrank_real_complex (handleInftyChart g) haA haI hf' hdet, hsign, one_zsmul]

/-- Transition between `handleSeamChart g i` and `handleAmbientChart g` is holomorphic with
nonzero derivative on both sides (`‖w‖ > 1` and `‖w‖ < 1`), hence orientation-preserving. -/
private lemma localOrient_seam_eq_ambient (g : ℕ) (i : Fin g) {a : HandleSurface g}
    (haS : a ∈ (handleSeamChart g i).source) (haA : a ∈ (handleAmbientChart g).source) :
    (handleAmbientChart g).localOrientationOfOrientedChart haA complexOrient
        finrank_real_complex =
      (handleSeamChart g i).localOrientationOfOrientedChart haS complexOrient
        finrank_real_complex := by
  set w₀ := handleSeamChart g i a
  have hw₀ : w₀ ∈ seamChartTarget := (handleSeamChart g i).map_source haS
  have hV : seamChartTarget ∩ (handleSeamChart g i).symm ⁻¹' (handleAmbientChart g).source ∈ 𝓝 w₀ :=
    ((handleSeamChart g i).isOpen_inter_preimage_symm (handleAmbientChart g).open_source).mem_nhds
      ⟨hw₀, by rw [mem_preimage, (handleSeamChart g i).left_inv haS]; exact haA⟩
  have hw₀_ne1 : ‖w₀‖ ≠ 1 := by
    intro hnorm1
    set z₀ := handleAmbientChart g a
    have hz₀ : z₀ ∈ handleAmbientTarget g := (handleAmbientChart g).map_source haA
    have hA : handleQuot g ⟨(z₀ : OnePoint ℂ), handleComplDisks_subset_handleDomain g
        ((coe_mem_handleComplDisks_iff g z₀).mpr hz₀)⟩ = a :=
      (handleAmbientChart_symm_apply g hz₀).symm.trans ((handleAmbientChart g).left_inv haA)
    have hS : handleQuot g ⟨seamInvToOnePoint i.1 w₀,
        seamInvToOnePoint_mem_handleDomain g i hw₀⟩ = a :=
      (handleSeamChart_symm_apply g i hw₀).symm.trans ((handleSeamChart g i).left_inv haS)
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z₀).mpr hz₀) (handleQuot_eq_iff.mp (hA.trans hS.symm))
    have hz_eq : (z₀ : OnePoint ℂ) = seamInvToOnePoint i.1 w₀ := congrArg Subtype.val heq
    simp only [seamInvToOnePoint_def, hnorm1.ge, ↓reduceIte] at hz_eq
    have hlt := hz₀ ⟨2 * i.1, by omega⟩
    rw [OnePoint.coe_eq_coe.mp hz_eq] at hlt; push_cast at hlt
    rw [add_sub_cancel_left, norm_mul, hnorm1] at hlt; norm_num at hlt
  have htrans_eval : ∀ w ∈ seamChartTarget, (handleSeamChart g i).symm w ∈ handleAmbientSource g →
      handleAmbientChart g ((handleSeamChart g i).symm w) =
        if 1 ≤ ‖w‖ then 4 * (2 * i.1 : ℝ) + (1 / 2 : ℂ) * w
        else 4 * (2 * i.1 + 1 : ℝ) - (1 / 2 : ℂ) * w⁻¹ := by
    intro w hw hwa
    set z := handleAmbientChart g ((handleSeamChart g i).symm w)
    have hz : z ∈ handleAmbientTarget g := (handleAmbientChart g).map_source hwa
    have hA : handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
        ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩ = (handleSeamChart g i).symm w :=
      (handleAmbientChart_symm_apply g hz).symm.trans ((handleAmbientChart g).left_inv hwa)
    have hS : handleQuot g ⟨seamInvToOnePoint i.1 w,
        seamInvToOnePoint_mem_handleDomain g i hw⟩ = (handleSeamChart g i).symm w :=
      (handleSeamChart_symm_apply g i hw).symm
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z).mpr hz) (handleQuot_eq_iff.mp (hA.trans hS.symm))
    have hz1 : (z : OnePoint ℂ) = seamInvToOnePoint i.1 w := congrArg Subtype.val heq
    rw [seamInvToOnePoint_def] at hz1
    split_ifs at hz1 ⊢ <;>
    · have hcoe := OnePoint.coe_eq_coe.mp hz1
      push_cast at hcoe ⊢; exact hcoe
  rcases lt_or_gt_of_ne hw₀_ne1 with hlt | hgt
  · have hopen : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 w₀ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
    have hev : (handleAmbientChart g ∘ (handleSeamChart g i).symm) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ (4 * (2 * i.1 + 1 : ℝ) : ℂ) - (1 / 2 : ℂ) * w⁻¹ := by
      filter_upwards [hV, hopen] with w ⟨hwT, hwA⟩ hwn
      change handleAmbientChart g ((handleSeamChart g i).symm w) = _
      rw [htrans_eval w hwT hwA, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hwn)]
    have hw₀_ne : w₀ ≠ 0 := by
      have h12 : (1 / 2 : ℝ) < ‖w₀‖ := hw₀.1
      intro h0; rw [h0, norm_zero] at h12; linarith
    have hderiv : HasDerivAt (handleAmbientChart g ∘ (handleSeamChart g i).symm)
        ((1 / 2 : ℂ) * (w₀ ^ 2)⁻¹) w₀ := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ (4 * (2 * i.1 + 1 : ℝ) : ℂ) - (1 / 2 : ℂ) * w⁻¹)
          (0 - (1 / 2 : ℂ) * (-(w₀ ^ 2)⁻¹)) w₀ :=
        (hasDerivAt_const w₀ _).sub ((hasDerivAt_inv hw₀_ne).const_mul _)
      rw [show (0 : ℂ) - (1 / 2 : ℂ) * (-(w₀ ^ 2)⁻¹) = (1 / 2 : ℂ) * (w₀ ^ 2)⁻¹ by ring] at hd1
      exact hd1.congr_of_eventuallyEq hev
    obtain ⟨f', hf', hdet, hsign⟩ := sign_det_of_hasDerivAt hderiv
      (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 hw₀_ne)))
    apply Subtype.ext
    rw [(handleSeamChart g i).coe_localOrientationOfOrientedChart_eq_sign_det_smul complexOrient
        finrank_real_complex (handleAmbientChart g) haS haA hf' hdet, hsign, one_zsmul]
  · have hopen : {w : ℂ | 1 < ‖w‖} ∈ 𝓝 w₀ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
    have hev : (handleAmbientChart g ∘ (handleSeamChart g i).symm) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ (4 * (2 * i.1 : ℝ) : ℂ) + (1 / 2 : ℂ) * w := by
      filter_upwards [hV, hopen] with w ⟨hwT, hwA⟩ hwn
      change handleAmbientChart g ((handleSeamChart g i).symm w) = _
      rw [htrans_eval w hwT hwA, ite_eq_left_iff.mpr fun h ↦ absurd hwn.le h]
    have hderiv :
        HasDerivAt (handleAmbientChart g ∘ (handleSeamChart g i).symm) (1 / 2 : ℂ) w₀ := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ (4 * (2 * i.1 : ℝ) : ℂ) + (1 / 2 : ℂ) * w)
          (0 + (1 / 2 : ℂ) * 1) w₀ :=
        (hasDerivAt_const w₀ _).add ((hasDerivAt_id w₀).const_mul _)
      rw [show (0 : ℂ) + (1 / 2 : ℂ) * 1 = (1 / 2 : ℂ) by ring] at hd1
      exact hd1.congr_of_eventuallyEq hev
    obtain ⟨f', hf', hdet, hsign⟩ := sign_det_of_hasDerivAt hderiv (by norm_num)
    apply Subtype.ext
    rw [(handleSeamChart g i).coe_localOrientationOfOrientedChart_eq_sign_det_smul complexOrient
        finrank_real_complex (handleAmbientChart g) haS haA hf' hdet, hsign, one_zsmul]

/-- Any two charts in `atlas ℂ (HandleSurface g)` induce the exact same local orientation at every
point of their overlap. -/
private lemma localOrient_atlas_eq (g : ℕ) {φ χ : OpenPartialHomeomorph (HandleSurface g) ℂ}
    (hφ : φ ∈ atlas ℂ (HandleSurface g)) (hχ : χ ∈ atlas ℂ (HandleSurface g))
    {a : HandleSurface g} (haφ : a ∈ φ.source) (haχ : a ∈ χ.source) :
    φ.localOrientationOfOrientedChart haφ complexOrient finrank_real_complex =
      χ.localOrientationOfOrientedChart haχ complexOrient finrank_real_complex := by
  have hmem : ∀ ψ ∈ atlas ℂ (HandleSurface g),
      ψ = handleAmbientChart g ∨ ψ = handleInftyChart g ∨ ∃ i : Fin g, ψ = handleSeamChart g i := by
    intro ψ hψ
    rcases hψ with (rfl | rfl) | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  rcases hmem φ hφ with rfl | rfl | ⟨i, rfl⟩ <;>
  rcases hmem χ hχ with rfl | rfl | ⟨j, rfl⟩
  · rfl
  · exact (localOrient_ambient_eq_infty g haφ haχ).symm
  · exact localOrient_seam_eq_ambient g j haχ haφ
  · exact localOrient_ambient_eq_infty g haχ haφ
  · rfl
  · exact absurd haχ (Set.disjoint_left.mp (disjoint_handleInftySource_handleSeamSource g j) haφ)
  · exact (localOrient_seam_eq_ambient g i haφ haχ).symm
  · exact absurd haφ (Set.disjoint_left.mp (disjoint_handleInftySource_handleSeamSource g i) haχ)
  · have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_handleSeamSource hne) haφ haχ
    subst hij; rfl

/-- The canonical homological orientation of `HandleSurface g` induced by its holomorphic atlas. -/
def handleSurfaceOrientation (g : ℕ) : TauCeti.HomologicalOrientation (HandleSurface g) ℂ 2 where
  toFun x := (chartAt ℂ x).localOrientationOfOrientedChart (mem_chart_source ℂ x)
    complexOrient finrank_real_complex
  localOrientationTransport_toFun' {x y} f := by
    set z : ∀ a : HandleSurface g, TauCeti.LocalOrientation (HandleSurface g) a 2 := fun a ↦
      (chartAt ℂ a).localOrientationOfOrientedChart (mem_chart_source ℂ a)
        complexOrient finrank_real_complex
    have hball : ∀ b : HandleSurface g,
        ∃ r > 0, Metric.closedBall (chartAt ℂ b b) r ⊆ (chartAt ℂ b).target := by
      intro b
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (chartAt ℂ b).open_target _
        (mem_chart_target ℂ b)
      exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεsub⟩
    choose r hr hrφ using hball
    let U (b : HandleSurface g) : Set (HandleSurface g) :=
      (chartAt ℂ b).symm '' Metric.ball (chartAt ℂ b b) (r b)
    have hU (b : HandleSurface g) : U b ∈ 𝓝 b := by
      have h := (chartAt ℂ b).symm.image_mem_nhds (mem_chart_target ℂ b)
        (Metric.ball_mem_nhds (chartAt ℂ b b) (hr b))
      rwa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)] at h
    have hpath (b : HandleSurface g) {c d : HandleSurface g} (γ : Path c d)
        (hγ : ∀ t, γ t ∈ U b) :
        TauCeti.localOrientationTransport (HandleSurface g) ℂ 2
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk c ⟶ FundamentalGroupoid.mk d)
          (z c) = z d := by
      set φ := chartAt ℂ b
      have hγK (t) : γ t ∈ φ.symm '' Metric.closedBall (φ b) (r b) :=
        Set.image_mono Metric.ball_subset_closedBall (hγ t)
      have hmem {e : HandleSurface g} (he : e ∈ φ.symm '' Metric.closedBall (φ b) (r b)) :
          ∃ h : e ∈ φ.source, z e = φ.localOrientationOfOrientedChart h complexOrient
            finrank_real_complex := by
        obtain ⟨q, hq, rfl⟩ := he
        have hq' : φ.symm q ∈ φ.source := φ.map_target (hrφ b hq)
        exact ⟨hq', localOrient_atlas_eq g (chart_mem_atlas ℂ _) (chart_mem_atlas ℂ b)
          (mem_chart_source ℂ _) hq'⟩
      obtain ⟨hc, hzc⟩ := hmem (γ.source ▸ hγK 0)
      obtain ⟨hd, hzd⟩ := hmem (γ.target ▸ hγK 1)
      rw [hzc, hzd]
      exact φ.localOrientationTransport_localOrientationOfOrientedChart complexOrient
        finrank_real_complex (convex_closedBall _ _) (isCompact_closedBall _ _)
        (hrφ b) γ hγK hc hd
    let S : Subgroupoid (FundamentalGroupoid (HandleSurface g)) :=
      { arrows c d := {p | TauCeti.localOrientationTransport (HandleSurface g) ℂ 2 p (z c.as) =
          z d.as}
        inv {c d p} hp := by
          rw [Set.mem_ofPred_eq, ← hp, ← Equiv.trans_apply,
            ← TauCeti.localOrientationTransport_comp]
          simp
        mul {c d e p} hp {p'} hp' := by
          rw [Set.mem_ofPred_eq, TauCeti.localOrientationTransport_comp, Equiv.trans_apply,
            hp, hp'] }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (U := U)
        fun b ↦ ⟨b, hU b⟩]
      refine iSup_le fun b ↦ ?_
      rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
      rintro ⟨⟨c⟩, ⟨d⟩, p⟩ -
      induction p using Path.Homotopic.Quotient.ind with | mk γ =>
      exact hpath b (γ.map continuous_subtype_val) fun t ↦ (γ t).2
    have hf : f ∈ S.arrows x y := hS ▸ trivial
    exact hf

theorem handleSurfaceOrientation_apply (g : ℕ) (x : HandleSurface g) :
    handleSurfaceOrientation g x =
      (chartAt ℂ x).localOrientationOfOrientedChart (mem_chart_source ℂ x)
        complexOrient finrank_real_complex := rfl

/-- Every `HandleSurface g` admits a homological orientation. -/
theorem nonempty_homologicalOrientation_handleSurface (g : ℕ) :
    Nonempty (TauCeti.HomologicalOrientation (HandleSurface g) ℂ 2) :=
  ⟨handleSurfaceOrientation g⟩

/-- For `2 ≤ g`, `HandleSurface g` admits a homological orientation. -/
theorem exists_homologicalOrientation_handleSurface {g : ℕ} (_hg : 2 ≤ g) :
    Nonempty (TauCeti.HomologicalOrientation (HandleSurface g) ℂ 2) :=
  ⟨handleSurfaceOrientation g⟩

/-- Complex conjugation extended to `OnePoint ℂ` (fixing `∞`). -/
def onePointConj : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun p := OnePoint.elim p OnePoint.infty fun z ↦ ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)
  invFun p := OnePoint.elim p OnePoint.infty fun z ↦ ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)
  left_inv p := by induction p using OnePoint.rec <;> simp
  right_inv p := by induction p using OnePoint.rec <;> simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro p
    induction p using OnePoint.rec with
    | coe z =>
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)).mp
        (OnePoint.continuous_coe.comp Complex.continuous_conj).continuousAt
    | infty =>
      rw [ContinuousAt, OnePoint.elim_infty, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨hKc, hKcomp⟩
      have hK'c : IsClosed ((starRingEnd ℂ) ⁻¹' K) := hKc.preimage Complex.continuous_conj
      have hK'comp : IsCompact ((starRingEnd ℂ) ⁻¹' K) := by
        have : (starRingEnd ℂ) ⁻¹' K = (starRingEnd ℂ) '' K := by
          ext z; simp only [mem_preimage, mem_image]
          exact ⟨fun h ↦ ⟨starRingEnd ℂ z, h, by simp⟩,
            by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
        rw [this]; exact hKcomp.image Complex.continuous_conj
      filter_upwards [OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK'c, hK'comp⟩] with q hq
      induction q using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe w =>
        rcases hq with ⟨w', hw', heq⟩ | hinf
        · rw [OnePoint.coe_eq_coe.mp heq] at hw'
          exact Or.inl ⟨starRingEnd ℂ w, hw', rfl⟩
        · exact absurd hinf (OnePoint.coe_ne_infty w)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro p
    induction p using OnePoint.rec with
    | coe z =>
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)).mp
        (OnePoint.continuous_coe.comp Complex.continuous_conj).continuousAt
    | infty =>
      rw [ContinuousAt, OnePoint.elim_infty, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨hKc, hKcomp⟩
      have hK'c : IsClosed ((starRingEnd ℂ) ⁻¹' K) := hKc.preimage Complex.continuous_conj
      have hK'comp : IsCompact ((starRingEnd ℂ) ⁻¹' K) := by
        have : (starRingEnd ℂ) ⁻¹' K = (starRingEnd ℂ) '' K := by
          ext z; simp only [mem_preimage, mem_image]
          exact ⟨fun h ↦ ⟨starRingEnd ℂ z, h, by simp⟩,
            by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
        rw [this]; exact hKcomp.image Complex.continuous_conj
      filter_upwards [OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK'c, hK'comp⟩] with q hq
      induction q using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe w =>
        rcases hq with ⟨w', hw', heq⟩ | hinf
        · rw [OnePoint.coe_eq_coe.mp heq] at hw'
          exact Or.inl ⟨starRingEnd ℂ w, hw', rfl⟩
        · exact absurd hinf (OnePoint.coe_ne_infty w)

lemma onePointConj_mem_handleDomain (g : ℕ) {x : OnePoint ℂ} (hx : x ∈ handleDomain g) :
    onePointConj x ∈ handleDomain g := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_handleDomain g
  | coe z =>
    rw [coe_mem_handleDomain_iff] at hx
    change ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) ∈ handleDomain g
    rw [coe_mem_handleDomain_iff]
    intro k
    have hnorm : ‖starRingEnd ℂ z - (4 * (k.1 : ℝ) : ℂ)‖ = ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
      have hsub : starRingEnd ℂ z - (4 * (k.1 : ℝ) : ℂ) =
          starRingEnd ℂ (z - (4 * (k.1 : ℝ) : ℂ)) := by
        have hc : starRingEnd ℂ (4 * (k.1 : ℝ) : ℂ) = (4 * (k.1 : ℝ) : ℂ) := by
          rw [show (4 * (k.1 : ℝ) : ℂ) = ((4 * (k.1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.conj_ofReal]
        rw [map_sub, hc]
      rw [hsub, Complex.norm_conj]
    rw [hnorm]; exact hx k

private lemma circle_coe_inv_eq_star (u : Circle) : ((u⁻¹ : Circle) : ℂ) = star (u : ℂ) := by
  have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
    rw [show star (u : ℂ) = starRingEnd ℂ (u : ℂ) from rfl, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  exact (show ((u⁻¹ : Circle) : ℂ) = (u : ℂ)⁻¹ from rfl).trans
    (eq_inv_of_mul_eq_one_right hmul).symm

private lemma onePointConj_seamLeftPt (i : ℕ) (u : Circle) :
    onePointConj (seamLeftPt i u) = seamLeftPt i u⁻¹ := by
  change ((starRingEnd ℂ (seamLeftComplex i u) : ℂ) : OnePoint ℂ) =
    ((seamLeftComplex i u⁻¹ : ℂ) : OnePoint ℂ)
  congr 1
  rw [seamLeftComplex_def, seamLeftComplex_def]
  have h4 : starRingEnd ℂ (4 * ((2 * i : ℕ) : ℝ) : ℂ) = (4 * ((2 * i : ℕ) : ℝ) : ℂ) := by
    rw [show (4 * ((2 * i : ℕ) : ℝ) : ℂ) = ((4 * ((2 * i : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  have h12 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [map_add, h4, map_mul, h12, show starRingEnd ℂ (u : ℂ) = star (u : ℂ) from rfl,
    circle_coe_inv_eq_star]

private lemma onePointConj_seamRightPt (i : ℕ) (u : Circle) :
    onePointConj (seamRightPt i u) = seamRightPt i u⁻¹ := by
  change ((starRingEnd ℂ (seamRightComplex i u) : ℂ) : OnePoint ℂ) =
    ((seamRightComplex i u⁻¹ : ℂ) : OnePoint ℂ)
  congr 1
  rw [seamRightComplex_def, seamRightComplex_def]
  have h4 : starRingEnd ℂ (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) =
      (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) := by
    rw [show (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ) =
        ((4 * ((2 * i + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  have h12 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have hstar_eq : starRingEnd ℂ (star (u : ℂ)) = star ((u⁻¹ : Circle) : ℂ) := by
    rw [circle_coe_inv_eq_star]; rfl
  rw [map_sub, h4, map_mul, h12, hstar_eq]

lemma onePointConj_respects_rel (g : ℕ) {x y : handleDomain g}
    (h : handleGluingRel g x y) :
    handleGluingRel g ⟨onePointConj x.1, onePointConj_mem_handleDomain g x.2⟩
      ⟨onePointConj y.1, onePointConj_mem_handleDomain g y.2⟩ := by
  rcases h with rfl | ⟨i, u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i, u⁻¹, Or.inl ⟨?_, ?_⟩⟩
    · change onePointConj x.1 = seamLeftPt i.1 u⁻¹; rw [hx, onePointConj_seamLeftPt]
    · change onePointConj y.1 = seamRightPt i.1 u⁻¹; rw [hy, onePointConj_seamRightPt]
  · refine Or.inr ⟨i, u⁻¹, Or.inr ⟨?_, ?_⟩⟩
    · change onePointConj x.1 = seamRightPt i.1 u⁻¹; rw [hx, onePointConj_seamRightPt]
    · change onePointConj y.1 = seamLeftPt i.1 u⁻¹; rw [hy, onePointConj_seamLeftPt]

/-- The explicit orientation-reversing involution `handleSurfaceConj g` on `HandleSurface g`
induced by complex conjugation `z ↦ starRingEnd ℂ z` on `OnePoint ℂ`. -/
def handleSurfaceConj (g : ℕ) : HandleSurface g ≃ₜ HandleSurface g := by
  let f_raw : HandleSurface g → HandleSurface g :=
    Quotient.lift (fun x : handleDomain g ↦
      handleQuot g ⟨onePointConj x.1, onePointConj_mem_handleDomain g x.2⟩)
      (fun _ _ h ↦ Quotient.sound (onePointConj_respects_rel g h))
  have hf_cont : Continuous f_raw := by
    refine Continuous.quotient_lift ?_ _
    exact (continuous_handleQuot g).comp
      ((onePointConj.continuous.comp continuous_subtype_val).subtype_mk _)
  have hf_invol : Function.Involutive f_raw := by
    intro q
    obtain ⟨x, rfl⟩ := handleQuot_surjective g q
    apply congrArg (handleQuot g); apply Subtype.ext
    exact onePointConj.left_inv x.1
  exact
    { toFun := f_raw
      invFun := f_raw
      left_inv := hf_invol
      right_inv := hf_invol
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }

@[simp]
theorem handleSurfaceConj_handleQuot (g : ℕ) (x : handleDomain g) :
    handleSurfaceConj g (handleQuot g x) =
      handleQuot g ⟨onePointConj x.1, onePointConj_mem_handleDomain g x.2⟩ := rfl

@[simp]
theorem handleSurfaceConj_involutive (g : ℕ) (q : HandleSurface g) :
    handleSurfaceConj g (handleSurfaceConj g q) = q :=
  (handleSurfaceConj g).left_inv q

/-- The homological degree of `handleSurfaceConj g` is `-1` (with respect to any homological
orientation of `HandleSurface g`). -/
theorem degree_handleSurfaceConj (g : ℕ)
    (o : TauCeti.HomologicalOrientation (HandleSurface g) ℂ 2) :
    o.degree o finrank_real_complex
      (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) = -1 := by
  set o₀ := handleSurfaceOrientation g
  have hred : o.degree o finrank_real_complex
      (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) =
      o₀.degree o₀ finrank_real_complex
        (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) := by
    rcases o₀.eq_or_eq_neg finrank_real_complex o with rfl | rfl
    · rfl
    · rw [o₀.degree_neg_left (-o₀) finrank_real_complex finrank_real_complex,
        o₀.degree_neg_right o₀ finrank_real_complex finrank_real_complex, neg_neg]
  rw [hred]
  have hneg2_tgt : (-2 : ℂ) ∈ handleAmbientTarget g := by
    intro k
    have hre := Complex.abs_re_le_norm ((-2 : ℂ) - (4 * (k.1 : ℝ) : ℂ))
    simp only [sub_re, neg_re, re_ofNat, mul_re, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero] at hre
    have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    rw [abs_of_neg (by linarith)] at hre; linarith
  let x₀ : HandleSurface g := handleQuot g ⟨((-2 : ℂ) : OnePoint ℂ),
    handleComplDisks_subset_handleDomain g ((coe_mem_handleComplDisks_iff g (-2)).mpr hneg2_tgt)⟩
  have hx₀_amb : x₀ ∈ (handleAmbientChart g).source :=
    mem_handleAmbientSource_iff.mpr ⟨-2, hneg2_tgt, rfl⟩
  have hfix : handleSurfaceConj g x₀ = x₀ := by
    change handleQuot g ⟨onePointConj ((-2 : ℂ) : OnePoint ℂ), _⟩ = x₀
    apply congrArg (handleQuot g); apply Subtype.ext
    change ((starRingEnd ℂ (-2 : ℂ) : ℂ) : OnePoint ℂ) = ((-2 : ℂ) : OnePoint ℂ)
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have hfib : (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) ⁻¹' {x₀} = {x₀} := by
    ext q; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ (handleSurfaceConj g).injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩
  rw [← o₀.localDegree_eq_degree o₀ finrank_real_complex finrank_real_complex
        (handleSurfaceConj g).isProperMap x₀,
      o₀.localDegree_eq_localIndex o₀ finrank_real_complex finrank_real_complex
        _ hfib]
  have hconj_ev : (handleAmbientChart g ∘
      (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) ∘
      (handleAmbientChart g).symm) =ᶠ[𝓝 (handleAmbientChart g x₀)] (starRingEnd ℂ : ℂ → ℂ) := by
    have hopen : IsOpen (handleAmbientTarget g) := isOpen_handleAmbientTarget g
    have hmem : handleAmbientChart g x₀ ∈ handleAmbientTarget g :=
      (handleAmbientChart g).map_source hx₀_amb
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change handleAmbientChart g (handleSurfaceConj g ((handleAmbientChart g).symm z)) =
      starRingEnd ℂ z
    rw [handleAmbientChart_symm_apply g hz, handleSurfaceConj_handleQuot]
    have hzc : starRingEnd ℂ z ∈ handleAmbientTarget g := by
      intro k
      have hnorm : ‖starRingEnd ℂ z - (4 * (k.1 : ℝ) : ℂ)‖ = ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
        have hsub : starRingEnd ℂ z - (4 * (k.1 : ℝ) : ℂ) =
            starRingEnd ℂ (z - (4 * (k.1 : ℝ) : ℂ)) := by
          have hc : starRingEnd ℂ (4 * (k.1 : ℝ) : ℂ) = (4 * (k.1 : ℝ) : ℂ) := by
            rw [show (4 * (k.1 : ℝ) : ℂ) = ((4 * (k.1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.conj_ofReal]
          rw [map_sub, hc]
        rw [hsub, Complex.norm_conj]
      rw [hnorm]; exact hz k
    simpa [onePointConj] using handleAmbientChart_apply_coe g hzc
  have hfderiv : HasFDerivAt
      (handleAmbientChart g ∘ (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) ∘
        (handleAmbientChart g).symm)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (handleAmbientChart g x₀) :=
    Complex.conjCLE.hasFDerivAt.congr_of_eventuallyEq hconj_ev
  have hdet_eq : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
    change LinearMap.det (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) = -1
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
  have hdet_ne : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det ≠ 0 := by rw [hdet_eq]; norm_num
  have hsign : (SignType.sign (Complex.conjCLE : ℂ →L[ℝ] ℂ).det : ℤ) = -1 := by
    rw [hdet_eq, _root_.sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl
  have hx₀_amb' : (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) x₀ ∈
      (handleAmbientChart g).source := by
    change handleSurfaceConj g x₀ ∈ (handleAmbientChart g).source; rwa [hfix]
  have hloc := (handleAmbientChart g).localHomologyMap_restrict_localOrientationOfOrientedChart
    complexOrient finrank_real_complex (handleAmbientChart g)
    (handleSurfaceConj g : C(HandleSurface g, HandleSurface g))
    hx₀_amb hx₀_amb' isOpen_univ (mem_univ x₀)
    (fun z _ hz ↦ (handleSurfaceConj g).injective hz) hfderiv hdet_ne
  rw [hsign] at hloc
  have ho₀_x₀ : o₀ x₀ = (handleAmbientChart g).localOrientationOfOrientedChart hx₀_amb
      complexOrient finrank_real_complex := by
    rw [show o₀ x₀ = handleSurfaceOrientation g x₀ from rfl, handleSurfaceOrientation_apply]
    exact localOrient_atlas_eq g (chart_mem_atlas ℂ x₀) (Or.inl (Or.inl rfl))
      (mem_chart_source ℂ x₀) hx₀_amb
  have ho₀_fx₀ : o₀ ((handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) x₀) =
      (handleAmbientChart g).localOrientationOfOrientedChart hx₀_amb'
        complexOrient finrank_real_complex := by
    rw [show o₀ _ = handleSurfaceOrientation g _ from rfl, handleSurfaceOrientation_apply]
    exact localOrient_atlas_eq g (chart_mem_atlas ℂ _) (Or.inl (Or.inl rfl))
      (mem_chart_source ℂ _) hx₀_amb'
  rw [o₀.localIndex_eq_iff o₀ finrank_real_complex
    (handleSurfaceConj g : C(HandleSurface g, HandleSurface g)) rfl isOpen_univ (mem_univ x₀)
    (fun z _ hz ↦ (handleSurfaceConj g).injective hz), ho₀_x₀, ho₀_fx₀]
  exact hloc

end OrientationAndConj

end TopologicalSpace
