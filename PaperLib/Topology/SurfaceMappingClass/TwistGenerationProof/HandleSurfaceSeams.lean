module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceOrientation

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Seam Curves, Complement Homeomorphism, and Seam Collars on `HandleSurface g`

Sets up the `g` canonical seam curves `handleSeamCurve g i`, their positive/negative collar sides
`handleSeamPosSide g i` and `handleSeamNegSide g i`, the complement homeomorphism
`handleComplSeamsHomeomorph g` onto the open $2g$-holed sphere `handleComplDisks g`, and explicit
annular collars `handleSeamCollar g i`.

## Main declarations

- `TopologicalSpace.handleSeamCurve`, `TopologicalSpace.handleSeamPosSide`,
  `TopologicalSpace.handleSeamNegSide`
- `TopologicalSpace.handleComplDisksIncl`, `TopologicalSpace.handleComplSeamsHomeomorph`,
  `TopologicalSpace.isOpenEmbedding_handleComplDisksIncl`
- `TopologicalSpace.isConnected_compl_iUnion_handleSeamCurve`,
  `TopologicalSpace.isConnected_compl_handleSeamCurve`
- `TopologicalSpace.handleSeamCollar`, `TopologicalSpace.isAnnularCollar_handleSeamCollar`,
  `TopologicalSpace.handleSeamCollar_core`,
  `TopologicalSpace.disjoint_range_handleSeamCollar_handleSeamCurve`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section SeamsAndCollars

/-- The `i`-th canonical seam curve on `HandleSurface g`, equal to the image of `∂D_{2i}` (and
equivalently of `∂D_{2i+1}` and of the unit circle `‖w‖ = 1` under `(handleSeamChart g i).symm`). -/
def handleSeamCurve (g : ℕ) (i : Fin g) : Set (HandleSurface g) :=
  (handleSeamChart g i).symm '' Metric.sphere (0 : ℂ) 1

@[simp]
theorem handleSeamCurve_def (g : ℕ) (i : Fin g) :
    handleSeamCurve g i = (handleSeamChart g i).symm '' Metric.sphere (0 : ℂ) 1 := rfl

theorem mem_handleSeamCurve_iff {g : ℕ} {i : Fin g} {q : HandleSurface g} :
    q ∈ handleSeamCurve g i ↔
      ∃ u : Circle, q = handleQuot g ⟨seamLeftPt i.1 u, seamLeftPt_mem_handleDomain g i u⟩ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hnorm1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    have hwT : w ∈ seamChartTarget := ⟨by linarith, by linarith⟩
    let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hnorm1⟩
    refine ⟨u, ?_⟩
    rw [handleSeamChart_symm_apply g i hwT]
    apply congrArg (handleQuot g); apply Subtype.ext
    change seamInvToOnePoint i.1 w = seamLeftPt i.1 u
    rw [seamInvToOnePoint_def, ite_eq_left hnorm1.ge, seamLeftPt_def, seamLeftComplex_def]
    congr 1; push_cast; rfl
  · rintro ⟨u, rfl⟩
    have hwT : (u : ℂ) ∈ seamChartTarget :=
      ⟨by rw [Circle.norm_coe]; norm_num, by rw [Circle.norm_coe]; norm_num⟩
    refine ⟨(u : ℂ), u.2, ?_⟩
    rw [handleSeamChart_symm_apply g i hwT]
    apply congrArg (handleQuot g); apply Subtype.ext
    change seamInvToOnePoint i.1 (u : ℂ) = seamLeftPt i.1 u
    rw [seamInvToOnePoint_def, ite_eq_left (by rw [Circle.norm_coe]), seamLeftPt_def,
      seamLeftComplex_def]
    congr 1; push_cast; rfl

theorem handleSeamCurve_subset_source (g : ℕ) (i : Fin g) :
    handleSeamCurve g i ⊆ handleSeamSource g i := by
  rintro q ⟨w, hw, rfl⟩
  have hnorm1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
  exact (handleSeamChart g i).map_target ⟨by linarith, by linarith⟩

theorem pairwise_disjoint_handleSeamCurve (g : ℕ) :
    Pairwise (fun i j : Fin g ↦ Disjoint (handleSeamCurve g i) (handleSeamCurve g j)) :=
  fun _ _ hij ↦ (disjoint_handleSeamSource hij).mono
    (handleSeamCurve_subset_source g _) (handleSeamCurve_subset_source g _)

theorem isSimpleClosedCurve_handleSeamCurve (g : ℕ) (i : Fin g) :
    IsSimpleClosedCurve (handleSeamCurve g i) := by
  have hsub : Metric.sphere (0 : ℂ) 1 ⊆ seamChartTarget := fun w hw ↦ by
    have h1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    exact ⟨by linarith, by linarith⟩
  let e : Circle ≃ₜ handleSeamCurve g i :=
    { toFun := fun u ↦ ⟨(handleSeamChart g i).symm (u : ℂ), ⟨u.1, u.2, rfl⟩⟩
      invFun := fun q ↦ ⟨handleSeamChart g i q.1, by
        rcases q.2 with ⟨w, hw, hq⟩
        rw [← hq, (handleSeamChart g i).right_inv (hsub hw)]; exact hw⟩
      left_inv := fun u ↦ Subtype.ext ((handleSeamChart g i).right_inv (hsub u.2))
      right_inv := fun q ↦ Subtype.ext ((handleSeamChart g i).left_inv
        (handleSeamCurve_subset_source g i q.2))
      continuous_toFun := Continuous.subtype_mk
        ((handleSeamChart g i).continuousOn_invFun.comp_continuous continuous_subtype_val
          fun u ↦ hsub u.2) _
      continuous_invFun := Continuous.subtype_mk
        ((handleSeamChart g i).continuousOn_toFun.comp_continuous continuous_subtype_val
          fun q ↦ handleSeamCurve_subset_source g i q.2) fun q ↦ by
            rcases q.2 with ⟨w, hw, hq⟩
            change handleSeamChart g i q.1 ∈ Metric.sphere (0 : ℂ) 1
            rw [← hq, (handleSeamChart g i).right_inv (hsub hw)]; exact hw }
  exact ⟨e⟩

/-- The positive (`D_{2i}`) side `{ 1 < ‖w‖ < 2 }` of the `i`-th seam collar. -/
def handleSeamPosSide (g : ℕ) (i : Fin g) : Set (HandleSurface g) :=
  (handleSeamChart g i).symm '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2}

@[simp]
theorem handleSeamPosSide_def (g : ℕ) (i : Fin g) :
    handleSeamPosSide g i = (handleSeamChart g i).symm '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2} := rfl

/-- The negative (`D_{2i+1}`) side `{ 1 / 2 < ‖w‖ < 1 }` of the `i`-th seam collar. -/
def handleSeamNegSide (g : ℕ) (i : Fin g) : Set (HandleSurface g) :=
  (handleSeamChart g i).symm '' {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1}

@[simp]
theorem handleSeamNegSide_def (g : ℕ) (i : Fin g) :
    handleSeamNegSide g i =
      (handleSeamChart g i).symm '' {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1} := rfl

theorem isOpen_handleSeamPosSide (g : ℕ) (i : Fin g) : IsOpen (handleSeamPosSide g i) := by
  have hsub : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2} ⊆ seamChartTarget := fun w hw ↦ ⟨by linarith [hw.1], hw.2⟩
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [handleSeamPosSide, (handleSeamChart g i).symm_image_eq_source_inter_preimage hsub]
  exact (handleSeamChart g i).continuousOn_toFun.isOpen_inter_preimage
    (handleSeamChart g i).open_source hopen

theorem isOpen_handleSeamNegSide (g : ℕ) (i : Fin g) : IsOpen (handleSeamNegSide g i) := by
  have hsub : {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1} ⊆ seamChartTarget :=
    fun w hw ↦ ⟨hw.1, by linarith [hw.2]⟩
  have hopen : IsOpen {w : ℂ | (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [handleSeamNegSide, (handleSeamChart g i).symm_image_eq_source_inter_preimage hsub]
  exact (handleSeamChart g i).continuousOn_toFun.isOpen_inter_preimage
    (handleSeamChart g i).open_source hopen

/-- Exact preimage of `(⋃ i, handleSeamCurve g i)ᶜ` under `handleQuot g` is `handleComplDisks g`. -/
theorem preimage_compl_iUnion_handleSeamCurve (g : ℕ) :
    handleQuot g ⁻¹' (⋃ i : Fin g, handleSeamCurve g i)ᶜ =
      Subtype.val ⁻¹' handleComplDisks g := by
  ext ⟨x1, hx1⟩
  simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_handleSeamCurve_iff, not_exists]
  constructor
  · intro hnot
    induction x1 using OnePoint.rec with
    | infty => exact infty_mem_handleComplDisks g
    | coe z =>
      rw [coe_mem_handleComplDisks_iff]; intro k
      have hdom := (coe_mem_handleDomain_iff g z).mp hx1 k
      refine lt_of_le_of_ne hdom fun heq ↦ ?_
      have hnorm : ‖z - (4 * (k.1 : ℝ) : ℂ)‖ = 1 / 2 := heq.symm
      let i : Fin g := ⟨k.1 / 2, by omega⟩
      by_cases heven : k.1 % 2 = 0
      · have hk_eq : k.1 = 2 * i.1 := by dsimp only [i]; omega
        have h4 : (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ) = (4 * (k.1 : ℝ) : ℂ) := by
          rw [hk_eq]
        let u : Circle := ⟨2 * (z - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)),
          mem_sphere_zero_iff_norm.mpr <| by rw [norm_mul, h4, hnorm]; norm_num⟩
        exact hnot i u (congrArg (handleQuot g) (Subtype.ext (by
          change (z : OnePoint ℂ) = seamLeftPt i.1 u
          rw [seamLeftPt_def, seamLeftComplex_def]
          congr 1; dsimp only [u]; push_cast; ring)))
      · have hk_eq : k.1 = 2 * i.1 + 1 := by dsimp only [i]; omega
        have h4 : (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ) = (4 * (k.1 : ℝ) : ℂ) := by
          rw [hk_eq]
        let v : ℂ := -(2 * (z - (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ)))
        have hvn : ‖v‖ = 1 := by
          dsimp only [v]; rw [norm_neg, norm_mul, h4, hnorm]; norm_num
        let u : Circle := ⟨star v, mem_sphere_zero_iff_norm.mpr (by rw [norm_star, hvn])⟩
        have hz_eq : (z : OnePoint ℂ) = seamRightPt i.1 u := by
          change (z : OnePoint ℂ) = ((seamRightComplex i.1 u : ℂ) : OnePoint ℂ)
          rw [seamRightComplex_def]
          congr 1
          change z = (4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ) - 1 / 2 * star (star v)
          rw [star_star]; dsimp only [v]; ring
        exact hnot i u (Quotient.sound (Or.inr ⟨i, u, Or.inr ⟨hz_eq, rfl⟩⟩))
  · intro hxc i u hq
    have heq := handleGluingRel_eq_of_mem_handleComplDisks hxc (handleQuot_eq_iff.mp hq)
    have hL : x1 = seamLeftPt i.1 u := congrArg Subtype.val heq
    rw [hL, seamLeftPt_def, coe_mem_handleComplDisks_iff] at hxc
    have hlt := hxc ⟨2 * i.1, by omega⟩
    change (1 / 2 : ℝ) < ‖seamLeftComplex i.1 u - (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ at hlt
    rw [norm_seamLeft_sub] at hlt; norm_num at hlt

theorem isOpen_compl_iUnion_handleSeamCurve (g : ℕ) :
    IsOpen ((⋃ i : Fin g, handleSeamCurve g i)ᶜ) := by
  rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm, preimage_compl_iUnion_handleSeamCurve]
  exact (isOpen_handleComplDisks g).preimage continuous_subtype_val

/-- The open embedding `handleComplDisks g ↪ HandleSurface g` onto `(⋃ i, handleSeamCurve g i)ᶜ`. -/
def handleComplDisksIncl (g : ℕ) (x : handleComplDisks g) : HandleSurface g :=
  handleQuot g ⟨x.1, handleComplDisks_subset_handleDomain g x.2⟩

theorem handleComplDisksIncl_mem_compl (g : ℕ) (x : handleComplDisks g) :
    handleComplDisksIncl g x ∈ (⋃ i : Fin g, handleSeamCurve g i)ᶜ := by
  change (⟨x.1, handleComplDisks_subset_handleDomain g x.2⟩ : handleDomain g) ∈
    handleQuot g ⁻¹' (⋃ i : Fin g, handleSeamCurve g i)ᶜ
  rw [preimage_compl_iUnion_handleSeamCurve]; exact x.2

/-- Explicit homeomorphism between the complement of all `g` seam curves in `HandleSurface g` and
the open $2g$-holed sphere `handleComplDisks g = (⋃ k : Fin (2 * g), puncturedSphereDisk k.1)ᶜ`. -/
def handleComplSeamsHomeomorph (g : ℕ) :
    ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ) ≃ₜ ↥(handleComplDisks g) := by
  let toSurf : handleComplDisks g → ↥((⋃ i : Fin g, handleSeamCurve g i)ᶜ) :=
    fun x ↦ ⟨handleComplDisksIncl g x, handleComplDisksIncl_mem_compl g x⟩
  have hcont : Continuous toSurf :=
    Continuous.subtype_mk ((continuous_handleQuot g).comp
      (continuous_subtype_val.subtype_mk _)) _
  have hinj : Function.Injective toSurf := by
    rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ h
    have hq : handleQuot g ⟨x1, handleComplDisks_subset_handleDomain g hx1⟩ =
        handleQuot g ⟨x2, handleComplDisks_subset_handleDomain g hx2⟩ := congrArg Subtype.val h
    have hrel := handleGluingRel_eq_of_mem_handleComplDisks
      (x := ⟨x1, handleComplDisks_subset_handleDomain g hx1⟩) hx1 (handleQuot_eq_iff.mp hq)
    exact Subtype.ext (congrArg (Subtype.val : handleDomain g → OnePoint ℂ) hrel)
  have hsurj : Function.Surjective toSurf := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := handleQuot_surjective g q
    have hxc : x.1 ∈ handleComplDisks g := by
      have : x ∈ handleQuot g ⁻¹' (⋃ i : Fin g, handleSeamCurve g i)ᶜ := hq
      rwa [preimage_compl_iUnion_handleSeamCurve] at this
    exact ⟨⟨x.1, hxc⟩, Subtype.ext rfl⟩
  have hopen : IsOpenMap toSurf := by
    intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    obtain ⟨V, hVo, rfl⟩ := hU
    refine ⟨handleQuot g '' {x : handleDomain g | x.1 ∈ V ∩ handleComplDisks g}, ?_, ?_⟩
    · rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm]
      have hpre : handleQuot g ⁻¹'
          (handleQuot g '' {x : handleDomain g | x.1 ∈ V ∩ handleComplDisks g}) =
          Subtype.val ⁻¹' (V ∩ handleComplDisks g) := by
        ext x; simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨y, ⟨hyV, hyC⟩, hq⟩
          have heq := handleGluingRel_eq_of_mem_handleComplDisks hyC (handleQuot_eq_iff.mp hq)
          rw [← congrArg Subtype.val heq]; exact ⟨hyV, hyC⟩
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [hpre]
      exact (hVo.inter (isOpen_handleComplDisks g)).preimage continuous_subtype_val
    · ext ⟨q, hq⟩
      simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨y, ⟨hyV, hyC⟩, hqy⟩
        exact ⟨⟨y.1, hyC⟩, hyV, Subtype.ext hqy⟩
      · rintro ⟨⟨x1, hxC⟩, hxV, hqx⟩
        exact ⟨⟨x1, handleComplDisks_subset_handleDomain g hxC⟩, ⟨hxV, hxC⟩,
          congrArg Subtype.val hqx⟩
  exact ((Equiv.ofBijective toSurf ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isInducing).symm

theorem isOpenEmbedding_handleComplDisksIncl (g : ℕ) :
    IsOpenEmbedding (handleComplDisksIncl g) := by
  have hcomp : handleComplDisksIncl g =
      Subtype.val ∘ (handleComplSeamsHomeomorph g).symm := by
    ext x
    have h1 : (handleComplSeamsHomeomorph g) ⟨handleComplDisksIncl g x,
        handleComplDisksIncl_mem_compl g x⟩ = x := by
      dsimp only [handleComplSeamsHomeomorph, Homeomorph.symm_symm]
      exact Equiv.symm_apply_apply _ x
    have h2 := congrArg (fun y ↦ ((handleComplSeamsHomeomorph g).symm y : HandleSurface g)) h1
    rw [(handleComplSeamsHomeomorph g).symm_apply_apply] at h2
    exact h2
  rw [hcomp]
  exact (isOpen_compl_iUnion_handleSeamCurve g).isOpenEmbedding_subtypeVal.comp
    (handleComplSeamsHomeomorph g).symm.isOpenEmbedding

theorem isConnected_compl_iUnion_handleSeamCurve (g : ℕ) :
    IsConnected ((⋃ i : Fin g, handleSeamCurve g i)ᶜ) := by
  have hpc : IsPathConnected (handleComplDisks g) := isPathConnected_handleComplDisks g
  have hconn_dom : IsConnected (Set.univ : Set (handleComplDisks g)) := by
    have := hpc.isConnected
    exact ⟨⟨⟨_, this.nonempty.some_mem⟩, trivial⟩,
      (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Set.univ)).mp
        (by simpa [Subtype.range_coe] using this.isPreconnected)⟩
  have himg : Subtype.val '' ((handleComplSeamsHomeomorph g).symm ''
      (Set.univ : Set (handleComplDisks g))) = (⋃ i : Fin g, handleSeamCurve g i)ᶜ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr (handleComplSeamsHomeomorph g).symm.surjective,
      Set.image_univ, Subtype.range_coe]
  rw [← himg]
  exact (hconn_dom.image _ (handleComplSeamsHomeomorph g).symm.continuous.continuousOn).image
    _ continuous_subtype_val.continuousOn

theorem isConnected_compl_handleSeamCurve (g : ℕ) (i : Fin g) :
    IsConnected ((handleSeamCurve g i)ᶜ) := by
  have hconn := isConnected_compl_iUnion_handleSeamCurve g
  have hsub : (⋃ j : Fin g, handleSeamCurve g j)ᶜ ⊆ (handleSeamCurve g i)ᶜ :=
    compl_subset_compl.mpr (subset_iUnion _ i)
  have hcl : (handleSeamCurve g i)ᶜ ⊆ closure ((⋃ j : Fin g, handleSeamCurve g j)ᶜ) := by
    intro q hq
    by_cases hmem : q ∈ (⋃ j : Fin g, handleSeamCurve g j)ᶜ
    · exact subset_closure hmem
    · rw [mem_compl_iff, not_not, mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      obtain ⟨u, rfl⟩ := mem_handleSeamCurve_iff.mp hj
      rw [mem_closure_iff_nhds]; intro U hU
      have huT : (u : ℂ) ∈ seamChartTarget :=
        ⟨by rw [Circle.norm_coe]; norm_num, by rw [Circle.norm_coe]; norm_num⟩
      have htarget : (handleSeamChart g j).symm (u : ℂ) =
          handleQuot g ⟨seamLeftPt j.1 u, seamLeftPt_mem_handleDomain g j u⟩ := by
        rw [handleSeamChart_symm_apply g j huT]
        apply congrArg (handleQuot g); apply Subtype.ext
        change seamInvToOnePoint j.1 (u : ℂ) = seamLeftPt j.1 u
        rw [seamInvToOnePoint_def, ite_eq_left (by rw [Circle.norm_coe]), seamLeftPt_def,
          seamLeftComplex_def]
        congr 1; push_cast; rfl
      have hcont_at : ContinuousAt (handleSeamChart g j).symm (u : ℂ) :=
        (handleSeamChart g j).continuousOn_invFun.continuousAt (isOpen_seamChartTarget.mem_nhds huT)
      have hlim_w : Tendsto (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * (u : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 (u : ℂ)) := by
        have h1 : Tendsto (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * (u : ℂ)) (𝓝 (0 : ℝ))
            (𝓝 (((1 + 0 : ℝ) : ℂ) * (u : ℂ))) :=
          ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
            continuous_const).continuousAt.tendsto
        rw [add_zero, Complex.ofReal_one, one_mul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hpre_U : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (handleSeamChart g j).symm (((1 + t : ℝ) : ℂ) * (u : ℂ)) ∈ U ∧ t < 1 :=
        ((hcont_at.tendsto.comp hlim_w).eventually (htarget.symm ▸ hU)).and
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      obtain ⟨t, ⟨htU, ht1⟩, ht0⟩ := (hpre_U.and self_mem_nhdsWithin).exists
      have hgt1 : (1 : ℝ) < ‖((1 + t : ℝ) : ℂ) * (u : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe,
          mul_one]; linarith
      have hlt2 : ‖((1 + t : ℝ) : ℂ) * (u : ℂ)‖ < 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe,
          mul_one]; linarith
      have hwT : ((1 + t : ℝ) : ℂ) * (u : ℂ) ∈ seamChartTarget := ⟨by linarith, hlt2⟩
      refine ⟨(handleSeamChart g j).symm (((1 + t : ℝ) : ℂ) * (u : ℂ)), htU, ?_⟩
      change (handleSeamChart g j).symm _ ∈ (⋃ l : Fin g, handleSeamCurve g l)ᶜ
      rw [handleSeamChart_symm_apply g j hwT]
      change (⟨_, _⟩ : handleDomain g) ∈ handleQuot g ⁻¹' (⋃ l : Fin g, handleSeamCurve g l)ᶜ
      rw [preimage_compl_iUnion_handleSeamCurve]
      simp only [seamInvToOnePoint_def, hgt1.le, ↓reduceIte, mem_preimage,
        coe_mem_handleComplDisks_iff]
      intro k
      have hcast : (4 * ((2 * (j.1 : ℝ) : ℝ) : ℂ) + (1 / 2 : ℂ) * (((1 + t : ℝ) : ℂ) * (u : ℂ))) =
          (4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (((1 + t : ℝ) : ℂ) * (u : ℂ))) := by
        push_cast; rfl
      have hrad : ‖(4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (((1 + t : ℝ) : ℂ) * (u : ℂ))) -
          (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ =
          (1 / 2) * ‖((1 + t : ℝ) : ℂ) * (u : ℂ)‖ := by
        rw [add_sub_cancel_left, norm_mul]; norm_num
      change 1 / 2 < ‖(4 * ((2 * (j.1 : ℝ) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (((1 + t : ℝ) : ℂ) * (u : ℂ))) - (4 * (k.1 : ℝ) : ℂ)‖
      rw [hcast]
      by_cases hk : k.1 = 2 * j.1
      · rw [hk, hrad]; linarith
      · have hlt : ‖(4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (((1 + t : ℝ) : ℂ) * (u : ℂ))) -
            (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ < 1 := by rw [hrad]; linarith
        linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hk) hlt]
  exact ⟨hconn.nonempty.mono hsub, hconn.isPreconnected.subset_closure hsub hcl⟩

/-- Explicit annular collar `CompactAnnulus → HandleSurface g` centered on `handleSeamCurve g i`,
given in the seam chart by `(θ, s) ↦ (3 / 4 + s / 2) * exp(2πi θ)`. -/
def handleSeamCollar (g : ℕ) (i : Fin g) : C(CompactAnnulus, HandleSurface g) where
  toFun p := (handleSeamChart g i).symm
    (((3 / 4 + (p.2 : ℝ) / 2 : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ))
  continuous_toFun := by
    refine (handleSeamChart g i).continuousOn_invFun.comp_continuous ?_ fun p ↦ ?_
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2))).mul
        (continuous_subtype_val.comp
          ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_fst))
    · have hnorm : ‖((3 / 4 + (p.2 : ℝ) / 2 : ℝ) : ℂ) *
          (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)‖ = 3 / 4 + (p.2 : ℝ) / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [p.2.2.1]),
          Circle.norm_coe, mul_one]
      exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩

theorem isAnnularCollar_handleSeamCollar (g : ℕ) (i : Fin g) :
    IsAnnularCollar (∅ : Set (HandleSurface g)) (handleSeamCollar g i) := by
  let ψ : CompactAnnulus → ℂ := fun p ↦
    ((3 / 4 + (p.2 : ℝ) / 2 : ℝ) : ℂ) * (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)
  have hnorm_ψ (p : CompactAnnulus) : ‖ψ p‖ = 3 / 4 + (p.2 : ℝ) / 2 := by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [p.2.2.1]),
      Circle.norm_coe, mul_one]
  have hψ_mem (p : CompactAnnulus) : ψ p ∈ seamChartTarget := by
    rw [seamChartTarget_def, mem_ofPred_eq, hnorm_ψ]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have hn := congrArg norm hpq; rw [hnorm_ψ, hnorm_ψ] at hn
    have hs : p.2 = q.2 := Subtype.ext (by linarith)
    have hc : (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ) =
        (AddCircle.homeomorphCircle one_ne_zero q.1 : ℂ) := by
      have h1 := hpq; dsimp only [ψ] at h1; rw [hs] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [q.2.2.1])) h1
    exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext hc)) hs
  refine IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · intro p q hpq
    have h1 := congrArg (handleSeamChart g i) hpq
    change handleSeamChart g i ((handleSeamChart g i).symm (ψ p)) =
      handleSeamChart g i ((handleSeamChart g i).symm (ψ q)) at h1
    rw [(handleSeamChart g i).right_inv (hψ_mem p),
      (handleSeamChart g i).right_inv (hψ_mem q)] at h1
    exact hψ_inj h1
  · have himg : handleSeamCollar g i '' annulusInterior =
        (handleSeamChart g i).symm '' {w : ℂ | (3 / 4 : ℝ) < ‖w‖ ∧ ‖w‖ < 5 / 4} := by
      change ((handleSeamChart g i).symm ∘ ψ) '' annulusInterior = _
      rw [Set.image_comp]; congr 1
      ext w; simp only [mem_image, mem_annulusInterior_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨h0, h1⟩, rfl⟩; rw [hnorm_ψ]; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h3, h5⟩
        have hpos : 0 < ‖w‖ := by linarith
        let u : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
        refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm u,
          ⟨2 * (‖w‖ - 3 / 4), by linarith, by linarith⟩), ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [ψ]; rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
        change ((3 / 4 + (2 * (‖w‖ - 3 / 4)) / 2 : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
        rw [show 3 / 4 + (2 * (‖w‖ - 3 / 4)) / 2 = ‖w‖ by ring,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    rw [himg, (handleSeamChart g i).symm_image_eq_source_inter_preimage
      (fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
    exact (handleSeamChart g i).continuousOn_toFun.isOpen_inter_preimage
      (handleSeamChart g i).open_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))

theorem handleSeamCollar_core (g : ℕ) (i : Fin g) :
    handleSeamCollar g i '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      handleSeamCurve g i := by
  ext q
  simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and, handleSeamCurve]
  constructor
  · rintro ⟨⟨θ, s⟩, hs, rfl⟩
    have hs' : (s : ℝ) = 1 / 2 := congrArg Subtype.val hs
    refine ⟨(AddCircle.homeomorphCircle one_ne_zero θ : ℂ),
      (AddCircle.homeomorphCircle one_ne_zero θ).2, ?_⟩
    change (handleSeamChart g i).symm _ = (handleSeamChart g i).symm _
    congr 1; rw [hs']
    norm_num
  · rintro ⟨w, hw, rfl⟩
    let u : Circle := ⟨w, hw⟩
    refine ⟨((AddCircle.homeomorphCircle one_ne_zero).symm u, ⟨1 / 2, by norm_num, by norm_num⟩),
      rfl, ?_⟩
    change (handleSeamChart g i).symm _ = (handleSeamChart g i).symm w
    rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    change (handleSeamChart g i).symm (((3 / 4 + (1 / 2 : ℝ) / 2 : ℝ) : ℂ) * w) =
      (handleSeamChart g i).symm w
    norm_num

theorem range_handleSeamCollar_subset_source (g : ℕ) (i : Fin g) :
    Set.range (handleSeamCollar g i) ⊆ handleSeamSource g i := by
  rintro _ ⟨p, rfl⟩
  refine (handleSeamChart g i).map_target ?_
  have hnorm : ‖((3 / 4 + (p.2 : ℝ) / 2 : ℝ) : ℂ) *
      (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)‖ = 3 / 4 + (p.2 : ℝ) / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [p.2.2.1]),
      Circle.norm_coe, mul_one]
  exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩

theorem disjoint_range_handleSeamCollar_handleSeamCurve (g : ℕ) {i j : Fin g} (hij : i ≠ j) :
    Disjoint (Set.range (handleSeamCollar g i)) (handleSeamCurve g j) :=
  (disjoint_handleSeamSource hij).mono (range_handleSeamCollar_subset_source g i)
    (handleSeamCurve_subset_source g j)

end SeamsAndCollars

end TopologicalSpace
