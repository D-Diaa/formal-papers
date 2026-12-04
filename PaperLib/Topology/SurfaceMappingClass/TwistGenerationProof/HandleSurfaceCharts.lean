module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceBase
public import Mathlib.Geometry.Manifold.ChartedSpace

import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Ambient and Infinity Charts on `HandleSurface g`

Constructs the ambient finite chart `handleAmbientChart g` and the chart at infinity
`handleInftyChart g` on `TopologicalSpace.HandleSurface g`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section Atlas

/-- Radius bound `4 * (2 * g) + 2` for the chart at `∞`, keeping `handleInftyChart` strictly
disjoint from all seam charts. -/
def handleInftyRadius (g : ℕ) : ℝ := 4 * (2 * g : ℝ) + 2

theorem handleInftyRadius_pos (g : ℕ) : 0 < handleInftyRadius g := by
  unfold handleInftyRadius; positivity

theorem one_lt_norm_sub_of_inftyRadius {g : ℕ} {z : ℂ} (hz : handleInftyRadius g < ‖z‖)
    (k : Fin (2 * g)) : (1 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖ := by
  have hk : (k.1 : ℝ) ≤ (2 * g : ℝ) := by exact_mod_cast k.2.le
  have hck : ‖(4 * (k.1 : ℝ) : ℂ)‖ = 4 * (k.1 : ℝ) := by
    rw [show (4 * (k.1 : ℝ) : ℂ) = ((4 * (k.1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri := norm_sub_norm_le z (4 * (k.1 : ℝ) : ℂ)
  rw [hck] at htri; unfold handleInftyRadius at hz; linarith

/-- Open set of `ℂ` forming the target of `handleAmbientChart g`. -/
def handleAmbientTarget (g : ℕ) : Set ℂ :=
  {z : ℂ | ∀ k : Fin (2 * g), (1 / 2 : ℝ) < ‖z - (4 * (k.1 : ℝ) : ℂ)‖}

theorem isOpen_handleAmbientTarget (g : ℕ) : IsOpen (handleAmbientTarget g) := by
  have heq : handleAmbientTarget g = OnePoint.some ⁻¹' handleComplDisks g := by
    ext z; exact (coe_mem_handleComplDisks_iff g z).symm
  rw [heq]
  exact (isOpen_handleComplDisks g).preimage OnePoint.continuous_coe

/-- Canonical map `ℂ → HandleSurface g` sending `z ∈ handleAmbientTarget g` to `handleQuot g z`
and points outside to `∞`. -/
def ambientInvFun (g : ℕ) (z : ℂ) : HandleSurface g := by
  classical
  exact if hz : z ∈ handleAmbientTarget g then
    handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
      ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩
  else handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩

theorem ambientInvFun_eq {g : ℕ} {z : ℂ} (hz : z ∈ handleAmbientTarget g) :
    ambientInvFun g z = handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
      ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩ := by
  classical exact dite_eq_left hz

/-- Open set of `HandleSurface g` forming the source of `handleAmbientChart g`. -/
def handleAmbientSource (g : ℕ) : Set (HandleSurface g) :=
  ambientInvFun g '' handleAmbientTarget g

theorem mem_handleAmbientSource_iff {g : ℕ} {q : HandleSurface g} :
    q ∈ handleAmbientSource g ↔
      ∃ (z : ℂ) (hz : z ∈ handleAmbientTarget g),
        q = handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
          ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩ := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, ambientInvFun_eq hz⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, ambientInvFun_eq hz⟩

theorem isOpen_handleAmbientSource (g : ℕ) : IsOpen (handleAmbientSource g) := by
  rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm]
  have hpre : handleQuot g ⁻¹' handleAmbientSource g =
      Subtype.val ⁻¹' (handleComplDisks g ∩ {OnePoint.infty}ᶜ) := by
    ext ⟨x1, hx1⟩
    simp only [mem_preimage, mem_handleAmbientSource_iff, mem_inter_iff, mem_compl_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, hq⟩
      have hxc : (z : OnePoint ℂ) ∈ handleComplDisks g := (coe_mem_handleComplDisks_iff g z).mpr hz
      have heq := handleGluingRel_eq_of_mem_handleComplDisks hxc
        ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hq))
      rw [show x1 = (z : OnePoint ℂ) from congrArg Subtype.val heq.symm]
      exact ⟨hxc, OnePoint.coe_ne_infty z⟩
    · rintro ⟨hxc, hne⟩
      induction x1 using OnePoint.rec with
      | infty => exact absurd rfl hne
      | coe z => exact ⟨z, (coe_mem_handleComplDisks_iff g z).mp hxc, rfl⟩
  rw [hpre]
  exact ((isOpen_handleComplDisks g).inter isClosed_singleton.isOpen_compl).preimage
    continuous_subtype_val

/-- The ambient finite chart `handleAmbientChart g : OpenPartialHomeomorph (HandleSurface g) ℂ`
on the finite open $2g$-holed sphere. -/
def handleAmbientChart (g : ℕ) : OpenPartialHomeomorph (HandleSurface g) ℂ where
  toFun q := by
    classical
    exact if hq : q ∈ handleAmbientSource g then (mem_handleAmbientSource_iff.mp hq).choose else 0
  invFun := ambientInvFun g
  source := handleAmbientSource g
  target := handleAmbientTarget g
  map_source' q hq := by
    simp only [hq, ↓reduceDIte]; exact (mem_handleAmbientSource_iff.mp hq).choose_spec.choose
  map_target' z hz := ⟨z, hz, rfl⟩
  left_inv' q hq := by
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleAmbientSource_iff.mp hq).choose_spec
    rw [ambientInvFun_eq hspec.choose]
    exact hspec.choose_spec.symm
  right_inv' z hz := by
    have hq : ambientInvFun g z ∈ handleAmbientSource g := ⟨z, hz, rfl⟩
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleAmbientSource_iff.mp hq).choose_spec
    set w := (mem_handleAmbientSource_iff.mp hq).choose
    have hEq : handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
        ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩ =
        handleQuot g ⟨(w : OnePoint ℂ), handleComplDisks_subset_handleDomain g
          ((coe_mem_handleComplDisks_iff g w).mpr hspec.choose)⟩ :=
      (ambientInvFun_eq hz).symm.trans hspec.choose_spec
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z).mpr hz) (handleQuot_eq_iff.mp hEq)
    exact OnePoint.coe_eq_coe.mp (congrArg Subtype.val heq.symm)
  open_source := isOpen_handleAmbientSource g
  open_target := isOpen_handleAmbientTarget g
  continuousOn_toFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    let pre : Set (handleDomain g) := handleQuot g ⁻¹' handleAmbientSource g
    have hquot_res : IsQuotientMap
        (fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleAmbientSource g)) :=
      (isQuotientMap_handleQuot g).restrictPreimage_isOpen (isOpen_handleAmbientSource g)
    have hfun : ((handleAmbientSource g).domRestrict (fun q ↦ if hq : q ∈ handleAmbientSource g then
          (mem_handleAmbientSource_iff.mp hq).choose else 0) ∘
        fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleAmbientSource g)) =
        fun x : pre ↦ OnePoint.elim x.1.1 (0 : ℂ) id := by
      ext ⟨x, hx⟩
      change (if hq : handleQuot g x ∈ handleAmbientSource g then
          (mem_handleAmbientSource_iff.mp hq).choose else 0) = OnePoint.elim x.1 (0 : ℂ) id
      rw [dite_eq_left (show handleQuot g x ∈ handleAmbientSource g from hx)]
      have hspec := (mem_handleAmbientSource_iff.mp hx).choose_spec
      set w := (mem_handleAmbientSource_iff.mp hx).choose
      have heq := handleGluingRel_eq_of_mem_handleComplDisks
        ((coe_mem_handleComplDisks_iff g w).mpr hspec.choose)
        ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hspec.choose_spec))
      rw [show x.1 = (w : OnePoint ℂ) from congrArg Subtype.val heq.symm]; rfl
    rw [hquot_res.continuous_iff, hfun, continuous_iff_continuousAt]
    rintro ⟨⟨x1, hx1⟩, hx⟩
    obtain ⟨z, hz, hqz⟩ := mem_handleAmbientSource_iff.mp hx
    have heq := handleGluingRel_eq_of_mem_handleComplDisks
      ((coe_mem_handleComplDisks_iff g z).mpr hz)
      ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hqz))
    have hx1_eq : x1 = (z : OnePoint ℂ) := congrArg Subtype.val heq.symm
    have hcont_at : ContinuousAt (OnePoint.elim · (0 : ℂ) id) (z : OnePoint ℂ) :=
      (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)).mp continuous_id.continuousAt
    rw [← hx1_eq] at hcont_at
    exact ContinuousAt.comp (g := fun p : OnePoint ℂ ↦ OnePoint.elim p (0 : ℂ) id)
      (f := fun y : pre ↦ y.1.1) hcont_at
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (handleAmbientTarget g).domRestrict (ambientInvFun g) =
      fun z : handleAmbientTarget g ↦
        handleQuot g ⟨(z.1 : OnePoint ℂ), handleComplDisks_subset_handleDomain g
          ((coe_mem_handleComplDisks_iff g z.1).mpr z.2)⟩ := by
      ext z; exact ambientInvFun_eq z.2
    rw [hfun]
    exact (continuous_handleQuot g).comp
      ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _)

@[simp]
theorem handleAmbientChart_apply_coe (g : ℕ) {z : ℂ} (hz : z ∈ handleAmbientTarget g) :
    handleAmbientChart g (handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g
      ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩) = z := by
  have h := (handleAmbientChart g).right_inv (show z ∈ (handleAmbientChart g).target from hz)
  change handleAmbientChart g (ambientInvFun g z) = z at h
  rwa [ambientInvFun_eq hz] at h

@[simp]
theorem handleAmbientChart_symm_apply (g : ℕ) {z : ℂ} (hz : z ∈ handleAmbientTarget g) :
    (handleAmbientChart g).symm z = handleQuot g ⟨(z : OnePoint ℂ),
      handleComplDisks_subset_handleDomain g ((coe_mem_handleComplDisks_iff g z).mpr hz)⟩ :=
  ambientInvFun_eq hz

/-- Point inversion map `w ↦ w⁻¹` from `ball 0 (1 / handleInftyRadius g)` into `OnePoint ℂ`. -/
def inftyInvToOnePoint (w : ℂ) : OnePoint ℂ :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)

theorem inftyInvToOnePoint_def (w : ℂ) :
    inftyInvToOnePoint w = if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ) := rfl

theorem inftyInvToOnePoint_mem_handleComplDisks (g : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g)) :
    inftyInvToOnePoint w ∈ handleComplDisks g := by
  unfold inftyInvToOnePoint
  split_ifs with h0
  · exact infty_mem_handleComplDisks g
  · rw [coe_mem_handleComplDisks_iff]; intro k
    have hR := handleInftyRadius_pos g
    have hwn : ‖w‖ < 1 / handleInftyRadius g := by simpa [Metric.mem_ball] using hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have hinv : handleInftyRadius g < ‖w⁻¹‖ := by
      rw [norm_inv, one_div] at *; exact lt_inv_of_lt_inv₀ hwpos hwn
    linarith [one_lt_norm_sub_of_inftyRadius hinv k]

private lemma continuousOn_inftyInvToOnePoint (g : ℕ) :
    ContinuousOn inftyInvToOnePoint (Metric.ball (0 : ℂ) (1 / handleInftyRadius g)) := by
  intro w₀ _
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : w₀ = 0
  · subst h0
    rw [ContinuousAt, show inftyInvToOnePoint 0 = OnePoint.infty by simp [inftyInvToOnePoint],
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hKcomp⟩
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
    let M : ℝ := max R 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < 1 / (M + 1) by positivity)] with w hw
    by_cases hweq : w = 0
    · simp [inftyInvToOnePoint, hweq]
    · simp only [inftyInvToOnePoint, hweq, ↓reduceIte, mem_union, mem_image, mem_compl_iff,
        OnePoint.coe_eq_coe, exists_eq_right]
      left; intro hmem
      have hle := mem_closedBall_zero_iff.mp (hR hmem)
      rw [norm_inv] at hle
      have hwn : ‖w‖ < 1 / (M + 1) := by simpa [Metric.mem_ball] using hw
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hweq
      have hgt : M + 1 < ‖w‖⁻¹ := by
        rw [one_div] at hwn; exact lt_inv_of_lt_inv₀ hwpos hwn
      linarith [le_max_left R 1]
  · refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h0)).congr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds h0) fun w hw ↦ ?_)
    have hw' : w ≠ 0 := hw
    simp [inftyInvToOnePoint, hw']

/-- Canonical map `ℂ → HandleSurface g` sending `w ∈ ball 0 (1 / handleInftyRadius g)` to
`handleQuot g (inftyInvToOnePoint w)` and points outside to `∞`. -/
def inftyInvFun (g : ℕ) (w : ℂ) : HandleSurface g := by
  classical
  exact if hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) then
    handleQuot g ⟨inftyInvToOnePoint w,
      handleComplDisks_subset_handleDomain g (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩
  else handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩

theorem inftyInvFun_eq {g : ℕ} {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g)) :
    inftyInvFun g w = handleQuot g ⟨inftyInvToOnePoint w,
      handleComplDisks_subset_handleDomain g (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ := by
  classical exact dite_eq_left hw

/-- Open set of `HandleSurface g` forming the source of `handleInftyChart g`. -/
def handleInftySource (g : ℕ) : Set (HandleSurface g) :=
  inftyInvFun g '' Metric.ball (0 : ℂ) (1 / handleInftyRadius g)

theorem mem_handleInftySource_iff {g : ℕ} {q : HandleSurface g} :
    q ∈ handleInftySource g ↔
      ∃ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g)),
        q = handleQuot g ⟨inftyInvToOnePoint w,
          handleComplDisks_subset_handleDomain g
            (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, inftyInvFun_eq hw⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, inftyInvFun_eq hw⟩

theorem isOpen_handleInftySource (g : ℕ) : IsOpen (handleInftySource g) := by
  rw [(isQuotientMap_handleQuot g).isOpen_preimage.symm]
  have hpre : handleQuot g ⁻¹' handleInftySource g =
      Subtype.val ⁻¹' (OnePoint.some '' (Metric.closedBall (0 : ℂ) (handleInftyRadius g))ᶜ ∪
        {OnePoint.infty}) := by
    ext ⟨x1, hx1⟩
    simp only [mem_preimage, mem_handleInftySource_iff, mem_union, mem_image, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, not_le, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, hq⟩
      have heq := handleGluingRel_eq_of_mem_handleComplDisks
        (inftyInvToOnePoint_mem_handleComplDisks g hw)
        ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hq))
      rw [show x1 = inftyInvToOnePoint w from congrArg Subtype.val heq.symm]
      unfold inftyInvToOnePoint
      split_ifs with h0
      · exact Or.inr rfl
      · left; refine ⟨w⁻¹, ?_, rfl⟩
        have hR := handleInftyRadius_pos g
        have hwn : ‖w‖ < 1 / handleInftyRadius g := by simpa [Metric.mem_ball] using hw
        rw [norm_inv]; rw [one_div] at hwn
        exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr h0) hwn
    · rintro (⟨z, hz, hxz⟩ | hinf)
      · have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans (handleInftyRadius_pos g) hz)
        refine ⟨z⁻¹, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_inv, one_div]
          exact inv_strictAnti₀ (handleInftyRadius_pos g) hz
        · apply congrArg (handleQuot g); apply Subtype.ext
          change x1 = inftyInvToOnePoint z⁻¹
          rw [← hxz]; simp [inftyInvToOnePoint, hzne]
      · refine ⟨0, Metric.mem_ball_self (by positivity [handleInftyRadius_pos g]), ?_⟩
        apply congrArg (handleQuot g); apply Subtype.ext
        change x1 = inftyInvToOnePoint 0
        rw [hinf]; simp [inftyInvToOnePoint]
  rw [hpre]
  have hopen_onept : IsOpen (OnePoint.some '' (Metric.closedBall (0 : ℂ) (handleInftyRadius g))ᶜ ∪
      {OnePoint.infty} : Set (OnePoint ℂ)) := by
    rw [OnePoint.isOpen_iff_of_mem (Or.inr rfl)]
    have hpre_coe : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹'
        (OnePoint.some '' (Metric.closedBall (0 : ℂ) (handleInftyRadius g))ᶜ ∪ {OnePoint.infty}) =
        (Metric.closedBall (0 : ℂ) (handleInftyRadius g))ᶜ := by
      ext z; simp [OnePoint.coe_ne_infty]
    rw [hpre_coe, compl_compl]
    exact ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  exact hopen_onept.preimage continuous_subtype_val

/-- The chart at `∞`: `handleInftyChart g : OpenPartialHomeomorph (HandleSurface g) ℂ` mapping
`∞ ↦ 0` and `(z : OnePoint ℂ) ↦ z⁻¹` on `‖z‖ > handleInftyRadius g`. -/
def handleInftyChart (g : ℕ) : OpenPartialHomeomorph (HandleSurface g) ℂ where
  toFun q := by
    classical
    exact if hq : q ∈ handleInftySource g then (mem_handleInftySource_iff.mp hq).choose else 0
  invFun := inftyInvFun g
  source := handleInftySource g
  target := Metric.ball (0 : ℂ) (1 / handleInftyRadius g)
  map_source' q hq := by
    simp only [hq, ↓reduceDIte]; exact (mem_handleInftySource_iff.mp hq).choose_spec.choose
  map_target' w hw := ⟨w, hw, rfl⟩
  left_inv' q hq := by
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleInftySource_iff.mp hq).choose_spec
    rw [inftyInvFun_eq hspec.choose]
    exact hspec.choose_spec.symm
  right_inv' w hw := by
    have hq : inftyInvFun g w ∈ handleInftySource g := ⟨w, hw, rfl⟩
    simp only [hq, ↓reduceDIte]
    have hspec := (mem_handleInftySource_iff.mp hq).choose_spec
    set w' := (mem_handleInftySource_iff.mp hq).choose
    have hEq : handleQuot g ⟨inftyInvToOnePoint w,
        handleComplDisks_subset_handleDomain g (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ =
        handleQuot g ⟨inftyInvToOnePoint w',
          handleComplDisks_subset_handleDomain g
            (inftyInvToOnePoint_mem_handleComplDisks g hspec.choose)⟩ :=
      (inftyInvFun_eq hw).symm.trans hspec.choose_spec
    have hin : inftyInvToOnePoint w = inftyInvToOnePoint w' := congrArg Subtype.val
      (handleGluingRel_eq_of_mem_handleComplDisks
        (inftyInvToOnePoint_mem_handleComplDisks g hw) (handleQuot_eq_iff.mp hEq))
    unfold inftyInvToOnePoint at hin
    split_ifs at hin with h1 h2 h2
    · rw [h1, h2]
    · exact absurd hin.symm (OnePoint.coe_ne_infty _)
    · exact absurd hin (OnePoint.coe_ne_infty _)
    · exact inv_injective (OnePoint.coe_eq_coe.mp hin).symm
  open_source := isOpen_handleInftySource g
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    let pre : Set (handleDomain g) := handleQuot g ⁻¹' handleInftySource g
    have hquot_res : IsQuotientMap
        (fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleInftySource g)) :=
      (isQuotientMap_handleQuot g).restrictPreimage_isOpen (isOpen_handleInftySource g)
    have hfun : ((handleInftySource g).domRestrict (fun q ↦ if hq : q ∈ handleInftySource g then
          (mem_handleInftySource_iff.mp hq).choose else 0) ∘
        fun x : pre ↦ (⟨handleQuot g x.1, x.2⟩ : handleInftySource g)) =
        fun x : pre ↦ OnePoint.elim x.1.1 (0 : ℂ) Inv.inv := by
      ext ⟨x, hx⟩
      change (if hq : handleQuot g x ∈ handleInftySource g then
          (mem_handleInftySource_iff.mp hq).choose else 0) = OnePoint.elim x.1 (0 : ℂ) Inv.inv
      rw [dite_eq_left (show handleQuot g x ∈ handleInftySource g from hx)]
      have hspec := (mem_handleInftySource_iff.mp hx).choose_spec
      set w := (mem_handleInftySource_iff.mp hx).choose
      have heq := handleGluingRel_eq_of_mem_handleComplDisks
        (inftyInvToOnePoint_mem_handleComplDisks g hspec.choose)
        ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hspec.choose_spec))
      rw [show x.1 = inftyInvToOnePoint w from congrArg Subtype.val heq.symm]
      unfold inftyInvToOnePoint
      split_ifs with h0
      · simp [h0]
      · simp
    rw [hquot_res.continuous_iff, hfun, continuous_iff_continuousAt]
    rintro ⟨⟨x1, _⟩, hx⟩
    have hcont_at : ContinuousAt (fun p : OnePoint ℂ ↦ OnePoint.elim p (0 : ℂ) Inv.inv) x1 := by
      induction x1 using OnePoint.rec with
      | infty =>
        rw [ContinuousAt, OnePoint.elim_infty, Metric.tendsto_nhds]; intro ε hε
        filter_upwards [OnePoint.hasBasis_nhds_infty.mem_of_mem
          (i := Metric.closedBall (0 : ℂ) (1 / ε)) ⟨isClosed_closedBall, isCompact_closedBall _ _⟩]
          with p hp
        induction p using OnePoint.rec with
        | infty => simp [hε]
        | coe z =>
          rcases hp with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_eq_coe.mp heq] at hz'
            have hlt : 1 / ε < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
            rw [OnePoint.elim_some, dist_zero_right, norm_inv]
            rw [one_div] at hlt
            simpa using lt_inv_of_lt_inv₀ (inv_pos.mpr hε) (by simpa [inv_inv] using hlt)
          · exact absurd hinf (OnePoint.coe_ne_infty z)
      | coe z =>
        have hzne : z ≠ 0 := by
          obtain ⟨w, hw, hq⟩ := mem_handleInftySource_iff.mp hx
          have hxz : (z : OnePoint ℂ) = inftyInvToOnePoint w := congrArg Subtype.val
            (handleGluingRel_eq_of_mem_handleComplDisks
              (inftyInvToOnePoint_mem_handleComplDisks g hw)
              ((handleGluingSetoid g).symm (handleQuot_eq_iff.mp hq))).symm
          unfold inftyInvToOnePoint at hxz
          split_ifs at hxz with h0
          · exact absurd hxz (OnePoint.coe_ne_infty z)
          · rw [OnePoint.coe_eq_coe.mp hxz]; exact inv_ne_zero h0
        exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)).mp (continuousAt_inv₀ hzne)
    exact ContinuousAt.comp (g := fun p : OnePoint ℂ ↦ OnePoint.elim p (0 : ℂ) Inv.inv)
      (f := fun y : pre ↦ y.1.1) hcont_at
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Metric.ball (0 : ℂ) (1 / handleInftyRadius g)).domRestrict (inftyInvFun g) =
      fun w : Metric.ball (0 : ℂ) (1 / handleInftyRadius g) ↦
        handleQuot g ⟨inftyInvToOnePoint w.1,
          handleComplDisks_subset_handleDomain g
            (inftyInvToOnePoint_mem_handleComplDisks g w.2)⟩ := by
      ext w; exact inftyInvFun_eq w.2
    rw [hfun]
    exact (continuous_handleQuot g).comp
      ((continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_inftyInvToOnePoint g)).subtype_mk _)

@[simp]
theorem handleInftyChart_apply_infty (g : ℕ) :
    handleInftyChart g (handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩) = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
    Metric.mem_ball_self (by positivity [handleInftyRadius_pos g])
  have h := (handleInftyChart g).right_inv (show (0 : ℂ) ∈ (handleInftyChart g).target from h0)
  change handleInftyChart g (inftyInvFun g 0) = 0 at h
  rw [inftyInvFun_eq h0] at h
  simpa [inftyInvToOnePoint] using h

theorem handleInftyChart_symm_apply (g : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g)) :
    (handleInftyChart g).symm w =
      handleQuot g ⟨inftyInvToOnePoint w,
        handleComplDisks_subset_handleDomain g (inftyInvToOnePoint_mem_handleComplDisks g hw)⟩ :=
  inftyInvFun_eq hw

@[simp]
theorem handleInftyChart_symm_zero (g : ℕ) :
    (handleInftyChart g).symm 0 = handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / handleInftyRadius g) :=
    Metric.mem_ball_self (by positivity [handleInftyRadius_pos g])
  rw [handleInftyChart_symm_apply g h0]
  simp [inftyInvToOnePoint]

end Atlas

end TopologicalSpace
