module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceSeams
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Longitude Curves and Circle Projections on `HandleSurface g`

Constructs the canonical longitude curves `handleLongitudeCurve g j` on `HandleSurface g`, the
elementary circle projections `handleLongitudeProj g j` (`π_j`) and `handleMeridianProj g j`
(`σ_j`), and proves essentiality and ambient-isotopy separation of all canonical seam and
longitude curves via `Circle.degree`.

## Main declarations

- `TopologicalSpace.handleLongitudeLoop`, `TopologicalSpace.handleSeamLoop`,
  `TopologicalSpace.handleLongitudeCurve`,
  `TopologicalSpace.isSimpleClosedCurve_handleLongitudeCurve`,
  `TopologicalSpace.handleSeamCurve_inter_handleLongitudeCurve`,
  `TopologicalSpace.disjoint_handleSeamCurve_handleLongitudeCurve_of_ne`,
  `TopologicalSpace.pairwise_disjoint_handleLongitudeCurve`
- `TopologicalSpace.handleLongitudeProj`, `TopologicalSpace.handleMeridianProj`
- `TopologicalSpace.isEssentialSimpleClosedCurve_handleSeamCurve`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_handleLongitudeCurve`,
  `TopologicalSpace.not_isAmbientlyIsotopicSet_handleSeam_ne`,
  `TopologicalSpace.not_isAmbientlyIsotopicSet_handleSeam_handleLongitude_ne`,
  `TopologicalSpace.not_disjoint_handleSeam_of_isAmbientlyIsotopicSet_handleLongitude`
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Canonical Longitude Curves on `HandleSurface g` -/

section LongitudeCurves

/-- Complex coordinate `4 * (2 * j) + 1 / 2 + 3 * t` tracing the horizontal segment from
`∂D_{2j}` to `∂D_{2j+1}` as `t` runs over `I = [0, 1]`. -/
def handleLongitudeSeg (j : ℕ) (t : I) : ℂ :=
  ((4 * ((2 * j : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) : ℝ) : ℂ)

theorem handleLongitudeSeg_def (j : ℕ) (t : I) :
    handleLongitudeSeg j t = ((4 * ((2 * j : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) : ℝ) : ℂ) := rfl

theorem handleLongitudeSeg_mem_handleDomain (g : ℕ) (j : Fin g) (t : I) :
    (handleLongitudeSeg j.1 t : OnePoint ℂ) ∈ handleDomain g := by
  rw [coe_mem_handleDomain_iff]
  intro k
  have ht0 := t.2.1; have ht1 := t.2.2
  have hre : ‖handleLongitudeSeg j.1 t - (4 * (k.1 : ℝ) : ℂ)‖ =
      |4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) - 4 * (k.1 : ℝ)| := by
    rw [handleLongitudeSeg_def,
      show ((4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) : ℝ) : ℂ) - (4 * (k.1 : ℝ) : ℂ) =
        ((4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) - 4 * (k.1 : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  rcases le_or_gt k.1 (2 * j.1) with hle | hgt
  · have hle' : (k.1 : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hge' : ((2 * j.1 : ℕ) : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith)]; linarith

theorem handleLongitudeSeg_zero (j : ℕ) :
    (handleLongitudeSeg j 0 : OnePoint ℂ) = seamLeftPt j 1 := by
  rw [handleLongitudeSeg_def, seamLeftPt_def, seamLeftComplex_def]
  congr 1; simp

theorem handleLongitudeSeg_one (j : ℕ) :
    (handleLongitudeSeg j 1 : OnePoint ℂ) = seamRightPt j 1 := by
  rw [handleLongitudeSeg_def, seamRightPt_def, seamRightComplex_def]
  congr 1
  simp only [Set.Icc.coe_one, Circle.coe_one, star_one, mul_one]
  push_cast; ring

/-- Basepoint of the `j`-th handle seam and longitude curves (`handleQuot g (seamLeftPt j 1)`). -/
def handleBasePt (g : ℕ) (j : Fin g) : HandleSurface g :=
  handleQuot g ⟨seamLeftPt j.1 1, seamLeftPt_mem_handleDomain g j 1⟩

/-- Closed loop parametrizing the `j`-th canonical longitude curve on `HandleSurface g`. -/
def handleLongitudeLoop (g : ℕ) (j : Fin g) : Path (handleBasePt g j) (handleBasePt g j) where
  toFun t := handleQuot g ⟨(handleLongitudeSeg j.1 t : OnePoint ℂ),
    handleLongitudeSeg_mem_handleDomain g j t⟩
  continuous_toFun :=
    (continuous_handleQuot g).comp
      ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (by fun_prop))).subtype_mk _)
  source' := by
    apply congrArg (handleQuot g); apply Subtype.ext; exact handleLongitudeSeg_zero j.1
  target' := by
    refine (congrArg (handleQuot g)
      (Subtype.ext (handleLongitudeSeg_one j.1) :
        (⟨(handleLongitudeSeg j.1 1 : OnePoint ℂ), handleLongitudeSeg_mem_handleDomain g j 1⟩ :
          handleDomain g) = ⟨seamRightPt j.1 1, seamRightPt_mem_handleDomain g j 1⟩)).trans ?_
    exact (handleQuot_seam_glue g j 1).symm

/-- Closed loop parametrizing the `j`-th canonical seam curve on `HandleSurface g`. -/
def handleSeamLoop (g : ℕ) (j : Fin g) : Path (handleBasePt g j) (handleBasePt g j) where
  toFun t := handleQuot g ⟨seamLeftPt j.1 (Circle.expLoop t),
    seamLeftPt_mem_handleDomain g j (Circle.expLoop t)⟩
  continuous_toFun := by
    have hcont : Continuous (fun t : I ↦ seamLeftPt j.1 (Circle.expLoop t)) := by
      have heq : (fun t : I ↦ seamLeftPt j.1 (Circle.expLoop t)) =
          fun t : I ↦ ((4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (Circle.expLoop t : ℂ) : ℂ) :
            OnePoint ℂ) := by ext t; exact seamLeftPt_def j.1 (Circle.expLoop t)
      rw [heq]
      exact OnePoint.continuous_coe.comp (continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp Circle.expLoop.continuous)))
    exact (continuous_handleQuot g).comp (hcont.subtype_mk _)
  source' := by
    apply congrArg (handleQuot g); apply Subtype.ext
    rw [Circle.expLoop_apply]; simp
  target' := by
    apply congrArg (handleQuot g); apply Subtype.ext
    rw [Circle.expLoop_apply]; simp

/-- The `j`-th canonical longitude curve on `HandleSurface g`, equal to the range of
`handleLongitudeLoop g j`. -/
def handleLongitudeCurve (g : ℕ) (j : Fin g) : Set (HandleSurface g) :=
  Set.range (handleLongitudeLoop g j)

theorem handleLongitudeCurve_def (g : ℕ) (j : Fin g) :
    handleLongitudeCurve g j = Set.range (handleLongitudeLoop g j) := rfl

theorem mem_handleLongitudeCurve_iff {g : ℕ} {j : Fin g} {q : HandleSurface g} :
    q ∈ handleLongitudeCurve g j ↔
      ∃ t : I, q = handleQuot g ⟨(handleLongitudeSeg j.1 t : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g j t⟩ := by
  simp only [handleLongitudeCurve, Set.mem_range, handleLongitudeLoop, Path.coe_mk_mk, eq_comm]

theorem handleLongitudeSeg_mem_handleComplDisks {g : ℕ} {j : Fin g} {t : I}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (handleLongitudeSeg j.1 t : OnePoint ℂ) ∈ handleComplDisks g := by
  rw [coe_mem_handleComplDisks_iff]
  intro k
  have hre : ‖handleLongitudeSeg j.1 t - (4 * (k.1 : ℝ) : ℂ)‖ =
      |4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) - 4 * (k.1 : ℝ)| := by
    rw [handleLongitudeSeg_def,
      show ((4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) : ℝ) : ℂ) - (4 * (k.1 : ℝ) : ℂ) =
        ((4 * ((2 * j.1 : ℕ) : ℝ) + 1 / 2 + 3 * (t : ℝ) - 4 * (k.1 : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  rcases le_or_gt k.1 (2 * j.1) with hle | hgt
  · have hle' : (k.1 : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hge' : ((2 * j.1 : ℕ) : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith)]; linarith

theorem handleLongitudeLoop_eq_iff {g : ℕ} {j : Fin g} {t₁ t₂ : I} :
    handleLongitudeLoop g j t₁ = handleLongitudeLoop g j t₂ ↔
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  constructor
  · intro heq
    by_cases h10 : t₁ = 0
    · subst h10
      by_cases h20 : t₂ = 0
      · exact Or.inl h20.symm
      · by_cases h21 : t₂ = 1
        · exact Or.inr (Or.inl ⟨rfl, h21⟩)
        · exfalso
          have ht0 : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (fun h ↦ h20 (Subtype.ext h.symm))
          have ht1 : (t₂ : ℝ) < 1 := lt_of_le_of_ne t₂.2.2 (fun h ↦ h21 (Subtype.ext h))
          change handleQuot g ⟨(handleLongitudeSeg j.1 0 : OnePoint ℂ), _⟩ =
            handleQuot g ⟨(handleLongitudeSeg j.1 t₂ : OnePoint ℂ), _⟩ at heq
          have hrel := handleGluingRel_eq_of_mem_handleComplDisks
            (handleLongitudeSeg_mem_handleComplDisks ht0 ht1) (handleQuot_eq_iff.mp heq.symm)
          have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hrel)
          have hre := congrArg Complex.re hc
          simp only [handleLongitudeSeg_def, Complex.ofReal_re, Set.Icc.coe_zero, mul_zero,
            add_zero] at hre
          linarith
    · by_cases h11 : t₁ = 1
      · subst h11
        by_cases h20 : t₂ = 0
        · exact Or.inr (Or.inr ⟨rfl, h20⟩)
        · by_cases h21 : t₂ = 1
          · exact Or.inl h21.symm
          · exfalso
            have ht0 : 0 < (t₂ : ℝ) := lt_of_le_of_ne t₂.2.1 (fun h ↦ h20 (Subtype.ext h.symm))
            have ht1 : (t₂ : ℝ) < 1 := lt_of_le_of_ne t₂.2.2 (fun h ↦ h21 (Subtype.ext h))
            change handleQuot g ⟨(handleLongitudeSeg j.1 1 : OnePoint ℂ), _⟩ =
              handleQuot g ⟨(handleLongitudeSeg j.1 t₂ : OnePoint ℂ), _⟩ at heq
            have hrel := handleGluingRel_eq_of_mem_handleComplDisks
              (handleLongitudeSeg_mem_handleComplDisks ht0 ht1) (handleQuot_eq_iff.mp heq.symm)
            have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hrel)
            have hre := congrArg Complex.re hc
            simp only [handleLongitudeSeg_def, Complex.ofReal_re, Set.Icc.coe_one,
              mul_one] at hre
            linarith
      · have ht0 : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (fun h ↦ h10 (Subtype.ext h.symm))
        have ht1 : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 (fun h ↦ h11 (Subtype.ext h))
        change handleQuot g ⟨(handleLongitudeSeg j.1 t₁ : OnePoint ℂ), _⟩ =
          handleQuot g ⟨(handleLongitudeSeg j.1 t₂ : OnePoint ℂ), _⟩ at heq
        have hrel := handleGluingRel_eq_of_mem_handleComplDisks
          (handleLongitudeSeg_mem_handleComplDisks ht0 ht1) (handleQuot_eq_iff.mp heq)
        have hc := OnePoint.coe_eq_coe.mp (congrArg Subtype.val hrel)
        have hre := congrArg Complex.re hc
        simp only [handleLongitudeSeg_def, Complex.ofReal_re] at hre
        exact Or.inl (Subtype.ext (by linarith))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (handleLongitudeLoop g j).source.trans (handleLongitudeLoop g j).target.symm
    · exact (handleLongitudeLoop g j).target.trans (handleLongitudeLoop g j).source.symm

theorem isSimpleClosedCurve_handleLongitudeCurve (g : ℕ) (j : Fin g) :
    IsSimpleClosedCurve (handleLongitudeCurve g j) := by
  let qI : I → AddCircle (1 : ℝ) := fun t ↦ (t : ℝ)
  have hqI_cont : Continuous qI :=
    (QuotientAddGroup.continuous_mk).comp continuous_subtype_val
  have hqI_surj : Function.Surjective qI := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfl0 : (0 : ℝ) ≤ Int.fract r := Int.fract_nonneg r
    have hfl1 : Int.fract r ≤ 1 := (Int.fract_lt_one r).le
    refine ⟨⟨Int.fract r, hfl0, hfl1⟩, ?_⟩
    change ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨⌊r⌋, ?_⟩
    simp only [Int.fract, zsmul_eq_mul, mul_one]; ring
  have hqI_ker : ∀ t₁ t₂ : I, qI t₁ = qI t₂ ↔
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
    intro t₁ t₂
    simp only [qI, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨m, hm⟩
      have h10 := t₁.2.1; have h11 := t₁.2.2; have h20 := t₂.2.1; have h21 := t₂.2.2
      have hm_le : (m : ℝ) ≤ 1 := by linarith
      have hm_ge : (-1 : ℝ) ≤ (m : ℝ) := by linarith
      have hm_int : m = -1 ∨ m = 0 ∨ m = 1 := by
        have hle : m ≤ 1 := by exact_mod_cast hm_le
        have hge : -1 ≤ m := by exact_mod_cast hm_ge
        omega
      rcases hm_int with rfl | rfl | rfl <;> push_cast at hm
      · right; right
        exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
          Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩
      · left; exact Subtype.ext (by linarith)
      · right; left
        exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
          Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
  have hqI_quot : Topology.IsQuotientMap qI := hqI_cont.isClosedMap.isQuotientMap hqI_cont hqI_surj
  let f : AddCircle (1 : ℝ) → handleLongitudeCurve g j := fun x ↦
    ⟨handleLongitudeLoop g j (hqI_surj x).choose, ⟨_, rfl⟩⟩
  have hf_comp : f ∘ qI = fun t ↦ ⟨handleLongitudeLoop g j t, ⟨t, rfl⟩⟩ := by
    ext t
    change handleLongitudeLoop g j (hqI_surj (qI t)).choose = handleLongitudeLoop g j t
    exact (handleLongitudeLoop_eq_iff).mpr ((hqI_ker _ _).mp (hqI_surj (qI t)).choose_spec)
  have hf_cont : Continuous f := by
    refine hqI_quot.continuous_iff.mpr ?_
    rw [hf_comp]
    exact (handleLongitudeLoop g j).continuous.subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨q, t, ht⟩ ↦ ⟨qI t, ?_⟩⟩
    · have h1 := congrArg Subtype.val h
      have hk := (handleLongitudeLoop_eq_iff).mp h1
      have hq := (hqI_ker _ _).mpr hk
      rw [← (hqI_surj x₁).choose_spec, ← (hqI_surj x₂).choose_spec, hq]
    · exact Subtype.ext (by
        change handleLongitudeLoop g j (hqI_surj (qI t)).choose = q
        rw [← ht]
        exact (handleLongitudeLoop_eq_iff).mpr ((hqI_ker _ _).mp (hqI_surj (qI t)).choose_spec))
  let eA : AddCircle (1 : ℝ) ≃ₜ handleLongitudeCurve g j :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  exact ⟨(AddCircle.homeomorphCircle one_ne_zero).symm.trans eA⟩

theorem handleSeamCurve_inter_handleLongitudeCurve (g : ℕ) (j : Fin g) :
    handleSeamCurve g j ∩ handleLongitudeCurve g j = {handleBasePt g j} := by
  ext q
  simp only [mem_inter_iff, mem_handleSeamCurve_iff, mem_handleLongitudeCurve_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨t, ht⟩⟩
    by_cases ht0 : t = 0
    · rw [ht, ht0]; apply congrArg (handleQuot g); apply Subtype.ext
      exact handleLongitudeSeg_zero j.1
    · by_cases ht1 : t = 1
      · rw [ht, ht1]
        refine (congrArg (handleQuot g)
          (Subtype.ext (handleLongitudeSeg_one j.1) :
            (⟨(handleLongitudeSeg j.1 1 : OnePoint ℂ), handleLongitudeSeg_mem_handleDomain g j 1⟩ :
              handleDomain g) = ⟨seamRightPt j.1 1, seamRightPt_mem_handleDomain g j 1⟩)).trans ?_
        exact (handleQuot_seam_glue g j 1).symm
      · exfalso
        have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        have hlt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
        have hxc := handleLongitudeSeg_mem_handleComplDisks (g := g) (j := j) hpos hlt1
        have heq := handleGluingRel_eq_of_mem_handleComplDisks hxc (handleQuot_eq_iff.mp ht.symm)
        have hL : (handleLongitudeSeg j.1 t : OnePoint ℂ) = seamLeftPt j.1 u :=
          congrArg Subtype.val heq
        rw [hL, seamLeftPt_def, seamLeftComplex_def, coe_mem_handleComplDisks_iff] at hxc
        have hlt := hxc ⟨2 * j.1, by omega⟩
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe] at hlt; norm_num at hlt
  · rintro rfl
    refine ⟨⟨1, rfl⟩, ⟨0, ?_⟩⟩
    exact (congrArg (handleQuot g) (Subtype.ext (handleLongitudeSeg_zero j.1))).symm

theorem disjoint_handleSeamCurve_handleLongitudeCurve_of_ne (g : ℕ) {i j : Fin g} (hij : i ≠ j) :
    Disjoint (handleSeamCurve g i) (handleLongitudeCurve g j) := by
  rw [Set.disjoint_left]
  intro q hqi hqj
  obtain ⟨u, rfl⟩ := mem_handleSeamCurve_iff.mp hqi
  obtain ⟨t, ht⟩ := mem_handleLongitudeCurve_iff.mp hqj
  by_cases ht0 : t = 0
  · rw [ht0] at ht
    have hmem : handleQuot g ⟨seamLeftPt i.1 u, seamLeftPt_mem_handleDomain g i u⟩ ∈
        handleSeamCurve g j := by
      rw [ht]; exact mem_handleSeamCurve_iff.mpr ⟨1, by
        apply congrArg (handleQuot g); apply Subtype.ext; exact handleLongitudeSeg_zero j.1⟩
    exact Set.disjoint_left.mp (pairwise_disjoint_handleSeamCurve g hij)
      (mem_handleSeamCurve_iff.mpr ⟨u, rfl⟩) hmem
  · by_cases ht1 : t = 1
    · rw [ht1] at ht
      have hmem : handleQuot g ⟨seamLeftPt i.1 u, seamLeftPt_mem_handleDomain g i u⟩ ∈
          handleSeamCurve g j := by
        rw [ht]; exact mem_handleSeamCurve_iff.mpr ⟨1, by
          refine (congrArg (handleQuot g)
            (Subtype.ext (handleLongitudeSeg_one j.1) :
              (⟨(handleLongitudeSeg j.1 1 : OnePoint ℂ),
                  handleLongitudeSeg_mem_handleDomain g j 1⟩ : handleDomain g) =
                ⟨seamRightPt j.1 1, seamRightPt_mem_handleDomain g j 1⟩)).trans ?_
          exact (handleQuot_seam_glue g j 1).symm⟩
      exact Set.disjoint_left.mp (pairwise_disjoint_handleSeamCurve g hij)
        (mem_handleSeamCurve_iff.mpr ⟨u, rfl⟩) hmem
    · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      have hlt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
      have hxc := handleLongitudeSeg_mem_handleComplDisks (g := g) (j := j) hpos hlt1
      have heq := handleGluingRel_eq_of_mem_handleComplDisks hxc (handleQuot_eq_iff.mp ht.symm)
      have hL : (handleLongitudeSeg j.1 t : OnePoint ℂ) = seamLeftPt i.1 u :=
        congrArg Subtype.val heq
      rw [hL, seamLeftPt_def, seamLeftComplex_def, coe_mem_handleComplDisks_iff] at hxc
      have hlt := hxc ⟨2 * i.1, by omega⟩
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe] at hlt; norm_num at hlt

theorem pairwise_disjoint_handleLongitudeCurve (g : ℕ) :
    Pairwise (fun i j : Fin g ↦
      Disjoint (handleLongitudeCurve g i) (handleLongitudeCurve g j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro q hqi hqj
  obtain ⟨t₁, rfl⟩ := mem_handleLongitudeCurve_iff.mp hqi
  obtain ⟨t₂, ht₂⟩ := mem_handleLongitudeCurve_iff.mp hqj
  have hre_bounds (k : ℕ) (t : I) :
      4 * (2 * (k : ℝ)) + 1 / 2 ≤ (handleLongitudeSeg k t).re ∧
        (handleLongitudeSeg k t).re ≤ 4 * (2 * (k : ℝ)) + 7 / 2 := by
    rw [handleLongitudeSeg_def, Complex.ofReal_re]
    push_cast; exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h1 := hre_bounds i.1 t₁
  have h2 := hre_bounds j.1 t₂
  have hre_ne : (handleLongitudeSeg i.1 t₁).re ≠ (handleLongitudeSeg j.1 t₂).re := by
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rcases lt_or_gt_of_ne hij' with hlt | hlt
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
      linarith
  rcases handleQuot_eq_iff.mp ht₂ with hsub | ⟨m, u, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
  · exact hre_ne (congrArg Complex.re (OnePoint.coe_eq_coe.mp (congrArg Subtype.val hsub)))
  · have hmem1 : handleQuot g ⟨(handleLongitudeSeg i.1 t₁ : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g i t₁⟩ ∈ handleSeamCurve g m :=
      mem_handleSeamCurve_iff.mpr ⟨u, congrArg (handleQuot g) (Subtype.ext hL)⟩
    have hmem2 : handleQuot g ⟨(handleLongitudeSeg j.1 t₂ : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g j t₂⟩ ∈ handleSeamCurve g m :=
      mem_handleSeamCurve_iff.mpr ⟨u, (congrArg (handleQuot g) (Subtype.ext hR)).trans
        (handleQuot_seam_glue g m u).symm⟩
    by_cases him : m = i
    · subst him
      exact Set.disjoint_left.mp (disjoint_handleSeamCurve_handleLongitudeCurve_of_ne g hij)
        hmem2 (mem_handleLongitudeCurve_iff.mpr ⟨t₂, rfl⟩)
    · exact Set.disjoint_left.mp (disjoint_handleSeamCurve_handleLongitudeCurve_of_ne g him)
        hmem1 (mem_handleLongitudeCurve_iff.mpr ⟨t₁, rfl⟩)
  · have hmem1 : handleQuot g ⟨(handleLongitudeSeg i.1 t₁ : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g i t₁⟩ ∈ handleSeamCurve g m :=
      mem_handleSeamCurve_iff.mpr ⟨u, (congrArg (handleQuot g) (Subtype.ext hR)).trans
        (handleQuot_seam_glue g m u).symm⟩
    have hmem2 : handleQuot g ⟨(handleLongitudeSeg j.1 t₂ : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g j t₂⟩ ∈ handleSeamCurve g m :=
      mem_handleSeamCurve_iff.mpr ⟨u, congrArg (handleQuot g) (Subtype.ext hL)⟩
    by_cases him : m = i
    · subst him
      exact Set.disjoint_left.mp (disjoint_handleSeamCurve_handleLongitudeCurve_of_ne g hij)
        hmem2 (mem_handleLongitudeCurve_iff.mpr ⟨t₂, rfl⟩)
    · exact Set.disjoint_left.mp (disjoint_handleSeamCurve_handleLongitudeCurve_of_ne g him)
        hmem1 (mem_handleLongitudeCurve_iff.mpr ⟨t₁, rfl⟩)

end LongitudeCurves

/-! ### Section 2: Circle Projections `π_j`, `σ_j`, Essentiality, and Isotopy Separation -/

section CircleProjections

/-- Continuous angle function on `OnePoint ℂ` for the `j`-th longitude projection: equals `-π` on
`∂D_{2j}`, `+π` on `∂D_{2j+1}`, `0` outside `ball (8j) 1 ∪ ball (8j+4) 1` and at `∞`. -/
def lonAngle (j : ℕ) (p : OnePoint ℂ) : ℝ :=
  OnePoint.elim p 0 fun z ↦
    Real.pi * max 0 (2 - 2 * ‖z - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖) -
      Real.pi * max 0 (2 - 2 * ‖z - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖)

lemma continuous_lonAngle (j : ℕ) : Continuous (lonAngle j) := by
  rw [continuous_iff_continuousAt]; intro p
  induction p using OnePoint.rec with
  | coe z =>
    rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
    change ContinuousAt (fun z' : ℂ ↦
      Real.pi * max 0 (2 - 2 * ‖z' - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖) -
        Real.pi * max 0 (2 - 2 * ‖z' - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖)) z
    fun_prop
  | infty =>
    have hV : OnePoint.some '' (Metric.closedBall (0 : ℂ) (4 * (2 * j + 1 : ℝ) + 2))ᶜ ∪
        {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    change ContinuousAt (lonAngle j) OnePoint.infty
    refine ContinuousAt.congr (f := fun _ : OnePoint ℂ ↦ (0 : ℝ)) continuousAt_const
      (Filter.eventually_of_mem hV fun q hq ↦ ?_)
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      rcases hq with ⟨z', hz', heq⟩ | hinf
      · rw [OnePoint.coe_eq_coe.mp heq] at hz'
        have hzgt : 4 * (2 * j + 1 : ℝ) + 2 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
        have htri1 := norm_sub_norm_le z (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)
        have htri2 := norm_sub_norm_le z (4 * ((2 * j : ℕ) : ℝ) : ℂ)
        have hn1 : ‖(4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ = 4 * (2 * j + 1 : ℝ) := by
          rw [show (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ) = ((4 * ((2 * j + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          push_cast; ring
        have hn2 : ‖(4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ = 4 * (2 * j : ℝ) := by
          rw [show (4 * ((2 * j : ℕ) : ℝ) : ℂ) = ((4 * ((2 * j : ℕ) : ℝ) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          push_cast; ring
        rw [hn1] at htri1; rw [hn2] at htri2
        have hm1 : max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖) = 0 :=
          max_eq_left (by linarith)
        have hm2 : max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖) = 0 :=
          max_eq_left (by linarith)
        change 0 = Real.pi * max 0 (2 - 2 * ‖z - (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖) -
          Real.pi * max 0 (2 - 2 * ‖z - (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖)
        rw [hm1, hm2]; ring
      · exact absurd hinf (OnePoint.coe_ne_infty z)

private lemma lonAngle_seamLeft (i j : ℕ) (u : Circle) :
    lonAngle j (seamLeftPt i u) = if i = j then -Real.pi else 0 := by
  rw [seamLeftPt_def, seamLeftComplex_def]; unfold lonAngle; simp only [OnePoint.elim_some]
  have hL : ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
      (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]; norm_num
  have hL1 : ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
      (4 * ((2 * i : ℕ) : ℝ) : ℂ)‖ < 1 := by
    rw [hL]; norm_num
  have hR_gt : (1 : ℝ) < ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
      (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ := by
    linarith [sub_lt_norm_of_norm_sub_lt (show 2 * i ≠ 2 * j + 1 by omega) hL1]
  have hmR : max (0 : ℝ) (2 - 2 * ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
      (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖) = 0 := max_eq_left (by linarith)
  rw [hmR, mul_zero, zero_sub]
  split_ifs with hij
  · subst hij; rw [hL]; norm_num
  · have hL_gt : (1 : ℝ) < ‖(4 * ((2 * i : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
        (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ := by
      linarith [sub_lt_norm_of_norm_sub_lt (show 2 * i ≠ 2 * j by omega) hL1]
    rw [max_eq_left (by linarith), mul_zero, neg_zero]

private lemma lonAngle_seamRight (i j : ℕ) (u : Circle) :
    lonAngle j (seamRightPt i u) = if i = j then Real.pi else 0 := by
  rw [seamRightPt_def, seamRightComplex_def]; unfold lonAngle; simp only [OnePoint.elim_some]
  have hR : ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
      (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_star, Circle.norm_coe, mul_one]; norm_num
  have hR1 : ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
      (4 * ((2 * i + 1 : ℕ) : ℝ) : ℂ)‖ < 1 := by rw [hR]; norm_num
  have hL_gt : (1 : ℝ) < ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
      (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖ := by
    linarith [sub_lt_norm_of_norm_sub_lt (show 2 * i + 1 ≠ 2 * j by omega) hR1]
  have hmL : max (0 : ℝ) (2 - 2 * ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
      (4 * ((2 * j : ℕ) : ℝ) : ℂ)‖) = 0 := max_eq_left (by linarith)
  rw [hmL, mul_zero, sub_zero]
  split_ifs with hij
  · subst hij; rw [hR]; norm_num
  · have hR_gt : (1 : ℝ) < ‖(4 * ((2 * i + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
        (4 * ((2 * j + 1 : ℕ) : ℝ) : ℂ)‖ := by
      linarith [sub_lt_norm_of_norm_sub_lt (show 2 * i + 1 ≠ 2 * j + 1 by omega) hR1]
    rw [max_eq_left (by linarith), mul_zero]

/-- The `j`-th longitude circle projection `handleLongitudeProj g j : C(HandleSurface g, Circle)`:
maps `handleSeamCurve g j` to `-1`, maps `(handleSeamCurve g j)ᶜ` into `Circle \ {-1}`, is
constant `1` on `handleSeamCurve g i` for `i ≠ j`, and has degree `1` on `handleLongitudeLoop g j`.
-/
def handleLongitudeProj (g : ℕ) (j : Fin g) : C(HandleSurface g, Circle) where
  toFun := Quotient.lift (fun x : handleDomain g ↦ Circle.exp (lonAngle j.1 x.1)) <| by
    rintro x y (rfl | ⟨i, u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
    · rfl
    · rw [hx, hy, lonAngle_seamLeft, lonAngle_seamRight]
      split_ifs
      · apply Circle.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      · rfl
    · rw [hx, hy, lonAngle_seamRight, lonAngle_seamLeft]
      split_ifs
      · apply Circle.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      · rfl
  continuous_toFun :=
    (isQuotientMap_handleQuot g).continuous_iff.mpr
      (Circle.exp.continuous.comp ((continuous_lonAngle j.1).comp continuous_subtype_val))

@[simp]
theorem handleLongitudeProj_handleQuot (g : ℕ) (j : Fin g) (x : handleDomain g) :
    handleLongitudeProj g j (handleQuot g x) = Circle.exp (lonAngle j.1 x.1) := rfl

theorem handleLongitudeProj_ne_neg_one_of_notMem_seam {g : ℕ} {j : Fin g} {q : HandleSurface g}
    (hq : q ∉ handleSeamCurve g j) : handleLongitudeProj g j q ≠ -1 := by
  obtain ⟨⟨x1, hx1⟩, rfl⟩ := handleQuot_surjective g q
  rw [handleLongitudeProj_handleQuot]
  induction x1 using OnePoint.rec with
  | infty =>
    change Circle.exp 0 ≠ -1
    rw [Circle.exp_zero]; intro h
    have := congrArg (fun c : Circle ↦ (c : ℂ)) h; norm_num at this
  | coe z =>
    have hdom := (coe_mem_handleDomain_iff g z).mp hx1
    have h1 : (1 / 2 : ℝ) < ‖z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖ := by
      have hge := hdom ⟨2 * j.1, by omega⟩
      refine lt_of_le_of_ne hge fun heq ↦ hq ?_
      let u : Circle := ⟨2 * (z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)),
        mem_sphere_zero_iff_norm.mpr <| by rw [norm_mul, ← heq]; norm_num⟩
      refine mem_handleSeamCurve_iff.mpr ⟨u, ?_⟩
      apply congrArg (handleQuot g); apply Subtype.ext
      change (z : OnePoint ℂ) = seamLeftPt j.1 u
      rw [seamLeftPt_def, seamLeftComplex_def]; congr 1; dsimp only [u]; ring
    have h2 : (1 / 2 : ℝ) < ‖z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖ := by
      have hge := hdom ⟨2 * j.1 + 1, by omega⟩
      refine lt_of_le_of_ne hge fun heq ↦ hq ?_
      let v : ℂ := -(2 * (z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)))
      have hvn : ‖v‖ = 1 := by dsimp only [v]; rw [norm_neg, norm_mul, ← heq]; norm_num
      let u : Circle := ⟨star v, mem_sphere_zero_iff_norm.mpr (by rw [norm_star, hvn])⟩
      refine mem_handleSeamCurve_iff.mpr ⟨u, ?_⟩
      refine (?_ : handleQuot g ⟨(z : OnePoint ℂ), hx1⟩ =
        handleQuot g ⟨seamRightPt j.1 u, seamRightPt_mem_handleDomain g j u⟩).trans
        (handleQuot_seam_glue g j u).symm
      apply congrArg (handleQuot g); apply Subtype.ext
      change (z : OnePoint ℂ) = seamRightPt j.1 u
      rw [seamRightPt_def, seamRightComplex_def]; congr 1
      change z = (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ) - (1 / 2 : ℂ) * star (star v)
      rw [star_star]; dsimp only [v]; ring
    have hlt_pi : |lonAngle j.1 (z : OnePoint ℂ)| < Real.pi := by
      unfold lonAngle; simp only [OnePoint.elim_some]
      have ha : 0 ≤ max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖) :=
        le_max_left _ _
      have hb : 0 ≤ max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖) :=
        le_max_left _ _
      have ha1 : max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ)‖) < 1 :=
        max_lt zero_lt_one (by linarith)
      have hb1 : max (0 : ℝ) (2 - 2 * ‖z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ)‖) < 1 :=
        max_lt zero_lt_one (by linarith)
      rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
    intro hneg
    have hEq : Complex.arg ((Circle.exp (lonAngle j.1 (z : OnePoint ℂ)) : ℂ)) =
        lonAngle j.1 (z : OnePoint ℂ) := by
      rw [Circle.coe_exp, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨(abs_lt.mp hlt_pi).1, by linarith [(abs_lt.mp hlt_pi).2]⟩
    rw [hneg] at hEq
    change Complex.arg (-1 : ℂ) = _ at hEq
    rw [Complex.arg_neg_one] at hEq
    linarith [(abs_lt.mp hlt_pi).2]

theorem degree_handleLongitudeProj_comp_longitudeLoop (g : ℕ) (j : Fin g) :
    Circle.degree ((handleLongitudeLoop g j).map (handleLongitudeProj g j).continuous) = 1 := by
  let θ : I → ℝ := fun t ↦ lonAngle j.1 (handleLongitudeSeg j.1 t : OnePoint ℂ)
  have hθ_cont : Continuous θ :=
    (continuous_lonAngle j.1).comp (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (by fun_prop)))
  have hθ_sub : θ 1 - θ 0 = (1 : ℤ) * (2 * Real.pi) := by
    have h0 : θ 0 = -Real.pi := by
      dsimp only [θ]; rw [handleLongitudeSeg_zero, lonAngle_seamLeft]; simp
    have h1 : θ 1 = Real.pi := by
      dsimp only [θ]; rw [handleLongitudeSeg_one, lonAngle_seamRight]; simp
    rw [h0, h1]; push_cast; ring
  exact Circle.degree_eq_of_sub_eq _ hθ_cont (fun t ↦ by
    change Circle.exp (θ t) = handleLongitudeProj g j
      (handleQuot g ⟨(handleLongitudeSeg j.1 t : OnePoint ℂ),
        handleLongitudeSeg_mem_handleDomain g j t⟩)
    exact (handleLongitudeProj_handleQuot g j ⟨(handleLongitudeSeg j.1 t : OnePoint ℂ),
      handleLongitudeSeg_mem_handleDomain g j t⟩).symm) hθ_sub

theorem handleLongitudeProj_apply_of_mem_seam_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j)
    {q : HandleSurface g} (hq : q ∈ handleSeamCurve g i) :
    handleLongitudeProj g j q = 1 := by
  obtain ⟨u, rfl⟩ := mem_handleSeamCurve_iff.mp hq
  rw [handleLongitudeProj_handleQuot, lonAngle_seamLeft,
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hij, Circle.exp_zero]

end CircleProjections

end TopologicalSpace
