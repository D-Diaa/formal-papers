/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalExpansion
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Chart Parametrix Cutoffs and Single-Chart Global Lifting

This module supplies the chart cutoff functions and single-chart global Sobolev lifting operators
used by the global semiclassical parametrix:

1. **Chart cutoffs and inverse-sqrt weight multiplier**:
   - `chartCutoff0` (`κ₀`), `chartCutoff1` (`κ₁`), `chartShellSchwartz` (`χ_shell`), and
     `chartGammaInvSqrtSchwartz` (`m_i = γ_i / √density_i`), together with automatic `= 1`
     identities on the fixed-point isolation balls `ball 0 (A.fixOuterRadius p)`.
2. **Single-chart global lifting `chartLiftGlobal` and iterated `resolventStepOp`**:
   - `sectionOfSingleChart`, `chartLiftGlobal`, `chartLiftGlobalZero`, and `chartProjZero`,
     satisfying partition-of-unity reproduction `sum_chartLiftGlobalZero_gammaInvSqrt`,
     pointwise evaluation `evRecover_chartLiftGlobal`, and intertwining of `iterResolventStepOp`
     with `(PaperLib.localExtOp ... ε)^[M]` on Schwartz functions supported inside `{κ₁ = 1}`.
-/

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

noncomputable section

public section

/-! ### Part 1: Chart Parametrix Cutoffs and Inverse-Sqrt Weight Multiplier -/

section ChartCutoffs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {f : M → M} {U : M → Set M}

private theorem exists_smooth_bump_between {n : ℕ} {K W : Set (CoordinateSpace n)} {R : ℝ}
    (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W) (hWR : W ⊆ ball 0 R) :
    ∃ χ : CoordinateSpace n → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
      HasCompactSupport χ ∧
      K ⊆ interior {y | χ y = 1} ∧
      tsupport χ ⊆ W := by
  obtain ⟨χ, h0, h1, hIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, CoordinateSpace n) hW.isClosed_compl hK (Set.disjoint_compl_left_iff_subset.mpr hKW)
  have hts : tsupport (χ : CoordinateSpace n → ℝ) ⊆ W := by
    intro y hy
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      ((eventually_nhdsSet_iff_forall.mp h0) y hnot)) hy
  have hcs : HasCompactSupport (χ : CoordinateSpace n → ℝ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : CoordinateSpace n) R)
      (isClosed_tsupport _) (hts.trans (hWR.trans ball_subset_closedBall))
  have hint : K ⊆ interior {y | χ y = 1} := fun y hy ↦
    mem_interior_iff_mem_nhds.mpr ((eventually_nhdsSet_iff_forall.mp h1) y hy)
  exact ⟨χ, contMDiff_iff_contDiff.mp χ.contMDiff, hIcc, hcs, hint, hts⟩

private theorem tsupport_chartWeight_subset_interior_eta (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (A.chartWeight i) ⊆
      interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} := by
  obtain ⟨κ, _, _, hκ_one, hκ_ts⟩ := exists_chartWeight_eta_cutoff A i
  intro y hy
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [(eventually_nhdsSet_iff_forall.mp hκ_one) y hy] with z hz
  exact hκ_ts (subset_tsupport κ (by simp [hz]))

private theorem exists_chartCutoff0 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ κ₀ : CoordinateSpace (Module.finrank ℝ E) → ℝ,
      ContDiff ℝ ∞ κ₀ ∧
      (∀ y, κ₀ y ∈ Set.Icc (0 : ℝ) 1) ∧
      HasCompactSupport κ₀ ∧
      tsupport (A.chartWeight i) ⊆ interior {y | κ₀ y = 1} ∧
      tsupport κ₀ ⊆ interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} :=
  exists_smooth_bump_between (isClosed_tsupport _) isOpen_interior
    (tsupport_chartWeight_subset_interior_eta A i) (interior_subset.trans fun _ h ↦ h.1)

/-- Inner smooth compactly supported chart cutoff `κ₀` equal to `1` near
`tsupport (A.chartWeight i)` and supported strictly inside `{y ∈ ball 0 (A.radius i) | η_i = 1}`. -/
def chartCutoff0 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    CoordinateSpace (Module.finrank ℝ E) → ℝ :=
  (exists_chartCutoff0 A i).choose

theorem contDiff_chartCutoff0 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ContDiff ℝ ∞ (chartCutoff0 A i) :=
  (exists_chartCutoff0 A i).choose_spec.1

theorem chartCutoff0_mem_Icc (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartCutoff0 A i y ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_chartCutoff0 A i).choose_spec.2.1 y

theorem hasCompactSupport_chartCutoff0 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport (chartCutoff0 A i) :=
  (exists_chartCutoff0 A i).choose_spec.2.2.1

theorem tsupport_chartWeight_subset_interior_chartCutoff0 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (A.chartWeight i) ⊆ interior {y | chartCutoff0 A i y = 1} :=
  (exists_chartCutoff0 A i).choose_spec.2.2.2.1

theorem tsupport_chartCutoff0_subset_interior_eta (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartCutoff0 A i) ⊆
      interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} :=
  (exists_chartCutoff0 A i).choose_spec.2.2.2.2

private theorem exists_chartCutoff1 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ κ₁ : CoordinateSpace (Module.finrank ℝ E) → ℝ,
      ContDiff ℝ ∞ κ₁ ∧
      (∀ y, κ₁ y ∈ Set.Icc (0 : ℝ) 1) ∧
      HasCompactSupport κ₁ ∧
      tsupport (chartCutoff0 A i) ⊆ interior {y | κ₁ y = 1} ∧
      tsupport κ₁ ⊆ interior {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} :=
  exists_smooth_bump_between (isClosed_tsupport _) isOpen_interior
    (tsupport_chartCutoff0_subset_interior_eta A i) (interior_subset.trans fun _ h ↦ h.1)

/-- Outer smooth compactly supported chart cutoff `κ₁` equal to `1` near `tsupport (chartCutoff0)`
and supported inside `{y ∈ ball 0 (A.radius i) | η_i = 1}`. -/
def chartCutoff1 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    CoordinateSpace (Module.finrank ℝ E) → ℝ :=
  (exists_chartCutoff1 A i).choose

theorem contDiff_chartCutoff1 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ContDiff ℝ ∞ (chartCutoff1 A i) :=
  (exists_chartCutoff1 A i).choose_spec.1

theorem chartCutoff1_mem_Icc (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartCutoff1 A i y ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_chartCutoff1 A i).choose_spec.2.1 y

theorem hasCompactSupport_chartCutoff1 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport (chartCutoff1 A i) :=
  (exists_chartCutoff1 A i).choose_spec.2.2.1

theorem tsupport_chartCutoff0_subset_interior_chartCutoff1 (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartCutoff0 A i) ⊆ interior {y | chartCutoff1 A i y = 1} :=
  (exists_chartCutoff1 A i).choose_spec.2.2.2.1

theorem tsupport_chartCutoff1_subset (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartCutoff1 A i) ⊆ {y ∈ ball 0 (A.radius i) | A.η i (A.csymm i y) = 1} :=
  (exists_chartCutoff1 A i).choose_spec.2.2.2.2.trans interior_subset

private theorem exists_chartShellCutoff (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ∃ χ : CoordinateSpace (Module.finrank ℝ E) → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
      HasCompactSupport χ ∧
      tsupport (chartCutoff0 A i) \ interior {y | chartCutoff0 A i y = 1} ⊆
        interior {y | χ y = 1} ∧
      tsupport χ ⊆ (tsupport (A.chartWeight i))ᶜ ∩ ball 0 (A.radius i) := by
  have hK : IsClosed (tsupport (chartCutoff0 A i) \ interior {y | chartCutoff0 A i y = 1}) :=
    (isClosed_tsupport _).sdiff isOpen_interior
  have hW : IsOpen ((tsupport (A.chartWeight i))ᶜ ∩ ball 0 (A.radius i)) :=
    (isClosed_tsupport _).isOpen_compl.inter isOpen_ball
  have hKW : tsupport (chartCutoff0 A i) \ interior {y | chartCutoff0 A i y = 1} ⊆
      (tsupport (A.chartWeight i))ᶜ ∩ ball 0 (A.radius i) := by
    rintro y ⟨hy0, hy_not⟩
    refine ⟨fun hcw ↦ hy_not (tsupport_chartWeight_subset_interior_chartCutoff0 A i hcw),
      (interior_subset (tsupport_chartCutoff0_subset_interior_eta A i hy0)).1⟩
  exact exists_smooth_bump_between hK hW hKW Set.inter_subset_right

private def chartShellFun (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) : ℂ :=
  ((exists_chartShellCutoff A i).choose y : ℂ)

private theorem contDiff_and_hasCompactSupport_chartShellFun
    (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ContDiff ℝ ∞ (chartShellFun A i) ∧ HasCompactSupport (chartShellFun A i) :=
  ⟨Complex.ofRealCLM.contDiff.comp (exists_chartShellCutoff A i).choose_spec.1,
    (exists_chartShellCutoff A i).choose_spec.2.2.1.comp_left Complex.ofReal_zero⟩

/-- Smooth compactly supported shell cutoff `χ_shell` equal to `1` on the transition shell
`tsupport κ₀ \ interior {κ₀ = 1}` and disjoint from `tsupport (A.chartWeight i)`. -/
def chartShellSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    𝓢(CoordinateSpace (Module.finrank ℝ E), ℂ) :=
  let h := contDiff_and_hasCompactSupport_chartShellFun A i
  h.2.toSchwartzMap h.1

private theorem chartShellSchwartz_apply_eq (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartShellSchwartz A i y = ((exists_chartShellCutoff A i).choose y : ℂ) := by
  dsimp only [chartShellSchwartz]
  rw [HasCompactSupport.toSchwartzMap_toFun]
  rfl

theorem hasCompactSupport_chartShellSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport (chartShellSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) := by
  have hcs := (contDiff_and_hasCompactSupport_chartShellFun A i).2
  refine HasCompactSupport.of_support_subset_isCompact hcs (fun y hy ↦ ?_)
  rw [Function.mem_support, chartShellSchwartz_apply_eq] at hy
  exact subset_tsupport _ hy

theorem chartShellSchwartz_apply_eq_one_of_mem_shell (A : FixedPtAtlas I f U) (i : Fin A.m)
    {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ tsupport (chartCutoff0 A i) \ interior {z | chartCutoff0 A i z = 1}) :
    chartShellSchwartz A i y = 1 := by
  rw [chartShellSchwartz_apply_eq]
  have h1 : (exists_chartShellCutoff A i).choose y = 1 :=
    interior_subset ((exists_chartShellCutoff A i).choose_spec.2.2.2.1 hy)
  simp [h1]

theorem disjoint_tsupport_chartShellSchwartz_chartWeight (A : FixedPtAtlas I f U) (i : Fin A.m) :
    Disjoint (tsupport (chartShellSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ))
      (tsupport (A.chartWeight i)) := by
  rw [Set.disjoint_left]
  intro y hy
  have hts : tsupport (chartShellSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) ⊆
      tsupport (exists_chartShellCutoff A i).choose := by
    refine closure_mono fun z hz ↦ ?_
    rw [Function.mem_support, chartShellSchwartz_apply_eq] at hz
    exact Complex.ofReal_ne_zero.mp hz
  exact ((exists_chartShellCutoff A i).choose_spec.2.2.2.2 (hts hy)).1

variable [IsManifold I ∞ M]

private def chartGammaInvSqrtFun (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) : ℂ :=
  (ball 0 (A.radius i)).indicator (fun z ↦ ((A.chartWeight i z / A.density i z : ℝ) : ℂ)) y

private theorem contDiff_and_hasCompactSupport_chartGammaInvSqrtFun
    (A : FixedPtAtlas I f U) (i : Fin A.m) :
    ContDiff ℝ ∞ (chartGammaInvSqrtFun A i) ∧ HasCompactSupport (chartGammaInvSqrtFun A i) := by
  have hsupp_sub : Function.support (chartGammaInvSqrtFun A i) ⊆ tsupport (A.chartWeight i) := by
    intro y hy
    rw [Function.mem_support, chartGammaInvSqrtFun] at hy
    by_cases hyb : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hyb] at hy
      have hcw : A.chartWeight i y ≠ 0 := by
        intro h0; apply hy; simp [h0]
      exact subset_tsupport _ hcw
    · rw [Set.indicator_of_notMem hyb] at hy
      exact absurd rfl hy
  have hK_comp : IsCompact (tsupport (A.chartWeight i)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 (A.radius i)) (isClosed_tsupport _)
      ((A.tsupport_chartWeight_subset i).trans ball_subset_closedBall)
  have hcs : HasCompactSupport (chartGammaInvSqrtFun A i) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub
  have hsm : ContDiff ℝ ∞ (chartGammaInvSqrtFun A i) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyb : y ∈ ball 0 (A.radius i)
    · have hy2 : y ∈ ball 0 (2 * A.radius i) :=
        ball_subset_ball (by linarith [A.radius_pos i]) hyb
      have hdiv : ContDiffAt ℝ ∞ (fun z ↦ A.chartWeight i z / A.density i z) y :=
        (A.contDiff_chartWeight i).contDiffAt.div (A.contDiffAt_density hy2)
          (ne_of_gt (A.density_pos hy2))
      have hev : chartGammaInvSqrtFun A i =ᶠ[𝓝 y]
          fun z ↦ ((A.chartWeight i z / A.density i z : ℝ) : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
        exact Set.indicator_of_mem hz _
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hdiv).congr_of_eventuallyEq hev
    · have hy_not : y ∉ tsupport (A.chartWeight i) :=
        fun h ↦ hyb (A.tsupport_chartWeight_subset i h)
      have hev : chartGammaInvSqrtFun A i =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_not] with z hz
        by_contra hne
        exact hz (hsupp_sub (Function.mem_support.mpr hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hsm, hcs⟩

/-- Smooth compactly supported chart multiplier `m_i(y) = γ_i(csymm_i y) / √(density_i y)` on
`ball 0 (A.radius i)` and `0` outside. -/
def chartGammaInvSqrtSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    𝓢(CoordinateSpace (Module.finrank ℝ E), ℂ) :=
  let h := contDiff_and_hasCompactSupport_chartGammaInvSqrtFun A i
  h.2.toSchwartzMap h.1

@[simp]
theorem chartGammaInvSqrtSchwartz_apply (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartGammaInvSqrtSchwartz A i y =
      (ball 0 (A.radius i)).indicator
        (fun z ↦ ((A.γ i (A.csymm i z) / Real.sqrt (A.density i z) : ℝ) : ℂ)) y := by
  dsimp only [chartGammaInvSqrtSchwartz]
  rw [HasCompactSupport.toSchwartzMap_toFun, chartGammaInvSqrtFun]
  by_cases hyb : y ∈ ball 0 (A.radius i)
  · rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hyb, A.chartWeight_def,
      Set.indicator_of_mem hyb]
    have hy2 : y ∈ ball 0 (2 * A.radius i) := ball_subset_ball (by linarith [A.radius_pos i]) hyb
    have hpos : 0 < A.density i y := A.density_pos hy2
    have hsq_ne : Real.sqrt (A.density i y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    congr 1
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hpos.le]
  · rw [Set.indicator_of_notMem hyb, Set.indicator_of_notMem hyb]

theorem hasCompactSupport_chartGammaInvSqrtSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport
      (chartGammaInvSqrtSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) := by
  have hcs := (contDiff_and_hasCompactSupport_chartGammaInvSqrtFun A i).2
  refine HasCompactSupport.of_support_subset_isCompact hcs (fun y hy ↦ ?_)
  rw [Function.mem_support] at hy
  dsimp only [chartGammaInvSqrtSchwartz] at hy
  rw [HasCompactSupport.toSchwartzMap_toFun] at hy
  exact subset_tsupport _ hy

theorem tsupport_chartGammaInvSqrtSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartGammaInvSqrtSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) =
      tsupport (A.chartWeight i) := by
  refine congrArg closure (Set.ext fun y ↦ ?_)
  simp only [Function.mem_support, chartGammaInvSqrtSchwartz_apply, A.chartWeight_def]
  by_cases hyb : y ∈ ball 0 (A.radius i)
  · have hy2 : y ∈ ball 0 (2 * A.radius i) := ball_subset_ball (by linarith [A.radius_pos i]) hyb
    have hsq_ne : Real.sqrt (A.density i y) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (A.density_pos hy2))
    rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hyb]
    simp [hsq_ne]
  · rw [Set.indicator_of_notMem hyb, Set.indicator_of_notMem hyb]
    simp

theorem disjoint_tsupport_chartShell_chartGammaInvSqrt (A : FixedPtAtlas I f U) (i : Fin A.m) :
    Disjoint (tsupport (chartShellSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ))
      (tsupport (chartGammaInvSqrtSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ)) := by
  rw [tsupport_chartGammaInvSqrtSchwartz]
  exact disjoint_tsupport_chartShellSchwartz_chartWeight A i

theorem chartCutoff0_mul_chartGammaInvSqrtSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    ((chartCutoff0 A i y : ℝ) : ℂ) * chartGammaInvSqrtSchwartz A i y =
      chartGammaInvSqrtSchwartz A i y := by
  by_cases hy : y ∈ tsupport (A.chartWeight i)
  · have h1 : chartCutoff0 A i y = 1 :=
      interior_subset (tsupport_chartWeight_subset_interior_chartCutoff0 A i hy)
    simp [h1]
  · have h0 : chartGammaInvSqrtSchwartz A i y = 0 :=
      image_eq_zero_of_notMem_tsupport (by rwa [tsupport_chartGammaInvSqrtSchwartz])
    simp [h0]

omit [IsManifold I ∞ M] in
theorem chartCutoff0_fixChart_eq_one (A : FixedPtAtlas I f U) (p : {x : M // f x = x})
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (A.fixOuterRadius p)) :
    chartCutoff0 A (A.fixChart p) y = 1 := by
  have hy_rad : y ∈ ball 0 (A.radius (A.fixChart p)) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)) hy
  have hx_fb : A.csymm (A.fixChart p) y ∈ A.fixBall p := by
    rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
    exact ⟨y, hy, rfl⟩
  have hcw : A.chartWeight (A.fixChart p) y = 1 := by
    rw [A.chartWeight_def, Set.indicator_of_mem hy_rad, A.γ_fixChart_eq_one hx_fb,
      A.density_fixChart_eq_one hy, Real.sqrt_one, mul_one]
  exact interior_subset (tsupport_chartWeight_subset_interior_chartCutoff0 A (A.fixChart p)
    (subset_tsupport _ (by simp [hcw])))

omit [IsManifold I ∞ M] in
theorem chartCutoff1_fixChart_eq_one (A : FixedPtAtlas I f U) (p : {x : M // f x = x})
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (A.fixOuterRadius p)) :
    chartCutoff1 A (A.fixChart p) y = 1 :=
  interior_subset (tsupport_chartCutoff0_subset_interior_chartCutoff1 A (A.fixChart p)
    (subset_tsupport _ (by simp [chartCutoff0_fixChart_eq_one A p hy])))

theorem chartGammaInvSqrtSchwartz_fixChart_eq_one (A : FixedPtAtlas I f U)
    (p : {x : M // f x = x}) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (A.fixOuterRadius p)) :
    chartGammaInvSqrtSchwartz A (A.fixChart p) y = 1 := by
  have hy_rad : y ∈ ball 0 (A.radius (A.fixChart p)) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)) hy
  have hx_fb : A.csymm (A.fixChart p) y ∈ A.fixBall p := by
    rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
    exact ⟨y, hy, rfl⟩
  rw [chartGammaInvSqrtSchwartz_apply, Set.indicator_of_mem hy_rad, A.γ_fixChart_eq_one hx_fb,
    A.density_fixChart_eq_one hy, Real.sqrt_one, div_one, Complex.ofReal_one]

end ChartCutoffs

/-! ### Part 2: Single-Chart Global Lift `chartLiftGlobal` and Iterated `resolventStepOp` -/

section ChartLiftGlobal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Smooth real section built from an unweighted chart-`j` Schwartz function cut off by `A.η j`. -/
def sectionOfSingleChartComp (O : OrthoFrame A F V) (j : Fin A.m) (takeIm : Bool)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    Cₛ^∞⟮I; F, V⟯ :=
  let c : Fin (Module.finrank ℝ F) → M → ℝ := fun a x ↦
    (A.dom j).indicator (fun z ↦
      A.η j z * (if takeIm then ((u (A.cmap j z)).ofLp a).im
        else ((u (A.cmap j z)).ofLp a).re)) x
  have hsupp : ∀ a, tsupport (c a) ⊆ A.dom j := fun a ↦ by
    refine (closure_mono ?_).trans (tsupport_η_subset_dom A j)
    intro x hx
    rw [Function.mem_support] at hx ⊢
    dsimp only [c] at hx
    by_cases hxd : x ∈ A.dom j
    · rw [Set.indicator_of_mem hxd] at hx
      intro h0; apply hx; simp [h0]
    · rw [Set.indicator_of_notMem hxd] at hx
      exact absurd rfl hx
  have hsm : ∀ a, ∀ x ∈ A.bigDom j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c a) x := fun a x hx ↦ by
    by_cases hxd : x ∈ A.dom j
    · have hcm : ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (A.cmap j) x := by
        rw [A.cmap_eq]
        exact contMDiffAt_centeredChart I (A.bigDom_subset_source j hx)
      have hcoord_cd : ContDiff ℝ ∞
          (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
            if takeIm then ((u y).ofLp a).im else ((u y).ofLp a).re) := by
        let projCLM := (EuclideanSpace.proj a :
          EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ] ℂ).restrictScalars ℝ
        have hproj : ContDiff ℝ ∞
            (fun y : CoordinateSpace (Module.finrank ℝ E) ↦ (u y).ofLp a) :=
          projCLM.contDiff.comp (u.smooth ⊤)
        cases takeIm
        · exact Complex.reCLM.contDiff.comp hproj
        · exact Complex.imCLM.contDiff.comp hproj
      have hu_x : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ if takeIm then ((u (A.cmap j z)).ofLp a).im
            else ((u (A.cmap j z)).ofLp a).re) x :=
        (contMDiffAt_iff_contDiffAt.mpr hcoord_cd.contDiffAt).comp x hcm
      have hev : c a =ᶠ[𝓝 x] fun z ↦
          A.η j z * (if takeIm then ((u (A.cmap j z)).ofLp a).im
            else ((u (A.cmap j z)).ofLp a).re) := by
        filter_upwards [(A.isOpen_dom j).mem_nhds hxd] with z hz
        exact Set.indicator_of_mem hz _
      exact (((A.η j).contMDiff x).mul hu_x).congr_of_eventuallyEq hev
    · have hnot : x ∉ tsupport (A.η j : M → ℝ) := fun h ↦ hxd (tsupport_η_subset_dom A j h)
      have hev : c a =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        dsimp only [c]
        by_cases hzd : z ∈ A.dom j
        · rw [Set.indicator_of_mem hzd, show A.η j z = 0 from hz, zero_mul]
        · rw [Set.indicator_of_notMem hzd]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  ⟨fun x ↦ ∑ a : Fin (Module.finrank ℝ F), c a x • O.frame j x a,
    O.contMDiff_section_of_frameCoords hsm hsupp⟩

omit [CompactSpace M] [T2Space M] in
@[simp]
theorem sectionOfSingleChartComp_apply (O : OrthoFrame A F V) (j : Fin A.m) (takeIm : Bool)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))
    (x : M) :
    sectionOfSingleChartComp O j takeIm u x =
      ∑ a : Fin (Module.finrank ℝ F),
        ((A.dom j).indicator (fun z ↦
          A.η j z * (if takeIm then ((u (A.cmap j z)).ofLp a).im
            else ((u (A.cmap j z)).ofLp a).re)) x) • O.frame j x a := by rfl

/-- Complexified smooth global section reconstructed from a single unweighted chart-`j` Schwartz
function cut off by `A.η j`. -/
def sectionOfSingleChart (O : OrthoFrame A F V) (j : Fin A.m) :
    𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →ₗ[ℂ]
      ComplexPair (Cₛ^∞⟮I; F, V⟯) where
  toFun u := ⟨sectionOfSingleChartComp O j false u, sectionOfSingleChartComp O j true u⟩
  map_add' u v := by
    refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
    · simp only [ComplexPair.add_re, ContMDiffSection.coe_add, Pi.add_apply,
        sectionOfSingleChartComp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← add_smul]
      congr 1
      by_cases hx : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hx, Bool.false_eq_true, ↓reduceIte,
          add_apply, PiLp.add_apply, Complex.add_re, mul_add]
      · simp [Set.indicator_of_notMem hx]
    · simp only [ComplexPair.add_im, ContMDiffSection.coe_add, Pi.add_apply,
        sectionOfSingleChartComp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← add_smul]
      congr 1
      by_cases hx : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hx, ↓reduceIte,
          add_apply, PiLp.add_apply, Complex.add_im, mul_add]
      · simp [Set.indicator_of_notMem hx]
  map_smul' z u := by
    refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
    · simp only [RingHom.id_apply, ComplexPair.csmul_re, ContMDiffSection.coe_sub,
        ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply, sectionOfSingleChartComp_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      by_cases hx : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hx, Bool.false_eq_true, ↓reduceIte,
          smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re]
        ring
      · simp [Set.indicator_of_notMem hx]
    · simp only [RingHom.id_apply, ComplexPair.csmul_im, ContMDiffSection.coe_add,
        ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply, sectionOfSingleChartComp_apply,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      by_cases hx : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hx, Bool.false_eq_true, ↓reduceIte,
          smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_im]
        ring
      · simp [Set.indicator_of_notMem hx]

omit [CompactSpace M] [T2Space M] in
@[simp]
theorem sectionOfSingleChart_re (O : OrthoFrame A F V) (j : Fin A.m)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    (sectionOfSingleChart O j u).re = sectionOfSingleChartComp O j false u := by rfl

omit [CompactSpace M] [T2Space M] in
@[simp]
theorem sectionOfSingleChart_im (O : OrthoFrame A F V) (j : Fin A.m)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    (sectionOfSingleChart O j u).im = sectionOfSingleChartComp O j true u := by rfl

private def liftWeight (A : FixedPtAtlas I f U) (i j : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) : ℝ :=
  (A.overlap i j).indicator (fun z ↦
    A.γ i (A.csymm i z) * A.η j (A.csymm i z) * Real.sqrt (A.density i z)) y

private def liftTransMatCLM (O : OrthoFrame A F V) (i j : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (liftWeight A i j y : ℂ) •
    matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) y

private theorem contDiff_hasCompactSupport_tsupport_liftTransMatCLM
    (O : OrthoFrame A F V) (i j : Fin A.m) :
    ContDiff ℝ ∞ (liftTransMatCLM O i j) ∧
      HasCompactSupport (liftTransMatCLM O i j) ∧
      tsupport (liftTransMatCLM O i j) ⊆ (chartTransitionDiffeo A i j).source := by
  let K : Set (CoordinateSpace (Module.finrank ℝ E)) :=
    A.cmap i '' (tsupport (A.γ i : M → ℝ) ∩ tsupport (A.η j : M → ℝ))
  have hγ_dom : tsupport (A.γ i : M → ℝ) ⊆ A.dom i := by
    rw [A.dom_eq]
    exact A.tsupport_γ_subset i
  have hK_comp : IsCompact K := by
    dsimp only [K]
    rw [A.cmap_eq]
    exact ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((continuousOn_centeredChart I (A.center i)).mono
        (Set.inter_subset_left.trans (hγ_dom.trans (A.dom_subset_source i))))
  have hK_sub : K ⊆ A.overlap i j := by
    rintro _ ⟨x, ⟨hxγ, hxη⟩, rfl⟩
    have hxi : x ∈ A.dom i := hγ_dom hxγ
    have hxj : x ∈ A.bigDom j := A.dom_subset_bigDom j (tsupport_η_subset_dom A j hxη)
    rw [A.overlap_eq]
    refine ⟨A.cmap_mem_ball_of_mem_bigDom (A.dom_subset_bigDom i hxi), ?_⟩
    change A.csymm i (A.cmap i x) ∈ A.bigDom j
    rw [A.csymm_cmap (A.bigDom_subset_closedBigDom i (A.dom_subset_bigDom i hxi))]
    exact hxj
  have hsupp : Function.support (liftTransMatCLM O i j) ⊆ K := by
    intro y hy
    rw [Function.mem_support, liftTransMatCLM] at hy
    have hw : liftWeight A i j y ≠ 0 := fun h0 ↦ hy (by simp [h0])
    rw [liftWeight] at hw
    by_cases hyv : y ∈ A.overlap i j
    · rw [Set.indicator_of_mem hyv] at hw
      have hnum : A.γ i (A.csymm i y) * A.η j (A.csymm i y) ≠ 0 :=
        left_ne_zero_of_mul hw
      exact ⟨A.csymm i y, ⟨subset_tsupport _ (left_ne_zero_of_mul hnum),
        subset_tsupport _ (right_ne_zero_of_mul hnum)⟩,
        A.cmap_csymm (ball_subset_closedBall ((A.overlap_eq i j).subset hyv).1)⟩
    · rw [Set.indicator_of_notMem hyv] at hw
      exact absurd rfl hw
  have hcs : HasCompactSupport (liftTransMatCLM O i j) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp
  have hts : tsupport (liftTransMatCLM O i j) ⊆ (chartTransitionDiffeo A i j).source :=
    (closure_minimal hsupp hK_comp.isClosed).trans hK_sub
  have hsm : ContDiff ℝ ∞ (liftTransMatCLM O i j) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyv : y ∈ A.overlap i j
    · have hyv' := (A.overlap_eq i j).subset hyv
      have hy_ball : y ∈ ball 0 (2 * A.radius i) := hyv'.1
      have hx_i : A.csymm i y ∈ A.bigDom i := by
        rw [A.bigDom_eq, A.csymm_eq]; exact ⟨y, hy_ball, rfl⟩
      have hx_j : A.csymm i y ∈ A.bigDom j := hyv'.2
      have hcs_y : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y := by
        rw [A.csymm_eq]
        exact contMDiffAt_centeredChartSymm I isOpen_ball
          (fun _ hz ↦ A.target_subset_ball i hz) hy_ball
      have hγ_y : ContDiffAt ℝ ∞ (fun z ↦ A.γ i (A.csymm i z)) y :=
        contMDiffAt_iff_contDiffAt.mp (((A.γ i).contMDiff _).comp y hcs_y)
      have hη_y : ContDiffAt ℝ ∞ (fun z ↦ A.η j (A.csymm i z)) y :=
        contMDiffAt_iff_contDiffAt.mp (((A.η j).contMDiff _).comp y hcs_y)
      have hsq : ContDiffAt ℝ ∞ (fun z ↦ Real.sqrt (A.density i z)) y :=
        (Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hy_ball))).comp y
          (A.contDiffAt_density hy_ball)
      have hw_y : ContDiffAt ℝ ∞ (liftWeight A i j) y := by
        have hev : liftWeight A i j =ᶠ[𝓝 y] fun z ↦
            A.γ i (A.csymm i z) * A.η j (A.csymm i z) * Real.sqrt (A.density i z) := by
          filter_upwards [(A.isOpen_overlap i j).mem_nhds hyv] with z hz
          exact Set.indicator_of_mem hz _
        exact ((hγ_y.mul hη_y).mul hsq).congr_of_eventuallyEq hev
      have hmat_y : ContDiffAt ℝ ∞
          (matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b)) y := by
        let e1 := PiLp.continuousLinearEquiv 2 ℂ
          (fun _ : Fin (Module.finrank ℝ F) ↦ ℂ)
        let proj : Fin (Module.finrank ℝ F) →
            EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ] ℂ :=
          fun b ↦ ContinuousLinearMap.proj b ∘L e1.toContinuousLinearMap
        let single : Fin (Module.finrank ℝ F) →
            ℂ →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
          fun a ↦ (e1.symm : (Fin (Module.finrank ℝ F) → ℂ) →L[ℂ] _) ∘L
            ContinuousLinearMap.single ℂ (fun _ : Fin (Module.finrank ℝ F) ↦ ℂ) a
        have heq : matrixCLM (fun a b z ↦ O.transMat i j (A.csymm i z) a b) = fun z ↦
            ∑ a : Fin (Module.finrank ℝ F), ∑ b : Fin (Module.finrank ℝ F),
              ((O.transMat i j (A.csymm i z) a b : ℂ)) • ((single a).comp (proj b)) := by
          funext z; ext v a
          simp only [matrixCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            comp_apply, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, single, proj, e1,
            ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
            ContinuousLinearMap.single_apply, Pi.single_apply,
            ContinuousLinearMap.proj_apply, PiLp.continuousLinearEquiv_apply]
          symm
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Ne.symm hca]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [heq]
        refine ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ ?_
        have htm : ContDiffAt ℝ ∞ (fun z ↦ O.transMat i j (A.csymm i z) a b) y :=
          contMDiffAt_iff_contDiffAt.mp
            ((O.contMDiffAt_transMat hx_i hx_j a b).comp y hcs_y)
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y htm).smul contDiffAt_const
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hw_y).smul hmat_y
    · have hyK : y ∉ K := fun h ↦ hyv (hK_sub h)
      have hev : liftTransMatCLM O i j =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        by_contra hne
        exact hz (hsupp (Function.mem_support.mpr hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hsm, hcs, hts⟩

private theorem chartEmbed_sectionOfSingleChart (O : OrthoFrame A F V) (i j : Fin A.m)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    chartEmbed O (sectionOfSingleChart O j u) i =
      pullbackSchwartz (chartTransitionDiffeo A i j) (liftTransMatCLM O i j)
        (contDiff_hasCompactSupport_tsupport_liftTransMatCLM O i j).1
        (contDiff_hasCompactSupport_tsupport_liftTransMatCLM O i j).2.1
        (contDiff_hasCompactSupport_tsupport_liftTransMatCLM O i j).2.2 u := by
  ext y a
  rw [chartEmbed_apply_ofLp, pullbackSchwartz_apply, liftTransMatCLM, smul_apply, PiLp.smul_apply,
    smul_eq_mul, matrixCLM_apply]
  by_cases hyb : y ∈ ball 0 (A.radius i)
  · have hy2 : y ∈ ball 0 (2 * A.radius i) := ball_subset_ball (by linarith [A.radius_pos i]) hyb
    by_cases hxj : A.csymm i y ∈ A.dom j
    · have hyv : y ∈ A.overlap i j := by
        rw [A.overlap_eq]
        exact ⟨hy2, A.dom_subset_bigDom j hxj⟩
      rw [A.chartWeight_def, Set.indicator_of_mem hyb, liftWeight, Set.indicator_of_mem hyv]
      have hre : O.frameCoord i (A.csymm i y) a
            ((sectionOfSingleChart O j u).re (A.csymm i y)) =
          ∑ b : Fin (Module.finrank ℝ F),
            (A.η j (A.csymm i y) * ((u (A.transition i j y)).ofLp b).re) *
              O.transMat i j (A.csymm i y) a b := by
        simp only [sectionOfSingleChart_re, sectionOfSingleChartComp_apply, map_sum, map_smul,
          smul_eq_mul, Set.indicator_of_mem hxj, Bool.false_eq_true, ↓reduceIte, A.transition_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [O.frameCoord_def, O.transMat_def]
      have him : O.frameCoord i (A.csymm i y) a
            ((sectionOfSingleChart O j u).im (A.csymm i y)) =
          ∑ b : Fin (Module.finrank ℝ F),
            (A.η j (A.csymm i y) * ((u (A.transition i j y)).ofLp b).im) *
              O.transMat i j (A.csymm i y) a b := by
        simp only [sectionOfSingleChart_im, sectionOfSingleChartComp_apply, map_sum, map_smul,
          smul_eq_mul, Set.indicator_of_mem hxj, ↓reduceIte, A.transition_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [O.frameCoord_def, O.transMat_def]
      rw [hre, him]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change _ = _ * ((O.transMat i j (A.csymm i y) a b : ℂ) *
        (u (A.transition i j y)).ofLp b)
      conv_rhs => rw [← Complex.re_add_im ((u (A.transition i j y)).ofLp b)]
      ring
    · have hη0 : A.η j (A.csymm i y) = 0 := A.η_eq_zero_of_not_mem_dom hxj
      have hsec0 : (sectionOfSingleChart O j u).re (A.csymm i y) = 0 ∧
          (sectionOfSingleChart O j u).im (A.csymm i y) = 0 := by
        constructor <;> simp [Set.indicator_of_notMem hxj]
      rw [hsec0.1, hsec0.2, map_zero, liftWeight]
      by_cases hyv : y ∈ A.overlap i j
      · simp [Set.indicator_of_mem hyv, hη0]
      · simp [Set.indicator_of_notMem hyv]
  · have hcw0 : A.chartWeight i y = 0 := by
      rw [A.chartWeight_def, Set.indicator_of_notMem hyb]
    rw [hcw0, Complex.ofReal_zero, zero_mul, liftWeight]
    by_cases hyv : y ∈ A.overlap i j
    · have hnot : A.csymm i y ∉ A.dom i := by
        intro hmem
        have hcm : A.cmap i (A.csymm i y) ∈ ball 0 (A.radius i) :=
          A.cmap_mem_ball_of_mem_dom hmem
        rw [A.cmap_csymm (ball_subset_closedBall ((A.overlap_eq i j).subset hyv).1)] at hcm
        exact hyb hcm
      simp [Set.indicator_of_mem hyv, A.γ_eq_zero_of_not_mem_dom hnot]
    · simp [Set.indicator_of_notMem hyv]

private def chartLiftRaw (O : OrthoFrame A F V) (j : Fin A.m) (k : ℤ) :
    H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ]
      ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k :=
  chartTupleCLM fun i ↦
    let h := contDiff_hasCompactSupport_tsupport_liftTransMatCLM O i j
    pullbackSobolevInt (chartTransitionDiffeo A i j) (liftTransMatCLM O i j) h.1 h.2.1 h.2.2 k

private theorem chartLiftRaw_toBesselPotentialSpaceCLM (O : OrthoFrame A F V) (j : Fin A.m)
    (k : ℤ) (u : 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    chartLiftRaw O j k (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      chartEmbedSobolev O k (sectionOfSingleChart O j u) := by
  refine PiLp.ext fun i ↦ ?_
  dsimp only [chartLiftRaw]
  rw [chartTupleCLM_apply_ofLp, pullbackSobolevInt_toBesselPotentialSpaceCLM,
    chartEmbedSobolev_apply, chartSchwartzToSobolev_apply_ofLp,
    chartEmbed_sectionOfSingleChart]

/-- Bounded single-chart lifting operator `H^k(ℝⁿ, ℂ^r) →L[ℂ] GlobalSobolev O k` extending
`sectionOfSingleChart O j`. -/
def chartLiftGlobal (O : OrthoFrame A F V) (j : Fin A.m) (k : ℤ) :
    H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ] GlobalSobolev O k :=
  (chartLiftRaw O j k).codRestrict (GlobalSobolev O k) fun v ↦ by
    have hcl : IsClosed {w | chartLiftRaw O j k w ∈ GlobalSobolev O k} :=
      (isClosed_globalSobolev O k).preimage (chartLiftRaw O j k).continuous
    have hsub : range (SchwartzMap.toBesselPotentialSpaceCLM
        (E := CoordinateSpace (Module.finrank ℝ E))
        (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) (k : ℝ) 2) ⊆
        {w | chartLiftRaw O j k w ∈ GlobalSobolev O k} := by
      rintro _ ⟨u, rfl⟩
      change chartLiftRaw O j k (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) ∈
        GlobalSobolev O k
      rw [chartLiftRaw_toBesselPotentialSpaceCLM]
      exact (chartEmbedGlobal O k (sectionOfSingleChart O j u)).2
    have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
      (E := CoordinateSpace (Module.finrank ℝ E))
      (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) (k : ℝ)
      (p := (2 : ENNReal)) ENNReal.ofNat_ne_top
    exact (hdense.closure_eq ▸ closure_minimal hsub hcl) (Set.mem_univ v)

@[simp]
theorem chartLiftGlobal_toBesselPotentialSpaceCLM (O : OrthoFrame A F V) (j : Fin A.m) (k : ℤ)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    chartLiftGlobal O j k (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      chartEmbedGlobal O k (sectionOfSingleChart O j u) :=
  Subtype.ext (chartLiftRaw_toBesselPotentialSpaceCLM O j k u)

theorem globalInclusion_chartLiftGlobal (O : OrthoFrame A F V) (j : Fin A.m) {k₁ k₂ : ℤ}
    (hk : k₁ ≤ k₂) (v : H^{(k₂ : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    globalInclusion O hk (chartLiftGlobal O j k₂ v) =
      chartLiftGlobal O j k₁ (BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) v) := by
  have hclm : globalInclusion O hk ∘L chartLiftGlobal O j k₂ =
      chartLiftGlobal O j k₁ ∘L BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    simp
  exact congrArg (fun T ↦ T v) hclm

/-- Zero-order single-chart global lift on `H^{(0 : ℝ)}`. -/
def chartLiftGlobalZero (O : OrthoFrame A F V) (j : Fin A.m) :
    H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ] GlobalSobolev O 0 :=
  chartLiftGlobal O j 0 ∘L BesselPotentialSpace.inclusion (le_of_eq Int.cast_zero)

@[simp]
theorem chartLiftGlobalZero_toBesselPotentialSpaceCLM (O : OrthoFrame A F V) (j : Fin A.m)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    chartLiftGlobalZero O j (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      chartEmbedGlobal O 0 (sectionOfSingleChart O j u) := by
  simp [chartLiftGlobalZero]

/-- Zero-order chart projection `GlobalSobolev O 0 →L[ℂ] H^{(0 : ℝ)}`. -/
def chartProjZero (O : OrthoFrame A F V) (j : Fin A.m) :
    GlobalSobolev O 0 →L[ℂ]
      H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  BesselPotentialSpace.inclusion (le_of_eq Int.cast_zero.symm) ∘L
    chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 j ∘L
    (GlobalSobolev O 0).subtypeL

theorem chartProjZero_eq (O : OrthoFrame A F V) (j : Fin A.m) :
    chartProjZero O j =
      BesselPotentialSpace.inclusion (le_of_eq Int.cast_zero.symm) ∘L
        chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 j ∘L
        (GlobalSobolev O 0).subtypeL := by
  rfl

@[simp]
theorem chartProjZero_chartEmbedGlobal (O : OrthoFrame A F V) (j : Fin A.m)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartProjZero O j (chartEmbedGlobal O 0 s) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartEmbed O s j) := by
  simp [chartProjZero, chartEmbedSobolev_apply]

/-- Partition-of-unity reproduction of any `u : GlobalSobolev O 0` from its chart slots via
`chartLiftGlobalZero`, `chartGammaInvSqrtSchwartz`, and `chartProjZero`. -/
theorem sum_chartLiftGlobalZero_gammaInvSqrt (O : OrthoFrame A F V) (u : GlobalSobolev O 0) :
    ∑ j : Fin A.m,
        chartLiftGlobalZero O j
          (BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A j)
            (chartProjZero O j u)) =
      u := by
  have hclm :
      (∑ j : Fin A.m,
        chartLiftGlobalZero O j ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A j) ∘L
          chartProjZero O j) = ContinuousLinearMap.id ℂ (GlobalSobolev O 0) := by
    refine globalSobolev_clm_ext O fun s ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, comp_apply, chartProjZero_chartEmbedGlobal,
      ContinuousLinearMap.id_apply]
    have hsm : ∀ j : Fin A.m,
        BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A j)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartEmbed O s j)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A j : _ → ℂ) (chartEmbed O s j)) :=
      fun j ↦ by
        refine BesselPotentialSpace.ext ?_
        simp only [BesselPotentialSpace.toDistr_smulLeftCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    simp_rw [hsm, chartLiftGlobalZero_toBesselPotentialSpaceCLM, ← map_sum]
    congr 1
    have hcomp : ∀ (takeIm : Bool) (x : M),
        (∑ j : Fin A.m, sectionOfSingleChartComp O j takeIm
          (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A j : _ → ℂ)
            (chartEmbed O s j))) x =
          if takeIm then s.im x else s.re x := by
      intro takeIm x
      rw [ContMDiffSection.sum_apply]
      have hterm : ∀ j : Fin A.m,
          sectionOfSingleChartComp O j takeIm
            (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A j : _ → ℂ)
              (chartEmbed O s j)) x =
            ((A.γ j x) ^ 2 : ℝ) • (if takeIm then s.im x else s.re x) := fun j ↦ by
        rw [sectionOfSingleChartComp_apply]
        by_cases hxd : x ∈ A.dom j
        · have hy : A.cmap j x ∈ ball 0 (A.radius j) := A.cmap_mem_ball_of_mem_dom hxd
          have hy2 : A.cmap j x ∈ ball 0 (2 * A.radius j) :=
            ball_subset_ball (by linarith [A.radius_pos j]) hy
          have hcs : A.csymm j (A.cmap j x) = x :=
            A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hxd))
          have hsq_ne : Real.sqrt (A.density j (A.cmap j x)) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (A.density_pos hy2))
          have hcoef : ∀ a : Fin (Module.finrank ℝ F),
              (A.dom j).indicator (fun z ↦
                A.η j z * (if takeIm then
                  ((SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A j : _ → ℂ)
                    (chartEmbed O s j) (A.cmap j z)).ofLp a).im
                else
                  ((SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A j : _ → ℂ)
                    (chartEmbed O s j) (A.cmap j z)).ofLp a).re)) x =
              (A.γ j x) ^ 2 * O.frameCoord j x a (if takeIm then s.im x else s.re x) := fun a ↦ by
            rw [Set.indicator_of_mem hxd,
              SchwartzMap.smulLeftCLM_apply_apply
                (chartGammaInvSqrtSchwartz A j).hasTemperateGrowth,
              PiLp.smul_apply, smul_eq_mul, chartGammaInvSqrtSchwartz_apply,
              Set.indicator_of_mem hy, chartEmbed_apply_ofLp, A.chartWeight_def,
              Set.indicator_of_mem hy, hcs]
            have hprod : ((A.γ j x / Real.sqrt (A.density j (A.cmap j x)) : ℝ) : ℂ) *
                (((A.γ j x * Real.sqrt (A.density j (A.cmap j x)) : ℝ) : ℂ) *
                  ((O.frameCoord j x a (s.re x) : ℂ) +
                    Complex.I * (O.frameCoord j x a (s.im x) : ℂ))) =
                (((A.γ j x) ^ 2 : ℝ) : ℂ) *
                  ((O.frameCoord j x a (s.re x) : ℂ) +
                    Complex.I * (O.frameCoord j x a (s.im x) : ℂ)) := by
              rw [← mul_assoc, ← Complex.ofReal_mul]
              congr 2
              field_simp [hsq_ne]
            rw [hprod]
            cases takeIm
            · simp only [Bool.false_eq_true, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero,
                sub_zero, add_zero, zero_mul]
              calc A.η j x * ((A.γ j x) ^ 2 * O.frameCoord j x a (s.re x))
                  = (A.η j x * A.γ j x) * A.γ j x * O.frameCoord j x a (s.re x) := by ring
                _ = (A.γ j x) ^ 2 * O.frameCoord j x a (s.re x) := by rw [A.η_mul_γ]; ring
            · simp only [↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
                add_zero, zero_add, one_mul]
              calc A.η j x * ((A.γ j x) ^ 2 * O.frameCoord j x a (s.im x))
                  = (A.η j x * A.γ j x) * A.γ j x * O.frameCoord j x a (s.im x) := by ring
                _ = (A.γ j x) ^ 2 * O.frameCoord j x a (s.im x) := by rw [A.η_mul_γ]; ring
          simp_rw [hcoef, mul_smul, ← Finset.smul_sum,
            O.sum_frameCoord_smul_frame (A.dom_subset_bigDom j hxd)]
        · simp [Set.indicator_of_notMem hxd, A.γ_eq_zero_of_not_mem_dom hxd]
      simp_rw [hterm, ← Finset.sum_smul, A.sum_γ_sq x, one_smul]
    let reLM : ComplexPair (Cₛ^∞⟮I; F, V⟯) →+ Cₛ^∞⟮I; F, V⟯ :=
      { toFun := ComplexPair.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let imLM : ComplexPair (Cₛ^∞⟮I; F, V⟯) →+ Cₛ^∞⟮I; F, V⟯ :=
      { toFun := ComplexPair.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
    · change (reLM _) x = s.re x
      rw [map_sum]
      simpa only [reLM, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sectionOfSingleChart_re,
        Bool.false_eq_true, ↓reduceIte] using hcomp false x
    · change (imLM _) x = s.im x
      rw [map_sum]
      simpa only [imLM, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sectionOfSingleChart_im,
        ↓reduceIte] using hcomp true x
  simpa only [FunLike.coe_sum, Finset.sum_apply, comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun T : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0 ↦ T u) hclm

/-- Transition matrix appearing when evaluating `evRecover O hk l z` on `chartLiftGlobal O j k`. -/
def evalLiftMatCLM (O : OrthoFrame A F V) (l j : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (A.overlap l j).indicator (fun y ↦
    ((A.η l (A.csymm l y) * A.η j (A.csymm l y) : ℝ) : ℂ) •
      matrixCLM (fun a b w ↦ O.transMat l j (A.csymm l w) a b) y) z

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem evalLiftMatCLM_eq (O : OrthoFrame A F V) (l j : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) :
    evalLiftMatCLM O l j z =
      (A.overlap l j).indicator (fun y ↦
        ((A.η l (A.csymm l y) * A.η j (A.csymm l y) : ℝ) : ℂ) •
          matrixCLM (fun a b w ↦ O.transMat l j (A.csymm l w) a b) y) z := by
  rfl

theorem evRecover_chartLiftGlobal (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (l j : Fin A.m) (z : CoordinateSpace (Module.finrank ℝ E))
    (v : H^{(k : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    evRecover O hk l z (chartLiftGlobal O j k v) =
      evalLiftMatCLM O l j z (besselToC0 hk v (A.transition l j z)) := by
  have hclm : evRecover O hk l z ∘L chartLiftGlobal O j k =
      evalLiftMatCLM O l j z ∘L c0EvalCLM (A.transition l j z) ∘L besselToC0 hk := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    simp only [comp_apply, chartLiftGlobal_toBesselPotentialSpaceCLM, evRecover_chartEmbedGlobal,
      c0EvalCLM_apply, besselToC0_toBesselPotentialSpaceCLM]
    refine PiLp.ext fun a ↦ ?_
    rw [chartPullSchwartz_apply_ofLp, chartPullSection_apply, chartPullSection_apply]
    by_cases hzb : z ∈ ball 0 (A.radius l)
    · have hz2 : z ∈ ball 0 (2 * A.radius l) := ball_subset_ball (by linarith [A.radius_pos l]) hzb
      by_cases hxj : A.csymm l z ∈ A.dom j
      · have hzv : z ∈ A.overlap l j := by
          rw [A.overlap_eq]
          exact ⟨hz2, A.dom_subset_bigDom j hxj⟩
        rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzb, evalLiftMatCLM,
          Set.indicator_of_mem hzv, smul_apply, PiLp.smul_apply, smul_eq_mul, matrixCLM_apply]
        have hre : O.frameCoord l (A.csymm l z) a
              ((sectionOfSingleChart O j u).re (A.csymm l z)) =
            ∑ b : Fin (Module.finrank ℝ F),
              (A.η j (A.csymm l z) * ((u (A.transition l j z)).ofLp b).re) *
                O.transMat l j (A.csymm l z) a b := by
          simp only [sectionOfSingleChart_re, sectionOfSingleChartComp_apply, map_sum, map_smul,
            smul_eq_mul, Set.indicator_of_mem hxj, Bool.false_eq_true, ↓reduceIte,
            A.transition_apply]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [O.frameCoord_def, O.transMat_def]
        have him : O.frameCoord l (A.csymm l z) a
              ((sectionOfSingleChart O j u).im (A.csymm l z)) =
            ∑ b : Fin (Module.finrank ℝ F),
              (A.η j (A.csymm l z) * ((u (A.transition l j z)).ofLp b).im) *
                O.transMat l j (A.csymm l z) a b := by
          simp only [sectionOfSingleChart_im, sectionOfSingleChartComp_apply, map_sum, map_smul,
            smul_eq_mul, Set.indicator_of_mem hxj, ↓reduceIte, A.transition_apply]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [O.frameCoord_def, O.transMat_def]
        rw [hre, him]
        simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        conv_rhs => rw [← Complex.re_add_im ((u (A.transition l j z)).ofLp b)]
        ring
      · have hη0 : A.η j (A.csymm l z) = 0 := A.η_eq_zero_of_not_mem_dom hxj
        have hsec0 : (sectionOfSingleChart O j u).re (A.csymm l z) = 0 ∧
            (sectionOfSingleChart O j u).im (A.csymm l z) = 0 := by
          constructor <;> simp [Set.indicator_of_notMem hxj]
        rw [Set.indicator_of_mem hzb, Set.indicator_of_mem hzb, hsec0.1, hsec0.2,
          map_zero, evalLiftMatCLM]
        by_cases hzv : z ∈ A.overlap l j
        · simp [Set.indicator_of_mem hzv, hη0]
        · simp [Set.indicator_of_notMem hzv]
    · rw [Set.indicator_of_notMem hzb, Set.indicator_of_notMem hzb, evalLiftMatCLM]
      by_cases hzv : z ∈ A.overlap l j
      · have hnot : A.csymm l z ∉ A.dom l := by
          intro hmem
          have hcm : A.cmap l (A.csymm l z) ∈ ball 0 (A.radius l) :=
            A.cmap_mem_ball_of_mem_dom hmem
          rw [A.cmap_csymm (ball_subset_closedBall ((A.overlap_eq l j).subset hzv).1)] at hcm
          exact hzb hcm
        simp [Set.indicator_of_mem hzv, A.η_eq_zero_of_not_mem_dom hnot]
      · simp [Set.indicator_of_notMem hzv]
  simpa only [comp_apply, c0EvalCLM_apply] using congrArg (fun T ↦ T v) hclm

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem evalLiftMatCLM_self_eq_id (O : OrthoFrame A F V) (j : Fin A.m)
    {z : CoordinateSpace (Module.finrank ℝ E)} (hz : z ∈ ball 0 (A.radius j))
    (hη : A.η j (A.csymm j z) = 1) :
    evalLiftMatCLM O j j z = ContinuousLinearMap.id ℂ _ := by
  have hz2 : z ∈ ball 0 (2 * A.radius j) := ball_subset_ball (by linarith [A.radius_pos j]) hz
  have hx : A.csymm j z ∈ A.bigDom j := by
    rw [A.bigDom_eq, A.csymm_eq]; exact ⟨z, hz2, rfl⟩
  have hzv : z ∈ A.overlap j j := by rw [A.overlap_eq]; exact ⟨hz2, hx⟩
  ext v a
  rw [evalLiftMatCLM, Set.indicator_of_mem hzv, hη, mul_one, Complex.ofReal_one, one_smul,
    matrixCLM_apply, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single a]
  · simp [O.transMat_self hx]
  · intro b _ hba
    have h0 : O.transMat j j (A.csymm j z) a b = 0 := by
      rw [O.transMat_self hx, Matrix.one_apply_ne (Ne.symm hba)]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ a) h

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem evalLiftMatCLM_fixChart_eq_zero_of_ne (O : OrthoFrame A F V) (p : {x : M // f x = x})
    {j : Fin A.m} (hj : j ≠ A.fixChart p) {z : CoordinateSpace (Module.finrank ℝ E)}
    (hz : z ∈ ball 0 (A.fixOuterRadius p)) :
    evalLiftMatCLM O (A.fixChart p) j z = 0 := by
  have hx_fb : A.csymm (A.fixChart p) z ∈ A.fixBall p := by
    rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]; exact ⟨z, hz, rfl⟩
  have hnot : z ∉ A.overlap (A.fixChart p) j := fun h ↦
    Set.disjoint_left.mp (A.disjoint_bigDom_fixBall p j hj)
      ((A.bigDom_eq j).subset ((A.overlap_eq _ _).subset h).2)
      ((A.fixBall_eq p).subset hx_fb)
  rw [evalLiftMatCLM, Set.indicator_of_notMem hnot]

/-- Iterated `M`-fold composition of `resolventStepOp` from `GlobalSobolev O (2d M)` to
`GlobalSobolev O 0`. -/
def iterResolventStepOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) :
    (M : ℕ) → GlobalSobolev O (((d + d) * M : ℕ) : ℤ) →L[ℂ] GlobalSobolev O 0
  | 0 => ContinuousLinearMap.id ℂ _
  | M + 1 =>
    iterResolventStepOp O L ε M ∘L
      resolventStepOp O L ε ((d + d) * M) ∘L
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_eq (by ring)))

/-- Exact left-inverse identity: `resolventPowLift ... M ∘L iterResolventStepOp ... M = id`. -/
theorem resolventPowLift_comp_iterResolventStepOp [BoundarylessManifold I M]
    (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M ∘L iterResolventStepOp O L ε M =
      ContinuousLinearMap.id ℂ _ := by
  induction M with
  | zero =>
    ext u; simp [iterResolventStepOp, resolventPowLift_zero]
  | succ M ih =>
    ext1 u
    dsimp only [iterResolventStepOp]
    simp only [comp_apply, ContinuousLinearMap.id_apply]
    rw [resolventPowLift_succ]
    simp only [comp_apply]
    have hih := congrArg (fun T ↦ T (resolventStepOp O L ε ((d + d) * M)
      (globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_eq (by ring))) u))) ih
    simp only [comp_apply, ContinuousLinearMap.id_apply] at hih
    rw [hih, ← resolventStepEquiv_apply O L hL_pos hL_symm hL_nonneg hd hε,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      globalInclusion_comp, globalInclusion_self]

/-- On Schwartz functions, `a.quantizeSobolev` agrees with `a.quantizeUniformCLM`. -/
theorem quantizeSobolev_toBesselPotentialSpaceCLM_eq {n : ℕ} {V' W' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
    {m : ℝ} (a : Symbol n V' W' m) (ha : a.HasCompactSpatialSupport) (s : ℝ)
    (u : 𝓢(CoordinateSpace n, V')) :
    a.quantizeSobolev ha s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (a.quantizeUniformCLM ha.isUniform u) := by
  refine BesselPotentialSpace.ext ?_
  ext φ
  rw [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    (SchwartzMap.toTemperedDistributionCLM_apply_apply volume _ φ).symm
  simp [Symbol.quantizeUniformCLM_apply]

private theorem sectionOfSingleChart_localExtOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (j : Fin A.m) (ε : ℝ)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))
    (hu : tsupport (u : CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆ {y | chartCutoff1 A j y = 1}) :
    sectionOfSingleChart O j
        (PaperLib.localExtOp (localCoeffCLM O O L j) (contDiff_localCoeffCLM O O L j)
          (contDiff_chartCutoff1 A j) d (hasCompactSupport_chartCutoff1 A j) ε u) =
      sectionOfSingleChart O j u +
        ((ε ^ (2 * d) : ℝ) : ℂ) • ComplexPair.map L.1 (sectionOfSingleChart O j u) := by
  let s := sectionOfSingleChart O j u
  have hu_ts1 : tsupport (u : CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆ tsupport (chartCutoff1 A j) :=
    hu.trans fun y hy ↦ subset_tsupport _ (by simp [Set.mem_ofPred.mp hy])
  have hpull_ζ : chartPullSchwartz O j (A.ζ j) (tsupport_ζ_subset_dom A j) s = u := by
    ext y a
    rw [chartPullSchwartz_apply_ofLp, chartPullSection_apply, chartPullSection_apply]
    by_cases hy : y ∈ tsupport (u : CoordinateSpace (Module.finrank ℝ E) →
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
    · have hκ1 := tsupport_chartCutoff1_subset A j (hu_ts1 hy)
      have hyb : y ∈ ball 0 (A.radius j) := hκ1.1
      have hη1 : A.η j (A.csymm j y) = 1 := hκ1.2
      have hζ1 : A.ζ j (A.csymm j y) = 1 := by
        have h := A.ζ_mul_η j (A.csymm j y); rw [hη1, mul_one] at h; exact h
      have hxd : A.csymm j y ∈ A.dom j := by
        rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y, hyb, rfl⟩
      have hx2 : A.csymm j y ∈ A.bigDom j := A.dom_subset_bigDom j hxd
      have hcm : A.cmap j (A.csymm j y) = y :=
        A.cmap_csymm (ball_subset_closedBall (ball_subset_ball (by linarith [A.radius_pos j]) hyb))
      rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hyb, hζ1, one_mul, one_mul]
      have hre : O.frameCoord j (A.csymm j y) a (s.re (A.csymm j y)) = ((u y).ofLp a).re := by
        simp only [s, sectionOfSingleChart_re, sectionOfSingleChartComp_apply, map_sum, map_smul,
          smul_eq_mul, Set.indicator_of_mem hxd, hη1, one_mul, hcm, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp [O.frameCoord_def, O.frame_orthonormal j _ hx2 a a]
        · intro b _ hba
          simp [O.frameCoord_def, O.frame_orthonormal j _ hx2 a b, hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have him : O.frameCoord j (A.csymm j y) a (s.im (A.csymm j y)) = ((u y).ofLp a).im := by
        simp only [s, sectionOfSingleChart_im, sectionOfSingleChartComp_apply, map_sum, map_smul,
          smul_eq_mul, Set.indicator_of_mem hxd, hη1, one_mul, hcm, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp [O.frameCoord_def, O.frame_orthonormal j _ hx2 a a]
        · intro b _ hba
          simp [O.frameCoord_def, O.frame_orthonormal j _ hx2 a b, hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
    · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hu0, PiLp.zero_apply]
      by_cases hyb : y ∈ ball 0 (A.radius j)
      · have hxd : A.csymm j y ∈ A.dom j := by
          rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y, hyb, rfl⟩
        have hcm : A.cmap j (A.csymm j y) = y :=
          A.cmap_csymm (ball_subset_closedBall
            (ball_subset_ball (by linarith [A.radius_pos j]) hyb))
        have hs0 : s.re (A.csymm j y) = 0 ∧ s.im (A.csymm j y) = 0 := by
          constructor <;> simp [s, Set.indicator_of_mem hxd, hcm, hu0]
        simp [Set.indicator_of_mem hyb, hs0.1, hs0.2]
      · simp [Set.indicator_of_notMem hyb]
  have hlocal_eq :
      PaperLib.localExtOp (localCoeffCLM O O L j) (contDiff_localCoeffCLM O O L j)
          (contDiff_chartCutoff1 A j) d (hasCompactSupport_chartCutoff1 A j) ε u =
        u + ((ε ^ (2 * d) : ℝ) : ℂ) •
          chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j) (ComplexPair.map L.1 s) := by
    refine SchwartzMap.ext fun y ↦ ?_
    rw [PaperLib.localExtOp_eq_of_tsupport_subset (localCoeffCLM O O L j)
      (contDiff_localCoeffCLM O O L j) (contDiff_chartCutoff1 A j) d
      (hasCompactSupport_chartCutoff1 A j) ε u hu y,
      ← quantizeSchwartzValue_localOpSymbol O O L j u y, add_apply, smul_apply]
    congr 2
    let k₀ : ℤ := (((Module.finrank ℝ E + 1) + (d + d) : ℕ) : ℤ)
    have hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
        2 * ((k₀ : ℝ) - ((d + d : ℕ) : ℝ)) := by
      rw [finrank_euclideanSpace_fin]; dsimp only [k₀]; push_cast; linarith
    have hq := quantizeSobolev_localOpSymbol_chartPullSchwartz O O L j k₀ s
    rw [hpull_ζ, quantizeSobolev_toBesselPotentialSpaceCLM_eq] at hq
    have hpt := congrArg (fun v ↦ besselToC0 hk v y) hq
    simpa only [besselToC0_toBesselPotentialSpaceCLM, Symbol.quantizeUniformCLM_apply] using hpt
  rw [hlocal_eq, map_add, map_smul]
  congr 1
  congr 1
  -- Show `sectionOfSingleChart O j (chartPullSchwartz O j (A.η j) (L s)) = L s`.
  let K_M : Set M := A.csymm j '' tsupport (chartCutoff1 A j)
  have hKM_comp : IsCompact K_M := by
    dsimp only [K_M]
    rw [A.csymm_eq]
    exact (hasCompactSupport_chartCutoff1 A j).image_of_continuousOn
      ((continuousOn_centeredChartSymm I (fun _ hz ↦ A.target_subset_ball j hz)).mono
        ((tsupport_chartCutoff1_subset A j).trans
          (fun _ h ↦ ball_subset_ball (by linarith [A.radius_pos j]) h.1)))
  have hcomp_eq : ∀ (takeIm : Bool) (x : M),
      sectionOfSingleChartComp O j takeIm
        (chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j) (ComplexPair.map L.1 s)) x =
        if takeIm then (L.1 s.im) x else (L.1 s.re) x := by
    intro takeIm x
    by_cases hxK : x ∈ K_M
    · rcases hxK with ⟨y, hy, rfl⟩
      have hκ1 := tsupport_chartCutoff1_subset A j hy
      have hyb : y ∈ ball 0 (A.radius j) := hκ1.1
      have hη1 : A.η j (A.csymm j y) = 1 := hκ1.2
      have hxd : A.csymm j y ∈ A.dom j := by
        rw [A.dom_eq, ← A.csymm_eq]; exact ⟨y, hyb, rfl⟩
      have hx2 : A.csymm j y ∈ A.bigDom j := A.dom_subset_bigDom j hxd
      have hcm : A.cmap j (A.csymm j y) = y :=
        A.cmap_csymm (ball_subset_closedBall (ball_subset_ball (by linarith [A.radius_pos j]) hyb))
      rw [sectionOfSingleChartComp_apply]
      have hcoef : ∀ a : Fin (Module.finrank ℝ F),
          (A.dom j).indicator (fun z ↦
            A.η j z * (if takeIm then
              ((chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j)
                (ComplexPair.map L.1 s) (A.cmap j z)).ofLp a).im
            else
              ((chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j)
                (ComplexPair.map L.1 s) (A.cmap j z)).ofLp a).re)) (A.csymm j y) =
          O.frameCoord j (A.csymm j y) a
            (if takeIm then L.1 s.im (A.csymm j y) else L.1 s.re (A.csymm j y)) := fun a ↦ by
        rw [Set.indicator_of_mem hxd, hη1, one_mul, hcm, chartPullSchwartz_apply_ofLp,
          chartPullSection_apply, chartPullSection_apply, Set.indicator_of_mem hyb,
          Set.indicator_of_mem hyb, hη1, one_mul, one_mul, ComplexPair.map_re, ComplexPair.map_im]
        cases takeIm <;> simp
      simp_rw [hcoef]
      exact O.sum_frameCoord_smul_frame hx2 _
    · have hs_ev : ∀ᶠ z in 𝓝 x, s.re z = 0 ∧ s.im z = 0 := by
        filter_upwards [hKM_comp.isClosed.isOpen_compl.mem_nhds hxK] with z hz
        by_cases hzd : z ∈ A.dom j
        · have hnot : A.cmap j z ∉ tsupport (u : CoordinateSpace (Module.finrank ℝ E) →
              EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) := by
            intro hmem
            apply hz
            refine ⟨A.cmap j z, hu_ts1 hmem, ?_⟩
            exact A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hzd))
          have hu0 : u (A.cmap j z) = 0 := image_eq_zero_of_notMem_tsupport hnot
          constructor <;> simp [s, Set.indicator_of_mem hzd, hu0]
        · constructor <;> simp [s, Set.indicator_of_notMem hzd]
      have hLre0 : L.1 s.re x = 0 :=
        differentialOperator_apply_eq_zero_of_eventuallyEq_zero L (hs_ev.mono fun _ h ↦ h.1)
      have hLim0 : L.1 s.im x = 0 :=
        differentialOperator_apply_eq_zero_of_eventuallyEq_zero L (hs_ev.mono fun _ h ↦ h.2)
      rw [sectionOfSingleChartComp_apply]
      have hzero_term : ∀ a : Fin (Module.finrank ℝ F),
          (A.dom j).indicator (fun z ↦
            A.η j z * (if takeIm then
              ((chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j)
                (ComplexPair.map L.1 s) (A.cmap j z)).ofLp a).im
            else
              ((chartPullSchwartz O j (A.η j) (tsupport_η_subset_dom A j)
                (ComplexPair.map L.1 s) (A.cmap j z)).ofLp a).re)) x = 0 := fun a ↦ by
        by_cases hxd : x ∈ A.dom j
        · have hyb : A.cmap j x ∈ ball 0 (A.radius j) := A.cmap_mem_ball_of_mem_dom hxd
          have hcs : A.csymm j (A.cmap j x) = x :=
            A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hxd))
          rw [Set.indicator_of_mem hxd, chartPullSchwartz_apply_ofLp, chartPullSection_apply,
            chartPullSection_apply, Set.indicator_of_mem hyb, Set.indicator_of_mem hyb, hcs,
            ComplexPair.map_re, ComplexPair.map_im, hLre0, hLim0]
          cases takeIm <;> simp
        · exact Set.indicator_of_notMem hxd _
      simp_rw [hzero_term]
      cases takeIm <;> simp [hLre0, hLim0]
  refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
  · simpa only [s, sectionOfSingleChart_re, ComplexPair.map_re, Bool.false_eq_true, ↓reduceIte]
      using hcomp_eq false x
  · simpa only [s, sectionOfSingleChart_im, ComplexPair.map_im, ↓reduceIte] using hcomp_eq true x

/-- Intertwining of `iterResolventStepOp O L ε M` with `(PaperLib.localExtOp ... ε)^[M]` through
`chartLiftGlobal O j` on Schwartz functions supported inside `{y | chartCutoff1 A j y = 1}`. -/
theorem iterResolventStepOp_chartLiftGlobal_of_tsupport_subset (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (j : Fin A.m) (ε : ℝ) (M : ℕ)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))
    (hu : tsupport (u : CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆ {y | chartCutoff1 A j y = 1}) :
    iterResolventStepOp O L ε M
        (chartLiftGlobal O j (((d + d) * M : ℕ) : ℤ)
          (SchwartzMap.toBesselPotentialSpaceCLM ((((d + d) * M : ℕ) : ℤ) : ℝ) 2 u)) =
      chartLiftGlobalZero O j
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (((PaperLib.localExtOp (localCoeffCLM O O L j) (contDiff_localCoeffCLM O O L j)
            (contDiff_chartCutoff1 A j) d (hasCompactSupport_chartCutoff1 A j) ε)^[M]) u)) := by
  induction M generalizing u with
  | zero =>
    simp [iterResolventStepOp]
  | succ M ih =>
    dsimp only [iterResolventStepOp]
    simp only [comp_apply]
    rw [globalInclusion_chartLiftGlobal, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      chartLiftGlobal_toBesselPotentialSpaceCLM, resolventStepOp_chartEmbedGlobal,
      ← sectionOfSingleChart_localExtOp O L j ε u hu,
      ← chartLiftGlobal_toBesselPotentialSpaceCLM]
    have hu' : tsupport (PaperLib.localExtOp (localCoeffCLM O O L j)
          (contDiff_localCoeffCLM O O L j) (contDiff_chartCutoff1 A j) d
          (hasCompactSupport_chartCutoff1 A j) ε u :
        CoordinateSpace (Module.finrank ℝ E) → EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆
        {y | chartCutoff1 A j y = 1} :=
      (PaperLib.tsupport_localExtOp_subset (localCoeffCLM O O L j)
        (contDiff_localCoeffCLM O O L j) (contDiff_chartCutoff1 A j) d
        (hasCompactSupport_chartCutoff1 A j) ε u).trans hu
    rw [ih _ hu', ← Function.iterate_succ_apply]

end ChartLiftGlobal

end

end

end TauCeti
