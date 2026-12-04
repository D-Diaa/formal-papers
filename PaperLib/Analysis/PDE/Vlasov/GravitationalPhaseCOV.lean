module

public import PaperLib.Analysis.PDE.Vlasov.GravitationalExitTimes
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Phase-Space and Boundary Change-of-Variables Formulas for Gravitational Characteristics

This module establishes the backward phase-space, forward phase-space, and boundary-to-boundary
change-of-variables formulas for gravitational characteristics in the horizontally-periodic upper
half-space `𝕋² × (0, ∞)`, for both `ENNReal`-valued (`lintegral`) and `ℝ`-valued Bochner
(`integral`) integrands.

## Main declarations

- `KineticTransport.lt_gravBackwardExitTime_iff`,
  `KineticTransport.lt_gravForwardExitTime_iff`,
  `KineticTransport.gravBackwardExit_gravChar_neg_eq`,
  `KineticTransport.gravBackwardExit_gravChar_pos_eq`
- `KineticTransport.gravBackwardCOV_lintegral`,
  `KineticTransport.gravBackwardCOV_integral`,
  `KineticTransport.gravForwardCOV_lintegral`,
  `KineticTransport.gravForwardCOV_integral`
- `KineticTransport.gravBdryCOV_outgoing_lintegral`,
  `KineticTransport.gravBdryCOV_outgoing_integral`,
  `KineticTransport.gravBdryCOV_incoming_lintegral`,
  `KineticTransport.gravBdryCOV_incoming_integral`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Real

namespace KineticTransport

variable {g ϱ₁ ϱ₂ ϱ₃ : ℝ} {φ : Pos3 → ℝ}

/-! ### 1. Exit-Time Characterization and Trajectory Shifts -/

/-- For `x 2 ≥ 0` and `s > 0`, the backward exit time exceeds `s` if and only if the third
coordinate along the backward characteristic at `-s` is strictly positive. -/
theorem lt_gravBackwardExitTime_iff (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} (hx : 0 ≤ x 2) (v : Vel3) {s : ℝ} (hs : 0 < s) :
    s < gravBackwardExitTime hφ x v ↔ 0 < gravCharPos hφ (-s) 0 x v 2 := by
  have hgr : 0 < g - ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  constructor
  · intro hlt
    refine gravCharPos_neg_pos_of_mem_Ioo hφ (hx.eq_or_lt.elim (fun hx0 ↦ Or.inr ⟨hx0.symm,
      (mem_outgoingVelSet_iff v).mpr (by
        by_contra hv; push Not at hv
        linarith [gravBackwardExitTime_eq_zero_of_bdry_nonneg hφ hx0.symm hv])⟩) Or.inl) ⟨hs, hlt⟩
  · intro hpos
    have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) := hx.eq_or_lt.elim (fun hx0 ↦
      Or.inr ⟨hx0.symm, (mem_outgoingVelSet_iff v).mpr (by
        by_contra hv; push Not at hv
        have hq := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 (-s)).2
        simp only [gravCharPos_self, gravCharVel_self, sub_zero, ← hx0, zero_add] at hq
        nlinarith [sq_pos_of_pos hs])⟩) Or.inl
    have hspec := gravBackwardExitTime_spec hφ hxv; set tb := gravBackwardExitTime hφ x v
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hspec.2.1]
    · have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := -s) (b := 0) (r := -tb)
        (by linarith) ⟨by linarith, by linarith [hspec.1]⟩
      simp only [gravCharPos_self, sub_neg_eq_add, zero_add] at hconc
      have htb := hspec.1; have hsub : 0 < -tb + s := by linarith
      nlinarith [show 0 < tb / s * gravCharPos hφ (-s) 0 x v 2 by positivity,
        mul_nonneg (div_nonneg hsub.le hs.le) hx,
        show 0 < (g - ϱ₃) / 2 * (-tb + s) * tb by positivity, hspec.2.1]

/-- For `x 2 ≥ 0` and `s > 0`, the forward exit time exceeds `s` if and only if the third
coordinate along the forward characteristic at `s` is strictly positive. -/
theorem lt_gravForwardExitTime_iff (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} (hx : 0 ≤ x 2) (v : Vel3) {s : ℝ} (hs : 0 < s) :
    s < gravForwardExitTime hφ x v ↔ 0 < gravCharPos hφ s 0 x v 2 := by
  have hgr : 0 < g - ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  constructor
  · intro hlt
    refine gravCharPos_pos_of_mem_Ioo hφ (hx.eq_or_lt.elim (fun hx0 ↦ Or.inr ⟨hx0.symm,
      (mem_incomingVelSet_iff v).mpr (by
        by_contra hv; push Not at hv
        linarith [gravForwardExitTime_eq_zero_of_bdry_nonpos hφ hx0.symm hv])⟩) Or.inl) ⟨hs, hlt⟩
  · intro hpos
    have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet) := hx.eq_or_lt.elim (fun hx0 ↦
      Or.inr ⟨hx0.symm, (mem_incomingVelSet_iff v).mpr (by
        by_contra hv; push Not at hv
        have hq := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 s).2
        simp only [gravCharPos_self, gravCharVel_self, sub_zero, ← hx0, zero_add] at hq
        nlinarith [sq_pos_of_pos hs])⟩) Or.inl
    have hspec := gravForwardExitTime_spec hφ hxv; set tf := gravForwardExitTime hφ x v
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hspec.2.1]
    · have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := 0) (b := s) (r := tf)
        hs ⟨hspec.1.le, hlt.le⟩
      simp only [gravCharPos_self, sub_zero] at hconc
      have htf := hspec.1; have hsub : 0 < s - tf := by linarith
      nlinarith [mul_nonneg (div_nonneg hsub.le hs.le) hx,
        show 0 < tf / s * gravCharPos hφ s 0 x v 2 by positivity,
        show 0 < (g - ϱ₃) / 2 * tf * (s - tf) by positivity, hspec.2.1]

/-- Along an interior point of a backward gravitational trajectory launched from an outgoing
boundary state `(x, v)`, the remaining backward exit time decreases by `s`, while the backward
hitting state `(x_b, v_b)` is preserved. -/
theorem gravBackwardExit_gravChar_neg_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : PeriodicBoundary} {v : Vel3} (hv : v ∈ outgoingVelSet) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (gravBackwardExitTimeHS hφ (x, 0) v)) :
    let y := gravCharPosHS hφ (-s) 0 (x, 0) v
    let w := gravCharVelHS hφ (-s) 0 (x, 0) v
    y ∈ halfSpaceInterior ∧
      gravBackwardExitTimeHS hφ y w = gravBackwardExitTimeHS hφ (x, 0) v - s ∧
      gravXb hφ y w = gravXb hφ (x, 0) v ∧
      gravVb hφ y w = gravVb hφ (x, 0) v := by
  intro y w; set x₀ : Pos3 := halfSpaceLift (x, 0); have hx₀2 : x₀ 2 = 0 := by simp [x₀]
  have htb_eq := gravBackwardExitTimeHS_apply hφ (x, 0) v
  have hs_cov : s ∈ Set.Ioo 0 (gravBackwardExitTime hφ x₀ v) := by rwa [← htb_eq]
  set y₀ : Pos3 := gravCharPos hφ (-s) 0 x₀ v; set w₀ : Vel3 := gravCharVel hφ (-s) 0 x₀ v
  have hy₀_pos : 0 < y₀ 2 := gravCharPos_neg_pos_of_mem_Ioo hφ (Or.inr ⟨hx₀2, hv⟩) hs_cov
  have hy_eq : y = projToHalfSpace y₀ := by simp only [y, y₀, gravCharPosHS_apply, x₀]
  have hw_eq : w = w₀ := by simp only [w, w₀, gravCharVelHS_apply, x₀]
  set r : ℝ := gravBackwardExitTime hφ x₀ v - s
  have hflow_r : gravCharFlow hφ (-r) (y₀, w₀) =
      gravCharFlow hφ (-gravBackwardExitTime hφ x₀ v) (x₀, v) := by
    rw [show (y₀, w₀) = gravCharFlow hφ (-s) (x₀, v) by
      ext i <;> simp [y₀, w₀, gravCharPos_apply, gravCharVel_apply],
      ← gravCharFlow_add, show -s + -r = -gravBackwardExitTime hφ x₀ v by simp only [r]; ring]
  have htb_y₀ : gravBackwardExitTime hφ y₀ w₀ = r :=
    (gravBackwardExitTime_eq_of_hit hφ hy₀_pos.le (sub_pos.mpr hs_cov.2) (by
      rw [gravCharPos_apply, sub_zero, hflow_r]
      simpa [gravXbCover_apply, gravCharPos_apply] using
        gravXbCover_third_eq_zero hφ (Or.inr ⟨hx₀2, hv⟩))).1
  exact ⟨by rw [mem_halfSpaceInterior_iff, hy_eq, projToHalfSpace_apply]; exact hy₀_pos,
    by rw [hy_eq, hw_eq, ← gravBackwardExitTime_eq_HS, htb_y₀, htb_eq],
    by rw [hy_eq, hw_eq, ← projToBoundary_gravXbCover, gravXb_apply, gravXbCover_apply,
      gravXbCover_apply, htb_y₀, gravCharPos_apply, gravCharPos_apply, sub_zero, sub_zero, hflow_r],
    by rw [hy_eq, hw_eq, ← gravVbCover_eq_gravVb, gravVb_apply, gravVbCover_apply,
      gravVbCover_apply, htb_y₀, gravCharVel_apply, gravCharVel_apply, sub_zero, sub_zero, hflow_r]⟩

/-- Along an interior point of a forward gravitational trajectory launched from an incoming
boundary state `(x, v)`, the backward exit time equals the elapsed time `s`, and the backward
hitting state recovers `(x, v)`. -/
theorem gravBackwardExit_gravChar_pos_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : PeriodicBoundary} {v : Vel3} (hv : v ∈ incomingVelSet) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (gravForwardExitTimeHS hφ (x, 0) v)) :
    let y := gravCharPosHS hφ s 0 (x, 0) v
    let w := gravCharVelHS hφ s 0 (x, 0) v
    y ∈ halfSpaceInterior ∧
      gravBackwardExitTimeHS hφ y w = s ∧
      gravXb hφ y w = x ∧
      gravVb hφ y w = v := by
  intro y w; set x₀ : Pos3 := halfSpaceLift (x, 0); have hx₀2 : x₀ 2 = 0 := by simp [x₀]
  have hs_cov : s ∈ Set.Ioo 0 (gravForwardExitTime hφ x₀ v) := by
    rwa [← gravForwardExitTimeHS_apply]
  set y₀ : Pos3 := gravCharPos hφ s 0 x₀ v; set w₀ : Vel3 := gravCharVel hφ s 0 x₀ v
  have hy₀_pos : 0 < y₀ 2 := gravCharPos_pos_of_mem_Ioo hφ (Or.inr ⟨hx₀2, hv⟩) hs_cov
  have hy_eq : y = projToHalfSpace y₀ := by simp only [y, y₀, gravCharPosHS_apply, x₀]
  have hw_eq : w = w₀ := by simp only [w, w₀, gravCharVelHS_apply, x₀]
  have hflow_back : gravCharFlow hφ (-s) (y₀, w₀) = (x₀, v) := by
    rw [show (y₀, w₀) = gravCharFlow hφ s (x₀, v) by
      ext i <;> simp [y₀, w₀, gravCharPos_apply, gravCharVel_apply],
      ← gravCharFlow_add, add_neg_cancel, gravCharFlow_zero]
  have htb_y₀ : gravBackwardExitTime hφ y₀ w₀ = s :=
    (gravBackwardExitTime_eq_of_hit hφ hy₀_pos.le hs_cov.1
      (by rw [gravCharPos_apply, sub_zero, hflow_back]; exact hx₀2)).1
  exact ⟨by rw [mem_halfSpaceInterior_iff, hy_eq, projToHalfSpace_apply]; exact hy₀_pos,
    by rw [hy_eq, hw_eq, ← gravBackwardExitTime_eq_HS, htb_y₀],
    by rw [hy_eq, hw_eq, ← projToBoundary_gravXbCover, gravXbCover_apply, htb_y₀,
        gravCharPos_apply, sub_zero, hflow_back]
       simpa [projToHalfSpace_apply] using congrArg Prod.fst (projToHalfSpace_halfSpaceLift (x, 0)),
    by rw [hy_eq, hw_eq, ← gravVbCover_eq_gravVb, gravVbCover_apply, htb_y₀,
        gravCharVel_apply, sub_zero, hflow_back]⟩

/-! ### 2. Private Geometry, Measurability, and Cover-Level Jacobian Machinery -/

private noncomputable def projBdry3CLM : Pos3 →L[ℝ] Pos3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma projBdry3CLM_apply (x : Pos3) (i : Fin 3) :
    projBdry3CLM x i = (![x 0, x 1, 0] : Fin 3 → ℝ) i := rfl

private lemma projBdry3CLM_latticeShift (m n : ℤ) (x : Pos3) :
    projBdry3CLM (latticeShift m n x) = latticeShift m n (projBdry3CLM x) := by
  ext i; fin_cases i <;> simp [projBdry3CLM_apply, latticeShift_apply]

private lemma gravCharPosHS_shift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ)
    (y : PeriodicHalfSpace) (v : Vel3) :
    gravCharPosHS hφ s t y v = gravCharPosHS hφ (s - t) 0 y v := by
  rw [gravCharPosHS_apply, gravCharPosHS_apply, gravCharPos_shift]

private lemma gravCharVelHS_shift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ)
    (y : PeriodicHalfSpace) (v : Vel3) :
    gravCharVelHS hφ s t y v = gravCharVelHS hφ (s - t) 0 y v := by
  rw [gravCharVelHS_apply, gravCharVelHS_apply, gravCharVel_shift]

private lemma measurable_pos3_coord (i : Fin 3) : Measurable (fun x : Pos3 ↦ x i) :=
  (continuous_apply i).measurable.comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

private lemma measurable_bdryLift :
    Measurable (fun p : PeriodicBoundary × Vel3 ↦ ((p.1, (0 : ℝ)), p.2)) :=
  (measurable_fst.prodMk measurable_const).prodMk measurable_snd

private lemma measurable_gravFlowArg (σ : ℝ) :
    Measurable (fun r : (PeriodicBoundary × Vel3) × ℝ ↦
      ((σ * r.2, (0 : ℝ)), ((r.1.1, (0 : ℝ)), r.1.2))) :=
  ((measurable_const.mul measurable_snd).prodMk measurable_const).prodMk
    (measurable_bdryLift.comp measurable_fst)

private lemma measurable_fluxWeight :
    Measurable (fun v : Vel3 ↦ ENNReal.ofReal |inner ℝ outwardNormal3 v|) :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (continuous_const.inner continuous_id).measurable)

private lemma measurable_torusLift : Measurable torusLift := by
  refine Measurable.of_eval fun i ↦ ?_
  rw [show (fun y : PeriodicBoundary ↦ torusLift y i) =
      fun y ↦ ((AddCircle.measurableEquivIco (1 : ℝ) 0) (y i) : ℝ) by
    ext y; rw [torusLift_apply]; rfl]
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (continuous_apply i).measurable)

private lemma measurable_halfSpaceLift : Measurable halfSpaceLift := by
  rw [show halfSpaceLift = fun y : PeriodicHalfSpace ↦
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ![torusLift y.1 0, torusLift y.1 1, y.2] by
    ext y i; fin_cases i <;> simp [halfSpaceLift_apply]]
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  fin_cases i
  · exact (continuous_apply (0 : Fin 2)).measurable.comp (measurable_torusLift.comp measurable_fst)
  · exact (continuous_apply (1 : Fin 2)).measurable.comp (measurable_torusLift.comp measurable_fst)
  · exact measurable_snd

private lemma continuous_gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Continuous (fun q : (Pos3 × Vel3) × ℝ ↦ gravCharFlow hφ q.2 q.1) :=
  (contDiff_gravCharFlow hφ).continuous

private lemma measurable_gravCharFlow_HS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (fun q : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      gravCharFlow hφ (q.1.1 - q.1.2) (halfSpaceLift q.2.1, q.2.2)) :=
  (continuous_gravCharFlow hφ).measurable.comp
    (((measurable_halfSpaceLift.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))

private lemma measurable_gravCharPosHS_joint (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (fun q : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      gravCharPosHS hφ q.1.1 q.1.2 q.2.1 q.2.2) := by
  rw [show (fun q : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      gravCharPosHS hφ q.1.1 q.1.2 q.2.1 q.2.2) =
      fun q ↦ projToHalfSpace (gravCharFlow hφ (q.1.1 - q.1.2) (halfSpaceLift q.2.1, q.2.2)).1 by
    ext q <;> simp [gravCharPosHS_apply, gravCharPos_apply]]
  exact measurable_projToHalfSpace.comp (measurable_gravCharFlow_HS hφ).fst

private lemma measurable_gravCharVelHS_joint (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (fun q : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      gravCharVelHS hφ q.1.1 q.1.2 q.2.1 q.2.2) := by
  rw [show (fun q : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      gravCharVelHS hφ q.1.1 q.1.2 q.2.1 q.2.2) =
      fun q ↦ (gravCharFlow hφ (q.1.1 - q.1.2) (halfSpaceLift q.2.1, q.2.2)).2 by
    ext q i; simp [gravCharVelHS_apply, gravCharVel_apply]]
  exact (measurable_gravCharFlow_HS hφ).snd

private noncomputable def gravTbTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (q : PeriodicHalfSpace × Vel3) : ℝ :=
  if 0 ≤ q.1.2 then gravBackwardExitTimeHS hφ q.1 q.2 else 0

private noncomputable def gravTfTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (q : PeriodicHalfSpace × Vel3) : ℝ :=
  if 0 ≤ q.1.2 then gravForwardExitTimeHS hφ q.1 q.2 else 0

private lemma measurable_gravExitTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {σ : ℝ} {velSet : Set Vel3} (hvel : MeasurableSet velSet)
    {exitTime : Pos3 → Vel3 → ℝ} {exitTimeHS : PeriodicHalfSpace → Vel3 → ℝ}
    (hHS : ∀ y v, exitTimeHS y v = exitTime (halfSpaceLift y) v)
    (hnonneg : ∀ x v, 0 ≤ exitTime x v)
    (hpos : ∀ {x : Pos3} {v : Vel3}, (0 < x 2 ∨ (x 2 = 0 ∧ v ∈ velSet)) → 0 < exitTime x v)
    (hzero : ∀ {x : Pos3} {v : Vel3}, x 2 = 0 → v ∉ velSet → exitTime x v = 0)
    (hlt_iff : ∀ {x : Pos3}, 0 ≤ x 2 → ∀ v s, 0 < s →
      (s < exitTime x v ↔ 0 < gravCharPos hφ (σ * s) 0 x v 2)) :
    Measurable
      (fun q : PeriodicHalfSpace × Vel3 ↦ if 0 ≤ q.1.2 then exitTimeHS q.1 q.2 else 0) := by
  let τ : PeriodicHalfSpace × Vel3 → ℝ := fun q ↦ if 0 ≤ q.1.2 then exitTimeHS q.1 q.2 else 0
  refine measurable_of_Ioi fun c ↦ ?_
  have h2 : Measurable (fun q : PeriodicHalfSpace × Vel3 ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  by_cases hc : c < 0
  · rw [show τ ⁻¹' Set.Ioi c = Set.univ by
      ext q; simp only [τ, mem_preimage, mem_Ioi, mem_univ, iff_true]
      split_ifs; · exact lt_of_lt_of_le hc (hHS _ _ ▸ hnonneg _ _)
      · exact hc]
    exact MeasurableSet.univ
  · push Not at hc
    rcases hc.eq_or_lt with rfl | hcpos
    · rw [show τ ⁻¹' Set.Ioi (0 : ℝ) = {q : PeriodicHalfSpace × Vel3 | (0 : ℝ) < q.1.2} ∪
          ({q | q.1.2 = (0 : ℝ)} ∩ (Prod.snd ⁻¹' velSet)) by
        ext q; simp only [τ, mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_ofPred_eq]
        split_ifs with hq
        · rw [hHS]; have hl : halfSpaceLift q.1 2 = q.1.2 := by simp [halfSpaceLift_apply]
          refine ⟨fun hp ↦ ?_, fun hc ↦ hpos (hc.elim (fun h ↦ Or.inl (hl.symm ▸ h))
            (fun h ↦ Or.inr ⟨hl.trans h.1, h.2⟩))⟩
          rcases hq.eq_or_lt with h0 | hgt
          · refine Or.inr ⟨h0.symm, ?_⟩; by_contra hv; linarith [hzero (hl.trans h0.symm) hv]
          · exact Or.inl hgt
        · exact ⟨fun h ↦ by linarith, fun h ↦ by rcases h with h | ⟨h, _⟩ <;> linarith⟩]
      exact (measurableSet_lt measurable_const h2).union
        ((measurableSet_eq_fun h2 measurable_const).inter (hvel.preimage measurable_snd))
    · have hmc : Measurable (fun q : PeriodicHalfSpace × Vel3 ↦
          (gravCharPosHS hφ (σ * c) 0 q.1 q.2).2) :=
        ((measurable_gravCharPosHS_joint hφ).comp
          ((measurable_const (a := (σ * c, (0 : ℝ)))).prodMk measurable_id)).snd
      rw [show τ ⁻¹' Set.Ioi c = {q : PeriodicHalfSpace × Vel3 | (0 : ℝ) ≤ q.1.2} ∩
          {q | (0 : ℝ) < (gravCharPosHS hφ (σ * c) 0 q.1 q.2).2} by
        ext q; simp only [τ, mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq]
        split_ifs with hq
        · rw [hHS]; have hl : halfSpaceLift q.1 2 = q.1.2 := by simp [halfSpaceLift_apply]
          rw [show (gravCharPosHS hφ (σ * c) 0 q.1 q.2).2 =
              gravCharPos hφ (σ * c) 0 (halfSpaceLift q.1) q.2 2 by
                simp [gravCharPosHS_apply, projToHalfSpace_apply],
            hlt_iff (hl.symm ▸ hq) q.2 c hcpos]
          exact ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩
        · exact ⟨fun h ↦ by linarith, fun h ↦ absurd h.1 hq⟩]
      exact (measurableSet_le measurable_const h2).inter (measurableSet_lt measurable_const hmc)

private lemma measurable_gravTbTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (gravTbTrunc hφ) :=
  measurable_gravExitTrunc hφ (σ := -1) measurableSet_outgoingVelSet
    (gravBackwardExitTimeHS_apply hφ) (gravBackwardExitTime_nonneg hφ)
    (fun h ↦ gravBackwardExitTime_pos hφ h)
    (fun hx hv ↦ gravBackwardExitTime_eq_zero_of_bdry_nonneg hφ hx (by
      simpa [mem_outgoingVelSet_iff] using hv))
    (fun hx v _ hs ↦ by simpa [neg_one_mul] using lt_gravBackwardExitTime_iff hφ hx v hs)

private lemma measurable_gravTfTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (gravTfTrunc hφ) :=
  measurable_gravExitTrunc hφ (σ := 1) measurableSet_incomingVelSet
    (gravForwardExitTimeHS_apply hφ) (gravForwardExitTime_nonneg hφ)
    (fun h ↦ gravForwardExitTime_pos hφ h)
    (fun hx hv ↦ gravForwardExitTime_eq_zero_of_bdry_nonpos hφ hx (by
      simpa [mem_incomingVelSet_iff] using hv))
    (fun hx v _ hs ↦ by simpa [one_mul] using lt_gravForwardExitTime_iff hφ hx v hs)

private lemma measurable_gravTb_bdry (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (fun p : PeriodicBoundary × Vel3 ↦ gravBackwardExitTimeHS hφ (p.1, 0) p.2) :=
  (show (fun p : PeriodicBoundary × Vel3 ↦ gravBackwardExitTimeHS hφ (p.1, 0) p.2) =
    fun p ↦ gravTbTrunc hφ ((p.1, 0), p.2) by ext p; simp [gravTbTrunc]) ▸
      (measurable_gravTbTrunc hφ).comp measurable_bdryLift

private lemma measurable_gravTf_bdry (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (fun p : PeriodicBoundary × Vel3 ↦ gravForwardExitTimeHS hφ (p.1, 0) p.2) :=
  (show (fun p : PeriodicBoundary × Vel3 ↦ gravForwardExitTimeHS hφ (p.1, 0) p.2) =
    fun p ↦ gravTfTrunc hφ ((p.1, 0), p.2) by ext p; simp [gravTfTrunc]) ▸
      (measurable_gravTfTrunc hφ).comp measurable_bdryLift

private noncomputable def gravHitTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (τ : PeriodicHalfSpace × Vel3 → ℝ) (q : PeriodicHalfSpace × Vel3) : PeriodicBoundary × Vel3 :=
  let r := gravCharFlow hφ (τ q) (halfSpaceLift q.1, q.2)
  (projToBoundary r.1, r.2)

private lemma measurable_gravHitTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {τ : PeriodicHalfSpace × Vel3 → ℝ} (hτ : Measurable τ) :
    Measurable (gravHitTrunc hφ τ) := by
  have h := (continuous_gravCharFlow hφ).measurable.comp
    (((measurable_halfSpaceLift.comp measurable_fst).prodMk measurable_snd).prodMk hτ)
  exact (measurable_projToBoundary.comp h.fst).prodMk h.snd

private noncomputable def gravXbVbTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :=
  gravHitTrunc hφ (fun q ↦ -gravTbTrunc hφ q)

private noncomputable def gravXfVfTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :=
  gravHitTrunc hφ (gravTfTrunc hφ)

private lemma measurable_gravXbVbTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (gravXbVbTrunc hφ) := measurable_gravHitTrunc hφ (measurable_gravTbTrunc hφ).neg

private lemma measurable_gravXfVfTrunc (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Measurable (gravXfVfTrunc hφ) := measurable_gravHitTrunc hφ (measurable_gravTfTrunc hφ)

private lemma gravXbVbTrunc_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) (hy : 0 ≤ y.2) :
    gravXbVbTrunc hφ (y, v) = (gravXb hφ y v, gravVb hφ y v) :=
  Prod.ext (by simp [gravXbVbTrunc, gravHitTrunc, gravTbTrunc, hy, gravXb_apply, gravXbCover_apply,
      gravCharPos_apply, gravBackwardExitTimeHS_apply])
    (by simp [gravXbVbTrunc, gravHitTrunc, gravTbTrunc, hy, gravVb_apply, gravVbCover_apply,
      gravCharVel_apply, gravBackwardExitTimeHS_apply])

private lemma gravXfVfTrunc_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) (hy : 0 ≤ y.2) :
    gravXfVfTrunc hφ (y, v) = (gravXf hφ y v, gravVf hφ y v) :=
  Prod.ext (by simp [gravXfVfTrunc, gravHitTrunc, gravTfTrunc, hy, gravXf_apply, gravXfCover_apply,
      gravCharPos_apply, gravForwardExitTimeHS_apply])
    (by simp [gravXfVfTrunc, gravHitTrunc, gravTfTrunc, hy, gravVf_apply, gravVfCover_apply,
      gravCharVel_apply, gravForwardExitTimeHS_apply])

private noncomputable def gravCOVMap (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (σ : ℝ) (p : Pos3 × Vel3) : Pos3 × Vel3 :=
  gravCharFlow hφ (σ * p.1 2) (projBdry3CLM p.1, p.2)

private lemma gravCOVMap_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (σ : ℝ) (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravCOVMap hφ σ (latticeShift m n x, v) =
      (latticeShift m n (gravCOVMap hφ σ (x, v)).1, (gravCOVMap hφ σ (x, v)).2) := by
  have hx2 : latticeShift m n x 2 = x 2 := by simp [latticeShift_apply]
  simp only [gravCOVMap, hx2, projBdry3CLM_latticeShift, gravCharFlow_latticeShift]

private lemma continuous_gravCOVMap (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (σ : ℝ) :
    Continuous (gravCOVMap hφ σ) :=
  (continuous_gravCharFlow hφ).comp
    (((projBdry3CLM.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_const.mul ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_fst))))

private noncomputable def gravCOVLin (g : ℝ) (φ : Pos3 → ℝ) (σ : ℝ) (p₀ : Pos3 × Vel3) :
    (Pos3 × Vel3) →L[ℝ] (Pos3 × Vel3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (projBdry3CLM q.1, q.2) + (σ * q.1 2) • gravPhaseField g φ p₀
      map_add' := fun q₁ q₂ ↦ by ext i <;> simp [map_add, mul_add] <;> ring
      map_smul' := fun c q ↦ by ext i <;> simp [map_smul] <;> ring }

private lemma det_gravCOVLin (g : ℝ) (φ : Pos3 → ℝ) (σ : ℝ) (p₀ : Pos3 × Vel3) :
    (gravCOVLin g φ σ p₀).det = σ * p₀.2 2 := by
  let bPos : Module.Basis (Fin 3) ℝ Pos3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let bProd : Module.Basis (Fin 3 ⊕ Fin 3) ℝ (Pos3 × Vel3) := bPos.prod bPos
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix bProd]
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![1, 0, σ * p₀.2 0], ![0, 1, σ * p₀.2 1], ![0, 0, σ * p₀.2 2]]
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = 2 then -(σ * gradient (totalGravPotential g φ) p₀.1 i) else 0
  have hb : ∀ (j i : Fin 3), (bPos j) i = if i = j then 1 else 0 := fun j i ↦ by
    simp [bPos, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ (x : Pos3) (i : Fin 3), bPos.repr x i = x i := fun x i ↦ by simp [bPos]
  have hmat : LinearMap.toMatrix bProd bProd
      (gravCOVLin g φ σ p₀ : (Pos3 × Vel3) →ₗ[ℝ] (Pos3 × Vel3)) =
      Matrix.fromBlocks M₁ 0 M₂ 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.fromBlocks_apply₁₁]; fin_cases i <;> fin_cases j <;>
        simp [bProd, M₁, LinearMap.toMatrix_apply, gravCOVLin, gravPhaseField_apply, hrepr,
          projBdry3CLM_apply, hb]
    · rw [Matrix.fromBlocks_apply₁₂]; fin_cases i <;> fin_cases j <;>
        simp [bProd, LinearMap.toMatrix_apply, gravCOVLin, gravPhaseField_apply]
    · rw [Matrix.fromBlocks_apply₂₁]; fin_cases i <;> fin_cases j <;>
        simp [bProd, M₂, LinearMap.toMatrix_apply, gravCOVLin, gravPhaseField_apply, hrepr, hb]
    · rw [Matrix.fromBlocks_apply₂₂]; fin_cases i <;> fin_cases j <;>
        simp [bProd, LinearMap.toMatrix_apply, gravCOVLin, gravPhaseField_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_three]
  simp [M₁]

private lemma hasFDerivAt_gravCOVMap (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (σ : ℝ) (p : Pos3 × Vel3) :
    HasFDerivAt (gravCOVMap hφ σ)
      ((fderiv ℝ (gravCharFlow hφ (σ * p.1 2)) (projBdry3CLM p.1, p.2)).comp
        (gravCOVLin g φ σ (projBdry3CLM p.1, p.2))) p := by
  let p₀ : Pos3 × Vel3 := (projBdry3CLM p.1, p.2); let τ₀ : ℝ := σ * p.1 2
  let F : (Pos3 × Vel3) × ℝ → Pos3 × Vel3 := fun q ↦ gravCharFlow hφ q.2 q.1
  let g₁ : (Pos3 × Vel3) →L[ℝ] ((Pos3 × Vel3) × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ ((projBdry3CLM q.1, q.2), σ * q.1 2)
        map_add' := fun q₁ q₂ ↦ by ext i <;> simp [map_add, mul_add]
        map_smul' := fun c q ↦ by ext i <;> simp [map_smul, mul_left_comm] }
  have hF_diff : DifferentiableAt ℝ F (p₀, τ₀) :=
    ((contDiff_gravCharFlow hφ).differentiable one_ne_zero).differentiableAt
  have hcomp : HasFDerivAt (gravCOVMap hφ σ) ((fderiv ℝ F (p₀, τ₀)).comp g₁) p :=
    (hF_diff.hasFDerivAt.comp p g₁.hasFDerivAt : HasFDerivAt (F ∘ g₁) _ p)
  have h_eq : (fderiv ℝ F (p₀, τ₀)).comp g₁ =
      (fderiv ℝ (gravCharFlow hφ τ₀) p₀).comp (gravCOVLin g φ σ p₀) := by
    have hslice_raw : HasFDerivAt (F ∘ fun x : Pos3 × Vel3 ↦ (x, τ₀))
        ((fderiv ℝ F (p₀, τ₀)).comp ((ContinuousLinearMap.id ℝ (Pos3 × Vel3)).prod 0)) p₀ :=
      hF_diff.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const τ₀ p₀))
    have hslice : HasFDerivAt (gravCharFlow hφ τ₀) _ p₀ := hslice_raw
    have hfst : ∀ δp : Pos3 × Vel3,
        fderiv ℝ F (p₀, τ₀) (δp, 0) = fderiv ℝ (gravCharFlow hφ τ₀) p₀ δp := fun δp ↦ by
      simpa using congrArg (fun L : (Pos3 × Vel3) →L[ℝ] (Pos3 × Vel3) ↦ L δp) hslice.fderiv.symm
    have hsnd1 : fderiv ℝ F (p₀, τ₀) (0, 1) =
        fderiv ℝ (gravCharFlow hφ τ₀) p₀ (gravPhaseField g φ p₀) := by
      have hA : HasDerivAt (fun r ↦ gravCharFlow hφ r p₀) (fderiv ℝ F (p₀, τ₀) (0, 1)) τ₀ :=
        hF_diff.hasFDerivAt.comp_hasDerivAt τ₀ ((hasDerivAt_const τ₀ p₀).prodMk (hasDerivAt_id τ₀))
      have hC : HasDerivAt (fun r ↦ gravCharFlow hφ (r + τ₀) p₀)
          (fderiv ℝ (gravCharFlow hφ τ₀) p₀ (gravPhaseField g φ p₀)) 0 := by
        rw [show (fun r ↦ gravCharFlow hφ (r + τ₀) p₀) =
            fun r ↦ gravCharFlow hφ τ₀ (gravCharFlow hφ r p₀) from
            funext fun r ↦ gravCharFlow_add hφ r τ₀ p₀]
        exact (by simpa only [gravCharFlow_zero] using hslice.differentiableAt.hasFDerivAt :
          HasFDerivAt (gravCharFlow hφ τ₀) (fderiv ℝ (gravCharFlow hφ τ₀) p₀)
            (gravCharFlow hφ 0 p₀)).comp_hasDerivAt (0 : ℝ)
          (by simpa only [gravCharFlow_zero] using hasDerivAt_gravCharFlow hφ p₀ 0)
      have hD : HasDerivAt (fun r ↦ gravCharFlow hφ (r + τ₀) p₀)
          (gravPhaseField g φ (gravCharFlow hφ τ₀ p₀)) 0 := by
        have hadd : HasDerivAt (fun r : ℝ ↦ r + τ₀) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).add_const τ₀
        simpa [Function.comp_def] using
          HasDerivAt.scomp (0 : ℝ) (hasDerivAt_gravCharFlow hφ p₀ (0 + τ₀)) hadd
      rw [hA.unique (hasDerivAt_gravCharFlow hφ p₀ τ₀), hD.unique hC]
    refine ContinuousLinearMap.ext fun q ↦ ?_
    have hsplit : g₁ q = ((projBdry3CLM q.1, q.2), 0) +
        (σ * q.1 2) • ((0 : Pos3 × Vel3), (1 : ℝ)) := by ext <;> simp [g₁]
    change fderiv ℝ F (p₀, τ₀) (g₁ q) = fderiv ℝ (gravCharFlow hφ τ₀) p₀ (gravCOVLin g φ σ p₀ q)
    rw [hsplit, map_add, map_smul, hfst, hsnd1, ← map_smul, ← map_add]; rfl
  rwa [h_eq] at hcomp

private lemma abs_det_fderiv_gravCOVMap (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {σ : ℝ} (hσ : |σ| = 1) (p : Pos3 × Vel3) :
    |((fderiv ℝ (gravCharFlow hφ (σ * p.1 2)) (projBdry3CLM p.1, p.2)).comp
      (gravCOVLin g φ σ (projBdry3CLM p.1, p.2))).det| = |inner ℝ outwardNormal3 p.2| := by
  rw [show ((fderiv ℝ (gravCharFlow hφ (σ * p.1 2)) (projBdry3CLM p.1, p.2)).comp
        (gravCOVLin g φ σ (projBdry3CLM p.1, p.2))).det =
      (fderiv ℝ (gravCharFlow hφ (σ * p.1 2)) (projBdry3CLM p.1, p.2)).det *
        (gravCOVLin g φ σ (projBdry3CLM p.1, p.2)).det from LinearMap.det_comp _ _,
    det_fderiv_gravCharFlow hφ, one_mul, det_gravCOVLin, abs_mul, hσ, one_mul,
    inner_outwardNormal3, abs_neg]

/-! ### 3. Periodic Tile Partition and Phase-Space Change of Variables -/

private noncomputable def pos3SplitEquiv : Pos3 ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    MeasurableEquiv.prodComm

private lemma measurePreserving_pos3SplitEquiv :
    MeasurePreserving pos3SplitEquiv volume volume :=
  Measure.measurePreserving_swap.comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma pos3SplitEquiv_apply (x : Pos3) :
    pos3SplitEquiv x = (fun i : Fin 2 ↦ x ⟨i.1, by omega⟩, x 2) := by
  ext i; · fin_cases i <;> rfl
  · rfl

private def upperPos3 : Set Pos3 := {x : Pos3 | 0 < x 2}

private lemma measurableSet_upperPos3 : MeasurableSet upperPos3 :=
  measurableSet_lt measurable_const (measurable_pos3_coord 2)

private def unitTilePos3 (m n : ℤ) : Set Pos3 :=
  {x : Pos3 | ((m : ℝ) ≤ x 0 ∧ x 0 < m + 1) ∧ ((n : ℝ) ≤ x 1 ∧ x 1 < n + 1)}

private lemma measurableSet_unitTilePos3 (m n : ℤ) : MeasurableSet (unitTilePos3 m n) :=
  ((measurableSet_le measurable_const (measurable_pos3_coord 0)).inter
    (measurableSet_lt (measurable_pos3_coord 0) measurable_const)).inter
    ((measurableSet_le measurable_const (measurable_pos3_coord 1)).inter
      (measurableSet_lt (measurable_pos3_coord 1) measurable_const))

private lemma iUnion_unitTilePos3 : (⋃ k : ℤ × ℤ, unitTilePos3 k.1 k.2) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true, unitTilePos3, mem_ofPred_eq]
  exact ⟨(⌊x 0⌋, ⌊x 1⌋), ⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

private lemma pairwise_disjoint_unitTilePos3 :
    Pairwise (Disjoint on fun k : ℤ × ℤ ↦ unitTilePos3 k.1 k.2) := by
  have hc : ∀ {a b : ℤ} {t : ℝ}, ((a : ℝ) ≤ t ∧ t < a + 1) → ((b : ℝ) ≤ t ∧ t < b + 1) → a = b := by
    intro a b t ha hb; by_contra h; rcases lt_or_gt_of_ne h with hlt | hgt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [ha.2, hb.1]
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hb.2, ha.1]
  intro k₁ k₂ hne
  exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (Prod.ext (hc hx₁.1 hx₂.1) (hc hx₁.2 hx₂.2))

private lemma latticeShift_mem_unitTilePos3_iff (m n m' n' : ℤ) (x : Pos3) :
    latticeShift m n x ∈ unitTilePos3 m' n' ↔ x ∈ unitTilePos3 (m' - m) (n' - n) := by
  simp only [unitTilePos3, mem_ofPred_eq, latticeShift_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_sub]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma measurePreserving_latticeShift (m n : ℤ) :
    MeasurePreserving (latticeShift m n) volume volume := by
  rw [show latticeShift m n = fun x : Pos3 ↦ x + WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0] by
    ext x i; fin_cases i <;> simp [latticeShift_apply]]
  exact measurePreserving_add_right volume _

private lemma lintegral_halfSpaceInterior_eq_unitTile
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 =
      ∫⁻ q in (unitTilePos3 0 0 ∩ upperPos3) ×ˢ (Set.univ : Set Vel3),
        f (projToHalfSpace q.1) q.2 := by
  let qMap : (Fin 2 → ℝ) → PeriodicBoundary := fun u i ↦ (u i : AddCircle (1 : ℝ))
  have hmp_hs : MeasurePreserving (Prod.map qMap id)
      (volume.restrict (unitSquare ×ˢ Set.Ioi (0 : ℝ))) (volume.restrict halfSpaceInterior) := by
    rw [show halfSpaceInterior = Set.univ ×ˢ Set.Ioi (0 : ℝ) by ext x; simp [halfSpaceInterior_def],
      Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact measurePreserving_unitSquare_to_periodicBoundary.prod (MeasurePreserving.id _)
  have hpre : pos3SplitEquiv ⁻¹' (unitSquare ×ˢ Set.Ioi (0 : ℝ)) =
      unitTilePos3 0 0 ∩ upperPos3 := by
    ext x
    simp [pos3SplitEquiv_apply, unitTilePos3, upperPos3, mem_unitSquare_iff, Fin.forall_fin_two]
  have hmp_proj : MeasurePreserving projToHalfSpace
      (volume.restrict (unitTilePos3 0 0 ∩ upperPos3)) (volume.restrict halfSpaceInterior) := by
    rw [show projToHalfSpace = (Prod.map qMap id) ∘ pos3SplitEquiv by
      ext x i
      · fin_cases i <;>
          simp [projToHalfSpace_apply, projToBoundary_apply, pos3SplitEquiv_apply, qMap]
      · simp [projToHalfSpace_apply, pos3SplitEquiv_apply]]
    exact hmp_hs.comp (hpre ▸ measurePreserving_pos3SplitEquiv.restrict_preimage
      (measurableSet_unitSquare.prod measurableSet_Ioi))
  have hmp_prod : MeasurePreserving (Prod.map projToHalfSpace id)
      (volume.restrict ((unitTilePos3 0 0 ∩ upperPos3) ×ˢ (Set.univ : Set Vel3)))
      (volume.restrict (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hmp_proj.prod (MeasurePreserving.id volume)
  change ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), Function.uncurry f q = _
  rw [← hmp_prod.map_eq, lintegral_map hf hmp_prod.measurable]; rfl

private lemma gravPhaseCOV_lintegral_of_cover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {σ : ℝ} (hσ : |σ| = 1) {velSet : Set Vel3} (hvel_meas : MeasurableSet velSet)
    {exitTime : Pos3 → Vel3 → ℝ} {exitTimeHS : PeriodicHalfSpace → Vel3 → ℝ}
    (hexit_shift : ∀ m n x v, exitTime (latticeShift m n x) v = exitTime x v)
    (hexit_HS : ∀ x v, exitTime x v = exitTimeHS (projToHalfSpace x) v)
    (hexit_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ exitTimeHS (p.1, 0) p.2))
    (hdom_meas : MeasurableSet
      {p : Pos3 × Vel3 | p.2 ∈ velSet ∧ 0 < p.1 2 ∧ p.1 2 < exitTime (projBdry3CLM p.1) p.2})
    (hinj : InjOn (gravCOVMap hφ σ)
      {p : Pos3 × Vel3 | p.2 ∈ velSet ∧ 0 < p.1 2 ∧ p.1 2 < exitTime (projBdry3CLM p.1) p.2})
    (himg : gravCOVMap hφ σ ''
      {p : Pos3 × Vel3 | p.2 ∈ velSet ∧ 0 < p.1 2 ∧ p.1 2 < exitTime (projBdry3CLM p.1) p.2} =
      upperPos3 ×ˢ (Set.univ : Set Vel3))
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in (Set.univ : Set PeriodicBoundary) ×ˢ velSet,
      (∫⁻ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2),
        f (gravCharPosHS hφ (σ * s) 0 (p.1, 0) p.2)
            (gravCharVelHS hφ (σ * s) 0 (p.1, 0) p.2) *
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
    ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  let D : Set (Pos3 × Vel3) :=
    {p : Pos3 × Vel3 | p.2 ∈ velSet ∧ 0 < p.1 2 ∧ p.1 2 < exitTime (projBdry3CLM p.1) p.2}
  let F : Pos3 × Vel3 → ENNReal := fun q ↦ f (projToHalfSpace q.1) q.2
  have hF_meas : Measurable F :=
    hf.comp ((measurable_projToHalfSpace.comp measurable_fst).prodMk measurable_snd)
  have hD_shift : ∀ m n : ℤ, ∀ x v, (latticeShift m n x, v) ∈ D ↔ (x, v) ∈ D := fun m n x v ↦ by
    have hx2 : latticeShift m n x 2 = x 2 := by simp [latticeShift_apply]
    simp only [D, mem_ofPred_eq, hx2, projBdry3CLM_latticeShift, hexit_shift]
  have hF_shift : ∀ m n : ℤ, ∀ q : Pos3 × Vel3, F (latticeShift m n q.1, q.2) = F q :=
    fun m n q ↦ by simp only [F, projToHalfSpace_latticeShift]
  let T0 : Set (Pos3 × Vel3) := (unitTilePos3 0 0 ∩ upperPos3) ×ˢ (Set.univ : Set Vel3)
  have hT0_meas : MeasurableSet T0 :=
    ((measurableSet_unitTilePos3 0 0).inter measurableSet_upperPos3).prod MeasurableSet.univ
  have hstep1 : ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 =
      ∫⁻ p in D, ENNReal.ofReal |inner ℝ outwardNormal3 p.2| *
        T0.indicator F (gravCOVMap hφ σ p) := by
    have : (volume : Measure (Pos3 × Vel3)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    rw [lintegral_halfSpaceInterior_eq_unitTile hf,
      show ∫⁻ q in T0, F q = ∫⁻ q in upperPos3 ×ˢ (Set.univ : Set Vel3), T0.indicator F q by
        rw [lintegral_indicator hT0_meas, Measure.restrict_restrict hT0_meas,
          show T0 ∩ (upperPos3 ×ˢ (Set.univ : Set Vel3)) = T0 by
            ext q; simp only [T0, mem_inter_iff, mem_prod, mem_univ, and_true]; tauto],
      ← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hdom_meas
        (fun p _ ↦ (hasFDerivAt_gravCOVMap hφ σ p).hasFDerivWithinAt) hinj]
    exact setLIntegral_congr_fun hdom_meas fun p _ ↦ by rw [abs_det_fderiv_gravCOVMap hφ hσ p]
  have hD0_meas : MeasurableSet (D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3))) :=
    hdom_meas.inter ((measurableSet_unitTilePos3 0 0).prod MeasurableSet.univ)
  have hstep2 :
      ∫⁻ p in D, ENNReal.ofReal |inner ℝ outwardNormal3 p.2| * T0.indicator F (gravCOVMap hφ σ p) =
      ∫⁻ p in D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3)),
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| * F (gravCOVMap hφ σ p) := by
    have hdisj : Pairwise (Disjoint on fun k : ℤ × ℤ ↦
        D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3))) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
        Set.disjoint_left.mp (pairwise_disjoint_unitTilePos3 hne) hp₁.2.1 hp₂.2.1
    have hmt : ∀ k : ℤ × ℤ, MeasurableSet (D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3))) :=
      fun k ↦ hdom_meas.inter ((measurableSet_unitTilePos3 k.1 k.2).prod MeasurableSet.univ)
    conv_lhs => rw [show D = ⋃ k : ℤ × ℤ, D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3)) by
      rw [← Set.inter_iUnion, show (⋃ k : ℤ × ℤ, unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3)) =
          Set.univ by
        ext p; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
        have hx : p.1 ∈ ⋃ k : ℤ × ℤ, unitTilePos3 k.1 k.2 := by rw [iUnion_unitTilePos3]; trivial
        simpa using hx, Set.inter_univ]]
    rw [lintegral_iUnion hmt hdisj]
    have hshift_term : ∀ k : ℤ × ℤ,
        ∫⁻ p in D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3)),
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2| * T0.indicator F (gravCOVMap hφ σ p) =
        ∫⁻ p in D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3)),
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2| *
            ((unitTilePos3 (-k.1) (-k.2) ∩ upperPos3) ×ˢ (Set.univ : Set Vel3)).indicator F
              (gravCOVMap hφ σ p) := by
      intro k
      have hS_meas : Measurable (Prod.map (latticeShift k.1 k.2) (id : Vel3 → Vel3)) :=
        (measurePreserving_latticeShift k.1 k.2).measurable.prodMap measurable_id
      have hpre_S : Prod.map (latticeShift k.1 k.2) id ⁻¹'
          (D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3))) =
          D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3)) := by
        ext ⟨x, v⟩
        simp only [mem_preimage, Prod.map_apply, id_eq, mem_inter_iff, mem_prod, mem_univ,
          and_true, hD_shift, latticeShift_mem_unitTilePos3_iff, sub_self]
      have hS_res : MeasurePreserving (Prod.map (latticeShift k.1 k.2) id)
          (volume.restrict (D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3))))
          (volume.restrict (D ∩ (unitTilePos3 k.1 k.2 ×ˢ (Set.univ : Set Vel3)))) :=
        hpre_S ▸ ((measurePreserving_latticeShift k.1 k.2).prod
          (MeasurePreserving.id volume)).restrict_preimage (hmt k)
      rw [← hS_res.map_eq, lintegral_map (f := fun p : Pos3 × Vel3 ↦
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| * T0.indicator F (gravCOVMap hφ σ p))
        ((measurable_fluxWeight.comp measurable_snd).mul
          ((hF_meas.indicator hT0_meas).comp (continuous_gravCOVMap hφ σ).measurable)) hS_meas]
      refine setLIntegral_congr_fun hD0_meas fun ⟨x, v⟩ _ ↦ ?_
      simp only [Prod.map_apply, id_eq, gravCOVMap_latticeShift]; congr 1
      have hmem : (latticeShift k.1 k.2 (gravCOVMap hφ σ (x, v)).1, (gravCOVMap hφ σ (x, v)).2) ∈
          T0 ↔ gravCOVMap hφ σ (x, v) ∈ (unitTilePos3 (-k.1) (-k.2) ∩ upperPos3) ×ˢ Set.univ := by
        simp [T0, latticeShift_mem_unitTilePos3_iff, upperPos3, latticeShift_apply]
      by_cases hm : gravCOVMap hφ σ (x, v) ∈ (unitTilePos3 (-k.1) (-k.2) ∩ upperPos3) ×ˢ Set.univ
      · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm, hF_shift]
      · rw [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem hm]
    simp_rw [hshift_term]; rw [← lintegral_tsum]
    · refine setLIntegral_congr_fun hD0_meas fun p hp ↦ ?_
      rw [ENNReal.tsum_mul_left]; congr 1
      have hup : (gravCOVMap hφ σ p).1 ∈ upperPos3 := by
        have hm : gravCOVMap hφ σ p ∈ gravCOVMap hφ σ '' D := ⟨p, hp.1, rfl⟩
        rw [himg] at hm; exact hm.1
      have hex : ∃ k₀ : ℤ × ℤ, (gravCOVMap hφ σ p).1 ∈ unitTilePos3 (-k₀.1) (-k₀.2) := by
        have hx : (gravCOVMap hφ σ p).1 ∈ ⋃ k : ℤ × ℤ, unitTilePos3 k.1 k.2 := by
          rw [iUnion_unitTilePos3]; trivial
        rcases mem_iUnion.mp hx with ⟨⟨m, n⟩, hmn⟩; exact ⟨(-m, -n), by simpa using hmn⟩
      rcases hex with ⟨k₀, hk₀⟩; rw [tsum_eq_single k₀]
      · exact Set.indicator_of_mem (s := (unitTilePos3 (-k₀.1) (-k₀.2) ∩ upperPos3) ×ˢ Set.univ)
          ⟨⟨hk₀, hup⟩, trivial⟩ F
      · intro k hne; refine Set.indicator_of_notMem (fun h ↦ ?_) F
        have hneq' : (-k.1, -k.2) ≠ (-k₀.1, -k₀.2) := fun heq ↦ hne <| Prod.ext
          (neg_injective (congrArg Prod.fst heq)) (neg_injective (congrArg Prod.snd heq))
        exact Set.disjoint_left.mp (pairwise_disjoint_unitTilePos3 hneq') h.1.1 hk₀
    · exact fun k ↦ ((measurable_fluxWeight.comp measurable_snd).mul
        ((hF_meas.indicator (((measurableSet_unitTilePos3 (-k.1) (-k.2)).inter
          measurableSet_upperPos3).prod MeasurableSet.univ)).comp
          (continuous_gravCOVMap hφ σ).measurable)).aemeasurable
  rw [hstep1, hstep2]
  let eAll : Pos3 × Vel3 ≃ᵐ ((Fin 2 → ℝ) × Vel3) × ℝ :=
    (pos3SplitEquiv.prodCongr (MeasurableEquiv.refl Vel3)).trans (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm))
  have heAll_mp : MeasurePreserving eAll volume volume := by
    have hpa : ∀ {α β γ : Type} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
        [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
        [SFinite (volume : Measure γ)],
        MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ) volume volume :=
      ⟨MeasurableEquiv.prodAssoc.measurable, by
        simp [Measure.volume_eq_prod, Measure.prodAssoc_prod]⟩
    exact (hpa (α := Fin 2 → ℝ) (β := Vel3) (γ := ℝ)).symm.comp
      (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
        ((hpa (α := Fin 2 → ℝ) (β := ℝ) (γ := Vel3)).comp
          (measurePreserving_pos3SplitEquiv.prod (MeasurePreserving.id volume))))
  have heAll_apply : ∀ p : Pos3 × Vel3,
      eAll p = (((fun i : Fin 2 ↦ p.1 ⟨i.1, by omega⟩), p.2), p.1 2) := fun p ↦
    Prod.ext (Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl) rfl
  have heAll_symm_apply : ∀ q : ((Fin 2 → ℝ) × Vel3) × ℝ,
      eAll.symm q = (WithLp.toLp 2 ![q.1.1 0, q.1.1 1, q.2], q.1.2) := fun q ↦
    Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  let qMap : (Fin 2 → ℝ) → PeriodicBoundary := fun u i ↦ (u i : AddCircle (1 : ℝ))
  have hproj_lift : ∀ u : Fin 2 → ℝ, projToHalfSpace (boundaryLift u) = (qMap u, 0) := fun u ↦ by
    ext i
    · fin_cases i <;> simp [projToHalfSpace_apply, projToBoundary_apply, boundaryLift_apply, qMap]
    · simp [projToHalfSpace_apply, boundaryLift_apply]
  let D_split := eAll '' (D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3)))
  have hD0_image : D_split = {q : ((Fin 2 → ℝ) × Vel3) × ℝ |
      q.1 ∈ unitSquare ×ˢ velSet ∧ q.2 ∈ Set.Ioo 0 (exitTimeHS (qMap q.1.1, 0) q.1.2)} := by
    ext q; change q ∈ eAll '' _ ↔ _; rw [eAll.image_eq_preimage_symm]
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, D, mem_ofPred_eq,
      heAll_symm_apply, unitTilePos3, mem_unitSquare_iff, Fin.forall_fin_two, Set.mem_Ioo]
    rw [show projBdry3CLM (WithLp.toLp 2 ![q.1.1 0, q.1.1 1, q.2]) = boundaryLift q.1.1 by
      ext i; fin_cases i <;> simp [projBdry3CLM_apply, boundaryLift_apply],
      hexit_HS, hproj_lift]; simp only [Int.cast_zero, zero_add]; tauto
  have hD_split_meas : MeasurableSet D_split := eAll.measurableSet_image.mpr hD0_meas
  have heAll_res : MeasurePreserving eAll
      (volume.restrict (D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3))))
      (volume.restrict D_split) := by
    rw [← eAll.preimage_image (D ∩ _)]; exact heAll_mp.restrict_preimage hD_split_meas
  let H : (PeriodicBoundary × Vel3) × ℝ → ENNReal := fun r ↦
    f (gravCharPosHS hφ (σ * r.2) 0 (r.1.1, 0) r.1.2)
      (gravCharVelHS hφ (σ * r.2) 0 (r.1.1, 0) r.1.2) *
      ENNReal.ofReal |inner ℝ outwardNormal3 r.1.2|
  have hsplit_eq :
      ∫⁻ p in D ∩ (unitTilePos3 0 0 ×ˢ (Set.univ : Set Vel3)),
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| * F (gravCOVMap hφ σ p) =
      ∫⁻ q in D_split, H ((qMap q.1.1, q.1.2), q.2) := by
    rw [← heAll_res.map_eq, lintegral_map_equiv]
    refine setLIntegral_congr_fun hD0_meas fun p _ ↦ ?_
    rw [mul_comm, heAll_apply]; congr 1
    let u : Fin 2 → ℝ := fun i ↦ p.1 ⟨i.1, by omega⟩
    have hpb : projBdry3CLM p.1 = boundaryLift u := by
      ext i; fin_cases i <;> simp [u, projBdry3CLM_apply, boundaryLift_apply]
    have hpos := projToHalfSpace_gravCharPos hφ (σ * p.1 2) 0 (boundaryLift u) p.2
    have hvel := gravCharVel_eq_gravCharVelHS hφ (σ * p.1 2) 0 (boundaryLift u) p.2
    rw [hproj_lift] at hpos hvel
    simp only [F, gravCOVMap, hpb]
    rw [show projToHalfSpace (gravCharFlow hφ (σ * p.1 2) (boundaryLift u, p.2)).1 =
          gravCharPosHS hφ (σ * p.1 2) 0 (qMap u, 0) p.2 by simpa [gravCharPos_apply] using hpos,
      show (gravCharFlow hφ (σ * p.1 2) (boundaryLift u, p.2)).2 =
          gravCharVelHS hφ (σ * p.1 2) 0 (qMap u, 0) p.2 by simpa [gravCharVel_apply] using hvel]
  have hH_meas : Measurable H :=
    (hf.comp (((measurable_gravCharPosHS_joint hφ).comp (measurable_gravFlowArg σ)).prodMk
      ((measurable_gravCharVelHS_joint hφ).comp (measurable_gravFlowArg σ)))).mul
      (measurable_fluxWeight.comp (measurable_snd.comp measurable_fst))
  have hqMap_meas : Measurable qMap :=
    Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have htonelli : ∫⁻ q in D_split, H ((qMap q.1.1, q.1.2), q.2) =
      ∫⁻ r in unitSquare ×ˢ velSet,
        ∫⁻ s in Set.Ioo 0 (exitTimeHS (qMap r.1, 0) r.2), H ((qMap r.1, r.2), s) := by
    have hm : Measurable (D_split.indicator fun q : ((Fin 2 → ℝ) × Vel3) × ℝ ↦
        H ((qMap q.1.1, q.1.2), q.2)) :=
      (hH_meas.comp (((hqMap_meas.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).indicator hD_split_meas
    rw [← lintegral_indicator hD_split_meas, Measure.volume_eq_prod,
      lintegral_prod _ hm.aemeasurable]
    simp_rw [show ∀ r : (Fin 2 → ℝ) × Vel3,
        (∫⁻ s, D_split.indicator (fun q ↦ H ((qMap q.1.1, q.1.2), q.2)) (r, s)) =
        (unitSquare ×ˢ velSet).indicator (fun r ↦
          ∫⁻ s in Set.Ioo 0 (exitTimeHS (qMap r.1, 0) r.2), H ((qMap r.1, r.2), s)) r from by
      intro r; by_cases hr : r ∈ unitSquare ×ˢ velSet
      · rw [Set.indicator_of_mem hr, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext s; by_cases hs : s ∈ Set.Ioo 0 (exitTimeHS (qMap r.1, 0) r.2)
        · rw [Set.indicator_of_mem (hD0_image.symm ▸ ⟨hr, hs⟩), Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem (fun h ↦ hs (hD0_image ▸ h).2), Set.indicator_of_notMem hs]
      · rw [Set.indicator_of_notMem hr]
        have h0 : ∀ s : ℝ, D_split.indicator (fun q ↦ H ((qMap q.1.1, q.1.2), q.2)) (r, s) = 0 :=
          fun s ↦ Set.indicator_of_notMem (fun h ↦ hr (by rw [hD0_image] at h; exact h.1)) _
        simp [h0]]
    rw [lintegral_indicator (measurableSet_unitSquare.prod hvel_meas)]
  have hmp_bdry_prod : MeasurePreserving (Prod.map qMap id)
      (volume.restrict (unitSquare ×ˢ velSet))
      (volume.restrict ((Set.univ : Set PeriodicBoundary) ×ˢ velSet)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact measurePreserving_unitSquare_to_periodicBoundary.prod (MeasurePreserving.id _)
  have hmeas_inner : Measurable (fun p : PeriodicBoundary × Vel3 ↦
      ∫⁻ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2), H (p, s)) := by
    rw [show (fun p : PeriodicBoundary × Vel3 ↦
          ∫⁻ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2), H (p, s)) =
        fun p ↦ ∫⁻ s, ({r : (PeriodicBoundary × Vel3) × ℝ |
          r.2 ∈ Set.Ioo 0 (exitTimeHS (r.1.1, 0) r.1.2)}).indicator H (p, s) by
      ext p; rw [← lintegral_indicator measurableSet_Ioo]; rfl]
    exact (hH_meas.indicator ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hexit_meas.comp measurable_fst)))).lintegral_prod_right'
  rw [hsplit_eq, htonelli, ← hmp_bdry_prod.map_eq,
    lintegral_map hmeas_inner hmp_bdry_prod.measurable]; rfl

private lemma gravPhaseCOV_integral_of_lintegral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {σ : ℝ} {velSet : Set Vel3} {exitTimeHS : PeriodicHalfSpace → Vel3 → ℝ}
    (hexit_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ exitTimeHS (p.1, 0) p.2))
    (hcov : ∀ {h : PeriodicHalfSpace → Vel3 → ENNReal}, Measurable (Function.uncurry h) →
      ∫⁻ p in (Set.univ : Set PeriodicBoundary) ×ˢ velSet,
        (∫⁻ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2),
          h (gravCharPosHS hφ (σ * s) 0 (p.1, 0) p.2)
              (gravCharVelHS hφ (σ * s) 0 (p.1, 0) p.2) *
            ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
      ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), h q.1 q.2)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in (Set.univ : Set PeriodicBoundary) ×ˢ velSet,
      (∫ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2),
        f (gravCharPosHS hφ (σ * s) 0 (p.1, 0) p.2)
            (gravCharVelHS hφ (σ * s) 0 (p.1, 0) p.2) *
          |inner ℝ outwardNormal3 p.2|) =
    ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  let μ₀ := volume.restrict ((Set.univ : Set PeriodicBoundary) ×ˢ velSet)
  let D_HS : Set ((PeriodicBoundary × Vel3) × ℝ) :=
    {r | r.2 ∈ Set.Ioo 0 (exitTimeHS (r.1.1, 0) r.1.2)}
  have hD_meas : MeasurableSet D_HS := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hexit_meas.comp measurable_fst))
  let ν := (μ₀.prod volume).restrict D_HS
  let wt : (PeriodicBoundary × Vel3) × ℝ → ENNReal :=
    fun r ↦ ENNReal.ofReal |inner ℝ outwardNormal3 r.1.2|
  have hwt_meas : Measurable wt := measurable_fluxWeight.comp (measurable_snd.comp measurable_fst)
  let Φ : (PeriodicBoundary × Vel3) × ℝ → PeriodicHalfSpace × Vel3 := fun r ↦
    (gravCharPosHS hφ (σ * r.2) 0 (r.1.1, 0) r.1.2, gravCharVelHS hφ (σ * r.2) 0 (r.1.1, 0) r.1.2)
  have hΦ_meas : Measurable Φ :=
    ((measurable_gravCharPosHS_joint hφ).comp (measurable_gravFlowArg σ)).prodMk
      ((measurable_gravCharVelHS_joint hφ).comp (measurable_gravFlowArg σ))
  have hmap_eq : Measure.map Φ (ν.withDensity wt) =
      volume.restrict (halfSpaceInterior ×ˢ (Set.univ : Set Vel3)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hΦ_meas hA, ← lintegral_indicator_one (hΦ_meas hA)]
    change ∫⁻ r, (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ENNReal)) r ∂ν.withDensity wt = _
    rw [lintegral_withDensity_eq_lintegral_mul ν hwt_meas (measurable_const.indicator (hΦ_meas hA))]
    simp_rw [show ∀ r, (wt * (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ENNReal))) r =
        A.indicator (fun _ ↦ (1 : ENNReal)) (Φ r) * wt r from fun r ↦ mul_comm _ _]
    have hpm : Measurable (D_HS.indicator fun r ↦
        A.indicator (fun _ ↦ (1 : ENNReal)) (Φ r) * wt r) :=
      (((measurable_const.indicator hA).comp hΦ_meas).mul hwt_meas).indicator hD_meas
    change ∫⁻ r in D_HS, A.indicator (fun _ ↦ (1 : ENNReal)) (Φ r) * wt r ∂(μ₀.prod volume) = _
    rw [← lintegral_indicator hD_meas, lintegral_prod _ hpm.aemeasurable]
    simp_rw [show ∀ p : PeriodicBoundary × Vel3,
        (∫⁻ s, D_HS.indicator (fun r ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (Φ r) * wt r) (p, s)) =
        ∫⁻ s in Set.Ioo 0 (exitTimeHS (p.1, 0) p.2),
          A.indicator (fun _ ↦ (1 : ENNReal)) (Φ (p, s)) * wt (p, s) from fun p ↦ by
      rw [← lintegral_indicator measurableSet_Ioo]; rfl]
    rw [hcov (h := fun y w ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (y, w))
      (measurable_const.indicator hA)]
    exact lintegral_indicator_one hA
  have hf_map : Integrable (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (Measure.map Φ (ν.withDensity wt)) := by rwa [hmap_eq]
  have hwt_lt : ∀ᵐ r ∂ν, wt r < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hf_ν : Integrable (fun r ↦ f (Φ r).1 (Φ r).2 * |inner ℝ outwardNormal3 r.1.2|) ν :=
    ((integrable_withDensity_iff hwt_meas hwt_lt).mp
      ((integrable_map_measure hf_map.aestronglyMeasurable hΦ_meas.aemeasurable).mp hf_map)).congr
      (Eventually.of_forall fun r ↦ by simp [wt, ENNReal.toReal_ofReal (abs_nonneg _)])
  have hint_map : ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 =
      ∫ r in D_HS, f (Φ r).1 (Φ r).2 * |inner ℝ outwardNormal3 r.1.2| ∂(μ₀.prod volume) := by
    rw [← hmap_eq, integral_map hΦ_meas.aemeasurable hf_map.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwt_meas hwt_lt]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by
      simp [wt, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm])
  rw [hint_map, ← integral_indicator hD_meas,
    integral_prod _ ((integrable_indicator_iff hD_meas).mpr hf_ν)]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only; rw [← integral_indicator measurableSet_Ioo]; rfl)

/-! ### 4. Main Phase-Space Change-of-Variables Theorems -/

private lemma gravPhaseCOV_bijection_of_duality (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {σ : ℝ} {velSet : Set Vel3} (hvel : MeasurableSet velSet)
    {exitTime exitTimeOpp : Pos3 → Vel3 → ℝ} {hitPosOpp : Pos3 → Vel3 → Pos3}
    {hitVelOpp : Pos3 → Vel3 → Vel3}
    (hlt_iff : ∀ {x : Pos3}, 0 ≤ x 2 → ∀ v s, 0 < s →
      (s < exitTime x v ↔ 0 < gravCharPos hφ (σ * s) 0 x v 2))
    (hpos_Ioo : ∀ {x : Pos3} {v : Vel3}, (0 < x 2 ∨ (x 2 = 0 ∧ v ∈ velSet)) →
      ∀ s, s ∈ Set.Ioo 0 (exitTime x v) → 0 < gravCharPos hφ (σ * s) 0 x v 2)
    (heq_of_hit : ∀ {y : Pos3} {w : Vel3} {s : ℝ}, 0 ≤ y 2 → 0 < s →
      gravCharPos hφ (-σ * s) 0 y w 2 = 0 → exitTimeOpp y w = s)
    (hhitPos_eq : ∀ y w, hitPosOpp y w = gravCharPos hφ (-σ * exitTimeOpp y w) 0 y w)
    (hhitVel_eq : ∀ y w, hitVelOpp y w = gravCharVel hφ (-σ * exitTimeOpp y w) 0 y w)
    (hopp_pos : ∀ {y : Pos3} {w : Vel3}, 0 < y 2 → 0 < exitTimeOpp y w)
    (hopp_third : ∀ {y : Pos3} {w : Vel3}, 0 < y 2 → hitPosOpp y w 2 = 0)
    (hopp_vel : ∀ {y : Pos3} {w : Vel3}, 0 < y 2 → hitVelOpp y w ∈ velSet) :
    let D : Set (Pos3 × Vel3) :=
      {p : Pos3 × Vel3 | p.2 ∈ velSet ∧ 0 < p.1 2 ∧ p.1 2 < exitTime (projBdry3CLM p.1) p.2}
    MeasurableSet D ∧ InjOn (gravCOVMap hφ σ) D ∧
      gravCOVMap hφ σ '' D = upperPos3 ×ˢ (Set.univ : Set Vel3) := by
  intro D
  have hD_meas : MeasurableSet D := by
    rw [show D = (Prod.snd ⁻¹' velSet) ∩
        ({p : Pos3 × Vel3 | (0 : ℝ) < p.1 2} ∩ {p | (0 : ℝ) < (gravCOVMap hφ σ p).1 2}) by
      ext p; simp only [D, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      have h0 : 0 ≤ projBdry3CLM p.1 2 := by simp [projBdry3CLM_apply]
      constructor <;> rintro ⟨hv, hs, h3⟩
      · exact ⟨hv, hs, by simpa [gravCOVMap, gravCharPos_apply] using (hlt_iff h0 p.2 _ hs).mp h3⟩
      · exact ⟨hv, hs, (hlt_iff h0 p.2 _ hs).mpr (by
          simpa [gravCOVMap, gravCharPos_apply] using h3)⟩]
    exact (hvel.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const ((measurable_pos3_coord 2).comp measurable_fst)).inter
        (measurableSet_lt measurable_const
          ((measurable_pos3_coord 2).comp (continuous_gravCOVMap hφ σ).measurable.fst)))
  have hinj : InjOn (gravCOVMap hφ σ) D := by
    intro p₁ hp₁ p₂ hp₂ heq
    set y := (gravCOVMap hφ σ p₁).1; set w := (gravCOVMap hφ σ p₁).2
    have hrec : ∀ p ∈ D, gravCOVMap hφ σ p = (y, w) → p.1 2 = exitTimeOpp y w ∧
        projBdry3CLM p.1 = hitPosOpp y w ∧ p.2 = hitVelOpp y w := by
      intro p hp hpeq; have hx0 : projBdry3CLM p.1 2 = 0 := by simp [projBdry3CLM_apply]
      have hypos : 0 < y 2 := by
        rw [show y = gravCharPos hφ (σ * p.1 2) 0 (projBdry3CLM p.1) p.2 by
          rw [show y = (gravCOVMap hφ σ p).1 from (congrArg Prod.fst hpeq).symm]
          simp [gravCOVMap, gravCharPos_apply]]
        exact hpos_Ioo (Or.inr ⟨hx0, hp.1⟩) _ ⟨hp.2.1, hp.2.2⟩
      have hback : gravCharFlow hφ (-σ * p.1 2) (y, w) = (projBdry3CLM p.1, p.2) := by
        rw [← hpeq]; simp only [gravCOVMap, ← gravCharFlow_add,
          show σ * p.1 2 + -σ * p.1 2 = 0 by ring, gravCharFlow_zero]
      have htopp : exitTimeOpp y w = p.1 2 :=
        heq_of_hit hypos.le hp.2.1 (by rw [gravCharPos_apply, sub_zero, hback]; exact hx0)
      exact ⟨htopp.symm, by rw [hhitPos_eq, htopp, gravCharPos_apply, sub_zero, hback],
        by rw [hhitVel_eq, htopp, gravCharVel_apply, sub_zero, hback]⟩
    have h1 := hrec p₁ hp₁ rfl; have h2 := hrec p₂ hp₂ heq.symm
    ext i
    · fin_cases i
      · simpa [projBdry3CLM_apply] using congrArg (fun x : Pos3 ↦ x 0) (h1.2.1.trans h2.2.1.symm)
      · simpa [projBdry3CLM_apply] using congrArg (fun x : Pos3 ↦ x 1) (h1.2.1.trans h2.2.1.symm)
      · exact h1.1.trans h2.1.symm
    · exact congrArg (fun v : Vel3 ↦ v i) (h1.2.2.trans h2.2.2.symm)
  have himg : gravCOVMap hφ σ '' D = upperPos3 ×ˢ (Set.univ : Set Vel3) := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      have hx0 : projBdry3CLM p.1 2 = 0 := by simp [projBdry3CLM_apply]
      exact ⟨by simpa [upperPos3, gravCOVMap, gravCharPos_apply] using
        hpos_Ioo (Or.inr ⟨hx0, hp.1⟩) _ ⟨hp.2.1, hp.2.2⟩, trivial⟩
    · rintro ⟨hy, _⟩; have hy' : 0 < q.1 2 := hy
      set s := exitTimeOpp q.1 q.2; set xo := hitPosOpp q.1 q.2; set vo := hitVelOpp q.1 q.2
      have hs_pos : 0 < s := hopp_pos hy'; have hxo2 : xo 2 = 0 := hopp_third hy'
      let x : Pos3 := WithLp.toLp 2 ![xo 0, xo 1, s]
      have hpb : projBdry3CLM x = xo := by ext i; fin_cases i <;> simp [x, projBdry3CLM_apply, hxo2]
      have hflow : gravCharFlow hφ (σ * s) (xo, vo) = q := by
        rw [show (xo, vo) = gravCharFlow hφ (-σ * s) q from
          Prod.ext (by simp [xo, s, hhitPos_eq, gravCharPos_apply])
            (by simp [vo, s, hhitVel_eq, gravCharVel_apply]),
          ← gravCharFlow_add, show -σ * s + σ * s = 0 by ring, gravCharFlow_zero]
      refine ⟨(x, vo), ⟨hopp_vel hy', by simp [x, hs_pos], ?_⟩, ?_⟩
      · rw [show x 2 = s by simp [x], hpb, hlt_iff hxo2.ge vo s hs_pos]
        simpa [gravCharPos_apply, hflow] using hy'
      · simp only [gravCOVMap, hpb, show x 2 = s by simp [x], hflow]
  exact ⟨hD_meas, hinj, himg⟩

/-- Backward phase-space change of variables (`ENNReal`-valued `lintegral` form): integrating
over `𝕋² × (0, ∞) × ℝ³` equals integrating along backward characteristics launched from the
outgoing boundary `Γ_+ = 𝕋² × {v₃ < 0}` with flux weight `|n · v|`. -/
theorem gravBackwardCOV_lintegral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in outgoingPhaseBdry,
      (∫⁻ s in Set.Ioo 0 (gravBackwardExitTimeHS hφ (p.1, 0) p.2),
        f (gravCharPosHS hφ t (t + s) (p.1, 0) p.2)
            (gravCharVelHS hφ t (t + s) (p.1, 0) p.2) *
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
    ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  have ⟨hD, hinj, himg⟩ := gravPhaseCOV_bijection_of_duality hφ (σ := -1)
    measurableSet_outgoingVelSet (exitTime := gravBackwardExitTime hφ)
    (exitTimeOpp := gravForwardExitTime hφ) (hitPosOpp := gravXfCover hφ)
    (hitVelOpp := gravVfCover hφ)
    (fun hx v _ hs ↦ by simpa [neg_one_mul] using lt_gravBackwardExitTime_iff hφ hx v hs)
    (fun hxv _ hs ↦ by simpa [neg_one_mul] using gravCharPos_neg_pos_of_mem_Ioo hφ hxv hs)
    (fun hy hs hh ↦ (gravForwardExitTime_eq_of_hit hφ hy hs (by simpa using hh)).1)
    (fun y w ↦ by simp [gravXfCover_apply]) (fun y w ↦ by simp [gravVfCover_apply])
    (fun hy ↦ gravForwardExitTime_pos hφ (Or.inl hy))
    (fun hy ↦ gravXfCover_third_eq_zero hφ (Or.inl hy))
    (fun hy ↦ gravVfCover_mem_outgoing hφ (Or.inl hy))
  rw [outgoingPhaseBdry_def, ← gravPhaseCOV_lintegral_of_cover hφ (σ := -1) (by norm_num)
    measurableSet_outgoingVelSet (gravBackwardExitTime_latticeShift hφ)
    (gravBackwardExitTime_eq_HS hφ) (measurable_gravTb_bdry hφ) hD hinj himg hf]
  refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_outgoingVelSet) fun p _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [gravCharPosHS_shift hφ t (t + s), gravCharVelHS_shift hφ t (t + s),
    show t - (t + s) = -1 * s by ring]

/-- Forward phase-space change of variables (`ENNReal`-valued `lintegral` form): integrating
over `𝕋² × (0, ∞) × ℝ³` equals integrating along forward characteristics launched from the
incoming boundary `Γ_- = 𝕋² × {v₃ > 0}` with flux weight `|n · v|`. -/
theorem gravForwardCOV_lintegral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in incomingPhaseBdry,
      (∫⁻ s in Set.Ioo 0 (gravForwardExitTimeHS hφ (p.1, 0) p.2),
        f (gravCharPosHS hφ t (t - s) (p.1, 0) p.2)
            (gravCharVelHS hφ t (t - s) (p.1, 0) p.2) *
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
    ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  have ⟨hD, hinj, himg⟩ := gravPhaseCOV_bijection_of_duality hφ (σ := 1)
    measurableSet_incomingVelSet (exitTime := gravForwardExitTime hφ)
    (exitTimeOpp := gravBackwardExitTime hφ) (hitPosOpp := gravXbCover hφ)
    (hitVelOpp := gravVbCover hφ)
    (fun hx v _ hs ↦ by simpa [one_mul] using lt_gravForwardExitTime_iff hφ hx v hs)
    (fun hxv _ hs ↦ by simpa [one_mul] using gravCharPos_pos_of_mem_Ioo hφ hxv hs)
    (fun hy hs hh ↦ (gravBackwardExitTime_eq_of_hit hφ hy hs (by simpa using hh)).1)
    (fun y w ↦ by simp [gravXbCover_apply]) (fun y w ↦ by simp [gravVbCover_apply])
    (fun hy ↦ gravBackwardExitTime_pos hφ (Or.inl hy))
    (fun hy ↦ gravXbCover_third_eq_zero hφ (Or.inl hy))
    (fun hy ↦ gravVbCover_mem_incoming hφ (Or.inl hy))
  rw [incomingPhaseBdry_def, ← gravPhaseCOV_lintegral_of_cover hφ (σ := 1) (by norm_num)
    measurableSet_incomingVelSet (gravForwardExitTime_latticeShift hφ)
    (gravForwardExitTime_eq_HS hφ) (measurable_gravTf_bdry hφ) hD hinj himg hf]
  refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_incomingVelSet) fun p _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [gravCharPosHS_shift hφ t (t - s), gravCharVelHS_shift hφ t (t - s),
    show t - (t - s) = 1 * s by ring]

/-- Backward phase-space change of variables (Bochner `ℝ`-valued `integral` form). -/
theorem gravBackwardCOV_integral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in outgoingPhaseBdry,
      (∫ s in Set.Ioo 0 (gravBackwardExitTimeHS hφ (p.1, 0) p.2),
        f (gravCharPosHS hφ t (t + s) (p.1, 0) p.2)
            (gravCharVelHS hφ t (t + s) (p.1, 0) p.2) *
          |inner ℝ outwardNormal3 p.2|) =
    ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  have hs : ∀ (a s : ℝ), a - (a + s) = -1 * s := fun a s ↦ by ring
  simp_rw [gravCharPosHS_shift hφ t, gravCharVelHS_shift hφ t, hs]
  rw [outgoingPhaseBdry_def]
  exact gravPhaseCOV_integral_of_lintegral hφ (σ := -1) (measurable_gravTb_bdry hφ) (fun {h} hh ↦ by
    have h0 := gravBackwardCOV_lintegral hφ 0 hh
    simp_rw [gravCharPosHS_shift hφ 0, gravCharVelHS_shift hφ 0, hs] at h0
    rwa [outgoingPhaseBdry_def] at h0) hf

/-- Forward phase-space change of variables (Bochner `ℝ`-valued `integral` form). -/
theorem gravForwardCOV_integral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in incomingPhaseBdry,
      (∫ s in Set.Ioo 0 (gravForwardExitTimeHS hφ (p.1, 0) p.2),
        f (gravCharPosHS hφ t (t - s) (p.1, 0) p.2)
            (gravCharVelHS hφ t (t - s) (p.1, 0) p.2) *
          |inner ℝ outwardNormal3 p.2|) =
    ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  have hs : ∀ (a s : ℝ), a - (a - s) = 1 * s := fun a s ↦ by ring
  simp_rw [gravCharPosHS_shift hφ t, gravCharVelHS_shift hφ t, hs]
  rw [incomingPhaseBdry_def]
  exact gravPhaseCOV_integral_of_lintegral hφ (σ := 1) (measurable_gravTf_bdry hφ) (fun {h} hh ↦ by
    have h0 := gravForwardCOV_lintegral hφ 0 hh
    simp_rw [gravCharPosHS_shift hφ 0, gravCharVelHS_shift hφ 0, hs] at h0
    rwa [incomingPhaseBdry_def] at h0) hf

/-! ### 5. Boundary-to-Boundary Change-of-Variables Theorems -/

private lemma iSup_min_ofReal_mul_eq_one {t : ℝ} (ht : 0 < t) :
    (⨆ n : ℕ, min (ENNReal.ofReal (((n : ℝ) + 1) * t)) 1) = 1 := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_right _ _) ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
  refine le_trans ?_ (le_iSup (fun n : ℕ ↦ min (ENNReal.ofReal (((n : ℝ) + 1) * t)) 1) n)
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * t := ((div_lt_iff₀ ht).mp (lt_trans hn (lt_add_one _))).le
  exact le_min (by simpa using ENNReal.ofReal_le_ofReal h1) le_rfl

private lemma ofReal_min_mul_inv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (min t ((n : ℝ) + 1)⁻¹) * ((n : ENNReal) + 1) =
      min (ENNReal.ofReal (((n : ℝ) + 1) * t)) 1 := by
  set ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hε_inv : ENNReal.ofReal ε⁻¹ = (n : ENNReal) + 1 := by
    rw [inv_inv, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [← hε_inv, ← ENNReal.ofReal_mul (le_min ht.le hε.le),
    show min t ε * ε⁻¹ = min (((n : ℝ) + 1) * t) 1 by
      rcases le_total t ε with hle | hge
      · rw [min_eq_left hle, min_eq_left (by
          have : t * ε⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hε).mpr hle
          simpa [ε, mul_comm] using this)]; simp [ε, mul_comm]
      · rw [min_eq_right hge, mul_inv_cancel₀ hε.ne', min_eq_right (by
          have : 1 ≤ t * ε⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hε).mpr hge
          simpa [ε, mul_comm] using this)]]
  rcases le_total (((n : ℝ) + 1) * t) 1 with hle | hge
  · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_one.mpr hle)]
  · rw [min_eq_right hge, ENNReal.ofReal_one, min_eq_right (ENNReal.one_le_ofReal.mpr hge)]

private lemma lintegral_Ioo_bdry_slab (n : ℕ) {T : ℝ} (hT : 0 < T) (C : ENNReal)
    {A : Set ℝ} (hA : MeasurableSet A) (hvol : volume (A ∩ Set.Ioo 0 T) =
      ENNReal.ofReal (min T ((n : ℝ) + 1)⁻¹)) :
    (∫⁻ s in Set.Ioo 0 T, A.indicator (fun _ ↦ C * ((n : ENNReal) + 1)) s) =
      C * min (ENNReal.ofReal (((n : ℝ) + 1) * T)) 1 := by
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, setLIntegral_const, hvol, mul_assoc,
    mul_comm ((n : ENNReal) + 1), ofReal_min_mul_inv n hT]

/-- Outgoing-to-incoming boundary change of variables (`ENNReal`-valued `lintegral` form):
the backward boundary map `(x, v) ↦ (x_b(x, v), v_b(x, v))` pushes the flux measure
`|n · v| dS_x dv` on `Γ_+` forward to the flux measure `|n · v| dS_x dv` on `Γ_-`. -/
theorem gravBdryCOV_outgoing_lintegral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {f : PeriodicBoundary → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in outgoingPhaseBdry,
      f (gravXb hφ (p.1, 0) p.2) (gravVb hφ (p.1, 0) p.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
    ∫⁻ q in incomingPhaseBdry,
      f q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2| := by
  let L : ℕ → PeriodicBoundary × Vel3 → ENNReal := fun n p ↦
    Function.uncurry f (gravXbVbTrunc hφ ((p.1, 0), p.2)) *
      ENNReal.ofReal |inner ℝ outwardNormal3 p.2| *
      min (ENNReal.ofReal (((n : ℝ) + 1) * gravTbTrunc hφ ((p.1, 0), p.2))) 1
  let R : ℕ → PeriodicBoundary × Vel3 → ENNReal := fun n q ↦
    f q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2| *
      min (ENNReal.ofReal (((n : ℝ) + 1) * gravTfTrunc hφ ((q.1, 0), q.2))) 1
  have hstep : ∀ n : ℕ,
      (∫⁻ p in outgoingPhaseBdry, L n p) = ∫⁻ q in incomingPhaseBdry, R n q := by
    intro n; set ε : ℝ := ((n : ℝ) + 1)⁻¹
    let S : Set (PeriodicHalfSpace × Vel3) :=
      {r | r.1 ∈ halfSpaceInterior ∧ gravTbTrunc hφ r < ε}
    have hS_meas : MeasurableSet S :=
      (measurableSet_halfSpaceInterior.preimage measurable_fst).inter
        (measurableSet_lt (measurable_gravTbTrunc hφ) measurable_const)
    let F : PeriodicHalfSpace → Vel3 → ENNReal := fun y w ↦
      S.indicator (fun r ↦ ((n : ENNReal) + 1) * Function.uncurry f (gravXbVbTrunc hφ r)) (y, w)
    have hF_meas : Measurable (Function.uncurry F) :=
      (measurable_const.mul (hf.comp (measurable_gravXbVbTrunc hφ))).indicator hS_meas
    have heq := (gravBackwardCOV_lintegral hφ 0 hF_meas).trans
      (gravForwardCOV_lintegral hφ 0 hF_meas).symm
    have hslab : ∀ {T : ℝ} (hT : 0 < T) {A : Set ℝ} (hA : MeasurableSet A)
        (hvol : volume (A ∩ Set.Ioo 0 T) = ENNReal.ofReal (min T ε))
        (γ : ℝ → PeriodicHalfSpace × Vel3) (val wt : ENNReal),
        (∀ s ∈ Set.Ioo 0 T, (γ s ∈ S ↔ s ∈ A) ∧
          (s ∈ A → Function.uncurry f (gravXbVbTrunc hφ (γ s)) = val)) →
        (∫⁻ s in Set.Ioo 0 T, F (γ s).1 (γ s).2 * wt) =
          val * wt * min (ENNReal.ofReal (((n : ℝ) + 1) * T)) 1 := by
      intro T hT A hA hvol γ val wt hγ
      rw [show (∫⁻ s in Set.Ioo 0 T, F (γ s).1 (γ s).2 * wt) =
          ∫⁻ s in Set.Ioo 0 T, A.indicator (fun _ ↦ val * wt * ((n : ENNReal) + 1)) s from
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [F]; by_cases hA' : s ∈ A
          · rw [Set.indicator_of_mem ((hγ s hs).1.mpr hA'), Set.indicator_of_mem hA',
              (hγ s hs).2 hA']; ring
          · rw [Set.indicator_of_notMem (fun h ↦ hA' ((hγ s hs).1.mp h)),
              Set.indicator_of_notMem hA', zero_mul],
        lintegral_Ioo_bdry_slab n hT _ hA hvol]
    have hlhs : ∫⁻ p in outgoingPhaseBdry,
        (∫⁻ s in Set.Ioo 0 (gravBackwardExitTimeHS hφ (p.1, 0) p.2),
          F (gravCharPosHS hφ 0 (0 + s) (p.1, 0) p.2)
              (gravCharVelHS hφ 0 (0 + s) (p.1, 0) p.2) *
            ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) = ∫⁻ p in outgoingPhaseBdry, L n p := by
      refine setLIntegral_congr_fun measurableSet_outgoingPhaseBdry fun p hp ↦ ?_
      have hpv : p.2 ∈ outgoingVelSet :=
        (mem_outgoingVelSet_iff p.2).mpr ((mem_outgoingPhaseBdry_iff p).mp hp)
      set tb := gravBackwardExitTimeHS hφ (p.1, 0) p.2
      have htb_pos : 0 < tb := by
        rw [show tb = gravBackwardExitTimeHS hφ (p.1, 0) p.2 from rfl, gravBackwardExitTimeHS_apply]
        exact gravBackwardExitTime_pos hφ (Or.inr ⟨by simp, hpv⟩)
      have hres := hslab htb_pos (A := {s : ℝ | tb - s < ε})
        (measurableSet_lt (measurable_const.sub measurable_id) measurable_const) (by
          rw [show {s : ℝ | tb - s < ε} ∩ Set.Ioo 0 tb = Set.Ioo (max 0 (tb - ε)) tb by
            ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, max_lt_iff]
            exact ⟨fun h ↦ ⟨⟨h.2.1, by linarith [h.1]⟩, h.2.2⟩,
              fun h ↦ ⟨by linarith [h.1.2], h.1.1, h.2⟩⟩, Real.volume_Ioo]
          congr 1; rcases le_total tb ε with hle | hge
          · rw [max_eq_left (by linarith), min_eq_left hle, sub_zero]
          · rw [max_eq_right (by linarith), min_eq_right hge, sub_sub_cancel])
        (fun s ↦ (gravCharPosHS hφ 0 (0 + s) (p.1, 0) p.2, gravCharVelHS hφ 0 (0 + s) (p.1, 0) p.2))
        (f (gravXb hφ (p.1, 0) p.2) (gravVb hφ (p.1, 0) p.2))
        (ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) (fun s hs ↦ by
          rw [gravCharPosHS_shift hφ 0 (0 + s), gravCharVelHS_shift hφ 0 (0 + s),
            show (0 : ℝ) - (0 + s) = -s by ring]
          have hsh := gravBackwardExit_gravChar_neg_eq hφ hpv hs
          have hy0 : 0 ≤ (gravCharPosHS hφ (-s) 0 (p.1, 0) p.2).2 :=
            ((mem_halfSpaceInterior_iff _).mp hsh.1).le
          refine ⟨by simp only [S, mem_ofPred_eq, gravTbTrunc, hy0, ↓reduceIte, hsh.1, true_and,
            hsh.2.1]; rfl, fun _ ↦ ?_⟩
          rw [gravXbVbTrunc_eq hφ _ _ hy0, hsh.2.2.1, hsh.2.2.2]; rfl)
      rw [hres]; dsimp only [L]
      rw [gravXbVbTrunc_eq hφ (p.1, 0) p.2 le_rfl]; simp [gravTbTrunc, tb]
    have hrhs : ∫⁻ q in incomingPhaseBdry,
        (∫⁻ s in Set.Ioo 0 (gravForwardExitTimeHS hφ (q.1, 0) q.2),
          F (gravCharPosHS hφ 0 (0 - s) (q.1, 0) q.2)
              (gravCharVelHS hφ 0 (0 - s) (q.1, 0) q.2) *
            ENNReal.ofReal |inner ℝ outwardNormal3 q.2|) = ∫⁻ q in incomingPhaseBdry, R n q := by
      refine setLIntegral_congr_fun measurableSet_incomingPhaseBdry fun q hq ↦ ?_
      have hqv : q.2 ∈ incomingVelSet :=
        (mem_incomingVelSet_iff q.2).mpr ((mem_incomingPhaseBdry_iff q).mp hq)
      set tf := gravForwardExitTimeHS hφ (q.1, 0) q.2
      have htf_pos : 0 < tf := by
        rw [show tf = gravForwardExitTimeHS hφ (q.1, 0) q.2 from rfl, gravForwardExitTimeHS_apply]
        exact gravForwardExitTime_pos hφ (Or.inr ⟨by simp, hqv⟩)
      have hres := hslab htf_pos (A := {s : ℝ | s < ε})
        (measurableSet_lt measurable_id measurable_const) (by
          rw [show {s : ℝ | s < ε} ∩ Set.Ioo 0 tf = Set.Ioo 0 (min tf ε) by
            ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, lt_min_iff]; tauto,
            Real.volume_Ioo, sub_zero])
        (fun s ↦ (gravCharPosHS hφ 0 (0 - s) (q.1, 0) q.2, gravCharVelHS hφ 0 (0 - s) (q.1, 0) q.2))
        (f q.1 q.2) (ENNReal.ofReal |inner ℝ outwardNormal3 q.2|) (fun s hs ↦ by
          rw [gravCharPosHS_shift hφ 0 (0 - s), gravCharVelHS_shift hφ 0 (0 - s),
            show (0 : ℝ) - (0 - s) = s by ring]
          have hsh := gravBackwardExit_gravChar_pos_eq hφ hqv hs
          have hy0 : 0 ≤ (gravCharPosHS hφ s 0 (q.1, 0) q.2).2 :=
            ((mem_halfSpaceInterior_iff _).mp hsh.1).le
          refine ⟨by simp only [S, mem_ofPred_eq, gravTbTrunc, hy0, ↓reduceIte, hsh.1, true_and,
            hsh.2.1], fun _ ↦ ?_⟩
          rw [gravXbVbTrunc_eq hφ _ _ hy0, hsh.2.2.1, hsh.2.2.2]; rfl)
      rw [hres]; dsimp only [R]; simp [gravTfTrunc, tf]
    rw [← hlhs, ← hrhs]; exact heq
  have hwt_m : Measurable (fun p : PeriodicBoundary × Vel3 ↦
      ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) := measurable_fluxWeight.comp measurable_snd
  have hmeas_L : ∀ n, Measurable (L n) := fun n ↦
    ((hf.comp ((measurable_gravXbVbTrunc hφ).comp measurable_bdryLift)).mul hwt_m).mul
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_gravTbTrunc hφ).comp measurable_bdryLift))).min measurable_const)
  have hmeas_R : ∀ n, Measurable (R n) := fun n ↦
    (hf.mul hwt_m).mul ((ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_gravTfTrunc hφ).comp measurable_bdryLift))).min measurable_const)
  have hmono_L : Monotone L := fun _ _ hnm p ↦ by
    dsimp only [L]; gcongr
    simpa [gravTbTrunc, gravBackwardExitTimeHS_apply] using gravBackwardExitTime_nonneg hφ _ _
  have hmono_R : Monotone R := fun _ _ hnm q ↦ by
    dsimp only [R]; gcongr
    simpa [gravTfTrunc, gravForwardExitTimeHS_apply] using gravForwardExitTime_nonneg hφ _ _
  have hsup := iSup_congr hstep
  rw [← lintegral_iSup hmeas_L hmono_L, ← lintegral_iSup hmeas_R hmono_R] at hsup
  refine (setLIntegral_congr_fun measurableSet_outgoingPhaseBdry fun p hp ↦ ?_).symm.trans <|
    hsup.trans (setLIntegral_congr_fun measurableSet_incomingPhaseBdry fun q hq ↦ ?_)
  · dsimp only [L]; rw [← ENNReal.mul_iSup, gravXbVbTrunc_eq hφ (p.1, 0) p.2 le_rfl,
      iSup_min_ofReal_mul_eq_one (by
        simpa [gravTbTrunc, gravBackwardExitTimeHS_apply] using gravBackwardExitTime_pos hφ
          (Or.inr ⟨by simp, (mem_outgoingVelSet_iff p.2).mpr
            ((mem_outgoingPhaseBdry_iff p).mp hp)⟩)), mul_one]; rfl
  · dsimp only [R]; rw [← ENNReal.mul_iSup, iSup_min_ofReal_mul_eq_one (by
      simpa [gravTfTrunc, gravForwardExitTimeHS_apply] using gravForwardExitTime_pos hφ
        (Or.inr ⟨by simp, (mem_incomingVelSet_iff q.2).mpr
          ((mem_incomingPhaseBdry_iff q).mp hq)⟩)), mul_one]

/-- Incoming-to-outgoing boundary change of variables (`ENNReal`-valued `lintegral` form):
the forward boundary map `(x, v) ↦ (x_f(x, v), v_f(x, v))` pushes the flux measure
`|n · v| dS_x dv` on `Γ_-` forward to the flux measure `|n · v| dS_x dv` on `Γ_+`. -/
theorem gravBdryCOV_incoming_lintegral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {f : PeriodicBoundary → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ q in incomingPhaseBdry,
      f (gravXf hφ (q.1, 0) q.2) (gravVf hφ (q.1, 0) q.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 q.2| =
    ∫⁻ p in outgoingPhaseBdry,
      f p.1 p.2 * ENNReal.ofReal |inner ℝ outwardNormal3 p.2| := by
  let h : PeriodicBoundary → Vel3 → ENNReal := fun x v ↦
    Function.uncurry f (gravXfVfTrunc hφ ((x, 0), v))
  have hout := gravBdryCOV_outgoing_lintegral hφ (f := h)
    (hf.comp ((measurable_gravXfVfTrunc hφ).comp measurable_bdryLift))
  have hlhs : ∫⁻ p in outgoingPhaseBdry,
      h (gravXb hφ (p.1, 0) p.2) (gravVb hφ (p.1, 0) p.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
      ∫⁻ p in outgoingPhaseBdry, f p.1 p.2 * ENNReal.ofReal |inner ℝ outwardNormal3 p.2| := by
    refine setLIntegral_congr_fun measurableSet_outgoingPhaseBdry fun p hp ↦ ?_
    have hpv := (mem_outgoingVelSet_iff p.2).mpr ((mem_outgoingPhaseBdry_iff p).mp hp)
    dsimp only [h]; rw [gravXfVfTrunc_eq hφ _ _ le_rfl]
    set x₀ := halfSpaceLift (p.1, 0); have hx₀2 : x₀ 2 = 0 := by simp [x₀]
    have hdual := gravForwardExit_gravXb_eq hφ hx₀2 hpv
    have hproj_xb : projToHalfSpace (gravXbCover hφ x₀ p.2) = (gravXb hφ (p.1, 0) p.2, 0) := by
      rw [projToHalfSpace_apply, gravXb_apply, gravXbCover_third_eq_zero hφ (Or.inr ⟨hx₀2, hpv⟩)]
    rw [show gravXf hφ (gravXb hφ (p.1, 0) p.2, 0) (gravVb hφ (p.1, 0) p.2) = p.1 by
          rw [← hproj_xb, gravVb_apply, ← projToBoundary_gravXfCover, hdual.2.1]
          simpa [projToHalfSpace_apply] using congrArg Prod.fst (projToHalfSpace_halfSpaceLift _),
      show gravVf hφ (gravXb hφ (p.1, 0) p.2, 0) (gravVb hφ (p.1, 0) p.2) = p.2 by
          rw [← hproj_xb, gravVb_apply, ← gravVfCover_eq_gravVf, hdual.2.2]]; rfl
  have hrhs : ∫⁻ q in incomingPhaseBdry, h q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2| =
      ∫⁻ q in incomingPhaseBdry, f (gravXf hφ (q.1, 0) q.2) (gravVf hφ (q.1, 0) q.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 q.2| :=
    setLIntegral_congr_fun measurableSet_incomingPhaseBdry fun q _ ↦ by
      dsimp only [h]; rw [gravXfVfTrunc_eq hφ _ _ le_rfl]; rfl
  rw [hlhs, hrhs] at hout; exact hout.symm

private lemma gravBdryCOV_integral_of_lintegral
    {S₁ S₂ : Set (PeriodicBoundary × Vel3)}
    {T : PeriodicBoundary × Vel3 → PeriodicBoundary × Vel3} (hT : Measurable T)
    (hl : ∀ {g : PeriodicBoundary → Vel3 → ENNReal}, Measurable (Function.uncurry g) →
      ∫⁻ p in S₁, g (T p).1 (T p).2 * ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
      ∫⁻ q in S₂, g q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2|)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicBoundary × Vel3 ↦
      f q.1 q.2 * |inner ℝ outwardNormal3 q.2|) S₂) :
    ∫ p in S₁, f (T p).1 (T p).2 * |inner ℝ outwardNormal3 p.2| =
    ∫ q in S₂, f q.1 q.2 * |inner ℝ outwardNormal3 q.2| := by
  let wt : PeriodicBoundary × Vel3 → ENNReal :=
    fun p ↦ ENNReal.ofReal |inner ℝ outwardNormal3 p.2|
  have hwt_meas : Measurable wt := measurable_fluxWeight.comp measurable_snd
  have hmap_eq : Measure.map T ((volume.restrict S₁).withDensity wt) =
      (volume.restrict S₂).withDensity wt := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hT hA, ← lintegral_indicator_one (hT hA), ← lintegral_indicator_one hA]
    change ∫⁻ p, (T ⁻¹' A).indicator (fun _ ↦ (1 : ENNReal)) p
        ∂(volume.restrict S₁).withDensity wt =
      ∫⁻ q, A.indicator (fun _ ↦ (1 : ENNReal)) q ∂(volume.restrict S₂).withDensity wt
    rw [lintegral_withDensity_eq_lintegral_mul _ hwt_meas (measurable_const.indicator (hT hA)),
      lintegral_withDensity_eq_lintegral_mul _ hwt_meas (measurable_const.indicator hA)]
    simp_rw [show ∀ p, (wt * (T ⁻¹' A).indicator (fun _ ↦ (1 : ENNReal))) p =
        A.indicator (fun _ ↦ (1 : ENNReal)) (T p) * wt p from fun _ ↦ mul_comm _ _,
      show ∀ q, (wt * A.indicator (fun _ ↦ (1 : ENNReal))) q =
        A.indicator (fun _ ↦ (1 : ENNReal)) q * wt q from fun _ ↦ mul_comm _ _]
    exact hl (g := fun x v ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (x, v))
      (measurable_const.indicator hA)
  have hwt_lt : ∀ S, ∀ᵐ p ∂volume.restrict S, wt p < ∞ :=
    fun _ ↦ Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hf2 : Integrable (fun q : PeriodicBoundary × Vel3 ↦ f q.1 q.2)
      ((volume.restrict S₂).withDensity wt) :=
    (integrable_withDensity_iff hwt_meas (hwt_lt S₂)).mpr
      (hf.congr (Eventually.of_forall fun q ↦ by simp [wt, ENNReal.toReal_ofReal (abs_nonneg _)]))
  have hint := integral_map hT.aemeasurable (hmap_eq.symm ▸ hf2.aestronglyMeasurable)
  rw [hmap_eq, integral_withDensity_eq_integral_toReal_smul hwt_meas (hwt_lt S₂),
    integral_withDensity_eq_integral_toReal_smul hwt_meas (hwt_lt S₁)] at hint
  refine (integral_congr_ae (Eventually.of_forall fun p ↦ by
    simp [wt, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm])).trans <|
    hint.symm.trans (integral_congr_ae (Eventually.of_forall fun q ↦ by
      simp [wt, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]))

/-- Outgoing-to-incoming boundary change of variables (Bochner `ℝ`-valued `integral` form). -/
theorem gravBdryCOV_outgoing_integral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicBoundary × Vel3 ↦
      f q.1 q.2 * |inner ℝ outwardNormal3 q.2|) incomingPhaseBdry) :
    ∫ p in outgoingPhaseBdry,
      f (gravXb hφ (p.1, 0) p.2) (gravVb hφ (p.1, 0) p.2) * |inner ℝ outwardNormal3 p.2| =
    ∫ q in incomingPhaseBdry, f q.1 q.2 * |inner ℝ outwardNormal3 q.2| := by
  have heq : ∀ p : PeriodicBoundary × Vel3,
      gravXbVbTrunc hφ ((p.1, 0), p.2) = (gravXb hφ (p.1, 0) p.2, gravVb hφ (p.1, 0) p.2) :=
    fun p ↦ gravXbVbTrunc_eq hφ _ _ le_rfl
  simpa [heq] using gravBdryCOV_integral_of_lintegral
    (T := fun p ↦ gravXbVbTrunc hφ ((p.1, 0), p.2))
    ((measurable_gravXbVbTrunc hφ).comp measurable_bdryLift)
    (fun hg ↦ by simpa [heq] using gravBdryCOV_outgoing_lintegral hφ hg) hf

/-- Incoming-to-outgoing boundary change of variables (Bochner `ℝ`-valued `integral` form). -/
theorem gravBdryCOV_incoming_integral (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun p : PeriodicBoundary × Vel3 ↦
      f p.1 p.2 * |inner ℝ outwardNormal3 p.2|) outgoingPhaseBdry) :
    ∫ q in incomingPhaseBdry,
      f (gravXf hφ (q.1, 0) q.2) (gravVf hφ (q.1, 0) q.2) * |inner ℝ outwardNormal3 q.2| =
    ∫ p in outgoingPhaseBdry, f p.1 p.2 * |inner ℝ outwardNormal3 p.2| := by
  have heq : ∀ q : PeriodicBoundary × Vel3,
      gravXfVfTrunc hφ ((q.1, 0), q.2) = (gravXf hφ (q.1, 0) q.2, gravVf hφ (q.1, 0) q.2) :=
    fun q ↦ gravXfVfTrunc_eq hφ _ _ le_rfl
  simpa [heq] using gravBdryCOV_integral_of_lintegral
    (T := fun q ↦ gravXfVfTrunc hφ ((q.1, 0), q.2))
    ((measurable_gravXfVfTrunc hφ).comp measurable_bdryLift)
    (fun hg ↦ by simpa [heq] using gravBdryCOV_incoming_lintegral hφ hg) hf

end KineticTransport
