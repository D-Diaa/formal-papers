module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Maximization over Euclidean Ball-Slab Intersections

Closed-form linear maximization over the intersection of a closed Euclidean ball and a hyperplane
slab in an arbitrary real inner product space, together with trigonometric and algebraic
simplifications, constructive attainment without finite-dimensionality or compactness assumptions,
and concrete rational Pythagorean witnesses in `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- **Feasible ball-slab set and geometry**: `PaperLib.Optimization.sphereSlabSet`,
  `PaperLib.Optimization.sphereSlabSet_def`, `PaperLib.Optimization.mem_sphereSlabSet_iff`,
  `PaperLib.Optimization.norm_le_of_mem_sphereSlabSet`,
  `PaperLib.Optimization.inner_le_of_mem_sphereSlabSet`,
  `PaperLib.Optimization.le_inner_of_mem_sphereSlabSet`,
  `PaperLib.Optimization.convex_sphereSlabSet`, `PaperLib.Optimization.isClosed_sphereSlabSet`,
  `PaperLib.Optimization.isCompact_sphereSlabSet`, `PaperLib.Optimization.sphereSlabSet_nonempty`.
- **Linear maximization value**: `PaperLib.Optimization.sphereSlabMaxVal`,
  `PaperLib.Optimization.sphereSlabMaxVal_def`,
  `PaperLib.Optimization.bddAbove_image_inner_sphereSlabSet`,
  `PaperLib.Optimization.inner_le_sphereSlabMaxVal`.
- **Directional normalized distance and equivalences**: `PaperLib.Optimization.sphereSlabMaxDir`,
  `PaperLib.Optimization.sphereSlabMaxDir_def`, `PaperLib.Optimization.sphereSlabMaxDir_eq_trig`,
  `PaperLib.Optimization.sphereSlabMaxDir_eq_core`,
  `PaperLib.Optimization.sphereSlabMaxDir_smul_left_of_pos`.
- **Closed-form maximization and attainment**:
  `PaperLib.Optimization.inner_le_sphereSlabMaxDir_mul_norm`,
  `PaperLib.Optimization.exists_mem_sphereSlabSet_inner_eq`,
  `PaperLib.Optimization.sphereSlabMaxVal_eq`,
  `PaperLib.Optimization.isGreatest_inner_sphereSlabSet`,
  `PaperLib.Optimization.sphereSlabMaxVal_smul_left_of_nonneg`.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace PaperLib.Optimization

section BallSlabGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Intersection of the hyperplane slab `{θ : H | b₂ ≤ ⟪y, θ⟫_ℝ ∧ ⟪y, θ⟫_ℝ ≤ b₁}` with the
closed Euclidean ball `{θ : H | ‖θ‖ ≤ ρ}` of radius `ρ` centered at the origin. -/
def sphereSlabSet (y : H) (b₁ b₂ ρ : ℝ) : Set H :=
  {θ : H | b₂ ≤ ⟪y, θ⟫_ℝ ∧ ⟪y, θ⟫_ℝ ≤ b₁ ∧ ‖θ‖ ≤ ρ}

/-- Definitional equality for `PaperLib.Optimization.sphereSlabSet`. -/
theorem sphereSlabSet_def (y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabSet y b₁ b₂ ρ = {θ : H | b₂ ≤ ⟪y, θ⟫_ℝ ∧ ⟪y, θ⟫_ℝ ≤ b₁ ∧ ‖θ‖ ≤ ρ} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sphereSlabSet`. -/
@[grind =]
theorem mem_sphereSlabSet_iff (y : H) (b₁ b₂ ρ : ℝ) (θ : H) :
    θ ∈ sphereSlabSet y b₁ b₂ ρ ↔ b₂ ≤ ⟪y, θ⟫_ℝ ∧ ⟪y, θ⟫_ℝ ≤ b₁ ∧ ‖θ‖ ≤ ρ := Iff.rfl

/-- Norm bound for elements of `PaperLib.Optimization.sphereSlabSet`. -/
theorem norm_le_of_mem_sphereSlabSet {y : H} {b₁ b₂ ρ : ℝ} {θ : H}
    (hθ : θ ∈ sphereSlabSet y b₁ b₂ ρ) : ‖θ‖ ≤ ρ := hθ.2.2

/-- Upper slab bound for elements of `PaperLib.Optimization.sphereSlabSet`. -/
theorem inner_le_of_mem_sphereSlabSet {y : H} {b₁ b₂ ρ : ℝ} {θ : H}
    (hθ : θ ∈ sphereSlabSet y b₁ b₂ ρ) : ⟪y, θ⟫_ℝ ≤ b₁ := hθ.2.1

/-- Lower slab bound for elements of `PaperLib.Optimization.sphereSlabSet`. -/
theorem le_inner_of_mem_sphereSlabSet {y : H} {b₁ b₂ ρ : ℝ} {θ : H}
    (hθ : θ ∈ sphereSlabSet y b₁ b₂ ρ) : b₂ ≤ ⟪y, θ⟫_ℝ := hθ.1

private lemma sphereSlabSet_eq_inter (y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabSet y b₁ b₂ ρ =
      ({θ : H | b₂ ≤ ⟪y, θ⟫_ℝ} ∩ {θ : H | ⟪y, θ⟫_ℝ ≤ b₁}) ∩ closedBall (0 : H) ρ := by
  ext θ
  simp only [mem_sphereSlabSet_iff, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
  tauto

private lemma isLinearMap_inner_left (y : H) : IsLinearMap ℝ (fun θ : H ↦ ⟪y, θ⟫_ℝ) where
  map_add := inner_add_right y
  map_smul := fun c x ↦ inner_smul_right y x c

/-- The ball-slab intersection `sphereSlabSet y b₁ b₂ ρ` is convex. -/
theorem convex_sphereSlabSet (y : H) (b₁ b₂ ρ : ℝ) :
    Convex ℝ (sphereSlabSet y b₁ b₂ ρ) := by
  rw [sphereSlabSet_eq_inter]
  exact ((convex_halfSpace_ge (isLinearMap_inner_left y) b₂).inter
    (convex_halfSpace_le (isLinearMap_inner_left y) b₁)).inter (convex_closedBall 0 ρ)

/-- The ball-slab intersection `sphereSlabSet y b₁ b₂ ρ` is closed. -/
theorem isClosed_sphereSlabSet (y : H) (b₁ b₂ ρ : ℝ) :
    IsClosed (sphereSlabSet y b₁ b₂ ρ) := by
  rw [sphereSlabSet_eq_inter]
  have hcont : Continuous (fun θ : H ↦ ⟪y, θ⟫_ℝ) := continuous_const.inner continuous_id
  exact ((isClosed_le continuous_const hcont).inter
    (isClosed_le hcont continuous_const)).inter isClosed_closedBall

/-- In any finite-dimensional real inner product space, `sphereSlabSet y b₁ b₂ ρ` is compact. -/
theorem isCompact_sphereSlabSet [FiniteDimensional ℝ H] (y : H) (b₁ b₂ ρ : ℝ) :
    IsCompact (sphereSlabSet y b₁ b₂ ρ) := by
  refine (isCompact_closedBall (0 : H) ρ).of_isClosed_subset (isClosed_sphereSlabSet y b₁ b₂ ρ) ?_
  intro θ hθ
  simpa only [mem_closedBall_zero_iff] using hθ.2.2

/-- Nonemptiness of `sphereSlabSet y b₁ b₂ ρ` under the sharp feasibility bounds
`-ρ * ‖y‖ ≤ b₂ ≤ b₁ ≤ ρ * ‖y‖` and `0 ≤ ρ`. -/
theorem sphereSlabSet_nonempty {y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖) :
    (sphereSlabSet y b₁ b₂ ρ).Nonempty := by
  let α₀ : ℝ := max b₂ (min b₁ 0)
  have hα2 : b₂ ≤ α₀ := le_max_left _ _
  have hα1 : α₀ ≤ b₁ := max_le hb (min_le_left _ _)
  have habs : |α₀| ≤ ρ * ‖y‖ := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨(α₀ / ‖y‖ ^ 2) • y, ?_⟩
  rw [mem_sphereSlabSet_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [norm_zero, mul_zero] at hb2 hb1
    have hb2' : b₂ ≤ 0 := by linarith
    have hb1' : 0 ≤ b₁ := by linarith
    simp [hb2', hb1', hρ]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinner : ⟪y, (α₀ / ‖y‖ ^ 2) • y⟫_ℝ = α₀ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos hy_pos).ne']
    have hnorm : ‖(α₀ / ‖y‖ ^ 2) • y‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq, div_mul_eq_mul_div,
        mul_div_mul_right _ _ hy_pos.ne']
      exact (div_le_iff₀ hy_pos).mpr habs
    exact ⟨by rw [hinner]; exact hα2, by rw [hinner]; exact hα1, hnorm⟩

/-- Supremum of `θ ↦ ⟪w, θ⟫_ℝ` over the ball-slab intersection `sphereSlabSet y b₁ b₂ ρ`. -/
noncomputable def sphereSlabMaxVal (w y : H) (b₁ b₂ ρ : ℝ) : ℝ :=
  sSup ((fun θ ↦ ⟪w, θ⟫_ℝ) '' sphereSlabSet y b₁ b₂ ρ)

/-- Definitional equality for `PaperLib.Optimization.sphereSlabMaxVal`. -/
theorem sphereSlabMaxVal_def (w y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabMaxVal w y b₁ b₂ ρ = sSup ((fun θ ↦ ⟪w, θ⟫_ℝ) '' sphereSlabSet y b₁ b₂ ρ) := by rfl

/-- The image of `sphereSlabSet y b₁ b₂ ρ` under `θ ↦ ⟪w, θ⟫_ℝ` is bounded above by `‖w‖ * ρ`. -/
theorem bddAbove_image_inner_sphereSlabSet (w y : H) (b₁ b₂ ρ : ℝ) :
    BddAbove ((fun θ ↦ ⟪w, θ⟫_ℝ) '' sphereSlabSet y b₁ b₂ ρ) := by
  refine ⟨‖w‖ * ρ, ?_⟩
  rintro x ⟨θ, hθ, rfl⟩
  exact (real_inner_le_norm w θ).trans (mul_le_mul_of_nonneg_left hθ.2.2 (norm_nonneg w))

/-- Every feasible point `θ ∈ sphereSlabSet y b₁ b₂ ρ` satisfies
`⟪w, θ⟫_ℝ ≤ sphereSlabMaxVal w y b₁ b₂ ρ`. -/
theorem inner_le_sphereSlabMaxVal {w y : H} {b₁ b₂ ρ : ℝ} {θ : H}
    (hθ : θ ∈ sphereSlabSet y b₁ b₂ ρ) :
    ⟪w, θ⟫_ℝ ≤ sphereSlabMaxVal w y b₁ b₂ ρ :=
  le_csSup (bddAbove_image_inner_sphereSlabSet w y b₁ b₂ ρ) (mem_image_of_mem _ hθ)

end BallSlabGeometry

section ClosedFormDir

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form directional normalized distance `sphereSlabMaxDir w y b₁ b₂ ρ` such that
`max_{θ ∈ sphereSlabSet y b₁ b₂ ρ} ⟪w, θ⟫_ℝ = sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖`. -/
noncomputable def sphereSlabMaxDir (w y : H) (b₁ b₂ ρ : ℝ) : ℝ :=
  let c := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
  let s := Real.sqrt (1 - c ^ 2)
  let t₁ := |b₁| / ‖y‖
  let t₂ := |b₂| / ‖y‖
  if 0 ≤ b₁ then
    if 0 ≤ b₂ ∧ c < t₂ / ρ then
      s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * c
    else if b₂ < 0 ∧ c < -(t₂ / ρ) then
      -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
    else if c ≤ t₁ / ρ then
      ρ
    else
      t₁ / c + s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * (s / c) * s
  else
    if -(t₁ / ρ) < c then
      s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * c
    else if c < -(t₂ / ρ) then
      -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
    else
      ρ

/-- Definitional equality for `PaperLib.Optimization.sphereSlabMaxDir`. -/
theorem sphereSlabMaxDir_def (w y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabMaxDir w y b₁ b₂ ρ =
      let c := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
      let s := Real.sqrt (1 - c ^ 2)
      let t₁ := |b₁| / ‖y‖
      let t₂ := |b₂| / ‖y‖
      if 0 ≤ b₁ then
        if 0 ≤ b₂ ∧ c < t₂ / ρ then
          s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * c
        else if b₂ < 0 ∧ c < -(t₂ / ρ) then
          -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
        else if c ≤ t₁ / ρ then
          ρ
        else
          t₁ / c + s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * (s / c) * s
      else
        if -(t₁ / ρ) < c then
          s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * c
        else if c < -(t₂ / ρ) then
          -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
        else
          ρ := by rfl

private lemma cos_angle_eq (w y : H) :
    Real.cos (InnerProductGeometry.angle w y) = ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖) :=
  InnerProductGeometry.cos_angle w y

private lemma sin_angle_eq (w y : H) :
    Real.sin (InnerProductGeometry.angle w y) =
      Real.sqrt (1 - (⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)) ^ 2) := by
  rw [InnerProductGeometry.angle, Real.sin_arccos]

/-- Trigonometric representation of `sphereSlabMaxDir w y b₁ b₂ ρ` in terms of the unoriented
angle `γ := InnerProductGeometry.angle w y`. -/
theorem sphereSlabMaxDir_eq_trig (w y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabMaxDir w y b₁ b₂ ρ =
      let γ := InnerProductGeometry.angle w y
      let t₁ := |b₁| / ‖y‖
      let t₂ := |b₂| / ‖y‖
      if 0 ≤ b₁ then
        if 0 ≤ b₂ ∧ Real.cos γ < t₂ / ρ then
          Real.sin γ * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * Real.cos γ
        else if b₂ < 0 ∧ Real.cos γ < -(t₂ / ρ) then
          -(t₂ / Real.cos γ) + Real.sin γ * Real.sqrt (ρ ^ 2 - t₂ ^ 2) +
            t₂ * Real.tan γ * Real.sin γ
        else if Real.cos γ ≤ t₁ / ρ then
          ρ
        else
          t₁ / Real.cos γ + Real.sin γ * Real.sqrt (ρ ^ 2 - t₁ ^ 2) -
            t₁ * Real.tan γ * Real.sin γ
      else
        if -(t₁ / ρ) < Real.cos γ then
          Real.sin γ * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * Real.cos γ
        else if Real.cos γ < -(t₂ / ρ) then
          -(t₂ / Real.cos γ) + Real.sin γ * Real.sqrt (ρ ^ 2 - t₂ ^ 2) +
            t₂ * Real.tan γ * Real.sin γ
        else
          ρ := by
  dsimp only
  rw [sphereSlabMaxDir_def, cos_angle_eq, sin_angle_eq, Real.tan_eq_sin_div_cos,
    cos_angle_eq, sin_angle_eq]

private lemma div_sub_mul_div_mul_eq {c s t : ℝ} (hc : c ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    t / c - t * (s / c) * s = t * c := by
  have hs : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq' hcs
  calc
    t / c - t * (s / c) * s = t * (1 - s ^ 2) / c := by ring
    _ = t * c ^ 2 / c := by rw [hs]; ring
    _ = t * c := by field_simp [hc]

private lemma neg_div_add_mul_div_mul_eq {c s t : ℝ} (hc : c ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    -(t / c) + t * (s / c) * s = -(t * c) := by
  have h := div_sub_mul_div_mul_eq (t := t) hc hcs
  calc
    -(t / c) + t * (s / c) * s = -(t / c - t * (s / c) * s) := by ring
    _ = -(t * c) := by rw [h]

private lemma sq_cos_add_sq_sin_dir (w y : H) :
    let c := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
    let s := Real.sqrt (1 - c ^ 2)
    c ^ 2 + s ^ 2 = 1 := by
  intro c s
  have habs : |c| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one w y
  have ⟨hc_lo, hc_hi⟩ := abs_le.mp habs
  have hc_le : c ^ 2 ≤ 1 := by nlinarith
  have hs : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc_le)
  linarith

private lemma sphereSlabMaxDir_core_aux {c s b₁ b₂ ny ρ : ℝ}
    (hny : 0 ≤ ny) (hρ : 0 ≤ ρ) (hb : b₂ ≤ b₁) (hcs : c ^ 2 + s ^ 2 = 1) :
    (let t₁ := |b₁| / ny
     let t₂ := |b₂| / ny
     if 0 ≤ b₁ then
       if 0 ≤ b₂ ∧ c < t₂ / ρ then
         s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * c
       else if b₂ < 0 ∧ c < -(t₂ / ρ) then
         -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
       else if c ≤ t₁ / ρ then
         ρ
       else
         t₁ / c + s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * (s / c) * s
     else
       if -(t₁ / ρ) < c then
         s * Real.sqrt (ρ ^ 2 - t₁ ^ 2) - t₁ * c
       else if c < -(t₂ / ρ) then
         -(t₂ / c) + s * Real.sqrt (ρ ^ 2 - t₂ ^ 2) + t₂ * (s / c) * s
       else
         ρ) =
    (let a₁ := b₁ / ny
     let a₂ := b₂ / ny
     if c < a₂ / ρ then
       s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) + a₂ * c
     else if a₁ / ρ < c then
       s * Real.sqrt (ρ ^ 2 - a₁ ^ 2) + a₁ * c
     else
       ρ) := by
  dsimp only
  have ha_le : (b₂ / ny) / ρ ≤ (b₁ / ny) / ρ :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb hny) hρ
  by_cases hb1 : 0 ≤ b₁
  · have ht1_nonneg : 0 ≤ b₁ / ny := div_nonneg hb1 hny
    by_cases hb2 : 0 ≤ b₂
    · rw [abs_of_nonneg hb1, abs_of_nonneg hb2]
      have hnot_neg : ¬ (b₂ < 0 ∧ c < -(b₂ / ny / ρ)) := fun h ↦ absurd hb2 (not_le.mpr h.1)
      by_cases hc2 : c < b₂ / ny / ρ
      · have h12 : 0 ≤ b₂ ∧ c < b₂ / ny / ρ := ⟨hb2, hc2⟩
        rw [ite_eq_left hb1, ite_eq_left h12, ite_eq_left hc2]
      · have hnot12 : ¬ (0 ≤ b₂ ∧ c < b₂ / ny / ρ) := fun h ↦ hc2 h.2
        rw [ite_eq_left hb1, ite_eq_right hnot12, ite_eq_right hnot_neg, ite_eq_right hc2]
        by_cases hc1 : c ≤ b₁ / ny / ρ
        · have hnot1 : ¬ (b₁ / ny / ρ < c) := not_lt.mpr hc1
          rw [ite_eq_left hc1, ite_eq_right hnot1]
        · have hc1_lt : b₁ / ny / ρ < c := lt_of_not_ge hc1
          have hc_pos : 0 < c := lt_of_le_of_lt (div_nonneg ht1_nonneg hρ) hc1_lt
          rw [ite_eq_right hc1, ite_eq_left hc1_lt]
          have halg := div_sub_mul_div_mul_eq (t := b₁ / ny) hc_pos.ne' hcs
          linarith
    · have hb2_lt : b₂ < 0 := lt_of_not_ge hb2
      have ht2_nonneg : 0 ≤ -b₂ / ny := div_nonneg (neg_nonneg.mpr hb2_lt.le) hny
      rw [abs_of_nonneg hb1, abs_of_neg hb2_lt]
      have hnot1 : ¬ (0 ≤ b₂ ∧ c < -b₂ / ny / ρ) := fun h ↦ hb2 h.1
      have hneg_b2 : -b₂ / ny = -(b₂ / ny) := neg_div ny b₂
      by_cases hc2 : c < b₂ / ny / ρ
      · have hc2' : c < -(-b₂ / ny / ρ) := by rw [hneg_b2, neg_div, neg_neg]; exact hc2
        have h22 : b₂ < 0 ∧ c < -(-b₂ / ny / ρ) := ⟨hb2_lt, hc2'⟩
        have hc_neg : c < 0 := lt_of_lt_of_le hc2' (neg_nonpos.mpr (div_nonneg ht2_nonneg hρ))
        rw [ite_eq_left hb1, ite_eq_right hnot1, ite_eq_left h22, ite_eq_left hc2]
        have halg := neg_div_add_mul_div_mul_eq (t := -b₂ / ny) hc_neg.ne hcs
        rw [hneg_b2] at halg ⊢
        rw [neg_sq]
        linarith
      · have hc2' : ¬ (c < -(-b₂ / ny / ρ)) := by rw [hneg_b2, neg_div, neg_neg]; exact hc2
        have hnot2 : ¬ (b₂ < 0 ∧ c < -(-b₂ / ny / ρ)) := fun h ↦ hc2' h.2
        rw [ite_eq_left hb1, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hc2]
        by_cases hc1 : c ≤ b₁ / ny / ρ
        · have hnot1' : ¬ (b₁ / ny / ρ < c) := not_lt.mpr hc1
          rw [ite_eq_left hc1, ite_eq_right hnot1']
        · have hc1_lt : b₁ / ny / ρ < c := lt_of_not_ge hc1
          have hc_pos : 0 < c := lt_of_le_of_lt (div_nonneg ht1_nonneg hρ) hc1_lt
          rw [ite_eq_right hc1, ite_eq_left hc1_lt]
          have halg := div_sub_mul_div_mul_eq (t := b₁ / ny) hc_pos.ne' hcs
          linarith
  · have hb1_lt : b₁ < 0 := lt_of_not_ge hb1
    have hb2_lt : b₂ < 0 := lt_of_le_of_lt hb hb1_lt
    have ht2_nonneg : 0 ≤ -b₂ / ny := div_nonneg (neg_nonneg.mpr hb2_lt.le) hny
    rw [abs_of_neg hb1_lt, abs_of_neg hb2_lt]
    have hneg_b1 : -b₁ / ny = -(b₁ / ny) := neg_div ny b₁
    have hneg_b2 : -b₂ / ny = -(b₂ / ny) := neg_div ny b₂
    by_cases hc1 : b₁ / ny / ρ < c
    · have hc1' : -(-b₁ / ny / ρ) < c := by rw [hneg_b1, neg_div, neg_neg]; exact hc1
      have hnot2 : ¬ (c < b₂ / ny / ρ) := by linarith
      rw [ite_eq_right hb1, ite_eq_left hc1', ite_eq_right hnot2, ite_eq_left hc1]
      rw [hneg_b1, neg_sq]
      ring
    · have hc1' : ¬ (-(-b₁ / ny / ρ) < c) := by rw [hneg_b1, neg_div, neg_neg]; exact hc1
      by_cases hc2 : c < b₂ / ny / ρ
      · have hc2' : c < -(-b₂ / ny / ρ) := by rw [hneg_b2, neg_div, neg_neg]; exact hc2
        have hc_neg : c < 0 := lt_of_lt_of_le hc2' (neg_nonpos.mpr (div_nonneg ht2_nonneg hρ))
        rw [ite_eq_right hb1, ite_eq_right hc1', ite_eq_left hc2', ite_eq_left hc2]
        have halg := neg_div_add_mul_div_mul_eq (t := -b₂ / ny) hc_neg.ne hcs
        rw [hneg_b2] at halg ⊢
        rw [neg_sq]
        linarith
      · have hc2' : ¬ (c < -(-b₂ / ny / ρ)) := by rw [hneg_b2, neg_div, neg_neg]; exact hc2
        rw [ite_eq_right hb1, ite_eq_right hc1', ite_eq_right hc2', ite_eq_right hc2,
          ite_eq_right hc1]

/-- Core algebraic simplification of `sphereSlabMaxDir w y b₁ b₂ ρ` for `0 ≤ ρ` and `b₂ ≤ b₁`,
canceling the `t / c ± t * (s / c) * s` terms to `± t * c` and unifying all seven cases into
three signed-threshold regimes over `a₁ = b₁ / ‖y‖` and `a₂ = b₂ / ‖y‖`. -/
theorem sphereSlabMaxDir_eq_core (w : H) {y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb : b₂ ≤ b₁) :
    sphereSlabMaxDir w y b₁ b₂ ρ =
      let c := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
      let s := Real.sqrt (1 - c ^ 2)
      let a₁ := b₁ / ‖y‖
      let a₂ := b₂ / ‖y‖
      if c < a₂ / ρ then
        s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) + a₂ * c
      else if a₁ / ρ < c then
        s * Real.sqrt (ρ ^ 2 - a₁ ^ 2) + a₁ * c
      else
        ρ :=
  sphereSlabMaxDir_core_aux (norm_nonneg y) hρ hb (sq_cos_add_sq_sin_dir w y)

/-- Positive homogeneity of degree zero of `sphereSlabMaxDir` in `w`. -/
theorem sphereSlabMaxDir_smul_left_of_pos {t : ℝ} (ht : 0 < t) (w y : H) (b₁ b₂ ρ : ℝ) :
    sphereSlabMaxDir (t • w) y b₁ b₂ ρ = sphereSlabMaxDir w y b₁ b₂ ρ := by
  have hc : ⟪t • w, y⟫_ℝ / (‖t • w‖ * ‖y‖) = ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖) := by
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le, mul_assoc,
      mul_div_mul_left _ _ ht.ne']
  rw [sphereSlabMaxDir_def, sphereSlabMaxDir_def]
  dsimp only
  rw [hc]

end ClosedFormDir

section MainMaximization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma one_dim_lower_face_bound {c s a₂ α ρ : ℝ} (hρ : 0 < ρ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (ha2 : -ρ ≤ a₂)
    (hca2 : c * ρ < a₂) (hα2 : a₂ ≤ α) (hαρ : α ≤ ρ) :
    c * α + s * Real.sqrt (ρ ^ 2 - α ^ 2) ≤ c * a₂ + s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) := by
  set r := Real.sqrt (ρ ^ 2 - α ^ 2)
  set r₂ := Real.sqrt (ρ ^ 2 - a₂ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr2_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ρ ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr2_sq : r₂ ^ 2 = ρ ^ 2 - a₂ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hY2 : c * r₂ ≤ s * a₂ := by
    by_cases hc0 : c ≤ 0
    · by_cases ha20 : 0 ≤ a₂
      · nlinarith
      · have hsq_diff : (s * a₂) ^ 2 < (c * r₂) ^ 2 := by
          have h1 : (c * r₂) ^ 2 - (s * a₂) ^ 2 = c ^ 2 * ρ ^ 2 - a₂ ^ 2 := by
            calc
              (c * r₂) ^ 2 - (s * a₂) ^ 2 = c ^ 2 * (ρ ^ 2 - a₂ ^ 2) - (1 - c ^ 2) * a₂ ^ 2 := by
                rw [mul_pow c r₂, mul_pow s a₂, hr2_sq, eq_sub_of_add_eq' hcs]
              _ = c ^ 2 * ρ ^ 2 - a₂ ^ 2 := by ring
          have hlt : a₂ ^ 2 < c ^ 2 * ρ ^ 2 := by
            have hprod : 0 < (-c * ρ - (-a₂)) * (-c * ρ + (-a₂)) := by
              have h1' : 0 < -c * ρ - (-a₂) := by linarith
              have h2' : 0 < -c * ρ + (-a₂) := by linarith
              exact mul_pos h1' h2'
            linarith
          linarith
        have hcr_nonpos : c * r₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hr2_nonneg
        nlinarith
    · have hc_pos : 0 < c := lt_of_not_ge hc0
      have ha2_pos : 0 < a₂ := lt_trans (mul_pos hc_pos hρ) hca2
      have hsq_diff : (c * r₂) ^ 2 < (s * a₂) ^ 2 := by
        have h1 : (s * a₂) ^ 2 - (c * r₂) ^ 2 = a₂ ^ 2 - c ^ 2 * ρ ^ 2 := by
          calc
            (s * a₂) ^ 2 - (c * r₂) ^ 2 = (1 - c ^ 2) * a₂ ^ 2 - c ^ 2 * (ρ ^ 2 - a₂ ^ 2) := by
              rw [mul_pow s a₂, mul_pow c r₂, hr2_sq, eq_sub_of_add_eq' hcs]
            _ = a₂ ^ 2 - c ^ 2 * ρ ^ 2 := by ring
        have hlt : c ^ 2 * ρ ^ 2 < a₂ ^ 2 := by
          have hprod : 0 < (a₂ - c * ρ) * (a₂ + c * ρ) := by
            have h1' : 0 < a₂ - c * ρ := by linarith
            have h2' : 0 < a₂ + c * ρ := by positivity
            exact mul_pos h1' h2'
          linarith
        linarith
      have hsa_nonneg : 0 ≤ s * a₂ := mul_nonneg hs ha2_pos.le
      nlinarith
  have hM_nonneg : 0 ≤ s * r₂ - c * (α - a₂) := by
    by_cases hc0 : c ≤ 0
    · have h1 : 0 ≤ -c * (α - a₂) := mul_nonneg (neg_nonneg.mpr hc0) (sub_nonneg.mpr hα2)
      nlinarith [mul_nonneg hs hr2_nonneg]
    · have hc_pos : 0 < c := lt_of_not_ge hc0
      have hc_le_one : c ≤ 1 := by nlinarith [sq_nonneg s]
      have hsq_diff : (c * (ρ - a₂)) ^ 2 ≤ (s * r₂) ^ 2 := by
        have h1 : (s * r₂) ^ 2 - (c * (ρ - a₂)) ^ 2 =
            (ρ - a₂) * (ρ + a₂ - 2 * c ^ 2 * ρ) := by
          calc
            (s * r₂) ^ 2 - (c * (ρ - a₂)) ^ 2
                = (1 - c ^ 2) * (ρ ^ 2 - a₂ ^ 2) - c ^ 2 * (ρ - a₂) ^ 2 := by
              rw [mul_pow s r₂, mul_pow c (ρ - a₂), hr2_sq, eq_sub_of_add_eq' hcs]
            _ = (ρ - a₂) * (ρ + a₂ - 2 * c ^ 2 * ρ) := by ring
        have h2 : 0 ≤ ρ + a₂ - 2 * c ^ 2 * ρ := by
          have hpoly : ρ + c * ρ - 2 * c ^ 2 * ρ = ρ * (1 - c) * (1 + 2 * c) := by ring
          have hpoly_nonneg : 0 ≤ ρ * (1 - c) * (1 + 2 * c) := by positivity
          linarith
        exact sub_nonneg.mp (h1 ▸ mul_nonneg (sub_nonneg.mpr (hα2.trans hαρ)) h2)
      have hcr_nonneg : 0 ≤ c * (ρ - a₂) :=
        mul_nonneg hc_pos.le (sub_nonneg.mpr (hα2.trans hαρ))
      have hsr_nonneg : 0 ≤ s * r₂ := mul_nonneg hs hr2_nonneg
      have hle_rho : c * (ρ - a₂) ≤ s * r₂ := by nlinarith
      have hle_alpha : c * (α - a₂) ≤ c * (ρ - a₂) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hαρ a₂) hc_pos.le
      linarith
  have hsq_main : (s * r) ^ 2 ≤ (s * r₂ - c * (α - a₂)) ^ 2 := by
    have hsr2 : (s * r₂) ^ 2 = s ^ 2 * (ρ ^ 2 - a₂ ^ 2) := by rw [mul_pow, hr2_sq]
    have hsr : (s * r) ^ 2 = s ^ 2 * (ρ ^ 2 - α ^ 2) := by rw [mul_pow, hr_sq]
    have hca : (c * (α - a₂)) ^ 2 = c ^ 2 * (α - a₂) ^ 2 := mul_pow c (α - a₂) 2
    have hid : (s * r₂ - c * (α - a₂)) ^ 2 - (s * r) ^ 2 =
        (α - a₂) * ((α - a₂) + 2 * s * (s * a₂ - c * r₂)) := by
      rw [sub_sq, hsr2, hca, hsr]
      calc
        s ^ 2 * (ρ ^ 2 - a₂ ^ 2) - 2 * (s * r₂) * (c * (α - a₂)) + c ^ 2 * (α - a₂) ^ 2 -
            s ^ 2 * (ρ ^ 2 - α ^ 2)
            = (s ^ 2 + c ^ 2) * (α - a₂) ^ 2 + 2 * s ^ 2 * a₂ * (α - a₂) -
                2 * c * s * (α - a₂) * r₂ := by ring
        _ = (α - a₂) * ((α - a₂) + 2 * s * (s * a₂ - c * r₂)) := by
          rw [add_comm (s ^ 2) (c ^ 2), hcs]; ring
    have hprod : 0 ≤ (α - a₂) * ((α - a₂) + 2 * s * (s * a₂ - c * r₂)) := by
      have h1 : 0 ≤ α - a₂ := sub_nonneg.mpr hα2
      have h2 : 0 ≤ 2 * s * (s * a₂ - c * r₂) := mul_nonneg (by positivity) (sub_nonneg.mpr hY2)
      exact mul_nonneg h1 (by linarith)
    linarith
  have hsr_le : s * r ≤ s * r₂ - c * (α - a₂) := by
    nlinarith [mul_nonneg hs hr_nonneg, hM_nonneg]
  linarith

private lemma one_dim_interval_max_bound {c s a₂ a₁ α ρ : ℝ} (hρ : 0 < ρ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (ha2 : -ρ ≤ a₂) (ha1 : a₁ ≤ ρ)
    (hα2 : a₂ ≤ α) (hα1 : α ≤ a₁) :
    c * α + s * Real.sqrt (ρ ^ 2 - α ^ 2) ≤
      if c < a₂ / ρ then s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) + a₂ * c
      else if a₁ / ρ < c then s * Real.sqrt (ρ ^ 2 - a₁ ^ 2) + a₁ * c
      else ρ := by
  by_cases hc2 : c < a₂ / ρ
  · simp only [hc2, ↓reduceIte]
    have hca2 : c * ρ < a₂ := (lt_div_iff₀ hρ).mp hc2
    have h := one_dim_lower_face_bound hρ hcs hs ha2 hca2 hα2 (hα1.trans ha1)
    linarith
  · simp only [hc2, ↓reduceIte]
    by_cases hc1 : a₁ / ρ < c
    · simp only [hc1, ↓reduceIte]
      have ha1c : a₁ < c * ρ := (div_lt_iff₀ hρ).mp hc1
      have hca1 : -c * ρ < -a₁ := by linarith
      have hcs_neg : (-c) ^ 2 + s ^ 2 = 1 := by ring_nf; exact hcs
      have h := one_dim_lower_face_bound hρ hcs_neg hs (neg_le_neg ha1) hca1
        (neg_le_neg hα1) (neg_le.mp (ha2.trans hα2))
      have hsq1 : (-α) ^ 2 = α ^ 2 := neg_sq α
      have hsq2 : (-a₁) ^ 2 = a₁ ^ 2 := neg_sq a₁
      rw [hsq1, hsq2] at h
      linarith
    · simp only [hc1, ↓reduceIte]
      set r := Real.sqrt (ρ ^ 2 - α ^ 2)
      have hr_sq : r ^ 2 = ρ ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith)
      have hsq : (c * α + s * r) ^ 2 ≤ ρ ^ 2 := by
        have hid : ρ ^ 2 - (c * α + s * r) ^ 2 =
            (1 - (c ^ 2 + s ^ 2)) * ρ ^ 2 +
              (c ^ 2 + s ^ 2) * (ρ ^ 2 - (α ^ 2 + r ^ 2)) + (c * r - s * α) ^ 2 := by ring
        rw [hcs, hr_sq] at hid
        nlinarith [sq_nonneg (c * r - s * α)]
      nlinarith [hρ.le]

private lemma ortho_decomp_norm_perp {u z : H} (hu : ‖u‖ = 1) :
    let α := ⟪u, z⟫_ℝ
    let z_perp := z - α • u
    ⟪u, z_perp⟫_ℝ = 0 ∧ ‖z‖ ^ 2 = α ^ 2 + ‖z_perp‖ ^ 2 := by
  intro α z_perp
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have horth : ⟪u, z_perp⟫_ℝ = 0 := by
    simp only [z_perp, inner_sub_right, inner_smul_right, huu, mul_one, sub_self, α]
  have hnorm : ‖z‖ ^ 2 = α ^ 2 + ‖z_perp‖ ^ 2 := by
    have hz : z = α • u + z_perp := by simp [z_perp]
    calc
      ‖z‖ ^ 2 = ⟪α • u + z_perp, α • u + z_perp⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← hz]
      _ = α ^ 2 * ⟪u, u⟫_ℝ + 2 * α * ⟪u, z_perp⟫_ℝ + ⟪z_perp, z_perp⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_comm z_perp u]
        ring
      _ = α ^ 2 + ‖z_perp‖ ^ 2 := by
        rw [huu, horth, real_inner_self_eq_norm_sq]
        ring
  exact ⟨horth, hnorm⟩

/-- Sharp closed-form linear upper bound over `sphereSlabSet y b₁ b₂ ρ` in an arbitrary real
inner product space `H`. -/
theorem inner_le_sphereSlabMaxDir_mul_norm {w y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖)
    {θ : H} (hθ : θ ∈ sphereSlabSet y b₁ b₂ ρ) :
    ⟪w, θ⟫_ℝ ≤ sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [sphereSlabMaxDir_eq_core w hρ hb]
  dsimp only
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [norm_zero, mul_zero] at hb2 hb1
    simp only [norm_zero, mul_zero, div_zero, zero_div, lt_self_iff_false, ↓reduceIte]
    exact (real_inner_le_norm w θ).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hθ.2.2 (norm_nonneg w))
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hb1_zero : b₁ = 0 := by linarith
    have hb2_zero : b₂ = 0 := by linarith
    have hθ_zero : θ = 0 := norm_le_zero_iff.mp hθ.2.2
    simp only [hb1_zero, hb2_zero, hθ_zero, inner_zero_right, zero_div]
    split_ifs <;> norm_num
  set u : H := (1 / ‖y‖) • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hy_pos).le, one_div_mul_cancel hy_pos.ne']
  set c : ℝ := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  set a₁ : ℝ := b₁ / ‖y‖
  set a₂ : ℝ := b₂ / ‖y‖
  have hcs : c ^ 2 + s ^ 2 = 1 := sq_cos_add_sq_sin_dir w y
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have huw : ⟪u, w⟫_ℝ = c * ‖w‖ := by
    rw [real_inner_smul_left, real_inner_comm]
    simp only [c]
    field_simp [hw_pos.ne', hy_pos.ne']
  set w_perp : H := w - (c * ‖w‖) • u
  have hw_decomp := ortho_decomp_norm_perp (z := w) hu_norm
  dsimp only at hw_decomp
  rw [huw] at hw_decomp
  have hw_perp_orth : ⟪u, w_perp⟫_ℝ = 0 := by
    change ⟪u, w - (c * ‖w‖) • u⟫_ℝ = 0
    exact hw_decomp.1
  have hw_perp_norm : ‖w_perp‖ = s * ‖w‖ := by
    have hsq : ‖w_perp‖ ^ 2 = (s * ‖w‖) ^ 2 := by
      have hs_sq : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq' hcs
      nlinarith [hw_decomp.2]
    nlinarith [norm_nonneg w_perp, mul_nonneg hs_nonneg hw_pos.le]
  set α : ℝ := ⟪u, θ⟫_ℝ
  set θ_perp : H := θ - α • u
  have hθ_decomp := ortho_decomp_norm_perp (z := θ) hu_norm
  dsimp only at hθ_decomp
  have hθ_perp_orth : ⟪u, θ_perp⟫_ℝ = 0 := by
    change ⟪u, θ - α • u⟫_ℝ = 0
    exact hθ_decomp.1
  have hyθ : ⟪y, θ⟫_ℝ = ‖y‖ * α := by
    have hy_eq : y = ‖y‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
    conv_lhs => rw [hy_eq, real_inner_smul_left]
  have hα2 : a₂ ≤ α := (div_le_iff₀ hy_pos).mpr (by linarith [hθ.1, hyθ])
  have hα1 : α ≤ a₁ := (le_div_iff₀ hy_pos).mpr (by linarith [hθ.2.1, hyθ])
  have ha2_rho : -ρ ≤ a₂ := (le_div_iff₀ hy_pos).mpr (by linarith)
  have ha1_rho : a₁ ≤ ρ := (div_le_iff₀ hy_pos).mpr hb1
  have hθ_perp_le : ‖θ_perp‖ ≤ Real.sqrt (ρ ^ 2 - α ^ 2) := by
    have hsq : ‖θ_perp‖ ^ 2 ≤ ρ ^ 2 - α ^ 2 := by
      nlinarith [hθ_decomp.2, hθ.2.2, norm_nonneg θ]
    exact Real.le_sqrt_of_sq_le hsq
  have hinner_split : ⟪w, θ⟫_ℝ = c * ‖w‖ * α + ⟪w_perp, θ_perp⟫_ℝ := by
    have hw_eq : w = (c * ‖w‖) • u + w_perp := by simp [w_perp]
    have hθ_eq : θ = α • u + θ_perp := by simp [θ_perp]
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    calc
      ⟪w, θ⟫_ℝ = ⟪(c * ‖w‖) • u + w_perp, α • u + θ_perp⟫_ℝ := by rw [← hw_eq, ← hθ_eq]
      _ = (c * ‖w‖) * α * ⟪u, u⟫_ℝ + (c * ‖w‖) * ⟪u, θ_perp⟫_ℝ +
            α * ⟪w_perp, u⟫_ℝ + ⟪w_perp, θ_perp⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
        ring
      _ = c * ‖w‖ * α + ⟪w_perp, θ_perp⟫_ℝ := by
        have hw_perp_u : ⟪w_perp, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_perp_orth
        rw [huu, hθ_perp_orth, hw_perp_u]
        ring
  have hcs_perp : ⟪w_perp, θ_perp⟫_ℝ ≤ (s * ‖w‖) * Real.sqrt (ρ ^ 2 - α ^ 2) := by
    calc
      ⟪w_perp, θ_perp⟫_ℝ ≤ ‖w_perp‖ * ‖θ_perp‖ := real_inner_le_norm w_perp θ_perp
      _ = (s * ‖w‖) * ‖θ_perp‖ := by rw [hw_perp_norm]
      _ ≤ (s * ‖w‖) * Real.sqrt (ρ ^ 2 - α ^ 2) :=
        mul_le_mul_of_nonneg_left hθ_perp_le (mul_nonneg hs_nonneg hw_pos.le)
  have h1d := one_dim_interval_max_bound hρ_pos hcs hs_nonneg ha2_rho ha1_rho hα2 hα1
  have hmul : (c * α + s * Real.sqrt (ρ ^ 2 - α ^ 2)) * ‖w‖ ≤
      (if c < a₂ / ρ then s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) + a₂ * c
       else if a₁ / ρ < c then s * Real.sqrt (ρ ^ 2 - a₁ ^ 2) + a₁ * c
       else ρ) * ‖w‖ :=
    mul_le_mul_of_nonneg_right h1d hw_pos.le
  linarith

/-- Constructive attainment of `sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖` inside `sphereSlabSet y b₁ b₂ ρ`
in an arbitrary real inner product space `H`. -/
theorem exists_mem_sphereSlabSet_inner_eq (w : H) {y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖) :
    ∃ θ ∈ sphereSlabSet y b₁ b₂ ρ, ⟪w, θ⟫_ℝ = sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨θ, hθ⟩ := sphereSlabSet_nonempty hρ hb2 hb hb1
    exact ⟨θ, hθ, by simp⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [sphereSlabMaxDir_eq_core w hρ hb]
  dsimp only
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [norm_zero, mul_zero] at hb2 hb1
    have hb1_zero : b₁ = 0 := by linarith
    have hb2_zero : b₂ = 0 := by linarith
    simp only [norm_zero, mul_zero, div_zero, zero_div, lt_self_iff_false, ↓reduceIte]
    refine ⟨(ρ / ‖w‖) • w, ?_, ?_⟩
    · rw [mem_sphereSlabSet_iff, inner_zero_left, norm_smul, norm_div,
        Real.norm_of_nonneg hρ, norm_norm, div_mul_cancel₀ ρ hw_pos.ne']
      exact ⟨hb2_zero.le, hb1_zero.ge, le_rfl⟩
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ ρ hw_pos.ne']
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp only [zero_mul] at hb2 hb1
    have hb1_zero : b₁ = 0 := by linarith
    have hb2_zero : b₂ = 0 := by linarith
    refine ⟨0, ?_, ?_⟩
    · rw [mem_sphereSlabSet_iff, inner_zero_right, norm_zero]
      exact ⟨hb2_zero.le, hb1_zero.ge, le_rfl⟩
    · simp [hb1_zero, hb2_zero]
  set u : H := (1 / ‖y‖) • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hy_pos).le, one_div_mul_cancel hy_pos.ne']
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  set c : ℝ := ⟪w, y⟫_ℝ / (‖w‖ * ‖y‖)
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  set a₁ : ℝ := b₁ / ‖y‖
  set a₂ : ℝ := b₂ / ‖y‖
  have hcs : c ^ 2 + s ^ 2 = 1 := sq_cos_add_sq_sin_dir w y
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have huw : ⟪u, w⟫_ℝ = c * ‖w‖ := by
    rw [real_inner_smul_left, real_inner_comm]
    simp only [c]
    field_simp [hw_pos.ne', hy_pos.ne']
  set w_perp : H := w - (c * ‖w‖) • u
  have hw_decomp := ortho_decomp_norm_perp (z := w) hu_norm
  dsimp only at hw_decomp
  rw [huw] at hw_decomp
  have hw_perp_orth : ⟪u, w_perp⟫_ℝ = 0 := by
    change ⟪u, w - (c * ‖w‖) • u⟫_ℝ = 0
    exact hw_decomp.1
  have hw_perp_norm : ‖w_perp‖ = s * ‖w‖ := by
    have hsq : ‖w_perp‖ ^ 2 = (s * ‖w‖) ^ 2 := by
      have hs_sq : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq' hcs
      nlinarith [hw_decomp.2]
    nlinarith [norm_nonneg w_perp, mul_nonneg hs_nonneg hw_pos.le]
  set v : H := (1 / ‖w_perp‖) • w_perp
  have huv : ⟪u, v⟫_ℝ = 0 := by
    rw [inner_smul_right, hw_perp_orth, mul_zero]
  have hv_norm_le : ‖v‖ ≤ 1 := by
    rcases eq_or_ne w_perp 0 with hwp | hwp
    · simp [v, hwp]
    · have hwp_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hwp
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hwp_pos).le,
        one_div_mul_cancel hwp_pos.ne']
  have hwv : ⟪w_perp, v⟫_ℝ = s * ‖w‖ := by
    rcases eq_or_ne w_perp 0 with hwp | hwp
    · simp [v, hwp, hw_perp_norm.symm]
    · have hwp_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hwp
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        one_div_mul_cancel hwp_pos.ne', one_mul, hw_perp_norm]
  set αStar : ℝ :=
    if c < a₂ / ρ then a₂
    else if a₁ / ρ < c then a₁
    else c * ρ
  set βStar : ℝ := Real.sqrt (ρ ^ 2 - αStar ^ 2)
  have hα_bounds : a₂ ≤ αStar ∧ αStar ≤ a₁ := by
    by_cases hc2 : c < a₂ / ρ
    · simp only [αStar, hc2, ↓reduceIte]
      exact ⟨le_rfl, div_le_div_of_nonneg_right hb hy_pos.le⟩
    · simp only [αStar, hc2, ↓reduceIte]
      by_cases hc1 : a₁ / ρ < c
      · simp only [hc1, ↓reduceIte]
        exact ⟨div_le_div_of_nonneg_right hb hy_pos.le, le_rfl⟩
      · simp only [hc1, ↓reduceIte]
        exact ⟨(div_le_iff₀ hρ_pos).mp (not_lt.mp hc2), (le_div_iff₀ hρ_pos).mp (not_lt.mp hc1)⟩
  have hα_abs : αStar ^ 2 ≤ ρ ^ 2 := by
    have hlow : -ρ ≤ αStar := ((le_div_iff₀ hy_pos).mpr (by linarith)).trans hα_bounds.1
    have hhigh : αStar ≤ ρ := hα_bounds.2.trans ((div_le_iff₀ hy_pos).mpr hb1)
    nlinarith
  have hβ_sq : βStar ^ 2 = ρ ^ 2 - αStar ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hα_abs)
  set θStar : H := αStar • u + βStar • v
  have hθ_mem : θStar ∈ sphereSlabSet y b₁ b₂ ρ := by
    rw [mem_sphereSlabSet_iff]
    have hyθ : ⟪y, θStar⟫_ℝ = ‖y‖ * αStar := by
      have hyu : ⟪y, u⟫_ℝ = ‖y‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          one_div_mul_cancel hy_pos.ne', one_mul]
      have hyv : ⟪y, v⟫_ℝ = 0 := by
        have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        calc ⟪y, v⟫_ℝ = ⟪‖y‖ • u, v⟫_ℝ := by rw [← hy_eq]
        _ = ‖y‖ * ⟪u, v⟫_ℝ := real_inner_smul_left _ _ _
        _ = 0 := by rw [huv, mul_zero]
      rw [inner_add_right]
      rw [inner_smul_right, hyu]
      rw [inner_smul_right, hyv]
      ring
    have hnorm_sq : ‖θStar‖ ^ 2 ≤ ρ ^ 2 := by
      calc
        ‖θStar‖ ^ 2 = ⟪αStar • u + βStar • v, αStar • u + βStar • v⟫_ℝ :=
          (real_inner_self_eq_norm_sq θStar).symm
        _ = αStar ^ 2 * ⟪u, u⟫_ℝ + 2 * αStar * βStar * ⟪u, v⟫_ℝ + βStar ^ 2 * ⟪v, v⟫_ℝ := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
            real_inner_comm v u]
          ring
        _ = αStar ^ 2 + βStar ^ 2 * ‖v‖ ^ 2 := by
          rw [huu, huv, real_inner_self_eq_norm_sq]
          ring
        _ ≤ αStar ^ 2 + βStar ^ 2 * 1 := by
          gcongr
          nlinarith [norm_nonneg v]
        _ = ρ ^ 2 := by rw [mul_one, hβ_sq]; ring
    exact ⟨by rw [hyθ, mul_comm]; exact (div_le_iff₀ hy_pos).mp hα_bounds.1,
      by rw [hyθ, mul_comm]; exact (le_div_iff₀ hy_pos).mp hα_bounds.2,
      by nlinarith [norm_nonneg θStar, hρ]⟩
  have hinner_val : ⟪w, θStar⟫_ℝ =
      (if c < a₂ / ρ then s * Real.sqrt (ρ ^ 2 - a₂ ^ 2) + a₂ * c
       else if a₁ / ρ < c then s * Real.sqrt (ρ ^ 2 - a₁ ^ 2) + a₁ * c
       else ρ) * ‖w‖ := by
    have hw_eq : w = (c * ‖w‖) • u + w_perp := by simp [w_perp]
    have hw_perp_u : ⟪w_perp, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_perp_orth
    have h1 : ⟪w, θStar⟫_ℝ = (c * αStar + s * βStar) * ‖w‖ := by
      calc
        ⟪w, θStar⟫_ℝ = ⟪(c * ‖w‖) • u + w_perp, αStar • u + βStar • v⟫_ℝ := by rw [← hw_eq]
        _ = (c * ‖w‖) * αStar * ⟪u, u⟫_ℝ + (c * ‖w‖) * βStar * ⟪u, v⟫_ℝ +
              αStar * ⟪w_perp, u⟫_ℝ + βStar * ⟪w_perp, v⟫_ℝ := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
          ring
        _ = (c * αStar + s * βStar) * ‖w‖ := by
          rw [huu, huv, hw_perp_u, hwv]
          ring
    rw [h1]
    congr 1
    by_cases hc2 : c < a₂ / ρ
    · simp only [αStar, βStar, hc2, ↓reduceIte]
      ring
    · simp only [αStar, βStar, hc2, ↓reduceIte]
      by_cases hc1 : a₁ / ρ < c
      · simp only [hc1, ↓reduceIte]
        ring
      · simp only [hc1, ↓reduceIte]
        have hβ_mid : Real.sqrt (ρ ^ 2 - (c * ρ) ^ 2) = s * ρ := by
          have h1 : ρ ^ 2 - (c * ρ) ^ 2 = (1 - c ^ 2) * ρ ^ 2 := by ring
          have h1c : 0 ≤ 1 - c ^ 2 := by
            have hs_sq : s ^ 2 = 1 - c ^ 2 := eq_sub_of_add_eq' hcs
            linarith [sq_nonneg s]
          rw [h1, Real.sqrt_mul h1c, Real.sqrt_sq hρ_pos.le]
        rw [hβ_mid]
        calc
          c * (c * ρ) + s * (s * ρ) = (c ^ 2 + s ^ 2) * ρ := by ring
          _ = ρ := by rw [hcs, one_mul]
  exact ⟨θStar, hθ_mem, hinner_val⟩

/-- Greatest element characterization of the closed-form maximum over `sphereSlabSet y b₁ b₂ ρ`. -/
theorem isGreatest_inner_sphereSlabSet (w : H) {y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖) :
    IsGreatest ((fun θ ↦ ⟪w, θ⟫_ℝ) '' sphereSlabSet y b₁ b₂ ρ)
      (sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ, hval⟩ := exists_mem_sphereSlabSet_inner_eq w hρ hb2 hb hb1
    exact ⟨θ, hθ, hval⟩
  · rintro x ⟨θ, hθ, rfl⟩
    exact inner_le_sphereSlabMaxDir_mul_norm hρ hb2 hb hb1 hθ

/-- Exact closed-form formula `sphereSlabMaxVal w y b₁ b₂ ρ = sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖`
in an arbitrary real inner product space `H`. -/
theorem sphereSlabMaxVal_eq (w : H) {y : H} {b₁ b₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖) :
    sphereSlabMaxVal w y b₁ b₂ ρ = sphereSlabMaxDir w y b₁ b₂ ρ * ‖w‖ :=
  (isGreatest_inner_sphereSlabSet w hρ hb2 hb hb1).csSup_eq

/-- Positive homogeneity of `sphereSlabMaxVal` in the objective vector `w`. -/
theorem sphereSlabMaxVal_smul_left_of_nonneg {t : ℝ} (ht : 0 ≤ t) (w y : H)
    {b₁ b₂ ρ : ℝ} (hρ : 0 ≤ ρ) (hb2 : -ρ * ‖y‖ ≤ b₂) (hb : b₂ ≤ b₁) (hb1 : b₁ ≤ ρ * ‖y‖) :
    sphereSlabMaxVal (t • w) y b₁ b₂ ρ = t * sphereSlabMaxVal w y b₁ b₂ ρ := by
  rw [sphereSlabMaxVal_eq (t • w) hρ hb2 hb hb1, sphereSlabMaxVal_eq w hρ hb2 hb hb1]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [sphereSlabMaxDir_smul_left_of_pos ht_pos, norm_smul, Real.norm_of_nonneg ht_pos.le]
    ring

end MainMaximization

section Witnesses

private abbrev mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_inner (a b c d : ℝ) :
    ⟪mkVec2 a b, mkVec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change c * a + d * b = a * c + b * d
  ring

private lemma mkVec2_norm_eq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖mkVec2 a b‖ = r := by
  have h1 : ‖mkVec2 a b‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mkVec2_inner]
    linarith
  nlinarith [norm_nonneg (mkVec2 a b)]

private abbrev mkVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c)

private lemma mkVec3_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪mkVec3 a₁ b₁ c₁, mkVec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change a₂ * a₁ + b₂ * b₁ + c₂ * c₁ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂
  ring

private lemma mkVec3_norm_eq {a b c r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ‖mkVec3 a b c‖ = r := by
  have h1 : ‖mkVec3 a b c‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mkVec3_inner]
    linarith
  nlinarith [norm_nonneg (mkVec3 a b c)]

/-- Concrete rational Pythagorean witnesses in `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` verifying all three maximization regimes (lower slab face, interior
ball tangency `d = ρ`, and upper slab face) for both `0 ≤ b₂` and `b₂ < 0` (including `b₁ < 0`),
with all vectors having strictly nonzero coordinates. -/
private theorem exists_sphereSlabMaxVal_witnesses :
    ∃ (y₂ w₂_low w₂_mid w₂_high : EuclideanSpace ℝ (Fin 2))
      (y₃ w₃_neg w₃_zero w₃_pos : EuclideanSpace ℝ (Fin 3)),
      y₂ ≠ 0 ∧ w₂_low ≠ 0 ∧ w₂_mid ≠ 0 ∧ w₂_high ≠ 0 ∧
      y₃ ≠ 0 ∧ w₃_neg ≠ 0 ∧ w₃_zero ≠ 0 ∧ w₃_pos ≠ 0 ∧
      -- Case `0 ≤ b₂` in `EuclideanSpace ℝ (Fin 2)` (`ρ = 25`, `b₂ = 35`, `b₁ = 100`):
      sphereSlabMaxDir w₂_low y₂ 100 35 25 = 527 / 25 ∧
      sphereSlabMaxVal w₂_low y₂ 100 35 25 = 527 ∧
      sphereSlabMaxDir w₂_mid y₂ 100 35 25 = 25 ∧
      sphereSlabMaxVal w₂_mid y₂ 100 35 25 = 625 ∧
      sphereSlabMaxDir w₂_high y₂ 100 35 25 = 24 ∧
      sphereSlabMaxVal w₂_high y₂ 100 35 25 = 600 ∧
      -- Case `b₂ < 0 ≤ b₁` in `EuclideanSpace ℝ (Fin 2)` (`ρ = 25`, `b₂ = -100`, `b₁ = 35`):
      sphereSlabMaxDir (-w₂_high) y₂ 35 (-100) 25 = 24 ∧
      sphereSlabMaxVal (-w₂_high) y₂ 35 (-100) 25 = 600 ∧
      sphereSlabMaxDir (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (20 : ℝ) else -15))
        y₂ 35 (-100) 25 = 25 ∧
      sphereSlabMaxVal (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (20 : ℝ) else -15))
        y₂ 35 (-100) 25 = 625 ∧
      sphereSlabMaxDir w₂_high y₂ 35 (-100) 25 = 15 ∧
      sphereSlabMaxVal w₂_high y₂ 35 (-100) 25 = 375 ∧
      -- Case `b₂ ≤ b₁ < 0` in `EuclideanSpace ℝ (Fin 3)` (`ρ = 25`, `b₂ = -60`, `b₁ = -21`):
      sphereSlabMaxDir w₃_pos y₃ (-21) (-60) 25 = 24 ∧
      sphereSlabMaxVal w₃_pos y₃ (-21) (-60) 25 = 360 ∧
      sphereSlabMaxDir w₃_zero y₃ (-21) (-60) 25 = 25 ∧
      sphereSlabMaxVal w₃_zero y₃ (-21) (-60) 25 = 375 ∧
      sphereSlabMaxDir w₃_neg y₃ (-21) (-60) 25 = 315 / 13 ∧
      sphereSlabMaxVal w₃_neg y₃ (-21) (-60) 25 = 945 := by
  let y₂ := mkVec2 3 4
  let w₂_low := mkVec2 15 (-20)
  let w₂_mid := mkVec2 (-7) 24
  let w₂_high := mkVec2 7 24
  let w₂_orth := mkVec2 20 (-15)
  let y₃ := mkVec3 1 2 2
  let w₃_neg := mkVec3 (-22) (-29) (-14)
  let w₃_zero := mkVec3 (-11) (-10) 2
  let w₃_pos := mkVec3 14 (-5) (-2)
  have hy2_n : ‖y₂‖ = 5 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hw2l_n : ‖w₂_low‖ = 25 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hw2m_n : ‖w₂_mid‖ = 25 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hw2h_n : ‖w₂_high‖ = 25 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hw2o_n : ‖w₂_orth‖ = 25 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hy3_n : ‖y₃‖ = 3 := mkVec3_norm_eq (by norm_num) (by norm_num)
  have hw3n_n : ‖w₃_neg‖ = 39 := mkVec3_norm_eq (by norm_num) (by norm_num)
  have hw3z_n : ‖w₃_zero‖ = 15 := mkVec3_norm_eq (by norm_num) (by norm_num)
  have hw3p_n : ‖w₃_pos‖ = 15 := mkVec3_norm_eq (by norm_num) (by norm_num)
  have hd2_low : sphereSlabMaxDir w₂_low y₂ 100 35 25 = 527 / 25 := by
    rw [sphereSlabMaxDir_eq_core w₂_low (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec2_inner, hw2l_n, hy2_n]
    have hsqrt1 : Real.sqrt (1 - ((15 * 3 + -20 * 4) / (25 * 5)) ^ 2) = 24 / 25 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (35 / 5) ^ 2) = 24 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h1
    · exfalso; norm_num at h1
  have hv2_low : sphereSlabMaxVal w₂_low y₂ 100 35 25 = 527 := by
    rw [sphereSlabMaxVal_eq w₂_low (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_low, hw2l_n]
    norm_num
  have hd2_mid : sphereSlabMaxDir w₂_mid y₂ 100 35 25 = 25 := by
    rw [sphereSlabMaxDir_eq_core w₂_mid (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec2_inner, hw2m_n, hy2_n]
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · exfalso; norm_num at h2
    · rfl
  have hv2_mid : sphereSlabMaxVal w₂_mid y₂ 100 35 25 = 625 := by
    rw [sphereSlabMaxVal_eq w₂_mid (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_mid, hw2m_n]
    norm_num
  have hd2_high : sphereSlabMaxDir w₂_high y₂ 100 35 25 = 24 := by
    rw [sphereSlabMaxDir_eq_core w₂_high (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec2_inner, hw2h_n, hy2_n]
    have hsqrt1 : Real.sqrt (1 - ((7 * 3 + 24 * 4) / (25 * 5)) ^ 2) = 44 / 125 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (100 / 5) ^ 2) = 15 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h2
  have hv2_high : sphereSlabMaxVal w₂_high y₂ 100 35 25 = 600 := by
    rw [sphereSlabMaxVal_eq w₂_high (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_high, hw2h_n]
    norm_num
  have hd2_neg_low : sphereSlabMaxDir (-w₂_high) y₂ 35 (-100) 25 = 24 := by
    rw [sphereSlabMaxDir_eq_core (-w₂_high) (by norm_num) (by norm_num)]
    dsimp only
    rw [inner_neg_left, norm_neg, mkVec2_inner, hw2h_n, hy2_n]
    have hsqrt1 : Real.sqrt (1 - (-(7 * 3 + 24 * 4) / (25 * 5)) ^ 2) = 44 / 125 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (-100 / 5) ^ 2) = 15 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h1
    · exfalso; norm_num at h1
  have hv2_neg_low : sphereSlabMaxVal (-w₂_high) y₂ 35 (-100) 25 = 600 := by
    rw [sphereSlabMaxVal_eq (-w₂_high) (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_neg_low, norm_neg, hw2h_n]
    norm_num
  have hd2_neg_mid : sphereSlabMaxDir w₂_orth y₂ 35 (-100) 25 = 25 := by
    rw [sphereSlabMaxDir_eq_core w₂_orth (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec2_inner, hw2o_n, hy2_n]
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · exfalso; norm_num at h2
    · rfl
  have hv2_neg_mid : sphereSlabMaxVal w₂_orth y₂ 35 (-100) 25 = 625 := by
    rw [sphereSlabMaxVal_eq w₂_orth (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_neg_mid, hw2o_n]
    norm_num
  have hd2_neg_high : sphereSlabMaxDir w₂_high y₂ 35 (-100) 25 = 15 := by
    rw [sphereSlabMaxDir_eq_core w₂_high (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec2_inner, hw2h_n, hy2_n]
    have hsqrt1 : Real.sqrt (1 - ((7 * 3 + 24 * 4) / (25 * 5)) ^ 2) = 44 / 125 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (35 / 5) ^ 2) = 24 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h2
  have hv2_neg_high : sphereSlabMaxVal w₂_high y₂ 35 (-100) 25 = 375 := by
    rw [sphereSlabMaxVal_eq w₂_high (by norm_num) (by rw [hy2_n]; norm_num) (by norm_num)
      (by rw [hy2_n]; norm_num), hd2_neg_high, hw2h_n]
    norm_num
  have hd3_pos : sphereSlabMaxDir w₃_pos y₃ (-21) (-60) 25 = 24 := by
    rw [sphereSlabMaxDir_eq_core w₃_pos (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec3_inner, hw3p_n, hy3_n]
    have hsqrt1 : Real.sqrt (1 - ((14 * 1 + -5 * 2 + -2 * 2) / (15 * 3)) ^ 2) = 1 := by
      norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (-21 / 3) ^ 2) = 24 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h2
  have hv3_pos : sphereSlabMaxVal w₃_pos y₃ (-21) (-60) 25 = 360 := by
    rw [sphereSlabMaxVal_eq w₃_pos (by norm_num) (by rw [hy3_n]; norm_num) (by norm_num)
      (by rw [hy3_n]; norm_num), hd3_pos, hw3p_n]
    norm_num
  have hd3_zero : sphereSlabMaxDir w₃_zero y₃ (-21) (-60) 25 = 25 := by
    rw [sphereSlabMaxDir_eq_core w₃_zero (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec3_inner, hw3z_n, hy3_n]
    split_ifs with h1 h2
    · exfalso; norm_num at h1
    · exfalso; norm_num at h2
    · rfl
  have hv3_zero : sphereSlabMaxVal w₃_zero y₃ (-21) (-60) 25 = 375 := by
    rw [sphereSlabMaxVal_eq w₃_zero (by norm_num) (by rw [hy3_n]; norm_num) (by norm_num)
      (by rw [hy3_n]; norm_num), hd3_zero, hw3z_n]
    norm_num
  have hd3_neg : sphereSlabMaxDir w₃_neg y₃ (-21) (-60) 25 = 315 / 13 := by
    rw [sphereSlabMaxDir_eq_core w₃_neg (by norm_num) (by norm_num)]
    dsimp only
    rw [mkVec3_inner, hw3n_n, hy3_n]
    have hsqrt1 : Real.sqrt (1 - ((-22 * 1 + -29 * 2 + -14 * 2) / (39 * 3)) ^ 2) = 5 / 13 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt (25 ^ 2 - (-60 / 3) ^ 2) = 15 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    split_ifs with h1
    · rw [hsqrt1, hsqrt2]; norm_num
    · exfalso; norm_num at h1
    · exfalso; norm_num at h1
  have hv3_neg : sphereSlabMaxVal w₃_neg y₃ (-21) (-60) 25 = 945 := by
    rw [sphereSlabMaxVal_eq w₃_neg (by norm_num) (by rw [hy3_n]; norm_num) (by norm_num)
      (by rw [hy3_n]; norm_num), hd3_neg, hw3n_n]
    norm_num
  refine ⟨y₂, w₂_low, w₂_mid, w₂_high, y₃, w₃_neg, w₃_zero, w₃_pos,
    norm_pos_iff.mp (by rw [hy2_n]; norm_num),
    norm_pos_iff.mp (by rw [hw2l_n]; norm_num),
    norm_pos_iff.mp (by rw [hw2m_n]; norm_num),
    norm_pos_iff.mp (by rw [hw2h_n]; norm_num),
    norm_pos_iff.mp (by rw [hy3_n]; norm_num),
    norm_pos_iff.mp (by rw [hw3n_n]; norm_num),
    norm_pos_iff.mp (by rw [hw3z_n]; norm_num),
    norm_pos_iff.mp (by rw [hw3p_n]; norm_num),
    hd2_low, hv2_low, hd2_mid, hv2_mid, hd2_high, hv2_high,
    hd2_neg_low, hv2_neg_low, hd2_neg_mid, hv2_neg_mid, hd2_neg_high, hv2_neg_high,
    hd3_pos, hv3_pos, hd3_zero, hv3_zero, hd3_neg, hv3_neg⟩

end Witnesses

end PaperLib.Optimization
