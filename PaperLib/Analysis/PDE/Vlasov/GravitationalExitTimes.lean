module

public import PaperLib.Analysis.PDE.Vlasov.GravitationalCharacteristics

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gravitational Exit Times, Apex Bounds, and Parabolic Arch Estimates

This module develops the vertical dynamics, strong concavity, backward and forward boundary exit
times, boundary hitting maps, boundary-to-boundary duality, boundary speed conservation, unique
apex-time splitting bounds, vertical velocity-exit-time equivalence, and parabolic arch lower
bounds for gravitational characteristics in the horizontally-periodic upper half-space
`𝕋² × (0, ∞)`.

## Main declarations

- `KineticTransport.hasDerivAt_gravCharPos_third`,
  `KineticTransport.hasDerivAt_gravCharVel_third`,
  `KineticTransport.gravCharVel_third_sub_bounds`,
  `KineticTransport.strictAnti_gravCharVel_third`,
  `KineticTransport.gravCharPos_third_quadratic_bounds`,
  `KineticTransport.gravCharPos_third_concave_chord`
- `KineticTransport.gravBackwardExitTime`, `KineticTransport.gravForwardExitTime`,
  `KineticTransport.gravXbCover`, `KineticTransport.gravVbCover`,
  `KineticTransport.gravXfCover`, `KineticTransport.gravVfCover`,
  `KineticTransport.gravBackwardExitTimeHS`, `KineticTransport.gravForwardExitTimeHS`,
  `KineticTransport.gravXb`, `KineticTransport.gravVb`,
  `KineticTransport.gravXf`, `KineticTransport.gravVf`,
  `KineticTransport.gravBackwardExitTime_nonneg`, `KineticTransport.gravForwardExitTime_nonneg`,
  `KineticTransport.gravBackwardExitTime_eq_of_hit`,
  `KineticTransport.gravForwardExitTime_eq_of_hit`,
  `KineticTransport.gravBackwardExitTime_spec`, `KineticTransport.gravForwardExitTime_spec`,
  `KineticTransport.gravBackwardExitTime_pos`, `KineticTransport.gravXbCover_third_eq_zero`,
  `KineticTransport.gravCharPos_neg_pos_of_mem_Ioo`, `KineticTransport.gravVbCover_mem_incoming`,
  `KineticTransport.gravForwardExitTime_pos`, `KineticTransport.gravXfCover_third_eq_zero`,
  `KineticTransport.gravCharPos_pos_of_mem_Ioo`, `KineticTransport.gravVfCover_mem_outgoing`,
  `KineticTransport.gravBackwardExitTime_eq_zero_of_bdry_nonneg`,
  `KineticTransport.gravForwardExitTime_eq_zero_of_bdry_nonpos`,
  `KineticTransport.gravForwardExitTime_gravXb_eq_add`,
  `KineticTransport.gravForwardExitTime_le_gravForwardExitTime_gravXb`,
  `KineticTransport.gravBackwardExit_gravXf_eq`,
  `KineticTransport.gravForwardExit_gravXb_eq`
- `KineticTransport.norm_gravVb_eq`, `KineticTransport.norm_gravVf_eq`,
  `KineticTransport.existsUnique_gravApexTime`, `KineticTransport.gravApexTime_bounds`,
  `KineticTransport.abs_vel_third_bounds_of_outgoing`,
  `KineticTransport.gravVbCover_third_bounds_of_outgoing`,
  `KineticTransport.abs_vel_third_bounds_half_of_outgoing`,
  `KineticTransport.gravVbCover_third_bounds_half_of_outgoing`,
  `KineticTransport.vel_third_bounds_of_incoming`,
  `KineticTransport.abs_gravVfCover_third_bounds_of_incoming`,
  `KineticTransport.gravCharPos_arch_quadratic_lower_bound`,
  `KineticTransport.gravCharPos_arch_lower_bound`
-/

public section

open Filter Function Set
open scoped NNReal Topology Real

namespace KineticTransport

variable {g ϱ₁ ϱ₂ ϱ₃ : ℝ} {φ : Pos3 → ℝ}

/-! ### 1. Vertical Dynamics and Strong Concavity -/

section VerticalDynamics

/-- Derivative of the third position coordinate along a characteristic. -/
theorem hasDerivAt_gravCharPos_third (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun r ↦ gravCharPos hφ r t x v 2) (gravCharVel hφ s t x v 2) s := by
  exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_gravCharPos hφ t x v s)

/-- Derivative of the third velocity coordinate along a characteristic. -/
theorem hasDerivAt_gravCharVel_third (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun r ↦ gravCharVel hφ r t x v 2)
      (-gradient (totalGravPotential g φ) (gravCharPos hφ s t x v) 2) s := by
  have h := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_gravCharVel hφ t x v s)
  exact h.congr_deriv rfl

/-- Linear comparison bounds for the vertical velocity increment on `[a, b]`. -/
theorem gravCharVel_third_sub_bounds (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) {a b : ℝ} (hab : a ≤ b) :
    -(g + ϱ₃) * (b - a) ≤ gravCharVel hφ b t x v 2 - gravCharVel hφ a t x v 2 ∧
      gravCharVel hφ b t x v 2 - gravCharVel hφ a t x v 2 ≤ -(g - ϱ₃) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun r ↦ gravCharVel hφ r t x v 2) (Set.Icc a b) :=
      fun r _ ↦ (hasDerivAt_gravCharVel_third hφ t x v r).continuousAt.continuousWithinAt
    have hdiff : ∀ r ∈ Set.Ioo a b,
        HasDerivAt (fun u ↦ gravCharVel hφ u t x v 2)
          (-gradient (totalGravPotential g φ) (gravCharPos hφ r t x v) 2) r :=
      fun r _ ↦ hasDerivAt_gravCharVel_third hφ t x v r
    rcases exists_hasDerivAt_eq_slope (fun r ↦ gravCharVel hφ r t x v 2)
        (fun r ↦ -gradient (totalGravPotential g φ) (gravCharPos hφ r t x v) 2) hlt hcont
        hdiff with ⟨c, _, hc⟩
    have hfb := vertical_force_bounds hφ (gravCharPos hφ c t x v)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul : gravCharVel hφ b t x v 2 - gravCharVel hφ a t x v 2 =
        (-gradient (totalGravPotential g φ) (gravCharPos hφ c t x v) 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hba)]
    rw [hmul]
    constructor <;> nlinarith

/-- The vertical velocity `s ↦ V₃(s)` is strictly decreasing. -/
theorem strictAnti_gravCharVel_third (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) :
    StrictAnti (fun s ↦ gravCharVel hφ s t x v 2) := by
  intro a b hab
  have hb := (gravCharVel_third_sub_bounds hφ t x v hab.le).2
  have hg := hφ.g_pos
  have hϱ := hφ.ϱ₃_le
  nlinarith

/-- Two-sided quadratic comparison bounds for vertical position `X₃(s)` expanded around any `s₀`. -/
theorem gravCharPos_third_quadratic_bounds (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) (s₀ s : ℝ) :
    gravCharPos hφ s₀ t x v 2 + gravCharVel hφ s₀ t x v 2 * (s - s₀) -
        ((g + ϱ₃) / 2) * (s - s₀) ^ 2 ≤ gravCharPos hφ s t x v 2 ∧
      gravCharPos hφ s t x v 2 ≤
        gravCharPos hφ s₀ t x v 2 + gravCharVel hφ s₀ t x v 2 * (s - s₀) -
          ((g - ϱ₃) / 2) * (s - s₀) ^ 2 := by
  let hlo : ℝ → ℝ := fun r ↦
    gravCharPos hφ r t x v 2 -
      (gravCharPos hφ s₀ t x v 2 + gravCharVel hφ s₀ t x v 2 * (r - s₀) -
        ((g + ϱ₃) / 2) * (r - s₀) ^ 2)
  let hup : ℝ → ℝ := fun r ↦
    gravCharPos hφ r t x v 2 -
      (gravCharPos hφ s₀ t x v 2 + gravCharVel hφ s₀ t x v 2 * (r - s₀) -
        ((g - ϱ₃) / 2) * (r - s₀) ^ 2)
  have hhlo : ∀ r, HasDerivAt hlo
      (gravCharVel hφ r t x v 2 - gravCharVel hφ s₀ t x v 2 + (g + ϱ₃) * (r - s₀)) r := by
    intro r
    have hq : HasDerivAt (fun u ↦ gravCharPos hφ s₀ t x v 2 +
        gravCharVel hφ s₀ t x v 2 * (u - s₀) - ((g + ϱ₃) / 2) * (u - s₀) ^ 2)
        (gravCharVel hφ s₀ t x v 2 - (g + ϱ₃) * (r - s₀)) r := by
      have h1 : HasDerivAt (fun u ↦ u - s₀) 1 r := (hasDerivAt_id' r).sub_const s₀
      have h2 := h1.const_mul (gravCharVel hφ s₀ t x v 2)
      have h3 := (h1.pow 2).const_mul ((g + ϱ₃) / 2)
      exact (((hasDerivAt_const r (gravCharPos hφ s₀ t x v 2)).add h2).sub h3).congr_deriv
        (by ring)
    exact ((hasDerivAt_gravCharPos_third hφ t x v r).sub hq).congr_deriv (by ring)
  have hhup : ∀ r, HasDerivAt hup
      (gravCharVel hφ r t x v 2 - gravCharVel hφ s₀ t x v 2 + (g - ϱ₃) * (r - s₀)) r := by
    intro r
    have hq : HasDerivAt (fun u ↦ gravCharPos hφ s₀ t x v 2 +
        gravCharVel hφ s₀ t x v 2 * (u - s₀) - ((g - ϱ₃) / 2) * (u - s₀) ^ 2)
        (gravCharVel hφ s₀ t x v 2 - (g - ϱ₃) * (r - s₀)) r := by
      have h1 : HasDerivAt (fun u ↦ u - s₀) 1 r := (hasDerivAt_id' r).sub_const s₀
      have h2 := h1.const_mul (gravCharVel hφ s₀ t x v 2)
      have h3 := (h1.pow 2).const_mul ((g - ϱ₃) / 2)
      exact (((hasDerivAt_const r (gravCharPos hφ s₀ t x v 2)).add h2).sub h3).congr_deriv
        (by ring)
    exact ((hasDerivAt_gravCharPos_third hφ t x v r).sub hq).congr_deriv (by ring)
  have hlo0 : hlo s₀ = 0 := by simp [hlo]
  have hup0 : hup s₀ = 0 := by simp [hup]
  rcases le_total s₀ s with hle | hle
  · have h1 : hlo s₀ ≤ hlo s := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₀)
        (fun r _ ↦ (hhlo r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hhlo r).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle
      intro r hr
      rw [(hhlo r).deriv]
      have hb := (gravCharVel_third_sub_bounds hφ t x v (interior_subset hr)).1
      linarith
    have h2 : hup s ≤ hup s₀ := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici s₀)
        (fun r _ ↦ (hhup r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hhup r).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle
      intro r hr
      rw [(hhup r).deriv]
      have hb := (gravCharVel_third_sub_bounds hφ t x v (interior_subset hr)).2
      linarith
    dsimp only [hlo, hup] at h1 h2 hlo0 hup0
    constructor <;> [linarith; linarith]
  · have h1 : hlo s₀ ≤ hlo s := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic s₀)
        (fun r _ ↦ (hhlo r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hhlo r).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hle
      intro r hr
      rw [(hhlo r).deriv]
      have hb := (gravCharVel_third_sub_bounds hφ t x v (interior_subset hr)).1
      linarith
    have h2 : hup s ≤ hup s₀ := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic s₀)
        (fun r _ ↦ (hhup r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hhup r).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hle
      intro r hr
      rw [(hhup r).deriv]
      have hb := (gravCharVel_third_sub_bounds hφ t x v (interior_subset hr)).2
      linarith
    dsimp only [hlo, hup] at h1 h2 hlo0 hup0
    constructor <;> [linarith; linarith]

private lemma nonneg_of_antitone_deriv_eq_zero {h h' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hh : ∀ r, HasDerivAt h (h' r) r) (hanti : Antitone h')
    (ha : h a = 0) (hb : h b = 0) {r : ℝ} (hr : r ∈ Set.Icc a b) : 0 ≤ h r := by
  by_contra hneg
  push Not at hneg
  have hra : a < r := lt_of_le_of_ne hr.1 fun h' ↦ by subst h'; linarith
  have hrb : r < b := lt_of_le_of_ne hr.2 fun h' ↦ by subst h'; linarith
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun u ↦ (hh u).continuousAt
  rcases exists_hasDerivAt_eq_slope h h' hra hcont.continuousOn
      (fun u _ ↦ hh u) with ⟨c₁, hc₁, hslope₁⟩
  rcases exists_hasDerivAt_eq_slope h h' hrb hcont.continuousOn
      (fun u _ ↦ hh u) with ⟨c₂, hc₂, hslope₂⟩
  have h1 : h' c₁ < 0 := by
    rw [hslope₁, ha, sub_zero]
    exact div_neg_of_neg_of_pos hneg (sub_pos.mpr hra)
  have h2 : 0 < h' c₂ := by
    rw [hslope₂, hb, zero_sub]
    exact div_pos (neg_pos.mpr hneg) (sub_pos.mpr hrb)
  have hc12 : c₁ ≤ c₂ := le_of_lt (lt_trans hc₁.2 hc₂.1)
  linarith [hanti hc12]

/-- Strong concavity inequality for `X₃` on any interval `[a, b]`:
`X₃(r)` lies above the chord plus `((g - ϱ₃) / 2) (r - a) (b - r)`. -/
theorem gravCharPos_third_concave_chord (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) {a b r : ℝ} (hab : a < b) (hr : r ∈ Set.Icc a b) :
    ((b - r) / (b - a)) * gravCharPos hφ a t x v 2 +
      ((r - a) / (b - a)) * gravCharPos hφ b t x v 2 +
      ((g - ϱ₃) / 2) * (r - a) * (b - r) ≤ gravCharPos hφ r t x v 2 := by
  let m : ℝ := (gravCharPos hφ b t x v 2 - gravCharPos hφ a t x v 2) / (b - a)
  let h : ℝ → ℝ := fun u ↦
    gravCharPos hφ u t x v 2 - (gravCharPos hφ a t x v 2 + m * (u - a)) -
      ((g - ϱ₃) / 2) * (u - a) * (b - u)
  let h' : ℝ → ℝ := fun u ↦
    gravCharVel hφ u t x v 2 - m - ((g - ϱ₃) / 2) * (a + b - 2 * u)
  have hh : ∀ u, HasDerivAt h (h' u) u := by
    intro u
    have h1 : HasDerivAt (fun w ↦ gravCharPos hφ a t x v 2 + m * (w - a)) m u :=
      ((hasDerivAt_const u (gravCharPos hφ a t x v 2)).add
        (((hasDerivAt_id' u).sub_const a).const_mul m)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w ↦ ((g - ϱ₃) / 2) * (w - a) * (b - w))
        (((g - ϱ₃) / 2) * (a + b - 2 * u)) u := by
      have ha' : HasDerivAt (fun w ↦ w - a) 1 u := (hasDerivAt_id' u).sub_const a
      have hb' : HasDerivAt (fun w ↦ b - w) (-1) u :=
        ((hasDerivAt_const u b).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hprod := (ha'.const_mul ((g - ϱ₃) / 2)).mul hb'
      exact hprod.congr_deriv (by ring)
    exact ((hasDerivAt_gravCharPos_third hφ t x v u).sub h1).sub h2
  have hanti : Antitone h' := by
    intro u₁ u₂ hu
    have hb := (gravCharVel_third_sub_bounds hφ t x v hu).2
    dsimp only [h']
    linarith
  have ha0 : h a = 0 := by simp [h]
  have hb0 : h b = 0 := by
    dsimp only [h, m]
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    field_simp [hba]
    ring
  have hnonneg := nonneg_of_antitone_deriv_eq_zero hab.le hh hanti ha0 hb0 hr
  dsimp only [h, m] at hnonneg
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hlin : gravCharPos hφ a t x v 2 +
      (gravCharPos hφ b t x v 2 - gravCharPos hφ a t x v 2) / (b - a) * (r - a) =
      ((b - r) / (b - a)) * gravCharPos hφ a t x v 2 +
        ((r - a) / (b - a)) * gravCharPos hφ b t x v 2 := by
    field_simp [hba]
    ring
  linarith

end VerticalDynamics

/-! ### 2. Backward and Forward Exit Times and Boundary Hit Maps -/

section ExitTimes

/-- Backward exit time `t_b(x, v)` from the upper half-space along the gravitational
characteristic. -/
public noncomputable def gravBackwardExitTime (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2}

/-- Definitional characterization of `gravBackwardExitTime`. -/
theorem gravBackwardExitTime_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravBackwardExitTime hφ = fun x v ↦
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2} := by
  rfl

/-- Evaluation formula for `gravBackwardExitTime`. -/
theorem gravBackwardExitTime_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravBackwardExitTime hφ x v =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2} := by
  rfl

/-- Forward exit time `t_f(x, v)` from the upper half-space along the gravitational
characteristic. -/
public noncomputable def gravForwardExitTime (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2}

/-- Definitional characterization of `gravForwardExitTime`. -/
theorem gravForwardExitTime_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravForwardExitTime hφ = fun x v ↦
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2} := by
  rfl

/-- Evaluation formula for `gravForwardExitTime`. -/
theorem gravForwardExitTime_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravForwardExitTime hφ x v =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2} := by
  rfl

/-- Backward exit position `x_b(x, v)` in the universal cover `ℝ³`. -/
public noncomputable def gravXbCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : Pos3 :=
  gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x v

/-- Definitional characterization of `gravXbCover`. -/
theorem gravXbCover_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravXbCover hφ = fun x v ↦ gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x v := by
  rfl

@[simp]
theorem gravXbCover_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravXbCover hφ x v = gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x v := by
  rfl

/-- Backward exit velocity `v_b(x, v)` in `ℝ³`. -/
public noncomputable def gravVbCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : Vel3 :=
  gravCharVel hφ (-gravBackwardExitTime hφ x v) 0 x v

/-- Definitional characterization of `gravVbCover`. -/
theorem gravVbCover_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravVbCover hφ = fun x v ↦ gravCharVel hφ (-gravBackwardExitTime hφ x v) 0 x v := by
  rfl

@[simp]
theorem gravVbCover_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravVbCover hφ x v = gravCharVel hφ (-gravBackwardExitTime hφ x v) 0 x v := by
  rfl

/-- Forward exit position `x_f(x, v)` in the universal cover `ℝ³`. -/
public noncomputable def gravXfCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : Pos3 :=
  gravCharPos hφ (gravForwardExitTime hφ x v) 0 x v

/-- Definitional characterization of `gravXfCover`. -/
theorem gravXfCover_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravXfCover hφ = fun x v ↦ gravCharPos hφ (gravForwardExitTime hφ x v) 0 x v := by
  rfl

@[simp]
theorem gravXfCover_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravXfCover hφ x v = gravCharPos hφ (gravForwardExitTime hφ x v) 0 x v := by
  rfl

/-- Forward exit velocity `v_f(x, v)` in `ℝ³`. -/
public noncomputable def gravVfCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) : Vel3 :=
  gravCharVel hφ (gravForwardExitTime hφ x v) 0 x v

/-- Definitional characterization of `gravVfCover`. -/
theorem gravVfCover_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravVfCover hφ = fun x v ↦ gravCharVel hφ (gravForwardExitTime hφ x v) 0 x v := by
  rfl

@[simp]
theorem gravVfCover_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravVfCover hφ x v = gravCharVel hφ (gravForwardExitTime hφ x v) 0 x v := by
  rfl

/-- Descended backward exit time on `PeriodicHalfSpace × Vel3`. -/
public noncomputable def gravBackwardExitTimeHS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : ℝ :=
  gravBackwardExitTime hφ (halfSpaceLift y) v

/-- Definitional characterization of `gravBackwardExitTimeHS`. -/
theorem gravBackwardExitTimeHS_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravBackwardExitTimeHS hφ = fun y v ↦ gravBackwardExitTime hφ (halfSpaceLift y) v := by
  rfl

@[simp]
theorem gravBackwardExitTimeHS_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) :
    gravBackwardExitTimeHS hφ y v = gravBackwardExitTime hφ (halfSpaceLift y) v := by
  rfl

/-- Descended forward exit time on `PeriodicHalfSpace × Vel3`. -/
public noncomputable def gravForwardExitTimeHS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : ℝ :=
  gravForwardExitTime hφ (halfSpaceLift y) v

/-- Definitional characterization of `gravForwardExitTimeHS`. -/
theorem gravForwardExitTimeHS_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravForwardExitTimeHS hφ = fun y v ↦ gravForwardExitTime hφ (halfSpaceLift y) v := by
  rfl

@[simp]
theorem gravForwardExitTimeHS_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) :
    gravForwardExitTimeHS hφ y v = gravForwardExitTime hφ (halfSpaceLift y) v := by
  rfl

/-- Descended backward boundary hitting position on `𝕋²`. -/
public noncomputable def gravXb (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : PeriodicBoundary :=
  projToBoundary (gravXbCover hφ (halfSpaceLift y) v)

/-- Definitional characterization of `gravXb`. -/
theorem gravXb_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravXb hφ = fun y v ↦ projToBoundary (gravXbCover hφ (halfSpaceLift y) v) := by
  rfl

@[simp]
theorem gravXb_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravXb hφ y v = projToBoundary (gravXbCover hφ (halfSpaceLift y) v) := by
  rfl

/-- Descended backward boundary hitting velocity in `ℝ³`. -/
public noncomputable def gravVb (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : Vel3 :=
  gravVbCover hφ (halfSpaceLift y) v

/-- Definitional characterization of `gravVb`. -/
theorem gravVb_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravVb hφ = fun y v ↦ gravVbCover hφ (halfSpaceLift y) v := by
  rfl

@[simp]
theorem gravVb_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravVb hφ y v = gravVbCover hφ (halfSpaceLift y) v := by
  rfl

/-- Descended forward boundary hitting position on `𝕋²`. -/
public noncomputable def gravXf (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : PeriodicBoundary :=
  projToBoundary (gravXfCover hφ (halfSpaceLift y) v)

/-- Definitional characterization of `gravXf`. -/
theorem gravXf_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravXf hφ = fun y v ↦ projToBoundary (gravXfCover hφ (halfSpaceLift y) v) := by
  rfl

@[simp]
theorem gravXf_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravXf hφ y v = projToBoundary (gravXfCover hφ (halfSpaceLift y) v) := by
  rfl

/-- Descended forward boundary hitting velocity in `ℝ³`. -/
public noncomputable def gravVf (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (y : PeriodicHalfSpace) (v : Vel3) : Vel3 :=
  gravVfCover hφ (halfSpaceLift y) v

/-- Definitional characterization of `gravVf`. -/
theorem gravVf_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravVf hφ = fun y v ↦ gravVfCover hφ (halfSpaceLift y) v := by
  rfl

@[simp]
theorem gravVf_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravVf hφ y v = gravVfCover hφ (halfSpaceLift y) v := by
  rfl

/-- Backward exit time is horizontally `ℤ²`-invariant. -/
theorem gravBackwardExitTime_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravBackwardExitTime hφ (latticeShift m n x) v = gravBackwardExitTime hφ x v := by
  simp only [gravBackwardExitTime_apply, gravCharPos_latticeShift, latticeShift_apply,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Forward exit time is horizontally `ℤ²`-invariant. -/
theorem gravForwardExitTime_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravForwardExitTime hφ (latticeShift m n x) v = gravForwardExitTime hφ x v := by
  simp only [gravForwardExitTime_apply, gravCharPos_latticeShift, latticeShift_apply,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Horizontal `ℤ²`-equivariance of `gravXbCover`. -/
theorem gravXbCover_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravXbCover hφ (latticeShift m n x) v = latticeShift m n (gravXbCover hφ x v) := by
  simp only [gravXbCover_apply, gravBackwardExitTime_latticeShift, gravCharPos_latticeShift]

/-- Horizontal `ℤ²`-invariance of `gravVbCover`. -/
theorem gravVbCover_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravVbCover hφ (latticeShift m n x) v = gravVbCover hφ x v := by
  simp only [gravVbCover_apply, gravBackwardExitTime_latticeShift, gravCharVel_latticeShift]

/-- Horizontal `ℤ²`-equivariance of `gravXfCover`. -/
theorem gravXfCover_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravXfCover hφ (latticeShift m n x) v = latticeShift m n (gravXfCover hφ x v) := by
  simp only [gravXfCover_apply, gravForwardExitTime_latticeShift, gravCharPos_latticeShift]

/-- Horizontal `ℤ²`-invariance of `gravVfCover`. -/
theorem gravVfCover_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) (v : Vel3) :
    gravVfCover hφ (latticeShift m n x) v = gravVfCover hφ x v := by
  simp only [gravVfCover_apply, gravForwardExitTime_latticeShift, gravCharVel_latticeShift]

/-- Lift-independence of `gravBackwardExitTimeHS`. -/
theorem gravBackwardExitTime_eq_HS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravBackwardExitTime hφ x v = gravBackwardExitTimeHS hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravBackwardExitTime_latticeShift, gravBackwardExitTimeHS_apply]

/-- Lift-independence of `gravForwardExitTimeHS`. -/
theorem gravForwardExitTime_eq_HS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravForwardExitTime hφ x v = gravForwardExitTimeHS hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravForwardExitTime_latticeShift, gravForwardExitTimeHS_apply]

/-- Lift-independence of `gravXb`. -/
theorem projToBoundary_gravXbCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    projToBoundary (gravXbCover hφ x v) = gravXb hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravXbCover_latticeShift, projToBoundary_latticeShift, gravXb_apply]

/-- Lift-independence of `gravVb`. -/
theorem gravVbCover_eq_gravVb (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravVbCover hφ x v = gravVb hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravVbCover_latticeShift, gravVb_apply]

/-- Lift-independence of `gravXf`. -/
theorem projToBoundary_gravXfCover (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    projToBoundary (gravXfCover hφ x v) = gravXf hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravXfCover_latticeShift, projToBoundary_latticeShift, gravXf_apply]

/-- Lift-independence of `gravVf`. -/
theorem gravVfCover_eq_gravVf (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    gravVfCover hφ x v = gravVf hφ (projToHalfSpace x) v := by
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq
      (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravVfCover_latticeShift, gravVf_apply]

private lemma exists_large_neg_gravCharPos_third (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (x : Pos3) (v : Vel3) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ M > 0, gravCharPos hφ (σ * M) 0 x v 2 < 0 := by
  have hc : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  set M : ℝ := max 1 ((|x 2| + |v 2| + 1) / ((g - ϱ₃) / 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM2 : (|x 2| + |v 2| + 1) / ((g - ϱ₃) / 2) ≤ M := le_max_right _ _
  refine ⟨M, hMpos, ?_⟩
  have hup := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 (σ * M)).2
  simp only [gravCharPos_self, gravCharVel_self, sub_zero] at hup
  have hσ2 : (σ * M) ^ 2 = M ^ 2 := by
    rcases hσ with rfl | rfl <;> ring
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin : v 2 * (σ * M) ≤ |v 2| * M := by
    calc v 2 * (σ * M) ≤ |v 2 * (σ * M)| := le_abs_self _
      _ = |v 2| * (|σ| * |M|) := by rw [abs_mul, abs_mul]
      _ = |v 2| * M := by rw [hσabs, one_mul, abs_of_pos hMpos]
  have hx : x 2 ≤ |x 2| := le_abs_self _
  have hquad : |x 2| + |v 2| + 1 ≤ ((g - ϱ₃) / 2) * M := by
    rwa [div_le_iff₀ hc, mul_comm] at hM2
  have hMsq : M ≤ M ^ 2 := by nlinarith
  have h1 : |x 2| + |v 2| * M ≤ (|x 2| + |v 2|) * M := by nlinarith [abs_nonneg (x 2)]
  nlinarith

/-- The backward exit time is always nonnegative. -/
theorem gravBackwardExitTime_nonneg (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    0 ≤ gravBackwardExitTime hφ x v := by
  rw [gravBackwardExitTime_apply]
  rcases exists_large_neg_gravCharPos_third hφ x v (-1) (Or.inr rfl) with ⟨M, hMpos, hMneg⟩
  have hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2} := by
    refine ⟨M, fun s hs ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hpos := hs.2 M ⟨hMpos, hgt⟩
    simp only [neg_one_mul] at hMneg
    linarith
  exact le_csSup hbdd ⟨le_rfl, fun τ hτ ↦ absurd hτ.1 (not_lt.mpr (le_trans hτ.2.le le_rfl))⟩

/-- The forward exit time is always nonnegative. -/
theorem gravForwardExitTime_nonneg (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) (v : Vel3) :
    0 ≤ gravForwardExitTime hφ x v := by
  rw [gravForwardExitTime_apply]
  rcases exists_large_neg_gravCharPos_third hφ x v 1 (Or.inl rfl) with ⟨M, hMpos, hMneg⟩
  have hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2} := by
    refine ⟨M, fun s hs ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hpos := hs.2 M ⟨hMpos, hgt⟩
    simp only [one_mul] at hMneg
    linarith
  exact le_csSup hbdd ⟨le_rfl, fun τ hτ ↦ absurd hτ.1 (not_lt.mpr (le_trans hτ.2.le le_rfl))⟩

/-- Exact hitting-time characterization for `gravBackwardExitTime`: whenever `x₃ ≥ 0`, `τ₀ > 0`,
and `X₃(-τ₀) = 0`, we have `gravBackwardExitTime hφ x v = τ₀`, `X₃(-τ) > 0` on `(0, τ₀)`, and
`V₃(-τ₀) > 0`. -/
theorem gravBackwardExitTime_eq_of_hit (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} {τ₀ : ℝ} (hx : 0 ≤ x 2) (hτ₀ : 0 < τ₀)
    (hhit : gravCharPos hφ (-τ₀) 0 x v 2 = 0) :
    gravBackwardExitTime hφ x v = τ₀ ∧
      (∀ τ ∈ Set.Ioo 0 τ₀, 0 < gravCharPos hφ (-τ) 0 x v 2) ∧
      0 < gravCharVel hφ (-τ₀) 0 x v 2 := by
  have hpos : ∀ τ ∈ Set.Ioo 0 τ₀, 0 < gravCharPos hφ (-τ) 0 x v 2 := by
    intro τ hτ
    have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := -τ₀) (b := 0) (r := -τ)
      (by linarith) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    simp only [gravCharPos_self, hhit, mul_zero, zero_add] at hconc
    have hterm1 : 0 ≤ ((-τ - -τ₀) / (0 - -τ₀)) * x 2 :=
      mul_nonneg (div_nonneg (by linarith [hτ.2]) (by linarith)) hx
    have hterm2 : 0 < ((g - ϱ₃) / 2) * (-τ - -τ₀) * (0 - -τ) := by
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have h1 : 0 < -τ - -τ₀ := by linarith [hτ.2]
      have h2 : 0 < 0 - -τ := by linarith [hτ.1]
      positivity
    linarith
  have hS : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2} =
      Set.Icc 0 τ₀ := by
    ext s
    constructor
    · rintro ⟨hs0, hs⟩
      refine ⟨hs0, ?_⟩
      by_contra hgt
      push Not at hgt
      have := hs τ₀ ⟨hτ₀, hgt⟩
      linarith
    · rintro ⟨hs0, hsle⟩
      exact ⟨hs0, fun τ hτ ↦ hpos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hsle⟩⟩
  have htb : gravBackwardExitTime hφ x v = τ₀ := by
    rw [gravBackwardExitTime_apply, hS, csSup_Icc hτ₀.le]
  have hvb : 0 < gravCharVel hφ (-τ₀) 0 x v 2 := by
    have hup := (gravCharPos_third_quadratic_bounds hφ 0 x v (-τ₀) 0).2
    simp only [gravCharPos_self, hhit, zero_add, sub_neg_eq_add] at hup
    have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
    nlinarith [mul_pos hg (sq_pos_of_pos hτ₀)]
  exact ⟨htb, hpos, hvb⟩

/-- Exact hitting-time characterization for `gravForwardExitTime`: whenever `x₃ ≥ 0`, `τ₀ > 0`,
and `X₃(τ₀) = 0`, we have `gravForwardExitTime hφ x v = τ₀`, `X₃(τ) > 0` on `(0, τ₀)`, and
`V₃(τ₀) < 0`. -/
theorem gravForwardExitTime_eq_of_hit (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} {τ₀ : ℝ} (hx : 0 ≤ x 2) (hτ₀ : 0 < τ₀)
    (hhit : gravCharPos hφ τ₀ 0 x v 2 = 0) :
    gravForwardExitTime hφ x v = τ₀ ∧
      (∀ τ ∈ Set.Ioo 0 τ₀, 0 < gravCharPos hφ τ 0 x v 2) ∧
      gravCharVel hφ τ₀ 0 x v 2 < 0 := by
  have hpos : ∀ τ ∈ Set.Ioo 0 τ₀, 0 < gravCharPos hφ τ 0 x v 2 := by
    intro τ hτ
    have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := 0) (b := τ₀) (r := τ)
      hτ₀ ⟨hτ.1.le, hτ.2.le⟩
    simp only [gravCharPos_self, hhit, mul_zero, add_zero] at hconc
    have hterm1 : 0 ≤ ((τ₀ - τ) / (τ₀ - 0)) * x 2 :=
      mul_nonneg (div_nonneg (by linarith [hτ.2]) (by linarith)) hx
    have hterm2 : 0 < ((g - ϱ₃) / 2) * (τ - 0) * (τ₀ - τ) := by
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have h1 : 0 < τ - 0 := by linarith [hτ.1]
      have h2 : 0 < τ₀ - τ := by linarith [hτ.2]
      positivity
    linarith
  have hS : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2} =
      Set.Icc 0 τ₀ := by
    ext s
    constructor
    · rintro ⟨hs0, hs⟩
      refine ⟨hs0, ?_⟩
      by_contra hgt
      push Not at hgt
      have := hs τ₀ ⟨hτ₀, hgt⟩
      linarith
    · rintro ⟨hs0, hsle⟩
      exact ⟨hs0, fun τ hτ ↦ hpos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hsle⟩⟩
  have htf : gravForwardExitTime hφ x v = τ₀ := by
    rw [gravForwardExitTime_apply, hS, csSup_Icc hτ₀.le]
  have hvf : gravCharVel hφ τ₀ 0 x v 2 < 0 := by
    have hup := (gravCharPos_third_quadratic_bounds hφ 0 x v τ₀ 0).2
    simp only [gravCharPos_self, hhit, zero_add, zero_sub] at hup
    have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
    nlinarith [mul_pos hg (sq_pos_of_pos hτ₀)]
  exact ⟨htf, hpos, hvf⟩

/-- Existence and full characterization of the backward exit time whenever `x₃ > 0` or
`(x₃ = 0 ∧ v ∈ outgoingVelSet)`. -/
theorem gravBackwardExitTime_spec (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    0 < gravBackwardExitTime hφ x v ∧
      gravCharPos hφ (-gravBackwardExitTime hφ x v) 0 x v 2 = 0 ∧
      (∀ τ ∈ Set.Ioo 0 (gravBackwardExitTime hφ x v), 0 < gravCharPos hφ (-τ) 0 x v 2) ∧
      gravVbCover hφ x v ∈ incomingVelSet := by
  have hx0 : 0 ≤ x 2 := by rcases hxv with h | ⟨h, _⟩ <;> linarith
  have hsmall : ∃ δ > 0, 0 < gravCharPos hφ (-δ) 0 x v 2 := by
    rcases hxv with hxpos | ⟨hxeq, hvout⟩
    · have hcont : Continuous (fun τ : ℝ ↦ gravCharPos hφ (-τ) 0 x v 2) :=
        continuous_iff_continuousAt.mpr fun τ ↦
          ((hasDerivAt_gravCharPos_third hφ 0 x v (-τ)).comp τ (hasDerivAt_neg τ)).continuousAt
      have h0 : 0 < (fun τ : ℝ ↦ gravCharPos hφ (-τ) 0 x v 2) 0 := by simpa using hxpos
      have hev := hcont.continuousAt.eventually (Ioi_mem_nhds h0)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
      refine ⟨ε / 2, half_pos hε, hball ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · rw [mem_outgoingVelSet_iff] at hvout
      have hgp : 0 < g + ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_nonneg]
      have hnv : 0 < -v 2 := neg_pos.mpr hvout
      set δ : ℝ := (-v 2) / (g + ϱ₃)
      have hδ : 0 < δ := div_pos hnv hgp
      refine ⟨δ, hδ, ?_⟩
      have hlo := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 (-δ)).1
      simp only [gravCharPos_self, gravCharVel_self, hxeq, zero_add, sub_zero] at hlo
      have hval : v 2 * (-δ) - (g + ϱ₃) / 2 * (-δ) ^ 2 = ((-v 2) ^ 2) / (2 * (g + ϱ₃)) := by
        dsimp only [δ]
        field_simp [ne_of_gt hgp]
        ring
      have hpos : 0 < (-v 2) ^ 2 / (2 * (g + ϱ₃)) := div_pos (sq_pos_of_pos hnv) (by positivity)
      linarith
  rcases hsmall with ⟨δ, hδpos, hδval⟩
  rcases exists_large_neg_gravCharPos_third hφ x v (-1) (Or.inr rfl) with ⟨M, hMpos, hMneg⟩
  simp only [neg_one_mul] at hMneg
  have hδM : δ < M := by
    by_contra hle
    push Not at hle
    have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := -δ) (b := 0) (r := -M)
      (by linarith) ⟨by linarith, by linarith⟩
    simp only [gravCharPos_self] at hconc
    have h1 : 0 ≤ ((0 - -M) / (0 - -δ)) * gravCharPos hφ (-δ) 0 x v 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hδval.le
    have h2 : 0 ≤ ((-M - -δ) / (0 - -δ)) * x 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hx0
    have h3 : 0 ≤ ((g - ϱ₃) / 2) * (-M - -δ) * (0 - -M) := by
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have ha : 0 ≤ -M - -δ := by linarith
      have hb : 0 ≤ 0 - -M := by linarith
      positivity
    linarith
  have hcont : ContinuousOn (fun τ : ℝ ↦ gravCharPos hφ (-τ) 0 x v 2) (Set.Icc δ M) :=
    fun τ _ ↦ (((hasDerivAt_gravCharPos_third hφ 0 x v (-τ)).comp τ
      (hasDerivAt_neg τ)).continuousAt).continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (gravCharPos hφ (-M) 0 x v 2) (gravCharPos hφ (-δ) 0 x v 2) :=
    ⟨hMneg.le, hδval.le⟩
  rcases intermediate_value_Icc' hδM.le hcont h0mem with ⟨τ₀, hτ₀mem, hhit⟩
  have hτ₀pos : 0 < τ₀ := lt_of_lt_of_le hδpos hτ₀mem.1
  rcases gravBackwardExitTime_eq_of_hit hφ hx0 hτ₀pos hhit with ⟨htb, hpos, hvb⟩
  refine ⟨by rw [htb]; exact hτ₀pos, by rw [htb]; exact hhit, by rw [htb]; exact hpos, ?_⟩
  rw [mem_incomingVelSet_iff, gravVbCover_apply, htb]
  exact hvb

/-- Existence and full characterization of the forward exit time whenever `x₃ > 0` or
`(x₃ = 0 ∧ v ∈ incomingVelSet)`. -/
theorem gravForwardExitTime_spec (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    0 < gravForwardExitTime hφ x v ∧
      gravCharPos hφ (gravForwardExitTime hφ x v) 0 x v 2 = 0 ∧
      (∀ τ ∈ Set.Ioo 0 (gravForwardExitTime hφ x v), 0 < gravCharPos hφ τ 0 x v 2) ∧
      gravVfCover hφ x v ∈ outgoingVelSet := by
  have hx0 : 0 ≤ x 2 := by rcases hxv with h | ⟨h, _⟩ <;> linarith
  have hsmall : ∃ δ > 0, 0 < gravCharPos hφ δ 0 x v 2 := by
    rcases hxv with hxpos | ⟨hxeq, hvin⟩
    · have hcont : Continuous (fun τ : ℝ ↦ gravCharPos hφ τ 0 x v 2) :=
        continuous_iff_continuousAt.mpr fun τ ↦
          (hasDerivAt_gravCharPos_third hφ 0 x v τ).continuousAt
      have h0 : 0 < (fun τ : ℝ ↦ gravCharPos hφ τ 0 x v 2) 0 := by simpa using hxpos
      have hev := hcont.continuousAt.eventually (Ioi_mem_nhds h0)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
      refine ⟨ε / 2, half_pos hε, hball ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · rw [mem_incomingVelSet_iff] at hvin
      have hgp : 0 < g + ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_nonneg]
      set δ : ℝ := v 2 / (g + ϱ₃)
      have hδ : 0 < δ := div_pos hvin hgp
      refine ⟨δ, hδ, ?_⟩
      have hlo := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 δ).1
      simp only [gravCharPos_self, gravCharVel_self, hxeq, zero_add, sub_zero] at hlo
      have hval : v 2 * δ - (g + ϱ₃) / 2 * δ ^ 2 = (v 2) ^ 2 / (2 * (g + ϱ₃)) := by
        dsimp only [δ]
        field_simp [ne_of_gt hgp]
        ring
      have hpos : 0 < (v 2) ^ 2 / (2 * (g + ϱ₃)) := div_pos (sq_pos_of_pos hvin) (by positivity)
      linarith
  rcases hsmall with ⟨δ, hδpos, hδval⟩
  rcases exists_large_neg_gravCharPos_third hφ x v 1 (Or.inl rfl) with ⟨M, hMpos, hMneg⟩
  simp only [one_mul] at hMneg
  have hδM : δ < M := by
    by_contra hle
    push Not at hle
    have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := 0) (b := δ) (r := M)
      hδpos ⟨hMpos.le, hle⟩
    simp only [gravCharPos_self] at hconc
    have h1 : 0 ≤ ((δ - M) / (δ - 0)) * x 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hx0
    have h2 : 0 ≤ ((M - 0) / (δ - 0)) * gravCharPos hφ δ 0 x v 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hδval.le
    have h3 : 0 ≤ ((g - ϱ₃) / 2) * (M - 0) * (δ - M) := by
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have ha : 0 ≤ M - 0 := by linarith
      have hb : 0 ≤ δ - M := by linarith
      positivity
    linarith
  have hcont : ContinuousOn (fun τ : ℝ ↦ gravCharPos hφ τ 0 x v 2) (Set.Icc δ M) :=
    fun τ _ ↦ (hasDerivAt_gravCharPos_third hφ 0 x v τ).continuousAt.continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (gravCharPos hφ M 0 x v 2) (gravCharPos hφ δ 0 x v 2) :=
    ⟨hMneg.le, hδval.le⟩
  rcases intermediate_value_Icc' hδM.le hcont h0mem with ⟨τ₀, hτ₀mem, hhit⟩
  have hτ₀pos : 0 < τ₀ := lt_of_lt_of_le hδpos hτ₀mem.1
  rcases gravForwardExitTime_eq_of_hit hφ hx0 hτ₀pos hhit with ⟨htf, hpos, hvf⟩
  refine ⟨by rw [htf]; exact hτ₀pos, by rw [htf]; exact hhit, by rw [htf]; exact hpos, ?_⟩
  rw [mem_outgoingVelSet_iff, gravVfCover_apply, htf]
  exact hvf

/-- Strict positivity of `gravBackwardExitTime` on the active domain. -/
theorem gravBackwardExitTime_pos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    0 < gravBackwardExitTime hφ x v :=
  (gravBackwardExitTime_spec hφ hxv).1

/-- The backward exit point lies on the boundary `{x₃ = 0}`. -/
theorem gravXbCover_third_eq_zero (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    gravXbCover hφ x v 2 = 0 :=
  (gravBackwardExitTime_spec hφ hxv).2.1

/-- Along `(0, t_b(x, v))`, the backward trajectory remains strictly inside `{x₃ > 0}`. -/
theorem gravCharPos_neg_pos_of_mem_Ioo (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (gravBackwardExitTime hφ x v)) :
    0 < gravCharPos hφ (-τ) 0 x v 2 :=
  (gravBackwardExitTime_spec hφ hxv).2.2.1 τ hτ

/-- The backward exit velocity lies in the incoming hemisphere `{v₃ > 0}`. -/
theorem gravVbCover_mem_incoming (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet)) :
    gravVbCover hφ x v ∈ incomingVelSet :=
  (gravBackwardExitTime_spec hφ hxv).2.2.2

/-- Strict positivity of `gravForwardExitTime` on the active domain. -/
theorem gravForwardExitTime_pos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    0 < gravForwardExitTime hφ x v :=
  (gravForwardExitTime_spec hφ hxv).1

/-- The forward exit point lies on the boundary `{x₃ = 0}`. -/
theorem gravXfCover_third_eq_zero (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    gravXfCover hφ x v 2 = 0 :=
  (gravForwardExitTime_spec hφ hxv).2.1

/-- Along `(0, t_f(x, v))`, the forward trajectory remains strictly inside `{x₃ > 0}`. -/
theorem gravCharPos_pos_of_mem_Ioo (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (gravForwardExitTime hφ x v)) :
    0 < gravCharPos hφ τ 0 x v 2 :=
  (gravForwardExitTime_spec hφ hxv).2.2.1 τ hτ

/-- The forward exit velocity lies in the outgoing hemisphere `{v₃ < 0}`. -/
theorem gravVfCover_mem_outgoing (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet)) :
    gravVfCover hφ x v ∈ outgoingVelSet :=
  (gravForwardExitTime_spec hφ hxv).2.2.2

/-- When `x₃ = 0` and `v₃ ≥ 0`, the backward exit time vanishes. -/
theorem gravBackwardExitTime_eq_zero_of_bdry_nonneg (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : 0 ≤ v 2) :
    gravBackwardExitTime hφ x v = 0 := by
  rw [gravBackwardExitTime_apply]
  have hS : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ (-τ) 0 x v 2} = {0} := by
    ext s
    constructor
    · rintro ⟨hs0, hs⟩
      by_contra hne
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
      have hpos := hs (s / 2) ⟨half_pos hspos, half_lt_self hspos⟩
      have hup := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 (-(s / 2))).2
      simp only [gravCharPos_self, gravCharVel_self, hx, zero_add, sub_zero] at hup
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have hlin : v 2 * (-(s / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hv (by linarith)
      have hquad : 0 < (g - ϱ₃) / 2 * (-(s / 2)) ^ 2 :=
        mul_pos hg (sq_pos_of_neg (by linarith))
      linarith
    · rintro rfl
      exact ⟨le_rfl, fun τ hτ ↦ absurd hτ.1 (not_lt.mpr (le_trans hτ.2.le le_rfl))⟩
  rw [hS, csSup_singleton]

/-- When `x₃ = 0` and `v₃ ≤ 0`, the forward exit time vanishes. -/
theorem gravForwardExitTime_eq_zero_of_bdry_nonpos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v 2 ≤ 0) :
    gravForwardExitTime hφ x v = 0 := by
  rw [gravForwardExitTime_apply]
  have hS : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < gravCharPos hφ τ 0 x v 2} = {0} := by
    ext s
    constructor
    · rintro ⟨hs0, hs⟩
      by_contra hne
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
      have hpos := hs (s / 2) ⟨half_pos hspos, half_lt_self hspos⟩
      have hup := (gravCharPos_third_quadratic_bounds hφ 0 x v 0 (s / 2)).2
      simp only [gravCharPos_self, gravCharVel_self, hx, zero_add, sub_zero] at hup
      have hg : 0 < (g - ϱ₃) / 2 := by linarith [hφ.g_pos, hφ.ϱ₃_le]
      have hlin : v 2 * (s / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hv (by linarith)
      have hquad : 0 < (g - ϱ₃) / 2 * (s / 2) ^ 2 :=
        mul_pos hg (sq_pos_of_pos (half_pos hspos))
      linarith
    · rintro rfl
      exact ⟨le_rfl, fun τ hτ ↦ absurd hτ.1 (not_lt.mpr (le_trans hτ.2.le le_rfl))⟩
  rw [hS, csSup_singleton]

/-- Exact forward-exit-time identity from the backward foot `(x_b, v_b)`:
for every `x₃ ≥ 0` and `v ∈ ℝ³`, `t_f(x_b(x, v), v_b(x, v)) = t_f(x, v) + t_b(x, v)`. -/
theorem gravForwardExitTime_gravXb_eq_add (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} (hx : 0 ≤ x 2) (v : Vel3) :
    gravForwardExitTime hφ (gravXbCover hφ x v) (gravVbCover hφ x v) =
      gravForwardExitTime hφ x v + gravBackwardExitTime hφ x v := by
  rcases eq_or_lt_of_le hx with hxeq | hxpos
  · rcases lt_trichotomy (v 2) 0 with hvneg | hvzero | hvpos
    · have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) :=
        Or.inr ⟨hxeq.symm, (mem_outgoingVelSet_iff v).mpr hvneg⟩
      have htb_pos := gravBackwardExitTime_pos hφ hxv
      have hxb0 := gravXbCover_third_eq_zero hφ hxv
      have htf0 := gravForwardExitTime_eq_zero_of_bdry_nonpos hφ hxeq.symm hvneg.le
      have hhit : gravCharPos hφ (gravBackwardExitTime hφ x v) 0
          (gravXbCover hφ x v) (gravVbCover hφ x v) 2 = 0 := by
        simp only [gravXbCover_apply, gravVbCover_apply]
        rw [gravCharPos_shift hφ (gravBackwardExitTime hφ x v) 0,
          show gravBackwardExitTime hφ x v - 0 = 0 - -gravBackwardExitTime hφ x v by ring,
          ← gravCharPos_shift hφ 0 (-gravBackwardExitTime hφ x v),
          gravCharPos_group, gravCharPos_self, ← hxeq]
      have hres := (gravForwardExitTime_eq_of_hit hφ hxb0.ge htb_pos hhit).1
      rw [hres, htf0, zero_add]
    · have htb0 := gravBackwardExitTime_eq_zero_of_bdry_nonneg hφ hxeq.symm hvzero.ge
      have htf0 := gravForwardExitTime_eq_zero_of_bdry_nonpos hφ hxeq.symm hvzero.le
      simp [gravXbCover_apply, gravVbCover_apply, htb0, htf0]
    · have htb0 := gravBackwardExitTime_eq_zero_of_bdry_nonneg hφ hxeq.symm hvpos.le
      simp [gravXbCover_apply, gravVbCover_apply, htb0]
  · have htb_pos : 0 < gravBackwardExitTime hφ x v :=
      gravBackwardExitTime_pos hφ (v := v) (Or.inl hxpos)
    have htf_pos : 0 < gravForwardExitTime hφ x v :=
      gravForwardExitTime_pos hφ (v := v) (Or.inl hxpos)
    have hxb0 : gravXbCover hφ x v 2 = 0 :=
      gravXbCover_third_eq_zero hφ (v := v) (Or.inl hxpos)
    have hxf0 : gravXfCover hφ x v 2 = 0 :=
      gravXfCover_third_eq_zero hφ (v := v) (Or.inl hxpos)
    have hhit : gravCharPos hφ (gravForwardExitTime hφ x v + gravBackwardExitTime hφ x v) 0
        (gravXbCover hφ x v) (gravVbCover hφ x v) 2 = 0 := by
      simp only [gravXbCover_apply, gravVbCover_apply]
      rw [gravCharPos_shift hφ _ 0,
        show gravForwardExitTime hφ x v + gravBackwardExitTime hφ x v - 0 =
          gravForwardExitTime hφ x v - -gravBackwardExitTime hφ x v by ring,
        ← gravCharPos_shift hφ (gravForwardExitTime hφ x v) (-gravBackwardExitTime hφ x v),
        gravCharPos_group]
      exact hxf0
    exact (gravForwardExitTime_eq_of_hit hφ hxb0.ge (add_pos htf_pos htb_pos) hhit).1

/-- Monotonicity of forward exit time under pullback to the backward foot `(x_b, v_b)`. -/
theorem gravForwardExitTime_le_gravForwardExitTime_gravXb (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} (hx : 0 ≤ x 2) (v : Vel3) :
    gravForwardExitTime hφ x v ≤
      gravForwardExitTime hφ (gravXbCover hφ x v) (gravVbCover hφ x v) := by
  rw [gravForwardExitTime_gravXb_eq_add hφ hx v]
  linarith [gravBackwardExitTime_nonneg hφ x v]

/-- Boundary-to-boundary duality: starting from an incoming boundary state `(x, v)` and stepping
forward to `(x_f, v_f)`, the backward exit time and state recover `t_f(x, v)` and `(x, v)`. -/
theorem gravBackwardExit_gravXf_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    gravBackwardExitTime hφ (gravXfCover hφ x v) (gravVfCover hφ x v) =
        gravForwardExitTime hφ x v ∧
      gravXbCover hφ (gravXfCover hφ x v) (gravVfCover hφ x v) = x ∧
      gravVbCover hφ (gravXfCover hφ x v) (gravVfCover hφ x v) = v := by
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet) := Or.inr ⟨hx, hv⟩
  have htf_pos := gravForwardExitTime_pos hφ hxv
  have hxf0 := gravXfCover_third_eq_zero hφ hxv
  have hhit : gravCharPos hφ (-gravForwardExitTime hφ x v) 0
      (gravXfCover hφ x v) (gravVfCover hφ x v) 2 = 0 := by
    simp only [gravXfCover_apply, gravVfCover_apply]
    rw [gravCharPos_shift hφ _ 0,
      show -gravForwardExitTime hφ x v - 0 = 0 - gravForwardExitTime hφ x v by ring,
      ← gravCharPos_shift hφ 0 (gravForwardExitTime hφ x v),
      gravCharPos_group, gravCharPos_self, hx]
  have htb : gravBackwardExitTime hφ (gravXfCover hφ x v) (gravVfCover hφ x v) =
      gravForwardExitTime hφ x v :=
    (gravBackwardExitTime_eq_of_hit hφ hxf0.ge htf_pos hhit).1
  refine ⟨htb, ?_, ?_⟩
  · rw [gravXbCover_apply, htb, gravXfCover_apply, gravVfCover_apply]
    rw [gravCharPos_shift hφ _ 0,
      show -gravForwardExitTime hφ x v - 0 = 0 - gravForwardExitTime hφ x v by ring,
      ← gravCharPos_shift hφ 0 (gravForwardExitTime hφ x v),
      gravCharPos_group, gravCharPos_self]
  · rw [gravVbCover_apply, htb, gravXfCover_apply, gravVfCover_apply]
    rw [gravCharVel_shift hφ _ 0,
      show -gravForwardExitTime hφ x v - 0 = 0 - gravForwardExitTime hφ x v by ring,
      ← gravCharVel_shift hφ 0 (gravForwardExitTime hφ x v),
      gravCharVel_group, gravCharVel_self]

/-- Boundary-to-boundary duality (dual): starting from an outgoing boundary state `(x, v)` and
stepping backward to `(x_b, v_b)`, the forward exit time and state recover `t_b(x, v)` and
`(x, v)`. -/
theorem gravForwardExit_gravXb_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    gravForwardExitTime hφ (gravXbCover hφ x v) (gravVbCover hφ x v) =
        gravBackwardExitTime hφ x v ∧
      gravXfCover hφ (gravXbCover hφ x v) (gravVbCover hφ x v) = x ∧
      gravVfCover hφ (gravXbCover hφ x v) (gravVbCover hφ x v) = v := by
  have htf0 : gravForwardExitTime hφ x v = 0 :=
    gravForwardExitTime_eq_zero_of_bdry_nonpos hφ hx ((mem_outgoingVelSet_iff v).mp hv).le
  have htf : gravForwardExitTime hφ (gravXbCover hφ x v) (gravVbCover hφ x v) =
      gravBackwardExitTime hφ x v := by
    rw [gravForwardExitTime_gravXb_eq_add hφ hx.ge v, htf0, zero_add]
  refine ⟨htf, ?_, ?_⟩
  · rw [gravXfCover_apply, htf, gravXbCover_apply, gravVbCover_apply]
    rw [gravCharPos_shift hφ _ 0,
      show gravBackwardExitTime hφ x v - 0 = 0 - -gravBackwardExitTime hφ x v by ring,
      ← gravCharPos_shift hφ 0 (-gravBackwardExitTime hφ x v),
      gravCharPos_group, gravCharPos_self]
  · rw [gravVfCover_apply, htf, gravXbCover_apply, gravVbCover_apply]
    rw [gravCharVel_shift hφ _ 0,
      show gravBackwardExitTime hφ x v - 0 = 0 - -gravBackwardExitTime hφ x v by ring,
      ← gravCharVel_shift hφ 0 (-gravBackwardExitTime hφ x v),
      gravCharVel_group, gravCharVel_self]

end ExitTimes

/-! ### 3. Speed Conservation, Apex Bounds, Velocity-Exit Equivalence, and Arch Bounds -/

section ApexAndArchBounds

/-- **Speed conservation (backward)**: for any outgoing boundary state `(x, v)` with `x₃ = 0`,
`‖v_b(x, v)‖ = ‖v‖`. -/
theorem norm_gravVb_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    ‖gravVbCover hφ x v‖ = ‖v‖ := by
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) := Or.inr ⟨hx, hv⟩
  have hxb0 := gravXbCover_third_eq_zero hφ hxv
  have hE := gravChar_energy_conserved hφ (-gravBackwardExitTime hφ x v) 0 x v
  have hpot_x : totalGravPotential g φ x = 0 := by
    rw [totalGravPotential_apply, hx, hφ.bdry_zero hx]; ring
  have hpot_xb : totalGravPotential g φ (gravXbCover hφ x v) = 0 := by
    rw [totalGravPotential_apply, hxb0, hφ.bdry_zero hxb0]; ring
  simp only [← gravXbCover_apply, ← gravVbCover_apply] at hE
  rw [hpot_x, hpot_xb, add_zero, add_zero] at hE
  have hsq : ‖gravVbCover hφ x v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (gravVbCover hφ x v), norm_nonneg v]

/-- **Speed conservation (forward)**: for any incoming boundary state `(x, v)` with `x₃ = 0`,
`‖v_f(x, v)‖ = ‖v‖`. -/
theorem norm_gravVf_eq (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    ‖gravVfCover hφ x v‖ = ‖v‖ := by
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet) := Or.inr ⟨hx, hv⟩
  have hxf0 := gravXfCover_third_eq_zero hφ hxv
  have hE := gravChar_energy_conserved hφ (gravForwardExitTime hφ x v) 0 x v
  have hpot_x : totalGravPotential g φ x = 0 := by
    rw [totalGravPotential_apply, hx, hφ.bdry_zero hx]; ring
  have hpot_xf : totalGravPotential g φ (gravXfCover hφ x v) = 0 := by
    rw [totalGravPotential_apply, hxf0, hφ.bdry_zero hxf0]; ring
  simp only [← gravXfCover_apply, ← gravVfCover_apply] at hE
  rw [hpot_x, hpot_xf, add_zero, add_zero] at hE
  have hsq : ‖gravVfCover hφ x v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (gravVfCover hφ x v), norm_nonneg v]

/-- **Unique apex time**: on `[t - t_b(x, v), t]` for an outgoing boundary state `(x, v)`, there
is a unique time `t_m` where `V₃(t_m) = 0`, and `X₃` attains its global maximum on `[t - t_b, t]`
at `t_m`. -/
theorem existsUnique_gravApexTime (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) (t : ℝ) :
    ∃! t_m ∈ Set.Icc (t - gravBackwardExitTime hφ x v) t,
      gravCharVel hφ t_m t x v 2 = 0 ∧
        ∀ s ∈ Set.Icc (t - gravBackwardExitTime hφ x v) t,
          gravCharPos hφ s t x v 2 ≤ gravCharPos hφ t_m t x v 2 := by
  set tb := gravBackwardExitTime hφ x v
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) := Or.inr ⟨hx, hv⟩
  have htb_pos : 0 < tb := gravBackwardExitTime_pos hφ hxv
  have hvb_pos : 0 < gravCharVel hφ (t - tb) t x v 2 := by
    rw [gravCharVel_shift, show t - tb - t = -tb by ring, ← gravVbCover_apply]
    exact (mem_incomingVelSet_iff _).mp (gravVbCover_mem_incoming hφ hxv)
  have hvt_neg : gravCharVel hφ t t x v 2 < 0 := by
    simpa [gravCharVel_self] using (mem_outgoingVelSet_iff v).mp hv
  have hcont : ContinuousOn (fun s ↦ gravCharVel hφ s t x v 2) (Set.Icc (t - tb) t) :=
    fun s _ ↦ (hasDerivAt_gravCharVel_third hφ t x v s).continuousAt.continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (gravCharVel hφ t t x v 2) (gravCharVel hφ (t - tb) t x v 2) :=
    ⟨hvt_neg.le, hvb_pos.le⟩
  rcases intermediate_value_Icc' (by linarith) hcont h0mem with ⟨t_m, htm_mem, htm_zero⟩
  refine ⟨t_m, ⟨htm_mem, htm_zero, ?_⟩, ?_⟩
  · intro s hs
    have hanti := strictAnti_gravCharVel_third hφ t x v
    rcases le_total s t_m with hle | hle
    · refine monotoneOn_of_deriv_nonneg (convex_Icc (t - tb) t_m)
        (fun r _ ↦ (hasDerivAt_gravCharPos_third hφ t x v r).continuousAt.continuousWithinAt)
        (fun r _ ↦
          (hasDerivAt_gravCharPos_third hφ t x v r).differentiableAt.differentiableWithinAt)
        ?_ ⟨hs.1, hle⟩ ⟨htm_mem.1, le_rfl⟩ hle
      intro r hr
      rw [(hasDerivAt_gravCharPos_third hφ t x v r).deriv]
      have := hanti.antitone (interior_subset hr).2
      linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Icc t_m t)
        (fun r _ ↦ (hasDerivAt_gravCharPos_third hφ t x v r).continuousAt.continuousWithinAt)
        (fun r _ ↦
          (hasDerivAt_gravCharPos_third hφ t x v r).differentiableAt.differentiableWithinAt)
        ?_ ⟨le_rfl, htm_mem.2⟩ ⟨hle, hs.2⟩ hle
      intro r hr
      rw [(hasDerivAt_gravCharPos_third hφ t x v r).deriv]
      have := hanti.antitone (interior_subset hr).1
      linarith
  · rintro s ⟨_, hs_zero, _⟩
    exact (strictAnti_gravCharVel_third hφ t x v).injective (hs_zero.trans htm_zero.symm)

/-- **Apex-time fraction bounds**: the unique apex time `t_m ∈ [t - t_b, t]` splits the flight
interval `[t - t_b, t]` into two legs each of length in `[t_b / 3, 2 t_b / 3]`. -/
theorem gravApexTime_bounds (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) {t t_m : ℝ}
    (htm_mem : t_m ∈ Set.Icc (t - gravBackwardExitTime hφ x v) t)
    (htm_zero : gravCharVel hφ t_m t x v 2 = 0) :
    gravBackwardExitTime hφ x v / 3 ≤ t - t_m ∧
      t - t_m ≤ 2 * gravBackwardExitTime hφ x v / 3 ∧
      gravBackwardExitTime hφ x v / 3 ≤ t_m - (t - gravBackwardExitTime hφ x v) ∧
      t_m - (t - gravBackwardExitTime hφ x v) ≤ 2 * gravBackwardExitTime hφ x v / 3 := by
  set tb := gravBackwardExitTime hφ x v
  set a := t_m - (t - tb)
  set b := t - t_m
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) := Or.inr ⟨hx, hv⟩
  have hxb0 : gravCharPos hφ (t - tb) t x v 2 = 0 := by
    rw [gravCharPos_shift, show t - tb - t = -tb by ring, ← gravXbCover_apply]
    exact gravXbCover_third_eq_zero hφ hxv
  have hxt0 : gravCharPos hφ t t x v 2 = 0 := by
    rw [gravCharPos_self, hx]
  have ha_nonneg : 0 ≤ a := sub_nonneg.mpr htm_mem.1
  have hb_nonneg : 0 ≤ b := sub_nonneg.mpr htm_mem.2
  have hab : a + b = tb := by dsimp only [a, b]; ring
  have hqa := gravCharPos_third_quadratic_bounds hφ t x v t_m (t - tb)
  have hqb := gravCharPos_third_quadratic_bounds hφ t x v t_m t
  rw [hxb0, htm_zero, zero_mul, add_zero, show t - tb - t_m = -a by dsimp only [a]; ring] at hqa
  rw [hxt0, htm_zero, zero_mul, add_zero, show t - t_m = b by rfl] at hqb
  have h1 : (g - ϱ₃) * a ^ 2 ≤ (g + ϱ₃) * b ^ 2 := by nlinarith [hqa.2, hqb.1]
  have h2 : (g - ϱ₃) * b ^ 2 ≤ (g + ϱ₃) * a ^ 2 := by nlinarith [hqb.2, hqa.1]
  have hgm : 0 < g - ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  have hratio : g + ϱ₃ ≤ 4 * (g - ϱ₃) := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  have ha2 : a ^ 2 ≤ 4 * b ^ 2 := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ 4 * a ^ 2 := by nlinarith [sq_nonneg a]
  have ha_le : a ≤ 2 * b := by nlinarith
  have hb_le : b ≤ 2 * a := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Sharp vertical velocity bounds in terms of backward exit time for outgoing boundary states. -/
theorem abs_vel_third_bounds_of_outgoing (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    (g - ϱ₃) * gravBackwardExitTime hφ x v / 3 ≤ |v 2| ∧
      |v 2| ≤ 2 * (g + ϱ₃) * gravBackwardExitTime hφ x v / 3 := by
  rcases existsUnique_gravApexTime hφ hx hv 0 with ⟨t_m, ⟨htm_mem, htm_zero, _⟩, _⟩
  have hb := gravApexTime_bounds hφ hx hv htm_mem htm_zero
  have hvel := gravCharVel_third_sub_bounds hφ 0 x v htm_mem.2
  rw [gravCharVel_self, htm_zero, sub_zero] at hvel
  have hvneg : v 2 < 0 := (mem_outgoingVelSet_iff v).mp hv
  rw [abs_of_neg hvneg]
  have hgm : 0 < g - ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  have hgp : 0 < g + ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_nonneg]
  constructor <;> nlinarith

/-- Sharp backward exit vertical velocity bounds for outgoing boundary states. -/
theorem gravVbCover_third_bounds_of_outgoing (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    (g - ϱ₃) * gravBackwardExitTime hφ x v / 3 ≤ gravVbCover hφ x v 2 ∧
      gravVbCover hφ x v 2 ≤ 2 * (g + ϱ₃) * gravBackwardExitTime hφ x v / 3 := by
  rcases existsUnique_gravApexTime hφ hx hv 0 with ⟨t_m, ⟨htm_mem, htm_zero, _⟩, _⟩
  have hb := gravApexTime_bounds hφ hx hv htm_mem htm_zero
  have hvel := gravCharVel_third_sub_bounds hφ 0 x v htm_mem.1
  rw [htm_zero, zero_sub, zero_sub, ← gravVbCover_apply] at hvel
  have hgm : 0 < g - ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_le]
  have hgp : 0 < g + ϱ₃ := by linarith [hφ.g_pos, hφ.ϱ₃_nonneg]
  constructor <;> nlinarith

/-- Simplified gravity-only vertical velocity bounds: `g t_b / 6 ≤ |v₃| ≤ 4 g t_b / 3`. -/
theorem abs_vel_third_bounds_half_of_outgoing (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    g * gravBackwardExitTime hφ x v / 6 ≤ |v 2| ∧
      |v 2| ≤ 4 * g * gravBackwardExitTime hφ x v / 3 := by
  have hb := abs_vel_third_bounds_of_outgoing hφ hx hv
  have htb := gravBackwardExitTime_nonneg hφ x v
  have hϱ := hφ.ϱ₃_le
  have hg := hφ.g_pos
  constructor <;> nlinarith

/-- Simplified gravity-only backward exit velocity bounds:
`g t_b / 6 ≤ (v_b)₃ ≤ 4 g t_b / 3`. -/
theorem gravVbCover_third_bounds_half_of_outgoing (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet) :
    g * gravBackwardExitTime hφ x v / 6 ≤ gravVbCover hφ x v 2 ∧
      gravVbCover hφ x v 2 ≤ 4 * g * gravBackwardExitTime hφ x v / 3 := by
  have hb := gravVbCover_third_bounds_of_outgoing hφ hx hv
  have htb := gravBackwardExitTime_nonneg hφ x v
  have hϱ := hφ.ϱ₃_le
  have hg := hφ.g_pos
  constructor <;> nlinarith

/-- Forward dual: sharp vertical velocity bounds for incoming boundary states. -/
theorem vel_third_bounds_of_incoming (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    (g - ϱ₃) * gravForwardExitTime hφ x v / 3 ≤ v 2 ∧
      v 2 ≤ 2 * (g + ϱ₃) * gravForwardExitTime hφ x v / 3 := by
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet) := Or.inr ⟨hx, hv⟩
  have hxf0 := gravXfCover_third_eq_zero hφ hxv
  have hvf_out := gravVfCover_mem_outgoing hφ hxv
  rcases gravBackwardExit_gravXf_eq hφ hx hv with ⟨htb, _, hvb⟩
  have hb := gravVbCover_third_bounds_of_outgoing hφ hxf0 hvf_out
  rwa [htb, hvb] at hb

/-- Forward dual: sharp exit vertical velocity bounds for incoming boundary states. -/
theorem abs_gravVfCover_third_bounds_of_incoming (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ incomingVelSet) :
    (g - ϱ₃) * gravForwardExitTime hφ x v / 3 ≤ |gravVfCover hφ x v 2| ∧
      |gravVfCover hφ x v 2| ≤ 2 * (g + ϱ₃) * gravForwardExitTime hφ x v / 3 := by
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ incomingVelSet) := Or.inr ⟨hx, hv⟩
  have hxf0 := gravXfCover_third_eq_zero hφ hxv
  have hvf_out := gravVfCover_mem_outgoing hφ hxv
  rcases gravBackwardExit_gravXf_eq hφ hx hv with ⟨htb, _, _⟩
  have hb := abs_vel_third_bounds_of_outgoing hφ hxf0 hvf_out
  rwa [htb] at hb

/-- Quadratic arch lower bound along a boundary-to-boundary backward trajectory:
`X₃(-τ) ≥ (g / 4) τ (t_b - τ)` for all `τ ∈ [0, t_b]`. -/
theorem gravCharPos_arch_quadratic_lower_bound (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (gravBackwardExitTime hφ x v)) :
    (g / 4) * τ * (gravBackwardExitTime hφ x v - τ) ≤ gravCharPos hφ (-τ) 0 x v 2 := by
  set tb := gravBackwardExitTime hφ x v
  have hxv : 0 < x 2 ∨ (x 2 = 0 ∧ v ∈ outgoingVelSet) := Or.inr ⟨hx, hv⟩
  have htb_pos : 0 < tb := gravBackwardExitTime_pos hφ hxv
  have hxb0 : gravCharPos hφ (-tb) 0 x v 2 = 0 := gravXbCover_third_eq_zero hφ hxv
  have hconc := gravCharPos_third_concave_chord hφ 0 x v (a := -tb) (b := 0) (r := -τ)
    (by linarith) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simp only [gravCharPos_self, hx, hxb0, mul_zero, zero_add, sub_neg_eq_add] at hconc
  have h1 : 0 ≤ τ := hτ.1
  have h2 : 0 ≤ tb - τ := sub_nonneg.mpr hτ.2
  have hϱ : g / 4 ≤ (g - ϱ₃) / 2 := by linarith [hφ.ϱ₃_le]
  have hprod : 0 ≤ τ * (tb - τ) := mul_nonneg h1 h2
  have hrew : ((g - ϱ₃) / 2) * (-τ + tb) * τ = ((g - ϱ₃) / 2) * (τ * (tb - τ)) := by ring
  nlinarith

/-- Linear-tent arch lower bound along a boundary-to-boundary backward trajectory:
`X₃(-τ) ≥ (g / 12) t_b min(τ, t_b - τ)` for all `τ ∈ [0, t_b]`. -/
theorem gravCharPos_arch_lower_bound (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    {x : Pos3} {v : Vel3} (hx : x 2 = 0) (hv : v ∈ outgoingVelSet)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (gravBackwardExitTime hφ x v)) :
    (g / 12) * gravBackwardExitTime hφ x v * min τ (gravBackwardExitTime hφ x v - τ) ≤
      gravCharPos hφ (-τ) 0 x v 2 := by
  set tb := gravBackwardExitTime hφ x v
  have hquad : (g / 4) * τ * (tb - τ) ≤ gravCharPos hφ (-τ) 0 x v 2 :=
    gravCharPos_arch_quadratic_lower_bound hφ hx hv hτ
  have hmin_nonneg : 0 ≤ min τ (tb - τ) := le_min hτ.1 (sub_nonneg.mpr hτ.2)
  have hmax_ge : tb / 2 ≤ max τ (tb - τ) := by
    rcases le_total τ (tb - τ) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hprod : min τ (tb - τ) * max τ (tb - τ) = τ * (tb - τ) := min_mul_max τ (tb - τ)
  have hg := hφ.g_pos
  have htb : 0 ≤ tb := le_trans hτ.1 hτ.2
  have hmul : min τ (tb - τ) * (tb / 2) ≤ τ * (tb - τ) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hmax_ge hmin_nonneg
  have hmul2 : (g / 4) * (min τ (tb - τ) * (tb / 2)) ≤ (g / 4) * (τ * (tb - τ)) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  have hprod_nonneg : 0 ≤ tb * min τ (tb - τ) := mul_nonneg htb hmin_nonneg
  nlinarith

end ApexAndArchBounds

end KineticTransport
