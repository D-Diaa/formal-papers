module

public import PaperLib.Analysis.PDE.SubgraphCalculus.GaussianMoments
public import PaperLib.Analysis.PDE.SubgraphCalculus.Reynolds

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-Dimensional Incompressible Kinematic Sloshing Witness

This module constructs an explicit non-degenerate three-dimensional time-varying free-surface
profile `sloshingEta` and divergence-free kinematic velocity field `sloshingVel` over the flat bed
`z = -1`, proving that all hypotheses of
`SubgraphCalculus.reynolds_transport_subgraphSet_incompressible` are jointly satisfied and
evaluating both sides of Reynolds transport to `(π / 8) * cos t`.

## Main declarations

* `SubgraphCalculus.sloshingEta`, `SubgraphCalculus.sloshingEta_def`,
  `SubgraphCalculus.sloshingEta_apply`: time-varying free-surface elevation
  `(1 / 2) * sin t * (1 - ‖xy‖²) * exp(-‖xy‖²)`.
* `SubgraphCalculus.sloshingVel`, `SubgraphCalculus.sloshingVel_def`: smooth divergence-free 3D
  velocity field satisfying the impermeable bed condition on `z = -1` and the nonlinear kinematic
  condition on `z = sloshingEta t xy`.
* `SubgraphCalculus.incompressibleSloshingReynoldsWitness`: full verification of all Reynolds
  transport hypotheses and explicit evaluation `(π / 8) * cos t`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Three-Dimensional Incompressible Kinematic Sloshing Witness -/

section SloshingWitness

/-- Time-varying incompressible sloshing free-surface profile
`η(t, xy) = (1 / 2) sin t (1 - ‖xy‖²) exp(-‖xy‖²)`. -/
def sloshingEta (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Real.sin t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)

theorem sloshingEta_def (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    sloshingEta t xy = (1 / 2 : ℝ) * Real.sin t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) := rfl

@[simp, grind =]
theorem sloshingEta_apply (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    sloshingEta t xy = (1 / 2 : ℝ) * Real.sin t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) := rfl

/-- Exact 3D incompressible kinematic sloshing velocity field over `z = -1`:
horizontal velocity `V(t, xy) = - (cos t exp(-‖xy‖²) / (4 (η(t, xy) + 1))) • xy` and vertical
component `-(z + 1) div V(t, ·)(xy)`. -/
def sloshingVel (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let xy := projPlanar p
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ (-(Real.cos t * Real.exp (-‖w‖ ^ 2)) / (4 * (sloshingEta t w + 1))) • w
  embedPlanarVertical (V xy) (-(p 2 + 1) * spatialDiv V xy)

theorem sloshingVel_def (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sloshingVel t p =
      let xy := projPlanar p
      let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun w ↦ (-(Real.cos t * Real.exp (-‖w‖ ^ 2)) / (4 * (sloshingEta t w + 1))) • w
      embedPlanarVertical (V xy) (-(p 2 + 1) * spatialDiv V xy) := rfl

private lemma abs_one_sub_sq_mul_exp_neg_le_one (u : ℝ) (hu : 0 ≤ u) :
    |(1 - u) * Real.exp (-u)| ≤ 1 := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_mul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h_le : (1 - u) * Real.exp (-u) ≤ 1 := by
    calc (1 - u) * Real.exp (-u) ≤ (1 + u) * Real.exp (-u) := by
          gcongr; linarith
      _ ≤ Real.exp u * Real.exp (-u) := by gcongr
      _ = 1 := hexp_mul
  have h_ge : -1 ≤ (1 - u) * Real.exp (-u) := by
    have h2 : u - 1 ≤ Real.exp u := by linarith
    have h3 : (u - 1) * Real.exp (-u) ≤ 1 := by
      calc (u - 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right h2 hexp_pos.le
        _ = 1 := hexp_mul
    linarith
  exact abs_le.mpr ⟨h_ge, h_le⟩

private lemma sloshingEta_bounds (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    -(1 / 2 : ℝ) ≤ sloshingEta t xy ∧ sloshingEta t xy ≤ (1 / 2 : ℝ) := by
  have h1 : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have h2 : |(1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)| ≤ 1 :=
    abs_one_sub_sq_mul_exp_neg_le_one (‖xy‖ ^ 2) (sq_nonneg _)
  have habs : |sloshingEta t xy| ≤ 1 / 2 := by
    rw [sloshingEta_apply, mul_assoc (1 / 2 * Real.sin t)]
    calc |(1 / 2 : ℝ) * Real.sin t * ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))|
        = (1 / 2 : ℝ) * |Real.sin t| * |(1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 * 1 := by gcongr
      _ = 1 / 2 := by norm_num
  exact abs_le.mp habs

private lemma contDiff_exp_neg_norm_sq_planar :
    ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) := by
  simpa only [neg_one_mul] using contDiff_exp_neg_norm_sq (d := 2) 1

private lemma contDiff_sloshingEta (t : ℝ) : ContDiff ℝ ⊤ (sloshingEta t) := by
  have hfn : sloshingEta t = fun w : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 2 : ℝ) * Real.sin t * (1 - ⟪w, w⟫_ℝ)) * Real.exp (-‖w‖ ^ 2) := by
    funext w; rw [real_inner_self_eq_norm_sq, sloshingEta_apply]
  rw [hfn]
  have hid : ContDiff ℝ ⊤ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := contDiff_id
  exact (contDiff_const.mul (contDiff_const.sub (ContDiff.inner (𝕜 := ℝ) hid hid))).mul
    contDiff_exp_neg_norm_sq_planar

private lemma contDiff_sloshingHoriz (t : ℝ) :
    ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (-(Real.cos t * Real.exp (-‖w‖ ^ 2)) / (4 * (sloshingEta t w + 1))) • w) := by
  have hnum : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      -(Real.cos t * Real.exp (-‖w‖ ^ 2))) :=
    (contDiff_const.mul contDiff_exp_neg_norm_sq_planar).neg
  have hden : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * (sloshingEta t w + 1)) :=
    contDiff_const.mul ((contDiff_sloshingEta t).add contDiff_const)
  have hne : ∀ w : EuclideanSpace ℝ (Fin 2), 4 * (sloshingEta t w + 1) ≠ 0 := fun w ↦ by
    linarith [(sloshingEta_bounds t w).1]
  exact (hnum.div hden hne).smul contDiff_id

private lemma sloshing_W_div (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ (-(1 / 4 : ℝ) * Real.cos t * Real.exp (-‖w‖ ^ 2)) • w
    spatialDiv W xy = -(1 / 2 : ℝ) * Real.cos t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) := by
  intro W
  have hW_coord : ∀ i : Fin 2, (fun w ↦ W w i) =
      fun w ↦ (-(1 / 4 : ℝ) * Real.cos t) * (w i * Real.exp (-‖w‖ ^ 2)) := fun i ↦ by
    funext w; simp [W, PiLp.smul_apply]; ring
  have h_pd : ∀ i : Fin 2, partialDeriv i (fun w ↦ W w i) xy =
      (-(1 / 4 : ℝ) * Real.cos t) * ((1 - 2 * xy i ^ 2) * Real.exp (-‖xy‖ ^ 2)) := fun i ↦ by
    rw [hW_coord i]
    have hi : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) xy :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hexp : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) :=
      contDiff_exp_neg_norm_sq_planar.differentiable (by simp)
    have hi_pd : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) xy = 1 := by
      change partialDeriv i (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) w) xy = 1
      rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) i)]
      fin_cases i <;> simp [EuclideanSpace.single]
    have hsm : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (-(1 / 4 : ℝ) * Real.cos t) * (w i * Real.exp (-‖w‖ ^ 2))) =
        fun w ↦ (-(1 / 4 : ℝ) * Real.cos t) • (w i * Real.exp (-‖w‖ ^ 2)) := rfl
    rw [hsm, partialDeriv_const_smul (f := fun w ↦ w i * Real.exp (-‖w‖ ^ 2)) i
        (-(1 / 4 : ℝ) * Real.cos t) (hi.mul (hexp xy)),
      partialDeriv_fun_mul (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ w i)
        (g := fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) i hi (hexp xy),
      hi_pd]
    have hpd_exp := partialDeriv_exp_neg_norm_sq_planar 1 i xy
    simp only [neg_one_mul] at hpd_exp
    rw [hpd_exp, smul_eq_mul]
    ring
  rw [spatialDiv_apply, Fin.sum_univ_two, h_pd 0, h_pd 1]
  have hnorm : xy 0 ^ 2 + xy 1 ^ 2 = ‖xy‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  calc (-(1 / 4 : ℝ) * Real.cos t) * ((1 - 2 * xy 0 ^ 2) * Real.exp (-‖xy‖ ^ 2)) +
        (-(1 / 4 : ℝ) * Real.cos t) * ((1 - 2 * xy 1 ^ 2) * Real.exp (-‖xy‖ ^ 2))
      = -(1 / 2 : ℝ) * Real.cos t * (1 - (xy 0 ^ 2 + xy 1 ^ 2)) * Real.exp (-‖xy‖ ^ 2) := by
          ring
    _ = -(1 / 2 : ℝ) * Real.cos t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) := by rw [hnorm]

private lemma sloshingEta_partialDeriv_eq (t : ℝ) (i : Fin 2)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (sloshingEta t) xy =
      (Real.sin t * (‖xy‖ ^ 2 - 2) * xy i) * Real.exp (-‖xy‖ ^ 2) := by
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hexp : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) :=
    contDiff_exp_neg_norm_sq_planar.differentiable (by simp)
  have hpoly_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖w‖ ^ 2) =
      fun w ↦ 1 - (w 0 ^ 2 + w 1 ^ 2) := by
    funext w; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hpoly_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖w‖ ^ 2) xy := by
    rw [hpoly_eq]
    exact (differentiableAt_const 1).sub ((h0.pow 2).add (h1.pow 2))
  have h0_pd : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy =
      if (0 : Fin 2) = i then 1 else 0 := by
    change partialDeriv i (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w) xy = _
    rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) 0)]
    fin_cases i <;> simp [EuclideanSpace.single]
  have h1_pd : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) xy =
      if (1 : Fin 2) = i then 1 else 0 := by
    change partialDeriv i (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w) xy = _
    rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) 1)]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hpoly_pd : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖w‖ ^ 2) xy =
      -2 * xy i := by
    rw [hpoly_eq,
      partialDeriv_sub (f := fun _ ↦ (1 : ℝ)) (g := fun w ↦ w 0 ^ 2 + w 1 ^ 2) i
        (differentiableAt_const 1) ((h0.pow 2).add (h1.pow 2)),
      partialDeriv_const, zero_sub,
      partialDeriv_add (f := fun w ↦ w 0 ^ 2) (g := fun w ↦ w 1 ^ 2) i (h0.pow 2) (h1.pow 2)]
    have hp0 : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2) xy =
        2 * xy 0 * partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy := by
      have hsq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2) = fun w ↦ w 0 * w 0 := by
        funext w; ring
      rw [hsq, partialDeriv_fun_mul (f := fun w ↦ w 0) (g := fun w ↦ w 0) i h0 h0]
      ring
    have hp1 : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2) xy =
        2 * xy 1 * partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) xy := by
      have hsq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2) = fun w ↦ w 1 * w 1 := by
        funext w; ring
      rw [hsq, partialDeriv_fun_mul (f := fun w ↦ w 1) (g := fun w ↦ w 1) i h1 h1]
      ring
    rw [hp0, hp1, h0_pd, h1_pd]
    fin_cases i <;> simp
  have hfn : sloshingEta t = fun w : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 2 : ℝ) * Real.sin t) • ((1 - ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2)) := by
    funext w; simp [sloshingEta_apply, smul_eq_mul, mul_assoc]
  rw [hfn, partialDeriv_const_smul (f := fun w ↦ (1 - ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2)) i _
      (hpoly_diff.mul (hexp xy)),
    partialDeriv_fun_mul (f := fun w ↦ 1 - ‖w‖ ^ 2) (g := fun w ↦ Real.exp (-‖w‖ ^ 2)) i
      hpoly_diff (hexp xy),
    hpoly_pd]
  have hpd_exp := partialDeriv_exp_neg_norm_sq_planar 1 i xy
  simp only [neg_one_mul] at hpd_exp
  rw [hpd_exp, smul_eq_mul]
  ring

private lemma four_exp_bound (xy : EuclideanSpace ℝ (Fin 2)) :
    (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2) ≤ 4 := by
  have h2e : (1 + ‖xy‖ ^ 2) ^ 2 ≤ 4 * Real.exp (‖xy‖ ^ 2) := by
    have he : 1 + ‖xy‖ ^ 2 / 2 ≤ Real.exp (‖xy‖ ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (‖xy‖ ^ 2 / 2)]
    calc (1 + ‖xy‖ ^ 2) ^ 2 = 4 * (1 / 2 + ‖xy‖ ^ 2 / 2) ^ 2 := by ring
      _ ≤ 4 * (1 + ‖xy‖ ^ 2 / 2) ^ 2 := by gcongr; linarith
      _ ≤ 4 * (Real.exp (‖xy‖ ^ 2 / 2)) ^ 2 := by gcongr
      _ = 4 * Real.exp (‖xy‖ ^ 2) := by rw [sq, ← Real.exp_add]; congr 2; ring
  have hexp_mul : Real.exp (‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2)
      ≤ (4 * Real.exp (‖xy‖ ^ 2)) * Real.exp (-‖xy‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = 4 := by linarith

private def sloshingV (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(Real.cos t * Real.exp (-‖w‖ ^ 2)) / (4 * (sloshingEta t w + 1))) • w

private def sloshingCoeff (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(Real.cos t * Real.exp (-‖w‖ ^ 2)) / (4 * (sloshingEta t w + 1))

private def sloshingW (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 4 : ℝ) * Real.cos t * Real.exp (-‖w‖ ^ 2)) • w

private lemma sloshingVel_horiz (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    sloshingVel t p i.castSucc = sloshingV t (projPlanar p) i := by
  fin_cases i <;> simp [sloshingVel_def, sloshingV]

private lemma sloshingVel_vert (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sloshingVel t p 2 = -(p 2 + 1) * spatialDiv (sloshingV t) (projPlanar p) := by
  simp [sloshingVel_def, sloshingV, spatialDiv_apply]

private lemma sloshingV_coord (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sloshingV t w i = sloshingCoeff t w * w i := by
  simp [sloshingV, sloshingCoeff, PiLp.smul_apply, smul_eq_mul]

private lemma sloshing_eta_ge_half (τ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) ≤ sloshingEta τ xy + 1 := by
  linarith [(sloshingEta_bounds τ xy).1]

private lemma sloshing_eta_le_half (τ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    sloshingEta τ xy ≤ (1 / 2 : ℝ) :=
  (sloshingEta_bounds τ xy).2

private lemma sloshing_eta_ge (τ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ sloshingEta τ xy := by
  linarith [sloshing_eta_ge_half τ xy]

private lemma contDiff_sloshingV (t : ℝ) : ContDiff ℝ ⊤ (sloshingV t) :=
  contDiff_sloshingHoriz t

private lemma contDiff_spatialDiv_sloshingV (t : ℝ) :
    ContDiff ℝ ⊤ (spatialDiv (sloshingV t)) := by
  have hsum : spatialDiv (sloshingV t) =
      fun w ↦ partialDeriv 0 (fun z ↦ sloshingV t z 0) w +
        partialDeriv 1 (fun z ↦ sloshingV t z 1) w := by
    funext w; rw [spatialDiv_apply, Fin.sum_univ_two]
  rw [hsum]
  have h0 : ContDiff ℝ ⊤ (fun z ↦ sloshingV t z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_sloshingV t)
  have h1 : ContDiff ℝ ⊤ (fun z ↦ sloshingV t z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_sloshingV t)
  exact (ContDiff.partialDeriv h0 (by simp) 0).add (ContDiff.partialDeriv h1 (by simp) 1)

private lemma sloshing_contDiff_vel (t : ℝ) : ContDiff ℝ ⊤ (sloshingVel t) := by
  have hEq : sloshingVel t = fun p : EuclideanSpace ℝ (Fin 3) ↦
      embedPlanarVertical (sloshingV t (projPlanar p))
        (-(p 2 + 1) * spatialDiv (sloshingV t) (projPlanar p)) := rfl
  rw [hEq]
  have hproj2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ sloshingV t (projPlanar p)) :=
    (contDiff_sloshingV t).comp projPlanar.contDiff
  have h2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      -(p 2 + 1) * spatialDiv (sloshingV t) (projPlanar p)) :=
    (hproj2.add contDiff_const).neg.mul ((contDiff_spatialDiv_sloshingV t).comp projPlanar.contDiff)
  exact contDiff_embedPlanarVertical.comp (h1.prodMk h2)

private lemma partialDeriv_comp_projPlanar {g : EuclideanSpace ℝ (Fin 2) → ℝ} (i : Fin 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (projPlanar p)) :
    partialDeriv i.castSucc (fun q : EuclideanSpace ℝ (Fin 3) ↦ g (projPlanar q)) p =
      partialDeriv i g (projPlanar p) := by
  have hfd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ g (projPlanar q))
      ((fderiv ℝ g (projPlanar p)).comp projPlanar) p :=
    hg.hasFDerivAt.comp p projPlanar.hasFDerivAt
  have hsingle : projPlanar (EuclideanSpace.single i.castSucc (1 : ℝ)) =
      EuclideanSpace.single i (1 : ℝ) := by
    ext k; fin_cases i <;> fin_cases k <;> simp [EuclideanSpace.single]
  rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply, hsingle,
    ← partialDeriv_apply]

private lemma sloshing_partialDeriv_horiz (t : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i.castSucc (fun q ↦ sloshingVel t q i.castSucc) p =
      partialDeriv i (fun w ↦ sloshingV t w i) (projPlanar p) := by
  have hVi_diff : DifferentiableAt ℝ (fun w ↦ sloshingV t w i) (projPlanar p) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_sloshingV t)).differentiable
      (by simp) _
  have hfn : (fun q ↦ sloshingVel t q i.castSucc) = fun q ↦ sloshingV t (projPlanar q) i :=
    funext fun q ↦ sloshingVel_horiz t q i
  rw [hfn]
  exact partialDeriv_comp_projPlanar i hVi_diff

private lemma sloshing_partialDeriv_vert (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 2 (fun q ↦ sloshingVel t q 2) p =
      -spatialDiv (sloshingV t) (projPlanar p) := by
  have hderiv : HasDerivAt (fun z : ℝ ↦ -(z + 1) * spatialDiv (sloshingV t) (projPlanar p))
      (-spatialDiv (sloshingV t) (projPlanar p)) (p 2) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(z + 1)) (-1) (p 2) :=
      ((hasDerivAt_id' (p 2)).add_const (1 : ℝ)).neg
    simpa using hlin.mul_const (spatialDiv (sloshingV t) (projPlanar p))
  have hp_cd : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ sloshingVel t q 2) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (sloshing_contDiff_vel t)).differentiable (by simp) p
  have heq_fn : (fun z : ℝ ↦ sloshingVel t (embedPlanarVertical (projPlanar p) z) 2) =
      fun z : ℝ ↦ -(z + 1) * spatialDiv (sloshingV t) (projPlanar p) := by
    funext z; simp [sloshingVel_vert]
  have hd1 : HasDerivAt (fun z : ℝ ↦ sloshingVel t (embedPlanarVertical (projPlanar p) z) 2)
      (partialDeriv 2 (fun q ↦ sloshingVel t q 2) p) (p 2) := by
    have hp_at : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ sloshingVel t q 2)
        (embedPlanarVertical (projPlanar p) (p 2)) := by
      simpa only [embedPlanarVertical_projPlanar] using hp_cd
    have hcomp := hp_at.hasFDerivAt.comp_hasDerivAt (p 2)
      (hasDerivAt_embedPlanarVertical_vertical (projPlanar p) (p 2))
    simpa only [partialDeriv_apply, Function.comp_def, embedPlanarVertical_projPlanar] using hcomp
  rw [heq_fn] at hd1
  exact hd1.unique hderiv

private lemma sloshing_div_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (sloshingVel t) p = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have hp0 : partialDeriv (0 : Fin 3) (fun q ↦ sloshingVel t q 0) p =
      partialDeriv 0 (fun w ↦ sloshingV t w 0) (projPlanar p) :=
    sloshing_partialDeriv_horiz t 0 p
  have hp1 : partialDeriv (1 : Fin 3) (fun q ↦ sloshingVel t q 1) p =
      partialDeriv 1 (fun w ↦ sloshingV t w 1) (projPlanar p) :=
    sloshing_partialDeriv_horiz t 1 p
  rw [hp0, hp1, sloshing_partialDeriv_vert t p, spatialDiv_apply, Fin.sum_univ_two]
  ring

private lemma sloshing_kinematic (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun τ ↦ sloshingEta τ xy) t =
      surfaceFluxIntegrand (sloshingVel t) (sloshingEta t) xy := by
  have hW_eq : ∀ w, sloshingW t w = (sloshingEta t w + 1) • sloshingV t w := fun w ↦ by
    have hne : sloshingEta t w + 1 ≠ 0 := by linarith [sloshing_eta_ge_half t w]
    ext i
    simp only [sloshingW, sloshingV, PiLp.smul_apply, smul_eq_mul]
    field_simp [hne]
  have hderiv_η : HasDerivAt (fun τ ↦ sloshingEta τ xy)
      ((1 / 2 : ℝ) * Real.cos t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) t := by
    have hsin := (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    simpa [sloshingEta_apply, mul_assoc] using
      hsin.mul_const ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))
  rw [hderiv_η.deriv, surfaceFluxIntegrand_eq]
  have hs0 : sloshingVel t (embedPlanarVertical xy (sloshingEta t xy)) 0 = sloshingV t xy 0 := by
    simpa using sloshingVel_horiz t (embedPlanarVertical xy (sloshingEta t xy)) 0
  have hs1 : sloshingVel t (embedPlanarVertical xy (sloshingEta t xy)) 1 = sloshingV t xy 1 := by
    simpa using sloshingVel_horiz t (embedPlanarVertical xy (sloshingEta t xy)) 1
  have hs2 : sloshingVel t (embedPlanarVertical xy (sloshingEta t xy)) 2 =
      -(sloshingEta t xy + 1) * spatialDiv (sloshingV t) xy := by
    simp [sloshingVel_vert]
  have hdiv_W : spatialDiv (sloshingW t) xy =
      (sloshingEta t xy + 1) * spatialDiv (sloshingV t) xy +
        ⟪sloshingV t xy, spatialGrad (sloshingEta t) xy⟫_ℝ := by
    have hW_fun : sloshingW t = fun w ↦ (sloshingEta t w + 1) • sloshingV t w := funext hW_eq
    have hcd1 : DifferentiableAt ℝ (fun w ↦ sloshingEta t w + 1) xy :=
      ((contDiff_sloshingEta t).add contDiff_const).differentiable (by simp) xy
    have hcd2 : DifferentiableAt ℝ (sloshingV t) xy :=
      (contDiff_sloshingV t).differentiable (by simp) xy
    have hgrad_add : spatialGrad (fun w ↦ sloshingEta t w + 1) xy =
        spatialGrad (sloshingEta t) xy := by
      ext k
      simp only [spatialGrad_apply]
      exact partialDeriv_add k ((contDiff_sloshingEta t).differentiable (by simp) xy)
        (differentiableAt_const 1) |>.trans (by simp)
    rw [hW_fun, spatialDiv_smul hcd1 hcd2, hgrad_add, real_inner_comm]
    ring
  have hflux_W : -(sloshingEta t xy + 1) * spatialDiv (sloshingV t) xy -
      sloshingV t xy 0 * partialDeriv 0 (sloshingEta t) xy -
      sloshingV t xy 1 * partialDeriv 1 (sloshingEta t) xy = -spatialDiv (sloshingW t) xy := by
    rw [hdiv_W, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, spatialGrad_apply]
    ring
  rw [hs0, hs1, hs2, hflux_W]
  have hWdiv := sloshing_W_div t xy
  change spatialDiv (sloshingW t) xy = _ at hWdiv
  rw [hWdiv]
  ring

private lemma sloshing_hf_int_all (τ : ℝ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2))
      (subgraphSet 1 (sloshingEta τ)) volume := by
  have hexp_int1 : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖xy‖ ^ 2))
      volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_norm_sq one_pos
  have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2)) :=
    (contDiff_exp_neg_norm_sq_planar.comp projPlanar.contDiff).continuous.measurable
  refine integrableOn_subgraphSet_of_planar_nonneg_bound
    (contDiff_sloshingEta τ).continuous.measurable (sloshing_eta_le_half τ) hm3
    hexp_int1 (fun xy ↦ (Real.exp_pos _).le) fun xy z _ ↦ ?_
  simp

private lemma sloshing_col_val (τ : ℝ) :
    (∫ p in subgraphSet 1 (sloshingEta τ), Real.exp (-‖projPlanar p‖ ^ 2)) =
      Real.pi + (Real.pi / 8) * Real.sin τ := by
  have hexp_int1 : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖xy‖ ^ 2))
      volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_norm_sq one_pos
  rw [setIntegral_subgraphSet_eq_integral_planar_interval
    (contDiff_sloshingEta τ).continuous.measurable (sloshing_eta_ge τ) (sloshing_hf_int_all τ)]
  have hinner : ∀ xy : EuclideanSpace ℝ (Fin 2),
      (∫ z in (-1 : ℝ)..(sloshingEta τ xy),
          Real.exp (-‖projPlanar (embedPlanarVertical xy z)‖ ^ 2)) =
        Real.exp (-‖xy‖ ^ 2) +
          ((1 / 2 : ℝ) * Real.sin τ) * (Real.exp (-2 * ‖xy‖ ^ 2) -
            ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := fun xy ↦ by
    have hfn : (fun z : ℝ ↦ Real.exp (-‖projPlanar (embedPlanarVertical xy z)‖ ^ 2)) =
        fun _ ↦ Real.exp (-‖xy‖ ^ 2) := funext fun z ↦ by simp
    rw [hfn, intervalIntegral.integral_const, smul_eq_mul, sloshingEta_apply]
    have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((1 / 2 : ℝ) * Real.sin τ * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) - (-1 : ℝ)) *
          Real.exp (-‖xy‖ ^ 2)
        = Real.exp (-‖xy‖ ^ 2) +
            ((1 / 2 : ℝ) * Real.sin τ) * ((1 - ‖xy‖ ^ 2) *
              (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))) := by ring
      _ = Real.exp (-‖xy‖ ^ 2) +
            ((1 / 2 : ℝ) * Real.sin τ) * (Real.exp (-2 * ‖xy‖ ^ 2) -
              ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by rw [hexp2]; ring
  simp_rw [hinner]
  have h2 : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 2 : ℝ) * Real.sin τ) * (Real.exp (-2 * ‖xy‖ ^ 2) -
        ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2))) volume :=
    ((integrable_exp_neg_mul_norm_sq two_pos).sub
      (integrable_norm_sq_exp_neg_mul_norm_sq two_pos)).const_mul _
  rw [integral_add hexp_int1 h2, integral_const_mul,
    integral_sub (integrable_exp_neg_mul_norm_sq two_pos)
      (integrable_norm_sq_exp_neg_mul_norm_sq two_pos),
    gaussian_planar_moment_values.2.2.2.1, gaussian_planar_moment_values.1,
    gaussian_planar_moment_values.2.2.1]
  ring

private lemma sloshing_hFu_int (t : ℝ) (i : Fin 2) :
    IntegrableOn (fun p ↦ Real.exp (-‖projPlanar p‖ ^ 2) * sloshingVel t p i.castSucc)
      (subgraphSet 1 (sloshingEta t)) volume := by
  have hf_top : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖projPlanar p‖ ^ 2)) :=
    contDiff_exp_neg_norm_sq_planar.comp projPlanar.contDiff
  have hEq : (fun p ↦ Real.exp (-‖projPlanar p‖ ^ 2) * sloshingVel t p i.castSucc) =
      fun p ↦ sloshingCoeff t (projPlanar p) * p i.castSucc *
        Real.exp (-‖projPlanar p‖ ^ 2) := by
    funext p
    rw [sloshingVel_horiz, sloshingV_coord, projPlanar_apply]
    ring
  rw [hEq]
  have hmeas3 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      sloshingCoeff t (projPlanar p) * p i.castSucc * Real.exp (-‖projPlanar p‖ ^ 2)) := by
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        -(Real.cos t * Real.exp (-‖projPlanar p‖ ^ 2))) :=
      (continuous_const.mul hf_top.continuous).neg
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        4 * (sloshingEta t (projPlanar p) + 1)) :=
      continuous_const.mul
        (((contDiff_sloshingEta t).continuous.comp projPlanar.continuous).add continuous_const)
    exact (((hc1.div hc2 fun p ↦ by linarith [sloshing_eta_ge_half t (projPlanar p)]).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous).mul hf_top.continuous).measurable
  have hm2 : AEStronglyMeasurable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2)) volume :=
    ((continuous_const.add (continuous_norm.pow 2)).mul
      (contDiff_exp_neg_norm_sq (d := 2) 2).continuous).aestronglyMeasurable
  refine integrableOn_subgraphSet_of_planar_nonneg_bound
    (contDiff_sloshingEta t).continuous.measurable (sloshing_eta_le_half t) hmeas3
    (integrable_poly_exp_planar hm2 (C := 1) two_pos fun xy ↦ ?_)
    (fun xy ↦ mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le) fun xy z _ ↦ ?_
  · rw [abs_of_nonneg (mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le), one_mul]
  · have hi : |xy i| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
    have hcoord : (embedPlanarVertical xy z) i.castSucc = xy i := by fin_cases i <;> simp
    have hden : 2 ≤ 4 * (sloshingEta t xy + 1) := by linarith [sloshing_eta_ge_half t xy]
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hxy : ‖xy‖ / 2 ≤ 1 + ‖xy‖ ^ 2 := by nlinarith [norm_nonneg xy]
    rw [hcoord, projPlanar_embedPlanarVertical, sloshingCoeff, abs_mul, abs_mul, abs_div, abs_neg,
      abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by linarith : 0 < 4 * (sloshingEta t xy + 1))]
    calc |Real.cos t| * Real.exp (-‖xy‖ ^ 2) / (4 * (sloshingEta t xy + 1)) * |xy i| *
          Real.exp (-‖xy‖ ^ 2)
        ≤ 1 * Real.exp (-‖xy‖ ^ 2) / 2 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by gcongr
      _ = (‖xy‖ / 2) * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
      _ ≤ (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [hexp2]; gcongr

private lemma contDiff_sloshingCoeff (t : ℝ) : ContDiff ℝ ⊤ (sloshingCoeff t) := by
  have hnum : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      -(Real.cos t * Real.exp (-‖w‖ ^ 2))) :=
    (contDiff_const.mul contDiff_exp_neg_norm_sq_planar).neg
  have hden : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * (sloshingEta t w + 1)) :=
    contDiff_const.mul ((contDiff_sloshingEta t).add contDiff_const)
  exact hnum.div hden fun w ↦ by linarith [sloshing_eta_ge_half t w]

private lemma sloshingCoeff_abs (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    |sloshingCoeff t xy| ≤ (1 / 2 : ℝ) * Real.exp (-‖xy‖ ^ 2) := by
  rw [sloshingCoeff, abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by linarith [sloshing_eta_ge_half t xy] : 0 < 4 * (sloshingEta t xy + 1))]
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hden : 2 ≤ 4 * (sloshingEta t xy + 1) := by linarith [sloshing_eta_ge_half t xy]
  calc |Real.cos t| * Real.exp (-‖xy‖ ^ 2) / (4 * (sloshingEta t xy + 1))
      ≤ 1 * Real.exp (-‖xy‖ ^ 2) / 2 := by gcongr
    _ = (1 / 2 : ℝ) * Real.exp (-‖xy‖ ^ 2) := by ring

private lemma sloshingCoeff_partialDeriv_bound (t : ℝ) (i : Fin 2)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    |partialDeriv i (sloshingCoeff t) xy| ≤
      6 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2) := by
  let num : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ -(Real.cos t * Real.exp (-‖w‖ ^ 2))
  let den : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ 4 * (sloshingEta t w + 1)
  have hnum_d : DifferentiableAt ℝ num xy :=
    ((contDiff_const.mul contDiff_exp_neg_norm_sq_planar).neg).differentiable (by simp) xy
  have hden_d : DifferentiableAt ℝ den xy :=
    (contDiff_const.mul ((contDiff_sloshingEta t).add contDiff_const)).differentiable (by simp) xy
  have hden_ge : 2 ≤ den xy := by
    change 2 ≤ 4 * (sloshingEta t xy + 1)
    linarith [sloshing_eta_ge_half t xy]
  have hnum_pd : partialDeriv i num xy =
      2 * Real.cos t * xy i * Real.exp (-‖xy‖ ^ 2) := by
    have hfn : num = fun w ↦ (-Real.cos t) • Real.exp (-‖w‖ ^ 2) := by
      funext w; simp [num, smul_eq_mul]
    rw [hfn, partialDeriv_const_smul (f := fun w ↦ Real.exp (-‖w‖ ^ 2)) i (-Real.cos t)
      (contDiff_exp_neg_norm_sq_planar.differentiable (by simp) xy)]
    have hpd := partialDeriv_exp_neg_norm_sq_planar 1 i xy
    simp only [neg_one_mul] at hpd
    rw [hpd, smul_eq_mul]; ring
  have hden_pd : partialDeriv i den xy =
      4 * (Real.sin t * (‖xy‖ ^ 2 - 2) * xy i) * Real.exp (-‖xy‖ ^ 2) := by
    have hfn : den = fun w ↦ (4 : ℝ) • (sloshingEta t w + 1) := by
      funext w; simp [den, smul_eq_mul]
    rw [hfn, partialDeriv_const_smul (f := fun w ↦ sloshingEta t w + 1) i 4
      (((contDiff_sloshingEta t).add contDiff_const).differentiable (by simp) xy),
      partialDeriv_add (f := sloshingEta t) (g := fun _ ↦ (1 : ℝ)) i
        ((contDiff_sloshingEta t).differentiable (by simp) xy) (differentiableAt_const 1),
      partialDeriv_const, add_zero, sloshingEta_partialDeriv_eq, smul_eq_mul]
    ring
  have hq_pd : partialDeriv i (fun w ↦ num w / den w) xy =
      (partialDeriv i num xy * den xy - num xy * partialDeriv i den xy) / den xy ^ 2 := by
    have hne : den xy ≠ 0 := by linarith
    have hdiv_fd : HasFDerivAt (fun w ↦ num w / den w)
        ((den xy ^ 2)⁻¹ • (den xy • fderiv ℝ num xy - num xy • fderiv ℝ den xy)) xy := by
      have hinv : HasFDerivAt (fun w ↦ (den w)⁻¹) (-(den xy ^ 2)⁻¹ • fderiv ℝ den xy) xy := by
        refine ((hasFDerivAt_inv hne).comp xy hden_d.hasFDerivAt).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        ring
      have hmul := hnum_d.hasFDerivAt.mul hinv
      have hEq : (fun w ↦ num w / den w) = fun w ↦ num w * (den w)⁻¹ :=
        funext fun w ↦ div_eq_mul_inv (num w) (den w)
      rw [hEq]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hne]
      ring
    rw [partialDeriv_apply, hdiv_fd.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, ← partialDeriv_apply]
    field_simp [hne]
  change |partialDeriv i (fun w ↦ num w / den w) xy| ≤ _
  rw [hq_pd, abs_div, abs_of_pos (by positivity : 0 < den xy ^ 2)]
  have hi : |xy i| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hden_le : den xy ≤ 6 := by
    change 4 * (sloshingEta t xy + 1) ≤ 6
    linarith [sloshing_eta_le_half t xy]
  have hden_nonneg : 0 ≤ den xy := by linarith
  have hnum_abs : |num xy| ≤ Real.exp (-‖xy‖ ^ 2) := by
    dsimp [num]; rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hcos
  have hnum_pd_abs : |partialDeriv i num xy| ≤ 2 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    rw [hnum_pd, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.cos t| * |xy i| * Real.exp (-‖xy‖ ^ 2)
        ≤ 2 * 1 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by gcongr
      _ = 2 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have hden_pd_abs : |partialDeriv i den xy| ≤
      4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    rw [hden_pd, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (Real.exp_pos _), abs_mul, abs_mul]
    have h1 : |‖xy‖ ^ 2 - 2| ≤ ‖xy‖ ^ 2 + 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖xy‖]
    calc 4 * (|Real.sin t| * |‖xy‖ ^ 2 - 2| * |xy i|) * Real.exp (-‖xy‖ ^ 2)
        ≤ 4 * (1 * (‖xy‖ ^ 2 + 2) * ‖xy‖) * Real.exp (-‖xy‖ ^ 2) := by gcongr
      _ = 4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have htri : |partialDeriv i num xy * den xy - num xy * partialDeriv i den xy| ≤
      |partialDeriv i num xy| * den xy + |num xy| * |partialDeriv i den xy| := by
    calc |partialDeriv i num xy * den xy - num xy * partialDeriv i den xy|
        ≤ |partialDeriv i num xy * den xy| + |num xy * partialDeriv i den xy| := abs_sub _ _
      _ = |partialDeriv i num xy| * |den xy| + |num xy| * |partialDeriv i den xy| := by
          rw [abs_mul (partialDeriv i num xy), abs_mul (num xy)]
      _ = |partialDeriv i num xy| * den xy + |num xy| * |partialDeriv i den xy| := by
          rw [abs_of_nonneg hden_nonneg]
  have hexp1 : Real.exp (-‖xy‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖xy‖])
  have hexp_pos := (Real.exp_pos (-‖xy‖ ^ 2)).le
  have hb1 : |partialDeriv i num xy| * den xy ≤ 12 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    calc |partialDeriv i num xy| * den xy
        ≤ (2 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2)) * 6 :=
          mul_le_mul hnum_pd_abs hden_le hden_nonneg (by positivity)
      _ = 12 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have hb2 : |num xy| * |partialDeriv i den xy| ≤
      4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    calc |num xy| * |partialDeriv i den xy|
        ≤ 1 * (4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2)) :=
          mul_le_mul (hnum_abs.trans hexp1) hden_pd_abs (abs_nonneg _) zero_le_one
      _ = 4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have hpoly : 12 * ‖xy‖ + 4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ ≤ 24 * (1 + ‖xy‖ ^ 2) ^ 2 := by
    have h0 : 0 ≤ ‖xy‖ := norm_nonneg xy
    have hr1 : ‖xy‖ ≤ 1 + ‖xy‖ ^ 2 := by nlinarith
    have hsum : ‖xy‖ ^ 2 + 2 ≤ 2 * (1 + ‖xy‖ ^ 2) := by nlinarith [sq_nonneg ‖xy‖]
    nlinarith [sq_nonneg (1 + ‖xy‖ ^ 2)]
  have h_num_bound : |partialDeriv i num xy * den xy - num xy * partialDeriv i den xy| ≤
      24 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2) := by
    calc |partialDeriv i num xy * den xy - num xy * partialDeriv i den xy|
        ≤ |partialDeriv i num xy| * den xy + |num xy| * |partialDeriv i den xy| := htri
      _ ≤ 12 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) +
            4 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := add_le_add hb1 hb2
      _ = (12 * ‖xy‖ + 4 * (‖xy‖ ^ 2 + 2) * ‖xy‖) * Real.exp (-‖xy‖ ^ 2) := by ring
      _ ≤ 24 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly hexp_pos
  have hden2 : (4 : ℝ) ≤ den xy ^ 2 := by nlinarith
  calc |partialDeriv i num xy * den xy - num xy * partialDeriv i den xy| / den xy ^ 2
      ≤ (24 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2)) / 4 := by gcongr
    _ = 6 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2) := by ring

private lemma sloshingV_pd_bound (t : ℝ) (i : Fin 2) (xy : EuclideanSpace ℝ (Fin 2)) :
    |partialDeriv i (fun w ↦ sloshingV t w i) xy| ≤
      7 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by
  have hcoord : (fun w ↦ sloshingV t w i) = fun w ↦ sloshingCoeff t w * w i :=
    funext fun w ↦ sloshingV_coord t w i
  have ha_d : DifferentiableAt ℝ (sloshingCoeff t) xy :=
    ((contDiff_sloshingCoeff t).differentiable (by simp)) xy
  have hi_d : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hi_pd : partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) xy = 1 := by
    change partialDeriv i (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) w) xy = 1
    rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) i)]
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [hcoord, partialDeriv_fun_mul (f := sloshingCoeff t) (g := fun w ↦ w i) i ha_d hi_d,
    hi_pd, mul_one]
  have hi : |xy i| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
  have hpoly : ‖xy‖ ≤ 1 + ‖xy‖ ^ 2 := by nlinarith [norm_nonneg xy]
  have h1 := abs_add_le (partialDeriv i (sloshingCoeff t) xy * xy i) (sloshingCoeff t xy)
  rw [abs_mul] at h1
  have h2 : |partialDeriv i (sloshingCoeff t) xy| * |xy i| ≤
      6 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by
    calc |partialDeriv i (sloshingCoeff t) xy| * |xy i|
        ≤ (6 * (1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2)) * (1 + ‖xy‖ ^ 2) :=
          mul_le_mul (sloshingCoeff_partialDeriv_bound t i xy) (hi.trans hpoly) (abs_nonneg _)
            (by positivity)
      _ = 6 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by ring
  have h3 : |sloshingCoeff t xy| ≤ (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by
    have hpow : (1 : ℝ) ≤ (1 + ‖xy‖ ^ 2) ^ 3 := by
      simpa using one_le_pow₀ (by linarith [sq_nonneg ‖xy‖] : (1 : ℝ) ≤ 1 + ‖xy‖ ^ 2) (n := 3)
    calc |sloshingCoeff t xy|
        ≤ (1 / 2 : ℝ) * Real.exp (-‖xy‖ ^ 2) := sloshingCoeff_abs t xy
      _ ≤ 1 * Real.exp (-‖xy‖ ^ 2) := by gcongr; norm_num
      _ ≤ (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by gcongr
  linarith

private lemma sloshing_hdFu_int (t : ℝ) (j : Fin 3) :
    IntegrableOn
      (partialDeriv j (fun p ↦ Real.exp (-‖projPlanar p‖ ^ 2) * sloshingVel t p j))
      (subgraphSet 1 (sloshingEta t)) volume := by
  let f3 : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ Real.exp (-‖projPlanar p‖ ^ 2)
  have hf_top : ContDiff ℝ ⊤ f3 := contDiff_exp_neg_norm_sq_planar.comp projPlanar.contDiff
  have hf_d : Differentiable ℝ f3 := hf_top.differentiable (by simp)
  have hu_d : ∀ k : Fin 3, Differentiable ℝ (fun p ↦ sloshingVel t p k) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (sloshing_contDiff_vel t)).differentiable
      (by simp)
  have hprod_eq : partialDeriv j (fun p ↦ f3 p * sloshingVel t p j) =
      fun p ↦ partialDeriv j f3 p * sloshingVel t p j +
        f3 p * partialDeriv j (fun q ↦ sloshingVel t q j) p :=
    funext fun p ↦ partialDeriv_fun_mul (f := f3) (g := fun q ↦ sloshingVel t q j)
      j (hf_d p) (hu_d j p)
  rw [show (fun p ↦ Real.exp (-‖projPlanar p‖ ^ 2) * sloshingVel t p j) =
      fun p ↦ f3 p * sloshingVel t p j from rfl, hprod_eq]
  have hdom_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      20 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2)) volume := by
    have hm2 : AEStronglyMeasurable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
        20 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2)) volume :=
      ((continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow 3)).mul
        (contDiff_exp_neg_norm_sq (d := 2) 2).continuous).aestronglyMeasurable
    refine integrable_poly_exp_planar hm2 (C := 80) (by norm_num : (0 : ℝ) < 1) fun xy ↦ ?_
    have hexp2 : Real.exp (-2 * ‖xy‖ ^ 2) = Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_pow := four_exp_bound xy
    rw [abs_of_nonneg (by positivity), hexp2]
    calc 20 * (1 + ‖xy‖ ^ 2) ^ 3 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))
        = 20 * (1 + ‖xy‖ ^ 2) * ((1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2)) *
            Real.exp (-‖xy‖ ^ 2) := by ring
      _ ≤ 20 * (1 + ‖xy‖ ^ 2) * 4 * Real.exp (-‖xy‖ ^ 2) := by gcongr
      _ = 80 * (1 + ‖xy‖ ^ 2) * Real.exp (-1 * ‖xy‖ ^ 2) := by ring_nf
  refine integrableOn_subgraphSet_of_planar_nonneg_bound
    (contDiff_sloshingEta t).continuous.measurable (sloshing_eta_le_half t) ?_ hdom_int
    (fun xy ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) fun xy z _ ↦ ?_
  · have huj_top : ContDiff ℝ ⊤ (fun p ↦ sloshingVel t p j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (sloshing_contDiff_vel t)
    have hpf : Continuous (partialDeriv j f3) :=
      (ContDiff.partialDeriv hf_top (m := 0) (by simp) j).continuous
    have hpj : Continuous (partialDeriv j (fun p ↦ sloshingVel t p j)) :=
      (ContDiff.partialDeriv huj_top (m := 0) (by simp) j).continuous
    exact ((hpf.mul huj_top.continuous).add (hf_top.continuous.mul hpj)).measurable
  · have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hf_val : f3 (embedPlanarVertical xy z) = Real.exp (-‖xy‖ ^ 2) := by simp [f3]
    have hpoly_r2 : ‖xy‖ ^ 2 ≤ (1 + ‖xy‖ ^ 2) ^ 3 := by
      have h1 : 1 ≤ (1 + ‖xy‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖xy‖]
      nlinarith [sq_nonneg ‖xy‖]
    have h_horiz : ∀ i : Fin 2,
        |partialDeriv i.castSucc f3 (embedPlanarVertical xy z) *
            sloshingVel t (embedPlanarVertical xy z) i.castSucc +
            f3 (embedPlanarVertical xy z) *
              partialDeriv i.castSucc (fun q ↦ sloshingVel t q i.castSucc)
                (embedPlanarVertical xy z)| ≤
          20 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by
      intro i
      have hpfi : partialDeriv i.castSucc f3 (embedPlanarVertical xy z) =
          -2 * xy i * Real.exp (-‖xy‖ ^ 2) := by
        have h := partialDeriv_exp_neg_norm_sq_3d 1 i.castSucc (embedPlanarVertical xy z)
        have hne : i.castSucc ≠ 2 := by fin_cases i <;> decide
        have hcoord : (embedPlanarVertical xy z) i.castSucc = xy i := by fin_cases i <;> simp
        simpa [f3, neg_one_mul, hne, hcoord] using h
      have hui : sloshingVel t (embedPlanarVertical xy z) i.castSucc = sloshingV t xy i := by
        rw [sloshingVel_horiz, projPlanar_embedPlanarVertical]
      have hpui : partialDeriv i.castSucc (fun q ↦ sloshingVel t q i.castSucc)
          (embedPlanarVertical xy z) = partialDeriv i (fun w ↦ sloshingV t w i) xy := by
        rw [sloshing_partialDeriv_horiz, projPlanar_embedPlanarVertical]
      have hi_le : |xy i| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
      have hVi_abs : |sloshingV t xy i| ≤ (1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
        rw [sloshingV_coord, abs_mul]
        calc |sloshingCoeff t xy| * |xy i|
            ≤ ((1 / 2 : ℝ) * Real.exp (-‖xy‖ ^ 2)) * ‖xy‖ :=
              mul_le_mul (sloshingCoeff_abs t xy) hi_le (abs_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
      rw [hpfi, hui, hpui, hf_val]
      refine (abs_add_le _ _).trans ?_
      have hb1 : |(-2 * xy i * Real.exp (-‖xy‖ ^ 2)) * sloshingV t xy i| ≤
          1 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          show |-2| = (2 : ℝ) by norm_num]
        calc 2 * |xy i| * Real.exp (-‖xy‖ ^ 2) * |sloshingV t xy i|
            ≤ 2 * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) * ((1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2)) := by
              gcongr
          _ = ‖xy‖ ^ 2 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
          _ = ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [hexp2]
          _ ≤ 1 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [one_mul]; gcongr
      have hb2 : |Real.exp (-‖xy‖ ^ 2) * partialDeriv i (fun w ↦ sloshingV t w i) xy| ≤
          7 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-‖xy‖ ^ 2) * |partialDeriv i (fun w ↦ sloshingV t w i) xy|
            ≤ Real.exp (-‖xy‖ ^ 2) * (7 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (sloshingV_pd_bound t i xy) (Real.exp_pos _).le
          _ = 7 * (1 + ‖xy‖ ^ 2) ^ 3 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
          _ = 7 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [hexp2]
      have hsum12 := add_le_add hb1 hb2
      have hexp_ge : 0 ≤ (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by positivity
      linarith
    fin_cases j
    · exact h_horiz 0
    · exact h_horiz 1
    · have hpf2 : partialDeriv 2 f3 (embedPlanarVertical xy z) = 0 := by
        have h := partialDeriv_exp_neg_norm_sq_3d 1 2 (embedPlanarVertical xy z)
        simpa [f3] using h
      have hpu2 : partialDeriv 2 (fun q ↦ sloshingVel t q 2) (embedPlanarVertical xy z) =
          -spatialDiv (sloshingV t) xy := by
        simpa [projPlanar_embedPlanarVertical] using
          sloshing_partialDeriv_vert t (embedPlanarVertical xy z)
      change |partialDeriv 2 f3 (embedPlanarVertical xy z) *
          sloshingVel t (embedPlanarVertical xy z) 2 +
          f3 (embedPlanarVertical xy z) *
            partialDeriv 2 (fun q ↦ sloshingVel t q 2) (embedPlanarVertical xy z)| ≤ _
      rw [hpf2, zero_mul, zero_add, hpu2, hf_val, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      have hdiv_abs : |spatialDiv (sloshingV t) xy| ≤
          14 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2) := by
        rw [spatialDiv_apply, Fin.sum_univ_two]
        exact (abs_add_le _ _).trans
          (by linarith [sloshingV_pd_bound t 0 xy, sloshingV_pd_bound t 1 xy])
      calc Real.exp (-‖xy‖ ^ 2) * |spatialDiv (sloshingV t) xy|
          ≤ Real.exp (-‖xy‖ ^ 2) * (14 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-‖xy‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_abs (Real.exp_pos _).le
        _ = 14 * (1 + ‖xy‖ ^ 2) ^ 3 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
        _ = 14 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [hexp2]
        _ ≤ 20 * (1 + ‖xy‖ ^ 2) ^ 3 * Real.exp (-2 * ‖xy‖ ^ 2) := by gcongr; norm_num

private lemma sloshing_hFsurf_int (t : ℝ) (i : Fin 2) :
    Integrable (fun xy ↦
      surfaceEval (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2))
        (sloshingEta t) xy *
        surfaceEval (sloshingVel t) (sloshingEta t) xy i.castSucc *
        partialDeriv i (sloshingEta t) xy) volume := by
  have hf_top : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖projPlanar p‖ ^ 2)) :=
    contDiff_exp_neg_norm_sq_planar.comp projPlanar.contDiff
  have h_meas : AEStronglyMeasurable (fun xy ↦
      surfaceEval (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2))
        (sloshingEta t) xy *
        surfaceEval (sloshingVel t) (sloshingEta t) xy i.castSucc *
        partialDeriv i (sloshingEta t) xy) volume := by
    have h1 := (contDiff_surfaceEval hf_top (contDiff_sloshingEta t)).continuous
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.comp
      (contDiff_surfaceEval (sloshing_contDiff_vel t) (contDiff_sloshingEta t))).continuous
    have h3 : Continuous (partialDeriv i (sloshingEta t)) :=
      (ContDiff.partialDeriv (contDiff_sloshingEta t) (m := 0) (by simp) i).continuous
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  refine integrable_poly_exp_planar h_meas (C := 4) two_pos fun xy ↦ ?_
  have hi : |xy i| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
  have hV_abs : |sloshingV t xy i| ≤ (1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    rw [sloshingV_coord, abs_mul]
    calc |sloshingCoeff t xy| * |xy i|
        ≤ ((1 / 2 : ℝ) * Real.exp (-‖xy‖ ^ 2)) * ‖xy‖ :=
          mul_le_mul (sloshingCoeff_abs t xy) hi (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have hs1 : surfaceEval (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2))
      (sloshingEta t) xy = Real.exp (-‖xy‖ ^ 2) := by simp
  have hs2 : surfaceEval (sloshingVel t) (sloshingEta t) xy i.castSucc = sloshingV t xy i := by
    rw [surfaceEval_apply, sloshingVel_horiz, projPlanar_embedPlanarVertical]
  have hpd : |partialDeriv i (sloshingEta t) xy| ≤
      (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by
    rw [sloshingEta_partialDeriv_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have h1 : |‖xy‖ ^ 2 - 2| ≤ ‖xy‖ ^ 2 + 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖xy‖]
    calc |Real.sin t| * |‖xy‖ ^ 2 - 2| * |xy i| * Real.exp (-‖xy‖ ^ 2)
        ≤ 1 * (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by gcongr
      _ = (‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2) := by ring
  have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h_pow := four_exp_bound xy
  rw [hs1, hs2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-‖xy‖ ^ 2) * |sloshingV t xy i| * |partialDeriv i (sloshingEta t) xy|
      ≤ Real.exp (-‖xy‖ ^ 2) * ((1 / 2 : ℝ) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2)) *
          ((‖xy‖ ^ 2 + 2) * ‖xy‖ * Real.exp (-‖xy‖ ^ 2)) := by gcongr
    _ = ((1 / 2 : ℝ) * (‖xy‖ ^ 2 * (‖xy‖ ^ 2 + 2)) * Real.exp (-‖xy‖ ^ 2)) *
          (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
    _ ≤ ((1 + ‖xy‖ ^ 2) ^ 2 * Real.exp (-‖xy‖ ^ 2)) * Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [hexp2]
        gcongr
        nlinarith [sq_nonneg ‖xy‖]
    _ ≤ 4 * Real.exp (-2 * ‖xy‖ ^ 2) := by gcongr
    _ ≤ 4 * (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2) := by
        gcongr
        linarith [sq_nonneg ‖xy‖]

/-- **Three-dimensional incompressible kinematic sloshing Reynolds witness:**
`sloshingEta` stays bounded above `-1 / 2 > -1`, `sloshingVel t` is globally smooth,
divergence-free (`spatialDiv (sloshingVel t) p = 0`), impermeable on `z = -1`, satisfies the exact
nonlinear kinematic boundary condition
`∂_t η = surfaceFluxIntegrand (sloshingVel t) (sloshingEta t)`, and both sides of the
incompressible Reynolds transport theorem for `f(t, p) = exp(-‖π p‖²)` equal `(π / 8) * cos t`. -/
theorem incompressibleSloshingReynoldsWitness (t : ℝ) :
    let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ p ↦ Real.exp (-‖projPlanar p‖ ^ 2)
    (∀ xy, (1 / 2 : ℝ) ≤ sloshingEta t xy + 1) ∧
      (ContDiff ℝ ⊤ (sloshingVel t)) ∧
      (∀ p, spatialDiv (sloshingVel t) p = 0) ∧
      (∀ xy, bottomEval (sloshingVel t) 1 xy 2 = 0) ∧
      (∀ xy, deriv (fun τ ↦ sloshingEta τ xy) t =
        surfaceFluxIntegrand (sloshingVel t) (sloshingEta t) xy) ∧
      (∫ p in subgraphSet 1 (sloshingEta t), f t p = Real.pi + (Real.pi / 8) * Real.sin t) ∧
      HasDerivAt (fun τ ↦ ∫ p in subgraphSet 1 (sloshingEta τ), f τ p)
        ((Real.pi / 8) * Real.cos t) t ∧
      (∫ p in subgraphSet 1 (sloshingEta t),
        ⟪sloshingVel t p, spatialGrad (f t) p⟫_ℝ) = (Real.pi / 8) * Real.cos t := by
  intro f
  have hderiv_vol : HasDerivAt (fun τ ↦ ∫ p in subgraphSet 1 (sloshingEta τ), f τ p)
      ((Real.pi / 8) * Real.cos t) t := by
    have hEq : (fun τ ↦ ∫ p in subgraphSet 1 (sloshingEta τ), f τ p) =
        fun τ ↦ Real.pi + (Real.pi / 8) * Real.sin τ := funext sloshing_col_val
    rw [hEq]
    simpa using ((Real.hasDerivAt_sin t).const_mul (Real.pi / 8)).const_add Real.pi
  let ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 0
  have hη_diff : ∀ xy τ, DifferentiableAt ℝ (fun s ↦ sloshingEta s xy) τ := fun xy τ ↦ by
    have hfn : (fun s ↦ sloshingEta s xy) =
        fun s ↦ (1 / 2 : ℝ) * Real.sin s * ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by
      funext s; simp only [sloshingEta_apply, mul_assoc]
    rw [hfn]
    exact (((Real.hasDerivAt_sin τ).const_mul (1 / 2 : ℝ)).mul_const
      ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))).differentiableAt
  have hf_cont : ∀ xy, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2))
      Set.univ := fun xy ↦ by
    have : (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) =
        fun _ ↦ Real.exp (-‖xy‖ ^ 2) := funext fun p ↦ by simp [f]
    rw [this]; exact continuousOn_const
  have hft : ∀ xy, ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
        (ft p.1 (embedPlanarVertical xy p.2)) p.1 := fun xy p _ ↦ by
    have : (fun τ ↦ f τ (embedPlanarVertical xy p.2)) = fun _ ↦ Real.exp (-‖xy‖ ^ 2) :=
      funext fun τ ↦ by simp [f]
    rw [this]; exact hasDerivAt_const p.1 _
  have hf_top : ContDiff ℝ ⊤ (f t) := contDiff_exp_neg_norm_sq_planar.comp projPlanar.contDiff
  have hsurf_int : Integrable (fun xy ↦
      surfaceEval (f t) (sloshingEta t) xy * deriv (fun τ ↦ sloshingEta τ xy) t) volume := by
    have hEq : (fun xy ↦ surfaceEval (f t) (sloshingEta t) xy *
        deriv (fun τ ↦ sloshingEta τ xy) t) =
        fun xy ↦ ((1 / 2 : ℝ) * Real.cos t) *
          (Real.exp (-2 * ‖xy‖ ^ 2) - ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by
      funext xy
      have hd : HasDerivAt (fun τ ↦ sloshingEta τ xy)
          ((1 / 2 : ℝ) * Real.cos t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) t := by
        simpa [sloshingEta_apply, mul_assoc] using
          ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).mul_const
            ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))
      have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [surfaceEval_apply, hd.deriv]
      dsimp [f]
      rw [projPlanar_embedPlanarVertical]
      calc Real.exp (-‖xy‖ ^ 2) *
            ((1 / 2 : ℝ) * Real.cos t * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))
          = ((1 / 2 : ℝ) * Real.cos t) *
              ((1 - ‖xy‖ ^ 2) * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))) := by ring
        _ = ((1 / 2 : ℝ) * Real.cos t) *
              (Real.exp (-2 * ‖xy‖ ^ 2) - ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by
            rw [hexp2]; ring
    rw [hEq]
    exact ((integrable_exp_neg_mul_norm_sq two_pos).sub
      (integrable_norm_sq_exp_neg_mul_norm_sq two_pos)).const_mul _
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun xy ↦ (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2)
  have hbound_int : Integrable bound volume := by
    have hEq : bound = fun xy ↦
        Real.exp (-2 * ‖xy‖ ^ 2) + ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2) := by
      funext xy; dsimp [bound]; ring
    rw [hEq]
    exact (integrable_exp_neg_mul_norm_sq two_pos).add
      (integrable_norm_sq_exp_neg_mul_norm_sq two_pos)
  have hbound : ∀ᵐ xy ∂volume, ∀ τ ∈ (Set.univ : Set ℝ),
      ‖(∫ z in (-1 : ℝ)..(sloshingEta τ xy), ft τ (embedPlanarVertical xy z)) +
        f τ (embedPlanarVertical xy (sloshingEta τ xy)) *
          deriv (fun s ↦ sloshingEta s xy) τ‖ ≤ bound xy :=
    Eventually.of_forall fun xy τ _ ↦ by
      have hd : HasDerivAt (fun s ↦ sloshingEta s xy)
          ((1 / 2 : ℝ) * Real.cos τ * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) τ := by
        simpa [sloshingEta_apply, mul_assoc] using
          ((Real.hasDerivAt_sin τ).const_mul (1 / 2 : ℝ)).mul_const
            ((1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))
      have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcos : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
      have h1u : |1 - ‖xy‖ ^ 2| ≤ 1 + ‖xy‖ ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖xy‖]
      simp only [ft, intervalIntegral.integral_zero, zero_add, hd.deriv, f,
        projPlanar_embedPlanarVertical, Real.norm_eq_abs]
      rw [show Real.exp (-‖xy‖ ^ 2) *
            ((1 / 2 : ℝ) * Real.cos τ * (1 - ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) =
            (1 / 2 : ℝ) * Real.cos τ * (1 - ‖xy‖ ^ 2) *
              (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) by ring, hexp2,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos (-2 * ‖xy‖ ^ 2))]
      calc (1 / 2 : ℝ) * |Real.cos τ| * |1 - ‖xy‖ ^ 2| * Real.exp (-2 * ‖xy‖ ^ 2)
          ≤ (1 / 2 : ℝ) * 1 * (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2) := by gcongr
        _ ≤ (1 + ‖xy‖ ^ 2) * Real.exp (-2 * ‖xy‖ ^ 2) := by
            nlinarith [Real.exp_pos (-2 * ‖xy‖ ^ 2), sq_nonneg ‖xy‖]
  have hbot0 : ∀ xy, bottomEval (sloshingVel t) 1 xy 2 = 0 := fun xy ↦ by
    simp [bottomEval_apply, sloshingVel_vert]
  have hrey := reynolds_transport_subgraphSet_incompressible (h := 1) (t₀ := t) Filter.univ_mem
    (fun τ _ ↦ (contDiff_sloshingEta τ).continuous.measurable) (fun τ _ xy ↦ sloshing_eta_ge τ xy)
    (fun τ _ ↦ sloshing_hf_int_all τ) (fun xy τ _ ↦ hη_diff xy τ) (fun _ ↦ isOpen_univ)
    (fun _ _ _ _ _ ↦ trivial) hf_cont (fun _ ↦ continuousOn_const) hft
    (integrableOn_zero.congr_fun (fun _ _ ↦ rfl)
      (measurableSet_subgraphSet (contDiff_sloshingEta t).continuous.measurable))
    hsurf_int hbound_int hbound ((contDiff_sloshingEta t).of_le le_top) isOpen_univ
    (Set.subset_univ _) ((hf_top.of_le le_top).contDiffOn)
    (((sloshing_contDiff_vel t).of_le le_top).contDiffOn)
    (sloshing_hFu_int t) (sloshing_hdFu_int t) (sloshing_hFsurf_int t)
    (sloshing_kinematic t) hbot0 fun p _ ↦ sloshing_div_zero t p
  have hint_eq : (∫ p in subgraphSet 1 (sloshingEta t),
      ⟪sloshingVel t p, spatialGrad (f t) p⟫_ℝ) = (Real.pi / 8) * Real.cos t := by
    have h0 : (∫ p in subgraphSet 1 (sloshingEta t),
        (ft t p + ⟪sloshingVel t p, spatialGrad (f t) p⟫_ℝ)) =
        ∫ p in subgraphSet 1 (sloshingEta t),
          ⟪sloshingVel t p, spatialGrad (f t) p⟫_ℝ := by
      simp [ft]
    rw [← h0]
    exact hrey.unique hderiv_vol
  exact ⟨sloshing_eta_ge_half t, sloshing_contDiff_vel t, sloshing_div_zero t, hbot0,
    sloshing_kinematic t, sloshing_col_val t, hderiv_vol, hint_eq⟩

end SloshingWitness

end SubgraphCalculus

end
