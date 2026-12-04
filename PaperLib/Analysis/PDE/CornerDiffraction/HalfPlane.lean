/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CornerDiffraction.FreeSpaceWave

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Half-Plane Retarded Neumann Wave Green's Function and Dirichlet Counterexample

Verification (under standard Lean axioms) of the method-of-images benchmark on the open upper
half-plane `upperHalfPlaneOpens = {x ∈ ℝ² : 0 < x 1}` across its boundary `{x 1 = 0}` with
isometric reflection `halfPlaneReflect (x₀, x₁) = (x₀, -x₁)`:

1. For every interior source `O ∈ upperHalfPlaneOpens`, the even image superposition
   `halfPlaneNeumannWave O = G₀(·; O) + G₀(·; ρ(O))` is a variational retarded homogeneous Neumann
   wave Green's function (`IsRetardedNeumannWaveGreen`) on `upperHalfPlaneOpens`, proved by
   combining strict light-cone separation `‖x - O‖ < ‖x - ρ(O)‖`, distributional wave restriction,
   and even `W^{1,2}` Sobolev reflection extension across `{x 1 = 0}`. Its scattered field
   `G_N - G₀ = G₀(·; ρ(O))` consists purely of the specularly reflected wave with zero corner
   diffraction (corresponding to the flat opening parameter `β = 1 / 2`).
2. By contrast, the odd image superposition `halfPlaneDirichletWave O = G₀(·; O) - G₀(·; ρ(O))`
   satisfies local integrability, pointwise consistency, causal forward-cone vanishing, and the
   interior point-source wave equation `□ G_D = δ_{(O, 0)}` on `ℝ²_+ × ℝ`, yet has spatial integral
   `∫_{ℝ²_+} G_D(x, t; O) dx = min(t, O 1)` for `t > 0` and therefore fails the homogeneous Neumann
   variational pairing (`¬ IsRetardedNeumannWaveGreen upperHalfPlaneOpens O (halfPlaneDirichletWave
   O)`), establishing non-vacuity and sharpness of the boundary condition.

## Main declarations

* `PDE.CornerDiffraction.upperHalfPlaneOpens`, `PDE.CornerDiffraction.halfPlaneReflect`: the open
  upper half-plane `{0 < x 1}` in `EuclideanSpace ℝ (Fin 2)` and the linear isometric reflection
  `(x₀, x₁) ↦ (x₀, -x₁)`.
* `PDE.CornerDiffraction.halfPlaneNeumannWave`, `PDE.CornerDiffraction.halfPlaneDirichletWave`,
  `PDE.CornerDiffraction.halfPlaneNeumannWave_sub_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.cheegerTaylorFactor_half_eq_zero`,
  `PDE.CornerDiffraction.cheegerTaylorPrincipal_half_eq_zero`: even and odd method-of-images wave
  superpositions, the pure specular reflection identity `G_N - G₀ = G₀(·; ρ(O))`, and identically
  zero primary corner diffraction at the flat opening parameter `β = 1 / 2`.
* `PDE.CornerDiffraction.isRetardedNeumannWaveGreen_halfPlaneNeumannWave`:
  `halfPlaneNeumannWave O` is a variational retarded homogeneous Neumann wave Green's function on
  `upperHalfPlaneOpens`.
* `PDE.CornerDiffraction.locallyIntegrableOn_halfPlaneDirichletWave`,
  `PDE.CornerDiffraction.isPointwiseConsistentOn_halfPlaneDirichletWave`,
  `PDE.CornerDiffraction.halfPlaneDirichletWave_eq_zero_of_lt_norm`,
  `PDE.CornerDiffraction.waveOp2Dist_neumannWaveDist_halfPlaneDirichletWave`,
  `PDE.CornerDiffraction.integral_spatial_halfPlaneDirichletWave`,
  `PDE.CornerDiffraction.not_isRetardedNeumannWaveGreen_halfPlaneDirichletWave`: interior
  fundamental-solution properties, exact spatial integral `min t (O 1)`, and refutation of the
  homogeneous Neumann condition for `halfPlaneDirichletWave O`.
-/

@[expose] public section

noncomputable section

open Distribution Filter Function InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set
  TauCeti TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

namespace PDE.CornerDiffraction

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "H2" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))

/-! ### 1. Upper half-plane, boundary reflection, and image wave superpositions -/

section HalfPlaneGeometry

/-- The open upper half-plane `ℝ²_+ = {x ∈ ℝ² : 0 < x 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def upperHalfPlaneOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 < x 1},
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous⟩

/-- Set-level unfolding of `upperHalfPlaneOpens`. -/
theorem upperHalfPlaneOpens_def :
    (upperHalfPlaneOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := rfl

@[simp, grind =]
theorem mem_upperHalfPlaneOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ upperHalfPlaneOpens ↔ 0 < x 1 := Iff.rfl

/-- Linear isometric reflection `ρ(x₀, x₁) = (x₀, -x₁)` across the boundary line `{x 1 = 0}` of
the upper half-plane. -/
def halfPlaneReflect : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := toLp 2 ![x 0, -x 1]
  invFun x := toLp 2 ![x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖(toLp 2 ![x 0, -x 1] : E2)‖ = ‖x‖
    have hsq : ‖(toLp 2 ![x 0, -x 1] : E2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (toLp 2 ![x 0, -x 1] : E2), norm_nonneg x]

/-- Defining formula of `halfPlaneReflect`. -/
theorem halfPlaneReflect_def (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneReflect x = WithLp.toLp 2 ![x 0, -x 1] := rfl

@[simp, grind =]
theorem halfPlaneReflect_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneReflect x 0 = x 0 := rfl

@[simp, grind =]
theorem halfPlaneReflect_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneReflect x 1 = -x 1 := rfl

@[simp]
theorem halfPlaneReflect_symm : halfPlaneReflect.symm = halfPlaneReflect :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `halfPlaneReflect` is an involution. -/
theorem halfPlaneReflect_involutive : Function.Involutive halfPlaneReflect := fun x ↦ by
  ext i; fin_cases i <;> simp

@[simp]
theorem halfPlaneReflect_halfPlaneReflect (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneReflect (halfPlaneReflect x) = x :=
  halfPlaneReflect_involutive x

/-- For every `O ∈ upperHalfPlaneOpens`, its reflected image `halfPlaneReflect O` lies outside
`upperHalfPlaneOpens`. -/
theorem halfPlaneReflect_notMem_upperHalfPlaneOpens {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    halfPlaneReflect O ∉ upperHalfPlaneOpens := by
  rw [mem_upperHalfPlaneOpens_iff] at hO ⊢
  simp only [halfPlaneReflect_apply_one, Left.neg_pos_iff]
  linarith

/-- For every `O ∈ upperHalfPlaneOpens`, its reflected image `halfPlaneReflect O` lies strictly
outside the closure `closure (upperHalfPlaneOpens : Set ℝ²)`. -/
theorem halfPlaneReflect_notMem_closure_upperHalfPlaneOpens {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    halfPlaneReflect O ∉ closure (upperHalfPlaneOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_upperHalfPlaneOpens_iff] at hO
  have hcl : IsClosed {x : E2 | 0 ≤ x 1} :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hsub : closure (upperHalfPlaneOpens : Set E2) ⊆ {x : E2 | 0 ≤ x 1} :=
    closure_minimal (fun x (hx : 0 < x 1) ↦ hx.le) hcl
  intro hmem
  have hle : 0 ≤ (halfPlaneReflect O) 1 := hsub hmem
  simp only [halfPlaneReflect_apply_one] at hle
  linarith

/-- Strict cone separation on the upper half-plane: for `x, O ∈ upperHalfPlaneOpens`, the direct
distance `‖x - O‖` is strictly smaller than the reflected distance `‖x - halfPlaneReflect O‖`. -/
theorem norm_sub_lt_norm_sub_halfPlaneReflect {x O : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfPlaneOpens) (hO : O ∈ upperHalfPlaneOpens) :
    ‖x - O‖ < ‖x - halfPlaneReflect O‖ := by
  rw [mem_upperHalfPlaneOpens_iff] at hx hO
  have hsq1 : ‖x - O‖ ^ 2 = (x 0 - O 0) ^ 2 + (x 1 - O 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hsq2 : ‖x - halfPlaneReflect O‖ ^ 2 = (x 0 - O 0) ^ 2 + (x 1 + O 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sub_neg_eq_add]
  have hlt : ‖x - O‖ ^ 2 < ‖x - halfPlaneReflect O‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (x - O), norm_nonneg (x - halfPlaneReflect O)]

/-- Half-plane retarded Neumann wave Green's function
`G_N(x, t; O) = G₀(x, t; O) + G₀(x, t; ρ(O))`, defined as the even image superposition across
`{x 1 = 0}`. -/
def halfPlaneNeumannWave (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) : ℝ :=
  euclWave2PointSourceFun O z + euclWave2PointSourceFun (halfPlaneReflect O) z

/-- Defining formula of `halfPlaneNeumannWave`. -/
theorem halfPlaneNeumannWave_def (O : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneNeumannWave O = fun z ↦
      euclWave2PointSourceFun O z + euclWave2PointSourceFun (halfPlaneReflect O) z := rfl

@[simp, grind =]
theorem halfPlaneNeumannWave_apply (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) :
    halfPlaneNeumannWave O z =
      euclWave2PointSourceFun O z + euclWave2PointSourceFun (halfPlaneReflect O) z := rfl

/-- Scattered-wave identity for the half-plane Neumann Green's function: subtracting the incident
free-space wave `G₀(·; O)` leaves purely the specularly reflected geometric wave `G₀(·; ρ(O))`,
with identically zero corner diffraction at flat opening parameter `β = 1 / 2`. -/
theorem halfPlaneNeumannWave_sub_euclWave2PointSourceFun
    (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) :
    halfPlaneNeumannWave O z - euclWave2PointSourceFun O z =
      euclWave2PointSourceFun (halfPlaneReflect O) z := by
  rw [halfPlaneNeumannWave_apply, add_sub_cancel_left]

/-- At the flat half-plane opening parameter `β = 2⁻¹` (`1 / 2`), the Cheeger–Taylor angular
diffraction factor vanishes identically for all source and receiver angles `φ, θ₁`. -/
@[simp, grind =]
theorem cheegerTaylorFactor_half_eq_zero (θ₁ φ : ℝ) :
    cheegerTaylorFactor θ₁ φ 2⁻¹ = 0 := by
  have h4 : (4 : ℝ) * 2⁻¹ = 2 := by norm_num
  have h1 : (Real.pi - θ₁ + φ) / 2 = Real.pi - (Real.pi + θ₁ - φ) / 2 := by ring
  have h2 : (Real.pi - θ₁ - φ) / 2 = Real.pi - (Real.pi + θ₁ + φ) / 2 := by ring
  rw [cheegerTaylorFactor_def, h4, h1, h2]
  simp only [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- At the flat half-plane opening parameter `β = 2⁻¹` (`1 / 2`), the principal Cheeger–Taylor
diffracted wave vanishes identically across spacetime. -/
@[simp, grind =]
theorem cheegerTaylorPrincipal_half_eq_zero (t r₁ θ₁ r φ : ℝ) :
    cheegerTaylorPrincipal t r₁ θ₁ r φ 2⁻¹ = 0 := by
  rw [cheegerTaylorPrincipal_def, cheegerTaylorFactor_half_eq_zero, zero_div, neg_zero, mul_zero]

/-- Half-plane retarded Dirichlet wave Green's function
`G_D(x, t; O) = G₀(x, t; O) - G₀(x, t; ρ(O))`, defined as the odd image superposition across
`{x 1 = 0}`. -/
def halfPlaneDirichletWave (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) : ℝ :=
  euclWave2PointSourceFun O z - euclWave2PointSourceFun (halfPlaneReflect O) z

/-- Defining formula of `halfPlaneDirichletWave`. -/
theorem halfPlaneDirichletWave_def (O : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneDirichletWave O = fun z ↦
      euclWave2PointSourceFun O z - euclWave2PointSourceFun (halfPlaneReflect O) z := rfl

@[simp, grind =]
theorem halfPlaneDirichletWave_apply (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) :
    halfPlaneDirichletWave O z =
      euclWave2PointSourceFun O z - euclWave2PointSourceFun (halfPlaneReflect O) z := rfl

end HalfPlaneGeometry

/-! ### 2. Interior properties shared by the Neumann and Dirichlet image superpositions -/

section SharedInteriorProperties

/-- Local integrability of `halfPlaneNeumannWave O` on `spacetimeCylinder2 upperHalfPlaneOpens`. -/
theorem locallyIntegrableOn_halfPlaneNeumannWave (O : EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrableOn (halfPlaneNeumannWave O) (spacetimeCylinder2 upperHalfPlaneOpens)
      MeasureTheory.volume :=
  ((locallyIntegrable_euclWave2PointSourceFun O).add
    (locallyIntegrable_euclWave2PointSourceFun (halfPlaneReflect O))).locallyIntegrableOn _

/-- Local integrability of `halfPlaneDirichletWave O` on `spacetimeCylinder2 upperHalfPlaneOpens`.
-/
theorem locallyIntegrableOn_halfPlaneDirichletWave (O : EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrableOn (halfPlaneDirichletWave O) (spacetimeCylinder2 upperHalfPlaneOpens)
      MeasureTheory.volume :=
  ((locallyIntegrable_euclWave2PointSourceFun O).sub
    (locallyIntegrable_euclWave2PointSourceFun (halfPlaneReflect O))).locallyIntegrableOn _

/-- Forward-cone causal vanishing of `halfPlaneNeumannWave O` on `upperHalfPlaneOpens` for
`t < ‖x - O‖`. -/
theorem halfPlaneNeumannWave_eq_zero_of_lt_norm {O x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hO : O ∈ upperHalfPlaneOpens) (hx : x ∈ upperHalfPlaneOpens) (ht : t < ‖x - O‖) :
    halfPlaneNeumannWave O (WithLp.toLp 2 (x, t)) = 0 := by
  have ht' : t < ‖x - halfPlaneReflect O‖ :=
    ht.trans (norm_sub_lt_norm_sub_halfPlaneReflect hx hO)
  rw [halfPlaneNeumannWave_apply,
    euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) ht.le,
    euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) ht'.le, add_zero]

/-- Forward-cone causal vanishing of `halfPlaneDirichletWave O` on `upperHalfPlaneOpens` for
`t < ‖x - O‖`. -/
theorem halfPlaneDirichletWave_eq_zero_of_lt_norm {O x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hO : O ∈ upperHalfPlaneOpens) (hx : x ∈ upperHalfPlaneOpens) (ht : t < ‖x - O‖) :
    halfPlaneDirichletWave O (WithLp.toLp 2 (x, t)) = 0 := by
  have ht' : t < ‖x - halfPlaneReflect O‖ :=
    ht.trans (norm_sub_lt_norm_sub_halfPlaneReflect hx hO)
  rw [halfPlaneDirichletWave_apply,
    euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) ht.le,
    euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) ht'.le, sub_zero]

private lemma isPointwiseConsistentOn_imageSuperposition {O : E2} (hO : O ∈ upperHalfPlaneOpens)
    {c : ℝ} (hc : |c| = 1) :
    IsPointwiseConsistentOn upperHalfPlaneOpens
      (fun z ↦ euclWave2PointSourceFun O z +
        c * euclWave2PointSourceFun (halfPlaneReflect O) z) := by
  set O' : E2 := halfPlaneReflect O
  let u : Spacetime2 → ℝ := fun z ↦
    euclWave2PointSourceFun O z + c * euclWave2PointSourceFun O' z
  let R₁ : Set Spacetime2 := {z | z.snd ≠ ‖z.fst - O‖}
  let R₂ : Set Spacetime2 := {z | z.snd ≠ ‖z.fst - O'‖}
  let R : Set Spacetime2 := R₁ ∩ R₂
  have hsnd : Continuous (fun z : Spacetime2 ↦ z.snd) := (WithLp.sndL 2 ℝ E2 ℝ).continuous
  have hR₁_open : IsOpen R₁ := isOpen_ne_fun hsnd
    (continuous_norm.comp ((WithLp.fstL 2 ℝ E2 ℝ).continuous.sub continuous_const))
  have hR₂_open : IsOpen R₂ := isOpen_ne_fun hsnd
    (continuous_norm.comp ((WithLp.fstL 2 ℝ E2 ℝ).continuous.sub continuous_const))
  have hR_open : IsOpen R := hR₁_open.inter hR₂_open
  have hu_cont : ContinuousOn u R :=
    ((continuousOn_euclWave2PointSourceFun_off_cone O).mono inter_subset_left).add
      (continuousOn_const.mul
        ((continuousOn_euclWave2PointSourceFun_off_cone O').mono inter_subset_right))
  refine isPointwiseConsistentOn_of_continuousOn_of_unbounded hR_open
    (hu_cont.mono inter_subset_left) ?_
  intro z₀ hz₀ ε hε M
  obtain ⟨ε₀, hε₀_pos, hball_cyl⟩ :=
    Metric.isOpen_iff.mp (spacetimeCylinder2 upperHalfPlaneOpens).isOpen z₀ hz₀.1
  set ε₁ := min ε ε₀
  have hε₁_pos : 0 < ε₁ := lt_min hε hε₀_pos
  have hz₀_hp : z₀.fst ∈ upperHalfPlaneOpens := hz₀.1
  have hsep : ‖z₀.fst - O‖ < ‖z₀.fst - O'‖ := norm_sub_lt_norm_sub_halfPlaneReflect hz₀_hp hO
  have hor : z₀.snd = ‖z₀.fst - O‖ ∨ z₀.snd = ‖z₀.fst - O'‖ := by
    have hnot : ¬ (z₀.snd ≠ ‖z₀.fst - O‖ ∧ z₀.snd ≠ ‖z₀.fst - O'‖) := hz₀.2
    push Not at hnot
    by_cases h1 : z₀.snd = ‖z₀.fst - O‖
    · exact Or.inl h1
    · exact Or.inr (hnot h1)
  suffices hpt : ∃ z₁ : Spacetime2, z₁ ∈ R ∧ z₁ ∈ Metric.ball z₀ ε₁ ∧ M < |u z₁| by
    rcases hpt with ⟨z₁, hz₁R, hz₁B, hz₁M⟩
    let W : Set Spacetime2 := (R ∩ Metric.ball z₀ ε₁) ∩ {z | M < |u z|}
    have hW_open : IsOpen W :=
      (continuous_abs.comp_continuousOn (hu_cont.mono inter_subset_left)).isOpen_inter_preimage
        (hR_open.inter Metric.isOpen_ball) isOpen_Ioi
    exact ⟨W, hW_open, ⟨z₁, ⟨hz₁R, hz₁B⟩, hz₁M⟩,
      fun z hz ↦ ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1.2,
        hball_cyl (Metric.ball_subset_ball (min_le_right _ _) hz.1.2)⟩,
      fun _ hz ↦ hz.2⟩
  rcases hor with hz_O | hz_O'
  · have hgap : 0 < (‖z₀.fst - O'‖ - z₀.snd) / 2 := by linarith
    have hε₂_pos : 0 < min ε₁ ((‖z₀.fst - O'‖ - z₀.snd) / 2) := lt_min hε₁_pos hgap
    obtain ⟨δ, hδ_pos, hδ_lt, hz₁_ball, hz₁_gt⟩ :=
      exists_euclWave2PointSourceFun_cone_gt O hz_O hε₂_pos M
    set z₁ : Spacetime2 := toLp 2 (z₀.fst, z₀.snd + δ)
    have hδ_lt_gap : δ < (‖z₀.fst - O'‖ - z₀.snd) / 2 := hδ_lt.trans_le (min_le_right _ _)
    have hz₁_lt_O' : z₁.snd < ‖z₁.fst - O'‖ := by
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd]; linarith
    have hz₁_R : z₁ ∈ R := by
      refine ⟨?_, hz₁_lt_O'.ne⟩
      change z₁.snd ≠ ‖z₁.fst - O‖
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, ← hz_O]; linarith
    have hu_z₁ : u z₁ = euclWave2PointSourceFun O z₁ := by
      dsimp only [u]
      rw [euclWave2PointSourceFun_of_le hz₁_lt_O'.le, mul_zero, add_zero]
    exact ⟨z₁, hz₁_R, Metric.ball_subset_ball (min_le_left _ _) hz₁_ball,
      hu_z₁ ▸ hz₁_gt.trans_le (le_abs_self _)⟩
  · set B := euclWave2PointSourceFun O z₀
    have hB_nn : 0 ≤ B := euclWave2PointSourceFun_nonneg O z₀
    obtain ⟨δ, hδ_pos, _, hz₁_ball, hz₁_gt⟩ :=
      exists_euclWave2PointSourceFun_cone_gt O' hz_O' hε₁_pos (max M 0 + B + 1)
    set z₁ : Spacetime2 := toLp 2 (z₀.fst, z₀.snd + δ)
    have hz₀_gt_O : ‖z₀.fst - O‖ < z₀.snd := hz_O' ▸ hsep
    have hz₁_gt_O : ‖z₁.fst - O‖ < z₁.snd := by
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd]; linarith
    have hz₁_R : z₁ ∈ R := by
      refine ⟨hz₁_gt_O.ne', ?_⟩
      change z₁.snd ≠ ‖z₁.fst - O'‖
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, ← hz_O']; linarith
    have hle_B : euclWave2PointSourceFun O z₁ ≤ B := by
      dsimp only [B]
      rw [euclWave2PointSourceFun_of_lt hz₁_gt_O, euclWave2PointSourceFun_of_lt hz₀_gt_O]
      simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd]
      have hpos₀ : 0 < z₀.snd ^ 2 - ‖z₀.fst - O‖ ^ 2 := by nlinarith [norm_nonneg (z₀.fst - O)]
      have hle_sq : z₀.snd ^ 2 - ‖z₀.fst - O‖ ^ 2 ≤ (z₀.snd + δ) ^ 2 - ‖z₀.fst - O‖ ^ 2 := by
        nlinarith [norm_nonneg (z₀.fst - O)]
      exact inv_anti₀ (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hpos₀))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_sq) (by positivity))
    have hc_val : |c * euclWave2PointSourceFun O' z₁| = euclWave2PointSourceFun O' z₁ := by
      rw [abs_mul, hc, one_mul, abs_of_nonneg (euclWave2PointSourceFun_nonneg O' z₁)]
    have htri : |c * euclWave2PointSourceFun O' z₁| ≤
        |u z₁| + |euclWave2PointSourceFun O z₁| := by
      have hid : c * euclWave2PointSourceFun O' z₁ = u z₁ + (-euclWave2PointSourceFun O z₁) := by
        dsimp [u]; ring
      simpa [abs_neg] using (congrArg abs hid).le.trans (abs_add_le _ _)
    have hO₁_abs : |euclWave2PointSourceFun O z₁| = euclWave2PointSourceFun O z₁ :=
      abs_of_nonneg (euclWave2PointSourceFun_nonneg O z₁)
    have hM_lt : M < |u z₁| := by
      have : max M 0 < |u z₁| := by linarith [hc_val, htri, hO₁_abs, hle_B, hz₁_gt]
      exact (le_max_left M 0).trans_lt this
    exact ⟨z₁, hz₁_R, hz₁_ball, hM_lt⟩

/-- Pointwise consistency of `halfPlaneNeumannWave O` on `spacetimeCylinder2 upperHalfPlaneOpens`.
-/
theorem isPointwiseConsistentOn_halfPlaneNeumannWave {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    IsPointwiseConsistentOn upperHalfPlaneOpens (halfPlaneNeumannWave O) := by
  simpa [halfPlaneNeumannWave_def] using
    isPointwiseConsistentOn_imageSuperposition hO (c := 1) (by simp)

/-- Pointwise consistency of `halfPlaneDirichletWave O` on
`spacetimeCylinder2 upperHalfPlaneOpens`. -/
theorem isPointwiseConsistentOn_halfPlaneDirichletWave {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    IsPointwiseConsistentOn upperHalfPlaneOpens (halfPlaneDirichletWave O) := by
  have heq : halfPlaneDirichletWave O = fun z ↦
      euclWave2PointSourceFun O z + (-1 : ℝ) * euclWave2PointSourceFun (halfPlaneReflect O) z := by
    ext z; rw [halfPlaneDirichletWave_apply]; ring
  rw [heq]
  exact isPointwiseConsistentOn_imageSuperposition hO (c := -1) (by simp)

private lemma coe_monoCLM_spacetimeCylinder2 (Ω : Opens E2) (φ : 𝓓(spacetimeCylinder2 Ω, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓(spacetimeCylinder2 ⊤, ℝ)) : Spacetime2 → ℝ) = φ := by
  simp

private lemma monoCLM_lineDerivOp_spacetimeCylinder2 (Ω : Opens E2) (v : Spacetime2)
    (φ : 𝓓(spacetimeCylinder2 Ω, ℝ)) :
    (TestFunction.monoCLM ℝ (∂_{v} φ) : 𝓓(spacetimeCylinder2 ⊤, ℝ)) =
      ∂_{v} (TestFunction.monoCLM ℝ φ : 𝓓(spacetimeCylinder2 ⊤, ℝ)) := by
  ext z
  rw [coe_monoCLM_spacetimeCylinder2, TestFunction.lineDerivOp_apply,
    TestFunction.lineDerivOp_apply, coe_monoCLM_spacetimeCylinder2]

private lemma waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun_apply_opens
    (Ω : Opens E2) (P : E2) (φ : 𝓓(spacetimeCylinder2 Ω, ℝ)) :
    waveOp2Dist (neumannWaveDist Ω (euclWave2PointSourceFun P)) φ =
      (φ (toLp 2 (P, 0)) : ℂ) := by
  let Φ : 𝓓(spacetimeCylinder2 ⊤, ℝ) := TestFunction.monoCLM ℝ φ
  have hpull : ∀ ψ : 𝓓(spacetimeCylinder2 Ω, ℝ),
      neumannWaveDist Ω (euclWave2PointSourceFun P) ψ =
        neumannWaveDist ⊤ (euclWave2PointSourceFun P)
          (TestFunction.monoCLM ℝ ψ : 𝓓(spacetimeCylinder2 ⊤, ℝ)) := fun ψ ↦ by
    rw [neumannWaveDist_apply ((locallyIntegrable_euclWave2PointSourceFun P).locallyIntegrableOn _),
      neumannWaveDist_apply ((locallyIntegrable_euclWave2PointSourceFun P).locallyIntegrableOn _)]
    congr 1; ext z
    rw [congrFun (coe_monoCLM_spacetimeCylinder2 Ω ψ) z]
  have hwave : waveOp2Dist (neumannWaveDist Ω (euclWave2PointSourceFun P)) φ =
      waveOp2Dist (neumannWaveDist ⊤ (euclWave2PointSourceFun P)) Φ := by
    rw [waveOp2Dist_apply, waveOp2Dist_apply, hpull]
    simp only [Φ, ← monoCLM_lineDerivOp_spacetimeCylinder2]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hpull, monoCLM_lineDerivOp_spacetimeCylinder2, monoCLM_lineDerivOp_spacetimeCylinder2]
  rw [hwave, waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun P, diracSpacetime2_apply,
    congrFun (coe_monoCLM_spacetimeCylinder2 Ω φ) (toLp 2 (P, 0))]

private lemma neumannWaveDist_linear_comb (Ω : Opens E2) {u v : Spacetime2 → ℝ}
    (hu : LocallyIntegrableOn u (spacetimeCylinder2 Ω) volume)
    (hv : LocallyIntegrableOn v (spacetimeCylinder2 Ω) volume) (c : ℝ) :
    neumannWaveDist Ω (fun z ↦ u z + c * v z) =
      neumannWaveDist Ω u + c • neumannWaveDist Ω v := by
  ext φ
  have hcomb : LocallyIntegrableOn (fun z ↦ u z + c * v z) (spacetimeCylinder2 Ω) volume :=
    hu.add ((ContinuousLinearMap.mul ℝ ℝ c).locallyIntegrableOn_comp hv)
  rw [neumannWaveDist_apply hcomb, add_apply, smul_apply, neumannWaveDist_apply hu,
    neumannWaveDist_apply hv]
  have hint_u : Integrable (fun z : Spacetime2 ↦ (φ z : ℂ) * (u z : ℂ)) volume := by
    simpa [Complex.real_smul] using
      φ.integrable_smul (Complex.ofRealCLM.locallyIntegrableOn_comp hu)
  have hint_v : Integrable (fun z : Spacetime2 ↦ (φ z : ℂ) * (v z : ℂ)) volume := by
    simpa [Complex.real_smul] using
      φ.integrable_smul (Complex.ofRealCLM.locallyIntegrableOn_comp hv)
  have hpt : (fun z : Spacetime2 ↦ (φ z : ℂ) * ((u z + c * v z : ℝ) : ℂ)) =
      fun z ↦ (φ z : ℂ) * (u z : ℂ) + (c : ℂ) * ((φ z : ℂ) * (v z : ℂ)) := by
    ext z; push_cast; ring
  rw [hpt, integral_add hint_u (hint_v.const_mul (c : ℂ)), integral_const_mul, Complex.real_smul]

private lemma waveOp2Dist_neumannWaveDist_imageSuperposition {O : E2}
    (hO : O ∈ upperHalfPlaneOpens) (c : ℝ) :
    waveOp2Dist (neumannWaveDist upperHalfPlaneOpens
      (fun z ↦ euclWave2PointSourceFun O z +
        c * euclWave2PointSourceFun (halfPlaneReflect O) z)) =
      diracSpacetime2 upperHalfPlaneOpens O := by
  have hcomb := neumannWaveDist_linear_comb upperHalfPlaneOpens
    ((locallyIntegrable_euclWave2PointSourceFun O).locallyIntegrableOn _)
    ((locallyIntegrable_euclWave2PointSourceFun (halfPlaneReflect O)).locallyIntegrableOn _) c
  ext φ
  rw [hcomb, waveOp2Dist_add, waveOp2Dist_smul, add_apply, smul_apply,
    waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun_apply_opens,
    waveOp2Dist_neumannWaveDist_euclWave2PointSourceFun_apply_opens, diracSpacetime2_apply]
  have hnot : toLp 2 (halfPlaneReflect O, (0 : ℝ)) ∉ tsupport (φ : Spacetime2 → ℝ) := fun hmem ↦
    halfPlaneReflect_notMem_upperHalfPlaneOpens hO (φ.tsupport_subset hmem)
  simp [image_eq_zero_of_notMem_tsupport hnot]

/-- Interior distributional point-source wave equation for `halfPlaneNeumannWave O` on
`spacetimeCylinder2 upperHalfPlaneOpens`. -/
theorem waveOp2Dist_neumannWaveDist_halfPlaneNeumannWave {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    waveOp2Dist (neumannWaveDist upperHalfPlaneOpens (halfPlaneNeumannWave O)) =
      diracSpacetime2 upperHalfPlaneOpens O := by
  simpa [halfPlaneNeumannWave_def] using waveOp2Dist_neumannWaveDist_imageSuperposition hO 1

/-- Interior distributional point-source wave equation for `halfPlaneDirichletWave O` on
`spacetimeCylinder2 upperHalfPlaneOpens`. -/
theorem waveOp2Dist_neumannWaveDist_halfPlaneDirichletWave {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ upperHalfPlaneOpens) :
    waveOp2Dist (neumannWaveDist upperHalfPlaneOpens (halfPlaneDirichletWave O)) =
      diracSpacetime2 upperHalfPlaneOpens O := by
  have hsub : halfPlaneDirichletWave O = fun z ↦
      euclWave2PointSourceFun O z + (-1 : ℝ) * euclWave2PointSourceFun (halfPlaneReflect O) z := by
    ext z; rw [halfPlaneDirichletWave_apply]; ring
  rw [hsub]
  exact waveOp2Dist_neumannWaveDist_imageSuperposition hO (-1)

end SharedInteriorProperties

/-! ### 3. Even Sobolev reflection and variational Neumann pairing for `halfPlaneNeumannWave` -/

section NeumannPairing

private def swapHalfSpace : H2 ≃ₗᵢ[ℝ] E2 where
  toFun p := toLp 2 ![p.snd 0, p.fst]
  invFun x := toLp 2 (x 1, toLp 2 ![x 0])
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext (by simp) ?_
    ext i; fin_cases i; simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' p := by
    change ‖(toLp 2 ![p.snd 0, p.fst] : E2)‖ = ‖p‖
    have hsq : ‖(toLp 2 ![p.snd 0, p.fst] : E2)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, Fin.isValue]
      ring
    nlinarith [norm_nonneg (toLp 2 ![p.snd 0, p.fst] : E2), norm_nonneg p]

private lemma swapHalfSpace_apply (p : H2) :
    swapHalfSpace p = toLp 2 ![p.snd 0, p.fst] := rfl

private lemma swapHalfSpace_symm_apply (x : E2) :
    swapHalfSpace.symm x = toLp 2 (x 1, toLp 2 ![x 0]) := rfl

private lemma preimage_swapHalfSpace_upperHalfPlaneOpens :
    (normalHalfSpace (E := E1) 0 : Set H2) =
      swapHalfSpace ⁻¹' (upperHalfPlaneOpens : Set E2) := by
  ext p; simp [swapHalfSpace_apply, mem_normalHalfSpace]

private lemma swapHalfSpace_normalReflection (p : H2) :
    swapHalfSpace (normalReflection E1 0 p) = halfPlaneReflect (swapHalfSpace p) := by
  ext i; fin_cases i <;> simp [swapHalfSpace_apply]

private lemma swapHalfSpace_normalLinearReflection (p : H2) :
    swapHalfSpace (normalLinearReflection E1 p) = halfPlaneReflect (swapHalfSpace p) := by
  ext i; fin_cases i <;> simp [swapHalfSpace_apply]

private lemma swapHalfSpace_symm_halfPlaneReflect (x : E2) :
    swapHalfSpace.symm (halfPlaneReflect x) = normalReflection E1 0 (swapHalfSpace.symm x) := by
  apply swapHalfSpace.injective
  rw [swapHalfSpace.apply_symm_apply, swapHalfSpace_normalReflection,
    swapHalfSpace.apply_symm_apply]

private def e2Prod : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] E2 where
  toFun p := toLp 2 ![p.fst, p.snd]
  invFun x := toLp 2 (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by apply (WithLp.ext_iff 2).mpr; exact Prod.ext (by simp) (by simp)
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' p := by
    change ‖(toLp 2 ![p.fst, p.snd] : E2)‖ = ‖p‖
    have hsq : ‖(toLp 2 ![p.fst, p.snd] : E2)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (toLp 2 ![p.fst, p.snd] : E2), norm_nonneg p]

private def e2ProdEquiv : ℝ × ℝ ≃ᵐ E2 :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans e2Prod.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_e2ProdEquiv :
    MeasurePreserving e2ProdEquiv (volume.prod volume) volume :=
  e2Prod.measurePreserving.comp (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ).symm

private lemma measure_setOf_apply_one_eq_zero :
    (volume : Measure E2) {x : E2 | x 1 = 0} = 0 := by
  have hpre : e2ProdEquiv ⁻¹' {x : E2 | x 1 = 0} = univ ×ˢ {(0 : ℝ)} := by
    ext p; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  have hmeas : MeasurableSet {x : E2 | x 1 = 0} :=
    (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
  rw [← measurePreserving_e2ProdEquiv.measure_preimage hmeas.nullMeasurableSet, hpre,
    Measure.prod_prod]
  simp

private lemma exists_even_w1p_extension (ψ : W1p (volume : Measure E2) upperHalfPlaneOpens 2) :
    ∃ Ψ : W1p (volume : Measure E2) ⊤ 2,
      W1p.value Ψ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] W1p.value ψ ∧
      W1p.gradient Ψ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] W1p.gradient ψ ∧
      (∀ᵐ x : E2 ∂volume, W1p.value Ψ (halfPlaneReflect x) = W1p.value Ψ x) ∧
      (∀ᵐ x : E2 ∂volume,
        W1p.gradient Ψ (halfPlaneReflect x) = halfPlaneReflect (W1p.gradient Ψ x)) := by
  have hsymm_aff : swapHalfSpace.toAffineIsometryEquiv.symm =
      swapHalfSpace.symm.toAffineIsometryEquiv := by
    ext x; rfl
  have hUV : (normalHalfSpace (E := E1) 0 : Set H2) =
      swapHalfSpace.toAffineIsometryEquiv ⁻¹' (upperHalfPlaneOpens : Set E2) :=
    preimage_swapHalfSpace_upperHalfPlaneOpens
  have hVU : (upperHalfPlaneOpens : Set E2) =
      swapHalfSpace.symm.toAffineIsometryEquiv ⁻¹' (normalHalfSpace (E := E1) 0 : Set H2) := by
    ext x; simp [swapHalfSpace_symm_apply, mem_normalHalfSpace]
  have htop : ((⊤ : Opens E2) : Set E2) =
      swapHalfSpace.symm.toAffineIsometryEquiv ⁻¹' ((⊤ : Opens H2) : Set H2) := rfl
  let ψH : W1p (volume : Measure H2) (normalHalfSpace 0) 2 :=
    W1p.compAffineIsometryEquivL swapHalfSpace.toAffineIsometryEquiv hUV ψ
  let ΨH : W1p (volume : Measure H2) ⊤ 2 := W1p.extendByReflectionL 0 ψH
  let Ψ : W1p (volume : Measure E2) ⊤ 2 :=
    W1p.compAffineIsometryEquivL swapHalfSpace.symm.toAffineIsometryEquiv htop ΨH
  have hres_eq : W1p.restrictL (le_top : upperHalfPlaneOpens ≤ ⊤) Ψ = ψ := by
    have h1 := W1p.restrictL_extendByReflectionL 0 ψH
    have hval_H : W1p.value ΨH =ᵐ[volume.restrict (normalHalfSpace (E := E1) 0 : Set H2)]
        W1p.value ψH := by
      simpa [ΨH, h1] using (W1p.value_restrictL_ae (le_top : normalHalfSpace 0 ≤ ⊤) ΨH).symm
    have hmp_res : MeasurePreserving swapHalfSpace.symm
        (volume.restrict (upperHalfPlaneOpens : Set E2))
        (volume.restrict (normalHalfSpace (E := E1) 0 : Set H2)) :=
      hVU ▸ swapHalfSpace.symm.measurePreserving.restrict_preimage
        (normalHalfSpace 0).isOpen.measurableSet
    have hΨ_top_val : W1p.value Ψ =ᵐ[volume] fun x ↦ W1p.value ΨH (swapHalfSpace.symm x) := by
      simpa using W1p.value_compAffineIsometryEquivL_ae
        swapHalfSpace.symm.toAffineIsometryEquiv htop ΨH
    have hVU' : (upperHalfPlaneOpens : Set E2) =
        swapHalfSpace.toAffineIsometryEquiv.symm ⁻¹' (normalHalfSpace (E := E1) 0 : Set H2) :=
      hsymm_aff.symm ▸ hVU
    have hψ_back : W1p.compAffineIsometryEquivL swapHalfSpace.symm.toAffineIsometryEquiv hVU ψH =
        ψ := by
      simpa [ψH, hsymm_aff] using W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        swapHalfSpace.toAffineIsometryEquiv hUV hVU' ψ
    refine W1p.restrictL_eq_of_value_ae_eq (le_top : upperHalfPlaneOpens ≤ ⊤) ?_
    calc (W1p.value Ψ : E2 → ℝ)
        =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)]
          fun x ↦ W1p.value ΨH (swapHalfSpace.symm x) := ae_restrict_of_ae hΨ_top_val
      _ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)]
          fun x ↦ W1p.value ψH (swapHalfSpace.symm x) := hmp_res.quasiMeasurePreserving.ae_eq_comp
            hval_H
      _ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] W1p.value ψ := by
          simpa [hψ_back] using (W1p.value_compAffineIsometryEquivL_ae
            swapHalfSpace.symm.toAffineIsometryEquiv hVU ψH).symm
  have hΨ_val_hp : W1p.value Ψ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] W1p.value ψ := by
    simpa [hres_eq] using (W1p.value_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) Ψ).symm
  have hΨ_grad_hp : W1p.gradient Ψ =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)]
      W1p.gradient ψ := by
    simpa [hres_eq] using (W1p.gradient_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) Ψ).symm
  let vInd : H2 → ℝ := fun p ↦
    (normalHalfSpace (E := E1) 0 : Set H2).indicator (W1p.value ψH) p +
      (normalHalfSpace (E := E1) 0 : Set H2).indicator (W1p.value ψH) (normalReflection E1 0 p)
  have hvInd_even : ∀ p : H2, vInd (normalReflection E1 0 p) = vInd p := fun p ↦ by
    dsimp [vInd]
    rw [normalReflection_normalReflection, add_comm]
  let gInd : H2 → H2 := fun p ↦
    (normalHalfSpace (E := E1) 0 : Set H2).indicator (W1p.gradient ψH) p +
      normalLinearReflection E1 ((normalHalfSpace (E := E1) 0 : Set H2).indicator
        (W1p.gradient ψH) (normalReflection E1 0 p))
  have hgInd_symm : ∀ p : H2,
      gInd (normalReflection E1 0 p) = normalLinearReflection E1 (gInd p) := fun p ↦ by
    dsimp [gInd]
    rw [normalReflection_normalReflection, map_add,
      normalLinearReflection_normalLinearReflection, add_comm]
  have hΨ_val_ae : W1p.value Ψ =ᵐ[volume] fun x ↦ vInd (swapHalfSpace.symm x) := by
    have h1 : W1p.value Ψ =ᵐ[volume] fun x ↦ W1p.value ΨH (swapHalfSpace.symm x) := by
      simpa using W1p.value_compAffineIsometryEquivL_ae
        swapHalfSpace.symm.toAffineIsometryEquiv htop ΨH
    have h2 := swapHalfSpace.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_extendByReflectionL_ae 0 ψH)
    exact h1.trans h2
  have hΨ_grad_ae : W1p.gradient Ψ =ᵐ[volume]
      fun x ↦ swapHalfSpace (gInd (swapHalfSpace.symm x)) := by
    have h1 : W1p.gradient Ψ =ᵐ[volume]
        fun x ↦ swapHalfSpace (W1p.gradient ΨH (swapHalfSpace.symm x)) := by
      simpa using W1p.gradient_compAffineIsometryEquivL_ae
        swapHalfSpace.symm.toAffineIsometryEquiv htop ΨH
    have h2 := (swapHalfSpace.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (W1p.gradient_extendByReflectionL_ae 0 ψH)).fun_comp swapHalfSpace
    exact h1.trans h2
  refine ⟨Ψ, hΨ_val_hp, hΨ_grad_hp, ?_, ?_⟩
  · filter_upwards [hΨ_val_ae,
      halfPlaneReflect.measurePreserving.quasiMeasurePreserving.ae_eq_comp hΨ_val_ae]
      with x hx hρx
    dsimp only [Function.comp_apply] at hρx
    rw [hρx, swapHalfSpace_symm_halfPlaneReflect, hvInd_even, hx]
  · filter_upwards [hΨ_grad_ae,
      halfPlaneReflect.measurePreserving.quasiMeasurePreserving.ae_eq_comp hΨ_grad_ae]
      with x hx hρx
    dsimp only [Function.comp_apply] at hρx
    rw [hρx, swapHalfSpace_symm_halfPlaneReflect, hgInd_symm,
      swapHalfSpace_normalLinearReflection, hx]

private lemma temporalSmear_halfPlaneNeumannWave_eq_add (O : E2) (η : 𝓓(posTimeOpens, ℝ))
    (x : E2) :
    temporalSmear η (halfPlaneNeumannWave O) x =
      temporalSmear η (euclWave2PointSourceFun O) x +
        temporalSmear η (euclWave2PointSourceFun (halfPlaneReflect O)) x := by
  rw [temporalSmear_apply, temporalSmear_apply, temporalSmear_apply]
  have hpt : (fun t : ℝ ↦ η t * halfPlaneNeumannWave O (toLp 2 (x, t))) =
      fun t ↦ η t * euclWave2PointSourceFun O (toLp 2 (x, t)) +
        η t * euclWave2PointSourceFun (halfPlaneReflect O) (toLp 2 (x, t)) := by
    ext t; simp [halfPlaneNeumannWave_apply, mul_add]
  rw [hpt, integral_add (integrable_temporalSmear_euclWave2PointSourceFun_slice O η x)
    (integrable_temporalSmear_euclWave2PointSourceFun_slice (halfPlaneReflect O) η x)]

private lemma temporalSmear_halfPlaneNeumannWave_reflect (O : E2) (η : 𝓓(posTimeOpens, ℝ))
    (x : E2) :
    temporalSmear η (halfPlaneNeumannWave O) (halfPlaneReflect x) =
      temporalSmear η (halfPlaneNeumannWave O) x := by
  have hker : ∀ (P : E2) (t : ℝ),
      euclWave2PointSourceFun P (toLp 2 (halfPlaneReflect x, t)) =
        euclWave2PointSourceFun (halfPlaneReflect P) (toLp 2 (x, t)) := fun P t ↦ by
    have hnorm : ‖halfPlaneReflect x - P‖ = ‖x - halfPlaneReflect P‖ := by
      calc ‖halfPlaneReflect x - P‖
          = ‖halfPlaneReflect x - halfPlaneReflect (halfPlaneReflect P)‖ := by simp
        _ = ‖halfPlaneReflect (x - halfPlaneReflect P)‖ := by rw [← map_sub]
        _ = ‖x - halfPlaneReflect P‖ := halfPlaneReflect.norm_map _
    simp [euclWave2PointSourceFun_apply, hnorm]
  rw [temporalSmear_apply, temporalSmear_apply]
  congr 1; ext t
  rw [halfPlaneNeumannWave_apply, halfPlaneNeumannWave_apply, hker, hker,
    halfPlaneReflect_halfPlaneReflect, add_comm]

private lemma gradient_temporalSmear_halfPlaneNeumannWave_reflect (O : E2)
    (η : 𝓓(posTimeOpens, ℝ)) (x : E2) :
    ∇ (temporalSmear η (halfPlaneNeumannWave O)) (halfPlaneReflect x) =
      halfPlaneReflect (∇ (temporalSmear η (halfPlaneNeumannWave O)) x) := by
  let g := temporalSmear η (halfPlaneNeumannWave O)
  have heven : g ∘ halfPlaneReflect = g :=
    funext (temporalSmear_halfPlaneNeumannWave_reflect O η)
  have hcomp := gradient_comp_linearIsometryEquiv_right halfPlaneReflect g x
  rw [heven, halfPlaneReflect_symm] at hcomp
  simpa [g] using (congrArg halfPlaneReflect hcomp).symm

private lemma integral_e2_eq_two_mul_upperHalfPlane {F : E2 → ℝ} (hF : Integrable F volume)
    (heven : ∀ᵐ x : E2 ∂volume, F (halfPlaneReflect x) = F x) :
    (∫ x : E2, F x) = 2 * ∫ x in (upperHalfPlaneOpens : Set E2), F x := by
  let Spos : Set E2 := (upperHalfPlaneOpens : Set E2)
  let Sneg : Set E2 := halfPlaneReflect ⁻¹' Spos
  have hSpos_meas : MeasurableSet Spos := upperHalfPlaneOpens.isOpen.measurableSet
  have hsplit := integral_add_compl hSpos_meas hF
  have hae_set : (Sposᶜ : Set E2) =ᵐ[volume] Sneg := by
    have h0 : ∀ᵐ x : E2 ∂volume, x 1 ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp measure_setOf_apply_one_eq_zero
    filter_upwards [h0] with x hx
    simp only [Spos, Sneg, mem_compl_iff, SetLike.mem_coe, mem_upperHalfPlaneOpens_iff,
      mem_preimage, halfPlaneReflect_apply_one, Left.neg_pos_iff, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hx, le_of_lt⟩
  have hcompl_eq : (∫ x in Sposᶜ, F x) = ∫ y in Spos, F y := by
    rw [setIntegral_congr_set hae_set]
    have hpre := halfPlaneReflect.measurePreserving.setIntegral_preimage_emb
      halfPlaneReflect.toHomeomorph.measurableEmbedding (fun y ↦ F (halfPlaneReflect y)) Spos
    simp only [halfPlaneReflect_halfPlaneReflect] at hpre
    rw [hpre]
    exact integral_congr_ae (ae_restrict_of_ae heven)
  linarith [hsplit, hcompl_eq]

/-- **Half-Plane Retarded Neumann Wave Green's Function**: for every source point
`O ∈ upperHalfPlaneOpens`, the even method-of-images superposition `halfPlaneNeumannWave O` is a
variational retarded homogeneous Neumann wave Green's function on `upperHalfPlaneOpens`. -/
theorem isRetardedNeumannWaveGreen_halfPlaneNeumannWave
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ upperHalfPlaneOpens) :
    IsRetardedNeumannWaveGreen upperHalfPlaneOpens O (halfPlaneNeumannWave O) := by
  rw [isRetardedNeumannWaveGreen_iff]
  refine ⟨locallyIntegrableOn_halfPlaneNeumannWave O,
    isPointwiseConsistentOn_halfPlaneNeumannWave hO,
    fun x hx t ht ↦ halfPlaneNeumannWave_eq_zero_of_lt_norm hO hx ht,
    waveOp2Dist_neumannWaveDist_halfPlaneNeumannWave hO, fun η ↦ ?_⟩
  set O' := halfPlaneReflect O
  let η₂ : 𝓓(posTimeOpens, ℝ) := ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)
  let g := temporalSmear η (halfPlaneNeumannWave O)
  let g₂ := temporalSmear η₂ (halfPlaneNeumannWave O)
  have hg_eq : g = fun x ↦ temporalSmear η (euclWave2PointSourceFun O) x +
      temporalSmear η (euclWave2PointSourceFun O') x :=
    funext (temporalSmear_halfPlaneNeumannWave_eq_add O η)
  have hg₂_eq : g₂ = fun x ↦ temporalSmear η₂ (euclWave2PointSourceFun O) x +
      temporalSmear η₂ (euclWave2PointSourceFun O') x :=
    funext (temporalSmear_halfPlaneNeumannWave_eq_add O η₂)
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [hg_eq]
    exact (contDiff_temporalSmear_euclWave2PointSourceFun O η).add
      (contDiff_temporalSmear_euclWave2PointSourceFun O' η)
  have hg_cs : HasCompactSupport g := by
    rw [hg_eq]
    exact (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O η).add
      (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O' η)
  have hg₂_cd : ContDiff ℝ ∞ g₂ := by
    rw [hg₂_eq]
    exact (contDiff_temporalSmear_euclWave2PointSourceFun O η₂).add
      (contDiff_temporalSmear_euclWave2PointSourceFun O' η₂)
  have hg₂_cs : HasCompactSupport g₂ := by
    rw [hg₂_eq]
    exact (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O η₂).add
      (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O' η₂)
  refine ⟨(hg₂_cd.continuous.memLp_of_hasCompactSupport hg₂_cs).restrict _, ?_⟩
  obtain ⟨w_top, hw_top_val, hw_top_grad, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure E2)) (p := 2)
      (hg_cd.of_le (by simp)) hg_cs
  let w : W1p (volume : Measure E2) upperHalfPlaneOpens 2 :=
    W1p.restrictL (le_top : upperHalfPlaneOpens ≤ ⊤) w_top
  have hw_val : (W1p.value w : E2 → ℝ) =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] g :=
    (W1p.value_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) w_top).trans
      (ae_restrict_of_ae hw_top_val)
  have hw_grad : (W1p.gradient w : E2 → E2) =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)]
      ∇ g :=
    (W1p.gradient_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) w_top).trans
      (ae_restrict_of_ae hw_top_grad)
  obtain ⟨hLp₁, w₁, hw₁_val, hw₁_pair⟩ :=
    ((isRetardedNeumannWaveGreen_iff _ _ _).mp
      (isRetardedNeumannWaveGreen_euclWave2PointSourceFun O)).2.2.2.2 η
  obtain ⟨hLp₂, w₂, hw₂_val, hw₂_pair⟩ :=
    ((isRetardedNeumannWaveGreen_iff _ _ _).mp
      (isRetardedNeumannWaveGreen_euclWave2PointSourceFun O')).2.2.2.2 η
  have hw_top_eq : w_top = w₁ + w₂ := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [ae_restrict_of_ae hw_top_val, W1p.value_add_ae w₁ w₂, hw₁_val, hw₂_val]
      with x h0 h12 h1 h2
    rw [h0, h12, Pi.add_apply, h1, h2, congrFun hg_eq x]
  refine ⟨w, hw_val, fun ψ ↦ ?_⟩
  obtain ⟨Ψ, hΨ_val_hp, hΨ_grad_hp, hΨ_val_even, hΨ_grad_symm⟩ := exists_even_w1p_extension ψ
  have hglobal_zero : ⟪W1p.gradient w_top, W1p.gradient Ψ⟫ +
      ∫ x : E2, g₂ x * W1p.value Ψ x = 0 := by
    have hp1 := hw₁_pair Ψ
    have hp2 := hw₂_pair Ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at hp1 hp2 hLp₁ hLp₂
    have hint1 : Integrable (fun x : E2 ↦
        temporalSmear η₂ (euclWave2PointSourceFun O) x * W1p.value Ψ x) volume :=
      hLp₁.integrable_mul (W1p.memLp_value Ψ)
    have hint2 : Integrable (fun x : E2 ↦
        temporalSmear η₂ (euclWave2PointSourceFun O') x * W1p.value Ψ x) volume :=
      hLp₂.integrable_mul (W1p.memLp_value Ψ)
    have hsum_int : (∫ x : E2, g₂ x * W1p.value Ψ x) =
        (∫ x : E2, temporalSmear η₂ (euclWave2PointSourceFun O) x * W1p.value Ψ x) +
          ∫ x : E2, temporalSmear η₂ (euclWave2PointSourceFun O') x * W1p.value Ψ x := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [congrFun hg₂_eq x, add_mul])
    rw [hw_top_eq, W1p.gradient_add, inner_add_left, hsum_int]
    linarith [hp1, hp2]
  let F : E2 → ℝ := fun x ↦ ⟪∇ g x, W1p.gradient Ψ x⟫ + g₂ x * W1p.value Ψ x
  have hinner_top_ae : (fun x : E2 ↦ ⟪W1p.gradient w_top x, W1p.gradient Ψ x⟫) =ᵐ[volume]
      fun x ↦ ⟪∇ g x, W1p.gradient Ψ x⟫ :=
    hw_top_grad.mono fun x hx ↦ by dsimp only; rw [hx]
  have hint_inner : Integrable (fun x : E2 ↦ ⟪∇ g x, W1p.gradient Ψ x⟫) volume := by
    have hL2 := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient w_top) (W1p.gradient Ψ)
    simp only [Opens.coe_top, Measure.restrict_univ] at hL2
    exact hL2.congr hinner_top_ae
  have hint_mul : Integrable (fun x : E2 ↦ g₂ x * W1p.value Ψ x) volume :=
    (hg₂_cd.continuous.memLp_of_hasCompactSupport (p := 2) hg₂_cs).integrable_mul
      (W1p.memLp_value Ψ)
  have hF_int : Integrable F volume := hint_inner.add hint_mul
  have hF_global_zero : ∫ x : E2, F x = 0 := by
    rw [integral_add hint_inner hint_mul, ← integral_congr_ae hinner_top_ae]
    have hL2_def := L2.inner_def (𝕜 := ℝ) (W1p.gradient w_top) (W1p.gradient Ψ)
    simp only [Opens.coe_top, Measure.restrict_univ] at hL2_def
    rw [← hL2_def]
    exact hglobal_zero
  have hF_even : ∀ᵐ x : E2 ∂volume, F (halfPlaneReflect x) = F x := by
    filter_upwards [hΨ_val_even, hΨ_grad_symm] with x hv hgr
    dsimp only [F, g, g₂]
    rw [gradient_temporalSmear_halfPlaneNeumannWave_reflect O η x, hgr,
      halfPlaneReflect.inner_map_map, temporalSmear_halfPlaneNeumannWave_reflect O η₂ x, hv]
  have hhalf_zero : ∫ x in (upperHalfPlaneOpens : Set E2), F x = 0 := by
    have h2 := integral_e2_eq_two_mul_upperHalfPlane hF_int hF_even
    linarith [hF_global_zero, h2]
  have hF_hp_eq : (∫ x in (upperHalfPlaneOpens : Set E2), F x) =
      ⟪W1p.gradient w, W1p.gradient ψ⟫ +
        ∫ x in (upperHalfPlaneOpens : Set E2), g₂ x * W1p.value ψ x := by
    rw [integral_add hint_inner.integrableOn hint_mul.integrableOn, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hw_grad, hΨ_grad_hp] with x hgw hgΨ
      rw [hgw, hgΨ]
    · refine integral_congr_ae ?_
      filter_upwards [hΨ_val_hp] with x hvΨ
      rw [hvΨ]
  linarith [hhalf_zero, hF_hp_eq]

end NeumannPairing

/-! ### 4. Spatial slice integral of `halfPlaneDirichletWave` and failure of Neumann pairing -/

section DirichletCounterexample

private lemma setIntegral_upperHalfPlane_eq_iterated {f : E2 → ℝ} (hf : Integrable f volume) :
    (∫ x in (upperHalfPlaneOpens : Set E2), f x) =
      ∫ x₁ in Ioi (0 : ℝ), ∫ x₀ : ℝ, f (toLp 2 ![x₀, x₁]) := by
  let fInd : E2 → ℝ := (upperHalfPlaneOpens : Set E2).indicator f
  have hfInd_int : Integrable fInd volume :=
    hf.indicator upperHalfPlaneOpens.isOpen.measurableSet
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ fInd (e2ProdEquiv p)) (volume.prod volume) :=
    (measurePreserving_e2ProdEquiv.integrable_comp_emb e2ProdEquiv.measurableEmbedding).mpr
      hfInd_int
  rw [← integral_indicator upperHalfPlaneOpens.isOpen.measurableSet,
    ← measurePreserving_e2ProdEquiv.integral_comp e2ProdEquiv.measurableEmbedding fInd,
    integral_prod_symm _ hprod_int, ← integral_indicator measurableSet_Ioi]
  congr 1; ext x₁
  have hφ_apply : ∀ x₀ : ℝ, e2ProdEquiv (x₀, x₁) = toLp 2 ![x₀, x₁] := fun _ ↦ rfl
  by_cases hx₁ : 0 < x₁
  · rw [indicator_of_mem hx₁]
    congr 1; ext x₀
    have hmem : e2ProdEquiv (x₀, x₁) ∈ (upperHalfPlaneOpens : Set E2) := by
      rw [hφ_apply]; exact hx₁
    dsimp only [fInd]
    rw [indicator_of_mem hmem, hφ_apply]
  · rw [indicator_of_notMem hx₁]
    have hzero : (fun x₀ : ℝ ↦ fInd (e2ProdEquiv (x₀, x₁))) = fun _ ↦ 0 := by
      ext x₀
      have hnot : e2ProdEquiv (x₀, x₁) ∉ (upperHalfPlaneOpens : Set E2) := by
        rw [hφ_apply]; exact hx₁
      dsimp only [fInd]
      exact indicator_of_notMem hnot _
    rw [hzero, integral_zero]

private lemma setIntegral_upperHalfPlane_euclWave2PointSourceFun (P : E2) {t : ℝ} (ht : 0 < t) :
    (∫ x in (upperHalfPlaneOpens : Set E2), euclWave2PointSourceFun P (toLp 2 (x, t))) =
      (2 : ℝ)⁻¹ * (max 0 (P 1 + t) - max 0 (P 1 - t)) := by
  rw [setIntegral_upperHalfPlane_eq_iterated (integrable_spatial_euclWave2PointSourceFun P ht)]
  simp_rw [integral_euclWave2PointSourceFun_slice_fst]
  let S : Set ℝ := Ioo (max 0 (P 1 - t)) (max 0 (P 1 + t))
  have h_ind : EqOn (fun x₁ : ℝ ↦ if 0 < t ∧ |x₁ - P 1| < t then (2 : ℝ)⁻¹ else 0)
      (S.indicator fun _ ↦ (2 : ℝ)⁻¹) (Ioi 0) := fun x₁ (hx₁ : 0 < x₁) ↦ by
    dsimp only
    have hiff : (0 < t ∧ |x₁ - P 1| < t) ↔ x₁ ∈ S := by
      simp only [S, mem_Ioo, max_lt_iff, lt_max_iff, abs_lt]
      exact ⟨fun ⟨_, hL, hR⟩ ↦ ⟨⟨hx₁, by linarith⟩, Or.inr (by linarith)⟩,
        fun ⟨⟨_, hL⟩, hR⟩ ↦ ⟨ht, by linarith,
          hR.elim (fun h ↦ False.elim (by linarith)) (by intro h; linarith)⟩⟩
    by_cases hm : x₁ ∈ S
    · rw [indicator_of_mem hm, ite_eq_left (hiff.mpr hm)]
    · rw [indicator_of_notMem hm, ite_eq_right fun h ↦ hm (hiff.mp h)]
  have hsub_Ioi : S ⊆ Ioi (0 : ℝ) := fun x₁ hx₁ ↦ (max_lt_iff.mp hx₁.1).1
  have hle_max : max 0 (P 1 - t) ≤ max 0 (P 1 + t) :=
    max_le_max le_rfl (by linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi h_ind, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right hsub_Ioi, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle_max), smul_eq_mul, mul_comm]

/-- For every source `O ∈ upperHalfPlaneOpens` and time `t > 0`, the spatial integral of the
Dirichlet Green's function `halfPlaneDirichletWave O (·, t)` over `upperHalfPlaneOpens` equals
`min t (O 1)`. -/
theorem integral_spatial_halfPlaneDirichletWave {O : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hO : O ∈ upperHalfPlaneOpens) (ht : 0 < t) :
    (∫ x in (upperHalfPlaneOpens : Set (EuclideanSpace ℝ (Fin 2))),
      halfPlaneDirichletWave O (WithLp.toLp 2 (x, t))) = min t (O 1) := by
  have hb : 0 < O 1 := hO
  have hint_O := integrable_spatial_euclWave2PointSourceFun O ht
  have hint_O' := integrable_spatial_euclWave2PointSourceFun (halfPlaneReflect O) ht
  have hsub_eq : (∫ x in (upperHalfPlaneOpens : Set E2),
      halfPlaneDirichletWave O (toLp 2 (x, t))) =
      (∫ x in (upperHalfPlaneOpens : Set E2), euclWave2PointSourceFun O (toLp 2 (x, t))) -
        ∫ x in (upperHalfPlaneOpens : Set E2),
          euclWave2PointSourceFun (halfPlaneReflect O) (toLp 2 (x, t)) := by
    simp_rw [halfPlaneDirichletWave_apply]
    exact integral_sub hint_O.integrableOn hint_O'.integrableOn
  rw [hsub_eq, setIntegral_upperHalfPlane_euclWave2PointSourceFun O ht,
    setIntegral_upperHalfPlane_euclWave2PointSourceFun (halfPlaneReflect O) ht,
    halfPlaneReflect_apply_one, max_eq_right (by linarith : 0 ≤ O 1 + t),
    max_eq_left (by linarith : -O 1 - t ≤ 0)]
  rcases le_or_gt t (O 1) with hle | hgt
  · rw [min_eq_left hle, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right hgt.le, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma temporalSmear_halfPlaneDirichletWave_eq_sub (O : E2) (η : 𝓓(posTimeOpens, ℝ))
    (x : E2) :
    temporalSmear η (halfPlaneDirichletWave O) x =
      temporalSmear η (euclWave2PointSourceFun O) x -
        temporalSmear η (euclWave2PointSourceFun (halfPlaneReflect O)) x := by
  rw [temporalSmear_apply, temporalSmear_apply, temporalSmear_apply]
  have hpt : (fun t : ℝ ↦ η t * halfPlaneDirichletWave O (toLp 2 (x, t))) =
      fun t ↦ η t * euclWave2PointSourceFun O (toLp 2 (x, t)) -
        η t * euclWave2PointSourceFun (halfPlaneReflect O) (toLp 2 (x, t)) := by
    ext t; simp [halfPlaneDirichletWave_apply, mul_sub]
  rw [hpt, integral_sub (integrable_temporalSmear_euclWave2PointSourceFun_slice O η x)
    (integrable_temporalSmear_euclWave2PointSourceFun_slice (halfPlaneReflect O) η x)]

private lemma integrable_prod_temporalSmear_euclWave2PointSourceFun
    (P : E2) (ξ : 𝓓(posTimeOpens, ℝ)) :
    Integrable (fun q : E2 × ℝ ↦ ξ q.2 * euclWave2PointSourceFun P (toLp 2 q))
      (volume.prod volume) := by
  let H : E2 × ℝ → ℝ := fun q ↦ ξ q.2 * euclWave2PointSourceFun P (toLp 2 q)
  have hG_meas : AEStronglyMeasurable (fun q : E2 × ℝ ↦ euclWave2PointSourceFun P (toLp 2 q))
      (volume.prod volume) :=
    (locallyIntegrable_euclWave2PointSourceFun P).aestronglyMeasurable.comp_quasiMeasurePreserving
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E2 ℝ).symm.quasiMeasurePreserving
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (ξ.contDiff.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hG_meas
  rw [integrable_prod_iff' hH_meas]
  refine ⟨Eventually.of_forall fun t ↦ ?_, ?_⟩
  · dsimp only [H]
    rcases le_or_gt t 0 with ht0 | ht0
    · have h0 : (fun x : E2 ↦ ξ t * euclWave2PointSourceFun P (toLp 2 (x, t))) = 0 := by
        ext x
        rw [euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (ht0.trans (norm_nonneg _)),
          mul_zero, Pi.zero_apply]
      rw [h0]; exact integrable_zero _ _ _
    · exact (integrable_spatial_euclWave2PointSourceFun P ht0).const_mul (ξ t)
  · have hnorm_slice : (fun t : ℝ ↦ ∫ x : E2, ‖H (x, t)‖) = fun t ↦ |ξ t| * t := by
      ext t; dsimp only [H]
      rcases le_or_gt t 0 with ht0 | ht0
      · have hξ0 : ξ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          (not_lt.mpr ht0) (ξ.tsupport_subset hmem)
        simp [hξ0]
      · have hpt : (fun x : E2 ↦ ‖ξ t * euclWave2PointSourceFun P (toLp 2 (x, t))‖) =
            fun x ↦ |ξ t| * euclWave2PointSourceFun P (toLp 2 (x, t)) := by
          ext x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclWave2PointSourceFun_nonneg P _)]
        rw [hpt, integral_const_mul, integral_spatial_euclWave2PointSourceFun P ht0]
    rw [hnorm_slice]
    exact ((continuous_abs.comp ξ.contDiff.continuous).mul continuous_id)
      |>.integrable_of_hasCompactSupport (ξ.hasCompactSupport.abs.mul_right)

private lemma integral_upperHalfPlane_temporalSmear_halfPlaneDirichletWave
    {O : E2} (hO : O ∈ upperHalfPlaneOpens) (ξ : 𝓓(posTimeOpens, ℝ)) :
    (∫ x in (upperHalfPlaneOpens : Set E2), temporalSmear ξ (halfPlaneDirichletWave O) x) =
      ∫ t in Ioi (0 : ℝ), ξ t * min t (O 1) := by
  let H : E2 × ℝ → ℝ := fun q ↦ ξ q.2 * halfPlaneDirichletWave O (toLp 2 q)
  have hH_eq : H = fun q ↦ ξ q.2 * euclWave2PointSourceFun O (toLp 2 q) -
      ξ q.2 * euclWave2PointSourceFun (halfPlaneReflect O) (toLp 2 q) := by
    ext q; simp [H, halfPlaneDirichletWave_apply, mul_sub]
  have hH_int : Integrable H (volume.prod volume) := by
    rw [hH_eq]
    exact (integrable_prod_temporalSmear_euclWave2PointSourceFun O ξ).sub
      (integrable_prod_temporalSmear_euclWave2PointSourceFun (halfPlaneReflect O) ξ)
  let μS : Measure E2 := volume.restrict (upperHalfPlaneOpens : Set E2)
  have hH_int_S : Integrable H (μS.prod volume) :=
    hH_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hfub : (∫ x : E2, (∫ t : ℝ, H (x, t)) ∂μS) = ∫ t : ℝ, ∫ x : E2, H (x, t) ∂μS :=
    (integral_prod H hH_int_S).symm.trans (integral_prod_symm H hH_int_S)
  change (∫ x : E2, temporalSmear ξ (halfPlaneDirichletWave O) x ∂μS) =
    ∫ t in Ioi (0 : ℝ), ξ t * min t (O 1)
  simp_rw [temporalSmear_apply]
  rw [hfub, ← integral_indicator measurableSet_Ioi]
  congr 1; ext t
  by_cases ht : 0 < t
  · rw [indicator_of_mem ht]
    dsimp only [H, μS]
    rw [integral_const_mul, integral_spatial_halfPlaneDirichletWave hO ht]
  · rw [indicator_of_notMem ht]
    have hξ0 : ξ t = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (ξ.tsupport_subset hmem)
    simp [H, hξ0]

private lemma integral_second_deriv_mul_min {b : ℝ} (hb : 0 < b) (η : 𝓓(posTimeOpens, ℝ)) :
    (∫ t in Ioi (0 : ℝ), (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) t * min t b) = -η b := by
  let η₁ : 𝓓(posTimeOpens, ℝ) := ∂_{(1 : ℝ)} η
  let η₂ : 𝓓(posTimeOpens, ℝ) := ∂_{(1 : ℝ)} η₁
  obtain ⟨_, t_max, _, _, hsupp⟩ := exists_pos_Icc_of_testFunction_posTimeOpens η
  set T := max t_max b + 1
  have hbT : b ≤ T := (le_max_right t_max b).trans (by linarith)
  have hsupp₁ : tsupport (η₁ : ℝ → ℝ) ⊆ tsupport (η : ℝ → ℝ) :=
    TestFunction.tsupport_lineDerivOp_subset η 1
  have hsupp₂ : tsupport (η₂ : ℝ → ℝ) ⊆ tsupport (η : ℝ → ℝ) :=
    (TestFunction.tsupport_lineDerivOp_subset η₁ 1).trans hsupp₁
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    (not_lt.mpr le_rfl) (η.tsupport_subset hm)
  have hout : ∀ (ξ : ℝ → ℝ), tsupport ξ ⊆ tsupport (η : ℝ → ℝ) →
      ∀ t : ℝ, t_max + 1 ≤ t → ξ t = 0 := fun ξ hξ t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      obtain ⟨t', ht', hdist⟩ := Metric.mem_closure_iff.mp (hξ hm) (1 / 2) (by norm_num)
      have ht'_le : t' ≤ t_max := (hsupp t' ht').2
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
  have hT_ge : t_max + 1 ≤ T := by dsimp [T]; linarith [le_max_left t_max b]
  have hη₁_T : η₁ T = 0 := hout η₁ hsupp₁ T hT_ge
  have hη₂_out : ∀ t : ℝ, T < t → η₂ t = 0 := fun t ht ↦ hout η₂ hsupp₂ t (hT_ge.trans ht.le)
  have hdη : ∀ t : ℝ, HasDerivAt (η : ℝ → ℝ) (η₁ t) t := fun t ↦ by
    have hd := (η.contDiff.differentiable (by simp) t).hasDerivAt
    rwa [← TestFunction.lineDerivOp_one_apply_eq_deriv η t] at hd
  have hdη₁ : ∀ t : ℝ, HasDerivAt (η₁ : ℝ → ℝ) (η₂ t) t := fun t ↦ by
    have hd := (η₁.contDiff.differentiable (by simp) t).hasDerivAt
    rwa [← TestFunction.lineDerivOp_one_apply_eq_deriv η₁ t] at hd
  have htrunc : (∫ t in Ioi (0 : ℝ), η₂ t * min t b) = ∫ t in (0 : ℝ)..T, η₂ t * min t b := by
    rw [intervalIntegral.integral_of_le (hb.le.trans hbT), ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases htT : t ≤ T
      · rw [indicator_of_mem ht0, indicator_of_mem (mem_Ioc.mpr ⟨ht0, htT⟩)]
      · rw [indicator_of_mem ht0, indicator_of_notMem fun h ↦ htT (mem_Ioc.mp h).2,
          hη₂_out t (not_le.mp htT), zero_mul]
    · rw [indicator_of_notMem ht0, indicator_of_notMem fun h ↦ ht0 (mem_Ioc.mp h).1]
  have hcont_prod : Continuous (fun t : ℝ ↦ η₂ t * min t b) :=
    η₂.contDiff.continuous.mul (continuous_id.min continuous_const)
  rw [show ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η) = η₂ from rfl, htrunc,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_prod.intervalIntegrable 0 b) (hcont_prod.intervalIntegrable b T)]
  have hint1_eq : (∫ t in (0 : ℝ)..b, η₂ t * min t b) = ∫ t in (0 : ℝ)..b, η₂ t * t :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hb.le] at ht
      rw [min_eq_left ht.2])
  have hint2_eq : (∫ t in b..T, η₂ t * min t b) = ∫ t in b..T, η₂ t * b :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hbT] at ht
      rw [min_eq_right ht.1.le])
  have hF₁ : ∀ t : ℝ, HasDerivAt (fun s ↦ s * η₁ s - η s) (η₂ t * t) t := fun t ↦
    (((hasDerivAt_id t).mul (hdη₁ t)).sub (hdη t)).congr_deriv (by dsimp only [id_eq]; ring)
  have hF₂ : ∀ t : ℝ, HasDerivAt (fun s ↦ b * η₁ s) (η₂ t * b) t := fun t ↦
    ((hdη₁ t).const_mul b).congr_deriv (by ring)
  rw [hint1_eq, hint2_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₁ t)
      ((η₂.contDiff.continuous.mul continuous_id).intervalIntegrable 0 b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₂ t)
      ((η₂.contDiff.continuous.mul continuous_const).intervalIntegrable b T)]
  simp only [zero_mul, hη0, sub_zero, hη₁_T, mul_zero]
  ring

/-- **Dirichlet Sharpness Counterexample**: for every interior source `O ∈ upperHalfPlaneOpens`,
the odd image superposition `halfPlaneDirichletWave O` is *not* a retarded homogeneous Neumann wave
Green's function on `upperHalfPlaneOpens`, because it fails the homogeneous Neumann variational
pairing of `IsRetardedNeumannWaveGreen`. -/
theorem not_isRetardedNeumannWaveGreen_halfPlaneDirichletWave
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ upperHalfPlaneOpens) :
    ¬ IsRetardedNeumannWaveGreen upperHalfPlaneOpens O (halfPlaneDirichletWave O) := by
  intro hG
  set b := O 1
  have hb : 0 < b := hO
  let bumpT : ContDiffBump b := ⟨b / 4, b / 2, by positivity, by linarith⟩
  have hbumpT_sub : tsupport (bumpT : ℝ → ℝ) ⊆ (posTimeOpens : Set ℝ) := by
    rw [bumpT.tsupport_eq]
    intro t ht
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht
    change 0 < t
    have : bumpT.rOut = b / 2 := rfl
    linarith [ht.1]
  let η : 𝓓(posTimeOpens, ℝ) :=
    ⟨bumpT, bumpT.contDiff, bumpT.hasCompactSupport, hbumpT_sub⟩
  have hη_b : η b = 1 := bumpT.one_of_mem_closedBall (mem_closedBall_self bumpT.rIn_pos.le)
  let η₂ : 𝓓(posTimeOpens, ℝ) := ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)
  let g := temporalSmear η (halfPlaneDirichletWave O)
  let g₂ := temporalSmear η₂ (halfPlaneDirichletWave O)
  set O' := halfPlaneReflect O
  have hg_eq : g = fun x ↦ temporalSmear η (euclWave2PointSourceFun O) x -
      temporalSmear η (euclWave2PointSourceFun O') x :=
    funext (temporalSmear_halfPlaneDirichletWave_eq_sub O η)
  have hg₂_eq : g₂ = fun x ↦ temporalSmear η₂ (euclWave2PointSourceFun O) x -
      temporalSmear η₂ (euclWave2PointSourceFun O') x :=
    funext (temporalSmear_halfPlaneDirichletWave_eq_sub O η₂)
  have hg_cs : HasCompactSupport g := by
    rw [hg_eq]
    exact (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O η).sub
      (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O' η)
  have hg₂_cs : HasCompactSupport g₂ := by
    rw [hg₂_eq]
    exact (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O η₂).sub
      (hasCompactSupport_temporalSmear_euclWave2PointSourceFun O' η₂)
  obtain ⟨B, hB⟩ :=
    (hg_cs.isCompact.union hg₂_cs.isCompact).isBounded.subset_closedBall (0 : E2)
  set R := max 1 B + 1
  have hR_pos : 0 < R := by positivity
  have hsupp_ball : tsupport g ∪ tsupport g₂ ⊆ Metric.ball (0 : E2) R := fun x hx ↦ by
    have hle : dist x 0 ≤ B := mem_closedBall.mp (hB hx)
    rw [mem_ball]
    exact hle.trans_lt (by dsimp [R]; linarith [le_max_right 1 B])
  let χ : ContDiffBump (0 : E2) := ⟨R, R + 1, hR_pos, by linarith⟩
  obtain ⟨ψ_top, hψ_top_val, hψ_top_grad, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure E2)) (p := 2)
      (χ.contDiff (n := 1)) χ.hasCompactSupport
  let ψ : W1p (volume : Measure E2) upperHalfPlaneOpens 2 :=
    W1p.restrictL (le_top : upperHalfPlaneOpens ≤ ⊤) ψ_top
  have hψ_val : (W1p.value ψ : E2 → ℝ) =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)] χ :=
    (W1p.value_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) ψ_top).trans
      (ae_restrict_of_ae hψ_top_val)
  have hψ_grad : (W1p.gradient ψ : E2 → E2) =ᵐ[volume.restrict (upperHalfPlaneOpens : Set E2)]
      ∇ (χ : E2 → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : upperHalfPlaneOpens ≤ ⊤) ψ_top).trans
      (ae_restrict_of_ae hψ_top_grad)
  obtain ⟨_, w, hw_val, hw_pair⟩ := ((isRetardedNeumannWaveGreen_iff _ _ _).mp hG).2.2.2.2 η
  have hw_grad_zero : ∀ᵐ x ∂volume.restrict (upperHalfPlaneOpens : Set E2),
      x ∉ tsupport g → W1p.gradient w x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (isClosed_tsupport g)
      (hw_val.mono fun x hx hnot ↦ hx.trans (image_eq_zero_of_notMem_tsupport hnot))
  have hinner_zero : ⟪W1p.gradient w, W1p.gradient ψ⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw_grad_zero, hψ_grad] with x hw0 hgψ
    dsimp only [Pi.zero_apply]
    by_cases hxg : x ∈ tsupport g
    · have hx_ball : x ∈ Metric.ball (0 : E2) χ.rIn := hsupp_ball (Or.inl hxg)
      have hgrad_χ0 : ∇ (χ : E2 → ℝ) x = 0 := by
        rw [gradient_eq_zero_iff, (χ.eventuallyEq_one_of_mem_ball hx_ball).fderiv_eq]
        exact (hasFDerivAt_const (1 : ℝ) x).fderiv
      rw [hgψ, hgrad_χ0, inner_zero_right]
    · rw [hw0 hxg, inner_zero_left]
  have hmul_eq : (∫ x in (upperHalfPlaneOpens : Set E2), g₂ x * W1p.value ψ x) =
      ∫ x in (upperHalfPlaneOpens : Set E2), g₂ x := by
    refine integral_congr_ae (hψ_val.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxg₂ : x ∈ tsupport g₂
    · have hx_ball : x ∈ Metric.ball (0 : E2) χ.rIn := hsupp_ball (Or.inr hxg₂)
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx_ball), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hxg₂, zero_mul]
  have hint_g₂_eval : (∫ x in (upperHalfPlaneOpens : Set E2), g₂ x) = -1 := by
    dsimp only [g₂, η₂]
    rw [integral_upperHalfPlane_temporalSmear_halfPlaneDirichletWave hO,
      integral_second_deriv_mul_min hb η, hη_b]
  have hp := hw_pair ψ
  change ⟪W1p.gradient w, W1p.gradient ψ⟫ +
    (∫ x in (upperHalfPlaneOpens : Set E2), g₂ x * W1p.value ψ x) = 0 at hp
  linarith [hp, hinner_zero, hmul_eq, hint_g₂_eval]

end DirichletCounterexample

end PDE.CornerDiffraction

end
