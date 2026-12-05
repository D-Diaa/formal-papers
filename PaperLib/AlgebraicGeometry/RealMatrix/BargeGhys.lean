module

public import PaperLib.AlgebraicGeometry.RealMatrix.TubeCover
public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Barge–Ghys Automorphy Cocycle Quasimorphism on `SÕ^∘(2, ρ)`

This module defines the Barge–Ghys automorphy cocycle quasimorphism `Φ_z : SÕ^∘(2, ρ) → ℝ`
associated to each basepoint `z ∈ T_ρ` (`ρ ≥ 1`), proves its exact cocycle law, uniform defect
bound `≤ 1` (hence also `≤ ρ + 3`), and basepoint-independent homogenization
`bargeGhysHomog : SÕ^∘(2, ρ) → ℝ` using `PaperLib.GroupTheory.BoundedCohomology.Quasimorphism`.
It also constructs the lifted `SO(2)` rotation one-parameter subgroup `rotCover : ℝ → SÕ^∘(2, ρ)`
and an explicit index-2 separation witness `negPosFlip ∈ SO(2, ρ)(ℝ) \ SO^∘(2, ρ)`.

## Main declarations

* `RealMatrix.bargeGhysPhi`: the Barge–Ghys automorphy phase function `Φ_z : SÕ^∘(2, ρ) → ℝ`,
  satisfying the exact cocycle identity `RealMatrix.bargeGhysPhi_mul`, uniform basepoint variation
  `RealMatrix.abs_bargeGhysPhi_sub_le_one`, and `Group.IsQuasimorphismWith 1 (bargeGhysPhi z)`.
* `RealMatrix.bargeGhysHomog`: the canonical basepoint-independent homogeneous quasimorphism
  on `SÕ^∘(2, ρ)`, with defect at most `2` and shift `Φ̄(g · z^k) = Φ̄(g) + k` under the central
  `ℤ`-action.
* `RealMatrix.rotSO2Rho`, `RealMatrix.rotCover`: the `SO(2)` rotation one-parameter subgroup
  stabilizing `baseTubeDomain ρ` and its lift to `SÕ^∘(2, ρ)`, satisfying
  `bargeGhysHomog ρ (rotCover ρ (Multiplicative.ofAdd t)) = t` and proving `bargeGhysHomog ρ ≠ 0`.
* `RealMatrix.negPosFlip`, `RealMatrix.so2RhoPos_lt_specialOrthogonalPQ`,
  `RealMatrix.mem_so2RhoPos_or_mul_negPosFlip_mem_so2RhoPos`: explicit separation witness and
  index-2 coset dichotomy for `SO^∘(2, ρ) < SO(2, ρ)(ℝ)`.
-/

@[expose] public section

namespace RealMatrix

open Matrix Complex

/-! ## Barge–Ghys Automorphy Cocycle Quasimorphism -/

section BargeGhys

/-- The Barge–Ghys automorphy phase function `Φ_z : SÕ^∘(2, ρ) → ℝ` at a basepoint `z ∈ T_ρ`,
defined in turns by shifting `g.phase` from `baseTubeDomain ρ` to `z` via the continuous
automorphy phase lift `turnShift`. -/
noncomputable def bargeGhysPhi {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) : ℝ :=
  g.phase + turnShift (automorphyCircle g.val) (baseTubeDomain ρ) z

lemma bargeGhysPhi_def {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) :
    bargeGhysPhi z g = g.phase + turnShift (automorphyCircle g.val) (baseTubeDomain ρ) z := rfl

@[simp] theorem bargeGhysPhi_baseTubeDomain {ρ : ℕ} [NeZero ρ] (g : SO2RhoCover ρ) :
    bargeGhysPhi (baseTubeDomain ρ) g = g.phase := by
  rw [bargeGhysPhi_def, turnShift_self, add_zero]

/-- Exponentiating `2π · Φ_z(g)` recovers the unit-circle automorphy factor `j_z(g) / ‖j_z(g)‖`. -/
theorem circleExp_two_pi_mul_bargeGhysPhi {ρ : ℕ} [NeZero ρ]
    (z : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) :
    Circle.exp (2 * Real.pi * bargeGhysPhi z g) = automorphyCircle g.val z := by
  rw [bargeGhysPhi_def, mul_add, Circle.exp_add, g.exp_phase, circleExp_two_pi_mul_turnShift,
    mul_comm (automorphyCircle g.val z), ← mul_assoc, mul_inv_cancel, one_mul]

@[simp] theorem bargeGhysPhi_one {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    bargeGhysPhi z (1 : SO2RhoCover ρ) = 0 := by
  have heq : automorphyCircle (1 : so2RhoPos ρ) = ContinuousMap.const (TubeDomain2Rho ρ) 1 := by
    ext w; exact congrArg Subtype.val (automorphyCircle_one w)
  rw [bargeGhysPhi_def, so2RhoCover_one_phase, so2RhoCover_one_val, heq, turnShift_const, add_zero]

@[simp] theorem bargeGhysPhi_centerEmbed {ρ : ℕ} [NeZero ρ]
    (z : TubeDomain2Rho ρ) (k : Multiplicative ℤ) :
    bargeGhysPhi z (centerEmbed ρ k) = ((Multiplicative.toAdd k : ℤ) : ℝ) := by
  have heq : automorphyCircle (1 : so2RhoPos ρ) = ContinuousMap.const (TubeDomain2Rho ρ) 1 := by
    ext w; exact congrArg Subtype.val (automorphyCircle_one w)
  rw [bargeGhysPhi_def, centerEmbed_phase, centerEmbed_val, heq, turnShift_const, add_zero]

theorem bargeGhysPhi_mul_centerEmbed {ρ : ℕ} [NeZero ρ]
    (z : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) (k : Multiplicative ℤ) :
    bargeGhysPhi z (g * centerEmbed ρ k) =
      bargeGhysPhi z g + ((Multiplicative.toAdd k : ℤ) : ℝ) := by
  simp only [bargeGhysPhi_def, so2RhoCover_mul_phase, so2RhoCover_mul_val, centerEmbed_phase,
    centerEmbed_val, mul_one, automorphyTwoCocycle_one_right, add_zero]
  ring

/-- Exact automorphy cocycle law: `Φ_z(g₁ g₂) = Φ_{g₂ · z}(g₁) + Φ_z(g₂)`. -/
theorem bargeGhysPhi_mul {ρ : ℕ} [NeZero ρ]
    (z : TubeDomain2Rho ρ) (g₁ g₂ : SO2RhoCover ρ) :
    bargeGhysPhi z (g₁ * g₂) = bargeGhysPhi (g₂.val • z) g₁ + bargeGhysPhi z g₂ := by
  let φ : C(TubeDomain2Rho ρ, TubeDomain2Rho ρ) :=
    ⟨fun w ↦ g₂.val • w, continuous_tubeAction g₂.val⟩
  have hmul : automorphyCircle (g₁.val * g₂.val) =
      ⟨fun w ↦ (automorphyCircle g₁.val).comp φ w * automorphyCircle g₂.val w,
        ((automorphyCircle g₁.val).comp φ).continuous.mul
          (automorphyCircle g₂.val).continuous⟩ := by
    ext w; exact congrArg Subtype.val (automorphyCircle_mul g₁.val g₂.val w)
  rw [bargeGhysPhi_def, so2RhoCover_mul_phase, so2RhoCover_mul_val, hmul, turnShift_mul,
    turnShift_comp]
  simp only [φ, ContinuousMap.coe_mk]
  have hadd := turnShift_add (automorphyCircle g₁.val) (baseTubeDomain ρ)
    (g₂.val • baseTubeDomain ρ) (g₂.val • z)
  rw [automorphyTwoCocycle_def, bargeGhysPhi_def, bargeGhysPhi_def]
  linarith

/-- Uniform basepoint variation bound: `|Φ_{z₁}(g) - Φ_{z₂}(g)| ≤ 1` for all `z₁, z₂ ∈ T_ρ`
and `g ∈ SÕ^∘(2, ρ)`. -/
theorem abs_bargeGhysPhi_sub_le_one {ρ : ℕ} [NeZero ρ]
    (z₁ z₂ : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) :
    |bargeGhysPhi z₁ g - bargeGhysPhi z₂ g| ≤ 1 := by
  have hsub : bargeGhysPhi z₁ g - bargeGhysPhi z₂ g =
      turnShift (automorphyCircle g.val) z₂ z₁ := by
    rw [bargeGhysPhi_def, bargeGhysPhi_def]
    linarith [turnShift_add (automorphyCircle g.val) (baseTubeDomain ρ) z₂ z₁]
  rw [hsub]
  exact abs_turnShift_automorphyCircle_le_one g.val z₂ z₁

/-- Sharp defect bound: for every `z ∈ T_ρ`, `Φ_z` is a `1`-quasimorphism on `SÕ^∘(2, ρ)`. -/
theorem isQuasimorphismWith_one_bargeGhysPhi {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    Group.IsQuasimorphismWith 1 (bargeGhysPhi z) := by
  refine ⟨by norm_num, fun g₁ g₂ ↦ ?_⟩
  rw [bargeGhysPhi_mul]
  have hsub : bargeGhysPhi (g₂.val • z) g₁ + bargeGhysPhi z g₂ - bargeGhysPhi z g₁ -
      bargeGhysPhi z g₂ = bargeGhysPhi (g₂.val • z) g₁ - bargeGhysPhi z g₁ := by ring
  rw [hsub]
  exact abs_bargeGhysPhi_sub_le_one (g₂.val • z) z g₁

/-- For every `z ∈ T_ρ`, `Φ_z` is a `(ρ + 3)`-quasimorphism on `SÕ^∘(2, ρ)`. -/
theorem isQuasimorphismWith_bargeGhysPhi {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    Group.IsQuasimorphismWith ((ρ : ℝ) + 3) (bargeGhysPhi z) :=
  (isQuasimorphismWith_one_bargeGhysPhi z).mono (by linarith [Nat.cast_nonneg (α := ℝ) ρ])

/-- For every `z ∈ T_ρ`, `Φ_z` is a quasimorphism on `SÕ^∘(2, ρ)`. -/
theorem isQuasimorphism_bargeGhysPhi {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    Group.IsQuasimorphism (bargeGhysPhi z) :=
  (isQuasimorphismWith_one_bargeGhysPhi z).isQuasimorphism

/-- The quasimorphism defect of `Φ_z` is at most `1` for every `z ∈ T_ρ`. -/
theorem quasimorphismDefect_bargeGhysPhi_le_one {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    Group.quasimorphismDefect (bargeGhysPhi z) ≤ 1 :=
  ((isQuasimorphism_bargeGhysPhi z).quasimorphismDefect_le_iff zero_le_one).2
    (isQuasimorphismWith_one_bargeGhysPhi z)

/-- The canonical basepoint-independent homogeneous Barge–Ghys quasimorphism
`Φ̄ : SÕ^∘(2, ρ) → ℝ`. -/
noncomputable def bargeGhysHomog (ρ : ℕ) [NeZero ρ] : SO2RhoCover ρ → ℝ :=
  Group.homogenizeQuasimorphism (bargeGhysPhi (baseTubeDomain ρ))

lemma bargeGhysHomog_def (ρ : ℕ) [NeZero ρ] :
    bargeGhysHomog ρ = Group.homogenizeQuasimorphism (bargeGhysPhi (baseTubeDomain ρ)) := rfl

/-- `bargeGhysHomog ρ` is a homogeneous quasimorphism on `SÕ^∘(2, ρ)`. -/
theorem isHomogeneousQuasimorphism_bargeGhysHomog (ρ : ℕ) [NeZero ρ] :
    Group.IsHomogeneousQuasimorphism (bargeGhysHomog ρ) :=
  (isQuasimorphism_bargeGhysPhi
    (baseTubeDomain ρ)).isHomogeneousQuasimorphism_homogenizeQuasimorphism

/-- Basepoint independence: the homogenization of `Φ_z` coincides with `bargeGhysHomog ρ` for
every `z ∈ T_ρ`. -/
theorem homogenizeQuasimorphism_bargeGhysPhi_eq {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    Group.homogenizeQuasimorphism (bargeGhysPhi z) = bargeGhysHomog ρ := by
  symm
  refine ((isQuasimorphism_bargeGhysPhi z).exists_abs_sub_le_iff_eq_homogenizeQuasimorphism
    (isHomogeneousQuasimorphism_bargeGhysHomog ρ)).1 ⟨2, fun g ↦ ?_⟩
  have h1 := (isQuasimorphism_bargeGhysPhi (baseTubeDomain ρ)).abs_homogenizeQuasimorphism_sub_le g
  have h2 := quasimorphismDefect_bargeGhysPhi_le_one (baseTubeDomain ρ)
  have h3 := abs_bargeGhysPhi_sub_le_one (baseTubeDomain ρ) z g
  have heq : bargeGhysHomog ρ g - bargeGhysPhi z g =
      (bargeGhysHomog ρ g - bargeGhysPhi (baseTubeDomain ρ) g) +
        (bargeGhysPhi (baseTubeDomain ρ) g - bargeGhysPhi z g) := by ring
  rw [heq]
  rw [bargeGhysHomog_def]
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform distance bound `|Φ̄(g) - Φ_z(g)| ≤ 1` for every basepoint `z ∈ T_ρ` and
`g ∈ SÕ^∘(2, ρ)`. -/
theorem abs_bargeGhysHomog_sub_bargeGhysPhi_le_one {ρ : ℕ} [NeZero ρ]
    (z : TubeDomain2Rho ρ) (g : SO2RhoCover ρ) :
    |bargeGhysHomog ρ g - bargeGhysPhi z g| ≤ 1 := by
  rw [← homogenizeQuasimorphism_bargeGhysPhi_eq z]
  exact ((isQuasimorphism_bargeGhysPhi z).abs_homogenizeQuasimorphism_sub_le g).trans
    (quasimorphismDefect_bargeGhysPhi_le_one z)

/-- The homogeneous Barge–Ghys quasimorphism has defect at most `2`. -/
theorem quasimorphismDefect_bargeGhysHomog_le_two (ρ : ℕ) [NeZero ρ] :
    Group.quasimorphismDefect (bargeGhysHomog ρ) ≤ 2 := by
  calc Group.quasimorphismDefect (bargeGhysHomog ρ)
      ≤ 2 * Group.quasimorphismDefect (bargeGhysPhi (baseTubeDomain ρ)) :=
        Group.quasimorphismDefect_homogenizeQuasimorphism_le _
    _ ≤ 2 * 1 := by linarith [quasimorphismDefect_bargeGhysPhi_le_one (baseTubeDomain ρ)]
    _ = 2 := mul_one 2

/-- On the central `ℤ`-subgroup, `bargeGhysHomog ρ` is the canonical integer inclusion. -/
@[simp] theorem bargeGhysHomog_centerEmbed (ρ : ℕ) [NeZero ρ] (k : Multiplicative ℤ) :
    bargeGhysHomog ρ (centerEmbed ρ k) = ((Multiplicative.toAdd k : ℤ) : ℝ) := by
  have htend :=
    (isQuasimorphism_bargeGhysPhi (baseTubeDomain ρ)).tendsto_homogenizeQuasimorphism
      (centerEmbed ρ k)
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ bargeGhysPhi (baseTubeDomain ρ) ((centerEmbed ρ k) ^ n) / (n : ℝ))
      Filter.atTop (nhds ((Multiplicative.toAdd k : ℤ) : ℝ)) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only
    rw [← map_pow, bargeGhysPhi_centerEmbed]
    have hcast : ((Multiplicative.toAdd (k ^ n) : ℤ) : ℝ) =
        (n : ℝ) * ((Multiplicative.toAdd k : ℤ) : ℝ) := by simp [toAdd_pow]
    rw [hcast, mul_div_cancel_left₀ _ hn0]
  exact tendsto_nhds_unique htend hconst

/-- Central shift equivariance: `Φ̄(g · z^k) = Φ̄(g) + k`. -/
theorem bargeGhysHomog_mul_centerEmbed {ρ : ℕ} [NeZero ρ]
    (g : SO2RhoCover ρ) (k : Multiplicative ℤ) :
    bargeGhysHomog ρ (g * centerEmbed ρ k) =
      bargeGhysHomog ρ g + ((Multiplicative.toAdd k : ℤ) : ℝ) := by
  rw [(isHomogeneousQuasimorphism_bargeGhysHomog ρ).map_mul_of_commute
    (centerEmbed_commute k g).symm, bargeGhysHomog_centerEmbed]

end BargeGhys

/-! ## Lifted `SO(2)` Rotation Subgroup and Index-2 Separation Witness -/

section RotationsAndSeparation

private lemma castAdd_ne_natAdd' {ρ : ℕ} (i : Fin 2) (j : Fin ρ) :
    Fin.castAdd ρ i ≠ Fin.natAdd 2 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- Planar rotation matrix `[[cos θ, sin θ], [-sin θ, cos θ]] ∈ SO(2)`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
    else (if j = 0 then -Real.sin θ else Real.cos θ)

@[simp] theorem rot2_zero_zero (θ : ℝ) : rot2 θ 0 0 = Real.cos θ := rfl

@[simp] theorem rot2_zero_one (θ : ℝ) : rot2 θ 0 1 = Real.sin θ := rfl

@[simp] theorem rot2_one_zero (θ : ℝ) : rot2 θ 1 0 = -Real.sin θ := rfl

@[simp] theorem rot2_one_one (θ : ℝ) : rot2 θ 1 1 = Real.cos θ := rfl

theorem det_rot2 (θ : ℝ) : (rot2 θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2_zero_zero, rot2_zero_one, rot2_one_zero, rot2_one_one, mul_neg, sub_neg_eq_add]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- Block-diagonal rotation `rot2 θ ⊕ I_ρ` acting on `Fin (2 + ρ) → ℝ`. -/
noncomputable def rotMat (ρ : ℕ) (θ : ℝ) : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases
      (fun i₂ ↦ Fin.addCases (fun j₂ ↦ rot2 θ i₂ j₂) (fun _ ↦ 0) j)
      (fun iρ ↦ Fin.addCases (fun _ ↦ 0) (fun jρ ↦ if iρ = jρ then 1 else 0) j)
      i

@[simp] theorem rotMat_castAdd_castAdd (ρ : ℕ) (θ : ℝ) (i j : Fin 2) :
    rotMat ρ θ (Fin.castAdd ρ i) (Fin.castAdd ρ j) = rot2 θ i j := by
  simp [rotMat]

@[simp] theorem rotMat_castAdd_natAdd (ρ : ℕ) (θ : ℝ) (i : Fin 2) (j : Fin ρ) :
    rotMat ρ θ (Fin.castAdd ρ i) (Fin.natAdd 2 j) = 0 := by
  simp [rotMat]

@[simp] theorem rotMat_natAdd_castAdd (ρ : ℕ) (θ : ℝ) (i : Fin ρ) (j : Fin 2) :
    rotMat ρ θ (Fin.natAdd 2 i) (Fin.castAdd ρ j) = 0 := by
  simp [rotMat]

@[simp] theorem rotMat_natAdd_natAdd (ρ : ℕ) (θ : ℝ) (i j : Fin ρ) :
    rotMat ρ θ (Fin.natAdd 2 i) (Fin.natAdd 2 j) = if i = j then 1 else 0 := by
  simp [rotMat]

theorem rotMat_zero (ρ : ℕ) : rotMat ρ 0 = 1 := by
  ext i j
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
    refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
  · fin_cases i₂ <;> fin_cases j₂ <;> simp
  · simp [castAdd_ne_natAdd']
  · simp [(castAdd_ne_natAdd' j₂ iρ).symm]
  · simp [Matrix.one_apply, Fin.natAdd_inj]

theorem rotMat_mul (ρ : ℕ) (θ₁ θ₂ : ℝ) : rotMat ρ θ₁ * rotMat ρ θ₂ = rotMat ρ (θ₁ + θ₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
    refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
  · simp only [rotMat_castAdd_castAdd, rotMat_castAdd_natAdd, zero_mul, Finset.sum_const_zero,
      add_zero, Fin.sum_univ_two]
    fin_cases i₂ <;> fin_cases j₂ <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp
  · simp
  · simp only [rotMat_natAdd_castAdd, rotMat_castAdd_natAdd, rotMat_natAdd_natAdd, zero_mul,
      Finset.sum_const_zero, zero_add]
    simp

theorem rotMat_transpose (ρ : ℕ) (θ : ℝ) : (rotMat ρ θ)ᵀ = rotMat ρ (-θ) := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
    refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
  · fin_cases i₂ <;> fin_cases j₂ <;> simp
  · simp
  · simp
  · simp [eq_comm]

theorem det_rotMat (ρ : ℕ) (θ : ℝ) : (rotMat ρ θ).det = 1 := by
  let B : Matrix (Fin 2 ⊕ Fin ρ) (Fin 2 ⊕ Fin ρ) ℝ := Matrix.fromBlocks (rot2 θ) 0 0 1
  have hreindex : rotMat ρ θ = Matrix.reindex finSumFinEquiv finSumFinEquiv B := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
      refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
    · simp [B, finSumFinEquiv_symm_apply_castAdd]
    · simp [B, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    · simp [B, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    · simp [B, finSumFinEquiv_symm_apply_natAdd, Matrix.one_apply]
  rw [hreindex, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, det_rot2, Matrix.det_one,
    mul_one]

/-- `rotMat ρ θ` bundled as an invertible matrix in `GL (Fin (2 + ρ)) ℝ`. -/
noncomputable def rotGL (ρ : ℕ) (θ : ℝ) : GL (Fin (2 + ρ)) ℝ :=
  ⟨rotMat ρ θ, rotMat ρ (-θ), by rw [rotMat_mul, add_neg_cancel, rotMat_zero],
    by rw [rotMat_mul, neg_add_cancel, rotMat_zero]⟩

@[simp] theorem coe_rotGL (ρ : ℕ) (θ : ℝ) :
    (rotGL ρ θ : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) = rotMat ρ θ := rfl

theorem rotGL_mem_specialOrthogonalPQ (ρ : ℕ) (θ : ℝ) :
    rotGL ρ θ ∈ specialOrthogonalPQ 2 ρ := by
  rw [mem_specialOrthogonalPQ_iff]
  refine ⟨?_, by simp [det_rotMat]⟩
  have hcomm : Matrix.diagonal (signatureDiagWeights 2 ρ) * rotMat ρ θ =
      rotMat ρ θ * Matrix.diagonal (signatureDiagWeights 2 ρ) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
      refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
    · simp
    · simp
    · simp
    · by_cases h : iρ = jρ <;> simp [h]
  calc (rotMat ρ θ)ᵀ * Matrix.diagonal (signatureDiagWeights 2 ρ) * rotMat ρ θ
      = rotMat ρ (-θ) * (rotMat ρ θ * Matrix.diagonal (signatureDiagWeights 2 ρ)) := by
        rw [rotMat_transpose, Matrix.mul_assoc, hcomm]
    _ = (rotMat ρ (-θ) * rotMat ρ θ) * Matrix.diagonal (signatureDiagWeights 2 ρ) := by
        rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (signatureDiagWeights 2 ρ) := by
        rw [rotMat_mul, neg_add_cancel, rotMat_zero, Matrix.one_mul]

theorem rotGL_mem_so2RhoPos (ρ : ℕ) (θ : ℝ) : rotGL ρ θ ∈ so2RhoPos ρ := by
  rw [mem_so2RhoPos_iff]
  refine ⟨rotGL_mem_specialOrthogonalPQ ρ θ, ?_⟩
  have hpos : posBlock ρ (rotGL ρ θ) = rot2 θ := by
    ext i j; simp
  rw [hpos, det_rot2]
  exact zero_lt_one

/-- The `SO(2)` rotation one-parameter subgroup `Multiplicative ℝ →* SO^∘(2, ρ)`. -/
noncomputable def rotSO2Rho (ρ : ℕ) : Multiplicative ℝ →* so2RhoPos ρ where
  toFun t := ⟨rotGL ρ (Multiplicative.toAdd t), rotGL_mem_so2RhoPos ρ (Multiplicative.toAdd t)⟩
  map_one' := Subtype.ext (Units.ext (rotMat_zero ρ))
  map_mul' _ _ := Subtype.ext (Units.ext (rotMat_mul ρ _ _).symm)

@[simp] theorem coe_rotSO2Rho (ρ : ℕ) (t : Multiplicative ℝ) :
    (((rotSO2Rho ρ t : so2RhoPos ρ) : GL (Fin (2 + ρ)) ℝ) :
      Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) = rotMat ρ (Multiplicative.toAdd t) := rfl

theorem periodAction_rotSO2Rho_baseTubeDomain {ρ : ℕ} [NeZero ρ] (θ : ℝ) :
    periodAction ρ (rotSO2Rho ρ (Multiplicative.ofAdd θ))
      (tubeToPeriod ρ (baseTubeDomain ρ).1) =
      Complex.exp ((θ : ℂ) * Complex.I) • tubeToPeriod ρ (baseTubeDomain ρ).1 := by
  ext i
  rw [periodAction_def, coe_rotSO2Rho, toAdd_ofAdd, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
    tubeToPeriod_baseTubeDomain]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i
  · simp only [Fin.addCases_left, Fin.addCases_right, rotMat_castAdd_castAdd,
      rotMat_castAdd_natAdd, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_two]
    fin_cases i₂
    · simp [Complex.exp_mul_I]
    · simp only [Fin.mk_one, Fin.isValue, rot2_one_zero, Complex.ofReal_neg, Complex.ofReal_sin,
        ↓reduceIte, mul_one, rot2_one_one, Complex.ofReal_cos, one_ne_zero, Complex.exp_mul_I]
      rw [add_mul, mul_assoc, Complex.I_mul_I]
      ring
  · simp

/-- Every rotation `rotSO2Rho ρ θ` has automorphy factor `exp(i θ)` at `baseTubeDomain ρ`. -/
theorem automorphyCocycle_rotSO2Rho_baseTubeDomain {ρ : ℕ} [NeZero ρ] (θ : ℝ) :
    (automorphyCocycle (rotSO2Rho ρ (Multiplicative.ofAdd θ)) (baseTubeDomain ρ) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  change indefiniteBilinC 2 ρ
      (periodAction ρ (rotSO2Rho ρ (Multiplicative.ofAdd θ))
        (tubeToPeriod ρ (baseTubeDomain ρ).1))
      (isotropicW0 ρ) = _
  rw [periodAction_rotSO2Rho_baseTubeDomain,
    indefiniteBilinC_smul_left, indefiniteBilinC_tubeToPeriod_isotropicW0, mul_one]

/-- Every rotation `rotSO2Rho ρ θ` fixes the basepoint `baseTubeDomain ρ`. -/
@[simp] theorem rotSO2Rho_smul_baseTubeDomain {ρ : ℕ} [NeZero ρ] (θ : ℝ) :
    rotSO2Rho ρ (Multiplicative.ofAdd θ) • baseTubeDomain ρ = baseTubeDomain ρ := by
  apply Subtype.ext
  apply tubeToPeriod_injective ρ
  rw [smul_tubeDomain_eq, tubeToPeriod_tubeAction, periodAction_rotSO2Rho_baseTubeDomain,
    automorphyCocycle_rotSO2Rho_baseTubeDomain, smul_smul,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

/-- The lifted `SO(2)` rotation one-parameter subgroup `Multiplicative ℝ →* SÕ^∘(2, ρ)`
sending `t ↦ (rotSO2Rho(2π t), t)`. -/
noncomputable def rotCover (ρ : ℕ) [NeZero ρ] : Multiplicative ℝ →* SO2RhoCover ρ where
  toFun t := ⟨rotSO2Rho ρ (Multiplicative.ofAdd (2 * Real.pi * Multiplicative.toAdd t)),
    Multiplicative.toAdd t, by
      apply Subtype.ext
      rw [Circle.coe_exp, automorphyCircle_apply, circleUnit_coe]
      have hauto :=
        automorphyCocycle_rotSO2Rho_baseTubeDomain (ρ := ρ)
          (2 * Real.pi * Multiplicative.toAdd t)
      have hnorm : ‖Complex.exp (((2 * Real.pi * Multiplicative.toAdd t : ℝ) : ℂ) *
          Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hauto, hnorm]
      simp [Complex.ofReal_mul]⟩
  map_one' := by
    refine SO2RhoCover.ext ?_ rfl
    simp [toAdd_one]
  map_mul' a b := by
    refine SO2RhoCover.ext ?_ ?_
    · simp only [so2RhoCover_mul_val, toAdd_mul, mul_add]
      rw [ofAdd_add, map_mul]
    · simp only [so2RhoCover_mul_phase, toAdd_mul, automorphyTwoCocycle_def,
        rotSO2Rho_smul_baseTubeDomain, turnShift_self, add_zero]

@[simp] theorem rotCover_val (ρ : ℕ) [NeZero ρ] (t : Multiplicative ℝ) :
    (rotCover ρ t).val =
      rotSO2Rho ρ (Multiplicative.ofAdd (2 * Real.pi * Multiplicative.toAdd t)) := rfl

@[simp] theorem rotCover_phase (ρ : ℕ) [NeZero ρ] (t : Multiplicative ℝ) :
    (rotCover ρ t).phase = Multiplicative.toAdd t := rfl

/-- At integer turns `k : ℤ`, `rotCover ρ` agrees with the central inclusion `centerEmbed ρ`. -/
theorem rotCover_int (ρ : ℕ) [NeZero ρ] (k : ℤ) :
    rotCover ρ (Multiplicative.ofAdd (k : ℝ)) = centerEmbed ρ (Multiplicative.ofAdd k) := by
  refine SO2RhoCover.ext ?_ (by simp)
  apply Subtype.ext
  apply Units.ext
  simp only [rotCover_val, centerEmbed_val, OneMemClass.coe_one, Units.val_one, coe_rotSO2Rho,
    toAdd_ofAdd]
  ext i j
  have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi 0 k
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi 0 k
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i <;>
    refine Fin.addCases (fun j₂ ↦ ?_) (fun jρ ↦ ?_) j
  · fin_cases i₂ <;> fin_cases j₂ <;> simp [hcos, hsin]
  · simp [castAdd_ne_natAdd']
  · simp [(castAdd_ne_natAdd' j₂ iρ).symm]
  · simp [Matrix.one_apply, Fin.natAdd_inj]

theorem bargeGhysPhi_baseTubeDomain_rotCover (ρ : ℕ) [NeZero ρ] (t : ℝ) :
    bargeGhysPhi (baseTubeDomain ρ) (rotCover ρ (Multiplicative.ofAdd t)) = t := by
  simp

/-- On the lifted `SO(2)` rotation subgroup, `bargeGhysHomog ρ` evaluates exactly to the
rotation turn parameter `t`. -/
@[simp] theorem bargeGhysHomog_rotCover (ρ : ℕ) [NeZero ρ] (t : ℝ) :
    bargeGhysHomog ρ (rotCover ρ (Multiplicative.ofAdd t)) = t := by
  have htend :=
    (isQuasimorphism_bargeGhysPhi (baseTubeDomain ρ)).tendsto_homogenizeQuasimorphism
      (rotCover ρ (Multiplicative.ofAdd t))
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦
        bargeGhysPhi (baseTubeDomain ρ) ((rotCover ρ (Multiplicative.ofAdd t)) ^ n) / (n : ℝ))
      Filter.atTop (nhds t) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, bargeGhysPhi_baseTubeDomain_rotCover,
      mul_div_cancel_left₀ _ hn0]
  exact tendsto_nhds_unique htend hconst

/-- `bargeGhysHomog ρ` is nontrivial (nonzero) for every `ρ ≥ 1`. -/
theorem bargeGhysHomog_ne_zero (ρ : ℕ) [NeZero ρ] : bargeGhysHomog ρ ≠ 0 := by
  intro h
  have h1 := congrFun h (centerEmbed ρ (Multiplicative.ofAdd 1))
  simp at h1

/-- Diagonal sign vector `(-1, 1, -1, 1, …, 1)` flipping one positive and one negative
coordinate in signature `(2, ρ)` (`ρ ≥ 1`). -/
def negPosFlipDiag (ρ : ℕ) [NeZero ρ] : Fin (2 + ρ) → ℝ :=
  Fin.addCases (fun i : Fin 2 ↦ if i = 0 then -1 else 1)
    (fun j : Fin ρ ↦ if j = 0 then -1 else 1)

private lemma negPosFlipDiag_sq (ρ : ℕ) [NeZero ρ] (i : Fin (2 + ρ)) :
    negPosFlipDiag ρ i * negPosFlipDiag ρ i = 1 := by
  refine Fin.addCases (fun i₂ ↦ ?_) (fun iρ ↦ ?_) i
  · fin_cases i₂ <;> simp [negPosFlipDiag]
  · by_cases h : iρ = 0 <;> simp [negPosFlipDiag, h]

/-- Explicit involution `diag(-1, 1, -1, 1, …, 1) ∈ SO(2, ρ)(ℝ) \ SO^∘(2, ρ)` witnessing that
`SO^∘(2, ρ)` is a proper index-2 subgroup of `SO(2, ρ)(ℝ)` for every `ρ ≥ 1`. -/
noncomputable def negPosFlip (ρ : ℕ) [NeZero ρ] : GL (Fin (2 + ρ)) ℝ :=
  ⟨Matrix.diagonal (negPosFlipDiag ρ), Matrix.diagonal (negPosFlipDiag ρ),
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j <;>
        simp [hij, Matrix.one_apply, negPosFlipDiag_sq],
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j <;>
        simp [hij, Matrix.one_apply, negPosFlipDiag_sq]⟩

@[simp] theorem coe_negPosFlip (ρ : ℕ) [NeZero ρ] :
    (negPosFlip ρ : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) =
      Matrix.diagonal (negPosFlipDiag ρ) := rfl

theorem negPosFlip_mem_specialOrthogonalPQ (ρ : ℕ) [NeZero ρ] :
    negPosFlip ρ ∈ specialOrthogonalPQ 2 ρ := by
  rw [mem_specialOrthogonalPQ_iff]
  refine ⟨?_, ?_⟩
  · simp only [coe_negPosFlip, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    calc negPosFlipDiag ρ i * signatureDiagWeights 2 ρ i * negPosFlipDiag ρ i
        = (negPosFlipDiag ρ i * negPosFlipDiag ρ i) * signatureDiagWeights 2 ρ i := by ring
      _ = signatureDiagWeights 2 ρ i := by rw [negPosFlipDiag_sq, one_mul]
  · rw [coe_negPosFlip, Matrix.det_diagonal, Fin.prod_univ_add, Fin.prod_univ_two]
    have hpos : negPosFlipDiag ρ (Fin.castAdd ρ 0) * negPosFlipDiag ρ (Fin.castAdd ρ 1) = -1 := by
      simp [negPosFlipDiag]
    have hneg : ∏ j : Fin ρ, negPosFlipDiag ρ (Fin.natAdd 2 j) = -1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
      have hrest : ∏ j ∈ Finset.univ.erase (0 : Fin ρ),
          negPosFlipDiag ρ (Fin.natAdd 2 j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [negPosFlipDiag, (Finset.mem_erase.1 hj).1]
      rw [hrest, mul_one]
      simp [negPosFlipDiag]
    rw [hpos, hneg]
    norm_num

theorem det_posBlock_negPosFlip (ρ : ℕ) [NeZero ρ] :
    (posBlock ρ (negPosFlip ρ)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [negPosFlipDiag]

theorem negPosFlip_not_mem_so2RhoPos (ρ : ℕ) [NeZero ρ] :
    negPosFlip ρ ∉ so2RhoPos ρ := by
  rw [mem_so2RhoPos_iff, det_posBlock_negPosFlip]
  rintro ⟨_, h⟩
  linarith

/-- For every `ρ ≥ 1`, `SO^∘(2, ρ)` is a strict subgroup of `SO(2, ρ)(ℝ)`. -/
theorem so2RhoPos_lt_specialOrthogonalPQ (ρ : ℕ) [NeZero ρ] :
    so2RhoPos ρ < specialOrthogonalPQ 2 ρ := by
  refine lt_of_le_of_ne (fun _ hg ↦ hg.1) fun h ↦ negPosFlip_not_mem_so2RhoPos ρ ?_
  rw [h]
  exact negPosFlip_mem_specialOrthogonalPQ ρ

/-- Index-2 dichotomy: every element `g ∈ SO(2, ρ)(ℝ)` lies either in `SO^∘(2, ρ)` or in the
coset `SO^∘(2, ρ) · negPosFlip ρ`. -/
theorem mem_so2RhoPos_or_mul_negPosFlip_mem_so2RhoPos {ρ : ℕ} [NeZero ρ]
    {g : GL (Fin (2 + ρ)) ℝ} (hg : g ∈ specialOrthogonalPQ 2 ρ) :
    g ∈ so2RhoPos ρ ∨ g * negPosFlip ρ ∈ so2RhoPos ρ := by
  have hsq := one_le_sq_det_posBlock_of_mem hg
  by_cases hpos : 0 < (posBlock ρ g).det
  · exact Or.inl ⟨hg, hpos⟩
  · right
    have hneg : (posBlock ρ g).det < 0 := by nlinarith
    have hmul : g * negPosFlip ρ ∈ specialOrthogonalPQ 2 ρ :=
      mul_mem hg (negPosFlip_mem_specialOrthogonalPQ ρ)
    have hdet : (posBlock ρ ((g * negPosFlip ρ : GL (Fin (2 + ρ)) ℝ) :
        Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det = -(posBlock ρ g).det := by
      have hblock : posBlock ρ ((g * negPosFlip ρ : GL (Fin (2 + ρ)) ℝ) :
          Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) =
          posBlock ρ g * posBlock ρ (negPosFlip ρ) := by
        ext i j
        simp only [posBlock_apply, Units.val_mul, coe_negPosFlip]
        rw [Matrix.mul_diagonal]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, posBlock_apply]
        fin_cases j <;> simp [negPosFlipDiag]
      rw [hblock, Matrix.det_mul, det_posBlock_negPosFlip, mul_neg_one]
    exact ⟨hmul, by linarith⟩

end RotationsAndSeparation

end RealMatrix
