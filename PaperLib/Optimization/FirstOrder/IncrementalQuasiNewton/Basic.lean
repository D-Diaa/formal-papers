module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Convex.Strong

/-!
# Incremental Quasi-Newton (IQN): Quadratic Model, Exact SMW Inverse, and State Invariants

Reusable matrix-algebraic and algorithmic foundations for the Incremental Quasi-Newton (IQN)
method over finite index types `ι` (`[Fintype ι] [DecidableEq ι]`) and finite-sum sizes `m : ℕ`:

* **Aggregate quadratic model & exact minimizer**: `Optimization.iqnQuadraticModel` models the
  average second-order Taylor approximation around stored iterates `z i` with gradients `v i` and
  Hessian approximations `B i`, and `Optimization.iqnStepVector` computes its closed-form exact
  unique global minimizer whenever `0 < m` and each `B i` is positive definite.
* **Two-stage Sherman–Morrison–Woodbury inverse update**: `Optimization.iqnInvUpdateStage1` and
  `Optimization.iqnInvUpdate` update `(∑ i, B i)⁻¹` in two rank-one stages when one component
  `B i₀` undergoes an undamped or modified BFGS update `Optimization.bfgsUpdate`, with strict
  denominator positivity and exact inverse coincidence proved via `Matrix.inv_add_vecMulVec` from
  `TauCeti.LinearAlgebra.Matrix.SchurComplement`.
* **IQN algorithm state & invariants**: `Optimization.IQNState` tracks the iterate `ω`, component
  memories `(z, v, B)`, and cached aggregates `(BsumInv, u, g)` with initialization
  `IQNState.init`, general single-step transition `IQNState.stepWith`, and standard/override step
  `IQNState.step`, preserving `u = ∑ i, B i *ᵥ z i`, `g = ∑ i, v i`, `∀ i, (B i).PosDef`,
  `BsumInv = (∑ i, B i)⁻¹`, and `(∑ i, B i)⁻¹ *ᵥ (u - g) = iqnStepVector z v B`.
* **Concrete witnesses**: `Optimization.exists_finTwo_iqnStep_and_smw_witness` (`m = 2`,
  `ι = Fin 2`, non-identity `B₀`) and `Optimization.iqnInvUpdate_plus_sign_counterexample_finOne`
  (`m = 1`, `ι = Fin 1`, showing that flipping `-` to `+` in Stage 1 produces `-3 ≠ 1`).

## Main declarations

* `Optimization.iqnQuadraticModel`, `Optimization.iqnStepVector`,
  `Optimization.posDef_sum_of_posDef`, `Optimization.mulVec_iqnStepVector`,
  `Optimization.iqnQuadraticModel_eq_add_quad`, `Optimization.iqnStepVector_isMinOn`,
  `Optimization.iqnStepVector_lt_of_ne`, `Optimization.iqnStepVector_eq_of_isMinOn`,
  `Optimization.iqnStepVector_isMinOn_iff`.
* `Optimization.iqnInvUpdateStage1`, `Optimization.iqnInvUpdate`,
  `Optimization.isSymm_iqnInvUpdateStage1`, `Optimization.isSymm_iqnInvUpdate`,
  `Optimization.sum_sub_posSemidef_of_posDef`, `Optimization.iqnInvUpdateStage1_den_pos`,
  `Optimization.iqnInvUpdateStage1_eq_inv`, `Optimization.posDef_iqnInvUpdateStage1`,
  `Optimization.iqnInvUpdate_den_pos`, `Optimization.posDef_sub_add_bfgsUpdate`,
  `Optimization.iqnInvUpdate_eq_inv`, `Optimization.posDef_iqnInvUpdate`.
* `Optimization.IQNState`, `Optimization.IQNState.init`, `Optimization.IQNState.stepWith`,
  `Optimization.IQNState.step`, `Optimization.IQNState.init_invariants`,
  `Optimization.IQNState.stepWith_invariants`, `Optimization.IQNState.step_invariants`,
  `Optimization.IQNState.step_ω_eq_iqnStepVector`.
* `Optimization.exists_finTwo_iqnStep_and_smw_witness`,
  `Optimization.iqnInvUpdate_plus_sign_counterexample_finOne`.
-/

@[expose] public section

open Matrix

namespace Optimization

private lemma quad_pos_iqn {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx

private lemma quad_nonneg_iqn {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x

private lemma isUnit_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) : IsUnit H :=
  (isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hH.det_pos.ne')

private lemma isSymm_of_posDef {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.PosDef) : H.IsSymm :=
  hH.isHermitian.isSymm

/-! ### IQN Quadratic Model and Exact Minimizer -/

section ModelAndStep

/-- Positive definiteness of a nonempty finite sum of positive definite matrices. -/
theorem posDef_sum_of_posDef {ι : Type*} {m : ℕ} (hm : 0 < m) {B : Fin m → Matrix ι ι ℝ}
    (hB : ∀ i : Fin m, (B i).PosDef) : (∑ i : Fin m, B i).PosDef :=
  Matrix.posDef_sum ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ hB i

section Model

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- Aggregate **IQN quadratic surrogate model**:
`(1 / m) * ∑ i, (fVal i + v i ⬝ᵥ (ω - z i) + (1 / 2) * (ω - z i) ⬝ᵥ (B i *ᵥ (ω - z i)))`. -/
noncomputable def iqnQuadraticModel (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    (B : Fin m → Matrix ι ι ℝ) (ω : ι → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    (fVal i + v i ⬝ᵥ (ω - z i) + (1 / 2 : ℝ) * ((ω - z i) ⬝ᵥ (B i *ᵥ (ω - z i))))

/-- Definitional unfolding of `Optimization.iqnQuadraticModel`. -/
theorem iqnQuadraticModel_def (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    (B : Fin m → Matrix ι ι ℝ) (ω : ι → ℝ) :
    iqnQuadraticModel fVal z v B ω =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        (fVal i + v i ⬝ᵥ (ω - z i) + (1 / 2 : ℝ) * ((ω - z i) ⬝ᵥ (B i *ᵥ (ω - z i)))) := rfl

@[simp]
theorem iqnQuadraticModel_zero (fVal : Fin 0 → ℝ) (z v : Fin 0 → ι → ℝ)
    (B : Fin 0 → Matrix ι ι ℝ) (ω : ι → ℝ) :
    iqnQuadraticModel fVal z v B ω = 0 := by
  simp [iqnQuadraticModel_def]

section StepVector

variable [DecidableEq ι]

/-- Closed-form **IQN step vector** minimizing the aggregate quadratic model:
`(∑ i, B i)⁻¹ *ᵥ (∑ i, B i *ᵥ z i - ∑ i, v i)`. -/
noncomputable def iqnStepVector (z v : Fin m → ι → ℝ) (B : Fin m → Matrix ι ι ℝ) : ι → ℝ :=
  (∑ i : Fin m, B i)⁻¹ *ᵥ (∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i)

/-- Definitional unfolding of `Optimization.iqnStepVector`. -/
theorem iqnStepVector_def (z v : Fin m → ι → ℝ) (B : Fin m → Matrix ι ι ℝ) :
    iqnStepVector z v B =
      (∑ i : Fin m, B i)⁻¹ *ᵥ (∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i) := rfl

@[simp, grind =]
theorem iqnStepVector_apply (z v : Fin m → ι → ℝ) (B : Fin m → Matrix ι ι ℝ) (j : ι) :
    iqnStepVector z v B j =
      ((∑ i : Fin m, B i)⁻¹ *ᵥ (∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i)) j := rfl

/-- Left-multiplying `Optimization.iqnStepVector` by `∑ i, B i` recovers
`∑ i, B i *ᵥ z i - ∑ i, v i` whenever `(∑ i, B i).det` is a unit. -/
theorem mulVec_iqnStepVector_of_isUnit {z v : Fin m → ι → ℝ} {B : Fin m → Matrix ι ι ℝ}
    (hdet : IsUnit (∑ i : Fin m, B i).det) :
    (∑ i : Fin m, B i) *ᵥ iqnStepVector z v B = ∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i := by
  rw [iqnStepVector_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Left-multiplying `Optimization.iqnStepVector` by `∑ i, B i` recovers
`∑ i, B i *ᵥ z i - ∑ i, v i` when `0 < m` and each `B i` is positive definite. -/
theorem mulVec_iqnStepVector (hm : 0 < m) {z v : Fin m → ι → ℝ} {B : Fin m → Matrix ι ι ℝ}
    (hB : ∀ i : Fin m, (B i).PosDef) :
    (∑ i : Fin m, B i) *ᵥ iqnStepVector z v B = ∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i :=
  mulVec_iqnStepVector_of_isUnit (isUnit_iff_ne_zero.mpr (posDef_sum_of_posDef hm hB).det_pos.ne')

/-- Exact quadratic expansion of `Optimization.iqnQuadraticModel` around
`Optimization.iqnStepVector` when all `B i` are symmetric and `∑ i, B i` is invertible. -/
theorem iqnQuadraticModel_eq_add_quad (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    {B : Fin m → Matrix ι ι ℝ} (hSym : ∀ i : Fin m, (B i).IsSymm)
    (hdet : IsUnit (∑ i : Fin m, B i).det) (ω : ι → ℝ) :
    iqnQuadraticModel fVal z v B ω =
      iqnQuadraticModel fVal z v B (iqnStepVector z v B) +
        (1 / (2 * (m : ℝ))) *
          ((ω - iqnStepVector z v B) ⬝ᵥ
            ((∑ i : Fin m, B i) *ᵥ (ω - iqnStepVector z v B))) := by
  set ωs : ι → ℝ := iqnStepVector z v B
  set d : ι → ℝ := ω - ωs
  have hstep : (∑ i : Fin m, B i) *ᵥ ωs = ∑ i : Fin m, B i *ᵥ z i - ∑ i : Fin m, v i :=
    mulVec_iqnStepVector_of_isUnit hdet
  have hlin : ∑ i : Fin m, (v i + B i *ᵥ (ωs - z i)) = 0 := by
    calc ∑ i : Fin m, (v i + B i *ᵥ (ωs - z i))
        = ∑ i : Fin m, v i + ∑ i : Fin m, (B i *ᵥ ωs - B i *ᵥ z i) := by
          rw [Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ mulVec_sub _ _ _
      _ = ∑ i : Fin m, v i + ((∑ i : Fin m, B i) *ᵥ ωs - ∑ i : Fin m, B i *ᵥ z i) := by
          rw [Finset.sum_sub_distrib, sum_mulVec]
      _ = 0 := by rw [hstep]; abel
  have hterm : ∀ i : Fin m,
      fVal i + v i ⬝ᵥ (ω - z i) + (1 / 2 : ℝ) * ((ω - z i) ⬝ᵥ (B i *ᵥ (ω - z i))) =
        (fVal i + v i ⬝ᵥ (ωs - z i) + (1 / 2 : ℝ) * ((ωs - z i) ⬝ᵥ (B i *ᵥ (ωs - z i)))) +
          (v i + B i *ᵥ (ωs - z i)) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (B i *ᵥ d)) := by
    intro i
    have hsplit : ω - z i = (ωs - z i) + d := by simp only [d]; abel
    have hsym_i : (ωs - z i) ⬝ᵥ (B i *ᵥ d) = d ⬝ᵥ (B i *ᵥ (ωs - z i)) := by
      rw [dotProduct_comm, ← (hSym i).dotProduct_mulVec_comm, dotProduct_comm]
    rw [hsplit, dotProduct_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      add_dotProduct, hsym_i, dotProduct_comm (B i *ᵥ (ωs - z i)) d]
    ring
  rw [iqnQuadraticModel_def, iqnQuadraticModel_def]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hlin_sum : (∑ i : Fin m, (v i + B i *ᵥ (ωs - z i)) ⬝ᵥ d) = 0 := by
    rw [← sum_dotProduct, hlin, zero_dotProduct]
  have hquad_sum :
      (∑ i : Fin m, (1 / 2 : ℝ) * (d ⬝ᵥ (B i *ᵥ d))) =
        (1 / 2 : ℝ) * (d ⬝ᵥ ((∑ i : Fin m, B i) *ᵥ d)) := by
    rw [← Finset.mul_sum, sum_mulVec, dotProduct_sum]
  rw [hlin_sum, add_zero, hquad_sum, mul_add]
  congr 1; ring

/-- **Global optimality of the IQN step**: for `0 < m` and positive definite `B i`,
`Optimization.iqnStepVector z v B` minimizes `Optimization.iqnQuadraticModel fVal z v B` over
`Set.univ`. -/
theorem iqnStepVector_isMinOn (hm : 0 < m) (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    {B : Fin m → Matrix ι ι ℝ} (hB : ∀ i : Fin m, (B i).PosDef) :
    IsMinOn (iqnQuadraticModel fVal z v B) Set.univ (iqnStepVector z v B) := by
  intro ω _
  change iqnQuadraticModel fVal z v B (iqnStepVector z v B) ≤ iqnQuadraticModel fVal z v B ω
  have hsum : (∑ i : Fin m, B i).PosDef := posDef_sum_of_posDef hm hB
  rw [iqnQuadraticModel_eq_add_quad fVal z v (fun i ↦ isSymm_of_posDef (hB i))
    (isUnit_iff_ne_zero.mpr hsum.det_pos.ne') ω]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnn : 0 ≤ (1 / (2 * (m : ℝ))) *
      ((ω - iqnStepVector z v B) ⬝ᵥ ((∑ i : Fin m, B i) *ᵥ (ω - iqnStepVector z v B))) :=
    mul_nonneg (one_div_nonneg.mpr (by positivity))
      (quad_nonneg_iqn hsum.posSemidef (ω - iqnStepVector z v B))
  linarith

/-- **Strict uniqueness of the IQN minimizer**: every `ω ≠ iqnStepVector z v B` gives a strictly
larger objective value in `Optimization.iqnQuadraticModel`. -/
theorem iqnStepVector_lt_of_ne (hm : 0 < m) (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    {B : Fin m → Matrix ι ι ℝ} (hB : ∀ i : Fin m, (B i).PosDef)
    {ω : ι → ℝ} (hω : ω ≠ iqnStepVector z v B) :
    iqnQuadraticModel fVal z v B (iqnStepVector z v B) < iqnQuadraticModel fVal z v B ω := by
  have hsum : (∑ i : Fin m, B i).PosDef := posDef_sum_of_posDef hm hB
  rw [iqnQuadraticModel_eq_add_quad fVal z v (fun i ↦ isSymm_of_posDef (hB i))
    (isUnit_iff_ne_zero.mpr hsum.det_pos.ne') ω]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < (1 / (2 * (m : ℝ))) *
      ((ω - iqnStepVector z v B) ⬝ᵥ ((∑ i : Fin m, B i) *ᵥ (ω - iqnStepVector z v B))) :=
    mul_pos (one_div_pos.mpr (by positivity))
      (quad_pos_iqn hsum (sub_ne_zero.mpr hω))
  linarith

/-- Any global minimizer of `Optimization.iqnQuadraticModel` equals
`Optimization.iqnStepVector z v B` when `0 < m` and each `B i` is positive definite. -/
theorem iqnStepVector_eq_of_isMinOn (hm : 0 < m) (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    {B : Fin m → Matrix ι ι ℝ} (hB : ∀ i : Fin m, (B i).PosDef) {ω : ι → ℝ}
    (hmin : IsMinOn (iqnQuadraticModel fVal z v B) Set.univ ω) :
    ω = iqnStepVector z v B := by
  by_contra hne
  have hlt := iqnStepVector_lt_of_ne hm fVal z v hB hne
  have hle : iqnQuadraticModel fVal z v B ω ≤ iqnQuadraticModel fVal z v B (iqnStepVector z v B) :=
    hmin (Set.mem_univ _)
  linarith

/-- Characterization of global minimizers of `Optimization.iqnQuadraticModel`. -/
theorem iqnStepVector_isMinOn_iff (hm : 0 < m) (fVal : Fin m → ℝ) (z v : Fin m → ι → ℝ)
    {B : Fin m → Matrix ι ι ℝ} (hB : ∀ i : Fin m, (B i).PosDef) (ω : ι → ℝ) :
    IsMinOn (iqnQuadraticModel fVal z v B) Set.univ ω ↔ ω = iqnStepVector z v B :=
  ⟨iqnStepVector_eq_of_isMinOn hm fVal z v hB,
    fun hω ↦ hω ▸ iqnStepVector_isMinOn hm fVal z v hB⟩

end StepVector

end Model

end ModelAndStep

/-! ### Two-Stage Sherman–Morrison–Woodbury Inverse Update -/

section SMW

/-- Removing any single summand from a finite sum of positive definite matrices leaves a positive
semidefinite remainder: `(∑ i, B i - B i₀).PosSemidef`. -/
theorem sum_sub_posSemidef_of_posDef {ι : Type*} {m : ℕ} {B : Fin m → Matrix ι ι ℝ}
    (hB : ∀ i : Fin m, (B i).PosDef) (i₀ : Fin m) :
    (∑ i : Fin m, B i - B i₀).PosSemidef := by
  classical
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]
  exact Finset.sum_induction (fun i ↦ B i) Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero (fun i _ ↦ (hB i).posSemidef)

section SMWDefs

variable {ι : Type*} [Fintype ι]

/-- Stage 1 of the **two-stage Sherman–Morrison–Woodbury inverse update** (inverting
`Bsum + (1 / (y ⬝ᵥ s)) • vecMulVec y y` from `BsumInv = Bsum⁻¹`):
`U = BsumInv - (1 / (y ⬝ᵥ s + y ⬝ᵥ (BsumInv *ᵥ y))) • vecMulVec (BsumInv *ᵥ y) (y ᵥ* BsumInv)`. -/
noncomputable def iqnInvUpdateStage1 (BsumInv : Matrix ι ι ℝ) (s y : ι → ℝ) : Matrix ι ι ℝ :=
  BsumInv -
    (1 / (y ⬝ᵥ s + y ⬝ᵥ (BsumInv *ᵥ y))) • Matrix.vecMulVec (BsumInv *ᵥ y) (y ᵥ* BsumInv)

/-- Definitional unfolding of `Optimization.iqnInvUpdateStage1`. -/
theorem iqnInvUpdateStage1_def (BsumInv : Matrix ι ι ℝ) (s y : ι → ℝ) :
    iqnInvUpdateStage1 BsumInv s y =
      BsumInv -
        (1 / (y ⬝ᵥ s + y ⬝ᵥ (BsumInv *ᵥ y))) •
          Matrix.vecMulVec (BsumInv *ᵥ y) (y ᵥ* BsumInv) := rfl

@[simp, grind =]
theorem iqnInvUpdateStage1_apply (BsumInv : Matrix ι ι ℝ) (s y : ι → ℝ) (i j : ι) :
    iqnInvUpdateStage1 BsumInv s y i j =
      BsumInv i j -
        (1 / (y ⬝ᵥ s + y ⬝ᵥ (BsumInv *ᵥ y))) * ((BsumInv *ᵥ y) i * (y ᵥ* BsumInv) j) := rfl

/-- Full **two-stage Sherman–Morrison–Woodbury inverse update** for IQN, updating `BsumInv` when
replacing `B` by `bfgsUpdate B s y`:
`U + (1 / (s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s)))) • vecMulVec (U *ᵥ w) (w ᵥ* U)`
where `U = iqnInvUpdateStage1 BsumInv s y` and `w = B *ᵥ s`. -/
noncomputable def iqnInvUpdate (BsumInv B : Matrix ι ι ℝ) (s y : ι → ℝ) : Matrix ι ι ℝ :=
  let U := iqnInvUpdateStage1 BsumInv s y
  U + (1 / (s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s)))) •
    Matrix.vecMulVec (U *ᵥ (B *ᵥ s)) ((B *ᵥ s) ᵥ* U)

/-- Definitional unfolding of `Optimization.iqnInvUpdate`. -/
theorem iqnInvUpdate_def (BsumInv B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    iqnInvUpdate BsumInv B s y =
      let U := iqnInvUpdateStage1 BsumInv s y
      U + (1 / (s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s)))) •
        Matrix.vecMulVec (U *ᵥ (B *ᵥ s)) ((B *ᵥ s) ᵥ* U) := rfl

@[simp, grind =]
theorem iqnInvUpdate_apply (BsumInv B : Matrix ι ι ℝ) (s y : ι → ℝ) (i j : ι) :
    iqnInvUpdate BsumInv B s y i j =
      let U := iqnInvUpdateStage1 BsumInv s y
      U i j +
        (1 / (s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s)))) *
          ((U *ᵥ (B *ᵥ s)) i * ((B *ᵥ s) ᵥ* U) j) := rfl

/-- Symmetry preservation of `Optimization.iqnInvUpdateStage1`. -/
theorem isSymm_iqnInvUpdateStage1 {BsumInv : Matrix ι ι ℝ} (h : BsumInv.IsSymm)
    (s y : ι → ℝ) : (iqnInvUpdateStage1 BsumInv s y).IsSymm := by
  have hvec : y ᵥ* BsumInv = BsumInv *ᵥ y := by rw [← mulVec_transpose, h.eq]
  refine IsSymm.ext fun i j ↦ ?_
  simp only [iqnInvUpdateStage1_apply, hvec, h.apply]; ring

/-- Hermitian preservation of `Optimization.iqnInvUpdateStage1` over `ℝ`. -/
theorem isHermitian_iqnInvUpdateStage1 {BsumInv : Matrix ι ι ℝ} (h : BsumInv.IsHermitian)
    (s y : ι → ℝ) : (iqnInvUpdateStage1 BsumInv s y).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_iqnInvUpdateStage1 h.isSymm s y)

/-- Symmetry preservation of `Optimization.iqnInvUpdate`. -/
theorem isSymm_iqnInvUpdate {BsumInv : Matrix ι ι ℝ} (h : BsumInv.IsSymm)
    (B : Matrix ι ι ℝ) (s y : ι → ℝ) : (iqnInvUpdate BsumInv B s y).IsSymm := by
  have hU : (iqnInvUpdateStage1 BsumInv s y).IsSymm := isSymm_iqnInvUpdateStage1 h s y
  have hvec : (B *ᵥ s) ᵥ* iqnInvUpdateStage1 BsumInv s y =
      iqnInvUpdateStage1 BsumInv s y *ᵥ (B *ᵥ s) := by
    rw [← mulVec_transpose, hU.eq]
  refine IsSymm.ext fun i j ↦ ?_
  simp only [iqnInvUpdate_apply, hvec, hU.apply]; ring

/-- Hermitian preservation of `Optimization.iqnInvUpdate` over `ℝ`. -/
theorem isHermitian_iqnInvUpdate {BsumInv : Matrix ι ι ℝ} (h : BsumInv.IsHermitian)
    (B : Matrix ι ι ℝ) (s y : ι → ℝ) : (iqnInvUpdate BsumInv B s y).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_iqnInvUpdate h.isSymm B s y)

private lemma posDef_add_rankOne {Bsum : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hys : 0 < y ⬝ᵥ s) :
    (Bsum + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y).PosDef := by
  have hHerm : (Bsum + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y).IsHermitian := by
    refine hBsum.isHermitian.add ?_
    refine IsHermitian.ext fun i j ↦ ?_
    simp [Matrix.vecMulVec_apply, mul_comm]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : 0 < x ⬝ᵥ (Bsum *ᵥ x) := quad_pos_iqn hBsum hx
  have h2 : 0 ≤ (1 / (y ⬝ᵥ s)) * ((y ⬝ᵥ x) * (x ⬝ᵥ y)) := by
    rw [dotProduct_comm x y]
    have : (1 / (y ⬝ᵥ s)) * ((y ⬝ᵥ x) * (y ⬝ᵥ x)) = (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := by ring
    rw [this]
    exact div_nonneg (sq_nonneg _) hys.le
  linarith

/-- Positive definiteness of `Bsum - B + bfgsUpdate B s y` when `B.PosDef`,
`(Bsum - B).PosSemidef`, `s ≠ 0`, and `0 < y ⬝ᵥ s`. -/
theorem posDef_sub_add_bfgsUpdate {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (Bsum - B + bfgsUpdate B s y).PosDef :=
  PosDef.posSemidef_add hdiff (posDef_bfgsUpdate hB hs hys)

section SMWInverse

variable [DecidableEq ι]

/-- Stage 1 denominator positivity: `0 < y ⬝ᵥ s + y ⬝ᵥ (Bsum⁻¹ *ᵥ y)` whenever `Bsum.PosDef` and
`0 < y ⬝ᵥ s`. -/
theorem iqnInvUpdateStage1_den_pos {Bsum : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hys : 0 < y ⬝ᵥ s) :
    0 < y ⬝ᵥ s + y ⬝ᵥ (Bsum⁻¹ *ᵥ y) := by
  linarith [quad_nonneg_iqn hBsum.inv.posSemidef y]

/-- Exact inverse formula for Stage 1 of the IQN SMW update:
`iqnInvUpdateStage1 Bsum⁻¹ s y = (Bsum + (1 / (y ⬝ᵥ s)) • vecMulVec y y)⁻¹`. -/
theorem iqnInvUpdateStage1_eq_inv {Bsum : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hys : 0 < y ⬝ᵥ s) :
    iqnInvUpdateStage1 Bsum⁻¹ s y = (Bsum + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y)⁻¹ := by
  set γ : ℝ := y ⬝ᵥ s
  set q : ℝ := y ⬝ᵥ (Bsum⁻¹ *ᵥ y)
  set ρ : ℝ := 1 / γ
  set δ₁ : ℝ := 1 + y ⬝ᵥ (Bsum⁻¹ *ᵥ (ρ • y))
  have hγ_ne : γ ≠ 0 := hys.ne'
  have hδ₁_eq : δ₁ = (γ + q) / γ := by
    simp only [δ₁, mulVec_smul, dotProduct_smul, smul_eq_mul, ρ, γ, q]
    rw [one_div, add_div, div_self hγ_ne, div_eq_mul_inv, mul_comm]
  have hden_pos : 0 < γ + q := iqnInvUpdateStage1_den_pos hBsum hys
  have hδ₁_pos : 0 < δ₁ := by
    rw [hδ₁_eq]
    exact div_pos hden_pos hys
  have hδ₁_unit : IsUnit δ₁ := isUnit_iff_ne_zero.mpr hδ₁_pos.ne'
  have hsm := Matrix.inv_add_vecMulVec Bsum (isUnit_of_posDef hBsum) (ρ • y) y hδ₁_unit
  rw [smul_vecMulVec] at hsm
  rw [hsm, iqnInvUpdateStage1_def, Ring.inverse_eq_inv', mulVec_smul, smul_vecMulVec, smul_smul]
  congr 2
  have h_lhs : 1 + y ⬝ᵥ (ρ • (Bsum⁻¹ *ᵥ y)) = δ₁ := by
    dsimp only [δ₁]; rw [mulVec_smul]
  rw [h_lhs, hδ₁_eq, inv_div]
  dsimp only [ρ, γ, q]
  rw [one_div, one_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hγ_ne, one_mul]

/-- Positive definiteness of Stage 1 of the IQN SMW update. -/
theorem posDef_iqnInvUpdateStage1 {Bsum : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hys : 0 < y ⬝ᵥ s) :
    (iqnInvUpdateStage1 Bsum⁻¹ s y).PosDef := by
  rw [iqnInvUpdateStage1_eq_inv hBsum hys]
  exact (posDef_add_rankOne hBsum hys).inv

/-- Stage 2 denominator positivity: for `Bsum.PosDef`, `B.PosDef`, `(Bsum - B).PosSemidef`,
`s ≠ 0`, and `0 < y ⬝ᵥ s`, writing `U = iqnInvUpdateStage1 Bsum⁻¹ s y`, we have
`0 < s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s))`. -/
theorem iqnInvUpdate_den_pos {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    let U := iqnInvUpdateStage1 Bsum⁻¹ s y
    0 < s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (U *ᵥ (B *ᵥ s)) := by
  intro U
  set M₁ : Matrix ι ι ℝ := Bsum + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y
  have hM₁_pd : M₁.PosDef := posDef_add_rankOne hBsum hys
  have hU_eq : U = M₁⁻¹ := iqnInvUpdateStage1_eq_inv hBsum hys
  set w : ι → ℝ := B *ᵥ s
  set x : ι → ℝ := U *ᵥ w
  have hx_eq : x = M₁⁻¹ *ᵥ w := by simp only [x, hU_eq]
  have hM₁x : M₁ *ᵥ x = w := by
    rw [hx_eq, mulVec_mulVec, mul_nonsing_inv M₁ (isUnit_iff_ne_zero.mpr hM₁_pd.det_pos.ne'),
      one_mulVec]
  have hM₁_quad : x ⬝ᵥ (M₁ *ᵥ x) = w ⬝ᵥ (U *ᵥ w) := by
    rw [hM₁x, dotProduct_comm x w]
  have hBx_comm : s ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ s) :=
    (isSymm_of_posDef hB).dotProduct_mulVec_comm
  have hkey :
      s ⬝ᵥ w - w ⬝ᵥ (U *ᵥ w) =
        (s - x) ⬝ᵥ (B *ᵥ (s - x)) + x ⬝ᵥ ((Bsum - B) *ᵥ x) +
          (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := by
    have hsx : (s - x) ⬝ᵥ (B *ᵥ (s - x)) =
        s ⬝ᵥ w - 2 * (x ⬝ᵥ w) + x ⬝ᵥ (B *ᵥ x) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hBx_comm]
      change s ⬝ᵥ w - x ⬝ᵥ w - (x ⬝ᵥ w - x ⬝ᵥ (B *ᵥ x)) = _
      ring
    have hxM₁ : x ⬝ᵥ (M₁ *ᵥ x) =
        x ⬝ᵥ (B *ᵥ x) + x ⬝ᵥ ((Bsum - B) *ᵥ x) + (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := by
      have hsplit : M₁ = B + (Bsum - B) + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y := by
        simp only [M₁]; abel
      rw [hsplit, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec,
        vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      have hsq : (1 / (y ⬝ᵥ s)) * ((y ⬝ᵥ x) * (x ⬝ᵥ y)) = (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := by
        rw [dotProduct_comm x y]; ring
      linarith
    have hxw : x ⬝ᵥ w = w ⬝ᵥ (U *ᵥ w) := dotProduct_comm x w
    linarith
  rw [hkey]
  have hterm2 : 0 ≤ x ⬝ᵥ ((Bsum - B) *ᵥ x) := quad_nonneg_iqn hdiff x
  have hterm3 : 0 ≤ (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := div_nonneg (sq_nonneg _) hys.le
  by_cases hxs : s - x = 0
  · have hxeq : x = s := (sub_eq_zero.mp hxs).symm
    have hterm1 : 0 ≤ (s - x) ⬝ᵥ (B *ᵥ (s - x)) := quad_nonneg_iqn hB.posSemidef (s - x)
    have hterm3_pos : 0 < (y ⬝ᵥ x) ^ 2 / (y ⬝ᵥ s) := by
      rw [hxeq]
      exact div_pos (sq_pos_of_ne_zero hys.ne') hys
    have _ := hs
    linarith
  · have hterm1_pos : 0 < (s - x) ⬝ᵥ (B *ᵥ (s - x)) := quad_pos_iqn hB hxs
    linarith

/-- **Main IQN Two-Stage Sherman–Morrison–Woodbury Theorem**: under `Bsum.PosDef`, `B.PosDef`,
`(Bsum - B).PosSemidef`, `s ≠ 0`, and `0 < y ⬝ᵥ s`, the two-stage update
`Optimization.iqnInvUpdate Bsum⁻¹ B s y` equals `(Bsum - B + bfgsUpdate B s y)⁻¹`. -/
theorem iqnInvUpdate_eq_inv {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    iqnInvUpdate Bsum⁻¹ B s y = (Bsum - B + bfgsUpdate B s y)⁻¹ := by
  set M₁ : Matrix ι ι ℝ := Bsum + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y
  set U : Matrix ι ι ℝ := iqnInvUpdateStage1 Bsum⁻¹ s y
  set w : ι → ℝ := B *ᵥ s
  set σ : ℝ := s ⬝ᵥ w
  have hσ_pos : 0 < σ := quad_pos_iqn hB hs
  have hM₁_pd : M₁.PosDef := posDef_add_rankOne hBsum hys
  have hU_eq : U = M₁⁻¹ := iqnInvUpdateStage1_eq_inv hBsum hys
  have hden_pos : 0 < σ - w ⬝ᵥ (U *ᵥ w) := iqnInvUpdate_den_pos hBsum hB hdiff hs hys
  have hsplit : Bsum - B + bfgsUpdate B s y = M₁ + Matrix.vecMulVec (-(1 / σ) • w) w := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, bfgsUpdate_apply, M₁, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, w, σ]
    ring
  set δ₂ : ℝ := 1 + w ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / σ) • w))
  have hδ₂_eq : δ₂ = (σ - w ⬝ᵥ (U *ᵥ w)) / σ := by
    dsimp only [δ₂]
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, ← hU_eq, one_div, sub_div,
      div_self hσ_pos.ne', sub_eq_add_neg, neg_mul, ← div_eq_inv_mul]
  have hδ₂_pos : 0 < δ₂ := by
    rw [hδ₂_eq]
    exact div_pos hden_pos hσ_pos
  have hδ₂_unit : IsUnit δ₂ := isUnit_iff_ne_zero.mpr hδ₂_pos.ne'
  have hsm₂ := Matrix.inv_add_vecMulVec M₁ (isUnit_of_posDef hM₁_pd) (-(1 / σ) • w) w hδ₂_unit
  rw [hsplit, hsm₂, iqnInvUpdate_def]
  change U + _ = _
  have hδ₂_lhs : 1 + w ⬝ᵥ (M₁⁻¹ *ᵥ (-(1 / σ) • w)) = δ₂ := rfl
  rw [hδ₂_lhs, ← hU_eq, Ring.inverse_eq_inv', mulVec_smul, smul_vecMulVec, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  rw [hδ₂_eq, inv_div]
  change U i j + (1 / (σ - w ⬝ᵥ (U *ᵥ w))) * ((U *ᵥ w) i * (w ᵥ* U) j) =
    U i j - (σ / (σ - w ⬝ᵥ (U *ᵥ w))) * (-(1 / σ)) * ((U *ᵥ w) i * (w ᵥ* U) j)
  have hcoef : σ / (σ - w ⬝ᵥ (U *ᵥ w)) * -(1 / σ) = -(σ - w ⬝ᵥ (U *ᵥ w))⁻¹ := by
    rw [one_div, mul_neg, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hσ_pos.ne', one_mul]
  rw [hcoef, neg_mul, sub_neg_eq_add, one_div]

/-- Positive definiteness of `Optimization.iqnInvUpdate Bsum⁻¹ B s y`. -/
theorem posDef_iqnInvUpdate {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (iqnInvUpdate Bsum⁻¹ B s y).PosDef := by
  rw [iqnInvUpdate_eq_inv hBsum hB hdiff hs hys]
  exact (posDef_sub_add_bfgsUpdate hB hdiff hs hys).inv

/-- Right-inverse identity for `Optimization.iqnInvUpdate`. -/
theorem self_mul_iqnInvUpdate {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (Bsum - B + bfgsUpdate B s y) * iqnInvUpdate Bsum⁻¹ B s y = 1 := by
  rw [iqnInvUpdate_eq_inv hBsum hB hdiff hs hys]
  exact mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (posDef_sub_add_bfgsUpdate hB hdiff hs hys).det_pos.ne')

/-- Left-inverse identity for `Optimization.iqnInvUpdate`. -/
theorem iqnInvUpdate_mul_self {Bsum B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hBsum : Bsum.PosDef) (hB : B.PosDef) (hdiff : (Bsum - B).PosSemidef)
    (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    iqnInvUpdate Bsum⁻¹ B s y * (Bsum - B + bfgsUpdate B s y) = 1 := by
  rw [iqnInvUpdate_eq_inv hBsum hB hdiff hs hys]
  exact nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (posDef_sub_add_bfgsUpdate hB hdiff hs hys).det_pos.ne')

end SMWInverse

end SMWDefs

end SMW

/-! ### IQN Algorithm State and Step Invariants -/

section State

/-- Algorithmic state of the **Incremental Quasi-Newton (IQN)** method for `m` component
objectives over coordinate space `ι → ℝ`. -/
@[ext]
structure IQNState (m : ℕ) (ι : Type*) where
  /-- Current iterate vector `ω_k`. -/
  ω : ι → ℝ
  /-- Component-wise iterate snapshot table `z_i^k`. -/
  z : Fin m → ι → ℝ
  /-- Component-wise gradient table `v_i^k`. -/
  v : Fin m → ι → ℝ
  /-- Component-wise quasi-Newton Hessian approximations `B_i^k`. -/
  B : Fin m → Matrix ι ι ℝ
  /-- Cached inverse of the aggregate Hessian `(∑ i, B_i^k)⁻¹`. -/
  BsumInv : Matrix ι ι ℝ
  /-- Cached aggregate Hessian-iterate vector `∑ i, B_i^k *ᵥ z_i^k`. -/
  u : ι → ℝ
  /-- Cached aggregate gradient vector `∑ i, v_i^k`. -/
  g : ι → ℝ

private lemma sum_update_eq {m : ℕ} {α : Type*} [AddCommGroup α] {f : Fin m → α}
    (i₀ : Fin m) (a : α) :
    ∑ i : Fin m, Function.update f i₀ a i = ∑ i : Fin m, f i - f i₀ + a := by
  have h : ∑ i : Fin m, Function.update f i₀ a i =
      a + ∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ a i := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update f i₀ a) (Finset.mem_univ i₀),
      Function.update_self]
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ a i =
      ∑ i ∈ Finset.univ.erase i₀, f i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) a f
  rw [h, hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]
  abel

section StepTransition

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- General single-step IQN state transition at component `i_k`, taking explicit BFGS gradient
difference `y_bfgs`, stored memory gradient `v_reset`, and update toggle `doUpdate`. -/
noncomputable def IQNState.stepWith (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) : IQNState m ι :=
  let ω_next : ι → ℝ := st.BsumInv *ᵥ (st.u - st.g)
  let s : ι → ℝ := ω_next - st.z i_k
  let B_new : Matrix ι ι ℝ :=
    if doUpdate then bfgsUpdate (st.B i_k) s y_bfgs else st.B i_k
  let BsumInv_new : Matrix ι ι ℝ :=
    if doUpdate then iqnInvUpdate st.BsumInv (st.B i_k) s y_bfgs else st.BsumInv
  { ω := ω_next
    z := Function.update st.z i_k ω_next
    v := Function.update st.v i_k v_reset
    B := Function.update st.B i_k B_new
    BsumInv := BsumInv_new
    u := st.u + B_new *ᵥ ω_next - st.B i_k *ᵥ st.z i_k
    g := st.g + v_reset - st.v i_k }

/-- Definitional unfolding of `Optimization.IQNState.stepWith`. -/
theorem IQNState.stepWith_def (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    st.stepWith i_k y_bfgs v_reset doUpdate =
      let ω_next : ι → ℝ := st.BsumInv *ᵥ (st.u - st.g)
      let s : ι → ℝ := ω_next - st.z i_k
      let B_new : Matrix ι ι ℝ :=
        if doUpdate then bfgsUpdate (st.B i_k) s y_bfgs else st.B i_k
      let BsumInv_new : Matrix ι ι ℝ :=
        if doUpdate then iqnInvUpdate st.BsumInv (st.B i_k) s y_bfgs else st.BsumInv
      { ω := ω_next
        z := Function.update st.z i_k ω_next
        v := Function.update st.v i_k v_reset
        B := Function.update st.B i_k B_new
        BsumInv := BsumInv_new
        u := st.u + B_new *ᵥ ω_next - st.B i_k *ᵥ st.z i_k
        g := st.g + v_reset - st.v i_k } := rfl

@[simp, grind =]
theorem IQNState.stepWith_ω (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).ω = st.BsumInv *ᵥ (st.u - st.g) := rfl

@[simp, grind =]
theorem IQNState.stepWith_z (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).z =
      Function.update st.z i_k (st.BsumInv *ᵥ (st.u - st.g)) := rfl

@[simp, grind =]
theorem IQNState.stepWith_v (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).v = Function.update st.v i_k v_reset := rfl

@[simp, grind =]
theorem IQNState.stepWith_B (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).B =
      Function.update st.B i_k
        (if doUpdate then bfgsUpdate (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k) y_bfgs
          else st.B i_k) := rfl

@[simp, grind =]
theorem IQNState.stepWith_BsumInv (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).BsumInv =
      if doUpdate then
        iqnInvUpdate st.BsumInv (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k) y_bfgs
      else st.BsumInv := rfl

@[simp, grind =]
theorem IQNState.stepWith_u (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).u =
      st.u +
        (if doUpdate then bfgsUpdate (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k) y_bfgs
          else st.B i_k) *ᵥ (st.BsumInv *ᵥ (st.u - st.g)) -
        st.B i_k *ᵥ st.z i_k := rfl

@[simp, grind =]
theorem IQNState.stepWith_g (st : IQNState m ι) (i_k : Fin m)
    (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).g = st.g + v_reset - st.v i_k := rfl

/-- Standard IQN step transition at component `i_k` given new gradient `v_new`, update toggle
`doUpdate`, and optional BFGS secant override `y_override` (defaulting to `v_new - st.v i_k`). -/
noncomputable def IQNState.step (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ) := none) : IQNState m ι :=
  st.stepWith i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate

/-- Definitional unfolding of `Optimization.IQNState.step`. -/
theorem IQNState.step_def (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    st.step i_k v_new doUpdate y_override =
      st.stepWith i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate := rfl

@[simp, grind =]
theorem IQNState.step_ω (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).ω = st.BsumInv *ᵥ (st.u - st.g) := rfl

@[simp, grind =]
theorem IQNState.step_z (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).z =
      Function.update st.z i_k (st.BsumInv *ᵥ (st.u - st.g)) := rfl

@[simp, grind =]
theorem IQNState.step_v (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).v = Function.update st.v i_k v_new := rfl

@[simp, grind =]
theorem IQNState.step_B (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).B =
      Function.update st.B i_k
        (if doUpdate then
          bfgsUpdate (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k)
            (y_override.getD (v_new - st.v i_k))
        else st.B i_k) := rfl

@[simp, grind =]
theorem IQNState.step_BsumInv (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).BsumInv =
      if doUpdate then
        iqnInvUpdate st.BsumInv (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k)
          (y_override.getD (v_new - st.v i_k))
      else st.BsumInv := rfl

@[simp, grind =]
theorem IQNState.step_u (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).u =
      st.u +
        (if doUpdate then
          bfgsUpdate (st.B i_k) (st.BsumInv *ᵥ (st.u - st.g) - st.z i_k)
            (y_override.getD (v_new - st.v i_k))
        else st.B i_k) *ᵥ (st.BsumInv *ᵥ (st.u - st.g)) -
        st.B i_k *ᵥ st.z i_k := rfl

@[simp, grind =]
theorem IQNState.step_g (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y_override : Option (ι → ℝ)) :
    (st.step i_k v_new doUpdate y_override).g = st.g + v_new - st.v i_k := rfl

/-- Specialization of `Optimization.IQNState.step` with default secant difference
`y_override = none`. -/
theorem IQNState.step_eq_stepWith_none (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) :
    st.step i_k v_new doUpdate none = st.stepWith i_k (v_new - st.v i_k) v_new doUpdate := rfl

/-- Specialization of `Optimization.IQNState.step` with explicit secant override
`y_override = some y`. -/
theorem IQNState.step_eq_stepWith_some (st : IQNState m ι) (i_k : Fin m) (v_new : ι → ℝ)
    (doUpdate : Bool) (y : ι → ℝ) :
    st.step i_k v_new doUpdate (some y) = st.stepWith i_k y v_new doUpdate := rfl

/-- Preservation of `u = ∑ i, B i *ᵥ z i` across `Optimization.IQNState.stepWith`. -/
theorem IQNState.u_eq_stepWith {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    let st' := st.stepWith i_k y_bfgs v_reset doUpdate
    st'.u = ∑ i : Fin m, st'.B i *ᵥ st'.z i := by
  intro st'
  set ω_next : ι → ℝ := st.BsumInv *ᵥ (st.u - st.g)
  set B_new : Matrix ι ι ℝ :=
    if doUpdate then bfgsUpdate (st.B i_k) (ω_next - st.z i_k) y_bfgs else st.B i_k
  have hfun : (fun i : Fin m ↦ st'.B i *ᵥ st'.z i) =
      Function.update (fun i : Fin m ↦ st.B i *ᵥ st.z i) i_k (B_new *ᵥ ω_next) := by
    ext i j
    by_cases hi : i = i_k
    · subst hi; simp [st', ω_next, B_new]
    · simp [st', Function.update_of_ne hi]
  rw [hfun, sum_update_eq, ← hu]
  simp only [st', IQNState.stepWith_u, ω_next, B_new]
  abel

/-- Preservation of `u = ∑ i, B i *ᵥ z i` across `Optimization.IQNState.step`. -/
theorem IQNState.u_eq_step {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool)
    (y_override : Option (ι → ℝ) := none) :
    let st' := st.step i_k v_new doUpdate y_override
    st'.u = ∑ i : Fin m, st'.B i *ᵥ st'.z i :=
  st.u_eq_stepWith hu i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate

/-- Preservation of `g = ∑ i, v i` across `Optimization.IQNState.stepWith`. -/
theorem IQNState.g_eq_stepWith {st : IQNState m ι} (hg : st.g = ∑ i : Fin m, st.v i)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    let st' := st.stepWith i_k y_bfgs v_reset doUpdate
    st'.g = ∑ i : Fin m, st'.v i := by
  intro st'
  simp only [st', IQNState.stepWith_v, IQNState.stepWith_g, sum_update_eq, ← hg]
  abel

/-- Preservation of `g = ∑ i, v i` across `Optimization.IQNState.step`. -/
theorem IQNState.g_eq_step {st : IQNState m ι} (hg : st.g = ∑ i : Fin m, st.v i)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool)
    (y_override : Option (ι → ℝ) := none) :
    let st' := st.step i_k v_new doUpdate y_override
    st'.g = ∑ i : Fin m, st'.v i :=
  st.g_eq_stepWith hg i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate

/-- Preservation of component-wise positive definiteness across `Optimization.IQNState.stepWith`. -/
theorem IQNState.posDef_stepWith {st : IQNState m ι}
    (hB : ∀ i : Fin m, (st.B i).PosDef)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < y_bfgs ⬝ᵥ s) :
    ∀ i : Fin m, ((st.stepWith i_k y_bfgs v_reset doUpdate).B i).PosDef := by
  intro i
  rw [IQNState.stepWith_B]
  by_cases hi : i = i_k
  · subst hi
    rw [Function.update_self]
    cases doUpdate
    · simpa using hB i
    · simp only [↓reduceIte]
      exact posDef_bfgsUpdate (hB i) (hcurv rfl).1 (hcurv rfl).2
  · rw [Function.update_of_ne hi]
    exact hB i

/-- Preservation of component-wise positive definiteness across `Optimization.IQNState.step`. -/
theorem IQNState.posDef_step {st : IQNState m ι}
    (hB : ∀ i : Fin m, (st.B i).PosDef)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool)
    (y_override : Option (ι → ℝ) := none)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < (y_override.getD (v_new - st.v i_k)) ⬝ᵥ s) :
    ∀ i : Fin m, ((st.step i_k v_new doUpdate y_override).B i).PosDef :=
  st.posDef_stepWith hB i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate hcurv

end StepTransition

section StepInvariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Initial state for the IQN iteration from starting point `ω₀`, initial component gradients
`v₀`, and initial component Hessian approximations `B₀`. -/
noncomputable def IQNState.init (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ)
    (B₀ : Fin m → Matrix ι ι ℝ) : IQNState m ι where
  ω := ω₀
  z := fun _ ↦ ω₀
  v := v₀
  B := B₀
  BsumInv := (∑ i : Fin m, B₀ i)⁻¹
  u := ∑ i : Fin m, B₀ i *ᵥ ω₀
  g := ∑ i : Fin m, v₀ i

@[simp, grind =]
theorem IQNState.init_ω (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).ω = ω₀ := rfl

@[simp, grind =]
theorem IQNState.init_z (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).z = fun _ ↦ ω₀ := rfl

@[simp, grind =]
theorem IQNState.init_v (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).v = v₀ := rfl

@[simp, grind =]
theorem IQNState.init_B (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).B = B₀ := rfl

@[simp, grind =]
theorem IQNState.init_BsumInv (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).BsumInv = (∑ i : Fin m, B₀ i)⁻¹ := rfl

@[simp, grind =]
theorem IQNState.init_u (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).u = ∑ i : Fin m, B₀ i *ᵥ ω₀ := rfl

@[simp, grind =]
theorem IQNState.init_g (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ) (B₀ : Fin m → Matrix ι ι ℝ) :
    (IQNState.init ω₀ v₀ B₀).g = ∑ i : Fin m, v₀ i := rfl

/-- Any `IQNState` satisfying the aggregate invariants yields `iqnStepVector st.z st.v st.B` from
`(∑ i, st.B i)⁻¹ *ᵥ (st.u - st.g)`. -/
theorem IQNState.inv_mulVec_sub_eq_iqnStepVector (st : IQNState m ι)
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i) :
    (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B := by
  rw [hu, hg, iqnStepVector_def]

/-- Any `IQNState` satisfying the aggregate and inverse invariants computes
`iqnStepVector st.z st.v st.B` via `st.BsumInv *ᵥ (st.u - st.g)`. -/
theorem IQNState.BsumInv_mulVec_sub_eq_iqnStepVector (st : IQNState m ι)
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i)
    (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹) :
    st.BsumInv *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B := by
  rw [hinv, st.inv_mulVec_sub_eq_iqnStepVector hu hg]

/-- Aggregate invariants on `Optimization.IQNState.init`. -/
theorem IQNState.init_invariants (ω₀ : ι → ℝ) (v₀ : Fin m → ι → ℝ)
    {B₀ : Fin m → Matrix ι ι ℝ} (hB₀ : ∀ i : Fin m, (B₀ i).PosDef) :
    let st := IQNState.init ω₀ v₀ B₀
    st.u = ∑ i : Fin m, st.B i *ᵥ st.z i ∧
      st.g = ∑ i : Fin m, st.v i ∧
      (∀ i : Fin m, (st.B i).PosDef) ∧
      st.BsumInv = (∑ i : Fin m, st.B i)⁻¹ ∧
      (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B :=
  ⟨rfl, rfl, hB₀, rfl, rfl⟩

/-- Preservation of `BsumInv = (∑ i, B i)⁻¹` across `Optimization.IQNState.stepWith`. -/
theorem IQNState.BsumInv_eq_stepWith {st : IQNState m ι}
    (hB : ∀ i : Fin m, (st.B i).PosDef) (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < y_bfgs ⬝ᵥ s) :
    let st' := st.stepWith i_k y_bfgs v_reset doUpdate
    st'.BsumInv = (∑ i : Fin m, st'.B i)⁻¹ := by
  intro st'
  have hm : 0 < m := Fin.pos i_k
  cases doUpdate
  · have hBeq : st'.B = st.B := by
      ext i a b
      by_cases hi : i = i_k <;> simp [st', hi]
    simp only [st', IQNState.stepWith_BsumInv, Bool.false_eq_true, ↓reduceIte, hBeq, hinv]
  · have hs : (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) - st.z i_k ≠ 0 := by
      rw [← hinv]; exact (hcurv rfl).1
    have hy : 0 < y_bfgs ⬝ᵥ ((∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) - st.z i_k) := by
      rw [← hinv]; exact (hcurv rfl).2
    simp only [st', IQNState.stepWith_BsumInv, IQNState.stepWith_B, ↓reduceIte, sum_update_eq]
    rw [hinv]
    exact iqnInvUpdate_eq_inv (posDef_sum_of_posDef hm hB) (hB i_k)
      (sum_sub_posSemidef_of_posDef hB i_k) hs hy

/-- Preservation of `BsumInv = (∑ i, B i)⁻¹` across `Optimization.IQNState.step`. -/
theorem IQNState.BsumInv_eq_step {st : IQNState m ι}
    (hB : ∀ i : Fin m, (st.B i).PosDef) (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool)
    (y_override : Option (ι → ℝ) := none)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < (y_override.getD (v_new - st.v i_k)) ⬝ᵥ s) :
    let st' := st.step i_k v_new doUpdate y_override
    st'.BsumInv = (∑ i : Fin m, st'.B i)⁻¹ :=
  st.BsumInv_eq_stepWith hB hinv i_k (y_override.getD (v_new - st.v i_k)) v_new doUpdate hcurv

/-- Full preservation of all five IQN state invariants across `Optimization.IQNState.stepWith`. -/
theorem IQNState.stepWith_invariants {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i)
    (hB : ∀ i : Fin m, (st.B i).PosDef) (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < y_bfgs ⬝ᵥ s) :
    let st' := st.stepWith i_k y_bfgs v_reset doUpdate
    st'.u = ∑ i : Fin m, st'.B i *ᵥ st'.z i ∧
      st'.g = ∑ i : Fin m, st'.v i ∧
      (∀ i : Fin m, (st'.B i).PosDef) ∧
      st'.BsumInv = (∑ i : Fin m, st'.B i)⁻¹ ∧
      (∑ i : Fin m, st'.B i)⁻¹ *ᵥ (st'.u - st'.g) = iqnStepVector st'.z st'.v st'.B := by
  intro st'
  have hu' := st.u_eq_stepWith hu i_k y_bfgs v_reset doUpdate
  have hg' := st.g_eq_stepWith hg i_k y_bfgs v_reset doUpdate
  have hB' := st.posDef_stepWith hB i_k y_bfgs v_reset doUpdate hcurv
  have hinv' := st.BsumInv_eq_stepWith hB hinv i_k y_bfgs v_reset doUpdate hcurv
  exact ⟨hu', hg', hB', hinv', st'.inv_mulVec_sub_eq_iqnStepVector hu' hg'⟩

/-- Full preservation of all five IQN state invariants across `Optimization.IQNState.step`. -/
theorem IQNState.step_invariants {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i)
    (hB : ∀ i : Fin m, (st.B i).PosDef) (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool) (y_override : Option (ι → ℝ) := none)
    (hcurv : doUpdate = true →
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 ∧ 0 < (y_override.getD (v_new - st.v i_k)) ⬝ᵥ s) :
    let st' := st.step i_k v_new doUpdate y_override
    st'.u = ∑ i : Fin m, st'.B i *ᵥ st'.z i ∧
      st'.g = ∑ i : Fin m, st'.v i ∧
      (∀ i : Fin m, (st'.B i).PosDef) ∧
      st'.BsumInv = (∑ i : Fin m, st'.B i)⁻¹ ∧
      (∑ i : Fin m, st'.B i)⁻¹ *ᵥ (st'.u - st'.g) = iqnStepVector st'.z st'.v st'.B :=
  st.stepWith_invariants hu hg hB hinv i_k (y_override.getD (v_new - st.v i_k)) v_new
    doUpdate hcurv

/-- Under the state invariants, the iterate produced by `Optimization.IQNState.stepWith` equals
`Optimization.iqnStepVector st.z st.v st.B`. -/
theorem IQNState.stepWith_ω_eq_iqnStepVector {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i)
    (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (y_bfgs v_reset : ι → ℝ) (doUpdate : Bool) :
    (st.stepWith i_k y_bfgs v_reset doUpdate).ω = iqnStepVector st.z st.v st.B :=
  st.BsumInv_mulVec_sub_eq_iqnStepVector hu hg hinv

/-- Under the state invariants, the iterate produced by `Optimization.IQNState.step` equals
`Optimization.iqnStepVector st.z st.v st.B`. -/
theorem IQNState.step_ω_eq_iqnStepVector {st : IQNState m ι}
    (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i) (hg : st.g = ∑ i : Fin m, st.v i)
    (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (i_k : Fin m) (v_new : ι → ℝ) (doUpdate : Bool)
    (y_override : Option (ι → ℝ) := none) :
    (st.step i_k v_new doUpdate y_override).ω = iqnStepVector st.z st.v st.B :=
  st.BsumInv_mulVec_sub_eq_iqnStepVector hu hg hinv

end StepInvariants

end State

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete `m = 2`, `ι = Fin 2` witness with non-identity diagonal initial Hessians
`B₀ 0 = diag(2, 1)` and `B₀ 1 = diag(1, 3)`: verifies exact quadratic minimization at
`iqnStepVector z₀ v₀ B₀ = ![1, 1]`, exact two-stage SMW identity `iqnInvUpdate_eq_inv`, and
inverse consistency `st₁.BsumInv * ∑ i, st₁.B i = 1` across `IQNState.step`. -/
theorem exists_finTwo_iqnStep_and_smw_witness :
    let ω₀ : Fin 2 → ℝ := ![0, 0]
    let v₀ : Fin 2 → Fin 2 → ℝ := ![ ![-2, -2], ![-1, -2] ]
    let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 3]]
    let st₀ := IQNState.init ω₀ v₀ B₀
    let v_new : Fin 2 → ℝ := ![0, 0]
    let st₁ := st₀.step 0 v_new true
    let s : Fin 2 → ℝ := st₁.ω - st₀.z 0
    let y : Fin 2 → ℝ := v_new - st₀.v 0
    B₀ 0 ≠ 1 ∧ B₀ 1 ≠ 1 ∧
      (∀ fVal : Fin 2 → ℝ,
        IsMinOn (iqnQuadraticModel fVal st₀.z st₀.v st₀.B) Set.univ ![1, 1] ∧
          (∀ ω : Fin 2 → ℝ, ω ≠ ![1, 1] →
            iqnQuadraticModel fVal st₀.z st₀.v st₀.B ![1, 1] <
              iqnQuadraticModel fVal st₀.z st₀.v st₀.B ω)) ∧
      st₁.ω = ![1, 1] ∧
      iqnInvUpdate st₀.BsumInv (B₀ 0) s y =
        (∑ i : Fin 2, B₀ i - B₀ 0 + bfgsUpdate (B₀ 0) s y)⁻¹ ∧
      st₁.BsumInv = (∑ i : Fin 2, st₁.B i)⁻¹ ∧
      st₁.BsumInv * (∑ i : Fin 2, st₁.B i) = 1 := by
  intro ω₀ v₀ B₀ st₀ v_new st₁ s y
  have hB₀ : ∀ i : Fin 2, (B₀ i).PosDef := by
    intro i
    fin_cases i
    · refine PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
    · refine PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hB0_ne : B₀ 0 ≠ 1 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0
    norm_num [B₀] at h0
  have hB1_ne : B₀ 1 ≠ 1 := fun h ↦ by
    have h1 := congr_fun (congr_fun h 1) 1
    norm_num [B₀] at h1
  have hBsum : ∑ i : Fin 2, B₀ i = Matrix.diagonal ![3, 4] := by
    ext i j
    simp only [Fin.sum_univ_two, Matrix.add_apply, B₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hBsumInv : st₀.BsumInv = Matrix.diagonal ![1 / 3, 1 / 4] := by
    rw [IQNState.init_BsumInv, hBsum]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hω₁ : st₁.ω = ![1, 1] := by
    rw [IQNState.step_ω, hBsumInv]
    ext i
    fin_cases i <;>
      simp [st₀, ω₀, v₀, B₀, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
      norm_num
  have hstep_eq : iqnStepVector st₀.z st₀.v st₀.B = ![1, 1] := by
    rw [← st₀.BsumInv_mulVec_sub_eq_iqnStepVector rfl rfl rfl]
    exact hω₁
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp only [s, hω₁, st₀, IQNState.init_z, ω₀, Pi.sub_apply, Pi.zero_apply,
      Matrix.cons_val_zero] at h
    norm_num at h
  have hys : 0 < y ⬝ᵥ s := by
    have hs_eq : s = ![1, 1] := by
      ext i
      simp only [s, hω₁, st₀, IQNState.init_z, ω₀, Pi.sub_apply]
      fin_cases i <;> norm_num
    have hy_eq : y = ![2, 2] := by
      ext i
      fin_cases i <;> norm_num [y, v_new, st₀, v₀]
    rw [hs_eq, hy_eq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hsmw :
      iqnInvUpdate st₀.BsumInv (B₀ 0) s y =
        (∑ i : Fin 2, B₀ i - B₀ 0 + bfgsUpdate (B₀ 0) s y)⁻¹ := by
    rw [IQNState.init_BsumInv]
    exact iqnInvUpdate_eq_inv (posDef_sum_of_posDef (by norm_num) hB₀) (hB₀ 0)
      (sum_sub_posSemidef_of_posDef hB₀ 0) hs_ne hys
  have hinv_all := st₀.step_invariants rfl rfl hB₀ rfl 0 v_new true none (fun _ ↦ ⟨hs_ne, hys⟩)
  have hB₁ : ∀ i : Fin 2, (st₁.B i).PosDef := hinv_all.2.2.1
  have hinv₁ : st₁.BsumInv = (∑ i : Fin 2, st₁.B i)⁻¹ := hinv_all.2.2.2.1
  have hmul : st₁.BsumInv * (∑ i : Fin 2, st₁.B i) = 1 := by
    rw [hinv₁]
    exact nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (posDef_sum_of_posDef (by norm_num) hB₁).det_pos.ne')
  refine ⟨hB0_ne, hB1_ne, fun fVal ↦ ?_, hω₁, hsmw, hinv₁, hmul⟩
  refine ⟨?_, ?_⟩
  · have hstep_eq' : iqnStepVector st₀.z st₀.v B₀ = ![1, 1] := hstep_eq
    have hmin := iqnStepVector_isMinOn (by norm_num) fVal st₀.z st₀.v hB₀
    rw [hstep_eq'] at hmin
    exact hmin
  · intro ω hω
    rw [← hstep_eq] at hω ⊢
    exact iqnStepVector_lt_of_ne (by norm_num) fVal st₀.z st₀.v hB₀ hω

/-- Concrete `m = 1`, `ι = Fin 1` counterexample showing that replacing the leading `-` sign in
`Optimization.iqnInvUpdateStage1` by `+` fails the Sherman–Morrison–Woodbury inverse identity at
`B = 1`, `s = ![1]`, `y = ![1]`, yielding `-3 ≠ 1` while the corrected formula yields `1`. -/
theorem iqnInvUpdate_plus_sign_counterexample_finOne :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let s : Fin 1 → ℝ := ![1]
    let y : Fin 1 → ℝ := ![1]
    let UPlus : Matrix (Fin 1) (Fin 1) ℝ :=
      B⁻¹ + (1 / (y ⬝ᵥ s + y ⬝ᵥ (B⁻¹ *ᵥ y))) • Matrix.vecMulVec (B⁻¹ *ᵥ y) (y ᵥ* B⁻¹)
    let HInvPlus : Matrix (Fin 1) (Fin 1) ℝ :=
      UPlus + (1 / (s ⬝ᵥ (B *ᵥ s) - (B *ᵥ s) ⬝ᵥ (UPlus *ᵥ (B *ᵥ s)))) •
        Matrix.vecMulVec (UPlus *ᵥ (B *ᵥ s)) ((B *ᵥ s) ᵥ* UPlus)
    (HInvPlus * (B - B + bfgsUpdate B s y)) 0 0 = -3 ∧
      HInvPlus * (B - B + bfgsUpdate B s y) ≠ 1 ∧
      iqnInvUpdate B⁻¹ B s y * (B - B + bfgsUpdate B s y) = 1 := by
  intro B s y UPlus HInvPlus
  have hB1 : B⁻¹ = 1 := inv_one
  have hys : y ⬝ᵥ s = 1 := by simp [y, s, dotProduct]
  have hUPlus : UPlus 0 0 = 3 / 2 := by
    simp [UPlus, hB1, hys, one_mulVec, vecMul_one, y]
    norm_num
  have hBs : B *ᵥ s = ![1] := by
    dsimp only [B, s]
    rw [one_mulVec]
  have hsBs : s ⬝ᵥ (B *ᵥ s) = 1 := by rw [hBs]; simp [s, dotProduct]
  have hU_Bs : UPlus *ᵥ (B *ᵥ s) = ![3 / 2] := by
    rw [hBs]
    ext i; fin_cases i
    simp [mulVec, dotProduct, hUPlus]
  have hBs_U : (B *ᵥ s) ᵥ* UPlus = ![3 / 2] := by
    rw [hBs]
    ext i; fin_cases i
    simp [vecMul, dotProduct, hUPlus]
  have hHInvPlus : HInvPlus 0 0 = -3 := by
    have hBsUBs : (B *ᵥ s) ⬝ᵥ (UPlus *ᵥ (B *ᵥ s)) = 3 / 2 := by
      rw [hU_Bs, hBs]; simp [dotProduct]
    dsimp only [HInvPlus]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hsBs, hBsUBs,
      hUPlus, hU_Bs, hBs_U]
    norm_num
  have hbfgs : bfgsUpdate B s y = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [bfgsUpdate_apply, hsBs, hBs, hys]
    dsimp only [B, y]
    simp
  have hM : B - B + bfgsUpdate B s y = 1 := by simp [hbfgs]
  have hprod00 : (HInvPlus * (B - B + bfgsUpdate B s y)) 0 0 = -3 := by
    rw [hM, Matrix.mul_one, hHInvPlus]
  have hprod_ne : HInvPlus * (B - B + bfgsUpdate B s y) ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hprod00] at h00
    norm_num at h00
  have hcorr : iqnInvUpdate B⁻¹ B s y * (B - B + bfgsUpdate B s y) = 1 := by
    have hdiff : (B - B).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
    refine iqnInvUpdate_mul_self (Matrix.PosDef.one (n := Fin 1) (R := ℝ))
      (Matrix.PosDef.one (n := Fin 1) (R := ℝ)) hdiff
      (fun h0 ↦ by have h := congr_fun h0 0; simp [s] at h) (by linarith)
  exact ⟨hprod00, hprod_ne, hcorr⟩

end ConcreteWitnesses

end Optimization
