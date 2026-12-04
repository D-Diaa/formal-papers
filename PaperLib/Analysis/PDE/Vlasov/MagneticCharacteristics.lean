module

public import PaperLib.Analysis.PDE.Vlasov.WallMaxwellian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Magnetic and Gravitational Characteristics in a Horizontally-Periodic Half-Space

This module develops the closed-form characteristic flow, Liouville volume preservation, exact
backward and forward boundary exit times, variational exit-time characterizations, and boundary
hit involutions for three-dimensional kinetic transport under a constant vertical magnetic field
`B = (0, 0, B₃)` and downward gravity `-g e₃` in the horizontally-periodic half-space
`𝕋² × (0, ∞)`.

## Main declarations

- `KineticTransport.magCharVel`, `KineticTransport.magCharPos`, `KineticTransport.magCharPosHS`,
  `KineticTransport.hasDerivAt_magCharPos`, `KineticTransport.hasDerivAt_magCharVel`,
  `KineticTransport.magCharVel_group`, `KineticTransport.magCharPos_group`,
  `KineticTransport.magCharPosHS_group`, `KineticTransport.magChar_energy`,
  `KineticTransport.det_fderiv_magCharFlow`, `KineticTransport.measurePreserving_magCharFlow`
- `KineticTransport.magBackwardExitTime`, `KineticTransport.magForwardExitTime`,
  `KineticTransport.magXbCover`, `KineticTransport.magVb`, `KineticTransport.magXfCover`,
  `KineticTransport.magVf`, `KineticTransport.magXb`, `KineticTransport.magXf`
- `KineticTransport.magBackwardExitTime_bdry`, `KineticTransport.magForwardExitTime_bdry`,
  `KineticTransport.magBackwardExitTime_eq_sSup_of_pos`,
  `KineticTransport.magBackwardExitTime_eq_sSup_bdry`,
  `KineticTransport.norm_magVb_bdry`, `KineticTransport.norm_magVf_bdry`,
  `KineticTransport.magVf_magVb_bdry`, `KineticTransport.magVb_magVf_bdry`,
  `KineticTransport.magXf_magXb_bdry`, `KineticTransport.magXb_magXf_bdry`
-/

public section

open MeasureTheory Set Filter
open scoped Topology Real

namespace KineticTransport

/-! ### 1. Closed-Form Magnetic + Gravitational Characteristics -/

/-- Characteristic velocity at time `s` starting from velocity `v` at time `t` under vertical
magnetic field `(0, 0, B₃)` and downward gravity `(0, 0, -g)`. -/
public noncomputable def magCharVel (g B₃ s t : ℝ) (v : Vel3) : Vel3 :=
  WithLp.toLp 2
    ![v 0 * Real.cos (B₃ * (s - t)) + v 1 * Real.sin (B₃ * (s - t)),
      -v 0 * Real.sin (B₃ * (s - t)) + v 1 * Real.cos (B₃ * (s - t)),
      v 2 - g * (s - t)]

/-- Definitional characterization of `magCharVel`. -/
theorem magCharVel_def (g B₃ s t : ℝ) :
    magCharVel g B₃ s t = fun v : Vel3 ↦
      WithLp.toLp 2
        ![v 0 * Real.cos (B₃ * (s - t)) + v 1 * Real.sin (B₃ * (s - t)),
          -v 0 * Real.sin (B₃ * (s - t)) + v 1 * Real.cos (B₃ * (s - t)),
          v 2 - g * (s - t)] := by rfl

@[simp]
theorem magCharVel_apply (g B₃ s t : ℝ) (v : Vel3) (i : Fin 3) :
    magCharVel g B₃ s t v i =
      (![v 0 * Real.cos (B₃ * (s - t)) + v 1 * Real.sin (B₃ * (s - t)),
        -v 0 * Real.sin (B₃ * (s - t)) + v 1 * Real.cos (B₃ * (s - t)),
        v 2 - g * (s - t)] : Fin 3 → ℝ) i := by rfl

/-- Characteristic position at time `s` starting from `(x, v)` at time `t` under vertical
magnetic field `(0, 0, B₃)` and downward gravity `(0, 0, -g)`. -/
public noncomputable def magCharPos (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) : Pos3 :=
  WithLp.toLp 2
    ![x 0 + (v 0 / B₃) * Real.sin (B₃ * (s - t)) +
        (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))),
      x 1 - (v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
        (v 1 / B₃) * Real.sin (B₃ * (s - t)),
      x 2 + v 2 * (s - t) - (g / 2) * (s - t) ^ 2]

/-- Definitional characterization of `magCharPos`. -/
theorem magCharPos_def (g B₃ s t : ℝ) :
    magCharPos g B₃ s t = fun (x : Pos3) (v : Vel3) ↦
      WithLp.toLp 2
        ![x 0 + (v 0 / B₃) * Real.sin (B₃ * (s - t)) +
            (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))),
          x 1 - (v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
            (v 1 / B₃) * Real.sin (B₃ * (s - t)),
          x 2 + v 2 * (s - t) - (g / 2) * (s - t) ^ 2] := by rfl

@[simp]
theorem magCharPos_apply (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) (i : Fin 3) :
    magCharPos g B₃ s t x v i =
      (![x 0 + (v 0 / B₃) * Real.sin (B₃ * (s - t)) +
          (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))),
        x 1 - (v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
          (v 1 / B₃) * Real.sin (B₃ * (s - t)),
        x 2 + v 2 * (s - t) - (g / 2) * (s - t) ^ 2] : Fin 3 → ℝ) i := by rfl

/-- Evaluating `magCharVel` at `s = t` recovers `v`. -/
@[simp]
theorem magCharVel_self (g B₃ t : ℝ) (v : Vel3) :
    magCharVel g B₃ t t v = v := by
  ext i
  fin_cases i <;> simp

/-- Evaluating `magCharPos` at `s = t` recovers `x`. -/
@[simp]
theorem magCharPos_self (g B₃ t : ℝ) (x : Pos3) (v : Vel3) :
    magCharPos g B₃ t t x v = x := by
  ext i
  fin_cases i <;> simp

/-- Time-translation invariance of `magCharVel`. -/
theorem magCharVel_shift (g B₃ s t : ℝ) (v : Vel3) :
    magCharVel g B₃ s t v = magCharVel g B₃ (s - t) 0 v := by
  ext i
  fin_cases i <;> simp

/-- Time-translation invariance of `magCharPos`. -/
theorem magCharPos_shift (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) :
    magCharPos g B₃ s t x v = magCharPos g B₃ (s - t) 0 x v := by
  ext i
  fin_cases i <;> simp

/-- Horizontal lattice shifts commute with `magCharPos`. -/
theorem magCharPos_latticeShift (g B₃ s t : ℝ) (m n : ℤ) (x : Pos3) (v : Vel3) :
    magCharPos g B₃ s t (latticeShift m n x) v =
      latticeShift m n (magCharPos g B₃ s t x v) := by
  ext i
  fin_cases i <;> simp <;> ring

private theorem hasDerivAt_euclideanSpace_iff {f : ℝ → Pos3} {f' : Pos3} {s : ℝ} :
    HasDerivAt f f' s ↔ ∀ i : Fin 3, HasDerivAt (fun τ ↦ f τ i) (f' i) s := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hf
  · intro h
    have hpi : HasDerivAt (fun τ ↦ (f τ).ofLp) f'.ofLp s := hasDerivAt_pi.mpr h
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt s hpi

/-- Time derivative of `magCharPos` equals `magCharVel`. -/
theorem hasDerivAt_magCharPos (g B₃ t : ℝ) (hB₃ : B₃ ≠ 0) (x : Pos3) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun τ ↦ magCharPos g B₃ τ t x v) (magCharVel g B₃ s t v) s := by
  rw [hasDerivAt_euclideanSpace_iff]
  have hlin : HasDerivAt (fun τ : ℝ ↦ B₃ * (τ - t)) B₃ s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul B₃
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (B₃ * (τ - t)))
      (Real.cos (B₃ * (s - t)) * B₃) s := hlin.sin
  have hcos : HasDerivAt (fun τ : ℝ ↦ 1 - Real.cos (B₃ * (τ - t)))
      (Real.sin (B₃ * (s - t)) * B₃) s := by
    have hc := hlin.cos.const_sub 1
    have hrw : -(Real.sin (B₃ * (s - t)) * B₃) = -(Real.sin (B₃ * (s - t)) * B₃) := rfl
    convert hc using 1
    ring
  intro i
  fin_cases i
  · simp only [magCharPos_apply, magCharVel_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    have h0 := ((hsin.const_mul (v 0 / B₃)).const_add (x 0)).add (hcos.const_mul (v 1 / B₃))
    convert h0 using 1
    field_simp [hB₃]
  · simp only [magCharPos_apply, magCharVel_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := ((hcos.const_mul (v 0 / B₃)).const_sub (x 1)).add (hsin.const_mul (v 1 / B₃))
    convert h1 using 1
    field_simp [hB₃]
  · simp only [magCharPos_apply, magCharVel_apply, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val]
    have ht : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 s := by
      simpa using (hasDerivAt_id s).sub_const t
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ - t) ^ 2) (2 * (s - t)) s := by
      have hp := ht.pow 2
      convert hp using 1
      ring
    have h2 := ((ht.const_mul (v 2)).const_add (x 2)).sub (hsq.const_mul (g / 2))
    convert h2 using 1
    ring

/-- Time derivative of `magCharVel` satisfies the Lorentz-plus-gravity ODE
`dV/ds = V × (0, 0, B₃) - (0, 0, g) = (B₃ V₁, -B₃ V₀, -g)`. -/
theorem hasDerivAt_magCharVel (g B₃ t : ℝ) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun τ ↦ magCharVel g B₃ τ t v)
      (WithLp.toLp 2 ![B₃ * magCharVel g B₃ s t v 1, -B₃ * magCharVel g B₃ s t v 0, -g]) s := by
  rw [hasDerivAt_euclideanSpace_iff]
  have hlin : HasDerivAt (fun τ : ℝ ↦ B₃ * (τ - t)) B₃ s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul B₃
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (B₃ * (τ - t)))
      (-Real.sin (B₃ * (s - t)) * B₃) s := hlin.cos
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (B₃ * (τ - t)))
      (Real.cos (B₃ * (s - t)) * B₃) s := hlin.sin
  intro i
  fin_cases i
  · simp only [magCharVel_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0 := (hcos.const_mul (v 0)).add (hsin.const_mul (v 1))
    convert h0 using 1
    ring
  · simp only [magCharVel_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 := (hsin.const_mul (-v 0)).add (hcos.const_mul (v 1))
    convert h1 using 1
    ring
  · simp only [magCharVel_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    have ht : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 s := by
      simpa using (hasDerivAt_id s).sub_const t
    have h2 := (ht.const_mul g).const_sub (v 2)
    convert h2 using 1
    ring

/-- Flow group property for characteristic velocity. -/
theorem magCharVel_group (g B₃ s r t : ℝ) (v : Vel3) :
    magCharVel g B₃ s r (magCharVel g B₃ r t v) = magCharVel g B₃ s t v := by
  have hadd : B₃ * (s - t) = B₃ * (s - r) + B₃ * (r - t) := by ring
  ext i
  fin_cases i
  · simp only [magCharVel_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hadd, Real.cos_add, Real.sin_add]
    ring
  · simp only [magCharVel_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hadd, Real.cos_add, Real.sin_add]
    ring
  · simp only [magCharVel_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    ring

/-- Flow group property for characteristic position. -/
theorem magCharPos_group (g B₃ s r t : ℝ) (x : Pos3) (v : Vel3) :
    magCharPos g B₃ s r (magCharPos g B₃ r t x v) (magCharVel g B₃ r t v) =
      magCharPos g B₃ s t x v := by
  have hadd : B₃ * (s - t) = B₃ * (s - r) + B₃ * (r - t) := by ring
  ext i
  fin_cases i
  · simp only [magCharPos_apply, magCharVel_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hadd, Real.cos_add, Real.sin_add]
    ring
  · simp only [magCharPos_apply, magCharVel_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hadd, Real.cos_add, Real.sin_add]
    ring
  · simp only [magCharPos_apply, magCharVel_apply, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val]
    ring

/-- Conservation of horizontal kinetic energy along magnetic characteristics. -/
theorem magCharVel_horiz_sq (g B₃ s t : ℝ) (v : Vel3) :
    magCharVel g B₃ s t v 0 ^ 2 + magCharVel g B₃ s t v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp only [magCharVel_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs := Real.sin_sq_add_cos_sq (B₃ * (s - t))
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Conservation of vertical mechanical energy along magnetic characteristics. -/
theorem magChar_vert_energy (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) :
    magCharVel g B₃ s t v 2 ^ 2 / 2 + g * magCharPos g B₃ s t x v 2 =
      v 2 ^ 2 / 2 + g * x 2 := by
  simp only [magCharVel_apply, magCharPos_apply, Fin.isValue, Matrix.cons_val]
  ring

private theorem norm_sq_vel3 (v : Vel3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Conservation of total mechanical energy `‖V‖²/2 + g X₂` along magnetic characteristics. -/
theorem magChar_energy (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) :
    ‖magCharVel g B₃ s t v‖ ^ 2 / 2 + g * magCharPos g B₃ s t x v 2 =
      ‖v‖ ^ 2 / 2 + g * x 2 := by
  rw [norm_sq_vel3, norm_sq_vel3]
  have hh := magCharVel_horiz_sq g B₃ s t v
  have hv := magChar_vert_energy g B₃ s t x v
  linarith

/-- Joint continuity of `magCharVel` in `(s, t, v)`. -/
theorem continuous_magCharVel (g B₃ : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ magCharVel g B₃ p.1.1 p.1.2 p.2) := by
  have hpi : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ (magCharVel g B₃ p.1.1 p.1.2 p.2).ofLp) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun p : (ℝ × ℝ) × Vel3 ↦
        p.2 0 * Real.cos (B₃ * (p.1.1 - p.1.2)) + p.2 1 * Real.sin (B₃ * (p.1.1 - p.1.2)))
      have h0 : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 0) :=
        (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd
      have h1 : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 1) :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd
      fun_prop
    · change Continuous (fun p : (ℝ × ℝ) × Vel3 ↦
        -p.2 0 * Real.sin (B₃ * (p.1.1 - p.1.2)) + p.2 1 * Real.cos (B₃ * (p.1.1 - p.1.2)))
      have h0 : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 0) :=
        (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd
      have h1 : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 1) :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_snd
      fun_prop
    · change Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 2 - g * (p.1.1 - p.1.2))
      have h2 : Continuous (fun p : (ℝ × ℝ) × Vel3 ↦ p.2 2) :=
        (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd
      fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

/-- Joint continuity of `magCharPos` in `(s, t, x, v)`. -/
theorem continuous_magCharPos (g B₃ : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦ magCharPos g B₃ p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hpi : Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦
      (magCharPos g B₃ p.1.1 p.1.2 p.2.1 p.2.2).ofLp) := by
    refine continuous_pi fun i ↦ ?_
    have hx : ∀ j : Fin 3, Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦ p.2.1 j) := fun j ↦
      (EuclideanSpace.proj j).continuous.comp (continuous_fst.comp continuous_snd)
    have hv : ∀ j : Fin 3, Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦ p.2.2 j) := fun j ↦
      (EuclideanSpace.proj j).continuous.comp (continuous_snd.comp continuous_snd)
    fin_cases i
    · change Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦
        p.2.1 0 + (p.2.2 0 / B₃) * Real.sin (B₃ * (p.1.1 - p.1.2)) +
          (p.2.2 1 / B₃) * (1 - Real.cos (B₃ * (p.1.1 - p.1.2))))
      have hx0 := hx 0; have hv0 := hv 0; have hv1 := hv 1
      fun_prop
    · change Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦
        p.2.1 1 - (p.2.2 0 / B₃) * (1 - Real.cos (B₃ * (p.1.1 - p.1.2))) +
          (p.2.2 1 / B₃) * Real.sin (B₃ * (p.1.1 - p.1.2)))
      have hx1 := hx 1; have hv0 := hv 0; have hv1 := hv 1
      fun_prop
    · change Continuous (fun p : (ℝ × ℝ) × (Pos3 × Vel3) ↦
        p.2.1 2 + p.2.2 2 * (p.1.1 - p.1.2) - (g / 2) * (p.1.1 - p.1.2) ^ 2)
      have hx2 := hx 2; have hv2 := hv 2
      fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

/-- Descended characteristic position flow on the horizontally-periodic half-space
`𝕋² × ℝ`, constructed via the canonical fundamental-domain lift `torusLift`. -/
public noncomputable def magCharPosHS (g B₃ s t : ℝ)
    (x : PeriodicHalfSpace) (v : Vel3) : PeriodicHalfSpace :=
  projToHalfSpace (magCharPos g B₃ s t
    (WithLp.toLp 2 ![torusLift x.1 0, torusLift x.1 1, x.2]) v)

/-- Definitional characterization of `magCharPosHS`. -/
theorem magCharPosHS_def (g B₃ s t : ℝ) :
    magCharPosHS g B₃ s t = fun (x : PeriodicHalfSpace) (v : Vel3) ↦
      projToHalfSpace (magCharPos g B₃ s t
        (WithLp.toLp 2 ![torusLift x.1 0, torusLift x.1 1, x.2]) v) := by rfl

/-- Explicit torus-translation formula for the horizontal component of `magCharPosHS`. -/
theorem magCharPosHS_fst_apply (g B₃ s t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (i : Fin 2) :
    (magCharPosHS g B₃ s t x v).1 i =
      x.1 i +
        ((![(v 0 / B₃) * Real.sin (B₃ * (s - t)) +
              (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))),
            -(v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
              (v 1 / B₃) * Real.sin (B₃ * (s - t))] : Fin 2 → ℝ) i : AddCircle (1 : ℝ)) := by
  rw [magCharPosHS_def]
  dsimp only
  have hlift : ∀ j : Fin 2, (torusLift x.1 j : AddCircle (1 : ℝ)) = x.1 j := fun j ↦ by
    have h := congrFun (projToBoundary_boundaryLift_torusLift x.1) j
    fin_cases j
    · simpa only [projToBoundary_apply, boundaryLift_apply, Fin.zero_eta, Fin.isValue,
        Fin.val_zero, Matrix.cons_val_zero] using h
    · simpa only [projToBoundary_apply, boundaryLift_apply, Fin.mk_one, Fin.isValue,
        Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_zero] using h
  simp only [projToHalfSpace_apply, projToBoundary_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, magCharPos_apply, Matrix.cons_val_zero]
    have hrw : torusLift x.1 0 + (v 0 / B₃) * Real.sin (B₃ * (s - t)) +
        (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))) =
        torusLift x.1 0 + ((v 0 / B₃) * Real.sin (B₃ * (s - t)) +
        (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t)))) := by ring
    rw [hrw, QuotientAddGroup.mk_add, hlift 0]
  · simp only [Fin.mk_one, Fin.isValue, magCharPos_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have hrw : torusLift x.1 1 - (v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
        (v 1 / B₃) * Real.sin (B₃ * (s - t)) =
        torusLift x.1 1 + (-(v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
        (v 1 / B₃) * Real.sin (B₃ * (s - t))) := by ring
    rw [hrw, QuotientAddGroup.mk_add, hlift 1]

/-- Vertical coordinate of `magCharPosHS`. -/
@[simp]
theorem magCharPosHS_snd (g B₃ s t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    (magCharPosHS g B₃ s t x v).2 = x.2 + v 2 * (s - t) - (g / 2) * (s - t) ^ 2 := by
  simp [magCharPosHS_def, projToHalfSpace_apply, magCharPos_apply]

/-- Lift-independence: `projToHalfSpace` intertwines `magCharPos` and `magCharPosHS`. -/
theorem projToHalfSpace_magCharPos (g B₃ s t : ℝ) (x : Pos3) (v : Vel3) :
    projToHalfSpace (magCharPos g B₃ s t x v) =
      magCharPosHS g B₃ s t (projToHalfSpace x) v := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [magCharPosHS_fst_apply]
    simp only [projToHalfSpace_apply, projToBoundary_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, magCharPos_apply, Matrix.cons_val_zero]
      have hrw : x 0 + (v 0 / B₃) * Real.sin (B₃ * (s - t)) +
          (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t))) =
          x 0 + ((v 0 / B₃) * Real.sin (B₃ * (s - t)) +
          (v 1 / B₃) * (1 - Real.cos (B₃ * (s - t)))) := by ring
      rw [hrw, QuotientAddGroup.mk_add]
    · simp only [Fin.mk_one, Fin.isValue, magCharPos_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hrw : x 1 - (v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
          (v 1 / B₃) * Real.sin (B₃ * (s - t)) =
          x 1 + (-(v 0 / B₃) * (1 - Real.cos (B₃ * (s - t))) +
          (v 1 / B₃) * Real.sin (B₃ * (s - t))) := by ring
      rw [hrw, QuotientAddGroup.mk_add]
  · simp [projToHalfSpace_apply, magCharPosHS_snd, magCharPos_apply]

/-- Evaluating `magCharPosHS` at `s = t` recovers `x`. -/
@[simp]
theorem magCharPosHS_self (g B₃ t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    magCharPosHS g B₃ t t x v = x := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [magCharPosHS_fst_apply]
    fin_cases i <;> simp
  · simp

/-- Time-translation invariance of `magCharPosHS`. -/
theorem magCharPosHS_shift (g B₃ s t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    magCharPosHS g B₃ s t x v = magCharPosHS g B₃ (s - t) 0 x v := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [magCharPosHS_fst_apply, magCharPosHS_fst_apply]
    fin_cases i <;> simp
  · simp

/-- Flow group property for the descended half-space flow `magCharPosHS`. -/
theorem magCharPosHS_group (g B₃ s r t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    magCharPosHS g B₃ s r (magCharPosHS g B₃ r t x v) (magCharVel g B₃ r t v) =
      magCharPosHS g B₃ s t x v := by
  let x0 : Pos3 := WithLp.toLp 2 ![torusLift x.1 0, torusLift x.1 1, x.2]
  have hx : projToHalfSpace x0 = x := by
    refine Prod.ext ?_ (by simp [x0, projToHalfSpace_apply])
    ext i
    have h := congrFun (projToBoundary_boundaryLift_torusLift x.1) i
    fin_cases i
    · simpa only [x0, projToHalfSpace_apply, projToBoundary_apply, boundaryLift_apply,
        Fin.zero_eta, Fin.isValue, Fin.val_zero, Fin.mk_zero, Matrix.cons_val_zero] using h
    · simpa only [x0, projToHalfSpace_apply, projToBoundary_apply, boundaryLift_apply,
        Fin.mk_one, Fin.isValue, Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_zero] using h
  rw [← hx, ← projToHalfSpace_magCharPos, ← projToHalfSpace_magCharPos, magCharPos_group,
    projToHalfSpace_magCharPos]

/-- Joint continuity of `magCharPosHS` in `(s, t, x, v)`. -/
theorem continuous_magCharPosHS (g B₃ : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hfst : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      (magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2).1) := by
    refine continuous_pi fun i ↦ ?_
    have hbase : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦ p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
    have hv0 : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦ p.2.2 0) :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_snd.comp continuous_snd)
    have hv1 : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦ p.2.2 1) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_snd.comp continuous_snd)
    have hquot : Continuous (fun r : ℝ ↦ (r : AddCircle (1 : ℝ))) := continuous_quot_mk
    have hfun : (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
        (magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2).1 i) =
        fun p ↦ p.2.1.1 i +
          ((![(p.2.2 0 / B₃) * Real.sin (B₃ * (p.1.1 - p.1.2)) +
                (p.2.2 1 / B₃) * (1 - Real.cos (B₃ * (p.1.1 - p.1.2))),
              -(p.2.2 0 / B₃) * (1 - Real.cos (B₃ * (p.1.1 - p.1.2))) +
                (p.2.2 1 / B₃) * Real.sin (B₃ * (p.1.1 - p.1.2))] : Fin 2 → ℝ) i :
            AddCircle (1 : ℝ)) := by
      ext p; exact magCharPosHS_fst_apply g B₃ p.1.1 p.1.2 p.2.1 p.2.2 i
    rw [hfun]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact hbase.add (hquot.comp (by fun_prop))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hbase.add (hquot.comp (by fun_prop))
  have hsnd : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      (magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2).2) := by
    have hfun : (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
        (magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2).2) =
        fun p ↦ p.2.1.2 + p.2.2 2 * (p.1.1 - p.1.2) - (g / 2) * (p.1.1 - p.1.2) ^ 2 := by
      ext p; exact magCharPosHS_snd g B₃ p.1.1 p.1.2 p.2.1 p.2.2
    rw [hfun]
    have hx2 : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦ p.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have hv2 : Continuous (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦ p.2.2 2) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_snd.comp continuous_snd)
    fun_prop
  exact hfst.prodMk hsnd

/-- Joint measurability of `magCharPosHS`. -/
theorem measurable_magCharPosHS (g B₃ : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (PeriodicHalfSpace × Vel3) ↦
      magCharPosHS g B₃ p.1.1 p.1.2 p.2.1 p.2.2) :=
  (continuous_magCharPosHS g B₃).measurable

/-! #### Liouville's Theorem for Magnetic Characteristics -/

private noncomputable def magCharFlowCLM (B₃ τ : ℝ) : Pos3 × Vel3 →L[ℝ] Pos3 × Vel3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        (WithLp.toLp 2
          ![p.1 0 + (p.2 0 / B₃) * Real.sin (B₃ * τ) +
              (p.2 1 / B₃) * (1 - Real.cos (B₃ * τ)),
            p.1 1 - (p.2 0 / B₃) * (1 - Real.cos (B₃ * τ)) +
              (p.2 1 / B₃) * Real.sin (B₃ * τ),
            p.1 2 + p.2 2 * τ],
         WithLp.toLp 2
          ![p.2 0 * Real.cos (B₃ * τ) + p.2 1 * Real.sin (B₃ * τ),
            -p.2 0 * Real.sin (B₃ * τ) + p.2 1 * Real.cos (B₃ * τ),
            p.2 2])
      map_add' := fun p q ↦ by
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp <;> ring)
      map_smul' := fun c p ↦ by
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp <;> ring) }

private theorem hasFDerivAt_magCharFlow (g B₃ τ : ℝ) (p : Pos3 × Vel3) :
    HasFDerivAt
      (fun q : Pos3 × Vel3 ↦ (magCharPos g B₃ τ 0 q.1 q.2, magCharVel g B₃ τ 0 q.2))
      (magCharFlowCLM B₃ τ) p := by
  let c : Pos3 × Vel3 :=
    (WithLp.toLp 2 ![0, 0, -(g / 2) * τ ^ 2], WithLp.toLp 2 ![0, 0, -g * τ])
  have heq : (fun q : Pos3 × Vel3 ↦ (magCharPos g B₃ τ 0 q.1 q.2, magCharVel g B₃ τ 0 q.2)) =
      fun q ↦ magCharFlowCLM B₃ τ q + c := by
    ext q : 1
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [magCharFlowCLM, c]; ring)
  rw [heq]
  exact (magCharFlowCLM B₃ τ).hasFDerivAt.add_const c

private theorem det_magCharFlowCLM (B₃ τ : ℝ) :
    (magCharFlowCLM B₃ τ).det = 1 := by
  let b3 : Module.Basis (Fin 3) ℝ Pos3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b6 : Module.Basis (Fin 3 ⊕ Fin 3) ℝ (Pos3 × Vel3) := b3.prod b3
  change LinearMap.det (magCharFlowCLM B₃ τ : Pos3 × Vel3 →ₗ[ℝ] Pos3 × Vel3) = 1
  rw [← LinearMap.det_toMatrix b6]
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(Real.sin (B₃ * τ)) / B₃, (1 - Real.cos (B₃ * τ)) / B₃, 0;
       -(1 - Real.cos (B₃ * τ)) / B₃, (Real.sin (B₃ * τ)) / B₃, 0;
       0, 0, τ]
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.cos (B₃ * τ), Real.sin (B₃ * τ), 0;
       -Real.sin (B₃ * τ), Real.cos (B₃ * τ), 0;
       0, 0, 1]
  have hmat : LinearMap.toMatrix b6 b6 (magCharFlowCLM B₃ τ : Pos3 × Vel3 →ₗ[ℝ] Pos3 × Vel3) =
      Matrix.fromBlocks A B 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [b6, b3, A, B, D, magCharFlowCLM, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_apply] <;>
      ring
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_three]
  simp only [D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const]
  have hcs := Real.sin_sq_add_cos_sq (B₃ * τ)
  nlinarith

/-- Liouville determinant identity: the phase-space Jacobian determinant of the magnetic
characteristic flow equals `1` everywhere. -/
theorem det_fderiv_magCharFlow (g B₃ τ : ℝ) (p : Pos3 × Vel3) :
    (fderiv ℝ (fun q : Pos3 × Vel3 ↦
      (magCharPos g B₃ τ 0 q.1 q.2, magCharVel g B₃ τ 0 q.2)) p).det = 1 := by
  rw [(hasFDerivAt_magCharFlow g B₃ τ p).fderiv, det_magCharFlowCLM]

/-- Liouville's theorem: the magnetic-gravitational characteristic flow preserves Lebesgue
volume on `Pos3 × Vel3`. -/
theorem measurePreserving_magCharFlow (g B₃ τ : ℝ) :
    MeasurePreserving
      (fun p : Pos3 × Vel3 ↦ (magCharPos g B₃ τ 0 p.1 p.2, magCharVel g B₃ τ 0 p.2))
      volume volume := by
  let c : Pos3 × Vel3 :=
    (WithLp.toLp 2 ![0, 0, -(g / 2) * τ ^ 2], WithLp.toLp 2 ![0, 0, -g * τ])
  have heq : (fun p : Pos3 × Vel3 ↦ (magCharPos g B₃ τ 0 p.1 p.2, magCharVel g B₃ τ 0 p.2)) =
      (fun q ↦ q + c) ∘ (magCharFlowCLM B₃ τ) := by
    ext p : 1
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [magCharFlowCLM, c]; ring)
  rw [heq]
  have : (volume : Measure (Pos3 × Vel3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hlin : MeasurePreserving (magCharFlowCLM B₃ τ) volume volume := by
    refine ⟨(magCharFlowCLM B₃ τ).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (magCharFlowCLM B₃ τ).continuous.measurable hs]
    have hdet : LinearMap.det (magCharFlowCLM B₃ τ : Pos3 × Vel3 →ₗ[ℝ] Pos3 × Vel3) = 1 :=
      det_magCharFlowCLM B₃ τ
    have hne : LinearMap.det (magCharFlowCLM B₃ τ : Pos3 × Vel3 →ₗ[ℝ] Pos3 × Vel3) ≠ 0 := by
      rw [hdet]; exact one_ne_zero
    change volume ((magCharFlowCLM B₃ τ : Pos3 × Vel3 →ₗ[ℝ] Pos3 × Vel3) ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearMap volume hne s, hdet]
    simp
  exact (measurePreserving_add_right volume c).comp hlin

/-! ### 2. Exact Backward and Forward Exit Times and Boundary Hit Maps -/

/-- Exact backward exit time `t_b(x₃, v) = (-v₂ + √(v₂² + 2 g x₃)) / g` to reach `x₃ = 0`. -/
public noncomputable def magBackwardExitTime (g : ℝ) (x₃ : ℝ) (v : Vel3) : ℝ :=
  (-v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g

/-- Definitional characterization of `magBackwardExitTime`. -/
theorem magBackwardExitTime_def (g : ℝ) :
    magBackwardExitTime g = fun (x₃ : ℝ) (v : Vel3) ↦
      (-v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g := by rfl

@[simp]
theorem magBackwardExitTime_apply (g : ℝ) (x₃ : ℝ) (v : Vel3) :
    magBackwardExitTime g x₃ v = (-v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g := by rfl

/-- Exact forward exit time `t_f(x₃, v) = (v₂ + √(v₂² + 2 g x₃)) / g` to reach `x₃ = 0`. -/
public noncomputable def magForwardExitTime (g : ℝ) (x₃ : ℝ) (v : Vel3) : ℝ :=
  (v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g

/-- Definitional characterization of `magForwardExitTime`. -/
theorem magForwardExitTime_def (g : ℝ) :
    magForwardExitTime g = fun (x₃ : ℝ) (v : Vel3) ↦
      (v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g := by rfl

@[simp]
theorem magForwardExitTime_apply (g : ℝ) (x₃ : ℝ) (v : Vel3) :
    magForwardExitTime g x₃ v = (v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃)) / g := by rfl

/-- Backward boundary hit position on the universal cover `Pos3`. -/
public noncomputable def magXbCover (g B₃ : ℝ) (x : Pos3) (v : Vel3) : Pos3 :=
  magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v

/-- Definitional characterization of `magXbCover`. -/
theorem magXbCover_def (g B₃ : ℝ) :
    magXbCover g B₃ = fun (x : Pos3) (v : Vel3) ↦
      magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v := by rfl

@[simp]
theorem magXbCover_apply (g B₃ : ℝ) (x : Pos3) (v : Vel3) (i : Fin 3) :
    magXbCover g B₃ x v i =
      magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v i := by rfl

/-- Backward boundary hit velocity in `Vel3`. -/
public noncomputable def magVb (g B₃ : ℝ) (x₃ : ℝ) (v : Vel3) : Vel3 :=
  magCharVel g B₃ (-magBackwardExitTime g x₃ v) 0 v

/-- Definitional characterization of `magVb`. -/
theorem magVb_def (g B₃ : ℝ) :
    magVb g B₃ = fun (x₃ : ℝ) (v : Vel3) ↦
      magCharVel g B₃ (-magBackwardExitTime g x₃ v) 0 v := by rfl

@[simp]
theorem magVb_apply (g B₃ : ℝ) (x₃ : ℝ) (v : Vel3) (i : Fin 3) :
    magVb g B₃ x₃ v i = magCharVel g B₃ (-magBackwardExitTime g x₃ v) 0 v i := by rfl

/-- Forward boundary hit position on the universal cover `Pos3`. -/
public noncomputable def magXfCover (g B₃ : ℝ) (x : Pos3) (v : Vel3) : Pos3 :=
  magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v

/-- Definitional characterization of `magXfCover`. -/
theorem magXfCover_def (g B₃ : ℝ) :
    magXfCover g B₃ = fun (x : Pos3) (v : Vel3) ↦
      magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v := by rfl

@[simp]
theorem magXfCover_apply (g B₃ : ℝ) (x : Pos3) (v : Vel3) (i : Fin 3) :
    magXfCover g B₃ x v i =
      magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v i := by rfl

/-- Forward boundary hit velocity in `Vel3`. -/
public noncomputable def magVf (g B₃ : ℝ) (x₃ : ℝ) (v : Vel3) : Vel3 :=
  magCharVel g B₃ (magForwardExitTime g x₃ v) 0 v

/-- Definitional characterization of `magVf`. -/
theorem magVf_def (g B₃ : ℝ) :
    magVf g B₃ = fun (x₃ : ℝ) (v : Vel3) ↦
      magCharVel g B₃ (magForwardExitTime g x₃ v) 0 v := by rfl

@[simp]
theorem magVf_apply (g B₃ : ℝ) (x₃ : ℝ) (v : Vel3) (i : Fin 3) :
    magVf g B₃ x₃ v i = magCharVel g B₃ (magForwardExitTime g x₃ v) 0 v i := by rfl

/-- Descended backward boundary hit point on `𝕋²`. -/
public noncomputable def magXb (g B₃ : ℝ) (x : PeriodicHalfSpace) (v : Vel3) : PeriodicBoundary :=
  (magCharPosHS g B₃ (-magBackwardExitTime g x.2 v) 0 x v).1

/-- Definitional characterization of `magXb`. -/
theorem magXb_def (g B₃ : ℝ) :
    magXb g B₃ = fun (x : PeriodicHalfSpace) (v : Vel3) ↦
      (magCharPosHS g B₃ (-magBackwardExitTime g x.2 v) 0 x v).1 := by rfl

@[simp]
theorem magXb_apply (g B₃ : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    magXb g B₃ x v = (magCharPosHS g B₃ (-magBackwardExitTime g x.2 v) 0 x v).1 := by rfl

/-- Descended forward boundary hit point on `𝕋²`. -/
public noncomputable def magXf (g B₃ : ℝ) (x : PeriodicHalfSpace) (v : Vel3) : PeriodicBoundary :=
  (magCharPosHS g B₃ (magForwardExitTime g x.2 v) 0 x v).1

/-- Definitional characterization of `magXf`. -/
theorem magXf_def (g B₃ : ℝ) :
    magXf g B₃ = fun (x : PeriodicHalfSpace) (v : Vel3) ↦
      (magCharPosHS g B₃ (magForwardExitTime g x.2 v) 0 x v).1 := by rfl

@[simp]
theorem magXf_apply (g B₃ : ℝ) (x : PeriodicHalfSpace) (v : Vel3) :
    magXf g B₃ x v = (magCharPosHS g B₃ (magForwardExitTime g x.2 v) 0 x v).1 := by rfl

/-- Compatibility of `magXbCover` and `magXb` under `projToBoundary`. -/
theorem projToBoundary_magXbCover (g B₃ : ℝ) (x : Pos3) (v : Vel3) :
    projToBoundary (magXbCover g B₃ x v) = magXb g B₃ (projToHalfSpace x) v := by
  have h := congrArg Prod.fst
    (projToHalfSpace_magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v)
  simpa [magXbCover_def, magXb_def, projToHalfSpace_apply] using h

/-- Compatibility of `magXfCover` and `magXf` under `projToBoundary`. -/
theorem projToBoundary_magXfCover (g B₃ : ℝ) (x : Pos3) (v : Vel3) :
    projToBoundary (magXfCover g B₃ x v) = magXf g B₃ (projToHalfSpace x) v := by
  have h := congrArg Prod.fst
    (projToHalfSpace_magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v)
  simpa [magXfCover_def, magXf_def, projToHalfSpace_apply] using h

private theorem magCharPos_neg_two_factor {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) (τ : ℝ) :
    magCharPos g B₃ (-τ) 0 x v 2 =
      (g / 2) * (magBackwardExitTime g (x 2) v - τ) *
        (τ + magForwardExitTime g (x 2) v) := by
  have hD : 0 ≤ v 2 ^ 2 + 2 * g * x 2 := by nlinarith [sq_nonneg (v 2)]
  set r := Real.sqrt (v 2 ^ 2 + 2 * g * x 2)
  have hsq : r ^ 2 = v 2 ^ 2 + 2 * g * x 2 := Real.sq_sqrt hD
  simp only [magCharPos_apply, magBackwardExitTime_apply, magForwardExitTime_apply,
    Fin.isValue, Matrix.cons_val]
  change x 2 + v 2 * (-τ - 0) - g / 2 * (-τ - 0) ^ 2 =
    g / 2 * ((-v 2 + r) / g - τ) * (τ + (v 2 + r) / g)
  field_simp [hg.ne']
  nlinarith [hsq]

private theorem magCharPos_pos_two_factor {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) (τ : ℝ) :
    magCharPos g B₃ τ 0 x v 2 =
      (g / 2) * (magForwardExitTime g (x 2) v - τ) *
        (τ + magBackwardExitTime g (x 2) v) := by
  have hD : 0 ≤ v 2 ^ 2 + 2 * g * x 2 := by nlinarith [sq_nonneg (v 2)]
  set r := Real.sqrt (v 2 ^ 2 + 2 * g * x 2)
  have hsq : r ^ 2 = v 2 ^ 2 + 2 * g * x 2 := Real.sq_sqrt hD
  simp only [magCharPos_apply, magBackwardExitTime_apply, magForwardExitTime_apply,
    Fin.isValue, Matrix.cons_val]
  change x 2 + v 2 * (τ - 0) - g / 2 * (τ - 0) ^ 2 =
    g / 2 * ((v 2 + r) / g - τ) * (τ + (-v 2 + r) / g)
  field_simp [hg.ne']
  nlinarith [hsq]

/-- Backward exit time is strictly positive in the interior `x₃ > 0`. -/
theorem magBackwardExitTime_pos_of_pos {g x₃ : ℝ} (hg : 0 < g) (hx : 0 < x₃) (v : Vel3) :
    0 < magBackwardExitTime g x₃ v := by
  rw [magBackwardExitTime_apply]
  have hlt : |v 2| < Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hnum : 0 < -v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    linarith [le_abs_self (v 2)]
  exact div_pos hnum hg

/-- Forward exit time is strictly positive in the interior `x₃ > 0`. -/
theorem magForwardExitTime_pos_of_pos {g x₃ : ℝ} (hg : 0 < g) (hx : 0 < x₃) (v : Vel3) :
    0 < magForwardExitTime g x₃ v := by
  rw [magForwardExitTime_apply]
  have hlt : |v 2| < Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hnum : 0 < v 2 + Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    linarith [neg_le_abs (v 2)]
  exact div_pos hnum hg

/-- Backward exit time is nonnegative whenever `x₃ ≥ 0`. -/
theorem magBackwardExitTime_nonneg {g x₃ : ℝ} (hg : 0 < g) (hx : 0 ≤ x₃) (v : Vel3) :
    0 ≤ magBackwardExitTime g x₃ v := by
  rw [magBackwardExitTime_apply]
  have hle : |v 2| ≤ Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact div_nonneg (by linarith [le_abs_self (v 2)]) hg.le

/-- Forward exit time is nonnegative whenever `x₃ ≥ 0`. -/
theorem magForwardExitTime_nonneg {g x₃ : ℝ} (hg : 0 < g) (hx : 0 ≤ x₃) (v : Vel3) :
    0 ≤ magForwardExitTime g x₃ v := by
  rw [magForwardExitTime_apply]
  have hle : |v 2| ≤ Real.sqrt (v 2 ^ 2 + 2 * g * x₃) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact div_nonneg (by linarith [neg_le_abs (v 2)]) hg.le

/-- Exact boundary backward exit time `t_b(0, v) = 2 |v₂| / g` for outgoing velocities. -/
theorem magBackwardExitTime_bdry (g : ℝ) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magBackwardExitTime g 0 v = 2 * |v 2| / g := by
  have hv2 : v 2 < 0 := (mem_outgoingVelSet_iff v).mp hv
  rw [magBackwardExitTime_apply, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hv2]
  ring

/-- Boundary backward exit time at `g = 10` equals `|v₂| / 5`. -/
theorem magBackwardExitTime_bdry_ten {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magBackwardExitTime 10 0 v = |v 2| / 5 := by
  rw [magBackwardExitTime_bdry 10 hv]
  ring

/-- Backward exit time is strictly positive on the boundary for outgoing velocities. -/
theorem magBackwardExitTime_pos_of_outgoing {g : ℝ} (hg : 0 < g) {v : Vel3}
    (hv : v ∈ outgoingVelSet) : 0 < magBackwardExitTime g 0 v := by
  rw [magBackwardExitTime_bdry g hv]
  have hv2 : v 2 < 0 := (mem_outgoingVelSet_iff v).mp hv
  exact div_pos (by linarith [abs_of_neg hv2]) hg

/-- Exact boundary forward exit time `t_f(0, v) = 2 v₂ / g` for incoming velocities. -/
theorem magForwardExitTime_bdry (g : ℝ) {v : Vel3} (hv : v ∈ incomingVelSet) :
    magForwardExitTime g 0 v = 2 * v 2 / g := by
  have hv2 : 0 < v 2 := (mem_incomingVelSet_iff v).mp hv
  rw [magForwardExitTime_apply, mul_zero, add_zero, Real.sqrt_sq hv2.le]
  ring

/-- Forward exit time is strictly positive on the boundary for incoming velocities. -/
theorem magForwardExitTime_pos_of_incoming {g : ℝ} (hg : 0 < g) {v : Vel3}
    (hv : v ∈ incomingVelSet) : 0 < magForwardExitTime g 0 v := by
  rw [magForwardExitTime_bdry g hv]
  have hv2 : 0 < v 2 := (mem_incomingVelSet_iff v).mp hv
  exact div_pos (by linarith) hg

/-- The backward trajectory hits `x₃ = 0` at time `-t_b(x₃, v)`. -/
theorem magCharPos_neg_backwardExitTime_snd {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) :
    magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v 2 = 0 := by
  rw [magCharPos_neg_two_factor hg hx v]
  simp

/-- The forward trajectory hits `x₃ = 0` at time `t_f(x₃, v)`. -/
theorem magCharPos_forwardExitTime_snd {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) :
    magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v 2 = 0 := by
  rw [magCharPos_pos_two_factor hg hx v]
  simp

/-- Along the open interval `(0, t_b)`, the backward trajectory remains strictly inside the
upper half-space `x₃ > 0`. -/
theorem magCharPos_neg_pos_of_mem_Ioo {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (magBackwardExitTime g (x 2) v)) :
    0 < magCharPos g B₃ (-τ) 0 x v 2 := by
  rw [magCharPos_neg_two_factor hg hx v]
  have htf : 0 ≤ magForwardExitTime g (x 2) v := magForwardExitTime_nonneg hg hx v
  have h1 : 0 < g / 2 := half_pos hg
  have h2 : 0 < magBackwardExitTime g (x 2) v - τ := sub_pos.mpr hτ.2
  have h3 : 0 < τ + magForwardExitTime g (x 2) v := by linarith [hτ.1]
  exact mul_pos (mul_pos h1 h2) h3

/-- From an interior point `x₂ > 0`, the backward trajectory stays strictly in `x₃ > 0` on
`[0, t_b)`. -/
theorem magCharPos_neg_pos_of_mem_Ico {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 < x 2)
    (v : Vel3) {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (magBackwardExitTime g (x 2) v)) :
    0 < magCharPos g B₃ (-τ) 0 x v 2 := by
  rw [magCharPos_neg_two_factor hg hx.le v]
  have htf : 0 < magForwardExitTime g (x 2) v := magForwardExitTime_pos_of_pos hg hx v
  exact mul_pos (mul_pos (half_pos hg) (sub_pos.mpr hτ.2)) (by linarith [hτ.1])

/-- Along `(0, t_f)`, the forward trajectory stays strictly inside the upper half-space. -/
theorem magCharPos_pos_of_mem_Ioo {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 ≤ x 2)
    (v : Vel3) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (magForwardExitTime g (x 2) v)) :
    0 < magCharPos g B₃ τ 0 x v 2 := by
  rw [magCharPos_pos_two_factor hg hx v]
  have htb : 0 ≤ magBackwardExitTime g (x 2) v := magBackwardExitTime_nonneg hg hx v
  exact mul_pos (mul_pos (half_pos hg) (sub_pos.mpr hτ.2)) (by linarith [hτ.1])

/-- Variational characterization of the interior backward exit time as a supremum. -/
theorem magBackwardExitTime_eq_sSup_of_pos {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : 0 < x 2)
    (v : Vel3) :
    magBackwardExitTime g (x 2) v =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ico 0 s, 0 < magCharPos g B₃ (-τ) 0 x v 2} := by
  have hset : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ico 0 s, 0 < magCharPos g B₃ (-τ) 0 x v 2} =
      Set.Icc 0 (magBackwardExitTime g (x 2) v) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hs0, hs⟩
      refine ⟨hs0, ?_⟩
      by_contra hlt
      push Not at hlt
      have htb_pos : 0 < magBackwardExitTime g (x 2) v :=
        magBackwardExitTime_pos_of_pos hg hx v
      have hpos := hs (magBackwardExitTime g (x 2) v) ⟨htb_pos.le, hlt⟩
      rw [magCharPos_neg_backwardExitTime_snd hg hx.le v] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨hs0, hsb⟩
      refine ⟨hs0, fun τ hτ ↦
        magCharPos_neg_pos_of_mem_Ico hg hx v ⟨hτ.1, lt_of_lt_of_le hτ.2 hsb⟩⟩
  rw [hset, csSup_Icc (magBackwardExitTime_pos_of_pos hg hx v).le]

/-- Variational characterization of the boundary backward exit time as a supremum. -/
theorem magBackwardExitTime_eq_sSup_bdry {g B₃ : ℝ} (hg : 0 < g) {x : Pos3} (hx : x 2 = 0)
    {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magBackwardExitTime g 0 v =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < magCharPos g B₃ (-τ) 0 x v 2} := by
  have hx0 : 0 ≤ x 2 := by rw [hx]
  have hset : {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Set.Ioo 0 s, 0 < magCharPos g B₃ (-τ) 0 x v 2} =
      Set.Icc 0 (magBackwardExitTime g 0 v) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hs0, hs⟩
      refine ⟨hs0, ?_⟩
      by_contra hlt
      push Not at hlt
      have htb_pos : 0 < magBackwardExitTime g 0 v := magBackwardExitTime_pos_of_outgoing hg hv
      have hpos := hs (magBackwardExitTime g 0 v) ⟨htb_pos, hlt⟩
      have hzero : magCharPos g B₃ (-magBackwardExitTime g 0 v) 0 x v 2 = 0 := by
        have h := magCharPos_neg_backwardExitTime_snd (B₃ := B₃) hg hx0 v
        rwa [hx] at h
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨hs0, hsb⟩
      refine ⟨hs0, fun τ hτ ↦ ?_⟩
      have hτ' : τ ∈ Set.Ioo 0 (magBackwardExitTime g (x 2) v) := by
        rw [hx]
        exact ⟨hτ.1, lt_of_lt_of_le hτ.2 hsb⟩
      exact magCharPos_neg_pos_of_mem_Ioo hg hx0 v hτ'
  rw [hset, csSup_Icc (magBackwardExitTime_pos_of_outgoing hg hv).le]

/-- Vertical velocity reflection at the backward boundary hit for `v ∈ outgoingVelSet`. -/
theorem magVb_bdry_snd {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magVb g B₃ 0 v 2 = -v 2 := by
  have hv2 : v 2 < 0 := (mem_outgoingVelSet_iff v).mp hv
  rw [magVb_apply, magCharVel_apply]
  simp only [Fin.isValue, Matrix.cons_val, sub_zero, magBackwardExitTime_bdry g hv,
    abs_of_neg hv2]
  field_simp [hg.ne']
  ring

/-- The backward boundary hit velocity of an outgoing velocity is incoming. -/
theorem magVb_mem_incomingVelSet {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magVb g B₃ 0 v ∈ incomingVelSet := by
  rw [mem_incomingVelSet_iff, magVb_bdry_snd hg hv]
  linarith [(mem_outgoingVelSet_iff v).mp hv]

/-- Speed conservation at the backward boundary hit: `‖v_b(0, v)‖ = ‖v‖`. -/
theorem norm_magVb_bdry {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    ‖magVb g B₃ 0 v‖ = ‖v‖ := by
  have hsq : ‖magVb g B₃ 0 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vel3, norm_sq_vel3, magVb_bdry_snd hg hv]
    have hh := magCharVel_horiz_sq g B₃ (-magBackwardExitTime g 0 v) 0 v
    simp only [magVb_apply]
    linarith [hh]
  have h1 : 0 ≤ ‖magVb g B₃ 0 v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- First horizontal coordinate of the backward boundary hit map when `x₂ = 0`. -/
theorem magXbCover_bdry_zero (g B₃ : ℝ) {x : Pos3} (hx : x 2 = 0) (v : Vel3) :
    magXbCover g B₃ x v 0 =
      x 0 + v 1 / B₃ - (v 1 / B₃) * Real.cos (B₃ * magBackwardExitTime g 0 v) -
        (v 0 / B₃) * Real.sin (B₃ * magBackwardExitTime g 0 v) := by
  simp only [magXbCover_apply, magCharPos_apply, hx, Fin.isValue, Matrix.cons_val_zero,
    sub_zero, mul_neg, Real.sin_neg, Real.cos_neg]
  ring

/-- Second horizontal coordinate of the backward boundary hit map when `x₂ = 0`. -/
theorem magXbCover_bdry_one (g B₃ : ℝ) {x : Pos3} (hx : x 2 = 0) (v : Vel3) :
    magXbCover g B₃ x v 1 =
      x 1 - v 0 / B₃ + (v 0 / B₃) * Real.cos (B₃ * magBackwardExitTime g 0 v) -
        (v 1 / B₃) * Real.sin (B₃ * magBackwardExitTime g 0 v) := by
  simp only [magXbCover_apply, magCharPos_apply, hx, Fin.isValue, Matrix.cons_val_one,
    Matrix.cons_val_zero, sub_zero, mul_neg, Real.sin_neg, Real.cos_neg]
  ring

/-- Vertical velocity reflection at the forward boundary hit for `v ∈ incomingVelSet`. -/
theorem magVf_bdry_snd {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ incomingVelSet) :
    magVf g B₃ 0 v 2 = -v 2 := by
  rw [magVf_apply, magCharVel_apply]
  simp only [Fin.isValue, Matrix.cons_val, sub_zero, magForwardExitTime_bdry g hv]
  field_simp [hg.ne']
  ring

/-- The forward boundary hit velocity of an incoming velocity is outgoing. -/
theorem magVf_mem_outgoingVelSet {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ incomingVelSet) :
    magVf g B₃ 0 v ∈ outgoingVelSet := by
  rw [mem_outgoingVelSet_iff, magVf_bdry_snd hg hv]
  linarith [(mem_incomingVelSet_iff v).mp hv]

/-- Speed conservation at the forward boundary hit: `‖v_f(0, v)‖ = ‖v‖`. -/
theorem norm_magVf_bdry {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ incomingVelSet) :
    ‖magVf g B₃ 0 v‖ = ‖v‖ := by
  have hsq : ‖magVf g B₃ 0 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vel3, norm_sq_vel3, magVf_bdry_snd hg hv]
    have hh := magCharVel_horiz_sq g B₃ (magForwardExitTime g 0 v) 0 v
    simp only [magVf_apply]
    linarith [hh]
  have h1 : 0 ≤ ‖magVf g B₃ 0 v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- Forward-after-backward velocity identity on the boundary. -/
theorem magVf_magVb_bdry {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magVf g B₃ 0 (magVb g B₃ 0 v) = v := by
  have hinc := magVb_mem_incomingVelSet (B₃ := B₃) hg hv
  have htf : magForwardExitTime g 0 (magVb g B₃ 0 v) = magBackwardExitTime g 0 v := by
    rw [magForwardExitTime_bdry g hinc, magVb_bdry_snd hg hv,
      magBackwardExitTime_bdry g hv, abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]
  change magCharVel g B₃ (magForwardExitTime g 0 (magVb g B₃ 0 v)) 0 (magVb g B₃ 0 v) = v
  rw [htf, magVb_def]
  calc magCharVel g B₃ (magBackwardExitTime g 0 v) 0
        (magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v)
      = magCharVel g B₃ 0 (-magBackwardExitTime g 0 v)
          (magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v) := by
          rw [magCharVel_shift g B₃ 0 (-magBackwardExitTime g 0 v)]; simp
    _ = magCharVel g B₃ 0 0 v := magCharVel_group g B₃ 0 (-magBackwardExitTime g 0 v) 0 v
    _ = v := magCharVel_self g B₃ 0 v

/-- Backward-after-forward velocity identity on the boundary. -/
theorem magVb_magVf_bdry {g B₃ : ℝ} (hg : 0 < g) {v : Vel3} (hv : v ∈ incomingVelSet) :
    magVb g B₃ 0 (magVf g B₃ 0 v) = v := by
  have hout := magVf_mem_outgoingVelSet (B₃ := B₃) hg hv
  have htb : magBackwardExitTime g 0 (magVf g B₃ 0 v) = magForwardExitTime g 0 v := by
    rw [magBackwardExitTime_bdry g hout, magVf_bdry_snd hg hv,
      magForwardExitTime_bdry g hv, abs_neg, abs_of_pos ((mem_incomingVelSet_iff v).mp hv)]
  change magCharVel g B₃ (-magBackwardExitTime g 0 (magVf g B₃ 0 v)) 0 (magVf g B₃ 0 v) = v
  rw [htb, magVf_def]
  calc magCharVel g B₃ (-magForwardExitTime g 0 v) 0
        (magCharVel g B₃ (magForwardExitTime g 0 v) 0 v)
      = magCharVel g B₃ 0 (magForwardExitTime g 0 v)
          (magCharVel g B₃ (magForwardExitTime g 0 v) 0 v) := by
          rw [magCharVel_shift g B₃ 0 (magForwardExitTime g 0 v)]; simp
    _ = magCharVel g B₃ 0 0 v := magCharVel_group g B₃ 0 (magForwardExitTime g 0 v) 0 v
    _ = v := magCharVel_self g B₃ 0 v

/-- Forward-after-backward boundary hit position identity on `𝕋²`. -/
theorem magXf_magXb_bdry {g B₃ : ℝ} (hg : 0 < g) (y : PeriodicBoundary)
    {v : Vel3} (hv : v ∈ outgoingVelSet) :
    magXf g B₃ (magXb g B₃ (y, 0) v, 0) (magVb g B₃ 0 v) = y := by
  have hinc := magVb_mem_incomingVelSet (B₃ := B₃) hg hv
  have htf : magForwardExitTime g 0 (magVb g B₃ 0 v) = magBackwardExitTime g 0 v := by
    rw [magForwardExitTime_bdry g hinc, magVb_bdry_snd hg hv,
      magBackwardExitTime_bdry g hv, abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]
  have hsnd : (magCharPosHS g B₃ (-magBackwardExitTime g 0 v) 0 (y, 0) v).2 = 0 := by
    rw [magCharPosHS_snd, magBackwardExitTime_bdry g hv,
      abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]
    field_simp [hg.ne']
    ring
  have hpair : (magXb g B₃ (y, 0) v, (0 : ℝ)) =
      magCharPosHS g B₃ (-magBackwardExitTime g 0 v) 0 (y, 0) v :=
    Prod.ext rfl hsnd.symm
  rw [magXf_apply, htf, hpair, magVb_def]
  have hshift : magCharPosHS g B₃ (magBackwardExitTime g 0 v) 0
      (magCharPosHS g B₃ (-magBackwardExitTime g 0 v) 0 (y, 0) v)
      (magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v) = (y, 0) := by
    calc magCharPosHS g B₃ (magBackwardExitTime g 0 v) 0
          (magCharPosHS g B₃ (-magBackwardExitTime g 0 v) 0 (y, 0) v)
          (magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v)
        = magCharPosHS g B₃ 0 (-magBackwardExitTime g 0 v)
            (magCharPosHS g B₃ (-magBackwardExitTime g 0 v) 0 (y, 0) v)
            (magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v) := by
            rw [magCharPosHS_shift g B₃ 0 (-magBackwardExitTime g 0 v)]; simp
      _ = magCharPosHS g B₃ 0 0 (y, 0) v :=
            magCharPosHS_group g B₃ 0 (-magBackwardExitTime g 0 v) 0 (y, 0) v
      _ = (y, 0) := magCharPosHS_self g B₃ 0 (y, 0) v
  exact congrArg Prod.fst hshift

/-- Backward-after-forward boundary hit position identity on `𝕋²`. -/
theorem magXb_magXf_bdry {g B₃ : ℝ} (hg : 0 < g) (y : PeriodicBoundary)
    {v : Vel3} (hv : v ∈ incomingVelSet) :
    magXb g B₃ (magXf g B₃ (y, 0) v, 0) (magVf g B₃ 0 v) = y := by
  have hout := magVf_mem_outgoingVelSet (B₃ := B₃) hg hv
  have htb : magBackwardExitTime g 0 (magVf g B₃ 0 v) = magForwardExitTime g 0 v := by
    rw [magBackwardExitTime_bdry g hout, magVf_bdry_snd hg hv,
      magForwardExitTime_bdry g hv, abs_neg, abs_of_pos ((mem_incomingVelSet_iff v).mp hv)]
  have hsnd : (magCharPosHS g B₃ (magForwardExitTime g 0 v) 0 (y, 0) v).2 = 0 := by
    rw [magCharPosHS_snd, magForwardExitTime_bdry g hv]
    field_simp [hg.ne']
    ring
  have hpair : (magXf g B₃ (y, 0) v, (0 : ℝ)) =
      magCharPosHS g B₃ (magForwardExitTime g 0 v) 0 (y, 0) v :=
    Prod.ext rfl hsnd.symm
  rw [magXb_apply, htb, hpair, magVf_def]
  have hshift : magCharPosHS g B₃ (-magForwardExitTime g 0 v) 0
      (magCharPosHS g B₃ (magForwardExitTime g 0 v) 0 (y, 0) v)
      (magCharVel g B₃ (magForwardExitTime g 0 v) 0 v) = (y, 0) := by
    calc magCharPosHS g B₃ (-magForwardExitTime g 0 v) 0
          (magCharPosHS g B₃ (magForwardExitTime g 0 v) 0 (y, 0) v)
          (magCharVel g B₃ (magForwardExitTime g 0 v) 0 v)
        = magCharPosHS g B₃ 0 (magForwardExitTime g 0 v)
            (magCharPosHS g B₃ (magForwardExitTime g 0 v) 0 (y, 0) v)
            (magCharVel g B₃ (magForwardExitTime g 0 v) 0 v) := by
            rw [magCharPosHS_shift g B₃ 0 (magForwardExitTime g 0 v)]; simp
      _ = magCharPosHS g B₃ 0 0 (y, 0) v :=
            magCharPosHS_group g B₃ 0 (magForwardExitTime g 0 v) 0 (y, 0) v
      _ = (y, 0) := magCharPosHS_self g B₃ 0 (y, 0) v
  exact congrArg Prod.fst hshift

end KineticTransport
