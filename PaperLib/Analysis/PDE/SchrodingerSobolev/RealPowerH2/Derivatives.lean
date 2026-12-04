module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real Derivatives and Smooth Regularization of `z ↦ |z|^{p - 1} z` (`p ≥ 2`)

This module develops the exact first and second real Fréchet derivatives of the gauge-invariant
complex power nonlinearity `complexPowerNonlin p z = ‖z‖^{p - 1} z` for real exponents `p ≥ 2`,
together with its smooth regularization `complexPowerReg p δ z = (‖z‖² + δ²)^{(p - 1) / 2} z`:

* `TauCeti.complexPowerNonlinD1`, `TauCeti.complexPowerNonlinD2`: exact first and second real
  directional derivatives of `complexPowerNonlin p`, guarded by `0` at `z = 0`.
* `TauCeti.norm_complexPowerNonlinD1_le`, `TauCeti.norm_complexPowerNonlinD2_le`: sharp
  homogeneous pointwise bounds `O(‖z‖^{p - 1})` and `O(‖z‖^{p - 2})`.
* `TauCeti.norm_complexPowerNonlinD1_sub_le`: local Lipschitz bound for `complexPowerNonlinD1 p`
  with factor `(max ‖z‖ ‖w‖)^{p - 2}`.
* `TauCeti.continuous_complexPowerNonlinD1`, `TauCeti.continuousAt_complexPowerNonlinD2`:
  continuity of `D1` everywhere on `ℂ` (`p > 1`) and of `D2` away from `0`.
* `TauCeti.complexPowerReg`, `TauCeti.complexPowerRegD1`, `TauCeti.complexPowerRegD2`,
  `TauCeti.hasFDerivAt_complexPowerReg`, `TauCeti.hasFDerivAt_complexPowerRegD1`: smooth
  regularization and its exact first and second derivatives with uniform bounds and pointwise
  convergence as `δ → 0⁺`.
-/

public section

noncomputable section

open Filter Topology PaperLib.Analysis.PDE.SchrodingerSobolev

namespace TauCeti

section ComplexPowerDerivs

/-- First real directional derivative of `complexPowerNonlin p z = ‖z‖^{p - 1} z` at `z` in
direction `h`, guarded by `0` at `z = 0`. -/
def complexPowerNonlinD1 (p : ℝ) (z h : ℂ) : ℂ :=
  if z = 0 then 0
  else ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * h +
    (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerNonlinD1`. -/
theorem complexPowerNonlinD1_def (p : ℝ) (z h : ℂ) :
    complexPowerNonlinD1 p z h =
      if z = 0 then 0
      else ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * h +
        (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerNonlinD1_zero_left (p : ℝ) (h : ℂ) :
    complexPowerNonlinD1 p 0 h = 0 := by
  simp [complexPowerNonlinD1_def]

@[simp]
theorem complexPowerNonlinD1_zero_right (p : ℝ) (z : ℂ) :
    complexPowerNonlinD1 p z 0 = 0 := by
  by_cases hz : z = 0 <;> simp [complexPowerNonlinD1_def, hz]

theorem complexPowerNonlinD1_add_right (p : ℝ) (z h₁ h₂ : ℂ) :
    complexPowerNonlinD1 p z (h₁ + h₂) =
      complexPowerNonlinD1 p z h₁ + complexPowerNonlinD1 p z h₂ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPowerNonlinD1_def, hz, ↓reduceIte, inner_add_right, mul_add,
      Complex.ofReal_add]
    ring

theorem complexPowerNonlinD1_sub_right (p : ℝ) (z h₁ h₂ : ℂ) :
    complexPowerNonlinD1 p z (h₁ - h₂) =
      complexPowerNonlinD1 p z h₁ - complexPowerNonlinD1 p z h₂ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPowerNonlinD1_def, hz, ↓reduceIte, inner_sub_right, mul_sub,
      Complex.ofReal_sub]
    ring

/-- Sharp homogeneous norm bound `‖D F_p(z)[h]‖ ≤ p * ‖z‖ ^ (p - 1) * ‖h‖` for `p ≥ 1`. -/
theorem norm_complexPowerNonlinD1_le {p : ℝ} (hp : 1 ≤ p) (z h : ℂ) :
    ‖complexPowerNonlinD1 p z h‖ ≤ p * ‖z‖ ^ (p - 1) * ‖h‖ := by
  by_cases hz : z = 0
  · subst hz; simp only [complexPowerNonlinD1_zero_left, norm_zero]
    positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [complexPowerNonlinD1_def, hz, ↓reduceIte]
  have h1 : ‖((‖z‖ ^ (p - 1) : ℝ) : ℂ) * h‖ = ‖z‖ ^ (p - 1) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * z‖ ≤
      (p - 1) * ‖z‖ ^ (p - 1) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ p - 1),
      abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
    have hcs : |inner ℝ z h| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
    calc (p - 1) * ‖z‖ ^ (p - 3) * |inner ℝ z h| * ‖z‖
        ≤ (p - 1) * ‖z‖ ^ (p - 3) * (‖z‖ * ‖h‖) * ‖z‖ := by gcongr
      _ = (p - 1) * (‖z‖ ^ (p - 3) * ‖z‖ ^ (2 : ℝ)) * ‖h‖ := by
            rw [Real.rpow_two]; ring
      _ = (p - 1) * ‖z‖ ^ (p - 1) * ‖h‖ := by
            rw [← Real.rpow_add hzpos, show p - 3 + 2 = p - 1 by ring]
  calc ‖((‖z‖ ^ (p - 1) : ℝ) : ℂ) * h +
          (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * z‖
      ≤ ‖((‖z‖ ^ (p - 1) : ℝ) : ℂ) * h‖ +
          ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * z‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ (p - 1) * ‖h‖ + (p - 1) * ‖z‖ ^ (p - 1) * ‖h‖ := by rw [h1]; gcongr
    _ = p * ‖z‖ ^ (p - 1) * ‖h‖ := by ring

/-- Second real directional derivative of `complexPowerNonlin p z = ‖z‖^{p - 1} z` at `z` in
directions `h, k`, guarded by `0` at `z = 0`. -/
def complexPowerNonlinD2 (p : ℝ) (z h k : ℂ) : ℂ :=
  if z = 0 then 0
  else (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h +
    (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k +
    (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z +
    (((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerNonlinD2`. -/
theorem complexPowerNonlinD2_def (p : ℝ) (z h k : ℂ) :
    complexPowerNonlinD2 p z h k =
      if z = 0 then 0
      else (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h +
        (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k +
        (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z +
        (((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerNonlinD2_zero_fst (p : ℝ) (h k : ℂ) :
    complexPowerNonlinD2 p 0 h k = 0 := by
  simp [complexPowerNonlinD2_def]

@[simp]
theorem complexPowerNonlinD2_zero_snd (p : ℝ) (z k : ℂ) :
    complexPowerNonlinD2 p z 0 k = 0 := by
  by_cases hz : z = 0 <;> simp [complexPowerNonlinD2_def, hz]

@[simp]
theorem complexPowerNonlinD2_zero_thd (p : ℝ) (z h : ℂ) :
    complexPowerNonlinD2 p z h 0 = 0 := by
  by_cases hz : z = 0 <;> simp [complexPowerNonlinD2_def, hz]

theorem complexPowerNonlinD2_add_snd (p : ℝ) (z h₁ h₂ k : ℂ) :
    complexPowerNonlinD2 p z (h₁ + h₂) k =
      complexPowerNonlinD2 p z h₁ k + complexPowerNonlinD2 p z h₂ k := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPowerNonlinD2_def, hz, ↓reduceIte, inner_add_right, inner_add_left,
      mul_add, add_mul, Complex.ofReal_add]
    ring

theorem complexPowerNonlinD2_sub_snd (p : ℝ) (z h₁ h₂ k : ℂ) :
    complexPowerNonlinD2 p z (h₁ - h₂) k =
      complexPowerNonlinD2 p z h₁ k - complexPowerNonlinD2 p z h₂ k := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPowerNonlinD2_def, hz, ↓reduceIte, inner_sub_right, inner_sub_left,
      mul_sub, sub_mul, Complex.ofReal_sub]
    ring

theorem complexPowerNonlinD2_sub_thd (p : ℝ) (z h k₁ k₂ : ℂ) :
    complexPowerNonlinD2 p z h (k₁ - k₂) =
      complexPowerNonlinD2 p z h k₁ - complexPowerNonlinD2 p z h k₂ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexPowerNonlinD2_def, hz, ↓reduceIte, inner_sub_right,
      mul_sub, sub_mul, Complex.ofReal_sub]
    ring

/-- Homogeneous norm bound
`‖D² F_p(z)[h, k]‖ ≤ (p - 1) * (3 + |p - 3|) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖` for `p ≥ 2`. -/
theorem norm_complexPowerNonlinD2_le {p : ℝ} (hp : 2 ≤ p) (z h k : ℂ) :
    ‖complexPowerNonlinD2 p z h k‖ ≤
      (p - 1) * (3 + |p - 3|) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by
  by_cases hz : z = 0
  · subst hz; simp only [complexPowerNonlinD2_zero_fst, norm_zero]
    have hp1 : 0 ≤ p - 1 := by linarith
    have hp2 : 0 ≤ (0 : ℝ) ^ (p - 2) := Real.rpow_nonneg le_rfl _
    positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [complexPowerNonlinD2_def, hz, ↓reduceIte]
  have hp1 : 0 ≤ p - 1 := by linarith
  have hrpow1 : ‖z‖ ^ (p - 3) * ‖z‖ = ‖z‖ ^ (p - 2) := by
    calc ‖z‖ ^ (p - 3) * ‖z‖
        = ‖z‖ ^ (p - 3) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ (p - 2) := by rw [← Real.rpow_add hzpos, show p - 3 + 1 = p - 2 by ring]
  have hrpow3 : ‖z‖ ^ (p - 5) * ‖z‖ * ‖z‖ * ‖z‖ = ‖z‖ ^ (p - 2) := by
    calc ‖z‖ ^ (p - 5) * ‖z‖ * ‖z‖ * ‖z‖
        = ‖z‖ ^ (p - 5) * ‖z‖ ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ = ‖z‖ ^ (p - 2) := by rw [← Real.rpow_add hzpos, show p - 5 + 3 = p - 2 by ring]
  have ht1 : ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h‖ ≤
      (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
    calc (p - 1) * ‖z‖ ^ (p - 3) * |inner ℝ z k| * ‖h‖
        ≤ (p - 1) * ‖z‖ ^ (p - 3) * (‖z‖ * ‖k‖) * ‖h‖ := by
            gcongr; exact abs_real_inner_le_norm z k
      _ = (p - 1) * (‖z‖ ^ (p - 3) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ = (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by rw [hrpow1]
  have ht2 : ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k‖ ≤
      (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
    calc (p - 1) * ‖z‖ ^ (p - 3) * |inner ℝ z h| * ‖k‖
        ≤ (p - 1) * ‖z‖ ^ (p - 3) * (‖z‖ * ‖h‖) * ‖k‖ := by
            gcongr; exact abs_real_inner_le_norm z h
      _ = (p - 1) * (‖z‖ ^ (p - 3) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ = (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by rw [hrpow1]
  have ht3 : ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z‖ ≤
      (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
    calc (p - 1) * ‖z‖ ^ (p - 3) * |inner ℝ h k| * ‖z‖
        ≤ (p - 1) * ‖z‖ ^ (p - 3) * (‖h‖ * ‖k‖) * ‖z‖ := by
            gcongr; exact abs_real_inner_le_norm h k
      _ = (p - 1) * (‖z‖ ^ (p - 3) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ = (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by rw [hrpow1]
  have ht4 : ‖(((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ ≤
      (p - 1) * |p - 3| * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hp1, abs_of_nonneg (Real.rpow_nonneg hzpos.le _)]
    calc (p - 1) * |p - 3| * ‖z‖ ^ (p - 5) * |inner ℝ z h| * |inner ℝ z k| * ‖z‖
        ≤ (p - 1) * |p - 3| * ‖z‖ ^ (p - 5) * (‖z‖ * ‖h‖) * (‖z‖ * ‖k‖) * ‖z‖ := by
            gcongr
            · exact abs_real_inner_le_norm z h
            · exact abs_real_inner_le_norm z k
      _ = (p - 1) * |p - 3| * (‖z‖ ^ (p - 5) * ‖z‖ * ‖z‖ * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ = (p - 1) * |p - 3| * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by rw [hrpow3]
  calc ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h +
          (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k +
          (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z +
          (((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖
      ≤ ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h +
            (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k +
            (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ :=
            norm_add_le _ _
    _ ≤ ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h +
            (((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k‖ +
          ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ := by
            gcongr; exact norm_add_le _ _
    _ ≤ ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h‖ +
          ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k‖ +
          ‖(((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ := by
            gcongr; exact norm_add_le _ _
    _ ≤ (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ +
          (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ +
          (p - 1) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ +
          (p - 1) * |p - 3| * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by gcongr
    _ = (p - 1) * (3 + |p - 3|) * ‖z‖ ^ (p - 2) * ‖h‖ * ‖k‖ := by ring

/-- Continuity of `z ↦ complexPowerNonlinD2 p z h k` at every nonzero `z : ℂ`. -/
theorem continuousAt_complexPowerNonlinD2 (p : ℝ) {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    ContinuousAt (fun w : ℂ ↦ complexPowerNonlinD2 p w h k) z := by
  have heq : (fun w : ℂ ↦ complexPowerNonlinD2 p w h k) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ w k : ℝ) : ℂ) * h +
        (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ w h : ℝ) : ℂ) * k +
        (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * w +
        (((p - 1) * (p - 3) * ‖w‖ ^ (p - 5) * inner ℝ w h * inner ℝ w k : ℝ) : ℂ) * w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [complexPowerNonlinD2_def, hw]
  refine ContinuousAt.congr ?_ heq.symm
  have hnorm_ne : ‖z‖ ≠ 0 := (norm_pos_iff.2 hz).ne'
  have hr3 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 3)) z :=
    (Real.continuousAt_rpow_const ‖z‖ (p - 3) (Or.inl hnorm_ne)).comp continuous_norm.continuousAt
  have hr5 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 5)) z :=
    (Real.continuousAt_rpow_const ‖z‖ (p - 5) (Or.inl hnorm_ne)).comp continuous_norm.continuousAt
  have hi_k : ContinuousAt (fun w : ℂ ↦ inner ℝ w k) z :=
    (continuous_id.inner continuous_const).continuousAt
  have hi_h : ContinuousAt (fun w : ℂ ↦ inner ℝ w h) z :=
    (continuous_id.inner continuous_const).continuousAt
  have hc1 : ContinuousAt (fun w : ℂ ↦ (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ w k : ℝ) : ℂ) * h) z :=
    (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul hr3).mul hi_k)).mul
      continuousAt_const
  have hc2 : ContinuousAt (fun w : ℂ ↦ (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ w h : ℝ) : ℂ) * k) z :=
    (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.mul hr3).mul hi_h)).mul
      continuousAt_const
  have hc3 : ContinuousAt (fun w : ℂ ↦ (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * w) z :=
    (Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hr3).mul continuousAt_const)).mul continuousAt_id
  have hc4 : ContinuousAt
      (fun w : ℂ ↦ (((p - 1) * (p - 3) * ‖w‖ ^ (p - 5) * inner ℝ w h * inner ℝ w k : ℝ) : ℂ) * w)
      z :=
    (Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_const.mul hr5).mul hi_h).mul hi_k)).mul continuousAt_id
  exact ((hc1.add hc2).add hc3).add hc4

/-- Continuity of `z ↦ complexPowerNonlinD1 p z h` everywhere on `ℂ` for `p > 1`. -/
theorem continuous_complexPowerNonlinD1 {p : ℝ} (hp : 1 < p) (h : ℂ) :
    Continuous (fun z : ℂ ↦ complexPowerNonlinD1 p z h) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    have hlim : Tendsto (fun w : ℂ ↦ p * ‖w‖ ^ (p - 1) * ‖h‖) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (p - 1)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℝ) ^ (p - 1))) := by
        have hc : Continuous (fun w : ℂ ↦ ‖w‖ ^ (p - 1)) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
        simpa using hc.tendsto (0 : ℂ)
      rw [Real.zero_rpow (by linarith)] at h0
      simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
    refine ⟨δ, hδ, fun {w} hw ↦ ?_⟩
    rw [complexPowerNonlinD1_zero_left, dist_zero_right]
    have h1 := norm_complexPowerNonlinD1_le hp.le w h
    have h2 := hδb hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact h1.trans_lt h2
  · have heq : (fun w : ℂ ↦ complexPowerNonlinD1 p w h) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((‖w‖ ^ (p - 1) : ℝ) : ℂ) * h +
          (((p - 1) * ‖w‖ ^ (p - 3) * inner ℝ w h : ℝ) : ℂ) * w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [complexPowerNonlinD1_def, hw]
    refine ContinuousAt.congr ?_ heq.symm
    have hnorm_ne : ‖z‖ ≠ 0 := (norm_pos_iff.2 hz).ne'
    have hr1 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 1)) z :=
      (Real.continuousAt_rpow_const ‖z‖ (p - 1) (Or.inl hnorm_ne)).comp continuous_norm.continuousAt
    have hr3 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 3)) z :=
      (Real.continuousAt_rpow_const ‖z‖ (p - 3) (Or.inl hnorm_ne)).comp continuous_norm.continuousAt
    have hi_h : ContinuousAt (fun w : ℂ ↦ inner ℝ w h) z :=
      (continuous_id.inner continuous_const).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp hr1 |>.mul continuousAt_const).add
      ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul hr3).mul hi_h)).mul continuousAt_id)

/-! #### Smooth regularization `F_{p, δ}(z) = (‖z‖² + δ²)^{(p - 1) / 2} z` -/

/-- Smooth regularization `F_{p, δ}(z) = (‖z‖² + δ²)^{(p - 1) / 2} z` of `complexPowerNonlin p`. -/
def complexPowerReg (p δ : ℝ) (z : ℂ) : ℂ :=
  (((‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerReg`. -/
theorem complexPowerReg_def (p δ : ℝ) (z : ℂ) :
    complexPowerReg p δ z = (((‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerReg_zero (p δ : ℝ) : complexPowerReg p δ 0 = 0 := by
  simp [complexPowerReg_def]

/-- First real directional derivative of `complexPowerReg p δ` at `z` in direction `h`. -/
def complexPowerRegD1 (p δ : ℝ) (z h : ℂ) : ℂ :=
  (((‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) : ℝ) : ℂ) * h +
    (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerRegD1`. -/
theorem complexPowerRegD1_def (p δ : ℝ) (z h : ℂ) :
    complexPowerRegD1 p δ z h =
      (((‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) : ℝ) : ℂ) * h +
        (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerRegD1_zero_right (p δ : ℝ) (z : ℂ) : complexPowerRegD1 p δ z 0 = 0 := by
  simp [complexPowerRegD1_def]

/-- Second real directional derivative of `complexPowerReg p δ` at `z` in directions `h, k`. -/
def complexPowerRegD2 (p δ : ℝ) (z h k : ℂ) : ℂ :=
  (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h +
    (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k +
    (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z +
    (((p - 1) * (p - 3) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 5) / 2) * inner ℝ z h *
      inner ℝ z k : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerRegD2`. -/
theorem complexPowerRegD2_def (p δ : ℝ) (z h k : ℂ) :
    complexPowerRegD2 p δ z h k =
      (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h +
        (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k +
        (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z +
        (((p - 1) * (p - 3) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 5) / 2) * inner ℝ z h *
          inner ℝ z k : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerRegD2_zero_mid (p δ : ℝ) (z k : ℂ) : complexPowerRegD2 p δ z 0 k = 0 := by
  simp [complexPowerRegD2_def]

@[simp]
theorem complexPowerRegD2_zero_right (p δ : ℝ) (z h : ℂ) : complexPowerRegD2 p δ z h 0 = 0 := by
  simp [complexPowerRegD2_def]

private theorem hasFDerivAt_norm_sq_add_rpow {δ : ℝ} (hδ : δ ≠ 0) (a : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2 + δ ^ 2) ^ a)
      ((2 * a * (‖z‖ ^ 2 + δ ^ 2) ^ (a - 1)) • innerSL ℝ z) z := by
  have hpos : 0 < ‖z‖ ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ)
  have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2 + δ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have hnsq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      have hi := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
      have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ inner ℝ (id w) (id w) := by
        ext w; simp
      rw [heq]
      refine hi.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, two_smul, add_apply,
        innerSL_apply_apply, real_inner_comm w z]
    simpa using hnsq.add_const (δ ^ 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * (‖z‖ ^ 2 + δ ^ 2) ^ (a - 1)) (‖z‖ ^ 2 + δ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  refine (h2.comp_hasFDerivAt z h1).congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Exact real Fréchet derivative of `complexPowerReg p δ` for `δ ≠ 0`. -/
theorem hasFDerivAt_complexPowerReg (p : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (z : ℂ) :
    HasFDerivAt (complexPowerReg p δ)
      (((‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) : ℝ) • ContinuousLinearMap.id ℝ ℂ +
        (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ z).smulRight z) z := by
  have hr : HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2))
      ((2 * ((p - 1) / 2) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2 - 1)) • innerSL ℝ z) z :=
    hasFDerivAt_norm_sq_add_rpow hδ ((p - 1) / 2) z
  have hmul := hr.smul (hasFDerivAt_id z)
  have hfun : ((fun w : ℂ ↦ (‖w‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2)) • (id : ℂ → ℂ)) =
      complexPowerReg p δ := by
    ext w; simp [complexPowerReg, Complex.real_smul]
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, Complex.real_smul, smul_eq_mul]
  have hsub : (p - 1) / 2 - 1 = (p - 3) / 2 := by ring
  rw [hsub]
  push_cast; ring

/-- Exact real Fréchet derivative of `z ↦ complexPowerRegD1 p δ z h` (`δ ≠ 0`). -/
theorem hasFDerivAt_complexPowerRegD1 (p : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (z h : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ complexPowerRegD1 p δ w h)
      ((((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ z).smulRight h +
        (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ z h) •
          ContinuousLinearMap.id ℝ ℂ +
        (((p - 1) * (p - 3) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 5) / 2) * inner ℝ z h) • innerSL ℝ z +
          ((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ h).smulRight z)) z := by
  have h1 := (hasFDerivAt_norm_sq_add_rpow hδ ((p - 1) / 2) z).smul_const h
  have h2a := (hasFDerivAt_norm_sq_add_rpow hδ ((p - 3) / 2) z).const_mul (p - 1)
  have h2b : HasFDerivAt (fun w : ℂ ↦ inner ℝ w h) (innerSL ℝ h) z := by
    have heq : (fun w : ℂ ↦ inner ℝ w h) = ⇑(innerSL ℝ h) := by
      ext w; simp [real_inner_comm]
    rw [heq]; exact (innerSL ℝ h).hasFDerivAt
  have h2 := (h2a.mul h2b).smul (hasFDerivAt_id z)
  have hsum := h1.add h2
  have hfun : ((fun y : ℂ ↦ (‖y‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) • h) +
      ((fun y : ℂ ↦ (p - 1) * (‖y‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) *
        fun w : ℂ ↦ inner ℝ w h) • (id : ℂ → ℂ)) =
      fun w : ℂ ↦ complexPowerRegD1 p δ w h := by
    ext w; simp [complexPowerRegD1, Complex.real_smul]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext k
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, Pi.mul_apply,
    Complex.real_smul, smul_eq_mul]
  have hs1 : (p - 1) / 2 - 1 = (p - 3) / 2 := by ring
  have hs2 : (p - 3) / 2 - 1 = (p - 5) / 2 := by ring
  rw [hs1, hs2]
  push_cast; ring

/-- Uniform bound on `complexPowerReg p δ z`. -/
theorem norm_complexPowerReg_le (p δ : ℝ) (z : ℂ) :
    ‖complexPowerReg p δ z‖ ≤ (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) * ‖z‖ := by
  rw [complexPowerReg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]

/-- Uniform bound on `complexPowerRegD1 p δ z h` for `p ≥ 1`, `δ ≠ 0`. -/
theorem norm_complexPowerRegD1_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : δ ≠ 0) (z h : ℂ) :
    ‖complexPowerRegD1 p δ z h‖ ≤ p * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 1) / 2) * ‖h‖ := by
  set r : ℝ := ‖z‖ ^ 2 + δ ^ 2
  have hrpos : 0 < r := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ)
  have hzr : ‖z‖ ^ 2 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have ht1 : ‖((r ^ ((p - 1) / 2) : ℝ) : ℂ) * h‖ = r ^ ((p - 1) / 2) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ht2 : ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * z‖ ≤
      (p - 1) * r ^ ((p - 1) / 2) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ p - 1), abs_of_nonneg (by positivity)]
    calc (p - 1) * r ^ ((p - 3) / 2) * |inner ℝ z h| * ‖z‖
        ≤ (p - 1) * r ^ ((p - 3) / 2) * (‖z‖ * ‖h‖) * ‖z‖ := by
            gcongr; exact abs_real_inner_le_norm z h
      _ = (p - 1) * r ^ ((p - 3) / 2) * ‖z‖ ^ 2 * ‖h‖ := by ring
      _ ≤ (p - 1) * r ^ ((p - 3) / 2) * r * ‖h‖ := by gcongr
      _ = (p - 1) * (r ^ ((p - 3) / 2) * r ^ (1 : ℝ)) * ‖h‖ := by rw [Real.rpow_one]; ring
      _ = (p - 1) * r ^ ((p - 1) / 2) * ‖h‖ := by
            rw [← Real.rpow_add hrpos, show (p - 3) / 2 + 1 = (p - 1) / 2 by ring]
  calc ‖complexPowerRegD1 p δ z h‖
      ≤ ‖((r ^ ((p - 1) / 2) : ℝ) : ℂ) * h‖ +
          ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * z‖ := norm_add_le _ _
    _ ≤ r ^ ((p - 1) / 2) * ‖h‖ + (p - 1) * r ^ ((p - 1) / 2) * ‖h‖ := by rw [ht1]; gcongr
    _ = p * r ^ ((p - 1) / 2) * ‖h‖ := by ring

/-- Uniform bound on `complexPowerRegD2 p δ z h k` for `p ≥ 2`, `δ ≠ 0`. -/
theorem norm_complexPowerRegD2_le {p δ : ℝ} (hp : 2 ≤ p) (hδ : δ ≠ 0) (z h k : ℂ) :
    ‖complexPowerRegD2 p δ z h k‖ ≤
      (p - 1) * (3 + |p - 3|) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by
  set r : ℝ := ‖z‖ ^ 2 + δ ^ 2
  have hrpos : 0 < r := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ)
  have hzr : ‖z‖ ≤ r ^ (1 / 2 : ℝ) := by
    have hsq : ‖z‖ ^ 2 ≤ (r ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hrpos.le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (by positivity)
  have hp1 : 0 ≤ p - 1 := by linarith
  have hr1 : r ^ ((p - 3) / 2) * ‖z‖ ≤ r ^ ((p - 2) / 2) := by
    calc r ^ ((p - 3) / 2) * ‖z‖
        ≤ r ^ ((p - 3) / 2) * r ^ (1 / 2 : ℝ) := by gcongr
      _ = r ^ ((p - 2) / 2) := by
            rw [← Real.rpow_add hrpos, show (p - 3) / 2 + 1 / 2 = (p - 2) / 2 by ring]
  have hr3 : r ^ ((p - 5) / 2) * ‖z‖ * ‖z‖ * ‖z‖ ≤ r ^ ((p - 2) / 2) := by
    calc r ^ ((p - 5) / 2) * ‖z‖ * ‖z‖ * ‖z‖
        ≤ r ^ ((p - 5) / 2) * r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by gcongr
      _ = r ^ ((p - 2) / 2) := by
            rw [← Real.rpow_add hrpos, ← Real.rpow_add hrpos, ← Real.rpow_add hrpos]
            congr 1; ring
  have ht1 : ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h‖ ≤
      (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (by positivity)]
    calc (p - 1) * r ^ ((p - 3) / 2) * |inner ℝ z k| * ‖h‖
        ≤ (p - 1) * r ^ ((p - 3) / 2) * (‖z‖ * ‖k‖) * ‖h‖ := by
            gcongr; exact abs_real_inner_le_norm z k
      _ = (p - 1) * (r ^ ((p - 3) / 2) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ ≤ (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by gcongr
  have ht2 : ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k‖ ≤
      (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (by positivity)]
    calc (p - 1) * r ^ ((p - 3) / 2) * |inner ℝ z h| * ‖k‖
        ≤ (p - 1) * r ^ ((p - 3) / 2) * (‖z‖ * ‖h‖) * ‖k‖ := by
            gcongr; exact abs_real_inner_le_norm z h
      _ = (p - 1) * (r ^ ((p - 3) / 2) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ ≤ (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by gcongr
  have ht3 : ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z‖ ≤
      (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1,
      abs_of_nonneg (by positivity)]
    calc (p - 1) * r ^ ((p - 3) / 2) * |inner ℝ h k| * ‖z‖
        ≤ (p - 1) * r ^ ((p - 3) / 2) * (‖h‖ * ‖k‖) * ‖z‖ := by
            gcongr; exact abs_real_inner_le_norm h k
      _ = (p - 1) * (r ^ ((p - 3) / 2) * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ ≤ (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by gcongr
  have ht4 : ‖(((p - 1) * (p - 3) * r ^ ((p - 5) / 2) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ ≤
      (p - 1) * |p - 3| * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hp1, abs_of_nonneg (Real.rpow_nonneg hrpos.le _)]
    calc (p - 1) * |p - 3| * r ^ ((p - 5) / 2) * |inner ℝ z h| * |inner ℝ z k| * ‖z‖
        ≤ (p - 1) * |p - 3| * r ^ ((p - 5) / 2) * (‖z‖ * ‖h‖) * (‖z‖ * ‖k‖) * ‖z‖ := by
            gcongr
            · exact abs_real_inner_le_norm z h
            · exact abs_real_inner_le_norm z k
      _ = (p - 1) * |p - 3| * (r ^ ((p - 5) / 2) * ‖z‖ * ‖z‖ * ‖z‖) * ‖h‖ * ‖k‖ := by ring
      _ ≤ (p - 1) * |p - 3| * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by gcongr
  calc ‖complexPowerRegD2 p δ z h k‖
      ≤ ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h +
            (((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k +
            (((p - 1) * r ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * r ^ ((p - 5) / 2) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ :=
            norm_add_le _ _
    _ ≤ ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h +
            (((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k‖ +
          ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * r ^ ((p - 5) / 2) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ := by
            gcongr; exact norm_add_le _ _
    _ ≤ ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z k : ℝ) : ℂ) * h‖ +
          ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ z h : ℝ) : ℂ) * k‖ +
          ‖(((p - 1) * r ^ ((p - 3) / 2) * inner ℝ h k : ℝ) : ℂ) * z‖ +
          ‖(((p - 1) * (p - 3) * r ^ ((p - 5) / 2) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z‖ := by
            gcongr; exact norm_add_le _ _
    _ ≤ (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ +
          (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ +
          (p - 1) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ +
          (p - 1) * |p - 3| * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by gcongr
    _ = (p - 1) * (3 + |p - 3|) * r ^ ((p - 2) / 2) * ‖h‖ * ‖k‖ := by ring

/-- Pointwise convergence `complexPowerReg p δ z → complexPowerNonlin p z` as `δ → 0⁺`. -/
theorem tendsto_complexPowerReg (p : ℝ) (z : ℂ) :
    Tendsto (fun δ : ℝ ↦ complexPowerReg p δ z) (𝓝[>] 0) (𝓝 (complexPowerNonlin p z)) := by
  by_cases hz : z = 0
  · subst hz; simp [complexPowerReg]
  · have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_pos_iff.2 hz).ne'
    have hadd : Tendsto (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
      have hc : Continuous (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) :=
        continuous_const.add (continuous_pow 2)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hr :=
      (Real.continuousAt_rpow_const (‖z‖ ^ 2) ((p - 1) / 2) (Or.inl hzpos.ne')).tendsto.comp hadd
    have hpow : (‖z‖ ^ 2) ^ ((p - 1) / 2) = ‖z‖ ^ (p - 1) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * ((p - 1) / 2) = p - 1 by norm_num; ring]
    rw [hpow] at hr
    have hmul := (Complex.continuous_ofReal.tendsto (‖z‖ ^ (p - 1)) |>.comp hr).mul
      (tendsto_const_nhds (x := z))
    simpa only [complexPowerReg, complexPowerNonlin_def, Function.comp_apply] using hmul

/-- Pointwise convergence `complexPowerRegD1 p δ z h → complexPowerNonlinD1 p z h` as `δ → 0⁺`. -/
theorem tendsto_complexPowerRegD1 {p : ℝ} (hp : 1 < p) (z h : ℂ) :
    Tendsto (fun δ : ℝ ↦ complexPowerRegD1 p δ z h) (𝓝[>] 0) (𝓝 (complexPowerNonlinD1 p z h)) := by
  by_cases hu : z = 0
  · subst hu
    simp only [complexPowerRegD1, complexPowerNonlinD1_zero_left, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero, add_zero]
    have h0 : Tendsto (fun δ : ℝ ↦ (δ ^ 2) ^ ((p - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ (δ ^ 2) ^ ((p - 1) / 2)) :=
        (continuous_pow 2).rpow_const fun _ ↦ Or.inr (by linarith)
      have hval : ((0 : ℝ) ^ 2) ^ ((p - 1) / 2) = 0 := by
        rw [zero_pow two_ne_zero, Real.zero_rpow (by linarith)]
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at ht
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds
  · have hupos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_pos_iff.2 hu).ne'
    have ht (a : ℝ) : Tendsto (fun δ : ℝ ↦ (‖z‖ ^ 2 + δ ^ 2) ^ a) (𝓝[>] 0)
        (𝓝 ((‖z‖ ^ 2) ^ a)) := by
      have hadd : Tendsto (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
        have hc : Continuous (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) :=
          continuous_const.add (continuous_pow 2)
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact (Real.continuousAt_rpow_const (‖z‖ ^ 2) a (Or.inl hupos.ne')).tendsto.comp hadd
    have hpow1 : (‖z‖ ^ 2) ^ ((p - 1) / 2) = ‖z‖ ^ (p - 1) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * ((p - 1) / 2) = p - 1 by norm_num; ring]
    have hpow3 : (‖z‖ ^ 2) ^ ((p - 3) / 2) = ‖z‖ ^ (p - 3) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * ((p - 3) / 2) = p - 3 by norm_num; ring]
    simp only [complexPowerRegD1, complexPowerNonlinD1_def, hu, ↓reduceIte]
    refine ((Complex.continuous_ofReal.tendsto _ |>.comp (hpow1 ▸ ht ((p - 1) / 2))).mul
      tendsto_const_nhds).add ?_
    refine (Complex.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.mul (hpow3 ▸ ht ((p - 3) / 2))).mul tendsto_const_nhds)).mul
      tendsto_const_nhds

/-- Pointwise convergence `complexPowerRegD2 p δ z h k → complexPowerNonlinD2 p z h k` as `δ → 0⁺`
at every nonzero `z : ℂ`. -/
theorem tendsto_complexPowerRegD2_of_ne_zero (p : ℝ) {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    Tendsto (fun δ : ℝ ↦ complexPowerRegD2 p δ z h k) (𝓝[>] 0)
      (𝓝 (complexPowerNonlinD2 p z h k)) := by
  have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_pos_iff.2 hz).ne'
  have ht (a : ℝ) : Tendsto (fun δ : ℝ ↦ (‖z‖ ^ 2 + δ ^ 2) ^ a) (𝓝[>] 0) (𝓝 ((‖z‖ ^ 2) ^ a)) := by
    have hadd : Tendsto (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
      have hc : Continuous (fun δ : ℝ ↦ ‖z‖ ^ 2 + δ ^ 2) :=
        continuous_const.add (continuous_pow 2)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (Real.continuousAt_rpow_const (‖z‖ ^ 2) a (Or.inl hzpos.ne')).tendsto.comp hadd
  have hpow3 : (‖z‖ ^ 2) ^ ((p - 3) / 2) = ‖z‖ ^ (p - 3) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * ((p - 3) / 2) = p - 3 by norm_num; ring]
  have hpow5 : (‖z‖ ^ 2) ^ ((p - 5) / 2) = ‖z‖ ^ (p - 5) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * ((p - 5) / 2) = p - 5 by norm_num; ring]
  simp only [complexPowerRegD2, complexPowerNonlinD2_def, hz, ↓reduceIte]
  have ht1 : Tendsto (fun δ : ℝ ↦ (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) *
      inner ℝ z k : ℝ) : ℂ) * h) (𝓝[>] 0)
      (𝓝 ((((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z k : ℝ) : ℂ) * h)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.mul (hpow3 ▸ ht ((p - 3) / 2))).mul tendsto_const_nhds)).mul
      tendsto_const_nhds
  have ht2 : Tendsto (fun δ : ℝ ↦ (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) *
      inner ℝ z h : ℝ) : ℂ) * k) (𝓝[>] 0)
      (𝓝 ((((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ z h : ℝ) : ℂ) * k)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.mul (hpow3 ▸ ht ((p - 3) / 2))).mul tendsto_const_nhds)).mul
      tendsto_const_nhds
  have ht3 : Tendsto (fun δ : ℝ ↦ (((p - 1) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) *
      inner ℝ h k : ℝ) : ℂ) * z) (𝓝[>] 0)
      (𝓝 ((((p - 1) * ‖z‖ ^ (p - 3) * inner ℝ h k : ℝ) : ℂ) * z)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.mul (hpow3 ▸ ht ((p - 3) / 2))).mul tendsto_const_nhds)).mul
      tendsto_const_nhds
  have ht4 : Tendsto (fun δ : ℝ ↦ (((p - 1) * (p - 3) * (‖z‖ ^ 2 + δ ^ 2) ^ ((p - 5) / 2) *
      inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z) (𝓝[>] 0)
      (𝓝 ((((p - 1) * (p - 3) * ‖z‖ ^ (p - 5) * inner ℝ z h * inner ℝ z k : ℝ) : ℂ) * z)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp
      (((tendsto_const_nhds.mul (hpow5 ▸ ht ((p - 5) / 2))).mul tendsto_const_nhds).mul
        tendsto_const_nhds)).mul tendsto_const_nhds
  exact ((ht1.add ht2).add ht3).add ht4

/-- **Local Lipschitz bound for `complexPowerNonlinD1 p`** (`p ≥ 2`): for all `z, w, h : ℂ`,
`‖D F_p(z)[h] - D F_p(w)[h]‖ ≤
  (p - 1) * (3 + |p - 3|) * (max ‖z‖ ‖w‖) ^ (p - 2) * ‖z - w‖ * ‖h‖`. -/
theorem norm_complexPowerNonlinD1_sub_le {p : ℝ} (hp : 2 ≤ p) (z w h : ℂ) :
    ‖complexPowerNonlinD1 p z h - complexPowerNonlinD1 p w h‖ ≤
      (p - 1) * (3 + |p - 3|) * (max ‖z‖ ‖w‖) ^ (p - 2) * ‖z - w‖ * ‖h‖ := by
  set M : ℝ := max ‖z‖ ‖w‖
  set C : ℝ := (p - 1) * (3 + |p - 3|)
  have hC : 0 ≤ C := mul_nonneg (by linarith) (by positivity)
  have hreg (δ : ℝ) (hδ : 0 < δ) :
      ‖complexPowerRegD1 p δ z h - complexPowerRegD1 p δ w h‖ ≤
        C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖ := by
    let γ : ℝ → ℂ := fun t ↦ w + (t : ℂ) * (z - w)
    let g : ℝ → ℂ := fun t ↦ complexPowerRegD1 p δ (γ t) h
    have hγ (t : ℝ) : HasDerivAt γ (z - w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa only [γ, one_mul] using (h1.mul_const (z - w)).const_add w
    have hg (t : ℝ) : HasDerivAt g (complexPowerRegD2 p δ (γ t) h (z - w)) t := by
      have hf := (hasFDerivAt_complexPowerRegD1 p hδ.ne' (γ t) h).comp_hasDerivAt t (hγ t)
      have heq :
          ((((p - 1) * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ (γ t)).smulRight h +
            (((p - 1) * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2) * inner ℝ (γ t) h) •
              ContinuousLinearMap.id ℝ ℂ +
            (((p - 1) * (p - 3) * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 5) / 2) * inner ℝ (γ t) h) •
              innerSL ℝ (γ t) +
              ((p - 1) * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ h).smulRight (γ t)))
              (z - w) =
            complexPowerRegD2 p δ (γ t) h (z - w) := by
        simp only [complexPowerRegD2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      exact heq ▸ hf
    have hbd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖complexPowerRegD2 p δ (γ t) h (z - w)‖ ≤
          C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖ := by
      have hγnorm : ‖γ t‖ ≤ M := by
        have hrew : γ t = ((1 - t : ℝ) : ℂ) * w + ((t : ℝ) : ℂ) * z := by
          dsimp [γ]; push_cast; ring
        rw [hrew]
        calc ‖((1 - t : ℝ) : ℂ) * w + ((t : ℝ) : ℂ) * z‖
            ≤ ‖((1 - t : ℝ) : ℂ) * w‖ + ‖((t : ℝ) : ℂ) * z‖ := norm_add_le _ _
          _ = (1 - t) * ‖w‖ + t * ‖z‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * M + t * M := by
                have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
                have h2 : 0 ≤ t := ht.1
                gcongr
                · exact le_max_right _ _
                · exact le_max_left _ _
          _ = M := by ring
      calc ‖complexPowerRegD2 p δ (γ t) h (z - w)‖
          ≤ C * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖h‖ * ‖z - w‖ :=
              norm_complexPowerRegD2_le hp hδ.ne' (γ t) h (z - w)
        _ ≤ C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖ := by
              have hsq : ‖γ t‖ ^ 2 + δ ^ 2 ≤ M ^ 2 + δ ^ 2 := by
                have := pow_le_pow_left₀ (norm_nonneg _) hγnorm 2; linarith
              have hrpow : (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 2) / 2) ≤
                  (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) :=
                Real.rpow_le_rpow (by positivity) hsq (by linarith)
              calc C * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖h‖ * ‖z - w‖
                  = C * (‖γ t‖ ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖ := by ring
                _ ≤ C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖ := by gcongr
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t ↦ complexPowerRegD2 p δ (γ t) h (z - w))
      (s := Set.Icc (0 : ℝ) 1) (C := C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖)
      (fun t _ ↦ (hg t).hasDerivWithinAt) hbd (convex_Icc 0 1)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    simpa [g, γ] using hmvt
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ‖complexPowerRegD1 p δ z h - complexPowerRegD1 p δ w h‖)
      (𝓝[>] 0) (𝓝 ‖complexPowerNonlinD1 p z h - complexPowerNonlinD1 p w h‖) :=
    ((tendsto_complexPowerRegD1 (by linarith : 1 < p) z h).sub
      (tendsto_complexPowerRegD1 (by linarith : 1 < p) w h)).norm
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ C * (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2) * ‖z - w‖ * ‖h‖)
      (𝓝[>] 0) (𝓝 (C * M ^ (p - 2) * ‖z - w‖ * ‖h‖)) := by
    have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg z)
    have hrpow : Tendsto (fun δ : ℝ ↦ (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2)) (𝓝[>] 0)
        (𝓝 (M ^ (p - 2))) := by
      rcases hp.eq_or_lt with rfl | hp2
      · simp
      · have hcont : Continuous (fun δ : ℝ ↦ (M ^ 2 + δ ^ 2) ^ ((p - 2) / 2)) :=
          (continuous_const.add (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)
        have hval : (M ^ 2 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2) = M ^ (p - 2) := by
          rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast M 2, ← Real.rpow_mul hM0,
            show (2 : ℕ) * ((p - 2) / 2) = p - 2 by norm_num; ring]
        have ht := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hval] at ht
    exact ((tendsto_const_nhds.mul hrpow).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_nhdsWithin_of_forall hreg)

end ComplexPowerDerivs

end TauCeti
