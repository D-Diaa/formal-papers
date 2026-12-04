module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ResolventCalculus
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Half-Line Weyl $m$-Functions, Riccati Recursions, and Spectral Density Matrices

This module develops the half-line Schrödinger operators $H_V^\pm$, their Weyl–Titchmarsh
$m$-functions $m_\pm(z; V)$, the Riccati shift recursion and its derivative, exact rank-$2$
decoupling identities for the whole-line Green's function $G_V(m, n; z)$, the free half-line
imaginary-part lower bound, and the $2 \times 2$ Radon–Nikodym spectral density matrix
$R_V(k; E)$ together with its $\mathrm{SL}(2, \mathbb{R})$ transfer congruence and lattice-site
determinant invariance.

## Main declarations

- `Dynamics.shiftPotential`, `Dynamics.reflectPotential`, `Dynamics.revPotential`,
  `Dynamics.rightHalfLineOp`, `Dynamics.leftHalfLineOp`, `Dynamics.weylMPlus`,
  `Dynamics.weylMMinus`, `Dynamics.greensFn`: half-line operators, Weyl $m$-functions, and
  whole-line Green's function.
- `Dynamics.weylMPlus_riccati_mul`, `Dynamics.neg_inv_weylMPlus`,
  `Dynamics.im_weylMPlus_div_norm_sq`, `Dynamics.deriv_weylMPlus_riccati`: exact Riccati shift
  recursions and derivative identity.
- `Dynamics.greensFn_zero_zero`, `Dynamics.greensFn_one_one`, `Dynamics.greensFn_zero_one`,
  `Dynamics.det_im_greensMatrix`, `Dynamics.im_greensFn_zero_zero_div_norm_sq`,
  `Dynamics.constPotential_im_weylMMinus_pos`: exact $2 \times 2$ decoupling formulas and free
  half-line lower bound.
- `Dynamics.rnDiag`, `Dynamics.spectralDensityMatrix`,
  `Dynamics.ae_tendsto_det_im_greensMatrix_zero`, `Dynamics.ae_spectralDensityMatrix_succ`,
  `Dynamics.ae_det_spectralDensityMatrix_eq`, `Dynamics.ae_det_spectralDensityMatrix_bounds`:
  $2 \times 2$ spectral density matrix and site-invariance of $\det R_V(k; E)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex
open scoped ENNReal InnerProductSpace Matrix

namespace Dynamics

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ²ℕ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### 1. Half-Line Operators, Weyl $m$-Functions, Riccati, and $2 \times 2$ Decoupling -/

section WeylFunctions

/-- Shift a bounded potential `V ∈ ℓ∞ℤ` by `k : ℤ`: `(shiftPotential k V) n = V (n + k)`. -/
def shiftPotential (k : ℤ) (V : ℓ∞ℤ) : ℓ∞ℤ :=
  ⟨fun n ↦ V (n + k), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero V (n + k)⟩⟩

@[simp] lemma shiftPotential_apply (k : ℤ) (V : ℓ∞ℤ) (n : ℤ) :
    shiftPotential k V n = V (n + k) := rfl

lemma norm_shiftPotential (k : ℤ) (V : ℓ∞ℤ) : ‖shiftPotential k V‖ = ‖V‖ :=
  le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg V) fun n ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero V (n + k))
    (lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ by
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (shiftPotential k V) (n - k))

/-- Reflect a bounded potential `V ∈ ℓ∞ℤ`: `(reflectPotential V) n = V (-n)`. -/
def reflectPotential (V : ℓ∞ℤ) : ℓ∞ℤ :=
  ⟨fun n ↦ V (-n), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero V (-n)⟩⟩

@[simp] lemma reflectPotential_apply (V : ℓ∞ℤ) (n : ℤ) : reflectPotential V n = V (-n) := rfl

/-- Reverse a bounded potential around the bond `(0, 1)`: `(revPotential V) n = V (1 - n)`. -/
def revPotential (V : ℓ∞ℤ) : ℓ∞ℤ :=
  ⟨fun n ↦ V (1 - n), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero V (1 - n)⟩⟩

@[simp] lemma revPotential_apply (V : ℓ∞ℤ) (n : ℤ) : revPotential V n = V (1 - n) := rfl

lemma shiftPotential_one_revPotential (V : ℓ∞ℤ) :
    shiftPotential 1 (revPotential V) = reflectPotential V := by
  ext n; simp [show (1 : ℤ) - (n + 1) = -n by ring]

lemma shiftPotential_one_revPotential_eq_rev (V : ℓ∞ℤ) :
    shiftPotential 1 (revPotential V) = revPotential (shiftPotential (-1) V) := by
  ext n; simp [show (1 : ℤ) - (n + 1) = (1 - n) + (-1) by ring]

/-- Right half-line Schrödinger operator `H_V^+` on `ℓ²ℕ` (sites `1, 2, ...` of `V`). -/
def rightHalfLineOp (V : ℓ∞ℤ) : ℓ²ℕ →L[ℂ] ℓ²ℕ :=
  JacobiOperator.halfLineJacobi 1 (shiftPotential 1 V)

/-- Left half-line Schrödinger operator `H_V^-` on `ℓ²ℕ` (sites `0, -1, -2, ...` of `V`). -/
def leftHalfLineOp (V : ℓ∞ℤ) : ℓ²ℕ →L[ℂ] ℓ²ℕ :=
  JacobiOperator.halfLineJacobi 1 (reflectPotential V)

lemma isSelfAdjoint_rightHalfLineOp (V : ℓ∞ℤ) : IsSelfAdjoint (rightHalfLineOp V) :=
  JacobiOperator.isSelfAdjoint_halfLineJacobi 1 (shiftPotential 1 V)

lemma isSelfAdjoint_leftHalfLineOp (V : ℓ∞ℤ) : IsSelfAdjoint (leftHalfLineOp V) :=
  JacobiOperator.isSelfAdjoint_halfLineJacobi 1 (reflectPotential V)

lemma leftHalfLineOp_eq_rightHalfLineOp_rev (V : ℓ∞ℤ) :
    leftHalfLineOp V = rightHalfLineOp (revPotential V) := by
  rw [leftHalfLineOp, rightHalfLineOp, shiftPotential_one_revPotential]

@[simp] lemma rightHalfLineOp_apply_zero (V : ℓ∞ℤ) (ψ : ℓ²ℕ) :
    rightHalfLineOp V ψ 0 = ψ 1 + (V 1 : ℂ) * ψ 0 := by
  simp [rightHalfLineOp]

@[simp] lemma rightHalfLineOp_apply_succ (V : ℓ∞ℤ) (ψ : ℓ²ℕ) (k : ℕ) :
    rightHalfLineOp V ψ (k + 1) = ψ (k + 2) + (V (k + 2 : ℤ) : ℂ) * ψ (k + 1) + ψ k := by
  rw [rightHalfLineOp, JacobiOperator.halfLineJacobi_apply_succ]
  simp only [shiftPotential_apply, show ((k + 1 : ℕ) : ℤ) + 1 = (k + 2 : ℤ) by push_cast; ring]
  simp

@[simp] lemma leftHalfLineOp_apply_zero (V : ℓ∞ℤ) (ψ : ℓ²ℕ) :
    leftHalfLineOp V ψ 0 = ψ 1 + (V 0 : ℂ) * ψ 0 := by
  simp [leftHalfLineOp]

@[simp] lemma leftHalfLineOp_apply_succ (V : ℓ∞ℤ) (ψ : ℓ²ℕ) (k : ℕ) :
    leftHalfLineOp V ψ (k + 1) = ψ (k + 2) + (V (-(k + 1 : ℤ)) : ℂ) * ψ (k + 1) + ψ k := by
  simp [leftHalfLineOp]

/-- Standard basis vector `δ_0 ∈ ℓ²ℕ`. -/
def e0Nat : ℓ²ℕ := lp.single 2 (0 : ℕ) (1 : ℂ)

/-- Standard basis vector `δ_k ∈ ℓ²ℤ`. -/
def deltaZ (k : ℤ) : ℓ²ℤ := lp.single 2 k (1 : ℂ)

lemma e0Nat_apply (n : ℕ) : e0Nat n = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst h; simp [e0Nat]
  · simp [e0Nat, h]

lemma deltaZ_apply (a n : ℤ) : deltaZ a n = if n = a then 1 else 0 := by
  by_cases h : n = a
  · subst h; simp [deltaZ]
  · simp [deltaZ, h]

lemma e0Nat_ne_zero : e0Nat ≠ 0 := fun h ↦ by
  have h0 : e0Nat 0 = 0 := congr($h 0)
  simp [e0Nat] at h0

lemma deltaZ_ne_zero (k : ℤ) : deltaZ k ≠ 0 := fun h ↦ by
  have hk : deltaZ k k = 0 := congr($h k)
  simp [deltaZ] at hk

@[simp] lemma norm_e0Nat : ‖e0Nat‖ = 1 := by simp [e0Nat]

@[simp] lemma norm_deltaZ (k : ℤ) : ‖deltaZ k‖ = 1 := by simp [deltaZ]

@[simp] lemma inner_e0Nat_left (ψ : ℓ²ℕ) : ⟪e0Nat, ψ⟫_ℂ = ψ 0 := by
  simp [e0Nat, lp.inner_single_left]

@[simp] lemma inner_deltaZ_left (k : ℤ) (ψ : ℓ²ℤ) : ⟪deltaZ k, ψ⟫_ℂ = ψ k := by
  simp [deltaZ, lp.inner_single_left]

/-- Right half-line Weyl–Titchmarsh $m$-function $m_+(z; V) = \langle \delta_0, (H_V^+ - z)^{-1}
\delta_0 \rangle$. -/
def weylMPlus (V : ℓ∞ℤ) (z : ℂ) : ℂ :=
  ⟪e0Nat, saResolvent (rightHalfLineOp V) z e0Nat⟫_ℂ

lemma weylMPlus_def (V : ℓ∞ℤ) (z : ℂ) :
    weylMPlus V z = ⟪e0Nat, saResolvent (rightHalfLineOp V) z e0Nat⟫_ℂ := rfl

/-- Left half-line Weyl–Titchmarsh $m$-function $m_-(z; V) = \langle \delta_0, (H_V^- - z)^{-1}
\delta_0 \rangle$. -/
def weylMMinus (V : ℓ∞ℤ) (z : ℂ) : ℂ :=
  ⟪e0Nat, saResolvent (leftHalfLineOp V) z e0Nat⟫_ℂ

lemma weylMMinus_def (V : ℓ∞ℤ) (z : ℂ) :
    weylMMinus V z = ⟪e0Nat, saResolvent (leftHalfLineOp V) z e0Nat⟫_ℂ := rfl

/-- Whole-line Green's function $G_V(m, n; z) = \langle \delta_m, (H_V - z)^{-1} \delta_n \rangle$.
-/
def greensFn (V : ℓ∞ℤ) (z : ℂ) (m n : ℤ) : ℂ :=
  ⟪deltaZ m, saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ n)⟫_ℂ

lemma greensFn_def (V : ℓ∞ℤ) (z : ℂ) (m n : ℤ) :
    greensFn V z m n =
      ⟪deltaZ m, saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ n)⟫_ℂ := rfl

lemma weylMMinus_eq_weylMPlus_rev (V : ℓ∞ℤ) (z : ℂ) :
    weylMMinus V z = weylMPlus (revPotential V) z := by
  rw [weylMMinus, weylMPlus, leftHalfLineOp_eq_rightHalfLineOp_rev]

theorem im_weylMPlus_pos (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) : 0 < (weylMPlus V z).im :=
  im_inner_saResolvent_pos (isSelfAdjoint_rightHalfLineOp V) hz e0Nat_ne_zero

theorem im_weylMMinus_pos (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) : 0 < (weylMMinus V z).im :=
  im_inner_saResolvent_pos (isSelfAdjoint_leftHalfLineOp V) hz e0Nat_ne_zero

theorem weylMPlus_ne_zero (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) : weylMPlus V z ≠ 0 := fun h0 ↦ by
  have := im_weylMPlus_pos V hz
  rw [h0, Complex.zero_im] at this
  exact lt_irrefl 0 this

theorem weylMMinus_ne_zero (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) : weylMMinus V z ≠ 0 := fun h0 ↦ by
  have := im_weylMMinus_pos V hz
  rw [h0, Complex.zero_im] at this
  exact lt_irrefl 0 this

/-- For `Im z > 0`, `1 - m_-(z; V) * m_+(z; V) ≠ 0`. -/
theorem one_sub_weylMMinus_mul_weylMPlus_ne_zero (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    1 - weylMMinus V z * weylMPlus V z ≠ 0 := by
  intro h0
  have hmul : weylMMinus V z * weylMPlus V z = 1 := (sub_eq_zero.mp h0).symm
  have hm_ne : weylMMinus V z ≠ 0 := weylMMinus_ne_zero V hz
  have hinv : weylMPlus V z = (weylMMinus V z)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have him_neg : (weylMPlus V z).im < 0 := by
    rw [hinv, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (im_weylMMinus_pos V hz))
      (Complex.normSq_pos.mpr hm_ne)
  linarith [im_weylMPlus_pos V hz]

private def shiftLeftNat (ψ : ℓ²ℕ) : ℓ²ℕ :=
  ⟨fun k ↦ ψ (k + 1), by
    have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun k : ℕ ↦ k + 1)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
    rwa [Set.indicator_univ] at h⟩

/-- Shift identity for the right half-line Weyl solution:
`((H_V^+ - z)^{-1} δ_0)(k + 1) = -m_+(z; V) * ((H_{SV}^+ - z)^{-1} δ_0)(k)`. -/
theorem saResolvent_rightHalfLineOp_succ (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    saResolvent (rightHalfLineOp V) z e0Nat (k + 1) =
      -weylMPlus V z * saResolvent (rightHalfLineOp (shiftPotential 1 V)) z e0Nat k := by
  let u := saResolvent (rightHalfLineOp V) z e0Nat
  have hu : (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) u = e0Nat :=
    sub_apply_saResolvent (isSelfAdjoint_rightHalfLineOp V) hz e0Nat
  let v : ℓ²ℕ := shiftLeftNat u
  have hv : (rightHalfLineOp (shiftPotential 1 V) - z • ContinuousLinearMap.id ℂ ℓ²ℕ) v =
      -(u 0) • e0Nat := by
    ext j
    cases j with
    | zero =>
      have h1 := congr($hu 1)
      change rightHalfLineOp V u 1 - z * u 1 = e0Nat 1 at h1
      rw [rightHalfLineOp_apply_succ] at h1
      have he1 : e0Nat 1 = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 one_ne_zero
      rw [he1] at h1
      change rightHalfLineOp (shiftPotential 1 V) v 0 - z * v 0 = -(u 0) * e0Nat 0
      rw [rightHalfLineOp_apply_zero, shiftPotential_apply]
      have he0 : e0Nat 0 = 1 := by simp [e0Nat]
      rw [he0, mul_one]
      change u 2 + (V (1 + 1) : ℂ) * u 1 - z * u 1 = -u 0
      have h2 : (1 + 1 : ℤ) = (0 + 2 : ℤ) := by norm_num
      rw [h2]
      linear_combination h1
    | succ j =>
      have h1 := congr($hu (j + 2))
      change rightHalfLineOp V u (j + 2) - z * u (j + 2) = e0Nat (j + 2) at h1
      rw [rightHalfLineOp_apply_succ] at h1
      have he2 : e0Nat (j + 2) = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero _)
      rw [he2] at h1
      change rightHalfLineOp (shiftPotential 1 V) v (j + 1) - z * v (j + 1) =
        -(u 0) * e0Nat (j + 1)
      rw [rightHalfLineOp_apply_succ, shiftPotential_apply]
      have he1 : e0Nat (j + 1) = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero _)
      rw [he1, mul_zero]
      change u (j + 3) + (V ((j + 2 : ℤ) + 1) : ℂ) * u (j + 2) + u (j + 1) - z * u (j + 2) = 0
      have h3 : ((j + 2 : ℤ) + 1) = ((j + 1 : ℕ) + 2 : ℤ) := by push_cast; ring
      rw [h3]
      exact h1
  have hsol : v = -(u 0) • saResolvent (rightHalfLineOp (shiftPotential 1 V)) z e0Nat := by
    have := congrArg (saResolvent (rightHalfLineOp (shiftPotential 1 V)) z) hv
    rw [saResolvent_sub_apply (isSelfAdjoint_rightHalfLineOp _) hz, map_smul] at this
    exact this
  have hk := congr($hsol k)
  change u (k + 1) = -(u 0) * saResolvent (rightHalfLineOp (shiftPotential 1 V)) z e0Nat k at hk
  have hu0 : u 0 = weylMPlus V z := (inner_e0Nat_left u).symm
  rwa [hu0] at hk

/-- **Exact Riccati shift recursion** for `weylMPlus`:
`m_+(z; V) * (z - V 1 + m_+(z; shiftPotential 1 V)) = -1`. -/
theorem weylMPlus_riccati_mul (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    weylMPlus V z * (z - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) z) = -1 := by
  let u := saResolvent (rightHalfLineOp V) z e0Nat
  have hu0 : (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) u 0 = e0Nat 0 :=
    congr($(sub_apply_saResolvent (isSelfAdjoint_rightHalfLineOp V) hz e0Nat) 0)
  change rightHalfLineOp V u 0 - z * u 0 = e0Nat 0 at hu0
  rw [rightHalfLineOp_apply_zero] at hu0
  have he0 : e0Nat 0 = 1 := by simp [e0Nat]
  rw [he0] at hu0
  have h0 : u 0 = weylMPlus V z := (inner_e0Nat_left u).symm
  have h1 : u 1 = -weylMPlus V z * weylMPlus (shiftPotential 1 V) z := by
    simpa [u, weylMPlus] using saResolvent_rightHalfLineOp_succ V hz 0
  rw [h0, h1] at hu0
  linear_combination -hu0

theorem neg_inv_weylMPlus (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    -(weylMPlus V z)⁻¹ = z - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) z := by
  have hm := weylMPlus_ne_zero V hz
  have hr := weylMPlus_riccati_mul V hz.ne'
  apply mul_left_cancel₀ hm
  rw [mul_neg, mul_inv_cancel₀ hm, hr]

/-- Imaginary-part Riccati identity:
`Im m_+(E + iε; V) / ‖m_+(E + iε; V)‖^2 = ε + Im m_+(E + iε; shiftPotential 1 V)`. -/
theorem im_weylMPlus_div_norm_sq (V : ℓ∞ℤ) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im / ‖weylMPlus V ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2 =
      ε + (weylMPlus (shiftPotential 1 V) ((E : ℂ) + (ε : ℂ) * I)).im := by
  have hz : 0 < ((E : ℂ) + (ε : ℂ) * I).im := by simp [hε]
  have h := congrArg Complex.im (neg_inv_weylMPlus V hz)
  rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg] at h
  simpa using h

/-- Derivative of the Riccati shift recursion:
`deriv (weylMPlus V) z = (weylMPlus V z)^2 * (1 + deriv (weylMPlus (shiftPotential 1 V)) z)`. -/
theorem deriv_weylMPlus_riccati (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    deriv (weylMPlus V) z =
      weylMPlus V z ^ 2 * (1 + deriv (weylMPlus (shiftPotential 1 V)) z) := by
  have hd1 : DifferentiableAt ℂ (weylMPlus V) z :=
    (hasDerivAt_inner_saResolvent
      (isSelfAdjoint_rightHalfLineOp V) hz.ne' e0Nat e0Nat).differentiableAt
  have hd2 : DifferentiableAt ℂ (weylMPlus (shiftPotential 1 V)) z :=
    (hasDerivAt_inner_saResolvent
      (isSelfAdjoint_rightHalfLineOp _) hz.ne' e0Nat e0Nat).differentiableAt
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hev : (fun w ↦ weylMPlus V w * (w - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) w))
      =ᶠ[𝓝 z] fun _ ↦ (-1 : ℂ) := by
    filter_upwards [hopen.mem_nhds hz.ne'] with w hw
    exact weylMPlus_riccati_mul V hw
  have hderiv0 : HasDerivAt
      (fun w ↦ weylMPlus V w * (w - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) w)) 0 z :=
    (hasDerivAt_const z (-1 : ℂ)).congr_of_eventuallyEq hev
  have hprod : HasDerivAt
      (fun w ↦ weylMPlus V w * (w - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) w))
      (deriv (weylMPlus V) z * (z - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) z) +
        weylMPlus V z * (1 + deriv (weylMPlus (shiftPotential 1 V)) z)) z := by
    have h2 : HasDerivAt (fun w ↦ w - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) w)
        (1 + deriv (weylMPlus (shiftPotential 1 V)) z) z :=
      HasDerivAt.add ((hasDerivAt_id z).sub_const (V 1 : ℂ)) hd2.hasDerivAt
    exact HasDerivAt.mul hd1.hasDerivAt h2
  have heq : deriv (weylMPlus V) z * (z - (V 1 : ℂ) + weylMPlus (shiftPotential 1 V) z) +
      weylMPlus V z * (1 + deriv (weylMPlus (shiftPotential 1 V)) z) = 0 :=
    hprod.unique hderiv0
  have hmul := congrArg (weylMPlus V z * ·) heq
  have hric := weylMPlus_riccati_mul V hz.ne'
  linear_combination -hmul + deriv (weylMPlus V) z * hric

private lemma memℓp_glue (uL uR : ℓ²ℕ) (cL cR : ℂ) :
    Memℓp (fun n : ℤ ↦ if n ≤ 0 then cL * uL (-n).natAbs else cR * uR (n - 1).natAbs) 2 := by
  have hL : Memℓp (fun n : ℤ ↦ if n ≤ 0 then cL * uL (-n).natAbs else 0) 2 := by
    have hinj : Set.InjOn (fun n : ℤ ↦ (-n).natAbs) {n : ℤ | n ≤ 0} := fun a ha b hb h ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb
      have h' : ((-a).natAbs : ℤ) = ((-b).natAbs : ℤ) := congrArg Nat.cast h
      have ha' : ((-a).natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonneg (by omega)
      have hb' : ((-b).natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonneg (by omega)
      omega
    convert (lp.memℓp (cL • uL)).indicator_comp hinj using 1
    ext n; simp [Set.indicator]
  have hR : Memℓp (fun n : ℤ ↦ if 1 ≤ n then cR * uR (n - 1).natAbs else 0) 2 := by
    have hinj : Set.InjOn (fun n : ℤ ↦ (n - 1).natAbs) {n : ℤ | 1 ≤ n} := fun a ha b hb h ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb
      have h' : ((a - 1).natAbs : ℤ) = ((b - 1).natAbs : ℤ) := congrArg Nat.cast h
      have ha' : ((a - 1).natAbs : ℤ) = a - 1 := Int.ofNat_natAbs_of_nonneg (by omega)
      have hb' : ((b - 1).natAbs : ℤ) = b - 1 := Int.ofNat_natAbs_of_nonneg (by omega)
      omega
    convert (lp.memℓp (cR • uR)).indicator_comp hinj using 1
    ext n; simp [Set.indicator]
  convert hL.add hR using 1
  ext n
  by_cases hn : n ≤ 0
  · have h1 : ¬ (1 ≤ n) := by omega
    simp [hn, h1]
  · have h1 : 1 ≤ n := by omega
    simp [hn, h1]

/-- Explicit whole-line resolvent formula at `δ_0` via half-line resolvents. -/
theorem saResolvent_discreteSchrodinger_delta0 (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    let D := 1 - weylMMinus V z * weylMPlus V z
    let uL := saResolvent (leftHalfLineOp V) z e0Nat
    let uR := saResolvent (rightHalfLineOp V) z e0Nat
    ∀ n : ℤ, saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ 0) n =
      if n ≤ 0 then D⁻¹ * uL (-n).natAbs else -(D⁻¹ * weylMMinus V z) * uR (n - 1).natAbs := by
  intro D uL uR
  have hD : D ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero V hz
  have huL : (leftHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) uL = e0Nat :=
    sub_apply_saResolvent (isSelfAdjoint_leftHalfLineOp V) hz.ne' e0Nat
  have huR : (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) uR = e0Nat :=
    sub_apply_saResolvent (isSelfAdjoint_rightHalfLineOp V) hz.ne' e0Nat
  have huL0 : uL 0 = weylMMinus V z := (inner_e0Nat_left uL).symm
  have huR0 : uR 0 = weylMPlus V z := (inner_e0Nat_left uR).symm
  let w : ℓ²ℤ := ⟨fun n ↦ if n ≤ 0 then D⁻¹ * uL (-n).natAbs
    else -(D⁻¹ * weylMMinus V z) * uR (n - 1).natAbs,
    memℓp_glue uL uR D⁻¹ (-(D⁻¹ * weylMMinus V z))⟩
  have hw_val : ∀ n : ℤ, w n = if n ≤ 0 then D⁻¹ * uL (-n).natAbs
      else -(D⁻¹ * weylMMinus V z) * uR (n - 1).natAbs := fun _ ↦ rfl
  have hw : (JacobiOperator.discreteSchrodinger V - z • ContinuousLinearMap.id ℂ ℓ²ℤ) w =
      deltaZ 0 := by
    ext n
    change JacobiOperator.discreteSchrodinger V w n - z * w n = deltaZ 0 n
    rw [JacobiOperator.discreteSchrodinger_apply]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 := congr($huL 0)
      change leftHalfLineOp V uL 0 - z * uL 0 = e0Nat 0 at h0
      rw [leftHalfLineOp_apply_zero, e0Nat_apply, huL0] at h0
      simp only [↓reduceIte] at h0
      simp only [hw_val, deltaZ_apply, ↓reduceIte]
      norm_num
      rw [huL0, huR0]
      have hD_inv : D⁻¹ * (1 - weylMMinus V z * weylMPlus V z) = 1 := inv_mul_cancel₀ hD
      linear_combination D⁻¹ * h0 + hD_inv
    · by_cases hn1 : n = 1
      · subst hn1
        have h0 := congr($huR 0)
        change rightHalfLineOp V uR 0 - z * uR 0 = e0Nat 0 at h0
        rw [rightHalfLineOp_apply_zero, e0Nat_apply] at h0
        simp only [↓reduceIte] at h0
        rw [deltaZ_apply]
        simp only [one_ne_zero, ↓reduceIte, hw_val]
        norm_num
        rw [huL0]
        linear_combination -(D⁻¹ * weylMMinus V z) * h0
      · by_cases hneg : n ≤ -1
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k + 1 : ℤ) := ⟨(-n - 1).natAbs, by omega⟩
          subst hk
          have hL := congr($huL (k + 1))
          change leftHalfLineOp V uL (k + 1) - z * uL (k + 1) = e0Nat (k + 1) at hL
          rw [leftHalfLineOp_apply_succ, e0Nat_apply] at hL
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hL
          have hne0 : -(k + 1 : ℤ) ≠ 0 := by omega
          rw [deltaZ_apply]
          have hc1 : (-(k + 1 : ℤ)) + 1 ≤ 0 := by omega
          have hc2 : (-(k + 1 : ℤ)) ≤ 0 := by omega
          have hc3 : (-(k + 1 : ℤ)) - 1 ≤ 0 := by omega
          have ha1 : (-((-(k + 1 : ℤ)) + 1)).natAbs = k := by omega
          have ha2 : (-(-(k + 1 : ℤ))).natAbs = k + 1 := by omega
          have ha3 : (-((-(k + 1 : ℤ)) - 1)).natAbs = k + 2 := by omega
          simp only [hne0, hw_val, hc1, hc2, hc3, ↓reduceIte, ha1, ha2, ha3]
          linear_combination D⁻¹ * hL
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k + 2 : ℤ) := ⟨(n - 2).natAbs, by omega⟩
          subst hk
          have hR := congr($huR (k + 1))
          change rightHalfLineOp V uR (k + 1) - z * uR (k + 1) = e0Nat (k + 1) at hR
          rw [rightHalfLineOp_apply_succ, e0Nat_apply] at hR
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hR
          have hne0 : (k + 2 : ℤ) ≠ 0 := by omega
          rw [deltaZ_apply]
          have hc1 : ¬ ((k + 2 : ℤ) + 1 ≤ 0) := by omega
          have hc2 : ¬ ((k + 2 : ℤ) ≤ 0) := by omega
          have hc3 : ¬ ((k + 2 : ℤ) - 1 ≤ 0) := by omega
          have ha1 : ((k + 2 : ℤ) + 1 - 1).natAbs = k + 2 := by omega
          have ha2 : ((k + 2 : ℤ) - 1).natAbs = k + 1 := by omega
          have ha3 : ((k + 2 : ℤ) - 1 - 1).natAbs = k := by omega
          simp only [hne0, hw_val, hc1, hc2, hc3, ↓reduceIte, ha1, ha2, ha3]
          linear_combination -(D⁻¹ * weylMMinus V z) * hR
  have hsol : saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ 0) = w := by
    rw [← hw, saResolvent_sub_apply (isSelfAdjoint_discreteSchrodinger V) hz.ne']
  intro n
  rw [hsol]

/-- Explicit whole-line resolvent formula at `δ_1` via half-line resolvents. -/
theorem saResolvent_discreteSchrodinger_delta1 (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    let D := 1 - weylMMinus V z * weylMPlus V z
    let uL := saResolvent (leftHalfLineOp V) z e0Nat
    let uR := saResolvent (rightHalfLineOp V) z e0Nat
    ∀ n : ℤ, saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ 1) n =
      if n ≤ 0 then -(D⁻¹ * weylMPlus V z) * uL (-n).natAbs else D⁻¹ * uR (n - 1).natAbs := by
  intro D uL uR
  have hD : D ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero V hz
  have huL : (leftHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) uL = e0Nat :=
    sub_apply_saResolvent (isSelfAdjoint_leftHalfLineOp V) hz.ne' e0Nat
  have huR : (rightHalfLineOp V - z • ContinuousLinearMap.id ℂ ℓ²ℕ) uR = e0Nat :=
    sub_apply_saResolvent (isSelfAdjoint_rightHalfLineOp V) hz.ne' e0Nat
  have huL0 : uL 0 = weylMMinus V z := (inner_e0Nat_left uL).symm
  have huR0 : uR 0 = weylMPlus V z := (inner_e0Nat_left uR).symm
  let w : ℓ²ℤ := ⟨fun n ↦ if n ≤ 0 then -(D⁻¹ * weylMPlus V z) * uL (-n).natAbs
    else D⁻¹ * uR (n - 1).natAbs,
    memℓp_glue uL uR (-(D⁻¹ * weylMPlus V z)) D⁻¹⟩
  have hw_val : ∀ n : ℤ, w n = if n ≤ 0 then -(D⁻¹ * weylMPlus V z) * uL (-n).natAbs
      else D⁻¹ * uR (n - 1).natAbs := fun _ ↦ rfl
  have hw : (JacobiOperator.discreteSchrodinger V - z • ContinuousLinearMap.id ℂ ℓ²ℤ) w =
      deltaZ 1 := by
    ext n
    change JacobiOperator.discreteSchrodinger V w n - z * w n = deltaZ 1 n
    rw [JacobiOperator.discreteSchrodinger_apply]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 := congr($huL 0)
      change leftHalfLineOp V uL 0 - z * uL 0 = e0Nat 0 at h0
      rw [leftHalfLineOp_apply_zero, e0Nat_apply] at h0
      simp only [↓reduceIte] at h0
      rw [deltaZ_apply]
      simp only [zero_ne_one, ↓reduceIte, hw_val]
      norm_num
      rw [huR0]
      linear_combination -(D⁻¹ * weylMPlus V z) * h0
    · by_cases hn1 : n = 1
      · subst hn1
        have h0 := congr($huR 0)
        change rightHalfLineOp V uR 0 - z * uR 0 = e0Nat 0 at h0
        rw [rightHalfLineOp_apply_zero, e0Nat_apply, huR0] at h0
        simp only [↓reduceIte] at h0
        simp only [hw_val, deltaZ_apply, ↓reduceIte]
        norm_num
        rw [huL0, huR0]
        have hD_inv : D⁻¹ * (1 - weylMMinus V z * weylMPlus V z) = 1 := inv_mul_cancel₀ hD
        linear_combination D⁻¹ * h0 + hD_inv
      · by_cases hneg : n ≤ -1
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k + 1 : ℤ) := ⟨(-n - 1).natAbs, by omega⟩
          subst hk
          have hL := congr($huL (k + 1))
          change leftHalfLineOp V uL (k + 1) - z * uL (k + 1) = e0Nat (k + 1) at hL
          rw [leftHalfLineOp_apply_succ, e0Nat_apply] at hL
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hL
          have hne1 : -(k + 1 : ℤ) ≠ 1 := by omega
          rw [deltaZ_apply]
          have hc1 : (-(k + 1 : ℤ)) + 1 ≤ 0 := by omega
          have hc2 : (-(k + 1 : ℤ)) ≤ 0 := by omega
          have hc3 : (-(k + 1 : ℤ)) - 1 ≤ 0 := by omega
          have ha1 : (-((-(k + 1 : ℤ)) + 1)).natAbs = k := by omega
          have ha2 : (-(-(k + 1 : ℤ))).natAbs = k + 1 := by omega
          have ha3 : (-((-(k + 1 : ℤ)) - 1)).natAbs = k + 2 := by omega
          simp only [hne1, hw_val, hc1, hc2, hc3, ↓reduceIte, ha1, ha2, ha3]
          linear_combination -(D⁻¹ * weylMPlus V z) * hL
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k + 2 : ℤ) := ⟨(n - 2).natAbs, by omega⟩
          subst hk
          have hR := congr($huR (k + 1))
          change rightHalfLineOp V uR (k + 1) - z * uR (k + 1) = e0Nat (k + 1) at hR
          rw [rightHalfLineOp_apply_succ, e0Nat_apply] at hR
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hR
          have hne1 : (k + 2 : ℤ) ≠ 1 := by omega
          rw [deltaZ_apply]
          have hc1 : ¬ ((k + 2 : ℤ) + 1 ≤ 0) := by omega
          have hc2 : ¬ ((k + 2 : ℤ) ≤ 0) := by omega
          have hc3 : ¬ ((k + 2 : ℤ) - 1 ≤ 0) := by omega
          have ha1 : ((k + 2 : ℤ) + 1 - 1).natAbs = k + 2 := by omega
          have ha2 : ((k + 2 : ℤ) - 1).natAbs = k + 1 := by omega
          have ha3 : ((k + 2 : ℤ) - 1 - 1).natAbs = k := by omega
          simp only [hne1, hw_val, hc1, hc2, hc3, ↓reduceIte, ha1, ha2, ha3]
          linear_combination D⁻¹ * hR
  have hsol : saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ 1) = w := by
    rw [← hw, saResolvent_sub_apply (isSelfAdjoint_discreteSchrodinger V) hz.ne']
  intro n
  rw [hsol]

/-- Exact $2 \times 2$ Green's matrix formulas at sites `0, 1`. -/
theorem greensFn_zero_zero (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    greensFn V z 0 0 = weylMMinus V z / (1 - weylMMinus V z * weylMPlus V z) := by
  have h := saResolvent_discreteSchrodinger_delta0 V hz 0
  simp only [greensFn, inner_deltaZ_left, le_refl, ↓reduceIte, neg_zero, Int.natAbs_zero] at h ⊢
  rw [h, ← inner_e0Nat_left, ← weylMMinus, div_eq_inv_mul]

theorem greensFn_one_zero (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    greensFn V z 1 0 = -(weylMMinus V z * weylMPlus V z) /
      (1 - weylMMinus V z * weylMPlus V z) := by
  have h := saResolvent_discreteSchrodinger_delta0 V hz 1
  simp only [greensFn, inner_deltaZ_left] at h ⊢
  rw [h]
  norm_num
  rw [← inner_e0Nat_left, ← weylMPlus]
  ring

theorem greensFn_zero_one (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    greensFn V z 0 1 = -(weylMMinus V z * weylMPlus V z) /
      (1 - weylMMinus V z * weylMPlus V z) := by
  have h := saResolvent_discreteSchrodinger_delta1 V hz 0
  simp only [greensFn, inner_deltaZ_left, le_refl, ↓reduceIte, neg_zero, Int.natAbs_zero] at h ⊢
  rw [h, ← inner_e0Nat_left, ← weylMMinus]
  ring

theorem greensFn_one_one (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    greensFn V z 1 1 = weylMPlus V z / (1 - weylMMinus V z * weylMPlus V z) := by
  have h := saResolvent_discreteSchrodinger_delta1 V hz 1
  simp only [greensFn, inner_deltaZ_left] at h ⊢
  rw [h]
  norm_num
  rw [← inner_e0Nat_left, ← weylMPlus, div_eq_inv_mul]

/-- Exact imaginary-part determinant identity for the $2 \times 2$ Green's matrix at `(0, 1)`. -/
theorem det_im_greensMatrix (V : ℓ∞ℤ) {z : ℂ} (hz : 0 < z.im) :
    (greensFn V z 1 1).im * (greensFn V z 0 0).im - (greensFn V z 0 1).im ^ 2 =
      (weylMMinus V z).im * (weylMPlus V z).im /
        ‖1 - weylMMinus V z * weylMPlus V z‖ ^ 2 := by
  rw [greensFn_zero_zero V hz, greensFn_one_one V hz, greensFn_zero_one V hz]
  set mL := weylMMinus V z
  set mR := weylMPlus V z
  set D := 1 - mL * mR
  have hD : D ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero V hz
  have hDsq : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD
  rw [← Complex.normSq_eq_norm_sq]
  have hdiv_im : ∀ w : ℂ, (w / D).im = (w.im * D.re - w.re * D.im) / Complex.normSq D := fun w ↦ by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    ring
  rw [hdiv_im mR, hdiv_im mL, hdiv_im (-(mL * mR))]
  have hD_re : D.re = 1 - (mL.re * mR.re - mL.im * mR.im) := by simp [D]
  have hD_im : D.im = -(mL.re * mR.im + mL.im * mR.re) := by simp [D]
  have hD_nsq : Complex.normSq D =
      (1 - (mL.re * mR.re - mL.im * mR.im)) ^ 2 + (mL.re * mR.im + mL.im * mR.re) ^ 2 := by
    rw [Complex.normSq_apply, hD_re, hD_im]; ring
  field_simp [hDsq.ne']
  rw [hD_re, hD_im, hD_nsq]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Elementary denominator bound `‖1 - mL * mR‖^2 ≤ (1 + ‖mL‖^2) * (1 + ‖mR‖^2)`. -/
theorem norm_sq_one_sub_mul_le (mL mR : ℂ) :
    ‖1 - mL * mR‖ ^ 2 ≤ (1 + ‖mL‖ ^ 2) * (1 + ‖mR‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, zero_sub]
  nlinarith [sq_nonneg (mL.re + mR.re), sq_nonneg (mL.im - mR.im)]

/-- Riccati decomposition of `Im G_V(0, 0; E + iε) / ‖G_V(0, 0; E + iε)‖^2`. -/
theorem im_greensFn_zero_zero_div_norm_sq (V : ℓ∞ℤ) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0).im /
        ‖greensFn V ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ^ 2 =
      ε + (weylMMinus (shiftPotential (-1) V) ((E : ℂ) + (ε : ℂ) * I)).im +
        (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im := by
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : 0 < z.im := by simp [z, hε]
  have hmL : weylMMinus V z ≠ 0 := weylMMinus_ne_zero V hz
  have hD : 1 - weylMMinus V z * weylMPlus V z ≠ 0 :=
    one_sub_weylMMinus_mul_weylMPlus_ne_zero V hz
  have hinv : -(greensFn V z 0 0)⁻¹ = -(weylMMinus V z)⁻¹ + weylMPlus V z := by
    rw [greensFn_zero_zero V hz, inv_div]
    field_simp [hmL, hD]
    ring
  have hricL : -(weylMMinus V z)⁻¹ = z - (V 0 : ℂ) + weylMMinus (shiftPotential (-1) V) z := by
    rw [weylMMinus_eq_weylMPlus_rev, neg_inv_weylMPlus (revPotential V) hz, revPotential_apply,
      show (1 : ℤ) - 1 = 0 by norm_num, shiftPotential_one_revPotential_eq_rev,
      ← weylMMinus_eq_weylMPlus_rev]
  rw [hricL] at hinv
  have him := congrArg Complex.im hinv
  rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg] at him
  simpa [z, add_assoc] using him

/-- Constant potential `n ↦ c` in `ℓ∞ℤ`. -/
def constPotential (c : ℝ) : ℓ∞ℤ :=
  ⟨fun _ ↦ c, memℓp_infty ⟨|c|, by rintro _ ⟨_, rfl⟩; simp⟩⟩

@[simp] lemma constPotential_apply (c : ℝ) (n : ℤ) : constPotential c n = c := rfl

lemma shiftPotential_constPotential (k : ℤ) (c : ℝ) :
    shiftPotential k (constPotential c) = constPotential c := by ext n; rfl

lemma revPotential_constPotential (c : ℝ) :
    revPotential (constPotential c) = constPotential c := by ext n; rfl

/-- Uniform positive lower bound on `Im m_-(E + iε; constPotential c)` inside `(c - 2, c + 2)`. -/
theorem constPotential_im_weylMMinus_pos (c E : ℝ) (hlo : c - 2 < E) (hhi : E < c + 2) :
    ∃ η > 0, ∀ ε ∈ Ioo (0 : ℝ) η,
      η ≤ (weylMMinus (constPotential c) ((E : ℂ) + (ε : ℂ) * I)).im ∧
      ‖weylMMinus (constPotential c) ((E : ℂ) + (ε : ℂ) * I)‖ ≤ 1 := by
  have hδ : 0 < 4 - (E - c) ^ 2 := by nlinarith
  let δ : ℝ := 4 - (E - c) ^ 2
  have hδ0 : 0 < δ := hδ
  refine ⟨min (δ / 8) (Real.sqrt (δ / 8)), lt_min (by positivity) (by positivity), fun ε hε ↦ ?_⟩
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : 0 < z.im := by simp [z, hε.1]
  have heq_m : weylMMinus (constPotential c) z = weylMPlus (constPotential c) z := by
    rw [weylMMinus_eq_weylMPlus_rev, revPotential_constPotential]
  rw [heq_m]
  set m := weylMPlus (constPotential c) z
  have hm_im : 0 < m.im := im_weylMPlus_pos (constPotential c) hz
  have hric_im : m.im / ‖m‖ ^ 2 = ε + m.im := by
    have h := im_weylMPlus_div_norm_sq (constPotential c) E hε.1
    rwa [shiftPotential_constPotential] at h
  have hnorm_le1 : ‖m‖ ≤ 1 := by
    have hsq_lt : ‖m‖ ^ 2 < 1 := by
      have hgt : m.im < m.im / ‖m‖ ^ 2 := by linarith [hε.1]
      have hpos_sq : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (weylMPlus_ne_zero _ hz))
      exact (lt_div_iff₀ hpos_sq).mp hgt |> fun h ↦ by nlinarith
    nlinarith [norm_nonneg m]
  have hquad : m ^ 2 + (z - (c : ℂ)) * m + 1 = 0 := by
    have hr := weylMPlus_riccati_mul (constPotential c) hz.ne'
    rw [shiftPotential_constPotential, constPotential_apply] at hr
    linear_combination hr
  have hre : m.re ^ 2 - m.im ^ 2 + (E - c) * m.re - ε * m.im + 1 = 0 := by
    have h := congrArg Complex.re hquad
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.one_re, Complex.zero_re, z, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero,
      zero_add] at h
    nlinarith
  have hm_im_le1 : m.im ≤ 1 :=
    (le_abs_self m.im).trans ((Complex.abs_im_le_norm m).trans hnorm_le1)
  have hε_le : ε ≤ δ / 8 := hε.2.le.trans (min_le_left _ _)
  have h4b : δ / 2 ≤ 4 * m.im ^ 2 := by
    have h1 : 4 * m.im ^ 2 + 4 * ε * m.im = (2 * m.re + (E - c)) ^ 2 + δ := by
      dsimp only [δ]; linear_combination -4 * hre
    have h2 : 4 * ε * m.im ≤ δ / 2 := by nlinarith [hε.1, hm_im, hm_im_le1, hε_le]
    nlinarith [sq_nonneg (2 * m.re + (E - c))]
  have hge_sqrt : Real.sqrt (δ / 8) ≤ m.im := by
    rw [← Real.sqrt_sq hm_im.le]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨(min_le_right _ _).trans hge_sqrt, hnorm_le1⟩

end WeylFunctions

/-! ### 2. Green's Function Symmetry, Transfer Congruence, and Spectral Density Matrix -/

section SpectralDensityMatrix

private lemma conjL2_memℓp (ψ : ℓ²ℤ) : Memℓp (fun n : ℤ ↦ star (ψ n)) 2 := by
  have h := lp.memℓp ψ
  refine Memℓp.mono' h (fun n ↦ by simp)

private def conjVec (ψ : ℓ²ℤ) : ℓ²ℤ := ⟨fun n ↦ star (ψ n), conjL2_memℓp ψ⟩

@[simp] private lemma conjVec_apply (ψ : ℓ²ℤ) (n : ℤ) : conjVec ψ n = star (ψ n) := rfl

private lemma conjVec_deltaZ (k : ℤ) : conjVec (deltaZ k) = deltaZ k := by
  ext n
  by_cases h : n = k
  · subst h; simp [deltaZ]
  · simp [deltaZ, Pi.single_eq_of_ne h]

private lemma discreteSchrodinger_conjVec (V : ℓ∞ℤ) (ψ : ℓ²ℤ) :
    JacobiOperator.discreteSchrodinger V (conjVec ψ) =
      conjVec (JacobiOperator.discreteSchrodinger V ψ) := by
  ext n
  simp [JacobiOperator.discreteSchrodinger_apply]

private lemma saResolvent_discreteSchrodinger_conjVec (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0)
    (ψ : ℓ²ℤ) :
    saResolvent (JacobiOperator.discreteSchrodinger V) (star z) (conjVec ψ) =
      conjVec (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ) := by
  have hzs : (star z).im ≠ 0 := by simp [hz]
  have h1 : (JacobiOperator.discreteSchrodinger V - star z • ContinuousLinearMap.id ℂ ℓ²ℤ)
      (conjVec (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ)) = conjVec ψ := by
    ext n
    have h2 := congr($(sub_apply_saResolvent (isSelfAdjoint_discreteSchrodinger V) hz ψ) n)
    change JacobiOperator.discreteSchrodinger V
      (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ) n -
      z * saResolvent (JacobiOperator.discreteSchrodinger V) z ψ n = ψ n at h2
    have h3 := congrArg star h2
    simp only [star_sub, star_mul] at h3
    change JacobiOperator.discreteSchrodinger V
      (conjVec (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ)) n -
      star z * (conjVec (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ)) n = star (ψ n)
    rw [discreteSchrodinger_conjVec]
    change star (JacobiOperator.discreteSchrodinger V
      (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ) n) -
      star z * star (saResolvent (JacobiOperator.discreteSchrodinger V) z ψ n) = star (ψ n)
    linear_combination h3
  rw [← h1, saResolvent_sub_apply (isSelfAdjoint_discreteSchrodinger V) hzs]

/-- Symmetry `G_V(m, n; z) = G_V(n, m; z)` of the whole-line Green's function. -/
theorem greensFn_symm (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0) (m n : ℤ) :
    greensFn V z m n = greensFn V z n m := by
  have h1 : greensFn V z m n =
      ⟪ContinuousLinearMap.adjoint (saResolvent (JacobiOperator.discreteSchrodinger V) z)
        (deltaZ m), deltaZ n⟫_ℂ := by
    rw [greensFn, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, adjoint_saResolvent (isSelfAdjoint_discreteSchrodinger V) hz,
    ← conjVec_deltaZ m, saResolvent_discreteSchrodinger_conjVec V hz (deltaZ m),
    ← inner_conj_symm, inner_deltaZ_left, conjVec_apply,
    show (starRingEnd ℂ) (star _) = _ from star_star _]
  exact (inner_deltaZ_left n _).symm

/-- Polarization identity for `greensFn V z m n` using real-symmetry. -/
theorem inner_saResolvent_add_deltaZ (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0) (m n : ℤ) :
    ⟪deltaZ m + deltaZ n,
        saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ m + deltaZ n)⟫_ℂ =
      greensFn V z m m + greensFn V z n n + 2 * greensFn V z m n := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  change greensFn V z m m + greensFn V z m n + (greensFn V z n m + greensFn V z n n) = _
  rw [greensFn_symm V hz n m]
  ring

/-- Whole-line Schrödinger recurrence for `greensFn V z a b`. -/
theorem greensFn_step (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0) (k n : ℤ) :
    greensFn V z (k + 2) n =
      (z - (V (k + 1) : ℂ)) * greensFn V z (k + 1) n - greensFn V z k n +
        if k + 1 = n then 1 else 0 := by
  have h := congr($(sub_apply_saResolvent (isSelfAdjoint_discreteSchrodinger V) hz (deltaZ n))
    (k + 1))
  change JacobiOperator.discreteSchrodinger V
    (saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ n)) (k + 1) -
    z * saResolvent (JacobiOperator.discreteSchrodinger V) z (deltaZ n) (k + 1) = deltaZ n (k + 1)
    at h
  rw [JacobiOperator.discreteSchrodinger_apply, show (k + 1) + 1 = k + 2 by ring,
    add_sub_cancel_right, deltaZ_apply] at h
  simp only [greensFn, inner_deltaZ_left]
  linear_combination h

/-- The $2 \times 2$ complex Green's matrix at bond `(k, k + 1)`. -/
def greensMatrix (V : ℓ∞ℤ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![greensFn V z (k + 1) (k + 1), greensFn V z (k + 1) k;
     greensFn V z k (k + 1), greensFn V z k k]

/-- One-step Schrödinger transfer matrix at site `k + 1`. -/
def stepTransferMatrix (V : ℓ∞ℤ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z - (V (k + 1) : ℂ), -1; 1, 0]

/-- Exact $2 \times 2$ Green's matrix transfer recursion:
`M_V(k + 1; z) = A_k(z) * M_V(k; z) * A_k(z)ᵀ + !![z - V (k + 1), 1; 1, 0]`. -/
theorem greensMatrix_succ (V : ℓ∞ℤ) (k : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    greensMatrix V (k + 1) z =
      stepTransferMatrix V k z * greensMatrix V k z * (stepTransferMatrix V k z)ᵀ +
        !![z - (V (k + 1) : ℂ), 1; 1, 0] := by
  set a : ℂ := z - (V (k + 1) : ℂ)
  have h1 : greensFn V z (k + 2) (k + 1) = a * greensFn V z (k + 1) (k + 1) -
      greensFn V z k (k + 1) + 1 := by
    simpa [a] using greensFn_step V hz k (k + 1)
  have h2 : greensFn V z (k + 2) k = a * greensFn V z (k + 1) k - greensFn V z k k := by
    have hne : ¬ (k + 1 = k) := by omega
    simpa [a, hne] using greensFn_step V hz k k
  have h3 : greensFn V z (k + 2) (k + 2) =
      a * greensFn V z (k + 1) (k + 2) - greensFn V z k (k + 2) := by
    have hne : ¬ (k + 1 = k + 2) := by omega
    simpa [a, hne] using greensFn_step V hz k (k + 2)
  have hs0 : greensFn V z k (k + 1) = greensFn V z (k + 1) k := greensFn_symm V hz k (k + 1)
  have hs1 : greensFn V z (k + 1) (k + 2) = greensFn V z (k + 2) (k + 1) :=
    greensFn_symm V hz (k + 1) (k + 2)
  have hs2 : greensFn V z k (k + 2) = greensFn V z (k + 2) k := greensFn_symm V hz k (k + 2)
  have ha : z - (V (k + 1) : ℂ) = a := rfl
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [greensMatrix, stepTransferMatrix, ha, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show (k + 1) + 1 = k + 2 by ring]
  · linear_combination h3 + a * hs1 - hs2 + a * h1 - h2
  · linear_combination h1
  · linear_combination hs1 + h1 - hs0
  · ring

/-- Radon–Nikodym Lebesgue density of the diagonal spectral measure of `discreteSchrodinger V`
at vector `ψ`. -/
def rnDiag (V : ℓ∞ℤ) (ψ : ℓ²ℤ) (E : ℝ) : ℝ :=
  ((PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ).rnDeriv volume E).toReal

lemma rnDiag_nonneg (V : ℓ∞ℤ) (ψ : ℓ²ℤ) (E : ℝ) : 0 ≤ rnDiag V ψ E :=
  ENNReal.toReal_nonneg

lemma measurable_rnDiag (V : ℓ∞ℤ) (ψ : ℓ²ℤ) : Measurable (rnDiag V ψ) :=
  ENNReal.measurable_toReal.comp
    ((PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ).measurable_rnDeriv volume)

/-- The $2 \times 2$ real Radon–Nikodym spectral density matrix `R_V(k; E)` at bond `(k, k + 1)`.
-/
def spectralDensityMatrix (V : ℓ∞ℤ) (k : ℤ) (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f11 := rnDiag V (deltaZ (k + 1)) E
  let f00 := rnDiag V (deltaZ k) E
  let f01 := (rnDiag V (deltaZ (k + 1) + deltaZ k) E - f11 - f00) / 2
  !![f11, f01; f01, f00]

/-- Real one-step Schrödinger transfer matrix at site `k + 1`. -/
def realStepTransfer (V : ℓ∞ℤ) (k : ℤ) (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E - V (k + 1), -1; 1, 0]

lemma det_realStepTransfer (V : ℓ∞ℤ) (k : ℤ) (E : ℝ) :
    (realStepTransfer V k E).det = 1 := by
  rw [realStepTransfer, Matrix.det_fin_two]; simp

/-- Entrywise Poisson boundary convergence `(1/π) Im M_V(k; E + iε) → R_V(k; E)` for a.e. `E`. -/
theorem ae_tendsto_im_greensMatrix (V : ℓ∞ℤ) (k : ℤ) :
    ∀ᵐ (E : ℝ) ∂volume, ∀ i j : Fin 2,
      Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) i j).im)
        (𝓝[>] 0) (𝓝 (spectralDensityMatrix V k E i j)) := by
  have hP : ∀ ψ : ℓ²ℤ, ∀ᵐ (E : ℝ) ∂volume,
      Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
        (⟪ψ, saResolvent (JacobiOperator.discreteSchrodinger V)
          ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ).im) (𝓝[>] 0) (𝓝 (rnDiag V ψ E)) := fun ψ ↦ by
    have hdiag : ((JacobiOperator.discreteSchrodinger V).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger V)).diag ψ =
        PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ := by
      simp only [PaperLib.JacobiOperator.schrodingerScalarMeasure_def,
        PaperLib.JacobiOperator.jacobiScalarMeasure_def,
        PaperLib.JacobiOperator.jacobiSpectralPVM_def,
        JacobiOperator.discreteSchrodinger_def]
    have hp := ae_tendsto_poissonIntegral_rnDeriv
      (((JacobiOperator.discreteSchrodinger V).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger V)).diag ψ)
    filter_upwards [hp] with E hE
    rw [rnDiag, ← hdiag]
    refine hE.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [im_inner_saResolvent_eq_poisson (isSelfAdjoint_discreteSchrodinger V) E
      (Set.mem_Ioi.mp hε) ψ]
  filter_upwards [hP (deltaZ (k + 1)), hP (deltaZ k), hP (deltaZ (k + 1) + deltaZ k)] with
    E h11 h00 hsum i j
  have hpol_lim : Tendsto (fun ε : ℝ ↦
      Real.pi⁻¹ * (greensFn V ((E : ℂ) + (ε : ℂ) * I) (k + 1) k).im)
      (𝓝[>] 0) (𝓝 ((rnDiag V (deltaZ (k + 1) + deltaZ k) E -
        rnDiag V (deltaZ (k + 1)) E - rnDiag V (deltaZ k) E) / 2)) := by
    refine (((hsum.sub h11).sub h00).div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [(Set.mem_Ioi.mp hε).ne']
    have hpol := congrArg Complex.im (inner_saResolvent_add_deltaZ V hz (k + 1) k)
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero] at hpol
    dsimp only [greensFn] at hpol ⊢
    rw [hpol]; ring
  fin_cases i <;> fin_cases j
  · exact h11
  · exact hpol_lim
  · refine hpol_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [(Set.mem_Ioi.mp hε).ne']
    change Real.pi⁻¹ * (greensFn V _ (k + 1) k).im = Real.pi⁻¹ * (greensFn V _ k (k + 1)).im
    rw [greensFn_symm V hz (k + 1) k]
  · exact h00

/-- A.e. determinant limit at bond `(0, 1)` in terms of `m_±`. -/
theorem ae_tendsto_det_im_greensMatrix_zero (V : ℓ∞ℤ) :
    ∀ᵐ (E : ℝ) ∂volume,
      Tendsto (fun ε : ℝ ↦ (Real.pi ^ 2)⁻¹ *
        ((weylMMinus V ((E : ℂ) + (ε : ℂ) * I)).im *
          (weylMPlus V ((E : ℂ) + (ε : ℂ) * I)).im /
          ‖1 - weylMMinus V ((E : ℂ) + (ε : ℂ) * I) *
            weylMPlus V ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2))
        (𝓝[>] 0) (𝓝 ((spectralDensityMatrix V 0 E).det)) := by
  filter_upwards [ae_tendsto_im_greensMatrix V 0] with E hE
  have hdet := ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))
  rw [← Matrix.det_fin_two] at hdet
  refine hdet.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : 0 < ((E : ℂ) + (ε : ℂ) * I).im := by simp [Set.mem_Ioi.mp hε]
  have hsymm := greensFn_symm V hz.ne' 0 1
  have hdm := det_im_greensMatrix V hz
  change Real.pi⁻¹ * (greensFn V _ 1 1).im * (Real.pi⁻¹ * (greensFn V _ 0 0).im) -
    Real.pi⁻¹ * (greensFn V _ 1 0).im * (Real.pi⁻¹ * (greensFn V _ 0 1).im) = _
  rw [← hsymm]
  calc Real.pi⁻¹ * (greensFn V _ 1 1).im * (Real.pi⁻¹ * (greensFn V _ 0 0).im) -
        Real.pi⁻¹ * (greensFn V _ 0 1).im * (Real.pi⁻¹ * (greensFn V _ 0 1).im)
      = (Real.pi ^ 2)⁻¹ * ((greensFn V _ 1 1).im * (greensFn V _ 0 0).im -
          (greensFn V _ 0 1).im ^ 2) := by ring
    _ = _ := by rw [hdm]

private lemma im_stepTransfer_conj_add (a ε : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ) + (ε : ℂ) * I, -1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ) + (ε : ℂ) * I, 1; 1, 0]
    let C := A * M * Aᵀ + B
    ((C 0 0).im = a ^ 2 * (M 0 0).im - a * (M 0 1).im - a * (M 1 0).im + (M 1 1).im +
        2 * a * (ε * (M 0 0).re) - ε * (M 0 1).re - ε * (M 1 0).re - ε ^ 2 * (M 0 0).im + ε) ∧
    ((C 0 1).im = a * (M 0 0).im - (M 1 0).im + ε * (M 0 0).re) ∧
    ((C 1 0).im = a * (M 0 0).im - (M 0 1).im + ε * (M 0 0).re) ∧
    ((C 1 1).im = (M 0 0).im) := by
  intro A B C
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [C, A, B, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]; ring)

private lemma realStepTransfer_conj_entries (a : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, -1; 1, 0]
    let C := A * R * Aᵀ
    (C 0 0 = a ^ 2 * R 0 0 - a * R 0 1 - a * R 1 0 + R 1 1) ∧
    (C 0 1 = a * R 0 0 - R 1 0) ∧
    (C 1 0 = a * R 0 0 - R 0 1) ∧
    (C 1 1 = R 0 0) := by
  intro A C
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [C, A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

/-- A.e. transfer congruence `R_V(k + 1; E) = A_k(E) R_V(k; E) A_k(E)ᵀ`. -/
theorem ae_spectralDensityMatrix_succ (V : ℓ∞ℤ) (k : ℤ) :
    ∀ᵐ (E : ℝ) ∂volume,
      spectralDensityMatrix V (k + 1) E =
        realStepTransfer V k E * spectralDensityMatrix V k E * (realStepTransfer V k E)ᵀ := by
  have hmul : ∀ ψ : ℓ²ℤ, ∀ᵐ (E : ℝ) ∂volume,
      Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
        ⟪ψ, saResolvent (JacobiOperator.discreteSchrodinger V)
          ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ) (𝓝[>] 0) (𝓝 0) := fun ψ ↦
    ae_tendsto_mul_inner_saResolvent_zero (isSelfAdjoint_discreteSchrodinger V) ψ
  filter_upwards [ae_tendsto_im_greensMatrix V k, ae_tendsto_im_greensMatrix V (k + 1),
    hmul (deltaZ (k + 1)), hmul (deltaZ k), hmul (deltaZ (k + 1) + deltaZ k)] with
    E hEk hEk1 h11 h00 hsum
  have hε_re : ∀ i j : Fin 2,
      Tendsto (fun ε : ℝ ↦ ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) i j).re)
        (𝓝[>] 0) (𝓝 0) := by
    have hre_of : ∀ {ψ : ℓ²ℤ},
        Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
          ⟪ψ, saResolvent (JacobiOperator.discreteSchrodinger V)
            ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun ε : ℝ ↦ ε *
          (⟪ψ, saResolvent (JacobiOperator.discreteSchrodinger V)
            ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ).re) (𝓝[>] 0) (𝓝 0) := fun h ↦
      ((Complex.continuous_re.tendsto 0).comp h).congr fun ε ↦ by
        simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
    have hε_g11 : Tendsto (fun ε : ℝ ↦ ε * (greensFn V ((E : ℂ) + (ε : ℂ) * I) (k + 1) (k + 1)).re)
        (𝓝[>] 0) (𝓝 0) := hre_of h11
    have hε_g00 : Tendsto (fun ε : ℝ ↦ ε * (greensFn V ((E : ℂ) + (ε : ℂ) * I) k k).re)
        (𝓝[>] 0) (𝓝 0) := hre_of h00
    have hε_g01 : Tendsto (fun ε : ℝ ↦ ε * (greensFn V ((E : ℂ) + (ε : ℂ) * I) (k + 1) k).re)
        (𝓝[>] 0) (𝓝 0) := by
      have hre_sum := hre_of hsum
      have hcomb : Tendsto (fun ε : ℝ ↦
          (ε * (⟪deltaZ (k + 1) + deltaZ k, saResolvent (JacobiOperator.discreteSchrodinger V)
            ((E : ℂ) + (ε : ℂ) * I) (deltaZ (k + 1) + deltaZ k)⟫_ℂ).re -
            ε * (greensFn V ((E : ℂ) + (ε : ℂ) * I) (k + 1) (k + 1)).re -
            ε * (greensFn V ((E : ℂ) + (ε : ℂ) * I) k k).re) / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hre_sum.sub hε_g11).sub hε_g00).div_const 2
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [(Set.mem_Ioi.mp hε).ne']
      have hpol := congrArg Complex.re (inner_saResolvent_add_deltaZ V hz (k + 1) k)
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hpol
      rw [hpol]; ring
    intro i j
    fin_cases i <;> fin_cases j
    · exact hε_g11
    · exact hε_g01
    · refine hε_g01.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [(Set.mem_Ioi.mp hε).ne']
      change ε * (greensFn V _ (k + 1) k).re = ε * (greensFn V _ k (k + 1)).re
      rw [greensFn_symm V hz (k + 1) k]
    · exact hε_g00
  have hε_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  set a : ℝ := E - V (k + 1)
  have hR_ent := realStepTransfer_conj_entries a (spectralDensityMatrix V k E)
  have hstep_eq : ∀ ε : ℝ, 0 < ε →
      greensMatrix V (k + 1) ((E : ℂ) + (ε : ℂ) * I) =
        !![(a : ℂ) + (ε : ℂ) * I, -1; 1, 0] * greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) *
          (!![(a : ℂ) + (ε : ℂ) * I, -1; 1, 0])ᵀ +
          !![(a : ℂ) + (ε : ℂ) * I, 1; 1, 0] := fun ε hε ↦ by
    have hz : ((E : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp [hε.ne']
    have ha_eq : (E : ℂ) + (ε : ℂ) * I - (V (k + 1) : ℂ) = (a : ℂ) + (ε : ℂ) * I := by
      simp only [a, Complex.ofReal_sub]; ring
    simpa only [stepTransferMatrix, ha_eq] using greensMatrix_succ V k hz
  ext i j
  refine tendsto_nhds_unique (hEk1 i j) ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have hlim : Tendsto (fun ε : ℝ ↦
        a ^ 2 * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).im) -
        a * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 1).im) -
        a * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 1 0).im) +
        (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 1 1).im) +
        2 * a * Real.pi⁻¹ * (ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).re) -
        Real.pi⁻¹ * (ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 1).re) -
        Real.pi⁻¹ * (ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 1 0).re) -
        ε ^ 2 * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).im) +
        Real.pi⁻¹ * ε) (𝓝[>] 0)
        (𝓝 (a ^ 2 * spectralDensityMatrix V k E 0 0 -
          a * spectralDensityMatrix V k E 0 1 -
          a * spectralDensityMatrix V k E 1 0 +
          spectralDensityMatrix V k E 1 1)) := by
      have h1 := (((((hEk 0 0).const_mul (a ^ 2)).sub ((hEk 0 1).const_mul a)).sub
        ((hEk 1 0).const_mul a)).add (hEk 1 1))
      simpa using (((((h1.add ((hε_re 0 0).const_mul (2 * a * Real.pi⁻¹))).sub
        ((hε_re 0 1).const_mul Real.pi⁻¹)).sub ((hε_re 1 0).const_mul Real.pi⁻¹)).sub
        ((hε_zero.pow 2).mul (hEk 0 0))).add (hε_zero.const_mul Real.pi⁻¹))
    rw [show (realStepTransfer V k E * spectralDensityMatrix V k E *
      (realStepTransfer V k E)ᵀ) 0 0 = _ from hR_ent.1]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hstep_eq ε (Set.mem_Ioi.mp hε), (im_stepTransfer_conj_add a ε _).1]; ring
  · have hlim : Tendsto (fun ε : ℝ ↦
        a * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).im) -
        (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 1 0).im) +
        Real.pi⁻¹ * (ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).re)) (𝓝[>] 0)
        (𝓝 (a * spectralDensityMatrix V k E 0 0 - spectralDensityMatrix V k E 1 0)) := by
      simpa using (((hEk 0 0).const_mul a).sub (hEk 1 0)).add ((hε_re 0 0).const_mul Real.pi⁻¹)
    rw [show (realStepTransfer V k E * spectralDensityMatrix V k E *
      (realStepTransfer V k E)ᵀ) 0 1 = _ from hR_ent.2.1]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hstep_eq ε (Set.mem_Ioi.mp hε), (im_stepTransfer_conj_add a ε _).2.1]; ring
  · have hlim : Tendsto (fun ε : ℝ ↦
        a * (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).im) -
        (Real.pi⁻¹ * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 1).im) +
        Real.pi⁻¹ * (ε * (greensMatrix V k ((E : ℂ) + (ε : ℂ) * I) 0 0).re)) (𝓝[>] 0)
        (𝓝 (a * spectralDensityMatrix V k E 0 0 - spectralDensityMatrix V k E 0 1)) := by
      simpa using (((hEk 0 0).const_mul a).sub (hEk 0 1)).add ((hε_re 0 0).const_mul Real.pi⁻¹)
    rw [show (realStepTransfer V k E * spectralDensityMatrix V k E *
      (realStepTransfer V k E)ᵀ) 1 0 = _ from hR_ent.2.2.1]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hstep_eq ε (Set.mem_Ioi.mp hε), (im_stepTransfer_conj_add a ε _).2.2.1]; ring
  · rw [show (realStepTransfer V k E * spectralDensityMatrix V k E *
      (realStepTransfer V k E)ᵀ) 1 1 = _ from hR_ent.2.2.2]
    refine (hEk 0 0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hstep_eq ε (Set.mem_Ioi.mp hε), (im_stepTransfer_conj_add a ε _).2.2.2]

/-- **Lattice-site invariance of `det R_V(k; E)`**: for every `k : ℤ`, for a.e. `E : ℝ`,
`det R_V(k; E) = det R_V(0; E)`. -/
theorem ae_det_spectralDensityMatrix_eq (V : ℓ∞ℤ) (k : ℤ) :
    ∀ᵐ (E : ℝ) ∂volume, (spectralDensityMatrix V k E).det = (spectralDensityMatrix V 0 E).det := by
  have hstep : ∀ m : ℤ, ∀ᵐ (E : ℝ) ∂volume,
      (spectralDensityMatrix V (m + 1) E).det = (spectralDensityMatrix V m E).det := fun m ↦ by
    filter_upwards [ae_spectralDensityMatrix_succ V m] with E hE
    rw [hE, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_realStepTransfer]
    ring
  induction k using Int.induction_on with
  | zero => exact ae_of_all _ fun _ ↦ rfl
  | succ n ih =>
    filter_upwards [hstep (n : ℤ), ih] with E h1 h2
    exact h1.trans h2
  | pred n ih =>
    filter_upwards [hstep (-(n : ℤ) - 1), ih] with E h1 h2
    rw [show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by ring] at h1
    exact h1.symm.trans h2

/-- A.e. nonnegativity and AM–GM bound `4 * det R_V(k; E) ≤ (rnDiag δ_k + rnDiag δ_{k+1})^2`. -/
theorem ae_det_spectralDensityMatrix_bounds (V : ℓ∞ℤ) (k : ℤ) :
    ∀ᵐ (E : ℝ) ∂volume, 0 ≤ (spectralDensityMatrix V k E).det ∧
      4 * (spectralDensityMatrix V k E).det ≤
        (rnDiag V (deltaZ k) E + rnDiag V (deltaZ (k + 1)) E) ^ 2 := by
  filter_upwards [ae_det_spectralDensityMatrix_eq V k,
    ae_tendsto_det_im_greensMatrix_zero V] with E hdet hlim
  have h0 : 0 ≤ (spectralDensityMatrix V 0 E).det :=
    ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hz : 0 < ((E : ℂ) + (ε : ℂ) * I).im := by simp [Set.mem_Ioi.mp hε]
      have h1 := im_weylMMinus_pos V hz
      have h2 := im_weylMPlus_pos V hz
      positivity)
  refine ⟨hdet ▸ h0, ?_⟩
  rw [spectralDensityMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (rnDiag V (deltaZ k) E - rnDiag V (deltaZ (k + 1)) E),
    sq_nonneg ((rnDiag V (deltaZ (k + 1) + deltaZ k) E - rnDiag V (deltaZ (k + 1)) E -
      rnDiag V (deltaZ k) E) / 2)]

end SpectralDensityMatrix

end Dynamics
