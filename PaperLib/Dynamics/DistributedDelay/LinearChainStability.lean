/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Dynamics.DistributedDelay.ErlangChain

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# MacDonald's Linear Chain Stability and Quartic Routh–Hurwitz Boundaries

This module develops two domain-agnostic pillars for linear-chain stability of distributed-delay
differential equations with Erlang memory kernels, building on
`PaperLib.Dynamics.DistributedDelay.ErlangChain` and
`PaperLib.Analysis.ODE.QuarticRouthHurwitz`:

1. **Cubic and quartic Routh–Hurwitz strict instability and Hopf boundaries (`Polynomial`)**:
   - `Polynomial.exists_re_pos_of_cubic_of_lt`, `Polynomial.exists_re_pos_of_quartic_of_lt`, and
     `Polynomial.quartic_hopf_boundary`.
2. **MacDonald's linear chain trick, Jacobian characteristic polynomial, and nonlinear local
   exponential stability (`ODE`)**:
   - `ODE.linearChainField`, `ODE.erlangChainState`,
     `ODE.erlangChainState_succ_eq_distributedMemory`, `ODE.hasDerivAt_erlangChainState_succ`, and
     `ODE.isSol_linearChainField_iff_ide`.
   - `ODE.linearChainJacobian`, `ODE.charpoly_linearChainJacobian`, and
     `ODE.aeval_charpoly_linearChainJacobian` (`(X - C α) * (X + C γ) ^ p - C β * C γ ^ p`, valid
     for all `p : ℕ` including `p = 0`), plus `ODE.hasFDerivAt_linearChainField_const`,
     `ODE.exists_ball_localExpDecay_linearChainField`, and
     `ODE.exists_quartic_linearChain_witnesses`.

## Main declarations

* `Polynomial.exists_re_pos_of_cubic_of_lt`, `Polynomial.exists_re_pos_of_quartic_of_lt`,
  `Polynomial.quartic_hopf_boundary`.
* `ODE.linearChainField`, `ODE.linearChainField_def`, `ODE.linearChainField_zero`,
  `ODE.linearChainField_succ`, `ODE.erlangChainState`, `ODE.erlangChainState_def`,
  `ODE.erlangChainState_zero`, `ODE.erlangChainState_succ`,
  `ODE.erlangChainState_succ_eq_distributedMemory`, `ODE.hasDerivAt_erlangChainState_succ`,
  `ODE.isSol_linearChainField_iff_ide`.
* `ODE.linearChainJacobian`, `ODE.linearChainJacobian_def`, `ODE.linearChainJacobian_zero`,
  `ODE.linearChainJacobian_succ`, `ODE.charpoly_linearChainJacobian`,
  `ODE.aeval_charpoly_linearChainJacobian`, `ODE.hasFDerivAt_linearChainField_const`,
  `ODE.exists_ball_localExpDecay_linearChainField`, `ODE.exists_quartic_linearChain_witnesses`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Cubic and Quartic Routh–Hurwitz Instability and Hopf Boundary -/

namespace Polynomial

section QuarticRouthHurwitz

private lemma exists_re_pos_of_quadratic_neg_left {p : ℝ} (hp : p < 0) (q : ℝ) :
    ∃ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ∧ 0 < z.re := by
  by_cases hdisc : p ^ 2 - 4 * q < 0
  · set y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
    have hy : y ^ 2 = q - p ^ 2 / 4 := by dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    refine ⟨⟨-p / 2, y⟩, Complex.ext ?_ ?_, by dsimp; linarith⟩
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]; linarith [hy]
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero]; ring
  · set d : ℝ := Real.sqrt (p ^ 2 - 4 * q)
    have hd : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt (not_lt.mp hdisc)
    have hx_pos : 0 < (-p + d) / 2 := by have := Real.sqrt_nonneg (p ^ 2 - 4 * q); linarith
    have hx_quad : ((-p + d) / 2) ^ 2 + p * ((-p + d) / 2) + q = 0 := by
      linear_combination (1 / 4 : ℝ) * hd
    exact ⟨(((-p + d) / 2 : ℝ) : ℂ), by exact_mod_cast hx_quad,
      by simpa only [Complex.ofReal_re] using hx_pos⟩

/-- **Cubic strict instability criterion**: if `0 < a₁`, `0 < a₃`, and `a₁ * a₂ < a₃`, then the
real monic cubic `z ^ 3 + a₁ * z ^ 2 + a₂ * z + a₃` admits a complex root `z` with `0 < z.re`. -/
theorem exists_re_pos_of_cubic_of_lt {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃)
    (hlt : a₁ * a₂ < a₃) :
    ∃ z : ℂ, z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 ∧ 0 < z.re := by
  obtain ⟨r, hr⟩ := exists_real_root_of_cubic a₁ a₂ a₃
  have hr_root : (r : ℂ) ^ 3 + (a₁ : ℂ) * (r : ℂ) ^ 2 + (a₂ : ℂ) * (r : ℂ) + (a₃ : ℂ) = 0 := by
    exact_mod_cast hr
  rcases le_or_gt 0 r with hr_nonneg | hr_neg
  · have hr0 : r ≠ 0 := by rintro rfl; linarith [hr]
    exact ⟨(r : ℂ), hr_root,
      by simpa only [Complex.ofReal_re] using lt_of_le_of_ne hr_nonneg hr0.symm⟩
  · set s : ℝ := -r; set p : ℝ := a₁ + r; set q : ℝ := a₂ + r * (a₁ + r)
    have ha₁_eq : a₁ = s + p := by dsimp [s, p]; ring
    have ha₂_eq : a₂ = q + s * p := by dsimp [s, p, q]; ring
    have ha₃_eq : a₃ = s * q := by dsimp [s, q]; linear_combination hr
    have hrouth_eq : a₁ * a₂ - a₃ = p * (s ^ 2 + a₂) := by rw [ha₁_eq, ha₂_eq, ha₃_eq]; ring
    have hp_neg : p < 0 := by
      by_contra hp_nonneg; push Not at hp_nonneg
      have hs_pos : 0 < s := neg_pos.mpr hr_neg
      have ha₃_le : s * q ≤ a₁ * q :=
        mul_le_mul_of_nonneg_right (by linarith [ha₁_eq]) (by nlinarith [ha₃_eq])
      have hq_pos : 0 < q := pos_of_mul_pos_right (lt_of_lt_of_le ha₃ (ha₃_eq ▸ ha₃_le)) ha₁.le
      have ha₂_pos : 0 < a₂ := by rw [ha₂_eq]; nlinarith
      linarith [hrouth_eq ▸ mul_nonneg hp_nonneg (show 0 ≤ s ^ 2 + a₂ by nlinarith)]
    have hfac (z : ℂ) : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) =
        (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
      simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using cubic_factor_of_root hr_root z
    obtain ⟨z, hz_quad, hz_re⟩ := exists_re_pos_of_quadratic_neg_left hp_neg q
    exact ⟨z, by rw [hfac z, hz_quad, mul_zero], hz_re⟩

/-- **Quartic strict instability criterion**: if `0 < a₄` and
`a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄ < 0`, then `z ^ 4 + a₁ * z ^ 3 + a₂ * z ^ 2 + a₃ * z + a₄`
admits a complex root `z` with `0 < z.re` (derived directly from
`Polynomial.forall_re_neg_of_quartic_iff_minimal`). -/
theorem exists_re_pos_of_quartic_of_lt {a₁ a₂ a₃ a₄ : ℝ} (ha₄ : 0 < a₄)
    (hlt : a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄ < 0) :
    ∃ z : ℂ,
      z ^ 4 + (a₁ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₃ : ℂ) * z + (a₄ : ℂ) = 0 ∧ 0 < z.re := by
  have hnot_all : ¬ ∀ z : ℂ,
      z ^ 4 + (a₁ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₃ : ℂ) * z + (a₄ : ℂ) = 0 → z.re < 0 := by
    rw [forall_re_neg_of_quartic_iff_minimal]; push Not; intro _ _ _; linarith
  push Not at hnot_all
  obtain ⟨z, hz, hre_ge⟩ := hnot_all
  refine ⟨z, hz, lt_of_le_of_ne hre_ge fun hre0 ↦ ?_⟩
  have hzeq : z = Complex.I * (z.im : ℂ) := Complex.ext (by simp [hre0.symm]) (by simp)
  rw [hzeq] at hz
  set ω : ℝ := z.im
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI2]; ring
  have hsplit : (Complex.I * (ω : ℂ)) ^ 4 + (a₁ : ℂ) * (Complex.I * (ω : ℂ)) ^ 3 +
      (a₂ : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 + (a₃ : ℂ) * (Complex.I * (ω : ℂ)) + (a₄ : ℂ) =
      ((ω ^ 4 - a₂ * ω ^ 2 + a₄ : ℝ) : ℂ) +
        Complex.I * ((ω * (a₃ - a₁ * ω ^ 2) : ℝ) : ℂ) := by
    have hp4 : (Complex.I * (ω : ℂ)) ^ 4 = Complex.I ^ 4 * (ω : ℂ) ^ 4 := by ring
    have hp3 : (Complex.I * (ω : ℂ)) ^ 3 = Complex.I ^ 3 * (ω : ℂ) ^ 3 := by ring
    have hp2 : (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
    rw [hp4, hp3, hp2, hI4, hI3, hI2]; push_cast; ring
  rw [hsplit, Complex.ext_iff] at hz
  obtain ⟨hre, him⟩ := hz
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, add_zero, zero_add,
    Complex.zero_re, Complex.zero_im] at hre him
  have hω_ne : ω ≠ 0 := fun hω0 ↦ by rw [hω0] at hre; linarith
  have hω2 : a₁ * ω ^ 2 = a₃ := by linarith [(mul_eq_zero.mp him).resolve_left hω_ne]
  have hdet0 : a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄ = 0 := by
    linear_combination (-a₁ ^ 2) * hre + (a₁ * ω ^ 2 + a₃ - a₁ * a₂) * hω2
  linarith

/-- **Quartic Hopf boundary theorem**: if `0 < a₁`, `0 < a₃`, `0 < a₄`, and
`a₃ * (a₁ * a₂ - a₃) = a₁ ^ 2 * a₄`, then with `ω₀ = Real.sqrt (a₃ / a₁)` we have `0 < ω₀`,
the quartic factors identically as `(z ^ 2 + ω₀ ^ 2) * (z ^ 2 + a₁ * z + a₁ * a₄ / a₃)` whose
complementary roots satisfy `z.re < 0`, `± Complex.I * ω₀` are simple roots, and
`Complex.I * m * ω₀` is not a root for any integer `m : ℤ` with `m ≠ 1` and `m ≠ -1`. -/
theorem quartic_hopf_boundary {a₁ a₂ a₃ a₄ : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hhopf : a₃ * (a₁ * a₂ - a₃) = a₁ ^ 2 * a₄) :
    let ω₀ : ℝ := Real.sqrt (a₃ / a₁)
    0 < ω₀ ∧
    (∀ z : ℂ, z ^ 4 + (a₁ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₃ : ℂ) * z + (a₄ : ℂ) =
      (z ^ 2 + (ω₀ : ℂ) ^ 2) * (z ^ 2 + (a₁ : ℂ) * z + ((a₁ * a₄ / a₃ : ℝ) : ℂ))) ∧
    ((Complex.I * (ω₀ : ℂ)) ^ 4 + (a₁ : ℂ) * (Complex.I * (ω₀ : ℂ)) ^ 3 +
        (a₂ : ℂ) * (Complex.I * (ω₀ : ℂ)) ^ 2 + (a₃ : ℂ) * (Complex.I * (ω₀ : ℂ)) + (a₄ : ℂ) = 0 ∧
      4 * (Complex.I * (ω₀ : ℂ)) ^ 3 + 3 * (a₁ : ℂ) * (Complex.I * (ω₀ : ℂ)) ^ 2 +
        2 * (a₂ : ℂ) * (Complex.I * (ω₀ : ℂ)) + (a₃ : ℂ) ≠ 0) ∧
    ((-Complex.I * (ω₀ : ℂ)) ^ 4 + (a₁ : ℂ) * (-Complex.I * (ω₀ : ℂ)) ^ 3 +
        (a₂ : ℂ) * (-Complex.I * (ω₀ : ℂ)) ^ 2 + (a₃ : ℂ) * (-Complex.I * (ω₀ : ℂ)) + (a₄ : ℂ) = 0 ∧
      4 * (-Complex.I * (ω₀ : ℂ)) ^ 3 + 3 * (a₁ : ℂ) * (-Complex.I * (ω₀ : ℂ)) ^ 2 +
        2 * (a₂ : ℂ) * (-Complex.I * (ω₀ : ℂ)) + (a₃ : ℂ) ≠ 0) ∧
    (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + ((a₁ * a₄ / a₃ : ℝ) : ℂ) = 0 → z.re < 0) ∧
    (∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 4 +
        (a₁ : ℂ) * (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 3 +
        (a₂ : ℂ) * (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 2 +
        (a₃ : ℂ) * (Complex.I * (m : ℂ) * (ω₀ : ℂ)) + (a₄ : ℂ) ≠ 0) := by
  intro ω₀
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr (div_pos ha₃ ha₁)
  have hω₀_sq : ω₀ ^ 2 = a₃ / a₁ := Real.sq_sqrt (div_pos ha₃ ha₁).le
  set p : ℝ := a₃ / a₁; set q : ℝ := a₁ * a₄ / a₃
  have ha₂_eq : a₂ = p + q := by dsimp [p, q]; field_simp [ha₁.ne', ha₃.ne']; linarith [hhopf]
  have ha₃_eq : a₃ = p * a₁ := (div_mul_cancel₀ a₃ ha₁.ne').symm
  have ha₄_eq : a₄ = p * q := by dsimp [p, q]; field_simp [ha₁.ne', ha₃.ne']
  have hωC : (ω₀ : ℂ) ^ 2 = (p : ℂ) := by exact_mod_cast hω₀_sq
  have hfac_real (z : ℂ) :
      z ^ 4 + (a₁ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₃ : ℂ) * z + (a₄ : ℂ) =
        (z ^ 2 + (ω₀ : ℂ) ^ 2) * (z ^ 2 + (a₁ : ℂ) * z + (q : ℂ)) := by
    rw [hωC, ha₂_eq, ha₃_eq, ha₄_eq]; push_cast; ring
  have hderiv_id (z : ℂ) :
      4 * z ^ 3 + 3 * (a₁ : ℂ) * z ^ 2 + 2 * (a₂ : ℂ) * z + (a₃ : ℂ) =
        2 * z * (z ^ 2 + (a₁ : ℂ) * z + (q : ℂ)) + (z ^ 2 + (ω₀ : ℂ) ^ 2) * (2 * z + (a₁ : ℂ)) := by
    rw [hωC, ha₂_eq, ha₃_eq]; push_cast; ring
  have hstab : ∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (q : ℂ) = 0 → z.re < 0 :=
    (ODE.forall_re_neg_of_quadratic_iff a₁ q).mpr ⟨ha₁, by dsimp [q]; positivity⟩
  have h_no_imag_quad (y : ℝ) :
      (Complex.I * (y : ℂ)) ^ 2 + (a₁ : ℂ) * (Complex.I * (y : ℂ)) + (q : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := hstab _ h0; simp at hre
  have hI_sq : (Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by rw [mul_pow, Complex.I_sq]; ring
  have hmI_sq : (-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by
    rw [mul_pow, neg_sq, Complex.I_sq]; ring
  refine ⟨hω₀_pos, hfac_real, ⟨by rw [hfac_real, hI_sq, zero_mul], ?_⟩,
    ⟨by rw [hfac_real, hmI_sq, zero_mul], ?_⟩, hstab, ?_⟩
  · rw [hderiv_id, hI_sq, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hω₀_pos.ne'))) (h_no_imag_quad ω₀)
  · rw [hderiv_id, hmI_sq, zero_mul, add_zero]
    have hneg_eq : -Complex.I * (ω₀ : ℂ) = Complex.I * ((-ω₀ : ℝ) : ℂ) := by push_cast; ring
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (hneg_eq ▸ h_no_imag_quad (-ω₀))
    rw [hneg_eq]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hω₀_pos.ne'))
  · intro m hm1 hmn1
    have hrewrite : Complex.I * (m : ℂ) * (ω₀ : ℂ) = Complex.I * (((m : ℝ) * ω₀ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hfac_real]
    refine mul_ne_zero ?_ (hrewrite ▸ h_no_imag_quad ((m : ℝ) * ω₀))
    have hsq_m : (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 =
        (((1 - (m : ℝ) ^ 2) * ω₀ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have : (Complex.I * (m : ℂ) * (ω₀ : ℂ)) ^ 2 = Complex.I ^ 2 * (m : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 := by
        ring
      rw [this, Complex.I_sq]; ring
    rw [hsq_m, Complex.ofReal_ne_zero]
    refine mul_ne_zero (fun hsub ↦ ?_) (pow_ne_zero 2 hω₀_pos.ne')
    have hm_int : m ^ 2 = 1 := by exact_mod_cast (show (m : ℝ) ^ 2 = 1 by linarith)
    exact (sq_eq_one_iff.mp hm_int).elim hm1 hmn1

end QuarticRouthHurwitz

end Polynomial

/-! ### 2. MacDonald's Linear Chain Trick and Nonlinear Local Exponential Stability -/

namespace ODE

section LinearChainDefs

/-- **MacDonald's linear chain vector field**: sends `x : Fin (p + 1) → ℝ` to
`Φ (x 0) (x (Fin.last p))` at `0` and `γ * (x i.castSucc - x i.succ)` at `i.succ` (`i : Fin p`). -/
def linearChainField (p : ℕ) (γ : ℝ) (Φ : ℝ → ℝ → ℝ) (x : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  Fin.cases (Φ (x 0) (x (Fin.last p))) (fun i ↦ γ * (x i.castSucc - x i.succ))

/-- Definitional expansion of `ODE.linearChainField`. -/
theorem linearChainField_def (p : ℕ) (γ : ℝ) (Φ : ℝ → ℝ → ℝ) (x : Fin (p + 1) → ℝ) :
    linearChainField p γ Φ x =
      Fin.cases (Φ (x 0) (x (Fin.last p))) (fun i ↦ γ * (x i.castSucc - x i.succ)) := rfl

@[simp, grind =]
theorem linearChainField_zero (p : ℕ) (γ : ℝ) (Φ : ℝ → ℝ → ℝ) (x : Fin (p + 1) → ℝ) :
    linearChainField p γ Φ x 0 = Φ (x 0) (x (Fin.last p)) := rfl

@[simp, grind =]
theorem linearChainField_succ (p : ℕ) (γ : ℝ) (Φ : ℝ → ℝ → ℝ) (x : Fin (p + 1) → ℝ) (i : Fin p) :
    linearChainField p γ Φ x i.succ = γ * (x i.castSucc - x i.succ) := rfl

/-- **Erlang memory chain state map**: lifts `n : ℝ → ℝ` at `t : ℝ` to `x_0(t) = n(t)` and
`x_{i+1}(t) = (γ^{i+1} / i!) * ∫_{s ∈ [0, ∞)} n(t - s) s^i exp(-γ s) ds` for `i : Fin p`. -/
noncomputable def erlangChainState (p : ℕ) (γ : ℝ) (n : ℝ → ℝ) (t : ℝ) : Fin (p + 1) → ℝ :=
  Fin.cases (n t) fun i ↦ γ ^ (i.val + 1) / (i.val.factorial : ℝ) *
    ∫ s in Set.Ici (0 : ℝ), n (t - s) * s ^ i.val * Real.exp (-γ * s)

/-- Definitional expansion of `ODE.erlangChainState`. -/
theorem erlangChainState_def (p : ℕ) (γ : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    erlangChainState p γ n t = Fin.cases (n t) fun i ↦ γ ^ (i.val + 1) / (i.val.factorial : ℝ) *
      ∫ s in Set.Ici (0 : ℝ), n (t - s) * s ^ i.val * Real.exp (-γ * s) := rfl

@[simp, grind =]
theorem erlangChainState_zero (p : ℕ) (γ : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    erlangChainState p γ n t 0 = n t := rfl

@[simp, grind =]
theorem erlangChainState_succ (p : ℕ) (γ : ℝ) (n : ℝ → ℝ) (t : ℝ) (i : Fin p) :
    erlangChainState p γ n t i.succ = γ ^ (i.val + 1) / (i.val.factorial : ℝ) *
      ∫ s in Set.Ici (0 : ℝ), n (t - s) * s ^ i.val * Real.exp (-γ * s) := rfl

/-- Bridge between `ODE.erlangChainState` and `Dynamics.distributedMemory` against
`Dynamics.erlangKernel` from `PaperLib.Dynamics.DistributedDelay.ErlangChain`. -/
theorem erlangChainState_succ_eq_distributedMemory {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : γ ≠ 0)
    (n : ℝ → ℝ) (t : ℝ) (i : Fin p) :
    erlangChainState p γ n t i.succ =
      Dynamics.distributedMemory (Dynamics.erlangKernel p ((p : ℝ) / γ) (i.val + 1)) n t := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (i.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [erlangChainState_succ, Dynamics.distributedMemory_real_eq, integral_Ici_eq_integral_Ioi,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [Dynamics.erlangKernel_of_nonneg hs.le,
    show -(p : ℝ) * s / ((p : ℝ) / γ) = -γ * s by field_simp [hp_ne, hγ], div_pow]
  simp only [Nat.add_sub_cancel]; field_simp [hp_ne, hγ, hfac_ne]

end LinearChainDefs

section ErlangMemoryDifferentiation

private lemma isBoundedOnPast_of_bdd {n : ℝ → ℝ} (hn_bdd : ∃ M, ∀ s, |n s| ≤ M) :
    Dynamics.IsBoundedOnPast n := by
  obtain ⟨M, hM⟩ := hn_bdd
  exact fun _ ↦ ⟨max M 0, le_max_right _ _, fun s _ ↦ (hM s).trans (le_max_left _ _)⟩

/-- **Memory-state differentiation along the Erlang chain**: for `0 < γ`, if `n : ℝ → ℝ` is
continuous and bounded on `ℝ`, then for every stage `i : Fin p` and every `t : ℝ`,
`τ ↦ erlangChainState p γ n τ i.succ` is differentiable at `t` with derivative
`γ * (erlangChainState p γ n t i.castSucc - erlangChainState p γ n t i.succ)`. -/
theorem hasDerivAt_erlangChainState_succ {p : ℕ} {γ : ℝ} (hγ : 0 < γ) {n : ℝ → ℝ}
    (hn_cont : Continuous n) (hn_bdd : ∃ M, ∀ s, |n s| ≤ M) (i : Fin p) (t : ℝ) :
    HasDerivAt (fun τ ↦ erlangChainState p γ n τ i.succ)
      (γ * (erlangChainState p γ n t i.castSucc - erlangChainState p γ n t i.succ)) t := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hT : 0 < (p : ℝ) / γ := div_pos hp_pos hγ
  have hinv : (((p : ℝ) / γ) / (p : ℝ))⁻¹ = γ := by field_simp [hp_pos.ne', hγ.ne']
  have hfun : (fun τ ↦ erlangChainState p γ n τ i.succ) =
      Dynamics.distributedMemory (Dynamics.erlangKernel p ((p : ℝ) / γ) (i.val + 1)) n :=
    funext fun τ ↦ erlangChainState_succ_eq_distributedMemory hp hγ.ne' n τ i
  rw [hfun, erlangChainState_succ_eq_distributedMemory hp hγ.ne' n t i]
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
    rw [show (⟨0, hm⟩ : Fin p).castSucc = 0 from Fin.ext rfl, erlangChainState_zero]
    simpa only [smul_eq_mul, hinv] using
      Dynamics.hasDerivAt_distributedMemory_erlangKernel_one hp hT hn_cont
        (isBoundedOnPast_of_bdd hn_bdd) t
  | succ k =>
    let iprev : Fin p := ⟨k, Nat.lt_of_succ_lt hm⟩
    have hcast : (⟨k + 1, hm⟩ : Fin p).castSucc = iprev.succ := Fin.ext rfl
    rw [hcast, erlangChainState_succ_eq_distributedMemory hp hγ.ne' n t iprev]
    simpa only [smul_eq_mul, hinv] using
      Dynamics.hasDerivAt_distributedMemory_erlangKernel_succ hp (by omega : 1 ≤ k + 1) hT hn_cont
        (isBoundedOnPast_of_bdd hn_bdd) t

/-- **Equivalence between the Erlang integro-differential equation and MacDonald's linear chain**:
for `1 ≤ p`, `0 < γ`, and bounded continuous `n : ℝ → ℝ`, `n` satisfies the distributed-delay IDE
`n'(t) = Φ(n(t), (γ^p / (p - 1)!) ∫_{[0, ∞)} n(t - s) s^{p-1} exp(-γ s) ds)` for all `t : ℝ`
if and only if `erlangChainState p γ n` satisfies the `(p + 1)`-dimensional ODE system
`x_i'(t) = linearChainField p γ Φ (x(t))_i` for all `t : ℝ` and `i : Fin (p + 1)`. -/
theorem isSol_linearChainField_iff_ide {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ)
    (Φ : ℝ → ℝ → ℝ) {n : ℝ → ℝ} (hn_cont : Continuous n) (hn_bdd : ∃ M, ∀ s, |n s| ≤ M) :
    (∀ t : ℝ, HasDerivAt n
      (Φ (n t) (γ ^ p / ((p - 1).factorial : ℝ) *
        ∫ s in Set.Ici (0 : ℝ), n (t - s) * s ^ (p - 1) * Real.exp (-γ * s))) t) ↔
      (∀ (t : ℝ) (i : Fin (p + 1)),
        HasDerivAt (fun τ ↦ erlangChainState p γ n τ i)
          (linearChainField p γ Φ (erlangChainState p γ n t) i) t) := by
  have hlast_eq (t : ℝ) : erlangChainState p γ n t (Fin.last p) =
      γ ^ p / ((p - 1).factorial : ℝ) *
        ∫ s in Set.Ici (0 : ℝ), n (t - s) * s ^ (p - 1) * Real.exp (-γ * s) := by
    let j : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    have hj_succ : j.succ = Fin.last p := by ext; dsimp [j]; omega
    rw [← hj_succ, erlangChainState_succ]; dsimp [j]; rw [Nat.sub_add_cancel hp]
  constructor
  · intro hn t i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [erlangChainState_zero, linearChainField_zero, hlast_eq t] using hn t
    · have hd := hasDerivAt_erlangChainState_succ (p := p) hγ hn_cont hn_bdd j t
      simpa only [linearChainField_succ] using hd
  · intro hx t
    simpa only [erlangChainState_zero, linearChainField_zero, hlast_eq t] using hx t 0

end ErlangMemoryDifferentiation

section LinearChainJacobianAndStability

/-- **Jacobian matrix of MacDonald's linear chain**: for any `p : ℕ` (including `p = 0`), row `0`
has `(if j = 0 then α else 0) + (if j = Fin.last p then β else 0)`, and row `i.succ` (`i : Fin p`)
has `(if j = i.castSucc then γ else 0) + (if j = i.succ then -γ else 0)`. -/
def linearChainJacobian (p : ℕ) (γ α β : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of <| Fin.cases
    (fun j ↦ (if j = 0 then α else 0) + (if j = Fin.last p then β else 0))
    (fun i j ↦ (if j = i.castSucc then γ else 0) + (if j = i.succ then -γ else 0))

/-- Definitional expansion of `ODE.linearChainJacobian`. -/
theorem linearChainJacobian_def (p : ℕ) (γ α β : ℝ) :
    linearChainJacobian p γ α β = Matrix.of (Fin.cases
      (fun j ↦ (if j = 0 then α else 0) + (if j = Fin.last p then β else 0))
      (fun i j ↦ (if j = i.castSucc then γ else 0) + (if j = i.succ then -γ else 0))) := rfl

@[simp, grind =]
theorem linearChainJacobian_zero (p : ℕ) (γ α β : ℝ) (j : Fin (p + 1)) :
    linearChainJacobian p γ α β 0 j =
      (if j = 0 then α else 0) + (if j = Fin.last p then β else 0) := rfl

@[simp, grind =]
theorem linearChainJacobian_succ (p : ℕ) (γ α β : ℝ) (i : Fin p) (j : Fin (p + 1)) :
    linearChainJacobian p γ α β i.succ j =
      (if j = i.castSucc then γ else 0) + (if j = i.succ then -γ else 0) := rfl

private lemma det_lower_diag_subdiagonal {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (d s : R), (Matrix.of fun i j : Fin m ↦
      if i = j then d else if i.val = j.val + 1 then s else 0).det = d ^ m
  | 0, _, _ => by simp
  | m + 1, d, s => by
    let M := Matrix.of fun i j : Fin (m + 1) ↦
      if i = j then d else if i.val = j.val + 1 then s else 0
    change M.det = d ^ (m + 1); rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin m,
        (-1 : R) ^ (j.succ : ℕ) * M 0 j.succ * (M.submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [M, (Fin.succ_ne_zero j).symm]
    have hsub : M.submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.of fun i j : Fin m ↦ if i = j then d else if i.val = j.val + 1 then s else 0 := by
      ext i j; simp [M, Fin.succ_inj]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, show M 0 0 = d by simp [M], hsub,
      det_lower_diag_subdiagonal m d s, pow_succ']

private lemma det_upper_subdiagonal {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (d s : R), (Matrix.of fun i j : Fin m ↦
      if i = j then s else if j.val = i.val + 1 then d else 0).det = s ^ m
  | 0, _, _ => by simp
  | m + 1, d, s => by
    let N := Matrix.of fun i j : Fin (m + 1) ↦
      if i = j then s else if j.val = i.val + 1 then d else 0
    change N.det = s ^ (m + 1); rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin m,
        (-1 : R) ^ (i.succ : ℕ) * N i.succ 0 * (N.submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [N, Fin.succ_ne_zero i]
    have hsub : N.submatrix (Fin.succAbove 0) Fin.succ =
        Matrix.of fun i j : Fin m ↦ if i = j then s else if j.val = i.val + 1 then d else 0 := by
      ext i j; simp [N, Fin.succ_inj]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, show N 0 0 = s by simp [N], hsub,
      det_upper_subdiagonal m d s, pow_succ']

/-- **Exact characteristic polynomial of MacDonald's linear chain Jacobian**: in `ℝ[X]`, for every
`p : ℕ` (including `p = 0`),
`(linearChainJacobian p γ α β).charpoly = (X - C α) * (X + C γ) ^ p - C β * C γ ^ p`. -/
theorem charpoly_linearChainJacobian (p : ℕ) (γ α β : ℝ) :
    (linearChainJacobian p γ α β).charpoly = (X - C α) * (X + C γ) ^ p - C β * C γ ^ p := by
  rcases p with _ | k
  · rw [Matrix.charpoly, Matrix.det_fin_one]
    simp only [Matrix.charmatrix_apply_eq, linearChainJacobian_zero, Fin.last_zero, ↓reduceIte,
      pow_zero, mul_one, map_add]; ring
  · let M := (linearChainJacobian (k + 1) γ α β).charmatrix
    change M.det = (X - C α) * (X + C γ) ^ (k + 1) - C β * C γ ^ (k + 1)
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hM00 : M 0 0 = X - C α := by
      have hne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h ↦
        Nat.succ_ne_zero k (by simpa [Fin.ext_iff] using h.symm)
      simp only [M, Matrix.charmatrix_apply_eq, linearChainJacobian_zero, ↓reduceIte, hne, add_zero]
    have hsub0 : M.submatrix Fin.succ (Fin.succAbove 0) = Matrix.of fun i j : Fin (k + 1) ↦
        if i = j then X + C γ else if i.val = j.val + 1 then -C γ else 0 := by
      ext i j : 2; simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hne : i.succ ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
        simp only [↓reduceIte, Matrix.charmatrix_apply_eq, linearChainJacobian_succ, hne, zero_add,
          map_neg, sub_neg_eq_add]
      · have hij_succ : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
        rw [ite_eq_right hij, Matrix.charmatrix_apply_ne _ _ _ hij_succ, linearChainJacobian_succ]
        by_cases hval : i.val = j.val + 1
        · rw [ite_eq_left hval, ite_eq_left (by ext; simp [hval] : j.succ = i.castSucc),
            ite_eq_right hij_succ.symm, add_zero]
        · rw [ite_eq_right hval, ite_eq_right (fun h ↦ hval (by simpa [Fin.ext_iff] using h.symm)),
            ite_eq_right hij_succ.symm, add_zero, map_zero, neg_zero]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    have hrest_sum : (∑ j : Fin (k + 1),
        (-1 : ℝ[X]) ^ (j.succ : ℕ) * M 0 j.succ * (M.submatrix Fin.succ j.succ.succAbove).det) =
        (-1 : ℝ[X]) ^ ((Fin.last k).succ : ℕ) * M 0 (Fin.last k).succ *
          (M.submatrix Fin.succ (Fin.last k).succ.succAbove).det := by
      refine Finset.sum_eq_single (Fin.last k) (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hj_ne_last : j.succ ≠ Fin.last (k + 1) := fun h ↦
        hj (Fin.succ_inj.mp (h.trans hlast.symm))
      have hM0j : M 0 j.succ = 0 := by
        dsimp only [M]
        rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm, linearChainJacobian_zero]
        simp [Fin.succ_ne_zero j, hj_ne_last]
      rw [hM0j, mul_zero, zero_mul]
    have hM0_last : M 0 (Fin.last k).succ = -C β := by
      dsimp only [M]
      rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm, linearChainJacobian_zero,
        hlast]
      simp [show Fin.last (k + 1) ≠ 0 by intro h; simp [Fin.ext_iff] at h]
    have hsub_last : M.submatrix Fin.succ (Fin.last k).succ.succAbove =
        Matrix.of fun i j : Fin (k + 1) ↦
          if i = j then -C γ else if j.val = i.val + 1 then X + C γ else 0 := by
      ext i j : 2; rw [hlast]
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
        rw [ite_eq_left rfl, Matrix.charmatrix_apply_ne _ _ _ hne.symm, linearChainJacobian_succ]
        simp [hne]
      · rw [ite_eq_right hij]
        by_cases hval : j.val = i.val + 1
        · have hne_si : i.succ ≠ i.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
          rw [ite_eq_left hval, (by ext; simp [hval] : j.castSucc = i.succ),
            Matrix.charmatrix_apply_eq, linearChainJacobian_succ]
          simp [hne_si, sub_neg_eq_add]
        · have hne_idx : i.succ ≠ j.castSucc := fun h ↦
            hval (by have := congrArg Fin.val h; simp at this; omega)
          rw [ite_eq_right hval, Matrix.charmatrix_apply_ne _ _ _ hne_idx, linearChainJacobian_succ]
          simp [Ne.symm hij, hne_idx.symm]
    rw [Fin.val_zero, pow_zero, one_mul, hM00, hsub0, det_lower_diag_subdiagonal,
      hrest_sum, hM0_last, hsub_last, det_upper_subdiagonal,
      show ((Fin.last k).succ : ℕ) = k + 1 by simp]
    have hneg_pow : (-C γ : ℝ[X]) ^ (k + 1) = (-1 : ℝ[X]) ^ (k + 1) * C γ ^ (k + 1) := by
      rw [← mul_pow, neg_one_mul]
    have hsq : (-1 : ℝ[X]) ^ (k + 1) * (-1 : ℝ[X]) ^ (k + 1) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    linear_combination (-C β * (-1 : ℝ[X]) ^ (k + 1)) * hneg_pow + (-C β * C γ ^ (k + 1)) * hsq

/-- **Complex characteristic equation of MacDonald's linear chain Jacobian**: for all `z : ℂ`,
`aeval z (linearChainJacobian p γ α β).charpoly = (z - α) * (z + γ) ^ p - β * γ ^ p`. -/
theorem aeval_charpoly_linearChainJacobian (p : ℕ) (γ α β : ℝ) (z : ℂ) :
    aeval z (linearChainJacobian p γ α β).charpoly =
      (z - (α : ℂ)) * (z + (γ : ℂ)) ^ p - (β : ℂ) * (γ : ℂ) ^ p := by
  rw [charpoly_linearChainJacobian]
  simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C]; rfl

/-- **Fréchet derivative of MacDonald's linear chain vector field at a spatially uniform state**:
if `(u, w) ↦ Φ u w` has Fréchet derivative `L : ℝ × ℝ →L[ℝ] ℝ` at `(uStar, uStar)`, then with
`α = L (1, 0)` and `β = L (0, 1)`, `linearChainField p γ Φ` has Fréchet derivative
`LinearMap.toContinuousLinearMap (linearChainJacobian p γ α β).mulVecLin` at `fun _ ↦ uStar`. -/
theorem hasFDerivAt_linearChainField_const (p : ℕ) (γ : ℝ) {Φ : ℝ → ℝ → ℝ} {uStar : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hΦ : HasFDerivAt (fun q : ℝ × ℝ ↦ Φ q.1 q.2) L (uStar, uStar)) :
    HasFDerivAt (linearChainField p γ Φ)
      (LinearMap.toContinuousLinearMap
        (linearChainJacobian p γ (L (1, 0)) (L (0, 1))).mulVecLin)
      (fun _ : Fin (p + 1) ↦ uStar) := by
  set J : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := linearChainJacobian p γ (L (1, 0)) (L (0, 1))
  let A : (Fin (p + 1) → ℝ) →L[ℝ] (Fin (p + 1) → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  have hA_pi : A = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp A := by
    ext h i; rfl
  change HasFDerivAt (fun x i ↦ linearChainField p γ Φ x i) A (fun _ ↦ uStar)
  rw [hA_pi, hasFDerivAt_pi]; intro i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · let proj : (Fin (p + 1) → ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj (Fin.last p))
    have hx0 : proj (fun _ ↦ uStar) = (uStar, uStar) := rfl
    have hcomp : HasFDerivAt (fun x : Fin (p + 1) → ℝ ↦ Φ (x 0) (x (Fin.last p)))
        (L.comp proj) (fun _ ↦ uStar) := (hx0 ▸ hΦ).comp _ proj.hasFDerivAt
    have hclm_eq : (ContinuousLinearMap.proj (0 : Fin (p + 1))).comp A = L.comp proj := by
      ext h
      simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        J, linearChainJacobian_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, proj, ContinuousLinearMap.prod_apply]
      have hpair : (h 0, h (Fin.last p)) = h 0 • ((1 : ℝ), (0 : ℝ)) + h (Fin.last p) • (0, 1) := by
        ext <;> simp
      rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    simpa only [linearChainField_zero, hclm_eq] using hcomp
  · let p1 : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k.castSucc
    let p2 : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k.succ
    let lin_k : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := γ • (p1 - p2)
    have hcomp : HasFDerivAt (fun x : Fin (p + 1) → ℝ ↦ γ * (x k.castSucc - x k.succ))
        lin_k (fun _ ↦ uStar) := by
      have hfun : (fun x : Fin (p + 1) → ℝ ↦ γ * (x k.castSucc - x k.succ)) = lin_k := rfl
      rw [hfun]; exact lin_k.hasFDerivAt
    have hclm_eq : (ContinuousLinearMap.proj k.succ).comp A = lin_k := by
      ext h
      simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        J, linearChainJacobian_succ, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, lin_k, p1, p2, smul_apply, sub_apply,
        smul_eq_mul]; ring
    simpa only [linearChainField_succ, hclm_eq] using hcomp

/-- **Nonlinear local exponential stability for MacDonald's linear chain**: suppose
`Φ uStar uStar = 0`, `(u, w) ↦ Φ u w` has Fréchet derivative `L : ℝ × ℝ →L[ℝ] ℝ` at
`(uStar, uStar)`, and every complex root `z : ℂ` of
`(z - L (1, 0)) * (z + γ) ^ p - L (0, 1) * γ ^ p = 0` satisfies `z.re < 0`. Then for every `r > 0`,
there exist `δ ∈ (0, r)`, `K ≥ 1`, and `μ > 0` such that every continuous trajectory
`x : ℝ → Fin (p + 1) → ℝ` on `[0, ∞)` solving
`HasDerivWithinAt x (linearChainField p γ Φ (x t)) (Set.Ici 0) t` with `‖x 0 - fun _ ↦ uStar‖ < δ`
satisfies `‖x t - fun _ ↦ uStar‖ < r` and
`‖x t - fun _ ↦ uStar‖ ≤ K * exp (-μ * t) * ‖x 0 - fun _ ↦ uStar‖` for all `t ≥ 0`. -/
theorem exists_ball_localExpDecay_linearChainField {p : ℕ} {γ uStar r : ℝ}
    {Φ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hr : 0 < r) (hΦ0 : Φ uStar uStar = 0)
    (hΦ : HasFDerivAt (fun q : ℝ × ℝ ↦ Φ q.1 q.2) L (uStar, uStar))
    (hroots : ∀ z : ℂ,
      (z - (L (1, 0) : ℂ)) * (z + (γ : ℂ)) ^ p - (L (0, 1) : ℂ) * (γ : ℂ) ^ p = 0 → z.re < 0) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ x : ℝ → Fin (p + 1) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (linearChainField p γ Φ (x t)) (Set.Ici 0) t) →
        ‖x 0 - fun _ ↦ uStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - fun _ ↦ uStar‖ < r ∧
          ‖x t - fun _ ↦ uStar‖ ≤ K * Real.exp (-μ * t) * ‖x 0 - fun _ ↦ uStar‖ := by
  have heq0 : linearChainField p γ Φ (fun _ ↦ uStar) = 0 := by
    ext i; exact Fin.cases (by simp [hΦ0]) (fun _ ↦ by simp) i
  have hJ_hurwitz : (linearChainJacobian p γ (L (1, 0)) (L (0, 1))).IsHurwitzStable :=
    Matrix.isHurwitzStable_iff.mpr fun z hz ↦
      hroots z ((aeval_charpoly_linearChainJacobian p γ (L (1, 0)) (L (0, 1)) z) ▸ hz)
  exact exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr heq0
    (hasFDerivAt_linearChainField_const p γ hΦ) hJ_hurwitz

end LinearChainJacobianAndStability

/-! ### 3. Concrete Nontrivial Quartic Chain Witnesses and Sharpness Counterexamples -/

section QuarticChainWitnesses

/-- **Concrete nontrivial witnesses and sharpness counterexamples for the quartic Routh–Hurwitz
criterion and `p = 3` MacDonald linear chain**:
1. **Hurwitz-stable witness (`p = 3`, `γ = 1`, `α = -1`, `β = -1`)** and nonlinear local exponential
   decay for the delayed logistic chain `Φ u w = (2 - u - w) * u / 2` around `uStar = 1`.
2. **Exact quartic Hopf boundary witness (`p = 3`, `γ = 1`, `α = -1`, `β = -4`)** with simple purely
   imaginary roots `± i` (`a₃ * (a₁ * a₂ - a₃) = a₁ ^ 2 * a₄ = 80`) and `¬ IsHurwitzStable`.
3. **Strict quartic Hopf instability witness (`p = 3`, `γ = 1`, `α = -1`, `β = -10`)** possessing a
   complex eigenvalue with `0 < z.re`. -/
theorem exists_quartic_linearChain_witnesses :
    ((linearChainJacobian 3 1 (-1) (-1)).IsHurwitzStable ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
        ∀ x : ℝ → Fin 4 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
            (linearChainField 3 1 (fun u w ↦ (2 - u - w) * u / 2) (x t)) (Set.Ici 0) t) →
          ‖x 0 - fun _ ↦ (1 : ℝ)‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - fun _ ↦ (1 : ℝ)‖ < 1 / 2 ∧
            ‖x t - fun _ ↦ (1 : ℝ)‖ ≤ K * Real.exp (-μ * t) * ‖x 0 - fun _ ↦ (1 : ℝ)‖) ∧
    (¬ (linearChainJacobian 3 1 (-1) (-4)).IsHurwitzStable ∧
      aeval Complex.I (linearChainJacobian 3 1 (-1) (-4)).charpoly = 0 ∧
      aeval (-Complex.I) (linearChainJacobian 3 1 (-1) (-4)).charpoly = 0) ∧
    (¬ (linearChainJacobian 3 1 (-1) (-10)).IsHurwitzStable ∧
      ∃ z : ℂ, aeval z (linearChainJacobian 3 1 (-1) (-10)).charpoly = 0 ∧ 0 < z.re) := by
  have hchar_expand (β : ℝ) : (linearChainJacobian 3 1 (-1) β).charpoly =
      X ^ 4 + C 4 * X ^ 3 + C 6 * X ^ 2 + C 4 * X + C (1 - β) := by
    rw [charpoly_linearChainJacobian]; simp only [map_neg, map_one, map_sub, C_ofNat]; ring
  have hstab1 : (linearChainJacobian 3 1 (-1) (-1)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_of_charpoly (hchar_expand (-1))]; norm_num
  have hhopf4_not : ¬ (linearChainJacobian 3 1 (-1) (-4)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_of_charpoly (hchar_expand (-4))]; norm_num
  have hinstab10_not : ¬ (linearChainJacobian 3 1 (-1) (-10)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_four_iff_of_charpoly (hchar_expand (-10))]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI2]; ring
  refine ⟨⟨hstab1, ?_⟩, ⟨hhopf4_not, ?_, ?_⟩, ⟨hinstab10_not, ?_⟩⟩
  · let L : ℝ × ℝ →L[ℝ] ℝ :=
      -(1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hΦ_fderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 - q.1 - q.2) * q.1 / 2) L (1, 1) := by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 - q.1 - q.2)
          (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) :=
        (((hasFDerivAt_const (2 : ℝ) ((1 : ℝ), (1 : ℝ))).fun_sub
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_sub
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 1) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hmul := (hf1.fun_mul hf2).const_mul (1 / 2 : ℝ)
      rw [show (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((2 - q.1 - q.2) * q.1)) =
        (fun q : ℝ × ℝ ↦ (2 - q.1 - q.2) * q.1 / 2) by ext q; ring] at hmul
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_)
      simp only [L, smul_apply, add_apply, sub_apply, zero_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    have hroots_log : ∀ z : ℂ,
        (z - (L (1, 0) : ℂ)) * (z + (1 : ℂ)) ^ 3 - (L (0, 1) : ℂ) * (1 : ℂ) ^ 3 = 0 →
          z.re < 0 := fun z hz ↦ by
      rw [show L (1, 0) = -1 / 2 by simp [L]; ring,
        show L (0, 1) = -1 / 2 by simp [L]; ring] at hz
      have hpoly : z ^ 4 + ((7 / 2 : ℝ) : ℂ) * z ^ 3 + ((9 / 2 : ℝ) : ℂ) * z ^ 2 +
          ((5 / 2 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) = 0 := by push_cast at hz ⊢; linear_combination hz
      exact (Polynomial.forall_re_neg_of_quartic_iff_minimal (7 / 2) (9 / 2) (5 / 2) 1).mpr
        (by norm_num) z hpoly
    exact exists_ball_localExpDecay_linearChainField (r := 1 / 2) (by norm_num) (by norm_num)
      hΦ_fderiv hroots_log
  · rw [aeval_charpoly_linearChainJacobian]; push_cast; linear_combination hI4 + 4 * hI3 + 6 * hI2
  · rw [aeval_charpoly_linearChainJacobian]; push_cast; linear_combination hI4 - 4 * hI3 + 6 * hI2
  · obtain ⟨z, hz, hre⟩ := Polynomial.exists_re_pos_of_quartic_of_lt
      (a₁ := 4) (a₂ := 6) (a₃ := 4) (a₄ := 11) (by norm_num) (by norm_num)
    refine ⟨z, ?_, hre⟩
    rw [hchar_expand (-10), show (1 : ℝ) - (-10 : ℝ) = 11 by norm_num]
    have heq : aeval z (X ^ 4 + C 4 * X ^ 3 + C 6 * X ^ 2 + C 4 * X + C (11 : ℝ)) =
        z ^ 4 + ((4 : ℝ) : ℂ) * z ^ 3 + ((6 : ℝ) : ℂ) * z ^ 2 +
          ((4 : ℝ) : ℂ) * z + ((11 : ℝ) : ℂ) := by
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; push_cast; ring
    rw [heq]; exact hz

end QuarticChainWitnesses

end ODE

end
