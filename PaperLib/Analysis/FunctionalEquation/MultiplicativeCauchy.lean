module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Multiplicative Cauchy Functional Equation on the Positive Real Axis

Theory of the real-valued **multiplicative Cauchy functional equation** on `(0, ∞)`,
$$\psi(s t) = \psi(s)\,\psi(t) \qquad (s, t > 0),$$
covering its algebraic rigidity (`ψ 1 = 0 ∨ ψ 1 = 1`, automatic strict positivity on `(0, ∞)`
without continuity whenever `ψ 1 = 1`, and integer-power equivariance), the complete
classification of continuous solutions on `(0, ∞)` via logarithmic pull-back to
`Complex.IsExponentialCauchy.exists_eq_exp_of_continuous`, and the nonnegativity of the exponent
for continuous normalized solutions bounded by `1` on `(0, 1]`.

## Main declarations

- `Real.IsMultiplicativeCauchy`, `Real.isMultiplicativeCauchy_def`,
  `Real.isMultiplicativeCauchy_iff`, `Real.isMultiplicativeCauchy_congr`:
  predicate and characterization for the multiplicative Cauchy functional equation on `(0, ∞)`.
- `Real.IsMultiplicativeCauchy.apply_one_eq_zero_or_one`,
  `Real.IsMultiplicativeCauchy.eq_zero_of_apply_one_eq_zero`,
  `Real.IsMultiplicativeCauchy.ne_zero_of_apply_one_eq_one`,
  `Real.IsMultiplicativeCauchy.pos_of_apply_one_eq_one`,
  `Real.IsMultiplicativeCauchy.apply_inv_eq_inv`,
  `Real.IsMultiplicativeCauchy.apply_pow`,
  `Real.IsMultiplicativeCauchy.apply_zpow`:
  elementary algebraic rigidity, strict positivity, reciprocal law, and power laws on `(0, ∞)`.
- `Real.isMultiplicativeCauchy_const_zero`, `Real.isMultiplicativeCauchy_const_one`,
  `Real.isMultiplicativeCauchy_rpow`, `Real.not_isMultiplicativeCauchy_add_one`:
  positive and negative witnesses.
- `Real.IsMultiplicativeCauchy.exists_eq_rpow_of_continuousOn`,
  `Real.IsMultiplicativeCauchy.eq_zero_or_exists_eq_rpow_of_continuousOn`,
  `Real.IsMultiplicativeCauchy.exists_nonneg_eq_rpow_of_continuousOn_of_le_one`,
  `Real.exists_isMultiplicativeCauchy_continuousOn_not_bounded_Ioc`:
  continuous classification on `(0, ∞)`, nonnegativity of the exponent under boundedness on
  `(0, 1]`, and the sharpness witness `t ↦ t⁻¹`.
-/

@[expose] public section

namespace Real

section Basic

/-- A function `ψ : ℝ → ℝ` satisfies the **multiplicative Cauchy functional equation** on
`(0, ∞)` if `ψ (s * t) = ψ s * ψ t` for all `s, t : ℝ` with `0 < s` and `0 < t`. -/
def IsMultiplicativeCauchy (ψ : ℝ → ℝ) : Prop :=
  ∀ {s t : ℝ}, 0 < s → 0 < t → ψ (s * t) = ψ s * ψ t

/-- Definitional equality for `Real.IsMultiplicativeCauchy`. -/
theorem isMultiplicativeCauchy_def (ψ : ℝ → ℝ) :
    IsMultiplicativeCauchy ψ = ∀ {s t : ℝ}, 0 < s → 0 < t → ψ (s * t) = ψ s * ψ t :=
  rfl

/-- Characterization of `Real.IsMultiplicativeCauchy` by the multiplicative Cauchy equation on
`(0, ∞)`. -/
@[simp, grind =]
theorem isMultiplicativeCauchy_iff (ψ : ℝ → ℝ) :
    IsMultiplicativeCauchy ψ ↔ ∀ {s t : ℝ}, 0 < s → 0 < t → ψ (s * t) = ψ s * ψ t :=
  Iff.rfl

/-- Congruence for `Real.IsMultiplicativeCauchy` under pointwise equality on `(0, ∞)`. -/
theorem isMultiplicativeCauchy_congr {ψ₁ ψ₂ : ℝ → ℝ} (h : ∀ {t : ℝ}, 0 < t → ψ₁ t = ψ₂ t) :
    IsMultiplicativeCauchy ψ₁ ↔ IsMultiplicativeCauchy ψ₂ := by
  refine ⟨fun h₁ s t hs ht ↦ ?_, fun h₂ s t hs ht ↦ ?_⟩
  · rw [← h (mul_pos hs ht), ← h hs, ← h ht]
    exact h₁ hs ht
  · rw [h (mul_pos hs ht), h hs, h ht]
    exact h₂ hs ht

/-- Every solution of the multiplicative Cauchy equation on `(0, ∞)` satisfies `ψ 1 = 0` or
`ψ 1 = 1`. -/
theorem IsMultiplicativeCauchy.apply_one_eq_zero_or_one {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) : ψ 1 = 0 ∨ ψ 1 = 1 := by
  have h := hψ zero_lt_one zero_lt_one
  rw [mul_one] at h
  have hfac : ψ 1 * (ψ 1 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- If a solution of the multiplicative Cauchy equation vanishes at `1`, it vanishes on all of
`(0, ∞)`. -/
theorem IsMultiplicativeCauchy.eq_zero_of_apply_one_eq_zero {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 0) {t : ℝ} (ht : 0 < t) : ψ t = 0 := by
  have h := hψ ht zero_lt_one
  simpa only [mul_one, h1, mul_zero] using h

/-- If a solution of the multiplicative Cauchy equation satisfies `ψ 1 = 1`, it never vanishes
on `(0, ∞)`. -/
theorem IsMultiplicativeCauchy.ne_zero_of_apply_one_eq_one {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 1) {t : ℝ} (ht : 0 < t) : ψ t ≠ 0 := by
  intro h0
  have h := hψ ht (inv_pos.mpr ht)
  rw [mul_inv_cancel₀ ht.ne', h1, h0, zero_mul] at h
  exact one_ne_zero h

/-- Every solution of the multiplicative Cauchy equation satisfying `ψ 1 = 1` is strictly
positive on `(0, ∞)` (even without continuity, via `ψ t = (ψ √t)²`). -/
theorem IsMultiplicativeCauchy.pos_of_apply_one_eq_one {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 1) {t : ℝ} (ht : 0 < t) : 0 < ψ t := by
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq := hψ hrt hrt
  rw [Real.mul_self_sqrt ht.le] at hsq
  rw [hsq]
  exact mul_self_pos.mpr (hψ.ne_zero_of_apply_one_eq_one h1 hrt)

/-- If a solution of the multiplicative Cauchy equation satisfies `ψ 1 = 1`, then
`ψ t⁻¹ = (ψ t)⁻¹` for all `t > 0`. -/
theorem IsMultiplicativeCauchy.apply_inv_eq_inv {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 1) {t : ℝ} (ht : 0 < t) :
    ψ t⁻¹ = (ψ t)⁻¹ := by
  have h := hψ ht (inv_pos.mpr ht)
  rw [mul_inv_cancel₀ ht.ne', h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- If a solution of the multiplicative Cauchy equation satisfies `ψ 1 = 1`, then
`ψ (t ^ n) = ψ t ^ n` for all `t > 0` and `n : ℕ`. -/
theorem IsMultiplicativeCauchy.apply_pow {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 1) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ψ (t ^ n) = ψ t ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using h1
  | succ k ih => rw [pow_succ, pow_succ, hψ (pow_pos ht k) ht, ih]

/-- If a solution of the multiplicative Cauchy equation satisfies `ψ 1 = 1`, then
`ψ (t ^ n) = ψ t ^ n` for all `t > 0` and `n : ℤ`. -/
theorem IsMultiplicativeCauchy.apply_zpow {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (h1 : ψ 1 = 1) {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ψ (t ^ n) = ψ t ^ n := by
  rcases n with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hψ.apply_pow h1 ht n
  · rw [zpow_negSucc, zpow_negSucc, hψ.apply_inv_eq_inv h1 (pow_pos ht (n + 1)),
      hψ.apply_pow h1 ht (n + 1)]

end Basic

section Witnesses

/-- The zero function satisfies `Real.IsMultiplicativeCauchy`. -/
theorem isMultiplicativeCauchy_const_zero : IsMultiplicativeCauchy (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun _ _ ↦ by ring

/-- The constant function `1` satisfies `Real.IsMultiplicativeCauchy`. -/
theorem isMultiplicativeCauchy_const_one : IsMultiplicativeCauchy (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun _ _ ↦ by ring

/-- Every real power function `t ↦ t ^ α` satisfies `Real.IsMultiplicativeCauchy` on
`(0, ∞)`. -/
theorem isMultiplicativeCauchy_rpow (α : ℝ) : IsMultiplicativeCauchy (fun t : ℝ ↦ t ^ α) :=
  fun hs ht ↦ Real.mul_rpow hs.le ht.le

/-- The affine shift `t ↦ t + 1` does not satisfy `Real.IsMultiplicativeCauchy`. -/
theorem not_isMultiplicativeCauchy_add_one :
    ¬ IsMultiplicativeCauchy (fun t : ℝ ↦ t + 1) := by
  intro h
  have h11 := h zero_lt_one zero_lt_one
  norm_num at h11

end Witnesses

section Classification

/-- Classification of normalized continuous solutions of the multiplicative Cauchy equation on
`(0, ∞)`: every solution `ψ` continuous on `Set.Ioi 0` with `ψ 1 = 1` has the form
`ψ t = t ^ α` on `(0, ∞)` for some `α : ℝ`. -/
theorem IsMultiplicativeCauchy.exists_eq_rpow_of_continuousOn {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (hcont : ContinuousOn ψ (Set.Ioi 0)) (h1 : ψ 1 = 1) :
    ∃ α : ℝ, ∀ {t : ℝ}, 0 < t → ψ t = t ^ α := by
  let φ : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ)
  have hφ : Complex.IsExponentialCauchy φ := by
    intro u v
    dsimp only [φ]
    rw [Real.exp_add, hψ (Real.exp_pos u) (Real.exp_pos v), Complex.ofReal_mul]
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp
      (hcont.comp_continuous Real.continuous_exp Real.exp_pos)
  have hφ_zero : φ 0 = 1 := by
    dsimp only [φ]
    rw [Real.exp_zero, h1, Complex.ofReal_one]
  obtain ⟨c, hc⟩ := hφ.exists_eq_exp_of_continuous hφ_cont hφ_zero
  refine ⟨c.re, fun {t} ht ↦ ?_⟩
  have hpos : 0 < ψ t := hψ.pos_of_apply_one_eq_one h1 ht
  have hnorm : ‖(ψ t : ℂ)‖ = ‖Complex.exp (c * (Real.log t : ℂ))‖ := by
    have hlog := hc (Real.log t)
    dsimp only [φ] at hlog
    rw [Real.exp_log ht] at hlog
    exact congrArg (fun z : ℂ ↦ ‖z‖) hlog
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_exp] at hnorm
  have hre : (c * (Real.log t : ℂ)).re = Real.log t * c.re := by
    simp [mul_comm]
  rw [hre, ← Real.rpow_def_of_pos ht] at hnorm
  exact hnorm

/-- Every continuous solution of the multiplicative Cauchy equation on `(0, ∞)` either vanishes
identically on `(0, ∞)` or has the form `t ↦ t ^ α` on `(0, ∞)` for some `α : ℝ`. -/
theorem IsMultiplicativeCauchy.eq_zero_or_exists_eq_rpow_of_continuousOn {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (hcont : ContinuousOn ψ (Set.Ioi 0)) :
    (∀ {t : ℝ}, 0 < t → ψ t = 0) ∨ ∃ α : ℝ, ∀ {t : ℝ}, 0 < t → ψ t = t ^ α := by
  rcases hψ.apply_one_eq_zero_or_one with h0 | h1
  · exact Or.inl (hψ.eq_zero_of_apply_one_eq_zero h0)
  · exact Or.inr (hψ.exists_eq_rpow_of_continuousOn hcont h1)

/-- Every continuous solution `ψ` of `IsMultiplicativeCauchy` on `(0, ∞)` satisfying `ψ 1 = 1`
and `ψ t ≤ 1` for all `t ∈ Set.Ioc 0 1` has the form `ψ t = t ^ α` on `(0, ∞)` for some
nonnegative exponent `α ≥ 0`. -/
theorem IsMultiplicativeCauchy.exists_nonneg_eq_rpow_of_continuousOn_of_le_one {ψ : ℝ → ℝ}
    (hψ : IsMultiplicativeCauchy ψ) (hcont : ContinuousOn ψ (Set.Ioi 0)) (h1 : ψ 1 = 1)
    (hbdd : ∀ {t : ℝ}, t ∈ Set.Ioc 0 1 → ψ t ≤ 1) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ {t : ℝ}, 0 < t → ψ t = t ^ α := by
  obtain ⟨α, hα⟩ := hψ.exists_eq_rpow_of_continuousOn hcont h1
  have hmem : Real.exp (-1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), Real.exp_le_one_iff.mpr (by norm_num)⟩
  have hle : ψ (Real.exp (-1)) ≤ 1 := hbdd hmem
  rw [hα (Real.exp_pos (-1)), Real.rpow_def_of_pos (Real.exp_pos (-1)),
    Real.log_exp] at hle
  have hneg : (-1 : ℝ) * α ≤ 0 := Real.exp_le_one_iff.mp hle
  exact ⟨α, by linarith, hα⟩

/-- Sharpness witness: the continuous solution `t ↦ t ^ (-1 : ℝ)` satisfies
`IsMultiplicativeCauchy`, `ContinuousOn ψ (Set.Ioi 0)`, and `ψ 1 = 1`, yet violates
`ψ t ≤ 1` on `Set.Ioc 0 1` and admits no representation `t ↦ t ^ α` with `0 ≤ α`. -/
theorem exists_isMultiplicativeCauchy_continuousOn_not_bounded_Ioc :
    ∃ ψ : ℝ → ℝ, IsMultiplicativeCauchy ψ ∧ ContinuousOn ψ (Set.Ioi 0) ∧ ψ 1 = 1 ∧
      ¬ (∀ {t : ℝ}, t ∈ Set.Ioc 0 1 → ψ t ≤ 1) ∧
      ¬ (∃ α : ℝ, 0 ≤ α ∧ ∀ {t : ℝ}, 0 < t → ψ t = t ^ α) := by
  refine ⟨fun t : ℝ ↦ t ^ (-1 : ℝ), isMultiplicativeCauchy_rpow (-1), ?_,
    Real.one_rpow (-1), ?_, ?_⟩
  · exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)
  · intro hbdd
    have hhalf : (1 / 2 : ℝ) ^ (-1 : ℝ) ≤ 1 := hbdd ⟨by norm_num, by norm_num⟩
    have hval : (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by norm_num
    rw [hval] at hhalf
    norm_num at hhalf
  · rintro ⟨α, hα, hrep⟩
    have h2 : (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ) ^ α := hrep (by norm_num : (0 : ℝ) < 2)
    have hle : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
    have hval : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    rw [Real.rpow_zero, ← h2, hval] at hle
    norm_num at hle

end Classification

end Real
