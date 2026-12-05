module

public import TauCeti.KnotTheory.TristramLevine.Averaged

/-!
# Unit-Circle Root Geometry and One-Sided Tristram--Levine Limits

This module provides shared unit-circle root and chord-geometry helpers in `namespace Circle`
together with the foundational definitions and unconditional symmetries of the clockwise and
counterclockwise one-sided Tristram--Levine signature limits (`tristramLevineLeftLim`,
`tristramLevineRightLim`) and signature jump function (`tristramLevineJump`), their invariance
under `S`-equivalence, and their continuity and jump vanishing at nonsingular parameters.

## Main declarations

* `Circle.exp_ne_one_of_mem_Ioo`, `Circle.exp_ne_one_of_pos_of_lt_two_pi`,
  `Circle.re_eq_cos_iff`, `Circle.re_exp_pi_div_three`, `Circle.re_exp_two_pi_div_three`,
  `Circle.exp_pi_div_three_add_conj`, `Circle.exp_two_pi_div_three_add_conj`.
* `TauCeti.KnotTheory.tristramLevineLeftLim`, `TauCeti.KnotTheory.tristramLevineRightLim`,
  `TauCeti.KnotTheory.tristramLevineJump`,
  `TauCeti.KnotTheory.averagedTristramLevineSignature_eq_half_add`,
  `TauCeti.KnotTheory.tristramLevineRightLim_ratCast`,
  `TauCeti.KnotTheory.tristramLevineLeftLim_ratCast`,
  `TauCeti.KnotTheory.tristramLevineLeftLim_eq_of_eventually`,
  `TauCeti.KnotTheory.tristramLevineRightLim_eq_of_eventually`,
  `TauCeti.KnotTheory.tristramLevineJump_eq_of_eventually`.
* `TauCeti.KnotTheory.tristramLevineSignature_inv_mul_exp`,
  `TauCeti.KnotTheory.tristramLevineLeftLim_inv`, `TauCeti.KnotTheory.tristramLevineRightLim_inv`,
  `TauCeti.KnotTheory.tristramLevineJump_inv`, `TauCeti.KnotTheory.tristramLevineJump_one`,
  `TauCeti.KnotTheory.tristramLevineJump_neg_one`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.tristramLevineLeftLim_eq`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.tristramLevineRightLim_eq`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.tristramLevineJump_eq`.
* `TauCeti.KnotTheory.eventually_tristramLevineSignature_mul_exp_eq_of_det_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineLeftLim_eq_of_det_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineRightLim_eq_of_det_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_det_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineLeftLim_eq_of_alexander_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineRightLim_eq_of_alexander_ne_zero`,
  `TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_alexander_ne_zero`.
-/

@[expose] public section

open Filter Topology Function Matrix LaurentPolynomial
open scoped ComplexConjugate

/-! ### 1. Unit-circle root and chord geometry helpers -/

namespace Circle

/-- For any angle `θ ∈ (0, 2π)`, the unit-circle point `Circle.exp θ` is distinct from `1`. -/
theorem exp_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Circle.exp θ ≠ 1 := by
  rw [← Circle.exp_zero]
  exact (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)).ne
    (Set.Ioo_subset_Ico_self hθ) ⟨le_rfl, by positivity⟩ hθ.1.ne'

/-- If `0 < θ < 2π`, then `Circle.exp θ ≠ 1`. -/
theorem exp_ne_one_of_pos_of_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2π : θ < 2 * Real.pi) :
    Circle.exp θ ≠ 1 :=
  exp_ne_one_of_mem_Ioo ⟨h0, h2π⟩

/-- For `0 ≤ θ ≤ π`, a point `ω : Circle` has real part `Real.cos θ` iff
`ω = Circle.exp θ` or `ω = (Circle.exp θ)⁻¹`. -/
theorem re_eq_cos_iff {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) (ω : Circle) :
    (ω : ℂ).re = Real.cos θ ↔ ω = Circle.exp θ ∨ ω = (Circle.exp θ)⁻¹ := by
  refine ⟨fun hre ↦ ?_, fun h ↦ ?_⟩
  · have harg_le := Complex.arg_le_pi (ω : ℂ)
    have harg_gt := Complex.neg_pi_lt_arg (ω : ℂ)
    have hcos : Real.cos (Complex.arg (ω : ℂ)) = Real.cos θ := by
      have h := Complex.cos_arg ω.coe_ne_zero
      rw [ω.norm_coe, div_one] at h
      exact h.trans hre
    rcases le_or_gt 0 (Complex.arg (ω : ℂ)) with hnonneg | hneg
    · have harg : Complex.arg (ω : ℂ) = θ :=
        Real.injOn_cos ⟨hnonneg, harg_le⟩ ⟨h0, hπ⟩ hcos
      exact Or.inl (by rw [← Circle.exp_arg ω, harg])
    · have harg : -Complex.arg (ω : ℂ) = θ :=
        Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨h0, hπ⟩ ((Real.cos_neg _).trans hcos)
      exact Or.inr <| by
        rw [← Circle.exp_arg ω, show Complex.arg (ω : ℂ) = -θ by linarith, Circle.exp_neg]
  · rcases h with rfl | rfl
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · rw [← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The real part of the primitive sixth root of unity `Circle.exp (π / 3)` is `1 / 2`. -/
theorem re_exp_pi_div_three : (Circle.exp (Real.pi / 3) : ℂ).re = 1 / 2 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

/-- The real part of the primitive cube root of unity `Circle.exp (2π / 3)` is `-(1 / 2)`. -/
theorem re_exp_two_pi_div_three : (Circle.exp (2 * Real.pi / 3) : ℂ).re = -(1 / 2) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The primitive sixth root of unity `Circle.exp (π / 3)` satisfies `ω + conj ω = 1`. -/
theorem exp_pi_div_three_add_conj :
    (Circle.exp (Real.pi / 3) : ℂ) + conj (Circle.exp (Real.pi / 3) : ℂ) = 1 := by
  rw [Complex.add_conj, re_exp_pi_div_three]; norm_num

/-- The primitive cube root of unity `Circle.exp (2π / 3)` satisfies `ω + conj ω = -1`. -/
theorem exp_two_pi_div_three_add_conj :
    (Circle.exp (2 * Real.pi / 3) : ℂ) + conj (Circle.exp (2 * Real.pi / 3) : ℂ) = -1 := by
  rw [Complex.add_conj, re_exp_two_pi_div_three]; norm_num

end Circle

/-! ### 2. One-sided limits and the Tristram--Levine jump function -/

namespace TauCeti.KnotTheory

section JumpDefs
variable {ι : Type*} [Fintype ι]

/-- The **clockwise one-sided Tristram--Levine signature limit** `σ_ω⁻(V)` at `ω : Circle`. -/
noncomputable def tristramLevineLeftLim (V : Matrix ι ι ℝ) (ω : Circle) : ℤ :=
  leftLim (fun t : ℝ ↦ tristramLevineSignature V ↑(ω * Circle.exp t)) 0

/-- The **counterclockwise one-sided Tristram--Levine limit** `σ_ω⁺(V)` at `ω : Circle`. -/
noncomputable def tristramLevineRightLim (V : Matrix ι ι ℝ) (ω : Circle) : ℤ :=
  rightLim (fun t : ℝ ↦ tristramLevineSignature V ↑(ω * Circle.exp t)) 0

/-- The **Tristram--Levine signature jump** `j_ω(V) = σ_ω⁺(V) - σ_ω⁻(V)` at `ω : Circle`. -/
noncomputable def tristramLevineJump (V : Matrix ι ι ℝ) (ω : Circle) : ℤ :=
  tristramLevineRightLim V ω - tristramLevineLeftLim V ω

/-- Defining formula for `tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_def (V : Matrix ι ι ℝ) (ω : Circle) : tristramLevineLeftLim V ω =
    leftLim (fun t : ℝ ↦ tristramLevineSignature V ↑(ω * Circle.exp t)) 0 := rfl

/-- Defining formula for `tristramLevineRightLim`. -/
theorem tristramLevineRightLim_def (V : Matrix ι ι ℝ) (ω : Circle) : tristramLevineRightLim V ω =
    rightLim (fun t : ℝ ↦ tristramLevineSignature V ↑(ω * Circle.exp t)) 0 := rfl

/-- Defining formula for `tristramLevineJump`. -/
theorem tristramLevineJump_def (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump V ω = tristramLevineRightLim V ω - tristramLevineLeftLim V ω := rfl

/-- `averagedTristramLevineSignature V ω = (σ_ω⁻(V) + σ_ω⁺(V)) / 2` in `ℚ`. -/
theorem averagedTristramLevineSignature_eq_half_add (V : Matrix ι ι ℝ) (ω : Circle) :
    averagedTristramLevineSignature V ω =
      ((tristramLevineLeftLim V ω : ℚ) + tristramLevineRightLim V ω) / 2 := by
  rw [averagedTristramLevineSignature_def, tristramLevineLeftLim_def, tristramLevineRightLim_def]

/-- Rational bridge: `σ_ω⁺(V) = σ_ω^avg(V) + j_ω(V) / 2` in `ℚ`. -/
theorem tristramLevineRightLim_ratCast (V : Matrix ι ι ℝ) (ω : Circle) :
    (tristramLevineRightLim V ω : ℚ) =
      averagedTristramLevineSignature V ω + (tristramLevineJump V ω : ℚ) / 2 := by
  rw [averagedTristramLevineSignature_eq_half_add, tristramLevineJump_def]; push_cast; ring

/-- Rational bridge: `σ_ω⁻(V) = σ_ω^avg(V) - j_ω(V) / 2` in `ℚ`. -/
theorem tristramLevineLeftLim_ratCast (V : Matrix ι ι ℝ) (ω : Circle) :
    (tristramLevineLeftLim V ω : ℚ) =
      averagedTristramLevineSignature V ω - (tristramLevineJump V ω : ℚ) / 2 := by
  rw [averagedTristramLevineSignature_eq_half_add, tristramLevineJump_def]; push_cast; ring

/-- Evaluating `tristramLevineLeftLim` from eventual constancy on `t < 0`. -/
theorem tristramLevineLeftLim_eq_of_eventually {V : Matrix ι ι ℝ} {ω : Circle} {a : ℤ}
    (ha : ∀ᶠ t : ℝ in 𝓝[<] 0, tristramLevineSignature V ↑(ω * Circle.exp t) = a) :
    tristramLevineLeftLim V ω = a :=
  leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (ha.mono fun _ h ↦ h.symm))

/-- Evaluating `tristramLevineRightLim` from eventual constancy on `t > 0`. -/
theorem tristramLevineRightLim_eq_of_eventually {V : Matrix ι ι ℝ} {ω : Circle} {b : ℤ}
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, tristramLevineSignature V ↑(ω * Circle.exp t) = b) :
    tristramLevineRightLim V ω = b :=
  rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (hb.mono fun _ h ↦ h.symm))

/-- Evaluating `tristramLevineJump` from eventual constancy on `t < 0` and `t > 0`. -/
theorem tristramLevineJump_eq_of_eventually {V : Matrix ι ι ℝ} {ω : Circle} {a b : ℤ}
    (ha : ∀ᶠ t : ℝ in 𝓝[<] 0, tristramLevineSignature V ↑(ω * Circle.exp t) = a)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, tristramLevineSignature V ↑(ω * Circle.exp t) = b) :
    tristramLevineJump V ω = b - a := by
  rw [tristramLevineJump_def, tristramLevineRightLim_eq_of_eventually hb,
    tristramLevineLeftLim_eq_of_eventually ha]
end JumpDefs

/-! ### 3. Unconditional symmetries and S-equivalence invariance -/
section Symmetries
variable {ι κ : Type*} [Fintype ι]

/-- The zero matrix has clockwise Tristram--Levine signature limit `0` everywhere on `Circle`. -/
@[simp, grind =] theorem tristramLevineLeftLim_zero_matrix (ω : Circle) :
    tristramLevineLeftLim (0 : Matrix ι ι ℝ) ω = 0 :=
  tristramLevineLeftLim_eq_of_eventually (.of_forall fun _ ↦ tristramLevineSignature_zero_matrix _)

/-- The zero matrix has counterclockwise Tristram--Levine limit `0` everywhere on `Circle`. -/
@[simp, grind =] theorem tristramLevineRightLim_zero_matrix (ω : Circle) :
    tristramLevineRightLim (0 : Matrix ι ι ℝ) ω = 0 :=
  tristramLevineRightLim_eq_of_eventually (.of_forall fun _ ↦ tristramLevineSignature_zero_matrix _)

/-- The zero matrix has zero Tristram--Levine signature jump everywhere on `Circle`. -/
@[simp, grind =] theorem tristramLevineJump_zero_matrix (ω : Circle) :
    tristramLevineJump (0 : Matrix ι ι ℝ) ω = 0 := by simp [tristramLevineJump_def]

/-- Transposing a real square matrix preserves its clockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineLeftLim_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim Vᵀ ω = tristramLevineLeftLim V ω := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_transpose]

/-- Transposing a real square matrix preserves its counterclockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineRightLim_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim Vᵀ ω = tristramLevineRightLim V ω := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_transpose]

/-- Transposing a Seifert matrix preserves its Tristram--Levine signature jump. -/
@[simp, grind =] theorem tristramLevineJump_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump Vᵀ ω = tristramLevineJump V ω := by simp [tristramLevineJump_def]

/-- Reindexing along an equivalence preserves the clockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineLeftLim_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim (V.submatrix e.symm e.symm) ω = tristramLevineLeftLim V ω := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_submatrix_equiv_self]

/-- Reindexing along an equivalence preserves the counterclockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineRightLim_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim (V.submatrix e.symm e.symm) ω = tristramLevineRightLim V ω := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_submatrix_equiv_self]

/-- Reindexing along an equivalence preserves the Tristram--Levine signature jump. -/
@[simp, grind =] theorem tristramLevineJump_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump (V.submatrix e.symm e.symm) ω = tristramLevineJump V ω := by
  simp [tristramLevineJump_def]

/-- Negating a real square matrix negates its clockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineLeftLim_neg (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim (-V) ω = -tristramLevineLeftLim V ω := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_neg]
  exact (Homeomorph.neg ℤ).leftLim_comp _ 0

/-- Negating a real square matrix negates its counterclockwise Tristram--Levine limit. -/
@[simp, grind =] theorem tristramLevineRightLim_neg (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim (-V) ω = -tristramLevineRightLim V ω := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_neg]
  exact (Homeomorph.neg ℤ).rightLim_comp _ 0

/-- Negating a Seifert matrix negates its Tristram--Levine signature jump. -/
@[simp, grind =] theorem tristramLevineJump_neg (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump (-V) ω = -tristramLevineJump V ω := by
  rw [tristramLevineJump_def, tristramLevineRightLim_neg, tristramLevineLeftLim_neg,
    tristramLevineJump_def]; ring

/-- Passing to `-Vᵀ` negates `tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_neg_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim (-Vᵀ) ω = -tristramLevineLeftLim V ω := by
  rw [tristramLevineLeftLim_neg, tristramLevineLeftLim_transpose]

/-- Passing to `-Vᵀ` negates `tristramLevineRightLim`. -/
theorem tristramLevineRightLim_neg_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim (-Vᵀ) ω = -tristramLevineRightLim V ω := by
  rw [tristramLevineRightLim_neg, tristramLevineRightLim_transpose]

/-- Passing to the mirror Seifert matrix `-Vᵀ` negates the Tristram--Levine signature jump. -/
theorem tristramLevineJump_neg_transpose (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump (-Vᵀ) ω = -tristramLevineJump V ω := by
  rw [tristramLevineJump_neg, tristramLevineJump_transpose]

/-- Congruence `V ↦ P * V * Pᵀ` (`IsUnit P.det`) preserves `tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_congr [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim (P * V * Pᵀ) ω = tristramLevineLeftLim V ω := by
  simp only [tristramLevineLeftLim_def, tristramLevineSignature_congr hP]

/-- Congruence `V ↦ P * V * Pᵀ` (`IsUnit P.det`) preserves `tristramLevineRightLim`. -/
theorem tristramLevineRightLim_congr [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim (P * V * Pᵀ) ω = tristramLevineRightLim V ω := by
  simp only [tristramLevineRightLim_def, tristramLevineSignature_congr hP]

/-- Congruence `V ↦ P * V * Pᵀ` (`IsUnit P.det`) preserves `tristramLevineJump`. -/
theorem tristramLevineJump_congr [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump (P * V * Pᵀ) ω = tristramLevineJump V ω := by
  rw [tristramLevineJump_def, tristramLevineRightLim_congr hP, tristramLevineLeftLim_congr hP,
    tristramLevineJump_def]

/-- Rotating around `ω⁻¹` by `+t` gives the same Tristram--Levine signature as rotating around
`ω` by `-t`. -/
theorem tristramLevineSignature_inv_mul_exp (V : Matrix ι ι ℝ) (ω : Circle) :
    (fun t : ℝ ↦ tristramLevineSignature V ((ω⁻¹ * Circle.exp t : Circle) : ℂ)) =
      fun t : ℝ ↦ tristramLevineSignature V ((ω * Circle.exp (-t) : Circle) : ℂ) := by
  funext t; rw [← tristramLevineSignature_conj V ((ω * Circle.exp (-t) : Circle) : ℂ),
    ← Circle.coe_inv_eq_conj, Circle.exp_neg, _root_.mul_inv_rev, inv_inv, mul_comm]

/-- Inverting `ω` on `Circle` exchanges the clockwise limit with the counterclockwise limit. -/
@[simp, grind =] theorem tristramLevineLeftLim_inv (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineLeftLim V ω⁻¹ = tristramLevineRightLim V ω := by
  have hL := TauCeti.leftLim_comp_neg
    (fun t : ℝ ↦ tristramLevineSignature V ((ω * Circle.exp t : Circle) : ℂ)) 0
  rw [neg_zero] at hL; rw [tristramLevineLeftLim_def, tristramLevineSignature_inv_mul_exp, hL,
    tristramLevineRightLim_def]

/-- Inverting `ω` on `Circle` exchanges the counterclockwise limit with the clockwise limit. -/
@[simp, grind =] theorem tristramLevineRightLim_inv (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineRightLim V ω⁻¹ = tristramLevineLeftLim V ω := by
  have hR := TauCeti.rightLim_comp_neg
    (fun t : ℝ ↦ tristramLevineSignature V ((ω * Circle.exp t : Circle) : ℂ)) 0
  rw [neg_zero] at hR; rw [tristramLevineRightLim_def, tristramLevineSignature_inv_mul_exp, hR,
    tristramLevineLeftLim_def]

/-- Inverting `ω` on `Circle` negates the Tristram--Levine signature jump. -/
@[simp, grind =] theorem tristramLevineJump_inv (V : Matrix ι ι ℝ) (ω : Circle) :
    tristramLevineJump V ω⁻¹ = -tristramLevineJump V ω := by
  rw [tristramLevineJump_def, tristramLevineRightLim_inv, tristramLevineLeftLim_inv,
    tristramLevineJump_def, neg_sub]

/-- At `ω = 1`, the clockwise and counterclockwise Tristram--Levine signature limits coincide. -/
theorem tristramLevineLeftLim_eq_rightLim_one (V : Matrix ι ι ℝ) :
    tristramLevineLeftLim V 1 = tristramLevineRightLim V 1 := by
  simpa using tristramLevineLeftLim_inv V 1

/-- At `ω = 1`, the Tristram--Levine signature jump vanishes unconditionally. -/
@[simp, grind =] theorem tristramLevineJump_one (V : Matrix ι ι ℝ) :
    tristramLevineJump V 1 = 0 := by
  rw [tristramLevineJump_def, tristramLevineLeftLim_eq_rightLim_one, sub_self]

/-- At `ω = 1`, `averagedTristramLevineSignature V 1` equals `(tristramLevineRightLim V 1 : ℚ)`. -/
theorem averagedTristramLevineSignature_one_eq_rightLim (V : Matrix ι ι ℝ) :
    averagedTristramLevineSignature V 1 = tristramLevineRightLim V 1 := by
  rw [averagedTristramLevineSignature_eq_half_add, tristramLevineLeftLim_eq_rightLim_one]; ring

/-- At `ω = -1`, the clockwise and counterclockwise Tristram--Levine signature limits coincide. -/
theorem tristramLevineLeftLim_eq_rightLim_neg_one (V : Matrix ι ι ℝ) :
    tristramLevineLeftLim V (-1) = tristramLevineRightLim V (-1) := by
  simpa [show (-1 : Circle)⁻¹ = -1 by ext; simp] using tristramLevineLeftLim_inv V (-1)

/-- At `ω = -1`, the Tristram--Levine signature jump vanishes unconditionally. -/
@[simp, grind =] theorem tristramLevineJump_neg_one (V : Matrix ι ι ℝ) :
    tristramLevineJump V (-1) = 0 := by
  rw [tristramLevineJump_def, tristramLevineLeftLim_eq_rightLim_neg_one, sub_self]

/-- At `ω = -1`, `averagedTristramLevineSignature V (-1) = (tristramLevineRightLim V (-1) : ℚ)`. -/
theorem averagedTristramLevineSignature_neg_one_eq_rightLim (V : Matrix ι ι ℝ) :
    averagedTristramLevineSignature V (-1) = tristramLevineRightLim V (-1) := by
  rw [averagedTristramLevineSignature_eq_half_add, tristramLevineLeftLim_eq_rightLim_neg_one]; ring
end Symmetries

namespace IntegralSquareMatrix.SEquivalent
/-- **S-equivalence invariance of `tristramLevineLeftLim`** at every `ω : Circle`. -/
theorem tristramLevineLeftLim_eq {V W : IntegralSquareMatrix} (h : SEquivalent V W) (ω : Circle) :
    tristramLevineLeftLim (V.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineLeftLim (W.2.map ((↑) : ℤ → ℝ)) ω := by
  simp only [tristramLevineLeftLim_def, h.tristramLevineSignature_eq]

/-- **S-equivalence invariance of `tristramLevineRightLim`** at every `ω : Circle`. -/
theorem tristramLevineRightLim_eq {V W : IntegralSquareMatrix} (h : SEquivalent V W) (ω : Circle) :
    tristramLevineRightLim (V.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineRightLim (W.2.map ((↑) : ℤ → ℝ)) ω := by
  simp only [tristramLevineRightLim_def, h.tristramLevineSignature_eq]

/-- **S-equivalence invariance of `tristramLevineJump`** at every `ω : Circle`. -/
theorem tristramLevineJump_eq {V W : IntegralSquareMatrix} (h : SEquivalent V W) (ω : Circle) :
    tristramLevineJump (V.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineJump (W.2.map ((↑) : ℤ → ℝ)) ω := by
  rw [tristramLevineJump_def, h.tristramLevineRightLim_eq, h.tristramLevineLeftLim_eq,
    tristramLevineJump_def]
end IntegralSquareMatrix.SEquivalent

/-! ### 4. Nonsingular continuity and jump vanishing -/
section Nonsingular
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ} {ω : Circle}

/-- Near a nonsingular parameter `ω : Circle`, the Tristram--Levine signature is eventually constant
along the unit-circle arc `t ↦ ω * Circle.exp t` around `t = 0`. -/
theorem eventually_tristramLevineSignature_mul_exp_eq_of_det_ne_zero
    (hdet : (tristramLevineForm V ω).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, tristramLevineSignature V ↑(ω * Circle.exp t) = tristramLevineSignature V ω :=
  ((by fun_prop : Continuous fun t : ℝ ↦ ((ω * Circle.exp t : Circle) : ℂ)).tendsto'
    0 (ω : ℂ) (by simp)).eventually (eventually_tristramLevineSignature_eq V hdet)

/-- At a nonsingular parameter `ω`, `tristramLevineLeftLim V ω = tristramLevineSignature V ω`. -/
theorem tristramLevineLeftLim_eq_of_det_ne_zero (hdet : (tristramLevineForm V ω).det ≠ 0) :
    tristramLevineLeftLim V ω = tristramLevineSignature V ω :=
  tristramLevineLeftLim_eq_of_eventually <|
    (eventually_tristramLevineSignature_mul_exp_eq_of_det_ne_zero hdet).filter_mono
      nhdsWithin_le_nhds

/-- At a nonsingular parameter `ω`, `tristramLevineRightLim V ω = tristramLevineSignature V ω`. -/
theorem tristramLevineRightLim_eq_of_det_ne_zero (hdet : (tristramLevineForm V ω).det ≠ 0) :
    tristramLevineRightLim V ω = tristramLevineSignature V ω :=
  tristramLevineRightLim_eq_of_eventually <|
    (eventually_tristramLevineSignature_mul_exp_eq_of_det_ne_zero hdet).filter_mono
      nhdsWithin_le_nhds

/-- At a nonsingular parameter `ω`, the Tristram--Levine signature jump vanishes. -/
theorem tristramLevineJump_eq_zero_of_det_ne_zero (hdet : (tristramLevineForm V ω).det ≠ 0) :
    tristramLevineJump V ω = 0 := by
  simp [tristramLevineJump_def, tristramLevineRightLim_eq_of_det_ne_zero hdet,
    tristramLevineLeftLim_eq_of_det_ne_zero hdet]

/-- Away from `1` and Alexander roots on `Circle`, `tristramLevineLeftLim` equals `σ_ω`. -/
theorem tristramLevineLeftLim_eq_of_alexander_ne_zero (hω : ω ≠ 1)
    (hΔ : eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0) :
    tristramLevineLeftLim V ω = tristramLevineSignature V ω :=
  tristramLevineLeftLim_eq_of_det_ne_zero ((det_tristramLevineForm_ne_zero_iff V ω hω).mpr hΔ)

/-- Away from `1` and Alexander roots on `Circle`, `tristramLevineRightLim` equals `σ_ω`. -/
theorem tristramLevineRightLim_eq_of_alexander_ne_zero (hω : ω ≠ 1)
    (hΔ : eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0) :
    tristramLevineRightLim V ω = tristramLevineSignature V ω :=
  tristramLevineRightLim_eq_of_det_ne_zero ((det_tristramLevineForm_ne_zero_iff V ω hω).mpr hΔ)

/-- Away from `1` and roots of `alexander V` on `Circle`, `tristramLevineJump V ω = 0`. -/
theorem tristramLevineJump_eq_zero_of_alexander_ne_zero (hω : ω ≠ 1)
    (hΔ : eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0) :
    tristramLevineJump V ω = 0 :=
  tristramLevineJump_eq_zero_of_det_ne_zero ((det_tristramLevineForm_ne_zero_iff V ω hω).mpr hΔ)
end Nonsingular

end TauCeti.KnotTheory
