module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic `≠ 2, 3`

Proves the complete Ahmed–Bekbaev–Rakhimov classification of nontrivial two-dimensional
non-associative algebras over any quadratically and cubically closed field `F` of characteristic
`≠ 2, 3`: every such algebra is isomorphic to `c.toStructMatrix.Alg` for a canonical form
`c : StructMatrix.CanonicalFormCharNe F`, uniquely up to
`StructMatrix.CanonicalFormCharNe.SameClass`.

## Main declarations

- `TwoDimAlgebra.StructMatrix.exists_changeBasis_mscA1_of_traceDet_ne_zero`
- `TwoDimAlgebra.StructMatrix.exists_changeBasis_canonicalFormCharNe`
- `TwoDimAlgebra.StructMatrix.exists_algEquiv_canonicalFormCharNe`
- `TwoDimAlgebra.StructMatrix.exists_algEquiv_and_sameClass_canonicalFormCharNe`
- `TwoDimAlgebra.exists_algEquiv_canonicalFormCharNe`
- `TwoDimAlgebra.exists_algEquiv_and_sameClass_canonicalFormCharNe`
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra

namespace StructMatrix

section ClassificationHelpers

variable {F : Type*} [Field F]

private theorem exists_form_of_changeBasis {M : StructMatrix F} (g : GL (Fin 2) F)
    (h : ∃ (c : CanonicalFormCharNe F) (k : GL (Fin 2) F),
      (M.changeBasis g).changeBasis k = c.toStructMatrix) :
    ∃ (c : CanonicalFormCharNe F) (k : GL (Fin 2) F), M.changeBasis k = c.toStructMatrix := by
  obtain ⟨c, k, hk⟩ := h
  exact ⟨c, g * k, by rw [← changeBasis_mul, hk]⟩

private theorem eq_of_traces_and_entries {P Q : StructMatrix F}
    (hl1 : P.leftTrace₁ = Q.leftTrace₁) (hl2 : P.leftTrace₂ = Q.leftTrace₂)
    (hr1 : P.rightTrace₁ = Q.rightTrace₁) (hr2 : P.rightTrace₂ = Q.rightTrace₂)
    (hα₁ : P.α₁ = Q.α₁) (hα₂ : P.α₂ = Q.α₂) (hα₄ : P.α₄ = Q.α₄) (hβ₁ : P.β₁ = Q.β₁) :
    P = Q := by
  rw [leftTrace₁_def, leftTrace₁_def] at hl1; rw [leftTrace₂_def, leftTrace₂_def] at hl2
  rw [rightTrace₁_def, rightTrace₁_def] at hr1; rw [rightTrace₂_def, rightTrace₂_def] at hr2
  ext
  · exact hα₁
  · exact hα₂
  · linear_combination hl2 - hr2 + hα₂
  · exact hα₄
  · exact hβ₁
  · linear_combination hl1 - hα₁
  · linear_combination hr1 - hα₁
  · linear_combination hr2 - hα₂

private def gl2Lower (c d : F) (hd : d ≠ 0) : GL (Fin 2) F :=
  gl2Mk 1 0 c d (by simpa using hd)

private theorem gl2Lower_leftTrace₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).leftTrace₁ = M.leftTrace₁ + c * M.leftTrace₂ := by
  rw [gl2Lower, leftTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, one_mul]

private theorem gl2Lower_leftTrace₂ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).leftTrace₂ = d * M.leftTrace₂ := by
  rw [gl2Lower, leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1, zero_mul, zero_add]

private theorem gl2Lower_rightTrace₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).rightTrace₁ = M.rightTrace₁ + c * M.rightTrace₂ := by
  rw [gl2Lower, rightTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, one_mul]

private theorem gl2Lower_rightTrace₂ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).rightTrace₂ = d * M.rightTrace₂ := by
  rw [gl2Lower, rightTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1, zero_mul, zero_add]

private theorem gl2Lower_α₄ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₄ = d ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₄, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = d ^ 2 * M.α₄ * (d⁻¹ * d) * d := by ring
    _ = d ^ 2 * M.α₄ * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem gl2Lower_α₂ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₂ = d * (M.α₂ + c * M.α₄) := by
  rw [gl2Lower, changeBasis_gl2Mk_α₂, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = d * (M.α₂ + c * M.α₄) * (d⁻¹ * d) * d := by ring
    _ = d * (M.α₂ + c * M.α₄) * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem gl2Lower_α₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₁, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) * (d⁻¹ * d) * d := by ring
    _ = (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem gl2Lower_β₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).β₁ =
      d⁻¹ * (-c * (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) +
        (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄)) := by
  rw [gl2Lower, changeBasis_gl2Mk_β₁, show (1 : F) * d - 0 * c = d by ring]; ring

/-- Stratum I reduction: every structure-constants matrix `M` over a field `F` with nonvanishing
trace determinant `M.traceDet ≠ 0` is `GL (Fin 2) F`-equivalent to `mscA1 α₁ α₂ α₄ β₁`. -/
theorem exists_changeBasis_mscA1_of_traceDet_ne_zero (M : StructMatrix F) (hdet : M.traceDet ≠ 0) :
    ∃ (α₁ α₂ α₄ β₁ : F) (g : GL (Fin 2) F), M.changeBasis g = mscA1 α₁ α₂ α₄ β₁ := by
  have hdetg : (-M.leftTrace₂ * M.traceDet⁻¹) * (-M.rightTrace₁ * M.traceDet⁻¹) -
      (M.rightTrace₂ * M.traceDet⁻¹) * (M.leftTrace₁ * M.traceDet⁻¹) ≠ 0 := by
    have h : (-M.leftTrace₂ * M.traceDet⁻¹) * (-M.rightTrace₁ * M.traceDet⁻¹) -
        (M.rightTrace₂ * M.traceDet⁻¹) * (M.leftTrace₁ * M.traceDet⁻¹) = -M.traceDet⁻¹ := by
      calc _ = -(M.traceDet * M.traceDet⁻¹) * M.traceDet⁻¹ := by rw [traceDet_def]; ring
        _ = -M.traceDet⁻¹ := by rw [mul_inv_cancel₀ hdet]; ring
    rw [h]; exact neg_ne_zero.mpr (inv_ne_zero hdet)
  let g : GL (Fin 2) F := gl2Mk (-M.leftTrace₂ * M.traceDet⁻¹) (M.rightTrace₂ * M.traceDet⁻¹)
    (M.leftTrace₁ * M.traceDet⁻¹) (-M.rightTrace₁ * M.traceDet⁻¹) hdetg
  refine ⟨(M.changeBasis g).α₁, (M.changeBasis g).α₂, (M.changeBasis g).α₄,
    (M.changeBasis g).β₁, g, eq_of_traces_and_entries ?_ ?_ ?_ ?_ rfl rfl rfl rfl⟩
  · rw [mscA1_leftTrace₁, leftTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0]; ring
  · rw [mscA1_leftTrace₂, leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1]
    calc _ = M.traceDet * M.traceDet⁻¹ := by rw [traceDet_def]; ring
      _ = 1 := mul_inv_cancel₀ hdet
  · rw [mscA1_rightTrace₁, rightTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0]
    calc _ = M.traceDet * M.traceDet⁻¹ := by rw [traceDet_def]; ring
      _ = 1 := mul_inv_cancel₀ hdet
  · rw [mscA1_rightTrace₂, rightTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1]; ring

private theorem normalize_stratumIIa {M : StructMatrix F} (hdet : M.traceDet = 0)
    (hrt : ¬ (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0)) :
    ∃ g : GL (Fin 2) F,
      (M.changeBasis g).rightTrace₁ = 1 ∧ (M.changeBasis g).rightTrace₂ = 0 ∧
      (M.changeBasis g).leftTrace₂ = 0 := by
  by_cases hr1 : M.rightTrace₁ = 0
  · have hr2 : M.rightTrace₂ ≠ 0 := fun h ↦ hrt ⟨hr1, h⟩
    have hl1 : M.leftTrace₁ = 0 := by
      rw [traceDet_def, hr1, mul_zero, sub_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_right hr2
    refine ⟨gl2Mk 0 1 M.rightTrace₂⁻¹ 0 (by simpa using neg_ne_zero.mpr (inv_ne_zero hr2)), ?_, ?_,
      ?_⟩
    · rw [rightTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, zero_mul, zero_add, inv_mul_cancel₀ hr2]
    · rw [rightTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1, hr1]; ring
    · rw [leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1, hl1]; ring
  · refine ⟨gl2Mk M.rightTrace₁⁻¹ (-M.rightTrace₂) 0 M.rightTrace₁
      (by simp [inv_mul_cancel₀ hr1]), ?_, ?_, ?_⟩
    · rw [rightTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, zero_mul, add_zero, inv_mul_cancel₀ hr1]
    · rw [rightTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1]; ring
    · rw [leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1]
      rw [traceDet_def] at hdet; linear_combination -hdet

private theorem normalize_stratumIIb {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (hlt : ¬ (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0)) :
    ∃ g : GL (Fin 2) F,
      (M.changeBasis g).leftTrace₁ = 1 ∧ (M.changeBasis g).leftTrace₂ = 0 ∧
      (M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0 := by
  by_cases hl1 : M.leftTrace₁ = 0
  · have hl2 : M.leftTrace₂ ≠ 0 := fun h ↦ hlt ⟨hl1, h⟩
    refine ⟨gl2Mk 0 1 M.leftTrace₂⁻¹ 0 (by simpa using neg_ne_zero.mpr (inv_ne_zero hl2)), ?_, ?_,
      ?_, ?_⟩
    · rw [leftTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, zero_mul, zero_add, inv_mul_cancel₀ hl2]
    · rw [leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1, hl1]; ring
    · rw [rightTrace₁_changeBasis, hr1, hr2]; ring
    · rw [rightTrace₂_changeBasis, hr1, hr2]; ring
  · refine ⟨gl2Mk M.leftTrace₁⁻¹ (-M.leftTrace₂) 0 M.leftTrace₁
      (by simp [inv_mul_cancel₀ hl1]), ?_, ?_, ?_, ?_⟩
    · rw [leftTrace₁_changeBasis, gl2Mk_0_0, gl2Mk_1_0, zero_mul, add_zero, inv_mul_cancel₀ hl1]
    · rw [leftTrace₂_changeBasis, gl2Mk_0_1, gl2Mk_1_1]; ring
    · rw [rightTrace₁_changeBasis, hr1, hr2]; ring
    · rw [rightTrace₂_changeBasis, hr1, hr2]; ring

private theorem classify_stratumIIa (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0)
    {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0) (hl2 : M.leftTrace₂ = 0) :
    ∃ (c : CanonicalFormCharNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hβ₃ : M.β₃ = 1 - M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  by_cases hα₄ : M.α₄ = 0
  · by_cases hα₂ : M.α₂ = 0
    · by_cases hk : M.β₂ + 1 - 2 * M.α₁ = 0
      · by_cases hβ₁ : M.β₁ = 0
        · refine ⟨.a4 M.α₁ M.β₂, 1, ?_⟩
          rw [changeBasis_one, CanonicalFormCharNe.toStructMatrix_a4]
          exact eq_of_traces_and_entries (by simp [leftTrace₁_def]) (by simp [hl2]) (by simp [hr1])
            (by simp [hr2]) rfl hα₂ hα₄ hβ₁
        · let g := gl2Lower 0 M.β₁ hβ₁
          refine ⟨.a5 M.α₁, g, ?_⟩
          rw [CanonicalFormCharNe.toStructMatrix_a5]
          refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [gl2Lower_leftTrace₁, hl2, mul_zero, add_zero, leftTrace₁_def, mscA5_leftTrace₁]
            linear_combination hk
          · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA5_leftTrace₂]
          · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA5_rightTrace₁]
          · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA5_rightTrace₂]
          · rw [gl2Lower_α₁, hα₃, hα₂, hα₄, mscA5_α₁]; ring
          · rw [gl2Lower_α₂, hα₂, hα₄, mscA5_α₂]; ring
          · rw [gl2Lower_α₄, hα₄, mul_zero, mscA5_α₄]
          · rw [gl2Lower_β₁, mscA5_β₁]; simp [inv_mul_cancel₀ hβ₁]
      · let g := gl2Lower (-M.β₁ * (M.β₂ + 1 - 2 * M.α₁)⁻¹) 1 one_ne_zero
        refine ⟨.a4 M.α₁ M.β₂, g, ?_⟩
        rw [CanonicalFormCharNe.toStructMatrix_a4]
        refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [gl2Lower_leftTrace₁, hl2, mul_zero, add_zero, leftTrace₁_def, mscA4_leftTrace₁]
        · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA4_leftTrace₂]
        · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA4_rightTrace₁]
        · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA4_rightTrace₂]
        · rw [gl2Lower_α₁, hα₃, hα₂, hα₄, mscA4_α₁]; ring
        · rw [gl2Lower_α₂, hα₂, hα₄, mscA4_α₂]; ring
        · rw [gl2Lower_α₄, hα₄, mul_zero, mscA4_α₄]
        · rw [gl2Lower_β₁, hα₃, hβ₄, hα₂, hα₄, hβ₃, mscA4_β₁]
          calc _ = M.β₁ - M.β₁ * ((M.β₂ + 1 - 2 * M.α₁)⁻¹ * (M.β₂ + 1 - 2 * M.α₁)) := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hk]; ring
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      have h2α₂ : 2 * M.α₂ ≠ 0 := mul_ne_zero h2 hα₂
      let g := gl2Lower (-M.α₁ * (2 * M.α₂)⁻¹) M.α₂⁻¹ hd
      refine ⟨.a3 (M.changeBasis g).β₁ (M.changeBasis g).β₂, g, ?_⟩
      rw [CanonicalFormCharNe.toStructMatrix_a3]
      have hPα₁ : (M.changeBasis g).α₁ = 0 := by
        rw [gl2Lower_α₁, hα₃, hα₄]
        calc _ = M.α₁ - M.α₁ * ((2 * M.α₂)⁻¹ * (2 * M.α₂)) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h2α₂]; ring
      refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ hPα₁ ?_ ?_ rfl
      · rw [leftTrace₁_def, hPα₁, zero_add, mscA3_leftTrace₁]
      · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA3_leftTrace₂]
      · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA3_rightTrace₁]
      · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA3_rightTrace₂]
      · rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂, mscA3_α₂]
      · rw [gl2Lower_α₄, hα₄, mul_zero, mscA3_α₄]
  · obtain ⟨d, hd2⟩ := hF.isQuadClosedField.exists_sq_eq M.α₄⁻¹
    have hd : d ≠ 0 := fun h0 ↦ inv_ne_zero hα₄ (by rw [← hd2, h0]; ring)
    let g := gl2Lower (-M.α₂ * M.α₄⁻¹) d hd
    refine ⟨.a2 (M.changeBasis g).α₁ (M.changeBasis g).β₁ (M.changeBasis g).β₂, g, ?_⟩
    rw [CanonicalFormCharNe.toStructMatrix_a2]
    refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl
    · rw [leftTrace₁_def, mscA2_leftTrace₁]
    · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA2_leftTrace₂]
    · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA2_rightTrace₁]
    · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA2_rightTrace₂]
    · rw [gl2Lower_α₂, mscA2_α₂]
      calc _ = d * (M.α₂ - M.α₂ * (M.α₄⁻¹ * M.α₄)) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hα₄]; ring
    · rw [gl2Lower_α₄, hd2, inv_mul_cancel₀ hα₄, mscA2_α₄]

private theorem classify_stratumIIb (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ (c : CanonicalFormCharNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hβ₂ : M.β₂ = 1 - M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  by_cases hα₄ : M.α₄ = 0
  · by_cases hα₂ : M.α₂ = 0
    · by_cases hk : 1 - 3 * M.α₁ = 0
      · by_cases hβ₁ : M.β₁ = 0
        · refine ⟨.a8 M.α₁, 1, ?_⟩
          rw [changeBasis_one, CanonicalFormCharNe.toStructMatrix_a8]
          exact eq_of_traces_and_entries (by simp [hl1]) (by simp [hl2]) (by simp [hr1])
            (by simp [hr2]) rfl hα₂ hα₄ hβ₁
        · let g := gl2Lower 0 M.β₁ hβ₁
          refine ⟨.a9, g, ?_⟩
          rw [CanonicalFormCharNe.toStructMatrix_a9]
          have hα₁_eq : M.α₁ = (3 : F)⁻¹ :=
            mul_left_cancel₀ h3 (by rw [mul_inv_cancel₀ h3]; linear_combination -hk)
          refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [gl2Lower_leftTrace₁, hl1, hl2, mul_zero, add_zero, mscA9_leftTrace₁ F h3]
          · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA9_leftTrace₂]
          · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA9_rightTrace₁]
          · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA9_rightTrace₂]
          · rw [gl2Lower_α₁, hα₃, hα₂, hα₄, mscA9_α₁]; linear_combination hα₁_eq
          · rw [gl2Lower_α₂, hα₂, hα₄, mscA9_α₂]; ring
          · rw [gl2Lower_α₄, hα₄, mul_zero, mscA9_α₄]
          · rw [gl2Lower_β₁, mscA9_β₁]; simp [inv_mul_cancel₀ hβ₁]
      · let g := gl2Lower (-M.β₁ * (1 - 3 * M.α₁)⁻¹) 1 one_ne_zero
        refine ⟨.a8 M.α₁, g, ?_⟩
        rw [CanonicalFormCharNe.toStructMatrix_a8]
        refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [gl2Lower_leftTrace₁, hl1, hl2, mul_zero, add_zero, mscA8_leftTrace₁]
        · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA8_leftTrace₂]
        · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA8_rightTrace₁]
        · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA8_rightTrace₂]
        · rw [gl2Lower_α₁, hα₃, hα₂, hα₄, mscA8_α₁]; ring
        · rw [gl2Lower_α₂, hα₂, hα₄, mscA8_α₂]; ring
        · rw [gl2Lower_α₄, hα₄, mul_zero, mscA8_α₄]
        · rw [gl2Lower_β₁, hα₃, hβ₄, hα₂, hα₄, hβ₂, hβ₃, mscA8_β₁]
          calc _ = M.β₁ - M.β₁ * ((1 - 3 * M.α₁)⁻¹ * (1 - 3 * M.α₁)) := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hk]; ring
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      have h2α₂ : 2 * M.α₂ ≠ 0 := mul_ne_zero h2 hα₂
      let g := gl2Lower (-M.α₁ * (2 * M.α₂)⁻¹) M.α₂⁻¹ hd
      refine ⟨.a7 (M.changeBasis g).β₁, g, ?_⟩
      rw [CanonicalFormCharNe.toStructMatrix_a7]
      refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
      · rw [gl2Lower_leftTrace₁, hl1, hl2, mul_zero, add_zero, mscA7_leftTrace₁]
      · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA7_leftTrace₂]
      · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA7_rightTrace₁]
      · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA7_rightTrace₂]
      · rw [gl2Lower_α₁, hα₃, hα₄, mscA7_α₁]
        calc _ = M.α₁ - M.α₁ * ((2 * M.α₂)⁻¹ * (2 * M.α₂)) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h2α₂]; ring
      · rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂, mscA7_α₂]
      · rw [gl2Lower_α₄, hα₄, mul_zero, mscA7_α₄]
  · obtain ⟨d, hd2⟩ := hF.isQuadClosedField.exists_sq_eq M.α₄⁻¹
    have hd : d ≠ 0 := fun h0 ↦ inv_ne_zero hα₄ (by rw [← hd2, h0]; ring)
    let g := gl2Lower (-M.α₂ * M.α₄⁻¹) d hd
    refine ⟨.a6 (M.changeBasis g).α₁ (M.changeBasis g).β₁, g, ?_⟩
    rw [CanonicalFormCharNe.toStructMatrix_a6]
    refine eq_of_traces_and_entries ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl
    · rw [gl2Lower_leftTrace₁, hl1, hl2, mul_zero, add_zero, mscA6_leftTrace₁]
    · rw [gl2Lower_leftTrace₂, hl2, mul_zero, mscA6_leftTrace₂]
    · rw [gl2Lower_rightTrace₁, hr1, hr2, mul_zero, add_zero, mscA6_rightTrace₁]
    · rw [gl2Lower_rightTrace₂, hr2, mul_zero, mscA6_rightTrace₂]
    · rw [gl2Lower_α₂, mscA6_α₂]
      calc _ = d * (M.α₂ - M.α₂ * (M.α₄⁻¹ * M.α₄)) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hα₄]; ring
    · rw [gl2Lower_α₄, hd2, inv_mul_cancel₀ hα₄, mscA6_α₄]

private theorem normalize_stratumIII_alpha4 (hF : IsQuadCubicClosedField F) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).α₄ = 0 := by
  by_cases hα₄ : M.α₄ = 0
  · exact ⟨1, by rw [changeBasis_one, hα₄]⟩
  · have hα₃ : M.α₃ = M.α₂ := by
      rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
    have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
    have hβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
    have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
    obtain ⟨y, hy⟩ := (isCubicClosedField_iff F).mp hF.isCubicClosedField
      M.α₄ (3 * M.α₂) (3 * M.α₁) (-M.β₁) hα₄
    refine ⟨gl2Mk 0 1 1 y (by simp), ?_⟩
    rw [changeBasis_gl2Mk_α₄, hα₃, hβ₂, hβ₃, hβ₄]
    have hnum : y * (M.α₁ * 1 * 1 + M.α₂ * 1 * y + M.α₂ * y * 1 + M.α₄ * y * y) -
        1 * (M.β₁ * 1 * 1 + -M.α₁ * 1 * y + -M.α₁ * y * 1 + -M.α₂ * y * y) = 0 := by
      linear_combination hy
    rw [hnum, zero_mul]

private theorem classify_stratumIII_alpha4_zero (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {M : StructMatrix F}
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg)
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (hα₄ : M.α₄ = 0) :
    ∃ (c : CanonicalFormCharNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  by_cases hα₂ : M.α₂ = 0
  · by_cases hα₁ : M.α₁ = 0
    · have hβ₁ : M.β₁ ≠ 0 := by
        rw [isNonZeroMul_alg_iff] at hM
        rcases hM with h | h | h | h | h | h | h | h
        · exact (h hα₁).elim
        · exact (h hα₂).elim
        · exact (h (hα₃.trans hα₂)).elim
        · exact (h hα₄).elim
        · exact h
        · exact (h (by rw [hβ₂, hα₁, neg_zero])).elim
        · exact (h (by rw [hβ₃, hα₁, neg_zero])).elim
        · exact (h (by rw [hβ₄, hα₂, neg_zero])).elim
      let g := gl2Lower 0 M.β₁ hβ₁
      refine ⟨.a12, g, ?_⟩
      rw [CanonicalFormCharNe.toStructMatrix_a12]
      have ht := (traces_eq_zero_iff_of_changeBasis M g).mpr ⟨hl1, hl2, hr1, hr2⟩
      refine eq_of_traces_and_entries (by simp [ht.1]) (by simp [ht.2.1]) (by simp [ht.2.2.1])
        (by simp [ht.2.2.2]) ?_ ?_ ?_ ?_
      · rw [gl2Lower_α₁, hα₃, hα₂, hα₁, hα₄, mscA12_α₁]; ring
      · rw [gl2Lower_α₂, hα₂, hα₄, mscA12_α₂]; ring
      · rw [gl2Lower_α₄, hα₄, mul_zero, mscA12_α₄]
      · rw [gl2Lower_β₁, mscA12_β₁]; simp [inv_mul_cancel₀ hβ₁]
    · have h3α₁ : 3 * M.α₁ ≠ 0 := mul_ne_zero h3 hα₁
      let g₁ := gl2Lower (M.β₁ * (3 * M.α₁)⁻¹) 1 one_ne_zero
      apply exists_form_of_changeBasis g₁
      set N := M.changeBasis g₁
      have ht := (traces_eq_zero_iff_of_changeBasis M g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
      have hNα₄ : N.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
      have hNα₂ : N.α₂ = 0 := by rw [gl2Lower_α₂, hα₂, hα₄]; ring
      have hNα₁ : N.α₁ = M.α₁ := by rw [gl2Lower_α₁, hα₃, hα₂, hα₄]; ring
      have hNβ₁ : N.β₁ = 0 := by
        rw [gl2Lower_β₁, hα₃, hβ₄, hα₂, hα₄, hβ₂, hβ₃]
        calc _ = M.β₁ - M.β₁ * ((3 * M.α₁)⁻¹ * (3 * M.α₁)) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h3α₁]; ring
      have hNl1 := ht.1; have hNl2 := ht.2.1; have hNr1 := ht.2.2.1; have hNr2 := ht.2.2.2
      rw [leftTrace₁_def] at hNl1; rw [leftTrace₂_def] at hNl2
      rw [rightTrace₁_def] at hNr1; rw [rightTrace₂_def] at hNr2
      have hNα₃ : N.α₃ = 0 := by linear_combination hNl2 - hNr2 + hNα₂
      have hNβ₂ : N.β₂ = -M.α₁ := by linear_combination hNl1 - hNα₁
      have hNβ₃ : N.β₃ = -M.α₁ := by linear_combination hNr1 - hNα₁
      have hNβ₄ : N.β₄ = 0 := by linear_combination hNr2 - hNα₂
      let g₂ := gl2Mk 0 (-M.α₁⁻¹) 1 0 (by simp [hα₁])
      refine ⟨.a10, g₂, ?_⟩
      rw [CanonicalFormCharNe.toStructMatrix_a10]
      have ht2 := (traces_eq_zero_iff_of_changeBasis N g₂).mpr ht
      refine eq_of_traces_and_entries (by simp [ht2.1]) (by simp [ht2.2.1]) (by simp [ht2.2.2.1])
        (by simp [ht2.2.2.2]) ?_ ?_ ?_ ?_
      · rw [changeBasis_gl2Mk_α₁, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₂, hNβ₃, hNβ₄]; simp
      · rw [changeBasis_gl2Mk_α₂, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₂, hNβ₃, hNβ₄, mscA10_α₂]
        calc _ = (M.α₁⁻¹ * M.α₁) * (M.α₁⁻¹ * (0 * 0 - -M.α₁⁻¹ * 1)⁻¹) := by ring
          _ = M.α₁⁻¹ * (M.α₁⁻¹)⁻¹ := by rw [inv_mul_cancel₀ hα₁]; simp
          _ = 1 := mul_inv_cancel₀ (inv_ne_zero hα₁)
      · rw [changeBasis_gl2Mk_α₄, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₂, hNβ₃, hNβ₄]; simp
      · rw [changeBasis_gl2Mk_β₁, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₂, hNβ₃, hNβ₄]; simp
  · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
    have h2α₂ : 2 * M.α₂ ≠ 0 := mul_ne_zero h2 hα₂
    let g₁ := gl2Lower (-M.α₁ * (2 * M.α₂)⁻¹) M.α₂⁻¹ hd
    apply exists_form_of_changeBasis g₁
    set N := M.changeBasis g₁
    have ht := (traces_eq_zero_iff_of_changeBasis M g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
    have hNα₄ : N.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
    have hNα₂ : N.α₂ = 1 := by rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
    have hNα₁ : N.α₁ = 0 := by
      rw [gl2Lower_α₁, hα₃, hα₄]
      calc _ = M.α₁ - M.α₁ * ((2 * M.α₂)⁻¹ * (2 * M.α₂)) := by ring
        _ = 0 := by rw [inv_mul_cancel₀ h2α₂]; ring
    by_cases hβ₁ : N.β₁ = 0
    · refine ⟨.a10, 1, ?_⟩
      rw [changeBasis_one, CanonicalFormCharNe.toStructMatrix_a10]
      exact eq_of_traces_and_entries
        (by rw [mscA10_leftTrace₁]; exact ht.1) (by rw [mscA10_leftTrace₂]; exact ht.2.1)
        (by rw [mscA10_rightTrace₁]; exact ht.2.2.1) (by rw [mscA10_rightTrace₂]; exact ht.2.2.2)
        hNα₁ hNα₂ hNα₄ hβ₁
    · have hNl1 := ht.1; have hNl2 := ht.2.1; have hNr1 := ht.2.2.1; have hNr2 := ht.2.2.2
      rw [leftTrace₁_def] at hNl1; rw [leftTrace₂_def] at hNl2
      rw [rightTrace₁_def] at hNr1; rw [rightTrace₂_def] at hNr2
      have hNα₃ : N.α₃ = 1 := by linear_combination hNl2 - hNr2 + hNα₂
      have hNβ₂ : N.β₂ = 0 := by linear_combination hNl1 - hNα₁
      have hNβ₃ : N.β₃ = 0 := by linear_combination hNr1 - hNα₁
      have hNβ₄ : N.β₄ = -1 := by linear_combination hNr2 - hNα₂
      obtain ⟨a, ha2⟩ := hF.isQuadClosedField.exists_sq_eq N.β₁⁻¹
      have ha : a ≠ 0 := fun h0 ↦ inv_ne_zero hβ₁ (by rw [← ha2, h0]; ring)
      let g₂ := gl2Mk a 0 0 1 (by simpa using ha)
      refine ⟨.a11, g₂, ?_⟩
      rw [CanonicalFormCharNe.toStructMatrix_a11]
      have ht2 := (traces_eq_zero_iff_of_changeBasis N g₂).mpr ht
      refine eq_of_traces_and_entries (by simp [ht2.1]) (by simp [ht2.2.1]) (by simp [ht2.2.2.1])
        (by simp [ht2.2.2.2]) ?_ ?_ ?_ ?_
      · rw [changeBasis_gl2Mk_α₁, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₂, hNβ₃, hNβ₄]; simp
      · rw [changeBasis_gl2Mk_α₂, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₂, hNβ₃, hNβ₄]
        simp [mul_inv_cancel₀ ha]
      · rw [changeBasis_gl2Mk_α₄, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₂, hNβ₃, hNβ₄]; simp
      · rw [changeBasis_gl2Mk_β₁, hNα₁, hNα₂, hNα₃, hNα₄, hNβ₂, hNβ₃, hNβ₄, mscA11_β₁]
        calc _ = a ^ 2 * N.β₁ * (a * (a * 1 - 0 * 0)⁻¹) := by ring
          _ = 1 := by
            rw [ha2, inv_mul_cancel₀ hβ₁, mul_one, mul_zero, sub_zero, mul_inv_cancel₀ ha, one_mul]

end ClassificationHelpers

section StructMatrixClassification

variable {F : Type*} [Field F]

/-- Every structure-constants matrix `M` with nonzero multiplication over a quadratically and
cubically closed field `F` of characteristic `≠ 2, 3` is `GL (Fin 2) F`-equivalent to a canonical
form `c : CanonicalFormCharNe F`. -/
theorem exists_changeBasis_canonicalFormCharNe (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ (c : CanonicalFormCharNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 α₁ α₂ α₄ β₁, g, hg⟩
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · obtain ⟨g₀, hα₄⟩ := normalize_stratumIII_alpha4 hF hlt.1 hlt.2 hrt.1 hrt.2
        apply exists_form_of_changeBasis g₀
        have ht := (traces_eq_zero_iff_of_changeBasis M g₀).mpr ⟨hlt.1, hlt.2, hrt.1, hrt.2⟩
        have hnz := (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g₀)).mp hM
        exact classify_stratumIII_alpha4_zero hF h2 h3 hnz ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 hα₄
      · obtain ⟨g₀, hl1, hl2, hr1, hr2⟩ := normalize_stratumIIb hrt.1 hrt.2 hlt
        exact exists_form_of_changeBasis g₀ (classify_stratumIIb hF h2 h3 hl1 hl2 hr1 hr2)
    · obtain ⟨g₀, hr1, hr2, hl2⟩ := normalize_stratumIIa hdet hrt
      exact exists_form_of_changeBasis g₀ (classify_stratumIIa hF h2 hr1 hr2 hl2)

/-- Every structure-constants algebra `M.Alg` with nonzero multiplication over a quadratically and
cubically closed field `F` of characteristic `≠ 2, 3` is isomorphic to `c.toStructMatrix.Alg` for
some canonical form `c : CanonicalFormCharNe F`. -/
theorem exists_algEquiv_canonicalFormCharNe (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharNe F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c, g, hg⟩ := exists_changeBasis_canonicalFormCharNe hF h2 h3 M hM
  exact ⟨c, (nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr ⟨g, hg⟩⟩

/-- Complete classification of nontrivial structure-constants algebras `M.Alg` over a quadratically
and cubically closed field `F` of characteristic `≠ 2, 3`: there exists a canonical form
`c : CanonicalFormCharNe F` isomorphic to `M.Alg`, and a canonical form `c'` is isomorphic to
`M.Alg` iff `c.SameClass c'`. -/
theorem exists_algEquiv_and_sameClass_canonicalFormCharNe (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharNe F,
      Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : CanonicalFormCharNe F,
        Nonempty (M.Alg ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharNe hF h2 h3 M hM
  refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦ ?_, fun hsc ↦ ?_⟩⟩
  · exact CanonicalFormCharNe.sameClass_of_algEquiv h2 h3 (e.symm.trans e')
  · obtain ⟨e'⟩ := CanonicalFormCharNe.algEquiv_of_sameClass hsc
    exact ⟨e.trans e'⟩

end StructMatrixClassification

end StructMatrix

section AbstractClassification

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Every two-dimensional non-associative algebra `A` with nonzero multiplication over a
quadratically and cubically closed field `F` of characteristic `≠ 2, 3` is isomorphic to
`c.toStructMatrix.Alg` for some canonical form `c : StructMatrix.CanonicalFormCharNe F`. -/
theorem exists_algEquiv_canonicalFormCharNe (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F A = 2)
    (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormCharNe F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_algEquiv_structMatrix hdim
  have hM : NonAssocAlgebra.IsNonZeroMul M.Alg := (NonAssocAlgebra.isNonZeroMul_congr eM).mp hA
  obtain ⟨c, ⟨ec⟩⟩ := StructMatrix.exists_algEquiv_canonicalFormCharNe hF h2 h3 M hM
  exact ⟨c, ⟨eM.trans ec⟩⟩

/-- Complete Ahmed–Bekbaev–Rakhimov classification of nontrivial two-dimensional non-associative
algebras over a quadratically and cubically closed field `F` of characteristic `≠ 2, 3`: there
exists a canonical form `c : StructMatrix.CanonicalFormCharNe F` isomorphic to `A`, and any
canonical form `c'` is isomorphic to `A` iff `c.SameClass c'`. -/
theorem exists_algEquiv_and_sameClass_canonicalFormCharNe (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hdim : Module.finrank F A = 2)
    (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormCharNe F,
      Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : StructMatrix.CanonicalFormCharNe F,
        Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharNe hF h2 h3 hdim hA
  refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦ ?_, fun hsc ↦ ?_⟩⟩
  · exact StructMatrix.CanonicalFormCharNe.sameClass_of_algEquiv h2 h3 (e.symm.trans e')
  · obtain ⟨e'⟩ := StructMatrix.CanonicalFormCharNe.algEquiv_of_sameClass hsc
    exact ⟨e.trans e'⟩

end AbstractClassification

end TwoDimAlgebra
