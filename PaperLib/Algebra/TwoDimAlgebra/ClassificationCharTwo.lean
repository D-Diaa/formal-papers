module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Non-Associative Algebras in Characteristic `2`

Complete Ahmed–Bekbaev–Rakhimov classification of nontrivial two-dimensional non-associative
algebras over any quadratically and cubically closed field `F` of characteristic `2`
(`(2 : F) = 0`), decomposed by the `GL₂(F)`-invariant trace strata:

- **Stratum I** (`M.traceDet ≠ 0`): every structure matrix reduces via `changeBasis` to
  `mscA1 α₁ α₂ α₄ β₁` (`CanonicalFormCharTwo.a1`).
- **Stratum II** (`M.traceDet = 0`, not all traces zero):
  - Right-trace nonzero branch (`rightTrace₁ ≠ 0 ∨ rightTrace₂ ≠ 0`): reduces to `mscA2` (`a2`),
    `mscA3Char2` (`a3`), `mscA4` (`a4`), or `mscA5Char2` (`a5`), with an explicit Remark 2.4
    reduction and uniqueness theorem
    (`StructMatrix.existsUnique_mscA3Char2_of_stratumII_alpha4_eq_zero`)
    showing why `α₁` is preserved and `β₁` vanishes in `mscA3Char2`.
  - Right-trace zero, left-trace nonzero branch: reduces to `mscA6Char2` (`a6`), `mscA7Char2`
    (`a7`), `mscA8Char2` (`a8`), or `mscA9Char2` (`a9`).
- **Stratum III** (all four traces zero, `NonAssocAlgebra.IsNonZeroMul M.Alg`): commutative
  traceless algebras reduce via cubic and quadratic roots to `mscA10Char2` (`a10`), `mscA11Char2`
  (`a11`), or `mscA12` (`a12`).

Combining existence with `StructMatrix.CanonicalFormCharTwo.eq_of_algEquiv` yields unique
canonical-form classification for both structure-constants matrices and abstract two-dimensional
algebras.

## Main declarations

- `TwoDimAlgebra.StructMatrix.changeBasis_lowerTri_α₁_eq_of_two_eq_zero`
- `TwoDimAlgebra.StructMatrix.existsUnique_mscA3Char2_of_stratumII_alpha4_eq_zero`
- `TwoDimAlgebra.StructMatrix.exists_changeBasis_canonicalFormCharTwo`
- `TwoDimAlgebra.StructMatrix.exists_algEquiv_canonicalFormCharTwo`
- `TwoDimAlgebra.StructMatrix.existsUnique_algEquiv_canonicalFormCharTwo`
- `TwoDimAlgebra.exists_algEquiv_canonicalFormCharTwo`
- `TwoDimAlgebra.existsUnique_algEquiv_canonicalFormCharTwo`
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra

namespace StructMatrix

section Helpers

variable {F : Type*} [Field F]

/-- Lower-triangular `GL (Fin 2) F` matrix `[[1, 0], [c, d]]` with `d ≠ 0`. -/
private def lowerTri (c d : F) (hd : d ≠ 0) : GL (Fin 2) F :=
  gl2Mk 1 0 c d (by simpa using hd)

private theorem changeBasis_lowerTri_α₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (lowerTri c d hd)).α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ := by
  rw [lowerTri, changeBasis_gl2Mk_α₁]
  field_simp [hd]
  ring

private theorem changeBasis_lowerTri_α₂ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (lowerTri c d hd)).α₂ = d * (M.α₂ + c * M.α₄) := by
  rw [lowerTri, changeBasis_gl2Mk_α₂]
  field_simp [hd]
  ring

private theorem changeBasis_lowerTri_α₄ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (lowerTri c d hd)).α₄ = d ^ 2 * M.α₄ := by
  rw [lowerTri, changeBasis_gl2Mk_α₄]
  field_simp [hd]
  ring

private theorem changeBasis_lowerTri_β₁ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (lowerTri c d hd)).β₁ =
      (-c * (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) +
        (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄)) * d⁻¹ := by
  rw [lowerTri, changeBasis_gl2Mk_β₁]
  simp only [one_mul, mul_one, zero_mul, sub_zero]
  ring

private theorem changeBasis_lowerTri_β₂ (M : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    (M.changeBasis (lowerTri c d hd)).β₂ = -c * (M.α₂ + c * M.α₄) + (M.β₂ + c * M.β₄) := by
  rw [lowerTri, changeBasis_gl2Mk_β₂]
  field_simp [hd]
  ring

private theorem stratumIIa_entries {M : StructMatrix F}
    (hl2 : M.leftTrace₂ = 0) (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0) :
    M.α₃ = M.α₂ ∧ M.β₃ = 1 - M.α₁ ∧ M.β₄ = -M.α₂ := by
  rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  exact ⟨by linear_combination hl2 - hr2, by linear_combination hr1, by linear_combination hr2⟩

private theorem stratumIIb_entries (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    M.α₃ = M.α₂ ∧ M.β₂ = 1 - M.α₁ ∧ M.β₃ = M.α₁ ∧ M.β₄ = M.α₂ := by
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  exact ⟨by linear_combination hl2 - hr2, by linear_combination hl1,
    by linear_combination hr1 - M.α₁ * h2, by linear_combination hr2 - M.α₂ * h2⟩

private theorem stratumIII_entries (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    M.α₃ = M.α₂ ∧ M.β₂ = M.α₁ ∧ M.β₃ = M.α₁ ∧ M.β₄ = M.α₂ := by
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  exact ⟨by linear_combination hl2 - hr2, by linear_combination hl1 - M.α₁ * h2,
    by linear_combination hr1 - M.α₁ * h2, by linear_combination hr2 - M.α₂ * h2⟩

end Helpers

/-! ### Stratum I (`M.traceDet ≠ 0`) -/

section StratumI

variable {F : Type*} [Field F]

/-- Over any field `F`, every structure matrix `M` with nonzero trace determinant (`M.traceDet ≠ 0`)
is `GL₂(F)`-equivalent to a canonical form `mscA1 α₁ α₂ α₄ β₁`. -/
private theorem exists_changeBasis_mscA1_of_traceDet_ne_zero (M : StructMatrix F)
    (hdet : M.traceDet ≠ 0) :
    ∃ (α₁ α₂ α₄ β₁ : F) (g : GL (Fin 2) F), M.changeBasis g = mscA1 α₁ α₂ α₄ β₁ := by
  set Δ := M.traceDet
  have hΔ : Δ ≠ 0 := hdet
  have hgdet : (-M.leftTrace₂ * Δ⁻¹) * (-M.rightTrace₁ * Δ⁻¹) -
      (M.rightTrace₂ * Δ⁻¹) * (M.leftTrace₁ * Δ⁻¹) ≠ 0 := by
    have hcalc : (-M.leftTrace₂ * Δ⁻¹) * (-M.rightTrace₁ * Δ⁻¹) -
        (M.rightTrace₂ * Δ⁻¹) * (M.leftTrace₁ * Δ⁻¹) = -Δ⁻¹ := by
      have hΔ_eq : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = Δ :=
        M.traceDet_def.symm
      field_simp [hΔ]
      linear_combination -hΔ_eq
    rw [hcalc]
    exact neg_ne_zero.mpr (inv_ne_zero hΔ)
  let g := gl2Mk (-M.leftTrace₂ * Δ⁻¹) (M.rightTrace₂ * Δ⁻¹)
    (M.leftTrace₁ * Δ⁻¹) (-M.rightTrace₁ * Δ⁻¹) hgdet
  have hΔ_eq : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = Δ :=
    M.traceDet_def.symm
  have hl1 : (M.changeBasis g).leftTrace₁ = 0 := by
    rw [leftTrace₁_changeBasis]; simp only [g, gl2Mk_0_0, gl2Mk_1_0]; ring
  have hl2 : (M.changeBasis g).leftTrace₂ = 1 := by
    rw [leftTrace₂_changeBasis]; simp only [g, gl2Mk_0_1, gl2Mk_1_1]
    field_simp [hΔ]; linear_combination hΔ_eq
  have hr1 : (M.changeBasis g).rightTrace₁ = 1 := by
    rw [rightTrace₁_changeBasis]; simp only [g, gl2Mk_0_0, gl2Mk_1_0]
    field_simp [hΔ]; linear_combination hΔ_eq
  have hr2 : (M.changeBasis g).rightTrace₂ = 0 := by
    rw [rightTrace₂_changeBasis]; simp only [g, gl2Mk_0_1, gl2Mk_1_1]; ring
  refine ⟨(M.changeBasis g).α₁, (M.changeBasis g).α₂, (M.changeBasis g).α₄,
    (M.changeBasis g).β₁, g, ?_⟩
  rw [leftTrace₁_def] at hl1; rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1; rw [rightTrace₂_def] at hr2
  ext
  · rfl
  · rfl
  · simp only [mscA1_α₃]; linear_combination hl2 - hr2
  · rfl
  · rfl
  · simp only [mscA1_β₂]; linear_combination hl1
  · simp only [mscA1_β₃]; linear_combination hr1
  · simp only [mscA1_β₄]; linear_combination hr2

end StratumI

/-! ### Stratum II in characteristic `2` (`mscA3Char2` normalization) -/

section StratumII

variable {F : Type*} [Field F]

/-- Over a field `F` with `(2 : F) = 0`, if `M` satisfies `M.α₃ = M.α₂` and `M.α₄ = 0`, then every
lower-triangular basis change `gl2Mk 1 0 c d` preserves `α₁`. Consequently, in characteristic `2`,
the canonical family `mscA3Char2` retains `α₁` as an invariant parameter while normalizing
`β₁ = 0`. -/
theorem changeBasis_lowerTri_α₁_eq_of_two_eq_zero (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hα₃ : M.α₃ = M.α₂) (hα₄ : M.α₄ = 0) (c d : F) (hdet : (1 : F) * d - 0 * c ≠ 0) :
    (M.changeBasis (gl2Mk 1 0 c d hdet)).α₁ = M.α₁ := by
  have hd : d ≠ 0 := by simpa using hdet
  have h := changeBasis_lowerTri_α₁ M c d hd
  rw [lowerTri] at h
  rw [h, hα₃, hα₄]
  linear_combination c * M.α₂ * h2

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, every normalized Stratum-II structure
matrix `M` with `α₃ = α₂ ≠ 0`, `α₄ = 0`, `β₃ = 1 - α₁`, and `β₄ = -α₂` (including the scaled
branch `α₂ = α₃ = β₄ = 1`, `α₄ = 0`) lies in the `GL₂(F)`-orbit of `mscA3Char2 p.1 p.2` for a
unique parameter pair `p = (α₁, β₂) ∈ F × F`. -/
theorem existsUnique_mscA3Char2_of_stratumII_alpha4_eq_zero (hF : IsQuadClosedField F)
    (h2 : (2 : F) = 0) {M : StructMatrix F} (hα₃ : M.α₃ = M.α₂) (hα₄ : M.α₄ = 0)
    (hα₂ : M.α₂ ≠ 0) (hβ₃ : M.β₃ = 1 - M.α₁) (hβ₄ : M.β₄ = -M.α₂) :
    ∃! p : F × F, ∃ g : GL (Fin 2) F, M.changeBasis g = mscA3Char2 p.1 p.2 := by
  obtain ⟨c, hc⟩ := hF (-M.α₂) (M.β₂ + 1) M.β₁ (neg_ne_zero.mpr hα₂)
  have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
  let g := lowerTri c M.α₂⁻¹ hd
  have hl2 : (M.changeBasis g).leftTrace₂ = 0 := by
    rw [leftTrace₂_changeBasis, leftTrace₂_def, hα₃, hβ₄]; simp [g, lowerTri]
  have hr1 : (M.changeBasis g).rightTrace₁ = 1 := by
    rw [rightTrace₁_changeBasis, rightTrace₁_def, rightTrace₂_def, hβ₃, hβ₄]
    simp [g, lowerTri]
  have hr2 : (M.changeBasis g).rightTrace₂ = 0 := by
    rw [rightTrace₂_changeBasis, rightTrace₂_def, hβ₄]; simp [g, lowerTri]
  obtain ⟨h3', hb3', hb4'⟩ := stratumIIa_entries hl2 hr1 hr2
  have h1' : (M.changeBasis g).α₁ = M.α₁ := by
    rw [changeBasis_lowerTri_α₁, hα₃, hα₄]; linear_combination c * M.α₂ * h2
  have h2' : (M.changeBasis g).α₂ = 1 := by
    rw [changeBasis_lowerTri_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂]
  have h4' : (M.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
  have hb1' : (M.changeBasis g).β₁ = 0 := by
    rw [changeBasis_lowerTri_β₁, hα₃, hα₄, hβ₃, hβ₄]
    have hnum : -c * (M.α₁ + c * (M.α₂ + M.α₂) + c ^ 2 * 0) +
        (M.β₁ + c * (M.β₂ + (1 - M.α₁)) + c ^ 2 * -M.α₂) = 0 := by
      linear_combination hc - (c ^ 2 * M.α₂ + c * M.α₁) * h2
    rw [hnum, zero_mul]
  have hb2' : (M.changeBasis g).β₂ = M.β₂ := by
    rw [changeBasis_lowerTri_β₂, hα₄, hβ₄]; linear_combination -c * M.α₂ * h2
  have hG : M.changeBasis g = mscA3Char2 M.α₁ M.β₂ := by
    ext
    · exact h1'
    · exact h2'
    · rw [h3', h2']; rfl
    · exact h4'
    · exact hb1'
    · exact hb2'
    · rw [hb3', h1']; rfl
    · rw [hb4', h2']; simp only [mscA3Char2_β₄]; linear_combination -h2
  refine ⟨(M.α₁, M.β₂), ⟨g, hG⟩, fun ⟨a, b⟩ ⟨g', hg'⟩ ↦ ?_⟩
  have horb : Nonempty ((CanonicalFormCharTwo.a3 a b).toStructMatrix.Alg ≃ₙₐ[F]
      (CanonicalFormCharTwo.a3 M.α₁ M.β₂).toStructMatrix.Alg) := by
    rw [CanonicalFormCharTwo.toStructMatrix_a3, CanonicalFormCharTwo.toStructMatrix_a3,
      nonempty_algEquiv_iff_exists_changeBasis]
    refine ⟨g'⁻¹ * g, ?_⟩
    rw [← hg', changeBasis_mul, mul_inv_cancel_left, hG]
  have heq := (CanonicalFormCharTwo.nonempty_algEquiv_iff_eq h2 _ _).mp horb
  injection heq with ha hb
  exact Prod.ext ha hb

private theorem normalize_stratumIIa (M : StructMatrix F) (hdet : M.traceDet = 0)
    (hr : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0) :
    ∃ g : GL (Fin 2) F,
      (M.changeBasis g).rightTrace₁ = 1 ∧ (M.changeBasis g).rightTrace₂ = 0 ∧
        (M.changeBasis g).leftTrace₂ = 0 := by
  have hdet' : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = 0 :=
    M.traceDet_def ▸ hdet
  by_cases hr1 : M.rightTrace₁ ≠ 0
  · let g := gl2Mk M.rightTrace₁⁻¹ (-M.rightTrace₂) 0 M.rightTrace₁
      (by simp [inv_mul_cancel₀ hr1])
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [rightTrace₁_changeBasis]; simp [g, inv_mul_cancel₀ hr1]
    · rw [rightTrace₂_changeBasis]; simp [g]; ring
    · rw [leftTrace₂_changeBasis]; simp [g]; linear_combination -hdet'
  · push Not at hr1
    have hr2 : M.rightTrace₂ ≠ 0 := hr.resolve_left (not_not.mpr hr1)
    have hl1 : M.leftTrace₁ = 0 :=
      (mul_eq_zero.mp (by linear_combination hdet' + M.leftTrace₂ * hr1)).resolve_right hr2
    let g := gl2Mk 0 1 M.rightTrace₂⁻¹ 0 (by simp [inv_ne_zero hr2])
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [rightTrace₁_changeBasis]; simp [g, inv_mul_cancel₀ hr2]
    · rw [rightTrace₂_changeBasis]; simp [g, hr1]
    · rw [leftTrace₂_changeBasis]; simp [g, hl1]

private theorem normalize_stratumIIb (M : StructMatrix F)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (hl : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0) :
    ∃ g : GL (Fin 2) F,
      (M.changeBasis g).leftTrace₁ = 1 ∧ (M.changeBasis g).leftTrace₂ = 0 ∧
        (M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0 := by
  by_cases hl1 : M.leftTrace₁ ≠ 0
  · let g := gl2Mk M.leftTrace₁⁻¹ (-M.leftTrace₂) 0 M.leftTrace₁
      (by simp [inv_mul_cancel₀ hl1])
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [leftTrace₁_changeBasis]; simp [g, inv_mul_cancel₀ hl1]
    · rw [leftTrace₂_changeBasis]; simp [g]; ring
    · rw [rightTrace₁_changeBasis]; simp [g, hr1, hr2]
    · rw [rightTrace₂_changeBasis]; simp [g, hr1, hr2]
  · push Not at hl1
    have hl2 : M.leftTrace₂ ≠ 0 := hl.resolve_left (not_not.mpr hl1)
    let g := gl2Mk 0 1 M.leftTrace₂⁻¹ 0 (by simp [inv_ne_zero hl2])
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [leftTrace₁_changeBasis]; simp [g, inv_mul_cancel₀ hl2]
    · rw [leftTrace₂_changeBasis]; simp [g, hl1]
    · rw [rightTrace₁_changeBasis]; simp [g, hr1, hr2]
    · rw [rightTrace₂_changeBasis]; simp [g, hr1, hr2]

private theorem reduce_stratumIIa_normalized (hF : IsQuadClosedField F) (h2 : (2 : F) = 0)
    {N : StructMatrix F} (hl2 : N.leftTrace₂ = 0) (hr1 : N.rightTrace₁ = 1)
    (hr2 : N.rightTrace₂ = 0) :
    ∃ (c : CanonicalFormCharTwo F) (g : GL (Fin 2) F), N.changeBasis g = c.toStructMatrix := by
  obtain ⟨hα₃, hβ₃, hβ₄⟩ := stratumIIa_entries hl2 hr1 hr2
  have htr : ∀ (c d : F) (hd : d ≠ 0),
      (N.changeBasis (lowerTri c d hd)).leftTrace₂ = 0 ∧
      (N.changeBasis (lowerTri c d hd)).rightTrace₁ = 1 ∧
      (N.changeBasis (lowerTri c d hd)).rightTrace₂ = 0 := fun c d hd ↦
    ⟨by rw [leftTrace₂_changeBasis]; simp [lowerTri, hl2],
     by rw [rightTrace₁_changeBasis]; simp [lowerTri, hr1, hr2],
     by rw [rightTrace₂_changeBasis]; simp [lowerTri, hr2]⟩
  by_cases hα₄ : N.α₄ ≠ 0
  · obtain ⟨d, hd2⟩ := hF.exists_sq_eq N.α₄⁻¹
    have hd : d ≠ 0 := fun h0 ↦ inv_ne_zero hα₄ (by rw [← hd2, h0]; norm_num)
    let g := lowerTri (-N.α₂ * N.α₄⁻¹) d hd
    obtain ⟨hl2', hr1', hr2'⟩ := htr (-N.α₂ * N.α₄⁻¹) d hd
    obtain ⟨h3', hb3', hb4'⟩ := stratumIIa_entries hl2' hr1' hr2'
    have h2' : (N.changeBasis g).α₂ = 0 := by
      rw [changeBasis_lowerTri_α₂]
      have : N.α₂ + -N.α₂ * N.α₄⁻¹ * N.α₄ = 0 := by rw [mul_assoc, inv_mul_cancel₀ hα₄]; ring
      rw [this, mul_zero]
    have h4' : (N.changeBasis g).α₄ = 1 := by
      rw [changeBasis_lowerTri_α₄, hd2, inv_mul_cancel₀ hα₄]
    refine ⟨.a2 (N.changeBasis g).α₁ (N.changeBasis g).β₁ (N.changeBasis g).β₂, g, ?_⟩
    ext
    · rfl
    · exact h2'
    · rw [h3', h2']; rfl
    · exact h4'
    · rfl
    · rfl
    · exact hb3'
    · rw [hb4', h2', neg_zero]; rfl
  · push Not at hα₄
    by_cases hα₂ : N.α₂ ≠ 0
    · obtain ⟨⟨a, b⟩, ⟨g, hg⟩, _⟩ :=
        existsUnique_mscA3Char2_of_stratumII_alpha4_eq_zero hF h2 hα₃ hα₄ hα₂ hβ₃ hβ₄
      exact ⟨.a3 a b, g, hg⟩
    · push Not at hα₂
      have hα₃0 : N.α₃ = 0 := by rw [hα₃, hα₂]
      have hβ₄0 : N.β₄ = 0 := by rw [hβ₄, hα₂, neg_zero]
      by_cases hβ₁ : N.β₁ = 0
      · refine ⟨.a4 N.α₁ N.β₂, 1, ?_⟩
        rw [changeBasis_one]
        ext <;> simp [hα₂, hα₃0, hα₄, hβ₁, hβ₃, hβ₄0]
      · by_cases hβ₂ : N.β₂ + 1 ≠ 0
        · let g := lowerTri (-N.β₁ * (N.β₂ + 1)⁻¹) 1 one_ne_zero
          obtain ⟨hl2', hr1', hr2'⟩ := htr (-N.β₁ * (N.β₂ + 1)⁻¹) 1 one_ne_zero
          obtain ⟨h3', hb3', hb4'⟩ := stratumIIa_entries hl2' hr1' hr2'
          have h1' : (N.changeBasis g).α₁ = N.α₁ := by
            rw [changeBasis_lowerTri_α₁, hα₂, hα₃0, hα₄]; ring
          have h2' : (N.changeBasis g).α₂ = 0 := by
            rw [changeBasis_lowerTri_α₂, hα₂, hα₄]; ring
          have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
          have hb2' : (N.changeBasis g).β₂ = N.β₂ := by
            rw [changeBasis_lowerTri_β₂, hα₂, hα₄, hβ₄0]; ring
          have hb1' : (N.changeBasis g).β₁ = 0 := by
            rw [changeBasis_lowerTri_β₁, hα₂, hα₃0, hα₄, hβ₃, hβ₄0, inv_one, mul_one]
            have hinv : (N.β₂ + 1)⁻¹ * (N.β₂ + 1) = 1 := inv_mul_cancel₀ hβ₂
            linear_combination -N.β₁ * hinv + N.β₁ * (N.β₂ + 1)⁻¹ * N.α₁ * h2
          refine ⟨.a4 N.α₁ N.β₂, g, ?_⟩
          ext
          · exact h1'
          · exact h2'
          · rw [h3', h2']; rfl
          · exact h4'
          · exact hb1'
          · exact hb2'
          · rw [hb3', h1']; rfl
          · rw [hb4', h2', neg_zero]; rfl
        · push Not at hβ₂
          have hβ₂1 : N.β₂ = 1 := by linear_combination hβ₂ - h2
          let g := lowerTri 0 N.β₁ hβ₁
          obtain ⟨hl2', hr1', hr2'⟩ := htr 0 N.β₁ hβ₁
          obtain ⟨h3', hb3', hb4'⟩ := stratumIIa_entries hl2' hr1' hr2'
          have h1' : (N.changeBasis g).α₁ = N.α₁ := by rw [changeBasis_lowerTri_α₁]; ring
          have h2' : (N.changeBasis g).α₂ = 0 := by rw [changeBasis_lowerTri_α₂, hα₂, hα₄]; ring
          have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
          have hb1' : (N.changeBasis g).β₁ = 1 := by
            rw [changeBasis_lowerTri_β₁]; simp [mul_inv_cancel₀ hβ₁]
          have hb2' : (N.changeBasis g).β₂ = 1 := by
            rw [changeBasis_lowerTri_β₂, hβ₂1]; ring
          refine ⟨.a5 N.α₁, g, ?_⟩
          ext
          · exact h1'
          · exact h2'
          · rw [h3', h2']; rfl
          · exact h4'
          · exact hb1'
          · exact hb2'
          · rw [hb3', h1']; rfl
          · rw [hb4', h2', neg_zero]; rfl

private theorem reduce_stratumIIb_normalized (hF : IsQuadClosedField F) (h2 : (2 : F) = 0)
    {N : StructMatrix F} (hl1 : N.leftTrace₁ = 1) (hl2 : N.leftTrace₂ = 0)
    (hr1 : N.rightTrace₁ = 0) (hr2 : N.rightTrace₂ = 0) :
    ∃ (c : CanonicalFormCharTwo F) (g : GL (Fin 2) F), N.changeBasis g = c.toStructMatrix := by
  obtain ⟨hα₃, hβ₂, hβ₃, hβ₄⟩ := stratumIIb_entries h2 hl1 hl2 hr1 hr2
  have htr : ∀ (c d : F) (hd : d ≠ 0),
      (N.changeBasis (lowerTri c d hd)).leftTrace₁ = 1 ∧
      (N.changeBasis (lowerTri c d hd)).leftTrace₂ = 0 ∧
      (N.changeBasis (lowerTri c d hd)).rightTrace₁ = 0 ∧
      (N.changeBasis (lowerTri c d hd)).rightTrace₂ = 0 := fun c d hd ↦
    ⟨by rw [leftTrace₁_changeBasis]; simp [lowerTri, hl1, hl2],
     by rw [leftTrace₂_changeBasis]; simp [lowerTri, hl2],
     by rw [rightTrace₁_changeBasis]; simp [lowerTri, hr1, hr2],
     by rw [rightTrace₂_changeBasis]; simp [lowerTri, hr2]⟩
  by_cases hα₄ : N.α₄ ≠ 0
  · obtain ⟨d, hd2⟩ := hF.exists_sq_eq N.α₄⁻¹
    have hd : d ≠ 0 := fun h0 ↦ inv_ne_zero hα₄ (by rw [← hd2, h0]; norm_num)
    let g := lowerTri (-N.α₂ * N.α₄⁻¹) d hd
    obtain ⟨hl1', hl2', hr1', hr2'⟩ := htr (-N.α₂ * N.α₄⁻¹) d hd
    obtain ⟨h3', hb2', hb3', hb4'⟩ := stratumIIb_entries h2 hl1' hl2' hr1' hr2'
    have h2' : (N.changeBasis g).α₂ = 0 := by
      rw [changeBasis_lowerTri_α₂]
      have : N.α₂ + -N.α₂ * N.α₄⁻¹ * N.α₄ = 0 := by rw [mul_assoc, inv_mul_cancel₀ hα₄]; ring
      rw [this, mul_zero]
    have h4' : (N.changeBasis g).α₄ = 1 := by
      rw [changeBasis_lowerTri_α₄, hd2, inv_mul_cancel₀ hα₄]
    refine ⟨.a6 (N.changeBasis g).α₁ (N.changeBasis g).β₁, g, ?_⟩
    ext
    · rfl
    · exact h2'
    · rw [h3', h2']; rfl
    · exact h4'
    · rfl
    · exact hb2'
    · exact hb3'
    · rw [hb4', h2']; rfl
  · push Not at hα₄
    by_cases hα₂ : N.α₂ ≠ 0
    · obtain ⟨c, hc⟩ := hF N.α₂ (1 - N.α₁) N.β₁ hα₂
      have hd : N.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      let g := lowerTri c N.α₂⁻¹ hd
      obtain ⟨hl1', hl2', hr1', hr2'⟩ := htr c N.α₂⁻¹ hd
      obtain ⟨h3', hb2', hb3', hb4'⟩ := stratumIIb_entries h2 hl1' hl2' hr1' hr2'
      have h1' : (N.changeBasis g).α₁ = N.α₁ := by
        rw [changeBasis_lowerTri_α₁, hα₃, hα₄]; linear_combination c * N.α₂ * h2
      have h2' : (N.changeBasis g).α₂ = 1 := by
        rw [changeBasis_lowerTri_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂]
      have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
      have hb1' : (N.changeBasis g).β₁ = 0 := by
        rw [changeBasis_lowerTri_β₁, hα₃, hα₄, hβ₂, hβ₃, hβ₄]
        have hnum : -c * (N.α₁ + c * (N.α₂ + N.α₂) + c ^ 2 * 0) +
            (N.β₁ + c * (1 - N.α₁ + N.α₁) + c ^ 2 * N.α₂) = 0 := by
          linear_combination hc - c ^ 2 * N.α₂ * h2
        rw [hnum, zero_mul]
      refine ⟨.a7 N.α₁, g, ?_⟩
      ext
      · exact h1'
      · exact h2'
      · rw [h3', h2']; rfl
      · exact h4'
      · exact hb1'
      · rw [hb2', h1']; rfl
      · rw [hb3', h1']; rfl
      · rw [hb4', h2']; rfl
    · push Not at hα₂
      have hα₃0 : N.α₃ = 0 := by rw [hα₃, hα₂]
      have hβ₄0 : N.β₄ = 0 := by rw [hβ₄, hα₂]
      by_cases hβ₁ : N.β₁ = 0
      · refine ⟨.a8 N.α₁, 1, ?_⟩
        rw [changeBasis_one]
        ext <;> simp [hα₂, hα₃0, hα₄, hβ₁, hβ₂, hβ₃, hβ₄0]
      · by_cases hα₁ : 1 - N.α₁ ≠ 0
        · let g := lowerTri (-N.β₁ * (1 - N.α₁)⁻¹) 1 one_ne_zero
          obtain ⟨hl1', hl2', hr1', hr2'⟩ := htr (-N.β₁ * (1 - N.α₁)⁻¹) 1 one_ne_zero
          obtain ⟨h3', hb2', hb3', hb4'⟩ := stratumIIb_entries h2 hl1' hl2' hr1' hr2'
          have h1' : (N.changeBasis g).α₁ = N.α₁ := by
            rw [changeBasis_lowerTri_α₁, hα₂, hα₃0, hα₄]; ring
          have h2' : (N.changeBasis g).α₂ = 0 := by
            rw [changeBasis_lowerTri_α₂, hα₂, hα₄]; ring
          have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
          have hb1' : (N.changeBasis g).β₁ = 0 := by
            rw [changeBasis_lowerTri_β₁, hα₂, hα₃0, hα₄, hβ₂, hβ₃, hβ₄0, inv_one, mul_one]
            field_simp [hα₁]
            ring
          refine ⟨.a8 N.α₁, g, ?_⟩
          ext
          · exact h1'
          · exact h2'
          · rw [h3', h2']; rfl
          · exact h4'
          · exact hb1'
          · rw [hb2', h1']; rfl
          · rw [hb3', h1']; rfl
          · rw [hb4', h2']; rfl
        · push Not at hα₁
          have hα₁1 : N.α₁ = 1 := by linear_combination -hα₁
          let g := lowerTri 0 N.β₁ hβ₁
          obtain ⟨hl1', hl2', hr1', hr2'⟩ := htr 0 N.β₁ hβ₁
          obtain ⟨h3', hb2', hb3', hb4'⟩ := stratumIIb_entries h2 hl1' hl2' hr1' hr2'
          have h1' : (N.changeBasis g).α₁ = 1 := by rw [changeBasis_lowerTri_α₁, hα₁1]; ring
          have h2' : (N.changeBasis g).α₂ = 0 := by rw [changeBasis_lowerTri_α₂, hα₂, hα₄]; ring
          have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
          have hb1' : (N.changeBasis g).β₁ = 1 := by
            rw [changeBasis_lowerTri_β₁]; simp [mul_inv_cancel₀ hβ₁]
          refine ⟨.a9, g, ?_⟩
          ext
          · exact h1'
          · exact h2'
          · rw [h3', h2']; rfl
          · exact h4'
          · exact hb1'
          · rw [hb2', h1']; simp
          · rw [hb3', h1']; rfl
          · rw [hb4', h2']; rfl

end StratumII

/-! ### Stratum III in characteristic `2` (all four traces zero) -/

section StratumIII

variable {F : Type*} [Field F]

private theorem exists_changeBasis_alpha4_eq_zero_of_stratumIII (hF : IsCubicClosedField F)
    (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).α₄ = 0 := by
  by_cases hα₄ : M.α₄ = 0
  · exact ⟨1, by rw [changeBasis_one, hα₄]⟩
  · obtain ⟨hα₃, hβ₂, hβ₃, hβ₄⟩ := stratumIII_entries h2 hl1 hl2 hr1 hr2
    obtain ⟨y, hy⟩ := hF M.α₄ M.α₂ M.α₁ M.β₁ hα₄
    let g := gl2Mk 0 1 1 y (by simp)
    refine ⟨g, ?_⟩
    rw [changeBasis_gl2Mk_α₄, hα₃, hβ₂, hβ₃, hβ₄]
    have hnum : y * (M.α₁ * 1 * 1 + M.α₂ * 1 * y + M.α₂ * y * 1 + M.α₄ * y * y) -
        1 * (M.β₁ * 1 * 1 + M.α₁ * 1 * y + M.α₁ * y * 1 + M.α₂ * y * y) = 0 := by
      linear_combination hy - (M.α₁ * y + M.β₁) * h2
    rw [hnum, zero_mul]

private theorem reduce_stratumIII_alpha4_eq_zero (hF : IsQuadClosedField F) (h2 : (2 : F) = 0)
    {N : StructMatrix F} (hl1 : N.leftTrace₁ = 0) (hl2 : N.leftTrace₂ = 0)
    (hr1 : N.rightTrace₁ = 0) (hr2 : N.rightTrace₂ = 0)
    (hα₄ : N.α₄ = 0) (hmul : NonAssocAlgebra.IsNonZeroMul N.Alg) :
    ∃ (c : CanonicalFormCharTwo F) (g : GL (Fin 2) F), N.changeBasis g = c.toStructMatrix := by
  obtain ⟨hα₃, hβ₂, hβ₃, hβ₄⟩ := stratumIII_entries h2 hl1 hl2 hr1 hr2
  have htr : ∀ g : GL (Fin 2) F,
      (N.changeBasis g).α₃ = (N.changeBasis g).α₂ ∧
      (N.changeBasis g).β₂ = (N.changeBasis g).α₁ ∧
      (N.changeBasis g).β₃ = (N.changeBasis g).α₁ ∧
      (N.changeBasis g).β₄ = (N.changeBasis g).α₂ := fun g ↦ by
    obtain ⟨h1, h2', h3, h4⟩ :=
      (traces_eq_zero_iff_of_changeBasis N g).mpr ⟨hl1, hl2, hr1, hr2⟩
    exact stratumIII_entries h2 h1 h2' h3 h4
  by_cases hα₂ : N.α₂ ≠ 0
  · by_cases hα₁ : N.α₁ ≠ 0
    · obtain ⟨c, hc⟩ := hF N.α₂ 1 ((N.α₁⁻¹) ^ 2 * N.β₁) hα₂
      have hdet : N.α₁⁻¹ * N.α₂⁻¹ - 0 * c ≠ 0 := by
        simp [mul_ne_zero (inv_ne_zero hα₁) (inv_ne_zero hα₂)]
      let g := gl2Mk N.α₁⁻¹ 0 c N.α₂⁻¹ hdet
      obtain ⟨h3', hb2', hb3', hb4'⟩ := htr g
      have h1' : (N.changeBasis g).α₁ = 1 := by
        rw [changeBasis_gl2Mk_α₁, hα₃, hα₄]
        field_simp [hα₁, hα₂]
        linear_combination c * N.α₂ * N.α₁ * h2
      have h2' : (N.changeBasis g).α₂ = 1 := by
        rw [changeBasis_gl2Mk_α₂, hα₃, hα₄]
        field_simp [hα₁, hα₂]
        ring
      have h4' : (N.changeBasis g).α₄ = 0 := by
        rw [changeBasis_gl2Mk_α₄, hα₄]; ring
      have hb1' : (N.changeBasis g).β₁ = 0 := by
        rw [changeBasis_gl2Mk_β₁, hα₃, hα₄, hβ₂, hβ₃, hβ₄]
        have hnum : -c * (N.α₁ * N.α₁⁻¹ * N.α₁⁻¹ + N.α₂ * N.α₁⁻¹ * c + N.α₂ * c * N.α₁⁻¹ +
              0 * c * c) +
            N.α₁⁻¹ * (N.β₁ * N.α₁⁻¹ * N.α₁⁻¹ + N.α₁ * N.α₁⁻¹ * c + N.α₁ * c * N.α₁⁻¹ +
              N.α₂ * c * c) = 0 := by
          have hhc : N.α₁⁻¹ * (N.α₂ * c ^ 2 + 1 * c + (N.α₁⁻¹) ^ 2 * N.β₁) = 0 := by
            rw [hc, mul_zero]
          have hinv : N.α₁ * N.α₁⁻¹ = 1 := mul_inv_cancel₀ hα₁
          linear_combination hhc + c * N.α₁⁻¹ * hinv - N.α₂ * c ^ 2 * N.α₁⁻¹ * h2
        rw [hnum, zero_mul]
      refine ⟨.a11, g, ?_⟩
      ext
      · exact h1'
      · exact h2'
      · rw [h3', h2']; rfl
      · exact h4'
      · exact hb1'
      · rw [hb2', h1']; rfl
      · rw [hb3', h1']; rfl
      · rw [hb4', h2']; rfl
    · push Not at hα₁
      obtain ⟨c, hc⟩ := hF N.α₂ 0 N.β₁ hα₂
      let g := lowerTri c N.α₂⁻¹ (inv_ne_zero hα₂)
      obtain ⟨h3', hb2', hb3', hb4'⟩ := htr g
      have h1' : (N.changeBasis g).α₁ = 0 := by
        rw [changeBasis_lowerTri_α₁, hα₁, hα₃, hα₄]; linear_combination c * N.α₂ * h2
      have h2' : (N.changeBasis g).α₂ = 1 := by
        rw [changeBasis_lowerTri_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂]
      have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
      have hb1' : (N.changeBasis g).β₁ = 0 := by
        rw [changeBasis_lowerTri_β₁, hα₃, hα₄, hβ₂, hβ₃, hβ₄, hα₁]
        have hnum : -c * (0 + c * (N.α₂ + N.α₂) + c ^ 2 * 0) +
            (N.β₁ + c * (0 + 0) + c ^ 2 * N.α₂) = 0 := by
          linear_combination hc - c ^ 2 * N.α₂ * h2
        rw [hnum, zero_mul]
      refine ⟨.a10, g, ?_⟩
      ext
      · exact h1'
      · exact h2'
      · rw [h3', h2']; rfl
      · exact h4'
      · exact hb1'
      · rw [hb2', h1']; rfl
      · rw [hb3', h1']; rfl
      · rw [hb4', h2']; rfl
  · push Not at hα₂
    have hα₃0 : N.α₃ = 0 := by rw [hα₃, hα₂]
    have hβ₄0 : N.β₄ = 0 := by rw [hβ₄, hα₂]
    by_cases hα₁ : N.α₁ ≠ 0
    · have hdet : (0 : F) * (N.β₁ * (N.α₁⁻¹) ^ 2) - N.α₁⁻¹ * 1 ≠ 0 := by
        simp [inv_ne_zero hα₁]
      let g := gl2Mk 0 N.α₁⁻¹ 1 (N.β₁ * (N.α₁⁻¹) ^ 2) hdet
      obtain ⟨h3', hb2', hb3', hb4'⟩ := htr g
      have h1' : (N.changeBasis g).α₁ = 0 := by
        rw [changeBasis_gl2Mk_α₁, hα₂, hα₃0, hα₄, hβ₄0]; ring
      have h2' : (N.changeBasis g).α₂ = 1 := by
        rw [changeBasis_gl2Mk_α₂, hα₂, hα₃0, hα₄, hβ₃, hβ₄0]
        field_simp [hα₁]
        ring
      have h4' : (N.changeBasis g).α₄ = 0 := by
        rw [changeBasis_gl2Mk_α₄, hα₂, hα₃0, hα₄, hβ₂, hβ₃, hβ₄0]
        field_simp [hα₁]
        linear_combination -N.β₁ * N.α₁ ^ 3 * h2
      have hb1' : (N.changeBasis g).β₁ = 0 := by
        rw [changeBasis_gl2Mk_β₁, hα₂, hα₃0, hα₄, hβ₄0]; ring
      refine ⟨.a10, g, ?_⟩
      ext
      · exact h1'
      · exact h2'
      · rw [h3', h2']; rfl
      · exact h4'
      · exact hb1'
      · rw [hb2', h1']; rfl
      · rw [hb3', h1']; rfl
      · rw [hb4', h2']; rfl
    · push Not at hα₁
      have hβ₂0 : N.β₂ = 0 := by rw [hβ₂, hα₁]
      have hβ₃0 : N.β₃ = 0 := by rw [hβ₃, hα₁]
      have hβ₁ : N.β₁ ≠ 0 := by
        rw [isNonZeroMul_alg_iff] at hmul
        simpa [hα₁, hα₂, hα₃0, hα₄, hβ₂0, hβ₃0, hβ₄0] using hmul
      let g := lowerTri 0 N.β₁ hβ₁
      obtain ⟨h3', hb2', hb3', hb4'⟩ := htr g
      have h1' : (N.changeBasis g).α₁ = 0 := by rw [changeBasis_lowerTri_α₁, hα₁]; ring
      have h2' : (N.changeBasis g).α₂ = 0 := by rw [changeBasis_lowerTri_α₂, hα₂, hα₄]; ring
      have h4' : (N.changeBasis g).α₄ = 0 := by rw [changeBasis_lowerTri_α₄, hα₄, mul_zero]
      have hb1' : (N.changeBasis g).β₁ = 1 := by
        rw [changeBasis_lowerTri_β₁]; simp [mul_inv_cancel₀ hβ₁]
      refine ⟨.a12, g, ?_⟩
      ext
      · exact h1'
      · exact h2'
      · rw [h3', h2']; rfl
      · exact h4'
      · exact hb1'
      · rw [hb2', h1']; rfl
      · rw [hb3', h1']; rfl
      · rw [hb4', h2']; rfl

end StratumIII

/-! ### Complete classification theorems in characteristic `2` -/

section MainTheorems

variable {F : Type*} [Field F]

/-- Over a quadratically and cubically closed field `F` of characteristic `2`, every structure
matrix `M` with nonzero multiplication is `GL₂(F)`-equivalent via `changeBasis` to
`c.toStructMatrix` for some canonical form `c : CanonicalFormCharTwo F`. -/
theorem exists_changeBasis_canonicalFormCharTwo (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0)
    (M : StructMatrix F) (hmul : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ (c : CanonicalFormCharTwo F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 α₁ α₂ α₄ β₁, g, hg⟩
  · push Not at hdet
    by_cases hr : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0
    · obtain ⟨g₁, hr1, hr2, hl2⟩ := normalize_stratumIIa M hdet hr
      obtain ⟨c, g₂, hg₂⟩ := reduce_stratumIIa_normalized hF.isQuadClosedField h2 hl2 hr1 hr2
      exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul, hg₂]⟩
    · push Not at hr
      obtain ⟨hr1, hr2⟩ := hr
      by_cases hl : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0
      · obtain ⟨g₁, hl1', hl2', hr1', hr2'⟩ := normalize_stratumIIb M hr1 hr2 hl
        obtain ⟨c, g₂, hg₂⟩ :=
          reduce_stratumIIb_normalized hF.isQuadClosedField h2 hl1' hl2' hr1' hr2'
        exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul, hg₂]⟩
      · push Not at hl
        obtain ⟨hl1, hl2⟩ := hl
        obtain ⟨g₁, hα₄⟩ :=
          exists_changeBasis_alpha4_eq_zero_of_stratumIII hF.isCubicClosedField h2 hl1 hl2 hr1 hr2
        obtain ⟨hl1', hl2', hr1', hr2'⟩ :=
          (traces_eq_zero_iff_of_changeBasis M g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
        have hmul' : NonAssocAlgebra.IsNonZeroMul (M.changeBasis g₁).Alg :=
          (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g₁)).mp hmul
        obtain ⟨c, g₂, hg₂⟩ :=
          reduce_stratumIII_alpha4_eq_zero hF.isQuadClosedField h2 hl1' hl2' hr1' hr2' hα₄ hmul'
        exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul, hg₂]⟩

/-- Over a quadratically and cubically closed field `F` of characteristic `2`, every
structure-constants algebra `M.Alg` with nonzero multiplication is isomorphic to
`c.toStructMatrix.Alg` for some canonical form `c : CanonicalFormCharTwo F`. -/
theorem exists_algEquiv_canonicalFormCharTwo (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0)
    (M : StructMatrix F) (hmul : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharTwo F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c, g, hg⟩ := exists_changeBasis_canonicalFormCharTwo hF h2 M hmul
  exact ⟨c, (nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr ⟨g, hg⟩⟩

/-- Over a quadratically and cubically closed field `F` of characteristic `2`, every
structure-constants algebra `M.Alg` with nonzero multiplication is isomorphic to
`c.toStructMatrix.Alg` for a unique canonical form `c : CanonicalFormCharTwo F`. -/
theorem existsUnique_algEquiv_canonicalFormCharTwo (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) (hmul : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃! c : CanonicalFormCharTwo F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharTwo hF h2 M hmul
  exact ⟨c, ⟨e⟩, fun c' ⟨e'⟩ ↦ CanonicalFormCharTwo.eq_of_algEquiv h2 (e'.symm.trans e)⟩

end MainTheorems

end StructMatrix

/-! ### Abstract two-dimensional classification in characteristic `2` -/

section AbstractClassification

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Ahmed–Bekbaev–Rakhimov existence theorem in characteristic `2`: over any quadratically and
cubically closed field `F` with `(2 : F) = 0`, every two-dimensional non-associative algebra `A`
with nonzero multiplication is isomorphic to `c.toStructMatrix.Alg` for some canonical form
`c : StructMatrix.CanonicalFormCharTwo F`. -/
theorem exists_algEquiv_canonicalFormCharTwo (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hmul : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormCharTwo F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨e₁⟩⟩ := exists_algEquiv_structMatrix hdim
  have hM : NonAssocAlgebra.IsNonZeroMul M.Alg := (NonAssocAlgebra.isNonZeroMul_congr e₁).mp hmul
  obtain ⟨c, ⟨e₂⟩⟩ := M.exists_algEquiv_canonicalFormCharTwo hF h2 hM
  exact ⟨c, ⟨e₁.trans e₂⟩⟩

/-- Ahmed–Bekbaev–Rakhimov existence-and-uniqueness theorem in characteristic `2`: over any
quadratically and cubically closed field `F` with `(2 : F) = 0`, every two-dimensional
non-associative algebra `A` with nonzero multiplication is isomorphic to `c.toStructMatrix.Alg`
for a unique canonical form `c : StructMatrix.CanonicalFormCharTwo F`. -/
theorem existsUnique_algEquiv_canonicalFormCharTwo (hF : IsQuadCubicClosedField F)
    (h2 : (2 : F) = 0) (hdim : Module.finrank F A = 2) (hmul : NonAssocAlgebra.IsNonZeroMul A) :
    ∃! c : StructMatrix.CanonicalFormCharTwo F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharTwo hF h2 hdim hmul
  exact ⟨c, ⟨e⟩, fun c' ⟨e'⟩ ↦
    StructMatrix.CanonicalFormCharTwo.eq_of_algEquiv h2 (e'.symm.trans e)⟩

end AbstractClassification

end TwoDimAlgebra
