module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Non-Associative Algebras in Characteristic `3`

Complete Ahmed–Bekbaev–Rakhimov classification of nontrivial two-dimensional non-associative
algebras over any quadratically and cubically closed field `F` of characteristic `3`
(`(3 : F) = 0`), establishing both existence of a canonical `GL (Fin 2) F` basis reduction and
uniqueness up to `CanonicalFormCharThree.SameClass` across all three trace strata:

- **Stratum I** (`M.traceDet ≠ 0`): reduces to `A_{1,3}(α₁, α₂, α₄, β₁)` (`mscA1`).
- **Stratum II** (`M.traceDet = 0`, nonzero trace vector):
  - nonzero right trace reduces to `A_{2,3}` (`mscA2`), `A_{3,3}` (`mscA3`), `A_{4,3}` (`mscA4`),
    or `A_{5,3}` (`mscA5Char3`);
  - zero right trace and nonzero left trace reduces to `A_{6,3}` (`mscA6`), `A_{7,3}` (`mscA7`),
    or `A_{8,3}` (`mscA8`) (with no sporadic `A_9` since `1 - 3 α₁ = 1 ≠ 0` in characteristic `3`).
- **Stratum III** (all four traces zero, nonzero multiplication): reduces to `A_{9,3}` (`mscA11`),
  `A_{10,3}` (`mscA10`), `A_{11,3}` (`mscA11Char3`), or `A_{12,3}` (`mscA12`).

## Main declarations

- `TwoDimAlgebra.StructMatrix.exists_changeBasis_canonicalFormCharThree`
- `TwoDimAlgebra.StructMatrix.exists_algEquiv_canonicalFormCharThree`
- `TwoDimAlgebra.StructMatrix.exists_algEquiv_and_sameClass_canonicalFormCharThree`
- `TwoDimAlgebra.exists_algEquiv_canonicalFormCharThree`
- `TwoDimAlgebra.exists_algEquiv_and_sameClass_canonicalFormCharThree`
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra

namespace StructMatrix

section Helpers

variable {F : Type*} [Field F]

/-- Every nonzero row vector `(v₁, v₂)` over a field can be mapped to `(1, 0)` by `GL (Fin 2) F`. -/
private theorem exists_gl2_normalize_vec {v₁ v₂ : F} (h : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ∃ g : GL (Fin 2) F, g 0 0 * v₁ + g 1 0 * v₂ = 1 ∧ g 0 1 * v₁ + g 1 1 * v₂ = 0 := by
  by_cases hv₁ : v₁ ≠ 0
  · refine ⟨gl2Mk v₁⁻¹ (-v₂) 0 v₁ (by rw [inv_mul_cancel₀ hv₁]; simp), ?_, ?_⟩
    · simp [inv_mul_cancel₀ hv₁]
    · simp; ring
  · push Not at hv₁
    have hv₂ : v₂ ≠ 0 := h.resolve_left (not_not.mpr hv₁)
    refine ⟨gl2Mk 0 1 v₂⁻¹ 0 (by simp [hv₂]), ?_, ?_⟩
    · simp [hv₁, inv_mul_cancel₀ hv₂]
    · simp [hv₁]

private theorem changeBasis_lower_α₄ (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    (M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).α₄ = d ^ 2 * M.α₄ := by
  rw [changeBasis_gl2Mk_α₄, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = d * (M.α₄ * d * d) * (d⁻¹ * d) := by ring
    _ = d ^ 2 * M.α₄ * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem changeBasis_lower_α₂ (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    (M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).α₂ = d * (M.α₂ + c * M.α₄) := by
  rw [changeBasis_gl2Mk_α₂, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = d * (M.α₂ * d + M.α₄ * c * d) * (d⁻¹ * d) := by ring
    _ = d * (M.α₂ + c * M.α₄) * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem changeBasis_lower_α₁ (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    (M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).α₁ =
      M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ := by
  rw [changeBasis_gl2Mk_α₁, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = d * (M.α₁ + M.α₂ * c + M.α₃ * c + M.α₄ * c * c) * (d⁻¹ * d) := by ring
    _ = (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem changeBasis_lower_β₂ (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    (M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).β₂ =
      -c * (M.α₂ + c * M.α₄) + (M.β₂ + c * M.β₄) := by
  rw [changeBasis_gl2Mk_β₂, show (1 : F) * d - 0 * c = d by ring]
  apply mul_right_cancel₀ hd
  calc _ = (-c * (M.α₂ * d + M.α₄ * c * d) + (M.β₂ * d + M.β₄ * c * d)) * (d⁻¹ * d) := by ring
    _ = (-c * (M.α₂ + c * M.α₄) + (M.β₂ + c * M.β₄)) * d := by rw [inv_mul_cancel₀ hd]; ring

private theorem changeBasis_lower_β₁_mul (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    d * (M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).β₁ =
      -c * (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) +
        (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄) := by
  rw [changeBasis_gl2Mk_β₁, show (1 : F) * d - 0 * c = d by ring]
  calc _ = (-c * (M.α₁ + M.α₂ * c + M.α₃ * c + M.α₄ * c * c) +
        (M.β₁ + M.β₂ * c + M.β₃ * c + M.β₄ * c * c)) * (d⁻¹ * d) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd]; ring

/-! ### Stratum I (`M.traceDet ≠ 0`) -/

private theorem exists_changeBasis_stratum1 (M : StructMatrix F) (hdet : M.traceDet ≠ 0) :
    ∃ c : CanonicalFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  set Δ := M.traceDet
  have hdet_g :
      (-M.leftTrace₂ * Δ⁻¹) * (-M.rightTrace₁ * Δ⁻¹) -
        (M.rightTrace₂ * Δ⁻¹) * (M.leftTrace₁ * Δ⁻¹) ≠ 0 := by
    have hEq :
        (-M.leftTrace₂ * Δ⁻¹) * (-M.rightTrace₁ * Δ⁻¹) -
          (M.rightTrace₂ * Δ⁻¹) * (M.leftTrace₁ * Δ⁻¹) = -Δ⁻¹ := by
      have hΔ : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = Δ := rfl
      calc _ = -((M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁) * Δ⁻¹) * Δ⁻¹ := by
            ring
        _ = -(Δ * Δ⁻¹) * Δ⁻¹ := by rw [hΔ]
        _ = -Δ⁻¹ := by rw [mul_inv_cancel₀ hdet]; ring
    rw [hEq]
    exact neg_ne_zero.mpr (inv_ne_zero hdet)
  let g : GL (Fin 2) F :=
    gl2Mk (-M.leftTrace₂ * Δ⁻¹) (M.rightTrace₂ * Δ⁻¹) (M.leftTrace₁ * Δ⁻¹) (-M.rightTrace₁ * Δ⁻¹)
      hdet_g
  set M' := M.changeBasis g
  have hΔ : M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁ = Δ := rfl
  have hl1 : M'.leftTrace₁ = 0 := by
    simp only [M', leftTrace₁_changeBasis, g, gl2Mk_0_0, gl2Mk_1_0]; ring
  have hl2 : M'.leftTrace₂ = 1 := by
    simp only [M', leftTrace₂_changeBasis, g, gl2Mk_0_1, gl2Mk_1_1]
    calc _ = (M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁) * Δ⁻¹ := by ring
      _ = Δ * Δ⁻¹ := by rw [hΔ]
      _ = 1 := mul_inv_cancel₀ hdet
  have hr1 : M'.rightTrace₁ = 1 := by
    simp only [M', rightTrace₁_changeBasis, g, gl2Mk_0_0, gl2Mk_1_0]
    calc _ = (M.leftTrace₁ * M.rightTrace₂ - M.leftTrace₂ * M.rightTrace₁) * Δ⁻¹ := by ring
      _ = Δ * Δ⁻¹ := by rw [hΔ]
      _ = 1 := mul_inv_cancel₀ hdet
  have hr2 : M'.rightTrace₂ = 0 := by
    simp only [M', rightTrace₂_changeBasis, g, gl2Mk_0_1, gl2Mk_1_1]; ring
  rw [leftTrace₁_def] at hl1; rw [leftTrace₂_def] at hl2
  rw [rightTrace₁_def] at hr1; rw [rightTrace₂_def] at hr2
  refine ⟨.a1 M'.α₁ M'.α₂ M'.α₄ M'.β₁, g, ?_⟩
  change M' = _
  ext <;> simp only [CanonicalFormCharThree.toStructMatrix_a1, mscA1_α₁, mscA1_α₂, mscA1_α₃,
    mscA1_α₄, mscA1_β₁, mscA1_β₂, mscA1_β₃, mscA1_β₄]
  · linear_combination hl2 - hr2
  · linear_combination hl1
  · linear_combination hr1
  · linear_combination hr2

/-! ### Stratum IIa (nonzero right trace, `traceDet = 0`) -/

private theorem exists_changeBasis_stratum2a_norm (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0)
    (hl2 : M.leftTrace₂ = 0) :
    ∃ c : CanonicalFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  have htr : ∀ (c : F) {d : F} (hd : d ≠ 0),
      let M' := M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))
      M'.α₃ = M'.α₂ ∧ M'.β₃ = 1 - M'.α₁ ∧ M'.β₄ = -M'.α₂ := by
    intro c d hd M'
    have hr1' : M'.rightTrace₁ = 1 := by
      simp [M', rightTrace₁_changeBasis, hr1, hr2]
    have hr2' : M'.rightTrace₂ = 0 := by
      simp [M', rightTrace₂_changeBasis, hr1, hr2]
    have hl2' : M'.leftTrace₂ = 0 := by
      simp [M', leftTrace₂_changeBasis, hl2]
    rw [rightTrace₁_def] at hr1'; rw [rightTrace₂_def] at hr2'; rw [leftTrace₂_def] at hl2'
    exact ⟨by linear_combination hl2' - hr2', by linear_combination hr1',
      by linear_combination hr2'⟩
  have hMβ₃ : M.β₃ = 1 - M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hMβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hMα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  by_cases hα₄ : M.α₄ ≠ 0
  · obtain ⟨s, hs⟩ := hF.isQuadClosedField.exists_sq_eq M.α₄⁻¹
    have hs0 : s ≠ 0 := fun h ↦ inv_ne_zero hα₄ (by rw [← hs, h]; simp)
    let g := gl2Mk 1 0 (-M.α₂ * M.α₄⁻¹) s (by simpa using hs0)
    set M' := M.changeBasis g
    obtain ⟨hα₃', hβ₃', hβ₄'⟩ : M'.α₃ = M'.α₂ ∧ M'.β₃ = 1 - M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
      htr (-M.α₂ * M.α₄⁻¹) hs0
    have hα₄' : M'.α₄ = 1 := by
      rw [show M'.α₄ = s ^ 2 * M.α₄ from changeBasis_lower_α₄ M _ hs0, hs, inv_mul_cancel₀ hα₄]
    have hα₂' : M'.α₂ = 0 := by
      rw [show M'.α₂ = s * (M.α₂ + (-M.α₂ * M.α₄⁻¹) * M.α₄) from changeBasis_lower_α₂ M _ hs0]
      rw [mul_assoc, inv_mul_cancel₀ hα₄]; ring
    refine ⟨.a2 M'.α₁ M'.β₁ M'.β₂, g, ?_⟩
    change M' = _
    ext <;> simp [hα₂', hα₃', hα₄', hβ₃', hβ₄']
  · push Not at hα₄
    by_cases hα₂ : M.α₂ ≠ 0
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      let g := gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using hd)
      set M' := M.changeBasis g
      obtain ⟨hα₃', hβ₃', hβ₄'⟩ : M'.α₃ = M'.α₂ ∧ M'.β₃ = 1 - M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
        htr (M.α₁ * M.α₂⁻¹) hd
      have hα₄' : M'.α₄ = 0 := by
        rw [show M'.α₄ = (M.α₂⁻¹) ^ 2 * M.α₄ from changeBasis_lower_α₄ M _ hd, hα₄, mul_zero]
      have hα₂' : M'.α₂ = 1 := by
        rw [show M'.α₂ = M.α₂⁻¹ * (M.α₂ + M.α₁ * M.α₂⁻¹ * M.α₄) from changeBasis_lower_α₂ M _ hd,
          hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
      have hα₁' : M'.α₁ = 0 := by
        rw [show M'.α₁ = M.α₁ + M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₃) + (M.α₁ * M.α₂⁻¹) ^ 2 * M.α₄
          from changeBasis_lower_α₁ M _ hd, hα₄, hMα₃]
        have hmul : M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₂) = 2 * M.α₁ := by
          calc _ = 2 * M.α₁ * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * M.α₁ := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul]; linear_combination M.α₁ * h3
      refine ⟨.a3 M'.β₁ M'.β₂, g, ?_⟩
      change M' = _
      ext <;> simp [hα₁', hα₂', hα₃', hα₄', hβ₃', hβ₄']
    · push Not at hα₂
      rw [hα₂] at hMα₃ hMβ₄; simp only [neg_zero] at hMβ₄
      by_cases hrel : M.β₂ + 1 + M.α₁ ≠ 0
      · let c := -M.β₁ * (M.β₂ + 1 + M.α₁)⁻¹
        let g := gl2Mk 1 0 c 1 (by simp)
        set M' := M.changeBasis g
        obtain ⟨hα₃', hβ₃', hβ₄'⟩ : M'.α₃ = M'.α₂ ∧ M'.β₃ = 1 - M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
          htr c one_ne_zero
        have hα₄' : M'.α₄ = 0 := by
          rw [show M'.α₄ = 1 ^ 2 * M.α₄ from changeBasis_lower_α₄ M c one_ne_zero, hα₄, mul_zero]
        have hα₂' : M'.α₂ = 0 := by
          rw [show M'.α₂ = 1 * (M.α₂ + c * M.α₄) from changeBasis_lower_α₂ M c one_ne_zero,
            hα₂, hα₄]; ring
        have hβ₁' : M'.β₁ = 0 := by
          have h := changeBasis_lower_β₁_mul M c one_ne_zero
          rw [one_mul, hα₂, hMα₃, hα₄, hMβ₄, hMβ₃] at h
          change M'.β₁ = _ at h
          have hc : c * (M.β₂ + 1 + M.α₁) = -M.β₁ := by
            dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hrel, mul_one]
          linear_combination h + hc - c * M.α₁ * h3
        refine ⟨.a4 M'.α₁ M'.β₂, g, ?_⟩
        change M' = _
        ext <;> simp [hα₂', hα₃', hα₄', hβ₁', hβ₃', hβ₄']
      · push Not at hrel
        have hMβ₂ : M.β₂ = -1 - M.α₁ := by linear_combination hrel
        by_cases hβ₁ : M.β₁ = 0
        · refine ⟨.a4 M.α₁ M.β₂, 1, ?_⟩
          rw [changeBasis_one]
          ext <;> simp [hα₂, hMα₃, hα₄, hβ₁, hMβ₃, hMβ₄]
        · let g := gl2Mk 1 0 0 M.β₁ (by simpa using hβ₁)
          set M' := M.changeBasis g
          obtain ⟨hα₃', hβ₃', hβ₄'⟩ : M'.α₃ = M'.α₂ ∧ M'.β₃ = 1 - M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
            htr 0 hβ₁
          have hα₄' : M'.α₄ = 0 := by
            rw [show M'.α₄ = M.β₁ ^ 2 * M.α₄ from changeBasis_lower_α₄ M 0 hβ₁, hα₄, mul_zero]
          have hα₂' : M'.α₂ = 0 := by
            rw [show M'.α₂ = M.β₁ * (M.α₂ + 0 * M.α₄) from changeBasis_lower_α₂ M 0 hβ₁,
              hα₂, hα₄]; ring
          have hα₁' : M'.α₁ = M.α₁ := by
            rw [show M'.α₁ = M.α₁ + 0 * (M.α₂ + M.α₃) + 0 ^ 2 * M.α₄
              from changeBasis_lower_α₁ M 0 hβ₁]; ring
          have hβ₂' : M'.β₂ = -1 - M.α₁ := by
            rw [show M'.β₂ = -0 * (M.α₂ + 0 * M.α₄) + (M.β₂ + 0 * M.β₄)
              from changeBasis_lower_β₂ M 0 hβ₁, hMβ₂]; ring
          have hβ₁' : M'.β₁ = 1 := by
            have h := changeBasis_lower_β₁_mul M 0 hβ₁
            change M.β₁ * M'.β₁ = _ at h
            exact mul_left_cancel₀ hβ₁ (by linear_combination h)
          refine ⟨.a5 M.α₁, g, ?_⟩
          change M' = _
          ext <;> simp [hα₁', hα₂', hα₃', hα₄', hβ₁', hβ₂', hβ₃', hβ₄']

/-! ### Stratum IIb (zero right trace, nonzero left trace) -/

private theorem exists_changeBasis_stratum2b_norm (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ c : CanonicalFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  have htr : ∀ (c : F) {d : F} (hd : d ≠ 0),
      let M' := M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))
      M'.α₃ = M'.α₂ ∧ M'.β₂ = 1 - M'.α₁ ∧ M'.β₃ = -M'.α₁ ∧ M'.β₄ = -M'.α₂ := by
    intro c d hd M'
    have hl1' : M'.leftTrace₁ = 1 := by simp [M', leftTrace₁_changeBasis, hl1, hl2]
    have hl2' : M'.leftTrace₂ = 0 := by simp [M', leftTrace₂_changeBasis, hl1, hl2]
    have hr1' : M'.rightTrace₁ = 0 := by simp [M', rightTrace₁_changeBasis, hr1, hr2]
    have hr2' : M'.rightTrace₂ = 0 := by simp [M', rightTrace₂_changeBasis, hr1, hr2]
    rw [leftTrace₁_def] at hl1'; rw [leftTrace₂_def] at hl2'
    rw [rightTrace₁_def] at hr1'; rw [rightTrace₂_def] at hr2'
    exact ⟨by linear_combination hl2' - hr2', by linear_combination hl1',
      by linear_combination hr1', by linear_combination hr2'⟩
  have hMβ₂ : M.β₂ = 1 - M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hMβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hMβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hMα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  by_cases hα₄ : M.α₄ ≠ 0
  · obtain ⟨s, hs⟩ := hF.isQuadClosedField.exists_sq_eq M.α₄⁻¹
    have hs0 : s ≠ 0 := fun h ↦ inv_ne_zero hα₄ (by rw [← hs, h]; simp)
    let g := gl2Mk 1 0 (-M.α₂ * M.α₄⁻¹) s (by simpa using hs0)
    set M' := M.changeBasis g
    obtain ⟨hα₃', hβ₂', hβ₃', hβ₄'⟩ :
        M'.α₃ = M'.α₂ ∧ M'.β₂ = 1 - M'.α₁ ∧ M'.β₃ = -M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
      htr (-M.α₂ * M.α₄⁻¹) hs0
    have hα₄' : M'.α₄ = 1 := by
      rw [show M'.α₄ = s ^ 2 * M.α₄ from changeBasis_lower_α₄ M _ hs0, hs, inv_mul_cancel₀ hα₄]
    have hα₂' : M'.α₂ = 0 := by
      rw [show M'.α₂ = s * (M.α₂ + (-M.α₂ * M.α₄⁻¹) * M.α₄) from changeBasis_lower_α₂ M _ hs0]
      rw [mul_assoc, inv_mul_cancel₀ hα₄]; ring
    refine ⟨.a6 M'.α₁ M'.β₁, g, ?_⟩
    change M' = _
    ext <;> simp [hα₂', hα₃', hα₄', hβ₂', hβ₃', hβ₄']
  · push Not at hα₄
    by_cases hα₂ : M.α₂ ≠ 0
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      let g := gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using hd)
      set M' := M.changeBasis g
      obtain ⟨hα₃', hβ₂', hβ₃', hβ₄'⟩ :
          M'.α₃ = M'.α₂ ∧ M'.β₂ = 1 - M'.α₁ ∧ M'.β₃ = -M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
        htr (M.α₁ * M.α₂⁻¹) hd
      have hα₄' : M'.α₄ = 0 := by
        rw [show M'.α₄ = (M.α₂⁻¹) ^ 2 * M.α₄ from changeBasis_lower_α₄ M _ hd, hα₄, mul_zero]
      have hα₂' : M'.α₂ = 1 := by
        rw [show M'.α₂ = M.α₂⁻¹ * (M.α₂ + M.α₁ * M.α₂⁻¹ * M.α₄) from changeBasis_lower_α₂ M _ hd,
          hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
      have hα₁' : M'.α₁ = 0 := by
        rw [show M'.α₁ = M.α₁ + M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₃) + (M.α₁ * M.α₂⁻¹) ^ 2 * M.α₄
          from changeBasis_lower_α₁ M _ hd, hα₄, hMα₃]
        have hmul : M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₂) = 2 * M.α₁ := by
          calc _ = 2 * M.α₁ * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * M.α₁ := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul]; linear_combination M.α₁ * h3
      refine ⟨.a7 M'.β₁, g, ?_⟩
      change M' = _
      ext <;> simp [hα₁', hα₂', hα₃', hα₄', hβ₂', hβ₃', hβ₄']
    · push Not at hα₂
      rw [hα₂] at hMα₃ hMβ₄; simp only [neg_zero] at hMβ₄
      let g := gl2Mk 1 0 (-M.β₁) 1 (by simp)
      set M' := M.changeBasis g
      obtain ⟨hα₃', hβ₂', hβ₃', hβ₄'⟩ :
          M'.α₃ = M'.α₂ ∧ M'.β₂ = 1 - M'.α₁ ∧ M'.β₃ = -M'.α₁ ∧ M'.β₄ = -M'.α₂ :=
        htr (-M.β₁) one_ne_zero
      have hα₄' : M'.α₄ = 0 := by
        rw [show M'.α₄ = 1 ^ 2 * M.α₄ from changeBasis_lower_α₄ M (-M.β₁) one_ne_zero, hα₄,
          mul_zero]
      have hα₂' : M'.α₂ = 0 := by
        rw [show M'.α₂ = 1 * (M.α₂ + (-M.β₁) * M.α₄) from
          changeBasis_lower_α₂ M (-M.β₁) one_ne_zero, hα₂, hα₄]; ring
      have hβ₁' : M'.β₁ = 0 := by
        have h := changeBasis_lower_β₁_mul M (-M.β₁) one_ne_zero
        rw [one_mul, hα₂, hMα₃, hα₄, hMβ₄, hMβ₂, hMβ₃] at h
        change M'.β₁ = _ at h
        linear_combination h + M.β₁ * M.α₁ * h3
      refine ⟨.a8 M'.α₁, g, ?_⟩
      change M' = _
      ext <;> simp [hα₂', hα₃', hα₄', hβ₁', hβ₂', hβ₃', hβ₄']

/-! ### Stratum III (all four traces zero, nonzero multiplication) -/

private theorem exists_changeBasis_stratum3_alpha4_zero (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ g : GL (Fin 2) F, (M.changeBasis g).α₄ = 0 := by
  by_cases hα₄ : M.α₄ = 0
  · exact ⟨1, by simpa using hα₄⟩
  · have hMβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
    have hMβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
    have hMβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
    have hMα₃ : M.α₃ = M.α₂ := by
      rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
    obtain ⟨y, hy⟩ := hF.isCubicClosedField.exists_cube_eq (M.β₁ * M.α₄⁻¹)
    have hcube : M.α₄ * y ^ 3 = M.β₁ := by
      calc M.α₄ * y ^ 3 = M.α₄ * (M.β₁ * M.α₄⁻¹) := by rw [hy]
        _ = M.β₁ * (M.α₄ * M.α₄⁻¹) := by ring
        _ = M.β₁ := by rw [mul_inv_cancel₀ hα₄, mul_one]
    refine ⟨gl2Mk 0 1 1 y (by simp), ?_⟩
    rw [changeBasis_gl2Mk_α₄, hMα₃, hMβ₂, hMβ₃, hMβ₄]
    have hdet : ((0 : F) * y - 1 * 1)⁻¹ = -1 := by norm_num
    rw [hdet]
    linear_combination -hcube - (M.α₂ * y ^ 2 + M.α₁ * y) * h3

private theorem changeBasis_stratum3_lower (h3 : (3 : F) = 0) (M : StructMatrix F)
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0) (hr1 : M.rightTrace₁ = 0)
    (hr2 : M.rightTrace₂ = 0) (hα₄ : M.α₄ = 0) {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) (c : F) :
    M.changeBasis (gl2Mk a 0 c d (by simpa using mul_ne_zero ha hd)) =
      ⟨a * M.α₁ + 2 * c * M.α₂, d * M.α₂, d * M.α₂, 0,
       a ^ 2 * d⁻¹ * M.β₁, -(a * M.α₁ + 2 * c * M.α₂),
       -(a * M.α₁ + 2 * c * M.α₂), -(d * M.α₂)⟩ := by
  have hMβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hMβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hMβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  have hMα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have had : a * d ≠ 0 := mul_ne_zero ha hd
  have hdet : a * d - 0 * c = a * d := by ring
  ext
  · rw [changeBasis_gl2Mk_α₁, hdet, hMα₃, hα₄]
    apply mul_right_cancel₀ had
    calc _ = (a * M.α₁ + 2 * c * M.α₂) * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring
  · rw [changeBasis_gl2Mk_α₂, hdet, hMα₃, hα₄]
    apply mul_right_cancel₀ had
    calc _ = d * M.α₂ * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring
  · rw [changeBasis_gl2Mk_α₃, hdet, hMα₃, hα₄]
    apply mul_right_cancel₀ had
    calc _ = d * M.α₂ * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring
  · rw [changeBasis_gl2Mk_α₄, hα₄]; ring
  · rw [changeBasis_gl2Mk_β₁, hdet, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄]
    apply mul_right_cancel₀ had
    have hnum :
        (-c * (M.α₁ * a * a + M.α₂ * a * c + M.α₂ * c * a + 0 * c * c) +
          a * (M.β₁ * a * a + -M.α₁ * a * c + -M.α₁ * c * a + -M.α₂ * c * c)) =
          M.β₁ * a ^ 3 := by
      linear_combination -(M.α₁ * a ^ 2 * c + M.α₂ * a * c ^ 2) * h3
    rw [hnum, mul_assoc, inv_mul_cancel₀ had, mul_one]
    calc M.β₁ * a ^ 3 = a ^ 3 * M.β₁ * (d⁻¹ * d) := by rw [inv_mul_cancel₀ hd]; ring
      _ = a ^ 2 * d⁻¹ * M.β₁ * (a * d) := by ring
  · rw [changeBasis_gl2Mk_β₂, hdet, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄]
    apply mul_right_cancel₀ had
    calc _ = -(a * M.α₁ + 2 * c * M.α₂) * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring
  · rw [changeBasis_gl2Mk_β₃, hdet, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄]
    apply mul_right_cancel₀ had
    calc _ = -(a * M.α₁ + 2 * c * M.α₂) * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring
  · rw [changeBasis_gl2Mk_β₄, hdet, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄]
    apply mul_right_cancel₀ had
    calc _ = -(d * M.α₂) * (a * d) * ((a * d)⁻¹ * (a * d)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ had]; ring

private theorem exists_changeBasis_stratum3_norm (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (hα₄ : M.α₄ = 0)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  by_cases hα₂ : M.α₂ ≠ 0
  · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
    by_cases hβ₁ : M.β₁ ≠ 0
    · obtain ⟨a, ha2⟩ := hF.isQuadClosedField.exists_sq_eq (M.α₂ * M.β₁)⁻¹
      have ha : a ≠ 0 := fun h ↦ inv_ne_zero (mul_ne_zero hα₂ hβ₁) (by rw [← ha2, h]; simp)
      let g := gl2Mk a 0 (a * M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using mul_ne_zero ha hd)
      refine ⟨.a9, g, ?_⟩
      rw [changeBasis_stratum3_lower h3 M hl1 hl2 hr1 hr2 hα₄ ha hd]
      have hα₁' : a * M.α₁ + 2 * (a * M.α₁ * M.α₂⁻¹) * M.α₂ = 0 := by
        have hmul : 2 * (a * M.α₁ * M.α₂⁻¹) * M.α₂ = 2 * (a * M.α₁) := by
          calc _ = 2 * (a * M.α₁) * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * (a * M.α₁) := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul]; linear_combination a * M.α₁ * h3
      have hβ₁' : a ^ 2 * (M.α₂⁻¹)⁻¹ * M.β₁ = 1 := by
        rw [ha2, inv_inv, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hα₂ hβ₁)]
      rw [hα₁', inv_mul_cancel₀ hα₂, hβ₁']
      ext <;> simp
    · push Not at hβ₁
      let g := gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using mul_ne_zero one_ne_zero hd)
      refine ⟨.a10, g, ?_⟩
      rw [changeBasis_stratum3_lower h3 M hl1 hl2 hr1 hr2 hα₄ one_ne_zero hd]
      have hα₁' : 1 * M.α₁ + 2 * (M.α₁ * M.α₂⁻¹) * M.α₂ = 0 := by
        have hmul : 2 * (M.α₁ * M.α₂⁻¹) * M.α₂ = 2 * M.α₁ := by
          calc _ = 2 * M.α₁ * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * M.α₁ := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul]; linear_combination M.α₁ * h3
      rw [hα₁', inv_mul_cancel₀ hα₂, hβ₁]
      ext <;> simp
  · push Not at hα₂
    by_cases hα₁ : M.α₁ ≠ 0
    · by_cases hβ₁ : M.β₁ ≠ 0
      · have ha : M.α₁⁻¹ ≠ 0 := inv_ne_zero hα₁
        have hd : (M.α₁⁻¹) ^ 2 * M.β₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hβ₁
        let g := gl2Mk M.α₁⁻¹ 0 0 ((M.α₁⁻¹) ^ 2 * M.β₁) (by simpa using mul_ne_zero ha hd)
        refine ⟨.a11, g, ?_⟩
        rw [changeBasis_stratum3_lower h3 M hl1 hl2 hr1 hr2 hα₄ ha hd]
        have hβ₁' : (M.α₁⁻¹) ^ 2 * ((M.α₁⁻¹) ^ 2 * M.β₁)⁻¹ * M.β₁ = 1 := by
          calc _ = ((M.α₁⁻¹) ^ 2 * M.β₁) * ((M.α₁⁻¹) ^ 2 * M.β₁)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hd
        rw [hα₂, inv_mul_cancel₀ hα₁, hβ₁']
        ext <;> simp
      · push Not at hβ₁
        have hMβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
        have hMβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
        have hMβ₄ : M.β₄ = 0 := by rw [rightTrace₂_def] at hr2; linear_combination hr2 - hα₂
        have hMα₃ : M.α₃ = 0 := by rw [leftTrace₂_def] at hl2; linear_combination hl2 - hMβ₄
        have hdet : (0 : F) * 0 - -M.α₁⁻¹ * 1 ≠ 0 := by simp [hα₁]
        refine ⟨.a10, gl2Mk 0 (-M.α₁⁻¹) 1 0 hdet, ?_⟩
        have hdet_inv : ((0 : F) * 0 - -M.α₁⁻¹ * 1)⁻¹ = M.α₁ := by simp
        ext <;> simp only [CanonicalFormCharThree.toStructMatrix_a10, mscA10_α₁, mscA10_α₂,
          mscA10_α₃, mscA10_α₄, mscA10_β₁, mscA10_β₂, mscA10_β₃, mscA10_β₄]
        · rw [changeBasis_gl2Mk_α₁, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]; ring
        · rw [changeBasis_gl2Mk_α₂, hdet_inv, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]
          calc _ = M.α₁⁻¹ * M.α₁ * (M.α₁⁻¹ * M.α₁) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hα₁]; ring
        · rw [changeBasis_gl2Mk_α₃, hdet_inv, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]
          calc _ = M.α₁⁻¹ * M.α₁ * (M.α₁⁻¹ * M.α₁) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hα₁]; ring
        · rw [changeBasis_gl2Mk_α₄, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]; ring
        · rw [changeBasis_gl2Mk_β₁, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]; ring
        · rw [changeBasis_gl2Mk_β₂, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]; ring
        · rw [changeBasis_gl2Mk_β₃, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]; ring
        · rw [changeBasis_gl2Mk_β₄, hdet_inv, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄]
          calc _ = -(M.α₁⁻¹ * M.α₁ * (M.α₁⁻¹ * M.α₁)) := by ring
            _ = -1 := by rw [inv_mul_cancel₀ hα₁]; ring
    · push Not at hα₁
      by_cases hβ₁ : M.β₁ ≠ 0
      · let g := gl2Mk 1 0 0 M.β₁ (by simpa using mul_ne_zero one_ne_zero hβ₁)
        refine ⟨.a12, g, ?_⟩
        rw [changeBasis_stratum3_lower h3 M hl1 hl2 hr1 hr2 hα₄ one_ne_zero hβ₁]
        ext <;> simp [hα₁, hα₂, inv_mul_cancel₀ hβ₁]
      · push Not at hβ₁
        exfalso
        have hMβ₂ : M.β₂ = 0 := by rw [leftTrace₁_def] at hl1; linear_combination hl1 - hα₁
        have hMβ₃ : M.β₃ = 0 := by rw [rightTrace₁_def] at hr1; linear_combination hr1 - hα₁
        have hMβ₄ : M.β₄ = 0 := by rw [rightTrace₂_def] at hr2; linear_combination hr2 - hα₂
        have hMα₃ : M.α₃ = 0 := by rw [leftTrace₂_def] at hl2; linear_combination hl2 - hMβ₄
        rw [isNonZeroMul_alg_iff] at hM
        simp [hα₁, hα₂, hMα₃, hα₄, hβ₁, hMβ₂, hMβ₃, hMβ₄] at hM

end Helpers

/-! ### Main classification theorems for `StructMatrix` in characteristic `3` -/

section StructMatrixClassification

variable {F : Type*} [Field F]

/-- Every nontrivial two-dimensional structure-constants matrix `M : StructMatrix F` over a
quadratically and cubically closed field `F` of characteristic `3` can be transformed via an
explicit `GL (Fin 2) F` change of basis into `c.toStructMatrix` for some canonical form
`c : CanonicalFormCharThree F`. -/
theorem exists_changeBasis_canonicalFormCharThree (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · exact exists_changeBasis_stratum1 M hdet
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0
    · obtain ⟨g₁, hr1, hr2⟩ := exists_gl2_normalize_vec hrt
      set M₁ := M.changeBasis g₁
      have hdet₁ : M₁.traceDet = 0 := (traceDet_eq_zero_iff_of_changeBasis M g₁).mpr hdet
      have hr1' : M₁.rightTrace₁ = 1 := by rw [rightTrace₁_changeBasis]; exact hr1
      have hr2' : M₁.rightTrace₂ = 0 := by rw [rightTrace₂_changeBasis]; exact hr2
      have hl2' : M₁.leftTrace₂ = 0 := by
        rw [traceDet_def, hr1', hr2'] at hdet₁; linear_combination -hdet₁
      obtain ⟨c, g₂, hg₂⟩ := exists_changeBasis_stratum2a_norm hF h3 M₁ hr1' hr2' hl2'
      exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul]; exact hg₂⟩
    · push Not at hrt
      rcases hrt with ⟨hr1, hr2⟩
      by_cases hlt : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0
      · obtain ⟨g₁, hl1, hl2⟩ := exists_gl2_normalize_vec hlt
        set M₁ := M.changeBasis g₁
        have hl1' : M₁.leftTrace₁ = 1 := by rw [leftTrace₁_changeBasis]; exact hl1
        have hl2' : M₁.leftTrace₂ = 0 := by rw [leftTrace₂_changeBasis]; exact hl2
        have hr1' : M₁.rightTrace₁ = 0 := by simp [M₁, rightTrace₁_changeBasis, hr1, hr2]
        have hr2' : M₁.rightTrace₂ = 0 := by simp [M₁, rightTrace₂_changeBasis, hr1, hr2]
        obtain ⟨c, g₂, hg₂⟩ := exists_changeBasis_stratum2b_norm hF h3 M₁ hl1' hl2' hr1' hr2'
        exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul]; exact hg₂⟩
      · push Not at hlt
        rcases hlt with ⟨hl1, hl2⟩
        obtain ⟨g₁, hα₄⟩ := exists_changeBasis_stratum3_alpha4_zero hF h3 M hl1 hl2 hr1 hr2
        set M₁ := M.changeBasis g₁
        have htr₁ : M₁.leftTrace₁ = 0 ∧ M₁.leftTrace₂ = 0 ∧
            M₁.rightTrace₁ = 0 ∧ M₁.rightTrace₂ = 0 :=
          (traces_eq_zero_iff_of_changeBasis M g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
        have hM₁ : NonAssocAlgebra.IsNonZeroMul M₁.Alg :=
          (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g₁)).mp hM
        obtain ⟨c, g₂, hg₂⟩ :=
          exists_changeBasis_stratum3_norm hF h3 M₁ htr₁.1 htr₁.2.1 htr₁.2.2.1 htr₁.2.2.2 hα₄ hM₁
        exact ⟨c, g₁ * g₂, by rw [← changeBasis_mul]; exact hg₂⟩

/-- Every nontrivial two-dimensional structure-constants algebra `M.Alg` over a quadratically and
cubically closed field `F` of characteristic `3` is isomorphic to `c.toStructMatrix.Alg` for some
canonical form `c : CanonicalFormCharThree F`. -/
theorem exists_algEquiv_canonicalFormCharThree (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0)
    (M : StructMatrix F) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharThree F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨c, g, hg⟩ := exists_changeBasis_canonicalFormCharThree hF h3 M hM
  exact ⟨c, (nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr ⟨g, hg⟩⟩

/-- Complete classification of nontrivial structure-constants algebras `M.Alg` over a quadratically
and cubically closed field `F` of characteristic `3`: there exists a canonical form
`c : CanonicalFormCharThree F` isomorphic to `M.Alg`, and any canonical form `c'` is isomorphic to
`M.Alg` iff `c.SameClass c'`. -/
theorem exists_algEquiv_and_sameClass_canonicalFormCharThree (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (M : StructMatrix F) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : CanonicalFormCharThree F,
      Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : CanonicalFormCharThree F,
        Nonempty (M.Alg ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharThree hF h3 M hM
  refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦ ?_, fun hsc ↦ ?_⟩⟩
  · exact CanonicalFormCharThree.sameClass_of_algEquiv h3 (e.symm.trans e')
  · obtain ⟨e'⟩ := CanonicalFormCharThree.algEquiv_of_sameClass hsc
    exact ⟨e.trans e'⟩

end StructMatrixClassification

end StructMatrix

/-! ### Abstract classification theorems for two-dimensional algebras in characteristic `3` -/

section AbstractClassification

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Complete Ahmed–Bekbaev–Rakhimov classification (existence) in characteristic `3`: every
nontrivial two-dimensional non-associative algebra `A` over a quadratically and cubically closed
field `F` with `(3 : F) = 0` is isomorphic to `c.toStructMatrix.Alg` for some canonical form
`c : StructMatrix.CanonicalFormCharThree F`. -/
theorem exists_algEquiv_canonicalFormCharThree (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormCharThree F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_algEquiv_structMatrix hdim
  have hM : NonAssocAlgebra.IsNonZeroMul M.Alg := (NonAssocAlgebra.isNonZeroMul_congr eM).mp hA
  obtain ⟨c, ⟨ec⟩⟩ := StructMatrix.exists_algEquiv_canonicalFormCharThree hF h3 M hM
  exact ⟨c, ⟨eM.trans ec⟩⟩

/-- Complete Ahmed–Bekbaev–Rakhimov classification (existence and uniqueness up to
`CanonicalFormCharThree.SameClass`) in characteristic `3`: every nontrivial two-dimensional
non-associative algebra `A` over a quadratically and cubically closed field `F` with `(3 : F) = 0`
is isomorphic to `c.toStructMatrix.Alg` for a canonical form `c`, and any canonical form `c'` is
isomorphic to `A` iff `c.SameClass c'`. -/
theorem exists_algEquiv_and_sameClass_canonicalFormCharThree (hF : IsQuadCubicClosedField F)
    (h3 : (3 : F) = 0) (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : StructMatrix.CanonicalFormCharThree F,
      Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : StructMatrix.CanonicalFormCharThree F,
        Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algEquiv_canonicalFormCharThree hF h3 hdim hA
  refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦ ?_, fun hsc ↦ ?_⟩⟩
  · exact StructMatrix.CanonicalFormCharThree.sameClass_of_algEquiv h3 (e.symm.trans e')
  · obtain ⟨e'⟩ := StructMatrix.CanonicalFormCharThree.algEquiv_of_sameClass hsc
    exact ⟨e.trans e'⟩

end AbstractClassification

end TwoDimAlgebra
