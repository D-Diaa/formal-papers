module

public import PaperLib.AlgebraicGeometry.TiltStability.ChernShift

/-!
# Parabolic Upper Half-Plane, Linearized BMT Forms, Safe Areas, and Parabolic Reduction

This module develops the `(b, w)`-parabolic stability plane geometry for degree-truncated real
Chern character vectors `v : Fin 4 → ℝ` (`v 0, v 1, v 2, v 3` modeling
`H^n · ch_0, H^{n-1} · ch_1, H^{n-2} · ch_2, H^{n-3} · ch_3`):

1. **Parabolic upper half-plane & projections**: `parabolicRegion`, `parabolicProj`,
   `parabolicSecondaryProj`, and `parabolicProj v ∉ parabolicRegion ↔ 0 ≤ bogomolovDisc v`.
2. **Weak stability slope in `WithTop ℝ`**: `parabolicSlope`, bridge to `tiltSlope`, cross-product
   comparisons, seesaw laws, `w`-monotonicity, and wall collinearity.
3. **Linearized BMT form**: `parabolicBMTForm`, bridge to `bmtQuadraticForm`, affine-linearity in
   `(b, w)`, vanishing at `Π(v)` and `Π'(v)`, and `w`-monotonicity.
4. **Twist equivariance**: `parabolicTwist` and `(parabolicTwist, tiltShift)` equivariance.
5. **Strict Lorentzian discriminant contraction**: summand monotonicity and wall equality dichotomy.
6. **Safe line & safe area**: `safeLineRoots`, `safeLineVal`, `safeArea`, `parabolicWallRoots`,
   root specification/uniqueness, rank-zero formula, and chord characterizations.
7. **Unified parabolic reduction**: `parabolicReductionPoint` and wall comparison preservation.
8. **Authentic nontrivial witnesses**: concrete vectors in `Fin 4 → ℝ` witnessing all results.

## Main declarations

- `AlgebraicGeometry.TiltStability.parabolicRegion`, `parabolicProj`, `parabolicSecondaryProj`,
  `parabolicProj_notMem_parabolicRegion_iff`, `parabolicSlope`, `parabolicSlope_eq_tiltSlope_add`,
  `parabolicSlope_add_le_iff`, `parabolicSlope_add_eq_iff`, `parabolicSlope_eq_iff_collinear`.
- `AlgebraicGeometry.TiltStability.parabolicBMTForm`, `parabolicBMTForm_eq_bmtQuadraticForm`,
  `parabolicBMTForm_eq_linear`, `parabolicTwist`, `parabolicSlope_tiltShift`,
  `parabolicBMTForm_tiltShift`, `bogomolovDisc_le_add_left`, `bogomolovDisc_le_add_right`,
  `bogomolovDisc_lt_add_iff`, `bogomolovDisc_strict_lt_of_add_equal_slope`.
- `AlgebraicGeometry.TiltStability.safeLineRoots`, `safeLineVal`, `safeArea`, `parabolicWallRoots`,
  `safeLineRoots_spec`, `safeArea_iff_chord_gt`, `safeArea_iff_wallRoots_ineq`,
  `parabolicReductionPoint`, `parabolicReductionPoint_same_wall`.
-/

@[expose] public section

namespace AlgebraicGeometry.TiltStability

/-! ### Section 1: Parabolic Upper Half-Plane and Projections -/

/-- The open parabolic upper half-plane `U = {(b, w) ∈ ℝ² | b² / 2 < w}` above `w = b² / 2`. -/
def parabolicRegion : Set (ℝ × ℝ) := {p | p.1 ^ 2 / 2 < p.2}

lemma parabolicRegion_def : parabolicRegion = {p : ℝ × ℝ | p.1 ^ 2 / 2 < p.2} := rfl

@[simp, grind =] lemma mem_parabolicRegion_iff {p : ℝ × ℝ} :
    p ∈ parabolicRegion ↔ p.1 ^ 2 / 2 < p.2 := Iff.rfl

/-- Upward vertical ray closure of `parabolicRegion`. -/
lemma parabolicRegion_upward {b w₁ w₂ : ℝ} (h : (b, w₁) ∈ parabolicRegion) (hw : w₁ ≤ w₂) :
    (b, w₂) ∈ parabolicRegion := lt_of_lt_of_le h hw

/-- Primary projection `Π(v) = (v₁ / v₀, v₂ / v₀)` of `v : Fin 4 → ℝ` into the `(b, w)`-plane. -/
noncomputable def parabolicProj (v : Fin 4 → ℝ) : ℝ × ℝ := (v 1 / v 0, v 2 / v 0)

lemma parabolicProj_def (v : Fin 4 → ℝ) : parabolicProj v = (v 1 / v 0, v 2 / v 0) := rfl

@[simp, grind =] lemma parabolicProj_fst (v : Fin 4 → ℝ) : (parabolicProj v).1 = v 1 / v 0 := rfl

@[simp, grind =] lemma parabolicProj_snd (v : Fin 4 → ℝ) : (parabolicProj v).2 = v 2 / v 0 := rfl

/-- For `v 0 ≠ 0`, `parabolicProj v ∈ parabolicRegion` iff `bogomolovDisc v < 0`. -/
theorem parabolicProj_mem_parabolicRegion_iff {v : Fin 4 → ℝ} (hv0 : v 0 ≠ 0) :
    parabolicProj v ∈ parabolicRegion ↔ bogomolovDisc v < 0 := by
  rw [mem_parabolicRegion_iff, parabolicProj_fst, parabolicProj_snd, bogomolovDisc_def]
  have hsq : 0 < 2 * (v 0) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hv0)
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h hsq
    have hlhs : 2 * (v 0) ^ 2 * ((v 1 / v 0) ^ 2 / 2) = (v 1) ^ 2 := by field_simp [hv0]
    have hrhs : 2 * (v 0) ^ 2 * (v 2 / v 0) = 2 * v 0 * v 2 := by field_simp [hv0]
    linarith
  · rw [div_lt_iff₀ two_pos]
    have hdiv := div_lt_div_of_pos_right (by linarith : (v 1) ^ 2 < 2 * v 0 * v 2)
      (sq_pos_of_ne_zero hv0)
    have hlhs : (v 1) ^ 2 / (v 0) ^ 2 = (v 1 / v 0) ^ 2 := (div_pow (v 1) (v 0) 2).symm
    have hrhs : 2 * v 0 * v 2 / (v 0) ^ 2 = v 2 / v 0 * 2 := by field_simp [hv0]
    linarith

/-- For `v 0 ≠ 0`, `parabolicProj v ∉ parabolicRegion` iff `0 ≤ bogomolovDisc v`. -/
theorem parabolicProj_notMem_parabolicRegion_iff {v : Fin 4 → ℝ} (hv0 : v 0 ≠ 0) :
    parabolicProj v ∉ parabolicRegion ↔ 0 ≤ bogomolovDisc v := by
  rw [parabolicProj_mem_parabolicRegion_iff hv0, not_lt]

/-- Secondary projection `Π'(v) = (2 v₂ / v₁, 3 v₃ / v₁)` of `v : Fin 4 → ℝ` into `ℝ × ℝ`. -/
noncomputable def parabolicSecondaryProj (v : Fin 4 → ℝ) : ℝ × ℝ := (2 * v 2 / v 1, 3 * v 3 / v 1)

lemma parabolicSecondaryProj_def (v : Fin 4 → ℝ) :
    parabolicSecondaryProj v = (2 * v 2 / v 1, 3 * v 3 / v 1) := rfl

@[simp, grind =] lemma parabolicSecondaryProj_fst (v : Fin 4 → ℝ) :
    (parabolicSecondaryProj v).1 = 2 * v 2 / v 1 := rfl

@[simp, grind =] lemma parabolicSecondaryProj_snd (v : Fin 4 → ℝ) :
    (parabolicSecondaryProj v).2 = 3 * v 3 / v 1 := rfl

/-! ### Section 2: Weak Stability Slope `parabolicSlope` in `WithTop ℝ` -/

/-- Weak stability slope `ν_{b, w}(v) ∈ WithTop ℝ`, equal to `⊤` when `v 1 - b * v 0 = 0` and
`↑((v 2 - w * v 0) / (v 1 - b * v 0))` otherwise. -/
noncomputable def parabolicSlope (b w : ℝ) (v : Fin 4 → ℝ) : WithTop ℝ :=
  if v 1 - b * v 0 = 0 then ⊤ else ↑((v 2 - w * v 0) / (v 1 - b * v 0))

lemma parabolicSlope_def (b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicSlope b w v =
      if v 1 - b * v 0 = 0 then ⊤ else ↑((v 2 - w * v 0) / (v 1 - b * v 0)) := rfl

@[simp, grind =] lemma parabolicSlope_eq_top_iff {b w : ℝ} {v : Fin 4 → ℝ} :
    parabolicSlope b w v = ⊤ ↔ v 1 - b * v 0 = 0 := by
  rw [parabolicSlope_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun htop ↦ (WithTop.coe_ne_top htop).elim, fun h0 ↦ (h h0).elim⟩

lemma parabolicSlope_ne_top_iff {b w : ℝ} {v : Fin 4 → ℝ} :
    parabolicSlope b w v ≠ ⊤ ↔ v 1 - b * v 0 ≠ 0 := parabolicSlope_eq_top_iff.not

lemma parabolicSlope_of_ne_zero {b w : ℝ} {v : Fin 4 → ℝ} (h : v 1 - b * v 0 ≠ 0) :
    parabolicSlope b w v = ↑((v 2 - w * v 0) / (v 1 - b * v 0)) := by
  simp only [parabolicSlope_def, h, ↓reduceIte]

lemma parabolicSlope_of_pos {b w : ℝ} {v : Fin 4 → ℝ} (h : 0 < v 1 - b * v 0) :
    parabolicSlope b w v = ↑((v 2 - w * v 0) / (v 1 - b * v 0)) := parabolicSlope_of_ne_zero h.ne'

/-- Coordinate bridge to `tiltSlope`: at `w = b² / 2 + α² / 2` with `v 1 - b * v 0 ≠ 0`,
`parabolicSlope b w v = ↑(tiltSlope α b v + b)`. -/
theorem parabolicSlope_eq_tiltSlope_add {α b : ℝ} {v : Fin 4 → ℝ} (h : v 1 - b * v 0 ≠ 0) :
    parabolicSlope b (b ^ 2 / 2 + α ^ 2 / 2) v = ↑(tiltSlope α b v + b) := by
  rw [parabolicSlope_of_ne_zero h, tiltSlope_def, tiltShift_apply_zero, tiltShift_apply_one,
    tiltShift_apply_two, WithTop.coe_eq_coe]; field_simp [h]; ring

/-- Cross-multiplication criterion for `parabolicSlope b w u ≤ parabolicSlope b w v`. -/
theorem parabolicSlope_le_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u ≤ parabolicSlope b w v ↔
      (u 2 - w * u 0) * (v 1 - b * v 0) ≤ (v 2 - w * v 0) * (u 1 - b * u 0) := by
  rw [parabolicSlope_of_pos hu, parabolicSlope_of_pos hv, WithTop.coe_le_coe, div_le_div_iff₀ hu hv]

/-- Strict cross-multiplication criterion for `parabolicSlope b w u < parabolicSlope b w v`. -/
theorem parabolicSlope_lt_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u < parabolicSlope b w v ↔
      (u 2 - w * u 0) * (v 1 - b * v 0) < (v 2 - w * v 0) * (u 1 - b * u 0) := by
  rw [parabolicSlope_of_pos hu, parabolicSlope_of_pos hv, WithTop.coe_lt_coe, div_lt_div_iff₀ hu hv]

/-- Cross-multiplication criterion for `parabolicSlope b w u = parabolicSlope b w v`. -/
theorem parabolicSlope_eq_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u = parabolicSlope b w v ↔
      (u 2 - w * u 0) * (v 1 - b * v 0) = (v 2 - w * v 0) * (u 1 - b * u 0) := by
  rw [parabolicSlope_of_pos hu, parabolicSlope_of_pos hv, WithTop.coe_eq_coe,
    div_eq_div_iff hu.ne' hv.ne']

private lemma add_denom_pos {b : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    0 < (u + v) 1 - b * (u + v) 0 := by simp only [Pi.add_apply]; linarith

/-- Left seesaw equivalence `ν_{b, w}(u) ≤ ν_{b, w}(u + v) ↔ ν_{b, w}(u) ≤ ν_{b, w}(v)`. -/
theorem parabolicSlope_le_add_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u ≤ parabolicSlope b w (u + v) ↔
      parabolicSlope b w u ≤ parabolicSlope b w v := by
  rw [parabolicSlope_le_iff hu (add_denom_pos hu hv), parabolicSlope_le_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- Right seesaw equivalence `ν_{b, w}(u + v) ≤ ν_{b, w}(v) ↔ ν_{b, w}(u) ≤ ν_{b, w}(v)`. -/
theorem parabolicSlope_add_le_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w (u + v) ≤ parabolicSlope b w v ↔
      parabolicSlope b w u ≤ parabolicSlope b w v := by
  rw [parabolicSlope_le_iff (add_denom_pos hu hv) hv, parabolicSlope_le_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- Strict left seesaw equivalence `ν_{b, w}(u) < ν_{b, w}(u + v) ↔ ν_{b, w}(u) < ν_{b, w}(v)`. -/
theorem parabolicSlope_lt_add_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u < parabolicSlope b w (u + v) ↔
      parabolicSlope b w u < parabolicSlope b w v := by
  rw [parabolicSlope_lt_iff hu (add_denom_pos hu hv), parabolicSlope_lt_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- Strict right seesaw equivalence `ν_{b, w}(u + v) < ν_{b, w}(v) ↔ ν_{b, w}(u) < ν_{b, w}(v)`. -/
theorem parabolicSlope_add_lt_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w (u + v) < parabolicSlope b w v ↔
      parabolicSlope b w u < parabolicSlope b w v := by
  rw [parabolicSlope_lt_iff (add_denom_pos hu hv) hv, parabolicSlope_lt_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- Left seesaw equality `ν_{b, w}(u) = ν_{b, w}(u + v) ↔ ν_{b, w}(u) = ν_{b, w}(v)`. -/
theorem parabolicSlope_eq_add_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u = parabolicSlope b w (u + v) ↔
      parabolicSlope b w u = parabolicSlope b w v := by
  rw [parabolicSlope_eq_iff hu (add_denom_pos hu hv), parabolicSlope_eq_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- Right seesaw equality `ν_{b, w}(u + v) = ν_{b, w}(v) ↔ ν_{b, w}(u) = ν_{b, w}(v)`. -/
theorem parabolicSlope_add_eq_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w (u + v) = parabolicSlope b w v ↔
      parabolicSlope b w u = parabolicSlope b w v := by
  rw [parabolicSlope_eq_iff (add_denom_pos hu hv) hv, parabolicSlope_eq_iff hu hv]
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

/-- When `0 < v 0` and `0 < v 1 - b * v 0`, `w ↦ parabolicSlope b w v` is strictly antitone. -/
theorem parabolicSlope_strictAnti_w {b : ℝ} {v : Fin 4 → ℝ}
    (hv0 : 0 < v 0) (hden : 0 < v 1 - b * v 0) : StrictAnti (fun w ↦ parabolicSlope b w v) := by
  intro w₁ w₂ hw; dsimp only
  rw [parabolicSlope_of_pos hden, parabolicSlope_of_pos hden, WithTop.coe_lt_coe]
  exact div_lt_div_of_pos_right (by nlinarith) hden

/-- When `v 0 = 0`, `parabolicSlope b w v` is independent of `w`. -/
theorem parabolicSlope_const_w (b w₁ w₂ : ℝ) {v : Fin 4 → ℝ} (hv0 : v 0 = 0) :
    parabolicSlope b w₁ v = parabolicSlope b w₂ v := by
  simp only [parabolicSlope_def, hv0, mul_zero]

/-- When `v 0 < 0` and `0 < v 1 - b * v 0`, `w ↦ parabolicSlope b w v` is strictly monotone. -/
theorem parabolicSlope_strictMono_w {b : ℝ} {v : Fin 4 → ℝ}
    (hv0 : v 0 < 0) (hden : 0 < v 1 - b * v 0) : StrictMono (fun w ↦ parabolicSlope b w v) := by
  intro w₁ w₂ hw; dsimp only
  rw [parabolicSlope_of_pos hden, parabolicSlope_of_pos hden, WithTop.coe_lt_coe]
  exact div_lt_div_of_pos_right (by nlinarith) hden

/-- Wall collinearity: for `u 0 ≠ 0`, `v 0 ≠ 0`, and positive denominators at `b`,
`parabolicSlope b w u = parabolicSlope b w v` iff `(b, w)`, `Π(u)`, and `Π(v)` are collinear. -/
theorem parabolicSlope_eq_iff_collinear {b w : ℝ} {u v : Fin 4 → ℝ}
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0) :
    parabolicSlope b w u = parabolicSlope b w v ↔
      (w - u 2 / u 0) * (b - v 1 / v 0) = (w - v 2 / v 0) * (b - u 1 / u 0) := by
  rw [parabolicSlope_eq_iff hu hv]
  have hlhs : (w - u 2 / u 0) * (b - v 1 / v 0) * (u 0 * v 0) =
      (u 2 - w * u 0) * (v 1 - b * v 0) := by field_simp [hu0, hv0]; ring
  have hrhs : (w - v 2 / v 0) * (b - u 1 / u 0) * (u 0 * v 0) =
      (v 2 - w * v 0) * (u 1 - b * u 0) := by field_simp [hu0, hv0]; ring
  exact ⟨fun h ↦ mul_right_cancel₀ (mul_ne_zero hu0 hv0) (by rw [hlhs, hrhs, h]),
    fun h ↦ by rw [← hlhs, ← hrhs, h]⟩

/-! ### Section 3: Linearized BMT Form `parabolicBMTForm` -/

/-- The `(b, w)`-parameterized Bayer--Macrì--Toda form
`B_{b, w}(v) = (2 w - b²) Δ̄(v) + 4 (v₂^b)² - 6 v₁^b v₃^b`. -/
noncomputable def parabolicBMTForm (b w : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  (2 * w - b ^ 2) * bogomolovDisc v + 4 * (tiltShift b v 2) ^ 2 -
    6 * tiltShift b v 1 * tiltShift b v 3

lemma parabolicBMTForm_def (b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicBMTForm b w v = (2 * w - b ^ 2) * bogomolovDisc v + 4 * (tiltShift b v 2) ^ 2 -
      6 * tiltShift b v 1 * tiltShift b v 3 := rfl

/-- Exact bridge to `bmtQuadraticForm` at `C = 0` under `w = b² / 2 + α² / 2`. -/
theorem parabolicBMTForm_eq_bmtQuadraticForm (α b : ℝ) (v : Fin 4 → ℝ) :
    parabolicBMTForm b (b ^ 2 / 2 + α ^ 2 / 2) v = bmtQuadraticForm 0 α b v := by
  rw [parabolicBMTForm_def, bmtQuadraticForm_def]; ring

/-- Affine-linearity of `parabolicBMTForm` in `(b, w)`:
`B_{b, w}(v) / 2 = Δ̄(v) w + (3 v₀ v₃ - v₁ v₂) b + (2 v₂² - 3 v₁ v₃)`. -/
theorem parabolicBMTForm_eq_linear (b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicBMTForm b w v / 2 =
      bogomolovDisc v * w + (3 * v 0 * v 3 - v 1 * v 2) * b + (2 * (v 2) ^ 2 - 3 * v 1 * v 3) := by
  rw [parabolicBMTForm_def, bogomolovDisc_def, tiltShift_apply_one, tiltShift_apply_two,
    tiltShift_apply_three]; ring

/-- `parabolicBMTForm` vanishes at `Π(v) = (v₁ / v₀, v₂ / v₀)` whenever `v 0 ≠ 0`. -/
theorem parabolicBMTForm_parabolicProj {v : Fin 4 → ℝ} (hv0 : v 0 ≠ 0) :
    parabolicBMTForm (parabolicProj v).1 (parabolicProj v).2 v = 0 := by
  rw [parabolicProj_fst, parabolicProj_snd]
  have hlin := parabolicBMTForm_eq_linear (v 1 / v 0) (v 2 / v 0) v
  rw [bogomolovDisc_def] at hlin
  linarith [show ((v 1) ^ 2 - 2 * v 0 * v 2) * (v 2 / v 0) +
    (3 * v 0 * v 3 - v 1 * v 2) * (v 1 / v 0) + (2 * (v 2) ^ 2 - 3 * v 1 * v 3) = 0
    by field_simp [hv0]; ring]

/-- `parabolicBMTForm` vanishes at `Π'(v) = (2 v₂ / v₁, 3 v₃ / v₁)` whenever `v 1 ≠ 0`. -/
theorem parabolicBMTForm_parabolicSecondaryProj {v : Fin 4 → ℝ} (hv1 : v 1 ≠ 0) :
    parabolicBMTForm (parabolicSecondaryProj v).1 (parabolicSecondaryProj v).2 v = 0 := by
  rw [parabolicSecondaryProj_fst, parabolicSecondaryProj_snd]
  have hlin := parabolicBMTForm_eq_linear (2 * v 2 / v 1) (3 * v 3 / v 1) v
  rw [bogomolovDisc_def] at hlin
  linarith [show ((v 1) ^ 2 - 2 * v 0 * v 2) * (3 * v 3 / v 1) +
    (3 * v 0 * v 3 - v 1 * v 2) * (2 * v 2 / v 1) + (2 * (v 2) ^ 2 - 3 * v 1 * v 3) = 0
    by field_simp [hv1]; ring]

/-- Monotonicity of `w ↦ parabolicBMTForm b w v` when `0 ≤ bogomolovDisc v`. -/
theorem parabolicBMTForm_mono_w {b w₁ w₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ bogomolovDisc v) (hw : w₁ ≤ w₂) :
    parabolicBMTForm b w₁ v ≤ parabolicBMTForm b w₂ v := by
  rw [parabolicBMTForm_def, parabolicBMTForm_def]; nlinarith

/-- Strict monotonicity of `w ↦ parabolicBMTForm b w v` when `0 < bogomolovDisc v`. -/
theorem parabolicBMTForm_strictMono_w {b w₁ w₂ : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 < bogomolovDisc v) (hw : w₁ < w₂) :
    parabolicBMTForm b w₁ v < parabolicBMTForm b w₂ v := by
  rw [parabolicBMTForm_def, parabolicBMTForm_def]; nlinarith

/-! ### Section 4: Exponential Twist Equivariance (`e^{-tH}` Normalization) -/

/-- Parabolic coordinate transformation `(b, w) ↦ (b - t, w - t b + t² / 2)` induced on the
`(b, w)`-plane by twisting Chern characters via `tiltShift t`. -/
noncomputable def parabolicTwist (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - t, p.2 - t * p.1 + t ^ 2 / 2)

lemma parabolicTwist_def (t : ℝ) (p : ℝ × ℝ) :
    parabolicTwist t p = (p.1 - t, p.2 - t * p.1 + t ^ 2 / 2) := rfl

@[simp, grind =] lemma parabolicTwist_fst (t : ℝ) (p : ℝ × ℝ) :
    (parabolicTwist t p).1 = p.1 - t := rfl

@[simp, grind =] lemma parabolicTwist_snd (t : ℝ) (p : ℝ × ℝ) :
    (parabolicTwist t p).2 = p.2 - t * p.1 + t ^ 2 / 2 := rfl

/-- `parabolicTwist t` preserves membership in `parabolicRegion`. -/
@[grind =] theorem parabolicTwist_mem_parabolicRegion_iff (t : ℝ) (p : ℝ × ℝ) :
    parabolicTwist t p ∈ parabolicRegion ↔ p ∈ parabolicRegion := by
  rw [mem_parabolicRegion_iff, mem_parabolicRegion_iff, parabolicTwist_fst, parabolicTwist_snd]
  constructor <;> intro h <;> nlinarith

@[simp, grind =] theorem parabolicTwist_zero (p : ℝ × ℝ) : parabolicTwist 0 p = p := by ext <;> simp

/-- Additive action law for `parabolicTwist`. -/
theorem parabolicTwist_add (t₁ t₂ : ℝ) (p : ℝ × ℝ) :
    parabolicTwist (t₁ + t₂) p = parabolicTwist t₁ (parabolicTwist t₂ p) := by
  ext <;> simp only [parabolicTwist_fst, parabolicTwist_snd] <;> ring

@[simp, grind =] lemma parabolicTwist_parabolicTwist (t₁ t₂ : ℝ) (p : ℝ × ℝ) :
    parabolicTwist t₁ (parabolicTwist t₂ p) = parabolicTwist (t₁ + t₂) p :=
  (parabolicTwist_add t₁ t₂ p).symm

/-- Equivariance of `parabolicProj` under `tiltShift` when `v 0 ≠ 0`. -/
theorem parabolicProj_tiltShift {v : Fin 4 → ℝ} (t : ℝ) (hv0 : v 0 ≠ 0) :
    parabolicProj (tiltShift t v) = parabolicTwist t (parabolicProj v) := by
  ext <;> simp only [parabolicProj_fst, parabolicProj_snd, parabolicTwist_fst, parabolicTwist_snd,
    tiltShift_apply_zero, tiltShift_apply_one, tiltShift_apply_two] <;> field_simp [hv0]

/-- Exact equivariance of `parabolicSlope` under `(parabolicTwist t, tiltShift t)`. -/
theorem parabolicSlope_tiltShift (t b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicSlope (parabolicTwist t (b, w)).1 (parabolicTwist t (b, w)).2 (tiltShift t v) =
      parabolicSlope b w v + ((-t : ℝ) : WithTop ℝ) := by
  have hden : tiltShift t v 1 - (parabolicTwist t (b, w)).1 * tiltShift t v 0 =
      v 1 - b * v 0 := by
    simp only [tiltShift_apply_zero, tiltShift_apply_one, parabolicTwist_fst]; ring
  by_cases h0 : v 1 - b * v 0 = 0
  · rw [parabolicSlope_eq_top_iff.mpr (hden.trans h0), parabolicSlope_eq_top_iff.mpr h0,
      WithTop.top_add]
  · rw [parabolicSlope_of_ne_zero (h0 ∘ hden.symm.trans), parabolicSlope_of_ne_zero h0,
      ← WithTop.coe_add, WithTop.coe_eq_coe, hden, div_eq_iff h0]
    have hmul : ((v 2 - w * v 0) / (v 1 - b * v 0) + -t) * (v 1 - b * v 0) =
        v 2 - w * v 0 - t * (v 1 - b * v 0) := by rw [add_mul, div_mul_cancel₀ _ h0]; ring
    rw [hmul]; simp only [tiltShift_apply_zero, tiltShift_apply_two, parabolicTwist_snd]; ring

/-- Exact invariance of `parabolicBMTForm` under `(parabolicTwist t, tiltShift t)`. -/
theorem parabolicBMTForm_tiltShift (t b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicBMTForm (parabolicTwist t (b, w)).1 (parabolicTwist t (b, w)).2 (tiltShift t v) =
      parabolicBMTForm b w v := by
  rw [parabolicBMTForm_def, parabolicBMTForm_def, bogomolovDisc_tiltShift, tiltShift_tiltShift]
  simp only [parabolicTwist_fst, parabolicTwist_snd, sub_add_cancel]; ring

/-! ### Section 5: Strict Lorentzian Discriminant Contraction -/

private lemma parabolic_disc_add_identity {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v) :
    (u 1 - b * u 0) * (v 1 - b * v 0) *
        (bogomolovDisc (u + v) - bogomolovDisc u - bogomolovDisc v) =
      (v 1 - b * v 0) ^ 2 * bogomolovDisc u + (u 1 - b * u 0) ^ 2 * bogomolovDisc v +
        (2 * w - b ^ 2) * (u 0 * v 1 - v 0 * u 1) ^ 2 := by
  have hcross := (parabolicSlope_eq_iff hu hv).mp hslope
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  set α := Real.sqrt (2 * w - b ^ 2)
  have hα : α ^ 2 = 2 * w - b ^ 2 := Real.sq_sqrt h2w.le
  have heq : (tiltShift b u 2 - (α ^ 2 / 2) * tiltShift b u 0) * tiltShift b v 1 =
      (tiltShift b v 2 - (α ^ 2 / 2) * tiltShift b v 0) * tiltShift b u 1 := by
    simp only [tiltShift_apply_zero, tiltShift_apply_one, tiltShift_apply_two, hα]; linarith
  have hid := epsDisc_bilinear_identity (ε := 0) heq
  simp only [epsDisc_zero, tiltShift_apply_zero, tiltShift_apply_one, hα, sub_zero] at hid
  have hdet : u 0 * (v 1 - b * v 0) - v 0 * (u 1 - b * u 0) = u 0 * v 1 - v 0 * u 1 := by ring
  rwa [hdet] at hid

/-- Nonnegativity of `bogomolovDisc (u + v)` for equal-slope summands in `parabolicRegion`. -/
theorem bogomolovDisc_add_nonneg {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) : 0 ≤ bogomolovDisc (u + v) := by
  have hid := parabolic_disc_add_identity hbw hu hv hslope
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  have hrhs := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (v 1 - b * v 0)) hdu)
    (mul_nonneg (sq_nonneg (u 1 - b * u 0)) hdv))
    (mul_nonneg h2w.le (sq_nonneg (u 0 * v 1 - v 0 * u 1)))
  nlinarith [mul_pos hu hv]

/-- Left Lorentzian monotonicity: `bogomolovDisc u ≤ bogomolovDisc (u + v)` on a wall in `U`. -/
theorem bogomolovDisc_le_add_left {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) :
    bogomolovDisc u ≤ bogomolovDisc (u + v) := by
  have hid := parabolic_disc_add_identity hbw hu hv hslope
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  have hterm := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (v 1 - b * v 0)) hdu)
    (mul_nonneg (mul_pos hu (add_pos hu hv)).le hdv))
    (mul_nonneg h2w.le (sq_nonneg (u 0 * v 1 - v 0 * u 1)))
  nlinarith [mul_pos hu hv]

/-- Right Lorentzian monotonicity: `bogomolovDisc v ≤ bogomolovDisc (u + v)` on a wall in `U`. -/
theorem bogomolovDisc_le_add_right {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) :
    bogomolovDisc v ≤ bogomolovDisc (u + v) := by
  rw [add_comm u v]; exact bogomolovDisc_le_add_left hbw hv hu hslope.symm hdv hdu

/-- Sharp equality criterion for `bogomolovDisc u = bogomolovDisc (u + v)` on a wall in `U`. -/
theorem bogomolovDisc_eq_add_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) :
    bogomolovDisc u = bogomolovDisc (u + v) ↔
      bogomolovDisc u = 0 ∧ bogomolovDisc v = 0 ∧ u 0 * v 1 = v 0 * u 1 := by
  have hid := parabolic_disc_add_identity hbw hu hv hslope
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  have hdiff : (u 1 - b * u 0) * (v 1 - b * v 0) * (bogomolovDisc (u + v) - bogomolovDisc u) =
      (v 1 - b * v 0) ^ 2 * bogomolovDisc u +
        (u 1 - b * u 0) * (u 1 - b * u 0 + (v 1 - b * v 0)) * bogomolovDisc v +
        (2 * w - b ^ 2) * (u 0 * v 1 - v 0 * u 1) ^ 2 := by linarith
  have ht1 : 0 ≤ (v 1 - b * v 0) ^ 2 * bogomolovDisc u := mul_nonneg (sq_nonneg _) hdu
  have ht2 : 0 ≤ (u 1 - b * u 0) * (u 1 - b * u 0 + (v 1 - b * v 0)) * bogomolovDisc v :=
    mul_nonneg (mul_pos hu (add_pos hu hv)).le hdv
  have ht3 : 0 ≤ (2 * w - b ^ 2) * (u 0 * v 1 - v 0 * u 1) ^ 2 := mul_nonneg h2w.le (sq_nonneg _)
  constructor
  · intro heq; rw [← heq, sub_self, mul_zero] at hdiff
    have hz1 : (v 1 - b * v 0) ^ 2 * bogomolovDisc u = 0 := by linarith
    have hz2 : (u 1 - b * u 0) * (u 1 - b * u 0 + (v 1 - b * v 0)) * bogomolovDisc v = 0 := by
      linarith
    have hz3 : (2 * w - b ^ 2) * (u 0 * v 1 - v 0 * u 1) ^ 2 = 0 := by linarith
    refine ⟨(mul_eq_zero.mp hz1).resolve_left (pow_ne_zero 2 hv.ne'),
      (mul_eq_zero.mp hz2).resolve_left (mul_pos hu (add_pos hu hv)).ne', ?_⟩
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left h2w.ne')]
  · rintro ⟨hu0, hv0, hdet⟩
    rw [hu0, hv0, sub_eq_zero.mpr hdet] at hdiff; nlinarith [mul_pos hu hv]

/-- Sharp strict-contraction criterion `bogomolovDisc u < bogomolovDisc (u + v)` on a wall. -/
theorem bogomolovDisc_lt_add_iff {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) :
    bogomolovDisc u < bogomolovDisc (u + v) ↔
      ¬ (bogomolovDisc u = 0 ∧ bogomolovDisc v = 0 ∧ u 0 * v 1 = v 0 * u 1) := by
  rw [lt_iff_le_and_ne, ← bogomolovDisc_eq_add_iff hbw hu hv hslope hdu hdv]
  exact ⟨And.right, fun hne ↦ ⟨bogomolovDisc_le_add_left hbw hu hv hslope hdu hdv, hne⟩⟩

private lemma rank_ne_zero_of_disc_zero {b : ℝ} {u : Fin 4 → ℝ}
    (hu : 0 < u 1 - b * u 0) (hdu : bogomolovDisc u = 0) : u 0 ≠ 0 := by
  intro h0; rw [bogomolovDisc_def, h0] at hdu
  have h1 : 0 < u 1 := by rw [h0, mul_zero, sub_zero] at hu; exact hu
  nlinarith

/-- When `bogomolovDisc u = bogomolovDisc (u + v)` on a wall in `U`, all three discriminants vanish
and `(u 0, u 1, u 2)` is proportional to `(v 0, v 1, v 2)`. -/
theorem bogomolovDisc_eq_add_imp_proportional {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v)
    (heq : bogomolovDisc u = bogomolovDisc (u + v)) :
    bogomolovDisc u = 0 ∧ bogomolovDisc v = 0 ∧ bogomolovDisc (u + v) = 0 ∧
      u 0 * v 1 = v 0 * u 1 ∧ u 1 * v 2 = v 1 * u 2 ∧ u 0 * v 2 = v 0 * u 2 := by
  obtain ⟨hdu0, hdv0, h01⟩ := (bogomolovDisc_eq_add_iff hbw hu hv hslope hdu hdv).mp heq
  have hu0_ne := rank_ne_zero_of_disc_zero hu hdu0
  have hv0_ne := rank_ne_zero_of_disc_zero hv hdv0
  have h02 : u 0 * v 2 = v 0 * u 2 := by
    rw [bogomolovDisc_def] at hdu0 hdv0
    have hmul : 2 * u 0 * v 0 * (u 0 * v 2 - v 0 * u 2) =
        (u 0 * v 1 - v 0 * u 1) * (u 0 * v 1 + v 0 * u 1) := by
      linear_combination (v 0) ^ 2 * hdu0 - (u 0) ^ 2 * hdv0
    rw [sub_eq_zero.mpr h01, zero_mul] at hmul
    have hnz : 2 * u 0 * v 0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hu0_ne) hv0_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
  have h12 : u 1 * v 2 = v 1 * u 2 := by
    have hmul : u 0 * (u 1 * v 2 - v 1 * u 2) = u 1 * (u 0 * v 2) - u 2 * (u 0 * v 1) := by ring
    rw [h02, h01] at hmul
    have hz : u 0 * (u 1 * v 2 - v 1 * u 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu0_ne)
  exact ⟨hdu0, hdv0, heq.symm.trans hdu0, h01, h12, h02⟩

/-- Lorentzian discriminant dichotomy on a wall in `parabolicRegion`: either both summands have
strictly smaller discriminant than `u + v`, or all three discriminants vanish and `(u 0, u 1, u 2)`
and `(v 0, v 1, v 2)` are proportional. -/
theorem bogomolovDisc_strict_lt_of_add_equal_slope {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hu : 0 < u 1 - b * u 0) (hv : 0 < v 1 - b * v 0)
    (hslope : parabolicSlope b w u = parabolicSlope b w v)
    (hdu : 0 ≤ bogomolovDisc u) (hdv : 0 ≤ bogomolovDisc v) :
    (bogomolovDisc u < bogomolovDisc (u + v) ∧ bogomolovDisc v < bogomolovDisc (u + v)) ∨
      (bogomolovDisc u = 0 ∧ bogomolovDisc v = 0 ∧ bogomolovDisc (u + v) = 0 ∧
        u 0 * v 1 = v 0 * u 1 ∧ u 1 * v 2 = v 1 * u 2 ∧ u 0 * v 2 = v 0 * u 2) := by
  rcases (bogomolovDisc_le_add_left hbw hu hv hslope hdu hdv).eq_or_lt with heq | hlt
  · exact Or.inr (bogomolovDisc_eq_add_imp_proportional hbw hu hv hslope hdu hdv heq)
  · refine Or.inl ⟨hlt, ?_⟩
    rw [add_comm u v, bogomolovDisc_lt_add_iff hbw hv hu hslope.symm hdv hdu]
    have hnot := (bogomolovDisc_lt_add_iff hbw hu hv hslope hdu hdv).mp hlt
    exact fun ⟨hv0, hu0, h10⟩ ↦ hnot ⟨hu0, hv0, h10.symm⟩

/-! ### Section 6: Safe Line `ℓ_v` and Safe Area `U_v` -/

private lemma slope_shift_denom_identity {b w : ℝ} {v : Fin 4 → ℝ} (hden : v 1 - b * v 0 ≠ 0) :
    2 * (v 1 - b * v 0) * (v 1 - ((v 2 - w * v 0) / (v 1 - b * v 0)) * v 0) =
      bogomolovDisc v + (v 1 - b * v 0) ^ 2 + (2 * w - b ^ 2) * (v 0) ^ 2 := by
  rw [bogomolovDisc_def]; field_simp [hden]; ring

/-- Boundary intersection abscissae `(a_v, b_v)` of the safe line `ℓ_v` with `∂U`. -/
noncomputable def safeLineRoots (H3 : ℝ) (v : Fin 4 → ℝ) : ℝ × ℝ :=
  if v 0 = 0 then (v 2 / v 1 - v 1 / (2 * H3), v 2 / v 1 + v 1 / (2 * H3))
  else
    let t := Real.sqrt (H3 * bogomolovDisc v / (H3 + v 0))
    let bv := (v 1 - t) / v 0
    (bv - t / H3, bv)

lemma safeLineRoots_def (H3 : ℝ) (v : Fin 4 → ℝ) :
    safeLineRoots H3 v =
      if v 0 = 0 then (v 2 / v 1 - v 1 / (2 * H3), v 2 / v 1 + v 1 / (2 * H3))
      else
        let t := Real.sqrt (H3 * bogomolovDisc v / (H3 + v 0))
        let bv := (v 1 - t) / v 0
        (bv - t / H3, bv) := rfl

/-- Value `ℓ_v(b) = ((a_v + b_v) / 2) b - a_v b_v / 2` of the safe line of `v`. -/
noncomputable def safeLineVal (H3 : ℝ) (v : Fin 4 → ℝ) (b : ℝ) : ℝ :=
  let r := safeLineRoots H3 v
  ((r.1 + r.2) / 2) * b - r.1 * r.2 / 2

lemma safeLineVal_def (H3 : ℝ) (v : Fin 4 → ℝ) (b : ℝ) :
    safeLineVal H3 v b =
      ((safeLineRoots H3 v).1 + (safeLineRoots H3 v).2) / 2 * b -
        (safeLineRoots H3 v).1 * (safeLineRoots H3 v).2 / 2 := rfl

/-- Safe area `U_v = {(b, w) ∈ U | 0 < v 1 - b * v 0 ∧ safeLineVal H3 v b < w}`. -/
def safeArea (H3 : ℝ) (v : Fin 4 → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ parabolicRegion ∧ 0 < v 1 - p.1 * v 0 ∧ safeLineVal H3 v p.1 < p.2}

lemma safeArea_def (H3 : ℝ) (v : Fin 4 → ℝ) :
    safeArea H3 v =
      {p | p ∈ parabolicRegion ∧ 0 < v 1 - p.1 * v 0 ∧ safeLineVal H3 v p.1 < p.2} := rfl

@[simp, grind =] lemma mem_safeArea_iff {H3 : ℝ} {v : Fin 4 → ℝ} {p : ℝ × ℝ} :
    p ∈ safeArea H3 v ↔
      p ∈ parabolicRegion ∧ 0 < v 1 - p.1 * v 0 ∧ safeLineVal H3 v p.1 < p.2 := Iff.rfl

/-- Chord and incidence equations for `(a_v, b_v) = safeLineRoots H3 v`. -/
theorem safeLineRoots_spec {H3 : ℝ} {v : Fin 4 → ℝ}
    (hH3 : 0 < H3) (hv0 : 0 ≤ v 0) (hv1 : v 0 = 0 → 0 < v 1) (hΔ : 0 ≤ bogomolovDisc v) :
    let r := safeLineRoots H3 v
    r.1 ≤ r.2 ∧ H3 * (r.2 - r.1) = v 1 - r.2 * v 0 ∧
      2 * v 2 = (r.1 + r.2) * v 1 - r.1 * r.2 * v 0 := by
  dsimp only; rw [safeLineRoots_def]
  split_ifs with h0
  · have hv1p : 0 < v 1 := hv1 h0
    refine ⟨by linarith [div_pos hv1p (show (0 : ℝ) < 2 * H3 by linarith)], ?_, ?_⟩
    · rw [h0]; field_simp [hH3.ne']; ring
    · rw [h0]; field_simp [hv1p.ne']; ring
  · have hv0p : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm h0)
    have hsum : 0 < H3 + v 0 := by linarith
    have harg : 0 ≤ H3 * bogomolovDisc v / (H3 + v 0) := div_nonneg (mul_nonneg hH3.le hΔ) hsum.le
    generalize ht_def : Real.sqrt (H3 * bogomolovDisc v / (H3 + v 0)) = t
    have ht_nonneg : 0 ≤ t := ht_def ▸ Real.sqrt_nonneg _
    have ht_sq : (H3 + v 0) * t ^ 2 = H3 * ((v 1) ^ 2 - 2 * v 0 * v 2) := by
      have hsq : t ^ 2 = H3 * bogomolovDisc v / (H3 + v 0) := ht_def ▸ Real.sq_sqrt harg
      rw [hsq, bogomolovDisc_def, mul_div_cancel₀ _ hsum.ne']
    refine ⟨by linarith [div_nonneg ht_nonneg hH3.le], ?_, ?_⟩
    · dsimp only; field_simp [hH3.ne', hv0p.ne']; ring
    · dsimp only; field_simp [hH3.ne', hv0p.ne']; nlinarith

/-- Uniqueness of `(a_v, b_v) = safeLineRoots H3 v` among pairs `(a, b)` with `a ≤ b` satisfying
`H3 * (b - a) = v 1 - b * v 0` and `2 * v 2 = (a + b) * v 1 - a * b * v 0`. -/
theorem safeLineRoots_unique {H3 a b : ℝ} {v : Fin 4 → ℝ}
    (hH3 : 0 < H3) (hv0 : 0 ≤ v 0) (hv1 : v 0 = 0 → 0 < v 1) (hab : a ≤ b)
    (hchord : H3 * (b - a) = v 1 - b * v 0) (hinc : 2 * v 2 = (a + b) * v 1 - a * b * v 0) :
    (a, b) = safeLineRoots H3 v := by
  rw [safeLineRoots_def]; split_ifs with h0
  · have hv1p : 0 < v 1 := hv1 h0
    rw [h0, mul_zero, sub_zero] at hchord hinc
    have hdiff : b - a = v 1 / H3 := by rw [eq_div_iff hH3.ne']; linarith
    have hsum : a + b = 2 * v 2 / v 1 := by rw [eq_div_iff hv1p.ne']; linarith
    have hhalf : v 1 / (2 * H3) = (v 1 / H3) / 2 := by ring
    have hmid : v 2 / v 1 = (2 * v 2 / v 1) / 2 := by ring
    ext <;> dsimp only <;> linarith
  · have hv0p : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm h0)
    have hsum : 0 < H3 + v 0 := by linarith
    set s := v 1 - b * v 0
    have hs_nonneg : 0 ≤ s := by linarith [mul_nonneg hH3.le (sub_nonneg.mpr hab)]
    have hb_eq : b = (v 1 - s) / v 0 := by dsimp only [s]; field_simp [hv0p.ne']; ring
    have ha_eq : a = b - s / H3 := by
      have h1 : b - a = s / H3 := by rw [eq_div_iff hH3.ne']; linarith
      linarith
    have hs_sq : s ^ 2 = H3 * bogomolovDisc v / (H3 + v 0) := by
      rw [eq_div_iff hsum.ne', bogomolovDisc_def]
      have hpoly : H3 * v 0 * ((a + b) * v 1 - a * b * v 0 - 2 * v 2) =
          H3 * ((v 1) ^ 2 - 2 * v 0 * v 2) - (H3 + v 0) * s ^ 2 := by
        rw [ha_eq, hb_eq]; field_simp [hH3.ne', hv0p.ne']; ring
      rw [← hinc, sub_self, mul_zero] at hpoly; linarith
    have hs_sqrt : s = Real.sqrt (H3 * bogomolovDisc v / (H3 + v 0)) := by
      rw [← hs_sq, Real.sqrt_sq hs_nonneg]
    ext <;> dsimp only <;> rw [← hs_sqrt]
    · rw [← hb_eq, ← ha_eq]
    · rw [← hb_eq]

/-- Explicit rank-zero safe-line formula: when `v 0 = 0`,
`safeLineVal H3 v b = (v 2 / v 1) b + (1 / 8) (v 1 / H3)² - (1 / 2) (v 2 / v 1)²`. -/
theorem safeLineVal_rankZero {H3 : ℝ} {v : Fin 4 → ℝ} (b : ℝ) (hv0 : v 0 = 0) :
    safeLineVal H3 v b =
      (v 2 / v 1) * b + (1 / 8) * (v 1 / H3) ^ 2 - (1 / 2) * (v 2 / v 1) ^ 2 := by
  simp only [safeLineVal_def, safeLineRoots_def, hv0, ↓reduceIte]; ring

/-- `safeArea H3 v` is a subset of `parabolicRegion`. -/
theorem safeArea_subset_parabolicRegion (H3 : ℝ) (v : Fin 4 → ℝ) :
    safeArea H3 v ⊆ parabolicRegion := fun _ hp ↦ hp.1

/-- `safeArea H3 v` is nonempty whenever `v 0 ≠ 0` or `0 < v 1`. -/
theorem safeArea_nonempty (H3 : ℝ) {v : Fin 4 → ℝ} (hv : v 0 ≠ 0 ∨ 0 < v 1) :
    (safeArea H3 v).Nonempty := by
  by_cases hv0 : v 0 = 0
  · have hv1 : 0 < v 1 := hv.resolve_left (not_not.mpr hv0)
    refine ⟨(0, max 0 (safeLineVal H3 v 0) + 1), ?_⟩
    rw [mem_safeArea_iff, mem_parabolicRegion_iff, hv0]; dsimp only
    exact ⟨by linarith [le_max_left 0 (safeLineVal H3 v 0)], by linarith,
      by linarith [le_max_right 0 (safeLineVal H3 v 0)]⟩
  · set b := (v 1 - 1) / v 0
    refine ⟨(b, max (b ^ 2 / 2) (safeLineVal H3 v b) + 1), ?_⟩
    rw [mem_safeArea_iff, mem_parabolicRegion_iff]; dsimp only
    have hden : v 1 - b * v 0 = 1 := by dsimp only [b]; field_simp [hv0]; ring
    exact ⟨by linarith [le_max_left (b ^ 2 / 2) (safeLineVal H3 v b)], by linarith,
      by linarith [le_max_right (b ^ 2 / 2) (safeLineVal H3 v b)]⟩

/-- Zero-discriminant specialization of `safeArea`: when `0 < v 0` and `bogomolovDisc v = 0`,
`safeArea H3 v` equals `{(b, w) ∈ U | b < v 1 / v 0}`. -/
theorem safeArea_of_bogomolovDisc_eq_zero (H3 : ℝ) {v : Fin 4 → ℝ}
    (hv0 : 0 < v 0) (hΔ0 : bogomolovDisc v = 0) (p : ℝ × ℝ) :
    p ∈ safeArea H3 v ↔ p ∈ parabolicRegion ∧ p.1 < v 1 / v 0 := by
  rw [mem_safeArea_iff, mem_parabolicRegion_iff]
  have hlt_iff : 0 < v 1 - p.1 * v 0 ↔ p.1 < v 1 / v 0 := by
    rw [lt_div_iff₀ hv0]; constructor <;> intro h <;> linarith
  rw [hlt_iff]
  have hval : safeLineVal H3 v p.1 = p.1 ^ 2 / 2 - (p.1 - v 1 / v 0) ^ 2 / 2 := by
    simp only [safeLineVal_def, safeLineRoots_def, hv0.ne', ↓reduceIte, hΔ0, mul_zero,
      zero_div, Real.sqrt_zero]; ring
  have hexcess : 0 ≤ (p.1 - v 1 / v 0) ^ 2 / 2 := div_nonneg (sq_nonneg _) two_pos.le
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by rw [hval]; linarith⟩⟩

/-- Boundary intersection abscissae `(a₁, b₁)` with `∂U` of the wall line through `(b, w)` of
slope `m = (v 2 - w * v 0) / (v 1 - b * v 0)`. -/
noncomputable def parabolicWallRoots (b w : ℝ) (v : Fin 4 → ℝ) : ℝ × ℝ :=
  let m := (v 2 - w * v 0) / (v 1 - b * v 0)
  let r := Real.sqrt ((m - b) ^ 2 + (2 * w - b ^ 2))
  (m - r, m + r)

lemma parabolicWallRoots_def (b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicWallRoots b w v =
      let m := (v 2 - w * v 0) / (v 1 - b * v 0)
      let r := Real.sqrt ((m - b) ^ 2 + (2 * w - b ^ 2))
      (m - r, m + r) := rfl

private lemma wallRoots_data {b w : ℝ} {v : Fin 4 → ℝ}
    (hΔ : 0 ≤ bogomolovDisc v) (hbw : (b, w) ∈ parabolicRegion) (hden : 0 < v 1 - b * v 0) :
    ∃ m r : ℝ, m = (v 2 - w * v 0) / (v 1 - b * v 0) ∧ 0 < r ∧
      r ^ 2 = m ^ 2 - 2 * m * b + 2 * w ∧ 0 < v 1 - m * v 0 ∧
      v 0 * w = v 2 - m * v 1 + m * b * v 0 ∧
      (parabolicWallRoots b w v).2 - (parabolicWallRoots b w v).1 = 2 * r ∧
      (parabolicWallRoots b w v).2 = m + r := by
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  have hid := slope_shift_denom_identity (b := b) (w := w) hden.ne'
  have hmul := div_mul_cancel₀ (v 2 - w * v 0) hden.ne'
  generalize hm_def : (v 2 - w * v 0) / (v 1 - b * v 0) = m0 at hid hmul
  have hr_arg : 0 < (m0 - b) ^ 2 + (2 * w - b ^ 2) := add_pos_of_nonneg_of_pos (sq_nonneg _) h2w
  generalize hr_def : Real.sqrt ((m0 - b) ^ 2 + (2 * w - b ^ 2)) = r0
  refine ⟨m0, r0, rfl, hr_def ▸ Real.sqrt_pos.mpr hr_arg,
    by linarith [hr_def ▸ Real.sq_sqrt hr_arg.le],
    by nlinarith [sq_pos_of_ne_zero hden.ne', sq_nonneg (v 0)], by linarith, ?_, ?_⟩
  · rw [parabolicWallRoots_def]; dsimp only; rw [hm_def, hr_def]; ring
  · rw [parabolicWallRoots_def]; dsimp only; rw [hm_def, hr_def]

/-- Chord-length characterization of `safeArea`: for `(b, w) ∈ U` with `0 < v 1 - b * v 0`,
`(b, w) ∈ safeArea H3 v` iff the wall chord width `b₁ - a₁` exceeds `b_v - a_v`. -/
theorem safeArea_iff_chord_gt {H3 b w : ℝ} {v : Fin 4 → ℝ}
    (hH3 : 0 < H3) (hv0 : 0 ≤ v 0) (hv1 : v 0 = 0 → 0 < v 1) (hΔ : 0 ≤ bogomolovDisc v)
    (hbw : (b, w) ∈ parabolicRegion) (hden : 0 < v 1 - b * v 0) :
    (b, w) ∈ safeArea H3 v ↔
      (safeLineRoots H3 v).2 - (safeLineRoots H3 v).1 <
        (parabolicWallRoots b w v).2 - (parabolicWallRoots b w v).1 := by
  rw [mem_safeArea_iff]
  obtain ⟨m, r, hm_eq, hr_pos, hr_sq, hm_pos, hmw, hw_diff, _⟩ := wallRoots_data hΔ hbw hden
  rw [hw_diff]; clear hw_diff
  rcases hv0.eq_or_lt with h0 | hv0p
  · have h0' : v 0 = 0 := h0.symm
    have hm_val : m = v 2 / v 1 := by rw [hm_eq, h0']; ring
    have hs_diff : (safeLineRoots H3 v).2 - (safeLineRoots H3 v).1 = v 1 / H3 := by
      simp only [safeLineRoots_def, h0', ↓reduceIte]; ring
    rw [hs_diff, safeLineVal_rankZero b h0', ← hm_val]; dsimp only
    have h8 : 8 * (w - (m * b + 1 / 8 * (v 1 / H3) ^ 2 - 1 / 2 * m ^ 2)) =
        (2 * r) ^ 2 - (v 1 / H3) ^ 2 := by linear_combination -4 * hr_sq
    have hiff : m * b + 1 / 8 * (v 1 / H3) ^ 2 - 1 / 2 * m ^ 2 < w ↔ v 1 / H3 < 2 * r := by
      rw [← sq_lt_sq₀ (div_pos (hv1 h0') hH3).le (mul_pos two_pos hr_pos).le]
      constructor <;> intro h <;> linarith
    exact ⟨fun ⟨_, _, h⟩ ↦ hiff.mp h, fun h ↦ ⟨hbw, hden, hiff.mpr h⟩⟩
  · have hspec := safeLineRoots_spec hH3 hv0 hv1 hΔ; dsimp only at hspec
    rcases hrt : safeLineRoots H3 v with ⟨av, bv⟩
    rw [hrt] at hspec; dsimp only at hspec ⊢; rcases hspec with ⟨hle, hchord, hinc⟩
    have hsval : safeLineVal H3 v b = ((av + bv) / 2) * b - av * bv / 2 := by
      rw [safeLineVal_def, hrt]
    rw [hsval]; clear hrt hsval
    have hmv_nonneg : 0 ≤ v 1 - ((av + bv) / 2) * v 0 := by
      have hbv_nonneg : 0 ≤ v 1 - bv * v 0 := by linarith [mul_nonneg hH3.le (sub_nonneg.mpr hle)]
      have hmid : v 1 - ((av + bv) / 2) * v 0 = (v 1 - bv * v 0) + (bv - av) / 2 * v 0 := by ring
      rw [hmid]
      exact add_nonneg hbv_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hle) two_pos.le) hv0p.le)
    have hval_diff : v 0 * (w - ((av + bv) / 2 * b - av * bv / 2)) =
        ((av + bv) / 2 - m) * (v 1 - b * v 0) := by linear_combination hmw + hinc / 2
    have hsq_diff : (v 0) ^ 2 * ((2 * r) ^ 2 - (bv - av) ^ 2) =
        4 * ((v 1 - m * v 0) ^ 2 - (v 1 - ((av + bv) / 2) * v 0) ^ 2) := by
      linear_combination 4 * (v 0) ^ 2 * hr_sq + 8 * v 0 * hmw + 4 * v 0 * hinc
    have hiff : (av + bv) / 2 * b - av * bv / 2 < w ↔ bv - av < 2 * r :=
      calc (av + bv) / 2 * b - av * bv / 2 < w
        _ ↔ 0 < w - ((av + bv) / 2 * b - av * bv / 2) := sub_pos.symm
        _ ↔ 0 < v 0 * (w - ((av + bv) / 2 * b - av * bv / 2)) :=
            (mul_pos_iff_of_pos_left hv0p).symm
        _ ↔ 0 < ((av + bv) / 2 - m) * (v 1 - b * v 0) := by rw [hval_diff]
        _ ↔ 0 < (av + bv) / 2 - m := mul_pos_iff_of_pos_right hden
        _ ↔ 0 < ((av + bv) / 2 - m) * v 0 := (mul_pos_iff_of_pos_right hv0p).symm
        _ ↔ v 1 - (av + bv) / 2 * v 0 < v 1 - m * v 0 := by constructor <;> intro h <;> linarith
        _ ↔ (v 1 - (av + bv) / 2 * v 0) ^ 2 < (v 1 - m * v 0) ^ 2 :=
            (sq_lt_sq₀ hmv_nonneg hm_pos.le).symm
        _ ↔ 0 < 4 * ((v 1 - m * v 0) ^ 2 - (v 1 - (av + bv) / 2 * v 0) ^ 2) := by
            constructor <;> intro h <;> linarith
        _ ↔ 0 < (v 0) ^ 2 * ((2 * r) ^ 2 - (bv - av) ^ 2) := by rw [← hsq_diff]
        _ ↔ 0 < (2 * r) ^ 2 - (bv - av) ^ 2 :=
            mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hv0p.ne')
        _ ↔ (bv - av) ^ 2 < (2 * r) ^ 2 := sub_pos
        _ ↔ bv - av < 2 * r := sq_lt_sq₀ (sub_nonneg.mpr hle) (mul_pos two_pos hr_pos).le
    exact ⟨fun ⟨_, _, h⟩ ↦ hiff.mp h, fun h ↦ ⟨hbw, hden, hiff.mpr h⟩⟩

/-- Shifted-denominator chord inequality for `safeArea`: for `(b, w) ∈ U` with
`0 < v 1 - b * v 0` and `(a₁, b₁) = parabolicWallRoots b w v`, `(b, w) ∈ safeArea H3 v` iff
`v 1 - b₁ * v 0 < H3 * (b₁ - a₁)`. -/
theorem safeArea_iff_wallRoots_ineq {H3 b w : ℝ} {v : Fin 4 → ℝ}
    (hH3 : 0 < H3) (hv0 : 0 ≤ v 0) (hv1 : v 0 = 0 → 0 < v 1) (hΔ : 0 ≤ bogomolovDisc v)
    (hbw : (b, w) ∈ parabolicRegion) (hden : 0 < v 1 - b * v 0) :
    (b, w) ∈ safeArea H3 v ↔
      v 1 - (parabolicWallRoots b w v).2 * v 0 <
        H3 * ((parabolicWallRoots b w v).2 - (parabolicWallRoots b w v).1) := by
  rw [safeArea_iff_chord_gt hH3 hv0 hv1 hΔ hbw hden]
  obtain ⟨m, r, _, hr_pos, hr_sq, hm_pos, hmw, hw_diff, hw2⟩ := wallRoots_data hΔ hbw hden
  have hspec := safeLineRoots_spec hH3 hv0 hv1 hΔ; dsimp only at hspec
  rcases hrt : safeLineRoots H3 v with ⟨av, bv⟩
  rw [hrt] at hspec; dsimp only at hspec ⊢; rcases hspec with ⟨hle, hchord, hinc⟩
  rw [hw_diff, hw2]; clear hrt hw_diff hw2
  rcases hv0.eq_or_lt with h0 | hv0p
  · rw [← h0, mul_zero, sub_zero] at hchord ⊢; rw [← hchord]
    exact calc bv - av < 2 * r
      _ ↔ 0 < 2 * r - (bv - av) := sub_pos.symm
      _ ↔ 0 < H3 * (2 * r - (bv - av)) := (mul_pos_iff_of_pos_left hH3).symm
      _ ↔ H3 * (bv - av) < H3 * (2 * r) := by rw [mul_sub, sub_pos]
  · have hr_v0 : (v 0 * r) ^ 2 = (v 1 - m * v 0) ^ 2 - bogomolovDisc v := by
      rw [bogomolovDisc_def]; linear_combination (v 0) ^ 2 * hr_sq + 2 * v 0 * hmw
    have hbv_sq : H3 * (H3 + v 0) * (bv - av) ^ 2 = bogomolovDisc v := by
      rw [bogomolovDisc_def]
      linear_combination (H3 * (bv - av) + v 1 - av * v 0) * hchord + v 0 * hinc
    have hkey' : ((2 * H3 + v 0) * r) ^ 2 - (v 1 - m * v 0) ^ 2 =
        H3 * (H3 + v 0) * ((2 * r) ^ 2 - (bv - av) ^ 2) := by linear_combination hr_v0 + hbv_sq
    have hcoeff : 0 < H3 * (H3 + v 0) := mul_pos hH3 (by linarith)
    have hrhs_pos : 0 < (2 * H3 + v 0) * r := mul_pos (by linarith) hr_pos
    exact calc bv - av < 2 * r
      _ ↔ (bv - av) ^ 2 < (2 * r) ^ 2 :=
          (sq_lt_sq₀ (sub_nonneg.mpr hle) (mul_pos two_pos hr_pos).le).symm
      _ ↔ 0 < (2 * r) ^ 2 - (bv - av) ^ 2 := sub_pos.symm
      _ ↔ 0 < H3 * (H3 + v 0) * ((2 * r) ^ 2 - (bv - av) ^ 2) :=
          (mul_pos_iff_of_pos_left hcoeff).symm
      _ ↔ 0 < ((2 * H3 + v 0) * r) ^ 2 - (v 1 - m * v 0) ^ 2 := by rw [hkey']
      _ ↔ (v 1 - m * v 0) ^ 2 < ((2 * H3 + v 0) * r) ^ 2 := sub_pos
      _ ↔ v 1 - m * v 0 < (2 * H3 + v 0) * r := sq_lt_sq₀ hm_pos.le hrhs_pos.le
      _ ↔ v 1 - (m + r) * v 0 < H3 * (2 * r) := by constructor <;> intro h <;> linarith

/-! ### Section 7: Unified Parabolic Reduction -/

/-- Unified parabolic reduction point `(b', w') = (λ, w + λ (λ - b))` where
`λ = (v 2 - w * v 0) / (v 1 - b * v 0)` is the slope of `v` at `(b, w)`. -/
noncomputable def parabolicReductionPoint (b w : ℝ) (v : Fin 4 → ℝ) : ℝ × ℝ :=
  let lam := (v 2 - w * v 0) / (v 1 - b * v 0)
  (lam, w + lam * (lam - b))

lemma parabolicReductionPoint_def (b w : ℝ) (v : Fin 4 → ℝ) :
    parabolicReductionPoint b w v =
      let lam := (v 2 - w * v 0) / (v 1 - b * v 0)
      (lam, w + lam * (lam - b)) := rfl

@[simp, grind =] lemma parabolicReductionPoint_fst (b w : ℝ) (v : Fin 4 → ℝ) :
    (parabolicReductionPoint b w v).1 = (v 2 - w * v 0) / (v 1 - b * v 0) := rfl

@[simp, grind =] lemma parabolicReductionPoint_snd (b w : ℝ) (v : Fin 4 → ℝ) :
    (parabolicReductionPoint b w v).2 =
      w + ((v 2 - w * v 0) / (v 1 - b * v 0)) * ((v 2 - w * v 0) / (v 1 - b * v 0) - b) := rfl

/-- For any `(b, w) ∈ parabolicRegion`, `parabolicReductionPoint b w v ∈ parabolicRegion`. -/
theorem parabolicReductionPoint_mem_parabolicRegion {b w : ℝ} (v : Fin 4 → ℝ)
    (hbw : (b, w) ∈ parabolicRegion) : parabolicReductionPoint b w v ∈ parabolicRegion := by
  rw [mem_parabolicRegion_iff] at hbw ⊢
  rw [parabolicReductionPoint_fst, parabolicReductionPoint_snd]
  nlinarith [sq_nonneg ((v 2 - w * v 0) / (v 1 - b * v 0) - b)]

/-- Positive-denominator preservation: if `(b, w) ∈ U`, `0 ≤ Δ̄(v)`, and `0 < v 1 - b * v 0`,
then `0 < v 1 - (parabolicReductionPoint b w v).1 * v 0`. -/
theorem parabolicReductionPoint_denom_pos {b w : ℝ} {v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hΔ : 0 ≤ bogomolovDisc v) (hv1 : 0 < v 1 - b * v 0) :
    0 < v 1 - (parabolicReductionPoint b w v).1 * v 0 := by
  rw [parabolicReductionPoint_fst]
  have hid := slope_shift_denom_identity (b := b) (w := w) hv1.ne'
  have h2w : 0 < 2 * w - b ^ 2 := by rw [mem_parabolicRegion_iff] at hbw; linarith
  nlinarith [sq_pos_of_ne_zero hv1.ne', sq_nonneg (v 0)]

/-- At `(b', w') = parabolicReductionPoint b w v` (when `v 1 - b * v 0 ≠ 0`),
`w' v₀ = (b')² v₀ - b' v₁ + v₂`. -/
theorem parabolicReductionPoint_parabola_eq {b w : ℝ} {v : Fin 4 → ℝ} (hv1 : v 1 - b * v 0 ≠ 0) :
    (parabolicReductionPoint b w v).2 * v 0 =
      (parabolicReductionPoint b w v).1 ^ 2 * v 0 -
        (parabolicReductionPoint b w v).1 * v 1 + v 2 := by
  rw [parabolicReductionPoint_fst, parabolicReductionPoint_snd]
  nlinarith [div_mul_cancel₀ (v 2 - w * v 0) hv1]

/-- `v` has the same `parabolicSlope` at `parabolicReductionPoint b w v` as at `(b, w)`. -/
theorem parabolicSlope_parabolicReductionPoint_self {b w : ℝ} {v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hΔ : 0 ≤ bogomolovDisc v) (hv1 : 0 < v 1 - b * v 0) :
    parabolicSlope (parabolicReductionPoint b w v).1 (parabolicReductionPoint b w v).2 v =
      parabolicSlope b w v := by
  have hv1' := parabolicReductionPoint_denom_pos hbw hΔ hv1
  have hpar := parabolicReductionPoint_parabola_eq (w := w) hv1.ne'
  rcases hp : parabolicReductionPoint b w v with ⟨b', w'⟩
  rw [hp] at hv1' hpar
  have hb' : (v 2 - w * v 0) / (v 1 - b * v 0) = b' := by rw [← parabolicReductionPoint_fst, hp]
  rw [parabolicSlope_of_pos hv1', parabolicSlope_of_pos hv1, hb', WithTop.coe_eq_coe,
    div_eq_iff hv1'.ne']
  dsimp only at hpar; linarith

/-- Moving from `(b, w)` to `(b', w') = parabolicReductionPoint b w v` preserves `≤`, `<`, and `=`
of `parabolicSlope` against `v` for every `u` with positive denominators at `b` and `b'`. -/
theorem parabolicReductionPoint_same_wall {b w : ℝ} {u v : Fin 4 → ℝ}
    (hbw : (b, w) ∈ parabolicRegion) (hΔ : 0 ≤ bogomolovDisc v) (hv1 : 0 < v 1 - b * v 0)
    (hu : 0 < u 1 - b * u 0) (hu' : 0 < u 1 - (parabolicReductionPoint b w v).1 * u 0) :
    let p := parabolicReductionPoint b w v
    (parabolicSlope p.1 p.2 u ≤ parabolicSlope p.1 p.2 v ↔
      parabolicSlope b w u ≤ parabolicSlope b w v) ∧
    (parabolicSlope p.1 p.2 u < parabolicSlope p.1 p.2 v ↔
      parabolicSlope b w u < parabolicSlope b w v) ∧
    (parabolicSlope p.1 p.2 u = parabolicSlope p.1 p.2 v ↔
      parabolicSlope b w u = parabolicSlope b w v) := by
  dsimp only
  set p := parabolicReductionPoint b w v
  set lam := (v 2 - w * v 0) / (v 1 - b * v 0)
  have hself : parabolicSlope p.1 p.2 v = ↑lam := by
    rw [parabolicSlope_parabolicReductionPoint_self hbw hΔ hv1, parabolicSlope_of_pos hv1]
  have hinv : (u 2 - p.2 * u 0) - lam * (u 1 - p.1 * u 0) =
      (u 2 - w * u 0) - lam * (u 1 - b * u 0) := by
    change (u 2 - (w + lam * (lam - b)) * u 0) - lam * (u 1 - lam * u 0) = _; ring
  rw [parabolicSlope_of_pos hu', parabolicSlope_of_pos hu, hself, parabolicSlope_of_pos hv1,
    WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
    WithTop.coe_eq_coe, WithTop.coe_eq_coe, div_le_iff₀ hu', div_le_iff₀ hu,
    div_lt_iff₀ hu', div_lt_iff₀ hu, div_eq_iff hu'.ne', div_eq_iff hu.ne']
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-! ### Section 8: Authentic Nontrivial Witnesses -/

private def chernVec (v0 v1 v2 v3 : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3

@[simp] private lemma chernVec_zero (a b c d : ℝ) : chernVec a b c d 0 = a := rfl

@[simp] private lemma chernVec_one (a b c d : ℝ) : chernVec a b c d 1 = b := rfl

@[simp] private lemma chernVec_two (a b c d : ℝ) : chernVec a b c d 2 = c := rfl

@[simp] private lemma chernVec_three (a b c d : ℝ) : chernVec a b c d 3 = d := rfl

@[simp] private lemma bogomolovDisc_chernVec (a b c d : ℝ) :
    bogomolovDisc (chernVec a b c d) = b ^ 2 - 2 * a * c := rfl

/-- Witness for `parabolicBMTForm_eq_linear` and root vanishing at `Π(v)` and `Π'(v)`. -/
theorem witness_parabolicBMTForm_linear_and_roots :
    ∃ v : Fin 4 → ℝ,
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ parabolicProj v ∉ parabolicRegion ∧
      parabolicBMTForm 0 2 v = 12 ∧ parabolicBMTForm 0 (-2) v = -4 ∧
      parabolicBMTForm (parabolicProj v).1 (parabolicProj v).2 v = 0 ∧
      parabolicBMTForm (parabolicSecondaryProj v).1 (parabolicSecondaryProj v).2 v = 0 := by
  refine ⟨chernVec 1 2 1 0, by simp, by simp, ?_, ?_, ?_,
    parabolicBMTForm_parabolicProj (by simp), parabolicBMTForm_parabolicSecondaryProj (by simp)⟩
  · rw [parabolicProj_notMem_parabolicRegion_iff (by simp), bogomolovDisc_chernVec]; norm_num
  · have h := parabolicBMTForm_eq_linear 0 2 (chernVec 1 2 1 0); simp at h; linarith
  · have h := parabolicBMTForm_eq_linear 0 (-2) (chernVec 1 2 1 0); simp at h; linarith

/-- Witnesses for both strict contraction and equality in `bogomolovDisc_lt_add_iff`. -/
theorem witness_bogomolovDisc_contraction_strict_and_eq :
    ∃ u v v' : Fin 4 → ℝ,
      (0, (2 : ℝ)) ∈ parabolicRegion ∧
      0 < u 1 - 0 * u 0 ∧ 0 < v 1 - 0 * v 0 ∧ 0 < v' 1 - 0 * v' 0 ∧
      parabolicSlope 0 2 u = parabolicSlope 0 2 v ∧
      parabolicSlope 0 2 v = parabolicSlope 0 2 v' ∧
      bogomolovDisc u < bogomolovDisc (u + v) ∧
      bogomolovDisc v = bogomolovDisc (v + v') := by
  refine ⟨chernVec 0 2 0 0, chernVec 1 2 2 0, chernVec 2 4 4 0,
    by norm_num [mem_parabolicRegion_iff], by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [parabolicSlope_eq_iff (by simp) (by simp)]; norm_num
  · rw [parabolicSlope_eq_iff (by simp) (by simp)]; norm_num
  · simp only [bogomolovDisc_def, Pi.add_apply, chernVec_zero, chernVec_one, chernVec_two]; norm_num
  · simp only [bogomolovDisc_def, Pi.add_apply, chernVec_zero, chernVec_one, chernVec_two]; norm_num

/-- Positive and negative membership witnesses for `safeArea`. -/
theorem witness_safeArea_pos_neg :
    ∃ (v : Fin 4 → ℝ) (pIn pOut : ℝ × ℝ),
      0 < v 0 ∧ 0 < bogomolovDisc v ∧ pIn ∈ safeArea 1 v ∧
      pOut ∈ parabolicRegion ∧ 0 < v 1 - pOut.1 * v 0 ∧ pOut ∉ safeArea 1 v := by
  have hrt : safeLineRoots 1 (chernVec 3 4 0 0) = (-4 / 3, 2 / 3) := by
    rw [safeLineRoots_def]; simp only [bogomolovDisc_chernVec, chernVec_zero, chernVec_one]
    have h3 : ¬ ((3 : ℝ) = 0) := by norm_num
    simp only [h3, ↓reduceIte]
    have h4 : (1 : ℝ) * (4 ^ 2 - 2 * 3 * 0) / (1 + 3) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]; ext <;> norm_num
  have hval0 : safeLineVal 1 (chernVec 3 4 0 0) 0 = 4 / 9 := by rw [safeLineVal_def, hrt]; norm_num
  refine ⟨chernVec 3 4 0 0, (0, 1), (0, 1 / 4), by simp, by norm_num [bogomolovDisc_chernVec], ?_,
    by norm_num [mem_parabolicRegion_iff], by simp, ?_⟩
  · rw [mem_safeArea_iff, mem_parabolicRegion_iff, chernVec_one, chernVec_zero, hval0]; norm_num
  · rw [mem_safeArea_iff, hval0]; push Not; intro _ _; norm_num

/-- Authentic witness for `parabolicReductionPoint` inside `parabolicRegion`. -/
theorem witness_parabolicReductionPoint :
    ∃ v : Fin 4 → ℝ,
      (0, (1 : ℝ)) ∈ parabolicRegion ∧ 0 ≤ bogomolovDisc v ∧ 0 < v 1 - 0 * v 0 ∧
      parabolicReductionPoint 0 1 v = (-1 / 2, 5 / 4) ∧
      parabolicReductionPoint 0 1 v ∈ parabolicRegion ∧
      0 < v 1 - (parabolicReductionPoint 0 1 v).1 * v 0 ∧
      (parabolicReductionPoint 0 1 v).2 * v 0 =
        (parabolicReductionPoint 0 1 v).1 ^ 2 * v 0 -
          (parabolicReductionPoint 0 1 v).1 * v 1 + v 2 ∧
      parabolicSlope (parabolicReductionPoint 0 1 v).1 (parabolicReductionPoint 0 1 v).2 v =
        parabolicSlope 0 1 v := by
  have hbw : (0, (1 : ℝ)) ∈ parabolicRegion := by norm_num [mem_parabolicRegion_iff]
  have hΔ : 0 ≤ bogomolovDisc (chernVec 1 2 0 0) := by norm_num [bogomolovDisc_chernVec]
  have hv1 : 0 < chernVec 1 2 0 0 1 - 0 * chernVec 1 2 0 0 0 := by simp
  refine ⟨chernVec 1 2 0 0, hbw, hΔ, hv1, ?_,
    parabolicReductionPoint_mem_parabolicRegion _ hbw,
    parabolicReductionPoint_denom_pos hbw hΔ hv1,
    parabolicReductionPoint_parabola_eq hv1.ne',
    parabolicSlope_parabolicReductionPoint_self hbw hΔ hv1⟩
  ext <;> simp only [parabolicReductionPoint_fst, parabolicReductionPoint_snd,
    chernVec_zero, chernVec_one, chernVec_two] <;> norm_num

end AlgebraicGeometry.TiltStability
