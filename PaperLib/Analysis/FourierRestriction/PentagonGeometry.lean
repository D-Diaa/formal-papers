module

public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Tactic.LinearCombination

/-!
# Dyadic-Annulus Interpolation Pentagon Geometry

Pure exponent geometry for the dyadic-annulus interpolation pentagon in reciprocal coordinates
`(1/p, 1/q) ∈ [0, 1]^2` and extended Lebesgue exponents `(p, q) ∈ [1, ∞]^2` in dimension `N` with
curvature parameter `1 ≤ k < N`.

## Main declarations

* `MeasureTheory.PentagonAdmissible`, `MeasureTheory.PentagonAdmissibleExp`,
  `MeasureTheory.GammaRegion`, `MeasureTheory.GammaRegionDual`: pentagon and primary/dual
  quadrilateral regions.
* `MeasureTheory.pentagonAdmissible_dual_iff`, `MeasureTheory.pentagonAdmissibleExp_dual_iff`,
  `MeasureTheory.pentagonAdmissible_convex`, `MeasureTheory.gammaRegion_subset_pentagonAdmissible`,
  `MeasureTheory.gammaRegionDual_subset_pentagonAdmissible`,
  `MeasureTheory.pentagonAdmissible_convex_hull_iff`,
  `MeasureTheory.pentagonAdmissible_duality_line_iff`,
  `MeasureTheory.pentagonAdmissibleExp_conj_iff`,
  `MeasureTheory.pentagonAdmissibleExp_ne_top_and_one_lt`: symmetry, convexity, convex-hull
  decomposition, and duality-line characterizations.
* `MeasureTheory.pentagonAdmissible_three_two_witness`,
  `MeasureTheory.pentagonAdmissibleExp_three_two_witness`,
  `MeasureTheory.gammaRegion_three_two_witness`,
  `MeasureTheory.not_pentagonAdmissible_three_two_sharpness`,
  `MeasureTheory.not_pentagonAdmissibleExp_three_two_sharpness`,
  `MeasureTheory.not_pentagonAdmissible_three_two_vertexR`,
  `MeasureTheory.not_gammaRegion_three_two_witness`,
  `MeasureTheory.not_pentagonLiteral_at_three_two`: positive, sharpness, and erratum witnesses.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

/-! ### Section 1: Pentagon and quadrilateral region definitions -/

private noncomputable def pentagonA (N k : ℕ) : ℝ := (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2))

private noncomputable def pentagonB (N k : ℕ) : ℝ :=
  3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))

private noncomputable def pentagonC (N k : ℕ) : ℝ :=
  ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N)

private noncomputable def pentagonR (N k : ℕ) : ℝ :=
  (4 * (N : ℝ) + 2 * k * N - 4 - 6 * k - (k : ℝ) ^ 2) / (2 * k * N)

/-- Admissible exponent pentagon in reciprocal coordinates `(x, y) = (1/p, 1/q) ∈ [0, 1]^2` for
dyadic-annulus convolution bounds in dimension `N` with `k` non-vanishing curvatures. -/
def PentagonAdmissible (N k : ℕ) (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 2 / (2 + (k : ℝ)) < x - y ∧
    y + ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * x <
      (4 * (N : ℝ) + 2 * k * N - 4 - 6 * k - (k : ℝ) ^ 2) / (2 * k * N) ∧
    ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * y + x > 1 - (k : ℝ) / (2 * N)

lemma pentagonAdmissible_def (N k : ℕ) (x y : ℝ) :
    PentagonAdmissible N k x y =
      (0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 2 / (2 + (k : ℝ)) < x - y ∧
        y + ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * x <
          (4 * (N : ℝ) + 2 * k * N - 4 - 6 * k - (k : ℝ) ^ 2) / (2 * k * N) ∧
        ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * y + x > 1 - (k : ℝ) / (2 * N)) := rfl

@[simp, grind =]
lemma pentagonAdmissible_iff (N k : ℕ) (x y : ℝ) :
    PentagonAdmissible N k x y ↔
      0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 2 / (2 + (k : ℝ)) < x - y ∧
        y + ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * x <
          (4 * (N : ℝ) + 2 * k * N - 4 - 6 * k - (k : ℝ) ^ 2) / (2 * k * N) ∧
        ((k : ℝ) + 2) * ((N : ℝ) - k - 1) / ((k : ℝ) * N) * y + x > 1 - (k : ℝ) / (2 * N) :=
  Iff.rfl

/-- Admissible exponent pentagon for extended Lebesgue exponents `(p, q) ∈ [1, ∞]^2`. -/
def PentagonAdmissibleExp (N k : ℕ) (p q : ℝ≥0∞) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ PentagonAdmissible N k (p⁻¹).toReal (q⁻¹).toReal

lemma pentagonAdmissibleExp_def (N k : ℕ) (p q : ℝ≥0∞) :
    PentagonAdmissibleExp N k p q =
      (1 ≤ p ∧ 1 ≤ q ∧ PentagonAdmissible N k (p⁻¹).toReal (q⁻¹).toReal) := rfl

@[simp, grind =]
lemma pentagonAdmissibleExp_iff (N k : ℕ) (p q : ℝ≥0∞) :
    PentagonAdmissibleExp N k p q ↔
      1 ≤ p ∧ 1 ≤ q ∧ PentagonAdmissible N k (p⁻¹).toReal (q⁻¹).toReal := Iff.rfl

/-- Primary Riesz–Thorin quadrilateral region `Γ` in reciprocal coordinates `(x, y) = (1/p, 1/q)`
where `0 ≤ y ≤ 1/2`, `(k + 4)/(2(k + 2)) ≤ x ≤ 1`, and both dyadic decay exponents are negative. -/
def GammaRegion (N k : ℕ) (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 / 2 ∧ ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) ≤ x ∧ x ≤ 1 ∧
    (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
      (1 - 2 * y) * (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0 ∧
    (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
      (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) *
        (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0

lemma gammaRegion_def (N k : ℕ) (x y : ℝ) :
    GammaRegion N k x y =
      (0 ≤ y ∧ y ≤ 1 / 2 ∧ ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) ≤ x ∧ x ≤ 1 ∧
        (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
          (1 - 2 * y) * (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0 ∧
        (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
          (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) *
            (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0) := rfl

@[simp, grind =]
lemma gammaRegion_iff (N k : ℕ) (x y : ℝ) :
    GammaRegion N k x y ↔
      0 ≤ y ∧ y ≤ 1 / 2 ∧ ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) ≤ x ∧ x ≤ 1 ∧
        (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
          (1 - 2 * y) * (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0 ∧
        (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2)) + y - x +
          (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) *
            (3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))) < 0 := Iff.rfl

/-- Dual reflection `Γ'` of the primary Riesz–Thorin quadrilateral across `x + y = 1`. -/
def GammaRegionDual (N k : ℕ) (x y : ℝ) : Prop := GammaRegion N k (1 - y) (1 - x)

lemma gammaRegionDual_def (N k : ℕ) (x y : ℝ) :
    GammaRegionDual N k x y = GammaRegion N k (1 - y) (1 - x) := rfl

@[simp, grind =]
lemma gammaRegionDual_iff (N k : ℕ) (x y : ℝ) :
    GammaRegionDual N k x y ↔ GammaRegion N k (1 - y) (1 - x) := Iff.rfl

/-! ### Section 2: Duality, convexity, convex-hull, and duality-line characterizations -/

private lemma pentagonB_pos {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) : 0 < pentagonB N k := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hkN_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
  have h1 : ((k : ℝ) + 1) / (2 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have h2 : ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) < k from Nat.cast_pos.2 hk1]
  dsimp [pentagonB]; linarith

private lemma pentagonA_add_B {N k : ℕ} (hN : 0 < N) :
    pentagonA N k + pentagonB N k = 1 - (k : ℝ) / (2 * N) := by
  dsimp [pentagonA, pentagonB]
  field_simp [Nat.cast_ne_zero.2 hN.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]; ring

private lemma pentagonC_nonneg {N k : ℕ} (hkN : k < N) : 0 ≤ pentagonC N k :=
  div_nonneg (mul_nonneg (by positivity) (by linarith [show (k : ℝ) + 1 ≤ N by exact_mod_cast hkN]))
    (by positivity)

private lemma pentagonR_sub_C {N k : ℕ} (hk : 0 < k) (hN : 0 < N) :
    pentagonR N k - pentagonC N k = (k : ℝ) / (2 * N) := by
  dsimp [pentagonR, pentagonC]
  field_simp [Nat.cast_ne_zero.2 hk.ne', Nat.cast_ne_zero.2 hN.ne']; ring

private lemma gamma_L2_eq {N k : ℕ} (hk : 0 < k) (hN : 0 < N) (x y : ℝ) :
    pentagonA N k + y - x + (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) * pentagonB N k =
      y + pentagonC N k * x - pentagonR N k := by
  dsimp [pentagonA, pentagonB, pentagonC, pentagonR]
  field_simp [Nat.cast_ne_zero.2 hk.ne', Nat.cast_ne_zero.2 hN.ne',
    (by positivity : (k : ℝ) + 2 ≠ 0)]; ring

private lemma holderConjugate_inv_toReal_eq {r r' : ℝ≥0∞} (h : r.HolderConjugate r') :
    (r'⁻¹).toReal = 1 - (r⁻¹).toReal := by
  have hadd := congrArg ENNReal.toReal h.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 h.ne_zero) (ENNReal.inv_ne_top.2 h.symm.ne_zero),
    ENNReal.toReal_one] at hadd; linarith

/-- Duality symmetry of the admissible pentagon in reciprocal coordinates: `(x, y)` lies in the
pentagon if and only if `(1 - y, 1 - x)` lies in the pentagon. -/
theorem pentagonAdmissible_dual_iff {N k : ℕ} (hk : 0 < k) (hN : 0 < N) (x y : ℝ) :
    PentagonAdmissible N k x y ↔ PentagonAdmissible N k (1 - y) (1 - x) := by
  have hrel := pentagonR_sub_C hk hN; dsimp [pentagonR, pentagonC] at hrel
  simp only [pentagonAdmissible_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- Duality symmetry of the admissible pentagon for Hölder-conjugate exponent pairs. -/
theorem pentagonAdmissibleExp_dual_iff {N k : ℕ} (hk : 0 < k) (hN : 0 < N)
    {p p' q q' : ℝ≥0∞} (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') :
    PentagonAdmissibleExp N k p q ↔ PentagonAdmissibleExp N k q' p' := by
  rw [pentagonAdmissibleExp_iff, pentagonAdmissibleExp_iff, holderConjugate_inv_toReal_eq hp,
    holderConjugate_inv_toReal_eq hq, pentagonAdmissible_dual_iff hk hN]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hq.symm.one_le, hp.symm.one_le, h⟩,
    fun ⟨_, _, h⟩ ↦ ⟨hp.one_le, hq.one_le, h⟩⟩

/-- Convexity of the admissible pentagon in reciprocal coordinates. -/
theorem pentagonAdmissible_convex (N k : ℕ) {x₁ y₁ x₂ y₂ θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : PentagonAdmissible N k x₁ y₁) (h₂ : PentagonAdmissible N k x₂ y₂) :
    PentagonAdmissible N k ((1 - θ) * x₁ + θ * x₂) ((1 - θ) * y₁ + θ * y₂) := by
  rcases hθ.1.eq_or_lt with rfl | hθ_pos; · simpa using h₁
  obtain ⟨hy10, hy11, hx10, hx11, hd1, ha1, hb1⟩ := h₁
  obtain ⟨hy20, hy21, hx20, hx21, hd2, ha2, hb2⟩ := h₂
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  set c := pentagonC N k; set R := pentagonR N k
  change y₁ + c * x₁ < R at ha1; change y₂ + c * x₂ < R at ha2
  change c * y₁ + x₁ > _ at hb1; change c * y₂ + x₂ > _ at hb2
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
  · change (1 - θ) * y₁ + θ * y₂ + c * ((1 - θ) * x₁ + θ * x₂) < R
    nlinarith [show (1 - θ) * y₁ + θ * y₂ + c * ((1 - θ) * x₁ + θ * x₂) =
      (1 - θ) * (y₁ + c * x₁) + θ * (y₂ + c * x₂) by ring]
  · change c * ((1 - θ) * y₁ + θ * y₂) + ((1 - θ) * x₁ + θ * x₂) > _
    nlinarith [show c * ((1 - θ) * y₁ + θ * y₂) + ((1 - θ) * x₁ + θ * x₂) =
      (1 - θ) * (c * y₁ + x₁) + θ * (c * y₂ + x₂) by ring]

/-- Every point in the primary quadrilateral `GammaRegion N k` lies in `PentagonAdmissible N k`. -/
theorem gammaRegion_subset_pentagonAdmissible {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {x y : ℝ} (h : GammaRegion N k x y) : PentagonAdmissible N k x y := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hk1N : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
  obtain ⟨hy0, hyhalf, hxmin, hx1, hL1, hL2⟩ := h
  set A := pentagonA N k; set B := pentagonB N k; set c := pentagonC N k; set R := pentagonR N k
  change A + y - x + (1 - 2 * y) * B < 0 at hL1
  change A + y - x + (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) * B < 0 at hL2
  have hAB : A + B = 1 - (k : ℝ) / (2 * N) := pentagonA_add_B (by omega)
  have hL2' := gamma_L2_eq (by omega : 0 < k) (by omega : 0 < N) x y
  refine ⟨hy0, by linarith, le_trans (by positivity) hxmin, hx1, ?_,
    by change y + c * x < R; linarith, ?_⟩
  · have hw : ((k : ℝ) + 2) * (A + y - x + (1 - 2 * y) * B) +
        (k : ℝ) * (A + y - x + (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) * B) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1) / N) * (2 / (2 + (k : ℝ)) - (x - y)) := by
      dsimp [A, B, pentagonA, pentagonB]
      field_simp [hk_pos.ne', hN_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
    nlinarith [show (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) / N by positivity]
  · have hnn : 0 ≤ c - (2 * B - 1) := by
      rw [show c - (2 * B - 1) =
          2 * ((k : ℝ) + 1) * (2 * N - k - 2) / ((k : ℝ) * N * ((k : ℝ) + 2)) by
        dsimp [c, B, pentagonC, pentagonB]
        field_simp [hk_pos.ne', hN_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]; ring]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    change c * y + x > 1 - (k : ℝ) / (2 * N); nlinarith

/-- Every point in the dual quadrilateral `GammaRegionDual N k` lies in
`PentagonAdmissible N k`. -/
theorem gammaRegionDual_subset_pentagonAdmissible {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {x y : ℝ} (h : GammaRegionDual N k x y) : PentagonAdmissible N k x y :=
  (pentagonAdmissible_dual_iff (by omega) (by omega) x y).2
    (gammaRegion_subset_pentagonAdmissible hk1 hkN h)

private lemma pentagon_slice_nonempty {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {u : ℝ}
    (hu_lo : 2 / (2 + (k : ℝ)) < u) (hu_lt1 : u < 1)
    (hR_pos : 0 < (pentagonR N k - pentagonC N k * u) / (1 + pentagonC N k)) :
    max 0 (max (((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) - u)
        ((pentagonA N k + pentagonB N k - u) / (2 * pentagonB N k))) <
      min (1 - u) ((pentagonR N k - pentagonC N k * u) / (1 + pentagonC N k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hk1N : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
  have hk20 : (2 : ℝ) + k ≠ 0 := by positivity
  set A := pentagonA N k; set B := pentagonB N k; set c := pentagonC N k; set R := pentagonR N k
  have hB : 0 < B := pentagonB_pos hk1 hkN
  have hAB : A + B = 1 - (k : ℝ) / (2 * N) := pentagonA_add_B (by omega)
  have h1c_pos : 0 < 1 + c := by linarith [pentagonC_nonneg hkN]
  have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) - k - 2 := by linarith
  have hden : 0 < 1 - 2 / (2 + (k : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  set t : ℝ := (1 - u) / (1 - 2 / (2 + (k : ℝ)))
  have ht0 : 0 < t := div_pos (sub_pos.2 hu_lt1) hden
  have ht1 : 0 < 1 - t := by dsimp [t]; rw [sub_pos, div_lt_one hden]; linarith
  have hu_eq : u = t * (2 / (2 + (k : ℝ))) + (1 - t) * 1 := by
    dsimp [t]; field_simp [hden.ne', hk_pos.ne', hk20]; ring
  simp only [lt_min_iff, max_lt_iff]
  refine ⟨⟨sub_pos.2 hu_lt1, ?_, ?_⟩, ⟨hR_pos, ?_, ?_⟩⟩
  · linarith [show ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) < 1 by
      rw [div_lt_one (by positivity)]; linarith]
  · rw [div_lt_iff₀ (by positivity)]
    have hat1 : (A + B - 1) - (1 - 1) * (2 * B) < 0 := by
      rw [hAB]; linarith [show (0 : ℝ) < k / (2 * N) by positivity]
    have hat0 : (A + B - 2 / (2 + (k : ℝ))) - (1 - 2 / (2 + (k : ℝ))) * (2 * B) ≤ 0 := by
      rw [show (A + B - 2 / (2 + (k : ℝ))) - (1 - 2 / (2 + (k : ℝ))) * (2 * B) =
          -((k : ℝ) ^ 2 * (2 * (N : ℝ) - k - 2)) / (2 * N * ((k : ℝ) + 2) ^ 2) by
        dsimp [A, B, pentagonA, pentagonB]; field_simp [hN_pos.ne', hk20]; ring]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (sq_nonneg _) h2N))
        (by positivity)
    nlinarith [show (A + B - u) - (1 - u) * (2 * B) =
      t * ((A + B - 2 / (2 + (k : ℝ))) - (1 - 2 / (2 + (k : ℝ))) * (2 * B)) +
      (1 - t) * ((A + B - 1) - (1 - 1) * (2 * B)) by rw [hu_eq]; ring]
  · rw [lt_div_iff₀ h1c_pos]
    have hdiff_end : R - (((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) * (1 + c) - 2 / (2 + (k : ℝ))) =
        (2 * (N : ℝ) - k - 2) / (2 * N * ((k : ℝ) + 2)) := by
      dsimp [R, c, pentagonR, pentagonC]; field_simp [hk_pos.ne', hN_pos.ne', hk20]; ring
    linarith [div_nonneg h2N (by positivity : (0 : ℝ) ≤ 2 * N * ((k : ℝ) + 2)),
      show (((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) - u) * (1 + c) + c * u =
        ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) * (1 + c) - u by ring]
  · rw [div_lt_div_iff₀ (by positivity) h1c_pos]
    have hat0 : (A + B - 2 / (2 + (k : ℝ))) * (1 + c) -
        (R - c * (2 / (2 + (k : ℝ)))) * (2 * B) = 0 := by
      dsimp [A, B, R, c, pentagonA, pentagonB, pentagonR, pentagonC]
      field_simp [hk_pos.ne', hN_pos.ne', hk20]; ring
    have hat1 : (A + B - 1) * (1 + c) - (R - c * 1) * (2 * B) < 0 := by
      rw [show A + B - 1 = -(k : ℝ) / (2 * N) by rw [hAB]; ring, mul_one,
        pentagonR_sub_C (by omega) (by omega),
        show (-(k : ℝ) / (2 * N)) * (1 + c) - (k : ℝ) / (2 * N) * (2 * B) =
          -((k : ℝ) / (2 * N)) * (1 + c + 2 * B) by ring]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by linarith)
    nlinarith [show (A + B - u) * (1 + c) - (R - c * u) * (2 * B) =
      t * ((A + B - 2 / (2 + (k : ℝ))) * (1 + c) - (R - c * (2 / (2 + (k : ℝ)))) * (2 * B)) +
      (1 - t) * ((A + B - 1) * (1 + c) - (R - c * 1) * (2 * B)) by rw [hu_eq]; ring]

/-- **Exact convex-hull equivalence for the dyadic interpolation pentagon**: for `1 ≤ k < N`,
`(x, y)` satisfies `PentagonAdmissible N k x y` if and only if it lies in `GammaRegion N k`, in
`GammaRegionDual N k`, or on an open segment joining a point of `GammaRegion N k` to a point of
`GammaRegionDual N k`. -/
theorem pentagonAdmissible_convex_hull_iff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) (x y : ℝ) :
    PentagonAdmissible N k x y ↔
      GammaRegion N k x y ∨ GammaRegionDual N k x y ∨
      ∃ x₁ y₁ x₂ y₂ θ : ℝ, GammaRegion N k x₁ y₁ ∧ GammaRegionDual N k x₂ y₂ ∧
        θ ∈ Set.Ioo (0 : ℝ) 1 ∧ x = (1 - θ) * x₁ + θ * x₂ ∧ y = (1 - θ) * y₁ + θ * y₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    set A := pentagonA N k; set B := pentagonB N k; set c := pentagonC N k; set R := pentagonR N k
    have hB : 0 < B := pentagonB_pos hk1 hkN
    have hAB : A + B = 1 - (k : ℝ) / (2 * N) := pentagonA_add_B (by omega)
    obtain ⟨hy0, hy1, hx0, hx1, hdiff, h2, h3⟩ := h
    change y + c * x < R at h2; change c * y + x > 1 - (k : ℝ) / (2 * N) at h3
    set u : ℝ := x - y
    by_cases hG : GammaRegion N k x y; · exact Or.inl hG
    by_cases hGD : GammaRegionDual N k x y; · exact Or.inr (Or.inl hGD)
    right; right
    rcases eq_or_lt_of_le (by linarith : u ≤ 1) with hu1 | hu_lt1
    · exfalso
      have hx_eq : x = 1 := by linarith
      have hy_eq : y = 0 := by linarith
      refine hG ⟨by linarith, by linarith, by rw [hx_eq, div_le_one (by positivity)]; linarith,
        by linarith, ?_, ?_⟩
      · change A + y - x + (1 - 2 * y) * B < 0
        rw [hx_eq, hy_eq, show A + 0 - 1 + (1 - 2 * 0) * B = A + B - 1 by ring, hAB]
        linarith [show (0 : ℝ) < (k : ℝ) / (2 * N) by positivity]
      · change A + y - x + (2 * ((k : ℝ) + 2) / k * x - ((k : ℝ) + 4) / k) * B < 0
        rw [gamma_L2_eq (by omega) (by omega)]; linarith
    have hc_nn : 0 ≤ c := pentagonC_nonneg hkN
    have h1c_pos : 0 < 1 + c := by linarith
    set s_hi : ℝ := min (1 - u) ((R - c * u) / (1 + c))
    set s_lo : ℝ := max 0 (max (((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) - u) ((A + B - u) / (2 * B)))
    have hs_hi_lt_half : s_hi < 1 / 2 := by
      have hval_le : (R - c * u) / (1 + c) ≤ (k : ℝ) / (2 * ((k : ℝ) + 1)) := by
        rw [div_le_iff₀ h1c_pos]
        have hident : R - c * (2 / (2 + (k : ℝ))) = (k : ℝ) / (2 * ((k : ℝ) + 1)) * (1 + c) := by
          dsimp [R, c, pentagonR, pentagonC]
          field_simp [hk_pos.ne', hN_pos.ne', (by positivity : (2 : ℝ) + k ≠ 0),
            (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
        linarith [mul_le_mul_of_nonneg_left hdiff.le hc_nn]
      exact (min_le_right _ _).trans_lt (hval_le.trans_lt (by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith))
    have hy_lt_rhs : y < (R - c * u) / (1 + c) := by rw [lt_div_iff₀ h1c_pos]; dsimp [u]; linarith
    have hy_gt_dual : 1 - u - (R - c * u) / (1 + c) < y := by
      have hrel := pentagonR_sub_C (by omega : 0 < k) (by omega : 0 < N)
      rw [show 1 - u - (R - c * u) / (1 + c) = (1 - (k : ℝ) / (2 * N) - u) / (1 + c) by
        rw [sub_div' h1c_pos.ne']; congr 1; linarith, div_lt_iff₀ h1c_pos]; dsimp [u]; linarith
    have hs_lo_lt_hi : s_lo < s_hi :=
      pentagon_slice_nonempty hk1 hkN hdiff hu_lt1 (lt_of_le_of_lt hy0 hy_lt_rhs)
    have hG_of_mem : ∀ s : ℝ, s_lo < s → s ≤ 1 - u → s < (R - c * u) / (1 + c) →
        GammaRegion N k (u + s) s := fun s hlo h1 h2 ↦ by
      simp only [s_lo, max_lt_iff] at hlo
      refine ⟨hlo.1.le, (le_min h1 h2.le).trans hs_hi_lt_half.le, by linarith, by linarith, ?_, ?_⟩
      · change A + s - (u + s) + (1 - 2 * s) * B < 0
        linarith [(div_lt_iff₀ (by positivity)).1 hlo.2.2]
      · change A + s - (u + s) + (2 * ((k : ℝ) + 2) / k * (u + s) - ((k : ℝ) + 4) / k) * B < 0
        rw [gamma_L2_eq (by omega) (by omega)]; linarith [(lt_div_iff₀ h1c_pos).1 h2]
    have hy_le_slo : y ≤ s_lo := by
      by_contra! hgt
      have hGy := hG_of_mem y hgt (by dsimp [u]; linarith) hy_lt_rhs
      exact hG (by simpa only [u, sub_add_cancel] using hGy)
    have hy_ge_gp : 1 - u - s_lo ≤ y := by
      by_contra! hlt
      have hG' := hG_of_mem (1 - x) (by dsimp [u] at hlt; linarith) (by dsimp [u]; linarith)
        (by dsimp [u] at hy_gt_dual ⊢; linarith)
      exact hGD (by rwa [gammaRegionDual_iff, show 1 - y = u + (1 - x) by dsimp [u]; ring])
    set s₀ : ℝ := (s_lo + s_hi) / 2; set s₁ : ℝ := 1 - u - s₀; set θ : ℝ := (s₀ - y) / (s₀ - s₁)
    have hs₀_lt : s₀ < s_hi := by dsimp [s₀]; linarith
    have hG₁ : GammaRegion N k (u + s₀) s₀ := hG_of_mem s₀ (by dsimp [s₀]; linarith)
      (hs₀_lt.le.trans (min_le_left _ _)) (hs₀_lt.trans_le (min_le_right _ _))
    have hθ_mul : θ * (s₀ - s₁) = s₀ - y := div_mul_cancel₀ _ (by dsimp [s₀, s₁]; linarith)
    refine ⟨u + s₀, s₀, 1 - s₀, s₁, θ, hG₁,
      by rwa [gammaRegionDual_iff, show 1 - s₁ = u + s₀ by dsimp [s₁]; ring, sub_sub_cancel],
      ⟨div_pos (by dsimp [s₀]; linarith) (by dsimp [s₀, s₁]; linarith),
        (div_lt_one (by dsimp [s₀, s₁]; linarith)).2 (by dsimp [s₀, s₁]; linarith)⟩, ?_,
      by linear_combination hθ_mul⟩
    rw [show (1 : ℝ) - s₀ = u + s₁ by dsimp [s₁]; ring, show x = u + y by dsimp [u]; ring]
    linear_combination hθ_mul
  · rintro (hG | hGD | ⟨x₁, y₁, x₂, y₂, θ, hG₁, hGD₂, hθ, rfl, rfl⟩)
    · exact gammaRegion_subset_pentagonAdmissible hk1 hkN hG
    · exact gammaRegionDual_subset_pentagonAdmissible hk1 hkN hGD
    · exact pentagonAdmissible_convex N k (Set.Ioo_subset_Icc_self hθ)
        (gammaRegion_subset_pentagonAdmissible hk1 hkN hG₁)
        (gammaRegionDual_subset_pentagonAdmissible hk1 hkN hGD₂)

/-- Duality-line reduction in real coordinates: for `1 ≤ q`, the self-dual pair
`(1 - 1/q, 1/q)` belongs to `PentagonAdmissible N k` if and only if `q > 2(k + 2)/k`. -/
theorem pentagonAdmissible_duality_line_iff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {q : ℝ} (hq : 1 ≤ q) :
    PentagonAdmissible N k (1 - 1 / q) (1 / q) ↔ 2 * ((k : ℝ) + 2) / k < q := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set y : ℝ := 1 / q; set m : ℝ := (k : ℝ) / (2 * ((k : ℝ) + 2))
  have hy0 : 0 ≤ y := div_nonneg zero_le_one hq_pos.le
  have hy1 : y ≤ 1 := div_le_one_of_le₀ hq hq_pos.le
  have hy_iff : y < m ↔ 2 * ((k : ℝ) + 2) / k < q := by
    dsimp [y, m]; rw [div_lt_div_iff₀ hq_pos (by positivity), div_lt_iff₀ hk_pos]
    constructor <;> intro h <;> linarith
  have hdiff_iff : 2 / (2 + (k : ℝ)) < (1 - y) - y ↔ y < m := by
    dsimp [m]; rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [← hy_iff, pentagonAdmissible_iff]
  refine ⟨fun ⟨_, _, _, _, hdiff, _, _⟩ ↦ hdiff_iff.1 hdiff, fun hy_lt ↦ ?_⟩
  set c := pentagonC N k; set R := pentagonR N k
  have hrel := pentagonR_sub_C (by omega : 0 < k) (by omega : 0 < N)
  have h0_lt : c < R := by linarith [show (0 : ℝ) < (k : ℝ) / (2 * N) by positivity]
  have hend_lt : m + c * (1 - m) < R := by
    have : R - (m + c * (1 - m)) = (2 * (N : ℝ) - k - 2) / (2 * N * ((k : ℝ) + 2)) := by
      dsimp [R, c, m, pentagonR, pentagonC]
      field_simp [hk_pos.ne', hN_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
    have hk1N : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
    have h2N_le : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith [div_pos (by linarith : (0 : ℝ) < 2 * (N : ℝ) - k - 2)
      (by positivity : (0 : ℝ) < 2 * N * ((k : ℝ) + 2))]
  have hL2 : y + c * (1 - y) < R := by
    have hm_pos : 0 < m := by positivity
    set t : ℝ := y / m
    have ht0 : 0 ≤ t := div_nonneg hy0 hm_pos.le; have ht1 : t < 1 := (div_lt_one hm_pos).2 hy_lt
    nlinarith [show y + c * (1 - y) = (1 - t) * c + t * (m + c * (1 - m)) by
      rw [show y = t * m from (div_mul_cancel₀ y hm_pos.ne').symm]; ring]
  exact ⟨hy0, hy1, by linarith, by linarith, hdiff_iff.2 hy_lt, hL2, by
    change c * y + (1 - y) > 1 - (k : ℝ) / (2 * N); linarith⟩

/-- Duality-line reduction for extended Hölder-conjugate exponents `p, q ∈ [1, ∞]`. -/
theorem pentagonAdmissibleExp_conj_iff {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    PentagonAdmissibleExp N k p q ↔ q = ∞ ∨ 2 * ((k : ℝ) + 2) / k < q.toReal := by
  have hx : (p⁻¹).toReal = 1 - (q⁻¹).toReal := holderConjugate_inv_toReal_eq hpq.symm
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [true_or, iff_true, pentagonAdmissibleExp_iff, hx, ENNReal.inv_top,
      ENNReal.toReal_zero, sub_zero, pentagonAdmissible_iff]
    have hdiff0 := pentagonR_sub_C (by omega : 0 < k) (by omega : 0 < N)
    dsimp [pentagonR, pentagonC] at hdiff0
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hpos : (0 : ℝ) < (k : ℝ) / (2 * N) := div_pos (Nat.cast_pos.2 (by omega)) (by positivity)
    refine ⟨hpq.one_le, le_top, le_rfl, zero_le_one, zero_le_one, le_rfl,
      by rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) < k from Nat.cast_pos.2 hk1],
      by linarith, by linarith⟩
  · rw [pentagonAdmissibleExp_iff, hx, ENNReal.toReal_inv, ← one_div]
    simp only [hqtop, false_or]
    have hq1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hpq.symm.one_le
    exact ⟨fun ⟨_, _, h⟩ ↦ (pentagonAdmissible_duality_line_iff hk1 hkN hq1).1 h,
      fun hlt ↦ ⟨hpq.one_le, hpq.symm.one_le,
        (pentagonAdmissible_duality_line_iff hk1 hkN hq1).2 hlt⟩⟩

/-- Any extended exponent pair `(p, q)` in `PentagonAdmissibleExp N k` satisfies `p ≠ ∞` and
`1 < q`. -/
theorem pentagonAdmissibleExp_ne_top_and_one_lt {N k : ℕ} {p q : ℝ≥0∞}
    (h : PentagonAdmissibleExp N k p q) : p ≠ ∞ ∧ 1 < q := by
  obtain ⟨_, hq1, _, _, _, _, hdiff, _, _⟩ := h
  have hpos : (0 : ℝ) < 2 / (2 + (k : ℝ)) := by positivity
  refine ⟨by rintro rfl; simp only [ENNReal.inv_top, ENNReal.toReal_zero] at hdiff
             linarith [ENNReal.toReal_nonneg (a := q⁻¹)],
    hq1.eq_or_lt.elim (fun hq ↦ by
      subst hq; simp only [inv_one, ENNReal.toReal_one] at hdiff; linarith) id⟩

/-! ### Section 3: Concrete positive, sharpness, and erratum witnesses -/

/-- Positive witness: for `(N, k) = (3, 2)`, `(4/5, 1/5)` (`p = 5/4`, `q = 5`) lies in
`PentagonAdmissible 3 2`. -/
theorem pentagonAdmissible_three_two_witness : PentagonAdmissible 3 2 (4 / 5) (1 / 5) := by
  rw [pentagonAdmissible_iff]; norm_num

/-- Positive witness in extended exponents: `(p, q) = (5/4, 5)` lies in
`PentagonAdmissibleExp 3 2`. -/
theorem pentagonAdmissibleExp_three_two_witness :
    PentagonAdmissibleExp 3 2 (ENNReal.ofReal (5 / 4)) 5 := by
  rw [pentagonAdmissibleExp_iff]
  refine ⟨ENNReal.one_le_ofReal.2 (by norm_num), by norm_num, ?_⟩
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv]
  simpa [show ((5 / 4 : ℝ)⁻¹) = 4 / 5 by norm_num, show ((5 : ℝ≥0∞).toReal)⁻¹ = 1 / 5 by norm_num]
    using pentagonAdmissible_three_two_witness

/-- Positive witness for the primary quadrilateral: `(4/5, 1/5)` lies in `GammaRegion 3 2`. -/
theorem gammaRegion_three_two_witness : GammaRegion 3 2 (4 / 5) (1 / 5) := by
  rw [gammaRegion_iff]; norm_num

/-- Sharpness witness failing `x - y > 2/(2 + k)`: `(3/4, 1/4)` (`p = 4/3`, `q = 4`) fails
`PentagonAdmissible 3 2`. -/
theorem not_pentagonAdmissible_three_two_sharpness :
    ¬ PentagonAdmissible 3 2 (3 / 4) (1 / 4) := by
  rw [pentagonAdmissible_iff]; norm_num

/-- Sharpness witness in extended exponents: `(p, q) = (4/3, 4)` fails
`PentagonAdmissibleExp 3 2`. -/
theorem not_pentagonAdmissibleExp_three_two_sharpness :
    ¬ PentagonAdmissibleExp 3 2 (ENNReal.ofReal (4 / 3)) 4 := by
  rw [pentagonAdmissibleExp_iff]
  rintro ⟨_, _, h⟩
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv] at h
  exact not_pentagonAdmissible_three_two_sharpness
    (by simpa [show ((4 / 3 : ℝ)⁻¹) = 3 / 4 by norm_num,
      show ((4 : ℝ≥0∞).toReal)⁻¹ = 1 / 4 by norm_num] using h)

/-- Vertex sharpness witness: `R = (1, 1/3)` fails `PentagonAdmissible 3 2`. -/
theorem not_pentagonAdmissible_three_two_vertexR : ¬ PentagonAdmissible 3 2 1 (1 / 3) := by
  rw [pentagonAdmissible_iff]; norm_num

/-- Negative witness for `GammaRegion`: `(1/2, 1/2)` fails `GammaRegion 3 2`. -/
theorem not_gammaRegion_three_two_witness : ¬ GammaRegion 3 2 (1 / 2) (1 / 2) := by
  rw [gammaRegion_iff]; norm_num

/-- Sharpness counterexample witnessing that reversing `<` to `>` in the second pentagon
inequality fails:
at `(N, k) = (3, 2)` and `(x, y) = (4/5, 1/5)` (`p = 5/4`, `q = 5`), `PentagonAdmissible 3 2`
holds (and `q = 5 > 2(2 + 2)/2 = 4`), whereas the printed `>` inequality (`1/5 > 1/3`) fails. -/
theorem not_pentagonLiteral_at_three_two :
    PentagonAdmissible 3 2 (4 / 5) (1 / 5) ∧
    ¬ ((1 / 5 : ℝ) + ((2 : ℝ) + 2) * ((3 : ℝ) - 2 - 1) / ((2 : ℝ) * 3) * (4 / 5) >
      (4 * (3 : ℝ) + 2 * 2 * 3 - 4 - 6 * 2 - (2 : ℝ) ^ 2) / (2 * 2 * 3)) :=
  ⟨pentagonAdmissible_three_two_witness, by norm_num⟩

end MeasureTheory
