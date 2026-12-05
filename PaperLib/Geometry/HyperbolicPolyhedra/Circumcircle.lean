module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Conformal Reflection and Circumcircle Intersection Angles

Conformal reflection across chords and circumcircle intersection-angle characterizations of
Delaunay convexity, strict convexity, and cocircularity on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.Hyperboloid.rot90H2`, `TauCeti.Hyperboloid.reflectAcrossDir`,
  `TauCeti.Hyperboloid.reflectAcrossLine`, `TauCeti.Hyperboloid.circumcircleChordAngle`,
  `TauCeti.Hyperboloid.circumcircleIntersectionAngle`,
  `TauCeti.Hyperboloid.circumcircleIntersectionAngle_le_pi_iff`: 2D conformal reflections and
  circumcircle intersection-angle characterizations of Delaunay convexity and cocircularity.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid

/-! ### Conformal reflection and circumcircle intersection angles in `ℝ²` -/

section CircumcircleAngle
/-- Counterclockwise `90°` rotation `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90H2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

lemma rot90H2_def (v : EuclideanSpace ℝ (Fin 2)) : rot90H2 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

@[simp, grind =] theorem rot90H2_zero (v : EuclideanSpace ℝ (Fin 2)) : (rot90H2 v) 0 = -v 1 := by
  rfl

@[simp, grind =] theorem rot90H2_one (v : EuclideanSpace ℝ (Fin 2)) : (rot90H2 v) 1 = v 0 := by rfl

@[simp, grind =] theorem inner_rot90H2_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90H2 v, v⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

@[simp, grind =] theorem inner_self_rot90H2 (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, rot90H2 v⟫_ℝ = 0 := by rw [real_inner_comm, inner_rot90H2_self]

@[simp, grind =] theorem norm_rot90H2 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90H2 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rot90H2_zero,
    rot90H2_one]; ring

@[simp, grind =] theorem rot90H2_rot90H2 (v : EuclideanSpace ℝ (Fin 2)) :
    rot90H2 (rot90H2 v) = -v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem rot90H2_neg (v : EuclideanSpace ℝ (Fin 2)) :
    rot90H2 (-v) = -rot90H2 v := by
  ext i; fin_cases i
  · simp [rot90H2_def]
  · simp [rot90H2_def]

private lemma orth_decomp_H2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : w = ⟪w, u⟫_ℝ • u + ⟪w, rot90H2 u⟫_ℝ • rot90H2 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    simp only [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hw_u : ⟪w, u⟫_ℝ = w 0 * u 0 + w 1 * u 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hw_ru : ⟪w, rot90H2 u⟫_ℝ = -(w 0 * u 1) + w 1 * u 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  ext i; fin_cases i
  · change w 0 = ⟪w, u⟫_ℝ * u 0 + ⟪w, rot90H2 u⟫_ℝ * (-u 1)
    rw [hw_u, hw_ru]; linear_combination -w 0 * hu_sq
  · change w 1 = ⟪w, u⟫_ℝ * u 1 + ⟪w, rot90H2 u⟫_ℝ * u 0
    rw [hw_u, hw_ru]; linear_combination -w 1 * hu_sq

/-- Orthogonal linear reflection across `ℝ ∙ u` for unit `u : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectAcrossDir (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * ⟪v, u⟫_ℝ) • u - v

lemma reflectAcrossDir_def (u v : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossDir u v = (2 * ⟪v, u⟫_ℝ) • u - v := by rfl

private lemma reflectAcrossDir_sub (u x y : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossDir u x - reflectAcrossDir u y = reflectAcrossDir u (x - y) := by
  simp only [reflectAcrossDir_def, inner_sub_left]; module

private lemma reflectAcrossDir_involutive {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Function.Involutive (reflectAcrossDir u) := fun v ↦ by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [reflectAcrossDir_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu2,
    mul_one]; module

private lemma norm_reflectAcrossDir {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖reflectAcrossDir u v‖ = ‖v‖ := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, reflectAcrossDir_def,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, hu2, real_inner_comm u v]; ring

private lemma inner_reflectAcrossDir_rot90H2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflectAcrossDir u v, rot90H2 u⟫_ℝ = -⟪v, rot90H2 u⟫_ℝ := by
  rw [reflectAcrossDir_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_self_rot90H2, mul_zero, zero_sub]

/-- Unit chord direction `(‖q - p‖)⁻¹ • (q - p)` from `p` to `q`. -/
noncomputable def chordUnitDir (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖q - p‖)⁻¹ • (q - p)

lemma chordUnitDir_def (p q : EuclideanSpace ℝ (Fin 2)) :
    chordUnitDir p q = (‖q - p‖)⁻¹ • (q - p) := by rfl

/-- Unit left-hand normal `rot90H2 (chordUnitDir p q)` to the directed chord `pq`. -/
noncomputable def chordUnitNormal (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rot90H2 (chordUnitDir p q)

lemma chordUnitNormal_def (p q : EuclideanSpace ℝ (Fin 2)) :
    chordUnitNormal p q = rot90H2 (chordUnitDir p q) := by rfl

private lemma norm_chordUnitDir {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ‖chordUnitDir p q‖ = 1 := by
  rw [chordUnitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))]

private lemma norm_chordUnitNormal {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ‖chordUnitNormal p q‖ = 1 := by rw [chordUnitNormal_def, norm_rot90H2, norm_chordUnitDir hpq]

private lemma chordUnitDir_swap (p q : EuclideanSpace ℝ (Fin 2)) :
    chordUnitDir q p = -chordUnitDir p q := by
  rw [chordUnitDir_def, chordUnitDir_def, norm_sub_rev, ← neg_sub q p, smul_neg]

private lemma chordUnitNormal_swap (p q : EuclideanSpace ℝ (Fin 2)) :
    chordUnitNormal q p = -chordUnitNormal p q := by
  rw [chordUnitNormal_def, chordUnitNormal_def, chordUnitDir_swap, rot90H2_neg]

/-- Orthogonal affine reflection across the line through `p` and `q` in `ℝ²`. -/
noncomputable def reflectAcrossLine (p q x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p + reflectAcrossDir (chordUnitDir p q) (x - p)

lemma reflectAcrossLine_def (p q x : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossLine p q x = p + reflectAcrossDir (chordUnitDir p q) (x - p) := by rfl

/-- `reflectAcrossLine p q` is an involution whenever `p ≠ q`. -/
theorem reflectAcrossLine_involutive {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Function.Involutive (reflectAcrossLine p q) := fun x ↦ by
  rw [reflectAcrossLine_def, reflectAcrossLine_def, add_sub_cancel_left,
    reflectAcrossDir_involutive (norm_chordUnitDir hpq), add_sub_cancel]

@[simp, grind =] theorem reflectAcrossLine_left (p q : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossLine p q p = p := by simp [reflectAcrossLine_def, reflectAcrossDir_def]

@[simp, grind =] theorem reflectAcrossLine_right {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    reflectAcrossLine p q q = q := by
  have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  rw [reflectAcrossLine_def, reflectAcrossDir_def, chordUnitDir_def, inner_smul_right,
    real_inner_self_eq_norm_sq, smul_smul,
    show 2 * (‖q - p‖⁻¹ * ‖q - p‖ ^ 2) * ‖q - p‖⁻¹ = 2 by field_simp [hne]]; module

/-- `reflectAcrossLine p q` preserves Euclidean distances whenever `p ≠ q`. -/
theorem dist_reflectAcrossLine {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (reflectAcrossLine p q x) (reflectAcrossLine p q y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, reflectAcrossLine_def, reflectAcrossLine_def,
    add_sub_add_left_eq_sub, reflectAcrossDir_sub,
    norm_reflectAcrossDir (norm_chordUnitDir hpq), sub_sub_sub_cancel_right]

/-- Angle `arccos (⟪c - midpoint ℝ p q, chordUnitNormal p q⟫ / R) ∈ [0, π]` between a circle of
center `c` and radius `R` through `p, q` and the directed chord `pq` on its left-hand side. -/
noncomputable def circumcircleChordAngle (p q c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : ℝ :=
  Real.arccos (⟪c - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ / R)

lemma circumcircleChordAngle_def (p q c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circumcircleChordAngle p q c R =
      Real.arccos (⟪c - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ / R) := by rfl

/-- Reversing the orientation of `pq` replaces `circumcircleChordAngle` by `π - θ`. -/
theorem circumcircleChordAngle_swap (p q c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circumcircleChordAngle q p c R = Real.pi - circumcircleChordAngle p q c R := by
  rw [circumcircleChordAngle_def, circumcircleChordAngle_def, midpoint_comm q p,
    chordUnitNormal_swap, inner_neg_right, neg_div, Real.arccos_neg]

/-- Reflecting the center `c` across `pq` replaces `circumcircleChordAngle` by `π - θ`. -/
theorem circumcircleChordAngle_reflectAcrossLine {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circumcircleChordAngle p q (reflectAcrossLine p q c) R =
      Real.pi - circumcircleChordAngle p q c R := by
  have hm : reflectAcrossLine p q (midpoint ℝ p q) = midpoint ℝ p q := by
    have hmid : midpoint ℝ p q - p = (2 : ℝ)⁻¹ • (q - p) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
    rw [reflectAcrossLine_def, hmid, reflectAcrossDir_def, chordUnitDir_def, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real, smul_smul,
      show 2 * (2⁻¹ * (‖q - p‖⁻¹ * ‖q - p‖ ^ 2)) * ‖q - p‖⁻¹ = 1 by field_simp [hne], one_smul,
      midpoint_eq_smul_add, invOf_eq_inv]; module
  have hsub : reflectAcrossLine p q c - midpoint ℝ p q =
      reflectAcrossDir (chordUnitDir p q) (c - midpoint ℝ p q) := by
    conv_lhs => rw [← hm]
    rw [reflectAcrossLine_def, reflectAcrossLine_def, add_sub_add_left_eq_sub,
      reflectAcrossDir_sub, sub_sub_sub_cancel_right]
  rw [circumcircleChordAngle_def, circumcircleChordAngle_def, hsub, chordUnitNormal_def,
    inner_reflectAcrossDir_rot90H2, neg_div, Real.arccos_neg]

/-- Interior intersection angle `θ₁ + θ₂` of two circumcircles sharing the chord `pq`. -/
noncomputable def circumcircleIntersectionAngle
    (p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) : ℝ :=
  circumcircleChordAngle p q c₁ R₁ + circumcircleChordAngle q p c₂ R₂

lemma circumcircleIntersectionAngle_def (p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ =
      circumcircleChordAngle p q c₁ R₁ + circumcircleChordAngle q p c₂ R₂ := by rfl

/-- Orthogonal decomposition of `c - midpoint ℝ p q` along the chord unit normal for a circle of
radius `R > 0` passing through distinct points `p ≠ q`. -/
theorem circumcenter_chord_decomp {p q c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hpq : p ≠ q)
    (hR : 0 < R) (hp : dist c p = R) (hq : dist c q = R) :
    let h := ⟪c - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
    c - midpoint ℝ p q = h • chordUnitNormal p q ∧
      (‖q - p‖ / 2) ^ 2 + h ^ 2 = R ^ 2 ∧ |h / R| < 1 := by
  intro h
  have hpos : 0 < ‖q - p‖ := norm_sub_pos_iff.mpr hpq.symm
  have hne : ‖q - p‖ ≠ 0 := hpos.ne'
  have hmq : c - q = (c - midpoint ℝ p q) - (2 : ℝ)⁻¹ • (q - p) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hcp_eq : c - p = (c - midpoint ℝ p q) + (2 : ℝ)⁻¹ • (q - p) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hperp : ⟪c - midpoint ℝ p q, q - p⟫_ℝ = 0 := by
    have hp2 : ‖c - p‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hp]
    have hq2 : ‖c - q‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hq]
    have hdiff : ‖c - p‖ ^ 2 - ‖c - q‖ ^ 2 = 2 * ⟪c - midpoint ℝ p q, q - p⟫_ℝ := by
      have h_add := norm_add_sq_real (c - midpoint ℝ p q) ((2 : ℝ)⁻¹ • (q - p))
      have h_sub := norm_sub_sq_real (c - midpoint ℝ p q) ((2 : ℝ)⁻¹ • (q - p))
      rw [hcp_eq, hmq, h_add, h_sub, inner_smul_right]; ring
    linarith
  have hdir : ⟪c - midpoint ℝ p q, chordUnitDir p q⟫_ℝ = 0 := by
    rw [chordUnitDir_def, inner_smul_right, hperp, mul_zero]
  have hdec := orth_decomp_H2 (norm_chordUnitDir hpq) (c - midpoint ℝ p q)
  rw [hdir, zero_smul, zero_add, ← chordUnitNormal_def] at hdec
  have hpyth : (‖q - p‖ / 2) ^ 2 + h ^ 2 = R ^ 2 := by
    have horth : ⟪chordUnitNormal p q, q - p⟫_ℝ = 0 := by
      have h1 := inner_rot90H2_self (chordUnitDir p q)
      rw [← chordUnitNormal_def, chordUnitDir_def, inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hne)
    have hnorm : ‖c - p‖ ^ 2 = h ^ 2 + (‖q - p‖ / 2) ^ 2 := by
      rw [hcp_eq, show c - midpoint ℝ p q = h • chordUnitNormal p q from hdec, norm_add_sq_real,
        norm_smul, norm_smul, norm_chordUnitNormal hpq, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth]
      have hsq : |h| ^ 2 = h ^ 2 := sq_abs h
      have h2 : |(2 : ℝ)⁻¹| = 2⁻¹ := by norm_num
      rw [mul_one, hsq, h2]; ring
    rw [← dist_eq_norm, hp] at hnorm; linarith
  have habs : |h / R| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    exact (sq_lt_sq₀ (abs_nonneg h) hR.le).mp (by rw [sq_abs]; nlinarith [sq_pos_of_pos hpos])
  exact ⟨hdec, hpyth, habs⟩

/-- Cosine of the circumcircle intersection angle in terms of center distance and radii. -/
theorem cos_circumcircleIntersectionAngle_eq {p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ}
    (hpq : p ≠ q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hp₁ : dist c₁ p = R₁) (hq₁ : dist c₁ q = R₁)
    (hp₂ : dist c₂ p = R₂) (hq₂ : dist c₂ q = R₂) :
    Real.cos (circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂) =
      (dist c₁ c₂ ^ 2 - R₁ ^ 2 - R₂ ^ 2) / (2 * R₁ * R₂) := by
  obtain ⟨hdec₁, hpyth₁, habs₁⟩ := circumcenter_chord_decomp hpq hR₁ hp₁ hq₁
  obtain ⟨hdec₂, hpyth₂, habs₂⟩ := circumcenter_chord_decomp hpq hR₂ hp₂ hq₂
  set h₁ := ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  set h₂ := ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  have hu : h₁ / R₁ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp habs₁
  have hv : -(h₂ / R₂) ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by rwa [abs_neg])
  have hang₁ : circumcircleChordAngle p q c₁ R₁ = Real.arccos (h₁ / R₁) := rfl
  have hang₂ : circumcircleChordAngle q p c₂ R₂ = Real.arccos (-(h₂ / R₂)) := by
    rw [circumcircleChordAngle_def, midpoint_comm q p, chordUnitNormal_swap, inner_neg_right,
      neg_div]
  rw [circumcircleIntersectionAngle_def, hang₁, hang₂, Real.cos_add,
    Real.cos_arccos hu.1.le hu.2.le, Real.cos_arccos hv.1.le hv.2.le,
    Real.sin_arccos, Real.sin_arccos]
  have hsq₁ : 1 - (h₁ / R₁) ^ 2 = (‖q - p‖ / (2 * R₁)) ^ 2 := by
    field_simp [hR₁.ne']; linarith [hpyth₁]
  have hsq₂ : 1 - (-(h₂ / R₂)) ^ 2 = (‖q - p‖ / (2 * R₂)) ^ 2 := by
    field_simp [hR₂.ne']; linarith [hpyth₂]
  have hpos : 0 ≤ ‖q - p‖ := norm_nonneg _
  rw [hsq₁, hsq₂, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hd : dist c₁ c₂ ^ 2 = (h₁ - h₂) ^ 2 := by
    rw [dist_eq_norm, show c₁ - c₂ = (c₁ - midpoint ℝ p q) - (c₂ - midpoint ℝ p q) by abel,
      hdec₁, hdec₂, ← sub_smul, norm_smul, norm_chordUnitNormal hpq, mul_one, Real.norm_eq_abs,
      sq_abs]
  rw [hd]; field_simp [hR₁.ne', hR₂.ne']; rw [← hpyth₁, ← hpyth₂]; ring

private lemma strictMono_div_sqrt_add_sq {d : ℝ} (hd : 0 < d) :
    StrictMono (fun h : ℝ ↦ h / Real.sqrt (d ^ 2 + h ^ 2)) := by
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      a / Real.sqrt (d ^ 2 + a ^ 2) < b / Real.sqrt (d ^ 2 + b ^ 2) := by
    intro a b ha hab; have hb : 0 < b := ha.trans_lt hab
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
    refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_pos_of_pos hd, (sq_lt_sq₀ ha hb.le).mpr hab]
  intro x y hxy; rcases le_or_gt 0 x with hx | hx
  · exact hnonneg hx hxy
  · rcases le_or_gt y 0 with hy | hy
    · simpa [neg_sq, neg_div] using neg_lt_neg (hnonneg (neg_nonneg.mpr hy) (neg_lt_neg hxy))
    · exact (div_neg_of_neg_of_pos hx (Real.sqrt_pos.mpr (by positivity))).trans
        (div_pos hy (Real.sqrt_pos.mpr (by positivity)))

private lemma circumcircleIntersectionAngle_eq_arccos_add_pi_sub
    {p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} (hpq : p ≠ q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hp₁ : dist c₁ p = R₁) (hq₁ : dist c₁ q = R₁) (hp₂ : dist c₂ p = R₂) (hq₂ : dist c₂ q = R₂) :
    let h₁ := ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
    let h₂ := ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
    circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ =
      Real.arccos (h₁ / R₁) + (Real.pi - Real.arccos (h₂ / R₂)) ∧
      R₁ = Real.sqrt ((‖q - p‖ / 2) ^ 2 + h₁ ^ 2) ∧
      R₂ = Real.sqrt ((‖q - p‖ / 2) ^ 2 + h₂ ^ 2) ∧
      h₁ / R₁ ∈ Ioo (-1 : ℝ) 1 ∧ h₂ / R₂ ∈ Ioo (-1 : ℝ) 1 := by
  intro h₁ h₂
  obtain ⟨_, hpyth₁, habs₁⟩ := circumcenter_chord_decomp hpq hR₁ hp₁ hq₁
  obtain ⟨_, hpyth₂, habs₂⟩ := circumcenter_chord_decomp hpq hR₂ hp₂ hq₂
  refine ⟨?_, ?_, ?_, abs_lt.mp habs₁, abs_lt.mp habs₂⟩
  · rw [circumcircleIntersectionAngle_def, circumcircleChordAngle_swap p q c₂ R₂,
      circumcircleChordAngle_def, circumcircleChordAngle_def]
  · rw [← Real.sqrt_sq hR₁.le, hpyth₁]
  · rw [← Real.sqrt_sq hR₂.le, hpyth₂]

/-- **Delaunay convexity angle criterion**: `θ ≤ π` iff `h₂ ≤ h₁`. -/
theorem circumcircleIntersectionAngle_le_pi_iff {p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ}
    (hpq : p ≠ q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hp₁ : dist c₁ p = R₁) (hq₁ : dist c₁ q = R₁)
    (hp₂ : dist c₂ p = R₂) (hq₂ : dist c₂ q = R₂) :
    circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ ≤ Real.pi ↔
      ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ ≤
        ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ := by
  obtain ⟨heq, hR₁_eq, hR₂_eq, hm₁, hm₂⟩ :=
    circumcircleIntersectionAngle_eq_arccos_add_pi_sub hpq hR₁ hR₂ hp₁ hq₁ hp₂ hq₂
  set h₁ := ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  set h₂ := ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  have hsm := strictMono_div_sqrt_add_sq (half_pos (norm_sub_pos_iff.mpr hpq.symm))
  have hle_pi : Real.arccos (h₁ / R₁) + (Real.pi - Real.arccos (h₂ / R₂)) ≤ Real.pi ↔
      Real.arccos (h₁ / R₁) ≤ Real.arccos (h₂ / R₂) := by constructor <;> intro h <;> linarith
  have hle_arccos : Real.arccos (h₁ / R₁) ≤ Real.arccos (h₂ / R₂) ↔ h₂ / R₂ ≤ h₁ / R₁ :=
    ⟨fun h ↦ by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) h
      rwa [Real.cos_arccos hm₂.1.le hm₂.2.le, Real.cos_arccos hm₁.1.le hm₁.2.le] at hc,
      Real.arccos_le_arccos⟩
  rw [heq, hle_pi, hle_arccos, hR₁_eq, hR₂_eq]; exact hsm.le_iff_le

/-- **Strict Delaunay angle criterion**: `θ < π` iff `h₂ < h₁`. -/
theorem circumcircleIntersectionAngle_lt_pi_iff {p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ}
    (hpq : p ≠ q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hp₁ : dist c₁ p = R₁) (hq₁ : dist c₁ q = R₁)
    (hp₂ : dist c₂ p = R₂) (hq₂ : dist c₂ q = R₂) :
    circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ < Real.pi ↔
      ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ <
        ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ := by
  obtain ⟨heq, hR₁_eq, hR₂_eq, hm₁, hm₂⟩ :=
    circumcircleIntersectionAngle_eq_arccos_add_pi_sub hpq hR₁ hR₂ hp₁ hq₁ hp₂ hq₂
  set h₁ := ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  set h₂ := ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ
  have hsm := strictMono_div_sqrt_add_sq (half_pos (norm_sub_pos_iff.mpr hpq.symm))
  have hlt_pi : Real.arccos (h₁ / R₁) + (Real.pi - Real.arccos (h₂ / R₂)) < Real.pi ↔
      Real.arccos (h₁ / R₁) < Real.arccos (h₂ / R₂) := by constructor <;> intro h <;> linarith
  have hlt_arccos : Real.arccos (h₁ / R₁) < Real.arccos (h₂ / R₂) ↔ h₂ / R₂ < h₁ / R₁ :=
    ⟨fun h ↦ by
      have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) h
      rwa [Real.cos_arccos hm₂.1.le hm₂.2.le, Real.cos_arccos hm₁.1.le hm₁.2.le] at hc,
      fun h ↦ Real.arccos_lt_arccos hm₂.1.le h hm₁.2.le⟩
  rw [heq, hlt_pi, hlt_arccos, hR₁_eq, hR₂_eq]; exact hsm.lt_iff_lt

/-- **Cocircularity angle criterion**: `θ = π` iff `c₁ = c₂` (and hence `R₁ = R₂`). -/
theorem circumcircleIntersectionAngle_eq_pi_iff {p q c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ}
    (hpq : p ≠ q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hp₁ : dist c₁ p = R₁) (hq₁ : dist c₁ q = R₁)
    (hp₂ : dist c₂ p = R₂) (hq₂ : dist c₂ q = R₂) :
    circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ = Real.pi ↔ c₁ = c₂ := by
  obtain ⟨hdec₁, _, _⟩ := circumcenter_chord_decomp hpq hR₁ hp₁ hq₁
  obtain ⟨hdec₂, _, _⟩ := circumcenter_chord_decomp hpq hR₂ hp₂ hq₂
  have hle := circumcircleIntersectionAngle_le_pi_iff hpq hR₁ hR₂ hp₁ hq₁ hp₂ hq₂
  have hlt := circumcircleIntersectionAngle_lt_pi_iff hpq hR₁ hR₂ hp₁ hq₁ hp₂ hq₂
  have heq_iff : circumcircleIntersectionAngle p q c₁ c₂ R₁ R₂ = Real.pi ↔
      ⟪c₁ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ =
        ⟪c₂ - midpoint ℝ p q, chordUnitNormal p q⟫_ℝ := by
    constructor <;> intro h
    · exact le_antisymm (not_lt.mp (mt hlt.mpr (by linarith))) (hle.mp h.le)
    · exact le_antisymm (hle.mpr h.symm.le) (not_lt.mp (mt hlt.mp (by linarith)))
  rw [heq_iff]; refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; rfl⟩
  have hsub : c₁ - midpoint ℝ p q = c₂ - midpoint ℝ p q := by rw [hdec₁, hdec₂, heq]
  calc c₁ = (c₁ - midpoint ℝ p q) + midpoint ℝ p q := by abel
    _ = (c₂ - midpoint ℝ p q) + midpoint ℝ p q := by rw [hsub]
    _ = c₂ := by abel
end CircumcircleAngle

section Witnesses
/-- Concrete non-vacuity and sharpness witness realizing strict Delaunay (`θ < π`), cocircular
(`θ = π`), and non-Delaunay (`θ > π`) circumcircle intersection angles in `ℝ²`. -/
theorem exists_circumcircleIntersectionAngle_trichotomy :
    ∃ p q c₁ c_del c_non : EuclideanSpace ℝ (Fin 2), ∃ R₁ R_del R_non : ℝ,
      p ≠ q ∧ 0 < R₁ ∧ 0 < R_del ∧ 0 < R_non ∧
      circumcircleIntersectionAngle p q c₁ c_del R₁ R_del < Real.pi ∧
      circumcircleIntersectionAngle p q c₁ c₁ R₁ R₁ = Real.pi ∧
      Real.pi < circumcircleIntersectionAngle p q c₁ c_non R₁ R_non := by
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set c_del : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  set c_non : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hpq : p ≠ q := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [p, q, Matrix.cons_val_zero] at h0; norm_num at h0
  have hd : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r →
      (x - y) 0 ^ 2 + (x - y) 1 ^ 2 = r ^ 2 → dist x y = r := fun x y r hr hsq ↦ by
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr).mp (by simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      using hsq)
  have hd_c₁_p := hd c₁ p 1 zero_le_one (by simp [c₁, p])
  have hd_c₁_q := hd c₁ q 1 zero_le_one (by simp [c₁, q])
  have hd_del_p := hd c_del p (Real.sqrt 2) (Real.sqrt_nonneg _) (by simp [c_del, p]; norm_num)
  have hd_del_q := hd c_del q (Real.sqrt 2) (Real.sqrt_nonneg _) (by simp [c_del, q]; norm_num)
  have hd_non_p := hd c_non p (Real.sqrt 2) (Real.sqrt_nonneg _) (by simp [c_non, p]; norm_num)
  have hd_non_q := hd c_non q (Real.sqrt 2) (Real.sqrt_nonneg _) (by simp [c_non, q]; norm_num)
  have hmid : midpoint ℝ p q = c₁ := by ext i; fin_cases i <;> simp [midpoint_eq_smul_add, p, q, c₁]
  have hnorm_pq : ‖q - p‖ = 2 := by
    rw [← dist_eq_norm]; exact hd q p 2 zero_le_two (by simp [p, q]; norm_num)
  have hn : chordUnitNormal p q = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i
    · simp [chordUnitNormal_def, chordUnitDir_def, rot90H2_def, p, q]
    · simp [chordUnitNormal_def, chordUnitDir_def, rot90H2_def, hnorm_pq, p, q]; norm_num
  refine ⟨p, q, c₁, c_del, c_non, 1, Real.sqrt 2, Real.sqrt 2, hpq, zero_lt_one,
    Real.sqrt_pos.mpr zero_lt_two, Real.sqrt_pos.mpr zero_lt_two, ?_,
    (circumcircleIntersectionAngle_eq_pi_iff hpq zero_lt_one zero_lt_one
      hd_c₁_p hd_c₁_q hd_c₁_p hd_c₁_q).mpr rfl, ?_⟩
  · rw [circumcircleIntersectionAngle_lt_pi_iff hpq zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
      hd_c₁_p hd_c₁_q hd_del_p hd_del_q, hmid, hn, sub_self, inner_zero_left,
      PiLp.inner_apply, Fin.sum_univ_two]; simp [c_del, c₁]
  · rw [← not_le, circumcircleIntersectionAngle_le_pi_iff hpq zero_lt_one
      (Real.sqrt_pos.mpr zero_lt_two) hd_c₁_p hd_c₁_q hd_non_p hd_non_q, hmid, hn, sub_self,
      inner_zero_left, PiLp.inner_apply, Fin.sum_univ_two]; simp [c_non, c₁]
end Witnesses

end TauCeti.Hyperboloid
