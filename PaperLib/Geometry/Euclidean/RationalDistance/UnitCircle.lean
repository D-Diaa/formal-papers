/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.RationalDistance.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Planar Ptolemy Chord Relations, Unit-Circle Rational Parametrization, and Erdős--Ulam Witnesses

Unit-radius Euclidean point inversion on planar circles passing through the center of inversion,
the unordered planar Ptolemy identity and sixth-chord rationality, the quartic rational
parametrization of the unit circle over $\mathbb{R}$ and $\mathbb{Q}$, the Erdős--Ulam conjecture,
parabolic/linear/circular sharpness witnesses, and dense general-position subset extraction under
standard Lean axioms.

## Main declarations

* `PaperLib.EuclideanGeometry.ne_and_inner_inversion_one_sub_eq_half`,
  `PaperLib.EuclideanGeometry.ne_and_image_inversion_one_sphere_sdiff_subset`,
  `PaperLib.EuclideanGeometry.unordered_ptolemy_planar`,
  `PaperLib.EuclideanGeometry.unordered_ptolemy_planar_mul_eq_zero`,
  `PaperLib.EuclideanGeometry.unordered_ptolemy_planar_eq_add_or_abs_sub`,
  `PaperLib.EuclideanGeometry.exists_rat_dist_of_cospherical_five_rat`.
* `PaperLib.EuclideanGeometry.unitCircleQuarticPoint`,
  `PaperLib.EuclideanGeometry.norm_unitCircleQuarticPoint`,
  `PaperLib.EuclideanGeometry.dist_unitCircleQuarticPoint`,
  `PaperLib.EuclideanGeometry.unitCircleQuarticPoint_eq_iff`,
  `PaperLib.EuclideanGeometry.injOn_unitCircleQuarticPoint_Ici`,
  `PaperLib.EuclideanGeometry.unitCircleRatPoint`,
  `PaperLib.EuclideanGeometry.unitCircleRatPoint_eq_unitCircleQuarticPoint`,
  `PaperLib.EuclideanGeometry.norm_unitCircleRatPoint`,
  `PaperLib.EuclideanGeometry.dist_unitCircleRatPoint`,
  `PaperLib.EuclideanGeometry.unitCircleRatPoint_eq_iff`,
  `PaperLib.EuclideanGeometry.injOn_unitCircleRatPoint_nonneg`,
  `PaperLib.EuclideanGeometry.injective_unitCircleRatPoint_pos`,
  `PaperLib.EuclideanGeometry.not_collinear_of_mem_unitSphere`,
  `PaperLib.EuclideanGeometry.finite_and_ncard_le_two_of_subset_unitSphere_of_collinear`,
  `PaperLib.EuclideanGeometry.isRationalDistanceSet_image_unitCircleRatPoint`,
  `PaperLib.EuclideanGeometry.infinite_image_unitCircleRatPoint_nat_ge_one`,
  `PaperLib.EuclideanGeometry.infinite_image_unitCircleRatPoint_pos`.
* `PaperLib.EuclideanGeometry.ErdosUlamConjecture`,
  `PaperLib.EuclideanGeometry.erdosUlamConjecture_iff_exists_disjoint_ball`,
  `PaperLib.EuclideanGeometry.parabolaNatPoint`, `PaperLib.EuclideanGeometry.parabolaNatFinset`,
  `PaperLib.EuclideanGeometry.inLineCircleGeneralPosition_parabolaNatFinset`,
  `PaperLib.EuclideanGeometry.intAxisFinset`,
  `PaperLib.EuclideanGeometry.card_le_two_of_subset_intAxisFinset_of_cospherical`,
  `PaperLib.EuclideanGeometry.unitCirclePosNatFinset`,
  `PaperLib.EuclideanGeometry.card_le_two_of_subset_unitCirclePosNatFinset_of_collinear`,
  `PaperLib.EuclideanGeometry.Dense.exists_finset_card_eq_no_three_collinear_no_four_cospherical`,
  `PaperLib.EuclideanGeometry.Dense.exists_finset_card_eq_inLineCircleGeneralPosition`.
## References

* R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 2004,
  DOI `10.1007/978-0-387-26677-0`.
* P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI `10.1007/0-387-29929-7`.
* J. Solymosi and F. de Zeeuw, *On a Question of Erdős and Ulam*, Discrete Comput. Geom.
  **43**(2) (2010), 393--401, DOI `10.1007/s00454-009-9179-x`.
* T. G. Berry, *Points at rational distance from the vertices of a triangle*, Acta Arith.
  **62**(4) (1992), 391--398, DOI `10.4064/aa-62-4-391-398`.
* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, DOI `10.5948/upo9780883859346`.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : R2) 0 = x := rfl

@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : R2) 1 = y := rfl

private lemma r2_ext {u v : R2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma r2_inner_eq (u v : R2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma r2_dist_sq (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, r2_norm_sq]; simp

/-! ### Section 1: Euclidean Inversion Circle-to-Line Property and Unordered Planar Ptolemy -/

private lemma abs_sub_trichotomy (α β : ℝ) :
    |β - α| = |α| + |β| ∨ |α| = |β| + |β - α| ∨ |β| = |α| + |β - α| := by
  rcases abs_cases α with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases β with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (β - α) with ⟨_, _⟩ | ⟨_, _⟩ <;> grind

private lemma eq_smul_perp_of_inner_eq_zero {c v : R2} (hc : c ≠ 0) (hvc : ⟪v, c⟫ = 0) :
    ∃ α : ℝ, v = α • !₂[-c 1, c 0] := by
  have hc_sq : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := by
    rw [← r2_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [r2_inner_eq] at hvc
  refine ⟨(-v 0 * c 1 + v 1 * c 0) / (c 0 ^ 2 + c 1 ^ 2), r2_ext ?_ ?_⟩
  · rw [PiLp.smul_apply, vec2_zero, smul_eq_mul]; field_simp [hc_sq]; linear_combination c 0 * hvc
  · rw [PiLp.smul_apply, vec2_one, smul_eq_mul]; field_simp [hc_sq]; linear_combination c 1 * hvc

/-- **Circle-to-Line Property of Unit-Radius Euclidean Inversion** (companion to
`EuclideanGeometry.dist_inversion_inversion` at $R = 1$): if a planar circle of positive radius
$r_0 > 0$ centered at $O$ passes through $S$ ($\mathrm{dist}(S, O) = r_0$), then $O \ne S$ and
every point $X \ne S$ on that circle ($\mathrm{dist}(X, O) = r_0$) satisfies
$\langle \mathrm{inversion}\;S\;1\;X - S,\, O - S \rangle = 1/2$. -/
theorem ne_and_inner_inversion_one_sub_eq_half {S O X : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hSO : dist S O = r₀) (hXO : dist X O = r₀) (hXS : X ≠ S) :
    O ≠ S ∧ ⟪inversion S 1 X - S, O - S⟫ = 1 / 2 := by
  refine ⟨fun hOS ↦ by subst hOS; rw [dist_self] at hSO; linarith, ?_⟩
  have h1 : ‖(X - S) - (O - S)‖ = ‖O - S‖ := by
    rw [show (X - S) - (O - S) = X - O by abel, ← dist_eq_norm, hXO, ← hSO, dist_comm S O,
      dist_eq_norm]
  have h2 : ‖(X - S) - (O - S)‖ ^ 2 = ‖O - S‖ ^ 2 := by rw [h1]
  rw [norm_sub_sq_real] at h2
  have hsq : dist X S ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hXS)
  have hnorm : ‖X - S‖ ^ 2 = dist X S ^ 2 := by rw [dist_eq_norm]
  change ⟪inversion S 1 X -ᵥ S, O - S⟫ = 1 / 2
  rw [inversion_vsub_center, one_div, inv_pow, inner_smul_left, conj_trivial]
  calc (dist X S ^ 2)⁻¹ * ⟪X - S, O - S⟫
      = (dist X S ^ 2)⁻¹ * ((1 / 2) * dist X S ^ 2) := by congr 1; linarith
    _ = 1 / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hsq, mul_one]

/-- Set-image form of `ne_and_inner_inversion_one_sub_eq_half`: for any circle
`Metric.sphere O r₀` ($r_0 > 0$) passing through $S \in \mathbb{R}^2$, $O \ne S$ and
`inversion S 1` maps `Metric.sphere O r₀ \ {S}` into the affine line
$\{Y \in \mathbb{R}^2 \mid \langle Y - S, O - S \rangle = 1/2\}$. -/
theorem ne_and_image_inversion_one_sphere_sdiff_subset {S O : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hSO : S ∈ Metric.sphere O r₀) :
    O ≠ S ∧
      inversion S 1 '' (Metric.sphere O r₀ \ {S}) ⊆
        {Y : EuclideanSpace ℝ (Fin 2) | ⟪Y - S, O - S⟫ = 1 / 2} := by
  have hSO' : dist S O = r₀ := Metric.mem_sphere.mp hSO
  refine ⟨fun hOS ↦ by subst hOS; rw [dist_self] at hSO'; linarith, ?_⟩
  rintro _ ⟨X, ⟨hX, hXS⟩, rfl⟩
  exact (ne_and_inner_inversion_one_sub_eq_half hr₀ hSO' (Metric.mem_sphere.mp hX)
    (Set.mem_singleton_iff.not.mp hXS)).2

/-- **Unordered Planar Ptolemy Theorem**: for any four cospherical points $P, Q, R, S \in
\mathbb{R}^2$, one of the three opposite-chord products equals the sum of the other two. -/
theorem unordered_ptolemy_planar {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : Cospherical ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2)))) :
    dist P Q * dist R S = dist P R * dist Q S + dist P S * dist Q R ∨
      dist P R * dist Q S = dist P Q * dist R S + dist P S * dist Q R ∨
      dist P S * dist Q R = dist P Q * dist R S + dist P R * dist Q S := by
  by_cases hPR : P = R
  · subst hPR; left; simp [dist_comm, mul_comm]
  by_cases hQR : Q = R
  · subst hQR; left; simp
  by_cases hSR : S = R
  · subst hSR; right; left; simp
  obtain ⟨O, rad, hO⟩ := h; have hRO := hO R (by simp); have hPO := hO P (by simp)
  have hQO := hO Q (by simp); have hSO := hO S (by simp)
  have hrad_pos : 0 < rad := by
    have htri := dist_triangle P O R
    rw [hPO, dist_comm O R, hRO] at htri; linarith [dist_pos.mpr hPR]
  obtain ⟨hOR, hp_inv⟩ := ne_and_inner_inversion_one_sub_eq_half hrad_pos hRO hPO hPR
  have hq_inv := (ne_and_inner_inversion_one_sub_eq_half hrad_pos hRO hQO hQR).2
  have hs_inv := (ne_and_inner_inversion_one_sub_eq_half hrad_pos hRO hSO hSR).2
  let c : R2 := O - R; have hc_ne : c ≠ 0 := sub_ne_zero.mpr hOR
  let p' : R2 := inversion R 1 P; let q' : R2 := inversion R 1 Q
  let s' : R2 := inversion R 1 S; let w : R2 := !₂[-c 1, c 0]
  obtain ⟨α, hqp⟩ := eq_smul_perp_of_inner_eq_zero hc_ne (v := q' - p')
    (by rw [show q' - p' = (q' - R) - (p' - R) by abel, inner_sub_left, hq_inv, hp_inv, sub_self])
  obtain ⟨β, hsp⟩ := eq_smul_perp_of_inner_eq_zero hc_ne (v := s' - p')
    (by rw [show s' - p' = (s' - R) - (p' - R) by abel, inner_sub_left, hs_inv, hp_inv, sub_self])
  have hsq : s' - q' = (β - α) • w := by
    rw [show s' - q' = (s' - p') - (q' - p') by abel, hsp, hqp, sub_smul]
  have hqp_n : ‖q' - p'‖ = dist P Q / (dist P R * dist Q R) := by
    rw [← dist_eq_norm, dist_comm q' p', dist_inversion_inversion hPR hQR 1]; ring
  have hsp_n : ‖s' - p'‖ = dist P S / (dist P R * dist R S) := by
    rw [← dist_eq_norm, dist_comm s' p', dist_inversion_inversion hPR hSR 1, dist_comm S R]; ring
  have hsq_n : ‖s' - q'‖ = dist Q S / (dist Q R * dist R S) := by
    rw [← dist_eq_norm, dist_comm s' q', dist_inversion_inversion hQR hSR 1, dist_comm S R]; ring
  have hqp_w : ‖q' - p'‖ = |α| * ‖w‖ := by rw [hqp, norm_smul, Real.norm_eq_abs]
  have hsp_w : ‖s' - p'‖ = |β| * ‖w‖ := by rw [hsp, norm_smul, Real.norm_eq_abs]
  have hsq_w : ‖s' - q'‖ = |β - α| * ‖w‖ := by rw [hsq, norm_smul, Real.norm_eq_abs]
  have hdPR := dist_ne_zero.mpr hPR; have hdQR := dist_ne_zero.mpr hQR
  have hdRS := dist_ne_zero.mpr (Ne.symm hSR)
  rcases abs_sub_trichotomy α β with h1 | h2 | h3
  · right; left; have hlin : ‖s' - q'‖ = ‖q' - p'‖ + ‖s' - p'‖ := by
      rw [hsq_w, hqp_w, hsp_w, h1, add_mul]
    rw [hsq_n, hqp_n, hsp_n] at hlin; field_simp [hdPR, hdQR, hdRS] at hlin; linarith
  · left; have hlin : ‖q' - p'‖ = ‖s' - p'‖ + ‖s' - q'‖ := by
      rw [hqp_w, hsp_w, hsq_w, h2, add_mul]
    rw [hqp_n, hsp_n, hsq_n] at hlin; field_simp [hdPR, hdQR, hdRS] at hlin; linarith
  · right; right; have hlin : ‖s' - p'‖ = ‖q' - p'‖ + ‖s' - q'‖ := by
      rw [hsp_w, hqp_w, hsq_w, h3, add_mul]
    rw [hsp_n, hqp_n, hsq_n] at hlin; field_simp [hdPR, hdQR, hdRS] at hlin; linarith

/-- Polynomial form $(a + b - c)(a - b + c)(-a + b + c) = 0$ of the unordered planar Ptolemy
identity for any four cospherical points $P, Q, R, S \in \mathbb{R}^2$. -/
theorem unordered_ptolemy_planar_mul_eq_zero {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : Cospherical ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (dist P Q * dist R S + dist P R * dist Q S - dist P S * dist Q R) *
      (dist P Q * dist R S - dist P R * dist Q S + dist P S * dist Q R) *
      (-(dist P Q * dist R S) + dist P R * dist Q S + dist P S * dist Q R) = 0 := by
  rcases unordered_ptolemy_planar h with h1 | h2 | h3 <;> grind

/-- Sum-or-absolute-difference form $a = b + c \lor a = |b - c|$ of the unordered planar Ptolemy
identity for any four cospherical points $P, Q, R, S \in \mathbb{R}^2$. -/
theorem unordered_ptolemy_planar_eq_add_or_abs_sub {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : Cospherical ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2)))) :
    dist P Q * dist R S = dist P R * dist Q S + dist P S * dist Q R ∨
      dist P Q * dist R S = |dist P R * dist Q S - dist P S * dist Q R| := by
  have ha_nn : 0 ≤ dist P Q * dist R S := mul_nonneg dist_nonneg dist_nonneg
  rcases unordered_ptolemy_planar h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (by rw [show dist P R * dist Q S - dist P S * dist Q R = dist P Q * dist R S by
      linarith, abs_of_nonneg ha_nn])
  · exact Or.inr (by rw [show dist P R * dist Q S - dist P S * dist Q R = -(dist P Q * dist R S) by
      linarith, abs_neg, abs_of_nonneg ha_nn])

/-- If $P, Q, R, S \in \mathbb{R}^2$ are cospherical with $R \ne S$ and the five distances
$\mathrm{dist}(R, S)$, $\mathrm{dist}(P, R)$, $\mathrm{dist}(P, S)$, $\mathrm{dist}(Q, R)$, and
$\mathrm{dist}(Q, S)$ are rational, then $\mathrm{dist}(P, Q)$ is also rational. -/
theorem exists_rat_dist_of_cospherical_five_rat {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : Cospherical ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2)))) (hRS_ne : R ≠ S)
    (hRS : ∃ q : ℚ, dist R S = q) (hPR : ∃ q : ℚ, dist P R = q) (hPS : ∃ q : ℚ, dist P S = q)
    (hQR : ∃ q : ℚ, dist Q R = q) (hQS : ∃ q : ℚ, dist Q S = q) : ∃ q : ℚ, dist P Q = q := by
  obtain ⟨qRS, hqRS⟩ := hRS; obtain ⟨qPR, hqPR⟩ := hPR; obtain ⟨qPS, hqPS⟩ := hPS
  obtain ⟨qQR, hqQR⟩ := hQR; obtain ⟨qQS, hqQS⟩ := hQS
  have hdRS : (qRS : ℝ) ≠ 0 := hqRS ▸ dist_ne_zero.mpr hRS_ne
  rcases unordered_ptolemy_planar h with h1 | h2 | h3
  · exact ⟨(qPR * qQS + qPS * qQR) / qRS, by
      rw [hqRS, hqPR, hqPS, hqQR, hqQS] at h1; push_cast; field_simp [hdRS]; linarith⟩
  · exact ⟨(qPR * qQS - qPS * qQR) / qRS, by
      rw [hqRS, hqPR, hqPS, hqQR, hqQS] at h2; push_cast; field_simp [hdRS]; linarith⟩
  · exact ⟨(qPS * qQR - qPR * qQS) / qRS, by
      rw [hqRS, hqPR, hqPS, hqQR, hqQS] at h3; push_cast; field_simp [hdRS]; linarith⟩

/-! ### Section 2: Quartic Unit-Circle Parametrization over `ℝ` and `ℚ` -/

/-- Quartic rational parametrization $\gamma \colon \mathbb{R} \to \mathbb{R}^2$ of the unit
circle sending $t \in \mathbb{R}$ to
$\bigl(((1 - t^2)^2 - 4 t^2) / (1 + t^2)^2,\; 4 t (1 - t^2) / (1 + t^2)^2\bigr)$. -/
@[expose] noncomputable def unitCircleQuarticPoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2, 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2]

theorem unitCircleQuarticPoint_def (t : ℝ) :
    unitCircleQuarticPoint t =
      !₂[((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2,
        4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2] := rfl

@[simp, grind =] theorem unitCircleQuarticPoint_apply_zero (t : ℝ) :
    unitCircleQuarticPoint t 0 = ((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2 := rfl

@[simp, grind =] theorem unitCircleQuarticPoint_apply_one (t : ℝ) :
    unitCircleQuarticPoint t 1 = 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := rfl

/-- Rational specialization of `unitCircleQuarticPoint` sending $t \in \mathbb{Q}$ to a rational
point on the unit circle in $\mathbb{R}^2$ at rational distance from every other point in the
family. -/
@[expose] noncomputable def unitCircleRatPoint (t : ℚ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(((1 - t ^ 2) ^ 2 - 4 * t ^ 2 : ℚ) / (1 + t ^ 2) ^ 2 : ℝ),
    ((4 * t * (1 - t ^ 2) : ℚ) / (1 + t ^ 2) ^ 2 : ℝ)]

theorem unitCircleRatPoint_def (t : ℚ) :
    unitCircleRatPoint t =
      !₂[(((1 - t ^ 2) ^ 2 - 4 * t ^ 2 : ℚ) / (1 + t ^ 2) ^ 2 : ℝ),
        ((4 * t * (1 - t ^ 2) : ℚ) / (1 + t ^ 2) ^ 2 : ℝ)] := rfl

theorem unitCircleRatPoint_apply_zero (t : ℚ) :
    unitCircleRatPoint t 0 = (((1 - t ^ 2) ^ 2 - 4 * t ^ 2 : ℚ) / (1 + t ^ 2) ^ 2 : ℝ) := rfl

theorem unitCircleRatPoint_apply_one (t : ℚ) :
    unitCircleRatPoint t 1 = ((4 * t * (1 - t ^ 2) : ℚ) / (1 + t ^ 2) ^ 2 : ℝ) := rfl

@[simp, grind =] theorem unitCircleRatPoint_eq_unitCircleQuarticPoint (t : ℚ) :
    unitCircleRatPoint t = unitCircleQuarticPoint (t : ℝ) :=
  r2_ext (by rw [unitCircleRatPoint_apply_zero, unitCircleQuarticPoint_apply_zero]; push_cast; rfl)
    (by rw [unitCircleRatPoint_apply_one, unitCircleQuarticPoint_apply_one]; push_cast; rfl)

/-- Every `unitCircleQuarticPoint t` ($t \in \mathbb{R}$) has Euclidean norm $1$. -/
@[simp] theorem norm_unitCircleQuarticPoint (t : ℝ) : ‖unitCircleQuarticPoint t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [r2_norm_sq, unitCircleQuarticPoint_apply_zero, unitCircleQuarticPoint_apply_one, one_pow]
  have hden : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Every `unitCircleQuarticPoint t` ($t \in \mathbb{R}$) lies on the unit circle $S^1$. -/
theorem mem_sphere_zero_unitCircleQuarticPoint (t : ℝ) :
    unitCircleQuarticPoint t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp

/-- Every `unitCircleRatPoint t` ($t \in \mathbb{Q}$) lies on the unit circle $\|x\| = 1$. -/
theorem norm_unitCircleRatPoint (t : ℚ) : ‖unitCircleRatPoint t‖ = 1 := by simp

/-- Every `unitCircleRatPoint t` ($t \in \mathbb{Q}$) lies in `Metric.sphere 0 1`. -/
theorem mem_sphere_zero_unitCircleRatPoint (t : ℚ) :
    unitCircleRatPoint t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp

/-- For every rational parameter $t \in \mathbb{Q}$, both coordinates of
`unitCircleQuarticPoint t` are rational. -/
theorem exists_rat_coords_unitCircleQuarticPoint (t : ℚ) :
    ∃ x y : ℚ, unitCircleQuarticPoint (t : ℝ) 0 = x ∧ unitCircleQuarticPoint (t : ℝ) 1 = y :=
  ⟨((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2, 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2,
    by rw [← unitCircleRatPoint_eq_unitCircleQuarticPoint, unitCircleRatPoint_apply_zero]
       push_cast; rfl,
    by rw [← unitCircleRatPoint_eq_unitCircleQuarticPoint, unitCircleRatPoint_apply_one]
       push_cast; rfl⟩

/-- Exact Euclidean chord-length formula between `unitCircleQuarticPoint t₁` and
`unitCircleQuarticPoint t₂` for all $t_1, t_2 \in \mathbb{R}$. -/
theorem dist_unitCircleQuarticPoint (t₁ t₂ : ℝ) :
    dist (unitCircleQuarticPoint t₁) (unitCircleQuarticPoint t₂) =
      4 * |t₁ - t₂| * |1 + t₁ * t₂| / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  have hrhs_nn : 0 ≤ 4 * |t₁ - t₂| * |1 + t₁ * t₂| / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))
      (mul_nonneg (by positivity) (by positivity))
  refine (sq_eq_sq₀ dist_nonneg hrhs_nn).mp ?_
  rw [r2_dist_sq, unitCircleQuarticPoint_apply_zero, unitCircleQuarticPoint_apply_zero,
    unitCircleQuarticPoint_apply_one, unitCircleQuarticPoint_apply_one]
  have hd₁ : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have hd₂ : 1 + t₂ ^ 2 ≠ 0 := by positivity
  rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs]; field_simp [hd₁, hd₂]; ring

/-- Exact rational chord-length formula between `unitCircleRatPoint t₁` and
`unitCircleRatPoint t₂`. -/
theorem dist_unitCircleRatPoint (t₁ t₂ : ℚ) :
    dist (unitCircleRatPoint t₁) (unitCircleRatPoint t₂) =
      (4 * |t₁ - t₂| * |1 + t₁ * t₂| / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) : ℚ) := by
  rw [unitCircleRatPoint_eq_unitCircleQuarticPoint, unitCircleRatPoint_eq_unitCircleQuarticPoint,
    dist_unitCircleQuarticPoint]; push_cast; rfl

/-- Exact fiber collision characterization for `unitCircleQuarticPoint`:
$\gamma(t_1) = \gamma(t_2)$ if and only if $t_1 = t_2$ or $1 + t_1 t_2 = 0$. -/
@[simp] theorem unitCircleQuarticPoint_eq_iff {t₁ t₂ : ℝ} :
    unitCircleQuarticPoint t₁ = unitCircleQuarticPoint t₂ ↔ t₁ = t₂ ∨ 1 + t₁ * t₂ = 0 := by
  rw [← dist_eq_zero, dist_unitCircleQuarticPoint]
  have hden : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, mul_eq_zero,
    or_iff_right (by norm_num : (4 : ℝ) ≠ 0), abs_eq_zero, abs_eq_zero, sub_eq_zero]

/-- Exact fiber collision characterization for `unitCircleRatPoint` over $\mathbb{Q}$. -/
theorem unitCircleRatPoint_eq_iff {t₁ t₂ : ℚ} :
    unitCircleRatPoint t₁ = unitCircleRatPoint t₂ ↔ t₁ = t₂ ∨ 1 + t₁ * t₂ = 0 := by
  rw [unitCircleRatPoint_eq_unitCircleQuarticPoint, unitCircleRatPoint_eq_unitCircleQuarticPoint,
    unitCircleQuarticPoint_eq_iff]
  exact or_congr Rat.cast_inj (by exact_mod_cast Iff.rfl)

/-- `unitCircleQuarticPoint` is injective on $[0, \infty) \subseteq \mathbb{R}$. -/
theorem injOn_unitCircleQuarticPoint_Ici :
    Set.InjOn unitCircleQuarticPoint (Set.Ici (0 : ℝ)) :=
  fun _ ht₁ _ ht₂ heq ↦ (unitCircleQuarticPoint_eq_iff.mp heq).resolve_right
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht₁ ht₂)).ne'

/-- `unitCircleRatPoint` is injective on $\{t \in \mathbb{Q} \mid 0 \le t\}$. -/
theorem injOn_unitCircleRatPoint_nonneg : Set.InjOn unitCircleRatPoint {t : ℚ | 0 ≤ t} := by
  intro t₁ ht₁ t₂ ht₂ heq
  exact Rat.cast_injective <| injOn_unitCircleQuarticPoint_Ici
    (by exact_mod_cast ht₁ : (0 : ℝ) ≤ t₁) (by exact_mod_cast ht₂ : (0 : ℝ) ≤ t₂)
    (by simpa using heq)

/-- `unitCircleRatPoint` is injective on $\{t \in \mathbb{Q} \mid 0 < t\}$. -/
theorem injective_unitCircleRatPoint_pos : Set.InjOn unitCircleRatPoint {t : ℚ | 0 < t} :=
  injOn_unitCircleRatPoint_nonneg.mono fun _ ht ↦ Set.mem_ofPred.mpr (le_of_lt ht)

/-- No three distinct points on the unit circle `Metric.sphere 0 1` in $\mathbb{R}^2$ are
collinear. -/
theorem not_collinear_of_mem_unitSphere {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcosph : Cospherical ({x, y, z} : Set R2) :=
    (⟨0, 1⟩ : Sphere R2).cospherical.subset
      (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))
  exact affineIndependent_iff_not_collinear_set.mp (hcosph.affineIndependent_of_ne hxy hxz hyz)

/-- Every collinear subset $T \subseteq S^1$ of the unit circle in $\mathbb{R}^2$ is finite of
cardinality at most $2$. -/
theorem finite_and_ncard_le_two_of_subset_unitSphere_of_collinear
    {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : T ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hcol : Collinear ℝ T) :
    T.Finite ∧ T.ncard ≤ 2 :=
  finite_and_ncard_le_two_of_collinear_of_cospherical hcol
    ((⟨0, 1⟩ : Sphere R2).cospherical.subset hT)

/-- For every parameter set $A \subseteq \mathbb{R}$, `unitCircleQuarticPoint '' A` is contained in
the unit circle $S^1$. -/
theorem subset_unitSphere_image_unitCircleQuarticPoint (A : Set ℝ) :
    unitCircleQuarticPoint '' A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rintro _ ⟨t, -, rfl⟩; exact mem_sphere_zero_unitCircleQuarticPoint t

/-- Every collinear subset of `unitCircleQuarticPoint '' A` ($A \subseteq \mathbb{R}$) is finite of
cardinality at most $2$. -/
theorem finite_and_ncard_le_two_of_subset_image_unitCircleQuarticPoint_of_collinear
    {A : Set ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : T ⊆ unitCircleQuarticPoint '' A) (hcol : Collinear ℝ T) :
    T.Finite ∧ T.ncard ≤ 2 :=
  finite_and_ncard_le_two_of_subset_unitSphere_of_collinear
    (hT.trans (subset_unitSphere_image_unitCircleQuarticPoint A)) hcol

/-- For every $A \subseteq \mathbb{Q}$, `unitCircleRatPoint '' A` is a rational distance set. -/
theorem isRationalDistanceSet_image_unitCircleRatPoint (A : Set ℚ) :
    IsRationalDistanceSet (unitCircleRatPoint '' A) := by
  rw [isRationalDistanceSet_iff]; rintro _ ⟨t₁, -, rfl⟩ _ ⟨t₂, -, rfl⟩
  exact ⟨4 * |t₁ - t₂| * |1 + t₁ * t₂| / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)),
    dist_unitCircleRatPoint t₁ t₂⟩

/-- For every $A \subseteq \mathbb{Q}$, `unitCircleRatPoint '' A` is contained in the unit circle
$S^1$. -/
theorem subset_unitSphere_image_unitCircleRatPoint (A : Set ℚ) :
    unitCircleRatPoint '' A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rintro _ ⟨t, -, rfl⟩; exact mem_sphere_zero_unitCircleRatPoint t

/-- For any $A \subseteq \{t \in \mathbb{Q} \mid 0 < t\}$, `unitCircleRatPoint` is injective on
$A$. -/
theorem injOn_unitCircleRatPoint_of_subset_pos {A : Set ℚ} (hA : A ⊆ {t : ℚ | 0 < t}) :
    Set.InjOn unitCircleRatPoint A :=
  injective_unitCircleRatPoint_pos.mono hA

/-- No three distinct points of `unitCircleRatPoint '' A` ($A \subseteq \mathbb{Q}$) are
collinear. -/
theorem not_collinear_of_mem_image_unitCircleRatPoint {A : Set ℚ}
    {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCircleRatPoint '' A) (hy : y ∈ unitCircleRatPoint '' A)
    (hz : z ∈ unitCircleRatPoint '' A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_of_mem_unitSphere (subset_unitSphere_image_unitCircleRatPoint A hx)
    (subset_unitSphere_image_unitCircleRatPoint A hy)
    (subset_unitSphere_image_unitCircleRatPoint A hz) hxy hxz hyz

/-- Every collinear subset of `unitCircleRatPoint '' A` ($A \subseteq \mathbb{Q}$) is finite of
cardinality at most $2$. -/
theorem finite_and_ncard_le_two_of_subset_image_unitCircleRatPoint_of_collinear
    {A : Set ℚ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : T ⊆ unitCircleRatPoint '' A) (hcol : Collinear ℝ T) :
    T.Finite ∧ T.ncard ≤ 2 :=
  finite_and_ncard_le_two_of_subset_unitSphere_of_collinear
    (hT.trans (subset_unitSphere_image_unitCircleRatPoint A)) hcol

/-- The positive-integer family $\{\gamma(k) \mid k \in \mathbb{N},\; k \ge 1\}$ is an infinite
rational-distance subset of the unit circle $S^1$ with no three collinear points. -/
theorem infinite_image_unitCircleRatPoint_nat_ge_one :
    ((fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k}).Infinite ∧
      (fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k} ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsRationalDistanceSet ((fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k}) ∧
      ∀ T ⊆ (fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k}, Collinear ℝ T →
        T.Finite ∧ T.ncard ≤ 2 := by
  have hsub_rat : (fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k} ⊆
      unitCircleRatPoint '' {t : ℚ | 0 < t} := by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, Set.mem_ofPred.mpr (Nat.cast_pos.mpr hk), rfl⟩
  have hinj : Function.Injective (fun n : ℕ ↦ unitCircleRatPoint ((n + 1 : ℕ) : ℚ)) :=
    fun m n hmn ↦ Nat.succ_injective <| Nat.cast_injective <| injective_unitCircleRatPoint_pos
      (by positivity : (0 : ℚ) < ((m + 1 : ℕ) : ℚ))
      (by positivity : (0 : ℚ) < ((n + 1 : ℕ) : ℚ)) hmn
  have hrange : Set.range (fun n : ℕ ↦ unitCircleRatPoint ((n + 1 : ℕ) : ℚ)) ⊆
      (fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k} := by
    rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Nat.le_add_left 1 n, rfl⟩
  exact ⟨(Set.infinite_range_of_injective hinj).mono hrange,
    hsub_rat.trans (subset_unitSphere_image_unitCircleRatPoint _),
    (isRationalDistanceSet_image_unitCircleRatPoint _).subset hsub_rat,
    fun _ hT hcol ↦ finite_and_ncard_le_two_of_subset_image_unitCircleRatPoint_of_collinear
      (hT.trans hsub_rat) hcol⟩

/-- The positive-rational image $\gamma(\mathbb{Q}_{>0})$ is an infinite rational-distance subset of
the unit circle $S^1$ with no three collinear points. -/
theorem infinite_image_unitCircleRatPoint_pos :
    (unitCircleRatPoint '' {t : ℚ | 0 < t}).Infinite ∧
      unitCircleRatPoint '' {t : ℚ | 0 < t} ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsRationalDistanceSet (unitCircleRatPoint '' {t : ℚ | 0 < t}) ∧
      ∀ T ⊆ unitCircleRatPoint '' {t : ℚ | 0 < t}, Collinear ℝ T →
        T.Finite ∧ T.ncard ≤ 2 := by
  have hsub_rat : (fun k : ℕ ↦ unitCircleRatPoint k) '' {k : ℕ | 1 ≤ k} ⊆
      unitCircleRatPoint '' {t : ℚ | 0 < t} := by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, Set.mem_ofPred.mpr (Nat.cast_pos.mpr hk), rfl⟩
  exact ⟨infinite_image_unitCircleRatPoint_nat_ge_one.1.mono hsub_rat,
    subset_unitSphere_image_unitCircleRatPoint _,
    isRationalDistanceSet_image_unitCircleRatPoint _,
    fun _ hT hcol ↦
      finite_and_ncard_le_two_of_subset_image_unitCircleRatPoint_of_collinear hT hcol⟩

/-! ### Section 3: Erdős--Ulam Conjecture, Sharpness Witnesses, and Dense Extraction -/

/-- The **Erdős--Ulam Conjecture**: no dense subset of $\mathbb{R}^2$ is a rational distance set. -/
@[expose] def ErdosUlamConjecture : Prop :=
  ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ IsRationalDistanceSet S

theorem erdosUlamConjecture_def :
    ErdosUlamConjecture =
      ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ IsRationalDistanceSet S := rfl

@[grind =] theorem erdosUlamConjecture_iff :
    ErdosUlamConjecture ↔
      ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧ IsRationalDistanceSet S := Iff.rfl

/-- Equivalent open-disk formulation of `ErdosUlamConjecture`: every planar rational distance set
$S \subseteq \mathbb{R}^2$ misses some open Euclidean ball `Metric.ball p ε` ($\varepsilon > 0$). -/
theorem erdosUlamConjecture_iff_exists_disjoint_ball :
    ErdosUlamConjecture ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
        ∃ p : EuclideanSpace ℝ (Fin 2), ∃ ε > 0, Disjoint (Metric.ball p ε) S := by
  rw [erdosUlamConjecture_iff]
  refine ⟨fun h S hRat ↦ ?_, fun h ⟨S, hD, hRat⟩ ↦ ?_⟩
  · have hnd : ¬ Dense S := fun hD ↦ h ⟨S, hD, hRat⟩
    rw [Metric.dense_iff] at hnd; push Not at hnd
    obtain ⟨p, ε, hε, hemp⟩ := hnd
    exact ⟨p, ε, hε, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
  · obtain ⟨p, ε, hε, hdisj⟩ := h S hRat
    exact (Set.disjoint_iff_inter_eq_empty.mp hdisj).subset
      (Metric.dense_iff.mp hD p ε hε).some_mem

private def planarCollinearDet (A B C : R2) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

private lemma planarCollinearDet_eq_zero_of_collinear {A B C : R2}
    (hcol : Collinear ℝ ({A, B, C} : Set R2)) : planarCollinearDet A B C = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R2))).mp hcol
  obtain ⟨rB, rfl⟩ := hv B (by simp); obtain ⟨rC, rfl⟩ := hv C (by simp)
  simp only [planarCollinearDet, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private def planarCosphericalDet (A B C E : R2) : ℝ :=
  let bj0 := B 0 - A 0; let bj1 := B 1 - A 1; let ck0 := C 0 - A 0; let ck1 := C 1 - A 1
  let dl0 := E 0 - A 0; let dl1 := E 1 - A 1
  let nb := bj0 ^ 2 + bj1 ^ 2; let nc := ck0 ^ 2 + ck1 ^ 2; let nd := dl0 ^ 2 + dl1 ^ 2
  bj0 * (ck1 * nd - dl1 * nc) - bj1 * (ck0 * nd - dl0 * nc) + nb * (ck0 * dl1 - dl0 * ck1)

private lemma planarCosphericalDet_eq_zero_of_cospherical {A B C E : R2}
    (h : Cospherical ({A, B, C, E} : Set R2)) : planarCosphericalDet A B C E = 0 := by
  obtain ⟨O, rad, hO⟩ := h
  have hsq : ∀ {X : R2}, X ∈ ({A, B, C, E} : Set R2) →
      (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = rad ^ 2 := fun hX ↦ by rw [← r2_dist_sq, hO _ hX]
  have hA := hsq (by simp : A ∈ _); have hB := hsq (by simp : B ∈ _)
  have hC := hsq (by simp : C ∈ _); have hE := hsq (by simp : E ∈ _)
  have hsub : ∀ {X : R2}, (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = rad ^ 2 →
      (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 =
        2 * ((X 0 - A 0) * (O 0 - A 0) + (X 1 - A 1) * (O 1 - A 1)) :=
    fun hX ↦ by linear_combination hX - hA
  dsimp only [planarCosphericalDet]; rw [hsub hB, hsub hC, hsub hE]; ring

private lemma nat_cast_sub_ne_zero {i j : ℕ} (h : i ≠ j) : (j : ℝ) - (i : ℝ) ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)

private lemma ne_of_apply_ne {α β : Type*} (f : α → β) {i j : α} (h : f i ≠ f j) : i ≠ j :=
  fun heq ↦ h (congrArg f heq)

/-- The $k$-th integer point $(k, k^2)$ on the parabola $y = x^2$ in $\mathbb{R}^2$. -/
@[expose] noncomputable def parabolaNatPoint (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k : ℝ), (k : ℝ) ^ 2]

theorem parabolaNatPoint_def (k : ℕ) : parabolaNatPoint k = !₂[(k : ℝ), (k : ℝ) ^ 2] := rfl

@[simp, grind =] theorem parabolaNatPoint_apply_zero (k : ℕ) : parabolaNatPoint k 0 = (k : ℝ) := rfl

@[simp, grind =]
theorem parabolaNatPoint_apply_one (k : ℕ) : parabolaNatPoint k 1 = (k : ℝ) ^ 2 := rfl

/-- `parabolaNatPoint` is injective on $\mathbb{N}$. -/
theorem parabolaNatPoint_injective : Function.Injective parabolaNatPoint :=
  fun _ _ hij ↦ Nat.cast_injective (congrArg (· 0) hij)

/-- The finite set $\{(k, k^2) \mid 1 \le k \le N\} \subseteq \mathbb{R}^2$ on $y = x^2$. -/
@[expose] noncomputable def parabolaNatFinset (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.Icc 1 N).image parabolaNatPoint

theorem parabolaNatFinset_def (N : ℕ) :
    parabolaNatFinset N = (Finset.Icc 1 N).image parabolaNatPoint := rfl

@[simp, grind =] theorem mem_parabolaNatFinset {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ parabolaNatFinset N ↔ ∃ k ∈ Finset.Icc 1 N, parabolaNatPoint k = x := Finset.mem_image

/-- `parabolaNatFinset N` has cardinality $N$. -/
@[simp] theorem card_parabolaNatFinset (N : ℕ) : (parabolaNatFinset N).card = N := by
  rw [parabolaNatFinset_def, Finset.card_image_of_injective _ parabolaNatPoint_injective,
    Nat.card_Icc]; omega

private lemma planarCollinearDet_parabolaNatPoint_ne_zero {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    planarCollinearDet (parabolaNatPoint i) (parabolaNatPoint j) (parabolaNatPoint k) ≠ 0 := by
  have hident : planarCollinearDet (parabolaNatPoint i) (parabolaNatPoint j) (parabolaNatPoint k) =
      ((j : ℝ) - i) * ((k : ℝ) - i) * ((k : ℝ) - j) := by
    dsimp only [planarCollinearDet]
    simp only [parabolaNatPoint_apply_zero, parabolaNatPoint_apply_one]; ring
  rw [hident]
  exact mul_ne_zero (mul_ne_zero (nat_cast_sub_ne_zero hij) (nat_cast_sub_ne_zero hik))
    (nat_cast_sub_ne_zero hjk)

private lemma planarCosphericalDet_parabolaNatPoint_ne_zero {i j k l : ℕ} (hi : 1 ≤ i)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    planarCosphericalDet (parabolaNatPoint i) (parabolaNatPoint j)
      (parabolaNatPoint k) (parabolaNatPoint l) ≠ 0 := by
  have hident : planarCosphericalDet (parabolaNatPoint i) (parabolaNatPoint j)
      (parabolaNatPoint k) (parabolaNatPoint l) =
      ((j : ℝ) - i) * ((k : ℝ) - i) * ((l : ℝ) - i) *
        ((k : ℝ) - j) * ((l : ℝ) - j) * ((l : ℝ) - k) * ((i : ℝ) + j + k + l) := by
    dsimp only [planarCosphericalDet]
    simp only [parabolaNatPoint_apply_zero, parabolaNatPoint_apply_one]; ring
  rw [hident]
  have hsum : ((i : ℝ) + j + k + l) ≠ 0 := by
    have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
    linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨⟨⟨⟨⟨⟨nat_cast_sub_ne_zero hij, nat_cast_sub_ne_zero hik⟩, nat_cast_sub_ne_zero hil⟩,
    nat_cast_sub_ne_zero hjk⟩, nat_cast_sub_ne_zero hjl⟩, nat_cast_sub_ne_zero hkl⟩, hsum⟩

/-- No three distinct points on the parabola $y = x^2$ over $\mathbb{N}$ are collinear. -/
theorem not_collinear_parabolaNatPoint {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({parabolaNatPoint i, parabolaNatPoint j, parabolaNatPoint k} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  fun hcol ↦ planarCollinearDet_parabolaNatPoint_ne_zero hij hik hjk
    (planarCollinearDet_eq_zero_of_collinear hcol)

/-- Every collinear subset of `parabolaNatFinset N` has cardinality at most $2$. -/
theorem card_le_two_of_subset_parabolaNatFinset_of_collinear {N : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T ⊆ parabolaNatFinset N)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) : T.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
  have hsub : ({x, y, z} : Set R2) ⊆ (T : Set R2) :=
    Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))
  obtain ⟨i, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hx)
  obtain ⟨j, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hy)
  obtain ⟨k, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hz)
  exact not_collinear_parabolaNatPoint (ne_of_apply_ne _ hxy) (ne_of_apply_ne _ hxz)
    (ne_of_apply_ne _ hyz) (hcol.subset hsub)

/-- No four distinct positive-integer points on the parabola $y = x^2$ are cospherical. -/
theorem not_cospherical_parabolaNatPoint {i j k l : ℕ} (hi : 1 ≤ i)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical ({parabolaNatPoint i, parabolaNatPoint j, parabolaNatPoint k,
      parabolaNatPoint l} : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun hcosph ↦ planarCosphericalDet_parabolaNatPoint_ne_zero hi hij hik hil hjk hjl hkl
    (planarCosphericalDet_eq_zero_of_cospherical hcosph)

/-- Every cospherical subset of `parabolaNatFinset N` has cardinality at most $3$. -/
theorem card_le_three_of_subset_parabolaNatFinset_of_cospherical {N : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T ⊆ parabolaNatFinset N)
    (hcosph : Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) : T.card ≤ 3 := by
  by_contra! hgt
  obtain ⟨w, hw, x, hx, y, hy, z, hz, hwx, hwy, hwz, hxy, hxz, hyz⟩ :=
    Finset.three_lt_card.mp hgt
  have hsub : ({w, x, y, z} : Set R2) ⊆ (T : Set R2) :=
    Set.insert_subset hw (Set.insert_subset hx
      (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))
  obtain ⟨i, hi_mem, rfl⟩ := mem_parabolaNatFinset.mp (hT hw)
  obtain ⟨j, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hx)
  obtain ⟨k, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hy)
  obtain ⟨l, -, rfl⟩ := mem_parabolaNatFinset.mp (hT hz)
  exact not_cospherical_parabolaNatPoint (Finset.mem_Icc.mp hi_mem).1
    (ne_of_apply_ne _ hwx) (ne_of_apply_ne _ hwy) (ne_of_apply_ne _ hwz)
    (ne_of_apply_ne _ hxy) (ne_of_apply_ne _ hxz) (ne_of_apply_ne _ hyz) (hcosph.subset hsub)

/-- For $N \ge 7$, `parabolaNatFinset N` is in line--circle general position, showing sharpness of
`not_inLineCircleGeneralPosition_of_card_le_six`. -/
theorem inLineCircleGeneralPosition_parabolaNatFinset {N : ℕ} (hN : 7 ≤ N) :
    InLineCircleGeneralPosition (parabolaNatFinset N) := by
  rw [inLineCircleGeneralPosition_iff]; have := card_parabolaNatFinset N
  refine ⟨fun T hTS hcol ↦ ?_, fun T hTS hcosph ↦ ?_⟩
  · have := card_le_two_of_subset_parabolaNatFinset_of_collinear hTS hcol
    have := Finset.card_sdiff_add_card_eq_card hTS; omega
  · have := card_le_three_of_subset_parabolaNatFinset_of_cospherical hTS hcosph
    have := Finset.card_sdiff_add_card_eq_card hTS; omega

/-- The finite set $\{(k, 0) \mid 1 \le k \le N\} \subseteq \mathbb{R}^2$ of $N$ integer points on
the horizontal axis, witnessing collinearity where circle-only concentration fails for $N \ge 6$. -/
@[expose] noncomputable def intAxisFinset (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.Icc 1 N).image fun k : ℕ ↦ (!₂[(k : ℝ), 0] : EuclideanSpace ℝ (Fin 2))

theorem intAxisFinset_def (N : ℕ) :
    intAxisFinset N =
      (Finset.Icc 1 N).image fun k : ℕ ↦ (!₂[(k : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := rfl

@[simp, grind =] theorem mem_intAxisFinset {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ intAxisFinset N ↔
      ∃ k ∈ Finset.Icc 1 N, (!₂[(k : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = x := Finset.mem_image

/-- `intAxisFinset N` has cardinality $N$. -/
@[simp] theorem card_intAxisFinset (N : ℕ) : (intAxisFinset N).card = N := by
  rw [intAxisFinset_def, Finset.card_image_of_injective, Nat.card_Icc]
  · omega
  · exact fun _ _ hij ↦ Nat.cast_injective (congrArg (· 0) hij)

/-- `intAxisFinset N` is an integral distance set. -/
theorem isIntegralDistanceSet_intAxisFinset (N : ℕ) :
    IsIntegralDistanceSet (intAxisFinset N : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isIntegralDistanceSet_iff]; intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_intAxisFinset.mp hx; obtain ⟨j, -, rfl⟩ := mem_intAxisFinset.mp hy
  have hd : dist (!₂[(i : ℝ), 0] : R2) (!₂[(j : ℝ), 0] : R2) = |(i : ℝ) - (j : ℝ)| :=
    (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [r2_dist_sq, sq_abs]; simp)
  exact ⟨|(i : ℤ) - (j : ℤ)|, by rw [hd]; push_cast; rfl⟩

/-- `intAxisFinset N` is a rational distance set. -/
theorem isRationalDistanceSet_intAxisFinset (N : ℕ) :
    IsRationalDistanceSet (intAxisFinset N : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isIntegralDistanceSet_intAxisFinset N).isRationalDistanceSet

/-- All points of `intAxisFinset N` are collinear. -/
theorem collinear_intAxisFinset (N : ℕ) :
    Collinear ℝ (intAxisFinset N : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨0, !₂[1, 0], fun x hx ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := mem_intAxisFinset.mp hx; exact ⟨(k : ℝ), r2_ext (by simp) (by simp)⟩

/-- Every cospherical subset of `intAxisFinset N` has cardinality at most $2$. -/
theorem card_le_two_of_subset_intAxisFinset_of_cospherical {N : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ intAxisFinset N)
    (hcosph : Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) : T.card ≤ 2 :=
  card_le_two_of_collinear_of_cospherical
    ((collinear_intAxisFinset N).subset (Finset.coe_subset.mpr hTS)) hcosph

/-- For $N \ge 6$, no cospherical subset of `intAxisFinset N` contains all but $\le 3$ points. -/
theorem three_lt_card_sdiff_intAxisFinset_of_cospherical {N : ℕ} (hN : 6 ≤ N)
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ intAxisFinset N)
    (hcosph : Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 < (intAxisFinset N \ T).card := by
  have := card_le_two_of_subset_intAxisFinset_of_cospherical hTS hcosph
  have := card_intAxisFinset N; have := Finset.card_sdiff_add_card_eq_card hTS; omega

/-- `intAxisFinset N` is not in line--circle general position for any $N \in \mathbb{N}$. -/
theorem not_inLineCircleGeneralPosition_intAxisFinset (N : ℕ) :
    ¬ InLineCircleGeneralPosition (intAxisFinset N) :=
  not_inLineCircleGeneralPosition_iff.mpr
    (Or.inl ⟨intAxisFinset N, Finset.Subset.refl _, by simp, collinear_intAxisFinset N⟩)

/-- The finite set $\{\mathrm{unitCircleRatPoint}(k) \mid 1 \le k \le N\} \subseteq \mathbb{R}^2$
of $N$ rational-distance points on the unit circle, refuting line-only concentration for $N \ge 7$.
-/
@[expose] noncomputable def unitCirclePosNatFinset (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.Icc 1 N).image fun k : ℕ ↦ unitCircleRatPoint k

theorem unitCirclePosNatFinset_def (N : ℕ) :
    unitCirclePosNatFinset N = (Finset.Icc 1 N).image fun k : ℕ ↦ unitCircleRatPoint k := rfl

@[simp, grind =] theorem mem_unitCirclePosNatFinset {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCirclePosNatFinset N ↔ ∃ k ∈ Finset.Icc 1 N, unitCircleRatPoint k = x :=
  Finset.mem_image

/-- `unitCirclePosNatFinset N` has cardinality $N$. -/
@[simp] theorem card_unitCirclePosNatFinset (N : ℕ) : (unitCirclePosNatFinset N).card = N := by
  rw [unitCirclePosNatFinset_def, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj hij
    exact Nat.cast_injective <| injective_unitCircleRatPoint_pos
      (Set.mem_ofPred.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1))
      (Set.mem_ofPred.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1)) hij

/-- `unitCirclePosNatFinset N` is a rational distance set. -/
theorem isRationalDistanceSet_unitCirclePosNatFinset (N : ℕ) :
    IsRationalDistanceSet (unitCirclePosNatFinset N : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (isRationalDistanceSet_image_unitCircleRatPoint Set.univ).subset fun x hx ↦ ?_
  obtain ⟨k, -, rfl⟩ := mem_unitCirclePosNatFinset.mp hx; exact ⟨k, trivial, rfl⟩

/-- All points of `unitCirclePosNatFinset N` are cospherical (lying on the unit circle). -/
theorem cospherical_unitCirclePosNatFinset (N : ℕ) :
    Cospherical (unitCirclePosNatFinset N : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨0, 1, fun x hx ↦ by obtain ⟨k, -, rfl⟩ := mem_unitCirclePosNatFinset.mp hx; simp⟩

/-- Every collinear subset of `unitCirclePosNatFinset N` has cardinality at most $2$. -/
theorem card_le_two_of_subset_unitCirclePosNatFinset_of_collinear {N : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ unitCirclePosNatFinset N)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) : T.card ≤ 2 :=
  card_le_two_of_collinear_of_cospherical hcol
    ((cospherical_unitCirclePosNatFinset N).subset (Finset.coe_subset.mpr hTS))

/-- For $N \ge 7$, no collinear subset of `unitCirclePosNatFinset N` contains all but $\le 4$
points. -/
theorem four_lt_card_sdiff_unitCirclePosNatFinset_of_collinear {N : ℕ} (hN : 7 ≤ N)
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ unitCirclePosNatFinset N)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    4 < (unitCirclePosNatFinset N \ T).card := by
  have := card_le_two_of_subset_unitCirclePosNatFinset_of_collinear hTS hcol
  have := card_unitCirclePosNatFinset N; have := Finset.card_sdiff_add_card_eq_card hTS; omega

/-- `unitCirclePosNatFinset N` is not in line--circle general position for any $N$. -/
theorem not_inLineCircleGeneralPosition_unitCirclePosNatFinset (N : ℕ) :
    ¬ InLineCircleGeneralPosition (unitCirclePosNatFinset N) :=
  not_inLineCircleGeneralPosition_iff.mpr
    (Or.inr ⟨unitCirclePosNatFinset N, Finset.Subset.refl _, by simp,
      cospherical_unitCirclePosNatFinset N⟩)

@[fun_prop] private lemma continuous_coord_eval {N : ℕ} (i : Fin N) (m : Fin 2) :
    Continuous (fun p : Fin N → R2 ↦ p i m) :=
  (PiLp.continuous_apply 2 _ m).comp (continuous_apply i)

private lemma continuous_planarCollinearDet_eval {N : ℕ} (i j k : Fin N) :
    Continuous (fun p : Fin N → R2 ↦ planarCollinearDet (p i) (p j) (p k)) := by
  dsimp only [planarCollinearDet]; fun_prop

private lemma continuous_planarCosphericalDet_eval {N : ℕ} (i j k l : Fin N) :
    Continuous (fun p : Fin N → R2 ↦ planarCosphericalDet (p i) (p j) (p k) (p l)) := by
  dsimp only [planarCosphericalDet]; fun_prop

private lemma fin_succ_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) : i.1 + 1 ≠ j.1 + 1 :=
  fun heq ↦ h (Fin.ext (Nat.succ_injective heq))

/-- Every dense subset $D \subseteq \mathbb{R}^2$ contains a finite subset $S$ of prescribed
cardinality $N$ with no $3$ distinct points collinear and no $4$ distinct points cospherical. -/
theorem Dense.exists_finset_card_eq_no_three_collinear_no_four_cospherical
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : Dense D) (N : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D ∧ S.card = N ∧
        (∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
          ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ T ⊆ S, Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) → T.card ≤ 3) := by
  let U₁ : Set (Fin N → R2) := ⋂ (i : Fin N) (j : Fin N) (_ : i ≠ j), {p | p i ≠ p j}
  let U₂ : Set (Fin N → R2) :=
    ⋂ (i : Fin N) (j : Fin N) (k : Fin N) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
      {p | planarCollinearDet (p i) (p j) (p k) ≠ 0}
  let U₃ : Set (Fin N → R2) :=
    ⋂ (i : Fin N) (j : Fin N) (k : Fin N) (l : Fin N)
      (_ : i ≠ j) (_ : i ≠ k) (_ : i ≠ l) (_ : j ≠ k) (_ : j ≠ l) (_ : k ≠ l),
      {p | planarCosphericalDet (p i) (p j) (p k) (p l) ≠ 0}
  have hU₁ : IsOpen U₁ := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hU₂ : IsOpen U₂ := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦
        isOpen_compl_singleton.preimage (continuous_planarCollinearDet_eval i j k)
  have hU₃ : IsOpen U₃ := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
          isOpen_iInter_of_finite fun _ ↦
            isOpen_compl_singleton.preimage (continuous_planarCosphericalDet_eval i j k l)
  let p₀ : Fin N → R2 := fun i ↦ parabolaNatPoint (i.1 + 1)
  have hp₀ : p₀ ∈ U₁ ∩ U₂ ∩ U₃ :=
    ⟨⟨by simp only [U₁, Set.mem_iInter, Set.mem_ofPred]
         exact fun _ _ hij heq ↦ fin_succ_ne hij (parabolaNatPoint_injective heq),
      by simp only [U₂, Set.mem_iInter, Set.mem_ofPred]
         exact fun _ _ _ hij hik hjk ↦ planarCollinearDet_parabolaNatPoint_ne_zero
           (fin_succ_ne hij) (fin_succ_ne hik) (fin_succ_ne hjk)⟩,
     by simp only [U₃, Set.mem_iInter, Set.mem_ofPred]
        exact fun i _ _ _ hij hik hil hjk hjl hkl ↦ planarCosphericalDet_parabolaNatPoint_ne_zero
          (Nat.le_add_left 1 i.1) (fin_succ_ne hij) (fin_succ_ne hik) (fin_succ_ne hil)
          (fin_succ_ne hjk) (fin_succ_ne hjl) (fin_succ_ne hkl)⟩
  obtain ⟨p, ⟨⟨hp₁, hp₂⟩, hp₃⟩, hpD⟩ :=
    (dense_pi Set.univ fun _ : Fin N ↦ fun _ ↦ hD).inter_open_nonempty
      (U₁ ∩ U₂ ∩ U₃) ((hU₁.inter hU₂).inter hU₃) ⟨p₀, hp₀⟩
  simp only [U₁, U₂, U₃, Set.mem_iInter, Set.mem_ofPred] at hp₁ hp₂ hp₃
  have hp_inj : Function.Injective p := fun i j heq ↦ by by_contra hij; exact hp₁ i j hij heq
  refine ⟨Finset.univ.image p, fun x hx ↦ ?_, ?_, fun x y z hx hy hz hxy hxz hyz hcol ↦ ?_,
    fun T hTS hcosph ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hpD i trivial
  · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact hp₂ i j k (ne_of_apply_ne _ hxy) (ne_of_apply_ne _ hxz) (ne_of_apply_ne _ hyz)
      (planarCollinearDet_eq_zero_of_collinear hcol)
  · by_contra! hgt
    obtain ⟨w, hw, x, hx, y, hy, z, hz, hwx, hwy, hwz, hxy, hxz, hyz⟩ := Finset.three_lt_card.mp hgt
    have hsub : ({w, x, y, z} : Set R2) ⊆ (T : Set R2) := Set.insert_subset hw
      (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hTS hw)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hTS hx)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hTS hy)
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (hTS hz)
    exact hp₃ i j k l (ne_of_apply_ne _ hwx) (ne_of_apply_ne _ hwy) (ne_of_apply_ne _ hwz)
      (ne_of_apply_ne _ hxy) (ne_of_apply_ne _ hxz) (ne_of_apply_ne _ hyz)
      (planarCosphericalDet_eq_zero_of_cospherical (hcosph.subset hsub))

/-- Every dense subset $D \subseteq \mathbb{R}^2$ contains a finite subset $S$ of prescribed
cardinality $N \ge 7$ in line--circle general position. -/
theorem Dense.exists_finset_card_eq_inLineCircleGeneralPosition
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : Dense D) {N : ℕ} (hN : 7 ≤ N) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ D ∧ S.card = N ∧ InLineCircleGeneralPosition S := by
  obtain ⟨S, hSD, hScard, hcol, hcosph⟩ :=
    Dense.exists_finset_card_eq_no_three_collinear_no_four_cospherical hD N
  refine ⟨S, hSD, hScard, inLineCircleGeneralPosition_iff.mpr ⟨fun T hTS hTcol ↦ ?_,
    fun T hTS hTcosph ↦ ?_⟩⟩
  · have hT_le : T.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
      exact hcol (hTS hx) (hTS hy) (hTS hz) hxy hxz hyz (hTcol.subset
        (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))))
    have := Finset.card_sdiff_add_card_eq_card hTS; omega
  · have := hcosph T hTS hTcosph; have := Finset.card_sdiff_add_card_eq_card hTS; omega

end PaperLib.EuclideanGeometry
