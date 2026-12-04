module

public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Vertex Angles, Noncollinearity, Amplitude, Defect, and First Law of Cosines

This module defines coordinate-free hyperbolic vertex cosines and angles, noncollinear triples,
the three-point hyperbolic amplitude, and the hyperbolic angular defect on the upper unit
hyperboloid `TauCeti.hyperboloid E` over any real inner product space `E`, and establishes the
first hyperbolic law of cosines, the hyperbolic Pythagorean theorem, strict hypotenuse inequality,
metric betweenness and same-ray degeneracy criteria, and non-vacuity witnesses.

## Main declarations

- `TauCeti.Hyperboloid.hyperboloidCosAngle`, `TauCeti.Hyperboloid.hyperboloidAngle`: intrinsic
  hyperbolic vertex cosine and vertex angle on `hyperboloid E`.
- `TauCeti.Hyperboloid.IsNoncollinearTriple`, `TauCeti.Hyperboloid.hyperboloidAmplitude`,
  `TauCeti.Hyperboloid.hyperboloidTriangleDefect`: noncollinear triples, three-point hyperbolic
  amplitude, and hyperbolic angular defect.
- `TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_first_law_of_cosines`,
  `TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_div_two_iff`,
  `TauCeti.Hyperboloid.max_hyperboloidDist_lt_of_hyperboloidAngle_eq_pi_div_two`,
  `TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_iff`,
  `TauCeti.Hyperboloid.hyperboloidAngle_eq_zero_iff`,
  `TauCeti.Hyperboloid.isNoncollinearTriple_iff_angle_mem_Ioo`,
  `TauCeti.Hyperboloid.exists_isNoncollinearTriple`,
  `TauCeti.Hyperboloid.exists_pairwise_ne_not_isNoncollinearTriple`: first hyperbolic law of
  cosines, hyperbolic Pythagorean theorem, strict hypotenuse inequality, metric degeneracy
  criteria, and non-vacuity witnesses.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid

/-! ### Intrinsic hyperbolic vertex angle, noncollinear triples, amplitude, and angular defect -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **hyperbolic angle cosine** at vertex `p` between `q` and `r` on `hyperboloid E`, defined
by `lorentzForm (tangentProjection p q) (tangentProjection p r) /
  (sinh (hyperboloidDist p q) * sinh (hyperboloidDist p r))` and evaluating to `0` when `q = p` or
`r = p`. -/
noncomputable def hyperboloidCosAngle (p q r : hyperboloid E) : ℝ :=
  lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r) /
    (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r))

/-- Definitional formula for `hyperboloidCosAngle`. -/
lemma hyperboloidCosAngle_def (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r =
      lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r) /
        (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r)) := by
  rfl

/-- Ambient tangent-projection Lorentz pairing expressed in terms of hyperbolic cosines of
intrinsic distances. -/
theorem lorentzForm_tangentProjection_eq_cosh (p q r : hyperboloid E) :
    lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r) =
      Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
        Real.cosh (hyperboloidDist q r) := by
  rw [lorentzForm_tangentProjection_apply, cosh_hyperboloidDist, cosh_hyperboloidDist,
    cosh_hyperboloidDist]
  ring

/-- Lorentz square of the tangent projection `tangentProjection p q` equals
`sinh (hyperboloidDist p q) ^ 2`. -/
theorem lorentzForm_tangentProjection_self_eq_sinh_sq (p q : hyperboloid E) :
    lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p q) =
      Real.sinh (hyperboloidDist p q) ^ 2 := by
  rw [lorentzForm_tangentProjection_eq_cosh, hyperboloidDist_self, Real.cosh_zero, Real.sinh_sq]
  ring

/-- Expression for `hyperboloidCosAngle p q r` purely in terms of `cosh` and `sinh` of intrinsic
hyperboloid distances. -/
theorem hyperboloidCosAngle_eq_cosh (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r =
      (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
          Real.cosh (hyperboloidDist q r)) /
        (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r)) := by
  rw [hyperboloidCosAngle_def, lorentzForm_tangentProjection_eq_cosh]

/-- Degenerate evaluation of `hyperboloidCosAngle` when the first endpoint equals the vertex. -/
@[simp, grind =]
theorem hyperboloidCosAngle_self_left (p r : hyperboloid E) :
    hyperboloidCosAngle p p r = 0 := by
  rw [hyperboloidCosAngle_def, hyperboloidDist_self, Real.sinh_zero, zero_mul, div_zero]

/-- Degenerate evaluation of `hyperboloidCosAngle` when the second endpoint equals the vertex. -/
@[simp, grind =]
theorem hyperboloidCosAngle_self_right (p q : hyperboloid E) :
    hyperboloidCosAngle p q p = 0 := by
  rw [hyperboloidCosAngle_def, hyperboloidDist_self, Real.sinh_zero, mul_zero, div_zero]

/-- Symmetry of `hyperboloidCosAngle` in its outer arguments. -/
theorem hyperboloidCosAngle_comm (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r = hyperboloidCosAngle p r q := by
  rw [hyperboloidCosAngle_def, hyperboloidCosAngle_def, lorentzForm_comm, mul_comm]

/-- **Lorentz-isometry invariance** of `hyperboloidCosAngle` under `TauCeti.hyperboloidMap`. -/
@[simp, grind =]
theorem hyperboloidCosAngle_hyperboloidMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q r : hyperboloid E) :
    hyperboloidCosAngle (hyperboloidMap hq hL p) (hyperboloidMap hq hL q)
        (hyperboloidMap hq hL r) =
      hyperboloidCosAngle p q r := by
  rw [hyperboloidCosAngle_eq_cosh, hyperboloidCosAngle_eq_cosh,
    hyperboloidDist_hyperboloidMap, hyperboloidDist_hyperboloidMap,
    hyperboloidDist_hyperboloidMap]

/-- The **intrinsic hyperbolic vertex angle** `arccos (hyperboloidCosAngle p q r) ∈ [0, π]` at
vertex `p` between `q` and `r` on `hyperboloid E`. -/
noncomputable def hyperboloidAngle (p q r : hyperboloid E) : ℝ :=
  Real.arccos (hyperboloidCosAngle p q r)

/-- Definitional formula for `hyperboloidAngle`. -/
lemma hyperboloidAngle_def (p q r : hyperboloid E) :
    hyperboloidAngle p q r = Real.arccos (hyperboloidCosAngle p q r) := by
  rfl

/-- Nonnegativity of the intrinsic hyperbolic vertex angle. -/
theorem hyperboloidAngle_nonneg (p q r : hyperboloid E) : 0 ≤ hyperboloidAngle p q r := by
  rw [hyperboloidAngle_def]
  exact Real.arccos_nonneg _

/-- The intrinsic hyperbolic vertex angle is at most `π`. -/
theorem hyperboloidAngle_le_pi (p q r : hyperboloid E) : hyperboloidAngle p q r ≤ Real.pi := by
  rw [hyperboloidAngle_def]
  exact Real.arccos_le_pi _

/-- The intrinsic hyperbolic vertex angle lies in `[0, π]`. -/
theorem hyperboloidAngle_mem_Icc (p q r : hyperboloid E) :
    hyperboloidAngle p q r ∈ Icc 0 Real.pi :=
  ⟨hyperboloidAngle_nonneg p q r, hyperboloidAngle_le_pi p q r⟩

/-- Degenerate evaluation of `hyperboloidAngle` when the first endpoint equals the vertex. -/
@[simp, grind =]
theorem hyperboloidAngle_self_left (p r : hyperboloid E) :
    hyperboloidAngle p p r = Real.pi / 2 := by
  rw [hyperboloidAngle_def, hyperboloidCosAngle_self_left, Real.arccos_zero]

/-- Degenerate evaluation of `hyperboloidAngle` when the second endpoint equals the vertex. -/
@[simp, grind =]
theorem hyperboloidAngle_self_right (p q : hyperboloid E) :
    hyperboloidAngle p q p = Real.pi / 2 := by
  rw [hyperboloidAngle_def, hyperboloidCosAngle_self_right, Real.arccos_zero]

/-- Symmetry of `hyperboloidAngle` in its outer arguments. -/
theorem hyperboloidAngle_comm (p q r : hyperboloid E) :
    hyperboloidAngle p q r = hyperboloidAngle p r q := by
  rw [hyperboloidAngle_def, hyperboloidAngle_def, hyperboloidCosAngle_comm]

/-- **Lorentz-isometry invariance** of `hyperboloidAngle` under `TauCeti.hyperboloidMap`. -/
@[simp, grind =]
theorem hyperboloidAngle_hyperboloidMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q r : hyperboloid E) :
    hyperboloidAngle (hyperboloidMap hq hL p) (hyperboloidMap hq hL q)
        (hyperboloidMap hq hL r) =
      hyperboloidAngle p q r := by
  rw [hyperboloidAngle_def, hyperboloidAngle_def, hyperboloidCosAngle_hyperboloidMap]

/-- An ordered triple `(p, q, r)` on `hyperboloid E` is **noncollinear** if all three strict
metric triangle inequalities hold. -/
def IsNoncollinearTriple (p q r : hyperboloid E) : Prop :=
  hyperboloidDist q r < hyperboloidDist p q + hyperboloidDist p r ∧
    hyperboloidDist p r < hyperboloidDist p q + hyperboloidDist q r ∧
    hyperboloidDist p q < hyperboloidDist p r + hyperboloidDist q r

/-- Definitional equality for `IsNoncollinearTriple`. -/
lemma isNoncollinearTriple_def (p q r : hyperboloid E) :
    IsNoncollinearTriple p q r =
      (hyperboloidDist q r < hyperboloidDist p q + hyperboloidDist p r ∧
        hyperboloidDist p r < hyperboloidDist p q + hyperboloidDist q r ∧
        hyperboloidDist p q < hyperboloidDist p r + hyperboloidDist q r) := by
  rfl

/-- Unfolding equivalence for `IsNoncollinearTriple`. -/
@[grind =]
theorem isNoncollinearTriple_iff {p q r : hyperboloid E} :
    IsNoncollinearTriple p q r ↔
      hyperboloidDist q r < hyperboloidDist p q + hyperboloidDist p r ∧
        hyperboloidDist p r < hyperboloidDist p q + hyperboloidDist q r ∧
        hyperboloidDist p q < hyperboloidDist p r + hyperboloidDist q r := by
  rfl

/-- Swapping the second and third points preserves `IsNoncollinearTriple`. -/
theorem IsNoncollinearTriple.swap_right {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : IsNoncollinearTriple p r q := by
  rw [isNoncollinearTriple_iff] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  rw [hyperboloidDist_comm r q]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Swapping the first and second points preserves `IsNoncollinearTriple`. -/
theorem IsNoncollinearTriple.swap_left {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : IsNoncollinearTriple q p r := by
  rw [isNoncollinearTriple_iff] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  rw [hyperboloidDist_comm q p]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Cyclic permutation of `(p, q, r)` preserves `IsNoncollinearTriple`. -/
theorem IsNoncollinearTriple.rot {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : IsNoncollinearTriple q r p :=
  h.swap_left.swap_right

/-- Equivalence of `IsNoncollinearTriple` under swapping the outer vertices. -/
theorem isNoncollinearTriple_comm_right {p q r : hyperboloid E} :
    IsNoncollinearTriple p q r ↔ IsNoncollinearTriple p r q :=
  ⟨IsNoncollinearTriple.swap_right, IsNoncollinearTriple.swap_right⟩

/-- Equivalence of `IsNoncollinearTriple` under swapping the first two vertices. -/
theorem isNoncollinearTriple_comm_left {p q r : hyperboloid E} :
    IsNoncollinearTriple p q r ↔ IsNoncollinearTriple q p r :=
  ⟨IsNoncollinearTriple.swap_left, IsNoncollinearTriple.swap_left⟩

/-- Equivalence of `IsNoncollinearTriple` under cyclic permutation. -/
theorem isNoncollinearTriple_rot_iff {p q r : hyperboloid E} :
    IsNoncollinearTriple p q r ↔ IsNoncollinearTriple q r p :=
  ⟨IsNoncollinearTriple.rot, fun h ↦ h.rot.rot⟩

/-- In a noncollinear triple `(p, q, r)`, `p ≠ q`. -/
theorem ne_of_isNoncollinearTriple_pq {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : p ≠ q := by
  rintro rfl
  have h1 := (isNoncollinearTriple_iff.mp h).1
  rw [hyperboloidDist_self, zero_add] at h1
  exact lt_irrefl _ h1

/-- In a noncollinear triple `(p, q, r)`, `q ≠ p`. -/
theorem ne_of_isNoncollinearTriple_qp {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : q ≠ p :=
  (ne_of_isNoncollinearTriple_pq h).symm

/-- In a noncollinear triple `(p, q, r)`, `p ≠ r`. -/
theorem ne_of_isNoncollinearTriple_pr {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : p ≠ r :=
  ne_of_isNoncollinearTriple_pq h.swap_right

/-- In a noncollinear triple `(p, q, r)`, `r ≠ p`. -/
theorem ne_of_isNoncollinearTriple_rp {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : r ≠ p :=
  (ne_of_isNoncollinearTriple_pr h).symm

/-- In a noncollinear triple `(p, q, r)`, `q ≠ r`. -/
theorem ne_of_isNoncollinearTriple_qr {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : q ≠ r :=
  ne_of_isNoncollinearTriple_pq h.rot

/-- In a noncollinear triple `(p, q, r)`, `r ≠ q`. -/
theorem ne_of_isNoncollinearTriple_rq {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : r ≠ q :=
  (ne_of_isNoncollinearTriple_qr h).symm

/-- **Lorentz-isometry invariance** of `IsNoncollinearTriple` under `TauCeti.hyperboloidMap`. -/
@[grind =]
theorem isNoncollinearTriple_hyperboloidMap_iff {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) {p q r : hyperboloid E} :
    IsNoncollinearTriple (hyperboloidMap hq hL p) (hyperboloidMap hq hL q)
        (hyperboloidMap hq hL r) ↔
      IsNoncollinearTriple p q r := by
  simp only [isNoncollinearTriple_iff, hyperboloidDist_hyperboloidMap]

/-- The **three-point hyperbolic amplitude**
`1 - cosh² d(q,r) - cosh² d(p,r) - cosh² d(p,q) + 2 cosh d(q,r) cosh d(p,r) cosh d(p,q)` of a
triple `(p, q, r)` on `hyperboloid E`. -/
noncomputable def hyperboloidAmplitude (p q r : hyperboloid E) : ℝ :=
  1 - Real.cosh (hyperboloidDist q r) ^ 2 - Real.cosh (hyperboloidDist p r) ^ 2 -
    Real.cosh (hyperboloidDist p q) ^ 2 +
    2 * Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p r) *
      Real.cosh (hyperboloidDist p q)

/-- Definitional formula for `hyperboloidAmplitude`. -/
lemma hyperboloidAmplitude_def (p q r : hyperboloid E) :
    hyperboloidAmplitude p q r =
      1 - Real.cosh (hyperboloidDist q r) ^ 2 - Real.cosh (hyperboloidDist p r) ^ 2 -
        Real.cosh (hyperboloidDist p q) ^ 2 +
        2 * Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p r) *
          Real.cosh (hyperboloidDist p q) := by
  rfl

/-- Symmetry of `hyperboloidAmplitude` in the outer vertices. -/
theorem hyperboloidAmplitude_comm_right (p q r : hyperboloid E) :
    hyperboloidAmplitude p q r = hyperboloidAmplitude p r q := by
  rw [hyperboloidAmplitude_def, hyperboloidAmplitude_def, hyperboloidDist_comm q r]
  ring

/-- Symmetry of `hyperboloidAmplitude` in the first two vertices. -/
theorem hyperboloidAmplitude_comm_left (p q r : hyperboloid E) :
    hyperboloidAmplitude p q r = hyperboloidAmplitude q p r := by
  rw [hyperboloidAmplitude_def, hyperboloidAmplitude_def, hyperboloidDist_comm p q]
  ring

/-- Cyclic permutation invariance of `hyperboloidAmplitude`. -/
theorem hyperboloidAmplitude_rot (p q r : hyperboloid E) :
    hyperboloidAmplitude q r p = hyperboloidAmplitude p q r := by
  rw [hyperboloidAmplitude_comm_right q r p, hyperboloidAmplitude_comm_left q p r]

/-- **Lorentz-isometry invariance** of `hyperboloidAmplitude` under `TauCeti.hyperboloidMap`. -/
@[simp, grind =]
theorem hyperboloidAmplitude_hyperboloidMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q r : hyperboloid E) :
    hyperboloidAmplitude (hyperboloidMap hq hL p) (hyperboloidMap hq hL q)
        (hyperboloidMap hq hL r) =
      hyperboloidAmplitude p q r := by
  simp only [hyperboloidAmplitude_def, hyperboloidDist_hyperboloidMap]

/-- The **hyperbolic angular defect**
`π - (hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q)` of `(p, q, r)`
on `hyperboloid E`. -/
noncomputable def hyperboloidTriangleDefect (p q r : hyperboloid E) : ℝ :=
  Real.pi - (hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q)

/-- Definitional formula for `hyperboloidTriangleDefect`. -/
lemma hyperboloidTriangleDefect_def (p q r : hyperboloid E) :
    hyperboloidTriangleDefect p q r =
      Real.pi - (hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q) := by
  rfl

/-- Symmetry of `hyperboloidTriangleDefect` in the outer vertices. -/
theorem hyperboloidTriangleDefect_comm_right (p q r : hyperboloid E) :
    hyperboloidTriangleDefect p q r = hyperboloidTriangleDefect p r q := by
  rw [hyperboloidTriangleDefect_def, hyperboloidTriangleDefect_def,
    hyperboloidAngle_comm p q r, hyperboloidAngle_comm q r p, hyperboloidAngle_comm r p q]
  ring

/-- Cyclic permutation invariance of `hyperboloidTriangleDefect`. -/
theorem hyperboloidTriangleDefect_rot (p q r : hyperboloid E) :
    hyperboloidTriangleDefect q r p = hyperboloidTriangleDefect p q r := by
  rw [hyperboloidTriangleDefect_def, hyperboloidTriangleDefect_def]
  ring

/-- Symmetry of `hyperboloidTriangleDefect` in the first two vertices. -/
theorem hyperboloidTriangleDefect_comm_left (p q r : hyperboloid E) :
    hyperboloidTriangleDefect p q r = hyperboloidTriangleDefect q p r := by
  rw [← hyperboloidTriangleDefect_rot, hyperboloidTriangleDefect_comm_right]

/-- **Lorentz-isometry invariance** of `hyperboloidTriangleDefect` under
`TauCeti.hyperboloidMap`. -/
@[simp, grind =]
theorem hyperboloidTriangleDefect_hyperboloidMap {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q r : hyperboloid E) :
    hyperboloidTriangleDefect (hyperboloidMap hq hL p) (hyperboloidMap hq hL q)
        (hyperboloidMap hq hL r) =
      hyperboloidTriangleDefect p q r := by
  simp only [hyperboloidTriangleDefect_def, hyperboloidAngle_hyperboloidMap]

end Defs

/-! ### First law of cosines, Pythagorean theorem, and metric degeneracy criteria -/

section FirstLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared hyperbolic cosine of the vertex angle is at most `1`. -/
theorem hyperboloidCosAngle_sq_le_one (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r ^ 2 ≤ 1 := by
  rcases eq_or_ne q p with rfl | hq
  · simp
  rcases eq_or_ne r p with rfl | hr
  · simp
  have hpq := Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr hq.symm)
  have hpr := Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p r).mpr hr.symm)
  have hcs := lorentzForm_tangent_sq_le p (tangentProjection p q) (tangentProjection p r)
  rw [lorentzForm_tangentProjection_self_eq_sinh_sq,
    lorentzForm_tangentProjection_self_eq_sinh_sq, ← mul_pow] at hcs
  rwa [hyperboloidCosAngle_def, div_pow, div_le_one (sq_pos_of_pos (mul_pos hpq hpr))]

/-- The hyperbolic angle cosine lies in `[-1, 1]` in absolute value. -/
theorem abs_hyperboloidCosAngle_le_one (p q r : hyperboloid E) :
    |hyperboloidCosAngle p q r| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp (hyperboloidCosAngle_sq_le_one p q r)

/-- Lower bound `-1 ≤ hyperboloidCosAngle p q r`. -/
theorem neg_one_le_hyperboloidCosAngle (p q r : hyperboloid E) :
    -1 ≤ hyperboloidCosAngle p q r :=
  (abs_le.mp (abs_hyperboloidCosAngle_le_one p q r)).1

/-- Upper bound `hyperboloidCosAngle p q r ≤ 1`. -/
theorem hyperboloidCosAngle_le_one (p q r : hyperboloid E) :
    hyperboloidCosAngle p q r ≤ 1 :=
  (abs_le.mp (abs_hyperboloidCosAngle_le_one p q r)).2

/-- Cosine of the intrinsic hyperbolic vertex angle recovers `hyperboloidCosAngle`. -/
@[simp, grind =]
theorem cos_hyperboloidAngle (p q r : hyperboloid E) :
    Real.cos (hyperboloidAngle p q r) = hyperboloidCosAngle p q r := by
  rw [hyperboloidAngle_def]
  exact Real.cos_arccos (neg_one_le_hyperboloidCosAngle p q r) (hyperboloidCosAngle_le_one p q r)

/-- Sine of the intrinsic hyperbolic vertex angle is nonnegative. -/
theorem sin_hyperboloidAngle_nonneg (p q r : hyperboloid E) :
    0 ≤ Real.sin (hyperboloidAngle p q r) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (hyperboloidAngle_nonneg p q r) (hyperboloidAngle_le_pi p q r)

/-- Sine of the intrinsic hyperbolic vertex angle equals `√(1 - hyperboloidCosAngle p q r ^ 2)`. -/
theorem sin_hyperboloidAngle_eq_sqrt (p q r : hyperboloid E) :
    Real.sin (hyperboloidAngle p q r) = Real.sqrt (1 - hyperboloidCosAngle p q r ^ 2) := by
  rw [hyperboloidAngle_def, Real.sin_arccos]

private lemma sinh_hyperboloidDist_pos {p q : hyperboloid E} (hq : q ≠ p) :
    0 < Real.sinh (hyperboloidDist p q) :=
  Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr hq.symm)

private lemma sinh_hyperboloidDist_ne_zero {p q : hyperboloid E} (hq : q ≠ p) :
    Real.sinh (hyperboloidDist p q) ≠ 0 :=
  (sinh_hyperboloidDist_pos hq).ne'

/-- **First hyperbolic law of cosines**: holds unconditionally for all `p, q, r : hyperboloid E`. -/
theorem cosh_hyperboloidDist_eq_first_law_of_cosines (p q r : hyperboloid E) :
    Real.cosh (hyperboloidDist q r) =
      Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
        Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r) *
          Real.cos (hyperboloidAngle p q r) := by
  rcases eq_or_ne q p with rfl | hq
  · simp
  rcases eq_or_ne r p with rfl | hr
  · simp [hyperboloidDist_comm q r]
  have hpq := sinh_hyperboloidDist_ne_zero hq
  have hpr := sinh_hyperboloidDist_ne_zero hr
  rw [cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh]
  field_simp [hpq, hpr]
  ring

/-- **Hyperbolic Pythagorean theorem**: for `q ≠ p` and `r ≠ p`, `∠_p(q, r) = π / 2` if and only
if `cosh d(q, r) = cosh d(p, q) * cosh d(p, r)`. -/
theorem hyperboloidAngle_eq_pi_div_two_iff {p q r : hyperboloid E} (hq : q ≠ p) (hr : r ≠ p) :
    hyperboloidAngle p q r = Real.pi / 2 ↔
      Real.cosh (hyperboloidDist q r) =
        Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) := by
  rw [hyperboloidAngle_def, Real.arccos_eq_pi_div_two, hyperboloidCosAngle_eq_cosh,
    div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
  exact h.elim (fun h0 ↦ by linarith) fun h0 ↦
    absurd h0 (mul_ne_zero (sinh_hyperboloidDist_ne_zero hq) (sinh_hyperboloidDist_ne_zero hr))

/-- In a right-angled hyperbolic triangle at `p` (`q ≠ p`, `r ≠ p`, `∠_p(q, r) = π / 2`), the
hypotenuse strictly exceeds both legs: `max d(p, q) d(p, r) < d(q, r)`. -/
theorem max_hyperboloidDist_lt_of_hyperboloidAngle_eq_pi_div_two {p q r : hyperboloid E}
    (hq : q ≠ p) (hr : r ≠ p) (hright : hyperboloidAngle p q r = Real.pi / 2) :
    max (hyperboloidDist p q) (hyperboloidDist p r) < hyperboloidDist q r := by
  have hpyth := (hyperboloidAngle_eq_pi_div_two_iff hq hr).mp hright
  have h1_pq : 1 < Real.cosh (hyperboloidDist p q) :=
    Real.one_lt_cosh.mpr ((hyperboloidDist_pos_iff p q).mpr hq.symm).ne'
  have h1_pr : 1 < Real.cosh (hyperboloidDist p r) :=
    Real.one_lt_cosh.mpr ((hyperboloidDist_pos_iff p r).mpr hr.symm).ne'
  have hlt_pq : hyperboloidDist p q < hyperboloidDist q r := by
    have hc : Real.cosh (hyperboloidDist p q) < Real.cosh (hyperboloidDist q r) := by
      rw [hpyth]; nlinarith [Real.cosh_pos (hyperboloidDist p q)]
    rwa [Real.cosh_lt_cosh, abs_of_nonneg (hyperboloidDist_nonneg p q),
      abs_of_nonneg (hyperboloidDist_nonneg q r)] at hc
  have hlt_pr : hyperboloidDist p r < hyperboloidDist q r := by
    have hc : Real.cosh (hyperboloidDist p r) < Real.cosh (hyperboloidDist q r) := by
      rw [hpyth]; nlinarith [Real.cosh_pos (hyperboloidDist p r)]
    rwa [Real.cosh_lt_cosh, abs_of_nonneg (hyperboloidDist_nonneg p r),
      abs_of_nonneg (hyperboloidDist_nonneg q r)] at hc
  exact max_lt hlt_pq hlt_pr

/-- **Metric betweenness criterion**: for `q ≠ p` and `r ≠ p`, `∠_p(q, r) = π` if and only if
`d(q, r) = d(p, q) + d(p, r)`. -/
theorem hyperboloidAngle_eq_pi_iff {p q r : hyperboloid E} (hq : q ≠ p) (hr : r ≠ p) :
    hyperboloidAngle p q r = Real.pi ↔
      hyperboloidDist q r = hyperboloidDist p q + hyperboloidDist p r := by
  have hden := mul_pos (sinh_hyperboloidDist_pos hq) (sinh_hyperboloidDist_pos hr)
  have heq : hyperboloidCosAngle p q r ≤ -1 ↔ hyperboloidCosAngle p q r = -1 :=
    ⟨fun h ↦ le_antisymm h (neg_one_le_hyperboloidCosAngle p q r), fun h ↦ h.le⟩
  rw [hyperboloidAngle_def, Real.arccos_eq_pi, heq, hyperboloidCosAngle_eq_cosh,
    div_eq_iff hden.ne']
  refine ⟨fun h ↦ Real.cosh_injOn (hyperboloidDist_nonneg q r)
    (add_nonneg (hyperboloidDist_nonneg p q) (hyperboloidDist_nonneg p r)) ?_, fun h ↦ ?_⟩
  · rw [Real.cosh_add]; linarith
  · have hc := Real.cosh_add (hyperboloidDist p q) (hyperboloidDist p r); rw [← h] at hc; linarith

/-- **Same-ray alignment criterion**: for `q ≠ p` and `r ≠ p`, `∠_p(q, r) = 0` if and only if
`d(q, r) = |d(p, q) - d(p, r)|`. -/
theorem hyperboloidAngle_eq_zero_iff {p q r : hyperboloid E} (hq : q ≠ p) (hr : r ≠ p) :
    hyperboloidAngle p q r = 0 ↔
      hyperboloidDist q r = |hyperboloidDist p q - hyperboloidDist p r| := by
  have hden := mul_pos (sinh_hyperboloidDist_pos hq) (sinh_hyperboloidDist_pos hr)
  have heq : 1 ≤ hyperboloidCosAngle p q r ↔ hyperboloidCosAngle p q r = 1 :=
    ⟨fun h ↦ le_antisymm (hyperboloidCosAngle_le_one p q r) h, fun h ↦ h.symm.le⟩
  rw [hyperboloidAngle_def, Real.arccos_eq_zero, heq, hyperboloidCosAngle_eq_cosh,
    div_eq_iff hden.ne']
  refine ⟨fun h ↦ Real.cosh_injOn (hyperboloidDist_nonneg q r) (abs_nonneg _) ?_, fun h ↦ ?_⟩
  · rw [Real.cosh_abs, Real.cosh_sub]; linarith
  · have hc : Real.cosh (hyperboloidDist q r) =
        Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
          Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r) := by
      rw [h, Real.cosh_abs, Real.cosh_sub]
    linarith

/-- **Angle characterization of noncollinearity**: `(p, q, r)` is noncollinear if and only if
`q ≠ p`, `r ≠ p`, and `0 < hyperboloidAngle p q r < π`. -/
theorem isNoncollinearTriple_iff_angle_mem_Ioo (p q r : hyperboloid E) :
    IsNoncollinearTriple p q r ↔
      q ≠ p ∧ r ≠ p ∧ 0 < hyperboloidAngle p q r ∧ hyperboloidAngle p q r < Real.pi := by
  constructor
  · intro h
    have hq := ne_of_isNoncollinearTriple_qp h
    have hr := ne_of_isNoncollinearTriple_rp h
    rcases (isNoncollinearTriple_iff.mp h) with ⟨h1, h2, h3⟩
    have hne0 : hyperboloidAngle p q r ≠ 0 := fun h0 ↦ by
      have habs := (hyperboloidAngle_eq_zero_iff hq hr).mp h0
      rcases le_total (hyperboloidDist p r) (hyperboloidDist p q) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs; linarith
    have hnepi : hyperboloidAngle p q r ≠ Real.pi := fun hpi ↦ by
      linarith [(hyperboloidAngle_eq_pi_iff hq hr).mp hpi]
    exact ⟨hq, hr, lt_of_le_of_ne (hyperboloidAngle_nonneg p q r) hne0.symm,
      lt_of_le_of_ne (hyperboloidAngle_le_pi p q r) hnepi⟩
  · rintro ⟨hq, hr, hpos, hlt⟩
    have htri_qr : hyperboloidDist q r ≤ hyperboloidDist p q + hyperboloidDist p r := by
      simpa [hyperboloidDist_comm q p] using hyperboloidDist_triangle q p r
    have hne_sum : hyperboloidDist q r ≠ hyperboloidDist p q + hyperboloidDist p r :=
      fun heq ↦ hlt.ne ((hyperboloidAngle_eq_pi_iff hq hr).mpr heq)
    have hne_abs : hyperboloidDist q r ≠ |hyperboloidDist p q - hyperboloidDist p r| :=
      fun heq ↦ hpos.ne' ((hyperboloidAngle_eq_zero_iff hq hr).mpr heq)
    rw [isNoncollinearTriple_iff]
    refine ⟨lt_of_le_of_ne htri_qr hne_sum,
      lt_of_le_of_ne (hyperboloidDist_triangle p q r) fun heq ↦ hne_abs ?_,
      lt_of_le_of_ne (by simpa [hyperboloidDist_comm r q] using hyperboloidDist_triangle p r q)
        fun heq ↦ hne_abs ?_⟩
    · rw [heq, show hyperboloidDist p q - (hyperboloidDist p q + hyperboloidDist q r) =
        -hyperboloidDist q r by ring, abs_neg, abs_of_nonneg (hyperboloidDist_nonneg q r)]
    · rw [heq, add_sub_cancel_left, abs_of_nonneg (hyperboloidDist_nonneg q r)]

private lemma norm_sq_toLp_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [pow_two]

/-- Positive non-vacuity witness on `hyperboloid (EuclideanSpace ℝ (Fin 2))`: an explicit
right-angled noncollinear triple. -/
theorem exists_isNoncollinearTriple :
    ∃ p q r : hyperboloid (EuclideanSpace ℝ (Fin 2)), IsNoncollinearTriple p q r := by
  let p : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e₀
  let r : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e₁
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by simpa [e₀] using norm_sq_toLp_two 1 0
  have hnorm_e₁ : ‖e₁‖ ^ 2 = 1 := by simpa [e₁] using norm_sq_toLp_two 0 1
  have hinner_01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hqp : q ≠ p := fun h ↦ by
    have h2 : e₀ = 0 := by simpa [p, q] using congrArg parametrization.symm h
    rw [h2] at hnorm_e₀; norm_num at hnorm_e₀
  have hrp : r ≠ p := fun h ↦ by
    have h2 : e₁ = 0 := by simpa [p, r] using congrArg parametrization.symm h
    rw [h2] at hnorm_e₁; norm_num at hnorm_e₁
  have hright : hyperboloidAngle p q r = Real.pi / 2 := by
    rw [hyperboloidAngle_eq_pi_div_two_iff hqp hrp, cosh_hyperboloidDist, cosh_hyperboloidDist,
      cosh_hyperboloidDist]
    simp only [p, q, r, coe_parametrization, lorentzForm_apply, hinner_01, hnorm_e₀, hnorm_e₁,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      inner_zero_left, zero_sub, neg_neg]
    norm_num
  exact ⟨p, q, r, (isNoncollinearTriple_iff_angle_mem_Ioo p q r).mpr
    ⟨hqp, hrp, by rw [hright]; positivity, by rw [hright]; linarith [Real.pi_pos]⟩⟩

/-- Negative non-tautology witness on `hyperboloid (EuclideanSpace ℝ (Fin 2))`: three pairwise
distinct collinear points along a single geodesic line. -/
theorem exists_pairwise_ne_not_isNoncollinearTriple :
    ∃ p q r : hyperboloid (EuclideanSpace ℝ (Fin 2)),
      p ≠ q ∧ q ≠ r ∧ r ≠ p ∧ ¬ IsNoncollinearTriple p q r := by
  let p : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  let vpos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sinh 1, 0]
  let vneg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sinh 1, 0]
  let q : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization vneg
  let r : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization vpos
  have hsh_pos : 0 < Real.sinh (1 : ℝ) := Real.sinh_pos_iff.mpr one_pos
  have hnorm_pos : ‖vpos‖ ^ 2 = Real.sinh 1 ^ 2 := by
    simpa [vpos] using norm_sq_toLp_two (Real.sinh 1) 0
  have hnorm_neg : ‖vneg‖ ^ 2 = Real.sinh 1 ^ 2 := by
    simpa [vneg] using norm_sq_toLp_two (-Real.sinh 1) 0
  have hinner_qr : ⟪vneg, vpos⟫_ℝ = -(Real.sinh 1 ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vpos, vneg, pow_two]
  have hpq : p ≠ q := fun h ↦ by
    have h2 : (0 : EuclideanSpace ℝ (Fin 2)) = vneg := by
      simpa [p, q] using congrArg parametrization.symm h
    have h0 : (0 : ℝ) = -Real.sinh 1 := by simpa [vneg] using congrArg (fun x ↦ x 0) h2
    linarith
  have hrp : r ≠ p := fun h ↦ by
    have h2 : vpos = 0 := by simpa [p, r] using congrArg parametrization.symm h
    have h0 : Real.sinh 1 = 0 := by simpa [vpos] using congrArg (fun x ↦ x 0) h2
    linarith
  have hqr : q ≠ r := fun h ↦ by
    have h2 : vneg = vpos := by simpa [q, r] using congrArg parametrization.symm h
    have h0 : -Real.sinh 1 = Real.sinh 1 := by simpa [vneg, vpos] using congrArg (fun x ↦ x 0) h2
    linarith
  have hsqrt : Real.sqrt (1 + Real.sinh 1 ^ 2) = Real.cosh 1 := by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos 1).le]
  have hd_pq : hyperboloidDist p q = 1 :=
    Real.cosh_injOn (hyperboloidDist_nonneg p q) zero_le_one <| by
      rw [cosh_hyperboloidDist]; simp [p, q, lorentzForm_apply, hnorm_neg, hsqrt]
  have hd_pr : hyperboloidDist p r = 1 :=
    Real.cosh_injOn (hyperboloidDist_nonneg p r) zero_le_one <| by
      rw [cosh_hyperboloidDist]; simp [p, r, lorentzForm_apply, hnorm_pos, hsqrt]
  have hd_qr : hyperboloidDist q r = 2 :=
    Real.cosh_injOn (hyperboloidDist_nonneg q r) (by norm_num) <| by
      rw [cosh_hyperboloidDist]
      simp only [q, r, coe_parametrization, lorentzForm_apply, hinner_qr, hnorm_neg, hnorm_pos,
        hsqrt]
      rw [show (2 : ℝ) = 2 * 1 by ring, Real.cosh_two_mul]; ring
  exact ⟨p, q, r, hpq, hqr, hrp, fun h ↦ by
    have h1 := (isNoncollinearTriple_iff.mp h).1; linarith⟩

end FirstLaw

end TauCeti.Hyperboloid
