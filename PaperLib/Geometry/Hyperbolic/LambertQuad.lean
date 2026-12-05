module

public import PaperLib.Geometry.Neutral.UpperHalfPlane
public import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle

import Mathlib.Analysis.Convex.Deriv

/-!
# Hyperbolic Lambert Quadrilaterals, Saccheri Quadrilaterals, and Equilateral Triangles

Quantitative hyperbolic geometry on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` and
`UpperHalfPlane`: elevated-perpendicular trichotomy and subcritical Lambert quadrilaterals,
dropped perpendicular convexity and fourth-angle decay, Saccheri quadrilaterals with genuine
Riemannian area, non-congruent equal-area families and one-parameter congruence rigidity, and
equilateral triangles with the strict median ratio.

## Main declarations

- `TauCeti.Hyperboloid.criticalPerpDist`, `TauCeti.Hyperboloid.baseAxisNormal`,
  `TauCeti.Hyperboloid.baseAxisPoint`, `TauCeti.Hyperboloid.perpAxisPoint`,
  `TauCeti.Hyperboloid.summitNormal`, `TauCeti.Hyperboloid.elevatedPerpNormal`,
  `TauCeti.Hyperboloid.subcriticalLambertVertex`,
  `TauCeti.Hyperboloid.elevatedPerp_inter_summit_nonempty_iff`,
  `TauCeti.Hyperboloid.disjoint_elevatedPerp_summit_of_criticalPerpDist_le`,
  `TauCeti.Hyperboloid.isLambertQuad_subcriticalLambert`,
  `TauCeti.Hyperboloid.lambertFourthAngle`,
  `TauCeti.Hyperboloid.strictAntiOn_lambertFourthAngle`,
  `TauCeti.Hyperboloid.tendsto_lambertFourthAngle_nhdsLT`,
  `TauCeti.Hyperboloid.tendsto_hyperboloidDist_subcriticalLambertVertex_nhdsLT`.
- `TauCeti.Hyperboloid.lambertDroppedHeight`, `TauCeti.Hyperboloid.summitAxisPoint`,
  `TauCeti.Hyperboloid.droppedPerpFoot`,
  `TauCeti.Hyperboloid.strictMonoOn_lambertDroppedHeight`,
  `TauCeti.Hyperboloid.strictConvexOn_lambertDroppedHeight`,
  `TauCeti.Hyperboloid.tendsto_lambertDroppedHeight_atTop`,
  `TauCeti.Hyperboloid.lambertDroppedAngle`,
  `TauCeti.Hyperboloid.strictAntiOn_lambertDroppedAngle`,
  `TauCeti.Hyperboloid.tendsto_lambertDroppedAngle_atTop`.
- `TauCeti.Hyperboloid.fermiHyperboloidPoint`, `TauCeti.Hyperboloid.saccheriVertexA`,
  `TauCeti.Hyperboloid.saccheriVertexB`, `TauCeti.Hyperboloid.saccheriVertexC`,
  `TauCeti.Hyperboloid.saccheriVertexD`, `TauCeti.Hyperboloid.isSaccheriQuad_saccheriVertices`,
  `TauCeti.Hyperboloid.saccheriSummitAngle`, `TauCeti.Hyperboloid.tan_saccheriSummitAngle`,
  `TauCeti.Hyperboloid.saccheriAreaOfSummitAngle`,
  `TauCeti.Hyperboloid.saccheriSummitAngleAreaOrderIso`,
  `TauCeti.Hyperboloid.volume_saccheri_triangles_add`,
  `TauCeti.Hyperboloid.exists_nonCongruent_saccheri_eq_summitAngle_and_area`,
  `TauCeti.Hyperboloid.saccheriSummitAngle_eq_iff_of_eq_base`,
  `TauCeti.Hyperboloid.saccheriSummitAngle_eq_iff_of_base_eq_two_mul`.
- `TauCeti.Hyperboloid.hyperbolicEquilateralSide`,
  `TauCeti.Hyperboloid.hyperbolicEquilateralAngle`,
  `TauCeti.Hyperboloid.equilateralAngleSideOrderIso`,
  `TauCeti.Hyperboloid.exists_equilateral_triple_on_hyperboloid`,
  `TauCeti.Hyperboloid.strictConcaveOn_tanh`,
  `TauCeti.Hyperboloid.hyperboloidDist_lt_one_third_median_of_right_pi_div_three`,
  `TauCeti.Hyperboloid.hyperboloidDist_lt_one_third_full_median_of_right_pi_div_three`.
-/

@[expose] public section

open BirkhoffGeometry Filter MeasureTheory Real Set
open scoped InnerProductSpace Real Topology UpperHalfPlane

namespace TauCeti.Hyperboloid
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

private lemma sinh_abs_eq (x : ℝ) : sinh |x| = |sinh x| := by
  rcases le_total 0 x with h | h <;>
    simp [abs_of_nonneg, abs_of_nonpos, sinh_nonneg_iff.mpr, sinh_nonpos_iff.mpr, h]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x :=
  tanh_eq_sinh_div_cosh x ▸ div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

private lemma arccos_mem_Ioo_pi_div_two {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    arccos c ∈ Ioo 0 (π / 2) :=
  ⟨arccos_pos.mpr h1, arccos_zero ▸ arccos_lt_arccos (by linarith) h0 h1.le⟩

private lemma rightAngle_of_cosh_mul_eq {p q r : H₂}
    (h : cosh (hyperboloidDist p q) * cosh (hyperboloidDist p r) = cosh (hyperboloidDist q r)) :
    hyperboloidAngle p q r = π / 2 := by
  rw [hyperboloidAngle_def, hyperboloidCosAngle_eq_cosh, sub_eq_zero.mpr h, zero_div, arccos_zero]

private lemma sameSide_geodesic {n : ℝ × E₂} {p q : H₂}
    (h : (0 < lorentzForm (p : ℝ × E₂) n ∧ 0 < lorentzForm (q : ℝ × E₂) n) ∨
      (lorentzForm (p : ℝ × E₂) n < 0 ∧ lorentzForm (q : ℝ × E₂) n < 0)) :
    SameSide hyperboloidPlaneLines hyperboloidDist (hyperboloidGeodesic n) p q :=
  ((isHalfPlanePairFor_hyperboloidGeodesic n).sameSide_iff isDistanceFunction_hyperboloidDist).mpr h

private lemma lineThrough_eq_geodesic {n : ℝ × E₂} (hn : IsSpacelikeUnit n)
    {p q : H₂} (hpq : p ≠ q) (hp : p ∈ hyperboloidGeodesic n) (hq : q ∈ hyperboloidGeodesic n) :
    lineThrough hyperboloidPlaneLines p q = hyperboloidGeodesic n :=
  (eq_lineThrough_of_mem isIncidenceGeometry_hyperboloidPlaneLines hpq
    (mem_hyperboloidPlaneLines_iff.mpr ⟨n, hn, rfl⟩) hp hq).symm

/-! ### Critical elevated-perpendicular distance and subcritical Lambert quadrilaterals -/
section ElevatedPerpendicular
/-- Critical elevated-perpendicular distance `x*(a) = arsinh (1 / sinh a)` for separation `a`. -/
noncomputable def criticalPerpDist (a : ℝ) : ℝ := arsinh (1 / sinh a)

lemma criticalPerpDist_def (a : ℝ) : criticalPerpDist a = arsinh (1 / sinh a) := rfl

@[simp, grind =] theorem sinh_criticalPerpDist (a : ℝ) :
    sinh (criticalPerpDist a) = (sinh a)⁻¹ := by rw [criticalPerpDist_def, sinh_arsinh, one_div]

/-- For `a > 0`, `criticalPerpDist a > 0`. -/
theorem criticalPerpDist_pos {a : ℝ} (ha : 0 < a) : 0 < criticalPerpDist a :=
  arsinh_zero ▸ arsinh_lt_arsinh.mpr (one_div_pos.mpr (sinh_pos_iff.mpr ha))

/-- For `a > 0`, `sinh a * sinh |x| < 1 ↔ |x| < criticalPerpDist a`. -/
theorem sinh_mul_sinh_lt_one_iff {a x : ℝ} (ha : 0 < a) :
    sinh a * sinh |x| < 1 ↔ |x| < criticalPerpDist a := by
  rw [← sinh_lt_sinh (x := |x|), sinh_criticalPerpDist, ← one_div,
    lt_div_iff₀' (sinh_pos_iff.mpr ha)]

/-- Unit spacelike normal `(0, (0, 1))` to the canonical base geodesic on $\mathcal{H}^2$. -/
noncomputable def baseAxisNormal : ℝ × E₂ := (0, WithLp.toLp 2 ![0, 1])

lemma baseAxisNormal_def : baseAxisNormal = (0, WithLp.toLp 2 ![0, 1]) := rfl

/-- The canonical base-axis normal `(0, (0, 1))` is a unit spacelike vector. -/
theorem isSpacelikeUnit_baseAxisNormal : IsSpacelikeUnit baseAxisNormal := by
  rw [isSpacelikeUnit_iff, lorentzForm_plane, baseAxisNormal_def]; simp

/-- Unit-speed point `E(x) = (cosh x, (sinh x, 0))` along the canonical base geodesic. -/
noncomputable def baseAxisPoint (x : ℝ) : H₂ :=
  ⟨(cosh x, WithLp.toLp 2 ![sinh x, 0]), pair_mem_hyperboloid_plane (cosh_pos x) (by simp)⟩

@[simp, grind =] lemma baseAxisPoint_def (x : ℝ) :
    (baseAxisPoint x : ℝ × E₂) = (cosh x, WithLp.toLp 2 ![sinh x, 0]) := rfl

/-- Every `baseAxisPoint x` lies on the base geodesic `hyperboloidGeodesic baseAxisNormal`. -/
theorem baseAxisPoint_mem_baseAxis (x : ℝ) : baseAxisPoint x ∈ hyperboloidGeodesic baseAxisNormal :=
  by rw [mem_hyperboloidGeodesic, lorentzForm_plane, baseAxisNormal_def]; simp

/-- Hyperbolic distance along the canonical base geodesic equals `|x - y|`. -/
theorem hyperboloidDist_baseAxisPoint (x y : ℝ) :
    hyperboloidDist (baseAxisPoint x) (baseAxisPoint y) = |x - y| :=
  cosh_injOn (hyperboloidDist_nonneg _ _) (abs_nonneg _) <| by
    rw [cosh_hyperboloidDist, lorentzForm_plane, cosh_abs, cosh_sub]; simp

/-- Unit-speed point `B(a) = (cosh a, (0, sinh a))` along the common perpendicular at `x = 0`. -/
noncomputable def perpAxisPoint (a : ℝ) : H₂ :=
  ⟨(cosh a, WithLp.toLp 2 ![0, sinh a]), pair_mem_hyperboloid_plane (cosh_pos a) (by simp)⟩

@[simp, grind =] lemma perpAxisPoint_def (a : ℝ) :
    (perpAxisPoint a : ℝ × E₂) = (cosh a, WithLp.toLp 2 ![0, sinh a]) := rfl

/-- Hyperbolic distance from the origin `baseAxisPoint 0` to `perpAxisPoint a` equals `|a|`. -/
theorem hyperboloidDist_baseOrigin_perpAxisPoint (a : ℝ) :
    hyperboloidDist (baseAxisPoint 0) (perpAxisPoint a) = |a| :=
  cosh_injOn (hyperboloidDist_nonneg _ _) (abs_nonneg _) <| by
    rw [cosh_hyperboloidDist, lorentzForm_plane, cosh_abs]; simp

/-- Unit spacelike normal `(sinh a, (0, cosh a))` to the summit geodesic through `B(a)`. -/
noncomputable def summitNormal (a : ℝ) : ℝ × E₂ := (sinh a, WithLp.toLp 2 ![0, cosh a])

lemma summitNormal_def (a : ℝ) : summitNormal a = (sinh a, WithLp.toLp 2 ![0, cosh a]) := rfl

/-- The summit geodesic normal `summitNormal a` is a unit spacelike vector. -/
theorem isSpacelikeUnit_summitNormal (a : ℝ) : IsSpacelikeUnit (summitNormal a) := by
  rw [isSpacelikeUnit_iff, lorentzForm_plane, summitNormal_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination cosh_sq_sub_sinh_sq a

/-- `perpAxisPoint a` lies on the summit geodesic `hyperboloidGeodesic (summitNormal a)`. -/
theorem perpAxisPoint_mem_summit (a : ℝ) : perpAxisPoint a ∈ hyperboloidGeodesic (summitNormal a) :=
  by rw [mem_hyperboloidGeodesic, lorentzForm_plane, summitNormal_def]; simp [mul_comm]

/-- Unit spacelike normal `(sinh x, (cosh x, 0))` to the elevated perpendicular at `E(x)`. -/
noncomputable def elevatedPerpNormal (x : ℝ) : ℝ × E₂ := (sinh x, WithLp.toLp 2 ![cosh x, 0])

lemma elevatedPerpNormal_def (x : ℝ) :
    elevatedPerpNormal x = (sinh x, WithLp.toLp 2 ![cosh x, 0]) := rfl

/-- The elevated-perpendicular normal `elevatedPerpNormal x` is a unit spacelike vector. -/
theorem isSpacelikeUnit_elevatedPerpNormal (x : ℝ) : IsSpacelikeUnit (elevatedPerpNormal x) := by
  rw [isSpacelikeUnit_iff, lorentzForm_plane, elevatedPerpNormal_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination cosh_sq_sub_sinh_sq x

/-- `baseAxisPoint x` lies on the elevated perpendicular at `x`. -/
theorem baseAxisPoint_mem_elevatedPerp (x : ℝ) :
    baseAxisPoint x ∈ hyperboloidGeodesic (elevatedPerpNormal x) := by
  rw [mem_hyperboloidGeodesic, lorentzForm_plane, elevatedPerpNormal_def]; simp [mul_comm]

/-- Unique intersection vertex `H(a, x)` of the elevated perpendicular at `E(x)` and summit line. -/
noncomputable def subcriticalLambertVertex (a x : ℝ) : H₂ :=
  let D := sqrt (1 - (sinh a * sinh x) ^ 2)
  let u := cosh a * sinh x / D; let v := sinh a * cosh x / D
  ⟨(sqrt (1 + u ^ 2 + v ^ 2), WithLp.toLp 2 ![u, v]),
    pair_mem_hyperboloid_plane (sqrt_pos.mpr (by positivity))
      (by rw [sq_sqrt (by positivity)]; ring)⟩

lemma subcriticalLambertVertex_def (a x : ℝ) : (subcriticalLambertVertex a x : ℝ × E₂) =
    let D := sqrt (1 - (sinh a * sinh x) ^ 2); let u := cosh a * sinh x / D
    let v := sinh a * cosh x / D; (sqrt (1 + u ^ 2 + v ^ 2), WithLp.toLp 2 ![u, v]) := rfl

@[simp, grind =] theorem subcriticalLambertVertex_snd_zero (a x : ℝ) :
    (subcriticalLambertVertex a x : ℝ × E₂).2 0 =
      cosh a * sinh x / sqrt (1 - (sinh a * sinh x) ^ 2) := rfl

@[simp, grind =] theorem subcriticalLambertVertex_snd_one (a x : ℝ) :
    (subcriticalLambertVertex a x : ℝ × E₂).2 1 =
      sinh a * cosh x / sqrt (1 - (sinh a * sinh x) ^ 2) := rfl

private lemma one_sub_sinh_mul_sinh_sq_pos {a x : ℝ} (ha : 0 < a)
    (hx : |x| < criticalPerpDist a) : 0 < 1 - (sinh a * sinh x) ^ 2 := by
  have habs : |sinh a * sinh x| < 1 := by
    rw [abs_mul, abs_of_pos (sinh_pos_iff.mpr ha), ← sinh_abs_eq]
    exact (sinh_mul_sinh_lt_one_iff ha).mpr hx
  nlinarith [sq_abs (sinh a * sinh x), abs_nonneg (sinh a * sinh x)]

/-- Time coordinate of `subcriticalLambertVertex a x` in the subcritical regime. -/
theorem subcriticalLambertVertex_fst {a x : ℝ} (hD : 0 < 1 - (sinh a * sinh x) ^ 2) :
    (subcriticalLambertVertex a x : ℝ × E₂).1 =
      cosh a * cosh x / sqrt (1 - (sinh a * sinh x) ^ 2) := by
  set D := sqrt (1 - (sinh a * sinh x) ^ 2); have hD_pos : 0 < D := sqrt_pos.mpr hD
  change sqrt (1 + (cosh a * sinh x / D) ^ 2 + (sinh a * cosh x / D) ^ 2) = cosh a * cosh x / D
  rw [← sqrt_sq (div_nonneg (mul_nonneg (cosh_pos a).le (cosh_pos x).le) hD_pos.le)]
  congr 1; field_simp [hD_pos.ne']
  rw [show D ^ 2 = 1 - (sinh a * sinh x) ^ 2 from sq_sqrt hD.le, cosh_sq' a, cosh_sq' x]; ring

/-- `subcriticalLambertVertex a x` lies on the elevated perpendicular at `x`. -/
theorem subcriticalLambertVertex_mem_elevatedPerp {a x : ℝ} (hD : 0 < 1 - (sinh a * sinh x) ^ 2) :
    subcriticalLambertVertex a x ∈ hyperboloidGeodesic (elevatedPerpNormal x) := by
  rw [mem_hyperboloidGeodesic, lorentzForm_plane, elevatedPerpNormal_def,
    subcriticalLambertVertex_fst hD]; simp; ring

/-- `subcriticalLambertVertex a x` lies on the summit geodesic at height `a`. -/
theorem subcriticalLambertVertex_mem_summit {a x : ℝ} (hD : 0 < 1 - (sinh a * sinh x) ^ 2) :
    subcriticalLambertVertex a x ∈ hyperboloidGeodesic (summitNormal a) := by
  rw [mem_hyperboloidGeodesic, lorentzForm_plane, summitNormal_def,
    subcriticalLambertVertex_fst hD]; simp; ring

/-- Uniqueness of the elevated-perpendicular/summit intersection point on $\mathcal{H}^2$. -/
theorem eq_subcriticalLambertVertex_of_mem_inter {a x : ℝ} {p : H₂}
    (hpE : p ∈ hyperboloidGeodesic (elevatedPerpNormal x))
    (hpS : p ∈ hyperboloidGeodesic (summitNormal a)) :
    0 < 1 - (sinh a * sinh x) ^ 2 ∧ p = subcriticalLambertVertex a x := by
  rw [mem_hyperboloidGeodesic, lorentzForm_plane, elevatedPerpNormal_def] at hpE
  rw [mem_hyperboloidGeodesic, lorentzForm_plane, summitNormal_def] at hpS
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpE hpS
  have hca := (cosh_pos a).ne'; have hcx := (cosh_pos x).ne'
  have hu : (p : ℝ × E₂).2 0 = (p : ℝ × E₂).1 * sinh x / cosh x := by field_simp [hcx]; linarith
  have hv : (p : ℝ × E₂).2 1 = (p : ℝ × E₂).1 * sinh a / cosh a := by field_simp [hca]; linarith
  have hnorm := lorentzForm_self_eq_neg_one p; rw [lorentzForm_plane, hu, hv] at hnorm
  field_simp [hca, hcx] at hnorm
  have hkey : (p : ℝ × E₂).1 ^ 2 * (1 - (sinh a * sinh x) ^ 2) = (cosh a * cosh x) ^ 2 := by
    rw [mul_pow, mul_pow]; rw [cosh_sq' a, cosh_sq' x] at hnorm ⊢; linear_combination -hnorm
  have hD : 0 < 1 - (sinh a * sinh x) ^ 2 := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p : ℝ × E₂).1) h,
      sq_pos_of_pos (mul_pos (cosh_pos a) (cosh_pos x))]
  have ht : (p : ℝ × E₂).1 = cosh a * cosh x / sqrt (1 - (sinh a * sinh x) ^ 2) :=
    (sq_eq_sq₀ (time_pos p).le (div_nonneg (by positivity) (sqrt_pos.mpr hD).le)).mp <| by
      rw [div_pow, sq_sqrt hD.le, eq_div_iff hD.ne']; exact hkey
  refine ⟨hD, Subtype.ext (Prod.ext (ht.trans (subcriticalLambertVertex_fst hD).symm) ?_)⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, hu, ht, subcriticalLambertVertex_snd_zero]; field_simp [hcx]
  · rw [Fin.mk_one, hv, ht, subcriticalLambertVertex_snd_one]; field_simp [hca]

/-- **Exact Elevated-Perpendicular Intersection Trichotomy** on $\mathcal{H}^2$. -/
theorem elevatedPerp_inter_summit_nonempty_iff {a x : ℝ} (ha : 0 < a) :
    (hyperboloidGeodesic (elevatedPerpNormal x) ∩ hyperboloidGeodesic (summitNormal a)).Nonempty ↔
      |x| < criticalPerpDist a :=
  ⟨fun ⟨_, hpE, hpS⟩ ↦ (sinh_mul_sinh_lt_one_iff ha).mp <| by
      have hD := (eq_subcriticalLambertVertex_of_mem_inter hpE hpS).1
      have hsq : (sinh a * sinh |x|) ^ 2 < 1 := by
        rw [sinh_abs_eq, mul_pow, sq_abs]; linarith [mul_pow (sinh a) (sinh x) 2]
      nlinarith [mul_nonneg (sinh_pos_iff.mpr ha).le (sinh_nonneg_iff.mpr (abs_nonneg x))],
   fun hx ↦ have hD := one_sub_sinh_mul_sinh_sq_pos ha hx
     ⟨_, subcriticalLambertVertex_mem_elevatedPerp hD, subcriticalLambertVertex_mem_summit hD⟩⟩

/-- For `criticalPerpDist a ≤ |x|`, the elevated perpendicular and summit geodesic are disjoint. -/
theorem disjoint_elevatedPerp_summit_of_criticalPerpDist_le {a x : ℝ} (ha : 0 < a)
    (hx : criticalPerpDist a ≤ |x|) :
    Disjoint (hyperboloidGeodesic (elevatedPerpNormal x)) (hyperboloidGeodesic (summitNormal a)) :=
  Set.disjoint_iff_inter_eq_empty.mpr <| Set.not_nonempty_iff_eq_empty.mp fun hne ↦
    hx.not_gt ((elevatedPerp_inter_summit_nonempty_iff ha).mp hne)

/-- Hyperbolic cosine of the elevated-perpendicular leg `d(E(x), H(a, x))`. -/
theorem cosh_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex {a x : ℝ}
    (hD : 0 < 1 - (sinh a * sinh x) ^ 2) :
    cosh (hyperboloidDist (baseAxisPoint x) (subcriticalLambertVertex a x)) =
      cosh a / sqrt (1 - (sinh a * sinh x) ^ 2) := by
  rw [cosh_hyperboloidDist, lorentzForm_plane, subcriticalLambertVertex_fst hD]
  simp only [baseAxisPoint_def, subcriticalLambertVertex_snd_zero, subcriticalLambertVertex_snd_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(sqrt_pos.mpr hD).ne']; rw [cosh_sq' x]; ring

/-- Hyperbolic cosine of the summit side `d(B(a), H(a, x))`. -/
theorem cosh_hyperboloidDist_perpAxisPoint_subcriticalLambertVertex {a x : ℝ}
    (hD : 0 < 1 - (sinh a * sinh x) ^ 2) :
    cosh (hyperboloidDist (perpAxisPoint a) (subcriticalLambertVertex a x)) =
      cosh x / sqrt (1 - (sinh a * sinh x) ^ 2) := by
  rw [cosh_hyperboloidDist, lorentzForm_plane, subcriticalLambertVertex_fst hD]
  simp only [perpAxisPoint_def, subcriticalLambertVertex_snd_zero, subcriticalLambertVertex_snd_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(sqrt_pos.mpr hD).ne']; rw [cosh_sq' a]; ring

private lemma lt_of_cosh_eq_div_sqrt {u d a x : ℝ} (hu : 0 < u) (hd : 0 ≤ d) (ha : 0 < a)
    (hx0 : 0 < x) (hD : 0 < 1 - (sinh a * sinh x) ^ 2)
    (h : cosh d = cosh u / sqrt (1 - (sinh a * sinh x) ^ 2)) : u < d := by
  have hlt1 : sqrt (1 - (sinh a * sinh x) ^ 2) < 1 :=
    (sqrt_lt' one_pos).mpr <| by nlinarith [mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hx0)]
  rw [← abs_of_nonneg hu.le, ← abs_of_nonneg hd, ← cosh_lt_cosh, h, lt_div_iff₀ (sqrt_pos.mpr hD)]
  nlinarith [cosh_pos u]

/-- **Side dominance (height)**: `a < d(E(x), H(a, x))` for `0 < a`, `0 < x < x*(a)`. -/
theorem lt_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex {a x : ℝ} (ha : 0 < a)
    (hx0 : 0 < x) (hx : x < criticalPerpDist a) :
    a < hyperboloidDist (baseAxisPoint x) (subcriticalLambertVertex a x) :=
  have hD := one_sub_sinh_mul_sinh_sq_pos ha (by rwa [abs_of_pos hx0])
  lt_of_cosh_eq_div_sqrt ha (hyperboloidDist_nonneg _ _) ha hx0 hD
    (cosh_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex hD)

/-- **Side dominance (summit)**: `x < d(B(a), H(a, x))` for `0 < a`, `0 < x < x*(a)`. -/
theorem lt_hyperboloidDist_perpAxisPoint_subcriticalLambertVertex {a x : ℝ} (ha : 0 < a)
    (hx0 : 0 < x) (hx : x < criticalPerpDist a) :
    x < hyperboloidDist (perpAxisPoint a) (subcriticalLambertVertex a x) :=
  have hD := one_sub_sinh_mul_sinh_sq_pos ha (by rwa [abs_of_pos hx0])
  lt_of_cosh_eq_div_sqrt hx0 (hyperboloidDist_nonneg _ _) ha hx0 hD
    (cosh_hyperboloidDist_perpAxisPoint_subcriticalLambertVertex hD)

/-- `(E(x), A, B(a), H(a, x))` satisfies `BirkhoffGeometry.IsLambertQuad` on $\mathcal{H}^2$. -/
theorem isLambertQuad_subcriticalLambert {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx : x < criticalPerpDist a) :
    IsLambertQuad hyperboloidPlaneLines hyperboloidDist hyperboloidPlaneAngle
      (baseAxisPoint x) (baseAxisPoint 0) (perpAxisPoint a) (subcriticalLambertVertex a x) := by
  have hD := one_sub_sinh_mul_sinh_sq_pos ha (by rwa [abs_of_pos hx0])
  have hne_EA : baseAxisPoint x ≠ baseAxisPoint 0 := fun h ↦
    (sinh_pos_iff.mpr hx0).ne' (by simpa using congrArg (fun p : H₂ ↦ (p : ℝ × E₂).2 0) h)
  have hne_AB : baseAxisPoint 0 ≠ perpAxisPoint a := fun h ↦
    (sinh_pos_iff.mpr ha).ne' (by simpa using congrArg (fun p : H₂ ↦ (p : ℝ × E₂).2 1) h.symm)
  have hL_EA := lineThrough_eq_geodesic isSpacelikeUnit_baseAxisNormal hne_EA
    (baseAxisPoint_mem_baseAxis x) (baseAxisPoint_mem_baseAxis 0)
  have hL_AB := lineThrough_eq_geodesic (isSpacelikeUnit_elevatedPerpNormal 0) hne_AB
    (baseAxisPoint_mem_elevatedPerp 0)
    (by rw [mem_hyperboloidGeodesic, lorentzForm_plane, elevatedPerpNormal_def]; simp)
  refine isLambertQuad_iff.mpr ⟨hne_EA, hne_AB,
    hL_EA ▸ sameSide_geodesic (Or.inl ⟨by
      rw [lorentzForm_plane, baseAxisNormal_def]; simpa using
        div_pos (mul_pos (sinh_pos_iff.mpr ha) (cosh_pos x)) (sqrt_pos.mpr hD),
      by rw [lorentzForm_plane, baseAxisNormal_def]; simpa using sinh_pos_iff.mpr ha⟩),
    hL_AB ▸ sameSide_geodesic (Or.inl ⟨by
      rw [lorentzForm_plane, elevatedPerpNormal_def]; simpa using
        div_pos (mul_pos (cosh_pos a) (sinh_pos_iff.mpr hx0)) (sqrt_pos.mpr hD),
      by rw [lorentzForm_plane, elevatedPerpNormal_def]; simpa using sinh_pos_iff.mpr hx0⟩),
    rightAngle_of_cosh_mul_eq (by
      rw [cosh_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex hD,
        hyperboloidDist_baseAxisPoint, sub_zero, cosh_abs, cosh_hyperboloidDist, lorentzForm_plane,
        subcriticalLambertVertex_fst hD]; simp; ring),
    rightAngle_of_cosh_mul_eq (by
      rw [hyperboloidDist_baseAxisPoint, zero_sub, abs_neg, cosh_abs,
        hyperboloidDist_baseOrigin_perpAxisPoint, cosh_abs, cosh_hyperboloidDist,
        lorentzForm_plane]; simp),
    rightAngle_of_cosh_mul_eq (by
      rw [hyperboloidDist_comm (perpAxisPoint a), hyperboloidDist_baseOrigin_perpAxisPoint,
        cosh_abs, cosh_hyperboloidDist_perpAxisPoint_subcriticalLambertVertex hD,
        cosh_hyperboloidDist, lorentzForm_plane, subcriticalLambertVertex_fst hD]; simp; ring)⟩

/-- Fourth acute angle `φ(a, x) = arccos (sinh a * sinh x)` of the subcritical Lambert quad. -/
noncomputable def lambertFourthAngle (a x : ℝ) : ℝ := arccos (sinh a * sinh x)

lemma lambertFourthAngle_def (a x : ℝ) : lambertFourthAngle a x = arccos (sinh a * sinh x) := rfl

/-- Exact cosine of the fourth angle: `cos ∠_H(B(a), E(x)) = sinh a * sinh x`. -/
theorem cos_hyperboloidAngle_subcriticalLambertVertex {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx : x < criticalPerpDist a) :
    cos (hyperboloidAngle (subcriticalLambertVertex a x) (perpAxisPoint a) (baseAxisPoint x)) =
      sinh a * sinh x := by
  have hD := one_sub_sinh_mul_sinh_sq_pos ha (by rwa [abs_of_pos hx0])
  set D := sqrt (1 - (sinh a * sinh x) ^ 2); have hD_pos : 0 < D := sqrt_pos.mpr hD
  have hD2 : D ^ 2 = 1 - (sinh a * sinh x) ^ 2 := sq_sqrt hD.le
  have hcb : cosh (hyperboloidDist (subcriticalLambertVertex a x) (perpAxisPoint a)) = cosh x / D :=
    hyperboloidDist_comm (subcriticalLambertVertex a x) _ ▸
      cosh_hyperboloidDist_perpAxisPoint_subcriticalLambertVertex hD
  have hce : cosh (hyperboloidDist (subcriticalLambertVertex a x) (baseAxisPoint x)) = cosh a / D :=
    hyperboloidDist_comm (subcriticalLambertVertex a x) _ ▸
      cosh_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex hD
  have hsh {p q : H₂} {u : ℝ} (v : ℝ) (hv : 0 ≤ v) (hc : cosh (hyperboloidDist p q) = u / D)
      (hid : u ^ 2 - D ^ 2 = v ^ 2) : sinh (hyperboloidDist p q) = v / D :=
    (sq_eq_sq₀ (sinh_nonneg_iff.mpr (hyperboloidDist_nonneg _ _)) (div_nonneg hv hD_pos.le)).mp <|
      by rw [sinh_sq, hc, div_pow, div_pow]; field_simp [hD_pos.ne']; linarith
  have hsb := hsh (cosh a * sinh x) (mul_nonneg (cosh_pos a).le (sinh_pos_iff.mpr hx0).le) hcb
    (by rw [hD2, mul_pow, mul_pow, cosh_sq' a, cosh_sq' x]; ring)
  have hse := hsh (sinh a * cosh x) (mul_nonneg (sinh_pos_iff.mpr ha).le (cosh_pos x).le) hce
    (by rw [hD2, mul_pow, mul_pow, cosh_sq' a, cosh_sq' x]; ring)
  rw [cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh, hcb, hce, hsb, hse,
    show cosh (hyperboloidDist (perpAxisPoint a) (baseAxisPoint x)) = cosh a * cosh x by
      rw [cosh_hyperboloidDist, lorentzForm_plane]; simp]
  field_simp [hD_pos.ne', (cosh_pos a).ne', (cosh_pos x).ne', (sinh_pos_iff.mpr ha).ne',
    (sinh_pos_iff.mpr hx0).ne']; rw [hD2]; ring

/-- The fourth angle at `subcriticalLambertVertex a x` equals `lambertFourthAngle a x`. -/
theorem hyperboloidAngle_subcriticalLambertVertex_eq {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx : x < criticalPerpDist a) :
    hyperboloidAngle (subcriticalLambertVertex a x) (perpAxisPoint a) (baseAxisPoint x) =
      lambertFourthAngle a x := by
  rw [lambertFourthAngle_def, ← cos_hyperboloidAngle_subcriticalLambertVertex ha hx0 hx,
    arccos_cos (hyperboloidAngle_nonneg _ _ _) (hyperboloidAngle_le_pi _ _ _)]

/-- At every finite subcritical intersection, `lambertFourthAngle a x ∈ (0, π / 2)`. -/
theorem lambertFourthAngle_mem_Ioo {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx : x < criticalPerpDist a) : lambertFourthAngle a x ∈ Ioo 0 (π / 2) :=
  arccos_mem_Ioo_pi_div_two (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hx0)) <| by
    have h := (sinh_mul_sinh_lt_one_iff ha).mpr (by rwa [abs_of_pos hx0])
    rwa [abs_of_pos hx0] at h

/-- `x ↦ lambertFourthAngle a x` is strictly decreasing on `(0, criticalPerpDist a)`. -/
theorem strictAntiOn_lambertFourthAngle {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (lambertFourthAngle a) (Ioo 0 (criticalPerpDist a)) := fun x hx y hy hxy ↦ by
  have hsa : 0 < sinh a := sinh_pos_iff.mpr ha
  have hy1 := (sinh_mul_sinh_lt_one_iff ha).mpr (by rw [abs_of_pos hy.1]; exact hy.2)
  rw [abs_of_pos hy.1] at hy1
  exact arccos_lt_arccos (by linarith [mul_nonneg hsa.le (sinh_nonneg_iff.mpr hx.1.le)])
    (mul_lt_mul_of_pos_left (sinh_strictMono hxy) hsa) hy1.le

/-- As `x → (criticalPerpDist a)⁻`, `lambertFourthAngle a x → 0`. -/
theorem tendsto_lambertFourthAngle_nhdsLT {a : ℝ} (ha : 0 < a) :
    Tendsto (lambertFourthAngle a) (𝓝[<] (criticalPerpDist a)) (𝓝 0) := by
  have hcont : Continuous (lambertFourthAngle a) :=
    continuous_arccos.comp (continuous_const.mul continuous_sinh)
  have hval : lambertFourthAngle a (criticalPerpDist a) = 0 := by
    rw [lambertFourthAngle_def, sinh_criticalPerpDist,
      mul_inv_cancel₀ (sinh_pos_iff.mpr ha).ne', arccos_one]
  simpa only [hval] using (hcont.tendsto (criticalPerpDist a)).mono_left nhdsWithin_le_nhds

/-- As `x → (criticalPerpDist a)⁻`, the geometric fourth angle tends to `0`. -/
theorem tendsto_hyperboloidAngle_subcriticalLambertVertex_nhdsLT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ hyperboloidAngle (subcriticalLambertVertex a x) (perpAxisPoint a)
      (baseAxisPoint x)) (𝓝[<] (criticalPerpDist a)) (𝓝 0) :=
  (tendsto_lambertFourthAngle_nhdsLT ha).congr' <| by
    filter_upwards [Ioo_mem_nhdsLT (criticalPerpDist_pos ha)] with x hx
    exact (hyperboloidAngle_subcriticalLambertVertex_eq ha hx.1 hx.2).symm

/-- As `x → (criticalPerpDist a)⁻`, the elevated perpendicular length diverges to `+∞`. -/
theorem tendsto_hyperboloidDist_subcriticalLambertVertex_nhdsLT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ hyperboloidDist (baseAxisPoint x) (subcriticalLambertVertex a x))
      (𝓝[<] (criticalPerpDist a)) atTop := by
  have hsqrt : Tendsto (fun x ↦ sqrt (1 - (sinh a * sinh x) ^ 2))
      (𝓝[<] (criticalPerpDist a)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [sinh_criticalPerpDist, mul_inv_cancel₀ (sinh_pos_iff.mpr ha).ne'] using
        ((by fun_prop : Continuous fun x ↦ sqrt (1 - (sinh a * sinh x) ^ 2)).tendsto
          (criticalPerpDist a)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT (criticalPerpDist_pos ha)] with x hx
          exact sqrt_pos.mpr
            (one_sub_sinh_mul_sinh_sq_pos ha (by rw [abs_of_pos hx.1]; exact hx.2)))
  have hdiv : Tendsto (fun x ↦ cosh a / sqrt (1 - (sinh a * sinh x) ^ 2))
      (𝓝[<] (criticalPerpDist a)) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      Filter.Tendsto.const_mul_atTop (cosh_pos a) (tendsto_inv_nhdsGT_zero.comp hsqrt)
  refine ((tendsto_atTop_atTop.mpr fun b ↦ ⟨cosh (max b 0), fun y hy ↦ (le_max_left b 0).trans <|
    arcosh_cosh (le_max_right b 0) ▸ (arcosh_le_arcosh (cosh_pos _)
      (lt_of_lt_of_le (cosh_pos _) hy)).mpr hy⟩).comp hdiv).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (criticalPerpDist_pos ha)] with x hx
  have hD := one_sub_sinh_mul_sinh_sq_pos ha (by rw [abs_of_pos hx.1]; exact hx.2)
  change arcosh (cosh a / sqrt (1 - (sinh a * sinh x) ^ 2)) = _
  rw [← cosh_hyperboloidDist_baseAxisPoint_subcriticalLambertVertex hD,
    arcosh_cosh (hyperboloidDist_nonneg _ _)]
end ElevatedPerpendicular

/-! ### Dropped perpendicular profile, strict convexity, and fourth-angle decay -/
section DroppedPerpendicular
/-- Dropped perpendicular height `h(a, x) = arsinh (sinh a * cosh x)`. -/
noncomputable def lambertDroppedHeight (a x : ℝ) : ℝ := arsinh (sinh a * cosh x)

lemma lambertDroppedHeight_def (a x : ℝ) :
    lambertDroppedHeight a x = arsinh (sinh a * cosh x) := rfl

@[simp, grind =] theorem lambertDroppedHeight_zero (a : ℝ) : lambertDroppedHeight a 0 = a := by
  rw [lambertDroppedHeight_def, cosh_zero, mul_one, arsinh_sinh]

/-- For `a > 0`, the dropped perpendicular height `lambertDroppedHeight a x` is positive. -/
theorem lambertDroppedHeight_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < lambertDroppedHeight a x :=
  arsinh_zero ▸ arsinh_lt_arsinh.mpr (mul_pos (sinh_pos_iff.mpr ha) (cosh_pos x))

/-- Unit-speed point `S(a, s) = (cosh a * cosh s, (sinh s, sinh a * cosh s))` on summit line. -/
noncomputable def summitAxisPoint (a s : ℝ) : H₂ :=
  ⟨(cosh a * cosh s, WithLp.toLp 2 ![sinh s, sinh a * cosh s]),
    pair_mem_hyperboloid_plane (mul_pos (cosh_pos a) (cosh_pos s))
      (by rw [mul_pow, mul_pow, cosh_sq' a, cosh_sq' s]; ring)⟩

@[simp, grind =] lemma summitAxisPoint_def (a s : ℝ) :
    (summitAxisPoint a s : ℝ × E₂) =
      (cosh a * cosh s, WithLp.toLp 2 ![sinh s, sinh a * cosh s]) := rfl

/-- Distance along the summit geodesic from `perpAxisPoint a` to `summitAxisPoint a s`. -/
theorem hyperboloidDist_perpAxisPoint_summitAxisPoint (a s : ℝ) :
    hyperboloidDist (perpAxisPoint a) (summitAxisPoint a s) = |s| :=
  cosh_injOn (hyperboloidDist_nonneg _ _) (abs_nonneg _) <| by
    rw [cosh_hyperboloidDist, lorentzForm_plane, cosh_abs]
    simp only [perpAxisPoint_def, summitAxisPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination cosh s * cosh_sq_sub_sinh_sq a

/-- Foot of the perpendicular dropped from `summitAxisPoint a s` onto the base axis. -/
noncomputable def droppedPerpFoot (a s : ℝ) : H₂ := baseAxisPoint (artanh (tanh s / cosh a))

lemma droppedPerpFoot_def (a s : ℝ) :
    droppedPerpFoot a s = baseAxisPoint (artanh (tanh s / cosh a)) := rfl

private lemma tanh_div_cosh_mem_Ioo (a s : ℝ) : tanh s / cosh a ∈ Ioo (-1) 1 :=
  ⟨(lt_div_iff₀ (cosh_pos a)).mpr (by linarith [neg_one_lt_tanh s, one_le_cosh a]),
   (div_lt_iff₀ (cosh_pos a)).mpr (by linarith [tanh_lt_one s, one_le_cosh a])⟩

private lemma sqrt_one_sub_tanh_div_cosh_sq (a s : ℝ) :
    sqrt (1 - (tanh s / cosh a) ^ 2) = sqrt (1 + (sinh a * cosh s) ^ 2) / (cosh a * cosh s) := by
  have h1 : 1 - (tanh s / cosh a) ^ 2 = (1 + (sinh a * cosh s) ^ 2) / (cosh a * cosh s) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos a).ne', (cosh_pos s).ne']
    rw [cosh_sq' a, cosh_sq' s]; ring
  rw [h1, sqrt_div (by positivity), sqrt_sq (mul_pos (cosh_pos a) (cosh_pos s)).le]

/-- `d(droppedPerpFoot a s, summitAxisPoint a s) = lambertDroppedHeight a s` for `0 ≤ a`. -/
theorem hyperboloidDist_droppedPerpFoot_summitAxisPoint {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    hyperboloidDist (droppedPerpFoot a s) (summitAxisPoint a s) = lambertDroppedHeight a s := by
  apply cosh_injOn (hyperboloidDist_nonneg _ _) (by
    rw [mem_Ici, lambertDroppedHeight_def, ← arsinh_zero, arsinh_le_arsinh]
    exact mul_nonneg (sinh_nonneg_iff.mpr ha) (cosh_pos s).le)
  rw [cosh_hyperboloidDist, lorentzForm_plane, droppedPerpFoot_def]
  simp only [baseAxisPoint_def, summitAxisPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [cosh_artanh (tanh_div_cosh_mem_Ioo a s), sinh_artanh (tanh_div_cosh_mem_Ioo a s),
    sqrt_one_sub_tanh_div_cosh_sq, tanh_eq_sinh_div_cosh, lambertDroppedHeight_def, cosh_arsinh]
  set D := sqrt (1 + (sinh a * cosh s) ^ 2); have hD : 0 < D := sqrt_pos.mpr (by positivity)
  field_simp [hD.ne', (cosh_pos a).ne', (cosh_pos s).ne']
  rw [show D ^ 2 = 1 + (sinh a * cosh s) ^ 2 from sq_sqrt (by positivity), mul_pow, cosh_sq' a,
    cosh_sq' s]; ring

/-- For `a > 0`, `lambertDroppedHeight a` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_lambertDroppedHeight {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (lambertDroppedHeight a) (Ici 0) := fun _ hx _ hy hxy ↦
  arsinh_lt_arsinh.mpr <| mul_lt_mul_of_pos_left
    (by rwa [cosh_lt_cosh, abs_of_nonneg hx, abs_of_nonneg hy]) (sinh_pos_iff.mpr ha)

/-- For `a > 0`, `lambertDroppedHeight a` is **strictly convex** on $\mathbb{R}$. -/
theorem strictConvexOn_lambertDroppedHeight {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ univ (lambertDroppedHeight a) := by
  set c := sinh a; have hc : 0 < c := sinh_pos_iff.mpr ha
  have hd1 (x : ℝ) : HasDerivAt (lambertDroppedHeight a)
      (c * sinh x / sqrt (1 + (c * cosh x) ^ 2)) x := by
    change HasDerivAt (fun y ↦ arsinh (c * cosh y)) _ x
    convert ((hasDerivAt_cosh x).const_mul c).arsinh using 1; rw [smul_eq_mul, div_eq_inv_mul]
  refine strictConvexOn_of_deriv2_pos convex_univ
    (continuous_arsinh.comp (continuous_const.mul continuous_cosh)).continuousOn fun x _ ↦ ?_
  change 0 < deriv (deriv (lambertDroppedHeight a)) x
  rw [show deriv (lambertDroppedHeight a) = (fun y ↦ c * sinh y) /
      (fun y ↦ sqrt (1 + (c * cosh y) ^ 2)) from funext fun y ↦ (hd1 y).deriv]
  have hD : 0 < 1 + (c * cosh x) ^ 2 := by positivity
  set D := sqrt (1 + (c * cosh x) ^ 2); have hD_pos : 0 < D := sqrt_pos.mpr hD
  have hdenom : HasDerivAt (fun y ↦ sqrt (1 + (c * cosh y) ^ 2)) (c ^ 2 * cosh x * sinh x / D) x :=
    by convert ((((hasDerivAt_cosh x).const_mul c).pow 2).const_add 1).sqrt hD.ne' using 1
       dsimp only [Pi.pow_apply]; ring
  rw [(((hasDerivAt_sinh x).const_mul c).div hdenom hD_pos.ne').deriv,
    show (c * cosh x * D - c * sinh x * (c ^ 2 * cosh x * sinh x / D)) / D ^ 2 =
      c * cosh x * (1 + c ^ 2) / ((1 + (c * cosh x) ^ 2) * D) by
      field_simp [hD_pos.ne', hD.ne']; rw [show D ^ 2 = 1 + (c * cosh x) ^ 2 from sq_sqrt hD.le,
        mul_pow, cosh_sq' x]; ring]; positivity

/-- For `a > 0`, `lambertDroppedHeight a x → +∞` as `x → +∞`. -/
theorem tendsto_lambertDroppedHeight_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (lambertDroppedHeight a) atTop atTop :=
  (tendsto_atTop_atTop.mpr fun b ↦ ⟨sinh b, fun _ hy ↦
    arsinh_sinh b ▸ arsinh_le_arsinh.mpr hy⟩).comp <|
    Filter.Tendsto.const_mul_atTop (sinh_pos_iff.mpr ha) <|
      tendsto_atTop_mono (fun x ↦ by rw [cosh_eq]; linarith [exp_pos (-x)])
        (tendsto_exp_atTop.atTop_div_const zero_lt_two)

/-- Exact fourth angle `ψ(a, s) = arccos (tanh (lambertDroppedHeight a s) * tanh s)`. -/
noncomputable def lambertDroppedAngle (a s : ℝ) : ℝ :=
  arccos (tanh (lambertDroppedHeight a s) * tanh s)

lemma lambertDroppedAngle_def (a s : ℝ) :
    lambertDroppedAngle a s = arccos (tanh (lambertDroppedHeight a s) * tanh s) := rfl

/-- Explicit hyperbolic-function formula for `tanh (lambertDroppedHeight a s) * tanh s`. -/
theorem tanh_lambertDroppedHeight_mul_tanh (a s : ℝ) :
    tanh (lambertDroppedHeight a s) * tanh s =
      sinh a * sinh s / sqrt (1 + (sinh a * cosh s) ^ 2) := by
  rw [lambertDroppedHeight_def, tanh_arsinh, tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos s).ne']

/-- Exact geometric fourth angle at `summitAxisPoint a s` equals `lambertDroppedAngle a s`. -/
theorem hyperboloidAngle_summitAxisPoint_eq {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    hyperboloidAngle (summitAxisPoint a s) (perpAxisPoint a) (droppedPerpFoot a s) =
      lambertDroppedAngle a s := by
  rw [hyperboloidAngle_def, lambertDroppedAngle_def, tanh_lambertDroppedHeight_mul_tanh]; congr 1
  rw [hyperboloidCosAngle_eq_cosh, hyperboloidDist_comm (summitAxisPoint a s) (perpAxisPoint a),
    hyperboloidDist_perpAxisPoint_summitAxisPoint, abs_of_pos hs,
    hyperboloidDist_comm (summitAxisPoint a s) (droppedPerpFoot a s),
    hyperboloidDist_droppedPerpFoot_summitAxisPoint ha.le, lambertDroppedHeight_def, cosh_arsinh,
    sinh_arsinh, show cosh (hyperboloidDist (perpAxisPoint a) (droppedPerpFoot a s)) =
      cosh a ^ 2 * cosh s / sqrt (1 + (sinh a * cosh s) ^ 2) by
    rw [cosh_hyperboloidDist, lorentzForm_plane, droppedPerpFoot_def]
    simp only [perpAxisPoint_def, baseAxisPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [cosh_artanh (tanh_div_cosh_mem_Ioo a s), sqrt_one_sub_tanh_div_cosh_sq, one_div_div]; ring]
  set D := sqrt (1 + (sinh a * cosh s) ^ 2); have hD : 0 < D := sqrt_pos.mpr (by positivity)
  field_simp [hD.ne', (sinh_pos_iff.mpr ha).ne', (sinh_pos_iff.mpr hs).ne', (cosh_pos s).ne']
  rw [show D ^ 2 = 1 + (sinh a * cosh s) ^ 2 from sq_sqrt (by positivity), mul_pow, cosh_sq' a,
    cosh_sq' s]; ring

/-- For `a > 0`, `lambertDroppedAngle a` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_lambertDroppedAngle {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (lambertDroppedAngle a) (Ici 0) := fun x hx y hy hxy ↦
  arccos_lt_arccos (by
    nlinarith [tanh_pos_of_pos (lambertDroppedHeight_pos ha x),
      tanh_eq_sinh_div_cosh x ▸ div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos x).le])
    ((mul_lt_mul_of_pos_left (tanh_strictMono hxy)
      (tanh_pos_of_pos (lambertDroppedHeight_pos ha x))).trans
      (mul_lt_mul_of_pos_right (tanh_strictMono (strictMonoOn_lambertDroppedHeight ha hx hy hxy))
        (tanh_pos_of_pos (lt_of_le_of_lt hx hxy))))
    (by nlinarith [tanh_pos_of_pos (lambertDroppedHeight_pos ha y),
      tanh_lt_one (lambertDroppedHeight a y), tanh_lt_one y])

/-- For `a > 0`, `lambertDroppedAngle a s → 0` as `s → +∞`. -/
theorem tendsto_lambertDroppedAngle_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (lambertDroppedAngle a) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ exp (-(2 * x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  have hlim : Tendsto (fun x : ℝ ↦ (1 - exp (-(2 * x))) / (1 + exp (-(2 * x)))) atTop (𝓝 1) := by
    simpa only [Pi.div_def, sub_zero, add_zero, div_one] using
      (tendsto_const_nhds.sub hneg).div (tendsto_const_nhds.add hneg)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have htanh : Tendsto tanh atTop (𝓝 1) := hlim.congr fun x ↦ by
    rw [tanh_eq, div_eq_div_iff (add_pos one_pos (exp_pos _)).ne'
      (add_pos (exp_pos x) (exp_pos (-x))).ne']
    have hmul : exp (-(2 * x)) * exp x = exp (-x) := by rw [← exp_add]; congr 1; ring
    linear_combination -2 * hmul
  have h1 : Tendsto (fun s ↦ tanh (lambertDroppedHeight a s) * tanh s) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_one] using
      (htanh.comp (tendsto_lambertDroppedHeight_atTop ha)).mul htanh
  change Tendsto (arccos ∘ fun s ↦ tanh (lambertDroppedHeight a s) * tanh s) atTop (𝓝 0)
  simpa only [arccos_one] using (continuous_arccos.tendsto 1).comp h1
end DroppedPerpendicular

/-! ### Hyperbolic Saccheri quadrilaterals, Riemannian area, and congruence rigidity -/
section SaccheriQuadrilateral
/-- Fermi-coordinate point `(cosh y * cosh x, (cosh y * sinh x, sinh y))` on $\mathcal{H}^2$. -/
noncomputable def fermiHyperboloidPoint (x y : ℝ) : H₂ :=
  ⟨(cosh y * cosh x, WithLp.toLp 2 ![cosh y * sinh x, sinh y]),
    pair_mem_hyperboloid_plane (mul_pos (cosh_pos y) (cosh_pos x))
      (by rw [mul_pow, mul_pow, cosh_sq' x, cosh_sq' y]; ring)⟩

@[simp, grind =] lemma fermiHyperboloidPoint_def (x y : ℝ) :
    (fermiHyperboloidPoint x y : ℝ × E₂) =
      (cosh y * cosh x, WithLp.toLp 2 ![cosh y * sinh x, sinh y]) := rfl

private lemma cosh_dist_base_fermi (x u y : ℝ) :
    cosh (hyperboloidDist (baseAxisPoint x) (fermiHyperboloidPoint u y)) = cosh y * cosh (x - u) :=
  by rw [cosh_hyperboloidDist, lorentzForm_plane, cosh_sub]; simp; ring

private lemma dist_base_fermi_same (x y : ℝ) :
    hyperboloidDist (baseAxisPoint x) (fermiHyperboloidPoint x y) = |y| := by
  apply cosh_injOn (hyperboloidDist_nonneg _ _) (abs_nonneg _)
  rw [cosh_dist_base_fermi, sub_self, cosh_zero, mul_one, cosh_abs]

/-- Base vertex `A = baseAxisPoint (-(b / 2))` of the canonical Saccheri quadrilateral. -/
noncomputable def saccheriVertexA (b : ℝ) : H₂ := baseAxisPoint (-(b / 2))

lemma saccheriVertexA_def (b : ℝ) : saccheriVertexA b = baseAxisPoint (-(b / 2)) := rfl

/-- Base vertex `B = baseAxisPoint (b / 2)` of the canonical Saccheri quadrilateral. -/
noncomputable def saccheriVertexB (b : ℝ) : H₂ := baseAxisPoint (b / 2)

lemma saccheriVertexB_def (b : ℝ) : saccheriVertexB b = baseAxisPoint (b / 2) := rfl

/-- Summit vertex `C = fermiHyperboloidPoint (b / 2) d₁` above `saccheriVertexB b`. -/
noncomputable def saccheriVertexC (b d₁ : ℝ) : H₂ := fermiHyperboloidPoint (b / 2) d₁

lemma saccheriVertexC_def (b d₁ : ℝ) :
    saccheriVertexC b d₁ = fermiHyperboloidPoint (b / 2) d₁ := rfl

/-- Summit vertex `D = fermiHyperboloidPoint (-(b / 2)) d₁` above `saccheriVertexA b`. -/
noncomputable def saccheriVertexD (b d₁ : ℝ) : H₂ := fermiHyperboloidPoint (-(b / 2)) d₁

lemma saccheriVertexD_def (b d₁ : ℝ) :
    saccheriVertexD b d₁ = fermiHyperboloidPoint (-(b / 2)) d₁ := rfl

/-- Base length `d(A, B) = |b|` of the canonical hyperbolic Saccheri quadrilateral. -/
theorem hyperboloidDist_saccheriVertexA_B (b : ℝ) :
    hyperboloidDist (saccheriVertexA b) (saccheriVertexB b) = |b| := by
  rw [saccheriVertexA_def, saccheriVertexB_def, hyperboloidDist_baseAxisPoint,
    show -(b / 2) - b / 2 = -b by ring, abs_neg]

/-- Left lateral leg length `d(A, D) = |d₁|` of the canonical hyperbolic Saccheri quadrilateral. -/
theorem hyperboloidDist_saccheriVertexA_D (b d₁ : ℝ) :
    hyperboloidDist (saccheriVertexA b) (saccheriVertexD b d₁) = |d₁| :=
  dist_base_fermi_same (-(b / 2)) d₁

/-- Right lateral leg length `d(B, C) = |d₁|` of the canonical hyperbolic Saccheri quadrilateral. -/
theorem hyperboloidDist_saccheriVertexB_C (b d₁ : ℝ) :
    hyperboloidDist (saccheriVertexB b) (saccheriVertexC b d₁) = |d₁| :=
  dist_base_fermi_same (b / 2) d₁

/-- Hyperbolic cosine of the summit length `d(C, D)` in terms of the base `b` and leg `d₁`. -/
theorem cosh_hyperboloidDist_saccheriVertexC_D (b d₁ : ℝ) :
    cosh (hyperboloidDist (saccheriVertexC b d₁) (saccheriVertexD b d₁)) =
      1 + 2 * (cosh d₁ * sinh (b / 2)) ^ 2 := by
  rw [cosh_hyperboloidDist, lorentzForm_plane, saccheriVertexC_def, saccheriVertexD_def]
  simp only [fermiHyperboloidPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one, cosh_neg,
    sinh_neg]
  linear_combination cosh d₁ ^ 2 * cosh_sq_sub_sinh_sq (b / 2) + cosh_sq_sub_sinh_sq d₁

/-- For `0 < b` and `0 < d₁`, `(A, B, C, D)` is a Birkhoff Saccheri quad on $\mathcal{H}^2$. -/
theorem isSaccheriQuad_saccheriVertices {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    IsSaccheriQuad hyperboloidPlaneLines hyperboloidDist hyperboloidPlaneAngle
      (saccheriVertexA b) (saccheriVertexB b) (saccheriVertexC b d₁) (saccheriVertexD b d₁) := by
  have hne : saccheriVertexA b ≠ saccheriVertexB b := fun h ↦ hb.ne' <| by
    simpa [hyperboloidDist_saccheriVertexA_B, abs_of_pos hb] using
      congrArg (hyperboloidDist (saccheriVertexA b)) h.symm
  have hline := lineThrough_eq_geodesic isSpacelikeUnit_baseAxisNormal hne
    (baseAxisPoint_mem_baseAxis _) (baseAxisPoint_mem_baseAxis _)
  have hpos (x : ℝ) : 0 < lorentzForm (fermiHyperboloidPoint x d₁ : ℝ × E₂) baseAxisNormal := by
    rw [lorentzForm_plane, baseAxisNormal_def]; simpa using sinh_pos_iff.mpr hd
  exact isSaccheriQuad_iff.mpr ⟨hne, hline ▸ sameSide_geodesic (Or.inl ⟨hpos _, hpos _⟩),
    rightAngle_of_cosh_mul_eq (by
      rw [hyperboloidDist_saccheriVertexA_D, hyperboloidDist_saccheriVertexA_B, cosh_abs, cosh_abs,
        hyperboloidDist_comm, saccheriVertexB_def, saccheriVertexD_def, cosh_dist_base_fermi,
        show b / 2 - -(b / 2) = b by ring]),
    rightAngle_of_cosh_mul_eq (by
      rw [hyperboloidDist_saccheriVertexB_C, hyperboloidDist_comm (saccheriVertexB b),
        hyperboloidDist_saccheriVertexA_B, cosh_abs, cosh_abs, hyperboloidDist_comm,
        saccheriVertexA_def, saccheriVertexC_def, cosh_dist_base_fermi,
        show -(b / 2) - b / 2 = -b by ring, cosh_neg]),
    by rw [hyperboloidDist_saccheriVertexA_D, hyperboloidDist_saccheriVertexB_C]⟩

/-- Summit angle of the canonical hyperbolic Saccheri quadrilateral of base `b` and leg `d₁`. -/
noncomputable def saccheriSummitAngle (b d₁ : ℝ) : ℝ :=
  hyperboloidAngle (saccheriVertexD b d₁) (saccheriVertexA b) (saccheriVertexC b d₁)

lemma saccheriSummitAngle_def (b d₁ : ℝ) :
    saccheriSummitAngle b d₁ =
      hyperboloidAngle (saccheriVertexD b d₁) (saccheriVertexA b) (saccheriVertexC b d₁) := rfl

/-- The angle at the opposite summit vertex `saccheriVertexC b d₁` equals
`saccheriSummitAngle b d₁`. -/
theorem hyperboloidAngle_saccheriVertexC_eq_summitAngle {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    hyperboloidAngle (saccheriVertexC b d₁) (saccheriVertexB b) (saccheriVertexD b d₁) =
      saccheriSummitAngle b d₁ :=
  (isNeutralGeometry_hyperboloidPlane.summit_ang_eq_of_isSaccheriQuad
    (isSaccheriQuad_saccheriVertices hb hd)).symm

private lemma cos_saccheriSummitAngle {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    cos (saccheriSummitAngle b d₁) =
      sinh d₁ * sinh (b / 2) / sqrt (1 + (cosh d₁ * sinh (b / 2)) ^ 2) := by
  set K := sqrt (1 + (cosh d₁ * sinh (b / 2)) ^ 2); have hK : 0 < K := sqrt_pos.mpr (by positivity)
  have hshCD : sinh (hyperboloidDist (saccheriVertexC b d₁) (saccheriVertexD b d₁)) =
      2 * (cosh d₁ * sinh (b / 2)) * K :=
    (sq_eq_sq₀ (sinh_nonneg_iff.mpr (hyperboloidDist_nonneg _ _)) (by positivity)).mp <| by
      rw [sinh_sq, cosh_hyperboloidDist_saccheriVertexC_D, mul_pow, mul_pow,
        show K ^ 2 = 1 + (cosh d₁ * sinh (b / 2)) ^ 2 from sq_sqrt (by positivity)]; ring
  rw [saccheriSummitAngle_def, cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh,
    hyperboloidDist_comm (saccheriVertexD b d₁) (saccheriVertexA b),
    hyperboloidDist_saccheriVertexA_D, abs_of_pos hd,
    hyperboloidDist_comm (saccheriVertexD b d₁) (saccheriVertexC b d₁),
    cosh_hyperboloidDist_saccheriVertexC_D, hshCD,
    show cosh (hyperboloidDist (saccheriVertexA b) (saccheriVertexC b d₁)) =
      cosh d₁ * (cosh (b / 2) ^ 2 + sinh (b / 2) ^ 2) by
      rw [saccheriVertexA_def, saccheriVertexC_def, cosh_dist_base_fermi,
        show -(b / 2) - b / 2 = -(b / 2 + b / 2) by ring, cosh_neg, cosh_add]; ring]
  field_simp [(sinh_pos_iff.mpr hd).ne', (cosh_pos d₁).ne', (sinh_pos_iff.mpr (half_pos hb)).ne',
    hK.ne']; rw [cosh_sq' (b / 2), cosh_sq' d₁]; ring

/-- For `0 < b` and `0 < d₁`, `saccheriSummitAngle b d₁ ∈ (0, π / 2)`. -/
theorem saccheriSummitAngle_mem_Ioo {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    saccheriSummitAngle b d₁ ∈ Ioo 0 (π / 2) := by
  have hK : 0 < sqrt (1 + (cosh d₁ * sinh (b / 2)) ^ 2) := sqrt_pos.mpr (by positivity)
  rw [saccheriSummitAngle_def, ← arccos_cos (hyperboloidAngle_nonneg _ _ _)
    (hyperboloidAngle_le_pi _ _ _), ← saccheriSummitAngle_def, cos_saccheriSummitAngle hb hd]
  exact arccos_mem_Ioo_pi_div_two
    (div_pos (mul_pos (sinh_pos_iff.mpr hd) (sinh_pos_iff.mpr (half_pos hb))) hK) <| by
    rw [div_lt_one hK, ← sqrt_sq (mul_nonneg (sinh_pos_iff.mpr hd).le
      (sinh_pos_iff.mpr (half_pos hb)).le)]
    exact sqrt_lt_sqrt (sq_nonneg _)
      (by nlinarith [cosh_sq_sub_sinh_sq d₁, sq_nonneg (sinh (b / 2))])

/-- **Exact Saccheri summit-angle formula**:
`tan (saccheriSummitAngle b d₁) = (sinh d₁ * tanh (b / 2))⁻¹`. -/
theorem tan_saccheriSummitAngle {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    tan (saccheriSummitAngle b d₁) = (sinh d₁ * tanh (b / 2))⁻¹ := by
  have hmem := saccheriSummitAngle_mem_Ioo hb hd; have hcos := cos_saccheriSummitAngle hb hd
  set K := sqrt (1 + (cosh d₁ * sinh (b / 2)) ^ 2); have hK : 0 < K := sqrt_pos.mpr (by positivity)
  have hsin : sin (saccheriSummitAngle b d₁) = cosh (b / 2) / K :=
    (sq_eq_sq₀ (sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, pi_pos])).le
      (div_nonneg (cosh_pos _).le hK.le)).mp <| by
      rw [sin_sq, hcos, div_pow, div_pow]; field_simp [hK.ne']
      rw [show K ^ 2 = 1 + (cosh d₁ * sinh (b / 2)) ^ 2 from sq_sqrt (by positivity),
        mul_pow, cosh_sq' d₁, cosh_sq' (b / 2)]; ring
  rw [tan_eq_sin_div_cos, hsin, hcos, tanh_eq_sinh_div_cosh]
  field_simp [hK.ne', (sinh_pos_iff.mpr hd).ne', (sinh_pos_iff.mpr (half_pos hb)).ne',
    (cosh_pos (b / 2)).ne']

/-- Hyperbolic Saccheri area `R ^ 2 * (π - 2 * θ)` as a function of radius `R` and angle `θ`. -/
noncomputable def saccheriAreaOfSummitAngle (R θ : ℝ) : ℝ := R ^ 2 * (π - 2 * θ)

lemma saccheriAreaOfSummitAngle_def (R θ : ℝ) :
    saccheriAreaOfSummitAngle R θ = R ^ 2 * (π - 2 * θ) := rfl

@[simp, grind =] theorem saccheriAreaOfSummitAngle_pi_div_two (R : ℝ) :
    saccheriAreaOfSummitAngle R (π / 2) = 0 := by rw [saccheriAreaOfSummitAngle_def]; ring

@[simp, grind =] theorem saccheriAreaOfSummitAngle_zero_right (R : ℝ) :
    saccheriAreaOfSummitAngle R 0 = π * R ^ 2 := by rw [saccheriAreaOfSummitAngle_def]; ring

/-- Order-reversing bijection between summit angles `(0, π / 2)` and Saccheri areas `(0, π R^2)`. -/
noncomputable def saccheriSummitAngleAreaOrderIso {R : ℝ} (hR : 0 < R) :
    Ioo 0 (π / 2) ≃o OrderDual (Ioo 0 (π * R ^ 2)) where
  toFun θ := OrderDual.toDual ⟨saccheriAreaOfSummitAngle R θ.1,
    ⟨mul_pos (sq_pos_of_pos hR) (by linarith [θ.2.2]), by
      rw [saccheriAreaOfSummitAngle_def]; nlinarith [θ.2.1, sq_pos_of_pos hR]⟩⟩
  invFun A := ⟨(π - (OrderDual.ofDual A).1 / R ^ 2) / 2,
    ⟨by linarith [(div_lt_iff₀ (sq_pos_of_pos hR)).mpr (OrderDual.ofDual A).2.2],
     by linarith [div_pos (OrderDual.ofDual A).2.1 (sq_pos_of_pos hR)]⟩⟩
  left_inv θ := Subtype.ext <| by
    change (π - saccheriAreaOfSummitAngle R θ.1 / R ^ 2) / 2 = θ.1
    rw [saccheriAreaOfSummitAngle_def]; field_simp [(sq_pos_of_pos hR).ne']; ring
  right_inv A := OrderDual.ofDual_inj.mp <| Subtype.ext <| by
    change saccheriAreaOfSummitAngle R ((π - (OrderDual.ofDual A).1 / R ^ 2) / 2) = _
    rw [saccheriAreaOfSummitAngle_def]; field_simp [(sq_pos_of_pos hR).ne']; ring
  map_rel_iff' := fun {θ₁ θ₂} ↦ by
    change saccheriAreaOfSummitAngle R θ₂.1 ≤ saccheriAreaOfSummitAngle R θ₁.1 ↔ θ₁.1 ≤ θ₂.1
    rw [saccheriAreaOfSummitAngle_def, saccheriAreaOfSummitAngle_def]
    exact ⟨fun h ↦ by nlinarith [sq_pos_of_pos hR], fun h ↦ by nlinarith [sq_pos_of_pos hR]⟩

@[simp, grind =] theorem coe_saccheriSummitAngleAreaOrderIso_apply {R : ℝ} (hR : 0 < R)
    (θ : Ioo 0 (π / 2)) :
    ((OrderDual.ofDual (saccheriSummitAngleAreaOrderIso hR θ) : Ioo 0 (π * R ^ 2)) : ℝ) =
      saccheriAreaOfSummitAngle R θ.1 := rfl

@[simp, grind =] theorem coe_saccheriSummitAngleAreaOrderIso_symm_apply {R : ℝ} (hR : 0 < R)
    (A : OrderDual (Ioo 0 (π * R ^ 2))) :
    (((saccheriSummitAngleAreaOrderIso hR).symm A : Ioo 0 (π / 2)) : ℝ) =
      (π - (OrderDual.ofDual A).1 / R ^ 2) / 2 := rfl

private lemma notMem_range_geodesicLine_of_not_areCollinear {p q r : H₂}
    (hnc : ¬ AreCollinear hyperboloidPlaneLines p q r) :
    upperHalfPlaneToHyperboloid.symm r ∉ range (TauCeti.UpperHalfPlane.geodesicLine
      (TauCeti.UpperHalfPlane.geodesicBetween (upperHalfPlaneToHyperboloid.symm p)
        (upperHalfPlaneToHyperboloid.symm q))) := fun hr ↦ by
  set g := TauCeti.UpperHalfPlane.geodesicBetween
    (upperHalfPlaneToHyperboloid.symm p) (upperHalfPlaneToHyperboloid.symm q)
  have hl : range (TauCeti.UpperHalfPlane.geodesicLine g) ∈ poincarePlaneLines :=
    poincarePlaneLines_eq_range_geodesicLine.symm ▸ ⟨g, rfl⟩
  rw [poincarePlaneLines_eq_comapLines, mem_comapLines_iff] at hl
  exact hnc ⟨_, hl, TauCeti.UpperHalfPlane.mem_range_geodesicLine_geodesicBetween_left _ _,
    TauCeti.UpperHalfPlane.mem_range_geodesicLine_geodesicBetween_right _ _, hr⟩

/-- **Genuine Riemannian area of the Saccheri quad** via `UpperHalfPlane.volume_triangle`. -/
theorem volume_saccheri_triangles_add {b d₁ : ℝ} (hb : 0 < b) (hd : 0 < d₁) :
    let e := upperHalfPlaneToHyperboloid.symm
    volume (UpperHalfPlane.triangle (e (saccheriVertexA b)) (e (saccheriVertexB b))
        (e (saccheriVertexC b d₁))) +
      volume (UpperHalfPlane.triangle (e (saccheriVertexA b)) (e (saccheriVertexC b d₁))
        (e (saccheriVertexD b d₁))) =
      ENNReal.ofReal (π - 2 * saccheriSummitAngle b d₁) := by
  intro e; set A := saccheriVertexA b; set B := saccheriVertexB b
  set C := saccheriVertexC b d₁; set D := saccheriVertexD b d₁
  have hS' := (isSaccheriQuad_saccheriVertices hb hd).swap isDistanceFunction_hyperboloidDist
  have hL := isIncidenceGeometry_hyperboloidPlaneLines
  obtain ⟨hnc_BAC, hnc_DAC⟩ :=
    isNeutralGeometry_hyperboloidPlane.not_areCollinear_diags_of_isSaccheriQuad hS'
  have hnc₁ : ¬ AreCollinear hyperboloidPlaneLines A B C := fun h ↦ hnc_BAC h.perm₁₂
  have hnc₂ : ¬ AreCollinear hyperboloidPlaneLines A C D := fun h ↦ hnc_DAC h.rot.rot
  have hAB := ne₁₂_of_not_areCollinear hL hnc₁; have hAC := ne₁₃_of_not_areCollinear hL hnc₁
  have hBC := ne₂₃_of_not_areCollinear hL hnc₁; have hAD := ne₁₃_of_not_areCollinear hL hnc₂
  have hCD := ne₂₃_of_not_areCollinear hL hnc₂
  have hang {p q r : H₂} (hpq : p ≠ q) (hpr : p ≠ r) :
      UpperHalfPlane.interiorAngle (e p) (e q) (e r) = hyperboloidAngle p q r := by
    simpa only [e, poincarePlaneAngle_apply, hyperboloidPlaneAngle_apply, Equiv.apply_symm_apply]
      using poincarePlaneAngle_eq_hyperboloidPlaneAngle (e.injective.ne hpq) (e.injective.ne hpr)
  have h1 := notMem_range_geodesicLine_of_not_areCollinear hnc₁
  have h2 := notMem_range_geodesicLine_of_not_areCollinear hnc₂
  have hsum := isNeutralGeometry_hyperboloidPlane.two_mul_summit_ang_add_pi_eq_of_isSaccheriQuad hS'
  simp only [triangleAngleSum_apply, hyperboloidPlaneAngle_apply] at hsum
  rw [hyperboloidAngle_saccheriVertexC_eq_summitAngle hb hd] at hsum
  rw [UpperHalfPlane.volume_triangle (e.injective.ne hAB) h1,
    UpperHalfPlane.volume_triangle (e.injective.ne hAC) h2, ← ENNReal.ofReal_add
      (by linarith [UpperHalfPlane.interiorAngle_add_add_le_pi (e.injective.ne hAB) h1])
      (by linarith [UpperHalfPlane.interiorAngle_add_add_le_pi (e.injective.ne hAC) h2])]
  congr 1; rw [hang hAB hAC, hang hBC hAB.symm, hang hAC.symm hBC.symm, hang hAC hAD,
    hang hCD hAC.symm, hang hAD.symm hCD.symm, hyperboloidAngle_comm B C A,
    hyperboloidAngle_comm C A B, hyperboloidAngle_comm A C D]; linarith

/-- **Unconstrained hyperbolic Saccheri non-congruence**: explicit pair of hyperbolic Saccheri
quadrilaterals with common summit angle `π / 4` and area `π / 2`, yet `b₁ ≠ b₂` and `d₁ ≠ d₂`. -/
theorem exists_nonCongruent_saccheri_eq_summitAngle_and_area :
    let b₁ := 2 * artanh (1 / 3); let d₁ := arsinh 3
    let b₂ := 2 * artanh (1 / 2); let d₂ := arsinh 2
    0 < b₁ ∧ 0 < d₁ ∧ 0 < b₂ ∧ 0 < d₂ ∧
      IsSaccheriQuad hyperboloidPlaneLines hyperboloidDist hyperboloidPlaneAngle
        (saccheriVertexA b₁) (saccheriVertexB b₁) (saccheriVertexC b₁ d₁) (saccheriVertexD b₁ d₁) ∧
      IsSaccheriQuad hyperboloidPlaneLines hyperboloidDist hyperboloidPlaneAngle
        (saccheriVertexA b₂) (saccheriVertexB b₂) (saccheriVertexC b₂ d₂) (saccheriVertexD b₂ d₂) ∧
      saccheriSummitAngle b₁ d₁ = π / 4 ∧ saccheriSummitAngle b₂ d₂ = π / 4 ∧
      saccheriAreaOfSummitAngle 1 (saccheriSummitAngle b₁ d₁) = π / 2 ∧
      saccheriAreaOfSummitAngle 1 (saccheriSummitAngle b₂ d₂) = π / 2 ∧ b₁ ≠ b₂ ∧ d₁ ≠ d₂ := by
  have hfam (k : ℝ) (hk : 1 < k) : 0 < 2 * artanh (1 / k) ∧ 0 < arsinh k ∧
      saccheriSummitAngle (2 * artanh (1 / k)) (arsinh k) = π / 4 := by
    have hmem : 1 / k ∈ Ioo 0 1 :=
      ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr hk⟩
    have hb : 0 < 2 * artanh (1 / k) := mul_pos zero_lt_two (artanh_pos hmem)
    have hd : 0 < arsinh k := arsinh_zero ▸ arsinh_lt_arsinh.mpr (by linarith)
    have hθ := saccheriSummitAngle_mem_Ioo hb hd
    exact ⟨hb, hd, by
      rw [← arctan_tan (by linarith [hθ.1, pi_pos]) hθ.2, tan_saccheriSummitAngle hb hd,
        sinh_arsinh, mul_div_cancel_left₀ _ two_ne_zero, tanh_artanh ⟨by linarith [hmem.1], hmem.2⟩,
        mul_one_div_cancel (by linarith), inv_one, arctan_one]⟩
  obtain ⟨hb₁, hd₁, hθ₁⟩ := hfam 3 (by norm_num); obtain ⟨hb₂, hd₂, hθ₂⟩ := hfam 2 (by norm_num)
  exact ⟨hb₁, hd₁, hb₂, hd₂, isSaccheriQuad_saccheriVertices hb₁ hd₁,
    isSaccheriQuad_saccheriVertices hb₂ hd₂, hθ₁, hθ₂,
    by rw [hθ₁, saccheriAreaOfSummitAngle_def]; ring,
    by rw [hθ₂, saccheriAreaOfSummitAngle_def]; ring,
    (mul_lt_mul_of_pos_left (artanh_lt_artanh (by norm_num) (by norm_num) (by norm_num))
      zero_lt_two).ne, (arsinh_lt_arsinh.mpr (by norm_num : (2 : ℝ) < 3)).ne'⟩

private lemma saccheriSummitAngle_eq_iff_of_scale {c b d₁ b' d₁' : ℝ} (hc : 0 < c)
    (hb : 0 < b) (hd : 0 < d₁) (hb' : 0 < b') (hd' : 0 < d₁')
    (heq : b / 2 = c * d₁) (heq' : b' / 2 = c * d₁') :
    saccheriSummitAngle b d₁ = saccheriSummitAngle b' d₁' ↔ b = b' ∧ d₁ = d₁' :=
  ⟨fun h ↦ by
    have htan := congrArg tan h
    rw [tan_saccheriSummitAngle hb hd, tan_saccheriSummitAngle hb' hd', inv_inj, heq, heq'] at htan
    have hdd' := (show StrictMonoOn (fun x ↦ sinh x * tanh (c * x)) (Ioi 0) from
      fun _ hx _ hy hxy ↦ (mul_lt_mul_of_pos_left (tanh_strictMono (mul_lt_mul_of_pos_left hxy hc))
        (sinh_pos_iff.mpr hx)).trans
        (mul_lt_mul_of_pos_right (sinh_strictMono hxy) (tanh_pos_of_pos (mul_pos hc hy)))).injOn
      hd hd' htan
    exact ⟨by rw [hdd'] at heq; linarith, hdd'⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- **Sharp 1-parameter Saccheri congruence (`d₁ = b`)**. -/
theorem saccheriSummitAngle_eq_iff_of_eq_base {b d₁ b' d₁' : ℝ}
    (hb : 0 < b) (hd : 0 < d₁) (hb' : 0 < b') (hd' : 0 < d₁') (heq : d₁ = b) (heq' : d₁' = b') :
    saccheriSummitAngle b d₁ = saccheriSummitAngle b' d₁' ↔ b = b' ∧ d₁ = d₁' :=
  saccheriSummitAngle_eq_iff_of_scale (c := 1 / 2) (by norm_num) hb hd hb' hd'
    (by linarith) (by linarith)

/-- **Sharp 1-parameter Saccheri congruence (`b = 2 * d₁`)**. -/
theorem saccheriSummitAngle_eq_iff_of_base_eq_two_mul {b d₁ b' d₁' : ℝ}
    (hb : 0 < b) (hd : 0 < d₁) (hb' : 0 < b') (hd' : 0 < d₁')
    (heq : b = 2 * d₁) (heq' : b' = 2 * d₁') :
    saccheriSummitAngle b d₁ = saccheriSummitAngle b' d₁' ↔ b = b' ∧ d₁ = d₁' :=
  saccheriSummitAngle_eq_iff_of_scale (c := 1) one_pos hb hd hb' hd' (by linarith) (by linarith)
end SaccheriQuadrilateral

/-! ### Hyperbolic equilateral triangles and the strict median ratio inequality -/
section EquilateralTriangle
/-- Side length `arcosh (cos α / (1 - cos α))` of a hyperbolic equilateral triangle of angle `α`. -/
noncomputable def hyperbolicEquilateralSide (α : ℝ) : ℝ := arcosh (cos α / (1 - cos α))

lemma hyperbolicEquilateralSide_def (α : ℝ) :
    hyperbolicEquilateralSide α = arcosh (cos α / (1 - cos α)) := rfl

/-- Vertex angle `arccos (cosh s / (1 + cosh s))` of a hyperbolic equilateral triangle. -/
noncomputable def hyperbolicEquilateralAngle (s : ℝ) : ℝ := arccos (cosh s / (1 + cosh s))

lemma hyperbolicEquilateralAngle_def (s : ℝ) :
    hyperbolicEquilateralAngle s = arccos (cosh s / (1 + cosh s)) := rfl

private lemma cos_mem_Ioo_of_mem_Ioo_pi_div_three {α : ℝ} (hα : α ∈ Ioo 0 (π / 3)) :
    cos α ∈ Ioo (1 / 2) 1 :=
  ⟨cos_pi_div_three ▸ strictAntiOn_cos ⟨hα.1.le, by linarith [hα.2, pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ hα.2,
   cos_zero ▸ strictAntiOn_cos ⟨le_refl 0, pi_pos.le⟩ ⟨hα.1.le, by linarith [hα.2, pi_pos]⟩ hα.1⟩

/-- For every angle `α ∈ (0, π / 3)`, the hyperbolic equilateral side length is positive. -/
theorem hyperbolicEquilateralSide_pos {α : ℝ} (hα : α ∈ Ioo 0 (π / 3)) :
    0 < hyperbolicEquilateralSide α :=
  have hc := cos_mem_Ioo_of_mem_Ioo_pi_div_three hα
  arcosh_pos ((one_lt_div (by linarith [hc.2])).mpr (by linarith [hc.1]))

/-- For every `s > 0`, the hyperbolic equilateral angle lies in `(0, π / 3)`. -/
theorem hyperbolicEquilateralAngle_mem_Ioo {s : ℝ} (hs : 0 < s) :
    hyperbolicEquilateralAngle s ∈ Ioo 0 (π / 3) := by
  have hc1 : 1 < cosh s := one_lt_cosh.mpr hs.ne'; have hden : 0 < 1 + cosh s := by linarith
  have hlt1 : cosh s / (1 + cosh s) < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨arccos_pos.mpr hlt1, ?_⟩
  rw [← arccos_cos (by positivity : (0 : ℝ) ≤ π / 3) (by linarith [pi_pos]), cos_pi_div_three]
  exact arccos_lt_arccos (by norm_num)
    ((div_lt_div_iff₀ zero_lt_two hden).mpr (by linarith)) hlt1.le

@[simp, grind =] theorem hyperbolicEquilateralAngle_side {α : ℝ} (hα : α ∈ Ioo 0 (π / 3)) :
    hyperbolicEquilateralAngle (hyperbolicEquilateralSide α) = α := by
  have hc := cos_mem_Ioo_of_mem_Ioo_pi_div_three hα
  rw [hyperbolicEquilateralAngle_def, hyperbolicEquilateralSide_def,
    cosh_arcosh ((one_le_div (by linarith [hc.2])).mpr (by linarith [hc.1])),
    show cos α / (1 - cos α) / (1 + cos α / (1 - cos α)) = cos α by
      field_simp [show 1 - cos α ≠ 0 by linarith [hc.2]]; ring,
    arccos_cos hα.1.le (by linarith [hα.2, pi_pos])]

@[simp, grind =] theorem hyperbolicEquilateralSide_angle {s : ℝ} (hs : 0 < s) :
    hyperbolicEquilateralSide (hyperbolicEquilateralAngle s) = s := by
  have hden : 0 < 1 + cosh s := by linarith [cosh_pos s]
  rw [hyperbolicEquilateralSide_def, hyperbolicEquilateralAngle_def,
    cos_arccos (by linarith [div_pos (cosh_pos s) hden]) ((div_lt_one hden).mpr (by linarith)).le,
    show cosh s / (1 + cosh s) / (1 - cosh s / (1 + cosh s)) = cosh s by
      field_simp [hden.ne']; ring, arcosh_cosh hs.le]

/-- Order-reversing isomorphism between equilateral angles `(0, π / 3)` and sides `(0, ∞)`. -/
noncomputable def equilateralAngleSideOrderIso : Ioo 0 (π / 3) ≃o OrderDual (Ioi (0 : ℝ)) where
  toFun α := OrderDual.toDual ⟨hyperbolicEquilateralSide α.1, hyperbolicEquilateralSide_pos α.2⟩
  invFun s := ⟨hyperbolicEquilateralAngle (OrderDual.ofDual s).1,
    hyperbolicEquilateralAngle_mem_Ioo (OrderDual.ofDual s).2⟩
  left_inv α := Subtype.ext (hyperbolicEquilateralAngle_side α.2)
  right_inv s := OrderDual.ofDual_inj.mp
    (Subtype.ext (hyperbolicEquilateralSide_angle (OrderDual.ofDual s).2))
  map_rel_iff' := fun {α₁ α₂} ↦ by
    have hc₁ := cos_mem_Ioo_of_mem_Ioo_pi_div_three α₁.2
    have hc₂ := cos_mem_Ioo_of_mem_Ioo_pi_div_three α₂.2
    change hyperbolicEquilateralSide α₂.1 ≤ hyperbolicEquilateralSide α₁.1 ↔ α₁.1 ≤ α₂.1
    rw [hyperbolicEquilateralSide_def, hyperbolicEquilateralSide_def,
      arcosh_le_arcosh (div_pos (by linarith [hc₂.1]) (by linarith [hc₂.2]))
        (div_pos (by linarith [hc₁.1]) (by linarith [hc₁.2])),
      div_le_div_iff₀ (by linarith [hc₂.2]) (by linarith [hc₁.2]),
      ← strictAntiOn_cos.le_iff_ge ⟨α₂.2.1.le, by linarith [α₂.2.2, pi_pos]⟩
        ⟨α₁.2.1.le, by linarith [α₁.2.2, pi_pos]⟩]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

@[simp, grind =] theorem coe_equilateralAngleSideOrderIso_apply (α : Ioo 0 (π / 3)) :
    ((OrderDual.ofDual (equilateralAngleSideOrderIso α) : Ioi (0 : ℝ)) : ℝ) =
      hyperbolicEquilateralSide α.1 := rfl

@[simp, grind =] theorem coe_equilateralAngleSideOrderIso_symm_apply
    (s : OrderDual (Ioi (0 : ℝ))) :
    ((equilateralAngleSideOrderIso.symm s : Ioo 0 (π / 3)) : ℝ) =
      hyperbolicEquilateralAngle (OrderDual.ofDual s).1 := rfl

/-- Explicit vertex `k : Fin 3` of the centered hyperbolic equilateral triangle of angle `α`. -/
noncomputable def equilateralVertex (k : Fin 3) (α : ℝ) : H₂ :=
  let r := arsinh (sqrt ((2 / 3) * (cosh (hyperbolicEquilateralSide α) - 1)))
  let mk (sgn : ℝ) (hsgn : sgn ^ 2 = 1) : H₂ :=
    ⟨(cosh r, WithLp.toLp 2 ![-(1 / 2) * sinh r, sgn * (sqrt 3 / 2) * sinh r]),
      pair_mem_hyperboloid_plane (cosh_pos r) <| by
        have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
        linear_combination cosh_sq_sub_sinh_sq r - sinh r ^ 2 / 4 * (sgn ^ 2 * h3 + 3 * hsgn)⟩
  match k with | 0 => baseAxisPoint r | 1 => mk 1 (by norm_num) | 2 => mk (-1) (by norm_num)

/-- **Geometric realization of hyperbolic equilateral triangles on $\mathcal{H}^2$**. -/
theorem exists_equilateral_triple_on_hyperboloid {α : ℝ} (hα : α ∈ Ioo 0 (π / 3)) :
    let P₀ := equilateralVertex 0 α; let P₁ := equilateralVertex 1 α
    let P₂ := equilateralVertex 2 α; let s := hyperbolicEquilateralSide α
    hyperboloidDist P₀ P₁ = s ∧ hyperboloidDist P₁ P₂ = s ∧ hyperboloidDist P₂ P₀ = s ∧
      hyperboloidAngle P₀ P₁ P₂ = α ∧ hyperboloidAngle P₁ P₂ P₀ = α ∧
      hyperboloidAngle P₂ P₀ P₁ = α := by
  intro P₀ P₁ P₂ s; have hs : 0 < s := hyperbolicEquilateralSide_pos hα
  set r := arsinh (sqrt ((2 / 3) * (cosh s - 1)))
  have hsh2 : sinh r ^ 2 = (2 / 3) * (cosh s - 1) := by
    dsimp only [r]; rw [sinh_arsinh, sq_sqrt (by linarith [one_le_cosh s])]
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hside (a b : H₂) (h : -lorentzForm (a : ℝ × E₂) b = 1 + 3 / 2 * sinh r ^ 2) :
      hyperboloidDist a b = s :=
    cosh_injOn (hyperboloidDist_nonneg _ _) hs.le (by rw [cosh_hyperboloidDist, h, hsh2]; ring)
  have hd01 := hside P₀ P₁ <| by
    rw [lorentzForm_plane]; simp only [P₀, P₁, equilateralVertex, baseAxisPoint_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination cosh_sq_sub_sinh_sq r
  have hd12 := hside P₁ P₂ <| by
    rw [lorentzForm_plane]; simp only [P₁, P₂, equilateralVertex, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination cosh_sq_sub_sinh_sq r + sinh r ^ 2 / 4 * h3
  have hd20 := hside P₂ P₀ <| by
    rw [lorentzForm_plane]; simp only [P₂, P₀, equilateralVertex, baseAxisPoint_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination cosh_sq_sub_sinh_sq r
  have hang (a b c : H₂) (hab : hyperboloidDist a b = s) (hac : hyperboloidDist a c = s)
      (hbc : hyperboloidDist b c = s) : hyperboloidAngle a b c = α := by
    rw [hyperboloidAngle_def, hyperboloidCosAngle_eq_cosh, hab, hac, hbc,
      show (cosh s * cosh s - cosh s) / (sinh s * sinh s) = cosh s / (1 + cosh s) by
        field_simp [(sinh_pos_iff.mpr hs).ne', show 1 + cosh s ≠ 0 by linarith [cosh_pos s]]
        linear_combination cosh_sq_sub_sinh_sq s,
      ← hyperbolicEquilateralAngle_def, hyperbolicEquilateralAngle_side hα]
  exact ⟨hd01, hd12, hd20, hang P₀ P₁ P₂ hd01 (hyperboloidDist_comm P₀ P₂ ▸ hd20) hd12,
    hang P₁ P₂ P₀ hd12 (hyperboloidDist_comm P₁ P₀ ▸ hd01) hd20,
    hang P₂ P₀ P₁ hd20 (hyperboloidDist_comm P₂ P₁ ▸ hd12) hd01⟩

/-- **Strict concavity of `Real.tanh` on `[0, ∞)`**. -/
theorem strictConcaveOn_tanh : StrictConcaveOn ℝ (Ici 0) tanh := by
  have hfun : sinh / cosh = tanh := funext fun x ↦ (tanh_eq_sinh_div_cosh x).symm
  have hd1 (x : ℝ) : HasDerivAt tanh ((cosh x)⁻¹ ^ 2) x := by
    convert hfun ▸ (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
    field_simp [(cosh_pos x).ne']; linear_combination -cosh_sq_sub_sinh_sq x
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
    (hfun ▸ continuous_sinh.div continuous_cosh fun x ↦ (cosh_pos x).ne').continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; change deriv (deriv tanh) x < 0
  rw [show deriv tanh = cosh⁻¹ ^ 2 from funext fun y ↦ (hd1 y).deriv,
    (show HasDerivAt (cosh⁻¹ ^ 2) (-2 * sinh x / cosh x ^ 3) x by
      convert ((hasDerivAt_cosh x).inv (cosh_pos x).ne').pow 2 using 1
      simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [(cosh_pos x).ne']).deriv]
  exact div_neg_of_neg_of_pos (by linarith [sinh_pos_iff.mpr hx]) (pow_pos (cosh_pos x) 3)

/-- In a hyperbolic right triangle with `∠_F(B, D) = π / 2` and `∠_D(B, F) = π / 3`,
`tanh (d(D, F)) = (1 / 2) * tanh (d(B, D))`. -/
theorem tanh_hyperboloidDist_eq_half_tanh_of_right_pi_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B D F : hyperboloid E}
    (hF : hyperboloidAngle F B D = π / 2) (hD : hyperboloidAngle D B F = π / 3) :
    tanh (hyperboloidDist D F) = (1 / 2) * tanh (hyperboloidDist B D) := by
  have hDF : D ≠ F := fun h ↦ by subst h; rw [hyperboloidAngle_self_right] at hD; linarith [pi_pos]
  set dDF := hyperboloidDist D F; set dBD := hyperboloidDist B D
  have hpyth := cosh_hyperboloidDist_eq_first_law_of_cosines F B D
  rw [hF, cos_pi_div_two, mul_zero, sub_zero, hyperboloidDist_comm F D] at hpyth
  have hcosD := cosh_hyperboloidDist_eq_first_law_of_cosines D B F
  rw [hD, cos_pi_div_three, hyperboloidDist_comm D B, hyperboloidDist_comm B F] at hcosD
  have hmul := congrArg (· * cosh dDF) (eq_div_of_mul_eq (cosh_pos dDF).ne' hpyth.symm ▸ hcosD)
  rw [div_mul_cancel₀ _ (cosh_pos dDF).ne'] at hmul
  have hlin : sinh dDF * (cosh dBD * sinh dDF - (1 / 2) * sinh dBD * cosh dDF) = 0 := by
    linear_combination -cosh dBD * cosh_sq_sub_sinh_sq dDF - hmul
  have hzero := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
    (sinh_pos_iff.mpr ((hyperboloidDist_pos_iff D F).mpr hDF)).ne')
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos dDF).ne', (cosh_pos dBD).ne']; linarith

/-- **Hyperbolic Equilateral Median Ratio**: `d(D, F) < d(B, D) / 2` and
`d(D, F) < (1 / 3) * (d(B, D) + d(D, F))`. -/
theorem hyperboloidDist_lt_one_third_median_of_right_pi_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B D F : hyperboloid E}
    (hF : hyperboloidAngle F B D = π / 2) (hD : hyperboloidAngle D B F = π / 3) :
    hyperboloidDist D F < hyperboloidDist B D / 2 ∧
      hyperboloidDist D F < (1 / 3) * (hyperboloidDist B D + hyperboloidDist D F) := by
  have hDB : D ≠ B := fun h ↦ by subst h; rw [hyperboloidAngle_self_left] at hD; linarith [pi_pos]
  have hBD : 0 < hyperboloidDist B D := (hyperboloidDist_pos_iff B D).mpr hDB.symm
  have hconc := strictConcaveOn_tanh.2 (le_refl (0 : ℝ)) hBD.le hBD.ne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, tanh_zero] at hconc
  have hlt : hyperboloidDist D F < hyperboloidDist B D / 2 := tanh_strictMono.lt_iff_lt.mp (by
    rw [tanh_hyperboloidDist_eq_half_tanh_of_right_pi_div_three hF hD]; convert hconc using 2; ring)
  exact ⟨hlt, by linarith⟩

/-- Full equilateral median corollary: `d(D, F) < (1 / 3) * d(A, F)`. -/
theorem hyperboloidDist_lt_one_third_full_median_of_right_pi_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B D F : hyperboloid E}
    (hF : hyperboloidAngle F B D = π / 2) (hD : hyperboloidAngle D B F = π / 3)
    (hAD : hyperboloidDist A D = hyperboloidDist B D)
    (hAF : hyperboloidDist A F = hyperboloidDist A D + hyperboloidDist D F) :
    hyperboloidDist D F < (1 / 3) * hyperboloidDist A F :=
  hAF ▸ hAD ▸ (hyperboloidDist_lt_one_third_median_of_right_pi_div_three hF hD).2
end EquilateralTriangle
end TauCeti.Hyperboloid
