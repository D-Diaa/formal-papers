module

public import PaperLib.Geometry.Hyperbolic.KleinNormDist
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic

/-!
# Beltrami–Klein Corner Cosines, Hyperboloid Angle Bridge, and Law of Cosines

Beltrami–Klein corner cosines, squared cosine ratios, corner angles, exact equivalence with the
intrinsic hyperboloid angle under inverse gnomonic projection, and the Beltrami–Klein first law of
cosines over any real inner product space `E` under standard Lean axioms.

## Main declarations

- `BeltramiKlein.kleinAngleCos`, `BeltramiKlein.kleinAngleSqRatio`,
  `BeltramiKlein.kleinCornerAngle`, `BeltramiKlein.kleinAngleSqRatio_eq`,
  `BeltramiKlein.abs_kleinAngleCos_le_one`, `BeltramiKlein.kleinCornerAngle_mem_Icc`,
  `BeltramiKlein.cos_kleinCornerAngle`, `BeltramiKlein.sq_kleinAngleCos`.
- `BeltramiKlein.kleinAngleCos_eq_hyperboloidCosAngle`,
  `BeltramiKlein.kleinCornerAngle_eq_hyperboloidAngle`,
  `BeltramiKlein.cos_kleinCornerAngle_eq_cosh`:
  hyperboloid angle bridge and Beltrami–Klein first law of cosines.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Set TauCeti
open scoped InnerProductSpace NNReal

namespace BeltramiKlein

private lemma one_sub_norm_sq_pos_of_lt {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : ‖x‖ < 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

section KleinCornerAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Beltrami–Klein corner cosine** at vertex `x` between `y` and `z`:
`kleinBallMetric x (y - x) (z - x) / (kleinBallNorm x (y - x) * kleinBallNorm x (z - x))`. -/
@[expose] noncomputable def kleinAngleCos (x y z : E) : ℝ :=
  kleinBallMetric x (y - x) (z - x) /
    (kleinBallNorm x (y - x) * kleinBallNorm x (z - x))

lemma kleinAngleCos_def (x y z : E) :
    kleinAngleCos x y z =
      kleinBallMetric x (y - x) (z - x) /
        (kleinBallNorm x (y - x) * kleinBallNorm x (z - x)) := rfl

/-- Symmetry of `kleinAngleCos` in its outer vertices. -/
theorem kleinAngleCos_comm (x y z : E) : kleinAngleCos x y z = kleinAngleCos x z y := by
  rw [kleinAngleCos_def, kleinAngleCos_def, kleinBallMetric_symm, mul_comm]

/-- The **Beltrami–Klein squared cosine ratio** `A(x, y, z)` at vertex `x` between `y` and `z`. -/
@[expose] noncomputable def kleinAngleSqRatio (x y z : E) : ℝ :=
  kleinBallMetric x (y - x) (z - x) ^ 2 /
    (kleinBallMetric x (y - x) (y - x) * kleinBallMetric x (z - x) (z - x))

lemma kleinAngleSqRatio_def (x y z : E) :
    kleinAngleSqRatio x y z =
      kleinBallMetric x (y - x) (z - x) ^ 2 /
        (kleinBallMetric x (y - x) (y - x) * kleinBallMetric x (z - x) (z - x)) := rfl

/-- Symmetry of `kleinAngleSqRatio` in its outer vertices. -/
theorem kleinAngleSqRatio_comm (x y z : E) :
    kleinAngleSqRatio x y z = kleinAngleSqRatio x z y := by
  rw [kleinAngleSqRatio_def, kleinAngleSqRatio_def, kleinBallMetric_symm,
    mul_comm (kleinBallMetric x (y - x) (y - x))]

/-- The **Beltrami–Klein corner angle** `arccos (kleinAngleCos x y z) ∈ [0, π]` at vertex `x`
between `y` and `z`. -/
@[expose] noncomputable def kleinCornerAngle (x y z : E) : ℝ :=
  Real.arccos (kleinAngleCos x y z)

lemma kleinCornerAngle_def (x y z : E) :
    kleinCornerAngle x y z = Real.arccos (kleinAngleCos x y z) := rfl

/-- Symmetry of `kleinCornerAngle` in its outer vertices. -/
theorem kleinCornerAngle_comm (x y z : E) :
    kleinCornerAngle x y z = kleinCornerAngle x z y := by
  rw [kleinCornerAngle_def, kleinCornerAngle_def, kleinAngleCos_comm]

/-- At the Euclidean origin `0 : E`, `kleinCornerAngle 0 y z` reduces to the Euclidean angle
`InnerProductGeometry.angle y z`. -/
@[simp]
theorem kleinCornerAngle_zero_left (y z : E) :
    kleinCornerAngle (0 : E) y z = InnerProductGeometry.angle y z := by
  simp [kleinCornerAngle_def, kleinAngleCos_def, InnerProductGeometry.angle]

/-- Expanded rational expression for `kleinAngleSqRatio x y z` in terms of `a = 1 - ‖x‖²` and
Euclidean inner products when `‖x‖ < 1`. -/
theorem kleinAngleSqRatio_eq {x : E} (hx : ‖x‖ < 1) (y z : E) :
    let a := 1 - ‖x‖ ^ 2
    let v := y - x
    let w := z - x
    kleinAngleSqRatio x y z =
      (a * ⟪v, w⟫_ℝ + ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) ^ 2 /
        ((a * ‖v‖ ^ 2 + ⟪x, v⟫_ℝ ^ 2) * (a * ‖w‖ ^ 2 + ⟪x, w⟫_ℝ ^ 2)) := by
  intro a v w
  have ha : a ≠ 0 := (one_sub_norm_sq_pos_of_lt hx).ne'
  rw [kleinAngleSqRatio_def, kleinBallMetric_def, kleinBallMetric_self, kleinBallMetric_self]
  have h1 : ⟪v, w⟫_ℝ / a + ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / a ^ 2 =
      (a * ⟪v, w⟫_ℝ + ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) / a ^ 2 := by field_simp [ha]
  have h2 : ‖v‖ ^ 2 / a + ⟪x, v⟫_ℝ ^ 2 / a ^ 2 = (a * ‖v‖ ^ 2 + ⟪x, v⟫_ℝ ^ 2) / a ^ 2 := by
    field_simp [ha]
  have h3 : ‖w‖ ^ 2 / a + ⟪x, w⟫_ℝ ^ 2 / a ^ 2 = (a * ‖w‖ ^ 2 + ⟪x, w⟫_ℝ ^ 2) / a ^ 2 := by
    field_simp [ha]
  rw [h1, h2, h3]; field_simp [ha]

private lemma kleinBallMetric_sq_le {x : E} (hx : ‖x‖ < 1) (v w : E) :
    kleinBallMetric x v w ^ 2 ≤ kleinBallMetric x v v * kleinBallMetric x w w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [kleinBallMetric_def]
  have hww_pos : 0 < kleinBallMetric x w w := kleinBallMetric_pos hx hw
  let t : ℝ := -kleinBallMetric x v w / kleinBallMetric x w w
  have hnn : 0 ≤ kleinBallMetric x (v + t • w) (v + t • w) :=
    kleinBallMetric_self_nonneg hx (v + t • w)
  have hadd_l : ∀ a b c : E, kleinBallMetric x (a + b) c =
      kleinBallMetric x a c + kleinBallMetric x b c := fun a b c ↦ by
    rw [kleinBallMetric_def, kleinBallMetric_def, kleinBallMetric_def,
      inner_add_left, inner_add_right]
    ring
  have hadd_r : ∀ a b c : E, kleinBallMetric x a (b + c) =
      kleinBallMetric x a b + kleinBallMetric x a c := fun a b c ↦ by
    rw [kleinBallMetric_symm, hadd_l, kleinBallMetric_symm x b a, kleinBallMetric_symm x c a]
  have hsmul_l : ∀ (r : ℝ) (a b : E), kleinBallMetric x (r • a) b = r * kleinBallMetric x a b :=
    fun r a b ↦ by
      simp only [kleinBallMetric_def, real_inner_smul_left, real_inner_smul_right]; ring
  have hsmul_r : ∀ (r : ℝ) (a b : E), kleinBallMetric x a (r • b) = r * kleinBallMetric x a b :=
    fun r a b ↦ by
      rw [kleinBallMetric_symm, hsmul_l, kleinBallMetric_symm]
  have hexp : kleinBallMetric x (v + t • w) (v + t • w) =
      kleinBallMetric x v v + 2 * t * kleinBallMetric x v w + t ^ 2 * kleinBallMetric x w w := by
    rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l, hsmul_r, kleinBallMetric_symm x w v]
    ring
  rw [hexp] at hnn
  have hmul : (kleinBallMetric x v v + 2 * t * kleinBallMetric x v w +
      t ^ 2 * kleinBallMetric x w w) * kleinBallMetric x w w =
      kleinBallMetric x v v * kleinBallMetric x w w - kleinBallMetric x v w ^ 2 := by
    dsimp only [t]; field_simp [hww_pos.ne']; ring
  nlinarith [mul_nonneg hnn hww_pos.le]

/-- For `‖x‖ < 1`, `|kleinAngleCos x y z| ≤ 1` for all `y, z : E`. -/
theorem abs_kleinAngleCos_le_one {x : E} (hx : ‖x‖ < 1) (y z : E) :
    |kleinAngleCos x y z| ≤ 1 := by
  refine (sq_le_one_iff_abs_le_one _).mp ?_
  rcases eq_or_ne y x with rfl | hy
  · simp [kleinAngleCos_def]
  rcases eq_or_ne z x with rfl | hz
  · simp [kleinAngleCos_def]
  have hy' : y - x ≠ 0 := sub_ne_zero.mpr hy
  have hz' : z - x ≠ 0 := sub_ne_zero.mpr hz
  have hden_pos : 0 < kleinBallNorm x (y - x) ^ 2 * kleinBallNorm x (z - x) ^ 2 :=
    mul_pos (sq_pos_of_pos (kleinBallNorm_pos hx hy')) (sq_pos_of_pos (kleinBallNorm_pos hx hz'))
  rw [kleinAngleCos_def, div_pow, mul_pow, div_le_one hden_pos,
    sq_kleinBallNorm hx (y - x), sq_kleinBallNorm hx (z - x)]
  exact kleinBallMetric_sq_le hx (y - x) (z - x)

/-- `kleinCornerAngle x y z` always lies in `[0, π]`. -/
theorem kleinCornerAngle_mem_Icc (x y z : E) :
    kleinCornerAngle x y z ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- For `‖x‖ < 1`, `Real.cos (kleinCornerAngle x y z) = kleinAngleCos x y z`. -/
@[simp, grind =]
theorem cos_kleinCornerAngle {x : E} (hx : ‖x‖ < 1) (y z : E) :
    Real.cos (kleinCornerAngle x y z) = kleinAngleCos x y z := by
  have habs := abs_le.mp (abs_kleinAngleCos_le_one hx y z)
  exact Real.cos_arccos habs.1 habs.2

/-- Relation between `kleinAngleCos x y z ^ 2` and `kleinAngleSqRatio x y z` for `‖x‖ < 1`. -/
theorem sq_kleinAngleCos {x : E} (hx : ‖x‖ < 1) (y z : E) :
    kleinAngleCos x y z ^ 2 = kleinAngleSqRatio x y z := by
  rw [kleinAngleCos_def, kleinAngleSqRatio_def, div_pow, mul_pow,
    sq_kleinBallNorm hx (y - x), sq_kleinBallNorm hx (z - x)]

private lemma lorentzForm_tangentProjection_kleinLift (u v w : KleinBall E) :
    lorentzForm
        (Hyperboloid.tangentProjection (hyperboloidToKlein.symm u).toHyperboloid
          (hyperboloidToKlein.symm v).toHyperboloid : ℝ × E)
        (Hyperboloid.tangentProjection (hyperboloidToKlein.symm u).toHyperboloid
          (hyperboloidToKlein.symm w).toHyperboloid) =
      ((1 - ‖u.toBall.1‖ ^ 2) / Real.sqrt ((1 - ‖v.toBall.1‖ ^ 2) * (1 - ‖w.toBall.1‖ ^ 2))) *
        kleinBallMetric u.toBall.1 (v.toBall.1 - u.toBall.1) (w.toBall.1 - u.toBall.1) := by
  let x := u.toBall.1; let y := v.toBall.1; let z := w.toBall.1
  have hx := u.one_sub_norm_sq_pos; have hy := v.one_sub_norm_sq_pos
  have hz := w.one_sub_norm_sq_pos
  have hsx : Real.sqrt (1 - ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsy : Real.sqrt (1 - ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsz : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [Hyperboloid.lorentzForm_tangentProjection_eq_cosh]
  have hPQ : Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm u).toHyperboloid
      (hyperboloidToKlein.symm v).toHyperboloid) =
      (1 - ⟪x, y⟫_ℝ) / (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq, KleinBall.cosh_dist,
      Real.sqrt_mul hx.le]
  have hPR : Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm u).toHyperboloid
      (hyperboloidToKlein.symm w).toHyperboloid) =
      (1 - ⟪x, z⟫_ℝ) / (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2)) := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq, KleinBall.cosh_dist,
      Real.sqrt_mul hx.le]
  have hQR : Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm v).toHyperboloid
      (hyperboloidToKlein.symm w).toHyperboloid) =
      (1 - ⟪y, z⟫_ℝ) / (Real.sqrt (1 - ‖y‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2)) := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq, KleinBall.cosh_dist,
      Real.sqrt_mul hy.le]
  rw [hPQ, hPR, hQR, Real.sqrt_mul hy.le, kleinBallMetric_def]
  have hinner_vw : ⟪y - x, z - x⟫_ℝ = ⟪y, z⟫_ℝ - ⟪y, x⟫_ℝ - (⟪x, z⟫_ℝ - ⟪x, x⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have hinner_xv : ⟪x, y - x⟫_ℝ = ⟪x, y⟫_ℝ - ⟪x, x⟫_ℝ := inner_sub_right _ _ _
  have hinner_xw : ⟪x, z - x⟫_ℝ = ⟪x, z⟫_ℝ - ⟪x, x⟫_ℝ := inner_sub_right _ _ _
  change (1 - ⟪x, y⟫_ℝ) / (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) *
        ((1 - ⟪x, z⟫_ℝ) / (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2))) -
      (1 - ⟪y, z⟫_ℝ) / (Real.sqrt (1 - ‖y‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2)) =
    (1 - ‖x‖ ^ 2) / (Real.sqrt (1 - ‖y‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2)) *
      (⟪y - x, z - x⟫_ℝ / (1 - ‖x‖ ^ 2) +
        ⟪x, y - x⟫_ℝ * ⟪x, z - x⟫_ℝ / (1 - ‖x‖ ^ 2) ^ 2)
  rw [hinner_vw, hinner_xv, hinner_xw, real_inner_self_eq_norm_sq, real_inner_comm y x]
  have hsqx : Real.sqrt (1 - ‖x‖ ^ 2) ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt hx.le
  have h1x_ne : 1 - ‖x‖ ^ 2 ≠ 0 := hx.ne'
  field_simp [hsx, hsy, hsz, h1x_ne]; rw [hsqx]; ring

private lemma sinh_dist_kleinLift_eq (u v : KleinBall E) :
    Real.sinh (Hyperboloid.hyperboloidDist
        (hyperboloidToKlein.symm u).toHyperboloid
        (hyperboloidToKlein.symm v).toHyperboloid) =
      Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1) := by
  let P := (hyperboloidToKlein.symm u).toHyperboloid
  let Q := (hyperboloidToKlein.symm v).toHyperboloid
  have hu_pos := u.one_sub_norm_sq_pos; have hv_pos := v.one_sub_norm_sq_pos
  have hsh_nn : 0 ≤ Real.sinh (Hyperboloid.hyperboloidDist P Q) :=
    Real.sinh_nonneg_iff.mpr (Hyperboloid.hyperboloidDist_nonneg P Q)
  have hsq := Hyperboloid.lorentzForm_tangentProjection_self_eq_sinh_sq P Q
  have hlt := lorentzForm_tangentProjection_kleinLift u v v
  have h1 : Real.sinh (Hyperboloid.hyperboloidDist P Q) ^ 2 =
      ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1) ^ 2 := by
    rw [← hsq, hlt, sq_kleinBallNorm u.norm_lt_one (v.toBall.1 - u.toBall.1),
      ← sq (1 - ‖v.toBall.1‖ ^ 2), Real.sqrt_sq hv_pos.le]
  have h2 : (Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
      kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1)) ^ 2 =
      ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hu_pos hv_pos).le]
  exact (sq_eq_sq₀ hsh_nn (mul_nonneg (Real.sqrt_nonneg _)
    (kleinBallNorm_nonneg _ _))).mp (h1.trans h2.symm)

/-- **Exact hyperboloid angle cosine bridge**: for `u v w : KleinBall E`, the Beltrami–Klein corner
cosine `kleinAngleCos u.toBall.1 v.toBall.1 w.toBall.1` equals the intrinsic hyperboloid cosine
`Hyperboloid.hyperboloidCosAngle` of their lifts under `hyperboloidToKlein.symm`. -/
theorem kleinAngleCos_eq_hyperboloidCosAngle (u v w : KleinBall E) :
    kleinAngleCos u.toBall.1 v.toBall.1 w.toBall.1 =
      Hyperboloid.hyperboloidCosAngle
        (hyperboloidToKlein.symm u).toHyperboloid
        (hyperboloidToKlein.symm v).toHyperboloid
        (hyperboloidToKlein.symm w).toHyperboloid := by
  have hu_pos := u.one_sub_norm_sq_pos; have hv_pos := v.one_sub_norm_sq_pos
  have hw_pos := w.one_sub_norm_sq_pos
  have hnum := lorentzForm_tangentProjection_kleinLift u v w
  have hden_v := sinh_dist_kleinLift_eq u v; have hden_w := sinh_dist_kleinLift_eq u w
  have hscale :
      Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖w.toBall.1‖ ^ 2)) =
        (1 - ‖u.toBall.1‖ ^ 2) / Real.sqrt ((1 - ‖v.toBall.1‖ ^ 2) * (1 - ‖w.toBall.1‖ ^ 2)) := by
    rw [← Real.sqrt_mul (div_pos hu_pos hv_pos).le, div_mul_div_comm, ← sq,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hu_pos.le]
  have hscale_ne :
      (1 - ‖u.toBall.1‖ ^ 2) /
        Real.sqrt ((1 - ‖v.toBall.1‖ ^ 2) * (1 - ‖w.toBall.1‖ ^ 2)) ≠ 0 := by positivity
  rw [Hyperboloid.hyperboloidCosAngle_def, hnum, hden_v, hden_w]
  rw [show (Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1)) *
      (Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖w.toBall.1‖ ^ 2)) *
        kleinBallNorm u.toBall.1 (w.toBall.1 - u.toBall.1)) =
      (Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖v.toBall.1‖ ^ 2)) *
        Real.sqrt ((1 - ‖u.toBall.1‖ ^ 2) / (1 - ‖w.toBall.1‖ ^ 2))) *
      (kleinBallNorm u.toBall.1 (v.toBall.1 - u.toBall.1) *
        kleinBallNorm u.toBall.1 (w.toBall.1 - u.toBall.1)) by ring,
    hscale, mul_div_mul_left _ _ hscale_ne, kleinAngleCos_def]

/-- **Exact hyperboloid corner angle bridge**: for `u v w : KleinBall E`, the Beltrami–Klein
corner angle `kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1` equals the intrinsic hyperboloid
angle `Hyperboloid.hyperboloidAngle` of their lifts under `hyperboloidToKlein.symm`. -/
theorem kleinCornerAngle_eq_hyperboloidAngle (u v w : KleinBall E) :
    kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1 =
      Hyperboloid.hyperboloidAngle
        (hyperboloidToKlein.symm u).toHyperboloid
        (hyperboloidToKlein.symm v).toHyperboloid
        (hyperboloidToKlein.symm w).toHyperboloid := by
  rw [kleinCornerAngle_def, Hyperboloid.hyperboloidAngle_def,
    kleinAngleCos_eq_hyperboloidCosAngle]

/-- **Beltrami–Klein First Law of Cosines**: for `u v w : KleinBall E` with `v ≠ u` and `w ≠ u`,
`Real.cos (kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1) =
  (Real.cosh (dist u v) * Real.cosh (dist u w) - Real.cosh (dist v w)) /
    (Real.sinh (dist u v) * Real.sinh (dist u w))`. -/
theorem cos_kleinCornerAngle_eq_cosh {u v w : KleinBall E} (hv : v ≠ u) (hw : w ≠ u) :
    Real.cos (kleinCornerAngle u.toBall.1 v.toBall.1 w.toBall.1) =
      (Real.cosh (dist u v) * Real.cosh (dist u w) - Real.cosh (dist v w)) /
        (Real.sinh (dist u v) * Real.sinh (dist u w)) := by
  have huv_d : dist u v =
      Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm u).toHyperboloid
        (hyperboloidToKlein.symm v).toHyperboloid := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq]
  have huw_d : dist u w =
      Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm u).toHyperboloid
        (hyperboloidToKlein.symm w).toHyperboloid := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq]
  have hvw_d : dist v w =
      Hyperboloid.hyperboloidDist (hyperboloidToKlein.symm v).toHyperboloid
        (hyperboloidToKlein.symm w).toHyperboloid := by
    rw [← HyperboloidSpace.dist_eq, hyperboloidToKlein.symm.isometry.dist_eq]
  have hsh_uv : Real.sinh (dist u v) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (dist_pos.mpr hv.symm)).ne'
  have hsh_uw : Real.sinh (dist u w) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (dist_pos.mpr hw.symm)).ne'
  have hlaw := Hyperboloid.cosh_hyperboloidDist_eq_first_law_of_cosines
    (hyperboloidToKlein.symm u).toHyperboloid
    (hyperboloidToKlein.symm v).toHyperboloid
    (hyperboloidToKlein.symm w).toHyperboloid
  rw [← kleinCornerAngle_eq_hyperboloidAngle, ← huv_d, ← huw_d, ← hvw_d] at hlaw
  rw [eq_div_iff (mul_ne_zero hsh_uv hsh_uw)]; linarith

end KleinCornerAngle

end BeltramiKlein
