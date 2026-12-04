module

public import PaperLib.Topology.SurfaceMappingClass.PlanarThreeHole
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint

/-!
# Rectangular `ℓ^∞` Planar Model

Provides the axis-aligned rectangular planar model in `ℂ` used to build exact piecewise-linear
ribbon neighborhoods around pairs of intersecting geodesics:
- `infNorm` (`max |z.re| |z.im|`) and radial homeomorphism `squareToDiskHomeo`;
- `rectAffine`, `rectBoundary`, `rectOpen`, `rectClosed`;
- Jordan-curve, `jordanInside`, `filledHull`, enclosure, and disjointness characterizations.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti Topology

namespace TopologicalSpace

section RectModel

/-- The `ℓ^∞` norm `max |z.re| |z.im|` on `ℂ`. -/
def infNorm (z : ℂ) : ℝ := max |z.re| |z.im|

@[simp] theorem infNorm_zero : infNorm 0 = 0 := by
  simp [infNorm]

@[simp] theorem infNorm_neg (z : ℂ) : infNorm (-z) = infNorm z := by
  simp [infNorm]

theorem infNorm_nonneg (z : ℂ) : 0 ≤ infNorm z :=
  le_max_of_le_left (abs_nonneg _)

theorem infNorm_eq_zero {z : ℂ} : infNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : |z.re| = 0 := le_antisymm (le_trans (le_max_left _ _) h.le) (abs_nonneg _)
    have him : |z.im| = 0 := le_antisymm (le_trans (le_max_right _ _) h.le) (abs_nonneg _)
    exact Complex.ext (abs_eq_zero.mp hre) (abs_eq_zero.mp him)
  · rintro rfl; exact infNorm_zero

theorem infNorm_pos {z : ℂ} (hz : z ≠ 0) : 0 < infNorm z :=
  lt_of_le_of_ne (infNorm_nonneg z) (fun h ↦ hz (infNorm_eq_zero.mp h.symm))

theorem infNorm_smul_real (t : ℝ) (z : ℂ) : infNorm (t • z) = |t| * infNorm z := by
  simp only [infNorm, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg t)).symm

theorem infNorm_le_norm (z : ℂ) : infNorm z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem norm_le_sqrt_two_mul_infNorm (z : ℂ) : ‖z‖ ≤ Real.sqrt 2 * infNorm z := by
  have h1 : |z.re| ≤ infNorm z := le_max_left _ _
  have h2 : |z.im| ≤ infNorm z := le_max_right _ _
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * infNorm z) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hre : z.re * z.re ≤ infNorm z ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have him : z.im * z.im ≤ infNorm z ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  have hnn : 0 ≤ Real.sqrt 2 * infNorm z := mul_nonneg (Real.sqrt_nonneg _) (infNorm_nonneg z)
  nlinarith [norm_nonneg z]

theorem continuous_infNorm : Continuous infNorm :=
  (continuous_abs.comp Complex.continuous_re).max (continuous_abs.comp Complex.continuous_im)

/-- Radial homeomorphism `ℂ ≃ₜ ℂ` sending the `ℓ^∞` unit square onto the Euclidean unit
circle with `‖squareToDiskHomeo z‖ = infNorm z`. -/
def squareToDiskHomeo : ℂ ≃ₜ ℂ where
  toFun z := if z = 0 then 0 else (infNorm z / ‖z‖) • z
  invFun w := if w = 0 then 0 else (‖w‖ / infNorm w) • w
  left_inv z := by
    by_cases hz : z = 0
    · simp [hz]
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hiz : infNorm z ≠ 0 := (infNorm_pos hz).ne'
      have hsc_pos : 0 < infNorm z / ‖z‖ := div_pos (infNorm_pos hz) (norm_pos_iff.mpr hz)
      have hw : (infNorm z / ‖z‖) • z ≠ 0 := smul_ne_zero hsc_pos.ne' hz
      have hnw : ‖(infNorm z / ‖z‖) • z‖ = infNorm z := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos, div_mul_cancel₀ _ hnz]
      have hiw : infNorm ((infNorm z / ‖z‖) • z) = (infNorm z / ‖z‖) * infNorm z := by
        rw [infNorm_smul_real, abs_of_pos hsc_pos]
      simp only [hz, ↓reduceIte, hw, hnw, hiw, smul_smul]
      have hmul : infNorm z / (infNorm z / ‖z‖ * infNorm z) * (infNorm z / ‖z‖) = 1 := by
        field_simp [hnz, hiz]
      rw [hmul, one_smul]
  right_inv w := by
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hiw : infNorm w ≠ 0 := (infNorm_pos hw).ne'
      have hsc_pos : 0 < ‖w‖ / infNorm w := div_pos (norm_pos_iff.mpr hw) (infNorm_pos hw)
      have hz : (‖w‖ / infNorm w) • w ≠ 0 := smul_ne_zero hsc_pos.ne' hw
      have hiz : infNorm ((‖w‖ / infNorm w) • w) = ‖w‖ := by
        rw [infNorm_smul_real, abs_of_pos hsc_pos, div_mul_cancel₀ _ hiw]
      have hnz : ‖(‖w‖ / infNorm w) • w‖ = (‖w‖ / infNorm w) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
      simp only [hw, ↓reduceIte, hz, hiz, hnz, smul_smul]
      have hmul : ‖w‖ / (‖w‖ / infNorm w * ‖w‖) * (‖w‖ / infNorm w) = 1 := by
        field_simp [hnw, hiw]
      rw [hmul, one_smul]
  continuous_toFun := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun z hz ↦ ?_⟩
      simp only [↓reduceIte]
      rw [dist_zero_right] at hz ⊢
      by_cases h : z = 0
      · simp [h, hε]
      · simp only [h, ↓reduceIte]
        have hsc : 0 < infNorm z / ‖z‖ := div_pos (infNorm_pos h) (norm_pos_iff.mpr h)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
        exact (infNorm_le_norm z).trans_lt hz
    · have hcont : ContinuousAt (fun z : ℂ ↦ (infNorm z / ‖z‖) • z) z₀ :=
        ((continuous_infNorm.continuousAt.div continuous_norm.continuousAt
          (norm_ne_zero_iff.mpr hz₀)).smul continuousAt_id)
      refine hcont.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz₀) fun z hz ↦ ?_)
      have hne : z ≠ 0 := hz
      simp [hne]
  continuous_invFun := continuous_iff_continuousAt.mpr fun w₀ ↦ by
    by_cases hw₀ : w₀ = 0
    · subst hw₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨ε / Real.sqrt 2, div_pos hε hsq2, fun w hw ↦ ?_⟩
      simp only [↓reduceIte]
      rw [dist_zero_right] at hw ⊢
      by_cases h : w = 0
      · simp [h, hε]
      · simp only [h, ↓reduceIte]
        have hsc : 0 < ‖w‖ / infNorm w := div_pos (norm_pos_iff.mpr h) (infNorm_pos h)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc]
        have hrat : ‖w‖ / infNorm w ≤ Real.sqrt 2 :=
          (div_le_iff₀ (infNorm_pos h)).mpr (norm_le_sqrt_two_mul_infNorm w)
        calc ‖w‖ / infNorm w * ‖w‖ ≤ Real.sqrt 2 * ‖w‖ :=
              mul_le_mul_of_nonneg_right hrat (norm_nonneg w)
          _ < Real.sqrt 2 * (ε / Real.sqrt 2) := mul_lt_mul_of_pos_left hw hsq2
          _ = ε := mul_div_cancel₀ ε hsq2.ne'
    · have hcont : ContinuousAt (fun w : ℂ ↦ (‖w‖ / infNorm w) • w) w₀ :=
        ((continuous_norm.continuousAt.div continuous_infNorm.continuousAt
          (infNorm_pos hw₀).ne').smul continuousAt_id)
      refine hcont.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hw₀) fun w hw ↦ ?_)
      have hne : w ≠ 0 := hw
      simp [hne]

@[simp] theorem squareToDiskHomeo_zero : squareToDiskHomeo 0 = 0 := by
  simp [squareToDiskHomeo]

@[simp] theorem norm_squareToDiskHomeo (z : ℂ) : ‖squareToDiskHomeo z‖ = infNorm z := by
  by_cases hz : z = 0
  · simp [hz]
  · change ‖if z = 0 then (0 : ℂ) else (infNorm z / ‖z‖) • z‖ = infNorm z
    simp only [hz, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hsc : 0 < infNorm z / ‖z‖ := div_pos (infNorm_pos hz) (norm_pos_iff.mpr hz)
    rw [abs_of_pos hsc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- Axis-aligned affine homeomorphism sending the unit square to the rectangle centered at `c`
with half-widths `a > 0`, `b > 0`. -/
def rectAffine (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ℂ ≃ₜ ℂ where
  toFun z := ⟨c.re + a * z.re, c.im + b * z.im⟩
  invFun w := ⟨(w.re - c.re) / a, (w.im - c.im) / b⟩
  left_inv z := by
    apply Complex.ext
    · change (c.re + a * z.re - c.re) / a = z.re; field_simp [ha.ne']; ring
    · change (c.im + b * z.im - c.im) / b = z.im; field_simp [hb.ne']; ring
  right_inv w := by
    apply Complex.ext
    · change c.re + a * ((w.re - c.re) / a) = w.re; field_simp [ha.ne']; ring
    · change c.im + b * ((w.im - c.im) / b) = w.im; field_simp [hb.ne']; ring
  continuous_toFun :=
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp
      ((continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
        (continuous_const.add (continuous_const.mul Complex.continuous_im)))
  continuous_invFun :=
    Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp
      (((Complex.continuous_re.sub continuous_const).div_const a).prodMk
        ((Complex.continuous_im.sub continuous_const).div_const b))

@[simp] theorem rectAffine_apply_re (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (rectAffine c ha hb z).re = c.re + a * z.re := rfl

@[simp] theorem rectAffine_apply_im (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (rectAffine c ha hb z).im = c.im + b * z.im := rfl

@[simp] theorem rectAffine_symm_re (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((rectAffine c ha hb).symm w).re = (w.re - c.re) / a := rfl

@[simp] theorem rectAffine_symm_im (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((rectAffine c ha hb).symm w).im = (w.im - c.im) / b := rfl

/-- Boundary of the axis-aligned rectangle centered at `c` with half-widths `a, b`. -/
def rectBoundary (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | max (|z.re - c.re| / a) (|z.im - c.im| / b) = 1}

/-- Open axis-aligned rectangle centered at `c` with half-widths `a, b`. -/
def rectOpen (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - c.re| < a ∧ |z.im - c.im| < b}

/-- Closed axis-aligned rectangle centered at `c` with half-widths `a, b`. -/
def rectClosed (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - c.re| ≤ a ∧ |z.im - c.im| ≤ b}

private def rectToDiskHomeo (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ℂ ≃ₜ ℂ :=
  (rectAffine c ha hb).symm.trans squareToDiskHomeo

private theorem norm_rectToDiskHomeo (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ‖rectToDiskHomeo c ha hb z‖ = max (|z.re - c.re| / a) (|z.im - c.im| / b) := by
  dsimp only [rectToDiskHomeo]
  rw [Homeomorph.trans_apply, norm_squareToDiskHomeo]
  simp only [infNorm, rectAffine_symm_re, rectAffine_symm_im, abs_div, abs_of_pos ha, abs_of_pos hb]

private theorem preimage_sphere_rectToDiskHomeo (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectToDiskHomeo c ha hb ⁻¹' Metric.sphere (0 : ℂ) 1 = rectBoundary c a b := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right, norm_rectToDiskHomeo]
  rfl

private theorem preimage_ball_rectToDiskHomeo (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectToDiskHomeo c ha hb ⁻¹' Metric.ball (0 : ℂ) 1 = rectOpen c a b := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_rectToDiskHomeo, max_lt_iff,
    div_lt_one ha, div_lt_one hb]
  rfl

private theorem preimage_closedBall_rectToDiskHomeo (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    rectToDiskHomeo c ha hb ⁻¹' Metric.closedBall (0 : ℂ) 1 = rectClosed c a b := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_rectToDiskHomeo,
    max_le_iff, div_le_one ha, div_le_one hb]
  rfl

theorem isOpen_rectOpen (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpen (rectOpen c a b) := by
  rw [← preimage_ball_rectToDiskHomeo c ha hb]
  exact Metric.isOpen_ball.preimage (rectToDiskHomeo c ha hb).continuous

theorem isClosed_rectClosed (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsClosed (rectClosed c a b) := by
  rw [← preimage_closedBall_rectToDiskHomeo c ha hb]
  exact Metric.isClosed_closedBall.preimage (rectToDiskHomeo c ha hb).continuous

theorem isBounded_rectOpen (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (rectOpen c a b) := by
  refine (Metric.isBounded_ball (x := c) (r := 2 * (a + b) + 1)).subset fun z hz ↦ ?_
  rw [Metric.mem_ball, Complex.dist_eq]
  have h1 : ‖z - c‖ ≤ Real.sqrt 2 * infNorm (z - c) := norm_le_sqrt_two_mul_infNorm (z - c)
  have h2 : infNorm (z - c) ≤ max a b := by
    simp only [infNorm, Complex.sub_re, Complex.sub_im]
    exact max_le_max hz.1.le hz.2.le
  have hsq : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hmax : max a b ≤ a + b := max_le (by linarith) (by linarith)
  have hinf_nn : 0 ≤ infNorm (z - c) := infNorm_nonneg _
  nlinarith

theorem closure_rectOpen (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closure (rectOpen c a b) = rectClosed c a b := by
  rw [← preimage_ball_rectToDiskHomeo c ha hb, ← preimage_closedBall_rectToDiskHomeo c ha hb,
    ← (rectToDiskHomeo c ha hb).preimage_closure, closure_ball (0 : ℂ) one_ne_zero]

theorem frontier_rectOpen (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frontier (rectOpen c a b) = rectBoundary c a b := by
  rw [← preimage_ball_rectToDiskHomeo c ha hb, ← preimage_sphere_rectToDiskHomeo c ha hb,
    ← (rectToDiskHomeo c ha hb).preimage_frontier, frontier_ball (0 : ℂ) one_ne_zero]

theorem isJordanCurve_rectBoundary (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsJordanCurve (rectBoundary c a b) := by
  let e := rectToDiskHomeo c ha hb
  have hpre : e ⁻¹' Metric.sphere (0 : ℂ) 1 = rectBoundary c a b :=
    preimage_sphere_rectToDiskHomeo c ha hb
  let eB : rectBoundary c a b ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨e z.1, (Set.ext_iff.mp hpre z.1).mpr z.2⟩
      invFun := fun u ↦ ⟨e.symm u.1, by
        rw [← hpre, Set.mem_preimage, e.apply_symm_apply]; exact u.2⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk (fun z ↦
        (Set.ext_iff.mp hpre z.1).mpr z.2)
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u ↦ by
        dsimp only [Function.comp_apply]
        rw [← hpre, Set.mem_preimage, e.apply_symm_apply]; exact u.2) }
  rw [isJordanCurve_iff]
  exact ⟨eB.trans sphereZeroOneHomeoCircle⟩

theorem jordanInside_rectBoundary (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jordanInside (rectBoundary c a b) = rectOpen c a b := by
  let e := (rectToDiskHomeo c ha hb).symm
  have hB : rectBoundary c a b = e '' Metric.sphere (0 : ℂ) 1 := by
    rw [← preimage_sphere_rectToDiskHomeo c ha hb, e.image_eq_preimage_symm]; rfl
  have hO : rectOpen c a b = e '' Metric.ball (0 : ℂ) 1 := by
    rw [← preimage_ball_rectToDiskHomeo c ha hb, e.image_eq_preimage_symm]; rfl
  rw [hB, hO, ← image_jordanInside_homeomorph e (Metric.sphere (0 : ℂ) 1),
    jordanInside_sphere 0 zero_le_one]

theorem filledHull_rectBoundary (c : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    filledHull (rectBoundary c a b) = rectClosed c a b := by
  have h1 : filledHull (rectBoundary c a b) =
      jordanInside (rectBoundary c a b) ∪ rectBoundary c a b := by
    ext z; simp only [Set.mem_union, mem_jordanInside_iff]
    constructor
    · intro hz
      by_cases h : z ∈ rectBoundary c a b
      · exact Or.inr h
      · exact Or.inl ⟨hz, h⟩
    · exact fun h ↦ h.elim And.left (fun hb ↦ subset_filledHull hb)
  rw [h1, jordanInside_rectBoundary c ha hb, ← preimage_ball_rectToDiskHomeo c ha hb,
    ← preimage_sphere_rectToDiskHomeo c ha hb, ← preimage_closedBall_rectToDiskHomeo c ha hb,
    ← Set.preimage_union, ball_union_sphere]

theorem jordanStrictlyEncloses_rectBoundary {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hsub : rectBoundary c₁ a₁ b₁ ⊆ rectOpen c₂ a₂ b₂) :
    JordanStrictlyEncloses (rectBoundary c₁ a₁ b₁) (rectBoundary c₂ a₂ b₂) := by
  rw [jordanStrictlyEncloses_iff, jordanInside_rectBoundary c₂ ha₂ hb₂]
  exact hsub

theorem rectBoundary_subset_rectOpen {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hx : |c₁.re - c₂.re| + a₁ < a₂) (hy : |c₁.im - c₂.im| + b₁ < b₂) :
    rectBoundary c₁ a₁ b₁ ⊆ rectOpen c₂ a₂ b₂ := fun z hz ↦ by
  have hle : max (|z.re - c₁.re| / a₁) (|z.im - c₁.im| / b₁) ≤ 1 := le_of_eq hz
  have h1 : |z.re - c₁.re| ≤ a₁ := (div_le_one ha₁).mp (le_trans (le_max_left _ _) hle)
  have h2 : |z.im - c₁.im| ≤ b₁ := (div_le_one hb₁).mp (le_trans (le_max_right _ _) hle)
  refine ⟨?_, ?_⟩
  · calc |z.re - c₂.re| = |(z.re - c₁.re) + (c₁.re - c₂.re)| := by ring_nf
      _ ≤ |z.re - c₁.re| + |c₁.re - c₂.re| := abs_add_le _ _
      _ < a₂ := by linarith
  · calc |z.im - c₂.im| = |(z.im - c₁.im) + (c₁.im - c₂.im)| := by ring_nf
      _ ≤ |z.im - c₁.im| + |c₁.im - c₂.im| := abs_add_le _ _
      _ < b₂ := by linarith

theorem rectClosed_disjoint_of_re_sep {c₁ c₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hsep : a₁ + a₂ < |c₁.re - c₂.re|) :
    Disjoint (rectClosed c₁ a₁ b₁) (rectClosed c₂ a₂ b₂) :=
  Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    have htri : |c₁.re - c₂.re| ≤ |z.re - c₁.re| + |z.re - c₂.re| := by
      calc |c₁.re - c₂.re| = |(c₁.re - z.re) + (z.re - c₂.re)| := by ring_nf
        _ ≤ |c₁.re - z.re| + |z.re - c₂.re| := abs_add_le _ _
        _ = |z.re - c₁.re| + |z.re - c₂.re| := by rw [abs_sub_comm]
    linarith [hz₁.1, hz₂.1]

/-- A continuous bijection from an open subset `U ⊆ X` onto an open subset `V ⊆ Y` (`T2Space Y`)
is an open embedding whenever every point of `V` has an open neighborhood `W ⊆ V` contained in the
image of a compact subset `K ⊆ U`. -/
theorem isOpenEmbedding_domRestrict_of_compact_cover {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {U : Set X} {V : Set Y} {f : X → Y}
    (hcont : ContinuousOn f U) (hinj : Set.InjOn f U) (himg : f '' U = V)
    (hcov : ∀ y ∈ V, ∃ K W, IsCompact K ∧ K ⊆ U ∧ IsOpen W ∧ y ∈ W ∧ W ⊆ f '' K) :
    Topology.IsOpenEmbedding (U.domRestrict f) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hcont.domRestrict (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) ?_
  intro S hS
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨a, haS, rfl⟩
  have hyV : f a.1 ∈ V := himg ▸ ⟨a.1, a.2, rfl⟩
  obtain ⟨K, W, hKcomp, hKU, hWopen, hyW, hWsub⟩ := hcov (f a.1) hyV
  obtain ⟨O, hOopen, hOS⟩ := isOpen_induced_iff.mp hS
  have hKO_comp : IsCompact (K \ O) := hKcomp.diff hOopen
  have hKO_cl : IsClosed (f '' (K \ O)) :=
    (hKO_comp.image_of_continuousOn (hcont.mono (Set.sdiff_subset.trans hKU))).isClosed
  refine ⟨W \ f '' (K \ O), ?_, hWopen.sdiff hKO_cl, hyW, ?_⟩
  · rintro z ⟨hzW, hzn⟩
    obtain ⟨x, hxK, rfl⟩ := hWsub hzW
    have hxO : x ∈ O := by_contra fun hxno ↦ hzn ⟨x, ⟨hxK, hxno⟩, rfl⟩
    have hxS : (⟨x, hKU hxK⟩ : U) ∈ S := by rw [← hOS]; exact hxO
    exact ⟨⟨x, hKU hxK⟩, hxS, rfl⟩
  · rintro ⟨x, ⟨hxK, hxno⟩, hfx⟩
    have hxa : x = a.1 := hinj (hKU hxK) a.2 hfx
    have haO : a.1 ∈ O := by rw [← hOS] at haS; exact haS
    exact hxno (hxa ▸ haO)

end RectModel

end TopologicalSpace
