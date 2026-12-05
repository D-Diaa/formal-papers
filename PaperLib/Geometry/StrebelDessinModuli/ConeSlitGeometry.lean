module

public import PaperLib.Geometry.StrebelDessinModuli.ConeBloch
public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses

/-!
# Slit-Plane Geometry and Local Developing Map at `∞`

This module provides the geometric and analytic prerequisites for `ConeGlobalDev`:
1. Four separated cone rays `coneRay`, the star-shaped slit plane `slitPlaneOf`, open convex
   half-strips `coneHalfStrip`, `coneHalfStripPos`, `coneHalfStripNeg`, and exterior angular
   sectors `sectorLo`, `sectorHi`.
2. Holomorphic pullback `IsSphericalDevMap.comp_holo` and existence of a local spherical
   developing map `exists_inv_devMap_at_infty` near `∞` when `∞ ∉ g.1.divisor.support`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Slit-Plane, Half-Strip, and Angular Sector Geometry -/

/-- Closed ray starting at `s_i` in unit direction `u_i`: `{s_i + t u_i | t ≥ 0}`. -/
@[expose] def coneRay (s_i u_i : ℂ) : Set ℂ :=
  {z : ℂ | 0 ≤ ((z - s_i) * star u_i).re ∧ ((z - s_i) * star u_i).im = 0}

/-- The slit plane obtained by removing the four closed rays `coneRay (s i) (u i)`. -/
@[expose] def slitPlaneOf (s u : Fin 4 → ℂ) : Set ℂ :=
  (⋃ i : Fin 4, coneRay (s i) (u i))ᶜ

/-- Open convex half-strip of half-width `ε` around the open ray `coneRay s_i u_i \ {s_i}`. -/
@[expose] def coneHalfStrip (s_i u_i : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ((z - s_i) * star u_i).re ∧ |((z - s_i) * star u_i).im| < ε}

/-- Upper open half of `coneHalfStrip s_i u_i ε`. -/
@[expose] def coneHalfStripPos (s_i u_i : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ((z - s_i) * star u_i).re ∧
    0 < ((z - s_i) * star u_i).im ∧ ((z - s_i) * star u_i).im < ε}

/-- Lower open half of `coneHalfStrip s_i u_i ε`. -/
@[expose] def coneHalfStripNeg (s_i u_i : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ((z - s_i) * star u_i).re ∧
    -ε < ((z - s_i) * star u_i).im ∧ ((z - s_i) * star u_i).im < 0}

/-- Lower angular endpoint of the `k`-th exterior sector between the four rays. -/
@[expose] def sectorLo (θ : Fin 4 → ℝ) (k : Fin 4) : ℝ := θ k

/-- Upper angular endpoint of the `k`-th exterior sector between the four rays. -/
@[expose] def sectorHi (θ : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => θ 1
  | 1 => θ 2
  | 2 => θ 3
  | 3 => θ 0 + 2 * Real.pi

@[simp] lemma self_mem_coneRay (s_i u_i : ℂ) : s_i ∈ coneRay s_i u_i := by
  simp [coneRay]

@[simp] lemma mem_slitPlaneOf_iff {s u : Fin 4 → ℂ} {z : ℂ} :
    z ∈ slitPlaneOf s u ↔ ∀ i : Fin 4, z ∉ coneRay (s i) (u i) := by
  simp [slitPlaneOf]

@[simp] lemma sectorLo_apply (θ : Fin 4 → ℝ) (k : Fin 4) : sectorLo θ k = θ k := rfl

@[simp] lemma sectorHi_0 (θ : Fin 4 → ℝ) : sectorHi θ 0 = θ 1 := rfl

@[simp] lemma sectorHi_1 (θ : Fin 4 → ℝ) : sectorHi θ 1 = θ 2 := rfl

@[simp] lemma sectorHi_2 (θ : Fin 4 → ℝ) : sectorHi θ 2 = θ 3 := rfl

@[simp] lemma sectorHi_3 (θ : Fin 4 → ℝ) : sectorHi θ 3 = θ 0 + 2 * Real.pi := rfl

lemma mem_coneRay_iff {s_i u_i z : ℂ} (hu : ‖u_i‖ = 1) :
    z ∈ coneRay s_i u_i ↔ ∃ t : ℝ, 0 ≤ t ∧ z = s_i + (t : ℂ) * u_i := by
  have huu : u_i * star u_i = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨((z - s_i) * star u_i).re, hre, ?_⟩
    have h1 : (z - s_i) * star u_i = (((z - s_i) * star u_i).re : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    calc z = s_i + (z - s_i) * (u_i * star u_i) := by rw [huu]; ring
      _ = s_i + ((z - s_i) * star u_i) * u_i := by ring
      _ = s_i + (((z - s_i) * star u_i).re : ℂ) * u_i := by
          conv_lhs => rw [h1]
  · rintro ⟨t, ht, rfl⟩
    have h1 : (s_i + (t : ℂ) * u_i - s_i) * star u_i = (t : ℂ) := by
      calc (s_i + (t : ℂ) * u_i - s_i) * star u_i = (t : ℂ) * (u_i * star u_i) := by ring
        _ = (t : ℂ) := by rw [huu, mul_one]
    change 0 ≤ ((s_i + (t : ℂ) * u_i - s_i) * star u_i).re ∧
      ((s_i + (t : ℂ) * u_i - s_i) * star u_i).im = 0
    rw [h1]; exact ⟨ht, Complex.ofReal_im t⟩

lemma isClosed_coneRay (s_i u_i : ℂ) : IsClosed (coneRay s_i u_i) :=
  (isClosed_le continuous_const (Complex.continuous_re.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  (isClosed_eq (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const)

lemma isOpen_slitPlaneOf (s u : Fin 4 → ℂ) : IsOpen (slitPlaneOf s u) :=
  (isClosed_iUnion_of_finite fun i ↦ isClosed_coneRay (s i) (u i)).isOpen_compl

lemma isOpen_coneHalfStrip (s_i u_i : ℂ) (ε : ℝ) : IsOpen (coneHalfStrip s_i u_i ε) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const))) continuous_const)

lemma isOpen_coneHalfStripPos (s_i u_i : ℂ) (ε : ℝ) : IsOpen (coneHalfStripPos s_i u_i ε) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  ((isOpen_lt continuous_const (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  (isOpen_lt (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const))

lemma isOpen_coneHalfStripNeg (s_i u_i : ℂ) (ε : ℝ) : IsOpen (coneHalfStripNeg s_i u_i ε) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  ((isOpen_lt continuous_const (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const))).inter
  (isOpen_lt (Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).mul continuous_const)) continuous_const))

lemma convex_combo_gt {c u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : c < u) (hv : c < v) : c < a * u + b * v := by
  have heq : a * u + b * v - c = a * (u - c) + b * (v - c) := by linear_combination c * hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : 0 < a * (u - c) := mul_pos ha' (sub_pos.mpr hu)
    have h2 : 0 ≤ b * (v - c) := mul_nonneg hb (sub_pos.mpr hv).le
    linarith

lemma convex_combo_lt {c u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < c) (hv : v < c) : a * u + b * v < c := by
  have heq : c - (a * u + b * v) = a * (c - u) + b * (c - v) := by linear_combination -c * hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : 0 < a * (c - u) := mul_pos ha' (sub_pos.mpr hu)
    have h2 : 0 ≤ b * (c - v) := mul_nonneg hb (sub_pos.mpr hv).le
    linarith

lemma affine_star_smul_add {s_i u_i x y : ℂ} {a b : ℝ} (hab : a + b = 1) :
    ((a • x + b • y - s_i) * star u_i) =
      (a : ℂ) * ((x - s_i) * star u_i) + (b : ℂ) * ((y - s_i) * star u_i) := by
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  linear_combination (s_i * star u_i) * habC

private lemma convex_coneStrip_aux (s_i u_i : ℂ) (lo hi : ℝ) :
    Convex ℝ {z : ℂ | 0 < ((z - s_i) * star u_i).re ∧
      lo < ((z - s_i) * star u_i).im ∧ ((z - s_i) * star u_i).im < hi} := by
  intro x hx y hy a b ha hb hab
  have haff := affine_star_smul_add (s_i := s_i) (u_i := u_i) (x := x) (y := y) hab
  have hre : ((a • x + b • y - s_i) * star u_i).re =
      a * ((x - s_i) * star u_i).re + b * ((y - s_i) * star u_i).re := by rw [haff]; simp
  have him : ((a • x + b • y - s_i) * star u_i).im =
      a * ((x - s_i) * star u_i).im + b * ((y - s_i) * star u_i).im := by rw [haff]; simp
  exact ⟨by rw [hre]; exact convex_combo_gt ha hb hab hx.1 hy.1,
    by rw [him]; exact convex_combo_gt ha hb hab hx.2.1 hy.2.1,
    by rw [him]; exact convex_combo_lt ha hb hab hx.2.2 hy.2.2⟩

lemma convex_coneHalfStrip (s_i u_i : ℂ) (ε : ℝ) : Convex ℝ (coneHalfStrip s_i u_i ε) := by
  have heq : coneHalfStrip s_i u_i ε =
      {z : ℂ | 0 < ((z - s_i) * star u_i).re ∧
        -ε < ((z - s_i) * star u_i).im ∧ ((z - s_i) * star u_i).im < ε} := by
    ext z; simp [coneHalfStrip, abs_lt]
  rw [heq]; exact convex_coneStrip_aux s_i u_i (-ε) ε

lemma convex_coneHalfStripPos (s_i u_i : ℂ) (ε : ℝ) : Convex ℝ (coneHalfStripPos s_i u_i ε) :=
  convex_coneStrip_aux s_i u_i 0 ε

lemma convex_coneHalfStripNeg (s_i u_i : ℂ) (ε : ℝ) : Convex ℝ (coneHalfStripNeg s_i u_i ε) :=
  convex_coneStrip_aux s_i u_i (-ε) 0

lemma convex_rect {a b c d : ℝ} :
    Convex ℝ {w : ℂ | a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d} := by
  intro x hx y hy t s ht hs hts
  have hre : (t • x + s • y).re = t * x.re + s * y.re := by simp [Complex.real_smul]
  have him : (t • x + s • y).im = t * x.im + s * y.im := by simp [Complex.real_smul]
  exact ⟨by rw [hre]; exact convex_combo_gt ht hs hts hx.1 hy.1,
    by rw [hre]; exact convex_combo_lt ht hs hts hx.2.1 hy.2.1,
    by rw [him]; exact convex_combo_gt ht hs hts hx.2.2.1 hy.2.2.1,
    by rw [him]; exact convex_combo_lt ht hs hts hx.2.2.2 hy.2.2.2⟩

lemma convex_rightHalfStrip {a c d : ℝ} :
    Convex ℝ {w : ℂ | a < w.re ∧ c < w.im ∧ w.im < d} := by
  intro x hx y hy t s ht hs hts
  have hre : (t • x + s • y).re = t * x.re + s * y.re := by simp [Complex.real_smul]
  have him : (t • x + s • y).im = t * x.im + s * y.im := by simp [Complex.real_smul]
  exact ⟨by rw [hre]; exact convex_combo_gt ht hs hts hx.1 hy.1,
    by rw [him]; exact convex_combo_gt ht hs hts hx.2.1 hy.2.1,
    by rw [him]; exact convex_combo_lt ht hs hts hx.2.2 hy.2.2⟩

lemma convex_leftHalfStrip {b c d : ℝ} :
    Convex ℝ {w : ℂ | w.re < b ∧ c < w.im ∧ w.im < d} := by
  intro x hx y hy t s ht hs hts
  have hre : (t • x + s • y).re = t * x.re + s * y.re := by simp [Complex.real_smul]
  have him : (t • x + s • y).im = t * x.im + s * y.im := by simp [Complex.real_smul]
  exact ⟨by rw [hre]; exact convex_combo_lt ht hs hts hx.1 hy.1,
    by rw [him]; exact convex_combo_gt ht hs hts hx.2.1 hy.2.1,
    by rw [him]; exact convex_combo_lt ht hs hts hx.2.2 hy.2.2⟩

/-- Lower bound on distance between two rays at angles `θ₁, θ₂ ∈ (-π, 0)` with `θ₁ ≠ θ₂`. -/
private lemma dist_rays_ge {z₀ s₁ s₂ : ℂ} {θ₁ θ₂ r₀ : ℝ}
    (hθ₁ : -Real.pi < θ₁ ∧ θ₁ < 0) (hθ₂ : -Real.pi < θ₂ ∧ θ₂ < 0) (hne : θ₁ ≠ θ₂)
    (hs₁ : s₁ - z₀ = (‖s₁ - z₀‖ : ℂ) * Complex.exp ((θ₁ : ℂ) * I))
    (hs₂ : s₂ - z₀ = (‖s₂ - z₀‖ : ℂ) * Complex.exp ((θ₂ : ℂ) * I))
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ ‖s₁ - z₀‖) (hr₂ : r₀ ≤ ‖s₂ - z₀‖)
    {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ coneRay s₁ (Complex.exp ((θ₁ : ℂ) * I)))
    (hz₂ : z₂ ∈ coneRay s₂ (Complex.exp ((θ₂ : ℂ) * I))) :
    r₀ * Real.sqrt (2 * (1 - Real.cos (θ₁ - θ₂))) ≤ ‖z₁ - z₂‖ := by
  have hu₁ : ‖Complex.exp ((θ₁ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₁
  have hu₂ : ‖Complex.exp ((θ₂ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₂
  obtain ⟨t₁, ht₁, rfl⟩ := (mem_coneRay_iff hu₁).mp hz₁
  obtain ⟨t₂, ht₂, rfl⟩ := (mem_coneRay_iff hu₂).mp hz₂
  let R₁ : ℝ := ‖s₁ - z₀‖ + t₁
  let R₂ : ℝ := ‖s₂ - z₀‖ + t₂
  have hR₁ : r₀ ≤ R₁ := by linarith
  have hR₂ : r₀ ≤ R₂ := by linarith
  have hdiff : s₁ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
      (s₂ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I)) =
      ((R₁ : ℂ) * Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) - (R₂ : ℂ)) *
        Complex.exp ((θ₂ : ℂ) * I) := by
    have h1 : s₁ - z₀ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) =
        (R₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) := by
      rw [hs₁]; push_cast [R₁]; ring
    have h2 : s₂ - z₀ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) =
        (R₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) := by
      rw [hs₂]; push_cast [R₂]; ring
    have hexp : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) * Complex.exp ((θ₂ : ℂ) * I) =
        Complex.exp ((θ₁ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc s₁ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
          (s₂ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I))
        = (s₁ - z₀ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I)) -
          (s₂ - z₀ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I)) := by ring
      _ = (R₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) - (R₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) := by
          rw [h1, h2]
      _ = ((R₁ : ℂ) * Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) - (R₂ : ℂ)) *
            Complex.exp ((θ₂ : ℂ) * I) := by rw [sub_mul, mul_assoc, hexp]
  have hnorm_sq : ‖s₁ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
      (s₂ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I))‖ ^ 2 =
      (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos (θ₁ - θ₂)) := by
    rw [hdiff, norm_mul, hu₂, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
      Complex.sub_im, Complex.mul_im, zero_mul, add_zero]
    have hsc := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
    linear_combination R₁ ^ 2 * hsc
  have hcos_lt : Real.cos (θ₁ - θ₂) < 1 := by
    have hlt_pi : |θ₁ - θ₂| < Real.pi := by rw [abs_lt]; constructor <;> linarith
    have hne0 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos_abs : 0 < |θ₁ - θ₂| := abs_pos.mpr hne0
    have hlt_cos := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hpos_abs.le, hlt_pi.le⟩) hpos_abs
    simpa [Real.cos_abs, Real.cos_zero] using hlt_cos
  have hle_sq : (r₀ * Real.sqrt (2 * (1 - Real.cos (θ₁ - θ₂)))) ^ 2 ≤
      ‖s₁ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
        (s₂ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I))‖ ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by linarith [hcos_lt])]
    have hRprod : r₀ ^ 2 ≤ R₁ * R₂ := by nlinarith
    nlinarith [sq_nonneg (R₁ - R₂), hcos_lt]
  nlinarith [norm_nonneg (s₁ + (t₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
      (s₂ + (t₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I))),
    mul_nonneg hr₀.le (Real.sqrt_nonneg (2 * (1 - Real.cos (θ₁ - θ₂))))]

/-- Extract four ordered finite cone points `s : Fin 4 → ℂ`, a generic basepoint `z₀`, strictly
increasing angles `θ i ∈ (-π, 0)`, unit ray directions `u i = exp (θ i * I)`, and a separation
radius `ε > 0` for any `(3π, 3π, 3π, 3π)` cone metric with `∞ ∉ g.1.divisor.support`. -/
theorem exists_four_cone_rays (g : FourThreePiConeMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ g.1.divisor.support) :
    ∃ (z₀ : ℂ) (s : Fin 4 → ℂ) (θ : Fin 4 → ℝ) (u : Fin 4 → ℂ) (ε : ℝ),
      Function.Injective s ∧
      (∀ z : ℂ, (z : OnePoint ℂ) ∈ g.1.divisor.support ↔ ∃ i, z = s i) ∧
      (∀ i, -Real.pi < θ i ∧ θ i < 0) ∧
      StrictMono θ ∧
      (∀ i, u i = Complex.exp ((θ i : ℂ) * I)) ∧
      (∀ i, s i - z₀ = (‖s i - z₀‖ : ℂ) * u i) ∧
      (∀ i, 0 < ‖s i - z₀‖) ∧
      0 < ε ∧
      (∀ i j, i ≠ j → ∀ z₁ ∈ coneRay (s i) (u i), ∀ z₂ ∈ coneRay (s j) (u j),
        3 * ε ≤ ‖z₁ - z₂‖) := by
  classical
  rcases g.2 with ⟨S, hScard, hdiv⟩
  have hS_eq : g.1.divisor.support = S := by rw [hdiv, support_fourThreePiDivisor]
  let Sℂ : Finset ℂ := S.preimage (fun z : ℂ ↦ (z : OnePoint ℂ)) (OnePoint.coe_injective.injOn)
  have hSℂ_mem : ∀ z : ℂ, z ∈ Sℂ ↔ (z : OnePoint ℂ) ∈ S := fun z ↦ by simp [Sℂ]
  have hSℂ_image : Sℂ.image (fun z : ℂ ↦ (z : OnePoint ℂ)) = S := by
    ext x
    cases x with
    | infty =>
      simp only [Finset.mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff]
      rwa [← hS_eq]
    | coe z =>
      simp only [Finset.mem_image, OnePoint.coe_eq_coe, exists_eq_right, hSℂ_mem]
  have hSℂ_card : Sℂ.card = 4 := by
    rw [← Finset.card_image_of_injective Sℂ OnePoint.coe_injective, hSℂ_image, hScard]
  have hSℂ_ne : Sℂ.Nonempty := Finset.card_pos.mp (by omega)
  let y₀ : ℝ := (Sℂ.image Complex.im).max' (hSℂ_ne.image _) + 1
  have hy₀ : ∀ z ∈ Sℂ, z.im < y₀ := fun z hz ↦ by
    have hle := Finset.le_max' (Sℂ.image Complex.im) z.im (Finset.mem_image_of_mem _ hz)
    linarith
  let badX : Finset ℝ :=
    (Sℂ ×ˢ Sℂ).image fun p ↦
      (p.1.re * (y₀ - p.2.im) - p.2.re * (y₀ - p.1.im)) / (p.1.im - p.2.im)
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset badX
  let z₀ : ℂ := (x₀ : ℂ) + I * (y₀ : ℂ)
  have him_neg : ∀ z ∈ Sℂ, (z - z₀).im < 0 := fun z hz ↦ by
    have := hy₀ z hz
    simp only [z₀, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    linarith
  have harg_inj : Set.InjOn (fun z : ℂ ↦ Complex.arg (z - z₀)) Sℂ := by
    intro z₁ hz₁ z₂ hz₂ harg
    dsimp only at harg
    by_contra hne
    have h1 := Complex.norm_mul_exp_arg_mul_I (z₁ - z₀)
    have h2 := Complex.norm_mul_exp_arg_mul_I (z₂ - z₀)
    have hn1 : 0 < ‖z₁ - z₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := him_neg z₁ hz₁; rw [h0] at this; simp at this
    have hn2 : 0 < ‖z₂ - z₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := him_neg z₂ hz₂; rw [h0] at this; simp at this
    have hcol : (‖z₂ - z₀‖ : ℂ) * (z₁ - z₀) = (‖z₁ - z₀‖ : ℂ) * (z₂ - z₀) := by
      conv_lhs => rw [← h1]
      conv_rhs => rw [← h2]
      rw [harg]; ring
    have hcre := congrArg Complex.re hcol
    have hcim := congrArg Complex.im hcol
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hcre hcim
    have hdet0 : (z₁ - z₀).re * (z₂ - z₀).im - (z₂ - z₀).re * (z₁ - z₀).im = 0 := by
      have hmul : ‖z₁ - z₀‖ * ‖z₂ - z₀‖ *
          ((z₁ - z₀).re * (z₂ - z₀).im - (z₂ - z₀).re * (z₁ - z₀).im) = 0 := by
        linear_combination ‖z₁ - z₀‖ * (z₂ - z₀).im * hcre - ‖z₁ - z₀‖ * (z₂ - z₀).re * hcim
      exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hn1 hn2).ne'
    have hre1 : (z₁ - z₀).re = z₁.re - x₀ := by simp [z₀]
    have hre2 : (z₂ - z₀).re = z₂.re - x₀ := by simp [z₀]
    have him1 : (z₁ - z₀).im = z₁.im - y₀ := by simp [z₀]
    have him2 : (z₂ - z₀).im = z₂.im - y₀ := by simp [z₀]
    rw [hre1, hre2, him1, him2] at hdet0
    by_cases him_eq : z₁.im = z₂.im
    · have hre_eq : z₁.re = z₂.re := by
        have hlt := hy₀ z₁ hz₁
        rw [him_eq] at hdet0
        have : (z₁.re - z₂.re) * (z₂.im - y₀) = 0 := by linarith
        have hnz : z₂.im - y₀ ≠ 0 := by linarith [hy₀ z₂ hz₂]
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz)
      exact hne (Complex.ext hre_eq him_eq)
    · have hsub_ne : z₁.im - z₂.im ≠ 0 := sub_ne_zero.mpr him_eq
      have hx0_eq : x₀ = (z₁.re * (y₀ - z₂.im) - z₂.re * (y₀ - z₁.im)) / (z₁.im - z₂.im) := by
        field_simp [hsub_ne]; linarith
      apply hx₀
      rw [hx0_eq]
      exact Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, rfl⟩
  let Θ : Finset ℝ := Sℂ.image fun z ↦ Complex.arg (z - z₀)
  have hΘ_card : Θ.card = 4 := by
    rw [Finset.card_image_of_injOn harg_inj, hSℂ_card]
  let e : Fin 4 ≃o Θ := Θ.orderIsoOfFin hΘ_card
  let θ : Fin 4 → ℝ := fun i ↦ (e i : ℝ)
  have hθ_mono : StrictMono θ := fun i j hij ↦ e.strictMono hij
  have hex_s : ∀ i : Fin 4, ∃ z ∈ Sℂ, Complex.arg (z - z₀) = θ i := fun i ↦ by
    have hmem : θ i ∈ Θ := (e i).2
    exact Finset.mem_image.mp hmem
  choose s hs_mem hs_arg using hex_s
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    have hth : θ i = θ j := by rw [← hs_arg i, ← hs_arg j, hij]
    exact hθ_mono.injective hth
  have hSℂ_eq_img : Finset.univ.image s = Sℂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact hs_mem i
    · rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin, hSℂ_card]
  have hsupp : ∀ z : ℂ, (z : OnePoint ℂ) ∈ g.1.divisor.support ↔ ∃ i, z = s i := fun z ↦ by
    rw [hS_eq, ← hSℂ_mem, ← hSℂ_eq_img]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  have hθ_mem : ∀ i, -Real.pi < θ i ∧ θ i < 0 := fun i ↦ by
    rw [← hs_arg i]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (him_neg (s i) (hs_mem i))⟩
  let u : Fin 4 → ℂ := fun i ↦ Complex.exp ((θ i : ℂ) * I)
  have hs_sub : ∀ i, s i - z₀ = (‖s i - z₀‖ : ℂ) * u i := fun i ↦ by
    simpa [u, hs_arg i] using (Complex.norm_mul_exp_arg_mul_I (s i - z₀)).symm
  have hs_pos : ∀ i, 0 < ‖s i - z₀‖ := fun i ↦ norm_pos_iff.mpr fun h0 ↦ by
    have := him_neg (s i) (hs_mem i); rw [h0] at this; simp at this
  let r₀ : ℝ := (Finset.univ.image fun i : Fin 4 ↦ ‖s i - z₀‖).min' (by simp)
  have hr₀_pos : 0 < r₀ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image fun i : Fin 4 ↦ ‖s i - z₀‖) (by simp))
    change 0 < (Finset.univ.image fun i : Fin 4 ↦ ‖s i - z₀‖).min' (by simp)
    rw [← hi]; exact hs_pos i
  have hr₀_le : ∀ i, r₀ ≤ ‖s i - z₀‖ := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), by simp [pairs]⟩
  let dMin : ℝ :=
    (pairs.image fun p ↦ r₀ * Real.sqrt (2 * (1 - Real.cos (θ p.1 - θ p.2)))).min'
      (hpairs_ne.image _)
  have hdMin_pos : 0 < dMin := by
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem
      (pairs.image fun p ↦ r₀ * Real.sqrt (2 * (1 - Real.cos (θ p.1 - θ p.2))))
      (hpairs_ne.image _))
    change 0 < (pairs.image fun p ↦ r₀ * Real.sqrt (2 * (1 - Real.cos (θ p.1 - θ p.2)))).min'
      (hpairs_ne.image _)
    rw [← hpeq]
    have hne : θ p.1 ≠ θ p.2 := fun h ↦ (Finset.mem_filter.mp hp).2 (hθ_mono.injective h)
    have hlt_pi : |θ p.1 - θ p.2| < Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hθ_mem p.1, hθ_mem p.2]
    have hpos_abs : 0 < |θ p.1 - θ p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcos_lt : Real.cos (θ p.1 - θ p.2) < 1 := by
      have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨hpos_abs.le, hlt_pi.le⟩) hpos_abs
      simpa [Real.cos_abs, Real.cos_zero] using this
    exact mul_pos hr₀_pos (Real.sqrt_pos.mpr (by linarith))
  let ε : ℝ := dMin / 3
  refine ⟨z₀, s, θ, u, ε, hs_inj, hsupp, hθ_mem, hθ_mono, fun _ ↦ rfl, hs_sub, hs_pos,
    by positivity, fun i j hij z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hle : dMin ≤ r₀ * Real.sqrt (2 * (1 - Real.cos (θ i - θ j))) :=
    Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
  have hdist := dist_rays_ge (hθ_mem i) (hθ_mem j) (fun h ↦ hij (hθ_mono.injective h))
    (hs_sub i) (hs_sub j) hr₀_pos (hr₀_le i) (hr₀_le j) hz₁ hz₂
  have h3ε : 3 * ε = dMin := by dsimp only [ε]; ring
  linarith

/-! ### 2. Pullback of Developing Maps and Local Developing Map at `∞` -/

/-- Pullback of a spherical developing map along a holomorphic map `φ : ℂ → ℂ`. -/
lemma IsSphericalDevMap.comp_holo {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hUo : IsOpen U) (hVo : IsOpen V) (hφ : DifferentiableOn ℂ φ U) (hmap : MapsTo φ U V)
    (hf : IsSphericalDevMap ρ f V) :
    IsSphericalDevMap (fun w ↦ ρ (φ w) * ‖deriv φ w‖ ^ 2) (f ∘ φ) U := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hφm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w :=
      (hφ.differentiableAt (hUo.mem_nhds hw)).mdifferentiableAt
    have hfm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (φ w) :=
      hf.1.mdifferentiableAt (hVo.mem_nhds (hmap hw))
    exact (hfm.comp w hφm).mdifferentiableWithinAt
  · intro w hw hne
    have hφd := (hφ.differentiableAt (hUo.mem_nhds hw)).hasDerivAt
    have hfd := (hf.differentiableAt_affine hVo (hmap hw) hne).hasDerivAt
    have hcomp : HasDerivAt (affineChart ∘ (f ∘ φ))
        (deriv (affineChart ∘ f) (φ w) * deriv φ w) w := hfd.comp w hφd
    rw [Function.comp_apply, hcomp.deriv, norm_mul, mul_pow, ← mul_assoc,
      hf.2.1 (φ w) (hmap hw) hne]
  · intro w hw hne
    have hφd := (hφ.differentiableAt (hUo.mem_nhds hw)).hasDerivAt
    have hfd := (hf.differentiableAt_inv hVo (hmap hw) hne).hasDerivAt
    have hcomp : HasDerivAt (invChart ∘ (f ∘ φ))
        (deriv (invChart ∘ f) (φ w) * deriv φ w) w := hfd.comp w hφd
    rw [hcomp.deriv, norm_mul, mul_pow, ← mul_assoc,
      hf.2.2 (φ w) (hmap hw) hne]

/-- Construct a local spherical developing map `G_inf` in the inverted chart near `0` when
`∞ ∉ g.1.divisor.support`. -/
theorem exists_inv_devMap_at_infty (g : FourThreePiConeMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ g.1.divisor.support) :
    ∃ (δ_inf : ℝ) (ρ_inf : ℂ → ℝ) (G_inf : ℂ → OnePoint ℂ),
      0 < δ_inf ∧
      (∀ w ∈ ball (0 : ℂ) δ_inf, 0 < ρ_inf w) ∧
      (∀ w ∈ ball (0 : ℂ) δ_inf, w ≠ 0 →
        ((w⁻¹ : ℂ) : OnePoint ℂ) ∉ g.1.divisor.support ∧
        ρ_inf w = ‖w‖ ^ (-4 : ℝ) * g.1.density w⁻¹) ∧
      IsSphericalDevMap ρ_inf G_inf (ball (0 : ℂ) δ_inf) := by
  obtain ⟨ρ₀, hcd0, hpos0, hev_eq⟩ := g.1.smooth_log_invDensity_zero hinf
  have hcd_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 (fun t ↦ Real.log (ρ₀ t)) w :=
    hcd0.eventually (by decide)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hcd_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_eq)
  have hsupp_fin : ({z : ℂ | (z : OnePoint ℂ) ∈ g.1.divisor.support}).Finite :=
    g.1.divisor.support.finite_toSet.preimage OnePoint.coe_injective.injOn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, (z : OnePoint ℂ) ∈ g.1.divisor.support → ‖z‖ < M := by
    by_cases hne : hsupp_fin.toFinset.Nonempty
    · refine ⟨max 1 ((hsupp_fin.toFinset.image norm).max' (hne.image _) + 1), by positivity,
        fun z hz ↦ ?_⟩
      have hle := Finset.le_max' (hsupp_fin.toFinset.image norm) ‖z‖
        (Finset.mem_image_of_mem _ (hsupp_fin.mem_toFinset.mpr hz))
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      exact absurd ⟨z, hsupp_fin.mem_toFinset.mpr hz⟩ hne
  let δ_inf : ℝ := min (min δ₁ δ₂) M⁻¹
  have hδ_pos : 0 < δ_inf := lt_min (lt_min hδ₁_pos hδ₂_pos) (inv_pos.mpr hM.1)
  have hnot_supp : ∀ w ∈ ball (0 : ℂ) δ_inf, w ≠ 0 →
      ((w⁻¹ : ℂ) : OnePoint ℂ) ∉ g.1.divisor.support := by
    intro w hw hne hmem
    have hw' : ‖w‖ < δ_inf := by simpa [Metric.mem_ball] using hw
    have hw_lt : ‖w‖ < M⁻¹ := lt_of_lt_of_le hw' (min_le_right _ _)
    have hlt := hM.2 w⁻¹ hmem
    rw [norm_inv] at hlt
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have : M < M := by
      calc M = (M⁻¹)⁻¹ := (inv_inv M).symm
        _ < ‖w‖⁻¹ := (inv_lt_inv₀ (inv_pos.mpr hM.1) hnw).mpr hw_lt
        _ < M := hlt
    exact lt_irrefl M this
  have hρ_eq : ∀ w ∈ ball (0 : ℂ) δ_inf, w ≠ 0 → ρ₀ w = ‖w‖ ^ (-4 : ℝ) * g.1.density w⁻¹ := by
    intro w hw hne
    have hlt : dist w 0 < δ₂ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hw) ((min_le_left _ _).trans (min_le_right _ _))
    exact hδ₂ hlt hne
  have hρ_pos : ∀ w ∈ ball (0 : ℂ) δ_inf, 0 < ρ₀ w := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact hpos0
    · rw [hρ_eq w hw hw0]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _)
        (g.1.density_pos _ (hnot_supp w hw hw0))
  have hcd : ∀ w ∈ ball (0 : ℂ) δ_inf, ContDiffAt ℝ 2 (fun t ↦ Real.log (ρ₀ t)) w := by
    intro w hw
    have hlt : dist w 0 < δ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hw) ((min_le_left _ _).trans (min_le_left _ _))
    exact hδ₁ hlt
  have hcurv_ne : ∀ w ∈ ball (0 : ℂ) δ_inf, w ≠ 0 →
      complexLaplacian (fun t ↦ Real.log (ρ₀ t)) w = -2 * ρ₀ w := by
    intro w hw hne
    have hns := hnot_supp w hw hne
    have hpos_ev : ∀ᶠ z in 𝓝 w⁻¹, 0 < g.1.density z := by
      filter_upwards [(g.1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
        OnePoint.continuous_coe).mem_nhds hns] with z hz
      exact g.1.density_pos z hz
    have hinv_cd : ContDiffAt ℂ ⊤ (fun t : ℂ ↦ t⁻¹) w := contDiffAt_id.inv hne
    have hder_inv : ∀ t : ℂ, t ≠ 0 → deriv (fun s : ℂ ↦ s⁻¹) t = -(t ^ 2)⁻¹ := fun t ht ↦
      (hasDerivAt_inv ht).deriv
    have hpb := complexLaplacian_log_pullback (f := fun t : ℂ ↦ t⁻¹)
      hpos_ev (g.1.smooth_log_density _ hns) hinv_cd (by rw [hder_inv w hne]; simp [hne])
    have hev_log : (fun t ↦ Real.log (ρ₀ t)) =ᶠ[𝓝 w]
        fun t ↦ Real.log (g.1.density t⁻¹ * ‖deriv (fun s : ℂ ↦ s⁻¹) t‖ ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds hw, isOpen_ne.mem_nhds hne] with t ht htne
      rw [hρ_eq t ht htne, hder_inv t htne, norm_neg, norm_inv, norm_pow, inv_pow,
        show (‖t‖ ^ 2) ^ 2 = ‖t‖ ^ 4 by ring,
        show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg t),
        Real.rpow_natCast, mul_comm]
    rw [complexLaplacian_congr hev_log, hpb.2, g.1.curvature_one _ hns, hρ_eq w hw hne,
      hder_inv w hne, norm_neg, norm_inv, norm_pow, inv_pow,
      show (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 by ring,
      show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg w),
      Real.rpow_natCast]
    ring
  have hcurv : ∀ w ∈ ball (0 : ℂ) δ_inf,
      complexLaplacian (fun t ↦ Real.log (ρ₀ t)) w = -2 * ρ₀ w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hcont_ρ : ContinuousAt ρ₀ 0 := by
        have hev : ρ₀ =ᶠ[𝓝 (0 : ℂ)] fun t ↦ Real.exp (Real.log (ρ₀ t)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with t ht
          exact (Real.exp_log (hρ_pos t ht)).symm
        exact (Real.continuous_exp.continuousAt.comp hcd0.continuousAt).congr hev.symm
      have hev_c : (fun t ↦ complexLaplacian (fun s ↦ Real.log (ρ₀ s)) t) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun t ↦ -2 * ρ₀ t := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ_pos),
          self_mem_nhdsWithin] with t ht htne
        exact hcurv_ne t ht htne
      exact tendsto_nhds_unique
        ((continuousAt_complexLaplacian hcd0).tendsto.mono_left nhdsWithin_le_nhds)
        ((tendsto_const_nhds.mul (hcont_ρ.tendsto.mono_left nhdsWithin_le_nhds)).congr'
          hev_c.symm)
    · exact hcurv_ne w hw hw0
  obtain ⟨G_inf, hG_dev⟩ := exists_local_developing_map hδ_pos hρ_pos hcd hcurv
  exact ⟨δ_inf, ρ₀, G_inf, hδ_pos, hρ_pos, fun w hw hne ↦ ⟨hnot_supp w hw hne, hρ_eq w hw hne⟩,
    hG_dev⟩

end TauCeti.RiemannSurface
