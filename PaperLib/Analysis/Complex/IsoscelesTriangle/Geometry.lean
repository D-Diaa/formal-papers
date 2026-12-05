/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Complex.Convex

/-!
# Geometry and Trigonometric Parameters of Planar Isosceles Triangles

This module defines the planar isosceles triangles `Complex.isoscelesTriangle k` with base `[0, 1]`
and equal legs of length `k > 1 / 2`, the apex `Complex.isoscelesApex k`, the vertical affine
stretch `Complex.isoscelesStretch k` from `T_1` onto `T_k`, and the normalized base angle
parameter `Complex.isoscelesExponent k = arccos(1 / (2k)) / π`.

## Main declarations

* `Complex.isoscelesApex`, `Complex.dist_isoscelesApex_zero`, `Complex.dist_isoscelesApex_one`:
  apex coordinates and leg-length identities for `1 / 2 < k`.
* `Complex.isoscelesTriangle`, `Complex.isOpen_isoscelesTriangle`,
  `Complex.convex_isoscelesTriangle`, `Complex.nonempty_isoscelesTriangle`,
  `Complex.isBounded_isoscelesTriangle`, `Complex.isJordanDomain_isoscelesTriangle`,
  `Complex.closure_isoscelesTriangle`, `Complex.closure_isoscelesTriangle_eq_convexHull`,
  `Complex.interior_closure_isoscelesTriangle`: convex, topological, and Jordan-domain structure.
* `Complex.isoscelesStretch`, `Complex.bijOn_isoscelesStretch`,
  `Complex.bijOn_isoscelesStretch_closure`: affine stretch isomorphism `T_1 → T_k`.
* `Complex.isoscelesExponent`, `Complex.isoscelesExponent_mem_Ioo`,
  `Complex.isoscelesExponent_eq_one_third_iff`, `Complex.cos_isoscelesExponent_mul_pi`,
  `Complex.sin_isoscelesExponent_mul_pi`, `Complex.tan_isoscelesExponent_mul_pi_div_two`:
  normalized base angle parameter and trigonometric identities.
-/

@[expose] public section

namespace Complex

open Bornology Filter Metric Set TauCeti Topology

section Geometry

/-- The apex of the isosceles triangle with base `[0, 1]` and equal legs of length `k`. -/
noncomputable def isoscelesApex (k : ℝ) : ℂ := ⟨1 / 2, Real.sqrt (k ^ 2 - 1 / 4)⟩

/-- Definitional formula for `Complex.isoscelesApex`. -/
theorem isoscelesApex_def (k : ℝ) :
    isoscelesApex k = ⟨1 / 2, Real.sqrt (k ^ 2 - 1 / 4)⟩ := rfl

/-- The real part of `Complex.isoscelesApex k` is `1 / 2`. -/
@[simp, grind =] theorem isoscelesApex_re (k : ℝ) : (isoscelesApex k).re = 1 / 2 := rfl

/-- The imaginary part of `Complex.isoscelesApex k` is `√(k ^ 2 - 1 / 4)`. -/
@[simp, grind =] theorem isoscelesApex_im (k : ℝ) :
    (isoscelesApex k).im = Real.sqrt (k ^ 2 - 1 / 4) := rfl

private lemma sqrt_one_sq_sub_quarter : Real.sqrt ((1 : ℝ) ^ 2 - 1 / 4) = Real.sqrt 3 / 2 := by
  rw [show (1 : ℝ) ^ 2 - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `k = 1`, `Complex.isoscelesApex 1` is `1 / 2 + (√3 / 2) * I`. -/
@[simp, grind =] theorem isoscelesApex_one : isoscelesApex 1 = ⟨1 / 2, Real.sqrt 3 / 2⟩ :=
  Complex.ext rfl sqrt_one_sq_sub_quarter

private lemma height_pos_of_half_lt {k : ℝ} (hk : 1 / 2 < k) :
    0 < Real.sqrt (k ^ 2 - 1 / 4) := Real.sqrt_pos.mpr (by nlinarith)

private lemma dist_isoscelesApex_aux {k x : ℝ} (hk : 1 / 2 < k) (hx : (1 / 2 - x) ^ 2 = 1 / 4) :
    dist (isoscelesApex k) (x : ℂ) = k := by
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, isoscelesApex_re, isoscelesApex_im, sub_zero,
    ← sq, ← sq, hx, Real.sq_sqrt (by nlinarith)]
  ring_nf; exact Real.sqrt_sq (by linarith)

/-- For `1 / 2 < k`, the distance from `Complex.isoscelesApex k` to `0` is `k`. -/
theorem dist_isoscelesApex_zero {k : ℝ} (hk : 1 / 2 < k) : dist (isoscelesApex k) 0 = k := by
  simpa using dist_isoscelesApex_aux (x := 0) hk (by norm_num)

/-- For `1 / 2 < k`, the distance from `Complex.isoscelesApex k` to `1` is `k`. -/
theorem dist_isoscelesApex_one {k : ℝ} (hk : 1 / 2 < k) : dist (isoscelesApex k) 1 = k := by
  simpa using dist_isoscelesApex_aux (x := 1) hk (by norm_num)

/-- The open planar isosceles triangle with base `[0, 1]` and equal legs of length `k`. -/
noncomputable def isoscelesTriangle (k : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ 0 < z.re - z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ∧
    z.re + z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) < 1}

/-- Definitional characterization of `Complex.isoscelesTriangle`. -/
theorem isoscelesTriangle_def (k : ℝ) :
    isoscelesTriangle k = {z : ℂ | 0 < z.im ∧
      0 < z.re - z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ∧
      z.re + z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) < 1} := rfl

/-- Membership characterization for `Complex.isoscelesTriangle`. -/
@[simp, grind =] theorem mem_isoscelesTriangle_iff {k : ℝ} {z : ℂ} :
    z ∈ isoscelesTriangle k ↔ 0 < z.im ∧
      0 < z.re - z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ∧
      z.re + z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) < 1 := Iff.rfl

/-- The vertical affine stretch mapping the equilateral triangle `T_1` onto `T_k`. -/
noncomputable def isoscelesStretch (k : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, (2 * Real.sqrt (k ^ 2 - 1 / 4) / Real.sqrt 3) * z.im⟩

/-- Definitional formula for `Complex.isoscelesStretch`. -/
theorem isoscelesStretch_def (k : ℝ) (z : ℂ) :
    isoscelesStretch k z =
      ⟨z.re, (2 * Real.sqrt (k ^ 2 - 1 / 4) / Real.sqrt 3) * z.im⟩ := rfl

@[simp, grind =] theorem isoscelesStretch_re (k : ℝ) (z : ℂ) :
    (isoscelesStretch k z).re = z.re := rfl

@[simp, grind =] theorem isoscelesStretch_im (k : ℝ) (z : ℂ) :
    (isoscelesStretch k z).im = (2 * Real.sqrt (k ^ 2 - 1 / 4) / Real.sqrt 3) * z.im := rfl

/-- At `k = 1`, `Complex.isoscelesStretch 1` is the identity. -/
@[simp, grind =] theorem isoscelesStretch_one (z : ℂ) : isoscelesStretch 1 z = z :=
  Complex.ext rfl (by
    rw [isoscelesStretch_im, sqrt_one_sq_sub_quarter]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [h3])

/-- `Complex.isoscelesStretch` fixes the real axis pointwise. -/
@[simp, grind =] theorem isoscelesStretch_ofReal (k x : ℝ) :
    isoscelesStretch k (x : ℂ) = (x : ℂ) := by apply Complex.ext <;> simp

/-- `Complex.isoscelesStretch k` sends `isoscelesApex 1` to `isoscelesApex k`. -/
theorem isoscelesStretch_apex (k : ℝ) : isoscelesStretch k (isoscelesApex 1) = isoscelesApex k :=
  Complex.ext rfl (by
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [isoscelesStretch_im, isoscelesApex_one, isoscelesApex_im]; field_simp [h3])

/-- `Complex.isoscelesStretch k` is additive. -/
theorem isoscelesStretch_add (k : ℝ) (z w : ℂ) :
    isoscelesStretch k (z + w) = isoscelesStretch k z + isoscelesStretch k w := by
  apply Complex.ext
  · simp
  · simp; ring

/-- `Complex.isoscelesStretch k` is `ℝ`-homogeneous. -/
theorem isoscelesStretch_smul (k c : ℝ) (z : ℂ) :
    isoscelesStretch k (c • z) = c • isoscelesStretch k z :=
  Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul]; ring)

private lemma continuous_mk_im (c : ℝ) : Continuous (fun z : ℂ => (⟨z.re, c * z.im⟩ : ℂ)) := by
  rw [show (fun z : ℂ => (⟨z.re, c * z.im⟩ : ℂ)) =
    fun z => (z.re : ℂ) + ((c * z.im : ℝ) : ℂ) * Complex.I by funext z; apply Complex.ext <;> simp]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im)).mul
      continuous_const)

/-- `Complex.isoscelesStretch k` is continuous on `ℂ`. -/
theorem continuous_isoscelesStretch (k : ℝ) : Continuous (isoscelesStretch k) := continuous_mk_im _

/-- `Complex.isoscelesTriangle k` is open. -/
theorem isOpen_isoscelesTriangle (k : ℝ) : IsOpen (isoscelesTriangle k) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const
      (Complex.continuous_re.sub (Complex.continuous_im.div_const _))).inter
      (isOpen_lt (Complex.continuous_re.add (Complex.continuous_im.div_const _)) continuous_const))

/-- `Complex.isoscelesTriangle k` is `ℝ`-convex. -/
theorem convex_isoscelesTriangle (k : ℝ) : Convex ℝ (isoscelesTriangle k) := by
  rw [convex_iff_forall_pos]; intro x hx y hy a b ha hb hab
  rw [mem_isoscelesTriangle_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  set d := 2 * Real.sqrt (k ^ 2 - 1 / 4)
  refine ⟨by nlinarith [hx.1, hy.1], ?_, ?_⟩
  · have h1 := add_pos (mul_pos ha hx.2.1) (mul_pos hb hy.2.1)
    linarith [show a * x.re + b * y.re - (a * x.im + b * y.im) / d =
      a * (x.re - x.im / d) + b * (y.re - y.im / d) by ring]
  · have h1 : a * (x.re + x.im / d) + b * (y.re + y.im / d) < a + b :=
      add_lt_add (by nlinarith [hx.2.2]) (by nlinarith [hy.2.2])
    linarith [show a * x.re + b * y.re + (a * x.im + b * y.im) / d =
      a * (x.re + x.im / d) + b * (y.re + y.im / d) by ring]

/-- For `1 / 2 < k`, `Complex.isoscelesTriangle k` is nonempty. -/
theorem nonempty_isoscelesTriangle {k : ℝ} (hk : 1 / 2 < k) : (isoscelesTriangle k).Nonempty := by
  generalize hh_def : Real.sqrt (k ^ 2 - 1 / 4) = h
  have hh : 0 < h := hh_def ▸ height_pos_of_half_lt hk
  have hdiv : h / 2 / (2 * h) = 1 / 4 := by field_simp [hh.ne']; norm_num
  refine ⟨⟨1 / 2, h / 2⟩, ?_⟩; rw [mem_isoscelesTriangle_iff, hh_def]
  exact ⟨half_pos hh, by dsimp; rw [hdiv]; norm_num, by dsimp; rw [hdiv]; norm_num⟩

/-- For `1 / 2 < k`, `Complex.isoscelesTriangle k` is bounded. -/
theorem isBounded_isoscelesTriangle {k : ℝ} (hk : 1 / 2 < k) : IsBounded (isoscelesTriangle k) := by
  generalize hh_def : Real.sqrt (k ^ 2 - 1 / 4) = h
  have hh : 0 < h := hh_def ▸ height_pos_of_half_lt hk
  refine (isBounded_Ioo (0 : ℝ) 1 |>.reProdIm (isBounded_Ioo 0 h)).subset fun z hz => ?_
  rw [mem_isoscelesTriangle_iff, hh_def] at hz
  have him_div : z.im / (2 * h) < 1 / 2 := by linarith [hz.2.1, hz.2.2]
  have him_pos : 0 < z.im / (2 * h) := div_pos hz.1 (by positivity)
  rw [div_lt_iff₀ (by positivity)] at him_div
  exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, ⟨hz.1, by linarith⟩⟩

/-- For `1 / 2 < k`, `Complex.isoscelesTriangle k` is a Jordan domain. -/
theorem isJordanDomain_isoscelesTriangle {k : ℝ} (hk : 1 / 2 < k) :
    IsJordanDomain (isoscelesTriangle k) :=
  isJordanDomain_of_convex (convex_isoscelesTriangle k) (isOpen_isoscelesTriangle k)
    (nonempty_isoscelesTriangle hk) (isBounded_isoscelesTriangle hk)

/-- For `1 / 2 < k`, `closure (Complex.isoscelesTriangle k)` is given by weak inequalities. -/
theorem closure_isoscelesTriangle {k : ℝ} (hk : 1 / 2 < k) :
    closure (isoscelesTriangle k) =
      {z : ℂ | 0 ≤ z.im ∧ 0 ≤ z.re - z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ∧
        z.re + z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ≤ 1} := by
  have hclosed : IsClosed {z : ℂ | 0 ≤ z.im ∧
      0 ≤ z.re - z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ∧
      z.re + z.im / (2 * Real.sqrt (k ^ 2 - 1 / 4)) ≤ 1} :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le continuous_const
        (Complex.continuous_re.sub (Complex.continuous_im.div_const _))).inter
        (isClosed_le (Complex.continuous_re.add (Complex.continuous_im.div_const _))
          continuous_const))
  refine Subset.antisymm (closure_minimal (fun z hz => by
    rw [mem_isoscelesTriangle_iff] at hz; exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hclosed) ?_
  intro z hz; obtain ⟨p, hp⟩ := nonempty_isoscelesTriangle hk; rw [mem_isoscelesTriangle_iff] at hp
  set d := 2 * Real.sqrt (k ^ 2 - 1 / 4)
  let seq : ℕ → ℂ := fun n => (1 - ((n : ℝ) + 2)⁻¹) • z + (((n : ℝ) + 2)⁻¹) • p
  have hmem : ∀ n : ℕ, seq n ∈ isoscelesTriangle k := fun n => by
    have ht0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have hs0 : (0 : ℝ) < 1 - ((n : ℝ) + 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    rw [mem_isoscelesTriangle_iff]
    simp only [seq, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    refine ⟨by nlinarith [hz.1, hp.1], ?_, ?_⟩
    · have h1 := mul_nonneg hs0.le hz.2.1; have h2 := mul_pos ht0 hp.2.1
      linarith [show (1 - ((n : ℝ) + 2)⁻¹) * z.re + ((n : ℝ) + 2)⁻¹ * p.re -
        ((1 - ((n : ℝ) + 2)⁻¹) * z.im + ((n : ℝ) + 2)⁻¹ * p.im) / d =
        (1 - ((n : ℝ) + 2)⁻¹) * (z.re - z.im / d) + ((n : ℝ) + 2)⁻¹ * (p.re - p.im / d) by ring]
    · have h1 : (1 - ((n : ℝ) + 2)⁻¹) * (z.re + z.im / d) ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
        nlinarith [hz.2.2]
      have h2 : ((n : ℝ) + 2)⁻¹ * (p.re + p.im / d) < ((n : ℝ) + 2)⁻¹ := by nlinarith [hp.2.2]
      linarith [show (1 - ((n : ℝ) + 2)⁻¹) * z.re + ((n : ℝ) + 2)⁻¹ * p.re +
        ((1 - ((n : ℝ) + 2)⁻¹) * z.im + ((n : ℝ) + 2)⁻¹ * p.im) / d =
        (1 - ((n : ℝ) + 2)⁻¹) * (z.re + z.im / d) + ((n : ℝ) + 2)⁻¹ * (p.re + p.im / d) by ring]
  have hlim_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact mem_closure_of_tendsto (by simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    hlim_inv).smul (tendsto_const_nhds (x := z))).add (hlim_inv.smul
    (tendsto_const_nhds (x := p)))) (Eventually.of_forall hmem)

/-- For `1 / 2 < k`, `closure (Complex.isoscelesTriangle k)` equals `convexHull ℝ {0, 1, apex}`. -/
theorem closure_isoscelesTriangle_eq_convexHull {k : ℝ} (hk : 1 / 2 < k) :
    closure (isoscelesTriangle k) = convexHull ℝ ({0, 1, isoscelesApex k} : Set ℂ) := by
  have hh0 := height_pos_of_half_lt hk
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_isoscelesTriangle k).closure)
  · intro z hz; rw [closure_isoscelesTriangle hk] at hz; rcases hz with ⟨hz0, hz1, hz2⟩
    generalize hh_def : Real.sqrt (k ^ 2 - 1 / 4) = h at hz1 hz2 hh0 ⊢
    let c₀ := 1 - z.re - z.im / (2 * h); let c₁ := z.re - z.im / (2 * h); let c₂ := z.im / h
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; linarith
    have hc₂ : 0 ≤ c₂ := div_nonneg hz0 hh0.le
    have hz_eq : z = c₀ • (0 : ℂ) + c₁ • (1 : ℂ) + c₂ • isoscelesApex k := by
      apply Complex.ext
      · simp only [c₀, c₁, c₂, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.zero_re, Complex.zero_im, Complex.one_re,
          Complex.one_im, isoscelesApex_re]; field_simp [hh0.ne']; ring
      · simp only [c₀, c₁, c₂, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_im, Complex.one_im, isoscelesApex_im,
          mul_zero, zero_mul, add_zero, zero_add, hh_def]
        exact (div_mul_cancel₀ z.im hh0.ne').symm
    have hm0 : (0 : ℂ) ∈ convexHull ℝ ({0, 1, isoscelesApex k} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hm1 : (1 : ℂ) ∈ convexHull ℝ ({0, 1, isoscelesApex k} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hma : isoscelesApex k ∈ convexHull ℝ ({0, 1, isoscelesApex k} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hc2_le : c₂ ≤ 1 := by
      dsimp [c₂]; linarith [show z.im / h = 2 * (z.im / (2 * h)) by ring]
    have hsum : c₀ + c₁ + c₂ = 1 := by dsimp [c₀, c₁, c₂]; field_simp [hh0.ne']; ring
    rcases eq_or_lt_of_le hc2_le with hc2eq | hc2lt
    · rw [hz_eq, show c₀ = 0 by linarith, show c₁ = 0 by linarith, hc2eq]; simpa using hma
    · have h01pos : 0 < c₀ + c₁ := by linarith
      let q := (c₀ / (c₀ + c₁)) • (0 : ℂ) + (c₁ / (c₀ + c₁)) • (1 : ℂ)
      have hq := convex_convexHull ℝ _ hm0 hm1 (div_nonneg hc₀ h01pos.le)
        (div_nonneg hz1 h01pos.le) (by rw [← add_div, div_self h01pos.ne'])
      rw [hz_eq, show c₀ • (0 : ℂ) + c₁ • (1 : ℂ) + c₂ • isoscelesApex k =
        (1 - c₂) • q + c₂ • isoscelesApex k by
          have h12 : 1 - c₂ = c₀ + c₁ := by linarith
          simp only [q, h12, smul_add, smul_smul, mul_div_cancel₀ _ h01pos.ne']]
      exact convex_convexHull ℝ _ hq hma (sub_nonneg.mpr hc2lt.le) hc₂ (by ring)
  · simp only [insert_subset_iff, singleton_subset_iff, closure_isoscelesTriangle hk,
      mem_ofPred_eq, Complex.zero_im, Complex.zero_re, Complex.one_im, Complex.one_re,
      isoscelesApex_im, isoscelesApex_re, zero_div, sub_zero, add_zero]
    have hdiv : Real.sqrt (k ^ 2 - 1 / 4) / (2 * Real.sqrt (k ^ 2 - 1 / 4)) = 1 / 2 := by
      rw [mul_comm 2, ← div_div, div_self hh0.ne']
    exact ⟨⟨le_rfl, le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one, le_rfl⟩, hh0.le,
      by rw [hdiv]; norm_num, by rw [hdiv]; norm_num⟩

/-- For `1 / 2 < k`, `interior (closure (Complex.isoscelesTriangle k))` equals
`Complex.isoscelesTriangle k`. -/
theorem interior_closure_isoscelesTriangle {k : ℝ} (hk : 1 / 2 < k) :
    interior (closure (isoscelesTriangle k)) = isoscelesTriangle k := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure (isOpen_isoscelesTriangle k))
  intro z hz; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem : ∀ δ : ℂ, ‖δ‖ = r / 2 → z + δ ∈ closure (isoscelesTriangle k) := fun δ hδ =>
    interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hδ]; exact half_lt_self hr))
  have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hz1 := hmem (-((r / 2 : ℝ) : ℂ) * Complex.I)
    (by rw [norm_mul, norm_neg, hr2, Complex.norm_I, mul_one])
  have hz2 := hmem (-((r / 2 : ℝ) : ℂ)) (by rw [norm_neg, hr2])
  have hz3 := hmem ((r / 2 : ℝ) : ℂ) hr2
  rw [closure_isoscelesTriangle hk] at hz1 hz2 hz3
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, neg_zero] at hz1 hz2 hz3
  exact ⟨by linarith [hz1.1], by linarith [hz2.2.1], by linarith [hz3.2.2]⟩

/-- For `1 / 2 < k`, `Complex.isoscelesStretch k` maps `isoscelesTriangle 1` bijectively onto
`isoscelesTriangle k`. -/
theorem bijOn_isoscelesStretch {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (isoscelesStretch k) (isoscelesTriangle 1) (isoscelesTriangle k) := by
  have hh0 := height_pos_of_half_lt hk; have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  generalize hh_def : Real.sqrt (k ^ 2 - 1 / 4) = h at hh0
  have hc : 0 < 2 * h / Real.sqrt 3 := div_pos (by linarith) h3
  have him_ratio (y : ℝ) : (2 * h / Real.sqrt 3 * y) / (2 * h) =
      y / (2 * Real.sqrt ((1 : ℝ) ^ 2 - 1 / 4)) := by
    rw [sqrt_one_sq_sub_quarter]; field_simp [hh0.ne', h3.ne']
  have hratio_inv (y : ℝ) : (Real.sqrt 3 / (2 * h) * y) /
      (2 * Real.sqrt ((1 : ℝ) ^ 2 - 1 / 4)) = y / (2 * h) := by
    rw [sqrt_one_sq_sub_quarter]; field_simp [hh0.ne', h3.ne']
  refine ⟨fun z hz => ?_, fun z _ w _ hzw => ?_, fun w hw => ?_⟩
  · rw [mem_isoscelesTriangle_iff] at hz; rw [mem_isoscelesTriangle_iff, hh_def]
    rw [isoscelesStretch_re, isoscelesStretch_im, hh_def, him_ratio]
    exact ⟨mul_pos hc hz.1, hz.2.1, hz.2.2⟩
  · have hre := congrArg Complex.re hzw
    have him := congrArg Complex.im hzw
    simp only [isoscelesStretch_re] at hre
    simp only [isoscelesStretch_im, hh_def] at him
    exact Complex.ext hre (mul_left_cancel₀ hc.ne' him)
  · refine ⟨⟨w.re, (Real.sqrt 3 / (2 * h)) * w.im⟩, ?_,
      Complex.ext rfl (by simp only [isoscelesStretch_im, hh_def]; field_simp [hh0.ne', h3.ne'])⟩
    rw [mem_isoscelesTriangle_iff, hh_def] at hw; rw [mem_isoscelesTriangle_iff]
    refine ⟨mul_pos (div_pos h3 (by linarith)) hw.1, ?_, ?_⟩
    · dsimp; rw [hratio_inv]; exact hw.2.1
    · dsimp; rw [hratio_inv]; exact hw.2.2

/-- For `1 / 2 < k`, `Complex.isoscelesStretch k` maps `closure (isoscelesTriangle 1)` bijectively
onto `closure (isoscelesTriangle k)`. -/
theorem bijOn_isoscelesStretch_closure {k : ℝ} (hk : 1 / 2 < k) :
    BijOn (isoscelesStretch k) (closure (isoscelesTriangle 1)) (closure (isoscelesTriangle k)) := by
  have hh0 := height_pos_of_half_lt hk; have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  generalize hh_def : Real.sqrt (k ^ 2 - 1 / 4) = h at hh0
  let invFun : ℂ → ℂ := fun w => ⟨w.re, (Real.sqrt 3 / (2 * h)) * w.im⟩
  let hhomeo : ℂ ≃ₜ ℂ :=
    { toFun := isoscelesStretch k, invFun := invFun,
      left_inv := fun z => Complex.ext rfl (by
        simp only [invFun, isoscelesStretch_im, hh_def]; field_simp [hh0.ne', h3.ne']),
      right_inv := fun w => Complex.ext rfl (by
        simp only [invFun, isoscelesStretch_im, hh_def]; field_simp [hh0.ne', h3.ne']),
      continuous_toFun := continuous_isoscelesStretch k, continuous_invFun := continuous_mk_im _ }
  have him : ⇑hhomeo '' closure (isoscelesTriangle 1) = closure (isoscelesTriangle k) := by
    rw [hhomeo.image_closure]; exact congrArg closure (bijOn_isoscelesStretch hk).image_eq
  exact him ▸ hhomeo.injective.injOn.bijOn_image

end Geometry

section Exponent

/-- The normalized base angle parameter `α(k) = arccos(1 / (2k)) / π` of `T_k`. -/
noncomputable def isoscelesExponent (k : ℝ) : ℝ := Real.arccos (1 / (2 * k)) / Real.pi

/-- Definitional formula for `Complex.isoscelesExponent`. -/
theorem isoscelesExponent_def (k : ℝ) :
    isoscelesExponent k = Real.arccos (1 / (2 * k)) / Real.pi := rfl

/-- For `1 / 2 < k`, `Complex.isoscelesExponent k` lies in `(0, 1 / 2)`. -/
theorem isoscelesExponent_mem_Ioo {k : ℝ} (hk : 1 / 2 < k) :
    isoscelesExponent k ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hk0 : 0 < 1 / (2 * k) := by positivity
  have hk1 : 1 / (2 * k) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [isoscelesExponent_def, mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos, zero_mul]
  exact ⟨Real.arccos_pos.mpr hk1, by
    simpa [div_eq_mul_inv, mul_comm] using Real.arccos_lt_pi_div_two.mpr hk0⟩

/-- At `k = 1`, `Complex.isoscelesExponent 1 = 1 / 3`. -/
@[simp, grind =] theorem isoscelesExponent_one : isoscelesExponent 1 = 1 / 3 := by
  rw [isoscelesExponent_def, mul_one, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; field_simp [Real.pi_pos.ne']

/-- For `1 / 2 < k`, `Complex.isoscelesExponent k = 1 / 3` if and only if `k = 1`. -/
theorem isoscelesExponent_eq_one_third_iff {k : ℝ} (hk : 1 / 2 < k) :
    isoscelesExponent k = 1 / 3 ↔ k = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; exact isoscelesExponent_one⟩
  have hcos : Real.arccos (1 / (2 * k)) = Real.pi / 3 := by
    rw [isoscelesExponent_def, div_eq_iff Real.pi_pos.ne'] at h; linarith
  have h0 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
  have hval := congrArg Real.cos hcos
  rw [Real.cos_arccos (by linarith) ((div_lt_one (by positivity)).mpr (by linarith)).le,
    Real.cos_pi_div_three] at hval
  have hk0 : k ≠ 0 := by linarith
  field_simp at hval; linarith

/-- For `1 / 2 < k`, `Real.cos (isoscelesExponent k * Real.pi) = 1 / (2 * k)`. -/
theorem cos_isoscelesExponent_mul_pi {k : ℝ} (hk : 1 / 2 < k) :
    Real.cos (isoscelesExponent k * Real.pi) = 1 / (2 * k) := by
  have h0 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
  rw [isoscelesExponent_def, div_mul_cancel₀ _ Real.pi_pos.ne']
  exact Real.cos_arccos (by linarith) ((div_lt_one (by positivity)).mpr (by linarith)).le

/-- For `1 / 2 < k`, `Real.sin (isoscelesExponent k * Real.pi) = √(k ^ 2 - 1 / 4) / k`. -/
theorem sin_isoscelesExponent_mul_pi {k : ℝ} (hk : 1 / 2 < k) :
    Real.sin (isoscelesExponent k * Real.pi) = Real.sqrt (k ^ 2 - 1 / 4) / k := by
  rw [isoscelesExponent_def, div_mul_cancel₀ _ Real.pi_pos.ne', Real.sin_arccos]
  have hk0 : 0 < k := by linarith
  rw [show 1 - (1 / (2 * k)) ^ 2 = (k ^ 2 - 1 / 4) / k ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg k), Real.sqrt_sq hk0.le]

/-- For `1 / 2 < k`, `Real.tan (isoscelesExponent k * Real.pi) / 2 = √(k ^ 2 - 1 / 4)`. -/
theorem tan_isoscelesExponent_mul_pi_div_two {k : ℝ} (hk : 1 / 2 < k) :
    Real.tan (isoscelesExponent k * Real.pi) / 2 = Real.sqrt (k ^ 2 - 1 / 4) := by
  rw [Real.tan_eq_sin_div_cos, sin_isoscelesExponent_mul_pi hk, cos_isoscelesExponent_mul_pi hk]
  have hk0 : k ≠ 0 := by linarith
  field_simp

end Exponent

end Complex
