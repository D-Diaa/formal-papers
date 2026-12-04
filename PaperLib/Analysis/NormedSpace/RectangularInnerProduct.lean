module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.OfNorm

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rectangular Orthogonality Bounds and Inner Product Space Characterization

Develops the Joly (1969) and del Río–Benítez (1977) characterization of real inner product spaces
via rectangular Birkhoff–James orthogonality bounds in arbitrary dimension without completeness or
finite-dimensionality hypotheses.

## Main declarations

* `NormedSpace.IsBirkhoffOrthogonal.norm_add_sq`,
  `NormedSpace.IsBirkhoffOrthogonal.norm_add_norm_le_sqrt_two_mul_norm_add`,
  `NormedSpace.IsBirkhoffOrthogonal.one_add_abs_div_norm_add_smul_le_sqrt_two`
* `NormedSpace.forall_isBirkhoffOrthogonal_norm_add_le_iff_forall_sphere_div_le`
* `NormedSpace.norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal`,
  `NormedSpace.norm_sub_eq_sqrt_two_of_isBirkhoffOrthogonal`,
  `NormedSpace.isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal`,
  `NormedSpace.isBirkhoffOrthogonal_sub_add_of_isBirkhoffOrthogonal`,
  `NormedSpace.isBirkhoffOrthogonal_symm_of_rect`
* `NormedSpace.norm_add_smul_sq_of_isBirkhoffOrthogonal_of_rect`,
  `NormedSpace.norm_add_sq_of_isBirkhoffOrthogonal_of_rect`
* `NormedSpace.parallelogram_law_of_rect`, `NormedSpace.parallelogram_law_of_sphere_rect`,
  `NormedSpace.innerProductSpaceOfRect`, `NormedSpace.innerProductSpaceOfSphereRect`,
  `NormedSpace.parallelogram_law_iff_forall_isBirkhoffOrthogonal_norm_add_le`,
  `NormedSpace.parallelogram_law_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two`,
  `NormedSpace.nonempty_innerProductSpace_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two`,
  `NormedSpace.exists_sphere_isBirkhoffOrthogonal_sqrt_two_lt_div_pi_fin_two`,
  `NormedSpace.not_nonempty_innerProductSpace_pi_fin_two`
-/

public section

open Filter Metric Real Set
open scoped InnerProductSpace Topology

namespace NormedSpace

private lemma inv_norm_smul_mem_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (ha : ‖a‖ ≠ 0) : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
    inv_mul_cancel₀ ha]

/-! ### Forward direction in real inner product spaces -/

section InnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, `IsBirkhoffOrthogonal ℝ x y` implies
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem IsBirkhoffOrthogonal.norm_add_sq {x y : E} (h : IsBirkhoffOrthogonal ℝ x y) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, isBirkhoffOrthogonal_iff_inner_eq_zero.mp h, mul_zero, add_zero]

/-- In a real inner product space, `IsBirkhoffOrthogonal ℝ x y` implies
`‖x‖ + ‖y‖ ≤ Real.sqrt 2 * ‖x + y‖`. -/
theorem IsBirkhoffOrthogonal.norm_add_norm_le_sqrt_two_mul_norm_add {x y : E}
    (h : IsBirkhoffOrthogonal ℝ x y) : ‖x‖ + ‖y‖ ≤ Real.sqrt 2 * ‖x + y‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), h.norm_add_sq]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- In a real inner product space, unit orthogonal vectors satisfy
`(1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2`. -/
theorem IsBirkhoffOrthogonal.one_add_abs_div_norm_add_smul_le_sqrt_two {x y : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hy : y ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ x y) (t : ℝ) : (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2 := by
  have hyx : IsBirkhoffOrthogonal ℝ y (t • x) :=
    (isBirkhoffOrthogonal_iff_inner_eq_zero.mpr <| by
      rw [real_inner_comm]; exact isBirkhoffOrthogonal_iff_inner_eq_zero.mp h).smul_right t
  have hle := hyx.norm_add_norm_le_sqrt_two_mul_norm_add
  rw [mem_sphere_zero_iff_norm.mp hy, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp hx, mul_one] at hle
  exact div_le_of_le_mul₀ (norm_nonneg _) (Real.sqrt_nonneg 2) hle

end InnerProduct

/-! ### Equivalence of homogeneous and unit-sphere rectangular bounds -/

section Equivalence

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real seminormed space, `IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ √2 * ‖a + b‖` is
equivalent to `(1 + |t|) / ‖y + t • x‖ ≤ √2` on unit orthogonal pairs. -/
theorem forall_isBirkhoffOrthogonal_norm_add_le_iff_forall_sphere_div_le :
    (∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖) ↔
      (∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        IsBirkhoffOrthogonal ℝ x y → ∀ t : ℝ, (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2) := by
  refine ⟨fun hrect x hx y hy hxy t ↦ ?_, fun hsph a b hab ↦ ?_⟩
  · have hle := hrect (t • x) y (hxy.smul_left t)
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hx, mul_one,
      mem_sphere_zero_iff_norm.mp hy, add_comm (|t|) 1, add_comm (t • x) y] at hle
    exact div_le_of_le_mul₀ (norm_nonneg _) (Real.sqrt_nonneg 2) hle
  · have hsqrt_ge : 1 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    rcases eq_or_ne ‖a‖ 0 with ha | ha
    · have h1 : ‖b‖ ≤ ‖a + b‖ := by simpa [ha] using norm_sub_le (a + b) a
      linarith [le_mul_of_one_le_left (norm_nonneg (a + b)) hsqrt_ge]
    rcases eq_or_ne ‖b‖ 0 with hb | hb
    · have h1 : ‖a‖ ≤ ‖a + b‖ := by simpa [hb] using norm_sub_le (a + b) b
      linarith [le_mul_of_one_le_left (norm_nonneg (a + b)) hsqrt_ge]
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) ha.symm
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) hb.symm
    let t : ℝ := ‖a‖ / ‖b‖
    have hcomb : ‖b‖⁻¹ • b + t • (‖a‖⁻¹ • a) = ‖b‖⁻¹ • (a + b) := by
      rw [smul_smul, show t * ‖a‖⁻¹ = ‖b‖⁻¹ by dsimp [t]; field_simp [ha, hb], add_comm, ← smul_add]
    have ha_le : ‖a‖ ≤ ‖a + b‖ := by simpa using isBirkhoffOrthogonal_def.mp hab 1
    have hden_pos : 0 < ‖‖b‖⁻¹ • b + t • (‖a‖⁻¹ • a)‖ := by
      rw [hcomb, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      exact mul_pos (inv_pos.mpr hb_pos) (ha_pos.trans_le ha_le)
    have hbound := (div_le_iff₀ hden_pos).mp (hsph _ (inv_norm_smul_mem_sphere ha) _
      (inv_norm_smul_mem_sphere hb) (hab.smul ‖a‖⁻¹ ‖b‖⁻¹) t)
    rw [abs_of_pos (div_pos ha_pos hb_pos), hcomb, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound hb_pos.le
    rwa [show ‖b‖ * (1 + ‖a‖ / ‖b‖) = ‖a‖ + ‖b‖ by field_simp [hb]; ring,
      show ‖b‖ * (Real.sqrt 2 * (‖b‖⁻¹ * ‖a + b‖)) = Real.sqrt 2 * ‖a + b‖ by
        field_simp [hb]] at hmul

end Equivalence

/-! ### Joly's diagonal and symmetry properties -/

section Joly

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma joly_duality_coords
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) :
    ‖u + v‖ = Real.sqrt 2 ∧ IsBirkhoffOrthogonal ℝ (u + v) (u - v) := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  set s : ℝ := ‖u + v‖
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_ge : Real.sqrt 2 ≤ s := by have := hrect u v h; rw [hu1, hv1] at this; nlinarith
  have hs_pos : 0 < s := hsqrt_pos.trans_le hs_ge
  obtain ⟨g, hg_norm, hguv⟩ := exists_dual_vector ℝ (u + v) hs_pos.ne'
  have hsum : g u + g v = s := by simpa [map_add] using hguv
  have hgu_le : g u ≤ 1 := (le_abs_self _).trans <| by simpa [hg_norm, hu1] using g.le_opNorm u
  have hgv_le : g v ≤ 1 := (le_abs_self _).trans <| by simpa [hg_norm, hv1] using g.le_opNorm v
  have hsqrt_gt_one : 1 < Real.sqrt 2 := by nlinarith
  have hgu_pos : 0 < g u := by linarith
  have hgv_pos : 0 < g v := by linarith
  let q : E := g u • v - g v • u
  have huvq : IsBirkhoffOrthogonal ℝ (u + v) q := by
    refine isBirkhoffOrthogonal_def.mpr fun c ↦ ?_
    have hgq : g q = 0 := by simp only [q, map_sub, map_smul, smul_eq_mul]; ring
    have h1 : g (u + v + c • q) = ‖u + v‖ := by
      rw [map_add, map_smul, hgq, smul_zero, add_zero]; exact hguv
    calc ‖u + v‖ = g (u + v + c • q) := h1.symm
      _ ≤ |g (u + v + c • q)| := le_abs_self _
      _ = ‖g (u + v + c • q)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖u + v + c • q‖ := g.le_opNorm _
      _ = ‖u + v + c • q‖ := by rw [hg_norm, one_mul]
  have hq_lower : s ≤ Real.sqrt 2 * ‖q‖ := by
    have h1 := hrect (g v • u) (g u • (-v)) ((isBirkhoffOrthogonal_neg_right.mpr h).smul _ _)
    rw [show g v • u + g u • (-v) = -q by simp only [q, smul_neg]; abel, norm_neg, norm_smul,
      norm_smul, norm_neg, hu1, hv1, Real.norm_of_nonneg hgv_pos.le,
      Real.norm_of_nonneg hgu_pos.le, mul_one, mul_one] at h1; linarith
  have hq_v : g v * s + ‖q‖ ≤ Real.sqrt 2 * s := by
    have h1 := hrect (g v • (u + v)) q (huvq.smul_left _)
    rwa [show g v • (u + v) + q = s • v by simp only [q, ← hsum, add_smul, smul_add]; abel,
      norm_smul, norm_smul, hv1, Real.norm_of_nonneg hgv_pos.le,
      Real.norm_of_nonneg hs_pos.le, mul_one] at h1
  have hq_u : g u * s + ‖q‖ ≤ Real.sqrt 2 * s := by
    have h1 := hrect (g u • (u + v)) (-q) ((isBirkhoffOrthogonal_neg_right.mpr huvq).smul_left _)
    rwa [show g u • (u + v) + (-q) = s • u by simp only [q, ← hsum, add_smul, smul_add]; abel,
      norm_smul, norm_neg, norm_smul, hu1, Real.norm_of_nonneg hgu_pos.le,
      Real.norm_of_nonneg hs_pos.le, mul_one] at h1
  have hs_le : s ≤ Real.sqrt 2 := by
    have h2q : Real.sqrt 2 * s ≤ 2 * ‖q‖ := by nlinarith
    have hadd : (g u + g v) * s + 2 * ‖q‖ ≤ 2 * Real.sqrt 2 * s := by linarith
    rw [hsum] at hadd; nlinarith
  have hs_eq : s = Real.sqrt 2 := le_antisymm hs_le hs_ge
  refine ⟨hs_eq, ?_⟩; rw [hs_eq] at hq_lower hq_v hq_u hsum
  have hq1 : 1 ≤ ‖q‖ := by nlinarith
  have hgu_eq : g u = g v := by nlinarith
  rw [show q = (-g u) • (u - v) by simp only [q, hgu_eq, neg_smul, smul_sub]; abel] at huvq
  exact (isBirkhoffOrthogonal_smul_right_iff (neg_ne_zero.mpr hgu_pos.ne')).mp huvq

/-- Under the rectangular bound, unit orthogonal vectors `u, v` satisfy `‖u + v‖ = √2`. -/
theorem norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) : ‖u + v‖ = Real.sqrt 2 :=
  (joly_duality_coords hrect hu hv h).1

/-- Under the rectangular bound, unit orthogonal vectors `u, v` satisfy `‖u - v‖ = √2`. -/
theorem norm_sub_eq_sqrt_two_of_isBirkhoffOrthogonal
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) : ‖u - v‖ = Real.sqrt 2 := by
  have hv_neg : -v ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hv
  simpa [sub_eq_add_neg] using norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal hrect hu hv_neg
    (isBirkhoffOrthogonal_neg_right.mpr h)

/-- Under the rectangular bound, unit orthogonal `u, v` satisfy `(u + v) ⊥ (u - v)`. -/
theorem isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) : IsBirkhoffOrthogonal ℝ (u + v) (u - v) :=
  (joly_duality_coords hrect hu hv h).2

/-- Under the rectangular bound, unit orthogonal `u, v` satisfy `(u - v) ⊥ (u + v)`. -/
theorem isBirkhoffOrthogonal_sub_add_of_isBirkhoffOrthogonal
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (h : IsBirkhoffOrthogonal ℝ u v) : IsBirkhoffOrthogonal ℝ (u - v) (u + v) := by
  have hv_neg : -v ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hv
  simpa [sub_eq_add_neg] using isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal hrect hu
    hv_neg (isBirkhoffOrthogonal_neg_right.mpr h)

/-- Under the rectangular bound, Birkhoff--James orthogonality is symmetric. -/
theorem isBirkhoffOrthogonal_symm_of_rect
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {a b : E} (h : IsBirkhoffOrthogonal ℝ a b) : IsBirkhoffOrthogonal ℝ b a := by
  rcases eq_or_ne ‖a‖ 0 with ha | ha
  · exact isBirkhoffOrthogonal_def.mpr fun c ↦ by
      have hca : ‖c • a‖ = 0 := by rw [norm_smul, ha, mul_zero]
      simpa [hca] using norm_sub_le (b + c • a) (c • a)
  rcases eq_or_ne ‖b‖ 0 with hb | hb
  · exact isBirkhoffOrthogonal_of_norm_eq_zero hb a
  let u := ‖a‖⁻¹ • a; let v := ‖b‖⁻¹ • b
  have hu := inv_norm_smul_mem_sphere ha; have hv := inv_norm_smul_mem_sphere hb
  have huv := h.smul ‖a‖⁻¹ ‖b‖⁻¹
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt_inv : ‖(Real.sqrt 2)⁻¹‖ = (Real.sqrt 2)⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  let x := (Real.sqrt 2)⁻¹ • (u + v); let y := (Real.sqrt 2)⁻¹ • (v - u)
  have hx : x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hsqrt_inv,
      norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal hrect hu hv huv, inv_mul_cancel₀ hsqrt_ne]
  have hy : y ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hsqrt_inv, ← norm_neg (v - u), neg_sub,
      norm_sub_eq_sqrt_two_of_isBirkhoffOrthogonal hrect hu hv huv, inv_mul_cancel₀ hsqrt_ne]
  have hxy : IsBirkhoffOrthogonal ℝ x y := by
    have hneg : IsBirkhoffOrthogonal ℝ (u + v) (v - u) := by
      simpa [neg_sub] using isBirkhoffOrthogonal_neg_right.mpr
        (isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal hrect hu hv huv)
    exact hneg.smul _ _
  have hxy_orth := isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal hrect hx hy hxy
  rw [show x + y = (2 * (Real.sqrt 2)⁻¹) • v by
      simp only [x, y, ← smul_add, show u + v + (v - u) = (2 : ℝ) • v by module, smul_smul,
        mul_comm],
    show x - y = (2 * (Real.sqrt 2)⁻¹) • u by
      simp only [x, y, ← smul_sub, show u + v - (v - u) = (2 : ℝ) • u by module, smul_smul,
        mul_comm]] at hxy_orth
  have hc : 2 * (Real.sqrt 2)⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hsqrt_ne)
  simpa [u, v, smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb] using
    ((isBirkhoffOrthogonal_smul_left_iff hc).mp
      ((isBirkhoffOrthogonal_smul_right_iff hc).mp hxy_orth)).smul ‖b‖ ‖a‖

end Joly

/-! ### del Río–Benítez differential system and Pythagorean identity -/

section DelRioBenitez

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma rect_perturbation_coeff_bounds
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ Metric.sphere (0 : E) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : E) 1)
    (huv₀ : IsBirkhoffOrthogonal ℝ u₀ v₀) {h β : ℝ} (hh : |h| ≤ 1 / 4)
    (hwz : IsBirkhoffOrthogonal ℝ (u₀ + h • v₀) (v₀ - β • u₀)) :
    1 ≤ 1 + h * β ∧ 0 ≤ h * β ∧ |β| < 1 ∧ 1 ≤ ‖u₀ + h • v₀‖ ∧ ‖u₀ + h • v₀‖ ≤ 1 + h * β ∧
      1 ≤ ‖v₀ - β • u₀‖ ∧ ‖v₀ - β • u₀‖ ≤ 1 + h * β := by
  have hu₀1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
  have hv₀1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀
  have hv₀u₀ := isBirkhoffOrthogonal_symm_of_rect hrect huv₀
  have hzw := isBirkhoffOrthogonal_symm_of_rect hrect hwz
  let w : E := u₀ + h • v₀; let z : E := v₀ - β • u₀; let Δ : ℝ := 1 + h * β
  have hΔu : Δ • u₀ = w - h • z := by simp only [w, z, Δ]; module
  have hΔv : Δ • v₀ = β • w + z := by simp only [w, z, Δ]; module
  have hw_ge : 1 ≤ ‖w‖ := by simpa [w, hu₀1] using isBirkhoffOrthogonal_def.mp huv₀ h
  have hz_ge : 1 ≤ ‖z‖ := by
    simpa [z, hv₀1, sub_eq_add_neg, neg_smul] using isBirkhoffOrthogonal_def.mp hv₀u₀ (-β)
  have hβ_le_z : |β| ≤ ‖z‖ := by
    have h1 := isBirkhoffOrthogonal_def.mp (huv₀.smul_left (-β)) 1
    rwa [show (-β) • u₀ + (1 : ℝ) • v₀ = z by simp only [z]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, hu₀1, mul_one] at h1
  have hw_le_Δ : ‖w‖ ≤ |Δ| := by
    have h1 := isBirkhoffOrthogonal_def.mp hwz (-h)
    rwa [show w + (-h) • z = Δ • u₀ by rw [hΔu]; module,
      norm_smul, Real.norm_eq_abs, hu₀1, mul_one] at h1
  have hz_le_Δ : ‖z‖ ≤ |Δ| := by
    have h1 := isBirkhoffOrthogonal_def.mp hzw β
    rwa [show z + β • w = Δ • v₀ by rw [hΔv]; module,
      norm_smul, Real.norm_eq_abs, hv₀1, mul_one] at h1
  have hw_tri : ‖w‖ ≤ 1 + |h| := (norm_add_le u₀ (h • v₀)).trans_eq
    (by rw [hu₀1, norm_smul, Real.norm_eq_abs, hv₀1, mul_one])
  have hΔ_tri : |Δ| ≤ ‖w‖ + |h| * ‖z‖ := by
    have hn : ‖Δ • u₀‖ = ‖w - h • z‖ := congrArg norm hΔu
    rw [norm_smul, Real.norm_eq_abs, hu₀1, mul_one] at hn
    exact hn.symm ▸ (norm_sub_le w (h • z)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hΔ_bound : |Δ| ≤ 5 / 3 := by
    have hmul : |h| * ‖z‖ ≤ |h| * |Δ| := mul_le_mul_of_nonneg_left hz_le_Δ (abs_nonneg h)
    nlinarith [abs_nonneg h, abs_nonneg Δ]
  have hβ_bound : |β| ≤ 5 / 3 := hβ_le_z.trans (hz_le_Δ.trans hΔ_bound)
  have hΔ_pos : 0 < Δ := by
    have hprod : |h * β| ≤ 5 / 12 := by rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg β]
    linarith [(abs_le.mp hprod).1]
  have hΔ_ge : 1 ≤ Δ := by linarith [hw_ge, hw_le_Δ, abs_of_pos hΔ_pos]
  have hhβ_nonneg : 0 ≤ h * β := by dsimp [Δ] at hΔ_ge; linarith
  have hhβ_abs : h * β = |h| * |β| := by rw [← abs_mul, abs_of_nonneg hhβ_nonneg]
  have hβ_lt_one : |β| < 1 := by
    have h1 := hrect (β • w) z (hwz.smul_left β)
    rw [← hΔv, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hΔ_pos.le,
      hv₀1, mul_one] at h1
    have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h4 : (1 - Real.sqrt 2 * |h|) * |β| ≤ Real.sqrt 2 - 1 := by
      have : Δ = 1 + |h| * |β| := by simp only [Δ, hhβ_abs]
      nlinarith [abs_nonneg β, hw_ge, hz_ge]
    nlinarith [abs_nonneg β, abs_nonneg h]
  refine ⟨hΔ_ge, hhβ_nonneg, hβ_lt_one, hw_ge, ?_, hz_ge, ?_⟩ <;> linarith [abs_of_pos hΔ_pos]

private lemma rect_perturbation_bound
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ Metric.sphere (0 : E) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : E) 1)
    (huv₀ : IsBirkhoffOrthogonal ℝ u₀ v₀) {h β : ℝ} (hh : |h| ≤ 1 / 4)
    (hwz : IsBirkhoffOrthogonal ℝ (u₀ + h • v₀) (v₀ - β • u₀)) :
    |β| ≤ 2 * |h| ∧ |β - h| ≤ 4 * h ^ 2 ∧ 1 ≤ ‖u₀ + h • v₀‖ ∧ ‖u₀ + h • v₀‖ ≤ 1 + 2 * h ^ 2 ∧
      1 ≤ ‖v₀ - β • u₀‖ ∧ ‖v₀ - β • u₀‖ ≤ 1 + 2 * h ^ 2 := by
  obtain ⟨hΔ_ge, hhβ_nonneg, hβ_lt_one, hw_ge, hw_le_Δ, hz_ge, hz_le_Δ⟩ :=
    rect_perturbation_coeff_bounds hrect hu₀ hv₀ huv₀ hh hwz
  let w : E := u₀ + h • v₀; let z : E := v₀ - β • u₀; let Δ : ℝ := 1 + h * β
  have hw_pos : 0 < ‖w‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hΔ_pos : 0 < Δ := by linarith
  let a₁ := ‖w‖⁻¹; let a₂ := ‖z‖⁻¹; let uh := a₁ • w; let vh := a₂ • z
  have huhvh := hwz.smul a₁ a₂
  have huh := inv_norm_smul_mem_sphere hw_pos.ne'; have hvh := inv_norm_smul_mem_sphere hz_pos.ne'
  have huh_add := norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal hrect huh hvh huhvh
  have huh_sub := norm_sub_eq_sqrt_two_of_isBirkhoffOrthogonal hrect huh hvh huhvh
  have hu₀_add := norm_add_eq_sqrt_two_of_isBirkhoffOrthogonal hrect hu₀ hv₀ huv₀
  have hu₀_sub := norm_sub_eq_sqrt_two_of_isBirkhoffOrthogonal hrect hu₀ hv₀ huv₀
  have haddsub := isBirkhoffOrthogonal_add_sub_of_isBirkhoffOrthogonal hrect hu₀ hv₀ huv₀
  have hsubadd := isBirkhoffOrthogonal_sub_add_of_isBirkhoffOrthogonal hrect hu₀ hv₀ huv₀
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc₁_le : a₁ * (1 + h) + a₂ * (1 - β) ≤ 2 := by
    let c := (a₁ * (1 + h) + a₂ * (1 - β)) / 2; let d := (a₁ * (1 - h) - a₂ * (1 + β)) / 2
    have h1 := isBirkhoffOrthogonal_def.mp (haddsub.smul_left c) d
    rw [show c • (u₀ + v₀) + d • (u₀ - v₀) = uh + vh by simp only [uh, vh, w, z, c, d]; module,
      huh_add, norm_smul, Real.norm_eq_abs, hu₀_add] at h1
    have h2 : (a₁ * (1 + h) + a₂ * (1 - β)) / 2 ≤ 1 := (abs_le.mp (by nlinarith : |c| ≤ 1)).2
    linarith
  have hd₂_le : a₁ * (1 - h) + a₂ * (1 + β) ≤ 2 := by
    let c := (a₁ * (1 + h) - a₂ * (1 - β)) / 2; let d := (a₁ * (1 - h) + a₂ * (1 + β)) / 2
    have h1 := isBirkhoffOrthogonal_def.mp (hsubadd.smul_left d) c
    rw [show d • (u₀ - v₀) + c • (u₀ + v₀) = uh - vh by simp only [uh, vh, w, z, c, d]; module,
      huh_sub, norm_smul, Real.norm_eq_abs, hu₀_sub] at h1
    have h2 : (a₁ * (1 - h) + a₂ * (1 + β)) / 2 ≤ 1 := (abs_le.mp (by nlinarith : |d| ≤ 1)).2
    linarith
  have ha₁_ge : Δ⁻¹ ≤ a₁ := (inv_le_inv₀ hΔ_pos hw_pos).mpr hw_le_Δ
  have ha₂_ge : Δ⁻¹ ≤ a₂ := (inv_le_inv₀ hΔ_pos hz_pos).mpr hz_le_Δ
  have hlin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : a₁ * x + a₂ * y ≤ 2) : x + y ≤ 2 * Δ := by
    have hb : Δ⁻¹ * x + Δ⁻¹ * y ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha₁_ge hx, mul_le_mul_of_nonneg_right ha₂_ge hy]
    have hm := mul_le_mul_of_nonneg_left hb hΔ_pos.le
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul, one_mul,
      mul_comm Δ 2] at hm
  have hmul_pos := hlin (by linarith [(abs_le.mp hh).1])
    (by linarith [(abs_lt.mp hβ_lt_one).2]) hc₁_le
  have hmul_neg := hlin (by linarith [(abs_le.mp hh).2])
    (by linarith [(abs_lt.mp hβ_lt_one).1]) hd₂_le
  have hhβ_abs : h * β = |h| * |β| := by rw [← abs_mul, abs_of_nonneg hhβ_nonneg]
  have hdiff_le : |β - h| ≤ 2 * |h| * |β| := abs_le.mpr
    ⟨by simp only [Δ, hhβ_abs] at hmul_pos; linarith,
     by simp only [Δ, hhβ_abs] at hmul_neg; linarith⟩
  have hβ_le_2h : |β| ≤ 2 * |h| := by
    have htri : |β| ≤ |h| + |β - h| := by simpa [sub_add_cancel] using abs_add_le h (β - h)
    nlinarith [abs_nonneg h, abs_nonneg β]
  have hsq : |h| * |h| = h ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  have hdiff_le_sq : |β - h| ≤ 4 * h ^ 2 := by nlinarith [abs_nonneg h]
  have hΔ_le_sq : Δ ≤ 1 + 2 * h ^ 2 := by
    have : Δ = 1 + |h| * |β| := by simp only [Δ, hhβ_abs]
    nlinarith [abs_nonneg h]
  exact ⟨hβ_le_2h, hdiff_le_sq, hw_ge, by linarith, hz_ge, by linarith⟩

private lemma orthSlope_of_not_orth {u v : E} {t : ℝ}
    (hne : ¬ IsBirkhoffOrthogonal ℝ (u + t • v) u) :
    ∃ α : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α • u) := by
  obtain ⟨c, hc⟩ := exists_isBirkhoffOrthogonal_add_smul (𝕜 := ℝ) (u + t • v) v
  rw [show c • (u + t • v) + v = c • u + (1 + c * t) • v by module] at hc
  have h1ct : 1 + c * t ≠ 0 := fun h0 ↦ by
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul, add_zero] at h0; exact one_ne_zero h0
    rw [h0, zero_smul, add_zero] at hc
    exact hne ((isBirkhoffOrthogonal_smul_right_iff hc_ne).mp hc)
  refine ⟨-(c / (1 + c * t)), ?_⟩
  have hs := hc.smul_right (1 + c * t)⁻¹
  rwa [show (1 + c * t)⁻¹ • (c • u + (1 + c * t) • v) = v - (-(c / (1 + c * t))) • u by
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h1ct, one_smul]
    rw [add_comm, sub_eq_add_neg, neg_smul, neg_neg, div_eq_inv_mul]] at hs

private lemma rect_small_step_norm_le
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ Metric.sphere (0 : E) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : E) 1)
    (huv₀ : IsBirkhoffOrthogonal ℝ u₀ v₀) {h : ℝ} (hh : |h| ≤ 1 / 4) :
    ‖u₀ + h • v₀‖ ≤ 1 + 2 * h ^ 2 := by
  obtain ⟨β, hβ⟩ := orthSlope_of_not_orth fun h1 ↦ by
    have h2 := isBirkhoffOrthogonal_def.mp (isBirkhoffOrthogonal_symm_of_rect hrect h1) (-1)
    rw [show u₀ + (-1 : ℝ) • (u₀ + h • v₀) = -(h • v₀) by module, norm_neg, norm_smul,
      Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hu₀,
      mem_sphere_zero_iff_norm.mp hv₀, mul_one] at h2; linarith
  exact (rect_perturbation_bound hrect hu₀ hv₀ huv₀ hh hβ).2.2.2.1

private lemma isBirkhoffOrthogonal_linearComb_fst_eq_zero
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ Metric.sphere (0 : E) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : E) 1)
    (huv₀ : IsBirkhoffOrthogonal ℝ u₀ v₀) {a b : ℝ}
    (horth : IsBirkhoffOrthogonal ℝ u₀ (a • u₀ + b • v₀)) : a = 0 := by
  by_contra ha; let r : ℝ := a⁻¹ * b
  have h1 : IsBirkhoffOrthogonal ℝ u₀ (u₀ + r • v₀) := by
    have h2 := horth.smul_right a⁻¹
    rwa [show a⁻¹ • (a • u₀ + b • v₀) = u₀ + r • v₀ by
      simp only [r, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]] at h2
  let K : ℝ := |r| + 1; have hK : 1 ≤ K := by linarith [abs_nonneg r]
  let s : ℝ := 1 / (16 * K ^ 2); have hs_pos : 0 < s := by positivity
  have hsK : s * K ^ 2 = 1 / 16 := by dsimp [s]; field_simp [show K ≠ 0 by linarith]
  have hs_le : s ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [one_le_pow₀ hK (n := 2)]
  have h1ms : 1 / 2 ≤ 1 - s := by linarith
  let h : ℝ := -(s * r) / (1 - s)
  have hh_le : |h| ≤ 1 / 4 := by
    have hrK : |r| ≤ K ^ 2 := by nlinarith
    have hsr : s * |r| ≤ 1 / 16 := by nlinarith
    rw [show |h| = s * |r| / (1 - s) by
      simp only [h, abs_div, abs_neg, abs_mul, abs_of_pos hs_pos,
        abs_of_pos (by linarith : 0 < 1 - s)], div_le_iff₀ (by linarith)]; linarith
  have hstep := rect_small_step_norm_le hrect hu₀ hv₀ huv₀ hh_le
  have h2 := isBirkhoffOrthogonal_def.mp h1 (-s)
  rw [show u₀ + (-s) • (u₀ + r • v₀) = (1 - s) • (u₀ + h • v₀) by
      simp only [h, smul_add, smul_smul]
      rw [← (show (-s) * r = (1 - s) * (-(s * r) / (1 - s)) by
        field_simp [show 1 - s ≠ 0 by linarith])]; module,
    mem_sphere_zero_iff_norm.mp hu₀, norm_smul, Real.norm_of_nonneg (by linarith)] at h2
  have hbound : (1 - s) * (1 + 2 * h ^ 2) < 1 := by
    have hcalc : (1 - s) * (1 + 2 * h ^ 2) = 1 - s + 2 * s ^ 2 * r ^ 2 / (1 - s) := by
      dsimp [h]; field_simp [show 1 - s ≠ 0 by linarith]
    have hr2 : r ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
    have hsr : 2 * s ^ 2 * r ^ 2 ≤ s / 8 := by nlinarith [sq_nonneg s]
    have hdiv : 2 * s ^ 2 * r ^ 2 / (1 - s) ≤ s / 4 :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 1 - s); linarith

private lemma exists_orthSlope
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (t : ℝ) :
    ∃ α : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α • u) ∧ 0 ≤ t * α := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hvu := isBirkhoffOrthogonal_symm_of_rect hrect huv
  obtain ⟨α, hα⟩ := orthSlope_of_not_orth fun h1 ↦ by
    have h2 : IsBirkhoffOrthogonal ℝ u ((1 : ℝ) • u + t • v) := by
      simpa using isBirkhoffOrthogonal_symm_of_rect hrect h1
    exact one_ne_zero (isBirkhoffOrthogonal_linearComb_fst_eq_zero hrect hu hv huv h2)
  refine ⟨α, hα, ?_⟩; by_contra hneg
  have hlt : t * α < 0 := lt_of_not_ge hneg
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
  have hw_ge : 1 ≤ ‖u + t • v‖ := by simpa [hu1] using isBirkhoffOrthogonal_def.mp huv t
  have hΔ_ge : 1 ≤ |1 + t * α| := by
    have h1 := isBirkhoffOrthogonal_def.mp hα (-t)
    rw [show (u + t • v) + (-t) • (v - α • u) = (1 + t * α) • u by module, norm_smul,
      Real.norm_eq_abs, hu1, mul_one] at h1; exact hw_ge.trans h1
  have htα_le : t * α ≤ -2 := by
    by_contra hgt; have : |1 + t * α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
  have hnorm_t : |t| ≤ ‖u + t • v‖ := by
    have h1 := isBirkhoffOrthogonal_def.mp (hvu.smul_left t) 1
    rwa [norm_smul, Real.norm_eq_abs, hv1, mul_one, one_smul, add_comm] at h1
  have hstep := isBirkhoffOrthogonal_def.mp hα α⁻¹
  rw [show (u + t • v) + α⁻¹ • (v - α • u) = (t + α⁻¹) • v by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, add_smul]; abel,
    norm_smul, Real.norm_eq_abs, hv1, mul_one] at hstep
  have hsq_lt : (t + α⁻¹) ^ 2 < t ^ 2 := by
    have hd : (t + α⁻¹) ^ 2 - t ^ 2 = (2 * (t * α) + 1) / α ^ 2 := by field_simp [hα_ne]; ring
    have : (2 * (t * α) + 1) / α ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hα_ne)
    linarith
  have habs_lt : |t + α⁻¹| < |t| := sq_lt_sq.mp hsq_lt; linarith

private lemma eventually_abs_sub_mul_le (t₀ A c : ℝ) (hc : 0 < c) :
    ∀ᶠ s in 𝓝 t₀, |s - t₀| * A ≤ c := by
  refine Metric.eventually_nhds_iff.mpr ⟨c / (|A| + 1), by positivity, fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs
  calc |s - t₀| * A ≤ |s - t₀| * (|A| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self A]) (abs_nonneg _)
    _ ≤ (c / (|A| + 1)) * (|A| + 1) := mul_le_mul_of_nonneg_right hs.le (by positivity)
    _ = c := div_mul_cancel₀ _ (by positivity)

private lemma hasDerivAt_of_quadratic_bound {f : ℝ → ℝ} {L t₀ : ℝ}
    (hbound : ∃ C ≥ 0, ∀ᶠ s in 𝓝 t₀, |f s - f t₀ - (s - t₀) * L| ≤ C * (s - t₀) ^ 2) :
    HasDerivAt f L t₀ := by
  rw [hasDerivAt_iff_tendsto]; obtain ⟨C, _, hb⟩ := hbound
  have hev : ∀ᶠ s in 𝓝 t₀, ‖s - t₀‖⁻¹ * ‖f s - f t₀ - (s - t₀) • L‖ ≤ C * |s - t₀| := by
    refine hb.mono fun s h1 ↦ ?_; simp only [Real.norm_eq_abs, smul_eq_mul]
    rcases eq_or_ne (s - t₀) 0 with h0 | hne
    · simp [h0]
    · have hp : 0 < |s - t₀| := abs_pos.mpr hne
      calc |s - t₀|⁻¹ * |f s - f t₀ - (s - t₀) * L| ≤ |s - t₀|⁻¹ * (C * (s - t₀) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hp.le)
        _ = C * |s - t₀| := by rw [← sq_abs (s - t₀)]; field_simp [hp.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (by fun_prop : Continuous (fun s : ℝ ↦ C * |s - t₀|)).tendsto t₀)
    (Eventually.of_forall fun _ ↦ by positivity) hev

private lemma orthSlope_step_bounds
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (α : ℝ → ℝ)
    (hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t) (t₀ : ℝ) :
    ∀ᶠ s in 𝓝 t₀,
      let φ₀ := ‖u + t₀ • v‖; let ψ₀ := ‖v - α t₀ • u‖; let Δ₀ := 1 + t₀ * α t₀
      let h := (s - t₀) * ψ₀ / ((1 + s * α t₀) * φ₀)
      let β := (α s - α t₀) * φ₀ / ((1 + t₀ * α s) * ψ₀)
      let wn := ‖φ₀⁻¹ • (u + t₀ • v) + h • (ψ₀⁻¹ • (v - α t₀ • u))‖
      let zn := ‖ψ₀⁻¹ • (v - α t₀ • u) - β • (φ₀⁻¹ • (u + t₀ • v))‖
      1 / 2 ≤ 1 + s * α t₀ ∧ 1 + s * α t₀ ≤ Δ₀ + 1 / 2 ∧
      1 / 2 ≤ 1 + t₀ * α s ∧ 1 + t₀ * α s ≤ Δ₀ + 1 / 2 ∧
      |h| ≤ 2 * ψ₀ * |s - t₀| ∧ |h| ≤ 1 / 4 ∧ |β| ≤ 2 * |h| ∧ |β - h| ≤ 4 * h ^ 2 ∧
      ‖u + s • v‖ = ((1 + s * α t₀) * φ₀ / Δ₀) * wn ∧
      ‖v - α s • u‖ = ((1 + t₀ * α s) * ψ₀ / Δ₀) * zn ∧
      0 ≤ wn - 1 ∧ wn - 1 ≤ 2 * h ^ 2 ∧ 0 ≤ zn - 1 ∧ zn - 1 ≤ 2 * h ^ 2 ∧
      |α s - α t₀| ≤ 8 * ψ₀ ^ 2 * Δ₀ * |s - t₀| := by
  have hu1 := mem_sphere_zero_iff_norm.mp hu; have hv1 := mem_sphere_zero_iff_norm.mp hv
  have hvu := isBirkhoffOrthogonal_symm_of_rect hrect huv
  set φ₀ := ‖u + t₀ • v‖; set ψ₀ := ‖v - α t₀ • u‖; set Δ₀ := 1 + t₀ * α t₀
  have hφ0_ge : 1 ≤ φ₀ := by simpa [φ₀, hu1] using isBirkhoffOrthogonal_def.mp huv t₀
  have hψ0_ge : 1 ≤ ψ₀ := by
    simpa [ψ₀, hv1, sub_eq_add_neg, neg_smul] using isBirkhoffOrthogonal_def.mp hvu (-α t₀)
  have hΔ0_ge : 1 ≤ Δ₀ := by linarith [(hα t₀).2]
  have hφ0_pos : 0 < φ₀ := by linarith
  have hψ0_pos : 0 < ψ₀ := by linarith
  have hΔ0_pos : 0 < Δ₀ := by linarith
  set w₀ := u + t₀ • v; set z₀ := v - α t₀ • u; set u₀ := φ₀⁻¹ • w₀; set v₀ := ψ₀⁻¹ • z₀
  have hu₀ := inv_norm_smul_mem_sphere hφ0_pos.ne' (a := w₀)
  have hv₀ := inv_norm_smul_mem_sphere hψ0_pos.ne' (a := z₀)
  have hu₀v₀ : IsBirkhoffOrthogonal ℝ u₀ v₀ := (hα t₀).1.smul φ₀⁻¹ ψ₀⁻¹
  have hev1 := eventually_abs_sub_mul_le t₀ |α t₀| (1 / 2) (by norm_num)
  have hev2 := eventually_abs_sub_mul_le t₀ (2 * ψ₀) (1 / 4) (by norm_num)
  have hev3 := eventually_abs_sub_mul_le t₀ (4 * ψ₀ ^ 2 * |t₀|) (1 / 2) (by norm_num)
  have hev4 := eventually_abs_sub_mul_le t₀ (8 * ψ₀ ^ 2 * Δ₀ * |t₀|) (1 / 2) (by norm_num)
  refine (hev1.and (hev2.and (hev3.and hev4))).mono fun s ⟨hs1, hs2, hs3, hs4⟩ ↦ ?_
  set h := (s - t₀) * ψ₀ / ((1 + s * α t₀) * φ₀)
  have hs1' : |(s - t₀) * α t₀| ≤ 1 / 2 := by rw [abs_mul]; exact hs1
  have hD_split : 1 + s * α t₀ = Δ₀ + (s - t₀) * α t₀ := by dsimp [Δ₀]; ring
  have hD_lo : 1 / 2 ≤ 1 + s * α t₀ := by rw [hD_split]; linarith [(abs_le.mp hs1').1]
  have hD_hi : 1 + s * α t₀ ≤ Δ₀ + 1 / 2 := by rw [hD_split]; linarith [(abs_le.mp hs1').2]
  have hD_pos : 0 < 1 + s * α t₀ := by linarith
  have hh_bound : |h| ≤ 2 * ψ₀ * |s - t₀| := by
    have hdp := mul_pos hD_pos hφ0_pos
    have hdg : 1 / 2 ≤ (1 + s * α t₀) * φ₀ :=
      (by ring : (1 / 2 : ℝ) = (1 / 2) * 1).symm ▸ mul_le_mul hD_lo hφ0_ge zero_le_one hD_pos.le
    rw [show |h| = |s - t₀| * ψ₀ / ((1 + s * α t₀) * φ₀) by
      dsimp [h]; rw [abs_div, abs_mul, abs_of_pos hψ0_pos, abs_of_pos hdp], div_le_iff₀ hdp]
    exact (by ring : |s - t₀| * ψ₀ = 2 * ψ₀ * |s - t₀| * (1 / 2)).symm ▸
      mul_le_mul_of_nonneg_left hdg (by positivity)
  have hh_quarter : |h| ≤ 1 / 4 := by linarith [mul_comm (|s - t₀|) (2 * ψ₀)]
  have hw_eq : u + s • v = ((1 + s * α t₀) * φ₀ / Δ₀) • (u₀ + h • v₀) := by
    apply smul_right_injective E hΔ0_pos.ne'; dsimp only
    rw [show Δ₀ • (u + s • v) = (1 + s * α t₀) • w₀ + (s - t₀) • z₀ by
      simp only [w₀, z₀, Δ₀]; module]
    simp only [u₀, v₀, h, smul_add, smul_smul]
    rw [show Δ₀ * ((1 + s * α t₀) * φ₀ / Δ₀ * φ₀⁻¹) = 1 + s * α t₀ by
        field_simp [hΔ0_pos.ne', hφ0_pos.ne'],
      show Δ₀ * ((1 + s * α t₀) * φ₀ / Δ₀ *
        (((s - t₀) * ψ₀ / ((1 + s * α t₀) * φ₀)) * ψ₀⁻¹)) = s - t₀ by
        field_simp [hΔ0_pos.ne', hφ0_pos.ne', hψ0_pos.ne', hD_pos.ne']]
  have hφs : ‖u + s • v‖ = ((1 + s * α t₀) * φ₀ / Δ₀) * ‖u₀ + h • v₀‖ := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have horth_base : IsBirkhoffOrthogonal ℝ (u₀ + h • v₀) (v - α s • u) :=
    (isBirkhoffOrthogonal_smul_left_iff (by positivity)).mp (hw_eq ▸ (hα s).1)
  have hΔv_eq : Δ₀ • (v - α s • u) = (α t₀ - α s) • w₀ + (1 + t₀ * α s) • z₀ := by
    simp only [w₀, z₀, Δ₀]; module
  have h1pt_ne : 1 + t₀ * α s ≠ 0 := fun h0 ↦ by
    have hdiff_ne : α t₀ - α s ≠ 0 := fun heq ↦ by
      rw [← sub_eq_zero.mp heq] at h0; exact hΔ0_pos.ne' (by simpa [Δ₀] using h0)
    have hscaled : v - α s • u = ((α t₀ - α s) * φ₀ / Δ₀) • u₀ := by
      apply smul_right_injective E hΔ0_pos.ne'; dsimp only
      rw [hΔv_eq, h0, zero_smul, add_zero]; simp only [u₀, smul_smul]
      rw [show Δ₀ * ((α t₀ - α s) * φ₀ / Δ₀ * φ₀⁻¹) = α t₀ - α s by
        field_simp [hΔ0_pos.ne', hφ0_pos.ne']]
    have horth_u₀ := (isBirkhoffOrthogonal_smul_right_iff
      (div_ne_zero (mul_ne_zero hdiff_ne hφ0_pos.ne') hΔ0_pos.ne')).mp (hscaled ▸ horth_base)
    have hsymm :=
      isBirkhoffOrthogonal_def.mp (isBirkhoffOrthogonal_symm_of_rect hrect horth_u₀) (-1)
    rw [show u₀ + (-1 : ℝ) • (u₀ + h • v₀) = -(h • v₀) by module, norm_neg,
      mem_sphere_zero_iff_norm.mp hu₀, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp hv₀, mul_one] at hsymm; linarith
  set β := (α s - α t₀) * φ₀ / ((1 + t₀ * α s) * ψ₀)
  have hβ_def : (1 + t₀ * α s) * ψ₀ * β = (α s - α t₀) * φ₀ :=
    mul_div_cancel₀ _ (mul_ne_zero h1pt_ne hψ0_pos.ne')
  have hz_eq : v - α s • u = ((1 + t₀ * α s) * ψ₀ / Δ₀) • (v₀ - β • u₀) := by
    apply smul_right_injective E hΔ0_pos.ne'; dsimp only; rw [hΔv_eq]
    simp only [u₀, v₀, smul_sub, smul_smul]
    rw [show Δ₀ * (((1 + t₀ * α s) * ψ₀ / Δ₀) * ψ₀⁻¹) = 1 + t₀ * α s by
        field_simp [hΔ0_pos.ne', hψ0_pos.ne'],
      show Δ₀ * (((1 + t₀ * α s) * ψ₀ / Δ₀) * (β * φ₀⁻¹)) = -(α t₀ - α s) by
        calc Δ₀ * (((1 + t₀ * α s) * ψ₀ / Δ₀) * (β * φ₀⁻¹))
              = (Δ₀ / Δ₀) * ((1 + t₀ * α s) * ψ₀ * β) * φ₀⁻¹ := by ring
            _ = 1 * ((α s - α t₀) * φ₀) * φ₀⁻¹ := by rw [div_self hΔ0_pos.ne', hβ_def]
            _ = -(α t₀ - α s) := by
              rw [one_mul, mul_assoc, mul_inv_cancel₀ hφ0_pos.ne', mul_one]; ring]
    module
  have horth_β : IsBirkhoffOrthogonal ℝ (u₀ + h • v₀) (v₀ - β • u₀) :=
    (isBirkhoffOrthogonal_smul_right_iff
      (div_ne_zero (mul_ne_zero h1pt_ne hψ0_pos.ne') hΔ0_pos.ne')).mp (hz_eq ▸ horth_base)
  obtain ⟨hβ_2h, hβ_diff, hw_ge, hw_le, hz_ge, hz_le⟩ :=
    rect_perturbation_bound hrect hu₀ hv₀ hu₀v₀ hh_quarter horth_β
  have hβ_rel : (φ₀ - β * t₀ * ψ₀) * (α s - α t₀) = β * ψ₀ * Δ₀ := by
    have h1 := hβ_def
    rw [show 1 + t₀ * α s = Δ₀ + t₀ * (α s - α t₀) by dsimp [Δ₀]; ring] at h1; linarith
  have hβs : |β| ≤ 4 * ψ₀ * |s - t₀| :=
    hβ_2h.trans ((mul_le_mul_of_nonneg_left hh_bound zero_le_two).trans_eq (by ring))
  have hden_ge : 1 / 2 ≤ φ₀ - β * t₀ * ψ₀ := by
    have h1 : |β * t₀ * ψ₀| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hψ0_pos]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβs (abs_nonneg _))
        hψ0_pos.le).trans ((by ring : 4 * ψ₀ * |s - t₀| * |t₀| * ψ₀ =
        |s - t₀| * (4 * ψ₀ ^ 2 * |t₀|)).le.trans hs3)
    linarith [(abs_le.mp h1).2]
  have hdα_bound : |α s - α t₀| ≤ 8 * ψ₀ ^ 2 * Δ₀ * |s - t₀| := by
    have hmul_abs : (φ₀ - β * t₀ * ψ₀) * |α s - α t₀| = |β| * ψ₀ * Δ₀ := by
      have := congrArg abs hβ_rel
      rwa [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hψ0_pos,
        abs_of_pos hΔ0_pos] at this
    have h1 : (1 / 2) * |α s - α t₀| ≤ (4 * ψ₀ * |s - t₀|) * ψ₀ * Δ₀ :=
      (mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)).trans
        (hmul_abs.le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hβs hψ0_pos.le) hΔ0_pos.le))
    linarith [show (4 * ψ₀ * |s - t₀|) * ψ₀ * Δ₀ = 4 * ψ₀ ^ 2 * Δ₀ * |s - t₀| by ring]
  have ht0dα : |t₀ * (α s - α t₀)| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hdα_bound (abs_nonneg _)).trans
      ((by ring : |t₀| * (8 * ψ₀ ^ 2 * Δ₀ * |s - t₀|) =
        |s - t₀| * (8 * ψ₀ ^ 2 * Δ₀ * |t₀|)).le.trans hs4)
  have h1pt_split : 1 + t₀ * α s = Δ₀ + t₀ * (α s - α t₀) := by dsimp [Δ₀]; ring
  have h1pt_lo : 1 / 2 ≤ 1 + t₀ * α s := by rw [h1pt_split]; linarith [(abs_le.mp ht0dα).1]
  have h1pt_hi : 1 + t₀ * α s ≤ Δ₀ + 1 / 2 := by rw [h1pt_split]; linarith [(abs_le.mp ht0dα).2]
  have hψs : ‖v - α s • u‖ = ((1 + t₀ * α s) * ψ₀ / Δ₀) * ‖v₀ - β • u₀‖ := by
    rw [hz_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith) hψ0_pos.le)
      hΔ0_pos.le)]
  exact ⟨hD_lo, hD_hi, h1pt_lo, h1pt_hi, hh_bound, hh_quarter, hβ_2h, hβ_diff, hφs, hψs,
    by linarith, by linarith, by linarith, by linarith, hdα_bound⟩

private lemma orthSlope_deriv_phi
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (α : ℝ → ℝ)
    (hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ‖u + t • v‖) (α t₀ * ‖u + t₀ • v‖ / (1 + t₀ * α t₀)) t₀ := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  let φ₀ := ‖u + t₀ • v‖; let ψ₀ := ‖v - α t₀ • u‖; let Δ₀ := 1 + t₀ * α t₀
  have hφ0_pos : 0 < φ₀ := lt_of_lt_of_le zero_lt_one
    (by simpa [φ₀, hu1] using isBirkhoffOrthogonal_def.mp huv t₀)
  have hΔ0_pos : 0 < Δ₀ := by linarith [(hα t₀).2]
  refine hasDerivAt_of_quadratic_bound ⟨8 * (Δ₀ + 1 / 2) * φ₀ * ψ₀ ^ 2 / Δ₀, by positivity,
    (orthSlope_step_bounds hrect hu hv huv α hα t₀).mono fun s hs ↦ ?_⟩
  obtain ⟨hD_lo, hD_hi, _, _, hh_b, _, _, _, hφs, _, hw_nn, hw_le, _, _, _⟩ := hs
  let h := (s - t₀) * ψ₀ / ((1 + s * α t₀) * φ₀)
  let wn := ‖φ₀⁻¹ • (u + t₀ • v) + h • (ψ₀⁻¹ • (v - α t₀ • u))‖
  have hdiff : ‖u + s • v‖ - φ₀ - (s - t₀) * (α t₀ * φ₀ / Δ₀) =
      ((1 + s * α t₀) * φ₀ / Δ₀) * (wn - 1) := by
    dsimp only [φ₀, ψ₀, Δ₀, h, wn] at hφs ⊢; rw [hφs]
    field_simp [show 1 + t₀ * α t₀ ≠ 0 from hΔ0_pos.ne', show 1 + α t₀ * t₀ ≠ 0 by linarith]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hφ0_pos.le)
    hΔ0_pos.le), abs_of_nonneg hw_nn]
  have hsq : h ^ 2 ≤ 4 * ψ₀ ^ 2 * (s - t₀) ^ 2 := by
    have h1 : h ^ 2 ≤ (2 * ψ₀ * |s - t₀|) ^ 2 := sq_abs h ▸ pow_le_pow_left₀ (abs_nonneg _) hh_b 2
    rw [mul_pow, mul_pow, sq_abs] at h1; linarith
  have hwn2 : wn - 1 ≤ 8 * ψ₀ ^ 2 * (s - t₀) ^ 2 := by change wn - 1 ≤ 2 * h ^ 2 at hw_le; linarith
  have hfac : (1 + s * α t₀) * φ₀ / Δ₀ ≤ (Δ₀ + 1 / 2) * φ₀ / Δ₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD_hi hφ0_pos.le) hΔ0_pos.le
  exact (mul_le_mul hfac hwn2 hw_nn (by positivity)).trans_eq (by ring)

private lemma orthSlope_hasDerivAt_D
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (α : ℝ → ℝ)
    (hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t) (t : ℝ) :
    HasDerivAt (fun r ↦ ‖u + r • v‖ * ‖v - α r • u‖ / (1 + r * α r)) 0 t := by
  let φ₀ := ‖u + t • v‖; let ψ₀ := ‖v - α t • u‖; let Δ₀ := 1 + t * α t
  have hΔ0_ge : 1 ≤ Δ₀ := by linarith [(hα t).2]
  have hΔ0_pos : 0 < Δ₀ := by linarith
  refine hasDerivAt_of_quadratic_bound
    ⟨φ₀ * ψ₀ * (24 * ψ₀ ^ 2 * (Δ₀ + 1 / 2) ^ 2 + 8 * ψ₀ ^ 2 * Δ₀), by positivity,
      (orthSlope_step_bounds hrect hu hv huv α hα t).mono fun s hs ↦ ?_⟩
  obtain ⟨_, hD_hi, _, h1pt_hi, hh_b, hh_q, _, _, hφs, hψs, hw_nn, hw_le, hz_nn, hz_le, hdα⟩ := hs
  let h := (s - t) * ψ₀ / ((1 + s * α t) * φ₀)
  let β := (α s - α t) * φ₀ / ((1 + t * α s) * ψ₀)
  let wn := ‖φ₀⁻¹ • (u + t • v) + h • (ψ₀⁻¹ • (v - α t • u))‖
  let zn := ‖ψ₀⁻¹ • (v - α t • u) - β • (φ₀⁻¹ • (u + t • v))‖
  have hΔs_ge : 1 ≤ 1 + s * α s := by linarith [(hα s).2]
  have hnum : ‖u + s • v‖ * ‖v - α s • u‖ / (1 + s * α s) -
      φ₀ * ψ₀ / Δ₀ - (s - t) * 0 = (φ₀ * ψ₀ / (Δ₀ ^ 2 * (1 + s * α s))) *
      ((1 + s * α t) * (1 + t * α s) * (wn * zn - 1) - (s - t) * (α s - α t)) := by
    dsimp only [φ₀, ψ₀, Δ₀, wn, zn, h, β]; rw [hφs, hψs]
    field_simp [hΔ0_pos.ne', (by linarith : 1 + s * α s ≠ 0)]; ring
  have hwz1 : |wn * zn - 1| ≤ 6 * h ^ 2 := by
    have hh2 : h ^ 2 ≤ 1 / 16 := (sq_abs h).symm ▸ (pow_le_pow_left₀ (abs_nonneg _) hh_q 2).trans_eq
      (by norm_num)
    have heq : wn * zn - 1 = (wn - 1) * zn + (zn - 1) := by ring
    rw [abs_of_nonneg (by rw [heq]; positivity), heq]
    nlinarith [mul_le_mul hw_le (by linarith : zn ≤ 2) (by linarith) (by positivity)]
  have hsq : h ^ 2 ≤ 4 * ψ₀ ^ 2 * (s - t) ^ 2 := by
    have h1 : h ^ 2 ≤ (2 * ψ₀ * |s - t|) ^ 2 := sq_abs h ▸ pow_le_pow_left₀ (abs_nonneg _) hh_b 2
    rw [mul_pow, mul_pow, sq_abs] at h1; linarith
  have ht1 : |(1 + s * α t) * (1 + t * α s) * (wn * zn - 1)| ≤
      (24 * ψ₀ ^ 2 * (Δ₀ + 1 / 2) ^ 2) * (s - t) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hmul : (1 + s * α t) * (1 + t * α s) ≤ (Δ₀ + 1 / 2) ^ 2 := by
      nlinarith [mul_le_mul hD_hi h1pt_hi (by linarith) (by linarith)]
    have hwz2 : |wn * zn - 1| ≤ 24 * ψ₀ ^ 2 * (s - t) ^ 2 := by linarith
    exact (mul_le_mul hmul hwz2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |(s - t) * (α s - α t)| ≤ (8 * ψ₀ ^ 2 * Δ₀) * (s - t) ^ 2 := by
    rw [abs_mul, ← sq_abs (s - t)]
    exact (mul_le_mul_of_nonneg_left hdα (abs_nonneg _)).trans_eq (by ring)
  have hfac : φ₀ * ψ₀ / (Δ₀ ^ 2 * (1 + s * α s)) ≤ φ₀ * ψ₀ :=
    div_le_self (by positivity) (by nlinarith [one_le_pow₀ hΔ0_ge (n := 2)])
  have hsub_le : |(1 + s * α t) * (1 + t * α s) * (wn * zn - 1) - (s - t) * (α s - α t)| ≤
      (24 * ψ₀ ^ 2 * (Δ₀ + 1 / 2) ^ 2 + 8 * ψ₀ ^ 2 * Δ₀) * (s - t) ^ 2 := by
    have h1 := (abs_sub _ _).trans (add_le_add ht1 ht2)
    linarith
  rw [show ‖u + s • v‖ * ‖v - α s • u‖ / (1 + s * α s) -
      ‖u + t • v‖ * ‖v - α t • u‖ / (1 + t * α t) - (s - t) * 0 =
      (φ₀ * ψ₀ / (Δ₀ ^ 2 * (1 + s * α s))) *
      ((1 + s * α t) * (1 + t * α s) * (wn * zn - 1) - (s - t) * (α s - α t)) from hnum,
    abs_mul, abs_of_nonneg (by positivity)]
  rw [mul_assoc (φ₀ * ψ₀)]
  exact mul_le_mul hfac hsub_le (abs_nonneg _) (by positivity)

private lemma orthSlope_invariant
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (α : ℝ → ℝ)
    (hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t) (t₀ : ℝ) :
    ‖u + t₀ • v‖ * ‖v - α t₀ • u‖ = 1 + t₀ * α t₀ := by
  have hu1 := mem_sphere_zero_iff_norm.mp hu; have hv1 := mem_sphere_zero_iff_norm.mp hv
  let D : ℝ → ℝ := fun t ↦ ‖u + t • v‖ * ‖v - α t • u‖ / (1 + t * α t)
  have hD_deriv : ∀ t : ℝ, HasDerivAt D 0 t := orthSlope_hasDerivAt_D hrect hu hv huv α hα
  have hD_const : D t₀ = D 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hD_deriv s).differentiableAt) (fun s ↦ (hD_deriv s).deriv) t₀ 0
  have hα0 : α 0 = 0 := by
    have h0' : IsBirkhoffOrthogonal ℝ u ((-α 0) • u + (1 : ℝ) • v) := by
      simpa [sub_eq_add_neg, neg_smul, add_comm] using (hα 0).1
    linarith [isBirkhoffOrthogonal_linearComb_fst_eq_zero hrect hu hv huv h0']
  have hD0 : D 0 = 1 := by simp [D, hα0, hu1, hv1]
  rw [hD0] at hD_const; exact (div_eq_one_iff_eq (by linarith [(hα t₀).2])).mp hD_const

private lemma orthSlope_hasDerivAt_alpha
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (α : ℝ → ℝ)
    (hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t) (t₀ : ℝ) :
    HasDerivAt α ((1 + t₀ * α t₀) ^ 2 / ‖u + t₀ • v‖ ^ 4) t₀ := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  let φ₀ := ‖u + t₀ • v‖; let ψ₀ := ‖v - α t₀ • u‖; let Δ₀ := 1 + t₀ * α t₀
  have hφ0_pos : 0 < φ₀ := lt_of_lt_of_le zero_lt_one
    (by simpa [φ₀, hu1] using isBirkhoffOrthogonal_def.mp huv t₀)
  have hΔ0_pos : 0 < Δ₀ := by linarith [(hα t₀).2]
  have hψ_eq : ψ₀ = Δ₀ / φ₀ :=
    (eq_div_iff hφ0_pos.ne').mpr (mul_comm φ₀ ψ₀ ▸ orthSlope_invariant hrect hu hv huv α hα t₀)
  have hψ0_pos : 0 < ψ₀ := hψ_eq ▸ div_pos hΔ0_pos hφ0_pos
  rw [← (show ψ₀ ^ 2 / φ₀ ^ 2 = Δ₀ ^ 2 / φ₀ ^ 4 by rw [hψ_eq]; ring)]
  refine hasDerivAt_of_quadratic_bound
    ⟨32 * |t₀| * ψ₀ ^ 4 * Δ₀ / φ₀ + 16 * ψ₀ ^ 3 * Δ₀ / φ₀ + 2 * |α t₀| * ψ₀ ^ 2 / φ₀ ^ 2,
      by positivity, (orthSlope_step_bounds hrect hu hv huv α hα t₀).mono fun s hs ↦ ?_⟩
  obtain ⟨hD_lo, _, h1pt_lo, _, hh_b, _, hβ_2h, hβ_diff, _, _, _, _, _, _, hdα⟩ := hs
  let h := (s - t₀) * ψ₀ / ((1 + s * α t₀) * φ₀)
  let β := (α s - α t₀) * φ₀ / ((1 + t₀ * α s) * ψ₀)
  have h1pt_ne : 1 + t₀ * α s ≠ 0 := by linarith
  have hD_ne : 1 + s * α t₀ ≠ 0 := by linarith
  have hβ_eq : (α s - α t₀) * φ₀ = β * ψ₀ * (Δ₀ + t₀ * (α s - α t₀)) := by
    have h1 : β * ((1 + t₀ * α s) * ψ₀) = (α s - α t₀) * φ₀ :=
      div_mul_cancel₀ _ (mul_ne_zero h1pt_ne hψ0_pos.ne')
    rw [show 1 + t₀ * α s = Δ₀ + t₀ * (α s - α t₀) by dsimp [Δ₀]; ring] at h1; linarith
  have hterm1 : α s - α t₀ - β * ψ₀ * Δ₀ / φ₀ = (β * t₀ * ψ₀ * (α s - α t₀)) / φ₀ := by
    field_simp [hφ0_pos.ne']; linarith
  have hterm3 : h * ψ₀ * Δ₀ / φ₀ - (s - t₀) * (ψ₀ ^ 2 / φ₀ ^ 2) =
      -((s - t₀) ^ 2 * (α t₀ * ψ₀ ^ 2 / (φ₀ ^ 2 * (1 + s * α t₀)))) := by
    dsimp [h, Δ₀]; field_simp [hφ0_pos.ne', hD_ne]; ring
  rw [show α s - α t₀ - (s - t₀) * (ψ₀ ^ 2 / φ₀ ^ 2) =
      (α s - α t₀ - β * ψ₀ * Δ₀ / φ₀) + (β - h) * ψ₀ * Δ₀ / φ₀ +
      (h * ψ₀ * Δ₀ / φ₀ - (s - t₀) * (ψ₀ ^ 2 / φ₀ ^ 2)) by ring, hterm1, hterm3]
  have hsq : h ^ 2 ≤ 4 * ψ₀ ^ 2 * (s - t₀) ^ 2 := by
    have h1 : h ^ 2 ≤ (2 * ψ₀ * |s - t₀|) ^ 2 := sq_abs h ▸ pow_le_pow_left₀ (abs_nonneg _) hh_b 2
    rw [mul_pow, mul_pow, sq_abs] at h1; linarith
  have hb1 : |(β * t₀ * ψ₀ * (α s - α t₀)) / φ₀| ≤
      (32 * |t₀| * ψ₀ ^ 4 * Δ₀ / φ₀) * (s - t₀) ^ 2 := by
    rw [abs_div, abs_of_pos hφ0_pos, abs_mul, abs_mul, abs_mul, abs_of_pos hψ0_pos]
    have hβs : |β| ≤ 4 * ψ₀ * |s - t₀| :=
      hβ_2h.trans ((mul_le_mul_of_nonneg_left hh_b zero_le_two).trans_eq (by ring))
    have hnum : |β| * |t₀| * ψ₀ * |α s - α t₀| ≤ 32 * |t₀| * ψ₀ ^ 4 * Δ₀ * (s - t₀) ^ 2 :=
      calc |β| * |t₀| * ψ₀ * |α s - α t₀|
            ≤ (4 * ψ₀ * |s - t₀|) * |t₀| * ψ₀ * (8 * ψ₀ ^ 2 * Δ₀ * |s - t₀|) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hβs (abs_nonneg _))
            le_rfl hψ0_pos.le (by positivity)) hdα (abs_nonneg _) (by positivity)
        _ = 32 * |t₀| * ψ₀ ^ 4 * Δ₀ * (s - t₀) ^ 2 := by rw [← sq_abs (s - t₀)]; ring
    exact (div_le_div_of_nonneg_right hnum hφ0_pos.le).trans_eq (by ring)
  have hb2 : |(β - h) * ψ₀ * Δ₀ / φ₀| ≤ (16 * ψ₀ ^ 3 * Δ₀ / φ₀) * (s - t₀) ^ 2 := by
    rw [abs_div, abs_of_pos hφ0_pos, abs_mul, abs_mul, abs_of_pos hψ0_pos, abs_of_pos hΔ0_pos]
    have hβh : |β - h| ≤ 16 * ψ₀ ^ 2 * (s - t₀) ^ 2 := by
      have : |β - h| ≤ 4 * h ^ 2 := hβ_diff
      linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβh hψ0_pos.le)
      hΔ0_pos.le) hφ0_pos.le).trans_eq (by ring)
  have hb3 : |-((s - t₀) ^ 2 * (α t₀ * ψ₀ ^ 2 / (φ₀ ^ 2 * (1 + s * α t₀))))| ≤
      (2 * |α t₀| * ψ₀ ^ 2 / φ₀ ^ 2) * (s - t₀) ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_mul,
      abs_of_pos (sq_pos_of_pos hψ0_pos), abs_mul, abs_of_pos (sq_pos_of_pos hφ0_pos),
      abs_of_pos (by linarith : 0 < 1 + s * α t₀)]
    have hdiv : |α t₀| * ψ₀ ^ 2 / (φ₀ ^ 2 * (1 + s * α t₀)) ≤ 2 * |α t₀| * ψ₀ ^ 2 / φ₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |α t₀| * ψ₀ ^ 2 * φ₀ ^ 2 = 2 * |α t₀| * ψ₀ ^ 2 * (φ₀ ^ 2 * (1 / 2)) := by ring
        _ ≤ 2 * |α t₀| * ψ₀ ^ 2 * (φ₀ ^ 2 * (1 + s * α t₀)) := by gcongr
    exact (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))

private lemma orthSlope_ode_rhs_le {t α p M : ℝ}
    (ht : |t| ≤ M) (hα : |α| ≤ M) (hp_lo : 1 ≤ p) (hp_hi : p ≤ M)
    (hΔ_lo : 1 ≤ 1 + t * α) (hΔ_hi : 1 + t * α ≤ M) :
    2 * (p - (1 + t ^ 2)) * (2 * α * p / (1 + t * α) - 2 * t) +
      2 * (α - t) * ((1 + t * α) ^ 2 / p ^ 2 - 1) ≤
      (4 * M ^ 2 + 6 * M + 2) * ((p - (1 + t ^ 2)) ^ 2 + (α - t) ^ 2) := by
  let Δ := 1 + t * α; let u₁ := p - (1 + t ^ 2); let u₂ := α - t; let E := u₁ ^ 2 + u₂ ^ 2
  have hΔ_pos : 0 < Δ := by linarith
  have hp_pos : 0 < p := by linarith
  have hM : 0 ≤ M := by linarith
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hterm1 : 2 * u₁ * (2 * α * p / Δ - 2 * t) = (4 / Δ) * (u₁ * (α * u₁ + u₂)) := by
    field_simp [hΔ_pos.ne']; dsimp [u₁, u₂, Δ]; ring
  have hterm2 : 2 * u₂ * (Δ ^ 2 / p ^ 2 - 1) = (2 * (Δ + p) / p ^ 2) * (u₂ * (t * u₂ - u₁)) := by
    field_simp [hp_pos.ne']; dsimp [u₁, u₂, Δ]; ring
  have hmix : |u₁ * u₂| ≤ E / 2 := by
    have : 2 * |u₁ * u₂| ≤ E := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u₁| - |u₂|), sq_abs u₁, sq_abs u₂]
    linarith
  have hu1_sq : u₁ ^ 2 ≤ E := by dsimp [E]; linarith [sq_nonneg u₂]
  have hu2_sq : u₂ ^ 2 ≤ E := by dsimp [E]; linarith [sq_nonneg u₁]
  have hb1 : (4 / Δ) * (u₁ * (α * u₁ + u₂)) ≤ (4 * M + 2) * E := by
    have h4Δ : 4 / Δ ≤ 4 := (div_le_iff₀ hΔ_pos).mpr (by linarith)
    have hle : u₁ * (α * u₁ + u₂) ≤ M * E + E / 2 :=
      calc u₁ * (α * u₁ + u₂) = α * u₁ ^ 2 + u₁ * u₂ := by ring
        _ ≤ |α| * u₁ ^ 2 + |u₁ * u₂| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (le_abs_self _)
        _ ≤ M * E + E / 2 := by linarith [mul_le_mul hα hu1_sq (sq_nonneg _) hM]
    exact ((mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (mul_le_mul_of_nonneg_right h4Δ (by positivity))).trans_eq (by ring)
  have hb2 : (2 * (Δ + p) / p ^ 2) * (u₂ * (t * u₂ - u₁)) ≤ (4 * M ^ 2 + 2 * M) * E := by
    have hfac : 2 * (Δ + p) / p ^ 2 ≤ 4 * M := by
      rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]; have : 1 ≤ p ^ 2 := one_le_pow₀ hp_lo; nlinarith
    have hle : u₂ * (t * u₂ - u₁) ≤ M * E + E / 2 :=
      calc u₂ * (t * u₂ - u₁) = t * u₂ ^ 2 + (-(u₁ * u₂)) := by ring
        _ ≤ |t| * u₂ ^ 2 + |u₁ * u₂| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (neg_le_abs _)
        _ ≤ M * E + E / 2 := by linarith [mul_le_mul ht hu2_sq (sq_nonneg _) hM]
    exact ((mul_le_mul_of_nonneg_left hle (by positivity)).trans
      (mul_le_mul_of_nonneg_right hfac (by positivity))).trans_eq (by ring)
  change 2 * u₁ * (2 * α * p / Δ - 2 * t) + 2 * u₂ * (Δ ^ 2 / p ^ 2 - 1) ≤
    (4 * M ^ 2 + 6 * M + 2) * E
  rw [hterm1, hterm2]; linarith

private lemma norm_add_smul_sq_of_nonneg
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) {T : ℝ} (hT : 0 ≤ T) :
    ‖u + T • v‖ ^ 2 = 1 + T ^ 2 := by
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  let α : ℝ → ℝ := fun t ↦ Classical.choose (exists_orthSlope hrect hu hv huv t)
  have hα : ∀ t : ℝ, IsBirkhoffOrthogonal ℝ (u + t • v) (v - α t • u) ∧ 0 ≤ t * α t :=
    fun t ↦ Classical.choose_spec (exists_orthSlope hrect hu hv huv t)
  let p : ℝ → ℝ := fun t ↦ ‖u + t • v‖ ^ 2; let Δ : ℝ → ℝ := fun t ↦ 1 + t * α t
  let Efn : ℝ → ℝ := fun t ↦ (p t - (1 + t ^ 2)) ^ 2 + (α t - t) ^ 2
  have hp_ge : ∀ t : ℝ, 1 ≤ p t := fun t ↦
    one_le_pow₀ (by simpa [hu1] using isBirkhoffOrthogonal_def.mp huv t)
  have hΔ_ge : ∀ t : ℝ, 1 ≤ Δ t := fun t ↦ by linarith [(hα t).2]
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (2 * α t * p t / Δ t) t := fun t ↦
    ((orthSlope_deriv_phi hrect hu hv huv α hα t).fun_pow 2).congr_deriv (by dsimp [p, Δ]; ring)
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (Δ t ^ 2 / p t ^ 2) t := fun t ↦
    (orthSlope_hasDerivAt_alpha hrect hu hv huv α hα t).congr_deriv (by dsimp [p, Δ]; ring)
  have hE_deriv : ∀ t : ℝ, HasDerivAt Efn
      (2 * (p t - (1 + t ^ 2)) * (2 * α t * p t / Δ t - 2 * t) +
        2 * (α t - t) * (Δ t ^ 2 / p t ^ 2 - 1)) t := fun t ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).fun_pow 2)).congr_deriv (by simp)
    exact ((((hp_deriv t).sub hq).fun_pow 2).add
      (((hα_deriv t).sub (hasDerivAt_id t)).fun_pow 2)).congr_deriv (by simp)
  have hI_ne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨tα, _, htα_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne (continuous_abs.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt)).continuousOn
  obtain ⟨tp, _, htp_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne
    (continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt).continuousOn
  let M₁ := max T |α tα|; let M₂ := max (p tp) (1 + T * |α tα|); let M := max M₁ M₂ + 1
  have hM_ge : ∀ t ∈ Set.Icc (0 : ℝ) T, |t| ≤ M ∧ |α t| ≤ M ∧ p t ≤ M ∧ Δ t ≤ M := fun t ht ↦ by
    have ht_abs : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hαt : |α t| ≤ |α tα| := isMaxOn_iff.mp htα_max t ht
    have hpt : p t ≤ p tp := isMaxOn_iff.mp htp_max t ht
    have hΔt : Δ t ≤ 1 + T * |α tα| := by
      have : t * α t ≤ T * |α tα| :=
        (le_abs_self _).trans ((abs_mul t (α t)).symm ▸ mul_le_mul ht_abs hαt (abs_nonneg _) hT)
      change 1 + t * α t ≤ _; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left T |α tα|, le_max_right T |α tα|,
      le_max_left (p tp) (1 + T * |α tα|), le_max_right (p tp) (1 + T * |α tα|),
      le_max_left M₁ M₂, le_max_right M₁ M₂]
  let C : ℝ := 4 * M ^ 2 + 6 * M + 2
  let G : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * Efn t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (Real.exp (-C * t) *
      ((2 * (p t - (1 + t ^ 2)) * (2 * α t * p t / Δ t - 2 * t) +
        2 * (α t - t) * (Δ t ^ 2 / p t ^ 2 - 1)) - C * Efn t)) t := fun t ↦
    (((Real.hasDerivAt_exp (-C * t)).comp t
      ((hasDerivAt_id t).const_mul (-C))).mul (hE_deriv t)).congr_deriv (by
        simp only [Function.comp_def, mul_one]; ring)
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hG_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    obtain ⟨ht_M, hα_M, hp_M, hΔ_M⟩ := hM_ge t (interior_subset ht)
    have hle := orthSlope_ode_rhs_le ht_M hα_M (hp_ge t) hp_M (hΔ_ge t) hΔ_M
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp [Efn, C]; linarith)
  have hG_le : G T ≤ G 0 := hG_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hα0 : α 0 = 0 := by
    have h0' : IsBirkhoffOrthogonal ℝ u ((-α 0) • u + (1 : ℝ) • v) := by
      simpa [sub_eq_add_neg, neg_smul, add_comm] using (hα 0).1
    linarith [isBirkhoffOrthogonal_linearComb_fst_eq_zero hrect hu hv huv h0']
  have hG0 : G 0 = 0 := by simp [G, Efn, p, hα0, hu1]
  rw [hG0] at hG_le
  have hET_zero : Efn T = 0 := (mul_eq_zero.mp (le_antisymm hG_le
    (mul_nonneg (Real.exp_pos _).le (by dsimp [Efn]; positivity)))).resolve_left
    (Real.exp_pos _).ne'
  have hpq : (p T - (1 + T ^ 2)) ^ 2 = 0 := by
    dsimp [Efn] at hET_zero; nlinarith [sq_nonneg (p T - (1 + T ^ 2)), sq_nonneg (α T - T)]
  linarith [sq_eq_zero_iff.mp hpq]

/-- Under the rectangular bound, Birkhoff--James orthogonal unit vectors `u, v` satisfy
`‖u + t • v‖ ^ 2 = 1 + t ^ 2` for every real scalar `t`. -/
theorem norm_add_smul_sq_of_isBirkhoffOrthogonal_of_rect
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {u v : E} (hu : u ∈ Metric.sphere (0 : E) 1) (hv : v ∈ Metric.sphere (0 : E) 1)
    (huv : IsBirkhoffOrthogonal ℝ u v) (t : ℝ) : ‖u + t • v‖ ^ 2 = 1 + t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact norm_add_smul_sq_of_nonneg hrect hu hv huv ht
  · have hv_neg : -v ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hv
    simpa [neg_smul, smul_neg] using norm_add_smul_sq_of_nonneg hrect hu hv_neg
      (isBirkhoffOrthogonal_neg_right.mpr huv) (neg_nonneg.mpr ht)

/-- Under the rectangular bound, every Birkhoff--James orthogonal pair satisfies the Pythagorean
identity `‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2`. -/
theorem norm_add_sq_of_isBirkhoffOrthogonal_of_rect
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    {a b : E} (h : IsBirkhoffOrthogonal ℝ a b) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rcases eq_or_ne ‖a‖ 0 with ha | ha
  · have heq : ‖a + b‖ = ‖b‖ := le_antisymm (by simpa [ha] using norm_add_le a b)
      (by simpa [ha] using norm_sub_le (a + b) a)
    rw [heq, ha]; ring
  rcases eq_or_ne ‖b‖ 0 with hb | hb
  · have heq : ‖a + b‖ = ‖a‖ := le_antisymm (by simpa [hb] using norm_add_le a b)
      (by simpa [hb] using norm_sub_le (a + b) b)
    rw [heq, hb]; ring
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) ha.symm
  let u := ‖a‖⁻¹ • a; let v := ‖b‖⁻¹ • b
  have hcomb : a + b = ‖a‖ • (u + (‖b‖ / ‖a‖) • v) := by
    simp only [u, v, smul_add, smul_smul]
    rw [mul_inv_cancel₀ ha, one_smul,
      show ‖a‖ * (‖b‖ / ‖a‖ * ‖b‖⁻¹) = 1 by field_simp [ha, hb], one_smul]
  rw [hcomb, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow,
    norm_add_smul_sq_of_isBirkhoffOrthogonal_of_rect hrect (inv_norm_smul_mem_sphere ha)
      (inv_norm_smul_mem_sphere hb) (h.smul ‖a‖⁻¹ ‖b‖⁻¹) (‖b‖ / ‖a‖)]
  field_simp [ha]

end DelRioBenitez

/-! ### Parallelogram law and canonical `InnerProductSpace ℝ E` characterization -/

section Characterization

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parallelogram law deduced from the homogeneous Birkhoff--James rectangular bound. -/
theorem parallelogram_law_of_rect
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖)
    (p q : E) : ‖p + q‖ * ‖p + q‖ + ‖p - q‖ * ‖p - q‖ = 2 * (‖p‖ * ‖p‖ + ‖q‖ * ‖q‖) := by
  obtain ⟨a, ha⟩ := exists_add_smul_isBirkhoffOrthogonal q p
  let x : E := a • q + p
  have hpyth (c : ℝ) : ‖x + c • q‖ ^ 2 = ‖x‖ ^ 2 + (c * ‖q‖) ^ 2 := by
    have h1 := norm_add_sq_of_isBirkhoffOrthogonal_of_rect hrect (ha.smul_right c)
    rwa [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow] at h1
  have h1 := hpyth (1 - a); have h2 := hpyth (-1 - a); have h3 := hpyth (-a)
  rw [show x + (1 - a) • q = p + q by simp only [x]; module] at h1
  rw [show x + (-1 - a) • q = p - q by simp only [x]; module] at h2
  rw [show x + (-a) • q = p by simp only [x]; module] at h3
  nlinarith [sq (‖p + q‖), sq (‖p - q‖), sq (‖p‖), sq (‖q‖)]

/-- Parallelogram law deduced from the unit-sphere Birkhoff--James rectangular bound. -/
theorem parallelogram_law_of_sphere_rect
    (hsph : ∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ x y → ∀ t : ℝ, (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2)
    (p q : E) : ‖p + q‖ * ‖p + q‖ + ‖p - q‖ * ‖p - q‖ = 2 * (‖p‖ * ‖p‖ + ‖q‖ * ‖q‖) :=
  parallelogram_law_of_rect
    (forall_isBirkhoffOrthogonal_norm_add_le_iff_forall_sphere_div_le.mpr hsph) p q

private lemma isBirkhoffOrthogonal_norm_add_sq_of_parallelogram_law
    (hpar : ∀ p q : E, ‖p + q‖ * ‖p + q‖ + ‖p - q‖ * ‖p - q‖ = 2 * (‖p‖ * ‖p‖ + ‖q‖ * ‖q‖))
    {a b : E} (h : IsBirkhoffOrthogonal ℝ a b) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ ‖a + t • b‖ ^ 2 - ‖a‖ ^ 2 - t ^ 2 * ‖b‖ ^ 2
  have hg_mid : ∀ s t : ℝ, g (s + t) + g (s - t) = 2 * g s := fun s t ↦ by
    have hp := hpar (a + s • b) (t • b)
    rw [show a + s • b + t • b = a + (s + t) • b by module,
      show a + s • b - t • b = a + (s - t) • b by module, norm_smul, Real.norm_eq_abs] at hp
    have hsq : (|t| * ‖b‖) * (|t| * ‖b‖) = t ^ 2 * ‖b‖ ^ 2 := by
      rw [mul_mul_mul_comm, ← sq, sq_abs, ← sq]
    dsimp [g]; nlinarith [sq (‖a + (s + t) • b‖), sq (‖a + (s - t) • b‖), sq (‖a + s • b‖)]
  have hg0 : g 0 = 0 := by simp [g]
  have hg_neg : ∀ t : ℝ, g (-t) = -g t := fun t ↦ by
    have := hg_mid 0 t; rw [zero_add, zero_sub, hg0, mul_zero] at this; linarith
  have hg_two : ∀ t : ℝ, g (2 * t) = 2 * g t := fun t ↦ by
    have := hg_mid t t; rw [← two_mul, sub_self, hg0, add_zero] at this; exact this
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y ↦ by
    have h1 := hg_mid ((x + y) / 2) ((x - y) / 2)
    rw [show (x + y) / 2 + (x - y) / 2 = x by ring,
      show (x + y) / 2 - (x - y) / 2 = y by ring] at h1
    have h2 := hg_two ((x + y) / 2); rw [show 2 * ((x + y) / 2) = x + y by ring] at h2; linarith
  have hg_nsmul : ∀ (n : ℕ) (x : ℝ), g (n * x) = n * g x := fun n x ↦ by
    induction n with
    | zero => simp [hg0]
    | succ k ih => push_cast; rw [add_mul, one_mul, hg_add, ih]; ring
  have hg_bound : ∀ c : ℝ, |g c| ≤ c ^ 2 * ‖b‖ ^ 2 := fun c ↦ by
    have hlo (r : ℝ) : -(r ^ 2 * ‖b‖ ^ 2) ≤ g r := by
      have := pow_le_pow_left₀ (norm_nonneg a) (isBirkhoffOrthogonal_def.mp h r) 2
      dsimp [g]; linarith
    refine abs_le.mpr ⟨hlo c, ?_⟩
    have := hlo (-c); rw [neg_sq, hg_neg] at this; linarith
  have hg1_zero : g 1 = 0 := by
    by_contra hne
    have hpos : 0 < |g 1| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (‖b‖ ^ 2 / |g 1|)
    have hn_pos : 0 < (n : ℝ) := by linarith [(by positivity : 0 ≤ ‖b‖ ^ 2 / |g 1|)]
    have hn_mul : g 1 = n * g ((n : ℝ)⁻¹) := by
      have := hg_nsmul n (n : ℝ)⁻¹; rwa [mul_inv_cancel₀ hn_pos.ne'] at this
    have hle : |g 1| ≤ ‖b‖ ^ 2 / n := by
      rw [hn_mul, abs_mul, abs_of_pos hn_pos]
      calc n * |g (n : ℝ)⁻¹| ≤ n * ((n : ℝ)⁻¹ ^ 2 * ‖b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hg_bound (n : ℝ)⁻¹) hn_pos.le
        _ = ‖b‖ ^ 2 / n := by field_simp [hn_pos.ne']
    have hlt : ‖b‖ ^ 2 / n < |g 1| := by
      rw [div_lt_iff₀ hn_pos]; have := (div_lt_iff₀ hpos).mp hn; linarith [mul_comm (|g 1|) n]
    linarith
  dsimp [g] at hg1_zero; rw [one_smul, one_pow, one_mul] at hg1_zero; linarith

/-- A real seminormed space satisfies the parallelogram identity if and only if
`IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖` for all `a, b`. -/
theorem parallelogram_law_iff_forall_isBirkhoffOrthogonal_norm_add_le :
    (∀ p q : E, ‖p + q‖ * ‖p + q‖ + ‖p - q‖ * ‖p - q‖ = 2 * (‖p‖ * ‖p‖ + ‖q‖ * ‖q‖)) ↔
      (∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖) := by
  refine ⟨fun hpar a b hab ↦ ?_, fun hrect ↦ parallelogram_law_of_rect hrect⟩
  have hsq := isBirkhoffOrthogonal_norm_add_sq_of_parallelogram_law hpar hab
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- A real seminormed space satisfies the parallelogram identity if and only if every pair of
Birkhoff--James orthogonal unit vectors satisfies `(1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2`. -/
theorem parallelogram_law_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two :
    (∀ p q : E, ‖p + q‖ * ‖p + q‖ + ‖p - q‖ * ‖p - q‖ = 2 * (‖p‖ * ‖p‖ + ‖q‖ * ‖q‖)) ↔
      (∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        IsBirkhoffOrthogonal ℝ x y → ∀ t : ℝ, (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2) :=
  parallelogram_law_iff_forall_isBirkhoffOrthogonal_norm_add_le.trans
    forall_isBirkhoffOrthogonal_norm_add_le_iff_forall_sphere_div_le

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical `InnerProductSpace ℝ E` structure from the homogeneous rectangular bound. -/
@[instance_reducible]
noncomputable def innerProductSpaceOfRect
    (hrect : ∀ a b : E, IsBirkhoffOrthogonal ℝ a b → ‖a‖ + ‖b‖ ≤ Real.sqrt 2 * ‖a + b‖) :
    InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ (parallelogram_law_of_rect hrect)

/-- Canonical `InnerProductSpace ℝ E` structure from the unit-sphere rectangular bound. -/
@[instance_reducible]
noncomputable def innerProductSpaceOfSphereRect
    (hsph : ∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ x y → ∀ t : ℝ, (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2) :
    InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ (parallelogram_law_of_sphere_rect hsph)

/-- **Joly–del Río–Benítez characterization of inner product spaces**: a real normed space `E` is
induced by an inner product (`Nonempty (InnerProductSpace ℝ E)`) if and only if
`(1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2` for all unit Birkhoff--James orthogonal vectors `x, y` and
all `t : ℝ`. -/
theorem nonempty_innerProductSpace_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two :
    Nonempty (InnerProductSpace ℝ E) ↔
      (∀ x ∈ Metric.sphere (0 : E) 1, ∀ y ∈ Metric.sphere (0 : E) 1,
        IsBirkhoffOrthogonal ℝ x y → ∀ t : ℝ, (1 + |t|) / ‖y + t • x‖ ≤ Real.sqrt 2) :=
  ⟨fun ⟨inst⟩ ↦ parallelogram_law_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two.mp
      (@parallelogram_law_with_norm_mul ℝ E _ _ inst),
    fun hsph ↦ ⟨innerProductSpaceOfSphereRect hsph⟩⟩

end Normed

section Witness

/-- On `Fin 2 → ℝ` with supremum norm, `x = (1, 1)` and `y = (-1, 0)` satisfy
`IsBirkhoffOrthogonal ℝ x y` while `(1 + |(1 : ℝ)|) / ‖y + (1 : ℝ) • x‖ > √2`. -/
theorem exists_sphere_isBirkhoffOrthogonal_sqrt_two_lt_div_pi_fin_two :
    ∃ x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1, ∃ y ∈ Metric.sphere (0 : Fin 2 → ℝ) 1,
      IsBirkhoffOrthogonal ℝ x y ∧ Real.sqrt 2 < (1 + |(1 : ℝ)|) / ‖y + (1 : ℝ) • x‖ := by
  let x : Fin 2 → ℝ := fun _ ↦ 1; let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  have hx : x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by rw [mem_sphere_zero_iff_norm]; simp [x]
  have hy : y ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [y]
    · simpa [y] using norm_le_pi_norm y 0
  have hxy : IsBirkhoffOrthogonal ℝ x y := isBirkhoffOrthogonal_def.mpr fun c ↦ by
    rw [mem_sphere_zero_iff_norm.mp hx, show (1 : ℝ) = ‖(x + c • y) 1‖ by simp [x, y]]
    exact norm_le_pi_norm (x + c • y) 1
  have hyx_norm : ‖y + (1 : ℝ) • x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x, y]
    · simpa [x, y] using norm_le_pi_norm (y + (1 : ℝ) • x) 1
  have hlt : Real.sqrt 2 < (1 + |(1 : ℝ)|) / ‖y + (1 : ℝ) • x‖ := by
    rw [hyx_norm, abs_one, div_one]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨x, hx, y, hy, hxy, hlt⟩

/-- `Fin 2 → ℝ` with the supremum norm admits no compatible `InnerProductSpace ℝ` structure. -/
theorem not_nonempty_innerProductSpace_pi_fin_two :
    ¬ Nonempty (InnerProductSpace ℝ (Fin 2 → ℝ)) := by
  rw [nonempty_innerProductSpace_iff_forall_sphere_isBirkhoffOrthogonal_div_le_sqrt_two]
  intro h; obtain ⟨x, hx, y, hy, hxy, hlt⟩ :=
    exists_sphere_isBirkhoffOrthogonal_sqrt_two_lt_div_pi_fin_two
  exact (not_le_of_gt hlt) (h x hx y hy hxy 1)

end Witness

end Characterization

end NormedSpace
