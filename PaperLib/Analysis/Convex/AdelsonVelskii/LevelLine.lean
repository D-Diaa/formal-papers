module

public import PaperLib.Analysis.Convex.AdelsonVelskii.WindingSplit
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adelson–Vel'skii Level-Line Lemma and Planar Ridge Theorem

This module completes the proof of the planar Adelson–Vel'skii ridge theorem on top of
`PaperLib.Analysis.Convex.AdelsonVelskii.WindingSplit`:

1. **Vertical affine maps and affine wedge asymptotics
   (`PaperLib.EuclideanGeometry.verticalAffineMap`,
   `PaperLib.EuclideanGeometry.HasSublinearGrowth.exists_radius_lt_gt_of_pos_xSlope`)**: for
   `U : ℝ² → ℝ` of sublinear growth and `A z = p * z 0 + q` (`p > 0`), outside a ball of radius
   `R > 0`, `U < A` in the right cone `c * |z 1| ≤ z 0` and `A < U` in the left cone
   `z 0 ≤ -c * |z 1|`.
2. **Thin superlevel component extraction
   (`PaperLib.EuclideanGeometry.HasSublinearGrowth.exists_thin_component_superlevel`)**: if
   `{z | A z < U z}` is disconnected for `A z = p * z 0 + q` (`p > 0`), then it admits a connected
   component `Ω` asymptotically confined to every narrow vertical cone
   `{z | |z 0| < c * |z 1|} ∪ Metric.ball 0 R`.
3. **Sublinear convex functions on unbounded intervals
   (`PaperLib.ConvexOn.antitoneOn_Ioi_of_sublinear`,
   `PaperLib.ConvexOn.monotoneOn_Iio_of_sublinear`,
   `PaperLib.ConvexOn.const_of_sublinear_univ`)**: a convex function bounded above sublinearly at
   infinity is antitone on `(a, ∞)`, monotone on `(-∞, b)`, and constant on `ℝ`.
4. **Existence of a vertical level line
   (`PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.exists_vertical_level_line`)**: under
   Property (P), any thin component `Ω` of `{z | A z < U z}` (`A z = p * z 0 + q`) contains a
   complete vertical line along which `U` is constant.
5. **Planar Adelson–Vel'skii ridge characterization
   (`PaperLib.EuclideanGeometry.hasNoBoundedAffineCap_of_ridge`,
   `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.exists_unit_ridge`,
   `PaperLib.EuclideanGeometry.adelson_velskii_iff`, plus unnamed non-constant ridge witness
   examples)**: a continuous function `U : ℝ² → ℝ` with sublinear growth satisfies Property (P) if
   and only if there exist a unit vector `a ∈ ℝ²` (`‖a‖ = 1`) and a continuous function `f : ℝ → ℝ`
   such that `U z = f (inner ℝ a z)` for all `z`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanGeometry.verticalAffineMap`: the vertical affine map `(x, y) ↦ p * x + q` on
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.EuclideanGeometry.verticalAffineMap_apply`,
  `PaperLib.EuclideanGeometry.verticalAffineMap_linear_apply`,
  `PaperLib.EuclideanGeometry.verticalAffineMap_linear_ne_zero`.
- `PaperLib.EuclideanGeometry.HasSublinearGrowth.exists_radius_lt_gt_of_pos_xSlope`,
  `PaperLib.EuclideanGeometry.HasSublinearGrowth.exists_thin_component_superlevel`.
- `PaperLib.ConvexOn.antitoneOn_Ioi_of_sublinear`,
  `PaperLib.ConvexOn.monotoneOn_Iio_of_sublinear`,
  `PaperLib.ConvexOn.const_of_sublinear_univ`.
- `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.exists_vertical_level_line`.
- `PaperLib.EuclideanGeometry.hasNoBoundedAffineCap_of_ridge`,
  `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.exists_unit_ridge`,
  `PaperLib.EuclideanGeometry.adelson_velskii_iff`.

## References

- G. M. Adelson-Vel'skii, *Generalization of a geometric theorem of S. N. Bernstein*,
  Dokl. Akad. Nauk SSSR (N.S.) **49** (1945), 399–401.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
-/

public section

open Bornology Filter Metric Set Topology

namespace PaperLib

/-! ### Sublinear Convex Functions on Unbounded Intervals -/

/-- A convex function on `(a, ∞)` that satisfies `f x ≤ ε * |x|` for every `ε > 0` and all
sufficiently large `x > a` is antitone on `(a, ∞)`. -/
theorem ConvexOn.antitoneOn_Ioi_of_sublinear {f : ℝ → ℝ} {a : ℝ} (hf : ConvexOn ℝ (Ioi a) f)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ioi a, R ≤ |x| → f x ≤ ε * |x|) :
    AntitoneOn f (Ioi a) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra hlt; push Not at hlt
  let s : ℝ := (f y - f x) / (y - x)
  have hs : 0 < s := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy)
  obtain ⟨R, hR, hRbd⟩ := hsub (s / 2) (half_pos hs)
  let z : ℝ := max (max R (max a y + 1)) (2 * (|f x| + s * |x|) / s + 1)
  have hRz : R ≤ z := (le_max_left _ _).trans (le_max_left _ _)
  have hpos_z : 0 < z := lt_of_lt_of_le hR hRz
  have hay : max a y + 1 ≤ z := (le_max_right _ _).trans (le_max_left _ _)
  have haz : a < z := by linarith [le_max_left a y]
  have hyz : y < z := by linarith [le_max_right a y]
  have hlin : f x + s * (z - x) ≤ f z := by
    have := (le_div_iff₀ (sub_pos.mpr (hxy.trans hyz))).mp (hf.secant_mono_aux2 hx haz hxy hyz)
    linarith
  have hfz : f z ≤ (s / 2) * z := by
    simpa [abs_of_pos hpos_z] using hRbd z haz (by simpa [abs_of_pos hpos_z] using hRz)
  have hbig' : 2 * (|f x| + s * |x|) < s * z := by
    have := (div_le_iff₀ hs).mp (show 2 * (|f x| + s * |x|) / s ≤ z - 1 by
      linarith [le_max_right (max R (max a y + 1)) (2 * (|f x| + s * |x|) / s + 1)])
    nlinarith
  linarith [neg_abs_le (f x), mul_le_mul_of_nonneg_left (le_abs_self x) hs.le]

/-- A convex function on `(-∞, b)` that satisfies `f x ≤ ε * |x|` for every `ε > 0` and all
sufficiently large `|x|` with `x < b` is monotone on `(-∞, b)`. -/
theorem ConvexOn.monotoneOn_Iio_of_sublinear {f : ℝ → ℝ} {b : ℝ} (hf : ConvexOn ℝ (Iio b) f)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Iio b, R ≤ |x| → f x ≤ ε * |x|) :
    MonotoneOn f (Iio b) := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hg : ConvexOn ℝ (Ioi (-b)) g := by
    refine ⟨convex_Ioi (-b), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx' : -x ∈ Iio b := by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith
    have hy' : -y ∈ Iio b := by simp only [mem_Iio, mem_Ioi] at hy ⊢; linarith
    have h := hf.2 hx' hy' hu hv huv
    change f (-(u • x + v • y)) ≤ u • f (-x) + v • f (-y)
    simp only [smul_eq_mul] at h ⊢
    rwa [show -(u * x + v * y) = u * -x + v * -y by ring]
  have hg_sub : ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ioi (-b), R ≤ |x| → g x ≤ ε * |x| := fun ε hε ↦ by
    obtain ⟨R, hR, hRbd⟩ := hsub ε hε
    refine ⟨R, hR, fun x hx hRx ↦ ?_⟩
    have hx' : -x ∈ Iio b := by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith
    simpa [g, abs_neg] using hRbd (-x) hx' (by simpa [abs_neg] using hRx)
  intro x hx y hy hxy
  have h1 : -y ∈ Ioi (-b) := by simp only [mem_Iio, mem_Ioi] at hy ⊢; linarith
  have h2 : -x ∈ Ioi (-b) := by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith
  simpa [g] using PaperLib.ConvexOn.antitoneOn_Ioi_of_sublinear hg hg_sub h1 h2 (neg_le_neg hxy)

/-- A convex function on all of `ℝ` that satisfies `f x ≤ ε * |x|` for every `ε > 0` and all
sufficiently large `|x|` is constant. -/
theorem ConvexOn.const_of_sublinear_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → f x ≤ ε * |x|) :
    ∀ x y : ℝ, f x = f y := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · exact (this y x (le_of_not_ge hxy)).symm
  have hanti := PaperLib.ConvexOn.antitoneOn_Ioi_of_sublinear
    (hf.subset (subset_univ (Ioi (x - 1))) (convex_Ioi _))
    (fun ε hε ↦ let ⟨R, hR, h⟩ := hsub ε hε; ⟨R, hR, fun t _ ht ↦ h t ht⟩)
  have hmono := PaperLib.ConvexOn.monotoneOn_Iio_of_sublinear
    (hf.subset (subset_univ (Iio (y + 1))) (convex_Iio _))
    (fun ε hε ↦ let ⟨R, hR, h⟩ := hsub ε hε; ⟨R, hR, fun t _ ht ↦ h t ht⟩)
  exact le_antisymm (hmono (show x < y + 1 by linarith) (show y < y + 1 by linarith) hxy)
    (hanti (show x - 1 < x by linarith) (show x - 1 < y by linarith) hxy)

end PaperLib

namespace PaperLib.EuclideanGeometry

/-! ### Planar Coordinates and Vertical Affine Maps -/

/-- The affine function `(x, y) ↦ p * x + q` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def verticalAffineMap (p q : ℝ) :
    AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ where
  toFun z := p * z 0 + q
  linear :=
    { toFun := fun v ↦ p * v 0
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun r v ↦ by simp; ring }
  map_vadd' v w := by simp; ring

@[simp, grind =]
theorem verticalAffineMap_apply (p q : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    verticalAffineMap p q z = p * z 0 + q := rfl

@[simp, grind =]
theorem verticalAffineMap_linear_apply (p q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (verticalAffineMap p q).linear v = p * v 0 := rfl

/-- `verticalAffineMap p q` has nonzero linear part whenever `p ≠ 0`. -/
theorem verticalAffineMap_linear_ne_zero {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    (verticalAffineMap p q).linear ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (EuclideanSpace.single 0 1)
  rw [verticalAffineMap_linear_apply, LinearMap.zero_apply] at h1
  have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
  rw [h0, mul_one] at h1; exact hp h1

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := rfl

private lemma pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := rfl

private lemma pt2_eta (z : EuclideanSpace ℝ (Fin 2)) : pt2 (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_e2 (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma abs_coord_le_norm_zero (z : EuclideanSpace ℝ (Fin 2)) : |z 0| ≤ ‖z‖ := by
  have h1 : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := by rw [sq_abs, norm_sq_e2]; linarith [sq_nonneg (z 1)]
  nlinarith [abs_nonneg (z 0), norm_nonneg z]

private lemma abs_coord_le_norm_one (z : EuclideanSpace ℝ (Fin 2)) : |z 1| ≤ ‖z‖ := by
  have h1 : |z 1| ^ 2 ≤ ‖z‖ ^ 2 := by rw [sq_abs, norm_sq_e2]; linarith [sq_nonneg (z 0)]
  nlinarith [abs_nonneg (z 1), norm_nonneg z]

private lemma norm_le_abs_add_abs (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ≤ |z 0| + |z 1| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [norm_sq_e2]; nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)]
  nlinarith [norm_nonneg z, abs_nonneg (z 0), abs_nonneg (z 1)]

private lemma continuous_pt2 : Continuous (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2])
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma continuous_coord_zero : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma continuous_coord_one : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
  (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma norm_pt2_x_zero {r : ℝ} (hr : 0 ≤ r) : ‖pt2 (-r) 0‖ = r := by
  have hsq : ‖pt2 (-r) 0‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_e2]; simp [pt2_apply_zero, pt2_apply_one]
  nlinarith [norm_nonneg (pt2 (-r) 0)]

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Affine Wedge Asymptotics and Thin Component Extraction -/

/-- **Affine wedge asymptotics under sublinear growth**: if `U : ℝ² → ℝ` has sublinear growth and
`A z = p * z 0 + q` with `p > 0`, then for every `c > 0` there exists `R > 0` such that for all
`z` with `R ≤ ‖z‖`, we have `U z < A z` on `c * |z 1| ≤ z 0` and `A z < U z` on
`z 0 ≤ -c * |z 1|`. -/
theorem HasSublinearGrowth.exists_radius_lt_gt_of_pos_xSlope
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : HasSublinearGrowth U)
    {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ} {p q c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hA : ∀ z, A z = p * z 0 + q) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : EuclideanSpace ℝ (Fin 2), R ≤ ‖z‖ →
      (c * |z 1| ≤ z 0 → U z < A z) ∧ (z 0 ≤ -c * |z 1| → A z < U z) := by
  let k : ℝ := c / Real.sqrt (1 + c ^ 2)
  have hk_pos : 0 < k := div_pos hc (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨R₀, hR₀, hR₀_bd⟩ := (hasSublinearGrowth_iff U).mp hU (p * k / 2) (by positivity)
  let R : ℝ := max R₀ (2 * |q| / (p * k) + 1)
  have hk_norm : ∀ z : EuclideanSpace ℝ (Fin 2), c * |z 1| ≤ |z 0| → k * ‖z‖ ≤ |z 0| := by
    intro z hcz
    have hsq_c : c ^ 2 * (z 1) ^ 2 ≤ (z 0) ^ 2 := by
      have h1 : (c * |z 1|) ^ 2 ≤ |z 0| ^ 2 :=
        by rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hcz
      rw [mul_pow, sq_abs, sq_abs] at h1; exact h1
    have hsq : c ^ 2 * ‖z‖ ^ 2 ≤ (1 + c ^ 2) * (z 0) ^ 2 := by rw [norm_sq_e2]; nlinarith
    have hsq2 : (k * ‖z‖) ^ 2 ≤ |z 0| ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs, div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith [mul_nonneg hk_pos.le (norm_nonneg z), abs_nonneg (z 0)]
  refine ⟨R, lt_of_lt_of_le hR₀ (le_max_left _ _), fun z hz ↦ ?_⟩
  have hUz : |U z| ≤ p * k / 2 * ‖z‖ := hR₀_bd z ((le_max_left _ _).trans hz)
  have hq_lt : |q| < p * k / 2 * ‖z‖ := by
    have h2 := (div_le_iff₀ (by positivity : 0 < p * k)).mp
      (show 2 * |q| / (p * k) ≤ R - 1 by linarith [le_max_right R₀ (2 * |q| / (p * k) + 1)])
    nlinarith [mul_pos hp hk_pos]
  constructor
  · intro hright
    have hx_nn : 0 ≤ z 0 := le_trans (by positivity) hright
    have hkz : k * ‖z‖ ≤ z 0 := by
      simpa [abs_of_nonneg hx_nn] using hk_norm z (by simpa [abs_of_nonneg hx_nn] using hright)
    rw [hA z]
    have hpx : p * k * ‖z‖ ≤ p * z 0 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkz hp.le
    linarith [(abs_le.mp hUz).2, neg_abs_le q]
  · intro hleft
    have hx_np : z 0 ≤ 0 := le_trans hleft (by nlinarith [abs_nonneg (z 1)])
    have hkz : k * ‖z‖ ≤ -z 0 := by
      have hcz : c * |z 1| ≤ |z 0| := by rw [abs_of_nonpos hx_np]; linarith
      simpa [abs_of_nonpos hx_np] using hk_norm z hcz
    rw [hA z]
    have hpx : p * z 0 ≤ -(p * k * ‖z‖) := by
      have := mul_le_mul_of_nonneg_left hkz hp.le; linarith
    linarith [(abs_le.mp hUz).1, le_abs_self q]

private lemma isPreconnected_leftWedge (c R : ℝ) (hc : 0 < c) (hR : 0 < R) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ -c * |z 1| ∧ R ≤ ‖z‖} := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ≤ -c * |z 1| ∧ R ≤ ‖z‖}
  let anchor : EuclideanSpace ℝ (Fin 2) := pt2 (-R) 0
  have hjoin : ∀ z ∈ K, z ∈ connectedComponentIn K anchor := fun z hz ↦ by
    let M : ℝ := max ‖z‖ R
    have hMR : R ≤ M := le_max_right _ _
    have hz0_np : z 0 ≤ 0 := le_trans hz.1 (by nlinarith [abs_nonneg (z 1)])
    have hseg1_sub : (fun t : ℝ ↦ pt2 (-((1 - t) * R + t * M)) 0) '' Icc 0 1 ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      have hval : R ≤ (1 - t) * R + t * M := by nlinarith [ht.1, ht.2]
      refine ⟨by simp [pt2_apply_zero, pt2_apply_one]; linarith, ?_⟩
      rwa [norm_pt2_x_zero (le_trans hR.le hval)]
    have hseg1_conn : IsPreconnected
        ((fun t : ℝ ↦ pt2 (-((1 - t) * R + t * M)) 0) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_pt2.comp
        (((continuous_const.sub continuous_id).mul continuous_const |>.add
          (continuous_id.mul continuous_const)).neg.prodMk continuous_const)).continuousOn
    have hM_cc : pt2 (-M) 0 ∈ connectedComponentIn K anchor :=
      hseg1_conn.subset_connectedComponentIn
        ⟨0, left_mem_Icc.mpr zero_le_one, by simp [anchor]⟩ hseg1_sub
        ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
    have hM_ge_cz : c * |z 1| ≤ M := by
      have h2 : -z 0 ≤ ‖z‖ := by
        have := abs_coord_le_norm_zero z; rwa [abs_of_nonpos hz0_np] at this
      linarith [hz.1, le_max_left ‖z‖ R]
    have hseg2_sub : (fun t : ℝ ↦ pt2 (-M) (t * z 1)) '' Icc 0 1 ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [pt2_apply_zero, pt2_apply_one, abs_mul, abs_of_nonneg ht.1]
        have hctz : c * (t * |z 1|) ≤ c * |z 1| :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hc.le
        linarith
      · have hsq : M ^ 2 ≤ ‖pt2 (-M) (t * z 1)‖ ^ 2 := by
          rw [norm_sq_e2]; simp only [pt2_apply_zero, pt2_apply_one]
          nlinarith [sq_nonneg (t * z 1)]
        exact hMR.trans (by nlinarith [norm_nonneg (pt2 (-M) (t * z 1))])
    have hseg2_conn : IsPreconnected ((fun t : ℝ ↦ pt2 (-M) (t * z 1)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_pt2.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))).continuousOn
    have hmid_cc : pt2 (-M) (z 1) ∈ connectedComponentIn K anchor := by
      rw [connectedComponentIn_eq hM_cc]
      exact hseg2_conn.subset_connectedComponentIn
        ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩ hseg2_sub
        ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
    have hnegM_le : -M ≤ z 0 := by
      have := abs_coord_le_norm_zero z; rw [abs_of_nonpos hz0_np] at this
      linarith [le_max_left ‖z‖ R]
    have hseg3_sub : (fun t : ℝ ↦ pt2 ((1 - t) * (-M) + t * z 0) (z 1)) '' Icc 0 1 ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      have hx_le : (1 - t) * (-M) + t * z 0 ≤ z 0 := by nlinarith [ht.1, ht.2]
      refine ⟨by simp only [pt2_apply_zero, pt2_apply_one]; linarith [hz.1], ?_⟩
      have hsq : ‖z‖ ^ 2 ≤ ‖pt2 ((1 - t) * (-M) + t * z 0) (z 1)‖ ^ 2 := by
        rw [norm_sq_e2, norm_sq_e2]; simp only [pt2_apply_zero, pt2_apply_one]; nlinarith [hz0_np]
      have hle_n : ‖z‖ ≤ ‖pt2 ((1 - t) * (-M) + t * z 0) (z 1)‖ := by
        nlinarith [norm_nonneg z, norm_nonneg (pt2 ((1 - t) * (-M) + t * z 0) (z 1))]
      exact hz.2.trans hle_n
    have hseg3_conn : IsPreconnected
        ((fun t : ℝ ↦ pt2 ((1 - t) * (-M) + t * z 0) (z 1)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_pt2.comp
        (((continuous_const.sub continuous_id).mul continuous_const |>.add
          (continuous_id.mul continuous_const)).prodMk continuous_const)).continuousOn
    rw [connectedComponentIn_eq hmid_cc]
    exact hseg3_conn.subset_connectedComponentIn
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩ hseg3_sub
      ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using pt2_eta z⟩
  have hK_eq : K = connectedComponentIn K anchor :=
    Subset.antisymm hjoin (connectedComponentIn_subset K anchor)
  change IsPreconnected K; rw [hK_eq]; exact isPreconnected_connectedComponentIn

/-- **Thin superlevel component extraction**: if `U : ℝ² → ℝ` has sublinear growth,
`A z = p * z 0 + q` with `p > 0`, and `{z | A z < U z}` is disconnected, then `{z | A z < U z}`
has a connected component `Ω` that is asymptotically confined to every narrow vertical cone
`{z | |z 0| < c * |z 1|} ∪ Metric.ball 0 R`. -/
theorem HasSublinearGrowth.exists_thin_component_superlevel
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : HasSublinearGrowth U)
    {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ} {p q : ℝ}
    (hp : 0 < p) (hA : ∀ z, A z = p * z 0 + q)
    (hdisc : ¬ IsPreconnected {z | A z < U z}) :
    ∃ z₀ ∈ {z | A z < U z},
      ∀ c : ℝ, 0 < c → ∃ R : ℝ, 0 < R ∧
        connectedComponentIn {z | A z < U z} z₀ ⊆
          {z | |z 0| < c * |z 1|} ∪ Metric.ball 0 R := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | A z < U z}
  obtain ⟨R₁, hR₁, hwedge₁⟩ := hU.exists_radius_lt_gt_of_pos_xSlope hp one_pos hA
  let base : EuclideanSpace ℝ (Fin 2) := pt2 (-R₁) 0
  have hnorm_base : ‖base‖ = R₁ := norm_pt2_x_zero hR₁.le
  have hex : ∃ z₀ ∈ S, z₀ ∉ connectedComponentIn S base := by
    by_contra hall; push Not at hall
    have hSeq : S = connectedComponentIn S base :=
      Subset.antisymm hall (connectedComponentIn_subset S base)
    exact hdisc (by change IsPreconnected S; rw [hSeq]; exact isPreconnected_connectedComponentIn)
  obtain ⟨z₀, hz₀S, hz₀_not⟩ := hex
  refine ⟨z₀, hz₀S, fun c hc ↦ ?_⟩
  obtain ⟨Rc, hRc, hwedge_c⟩ := hU.exists_radius_lt_gt_of_pos_xSlope hp hc hA
  refine ⟨Rc, hRc, fun z hz_cc ↦ ?_⟩
  by_cases hball : ‖z‖ < Rc
  · exact Or.inr (by simpa [Metric.mem_ball, dist_zero_right] using hball)
  · push Not at hball; left; change |z 0| < c * |z 1|
    have hzS : z ∈ S := connectedComponentIn_subset S z₀ hz_cc
    have hnot_right : ¬ c * |z 1| ≤ z 0 := fun hr ↦ not_lt.mpr ((hwedge_c z hball).1 hr).le hzS
    have hnot_left : ¬ z 0 ≤ -c * |z 1| := fun hl ↦ by
      let Kc : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 ≤ -c * |w 1| ∧ Rc ≤ ‖w‖}
      let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 ≤ -1 * |w 1| ∧ R₁ ≤ ‖w‖}
      let M : ℝ := max R₁ Rc
      let pM : EuclideanSpace ℝ (Fin 2) := pt2 (-M) 0
      have hM_pos : 0 < M := lt_of_lt_of_le hR₁ (le_max_left _ _)
      have hnorm_pM : ‖pM‖ = M := norm_pt2_x_zero hM_pos.le
      have hpM_in_base : pM ∈ connectedComponentIn S base :=
        (isPreconnected_leftWedge 1 R₁ one_pos hR₁).subset_connectedComponentIn
          (⟨by simp [base, pt2_apply_zero, pt2_apply_one]; linarith, hnorm_base.ge⟩ : base ∈ K₁)
          (fun w hw ↦ (hwedge₁ w hw.2).2 (by simpa using hw.1))
          (⟨by simp [pM, pt2_apply_zero, pt2_apply_one]; linarith,
            by rw [hnorm_pM]; exact le_max_left _ _⟩ : pM ∈ K₁)
      have hz_in_base : z ∈ connectedComponentIn S base := by
        rw [connectedComponentIn_eq hpM_in_base]
        exact (isPreconnected_leftWedge c Rc hc hRc).subset_connectedComponentIn
          (⟨by simp [pM, pt2_apply_zero, pt2_apply_one]; linarith,
            by rw [hnorm_pM]; exact le_max_right _ _⟩ : pM ∈ Kc)
          (fun w hw ↦ (hwedge_c w hw.2).2 hw.1) ⟨hl, hball⟩
      have hsame : connectedComponentIn S z₀ = connectedComponentIn S base := by
        rw [connectedComponentIn_eq hz_cc, connectedComponentIn_eq hz_in_base]
      exact hz₀_not (hsame ▸ mem_connectedComponentIn hz₀S)
    push Not at hnot_right hnot_left
    exact abs_lt.mpr ⟨by linarith, hnot_right⟩

/-! ### Existence of a Vertical Level Line in a Thin Component -/

private lemma eq_on_frontier_component {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU_cont : Continuous U)
    {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ} {z_init z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ frontier (connectedComponentIn {w | A w < U w} z_init)) :
    U z = A z := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | A w < U w}
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := connectedComponentIn S z_init
  have hS_open : IsOpen S := isOpen_lt A.continuous_of_finiteDimensional hU_cont
  have hΩ_open : IsOpen Ω := hS_open.connectedComponentIn
  rw [hΩ_open.frontier_eq] at hz
  have hle : A z ≤ U z :=
    (closure_minimal
      (fun w hw ↦ le_of_lt (show A w < U w from connectedComponentIn_subset S z_init hw))
      (isClosed_le A.continuous_of_finiteDimensional hU_cont)) hz.1
  by_contra hne
  have hlt : A z < U z := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨_, hw_cc, hwΩ⟩ := mem_closure_iff_nhds.mp hz.1 _
    (connectedComponentIn_mem_nhds (hS_open.mem_nhds hlt))
  have heq : connectedComponentIn S z = Ω :=
    connectedComponentIn_eq hw_cc ▸ (connectedComponentIn_eq hwΩ).symm
  exact hz.2 (heq ▸ mem_connectedComponentIn hlt)

/-- Shared steps 1–5 of the vertical level-line lemma: the slice supremum
`h t = sSup {W z | z ∈ Ω, z 1 = t}` is defined on all of `ℝ` (the `y`-projection of `Ω` is `univ`)
and is a positive constant `h₀`. -/
private lemma level_line_const_slice_sup {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_cont : Continuous U) (hU : HasNoBoundedAffineCap U)
    {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ} {z_init : EuclideanSpace ℝ (Fin 2)}
    (hz_init : z_init ∈ {z | A z < U z})
    (hstrip : ∀ T : ℝ, 0 < T →
      IsBounded (connectedComponentIn {z | A z < U z} z_init ∩ {z | |z 1| ≤ T}))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ z ∈ connectedComponentIn {z | A z < U z} z_init, T ≤ |z 1| →
        |z 0| ≤ ε * |z 1| ∧ U z - A z ≤ ε * |z 1|) :
    let Ω := connectedComponentIn {z | A z < U z} z_init
    let W := fun z ↦ U z - A z
    ∃ h₀ : ℝ, 0 < h₀ ∧ (∀ z ∈ closure Ω, W z ≤ h₀) ∧
      (∀ t : ℝ, (Ω ∩ {z | z 1 = t}).Nonempty ∧
        sSup (W '' (Ω ∩ {z | z 1 = t})) = h₀) ∧
      (∀ T : ℝ, 0 < T → IsCompact (closure Ω ∩ {z | |z 1| ≤ T})) := by
  intro Ω W
  have hS_open : IsOpen {z | A z < U z} := isOpen_lt A.continuous_of_finiteDimensional hU_cont
  have hΩ_open : IsOpen Ω := hS_open.connectedComponentIn
  have hW_cont : Continuous W := hU_cont.sub A.continuous_of_finiteDimensional
  have hW_pos : ∀ z ∈ Ω, 0 < W z := fun z hz ↦ sub_pos.mpr (connectedComponentIn_subset _ _ hz)
  have hW_fr : ∀ z ∈ frontier Ω, W z = 0 := fun z hz ↦
    sub_eq_zero.mpr (eq_on_frontier_component hU_cont hz)
  have hΩ_unb : ¬ IsBounded Ω := ((hasNoBoundedAffineCap_iff U).mp hU A).1 z_init hz_init
  let I : Set ℝ := (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) '' Ω
  have hI_ord : OrdConnected I :=
    isPreconnected_iff_ordConnected.mp
      (isPreconnected_connectedComponentIn.image _ continuous_coord_one.continuousOn)
  have hI_open : IsOpen I := Metric.isOpen_iff.mpr fun t ⟨z, hzΩ, hzt⟩ ↦ by
    subst hzt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine ⟨r, hr, fun t' ht' ↦ ⟨pt2 (z 0) t', hball ?_, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖pt2 (z 0) t' - z‖ ^ 2 = (t' - z 1) ^ 2 := by
      rw [norm_sq_e2]; simp [pt2_apply_zero, pt2_apply_one]
    have hdist : |t' - z 1| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht'
    have hnorm : ‖pt2 (z 0) t' - z‖ = |t' - z 1| := by
      nlinarith [sq_abs (t' - z 1), norm_nonneg (pt2 (z 0) t' - z), abs_nonneg (t' - z 1)]
    rwa [hnorm]
  have hI_ne : I.Nonempty := ⟨z_init 1, z_init, mem_connectedComponentIn hz_init, rfl⟩
  have hI_unb : ¬ IsBounded I := fun hIb ↦ by
    obtain ⟨T, hT⟩ := hIb.subset_closedBall 0
    refine hΩ_unb ((hstrip (max T 0 + 1) (by positivity)).subset fun z hz ↦ ⟨hz, ?_⟩)
    have hzI : |z 1| ≤ T := by
      simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hT ⟨z, hz, rfl⟩
    change |z 1| ≤ max T 0 + 1; linarith [le_max_left T 0]
  have hcl_slab_compact : ∀ T : ℝ, 0 < T → IsCompact (closure Ω ∩ {z | |z 1| ≤ T}) := fun T hT ↦ by
    have hsub : closure Ω ∩ {z | |z 1| ≤ T} ⊆ closure (Ω ∩ {z | |z 1| ≤ T + 1}) := by
      rintro z ⟨hzcl, hzT⟩
      rw [mem_closure_iff_nhds] at hzcl ⊢
      intro V hV
      have hnh : {w : EuclideanSpace ℝ (Fin 2) | |w 1| < T + 1} ∈ 𝓝 z :=
        (isOpen_lt (continuous_abs.comp continuous_coord_one) continuous_const).mem_nhds
          (show |z 1| < T + 1 by linarith [show |z 1| ≤ T from hzT])
      obtain ⟨w, ⟨hwV, hwT⟩, hwΩ⟩ := hzcl (V ∩ {w | |w 1| < T + 1}) (inter_mem hV hnh)
      exact ⟨w, hwV, hwΩ, le_of_lt (show |w 1| < T + 1 from hwT)⟩
    exact isCompact_of_isClosed_isBounded
      (isClosed_closure.inter
        (isClosed_le (continuous_abs.comp continuous_coord_one) continuous_const))
      ((hstrip (T + 1) (by positivity)).closure.subset hsub)
  let slice (t : ℝ) : Set ℝ := W '' (Ω ∩ {z | z 1 = t})
  have hslice_ne : ∀ t ∈ I, (slice t).Nonempty := by
    rintro t ⟨z, hzΩ, rfl⟩; exact ⟨W z, z, ⟨hzΩ, rfl⟩, rfl⟩
  have hslice_bdd : ∀ t : ℝ, BddAbove (slice t) := fun t ↦ by
    have hsub : Ω ∩ {z | z 1 = t} ⊆ closure Ω ∩ {z | |z 1| ≤ |t| + 1} := fun z ⟨hzΩ, hzt⟩ ↦
      ⟨subset_closure hzΩ, by change |z 1| ≤ |t| + 1; rw [hzt]; linarith⟩
    exact ((hcl_slab_compact (|t| + 1) (by positivity)).image hW_cont).bddAbove.mono
      (Set.image_mono hsub)
  let h : ℝ → ℝ := fun t ↦ sSup (slice t)
  have h_pos : ∀ t ∈ I, 0 < h t := by
    rintro t ⟨z, hzΩ, rfl⟩
    exact lt_of_lt_of_le (hW_pos z hzΩ) (le_csSup (hslice_bdd (z 1)) ⟨z, ⟨hzΩ, rfl⟩, rfl⟩)
  have h_le : ∀ z ∈ Ω, W z ≤ h (z 1) := fun z hzΩ ↦
    le_csSup (hslice_bdd (z 1)) ⟨z, ⟨hzΩ, rfl⟩, rfl⟩
  have h_convex : ConvexOn ℝ I h := by
    refine convexOn_of_slope_mono_adjacent hI_ord.convex fun {t₁ t₀ t₂} ht₁ ht₂ h10 h02 ↦ ?_
    have h12 : 0 < t₂ - t₁ := by linarith
    let lamSlope : ℝ := (h t₂ - h t₁) / (t₂ - t₁)
    let lam : ℝ → ℝ := fun y ↦ h t₁ + lamSlope * (y - t₁)
    have hlam_t1 : lam t₁ = h t₁ := by simp [lam]
    have hlam_t2 : lam t₂ = h t₂ := by
      dsimp [lam, lamSlope]; rw [div_mul_cancel₀ _ h12.ne']; ring
    have hlam_pos : ∀ y ∈ Icc t₁ t₂, 0 < lam y := fun y hy ↦ by
      have h1 := h_pos t₁ ht₁; have h2 := h_pos t₂ ht₂
      have heq : lam y = ((t₂ - y) * h t₁ + (y - t₁) * h t₂) / (t₂ - t₁) := by
        dsimp [lam, lamSlope]; field_simp [h12.ne']; ring
      rw [heq]; refine div_pos ?_ h12
      rcases hy.1.eq_or_lt with rfl | hy1
      · nlinarith
      · nlinarith [hy.2]
    let B : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
      A + { toFun := fun z ↦ lam (z 1)
            linear := { toFun := fun v ↦ lamSlope * v 1
                        map_add' := fun u v ↦ by simp; ring
                        map_smul' := fun r v ↦ by simp; ring }
            map_vadd' := fun v w ↦ by simp [lam]; ring }
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ {z | t₁ < z 1 ∧ z 1 < t₂}
    have hD_open : IsOpen D := hΩ_open.inter
      ((isOpen_lt continuous_const continuous_coord_one).inter
        (isOpen_lt continuous_coord_one continuous_const))
    have hD_bdd : IsBounded D :=
      (hstrip (max |t₁| |t₂| + 1) (by positivity)).subset fun z ⟨hzΩ, hzt1, hzt2⟩ ↦ ⟨hzΩ, by
        change |z 1| ≤ max |t₁| |t₂| + 1
        exact abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|],
          by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|]⟩⟩
    have hfr_le : ∀ z ∈ frontier D, U z - B z ≤ 0 := fun z hzfr ↦ by
      rw [hD_open.frontier_eq] at hzfr
      have hz_inter := closure_inter_subset_inter_closure Ω {z | t₁ < z 1 ∧ z 1 < t₂} hzfr.1
      have hcl_y : closure {w : EuclideanSpace ℝ (Fin 2) | t₁ < w 1 ∧ w 1 < t₂} ⊆
          {w | t₁ ≤ w 1 ∧ w 1 ≤ t₂} :=
        closure_minimal (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩)
          ((isClosed_le continuous_const continuous_coord_one).inter
            (isClosed_le continuous_coord_one continuous_const))
      have hz_y : z 1 ∈ Icc t₁ t₂ := hcl_y hz_inter.2
      change U z - (A z + lam (z 1)) ≤ 0
      rw [show U z - (A z + lam (z 1)) = W z - lam (z 1) by dsimp [W]; ring]
      by_cases hzΩ : z ∈ Ω
      · have hy_bd : z 1 = t₁ ∨ z 1 = t₂ := by
          by_contra hne; push Not at hne
          exact hzfr.2 ⟨hzΩ, lt_of_le_of_ne hz_y.1 (Ne.symm hne.1), lt_of_le_of_ne hz_y.2 hne.2⟩
        rcases hy_bd with hy1 | hy2
        · have hle := h_le z hzΩ; rw [hy1] at hle ⊢; linarith [hlam_t1]
        · have hle := h_le z hzΩ; rw [hy2] at hle ⊢; linarith [hlam_t2]
      · rw [hW_fr z (hΩ_open.frontier_eq ▸ ⟨hz_inter.1, hzΩ⟩)]; linarith [hlam_pos (z 1) hz_y]
    have hD_le := hU.le_of_frontier_le B hD_open hD_bdd hfr_le
    have h_t0_le : h t₀ ≤ lam t₀ := by
      refine csSup_le (hslice_ne t₀ (hI_ord.out ht₁ ht₂ ⟨h10.le, h02.le⟩)) ?_
      rintro _ ⟨z, ⟨hzΩ, hzt0⟩, rfl⟩
      have hbd := hD_le z ⟨hzΩ, hzt0.symm ▸ h10, hzt0.symm ▸ h02⟩
      change U z - (A z + lam (z 1)) ≤ 0 at hbd; rw [hzt0] at hbd; dsimp [W]; linarith
    rw [div_le_div_iff₀ (sub_pos.mpr h10) (sub_pos.mpr h02)]
    have hmul : h t₀ * (t₂ - t₁) ≤ (h t₁ + (h t₂ - h t₁) / (t₂ - t₁) * (t₀ - t₁)) * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right h_t0_le h12.le
    have hsimp : (h t₁ + (h t₂ - h t₁) / (t₂ - t₁) * (t₀ - t₁)) * (t₂ - t₁) =
        h t₁ * (t₂ - t₁) + (h t₂ - h t₁) * (t₀ - t₁) := by field_simp [h12.ne']
    linarith
  have h_sub_I : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t ∈ I, R ≤ |t| → h t ≤ ε * |t| := fun ε hε ↦ by
    obtain ⟨T, hT, hTbd⟩ := hdecay ε hε
    refine ⟨T, hT, fun t ht hTt ↦ csSup_le (hslice_ne t ht) ?_⟩
    rintro _ ⟨z, ⟨hzΩ, hzt⟩, rfl⟩; have hbd := (hTbd z hzΩ (hzt.symm ▸ hTt)).2; rwa [hzt] at hbd
  have h_bdd_end : ∀ r : ℝ, r ∉ I → ∀ δ : ℝ, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ t ∈ I, |t - r| < η → h t ≤ δ := fun r hr δ hδ ↦ by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ z ∈ Ω, |z 1 - r| < (1 : ℝ) / (n + 1) ∧ δ < W z := fun n ↦ by
      obtain ⟨t, htI, htr, hht⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨_, ⟨z, ⟨hzΩ, rfl⟩, rfl⟩, hWz⟩ :=
        (lt_csSup_iff (hslice_bdd t) (hslice_ne t htI)).mp hht
      exact ⟨z, hzΩ, htr, hWz⟩
    choose z hzΩ hzy hzW using hseq
    have hzK : ∀ n, z n ∈ closure Ω ∩ {w | |w 1| ≤ |r| + 1} := fun n ↦ ⟨subset_closure (hzΩ n), by
      have h1 : |z n 1 - r| < 1 :=
        lt_of_lt_of_le (hzy n) ((div_le_one (by positivity)).mpr (by linarith))
      change |z n 1| ≤ |r| + 1; linarith [abs_sub_abs_le_abs_sub (z n 1) r]⟩
    obtain ⟨w, hwK, φ, hφ_mono, hφ_lim⟩ :=
      (hcl_slab_compact (|r| + 1) (by positivity)).tendsto_subseq hzK
    have hw_y : w 1 = r := tendsto_nhds_unique ((continuous_coord_one.tendsto w).comp hφ_lim) <|
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        calc |(z (φ n)) 1 - r| < 1 / ((φ n : ℝ) + 1) := hzy (φ n)
          _ ≤ 1 / ((N : ℝ) + 1) := by gcongr; exact_mod_cast le_trans hn (hφ_mono.id_le n)
          _ < ε := hN
    have hW_ge : δ ≤ W w := ge_of_tendsto' ((hW_cont.tendsto w).comp hφ_lim) fun n ↦ (hzW (φ n)).le
    linarith [hW_fr w (hΩ_open.frontier_eq ▸ ⟨hwK.1, fun hwΩ ↦ hr ⟨w, hwΩ, hw_y⟩⟩)]
  have hI_univ : I = univ := by
    by_contra hne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ ∉ I := by
      by_contra hall; push Not at hall; exact hne (eq_univ_of_forall hall)
    obtain ⟨t_in, ht_in⟩ := hI_ne
    have hI_ne' : I.Nonempty := ⟨t_in, ht_in⟩
    have hcase : (∀ t, t_in ≤ t → t ∈ I) ∨ (∀ t, t ≤ t_in → t ∈ I) := by
      by_contra hboth; push Not at hboth
      obtain ⟨⟨u, htu, hu⟩, ⟨l, hlt, hl⟩⟩ := hboth
      exact hI_unb ((Metric.isBounded_Icc l u).subset fun t ht ↦
        ⟨by by_contra h1; push Not at h1; exact hl (hI_ord.out ht ht_in ⟨h1.le, hlt⟩),
         by by_contra h2; push Not at h2; exact hu (hI_ord.out ht_in ht ⟨htu, h2.le⟩)⟩)
    rcases hcase with hright | hleft
    · have hr₀_lt : r₀ < t_in := lt_of_not_ge fun hge ↦ hr₀ (hright r₀ hge)
      have hbdd_below : BddBelow I := ⟨r₀, fun t ht ↦ by
        by_contra hlt; push Not at hlt; exact hr₀ (hI_ord.out ht ht_in ⟨hlt.le, hr₀_lt.le⟩)⟩
      let a : ℝ := sInf I
      have ha_not : a ∉ I := fun haI ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open a haI
        have hlt : a - δ / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ)]; linarith)
        linarith [csInf_le hbdd_below hlt]
      have hI_eq : I = Ioi a := by
        ext t; constructor
        · intro ht; exact lt_of_le_of_ne (csInf_le hbdd_below ht) (fun h ↦ ha_not (h ▸ ht))
        · intro ht
          obtain ⟨s, hsI, hsa⟩ := exists_lt_of_csInf_lt hI_ne' ht
          by_cases hst : t ≤ t_in
          · exact hI_ord.out hsI ht_in ⟨hsa.le, hst⟩
          · exact hright t (le_of_not_ge hst)
      have hanti := PaperLib.ConvexOn.antitoneOn_Ioi_of_sublinear
        (hI_eq ▸ h_convex) (hI_eq ▸ h_sub_I)
      obtain ⟨η, hη, hη_le⟩ := h_bdd_end a ha_not (h t_in / 2) (half_pos (h_pos t_in ht_in))
      have ha_lt_t : a < t_in := by simpa [hI_eq] using ht_in
      let d_min : ℝ := min (η / 2) ((t_in - a) / 2)
      have hd_pos : 0 < d_min := lt_min (half_pos hη) (half_pos (sub_pos.mpr ha_lt_t))
      have ht_near_I : a + d_min ∈ I := by rw [hI_eq]; change a < a + d_min; linarith
      have ht_near_le : h (a + d_min) ≤ h t_in / 2 := hη_le (a + d_min) ht_near_I (by
        rw [add_sub_cancel_left, abs_of_pos hd_pos]
        linarith [min_le_left (η / 2) ((t_in - a) / 2)])
      have ht_in_le : h t_in ≤ h (a + d_min) := hanti (hI_eq ▸ ht_near_I) ha_lt_t (by
        linarith [min_le_right (η / 2) ((t_in - a) / 2)])
      linarith [h_pos t_in ht_in]
    · have ht_in_lt : t_in < r₀ := lt_of_not_ge fun hle ↦ hr₀ (hleft r₀ hle)
      have hbdd_above : BddAbove I := ⟨r₀, fun t ht ↦ by
        by_contra hgt; push Not at hgt; exact hr₀ (hI_ord.out ht_in ht ⟨ht_in_lt.le, hgt.le⟩)⟩
      let b : ℝ := sSup I
      have hb_not : b ∉ I := fun hbI ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open b hbI
        have hgt : b + δ / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith)
        linarith [le_csSup hbdd_above hgt]
      have hI_eq : I = Iio b := by
        ext t; constructor
        · intro ht; exact lt_of_le_of_ne (le_csSup hbdd_above ht) (fun h ↦ hb_not (h ▸ ht))
        · intro ht
          obtain ⟨s, hsI, hts⟩ := exists_lt_of_lt_csSup hI_ne' ht
          by_cases hts2 : t_in ≤ t
          · exact hI_ord.out ht_in hsI ⟨hts2, hts.le⟩
          · exact hleft t (le_of_not_ge hts2)
      have hmono := PaperLib.ConvexOn.monotoneOn_Iio_of_sublinear
        (hI_eq ▸ h_convex) (hI_eq ▸ h_sub_I)
      obtain ⟨η, hη, hη_le⟩ := h_bdd_end b hb_not (h t_in / 2) (half_pos (h_pos t_in ht_in))
      have ht_lt_b : t_in < b := by simpa [hI_eq] using ht_in
      let d_min : ℝ := min (η / 2) ((b - t_in) / 2)
      have hd_pos : 0 < d_min := lt_min (half_pos hη) (half_pos (sub_pos.mpr ht_lt_b))
      have ht_near_I : b - d_min ∈ I := by rw [hI_eq]; change b - d_min < b; linarith
      have ht_near_le : h (b - d_min) ≤ h t_in / 2 := hη_le (b - d_min) ht_near_I (by
        rw [show b - d_min - b = -d_min by ring, abs_neg, abs_of_pos hd_pos]
        linarith [min_le_left (η / 2) ((b - t_in) / 2)])
      have ht_in_le : h t_in ≤ h (b - d_min) := hmono ht_lt_b (hI_eq ▸ ht_near_I) (by
        linarith [min_le_right (η / 2) ((b - t_in) / 2)])
      linarith [h_pos t_in ht_in]
  have h_const : ∀ t₁ t₂ : ℝ, h t₁ = h t₂ :=
    PaperLib.ConvexOn.const_of_sublinear_univ (hI_univ ▸ h_convex) (fun ε hε ↦
      let ⟨R, hR, hRbd⟩ := h_sub_I ε hε; ⟨R, hR, fun t ht ↦ hRbd t (hI_univ ▸ mem_univ t) ht⟩)
  refine ⟨h 0, h_pos 0 (hI_univ ▸ mem_univ 0),
    closure_minimal (fun z hz ↦ (h_le z hz).trans (h_const (z 1) 0).le)
      (isClosed_le hW_cont continuous_const),
    fun t ↦ ?_, hcl_slab_compact⟩
  obtain ⟨z, hzΩ, hzt⟩ : t ∈ I := hI_univ ▸ mem_univ t
  exact ⟨⟨z, hzΩ, hzt⟩, h_const t 0⟩

/-- **Vertical level-line lemma**: suppose `U : ℝ² → ℝ` is continuous and satisfies Property (P),
`A z = p * z 0 + q`, and `Ω` is a connected component of `{z | A z < U z}` whose horizontal slabs
`Ω ∩ {|z 1| ≤ T}` are bounded and which satisfies the sublinear asymptotic decay
`|z 0| ≤ ε * |z 1|` and `U z - A z ≤ ε * |z 1|` for large `|z 1|`. Then `Ω` contains a complete
vertical line along which `U` is constant. -/
theorem HasNoBoundedAffineCap.exists_vertical_level_line
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU_cont : Continuous U)
    (hU : HasNoBoundedAffineCap U) {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ} {p q : ℝ}
    (hA : ∀ z, A z = p * z 0 + q) {z_init : EuclideanSpace ℝ (Fin 2)}
    (hz_init : z_init ∈ {z | A z < U z})
    (hstrip : ∀ T : ℝ, 0 < T →
      IsBounded (connectedComponentIn {z | A z < U z} z_init ∩ {z | |z 1| ≤ T}))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ z ∈ connectedComponentIn {z | A z < U z} z_init, T ≤ |z 1| →
        |z 0| ≤ ε * |z 1| ∧ U z - A z ≤ ε * |z 1|) :
    ∃ m₀ : ℝ, ∀ t : ℝ,
      WithLp.toLp 2 ![m₀, t] ∈ connectedComponentIn {z | A z < U z} z_init ∧
      U (WithLp.toLp 2 ![m₀, t]) = U (WithLp.toLp 2 ![m₀, 0]) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := connectedComponentIn {z | A z < U z} z_init
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ U z - A z
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt A.continuous_of_finiteDimensional hU_cont).connectedComponentIn
  have hW_cont : Continuous W := hU_cont.sub A.continuous_of_finiteDimensional
  have hW_fr : ∀ z ∈ frontier Ω, W z = 0 := fun z hz ↦
    sub_eq_zero.mpr (eq_on_frontier_component hU_cont hz)
  obtain ⟨h₀, hh₀_pos, hW_le_h₀, hslice, hcl_slab_compact⟩ :=
    level_line_const_slice_sup hU_cont hU hz_init hstrip hdecay
  let M : ℝ → Set ℝ := fun t ↦ {s : ℝ | pt2 s t ∈ closure Ω ∧ W (pt2 s t) = h₀}
  have hM_compact : ∀ t : ℝ, IsCompact (M t) := fun t ↦ by
    let F : Set (EuclideanSpace ℝ (Fin 2)) :=
      (closure Ω ∩ {z | |z 1| ≤ |t| + 1}) ∩ ({z | z 1 = t} ∩ {z | W z = h₀})
    have hF_cpct : IsCompact F := (hcl_slab_compact (|t| + 1) (by positivity)).inter_right
      ((isClosed_eq continuous_coord_one continuous_const).inter
        (isClosed_eq hW_cont continuous_const))
    have hM_eq : M t = (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) '' F := by
      ext s; constructor
      · rintro ⟨hcl, hW⟩; exact ⟨pt2 s t, ⟨⟨hcl, by simp [pt2_apply_one]⟩, rfl, hW⟩, rfl⟩
      · rintro ⟨z, ⟨⟨hcl, _⟩, hzt, hW⟩, rfl⟩
        have hzeq : pt2 (z 0) t = z := by rw [← hzt]; exact pt2_eta z
        exact ⟨hzeq ▸ hcl, hzeq ▸ hW⟩
    rw [hM_eq]; exact hF_cpct.image continuous_coord_zero
  have hM_ne : ∀ t : ℝ, (M t).Nonempty := fun t ↦ by
    let S_cl : Set (EuclideanSpace ℝ (Fin 2)) := closure Ω ∩ {z | z 1 = t}
    have hS_cpct : IsCompact S_cl :=
      (hcl_slab_compact (|t| + 1) (by positivity)).of_isClosed_subset
        (isClosed_closure.inter (isClosed_eq continuous_coord_one continuous_const))
        fun z ⟨hcl, hzt⟩ ↦ ⟨hcl, by change |z 1| ≤ |t| + 1; rw [hzt]; linarith⟩
    obtain ⟨z, hzΩ, hzt⟩ := (hslice t).1
    obtain ⟨zmax, hzmax, hmax⟩ :=
      hS_cpct.exists_isMaxOn ⟨z, subset_closure hzΩ, hzt⟩ hW_cont.continuousOn
    have hWzmax_ge : h₀ ≤ W zmax := by
      rw [← (hslice t).2]
      refine csSup_le ((hslice t).1.image W) ?_
      rintro _ ⟨w, ⟨hwΩ, hwt⟩, rfl⟩; exact hmax ⟨subset_closure hwΩ, hwt⟩
    have hWzmax : W zmax = h₀ := le_antisymm (hW_le_h₀ zmax hzmax.1) hWzmax_ge
    have hzeq : pt2 (zmax 0) t = zmax := by rw [← hzmax.2]; exact pt2_eta zmax
    exact ⟨zmax 0, hzeq ▸ hzmax.1, hzeq ▸ hWzmax⟩
  have hM_in_Ω : ∀ t s, s ∈ M t → pt2 s t ∈ Ω := fun t s ⟨hcl, hW⟩ ↦ by
    by_contra hnotΩ; linarith [hW_fr (pt2 s t) (hΩ_open.frontier_eq ▸ ⟨hcl, hnotΩ⟩)]
  let m : ℝ → ℝ := fun t ↦ sSup (M t)
  have hm_mem : ∀ t : ℝ, m t ∈ M t := fun t ↦ (hM_compact t).sSup_mem (hM_ne t)
  have hm_Ω : ∀ t : ℝ, pt2 (m t) t ∈ Ω := fun t ↦ hM_in_Ω t (m t) (hm_mem t)
  have hm_le : ∀ t s, s ∈ M t → s ≤ m t := fun t s hs ↦ le_csSup (hM_compact t).bddAbove hs
  have hm_convex : ConvexOn ℝ univ m := by
    refine convexOn_of_slope_mono_adjacent convex_univ fun {t₁ t₀ t₂} _ _ h10 h02 ↦ ?_
    have h12 : 0 < t₂ - t₁ := by linarith
    by_contra hnot; push Not at hnot
    let chord : ℝ → ℝ := fun y ↦ m t₁ + (m t₂ - m t₁) / (t₂ - t₁) * (y - t₁)
    have hchord_lt : chord t₀ < m t₀ := by
      rw [div_lt_div_iff₀ (sub_pos.mpr h02) (sub_pos.mpr h10)] at hnot
      have hmul : m t₁ * (t₂ - t₁) + (m t₂ - m t₁) * (t₀ - t₁) < m t₀ * (t₂ - t₁) := by nlinarith
      have hdiv := (div_lt_iff₀ h12).mpr hmul
      have heq : (m t₁ * (t₂ - t₁) + (m t₂ - m t₁) * (t₀ - t₁)) / (t₂ - t₁) = chord t₀ := by
        dsimp [chord]; field_simp [h12.ne']
      linarith
    let η : ℝ := (m t₀ - chord t₀) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    let lamSlope : ℝ := (m t₂ - m t₁) / (t₂ - t₁)
    let lam : ℝ → ℝ := fun y ↦ chord y + η
    have hlam_t1 : lam t₁ = m t₁ + η := by simp [lam, chord]
    have hlam_t2 : lam t₂ = m t₂ + η := by
      dsimp [lam, chord]; rw [div_mul_cancel₀ _ h12.ne']; ring
    have hlam_t0 : lam t₀ < m t₀ := by dsimp [lam, η]; linarith
    let S_box : Set (EuclideanSpace ℝ (Fin 2)) := {z | t₁ < z 1 ∧ z 1 < t₂ ∧ lam (z 1) < z 0}
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ S_box
    have hlam_cont : Continuous lam := by dsimp [lam, chord]; fun_prop
    have hE_open : IsOpen E := hΩ_open.inter
      ((isOpen_lt continuous_const continuous_coord_one).inter
        ((isOpen_lt continuous_coord_one continuous_const).inter
          (isOpen_lt (hlam_cont.comp continuous_coord_one) continuous_coord_zero)))
    have hE_bdd : IsBounded E :=
      (hstrip (max |t₁| |t₂| + 1) (by positivity)).subset fun z ⟨hzΩ, h1, h2, _⟩ ↦ ⟨hzΩ, by
        change |z 1| ≤ max |t₁| |t₂| + 1
        exact abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|],
          by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|]⟩⟩
    let z₀ : EuclideanSpace ℝ (Fin 2) := pt2 (m t₀) t₀
    have hz₀E : z₀ ∈ E := ⟨hm_Ω t₀, h10, h02, hlam_t0⟩
    obtain ⟨zC, _, hCmax⟩ :=
      (isCompact_of_isClosed_isBounded isClosed_closure hE_bdd.closure).exists_isMaxOn
        ⟨z₀, subset_closure hz₀E⟩
        (continuous_coord_zero.sub (hlam_cont.comp continuous_coord_one)).continuousOn
    let C : ℝ := max (zC 0 - lam (zC 1)) 1
    have hC_pos : 0 < C := by positivity
    have hC_ge : ∀ z ∈ closure E, z 0 - lam (z 1) ≤ C := fun z hz ↦
      (hCmax hz).trans (le_max_left _ _)
    have hex_delta : ∀ ti : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ closure Ω, z 1 = ti → m ti + η ≤ z 0 → W z ≤ h₀ - δ := fun ti ↦ by
      let Fi : Set (EuclideanSpace ℝ (Fin 2)) :=
        (closure Ω ∩ {z | |z 1| ≤ |ti| + 1}) ∩ ({z | z 1 = ti} ∩ {z | m ti + η ≤ z 0})
      have hFi_cpct : IsCompact Fi := (hcl_slab_compact (|ti| + 1) (by positivity)).inter_right
        ((isClosed_eq continuous_coord_one continuous_const).inter
          (isClosed_le continuous_const continuous_coord_zero))
      by_cases hne : Fi.Nonempty
      · obtain ⟨zF, hzF, hFmax⟩ := hFi_cpct.exists_isMaxOn hne hW_cont.continuousOn
        have hWzF_lt : W zF < h₀ := lt_of_le_of_ne (hW_le_h₀ zF hzF.1.1) fun heq ↦ by
          have hzeq : pt2 (zF 0) ti = zF := by rw [← hzF.2.1]; exact pt2_eta zF
          have hmem : zF 0 ∈ M ti := ⟨hzeq ▸ hzF.1.1, hzeq ▸ heq⟩
          have hzx : m ti + η ≤ zF 0 := hzF.2.2
          linarith [hm_le ti (zF 0) hmem]
        refine ⟨h₀ - W zF, sub_pos.mpr hWzF_lt, fun z hcl hzt hzx ↦ ?_⟩
        linarith [show W z ≤ W zF from
          hFmax ⟨⟨hcl, by change |z 1| ≤ |ti| + 1; rw [hzt]; linarith⟩, hzt, hzx⟩]
      · refine ⟨1, one_pos, fun z hcl hzt hzx ↦
          absurd ⟨z, ⟨hcl, by change |z 1| ≤ |ti| + 1; rw [hzt]; linarith⟩, hzt, hzx⟩ hne⟩
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hex_delta t₁
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := hex_delta t₂
    let ν : ℝ := min h₀ (min δ₁ δ₂) / (2 * C)
    have hν : 0 < ν := div_pos (lt_min hh₀_pos (lt_min hδ₁ hδ₂)) (by positivity)
    have hνC_eq : ν * C = min h₀ (min δ₁ δ₂) / 2 := by dsimp [ν]; field_simp [hC_pos.ne']
    have hνC_h₀ : ν * C < h₀ := by linarith [min_le_left h₀ (min δ₁ δ₂)]
    have hνC_δ₁ : ν * C < δ₁ := by
      linarith [(min_le_right h₀ (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)]
    have hνC_δ₂ : ν * C < δ₂ := by
      linarith [(min_le_right h₀ (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)]
    let A' : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
      A + { toFun := fun z ↦ h₀ - ν * (z 0 - lam (z 1))
            linear := { toFun := fun v ↦ -ν * (v 0 - lamSlope * v 1)
                        map_add' := fun u v ↦ by simp; ring
                        map_smul' := fun r v ↦ by simp; ring }
            map_vadd' := fun v w ↦ by simp [lam, chord, lamSlope]; ring }
    have hfr_le : ∀ z ∈ frontier E, U z - A' z ≤ 0 := fun z hzfr ↦ by
      rw [hE_open.frontier_eq] at hzfr
      have hz_inter := closure_inter_subset_inter_closure Ω S_box hzfr.1
      have hcl_y1 : closure S_box ⊆ {w | t₁ ≤ w 1} :=
        closure_minimal (fun _ hw ↦ le_of_lt hw.1)
          (isClosed_le continuous_const continuous_coord_one)
      have hcl_y2 : closure S_box ⊆ {w | w 1 ≤ t₂} :=
        closure_minimal (fun _ hw ↦ le_of_lt hw.2.1)
          (isClosed_le continuous_coord_one continuous_const)
      have hcl_x : closure S_box ⊆ {w | lam (w 1) ≤ w 0} :=
        closure_minimal (fun _ hw ↦ le_of_lt hw.2.2)
          (isClosed_le (hlam_cont.comp continuous_coord_one) continuous_coord_zero)
      have hz_y1 : t₁ ≤ z 1 := hcl_y1 hz_inter.2
      have hz_y2 : z 1 ≤ t₂ := hcl_y2 hz_inter.2
      have hz_x : lam (z 1) ≤ z 0 := hcl_x hz_inter.2
      have hrew : U z - A' z = W z - h₀ + ν * (z 0 - lam (z 1)) := by
        change U z - (A z + (h₀ - ν * (z 0 - lam (z 1)))) = U z - A z - h₀ + ν * (z 0 - lam (z 1))
        ring
      rw [hrew]
      have hν_bd : ν * (z 0 - lam (z 1)) ≤ ν * C :=
        mul_le_mul_of_nonneg_left (hC_ge z hzfr.1) hν.le
      by_cases hzΩ : z ∈ Ω
      · by_cases hxeq : z 0 = lam (z 1)
        · rw [hxeq, sub_self, mul_zero, add_zero]; linarith [hW_le_h₀ z hz_inter.1]
        · have hy_eq : z 1 = t₁ ∨ z 1 = t₂ := by
            by_contra hne; push Not at hne
            exact hzfr.2 ⟨hzΩ, lt_of_le_of_ne hz_y1 (Ne.symm hne.1),
              lt_of_le_of_ne hz_y2 hne.2, lt_of_le_of_ne hz_x (Ne.symm hxeq)⟩
          rcases hy_eq with hy1 | hy2
          · have hbd := hδ₁_bd z hz_inter.1 hy1 (by rwa [hy1, hlam_t1] at hz_x); linarith
          · have hbd := hδ₂_bd z hz_inter.1 hy2 (by rwa [hy2, hlam_t2] at hz_x); linarith
      · rw [hW_fr z (hΩ_open.frontier_eq ▸ ⟨hz_inter.1, hzΩ⟩)]; linarith
    have hz₀_le := hU.le_of_frontier_le A' hE_open hE_bdd hfr_le z₀ hz₀E
    have hz₀_val : U z₀ - A' z₀ = ν * (m t₀ - lam t₀) := by
      have hWz₀ : W z₀ = h₀ := (hm_mem t₀).2
      change U z₀ - (A z₀ + (h₀ - ν * (z₀ 0 - lam (z₀ 1)))) = ν * (m t₀ - lam t₀)
      dsimp [z₀] at hWz₀ ⊢; rw [pt2_apply_zero, pt2_apply_one]; dsimp [W] at hWz₀; linarith
    linarith [mul_pos hν (sub_pos.mpr hlam_t0)]
  have hm_sub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → m t ≤ ε * |t| := fun ε hε ↦ by
    obtain ⟨T, hT, hTbd⟩ := hdecay ε hε
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    have hbd := (hTbd (pt2 (m t) t) (hm_Ω t) (by simpa [pt2_apply_one] using ht)).1
    simp only [pt2_apply_zero, pt2_apply_one] at hbd; exact (le_abs_self (m t)).trans hbd
  have hm_const : ∀ t₁ t₂ : ℝ, m t₁ = m t₂ :=
    PaperLib.ConvexOn.const_of_sublinear_univ hm_convex hm_sub
  refine ⟨m 0, fun t ↦ ⟨hm_const t 0 ▸ hm_Ω t, ?_⟩⟩
  have hWt : W (pt2 (m 0) t) = h₀ := hm_const t 0 ▸ (hm_mem t).2
  have hW0 : W (pt2 (m 0) 0) = h₀ := (hm_mem 0).2
  change U (pt2 (m 0) t) = U (pt2 (m 0) 0)
  have hAt : A (pt2 (m 0) t) = p * m 0 + q := by rw [hA]; rfl
  have hA0 : A (pt2 (m 0) 0) = p * m 0 + q := by rw [hA]; rfl
  dsimp [W] at hWt hW0; linarith

/-! ### The Planar Adelson–Vel'skii Ridge Theorem -/

private lemma exists_linearIsometryEquiv_align {g : EuclideanSpace ℝ (Fin 2)} (hg : g ≠ 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∃ e₁ : EuclideanSpace ℝ (Fin 2), ‖e₁‖ = 1 ∧
        (∀ z, inner ℝ g (Φ z) = ‖g‖ * z 0) ∧
        (∀ z, (Φ.symm z) 0 = inner ℝ e₁ z) := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let e₁ : EuclideanSpace ℝ (Fin 2) := ‖g‖⁻¹ • g
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have he₁_sq : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    have := norm_sq_e2 e₁; rw [he₁_norm, one_pow] at this; exact this.symm
  let toF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    pt2 (z 0 * e₁ 0 - z 1 * e₁ 1) (z 0 * e₁ 1 + z 1 * e₁ 0)
  let invF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦
    pt2 (w 0 * e₁ 0 + w 1 * e₁ 1) (-w 0 * e₁ 1 + w 1 * e₁ 0)
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearEquiv :=
        { toFun := toF
          invFun := invF
          map_add' := fun u v ↦ by
            ext i; fin_cases i <;> simp [toF, pt2_apply_zero, pt2_apply_one] <;> ring
          map_smul' := fun r v ↦ by
            ext i; fin_cases i <;> simp [toF, pt2_apply_zero, pt2_apply_one] <;> ring
          left_inv := fun z ↦ by
            ext i; fin_cases i <;> simp only [invF, toF, pt2_apply_zero, pt2_apply_one]
            · calc (z 0 * e₁ 0 - z 1 * e₁ 1) * e₁ 0 + (z 0 * e₁ 1 + z 1 * e₁ 0) * e₁ 1
                  = z 0 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
                _ = z 0 := by rw [he₁_sq, mul_one]
            · calc -(z 0 * e₁ 0 - z 1 * e₁ 1) * e₁ 1 + (z 0 * e₁ 1 + z 1 * e₁ 0) * e₁ 0
                  = z 1 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
                _ = z 1 := by rw [he₁_sq, mul_one]
          right_inv := fun w ↦ by
            ext i; fin_cases i <;> simp only [invF, toF, pt2_apply_zero, pt2_apply_one]
            · calc (w 0 * e₁ 0 + w 1 * e₁ 1) * e₁ 0 - (-w 0 * e₁ 1 + w 1 * e₁ 0) * e₁ 1
                  = w 0 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
                _ = w 0 := by rw [he₁_sq, mul_one]
            · calc (w 0 * e₁ 0 + w 1 * e₁ 1) * e₁ 1 + (-w 0 * e₁ 1 + w 1 * e₁ 0) * e₁ 0
                  = w 1 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
                _ = w 1 := by rw [he₁_sq, mul_one] }
      norm_map' := fun z ↦ by
        have hsq : ‖toF z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_sq_e2, norm_sq_e2]; simp only [toF, pt2_apply_zero, pt2_apply_one]
          calc (z 0 * e₁ 0 - z 1 * e₁ 1) ^ 2 + (z 0 * e₁ 1 + z 1 * e₁ 0) ^ 2
              = (z 0 ^ 2 + z 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
            _ = z 0 ^ 2 + z 1 ^ 2 := by rw [he₁_sq, mul_one]
        change ‖toF z‖ = ‖z‖; nlinarith [norm_nonneg (toF z), norm_nonneg z] }
  refine ⟨Φ, e₁, he₁_norm, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [inner_e2]; change g 0 * (toF z) 0 + g 1 * (toF z) 1 = ‖g‖ * z 0
    simp only [toF, pt2_apply_zero, pt2_apply_one]
    have hg0 : g 0 = ‖g‖ * e₁ 0 := by simp [e₁, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne']
    have hg1 : g 1 = ‖g‖ * e₁ 1 := by simp [e₁, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne']
    rw [hg0, hg1]
    calc ‖g‖ * e₁ 0 * (z 0 * e₁ 0 - z 1 * e₁ 1) + ‖g‖ * e₁ 1 * (z 0 * e₁ 1 + z 1 * e₁ 0)
        = ‖g‖ * z 0 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
      _ = ‖g‖ * z 0 := by rw [he₁_sq, mul_one]
  · rw [inner_e2]; change (invF z) 0 = e₁ 0 * z 0 + e₁ 1 * z 1
    simp only [invF, pt2_apply_zero]; ring

/-- Every ridge function `U z = f (inner ℝ a z)` (`‖a‖ = 1`) on `ℝ²` satisfies Property (P). -/
theorem hasNoBoundedAffineCap_of_ridge {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ = 1) (f : ℝ → ℝ) :
    HasNoBoundedAffineCap (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (inner ℝ a z)) := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  obtain ⟨Φ, _, _, hΦ_inner, _⟩ := exists_linearIsometryEquiv_align ha0
  have hcomp : (fun z ↦ f (inner ℝ a z)) ∘ Φ.toAffineIsometryEquiv = fun z ↦ f (z 0) := by
    ext z; change f (inner ℝ a (Φ z)) = f (z 0); rw [hΦ_inner z, ha, one_mul]
  have hV : HasNoBoundedAffineCap (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0)) := by
    have hsuper : ∀ (g : ℝ → ℝ) (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
        ∀ z ∈ {w | A w < g (w 0)},
          ¬ IsBounded (connectedComponentIn {w | A w < g (w 0)} z) := by
      intro g A z hz hbdd
      let α : ℝ := A.linear (pt2 1 0); let β : ℝ := A.linear (pt2 0 1); let γ : ℝ := A 0
      have hA_eval : ∀ w : EuclideanSpace ℝ (Fin 2), A w = α * w 0 + β * w 1 + γ := fun w ↦ by
        have hw : w = (w 0 • pt2 1 0 + w 1 • pt2 0 1) +ᵥ (0 : EuclideanSpace ℝ (Fin 2)) := by
          ext i; fin_cases i <;> simp [pt2_apply_zero, pt2_apply_one]
        conv_lhs => rw [hw]
        rw [AffineMap.map_vadd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, vadd_eq_add]
        dsimp [α, β, γ]; ring
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
      by_cases hβ : β = 0
      · have hline_sub : (fun t : ℝ ↦ pt2 (z 0) t) '' univ ⊆ {w | A w < g (w 0)} := by
          rintro _ ⟨t, -, rfl⟩; change A (pt2 (z 0) t) < g (z 0)
          rw [hA_eval, hβ, zero_mul, add_zero]
          have hz' : α * z 0 + β * z 1 + γ < g (z 0) := by
            have := hz; change A z < g (z 0) at this; rwa [hA_eval] at this
          rw [hβ, zero_mul, add_zero] at hz'; simpa [pt2_apply_zero] using hz'
        have hmem_cc : pt2 (z 0) (max R 0 + 1) ∈ connectedComponentIn {w | A w < g (w 0)} z :=
          (isPreconnected_univ.image _ (continuous_pt2.comp
            (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
            ⟨z 1, mem_univ _, pt2_eta z⟩ hline_sub ⟨max R 0 + 1, mem_univ _, rfl⟩
        have hdist : ‖pt2 (z 0) (max R 0 + 1)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_cc
        have h1 := abs_coord_le_norm_one (pt2 (z 0) (max R 0 + 1))
        rw [pt2_apply_one, abs_of_pos (by positivity)] at h1; linarith [le_max_left R 0]
      · let sgn : ℝ := if 0 < β then -1 else 1
        have hsgn_mul : β * sgn < 0 := by
          dsimp [sgn]; split_ifs with h
          · linarith
          · linarith [lt_of_le_of_ne (le_of_not_gt h) hβ]
        have hray_sub : (fun t : ℝ ↦ pt2 (z 0) (z 1 + t * sgn)) '' Ici 0 ⊆
            {w | A w < g (w 0)} := by
          rintro _ ⟨t, ht, rfl⟩; change A (pt2 (z 0) (z 1 + t * sgn)) < g (z 0)
          rw [hA_eval]; simp only [pt2_apply_zero, pt2_apply_one]
          have hz' : α * z 0 + β * z 1 + γ < g (z 0) := by
            have := hz; change A z < g (z 0) at this; rwa [hA_eval] at this
          linarith [mul_nonpos_of_nonneg_of_nonpos ht hsgn_mul.le]
        let t_big : ℝ := max R 0 + |z 1| + 1
        have ht_big_pos : 0 < t_big := by positivity
        have hmem_cc : pt2 (z 0) (z 1 + t_big * sgn) ∈
            connectedComponentIn {w | A w < g (w 0)} z :=
          (isPreconnected_Ici.image _ (continuous_pt2.comp
            (continuous_const.prodMk (continuous_const.add
              (continuous_id.mul continuous_const)))).continuousOn).subset_connectedComponentIn
            ⟨0, le_rfl, by simpa using pt2_eta z⟩ hray_sub ⟨t_big, ht_big_pos.le, rfl⟩
        have hdist : ‖pt2 (z 0) (z 1 + t_big * sgn)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_cc
        have h1 : |z 1 + t_big * sgn| ≤ ‖pt2 (z 0) (z 1 + t_big * sgn)‖ :=
          abs_coord_le_norm_one (pt2 (z 0) (z 1 + t_big * sgn))
        have h2 : t_big - |z 1| ≤ |z 1 + t_big * sgn| := by
          have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          have htri := abs_sub_abs_le_abs_sub (t_big * sgn) (-z 1)
          rw [sub_neg_eq_add, add_comm, abs_mul, hsgn_abs, mul_one,
            abs_of_pos ht_big_pos, abs_neg] at htri
          exact htri
        linarith [le_max_left R 0]
    rw [hasNoBoundedAffineCap_iff]; intro A
    refine ⟨hsuper f A, fun z hz ↦ ?_⟩
    have h := hsuper (-f) (-A) z (by simpa [neg_lt_neg_iff] using hz)
    have heq : {w | (-A) w < (-f) (w 0)} = {w | f (w 0) < A w} := by ext w; simp [neg_lt_neg_iff]
    rwa [heq] at h
  have hback := hV.comp_affineIsometryEquiv Φ.symm.toAffineIsometryEquiv
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0)) ∘ Φ.symm.toAffineIsometryEquiv =
      fun z ↦ f (inner ℝ a z) := by
    ext z; have h1 := congrFun hcomp (Φ.symm z); simpa using h1.symm
  rwa [heq] at hback

/-- Common helper: a connected component `Ω` of `{z | verticalAffineMap p q z < W z}` lying in
`{z | |z 0| ≤ c₀ * |z 1| + d₀}` for every `c₀ > 0` satisfies the hypotheses of
`exists_vertical_level_line`, yielding a vertical level line in `Ω`. -/
private lemma exists_level_line_of_cone_bound {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW_cont : Continuous W) (hW_sub : HasSublinearGrowth W) (hW_P : HasNoBoundedAffineCap W)
    {p q : ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : verticalAffineMap p q z₀ < W z₀)
    (hcone : ∀ c : ℝ, 0 < c → ∃ R d : ℝ, 0 < R ∧ 0 ≤ d ∧
      ∀ z ∈ connectedComponentIn {z | verticalAffineMap p q z < W z} z₀,
        R ≤ ‖z‖ → |z 0| ≤ c * |z 1| + d) :
    ∃ m₀ : ℝ, ∀ t : ℝ,
      WithLp.toLp 2 ![m₀, t] ∈ connectedComponentIn {z | verticalAffineMap p q z < W z} z₀ ∧
      W (WithLp.toLp 2 ![m₀, t]) = W (WithLp.toLp 2 ![m₀, 0]) := by
  let A := verticalAffineMap p q
  let Ω := connectedComponentIn {z | A z < W z} z₀
  have hstrip : ∀ T : ℝ, 0 < T → IsBounded (Ω ∩ {z | |z 1| ≤ T}) := fun T _ ↦ by
    obtain ⟨R, d, _, _, hbd⟩ := hcone 1 one_pos
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := max R (2 * T + d))).subset fun z ⟨hzΩ, hzT⟩ ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_cases hR : ‖z‖ ≤ R
    · exact hR.trans (le_max_left _ _)
    · push Not at hR
      have hx := hbd z hzΩ hR.le; have hzT' : |z 1| ≤ T := hzT
      linarith [norm_le_abs_add_abs z, le_max_right R (2 * T + d)]
  have hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ z ∈ Ω, T ≤ |z 1| → |z 0| ≤ ε * |z 1| ∧ W z - A z ≤ ε * |z 1| := fun ε hε ↦ by
    let ε' : ℝ := min ε 1
    have hε' : 0 < ε' := lt_min hε one_pos
    have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
    have hε'_le : ε' ≤ ε := min_le_left ε 1
    let c : ℝ := min (ε' / 2) (ε' / (4 * (|p| + 1)))
    have hc : 0 < c := lt_min (half_pos hε') (div_pos hε' (by positivity))
    obtain ⟨Rc, d, hRc, _, hbd⟩ := hcone c hc
    obtain ⟨R₁, _, hR₁_bd⟩ := (hasSublinearGrowth_iff W).mp hW_sub (ε' / 4) (by positivity)
    let K : ℝ := (|p| + 1) * d + |q|
    let T : ℝ := max (max Rc R₁) (max (2 * d / ε' + 1) (4 * K / ε' + 1))
    have hT_pos : 0 < T :=
      lt_of_lt_of_le (lt_of_lt_of_le hRc (le_max_left _ _)) (le_max_left _ _)
    refine ⟨T, hT_pos, fun z hzΩ hzT ↦ ?_⟩
    have hRc_le : Rc ≤ ‖z‖ :=
      ((le_max_left Rc R₁).trans (le_max_left _ _)).trans (hzT.trans (abs_coord_le_norm_one z))
    have hR₁_le : R₁ ≤ ‖z‖ :=
      ((le_max_right Rc R₁).trans (le_max_left _ _)).trans (hzT.trans (abs_coord_le_norm_one z))
    have hx_split : |z 0| ≤ c * |z 1| + d := hbd z hzΩ hRc_le
    have hd_le : d ≤ ε' / 2 * |z 1| := by
      have h1 : 2 * d / ε' ≤ |z 1| := by
        have := ((le_max_left _ _).trans (le_max_right _ _)).trans hzT; linarith
      linarith [(div_le_iff₀ hε').mp h1]
    have hx_le : |z 0| ≤ ε' * |z 1| := by
      have hc1 : c * |z 1| ≤ ε' / 2 * |z 1| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith
    have hnorm_le : ‖z‖ ≤ 2 * |z 1| := by
      have : |z 0| ≤ |z 1| := hx_le.trans (by nlinarith [abs_nonneg (z 1)])
      linarith [norm_le_abs_add_abs z]
    have hWz : |W z| ≤ ε' / 2 * |z 1| := (hR₁_bd z hR₁_le).trans (by nlinarith [abs_nonneg (z 1)])
    have hpc : (|p| + 1) * c ≤ ε' / 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (ε' / 2) (ε' / (4 * (|p| + 1))))
        (by positivity : 0 ≤ |p| + 1)
      have heq : (|p| + 1) * (ε' / (4 * (|p| + 1))) = ε' / 4 := by
        have hp1 : (|p| + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hp1]
      linarith
    have hK_le : K ≤ ε' / 4 * |z 1| := by
      have h1 : 4 * K / ε' ≤ |z 1| := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hzT; linarith
      linarith [(div_le_iff₀ hε').mp h1]
    have hpx : |p| * |z 0| ≤ ε' / 4 * |z 1| + (|p| + 1) * d := by
      calc |p| * |z 0| ≤ (|p| + 1) * |z 0| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (|p| + 1) * (c * |z 1| + d) := mul_le_mul_of_nonneg_left hx_split (by positivity)
        _ = ((|p| + 1) * c) * |z 1| + (|p| + 1) * d := by ring
        _ ≤ ε' / 4 * |z 1| + (|p| + 1) * d := by gcongr
    have hsub : W z - A z ≤ |W z| + |p| * |z 0| + |q| := by
      rw [verticalAffineMap_apply]
      have h1 : -(p * z 0) ≤ |p| * |z 0| := by
        rw [← abs_mul]; exact neg_le_abs (p * z 0)
      linarith [le_abs_self (W z), neg_abs_le q]
    have hε_le : ε' * |z 1| ≤ ε * |z 1| := mul_le_mul_of_nonneg_right hε'_le (abs_nonneg _)
    exact ⟨hx_le.trans hε_le, by dsimp [K] at hK_le; linarith⟩
  exact hW_P.exists_vertical_level_line hW_cont (verticalAffineMap_apply p q) hz₀ hstrip hdecay

private lemma gap_bounded_level_line {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW_cont : Continuous W)
    (hW_sub : HasSublinearGrowth W) (hW_P : HasNoBoundedAffineCap W) {a b : ℝ} (hab : a < b)
    (ha : ∀ y, W (pt2 a y) = W (pt2 a 0)) (hb : ∀ y, W (pt2 b y) = W (pt2 b 0)) :
    ∃ m₀ ∈ Ioo a b, ∀ y : ℝ, W (pt2 m₀ y) = W (pt2 m₀ 0) := by
  let α : ℝ := W (pt2 a 0); let β : ℝ := W (pt2 b 0)
  let p' : ℝ := (β - α) / (b - a); let q' : ℝ := α - p' * a
  let A' := verticalAffineMap p' q'
  have hA'_a : ∀ y, A' (pt2 a y) = α := fun _ ↦ by simp [A', pt2_apply_zero, q']
  have hA'_b : ∀ y, A' (pt2 b y) = β := fun _ ↦ by
    simp only [A', verticalAffineMap_apply, pt2_apply_zero, q', p']
    field_simp [(sub_pos.mpr hab).ne']; ring
  by_cases hall : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ∈ Ioo a b → W z = A' z
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun y ↦ ?_⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    rw [hall (pt2 ((a + b) / 2) y) (by simpa [pt2_apply_zero] using hmid),
      hall (pt2 ((a + b) / 2) 0) (by simpa [pt2_apply_zero] using hmid)]
    simp [A', pt2_apply_zero]
  · push Not at hall
    obtain ⟨z₀, hz₀_ab, hz₀_ne⟩ := hall
    have hstep : ∀ (W₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p₁ q₁ : ℝ),
        Continuous W₁ → HasSublinearGrowth W₁ → HasNoBoundedAffineCap W₁ →
        (∀ y, W₁ (pt2 a y) = p₁ * a + q₁) → (∀ y, W₁ (pt2 b y) = p₁ * b + q₁) →
        verticalAffineMap p₁ q₁ z₀ < W₁ z₀ →
        ∃ m₀ ∈ Ioo a b, ∀ y : ℝ, W₁ (pt2 m₀ y) = W₁ (pt2 m₀ 0) := by
      intro W₁ p₁ q₁ hW₁c hW₁s hW₁P hW₁a hW₁b hz₀_lt
      let A₁ := verticalAffineMap p₁ q₁
      let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | a < z 0 ∧ z 0 < b}
      have hH_open : IsOpen H :=
        (isOpen_lt continuous_const continuous_coord_zero).inter
          (isOpen_lt continuous_coord_zero continuous_const)
      have hΩ₁_H : connectedComponentIn {z | A₁ z < W₁ z} z₀ ⊆ H :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union
          hH_open isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) (fun z hzΩ ↦ by
            by_cases hzH : z ∈ H
            · exact Or.inl hzH
            · refine Or.inr fun hzcl ↦ ?_
              have hcl_H : closure H ⊆ {w | a ≤ w 0 ∧ w 0 ≤ b} :=
                closure_minimal (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩)
                  ((isClosed_le continuous_const continuous_coord_zero).inter
                    (isClosed_le continuous_coord_zero continuous_const))
              have hz_ab : a ≤ z 0 ∧ z 0 ≤ b := hcl_H hzcl
              have hx_eq : z 0 = a ∨ z 0 = b := by
                by_contra hne; push Not at hne
                exact hzH ⟨lt_of_le_of_ne hz_ab.1 (Ne.symm hne.1), lt_of_le_of_ne hz_ab.2 hne.2⟩
              have hzS : A₁ z < W₁ z := connectedComponentIn_subset _ _ hzΩ
              rcases hx_eq with hxa | hxb
              · have hW := hW₁a (z 1); rw [show pt2 a (z 1) = z from hxa ▸ pt2_eta z] at hW
                simp [A₁, hxa] at hzS; linarith
              · have hW := hW₁b (z 1); rw [show pt2 b (z 1) = z from hxb ▸ pt2_eta z] at hW
                simp [A₁, hxb] at hzS; linarith)
          ⟨z₀, mem_connectedComponentIn hz₀_lt, hz₀_ab⟩
      obtain ⟨m₀, hm₀⟩ := exists_level_line_of_cone_bound hW₁c hW₁s hW₁P hz₀_lt
        fun c hc ↦ ⟨1, max |a| |b|, one_pos, by positivity, fun z hzΩ _ ↦ by
          have hzH := hΩ₁_H hzΩ
          have hx : |z 0| ≤ max |a| |b| := abs_le.mpr
            ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hzH.1],
             by linarith [le_abs_self b, le_max_right |a| |b|, hzH.2]⟩
          linarith [mul_nonneg hc.le (abs_nonneg (z 1))]⟩
      exact ⟨m₀, hΩ₁_H (hm₀ 0).1, fun y ↦ (hm₀ y).2⟩
    rcases lt_or_gt_of_ne hz₀_ne with hlt | hgt
    · obtain ⟨m₀, hm₀_ab, hm₀⟩ := hstep (-W) (-p') (-q') hW_cont.neg hW_sub.neg hW_P.neg
        (fun y ↦ by
          change -W (pt2 a y) = -p' * a + -q'
          have h := hA'_a y; simp only [A', verticalAffineMap_apply, pt2_apply_zero] at h
          rw [ha y]; linarith)
        (fun y ↦ by
          change -W (pt2 b y) = -p' * b + -q'
          have h := hA'_b y; simp only [A', verticalAffineMap_apply, pt2_apply_zero] at h
          rw [hb y]; linarith)
        (by
          change -p' * z₀ 0 + -q' < -W z₀
          simp only [A', verticalAffineMap_apply] at hlt; linarith)
      exact ⟨m₀, hm₀_ab, fun y ↦ neg_inj.mp (hm₀ y)⟩
    · exact hstep W p' q' hW_cont hW_sub hW_P
        (fun y ↦ by rw [ha y]; have := hA'_a y; simpa [A', pt2_apply_zero] using this.symm)
        (fun y ↦ by rw [hb y]; have := hA'_b y; simpa [A', pt2_apply_zero] using this.symm) hgt

private lemma gap_unbounded_level_line {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW_cont : Continuous W)
    (hW_sub : HasSublinearGrowth W) (hW_P : HasNoBoundedAffineCap W) (a : ℝ)
    (ha : ∀ y, W (pt2 a y) = W (pt2 a 0)) :
    ∃ m₀ ∈ Ioi a, ∀ y : ℝ, W (pt2 m₀ y) = W (pt2 m₀ 0) := by
  let α : ℝ := W (pt2 a 0)
  by_cases hall : ∀ z : EuclideanSpace ℝ (Fin 2), a < z 0 → W z = α
  · refine ⟨a + 1, show a < a + 1 by linarith, fun y ↦ ?_⟩
    rw [hall (pt2 (a + 1) y) (by simp [pt2_apply_zero]),
      hall (pt2 (a + 1) 0) (by simp [pt2_apply_zero])]
  · push Not at hall
    obtain ⟨z₀, hz₀_a, hz₀_ne⟩ := hall
    have hstep : ∀ (W₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (α₁ : ℝ),
        Continuous W₁ → HasSublinearGrowth W₁ → HasNoBoundedAffineCap W₁ →
        (∀ y, W₁ (pt2 a y) = α₁) → α₁ < W₁ z₀ →
        ∃ m₀ ∈ Ioi a, ∀ y : ℝ, W₁ (pt2 m₀ y) = W₁ (pt2 m₀ 0) := by
      intro W₁ α₁ hW₁c hW₁s hW₁P hW₁a hlt
      let p' : ℝ := (W₁ z₀ - α₁) / (2 * (z₀ 0 - a))
      have hp' : 0 < p' := div_pos (sub_pos.mpr hlt) (by linarith [show a < z₀ 0 from hz₀_a])
      let q' : ℝ := α₁ - p' * a
      let A₁ := verticalAffineMap p' q'
      have hz₀_lt : A₁ z₀ < W₁ z₀ := by
        simp only [A₁, verticalAffineMap_apply, q']
        have : p' * (z₀ 0 - a) = (W₁ z₀ - α₁) / 2 := by
          dsimp [p']; field_simp [(sub_pos.mpr hz₀_a).ne']
        linarith
      let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | a < z 0}
      have hΩ₁_H : connectedComponentIn {z | A₁ z < W₁ z} z₀ ⊆ H :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union
          (isOpen_lt continuous_const continuous_coord_zero) isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) (fun z hzΩ ↦ by
            by_cases hzH : z ∈ H
            · exact Or.inl hzH
            · refine Or.inr fun hzcl ↦ ?_
              have hz_ge : a ≤ z 0 :=
                (closure_minimal (fun _ hw ↦ le_of_lt hw)
                  (isClosed_le continuous_const continuous_coord_zero)) hzcl
              have hxa : z 0 = a := le_antisymm (le_of_not_gt hzH) hz_ge
              have hzS : A₁ z < W₁ z := connectedComponentIn_subset _ _ hzΩ
              have hW := hW₁a (z 1); rw [show pt2 a (z 1) = z from hxa ▸ pt2_eta z] at hW
              simp [A₁, hxa, q'] at hzS; linarith)
          ⟨z₀, mem_connectedComponentIn hz₀_lt, hz₀_a⟩
      obtain ⟨m₀, hm₀⟩ := exists_level_line_of_cone_bound hW₁c hW₁s hW₁P hz₀_lt
        fun c hc ↦ by
          obtain ⟨Rc, hRc, hwedge_c⟩ :=
            hW₁s.exists_radius_lt_gt_of_pos_xSlope hp' hc (verticalAffineMap_apply p' q')
          refine ⟨Rc, |a|, hRc, abs_nonneg a, fun z hzΩ hR ↦ ?_⟩
          have hzS : A₁ z < W₁ z := connectedComponentIn_subset _ _ hzΩ
          have hxr : z 0 < c * |z 1| := by
            by_contra hge; push Not at hge
            exact not_lt.mpr ((hwedge_c z hR).1 hge).le hzS
          have hxl : a < z 0 := hΩ₁_H hzΩ
          exact abs_le.mpr ⟨by linarith [neg_abs_le a, mul_nonneg hc.le (abs_nonneg (z 1))],
            by linarith [abs_nonneg a]⟩
      exact ⟨m₀, hΩ₁_H (hm₀ 0).1, fun y ↦ (hm₀ y).2⟩
    rcases lt_or_gt_of_ne hz₀_ne with hlt | hgt
    · obtain ⟨m₀, hm₀_a, hm₀⟩ := hstep (-W) (-α) hW_cont.neg hW_sub.neg hW_P.neg
        (fun y ↦ by change -W (pt2 a y) = -α; rw [ha y]) (neg_lt_neg hlt)
      exact ⟨m₀, hm₀_a, fun y ↦ neg_inj.mp (hm₀ y)⟩
    · exact hstep W α hW_cont hW_sub hW_P ha hgt

/-- **Adelson–Vel'skii planar ridge theorem**: if `U : ℝ² → ℝ` is continuous, has sublinear
growth, and satisfies Property (P), then there exist a unit vector `a ∈ ℝ²` (`‖a‖ = 1`) and a
continuous function `f : ℝ → ℝ` such that `U z = f (inner ℝ a z)` for all `z ∈ ℝ²`. -/
theorem HasNoBoundedAffineCap.exists_unit_ridge {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_cont : Continuous U) (hU_sub : HasSublinearGrowth U) (hU : HasNoBoundedAffineCap U) :
    ∃ a : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 ∧ ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), U z = f (inner ℝ a z) := by
  by_cases hconst : ∀ p q : EuclideanSpace ℝ (Fin 2), U p = U q
  · exact ⟨EuclideanSpace.single 0 1, by simp, fun _ ↦ U 0, continuous_const, fun z ↦ hconst z 0⟩
  · push Not at hconst
    obtain ⟨A, hAlin, hdisc⟩ := hU.exists_affine_disconnected_superlevel hU_cont hU_sub hconst
    let g : EuclideanSpace ℝ (Fin 2) := pt2 (A.linear (pt2 1 0)) (A.linear (pt2 0 1))
    have hinner_g : ∀ v : EuclideanSpace ℝ (Fin 2), A.linear v = inner ℝ g v := fun v ↦ by
      have hv : v = v 0 • pt2 1 0 + v 1 • pt2 0 1 := by
        ext i; fin_cases i <;> simp [pt2_apply_zero, pt2_apply_one]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_e2]
      simp only [g, pt2_apply_zero, pt2_apply_one]; ring
    have hg0 : g ≠ 0 := fun hg ↦ hAlin <| by
      ext v; rw [hinner_g v, hg, inner_zero_left, LinearMap.zero_apply]
    obtain ⟨Φ, e₁, he₁_norm, hΦ_inner, hΦ_symm0⟩ := exists_linearIsometryEquiv_align hg0
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := U ∘ Φ.toAffineIsometryEquiv
    have hV_cont : Continuous V := hU_cont.comp Φ.continuous
    have hV_sub : HasSublinearGrowth V := hU_sub.comp_affineIsometryEquiv Φ.toAffineIsometryEquiv
    have hV_P : HasNoBoundedAffineCap V := hU.comp_affineIsometryEquiv Φ.toAffineIsometryEquiv
    let p : ℝ := ‖g‖; let q : ℝ := A 0
    have hp : 0 < p := norm_pos_iff.mpr hg0
    let B := verticalAffineMap p q
    have hB_eq : ∀ z, B z = A (Φ z) := fun z ↦ by
      have h1 : A (Φ z) = A.linear (Φ z) + A 0 := by
        have h := A.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (Φ z)
        rw [vadd_eq_add, add_zero, vadd_eq_add] at h; exact h
      rw [h1, hinner_g, hΦ_inner z]; simp [B, p, q]
    have hB_disc : ¬ IsPreconnected {z | B z < V z} := fun hconn ↦ by
      have himg : Φ '' {z | B z < V z} = {z | A z < U z} := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; change B z < U (Φ z) at hz; rwa [hB_eq] at hz
        · intro hw; refine ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩
          change B (Φ.symm w) < U (Φ (Φ.symm w)); rw [hB_eq, Φ.apply_symm_apply]; exact hw
      exact hdisc (himg ▸ hconn.image _ Φ.continuous.continuousOn)
    have hV_has_line : ∃ m₀ : ℝ, ∀ y : ℝ, V (pt2 m₀ y) = V (pt2 m₀ 0) := by
      obtain ⟨z₀, hz₀, hthin⟩ := hV_sub.exists_thin_component_superlevel hp
        (verticalAffineMap_apply p q) hB_disc
      obtain ⟨m₀, hm₀⟩ := exists_level_line_of_cone_bound hV_cont hV_sub hV_P hz₀
        fun c hc ↦ by
          obtain ⟨Rc, hRc, hsub⟩ := hthin c hc
          refine ⟨Rc, 0, hRc, le_rfl, fun z hzΩ hR ↦ ?_⟩
          rcases hsub hzΩ with h | hball
          · have h' : |z 0| < c * |z 1| := h; linarith
          · exfalso; have : ‖z‖ < Rc := by simpa [Metric.mem_ball, dist_zero_right] using hball
            linarith
      exact ⟨m₀, fun y ↦ (hm₀ y).2⟩
    let L : Set ℝ := {t : ℝ | ∀ y : ℝ, V (pt2 t y) = V (pt2 t 0)}
    have hL_closed : IsClosed L := by
      have hL_eq : L = ⋂ y : ℝ, {t : ℝ | V (pt2 t y) = V (pt2 t 0)} := by ext t; simp [L]
      rw [hL_eq]
      exact isClosed_iInter fun y ↦ isClosed_eq
        (hV_cont.comp (continuous_pt2.comp (continuous_id.prodMk continuous_const)))
        (hV_cont.comp (continuous_pt2.comp (continuous_id.prodMk continuous_const)))
    have hL_univ : ∀ t : ℝ, t ∈ L := fun x₀ ↦ by
      by_contra hx₀
      let L_left : Set ℝ := L ∩ Iic x₀; let L_right : Set ℝ := L ∩ Ici x₀
      have hne_either : L_left.Nonempty ∨ L_right.Nonempty := by
        obtain ⟨m₀, hm₀⟩ := hV_has_line
        rcases le_total m₀ x₀ with hle | hge
        · exact Or.inl ⟨m₀, hm₀, hle⟩
        · exact Or.inr ⟨m₀, hm₀, hge⟩
      by_cases hleft : L_left.Nonempty
      · have hleft_bdd : BddAbove L_left := ⟨x₀, fun _ h ↦ h.2⟩
        let a : ℝ := sSup L_left
        have ha_mem : a ∈ L_left := (hL_closed.inter isClosed_Iic).csSup_mem hleft hleft_bdd
        have ha_lt : a < x₀ := lt_of_le_of_ne ha_mem.2 fun h ↦ hx₀ (h ▸ ha_mem.1)
        have hno_mid : ∀ t ∈ Ioo a x₀, t ∉ L := fun t ⟨hat, htx⟩ htL ↦
          not_lt.mpr (le_csSup hleft_bdd ⟨htL, htx.le⟩) hat
        by_cases hright : L_right.Nonempty
        · have hright_bdd : BddBelow L_right := ⟨x₀, fun _ h ↦ h.2⟩
          let b : ℝ := sInf L_right
          have hb_mem : b ∈ L_right := (hL_closed.inter isClosed_Ici).csInf_mem hright hright_bdd
          have hx₀_lt : x₀ < b := lt_of_le_of_ne hb_mem.2 fun h ↦ hx₀ (h.symm ▸ hb_mem.1)
          obtain ⟨m₀, hm₀_ab, hm₀L⟩ := gap_bounded_level_line hV_cont hV_sub hV_P
            (ha_lt.trans hx₀_lt) ha_mem.1 hb_mem.1
          rcases le_total m₀ x₀ with hle | hge
          · exact hno_mid m₀ ⟨hm₀_ab.1, lt_of_le_of_ne hle fun h ↦ hx₀ (h ▸ hm₀L)⟩ hm₀L
          · exact not_lt.mpr (csInf_le hright_bdd ⟨hm₀L, hge⟩) hm₀_ab.2
        · rw [Set.not_nonempty_iff_eq_empty] at hright
          obtain ⟨m₀, hm₀_a, hm₀L⟩ := gap_unbounded_level_line hV_cont hV_sub hV_P a ha_mem.1
          rcases le_total m₀ x₀ with hle | hge
          · exact hno_mid m₀ ⟨hm₀_a, lt_of_le_of_ne hle fun h ↦ hx₀ (h ▸ hm₀L)⟩ hm₀L
          · have : m₀ ∈ L_right := ⟨hm₀L, hge⟩; rw [hright] at this; exact this
      · have hright : L_right.Nonempty := hne_either.resolve_left hleft
        have hright_bdd : BddBelow L_right := ⟨x₀, fun _ h ↦ h.2⟩
        let b : ℝ := sInf L_right
        have hb_mem : b ∈ L_right := (hL_closed.inter isClosed_Ici).csInf_mem hright hright_bdd
        let negIso : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
        let W : EuclideanSpace ℝ (Fin 2) → ℝ := V ∘ negIso
        have hW_b : ∀ y, W (pt2 (-b) y) = W (pt2 (-b) 0) := fun y ↦ by
          have h1 : negIso (pt2 (-b) y) = pt2 b (-y) := by
            ext i; fin_cases i <;> simp [negIso, pt2_apply_zero, pt2_apply_one]
          have h2 : negIso (pt2 (-b) 0) = pt2 b 0 := by
            ext i; fin_cases i <;> simp [negIso, pt2_apply_zero, pt2_apply_one]
          change V (negIso (pt2 (-b) y)) = V (negIso (pt2 (-b) 0))
          rw [h1, h2]; exact hb_mem.1 (-y)
        obtain ⟨m₀, hm₀_gt, hm₀W⟩ := gap_unbounded_level_line (hV_cont.comp negIso.continuous)
          (hV_sub.comp_affineIsometryEquiv negIso) (hV_P.comp_affineIsometryEquiv negIso) (-b) hW_b
        have hneg_m₀_L : -m₀ ∈ L := fun y ↦ by
          have h1 : negIso (pt2 m₀ (-y)) = pt2 (-m₀) y := by
            ext i; fin_cases i <;> simp [negIso, pt2_apply_zero, pt2_apply_one]
          have h2 : negIso (pt2 m₀ 0) = pt2 (-m₀) 0 := by
            ext i; fin_cases i <;> simp [negIso, pt2_apply_zero, pt2_apply_one]
          have hW := hm₀W (-y)
          change V (negIso (pt2 m₀ (-y))) = V (negIso (pt2 m₀ 0)) at hW
          rwa [h1, h2] at hW
        rcases le_total (-m₀) x₀ with hle | hge
        · exact hleft ⟨-m₀, hneg_m₀_L, hle⟩
        · exact not_lt.mpr (csInf_le hright_bdd ⟨hneg_m₀_L, hge⟩)
            (by linarith [show -b < m₀ from hm₀_gt])
    let f : ℝ → ℝ := fun t ↦ V (pt2 t 0)
    refine ⟨e₁, he₁_norm, f,
      hV_cont.comp (continuous_pt2.comp (continuous_id.prodMk continuous_const)), fun z ↦ ?_⟩
    have h1 : U z = V (Φ.symm z) := by change U z = U (Φ (Φ.symm z)); rw [Φ.apply_symm_apply]
    rw [h1, ← pt2_eta (Φ.symm z), hL_univ ((Φ.symm z) 0) ((Φ.symm z) 1), hΦ_symm0 z]

/-- **Full Adelson–Vel'skii planar ridge characterization**: a continuous function `U : ℝ² → ℝ`
with sublinear growth satisfies Property (P) if and only if there exist a unit vector `a ∈ ℝ²`
(`‖a‖ = 1`) and a continuous function `f : ℝ → ℝ` such that `U z = f (inner ℝ a z)` for all `z`. -/
theorem adelson_velskii_iff {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_cont : Continuous U) (hU_sub : HasSublinearGrowth U) :
    HasNoBoundedAffineCap U ↔
      ∃ a : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 ∧ ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ z : EuclideanSpace ℝ (Fin 2), U z = f (inner ℝ a z) :=
  ⟨fun hP ↦ hP.exists_unit_ridge hU_cont hU_sub,
   fun ⟨a, ha, f, _, hUf⟩ ↦ by
     have heq : U = fun z ↦ f (inner ℝ a z) := funext hUf
     rw [heq]; exact hasNoBoundedAffineCap_of_ridge ha f⟩

/- Non-constant continuous witness for Property (P): `z ↦ z 0 / (1 + |z 0|)` is a non-constant
ridge function, hence satisfies `HasNoBoundedAffineCap`. -/
example :
    HasNoBoundedAffineCap (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / (1 + |z 0|)) := by
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := by simp [a]
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / (1 + |z 0|)) =
      fun z ↦ (fun t : ℝ ↦ t / (1 + |t|)) (inner ℝ a z) := by
    ext z; simp [a, PiLp.inner_apply]
  rw [heq]; exact hasNoBoundedAffineCap_of_ridge ha (fun t : ℝ ↦ t / (1 + |t|))

/- The non-constant ridge witness `z ↦ z 0 / (1 + |z 0|)` is bounded and hence has sublinear
growth. -/
example :
    HasSublinearGrowth (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / (1 + |z 0|)) := by
  refine HasSublinearGrowth.of_isBounded_range (isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, ?_⟩)
  rintro _ ⟨z, rfl⟩
  have hpos : 0 < 1 + |z 0| := by positivity
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (by linarith)

end PaperLib.EuclideanGeometry

end
