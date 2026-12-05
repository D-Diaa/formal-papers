module

public import PaperLib.Geometry.SpaceForm.LambdaBall
public import PaperLib.Geometry.SpaceForm.RadialArea.Conformal
public import PaperLib.Geometry.SpaceForm.RadialCalculus

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hyperbolic Radial Volume, Surface Area, and Radial Angle Comparison

Exact radial volume formulas, exact radial surface area formulas, and uniform radial angle
comparison (`Eq:ModelAVComparison`, `Eq:ModelRAC`) for geodesically convex bodies in constant
negative-curvature hyperbolic space `SpaceForm.HyperbolicSpace n c` ($c < 0$, $n \ge 2$),
uniformly across all three hyperbolic $\lambda$-ball regimes (geodesic balls, horoballs, and
equidistant regions).

## Main declarations

* **Beltrami–Klein chart**: `SpaceForm.hyperbolicKleinMap` (`_def`, `_origin`,
  `_hyperbolicOriginExp`), `SpaceForm.norm_hyperbolicKleinMap_lt_one`,
  `SpaceForm.injective_hyperbolicKleinMap`, `SpaceForm.dist_origin_hyperbolicOriginExp`,
  `SpaceForm.isCompact_convex_zero_mem_interior_hyperbolicKleinMap`.
* **Hyperbolic radial function & radial angle cosine**: `SpaceForm.hyperbolicRadialFun` (`_def`,
  `_pos`), `SpaceForm.tanh_sqrt_neg_mul_hyperbolicRadialFun`,
  `SpaceForm.continuous_hyperbolicRadialFun`,
  `SpaceForm.hyperbolicOriginExp_mem_iff_le_hyperbolicRadialFun`,
  `SpaceForm.range_hyperbolicOriginExp_radialFun`, `SpaceForm.hyperbolicRadialCosAngle` (`_def`,
  `_of_differentiableAt`, `_pos_and_le_one`).
* **Exact radial volume, surface area & comparison**:
  `SpaceForm.euclideanHausdorffMeasure_hyperbolic_eq_lintegral_radial` (`_integral_radial`),
  `SpaceForm.euclideanHausdorffMeasure_frontier_hyperbolic_eq_lintegral_radial`
  (`_integral_radial`), `SpaceForm.hyperbolicRadialCosAngle_ge_cosPhi`,
  `SpaceForm.hyperbolicRadialCosAngle_closedBall_fin_two`,
  `SpaceForm.euclideanHausdorffMeasure_frontier_hyperbolic_closedBall_fin_two`.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SpaceForm

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

private lemma ne_zero_of_mem_unit_sphere (u : S₁) : (u : E) ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    (by have := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith)

private lemma monotone_tanh : Monotone Real.tanh :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
    fun x ↦ by rw [(hasDerivAt_tanh x).deriv]; positivity

private lemma toSphere_univ_lt_top : (volume : Measure E).toSphere univ < ⊤ := by
  rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top

private lemma norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (u : S₁) : ‖r • (u : E)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere u, mul_one]

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith

private lemma continuous_curvatureSine_neg {c : ℝ} (hc : c < 0) :
    Continuous (curvatureSine c) := by
  rw [show curvatureSine c = fun t ↦ Real.sinh (Real.sqrt (-c) * t) / Real.sqrt (-c) from
    funext (curvatureSine_of_neg hc)]; fun_prop

/-! ### Section 1: Beltrami–Klein Map and Hyperbolic Radial Function -/

/-- Beltrami–Klein projective chart `p ↦ (p₀)⁻¹ • p_vec` sending `HyperbolicSpace n c`
homeomorphically onto the open unit ball `Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin n)`. -/
def hyperbolicKleinMap {c : ℝ} (p : HyperbolicSpace n c) : E :=
  (hyperboloidToKlein p.val).toBall.1

/-- Definitional unfolding of `SpaceForm.hyperbolicKleinMap`. -/
theorem hyperbolicKleinMap_def {c : ℝ} (p : HyperbolicSpace n c) :
    hyperbolicKleinMap p = ((p.toHyperboloid : M).1)⁻¹ • (p.toHyperboloid : M).2 := by
  simp [hyperbolicKleinMap, val_hyperboloidToKlein, HyperbolicSpace.toHyperboloid_def]

@[simp, grind =] theorem hyperbolicKleinMap_origin {c : ℝ} :
    hyperbolicKleinMap (HyperbolicSpace.origin : HyperbolicSpace n c) = 0 := by
  simp [hyperbolicKleinMap_def]

/-- Every image point of `hyperbolicKleinMap` lies in the open unit ball `Metric.ball 0 1`. -/
theorem norm_hyperbolicKleinMap_lt_one {c : ℝ} (p : HyperbolicSpace n c) :
    ‖hyperbolicKleinMap p‖ < 1 :=
  (hyperboloidToKlein p.val).norm_lt_one

/-- `hyperbolicKleinMap` is injective on `HyperbolicSpace n c`. -/
theorem injective_hyperbolicKleinMap {c : ℝ} :
    Injective (hyperbolicKleinMap (n := n) (c := c)) := fun _ _ h ↦
  HyperbolicSpace.ext (hyperboloidToKlein.injective (KleinBall.ext h))

private def hyperbolicKleinInv (c : ℝ) (y : E) : HyperbolicSpace n c :=
  if hy : ‖y‖ < 1 then
    ⟨hyperboloidToKlein.symm
      (KleinBall.ofBall ⟨y, mem_ball_zero_iff.mpr hy⟩)⟩
  else HyperbolicSpace.origin

private lemma coe_toHyperboloid_hyperbolicKleinInv {c : ℝ} {y : E} (hy : ‖y‖ < 1) :
    ((hyperbolicKleinInv c y).toHyperboloid : M) =
      ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y) := by
  simp only [hyperbolicKleinInv, hy, ↓reduceDIte, HyperbolicSpace.toHyperboloid_def,
    val_hyperboloidToKlein_symm, KleinBall.toBall_ofBall]

private lemma hyperbolicKleinMap_inv {c : ℝ} {y : E} (hy : ‖y‖ < 1) :
    hyperbolicKleinMap (hyperbolicKleinInv c y) = y := by
  simp [hyperbolicKleinMap, hyperbolicKleinInv, hy]

private lemma hyperbolicKleinInv_kleinMap {c : ℝ} (p : HyperbolicSpace n c) :
    hyperbolicKleinInv c (hyperbolicKleinMap p) = p := by
  have hlt := norm_hyperbolicKleinMap_lt_one p
  simp only [hyperbolicKleinInv, hlt, ↓reduceDIte]; apply HyperbolicSpace.ext
  have h1 : KleinBall.ofBall ⟨hyperbolicKleinMap p, mem_ball_zero_iff.mpr hlt⟩ =
      hyperboloidToKlein p.val := KleinBall.ext rfl
  rw [h1, hyperboloidToKlein.symm_apply_apply]

private lemma continuous_hyperbolicKleinMap (c : ℝ) :
    Continuous (hyperbolicKleinMap (n := n) (c := c)) := by
  rw [show (hyperbolicKleinMap (n := n) (c := c)) = fun p ↦
      ((p.toHyperboloid : M).1)⁻¹ • (p.toHyperboloid : M).2 from funext hyperbolicKleinMap_def]
  have hc := HyperbolicSpace.continuous_coe_toHyperboloid n c
  exact ((continuous_fst.comp hc).inv₀ fun p ↦ by
    change (p.toHyperboloid : M).1 ≠ 0
    rw [HyperbolicSpace.toHyperboloid_def]; exact p.val.time_pos.ne').smul (continuous_snd.comp hc)

private lemma continuousOn_hyperbolicKleinInv (c : ℝ) :
    ContinuousOn (hyperbolicKleinInv (n := n) c) (Metric.ball (0 : E) 1) := by
  have h1 : ContinuousOn (fun y : E ↦
      (HyperbolicSpace.homeomorphEuclidean n c).symm ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y))
      (Metric.ball (0 : E) 1) :=
    (HyperbolicSpace.homeomorphEuclidean n c).symm.continuous.continuousOn.comp
      ((((Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_norm : Continuous fun y : E ↦ ‖y‖).pow 2))).continuousOn).inv₀
        fun y hy ↦ (Real.sqrt_pos.mpr (by
          have := mem_ball_zero_iff.mp hy
          change 0 < 1 - ‖y‖ ^ 2; nlinarith [norm_nonneg y])).ne').smul
        (continuousOn_id (s := Metric.ball (0 : E) 1))) (mapsTo_univ _ _)
  refine h1.congr fun y hy ↦ ?_
  have hlt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    coe_toHyperboloid_hyperbolicKleinInv hlt, HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
  refine Prod.ext ?_ rfl
  have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt h1y.le, show 1 + (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ by
      field_simp [h1y.ne']; ring, Real.sqrt_inv]

/-- On geodesic rays from `HyperbolicSpace.origin`, `hyperbolicKleinMap` maps
`hyperbolicOriginExp c t u` to `tanh(√(-c) * t) • u`. -/
@[simp, grind =] theorem hyperbolicKleinMap_hyperbolicOriginExp {c t : ℝ} (u : S₁) :
    hyperbolicKleinMap (hyperbolicOriginExp c t u) =
      Real.tanh (Real.sqrt (-c) * t) • (u : E) := by
  rw [hyperbolicKleinMap_def, coe_toHyperboloid_hyperbolicOriginExp, smul_smul,
    Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]

/-- Distance from `HyperbolicSpace.origin` along `hyperbolicOriginExp c t u` equals `t`
for `c < 0` and `0 ≤ t`. -/
theorem dist_origin_hyperbolicOriginExp {c t : ℝ} (hc : c < 0) (ht : 0 ≤ t) (u : S₁) :
    dist (HyperbolicSpace.origin : HyperbolicSpace n c) (hyperbolicOriginExp c t u) = t := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc
    (HyperbolicSpace.origin : HyperbolicSpace n c) (hyperbolicOriginExp c t u)
  rw [HyperbolicSpace.coe_toHyperboloid_origin, coe_toHyperboloid_hyperbolicOriginExp,
    TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, neg_neg, one_mul] at hcosh
  have h1 := Real.cosh_le_cosh.mp hcosh.le; have h2 := Real.cosh_le_cosh.mp hcosh.ge
  rw [abs_of_nonneg (mul_nonneg hk.le dist_nonneg), abs_of_nonneg (mul_nonneg hk.le ht)] at h1 h2
  exact mul_left_cancel₀ hk.ne' (le_antisymm h1 h2)

/-- **Beltrami–Klein convexity transfer**: if `K ⊆ HyperbolicSpace n c` is a hyperbolic convex
body with `origin ∈ interior K`, then `hyperbolicKleinMap '' K` is a compact Euclidean convex body
in `Metric.ball 0 1` with `0 ∈ interior (hyperbolicKleinMap '' K)` and bounded away from the
unit sphere (`∃ R < 1, hyperbolicKleinMap '' K ⊆ Metric.closedBall 0 R`). -/
theorem isCompact_convex_zero_mem_interior_hyperbolicKleinMap {c : ℝ}
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    IsCompact (hyperbolicKleinMap '' K) ∧
      Convex ℝ (hyperbolicKleinMap '' K) ∧
      (0 : E) ∈ interior (hyperbolicKleinMap '' K) ∧
      ∃ R : ℝ, R < 1 ∧ hyperbolicKleinMap '' K ⊆ Metric.closedBall 0 R := by
  obtain ⟨hK_cpt, hK_conv, _⟩ := isHyperbolicConvexBody_iff.mp hK
  have hKc := hK_cpt.image (continuous_hyperbolicKleinMap c)
  have hconv := isHyperbolicConvex_iff_convex_klein.mp hK_conv
  have h0c : (0 : E) ∈ interior (hyperbolicKleinMap '' K) := by
    have hopen : IsOpen (Metric.ball (0 : E) 1 ∩ hyperbolicKleinInv c ⁻¹' interior K) :=
      (continuousOn_hyperbolicKleinInv c).isOpen_inter_preimage isOpen_ball isOpen_interior
    have hsub : Metric.ball (0 : E) 1 ∩ hyperbolicKleinInv c ⁻¹' interior K ⊆
        hyperbolicKleinMap '' K := fun y hy ↦
      ⟨hyperbolicKleinInv c y, interior_subset hy.2,
        hyperbolicKleinMap_inv (mem_ball_zero_iff.mp hy.1)⟩
    refine interior_maximal hsub hopen ⟨mem_ball_self zero_lt_one, ?_⟩
    have hinv0 := hyperbolicKleinInv_kleinMap (HyperbolicSpace.origin : HyperbolicSpace n c)
    rw [hyperbolicKleinMap_origin] at hinv0; rwa [mem_preimage, hinv0]
  obtain ⟨_, ⟨p₀, _, rfl⟩, hmax⟩ := hKc.exists_isMaxOn ⟨0, interior_subset h0c⟩
    continuous_norm.continuousOn
  exact ⟨hKc, hconv, h0c, ‖hyperbolicKleinMap p₀‖, norm_hyperbolicKleinMap_lt_one p₀,
    fun y hy ↦ mem_closedBall_zero_iff.mpr (hmax hy)⟩

private lemma radialFun_klein_le {c R : ℝ} {K : Set (HyperbolicSpace n c)}
    (hKc : IsCompact (hyperbolicKleinMap '' K))
    (h0c : (0 : E) ∈ interior (hyperbolicKleinMap '' K))
    (hKR : hyperbolicKleinMap '' K ⊆ Metric.closedBall 0 R) (u : S₁) :
    Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ≤ R := by
  have hmem := hKR (Convex.radialFun_smul_mem hKc (interior_subset h0c)
    (ne_zero_of_mem_unit_sphere u))
  rwa [mem_closedBall_zero_iff, norm_smul_sphere (Convex.radialFun_nonneg _ _)] at hmem

/-- The hyperbolic radial function `ρ_K(u) := artanh(ρ_{K̃}(u)) / √(-c)` of `K` from `origin`,
where `K̃ = hyperbolicKleinMap '' K`. -/
def hyperbolicRadialFun (c : ℝ) (K : Set (HyperbolicSpace n c)) (u : S₁) : ℝ :=
  Real.artanh (Convex.radialFun (hyperbolicKleinMap '' K) (u : E)) / Real.sqrt (-c)

/-- Definitional unfolding of `SpaceForm.hyperbolicRadialFun`. -/
theorem hyperbolicRadialFun_def (c : ℝ) (K : Set (HyperbolicSpace n c)) (u : S₁) :
    hyperbolicRadialFun c K u =
      Real.artanh (Convex.radialFun (hyperbolicKleinMap '' K) (u : E)) / Real.sqrt (-c) := by rfl

/-- For `c < 0`, `0 < hyperbolicRadialFun c K u` and `Convex.radialFun (hyperbolicKleinMap '' K) u`
lies in `(0, 1)` whenever `K` is a hyperbolic convex body with `origin ∈ interior K`. -/
theorem hyperbolicRadialFun_pos {c : ℝ} (hc : c < 0) {K : Set (HyperbolicSpace n c)}
    (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) (u : S₁) :
    0 < hyperbolicRadialFun c K u ∧ Convex.radialFun (hyperbolicKleinMap '' K) (u : E) < 1 := by
  obtain ⟨hKc, _, h0c, R, hR1, hKR⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  have hρ_pos := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  have hρ_lt1 := (radialFun_klein_le hKc h0c hKR u).trans_lt hR1
  rw [hyperbolicRadialFun_def]
  exact ⟨div_pos (Real.artanh_pos ⟨hρ_pos, hρ_lt1⟩) (Real.sqrt_pos.mpr (neg_pos.mpr hc)), hρ_lt1⟩

/-- Exact tangent relation `tanh(√(-c) * hyperbolicRadialFun c K u) = radialFun K' u`. -/
theorem tanh_sqrt_neg_mul_hyperbolicRadialFun {c : ℝ} (hc : c < 0)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) (u : S₁) :
    Real.tanh (Real.sqrt (-c) * hyperbolicRadialFun c K u) =
      Convex.radialFun (hyperbolicKleinMap '' K) (u : E) := by
  obtain ⟨hKc, _, h0c, _⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  have hρ_pos := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  rw [hyperbolicRadialFun_def, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne',
    Real.tanh_artanh ⟨by linarith, (hyperbolicRadialFun_pos hc hK h0 u).2⟩]

/-- Continuity of `hyperbolicRadialFun c K` on the unit sphere `S^{n-1}`. -/
theorem continuous_hyperbolicRadialFun {c : ℝ}
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    Continuous (hyperbolicRadialFun c K) := by
  obtain ⟨hKc, hconv, h0c, R, hR1, hKR⟩ :=
    isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  have hrad := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun
  refine Continuous.div_const (continuous_iff_continuousAt.mpr fun u ↦ ?_) _
  have hρ_pos := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  exact (Real.continuousOn_artanh.continuousAt
    (Ioo_mem_nhds (by linarith) ((radialFun_klein_le hKc h0c hKR u).trans_lt hR1))).comp
    (f := fun v : S₁ ↦ Convex.radialFun (hyperbolicKleinMap '' K) (v : E)) hrad.continuousAt

/-- Ray membership characterization on `HyperbolicSpace n c`: for `c < 0` and `0 ≤ t`,
`hyperbolicOriginExp c t u ∈ K ↔ t ≤ hyperbolicRadialFun c K u`. -/
theorem hyperbolicOriginExp_mem_iff_le_hyperbolicRadialFun {c : ℝ} (hc : c < 0)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K)
    (u : S₁) {t : ℝ} (ht0 : 0 ≤ t) :
    hyperbolicOriginExp c t u ∈ K ↔ t ≤ hyperbolicRadialFun c K u := by
  obtain ⟨hKc, hconv, h0c, _⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have htanh_nn := tanh_nonneg_of_nonneg (mul_nonneg hk.le ht0)
  have hmem_iff : hyperbolicOriginExp c t u ∈ K ↔
      Real.tanh (Real.sqrt (-c) * t) • (u : E) ∈ hyperbolicKleinMap '' K :=
    ⟨fun hx ↦ ⟨_, hx, hyperbolicKleinMap_hyperbolicOriginExp u⟩, fun ⟨_, hpK, hpeq⟩ ↦ by
      have heq := (hyperbolicKleinMap_hyperbolicOriginExp u).trans hpeq.symm
      rwa [injective_hyperbolicKleinMap heq]⟩
  rw [hmem_iff]
  have hstar := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).starConvex
  have hrad_iff : Real.tanh (Real.sqrt (-c) * t) • (u : E) ∈ hyperbolicKleinMap '' K ↔
      Real.tanh (Real.sqrt (-c) * t) ≤ Convex.radialFun (hyperbolicKleinMap '' K) (u : E) := by
    rcases eq_or_lt_of_le htanh_nn with h0t | hpt
    · rw [← h0t, zero_smul]
      exact ⟨fun _ ↦ Convex.radialFun_nonneg _ _, fun _ ↦ interior_subset h0c⟩
    · have hiff := Convex.mem_iff_norm_le_radialFun hKc hstar
        (smul_ne_zero hpt.ne' (ne_zero_of_mem_unit_sphere u))
      rwa [norm_smul_sphere hpt.le, inv_smul_smul₀ hpt.ne'] at hiff
  have hρ_pos := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  rw [hrad_iff, hyperbolicRadialFun_def, le_div_iff₀' hk]
  have hmono := Real.strictMonoOn_artanh.le_iff_le
    (abs_lt.mp (Real.abs_tanh_lt_one (Real.sqrt (-c) * t)))
    ⟨by linarith, (hyperbolicRadialFun_pos hc hK h0 u).2⟩
  rw [Real.artanh_tanh] at hmono; exact hmono.symm

/-- The boundary map `u ↦ hyperbolicOriginExp c (hyperbolicRadialFun c K u) u` has range equal to
`frontier K`. -/
theorem range_hyperbolicOriginExp_radialFun {c : ℝ} (hc : c < 0)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    range (fun u : S₁ ↦ hyperbolicOriginExp c (hyperbolicRadialFun c K u) u) = frontier K := by
  obtain ⟨hK_cpt, _, _⟩ := isHyperbolicConvexBody_iff.mp hK
  obtain ⟨hKc, hconv, h0c, _⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  set K' := hyperbolicKleinMap '' K
  have hfr_eq : hyperbolicKleinInv c '' frontier K' = frontier K := by
    have hK_eq : hyperbolicKleinInv c '' K' = K := by
      ext p
      refine ⟨?_, fun hpK ↦ ⟨_, mem_image_of_mem _ hpK, hyperbolicKleinInv_kleinMap p⟩⟩
      rintro ⟨_, ⟨q, hqK, rfl⟩, rfl⟩; rwa [hyperbolicKleinInv_kleinMap]
    ext p; rw [hK_cpt.isClosed.frontier_eq]; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hKc.isClosed.frontier_eq] at hy
      have hy_ball : y ∈ Metric.ball (0 : E) 1 := by
        rcases hy.1 with ⟨q, _, rfl⟩
        exact mem_ball_zero_iff.mpr (norm_hyperbolicKleinMap_lt_one q)
      refine ⟨hK_eq ▸ mem_image_of_mem _ hy.1, fun hint ↦ hy.2 ?_⟩
      have hopen : IsOpen (Metric.ball (0 : E) 1 ∩ hyperbolicKleinInv c ⁻¹' interior K) :=
        (continuousOn_hyperbolicKleinInv c).isOpen_inter_preimage isOpen_ball isOpen_interior
      have hsub : Metric.ball (0 : E) 1 ∩ hyperbolicKleinInv c ⁻¹' interior K ⊆ K' :=
        fun z hz ↦ ⟨hyperbolicKleinInv c z, interior_subset hz.2,
          hyperbolicKleinMap_inv (mem_ball_zero_iff.mp hz.1)⟩
      exact interior_maximal hsub hopen ⟨hy_ball, hint⟩
    · rintro ⟨hpK, hpni⟩
      refine ⟨hyperbolicKleinMap p, ?_, hyperbolicKleinInv_kleinMap p⟩
      rw [hKc.isClosed.frontier_eq]
      refine ⟨mem_image_of_mem _ hpK, fun hint ↦ hpni ?_⟩
      refine interior_maximal (fun q hq ↦ ?_)
        (isOpen_interior.preimage (continuous_hyperbolicKleinMap c)) hint
      rcases interior_subset hq with ⟨r, hrK, hreq⟩
      rwa [← injective_hyperbolicKleinMap hreq]
  rw [← hfr_eq, ← Convex.range_radialBoundaryMap hKc hconv h0c]
  have hstep : ∀ u : S₁, hyperbolicKleinInv c (Convex.radialBoundaryMap K' u) =
      hyperbolicOriginExp c (hyperbolicRadialFun c K u) u := fun u ↦ by
    rw [Convex.radialBoundaryMap_def, ← tanh_sqrt_neg_mul_hyperbolicRadialFun hc hK h0 u,
      ← hyperbolicKleinMap_hyperbolicOriginExp u, hyperbolicKleinInv_kleinMap]
  ext p; exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, mem_range_self u, (hstep u).trans hu⟩,
    fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, (hstep u).symm.trans hu⟩⟩

/-- Intrinsic hyperbolic radial angle cosine `cos φ_K(u)` at `u ∈ S^{n-1}`: at differentiability
points of `Convex.radialExt (hyperbolicKleinMap '' K)`,
`cos φ_K(u) = t √(1 - t²) / √(t² (1 - t²) + ‖D(radialExt K')(u)‖²)` where
`t = tanh(√(-c) ρ_K(u))`, and `1` elsewhere. -/
def hyperbolicRadialCosAngle (c : ℝ) (K : Set (HyperbolicSpace n c)) (u : S₁) : ℝ := by
  classical
  let K' := hyperbolicKleinMap '' K
  let t := Convex.radialFun K' (u : E)
  exact if DifferentiableAt ℝ (Convex.radialExt K') (u : E) then
    t * Real.sqrt (1 - t ^ 2) /
      Real.sqrt (t ^ 2 * (1 - t ^ 2) + ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2)
  else 1

/-- Definitional unfolding of `SpaceForm.hyperbolicRadialCosAngle`. -/
theorem hyperbolicRadialCosAngle_def (c : ℝ) (K : Set (HyperbolicSpace n c)) (u : S₁) :
    hyperbolicRadialCosAngle c K u =
      @ite _ (DifferentiableAt ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E))
        (Classical.propDecidable _)
        (Convex.radialFun (hyperbolicKleinMap '' K) (u : E) *
          Real.sqrt (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2) /
          Real.sqrt (Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2 *
            (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2) +
            ‖fderiv ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E)‖ ^ 2))
        1 := by rfl

/-- Explicit gradient formula for `hyperbolicRadialCosAngle` at differentiability points. -/
theorem hyperbolicRadialCosAngle_of_differentiableAt {c : ℝ} {K : Set (HyperbolicSpace n c)}
    {u : S₁} (hd : DifferentiableAt ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E)) :
    hyperbolicRadialCosAngle c K u =
      Convex.radialFun (hyperbolicKleinMap '' K) (u : E) *
        Real.sqrt (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2) /
        Real.sqrt (Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2 *
          (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2) +
          ‖fderiv ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E)‖ ^ 2) := by
  rw [hyperbolicRadialCosAngle_def]; simp only [hd, ↓reduceIte]

/-- Positivity and upper bound `0 < hyperbolicRadialCosAngle c K u ≤ 1`. -/
theorem hyperbolicRadialCosAngle_pos_and_le_one {c : ℝ} (hc : c < 0)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) (u : S₁) :
    0 < hyperbolicRadialCosAngle c K u ∧ hyperbolicRadialCosAngle c K u ≤ 1 := by
  obtain ⟨hKc, _, h0c, _⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  rw [hyperbolicRadialCosAngle_def]; split_ifs with hd
  · set t := Convex.radialFun (hyperbolicKleinMap '' K) (u : E)
    have ht := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [(hyperbolicRadialFun_pos hc hK h0 u).2]
    have hden : 0 < Real.sqrt (t ^ 2 * (1 - t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E)‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    refine ⟨div_pos (mul_pos ht (Real.sqrt_pos.mpr h1t)) hden, (div_le_one hden).mpr ?_⟩
    rw [show t * Real.sqrt (1 - t ^ 2) = Real.sqrt (t ^ 2 * (1 - t ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · exact ⟨zero_lt_one, le_rfl⟩

/-! ### Section 2: Poincaré Conformal Chart and Exact Hyperbolic Volume & Area Formulas -/

private def toPoincare {c : ℝ} (p : HyperbolicSpace n c) : E :=
  (hyperboloidToPoincare p.val).1

private lemma toPoincare_eq {c : ℝ} (p : HyperbolicSpace n c) :
    toPoincare p = (1 + (p.toHyperboloid : M).1)⁻¹ • (p.toHyperboloid : M).2 := by
  simp [toPoincare, val_hyperboloidToPoincare, HyperbolicSpace.toHyperboloid_def]

private lemma norm_toPoincare_lt_one {c : ℝ} (p : HyperbolicSpace n c) : ‖toPoincare p‖ < 1 :=
  (hyperboloidToPoincare p.val).norm_lt_one

private def poincareInv (c : ℝ) (w : E) : HyperbolicSpace n c :=
  if hw : ‖w‖ < 1 then
    ⟨hyperboloidToPoincare.symm
      (Metric.PoincareBall.ofBall ⟨w, mem_ball_zero_iff.mpr hw⟩)⟩
  else HyperbolicSpace.origin

private lemma toPoincare_poincareInv {c : ℝ} {w : E} (hw : ‖w‖ < 1) :
    toPoincare (poincareInv c w) = w := by simp [toPoincare, poincareInv, hw]

private lemma poincareInv_toPoincare {c : ℝ} (p : HyperbolicSpace n c) :
    poincareInv c (toPoincare p) = p := by
  have hw := norm_toPoincare_lt_one p
  simp only [poincareInv, hw, ↓reduceDIte]; apply HyperbolicSpace.ext
  have h1 : Metric.PoincareBall.ofBall ⟨toPoincare p, mem_ball_zero_iff.mpr hw⟩ =
      hyperboloidToPoincare p.val :=
    Metric.PoincareBall.toBall.injective (Subtype.ext rfl)
  rw [h1, hyperboloidToPoincare.symm_apply_apply]

private lemma continuous_toPoincare (c : ℝ) : Continuous (toPoincare (n := n) (c := c)) := by
  rw [show (toPoincare (n := n) (c := c)) = fun p ↦
      (1 + (p.toHyperboloid : M).1)⁻¹ • (p.toHyperboloid : M).2 from funext toPoincare_eq]
  have hc := HyperbolicSpace.continuous_coe_toHyperboloid n c
  exact ((continuous_const.add (continuous_fst.comp hc)).inv₀ fun p ↦ by
    change 1 + (p.toHyperboloid : M).1 ≠ 0
    rw [HyperbolicSpace.toHyperboloid_def]; linarith [p.val.time_pos]).smul
    (continuous_snd.comp hc)

private lemma dist_poincareInv {c : ℝ} (hc : c < 0)
    {w₁ w₂ : E} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    dist (poincareInv c w₁) (poincareInv c w₂) =
      2 * Real.arsinh (dist w₁ w₂ / Real.sqrt ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2))) /
        Real.sqrt (-c) := by
  rw [HyperbolicSpace.dist_eq_of_neg hc]; simp only [poincareInv, h₁, h₂, ↓reduceDIte]
  set u₁ := Metric.PoincareBall.ofBall ⟨w₁, mem_ball_zero_iff.mpr h₁⟩
  set u₂ := Metric.PoincareBall.ofBall ⟨w₂, mem_ball_zero_iff.mpr h₂⟩
  have hd : dist (hyperboloidToPoincare.symm u₁)
      (hyperboloidToPoincare.symm u₂) = 2 * dist u₁ u₂ := by
    simpa only [Equiv.apply_symm_apply] using dist_hyperboloidToPoincare
      (hyperboloidToPoincare.symm u₁) (hyperboloidToPoincare.symm u₂)
  rw [hd, Metric.PoincareBall.dist_eq]; rfl

private lemma continuousOn_poincareInv (c : ℝ) {S : Set E} (hS_ball : S ⊆ Metric.ball 0 1) :
    ContinuousOn (poincareInv (n := n) c) S := by
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have h1 : ContinuousOn (fun w : E ↦
      (HyperbolicSpace.homeomorphEuclidean n c).symm ((2 / (1 - ‖w‖ ^ 2)) • w)) S :=
    (HyperbolicSpace.homeomorphEuclidean n c).symm.continuous.continuousOn.comp
      ((continuousOn_const.div (continuous_const.sub
        ((continuous_norm : Continuous fun w : E ↦ ‖w‖).pow 2)).continuousOn
        fun w hw ↦ (h1m w hw).ne').smul (continuousOn_id (s := S))) (mapsTo_univ _ _)
  refine h1.congr fun w hw ↦ ?_
  have hlt := mem_ball_zero_iff.mp (hS_ball hw)
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
  simp only [poincareInv, hlt, ↓reduceDIte, HyperbolicSpace.toHyperboloid_def,
    val_hyperboloidToPoincare_symm, Metric.PoincareBall.toBall_ofBall]
  refine Prod.ext ?_ rfl
  have hpos := h1m w hw
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hpos.le), mul_pow, show 1 +
      (2 / (1 - ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 = ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 by
      field_simp [hpos.ne']; ring, Real.sqrt_sq (div_nonneg (by positivity) hpos.le)]

private lemma tendsto_arsinh_div_zero_right :
    Tendsto (fun z : ℝ ↦ Real.arsinh z / z) (𝓝[>] 0) (𝓝 1) := by
  refine ((hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arsinh 0)).mono_left
    (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (_ : 0 < z)
  simp [slope, Real.arsinh_zero, div_eq_inv_mul]

private lemma arsinh_le_of_pos {z : ℝ} (hz : 0 < z) : Real.arsinh z ≤ z := by
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hz
    Real.continuous_sinh.continuousOn fun v _ ↦ Real.hasDerivAt_sinh v
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hz.ne'] at hξ
  have h2 := Real.arsinh_le_arsinh.mpr (by nlinarith [Real.one_le_cosh ξ] : z ≤ Real.sinh z)
  rwa [Real.arsinh_sinh] at h2

private lemma poincareInv_local_conformal {c : ℝ} (hc : c < 0) {S : Set E}
    (hS_ball : S ⊆ Metric.ball 0 1) {ε : ℝ} (hε : 0 < ε) {p : E} (hp : p ∈ S) :
    ∃ δ > 0, ∀ x ∈ S ∩ Metric.ball p δ, ∀ y ∈ S ∩ Metric.ball p δ,
      (2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2)) - ε) * dist x y ≤
        dist (poincareInv c x) (poincareInv c y) ∧
      dist (poincareInv c x) (poincareInv c y) ≤
        (2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2)) + ε) * dist x y := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have h1p : 0 < 1 - ‖p‖ ^ 2 := h1m p hp
  let lp := 2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2))
  have hlp : 0 < lp := div_pos zero_lt_two (mul_pos hk h1p)
  let η := ε / (2 * (lp + ε / 2))
  have hden_p : 0 < lp + ε / 2 := add_pos hlp (half_pos hε)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₂, hδ₂, ha_spec⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp tendsto_arsinh_div_zero_right) η hη_pos
  let d : E × E → ℝ := fun q ↦ Real.sqrt ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))
  have hd_pp : d (p, p) = 1 - ‖p‖ ^ 2 := by dsimp only [d]; rw [← sq, Real.sqrt_sq h1p.le]
  have hd_c : ContinuousAt d (p, p) :=
    (((continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).mul
      (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).sqrt).continuousAt
  have hG_c : ContinuousAt (fun q : E × E ↦ 2 / (Real.sqrt (-c) * d q)) (p, p) :=
    continuousAt_const.div (continuousAt_const.mul hd_c) (by rw [hd_pp]; exact (mul_pos hk h1p).ne')
  have hz_c : ContinuousAt (fun q : E × E ↦ dist q.1 q.2 / d q) (p, p) :=
    (continuous_fst.dist continuous_snd).continuousAt.div hd_c (by rw [hd_pp]; exact h1p.ne')
  obtain ⟨δ₁, hδ₁, hG_spec⟩ := Metric.continuousAt_iff.mp hG_c (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hz_spec⟩ := Metric.continuousAt_iff.mp hz_c δ₂ hδ₂
  refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun x hx y hy ↦ ?_⟩
  have hxy_ball₁ : (x, y) ∈ Metric.ball (p, p) δ₁ := by
    rw [← ball_prod_same]
    exact ⟨mem_ball.mpr ((mem_ball.mp hx.2).trans_le (min_le_left _ _)),
      mem_ball.mpr ((mem_ball.mp hy.2).trans_le (min_le_left _ _))⟩
  have hxy_ball₃ : (x, y) ∈ Metric.ball (p, p) δ₃ := by
    rw [← ball_prod_same]
    exact ⟨mem_ball.mpr ((mem_ball.mp hx.2).trans_le (min_le_right _ _)),
      mem_ball.mpr ((mem_ball.mp hy.2).trans_le (min_le_right _ _))⟩
  have hG_bd := hG_spec (mem_ball.mp hxy_ball₁)
  rw [show 2 / (Real.sqrt (-c) * d (p, p)) = lp by rw [hd_pp], Real.dist_eq, abs_lt] at hG_bd
  rw [dist_poincareInv hc (mem_ball_zero_iff.mp (hS_ball hx.1))
    (mem_ball_zero_iff.mp (hS_ball hy.1))]
  by_cases hxy : x = y
  · subst hxy; simp
  · let z := dist x y / d (x, y)
    have hz_pos : 0 < z :=
      div_pos (dist_pos.mpr hxy) (Real.sqrt_pos.mpr (mul_pos (h1m x hx.1) (h1m y hy.1)))
    have hz_lt : z < δ₂ := by
      have h := hz_spec (mem_ball.mp hxy_ball₃)
      simp only [dist_self, zero_div, Real.dist_eq, sub_zero] at h; rwa [abs_of_pos hz_pos] at h
    have ha_bd := ha_spec hz_pos (by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt)
    rw [Real.dist_eq, abs_lt] at ha_bd
    have ha_le : Real.arsinh z ≤ z := arsinh_le_of_pos hz_pos
    have ha_ge : (1 - η) * z ≤ Real.arsinh z := by
      linarith [(lt_div_iff₀ hz_pos).mp (by linarith [ha_bd.1] : 1 - η < Real.arsinh z / z)]
    have hGz : 2 * z / Real.sqrt (-c) = (2 / (Real.sqrt (-c) * d (x, y))) * dist x y := by
      dsimp only [z]; ring
    have hη_mul : η * (2 / (Real.sqrt (-c) * d (x, y))) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [hG_bd.2] : 2 / (Real.sqrt (-c) * d (x, y)) ≤
          lp + ε / 2) hη_pos.le).trans_eq
        (by dsimp only [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden_p.ne'])
    change (lp - ε) * dist x y ≤ 2 * Real.arsinh z / Real.sqrt (-c) ∧
      2 * Real.arsinh z / Real.sqrt (-c) ≤ (lp + ε) * dist x y
    exact ⟨calc (lp - ε) * dist x y ≤ ((1 - η) * (2 / (Real.sqrt (-c) * d (x, y)))) * dist x y :=
          mul_le_mul_of_nonneg_right (by linarith [hG_bd.1, hη_mul]) dist_nonneg
      _ = 2 * ((1 - η) * z) / Real.sqrt (-c) := by rw [← mul_assoc, mul_assoc (1 - η), ← hGz]; ring
      _ ≤ 2 * Real.arsinh z / Real.sqrt (-c) := div_le_div_of_nonneg_right (by linarith) hk.le,
      calc 2 * Real.arsinh z / Real.sqrt (-c) ≤ 2 * z / Real.sqrt (-c) :=
          div_le_div_of_nonneg_right (by linarith) hk.le
      _ = (2 / (Real.sqrt (-c) * d (x, y))) * dist x y := hGz
      _ ≤ (lp + ε) * dist x y := mul_le_mul_of_nonneg_right (by linarith [hG_bd.2]) dist_nonneg⟩

private lemma euclideanHausdorffMeasure_poincareInv_image {c : ℝ} (hc : c < 0)
    (k : ℕ) {S : Set E} (hS : IsCompact S) (hS_ball : S ⊆ Metric.ball 0 1) :
    μHE[k] (poincareInv c '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (Real.sqrt (-c) * (1 - ‖w‖ ^ 2))) ^ k) ∂μHE[k] := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have hφ_inj : InjOn (poincareInv (n := n) c) S := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have h1 := congrArg toPoincare h
    rwa [toPoincare_poincareInv (mem_ball_zero_iff.mp (hS_ball hw₁)),
      toPoincare_poincareInv (mem_ball_zero_iff.mp (hS_ball hw₂))] at h1
  have hlam_cont : ContinuousOn (fun w : E ↦ 2 / (Real.sqrt (-c) * (1 - ‖w‖ ^ 2))) S :=
    continuousOn_const.div (continuousOn_const.mul (continuous_const.sub
      ((continuous_norm : Continuous fun w : E ↦ ‖w‖).pow 2)).continuousOn)
      fun w hw ↦ (mul_pos hk (h1m w hw)).ne'
  exact euclideanHausdorffMeasure_conformal_eq_lintegral
    (X := E) (Y := HyperbolicSpace n c) k hS hφ_inj (continuousOn_poincareInv c hS_ball) hlam_cont
    (fun w hw ↦ div_pos zero_lt_two (mul_pos hk (h1m w hw)))
    fun _ hε _ hp ↦ poincareInv_local_conformal hc hS_ball hε hp

private lemma poincareInv_radial_eq {c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (u : S₁) :
    poincareInv c ((t / (1 + Real.sqrt (1 - t ^ 2))) • (u : E)) =
      hyperbolicKleinInv c (t • (u : E)) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  let s := Real.sqrt (1 - t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have h1s : 0 < 1 + s := by linarith
  have hr_lt1 : t / (1 + s) < 1 := by rw [div_lt_one h1s]; linarith
  have hnum : 1 + (t / (1 + s)) ^ 2 = 2 / (1 + s) := by field_simp [h1s.ne']; linarith [hs2]
  have hden : 1 - (t / (1 + s)) ^ 2 = 2 * s / (1 + s) := by field_simp [h1s.ne']; linarith [hs2]
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    coe_toHyperboloid_hyperbolicKleinInv (by rwa [norm_smul_sphere ht0 u])]
  change ((poincareInv c ((t / (1 + s)) • (u : E))).toHyperboloid : M) = _
  simp only [poincareInv, norm_smul_sphere (div_nonneg ht0 h1s.le) u, hr_lt1, ↓reduceDIte,
    HyperbolicSpace.toHyperboloid_def, val_hyperboloidToPoincare_symm,
    Metric.PoincareBall.toBall_ofBall, norm_smul_sphere ht0 u, hnum, hden, smul_smul]
  refine Prod.ext ?_ (congrArg (· • (u : E)) ?_)
  · change (2 / (1 + s)) / (2 * s / (1 + s)) = s⁻¹; field_simp [hs.ne', h1s.ne']
  · change 2 / (2 * s / (1 + s)) * (t / (1 + s)) = s⁻¹ * t; field_simp [hs.ne', h1s.ne']

/-- **Exact hyperbolic radial volume formula (`ENNReal` lintegral form)**: for `2 ≤ n`, `c < 0`,
and any hyperbolic convex body `K ⊆ HyperbolicSpace n c` with `origin ∈ interior K`,
`μHE[n] K = ∫⁻ u, ENNReal.ofReal (∫ τ in 0..ρ_K(u), sn_c(τ)^(n-1)) dσ(u)`. -/
theorem euclideanHausdorffMeasure_hyperbolic_eq_lintegral_radial (hn : 2 ≤ n)
    {c : ℝ} (hc : c < 0) {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    μHE[n] K =
      ∫⁻ u : S₁, ENNReal.ofReal (∫ t in (0 : ℝ)..hyperbolicRadialFun c K u,
        curvatureSine c t ^ (n - 1)) ∂(volume : Measure E).toSphere := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  obtain ⟨hK_cpt, _, _⟩ := isHyperbolicConvexBody_iff.mp hK
  set S := toPoincare '' K
  have hS_cpt : IsCompact S := hK_cpt.image (continuous_toPoincare c)
  have hS_ball : S ⊆ Metric.ball 0 1 := by
    rintro _ ⟨p, _, rfl⟩; exact mem_ball_zero_iff.mpr (norm_toPoincare_lt_one p)
  have hS_img : poincareInv c '' S = K := by
    ext p; refine ⟨?_, fun hpK ↦ ⟨_, mem_image_of_mem _ hpK, poincareInv_toPoincare p⟩⟩
    rintro ⟨_, ⟨q, hqK, rfl⟩, rfl⟩; rwa [poincareInv_toPoincare]
  set ρS : S₁ → ℝ := fun u ↦ Real.tanh (Real.sqrt (-c) * hyperbolicRadialFun c K u / 2)
  have hS_iff : ∀ u : S₁, ∀ r : ℝ, 0 < r → (r • (u : E) ∈ S ↔ r ≤ ρS u) :=
      fun u r hr ↦ by
    have hρS_lt1 : ρS u < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have hpoinc_exp : ∀ {r' : ℝ}, 0 < r' → r' < 1 →
        let t := 2 * Real.artanh r' / Real.sqrt (-c)
        0 ≤ t ∧ poincareInv c (r' • (u : E)) = hyperbolicOriginExp c t u := by
      intro r' hr'0 hr'1 t
      refine ⟨div_nonneg (mul_nonneg zero_le_two
        (Real.artanh_pos ⟨hr'0, hr'1⟩).le) hk.le, ?_⟩
      have hkt : Real.sqrt (-c) * t = 2 * Real.artanh r' := by
        dsimp only [t]; field_simp [hk.ne']
      have h1r : 0 < 1 - r' ^ 2 := by nlinarith
      have hca : Real.cosh (Real.artanh r') = (Real.sqrt (1 - r' ^ 2))⁻¹ := by
        rw [Real.cosh_artanh ⟨by linarith, hr'1⟩, one_div]
      have hsa := Real.sinh_artanh ⟨by linarith, hr'1⟩
      apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
        coe_toHyperboloid_hyperbolicOriginExp, hkt,
        show Real.cosh (2 * Real.artanh r') = (1 + r' ^ 2) / (1 - r' ^ 2) by
          rw [Real.cosh_two_mul, hca, hsa, inv_pow, div_pow, Real.sq_sqrt h1r.le]
          field_simp [h1r.ne'],
        show Real.sinh (2 * Real.artanh r') = 2 * r' / (1 - r' ^ 2) by
          rw [Real.sinh_two_mul, hsa, hca]
          field_simp [(Real.sqrt_pos.mpr h1r).ne']; rw [Real.sq_sqrt h1r.le]]
      simp only [poincareInv, norm_smul_sphere hr'0.le u, hr'1, ↓reduceDIte,
        HyperbolicSpace.toHyperboloid_def, val_hyperboloidToPoincare_symm,
        Metric.PoincareBall.toBall_ofBall, smul_smul]
      exact Prod.ext rfl (congrArg (· • (u : E)) (by ring))
    constructor
    · rintro ⟨p, hpK, hpeq⟩
      have hr_lt1 : r < 1 := by
        have hlt := norm_toPoincare_lt_one p; rwa [hpeq, norm_smul_sphere hr.le u] at hlt
      obtain ⟨ht0, hpe⟩ := hpoinc_exp hr hr_lt1
      have htle := (hyperbolicOriginExp_mem_iff_le_hyperbolicRadialFun hc hK h0 u ht0).mp
        (hpe ▸ (show p = poincareInv c (r • (u : E)) by
          rw [← hpeq, poincareInv_toPoincare]) ▸ hpK)
      rw [← Real.tanh_artanh ⟨by linarith, hr_lt1⟩]
      exact monotone_tanh (by linarith [(div_le_iff₀ hk).mp htle])
    · intro hrle
      have hr_lt1 : r < 1 := hrle.trans_lt hρS_lt1
      obtain ⟨ht0, hpe⟩ := hpoinc_exp hr hr_lt1
      have hart : Real.artanh r ≤ Real.sqrt (-c) * hyperbolicRadialFun c K u / 2 := by
        rw [← Real.artanh_tanh (Real.sqrt (-c) * hyperbolicRadialFun c K u / 2)]
        exact Real.strictMonoOn_artanh.monotoneOn ⟨by linarith, hr_lt1⟩
          (abs_lt.mp (Real.abs_tanh_lt_one _)) hrle
      refine ⟨_, (hyperbolicOriginExp_mem_iff_le_hyperbolicRadialFun hc hK h0 u ht0).mpr
        ((div_le_iff₀ hk).mpr (by linarith)), ?_⟩
      rw [← hpe, toPoincare_poincareInv (by rwa [norm_smul_sphere hr.le u])]
  set w : ℝ → ℝ := fun r ↦ 2 / (Real.sqrt (-c) * (1 - r ^ 2))
  have hw_meas : Measurable w :=
    measurable_const.div (measurable_const.mul (measurable_const.sub (measurable_id.pow_const 2)))
  rw [show μHE[n] K = ∫⁻ x in S, ENNReal.ofReal (w ‖x‖ ^ n) ∂μHE[n] by
    rw [← hS_img]; exact euclideanHausdorffMeasure_poincareInv_image hc n hS_cpt hS_ball,
    weighted_radial_volume_lintegral (by omega) hS_cpt.isClosed.measurableSet hS_iff hw_meas]
  refine lintegral_congr fun u ↦ ?_
  have hρ := hyperbolicRadialFun_pos hc hK h0 u
  set b := hyperbolicRadialFun c K u
  set φ : ℝ → ℝ := fun t ↦ Real.tanh (Real.sqrt (-c) * t / 2)
  set φ' : ℝ → ℝ := fun t ↦ Real.sqrt (-c) / (2 * Real.cosh (Real.sqrt (-c) * t / 2) ^ 2)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt φ (φ' t) t := fun t _ ↦
    ((hasDerivAt_tanh _).comp t (by
      simpa using ((hasDerivAt_id t).const_mul (Real.sqrt (-c))).div_const 2)).congr_deriv
      (by dsimp only [φ']; field_simp [(Real.cosh_pos _).ne'])
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ'_cont : ContinuousOn φ' (Icc 0 b) :=
    (continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp
      ((continuous_const.mul continuous_id).div_const 2)).pow 2))
      fun _ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne')).continuousOn
  have hφ_cont : ContinuousOn φ (Icc 0 b) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_mono : MonotoneOn φ (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hφ_cont
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφ_deriv t (interior_subset ht)).deriv]; dsimp only [φ']
        exact div_nonneg hk.le (mul_nonneg zero_le_two (sq_nonneg _)))
  have hρS_nn : 0 ≤ ρS u :=
    hφ_0 ▸ hφ_mono (left_mem_Icc.mpr hρ.1.le) (right_mem_Icc.mpr hρ.1.le) hρ.1.le
  have hρS_lt1 : ρS u < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
  have hf_cont : ContinuousOn (fun r : ℝ ↦ r ^ (n - 1) * w r ^ n) (Icc 0 (ρS u)) :=
    ((continuous_id.pow (n - 1)).continuousOn).mul ((ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuous_const.sub (continuous_id.pow 2)).continuousOn)
      fun r hr ↦ by
        have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2.trans_lt hρS_lt1]
        change Real.sqrt (-c) * (1 - r ^ 2) ≠ 0; exact (mul_pos hk h1r).ne').pow n)
  have hf_nn : ∀ r ∈ Ioc (0 : ℝ) (ρS u), 0 ≤ r ^ (n - 1) * w r ^ n := fun r hr ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2.trans_lt hρS_lt1]
    exact mul_nonneg (pow_nonneg hr.1.le _)
      (pow_nonneg (div_nonneg zero_le_two (mul_pos hk h1r).le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hf_nn)),
    ← intervalIntegral.integral_of_le hρS_nn]
  congr 1
  have himg : φ '' Icc 0 b ⊆ Icc 0 (ρS u) := fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸
    ⟨hφ_0 ▸ hφ_mono (left_mem_Icc.mpr hρ.1.le) ht ht.1,
      hφ_mono ht (right_mem_Icc.mpr hρ.1.le) ht.2⟩
  have huIcc : uIcc 0 b = Icc 0 b := uIcc_of_le hρ.1.le
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := b) (f := φ) (f' := φ')
    (g := fun r ↦ r ^ (n - 1) * w r ^ n) (huIcc ▸ hφ_cont)
    (fun t ht ↦ (hφ_deriv t ⟨(min_eq_left hρ.1.le ▸ ht.1).le,
      (max_eq_right hρ.1.le ▸ ht.2).le⟩).hasDerivWithinAt)
    (huIcc ▸ hφ'_cont) (hf_cont.mono (huIcc ▸ himg))
  rw [hφ_0] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [Function.comp_apply, φ, φ', w]
  set z := Real.sqrt (-c) * t / 2
  have hcosh := Real.cosh_pos z
  have hw_val : 2 / (Real.sqrt (-c) * (1 - Real.tanh z ^ 2)) =
      2 * Real.cosh z ^ 2 / Real.sqrt (-c) := by
    rw [one_sub_tanh_sq z]; field_simp [hk.ne', hcosh.ne']
  rw [hw_val, curvatureSine_of_neg hc, show Real.sqrt (-c) * t = 2 * z by dsimp only [z]; ring,
    Real.sinh_two_mul, show (2 * Real.cosh z ^ 2 / Real.sqrt (-c)) ^ n =
      (2 * Real.cosh z ^ 2 / Real.sqrt (-c)) ^ (n - 1) *
        (2 * Real.cosh z ^ 2 / Real.sqrt (-c)) by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]]
  have hcomb : Real.tanh z ^ (n - 1) * (2 * Real.cosh z ^ 2 / Real.sqrt (-c)) ^ (n - 1) =
      (2 * Real.sinh z * Real.cosh z / Real.sqrt (-c)) ^ (n - 1) := by
    rw [← mul_pow]; congr 1; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh.ne']
  calc Real.tanh z ^ (n - 1) * ((2 * Real.cosh z ^ 2 / Real.sqrt (-c)) ^ (n - 1) *
          (2 * Real.cosh z ^ 2 / Real.sqrt (-c))) * (Real.sqrt (-c) / (2 * Real.cosh z ^ 2))
      = (Real.tanh z ^ (n - 1) * (2 * Real.cosh z ^ 2 / Real.sqrt (-c)) ^ (n - 1)) *
        ((2 * Real.cosh z ^ 2 / Real.sqrt (-c)) * (Real.sqrt (-c) / (2 * Real.cosh z ^ 2))) := by
          ring
    _ = _ := by rw [hcomb]; field_simp [hk.ne', hcosh.ne']

/-- **Exact hyperbolic radial volume formula (Bochner integral form)**: for `2 ≤ n`, `c < 0`,
and any hyperbolic convex body `K ⊆ HyperbolicSpace n c` with `origin ∈ interior K`,
`(μHE[n] K).toReal = ∫ u, (∫ t in 0..hyperbolicRadialFun c K u, sn_c(t) ^ (n - 1)) dσ(u)`. -/
theorem euclideanHausdorffMeasure_hyperbolic_eq_integral_radial (hn : 2 ≤ n)
    {c : ℝ} (hc : c < 0) {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    (μHE[n] K).toReal =
      ∫ u : S₁, (∫ t in (0 : ℝ)..hyperbolicRadialFun c K u, curvatureSine c t ^ (n - 1))
        ∂(volume : Measure E).toSphere := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hlint := euclideanHausdorffMeasure_hyperbolic_eq_lintegral_radial hn hc hK h0
  have hcont_int : Continuous (fun u : S₁ ↦
      ∫ t in (0 : ℝ)..hyperbolicRadialFun c K u, curvatureSine c t ^ (n - 1)) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ ((continuous_curvatureSine_neg hc).pow (n - 1)).intervalIntegrable a b) 0).comp
      (continuous_hyperbolicRadialFun hK h0)
  have hnonneg : ∀ u : S₁,
      0 ≤ ∫ t in (0 : ℝ)..hyperbolicRadialFun c K u, curvatureSine c t ^ (n - 1) := fun u ↦
    intervalIntegral.integral_nonneg (hyperbolicRadialFun_pos hc hK h0 u).1.le fun t ht ↦ by
      rw [curvatureSine_of_neg hc]
      exact pow_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le ht.1)) hk.le) _
  have : IsFiniteMeasure (volume : Measure E).toSphere := ⟨toSphere_univ_lt_top⟩
  have hint := hcont_int.integrable_of_hasCompactSupport
    (μ := (volume : Measure E).toSphere) (HasCompactSupport.of_compactSpace _)
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

/-- **Exact hyperbolic radial surface area formula (`ENNReal` lintegral form)**: for `2 ≤ n`,
`c < 0`, and any hyperbolic convex body `K ⊆ HyperbolicSpace n c` with `origin ∈ interior K`,
`μHE[n - 1] (frontier K) = ∫⁻ u, ENNReal.ofReal (sn_c(ρ_K(u))^(n-1) / cos φ_K(u)) dσ(u)`. -/
theorem euclideanHausdorffMeasure_frontier_hyperbolic_eq_lintegral_radial (hn : 2 ≤ n)
    {c : ℝ} (hc : c < 0) {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    μHE[n - 1] (frontier K) =
      ∫⁻ u : S₁, ENNReal.ofReal (curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) /
        hyperbolicRadialCosAngle c K u) ∂(volume : Measure E).toSphere := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  obtain ⟨hKc, hconv, h0c, R, hR1, hKR⟩ :=
    isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  set K' := hyperbolicKleinMap '' K
  set h : ℝ → ℝ := fun r ↦ r / (1 + Real.sqrt (1 - r ^ 2))
  set h' : ℝ → ℝ := fun r ↦ 1 / (Real.sqrt (1 - r ^ 2) * (1 + Real.sqrt (1 - r ^ 2)))
  set w : ℝ → ℝ := fun r ↦ 2 / (Real.sqrt (-c) * (1 - r ^ 2))
  set Φ : S₁ → E := fun u ↦ h (Convex.radialFun K' (u : E)) • (u : E)
  have hfr_eq : poincareInv c '' range Φ = frontier K := by
    rw [← range_hyperbolicOriginExp_radialFun hc hK h0]
    have hstep : ∀ u : S₁, poincareInv c (Φ u) =
        hyperbolicOriginExp c (hyperbolicRadialFun c K u) u := fun u ↦ by
      rw [poincareInv_radial_eq (Convex.radialFun_nonneg _ _)
        (hyperbolicRadialFun_pos hc hK h0 u).2 u,
        ← tanh_sqrt_neg_mul_hyperbolicRadialFun hc hK h0 u,
        ← hyperbolicKleinMap_hyperbolicOriginExp u, hyperbolicKleinInv_kleinMap]
    ext p; exact ⟨fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, (hstep u).symm.trans hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨Φ u, mem_range_self u, (hstep u).trans hu⟩⟩
  have hh_deriv : ∀ r ∈ Ioc (0 : ℝ) R, HasDerivAt h (h' r) r := fun r hr ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2.trans_lt hR1]
    set s := Real.sqrt (1 - r ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr h1r
    have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    have h1s : 0 < 1 + s := by linarith
    have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    have hd_s : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-(r / s)) r :=
      (h1x.sqrt h1r.ne').congr_deriv (by change -(2 * r) / (2 * s) = -(r / s); field_simp [hs.ne'])
    refine ((hasDerivAt_id r).div (hd_s.const_add 1) h1s.ne').congr_deriv ?_
    change (1 * (1 + s) - r * -(r / s)) / (1 + s) ^ 2 = 1 / (s * (1 + s))
    field_simp [hs.ne', h1s.ne']; nlinarith [hs2]
  have hh'_cont : ContinuousOn h' (Ioc 0 R) :=
    continuousOn_const.div ((Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_id.pow 2))).mul (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_id.pow 2))))).continuousOn fun r hr ↦ by
      have hs : 0 < Real.sqrt (1 - r ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2.trans_lt hR1])
      positivity
  have hΦ_cpt : IsCompact (range Φ) := by
    have hrad := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun
    have hh_c : Continuous h := continuous_id.div (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))))
      fun r ↦ by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
    rw [← image_univ]; exact isCompact_univ.image ((hh_c.comp hrad).smul continuous_subtype_val)
  have hΦ_ball : range Φ ⊆ Metric.ball 0 1 := by
    rintro _ ⟨u, rfl⟩
    have ht1 := (hyperbolicRadialFun_pos hc hK h0 u).2
    have hs : 0 < Real.sqrt (1 - Convex.radialFun K' (u : E) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [Convex.radialFun_nonneg K' (u : E)])
    rw [mem_ball_zero_iff,
      norm_smul_sphere (div_nonneg (Convex.radialFun_nonneg _ _) (by linarith)),
      div_lt_one (by linarith)]; linarith
  rw [show μHE[n - 1] (frontier K) =
      ∫⁻ y in range Φ, ENNReal.ofReal (w ‖y‖ ^ (n - 1)) ∂μHE[n - 1] by
    rw [← hfr_eq]; exact euclideanHausdorffMeasure_poincareInv_image hc (n - 1) hΦ_cpt hΦ_ball,
    weighted_radial_frontier_lintegral hn hKc hconv h0c hKR
      (fun r hr ↦ div_pos hr.1 (by linarith [Real.sqrt_nonneg (1 - r ^ 2)])) hh_deriv hh'_cont]
  refine lintegral_congr_ae ?_
  filter_upwards [Convex.ae_differentiableAt_radialExt hKc hconv h0c] with u hd
  rw [hyperbolicRadialCosAngle_of_differentiableAt hd]
  change ENNReal.ofReal _ = ENNReal.ofReal (curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) /
    (Convex.radialFun K' (u : E) * Real.sqrt (1 - Convex.radialFun K' (u : E) ^ 2) /
      Real.sqrt (Convex.radialFun K' (u : E) ^ 2 * (1 - Convex.radialFun K' (u : E) ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2)))
  set t := Convex.radialFun K' (u : E)
  set gnorm := ‖fderiv ℝ (Convex.radialExt K') (u : E)‖
  have ht : 0 < t :=
    Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  have ht1 : t < 1 := (hyperbolicRadialFun_pos hc hK h0 u).2
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  set s := Real.sqrt (1 - t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have h1s : 0 < 1 + s := by linarith
  have hsn : curvatureSine c (hyperbolicRadialFun c K u) = t / (Real.sqrt (-c) * s) := by
    rw [curvatureSine_of_neg hc, hyperbolicRadialFun_def, mul_div_cancel₀ _ hk.ne',
      Real.sinh_artanh ⟨by linarith, ht1⟩, div_div, mul_comm s]
  have hwh : w (h t) = (1 + s) / (Real.sqrt (-c) * s) := by
    dsimp only [w, h]
    rw [show 1 - (t / (1 + s)) ^ 2 = 2 * s / (1 + s) by field_simp [h1s.ne']; linarith [hs2]]
    field_simp [hk.ne', hs.ne', h1s.ne']
  rw [hsn, hwh]; congr 1
  have hsq : Real.sqrt ((t / (1 + s)) ^ 2 + (1 / (s * (1 + s))) ^ 2 * gnorm ^ 2) =
      Real.sqrt (t ^ 2 * (1 - t ^ 2) + gnorm ^ 2) / (s * (1 + s)) := by
    rw [show (t / (1 + s)) ^ 2 + (1 / (s * (1 + s))) ^ 2 * gnorm ^ 2 =
        (t ^ 2 * (1 - t ^ 2) + gnorm ^ 2) / (s * (1 + s)) ^ 2 by
      field_simp [hs.ne', h1s.ne']; nlinarith [hs2],
      Real.sqrt_div (by positivity), Real.sqrt_sq (mul_pos hs h1s).le]
  dsimp only [h, h']; rw [hsq]
  have hpow : (1 + s) ^ (n - 1) / (Real.sqrt (-c) * s) ^ (n - 1) *
      (t ^ (n - 2) / (1 + s) ^ (n - 2)) =
      (1 + s) * t ^ (n - 2) / (Real.sqrt (-c) * s) ^ (n - 1) := by
    rw [show (1 + s) ^ (n - 1) = (1 + s) ^ (n - 2) * (1 + s) by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
    field_simp [(pow_pos h1s (n - 2)).ne', (pow_pos (mul_pos hk hs) (n - 1)).ne']
  rw [div_pow, div_pow, div_pow, hpow,
    show t ^ (n - 1) = t ^ (n - 2) * t by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
  have hrad_pos : 0 < Real.sqrt (t ^ 2 * (1 - t ^ 2) + gnorm ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  field_simp [hk.ne', hs.ne', h1s.ne', ht.ne', hrad_pos.ne']

private lemma norm_fderiv_radialExt_le {K' : Set E} {C₀ : ℝ≥0}
    (hC₀ : LipschitzWith C₀ (fun u : S₁ ↦ Convex.radialFun K' (u : E)))
    {u : S₁} (hd : DifferentiableAt ℝ (Convex.radialExt K') (u : E)) :
    ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ≤ (C₀ : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ C₀.coe_nonneg fun v ↦ ?_
  set v' : E := v - ⟪(u : E), v⟫ • (u : E)
  have hfv : fderiv ℝ (Convex.radialExt K') (u : E) v =
      fderiv ℝ (Convex.radialExt K') (u : E) v' := by
    have hfu : fderiv ℝ (Convex.radialExt K') (u : E) (u : E) = 0 := by
      have := Convex.inner_fderiv_radialExt_self K' u
      rwa [InnerProductSpace.toDual_symm_apply] at this
    simp [v', map_sub, map_smul, hfu]
  have hv'_le : ‖v'‖ ≤ ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show v' = v - ⟪(u : E), v⟫ • (u : E) from rfl, @norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one, sq_abs, real_inner_smul_right,
      real_inner_comm v (u : E)]
    nlinarith [sq_nonneg ⟪(u : E), v⟫]
  rw [hfv]
  by_cases hv0 : v' = 0
  · rw [hv0, map_zero, norm_zero]; exact mul_nonneg C₀.coe_nonneg (norm_nonneg v)
  · have huv' : ⟪(u : E), v'⟫ = 0 := by
      simp [v', inner_sub_right, real_inner_smul_right, norm_eq_of_mem_sphere u]
    let γ : ℝ → E := fun τ ↦ (u : E) + τ • v'
    have hγ0 : γ 0 = (u : E) := by simp [γ]
    have hγd : HasDerivAt γ v' 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (u : E)
    have hd_comp : HasDerivAt (fun τ : ℝ ↦ Convex.radialExt K' (γ τ))
        (fderiv ℝ (Convex.radialExt K') (u : E) v') 0 := by
      have hd' : HasFDerivAt (Convex.radialExt K')
          (fderiv ℝ (Convex.radialExt K') (u : E)) (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt 0 hd' hγd
    have hlim : Tendsto (fun τ : ℝ ↦
        |Convex.radialExt K' (γ τ) - Convex.radialExt K' (u : E)| / τ)
        (𝓝[>] 0) (𝓝 ‖fderiv ℝ (Convex.radialExt K') (u : E) v'‖) := by
      refine (((hasDerivAt_iff_tendsto_slope.mp hd_comp).norm).mono_left
        (nhdsWithin_mono 0 fun τ hτ ↦ ne_of_gt hτ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      simp [slope, hγ0, Real.norm_eq_abs, abs_of_pos hτ, div_eq_inv_mul]
    have hle_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        |Convex.radialExt K' (γ τ) - Convex.radialExt K' (u : E)| / τ ≤
          (C₀ : ℝ) * ‖v'‖ := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      have hγ_norm : ‖γ τ‖ = Real.sqrt (1 + τ ^ 2 * ‖v'‖ ^ 2) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by positivity), show γ τ = (u : E) + τ • v' from rfl,
          @norm_add_sq_real, norm_eq_of_mem_sphere u, one_pow, inner_smul_right, huv',
          mul_zero, mul_zero, add_zero, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
      have hγ_pos : 0 < ‖γ τ‖ := by rw [hγ_norm]; exact Real.sqrt_pos.mpr (by positivity)
      let wτ : S₁ := ⟨‖γ τ‖⁻¹ • γ τ, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), inv_mul_cancel₀ hγ_pos.ne']⟩
      have hdiff : |Convex.radialExt K' (γ τ) - Convex.radialExt K' (u : E)| ≤
          (C₀ : ℝ) * dist wτ u := by
        rw [Convex.radialExt_def K' (γ τ),
          Convex.radialExt_of_mem_sphere K' (norm_eq_of_mem_sphere u), ← Real.dist_eq]
        exact hC₀.dist_le_mul wτ u
      have hdist_le : dist wτ u ≤ τ * ‖v'‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        have hin : ⟪(wτ : E), (u : E)⟫ = ‖γ τ‖⁻¹ := by
          change ⟪‖γ τ‖⁻¹ • ((u : E) + τ • v'), (u : E)⟫ = ‖γ τ‖⁻¹
          rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
            real_inner_comm (u : E) v', huv', mul_zero, add_zero, mul_one]
        rw [@norm_sub_sq_real, norm_eq_of_mem_sphere wτ, norm_eq_of_mem_sphere u, one_pow, hin]
        have h2 : 2 - 2 * ‖γ τ‖⁻¹ ≤ ‖γ τ‖ ^ 2 - 1 := by
          have hmul : 0 ≤ (‖γ τ‖ - 1) ^ 2 * (‖γ τ‖ + 1) := by positivity
          have h3 : (2 - 2 * ‖γ τ‖⁻¹) * ‖γ τ‖ = 2 * (‖γ τ‖ - 1) := by field_simp [hγ_pos.ne']
          nlinarith
        linarith [show ‖γ τ‖ ^ 2 - 1 = τ ^ 2 * ‖v'‖ ^ 2 by
          rw [hγ_norm, Real.sq_sqrt (by positivity)]; ring]
      rw [div_le_iff₀ hτ]; exact hdiff.trans (by nlinarith [C₀.coe_nonneg])
    exact (le_of_tendsto hlim hle_ev).trans (mul_le_mul_of_nonneg_left hv'_le C₀.coe_nonneg)

/-- **Exact hyperbolic radial surface area formula (Bochner integral form)**: for `2 ≤ n`,
`c < 0`, and any hyperbolic convex body `K ⊆ HyperbolicSpace n c` with `origin ∈ interior K`,
`(μHE[n - 1] (frontier K)).toReal =
  ∫ u, sn_c(hyperbolicRadialFun c K u) ^ (n - 1) / hyperbolicRadialCosAngle c K u dσ(u)`. -/
theorem euclideanHausdorffMeasure_frontier_hyperbolic_eq_integral_radial (hn : 2 ≤ n)
    {c : ℝ} (hc : c < 0) {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    (h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K) :
    (μHE[n - 1] (frontier K)).toReal =
      ∫ u : S₁, curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) /
        hyperbolicRadialCosAngle c K u ∂(volume : Measure E).toSphere := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  obtain ⟨hKc, hconv, h0c, R, hR1, hKR⟩ :=
    isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  set K' := hyperbolicKleinMap '' K
  have hlint := euclideanHausdorffMeasure_frontier_hyperbolic_eq_lintegral_radial hn hc hK h0
  have hrad_cont := (Convex.isStarBody_of_isCompact_convex hKc hconv h0c).continuous_radialFun
  have hf_meas : Measurable (fun u : S₁ ↦
      curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) / hyperbolicRadialCosAngle c K u) := by
    have hcos_meas : Measurable (hyperbolicRadialCosAngle c K) := by
      have hdiff_meas :
          MeasurableSet {u : S₁ | DifferentiableAt ℝ (Convex.radialExt K') (u : E)} :=
        (measurableSet_of_differentiableAt ℝ (Convex.radialExt K')).preimage
          measurable_subtype_coe
      rw [show hyperbolicRadialCosAngle c K = fun u ↦
          @ite _ (u ∈ {v : S₁ | DifferentiableAt ℝ (Convex.radialExt K') (v : E)})
            (Classical.propDecidable _)
            (Convex.radialFun K' (u : E) * Real.sqrt (1 - Convex.radialFun K' (u : E) ^ 2) /
              Real.sqrt (Convex.radialFun K' (u : E) ^ 2 *
                (1 - Convex.radialFun K' (u : E) ^ 2) +
                ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2)) 1 from
        funext fun u ↦ hyperbolicRadialCosAngle_def c K u]
      refine Measurable.ite hdiff_meas ?_ measurable_const
      have hfd : Measurable (fun u : S₁ ↦ ‖fderiv ℝ (Convex.radialExt K') (u : E)‖) :=
        ((measurable_fderiv ℝ (Convex.radialExt K')).comp
          (measurable_subtype_coe : Measurable ((↑) : S₁ → E))).norm
      exact (hrad_cont.measurable.mul
          ((measurable_const.sub (hrad_cont.measurable.pow_const 2)).sqrt)).div
        ((((hrad_cont.measurable.pow_const 2).mul
          (measurable_const.sub (hrad_cont.measurable.pow_const 2))).add (hfd.pow_const 2)).sqrt)
    exact (((continuous_curvatureSine_neg hc).measurable.comp
      (continuous_hyperbolicRadialFun hK h0).measurable).pow_const (n - 1)).div hcos_meas
  have hf_nn : ∀ u : S₁, 0 ≤ curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) /
      hyperbolicRadialCosAngle c K u := fun u ↦
    div_nonneg (pow_nonneg (curvatureSine_pos (hyperbolicRadialFun_pos hc hK h0 u).1
      fun hc' ↦ absurd hc' hc.not_gt).le _)
      (hyperbolicRadialCosAngle_pos_and_le_one hc hK h0 u).1.le
  have hfin : μHE[n - 1] (frontier K) < ⊤ := by
    rw [hlint]
    obtain ⟨r₀, hr₀_pos, hr₀K⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0c)
    obtain ⟨C₀, hC₀⟩ := Convex.lipschitzWith_radialFun_on_sphere hKc hconv h0c
    have hR_nn : 0 ≤ R := hr₀_pos.le.trans (by
      have hu : S₁ := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp⟩
      have h1 := hKR (hr₀K (show r₀ • (hu : E) ∈ Metric.closedBall 0 r₀ by
        rw [mem_closedBall_zero_iff, norm_smul_sphere hr₀_pos.le hu]))
      rwa [mem_closedBall_zero_iff, norm_smul_sphere hr₀_pos.le hu] at h1)
    have h1R : 0 < 1 - R ^ 2 := by nlinarith
    set B₀ := (R / (Real.sqrt (-c) * Real.sqrt (1 - R ^ 2))) ^ (n - 1) *
      (Real.sqrt (R ^ 2 * (1 - r₀ ^ 2) + (C₀ : ℝ) ^ 2) / (r₀ * Real.sqrt (1 - R ^ 2)))
    have hae_le : ∀ᵐ u ∂(volume : Measure E).toSphere,
        ENNReal.ofReal (curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) /
          hyperbolicRadialCosAngle c K u) ≤ ENNReal.ofReal B₀ := by
      filter_upwards [Convex.ae_differentiableAt_radialExt hKc hconv h0c] with u hd
      set t := Convex.radialFun K' (u : E)
      have ht_lo : r₀ ≤ t := le_csSup
        (Convex.bddAbove_radialSet hKc (ne_zero_of_mem_unit_sphere u))
        ⟨hr₀_pos.le, hr₀K (by rw [mem_closedBall_zero_iff, norm_smul_sphere hr₀_pos.le u])⟩
      have ht_hi : t ≤ R := radialFun_klein_le hKc h0c hKR u
      have ht_pos : 0 < t := hr₀_pos.trans_le ht_lo
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_hi.trans_lt hR1]
      have hsn_eq : curvatureSine c (hyperbolicRadialFun c K u) =
          t / (Real.sqrt (-c) * Real.sqrt (1 - t ^ 2)) := by
        rw [curvatureSine_of_neg hc, hyperbolicRadialFun_def, mul_div_cancel₀ _ hk.ne',
          Real.sinh_artanh ⟨by linarith, ht_hi.trans_lt hR1⟩, div_div, mul_comm (Real.sqrt _)]
      have hsn_le : curvatureSine c (hyperbolicRadialFun c K u) ≤
          R / (Real.sqrt (-c) * Real.sqrt (1 - R ^ 2)) := by
        rw [hsn_eq]
        exact div_le_div₀ hR_nn ht_hi (mul_pos hk (Real.sqrt_pos.mpr h1R))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hk.le)
      rw [hyperbolicRadialCosAngle_of_differentiableAt hd]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_div_eq_mul_div, mul_div_assoc]
      refine mul_le_mul (pow_le_pow_left₀ (by rw [hsn_eq]; positivity) hsn_le (n - 1))
        (div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt (add_le_add
            (mul_le_mul (pow_le_pow_left₀ ht_pos.le ht_hi 2) (by nlinarith) h1t.le (sq_nonneg R))
            (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_radialExt_le hC₀ hd) 2)))
          (mul_pos hr₀_pos (Real.sqrt_pos.mpr h1R))
          (mul_le_mul ht_lo (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _) ht_pos.le))
        (by positivity) (by positivity)
    refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top toSphere_univ_lt_top
  have hint : Integrable (fun u : S₁ ↦
      curvatureSine c (hyperbolicRadialFun c K u) ^ (n - 1) / hyperbolicRadialCosAngle c K u)
      (volume : Measure E).toSphere :=
    ⟨hf_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn), ← hlint]; exact hfin⟩
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn)]

/-! ### Section 3: Hyperbolic Radial Angle Comparison Across All Three $\lambda$-Ball Regimes -/

private lemma hyperbolicLambdaParam_fst_le_radialB {c lam r : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hr : AdmissibleRadius c lam r) {w : M} (hw : IsHyperbolicLambdaParam c lam w)
    (u₀ : S₁) (hsub : Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace n c) r ⊆
      hyperbolicLambdaBall c lam w) :
    w.1 ≤ radialB c lam r / Real.sqrt (-c) := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hr_pos : 0 < r := (admissibleRadius_iff c lam r).mp hr |>.1
  set μ := lam / Real.sqrt (-c)
  have hμ : 0 < μ := div_pos hlam hk
  have hw_mink : w.1 ^ 2 - ‖w.2‖ ^ 2 = μ ^ 2 - 1 := by
    simpa only [TauCeti.minkowskiNormSq_def] using (isHyperbolicLambdaParam_iff.mp hw).1
  have hball_ineq : w.1 * Real.cosh (Real.sqrt (-c) * r) +
      ‖w.2‖ * Real.sinh (Real.sqrt (-c) * r) ≤ μ := by
    by_cases hw2 : w.2 = 0
    · have hq := hsub (mem_closedBall.mpr
        (by rw [dist_comm, dist_origin_hyperbolicOriginExp hc hr_pos.le (u := u₀)]))
      rw [mem_hyperbolicLambdaBall, coe_toHyperboloid_hyperbolicOriginExp,
        TauCeti.lorentzForm_apply, hw2, inner_zero_right, zero_sub, neg_neg] at hq
      rw [hw2, norm_zero, zero_mul, add_zero]; linarith
    · have hw2_pos : 0 < ‖w.2‖ := norm_pos_iff.mpr hw2
      let v : S₁ := ⟨-(‖w.2‖⁻¹ • w.2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hw2_pos.le), inv_mul_cancel₀ hw2_pos.ne']⟩
      have hq := hsub (mem_closedBall.mpr
        (by rw [dist_comm, dist_origin_hyperbolicOriginExp hc hr_pos.le (u := v)]))
      rw [mem_hyperbolicLambdaBall, coe_toHyperboloid_hyperbolicOriginExp,
        TauCeti.lorentzForm_apply, show ⟪Real.sinh (Real.sqrt (-c) * r) • (v : E), w.2⟫ =
          -Real.sinh (Real.sqrt (-c) * r) * ‖w.2‖ by
          change ⟪Real.sinh (Real.sqrt (-c) * r) • (-(‖w.2‖⁻¹ • w.2)), w.2⟫ = _
          rw [real_inner_smul_left, inner_neg_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq]; field_simp [hw2_pos.ne']] at hq
      linarith
  set C := Real.cosh (Real.sqrt (-c) * r)
  set S := Real.sinh (Real.sqrt (-c) * r)
  have hC : 0 < C := Real.cosh_pos _
  have hS : 0 < S := Real.sinh_pos_iff.mpr (mul_pos hk hr_pos)
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  rw [show radialB c lam r / Real.sqrt (-c) = μ * C - S by
    rw [radialB_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc]
    dsimp only [μ, C, S]; field_simp [hk.ne']
    linear_combination S * Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  by_contra hgt; push Not at hgt
  have hsq : (‖w.2‖ * S) ^ 2 ≤ (μ - w.1 * C) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hS.le) (by linarith) 2
  have hfact : (μ - w.1 * C) ^ 2 - (‖w.2‖ * S) ^ 2 =
      (w.1 - (μ * C - S)) * (w.1 - (μ * C + S)) := by
    rw [mul_pow, show ‖w.2‖ ^ 2 = w.1 ^ 2 + 1 - μ ^ 2 by linarith]
    linear_combination (w.1 ^ 2 - μ ^ 2) * hCS
  have hge_plus : μ * C + S ≤ w.1 := by nlinarith
  have h1 : (μ * C + S) * C - μ = S * (C + μ * S) := by linear_combination μ * hCS
  nlinarith [mul_pos hS (show 0 < C + μ * S by positivity), mul_nonneg (norm_nonneg w.2) hS.le]

private lemma hyperbolicKlein_tangent_optimality {c lam : ℝ}
    {K : Set (HyperbolicSpace n c)} (hKc : IsCompact (hyperbolicKleinMap '' K))
    (h0c : (0 : E) ∈ interior (hyperbolicKleinMap '' K))
    {w : M} (hKw : K ⊆ hyperbolicLambdaBall c lam w)
    {u : S₁} (hd : DifferentiableAt ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E))
    (hbd_eq : -TauCeti.lorentzForm
      ((hyperbolicOriginExp c (hyperbolicRadialFun c K u) u).toHyperboloid : M) w =
      lam / Real.sqrt (-c))
    (ht : 0 < Convex.radialFun (hyperbolicKleinMap '' K) (u : E))
    (ht1 : Convex.radialFun (hyperbolicKleinMap '' K) (u : E) < 1)
    (hcosh_ρ : Real.cosh (Real.sqrt (-c) * hyperbolicRadialFun c K u) =
      1 / Real.sqrt (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2))
    (hsinh_ρ : Real.sinh (Real.sqrt (-c) * hyperbolicRadialFun c K u) =
      Convex.radialFun (hyperbolicKleinMap '' K) (u : E) /
        Real.sqrt (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2))
    {v : E} (huv : ⟪(u : E), v⟫ = 0) :
    let K' := hyperbolicKleinMap '' K
    let t := Convex.radialFun K' (u : E)
    let s := Real.sqrt (1 - t ^ 2)
    let g := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.radialExt K') (u : E))
    let e_r : M := (Real.sinh (Real.sqrt (-c) * hyperbolicRadialFun c K u),
      Real.cosh (Real.sqrt (-c) * hyperbolicRadialFun c K u) • (u : E))
    (t / s) * ⟪v, w.2⟫ + (1 / s ^ 2) * ⟪g, v⟫ * TauCeti.lorentzForm e_r w = 0 := by
  intro K' t s g e_r
  have h1t : 0 < 1 - t ^ 2 := by dsimp only [t]; nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  set X : ℝ := TauCeti.lorentzForm e_r w
  set γ : ℝ → E := fun τ ↦ (u : E) + τ • v
  set ψ : ℝ → E := fun τ ↦ ‖γ τ‖⁻¹ • γ τ
  set ycurve : ℝ → E := fun τ ↦ Convex.radialExt K' (γ τ) • ψ τ
  set φ : ℝ → ℝ := fun τ ↦ -(TauCeti.lorentzForm
    ((Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹, (Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹ • ycurve τ) w)
  have hγ0 : γ 0 = (u : E) := by simp [γ]
  have hγn0 : ‖γ 0‖ = 1 := by rw [hγ0]; exact norm_eq_of_mem_sphere u
  have hγd : HasDerivAt γ v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u : E)
  have hψd : HasDerivAt ψ v 0 := by
    have h1 : HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) 0 0 := by simpa [hγ0, huv] using hγd.norm_sq
    have h2 : HasDerivAt (fun τ ↦ ‖γ τ‖) 0 0 := by
      simpa [zero_div] using (h1.sqrt (by rw [hγn0]; norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (Real.sqrt_sq (norm_nonneg (γ τ))).symm)
    have h3 : HasDerivAt (fun τ ↦ (‖γ τ‖)⁻¹) 0 0 :=
      (h2.inv (by rw [hγn0]; norm_num)).congr_deriv (by ring)
    exact (h3.smul hγd).congr_deriv (by rw [hγn0]; simp)
  have hρd : HasDerivAt (fun τ ↦ Convex.radialExt K' (γ τ)) ⟪g, v⟫ 0 := by
    have hd' : HasFDerivAt (Convex.radialExt K')
        (fderiv ℝ (Convex.radialExt K') (u : E)) (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt 0 hd' hγd).congr_deriv
      (by simp [g, InnerProductSpace.toDual_symm_apply])
  have hy0 : ycurve 0 = t • (u : E) := by
    dsimp only [ycurve, ψ]; rw [hγ0, norm_eq_of_mem_sphere u, inv_one, one_smul,
      Convex.radialExt_of_mem_sphere K' (norm_eq_of_mem_sphere u)]
  have hyd : HasDerivAt ycurve (⟪g, v⟫ • (u : E) + t • v) 0 :=
    (hρd.smul hψd).congr_deriv (by
      rw [show ψ 0 = (u : E) by simp [ψ, hγ0], show Convex.radialExt K' (γ 0) = t by
        rw [hγ0, Convex.radialExt_of_mem_sphere K' (norm_eq_of_mem_sphere u)], add_comm])
  have hyn0 : ‖ycurve 0‖ = t := by rw [hy0, norm_smul_sphere ht.le u]
  have hnsq_d : HasDerivAt (fun τ ↦ 1 - ‖ycurve τ‖ ^ 2) (-(2 * t * ⟪g, v⟫)) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hyd.norm_sq).congr_deriv ?_
    rw [hy0, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one,
      huv, mul_zero, mul_zero, add_zero]; ring
  have hinv_s : HasDerivAt (fun τ ↦ (Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹)
      (t * ⟪g, v⟫ / s ^ 3) 0 := by
    have hsq_d : HasDerivAt (fun τ ↦ Real.sqrt (1 - ‖ycurve τ‖ ^ 2)) (-(t * ⟪g, v⟫ / s)) 0 :=
      (hnsq_d.sqrt (by rw [hyn0]; exact h1t.ne')).congr_deriv
        (by rw [hyn0]; change -(2 * t * ⟪g, v⟫) / (2 * s) = -(t * ⟪g, v⟫ / s); field_simp [hs.ne'])
    refine (hsq_d.inv (by rw [hyn0]; exact hs.ne')).congr_deriv ?_
    rw [hyn0]; change -(-(t * ⟪g, v⟫ / s)) / s ^ 2 = t * ⟪g, v⟫ / s ^ 3; field_simp [hs.ne']
  have hvec_d : HasDerivAt (fun τ ↦ (Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹ • ycurve τ)
      ((t / s) • v + ((1 / s ^ 2) * ⟪g, v⟫ * (1 / s)) • (u : E)) 0 := by
    refine (hinv_s.smul hyd).congr_deriv ?_
    have hcoeff : s⁻¹ * ⟪g, v⟫ + t * ⟪g, v⟫ / s ^ 3 * t = 1 / s ^ 2 * ⟪g, v⟫ * (1 / s) := by
      field_simp [hs.ne']; rw [hs2]; ring
    rw [hyn0, hy0, show Real.sqrt (1 - t ^ 2) = s from rfl, smul_add, smul_smul, smul_smul,
      smul_smul, show s⁻¹ * t = t / s by ring, ← hcoeff]; module
  have hφ_d : HasDerivAt φ (-((t / s) * ⟪v, w.2⟫ + (1 / s ^ 2) * ⟪g, v⟫ * X)) 0 := by
    rw [show φ = fun τ ↦ (Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹ * w.1 -
        ⟪(Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹ • ycurve τ, w.2⟫ by
      funext τ; simp only [φ, TauCeti.lorentzForm_apply]; ring]
    have h2 : HasDerivAt (fun τ ↦ ⟪(Real.sqrt (1 - ‖ycurve τ‖ ^ 2))⁻¹ • ycurve τ, w.2⟫)
        ⟪(t / s) • v + ((1 / s ^ 2) * ⟪g, v⟫ * (1 / s)) • (u : E), w.2⟫ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w.2] using
        (innerSL ℝ w.2).hasFDerivAt.comp_hasDerivAt 0 hvec_d
    refine ((hinv_s.mul_const w.1).sub h2).congr_deriv ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show X = (1 / s) * ⟪(u : E), w.2⟫ - (t / s) * w.1 by
        dsimp only [X, e_r]; rw [TauCeti.lorentzForm_apply, real_inner_smul_left, hcosh_ρ, hsinh_ρ]]
    field_simp [hs.ne']; ring
  have hmax : IsLocalMax φ 0 := by
    filter_upwards [hγd.continuousAt.eventually
      (isOpen_ne.mem_nhds (by rw [hγ0]; exact ne_zero_of_mem_unit_sphere u))] with τ hτ
    rcases Convex.radialFun_smul_mem hKc (interior_subset h0c)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hτ)) hτ) with ⟨q, hqK, hqeq⟩
    have hy_eq : ycurve τ = hyperbolicKleinMap q := by
      dsimp only [ycurve, ψ]; rw [Convex.radialExt_def, hqeq]
    have hφτ : φ τ = -TauCeti.lorentzForm (q.toHyperboloid : M) w := by
      dsimp only [φ]
      rw [hy_eq, ← coe_toHyperboloid_hyperbolicKleinInv (norm_hyperbolicKleinMap_lt_one q),
        hyperbolicKleinInv_kleinMap]
    have hφ0 : φ 0 = lam / Real.sqrt (-c) := by
      rw [← hbd_eq]; dsimp only [φ]
      rw [hy0, norm_smul_sphere ht.le u, show Real.sqrt (1 - t ^ 2) = s from rfl, smul_smul,
        coe_toHyperboloid_hyperbolicOriginExp, hcosh_ρ, hsinh_ρ,
        show Real.sqrt (1 - Convex.radialFun (hyperbolicKleinMap '' K) (u : E) ^ 2) = s from rfl,
        show s⁻¹ = 1 / s from (one_div s).symm, show (1 / s) * t = t / s by ring]
    rw [hφτ, hφ0]; exact mem_hyperbolicLambdaBall.mp (hKw hqK)
  linarith [hmax.hasDerivAt_eq_zero hφ_d]

/-- **Hyperbolic radial angle comparison (`Eq:ModelRAC`, $c < 0$, all three $\lambda$-ball
regimes uniformly)**: if $K \subseteq \mathbb{H}^n(c)$ is a hyperbolic convex body satisfying
$\overline{B}(\mathrm{origin}, r) \subseteq K \subseteq B_\lambda(w)$ for $\lambda > 0$,
an admissible radius $r$, and an admissible hyperbolic $\lambda$-ball parameter $w$
(`IsHyperbolicLambdaParam c lam w`, covering geodesic balls $\lambda > \sqrt{-c}$, horoballs
$\lambda = \sqrt{-c}$, and equidistant regions $0 < \lambda < \sqrt{-c}$ uniformly), and at a
differentiability point $u \in S^{n-1}$ of `Convex.radialExt (hyperbolicKleinMap '' K)` the
boundary point $p = \mathrm{hyperbolicOriginExp}\,c\,\rho_K(u)\,u$ lies on the bounding
$\lambda$-sphere (`p ∈ frontier (hyperbolicLambdaBall c lam w)`), then for $\theta \in [0, \pi/2]$
with $\theta \le \theta_\infty(r)$ (and $\theta < \theta_\infty(r)$ when $b(r) \le 0$) satisfying
$\ell_r(\theta) = \rho_K(u)$, we have `cosPhi c lam r θ ≤ hyperbolicRadialCosAngle c K u`. -/
theorem hyperbolicRadialCosAngle_ge_cosPhi {c lam r θ : ℝ}
    (hc : c < 0) (hlam : 0 < lam) (hr : AdmissibleRadius c lam r)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam r)
    (hθ_lt : radialB c lam r ≤ 0 → θ < thetaMax c lam r)
    {K : Set (HyperbolicSpace n c)} (hK : IsHyperbolicConvexBody K)
    {w : M} (hw : IsHyperbolicLambdaParam c lam w)
    (hrK : Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace n c) r ⊆ K)
    (hKw : K ⊆ hyperbolicLambdaBall c lam w)
    {u : S₁} (hd : DifferentiableAt ℝ (Convex.radialExt (hyperbolicKleinMap '' K)) (u : E))
    (hbd : hyperbolicOriginExp c (hyperbolicRadialFun c K u) u ∈
      frontier (hyperbolicLambdaBall c lam w))
    (hlen : radialLen c lam r θ = hyperbolicRadialFun c K u) :
    cosPhi c lam r θ ≤ hyperbolicRadialCosAngle c K u := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h0 : (HyperbolicSpace.origin : HyperbolicSpace n c) ∈ interior K :=
    interior_maximal (Metric.ball_subset_closedBall.trans hrK) isOpen_ball
      (mem_ball_self ((admissibleRadius_iff c lam r).mp hr).1)
  obtain ⟨hKc, _, h0c, _⟩ := isCompact_convex_zero_mem_interior_hyperbolicKleinMap hK h0
  set K' := hyperbolicKleinMap '' K
  set ρ := hyperbolicRadialFun c K u
  have hρ := hyperbolicRadialFun_pos hc hK h0 u
  set t := Convex.radialFun K' (u : E)
  have ht := Convex.radialFun_pos_of_zero_mem_interior hKc h0c (ne_zero_of_mem_unit_sphere u)
  have ht1 : t < 1 := hρ.2
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  set s := Real.sqrt (1 - t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hcosh_ρ : Real.cosh (Real.sqrt (-c) * ρ) = 1 / s := by
    rw [show ρ = Real.artanh t / Real.sqrt (-c) from hyperbolicRadialFun_def c K u,
      mul_div_cancel₀ _ hk.ne', Real.cosh_artanh ⟨by linarith, ht1⟩]
  have hsinh_ρ : Real.sinh (Real.sqrt (-c) * ρ) = t / s := by
    rw [show ρ = Real.artanh t / Real.sqrt (-c) from hyperbolicRadialFun_def c K u,
      mul_div_cancel₀ _ hk.ne', Real.sinh_artanh ⟨by linarith, ht1⟩]
  set μ := lam / Real.sqrt (-c)
  have hw_mink : w.1 ^ 2 - ‖w.2‖ ^ 2 = μ ^ 2 - 1 := by
    simpa only [TauCeti.minkowskiNormSq_def] using (isHyperbolicLambdaParam_iff.mp hw).1
  have hbd_eq : -TauCeti.lorentzForm ((hyperbolicOriginExp c ρ u).toHyperboloid : M) w = μ := by
    rw [frontier_hyperbolicLambdaBall hc hlam hw] at hbd; exact hbd
  have hw1_le := hyperbolicLambdaParam_fst_le_radialB hc hlam hr hw u (hrK.trans hKw)
  set e_r : M := (Real.sinh (Real.sqrt (-c) * ρ), Real.cosh (Real.sqrt (-c) * ρ) • (u : E))
  set X : ℝ := TauCeti.lorentzForm e_r w
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.radialExt K') (u : E))
  have hgu : ⟪(u : E), g⟫ = 0 := by
    rw [real_inner_comm]; exact Convex.inner_fderiv_radialExt_self K' u
  set Cρ := Real.cosh (Real.sqrt (-c) * ρ)
  set Sρ := Real.sinh (Real.sqrt (-c) * ρ)
  have hbd_alg : Cρ * w.1 - Sρ * ⟪(u : E), w.2⟫ = μ := by
    have h := hbd_eq
    rw [coe_toHyperboloid_hyperbolicOriginExp, TauCeti.lorentzForm_apply,
      real_inner_smul_left] at h; dsimp only [Cρ, Sρ]; linarith
  have hX_alg : Cρ * ⟪(u : E), w.2⟫ - Sρ * w.1 = X := by
    dsimp only [X, e_r, Cρ, Sρ]; rw [TauCeti.lorentzForm_apply, real_inner_smul_left]
  have hcs_ρ : Cρ ^ 2 - Sρ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hw1_X : w.1 = μ * Cρ + X * Sρ := by
    linear_combination Cρ * hbd_alg + Sρ * hX_alg - w.1 * hcs_ρ
  have huw2_X : ⟪(u : E), w.2⟫ = μ * Sρ + X * Cρ := by
    linear_combination Sρ * hbd_alg + Cρ * hX_alg - ⟪(u : E), w.2⟫ * hcs_ρ
  have hid2 := radialLen_identity_two hlam hr hθ0 hθ hθ_lt
  rw [hlen, curvatureCosine_of_neg hc, curvatureSine_of_neg hc] at hid2
  have hsinh_pos : 0 < Sρ := Real.sinh_pos_iff.mpr (mul_pos hk hρ.1)
  have hnegX_ge : cosPhi c lam r θ ≤ -X := by
    have h2 : radialB c lam r / Real.sqrt (-c) = μ * Cρ - cosPhi c lam r θ * Sρ := by
      rw [← hid2]; dsimp only [μ, Cρ, Sρ]; field_simp [hk.ne']
      linear_combination Sρ * cosPhi c lam r θ * Real.sq_sqrt (neg_nonneg.mpr hc.le)
    nlinarith [hw1_le, hw1_X]
  have hnegX_pos : 0 < -X := lt_of_lt_of_le (cosPhi_pos hlam hr hθ0 hθ) hnegX_ge
  have hw2_decomp : w.2 = ⟪(u : E), w.2⟫ • (u : E) - (X / (t * s)) • g := by
    set d : E := w.2 - (⟪(u : E), w.2⟫ • (u : E) - (X / (t * s)) • g)
    have hdu : ⟪(u : E), d⟫ = 0 := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one,
        hgu, mul_zero, sub_zero, sub_self]
    have hdv : ∀ v : E, ⟪(u : E), v⟫ = 0 → ⟪v, d⟫ = 0 := fun v huv ↦ by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (u : E) v, huv, mul_zero, zero_sub, sub_neg_eq_add, real_inner_comm g v]
      have h :=
        hyperbolicKlein_tangent_optimality hKc h0c hKw hd hbd_eq ht ht1 hcosh_ρ hsinh_ρ huv
      change (t / s) * ⟪v, w.2⟫ + (1 / s ^ 2) * ⟪g, v⟫ * X = 0 at h
      have h1 : (t / s) * ⟪v, w.2⟫ = -((1 / s ^ 2) * ⟪g, v⟫ * X) := by linarith
      have hvw : ⟪v, w.2⟫ = -(X / (t * s)) * ⟪g, v⟫ := by
        calc ⟪v, w.2⟫ = (t / s)⁻¹ * ((t / s) * ⟪v, w.2⟫) :=
              (inv_mul_cancel_left₀ (div_pos ht hs).ne' _).symm
          _ = -(X / (t * s)) * ⟪g, v⟫ := by rw [h1]; field_simp [ht.ne', hs.ne']
      linarith
    have hd_all : ∀ a : E, ⟪a, d⟫ = 0 := fun a ↦ by
      let v₀ : E := a - ⟪(u : E), a⟫ • (u : E)
      have hv₀u : ⟪(u : E), v₀⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow, mul_one, sub_self]
      rw [show a = v₀ + ⟪(u : E), a⟫ • (u : E) by dsimp only [v₀]; abel,
        inner_add_left, real_inner_smul_left, hdv v₀ hv₀u, hdu]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd_all d))
  have hcos_eq : hyperbolicRadialCosAngle c K u = -X := by
    have hw2_sq : ‖w.2‖ ^ 2 = ⟪(u : E), w.2⟫ ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2 := by
      conv_lhs => rw [hw2_decomp]
      rw [@norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hgu, mul_zero, mul_zero,
        mul_zero, sub_zero, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    have hdiff_sq : w.1 ^ 2 - ⟪(u : E), w.2⟫ ^ 2 = μ ^ 2 - X ^ 2 := by
      rw [hw1_X, huw2_X]; linear_combination (μ ^ 2 - X ^ 2) * hcs_ρ
    have hX1 : X ^ 2 + (X / (t * s)) ^ 2 * ‖g‖ ^ 2 = 1 := by linarith [hw_mink, hw2_sq, hdiff_sq]
    have hXsq : (-X) ^ 2 * (t ^ 2 * (1 - t ^ 2) + ‖g‖ ^ 2) = (t * s) ^ 2 := by
      have h1 := congrArg (· * (t * s) ^ 2) hX1
      rw [add_mul, one_mul, div_pow, mul_right_comm,
        div_mul_cancel₀ _ (pow_ne_zero 2 (mul_pos ht hs).ne')] at h1
      rw [neg_sq, ← hs2]; linear_combination h1
    have hg_norm : ‖g‖ = ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ :=
      LinearIsometryEquiv.norm_map _ _
    have hden_pos : 0 < Real.sqrt (t ^ 2 * (1 - t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hyperbolicRadialCosAngle_of_differentiableAt hd]
    change t * s / Real.sqrt (t ^ 2 * (1 - t ^ 2) +
        ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) = -X
    rw [div_eq_iff hden_pos.ne']
    refine (sq_eq_sq₀ (mul_pos ht hs).le (mul_pos hnegX_pos hden_pos).le).mp ?_
    rw [mul_pow (-X), Real.sq_sqrt (by positivity), ← hg_norm, hXsq]
  rwa [hcos_eq]

/-! ### Section 4: Non-Vacuity Witnesses on `HyperbolicSpace 2 (-1)` -/

private lemma hyperbolicKleinMap_closedBall_origin {c R : ℝ} (hc : c < 0) (hR : 0 ≤ R) :
    hyperbolicKleinMap '' Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace n c) R =
      Metric.closedBall (0 : E) (Real.tanh (Real.sqrt (-c) * R)) := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have htanh_nn := tanh_nonneg_of_nonneg (mul_nonneg hk.le hR)
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hd : dist p HyperbolicSpace.origin ≤ R := mem_closedBall.mp hp
    have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc p HyperbolicSpace.origin
    rw [HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply,
      inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh
    have htp : 0 < (p.toHyperboloid : M).1 := by
      rw [HyperbolicSpace.toHyperboloid_def]; exact p.val.time_pos
    have hsq := p.val.time_sq; rw [← HyperbolicSpace.toHyperboloid_def] at hsq
    have hnp2 : ‖(p.toHyperboloid : M).2‖ =
        Real.sinh (Real.sqrt (-c) * dist p HyperbolicSpace.origin) := by
      refine (sq_eq_sq₀ (norm_nonneg _)
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le dist_nonneg))).mp ?_
      rw [← hcosh] at hsq
      linarith [hsq, Real.cosh_sq_sub_sinh_sq (Real.sqrt (-c) * dist p HyperbolicSpace.origin)]
    have hnorm_p : ‖hyperbolicKleinMap p‖ =
        Real.tanh (Real.sqrt (-c) * dist p HyperbolicSpace.origin) := by
      rw [hyperbolicKleinMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htp.le),
        hnp2, ← hcosh, Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]
    rw [hnorm_p]; exact monotone_tanh (mul_le_mul_of_nonneg_left hd hk.le)
  · intro hy
    have hny : ‖y‖ ≤ Real.tanh (Real.sqrt (-c) * R) := mem_closedBall_zero_iff.mp hy
    have hny1 : ‖y‖ < 1 := hny.trans_lt (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    refine ⟨hyperbolicKleinInv c y, ?_, hyperbolicKleinMap_inv hny1⟩
    rw [mem_closedBall]
    have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc
      (hyperbolicKleinInv c y) HyperbolicSpace.origin
    rw [coe_toHyperboloid_hyperbolicKleinInv hny1, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hcosh
    have hcosh_le : (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ ≤ Real.cosh (Real.sqrt (-c) * R) := by
      rw [show Real.cosh (Real.sqrt (-c) * R) =
          (Real.sqrt (1 - Real.tanh (Real.sqrt (-c) * R) ^ 2))⁻¹ by
        rw [one_sub_tanh_sq, Real.sqrt_inv, Real.sqrt_sq (Real.cosh_pos _).le, inv_inv]]
      have h1t : 0 < 1 - Real.tanh (Real.sqrt (-c) * R) ^ 2 := by
        have := (abs_lt.mp (Real.abs_tanh_lt_one (Real.sqrt (-c) * R))).2; nlinarith [htanh_nn]
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y]))
        (Real.sqrt_pos.mpr h1t)).mpr (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y]))
    have hle := Real.cosh_le_cosh.mp (hcosh.trans_le hcosh_le)
    rw [abs_of_nonneg (mul_nonneg hk.le dist_nonneg), abs_of_nonneg (mul_nonneg hk.le hR)] at hle
    exact (mul_le_mul_iff_right₀ hk).mp hle

/-- Non-vacuity witness: for any closed geodesic disk `Metric.closedBall origin R` (`R > 0`) in
`HyperbolicSpace 2 (-1)`, the hyperbolic radial angle cosine equals `1` at every unit direction
`u ∈ S¹`. -/
theorem hyperbolicRadialCosAngle_closedBall_fin_two {R : ℝ} (hR : 0 < R)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    hyperbolicRadialCosAngle (-1 : ℝ)
      (Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R) u = 1 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have himg : hyperbolicKleinMap ''
      Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R =
      Metric.closedBall (0 : E₂) (Real.tanh R) := by
    simpa [neg_neg, Real.sqrt_one, one_mul] using
      hyperbolicKleinMap_closedBall_origin (n := 2) (by norm_num : (-1 : ℝ) < 0) hR.le
  set t := Real.tanh R
  have ht_pos : 0 < t := by
    rw [show t = Real.sinh R / Real.cosh R from Real.tanh_eq_sinh_div_cosh R]
    exact div_pos (Real.sinh_pos_iff.mpr hR) (Real.cosh_pos R)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [(abs_lt.mp (Real.abs_tanh_lt_one R)).2]
  have heq : Convex.radialExt (Metric.closedBall (0 : E₂) t) =ᶠ[𝓝 (u : E₂)] fun _ ↦ t := by
    filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere u)] with x hx
    rw [Convex.radialExt_def, Convex.radialFun_closedBall ht_pos.le
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])]
  have hderiv := (hasFDerivAt_const (𝕜 := ℝ) t (u : E₂)).congr_of_eventuallyEq heq
  have hd : DifferentiableAt ℝ (Convex.radialExt (hyperbolicKleinMap ''
      Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R)) (u : E₂) := by
    rw [himg]; exact hderiv.differentiableAt
  rw [hyperbolicRadialCosAngle_of_differentiableAt hd]
  simp only [himg, hderiv.fderiv, norm_zero, zero_pow two_ne_zero, add_zero,
    Convex.radialFun_closedBall ht_pos.le (norm_eq_of_mem_sphere u)]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le,
    div_self (mul_pos ht_pos (Real.sqrt_pos.mpr h1t)).ne']

/-- Non-vacuity witness: in `HyperbolicSpace 2 (-1)`, the `1`-dimensional Euclidean Hausdorff
measure of the boundary circle of `Metric.closedBall origin R` (`R > 0`) equals `2 π sinh R`,
matching the hyperbolic radial surface area formula. -/
theorem euclideanHausdorffMeasure_frontier_hyperbolic_closedBall_fin_two {R : ℝ} (hR : 0 < R) :
    (μHE[1] (frontier (Metric.closedBall
      (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R))).toReal =
      2 * Real.pi * Real.sinh R := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hc : (-1 : ℝ) < 0 := by norm_num
  set B := Metric.closedBall (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) R
  have harea := euclideanHausdorffMeasure_frontier_hyperbolic_eq_integral_radial
    (n := 2) le_rfl hc (isHyperbolicConvexBody_closedBall hc hR _)
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR))
  rw [show (2 - 1 : ℕ) = 1 from rfl] at harea; rw [harea]
  have himg : hyperbolicKleinMap '' B = Metric.closedBall (0 : E₂) (Real.tanh R) := by
    simpa [neg_neg, Real.sqrt_one, one_mul] using
      hyperbolicKleinMap_closedBall_origin (n := 2) hc hR.le
  have hfun : (fun u : Metric.sphere (0 : E₂) 1 ↦
      curvatureSine (-1 : ℝ) (hyperbolicRadialFun (-1 : ℝ) B u) ^ 1 /
        hyperbolicRadialCosAngle (-1 : ℝ) B u) = fun _ ↦ Real.sinh R := by
    ext u; have hrad : hyperbolicRadialFun (-1 : ℝ) B u = R := by
      rw [hyperbolicRadialFun_def, himg,
        Convex.radialFun_closedBall (tanh_nonneg_of_nonneg hR.le) (norm_eq_of_mem_sphere u),
        Real.artanh_tanh, neg_neg, Real.sqrt_one, div_one]
    rw [pow_one, hrad, hyperbolicRadialCosAngle_closedBall_fin_two hR u, div_one,
      curvatureSine_of_neg hc, neg_neg, Real.sqrt_one, one_mul, div_one]
  rw [hfun, integral_const, smul_eq_mul]
  have huniv : ((volume : Measure E₂).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      show (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi by
        norm_num [Real.Gamma_one], ENNReal.toReal_ofReal (by positivity)]
  change ((volume : Measure E₂).toSphere univ).toReal * Real.sinh R = 2 * Real.pi * Real.sinh R
  rw [huniv]

end SpaceForm
