module

public import PaperLib.Geometry.Metric.SpaceOfDirections

import PaperLib.Geometry.Metric.BusemannSpace

/-!
# $S$-Concave Geodesic Spaces and Angles Viewed from a Point

This module develops $S$-concave metric spaces (`Metric.IsSConcaveSpace`), the angle-comparison
error function (`Metric.sConcaveAngleError`), and angles viewed from a fixed point
(`Metric.HasAngleFromPoint`, `Metric.angleFromPoint`):

- Definition and basic properties of $S$-concavity (`Metric.IsSConcaveSpace`), monotonicity in
  $S$, isometry invariance, propagation from geodesic midpoints
  (`Metric.IsSConcaveSpace.of_midpoint`), the lower bound $1 \le S$ for nontrivial metric spaces
  (`Metric.one_le_of_isSConcaveSpace_of_nontrivial`), $\mathrm{CBB}(0)$ and inner-product space
  models ($S = 1$), the $\ell^4$ model (`Metric.isSConcaveSpace_three_piLpFour` and
  `Metric.PiLpFour.instIsSConcaveSpaceThreePiLpFour`, $S = 3$), and the
  negative witness `Metric.not_isSConcaveSpace_one_piLp_four_fin_two`.
- The $S$-concavity angle error function `Metric.sConcaveAngleError` and the half-angle cosine
  addition estimate `Metric.arccos_sub_le_arccos_add_arccos_one_sub`.
- Angles viewed from a fixed point `Metric.angleFromPoint`: existence
  (`Metric.hasAngleFromPoint_of_isSConcaveSpace`), almost comparison inequality
  (`Metric.comparisonAngle_le_angleFromPoint_add`) on the full domain $(0, L]$, first variation
  formula (`Metric.tendsto_dist_sub_div_eq_neg_cos_angleFromPoint`), sum of adjacent angles
  (`Metric.angleFromPoint_add_le_pi`), lower semicontinuity (`Metric.angleFromPoint_le_liminf`),
  and concrete non-symmetry and collinearity witnesses.

## Main declarations

- `Metric.IsSConcaveSpace`, `Metric.isSConcaveSpace_iff`,
  `Metric.IsSConcaveSpace.le_dist_sq_segment`, `Metric.IsSConcaveSpace.mono`,
  `Metric.IsSConcaveSpace.of_isometry`, `Metric.IsSConcaveSpace.of_isometryEquiv`,
  `Metric.IsSConcaveSpace.of_midpoint`, `Metric.one_le_of_isSConcaveSpace_of_nontrivial`:
  $S$-concave geodesic spaces and their midpoint characterization.
- `Metric.IsSConcaveSpace.of_isCBBZeroSpace`,
  `Metric.instIsSConcaveSpaceOneOfInnerProductSpace`,
  `Metric.isSConcaveSpace_three_piLpFour`, `Metric.PiLpFour.instIsSConcaveSpaceThreePiLpFour`,
  `Metric.not_isSConcaveSpace_one_piLp_four_fin_two`: canonical models and separation witness.
- `Metric.sConcaveAngleError`, `Metric.arccos_sub_le_arccos_add_arccos_one_sub`: angle error
  function and arccosine triangle estimate.
- `Metric.HasAngleFromPoint`, `Metric.angleFromPoint`, `Metric.antitoneOn_dist_sq_sub_div_sub`,
  `Metric.hasAngleFromPoint_of_isSConcaveSpace`, `Metric.tendsto_comparisonAngle_angleFromPoint`,
  `Metric.comparisonAngle_le_angleFromPoint_add`,
  `Metric.tendsto_dist_sub_div_eq_neg_cos_angleFromPoint`, `Metric.angleFromPoint_add_le_pi`,
  `Metric.angleFromPoint_le_liminf`, `Metric.angleFromPoint_piLp_four_fin_two_non_symm`,
  `Metric.angleFromPoint_real_collinear`: angles viewed from a fixed point and their basic calculus.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Metric

/-! ### $S$-Concave Geodesic Spaces -/

/-- A geodesic pseudometric space $(X, d)$ is *$S$-concave* if along every constant-speed minimizing
geodesic segment $\gamma : [0, 1] \to X$ from $x$ to $y$ and every basepoint $p \in X$,
$(1 - t) d(p, x)^2 + t d(p, y)^2 - S t(1 - t) d(x, y)^2 \le d(p, \gamma(t))^2$ for all
$t \in [0, 1]$. -/
class IsSConcaveSpace (S : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Point-on-side $S$-concavity inequality along a constant-speed minimizing geodesic segment. -/
  le_dist_sq : ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
    ∀ (p : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - S * t * (1 - t) * dist x y ^ 2 ≤
        dist p (γ t) ^ 2

section SConcaveBasic

variable {S S₁ S₂ : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- Unfolding characterization of `Metric.IsSConcaveSpace`. -/
theorem isSConcaveSpace_iff :
    IsSConcaveSpace S X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
          ∀ (p : X) ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
            (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - S * t * (1 - t) * dist x y ^ 2 ≤
              dist p (γ t) ^ 2 :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.le_dist_sq⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- Point-on-side $S$-concavity comparison along a minimizing geodesic segment. -/
theorem IsSConcaveSpace.le_dist_sq_segment
    [IsSConcaveSpace S X] {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    (p : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - S * t * (1 - t) * dist x y ^ 2 ≤
      dist p (γ t) ^ 2 :=
  IsSConcaveSpace.le_dist_sq hγ p ht

/-- Monotonicity of $S$-concavity in the constant $S$: if $S_1 \le S_2$, every $S_1$-concave
space is $S_2$-concave. -/
theorem IsSConcaveSpace.mono [IsSConcaveSpace S₁ X] (hS : S₁ ≤ S₂) : IsSConcaveSpace S₂ X where
  toIsGeodesicSpace := inferInstance
  le_dist_sq γ x y hγ p t ht := by
    have h := IsSConcaveSpace.le_dist_sq_segment (S := S₁) hγ p ht
    have hcoeff : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hS hcoeff]

/-- A geodesic space embedding isometrically into an $S$-concave space is $S$-concave. -/
theorem IsSConcaveSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [IsSConcaveSpace S X] {f : Y → X} (hf : Isometry f) :
    IsSConcaveSpace S Y where
  toIsGeodesicSpace := inferInstance
  le_dist_sq _ _ _ hγ p t ht := by
    simpa only [Function.comp_apply, hf.dist_eq] using
      IsSConcaveSpace.le_dist_sq_segment (S := S) (hγ.comp_isometry hf) (f p) ht

/-- A space isometrically equivalent to an $S$-concave space is $S$-concave. -/
theorem IsSConcaveSpace.of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    [IsSConcaveSpace S X] (e : X ≃ᵢ Y) : IsSConcaveSpace S Y :=
  let _ := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  IsSConcaveSpace.of_isometry e.symm.isometry

/-- Along any geodesic segment $\gamma$ from $x$ to $y$ in a geodesic space satisfying midpoint
$S$-concavity, the function $t \mapsto d(p, \gamma(t))^2 - S \, d(x, y)^2 t^2$ is concave on
$[0, 1]$, yielding `Metric.IsSConcaveSpace S X`. -/
theorem IsSConcaveSpace.of_midpoint [TauCeti.IsGeodesicSpace X]
    (h : ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y →
      ∀ p : X, (dist p x ^ 2 + dist p y ^ 2) / 2 - S / 4 * dist x y ^ 2 ≤
        dist p (γ (1 / 2)) ^ 2) :
    IsSConcaveSpace S X where
  toIsGeodesicSpace := inferInstance
  le_dist_sq γ x y hγ p t ht := by
    have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
        (fun u ↦ dist p (γ u) ^ 2 - S * dist x y ^ 2 * u ^ 2) := by
      rw [← neg_convexOn_iff]
      have hcont : ContinuousOn (fun u ↦ dist p (γ u)) (Icc 0 1) :=
        (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
      refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1)
        ((hcont.pow 2).sub (by fun_prop)).neg.upperSemicontinuousOn
        fun s hs u hu ↦ ?_
      have hm : midpoint ℝ s u = (s + u) / 2 := by
        rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
      have hline : AffineMap.lineMap s u (1 / 2 : ℝ) = (s + u) / 2 := by
        rw [AffineMap.lineMap_apply_ring']; ring
      have hmid := h (hγ.comp_lineMap hs hu) p
      rw [hγ.dist_eq s hs u hu, mul_pow, sq_abs, hline] at hmid
      simp only [Pi.neg_apply, hm]
      linarith
    have hc := hconc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, one_pow, hγ.source, hγ.target] at hc
    linarith

/-- Metric-midpoint criterion for $S$-concavity: a geodesic space satisfying the midpoint
$S$-concavity inequality at every metric midpoint is $S$-concave. -/
theorem IsSConcaveSpace.of_dist_eq_half [TauCeti.IsGeodesicSpace X]
    (h : ∀ ⦃x y m : X⦄, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
      ∀ p : X, (dist p x ^ 2 + dist p y ^ 2) / 2 - S / 4 * dist x y ^ 2 ≤ dist p m ^ 2) :
    IsSConcaveSpace S X :=
  IsSConcaveSpace.of_midpoint fun _ x y hγ p ↦ by
    have hm₁ := hγ.dist_apply_apply_midpoint
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hm₂ := hγ.dist_apply_midpoint_apply
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hmid : midpoint ℝ (0 : ℝ) 1 = 1 / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; norm_num
    rw [hγ.source, hγ.target, hmid] at hm₁ hm₂
    exact h hm₁ hm₂ p

end SConcaveBasic

/-- Any nontrivial $S$-concave metric space satisfies $1 \le S$. -/
theorem one_le_of_isSConcaveSpace_of_nontrivial {S : ℝ} {X : Type*} [MetricSpace X]
    [Nontrivial X] [IsSConcaveSpace S X] : 1 ≤ S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hmid := IsSConcaveSpace.le_dist_sq_segment (S := S) hγ (γ (1 / 2)) (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hd : 0 < dist x y := dist_pos.2 hxy
  have hx : dist (γ (1 / 2)) x = dist x y / 2 := by
    rw [dist_comm, hγ.dist_source_apply ⟨by norm_num, by norm_num⟩]; ring
  have hy : dist (γ (1 / 2)) y = dist x y / 2 := by
    rw [hγ.dist_apply_target ⟨by norm_num, by norm_num⟩]; ring
  rw [dist_self, hx, hy] at hmid
  have hnonpos : (1 - S) * (dist x y ^ 2 / 4) ≤ 0 := by linarith
  have hpos : 0 < dist x y ^ 2 / 4 := by positivity
  linarith [nonpos_of_mul_nonpos_left hnonpos hpos]

/-! ### Canonical Models and Negative Witness -/

/-- Every $\mathrm{CBB}(0)$ space is $1$-concave. -/
theorem IsSConcaveSpace.of_isCBBZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCBBZeroSpace X] : IsSConcaveSpace 1 X where
  toIsGeodesicSpace := inferInstance
  le_dist_sq _ _ _ hγ p _ ht := by
    simpa only [one_mul] using hγ.le_dist_sq p ht

/-- Every real inner product space is $1$-concave. -/
instance instIsSConcaveSpaceOneOfInnerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsSConcaveSpace 1 E :=
  IsSConcaveSpace.of_isCBBZeroSpace

namespace PiLpFour

/-- Canonical `Fact ((1 : ℝ≥0∞) ≤ 4)` scoped to `Metric.PiLpFour`, enabling normed/metric
instances on `PiLp 4` without registering a global `Fact` instance. -/
scoped instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

end PiLpFour

section PiLpFourModels

open scoped Metric.PiLpFour

private lemma piLp_four_norm_sq_eq_sqrt_sum {ι : Type*} [Fintype ι]
    (u : PiLp 4 (fun _ : ι ↦ ℝ)) :
    ‖u‖ ^ 2 = Real.sqrt (∑ i : ι, (u i) ^ 4) := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [PiLp.norm_eq_sum (by simp), h4, one_div]
  have hpow : ∀ i : ι, ‖u i‖ ^ (4 : ℝ) = (u i) ^ 4 := fun i ↦ by
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |u i| ^ 4 = (|u i| ^ 2) ^ 2 by ring, sq_abs]; ring
  simp_rw [hpow]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (4 : ℝ)⁻¹ * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- Every finite-dimensional $\ell^4$ space `PiLp 4 (fun _ : ι ↦ ℝ)` is $3$-concave. -/
theorem isSConcaveSpace_three_piLpFour (ι : Type*) [Fintype ι] :
    IsSConcaveSpace 3 (PiLp 4 (fun _ : ι ↦ ℝ)) := by
  let _ : StrictConvexSpace ℝ (PiLp 4 (fun _ : ι ↦ ℝ)) :=
    PiLp.strictConvexSpace (ι := ι) (E := ℝ) (p := 4) (by norm_num) (by norm_num)
  refine IsSConcaveSpace.of_midpoint fun γ x y hγ p ↦ ?_
  have hmid_pt : γ (1 / 2) = midpoint ℝ x y := by
    rw [hγ.eq_lineMap ⟨by norm_num, by norm_num⟩, AffineMap.lineMap_apply_module',
      midpoint_eq_smul_add]
    simp only [invOf_eq_inv, one_div]
    module
  rw [hmid_pt, dist_eq_norm' p x, dist_eq_norm' p y, dist_eq_norm' p (midpoint ℝ x y),
    dist_eq_norm x y]
  set u : PiLp 4 (fun _ : ι ↦ ℝ) := x - p
  set v : PiLp 4 (fun _ : ι ↦ ℝ) := y - p
  set m : PiLp 4 (fun _ : ι ↦ ℝ) := (1 / 2 : ℝ) • (u + v)
  set d : PiLp 4 (fun _ : ι ↦ ℝ) := (1 / 2 : ℝ) • (u - v)
  have hm_eq : midpoint ℝ x y - p = m := by
    simp only [m, u, v, midpoint_eq_smul_add, invOf_eq_inv, one_div]
    module
  have hd_eq : x - y = (2 : ℝ) • d := by
    simp only [d, u, v]
    module
  rw [hm_eq, hd_eq, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  set A : ℝ := ∑ i : ι, (m i) ^ 4
  set B : ℝ := ∑ i : ι, (m i) ^ 2 * (d i) ^ 2
  set C : ℝ := ∑ i : ι, (d i) ^ 4
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB : B ≤ Real.sqrt A * Real.sqrt C := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ (m i) ^ 2) (fun i ↦ (d i) ^ 2)
    have hcs' : B ^ 2 ≤ A * C := by
      simpa only [A, B, C, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 by intro r; ring] using hcs
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs'
  have hu_sq : (‖u‖ ^ 2) ^ 2 = ∑ i : ι, (m i + d i) ^ 4 := by
    rw [piLp_four_norm_sq_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : u i = m i + d i := by
      simp only [m, d, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hi]
  have hv_sq : (‖v‖ ^ 2) ^ 2 = ∑ i : ι, (m i - d i) ^ 4 := by
    rw [piLp_four_norm_sq_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : v i = m i - d i := by
      simp only [m, d, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hi]
  have hsum4 : (‖u‖ ^ 2) ^ 2 + (‖v‖ ^ 2) ^ 2 = 2 * A + 12 * B + 2 * C := by
    rw [hu_sq, hv_sq, ← Finset.sum_add_distrib]
    have hpt : ∀ i : ι, (m i + d i) ^ 4 + (m i - d i) ^ 4 =
        2 * (m i) ^ 4 + 12 * ((m i) ^ 2 * (d i) ^ 2) + 2 * (d i) ^ 4 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [A, B, C]
  have hamgm : (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ 2 * ((‖u‖ ^ 2) ^ 2 + (‖v‖ ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]
  have hm_sq : ‖m‖ ^ 2 = Real.sqrt A := piLp_four_norm_sq_eq_sqrt_sum m
  have hd_sq : ‖d‖ ^ 2 = Real.sqrt C := piLp_four_norm_sq_eq_sqrt_sum d
  have hsq_le : (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ (2 * ‖m‖ ^ 2 + 6 * ‖d‖ ^ 2) ^ 2 := by
    rw [hm_sq, hd_sq]
    have hring : (2 * Real.sqrt A + 6 * Real.sqrt C) ^ 2 =
        4 * (Real.sqrt A) ^ 2 + 24 * (Real.sqrt A * Real.sqrt C) + 36 * (Real.sqrt C) ^ 2 := by
      ring
    rw [hring, Real.sq_sqrt hA, Real.sq_sqrt hC]
    linarith [hsum4, hamgm, hB, hC]
  have hlin : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 6 * ‖d‖ ^ 2 := by
    have h0 : 0 ≤ 2 * ‖m‖ ^ 2 + 6 * ‖d‖ ^ 2 := by positivity
    nlinarith [sq_nonneg (‖u‖ ^ 2 + ‖v‖ ^ 2 - (2 * ‖m‖ ^ 2 + 6 * ‖d‖ ^ 2)),
      show 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 by positivity, h0]
  linarith

namespace PiLpFour

/-- Scoped $3$-concavity instance on finite-dimensional $\ell^4$ spaces. -/
scoped instance instIsSConcaveSpaceThreePiLpFour (ι : Type*) [Fintype ι] :
    IsSConcaveSpace 3 (PiLp 4 (fun _ : ι ↦ ℝ)) :=
  isSConcaveSpace_three_piLpFour ι

end PiLpFour

/-- Negative witness: `PiLp 4 (fun _ : Fin 2 ↦ ℝ)` is not $1$-concave (tested on
$p = (0, 0)$, $x = (1, 3/2)$, $y = (1, 1/2)$). -/
theorem not_isSConcaveSpace_one_piLp_four_fin_two :
    ¬ IsSConcaveSpace 1 (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) := by
  intro h1
  set E := PiLp 4 (fun _ : Fin 2 ↦ ℝ)
  let p : E := WithLp.toLp 4 ![0, 0]
  let x : E := WithLp.toLp 4 ![1, 3 / 2]
  let y : E := WithLp.toLp 4 ![1, 1 / 2]
  let γ : ℝ → E := AffineMap.lineMap x y
  have hγ : TauCeti.IsGeodesicSegment γ x y := TauCeti.isGeodesicSegment_lineMap x y
  have hcmp :=
    IsSConcaveSpace.le_dist_sq_segment (S := 1) hγ p (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : γ (1 / 2) = WithLp.toLp 4 ![1, 1] := by
    ext i
    fin_cases i
    · change (1 / 2 : ℝ) * (1 - 1) + 1 = 1; norm_num
    · change (1 / 2 : ℝ) * (1 / 2 - 3 / 2) + 3 / 2 = 1; norm_num
  have hpx : dist p x ^ 2 = Real.sqrt 97 / 4 := by
    rw [dist_eq_norm' p x, piLp_four_norm_sq_eq_sqrt_sum]
    have hs : (∑ i : Fin 2, ((x - p) i) ^ 4) = 97 / 16 := by
      rw [Fin.sum_univ_two]
      change (1 - 0 : ℝ) ^ 4 + (3 / 2 - 0 : ℝ) ^ 4 = 97 / 16
      norm_num
    rw [hs, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpy : dist p y ^ 2 = Real.sqrt 17 / 4 := by
    rw [dist_eq_norm' p y, piLp_four_norm_sq_eq_sqrt_sum]
    have hs : (∑ i : Fin 2, ((y - p) i) ^ 4) = 17 / 16 := by
      rw [Fin.sum_univ_two]
      change (1 - 0 : ℝ) ^ 4 + (1 / 2 - 0 : ℝ) ^ 4 = 17 / 16
      norm_num
    rw [hs, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpm : dist p (γ (1 / 2)) ^ 2 = Real.sqrt 2 := by
    rw [hmid, dist_eq_norm' p _, piLp_four_norm_sq_eq_sqrt_sum]
    have hs : (∑ i : Fin 2, ((WithLp.toLp 4 ![1, 1] - p : E) i) ^ 4) = 2 := by
      rw [Fin.sum_univ_two]
      change (1 - 0 : ℝ) ^ 4 + (1 - 0 : ℝ) ^ 4 = 2
      norm_num
    rw [hs]
  have hxy : dist x y ^ 2 = 1 := by
    rw [dist_eq_norm x y, piLp_four_norm_sq_eq_sqrt_sum]
    have hs : (∑ i : Fin 2, ((x - y) i) ^ 4) = 1 := by
      rw [Fin.sum_univ_two]
      change (1 - 1 : ℝ) ^ 4 + (3 / 2 - 1 / 2 : ℝ) ^ 4 = 1
      norm_num
    rw [hs, Real.sqrt_one]
  rw [hpx, hpy, hpm, hxy] at hcmp
  have h97 : (9.84 : ℝ) < Real.sqrt 97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h17 : (4.12 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 1.42 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  linarith

end PiLpFourModels

/-! ### Error Function and Half-Angle Arccosine Estimate -/

/-- The $S$-concavity angle-comparison error function
$\delta_S(t; r) = \arccos(1 - (S - 1) t / (2 r))$. -/
noncomputable def sConcaveAngleError (S t r : ℝ) : ℝ :=
  Real.arccos (1 - (S - 1) * t / (2 * r))

lemma sConcaveAngleError_def (S t r : ℝ) :
    sConcaveAngleError S t r = Real.arccos (1 - (S - 1) * t / (2 * r)) :=
  rfl

lemma sConcaveAngleError_nonneg (S t r : ℝ) : 0 ≤ sConcaveAngleError S t r :=
  Real.arccos_nonneg _

lemma sConcaveAngleError_le_pi (S t r : ℝ) : sConcaveAngleError S t r ≤ Real.pi :=
  Real.arccos_le_pi _

lemma sConcaveAngleError_mem_Icc (S t r : ℝ) :
    sConcaveAngleError S t r ∈ Icc 0 Real.pi :=
  ⟨sConcaveAngleError_nonneg S t r, sConcaveAngleError_le_pi S t r⟩

@[simp, grind =]
lemma sConcaveAngleError_one_left (t r : ℝ) : sConcaveAngleError 1 t r = 0 := by
  simp [sConcaveAngleError_def]

@[simp, grind =]
lemma sConcaveAngleError_zero (S r : ℝ) : sConcaveAngleError S 0 r = 0 := by
  simp [sConcaveAngleError_def]

/-- Monotonicity of `Metric.sConcaveAngleError` in the step length $t$ for $1 \le S$ and
$0 < r$. -/
lemma sConcaveAngleError_mono_left {S t₁ t₂ r : ℝ} (hS : 1 ≤ S) (hr : 0 < r) (ht : t₁ ≤ t₂) :
    sConcaveAngleError S t₁ r ≤ sConcaveAngleError S t₂ r := by
  rw [sConcaveAngleError_def, sConcaveAngleError_def]
  refine Real.arccos_le_arccos (sub_le_sub_left ?_ 1)
  have hfac : 0 ≤ (S - 1) / (2 * r) := div_nonneg (sub_nonneg.2 hS) (by positivity)
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left ht hfac

/-- Antitonicity of `Metric.sConcaveAngleError` in the base distance $r > 0$ for $1 \le S$ and
$0 \le t$. -/
lemma sConcaveAngleError_anti_right {S t r₁ r₂ : ℝ} (hS : 1 ≤ S) (ht : 0 ≤ t) (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) :
    sConcaveAngleError S t r₂ ≤ sConcaveAngleError S t r₁ := by
  rw [sConcaveAngleError_def, sConcaveAngleError_def]
  refine Real.arccos_le_arccos (sub_le_sub_left ?_ 1)
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.2 hS) ht) (by positivity)
    (by linarith)

/-- Monotonicity of `Metric.sConcaveAngleError` in the concavity constant $S$ for $0 \le t$ and
$0 < r$. -/
lemma sConcaveAngleError_mono_S {S₁ S₂ t r : ℝ} (hS : S₁ ≤ S₂) (ht : 0 ≤ t) (hr : 0 < r) :
    sConcaveAngleError S₁ t r ≤ sConcaveAngleError S₂ t r := by
  rw [sConcaveAngleError_def, sConcaveAngleError_def]
  refine Real.arccos_le_arccos (sub_le_sub_left ?_ 1)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hS 1) ht)
    (by positivity)

/-- As $t \to 0$, `Metric.sConcaveAngleError S t r` converges to $0$. -/
lemma tendsto_sConcaveAngleError_zero (S r : ℝ) :
    Tendsto (fun t ↦ sConcaveAngleError S t r) (𝓝 0) (𝓝 0) := by
  have hlin : Tendsto (fun t ↦ 1 - (S - 1) * t / (2 * r)) (𝓝 0) (𝓝 1) := by
    simpa only [mul_zero, zero_div, sub_zero] using
      (Continuous.tendsto (f := fun t : ℝ ↦ 1 - (S - 1) * t / (2 * r)) (by fun_prop) 0)
  have hcomp : Tendsto (Real.arccos ∘ fun t ↦ 1 - (S - 1) * t / (2 * r)) (𝓝 0)
      (𝓝 (Real.arccos 1)) :=
    Real.continuous_arccos.continuousAt.tendsto.comp hlin
  simpa only [Function.comp_def, sConcaveAngleError_def, Real.arccos_one] using hcomp

/-- Half-angle trigonometric arccosine triangle estimate: for $L \in [-1, 1]$ and
$\varepsilon \ge 0$, $\arccos(L - \varepsilon) \le \arccos L + \arccos(1 - \varepsilon)$. -/
theorem arccos_sub_le_arccos_add_arccos_one_sub {L ε : ℝ} (hL : L ∈ Icc (-1 : ℝ) 1)
    (hε : 0 ≤ ε) :
    Real.arccos (L - ε) ≤ Real.arccos L + Real.arccos (1 - ε) := by
  rcases lt_or_ge (L - ε) (-1) with hlt | hge
  · have hpi : Real.arccos (L - ε) = Real.pi := Real.arccos_of_le_neg_one hlt.le
    have harc : Real.arccos (-L) ≤ Real.arccos (1 - ε) :=
      Real.arccos_le_arccos (by linarith)
    rw [Real.arccos_neg] at harc
    linarith
  rcases lt_or_ge 2 ε with h2 | h2
  · have hpi : Real.arccos (1 - ε) = Real.pi := Real.arccos_of_le_neg_one (by linarith)
    linarith [Real.arccos_le_pi (L - ε), Real.arccos_nonneg L]
  set α := Real.arccos L
  set β := Real.arccos (1 - ε)
  have hα : α ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hβ : β ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rcases le_or_gt Real.pi (α + β) with hsum | hsum
  · exact (Real.arccos_le_pi _).trans hsum
  have hcosα : Real.cos α = L := Real.cos_arccos hL.1 hL.2
  have hcosβ : Real.cos β = 1 - ε := Real.cos_arccos (by linarith) (by linarith)
  have hsα_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
  have hsβ_nn : 0 ≤ Real.sin (β / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hβ.1], by linarith [hβ.2, Real.pi_pos]⟩
  have hcsum_nn : 0 ≤ Real.cos ((α + β) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, hβ.1, Real.pi_pos], by linarith [hsum]⟩
  have hhalf_α : α = 2 * (α / 2) := by ring
  have hhalf_β : β = 2 * (β / 2) := by ring
  have hdiff : Real.cos (α + β) ≤ L - ε := by
    have hε_eq : ε = 1 - Real.cos β := by linarith
    rw [← hcosα, hε_eq, Real.cos_add]
    have hid :
        (Real.cos α - (1 - Real.cos β)) - (Real.cos α * Real.cos β - Real.sin α * Real.sin β) =
          4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.cos ((α + β) / 2) := by
      have h1 : Real.cos (α / 2) ^ 2 = 1 - Real.sin (α / 2) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (α / 2)]
      have h2 : Real.cos (β / 2) ^ 2 = 1 - Real.sin (β / 2) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (β / 2)]
      rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.cos_add]
      nth_rw 1 2 3 [hhalf_α]
      nth_rw 1 2 3 [hhalf_β]
      rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul, h1, h2]
      ring
    have hnn : 0 ≤ 4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.cos ((α + β) / 2) := by
      positivity
    linarith
  have hLe_mem : L - ε ∈ Icc (-1 : ℝ) 1 := ⟨hge, by linarith [hL.2]⟩
  have harc_mem : Real.arccos (L - ε) ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_le : Real.cos (α + β) ≤ Real.cos (Real.arccos (L - ε)) := by
    rwa [Real.cos_arccos hLe_mem.1 hLe_mem.2]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨add_nonneg hα.1 hβ.1, hsum.le⟩ harc_mem).1 hcos_le

/-! ### Angles Viewed from a Fixed Point -/

section AngleFromPointDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Existence predicate for the angle viewed from $p$ at $x$ along a unit-speed geodesic germ
$\gamma$ based at $x$, testing convergence of the comparison angle $\tilde{\angle}_x(p, \gamma(t))$
at vertex $x$. -/
def HasAngleFromPoint (p x : X) (γ : UnitGeodesicGerm X x) : Prop :=
  ∃ θ : ℝ, Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 θ)

lemma hasAngleFromPoint_def (p x : X) (γ : UnitGeodesicGerm X x) :
    HasAngleFromPoint p x γ =
      ∃ θ : ℝ, Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 θ) :=
  rfl

@[simp, grind =]
lemma hasAngleFromPoint_iff {p x : X} {γ : UnitGeodesicGerm X x} :
    HasAngleFromPoint p x γ ↔
      ∃ θ : ℝ, Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 θ) :=
  Iff.rfl

/-- The angle $\angle px\gamma$ viewed from $p$ at $x$ along a unit-speed geodesic germ $\gamma$
based at $x$, defined as $\lim_{t \to 0^+} \tilde{\angle}_x(p, \gamma(t))$. -/
noncomputable def angleFromPoint (p x : X) (γ : UnitGeodesicGerm X x) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ comparisonAngle x p (γ t))

lemma angleFromPoint_def (p x : X) (γ : UnitGeodesicGerm X x) :
    angleFromPoint p x γ = limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ comparisonAngle x p (γ t)) :=
  rfl

lemma angleFromPoint_eq_of_tendsto {p x : X} {γ : UnitGeodesicGerm X x} {θ : ℝ}
    (hθ : Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 θ)) :
    angleFromPoint p x γ = θ := by
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  rw [angleFromPoint_def, hθ.limUnder_eq]

lemma HasAngleFromPoint.tendsto_angleFromPoint {p x : X} {γ : UnitGeodesicGerm X x}
    (h : HasAngleFromPoint p x γ) :
    Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 (angleFromPoint p x γ)) := by
  obtain ⟨θ, hθ⟩ := h
  rwa [angleFromPoint_eq_of_tendsto hθ]

lemma HasAngleFromPoint.angleFromPoint_mem_Icc {p x : X} {γ : UnitGeodesicGerm X x}
    (h : HasAngleFromPoint p x γ) : angleFromPoint p x γ ∈ Icc 0 Real.pi := by
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact isClosed_Icc.mem_of_tendsto h.tendsto_angleFromPoint
    (Eventually.of_forall fun _ ↦ comparisonAngle_mem_Icc _ _ _)

lemma HasAngleFromPoint.angleFromPoint_nonneg {p x : X} {γ : UnitGeodesicGerm X x}
    (h : HasAngleFromPoint p x γ) : 0 ≤ angleFromPoint p x γ :=
  h.angleFromPoint_mem_Icc.1

lemma HasAngleFromPoint.angleFromPoint_le_pi {p x : X} {γ : UnitGeodesicGerm X x}
    (h : HasAngleFromPoint p x γ) : angleFromPoint p x γ ≤ Real.pi :=
  h.angleFromPoint_mem_Icc.2

/-- Local germ invariance: if two unit-speed geodesic germs at $x$ agree eventually as $t \to 0^+$,
then their angles viewed from $p$ agree. -/
lemma angleFromPoint_eq_of_eventuallyEq {p x : X} {γ₁ γ₂ : UnitGeodesicGerm X x}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₁ t = γ₂ t) :
    angleFromPoint p x γ₁ = angleFromPoint p x γ₂ := by
  rw [angleFromPoint_def, angleFromPoint_def]
  change lim ((𝓝[>] (0 : ℝ)).map _) = lim ((𝓝[>] (0 : ℝ)).map _)
  congr 1
  exact Filter.map_congr (h.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Isometries preserve `Metric.HasAngleFromPoint`. -/
theorem hasAngleFromPoint_comp_iff_of_isometry {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (p x : X) (γ : UnitGeodesicGerm X x) :
    HasAngleFromPoint (f p) (f x) (γ.compIsometry hf) ↔ HasAngleFromPoint p x γ := by
  simp only [hasAngleFromPoint_iff, UnitGeodesicGerm.compIsometry_apply, hf.comparisonAngle_eq]

/-- Isometries preserve `Metric.angleFromPoint`. -/
theorem angleFromPoint_comp_eq_of_isometry {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (p x : X) (γ : UnitGeodesicGerm X x) :
    angleFromPoint (f p) (f x) (γ.compIsometry hf) = angleFromPoint p x γ := by
  simp only [angleFromPoint_def, UnitGeodesicGerm.compIsometry_apply, hf.comparisonAngle_eq]

end AngleFromPointDefs

section AngleFromPointSConcave

private lemma toIsGeodesicSegment_mul {X : Type*} [PseudoMetricSpace X] {x : X}
    (γ : UnitGeodesicGerm X x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) γ.len) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (u * t)) x (γ t) where
  source := by rw [zero_mul, γ.apply_zero]
  target := by rw [one_mul]
  dist_eq u hu v hv := by
    have huI : u * t ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩
    have hvI : v * t ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg hv.1 ht.1, (mul_le_of_le_one_left ht.1 hv.2).trans ht.2⟩
    rw [γ.dist_apply huI hvI, γ.dist_zero_apply ht, ← sub_mul, abs_mul, abs_of_nonneg ht.1]

/-- Monotonicity slope along a unit-speed geodesic germ in an $S$-concave space:
$t \mapsto (d(p, \gamma(t))^2 - d(p, x)^2) / t - S t$ is antitone on $(0, \gamma.\mathrm{len}]$. -/
theorem antitoneOn_dist_sq_sub_div_sub {S : ℝ} {X : Type*} [PseudoMetricSpace X]
    [IsSConcaveSpace S X] (p : X) {x : X} (γ : UnitGeodesicGerm X x) :
    AntitoneOn (fun t : ℝ ↦ (dist p (γ t) ^ 2 - dist p x ^ 2) / t - S * t)
      (Ioc (0 : ℝ) γ.len) := by
  intro s hs t ht hst
  have hs_pos : 0 < s := hs.1
  have ht_pos : 0 < t := ht.1
  have htI : t ∈ Icc (0 : ℝ) γ.len := Ioc_subset_Icc_self ht
  have hseg := toIsGeodesicSegment_mul γ htI
  set u := s / t
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs_pos.le ht_pos.le, (div_le_one ht_pos).2 hst⟩
  have hus : u * t = s := div_mul_cancel₀ s ht_pos.ne'
  have hsc := IsSConcaveSpace.le_dist_sq_segment (S := S) hseg p huI
  rw [hus, γ.dist_zero_apply htI] at hsc
  have hdiv :
      ((1 - u) * dist p x ^ 2 + u * dist p (γ t) ^ 2 - S * u * (1 - u) * t ^ 2 - dist p x ^ 2) /
        s ≤ (dist p (γ s) ^ 2 - dist p x ^ 2) / s :=
    div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hlhs :
      ((1 - u) * dist p x ^ 2 + u * dist p (γ t) ^ 2 - S * u * (1 - u) * t ^ 2 - dist p x ^ 2) /
        s = (dist p (γ t) ^ 2 - dist p x ^ 2) / t - S * (t - s) := by
    simp only [u]
    field_simp [hs_pos.ne', ht_pos.ne']
    ring
  rw [hlhs] at hdiv
  linarith

private lemma tendsto_comparisonCos_of_isSConcaveSpace {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    ∃ L ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun t ↦ comparisonCos x p (γ t)) (𝓝[>] 0) (𝓝 L) ∧
        ∀ t ∈ Ioc (0 : ℝ) γ.len,
          L - (S - 1) * t / (2 * dist p x) ≤ comparisonCos x p (γ t) := by
  set φ : ℝ → ℝ := fun t ↦ (dist p (γ t) ^ 2 - dist p x ^ 2) / t - S * t
  have hanti : AntitoneOn φ (Ioc (0 : ℝ) γ.len) := antitoneOn_dist_sq_sub_div_sub p γ
  have hbdd : BddAbove (φ '' Ioc (0 : ℝ) γ.len) := by
    refine ⟨2 * dist p x + (1 + |S|) * γ.len, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) γ.len := Ioc_subset_Icc_self ht
    have htri : dist p (γ t) ≤ dist p x + t := by
      simpa only [γ.dist_zero_apply htI] using dist_triangle p x (γ t)
    have hsub : dist p (γ t) - dist p x ≤ t := by linarith
    have hsum : dist p (γ t) + dist p x ≤ 2 * dist p x + t := by linarith
    have hnum : dist p (γ t) ^ 2 - dist p x ^ 2 ≤ t * (2 * dist p x + t) := by
      have hpos : 0 ≤ dist p (γ t) + dist p x := by positivity
      calc
        dist p (γ t) ^ 2 - dist p x ^ 2
            = (dist p (γ t) - dist p x) * (dist p (γ t) + dist p x) := by ring
        _ ≤ t * (dist p (γ t) + dist p x) := mul_le_mul_of_nonneg_right hsub hpos
        _ ≤ t * (2 * dist p x + t) := mul_le_mul_of_nonneg_left hsum ht.1.le
    have hdiv : (dist p (γ t) ^ 2 - dist p x ^ 2) / t ≤ 2 * dist p x + t := by
      rw [div_le_iff₀ ht.1]; linarith
    have hst : -S * t ≤ |S| * γ.len := by
      calc
        -S * t ≤ |S| * t := mul_le_mul_of_nonneg_right (neg_le_abs S) ht.1.le
        _ ≤ |S| * γ.len := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg S)
    dsimp only [φ]
    linarith [ht.2]
  set M := sSup (φ '' Ioc (0 : ℝ) γ.len)
  have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 M) := by
    have hne : (φ '' Ioc (0 : ℝ) γ.len).Nonempty := ⟨φ γ.len, γ.len, ⟨γ.len_pos, le_rfl⟩, rfl⟩
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [mem_of_superset (Ioo_mem_nhdsGT ht₀.1) Ioo_subset_Ioc_self] with t ht
      have ht_mem : t ∈ Ioc (0 : ℝ) γ.len := ⟨ht.1, ht.2.trans ht₀.2⟩
      exact hlt.trans_le (hanti ht_mem ht₀ ht.2)
    · filter_upwards [mem_of_superset (Ioo_mem_nhdsGT γ.len_pos) Ioo_subset_Ioc_self] with t ht
      exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb
  have hr : 0 < dist p x := dist_pos.2 hp
  set L := -M / (2 * dist p x)
  have hcos_eq : ∀ t ∈ Ioc (0 : ℝ) γ.len,
      comparisonCos x p (γ t) = (-φ t - (S - 1) * t) / (2 * dist p x) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) γ.len := Ioc_subset_Icc_self ht
    rw [comparisonCos_def, dist_comm x p, γ.dist_zero_apply htI]
    simp only [φ]
    field_simp [ht.1.ne', hr.ne']
    ring
  have hcos_lim : Tendsto (fun t ↦ comparisonCos x p (γ t)) (𝓝[>] 0) (𝓝 L) := by
    have haux : Tendsto (fun t ↦ (-φ t - (S - 1) * t) / (2 * dist p x)) (𝓝[>] 0) (𝓝 L) := by
      have ht0 : Tendsto (fun t : ℝ ↦ (S - 1) * t) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          (Continuous.tendsto (f := fun t : ℝ ↦ (S - 1) * t) (by fun_prop) 0).mono_left
            nhdsWithin_le_nhds
      simpa only [L, sub_zero] using (hφ_lim.neg.sub ht0).div_const (2 * dist p x)
    refine haux.congr' ?_
    filter_upwards [mem_of_superset (Ioo_mem_nhdsGT γ.len_pos) Ioo_subset_Ioc_self] with t ht
    exact (hcos_eq t ht).symm
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hL_mem : L ∈ Icc (-1 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hcos_lim (Eventually.of_forall fun _ ↦ comparisonCos_mem_Icc _ _ _)
  refine ⟨L, hL_mem, hcos_lim, fun t ht ↦ ?_⟩
  rw [hcos_eq t ht]
  have hle : φ t ≤ M := le_csSup hbdd ⟨t, ht, rfl⟩
  have hdiff : (-M - (S - 1) * t) / (2 * dist p x) = L - (S - 1) * t / (2 * dist p x) := by
    simp only [L]; ring
  rw [← hdiff]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- In an $S$-concave metric space, the angle viewed from $p \ne x$ along any unit-speed geodesic
germ at $x$ exists. -/
theorem hasAngleFromPoint_of_isSConcaveSpace {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    HasAngleFromPoint p x γ := by
  obtain ⟨L, -, hcos_lim, -⟩ := tendsto_comparisonCos_of_isSConcaveSpace (S := S) hp γ
  exact ⟨Real.arccos L, (Real.continuous_arccos.continuousAt.tendsto.comp hcos_lim).congr
    fun _ ↦ by simp only [Function.comp_apply, comparisonAngle_def]⟩

/-- Convergence of the comparison angle $\tilde{\angle}_x(p, \gamma(t))$ to $\angle p x \gamma$
as $t \to 0^+$ in an $S$-concave metric space. -/
theorem tendsto_comparisonAngle_angleFromPoint {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    Tendsto (fun t ↦ comparisonAngle x p (γ t)) (𝓝[>] 0) (𝓝 (angleFromPoint p x γ)) :=
  (hasAngleFromPoint_of_isSConcaveSpace (S := S) hp γ).tendsto_angleFromPoint

lemma angleFromPoint_mem_Icc_of_isSConcaveSpace {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    angleFromPoint p x γ ∈ Icc 0 Real.pi :=
  (hasAngleFromPoint_of_isSConcaveSpace (S := S) hp γ).angleFromPoint_mem_Icc

lemma angleFromPoint_nonneg_of_isSConcaveSpace {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    0 ≤ angleFromPoint p x γ :=
  (angleFromPoint_mem_Icc_of_isSConcaveSpace (S := S) hp γ).1

lemma angleFromPoint_le_pi_of_isSConcaveSpace {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    angleFromPoint p x γ ≤ Real.pi :=
  (angleFromPoint_mem_Icc_of_isSConcaveSpace (S := S) hp γ).2

/-- **Almost comparison inequality**: in an $S$-concave metric space, for $p \ne x$ and every
$t \in (0, \gamma.\mathrm{len}]$,
$\tilde{\angle}_x(p, \gamma(t)) \le \angle p x \gamma + \delta_S(t; d(p, x))$. -/
theorem comparisonAngle_le_angleFromPoint_add {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) γ.len) :
    comparisonAngle x p (γ t) ≤ angleFromPoint p x γ + sConcaveAngleError S t (dist p x) := by
  have : Nontrivial X := ⟨p, x, hp⟩
  have hS : 1 ≤ S := one_le_of_isSConcaveSpace_of_nontrivial (S := S) (X := X)
  obtain ⟨L, hL_mem, hcos_lim, hcos_le⟩ := tendsto_comparisonCos_of_isSConcaveSpace (S := S) hp γ
  have hang : angleFromPoint p x γ = Real.arccos L :=
    angleFromPoint_eq_of_tendsto
      ((Real.continuous_arccos.continuousAt.tendsto.comp hcos_lim).congr fun _ ↦ by
        simp only [Function.comp_apply, comparisonAngle_def])
  have hr : 0 < dist p x := dist_pos.2 hp
  have hε : 0 ≤ (S - 1) * t / (2 * dist p x) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hS) ht.1.le) (by positivity)
  rw [comparisonAngle_def, hang, sConcaveAngleError_def]
  exact (Real.arccos_le_arccos (hcos_le t ht)).trans
    (arccos_sub_le_arccos_add_arccos_one_sub hL_mem hε)

/-- **First variation formula**: in an $S$-concave metric space, for $p \ne x$ and a unit-speed
geodesic germ $\gamma$ at $x$,
$\lim_{t \to 0^+} (d(p, \gamma(t)) - d(p, x)) / t = -\cos \angle p x \gamma$. -/
theorem tendsto_dist_sub_div_eq_neg_cos_angleFromPoint {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p x : X} (hp : p ≠ x) (γ : UnitGeodesicGerm X x) :
    Tendsto (fun t ↦ (dist p (γ t) - dist p x) / t) (𝓝[>] 0)
      (𝓝 (-Real.cos (angleFromPoint p x γ))) := by
  obtain ⟨L, hL_mem, hcos_lim, -⟩ := tendsto_comparisonCos_of_isSConcaveSpace (S := S) hp γ
  have hang : angleFromPoint p x γ = Real.arccos L :=
    angleFromPoint_eq_of_tendsto
      ((Real.continuous_arccos.continuousAt.tendsto.comp hcos_lim).congr fun _ ↦ by
        simp only [Function.comp_apply, comparisonAngle_def])
  have hcos_val : Real.cos (angleFromPoint p x γ) = L := by
    rw [hang, Real.cos_arccos hL_mem.1 hL_mem.2]
  rw [hcos_val]
  have hIoc : Ioc (0 : ℝ) γ.len ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT γ.len_pos) Ioo_subset_Ioc_self
  have hdiv_sq : Tendsto (fun t ↦ (dist p (γ t) ^ 2 - dist p x ^ 2) / t) (𝓝[>] 0)
      (𝓝 (-2 * dist p x * L)) := by
    have hlin : Tendsto (fun t : ℝ ↦ t - 2 * dist p x * comparisonCos x p (γ t))
        (𝓝[>] 0) (𝓝 (-2 * dist p x * L)) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_sub, neg_mul] using ht0.sub (hcos_lim.const_mul (2 * dist p x))
    refine hlin.congr' ?_
    filter_upwards [hIoc] with t ht
    have htI : t ∈ Icc (0 : ℝ) γ.len := Ioc_subset_Icc_self ht
    rw [comparisonCos_def, dist_comm x p, γ.dist_zero_apply htI]
    have hr : dist p x ≠ 0 := (dist_pos.2 hp).ne'
    field_simp [ht.1.ne', hr]
    ring
  have hsum_lim : Tendsto (fun t ↦ dist p (γ t) + dist p x) (𝓝[>] 0) (𝓝 (2 * dist p x)) := by
    have ht0 : Tendsto (fun t : ℝ ↦ dist p (γ t)) (𝓝[>] 0) (𝓝 (dist p x)) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min γ.len_pos hε)] with t ht
      rw [Real.dist_eq]
      have htI : t ∈ Icc (0 : ℝ) γ.len := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      have htri := abs_dist_sub_le (γ t) x p
      rw [dist_comm (γ t) p, dist_comm x p, dist_comm (γ t) x, γ.dist_zero_apply htI] at htri
      exact htri.trans_lt (ht.2.trans_le (min_le_right _ _))
    simpa only [two_mul] using ht0.add tendsto_const_nhds
  have hquot := hdiv_sq.div hsum_lim (mul_ne_zero two_ne_zero (dist_pos.2 hp).ne')
  have hlim_eq : (-2 * dist p x * L) / (2 * dist p x) = -L := by
    have hr : dist p x ≠ 0 := (dist_pos.2 hp).ne'
    field_simp
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [hIoc] with t ht
  dsimp only [Pi.div_apply]
  have hsum_pos : dist p (γ t) + dist p x ≠ 0 := by
    have : 0 < dist p x := dist_pos.2 hp
    linarith [dist_nonneg (x := p) (y := γ t)]
  rw [show dist p (γ t) ^ 2 - dist p x ^ 2 =
      (dist p (γ t) - dist p x) * (dist p (γ t) + dist p x) by ring]
  field_simp [ht.1.ne', hsum_pos]

private lemma isGeodesicSegment_concat_opp {X : Type*} [PseudoMetricSpace X] {y : X}
    {ξ η : UnitGeodesicGerm X y} {t : ℝ} (ht0 : 0 < t) (htξ : t ≤ ξ.len) (htη : t ≤ η.len)
    (hopp : dist (ξ t) (η t) = 2 * t) :
    TauCeti.IsGeodesicSegment
      (fun u ↦ if u ≤ 1 / 2 then ξ ((1 - 2 * u) * t) else η ((2 * u - 1) * t))
      (ξ t) (η t) where
  source := by simp
  target := by rw [ite_eq_right (by norm_num)]; norm_num
  dist_eq u hu v hv := by
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]
      exact this v hv u hu (le_of_not_ge huv)
    rw [hopp, abs_of_nonpos (sub_nonpos.2 huv), neg_sub]
    by_cases hv_le : v ≤ 1 / 2
    · have hu_le : u ≤ 1 / 2 := huv.trans hv_le
      have h1 : (1 - 2 * u) * t ∈ Icc (0 : ℝ) ξ.len :=
        ⟨mul_nonneg (by linarith) ht0.le,
          (mul_le_of_le_one_left ht0.le (by linarith [hu.1])).trans htξ⟩
      have h2 : (1 - 2 * v) * t ∈ Icc (0 : ℝ) ξ.len :=
        ⟨mul_nonneg (by linarith) ht0.le,
          (mul_le_of_le_one_left ht0.le (by linarith [hv.1])).trans htξ⟩
      simp only [hu_le, hv_le, ↓reduceIte, ξ.dist_apply h1 h2]
      rw [show (1 - 2 * u) * t - (1 - 2 * v) * t = (v - u) * (2 * t) by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 huv) (by positivity))]
    · by_cases hu_le : u ≤ 1 / 2
      · have h1 : (1 - 2 * u) * t ∈ Icc (0 : ℝ) ξ.len :=
          ⟨mul_nonneg (by linarith) ht0.le,
            (mul_le_of_le_one_left ht0.le (by linarith [hu.1])).trans htξ⟩
        have h2 : (2 * v - 1) * t ∈ Icc (0 : ℝ) η.len :=
          ⟨mul_nonneg (by linarith) ht0.le,
            (mul_le_of_le_one_left ht0.le (by linarith [hv.2])).trans htη⟩
        have htξI : t ∈ Icc (0 : ℝ) ξ.len := ⟨ht0.le, htξ⟩
        have htηI : t ∈ Icc (0 : ℝ) η.len := ⟨ht0.le, htη⟩
        have hd_u : dist (ξ ((1 - 2 * u) * t)) y = (1 - 2 * u) * t := by
          rw [dist_comm, ξ.dist_zero_apply h1]
        have hd_v : dist y (η ((2 * v - 1) * t)) = (2 * v - 1) * t := by
          rw [η.dist_zero_apply h2]
        have hd_xu : dist (ξ t) (ξ ((1 - 2 * u) * t)) = 2 * u * t := by
          rw [ξ.dist_apply htξI h1,
            show t - (1 - 2 * u) * t = 2 * u * t by ring,
            abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hu.1) ht0.le)]
        have hd_vy : dist (η ((2 * v - 1) * t)) (η t) = (2 - 2 * v) * t := by
          rw [η.dist_apply h2 htηI,
            show (2 * v - 1) * t - t = -((2 - 2 * v) * t) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg (by linarith [hv.2]) ht0.le)]
        have htri_up := dist_triangle (ξ ((1 - 2 * u) * t)) y (η ((2 * v - 1) * t))
        have htri_dn := dist_triangle4 (ξ t) (ξ ((1 - 2 * u) * t)) (η ((2 * v - 1) * t)) (η t)
        simp only [hu_le, hv_le, ↓reduceIte]
        linarith
      · have h1 : (2 * u - 1) * t ∈ Icc (0 : ℝ) η.len :=
          ⟨mul_nonneg (by linarith) ht0.le,
            (mul_le_of_le_one_left ht0.le (by linarith [hu.2])).trans htη⟩
        have h2 : (2 * v - 1) * t ∈ Icc (0 : ℝ) η.len :=
          ⟨mul_nonneg (by linarith) ht0.le,
            (mul_le_of_le_one_left ht0.le (by linarith [hv.2])).trans htη⟩
        simp only [hu_le, hv_le, ↓reduceIte, η.dist_apply h1 h2]
        rw [show (2 * u - 1) * t - (2 * v - 1) * t = -((v - u) * (2 * t)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.2 huv) (by positivity))]

/-- **Sum of adjacent angles viewed from a common point**: in an $S$-concave metric space, for
opposing unit-speed geodesic germs $\xi, \eta$ starting at $y$ (meaning $d(\xi(t), \eta(t)) = 2t$
for small $t > 0$) and $p \ne y$, $\angle p y \xi + \angle p y \eta \le \pi$. -/
theorem angleFromPoint_add_le_pi {S : ℝ} {X : Type*} [MetricSpace X] [IsSConcaveSpace S X]
    {p y : X} (hp : p ≠ y) {ξ η : UnitGeodesicGerm X y}
    (hopp : ∀ᶠ t in 𝓝[>] 0, dist (ξ t) (η t) = 2 * t) :
    angleFromPoint p y ξ + angleFromPoint p y η ≤ Real.pi := by
  have hsum_lim :
      Tendsto (fun t ↦ (dist p (ξ t) ^ 2 - dist p y ^ 2) / t +
          (dist p (η t) ^ 2 - dist p y ^ 2) / t)
        (𝓝[>] 0)
        (𝓝 (-2 * dist p y * (Real.cos (angleFromPoint p y ξ) +
          Real.cos (angleFromPoint p y η)))) := by
    have hdiff_lim : ∀ (ζ : UnitGeodesicGerm X y),
        Tendsto (fun t ↦ (dist p (ζ t) ^ 2 - dist p y ^ 2) / t) (𝓝[>] 0)
          (𝓝 (-2 * dist p y * Real.cos (angleFromPoint p y ζ))) := by
      intro ζ
      have h1 := tendsto_dist_sub_div_eq_neg_cos_angleFromPoint (S := S) hp ζ
      have h2 : Tendsto (fun t ↦ dist p (ζ t) + dist p y) (𝓝[>] 0) (𝓝 (2 * dist p y)) := by
        have ht0 : Tendsto (fun t : ℝ ↦ dist p (ζ t)) (𝓝[>] 0) (𝓝 (dist p y)) := by
          refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
          filter_upwards [Ioo_mem_nhdsGT (lt_min ζ.len_pos hε)] with t ht
          rw [Real.dist_eq]
          have htI : t ∈ Icc (0 : ℝ) ζ.len := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
          have htri := abs_dist_sub_le (ζ t) y p
          rw [dist_comm (ζ t) p, dist_comm y p, dist_comm (ζ t) y, ζ.dist_zero_apply htI] at htri
          exact htri.trans_lt (ht.2.trans_le (min_le_right _ _))
        simpa only [two_mul] using ht0.add tendsto_const_nhds
      have hmul := h1.mul h2
      rw [show -Real.cos (angleFromPoint p y ζ) * (2 * dist p y) =
          -2 * dist p y * Real.cos (angleFromPoint p y ζ) by ring] at hmul
      exact hmul.congr fun t ↦ by ring
    simpa only [mul_add] using (hdiff_lim ξ).add (hdiff_lim η)
  have hrhs : Tendsto (fun t : ℝ ↦ 2 * S * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (Continuous.tendsto (f := fun t : ℝ ↦ 2 * S * t) (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds
  have hIoc : Ioc (0 : ℝ) (min ξ.len η.len) ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT (lt_min ξ.len_pos η.len_pos)) Ioo_subset_Ioc_self
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hle_zero :
      -2 * dist p y * (Real.cos (angleFromPoint p y ξ) +
        Real.cos (angleFromPoint p y η)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hsum_lim hrhs ?_
    filter_upwards [hIoc, hopp] with t ht hdist
    have hseg := isGeodesicSegment_concat_opp ht.1 (ht.2.trans (min_le_left _ _))
      (ht.2.trans (min_le_right _ _)) hdist
    have hmid := IsSConcaveSpace.le_dist_sq_segment (S := S) hseg p (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [ite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2),
      show (1 - 2 * (1 / 2 : ℝ)) * t = 0 by ring, ξ.apply_zero, hdist] at hmid
    have hmul : (dist p (ξ t) ^ 2 - dist p y ^ 2) + (dist p (η t) ^ 2 - dist p y ^ 2) ≤
        2 * S * t ^ 2 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul ht.1.le
    rw [add_div, show 2 * S * t ^ 2 / t = 2 * S * t by field_simp [ht.1.ne']] at hdiv
    exact hdiv
  have h2d : 0 < 2 * dist p y := mul_pos two_pos (dist_pos.2 hp)
  have hcos_sum : 0 ≤ Real.cos (angleFromPoint p y ξ) + Real.cos (angleFromPoint p y η) := by
    nlinarith
  have hmemξ := angleFromPoint_mem_Icc_of_isSConcaveSpace (S := S) hp ξ
  have hmemη := angleFromPoint_mem_Icc_of_isSConcaveSpace (S := S) hp η
  have hsub_mem : Real.pi - angleFromPoint p y ξ ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.2 hmemξ.2, sub_le_self _ hmemξ.1⟩
  have hcos_le : Real.cos (Real.pi - angleFromPoint p y ξ) ≤ Real.cos (angleFromPoint p y η) := by
    rw [Real.cos_pi_sub]; linarith
  have hle := (Real.strictAntiOn_cos.le_iff_ge hsub_mem hmemη).1 hcos_le
  linarith

namespace UnitGeodesicGerm

/-- Left unit-speed geodesic branch from an interior point $\gamma(t_0)$ back to $a$ along a
nondegenerate geodesic segment $\gamma$ from $a$ to $b$. -/
noncomputable def leftBranch {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    UnitGeodesicGerm X (γ t₀) where
  toFun := fun u ↦ γ (t₀ - u / dist a b)
  len := t₀ * dist a b
  len_pos := mul_pos ht₀.1 (dist_pos.2 hab)
  map_zero := by rw [zero_div, sub_zero]
  isUnitSpeedOn s hs u hu := by
    have hL : 0 < dist a b := dist_pos.2 hab
    have hsI : t₀ - s / dist a b ∈ Icc (0 : ℝ) 1 :=
      ⟨by rw [sub_nonneg, div_le_iff₀ hL]; exact hs.2,
        by linarith [div_nonneg hs.1 hL.le, ht₀.2]⟩
    have huI : t₀ - u / dist a b ∈ Icc (0 : ℝ) 1 :=
      ⟨by rw [sub_nonneg, div_le_iff₀ hL]; exact hu.2,
        by linarith [div_nonneg hu.1 hL.le, ht₀.2]⟩
    rw [hγ.dist_eq _ hsI _ huI,
      show t₀ - s / dist a b - (t₀ - u / dist a b) = -((s - u) / dist a b) by ring,
      abs_neg, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']

/-- Right unit-speed geodesic branch from an interior point $\gamma(t_0)$ forward to $b$ along a
nondegenerate geodesic segment $\gamma$ from $a$ to $b$. -/
noncomputable def rightBranch {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    UnitGeodesicGerm X (γ t₀) where
  toFun := fun u ↦ γ (t₀ + u / dist a b)
  len := (1 - t₀) * dist a b
  len_pos := mul_pos (sub_pos.2 ht₀.2) (dist_pos.2 hab)
  map_zero := by rw [zero_div, add_zero]
  isUnitSpeedOn s hs u hu := by
    have hL : 0 < dist a b := dist_pos.2 hab
    have hsI : t₀ + s / dist a b ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [div_nonneg hs.1 hL.le, ht₀.1],
        by linarith [(div_le_iff₀ hL).2 hs.2]⟩
    have huI : t₀ + u / dist a b ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [div_nonneg hu.1 hL.le, ht₀.1],
        by linarith [(div_le_iff₀ hL).2 hu.2]⟩
    rw [hγ.dist_eq _ hsI _ huI,
      show t₀ + s / dist a b - (t₀ + u / dist a b) = (s - u) / dist a b by ring,
      abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']

@[simp, grind =]
lemma leftBranch_apply {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (u : ℝ) :
    leftBranch hab hγ ht₀ u = γ (t₀ - u / dist a b) :=
  rfl

@[simp, grind =]
lemma rightBranch_apply {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (u : ℝ) :
    rightBranch hab hγ ht₀ u = γ (t₀ + u / dist a b) :=
  rfl

@[simp, grind =]
lemma leftBranch_len {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    (leftBranch hab hγ ht₀).len = t₀ * dist a b :=
  rfl

@[simp, grind =]
lemma rightBranch_len {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    (rightBranch hab hγ ht₀).len = (1 - t₀) * dist a b :=
  rfl

/-- Points on the left and right geodesic branches at an interior point $\gamma(t_0)$ satisfy
$d(\xi(s), \eta(t)) = s + t$. -/
lemma dist_leftBranch_rightBranch {X : Type*} [MetricSpace X] {a b : X} {γ : ℝ → X}
    (hab : a ≠ b) (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (t₀ * dist a b))
    (ht : t ∈ Icc (0 : ℝ) ((1 - t₀) * dist a b)) :
    dist (leftBranch hab hγ ht₀ s) (rightBranch hab hγ ht₀ t) = s + t := by
  have hL : 0 < dist a b := dist_pos.2 hab
  have hsI : t₀ - s / dist a b ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_iff₀ hL]; exact hs.2,
      by linarith [div_nonneg hs.1 hL.le, ht₀.2]⟩
  have htI : t₀ + t / dist a b ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [div_nonneg ht.1 hL.le, ht₀.1],
      by linarith [(div_le_iff₀ hL).2 ht.2]⟩
  rw [leftBranch_apply, rightBranch_apply, hγ.dist_eq _ hsI _ htI,
    show t₀ - s / dist a b - (t₀ + t / dist a b) = -((s + t) / dist a b) by ring,
    abs_neg, abs_of_nonneg (div_nonneg (add_nonneg hs.1 ht.1) hL.le), div_mul_cancel₀ _ hL.ne']

end UnitGeodesicGerm

/-- Sum of adjacent angles viewed from $p \ne \gamma(t_0)$ along the left and right geodesic
branches at an interior point $\gamma(t_0)$ of a nondegenerate geodesic segment $\gamma$. -/
theorem angleFromPoint_leftBranch_add_rightBranch_le_pi {S : ℝ} {X : Type*} [MetricSpace X]
    [IsSConcaveSpace S X] {p a b : X} {γ : ℝ → X} (hab : a ≠ b)
    (hγ : TauCeti.IsGeodesicSegment γ a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hp : p ≠ γ t₀) :
    angleFromPoint p (γ t₀) (UnitGeodesicGerm.leftBranch hab hγ ht₀) +
      angleFromPoint p (γ t₀) (UnitGeodesicGerm.rightBranch hab hγ ht₀) ≤ Real.pi := by
  refine angleFromPoint_add_le_pi (S := S) hp ?_
  have hL : 0 < dist a b := dist_pos.2 hab
  have hr : 0 < min (t₀ * dist a b) ((1 - t₀) * dist a b) :=
    lt_min (mul_pos ht₀.1 hL) (mul_pos (sub_pos.2 ht₀.2) hL)
  filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Ioc_self] with t ht
  rw [UnitGeodesicGerm.dist_leftBranch_rightBranch hab hγ ht₀
      ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩ ⟨ht.1.le, ht.2.trans (min_le_right _ _)⟩]
  ring

/-- Germ-level lower semicontinuity of `Metric.angleFromPoint`: if $p_\alpha \to p \ne x$,
$x_\alpha \to x$, and $\xi_\alpha \to \xi$ pointwise on $[0, L_0]$ for some uniform length
$L_0 > 0$, then $\angle p x \xi \le \liminf_\alpha \angle p_\alpha x_\alpha \xi_\alpha$. -/
theorem angleFromPoint_le_liminf_germ {S : ℝ} {X : Type*} [MetricSpace X] [IsSConcaveSpace S X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {p x : X} (hp : p ≠ x) (ξ : UnitGeodesicGerm X x)
    {p_i x_i : ι → X} {ξ_i : ∀ i, UnitGeodesicGerm X (x_i i)}
    (hp_i : Tendsto p_i l (𝓝 p)) (hx_i : Tendsto x_i l (𝓝 x))
    {L₀ : ℝ} (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ ξ.len)
    (hL₀_ev : ∀ᶠ i in l, L₀ ≤ (ξ_i i).len)
    (hconv : ∀ t ∈ Icc (0 : ℝ) L₀, Tendsto (fun i ↦ ξ_i i t) l (𝓝 (ξ t))) :
    angleFromPoint p x ξ ≤ Filter.liminf (fun i ↦ angleFromPoint (p_i i) (x_i i) (ξ_i i)) l := by
  have hcobound : l.IsCoboundedUnder (· ≥ ·)
      (fun i ↦ angleFromPoint (p_i i) (x_i i) (ξ_i i)) := by
    refine ⟨Real.pi, fun a ha ↦ ?_⟩
    obtain ⟨i, hi⟩ := (Filter.eventually_map.1 ha).exists
    have hle_pi : angleFromPoint (p_i i) (x_i i) (ξ_i i) ≤ Real.pi := by
      by_cases hpi : p_i i = x_i i
      · rw [hpi, angleFromPoint_def]
        have hconst : (fun t ↦ comparisonAngle (x_i i) (x_i i) (ξ_i i t)) =
            fun _ ↦ Real.pi / 2 := by
          ext t; exact comparisonAngle_left_self _ _
        have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
        rw [hconst, (tendsto_const_nhds (x := Real.pi / 2)).limUnder_eq]
        linarith [Real.pi_pos]
      · exact angleFromPoint_le_pi_of_isSConcaveSpace (S := S) hpi (ξ_i i)
    exact hi.trans hle_pi
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hr : 0 < dist p x := dist_pos.2 hp
  have h1 := (tendsto_comparisonAngle_angleFromPoint (S := S) hp ξ).eventually
    (Ioo_mem_nhds (sub_lt_self _ hε3) (lt_add_of_pos_right _ hε3))
  have h2 := ((tendsto_sConcaveAngleError_zero S (dist p x / 2)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (gt_mem_nhds hε3)
  have h3 : Ioo (0 : ℝ) (min L₀ (dist p x / 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hL₀ (half_pos hr))
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t₀, ht₀_ang, ht₀_err, ht₀_dom⟩ := (h1.and (h2.and h3)).exists
  have ht₀_pos : 0 < t₀ := ht₀_dom.1
  have ht₀_L₀ : t₀ ≤ L₀ := (ht₀_dom.2.trans_le (min_le_left _ _)).le
  have ht₀_ξ : t₀ ∈ Ioc (0 : ℝ) ξ.len := ⟨ht₀_pos, ht₀_L₀.trans hL₀_le⟩
  have hξt₀_ne : ξ t₀ ≠ x := by
    intro heq
    have hdx : dist x (ξ t₀) = t₀ := ξ.dist_zero_apply (Ioc_subset_Icc_self ht₀_ξ)
    rw [heq, dist_self] at hdx
    exact ht₀_pos.ne hdx
  have hdist_ev : ∀ᶠ i in l, dist p x / 2 < dist (p_i i) (x_i i) :=
    (hp_i.dist hx_i).eventually (lt_mem_nhds (half_lt_self hr))
  have hcmp_lim : Tendsto (fun i ↦ comparisonAngle (x_i i) (p_i i) (ξ_i i t₀)) l
      (𝓝 (comparisonAngle x p (ξ t₀))) :=
    tendsto_comparisonAngle_of_tendsto hx_i hp_i (hconv t₀ ⟨ht₀_pos.le, ht₀_L₀⟩) hp hξt₀_ne
  have hcmp_ev := hcmp_lim.eventually (lt_mem_nhds (sub_lt_self _ hε3))
  have : Nontrivial X := ⟨p, x, hp⟩
  have hS : 1 ≤ S := one_le_of_isSConcaveSpace_of_nontrivial (S := S) (X := X)
  have hev_lt : ∀ᶠ i in l,
      angleFromPoint p x ξ - ε < angleFromPoint (p_i i) (x_i i) (ξ_i i) := by
    filter_upwards [hL₀_ev, hdist_ev, hcmp_ev] with i hiL hir hicmp
    have hpi_ne : p_i i ≠ x_i i := dist_pos.1 ((half_pos hr).trans hir)
    have ht₀_i : t₀ ∈ Ioc (0 : ℝ) (ξ_i i).len := ⟨ht₀_pos, ht₀_L₀.trans hiL⟩
    have h_almost := comparisonAngle_le_angleFromPoint_add (S := S) hpi_ne (ξ_i i) ht₀_i
    have h_err : sConcaveAngleError S t₀ (dist (p_i i) (x_i i)) < ε / 3 :=
      (sConcaveAngleError_anti_right hS ht₀_pos.le (half_pos hr) hir.le).trans_lt ht₀_err
    linarith [ht₀_ang.1]
  exact Filter.le_liminf_of_le hcobound (hev_lt.mono fun _ h ↦ h.le) |> fun h ↦ by linarith

/-- **Lower semicontinuity of angles viewed from a point**: given $p_i \to p \ne
\gamma(0)$ and constant-speed minimizing geodesics $\gamma_i \to \gamma$ pointwise on $[0, 1]$
with $\gamma$ nondegenerate, $\angle p \gamma(0) \xi \le \liminf_i \angle p_i \gamma_i(0) \xi_i$. -/
theorem angleFromPoint_le_liminf {S : ℝ} {X : Type*} [MetricSpace X] [IsSConcaveSpace S X]
    {p x y : X} {γ : ℝ → X} (hp : p ≠ x) (hxy : y ≠ x)
    (hγ : TauCeti.IsGeodesicSegment γ x y)
    {p_i x_i y_i : ℕ → X} {γ_i : ℕ → ℝ → X}
    (hp_i : Tendsto p_i atTop (𝓝 p))
    (hxy_i : ∀ i, y_i i ≠ x_i i)
    (hγ_i : ∀ i, TauCeti.IsGeodesicSegment (γ_i i) (x_i i) (y_i i))
    (hconv : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i ↦ γ_i i t) atTop (𝓝 (γ t))) :
    angleFromPoint p x (UnitGeodesicGerm.ofIsGeodesicSegment hxy hγ) ≤
      Filter.liminf (fun i ↦ angleFromPoint (p_i i) (x_i i)
        (UnitGeodesicGerm.ofIsGeodesicSegment (hxy_i i) (hγ_i i))) atTop := by
  have hx_i : Tendsto x_i atTop (𝓝 x) := by
    simpa only [fun i ↦ (hγ_i i).source, hγ.source] using hconv 0 (left_mem_Icc.2 zero_le_one)
  have hy_i : Tendsto y_i atTop (𝓝 y) := by
    simpa only [fun i ↦ (hγ_i i).target, hγ.target] using hconv 1 (right_mem_Icc.2 zero_le_one)
  have hL : 0 < dist x y := dist_pos.2 hxy.symm
  have hL_lim : Tendsto (fun i ↦ dist (x_i i) (y_i i)) atTop (𝓝 (dist x y)) :=
    hx_i.dist hy_i
  have hL_ev : ∀ᶠ i in atTop, dist x y / 2 ≤ dist (x_i i) (y_i i) :=
    (hL_lim.eventually (lt_mem_nhds (half_lt_self hL))).mono fun _ h ↦ h.le
  refine angleFromPoint_le_liminf_germ (S := S) hp
    (UnitGeodesicGerm.ofIsGeodesicSegment hxy hγ)
    hp_i hx_i (L₀ := dist x y / 2) (half_pos hL) (by simp [hL.le]) hL_ev fun t ht ↦ ?_
  have huI : t / dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 (ht.2.trans (by linarith))⟩
  have h1 := hconv (t / dist x y) huI
  have h_gap : Tendsto (fun i ↦ |t / dist (x_i i) (y_i i) - t / dist x y| * dist (x_i i) (y_i i))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun i ↦ t / dist (x_i i) (y_i i) - t / dist x y) atTop (𝓝 0) := by
      simpa only [Pi.div_apply, sub_self] using
        ((tendsto_const_nhds (x := t)).div hL_lim hL.ne').sub_const (t / dist x y)
    simpa only [abs_zero, zero_mul] using hsub.abs.mul hL_lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ (by simpa only [add_zero] using h_gap.add (tendsto_iff_dist_tendsto_zero.1 h1)))
  filter_upwards [hL_ev] with i hiL
  have hLi_pos : 0 < dist (x_i i) (y_i i) := (half_pos hL).trans_le hiL
  have huiI : t / dist (x_i i) (y_i i) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hLi_pos.le, (div_le_one hLi_pos).2 (ht.2.trans hiL)⟩
  calc
    dist (UnitGeodesicGerm.ofIsGeodesicSegment (hxy_i i) (hγ_i i) t)
        (UnitGeodesicGerm.ofIsGeodesicSegment hxy hγ t)
      ≤ dist (γ_i i (t / dist (x_i i) (y_i i))) (γ_i i (t / dist x y)) +
          dist (γ_i i (t / dist x y)) (γ (t / dist x y)) := dist_triangle _ _ _
    _ = |t / dist (x_i i) (y_i i) - t / dist x y| * dist (x_i i) (y_i i) +
          dist (γ_i i (t / dist x y)) (γ (t / dist x y)) := by
        rw [(hγ_i i).dist_eq _ huiI _ huI]

end AngleFromPointSConcave

/-! ### Non-Symmetry and Collinearity Witnesses -/

section Witnesses

open scoped Metric.PiLpFour

private lemma tendsto_dist_sub_div_piLp_four_zero {u v : PiLp 4 (fun _ : Fin 2 ↦ ℝ)}
    (hu : u ≠ 0) (hv : v ≠ 0) (c1 c2 c3 c4 : ℝ)
    (hpoly : ∀ s : ℝ, (u 0 - s * v 0) ^ 4 + (u 1 - s * v 1) ^ 4 =
      ‖u‖ ^ 4 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4) :
    Tendsto
      (fun t ↦ (dist u (t • (‖v‖⁻¹ • v)) - dist u 0) / t)
      (𝓝[>] 0) (𝓝 (c1 / (4 * ‖v‖ * ‖u‖ ^ 3))) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_poly : ∀ t : ℝ, ‖u - t • (‖v‖⁻¹ • v)‖ ^ 4 =
      ‖u‖ ^ 4 + c1 * (t / ‖v‖) + c2 * (t / ‖v‖) ^ 2 + c3 * (t / ‖v‖) ^ 3 +
        c4 * (t / ‖v‖) ^ 4 := by
    intro t
    have hp4 : ‖u - t • (‖v‖⁻¹ • v)‖ ^ 4 =
        (u 0 - (t / ‖v‖) * v 0) ^ 4 + (u 1 - (t / ‖v‖) * v 1) ^ 4 := by
      have hsq := congrArg (fun r : ℝ ↦ r ^ 2)
        (piLp_four_norm_sq_eq_sqrt_sum (u - t • (‖v‖⁻¹ • v)))
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Fin.sum_univ_two] at hsq
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hsq
      rw [div_eq_mul_inv]
      linear_combination hsq
    rw [hp4, hpoly (t / ‖v‖)]
  have hpow4 :
      Tendsto (fun t : ℝ ↦ (‖u - t • (‖v‖⁻¹ • v)‖ ^ 4 - ‖u‖ ^ 4) / t) (𝓝[>] 0)
        (𝓝 (c1 / ‖v‖)) := by
    have hlin : Tendsto (fun t : ℝ ↦
        c1 / ‖v‖ + c2 * t / ‖v‖ ^ 2 + c3 * t ^ 2 / ‖v‖ ^ 3 + c4 * t ^ 3 / ‖v‖ ^ 4)
        (𝓝[>] 0) (𝓝 (c1 / ‖v‖)) := by
      have hc := (Continuous.tendsto (f := fun t : ℝ ↦
          c1 / ‖v‖ + c2 * t / ‖v‖ ^ 2 + c3 * t ^ 2 / ‖v‖ ^ 3 + c4 * t ^ 3 / ‖v‖ ^ 4)
          (by fun_prop) 0).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      simpa using hc
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hnorm_poly t]
    have htne : t ≠ 0 := ht.ne'
    have hnvne : ‖v‖ ≠ 0 := hnv.ne'
    field_simp
    ring
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖u - t • (‖v‖⁻¹ • v)‖) (𝓝[>] 0) (𝓝 ‖u‖) := by
    simpa only [zero_smul, sub_zero] using
      (Continuous.tendsto (f := fun t : ℝ ↦ ‖u - t • (‖v‖⁻¹ • v)‖)
        (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun t : ℝ ↦
      (‖u - t • (‖v‖⁻¹ • v)‖ + ‖u‖) * (‖u - t • (‖v‖⁻¹ • v)‖ ^ 2 + ‖u‖ ^ 2))
      (𝓝[>] 0) (𝓝 (4 * ‖u‖ ^ 3)) := by
    have hlim := (hnorm_lim.add (tendsto_const_nhds (x := ‖u‖))).mul
      ((hnorm_lim.pow 2).add (tendsto_const_nhds (x := ‖u‖ ^ 2)))
    simpa only [show (‖u‖ + ‖u‖) * (‖u‖ ^ 2 + ‖u‖ ^ 2) = 4 * ‖u‖ ^ 3 by ring] using hlim
  have hquot := hpow4.div hden_lim (by positivity : 4 * ‖u‖ ^ 3 ≠ 0)
  rw [show (c1 / ‖v‖) / (4 * ‖u‖ ^ 3) = c1 / (4 * ‖v‖ * ‖u‖ ^ 3) by ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Pi.div_apply]
  have hsum_pos :
      (‖u - t • (‖v‖⁻¹ • v)‖ + ‖u‖) * (‖u - t • (‖v‖⁻¹ • v)‖ ^ 2 + ‖u‖ ^ 2) ≠ 0 := by
    have : 0 ≤ ‖u - t • (‖v‖⁻¹ • v)‖ := norm_nonneg _
    positivity
  rw [dist_eq_norm, dist_zero_right,
    show ‖u - t • (‖v‖⁻¹ • v)‖ ^ 4 - ‖u‖ ^ 4 =
      (‖u - t • (‖v‖⁻¹ • v)‖ - ‖u‖) *
        ((‖u - t • (‖v‖⁻¹ • v)‖ + ‖u‖) * (‖u - t • (‖v‖⁻¹ • v)‖ ^ 2 + ‖u‖ ^ 2)) by ring]
  field_simp [ht.ne', hsum_pos]

/-- Non-symmetry witness on the $3$-concave space `PiLp 4 (fun _ : Fin 2 ↦ ℝ)`: for $a = (1, 2)$
and $b = (8, -1)$ with unit-speed rays $\xi, \eta$ from $0$ toward $a, b$, one has
$\angle a 0 \eta = \pi / 2$ while $\angle b 0 \xi < \pi / 2$. -/
theorem angleFromPoint_piLp_four_fin_two_non_symm :
    ∃ (a b : PiLp 4 (fun _ : Fin 2 ↦ ℝ))
      (ξ η : UnitGeodesicGerm (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) 0),
      a ≠ 0 ∧ b ≠ 0 ∧
      angleFromPoint a 0 η = Real.pi / 2 ∧
      angleFromPoint b 0 ξ < Real.pi / 2 ∧
      angleFromPoint a 0 η ≠ angleFromPoint b 0 ξ := by
  let E := PiLp 4 (fun _ : Fin 2 ↦ ℝ)
  let a : E := WithLp.toLp 4 ![1, 2]
  let b : E := WithLp.toLp 4 ![8, -1]
  have ha : a ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : E ↦ z 0) h
    simp [a] at h0
  have hb : b ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : E ↦ z 0) h
    simp [b] at h0
  let ray_germ : ∀ v : E, v ≠ 0 → UnitGeodesicGerm E 0 := fun v hv ↦
    { toFun := fun t ↦ t • (‖v‖⁻¹ • v)
      len := 1
      len_pos := zero_lt_one
      map_zero := zero_smul ℝ _
      isUnitSpeedOn := fun s _ t _ ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
          (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), mul_one, Real.norm_eq_abs] }
  let ξ := ray_germ a ha
  let η := ray_germ b hb
  have ha4 : ‖a‖ ^ 4 = 17 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) (piLp_four_norm_sq_eq_sqrt_sum a)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Fin.sum_univ_two] at hsq
    dsimp [a] at hsq; linarith
  have hb4 : ‖b‖ ^ 4 = 4097 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) (piLp_four_norm_sq_eq_sqrt_sum b)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Fin.sum_univ_two] at hsq
    dsimp [b] at hsq; linarith
  have hcos_a : Real.cos (angleFromPoint a 0 η) = 0 := by
    have h1 : Tendsto (fun t ↦ (dist a (t • (‖b‖⁻¹ • b)) - dist a 0) / t) (𝓝[>] 0)
        (𝓝 (-Real.cos (angleFromPoint a 0 η))) :=
      tendsto_dist_sub_div_eq_neg_cos_angleFromPoint (S := 3) ha η
    have h2 := tendsto_dist_sub_div_piLp_four_zero ha hb 0 408 (-2040) 4097 fun s ↦ by
      dsimp [a, b]; rw [ha4]; ring
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have heq := tendsto_nhds_unique h1 h2
    linarith [show (0 : ℝ) / (4 * ‖b‖ * ‖a‖ ^ 3) = 0 by ring]
  have hang_a : angleFromPoint a 0 η = Real.pi / 2 :=
    (Real.strictAntiOn_cos.injOn)
      (angleFromPoint_mem_Icc_of_isSConcaveSpace (S := 3) ha η)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [hcos_a, Real.cos_pi_div_two])
  have hcos_b : 0 < Real.cos (angleFromPoint b 0 ξ) := by
    have h1 : Tendsto (fun t ↦ (dist b (t • (‖a‖⁻¹ • a)) - dist b 0) / t) (𝓝[>] 0)
        (𝓝 (-Real.cos (angleFromPoint b 0 ξ))) :=
      tendsto_dist_sub_div_eq_neg_cos_angleFromPoint (S := 3) hb ξ
    have h2 := tendsto_dist_sub_div_piLp_four_zero hb ha (-2040) 408 0 17 fun s ↦ by
      dsimp [a, b]; rw [hb4]; ring
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have heq := tendsto_nhds_unique h1 h2
    rw [neg_div] at heq
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hpos : 0 < 2040 / (4 * ‖a‖ * ‖b‖ ^ 3) := by positivity
    linarith
  have hang_b : angleFromPoint b 0 ξ < Real.pi / 2 := by
    have hmem := angleFromPoint_mem_Icc_of_isSConcaveSpace (S := 3) hb ξ
    by_contra! hge
    have hle : Real.cos (angleFromPoint b 0 ξ) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hmem hge
    rw [Real.cos_pi_div_two] at hle
    linarith
  refine ⟨a, b, ξ, η, ha, hb, hang_a, hang_b, ?_⟩
  rw [hang_a]
  exact hang_b.ne'

/-- Collinearity witness on $\mathbb{R}$: at $x = 1$ viewed from $p = 0$, the opposite rays
$t \mapsto 1 - t$ and $t \mapsto 1 + t$ have angles $0$ and $\pi$, realizing equality in
`Metric.angleFromPoint_add_le_pi`. -/
theorem angleFromPoint_real_collinear :
    ∃ (ξ η : UnitGeodesicGerm ℝ 1),
      angleFromPoint (0 : ℝ) 1 ξ = 0 ∧
      angleFromPoint (0 : ℝ) 1 η = Real.pi ∧
      angleFromPoint (0 : ℝ) 1 ξ + angleFromPoint (0 : ℝ) 1 η = Real.pi := by
  let ξ : UnitGeodesicGerm ℝ 1 :=
    { toFun := fun t ↦ 1 - t
      len := 1
      len_pos := zero_lt_one
      map_zero := sub_zero 1
      isUnitSpeedOn := fun s _ t _ ↦ by
        rw [Real.dist_eq, show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg] }
  let η : UnitGeodesicGerm ℝ 1 :=
    { toFun := fun t ↦ 1 + t
      len := 1
      len_pos := zero_lt_one
      map_zero := add_zero 1
      isUnitSpeedOn := fun s _ t _ ↦ by
        rw [Real.dist_eq, show (1 + s) - (1 + t) = s - t by ring] }
  have hξ : angleFromPoint (0 : ℝ) 1 ξ = 0 := by
    refine angleFromPoint_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    symm
    refine (comparisonAngle_eq_zero_iff (by norm_num) (by
      change 1 - t ≠ 1; linarith [ht.1])).2 ?_
    simp only [ξ, Real.dist_eq, sub_zero, zero_sub, abs_neg, show 1 - (1 - t) = t by ring]
    rw [abs_of_pos (by linarith [ht.2]), abs_one, abs_of_pos ht.1, abs_of_pos (by linarith [ht.2])]
  have hη : angleFromPoint (0 : ℝ) 1 η = Real.pi := by
    refine angleFromPoint_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    symm
    refine (comparisonAngle_eq_pi_iff (by norm_num) (by
      change 1 + t ≠ 1; linarith [ht.1])).2 ?_
    simp only [η, Real.dist_eq, zero_sub, abs_neg, show (1 : ℝ) - (1 + t) = -t by ring]
    rw [abs_of_pos (by linarith [ht.1]), abs_one, abs_of_pos ht.1]
  exact ⟨ξ, η, hξ, hη, by rw [hξ, hη, zero_add]⟩

end Witnesses

end Metric

end
