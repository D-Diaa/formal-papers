module

public import PaperLib.Geometry.Euclidean.FedererReach
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Geometry.Euclidean.ReachEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Intrinsic Geodesic Reach Bounds in Euclidean and Inner Product Spaces

Upper and lower bounds relating ambient Euclidean distance, intrinsic path distance $d_S$, and
Federer/medial reach via dyadic midpoint-projection refinement in proper real inner product spaces
(`Metric` namespace).

## Main declarations

- `Metric.edist_le_intrinsicEDist_sub`: unconditional lower bound $d_{\mathrm{e}}(p, q) \le
  d_S(p, q)$ on subsets of pseudo-extended metric spaces.
- `Metric.midpoint_nearestPointProj_dist_le`: one-step midpoint nearest-point projection estimate
  halving the chord angle parameter $\alpha \in [0, \pi / 2)$ and bounding the midpoint projection
  offset by $2 R \sin(\alpha / 2)^2$.
- `Metric.exists_path_eVariationOn_le_of_le_federerReachEdist`: existence of a continuous path in
  closed $S$ joining $p, q \in S$ with $\|p - q\| < 2 R$ of total variation at most
  $2 R \arcsin(\|p - q\| / (2 R))$.
- `Metric.intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist`,
  `Metric.intrinsicEDist_ne_top_of_le_federerReachEdist`,
  `Metric.dist_le_intrinsicDist_and_arcsin_of_le_federerReachEdist`: extended and real intrinsic
  distance bounds under `ENNReal.ofReal R ≤ federerReachEdist S`, together with real-reach and
  medial-reach corollaries.
- `Metric.sphere_intrinsicEDist_le_quarter_circle_witness`,
  `Metric.pair_neg_one_one_intrinsicEDist_eq_top`: unit-circle quarter-circle positive witness and
  two-point sharpness witness at chord length $2 \tau$.
-/

public section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace Metric

/-! ### Unconditional intrinsic-metric lower bound -/

section UnconditionalLowerBound

/-- In any pseudo-extended metric space, the intrinsic extended distance on a subset
$S \subseteq X$ dominates the ambient extended distance:
$d_{\mathrm{e}}(p, q) \le d_S(p, q)$ for all $p, q \in S$. -/
theorem edist_le_intrinsicEDist_sub {X : Type*} [PseudoEMetricSpace X] {S : Set X}
    {p q : X} (hp : p ∈ S) (hq : q ∈ S) :
    edist p q ≤ TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ :=
  TauCeti.edist_le_intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩

end UnconditionalLowerBound

/-! ### One-step midpoint projection estimate -/

section MidpointProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

private lemma real_chord_alg_bound {R r h s : ℝ} (hR : 0 < R) (hh_lt : h < R)
    (hs_sq : s ^ 2 = R ^ 2 - r ^ 2) {x : ℝ} (hx : (R - h) * x ≤ R * (r ^ 2 - h ^ 2)) :
    x ≤ 2 * R * (R - s) := by
  have h_alg : r ^ 2 - h ^ 2 ≤ 2 * (R - s) * (R - h) := by
    nlinarith [hs_sq, sq_nonneg (R - s - h)]
  have h1 := mul_le_mul_of_nonneg_left h_alg hR.le
  have h2 : (R - h) * x ≤ (R - h) * (2 * R * (R - s)) := by linarith
  exact le_of_mul_le_mul_left h2 (sub_pos.mpr hh_lt)

private lemma real_midpoint_offset_bound {R r h s : ℝ} (hR : 0 < R) (hh_nonneg : 0 ≤ h)
    (hh_lt : h < R) (hs_nonneg : 0 ≤ s) (hs_sq : s ^ 2 = R ^ 2 - r ^ 2)
    (hsum : 4 * R * h ^ 2 ≤ 2 * h * (r ^ 2 + h ^ 2)) :
    h ≤ R - s := by
  by_cases hh0 : h = 0
  · rw [hh0]
    nlinarith [hs_sq, hs_nonneg, hR, sq_nonneg r]
  · have hh_pos : 0 < h := lt_of_le_of_ne hh_nonneg (Ne.symm hh0)
    have hquad : 0 ≤ (2 * h) * (h ^ 2 - 2 * R * h + r ^ 2) := by linarith
    have hquad' : 0 ≤ h ^ 2 - 2 * R * h + r ^ 2 :=
      le_of_mul_le_mul_left (by simpa only [mul_zero] using hquad) (by positivity)
    have hfact : (R - s - h) * (R + s - h) = h ^ 2 - 2 * R * h + r ^ 2 := by nlinarith [hs_sq]
    have hpos2 : 0 < R + s - h := by linarith
    have hnonneg : 0 ≤ R - s - h := by nlinarith [hfact, hquad', hpos2]
    linarith

private lemma midpoint_nearestPointProj_aux {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) (hpq : ‖a - b‖ ≤ 2 * R * Real.sin α) :
    nearestPointProj S ((1 / 2 : ℝ) • (a + b)) ∈ S ∧
      ‖a - nearestPointProj S ((1 / 2 : ℝ) • (a + b))‖ ≤ 2 * R * Real.sin (α / 2) ∧
      ‖(1 / 2 : ℝ) • (a + b) - nearestPointProj S ((1 / 2 : ℝ) • (a + b))‖ ≤
        2 * R * Real.sin (α / 2) ^ 2 := by
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hsin_lt_one : Real.sin α < 1 := by
    have hsq : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    nlinarith [sq_pos_of_pos hcos_pos]
  set r : ℝ := ‖a - b‖ / 2
  have hr₀ : 0 ≤ r := by positivity
  have hr_le : r ≤ R * Real.sin α := by dsimp [r]; linarith
  have hr_lt : r < R := hr_le.trans_lt (mul_lt_of_lt_one_right hR hsin_lt_one)
  set m : V := (1 / 2 : ℝ) • (a + b)
  have ham : a - m = (1 / 2 : ℝ) • (a - b) := by simp only [m]; module
  have hbm : b - m = -((1 / 2 : ℝ) • (a - b)) := by simp only [m]; module
  have hma_norm : ‖m - a‖ = r := by
    rw [norm_sub_rev, ham, norm_smul, Real.norm_of_nonneg (by positivity)]
    change (1 / 2 : ℝ) * ‖a - b‖ = ‖a - b‖ / 2
    ring
  have hinf_le : infDist m S ≤ r :=
    (infDist_le_dist_of_mem ha).trans_eq (by rw [dist_eq_norm, hma_norm])
  have hm_unp : m ∈ unpSet S :=
    infDist_lt_subset_unpSet_of_le_federerReachEdist ⟨a, ha⟩ hS hreach (hinf_le.trans_lt hr_lt)
  set m' : V := nearestPointProj S m
  have hm'_proj : m' ∈ metricProjSet S m := nearestPointProj_mem_metricProjSet_of_mem_unpSet hm_unp
  have hm'_mem : m' ∈ S := nearestPointProj_mem_of_mem_unpSet hm_unp
  have hh_eq : ‖m - m'‖ = infDist m S := by
    rw [← dist_eq_norm]
    exact dist_nearestPointProj_of_mem_unpSet hm_unp
  set h : ℝ := ‖m - m'‖
  have hh_def : h = ‖m - m'‖ := rfl
  have hh_nonneg : 0 ≤ h := norm_nonneg _
  have hh_le : h ≤ r := hh_eq ▸ hinf_le
  have hh_lt : h < R := hh_le.trans_lt hr_lt
  have hm'_norm : m - m' ∈ federerNormalCone S m' :=
    sub_mem_federerNormalCone_of_mem_metricProjSet hm'_proj
  have hinner_reach := (ofReal_le_federerReachEdist_iff_inner_le hR).mp hreach
  have ha_in : 2 * ⟪m - m', a - m'⟫ ≤ (h / R) * ‖a - m'‖ ^ 2 :=
    hinner_reach m' hm'_mem a ha (m - m') hm'_norm
  have hb_in : 2 * ⟪m - m', b - m'⟫ ≤ (h / R) * ‖b - m'‖ ^ 2 :=
    hinner_reach m' hm'_mem b hb (m - m') hm'_norm
  have h_am_norm : ‖a - m‖ = r := by rw [norm_sub_rev]; exact hma_norm
  have ha_sq : ‖a - m'‖ ^ 2 = r ^ 2 + h ^ 2 + 2 * ⟪m - m', a - m⟫ := by
    rw [show a - m' = (a - m) + (m - m') by abel, norm_add_sq_real, h_am_norm,
      real_inner_comm (a - m) (m - m'), hh_def]
    ring
  have hb_sq : ‖b - m'‖ ^ 2 = r ^ 2 + h ^ 2 - 2 * ⟪m - m', a - m⟫ := by
    rw [show b - m' = (m - m') - (a - m) by rw [ham]; simp only [m]; module,
      norm_sub_sq_real, h_am_norm, hh_def]
    ring
  have h_inner_a : 2 * ⟪m - m', a - m'⟫ = ‖a - m'‖ ^ 2 + h ^ 2 - r ^ 2 := by
    have hsplit : ⟪m - m', a - m'⟫ = ⟪m - m', a - m⟫ + h ^ 2 := by
      rw [show a - m' = (a - m) + (m - m') by abel, inner_add_right,
        real_inner_self_eq_norm_sq, hh_def]
    linarith [ha_sq, hsplit]
  have hmul_a : (R - h) * ‖a - m'‖ ^ 2 ≤ R * (r ^ 2 - h ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left ha_in hR.le
    rw [h_inner_a, show R * ((h / R) * ‖a - m'‖ ^ 2) = h * ‖a - m'‖ ^ 2 by
      field_simp [hR.ne']] at h1
    linarith
  set s : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = R ^ 2 - r ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith) hr_lt.le))
  have h_chord_sq : ‖a - m'‖ ^ 2 ≤ 2 * R * (R - s) :=
    real_chord_alg_bound hR hh_lt hs_sq hmul_a
  have h_mid_dist : h ≤ R - s := by
    have hsum_in : 2 * ⟪m - m', a - m'⟫ + 2 * ⟪m - m', b - m'⟫ = 4 * h ^ 2 := by
      have hvec : (a - m') + (b - m') = (2 : ℝ) • (m - m') := by simp only [m]; module
      rw [← mul_add, ← inner_add_right, hvec, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hh_def]
      ring
    have hmul_sum := mul_le_mul_of_nonneg_left (add_le_add ha_in hb_in) hR.le
    have hnorm_sum : ‖a - m'‖ ^ 2 + ‖b - m'‖ ^ 2 = 2 * r ^ 2 + 2 * h ^ 2 := by
      linarith [ha_sq, hb_sq]
    rw [hsum_in, ← mul_add, hnorm_sum,
      show R * ((h / R) * (2 * r ^ 2 + 2 * h ^ 2)) = 2 * h * (r ^ 2 + h ^ 2) by
        field_simp [hR.ne']] at hmul_sum
    exact real_midpoint_offset_bound hR hh_nonneg hh_lt hs_nonneg hs_sq (by linarith)
  have hs_ge : R * Real.cos α ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsin_nonneg : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα₀ (by linarith [Real.pi_pos])
    have hsq_r : r ^ 2 ≤ (R * Real.sin α) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hR.le hsin_nonneg]) hr_le
    have hcos_sq : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := Real.cos_sq' α
    calc (R * Real.cos α) ^ 2 = R ^ 2 * (1 - Real.sin α ^ 2) := by rw [mul_pow, hcos_sq]
      _ = R ^ 2 - (R * Real.sin α) ^ 2 := by ring
      _ ≤ R ^ 2 - r ^ 2 := by linarith
  have hcos_half : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hsq
    linarith
  have hRs_le : R - s ≤ 2 * R * Real.sin (α / 2) ^ 2 := by
    have h1 : R - s ≤ R * (1 - Real.cos α) := by linarith
    rw [hcos_half] at h1
    linarith
  have hsin_half_nonneg : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h_am'_le : ‖a - m'‖ ≤ 2 * R * Real.sin (α / 2) := by
    have hsq : ‖a - m'‖ ^ 2 ≤ (2 * R * Real.sin (α / 2)) ^ 2 := by
      calc ‖a - m'‖ ^ 2 ≤ 2 * R * (R - s) := h_chord_sq
        _ ≤ 2 * R * (2 * R * Real.sin (α / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hRs_le (by positivity)
        _ = (2 * R * Real.sin (α / 2)) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg (a - m')),
      ← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 2 * R) hsin_half_nonneg)]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hm'_mem, h_am'_le, h_mid_dist.trans hRs_le⟩

/-- One-step midpoint nearest-point projection lemma: if $S \subseteq V$ is closed with
$\mathrm{ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$) and $p, q \in S$ satisfy
$\|p - q\| \le 2 R \sin \alpha$ with $0 \le \alpha < \pi / 2$, then the nearest-point projection
$m' = \pi_S(\frac{1}{2}(p + q))$ lies in $S$ and satisfies
$\|p - m'\| \le 2 R \sin(\alpha / 2)$, $\|q - m'\| \le 2 R \sin(\alpha / 2)$, and
$\|\frac{1}{2}(p + q) - m'\| \le 2 R \sin(\alpha / 2)^2$. -/
theorem midpoint_nearestPointProj_dist_le {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) (hpq : ‖p - q‖ ≤ 2 * R * Real.sin α) :
    nearestPointProj S ((1 / 2 : ℝ) • (p + q)) ∈ S ∧
      ‖p - nearestPointProj S ((1 / 2 : ℝ) • (p + q))‖ ≤ 2 * R * Real.sin (α / 2) ∧
      ‖q - nearestPointProj S ((1 / 2 : ℝ) • (p + q))‖ ≤ 2 * R * Real.sin (α / 2) ∧
      ‖(1 / 2 : ℝ) • (p + q) - nearestPointProj S ((1 / 2 : ℝ) • (p + q))‖ ≤
        2 * R * Real.sin (α / 2) ^ 2 := by
  obtain ⟨hp1, hp2, hp3⟩ := midpoint_nearestPointProj_aux hS hR hreach hp hq hα₀ hα hpq
  have hqp : ‖q - p‖ ≤ 2 * R * Real.sin α := by rwa [norm_sub_rev]
  have hq2 := (midpoint_nearestPointProj_aux hS hR hreach hq hp hα₀ hα hqp).2.1
  rw [add_comm q p] at hq2
  exact ⟨hp1, hp2, hq2, hp3⟩

end MidpointProjection

/-! ### Dyadic refinement and piecewise linear approximation -/

section DyadicRefinement

private noncomputable def dyadicNode {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : Set V) (p q : V) : ℕ → ℕ → V
  | 0, k => if k = 0 then p else q
  | n + 1, k =>
      if k % 2 = 0 then dyadicNode S p q n (k / 2)
      else nearestPointProj S
        ((1 / 2 : ℝ) • (dyadicNode S p q n (k / 2) + dyadicNode S p q n (k / 2 + 1)))

private lemma dyadicNode_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set V) (p q : V) (n : ℕ) : dyadicNode S p q n 0 = p := by
  induction n with
  | zero => simp [dyadicNode]
  | succ n ih => simp [dyadicNode, ih]

private lemma dyadicNode_pow_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set V) (p q : V) (n : ℕ) : dyadicNode S p q n (2 ^ n) = q := by
  induction n with
  | zero => simp [dyadicNode]
  | succ n ih =>
      have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by simp [pow_succ']
      simp [dyadicNode, hdiv, ih]

private lemma dyadicNode_succ_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set V) (p q : V) (n k : ℕ) :
    dyadicNode S p q (n + 1) (2 * k) = dyadicNode S p q n k := by
  simp [dyadicNode]

private lemma dyadicNode_succ_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set V) (p q : V) (n k : ℕ) :
    dyadicNode S p q (n + 1) (2 * k + 1) =
      nearestPointProj S ((1 / 2 : ℝ) • (dyadicNode S p q n k + dyadicNode S p q n (k + 1))) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [dyadicNode, hdiv]

private lemma dyadicNode_mem_and_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [ProperSpace V] {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hpq : ‖p - q‖ ≤ 2 * R * Real.sin θ) :
    ∀ n : ℕ, (∀ k ≤ 2 ^ n, dyadicNode S p q n k ∈ S) ∧
      (∀ k < 2 ^ n,
        ‖dyadicNode S p q n k - dyadicNode S p q n (k + 1)‖ ≤ 2 * R * Real.sin (θ / 2 ^ n)) := by
  intro n
  induction n with
  | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
          simp [dyadicNode, hp, hq]
      · obtain rfl : k = 0 := by omega
        simpa [dyadicNode] using hpq
  | succ n ih =>
      obtain ⟨ih_mem, ih_norm⟩ := ih
      have hα₀ : 0 ≤ θ / 2 ^ n := div_nonneg hθ₀ (by positivity)
      have hα : θ / 2 ^ n < Real.pi / 2 :=
        (div_le_self hθ₀ (one_le_pow₀ one_le_two)).trans_lt hθ
      have hhalf : (θ / 2 ^ n) / 2 = θ / 2 ^ (n + 1) := by rw [pow_succ]; ring
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
        · have hdiv : k / 2 ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          simpa [dyadicNode, hmod] using ih_mem (k / 2) hdiv
        · have hk_lt : k < 2 ^ (n + 1) := by
            have heven : 2 ^ (n + 1) % 2 = 0 := by simp [pow_succ']
            omega
          have hdiv_lt : k / 2 < 2 ^ n := by rw [pow_succ'] at hk_lt; omega
          have hstep := midpoint_nearestPointProj_dist_le hS hR hreach (ih_mem (k / 2) hdiv_lt.le)
            (ih_mem (k / 2 + 1) hdiv_lt) hα₀ hα (ih_norm (k / 2) hdiv_lt)
          simpa [dyadicNode, hmod] using hstep.1
      · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
        · have hk_eq : k = 2 * (k / 2) := by omega
          have hj_lt : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
          have hstep := midpoint_nearestPointProj_dist_le hS hR hreach (ih_mem (k / 2) hj_lt.le)
            (ih_mem (k / 2 + 1) hj_lt) hα₀ hα (ih_norm (k / 2) hj_lt)
          rw [hk_eq, dyadicNode_succ_even, dyadicNode_succ_odd, ← hhalf]
          exact hstep.2.1
        · have hk_eq : k = 2 * (k / 2) + 1 := by omega
          have hj_lt : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
          have hstep := midpoint_nearestPointProj_dist_le hS hR hreach (ih_mem (k / 2) hj_lt.le)
            (ih_mem (k / 2 + 1) hj_lt) hα₀ hα (ih_norm (k / 2) hj_lt)
          rw [hk_eq, show 2 * (k / 2) + 1 + 1 = 2 * (k / 2 + 1) by ring,
            dyadicNode_succ_odd, dyadicNode_succ_even, ← hhalf, norm_sub_rev]
          exact hstep.2.2.1

private lemma dyadicNode_mid_dist_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [ProperSpace V] {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hpq : ‖p - q‖ ≤ 2 * R * Real.sin θ) :
    ∀ n k : ℕ, k < 2 ^ n →
      dist (dyadicNode S p q (n + 1) (2 * k + 1))
        ((1 / 2 : ℝ) • (dyadicNode S p q n k + dyadicNode S p q n (k + 1))) ≤
        2 * R * Real.sin (θ / 2 ^ (n + 1)) ^ 2 := by
  intro n k hk
  have hinv := dyadicNode_mem_and_norm_le hS hR hreach hp hq hθ₀ hθ hpq n
  have hα₀ : 0 ≤ θ / 2 ^ n := div_nonneg hθ₀ (by positivity)
  have hα : θ / 2 ^ n < Real.pi / 2 :=
    (div_le_self hθ₀ (one_le_pow₀ one_le_two)).trans_lt hθ
  have hstep := midpoint_nearestPointProj_dist_le hS hR hreach (hinv.1 k hk.le)
    (hinv.1 (k + 1) hk) hα₀ hα (hinv.2 k hk)
  rw [dyadicNode_succ_odd, dist_comm, dist_eq_norm]
  have hhalf : (θ / 2 ^ n) / 2 = θ / 2 ^ (n + 1) := by rw [pow_succ]; ring
  exact hhalf ▸ hstep.2.2.2

private noncomputable def dyadicInterp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : ℕ → (ℕ → V) → ℝ → V
  | 0, u, t => AffineMap.lineMap (u 0) (u 1) (max (0 : ℝ) (min 1 t))
  | n + 1, u, t =>
      if t ≤ 1 / 2 then dyadicInterp n u (2 * t)
      else dyadicInterp n (fun k ↦ u (2 ^ n + k)) (2 * t - 1)

private lemma dyadicInterp_of_le_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℕ → V) {t : ℝ} (ht : t ≤ 0) : dyadicInterp n u t = u 0 := by
  induction n generalizing u t with
  | zero =>
      rw [dyadicInterp, min_eq_right (ht.trans zero_le_one), max_eq_left ht,
        AffineMap.lineMap_apply_zero]
  | succ n ih =>
      rw [dyadicInterp, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : t ≤ 1 / 2) h]
      exact ih u (by linarith)

private lemma dyadicInterp_of_one_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℕ → V) {t : ℝ} (ht : 1 ≤ t) : dyadicInterp n u t = u (2 ^ n) := by
  induction n generalizing u t with
  | zero =>
      rw [dyadicInterp, min_eq_left ht, max_eq_right zero_le_one, AffineMap.lineMap_apply_one,
        pow_zero]
  | succ n ih =>
      rw [dyadicInterp, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ih (fun k ↦ u (2 ^ n + k)) (by linarith), pow_succ', two_mul]

private lemma continuous_dyadicInterp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℕ → V) : Continuous (dyadicInterp n u) := by
  induction n generalizing u with
  | zero =>
      simp only [dyadicInterp, AffineMap.lineMap_apply_module]
      fun_prop
  | succ n ih =>
      refine Continuous.if_le ((ih u).comp (by fun_prop))
        ((ih (fun k ↦ u (2 ^ n + k))).comp (by fun_prop)) continuous_id continuous_const ?_
      intro t ht
      rw [ht]
      norm_num
      rw [dyadicInterp_of_one_le n u le_rfl, dyadicInterp_of_le_zero n _ le_rfl, add_zero]

private lemma eVariationOn_dyadicInterp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℕ → V) :
    eVariationOn (dyadicInterp n u) (Icc 0 1) =
      ∑ k ∈ Finset.range (2 ^ n), edist (u k) (u (k + 1)) := by
  induction n generalizing u with
  | zero =>
      have heq : EqOn (dyadicInterp 0 u) (AffineMap.lineMap (u 0) (u 1)) (Icc 0 1) := fun t ht ↦ by
        rw [dyadicInterp, min_eq_right ht.2, max_eq_right ht.1]
      rw [eVariationOn.eq_of_eqOn heq,
        (TauCeti.isGeodesicSegment_lineMap (u 0) (u 1)).eVariationOn_eq]
      simp
  | succ n ih =>
      have hadd := eVariationOn.Icc_add_Icc (dyadicInterp (n + 1) u) (s := univ)
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
      simp only [univ_inter] at hadd
      rw [← hadd]
      have heqL : EqOn (dyadicInterp (n + 1) u) (dyadicInterp n u ∘ fun t : ℝ ↦ 2 * t)
          (Icc 0 (1 / 2)) := fun t ht ↦ by
        rw [Function.comp_apply, dyadicInterp, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
      have heqR : EqOn (dyadicInterp (n + 1) u)
          (dyadicInterp n (fun k ↦ u (2 ^ n + k)) ∘ fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2) 1) := by
        intro t ht
        rw [Function.comp_apply, dyadicInterp]
        split_ifs with hle
        · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
          rw [ht_eq]
          norm_num
          rw [dyadicInterp_of_one_le n u le_rfl, dyadicInterp_of_le_zero n _ le_rfl, add_zero]
        · rfl
      have himL : (fun t : ℝ ↦ 2 * t) '' Icc 0 (1 / 2) = Icc 0 1 := by
        ext y
        simp only [mem_image, mem_Icc]
        exact ⟨by rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith,
          fun ⟨hy0, hy1⟩ ↦ ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have himR : (fun t : ℝ ↦ 2 * t - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
        ext y
        simp only [mem_image, mem_Icc]
        exact ⟨by rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith,
          fun ⟨hy0, hy1⟩ ↦ ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hvarL : eVariationOn (dyadicInterp (n + 1) u) (Icc 0 (1 / 2)) =
          eVariationOn (dyadicInterp n u) (Icc 0 1) := by
        rw [eVariationOn.eq_of_eqOn heqL,
          eVariationOn.comp_eq_of_monotoneOn (dyadicInterp n u) (fun t : ℝ ↦ 2 * t)
            (fun _ _ _ _ h ↦ by linarith),
          himL]
      have hvarR : eVariationOn (dyadicInterp (n + 1) u) (Icc (1 / 2) 1) =
          eVariationOn (dyadicInterp n (fun k ↦ u (2 ^ n + k))) (Icc 0 1) := by
        rw [eVariationOn.eq_of_eqOn heqR,
          eVariationOn.comp_eq_of_monotoneOn (dyadicInterp n (fun k ↦ u (2 ^ n + k)))
            (fun t : ℝ ↦ 2 * t - 1) (fun _ _ _ _ h ↦ by linarith),
          himR]
      rw [hvarL, hvarR, ih u, ih (fun k ↦ u (2 ^ n + k)), pow_succ', two_mul,
        Finset.sum_range_add]
      simp_rw [Nat.add_assoc]

private lemma exists_dist_dyadicInterp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℕ → V) {D : ℝ} (hD : ∀ k < 2 ^ n, dist (u k) (u (k + 1)) ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k ≤ 2 ^ n, dist (dyadicInterp n u t) (u k) ≤ D := by
  induction n generalizing u t with
  | zero =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [dyadicInterp, min_eq_right ht.2, max_eq_right ht.1, dist_eq_norm,
        AffineMap.lineMap_apply_module]
      rw [show (1 - t) • u 0 + t • u 1 - u 0 = t • (u 1 - u 0) by module, norm_smul,
        Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm (u 1) (u 0)]
      have hD0 : dist (u 0) (u 1) ≤ D := hD 0 (by norm_num)
      exact (mul_le_mul ht.2 hD0 dist_nonneg zero_le_one).trans_eq (one_mul D)
  | succ n ih =>
      by_cases hle : t ≤ 1 / 2
      · rw [dyadicInterp, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        obtain ⟨k, hk_le, hk_dist⟩ := ih u (t := 2 * t)
          (fun k hk ↦ hD k (hk.trans_le (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)))
          ⟨by linarith [ht.1], by linarith⟩
        exact ⟨k, hk_le.trans (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _), hk_dist⟩
      · have hgt : 1 / 2 < t := lt_of_not_ge hle
        rw [dyadicInterp, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        obtain ⟨k, hk_le, hk_dist⟩ := ih (fun k ↦ u (2 ^ n + k)) (t := 2 * t - 1)
          (fun k hk ↦ by
            rw [show 2 ^ n + (k + 1) = (2 ^ n + k) + 1 by omega]
            exact hD (2 ^ n + k) (by rw [pow_succ', two_mul]; omega))
          ⟨by linarith, by linarith [ht.2]⟩
        exact ⟨2 ^ n + k, by rw [pow_succ', two_mul]; omega, hk_dist⟩

private lemma dist_dyadicInterp_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u₀ u₁ : ℕ → V) {δ : ℝ} (heven : ∀ k ≤ 2 ^ n, u₁ (2 * k) = u₀ k)
    (hmid : ∀ k < 2 ^ n, dist (u₁ (2 * k + 1)) ((1 / 2 : ℝ) • (u₀ k + u₀ (k + 1))) ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (dyadicInterp (n + 1) u₁ t) (dyadicInterp n u₀ t) ≤ δ := by
  induction n generalizing u₀ u₁ t with
  | zero =>
      have hu₀ : u₁ 0 = u₀ 0 := by simpa using heven 0 (Nat.zero_le _)
      have hu₂ : u₁ 2 = u₀ 1 := by simpa using heven 1 (by norm_num)
      have hmid0 : dist (u₁ 1) ((1 / 2 : ℝ) • (u₀ 0 + u₀ 1)) ≤ δ := by
        simpa using hmid 0 (by norm_num)
      set m : V := (1 / 2 : ℝ) • (u₀ 0 + u₀ 1)
      have h0_eq : dyadicInterp 0 u₀ t = AffineMap.lineMap (u₀ 0) (u₀ 1) t := by
        rw [dyadicInterp, min_eq_right ht.2, max_eq_right ht.1]
      by_cases hle : t ≤ 1 / 2
      · have ht2 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        have h1_eq : dyadicInterp (0 + 1) u₁ t =
            AffineMap.lineMap (u₀ 0) (u₁ 1) (2 * t) := by
          simp only [dyadicInterp, hle, ↓reduceIte, min_eq_right ht2.2, max_eq_right ht2.1, hu₀]
        rw [h1_eq, h0_eq, dist_eq_norm, AffineMap.lineMap_apply_module,
          AffineMap.lineMap_apply_module]
        have hdiff : ((1 - 2 * t) • u₀ 0 + (2 * t) • u₁ 1) - ((1 - t) • u₀ 0 + t • u₀ 1) =
            (2 * t) • (u₁ 1 - m) := by
          simp only [m]
          module
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht2.1, ← dist_eq_norm]
        exact (mul_le_mul ht2.2 hmid0 dist_nonneg zero_le_one).trans_eq (one_mul δ)
      · have hgt : 1 / 2 < t := lt_of_not_ge hle
        have ht2 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        have h1_eq : dyadicInterp (0 + 1) u₁ t =
            AffineMap.lineMap (u₁ 1) (u₀ 1) (2 * t - 1) := by
          simp only [dyadicInterp, hle, ↓reduceIte, min_eq_right ht2.2, max_eq_right ht2.1,
            pow_zero]
          rw [show (1 + 1 : ℕ) = 2 by rfl, hu₂]
        rw [h1_eq, h0_eq, dist_eq_norm, AffineMap.lineMap_apply_module,
          AffineMap.lineMap_apply_module]
        have hdiff : ((1 - (2 * t - 1)) • u₁ 1 + (2 * t - 1) • u₀ 1) -
            ((1 - t) • u₀ 0 + t • u₀ 1) = (2 - 2 * t) • (u₁ 1 - m) := by
          simp only [m]
          module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [ht2.2]), ← dist_eq_norm]
        exact (mul_le_mul (by linarith [ht2.1] : 2 - 2 * t ≤ 1) hmid0 dist_nonneg
          zero_le_one).trans_eq (one_mul δ)
  | succ n ih =>
      by_cases hle : t ≤ 1 / 2
      · simp only [dyadicInterp, hle, ↓reduceIte]
        refine ih u₀ u₁ (fun k hk ↦ heven k (hk.trans (by
          rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)))
          (fun k hk ↦ hmid k (hk.trans_le (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)))
          ⟨by linarith [ht.1], by linarith⟩
      · have hgt : 1 / 2 < t := lt_of_not_ge hle
        simp only [dyadicInterp, hle, ↓reduceIte]
        refine ih (fun k ↦ u₀ (2 ^ n + k)) (fun k ↦ u₁ (2 ^ (n + 1) + k)) ?_ ?_
          ⟨by linarith, by linarith [ht.2]⟩
        · intro k hk
          rw [show 2 ^ (n + 1) + 2 * k = 2 * (2 ^ n + k) by rw [pow_succ']; ring]
          exact heven (2 ^ n + k) (by rw [pow_succ', two_mul]; omega)
        · intro k hk
          rw [show 2 ^ (n + 1) + (2 * k + 1) = 2 * (2 ^ n + k) + 1 by rw [pow_succ']; ring,
            show 2 ^ n + (k + 1) = (2 ^ n + k) + 1 by omega]
          exact hmid (2 ^ n + k) (by rw [pow_succ', two_mul]; omega)

end DyadicRefinement

/-! ### Geodesic path existence and intrinsic distance reach inequalities -/

section IntrinsicReachBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

/-- For a closed subset $S \subseteq V$ with $\mathrm{ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$
($R > 0$) and any $p, q \in S$ with $\|p - q\| < 2 R$, there exists a continuous path in $S$
joining $p$ to $q$ of total variation at most $2 R \arcsin(\|p - q\| / (2 R))$. -/
theorem exists_path_eVariationOn_le_of_le_federerReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    ∃ γ : Path (⟨p, hp⟩ : S) ⟨q, hq⟩,
      eVariationOn γ Set.univ ≤ ENNReal.ofReal (2 * R * Real.arcsin (‖p - q‖ / (2 * R))) := by
  set θ : ℝ := Real.arcsin (‖p - q‖ / (2 * R))
  have hdiv_nonneg : 0 ≤ ‖p - q‖ / (2 * R) := by positivity
  have hdiv_lt_one : ‖p - q‖ / (2 * R) < 1 := (div_lt_one (by positivity)).mpr hpq
  have hθ₀ : 0 ≤ θ := Real.arcsin_nonneg.mpr hdiv_nonneg
  have hθ : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hdiv_lt_one
  have hpq_eq : ‖p - q‖ = 2 * R * Real.sin θ := by
    rw [show Real.sin θ = ‖p - q‖ / (2 * R) from
      Real.sin_arcsin (by linarith) hdiv_lt_one.le]
    field_simp [(by positivity : 2 * R ≠ 0)]
  set u : ℕ → ℕ → V := dyadicNode S p q
  have hnode := dyadicNode_mem_and_norm_le hS hR hreach hp hq hθ₀ hθ hpq_eq.le
  set F : ℕ → ℝ → V := fun n t ↦ dyadicInterp n (u n) (max (0 : ℝ) (min 1 t))
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦
    (continuous_dyadicInterp n (u n)).comp (by fun_prop)
  set C : ℝ := R * θ ^ 2 / 2
  have hF_step : ∀ n : ℕ, ∀ t : ℝ, dist (F n t) (F (n + 1) t) ≤ C * (1 / 4 : ℝ) ^ n := by
    intro n t
    set s : ℝ := max (0 : ℝ) (min 1 t)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [dist_comm]
    have hdiff := dist_dyadicInterp_sub_le n (u n) (u (n + 1))
      (fun k _ ↦ dyadicNode_succ_even S p q n k)
      (fun k hk ↦ dyadicNode_mid_dist_le hS hR hreach hp hq hθ₀ hθ hpq_eq.le n k hk) hs
    have hsin_le : Real.sin (θ / 2 ^ (n + 1)) ≤ θ / 2 ^ (n + 1) :=
      Real.sin_le (div_nonneg hθ₀ (by positivity))
    have hsin_nonneg : 0 ≤ Real.sin (θ / 2 ^ (n + 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hθ₀ (by positivity))
        ((div_le_self hθ₀ (one_le_pow₀ one_le_two)).trans (by linarith [Real.pi_pos]))
    have hpow_le : Real.sin (θ / 2 ^ (n + 1)) ^ 2 ≤ (θ / 2 ^ (n + 1)) ^ 2 := by nlinarith
    have hbound : 2 * R * Real.sin (θ / 2 ^ (n + 1)) ^ 2 ≤ C * (1 / 4 : ℝ) ^ n := by
      have h1 : 2 * R * Real.sin (θ / 2 ^ (n + 1)) ^ 2 ≤ 2 * R * (θ / 2 ^ (n + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      refine h1.trans_eq ?_
      dsimp [C]
      rw [div_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ, one_div, inv_pow]
      ring
    exact hdiff.trans hbound
  have h_conv : ∀ t : ℝ, ∃ x : V, Tendsto (fun n ↦ F n t) atTop (𝓝 x) := fun t ↦
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4 : ℝ) C (by norm_num) (fun n ↦ hF_step n t))
  let g : ℝ → V := fun t ↦ limUnder atTop (fun n ↦ F n t)
  have hg_tend : ∀ t : ℝ, Tendsto (fun n ↦ F n t) atTop (𝓝 (g t)) := fun t ↦
    tendsto_nhds_limUnder (h_conv t)
  have hg_unif : TendstoUniformly F g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hrate : Tendsto (fun n : ℕ ↦ C * (1 / 4 : ℝ) ^ n / (1 - 1 / 4)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C).div_const (1 - 1 / 4 : ℝ)
    filter_upwards [hrate.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) C (by norm_num)
      (fun m ↦ hF_step m t) (hg_tend t) n).trans_lt hn
  have hg_cont : Continuous g := hg_unif.continuous (Eventually.of_forall hF_cont).frequently
  have hg0 : g 0 = p := by
    have hconst : (fun n : ℕ ↦ F n 0) = fun _ ↦ p := funext fun n ↦ by
      simp [F, dyadicInterp_of_le_zero, dyadicNode_zero, u]
    exact tendsto_nhds_unique (hg_tend 0) (by simp [hconst])
  have hg1 : g 1 = q := by
    have hconst : (fun n : ℕ ↦ F n 1) = fun _ ↦ q := funext fun n ↦ by
      simp [F, dyadicInterp_of_one_le, dyadicNode_pow_two, u]
    exact tendsto_nhds_unique (hg_tend 1) (by simp [hconst])
  have hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ S := by
    intro t ht
    have hnode_dist : ∀ n : ℕ, ∃ k ≤ 2 ^ n,
        dist (F n t) (u n k) ≤ 2 * R * Real.sin (θ / 2 ^ n) := by
      intro n
      have hs : max (0 : ℝ) (min 1 t) = t := by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      rw [show F n t = dyadicInterp n (u n) t by simp [F, hs]]
      exact exists_dist_dyadicInterp_le n (u n)
        (fun k hk ↦ by rw [dist_eq_norm]; exact (hnode n).2 k hk) ht
    choose k hk_le hk_dist using hnode_dist
    have h_seq_mem : ∀ n : ℕ, u n (k n) ∈ S := fun n ↦ (hnode n).1 (k n) (hk_le n)
    have h_dist_tend : Tendsto (fun n : ℕ ↦ dist (F n t) (u n (k n))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * R * θ)))
        (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      have hsin : Real.sin (θ / 2 ^ n) ≤ θ / 2 ^ n :=
        Real.sin_le (div_nonneg hθ₀ (by positivity))
      refine (hk_dist n).trans ?_
      calc 2 * R * Real.sin (θ / 2 ^ n) ≤ 2 * R * (θ / 2 ^ n) :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = 2 * R * θ * (2 ^ n)⁻¹ := by ring
    have hu_tend : Tendsto (fun n ↦ u n (k n)) atTop (𝓝 (g t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hsum :
          Tendsto (fun n ↦ dist (F n t) (g t) + dist (F n t) (u n (k n))) atTop (𝓝 0) := by
        simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp (hg_tend t)).add h_dist_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      rw [dist_comm (u n (k n)) (g t)]
      exact (dist_triangle_left (g t) (u n (k n)) (F n t)).trans_eq
        (by rw [dist_comm (F n t) (g t)])
    exact hS.mem_of_tendsto hu_tend (Eventually.of_forall h_seq_mem)
  have hF_var : ∀ n : ℕ, eVariationOn (F n) (Icc 0 1) ≤ ENNReal.ofReal (2 * R * θ) := by
    intro n
    have heq : EqOn (F n) (dyadicInterp n (u n)) (Icc 0 1) := fun t ht ↦ by
      simp [F, min_eq_right ht.2, max_eq_right ht.1]
    rw [eVariationOn.eq_of_eqOn heq, eVariationOn_dyadicInterp]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        edist (u n k) (u n (k + 1)) ≤ ENNReal.ofReal (2 * R * (θ / 2 ^ n)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal ((hnode n).2 k hk |>.trans
        (mul_le_mul_of_nonneg_left (Real.sin_le (div_nonneg hθ₀ (by positivity))) (by positivity)))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat]
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ n * (2 * R * (θ / 2 ^ n)) = 2 * R * θ by field_simp [hpow_ne]]
  have hg_var : eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal (2 * R * θ) := by
    by_contra! hlt
    obtain ⟨n, hn⟩ :=
      (eVariationOn.lowerSemicontinuous_aux (fun t _ ↦ hg_tend t) hlt).exists
    exact not_lt_of_ge (hF_var n) hn
  let γ : Path (⟨p, hp⟩ : S) ⟨q, hq⟩ :=
    { toFun := fun t : I ↦ ⟨g t, hg_mem t t.2⟩
      continuous_toFun := (hg_cont.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hg0
      target' := Subtype.ext hg1 }
  refine ⟨γ, ?_⟩
  have hvar_sub : eVariationOn γ Set.univ = eVariationOn g (Icc 0 1) := by
    change eVariationOn (fun t : I ↦ g t) Set.univ = eVariationOn g (Icc 0 1)
    rw [show (fun t : I ↦ g t) = g ∘ Subtype.val by rfl,
      eVariationOn.comp_eq_of_monotoneOn g Subtype.val (fun _ _ _ _ h ↦ h),
      image_univ, Subtype.range_coe_subtype]
    rfl
  exact hvar_sub.symm ▸ hg_var

/-- Intrinsic extended distance reach bound: for a closed subset $S \subseteq V$ with
$\mathrm{ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$) and $p, q \in S$ with
$\|p - q\| < 2 R$, $d_S(p, q) \le \mathrm{ofReal}(2 R \arcsin(\|p - q\| / (2 R)))$. -/
theorem intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≤
      ENNReal.ofReal (2 * R * Real.arcsin (‖p - q‖ / (2 * R))) := by
  obtain ⟨γ, hγ⟩ :=
    exists_path_eVariationOn_le_of_le_federerReachEdist hS hR hreach hp hq hpq
  exact γ.intrinsicEDist_le_eVariationOn.trans hγ

/-- Finiteness of the intrinsic extended distance between points $p, q \in S$ of a closed subset
$S \subseteq V$ satisfying $\|p - q\| < 2 R$ and $\mathrm{ofReal}(R) \le
\mathrm{reach}_{\mathrm{e}}(S)$. -/
theorem intrinsicEDist_ne_top_of_le_federerReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist hS hR hreach hp hq hpq)

/-- Two-sided real intrinsic distance comparison under Federer reach: for closed $S \subseteq V$
with $\mathrm{ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$ ($R > 0$) and $p, q \in S$ with
$\|p - q\| < 2 R$,
$\|p - q\| \le d_S(p, q) \le 2 R \arcsin(\|p - q\| / (2 R))$. -/
theorem dist_le_intrinsicDist_and_arcsin_of_le_federerReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    ‖p - q‖ ≤ (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ∧
      (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ≤
        2 * R * Real.arcsin (‖p - q‖ / (2 * R)) := by
  have hle := intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist hS hR hreach hp hq hpq
  have hne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨?_, ?_⟩
  · have hlow := ENNReal.toReal_mono hne_top (edist_le_intrinsicEDist_sub hp hq)
    simpa [edist_dist, dist_eq_norm] using hlow
  · exact ENNReal.toReal_le_of_le_ofReal (by
      exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))) hle

/-- Real Federer reach specialization: for closed $S \subseteq V$ with $0 < \mathrm{reach}(S)$ and
$p, q \in S$ satisfying $\|p - q\| < 2\,\mathrm{reach}(S)$,
$d_S(p, q) \le \mathrm{ofReal}(2\,\mathrm{reach}(S)
\arcsin(\|p - q\| / (2\,\mathrm{reach}(S))))$. -/
theorem intrinsicEDist_le_ofReal_arcsin_of_lt_two_mul_federerReach {S : Set V} (hS : IsClosed S)
    (hreach : 0 < federerReach S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖p - q‖ < 2 * federerReach S) :
    TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≤
      ENNReal.ofReal (2 * federerReach S * Real.arcsin (‖p - q‖ / (2 * federerReach S))) := by
  have hne_top : federerReachEdist S ≠ ⊤ := fun htop ↦ by simp [federerReach_def, htop] at hreach
  exact intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist hS hreach
    (ofReal_federerReach hne_top).le hp hq hpq

/-- Two-sided real intrinsic distance comparison under real Federer reach: for closed
$S \subseteq V$ with $0 < \mathrm{reach}(S)$ and $p, q \in S$ with
$\|p - q\| < 2\,\mathrm{reach}(S)$,
$\|p - q\| \le d_S(p, q) \le 2\,\mathrm{reach}(S) \arcsin(\|p - q\| / (2\,\mathrm{reach}(S)))$. -/
theorem dist_le_intrinsicDist_and_arcsin_of_lt_two_mul_federerReach {S : Set V} (hS : IsClosed S)
    (hreach : 0 < federerReach S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖p - q‖ < 2 * federerReach S) :
    ‖p - q‖ ≤ (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ∧
      (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ≤
        2 * federerReach S * Real.arcsin (‖p - q‖ / (2 * federerReach S)) := by
  have hne_top : federerReachEdist S ≠ ⊤ := fun htop ↦ by simp [federerReach_def, htop] at hreach
  exact dist_le_intrinsicDist_and_arcsin_of_le_federerReachEdist hS hreach
    (ofReal_federerReach hne_top).le hp hq hpq

/-- Extended medial-reach corollary: for closed $S \subseteq V$ with
$\mathrm{ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$) and $p, q \in S$
with $\|p - q\| < 2 R$,
$d_S(p, q) \le \mathrm{ofReal}(2 R \arcsin(\|p - q\| / (2 R)))$. -/
theorem intrinsicEDist_le_ofReal_arcsin_of_le_medialReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≤
      ENNReal.ofReal (2 * R * Real.arcsin (‖p - q‖ / (2 * R))) :=
  intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist hS hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hpq

/-- Two-sided real intrinsic distance comparison under extended medial reach. -/
theorem dist_le_intrinsicDist_and_arcsin_of_le_medialReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : ‖p - q‖ < 2 * R) :
    ‖p - q‖ ≤ (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ∧
      (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ≤
        2 * R * Real.arcsin (‖p - q‖ / (2 * R)) :=
  dist_le_intrinsicDist_and_arcsin_of_le_federerReachEdist hS hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hpq

/-- Real medial-reach specialization: for closed $S \subseteq V$ with
$0 < \mathrm{reach}^{\mathrm{med}}(S)$ and $p, q \in S$ with
$\|p - q\| < 2\,\mathrm{reach}^{\mathrm{med}}(S)$,
$d_S(p, q) \le \mathrm{ofReal}(2\,\mathrm{reach}^{\mathrm{med}}(S)
\arcsin(\|p - q\| / (2\,\mathrm{reach}^{\mathrm{med}}(S))))$. -/
theorem intrinsicEDist_le_ofReal_arcsin_of_lt_two_mul_medialReach {S : Set V} (hS : IsClosed S)
    (hreach : 0 < medialReach S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖p - q‖ < 2 * medialReach S) :
    TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≤
      ENNReal.ofReal (2 * medialReach S * Real.arcsin (‖p - q‖ / (2 * medialReach S))) := by
  rw [medialReach_eq_federerReach hS] at hreach hpq ⊢
  exact intrinsicEDist_le_ofReal_arcsin_of_lt_two_mul_federerReach hS hreach hp hq hpq

/-- Two-sided real intrinsic distance comparison under real medial reach. -/
theorem dist_le_intrinsicDist_and_arcsin_of_lt_two_mul_medialReach {S : Set V} (hS : IsClosed S)
    (hreach : 0 < medialReach S) {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ‖p - q‖ < 2 * medialReach S) :
    ‖p - q‖ ≤ (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ∧
      (TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩).toReal ≤
        2 * medialReach S * Real.arcsin (‖p - q‖ / (2 * medialReach S)) := by
  rw [medialReach_eq_federerReach hS] at hreach hpq ⊢
  exact dist_le_intrinsicDist_and_arcsin_of_lt_two_mul_federerReach hS hreach hp hq hpq

end IntrinsicReachBounds

/-! ### Positive unit-circle witness and two-point sharpness witness -/

section Witnesses

/-- Positive witness on the unit circle $S(0, 1) \subseteq \mathbb{R}^2$: the points
$p = (1, 0)$ and $q = (0, 1)$ lie at Euclidean distance $\sqrt{2} < 2\,\mathrm{reach}(S(0, 1)) = 2$
and satisfy $\sqrt{2} \le d_{S(0, 1)}(p, q) \le \pi / 2$. -/
theorem sphere_intrinsicEDist_le_quarter_circle_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ∃ (hp : p ∈ S) (hq : q ∈ S),
      federerReach S = 1 ∧ ‖p - q‖ = Real.sqrt 2 ∧
        ENNReal.ofReal (Real.sqrt 2) ≤ TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ∧
        TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ ≤ ENNReal.ofReal (Real.pi / 2) := by
  intro S p q
  have hp : p ∈ S := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p]
    nlinarith [norm_nonneg p]
  have hq : q ∈ S := by
    rw [mem_sphere, dist_zero_right]
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [q]
    nlinarith [norm_nonneg q]
  have hreach_eq : federerReach S = 1 := federerReach_sphere (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hreach_edist : ENNReal.ofReal 1 ≤ federerReachEdist S := by
    rw [federerReachEdist_sphere (0 : EuclideanSpace ℝ (Fin 2)) one_pos]
  have hpq_norm : ‖p - q‖ = Real.sqrt 2 := by
    have hsq : ‖p - q‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p, q]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (p - q)), hsq]
  have hpq_lt : ‖p - q‖ < 2 * 1 := by
    rw [hpq_norm]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlow : ENNReal.ofReal (Real.sqrt 2) ≤ TauCeti.intrinsicEDist (⟨p, hp⟩ : S) ⟨q, hq⟩ := by
    simpa only [← hpq_norm, ← dist_eq_norm, ← edist_dist] using
      edist_le_intrinsicEDist_sub hp hq
  have harcsin : 2 * 1 * Real.arcsin (‖p - q‖ / (2 * 1)) = Real.pi / 2 := by
    have h1 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 :=
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_four
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hpq_norm, mul_one, h1]
    ring
  have hup := intrinsicEDist_le_ofReal_arcsin_of_le_federerReachEdist isClosed_sphere one_pos
    hreach_edist hp hq hpq_lt
  rw [harcsin] at hup
  exact ⟨hp, hq, hreach_eq, hpq_norm, hlow, hup⟩

/-- Sharpness witness for the strict chord cutoff $\|p - q\| < 2\,\mathrm{reach}(S)$: on
$S = \{-1, 1\} \subseteq \mathbb{R}$, $\mathrm{reach}(S) = 1$, $\|(-1) - 1\| = 2 =
2\,\mathrm{reach}(S)$, and $d_S(-1, 1) = \infty$. -/
theorem pair_neg_one_one_intrinsicEDist_eq_top :
    let S : Set ℝ := {-1, 1}
    ∃ (hp : (-1 : ℝ) ∈ S) (hq : (1 : ℝ) ∈ S),
      federerReach S = 1 ∧ ‖(-1 : ℝ) - 1‖ = 2 * federerReach S ∧
        TauCeti.intrinsicEDist (⟨-1, hp⟩ : S) ⟨1, hq⟩ = ⊤ := by
  intro S
  have hp : (-1 : ℝ) ∈ S := by simp [S]
  have hq : (1 : ℝ) ∈ S := by simp [S]
  have hclosed : IsClosed S := ((finite_singleton (1 : ℝ)).insert (-1)).isClosed
  have hreach_eq : federerReach S = 1 := by
    rw [← medialReach_eq_federerReach hclosed, medialReach_def, medialReachEdist_pair_neg_one_one]
    simp
  have hnorm : ‖(-1 : ℝ) - 1‖ = 2 * federerReach S := by
    rw [hreach_eq, Real.norm_eq_abs]
    norm_num
  have hempty : IsEmpty (Path (⟨-1, hp⟩ : S) ⟨1, hq⟩) := ⟨fun γ ↦ by
    have hcont : Continuous (fun t : I ↦ (γ t : ℝ)) :=
      continuous_subtype_val.comp γ.continuous_toFun
    have h0 : (γ 0 : ℝ) = -1 := congrArg Subtype.val γ.source
    have h1 : (γ 1 : ℝ) = 1 := congrArg Subtype.val γ.target
    have h0mem : (0 : ℝ) ∈ Icc (γ 0 : ℝ) (γ 1 : ℝ) := by
      rw [h0, h1]
      norm_num
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn h0mem
    have ht_mem : (0 : ℝ) ∈ S := ht ▸ (γ t).2
    simp [S] at ht_mem⟩
  have hid : TauCeti.intrinsicEDist (⟨-1, hp⟩ : S) ⟨1, hq⟩ = ⊤ := by
    rw [TauCeti.intrinsicEDist_def]
    exact iInf_of_empty _
  exact ⟨hp, hq, hreach_eq, hnorm, hid⟩

end Witnesses

end Metric
