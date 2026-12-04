module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryPullback
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Manifold Hölder Stitching and Lipschitz Bounds for Riemannian Distance

This module provides the global metric and Hölder infrastructure needed to assemble local `C^{1,α}`
and Schauder regularity estimates into global statements on compact connected smooth Riemannian
manifolds with smooth boundary:

1. **Euclidean Hölder exponent downgrade and `signedPower` composition**
   (`holderOnWith_mono_exponent`, `holderOnWith_mul_of_bdd`, `holderOnWith_signedPower_comp_ball`):
   downgrades `HolderOnWith` exponents on bounded sets and establishes `C^{0,β}` regularity of
   `signedPower p ∘ v` for `1 < p` and `0 < β ≤ min 1 (p - 1)`.
2. **Global Riemannian Lipschitz bounds for `C¹` maps and charts**
   (`exists_lipschitz_riemannianEDist_of_contMDiff`,
   `exists_interior_chart_lipschitz_riemannianEDist`,
   `exists_boundary_chart_lipschitz_riemannianEDist`):
   bounds `‖F x - F y‖ ≤ L * (riemannianEDist x y).toReal` via `edist_le_mul_riemannianEDist`
   and transplants chart coordinates with `ContDiffBump`.
3. **Global Hölder stitching on compact connected Riemannian manifolds**
   (`exists_global_holder_riemannianEDist_of_cover`,
   `exists_global_holder_riemannianEDist_of_lipschitz`):
   stitches local Hölder bounds over a finite open cover via the Lebesgue number lemma on
   `MetricSpace.ofRiemannianMetric`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### 1. Hölder Exponent Downgrade and `signedPower` Composition -/

section HolderDowngrade

/-- Downgrade the Hölder exponent `α` to any `0 < β ≤ α` on a bounded set of diameter `≤ D`. -/
theorem holderOnWith_mono_exponent {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {K α β : ℝ≥0} {f : X → Y} {s : Set X} {D : ℝ}
    (hf : HolderOnWith K α f s) (hβ0 : 0 < β) (hβα : β ≤ α)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ K' : ℝ≥0, HolderOnWith K' β f s := by
  let B : ℝ≥0 := (max D 1).toNNReal
  have hB_coe : (B : ℝ) = max D 1 := Real.coe_toNNReal _ (le_max_of_le_right zero_le_one)
  have hsub_nn : 0 ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβα)
  refine ⟨K * B ^ ((α : ℝ) - (β : ℝ)), fun x hx y hy ↦ ?_⟩
  have hr_le : edist x y ^ (α : ℝ) ≤ (B : ℝ≥0∞) ^ ((α : ℝ) - (β : ℝ)) * edist x y ^ (β : ℝ) := by
    by_cases h0 : edist x y = 0
    · rw [h0, ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr (hβ0.trans_le hβα)),
        ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hβ0), mul_zero]
    · have hleB : edist x y ≤ (B : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, hB_coe]
        exact ENNReal.ofReal_le_ofReal ((hdiam x hx y hy).trans (le_max_left D 1))
      conv_lhs => rw [show (α : ℝ) = ((α : ℝ) - (β : ℝ)) + (β : ℝ) by ring]
      rw [ENNReal.rpow_add _ _ h0 (edist_ne_top x y)]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hleB hsub_nn) zero_le
  calc edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ) := hf x hx y hy
    _ ≤ (K : ℝ≥0∞) * ((B : ℝ≥0∞) ^ ((α : ℝ) - (β : ℝ)) * edist x y ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_le zero_le
    _ = ((K * B ^ ((α : ℝ) - (β : ℝ)) : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
        rw [← mul_assoc, ← ENNReal.coe_rpow_of_nonneg B hsub_nn, ← ENNReal.coe_mul]

/-- Product of two bounded `HolderOnWith` real-valued functions is `HolderOnWith`. -/
theorem holderOnWith_mul_of_bdd {X : Type*} [PseudoMetricSpace X]
    {Kf Kg α : ℝ≥0} {Mf Mg : ℝ} {f g : X → ℝ} {s : Set X}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hfb : ∀ x ∈ s, |f x| ≤ Mf) (hgb : ∀ x ∈ s, |g x| ≤ Mg)
    (hf : HolderOnWith Kf α f s) (hg : HolderOnWith Kg α g s) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ f x * g x) s := by
  let K : ℝ≥0 := Real.toNNReal (Mf * (Kg : ℝ) + Mg * (Kf : ℝ))
  have hK_nn : 0 ≤ Mf * (Kg : ℝ) + Mg * (Kf : ℝ) := by positivity
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hdf : |f x - f y| ≤ (Kf : ℝ) * dist x y ^ (α : ℝ) := by
    have h1 := hf.dist_le hx hy
    rwa [Real.dist_eq] at h1
  have hdg : |g x - g y| ≤ (Kg : ℝ) * dist x y ^ (α : ℝ) := by
    have h1 := hg.dist_le hx hy
    rwa [Real.dist_eq] at h1
  have hprod : |f x * g x - f y * g y| ≤
      (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * dist x y ^ (α : ℝ) := by
    have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    calc |f x * g x - f y * g y|
        ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
          rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ Mf * ((Kg : ℝ) * dist x y ^ (α : ℝ)) + ((Kf : ℝ) * dist x y ^ (α : ℝ)) * Mg :=
          add_le_add
            (mul_le_mul (hfb x hx) hdg (abs_nonneg _) hMf)
            (mul_le_mul hdf (hgb y hy) (abs_nonneg _) (by positivity))
      _ = (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * dist x y ^ (α : ℝ) := by ring
  rw [edist_dist, Real.dist_eq, edist_dist]
  calc ENNReal.ofReal |f x * g x - f y * g y|
      ≤ ENNReal.ofReal ((Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * dist x y ^ (α : ℝ)) :=
        ENNReal.ofReal_le_ofReal hprod
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul hK_nn, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ hK_nn, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

private lemma rpow_add_le_of_le_one {q a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hq0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hq0.ne']
  have hs : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ q := by
    conv_lhs => rw [← Real.rpow_one (a / (a + b))]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hs) ha_le hq1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ q := by
    conv_lhs => rw [← Real.rpow_one (b / (a + b))]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hs) hb_le hq1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ q + (b / (a + b)) ^ q := by
    have heq : a / (a + b) + b / (a + b) = 1 := by field_simp [hs.ne']
    linarith
  rw [Real.div_rpow ha hs.le, Real.div_rpow hb hs.le, ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hs q)] at hsum
  linarith

private lemma abs_signedPower_sub_le_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    |signedPower p a - signedPower p b| ≤ 2 * |a - b| ^ (p - 1) := by
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : p - 1 ≤ 1 := by linarith
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x ^ (p - 1) - y ^ (p - 1)| ≤ |x - y| ^ (p - 1) := by
    intro x y hx hy
    rcases le_total y x with hyx | hxy
    · have hmono : y ^ (p - 1) ≤ x ^ (p - 1) := Real.rpow_le_rpow hy hyx hq0.le
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hsub := rpow_add_le_of_le_one hq0 hq1 hy (sub_nonneg.mpr hyx)
      rw [add_sub_cancel] at hsub
      linarith
    · have hmono : x ^ (p - 1) ≤ y ^ (p - 1) := Real.rpow_le_rpow hx hxy hq0.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hsub := rpow_add_le_of_le_one hq0 hq1 hx (sub_nonneg.mpr hxy)
      rw [add_sub_cancel] at hsub
      linarith
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [signedPower_of_nonneg hp ha, signedPower_of_nonneg hp hb]
    have h1 := hnonneg a b ha hb
    linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]
  · rw [signedPower_of_nonneg hp ha, signedPower_of_neg p hb, sub_neg_eq_add]
    have h1 : a ^ (p - 1) ≤ (a - b) ^ (p - 1) := Real.rpow_le_rpow ha (by linarith) hq0.le
    have h2 : (-b) ^ (p - 1) ≤ (a - b) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg (by linarith) _)),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  · rw [abs_sub_comm, signedPower_of_nonneg hp hb, signedPower_of_neg p ha, sub_neg_eq_add]
    have h1 : b ^ (p - 1) ≤ (b - a) ^ (p - 1) := Real.rpow_le_rpow hb (by linarith) hq0.le
    have h2 : (-a) ^ (p - 1) ≤ (b - a) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg (by linarith) _)),
      abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    linarith
  · rw [signedPower_of_neg p ha, signedPower_of_neg p hb, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, abs_sub_comm]
    have h1 := hnonneg (-a) (-b) (by linarith) (by linarith)
    have heq : |-a - -b| = |a - b| := by rw [show -a - -b = -(a - b) by ring, abs_neg]
    rw [heq] at h1
    linarith [Real.rpow_nonneg (abs_nonneg (a - b)) (p - 1)]

private lemma abs_signedPower_sub_le_of_two_le {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |signedPower p a - signedPower p b| ≤ (p - 1) * M ^ (p - 2) * |a - b| := by
  have hp1 : 1 < p := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ M → y ≤ M →
      |x ^ (p - 1) - y ^ (p - 1)| ≤ (p - 1) * M ^ (p - 2) * |x - y| := by
    have hord : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ M →
        x ^ (p - 1) - y ^ (p - 1) ≤ (p - 1) * M ^ (p - 2) * (x - y) := by
      intro x y hy hyx hxM
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · simp
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc y x) :=
        fun t _ ↦ (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hp1).le)).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo y x,
          HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := fun t ht ↦ by
        have htpos : 0 < t := lt_of_le_of_lt hy ht.1
        have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl htpos.ne')
        simpa only [show p - 1 - 1 = p - 2 by ring, mul_comm] using h1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
        (fun t ↦ (p - 1) * t ^ (p - 2)) hlt hcont hderiv
      have hc0 : 0 ≤ c := hy.trans hc.1.le
      have hcM : c ≤ M := hc.2.le.trans hxM
      have hdiff : x ^ (p - 1) - y ^ (p - 1) = (p - 1) * c ^ (p - 2) * (x - y) := by
        have hne : x - y ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp [hne] at hslope
        linarith
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0 hcM hp2) (by linarith))
        (sub_nonneg.mpr hyx)
    intro x y hx hy hxM hyM
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hord x y hy hyx hxM
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by linarith))),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord y x hx hxy hyM
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [signedPower_of_nonneg hp1 ha0, signedPower_of_nonneg hp1 hb0]
    exact hnonneg a b ha0 hb0 (by rwa [abs_of_nonneg ha0] at ha) (by rwa [abs_of_nonneg hb0] at hb)
  · rw [signedPower_of_nonneg hp1 ha0, signedPower_of_neg p hb0, sub_neg_eq_add]
    have haM : a ≤ M := by rwa [abs_of_nonneg ha0] at ha
    have hbM : -b ≤ M := by rwa [abs_of_neg hb0] at hb
    have h1 : a ^ (p - 1) ≤ M ^ (p - 2) * a := by
      rcases eq_or_lt_of_le ha0 with rfl | hpos
      · simp [Real.zero_rpow (sub_pos.mpr hp1).ne']
      · rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha0 haM hp2) ha0
    have h2 : (-b) ^ (p - 1) ≤ M ^ (p - 2) * (-b) := by
      have hpos : 0 < -b := neg_pos.mpr hb0
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hbM hp2) hpos.le
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg (by linarith) _)),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have h3 : M ^ (p - 2) * (a - b) ≤ (p - 1) * M ^ (p - 2) * (a - b) := by
      have hprod : 0 ≤ M ^ (p - 2) * (a - b) :=
        mul_nonneg (Real.rpow_nonneg hM _) (by linarith)
      nlinarith
    linarith
  · rw [abs_sub_comm, signedPower_of_nonneg hp1 hb0, signedPower_of_neg p ha0, sub_neg_eq_add]
    have hbM : b ≤ M := by rwa [abs_of_nonneg hb0] at hb
    have haM : -a ≤ M := by rwa [abs_of_neg ha0] at ha
    have h1 : b ^ (p - 1) ≤ M ^ (p - 2) * b := by
      rcases eq_or_lt_of_le hb0 with rfl | hpos
      · simp [Real.zero_rpow (sub_pos.mpr hp1).ne']
      · rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 hbM hp2) hb0
    have h2 : (-a) ^ (p - 1) ≤ M ^ (p - 2) * (-a) := by
      have hpos : 0 < -a := neg_pos.mpr ha0
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le haM hp2) hpos.le
    rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg hb0 _) (Real.rpow_nonneg (by linarith) _)),
      abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    have h3 : M ^ (p - 2) * (b - a) ≤ (p - 1) * M ^ (p - 2) * (b - a) := by
      have hprod : 0 ≤ M ^ (p - 2) * (b - a) :=
        mul_nonneg (Real.rpow_nonneg hM _) (by linarith)
      nlinarith
    linarith
  · rw [signedPower_of_neg p ha0, signedPower_of_neg p hb0, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, abs_sub_comm]
    have h1 := hnonneg (-a) (-b) (by linarith) (by linarith)
      (by rwa [abs_of_neg ha0] at ha) (by rwa [abs_of_neg hb0] at hb)
    rwa [show -a - -b = -(a - b) by ring, abs_neg] at h1

/-- Composition `x ↦ signedPower p (v x)` is `β`-Hölder on `ball x₀ R` for any bounded Lipschitz
function `v` and any exponent `0 < β ≤ min 1 (p - 1)` (`1 < p`). -/
theorem holderOnWith_signedPower_comp_ball {n : ℕ} {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R M_v L_v : ℝ} (hMv : 0 ≤ M_v)
    (hLv : 0 ≤ L_v) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : (β : ℝ) ≤ 1) (hβp : (β : ℝ) ≤ p - 1)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hvb : ∀ x ∈ ball x₀ R, |v x| ≤ M_v)
    (hvl : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |v x - v y| ≤ L_v * ‖x - y‖) :
    ∃ K : ℝ≥0, HolderOnWith K β (fun x ↦ signedPower p (v x)) (ball x₀ R) := by
  have hdiam : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, dist x y ≤ 2 * R := fun x hx y hy ↦ by
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ R + R := add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le
      _ = 2 * R := by ring
  rcases le_or_gt p 2 with hp2 | hp2
  · let q : ℝ≥0 := Real.toNNReal (p - 1)
    have hq_coe : (q : ℝ) = p - 1 := Real.coe_toNNReal _ (sub_nonneg.mpr hp.le)
    have hβq : β ≤ q := by rw [← NNReal.coe_le_coe, hq_coe]; exact hβp
    let K0 : ℝ≥0 := Real.toNNReal (2 * L_v ^ (p - 1))
    have hK0_nn : 0 ≤ 2 * L_v ^ (p - 1) := by positivity
    have hhold : HolderOnWith K0 q (fun x ↦ signedPower p (v x)) (ball x₀ R) := fun x hx y hy ↦ by
      have h1 : |signedPower p (v x) - signedPower p (v y)| ≤
          (2 * L_v ^ (p - 1)) * dist x y ^ (q : ℝ) := by
        calc |signedPower p (v x) - signedPower p (v y)|
            ≤ 2 * |v x - v y| ^ (p - 1) := abs_signedPower_sub_le_of_le_two hp hp2 _ _
          _ ≤ 2 * (L_v * ‖x - y‖) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg _) (hvl x hx y hy) (sub_nonneg.mpr hp.le))
                (by norm_num)
          _ = (2 * L_v ^ (p - 1)) * dist x y ^ (q : ℝ) := by
              rw [Real.mul_rpow hLv (norm_nonneg _), dist_eq_norm, hq_coe]; ring
      rw [edist_dist, Real.dist_eq, edist_dist]
      calc ENNReal.ofReal |signedPower p (v x) - signedPower p (v y)|
          ≤ ENNReal.ofReal ((2 * L_v ^ (p - 1)) * dist x y ^ (q : ℝ)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = (K0 : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (q : ℝ) := by
            rw [ENNReal.ofReal_mul hK0_nn, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal _ hK0_nn, ENNReal.ofReal_rpow_of_nonneg dist_nonneg q.coe_nonneg]
    exact holderOnWith_mono_exponent hhold hβ0 hβq hdiam
  · have hβle1 : β ≤ 1 := by rwa [← NNReal.coe_le_coe, NNReal.coe_one]
    let C : ℝ := (p - 1) * M_v ^ (p - 2) * L_v
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    let K0 : ℝ≥0 := Real.toNNReal C
    have hhold : HolderOnWith K0 1 (fun x ↦ signedPower p (v x)) (ball x₀ R) := fun x hx y hy ↦ by
      have h1 : |signedPower p (v x) - signedPower p (v y)| ≤ C * dist x y := by
        calc |signedPower p (v x) - signedPower p (v y)|
            ≤ (p - 1) * M_v ^ (p - 2) * |v x - v y| :=
              abs_signedPower_sub_le_of_two_le hp2.le hMv (hvb x hx) (hvb y hy)
          _ ≤ (p - 1) * M_v ^ (p - 2) * (L_v * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (hvl x hx y hy) (by positivity)
          _ = C * dist x y := by dsimp only [C]; rw [dist_eq_norm]; ring
      rw [edist_dist, Real.dist_eq, edist_dist, NNReal.coe_one, ENNReal.rpow_one]
      calc ENNReal.ofReal |signedPower p (v x) - signedPower p (v y)|
          ≤ ENNReal.ofReal (C * dist x y) := ENNReal.ofReal_le_ofReal h1
        _ = (K0 : ℝ≥0∞) * ENNReal.ofReal (dist x y) := by
            rw [ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC0]
    exact holderOnWith_mono_exponent hhold hβ0 hβle1 hdiam

end HolderDowngrade

/-! ### 2. Global Riemannian Lipschitz Bounds for `C¹` Maps and Charts -/

section RiemannianLipschitz

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem1_ManifoldHolder :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

local instance instManifoldOne1_ManifoldHolder : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- Every `C¹` map `F : M → E'` from a compact connected smooth Riemannian `(n + 1)`-manifold with
smooth boundary into a real normed space is globally Lipschitz with respect to the Riemannian
distance `(Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal`. -/
theorem exists_lipschitz_riemannianEDist_of_contMDiff [T2Space M] [ConnectedSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : M → E'}
    (hF : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E') 1 F) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : M, ‖F x - F y‖ ≤ L * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hloc : ∀ c : M, ∃ W : Set M, IsOpen W ∧ c ∈ W ∧
      ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ x ∈ W, ∀ v : TangentSpace (𝓡∂ (n + 1)) x,
        ‖mvfderiv (𝓡∂ (n + 1)) F x v‖ ≤ C_c * ‖v‖ := fun c ↦ by
    let φ := extChartAt (𝓡∂ (n + 1)) c
    let T := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) c
    obtain ⟨K, ⟨hK_nhds, hK_closed⟩, hK_sub⟩ := (closed_nhds_basis c).mem_iff.mp
      ((isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) c).mem_nhds (mem_extChartAt_source c))
    let W : Set M := interior K
    have hW_open : IsOpen W := isOpen_interior
    have hcW : c ∈ W := mem_interior_iff_mem_nhds.mpr hK_nhds
    have hW_cl : closure W ⊆ φ.source := (closure_minimal interior_subset hK_closed).trans hK_sub
    have hK_comp : IsCompact (closure W) := isClosed_closure.isCompact
    have hK_img_comp : IsCompact (φ '' closure W) :=
      hK_comp.image_of_continuousOn ((continuousOn_extChartAt c).mono hW_cl)
    have hK_img_sub : φ '' closure W ⊆ φ.target := by
      rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (hW_cl hx)
    obtain ⟨m_ρ, M_ρ, m_G, M_G, _, _, hmG, _, _, hG_b⟩ :=
      exists_uniformBounds_chartMetric (n := n) (M := M) c hK_img_comp hK_img_sub
    obtain ⟨C_G, hCG⟩ := hK_img_comp.exists_bound_of_continuousOn
      ((contDiffOn_chartMetricOp (n := n) (M := M) c).continuousOn.mono hK_img_sub)
    have hF_cd : ContDiffOn ℝ 1 (F ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.mp
        ((hF.contMDiffOn (s := φ.source)).comp
          (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := 1) c) φ.mapsTo_symm)
    have hDF_cont : ContinuousOn (fderivWithin ℝ (F ∘ φ.symm) φ.target) φ.target :=
      hF_cd.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target c) le_rfl
    obtain ⟨C_F, hCF⟩ := hK_img_comp.exists_bound_of_continuousOn (hDF_cont.mono hK_img_sub)
    let C_c : ℝ := max C_F 0 * (max C_G 0 / Real.sqrt m_G)
    refine ⟨W, hW_open, hcW, C_c, by positivity, fun x hxW v ↦ ?_⟩
    have hxK : x ∈ closure W := subset_closure hxW
    have hxs : x ∈ φ.source := hW_cl hxK
    have hxb : x ∈ T.baseSet := by
      simpa only [T, φ, TangentBundle.trivializationAt_baseSet,
        ← extChartAt_source (I := 𝓡∂ (n + 1))] using hxs
    have hφxK : φ x ∈ φ '' closure W := ⟨x, hxK, rfl⟩
    let ξ : E := chartCovec (n := n) (M := M) c x v
    have hT_v : T.continuousLinearMapAt ℝ x v = chartMetricOp (n := n) (M := M) c (φ x) ξ := by
      have h1 := congrArg (T.continuousLinearMapAt ℝ x) (symmL_chartMetricOp_chartCovec c hxs v)
      rw [T.continuousLinearMapAt_symmL hxb] at h1
      exact h1.symm
    have hξ_sq : m_G * ‖ξ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      calc m_G * ‖ξ‖ ^ 2 ≤ ⟪chartMetricOp (n := n) (M := M) c (φ x) ξ, ξ⟫_ℝ :=
            (hG_b (φ x) hφxK ξ).1
        _ = inner ℝ v v := by
            rw [real_inner_comm]
            have hinner := inner_chartCovec_eq c x v
              (chartMetricOp (n := n) (M := M) c (φ x) (chartCovec c x v))
            rw [symmL_chartMetricOp_chartCovec c hxs v] at hinner
            exact hinner
        _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hξ_le : ‖ξ‖ ≤ ‖v‖ / Real.sqrt m_G := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hmG)]
      have hsq : (‖ξ‖ * Real.sqrt m_G) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmG.le, mul_comm]; exact hξ_sq
      nlinarith [norm_nonneg ξ, norm_nonneg v, Real.sqrt_nonneg m_G]
    have hTv_le : ‖T.continuousLinearMapAt ℝ x v‖ ≤ (max C_G 0 / Real.sqrt m_G) * ‖v‖ := by
      calc ‖T.continuousLinearMapAt ℝ x v‖
          = ‖chartMetricOp (n := n) (M := M) c (φ x) ξ‖ := by rw [hT_v]
        _ ≤ ‖chartMetricOp (n := n) (M := M) c (φ x)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max C_G 0 * (‖v‖ / Real.sqrt m_G) :=
            mul_le_mul ((hCG (φ x) hφxK).trans (le_max_left _ _)) hξ_le (norm_nonneg _)
              (le_max_right _ _)
        _ = (max C_G 0 / Real.sqrt m_G) * ‖v‖ := by ring
    have hmvf : mvfderiv (𝓡∂ (n + 1)) F x v =
        fderivWithin ℝ (F ∘ φ.symm) φ.target (φ x) (T.continuousLinearMapAt ℝ x v) := by
      have hev : F =ᶠ[𝓝 x] (F ∘ φ.symm) ∘ φ :=
        Filter.eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hxs) fun z hz ↦ by
          change F z = F (φ.symm (φ z)); rw [φ.left_inv hz]
      have hφ_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ x :=
        (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hxs)).mdifferentiableAt one_ne_zero
      have hFφ_mdw : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E') (F ∘ φ.symm)
          (range (𝓡∂ (n + 1))) (φ x) :=
        ((hF_cd.differentiableOn one_ne_zero (φ x) (φ.map_source hxs)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' hxs)).mdifferentiableWithinAt
      have hcomp := mfderivWithin_comp (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E')) x
        hFφ_mdw hφ_md.mdifferentiableWithinAt
        (fun z hz ↦ extChartAt_target_subset_range c (φ.map_source hz))
        ((isOpen_extChartAt_source c).uniqueMDiffOn x hxs)
      rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source c).uniqueMDiffOn x hxs)
          (((hF x).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq hev.symm),
        mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source c).uniqueMDiffOn x hxs) hφ_md,
        mfderivWithin_eq_fderivWithin] at hcomp
      have hfd_eq : fderivWithin ℝ (F ∘ φ.symm) (range (𝓡∂ (n + 1))) (φ x) =
          fderivWithin ℝ (F ∘ φ.symm) φ.target (φ x) :=
        (((hF_cd.differentiableOn one_ne_zero (φ x) (φ.map_source hxs)).hasFDerivWithinAt
          ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hxs)).fderivWithin
          ((𝓡∂ (n + 1)).uniqueDiffOn _ (extChartAt_target_subset_range c (φ.map_source hxs)))
      have htriv_eq : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) φ x v = T.continuousLinearMapAt ℝ x v := by
        have htr := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ (n + 1))
          (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))] :
            x ∈ (chartAt (EuclideanHalfSpace (n + 1)) c).source)
        exact (DFunLike.congr_fun htr v).symm
      rw [hev.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, hcomp, ContinuousLinearMap.comp_apply,
        htriv_eq, hfd_eq]
      rfl
    rw [hmvf]
    calc ‖fderivWithin ℝ (F ∘ φ.symm) φ.target (φ x) (T.continuousLinearMapAt ℝ x v)‖
        ≤ ‖fderivWithin ℝ (F ∘ φ.symm) φ.target (φ x)‖ * ‖T.continuousLinearMapAt ℝ x v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C_F 0 * ((max C_G 0 / Real.sqrt m_G) * ‖v‖) :=
          mul_le_mul ((hCF (φ x) hφxK).trans (le_max_left _ _)) hTv_le (norm_nonneg _)
            (le_max_right _ _)
      _ = C_c * ‖v‖ := by dsimp only [C_c]; ring
  choose W hW_open hcW C_c hCc0 hCc using hloc
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    mem_iUnion.mpr ⟨x, hcW x⟩
  let L : ℝ := 1 + ∑ c ∈ S, C_c c
  have hL_pos : 0 < L := by
    have hsum : 0 ≤ ∑ c ∈ S, C_c c := Finset.sum_nonneg fun c _ ↦ hCc0 c
    linarith
  let Lnn : ℝ≥0 := Real.toNNReal L
  have hLnn_coe : (Lnn : ℝ) = L := Real.coe_toNNReal L hL_pos.le
  have hLnn_ne : Lnn ≠ 0 := (Real.toNNReal_pos.mpr hL_pos).ne'
  have hbound : ∀ x (v : TangentSpace (𝓡∂ (n + 1)) x),
      ‖mvfderiv (𝓡∂ (n + 1)) F x v‖ₑ ≤ Lnn * ‖v‖ₑ := fun x v ↦ by
    obtain ⟨c, hcS, hxWc⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    have hCc_le : C_c c ≤ L := by
      have h1 : C_c c ≤ ∑ d ∈ S, C_c d :=
        Finset.single_le_sum (fun d _ ↦ hCc0 d) hcS
      linarith
    have hreal : ‖mvfderiv (𝓡∂ (n + 1)) F x v‖ ≤ L * ‖v‖ :=
      (hCc c x hxWc v).trans (mul_le_mul_of_nonneg_right hCc_le (norm_nonneg v))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, hLnn_coe,
      ← ENNReal.ofReal_mul hL_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal
  refine ⟨L, hL_pos.le, fun x y ↦ ?_⟩
  have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓡∂ (n + 1)) hF hLnn_ne hbound x y
  have hd_nt : Manifold.riemannianEDist (𝓡∂ (n + 1)) x y ≠ ⊤ :=
    Manifold.riemannianEDist_ne_top (𝓡∂ (n + 1)) x y
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hd_nt) hed
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hLnn_coe, ← dist_edist, dist_eq_norm] at htoR
  exact htoR

/-- An interior extended chart `extChartAt (𝓡∂ (n + 1)) c` is Lipschitz with respect to
`(Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal` on any shrunk ball `ball y₀ r` inside
`closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) c).target`. -/
theorem exists_interior_chart_lipschitz_riemannianEDist [T2Space M] [ConnectedSpace M]
    (c : M) {y₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : closedBall y₀ R ⊆ (extChartAt (𝓡∂ (n + 1)) c).target) :
    let φ := extChartAt (𝓡∂ (n + 1)) c
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ φ.source ∩ φ ⁻¹' ball y₀ r, ∀ y ∈ φ.source ∩ φ ⁻¹' ball y₀ r,
      ‖φ x - φ y‖ ≤ L * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal := by
  intro φ
  let χ : ContDiffBump y₀ := ⟨r, R, hr, hrR⟩
  let w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ χ y • y
  have hw_cd : ContDiff ℝ 1 w := χ.contDiff.smul contDiff_id
  have hw_supp : tsupport w ⊆ closedBall y₀ R := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    have hχne : y ∈ Function.support (χ : _ → ℝ) := fun h0 ↦ hy (by simp [w, h0])
    rw [χ.support_eq] at hχne
    exact ball_subset_closedBall hχne
  have hw_comp : HasCompactSupport w :=
    (isCompact_closedBall y₀ R).of_isClosed_subset (isClosed_tsupport w) hw_supp
  obtain ⟨Φ, hΦ_cd, -, -, hΦ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓡∂ (n + 1)) (n := 1) (c := c)
      hw_cd hw_comp (hw_supp.trans hsub)
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_riemannianEDist_of_contMDiff (n := n) (M := M) hΦ_cd
  refine ⟨L, hL0, fun x hx y hy ↦ ?_⟩
  have hΦx : Φ x = φ x := by
    have h1 := hΦ_eq (φ x) (φ.map_source hx.1)
    rw [φ.left_inv hx.1] at h1
    rw [h1]
    dsimp only [w]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_smul]
  have hΦy : Φ y = φ y := by
    have h1 := hΦ_eq (φ y) (φ.map_source hy.1)
    rw [φ.left_inv hy.1] at h1
    rw [h1]
    dsimp only [w]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy.2), one_smul]
  rw [← hΦx, ← hΦy]
  exact hLip x y

/-- A straightened boundary coordinate map `H.symm ∘ extChartAt (𝓡∂ (n + 1)) p₀` is Lipschitz with
respect to `(Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal` on any shrunk straightened
neighborhood `φ.source ∩ φ ⁻¹' (H '' ball 0 r)`. -/
theorem exists_boundary_chart_lipschitz_riemannianEDist [T2Space M] [ConnectedSpace M]
    (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH_src : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source)
    (hH_zero : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), (H z) 0 = z 0)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_cd : ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hHsymm_cd : ContDiffOn ℝ 3 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R))) :
    let φ := extChartAt (𝓡∂ (n + 1)) p₀
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ φ.source ∩ φ ⁻¹' (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r),
      ∀ y ∈ φ.source ∩ φ ⁻¹' (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r),
        ‖H.symm (φ x) - H.symm (φ y)‖ ≤
          L * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal := by
  intro φ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hR : 0 < R := hr.trans hrR
  have hcb_sub : closedBall (0 : E) R ⊆ ball (0 : E) (2 * R) := closedBall_subset_ball (by linarith)
  have hball_src : ball (0 : E) (2 * R) ⊆ H.source := ball_subset_closedBall.trans hH_src
  have hH_open : IsOpen (H '' ball (0 : E) (2 * R)) :=
    H.isOpen_image_of_subset_source isOpen_ball hball_src
  let χ : ContDiffBump (0 : E) := ⟨r, R, hr, hrR⟩
  let g : E → E := fun z ↦ χ z • z
  have hg_cd : ContDiff ℝ 1 g := χ.contDiff.smul contDiff_id
  let w : E → E := (H '' ball (0 : E) (2 * R)).indicator (g ∘ H.symm)
  have hHK_comp : IsCompact (H '' closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).image_of_continuousOn (hH_cd.continuousOn.mono hcb_sub)
  have hw_supp : tsupport w ⊆ H '' closedBall (0 : E) R := by
    refine closure_minimal (fun y hy ↦ ?_) hHK_comp.isClosed
    by_cases hyH : y ∈ H '' ball (0 : E) (2 * R)
    · obtain ⟨z, hzB, rfl⟩ := hyH
      have hmem : H z ∈ H '' ball (0 : E) (2 * R) := ⟨z, hzB, rfl⟩
      have hne : g z ≠ 0 := by
        simpa only [Function.mem_support, w, Set.indicator_of_mem hmem, Function.comp_apply,
          H.left_inv (hball_src hzB)] using hy
      have hχne : z ∈ Function.support (χ : _ → ℝ) := fun h0 ↦ hne (by simp [g, h0])
      rw [χ.support_eq] at hχne
      exact ⟨z, ball_subset_closedBall hχne, rfl⟩
    · exact absurd (by simp [w, Set.indicator_of_notMem hyH]) hy
  have hw_comp : HasCompactSupport w :=
    hHK_comp.of_isClosed_subset (isClosed_tsupport w) hw_supp
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyH : y ∈ H '' ball (0 : E) (2 * R)
    · have hev : w =ᶠ[𝓝 y] g ∘ H.symm :=
        Filter.mem_of_superset (hH_open.mem_nhds hyH) fun u hu ↦ Set.indicator_of_mem hu _
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (hg_cd.contDiffAt).comp y
        ((hHsymm_cd.of_le (by norm_num)).contDiffAt (hH_open.mem_nhds hyH))
    · have hnot : y ∉ tsupport w := fun hy ↦ by
        obtain ⟨z, hz, rfl⟩ := hw_supp hy
        exact hyH ⟨z, hcb_sub hz, rfl⟩
      exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hnot)
  have hw_tgt : tsupport w ∩ {y : E | 0 ≤ y 0} ⊆ φ.target := by
    rintro y ⟨hyw, hy0⟩
    obtain ⟨z, hzR, rfl⟩ := hw_supp hyw
    have hz2 : z ∈ closedBall (0 : E) (2 * R) := closedBall_subset_closedBall (by linarith) hzR
    have hz0 : 0 ≤ z 0 := by rw [← hH_zero z hz2]; exact hy0
    exact hH_tgt ⟨z, ⟨hz0, hz2⟩, rfl⟩
  obtain ⟨Φ, hΦ_cd, -, -, hΦ_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq_halfSpace (n := n) (M := M) (m := 1) (c := p₀)
      hw_cd hw_comp hw_tgt
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_riemannianEDist_of_contMDiff (n := n) (M := M) hΦ_cd
  refine ⟨L, hL0, fun x hx y hy ↦ ?_⟩
  have hΦ_at : ∀ q ∈ φ.source ∩ φ ⁻¹' (H '' ball (0 : E) r), Φ q = H.symm (φ q) := fun q hq ↦ by
    obtain ⟨z, hzr, hzEq⟩ := hq.2
    have h1 := hΦ_eq (φ q) (φ.map_source hq.1)
    rw [φ.left_inv hq.1] at h1
    rw [h1, ← hzEq]
    have hz2 : z ∈ ball (0 : E) (2 * R) := ball_subset_ball (by linarith) hzr
    have hmem : H z ∈ H '' ball (0 : E) (2 * R) := ⟨z, hz2, rfl⟩
    dsimp only [w]
    rw [Set.indicator_of_mem hmem, Function.comp_apply, H.left_inv (hball_src hz2)]
    dsimp only [g]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hzr), one_smul]
  rw [← hΦ_at x hx, ← hΦ_at y hy]
  exact hLip x y

end RiemannianLipschitz

/-! ### 3. Global Hölder Stitching on Compact Connected Riemannian Manifolds -/

section GlobalHolder

private lemma exists_global_holder_metric_of_cover {M : Type*} [MetricSpace M] [CompactSpace M]
    {ι : Type*} (S : Finset ι) {V : ι → Set M}
    (hopen : ∀ i ∈ S, IsOpen (V i)) (hcover : ∀ x : M, ∃ i ∈ S, x ∈ V i)
    {f : M → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 < α)
    (hloc : ∀ i ∈ S, ∃ C ≥ 0, ∀ x ∈ V i, ∀ y ∈ V i, |f x - f y| ≤ C * dist x y ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, |f x - f y| ≤ C * dist x y ^ α := by
  have hc_open : ∀ i : S, IsOpen (V i.1) := fun i ↦ hopen i.1 i.2
  have hc_cov : (univ : Set M) ⊆ ⋃ i : S, V i.1 := fun x _ ↦ by
    obtain ⟨i, hiS, hxi⟩ := hcover x
    exact mem_iUnion.mpr ⟨⟨i, hiS⟩, hxi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
  choose C_i hCi0 hCi using fun i : S ↦ hloc i.1 i.2
  let C_loc : ℝ := ∑ i ∈ (Finset.univ : Finset S), C_i i
  have hCloc0 : 0 ≤ C_loc := Finset.sum_nonneg fun i _ ↦ hCi0 i
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let M0 : ℝ := max Mf 0
  let C : ℝ := max C_loc (2 * M0 / δ ^ α)
  have hC0 : 0 ≤ C := le_max_of_le_left hCloc0
  refine ⟨C, hC0, fun x y ↦ ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi_sub⟩ := hleb x (mem_univ x)
    have hxV : x ∈ V i.1 := hi_sub (mem_ball_self hδ)
    have hyV : y ∈ V i.1 := hi_sub (by rwa [mem_ball, dist_comm])
    have hCi_le : C_i i ≤ C :=
      (Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ i)).trans (le_max_left _ _)
    exact (hCi i x hxV y hyV).trans
      (mul_le_mul_of_nonneg_right hCi_le (Real.rpow_nonneg dist_nonneg α))
  · push Not at hxy
    have hδp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
    have hbound : |f x - f y| ≤ 2 * M0 := by
      have hxM : |f x| ≤ M0 :=
        (by simpa [Real.norm_eq_abs] using hMf x (mem_univ x) : |f x| ≤ Mf).trans (le_max_left _ _)
      have hyM : |f y| ≤ M0 :=
        (by simpa [Real.norm_eq_abs] using hMf y (mem_univ y) : |f y| ≤ Mf).trans (le_max_left _ _)
      have htri := abs_sub_le (f x) 0 (f y)
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith
    calc |f x - f y| ≤ 2 * M0 := hbound
      _ = (2 * M0 / δ ^ α) * δ ^ α := by field_simp [hδp.ne']
      _ ≤ C * dist x y ^ α :=
          mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hδ.le hxy hα.le) hδp.le hC0

private lemma exists_global_holder_metric_of_lipschitz {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {f : M → ℝ} {L α : ℝ} (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlip : ∀ x y : M, |f x - f y| ≤ L * dist x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, |f x - f y| ≤ C * dist x y ^ α := by
  let x₀ : M := Classical.arbitrary M
  obtain ⟨D, hD⟩ := (isCompact_univ : IsCompact (univ : Set M)).isBounded.subset_closedBall x₀
  have hD_diam : ∀ x y : M, dist x y ≤ max (2 * D) 1 := fun x y ↦ by
    have hx : dist x x₀ ≤ D := mem_closedBall.mp (hD (mem_univ x))
    have hy : dist y x₀ ≤ D := mem_closedBall.mp (hD (mem_univ y))
    have htri : dist x y ≤ 2 * D := by
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ D + D := add_le_add hx hy
        _ = 2 * D := by ring
    exact htri.trans (le_max_left _ _)
  let B : ℝ := max (2 * D) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨L * B ^ (1 - α), by positivity, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0, Real.zero_rpow hα0.ne', mul_zero]
    have h1 := hlip x y; rw [← hd0, mul_zero] at h1; exact h1
  · have hsplit : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
      rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
    calc |f x - f y| ≤ L * dist x y := hlip x y
      _ = L * (dist x y ^ (1 - α) * dist x y ^ α) := by conv_lhs => rw [hsplit]
      _ ≤ L * (B ^ (1 - α) * dist x y ^ α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hdpos.le (hD_diam x y) (sub_nonneg.mpr hα1))
              (Real.rpow_nonneg hdpos.le α)) hL
      _ = L * B ^ (1 - α) * dist x y ^ α := by ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem2_ManifoldHolder :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

local instance instManifoldOne2_ManifoldHolder : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- Stitch local `α`-Hölder bounds over a finite open cover of a compact connected smooth
Riemannian manifold with boundary into a global `α`-Hölder bound wrt `riemannianEDist`. -/
theorem exists_global_holder_riemannianEDist_of_cover [T2Space M] [ConnectedSpace M]
    {ι : Type*} (S : Finset ι) {V : ι → Set M}
    (hopen : ∀ i ∈ S, IsOpen (V i)) (hcover : ∀ x : M, ∃ i ∈ S, x ∈ V i)
    {f : M → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 < α)
    (hloc : ∀ i ∈ S, ∃ C ≥ 0, ∀ x ∈ V i, ∀ y ∈ V i,
      |f x - f y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : M, |f x - f y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  exact @exists_global_holder_metric_of_cover M
    (TauCeti.MetricSpace.ofRiemannianMetric (𝓡∂ (n + 1)) M) _ _ S V hopen hcover f hf α hα hloc

/-- Any globally Lipschitz real function on a compact connected smooth Riemannian manifold with
boundary is globally `α`-Hölder for every `0 < α ≤ 1`. -/
theorem exists_global_holder_riemannianEDist_of_lipschitz [T2Space M] [ConnectedSpace M]
    {f : M → ℝ} {L α : ℝ} (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlip : ∀ x y : M, |f x - f y| ≤ L * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : M, |f x - f y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  exact @exists_global_holder_metric_of_lipschitz M
    (TauCeti.MetricSpace.ofRiemannianMetric (𝓡∂ (n + 1)) M) _ _ f L α hL hα0 hα1 hlip

end GlobalHolder

end TauCeti.Manifold
