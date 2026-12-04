module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.VoronoiComparison

import PaperLib.Geometry.Sphere.GnomonicConvexHull
import PaperLib.Geometry.Sphere.GnomonicStokes
import PaperLib.Geometry.Sphere.SphericalBrunnMinkowski
import PaperLib.Geometry.Sphere.SphericalCapRigidity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.MetricSpace.Arclength.SimpleClosed

/-!
# Spherical Curve Variation, Radó's Hemisphere Theorem, and Bernstein's Isoperimetric Inequality

This module develops intrinsic geodesic arclength variation on unit spheres
`Metric.sphere (0 : E) 1`, proves Radó's closed-curve open-hemisphere theorem under standard Lean
axioms, and proves Bernstein's hemispherical isoperimetric inequality on
`S² ⊆ EuclideanSpace ℝ (Fin 3)` completely under standard Lean axioms.

## Main declarations

* `InnerProductGeometry.sphericalVariationOn`: total geodesic variation of a curve on
  `Metric.sphere (0 : E) 1` with respect to `Metric.sphericalDist`, with
  `InnerProductGeometry.sphericalVariationOn_def`,
  `InnerProductGeometry.sphericalVariationOn_mono`,
  `InnerProductGeometry.sphericalVariationOn_const`,
  `InnerProductGeometry.sphericalDist_le_sphericalVariationOn`, and
  `InnerProductGeometry.sphericalVariationOn_Icc_add_Icc`.
* `InnerProductGeometry.sphericalVariationOn_greatCircle`: exact geodesic length `b - a` of an
  arc of `TauCeti.greatCircle` on `[a, b]`.
* `InnerProductGeometry.rado_openHemisphere_of_sphericalVariationOn_lt`: Radó's theorem (1935)
  proved under standard Lean axioms in any real inner product space: every closed continuous curve
  on `Metric.sphere (0 : E) 1` of geodesic variation strictly less than `2π` lies in an open
  hemisphere.
* `InnerProductGeometry.rado_sharpness_greatCircle`: standard-Lean-axioms sharpness witness showing
  that a great circle of length `2π` is not contained in any open hemisphere.
* `InnerProductGeometry.bernstein_hemispherical_isoperimetric`: Bernstein's hemispherical
  isoperimetric inequality (1905) on `S² ⊆ EuclideanSpace ℝ (Fin 3)`, proved unconditionally under
  standard Lean axioms: `L ^ 2 ≥ 4 * π * A - A ^ 2`, with equality if and only if the boundary is a
  spherical circle.
* `InnerProductGeometry.bernstein_area_le_sphericalCap`: area upper bound
  `A ≤ 2 * π * (1 - √(1 - (L / (2 * π)) ^ 2))` for `L ≤ 2 * π`, with equality iff circular.
* `InnerProductGeometry.bernstein_hemisphere_witness`: standard-Lean-axioms concrete equality
  witness for `Metric.openHemisphere` in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Literature:
  - F. Bernstein, *Über die isoperimetrische Eigenschaft des Kreises auf der Kugeloberfläche und
    in der Ebene*, Math. Ann. 60 (1905), 117–136.
  - T. Radó, *The Isoperimetric Inequality on the Sphere*, Amer. J. Math. 57 (1935), 765–770.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open PaperLib.InnerProductGeometry
open scoped ENNReal RealInnerProductSpace Topology

namespace InnerProductGeometry

/-! ### Private Geodesic Metric Wrapper for Bounded Variation -/

section GeodesicVariation

universe u

private structure GeodesicSphere (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  val : sphere (0 : E) 1

private instance instMetricSpaceGeodesicSphere {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    MetricSpace (GeodesicSphere E) where
  dist x y := sphericalDist x.val y.val
  dist_self x := sphericalDist_self x.val
  dist_comm x y := sphericalDist_comm x.val y.val
  dist_triangle x y z := sphericalDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h :=
    congrArg GeodesicSphere.mk ((sphericalDist_eq_zero_iff _ _).mp h)
  edist x y := ENNReal.ofReal (sphericalDist x.val y.val)
  edist_dist x y := by
    simp only [ENNReal.ofReal_eq_coe_nnreal (sphericalDist_nonneg _ _)]

private lemma geodesicSphere_dist_eq {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : GeodesicSphere E) :
    dist x y = sphericalDist x.val y.val :=
  rfl

private lemma continuousOn_geodesicSphere_mk {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → sphere (0 : E) 1} {s : Set ℝ} (hcont : ContinuousOn γ s) :
    ContinuousOn (fun t ↦ GeodesicSphere.mk (γ t)) s := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcomp : ContinuousWithinAt (fun r ↦ sphericalDist (γ t) (γ r)) s t := by
    have hpair : ContinuousWithinAt (fun r ↦ (γ t, γ r)) s t :=
      continuousWithinAt_const.prodMk (hcont t ht)
    exact continuous_sphericalDist.continuousAt.comp_continuousWithinAt hpair
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcomp
  rcases hcomp ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  have hlt := hball hr hdist
  rw [sphericalDist_self, Real.dist_eq, sub_zero,
    abs_of_nonneg (sphericalDist_nonneg _ _)] at hlt
  simpa only [geodesicSphere_dist_eq, sphericalDist_comm] using hlt

/-- Total spherical geodesic variation of `γ : ℝ → sphere (0 : E) 1` on a parameter set `s`,
defined as the supremum of geodesic step sums along monotone sequences in `s`. -/
def sphericalVariationOn {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal (sphericalDist (γ (p.2.1 i)) (γ (p.2.1 (i + 1))))

/-- Definitional unfolding of `InnerProductGeometry.sphericalVariationOn`. -/
theorem sphericalVariationOn_def {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) (s : Set ℝ) :
    sphericalVariationOn γ s =
      ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
        ∑ i ∈ Finset.range p.1,
          ENNReal.ofReal (sphericalDist (γ (p.2.1 i)) (γ (p.2.1 (i + 1)))) :=
  (rfl)

private lemma sphericalVariationOn_eq_eVariationOn {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) (s : Set ℝ) :
    sphericalVariationOn γ s = eVariationOn (fun t ↦ GeodesicSphere.mk (γ t)) s := by
  rw [sphericalVariationOn_def, eVariationOn]
  congr 1
  funext p
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ENNReal.ofReal (sphericalDist (γ (p.2.1 i)) (γ (p.2.1 (i + 1)))) =
    ENNReal.ofReal (sphericalDist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)))
  rw [sphericalDist_comm]

/-- Monotonicity of `InnerProductGeometry.sphericalVariationOn` in the parameter set. -/
theorem sphericalVariationOn_mono {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) {s t : Set ℝ} (hst : s ⊆ t) :
    sphericalVariationOn γ s ≤ sphericalVariationOn γ t := by
  rw [sphericalVariationOn_eq_eVariationOn, sphericalVariationOn_eq_eVariationOn]
  exact eVariationOn.mono (fun r ↦ GeodesicSphere.mk (γ r)) hst

/-- A constant spherical curve has zero geodesic variation on any parameter set. -/
@[simp]
theorem sphericalVariationOn_const {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : sphere (0 : E) 1) (s : Set ℝ) :
    sphericalVariationOn (fun _ : ℝ ↦ x) s = 0 := by
  rw [sphericalVariationOn_eq_eVariationOn]
  exact eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)

/-- Geodesic distance between two parameter points is bounded by `sphericalVariationOn`. -/
theorem sphericalDist_le_sphericalVariationOn {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ENNReal.ofReal (sphericalDist (γ x) (γ y)) ≤ sphericalVariationOn γ s := by
  rw [sphericalVariationOn_eq_eVariationOn]
  exact eVariationOn.edist_le (fun t ↦ GeodesicSphere.mk (γ t)) hx hy

/-- Domain additivity of `InnerProductGeometry.sphericalVariationOn` across concatenated
closed intervals `[a, b]` and `[b, c]`. -/
theorem sphericalVariationOn_Icc_add_Icc {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    sphericalVariationOn γ (Icc a b) + sphericalVariationOn γ (Icc b c) =
      sphericalVariationOn γ (Icc a c) := by
  rw [sphericalVariationOn_eq_eVariationOn, sphericalVariationOn_eq_eVariationOn,
    sphericalVariationOn_eq_eVariationOn, ← Set.univ_inter (Icc a b), ← Set.univ_inter (Icc b c),
    ← Set.univ_inter (Icc a c)]
  exact eVariationOn.Icc_add_Icc (fun t ↦ GeodesicSphere.mk (γ t)) hab hbc (Set.mem_univ b)

end GeodesicVariation

/-! ### Geodesic Variation of Parametrized Great Circles -/

section GreatCircleLength

private lemma arccos_cos_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arccos (Real.cos y) ≤ y := by
  rcases le_or_gt y Real.pi with hpi | hpi
  · rw [Real.arccos_cos hy hpi]
  · exact (Real.arccos_le_pi _).trans hpi.le

/-- On any interval `[a, b]` (`a ≤ b`), a unit-speed great circle `TauCeti.greatCircle p q hpq`
has total geodesic variation equal to `ENNReal.ofReal (b - a)`. -/
theorem sphericalVariationOn_greatCircle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0)
    {a b : ℝ} (hab : a ≤ b) :
    sphericalVariationOn (fun t ↦ TauCeti.greatCircle p q hpq t) (Icc a b) =
      ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · rw [sphericalVariationOn_def]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n,
          ENNReal.ofReal (sphericalDist (TauCeti.greatCircle p q hpq (u i))
            (TauCeti.greatCircle p q hpq (u (i + 1))))
          ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := by
            refine Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
            rw [sphericalDist_def, TauCeti.inner_greatCircle, ← Real.cos_neg,
              show -(u i - u (i + 1)) = u (i + 1) - u i by ring]
            exact arccos_cos_le_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))
      _ = ENNReal.ofReal (u n - u 0) := by
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih,
                ← ENNReal.ofReal_add (sub_nonneg.mpr (hu_mono (Nat.zero_le k)))
                  (sub_nonneg.mpr (hu_mono (Nat.le_succ k)))]
              congr 1
              ring
      _ ≤ ENNReal.ofReal (b - a) := by
            refine ENNReal.ofReal_le_ofReal ?_
            linarith [(hu_mem 0).1, (hu_mem n).2]
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let n : ℕ := Nat.ceil ((b - a) / Real.pi) + 1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hstep_nonneg : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
      have hstep_le_pi : (b - a) / n ≤ Real.pi := by
        have hceil : (b - a) / Real.pi < (n : ℝ) := by
          dsimp [n]
          push_cast
          linarith [Nat.le_ceil ((b - a) / Real.pi)]
        rw [div_le_iff₀ hn_pos]
        exact le_of_lt (by simpa [div_lt_iff₀ Real.pi_pos, mul_comm] using hceil)
      let u : ℕ → ℝ := fun i ↦ a + ((min i n : ℕ) : ℝ) * ((b - a) / n)
      have hu_mono : Monotone u := fun i j hij ↦ by
        dsimp only [u]
        have hmin : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by
          exact_mod_cast min_le_min hij le_rfl
        gcongr
      have hu_mem : ∀ i, u i ∈ Icc a b := fun i ↦ by
        refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep_nonneg), ?_⟩
        have hmin : ((min i n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.min_le_right i n
        dsimp only [u]
        calc
          a + ((min i n : ℕ) : ℝ) * ((b - a) / n) ≤ a + (n : ℝ) * ((b - a) / n) := by
            gcongr
          _ = b := by
            rw [mul_div_cancel₀ _ hn_pos.ne']
            ring
      have hsub : ∀ i ∈ Finset.range n, u (i + 1) - u i = (b - a) / n := fun i hi ↦ by
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hi1 : i + 1 ≤ n := Nat.succ_le_of_lt hi_lt
        simp only [u, min_eq_left hi_lt.le, min_eq_left hi1]
        push_cast
        ring
      have hle := le_iSup
        (fun part : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b} ↦
          ∑ i ∈ Finset.range part.1,
            ENNReal.ofReal (sphericalDist (TauCeti.greatCircle p q hpq (part.2.1 i))
              (TauCeti.greatCircle p q hpq (part.2.1 (i + 1)))))
        ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
      rw [← sphericalVariationOn_def] at hle
      calc
        ENNReal.ofReal (b - a) = ∑ _i ∈ Finset.range n, ENNReal.ofReal ((b - a) / n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            mul_div_cancel₀ _ hn_pos.ne']
        _ = ∑ i ∈ Finset.range n,
              ENNReal.ofReal (sphericalDist (TauCeti.greatCircle p q hpq (u i))
                (TauCeti.greatCircle p q hpq (u (i + 1)))) := by
          refine Finset.sum_congr rfl fun i hi ↦ congrArg ENNReal.ofReal ?_
          rw [sphericalDist_def, TauCeti.inner_greatCircle, ← Real.cos_neg,
            show -(u i - u (i + 1)) = u (i + 1) - u i by ring, hsub i hi,
            Real.arccos_cos hstep_nonneg hstep_le_pi]
        _ ≤ sphericalVariationOn (fun t ↦ TauCeti.greatCircle p q hpq t) (Icc a b) := hle

end GreatCircleLength

/-! ### Radó's Open Hemisphere Theorem (1935) under Standard Lean Axioms -/

section RadoTheorem

/-- **Radó's Open Hemisphere Theorem** (1935), proved under standard Lean axioms in an arbitrary
real inner product space `E`: any continuous closed curve `γ` on `Metric.sphere (0 : E) 1` of
total geodesic variation strictly less than `2π` is contained in an open hemisphere
`Metric.openHemisphere (u : E)`. -/
theorem rado_openHemisphere_of_sphericalVariationOn_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → sphere (0 : E) 1} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hlen : sphericalVariationOn γ (Icc a b) < ENNReal.ofReal (2 * Real.pi)) :
    ∃ u : sphere (0 : E) 1, ∀ t ∈ Icc a b, γ t ∈ openHemisphere (u : E) := by
  let g : ℝ → GeodesicSphere E := fun t ↦ GeodesicSphere.mk (γ t)
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_geodesicSphere_mk hcont
  have hg_bv : BoundedVariationOn g (Icc a b) := by
    rw [BoundedVariationOn, ← sphericalVariationOn_eq_eVariationOn]
    exact ne_top_of_lt (lt_trans hlen ENNReal.ofReal_lt_top)
  have himg := BoundedVariationOn.image_variationOnFromTo_Icc hg_bv hg_cont hab
  set L : ℝ := (eVariationOn g (Icc a b)).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_lt : L < 2 * Real.pi := by
    have hfin : sphericalVariationOn γ (Icc a b) ≠ ⊤ :=
      ne_top_of_lt (lt_trans hlen ENNReal.ofReal_lt_top)
    rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hlen
    rwa [sphericalVariationOn_eq_eVariationOn] at hlen
  have hhalf_mem : L / 2 ∈ variationOnFromTo g (Icc a b) a '' Icc a b := by
    rw [himg]
    exact ⟨by linarith, by linarith⟩
  rcases hhalf_mem with ⟨c, hc_mem, hc_eq⟩
  have hloc_bv : LocallyBoundedVariationOn g (Icc a b) := hg_bv.locallyBoundedVariationOn
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hcb_eq : variationOnFromTo g (Icc a b) c b = L / 2 := by
    have hadd := variationOnFromTo.add hloc_bv ha_mem hc_mem hb_mem
    have hab_eq : variationOnFromTo g (Icc a b) a b = L := by
      rw [variationOnFromTo.eq_of_le g (Icc a b) hab, inter_eq_right.mpr Subset.rfl]
    linarith
  have hdist_le : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      sphericalDist (γ x) (γ y) ≤ variationOnFromTo g (Icc a b) x y := by
    intro x y hx hy hxy
    rw [variationOnFromTo.eq_of_le g (Icc a b) hxy]
    have hfin_xy : eVariationOn g (Icc a b ∩ Icc x y) ≠ ⊤ := hloc_bv x y hx hy
    have he := eVariationOn.edist_le (s := Icc a b ∩ Icc x y) g ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    have hed : edist (g x) (g y) = ENNReal.ofReal (sphericalDist (γ x) (γ y)) := rfl
    rw [hed] at he
    have hto := ENNReal.toReal_mono hfin_xy he
    rwa [ENNReal.toReal_ofReal (sphericalDist_nonneg _ _)] at hto
  have hdist_ac : sphericalDist (γ a) (γ c) ≤ L / 2 := by
    have hle := hdist_le ha_mem hc_mem hc_mem.1
    rwa [hc_eq] at hle
  have hne_neg : γ a ≠ -(γ c) := by
    intro heq
    have hpi : sphericalDist (γ a) (γ c) = Real.pi := by
      rw [heq, sphericalDist_comm, sphericalDist_neg_right, sphericalDist_self, sub_zero]
    linarith
  refine ⟨Metric.slerp (γ a) (γ c) (1 / 2), fun t ht_mem ↦ ?_⟩
  have hsum_dist : sphericalDist (γ t) (γ a) + sphericalDist (γ t) (γ c) < Real.pi := by
    rcases le_total t c with htc | hct
    · have h1 := hdist_le ha_mem ht_mem ht_mem.1
      have h2 := hdist_le ht_mem hc_mem htc
      have hadd := variationOnFromTo.add hloc_bv ha_mem ht_mem hc_mem
      rw [sphericalDist_comm (γ t) (γ a)]
      linarith
    · have h1 := hdist_le hc_mem ht_mem hct
      have h2 := hdist_le ht_mem hb_mem ht_mem.2
      have hadd := variationOnFromTo.add hloc_bv hc_mem ht_mem hb_mem
      rw [← hclosed] at h2
      rw [sphericalDist_comm (γ t) (γ c)]
      linarith
  rw [mem_openHemisphere, Metric.coe_slerp_half_eq_inv_norm_smul hne_neg, inner_smul_right]
  have hnorm_pos : 0 < ‖(γ a : E) + (γ c : E)‖ := by
    rw [norm_pos_iff]
    intro hzero
    apply hne_neg
    exact Subtype.ext (eq_neg_of_add_eq_zero_left hzero)
  refine mul_pos (inv_pos.mpr hnorm_pos) ?_
  by_contra hle
  push Not at hle
  rw [inner_add_right] at hle
  have hle_neg : ⟪(γ t : E), (γ a : E)⟫ ≤ ⟪(γ t : E), ((-(γ c) : sphere (0 : E) 1) : E)⟫ := by
    rw [coe_neg_sphere, inner_neg_right]
    linarith
  have hd_neg := (sphericalDist_le_iff (γ t) (-(γ c)) (γ t) (γ a)).mpr hle_neg
  rw [sphericalDist_neg_right] at hd_neg
  linarith

/-- Concrete sharpness witness under standard Lean axioms for Radó's theorem: a great circle arc
on `[0, 2π]` has geodesic variation `2π` and cannot lie in any open hemisphere. -/
theorem rado_sharpness_greatCircle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) :
    sphericalVariationOn (fun t ↦ TauCeti.greatCircle p q hpq t) (Icc 0 (2 * Real.pi)) =
        ENNReal.ofReal (2 * Real.pi) ∧
      ¬ ∃ u : sphere (0 : E) 1, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        TauCeti.greatCircle p q hpq t ∈ openHemisphere (u : E) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine ⟨by simpa only [sub_zero] using sphericalVariationOn_greatCircle p q hpq h2pi, ?_⟩
  rintro ⟨u, hu⟩
  have h0 := mem_openHemisphere.mp (hu 0 ⟨le_rfl, h2pi⟩)
  have hpi := mem_openHemisphere.mp (hu Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  rw [TauCeti.greatCircle_zero] at h0
  have hneg : TauCeti.greatCircle p q hpq Real.pi = -p := by
    simpa only [zero_add, TauCeti.greatCircle_zero] using TauCeti.greatCircle_add_pi p q hpq 0
  rw [hneg, coe_neg_sphere, inner_neg_left] at hpi
  linarith

end RadoTheorem

/-! ### Bernstein's Hemispherical Isoperimetric Inequality (1905) -/

section BernsteinIsoperimetric

private lemma coe_sphere_ne_zero (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have hn := norm_eq_of_mem_sphere u
  simp [h] at hn

private lemma toSphere_volume_closedHemisphere_le_fin3
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (closedHemisphere (u : EuclideanSpace ℝ (Fin 3))) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  have hunion : closedHemisphere (u : EuclideanSpace ℝ (Fin 3)) =
      openHemisphere (u : EuclideanSpace ℝ (Fin 3)) ∪
        {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0} := by
    ext x
    simp only [mem_closedHemisphere, mem_union, mem_openHemisphere, Set.mem_ofPred_eq,
      le_iff_lt_or_eq, eq_comm]
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0} = 0 :=
    toSphere_volume_greatCircle_eq_zero (coe_sphere_ne_zero u)
  rw [hunion]
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (openHemisphere (u : EuclideanSpace ℝ (Fin 3)) ∪
          {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0})
        ≤ (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
            (openHemisphere (u : EuclideanSpace ℝ (Fin 3))) +
            (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
              {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
                ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0} :=
          measure_union_le _ _
    _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [toSphere_volume_openHemisphere_fin3 (coe_sphere_ne_zero u), hnull, add_zero]

private lemma exists_unitSpeed_lipschitz_reparam
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a < b) {γ : ℝ → sphere (0 : E) 1}
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hfin : sphericalVariationOn γ (Icc a b) ≠ ⊤) :
    let L : ℝ := (sphericalVariationOn γ (Icc a b)).toReal
    0 < L ∧ ∃ η : ℝ → sphere (0 : E) 1,
      η 0 = η L ∧ InjOn η (Ico 0 L) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|) ∧
      η '' Icc 0 L = γ '' Icc a b := by
  intro L
  let g : ℝ → GeodesicSphere E := fun t ↦ GeodesicSphere.mk (γ t)
  have hg_bv : BoundedVariationOn g (Icc a b) := by
    rw [BoundedVariationOn, ← sphericalVariationOn_eq_eVariationOn]; exact hfin
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_geodesicSphere_mk hcont
  have hg_inj : InjOn g (Ico a b) := fun s hs t ht hEq ↦
    hinj hs ht (congrArg GeodesicSphere.val hEq)
  have hg_closed : g a = g b := congrArg GeodesicSphere.mk hclosed
  have hL_eq : L = (eVariationOn g (Icc a b)).toReal := by
    dsimp only [L]; rw [sphericalVariationOn_eq_eVariationOn]
  have hL_pos : 0 < L := by
    rw [hL_eq]
    exact hg_bv.toReal_eVariationOn_pos_of_injOn_Ioo hab (hg_inj.mono Ioo_subset_Ico_self)
  obtain ⟨h, hlip, _, _, h0, hL, himg, hiff⟩ :=
    hg_bv.exists_simple_closed_arclength_parametrization hg_cont hg_inj hg_closed hab.le
  refine ⟨hL_pos, fun s ↦ (h s).val, ?_, ?_, ?_, ?_⟩
  · rw [hL_eq]; exact congrArg GeodesicSphere.val (h0.trans (hg_closed.trans hL.symm))
  · intro s hs t ht hEq
    rw [hL_eq] at hs ht
    have hEq' : h s = h t := by
      cases hhs : h s; cases hht : h t; simp only [hhs, hht] at hEq; subst hEq; rfl
    rcases (hiff s (Ico_subset_Icc_self hs) t (Ico_subset_Icc_self ht)).mp hEq' with
      rfl | ⟨_, h2⟩ | ⟨h1, _⟩
    · rfl
    · exact absurd h2 ht.2.ne
    · exact absurd h1 hs.2.ne
  · intro s hs t ht
    rw [hL_eq] at hs ht
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hlip s hs t ht
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, geodesicSphere_dist_eq] using hdist
  · rw [hL_eq]
    ext x; refine ⟨fun ⟨s, hs, hx⟩ ↦ ?_, fun ⟨t, ht, hx⟩ ↦ ?_⟩
    · have hmem : h s ∈ g '' Icc a b := himg ▸ ⟨s, hs, rfl⟩
      rcases hmem with ⟨t, ht, hgt⟩
      exact ⟨t, ht, by dsimp only at hx; rw [← hx, ← hgt]⟩
    · have hmem : g t ∈ h '' Icc 0 (eVariationOn g (Icc a b)).toReal := himg.symm ▸ ⟨t, ht, rfl⟩
      rcases hmem with ⟨s, hs, hst⟩
      exact ⟨s, hs, by dsimp only; rw [← hx, hst]⟩

private lemma norm_sub_eq_two_sin_half_sphericalDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ = 2 * Real.sin (sphericalDist x y / 2) := by
  have hsq : ‖(x : E) - (y : E)‖ ^ 2 = (2 * Real.sin (sphericalDist x y / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_pow,
      ← cos_sphericalDist x y]
    have h := Real.cos_two_mul' (sphericalDist x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    nlinarith [Real.sin_sq_add_cos_sq (sphericalDist x y / 2)]
  have hsin_nn : 0 ≤ Real.sin (sphericalDist x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [sphericalDist_nonneg x y]) (by linarith [sphericalDist_le_pi x y, Real.pi_pos])
  nlinarith [norm_nonneg ((x : E) - (y : E))]

private lemma sphericalVariationOn_Icc_eq_sum_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → sphere (0 : E) 1) {a b : ℝ} (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / n)
    sphericalVariationOn γ (Icc a b) =
      ∑ k ∈ Finset.range n, sphericalVariationOn γ (Icc (t k) (t (k + 1))) := by
  intro t
  have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hmono : ∀ k, t 0 ≤ t k := fun k ↦ by
    dsimp only [t]; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep)
  have hsucc : ∀ k, t k ≤ t (k + 1) := fun k ↦ by
    dsimp only [t]; push_cast; linarith
  have hrec : ∀ m : ℕ, sphericalVariationOn γ (Icc (t 0) (t m)) =
      ∑ k ∈ Finset.range m, sphericalVariationOn γ (Icc (t k) (t (k + 1))) := by
    intro m; induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Icc_self]
      rw [sphericalVariationOn_eq_eVariationOn]
      exact eVariationOn.subsingleton _ subsingleton_singleton
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih,
        sphericalVariationOn_Icc_add_Icc γ (hmono k) (hsucc k)]
  have ht0 : t 0 = a := by simp [t]
  have htn : t n = b := by
    dsimp only [t]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]; ring
  rw [← ht0, ← htn]; exact hrec n

private lemma eVariationOn_Icc_eq_sum_uniform
    {X : Type*} [PseudoEMetricSpace X] (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / n)
    eVariationOn f (Icc a b) = ∑ k ∈ Finset.range n, eVariationOn f (Icc (t k) (t (k + 1))) := by
  intro t
  have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hmono : ∀ k, t 0 ≤ t k := fun k ↦ by
    dsimp only [t]; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep)
  have hsucc : ∀ k, t k ≤ t (k + 1) := fun k ↦ by
    dsimp only [t]; push_cast; linarith
  have hrec : ∀ m : ℕ, eVariationOn f (Icc (t 0) (t m)) =
      ∑ k ∈ Finset.range m, eVariationOn f (Icc (t k) (t (k + 1))) := by
    intro m; induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Icc_self]
      exact eVariationOn.subsingleton _ subsingleton_singleton
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← Set.univ_inter (Icc (t 0) (t k)),
        ← Set.univ_inter (Icc (t k) (t (k + 1))), ← Set.univ_inter (Icc (t 0) (t (k + 1))),
        eVariationOn.Icc_add_Icc f (hmono k) (hsucc k) (Set.mem_univ _)]
  have ht0 : t 0 = a := by simp [t]
  have htn : t n = b := by
    dsimp only [t]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]; ring
  rw [← ht0, ← htn]; exact hrec n

private lemma sphericalVariationOn_eq_eVariationOn_coe
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → sphere (0 : E) 1} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) :
    sphericalVariationOn γ (Icc a b) = eVariationOn (fun t ↦ (γ t : E)) (Icc a b) := by
  apply le_antisymm
  · suffices hmul : ∀ c : ℝ, 1 < c →
        sphericalVariationOn γ (Icc a b) ≤
          ENNReal.ofReal c * eVariationOn (fun t ↦ (γ t : E)) (Icc a b) by
      by_cases htop : eVariationOn (fun t ↦ (γ t : E)) (Icc a b) = ⊤
      · rw [htop]; exact le_top
      · have hle_all : ∀ n : ℕ, sphericalVariationOn γ (Icc a b) ≤
            ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) * eVariationOn (fun t ↦ (γ t : E)) (Icc a b) :=
          fun n ↦ hmul _ (lt_add_of_pos_right 1 (by positivity))
        have htend : Filter.Tendsto
            (fun n : ℕ ↦ ENNReal.ofReal (1 + ((n : ℝ) + 1)⁻¹) *
              eVariationOn (fun t ↦ (γ t : E)) (Icc a b))
            Filter.atTop (𝓝 (ENNReal.ofReal 1 * eVariationOn (fun t ↦ (γ t : E)) (Icc a b))) := by
          refine ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
            (Or.inr htop)
          simpa [one_div] using
            (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ge_of_tendsto htend (Filter.Eventually.of_forall hle_all)
    intro c hc
    have hθ_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < Real.pi / 2 ∧
        ∀ θ ∈ Icc (0 : ℝ) δ₀, θ ≤ c * Real.sin θ := by
      have hlim : Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        rw [hasDerivAt_iff_tendsto_slope] at hderiv
        refine (hderiv.mono_left (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with θ hθ
        simp [slope_def_field, Real.sin_zero]
      have hcinv : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
      have hev := hlim.eventually (Ioi_mem_nhds hcinv)
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ⟨min (r / 2) (Real.pi / 4), lt_min (half_pos hr_pos) (by positivity),
        (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun θ hθ ↦ ?_⟩
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · simp
      · have hdist : θ ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
          exact hθ.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
        have hgt : c⁻¹ < Real.sin θ / θ := hr ⟨hdist, hθ_pos⟩
        have h1 : c⁻¹ * θ < Real.sin θ := (lt_div_iff₀ hθ_pos).mp hgt
        have h2 := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < c)
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith : c ≠ 0), one_mul] at h2
        exact h2.le
    obtain ⟨δ₀, hδ₀_pos, _, hδ₀⟩ := hθ_ex
    have hg_uc : UniformContinuousOn (fun t ↦ GeodesicSphere.mk (γ t)) (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_geodesicSphere_mk hcont)
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc (2 * δ₀) (by positivity)
    let N : ℕ := Nat.ceil ((b - a) / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hstep_lt : (b - a) / N < δ := by
      have hceil : (b - a) / δ < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil ((b - a) / δ)]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      exact by simpa [div_lt_iff₀ hδ_pos, mul_comm] using hceil
    let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / N)
    rw [sphericalVariationOn_Icc_eq_sum_uniform γ hab N hN_pos,
      eVariationOn_Icc_eq_sum_uniform (fun s ↦ (γ s : E)) hab N hN_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hsub_ab : Icc (t k) (t (k + 1)) ⊆ Icc a b := fun s hs ↦ by
      have hstep_nn : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (by positivity)
      have htk_ge : a ≤ t k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep_nn)
      have htk1_le : t (k + 1) ≤ b := by
        dsimp only [t]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
        calc a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)
            ≤ a + (N : ℝ) * ((b - a) / N) := by gcongr
          _ = b := by rw [mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]; ring
      exact ⟨htk_ge.trans hs.1, hs.2.trans htk1_le⟩
    rw [sphericalVariationOn_def]
    refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
    have hsum_le : ∑ i ∈ Finset.range m,
          ENNReal.ofReal (sphericalDist (γ (u i)) (γ (u (i + 1)))) ≤
        ENNReal.ofReal c * ∑ i ∈ Finset.range m, edist ((γ (u i) : E)) ((γ (u (i + 1)) : E)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hu1 : u i ∈ Icc a b := hsub_ab (hu_mem i)
      have hu2 : u (i + 1) ∈ Icc a b := hsub_ab (hu_mem (i + 1))
      have hdist_u : dist (u i) (u (i + 1)) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu_mono (Nat.le_succ i)))]
        have hdiff : t (k + 1) - t k = (b - a) / N := by dsimp only [t]; push_cast; ring
        linarith [(hu_mem i).1, (hu_mem (i + 1)).2]
      have hsd_lt : sphericalDist (γ (u i)) (γ (u (i + 1))) < 2 * δ₀ := by
        simpa only [geodesicSphere_dist_eq] using hδ (u i) hu1 (u (i + 1)) hu2 hdist_u
      have hineq : sphericalDist (γ (u i)) (γ (u (i + 1))) ≤
          c * ‖(γ (u i) : E) - (γ (u (i + 1)) : E)‖ := by
        rw [norm_sub_eq_two_sin_half_sphericalDist]
        have h2 := hδ₀ (sphericalDist (γ (u i)) (γ (u (i + 1))) / 2)
          ⟨by linarith [sphericalDist_nonneg (γ (u i)) (γ (u (i + 1)))], by linarith⟩
        linarith
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (by linarith : 0 ≤ c)]
      exact ENNReal.ofReal_le_ofReal hineq
    refine hsum_le.trans (mul_le_mul_right ?_ _)
    rw [eVariationOn]
    refine le_iSup_of_le ⟨m, ⟨u, hu_mono, hu_mem⟩⟩ (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ edist_comm _ _
  · rw [eVariationOn, sphericalVariationOn_def]
    refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
    refine le_iSup_of_le ⟨m, ⟨u, hu_mono, hu_mem⟩⟩ (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [edist_dist, dist_eq_norm, norm_sub_eq_two_sin_half_sphericalDist, sphericalDist_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Real.sin_le (by linarith [sphericalDist_nonneg (γ (u i)) (γ (u (i + 1)))] :
      0 ≤ sphericalDist (γ (u i)) (γ (u (i + 1))) / 2)]

private lemma sphericalVariationOn_eq_of_image_eq_sphericalCircle
    {a b : ℝ} {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (himg : γ '' Icc a b =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = t}) :
    sphericalVariationOn γ (Icc a b) =
      ENNReal.ofReal (2 * Real.pi * Real.sqrt (1 - t ^ 2)) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let proj : E3 →L[ℝ] (ℝ ∙ (c : E3))ᗮ := (ℝ ∙ (c : E3))ᗮ.orthogonalProjectionOnto
  let φ : E3 →L[ℝ] ℂ := (Geometry.Sphere.gnomonicPlaneIso c).symm.toContinuousLinearMap.comp proj
  let α : ℝ → ℂ := fun s ↦ φ (γ s : E3)
  have hinner_on : ∀ s ∈ Icc a b, ⟪(γ s : E3), (c : E3)⟫ = t := fun s hs ↦ by
    have hmem : γ s ∈ γ '' Icc a b := ⟨s, hs, rfl⟩
    rw [himg] at hmem; exact hmem
  have hproj_sub : ∀ x : E3, ⟪x, (c : E3)⟫ = t → (proj x : E3) = x - t • (c : E3) := fun x hx ↦ by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ (c : E3)) x
    have hsp : (ℝ ∙ (c : E3)).starProjection x = t • (c : E3) := by
      simp only [Submodule.starProjection_singleton, norm_eq_of_mem_sphere c, one_pow,
        RCLike.ofReal_one, div_one]
      rw [real_inner_comm x (c : E3), hx]
    have horth : (ℝ ∙ (c : E3))ᗮ.starProjection x = x - t • (c : E3) :=
      eq_sub_of_add_eq' (hsp ▸ hsum)
    exact horth
  have hdist_eq : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      dist (α s) (α r) = dist ((γ s : E3)) ((γ r : E3)) := fun s hs r hr ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(Geometry.Sphere.gnomonicPlaneIso c).symm (proj (γ s : E3)) -
      (Geometry.Sphere.gnomonicPlaneIso c).symm (proj (γ r : E3))‖ = ‖(γ s : E3) - (γ r : E3)‖
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, Submodule.coe_sub,
      hproj_sub _ (hinner_on s hs), hproj_sub _ (hinner_on r hr), sub_sub_sub_cancel_right]
  have hα_cont : ContinuousOn α (Icc a b) :=
    φ.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn hcont)
  have hα_inj : InjOn α (Ioo a b) := fun s hs r hr hEq ↦ by
    have hd : dist ((γ s : E3)) ((γ r : E3)) = 0 := by
      rw [← hdist_eq s (Ioo_subset_Icc_self hs) r (Ioo_subset_Icc_self hr), hEq, dist_self]
    exact hinj hs hr (Subtype.ext (dist_eq_zero.mp hd))
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hα_img : α '' Icc a b = sphere (0 : ℂ) (Real.sqrt (1 - t ^ 2)) := by
    ext z; simp only [mem_sphere, dist_zero_right]
    refine ⟨fun ⟨s, hs, hsz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [← hsz]
      have hsq : ‖α s‖ ^ 2 = 1 - t ^ 2 := by
        change ‖(Geometry.Sphere.gnomonicPlaneIso c).symm (proj (γ s : E3))‖ ^ 2 = 1 - t ^ 2
        rw [LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, hproj_sub _ (hinner_on s hs),
          norm_sub_sq_real, norm_eq_of_mem_sphere (γ s), norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere c, mul_one, inner_smul_right, hinner_on s hs, sq_abs]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    · let w : (ℝ ∙ (c : E3))ᗮ := Geometry.Sphere.gnomonicPlaneIso c z
      have hwc : ⟪(w : E3), (c : E3)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      have hwn : ‖(w : E3)‖ = Real.sqrt (1 - t ^ 2) := by
        rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, hz]
      let x : sphere (0 : E3) 1 := ⟨t • (c : E3) + (w : E3), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖t • (c : E3) + (w : E3)‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere c, mul_one,
            sq_abs, hwn, Real.sq_sqrt h1t.le, real_inner_smul_left,
            real_inner_comm (w : E3) (c : E3), hwc, mul_zero, mul_zero, add_zero]; ring
        nlinarith [norm_nonneg (t • (c : E3) + (w : E3))])⟩
      have hxc : ⟪(x : E3), (c : E3)⟫ = t := by
        simp only [x, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere c, one_pow, mul_one, hwc, add_zero]
      have hx_mem : x ∈ γ '' Icc a b := by rw [himg]; exact hxc
      obtain ⟨s, hs, hsx⟩ := hx_mem
      refine ⟨s, hs, ?_⟩
      change (Geometry.Sphere.gnomonicPlaneIso c).symm (proj (γ s : E3)) = z
      rw [hsx]
      have hpx : proj (x : E3) = w := Subtype.ext (by
        rw [hproj_sub (x : E3) hxc]; simp [x])
      rw [hpx, LinearIsometryEquiv.symm_apply_apply]
  have hev_eq : eVariationOn (fun s ↦ (γ s : E3)) (Icc a b) = eVariationOn α (Icc a b) := by
    rw [eVariationOn, eVariationOn]
    congr 1; funext ⟨m, u, hu_mono, hu_mem⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, edist_dist, ← hdist_eq (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i)]
  rw [sphericalVariationOn_eq_eVariationOn_coe hab hcont, hev_eq,
    hα_cont.eVariationOn_eq_of_image_eq_sphere hα_inj hα_img]

private lemma isConnected_openSphericalCap_fin3
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    IsConnected (openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t) := by
  have hc_mem : c ∈ openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t := by
    rw [mem_openSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c, one_pow]
    exact ht.2
  refine IsPathConnected.isConnected ⟨c, hc_mem, fun y hy ↦ ?_⟩
  have hyc_ne : c ≠ -y := fun h ↦ by
    have h1 : ⟪(y : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = -1 := by
      rw [show y = -c from by rw [h, neg_neg], coe_neg_sphere, inner_neg_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c, one_pow]
    linarith [mem_openSphericalCap.mp hy, ht.1]
  refine ⟨⟨⟨fun s ↦ slerp c y (s : ℝ), continuous_iff_continuousAt.mpr fun s ↦
    (continuousAt_slerp hyc_ne s.1).comp (f := fun r : unitInterval ↦ (c, y, (r : ℝ)))
      (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)).continuousAt⟩,
    slerp_zero c y, slerp_one hyc_ne⟩, fun s ↦ ?_⟩
  rw [mem_openSphericalCap]
  change t < ⟪(slerp c y (s : ℝ) : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫
  rw [inner_slerp_left hyc_ne]
  have hθ_mem := arccos_inner_mem_Ico_of_ne_neg hyc_ne
  have hcos_ge :
      Real.cos (Real.arccos ⟪(c : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) ≤
        Real.cos ((s : ℝ) *
          Real.arccos ⟪(c : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg s.2.1 hθ_mem.1, (mul_le_of_le_one_left hθ_mem.1 s.2.2).trans hθ_mem.2.le⟩
      ⟨hθ_mem.1, hθ_mem.2.le⟩ (mul_le_of_le_one_left hθ_mem.1 s.2.2)
  rw [Real.cos_arccos (inner_unitSphere_mem_Icc c y).1 (inner_unitSphere_mem_Icc c y).2] at hcos_ge
  exact lt_of_lt_of_le (by rw [real_inner_comm]; exact mem_openSphericalCap.mp hy) hcos_ge

private lemma toSphere_volume_openSphericalCap_fin3
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  set r : ℝ := Real.arccos t
  have hr0 : 0 ≤ r := Real.arccos_nonneg t
  have hrpi : r ≤ Real.pi := Real.arccos_le_pi t
  have hcos : Real.cos r = t := Real.cos_arccos ht.1 ht.2
  set C : Set (sphere (0 : E3) 1) := openSphericalCap (c : E3) t
  have hC_meas : MeasurableSet C := (isOpen_openSphericalCap _ _).measurableSet
  have h1 := lintegral_toSphere_eq_lintegral_polar
    (hd := by rw [finrank_euclideanSpace_fin]; norm_num) c
    (f := C.indicator 1) (measurable_const.indicator hC_meas)
  rw [lintegral_indicator_one hC_meas] at h1
  rw [show (volume : Measure E3).toSphere C = _ from h1]
  have hfin3 : Module.finrank ℝ E3 - 2 = 1 := by rw [finrank_euclideanSpace_fin]
  have hfin2 : Module.finrank ℝ (ℝ ∙ (c : E3))ᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (c : E3))
    have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [finrank_span_singleton (coe_sphere_ne_zero c), h3] at hadd; omega
  have hinner : ∀ θ : sphere (0 : (ℝ ∙ (c : E3))ᗮ) 1,
      ∫⁻ s in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin s ^ (Module.finrank ℝ E3 - 2)) *
        C.indicator 1 (polarSphere c (θ, s)) = ENNReal.ofReal (1 - t) := fun θ ↦ by
    have hcongr : ∫⁻ s in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin s ^ (Module.finrank ℝ E3 - 2)) *
            C.indicator 1 (polarSphere c (θ, s)) =
        ∫⁻ s in Ioo (0 : ℝ) Real.pi,
          (Ioo (0 : ℝ) r).indicator (fun u ↦ ENNReal.ofReal (Real.sin u)) s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hfin3, pow_one]
      by_cases hsr : s < r
      · have hmem : polarSphere c (θ, s) ∈ C := by
          rw [mem_openSphericalCap, inner_polarSphere_self, ← hcos]
          exact Real.strictAntiOn_cos ⟨hs.1.le, hs.2.le⟩ ⟨hr0, hrpi⟩ hsr
        have hsIoo : s ∈ Ioo (0 : ℝ) r := ⟨hs.1, hsr⟩
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem hsIoo]
      · have hnot : polarSphere c (θ, s) ∉ C := by
          rw [mem_openSphericalCap, inner_polarSphere_self, ← hcos]; push Not at hsr ⊢
          exact Real.strictAntiOn_cos.antitoneOn ⟨hr0, hrpi⟩ ⟨hs.1.le, hs.2.le⟩ hsr
        have hsnot : s ∉ Ioo (0 : ℝ) r := fun h ↦ hsr h.2
        rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem hsnot]
    rw [hcongr, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hsub : Ioo (0 : ℝ) r ∩ Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) r :=
      inter_eq_left.mpr fun s hs ↦ ⟨hs.1, hs.2.trans_le hrpi⟩
    rw [hsub, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) r), 0 ≤ Real.sin s :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans hrpi))
    rw [← ofReal_integral_eq_lintegral_ofReal Real.continuous_sin.integrableOn_Ioc hae,
      ← intervalIntegral.integral_of_le hr0, integral_sin, Real.cos_zero, hcos]
  rw [lintegral_congr hinner]
  have huniv2 : (volume : Measure (ℝ ∙ (c : E3))ᗮ).toSphere univ =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, hfin2]
    have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.rpow_one, Real.Gamma_one, div_one]
  rw [lintegral_const, huniv2, ← ENNReal.ofReal_mul (by linarith [ht.2])]; ring_nf

private lemma bernstein_eq_of_sphericalCircle
    {a b : ℝ} (hab : a < b) {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b))
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hconn : IsConnected D)
    (hhemi : D ⊆ closedHemisphere (u : EuclideanSpace ℝ (Fin 3)))
    (hfr : frontier D = γ '' Icc a b)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (himg : γ '' Icc a b =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = t}) :
    let L : ℝ := (sphericalVariationOn γ (Icc a b)).toReal
    let A : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D).toReal
    L ^ 2 = 4 * Real.pi * A - A ^ 2 := by
  intro L A
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hL_eq : L = 2 * Real.pi * Real.sqrt (1 - t ^ 2) := by
    dsimp only [L]
    rw [sphericalVariationOn_eq_of_image_eq_sphericalCircle hab.le hcont
      (hinj.mono Ioo_subset_Ico_self) ht himg, ENNReal.toReal_ofReal (by positivity)]
  let C1 : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t
  let C2 : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    openSphericalCap
      ((-c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) (-t)
  have hC1_disj : Disjoint C1 (frontier D) := by
    rw [hfr, himg, disjoint_left]; intro x hx1 hx2
    exact ne_of_gt (mem_openSphericalCap.mp hx1) hx2
  have hC2_disj : Disjoint C2 (frontier D) := by
    rw [hfr, himg, disjoint_left]; intro x hx1 hx2
    have h1 := mem_openSphericalCap.mp hx1
    rw [coe_neg_sphere, inner_neg_right] at h1
    have h2 : ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = t := hx2
    linarith
  have hD_sub : D ⊆ C1 ∪ C2 := fun x hxD ↦ by
    have hx_notfr : x ∉ frontier D := fun h ↦ by
      have h2 := h.2; rw [hopen.interior_eq] at h2; exact h2 hxD
    rw [hfr, himg] at hx_notfr
    rcases lt_or_gt_of_ne hx_notfr with hlt | hgt
    · exact Or.inr (by rw [mem_openSphericalCap, coe_neg_sphere, inner_neg_right]; linarith)
    · exact Or.inl (mem_openSphericalCap.mpr hgt)
  have hC1_conn := isConnected_openSphericalCap_fin3 c (t := t) ⟨by linarith [ht.1], ht.2⟩
  have hC2_conn := isConnected_openSphericalCap_fin3 (-c) (t := -t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hA_eq : A = 2 * Real.pi * (1 - t) := by
    have hcases : D = C1 ∨ D = C2 := by
      rcases hC1_conn.isPreconnected.subset_interior_or_subset_compl_closure hC1_disj with h1 | h1
      · rcases hC2_conn.isPreconnected.subset_interior_or_subset_compl_closure hC2_disj with h2 | h2
        · exfalso
          rw [hopen.interior_eq] at h1 h2
          have htot : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D =
              ENNReal.ofReal (4 * Real.pi) := by
            have hdisj12 : Disjoint C1 C2 := disjoint_left.mpr fun x hx1 hx2 ↦ by
              have hlt := mem_openSphericalCap.mp hx2
              rw [coe_neg_sphere, inner_neg_right] at hlt
              linarith [mem_openSphericalCap.mp hx1]
            have hge : ENNReal.ofReal (2 * Real.pi * (1 - t)) +
                ENNReal.ofReal (2 * Real.pi * (1 + t)) ≤
                (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D := by
              rw [← toSphere_volume_openSphericalCap_fin3 c ⟨by linarith [ht.1], ht.2.le⟩,
                show 1 + t = 1 - (-t) by ring,
                ← toSphere_volume_openSphericalCap_fin3 (-c)
                  ⟨by linarith [ht.2], by linarith [ht.1]⟩,
                ← measure_union hdisj12 (isOpen_openSphericalCap _ _).measurableSet]
              exact measure_mono (union_subset h1 h2)
            rw [← ENNReal.ofReal_add (by nlinarith [ht.2, Real.pi_pos])
              (by nlinarith [ht.1, Real.pi_pos]),
              show 2 * Real.pi * (1 - t) + 2 * Real.pi * (1 + t) = 4 * Real.pi by ring] at hge
            exact le_antisymm ((measure_mono (subset_univ D)).trans_eq toSphere_volume_univ_fin3)
              hge
          have hle := (measure_mono hhemi).trans (toSphere_volume_closedHemisphere_le_fin3 u)
          rw [htot, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
          linarith [Real.pi_pos]
        · left; rw [hopen.interior_eq] at h1
          exact subset_antisymm (fun x hxD ↦ (hD_sub hxD).resolve_right fun hx2 ↦
            h2 hx2 (subset_closure hxD)) h1
      · rcases hC2_conn.isPreconnected.subset_interior_or_subset_compl_closure hC2_disj with h2 | h2
        · right; rw [hopen.interior_eq] at h2
          exact subset_antisymm (fun x hxD ↦ (hD_sub hxD).resolve_left fun hx1 ↦
            h1 hx1 (subset_closure hxD)) h2
        · exfalso
          obtain ⟨x, hxD⟩ := hconn.nonempty
          rcases hD_sub hxD with hx1 | hx2
          · exact h1 hx1 (subset_closure hxD)
          · exact h2 hx2 (subset_closure hxD)
    rcases hcases with rfl | rfl
    · dsimp only [A]
      rw [toSphere_volume_openSphericalCap_fin3 c ⟨by linarith [ht.1], ht.2.le⟩,
        ENNReal.toReal_ofReal (by nlinarith [ht.2, Real.pi_pos])]
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · dsimp only [A, C2]
        rw [show (-0 : ℝ) = 0 by norm_num,
          toSphere_volume_openSphericalCap_fin3 (-c) ⟨by norm_num, by norm_num⟩,
          ENNReal.toReal_ofReal (by positivity)]
      · exfalso
        have hle := (measure_mono hhemi).trans (toSphere_volume_closedHemisphere_le_fin3 u)
        rw [toSphere_volume_openSphericalCap_fin3 (-c) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
        nlinarith [Real.pi_pos]
  rw [hL_eq, hA_eq, mul_pow, Real.sq_sqrt h1t.le]; ring

/-- **Bernstein's Hemispherical Isoperimetric Inequality** (F. Bernstein, 1905): for a simple closed
rectifiable curve `γ` on `Icc a b` bounding a domain `D` contained in a closed hemisphere of
`S² ⊆ EuclideanSpace ℝ (Fin 3)`, the geodesic perimeter `L` and spherical area `A` satisfy
`4π A - A² ≤ L²`, with equality if and only if `γ '' Icc a b` is a spherical circle
`{x | ⟪x, c⟫ = t}` (`t ∈ [0, 1)`). -/
theorem bernstein_hemispherical_isoperimetric
    {a b : ℝ} (hab : a < b) {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hfin : sphericalVariationOn γ (Icc a b) ≠ ⊤)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hconn : IsConnected D)
    (hhemi : D ⊆ closedHemisphere (u : EuclideanSpace ℝ (Fin 3)))
    (hfr : frontier D = γ '' Icc a b) :
    let L : ℝ := (sphericalVariationOn γ (Icc a b)).toReal
    let A : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D).toReal
    4 * Real.pi * A - A ^ 2 ≤ L ^ 2 ∧
      (L ^ 2 = 4 * Real.pi * A - A ^ 2 ↔
        ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Ico (0 : ℝ) 1,
          γ '' Icc a b =
            {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = t}) := by
  intro L A
  obtain ⟨hL_pos, η, hη_closed, hη_inj, hη_lip, hη_img⟩ :=
    exists_unitSpeed_lipschitz_reparam hab hcont hclosed hinj hfin
  have hfr_η : frontier D = η '' Icc 0 L := hfr.trans hη_img.symm
  have hineq : 4 * Real.pi * A - A ^ 2 ≤ L ^ 2 :=
    spherical_isoperimetric_ineq_of_frontier_subset_lipschitz hopen hL_pos.le hη_closed hη_lip
      hfr_η.subset
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun ⟨c, t, ht, himg⟩ ↦
    bernstein_eq_of_sphericalCircle hab hcont hinj hopen hconn hhemi hfr ht himg⟩⟩
  have hA_le : A ≤ 2 * Real.pi := by
    have hm := (measure_mono hhemi).trans (toSphere_volume_closedHemisphere_le_fin3 u)
    simpa only [A, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rcases eq_or_lt_of_le hA_le with hA2pi | hA_lt
  · exact ⟨u, 0, ⟨le_refl 0, zero_lt_one⟩,
      eq_equator_of_toSphere_eq_two_pi hab hcont hclosed hinj hopen hhemi hfr hA2pi⟩
  · have hL_lt : L < 2 * Real.pi := by nlinarith [Real.pi_pos]
    have hvar_lt : sphericalVariationOn γ (Icc a b) < ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hL_lt
    obtain ⟨v, hv⟩ :=
      rado_openHemisphere_of_sphericalVariationOn_lt hab.le hcont hclosed hvar_lt
    have hcl : closure D ⊆ openHemisphere (v : EuclideanSpace ℝ (Fin 3)) :=
      closure_subset_openHemisphere_of_frontier_subset hopen hA_lt (by
        rw [hfr]; rintro _ ⟨s, hs, rfl⟩; exact hv s hs)
    obtain ⟨c, t, ht, _, hfr_c⟩ :=
      eq_openSphericalCap_of_isoperimetric_eq_lt_two_pi hopen hconn hcl hA_lt hL_pos
        hη_closed hη_inj hη_lip hfr_η heq
    exact ⟨c, t, ⟨ht.1.le, ht.2⟩, hfr.symm.trans hfr_c⟩

/-- Spherical-cap area bound derived from `bernstein_hemispherical_isoperimetric` when `L ≤ 2π`:
`A ≤ 2π (1 - √(1 - (L / (2π))²))`, with equality if and only if the boundary is a spherical
circle. -/
theorem bernstein_area_le_sphericalCap
    {a b : ℝ} (hab : a < b) {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hfin : sphericalVariationOn γ (Icc a b) ≠ ⊤)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hconn : IsConnected D)
    (hhemi : D ⊆ closedHemisphere (u : EuclideanSpace ℝ (Fin 3)))
    (hfr : frontier D = γ '' Icc a b)
    (hL : (sphericalVariationOn γ (Icc a b)).toReal ≤ 2 * Real.pi) :
    let L : ℝ := (sphericalVariationOn γ (Icc a b)).toReal
    let A : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D).toReal
    A ≤ 2 * Real.pi * (1 - Real.sqrt (1 - (L / (2 * Real.pi)) ^ 2)) ∧
      (A = 2 * Real.pi * (1 - Real.sqrt (1 - (L / (2 * Real.pi)) ^ 2)) ↔
        ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Ico (0 : ℝ) 1,
          γ '' Icc a b =
            {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = t}) := by
  dsimp only
  set L : ℝ := (sphericalVariationOn γ (Icc a b)).toReal
  set A : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D).toReal
  obtain ⟨hineq, heq⟩ := bernstein_hemispherical_isoperimetric hab hcont hclosed hinj hfin
    hopen hconn hhemi hfr
  have hA_le_2pi : A ≤ 2 * Real.pi := by
    have hm : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere D ≤
        ENNReal.ofReal (2 * Real.pi) :=
      (measure_mono hhemi).trans (toSphere_volume_closedHemisphere_le_fin3 u)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    simpa only [A, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)] using hto
  have hpi2 : (2 * Real.pi) ≠ 0 := by positivity
  have hsq_rad : Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) =
      2 * Real.pi * Real.sqrt (1 - (L / (2 * Real.pi)) ^ 2) := by
    have hrew : 4 * Real.pi ^ 2 - L ^ 2 = (2 * Real.pi) ^ 2 * (1 - (L / (2 * Real.pi)) ^ 2) := by
      field_simp [hpi2]
      ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hrad_nonneg : 0 ≤ 4 * Real.pi ^ 2 - L ^ 2 := by nlinarith
  have hsub_sq : 4 * Real.pi ^ 2 - L ^ 2 ≤ (2 * Real.pi - A) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) ≤ 2 * Real.pi - A := by
    calc
      Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) ≤ Real.sqrt ((2 * Real.pi - A) ^ 2) :=
        Real.sqrt_le_sqrt hsub_sq
      _ = 2 * Real.pi - A := Real.sqrt_sq (sub_nonneg.mpr hA_le_2pi)
  have hbound : A ≤ 2 * Real.pi * (1 - Real.sqrt (1 - (L / (2 * Real.pi)) ^ 2)) := by
    linarith [hsq_rad]
  refine ⟨hbound, ?_⟩
  rw [← heq]
  constructor
  · intro hAeq
    have h2 : 2 * Real.pi - A = Real.sqrt (4 * Real.pi ^ 2 - L ^ 2) := by linarith [hsq_rad]
    have hsq := congrArg (· ^ 2) h2
    rw [Real.sq_sqrt hrad_nonneg] at hsq
    nlinarith
  · intro hLeq
    have h2 : (2 * Real.pi - A) ^ 2 = 4 * Real.pi ^ 2 - L ^ 2 := by linarith
    have hsq := congrArg Real.sqrt h2
    rw [Real.sqrt_sq (sub_nonneg.mpr hA_le_2pi), hsq_rad] at hsq
    linarith

/-- Concrete standard-Lean-axioms equality witness for Bernstein's inequality: an open hemisphere
in `EuclideanSpace ℝ (Fin 3)` bounded by an equatorial great circle has perimeter `L = 2π`,
surface area `A = 2π`, and achieves `4π A - A² = L²`. -/
theorem bernstein_hemisphere_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![0, 1, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
    let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![0, 0, 1], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
    have h01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
      simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_three]
    let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := TauCeti.greatCircle e₀ e₁ h01
    let L : ℝ := (sphericalVariationOn γ (Icc 0 (2 * Real.pi))).toReal
    let A : ℝ :=
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (openHemisphere (e₂ : EuclideanSpace ℝ (Fin 3)))).toReal
    L = 2 * Real.pi ∧ A = 2 * Real.pi ∧ 4 * Real.pi * A - A ^ 2 = L ^ 2 := by
  dsimp only
  set e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  set e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  set e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  have h01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_three]
  have hL : (sphericalVariationOn (TauCeti.greatCircle e₀ e₁ h01)
      (Icc 0 (2 * Real.pi))).toReal = 2 * Real.pi := by
    rw [sphericalVariationOn_greatCircle e₀ e₁ h01 (by positivity), sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  have hA : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (openHemisphere (e₂ : EuclideanSpace ℝ (Fin 3)))).toReal = 2 * Real.pi := by
    rw [toSphere_volume_openHemisphere_fin3 (coe_sphere_ne_zero e₂),
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hL, hA, ?_⟩
  rw [hL, hA]
  ring

end BernsteinIsoperimetric

end InnerProductGeometry
