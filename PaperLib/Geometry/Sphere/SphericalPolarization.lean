module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Polarization and Equimeasurable Closed Spherical Caps

In a real inner product space `E`, orthogonal hyperplane reflection across `(ℝ ∙ a)ᗮ` induces the
two-point polarization `Metric.spherePolarize a f` on `Metric.sphere (0 : E) 1`, placing
`max (f x) (f (ρ_a x))` on `{x | 0 ≤ ⟪a, x⟫_ℝ}` and `min (f x) (f (ρ_a x))` on `{x | ⟪a, x⟫_ℝ < 0}`.
Polarization preserves pointwise range bounds, continuity, Borel measurability, `LipschitzWith`
regularity, and exact superlevel measures under `TauCeti.Probability.uniformSphereMeasure E`,
increases monotone-kernel Riesz double integrals, and increases the linear alignment functional
`∫ x, u x * ⟪e, x⟫_ℝ` whenever `0 < ⟪e, a⟫_ℝ` with equality iff `u (ρ_a x) ≤ u x` on
`{x | 0 < ⟪a, x⟫_ℝ}`. For `2 ≤ Module.finrank ℝ E`, closed spherical cap measure is continuous in
the threshold, yielding equimeasurable closed spherical caps for every subset of `sphere (0 : E) 1`.

## Main declarations

* `Metric.spherePolarize`, `Metric.spherePolarize_def`, `Metric.spherePolarize_zero`,
  `Metric.spherePolarize_of_inner_nonneg`, `Metric.spherePolarize_of_inner_neg`,
  `Metric.spherePolarize_of_inner_eq_zero`, `Metric.spherePolarize_of_inner_nonpos`,
  `Metric.le_spherePolarize`, `Metric.spherePolarize_le`, `Continuous.spherePolarize`,
  `Measurable.spherePolarize`, `LipschitzWith.spherePolarize`.
* `Metric.uniformSphereMeasure_lt_spherePolarize`,
  `Metric.uniformSphereMeasure_le_spherePolarize`,
  `Metric.integral_mul_kernel_le_spherePolarize`,
  `Metric.integral_spherePolarize_mul_inner_ge`,
  `Metric.integral_spherePolarize_mul_inner_eq_iff`.
* `Metric.continuous_uniformSphereMeasure_real_closedSphericalCap`,
  `Metric.exists_closedSphericalCap_uniformSphereMeasure_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Metric

/-! ### 1. Spherical Two-Point Polarization: Regularity, Equimeasurability, Riesz, and Alignment -/

section BasicPolarize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical two-point polarization of `f : sphere (0 : E) 1 → ℝ` in direction `a : E`: equals
`max (f x) (f (ρ_a x))` when `0 ≤ ⟪a, x⟫_ℝ` and `min (f x) (f (ρ_a x))` otherwise, where `ρ_a` is
orthogonal reflection across `(ℝ ∙ a)ᗮ` restricted to the unit sphere. -/
def spherePolarize (a : E) (f : sphere (0 : E) 1 → ℝ) (x : sphere (0 : E) 1) : ℝ :=
  if 0 ≤ ⟪a, (x : E)⟫_ℝ then
    max (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x))
  else
    min (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x))

/-- Definitional unfolding of `Metric.spherePolarize`. -/
theorem spherePolarize_def (a : E) (f : sphere (0 : E) 1 → ℝ) (x : sphere (0 : E) 1) :
    spherePolarize a f x =
      if 0 ≤ ⟪a, (x : E)⟫_ℝ then
        max (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x))
      else
        min (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x)) :=
  rfl

private abbrev sphereRefl (a : E) : sphere (0 : E) 1 ≃ᵢ sphere (0 : E) 1 :=
  (EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1

private lemma coe_sphereRefl (a : E) (x : sphere (0 : E) 1) :
    (sphereRefl a x : E) = EuclideanGeometry.orthReflection a (x : E) :=
  LinearIsometryEquiv.coe_sphereIsometryEquiv_apply (EuclideanGeometry.orthReflection a) 1 x

private lemma sphereRefl_zero_apply (x : sphere (0 : E) 1) : sphereRefl (0 : E) x = x :=
  Subtype.ext <| by rw [coe_sphereRefl, EuclideanGeometry.orthReflection_zero]; rfl

private lemma sphereRefl_involutive (a : E) (x : sphere (0 : E) 1) :
    sphereRefl a (sphereRefl a x) = x :=
  Subtype.ext <| by
    rw [coe_sphereRefl, coe_sphereRefl, EuclideanGeometry.orthReflection_orthReflection]

private lemma sphereRefl_eq_self_of_inner_eq_zero {a : E} {x : sphere (0 : E) 1}
    (hx : ⟪a, (x : E)⟫_ℝ = 0) : sphereRefl a x = x :=
  Subtype.ext <| by
    rw [coe_sphereRefl, EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hx]

private lemma inner_sphereRefl_self_right (a : E) (x : sphere (0 : E) 1) :
    ⟪a, (sphereRefl a x : E)⟫_ℝ = -⟪a, (x : E)⟫_ℝ := by
  rw [coe_sphereRefl, EuclideanGeometry.inner_orthReflection_self_right]

/-- Polarization in direction `0` is the identity on functions on `sphere (0 : E) 1`. -/
@[simp, grind =]
theorem spherePolarize_zero (f : sphere (0 : E) 1 → ℝ) : spherePolarize (0 : E) f = f := by
  ext x
  rw [spherePolarize_def, inner_zero_left]
  simp only [le_refl, ↓reduceIte]
  change max (f x) (f (sphereRefl (0 : E) x)) = f x
  rw [sphereRefl_zero_apply, max_self]

/-- On the closed hemisphere `0 ≤ ⟪a, x⟫_ℝ`, `spherePolarize a f x` takes the maximum of `f x` and
its reflected value. -/
theorem spherePolarize_of_inner_nonneg {a : E} (f : sphere (0 : E) 1 → ℝ) {x : sphere (0 : E) 1}
    (hx : 0 ≤ ⟪a, (x : E)⟫_ℝ) :
    spherePolarize a f x =
      max (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x)) := by
  simp [spherePolarize_def, hx]

/-- On the open hemisphere `⟪a, x⟫_ℝ < 0`, `spherePolarize a f x` takes the minimum of `f x` and
its reflected value. -/
theorem spherePolarize_of_inner_neg {a : E} (f : sphere (0 : E) 1 → ℝ) {x : sphere (0 : E) 1}
    (hx : ⟪a, (x : E)⟫_ℝ < 0) :
    spherePolarize a f x =
      min (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x)) := by
  simp [spherePolarize_def, not_le.mpr hx]

/-- On the equator `⟪a, x⟫_ℝ = 0`, `spherePolarize a f x` equals `f x`. -/
theorem spherePolarize_of_inner_eq_zero {a : E} (f : sphere (0 : E) 1 → ℝ) {x : sphere (0 : E) 1}
    (hx : ⟪a, (x : E)⟫_ℝ = 0) : spherePolarize a f x = f x := by
  rw [spherePolarize_of_inner_nonneg f hx.ge, sphereRefl_eq_self_of_inner_eq_zero hx, max_self]

/-- On the closed opposite hemisphere `⟪a, x⟫_ℝ ≤ 0`, `spherePolarize a f x` takes the minimum of
`f x` and its reflected value (since the two values agree on the equator). -/
theorem spherePolarize_of_inner_nonpos {a : E} (f : sphere (0 : E) 1 → ℝ) {x : sphere (0 : E) 1}
    (hx : ⟪a, (x : E)⟫_ℝ ≤ 0) :
    spherePolarize a f x =
      min (f x) (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x)) := by
  rcases hx.lt_or_eq with hlt | heq
  · exact spherePolarize_of_inner_neg f hlt
  · rw [spherePolarize_of_inner_eq_zero f heq, sphereRefl_eq_self_of_inner_eq_zero heq, min_self]

/-- Pointwise lower bounds on `f` are preserved by `Metric.spherePolarize`. -/
theorem le_spherePolarize {a : E} {f : sphere (0 : E) 1 → ℝ} {m : ℝ}
    (hf : ∀ x, m ≤ f x) (x : sphere (0 : E) 1) : m ≤ spherePolarize a f x := by
  rw [spherePolarize_def]
  split_ifs
  · exact le_max_of_le_left (hf x)
  · exact le_min (hf x) (hf _)

/-- Pointwise upper bounds on `f` are preserved by `Metric.spherePolarize`. -/
theorem spherePolarize_le {a : E} {f : sphere (0 : E) 1 → ℝ} {M : ℝ}
    (hf : ∀ x, f x ≤ M) (x : sphere (0 : E) 1) : spherePolarize a f x ≤ M := by
  rw [spherePolarize_def]
  split_ifs
  · exact max_le (hf x) (hf _)
  · exact min_le_of_left_le (hf x)

private lemma dist_sphereRefl_le_of_inner_signs {a : E} {x y : sphere (0 : E) 1}
    (hx : 0 ≤ ⟪a, (x : E)⟫_ℝ) (hy : ⟪a, (y : E)⟫_ℝ ≤ 0) :
    dist (sphereRefl a x) y ≤ dist x y := by
  by_cases ha : a = 0
  · subst ha; rw [sphereRefl_zero_apply]
  · have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
      dist_eq_norm, coe_sphereRefl, EuclideanGeometry.orthReflection_apply]
    set c : ℝ := 2 * ⟪a, (x : E)⟫_ℝ / ‖a‖ ^ 2
    have hsub : (x : E) - c • a - (y : E) = ((x : E) - (y : E)) - c • a := by abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm a (x : E),
      real_inner_comm a (y : E)]
    have hcalc : -2 * (c * ⟪a, (x : E)⟫_ℝ - c * ⟪a, (y : E)⟫_ℝ) + c ^ 2 * ‖a‖ ^ 2 =
        4 * ⟪a, (x : E)⟫_ℝ * ⟪a, (y : E)⟫_ℝ / ‖a‖ ^ 2 := by
      simp only [c]; field_simp [ha2.ne']; ring
    have hnonpos : 4 * ⟪a, (x : E)⟫_ℝ * ⟪a, (y : E)⟫_ℝ / ‖a‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hx) hy) ha2.le
    linarith

end BasicPolarize

end Metric

/-- Spherical two-point polarization preserves continuity on `sphere (0 : E) 1`. -/
theorem Continuous.spherePolarize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Continuous (Metric.spherePolarize a f) := by
  let P : Set (sphere (0 : E) 1) := {x | 0 ≤ ⟪a, (x : E)⟫_ℝ}
  let N : Set (sphere (0 : E) 1) := {x | ⟪a, (x : E)⟫_ℝ ≤ 0}
  have hP : IsClosed P :=
    isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  have hN : IsClosed N :=
    isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const
  have hcov : P ∪ N = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, P, N, mem_ofPred_eq]
    exact le_total 0 ⟪a, (x : E)⟫_ℝ
  have hcont_max : Continuous (fun x ↦ max (f x)
      (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x))) :=
    hf.max (hf.comp ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1).continuous)
  have hcont_min : Continuous (fun x ↦ min (f x)
      (f ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x))) :=
    hf.min (hf.comp ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1).continuous)
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hP hN
  · exact hcont_max.continuousOn.congr fun x hx ↦ Metric.spherePolarize_of_inner_nonneg f hx
  · exact hcont_min.continuousOn.congr fun x hx ↦ Metric.spherePolarize_of_inner_nonpos f hx

/-- Spherical two-point polarization preserves Borel measurability on `sphere (0 : E) 1`. -/
theorem Measurable.spherePolarize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : E) {f : sphere (0 : E) 1 → ℝ} (hf : Measurable f) :
    Measurable (Metric.spherePolarize a f) := by
  have hcond : MeasurableSet {x : sphere (0 : E) 1 | 0 ≤ ⟪a, (x : E)⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hrefl : Measurable ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1) :=
    ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1).continuous.measurable
  exact Measurable.ite hcond (hf.max (hf.comp hrefl)) (hf.min (hf.comp hrefl))

/-- Spherical two-point polarization preserves `LipschitzWith L` on `sphere (0 : E) 1`. -/
theorem LipschitzWith.spherePolarize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) {L : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (Metric.spherePolarize a f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let σ := (EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1
  have hσ_iso : ∀ u v, dist (σ u) (σ v) = dist u v := σ.isometry.dist_eq
  have hf_le : ∀ u v, |f u - f v| ≤ (L : ℝ) * dist u v := fun u v ↦ by
    simpa only [Real.dist_eq] using hf.dist_le_mul u v
  rw [Real.dist_eq]
  have cross : ∀ u v : sphere (0 : E) 1, 0 ≤ ⟪a, (u : E)⟫_ℝ → ⟪a, (v : E)⟫_ℝ ≤ 0 →
      |Metric.spherePolarize a f u - Metric.spherePolarize a f v| ≤ (L : ℝ) * dist u v := by
    intro u v hu hv
    rw [Metric.spherePolarize_of_inner_nonneg f hu, Metric.spherePolarize_of_inner_nonpos f hv]
    have hd1 : dist (σ u) v ≤ dist u v := Metric.dist_sphereRefl_le_of_inner_signs hu hv
    have hd2 : dist u (σ v) ≤ dist u v := by
      have h := hd1; rw [← hσ_iso (σ u) v, Metric.sphereRefl_involutive] at h; exact h
    have hb1 : |f u - f v| ≤ (L : ℝ) * dist u v := hf_le u v
    have hb2 : |f (σ u) - f (σ v)| ≤ (L : ℝ) * dist u v := by
      rw [← hσ_iso u v]; exact hf_le (σ u) (σ v)
    have hb3 : |f (σ u) - f v| ≤ (L : ℝ) * dist u v :=
      (hf_le (σ u) v).trans (mul_le_mul_of_nonneg_left hd1 L.coe_nonneg)
    have hb4 : |f u - f (σ v)| ≤ (L : ℝ) * dist u v :=
      (hf_le u (σ v)).trans (mul_le_mul_of_nonneg_left hd2 L.coe_nonneg)
    rcases le_total (f u) (f (σ u)) with hfu | hfu <;>
      rcases le_total (f v) (f (σ v)) with hfv | hfv
    · rw [max_eq_right hfu, min_eq_left hfv]; exact hb3
    · rw [max_eq_right hfu, min_eq_right hfv]; exact hb2
    · rw [max_eq_left hfu, min_eq_left hfv]; exact hb1
    · rw [max_eq_left hfu, min_eq_right hfv]; exact hb4
  rcases le_total 0 ⟪a, (x : E)⟫_ℝ with hx | hx <;>
    rcases le_total 0 ⟪a, (y : E)⟫_ℝ with hy | hy
  · rw [Metric.spherePolarize_of_inner_nonneg f hx, Metric.spherePolarize_of_inner_nonneg f hy]
    refine (abs_max_sub_max_le_max (f x) (f (σ x)) (f y) (f (σ y))).trans (max_le (hf_le x y) ?_)
    rw [← hσ_iso x y]; exact hf_le (σ x) (σ y)
  · exact cross x y hx hy
  · rw [abs_sub_comm, dist_comm]; exact cross y x hy hx
  · rw [Metric.spherePolarize_of_inner_nonpos f hx, Metric.spherePolarize_of_inner_nonpos f hy]
    refine (abs_min_sub_min_le_max (f x) (f (σ x)) (f y) (f (σ y))).trans (max_le (hf_le x y) ?_)
    rw [← hσ_iso x y]; exact hf_le (σ x) (σ y)

namespace Metric

section MeasurePolarize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurePreserving_sphereRefl (a : E) :
    MeasurePreserving (sphereRefl a) (TauCeti.Probability.uniformSphereMeasure E)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  refine ⟨(sphereRefl a).continuous.measurable, ?_⟩
  have hfun : (sphereRefl a : sphere (0 : E) 1 → sphere (0 : E) 1) =
      Subtype.map (EuclideanGeometry.orthReflection a) (fun x hx ↦ by simpa using hx) :=
    funext fun x ↦ Subtype.ext (coe_sphereRefl a x)
  rw [hfun]
  exact (EuclideanGeometry.orthReflection a).map_uniformSphereMeasure

private lemma uniformSphereMeasure_equator_eq_zero {a : E} (ha : a ≠ 0) :
    TauCeti.Probability.uniformSphereMeasure E
      {x : sphere (0 : E) 1 | ⟪a, (x : E)⟫_ℝ = 0} = 0 := by
  rcases Nat.lt_or_ge (Module.finrank ℝ E) 2 with hd | hd
  · rcases eq_or_ne (Module.finrank ℝ E) 0 with hd0 | hd1
    · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
      exact absurd (Subsingleton.elim a 0) ha
    · have hfin1 : Module.finrank ℝ E = 1 := by omega
      have htop : (ℝ ∙ a) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton ha, hfin1])
      have hempty : {x : sphere (0 : E) 1 | ⟪a, (x : E)⟫_ℝ = 0} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        have hmem : (x : E) ∈ ℝ ∙ a := htop ▸ Submodule.mem_top
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at hx
        have hc0 : c = 0 := hx.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
        have hx0 : (x : E) = 0 := by rw [← hc, hc0, zero_smul]
        have hnorm := norm_eq_of_mem_sphere x
        rw [hx0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      rw [hempty, measure_empty]
  · exact TauCeti.Probability.uniformSphereMeasure_inner_eq_zero hd ha

private lemma uniformSphereMeasure_pred_spherePolarize (a : E) {f : sphere (0 : E) 1 → ℝ}
    (hf : Measurable f) {Q : ℝ → Prop} (hQ : MeasurableSet {r : ℝ | Q r})
    (hmax : ∀ p q, Q (max p q) ↔ Q p ∨ Q q) (hmin : ∀ p q, Q (min p q) ↔ Q p ∧ Q q) :
    TauCeti.Probability.uniformSphereMeasure E {x | Q (spherePolarize a f x)} =
      TauCeti.Probability.uniformSphereMeasure E {x | Q (f x)} := by
  by_cases ha : a = 0
  · subst ha; simp
  · let μ := TauCeti.Probability.uniformSphereMeasure E
    let σ := sphereRefl a
    let P : Set (sphere (0 : E) 1) := {x | 0 < ⟪a, (x : E)⟫_ℝ}
    let N : Set (sphere (0 : E) 1) := {x | ⟪a, (x : E)⟫_ℝ < 0}
    let Z : Set (sphere (0 : E) 1) := {x | ⟪a, (x : E)⟫_ℝ = 0}
    have hP_meas : MeasurableSet P :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
    have hN_meas : MeasurableSet N :=
      (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
    have hZ_meas : MeasurableSet Z :=
      (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
    have hZ0 : μ Z = 0 := uniformSphereMeasure_equator_eq_zero ha
    have split_meas : ∀ S : Set (sphere (0 : E) 1), MeasurableSet S →
        μ S = μ (S ∩ P) + μ (S ∩ N) := by
      intro S hS
      have hunion : S = (S ∩ P ∪ S ∩ N) ∪ S ∩ Z := by
        ext x; simp only [mem_union, mem_inter_iff, P, N, Z, mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · rcases lt_trichotomy 0 ⟪a, (x : E)⟫_ℝ with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h.symm⟩
          · exact Or.inl (Or.inr ⟨hx, h⟩)
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (S ∩ P) (S ∩ N) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        not_lt_of_gt (show 0 < ⟪a, (_ : E)⟫_ℝ from hx1.2) (show ⟪a, (_ : E)⟫_ℝ < 0 from hx2.2)
      have hd2 : Disjoint (S ∩ P ∪ S ∩ N) (S ∩ Z) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        rcases hx1 with ⟨_, h⟩ | ⟨_, h⟩
        · exact (show 0 < ⟪a, (_ : E)⟫_ℝ from h).ne' hx2.2
        · exact (show ⟪a, (_ : E)⟫_ℝ < 0 from h).ne hx2.2
      have hSZ0 : μ (S ∩ Z) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans_eq hZ0)
      calc μ S = μ ((S ∩ P ∪ S ∩ N) ∪ S ∩ Z) := congrArg μ hunion
        _ = μ (S ∩ P ∪ S ∩ N) + μ (S ∩ Z) := measure_union hd2 (hS.inter hZ_meas)
        _ = μ (S ∩ P) + μ (S ∩ N) := by
            rw [hSZ0, add_zero, measure_union hd1 (hS.inter hN_meas)]
    let U : Set (sphere (0 : E) 1) := {x | Q (f x)} ∩ P
    let V : Set (sphere (0 : E) 1) := {x | Q (f (σ x))} ∩ P
    have hV_meas : MeasurableSet V := (hQ.preimage (hf.comp σ.continuous.measurable)).inter hP_meas
    have hS1_meas : MeasurableSet {x | Q (spherePolarize a f x)} :=
      hQ.preimage (hf.spherePolarize a)
    have hS2_meas : MeasurableSet {x | Q (f x)} := hQ.preimage hf
    have h1P : {x | Q (spherePolarize a f x)} ∩ P = U ∪ V := by
      ext x; simp only [mem_inter_iff, mem_union, U, V, P, mem_ofPred_eq]
      refine ⟨fun ⟨hq, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [spherePolarize_of_inner_nonneg f hx.le, hmax] at hq
        exact hq.imp (fun h1 ↦ ⟨h1, hx⟩) (fun h2 ↦ ⟨h2, hx⟩)
      · rcases h with ⟨h1, hx⟩ | ⟨h2, hx⟩
        · exact ⟨by rw [spherePolarize_of_inner_nonneg f hx.le, hmax]; exact Or.inl h1, hx⟩
        · exact ⟨by rw [spherePolarize_of_inner_nonneg f hx.le, hmax]; exact Or.inr h2, hx⟩
    have h1N_pre : σ ⁻¹' ({x | Q (spherePolarize a f x)} ∩ N) = U ∩ V := by
      ext x; simp only [mem_preimage, mem_inter_iff, U, V, P, N, mem_ofPred_eq]
      refine ⟨fun ⟨hq, hneg⟩ ↦ ?_, fun ⟨⟨hq1, hx⟩, ⟨hq2, _⟩⟩ ↦ ?_⟩
      · have hx : 0 < ⟪a, (x : E)⟫_ℝ := by
          have h := inner_sphereRefl_self_right a x
          change 0 < ⟪a, (x : E)⟫_ℝ
          linarith [show ⟪a, (σ x : E)⟫_ℝ < 0 from hneg]
        rw [spherePolarize_of_inner_neg f hneg, sphereRefl_involutive, hmin] at hq
        exact ⟨⟨hq.2, hx⟩, ⟨hq.1, hx⟩⟩
      · have hneg : ⟪a, (σ x : E)⟫_ℝ < 0 := by rw [inner_sphereRefl_self_right a x]; linarith
        refine ⟨?_, hneg⟩
        rw [spherePolarize_of_inner_neg f hneg, sphereRefl_involutive, hmin]
        exact ⟨hq2, hq1⟩
    have h2N_pre : σ ⁻¹' ({x | Q (f x)} ∩ N) = V := by
      ext x; simp only [mem_preimage, mem_inter_iff, V, P, N, mem_ofPred_eq]
      refine ⟨fun ⟨hq, hneg⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hx⟩ ↦ ⟨hq, ?_⟩⟩
      · linarith [inner_sphereRefl_self_right a x]
      · linarith [inner_sphereRefl_self_right a x]
    have hmp := measurePreserving_sphereRefl a
    rw [split_meas _ hS1_meas, split_meas _ hS2_meas, h1P,
      ← hmp.measure_preimage (hS1_meas.inter hN_meas).nullMeasurableSet, h1N_pre,
      ← hmp.measure_preimage (hS2_meas.inter hN_meas).nullMeasurableSet, h2N_pre]
    exact measure_union_add_inter U hV_meas

/-- Spherical two-point polarization preserves strict superlevel measures under
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem uniformSphereMeasure_lt_spherePolarize (a : E) {f : sphere (0 : E) 1 → ℝ}
    (hf : Measurable f) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E {x | t < spherePolarize a f x} =
      TauCeti.Probability.uniformSphereMeasure E {x | t < f x} :=
  uniformSphereMeasure_pred_spherePolarize a hf measurableSet_Ioi
    (fun _ _ ↦ lt_max_iff) (fun _ _ ↦ lt_min_iff)

/-- Spherical two-point polarization preserves closed superlevel measures under
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem uniformSphereMeasure_le_spherePolarize (a : E) {f : sphere (0 : E) 1 → ℝ}
    (hf : Measurable f) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E {x | t ≤ spherePolarize a f x} =
      TauCeti.Probability.uniformSphereMeasure E {x | t ≤ f x} :=
  uniformSphereMeasure_pred_spherePolarize a hf measurableSet_Ici
    (fun _ _ ↦ le_max_iff) (fun _ _ ↦ le_min_iff)

private lemma integrable_comp_sphereRefl (a : E) {Φ : sphere (0 : E) 1 → ℝ}
    (hΦ : Integrable Φ (TauCeti.Probability.uniformSphereMeasure E)) :
    Integrable (fun x ↦ Φ (sphereRefl a x)) (TauCeti.Probability.uniformSphereMeasure E) :=
  (measurePreserving_sphereRefl a).integrable_comp_of_integrable hΦ

private lemma integral_eq_setIntegral_pos_add_sphereRefl {a : E} (ha : a ≠ 0)
    {Φ : sphere (0 : E) 1 → ℝ} (hΦ : Integrable Φ (TauCeti.Probability.uniformSphereMeasure E)) :
    ∫ x, Φ x ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ x in {x : sphere (0 : E) 1 | 0 < ⟪a, (x : E)⟫_ℝ},
        (Φ x + Φ (sphereRefl a x)) ∂TauCeti.Probability.uniformSphereMeasure E := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let σ := sphereRefl a
  let P : Set (sphere (0 : E) 1) := {x | 0 < ⟪a, (x : E)⟫_ℝ}
  let N : Set (sphere (0 : E) 1) := {x | ⟪a, (x : E)⟫_ℝ < 0}
  let Z : Set (sphere (0 : E) 1) := {x | ⟪a, (x : E)⟫_ℝ = 0}
  have hN_meas : MeasurableSet N :=
    (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hunion : (P ∪ N) ∪ Z = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, P, N, Z, mem_ofPred_eq]
    rcases lt_trichotomy 0 ⟪a, (x : E)⟫_ℝ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hd_PN : Disjoint P N := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    not_lt_of_gt (show 0 < ⟪a, (_ : E)⟫_ℝ from hx1) (show ⟪a, (_ : E)⟫_ℝ < 0 from hx2)
  have hd_PNZ : Disjoint (P ∪ N) Z := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rcases hx1 with h | h
    · exact (show 0 < ⟪a, (_ : E)⟫_ℝ from h).ne' hx2
    · exact (show ⟪a, (_ : E)⟫_ℝ < 0 from h).ne hx2
  have hmp := measurePreserving_sphereRefl a
  have hpre : σ ⁻¹' N = P := by
    ext x; simp only [mem_preimage, P, N, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith [inner_sphereRefl_self_right a x],
      fun h ↦ by linarith [inner_sphereRefl_self_right a x]⟩
  have hN_int : ∫ y in N, Φ y ∂μ = ∫ x in P, Φ (σ x) ∂μ := by
    rw [← hpre]; exact (hmp.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding Φ N).symm
  calc ∫ x, Φ x ∂μ = ∫ x in (P ∪ N) ∪ Z, Φ x ∂μ := by rw [hunion, setIntegral_univ]
    _ = ∫ x in P ∪ N, Φ x ∂μ + ∫ x in Z, Φ x ∂μ :=
        setIntegral_union hd_PNZ hZ_meas hΦ.integrableOn hΦ.integrableOn
    _ = ∫ x in P, Φ x ∂μ + ∫ x in N, Φ x ∂μ := by
        rw [setIntegral_measure_zero Φ (uniformSphereMeasure_equator_eq_zero ha), add_zero,
          setIntegral_union hd_PN hN_meas hΦ.integrableOn hΦ.integrableOn]
    _ = ∫ x in P, (Φ x + Φ (σ x)) ∂μ := by
        rw [hN_int]
        exact (integral_add hΦ.integrableOn (integrable_comp_sphereRefl a hΦ).integrableOn).symm

private lemma riesz_four_point_le {f₁ f₂ g₁ g₂ k₁ k₂ : ℝ} (hk : k₂ ≤ k₁) :
    f₁ * k₁ * g₁ + f₂ * k₁ * g₂ + f₁ * k₂ * g₂ + f₂ * k₂ * g₁ ≤
      max f₁ f₂ * k₁ * max g₁ g₂ + min f₁ f₂ * k₁ * min g₁ g₂ +
        max f₁ f₂ * k₂ * min g₁ g₂ + min f₁ f₂ * k₂ * max g₁ g₂ := by
  rcases le_total f₁ f₂ with hf | hf <;> rcases le_total g₁ g₂ with hg | hg
  · simp only [max_eq_right hf, min_eq_left hf, max_eq_right hg, min_eq_left hg]; linarith
  · simp only [max_eq_right hf, min_eq_left hf, max_eq_left hg, min_eq_right hg]
    have hnn : 0 ≤ (f₂ - f₁) * (g₁ - g₂) * (k₁ - k₂) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)) (sub_nonneg.mpr hk)
    linarith
  · simp only [max_eq_left hf, min_eq_right hf, max_eq_right hg, min_eq_left hg]
    have hnn : 0 ≤ (f₁ - f₂) * (g₂ - g₁) * (k₁ - k₂) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)) (sub_nonneg.mpr hk)
    linarith
  · simp only [max_eq_left hf, min_eq_right hf, max_eq_left hg, min_eq_right hg]; linarith

end MeasurePolarize

section RieszHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product of any two points on the unit sphere `sphere (0 : E) 1` lies in
`[-1, 1]`. -/
theorem inner_sphere_mem_Icc (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫_ℝ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)

/-- For any monotone function `K : ℝ → ℝ` and unit vectors `x, y ∈ sphere (0 : E) 1`,
`|K ⟪x, y⟫_ℝ|` is bounded by `max |K (-1)| |K 1|`. -/
theorem abs_monotone_kernel_inner_le {K : ℝ → ℝ} (hK : Monotone K) (x y : sphere (0 : E) 1) :
    |K ⟪(x : E), (y : E)⟫_ℝ| ≤ max |K (-1)| |K 1| := by
  have hmem := inner_sphere_mem_Icc x y
  rw [abs_le]
  refine ⟨?_, (hK hmem.2).trans ((le_abs_self (K 1)).trans (le_max_right _ _))⟩
  have h1 : -|K (-1)| ≤ K (-1) := neg_abs_le (K (-1))
  have h2 : |K (-1)| ≤ max |K (-1)| |K 1| := le_max_left _ _
  linarith [hK hmem.1]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a bounded Borel-measurable function `v : sphere (0 : E) 1 → ℝ`, monotone kernel
`K : ℝ → ℝ`, scalar `u_val`, and `x ∈ sphere (0 : E) 1`, `y ↦ u_val * K ⟪x, y⟫_ℝ * v y` is
integrable with respect to `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_inner_riesz {v : sphere (0 : E) 1 → ℝ} (hv : Measurable v)
    {Cv : ℝ} (hv_bdd : ∀ y, |v y| ≤ Cv) {K : ℝ → ℝ} (hK : Monotone K)
    (u_val : ℝ) (x : sphere (0 : E) 1) :
    Integrable (fun y : sphere (0 : E) 1 ↦ u_val * K ⟪(x : E), (y : E)⟫_ℝ * v y)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  have hkin : Measurable (fun y : sphere (0 : E) 1 ↦ K ⟪(x : E), (y : E)⟫_ℝ) :=
    hK.measurable.comp (continuous_const.inner continuous_subtype_val).measurable
  have hmeas : Measurable (fun y : sphere (0 : E) 1 ↦ u_val * K ⟪(x : E), (y : E)⟫_ℝ * v y) :=
    (measurable_const.mul hkin).mul hv
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (|u_val| * max |K (-1)| |K 1| * max Cv 0) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_monotone_kernel_inner_le hK x y) (abs_nonneg _))
    ((hv_bdd y).trans (le_max_left Cv 0)) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (le_max_of_le_left (abs_nonneg _)))

/-- For bounded Borel-measurable functions `u, v : sphere (0 : E) 1 → ℝ` and a monotone kernel
`K : ℝ → ℝ`, the inner integral `x ↦ ∫ y, u x * K ⟪x, y⟫_ℝ * v y ∂μ` is integrable with respect
to `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_outer_riesz {u v : sphere (0 : E) 1 → ℝ} (hu : Measurable u)
    (hv : Measurable v) {Cu Cv : ℝ} (hu_bdd : ∀ x, |u x| ≤ Cu) (hv_bdd : ∀ y, |v y| ≤ Cv)
    {K : ℝ → ℝ} (hK : Monotone K) :
    Integrable (fun x : sphere (0 : E) 1 ↦ ∫ y, u x * K ⟪(x : E), (y : E)⟫_ℝ * v y
        ∂TauCeti.Probability.uniformSphereMeasure E)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hjoint : Measurable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      u p.1 * K ⟪(p.1 : E), (p.2 : E)⟫_ℝ * v p.2) :=
    ((hu.comp measurable_fst).mul
      (hK.measurable.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)).measurable)).mul (hv.comp measurable_snd)
  have haesm : AEStronglyMeasurable
      (fun x : sphere (0 : E) 1 ↦ ∫ y, u x * K ⟪(x : E), (y : E)⟫_ℝ * v y ∂μ) μ :=
    hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  set M : ℝ := max Cu 0 * max |K (-1)| |K 1| * max Cv 0
  refine Integrable.of_bound haesm (M * μ.real univ) (Eventually.of_forall fun x ↦ ?_)
  calc ‖∫ y, u x * K ⟪(x : E), (y : E)⟫_ℝ * v y ∂μ‖
      ≤ ∫ y, ‖u x * K ⟪(x : E), (y : E)⟫_ℝ * v y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : sphere (0 : E) 1, M ∂μ := by
        refine integral_mono (integrable_inner_riesz hv hv_bdd hK (u x) x).norm
          (integrable_const M) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul ((hu_bdd x).trans (le_max_left Cu 0))
            (abs_monotone_kernel_inner_le hK x y) (abs_nonneg _) (le_max_right Cu 0))
          ((hv_bdd y).trans (le_max_left Cv 0)) (abs_nonneg _)
          (mul_nonneg (le_max_right Cu 0) (le_max_of_le_left (abs_nonneg _)))
    _ = M * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

end RieszHelpers

section PolarizeRieszAndAlign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spherical polarization increases monotone-kernel Riesz double integrals**: for bounded
Borel-measurable functions `f, g : sphere (0 : E) 1 → ℝ` and any monotone kernel `K : ℝ → ℝ`,
replacing `f` and `g` by `spherePolarize a f` and `spherePolarize a g` never decreases
`∫ x, ∫ y, f x * K ⟪x, y⟫_ℝ * g y ∂μ ∂μ`. -/
theorem integral_mul_kernel_le_spherePolarize (a : E) {f g : sphere (0 : E) 1 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_bdd : ∃ C, ∀ y, |g y| ≤ C) {K : ℝ → ℝ} (hK : Monotone K) :
    (∫ x, (∫ y, f x * K ⟪(x : E), (y : E)⟫_ℝ * g y
        ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂TauCeti.Probability.uniformSphereMeasure E) ≤
    ∫ x, (∫ y, spherePolarize a f x * K ⟪(x : E), (y : E)⟫_ℝ * spherePolarize a g y
        ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂TauCeti.Probability.uniformSphereMeasure E := by
  by_cases ha : a = 0
  · subst ha; simp
  · obtain ⟨Cf, hCf⟩ := hf_bdd
    obtain ⟨Cg, hCg⟩ := hg_bdd
    have hCf_pol : ∀ x, |spherePolarize a f x| ≤ Cf := fun x ↦
      abs_le.mpr ⟨le_spherePolarize (fun z ↦ (abs_le.mp (hCf z)).1) x,
        spherePolarize_le (fun z ↦ (abs_le.mp (hCf z)).2) x⟩
    have hCg_pol : ∀ y, |spherePolarize a g y| ≤ Cg := fun y ↦
      abs_le.mpr ⟨le_spherePolarize (fun z ↦ (abs_le.mp (hCg z)).1) y,
        spherePolarize_le (fun z ↦ (abs_le.mp (hCg z)).2) y⟩
    let σ := sphereRefl a
    let P : Set (sphere (0 : E) 1) := {x | 0 < ⟪a, (x : E)⟫_ℝ}
    have hP_meas : MeasurableSet P :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
    have houter1 := integrable_outer_riesz hf hg hCf hCg hK
    have houter2 := integrable_outer_riesz (hf.spherePolarize a) (hg.spherePolarize a)
      hCf_pol hCg_pol hK
    rw [integral_eq_setIntegral_pos_add_sphereRefl ha houter1,
      integral_eq_setIntegral_pos_add_sphereRefl ha houter2]
    refine setIntegral_mono_on
      (houter1.integrableOn.add (integrable_comp_sphereRefl a houter1).integrableOn)
      (houter2.integrableOn.add (integrable_comp_sphereRefl a houter2).integrableOn)
      hP_meas fun x hx ↦ ?_
    have hi1x := integrable_inner_riesz hg hCg hK (f x) x
    have hi1sx := integrable_inner_riesz hg hCg hK (f (σ x)) (σ x)
    have hi2x := integrable_inner_riesz (hg.spherePolarize a) hCg_pol hK (spherePolarize a f x) x
    have hi2sx := integrable_inner_riesz (hg.spherePolarize a) hCg_pol hK
      (spherePolarize a f (σ x)) (σ x)
    have hi1x_sum : IntegrableOn (fun y : sphere (0 : E) 1 ↦ f x * K ⟪(x : E), (y : E)⟫_ℝ * g y +
        f x * K ⟪(x : E), (σ y : E)⟫_ℝ * g (σ y)) P (TauCeti.Probability.uniformSphereMeasure E) :=
      hi1x.integrableOn.add (integrable_comp_sphereRefl a hi1x).integrableOn
    have hi1sx_sum : IntegrableOn (fun y : sphere (0 : E) 1 ↦
        f (σ x) * K ⟪(σ x : E), (y : E)⟫_ℝ * g y +
        f (σ x) * K ⟪(σ x : E), (σ y : E)⟫_ℝ * g (σ y)) P
        (TauCeti.Probability.uniformSphereMeasure E) :=
      hi1sx.integrableOn.add (integrable_comp_sphereRefl a hi1sx).integrableOn
    have hi2x_sum : IntegrableOn (fun y : sphere (0 : E) 1 ↦
        spherePolarize a f x * K ⟪(x : E), (y : E)⟫_ℝ * spherePolarize a g y +
        spherePolarize a f x * K ⟪(x : E), (σ y : E)⟫_ℝ * spherePolarize a g (σ y)) P
        (TauCeti.Probability.uniformSphereMeasure E) :=
      hi2x.integrableOn.add (integrable_comp_sphereRefl a hi2x).integrableOn
    have hi2sx_sum : IntegrableOn (fun y : sphere (0 : E) 1 ↦
        spherePolarize a f (σ x) * K ⟪(σ x : E), (y : E)⟫_ℝ * spherePolarize a g y +
        spherePolarize a f (σ x) * K ⟪(σ x : E), (σ y : E)⟫_ℝ * spherePolarize a g (σ y)) P
        (TauCeti.Probability.uniformSphereMeasure E) :=
      hi2sx.integrableOn.add (integrable_comp_sphereRefl a hi2sx).integrableOn
    rw [integral_eq_setIntegral_pos_add_sphereRefl ha hi1x,
      integral_eq_setIntegral_pos_add_sphereRefl ha hi1sx,
      integral_eq_setIntegral_pos_add_sphereRefl ha hi2x,
      integral_eq_setIntegral_pos_add_sphereRefl ha hi2sx,
      ← integral_add hi1x_sum hi1sx_sum, ← integral_add hi2x_sum hi2sx_sum]
    refine setIntegral_mono_on (hi1x_sum.add hi1sx_sum) (hi2x_sum.add hi2sx_sum)
      hP_meas fun y hy ↦ ?_
    have hx_pos : 0 < ⟪a, (x : E)⟫_ℝ := hx
    have hy_pos : 0 < ⟪a, (y : E)⟫_ℝ := hy
    have hsx_neg : ⟪a, (σ x : E)⟫_ℝ < 0 := by rw [inner_sphereRefl_self_right]; linarith
    have hsy_neg : ⟪a, (σ y : E)⟫_ℝ < 0 := by rw [inner_sphereRefl_self_right]; linarith
    have h_inner_ss : ⟪(σ x : E), (σ y : E)⟫_ℝ = ⟪(x : E), (y : E)⟫_ℝ := by
      rw [coe_sphereRefl, coe_sphereRefl]
      exact (EuclideanGeometry.orthReflection a).inner_map_map (x : E) (y : E)
    have h_inner_symm : ⟪(σ x : E), (y : E)⟫_ℝ = ⟪(x : E), (σ y : E)⟫_ℝ := by
      rw [coe_sphereRefl, coe_sphereRefl]
      exact EuclideanGeometry.inner_orthReflection_left a (x : E) (y : E)
    have h_inner_le : ⟪(x : E), (σ y : E)⟫_ℝ ≤ ⟪(x : E), (y : E)⟫_ℝ := by
      rw [coe_sphereRefl, EuclideanGeometry.orthReflection_apply, inner_sub_right,
        real_inner_smul_right, real_inner_comm a (x : E)]
      have hpos : 0 ≤ (2 * ⟪a, (y : E)⟫_ℝ / ‖a‖ ^ 2) * ⟪a, (x : E)⟫_ℝ :=
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hy_pos.le) (sq_nonneg _)) hx_pos.le
      linarith
    rw [spherePolarize_of_inner_nonneg f hx_pos.le, spherePolarize_of_inner_neg f hsx_neg,
      spherePolarize_of_inner_nonneg g hy_pos.le, spherePolarize_of_inner_neg g hsy_neg,
      sphereRefl_involutive, sphereRefl_involutive, h_inner_ss, h_inner_symm,
      min_comm (f (σ x)) (f x), min_comm (g (σ y)) (g y)]
    have h4 := riesz_four_point_le (f₁ := f x) (f₂ := f (σ x)) (g₁ := g y) (g₂ := g (σ y))
      (hK h_inner_le)
    linarith

private lemma alignment_diff_eq_integral {e : sphere (0 : E) 1} {a : E}
    (hea : 0 < ⟪(e : E), a⟫_ℝ) {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    (∫ x, spherePolarize a u x * ⟪(e : E), (x : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E) -
      (∫ x, u x * ⟪(e : E), (x : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ x, max 0 (u (sphereRefl a x) - u x) *
          (2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (x : E)⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at hea
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let σ := sphereRefl a
  let P : Set (sphere (0 : E) 1) := {x | 0 < ⟪a, (x : E)⟫_ℝ}
  have hP_meas : MeasurableSet P :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  let Φ₁ : sphere (0 : E) 1 → ℝ := fun x ↦ u x * ⟪(e : E), (x : E)⟫_ℝ
  let Φ₂ : sphere (0 : E) 1 → ℝ := fun x ↦ spherePolarize a u x * ⟪(e : E), (x : E)⟫_ℝ
  let Ψ : sphere (0 : E) 1 → ℝ := fun x ↦
    max 0 (u (σ x) - u x) * (2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (x : E)⟫_ℝ)
  have hΦ₁ : Integrable Φ₁ μ :=
    (hu.mul (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΦ₂ : Integrable Φ₂ μ :=
    ((hu.spherePolarize a).mul
      (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.max ((hu.comp σ.continuous).sub hu)).mul
      (continuous_const.mul (continuous_const.max (continuous_const.inner continuous_subtype_val)))
  have hΨ : Integrable Ψ μ :=
    hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΦ₂_sum : IntegrableOn (fun x ↦ Φ₂ x + Φ₂ (σ x)) P μ :=
    hΦ₂.integrableOn.add (integrable_comp_sphereRefl a hΦ₂).integrableOn
  have hΦ₁_sum : IntegrableOn (fun x ↦ Φ₁ x + Φ₁ (σ x)) P μ :=
    hΦ₁.integrableOn.add (integrable_comp_sphereRefl a hΦ₁).integrableOn
  rw [integral_eq_setIntegral_pos_add_sphereRefl ha hΦ₂,
    integral_eq_setIntegral_pos_add_sphereRefl ha hΦ₁,
    integral_eq_setIntegral_pos_add_sphereRefl ha hΨ, ← integral_sub hΦ₂_sum hΦ₁_sum]
  refine setIntegral_congr_fun hP_meas fun x hx ↦ ?_
  have hx_pos : 0 < ⟪a, (x : E)⟫_ℝ := hx
  have hsx_neg : ⟪a, (sphereRefl a x : E)⟫_ℝ < 0 := by rw [inner_sphereRefl_self_right]; linarith
  change (Φ₂ x + Φ₂ (sphereRefl a x)) - (Φ₁ x + Φ₁ (sphereRefl a x)) = Ψ x + Ψ (sphereRefl a x)
  simp only [Φ₁, Φ₂, Ψ, σ, spherePolarize_of_inner_nonneg u hx_pos.le,
    spherePolarize_of_inner_neg u hsx_neg]
  change max (u x) (u (sphereRefl a x)) * ⟪(e : E), (x : E)⟫_ℝ +
      min (u (sphereRefl a x)) (u (sphereRefl a (sphereRefl a x))) *
        ⟪(e : E), (sphereRefl a x : E)⟫_ℝ -
      (u x * ⟪(e : E), (x : E)⟫_ℝ + u (sphereRefl a x) * ⟪(e : E), (sphereRefl a x : E)⟫_ℝ) =
    max 0 (u (sphereRefl a x) - u x) * (2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (x : E)⟫_ℝ) +
      max 0 (u (sphereRefl a (sphereRefl a x)) - u (sphereRefl a x)) *
        (2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (sphereRefl a x : E)⟫_ℝ)
  rw [sphereRefl_involutive, max_eq_right hx_pos.le, max_eq_left hsx_neg.le, mul_zero, mul_zero,
    add_zero, min_comm (u (sphereRefl a x)) (u x)]
  have hinner_diff : ⟪(e : E), (x : E)⟫_ℝ - ⟪(e : E), (sphereRefl a x : E)⟫_ℝ =
      2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * ⟪a, (x : E)⟫_ℝ := by
    rw [coe_sphereRefl, EuclideanGeometry.orthReflection_apply, inner_sub_right,
      real_inner_smul_right]
    ring
  rcases le_total (u x) (u (sphereRefl a x)) with hux | hux
  · rw [max_eq_right hux, min_eq_left hux, max_eq_right (sub_nonneg.mpr hux)]
    linear_combination (u (sphereRefl a x) - u x) * hinner_diff
  · rw [max_eq_left hux, min_eq_right hux, max_eq_left (sub_nonpos.mpr hux)]
    ring

/-- **Alignment functional monotonicity**: when `0 < ⟪e, a⟫_ℝ`, spherical polarization in direction
`a` never decreases the linear alignment integral `∫ x, u x * ⟪e, x⟫_ℝ ∂μ`. -/
theorem integral_spherePolarize_mul_inner_ge {e : sphere (0 : E) 1} {a : E}
    (hea : 0 < ⟪(e : E), a⟫_ℝ) {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    (∫ x, u x * ⟪(e : E), (x : E)⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ x, spherePolarize a u x * ⟪(e : E), (x : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [← sub_nonneg, alignment_diff_eq_integral hea hu]
  refine integral_nonneg fun x ↦ mul_nonneg (le_max_left _ _) ?_
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hea.le) (sq_nonneg _)) (le_max_left _ _)

/-- **Alignment functional rigidity**: when `0 < ⟪e, a⟫_ℝ` and `u` is continuous on `sphere 0 1`,
equality `∫ u^a(x) ⟪e, x⟫ = ∫ u(x) ⟪e, x⟫` holds if and only if `u (ρ_a x) ≤ u x` for every
`x ∈ sphere 0 1` with `0 < ⟪a, x⟫_ℝ`. -/
theorem integral_spherePolarize_mul_inner_eq_iff {e : sphere (0 : E) 1} {a : E}
    (hea : 0 < ⟪(e : E), a⟫_ℝ) {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    (∫ x, spherePolarize a u x * ⟪(e : E), (x : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      (∫ x, u x * ⟪(e : E), (x : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E) ↔
      ∀ x : sphere (0 : E) 1, 0 < ⟪a, (x : E)⟫_ℝ →
        u ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x) ≤ u x := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at hea
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let σ := sphereRefl a
  let Ψ : sphere (0 : E) 1 → ℝ := fun x ↦
    max 0 (u (σ x) - u x) * (2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (x : E)⟫_ℝ)
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.max ((hu.comp σ.continuous).sub hu)).mul
      (continuous_const.mul (continuous_const.max (continuous_const.inner continuous_subtype_val)))
  have hΨ_int : Integrable Ψ μ :=
    hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΨ_nn : ∀ x, 0 ≤ Ψ x := fun x ↦
    mul_nonneg (le_max_left _ _)
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hea.le) ha2.le) (le_max_left _ _))
  rw [← sub_eq_zero, alignment_diff_eq_integral hea hu,
    integral_eq_zero_iff_of_nonneg hΨ_nn hΨ_int, Filter.EventuallyEq, ae_iff]
  have hopen : IsOpen {x : sphere (0 : E) 1 | ¬Ψ x = 0} := isOpen_ne_fun hΨ_cont continuous_const
  have hnull_iff : μ {x : sphere (0 : E) 1 | ¬Ψ x = 0} = 0 ↔ ∀ x, Ψ x = 0 := by
    refine ⟨fun h0 x ↦ ?_, fun h ↦ by
      have hempty : {x : sphere (0 : E) 1 | ¬Ψ x = 0} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz (h z)
      rw [hempty, measure_empty]⟩
    by_contra hne
    have hsub := Measure.subset_compl_support_of_isOpen hopen h0 hne
    rw [TauCeti.Probability.support_uniformSphereMeasure] at hsub
    exact hsub (mem_univ x)
  change μ {x : sphere (0 : E) 1 | ¬Ψ x = 0} = 0 ↔ _
  rw [hnull_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have hcoef : 0 < 2 * ⟪(e : E), a⟫_ℝ / ‖a‖ ^ 2 * max 0 ⟪a, (x : E)⟫_ℝ := by
      rw [max_eq_right hx.le]; exact mul_pos (div_pos (mul_pos (by norm_num) hea) ha2) hx
    have h0 := (mul_eq_zero.mp (h x)).resolve_right hcoef.ne'
    have hle : u (σ x) - u x ≤ 0 := by
      have hm : u (σ x) - u x ≤ max 0 (u (σ x) - u x) := le_max_right _ _
      linarith
    linarith
  · by_cases hx : 0 < ⟪a, (x : E)⟫_ℝ
    · have hle : u (σ x) ≤ u x := h x hx
      simp only [Ψ, max_eq_left (sub_nonpos.mpr hle), zero_mul]
    · simp only [Ψ, max_eq_left (not_lt.mp hx), mul_zero]

/-! ### 2. Continuity of Cap Measure and Existence of Equimeasurable Closed Spherical Caps -/

private lemma uniformSphereMeasure_inner_eq_const_zero (hd : 2 ≤ Module.finrank ℝ E)
    (e : sphere (0 : E) 1) (t₀ : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E
      {x : sphere (0 : E) 1 | ⟪(x : E), (e : E)⟫_ℝ = t₀} = 0 := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪(e : E), (u : E)⟫_ℝ) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪(x : E), (e : E)⟫_ℝ = t₀} =
      (fun u : sphere (0 : E) 1 ↦ ⟪(e : E), (u : E)⟫_ℝ) ⁻¹' {t₀} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, real_inner_comm (x : E) (e : E)]
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t₀),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd (e : E), norm_eq_of_mem_sphere e]
  have hfun : (fun y : ℝ ↦ (1 : ℝ) * (-1 + 2 * y)) = fun y ↦ -1 + 2 * y := by ext y; ring
  rw [hfun, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton t₀), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

/-- In dimension `d ≥ 2`, the uniform sphere measure `t ↦ μ.real (closedSphericalCap (e : E) t)` of
a closed spherical cap around a unit vector `e` is continuous on `ℝ`. -/
theorem continuous_uniformSphereMeasure_real_closedSphericalCap (hd : 2 ≤ Module.finrank ℝ E)
    (e : sphere (0 : E) 1) :
    Continuous (fun t : ℝ ↦
      (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (e : E) t)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  rw [continuous_iff_seqContinuous]
  intro u t₀ hu
  have hfn : ∀ t : ℝ, μ.real (closedSphericalCap (e : E) t) =
      ∫ x, (closedSphericalCap (e : E) t).indicator (1 : sphere (0 : E) 1 → ℝ) x ∂μ := fun t ↦ by
    rw [integral_indicator_one (isClosed_closedSphericalCap (e : E) t).measurableSet]
  change Tendsto (fun n ↦ μ.real (closedSphericalCap (e : E) (u n))) atTop
    (𝓝 (μ.real (closedSphericalCap (e : E) t₀)))
  simp_rw [hfn]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (integrable_const (1 : ℝ)).indicator
      (isClosed_closedSphericalCap (e : E) (u n)).measurableSet |>.aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    by_cases hx : x ∈ closedSphericalCap (e : E) (u n)
    · rw [indicator_of_mem hx, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  · have hslice0 : μ {x : sphere (0 : E) 1 | ⟪(x : E), (e : E)⟫_ℝ = t₀} = 0 :=
      uniformSphereMeasure_inner_eq_const_zero hd e t₀
    have hae : ∀ᵐ (x : sphere (0 : E) 1) ∂μ, ⟪(x : E), (e : E)⟫_ℝ ≠ t₀ := by
      rw [ae_iff]; convert hslice0 using 2; ext x; exact not_ne_iff
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [indicator_of_notMem (mt mem_closedSphericalCap.mp (not_le.mpr hlt))]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually (eventually_gt_nhds hlt)] with n hn
      exact (indicator_of_notMem (mt mem_closedSphericalCap.mp (not_le.mpr hn)) _).symm
    · rw [indicator_of_mem (mem_closedSphericalCap.mpr hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually (eventually_lt_nhds hgt)] with n hn
      exact (indicator_of_mem (mem_closedSphericalCap.mpr hn.le) _).symm

/-- **Existence of equimeasurable closed spherical caps (`dim E ≥ 2`)**: for every unit vector
`e ∈ sphere (0 : E) 1` and every subset `A ⊆ sphere (0 : E) 1`, there exists `t ∈ [-1, 1]` such
that `uniformSphereMeasure E (closedSphericalCap (e : E) t) = uniformSphereMeasure E A`. -/
theorem exists_closedSphericalCap_uniformSphereMeasure_eq (hd : 2 ≤ Module.finrank ℝ E)
    (e : sphere (0 : E) 1) (A : Set (sphere (0 : E) 1)) :
    ∃ t ∈ Icc (-1 : ℝ) 1,
      TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) t) =
        TauCeti.Probability.uniformSphereMeasure E A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let φ : ℝ → ℝ := fun t ↦ μ.real (closedSphericalCap (e : E) t)
  have hcont : ContinuousOn φ (Icc (-1 : ℝ) 1) :=
    (continuous_uniformSphereMeasure_real_closedSphericalCap hd e).continuousOn
  have hφ_neg1 : φ (-1) = 1 := by
    simp only [φ, closedSphericalCap_eq_univ_of_le_neg_one e le_rfl, probReal_univ]
  have hφ_1 : φ 1 = 0 := by
    change μ.real (closedSphericalCap (e : E) 1) = 0
    rw [closedSphericalCap_one, measureReal_def,
      TauCeti.Probability.uniformSphereMeasure_singleton hd e, ENNReal.toReal_zero]
  have hle1 : μ.real A ≤ 1 := by
    calc μ.real A ≤ μ.real univ := measureReal_mono (subset_univ A) (measure_ne_top μ univ)
      _ = 1 := probReal_univ
  have hmem : μ.real A ∈ Icc (φ 1) (φ (-1)) := by
    rw [hφ_1, hφ_neg1]; exact ⟨measureReal_nonneg, hle1⟩
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
  exact ⟨t, ht, (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp hφt⟩

end PolarizeRieszAndAlign

end Metric
