module

public import PaperLib.Geometry.Sphere.SphericalPolarization

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Baernstein–Taylor Spherical Riesz Rearrangement Inequality

For any finite-dimensional real inner product space `E`, Borel-measurable sets
`A, B ⊆ Metric.sphere (0 : E) 1`, unit vector `e ∈ Metric.sphere (0 : E) 1`, and thresholds
`tA, tB : ℝ` giving equimeasurable closed spherical caps `Metric.closedSphericalCap (e : E) tA`
and `Metric.closedSphericalCap (e : E) tB` under `TauCeti.Probability.uniformSphereMeasure E`,
this file proves the unconditional Baernstein–Taylor spherical Riesz rearrangement inequality for
every monotone kernel `K : ℝ → ℝ` and derives the two-set and single-set closed spherical cap
convolution inequalities in both real-valued and `ℝ≥0∞`-valued integral forms.

## Main declarations

* `Metric.integral_indicator_mul_kernel_le_closedSphericalCap`: monotone-kernel spherical Riesz
  rearrangement inequality for indicator functions in every finite dimension.
* `Metric.integral_indicator_spherical_riesz_le_closedSphericalCap`,
  `Metric.lintegral_closedSphericalCap_inter_le`,
  `Metric.integral_uniformSphereMeasure_closedSphericalCap_inter_le`,
  `Metric.lintegral_uniformSphereMeasure_closedSphericalCap_inter_le`: two-set and single-set
  closed spherical cap convolution inequalities (`ℝ` and `ℝ≥0∞` integral forms).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

namespace Metric

section BaernsteinTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev rieszFunctional (K : ℝ → ℝ) (u v : sphere (0 : E) 1 → ℝ) : ℝ :=
  ∫ x, (∫ y, u x * K ⟪(x : E), (y : E)⟫_ℝ * v y
      ∂TauCeti.Probability.uniformSphereMeasure E)
    ∂TauCeti.Probability.uniformSphereMeasure E

private lemma uniformSphereMeasure_real_univ_le_one :
    (TauCeti.Probability.uniformSphereMeasure E).real univ ≤ 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [show TauCeti.Probability.uniformSphereMeasure E = 0 from Subsingleton.elim _ _]
  · simp

private lemma abs_rieszFunctional_sub_le {K : ℝ → ℝ} (hK : Monotone K)
    {u₁ v₁ u₂ v₂ : sphere (0 : E) 1 → ℝ}
    (hu₁ : Measurable u₁) (hv₁ : Measurable v₁) (hu₂ : Measurable u₂) (hv₂ : Measurable v₂)
    (hu₁_01 : ∀ x, u₁ x ∈ Icc (0 : ℝ) 1) (hv₁_01 : ∀ y, v₁ y ∈ Icc (0 : ℝ) 1)
    (hu₂_01 : ∀ x, u₂ x ∈ Icc (0 : ℝ) 1) (hv₂_01 : ∀ y, v₂ y ∈ Icc (0 : ℝ) 1) :
    |rieszFunctional K u₁ v₁ - rieszFunctional K u₂ v₂| ≤
      max |K (-1)| |K 1| *
        ((∫ x, |u₁ x - u₂ x| ∂TauCeti.Probability.uniformSphereMeasure E) +
          (∫ y, |v₁ y - v₂ y| ∂TauCeti.Probability.uniformSphereMeasure E)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  set MK : ℝ := max |K (-1)| |K 1|
  have hMK : 0 ≤ MK := le_max_of_le_left (abs_nonneg _)
  have hb_u₁ : ∀ x, |u₁ x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hu₁_01 x).1], (hu₁_01 x).2⟩
  have hb_v₁ : ∀ y, |v₁ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hv₁_01 y).1], (hv₁_01 y).2⟩
  have hb_u₂ : ∀ x, |u₂ x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hu₂_01 x).1], (hu₂_01 x).2⟩
  have hb_v₂ : ∀ y, |v₂ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hv₂_01 y).1], (hv₂_01 y).2⟩
  have hint_du : Integrable (fun x ↦ |u₁ x - u₂ x|) μ :=
    Integrable.of_bound (hu₁.sub hu₂).norm.aestronglyMeasurable 2 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hb_u₁ x, hb_u₂ x]))
  have hint_dv : Integrable (fun y ↦ |v₁ y - v₂ y|) μ :=
    Integrable.of_bound (hv₁.sub hv₂).norm.aestronglyMeasurable 2 (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hb_v₁ y, hb_v₂ y]))
  have ho11 := integrable_outer_riesz hu₁ hv₁ hb_u₁ hb_v₁ hK
  have ho22 := integrable_outer_riesz hu₂ hv₂ hb_u₂ hb_v₂ hK
  rw [rieszFunctional, rieszFunctional, ← integral_sub ho11 ho22]
  calc |∫ x, ((∫ y, u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y ∂μ) -
          (∫ y, u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y ∂μ)) ∂μ|
      ≤ ∫ x, |(∫ y, u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y ∂μ) -
          (∫ y, u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y ∂μ)| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ (∫ y, u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y ∂μ) -
            (∫ y, u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y ∂μ))
    _ ≤ ∫ x, (MK * |u₁ x - u₂ x| * μ.real univ + MK * ∫ y, |v₁ y - v₂ y| ∂μ) ∂μ := by
        refine integral_mono (ho11.sub ho22).abs
          (((hint_du.const_mul MK).mul_const (μ.real univ)).add (integrable_const _)) fun x ↦ ?_
        have hi1 := integrable_inner_riesz hv₁ hb_v₁ hK (u₁ x) x
        have hi2 := integrable_inner_riesz hv₂ hb_v₂ hK (u₂ x) x
        rw [← integral_sub hi1 hi2]
        calc |∫ y, (u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y -
                u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y) ∂μ|
            ≤ ∫ y : sphere (0 : E) 1, |u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y -
                u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y| ∂μ := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y : sphere (0 : E) 1 ↦ u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y -
                  u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y)
          _ ≤ ∫ y, (MK * |u₁ x - u₂ x| + MK * |v₁ y - v₂ y|) ∂μ := by
              refine integral_mono (hi1.sub hi2).abs
                ((integrable_const _).add (hint_dv.const_mul MK)) fun y ↦ ?_
              have hsplit : u₁ x * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y -
                  u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * v₂ y =
                  (u₁ x - u₂ x) * K ⟪(x : E), (y : E)⟫_ℝ * v₁ y +
                  u₂ x * K ⟪(x : E), (y : E)⟫_ℝ * (v₁ y - v₂ y) := by ring
              rw [hsplit]
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul]
                calc |u₁ x - u₂ x| * |K ⟪(x : E), (y : E)⟫_ℝ| * |v₁ y|
                    ≤ |u₁ x - u₂ x| * MK * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (abs_monotone_kernel_inner_le hK x y)
                        (abs_nonneg _)) (hb_v₁ y) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMK)
                  _ = MK * |u₁ x - u₂ x| := by ring
              · rw [abs_mul, abs_mul]
                calc |u₂ x| * |K ⟪(x : E), (y : E)⟫_ℝ| * |v₁ y - v₂ y|
                    ≤ 1 * MK * |v₁ y - v₂ y| :=
                      mul_le_mul (mul_le_mul (hb_u₂ x) (abs_monotone_kernel_inner_le hK x y)
                        (abs_nonneg _) zero_le_one) le_rfl (abs_nonneg _) (by positivity)
                  _ = MK * |v₁ y - v₂ y| := by ring
          _ = MK * |u₁ x - u₂ x| * μ.real univ + MK * ∫ y, |v₁ y - v₂ y| ∂μ := by
              rw [integral_add (integrable_const _) (hint_dv.const_mul MK), integral_const,
                smul_eq_mul, mul_comm (μ.real univ), integral_const_mul]
    _ ≤ MK * ((∫ x, |u₁ x - u₂ x| ∂μ) + (∫ y, |v₁ y - v₂ y| ∂μ)) := by
        rw [integral_add ((hint_du.const_mul MK).mul_const _) (integrable_const _),
          integral_mul_const, integral_const_mul, integral_const, smul_eq_mul]
        have huniv : μ.real univ ≤ 1 := uniformSphereMeasure_real_univ_le_one
        have hdu_nn : 0 ≤ ∫ x, |u₁ x - u₂ x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
        have hdv_nn : 0 ≤ ∫ y, |v₁ y - v₂ y| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
        have ht1 : (MK * ∫ x, |u₁ x - u₂ x| ∂μ) * μ.real univ ≤ MK * ∫ x, |u₁ x - u₂ x| ∂μ :=
          mul_le_of_le_one_right (mul_nonneg hMK hdu_nn) huniv
        have ht2 : μ.real univ * (MK * ∫ y, |v₁ y - v₂ y| ∂μ) ≤ MK * ∫ y, |v₁ y - v₂ y| ∂μ :=
          mul_le_of_le_one_left (mul_nonneg hMK hdv_nn) huniv
        linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measure_lt_eq_of_tendstoUniformly {ν : Measure (sphere (0 : E) 1)}
    {u : ℕ → sphere (0 : E) 1 → ℝ} {g f : sphere (0 : E) 1 → ℝ}
    (hunif : TendstoUniformly u g atTop)
    (hequi : ∀ n s, ν {x | s < u n x} = ν {x | s < f x}) (s : ℝ) :
    ν {x | s < g x} = ν {x | s < f x} := by
  have hunion_r : ∀ h : sphere (0 : E) 1 → ℝ,
      {x | s < h x} = ⋃ k : ℕ, {x | s + 1 / ((k : ℝ) + 1) < h x} := fun h ↦ by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hsx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hsx); exact ⟨k, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hmono_r : ∀ h : sphere (0 : E) 1 → ℝ,
      Monotone (fun k : ℕ ↦ {x | s + 1 / ((k : ℝ) + 1) < h x}) := fun h i j hij x hx ↦ by
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    change s + 1 / ((j : ℝ) + 1) < h x
    linarith [show s + 1 / ((i : ℝ) + 1) < h x from hx]
  rw [Metric.tendstoUniformly_iff] at hunif
  refine le_antisymm ?_ ?_
  · rw [hunion_r g, hmono_r g |>.measure_iUnion]
    refine iSup_le fun k ↦ ?_
    set δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := (hunif δ hδ).exists
    have hsub : {x | s + 1 / ((k : ℝ) + 1) < g x} ⊆ {x | s + δ < u N x} := fun x hx ↦ by
      have hdist : |g x - u N x| < δ := by simpa only [Real.dist_eq] using hN x
      have h2δ : 1 / ((k : ℝ) + 1) = 2 * δ := by simp only [δ]; field_simp
      change s + δ < u N x
      linarith [abs_lt.mp hdist, show s + 1 / ((k : ℝ) + 1) < g x from hx]
    calc ν {x | s + 1 / ((k : ℝ) + 1) < g x} ≤ ν {x | s + δ < u N x} := measure_mono hsub
      _ = ν {x | s + δ < f x} := hequi N (s + δ)
      _ ≤ ν {x | s < f x} := measure_mono fun x hx ↦ by
          change s < f x; linarith [show s + δ < f x from hx]
  · rw [hunion_r f, hmono_r f |>.measure_iUnion]
    refine iSup_le fun k ↦ ?_
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := (hunif δ hδ).exists
    have hsub : {x | s + δ < u N x} ⊆ {x | s < g x} := fun x hx ↦ by
      have hdist : |g x - u N x| < δ := by simpa only [Real.dist_eq] using hN x
      change s < g x
      linarith [(abs_lt.mp hdist).1, show s + δ < u N x from hx]
    rw [← hequi N (s + δ)]
    exact measure_mono hsub

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma monotone_inner_of_forall_spherePolarize_le {e : sphere (0 : E) 1}
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u)
    (hpol : ∀ a : E, 0 < ⟪(e : E), a⟫_ℝ → ∀ x : sphere (0 : E) 1, 0 < ⟪a, (x : E)⟫_ℝ →
      u ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x) ≤ u x) :
    ∀ x y : sphere (0 : E) 1, ⟪(e : E), (y : E)⟫_ℝ ≤ ⟪(e : E), (x : E)⟫_ℝ → u y ≤ u x := by
  have hstrict : ∀ x y : sphere (0 : E) 1,
      ⟪(e : E), (y : E)⟫_ℝ < ⟪(e : E), (x : E)⟫_ℝ → u y ≤ u x := by
    intro x y hlt
    set a : E := (x : E) - (y : E)
    have hea : 0 < ⟪(e : E), a⟫_ℝ := by rw [inner_sub_right]; linarith
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hea
    have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    have hax_eq : 2 * ⟪a, (x : E)⟫_ℝ = ‖a‖ ^ 2 := by
      simp only [a]
      rw [norm_sub_sq_real, inner_sub_left, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, real_inner_comm (y : E) (x : E)]
      ring
    have hax_pos : 0 < ⟪a, (x : E)⟫_ℝ := by linarith
    have hrefl_x : (EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x = y := by
      apply Subtype.ext
      rw [LinearIsometryEquiv.coe_sphereIsometryEquiv_apply, EuclideanGeometry.orthReflection_apply,
        hax_eq, div_self ha2.ne', one_smul]
      simp [a]
    have h := hpol a hea x hax_pos
    rwa [hrefl_x] at h
  intro x y hle
  rcases hle.lt_or_eq with hlt | heq
  · exact hstrict x y hlt
  · set t : ℝ := ⟪(e : E), (x : E)⟫_ℝ
    have ht_bdd : t ∈ Icc (-1 : ℝ) 1 := inner_sphere_mem_Icc e x
    rcases eq_or_lt_of_le ht_bdd.2 with ht1 | ht_lt1
    · have hxe : x = e := Subtype.ext <|
        ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere e)
          (norm_eq_of_mem_sphere x)).mp ht1).symm
      have hye : y = e := Subtype.ext <|
        ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere e)
          (norm_eq_of_mem_sphere y)).mp (heq.trans ht1)).symm
      rw [hxe, hye]
    · rcases eq_or_lt_of_le ht_bdd.1 with htm1 | ht_gtm1
      · have hne_x : ⟪-(e : E), (x : E)⟫_ℝ = 1 := by rw [inner_neg_left]; linarith
        have hne_y : ⟪-(e : E), (y : E)⟫_ℝ = 1 := by rw [inner_neg_left]; linarith
        have hxe : (x : E) = -(e : E) :=
          ((inner_eq_one_iff_of_norm_eq_one (by rw [norm_neg, norm_eq_of_mem_sphere])
            (norm_eq_of_mem_sphere x)).mp hne_x).symm
        have hye : (y : E) = -(e : E) :=
          ((inner_eq_one_iff_of_norm_eq_one (by rw [norm_neg, norm_eq_of_mem_sphere])
            (norm_eq_of_mem_sphere y)).mp hne_y).symm
        rw [Subtype.ext (hye.trans hxe.symm)]
      · by_contra hnot
        push Not at hnot
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := x))
          (u y - u x) (sub_pos.mpr hnot)
        set η : ℝ := min (min ((1 + t) / 2) (1 / 2)) (δ / 5)
        have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
        have hη_le_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hη_lt_δ : 4 * η < δ := by
          have h := min_le_right (min ((1 + t) / 2) (1 / 2)) (δ / 5); linarith
        set w : E := (x : E) + η • (e : E)
        have hw_sq : ‖w‖ ^ 2 = 1 + 2 * η * t + η ^ 2 := by
          simp only [w]
          rw [norm_add_sq_real, norm_eq_of_mem_sphere x, norm_smul, Real.norm_of_nonneg hη_pos.le,
            norm_eq_of_mem_sphere e, mul_one, real_inner_smul_right,
            real_inner_comm (e : E) (x : E)]
          simp only [t]; ring
        have hw_ge : 1 - η ≤ ‖w‖ := by
          have hsq : (1 - η) ^ 2 ≤ ‖w‖ ^ 2 := by rw [hw_sq]; nlinarith [ht_gtm1]
          nlinarith [norm_nonneg w]
        have hw_le : ‖w‖ ≤ 1 + η := by
          have hsq : ‖w‖ ^ 2 ≤ (1 + η) ^ 2 := by rw [hw_sq]; nlinarith [ht_lt1]
          nlinarith [hη_pos]
        have hw_half : 1 / 2 ≤ ‖w‖ := by linarith
        have hw_pos : 0 < ‖w‖ := by linarith
        let z : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hw_pos.le,
            inv_mul_cancel₀ hw_pos.ne']⟩
        have hinner_z : ⟪(e : E), (y : E)⟫_ℝ < ⟪(e : E), (z : E)⟫_ℝ := by
          rw [heq]
          change t < ⟪(e : E), ‖w‖⁻¹ • w⟫_ℝ
          rw [real_inner_smul_right]
          have hwe : ⟪(e : E), w⟫_ℝ = t + η := by
            simp only [w, t]
            rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              norm_eq_of_mem_sphere e]
            ring
          rw [hwe]
          have hkey : 0 < (1 + ‖w‖) * (t + η - t * ‖w‖) := by
            have hid : (1 + ‖w‖) * (t + η - t * ‖w‖) =
                η * (‖w‖ - (2 * t ^ 2 + η * t - 1)) := by nlinarith [hw_sq]
            rw [hid]
            refine mul_pos hη_pos (sub_pos.mpr ?_)
            rcases le_or_gt (2 * t ^ 2 + η * t - 1) 0 with hnp | hpos_rhs
            · linarith
            · have htsq : t ^ 2 < 1 := by nlinarith [ht_gtm1, ht_lt1]
              have h2t_ne : (2 * t + η) ^ 2 > 0 := by
                rcases eq_or_ne (2 * t + η) 0 with h0 | hne
                · exfalso
                  have : 2 * t ^ 2 + η * t - 1 = -1 := by linear_combination t * h0
                  linarith
                · exact sq_pos_of_ne_zero hne
              have hsq_gt : (2 * t ^ 2 + η * t - 1) ^ 2 < ‖w‖ ^ 2 := by
                have hfact : ‖w‖ ^ 2 - (2 * t ^ 2 + η * t - 1) ^ 2 =
                    (1 - t ^ 2) * (2 * t + η) ^ 2 := by nlinarith [hw_sq]
                have hprod_pos : 0 < (1 - t ^ 2) * (2 * t + η) ^ 2 :=
                  mul_pos (by linarith) h2t_ne
                linarith
              nlinarith
          have ht_mul : t * ‖w‖ < t + η := by nlinarith
          rwa [inv_mul_eq_div, lt_div_iff₀ hw_pos]
        have huz : u y ≤ u z := hstrict z y hinner_z
        have hdist_zx : dist z x < δ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          change ‖‖w‖⁻¹ • w - (x : E)‖ < δ
          have hdecomp : ‖w‖⁻¹ • w - (x : E) =
              (‖w‖⁻¹ - 1) • (x : E) + (‖w‖⁻¹ * η) • (e : E) := by
            simp only [w, smul_add, smul_smul, sub_smul, one_smul]; abel
          have hnorm_le : ‖‖w‖⁻¹ • w - (x : E)‖ ≤ |‖w‖⁻¹ - 1| + ‖w‖⁻¹ * η := by
            rw [hdecomp]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hw_pos.le) hη_pos.le),
              norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere e, mul_one, mul_one]
          have habs_inv : |‖w‖⁻¹ - 1| ≤ η / ‖w‖ := by
            have h1 : |‖w‖⁻¹ - 1| = |1 - ‖w‖| / ‖w‖ := by
              rw [← abs_of_pos hw_pos, ← abs_div, sub_div, one_div, abs_of_pos hw_pos,
                div_self hw_pos.ne']
            rw [h1]
            exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hw_pos.le
          have hquot : 2 * η / ‖w‖ ≤ 4 * η := by
            rw [div_le_iff₀ hw_pos]; nlinarith
          have hsum_le : |‖w‖⁻¹ - 1| + ‖w‖⁻¹ * η ≤ 2 * η / ‖w‖ := by
            have hinv : ‖w‖⁻¹ * η = η / ‖w‖ := inv_mul_eq_div _ _
            have h2 : η / ‖w‖ + η / ‖w‖ = 2 * η / ‖w‖ := by ring
            linarith
          linarith
        have hclose : |u z - u x| < u y - u x := by
          simpa only [Real.dist_eq] using hδ_ball hdist_zx
        linarith [(abs_lt.mp hclose).2]

private lemma exists_monotone_riesz_ge_of_lipschitz (e : sphere (0 : E) 1) {L : ℝ≥0}
    {f g : sphere (0 : E) 1 → ℝ} (hf_lip : LipschitzWith L f) (hg_lip : LipschitzWith L g)
    (hf_01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg_01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    {K : ℝ → ℝ} (hK : Monotone K) :
    ∃ u_opt v_opt : sphere (0 : E) 1 → ℝ,
      Continuous u_opt ∧ Continuous v_opt ∧
      (∀ x, u_opt x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, v_opt x ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, TauCeti.Probability.uniformSphereMeasure E {x | s < u_opt x} =
        TauCeti.Probability.uniformSphereMeasure E {x | s < f x}) ∧
      (∀ s, TauCeti.Probability.uniformSphereMeasure E {x | s < v_opt x} =
        TauCeti.Probability.uniformSphereMeasure E {x | s < g x}) ∧
      rieszFunctional K f g ≤ rieszFunctional K u_opt v_opt ∧
      (∀ x y : sphere (0 : E) 1, ⟪(e : E), (y : E)⟫_ℝ ≤ ⟪(e : E), (x : E)⟫_ℝ →
        u_opt y ≤ u_opt x) ∧
      (∀ x y : sphere (0 : E) 1, ⟪(e : E), (y : E)⟫_ℝ ≤ ⟪(e : E), (x : E)⟫_ℝ →
        v_opt y ≤ v_opt x) := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let adm (h₀ : sphere (0 : E) 1 → ℝ) : Set (sphere (0 : E) 1 →ᵇ ℝ) :=
    {u | (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ LipschitzWith L u ∧
      ∀ s, μ {x | s < u x} = μ {x | s < h₀ x}}
  have hadm_compact : ∀ h₀ : sphere (0 : E) 1 → ℝ, IsCompact (adm h₀) := fun h₀ ↦ by
    have hclosed : IsClosed (adm h₀) := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq u hseq hlim
      have hunif : TendstoUniformly (fun n x ↦ seq n x) u atTop :=
        BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
      refine ⟨fun x ↦ isClosed_Icc.mem_of_tendsto (hunif.tendsto_at x)
          (Eventually.of_forall fun n ↦ (hseq n).1 x),
        LipschitzWith.of_dist_le_mul fun x y ↦
          le_of_tendsto ((hunif.tendsto_at x).dist (hunif.tendsto_at y))
            (Eventually.of_forall fun n ↦ (hseq n).2.1.dist_le_mul x y),
        fun s ↦ measure_lt_eq_of_tendstoUniformly hunif (fun n s' ↦ (hseq n).2.2 s') s⟩
    have hequi : Equicontinuous ((↑) : adm h₀ → sphere (0 : E) 1 → ℝ) := fun x ↦ by
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun y hy ⟨u, hu⟩ ↦ ?_⟩
      change dist (u x) (u y) < ε
      have h1 : dist (u x) (u y) ≤ (L : ℝ) * dist x y := hu.2.1.dist_le_mul x y
      have h2 : (L : ℝ) * dist x y ≤ ((L : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have h3 : ((L : ℝ) + 1) * dist x y < ε := by
        rw [dist_comm] at hy; exact (lt_div_iff₀' (by positivity)).mp hy
      linarith
    exact BoundedContinuousFunction.arzela_ascoli₂ (Icc (0 : ℝ) 1) isCompact_Icc (adm h₀)
      hclosed (fun u x hu ↦ hu.1 x) hequi
  let f_bcf : sphere (0 : E) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨f, hf_lip.continuous⟩
  let g_bcf : sphere (0 : E) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨g, hg_lip.continuous⟩
  have hf_adm : f_bcf ∈ adm f := ⟨hf_01, hf_lip, fun _ ↦ rfl⟩
  have hg_adm : g_bcf ∈ adm g := ⟨hg_01, hg_lip, fun _ ↦ rfl⟩
  let prodAdm : Set ((sphere (0 : E) 1 →ᵇ ℝ) × (sphere (0 : E) 1 →ᵇ ℝ)) := adm f ×ˢ adm g
  have hprod_cpt : IsCompact prodAdm := (hadm_compact f).prod (hadm_compact g)
  have hriesz_cont : ContinuousOn
      (fun p : (sphere (0 : E) 1 →ᵇ ℝ) × (sphere (0 : E) 1 →ᵇ ℝ) ↦
        rieszFunctional K p.1 p.2) prodAdm := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    set MK : ℝ := max |K (-1)| |K 1|
    refine ⟨ε / (2 * (MK + 1)), div_pos hε (by positivity), fun q hq hpq ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hdiff := abs_rieszFunctional_sub_le hK p.1.continuous.measurable p.2.continuous.measurable
      q.1.continuous.measurable q.2.continuous.measurable hp.1.1 hp.2.1 hq.1.1 hq.2.1
    have hdu_pt : ∀ x, |p.1 x - q.1 x| ≤ dist q p := fun x ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (le_max_left _ _)
    have hdv_pt : ∀ y, |p.2 y - q.2 y| ≤ dist q p := fun y ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist y).trans (le_max_right _ _)
    have hint_u : Integrable (fun x ↦ |p.1 x - q.1 x|) μ :=
      (p.1.continuous.sub q.1.continuous).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_v : Integrable (fun y ↦ |p.2 y - q.2 y|) μ :=
      (p.2.continuous.sub q.2.continuous).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlu : ∫ x, |p.1 x - q.1 x| ∂μ ≤ dist q p := by
      calc ∫ x, |p.1 x - q.1 x| ∂μ ≤ ∫ _ : sphere (0 : E) 1, dist q p ∂μ :=
            integral_mono hint_u (integrable_const _) hdu_pt
        _ = μ.real univ * dist q p := by rw [integral_const, smul_eq_mul]
        _ ≤ 1 * dist q p :=
            mul_le_mul_of_nonneg_right uniformSphereMeasure_real_univ_le_one dist_nonneg
        _ = dist q p := one_mul _
    have hlv : ∫ y, |p.2 y - q.2 y| ∂μ ≤ dist q p := by
      calc ∫ y, |p.2 y - q.2 y| ∂μ ≤ ∫ _ : sphere (0 : E) 1, dist q p ∂μ :=
            integral_mono hint_v (integrable_const _) hdv_pt
        _ = μ.real univ * dist q p := by rw [integral_const, smul_eq_mul]
        _ ≤ 1 * dist q p :=
            mul_le_mul_of_nonneg_right uniformSphereMeasure_real_univ_le_one dist_nonneg
        _ = dist q p := one_mul _
    have hMK_nn : 0 ≤ MK := le_max_of_le_left (abs_nonneg _)
    have hprod_lt : (MK + 1) * (2 * dist q p) < ε := by
      have h := (lt_div_iff₀' (show 0 < 2 * (MK + 1) by positivity)).mp hpq; linarith
    calc |rieszFunctional K p.1 p.2 - rieszFunctional K q.1 q.2|
        ≤ MK * ((∫ x, |p.1 x - q.1 x| ∂μ) + (∫ y, |p.2 y - q.2 y| ∂μ)) := hdiff
      _ ≤ MK * (2 * dist q p) := by nlinarith
      _ ≤ (MK + 1) * (2 * dist q p) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg zero_le_two dist_nonneg)
      _ < ε := hprod_lt
  let Fset : Set ((sphere (0 : E) 1 →ᵇ ℝ) × (sphere (0 : E) 1 →ᵇ ℝ)) :=
    {p ∈ prodAdm | rieszFunctional K f g ≤ rieszFunctional K p.1 p.2}
  have hF_closed : IsClosed Fset := by
    have hsub : Fset = prodAdm ∩ {p | rieszFunctional K p.1 p.2 ∈ Ici (rieszFunctional K f g)} :=
      Set.ext fun _ ↦ Iff.rfl
    rw [hsub]
    exact hriesz_cont.preimage_isClosed_of_isClosed hprod_cpt.isClosed isClosed_Ici
  have hF_cpt : IsCompact Fset := hprod_cpt.of_isClosed_subset hF_closed fun _ hp ↦ hp.1
  have hF_ne : Fset.Nonempty := ⟨(f_bcf, g_bcf), ⟨hf_adm, hg_adm⟩, le_rfl⟩
  let align (u : sphere (0 : E) 1 → ℝ) : ℝ := ∫ x, u x * ⟪(e : E), (x : E)⟫_ℝ ∂μ
  have halign_cont : Continuous (fun u : sphere (0 : E) 1 →ᵇ ℝ ↦ align u) := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / 2, half_pos hε, fun v huv ↦ ?_⟩
    rw [Real.dist_eq]
    have hu_int : Integrable (fun x ↦ u x * ⟪(e : E), (x : E)⟫_ℝ) μ :=
      (u.continuous.mul (continuous_const.inner continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv_int : Integrable (fun x ↦ v x * ⟪(e : E), (x : E)⟫_ℝ) μ :=
      (v.continuous.mul (continuous_const.inner continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [align, ← integral_sub hv_int hu_int]
    calc |∫ x, (v x * ⟪(e : E), (x : E)⟫_ℝ - u x * ⟪(e : E), (x : E)⟫_ℝ) ∂μ|
        ≤ ∫ x, |v x * ⟪(e : E), (x : E)⟫_ℝ - u x * ⟪(e : E), (x : E)⟫_ℝ| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x ↦ v x * ⟪(e : E), (x : E)⟫_ℝ - u x * ⟪(e : E), (x : E)⟫_ℝ)
      _ ≤ ∫ _ : sphere (0 : E) 1, dist v u ∂μ := by
          refine integral_mono (hv_int.sub hu_int).abs (integrable_const _) fun x ↦ ?_
          rw [← sub_mul, abs_mul]
          have h1 : |v x - u x| ≤ dist v u := by
            rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist x
          have h2 : |⟪(e : E), (x : E)⟫_ℝ| ≤ 1 := abs_le.mpr (inner_sphere_mem_Icc e x)
          calc |v x - u x| * |⟪(e : E), (x : E)⟫_ℝ| ≤ dist v u * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg
            _ = dist v u := mul_one _
      _ = μ.real univ * dist v u := by rw [integral_const, smul_eq_mul]
      _ ≤ 1 * dist v u :=
          mul_le_mul_of_nonneg_right uniformSphereMeasure_real_univ_le_one dist_nonneg
      _ < ε := by linarith
  have hsum_cont : ContinuousOn
      (fun p : (sphere (0 : E) 1 →ᵇ ℝ) × (sphere (0 : E) 1 →ᵇ ℝ) ↦
        align p.1 + align p.2) Fset :=
    ((halign_cont.comp continuous_fst).add (halign_cont.comp continuous_snd)).continuousOn
  obtain ⟨⟨u_opt, v_opt⟩, hp_mem, hp_max⟩ := hF_cpt.exists_isMaxOn hF_ne hsum_cont
  have hpol_adm : ∀ (h₀ : sphere (0 : E) 1 → ℝ) (w : sphere (0 : E) 1 →ᵇ ℝ),
      w ∈ adm h₀ → ∀ a : E,
      BoundedContinuousFunction.mkOfCompact
        ⟨spherePolarize a w, w.continuous.spherePolarize a⟩ ∈ adm h₀ := by
    intro h₀ w hw a
    refine ⟨fun x ↦ ⟨le_spherePolarize (fun z ↦ (hw.1 z).1) x,
      spherePolarize_le (fun z ↦ (hw.1 z).2) x⟩, hw.2.1.spherePolarize a, fun s ↦ ?_⟩
    exact (uniformSphereMeasure_lt_spherePolarize a w.continuous.measurable s).trans (hw.2.2 s)
  have hpol_F : ∀ a : E,
      (BoundedContinuousFunction.mkOfCompact
        ⟨spherePolarize a u_opt, u_opt.continuous.spherePolarize a⟩,
       BoundedContinuousFunction.mkOfCompact
        ⟨spherePolarize a v_opt, v_opt.continuous.spherePolarize a⟩) ∈ Fset := by
    intro a
    refine ⟨⟨hpol_adm f u_opt hp_mem.1.1 a, hpol_adm g v_opt hp_mem.1.2 a⟩, hp_mem.2.trans ?_⟩
    exact integral_mul_kernel_le_spherePolarize a u_opt.continuous.measurable
      v_opt.continuous.measurable
      ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [(hp_mem.1.1.1 x).1], (hp_mem.1.1.1 x).2⟩⟩
      ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [(hp_mem.1.2.1 y).1], (hp_mem.1.2.1 y).2⟩⟩ hK
  have hu_rig : ∀ a : E, 0 < ⟪(e : E), a⟫_ℝ → ∀ x : sphere (0 : E) 1, 0 < ⟪a, (x : E)⟫_ℝ →
      u_opt ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x) ≤ u_opt x := by
    intro a hea
    have hge_u := integral_spherePolarize_mul_inner_ge hea u_opt.continuous
    have hge_v := integral_spherePolarize_mul_inner_ge hea v_opt.continuous
    have hle_sum : align (spherePolarize a u_opt) + align (spherePolarize a v_opt) ≤
        align u_opt + align v_opt := hp_max (hpol_F a)
    have heq_u : align (spherePolarize a u_opt) = align u_opt := by
      simp only [align] at hle_sum ⊢; linarith
    exact (integral_spherePolarize_mul_inner_eq_iff hea u_opt.continuous).mp heq_u
  have hv_rig : ∀ a : E, 0 < ⟪(e : E), a⟫_ℝ → ∀ x : sphere (0 : E) 1, 0 < ⟪a, (x : E)⟫_ℝ →
      v_opt ((EuclideanGeometry.orthReflection a).sphereIsometryEquiv 1 x) ≤ v_opt x := by
    intro a hea
    have hge_u := integral_spherePolarize_mul_inner_ge hea u_opt.continuous
    have hge_v := integral_spherePolarize_mul_inner_ge hea v_opt.continuous
    have hle_sum : align (spherePolarize a u_opt) + align (spherePolarize a v_opt) ≤
        align u_opt + align v_opt := hp_max (hpol_F a)
    have heq_v : align (spherePolarize a v_opt) = align v_opt := by
      simp only [align] at hle_sum ⊢; linarith
    exact (integral_spherePolarize_mul_inner_eq_iff hea v_opt.continuous).mp heq_v
  exact ⟨u_opt, v_opt, u_opt.continuous, v_opt.continuous, hp_mem.1.1.1, hp_mem.1.2.1,
    hp_mem.1.1.2.2, hp_mem.1.2.2.2, hp_mem.2,
    monotone_inner_of_forall_spherePolarize_le u_opt.continuous hu_rig,
    monotone_inner_of_forall_spherePolarize_le v_opt.continuous hv_rig⟩

private lemma integral_eq_of_measure_lt_eq {u f : sphere (0 : E) 1 → ℝ}
    (hu : Measurable u) (hf : Measurable f)
    (hu_01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hf_01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hequi : ∀ s, TauCeti.Probability.uniformSphereMeasure E {x | s < u x} =
      TauCeti.Probability.uniformSphereMeasure E {x | s < f x}) :
    ∫ x, u x ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ x, f x ∂TauCeti.Probability.uniformSphereMeasure E := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hu_int : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_01 x).1]; exact (hu_01 x).2)
  have hf_int : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_01 x).1]; exact (hf_01 x).2)
  rw [hu_int.integral_eq_integral_meas_lt (Eventually.of_forall fun x ↦ (hu_01 x).1),
    hf_int.integral_eq_integral_meas_lt (Eventually.of_forall fun x ↦ (hf_01 x).1)]
  congr 1; ext s; simp only [measureReal_def]; rw [hequi s]

private lemma integral_pos_part_sub_eq_of_measure_lt_eq {u f : sphere (0 : E) 1 → ℝ}
    (hu : Measurable u) (hf : Measurable f)
    (hu_01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hf_01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hequi : ∀ s, TauCeti.Probability.uniformSphereMeasure E {x | s < u x} =
      TauCeti.Probability.uniformSphereMeasure E {x | s < f x}) (τ : ℝ) :
    ∫ x, max 0 (u x - τ) ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ x, max 0 (f x - τ) ∂TauCeti.Probability.uniformSphereMeasure E := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  set C : ℝ := 1 + |τ|
  have hu_int : Integrable (fun x ↦ max 0 (u x - τ)) μ :=
    Integrable.of_bound (measurable_const.max (hu.sub measurable_const)).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by positivity) (by linarith [(hu_01 x).2, neg_abs_le τ]))
  have hf_int : Integrable (fun x ↦ max 0 (f x - τ)) μ :=
    Integrable.of_bound (measurable_const.max (hf.sub measurable_const)).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by positivity) (by linarith [(hf_01 x).2, neg_abs_le τ]))
  rw [hu_int.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_left _ _),
    hf_int.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_left _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  have hset : ∀ h : sphere (0 : E) 1 → ℝ,
      {x : sphere (0 : E) 1 | s < max 0 (h x - τ)} = {x | s + τ < h x} := fun h ↦ by
    ext x; simp only [mem_ofPred_eq, lt_max_iff]
    exact ⟨fun hx ↦ by linarith [hx.resolve_left hs_pos.not_gt],
      fun hx ↦ Or.inr (by linarith)⟩
  simp only [measureReal_def, hset]; rw [hequi (s + τ)]

private lemma integral_abs_sub_indicator_eq {h : sphere (0 : E) 1 → ℝ} (hh : Measurable h)
    (hh_01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) {S : Set (sphere (0 : E) 1)} (hS : MeasurableSet S) :
    ∫ x, |h x - S.indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (TauCeti.Probability.uniformSphereMeasure E).real S +
        (∫ x, h x ∂TauCeti.Probability.uniformSphereMeasure E) -
        2 * ∫ x in S, h x ∂TauCeti.Probability.uniformSphereMeasure E := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hh_int : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_01 x).1]; exact (hh_01 x).2)
  have h1S : Integrable (S.indicator (1 : sphere (0 : E) 1 → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hpt : (fun x ↦ |h x - S.indicator (1 : sphere (0 : E) 1 → ℝ) x|) =
      fun x ↦ (S.indicator (1 : sphere (0 : E) 1 → ℝ) x + h x) - 2 * S.indicator h x := by
    ext x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, Pi.one_apply]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hh_01 x).2)]; ring
    · simp only [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hh_01 x).1]; ring
  rw [hpt, integral_sub (f := fun x ↦ S.indicator (1 : sphere (0 : E) 1 → ℝ) x + h x)
      (g := fun x ↦ 2 * S.indicator h x) (h1S.add hh_int) ((hh_int.indicator hS).const_mul 2),
    integral_add h1S hh_int, integral_indicator_one hS, integral_const_mul,
    integral_indicator hS]

private lemma l1_dist_closedSphericalCap_le {e : sphere (0 : E) 1} {t : ℝ}
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A)
    (hmeas : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) t) =
      TauCeti.Probability.uniformSphereMeasure E A)
    {u f : sphere (0 : E) 1 → ℝ} (hu_cont : Continuous u) (hf : Measurable f)
    (hu_01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) (hf_01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hequi : ∀ s, TauCeti.Probability.uniformSphereMeasure E {x | s < u x} =
      TauCeti.Probability.uniformSphereMeasure E {x | s < f x})
    (hmono : ∀ x y : sphere (0 : E) 1, ⟪(e : E), (y : E)⟫_ℝ ≤ ⟪(e : E), (x : E)⟫_ℝ → u y ≤ u x) :
    (∫ x, |u x - (closedSphericalCap (e : E) t).indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ x, |f x - A.indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let C := closedSphericalCap (e : E) t
  have hC : MeasurableSet C := (isClosed_closedSphericalCap (e : E) t).measurableSet
  have hreal_eq : μ.real C = μ.real A := by simp only [measureReal_def]; rw [hmeas]
  have hint_eq : ∫ x, u x ∂μ = ∫ x, f x ∂μ :=
    integral_eq_of_measure_lt_eq hu_cont.measurable hf hu_01 hf_01 hequi
  rw [integral_abs_sub_indicator_eq hu_cont.measurable hu_01 hC,
    integral_abs_sub_indicator_eq hf hf_01 hA, hreal_eq, hint_eq]
  suffices hset_ge : (∫ x in A, f x ∂μ) ≤ ∫ x in C, u x ∂μ by linarith
  have hu_int : Integrable u μ :=
    hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_01 x).1]; exact (hf_01 x).2)
  rcases eq_empty_or_nonempty C with hC_emp | hC_ne
  · have hμA : μ A = 0 := by rw [← hmeas]; change μ C = 0; rw [hC_emp, measure_empty]
    rw [hC_emp, setIntegral_empty, setIntegral_measure_zero f hμA]
  · rcases eq_empty_or_nonempty Cᶜ with hCc_emp | hCc_ne
    · have hC_univ : C = univ := compl_empty_iff.mp hCc_emp
      rw [hC_univ, setIntegral_univ, hint_eq]
      exact setIntegral_le_integral hf_int (Eventually.of_forall fun x ↦ (hf_01 x).1)
    · have hbdd : BddAbove (u '' Cᶜ) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (hu_01 y).2⟩
      set τ : ℝ := sSup (u '' Cᶜ)
      have hle_τ : ∀ y ∈ Cᶜ, u y ≤ τ := fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
      have hge_τ : ∀ x ∈ C, τ ≤ u x := fun x hx ↦
        csSup_le (hCc_ne.image u) <| by
          rintro _ ⟨y, hy, rfl⟩
          have hy_lt : ⟪(e : E), (y : E)⟫_ℝ < t := by
            rw [real_inner_comm]; exact not_le.mp (mt mem_closedSphericalCap.mpr hy)
          have hx_ge : t ≤ ⟪(e : E), (x : E)⟫_ℝ := by
            rw [real_inner_comm]; exact mem_closedSphericalCap.mp hx
          exact hmono x y (hy_lt.le.trans hx_ge)
      have hu_id : (fun x ↦ max 0 (u x - τ)) = C.indicator (fun x ↦ u x - τ) := by
        ext x; by_cases hx : x ∈ C
        · rw [indicator_of_mem hx, max_eq_right (sub_nonneg.mpr (hge_τ x hx))]
        · rw [indicator_of_notMem hx, max_eq_left (sub_nonpos.mpr (hle_τ x hx))]
      have hf_le : ∀ x, A.indicator (fun z ↦ f z - τ) x ≤ max 0 (f x - τ) := fun x ↦ by
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]; exact le_max_right _ _
        · rw [indicator_of_notMem hx]; exact le_max_left _ _
      have hint_pos_eq := integral_pos_part_sub_eq_of_measure_lt_eq
        hu_cont.measurable hf hu_01 hf_01 hequi τ
      have h_ind_le : (∫ x in A, (f x - τ) ∂μ) ≤ ∫ x in C, (u x - τ) ∂μ := by
        rw [← integral_indicator hA, ← integral_indicator hC, ← hu_id, hint_pos_eq]
        exact integral_mono ((hf_int.sub (integrable_const τ)).indicator hA)
          (Integrable.of_bound
            (measurable_const.max (hf.sub measurable_const)).aestronglyMeasurable
            (1 + |τ|) (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact max_le (by positivity) (by linarith [(hf_01 x).2, neg_abs_le τ])))
          hf_le
      rw [integral_sub hf_int.integrableOn (integrable_const τ),
        integral_sub hu_int.integrableOn (integrable_const τ),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hreal_eq] at h_ind_le
      linarith

private lemma exists_lipschitz_l1_approx_indicator {A : Set (sphere (0 : E) 1)}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ≥0) (f : sphere (0 : E) 1 → ℝ),
      LipschitzWith L f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, |f x - A.indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E) < ε := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hε2_ne : ENNReal.ofReal (ε / 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε)
  obtain ⟨Q, hQA, hQ_cpt, hQ_cl, hdiff_lt⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (μ := μ) (measure_ne_top μ A) hε2_ne
  have hdiff_real : μ.real (A \ Q) < ε / 2 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (half_pos hε).le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hdiff_lt
  have h1A_1Q : ∫ x, |Q.indicator (1 : sphere (0 : E) 1 → ℝ) x -
      A.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ = μ.real (A \ Q) := by
    have hpt : (fun x ↦ |Q.indicator (1 : sphere (0 : E) 1 → ℝ) x -
        A.indicator (1 : sphere (0 : E) 1 → ℝ) x|) =
        (A \ Q).indicator (1 : sphere (0 : E) 1 → ℝ) := by
      ext x; by_cases hxQ : x ∈ Q
      · simp [hxQ, hQA hxQ]
      · by_cases hxA : x ∈ A <;> simp [hxQ, hxA]
    rw [hpt, integral_indicator_one (hA.diff hQ_cl.measurableSet)]
  rcases eq_empty_or_nonempty Q with rfl | hQ_ne
  · refine ⟨0, fun _ ↦ 0, LipschitzWith.const 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : μ.real (A \ ∅) < ε / 2 := hdiff_real
    rw [← h1A_1Q] at this; simp only [indicator_empty] at this; linarith
  · let fn (n : ℕ) (x : sphere (0 : E) 1) : ℝ :=
      max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x Q)
    have hfn_01 : ∀ n x, fn n x ∈ Icc (0 : ℝ) 1 := fun n x ↦
      ⟨le_max_left _ _, max_le zero_le_one <| by
        have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x Q :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith⟩
    have hfn_lip : ∀ n : ℕ, LipschitzWith (n + 1 : ℝ≥0) (fn n) := fun n ↦ by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le (mul_nonneg (by positivity) dist_nonneg) ?_
      have hsub : (1 - ((n : ℝ) + 1) * Metric.infDist x Q) -
          (1 - ((n : ℝ) + 1) * Metric.infDist y Q) =
          ((n : ℝ) + 1) * (Metric.infDist y Q - Metric.infDist x Q) := by ring
      rw [hsub, abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity), abs_sub_comm]
      have hd : |Metric.infDist x Q - Metric.infDist y Q| ≤ 1 * dist x y := by
        simpa only [Real.dist_eq, NNReal.coe_one] using
          (Metric.lipschitz_infDist_pt Q).dist_le_mul x y
      have hpos_n : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      calc ((n : ℝ) + 1) * |Metric.infDist x Q - Metric.infDist y Q|
          ≤ ((n : ℝ) + 1) * (1 * dist x y) := mul_le_mul_of_nonneg_left hd hpos_n
        _ = ((n + 1 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    have hlim_zero : Tendsto
        (fun n ↦ ∫ x, |fn n x - Q.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ)
        atTop (𝓝 0) := by
      have hzero_int : (0 : ℝ) = ∫ _ : sphere (0 : E) 1, (0 : ℝ) ∂μ := by simp
      rw [hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((hfn_lip n).continuous.measurable.sub
          (measurable_const.indicator hQ_cl.measurableSet)).norm.aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_abs]
        by_cases hx : x ∈ Q
        · simp only [indicator_of_mem hx, Pi.one_apply]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hfn_01 n x).2)]
          linarith [(hfn_01 n x).1]
        · simp only [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hfn_01 n x).1]
          exact (hfn_01 n x).2
      · by_cases hx : x ∈ Q
        · have hd0 : Metric.infDist x Q = 0 := (hQ_cl.mem_iff_infDist_zero hQ_ne).mp hx
          have hval : ∀ n, |fn n x - Q.indicator (1 : sphere (0 : E) 1 → ℝ) x| = 0 := fun n ↦ by
            simp [fn, hd0, hx]
          simp_rw [hval]; exact tendsto_const_nhds
        · have hd_ne : Metric.infDist x Q ≠ 0 := mt (hQ_cl.mem_iff_infDist_zero hQ_ne).mpr hx
          have hd_pos : 0 < Metric.infDist x Q :=
            lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Q)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hgt1 : 1 < ((n : ℝ) + 1) * Metric.infDist x Q := by
            have h1 : 1 / Metric.infDist x Q < (n : ℝ) + 1 :=
              hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
            exact (div_lt_iff₀ hd_pos).mp h1
          have hfn0 : fn n x = 0 := max_eq_left (by linarith)
          simp only [indicator_of_notMem hx, sub_zero, hfn0, abs_zero]
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlim_zero (ε / 2) (half_pos hε)
    have hn_lt : ∫ x, |fn n x - Q.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ < ε / 2 := by
      have h := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
      exact h
    refine ⟨(n + 1 : ℝ≥0), fn n, hfn_lip n, hfn_01 n, ?_⟩
    have hint1 : Integrable (fun x ↦ |fn n x - Q.indicator (1 : sphere (0 : E) 1 → ℝ) x|) μ :=
      Integrable.of_bound ((hfn_lip n).continuous.measurable.sub
        (measurable_const.indicator hQ_cl.measurableSet)).norm.aestronglyMeasurable 2
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          by_cases hx : x ∈ Q
          · simp only [indicator_of_mem hx, Pi.one_apply]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (hfn_01 n x).1, abs_one]; linarith [(hfn_01 n x).2])
          · simp only [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hfn_01 n x).1]
            linarith [(hfn_01 n x).2])
    have hint2 : Integrable (fun x ↦ |Q.indicator (1 : sphere (0 : E) 1 → ℝ) x -
        A.indicator (1 : sphere (0 : E) 1 → ℝ) x|) μ :=
      Integrable.of_bound
        ((measurable_const.indicator (s := Q) (f := fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))
          hQ_cl.measurableSet).sub (measurable_const.indicator hA)).norm.aestronglyMeasurable 2
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          by_cases hxQ : x ∈ Q <;> by_cases hxA : x ∈ A <;> simp [hxQ, hxA])
    have hint3 : Integrable (fun x ↦ |fn n x - A.indicator (1 : sphere (0 : E) 1 → ℝ) x|) μ :=
      Integrable.of_bound ((hfn_lip n).continuous.measurable.sub
        (measurable_const.indicator hA)).norm.aestronglyMeasurable 2
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          by_cases hxA : x ∈ A
          · simp only [indicator_of_mem hxA, Pi.one_apply]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (hfn_01 n x).1, abs_one]; linarith [(hfn_01 n x).2])
          · simp only [indicator_of_notMem hxA, sub_zero, abs_of_nonneg (hfn_01 n x).1]
            linarith [(hfn_01 n x).2])
    have htri : ∫ x, |fn n x - A.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ ≤
        (∫ x, |fn n x - Q.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ) +
          ∫ x, |Q.indicator (1 : sphere (0 : E) 1 → ℝ) x -
            A.indicator (1 : sphere (0 : E) 1 → ℝ) x| ∂μ := by
      rw [← integral_add hint1 hint2]
      exact integral_mono hint3 (hint1.add hint2) fun x ↦ abs_sub_le _ _ _
    linarith [h1A_1Q]

/-- **Baernstein–Taylor Spherical Riesz Rearrangement Inequality for Monotone Kernels**:
for any Borel-measurable subsets `A, B ⊆ sphere (0 : E) 1`, unit vector `e ∈ sphere (0 : E) 1`,
thresholds `tA, tB : ℝ` with `μ (closedSphericalCap e tA) = μ A` and
`μ (closedSphericalCap e tB) = μ B`, and any monotone kernel `K : ℝ → ℝ`, replacing `A` and `B`
by their equimeasurable closed spherical caps centered at `e` never decreases the double integral
`∫ x, ∫ y, 1_A x * K ⟪x, y⟫_ℝ * 1_B y ∂μ ∂μ`. -/
theorem integral_indicator_mul_kernel_le_closedSphericalCap
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : sphere (0 : E) 1) (tA tB : ℝ)
    (hmeasA : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tA) =
      TauCeti.Probability.uniformSphereMeasure E A)
    (hmeasB : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tB) =
      TauCeti.Probability.uniformSphereMeasure E B)
    {K : ℝ → ℝ} (hK : Monotone K) :
    (∫ x, (∫ y, A.indicator (1 : sphere (0 : E) 1 → ℝ) x * K ⟪(x : E), (y : E)⟫_ℝ *
          B.indicator (1 : sphere (0 : E) 1 → ℝ) y
        ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂TauCeti.Probability.uniformSphereMeasure E) ≤
    ∫ x, (∫ y, (closedSphericalCap (e : E) tA).indicator (1 : sphere (0 : E) 1 → ℝ) x *
          K ⟪(x : E), (y : E)⟫_ℝ *
          (closedSphericalCap (e : E) tB).indicator (1 : sphere (0 : E) 1 → ℝ) y
        ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂TauCeti.Probability.uniformSphereMeasure E := by
  let CA := closedSphericalCap (e : E) tA
  let CB := closedSphericalCap (e : E) tB
  have hCA : MeasurableSet CA := (isClosed_closedSphericalCap (e : E) tA).measurableSet
  have hCB : MeasurableSet CB := (isClosed_closedSphericalCap (e : E) tB).measurableSet
  have ind_01 : ∀ (S : Set (sphere (0 : E) 1)) (x : sphere (0 : E) 1),
      S.indicator (1 : sphere (0 : E) 1 → ℝ) x ∈ Icc (0 : ℝ) 1 := fun S x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  change rieszFunctional K (A.indicator 1) (B.indicator 1) ≤
    rieszFunctional K (CA.indicator 1) (CB.indicator 1)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set MK : ℝ := max |K (-1)| |K 1|
  have hMK : 0 ≤ MK := le_max_of_le_left (abs_nonneg _)
  set ε : ℝ := δ / (4 * (MK + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨LA, f, hf_lip, hf_01, hf_err⟩ := exists_lipschitz_l1_approx_indicator hA hε
  obtain ⟨LB, g, hg_lip, hg_01, hg_err⟩ := exists_lipschitz_l1_approx_indicator hB hε
  obtain ⟨u_opt, v_opt, hu_cont, hv_cont, hu_01, hv_01, hu_equi, hv_equi,
    hriesz_fg, hu_mono, hv_mono⟩ :=
    exists_monotone_riesz_ge_of_lipschitz e (hf_lip.weaken (le_max_left LA LB))
      (hg_lip.weaken (le_max_right LA LB)) hf_01 hg_01 hK
  have hu_err : (∫ x, |u_opt x - CA.indicator (1 : sphere (0 : E) 1 → ℝ) x|
      ∂TauCeti.Probability.uniformSphereMeasure E) < ε :=
    (l1_dist_closedSphericalCap_le hA hmeasA hu_cont (hf_lip.continuous.measurable)
      hu_01 hf_01 hu_equi hu_mono).trans_lt hf_err
  have hv_err : (∫ y, |v_opt y - CB.indicator (1 : sphere (0 : E) 1 → ℝ) y|
      ∂TauCeti.Probability.uniformSphereMeasure E) < ε :=
    (l1_dist_closedSphericalCap_le hB hmeasB hv_cont (hg_lip.continuous.measurable)
      hv_01 hg_01 hv_equi hv_mono).trans_lt hg_err
  have hdiff1 := abs_rieszFunctional_sub_le hK (measurable_const.indicator hA)
    (measurable_const.indicator hB) hf_lip.continuous.measurable hg_lip.continuous.measurable
    (ind_01 A) (ind_01 B) hf_01 hg_01
  have hdiff2 := abs_rieszFunctional_sub_le hK hu_cont.measurable hv_cont.measurable
    (measurable_const.indicator hCA) (measurable_const.indicator hCB)
    hu_01 hv_01 (ind_01 CA) (ind_01 CB)
  have h1 : rieszFunctional K (A.indicator 1) (B.indicator 1) - rieszFunctional K f g ≤
      MK * (2 * ε) := by
    have h1u : ∫ x, |A.indicator (1 : sphere (0 : E) 1 → ℝ) x - f x|
        ∂TauCeti.Probability.uniformSphereMeasure E < ε := by
      simp_rw [abs_sub_comm (A.indicator 1 _) (f _)]; exact hf_err
    have h1v : ∫ y, |B.indicator (1 : sphere (0 : E) 1 → ℝ) y - g y|
        ∂TauCeti.Probability.uniformSphereMeasure E < ε := by
      simp_rw [abs_sub_comm (B.indicator 1 _) (g _)]; exact hg_err
    have hsum1 : (∫ x, |A.indicator (1 : sphere (0 : E) 1 → ℝ) x - f x|
        ∂TauCeti.Probability.uniformSphereMeasure E) +
        (∫ y, |B.indicator (1 : sphere (0 : E) 1 → ℝ) y - g y|
          ∂TauCeti.Probability.uniformSphereMeasure E) ≤ 2 * ε := by linarith
    have hmul1 : MK * ((∫ x, |A.indicator (1 : sphere (0 : E) 1 → ℝ) x - f x|
        ∂TauCeti.Probability.uniformSphereMeasure E) +
        (∫ y, |B.indicator (1 : sphere (0 : E) 1 → ℝ) y - g y|
          ∂TauCeti.Probability.uniformSphereMeasure E)) ≤ MK * (2 * ε) :=
      mul_le_mul_of_nonneg_left hsum1 hMK
    have hle1 : rieszFunctional K (A.indicator 1) (B.indicator 1) - rieszFunctional K f g ≤
        |rieszFunctional K (A.indicator 1) (B.indicator 1) - rieszFunctional K f g| :=
      le_abs_self _
    have hdiff1' : |rieszFunctional K (A.indicator 1) (B.indicator 1) - rieszFunctional K f g| ≤
        MK * ((∫ x, |A.indicator (1 : sphere (0 : E) 1 → ℝ) x - f x|
            ∂TauCeti.Probability.uniformSphereMeasure E) +
          (∫ y, |B.indicator (1 : sphere (0 : E) 1 → ℝ) y - g y|
            ∂TauCeti.Probability.uniformSphereMeasure E)) := hdiff1
    linarith
  have h2 : rieszFunctional K u_opt v_opt - rieszFunctional K (CA.indicator 1) (CB.indicator 1) ≤
      MK * (2 * ε) := by
    have hsum2 : (∫ x, |u_opt x - CA.indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E) +
        (∫ y, |v_opt y - CB.indicator (1 : sphere (0 : E) 1 → ℝ) y|
          ∂TauCeti.Probability.uniformSphereMeasure E) ≤ 2 * ε := by linarith
    have hmul2 : MK * ((∫ x, |u_opt x - CA.indicator (1 : sphere (0 : E) 1 → ℝ) x|
        ∂TauCeti.Probability.uniformSphereMeasure E) +
        (∫ y, |v_opt y - CB.indicator (1 : sphere (0 : E) 1 → ℝ) y|
          ∂TauCeti.Probability.uniformSphereMeasure E)) ≤ MK * (2 * ε) :=
      mul_le_mul_of_nonneg_left hsum2 hMK
    have hle2 : rieszFunctional K u_opt v_opt -
        rieszFunctional K (CA.indicator 1) (CB.indicator 1) ≤
        |rieszFunctional K u_opt v_opt - rieszFunctional K (CA.indicator 1) (CB.indicator 1)| :=
      le_abs_self _
    have hdiff2' : |rieszFunctional K u_opt v_opt -
        rieszFunctional K (CA.indicator 1) (CB.indicator 1)| ≤
        MK * ((∫ x, |u_opt x - CA.indicator (1 : sphere (0 : E) 1 → ℝ) x|
            ∂TauCeti.Probability.uniformSphereMeasure E) +
          (∫ y, |v_opt y - CB.indicator (1 : sphere (0 : E) 1 → ℝ) y|
            ∂TauCeti.Probability.uniformSphereMeasure E)) := hdiff2
    linarith
  have htot : 4 * MK * ε < δ := by
    have h4 : (MK + 1) * (4 * ε) = δ := by simp only [ε]; field_simp
    nlinarith [hε]
  linarith

private lemma setIntegral_cap_inter_eq_rieszFunctional
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ) :
    (∫ u in A, (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) c ∩ B)
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      rieszFunctional ((Ici c).indicator (1 : ℝ → ℝ))
        (A.indicator (1 : sphere (0 : E) 1 → ℝ))
        (B.indicator (1 : sphere (0 : E) 1 → ℝ)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let K : ℝ → ℝ := (Ici c).indicator 1
  have hinner : ∀ x : sphere (0 : E) 1,
      (∫ y, A.indicator (1 : sphere (0 : E) 1 → ℝ) x * K ⟪(x : E), (y : E)⟫_ℝ *
          B.indicator (1 : sphere (0 : E) 1 → ℝ) y ∂μ) =
        A.indicator (fun u ↦ μ.real (closedSphericalCap (u : E) c ∩ B)) x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
      have hpt : (fun y : sphere (0 : E) 1 ↦
          K ⟪(x : E), (y : E)⟫_ℝ * B.indicator (1 : sphere (0 : E) 1 → ℝ) y) =
          (closedSphericalCap (x : E) c ∩ B).indicator (1 : sphere (0 : E) 1 → ℝ) := by
        ext y
        have hcap : c ≤ ⟪(x : E), (y : E)⟫_ℝ ↔ y ∈ closedSphericalCap (x : E) c := by
          rw [mem_closedSphericalCap, real_inner_comm]
        by_cases hyc : c ≤ ⟪(x : E), (y : E)⟫_ℝ <;> by_cases hyB : y ∈ B <;>
          simp [K, hyc, hcap.mp, mt hcap.mpr, hyB]
      rw [hpt, integral_indicator_one
        ((isClosed_closedSphericalCap (x : E) c).measurableSet.inter hB)]
    · simp [indicator_of_notMem hx]
  rw [rieszFunctional, ← integral_indicator hA]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hinner x).symm)

/-- **Two-set Baernstein–Taylor Spherical Cap Convolution Inequality (real-valued form)**:
for Borel-measurable sets `A, B ⊆ sphere (0 : E) 1`, unit vector `e`, thresholds `tA, tB, c : ℝ`
with `μ (closedSphericalCap e tA) = μ A` and `μ (closedSphericalCap e tB) = μ B`,
`∫ u in A, μ.real (closedSphericalCap u c ∩ B) ∂μ ≤
 ∫ u in closedSphericalCap e tA, μ.real (closedSphericalCap u c ∩ closedSphericalCap e tB) ∂μ`. -/
theorem integral_indicator_spherical_riesz_le_closedSphericalCap
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : sphere (0 : E) 1) (tA tB c : ℝ)
    (hmeasA : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tA) =
      TauCeti.Probability.uniformSphereMeasure E A)
    (hmeasB : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tB) =
      TauCeti.Probability.uniformSphereMeasure E B) :
    (∫ u in A, (TauCeti.Probability.uniformSphereMeasure E).real
        (closedSphericalCap (u : E) c ∩ B)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ u in closedSphericalCap (e : E) tA,
        (TauCeti.Probability.uniformSphereMeasure E).real
          (closedSphericalCap (u : E) c ∩ closedSphericalCap (e : E) tB)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hK_mono : Monotone ((Ici c).indicator (1 : ℝ → ℝ)) := fun a b hab ↦ by
    by_cases ha : c ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : c ≤ b <;> simp [ha, hb]
  rw [setIntegral_cap_inter_eq_rieszFunctional hA hB c,
    setIntegral_cap_inter_eq_rieszFunctional
      (isClosed_closedSphericalCap (e : E) tA).measurableSet
      (isClosed_closedSphericalCap (e : E) tB).measurableSet c]
  exact integral_indicator_mul_kernel_le_closedSphericalCap hA hB e tA tB hmeasA hmeasB hK_mono

/-- **Single-set Baernstein–Taylor Spherical Cap Convolution Inequality (real-valued form)**:
for any Borel-measurable set `T ⊆ sphere (0 : E) 1`, unit vector `e`, and `t, c : ℝ` with
`μ (closedSphericalCap e t) = μ T`, replacing `T` by `closedSphericalCap e t` never decreases
`∫ u in T, μ.real (closedSphericalCap u c ∩ T) ∂μ`. -/
theorem integral_uniformSphereMeasure_closedSphericalCap_inter_le
    {T : Set (sphere (0 : E) 1)} (hT : MeasurableSet T)
    (e : sphere (0 : E) 1) (t c : ℝ)
    (hmeas : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) t) =
      TauCeti.Probability.uniformSphereMeasure E T) :
    (∫ u in T, (TauCeti.Probability.uniformSphereMeasure E).real
        (closedSphericalCap (u : E) c ∩ T)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫ u in closedSphericalCap (e : E) t,
        (TauCeti.Probability.uniformSphereMeasure E).real
          (closedSphericalCap (u : E) c ∩ closedSphericalCap (e : E) t)
        ∂TauCeti.Probability.uniformSphereMeasure E :=
  integral_indicator_spherical_riesz_le_closedSphericalCap hT hT e t t c hmeas hmeas

/-- For any Borel-measurable subset `B ⊆ sphere (0 : E) 1` and threshold `c : ℝ`, the cap-overlap
measure function `u ↦ μ.real (closedSphericalCap u c ∩ B)` is Borel measurable on
`sphere (0 : E) 1`. -/
theorem measurable_uniformSphereMeasure_real_closedSphericalCap_inter
    {B : Set (sphere (0 : E) 1)} (hB : MeasurableSet B) (c : ℝ) :
    Measurable (fun u : sphere (0 : E) 1 ↦
      (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) c ∩ B)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hjoint : Measurable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ((Ici c).indicator (1 : ℝ → ℝ)) ⟪(p.1 : E), (p.2 : E)⟫_ℝ *
        B.indicator (1 : sphere (0 : E) 1 → ℝ) p.2) :=
    ((measurable_const.indicator measurableSet_Ici).comp
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)).measurable).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  have hfn_eq : (fun u : sphere (0 : E) 1 ↦ μ.real (closedSphericalCap (u : E) c ∩ B)) =
      fun u : sphere (0 : E) 1 ↦ ∫ y, ((Ici c).indicator (1 : ℝ → ℝ)) ⟪(u : E), (y : E)⟫_ℝ *
        B.indicator (1 : sphere (0 : E) 1 → ℝ) y ∂μ := by
    ext u
    have hpt : (fun y : sphere (0 : E) 1 ↦
        ((Ici c).indicator (1 : ℝ → ℝ)) ⟪(u : E), (y : E)⟫_ℝ *
          B.indicator (1 : sphere (0 : E) 1 → ℝ) y) =
        (closedSphericalCap (u : E) c ∩ B).indicator (1 : sphere (0 : E) 1 → ℝ) := by
      ext y
      have hcap : c ≤ ⟪(u : E), (y : E)⟫_ℝ ↔ y ∈ closedSphericalCap (u : E) c := by
        rw [mem_closedSphericalCap, real_inner_comm]
      by_cases hyc : c ≤ ⟪(u : E), (y : E)⟫_ℝ <;> by_cases hyB : y ∈ B <;>
        simp [hyc, hcap.mp, mt hcap.mpr, hyB]
    rw [hpt, integral_indicator_one
      ((isClosed_closedSphericalCap (u : E) c).measurableSet.inter hB)]
  rw [hfn_eq]
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

private lemma setLIntegral_cap_inter_eq_ofReal_setIntegral
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ) :
    (∫⁻ u in A, TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (u : E) c ∩ B)
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      ENNReal.ofReal
        (∫ u in A, (TauCeti.Probability.uniformSphereMeasure E).real
            (closedSphericalCap (u : E) c ∩ B)
          ∂TauCeti.Probability.uniformSphereMeasure E) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hmeas_fn := measurable_uniformSphereMeasure_real_closedSphericalCap_inter (E := E) hB c
  have hint : Integrable (fun u : sphere (0 : E) 1 ↦
      μ.real (closedSphericalCap (u : E) c ∩ B)) (μ.restrict A) :=
    Integrable.of_bound hmeas_fn.aestronglyMeasurable (μ.real univ)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) (measure_ne_top μ univ))
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  refine setLIntegral_congr_fun hA fun u _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- **Two-set Baernstein–Taylor Spherical Cap Convolution Inequality (`ℝ≥0∞` form)**. -/
theorem lintegral_closedSphericalCap_inter_le
    {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : sphere (0 : E) 1) (tA tB c : ℝ)
    (hmeasA : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tA) =
      TauCeti.Probability.uniformSphereMeasure E A)
    (hmeasB : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) tB) =
      TauCeti.Probability.uniformSphereMeasure E B) :
    (∫⁻ u in A, TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (u : E) c ∩ B)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫⁻ u in closedSphericalCap (e : E) tA,
        TauCeti.Probability.uniformSphereMeasure E
          (closedSphericalCap (u : E) c ∩ closedSphericalCap (e : E) tB)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [setLIntegral_cap_inter_eq_ofReal_setIntegral hA hB c,
    setLIntegral_cap_inter_eq_ofReal_setIntegral
      (isClosed_closedSphericalCap (e : E) tA).measurableSet
      (isClosed_closedSphericalCap (e : E) tB).measurableSet c]
  exact ENNReal.ofReal_le_ofReal
    (integral_indicator_spherical_riesz_le_closedSphericalCap hA hB e tA tB c hmeasA hmeasB)

/-- **Single-set Baernstein–Taylor Spherical Cap Convolution Inequality (`ℝ≥0∞` form)**. -/
theorem lintegral_uniformSphereMeasure_closedSphericalCap_inter_le
    {T : Set (sphere (0 : E) 1)} (hT : MeasurableSet T)
    (e : sphere (0 : E) 1) (t c : ℝ)
    (hmeas : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (e : E) t) =
      TauCeti.Probability.uniformSphereMeasure E T) :
    (∫⁻ u in T, TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (u : E) c ∩ T)
        ∂TauCeti.Probability.uniformSphereMeasure E) ≤
      ∫⁻ u in closedSphericalCap (e : E) t,
        TauCeti.Probability.uniformSphereMeasure E
          (closedSphericalCap (u : E) c ∩ closedSphericalCap (e : E) t)
        ∂TauCeti.Probability.uniformSphereMeasure E :=
  lintegral_closedSphericalCap_inter_le hT hT e t t c hmeas hmeas

end BaernsteinTaylor

end Metric
