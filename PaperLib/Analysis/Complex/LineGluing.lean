module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Morera Gluing Across Lines and Rays in the Complex Plane

This module establishes complex differentiability across real lines, rotated lines, and finite
families of rays emanating from the origin for continuous Banach-space-valued functions on open
subsets of `ℂ`.

## Main declarations

* `Complex.differentiableOn_of_differentiableOn_off_realLine`: Morera gluing across the real axis
  `{z : ℂ | z.im = 0}` on an open set `U`.
* `Complex.differentiableOn_of_differentiableOn_off_line`: Morera gluing across a rotated/translated
  line `{z : ℂ | ((z - z₀) * exp (-θ * I)).im = 0}`.
* `Complex.differentiable_of_differentiable_off_rays`: a continuous function on `ℂ` that is
  complex-differentiable away from finitely many rays through the origin is entire.
* `Complex.eq_const_of_differentiable_off_rays_tendsto_cocompact`: Liouville uniqueness for a
  continuous function holomorphic off finitely many rays through the origin with a limit at
  infinity.
-/

public section

namespace Complex

open Filter Metric Real Set Topology MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Rectangle boundary decomposition along `z.im = 0` -/

private def rectBox (a b c d : ℝ) : Set ℂ :=
  {u : ℂ | u.re ∈ [[a, b]] ∧ u.im ∈ [[c, d]]}

private lemma rectangle_eq_rectBox (z w : ℂ) :
    Rectangle z w = rectBox z.re w.re z.im w.im := by
  ext u
  rfl

private lemma rectBox_eq_rectangle (a b c d : ℝ) :
    rectBox a b c d = Rectangle (a + c * I) (b + d * I) := by
  rw [rectangle_eq_rectBox]
  simp [rectBox]

private lemma rectBox_subset_upper {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    rectBox a b c d ⊆ {u : ℂ | u.im ≠ 0} := by
  intro u hu him
  rcases mem_uIcc.mp hu.2 with h | h <;> linarith [h.1]

private lemma rectBox_subset_lower {a b c d : ℝ} (hc : c < 0) (hd : d < 0) :
    rectBox a b c d ⊆ {u : ℂ | u.im ≠ 0} := by
  intro u hu him
  rcases mem_uIcc.mp hu.2 with h | h <;> linarith [h.2]

private lemma rectBox_sub_upper_subset {a b c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    rectBox a b c d ⊆ rectBox a b 0 d := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  have h2 := hu.2
  rw [uIcc_of_le hcd] at h2
  rw [uIcc_of_le (hc.trans hcd)]
  exact ⟨hc.trans h2.1, h2.2⟩

private lemma rectBox_sub_lower_subset {a b c d : ℝ} (hcd : c ≤ d) (hd : d ≤ 0) :
    rectBox a b c d ⊆ rectBox a b c 0 := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  have h2 := hu.2
  rw [uIcc_of_le hcd] at h2
  rw [uIcc_of_le (hcd.trans hd)]
  exact ⟨h2.1, h2.2.trans hd⟩

private lemma mem_rectBox {a b c d x y : ℝ} (hx : x ∈ [[a, b]]) (hy : y ∈ [[c, d]]) :
    (x : ℂ) + (y : ℂ) * I ∈ rectBox a b c d := by
  refine ⟨?_, ?_⟩
  · simpa using hx
  · simpa using hy

private lemma continuous_horiz_line (y : ℝ) : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
  continuous_ofReal.add continuous_const

private lemma continuous_vert_line (x : ℝ) : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

private lemma tendsto_horiz_integral_of_continuousOn {f : ℂ → E} {a b d : ℝ} (hd : 0 < d)
    (hcont : ContinuousOn f (rectBox a b 0 d)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ in a..b, f (x + ε * I)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ in a..b, f (x + (0 : ℝ) * I))) := by
  have himg : rectBox a b 0 d =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' ([[a, b]] ×ˢ [[(0 : ℝ), d]]) := by
    ext z
    simp only [rectBox, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨z.re, z.im, ⟨hx, hy⟩, ?_⟩
      exact re_add_im z
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      simpa using ⟨hx, hy⟩
  have hcompR : IsCompact (rectBox a b 0 d) := by
    rw [himg]
    exact (isCompact_uIcc.prod isCompact_uIcc).image
      (continuous_ofReal.comp continuous_fst |>.add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  obtain ⟨M, hM⟩ := hcompR.exists_bound_of_continuousOn hcont
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
    have hy : ε ∈ [[(0 : ℝ), d]] := by
      rw [uIcc_of_le hd.le]
      exact ⟨hε.1.le, hε.2.le⟩
    exact ((hcont.comp (continuous_horiz_line ε).continuousOn fun x hx ↦
      mem_rectBox hx hy).mono uIoc_subset_uIcc).aestronglyMeasurable
      (measurableSet_uIoc : MeasurableSet (Ι a b))
  · filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
    have hy : ε ∈ [[(0 : ℝ), d]] := by
      rw [uIcc_of_le hd.le]
      exact ⟨hε.1.le, hε.2.le⟩
    exact Filter.Eventually.of_forall fun x hx ↦
      hM _ (mem_rectBox (uIoc_subset_uIcc hx) hy)
  · refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hmem0 : (x : ℂ) + (0 : ℝ) * I ∈ rectBox a b 0 d :=
      mem_rectBox (uIoc_subset_uIcc hx) left_mem_uIcc
    have hc := hcont.continuousWithinAt hmem0
    have hmap : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * I) (𝓝[>] 0)
        (𝓝[(rectBox a b 0 d)] ((x : ℂ) + (0 : ℝ) * I)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_vert_line x).tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
      refine mem_rectBox (uIoc_subset_uIcc hx) ?_
      rw [uIcc_of_le hd.le]
      exact ⟨hε.1.le, hε.2.le⟩
    exact hc.tendsto.comp hmap

private lemma tendsto_horiz_integral_lower_of_continuousOn {f : ℂ → E} {a b c : ℝ} (hc : c < 0)
    (hcont : ContinuousOn f (rectBox a b c 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ in a..b, f (x + ε * I)) (𝓝[<] 0)
      (𝓝 (∫ x : ℝ in a..b, f (x + (0 : ℝ) * I))) := by
  let g : ℂ → E := fun z ↦ f (starRingEnd ℂ z)
  have hg_cont : ContinuousOn g (rectBox a b 0 (-c)) := by
    refine hcont.comp continuous_conj.continuousOn fun u hu ↦ ?_
    refine ⟨by simpa using hu.1, ?_⟩
    have h2 := hu.2
    rw [uIcc_of_le (Left.nonneg_neg_iff.mpr hc.le)] at h2
    rw [uIcc_of_le hc.le, conj_im]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have hlim := tendsto_horiz_integral_of_continuousOn (neg_pos.mpr hc) hg_cont
  have hcomp : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
    exact neg_pos.mpr hε
  convert hlim.comp hcomp using 2 with ε
  · simp [g, conj_ofReal]
  · simp [g, conj_ofReal]

private lemma tendsto_upper_vert_primitive {g : ℝ → E} {d : ℝ} (hd : 0 < d)
    (hg : ContinuousOn g [[(0 : ℝ), d]]) :
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ in ε..d, g y) (𝓝[>] 0) (𝓝 (∫ y : ℝ in (0 : ℝ)..d, g y)) := by
  have hg' : ContinuousOn g [[d, (0 : ℝ)]] := by rwa [uIcc_comm]
  have hc := intervalIntegral.continuousOn_primitive_interval (hg'.integrableOn_uIcc (μ := volume))
  have hsub : Ioo (0 : ℝ) d ⊆ [[d, (0 : ℝ)]] := fun ε hε ↦ by
    rw [uIcc_of_ge hd.le]
    exact ⟨le_of_lt hε.1, le_of_lt hε.2⟩
  have ht : Tendsto (fun ε : ℝ ↦ ∫ y : ℝ in d..ε, g y) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ in d..(0 : ℝ), g y)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hd]
    exact (hc.continuousWithinAt (right_mem_uIcc : (0 : ℝ) ∈ [[d, (0 : ℝ)]])).mono_left
      (nhdsWithin_mono 0 hsub)
  have ht' : Tendsto (fun ε : ℝ ↦ ∫ y : ℝ in ε..d, g y) (𝓝[>] 0)
      (𝓝 (- ∫ y : ℝ in d..(0 : ℝ), g y)) := by
    refine ht.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [intervalIntegral.integral_symm, neg_neg]
  rwa [← intervalIntegral.integral_symm] at ht'

private lemma tendsto_lower_vert_primitive {g : ℝ → E} {c : ℝ} (hc : c < 0)
    (hg : ContinuousOn g [[c, (0 : ℝ)]]) :
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ in c..ε, g y) (𝓝[<] 0) (𝓝 (∫ y : ℝ in c..(0 : ℝ), g y)) := by
  have hcont :=
    intervalIntegral.continuousOn_primitive_interval (hg.integrableOn_uIcc (μ := volume))
  have hsub : Ioo c 0 ⊆ [[c, (0 : ℝ)]] := fun ε hε ↦ by
    rw [uIcc_of_le hc.le]
    exact ⟨le_of_lt hε.1, le_of_lt hε.2⟩
  rw [← nhdsWithin_Ioo_eq_nhdsLT hc]
  exact (hcont.continuousWithinAt (right_mem_uIcc : (0 : ℝ) ∈ [[c, (0 : ℝ)]])).mono_left
    (nhdsWithin_mono 0 hsub)

private lemma wedge_sum_zero_upper {f : ℂ → E} {U : Set ℂ}
    (hcont : ContinuousOn f U) (hdiff : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0})
    {a b d : ℝ} (hd : 0 < d) (hrect : rectBox a b 0 d ⊆ U) :
    wedgeIntegral (a + (0 : ℝ) * I) (b + d * I) f +
      wedgeIntegral (b + d * I) (a + (0 : ℝ) * I) f = 0 := by
  have hcontR : ContinuousOn f (rectBox a b 0 d) := hcont.mono hrect
  have hlim1 := tendsto_horiz_integral_of_continuousOn (a := a) (b := b) hd hcontR
  have hv1 : ContinuousOn (fun y : ℝ ↦ f (b + y * I)) [[(0 : ℝ), d]] :=
    hcontR.comp (continuous_vert_line b).continuousOn fun y hy ↦ mem_rectBox right_mem_uIcc hy
  have hv2 : ContinuousOn (fun y : ℝ ↦ f (a + y * I)) [[(0 : ℝ), d]] :=
    hcontR.comp (continuous_vert_line a).continuousOn fun y hy ↦ mem_rectBox left_mem_uIcc hy
  have hlim2 := tendsto_upper_vert_primitive hd hv1
  have hlim3 := tendsto_upper_vert_primitive hd hv2
  have hc1 := tendsto_const_nhds (x := ∫ x : ℝ in a..b, f (x + d * I)) (f := 𝓝[>] (0 : ℝ))
  have ht := ((hlim1.sub hc1).add (hlim2.const_smul I)).sub (hlim3.const_smul I)
  have hev : (fun ε : ℝ ↦
      ((∫ x : ℝ in a..b, f (x + ε * I)) - (∫ x : ℝ in a..b, f (x + d * I))) +
      I • (∫ y : ℝ in ε..d, f (b + y * I)) - I • (∫ y : ℝ in ε..d, f (a + y * I))) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : E) := by
    filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
    have hsub : rectBox a b ε d ⊆ {z ∈ U | z.im ≠ 0} :=
      fun u hu ↦ ⟨hrect (rectBox_sub_upper_subset hε.1.le hε.2.le hu),
        rectBox_subset_upper hε.1 hd hu⟩
    rw [rectBox_eq_rectangle] at hsub
    have hcons := (hdiff.mono hsub).isConservativeOn (a + ε * I) (b + d * I) Subset.rfl
    have heq := wedgeIntegral_add_wedgeIntegral_eq (a + ε * I) (b + d * I) f
    rw [hcons, neg_add_cancel] at heq
    simpa using heq.symm
  have hzero : ((∫ x : ℝ in a..b, f (x + (0 : ℝ) * I)) - (∫ x : ℝ in a..b, f (x + d * I))) +
      I • (∫ y : ℝ in (0 : ℝ)..d, f (b + y * I)) -
      I • (∫ y : ℝ in (0 : ℝ)..d, f (a + y * I)) = 0 :=
    tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  simpa using hzero

private lemma wedge_sum_zero_lower {f : ℂ → E} {U : Set ℂ}
    (hcont : ContinuousOn f U) (hdiff : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0})
    {a b c : ℝ} (hc : c < 0) (hrect : rectBox a b c 0 ⊆ U) :
    wedgeIntegral (a + c * I) (b + (0 : ℝ) * I) f +
      wedgeIntegral (b + (0 : ℝ) * I) (a + c * I) f = 0 := by
  have hcontR : ContinuousOn f (rectBox a b c 0) := hcont.mono hrect
  have hlim1 := tendsto_horiz_integral_lower_of_continuousOn (a := a) (b := b) hc hcontR
  have hv1 : ContinuousOn (fun y : ℝ ↦ f (b + y * I)) [[c, (0 : ℝ)]] :=
    hcontR.comp (continuous_vert_line b).continuousOn fun y hy ↦ mem_rectBox right_mem_uIcc hy
  have hv2 : ContinuousOn (fun y : ℝ ↦ f (a + y * I)) [[c, (0 : ℝ)]] :=
    hcontR.comp (continuous_vert_line a).continuousOn fun y hy ↦ mem_rectBox left_mem_uIcc hy
  have hlim2 := tendsto_lower_vert_primitive hc hv1
  have hlim3 := tendsto_lower_vert_primitive hc hv2
  have hc1 := tendsto_const_nhds (x := ∫ x : ℝ in a..b, f (x + c * I)) (f := 𝓝[<] (0 : ℝ))
  have ht := ((hc1.sub hlim1).add (hlim2.const_smul I)).sub (hlim3.const_smul I)
  have hev : (fun ε : ℝ ↦
      ((∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + ε * I))) +
      I • (∫ y : ℝ in c..ε, f (b + y * I)) - I • (∫ y : ℝ in c..ε, f (a + y * I))) =ᶠ[𝓝[<] 0]
      fun _ ↦ (0 : E) := by
    filter_upwards [Ioo_mem_nhdsLT hc] with ε hε
    have hsub : rectBox a b c ε ⊆ {z ∈ U | z.im ≠ 0} :=
      fun u hu ↦ ⟨hrect (rectBox_sub_lower_subset hε.1.le hε.2.le hu),
        rectBox_subset_lower hc hε.2 hu⟩
    rw [rectBox_eq_rectangle] at hsub
    have hcons := (hdiff.mono hsub).isConservativeOn (a + c * I) (b + ε * I) Subset.rfl
    have heq := wedgeIntegral_add_wedgeIntegral_eq (a + c * I) (b + ε * I) f
    rw [hcons, neg_add_cancel] at heq
    simpa using heq.symm
  have hzero : ((∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + (0 : ℝ) * I))) +
      I • (∫ y : ℝ in c..(0 : ℝ), f (b + y * I)) -
      I • (∫ y : ℝ in c..(0 : ℝ), f (a + y * I)) = 0 :=
    tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  simpa using hzero

private lemma wedge_sum_zero_of_le {f : ℂ → E} {U : Set ℂ}
    (hcont : ContinuousOn f U) (hdiff : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0})
    {a b c d : ℝ} (hcd : c ≤ d) (hrect : rectBox a b c d ⊆ U) :
    wedgeIntegral (a + (c : ℂ) * I) (b + (d : ℂ) * I) f +
      wedgeIntegral (b + (d : ℂ) * I) (a + (c : ℂ) * I) f = 0 := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp [wedgeIntegral_add_wedgeIntegral_eq]
  rcases lt_trichotomy 0 c with hcpos | rfl | hcneg
  · have hsub : rectBox a b c d ⊆ {z ∈ U | z.im ≠ 0} :=
      fun u hu ↦ ⟨hrect hu, rectBox_subset_upper hcpos (hcpos.trans hlt) hu⟩
    rw [rectBox_eq_rectangle] at hsub
    have hcons := (hdiff.mono hsub).isConservativeOn (a + (c : ℂ) * I) (b + (d : ℂ) * I) Subset.rfl
    rw [hcons, neg_add_cancel]
  · exact wedge_sum_zero_upper hcont hdiff hlt hrect
  · rcases lt_trichotomy 0 d with hdpos | rfl | hdneg
    · have hlow : rectBox a b c 0 ⊆ U := by
        intro u hu
        apply hrect
        refine ⟨hu.1, ?_⟩
        have h2 := hu.2
        rw [uIcc_of_le hcneg.le] at h2
        rw [uIcc_of_le hcd]
        exact ⟨h2.1, h2.2.trans hdpos.le⟩
      have hup : rectBox a b 0 d ⊆ U := by
        intro u hu
        apply hrect
        refine ⟨hu.1, ?_⟩
        have h2 := hu.2
        rw [uIcc_of_le hdpos.le] at h2
        rw [uIcc_of_le hcd]
        exact ⟨hcneg.le.trans h2.1, h2.2⟩
      have h1 := wedge_sum_zero_lower hcont hdiff hcneg hlow
      have h2 := wedge_sum_zero_upper hcont hdiff hdpos hup
      have hcontR : ContinuousOn f (rectBox a b c d) := hcont.mono hrect
      have hivb : IntervalIntegrable (fun y : ℝ ↦ f (b + y * I)) volume c d :=
        (hcontR.comp (continuous_vert_line b).continuousOn fun y hy ↦
          mem_rectBox right_mem_uIcc hy).intervalIntegrable
      have hiva : IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) volume c d :=
        (hcontR.comp (continuous_vert_line a).continuousOn fun y hy ↦
          mem_rectBox left_mem_uIcc hy).intervalIntegrable
      have h0mem : (0 : ℝ) ∈ [[c, d]] := by
        rw [uIcc_of_le hcd]
        exact ⟨hcneg.le, hdpos.le⟩
      have hsb := intervalIntegral.integral_add_adjacent_intervals
        (hivb.mono_set (uIcc_subset_uIcc_left h0mem))
        (hivb.mono_set (uIcc_subset_uIcc_right h0mem))
      have hsa := intervalIntegral.integral_add_adjacent_intervals
        (hiva.mono_set (uIcc_subset_uIcc_left h0mem))
        (hiva.mono_set (uIcc_subset_uIcc_right h0mem))
      rw [wedgeIntegral_add_wedgeIntegral_eq] at h1 h2 ⊢
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h1 h2 ⊢
      rw [← hsb, ← hsa, smul_add, smul_add]
      calc
        (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
            (I • (∫ y : ℝ in c..0, f (b + y * I)) + I • (∫ y : ℝ in 0..d, f (b + y * I))) -
            (I • (∫ y : ℝ in c..0, f (a + y * I)) + I • (∫ y : ℝ in 0..d, f (a + y * I)))
          = ((∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + (0 : ℝ) * I)) +
              I • (∫ y : ℝ in c..0, f (b + y * I)) - I • (∫ y : ℝ in c..0, f (a + y * I))) +
            ((∫ x : ℝ in a..b, f (x + (0 : ℝ) * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
              I • (∫ y : ℝ in 0..d, f (b + y * I)) - I • (∫ y : ℝ in 0..d, f (a + y * I))) := by
          abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    · exact wedge_sum_zero_lower hcont hdiff hcneg hrect
    · have hsub : rectBox a b c d ⊆ {z ∈ U | z.im ≠ 0} :=
        fun u hu ↦ ⟨hrect hu, rectBox_subset_lower hcneg hdneg hu⟩
      rw [rectBox_eq_rectangle] at hsub
      have hcons :=
        (hdiff.mono hsub).isConservativeOn (a + (c : ℂ) * I) (b + (d : ℂ) * I) Subset.rfl
      rw [hcons, neg_add_cancel]

private lemma isConservativeOn_of_differentiableOn_off_realLine {f : ℂ → E} {U : Set ℂ}
    (hcont : ContinuousOn f U) (hdiff : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0}) :
    IsConservativeOn f U := by
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg]
  have hz : (z.re : ℂ) + (z.im : ℂ) * I = z := re_add_im z
  have hw : (w.re : ℂ) + (w.im : ℂ) * I = w := re_add_im w
  rw [rectangle_eq_rectBox] at hrect
  rcases le_total z.im w.im with him | him
  · rw [← hz, ← hw]
    exact wedge_sum_zero_of_le hcont hdiff him hrect
  · rw [add_comm, ← hz, ← hw]
    have hrect' : rectBox w.re z.re w.im z.im ⊆ U := by
      intro u hu
      apply hrect
      refine ⟨?_, ?_⟩
      · simpa [uIcc_comm] using hu.1
      · simpa [uIcc_comm] using hu.2
    exact wedge_sum_zero_of_le hcont hdiff him hrect'

variable [CompleteSpace E]

/-! ### Gluing across the real axis, arbitrary lines, and finite families of rays -/

/-- **Morera gluing across the real axis.** A continuous function on an open subset `U ⊆ ℂ`
that is complex-differentiable on `{z ∈ U | z.im ≠ 0}` is complex-differentiable on all of `U`. -/
theorem differentiableOn_of_differentiableOn_off_realLine {f : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hdiff : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0}) :
    DifferentiableOn ℂ f U :=
  (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
    ⟨isConservativeOn_of_differentiableOn_off_realLine hcont hdiff, hcont⟩

/-- **Morera gluing across a rotated and translated line.** A continuous function on an open
subset `U ⊆ ℂ` that is complex-differentiable away from the line through `z₀` in direction
`exp (θ * I)` is complex-differentiable on all of `U`. -/
theorem differentiableOn_of_differentiableOn_off_line {f : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (z₀ : ℂ) (θ : ℝ) (hcont : ContinuousOn f U)
    (hdiff : DifferentiableOn ℂ f {z ∈ U | ((z - z₀) * exp (-((θ : ℂ) * I))).im ≠ 0}) :
    DifferentiableOn ℂ f U := by
  let rot : ℂ := exp ((θ : ℂ) * I)
  let rotInv : ℂ := exp (-((θ : ℂ) * I))
  have hrot_mul : rot * rotInv = 1 := by simp [rot, rotInv, ← exp_add]
  have hrotInv_mul : rotInv * rot = 1 := by simp [rot, rotInv, ← exp_add]
  let φ : ℂ → ℂ := fun w ↦ z₀ + rot * w
  let ψ : ℂ → ℂ := fun z ↦ (z - z₀) * rotInv
  have hφψ : ∀ z, φ (ψ z) = z := fun z ↦ by
    simp only [φ, ψ]
    calc
      z₀ + rot * ((z - z₀) * rotInv) = z₀ + (rot * rotInv) * (z - z₀) := by ring
      _ = z := by rw [hrot_mul, one_mul, add_sub_cancel]
  have hψφ : ∀ w, ψ (φ w) = w := fun w ↦ by
    simp only [φ, ψ, add_sub_cancel_left]
    calc
      rot * w * rotInv = (rotInv * rot) * w := by ring
      _ = w := by rw [hrotInv_mul, one_mul]
  let V : Set ℂ := φ ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hcont' : ContinuousOn (f ∘ φ) V :=
    hcont.comp (by fun_prop) fun w hw ↦ hw
  have hdiff' : DifferentiableOn ℂ (f ∘ φ) {w ∈ V | w.im ≠ 0} := by
    refine hdiff.comp (by fun_prop) fun w hw ↦ ?_
    refine ⟨hw.1, ?_⟩
    have hw2 : w.im ≠ 0 := hw.2
    have hrew : (φ w - z₀) * exp (-((θ : ℂ) * I)) = w := hψφ w
    simpa [hrew] using hw2
  have hglued := differentiableOn_of_differentiableOn_off_realLine hV hcont' hdiff'
  have hcomp : DifferentiableOn ℂ ((f ∘ φ) ∘ ψ) U :=
    hglued.comp (by fun_prop) fun z hz ↦ by
      change φ (ψ z) ∈ U
      rwa [hφψ z]
  exact hcomp.congr fun z _ ↦ by simp [hφψ z]

private def rayLine (θ : ℝ) : Set ℂ :=
  {z : ℂ | (z * exp (-((θ : ℂ) * I))).im = 0}

private lemma isClosed_rayLine (θ : ℝ) : IsClosed (rayLine θ) :=
  isClosed_singleton.preimage (by fun_prop)

private lemma mem_rayLine_of_polar (θ r : ℝ) :
    (r : ℂ) * exp ((θ : ℂ) * I) ∈ rayLine θ := by
  simp only [rayLine, mem_ofPred_eq]
  have hmul : (r : ℂ) * exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = (r : ℂ) := by
    calc
      (r : ℂ) * exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I))
        = (r : ℂ) * (exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I))) := by ring
      _ = (r : ℂ) * exp 0 := by rw [← exp_add, add_neg_cancel]
      _ = (r : ℂ) := by simp
  rw [hmul, ofReal_im]

private lemma rayLine_eq_of_mem_ne_zero {θ₁ θ₂ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h1 : z ∈ rayLine θ₁) (h2 : z ∈ rayLine θ₂) :
    rayLine θ₁ = rayLine θ₂ := by
  simp only [rayLine, mem_ofPred_eq] at h1 h2
  have hmul : exp (-((θ₂ : ℂ) * I)) =
      exp ((θ₁ - θ₂ : ℝ) * I) * exp (-((θ₁ : ℂ) * I)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hsin : Real.sin (θ₁ - θ₂) = 0 := by
    have hz1 : z * exp (-((θ₁ : ℂ) * I)) ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
    have hre_ne : (z * exp (-((θ₁ : ℂ) * I))).re ≠ 0 := by
      intro hre
      apply hz1
      exact Complex.ext hre h1
    have h2' : (exp ((θ₁ - θ₂ : ℝ) * I) * (z * exp (-((θ₁ : ℂ) * I)))).im = 0 := by
      convert h2 using 2
      rw [hmul]
      ring
    rw [mul_im, h1, mul_zero, zero_add, exp_ofReal_mul_I_im] at h2'
    exact (mul_eq_zero.mp h2').resolve_right hre_ne
  ext w
  simp only [rayLine, mem_ofPred_eq]
  have hw2 : w * exp (-((θ₂ : ℂ) * I)) =
      exp ((θ₁ - θ₂ : ℝ) * I) * (w * exp (-((θ₁ : ℂ) * I))) := by
    rw [hmul]
    ring
  have hcos : Real.cos (θ₁ - θ₂) ≠ 0 := by
    intro hc
    have h1' := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
    rw [hsin, hc] at h1'
    norm_num at h1'
  have him2 : (w * exp (-((θ₂ : ℂ) * I))).im =
      Real.cos (θ₁ - θ₂) * (w * exp (-((θ₁ : ℂ) * I))).im := by
    rw [hw2, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hsin, zero_mul, add_zero]
  rw [him2, mul_eq_zero, or_iff_right hcos]

/-- **Entirety from holomorphy off finitely many lines through the origin.** A continuous
function `f : ℂ → E` that is complex-differentiable on the complement of finitely many lines
`{(r : ℂ) * exp ((θ k : ℂ) * I) | r : ℝ}` is complex-differentiable on all of `ℂ`. -/
theorem differentiable_of_differentiable_off_rays {m : ℕ} (θ : Fin m → ℝ) {f : ℂ → E}
    (hcont : Continuous f)
    (hdiff : DifferentiableOn ℂ f
      (univ \ ⋃ k : Fin m, {(r : ℂ) * exp ((θ k : ℂ) * I) | r : ℝ})) :
    Differentiable ℂ f := by
  classical
  have hdiff_ne : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z := by
    intro z hz
    let bad : Finset (Fin m) := Finset.univ.filter fun k ↦ z ∉ rayLine (θ k)
    have hdist_pos : ∀ k ∈ bad, 0 < Metric.infDist z (rayLine (θ k)) := by
      intro k hk
      have hk' : z ∉ rayLine (θ k) := (Finset.mem_filter.mp hk).2
      rw [← (isClosed_rayLine (θ k)).notMem_iff_infDist_pos ⟨0, by simp [rayLine]⟩]
      exact hk'
    let r₁ : ℝ := if hbad : bad.Nonempty then bad.inf' hbad fun k ↦ Metric.infDist z (rayLine (θ k))
      else 1
    have hr₁ : 0 < r₁ := by
      dsimp only [r₁]
      split_ifs with hbad
      · rw [Finset.lt_inf'_iff]
        exact fun k hk ↦ hdist_pos k hk
      · exact zero_lt_one
    let r : ℝ := min (‖z‖ / 2) r₁
    have hr : 0 < r := lt_min (half_pos (norm_pos_iff.mpr hz)) hr₁
    have havoid : ∀ k ∈ bad, Disjoint (ball z r) (rayLine (θ k)) := by
      intro k hk
      rw [Set.disjoint_left]
      intro w hw hwL
      have h1 : Metric.infDist z (rayLine (θ k)) ≤ dist z w :=
        Metric.infDist_le_dist_of_mem hwL
      have h2 : dist w z < r := mem_ball.mp hw
      have h3 : r ≤ r₁ := min_le_right _ _
      have h4 : r₁ ≤ Metric.infDist z (rayLine (θ k)) := by
        dsimp only [r₁]
        split_ifs with hbad
        · exact Finset.inf'_le _ hk
        · exact absurd ⟨k, hk⟩ hbad
      rw [dist_comm] at h2
      linarith
    by_cases hex : ∃ k₀ : Fin m, z ∈ rayLine (θ k₀)
    · obtain ⟨k₀, hk₀⟩ := hex
      have hdiffU : DifferentiableOn ℂ f
          {w ∈ ball z r | ((w - 0) * exp (-((θ k₀ : ℂ) * I))).im ≠ 0} := by
        refine hdiff.mono fun w hw ↦ ⟨mem_univ w, ?_⟩
        simp only [mem_iUnion, mem_ofPred_eq, not_exists]
        intro k t ht
        by_cases hk : k ∈ bad
        · exact Set.disjoint_left.mp (havoid k hk) hw.1 (ht ▸ mem_rayLine_of_polar (θ k) t)
        · have hk' : z ∈ rayLine (θ k) := by
            by_contra hnot
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
          have heq := rayLine_eq_of_mem_ne_zero hz hk' hk₀
          have hwL : w ∈ rayLine (θ k₀) := heq ▸ (ht ▸ mem_rayLine_of_polar (θ k) t)
          have hw2 := hw.2
          simp only [sub_zero, rayLine, mem_ofPred_eq] at hwL hw2
          exact hw2 hwL
      have hglued := differentiableOn_of_differentiableOn_off_line isOpen_ball 0 (θ k₀)
        hcont.continuousOn hdiffU
      exact hglued.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    · push Not at hex
      have hdiffU : DifferentiableOn ℂ f (ball z r) := by
        refine hdiff.mono fun w hw ↦ ⟨mem_univ w, ?_⟩
        simp only [mem_iUnion, mem_ofPred_eq, not_exists]
        intro k t ht
        have hk : k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hex k⟩
        exact Set.disjoint_left.mp (havoid k hk) hw (ht ▸ mem_rayLine_of_polar (θ k) t)
      exact hdiffU.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hpunc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hdiff_ne w hw
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunc
      hcont.continuousAt).differentiableAt
  · exact hdiff_ne z hz

/-- **Liouville uniqueness for functions holomorphic off finitely many rays.** A continuous
function `f : ℂ → E` that is complex-differentiable off finitely many rays through the origin
and tends to `c` along `Filter.cocompact ℂ` is identically equal to `c`. -/
theorem eq_const_of_differentiable_off_rays_tendsto_cocompact {m : ℕ} (θ : Fin m → ℝ)
    {f : ℂ → E} {c : E} (hcont : Continuous f)
    (hdiff : DifferentiableOn ℂ f
      (univ \ ⋃ k : Fin m, {(r : ℂ) * exp ((θ k : ℂ) * I) | r : ℝ}))
    (htend : Tendsto f (cocompact ℂ) (𝓝 c)) :
    f = Function.const ℂ c :=
  (differentiable_of_differentiable_off_rays θ hcont hdiff).eq_const_of_tendsto_cocompact htend

/-! ### Non-vacuity witness -/

private theorem differentiableOn_off_realLine_id_witness :
    DifferentiableOn ℂ (fun z : ℂ ↦ z) Set.univ :=
  differentiableOn_of_differentiableOn_off_realLine isOpen_univ continuous_id.continuousOn
    (differentiable_id.differentiableOn.mono fun _ _ ↦ mem_univ _)

end Complex
