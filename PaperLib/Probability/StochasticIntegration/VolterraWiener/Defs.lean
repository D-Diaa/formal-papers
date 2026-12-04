module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic $L^2(P)$ Wiener Volterra Convolution and Gaussian Laws

For a real pre-Brownian motion `W : ℝ≥0 → Ω → ℝ` under `P`, a finite horizon `T : ℝ≥0`, and a
square-integrable kernel `K` on `(0, T]`, this module defines the shifted Volterra kernel classes
`IsPreBrownianReal.volterraKernelLp : Lp ℝ 2 (timeMeasure T)` and the deterministic `L²(P)` Wiener
Volterra convolution `IsPreBrownianReal.volterraWienerL2`, and establishes exact variance and
increment-variance identities, centered Gaussian marginal and increment laws, and mean-square
$C^1(\mathbb{R})$ integration by parts.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.memLp_volterraKernel`,
  `ProbabilityTheory.IsPreBrownianReal.volterraKernelLp`,
  `ProbabilityTheory.IsPreBrownianReal.volterraKernelLp_def`,
  `ProbabilityTheory.IsPreBrownianReal.coeFn_volterraKernelLp`,
  `ProbabilityTheory.IsPreBrownianReal.volterraKernelLp_zero`,
  `ProbabilityTheory.IsPreBrownianReal.norm_volterraKernelLp_sq`,
  `ProbabilityTheory.IsPreBrownianReal.norm_volterraKernelLp_sub_sq`,
  `ProbabilityTheory.IsPreBrownianReal.norm_volterraKernelLp_sub_le`: `L²(timeMeasure T)`
  Volterra kernel classes `s ↦ 1_{s ≤ t} K(t - s)` and their isometric norm identities.
* `ProbabilityTheory.IsPreBrownianReal.volterraWienerL2`,
  `ProbabilityTheory.IsPreBrownianReal.volterraWienerL2_def`,
  `ProbabilityTheory.IsPreBrownianReal.volterraWienerL2_zero`,
  `ProbabilityTheory.IsPreBrownianReal.norm_volterraWienerL2_sq`,
  `ProbabilityTheory.IsPreBrownianReal.integral_volterraWienerL2_eq_zero`,
  `ProbabilityTheory.IsPreBrownianReal.norm_volterraWienerL2_sub_sq`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_volterraWienerL2`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_volterraWienerL2_sub`,
  `ProbabilityTheory.IsPreBrownianReal.volterraWienerL2_contDiff_eq`: `L²(P)` Wiener Volterra
  convolution, centered Gaussian marginal and increment laws, and mean-square `C¹` integration by
  parts.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Helper lemmas on `timeMeasure` -/

section Helpers

private lemma timeMeasure_restrict_Iic {T t : ℝ≥0} (ht : t ≤ T) :
    (timeMeasure T).restrict (Iic t) = timeMeasure t := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    min_eq_right ht, ← timeMeasure_def]

private lemma ae_imp_of_ae_timeMeasure_le {t T : ℝ≥0} (ht : t ≤ T) {p : ℝ≥0 → Prop}
    (hp : ∀ᵐ s ∂timeMeasure t, p s) :
    ∀ᵐ s ∂timeMeasure T, s ≤ t → p s := by
  rw [← timeMeasure_restrict_Iic ht] at hp
  exact (ae_restrict_iff' measurableSet_Iic).mp hp

private lemma map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma map_sub_left_timeMeasure (t : ℝ≥0) :
    (timeMeasure t).map (fun s : ℝ≥0 ↦ (t : ℝ) - s) = volume.restrict (Ioc (0 : ℝ) t) := by
  let ψ : ℝ → ℝ := fun u ↦ (t : ℝ) - u
  have hcomp : (fun s : ℝ≥0 ↦ (t : ℝ) - s) = ψ ∘ ((↑) : ℝ≥0 → ℝ) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) NNReal.continuous_coe.measurable,
    map_coe_timeMeasure t]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (measurable_const_sub _ hs),
    ← restrict_Ico_eq_restrict_Ioc, Measure.restrict_apply hs]
  have hpre : ψ ⁻¹' s ∩ Ioc (0 : ℝ) t = ψ ⁻¹' (s ∩ Ico (0 : ℝ) t) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico, ψ]
    constructor
    · rintro ⟨hu, h0, hut⟩
      exact ⟨hu, sub_nonneg.mpr hut, sub_lt_self _ h0⟩
    · rintro ⟨hu, h0, hut⟩
      exact ⟨hu, by linarith, by linarith⟩
  rw [hpre, (volume.measurePreserving_sub_left (t : ℝ)).measure_preimage
    (hs.inter measurableSet_Ico).nullMeasurableSet]

private lemma integral_timeMeasure_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (f : ℝ → E) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hmap := map_coe_timeMeasure T
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · have hmeas : AEStronglyMeasurable f ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) :=
      hmap ▸ hint.aestronglyMeasurable
    have hmap_int := integral_map (φ := ((↑) : ℝ≥0 → ℝ))
      NNReal.continuous_coe.measurable.aemeasurable hmeas
    rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap, hmap_int]
  · have hnot_map : ¬ Integrable f ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := hmap ▸ hint
    have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hnot_map (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

end Helpers

/-! ### `L²(P)` Wiener Volterra convolution (`volterraKernelLp` and `volterraWienerL2`) -/

namespace IsPreBrownianReal

section VolterraL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The shifted Volterra kernel `s ↦ if (s : ℝ) ≤ t then K (t - s) else 0` belongs to
`MemLp · 2 (timeMeasure T)` for every `t ≤ T`. -/
theorem memLp_volterraKernel {T : ℝ≥0} {K : ℝ → ℝ}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0) 2 (timeMeasure T) := by
  have hmap : (timeMeasure t).map (fun s : ℝ≥0 ↦ (t : ℝ) - s) =
      volume.restrict (Ioc 0 (t : ℝ)) := map_sub_left_timeMeasure t
  have hK_t : MemLp K 2 ((timeMeasure t).map (fun s : ℝ≥0 ↦ (t : ℝ) - s)) := by
    rw [hmap]
    exact hK.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right (by exact_mod_cast ht)) le_rfl)
  have hpull : MemLp (fun s : ℝ≥0 ↦ K ((t : ℝ) - s)) 2 (timeMeasure t) :=
    (memLp_map_measure_iff hK_t.aestronglyMeasurable (by fun_prop)).mp hK_t
  have hind : MemLp ((Iic t).indicator (fun s : ℝ≥0 ↦ K ((t : ℝ) - s))) 2 (timeMeasure T) := by
    rw [memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
      timeMeasure_restrict_Iic ht]
    exact hpull
  convert hind using 1
  ext s
  by_cases hs : s ≤ t
  · have hs' : (s : ℝ) ≤ t := by exact_mod_cast hs
    simp [hs, hs']
  · have hs' : ¬((s : ℝ) ≤ t) := by exact_mod_cast hs
    simp [hs, hs']

/-- For a square-integrable kernel `K` on `(0, T]` and `t ≤ T`, the Volterra kernel class
`s ↦ if (s : ℝ) ≤ t then K (t - s) else 0` in `Lp ℝ 2 (timeMeasure T)`. -/
def volterraKernelLp {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    Lp ℝ 2 (timeMeasure T) :=
  (memLp_volterraKernel hK ht).toLp (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0)

/-- Definitional expansion of `IsPreBrownianReal.volterraKernelLp`. -/
theorem volterraKernelLp_def {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    volterraKernelLp K hK t ht =
      (memLp_volterraKernel hK ht).toLp
        (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0) := rfl

/-- Pointwise `timeMeasure T`-almost everywhere representative of `volterraKernelLp`. -/
theorem coeFn_volterraKernelLp {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    ⇑(volterraKernelLp K hK t ht) =ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0 :=
  MemLp.coeFn_toLp (memLp_volterraKernel hK ht)

/-- At time `0`, `volterraKernelLp` vanishes in `Lp ℝ 2 (timeMeasure T)`. -/
@[simp, grind =]
theorem volterraKernelLp_zero {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    volterraKernelLp K hK 0 (zero_le : (0 : ℝ≥0) ≤ T) = 0 := by
  apply Lp.ext
  have hae : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_volterraKernelLp K hK 0 (zero_le : (0 : ℝ≥0) ≤ T),
    Lp.coeFn_zero ℝ 2 (timeMeasure T), hae] with s hs hz hs_mem
  rw [hs, hz]
  have hgt : ¬((s : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hs_mem.1)
  simp [hgt]

private lemma integrableOn_volterraKernel_sq {T : ℝ≥0} {K : ℝ → ℝ}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {t : ℝ≥0} (ht : t ≤ T) :
    IntegrableOn (fun u : ℝ ↦ (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2) (Ioc 0 (T : ℝ))
      volume := by
  have hmem := memLp_volterraKernel hK ht
  have hsq : Integrable (fun s : ℝ≥0 ↦ (if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0) ^ 2)
      (timeMeasure T) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num : 2 ≠ 0)
  rw [IntegrableOn, ← map_coe_timeMeasure T]
  exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr hsq

private lemma integrableOn_K_sq {T : ℝ≥0} {K : ℝ → ℝ}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    IntegrableOn (fun s : ℝ ↦ K s ^ 2) (Ioc 0 (T : ℝ)) volume := by
  rw [IntegrableOn]
  simpa only [Real.norm_eq_abs, sq_abs] using hK.integrable_norm_pow (by norm_num : 2 ≠ 0)

/-- Squared `L²(timeMeasure T)` norm of `volterraKernelLp K hK t ht`. -/
theorem norm_volterraKernelLp_sq {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    ‖volterraKernelLp K hK t ht‖ ^ 2 = ∫ s in (0 : ℝ)..t, K s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun s : ℝ≥0 ↦ ⟪volterraKernelLp K hK t ht s, volterraKernelLp K hK t ht s⟫_ℝ) =ᵐ[
      timeMeasure T] fun s : ℝ≥0 ↦ (if (s : ℝ) ≤ t then K ((t : ℝ) - s) else 0) ^ 2 := by
    filter_upwards [coeFn_volterraKernelLp K hK t ht] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, ← sq]
  rw [integral_congr_ae hae, integral_timeMeasure_eq_intervalIntegral T
    (fun u : ℝ ↦ (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2)]
  have hint := integrableOn_volterraKernel_sq hK ht
  have h0t : IntervalIntegrable (fun u : ℝ ↦ (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2)
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      (hint.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast ht)))
  have htT : IntervalIntegrable (fun u : ℝ ↦ (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2)
      volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast ht)).mpr
      (hint.mono_set (Ioc_subset_Ioc_left t.coe_nonneg))
  rw [← intervalIntegral.integral_add_adjacent_intervals h0t htT]
  have hright : ∫ u in (t : ℝ)..T, (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast ht),
      setIntegral_eq_zero_of_forall_eq_zero]
    intro u hu
    simp [not_le.mpr hu.1]
  have hleft : ∫ u in (0 : ℝ)..t, (if u ≤ t then K ((t : ℝ) - u) else 0) ^ 2 =
      ∫ u in (0 : ℝ)..t, K ((t : ℝ) - u) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    simp [hu.2]
  rw [hright, add_zero, hleft, intervalIntegral.integral_comp_sub_left (fun s ↦ K s ^ 2) (t : ℝ),
    sub_self, sub_zero]

/-- Exact squared `L²(timeMeasure T)` distance between `volterraKernelLp K hK x hx` and
`volterraKernelLp K hK y hy`. -/
theorem norm_volterraKernelLp_sub_sq {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {x y : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) :
    ‖volterraKernelLp K hK x hx - volterraKernelLp K hK y hy‖ ^ 2 =
      (∫ s in (0 : ℝ)..(min x y : ℝ≥0), (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2) +
        ∫ s in ((min x y : ℝ≥0) : ℝ)..(max x y : ℝ≥0), K (((max x y : ℝ≥0) : ℝ) - s) ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · rw [norm_sub_rev, min_comm, max_comm]
    refine (this hy hx (le_of_not_ge hxy)).trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [min_eq_left hxy, max_eq_right hxy, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hdiff_mem := (memLp_volterraKernel hK hx).sub (memLp_volterraKernel hK hy)
  have hint_diff : IntegrableOn (fun u : ℝ ↦
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2) (Ioc 0 (T : ℝ)) volume := by
    have hsq : Integrable (fun s : ℝ≥0 ↦ ((if (s : ℝ) ≤ x then K ((x : ℝ) - s) else 0) -
        (if (s : ℝ) ≤ y then K ((y : ℝ) - s) else 0)) ^ 2) (timeMeasure T) := by
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
        hdiff_mem.integrable_norm_pow (by norm_num : 2 ≠ 0)
    rw [IntegrableOn, ← map_coe_timeMeasure T]
    exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr hsq
  have hae : (fun s : ℝ≥0 ↦ ⟪(volterraKernelLp K hK x hx - volterraKernelLp K hK y hy) s,
        (volterraKernelLp K hK x hx - volterraKernelLp K hK y hy) s⟫_ℝ) =ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ ((if (s : ℝ) ≤ x then K ((x : ℝ) - s) else 0) -
        (if (s : ℝ) ≤ y then K ((y : ℝ) - s) else 0)) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (volterraKernelLp K hK x hx) (volterraKernelLp K hK y hy),
      coeFn_volterraKernelLp K hK x hx, coeFn_volterraKernelLp K hK y hy] with s hsub hsx hsy
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hsx, hsy]
  rw [integral_congr_ae hae, integral_timeMeasure_eq_intervalIntegral T
    (fun u : ℝ ↦ ((if u ≤ x then K ((x : ℝ) - u) else 0) -
      (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2)]
  have h0x : IntervalIntegrable (fun u : ℝ ↦
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le x.coe_nonneg).mpr
      (hint_diff.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hx)))
  have hxy_int : IntervalIntegrable (fun u : ℝ ↦
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hxy)).mpr
      (hint_diff.mono_set (Ioc_subset_Ioc x.coe_nonneg (by exact_mod_cast hy)))
  have hyT : IntervalIntegrable (fun u : ℝ ↦
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2) volume y T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hy)).mpr
      (hint_diff.mono_set (Ioc_subset_Ioc_left y.coe_nonneg))
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0x.trans hxy_int) hyT,
    ← intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]
  have hpiece3 : ∫ u in (y : ℝ)..T,
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hy),
      setIntegral_eq_zero_of_forall_eq_zero]
    intro u hu
    have hux : ¬(u ≤ x) := not_le.mpr ((by exact_mod_cast hxy : (x : ℝ) ≤ y).trans_lt hu.1)
    have huy : ¬(u ≤ y) := not_le.mpr hu.1
    simp [hux, huy]
  have hpiece2 : ∫ u in (x : ℝ)..y,
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2 =
      ∫ u in (x : ℝ)..y, K ((y : ℝ) - u) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hxy),
      intervalIntegral.integral_of_le (by exact_mod_cast hxy)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp [not_le.mpr hu.1, hu.2]
  have hpiece1 : ∫ u in (0 : ℝ)..x,
      ((if u ≤ x then K ((x : ℝ) - u) else 0) -
        (if u ≤ y then K ((y : ℝ) - u) else 0)) ^ 2 =
      ∫ u in (0 : ℝ)..x, (K ((x : ℝ) - u) - K ((y : ℝ) - u)) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le x.coe_nonneg] at hu
    simp [hu.2, hu.2.trans (by exact_mod_cast hxy : (x : ℝ) ≤ y)]
  rw [hpiece3, add_zero, hpiece1, hpiece2]

/-- Difference in `volterraKernelLp` is bounded by the `L²(Ioc 0 T)` norm of `K₁ - K₂`. -/
theorem norm_volterraKernelLp_sub_le {T : ℝ≥0} {K₁ K₂ : ℝ → ℝ}
    (hK₁ : MemLp K₁ 2 (volume.restrict (Ioc 0 (T : ℝ))))
    (hK₂ : MemLp K₂ 2 (volume.restrict (Ioc 0 (T : ℝ)))) {t : ℝ≥0} (ht : t ≤ T) :
    ‖volterraKernelLp K₁ hK₁ t ht - volterraKernelLp K₂ hK₂ t ht‖ ≤
      (eLpNorm (K₁ - K₂) 2 (volume.restrict (Ioc 0 (T : ℝ)))).toReal := by
  have hsub_eq : volterraKernelLp K₁ hK₁ t ht - volterraKernelLp K₂ hK₂ t ht =
      volterraKernelLp (K₁ - K₂) (hK₁.sub hK₂) t ht := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (volterraKernelLp K₁ hK₁ t ht) (volterraKernelLp K₂ hK₂ t ht),
      coeFn_volterraKernelLp K₁ hK₁ t ht, coeFn_volterraKernelLp K₂ hK₂ t ht,
      coeFn_volterraKernelLp (K₁ - K₂) (hK₁.sub hK₂) t ht] with s hsub hs1 hs2 hs12
    rw [hsub, Pi.sub_apply, hs1, hs2, hs12]
    by_cases hs : (s : ℝ) ≤ t <;> simp [hs]
  rw [hsub_eq]
  have hsq : ‖volterraKernelLp (K₁ - K₂) (hK₁.sub hK₂) t ht‖ ^ 2 ≤
      (eLpNorm (K₁ - K₂) 2 (volume.restrict (Ioc 0 (T : ℝ)))).toReal ^ 2 := by
    rw [norm_volterraKernelLp_sq (K₁ - K₂) (hK₁.sub hK₂) t ht]
    have heLp : (eLpNorm (K₁ - K₂) 2 (volume.restrict (Ioc 0 (T : ℝ)))).toReal ^ 2 =
        ∫ s in (0 : ℝ)..T, (K₁ s - K₂ s) ^ 2 := by
      have hpow := (hK₁.sub hK₂).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num)
      change eLpNorm (K₁ - K₂) (2 : ℝ≥0∞) (volume.restrict (Ioc 0 (T : ℝ))) = _ at hpow
      have hsq' : (eLpNorm (K₁ - K₂) 2 (volume.restrict (Ioc 0 (T : ℝ)))).toReal =
          (∫ x in Ioc 0 (T : ℝ), (K₁ x - K₂ x) ^ 2) ^ (2 : ℝ)⁻¹ := by
        rw [hpow, ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs, Real.rpow_two, Pi.sub_apply]
      rw [hsq', ← Real.rpow_two, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ two_ne_zero,
        Real.rpow_one, intervalIntegral.integral_of_le T.coe_nonneg]
    rw [heLp, intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le T.coe_nonneg]
    exact setIntegral_mono_set (integrableOn_K_sq (hK₁.sub hK₂))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (by exact_mod_cast ht)))
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg] at h1

/-- **Deterministic $L^2(P)$ Wiener Volterra convolution** at time `t ≤ T` for a pre-Brownian motion
`W` and square-integrable kernel `K ∈ L²((0, T])`. -/
def volterraWienerL2 (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) : Lp ℝ 2 P :=
  hW.wienerIntegralL2 T (volterraKernelLp K hK t ht)

/-- Definitional expansion of `IsPreBrownianReal.volterraWienerL2`. -/
theorem volterraWienerL2_def (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    hW.volterraWienerL2 K hK t ht = hW.wienerIntegralL2 T (volterraKernelLp K hK t ht) := rfl

/-- At time `0`, `volterraWienerL2` vanishes in `Lp ℝ 2 P`. -/
@[simp, grind =]
theorem volterraWienerL2_zero (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    hW.volterraWienerL2 K hK 0 (zero_le : (0 : ℝ≥0) ≤ T) = 0 := by
  rw [volterraWienerL2_def, volterraKernelLp_zero, map_zero]

/-- Exact squared `L²(P)` norm (Itô–Wiener isometry) of `volterraWienerL2`:
`‖hW.volterraWienerL2 K hK t ht‖ ^ 2 = ∫ s in (0 : ℝ)..t, K s ^ 2`. -/
theorem norm_volterraWienerL2_sq (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    ‖hW.volterraWienerL2 K hK t ht‖ ^ 2 = ∫ s in (0 : ℝ)..t, K s ^ 2 := by
  rw [volterraWienerL2_def, hW.norm_wienerIntegralL2, norm_volterraKernelLp_sq]

/-- Every Wiener Volterra integral has zero expectation under `P`. -/
@[simp, grind =]
theorem integral_volterraWienerL2_eq_zero (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    ∫ ω, hW.volterraWienerL2 K hK t ht ω ∂P = 0 := by
  rw [volterraWienerL2_def, hW.integral_wienerIntegralL2_eq_zero]

/-- Exact increment variance formula for `volterraWienerL2`:
`‖X_x - X_y‖_{L²(P)}^2 = ∫_0^{x∧y} (K(x-s) - K(y-s))^2 ds + ∫_{x∧y}^{x∨y} K(x∨y - s)^2 ds`. -/
theorem norm_volterraWienerL2_sub_sq (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {x y : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) :
    ‖hW.volterraWienerL2 K hK x hx - hW.volterraWienerL2 K hK y hy‖ ^ 2 =
      (∫ s in (0 : ℝ)..(min x y : ℝ≥0), (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2) +
        ∫ s in ((min x y : ℝ≥0) : ℝ)..(max x y : ℝ≥0), K (((max x y : ℝ≥0) : ℝ) - s) ^ 2 := by
  rw [volterraWienerL2_def, volterraWienerL2_def, ← map_sub, hW.norm_wienerIntegralL2,
    norm_volterraKernelLp_sub_sq]

/-- Centered Gaussian marginal law of `volterraWienerL2`. -/
theorem hasLaw_volterraWienerL2 (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (t : ℝ≥0) (ht : t ≤ T) :
    HasLaw (hW.volterraWienerL2 K hK t ht)
      (gaussianReal 0 (∫ s in (0 : ℝ)..t, K s ^ 2).toNNReal) P := by
  have hlaw := hW.hasLaw_wienerIntegralL2 T (volterraKernelLp K hK t ht)
  have hvar : ‖volterraKernelLp K hK t ht‖₊ ^ 2 = (∫ s in (0 : ℝ)..t, K s ^ 2).toNNReal := by
    ext
    rw [NNReal.coe_pow, coe_nnNorm, norm_volterraKernelLp_sq,
      Real.coe_toNNReal _ (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← volterraWienerL2_def, hvar] at hlaw
  exact hlaw

/-- Centered Gaussian increment law of `volterraWienerL2`. -/
theorem hasLaw_volterraWienerL2_sub (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {x y : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) :
    HasLaw (fun ω ↦ hW.volterraWienerL2 K hK x hx ω - hW.volterraWienerL2 K hK y hy ω)
      (gaussianReal 0
        ((∫ s in (0 : ℝ)..(min x y : ℝ≥0), (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2) +
          ∫ s in ((min x y : ℝ≥0) : ℝ)..(max x y : ℝ≥0),
            K (((max x y : ℝ≥0) : ℝ) - s) ^ 2).toNNReal) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f : Lp ℝ 2 (timeMeasure T) := volterraKernelLp K hK x hx - volterraKernelLp K hK y hy
  have hlaw := hW.hasLaw_wienerIntegralL2 T f
  have hvar : ‖f‖₊ ^ 2 =
      ((∫ s in (0 : ℝ)..(min x y : ℝ≥0), (K ((x : ℝ) - s) - K ((y : ℝ) - s)) ^ 2) +
        ∫ s in ((min x y : ℝ≥0) : ℝ)..(max x y : ℝ≥0),
          K (((max x y : ℝ≥0) : ℝ) - s) ^ 2).toNNReal := by
    ext
    rw [NNReal.coe_pow, coe_nnNorm, norm_volterraKernelLp_sub_sq, Real.coe_toNNReal _ ?_]
    exact add_nonneg
      (intervalIntegral.integral_nonneg (min x y).coe_nonneg fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by exact_mod_cast min_le_max) fun _ _ ↦ sq_nonneg _)
  rw [hvar] at hlaw
  refine hlaw.congr ?_
  have hmap : hW.wienerIntegralL2 T f =
      hW.volterraWienerL2 K hK x hx - hW.volterraWienerL2 K hK y hy := by
    simp [f, volterraWienerL2_def, map_sub]
  rw [hmap]
  filter_upwards [Lp.coeFn_sub (hW.volterraWienerL2 K hK x hx)
    (hW.volterraWienerL2 K hK y hy)] with ω hω
  exact hω.symm

private lemma memLp_extendTimeFun {t T : ℝ≥0} (ht : t ≤ T) (g : Lp ℝ 2 (timeMeasure t)) :
    MemLp ((Iic t).indicator ⇑g) 2 (timeMeasure T) := by
  rw [memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
    timeMeasure_restrict_Iic ht]
  exact Lp.memLp g

private noncomputable def extendTimeLp {t T : ℝ≥0} (ht : t ≤ T) :
    Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_extendTimeFun ht g).toLp ((Iic t).indicator ⇑g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_extendTimeFun ht (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendTimeFun ht g₁).toLp _)
            ((memLp_extendTimeFun ht g₂).toLp _),
          (memLp_extendTimeFun ht g₁).coeFn_toLp, (memLp_extendTimeFun ht g₂).coeFn_toLp,
          ae_imp_of_ae_timeMeasure_le ht (Lp.coeFn_add g₁ g₂)] with s hs12 hadd hs1 hs2 hg
        rw [hs12, hadd, Pi.add_apply, hs1, hs2]
        by_cases hst : s ≤ t
        · simp only [Set.indicator_of_mem (mem_Iic.mpr hst)]
          exact hg hst
        · simp [hst]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_extendTimeFun ht (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendTimeFun ht g).toLp _),
          (memLp_extendTimeFun ht g).coeFn_toLp,
          ae_imp_of_ae_timeMeasure_le ht (Lp.coeFn_smul c g)] with s hsc hsm hs hg
        rw [hsc, RingHom.id_apply, hsm, Pi.smul_apply, hs]
        by_cases hst : s ≤ t
        · simp only [Set.indicator_of_mem (mem_Iic.mpr hst)]
          exact hg hst
        · simp [hst] }
    1 fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_extendTimeFun ht g).coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet,
        timeMeasure_restrict_Iic ht]

private lemma coeFn_extendTimeLp {t T : ℝ≥0} (ht : t ≤ T) (g : Lp ℝ 2 (timeMeasure t)) :
    ⇑(extendTimeLp ht g) =ᵐ[timeMeasure T] (Iic t).indicator ⇑g := by
  rw [extendTimeLp, LinearMap.mkContinuous_apply]
  exact (memLp_extendTimeFun ht g).coeFn_toLp

private lemma wienerIntegralL2_extendTimeLp (hW : IsPreBrownianReal W P) {t T : ℝ≥0}
    (ht : t ≤ T) (g : Lp ℝ 2 (timeMeasure t)) :
    hW.wienerIntegralL2 T (extendTimeLp ht g) = hW.wienerIntegralL2 t g := by
  let L : Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 P :=
    (hW.wienerIntegralL2 T).toContinuousLinearMap.comp (extendTimeLp ht)
  have hL_eq : L = (hW.wienerIntegralL2 t).toContinuousLinearMap := by
    refine hW.eq_wienerIntegralL2_of_indicatorConstLp_Ioc t L fun a b hab ↦ ?_
    have hinter : Ioc a b ∩ Iic t = Ioc (min a t) (min b t) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic, min_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨has, hsb⟩, hst⟩
        exact ⟨Or.inl has, hsb, hst⟩
      · rintro ⟨has | hts, hsb, hst⟩
        · exact ⟨⟨has, hsb⟩, hst⟩
        · exact absurd hst hts.not_ge
    have hext_ind : extendTimeLp ht
        (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
        indicatorConstLp 2 (s := Ioc (min a t) (min b t)) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ) := by
      apply Lp.ext
      have hind_t : ∀ᵐ s ∂timeMeasure T, s ≤ t →
          indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc a b) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ) s =
            (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s :=
        ae_imp_of_ae_timeMeasure_le ht indicatorConstLp_coeFn
      filter_upwards [coeFn_extendTimeLp ht _, hind_t,
        indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Ioc (min a t) (min b t))
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
        with s hs1 hs2 hs3
      rw [hs1, hs3]
      by_cases hst : s ≤ t
      · simp only [Set.indicator_apply, mem_Iic, hst, ↓reduceIte, hs2 hst]
        have hmem : s ∈ Ioc a b ↔ s ∈ Ioc (min a t) (min b t) := by
          rw [← hinter]; exact ⟨fun h ↦ ⟨h, hst⟩, fun h ↦ h.1⟩
        simp [hmem]
      · have hnot : s ∉ Ioc (min a t) (min b t) := fun h ↦ hst (h.2.trans (min_le_right b t))
        simp [hst, hnot]
    change hW.wienerIntegralL2 T (extendTimeLp ht _) = _
    rw [hext_ind, hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le T (min_le_min_right t hab),
      min_eq_left ((min_le_right b t).trans ht), min_eq_left ((min_le_right a t).trans ht),
      one_smul]
  exact DFunLike.congr_fun hL_eq g

/-- Mean-square $C^1$ integration by parts for `volterraWienerL2`: when `ContDiff ℝ 1 K`,
`hW.volterraWienerL2 K hK t ht = K 0 • hW.toL2 t +`
`∫ u in (0 : ℝ)..t, deriv K (t - u) • hW.toL2 u.toNNReal` in `Lp ℝ 2 P`. -/
theorem volterraWienerL2_contDiff_eq (hW : IsPreBrownianReal W P) {T : ℝ≥0} (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (hK_diff : ContDiff ℝ 1 K)
    (t : ℝ≥0) (ht : t ≤ T) :
    hW.volterraWienerL2 K hK t ht =
      K 0 • hW.toL2 t + ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) • hW.toL2 u.toNNReal := by
  let φ : ℝ → ℝ := fun s ↦ K ((t : ℝ) - s)
  have hφ : ContDiff ℝ 1 φ := hK_diff.comp (contDiff_const.sub contDiff_id)
  let φ_nn : ℝ≥0 → ℝ := fun s ↦ φ s
  let φLp : Lp ℝ 2 (timeMeasure t) :=
    (memLp_continuous_timeMeasure t (hφ.continuous.comp NNReal.continuous_coe)).toLp φ_nn
  have hφLp_ae : ⇑φLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ φ s := MemLp.coeFn_toLp _
  have hext : extendTimeLp ht φLp = volterraKernelLp K hK t ht := by
    apply Lp.ext
    filter_upwards [coeFn_extendTimeLp ht φLp, ae_imp_of_ae_timeMeasure_le ht hφLp_ae,
      coeFn_volterraKernelLp K hK t ht] with s hs1 hs2 hs3
    rw [hs1, hs3]
    by_cases hst : s ≤ t
    · have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      simp [hst, hst', hs2 hst, φ]
    · have hst' : ¬((s : ℝ) ≤ t) := by exact_mod_cast hst
      simp [hst, hst']
  have hderiv (u : ℝ) : deriv φ u = -deriv K ((t : ℝ) - u) := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (t : ℝ) - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (t : ℝ)
    have hd2 : HasDerivAt K (deriv K ((t : ℝ) - u)) ((t : ℝ) - u) :=
      (hK_diff.differentiable one_ne_zero ((t : ℝ) - u)).hasDerivAt
    simpa [φ, Function.comp_def] using (hd2.comp u hd1).deriv
  have hibp := hW.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ hφLp_ae
  rw [volterraWienerL2_def, ← hext, wienerIntegralL2_extendTimeLp, hibp]
  simp only [φ, sub_self, hderiv, neg_smul, intervalIntegral.integral_neg, sub_neg_eq_add]

end VolterraL2

end IsPreBrownianReal

end ProbabilityTheory
