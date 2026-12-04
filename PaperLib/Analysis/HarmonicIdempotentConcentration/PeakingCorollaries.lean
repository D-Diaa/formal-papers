module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.BonamiRevesz

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetries, Dichotomy Characterizations, and Corollaries of Gap-Idempotent Peaking

This module extends `PaperLib.Analysis.HarmonicIdempotentConcentration.BonamiRevesz` with
(under standard Lean axioms) symmetry and localization consequences of `AddCircle.HasGapPeakingAt`
together with the
complete peaking dichotomy at integer and half-integer centers on `UnitAddCircle`
($\mathbb{T} = \mathbb{R}/\mathbb{Z}$):
1. **Under standard Lean axioms, symmetries and localization**: integer-shift invariance
   (`AddCircle.HasGapPeakingAt.add_int`, `AddCircle.hasGapPeakingAt_add_int_iff`), reflection
   invariance (`AddCircle.HasGapPeakingAt.neg`, `AddCircle.hasGapPeakingAt_neg_iff`), shifted
   even-exponent impossibility (`AddCircle.not_hasGapPeakingAt_int_add_half_two_mul`), full-interval
   specialization (`AddCircle.HasGapPeakingAt.exists_Icc_peaking`), and torus-arc / torus-set
   lifting around $0 \in \mathrm{UnitAddCircle}$
   (`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_zero`,
   `AddCircle.HasGapPeakingAt.exists_torus_peaking_zero`).
2. **Complete peaking dichotomies and $L^p$ / $L^1$ specializations**:
   exact `iff` characterizations at $0$, $1/2$, $k$, and $k + 1/2$
   (`AddCircle.hasGapPeakingAt_zero_iff`, `AddCircle.hasGapPeakingAt_half_iff`,
   `AddCircle.hasGapPeakingAt_half_iff_not_exists_even`, `AddCircle.hasGapPeakingAt_int_iff`,
   `AddCircle.hasGapPeakingAt_int_add_half_iff`), sub-quadratic and odd-integer specializations at
   $1/2$, unconditional interval and torus peaking around $0$ and $1/2$, and dedicated $L^1$ torus
   and product-dilation corollaries.

## Main declarations

- `AddCircle.HasGapPeakingAt.add_int`, `AddCircle.hasGapPeakingAt_add_int_iff`,
  `AddCircle.HasGapPeakingAt.neg`, `AddCircle.hasGapPeakingAt_neg_iff`,
  `AddCircle.not_hasGapPeakingAt_int_add_half_two_mul`: proved under standard Lean axioms,
  translation and reflection
  symmetries of `AddCircle.HasGapPeakingAt` and shifted even-exponent obstruction.
- `AddCircle.HasGapPeakingAt.exists_Icc_peaking`,
  `AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_zero`,
  `AddCircle.HasGapPeakingAt.exists_torus_peaking_zero`: proved under standard Lean axioms,
  interval specialization and torus
  lifting around $0$.
- `AddCircle.hasGapPeakingAt_zero_iff`, `AddCircle.hasGapPeakingAt_half_iff`,
  `AddCircle.hasGapPeakingAt_half_iff_not_exists_even`, `AddCircle.hasGapPeakingAt_int_iff`,
  `AddCircle.hasGapPeakingAt_int_add_half_iff`: complete (under standard Lean axioms) exponent
  dichotomies at integer
  and half-integer centers.
- `AddCircle.hasGapPeakingAt_half_of_lt_two`, `AddCircle.hasGapPeakingAt_half_two_mul_add_one`,
  `AddCircle.exists_Icc_peaking_zero`, `AddCircle.exists_Icc_peaking_half`,
  `AddCircle.exists_torus_arc_peaking_zero`, `AddCircle.exists_torus_peaking_zero`,
  `AddCircle.exists_torus_arc_peaking_one_zero`, `AddCircle.exists_torus_arc_peaking_one_half`,
  `AddCircle.exists_torus_peaking_one_half`, `AddCircle.exists_product_taylorIdempotent_one_zero`,
  `AddCircle.exists_product_taylorIdempotent_one_half`: unconditional $L^p$ and $L^1$ peaking
  specializations.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AddCircle

/-! ### Part 1: standard Lean axioms Symmetries, Interval Specialization, and Torus Lifting
Around `0` -/

section PurePeakingSymmetries

private lemma coe_add_int_unitAddCircle (x : ℝ) (k : ℤ) :
    (((x + (k : ℝ) : ℝ) : UnitAddCircle)) = (x : UnitAddCircle) := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [← mul_one (k : ℝ), ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
      smul_zero]
  rw [QuotientAddGroup.mk_add, hk, add_zero]

/-- **Integer-translation invariance of `AddCircle.HasGapPeakingAt`**: because $x \mapsto \bar{x}$
on `UnitAddCircle` is $1$-periodic and Lebesgue measure on $\mathbb{R}$ is translation-invariant,
`AddCircle.HasGapPeakingAt p α` implies `AddCircle.HasGapPeakingAt p (α + k)` for every
$k \in \mathbb{Z}$. -/
theorem HasGapPeakingAt.add_int {p α : ℝ} (h : HasGapPeakingAt p α) (k : ℤ) :
    HasGapPeakingAt p (α + (k : ℝ)) := by
  obtain ⟨hp, hpeak⟩ := (hasGapPeakingAt_iff p α).mp h
  rw [hasGapPeakingAt_iff]
  refine ⟨hp, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := hpeak hε
  refine ⟨δ₀, hδ₀, η, hη, fun δ hδ0 hδ_lt N E hE hmeas ↦ ?_⟩
  let E' : Set ℝ := (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage (measurable_id.add_const (k : ℝ))
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' (E ∩ Set.Icc (α + (k : ℝ) - δ) (α + (k : ℝ) + δ)) =
      E' ∩ Set.Icc (α - δ) (α + δ) := by
    ext x
    simp only [E', Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨hxE, hx1, hx2⟩
      exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hx1, hx2⟩
      exact ⟨hxE, by linarith, by linarith⟩
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + (k : ℝ)) volume volume :=
    measurePreserving_add_right volume (k : ℝ)
  have hmeas' : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E' ∩ Set.Icc (α - δ) (α + δ)) := by
    rw [← hpre, hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet]
    exact hmeas
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ0 hδ_lt N hE' hmeas'
  refine ⟨H, hH_ne, hH_gap, ?_⟩
  have hint : (∫ x in E' ∩ Set.Icc (α - δ) (α + δ),
        ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) =
      ∫ x in E ∩ Set.Icc (α + (k : ℝ) - δ) (α + (k : ℝ) + δ),
        ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
    rw [← hpre]
    have hshift := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (k : ℝ))
      (fun x : ℝ ↦ ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p)
      (E ∩ Set.Icc (α + (k : ℝ) - δ) (α + (k : ℝ) + δ))
    simpa only [coe_add_int_unitAddCircle] using hshift
  rwa [← hint]

/-- **Integer-shift equivalence for `AddCircle.HasGapPeakingAt`**: for every
$p, \alpha \in \mathbb{R}$ and $k \in \mathbb{Z}$, `AddCircle.HasGapPeakingAt p (α + k)` holds if
and only if `AddCircle.HasGapPeakingAt p α` holds. -/
theorem hasGapPeakingAt_add_int_iff (p α : ℝ) (k : ℤ) :
    HasGapPeakingAt p (α + (k : ℝ)) ↔ HasGapPeakingAt p α :=
  ⟨fun h ↦ by
      simpa only [add_assoc, Int.cast_neg, add_neg_cancel, add_zero] using h.add_int (-k),
    fun h ↦ h.add_int k⟩

/-- **Reflection invariance of `AddCircle.HasGapPeakingAt`**: because
$\|T_H(-\bar{x})\| = \|T_H(\bar{x})\|$ and Lebesgue measure on $\mathbb{R}$ is
reflection-invariant, `AddCircle.HasGapPeakingAt p α` implies `AddCircle.HasGapPeakingAt p (-α)`. -/
theorem HasGapPeakingAt.neg {p α : ℝ} (h : HasGapPeakingAt p α) :
    HasGapPeakingAt p (-α) := by
  obtain ⟨hp, hpeak⟩ := (hasGapPeakingAt_iff p α).mp h
  rw [hasGapPeakingAt_iff]
  refine ⟨hp, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := hpeak hε
  refine ⟨δ₀, hδ₀, η, hη, fun δ hδ0 hδ_lt N E hE hmeas ↦ ?_⟩
  let E' : Set ℝ := Neg.neg ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage measurable_neg
  have hpre : Neg.neg ⁻¹' (E ∩ Set.Icc (-α - δ) (-α + δ)) = E' ∩ Set.Icc (α - δ) (α + δ) := by
    ext x
    simp only [E', Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨hxE, hx1, hx2⟩
      exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hx1, hx2⟩
      exact ⟨hxE, by linarith, by linarith⟩
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hmeas' : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E' ∩ Set.Icc (α - δ) (α + δ)) := by
    rw [← hpre, hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet]
    exact hmeas
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ0 hδ_lt N hE' hmeas'
  refine ⟨H, hH_ne, hH_gap, ?_⟩
  have hint : (∫ x in E' ∩ Set.Icc (α - δ) (α + δ),
        ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) =
      ∫ x in E ∩ Set.Icc (-α - δ) (-α + δ),
        ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
    rw [← hpre]
    have hrefl := hmp.setIntegral_preimage_emb measurableEmbedding_neg
      (fun x : ℝ ↦ ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p)
      (E ∩ Set.Icc (-α - δ) (-α + δ))
    have hnorm : ∀ x : ℝ,
        ‖taylorIdempotent H (((-x : ℝ) : UnitAddCircle))‖ ^ p =
          ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := fun x ↦ by
      rw [QuotientAddGroup.mk_neg, norm_taylorIdempotent_neg]
    simpa only [hnorm] using hrefl
  rwa [← hint]

/-- **Reflection equivalence for `AddCircle.HasGapPeakingAt`**: for every
$p, \alpha \in \mathbb{R}$, `AddCircle.HasGapPeakingAt p (-α)` holds if and only if
`AddCircle.HasGapPeakingAt p α` holds. -/
theorem hasGapPeakingAt_neg_iff (p α : ℝ) :
    HasGapPeakingAt p (-α) ↔ HasGapPeakingAt p α :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasGapPeakingAt.neg⟩

/-- **Failure of peaking gap-idempotents at shifted half-integers for positive even exponents**:
for every $k \in \mathbb{Z}$ and integer $m \ge 1$,
`AddCircle.HasGapPeakingAt (2 * m) (k + 1 / 2)` is false. -/
theorem not_hasGapPeakingAt_int_add_half_two_mul (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasGapPeakingAt (2 * (m : ℝ)) ((k : ℝ) + 1 / 2) := by
  rw [add_comm, hasGapPeakingAt_add_int_iff]
  exact not_hasGapPeakingAt_half_two_mul hm

/-- **Full-interval specialization of `AddCircle.HasGapPeakingAt`**: specializing the measurable
subset $E$ to $\mathbb{R}$ shows that if `AddCircle.HasGapPeakingAt p α` holds, then for every
$\varepsilon > 0$ there exists $\delta_0 > 0$ such that for every $0 < \delta < \delta_0$ and
every $N \in \mathbb{N}$ there exists a nonempty finite set $H \subset \mathbb{N}$ with
`AddCircle.HasFreqGapsGt N H` concentrating $> 1 - \varepsilon$ of its $L^p([0, 1])$ integral on
$[\alpha - \delta, \alpha + \delta]$. -/
theorem HasGapPeakingAt.exists_Icc_peaking {p α : ℝ} (hpeak : HasGapPeakingAt p α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ N : ℕ,
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
              ∫ x in Set.Icc (α - δ) (α + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := ((hasGapPeakingAt_iff p α).mp hpeak).2 hε
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ_lt N ↦ ?_⟩
  have hmeas : ENNReal.ofReal (2 * (1 - η) * δ) <
      volume (Set.univ ∩ Set.Icc (α - δ) (α + δ)) := by
    rw [Set.univ_inter, Real.volume_Icc]
    have hlen : (α + δ) - (α - δ) = 2 * δ := by ring
    rw [hlen]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * δ)).mpr (by nlinarith)
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ0 hδ_lt N MeasurableSet.univ hmeas
  rw [Set.univ_inter] at hgt
  exact ⟨H, hH_ne, hH_gap, hgt⟩

/-- **Torus arc concentration around $0$**: if `AddCircle.HasGapPeakingAt p 0` holds, then for
every $\varepsilon > 0$ there exist $\delta_0 \in (0, 1 / 2]$ and $\eta > 0$ such that for all
$0 < \delta < \delta_0$, every gap threshold $N \in \mathbb{N}$, and every measurable set
$S \subseteq \mathrm{UnitAddCircle}$ whose intersection with the projected arc
$\pi([-\delta, \delta])$ has Haar measure $> 2 (1 - \eta) \delta$, there exists a nonempty finite
set $H \subset \mathbb{N}$ with `AddCircle.HasFreqGapsGt N H` satisfying
$\int_{S \cap \pi([-\delta, \delta])} \|T_H(u)\|^p\,d\mu_1(u) >
(1 - \varepsilon) \int_{\mathrm{UnitAddCircle}} \|T_H(u)\|^p\,d\mu_1(u)$. -/
theorem HasGapPeakingAt.exists_torus_arc_peaking_zero {p : ℝ} (hpeak : HasGapPeakingAt p 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ,
                ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle := by
  obtain ⟨δ₀', hδ₀', η, hη, hprop⟩ := ((hasGapPeakingAt_iff p 0).mp hpeak).2 hε
  set δ₀ : ℝ := min δ₀' (1 / 2)
  refine ⟨δ₀, lt_min hδ₀' (by norm_num), min_le_right _ _, η, hη,
    fun δ hδ0 hδ_lt N S hS hmeas ↦ ?_⟩
  have hδ_lt' : δ < δ₀' := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  let I : Set ℝ := Set.Icc (-δ) δ
  let A : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I
  let U : Set UnitAddCircle := S ∩ A
  have hA_meas : MeasurableSet A :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hU_meas : MeasurableSet U := hS.inter hA_meas
  let E : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' S
  have hE_meas : MeasurableSet E := hS.preimage AddCircle.measurable_mk'
  have hpre_eq : (((↑) : ℝ → UnitAddCircle) ⁻¹' U) ∩ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) =
      E ∩ I := by
    ext x
    simp only [U, A, E, I, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioc,
      Set.mem_Icc]
    refine ⟨?_, fun ⟨hxS, hx1, hx2⟩ ↦ ⟨⟨hxS, x, ⟨hx1, hx2⟩, rfl⟩, by linarith, by linarith⟩⟩
    rintro ⟨⟨hxS, y, ⟨hy1, hy2⟩, hyx⟩, hx1, hx2⟩
    have hy_mem : y ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨hx1, hx2⟩
    have hyx_eq : y = x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hy_mem hx_mem).mp hyx
    subst hyx_eq
    exact ⟨hxS, hy1, hy2⟩
  have hvol : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hmp := UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)
  have hmeas_E : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (0 - δ) (0 + δ)) := by
    rw [zero_sub, zero_add]
    change ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ I)
    rw [← hpre_eq, ← Measure.restrict_apply' measurableSet_Ioc,
      hmp.measure_preimage hU_meas.nullMeasurableSet, hvol]
    exact hmeas
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ0 hδ_lt' N hE_meas hmeas_E
  rw [zero_sub, zero_add] at hgt
  refine ⟨H, hH_ne, hH_gap, ?_⟩
  rw [← hvol]
  have htot := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorIdempotent H) p 0
  rw [zero_add] at htot
  rw [htot]
  let g : UnitAddCircle → ℝ := fun u ↦ ‖taylorIdempotent H u‖ ^ p
  have hg_cont : Continuous g :=
    (continuous_taylorIdempotent H).norm.rpow_const fun _ ↦ Or.inr hpeak.pos.le
  have hpull : (∫ u in U, g u) = ∫ x in E ∩ I, g (x : UnitAddCircle) := by
    rw [← hmp.map_eq]
    have hmap := setIntegral_map (μ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)))
      (g := ((↑) : ℝ → UnitAddCircle)) (f := g) hU_meas
      (by rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable)
      AddCircle.measurable_mk'.aemeasurable
    rw [hmap, Measure.restrict_restrict (hU_meas.preimage AddCircle.measurable_mk'), hpre_eq]
  change (1 - ε) * (∫ x in (0 : ℝ)..1, g (x : UnitAddCircle)) < ∫ u in U, g u
  rwa [hpull]

/-- **Torus set concentration around $0$**: pullback formulation of
`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_zero` bounding $\int_S \|T_H(u)\|^p\,du$ from
below whenever the pullback of $S$ to $[-\delta, \delta]$ has Lebesgue measure
$> 2 (1 - \eta) \delta$. -/
theorem HasGapPeakingAt.exists_torus_peaking_zero {p : ℝ} (hpeak : HasGapPeakingAt p 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₁ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            volume (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Icc (-δ) δ) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p) <
              ∫ u in S, ‖taylorIdempotent H u‖ ^ p := by
  obtain ⟨δ₁, hδ₁, hδ₁_le, η, hη, harc⟩ := hpeak.exists_torus_arc_peaking_zero hε
  refine ⟨δ₁, hδ₁, hδ₁_le, η, hη, fun δ hδ0 hδ_lt N S hS hmeas ↦ ?_⟩
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt hδ₁_le
  let I : Set ℝ := Set.Icc (-δ) δ
  let A : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I
  have hA_meas : MeasurableSet A :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hvol : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hmp := UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)
  have hsub_pre : (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ I ⊆
      (((↑) : ℝ → UnitAddCircle) ⁻¹' (S ∩ A)) ∩ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    fun x ⟨hxS, hx1, hx2⟩ ↦ ⟨⟨hxS, x, ⟨hx1, hx2⟩, rfl⟩, by linarith, by linarith⟩
  have hmeas_arc : ENNReal.ofReal (2 * (1 - η) * δ) < haarAddCircle (S ∩ A) := by
    rw [← hvol,
      ← hmp.measure_preimage (hS.inter hA_meas).nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Ioc]
    exact lt_of_lt_of_le hmeas (measure_mono hsub_pre)
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := harc hδ0 hδ_lt N hS hmeas_arc
  rw [← hvol] at hgt
  refine ⟨H, hH_ne, hH_gap, lt_of_lt_of_le hgt ?_⟩
  have hg_cont : Continuous fun u : UnitAddCircle ↦ ‖taylorIdempotent H u‖ ^ p :=
    (continuous_taylorIdempotent H).norm.rpow_const fun _ ↦ Or.inr hpeak.pos.le
  exact setIntegral_mono_set
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Filter.Eventually.of_forall Set.inter_subset_left)

end PurePeakingSymmetries

/-! ### Part 2: Complete Peaking Dichotomies and $L^p$ / $L^1$ Specializations -/

section PeakingDichotomyCorollaries

/-- **Complete peaking dichotomy at $\alpha = 0$**: `AddCircle.HasGapPeakingAt p 0` holds if and
only if $p > 0$ and $p \neq 2$. -/
theorem hasGapPeakingAt_zero_iff (p : ℝ) :
    HasGapPeakingAt p 0 ↔ 0 < p ∧ p ≠ 2 :=
  ⟨fun h ↦ ⟨h.pos, fun hp2 ↦ not_hasGapPeakingAt_two 0 (hp2 ▸ h)⟩,
    fun ⟨hp0, hp2⟩ ↦ hasGapPeakingAt_zero hp0 hp2⟩

/-- **Complete peaking dichotomy at $\alpha = 1 / 2$**: `AddCircle.HasGapPeakingAt p (1 / 2)` holds
if and only if $p > 0$ and $p \neq 2m$ for every integer $m \ge 1$. -/
theorem hasGapPeakingAt_half_iff (p : ℝ) :
    HasGapPeakingAt p (1 / 2) ↔ 0 < p ∧ ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ) :=
  ⟨fun h ↦ ⟨h.pos, fun m hm hpm ↦ not_hasGapPeakingAt_half_two_mul (m := m) hm (hpm ▸ h)⟩,
    fun ⟨hp0, hnot⟩ ↦ hasGapPeakingAt_half hp0 hnot⟩

/-- Existential-negation form of `AddCircle.hasGapPeakingAt_half_iff`:
`AddCircle.HasGapPeakingAt p (1 / 2)` holds if and only if $p > 0$ and there is no integer
$m \ge 1$ with $p = 2m$. -/
theorem hasGapPeakingAt_half_iff_not_exists_even (p : ℝ) :
    HasGapPeakingAt p (1 / 2) ↔ 0 < p ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ p = 2 * (m : ℝ) := by
  rw [hasGapPeakingAt_half_iff]
  push Not
  rfl

/-- **Complete peaking dichotomy at integer centers**: for every $p \in \mathbb{R}$ and
$k \in \mathbb{Z}$, `AddCircle.HasGapPeakingAt p k` holds if and only if $p > 0$ and $p \neq 2$. -/
theorem hasGapPeakingAt_int_iff (p : ℝ) (k : ℤ) :
    HasGapPeakingAt p (k : ℝ) ↔ 0 < p ∧ p ≠ 2 := by
  simpa only [zero_add] using (hasGapPeakingAt_add_int_iff p 0 k).trans (hasGapPeakingAt_zero_iff p)

/-- **Complete peaking dichotomy at half-integer centers**: for every $p \in \mathbb{R}$ and
$k \in \mathbb{Z}$, `AddCircle.HasGapPeakingAt p (k + 1 / 2)` holds if and only if $p > 0$ and
$p \neq 2m$ for every integer $m \ge 1$. -/
theorem hasGapPeakingAt_int_add_half_iff (p : ℝ) (k : ℤ) :
    HasGapPeakingAt p ((k : ℝ) + 1 / 2) ↔ 0 < p ∧ ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ) := by
  rw [add_comm, hasGapPeakingAt_add_int_iff, hasGapPeakingAt_half_iff]

/-- Sub-quadratic peaking at $\alpha = 1 / 2$: `AddCircle.HasGapPeakingAt p (1 / 2)` holds for
every real $p$ with $0 < p < 2$. -/
theorem hasGapPeakingAt_half_of_lt_two {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    HasGapPeakingAt p (1 / 2) :=
  hasGapPeakingAt_half hp0 fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

/-- Odd-integer peaking at $\alpha = 1 / 2$: `AddCircle.HasGapPeakingAt (2 * m + 1) (1 / 2)` holds
for every natural number $m \in \mathbb{N}$. -/
theorem hasGapPeakingAt_half_two_mul_add_one (m : ℕ) :
    HasGapPeakingAt (2 * (m : ℝ) + 1) (1 / 2) :=
  hasGapPeakingAt_half (by positivity) fun k _ heq ↦ by
    have hnat : 2 * m + 1 = 2 * k := by exact_mod_cast heq
    omega

/-- Unconditional interval peaking around $\alpha = 0$ for every real $p > 0$ with $p \neq 2$. -/
theorem exists_Icc_peaking_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ N : ℕ,
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
              ∫ x in Set.Icc (-δ) δ, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  simpa only [zero_sub, zero_add] using (hasGapPeakingAt_zero hp0 hp2).exists_Icc_peaking hε

/-- Unconditional interval peaking around $\alpha = 1 / 2$ for every positive exponent $p$ not
equal to a positive even integer. -/
theorem exists_Icc_peaking_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ N : ℕ,
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
              ∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p :=
  (hasGapPeakingAt_half hp0 hnot_even).exists_Icc_peaking hε

/-- Unconditional torus arc concentration around $0$ for every real $p > 0$ with $p \neq 2$,
combining `AddCircle.hasGapPeakingAt_zero` with
`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_zero`. -/
theorem exists_torus_arc_peaking_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ,
                ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle :=
  (hasGapPeakingAt_zero hp0 hp2).exists_torus_arc_peaking_zero hε

/-- Unconditional torus set concentration around $0$ for every real $p > 0$ with $p \neq 2$,
combining `AddCircle.hasGapPeakingAt_zero` with
`AddCircle.HasGapPeakingAt.exists_torus_peaking_zero`. -/
theorem exists_torus_peaking_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₁ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            volume (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Icc (-δ) δ) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p) <
              ∫ u in S, ‖taylorIdempotent H u‖ ^ p :=
  (hasGapPeakingAt_zero hp0 hp2).exists_torus_peaking_zero hε

/-- $L^1$ specialization of `AddCircle.exists_torus_arc_peaking_zero`: unconditional $L^1$ torus
arc concentration around $0$. -/
theorem exists_torus_arc_peaking_one_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (-δ) δ,
                ‖taylorIdempotent H u‖ ∂haarAddCircle := by
  simpa only [Real.rpow_one] using hasGapPeakingAt_one_zero.exists_torus_arc_peaking_zero hε

/-- $L^1$ specialization of `AddCircle.exists_torus_arc_peaking_half`: unconditional $L^1$ torus
arc concentration around $\overline{1/2}$. -/
theorem exists_torus_arc_peaking_one_half {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                ‖taylorIdempotent H u‖ ∂haarAddCircle := by
  simpa only [Real.rpow_one] using hasGapPeakingAt_one_half.exists_torus_arc_peaking_half hε

/-- $L^1$ specialization of `AddCircle.exists_torus_peaking_half`: unconditional $L^1$ torus set
concentration around $\overline{1/2}$. -/
theorem exists_torus_peaking_one_half {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₁ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            volume (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖) <
              ∫ u in S, ‖taylorIdempotent H u‖ := by
  simpa only [Real.rpow_one] using hasGapPeakingAt_one_half.exists_torus_peaking_half hε

/-- $L^1$ specialization of `AddCircle.exists_product_taylorIdempotent_zero`: unconditional $L^1$
product-dilation gap-idempotent assembly around $\alpha = 0$. -/
theorem exists_product_taylorIdempotent_one_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ {G M q : ℕ} {H₁ : Finset ℕ},
          H₁.Nonempty → (∀ h ∈ H₁, h < M) → HasFreqGapsGt G H₁ → M + G ≤ q →
          ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
            ∃ H₂ H : Finset ℕ, H = taylorProdSupport q H₁ H₂ ∧
              H₂.Nonempty ∧ H.Nonempty ∧ HasFreqGapsGt G H ∧
              (∀ x : UnitAddCircle,
                taylorIdempotent H x =
                  taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x)) ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H₂ (x : UnitAddCircle)‖) <
                ∫ x in E ∩ Set.Icc (-δ) δ,
                  ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ := by
  simpa only [zero_sub, zero_add, Real.rpow_one] using
    hasGapPeakingAt_one_zero.exists_product_taylorIdempotent hε

/-- $L^1$ specialization of `AddCircle.exists_product_taylorIdempotent_half`: unconditional $L^1$
product-dilation gap-idempotent assembly around $\alpha = 1 / 2$. -/
theorem exists_product_taylorIdempotent_one_half {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ {G M q : ℕ} {H₁ : Finset ℕ},
          H₁.Nonempty → (∀ h ∈ H₁, h < M) → HasFreqGapsGt G H₁ → M + G ≤ q →
          ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
            ∃ H₂ H : Finset ℕ, H = taylorProdSupport q H₁ H₂ ∧
              H₂.Nonempty ∧ H.Nonempty ∧ HasFreqGapsGt G H ∧
              (∀ x : UnitAddCircle,
                taylorIdempotent H x =
                  taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x)) ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H₂ (x : UnitAddCircle)‖) <
                ∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                  ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ := by
  simpa only [Real.rpow_one] using hasGapPeakingAt_one_half.exists_product_taylorIdempotent hε

end PeakingDichotomyCorollaries

end AddCircle
