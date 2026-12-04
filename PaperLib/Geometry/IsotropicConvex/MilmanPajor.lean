module

public import PaperLib.Geometry.IsotropicConvex.Isotropic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Brunn's Intersection Concavity and the Milman–Pajor Inequality

Coordinate-free theory of Brunn's intersection concavity principle, the reflection-intersection
volume profile $f_K(z) = \mathrm{vol}(K \cap (2z - K))$, interior barycenter membership, and the
Milman–Pajor symmetrizer volume inequality
$\mathrm{vol}\bigl((K - b(K)) \cap -(K - b(K))\bigr) \ge 2^{-\dim E}\,\mathrm{vol}(K)$ on
finite-dimensional real inner product spaces $E$.

## Main declarations

- **Brunn's intersection concavity**:
  `Convex.support_volume_real_inter_vadd_eq`,
  `Convex.support_volume_real_inter_vadd_rpow`,
  `Convex.support_volume_real_inter_vadd_rpow_eq_setOf_pos`,
  `Convex.concaveOn_setOf_nonempty_volume_real_inter_vadd_rpow`,
  `Convex.concaveOn_volume_real_inter_vadd_rpow`,
  `Convex.concaveOn_volume_real_inter_vadd_rpow_of_volume_ne_top`,
  `Convex.concaveOn_volume_real_inter_vadd_rpow_of_isBounded`,
  `Convex.concaveOn_volume_real_inter_vadd_rpow_of_isCompact`,
  `Convex.continuous_volume_real_inter_vadd`.
- **Reflection-intersection volume profile**:
  `Convex.reflectionInterVol`, `Convex.reflectionInterVol_def`,
  `Convex.reflectionInterVol_zero`, `Convex.reflectionInterVol_empty`,
  `Convex.reflectionInterVol_nonneg`, `Convex.reflectionInterVol_mono`,
  `Convex.reflectionInterVol_le_volume_real`, `Convex.reflectionInterVol_vadd`,
  `Convex.reflectionInterVol_neg_vadd_self`, `Convex.reflectionInterVol_eq_zero_of_notMem`,
  `Convex.support_reflectionInterVol_subset`,
  `Convex.continuous_reflectionInterVol_of_nullMeasurableSet`,
  `Convex.continuous_reflectionInterVol`,
  `Convex.integrable_reflectionInterVol_of_nullMeasurableSet`,
  `Convex.integrable_reflectionInterVol`,
  `Convex.integral_reflectionInterVol_of_nullMeasurableSet`,
  `Convex.integral_reflectionInterVol`, `Convex.setIntegral_reflectionInterVol`,
  `Convex.two_inv_pow_mul_reflectionInterVol_le_volume_real_inter_neg`,
  `Convex.convex_sep_le_reflectionInterVol`, `Convex.convex_setOf_le_reflectionInterVol`.
- **Barycenter membership & Milman–Pajor theorem**:
  `Convex.isBounded_of_volume_real_pos`, `Convex.barycenter_mem_interior`,
  `Convex.barycenter_mem`, `Convex.milman_pajor_volume_real_inter_neg`,
  `Convex.milman_pajor_volume_real_inter_neg_of_barycenter_eq_zero`,
  `Convex.two_inv_pow_mul_volume_real_le_reflectionInterVol_barycenter`,
  `Convex.exists_mem_two_inv_pow_mul_volume_real_le_reflectionInterVol`.
- **Concrete examples and sharpness witnesses**:
  `Convex.reflectionInterVol_Icc_two_four_barycenter`,
  `Convex.not_milman_pajor_unshifted_Icc_two_four`,
  `Convex.pos_milman_pajor_fullSimplex_two`,
  `Convex.not_milman_pajor_unshifted_fullSimplex_two`,
  `Convex.not_barycenter_mem_singleton_one`,
  `Convex.support_volume_real_inter_vadd_rpow_ne_of_finrank_zero`,
  `Convex.setIntegral_reflectionInterVol_ne_of_not_convex`.
-/

public section

open Filter MeasureTheory Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Brunn's intersection concavity principle -/

section BrunnIntersection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mem_vadd_iff_sub_mem (x y : E) (L : Set E) : y ∈ x +ᵥ L ↔ y - x ∈ L := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]

private lemma measure_vadd_set_eq (a : E) (s : Set E) : volume (a +ᵥ s) = volume s := by
  have hpre : a +ᵥ s = (fun y ↦ -a + y) ⁻¹' s := by
    ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_preimage]
  rw [hpre]; exact measure_preimage_add volume (-a) s

/-- The algebraic support of `x ↦ volume.real (K ∩ (x +ᵥ L))` is its strict positivity set. -/
theorem support_volume_real_inter_vadd_eq (K L : Set E) :
    Function.support (fun x : E ↦ volume.real (K ∩ (x +ᵥ L))) =
      {x : E | 0 < volume.real (K ∩ (x +ᵥ L))} := by
  ext x
  exact ⟨fun hx ↦ lt_of_le_of_ne measureReal_nonneg (Ne.symm hx), fun hx ↦ hx.ne'⟩

/-- In positive dimension `0 < Module.finrank ℝ E`, raising the intersection volume to the power
`(Module.finrank ℝ E : ℝ)⁻¹` preserves its algebraic support. -/
theorem support_volume_real_inter_vadd_rpow (hd : 0 < Module.finrank ℝ E) (K L : Set E) :
    Function.support
        (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) =
      Function.support (fun x : E ↦ volume.real (K ∩ (x +ᵥ L))) := by
  have hexp : ((Module.finrank ℝ E : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hd).ne'
  ext x
  simp only [Function.mem_support, ne_eq, Real.rpow_eq_zero measureReal_nonneg hexp]

/-- In positive dimension `0 < Module.finrank ℝ E`, the algebraic support of
`x ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)` equals
`{x : E | 0 < volume.real (K ∩ (x +ᵥ L))}`. -/
theorem support_volume_real_inter_vadd_rpow_eq_setOf_pos
    (hd : 0 < Module.finrank ℝ E) (K L : Set E) :
    Function.support
        (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) =
      {x : E | 0 < volume.real (K ∩ (x +ᵥ L))} :=
  (support_volume_real_inter_vadd_rpow hd K L).trans (support_volume_real_inter_vadd_eq K L)

/-- **Brunn's intersection concavity principle** on the nonempty-intersection locus: for convex sets
`K, L ⊆ E` whose translated intersections all have finite volume,
`x ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)` is concave on
`{x : E | (K ∩ (x +ᵥ L)).Nonempty}`. -/
theorem concaveOn_setOf_nonempty_volume_real_inter_vadd_rpow
    {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hfin : ∀ x : E, volume (K ∩ (x +ᵥ L)) ≠ ⊤) :
    ConcaveOn ℝ {x : E | (K ∩ (x +ᵥ L)).Nonempty}
      (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) := by
  let S : Set (E × E) := {p : E × E | p.2 ∈ K ∧ p.2 - p.1 ∈ L}
  have hS : Convex ℝ S := fun ⟨x₁, y₁⟩ ⟨hy₁, hxy₁⟩ ⟨x₂, y₂⟩ ⟨hy₂, hxy₂⟩ a b ha hb hab ↦
    ⟨hK hy₁ hy₂ ha hb hab, by
      change (a • y₁ + b • y₂) - (a • x₁ + b • x₂) ∈ L
      rw [show (a • y₁ + b • y₂) - (a • x₁ + b • x₂) = a • (y₁ - x₁) + b • (y₂ - x₂) by
        rw [smul_sub, smul_sub]; abel]
      exact hL hxy₁ hxy₂ ha hb hab⟩
  have hfib (x : E) : Prod.mk x ⁻¹' S = K ∩ (x +ᵥ L) := by
    ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_vadd_iff_sub_mem]
  have hfst : Prod.fst '' S = {x : E | (K ∩ (x +ᵥ L)).Nonempty} := by
    ext x
    exact ⟨fun ⟨⟨x', y⟩, ⟨hyK, hyL⟩, hx⟩ ↦ hx ▸ ⟨y, hyK, (mem_vadd_iff_sub_mem x' y L).mpr hyL⟩,
      fun ⟨y, hyK, hyL⟩ ↦ ⟨(x, y), ⟨hyK, (mem_vadd_iff_sub_mem x y L).mp hyL⟩, rfl⟩⟩
  have hconc := hS.concaveOn_volume_real_preimage_prodMk_rpow fun x ↦ hfib x ▸ hfin x
  rw [hfst] at hconc
  exact hconc.congr fun x _ ↦ by dsimp only; rw [hfib x]

/-- **Brunn's intersection concavity principle**: in positive dimension `0 < Module.finrank ℝ E`,
for convex sets `K, L ⊆ E` whose translated intersections have finite volume,
`x ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)` is concave on its support. -/
theorem concaveOn_volume_real_inter_vadd_rpow
    (hd : 0 < Module.finrank ℝ E) {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hfin : ∀ x : E, volume (K ∩ (x +ᵥ L)) ≠ ⊤) :
    ConcaveOn ℝ
      (Function.support fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
      (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) := by
  have hconc := concaveOn_setOf_nonempty_volume_real_inter_vadd_rpow hK hL hfin
  set F : E → ℝ := fun x ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  have hsub : Function.support F ⊆ {x : E | (K ∩ (x +ᵥ L)).Nonempty} := fun x hx ↦ by
    rw [support_volume_real_inter_vadd_rpow_eq_setOf_pos hd] at hx
    change 0 < volume.real (K ∩ (x +ᵥ L)) at hx
    by_contra hemp
    change ¬ (K ∩ (x +ᵥ L)).Nonempty at hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hx
    exact lt_irrefl 0 hx
  have hconv_supp : Convex ℝ (Function.support F) := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hpos₁ : 0 < F x₁ := lt_of_le_of_ne (Real.rpow_nonneg measureReal_nonneg _) (Ne.symm hx₁)
    have hpos₂ : 0 < F x₂ := lt_of_le_of_ne (Real.rpow_nonneg measureReal_nonneg _) (Ne.symm hx₂)
    have hle := hconc.2 (hsub hx₁) (hsub hx₂) ha hb hab
    simp only [smul_eq_mul] at hle
    have hsum : 0 < a * F x₁ + b * F x₂ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simpa [show b = 1 by linarith] using hpos₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hpos₁) (mul_nonneg hb hpos₂.le)
    exact (hsum.trans_le hle).ne'
  exact hconc.subset hsub hconv_supp

/-- Finite-volume specialization of `Convex.concaveOn_volume_real_inter_vadd_rpow`: `volume K ≠ ⊤`
automatically bounds every intersection `volume (K ∩ (x +ᵥ L))`. -/
theorem concaveOn_volume_real_inter_vadd_rpow_of_volume_ne_top
    (hd : 0 < Module.finrank ℝ E) {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hK_fin : volume K ≠ ⊤) :
    ConcaveOn ℝ
      (Function.support fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
      (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) :=
  concaveOn_volume_real_inter_vadd_rpow hd hK hL fun _ ↦
    ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left)

/-- Bounded-set specialization of `Convex.concaveOn_volume_real_inter_vadd_rpow`. -/
theorem concaveOn_volume_real_inter_vadd_rpow_of_isBounded
    (hd : 0 < Module.finrank ℝ E) {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hK_bdd : Bornology.IsBounded K) :
    ConcaveOn ℝ
      (Function.support fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
      (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) :=
  concaveOn_volume_real_inter_vadd_rpow_of_volume_ne_top hd hK hL hK_bdd.measure_lt_top.ne

/-- Compact-set specialization of `Convex.concaveOn_volume_real_inter_vadd_rpow`. -/
theorem concaveOn_volume_real_inter_vadd_rpow_of_isCompact
    (hd : 0 < Module.finrank ℝ E) {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hK_comp : IsCompact K) :
    ConcaveOn ℝ
      (Function.support fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
      (fun x : E ↦ volume.real (K ∩ (x +ᵥ L)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) :=
  concaveOn_volume_real_inter_vadd_rpow_of_isBounded hd hK hL hK_comp.isBounded

/-- Continuity of the translated intersection volume `x ↦ volume.real (K ∩ (x +ᵥ L))` for
null-measurable finite-volume sets `K, L ⊆ E`, proved via strong `L²` continuity of translation. -/
theorem continuous_volume_real_inter_vadd {K L : Set E}
    (hK : NullMeasurableSet K volume) (hL : NullMeasurableSet L volume)
    (hK_fin : volume K ≠ ⊤) (hL_fin : volume L ≠ ⊤) :
    Continuous (fun x : E ↦ volume.real (K ∩ (x +ᵥ L))) := by
  have hgK : MemLp (K.indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hK (1 : ℝ) (Or.inr hK_fin)
  have hgL : MemLp (L.indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hL (1 : ℝ) (Or.inr hL_fin)
  let fK : Lp ℝ 2 volume := hgK.toLp (K.indicator (fun _ : E ↦ (1 : ℝ)))
  let fL : Lp ℝ 2 volume := hgL.toLp (L.indicator (fun _ : E ↦ (1 : ℝ)))
  have hcont : Continuous (fun x : E ↦ ⟪fK, Measure.translateLp volume 2 (-x) fL⟫) :=
    continuous_const.inner
      ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) fL).comp continuous_neg)
  refine hcont.congr fun x ↦ ?_
  rw [L2.inner_def]
  have hfK : ⇑fK =ᵐ[volume] K.indicator (fun _ : E ↦ (1 : ℝ)) := hgK.coeFn_toLp
  have hfL : ⇑fL =ᵐ[volume] L.indicator (fun _ : E ↦ (1 : ℝ)) := hgL.coeFn_toLp
  have htr : ⇑(Measure.translateLp volume 2 (-x) fL) =ᵐ[volume]
      (x +ᵥ L).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := 2) (-x) fL,
      (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving.ae_eq_comp
        hfL] with y hy1 hy2
    rw [hy1, Function.comp_apply]; rw [Function.comp_apply, Function.comp_apply] at hy2; rw [hy2]
    have hiff : y ∈ x +ᵥ L ↔ y + (-x) ∈ L := by rw [mem_vadd_iff_sub_mem, sub_eq_add_neg]
    by_cases hy : y ∈ x +ᵥ L <;> [simp [hy, hiff.mp hy]; simp [hy, mt hiff.mpr hy]]
  have hae : (fun y ↦ ⟪fK y, (Measure.translateLp volume 2 (-x) fL) y⟫) =ᵐ[volume]
      (K ∩ (x +ᵥ L)).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hfK, htr] with y hyf hytr
    rw [hyf, hytr]; by_cases h1 : y ∈ K <;> by_cases h2 : y ∈ x +ᵥ L <;> simp [h1, h2]
  have hKL : NullMeasurableSet (K ∩ (x +ᵥ L)) volume :=
    hK.inter ((by ext y; simp [mem_vadd_iff_sub_mem, sub_eq_add_neg] :
        x +ᵥ L = (fun y ↦ y + (-x)) ⁻¹' L) ▸ hL.preimage
      (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving)
  obtain ⟨S, _, hS_meas, hS_ae⟩ := hKL.exists_measurable_superset_ae_eq
  have hind : (K ∩ (x +ᵥ L)).indicator (fun _ : E ↦ (1 : ℝ)) =ᵐ[volume]
      S.indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hS_ae] with y hy
    by_cases h : y ∈ K ∩ (x +ᵥ L) <;> simp [h, hy]
  rw [integral_congr_ae (hae.trans hind), integral_indicator_const _ hS_meas, smul_eq_mul, mul_one,
    measureReal_def, measureReal_def, measure_congr hS_ae]

end BrunnIntersection

/-! ### 2. Reflection-intersection volume profile -/

section ReflectionInterVol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma real_two_smul_eq_nsmul (z : E) : (2 : ℝ) • z = 2 • z := by
  rw [two_smul, two_smul]

/-- The **reflection-intersection volume profile** of `K ⊆ E` at `z ∈ E` is the real-valued volume
$f_K(z) = \mathrm{vol}\bigl(K \cap (2z - K)\bigr)$ of the intersection of `K` with its point
reflection across `z`. -/
@[expose] noncomputable def reflectionInterVol (K : Set E) (z : E) : ℝ :=
  volume.real (K ∩ ((2 • z) +ᵥ (-K)))

/-- Definitional unfolding of `Convex.reflectionInterVol`. -/
theorem reflectionInterVol_def (K : Set E) (z : E) :
    reflectionInterVol K z = volume.real (K ∩ ((2 • z) +ᵥ (-K))) := rfl

/-- At the origin, `Convex.reflectionInterVol` equals the symmetrizer volume
`volume.real (K ∩ -K)`. -/
@[simp, grind =]
theorem reflectionInterVol_zero (K : Set E) :
    reflectionInterVol K 0 = volume.real (K ∩ -K) := by
  rw [reflectionInterVol_def, smul_zero, zero_vadd]

/-- The reflection-intersection volume profile of the empty set is identically zero. -/
@[simp, grind =]
theorem reflectionInterVol_empty (z : E) : reflectionInterVol (∅ : Set E) z = 0 := by
  simp [reflectionInterVol_def]

/-- `Convex.reflectionInterVol` is pointwise nonnegative. -/
theorem reflectionInterVol_nonneg (K : Set E) (z : E) : 0 ≤ reflectionInterVol K z :=
  measureReal_nonneg

/-- Monotonicity of `Convex.reflectionInterVol` under set inclusion when the larger set has finite
measure. -/
theorem reflectionInterVol_mono {K L : Set E} (hKL : K ⊆ L) (hL : volume L ≠ ⊤) (z : E) :
    reflectionInterVol K z ≤ reflectionInterVol L z :=
  measureReal_mono (inter_subset_inter hKL (Set.vadd_set_mono (Set.neg_subset_neg.mpr hKL)))
    (ne_top_of_le_ne_top hL (measure_mono inter_subset_left))

/-- For a finite-measure set `K`, `Convex.reflectionInterVol` is bounded above by
`volume.real K`. -/
theorem reflectionInterVol_le_volume_real {K : Set E} (hK : volume K ≠ ⊤) (z : E) :
    reflectionInterVol K z ≤ volume.real K :=
  measureReal_mono inter_subset_left hK

/-- Joint translation invariance of `Convex.reflectionInterVol`: translating both `K` and `z` by
`a` leaves the reflection-intersection volume unchanged. -/
@[simp, grind =]
theorem reflectionInterVol_vadd (a : E) (K : Set E) (z : E) :
    reflectionInterVol (a +ᵥ K) (a + z) = reflectionInterVol K z := by
  have heq : (a +ᵥ K) ∩ ((2 • (a + z)) +ᵥ -(a +ᵥ K)) = a +ᵥ (K ∩ ((2 • z) +ᵥ (-K))) := by
    ext y
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg,
      neg_add_rev, neg_neg, two_smul]
    constructor
    · rintro ⟨hyK, hyR⟩
      refine ⟨hyK, ?_⟩
      convert hyR using 1
      abel
    · rintro ⟨hyK, hyR⟩
      refine ⟨hyK, ?_⟩
      convert hyR using 1
      abel
  rw [reflectionInterVol_def, reflectionInterVol_def, heq, measureReal_def, measureReal_def,
    measure_vadd_set_eq]

/-- Evaluating `Convex.reflectionInterVol` on the `-z`-translate at `0` recovers the value at
`z`. -/
theorem reflectionInterVol_neg_vadd_self (K : Set E) (z : E) :
    reflectionInterVol ((-z) +ᵥ K) 0 = reflectionInterVol K z := by
  have h := reflectionInterVol_vadd (-z) K z
  rwa [neg_add_cancel] at h

/-- For a convex set `K`, `Convex.reflectionInterVol K` vanishes outside `K`. -/
theorem reflectionInterVol_eq_zero_of_notMem {K : Set E} (hK : Convex ℝ K) {z : E} (hz : z ∉ K) :
    reflectionInterVol K z = 0 := by
  have hemp : K ∩ ((2 • z) +ᵥ (-K)) = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hyK, hyR⟩ ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, neg_add_rev, neg_neg,
      two_smul] at hyR
    have hmid := hK hyK hyR (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    have hmid_eq : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • (-y + (z + z)) = z := by
      rw [← smul_add, add_neg_cancel_left, ← two_smul ℝ z, smul_smul]
      norm_num
    exact hz (hmid_eq ▸ hmid)
  rw [reflectionInterVol_def, hemp, measureReal_empty]

/-- For a convex set `K`, the algebraic support of `Convex.reflectionInterVol K` is contained in
`K`. -/
theorem support_reflectionInterVol_subset {K : Set E} (hK : Convex ℝ K) :
    Function.support (reflectionInterVol K) ⊆ K := fun _ hz ↦ by
  by_contra hnot; exact hz (reflectionInterVol_eq_zero_of_notMem hK hnot)

/-- Continuity of `Convex.reflectionInterVol K` for any null-measurable finite-volume set `K`. -/
theorem continuous_reflectionInterVol_of_nullMeasurableSet {K : Set E}
    (hK : NullMeasurableSet K volume) (hK_fin : volume K ≠ ⊤) :
    Continuous (reflectionInterVol K) := by
  have hneg : NullMeasurableSet (-K) volume := by
    change NullMeasurableSet ((fun x : E ↦ -x) ⁻¹' K) volume
    exact hK.preimage (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hneg_fin : volume (-K) ≠ ⊤ := by rwa [Measure.measure_neg]
  have hψ := continuous_volume_real_inter_vadd hK hneg hK_fin hneg_fin
  exact (hψ.comp ((continuous_const : Continuous fun _ : E ↦ (2 : ℝ)).smul continuous_id)).congr
    fun z ↦ by
      change volume.real (K ∩ (((2 : ℝ) • z) +ᵥ (-K))) = reflectionInterVol K z
      rw [reflectionInterVol_def, real_two_smul_eq_nsmul]

/-- Continuity of `Convex.reflectionInterVol K` for any compact set `K ⊆ E`. -/
theorem continuous_reflectionInterVol {K : Set E} (hK : IsCompact K) :
    Continuous (reflectionInterVol K) :=
  continuous_reflectionInterVol_of_nullMeasurableSet
    hK.isClosed.measurableSet.nullMeasurableSet hK.measure_lt_top.ne

private lemma measurableSet_inter_vadd_neg {K : Set E} (hK : MeasurableSet K) (x : E) :
    MeasurableSet (K ∩ (x +ᵥ (-K))) := by
  have hpre : x +ᵥ (-K) = (fun y : E ↦ x - y) ⁻¹' K := by
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, neg_add_rev, neg_neg,
      mem_preimage, sub_eq_add_neg, add_comm]
  exact hK.inter (hpre ▸ (measurable_const.sub measurable_id) hK)

private lemma lintegral_prod_indicator_add {K : Set E} (hK : MeasurableSet K) :
    ∫⁻ p : E × E,
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)
      ∂(volume.prod volume) = volume K * volume K := by
  have hmeas : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) :=
    ((measurable_const.indicator hK).comp measurable_snd).mul
      ((measurable_const.indicator hK).comp (measurable_fst.sub measurable_snd))
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ y, ∫⁻ x, K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (x - y)
      = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * ∫⁻ x, K.indicator (1 : E → ℝ≥0∞) (x - y) :=
        lintegral_congr fun y ↦ lintegral_const_mul _
          ((measurable_const.indicator hK).comp (measurable_id.sub measurable_const))
    _ = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * volume K := lintegral_congr fun y ↦ by
        rw [lintegral_sub_right_eq_self (K.indicator (1 : E → ℝ≥0∞)) y, lintegral_indicator_one hK]
    _ = (∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y) * volume K :=
        lintegral_mul_const _ (measurable_const.indicator hK)
    _ = volume K * volume K := by rw [lintegral_indicator_one hK]

private lemma lintegral_volume_real_inter_vadd_neg {K : Set E} (hK : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) :
    ∫⁻ x : E, ENNReal.ofReal (volume.real (K ∩ (x +ᵥ (-K)))) = volume K * volume K := by
  have hval (x : E) : ENNReal.ofReal (volume.real (K ∩ (x +ᵥ (-K)))) =
      ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (x - y) := by
    rw [measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left))]
    have hEq : (fun y ↦ K.indicator (1 : E → ℝ≥0∞) y * K.indicator (1 : E → ℝ≥0∞) (x - y)) =
        (K ∩ (x +ᵥ (-K))).indicator (1 : E → ℝ≥0∞) := funext fun y ↦ by
      have hiff : y ∈ x +ᵥ (-K) ↔ x - y ∈ K := by
        simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
      by_cases h1 : y ∈ K <;> by_cases h2 : y ∈ x +ᵥ (-K)
      · simp [h1, h2, hiff.mp h2]
      · simp [h1, h2, mt hiff.mpr h2]
      · simp [h1]
      · simp [h1]
    rw [hEq, lintegral_indicator_one (measurableSet_inter_vadd_neg hK x)]
  simp_rw [hval]
  have hmeas : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * K.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) :=
    ((measurable_const.indicator hK).comp measurable_snd).mul
      ((measurable_const.indicator hK).comp (measurable_fst.sub measurable_snd))
  rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_indicator_add hK]

private lemma integrable_volume_real_inter_vadd_neg {K : Set E} (hK : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) :
    Integrable (fun x : E ↦ volume.real (K ∩ (x +ᵥ (-K)))) volume := by
  have hneg : NullMeasurableSet (-K) volume :=
    hK.nullMeasurableSet.preimage (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hneg_fin : volume (-K) ≠ ⊤ := by rwa [Measure.measure_neg]
  refine ⟨(continuous_volume_real_inter_vadd hK.nullMeasurableSet hneg hK_fin
      hneg_fin).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show (fun x : E ↦ ‖volume.real (K ∩ (x +ᵥ (-K)))‖ₑ) =
      fun x ↦ ENNReal.ofReal (volume.real (K ∩ (x +ᵥ (-K)))) from
      funext fun _ ↦ Real.eNorm_eq_ofReal measureReal_nonneg,
    lintegral_volume_real_inter_vadd_neg hK hK_fin]
  exact ENNReal.mul_lt_top hK_fin.lt_top hK_fin.lt_top

private lemma integral_volume_real_inter_vadd_neg {K : Set E} (hK : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) :
    ∫ x : E, volume.real (K ∩ (x +ᵥ (-K))) = (volume.real K) ^ 2 := by
  have heq := ofReal_integral_eq_lintegral_ofReal (integrable_volume_real_inter_vadd_neg hK hK_fin)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  rw [lintegral_volume_real_inter_vadd_neg hK hK_fin] at heq
  have h := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg), ENNReal.toReal_mul,
    ← measureReal_def, ← sq] at h

/-- Integrability of `Convex.reflectionInterVol K` for a measurable finite-volume set `K ⊆ E`. -/
theorem integrable_reflectionInterVol {K : Set E} (hK : MeasurableSet K)
    (hK_fin : volume K ≠ ⊤) : Integrable (reflectionInterVol K) volume := by
  let T : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (2 : ℝ) two_ne_zero).toContinuousLinearEquiv
  have hdet : LinearMap.det T.toLinearEquiv.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hmap : Measure.map T volume =
      ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet
  have hc0 : ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))).ne'
  have hemb := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff
    (μ := (volume : Measure E)) (g := fun x : E ↦ volume.real (K ∩ (x +ᵥ (-K))))
  rw [show (T.toHomeomorph.toMeasurableEquiv : E → E) = T from rfl, hmap,
    integrable_smul_measure hc0 ENNReal.ofReal_ne_top] at hemb
  exact (hemb.mp (integrable_volume_real_inter_vadd_neg hK hK_fin)).congr
    (Eventually.of_forall fun z ↦ by
      change volume.real (K ∩ (((2 : ℝ) • z) +ᵥ (-K))) = reflectionInterVol K z
      rw [reflectionInterVol_def, real_two_smul_eq_nsmul])

/-- **Global integral identity**: for any measurable finite-volume set `K ⊆ E`,
$\int_E f_K(z)\,\mathrm{d}z = 2^{-\dim E}\,|K|^2$. -/
theorem integral_reflectionInterVol {K : Set E} (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤) :
    ∫ z : E, reflectionInterVol K z =
      (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * (volume.real K) ^ 2 := by
  let T : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (2 : ℝ) two_ne_zero).toContinuousLinearEquiv
  have hdet_eq : LinearMap.det T.toLinearEquiv.toLinearMap = (2 : ℝ) ^ (Module.finrank ℝ E) := by
    change LinearMap.det ((2 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E)) = _
    simp
  have hdet_pos : 0 < LinearMap.det T.toLinearEquiv.toLinearMap := by
    rw [hdet_eq]; positivity
  have hmap : Measure.map T volume =
      ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet_pos.ne'
  have h1 := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := (volume : Measure E)) (fun x : E ↦ volume.real (K ∩ (x +ᵥ (-K))))
  rw [show (T.toHomeomorph.toMeasurableEquiv : E → E) = T from rfl, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_of_pos hdet_pos, hdet_eq, ← inv_pow,
    smul_eq_mul, integral_volume_real_inter_vadd_neg hK hK_fin] at h1
  refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans h1.symm
  change reflectionInterVol K z = volume.real (K ∩ (((2 : ℝ) • z) +ᵥ (-K)))
  rw [reflectionInterVol_def, real_two_smul_eq_nsmul]

/-- **Set-integral identity**: for any convex finite-volume set `K ⊆ E`,
$\int_K f_K(z)\,\mathrm{d}z = 2^{-\dim E}\,|K|^2$. -/
theorem setIntegral_reflectionInterVol {K : Set E} (hK : Convex ℝ K) (hK_fin : volume K ≠ ⊤) :
    ∫ z in K, reflectionInterVol K z =
      (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * (volume.real K) ^ 2 := by
  have hK_null : NullMeasurableSet K volume := hK.nullMeasurableSet volume
  obtain ⟨S, hSK, hS_meas, hS_ae⟩ := hK_null.exists_measurable_subset_ae_eq
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono hSK)
  have hcongr_vol : volume S = volume K := measure_congr hS_ae
  have hfun_ae : reflectionInterVol S =ᵐ[volume] reflectionInterVol K := by
    refine Eventually.of_forall fun z ↦ ?_
    rw [reflectionInterVol_def, reflectionInterVol_def, measureReal_def, measureReal_def]
    congr 1
    have hneg_ae : (-S : Set E) =ᵐ[volume] (-K : Set E) := by
      change ((fun x : E ↦ -x) ⁻¹' S : Set E) =ᵐ[volume] ((fun x : E ↦ -x) ⁻¹' K : Set E)
      exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.preimage_ae_eq hS_ae
    have hvadd_ae : ((2 • z) +ᵥ (-S) : Set E) =ᵐ[volume] ((2 • z) +ᵥ (-K) : Set E) := by
      have hpre (A : Set E) : (2 • z) +ᵥ A = (fun y : E ↦ y + -(2 • z)) ⁻¹' A := by
        ext y; simp [mem_vadd_iff_sub_mem, sub_eq_add_neg]
      rw [hpre, hpre]
      exact (measurePreserving_add_right volume (-(2 • z))).quasiMeasurePreserving.preimage_ae_eq
        hneg_ae
    exact measure_congr (hS_ae.inter hvadd_ae)
  have hind : S.indicator (reflectionInterVol K) =ᵐ[volume] reflectionInterVol K := by
    filter_upwards [hS_ae] with z hz
    by_cases hzK : z ∈ K
    · simp [hz.mpr hzK]
    · simp [mt hz.mp hzK, reflectionInterVol_eq_zero_of_notMem hK hzK]
  rw [Measure.restrict_congr_set hS_ae.symm, ← integral_indicator hS_meas,
    integral_congr_ae (hind.trans hfun_ae.symm), integral_reflectionInterVol hS_meas hS_fin,
    measureReal_def, hcongr_vol, ← measureReal_def]

/-- **Symmetrizer comparison bound**: for any convex set `K ⊆ E` of finite volume and any point
`z ∈ K ∩ -K`, $(2^{-1})^{\dim E}\,f_K(z) \le \mathrm{vol}(K \cap -K)$. -/
theorem two_inv_pow_mul_reflectionInterVol_le_volume_real_inter_neg
    {K : Set E} (hK : Convex ℝ K) (hK_fin : volume K ≠ ⊤) {z : E} (hz : z ∈ K ∩ -K) :
    (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * reflectionInterVol K z ≤ volume.real (K ∩ -K) := by
  let S : Set E := K ∩ ((2 • z) +ᵥ (-K))
  let Q : Set E := (2 : ℝ)⁻¹ • ((-z) +ᵥ S)
  have hQ_sub : Q ⊆ K ∩ -K := by
    rintro _ ⟨w, ⟨x, ⟨hxK, hxR⟩, rfl⟩, rfl⟩
    have hnzK : -z ∈ K := Set.mem_neg.mp hz.2
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, neg_add_rev, neg_neg,
      two_smul] at hxR
    refine ⟨?_, Set.mem_neg.mpr ?_⟩
    · have h1 := hK hnzK hxK (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      simpa [vadd_eq_add, smul_add] using h1
    · have h2 := hK hnzK hxR (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      convert h2 using 1
      simp only [vadd_eq_add]
      module
  have hQ_vol : volume.real Q =
      (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * reflectionInterVol K z := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
      measure_vadd_set_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def, ← reflectionInterVol_def]
  rw [← hQ_vol]
  exact measureReal_mono hQ_sub
    (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left))

/-- **Convexity of positive superlevel sets**: for any convex set `K ⊆ E` of finite volume and any
`t > 0`, the superlevel set `{z ∈ K | t ≤ reflectionInterVol K z}` is convex. -/
theorem convex_sep_le_reflectionInterVol
    {K : Set E} (hK : Convex ℝ K) (hK_fin : volume K ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    Convex ℝ {z ∈ K | t ≤ reflectionInterVol K z} := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hd0
    intro x _ y hy a b _ _ hab
    rw [Subsingleton.elim x y, ← add_smul, hab, one_smul]
    exact hy
  · have hconc := concaveOn_volume_real_inter_vadd_rpow_of_volume_ne_top hd hK hK.neg hK_fin
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨hK hz₁.1 hz₂.1 ha hb hab, ?_⟩
    set d : ℕ := Module.finrank ℝ E
    have hr_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd)
    have hz₁_vol : t ≤ volume.real (K ∩ (((2 : ℝ) • z₁) +ᵥ (-K))) := by
      rw [real_two_smul_eq_nsmul, ← reflectionInterVol_def]
      exact hz₁.2
    have hz₂_vol : t ≤ volume.real (K ∩ (((2 : ℝ) • z₂) +ᵥ (-K))) := by
      rw [real_two_smul_eq_nsmul, ← reflectionInterVol_def]
      exact hz₂.2
    have hx₁ : (2 : ℝ) • z₁ ∈ Function.support
        (fun x : E ↦ volume.real (K ∩ (x +ᵥ (-K))) ^ ((d : ℝ)⁻¹)) := by
      rw [support_volume_real_inter_vadd_rpow_eq_setOf_pos hd]
      exact ht.trans_le hz₁_vol
    have hx₂ : (2 : ℝ) • z₂ ∈ Function.support
        (fun x : E ↦ volume.real (K ∩ (x +ᵥ (-K))) ^ ((d : ℝ)⁻¹)) := by
      rw [support_volume_real_inter_vadd_rpow_eq_setOf_pos hd]
      exact ht.trans_le hz₂_vol
    have hle := hconc.2 hx₁ hx₂ ha hb hab
    simp only [smul_eq_mul] at hle
    have h1 : t ^ ((d : ℝ)⁻¹) ≤
        volume.real (K ∩ (((2 : ℝ) • z₁) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) :=
      Real.rpow_le_rpow ht.le hz₁_vol hr_pos.le
    have h2 : t ^ ((d : ℝ)⁻¹) ≤
        volume.real (K ∩ (((2 : ℝ) • z₂) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) :=
      Real.rpow_le_rpow ht.le hz₂_vol hr_pos.le
    have hlow : t ^ ((d : ℝ)⁻¹) ≤
        volume.real (K ∩ ((a • ((2 : ℝ) • z₁) + b • ((2 : ℝ) • z₂)) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) := by
      calc t ^ ((d : ℝ)⁻¹)
          = a * t ^ ((d : ℝ)⁻¹) + b * t ^ ((d : ℝ)⁻¹) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * volume.real (K ∩ (((2 : ℝ) • z₁) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) +
              b * volume.real (K ∩ (((2 : ℝ) • z₂) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        _ ≤ volume.real
              (K ∩ ((a • ((2 : ℝ) • z₁) + b • ((2 : ℝ) • z₂)) +ᵥ (-K))) ^ ((d : ℝ)⁻¹) := hle
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hlow d
    rw [Real.rpow_inv_natCast_pow ht.le hd.ne',
      Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'] at hpow
    have hcomb : a • ((2 : ℝ) • z₁) + b • ((2 : ℝ) • z₂) = 2 • (a • z₁ + b • z₂) := by
      rw [← real_two_smul_eq_nsmul]
      module
    rwa [hcomb, ← reflectionInterVol_def] at hpow

/-- Global superlevel-set convexity: for any convex set `K ⊆ E` of finite volume and `t > 0`,
`{z : E | t ≤ reflectionInterVol K z}` coincides with `{z ∈ K | t ≤ reflectionInterVol K z}` and
is convex. -/
theorem convex_setOf_le_reflectionInterVol
    {K : Set E} (hK : Convex ℝ K) (hK_fin : volume K ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    Convex ℝ {z : E | t ≤ reflectionInterVol K z} := by
  have heq : {z : E | t ≤ reflectionInterVol K z} = {z ∈ K | t ≤ reflectionInterVol K z} := by
    ext z; refine ⟨fun hz ↦ ⟨?_, hz⟩, fun hz ↦ hz.2⟩
    by_contra hnot
    change t ≤ reflectionInterVol K z at hz
    linarith [reflectionInterVol_eq_zero_of_notMem hK hnot]
  rw [heq]; exact convex_sep_le_reflectionInterVol hK hK_fin ht

end ReflectionInterVol

/-! ### 3. Barycenter membership and the Milman–Pajor theorem -/

section MilmanPajor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma nonempty_interior_of_volume_real_pos {K : Set E} (hK : Convex ℝ K)
    (hvol : 0 < volume.real K) : (interior K).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hnull : volume K = 0 := measure_mono_null (subset_affineSpan ℝ K)
    (Measure.addHaar_affineSubspace volume (affineSpan ℝ K) fun htop ↦
      (hK.interior_nonempty_iff_affineSpan_eq_top.mpr htop).ne_empty hne)
  simp [measureReal_def, hnull] at hvol

/-- Every convex subset `K ⊆ E` of strictly positive finite volume (`0 < volume.real K`) is
automatically bounded. -/
theorem isBounded_of_volume_real_pos {K : Set E} (hK : Convex ℝ K) (hvol : 0 < volume.real K) :
    Bornology.IsBounded K := by
  have hfin : volume K ≠ ⊤ := fun ht ↦ by simp [measureReal_def, ht] at hvol
  obtain ⟨x₀, hx₀⟩ := nonempty_interior_of_volume_real_pos hK hvol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hv_pos : 0 < volume.real (Metric.ball (0 : E) (r / 2)) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (half_pos hr)⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let N : ℕ := Nat.floor (volume.real K / volume.real (Metric.ball (0 : E) (r / 2))) + 1
  have hN_gt : volume.real K < (N : ℝ) * volume.real (Metric.ball (0 : E) (r / 2)) := by
    have hlt : volume.real K / volume.real (Metric.ball (0 : E) (r / 2)) < (N : ℝ) := by
      dsimp only [N]; push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hv_pos).mp hlt
  refine Metric.isBounded_closedBall (x := (0 : E)) (r := ‖x₀‖ + 2 * (N : ℝ) * r) |>.subset
    fun y hy ↦ mem_closedBall_zero_iff.mpr ?_
  suffices hdist : ‖y - x₀‖ ≤ 2 * (N : ℝ) * r by
    have := norm_add_le x₀ (y - x₀)
    rw [add_sub_cancel] at this
    linarith
  by_contra hgt
  push Not at hgt
  set L : ℝ := ‖y - x₀‖
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hgt
  let c : Fin N → E := fun k ↦ x₀ + (((k.val + 1 : ℝ) * r) / L) • (y - x₀)
  let B : Fin N → Set E := fun k ↦ Metric.ball (c k) (r / 2)
  have hB_sub (k : Fin N) : B k ⊆ K := fun z hz ↦ by
    set tk : ℝ := ((k.val + 1 : ℝ) * r) / L
    have htk_pos : 0 < tk := by positivity
    have htk_le : tk ≤ 1 / 2 := by
      have hkN : (k.val + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      rw [div_le_iff₀ hL_pos]
      nlinarith
    have h1_pos : 0 < 1 - tk := by linarith
    let w : E := x₀ + (1 - tk)⁻¹ • (z - c k)
    have hw_ball : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show w - x₀ = (1 - tk)⁻¹ • (z - c k) by simp [w],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1_pos.le)]
      have hzc : ‖z - c k‖ < r / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
      rw [inv_mul_lt_iff₀ h1_pos]
      nlinarith
    have hcomb : (1 - tk) • w + tk • y = z := by
      have h1 : (1 - tk) • w = (1 - tk) • x₀ + (z - c k) := by
        simp only [w, smul_add, smul_inv_smul₀ h1_pos.ne']
      have h2 : c k = (1 - tk) • x₀ + tk • y := by
        simp only [c, tk, sub_smul, one_smul, smul_sub]
        abel
      rw [h1, h2]
      abel
    exact hcomb ▸ hK (interior_subset (hball hw_ball)) hy h1_pos.le htk_pos.le
      (sub_add_cancel 1 tk)
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hcdiff : c i - c j = ((((i.val : ℝ) - (j.val : ℝ)) * r) / L) • (y - x₀) := by
      simp only [c, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; ring
    rw [hcdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL_pos,
      div_mul_cancel₀ _ hL_pos.ne', abs_mul, abs_of_pos hr]
    have hij_ge : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
        have : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt'))]
        have : (j.val + 1 : ℝ) ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hgt'
        linarith
    nlinarith
  have hunion_sub : (⋃ k : Fin N, B k) ⊆ K := iUnion_subset hB_sub
  have hvol_union : volume (⋃ k : Fin N, B k) =
      (N : ℝ≥0∞) * volume (Metric.ball (0 : E) (r / 2)) := by
    rw [measure_iUnion hdisj fun _ ↦ Metric.isOpen_ball.measurableSet, tsum_fintype]
    have htr (k : Fin N) : volume (B k) = volume (Metric.ball (0 : E) (r / 2)) := by
      have heq : B k = (c k) +ᵥ Metric.ball (0 : E) (r / 2) := by
        ext z
        simp [B, Metric.mem_ball, dist_eq_norm, vadd_eq_add, sub_eq_add_neg, add_comm]
      rw [heq, measure_vadd_set_eq]
    simp [htr]
  have hle_vol := ENNReal.toReal_mono hfin (hvol_union ▸ measure_mono hunion_sub)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at hle_vol
  linarith

private lemma integrableOn_id_of_isBounded {K : Set E} (hK_bdd : Bornology.IsBounded K) :
    IntegrableOn (fun x : E ↦ x) K volume := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  exact (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
    hR

/-- For any convex set `K ⊆ E` with `0 < volume.real K`, its barycenter lies in the interior of
`K`. -/
theorem barycenter_mem_interior {K : Set E} (hK : Convex ℝ K) (hvol : 0 < volume.real K) :
    barycenter K ∈ interior K := by
  have hbdd : Bornology.IsBounded K := isBounded_of_volume_real_pos hK hvol
  have hint_id : IntegrableOn (fun x : E ↦ x) K volume := integrableOn_id_of_isBounded hbdd
  let K₀ : Set E := (-barycenter K) +ᵥ K
  have hK₀_conv : Convex ℝ K₀ := hK.vadd (-barycenter K)
  have hvol₀ : volume.real K₀ = volume.real K := by
    rw [measureReal_def, measureReal_def, measure_vadd_set_eq]
  have hvol₀_pos : 0 < volume.real K₀ := hvol₀ ▸ hvol
  have hbar₀ : barycenter K₀ = 0 := barycenter_vadd_neg_barycenter hvol hint_id
  have hcen₀ : ∫ y in K₀, y = 0 := by
    rw [barycenter_def] at hbar₀
    exact (smul_eq_zero.mp hbar₀).resolve_left (inv_ne_zero hvol₀_pos.ne')
  have hint₀_id : IntegrableOn (fun y : E ↦ y) K₀ volume :=
    integrableOn_id_of_isBounded (hbdd.vadd (-barycenter K))
  have hne_int₀ : (interior K₀).Nonempty := nonempty_interior_of_volume_real_pos hK₀_conv hvol₀_pos
  have h0_mem : (0 : E) ∈ interior K₀ := by
    by_contra h0_not
    obtain ⟨f, hf⟩ :=
      geometric_hahn_banach_point_open hK₀_conv.interior isOpen_interior h0_not
    rw [map_zero] at hf
    have hcl : closure (interior K₀) = closure K₀ :=
      hK₀_conv.closure_interior_eq_closure_of_nonempty_interior hne_int₀
    have hf_nonneg : ∀ y ∈ K₀, 0 ≤ f y := fun y hy ↦ by
      have hsub : interior K₀ ⊆ {z : E | 0 ≤ f z} := fun z hz ↦ (hf z hz).le
      exact closure_minimal hsub (isClosed_le continuous_const f.continuous)
        (hcl.symm ▸ subset_closure hy)
    have hf_int : IntegrableOn (fun y : E ↦ f y) K₀ volume := f.integrable_comp hint₀_id
    have hf_int_zero : ∫ y in K₀, f y = 0 := by
      rw [f.integral_comp_comm hint₀_id, hcen₀, map_zero]
    obtain ⟨S, hSK₀, hS_meas, hS_ae⟩ :=
      (hK₀_conv.nullMeasurableSet volume).exists_measurable_subset_ae_eq
    have hf_nn_ae : 0 ≤ᵐ[volume.restrict K₀] fun y : E ↦ f y := by
      rw [Measure.restrict_congr_set hS_ae.symm]
      exact ae_restrict_of_forall_mem hS_meas fun y hy ↦ hf_nonneg y (hSK₀ hy)
    have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hf_nn_ae hf_int).mp hf_int_zero
    have hint_null : volume (interior K₀) = 0 := by
      have hres : (volume.restrict K₀) {y : E | f y ≠ 0} = 0 := hzero_ae
      rw [Measure.restrict_congr_set hS_ae.symm, Measure.restrict_apply' hS_meas] at hres
      have hsub_int : interior K₀ ⊆ ({y : E | f y ≠ 0} ∩ S) ∪ (K₀ \ S) := fun y hy ↦ by
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨(hf y hy).ne', hyS⟩
        · exact Or.inr ⟨interior_subset hy, hyS⟩
      have hdiff_null : volume (K₀ \ S) = 0 := by
        have := ae_eq_set.mp hS_ae.symm
        exact this.1
      exact measure_mono_null hsub_int (measure_union_null hres hdiff_null)
    exact (isOpen_interior.measure_pos volume hne_int₀).ne' hint_null
  rwa [interior_vadd, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero] at h0_mem

/-- For any convex set `K ⊆ E` with `0 < volume.real K`, its barycenter belongs to `K`. -/
theorem barycenter_mem {K : Set E} (hK : Convex ℝ K) (hvol : 0 < volume.real K) :
    barycenter K ∈ K :=
  interior_subset (barycenter_mem_interior hK hvol)

private lemma linear_moment_inter_vadd_neg_eq_zero {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hcen : ∫ y in K₀, y = 0) (ℓ : StrongDual ℝ E) :
    ∫ x : E, ℓ x * volume.real (K₀ ∩ (x +ᵥ (-K₀))) = 0 := by
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.isClosed.measurableSet
  have hfin : volume K₀ ≠ ⊤ := hK₀_comp.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E)
  let F : E × E → ℝ := fun p ↦
    ℓ p.1 * (K₀.indicator (1 : E → ℝ) p.2 * K₀.indicator (1 : E → ℝ) (p.1 - p.2))
  have hlhs : ∫ x : E, ℓ x * volume.real (K₀ ∩ (x +ᵥ (-K₀))) = ∫ x, ∫ y, F (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hind_eq : (fun y : E ↦
        K₀.indicator (1 : E → ℝ) y * K₀.indicator (1 : E → ℝ) (x - y)) =
        (K₀ ∩ (x +ᵥ (-K₀))).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
      have hiff : y ∈ x +ᵥ (-K₀) ↔ x - y ∈ K₀ := by
        simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
      by_cases h1 : y ∈ K₀ <;> by_cases h2 : y ∈ x +ᵥ (-K₀)
      · simp [h1, h2, hiff.mp h2]
      · simp [h1, h2, mt hiff.mpr h2]
      · simp [h1]
      · simp [h1]
    have hvol_eq : volume.real (K₀ ∩ (x +ᵥ (-K₀))) =
        ∫ y : E, K₀.indicator (1 : E → ℝ) y * K₀.indicator (1 : E → ℝ) (x - y) := by
      rw [hind_eq, integral_indicator_const _ (measurableSet_inter_vadd_neg hK₀_meas x),
        smul_eq_mul, mul_one]
    rw [hvol_eq, ← integral_const_mul]
  have hF_int : Integrable F (volume.prod volume) := by
    have hmeas : Measurable F :=
      (ℓ.continuous.comp continuous_fst).measurable.mul
        (((measurable_const.indicator hK₀_meas).comp measurable_snd).mul
          ((measurable_const.indicator hK₀_meas).comp (measurable_fst.sub measurable_snd)))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    let C : ℝ := ‖ℓ‖ * (2 * max R 0)
    have hpm : Measurable (fun p : E × E ↦
        K₀.indicator (1 : E → ℝ≥0∞) p.2 * K₀.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) :=
      ((measurable_const.indicator hK₀_meas).comp measurable_snd).mul
        ((measurable_const.indicator hK₀_meas).comp (measurable_fst.sub measurable_snd))
    have hbound : ∀ p : E × E, ‖F p‖ₑ ≤ ENNReal.ofReal C *
        (K₀.indicator (1 : E → ℝ≥0∞) p.2 * K₀.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) := by
      rintro ⟨x, y⟩
      by_cases hy : y ∈ K₀
      · by_cases hxy : x - y ∈ K₀
        · have hx_norm : ‖x‖ ≤ 2 * max R 0 := by
            have h1 := norm_add_le y (x - y)
            rw [add_sub_cancel] at h1
            linarith [(mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0),
              (mem_closedBall_zero_iff.mp (hR hxy)).trans (le_max_left R 0)]
          simp only [F, hy, hxy, indicator_of_mem, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((ℓ.le_opNorm x).trans
            (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg ℓ)))
        · simp [F, hy, hxy]
      · simp [F, hy]
    calc ∫⁻ p, ‖F p‖ₑ ∂(volume.prod volume)
        ≤ ∫⁻ p, ENNReal.ofReal C *
            (K₀.indicator (1 : E → ℝ≥0∞) p.2 * K₀.indicator (1 : E → ℝ≥0∞) (p.1 - p.2))
            ∂(volume.prod volume) := lintegral_mono hbound
      _ = ENNReal.ofReal C * (volume K₀ * volume K₀) := by
          rw [lintegral_const_mul _ hpm, lintegral_prod_indicator_add hK₀_meas]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hfin.lt_top hfin.lt_top)
  have hℓ_int : IntegrableOn (fun w : E ↦ ℓ w) K₀ volume :=
    ℓ.integrable_comp (integrableOn_id_of_isBounded hK₀_comp.isBounded)
  have hℓ_zero : ∫ w in K₀, ℓ w = 0 := by
    rw [ℓ.integral_comp_comm (integrableOn_id_of_isBounded hK₀_comp.isBounded), hcen, map_zero]
  rw [hlhs, integral_integral_swap hF_int]
  have hinner (y : E) : ∫ x, F (x, y) = K₀.indicator (fun y ↦ volume.real K₀ * ℓ y) y := by
    by_cases hy : y ∈ K₀
    · simp only [hy, indicator_of_mem]
      rw [show (fun x ↦ F (x, y)) = fun x ↦ ℓ x * K₀.indicator (1 : E → ℝ) (x - y) from
          funext fun x ↦ by simp [F, hy],
        ← integral_add_right_eq_self (fun w ↦ ℓ w * K₀.indicator (1 : E → ℝ) (w - y)) y,
        show (fun w : E ↦ ℓ (w + y) * K₀.indicator (1 : E → ℝ) (w + y - y)) =
          K₀.indicator (fun w : E ↦ ℓ w + ℓ y) from funext fun w ↦ by
            rw [add_sub_cancel_right, map_add]; by_cases hw : w ∈ K₀ <;> simp [hw],
        integral_indicator hK₀_meas,
        integral_add hℓ_int (integrableOn_const hfin), hℓ_zero, zero_add, setIntegral_const,
        smul_eq_mul]
    · simp [F, hy]
  simp_rw [hinner]
  rw [integral_indicator hK₀_meas, integral_const_mul, hℓ_zero, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_dual_log_le_at_zero {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ0_pos : 0 < ψ 0) (hlog_conc : ConcaveOn ℝ {x : E | 0 < ψ x} (fun x ↦ Real.log (ψ x))) :
    ∃ ℓ : StrongDual ℝ E, ∀ x : E, 0 < ψ x → Real.log (ψ x) ≤ Real.log (ψ 0) + ℓ x := by
  let S : Set E := {x : E | 0 < ψ x}
  have hS_open : IsOpen S := isOpen_lt continuous_const hψ_cont
  have hS_conv : Convex ℝ S := hlog_conc.1
  have h0S : (0 : E) ∈ S := hψ0_pos
  have hlog_cont : ContinuousOn (fun x : E ↦ Real.log (ψ x)) S :=
    hψ_cont.continuousOn.log fun _ hx ↦ ne_of_gt hx
  let H : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ S ∧ p.2 < Real.log (ψ p.1)}
  have hH_conv : Convex ℝ H := fun p hp q hq a b ha hb hab ↦ by
    refine ⟨hS_conv hp.1 hq.1 ha hb hab, ?_⟩
    have hc := hlog_conc.2 hp.1 hq.1 ha hb hab
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hc ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_smul, zero_add, one_mul, one_smul]; exact hq.2
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
        (mul_le_mul_of_nonneg_left hq.2.le hb)).trans_le hc
  have hH_open : IsOpen H := by
    have hcd : ContinuousOn (fun p : E × ℝ ↦ Real.log (ψ p.1) - p.2) (S ×ˢ Set.univ) :=
      (hlog_cont.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).sub
        continuous_snd.continuousOn
    rw [show H = (S ×ˢ (Set.univ : Set ℝ)) ∩
        (fun p : E × ℝ ↦ Real.log (ψ p.1) - p.2) ⁻¹' Ioi 0 by ext p; simp [H, sub_pos]]
    exact hcd.isOpen_inter_preimage (hS_open.prod isOpen_univ) isOpen_Ioi
  have h0_not : ((0 : E), Real.log (ψ 0)) ∉ H := fun h ↦ lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hH_conv hH_open h0_not
  have hf_sub := hf ((0 : E), Real.log (ψ 0) - 1) ⟨h0S, by linarith⟩
  have hc_pos : 0 < -f ((0 : E), (1 : ℝ)) := by
    have hdecomp : ((0 : E), Real.log (ψ 0) - 1) =
        ((0 : E), Real.log (ψ 0)) - ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_sub] at hf_sub; linarith
  set c : ℝ := -f ((0 : E), (1 : ℝ))
  let ι : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let ℓ : StrongDual ℝ E := c⁻¹ • (f.comp ι)
  refine ⟨ℓ, fun x hx ↦ ?_⟩
  have hfx_eq (y : ℝ) : f (x, y) = f (x, 0) - y * c := by
    have hdecomp : (x, y) = (x, (0 : ℝ)) + y • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul]; simp only [c]; ring
  have hf0_eq : f ((0 : E), Real.log (ψ 0)) = -(Real.log (ψ 0) * c) := by
    have hdecomp : ((0 : E), Real.log (ψ 0)) = Real.log (ψ 0) • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_smul, smul_eq_mul]; simp only [c]; ring
  have hℓ_eq : ℓ x = c⁻¹ * f (x, 0) := by simp [ℓ, ι]
  by_contra hlt; push Not at hlt
  let y : ℝ := (Real.log (ψ 0) + ℓ x + Real.log (ψ x)) / 2
  have hfy := hf (x, y) ⟨hx, by dsimp only [y]; linarith⟩
  rw [hfx_eq y, hf0_eq] at hfy
  have hmul := mul_lt_mul_of_pos_left (by linarith : y * c < Real.log (ψ 0) * c + f (x, 0))
    (inv_pos.mpr hc_pos)
  have hl : c⁻¹ * (y * c) = y := by field_simp [hc_pos.ne']
  have hr : c⁻¹ * (Real.log (ψ 0) * c + f (x, 0)) = Real.log (ψ 0) + c⁻¹ * f (x, 0) := by
    field_simp [hc_pos.ne']
  rw [hl, hr, ← hℓ_eq] at hmul
  dsimp only [y] at hmul; linarith

/-- **Milman–Pajor inequality** (Milman–Pajor, 2000): for every compact convex set `K ⊆ E`,
translating `K` by `-Convex.barycenter K` yields a central intersection of volume at least
$2^{-\dim E}\,\mathrm{vol}(K)$. -/
theorem milman_pajor_volume_real_inter_neg
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) :
    (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * volume.real K ≤
      volume.real (((-barycenter K) +ᵥ K) ∩ -((-barycenter K) +ᵥ K)) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (s := K)) with hvol0 | hvol_pos
  · rw [← hvol0, mul_zero]; exact measureReal_nonneg
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hd0
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (μ := volume) fun h ↦ by
      rw [measureReal_def, h, ENNReal.toReal_zero] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    have hK_univ : K = Set.univ := Subsingleton.eq_univ_of_nonempty ⟨x₀, hx₀⟩
    have hK₀_univ : (-barycenter K) +ᵥ K = Set.univ :=
      Subsingleton.eq_univ_of_nonempty ⟨(-barycenter K) +ᵥ x₀, vadd_mem_vadd_set hx₀⟩
    rw [hd0, pow_zero, one_mul, hK₀_univ, hK_univ, Set.neg_univ, inter_self]
  set d : ℕ := Module.finrank ℝ E
  let K₀ : Set E := (-barycenter K) +ᵥ K
  have hK₀_conv : Convex ℝ K₀ := hK_conv.vadd (-barycenter K)
  have hK₀_comp : IsCompact K₀ := hK_comp.vadd (-barycenter K)
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.isClosed.measurableSet
  have hK₀_fin : volume K₀ ≠ ⊤ := hK₀_comp.measure_lt_top.ne
  have hvol₀ : volume.real K₀ = volume.real K := by
    rw [measureReal_def, measureReal_def, measure_vadd_set_eq]
  have hvol₀_pos : 0 < volume.real K₀ := hvol₀ ▸ hvol_pos
  have hbar₀ : barycenter K₀ = 0 :=
    barycenter_vadd_neg_barycenter hvol_pos (integrableOn_id_of_isBounded hK_comp.isBounded)
  have hcen₀ : ∫ y in K₀, y = 0 := by
    rw [barycenter_def] at hbar₀
    exact (smul_eq_zero.mp hbar₀).resolve_left (inv_ne_zero hvol₀_pos.ne')
  have h0_int : (0 : E) ∈ interior K₀ := hbar₀ ▸ barycenter_mem_interior hK₀_conv hvol₀_pos
  set ψ : E → ℝ := fun x ↦ volume.real (K₀ ∩ (x +ᵥ (-K₀)))
  have hψ_cont : Continuous ψ :=
    continuous_volume_real_inter_vadd hK₀_meas.nullMeasurableSet
      (hK₀_meas.nullMeasurableSet.preimage
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving)
      hK₀_fin (by rwa [Measure.measure_neg])
  have hψ0_eq : ψ 0 = volume.real (K₀ ∩ -K₀) := by simp [ψ]
  have hψ0_pos : 0 < ψ 0 := by
    rw [hψ0_eq]
    have h0_neg : (0 : E) ∈ interior (-K₀) :=
      interior_maximal (Set.neg_subset_neg.mpr interior_subset) isOpen_interior.neg
        (by simpa using h0_int)
    have hne : (interior (K₀ ∩ -K₀)).Nonempty :=
      ⟨0, by rw [interior_inter]; exact ⟨h0_int, h0_neg⟩⟩
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset)).ne'
      (ne_top_of_le_ne_top hK₀_fin (measure_mono inter_subset_left))
  have hlog_conc : ConcaveOn ℝ {x : E | 0 < ψ x} (fun x ↦ Real.log (ψ x)) := by
    have hg_conc := concaveOn_volume_real_inter_vadd_rpow_of_isCompact hd hK₀_conv hK₀_conv.neg
      hK₀_comp
    rw [support_volume_real_inter_vadd_rpow_eq_setOf_pos hd] at hg_conc
    refine ⟨hg_conc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set g : E → ℝ := fun z ↦ (ψ z) ^ ((d : ℝ)⁻¹)
    have hgx : 0 < g x := Real.rpow_pos_of_pos hx _
    have hgy : 0 < g y := Real.rpow_pos_of_pos hy _
    have hcomb_pos : 0 < a * g x + b * g y := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simpa [show b = 1 by linarith] using hgy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hgx) (mul_nonneg hb hgy.le)
    have hgle : a * g x + b * g y ≤ g (a • x + b • y) := by
      simpa only [smul_eq_mul] using hg_conc.2 hx hy ha hb hab
    have hlog1 : a * Real.log (g x) + b * Real.log (g y) ≤ Real.log (a * g x + b * g y) := by
      simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hgx hgy ha hb hab
    have hlog_g : a * Real.log (g x) + b * Real.log (g y) ≤ Real.log (g (a • x + b • y)) :=
      hlog1.trans (Real.log_le_log hcomb_pos hgle)
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hlog_eq {z : E} (hz : 0 < ψ z) : Real.log (ψ z) = (d : ℝ) * Real.log (g z) := by
      dsimp only [g]; rw [Real.log_rpow hz, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    have hxy : 0 < ψ (a • x + b • y) := hg_conc.1 hx hy ha hb hab
    rw [hlog_eq hx, hlog_eq hy, hlog_eq hxy]
    have hmul := mul_le_mul_of_nonneg_left hlog_g (Nat.cast_nonneg (α := ℝ) d)
    linarith
  obtain ⟨ℓ, hℓ⟩ := exists_dual_log_le_at_zero hψ_cont hψ0_pos hlog_conc
  let D : Set E := (2 : ℝ) • K₀
  have hD_comp : IsCompact D := hK₀_comp.smul 2
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hD_fin : volume D ≠ ⊤ := hD_comp.measure_lt_top.ne
  have hψ_off_D : ∀ x ∉ D, ψ x = 0 := fun x hxD ↦ by
    have h0 := reflectionInterVol_eq_zero_of_notMem hK₀_conv fun hmem : (2 : ℝ)⁻¹ • x ∈ K₀ ↦
      hxD ⟨(2 : ℝ)⁻¹ • x, hmem, by dsimp only; rw [smul_smul]; norm_num⟩
    rw [reflectionInterVol_def, ← real_two_smul_eq_nsmul, smul_smul] at h0
    simpa [ψ] using h0
  have hvol_D : volume.real D = (2 : ℝ) ^ d * volume.real K₀ := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume zero_le_two K₀, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  have hint_D_ψ : ∫ x in D, ψ x = (volume.real K₀) ^ 2 := by
    have hind : D.indicator ψ = ψ := funext fun x ↦ by
      by_cases hx : x ∈ D <;> [simp [hx]; simp [hx, hψ_off_D x hx]]
    rw [← integral_indicator hD_meas, hind, integral_volume_real_inter_vadd_neg hK₀_meas hK₀_fin]
  have hint_D_ℓψ : ∫ x in D, ℓ x * ψ x = 0 := by
    have hind : D.indicator (fun x ↦ ℓ x * ψ x) = fun x ↦ ℓ x * ψ x := funext fun x ↦ by
      by_cases hx : x ∈ D <;> [simp [hx]; simp [hx, hψ_off_D x hx]]
    rw [← integral_indicator hD_meas, hind, linear_moment_inter_vadd_neg_eq_zero hK₀_comp hcen₀ ℓ]
  set c₀ : ℝ := (2 : ℝ)⁻¹ ^ d * volume.real K₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hpt : ∀ x ∈ D,
      ψ x * Real.log c₀ + (ψ x - c₀) ≤ ψ x * Real.log (ψ 0) + ℓ x * ψ x := fun x _ ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ ψ x from measureReal_nonneg) with h0 | hx_pos
    · rw [← h0]; linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hc₀_pos hx_pos)
      rw [Real.log_div hc₀_pos.ne' hx_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have h3 : ψ x * (c₀ / ψ x - 1) = c₀ - ψ x := by field_simp [hx_pos.ne']
      have h4 := mul_le_mul_of_nonneg_left (hℓ x hx_pos) hx_pos.le
      linarith
  have hLHS_int : IntegrableOn (fun x ↦ ψ x * Real.log c₀ + (ψ x - c₀)) D volume :=
    ((hψ_cont.mul continuous_const).add (hψ_cont.sub continuous_const)).continuousOn
      |>.integrableOn_compact hD_comp
  have hRHS_int : IntegrableOn (fun x ↦ ψ x * Real.log (ψ 0) + ℓ x * ψ x) D volume :=
    ((hψ_cont.mul continuous_const).add (ℓ.continuous.mul hψ_cont)).continuousOn
      |>.integrableOn_compact hD_comp
  have hmono := setIntegral_mono_on hLHS_int hRHS_int hD_meas hpt
  have hψ_D_int : IntegrableOn ψ D volume := hψ_cont.continuousOn.integrableOn_compact hD_comp
  have hLHS_eval : ∫ x in D, (ψ x * Real.log c₀ + (ψ x - c₀)) =
      (volume.real K₀) ^ 2 * Real.log c₀ := by
    have ha := integral_add (hψ_D_int.mul_const (Real.log c₀))
      (hψ_D_int.sub (integrableOn_const hD_fin))
    have hb := integral_sub hψ_D_int (integrableOn_const hD_fin)
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
    rw [ha, integral_mul_const, hb, setIntegral_const, smul_eq_mul, hint_D_ψ, hvol_D]
    have hcancel : (2 : ℝ) ^ d * volume.real K₀ * c₀ = (volume.real K₀) ^ 2 := by
      dsimp only [c₀]
      rw [show (2 : ℝ) ^ d * volume.real K₀ * ((2 : ℝ)⁻¹ ^ d * volume.real K₀) =
        ((2 : ℝ) * (2 : ℝ)⁻¹) ^ d * (volume.real K₀) ^ 2 by rw [mul_pow]; ring]
      norm_num
    linarith
  have hRHS_eval : ∫ x in D, (ψ x * Real.log (ψ 0) + ℓ x * ψ x) =
      (volume.real K₀) ^ 2 * Real.log (ψ 0) := by
    have ha := integral_add (hψ_D_int.mul_const (Real.log (ψ 0)))
      ((ℓ.continuous.mul hψ_cont).continuousOn.integrableOn_compact hD_comp)
    simp only [Pi.mul_apply] at ha
    rw [ha, integral_mul_const, hint_D_ψ, hint_D_ℓψ, add_zero]
  rw [hLHS_eval, hRHS_eval] at hmono
  have hlog_le : Real.log c₀ ≤ Real.log (ψ 0) :=
    le_of_mul_le_mul_left hmono (sq_pos_of_pos hvol₀_pos)
  have hc₀_le : c₀ ≤ ψ 0 := (Real.log_le_log_iff hc₀_pos hψ0_pos).mp hlog_le
  rw [show c₀ = (2 : ℝ)⁻¹ ^ d * volume.real K₀ from rfl, hψ0_eq, hvol₀] at hc₀_le
  exact hc₀_le

/-- Centered specialization of `Convex.milman_pajor_volume_real_inter_neg`: if
`Convex.barycenter K = 0`, then $2^{-\dim E}\,\mathrm{vol}(K) \le \mathrm{vol}(K \cap -K)$. -/
theorem milman_pajor_volume_real_inter_neg_of_barycenter_eq_zero
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hbar : barycenter K = 0) :
    (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * volume.real K ≤ volume.real (K ∩ -K) := by
  simpa [hbar] using milman_pajor_volume_real_inter_neg hK_conv hK_comp

/-- Reflection-profile form of the Milman–Pajor inequality: at the barycenter of any compact convex
set `K ⊆ E`, $f_K(b(K)) \ge 2^{-\dim E}\,\mathrm{vol}(K)$. -/
theorem two_inv_pow_mul_volume_real_le_reflectionInterVol_barycenter
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) :
    (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * volume.real K ≤ reflectionInterVol K (barycenter K) := by
  rw [← reflectionInterVol_neg_vadd_self K (barycenter K), reflectionInterVol_zero]
  exact milman_pajor_volume_real_inter_neg hK_conv hK_comp

/-- For every nonempty compact convex set `K ⊆ E`, there exists `z ∈ K` satisfying
$f_K(z) \ge 2^{-\dim E}\,\mathrm{vol}(K)$. -/
theorem exists_mem_two_inv_pow_mul_volume_real_le_reflectionInterVol
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ z ∈ K, (2 : ℝ)⁻¹ ^ (Module.finrank ℝ E) * volume.real K ≤ reflectionInterVol K z := by
  rcases eq_or_lt_of_le (measureReal_nonneg (s := K)) with hvol0 | hvol_pos
  · obtain ⟨z, hz⟩ := hK_ne
    exact ⟨z, hz, by rw [← hvol0, mul_zero]; exact reflectionInterVol_nonneg K z⟩
  · exact ⟨barycenter K, barycenter_mem hK_conv hvol_pos,
      two_inv_pow_mul_volume_real_le_reflectionInterVol_barycenter hK_conv hK_comp⟩

end MilmanPajor

/-! ### 4. Concrete positive and negative benchmark witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: on `[2, 4]`, `reflectionInterVol` at the barycenter `3` equals `2`,
strictly exceeding the Milman–Pajor lower bound `2⁻¹ * 2 = 1`. -/
theorem reflectionInterVol_Icc_two_four_barycenter :
    reflectionInterVol (Icc (2 : ℝ) 4) (barycenter (Icc (2 : ℝ) 4)) = 2 := by
  have hab : (2 : ℝ) < 4 := by norm_num
  rw [← reflectionInterVol_neg_vadd_self, reflectionInterVol_zero, barycenter_Icc hab]
  have hshift : (-(2 + 4 : ℝ) / 2) +ᵥ Icc (2 : ℝ) 4 = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hneg_eq : (-((2 + 4 : ℝ) / 2)) = -(2 + 4 : ℝ) / 2 := by ring
  rw [hneg_eq, hshift]
  have hsym : -(Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_neg, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hsym, inter_self, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Negative witness on `ℝ`: the non-centered compact convex interval `[2, 4]` fails the
Milman–Pajor inequality if the barycenter shift `-barycenter K` is omitted (`0 < 1`). -/
theorem not_milman_pajor_unshifted_Icc_two_four :
    ¬ ((2 : ℝ)⁻¹ ^ (Module.finrank ℝ ℝ) * volume.real (Icc (2 : ℝ) 4) ≤
        volume.real ((Icc (2 : ℝ) 4) ∩ -(Icc (2 : ℝ) 4))) := by
  have hemp : (Icc (2 : ℝ) 4) ∩ -(Icc (2 : ℝ) 4) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun x ⟨hx1, hx2⟩ ↦ by
      rw [Set.mem_neg] at hx2
      rw [Set.mem_Icc] at hx1 hx2
      linarith
  rw [hemp, measureReal_empty, Module.finrank_self, pow_one,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Two-dimensional positive witness: on `EuclideanSpace ℝ (Fin 2)`, the barycenter-shifted
standard simplex `TauCeti.fullSimplex 2` has strictly positive symmetrizer area bounded below by
`(1 / 4) * volume.real (TauCeti.fullSimplex 2)`. -/
theorem pos_milman_pajor_fullSimplex_two :
    0 < (1 / 4 : ℝ) * volume.real (TauCeti.fullSimplex 2) ∧
      (1 / 4 : ℝ) * volume.real (TauCeti.fullSimplex 2) ≤ volume.real
        (((-barycenter (TauCeti.fullSimplex 2)) +ᵥ TauCeti.fullSimplex 2) ∩
          -((-barycenter (TauCeti.fullSimplex 2)) +ᵥ TauCeti.fullSimplex 2)) := by
  have hS : IsSimplex (TauCeti.fullSimplex 2) := by simpa using isSimplex_stdEuclideanSimplex 2
  have hvol_pos : 0 < volume.real (TauCeti.fullSimplex 2) :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hS.nonempty_interior)
        (measure_mono interior_subset)).ne'
      hS.isCompact.measure_lt_top.ne
  have hmp := milman_pajor_volume_real_inter_neg hS.convex hS.isCompact
  rw [finrank_euclideanSpace_fin] at hmp
  exact ⟨by positivity, by linarith⟩

/-- Two-dimensional negative witness: on `EuclideanSpace ℝ (Fin 2)`, the unshifted standard
simplex `TauCeti.fullSimplex 2` meets its reflection only at `{0}` (area `0`), violating the
Milman–Pajor lower bound when the barycenter translation is omitted. -/
theorem not_milman_pajor_unshifted_fullSimplex_two :
    ¬ ((2 : ℝ)⁻¹ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) *
        volume.real (TauCeti.fullSimplex 2) ≤
      volume.real ((TauCeti.fullSimplex 2) ∩ -(TauCeti.fullSimplex 2))) := by
  have hsub : (TauCeti.fullSimplex 2) ∩ -(TauCeti.fullSimplex 2) ⊆
      {(0 : EuclideanSpace ℝ (Fin 2))} := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_singleton_iff]
    ext i
    have h1 : 0 ≤ x i := (TauCeti.mem_fullSimplex_iff.mp hx1).1 i
    have h2 : 0 ≤ (-x) i := (TauCeti.mem_fullSimplex_iff.mp (Set.mem_neg.mp hx2)).1 i
    change 0 ≤ x.ofLp i at h1
    change 0 ≤ -(x.ofLp i) at h2
    change x.ofLp i = 0
    linarith
  have hnull : volume ((TauCeti.fullSimplex 2) ∩ -(TauCeti.fullSimplex 2)) = 0 :=
    measure_mono_null hsub (measure_singleton _)
  have hS : IsSimplex (TauCeti.fullSimplex 2) := by simpa using isSimplex_stdEuclideanSimplex 2
  have hvol_pos : 0 < volume.real (TauCeti.fullSimplex 2) :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume hS.nonempty_interior)
        (measure_mono interior_subset)).ne'
      hS.isCompact.measure_lt_top.ne
  have hzero : volume.real ((TauCeti.fullSimplex 2) ∩ -(TauCeti.fullSimplex 2)) = 0 := by
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  rw [finrank_euclideanSpace_fin, hzero]
  intro hle
  linarith

/-- Sharpness witness for `Convex.barycenter_mem`: `{1} ⊂ ℝ` is compact, convex, and nonempty with
`volume.real {1} = 0`, and its totalized barycenter `0` does not belong to `{1}`. -/
theorem not_barycenter_mem_singleton_one :
    barycenter ({(1 : ℝ)} : Set ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by
  have h0 : volume.real ({(1 : ℝ)} : Set ℝ) = 0 := by
    rw [measureReal_def, Real.volume_singleton, ENNReal.toReal_zero]
  rw [barycenter_def, h0, inv_zero, zero_smul, mem_singleton_iff]
  norm_num

/-- Sharpness witness for `0 < Module.finrank ℝ E` in `Convex.support_volume_real_inter_vadd_rpow`:
in dimension `0`, `0 ^ (0 : ℝ)⁻¹ = 1 ≠ 0`, so the `rpow` support of empty sets is `Set.univ`
whereas the volume support is `∅`. -/
theorem support_volume_real_inter_vadd_rpow_ne_of_finrank_zero :
    Function.support
        (fun x : EuclideanSpace ℝ (Fin 0) ↦
          volume.real ((∅ : Set (EuclideanSpace ℝ (Fin 0))) ∩ (x +ᵥ ∅)) ^
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) : ℝ)⁻¹)) ≠
      Function.support
        (fun x : EuclideanSpace ℝ (Fin 0) ↦
          volume.real ((∅ : Set (EuclideanSpace ℝ (Fin 0))) ∩ (x +ᵥ ∅))) := by
  intro h
  have hmem : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Function.support
      (fun x : EuclideanSpace ℝ (Fin 0) ↦
        volume.real ((∅ : Set (EuclideanSpace ℝ (Fin 0))) ∩ (x +ᵥ ∅)) ^
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) : ℝ)⁻¹)) := by
    simp
  rw [h] at hmem
  simp at hmem

/-- Sharpness witness for `Convex ℝ K` in `Convex.setIntegral_reflectionInterVol`: for the
disconnected compact union `K = [-2, -1] ∪ [1, 2] ⊂ ℝ`, `∫ z in K, reflectionInterVol K z = 1`,
whereas `(2 : ℝ)⁻¹ ^ 1 * (volume.real K) ^ 2 = 2`. -/
theorem setIntegral_reflectionInterVol_ne_of_not_convex :
    let K : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
    ∫ z in K, reflectionInterVol K z ≠
      (2 : ℝ)⁻¹ ^ (Module.finrank ℝ ℝ) * (volume.real K) ^ 2 := by
  intro K
  let K₁ : Set ℝ := Icc (-2 : ℝ) (-1)
  let K₂ : Set ℝ := Icc (1 : ℝ) 2
  have hdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Set.mem_Icc] at hx1 hx2
    linarith
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hvolK : volume.real K = 2 := by
    rw [show K = K₁ ∪ K₂ from rfl,
      measureReal_union hdisj measurableSet_Icc isCompact_Icc.measure_lt_top.ne
        isCompact_Icc.measure_lt_top.ne,
      Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have h1 : ∀ z ∈ K₁, reflectionInterVol K z = reflectionInterVol K₁ z := fun z hz ↦ by
    rw [reflectionInterVol_def, reflectionInterVol_def]
    congr 1; ext y
    rw [Set.mem_Icc] at hz
    simp only [K, mem_inter_iff, mem_union, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Set.mem_neg, two_smul, Set.mem_Icc]
    constructor
    · rintro ⟨hy1 | hy2, h2z1 | h2z2⟩
      · exact ⟨hy1, h2z1⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · rintro ⟨hy1, h2z1⟩; exact ⟨Or.inl hy1, Or.inl h2z1⟩
  have h2 : ∀ z ∈ K₂, reflectionInterVol K z = reflectionInterVol K₂ z := fun z hz ↦ by
    rw [reflectionInterVol_def, reflectionInterVol_def]
    congr 1; ext y
    rw [Set.mem_Icc] at hz
    simp only [K, mem_inter_iff, mem_union, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Set.mem_neg, two_smul, Set.mem_Icc]
    constructor
    · rintro ⟨hy1 | hy2, h2z1 | h2z2⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨hy2, h2z2⟩
    · rintro ⟨hy2, h2z2⟩; exact ⟨Or.inr hy2, Or.inr h2z2⟩
  have hintK : IntegrableOn (reflectionInterVol K) K volume :=
    (continuous_reflectionInterVol hK_comp).continuousOn.integrableOn_compact hK_comp
  have hlhs : ∫ z in K, reflectionInterVol K z = 1 := by
    rw [show K = K₁ ∪ K₂ from rfl, setIntegral_union hdisj measurableSet_Icc
        (hintK.mono_set subset_union_left) (hintK.mono_set subset_union_right),
      setIntegral_congr_fun measurableSet_Icc h1,
      setIntegral_congr_fun measurableSet_Icc h2,
      setIntegral_reflectionInterVol (convex_Icc (-2) (-1)) isCompact_Icc.measure_lt_top.ne,
      setIntegral_reflectionInterVol (convex_Icc 1 2) isCompact_Icc.measure_lt_top.ne,
      Module.finrank_self, Real.volume_real_Icc_of_le (by norm_num),
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [hlhs, Module.finrank_self, hvolK]
  norm_num

end Witnesses

end Convex
