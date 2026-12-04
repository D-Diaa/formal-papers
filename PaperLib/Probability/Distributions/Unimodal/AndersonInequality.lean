module

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Anderson Inequality, Student-t Unimodality, and Gaussian Precision Mixtures

This module proves the one-dimensional Anderson / bathtub inequality for symmetric unimodal
probability densities on `ℝ`, including strict monotonicity, strict domination for sets of
smaller Lebesgue measure or sets not almost everywhere equal to the centered symmetric interval,
and almost-everywhere uniqueness of the centered maximizer. It then establishes strict symmetric
unimodality for Student-t densities, centered Gaussians, and centered Gaussian precision mixtures,
together with concrete witnesses of strict Anderson domination, using standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.le_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.le_of_notMem_Icc`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.setIntegral_Ioo_eq_Icc`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.setIntegral_le_Icc`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.measureReal_withDensity_eq_setIntegral`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.measureReal_withDensity_le_Icc`: 1D Anderson /
  bathtub inequality for symmetric unimodal probability densities.
- `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.lt_of_mem_Ioo_of_strictAntiOn`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.lt_of_notMem_Icc_of_strictAntiOn`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.pos_of_strictAntiOn`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.setIntegral_Icc_strictMono`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.setIntegral_lt_Icc_of_volume_lt`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.ae_eq_Icc_of_setIntegral_ge`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.volume_eq_of_setIntegral_ge`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.setIntegral_lt_Icc_of_not_ae_eq`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.measureReal_withDensity_Icc_strictMono`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.measureReal_withDensity_lt_Icc_of_volume_lt`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.ae_eq_Icc_of_measureReal_withDensity_ge`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.volume_eq_of_measureReal_withDensity_ge`,
  `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.measureReal_withDensity_lt_Icc_of_not_ae_eq`:
  strict domination and a.e. uniqueness of the centered symmetric interval.
- `PaperLib.ProbabilityTheory.strictAntiOn_studentTPDFReal_Ici`,
  `PaperLib.ProbabilityTheory.isSymmUnimodalPDF_studentTPDFReal`,
  `PaperLib.ProbabilityTheory.isUnimodalMeasure_studentTMeasure`,
  `PaperLib.ProbabilityTheory.strictAntiOn_gaussianPDFReal_Ici`: strict symmetric unimodality of
  Student-$t$ and centered Gaussian densities.
- `PaperLib.ProbabilityTheory.gaussianPrecisionMixtureIntegrand`,
  `PaperLib.ProbabilityTheory.gaussianPrecisionMixturePDF`,
  `PaperLib.ProbabilityTheory.measurable_gaussianPrecisionMixtureIntegrand`,
  `PaperLib.ProbabilityTheory.measurable_gaussianPrecisionMixturePDF`,
  `PaperLib.ProbabilityTheory.map_div_sqrt_eq_withDensity_gaussianPrecisionMixturePDF`,
  `PaperLib.ProbabilityTheory.strictAntiOn_gaussianPrecisionMixturePDF_Ici`,
  `PaperLib.ProbabilityTheory.isSymmUnimodalPDF_gaussianPrecisionMixturePDF`,
  `PaperLib.ProbabilityTheory.isUnimodalMeasure_gaussianPrecisionMixture`: centered Gaussian
  precision mixtures, density law identification, and strict unimodality.
- `PaperLib.ProbabilityTheory.studentTMeasure_one_Icc_zero_two_lt_Icc_neg_one_one`,
  `PaperLib.ProbabilityTheory.studentTMeasure_one_split_lt_Icc_neg_one_one`,
  `PaperLib.ProbabilityTheory.gaussianReal_zero_one_Icc_zero_two_lt_Icc_neg_one_one`,
  `PaperLib.ProbabilityTheory.gaussianPrecisionMixturePDF_dirac_one`: concrete strict-domination
  witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### One-dimensional Anderson / bathtub inequality -/

section AndersonInequality

variable {f : ℝ → ℝ}

/-- Inside `[-r, r]`, a symmetric unimodal density `f` is bounded below by `f r`. -/
theorem IsSymmUnimodalPDF.le_of_mem_Icc (hf : IsSymmUnimodalPDF f) {r x : ℝ}
    (hx : x ∈ Set.Icc (-r) r) : f r ≤ f x := by
  have habs : |x| ≤ r := abs_le.mpr hx
  have hle : f r ≤ f |x| := hf.antitoneOn (abs_nonneg x) ((abs_nonneg x).trans habs) habs
  rwa [hf.apply_abs] at hle

/-- Outside `[-r, r]` (for `r ≥ 0`), a symmetric unimodal density satisfies `f x ≤ f r`. -/
theorem IsSymmUnimodalPDF.le_of_notMem_Icc (hf : IsSymmUnimodalPDF f) {r x : ℝ}
    (hr : 0 ≤ r) (hx : x ∉ Set.Icc (-r) r) : f x ≤ f r := by
  have hlt : r < |x| := not_le.mp fun h ↦ hx (abs_le.mp h)
  have hle : f |x| ≤ f r := hf.antitoneOn hr (hr.trans hlt.le) hlt.le
  rwa [hf.apply_abs] at hle

/-- Inside `(-r, r)`, a strictly antitone symmetric unimodal density satisfies `f r < f x`. -/
theorem IsSymmUnimodalPDF.lt_of_mem_Ioo_of_strictAntiOn (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {r x : ℝ} (hx : x ∈ Set.Ioo (-r) r) : f r < f x := by
  have habs : |x| < r := abs_lt.mpr hx
  have hlt : f r < f |x| := hstrict (abs_nonneg x) ((abs_nonneg x).trans habs.le) habs
  rwa [hf.apply_abs] at hlt

/-- Outside `[-r, r]` (for `r ≥ 0`), a strictly antitone symmetric unimodal density satisfies
`f x < f r`. -/
theorem IsSymmUnimodalPDF.lt_of_notMem_Icc_of_strictAntiOn (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {r x : ℝ} (hr : 0 ≤ r) (hx : x ∉ Set.Icc (-r) r) :
    f x < f r := by
  have hlt : r < |x| := not_le.mp fun h ↦ hx (abs_le.mp h)
  have hfl : f |x| < f r := hstrict hr (hr.trans hlt.le) hlt
  rwa [hf.apply_abs] at hfl

/-- For any symmetric unimodal density `f` and `r : ℝ`, the set integrals of `f` over `(-r, r)`
and `[-r, r]` coincide. -/
theorem IsSymmUnimodalPDF.setIntegral_Ioo_eq_Icc (_hf : IsSymmUnimodalPDF f) (r : ℝ) :
    ∫ x in Set.Ioo (-r) r, f x = ∫ x in Set.Icc (-r) r, f x :=
  MeasureTheory.integral_Icc_eq_integral_Ioo.symm

private lemma volume_Icc_symm {r : ℝ} :
    volume (Set.Icc (-r) r) = ENNReal.ofReal (2 * r) := by
  rw [Real.volume_Icc]; ring_nf

private lemma setIntegral_split_inter_diff (hf : IsSymmUnimodalPDF f) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, f x = (∫ x in A ∩ B, f x) + ∫ x in A \ B, f x := by
  have hdisj : Disjoint (A ∩ B) (A \ B) := disjoint_sdiff_self_right.mono_left inter_subset_right
  calc ∫ x in A, f x
      = ∫ x in (A ∩ B) ∪ (A \ B), f x := by rw [inter_union_sdiff]
    _ = (∫ x in A ∩ B, f x) + ∫ x in A \ B, f x :=
        setIntegral_union hdisj (hA.diff hB) hf.integrable.integrableOn
          hf.integrable.integrableOn

private lemma volume_diff_le_diff_of_le {B I : Set ℝ}
    (hB : MeasurableSet B) (hI : MeasurableSet I)
    (hIfin : volume I ≠ ⊤) (hvol : volume B ≤ volume I) :
    volume (B \ I) ≤ volume (I \ B) := by
  have hBI_fin : volume (B ∩ I) ≠ ⊤ :=
    ne_top_of_le_ne_top hIfin (measure_mono inter_subset_right)
  have hB_eq : volume B = volume (B ∩ I) + volume (B \ I) := by
    rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.diff hI),
      inter_union_sdiff]
  have hI_eq : volume I = volume (B ∩ I) + volume (I \ B) := by
    rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_left) (hI.diff hB),
      inter_comm, inter_union_sdiff]
  rw [hB_eq, hI_eq] at hvol
  exact (ENNReal.add_le_add_iff_left hBI_fin).mp hvol

private lemma volume_diff_eq_diff_of_eq {B I : Set ℝ}
    (hB : MeasurableSet B) (hI : MeasurableSet I)
    (hIfin : volume I ≠ ⊤) (hvol : volume B = volume I) :
    volume (B \ I) = volume (I \ B) :=
  le_antisymm (volume_diff_le_diff_of_le hB hI hIfin hvol.le)
    (volume_diff_le_diff_of_le hI hB (hvol ▸ hIfin) hvol.ge)

/-- One-dimensional Anderson / bathtub inequality for symmetric unimodal densities: among all
measurable sets `B ⊆ ℝ` with `volume B ≤ ENNReal.ofReal (2 * r)` (`r ≥ 0`), the centered interval
`[-r, r]` maximizes `∫ x in B, f x`. -/
theorem IsSymmUnimodalPDF.setIntegral_le_Icc (hf : IsSymmUnimodalPDF f) {B : Set ℝ}
    (hB : MeasurableSet B) {r : ℝ} (hr : 0 ≤ r) (hvol : volume B ≤ ENNReal.ofReal (2 * r)) :
    ∫ x in B, f x ≤ ∫ x in Set.Icc (-r) r, f x := by
  set I : Set ℝ := Set.Icc (-r) r
  have hI : MeasurableSet I := measurableSet_Icc
  have hIvol : volume I = ENNReal.ofReal (2 * r) := volume_Icc_symm
  have hIfin : volume I ≠ ⊤ := by rw [hIvol]; exact ENNReal.ofReal_ne_top
  have hBfin : volume B ≠ ⊤ := ne_top_of_le_ne_top hIfin (hIvol ▸ hvol)
  have hdiff_le := volume_diff_le_diff_of_le hB hI hIfin (hIvol ▸ hvol)
  have hIB_fin : volume (I \ B) ≠ ⊤ := ne_top_of_le_ne_top hIfin (measure_mono sdiff_subset)
  have hBI_fin : volume (B \ I) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)
  have hreal_le : volume.real (B \ I) ≤ volume.real (I \ B) :=
    ENNReal.toReal_mono hIB_fin hdiff_le
  have h1 : ∫ x in B \ I, f x ≤ volume.real (B \ I) * f r := by
    calc ∫ x in B \ I, f x
        ≤ ∫ _x in B \ I, f r := setIntegral_mono_on hf.integrable.integrableOn
            (integrableOn_const hBI_fin) (hB.diff hI) fun _ hx ↦ hf.le_of_notMem_Icc hr hx.2
      _ = volume.real (B \ I) * f r := by rw [setIntegral_const, smul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right hreal_le (hf.nonneg r)
  have h3 : volume.real (I \ B) * f r ≤ ∫ x in I \ B, f x := by
    calc volume.real (I \ B) * f r
        = ∫ _x in I \ B, f r := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in I \ B, f x := setIntegral_mono_on (integrableOn_const hIB_fin)
            hf.integrable.integrableOn (hI.diff hB) fun _ hx ↦ hf.le_of_mem_Icc hx.1
  have hsplitB := setIntegral_split_inter_diff hf hB hI
  have hsplitI := setIntegral_split_inter_diff hf hI hB
  rw [inter_comm] at hsplitI
  linarith

/-- For any symmetric unimodal density `f` and measurable set `B`, the real measure of `B` under
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` equals `∫ x in B, f x`. -/
theorem IsSymmUnimodalPDF.measureReal_withDensity_eq_setIntegral (hf : IsSymmUnimodalPDF f)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B = ∫ x in B, f x := by
  rw [Measure.real_def, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Eventually.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hf.nonneg x)]

/-- One-dimensional Anderson / bathtub inequality in `Measure.real` form for the measure induced
by a symmetric unimodal density `f`. -/
theorem IsSymmUnimodalPDF.measureReal_withDensity_le_Icc (hf : IsSymmUnimodalPDF f) {B : Set ℝ}
    (hB : MeasurableSet B) {r : ℝ} (hr : 0 ≤ r) (hvol : volume B ≤ ENNReal.ofReal (2 * r)) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-r) r) := by
  rw [hf.measureReal_withDensity_eq_setIntegral hB,
    hf.measureReal_withDensity_eq_setIntegral measurableSet_Icc]
  exact hf.setIntegral_le_Icc hB hr hvol

/-- A symmetric unimodal density that is strictly antitone on `[0, ∞)` is strictly positive
everywhere on `ℝ`. -/
theorem IsSymmUnimodalPDF.pos_of_strictAntiOn (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) (x : ℝ) : 0 < f x := by
  have hmem : |x| + 1 ∈ Set.Ici (0 : ℝ) := show 0 ≤ |x| + 1 by positivity
  have hlt : f (|x| + 1) < f |x| := hstrict (abs_nonneg x) hmem (lt_add_one |x|)
  rw [hf.apply_abs] at hlt
  exact lt_of_le_of_lt (hf.nonneg (|x| + 1)) hlt

/-- For a strictly antitone symmetric unimodal density `f`, the symmetric interval integral
`r ↦ ∫ x in Set.Icc (-r) r, f x` is strictly increasing on `[0, ∞)`. -/
theorem IsSymmUnimodalPDF.setIntegral_Icc_strictMono (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    ∫ x in Set.Icc (-r₁) r₁, f x < ∫ x in Set.Icc (-r₂) r₂, f x := by
  set I₁ : Set ℝ := Set.Icc (-r₁) r₁
  set I₂ : Set ℝ := Set.Icc (-r₂) r₂
  have hsub : I₁ ⊆ I₂ := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsplit : ∫ x in I₂, f x = (∫ x in I₁, f x) + ∫ x in I₂ \ I₁, f x := by
    have hs := setIntegral_split_inter_diff hf (A := I₂) (B := I₁)
      measurableSet_Icc measurableSet_Icc
    rwa [inter_eq_right.mpr hsub] at hs
  have hIoc_sub : Set.Ioc r₁ r₂ ⊆ I₂ \ I₁ :=
    fun x hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩, fun hx1 ↦ not_le.mpr hx.1 hx1.2⟩
  have hIoc_fin : volume (Set.Ioc r₁ r₂) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hlow : (r₂ - r₁) * f r₂ ≤ ∫ x in Set.Ioc r₁ r₂, f x := by
    calc (r₂ - r₁) * f r₂
        = volume.real (Set.Ioc r₁ r₂) * f r₂ := by rw [Real.volume_real_Ioc_of_le h.le]
      _ = ∫ _x in Set.Ioc r₁ r₂, f r₂ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Set.Ioc r₁ r₂, f x := setIntegral_mono_on (integrableOn_const hIoc_fin)
            hf.integrable.integrableOn measurableSet_Ioc fun _ hx ↦
              hf.le_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  have hmono : ∫ x in Set.Ioc r₁ r₂, f x ≤ ∫ x in I₂ \ I₁, f x :=
    setIntegral_mono_set hf.integrable.integrableOn (Eventually.of_forall hf.nonneg)
      (Eventually.of_forall hIoc_sub)
  have hprod_pos : 0 < (r₂ - r₁) * f r₂ :=
    mul_pos (sub_pos.mpr h) (hf.pos_of_strictAntiOn hstrict r₂)
  linarith

/-- Strict Anderson domination for sets of strictly smaller Lebesgue measure: if `f` is strictly
antitone on `[0, ∞)` and `volume B < ENNReal.ofReal (2 * c)` (`c ≥ 0`), then
`∫ x in B, f x < ∫ x in Set.Icc (-c) c, f x`. -/
theorem IsSymmUnimodalPDF.setIntegral_lt_Icc_of_volume_lt (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B < ENNReal.ofReal (2 * c)) :
    ∫ x in B, f x < ∫ x in Set.Icc (-c) c, f x := by
  have hBfin : volume B ≠ ⊤ := ne_top_of_lt (hvol.trans_le le_top)
  set r : ℝ := volume.real B / 2
  have hr : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have h2r : volume B = ENNReal.ofReal (2 * r) := by
    have hmul : 2 * r = (volume B).toReal := by dsimp only [r]; rw [Measure.real_def]; ring
    rw [hmul, ENNReal.ofReal_toReal hBfin]
  have hrc : r < c := by
    have h1 : (volume B).toReal < (ENNReal.ofReal (2 * c)).toReal :=
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    have hreal : volume.real B = (volume B).toReal := rfl
    dsimp only [r]; linarith
  exact (hf.setIntegral_le_Icc hB hr h2r.le).trans_lt
    (hf.setIntegral_Icc_strictMono hstrict hr hrc)

/-- Almost-everywhere uniqueness in the one-dimensional Anderson inequality: if `f` is strictly
antitone on `[0, ∞)`, `volume B ≤ ENNReal.ofReal (2 * c)` (`c ≥ 0`), and
`∫ x in Set.Icc (-c) c, f x ≤ ∫ x in B, f x`, then `B =ᵐ[volume] Set.Icc (-c) c`. -/
theorem IsSymmUnimodalPDF.ae_eq_Icc_of_setIntegral_ge (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hge : ∫ x in Set.Icc (-c) c, f x ≤ ∫ x in B, f x) :
    B =ᵐ[volume] Set.Icc (-c) c := by
  set I : Set ℝ := Set.Icc (-c) c
  have hI : MeasurableSet I := measurableSet_Icc
  have hIvol : volume I = ENNReal.ofReal (2 * c) := volume_Icc_symm
  have hIfin : volume I ≠ ⊤ := by rw [hIvol]; exact ENNReal.ofReal_ne_top
  have hvol_eq : volume B = volume I := by
    rcases lt_or_eq_of_le hvol with hlt | heq
    · exact absurd hge (not_le.mpr (hf.setIntegral_lt_Icc_of_volume_lt hstrict hB hc hlt))
    · exact heq.trans hIvol.symm
  have hdiff_eq := volume_diff_eq_diff_of_eq hB hI hIfin hvol_eq
  have hIB_fin : volume (I \ B) ≠ ⊤ := ne_top_of_le_ne_top hIfin (measure_mono sdiff_subset)
  have hBI_fin : volume (B \ I) ≠ ⊤ := hdiff_eq ▸ hIB_fin
  have hreal_eq : volume.real (B \ I) = volume.real (I \ B) := by
    simp only [Measure.real_def, hdiff_eq]
  have hsplitB := setIntegral_split_inter_diff hf hB hI
  have hsplitI := setIntegral_split_inter_diff hf hI hB
  rw [inter_comm] at hsplitI
  have hlow : volume.real (I \ B) * f c ≤ ∫ x in I \ B, f x := by
    calc volume.real (I \ B) * f c
        = ∫ _x in I \ B, f c := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in I \ B, f x := setIntegral_mono_on (integrableOn_const hIB_fin)
            hf.integrable.integrableOn (hI.diff hB) fun _ hx ↦ hf.le_of_mem_Icc hx.1
  have hupper : ∫ x in B \ I, f x ≤ volume.real (B \ I) * f c := by
    calc ∫ x in B \ I, f x
        ≤ ∫ _x in B \ I, f c := setIntegral_mono_on hf.integrable.integrableOn
            (integrableOn_const hBI_fin) (hB.diff hI) fun _ hx ↦ hf.le_of_notMem_Icc hc hx.2
      _ = volume.real (B \ I) * f c := by rw [setIntegral_const, smul_eq_mul]
  have heq_BI : ∫ x in B \ I, f x = ∫ _x in B \ I, f c := by
    rw [setIntegral_const, smul_eq_mul, hreal_eq]
    rw [hreal_eq] at hupper
    linarith
  have hsub_zero : ∫ x in B \ I, (f c - f x) = 0 := by
    rw [integral_sub (integrableOn_const hBI_fin) hf.integrable.integrableOn, heq_BI, sub_self]
  have hsub_nn : 0 ≤ᵐ[volume.restrict (B \ I)] (fun x ↦ f c - f x) := by
    filter_upwards [ae_restrict_mem (hB.diff hI)] with x hx
    exact sub_nonneg.mpr (hf.le_of_notMem_Icc hc hx.2)
  have hae_zero : (fun x ↦ f c - f x) =ᵐ[volume.restrict (B \ I)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn
      ((integrableOn_const hBI_fin).sub hf.integrable.integrableOn)).mp hsub_zero
  have hBI_zero : volume (B \ I) = 0 := by
    have hzero_ae : ∀ᵐ x ∂(volume.restrict (B \ I)), False := by
      filter_upwards [hae_zero, ae_restrict_mem (hB.diff hI)] with x hx0 hxmem
      have hpos : 0 < f c - f x :=
        sub_pos.mpr (hf.lt_of_notMem_Icc_of_strictAntiOn hstrict hc hxmem.2)
      have h0 : f c - f x = 0 := hx0
      linarith
    simpa using hzero_ae
  exact MeasureTheory.ae_eq_set.mpr ⟨hBI_zero, hdiff_eq.symm.trans hBI_zero⟩

/-- Equality of Lebesgue volumes in the sharp case of the one-dimensional Anderson inequality. -/
theorem IsSymmUnimodalPDF.volume_eq_of_setIntegral_ge (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hge : ∫ x in Set.Icc (-c) c, f x ≤ ∫ x in B, f x) :
    volume B = ENNReal.ofReal (2 * c) := by
  rw [measure_congr (hf.ae_eq_Icc_of_setIntegral_ge hstrict hB hc hvol hge), volume_Icc_symm]

/-- Strict Anderson domination whenever `B` is not almost everywhere equal to `[-c, c]`. -/
theorem IsSymmUnimodalPDF.setIntegral_lt_Icc_of_not_ae_eq (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hne : ¬ B =ᵐ[volume] Set.Icc (-c) c) :
    ∫ x in B, f x < ∫ x in Set.Icc (-c) c, f x :=
  lt_of_not_ge fun hge ↦ hne (hf.ae_eq_Icc_of_setIntegral_ge hstrict hB hc hvol hge)

/-- Strict monotonicity of `r ↦ μ.real (Set.Icc (-r) r)` on `[0, ∞)` for a strictly antitone
symmetric unimodal density. -/
theorem IsSymmUnimodalPDF.measureReal_withDensity_Icc_strictMono (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-r₁) r₁) <
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-r₂) r₂) := by
  rw [hf.measureReal_withDensity_eq_setIntegral measurableSet_Icc,
    hf.measureReal_withDensity_eq_setIntegral measurableSet_Icc]
  exact hf.setIntegral_Icc_strictMono hstrict hr₁ h

/-- Strict Anderson domination in `Measure.real` form for sets of strictly smaller Lebesgue
measure. -/
theorem IsSymmUnimodalPDF.measureReal_withDensity_lt_Icc_of_volume_lt (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B < ENNReal.ofReal (2 * c)) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B <
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-c) c) := by
  rw [hf.measureReal_withDensity_eq_setIntegral hB,
    hf.measureReal_withDensity_eq_setIntegral measurableSet_Icc]
  exact hf.setIntegral_lt_Icc_of_volume_lt hstrict hB hc hvol

/-- Almost-everywhere uniqueness in `Measure.real` form for the one-dimensional Anderson
inequality. -/
theorem IsSymmUnimodalPDF.ae_eq_Icc_of_measureReal_withDensity_ge (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hge : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-c) c) ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B) :
    B =ᵐ[volume] Set.Icc (-c) c := by
  rw [hf.measureReal_withDensity_eq_setIntegral measurableSet_Icc,
    hf.measureReal_withDensity_eq_setIntegral hB] at hge
  exact hf.ae_eq_Icc_of_setIntegral_ge hstrict hB hc hvol hge

/-- Volume equality in `Measure.real` form for the sharp case of the one-dimensional Anderson
inequality. -/
theorem IsSymmUnimodalPDF.volume_eq_of_measureReal_withDensity_ge (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hge : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-c) c) ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B) :
    volume B = ENNReal.ofReal (2 * c) := by
  rw [measure_congr (hf.ae_eq_Icc_of_measureReal_withDensity_ge hstrict hB hc hvol hge),
    volume_Icc_symm]

/-- Strict Anderson domination in `Measure.real` form whenever `B` is not almost everywhere equal
to `[-c, c]`. -/
theorem IsSymmUnimodalPDF.measureReal_withDensity_lt_Icc_of_not_ae_eq (hf : IsSymmUnimodalPDF f)
    (hstrict : StrictAntiOn f (Set.Ici 0)) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (hvol : volume B ≤ ENNReal.ofReal (2 * c))
    (hne : ¬ B =ᵐ[volume] Set.Icc (-c) c) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real B <
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Icc (-c) c) :=
  lt_of_not_ge fun hge ↦
    hne (hf.ae_eq_Icc_of_measureReal_withDensity_ge hstrict hB hc hvol hge)

end AndersonInequality

/-! ### Symmetric unimodality of Student-t and centered Gaussian densities -/

section StudentTAndGaussian

private lemma monotoneOn_Iic_of_antitoneOn_Ici_of_even {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Set.Ici 0)) (heven : ∀ x, f (-x) = f x) :
    MonotoneOn f (Set.Iic 0) := by
  intro x hx y hy hxy
  have hle := hanti (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_le_neg hxy)
  rwa [heven, heven] at hle

/-- For every `ν > 0`, the Student-t probability density `TauCeti.Probability.studentTPDFReal ν`
is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_studentTPDFReal_Ici {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (TauCeti.Probability.studentTPDFReal ν) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [TauCeti.Probability.studentTPDFReal_of_pos hν x,
    TauCeti.Probability.studentTPDFReal_of_pos hν y]
  refine mul_lt_mul_of_pos_left ?_ (TauCeti.Probability.studentT_const_pos hν)
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [show 0 ≤ x from hx, show 0 ≤ y from hy]
  have hbase_pos : 0 < 1 + x ^ 2 / ν := by positivity
  have hbase_lt : 1 + x ^ 2 / ν < 1 + y ^ 2 / ν := by linarith [div_lt_div_of_pos_right hsq hν]
  have hexp_pos : 0 < (ν + 1) / 2 := by linarith
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hbase_pos.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hbase_pos _)
    (Real.rpow_lt_rpow hbase_pos.le hbase_lt hexp_pos)

/-- For every `ν > 0`, `TauCeti.Probability.studentTPDFReal ν` is a symmetric unimodal probability
density. -/
theorem isSymmUnimodalPDF_studentTPDFReal {ν : ℝ} (hν : 0 < ν) :
    IsSymmUnimodalPDF (TauCeti.Probability.studentTPDFReal ν) := by
  have hanti := (strictAntiOn_studentTPDFReal_Ici hν).antitoneOn
  have heven := TauCeti.Probability.studentTPDFReal_neg ν
  rw [isSymmUnimodalPDF_iff, isUnimodalPDF_iff]
  exact ⟨⟨TauCeti.Probability.studentTPDFReal_nonneg ν,
    TauCeti.Probability.integrable_studentTPDFReal ν,
    TauCeti.Probability.integral_studentTPDFReal hν,
    monotoneOn_Iic_of_antitoneOn_Ici_of_even hanti heven, hanti⟩, heven⟩

/-- For every `ν > 0`, the Student-t distribution `TauCeti.Probability.studentTMeasure ν` is a
unimodal probability measure with mode `0`. -/
theorem isUnimodalMeasure_studentTMeasure {ν : ℝ} (hν : 0 < ν) :
    IsUnimodalMeasure (TauCeti.Probability.studentTMeasure ν) 0 := by
  rw [isUnimodalMeasure_iff]
  refine ⟨TauCeti.Probability.studentTPDFReal ν,
    (isSymmUnimodalPDF_studentTPDFReal hν).isUnimodalPDF, ?_⟩
  rw [TauCeti.Probability.studentTMeasure_def]
  congr 1; funext x; exact TauCeti.Probability.studentTPDF_eq_ofReal ν x

/-- For every positive variance `v > 0`, the centered Gaussian density `gaussianPDFReal 0 v` is
strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_gaussianPDFReal_Ici {v : ℝ≥0} (hv : 0 < v) :
    StrictAntiOn (gaussianPDFReal 0 v) (Set.Ici 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  intro x hx y hy hxy
  rw [gaussianPDFReal_def]
  dsimp only
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [show 0 ≤ x from hx, show 0 ≤ y from hy]
  have hneg : -(y - 0) ^ 2 < -(x - 0) ^ 2 := by simpa using neg_lt_neg hsq
  exact div_lt_div_of_pos_right hneg (by positivity)

end StudentTAndGaussian

/-! ### Precision mixtures of centered Gaussians -/

section GaussianPrecisionMixture

/-- Integrand of a centered Gaussian precision mixture: for precision `w > 0`, the centered
Gaussian density with variance `w⁻¹`, and `0` for `w ≤ 0`. -/
def gaussianPrecisionMixtureIntegrand (w x : ℝ) : ℝ :=
  if 0 < w then √(w / (2 * Real.pi)) * Real.exp (-w * x ^ 2 / 2) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gaussianPrecisionMixtureIntegrand`. -/
theorem gaussianPrecisionMixtureIntegrand_def :
    gaussianPrecisionMixtureIntegrand =
      fun w x ↦ if 0 < w then √(w / (2 * Real.pi)) * Real.exp (-w * x ^ 2 / 2) else 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianPrecisionMixtureIntegrand`. -/
@[simp, grind =]
theorem gaussianPrecisionMixtureIntegrand_apply (w x : ℝ) :
    gaussianPrecisionMixtureIntegrand w x =
      if 0 < w then √(w / (2 * Real.pi)) * Real.exp (-w * x ^ 2 / 2) else 0 := by
  rfl

/-- Nonnegativity of `gaussianPrecisionMixtureIntegrand`. -/
theorem gaussianPrecisionMixtureIntegrand_nonneg (w x : ℝ) :
    0 ≤ gaussianPrecisionMixtureIntegrand w x := by
  rw [gaussianPrecisionMixtureIntegrand_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Evenness in the spatial variable of `gaussianPrecisionMixtureIntegrand`. -/
theorem gaussianPrecisionMixtureIntegrand_neg (w x : ℝ) :
    gaussianPrecisionMixtureIntegrand w (-x) = gaussianPrecisionMixtureIntegrand w x := by
  simp only [gaussianPrecisionMixtureIntegrand_apply, neg_sq]

/-- Uniform spatial upper bound on `gaussianPrecisionMixtureIntegrand`:
`gaussianPrecisionMixtureIntegrand w x ≤ (√(2 * Real.pi))⁻¹ * √w`. -/
theorem gaussianPrecisionMixtureIntegrand_le (w x : ℝ) :
    gaussianPrecisionMixtureIntegrand w x ≤ (√(2 * Real.pi))⁻¹ * √w := by
  rw [gaussianPrecisionMixtureIntegrand_apply]
  split_ifs with hw
  · have hexp : Real.exp (-w * x ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [mul_nonneg hw.le (sq_nonneg x)]
    have hsqrt : √(w / (2 * Real.pi)) = (√(2 * Real.pi))⁻¹ * √w := by
      rw [Real.sqrt_div hw.le, div_eq_inv_mul]
    rw [hsqrt]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ (√(2 * Real.pi))⁻¹ * √w by positivity)
  · positivity

/-- Joint Borel measurability of `gaussianPrecisionMixtureIntegrand`. -/
theorem measurable_gaussianPrecisionMixtureIntegrand :
    Measurable (Function.uncurry gaussianPrecisionMixtureIntegrand) := by
  have hmeas :
      Function.uncurry gaussianPrecisionMixtureIntegrand =
        fun p : ℝ × ℝ ↦
          if 0 < p.1 then √(p.1 / (2 * Real.pi)) * Real.exp (-p.1 * p.2 ^ 2 / 2) else 0 := by
    funext ⟨w, x⟩; exact gaussianPrecisionMixtureIntegrand_apply w x
  rw [hmeas]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

/-- Centered Gaussian precision mixture density with precision mixing measure `ρ`:
`x ↦ ∫ w, gaussianPrecisionMixtureIntegrand w x ∂ρ`. -/
def gaussianPrecisionMixturePDF (ρ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ w, gaussianPrecisionMixtureIntegrand w x ∂ρ

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gaussianPrecisionMixturePDF`. -/
theorem gaussianPrecisionMixturePDF_def (ρ : Measure ℝ) :
    gaussianPrecisionMixturePDF ρ = fun x ↦ ∫ w, gaussianPrecisionMixtureIntegrand w x ∂ρ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianPrecisionMixturePDF`. -/
@[simp, grind =]
theorem gaussianPrecisionMixturePDF_apply (ρ : Measure ℝ) (x : ℝ) :
    gaussianPrecisionMixturePDF ρ x = ∫ w, gaussianPrecisionMixtureIntegrand w x ∂ρ := by
  rfl

/-- Evenness of `gaussianPrecisionMixturePDF ρ`. -/
theorem gaussianPrecisionMixturePDF_neg (ρ : Measure ℝ) (x : ℝ) :
    gaussianPrecisionMixturePDF ρ (-x) = gaussianPrecisionMixturePDF ρ x := by
  simp only [gaussianPrecisionMixturePDF_apply, gaussianPrecisionMixtureIntegrand_neg]

/-- Pointwise nonnegativity of `gaussianPrecisionMixturePDF ρ`. -/
theorem gaussianPrecisionMixturePDF_nonneg (ρ : Measure ℝ) (x : ℝ) :
    0 ≤ gaussianPrecisionMixturePDF ρ x := by
  rw [gaussianPrecisionMixturePDF_apply]
  exact integral_nonneg fun w ↦ gaussianPrecisionMixtureIntegrand_nonneg w x

/-- Borel measurability of `gaussianPrecisionMixturePDF ρ` for `SFinite` `ρ`. -/
theorem measurable_gaussianPrecisionMixturePDF (ρ : Measure ℝ) [SFinite ρ] :
    Measurable (gaussianPrecisionMixturePDF ρ) := by
  rw [gaussianPrecisionMixturePDF_def]
  exact measurable_gaussianPrecisionMixtureIntegrand.stronglyMeasurable
    |>.integral_prod_left.measurable

private lemma integrable_gaussianPrecisionMixtureIntegrand {ρ : Measure ℝ}
    (hint : Integrable (fun w ↦ √w) ρ) (x : ℝ) :
    Integrable (fun w ↦ gaussianPrecisionMixtureIntegrand w x) ρ := by
  refine (hint.const_mul (√(2 * Real.pi))⁻¹).mono' ?_ ?_
  · exact (measurable_gaussianPrecisionMixtureIntegrand.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPrecisionMixtureIntegrand_nonneg w x)]
    exact gaussianPrecisionMixtureIntegrand_le w x

private lemma map_div_sqrt_gaussianReal_zero_one {w : ℝ} (hw : 0 < w) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ z / √w) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPrecisionMixtureIntegrand w x)) := by
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  have hb : (√w)⁻¹ ≠ 0 := inv_ne_zero hsw.ne'
  have hfun : (fun z : ℝ ↦ z / √w) = fun z ↦ 0 + (√w)⁻¹ * z := by funext z; ring
  rw [hfun, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    map_withDensity_affine (gaussianPDFReal 0 1) 0 hb]
  congr 1; funext x; congr 1
  rw [gaussianPrecisionMixtureIntegrand_apply, ite_eq_left_iff.mpr fun h ↦ (h hw).elim,
    gaussianPDFReal_def, abs_of_pos (inv_pos.mpr hsw), inv_inv]
  simp only [sub_zero, NNReal.coe_one, mul_one, div_inv_eq_mul]
  have hsqrt : √w * (√(2 * Real.pi))⁻¹ = √(w / (2 * Real.pi)) := by
    rw [Real.sqrt_div hw.le, div_eq_mul_inv]
  have hsq : -(x * √w) ^ 2 / 2 = -w * x ^ 2 / 2 := by rw [mul_pow, Real.sq_sqrt hw.le]; ring
  rw [← mul_assoc, hsqrt, hsq]

/-- Law identification for a centered Gaussian precision mixture: if `Z ~ N(0, 1)` and `W ~ ρ`
are independent with `W > 0` almost surely and `√W ∈ L¹(ρ)`, then the law of `Z / √W` has
Lebesgue density `gaussianPrecisionMixturePDF ρ`. -/
theorem map_div_sqrt_eq_withDensity_gaussianPrecisionMixturePDF {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hpos : ∀ᵐ w ∂ρ, 0 < w) (hint : Integrable (fun w ↦ √w) ρ) :
    ((gaussianReal 0 1).prod ρ).map (fun p : ℝ × ℝ ↦ p.1 / √p.2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPrecisionMixturePDF ρ x)) := by
  have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 / √p.2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmap_meas hs, withDensity_apply _ hs]
  have hind_meas : Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 / √p.2)) :=
    (measurable_const.indicator hs).comp hmap_meas
  have h1 : ((gaussianReal 0 1).prod ρ) ((fun p : ℝ × ℝ ↦ p.1 / √p.2) ⁻¹' s) =
      ∫⁻ p, s.indicator (1 : ℝ → ℝ≥0∞) (p.1 / √p.2) ∂((gaussianReal 0 1).prod ρ) := by
    rw [← lintegral_indicator_one (hmap_meas hs)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.1 / √p.2 ∈ s <;> simp [hp]
  rw [h1, lintegral_prod_symm _ hind_meas.aemeasurable]
  have h2 : ∫⁻ w, (∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (z / √w) ∂gaussianReal 0 1) ∂ρ =
      ∫⁻ w, (∫⁻ x in s, ENNReal.ofReal (gaussianPrecisionMixtureIntegrand w x)) ∂ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with w hw
    have hdiv_meas : Measurable (fun z : ℝ ↦ z / √w) := by fun_prop
    have hstep : ∫⁻ z, s.indicator (1 : ℝ → ℝ≥0∞) (z / √w) ∂gaussianReal 0 1 =
        ((gaussianReal 0 1).map (fun z : ℝ ↦ z / √w)) s := by
      rw [Measure.map_apply hdiv_meas hs, ← lintegral_indicator_one (hdiv_meas hs)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z / √w ∈ s <;> simp [hz]
    rw [hstep, map_div_sqrt_gaussianReal_zero_one hw, withDensity_apply _ hs]
  rw [h2, lintegral_lintegral_swap
    (measurable_gaussianPrecisionMixtureIntegrand.ennreal_ofReal.aemeasurable)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [gaussianPrecisionMixturePDF_apply,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPrecisionMixtureIntegrand hint x)
      (Eventually.of_forall fun w ↦ gaussianPrecisionMixtureIntegrand_nonneg w x)]

/-- Under `IsProbabilityMeasure ρ`, `0 < w` a.e., and `Integrable (fun w ↦ √w) ρ`, the precision
mixture density `gaussianPrecisionMixturePDF ρ` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_gaussianPrecisionMixturePDF_Ici {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ w ∂ρ, 0 < w) (hint : Integrable (fun w ↦ √w) ρ) :
    StrictAntiOn (gaussianPrecisionMixturePDF ρ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [gaussianPrecisionMixturePDF_apply, gaussianPrecisionMixturePDF_apply]
  have hint_x := integrable_gaussianPrecisionMixtureIntegrand hint x
  have hint_y := integrable_gaussianPrecisionMixtureIntegrand hint y
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [show 0 ≤ x from hx, show 0 ≤ y from hy]
  have hle : ∀ w, gaussianPrecisionMixtureIntegrand w y ≤
      gaussianPrecisionMixtureIntegrand w x := by
    intro w
    rw [gaussianPrecisionMixtureIntegrand_apply, gaussianPrecisionMixtureIntegrand_apply]
    split_ifs with hw
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity); nlinarith
    · exact le_rfl
  have hlt_ae : ∀ᵐ w ∂ρ, gaussianPrecisionMixtureIntegrand w y <
      gaussianPrecisionMixtureIntegrand w x := by
    filter_upwards [hpos] with w hw
    rw [gaussianPrecisionMixtureIntegrand_apply, gaussianPrecisionMixtureIntegrand_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hw).elim, ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (Real.sqrt_pos.mpr (div_pos hw (mul_pos two_pos Real.pi_pos)))
    nlinarith
  have hdiff_nn : 0 ≤ᵐ[ρ] (fun w ↦ gaussianPrecisionMixtureIntegrand w x -
      gaussianPrecisionMixtureIntegrand w y) :=
    Eventually.of_forall fun w ↦ sub_nonneg.mpr (hle w)
  have hsupp_pos : 0 < ρ (Function.support (fun w ↦ gaussianPrecisionMixtureIntegrand w x -
      gaussianPrecisionMixtureIntegrand w y)) := by
    have hae_supp : (Function.support (fun w ↦ gaussianPrecisionMixtureIntegrand w x -
        gaussianPrecisionMixtureIntegrand w y)) =ᵐ[ρ] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      refine measure_mono_null ?_ (ae_iff.mp hlt_ae)
      exact fun _ hw hlt ↦ hw (ne_of_gt (sub_pos.mpr hlt))
    rw [measure_congr hae_supp, measure_univ]; exact zero_lt_one
  have hpos_int :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hint_x.sub hint_y)).mpr hsupp_pos
  rw [integral_sub hint_x hint_y] at hpos_int; linarith

/-- Under `IsProbabilityMeasure ρ`, `0 < w` a.e., and `Integrable (fun w ↦ √w) ρ`,
`gaussianPrecisionMixturePDF ρ` is a symmetric unimodal probability density. -/
theorem isSymmUnimodalPDF_gaussianPrecisionMixturePDF {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ w ∂ρ, 0 < w) (hint : Integrable (fun w ↦ √w) ρ) :
    IsSymmUnimodalPDF (gaussianPrecisionMixturePDF ρ) := by
  have hlaw := map_div_sqrt_eq_withDensity_gaussianPrecisionMixturePDF hpos hint
  have hlint : ∫⁻ x, ENNReal.ofReal (gaussianPrecisionMixturePDF ρ x) = 1 := by
    have huniv := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hlaw
    have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 / √p.2) := by fun_prop
    rw [Measure.map_apply hmap_meas MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv.symm
  have hnn := gaussianPrecisionMixturePDF_nonneg ρ
  have hint_pdf : Integrable (gaussianPrecisionMixturePDF ρ) := by
    refine ⟨(measurable_gaussianPrecisionMixturePDF ρ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlint]
    exact ENNReal.one_lt_top
  have hint_eq : ∫ x, gaussianPrecisionMixturePDF ρ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (measurable_gaussianPrecisionMixturePDF ρ).aestronglyMeasurable, hlint, ENNReal.toReal_one]
  have hanti := (strictAntiOn_gaussianPrecisionMixturePDF_Ici hpos hint).antitoneOn
  have heven := gaussianPrecisionMixturePDF_neg ρ
  rw [isSymmUnimodalPDF_iff, isUnimodalPDF_iff]
  exact ⟨⟨hnn, hint_pdf, hint_eq,
    monotoneOn_Iic_of_antitoneOn_Ici_of_even hanti heven, hanti⟩, heven⟩

/-- Under `IsProbabilityMeasure ρ`, `0 < w` a.e., and `Integrable (fun w ↦ √w) ρ`, the law of
`Z / √W` for independent `Z ~ N(0, 1)` and `W ~ ρ` is a unimodal probability measure with mode
`0`. -/
theorem isUnimodalMeasure_gaussianPrecisionMixture {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ w ∂ρ, 0 < w) (hint : Integrable (fun w ↦ √w) ρ) :
    IsUnimodalMeasure (((gaussianReal 0 1).prod ρ).map (fun p : ℝ × ℝ ↦ p.1 / √p.2)) 0 := by
  rw [isUnimodalMeasure_iff]
  exact ⟨gaussianPrecisionMixturePDF ρ,
    (isSymmUnimodalPDF_gaussianPrecisionMixturePDF hpos hint).isUnimodalPDF,
    map_div_sqrt_eq_withDensity_gaussianPrecisionMixturePDF hpos hint⟩

end GaussianPrecisionMixture

/-! ### Non-trivial witnesses of strict Anderson domination -/

section Witnesses

private lemma not_ae_eq_Icc_neg_one_one {B : Set ℝ}
    (hsub : Set.Ioc (1 : ℝ) 2 ⊆ B \ Set.Icc (-1 : ℝ) 1) :
    ¬ (B =ᵐ[volume] Set.Icc (-1 : ℝ) 1) := by
  intro hae
  have hle : volume (Set.Ioc (1 : ℝ) 2) ≤ 0 :=
    (MeasureTheory.ae_eq_set.mp hae).1 ▸ measure_mono hsub
  rw [Real.volume_Ioc] at hle; norm_num at hle

/-- Strict Anderson domination witness for the standard Cauchy / Student-t(`1`) distribution:
the shifted interval `[0, 2]` of length `2` has strictly smaller probability mass than the
centered interval `[-1, 1]`. -/
theorem studentTMeasure_one_Icc_zero_two_lt_Icc_neg_one_one :
    (TauCeti.Probability.studentTMeasure 1).real (Set.Icc 0 2) <
      (TauCeti.Probability.studentTMeasure 1).real (Set.Icc (-1) 1) := by
  rw [TauCeti.Probability.measureReal_studentTMeasure,
    TauCeti.Probability.measureReal_studentTMeasure]
  refine (isSymmUnimodalPDF_studentTPDFReal one_pos).setIntegral_lt_Icc_of_not_ae_eq
    (strictAntiOn_studentTPDFReal_Ici one_pos) measurableSet_Icc zero_le_one
    (by rw [Real.volume_Icc]; norm_num)
    (not_ae_eq_Icc_neg_one_one fun _ hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩,
      fun hx1 ↦ not_le.mpr hx.1 hx1.2⟩)

/-- Strict Anderson domination witness for the standard Cauchy / Student-t(`1`) distribution on
the split set `[-2, -1] ∪ [1, 2]` of Lebesgue measure `2` versus `[-1, 1]`. -/
theorem studentTMeasure_one_split_lt_Icc_neg_one_one :
    (TauCeti.Probability.studentTMeasure 1).real (Set.Icc (-2) (-1) ∪ Set.Icc 1 2) <
      (TauCeti.Probability.studentTMeasure 1).real (Set.Icc (-1) 1) := by
  rw [TauCeti.Probability.measureReal_studentTMeasure,
    TauCeti.Probability.measureReal_studentTMeasure]
  refine (isSymmUnimodalPDF_studentTPDFReal one_pos).setIntegral_lt_Icc_of_not_ae_eq
    (strictAntiOn_studentTPDFReal_Ici one_pos) (measurableSet_Icc.union measurableSet_Icc)
    zero_le_one ?_ (not_ae_eq_Icc_neg_one_one fun _ hx ↦
      ⟨Or.inr ⟨hx.1.le, hx.2⟩, fun hx1 ↦ not_le.mpr hx.1 hx1.2⟩)
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc]; norm_num

/-- Strict Anderson domination witness for `gaussianReal 0 1`: the shifted interval `[0, 2]` of
length `2` has strictly smaller probability mass than `[-1, 1]`. -/
theorem gaussianReal_zero_one_Icc_zero_two_lt_Icc_neg_one_one :
    (gaussianReal 0 1).real (Set.Icc 0 2) < (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  refine (isSymmUnimodalPDF_gaussianPDFReal one_pos).measureReal_withDensity_lt_Icc_of_not_ae_eq
    (strictAntiOn_gaussianPDFReal_Ici one_pos) measurableSet_Icc zero_le_one
    (by rw [Real.volume_Icc]; norm_num)
    (not_ae_eq_Icc_neg_one_one fun _ hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩,
      fun hx1 ↦ not_le.mpr hx.1 hx1.2⟩)

/-- Point-mass precision mixture witness: mixing with `Measure.dirac 1` recovers the standard
Gaussian density `gaussianPDFReal 0 1`. -/
theorem gaussianPrecisionMixturePDF_dirac_one :
    gaussianPrecisionMixturePDF (Measure.dirac 1) = gaussianPDFReal 0 1 := by
  funext x
  rw [gaussianPrecisionMixturePDF_apply, integral_dirac, gaussianPrecisionMixtureIntegrand_apply,
    ite_eq_left_iff.mpr fun h ↦ (h zero_lt_one).elim, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one, one_div, Real.sqrt_inv]
  ring_nf

end Witnesses

end PaperLib.ProbabilityTheory
