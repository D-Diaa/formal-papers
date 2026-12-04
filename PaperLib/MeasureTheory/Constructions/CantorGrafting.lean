module

public import PaperLib.MeasureTheory.Constructions.MeasureDeflation
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Concrete Atomic and Rescaled Ternary-Cantor Grafting Witnesses on $(0, 1)$

Building on `PaperLib.MeasureTheory.Constructions.MeasureDeflation`, the ternary Cantor set
`cantorSet` (`TauCeti.volume_cantorSet`), and the Cantor--Lebesgue Stieltjes probability measure
`TauCeti.cantorStieltjesFunction.measure`
(`TauCeti.cantorStieltjesFunction_measure_compl_cantorSet`),
this module constructs and characterizes two explicit one-dimensional grafting witnesses on
$(0, 1)$:

1. **Atomic Witness $(\delta_{1/2}, \{1/2\})$**: for the Dirac probability measure
   $\mu = \delta_{1/2}$ concentrated on $L = \{1/2\} \subset (0, 1)$, the grafted support is the
   closed interval $\widehat{L}_{\mu, 0, 1} = [1/2, 3/2]$ of Lebesgue measure $1$ with nonempty
   interior $(1/2, 3/2)$, and `MeasureTheory.measureDeflate` is Lebesgue-measure-preserving onto
   $(0, 1)$.
2. **Atomless Fat-Cantor Witness $(\Phi_* \mu_{\mathcal{K}}, \Phi(\mathcal{K}))$**: via the affine
   rescaling homeomorphism `MeasureTheory.rescaledCantorHomeo`
   ($\Phi(x) = \frac{1}{2}x + \frac{1}{4}$),
   the rescaled ternary Cantor set `MeasureTheory.rescaledCantorSet`
   ($L = \Phi(\mathcal{K}) \subseteq [1/4, 3/4] \subset (0, 1)$) and pushforward Cantor probability
   measure `MeasureTheory.rescaledCantorMeasure` ($\mu = \Phi_* \mu_{\mathcal{K}}$) form an
   uncountable closed Lebesgue-null empty-interior Cantor set carrying an atomless Borel
   probability measure whose grafted support $\widehat{L}_{\mu, 0, 1} \subseteq (0, 2)$ has empty
   interior, Lebesgue measure $1$, exact closed deflation image
   $D(\widehat{L}_{\mu, 0, 1}) = [0, 1] \ne (0, 1)$, and Lebesgue-measure-preserving deflation onto
   $(0, 1)$.

## Main declarations

- `MeasureTheory.rescaledCantorHomeo`, `MeasureTheory.rescaledCantorSet`,
  `MeasureTheory.rescaledCantorMeasure`: affine rescaling homeomorphism, rescaled ternary Cantor
  set in $[1/4, 3/4] \subset (0, 1)$, and pushforward Cantor probability measure.
- `MeasureTheory.graftedSupport_dirac_oneHalf`,
  `MeasureTheory.interior_graftedSupport_dirac_oneHalf`,
  `MeasureTheory.volume_graftedSupport_dirac_oneHalf`,
  `MeasureTheory.measurePreserving_measureDeflate_dirac_oneHalf`: explicit atomic grafting witness
  identities on $(0, 1)$.
- `MeasureTheory.instIsProbabilityMeasureRescaledCantorMeasure`,
  `MeasureTheory.instNullSingletonClassRescaledCantorMeasure`,
  `MeasureTheory.isClosed_rescaledCantorSet`, `MeasureTheory.not_countable_rescaledCantorSet`,
  `MeasureTheory.interior_rescaledCantorSet`, `MeasureTheory.volume_rescaledCantorSet`,
  `MeasureTheory.interior_graftedSupport_rescaledCantorMeasure`,
  `MeasureTheory.volume_graftedSupport_rescaledCantorMeasure`,
  `MeasureTheory.image_measureDeflate_graftedSupport_rescaledCantorMeasure`,
  `MeasureTheory.measurePreserving_measureDeflate_rescaledCantorMeasure`: explicit atomless
  fat-Cantor grafting witness identities on $(0, 1)$.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section AtomicWitness

private lemma oneHalf_mem_Ioo_zero_one : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

/-- Concentration of $\delta_{1/2}$ on $\{1/2\}$ inside $(0, 1)$:
$\delta_{1/2}((0, 1) \setminus \{1/2\}) = 0$. -/
theorem dirac_oneHalf_Ioo_sdiff_singleton :
    (Measure.dirac (1 / 2 : ℝ)) (Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}) = 0 := by
  rw [Measure.dirac_apply' _ (isOpen_Ioo.sdiff isClosed_singleton).measurableSet,
    indicator_of_notMem (by simp)]

/-- Total cumulative mass $f_{\delta_{1/2}, 0}(1) = 1$ of $\delta_{1/2}$ on $(0, 1)$. -/
@[grind =]
lemma intervalCDF_dirac_oneHalf_zero_one :
    intervalCDF (Measure.dirac (1 / 2 : ℝ)) 0 1 = 1 := by
  rw [intervalCDF_apply, Measure.real, Measure.dirac_apply' _ isOpen_Ioo.measurableSet,
    indicator_of_mem oneHalf_mem_Ioo_zero_one, Pi.one_apply, ENNReal.toReal_one]

/-- For $\delta_{1/2}$ and $\{1/2\} \subset (0, 1)$, the grafted support locus
$\widehat{L}_{\delta_{1/2}, 0, 1}$ equals the closed interval $[1/2, 3/2]$. -/
theorem graftedSupport_dirac_oneHalf :
    graftedSupport (Measure.dirac (1 / 2 : ℝ)) 0 1 {(1 / 2 : ℝ)} = Icc (1 / 2) (3 / 2) := by
  have h_low : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      measureGraft (Measure.dirac (1 / 2 : ℝ)) 0 x = x := fun x hx ↦ by
    have hnot : (1 / 2 : ℝ) ∉ Ioo 0 x := fun h ↦ by linarith [hx.2, h.2]
    rw [measureGraft_apply, intervalCDF_apply, Measure.real,
      Measure.dirac_apply' _ isOpen_Ioo.measurableSet, indicator_of_notMem hnot,
      ENNReal.toReal_zero, add_zero]
  have h_high : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      measureGraft (Measure.dirac (1 / 2 : ℝ)) 0 x = x + 1 := fun x hx ↦ by
    have hmem : (1 / 2 : ℝ) ∈ Ioo 0 x := ⟨by norm_num, hx.1⟩
    rw [measureGraft_apply, intervalCDF_apply, Measure.real,
      Measure.dirac_apply' _ isOpen_Ioo.measurableSet, indicator_of_mem hmem,
      Pi.one_apply, ENNReal.toReal_one]
  ext y
  simp only [mem_graftedSupport_iff, intervalCDF_dirac_oneHalf_zero_one, mem_Ioo, mem_image,
    Set.mem_sdiff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨⟨hy0, hy2⟩, hnot⟩
    refine ⟨le_of_not_gt fun hlt ↦ hnot ⟨y, ⟨⟨hy0, by linarith⟩, by linarith⟩,
      h_low y ⟨hy0, hlt⟩⟩, le_of_not_gt fun hgt ↦ hnot ⟨y - 1, ⟨⟨by linarith, by linarith⟩,
        by linarith⟩, by rw [h_high (y - 1) ⟨by linarith, by linarith⟩, sub_add_cancel]⟩⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ⟨x, ⟨⟨hx0, hx1⟩, hxne⟩, rfl⟩
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · rw [h_low x ⟨hx0, hlt⟩] at hy1
      linarith
    · rw [h_high x ⟨hgt, hx1⟩] at hy2
      linarith

/-- The interior of $\widehat{L}_{\delta_{1/2}, 0, 1}$ is the open interval $(1/2, 3/2)$. -/
theorem interior_graftedSupport_dirac_oneHalf :
    interior (graftedSupport (Measure.dirac (1 / 2 : ℝ)) 0 1 {(1 / 2 : ℝ)}) =
      Ioo (1 / 2) (3 / 2) := by
  rw [graftedSupport_dirac_oneHalf, interior_Icc]

/-- The atomic grafted support $\widehat{L}_{\delta_{1/2}, 0, 1}$ has nonempty interior. -/
theorem nonempty_interior_graftedSupport_dirac_oneHalf :
    (interior (graftedSupport (Measure.dirac (1 / 2 : ℝ)) 0 1 {(1 / 2 : ℝ)})).Nonempty := by
  rw [interior_graftedSupport_dirac_oneHalf]
  exact nonempty_Ioo.mpr (by norm_num)

/-- Exact Lebesgue measure $\mathrm{Leb}(\widehat{L}_{\delta_{1/2}, 0, 1}) = 1$. -/
theorem volume_graftedSupport_dirac_oneHalf :
    volume (graftedSupport (Measure.dirac (1 / 2 : ℝ)) 0 1 {(1 / 2 : ℝ)}) = 1 := by
  have hvolL : volume (Ioo (0 : ℝ) 1 ∩ {(1 / 2 : ℝ)}) = 0 :=
    measure_mono_null inter_subset_right Real.volume_singleton
  rw [volume_graftedSupport _ zero_le_one isClosed_singleton dirac_oneHalf_Ioo_sdiff_singleton
    hvolL, Measure.dirac_apply' _ isOpen_Ioo.measurableSet,
    indicator_of_mem oneHalf_mem_Ioo_zero_one, Pi.one_apply]

/-- Lebesgue measure preservation of `MeasureTheory.measureDeflate` from
$\widehat{L}_{\delta_{1/2}, 0, 1}$ onto $(0, 1)$. -/
theorem measurePreserving_measureDeflate_dirac_oneHalf :
    MeasurePreserving (measureDeflate (Measure.dirac (1 / 2 : ℝ)) 0 1)
      (volume.restrict (graftedSupport (Measure.dirac (1 / 2 : ℝ)) 0 1 {(1 / 2 : ℝ)}))
      (volume.restrict (Ioo 0 1)) := by
  have hvolL : volume (Ioo (0 : ℝ) 1 ∩ {(1 / 2 : ℝ)}) = 0 :=
    measure_mono_null inter_subset_right Real.volume_singleton
  simpa only [intervalCDF_dirac_oneHalf_zero_one] using
    measurePreserving_measureDeflate_graftedSupport (Measure.dirac (1 / 2 : ℝ)) zero_le_one
      isClosed_singleton dirac_oneHalf_Ioo_sdiff_singleton hvolL

end AtomicWitness

section RescaledCantorWitness

/-- Affine rescaling homeomorphism $\Phi : \mathbb{R} \simeq_t \mathbb{R}$ given by
$\Phi(x) = \frac{1}{2} x + \frac{1}{4}$, mapping $[0, 1]$ onto $[1/4, 3/4] \subset (0, 1)$. -/
noncomputable def rescaledCantorHomeo : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).trans (Homeomorph.addRight (1 / 4 : ℝ))

/-- Evaluation formula $\Phi(x) = \frac{1}{2} x + \frac{1}{4}$ for
`MeasureTheory.rescaledCantorHomeo`. -/
@[simp, grind =]
lemma rescaledCantorHomeo_apply (x : ℝ) : rescaledCantorHomeo x = 1 / 2 * x + 1 / 4 :=
  rfl

/-- Inverse evaluation formula $\Phi^{-1}(y) = 2 (y - \frac{1}{4})$ for
`MeasureTheory.rescaledCantorHomeo`. -/
@[simp, grind =]
lemma rescaledCantorHomeo_symm_apply (y : ℝ) : rescaledCantorHomeo.symm y = 2 * (y - 1 / 4) := by
  rw [Homeomorph.symm_apply_eq, rescaledCantorHomeo_apply]
  ring

/-- Definitional formula for `MeasureTheory.rescaledCantorHomeo`. -/
lemma rescaledCantorHomeo_def :
    rescaledCantorHomeo =
      (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).trans (Homeomorph.addRight (1 / 4 : ℝ)) :=
  rfl

/-- The rescaled ternary Cantor set $\Phi(\mathcal{K}) \subseteq [1/4, 3/4] \subset (0, 1)$,
defined as the image of `cantorSet` under `MeasureTheory.rescaledCantorHomeo`. -/
noncomputable def rescaledCantorSet : Set ℝ :=
  rescaledCantorHomeo '' cantorSet

/-- A real number $y$ belongs to `MeasureTheory.rescaledCantorSet` if and only if
$\Phi^{-1}(y) \in \mathcal{K}$. -/
@[simp, grind =]
lemma mem_rescaledCantorSet_iff {y : ℝ} :
    y ∈ rescaledCantorSet ↔ rescaledCantorHomeo.symm y ∈ cantorSet := by
  refine ⟨?_, fun hy ↦ ⟨rescaledCantorHomeo.symm y, hy, rescaledCantorHomeo.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa only [Homeomorph.symm_apply_apply] using hx

/-- Definitional formula for `MeasureTheory.rescaledCantorSet`. -/
lemma rescaledCantorSet_def : rescaledCantorSet = rescaledCantorHomeo '' cantorSet :=
  rfl

/-- Pushforward Cantor probability measure $\Phi_* \mu_{\mathcal{K}}$ on $\mathbb{R}$ supported on
`MeasureTheory.rescaledCantorSet`, built from `TauCeti.cantorStieltjesFunction.measure`. -/
noncomputable def rescaledCantorMeasure : Measure ℝ :=
  TauCeti.cantorStieltjesFunction.measure.map rescaledCantorHomeo

/-- Evaluation of `MeasureTheory.rescaledCantorMeasure` on any Borel measurable set via its
preimage under `MeasureTheory.rescaledCantorHomeo`. -/
@[simp, grind =]
lemma rescaledCantorMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    rescaledCantorMeasure s = TauCeti.cantorStieltjesFunction.measure (rescaledCantorHomeo ⁻¹' s) :=
  Measure.map_apply rescaledCantorHomeo.continuous.measurable hs

/-- Definitional formula for `MeasureTheory.rescaledCantorMeasure`. -/
lemma rescaledCantorMeasure_def :
    rescaledCantorMeasure = TauCeti.cantorStieltjesFunction.measure.map rescaledCantorHomeo :=
  rfl

/-- `MeasureTheory.rescaledCantorMeasure` is a Borel probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureRescaledCantorMeasure :
    IsProbabilityMeasure rescaledCantorMeasure :=
  ⟨by rw [rescaledCantorMeasure_apply MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `MeasureTheory.rescaledCantorMeasure` has no atoms (`MeasureTheory.NullSingletonClass`). -/
instance instNullSingletonClassRescaledCantorMeasure :
    NullSingletonClass rescaledCantorMeasure :=
  ⟨fun y ↦ by
    rw [rescaledCantorMeasure_apply (measurableSet_singleton y)]
    have hsub : rescaledCantorHomeo ⁻¹' {y} ⊆ {rescaledCantorHomeo.symm y} := fun z hz ↦ by
      rw [mem_preimage, mem_singleton_iff] at hz
      rw [mem_singleton_iff, ← hz, Homeomorph.symm_apply_apply]
    exact measure_mono_null hsub (measure_singleton _)⟩

/-- Closedness of `MeasureTheory.rescaledCantorSet` in $\mathbb{R}$. -/
theorem isClosed_rescaledCantorSet : IsClosed rescaledCantorSet := by
  rw [rescaledCantorSet_def]
  exact rescaledCantorHomeo.isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_cantorSet

/-- Inclusion $\Phi(\mathcal{K}) \subseteq [1/4, 3/4]$ of `MeasureTheory.rescaledCantorSet`. -/
theorem rescaledCantorSet_subset_Icc : rescaledCantorSet ⊆ Icc (1 / 4) (3 / 4) := by
  rw [rescaledCantorSet_def]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := cantorSet_subset_unitInterval hx
  rw [rescaledCantorHomeo_apply]
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- Strict open-unit-interval inclusion $\Phi(\mathcal{K}) \subseteq (0, 1)$ of
`MeasureTheory.rescaledCantorSet`. -/
theorem rescaledCantorSet_subset_Ioo : rescaledCantorSet ⊆ Ioo 0 1 :=
  rescaledCantorSet_subset_Icc.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

/-- Nonemptiness of `MeasureTheory.rescaledCantorSet`. -/
theorem rescaledCantorSet_nonempty : rescaledCantorSet.Nonempty := by
  rw [rescaledCantorSet_def]
  exact ⟨rescaledCantorHomeo 0, ⟨0, zero_mem_cantorSet, rfl⟩⟩

/-- Zero Lebesgue measure $\mathrm{Leb}(\Phi(\mathcal{K})) = 0$ of
`MeasureTheory.rescaledCantorSet`. -/
theorem volume_rescaledCantorSet : volume rescaledCantorSet = 0 := by
  have h_hom : rescaledCantorSet = AffineMap.homothety (1 / 2 : ℝ) (1 / 2 : ℝ) '' cantorSet := by
    rw [rescaledCantorSet_def]
    refine image_congr fun x _ ↦ ?_
    simp [rescaledCantorHomeo_apply, AffineMap.homothety_apply]
    ring
  rw [h_hom, Measure.addHaar_image_homothety, TauCeti.volume_cantorSet, mul_zero]

/-- Empty interior $\mathrm{int}(\Phi(\mathcal{K})) = \emptyset$ of
`MeasureTheory.rescaledCantorSet`. -/
theorem interior_rescaledCantorSet : interior rescaledCantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨l, u, ⟨hlx, hxu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  have hvol : volume (Ioo l u) = 0 := measure_mono_null hlu volume_rescaledCantorSet
  rw [Real.volume_Ioo] at hvol
  linarith [ENNReal.ofReal_eq_zero.mp hvol]

/-- Null complement $\mu(\mathbb{R} \setminus \Phi(\mathcal{K})) = 0$ for
`MeasureTheory.rescaledCantorMeasure`. -/
theorem rescaledCantorMeasure_compl_rescaledCantorSet :
    rescaledCantorMeasure rescaledCantorSetᶜ = 0 := by
  rw [rescaledCantorMeasure_apply isClosed_rescaledCantorSet.measurableSet.compl, preimage_compl,
    rescaledCantorSet_def, preimage_image_eq _ rescaledCantorHomeo.injective,
    TauCeti.cantorStieltjesFunction_measure_compl_cantorSet]

/-- Full mass $\mu(\Phi(\mathcal{K})) = 1$ on `MeasureTheory.rescaledCantorSet`. -/
theorem rescaledCantorMeasure_rescaledCantorSet :
    rescaledCantorMeasure rescaledCantorSet = 1 :=
  (prob_compl_eq_zero_iff isClosed_rescaledCantorSet.measurableSet).mp
    rescaledCantorMeasure_compl_rescaledCantorSet

/-- Uncountability of `MeasureTheory.rescaledCantorSet`. -/
theorem not_countable_rescaledCantorSet : ¬ rescaledCantorSet.Countable := fun hc ↦
  one_ne_zero (rescaledCantorMeasure_rescaledCantorSet.symm.trans
    (Set.Countable.measure_zero hc rescaledCantorMeasure))

/-- Full open-unit-interval mass $\mu((0, 1)) = 1$ of `MeasureTheory.rescaledCantorMeasure`. -/
theorem rescaledCantorMeasure_Ioo_zero_one :
    rescaledCantorMeasure (Ioo 0 1) = 1 :=
  le_antisymm prob_le_one
    (rescaledCantorMeasure_rescaledCantorSet ▸ measure_mono rescaledCantorSet_subset_Ioo)

/-- Concentration $\mu((0, 1) \setminus \Phi(\mathcal{K})) = 0$ inside $(0, 1)$. -/
theorem rescaledCantorMeasure_Ioo_sdiff_rescaledCantorSet :
    rescaledCantorMeasure (Ioo 0 1 \ rescaledCantorSet) = 0 :=
  measure_mono_null (fun _ hx ↦ hx.2) rescaledCantorMeasure_compl_rescaledCantorSet

/-- Total cumulative mass $f_{\mu, 0}(1) = 1$ of `MeasureTheory.rescaledCantorMeasure` on
$(0, 1)$. -/
@[simp, grind =]
lemma intervalCDF_rescaledCantorMeasure_zero_one :
    intervalCDF rescaledCantorMeasure 0 1 = 1 := by
  rw [intervalCDF_apply, Measure.real, rescaledCantorMeasure_Ioo_zero_one, ENNReal.toReal_one]

/-- Inclusion $\widehat{L}_{\mu, 0, 1} \subseteq (0, 2)$ of the fat-Cantor grafted support. -/
theorem graftedSupport_rescaledCantorMeasure_subset_Ioo :
    graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet ⊆ Ioo 0 2 := by
  simpa only [intervalCDF_rescaledCantorMeasure_zero_one, (by norm_num : (1 : ℝ) + 1 = 2)] using
    graftedSupport_subset_Ioo rescaledCantorMeasure 0 1 rescaledCantorSet

/-- Empty interior $\mathrm{int}(\widehat{L}_{\mu, 0, 1}) = \emptyset$ of the fat-Cantor grafted
support. -/
theorem interior_graftedSupport_rescaledCantorMeasure :
    interior (graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet) = ∅ :=
  interior_graftedSupport_eq_empty rescaledCantorMeasure zero_lt_one interior_rescaledCantorSet

/-- Exact Lebesgue measure $\mathrm{Leb}(\widehat{L}_{\mu, 0, 1}) = 1$ of the fat-Cantor grafted
support. -/
theorem volume_graftedSupport_rescaledCantorMeasure :
    volume (graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet) = 1 := by
  have hvol_inter : volume (Ioo 0 1 ∩ rescaledCantorSet) = 0 :=
    measure_mono_null inter_subset_right volume_rescaledCantorSet
  rw [volume_graftedSupport rescaledCantorMeasure zero_le_one isClosed_rescaledCantorSet
    rescaledCantorMeasure_Ioo_sdiff_rescaledCantorSet hvol_inter,
    rescaledCantorMeasure_Ioo_zero_one]

/-- Exact closed-interval deflation image $D_{\mu, 0, 1}(\widehat{L}_{\mu, 0, 1}) = [0, 1]$. -/
theorem image_measureDeflate_graftedSupport_rescaledCantorMeasure :
    measureDeflate rescaledCantorMeasure 0 1 ''
      graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet = Icc 0 1 := by
  simpa only [intervalCDF_rescaledCantorMeasure_zero_one] using
    image_measureDeflate_graftedSupport_eq_Icc rescaledCantorMeasure isClosed_rescaledCantorSet
      rescaledCantorSet_subset_Ioo rescaledCantorSet_nonempty
      rescaledCantorMeasure_Ioo_sdiff_rescaledCantorSet

/-- Strict refutation $D_{\mu, 0, 1}(\widehat{L}_{\mu, 0, 1}) \ne (0, 1)$ of the open-interval
deflation range for the atomless rescaled Cantor witness on $(0, 1)$. -/
theorem not_image_measureDeflate_graftedSupport_rescaledCantorMeasure_eq_Ioo :
    measureDeflate rescaledCantorMeasure 0 1 ''
      graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet ≠ Ioo 0 1 := by
  simpa only [intervalCDF_rescaledCantorMeasure_zero_one] using
    not_image_measureDeflate_graftedSupport_eq_Ioo rescaledCantorMeasure isClosed_rescaledCantorSet
      rescaledCantorSet_subset_Ioo rescaledCantorSet_nonempty
      rescaledCantorMeasure_Ioo_sdiff_rescaledCantorSet

/-- Lebesgue measure preservation of `MeasureTheory.measureDeflate` from the fat-Cantor grafted
support $\widehat{L}_{\mu, 0, 1}$ onto $(0, 1)$ for `MeasureTheory.rescaledCantorMeasure`. -/
theorem measurePreserving_measureDeflate_rescaledCantorMeasure :
    MeasurePreserving (measureDeflate rescaledCantorMeasure 0 1)
      (volume.restrict (graftedSupport rescaledCantorMeasure 0 1 rescaledCantorSet))
      (volume.restrict (Ioo 0 1)) := by
  have hvol_inter : volume (Ioo 0 1 ∩ rescaledCantorSet) = 0 :=
    measure_mono_null inter_subset_right volume_rescaledCantorSet
  simpa only [intervalCDF_rescaledCantorMeasure_zero_one] using
    measurePreserving_measureDeflate_graftedSupport rescaledCantorMeasure zero_le_one
      isClosed_rescaledCantorSet rescaledCantorMeasure_Ioo_sdiff_rescaledCantorSet hvol_inter

end RescaledCantorWitness

end MeasureTheory
