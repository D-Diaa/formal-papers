module

public import PaperLib.MeasureTheory.MeasurableSpace.NullAugmentation
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.Analysis.Real.Cardinality

import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.Probability.Kernel.Randomization

/-!
# Countably Generated Measures, Saturated Spaces, and Keisler–Sun Purification

This module develops countably generated measures modulo null sets, saturated (nowhere countably
generated) measure spaces in the sense of Maharam and Keisler–Sun, concrete existence of saturated
probability spaces via uncountable hypercube fair-coin products $\{0, 1\}^{\kappa}$, conditional
dyadic splitting over countably generated sub-$\sigma$-algebras, and the Keisler–Sun measurable
purification and characterization theorem.

On a measurable space $(\Omega, m_0)$, a measure $\mu$ is countably generated modulo null sets
(`MeasureTheory.IsCountablyGeneratedMeasure`) if a countable subfamily $\mathcal{C} \subseteq m_0$
approximates every $m_0$-measurable set up to $\mu$-null symmetric difference—equivalently, if
$m_0 \le \mathrm{augmentSigma}\, m\, \mu$ for some countably generated sub-$\sigma$-algebra
$m \le m_0$. Dual to countable generation, $\mu$ is saturated (`MeasureTheory.IsSaturatedMeasure`)
if $\mu|_S$ fails to be countably generated modulo null sets for every $S \in m_0$ with
$\mu(S) > 0$, which coincides unconditionally with the textbook subspace condition on
$(S, m_0|_S, \mu(S)^{-1} \cdot \iota_S^*(\mu|_S))$.

Every semifinite (in particular, every finite) saturated measure is atomless
(`MeasureTheory.instIsAtomlessOfIsSaturatedMeasure`), while atomless standard Borel probability
spaces such as $([0, 1], \lambda)$ and $(\mathbb{N} \to \mathrm{Bool}, \mu_{\mathrm{coin}})$ fail
saturation. Uncountable hypercube fair-coin spaces $(\kappa \to \mathrm{Bool},
\mathrm{fairCoinHyperMeasure}\, \kappa)$ (in particular $\kappa = \mathbb{R}$) provide concrete
saturated probability spaces under standard Lean axioms. Over any countably generated
sub-$\sigma$-algebra $m_1 \le m_0$, Radon–Nikodym halving and greedy exhaustion split a finite
saturated measure into exact conditional halves, yielding conditionally independent uniform noise
and the Keisler–Sun purification equivalence: a probability space $(\Omega, P)$ is saturated if and
only if every joint Borel probability law $\mu$ on $X \times Y$ with $\mu \circ \pi_1^{-1} =
P \circ f^{-1}$ lifts to a measurable pair $\omega \mapsto (f(\omega), g(\omega))$.

## Main declarations

- `MeasureTheory.IsCountablyGeneratedMeasure`, `MeasureTheory.isCountablyGeneratedMeasure_iff`,
  `MeasureTheory.isCountablyGeneratedMeasure_iff_exists_augmentSigma`,
  `MeasureTheory.isCountablyGeneratedMeasure_iff_exists_augmentSigma_eq`: countable generation of a
  measure modulo null sets and equivalence with `MeasureTheory.augmentSigma`.
- `MeasureTheory.instIsCountablyGeneratedMeasureOfCountablyGenerated`,
  `MeasureTheory.instIsCountablyGeneratedMeasureZero`,
  `MeasureTheory.instIsCountablyGeneratedMeasureDirac`,
  `MeasureTheory.IsCountablyGeneratedMeasure.of_absolutelyContinuous`,
  `MeasureTheory.IsCountablyGeneratedMeasure.restrict`,
  `MeasureTheory.isCountablyGeneratedMeasure_smul_iff`: permanence and base instances for
  `IsCountablyGeneratedMeasure`.
- `MeasureTheory.IsSaturatedMeasure`, `MeasureTheory.isSaturatedMeasure_iff`,
  `MeasureTheory.isCountablyGeneratedMeasure_comap_subtype_iff`,
  `MeasureTheory.isCountablyGeneratedMeasure_rescaled_comap_subtype_iff`,
  `MeasureTheory.isSaturatedMeasure_iff_comap_subtype`,
  `MeasureTheory.isSaturatedMeasure_iff_rescaled_comap_subtype`: saturated measures and exact
  equivalence with subspace restrictions and rescaled subspace probability measures.
- `MeasureTheory.IsSaturatedMeasure.isAtomless_of_isSemifinite`,
  `MeasureTheory.instIsAtomlessOfIsSaturatedMeasure`, `MeasureTheory.IsSaturatedMeasure.restrict`,
  `MeasureTheory.IsSaturatedMeasure.smul`,
  `MeasureTheory.not_isSaturatedMeasure_of_countablyGenerated`,
  `MeasureTheory.not_isSaturatedMeasure_volume_unitInterval`,
  `MeasureTheory.not_isSaturatedMeasure_fairCoinMeasure`: atomlessness, permanence, and countably
  generated obstructions.
- `MeasureTheory.fairCoinHyperMeasure`, `MeasureTheory.isSaturatedMeasure_fairCoinHyperMeasure`,
  `MeasureTheory.instIsSaturatedMeasureFairCoinHyperMeasure`,
  `MeasureTheory.isSaturatedMeasure_fairCoinHyperMeasure_iff`,
  `MeasureTheory.exists_saturated_probability_space`: hypercube fair-coin product measures and
  saturation iff the coordinate index type is uncountable.
- `MeasureTheory.IsSaturatedMeasure.exists_measurableSet_inter_eq_half`,
  `MeasureTheory.IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_fairCoin`,
  `MeasureTheory.IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_volume`,
  `MeasureTheory.IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod`: conditional dyadic
  splitting and conditionally independent noise extraction.
- `MeasureTheory.IsSaturatedMeasure.exists_measurable_map_prodMk_eq_of_countablyGenerated`,
  `MeasureTheory.IsSaturatedMeasure.exists_measurable_map_prodMk_eq`,
  `MeasureTheory.isSaturatedMeasure_iff_forall_exists_measurable_map_prodMk_eq`,
  `MeasureTheory.not_exists_measurable_map_id_prodMk_eq_prod_fairCoinBit`,
  `MeasureTheory.not_exists_measurable_map_prodMk_eq_unitInterval`: Keisler–Sun purification, full
  saturation characterization, and sharpness witnesses on non-saturated spaces.
-/

public section

open Filter Function MeasurableSpace Set
open scoped ENNReal NNReal Topology symmDiff

namespace MeasureTheory

/-! ### 1. Countably generated measures modulo null sets -/

section CountablyGeneratedMeasure

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- A measure $\mu$ on $(\Omega, m_0)$ is countably generated modulo null sets if there exists a
countable family $\mathcal{C} \subseteq m_0$ of measurable sets such that every $m_0$-measurable
set $A$ agrees up to $\mu$-null symmetric difference with a set measurable in
$\sigma(\mathcal{C})$. -/
class IsCountablyGeneratedMeasure (μ : Measure Ω) : Prop where
  /-- Existence of a countable measurable family generating $m_0$ up to $\mu$-null symmetric
  differences. -/
  exists_countable_symmDiff_null :
    ∃ C : Set (Set Ω), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet A →
        ∃ B, MeasurableSet[MeasurableSpace.generateFrom C] B ∧ μ (symmDiff A B) = 0

/-- Defining characterization of `MeasureTheory.IsCountablyGeneratedMeasure`. -/
@[simp, grind =]
theorem isCountablyGeneratedMeasure_iff {μ : Measure Ω} :
    IsCountablyGeneratedMeasure μ ↔
      ∃ C : Set (Set Ω), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
        ∀ ⦃A : Set Ω⦄, MeasurableSet A →
          ∃ B, MeasurableSet[MeasurableSpace.generateFrom C] B ∧ μ (symmDiff A B) = 0 :=
  ⟨fun h ↦ h.exists_countable_symmDiff_null, fun h ↦ ⟨h⟩⟩

/-- A measure $\mu$ on $(\Omega, m_0)$ is countably generated modulo null sets if and only if there
exists a countably generated sub-$\sigma$-algebra $m \le m_0$ whose $\mu$-null augmentation
`MeasureTheory.augmentSigma` dominates $m_0$. -/
theorem isCountablyGeneratedMeasure_iff_exists_augmentSigma {μ : Measure Ω} :
    IsCountablyGeneratedMeasure μ ↔
      ∃ m : MeasurableSpace Ω, m ≤ m₀ ∧ @MeasurableSpace.CountablyGenerated Ω m ∧
        m₀ ≤ @augmentSigma Ω m m₀ μ := by
  constructor
  · rintro ⟨C, hC_cnt, hC_meas, hC_gen⟩
    refine ⟨MeasurableSpace.generateFrom C, MeasurableSpace.generateFrom_le hC_meas,
      @MeasurableSpace.CountablyGenerated.mk Ω (MeasurableSpace.generateFrom C)
        ⟨C, hC_cnt, rfl⟩, fun A hA ↦ ?_⟩
    obtain ⟨B, hB, hnull⟩ := hC_gen hA
    exact @measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem Ω
      (MeasurableSpace.generateFrom C) m₀ μ A B hB
      ⟨hA.symmDiff (MeasurableSpace.generateFrom_le hC_meas B hB), hnull⟩
  · rintro ⟨m, hm, hcg, hle⟩
    obtain ⟨C, hC_cnt, hm_eq⟩ := hcg.isCountablyGenerated
    refine @IsCountablyGeneratedMeasure.mk Ω m₀ μ ⟨C, hC_cnt, fun s hs ↦ hm s (hm_eq ▸
      @MeasurableSpace.measurableSet_generateFrom Ω C s hs), fun A hA ↦ ?_⟩
    obtain ⟨B, hB, hnull⟩ :=
      (@measurableSet_augmentSigma_iff_exists_symmDiff_mem_nullSetSystem Ω m m₀ μ hm A).mp
        (hle A hA)
    exact ⟨B, hm_eq ▸ hB, hnull.2⟩

/-- A measure $\mu$ on $(\Omega, m_0)$ is countably generated modulo null sets if and only if
$\mathrm{augmentSigma}\, m\, \mu = m_0$ for some countably generated sub-$\sigma$-algebra
$m \le m_0$. -/
theorem isCountablyGeneratedMeasure_iff_exists_augmentSigma_eq {μ : Measure Ω} :
    IsCountablyGeneratedMeasure μ ↔
      ∃ m : MeasurableSpace Ω, m ≤ m₀ ∧ @MeasurableSpace.CountablyGenerated Ω m ∧
        @augmentSigma Ω m m₀ μ = m₀ := by
  rw [isCountablyGeneratedMeasure_iff_exists_augmentSigma]
  exact exists_congr fun m ↦ and_congr_right fun hm ↦ and_congr_right fun _ ↦
    ⟨fun hle ↦ le_antisymm (@augmentSigma_le Ω m m₀ μ hm) hle, fun heq ↦ heq.symm.le⟩

/-- Every measure on a countably generated measurable space is countably generated modulo null
sets. -/
instance instIsCountablyGeneratedMeasureOfCountablyGenerated
    [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) :
    IsCountablyGeneratedMeasure μ :=
  isCountablyGeneratedMeasure_iff_exists_augmentSigma.mpr
    ⟨m₀, le_rfl, inferInstance, le_augmentSigma m₀ μ⟩

/-- The zero measure on any measurable space is countably generated modulo null sets. -/
instance instIsCountablyGeneratedMeasureZero : IsCountablyGeneratedMeasure (0 : Measure Ω) where
  exists_countable_symmDiff_null :=
    ⟨∅, countable_empty, fun _ h ↦ h.elim, fun _ _ ↦
      ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.generateFrom ∅), by simp⟩⟩

/-- Every Dirac measure `Measure.dirac x` on an arbitrary measurable space is countably generated
modulo null sets (generated by $\emptyset$, even when $\{x\}$ is not measurable). -/
instance instIsCountablyGeneratedMeasureDirac (x : Ω) :
    IsCountablyGeneratedMeasure (Measure.dirac x) where
  exists_countable_symmDiff_null := by
    refine ⟨∅, countable_empty, fun _ h ↦ h.elim, fun A hA ↦ ?_⟩
    by_cases hx : x ∈ A
    · refine ⟨univ, @MeasurableSet.univ Ω (MeasurableSpace.generateFrom ∅), ?_⟩
      have htop : symmDiff A univ = Aᶜ := by ext y; simp [mem_symmDiff]
      rw [htop, Measure.dirac_apply' x hA.compl]
      simp [hx]
    · refine ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.generateFrom ∅), ?_⟩
      have hbot : symmDiff A ∅ = A := by ext y; simp [mem_symmDiff]
      rw [hbot, Measure.dirac_apply' x hA]
      simp [hx]

/-- Countable generation modulo null sets transfers downward along absolute continuity
$\nu \ll \mu$. -/
theorem IsCountablyGeneratedMeasure.of_absolutelyContinuous {μ ν : Measure Ω}
    [IsCountablyGeneratedMeasure μ] (hνμ : ν ≪ μ) : IsCountablyGeneratedMeasure ν := by
  obtain ⟨C, hC_cnt, hC_meas, hC_gen⟩ := IsCountablyGeneratedMeasure.exists_countable_symmDiff_null
    (μ := μ)
  refine ⟨C, hC_cnt, hC_meas, fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hnull⟩ := hC_gen hA
  exact ⟨B, hB, hνμ hnull⟩

/-- Mutually absolutely continuous measures are simultaneously countably generated modulo null sets.
-/
theorem isCountablyGeneratedMeasure_iff_of_absolutelyContinuous {μ ν : Measure Ω}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    IsCountablyGeneratedMeasure μ ↔ IsCountablyGeneratedMeasure ν :=
  ⟨fun _ ↦ IsCountablyGeneratedMeasure.of_absolutelyContinuous hνμ,
   fun _ ↦ IsCountablyGeneratedMeasure.of_absolutelyContinuous hμν⟩

/-- Restricting a countably generated measure modulo null sets to an arbitrary subset preserves
countable generation modulo null sets. -/
theorem IsCountablyGeneratedMeasure.restrict {μ : Measure Ω} [IsCountablyGeneratedMeasure μ]
    (S : Set Ω) : IsCountablyGeneratedMeasure (μ.restrict S) :=
  IsCountablyGeneratedMeasure.of_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous

/-- Scaling a countably generated measure modulo null sets by any scalar $c \in [0, \infty]$
preserves countable generation modulo null sets. -/
theorem IsCountablyGeneratedMeasure.smul {μ : Measure Ω} [IsCountablyGeneratedMeasure μ]
    (c : ℝ≥0∞) : IsCountablyGeneratedMeasure (c • μ) := by
  obtain ⟨C, hC_cnt, hC_meas, hC_gen⟩ := IsCountablyGeneratedMeasure.exists_countable_symmDiff_null
    (μ := μ)
  refine ⟨C, hC_cnt, hC_meas, fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hnull⟩ := hC_gen hA
  exact ⟨B, hB, by simp [hnull]⟩

/-- For any nonzero scalar $c \in (0, \infty]$, $c \bullet \mu$ is countably generated modulo null
sets if and only if $\mu$ is. -/
theorem isCountablyGeneratedMeasure_smul_iff {μ : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsCountablyGeneratedMeasure (c • μ) ↔ IsCountablyGeneratedMeasure μ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsCountablyGeneratedMeasure.smul c⟩
  obtain ⟨C, hC_cnt, hC_meas, hC_gen⟩ := h.exists_countable_symmDiff_null
  refine ⟨C, hC_cnt, hC_meas, fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hnull⟩ := hC_gen hA
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hnull
  exact ⟨B, hB, hnull.resolve_left hc⟩

end CountablyGeneratedMeasure

/-! ### 2. Saturated measures, subspace restriction equivalence, and atomlessness -/

section SaturatedMeasure

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- A measure $\mu$ on $(\Omega, m_0)$ is saturated (nowhere countably generated, in the sense of
Maharam and Keisler–Sun) if for every measurable set $S$ with $0 < \mu(S)$, the restricted measure
$\mu|_S$ is not countably generated modulo null sets. -/
class IsSaturatedMeasure (μ : Measure Ω) : Prop where
  /-- No measurable set of positive measure carries a countably generated restriction modulo null
  sets. -/
  not_isCountablyGeneratedMeasure_restrict :
    ∀ ⦃S : Set Ω⦄, MeasurableSet S → 0 < μ S → ¬ IsCountablyGeneratedMeasure (μ.restrict S)

/-- Defining characterization of `MeasureTheory.IsSaturatedMeasure`. -/
@[simp, grind =]
theorem isSaturatedMeasure_iff {μ : Measure Ω} :
    IsSaturatedMeasure μ ↔
      ∀ ⦃S : Set Ω⦄, MeasurableSet S → 0 < μ S → ¬ IsCountablyGeneratedMeasure (μ.restrict S) :=
  ⟨fun h ↦ h.not_isCountablyGeneratedMeasure_restrict, fun h ↦ ⟨h⟩⟩

/-- Pulling back $\mu|_S$ along the subspace inclusion $\iota_S : S \hookrightarrow \Omega$ of a
measurable set $S$ agrees with pulling back $\mu$ directly. -/
@[simp]
theorem comap_subtype_coe_restrict_eq {μ : Measure Ω} {S : Set Ω} (hS : MeasurableSet S) :
    Measure.comap (Subtype.val : S → Ω) (μ.restrict S) =
      Measure.comap (Subtype.val : S → Ω) μ := by
  have hemb := MeasurableEmbedding.subtype_coe hS
  ext U hU
  rw [hemb.comap_apply, hemb.comap_apply, Measure.restrict_apply (hemb.measurableSet_image.mpr hU),
    inter_eq_left.mpr ((image_subset_range _ _).trans_eq Subtype.range_coe)]

/-- **Subspace equivalence for countable generation**: for a measurable set $S \subseteq \Omega$,
the subspace pullback measure `Measure.comap Subtype.val (μ.restrict S)` on `{x : Ω // x ∈ S}`
(equipped with the trace $\sigma$-algebra $\{S \cap S' \mid S' \in m_0\}$) is countably generated
modulo null sets if and only if $\mu|_S$ is countably generated modulo null sets on $\Omega$. -/
theorem isCountablyGeneratedMeasure_comap_subtype_iff {μ : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) :
    IsCountablyGeneratedMeasure (Measure.comap (Subtype.val : S → Ω) (μ.restrict S)) ↔
      IsCountablyGeneratedMeasure (μ.restrict S) := by
  let ι : S → Ω := Subtype.val
  have hemb : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hS
  have hbridge : ∀ (A B : Set Ω),
      (Measure.comap ι (μ.restrict S)) (symmDiff (ι ⁻¹' A) (ι ⁻¹' B)) =
        (μ.restrict S) (symmDiff A B) := fun A B ↦ by
    have hpre : symmDiff (ι ⁻¹' A) (ι ⁻¹' B) = ι ⁻¹' symmDiff A B := rfl
    have himg : ι '' (ι ⁻¹' symmDiff A B) = symmDiff A B ∩ S := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
    rw [hpre, hemb.comap_apply, himg, ← Measure.restrict_apply' hS,
      Measure.restrict_restrict hS, inter_self]
  constructor
  · rintro ⟨C, hC_cnt, hC_meas, hC_gen⟩
    let C₀ : Set (Set Ω) := (image ι) '' C
    have hC₀_meas : ∀ s ∈ C₀, MeasurableSet s := by
      rintro _ ⟨c, hc, rfl⟩
      exact hemb.measurableSet_image.mpr (hC_meas c hc)
    have hcomap : MeasurableSpace.comap ι (MeasurableSpace.generateFrom C₀) =
        MeasurableSpace.generateFrom C := by
      rw [MeasurableSpace.comap_generateFrom]
      congr 1
      ext c
      simp only [C₀, mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨d, hd, heq⟩ ↦ ?_, fun hc ↦ ⟨c, hc, preimage_image_eq c Subtype.val_injective⟩⟩
      rw [preimage_image_eq d Subtype.val_injective] at heq
      exact heq ▸ hd
    refine ⟨C₀, hC_cnt.image _, hC₀_meas, fun A hA ↦ ?_⟩
    obtain ⟨B', hB', hnull⟩ := hC_gen (hemb.measurable hA)
    rw [← hcomap] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    exact ⟨B, hB, (hbridge A B).symm.trans hnull⟩
  · rintro ⟨C₀, hC₀_cnt, hC₀_meas, hC₀_gen⟩
    let C : Set (Set S) := (preimage ι) '' C₀
    have hC_meas : ∀ c ∈ C, MeasurableSet c := by
      rintro _ ⟨s, hs, rfl⟩
      exact hemb.measurable (hC₀_meas s hs)
    refine ⟨C, hC₀_cnt.image _, hC_meas, fun A' hA' ↦ ?_⟩
    have hA : MeasurableSet (ι '' A') := hemb.measurableSet_image.mpr hA'
    obtain ⟨B, hB, hnull⟩ := hC₀_gen hA
    have hB' : MeasurableSet[MeasurableSpace.generateFrom C] (ι ⁻¹' B) := by
      rw [← MeasurableSpace.comap_generateFrom]
      exact ⟨B, hB, rfl⟩
    have hpreA : ι ⁻¹' (ι '' A') = A' := preimage_image_eq A' Subtype.val_injective
    refine ⟨ι ⁻¹' B, hB', ?_⟩
    simpa only [hpreA] using (hbridge (ι '' A') B).trans hnull

/-- When $S$ is measurable with $0 < \mu(S) < \infty$, the rescaled subspace restriction
$\mu(S)^{-1} \bullet \iota_S^*(\mu|_S)$ is a probability measure on `{x : Ω // x ∈ S}`. -/
theorem isProbabilityMeasure_rescaled_comap_subtype {μ : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) (hpos : 0 < μ S) (hfin : μ S ≠ ∞) :
    IsProbabilityMeasure ((μ S)⁻¹ • Measure.comap (Subtype.val : S → Ω) (μ.restrict S)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe hS).comap_apply,
    image_univ, Subtype.range_coe, Measure.restrict_apply_self,
    ENNReal.inv_mul_cancel hpos.ne' hfin]

/-- When $S$ is measurable with $0 < \mu(S) < \infty$, the rescaled subspace probability measure
$\mu(S)^{-1} \bullet \iota_S^*(\mu|_S)$ is countably generated modulo null sets if and only if
$\mu|_S$ is countably generated modulo null sets. -/
theorem isCountablyGeneratedMeasure_rescaled_comap_subtype_iff {μ : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) :
    IsCountablyGeneratedMeasure
        ((μ S)⁻¹ • Measure.comap (Subtype.val : S → Ω) (μ.restrict S)) ↔
      IsCountablyGeneratedMeasure (μ.restrict S) :=
  (isCountablyGeneratedMeasure_smul_iff (ENNReal.inv_ne_zero.mpr hfin)).trans
    (isCountablyGeneratedMeasure_comap_subtype_iff hS)

/-- Characterization of `IsSaturatedMeasure` via subspace pullback measures on `{x : Ω // x ∈ S}`.
-/
theorem isSaturatedMeasure_iff_comap_subtype {μ : Measure Ω} :
    IsSaturatedMeasure μ ↔
      ∀ ⦃S : Set Ω⦄, MeasurableSet S → 0 < μ S →
        ¬ IsCountablyGeneratedMeasure (Measure.comap (Subtype.val : S → Ω) (μ.restrict S)) := by
  rw [isSaturatedMeasure_iff]
  exact forall₂_congr fun _ hS ↦ imp_congr_right fun _ ↦
    not_congr (isCountablyGeneratedMeasure_comap_subtype_iff hS).symm

/-- **Textbook subspace probability equivalence for finite saturated measures**: a finite measure
$\mu$ is saturated if and only if for every measurable $S$ with $0 < \mu(S)$, the rescaled subspace
probability measure $\mu(S)^{-1} \bullet \iota_S^*(\mu|_S)$ on $(S, m_0|_S)$ is not countably
generated modulo null sets. -/
theorem isSaturatedMeasure_iff_rescaled_comap_subtype {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsSaturatedMeasure μ ↔
      ∀ ⦃S : Set Ω⦄, MeasurableSet S → 0 < μ S →
        ¬ IsCountablyGeneratedMeasure
            ((μ S)⁻¹ • Measure.comap (Subtype.val : S → Ω) (μ.restrict S)) := by
  rw [isSaturatedMeasure_iff]
  exact forall₂_congr fun S hS ↦ imp_congr_right fun _ ↦
    not_congr (isCountablyGeneratedMeasure_rescaled_comap_subtype_iff hS (measure_ne_top μ S)).symm

/-- Every semifinite saturated measure is atomless (`MeasureTheory.IsAtomless`). -/
theorem IsSaturatedMeasure.isAtomless_of_isSemifinite {μ : Measure Ω}
    [IsSemifinite μ] [IsSaturatedMeasure μ] : IsAtomless μ := by
  refine isAtomless_iff_forall_not_isAtom.mpr fun S hS_atom ↦ ?_
  rcases hS_atom with ⟨hSm, hSpos, hSsub⟩
  obtain ⟨E, hEm, hES, hEpos, hEfin⟩ := IsSemifinite.exists_pos_lt_top hSm hSpos
  have hSfin : μ S ≠ ∞ := (((hSsub E hES hEm).resolve_left hEpos.ne') ▸ hEfin).ne
  refine IsSaturatedMeasure.not_isCountablyGeneratedMeasure_restrict hSm hSpos ⟨⟨∅, countable_empty,
    fun _ h ↦ h.elim, fun A hA ↦ ?_⟩⟩
  rcases hSsub (A ∩ S) inter_subset_right (hA.inter hSm) with h0 | hfull
  · refine ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.generateFrom ∅), ?_⟩
    have hbot : symmDiff A ∅ = A := by ext y; simp [mem_symmDiff]
    rw [hbot, Measure.restrict_apply hA]
    exact h0
  · refine ⟨univ, @MeasurableSet.univ Ω (MeasurableSpace.generateFrom ∅), ?_⟩
    have htop : symmDiff A univ = Aᶜ := by ext y; simp [mem_symmDiff]
    have hcompl : Aᶜ ∩ S = S \ (A ∩ S) := by ext ω; simp [and_comm]
    rw [htop, Measure.restrict_apply hA.compl, hcompl,
      measure_sdiff inter_subset_right (hA.inter hSm).nullMeasurableSet (hfull.symm ▸ hSfin),
      hfull, tsub_self]

/-- **Every finite saturated measure is atomless.** -/
instance instIsAtomlessOfIsSaturatedMeasure {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsSaturatedMeasure μ] : IsAtomless μ :=
  IsSaturatedMeasure.isAtomless_of_isSemifinite

/-- The zero measure is vacuously saturated. -/
instance instIsSaturatedMeasureZero : IsSaturatedMeasure (0 : Measure Ω) :=
  ⟨fun _ _ hpos ↦ (lt_irrefl 0 hpos).elim⟩

/-- Restricting a saturated measure to any measurable set $T$ preserves saturation. -/
theorem IsSaturatedMeasure.restrict {μ : Measure Ω} [IsSaturatedMeasure μ] {T : Set Ω}
    (hT : MeasurableSet T) : IsSaturatedMeasure (μ.restrict T) where
  not_isCountablyGeneratedMeasure_restrict S hS hpos := by
    rw [Measure.restrict_apply hS] at hpos
    rw [Measure.restrict_restrict hS]
    exact IsSaturatedMeasure.not_isCountablyGeneratedMeasure_restrict (hS.inter hT) hpos

/-- Scaling a saturated measure by any nonzero scalar $c \in (0, \infty]$ preserves saturation. -/
theorem IsSaturatedMeasure.smul {μ : Measure Ω} [IsSaturatedMeasure μ] {c : ℝ≥0∞}
    (hc : c ≠ 0) : IsSaturatedMeasure (c • μ) where
  not_isCountablyGeneratedMeasure_restrict S hS hpos := by
    rw [smul_apply, smul_eq_mul, ENNReal.mul_pos_iff] at hpos
    rw [Measure.restrict_smul, isCountablyGeneratedMeasure_smul_iff hc]
    exact IsSaturatedMeasure.not_isCountablyGeneratedMeasure_restrict hS hpos.2

/-- For any nonzero scalar $c \in (0, \infty]$, $c \bullet \mu$ is saturated if and only if $\mu$
is saturated. -/
theorem isSaturatedMeasure_smul_iff {μ : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsSaturatedMeasure (c • μ) ↔ IsSaturatedMeasure μ := by
  simp only [isSaturatedMeasure_iff, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff,
    pos_iff_ne_zero.mpr hc, true_and, Measure.restrict_smul,
    isCountablyGeneratedMeasure_smul_iff hc]

/-- Mutually absolutely continuous measures transfer saturation. -/
theorem IsSaturatedMeasure.of_absolutelyContinuous {μ ν : Measure Ω} [IsSaturatedMeasure μ]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) : IsSaturatedMeasure ν where
  not_isCountablyGeneratedMeasure_restrict S hS hpos hcg := by
    have hμS : 0 < μ S := pos_iff_ne_zero.mpr fun h0 ↦ hpos.ne' (hνμ h0)
    have h_ac : μ.restrict S ≪ ν.restrict S :=
      Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
        rw [Measure.restrict_apply hA] at hνA ⊢
        exact hμν hνA
    have : IsCountablyGeneratedMeasure (μ.restrict S) :=
      @IsCountablyGeneratedMeasure.of_absolutelyContinuous _ _ _ _ hcg h_ac
    exact IsSaturatedMeasure.not_isCountablyGeneratedMeasure_restrict hS hμS this

/-- Mutually absolutely continuous measures are simultaneously saturated. -/
theorem isSaturatedMeasure_iff_of_absolutelyContinuous {μ ν : Measure Ω}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    IsSaturatedMeasure μ ↔ IsSaturatedMeasure ν :=
  ⟨fun _ ↦ IsSaturatedMeasure.of_absolutelyContinuous hμν hνμ,
   fun _ ↦ IsSaturatedMeasure.of_absolutelyContinuous hνμ hμν⟩

/-- **Countably generated obstruction**: no nonzero measure (in particular, no probability measure)
on a countably generated measurable space is saturated. -/
theorem not_isSaturatedMeasure_of_countablyGenerated {μ : Measure Ω} [NeZero μ]
    [MeasurableSpace.CountablyGenerated Ω] : ¬ IsSaturatedMeasure μ := by
  intro hsat
  have hpos : 0 < μ univ := pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  have hcg : IsCountablyGeneratedMeasure (μ.restrict univ) := by
    rw [Measure.restrict_univ]
    infer_instance
  exact hsat.not_isCountablyGeneratedMeasure_restrict MeasurableSet.univ hpos hcg

end SaturatedMeasure

/-- Lebesgue measure on the standard Borel unit interval $[0, 1]$ is atomless yet not saturated. -/
theorem not_isSaturatedMeasure_volume_unitInterval :
    ¬ IsSaturatedMeasure (volume : Measure unitInterval) :=
  not_isSaturatedMeasure_of_countablyGenerated

/-- The fair-coin product measure on Cantor space `ℕ → Bool` is atomless yet not saturated. -/
theorem not_isSaturatedMeasure_fairCoinMeasure : ¬ IsSaturatedMeasure fairCoinMeasure :=
  not_isSaturatedMeasure_of_countablyGenerated

/-! ### 3. Hypercube fair-coin construction of concrete saturated probability spaces -/

section FairCoinHyperMeasure

/-- The hypercube fair-coin product probability measure $\bigotimes_{i \in \kappa}
(\frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}})$ on `κ → Bool` for an
arbitrary coordinate index type `κ`. -/
noncomputable def fairCoinHyperMeasure (κ : Type*) : Measure (κ → Bool) :=
  Measure.infinitePi fun _ : κ ↦ fairCoinBit

/-- Defining formula for `MeasureTheory.fairCoinHyperMeasure`. -/
theorem fairCoinHyperMeasure_def (κ : Type*) :
    fairCoinHyperMeasure κ = Measure.infinitePi fun _ : κ ↦ fairCoinBit :=
  (rfl)

/-- `fairCoinHyperMeasure κ` is a probability measure for every index type `κ`. -/
instance instIsProbabilityMeasureFairCoinHyperMeasure (κ : Type*) :
    IsProbabilityMeasure (fairCoinHyperMeasure κ) := by
  rw [fairCoinHyperMeasure_def]
  infer_instance

/-- Evaluation of `fairCoinHyperMeasure κ` on finite cylinder rectangles. -/
@[simp, grind =]
theorem fairCoinHyperMeasure_pi {κ : Type*} (s : Finset κ) (t : κ → Set Bool) :
    fairCoinHyperMeasure κ ((s : Set κ).pi t) = ∏ i ∈ s, fairCoinBit (t i) := by
  rw [fairCoinHyperMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]

private noncomputable def flipCoord {κ : Type*} (k₀ : κ) (ω : κ → Bool) : κ → Bool :=
  @Function.update κ (fun _ ↦ Bool) (Classical.decEq κ) ω k₀ (!ω k₀)

private lemma flipCoord_apply_self {κ : Type*} (k₀ : κ) (ω : κ → Bool) :
    flipCoord k₀ ω k₀ = !ω k₀ := by
  classical
  exact Function.update_self k₀ (!ω k₀) ω

private lemma flipCoord_apply_of_ne {κ : Type*} {k₀ i : κ} (h : i ≠ k₀) (ω : κ → Bool) :
    flipCoord k₀ ω i = ω i := by
  classical
  exact Function.update_of_ne h (!ω k₀) ω

private lemma measurable_flipCoord {κ : Type*} (k₀ : κ) : Measurable (flipCoord k₀) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = k₀
  · subst hi
    have hcomp : (fun ω : κ → Bool ↦ flipCoord i ω i) =
        (fun b : Bool ↦ !b) ∘ (fun ω : κ → Bool ↦ ω i) := by
      ext ω
      exact flipCoord_apply_self i ω
    rw [hcomp]
    exact (measurable_of_countable _).comp (measurable_pi_apply i)
  · have heq : (fun ω : κ → Bool ↦ flipCoord k₀ ω i) = fun ω ↦ ω i := by
      ext ω
      exact flipCoord_apply_of_ne hi ω
    rw [heq]
    exact measurable_pi_apply i

private lemma eq_empty_or_singleton_or_univ_bool (u : Set Bool) :
    u = ∅ ∨ u = {false} ∨ u = {true} ∨ u = univ := by
  by_cases hf : false ∈ u <;> by_cases ht : true ∈ u
  · right; right; right; ext b; cases b <;> simp [hf, ht]
  · right; left; ext b; cases b <;> simp [hf, ht]
  · right; right; left; ext b; cases b <;> simp [hf, ht]
  · left; ext b; cases b <;> simp [hf, ht]

private lemma fairCoinBit_preimage_not (u : Set Bool) :
    fairCoinBit ((fun b : Bool ↦ !b) ⁻¹' u) = fairCoinBit u := by
  rcases eq_empty_or_singleton_or_univ_bool u with rfl | rfl | rfl | rfl
  · simp
  · have h : (fun b : Bool ↦ !b) ⁻¹' ({false} : Set Bool) = {true} := by
      ext b; cases b <;> simp
    rw [h, fairCoinBit_singleton, fairCoinBit_singleton]
  · have h : (fun b : Bool ↦ !b) ⁻¹' ({true} : Set Bool) = {false} := by
      ext b; cases b <;> simp
    rw [h, fairCoinBit_singleton, fairCoinBit_singleton]
  · rw [preimage_univ]

private lemma map_flipCoord_fairCoinHyperMeasure {κ : Type*} (k₀ : κ) :
    (fairCoinHyperMeasure κ).map (flipCoord k₀) = fairCoinHyperMeasure κ := by
  have heq := Measure.eq_infinitePi (fun _ : κ ↦ fairCoinBit)
    (ν := (fairCoinHyperMeasure κ).map (flipCoord k₀)) fun s t ht ↦ by
      classical
      rw [Measure.map_apply (measurable_flipCoord k₀)
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
      let t' : κ → Set Bool := fun i ↦ if i = k₀ then (fun b : Bool ↦ !b) ⁻¹' (t k₀) else t i
      have hpre : flipCoord k₀ ⁻¹' ((s : Set κ).pi t) = (s : Set κ).pi t' := by
        ext ω
        simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, t']
        refine forall₂_congr fun i _ ↦ ?_
        by_cases hi : i = k₀
        · subst hi
          simp [flipCoord_apply_self]
        · simp [hi, flipCoord_apply_of_ne hi]
      rw [hpre, fairCoinHyperMeasure_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = k₀
      · subst hi
        simpa [t'] using fairCoinBit_preimage_not (t i)
      · simp [t', hi]
  exact heq.trans (fairCoinHyperMeasure_def κ).symm

private lemma exists_countable_flipCoord_invariant {κ : Type*} {E : Set (κ → Bool)}
    (hE : MeasurableSet E) :
    ∃ J : Set κ, J.Countable ∧ ∀ k₀ ∉ J, flipCoord k₀ ⁻¹' E = E := by
  let m_cnt : MeasurableSpace (κ → Bool) :=
    { MeasurableSet' := fun D ↦ ∃ J : Set κ, J.Countable ∧ ∀ k₀ ∉ J, flipCoord k₀ ⁻¹' D = D
      measurableSet_empty := ⟨∅, countable_empty, fun _ _ ↦ rfl⟩
      measurableSet_compl := fun D ⟨J, hJ, hD⟩ ↦
        ⟨J, hJ, fun k₀ hk₀ ↦ by rw [preimage_compl, hD k₀ hk₀]⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose J hJ hD using hf
        refine ⟨⋃ n, J n, countable_iUnion hJ, fun k₀ hk₀ ↦ ?_⟩
        rw [preimage_iUnion]
        exact iUnion_congr fun n ↦ hD n k₀ fun h ↦ hk₀ (mem_iUnion_of_mem n h) }
  have hle : MeasurableSpace.pi ≤ m_cnt := by
    refine iSup_le fun i ↦ ?_
    rintro D ⟨u, _, rfl⟩
    refine ⟨{i}, countable_singleton i, fun k₀ hk₀ ↦ ?_⟩
    ext ω
    have hne : i ≠ k₀ := Ne.symm (mem_singleton_iff.not.mp hk₀)
    simp [flipCoord_apply_of_ne hne]
  exact hle E hE

private lemma flipCoord_preimage_eq_of_generateFrom {κ : Type*} {C : Set (Set (κ → Bool))}
    {k₀ : κ} (hC : ∀ c ∈ C, flipCoord k₀ ⁻¹' c = c) {B : Set (κ → Bool)}
    (hB : MeasurableSet[MeasurableSpace.generateFrom C] B) :
    flipCoord k₀ ⁻¹' B = B := by
  let m_inv : MeasurableSpace (κ → Bool) :=
    { MeasurableSet' := fun D ↦ flipCoord k₀ ⁻¹' D = D
      measurableSet_empty := rfl
      measurableSet_compl := fun D hD ↦ by rw [preimage_compl, hD]
      measurableSet_iUnion := fun f hf ↦ by
        rw [preimage_iUnion]
        exact iUnion_congr hf }
  exact MeasurableSpace.generateFrom_le (m := m_inv) hC B hB

/-- **Saturation of uncountable hypercube fair-coin product measures**: when the index type `κ` is
not countable, `fairCoinHyperMeasure κ` on `κ → Bool` is a saturated probability measure. -/
theorem isSaturatedMeasure_fairCoinHyperMeasure {κ : Type*} (hκ : ¬ Countable κ) :
    IsSaturatedMeasure (fairCoinHyperMeasure κ) where
  not_isCountablyGeneratedMeasure_restrict S hSm hSpos hcg := by
    let P := fairCoinHyperMeasure κ
    obtain ⟨C, hC_cnt, hC_meas, hC_gen⟩ := hcg.exists_countable_symmDiff_null
    obtain ⟨J_S, hJS_cnt, hJS_inv⟩ := exists_countable_flipCoord_invariant hSm
    have : Countable C := hC_cnt.to_subtype
    choose J_c hJc_cnt hJc_inv using
      fun c : C ↦ exists_countable_flipCoord_invariant (hC_meas c.1 c.2)
    let J : Set κ := J_S ∪ ⋃ c : C, J_c c
    have hJ_cnt : J.Countable := hJS_cnt.union (countable_iUnion hJc_cnt)
    have hJ_ne : J ≠ univ := fun hu ↦ hκ (countable_univ_iff.mp (hu ▸ hJ_cnt))
    obtain ⟨k₀, hk₀⟩ := nonempty_compl.mpr hJ_ne
    have hk₀_S : k₀ ∉ J_S := fun h ↦ hk₀ (Or.inl h)
    have hk₀_C : ∀ c ∈ C, flipCoord k₀ ⁻¹' c = c := fun c hc ↦
      hJc_inv ⟨c, hc⟩ k₀ fun h ↦ hk₀ (Or.inr (mem_iUnion.mpr ⟨⟨c, hc⟩, h⟩))
    let A : Set (κ → Bool) := (fun ω : κ → Bool ↦ ω k₀) ⁻¹' {true}
    have hAm : MeasurableSet A := measurable_pi_apply k₀ (measurableSet_singleton true)
    obtain ⟨B, hB, hnull⟩ := hC_gen hAm
    have hBm : MeasurableSet B := MeasurableSpace.generateFrom_le hC_meas B hB
    have hAB_null : P (symmDiff A B ∩ S) = 0 := by
      rwa [Measure.restrict_apply (hAm.symmDiff hBm)] at hnull
    have hB_inv : flipCoord k₀ ⁻¹' B = B := flipCoord_preimage_eq_of_generateFrom hk₀_C hB
    have hS_inv : flipCoord k₀ ⁻¹' S = S := hJS_inv k₀ hk₀_S
    have hflip_set : flipCoord k₀ ⁻¹' (symmDiff A B ∩ S) = S \ (symmDiff A B ∩ S) := by
      ext ω
      have hωB : flipCoord k₀ ω ∈ B ↔ ω ∈ B := by
        simpa only [mem_preimage] using Eq.to_iff (congrArg (ω ∈ ·) hB_inv)
      have hωS : flipCoord k₀ ω ∈ S ↔ ω ∈ S := by
        simpa only [mem_preimage] using Eq.to_iff (congrArg (ω ∈ ·) hS_inv)
      have hωA : flipCoord k₀ ω ∈ A ↔ ω ∉ A := by
        simp only [A, mem_preimage, mem_singleton_iff, flipCoord_apply_self]
        cases ω k₀ <;> simp
      simp only [mem_preimage, mem_inter_iff, Set.mem_sdiff, mem_symmDiff, hωA, hωB, hωS]
      tauto
    have hcomp_null : P (S \ (symmDiff A B ∩ S)) = 0 := by
      rw [← hflip_set, ← Measure.map_apply (measurable_flipCoord k₀) ((hAm.symmDiff hBm).inter hSm),
        map_flipCoord_fairCoinHyperMeasure k₀]
      exact hAB_null
    have hS_null : P S = 0 := by
      rw [← union_sdiff_cancel (inter_subset_right : symmDiff A B ∩ S ⊆ S)]
      exact measure_union_null hAB_null hcomp_null
    exact hSpos.ne' hS_null

/-- On any `[Uncountable κ]` index type (in particular `κ = ℝ`), `fairCoinHyperMeasure κ` is
saturated. -/
instance instIsSaturatedMeasureFairCoinHyperMeasure {κ : Type*} [Uncountable κ] :
    IsSaturatedMeasure (fairCoinHyperMeasure κ) :=
  isSaturatedMeasure_fairCoinHyperMeasure not_countable

/-- **Exact index characterization**: `fairCoinHyperMeasure κ` is saturated if and only if `κ` is
not countable. -/
theorem isSaturatedMeasure_fairCoinHyperMeasure_iff {κ : Type*} :
    IsSaturatedMeasure (fairCoinHyperMeasure κ) ↔ ¬ Countable κ := by
  refine ⟨fun hsat hcnt ↦ ?_, isSaturatedMeasure_fairCoinHyperMeasure⟩
  have hcg : MeasurableSpace.CountablyGenerated (κ → Bool) := inferInstance
  exact not_isSaturatedMeasure_of_countablyGenerated hsat

/-- **Concrete existence of a saturated probability space** under standard Lean axioms, witnessed
by `(ℝ → Bool, fairCoinHyperMeasure ℝ)`. -/
theorem exists_saturated_probability_space :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ IsSaturatedMeasure P :=
  ⟨ℝ → Bool, inferInstance, fairCoinHyperMeasure ℝ, inferInstance, inferInstance⟩

end FairCoinHyperMeasure

/-! ### 4. Conditional dyadic splitting and Keisler–Sun purification -/

section ConditionalSplitting

private lemma exists_measurableSet_half_bound_single {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ∃ G : Set α, MeasurableSet G ∧
      ∀ ⦃E : Set α⦄, MeasurableSet E →
        μ₁ (E ∩ G) + μ₂ (E ∩ Gᶜ) ≤ (2 : ℝ≥0∞)⁻¹ * (μ₁ + μ₂) E := by
  let ν : Measure α := μ₁ + μ₂
  let g₁ : α → ℝ≥0∞ := μ₁.rnDeriv ν
  let g₂ : α → ℝ≥0∞ := μ₂.rnDeriv ν
  let G : Set α := {x | g₁ x ≤ (2 : ℝ≥0∞)⁻¹}
  have hGm : MeasurableSet G := (Measure.measurable_rnDeriv μ₁ ν) measurableSet_Iic
  have hμ₁ν : μ₁ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    change μ₁ s + μ₂ s = 0 at hs
    exact (add_eq_zero.mp hs).1
  have hμ₂ν : μ₂ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    change μ₁ s + μ₂ s = 0 at hs
    exact (add_eq_zero.mp hs).2
  have hsum_ae : ∀ᵐ x ∂ν, g₁ x + g₂ x = 1 :=
    (Measure.rnDeriv_add' μ₁ μ₂ ν).symm.trans (Measure.rnDeriv_self ν)
  have hg₂_le : ∀ᵐ x ∂ν, x ∈ Gᶜ → g₂ x ≤ (2 : ℝ≥0∞)⁻¹ := by
    filter_upwards [hsum_ae] with x hsum hxG
    have hg₁_gt : (2 : ℝ≥0∞)⁻¹ < g₁ x := not_le.mp hxG
    by_contra hnot
    have hg₂_gt : (2 : ℝ≥0∞)⁻¹ < g₂ x := not_le.mp hnot
    have hlt : (1 : ℝ≥0∞) < g₁ x + g₂ x := by
      rw [← ENNReal.inv_two_add_inv_two]
      exact ENNReal.add_lt_add hg₁_gt hg₂_gt
    exact hlt.ne hsum.symm
  refine ⟨G, hGm, fun E hE ↦ ?_⟩
  have h₁ : μ₁ (E ∩ G) ≤ (2 : ℝ≥0∞)⁻¹ * ν (E ∩ G) := by
    rw [← Measure.setLIntegral_rnDeriv hμ₁ν (E ∩ G), ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx ↦ hx.2
  have h₂ : μ₂ (E ∩ Gᶜ) ≤ (2 : ℝ≥0∞)⁻¹ * ν (E ∩ Gᶜ) := by
    rw [← Measure.setLIntegral_rnDeriv hμ₂ν (E ∩ Gᶜ), ← setLIntegral_const]
    exact setLIntegral_mono_ae aemeasurable_const (hg₂_le.mono fun x hx hxE ↦ hx hxE.2)
  have hsplit : ν (E ∩ G) + ν (E ∩ Gᶜ) = ν E := by
    rw [← measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hE.inter hGm.compl), inter_union_compl]
  calc μ₁ (E ∩ G) + μ₂ (E ∩ Gᶜ)
      ≤ (2 : ℝ≥0∞)⁻¹ * ν (E ∩ G) + (2 : ℝ≥0∞)⁻¹ * ν (E ∩ Gᶜ) := add_le_add h₁ h₂
    _ = (2 : ℝ≥0∞)⁻¹ * ν E := by rw [← mul_add, hsplit]

private lemma exists_measurableSet_deficit_level_single {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hle : ∀ ⦃E : Set α⦄, MeasurableSet E → μ E ≤ (2 : ℝ≥0∞)⁻¹ * ν E)
    {E₀ : Set α} (hE₀ : MeasurableSet E₀) (hlt : μ E₀ < (2 : ℝ≥0∞)⁻¹ * ν E₀) :
    ∃ (m : ℕ) (F : Set α), MeasurableSet F ∧ 0 < ν F ∧
      ∀ ⦃E : Set α⦄, MeasurableSet E →
        μ (E ∩ F) + ((2 : ℝ≥0∞)⁻¹) ^ m * ν (E ∩ F) ≤ (2 : ℝ≥0∞)⁻¹ * ν (E ∩ F) := by
  have _ := hE₀
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun E hE hν0 ↦
    nonpos_iff_eq_zero.mp ((hle hE).trans (by simp [hν0]))
  let g : α → ℝ≥0∞ := μ.rnDeriv ν
  have hgm : Measurable g := Measure.measurable_rnDeriv μ ν
  have hg_le : g ≤ᵐ[ν] fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hgm fun s hs _ ↦ ?_
    rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hμν]
    exact hle hs
  let Fseq : ℕ → Set α := fun m ↦ {x | g x + ((2 : ℝ≥0∞)⁻¹) ^ m ≤ (2 : ℝ≥0∞)⁻¹}
  have hFm : ∀ m, MeasurableSet (Fseq m) := fun m ↦
    (hgm.add measurable_const) measurableSet_Iic
  have hex_pos : ∃ m, 0 < ν (Fseq m) := by
    by_contra hno
    push Not at hno
    have hF0 : ∀ m, ν (Fseq m) = 0 := fun m ↦ nonpos_iff_eq_zero.mp (hno m)
    have hlt_eq : {x | g x < (2 : ℝ≥0∞)⁻¹} = ⋃ m, Fseq m := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iUnion, Fseq]
      constructor
      · intro hx
        have hpos_diff : 0 < (2 : ℝ≥0∞)⁻¹ - g x := tsub_pos_of_lt hx
        have htend : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ m) atTop (𝓝 0) :=
          ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
        obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hpos_diff)).exists
        refine ⟨m, ?_⟩
        calc g x + ((2 : ℝ≥0∞)⁻¹) ^ m
            ≤ g x + ((2 : ℝ≥0∞)⁻¹ - g x) := add_le_add_right hm.le (g x)
          _ = (2 : ℝ≥0∞)⁻¹ := add_tsub_cancel_of_le hx.le
      · rintro ⟨m, hm⟩
        have hpow_pos : 0 < ((2 : ℝ≥0∞)⁻¹) ^ m := ENNReal.pow_pos (by norm_num) m
        have hgx_ne_top : g x ≠ ∞ := by
          intro htop
          simp [htop] at hm
        exact (ENNReal.lt_add_right hgx_ne_top hpow_pos.ne').trans_le hm
    have hlt_null : ν {x | g x < (2 : ℝ≥0∞)⁻¹} = 0 := by
      rw [hlt_eq]
      exact measure_iUnion_null hF0
    have hg_eq : g =ᵐ[ν] fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
      filter_upwards [hg_le, compl_mem_ae_iff.mpr hlt_null] with x hx_le hx_ge
      exact le_antisymm hx_le (not_lt.mp hx_ge)
    have hμE₀ : μ E₀ = (2 : ℝ≥0∞)⁻¹ * ν E₀ := by
      rw [← Measure.setLIntegral_rnDeriv hμν E₀,
        lintegral_congr_ae (ae_restrict_of_ae hg_eq), setLIntegral_const]
    exact hlt.ne hμE₀
  obtain ⟨m, hm_pos⟩ := hex_pos
  refine ⟨m, Fseq m, hFm m, hm_pos, fun E _ ↦ ?_⟩
  rw [← Measure.setLIntegral_rnDeriv hμν (E ∩ Fseq m),
    ← setLIntegral_const (E ∩ Fseq m) (((2 : ℝ≥0∞)⁻¹) ^ m),
    ← lintegral_add_right _ measurable_const,
    ← setLIntegral_const (E ∩ Fseq m) (2 : ℝ≥0∞)⁻¹]
  exact setLIntegral_mono measurable_const fun x hx ↦ hx.2

variable {Ω : Type*}

private lemma exists_subset_forall_symmDiff_ne_zero [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsSaturatedMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀) (hcg : @MeasurableSpace.CountablyGenerated Ω m₁)
    {S : Set Ω} (hS : MeasurableSet[m₀] S) (hSpos : 0 < P S) :
    ∃ A : Set Ω, MeasurableSet[m₀] A ∧ A ⊆ S ∧
      ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (symmDiff A (S ∩ E)) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨C, hC_cnt, hm₁_eq⟩ := hcg.isCountablyGenerated
  have hC_meas : ∀ c ∈ C, MeasurableSet[m₀] c := fun c hc ↦
    hm₁ c (hm₁_eq ▸ @MeasurableSpace.measurableSet_generateFrom Ω C c hc)
  have hcg_S : @IsCountablyGeneratedMeasure Ω m₀ (P.restrict S) := by
    refine @IsCountablyGeneratedMeasure.mk Ω m₀ (P.restrict S)
      ⟨C, hC_cnt, hC_meas, fun D hD ↦ ?_⟩
    obtain ⟨E, hE, hnull⟩ := hno (D ∩ S) (hD.inter hS) inter_subset_right
    have hEm₀ : MeasurableSet[m₀] E := hm₁ E hE
    have hset : symmDiff D E ∩ S = symmDiff (D ∩ S) (S ∩ E) := by
      ext ω
      simp only [mem_inter_iff, mem_symmDiff]
      tauto
    refine ⟨E, hm₁_eq ▸ hE, ?_⟩
    rw [Measure.restrict_apply (hD.symmDiff hEm₀), hset]
    exact hnull
  exact @IsSaturatedMeasure.not_isCountablyGeneratedMeasure_restrict Ω m₀ P _ S hS hSpos hcg_S

private lemma exists_subset_cond_half_le [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [IsSaturatedMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀) (hcg : @MeasurableSpace.CountablyGenerated Ω m₁)
    {S : Set Ω} (hS : MeasurableSet[m₀] S) (hSpos : 0 < P S) :
    ∃ A : Set Ω, MeasurableSet[m₀] A ∧ A ⊆ S ∧ 0 < P A ∧
      ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ A) ≤ (2 : ℝ≥0∞)⁻¹ * P (E ∩ S) := by
  obtain ⟨A₀, hA₀m, hA₀S, hA₀_ne⟩ :=
    @exists_subset_forall_symmDiff_ne_zero Ω m₀ P _ m₁ hm₁ hcg S hS hSpos
  let μ₁ : @Measure Ω m₁ := (P.restrict A₀).trim hm₁
  let μ₂ : @Measure Ω m₁ := (P.restrict (S \ A₀)).trim hm₁
  have hfin₁ : @IsFiniteMeasure Ω m₁ μ₁ := isFiniteMeasure_trim hm₁
  have hfin₂ : @IsFiniteMeasure Ω m₁ μ₂ := isFiniteMeasure_trim hm₁
  obtain ⟨G, hGm₁, hG_bound⟩ := @exists_measurableSet_half_bound_single Ω m₁ μ₁ μ₂ hfin₁ hfin₂
  let A : Set Ω := symmDiff A₀ (S ∩ Gᶜ)
  have hGm₀ : MeasurableSet[m₀] G := hm₁ G hGm₁
  have hAm : MeasurableSet[m₀] A := hA₀m.symmDiff (hS.inter hGm₀.compl)
  have hAS : A ⊆ S := symmDiff_subset_union.trans (union_subset hA₀S inter_subset_left)
  have hApos : 0 < P A := pos_iff_ne_zero.mpr (hA₀_ne (@MeasurableSet.compl Ω _ m₁ hGm₁))
  refine ⟨A, hAm, hAS, hApos, fun E hEm₁ ↦ ?_⟩
  have hEm₀ : MeasurableSet[m₀] E := hm₁ E hEm₁
  have hdecomp_A : E ∩ A = (E ∩ G ∩ A₀) ∪ (E ∩ Gᶜ ∩ (S \ A₀)) := by
    ext ω
    have hωS : ω ∈ A₀ → ω ∈ S := fun h ↦ hA₀S h
    simp only [A, mem_inter_iff, mem_union, mem_symmDiff, mem_compl_iff, Set.mem_sdiff]
    tauto
  have hdisj_A : Disjoint (E ∩ G ∩ A₀) (E ∩ Gᶜ ∩ (S \ A₀)) :=
    (disjoint_compl_right.mono inter_subset_right inter_subset_right).mono
      inter_subset_left inter_subset_left
  have hGcm₁ : MeasurableSet[m₁] Gᶜ := @MeasurableSet.compl Ω _ m₁ hGm₁
  have hLHS : P (E ∩ A) = μ₁ (E ∩ G) + μ₂ (E ∩ Gᶜ) := by
    rw [hdecomp_A, measure_union hdisj_A ((hEm₀.inter hGm₀.compl).inter (hS.diff hA₀m)),
      ← Measure.restrict_apply (hEm₀.inter hGm₀),
      ← Measure.restrict_apply (hEm₀.inter hGm₀.compl),
      ← trim_measurableSet_eq hm₁ (@MeasurableSet.inter Ω m₁ E G hEm₁ hGm₁),
      ← trim_measurableSet_eq hm₁ (@MeasurableSet.inter Ω m₁ E Gᶜ hEm₁ hGcm₁)]
  have hRHS : (@HAdd.hAdd (@Measure Ω m₁) (@Measure Ω m₁) (@Measure Ω m₁) instHAdd μ₁ μ₂) E =
      P (E ∩ S) := by
    change μ₁ E + μ₂ E = P (E ∩ S)
    rw [trim_measurableSet_eq hm₁ hEm₁, trim_measurableSet_eq hm₁ hEm₁,
      Measure.restrict_apply hEm₀, Measure.restrict_apply hEm₀,
      ← measure_union (disjoint_sdiff_right.mono inter_subset_right inter_subset_right)
        (hEm₀.inter (hS.diff hA₀m)),
      ← inter_union_distrib_left, union_sdiff_cancel hA₀S]
  rw [hLHS, ← hRHS]
  exact hG_bound hEm₁

private lemma exists_subset_dyadic_cond_bound [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    [IsSaturatedMeasure P] {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀)
    (hcg : @MeasurableSpace.CountablyGenerated Ω m₁) (m : ℕ)
    {S : Set Ω} (hS : MeasurableSet[m₀] S) (hSpos : 0 < P S) :
    ∃ A : Set Ω, MeasurableSet[m₀] A ∧ A ⊆ S ∧ 0 < P A ∧
      ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E →
        P (E ∩ A) ≤ ((2 : ℝ≥0∞)⁻¹) ^ m * P (E ∩ S) := by
  induction m with
  | zero =>
    exact ⟨S, hS, Subset.rfl, hSpos, fun E _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨A₀, hA₀m, hA₀S, hA₀pos, hA₀_bound⟩ := ih
    obtain ⟨A, hAm, hAA₀, hApos, hA_bound⟩ :=
      @exists_subset_cond_half_le Ω m₀ P _ _ m₁ hm₁ hcg A₀ hA₀m hA₀pos
    refine ⟨A, hAm, hAA₀.trans hA₀S, hApos, fun E hE ↦ ?_⟩
    calc P (E ∩ A)
        ≤ (2 : ℝ≥0∞)⁻¹ * P (E ∩ A₀) := hA_bound hE
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ m * P (E ∩ S)) :=
          mul_le_mul_right (hA₀_bound hE) _
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * P (E ∩ S) := by rw [← mul_assoc, ← pow_succ']

private def condHalfAdm [m₀ : MeasurableSpace Ω] (P : Measure Ω) (m₁ : MeasurableSpace Ω)
    (C D : Set Ω) : Prop :=
  MeasurableSet[m₀] D ∧ Disjoint C D ∧
    ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ (C ∪ D)) ≤ (2 : ℝ≥0∞)⁻¹ * P E

private lemma exists_condHalf_step [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (m₁ : MeasurableSpace Ω) {C : Set Ω}
    (hC : ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ C) ≤ (2 : ℝ≥0∞)⁻¹ * P E) :
    ∃ D : Set Ω, @condHalfAdm Ω m₀ P m₁ C D ∧
      (⨆ (A : Set Ω) (_ : @condHalfAdm Ω m₀ P m₁ C A), P A) ≤ 2 * P D := by
  let s := ⨆ (A : Set Ω) (_ : @condHalfAdm Ω m₀ P m₁ C A), P A
  have hs_lt : s < ∞ :=
    lt_of_le_of_lt (iSup_le fun A ↦ iSup_le fun _ ↦ measure_mono (subset_univ A))
      (measure_lt_top P univ)
  have hempty : @condHalfAdm Ω m₀ P m₁ C ∅ :=
    ⟨@MeasurableSet.empty Ω m₀, disjoint_empty C, fun E hE ↦ by simpa using hC hE⟩
  rcases eq_zero_or_pos s with hs0 | hspos
  · exact ⟨∅, hempty, by simp [s, hs0]⟩
  · obtain ⟨D, hD, hgt⟩ := by
      simpa only [s, lt_iSup_iff, exists_prop] using ENNReal.half_lt_self hspos.ne' hs_lt.ne
    refine ⟨D, hD, ?_⟩
    change s ≤ 2 * P D
    rw [show s = 2 * (s / 2) by
      rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]]
    exact mul_le_mul_right hgt.le 2

private noncomputable def condHalfChain [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (m₁ : MeasurableSpace Ω) :
    ℕ → {C : Set Ω // MeasurableSet[m₀] C ∧
      ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ C) ≤ (2 : ℝ≥0∞)⁻¹ * P E} :=
  Nat.rec ⟨∅, @MeasurableSet.empty Ω m₀, fun _ _ ↦ by simp⟩ fun _ C ↦
    let hex := @exists_condHalf_step Ω m₀ P _ m₁ C.1 C.2.2
    let h := Classical.choose_spec hex
    ⟨C.1 ∪ Classical.choose hex, @MeasurableSet.union Ω m₀ _ _ C.2.1 h.1.1, h.1.2.2⟩

/-- **Conditional dyadic splitting over a countably generated sub-$\sigma$-algebra**: if $P$ is a
finite saturated measure on $(\Omega, m_0)$ and $m_1 \le m_0$ is a countably generated
sub-$\sigma$-algebra, there exists an $m_0$-measurable set $B$ such that
$P(E \cap B) = \frac{1}{2} P(E)$ for every $m_1$-measurable set $E$. -/
theorem IsSaturatedMeasure.exists_measurableSet_inter_eq_half [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [IsSaturatedMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀) (hcg : @MeasurableSpace.CountablyGenerated Ω m₁) :
    ∃ B : Set Ω, MeasurableSet[m₀] B ∧
      ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ B) = (2 : ℝ≥0∞)⁻¹ * P E := by
  let chain := @condHalfChain Ω m₀ P _ m₁
  let C : ℕ → Set Ω := fun n ↦ (chain n).1
  let D : ℕ → Set Ω := fun n ↦
    Classical.choose (@exists_condHalf_step Ω m₀ P _ m₁ (chain n).1 (chain n).2.2)
  have hD_spec : ∀ n, @condHalfAdm Ω m₀ P m₁ (C n) (D n) ∧
      (⨆ (A : Set Ω) (_ : @condHalfAdm Ω m₀ P m₁ (C n) A), P A) ≤ 2 * P (D n) :=
    fun n ↦ Classical.choose_spec (@exists_condHalf_step Ω m₀ P _ m₁ (chain n).1 (chain n).2.2)
  have hC_succ : ∀ n, C (n + 1) = C n ∪ D n := fun _ ↦ rfl
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun n ↦ by
    rw [hC_succ n]
    exact subset_union_left
  let B : Set Ω := ⋃ n, C n
  have hBm : MeasurableSet[m₀] B := @MeasurableSet.iUnion Ω ℕ m₀ _ C fun n ↦ (chain n).2.1
  have hB_le : ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → P (E ∩ B) ≤ (2 : ℝ≥0∞)⁻¹ * P E := by
    intro E hE
    have hEC_mono : Monotone (fun n ↦ E ∩ C n) := fun i j hij ↦
      inter_subset_inter_right E (hC_mono hij)
    have hU : E ∩ B = ⋃ n, E ∩ C n := inter_iUnion E C
    rw [hU]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop hEC_mono) fun n ↦ (chain n).2.2 hE
  refine ⟨B, hBm, fun E₀ hE₀ ↦ le_antisymm (hB_le hE₀) ?_⟩
  by_contra hnot
  have hlt : P (E₀ ∩ B) < (2 : ℝ≥0∞)⁻¹ * P E₀ := lt_of_not_ge hnot
  let μ : @Measure Ω m₁ := (P.restrict B).trim hm₁
  let ν : @Measure Ω m₁ := P.trim hm₁
  have hfin_μ : @IsFiniteMeasure Ω m₁ μ := isFiniteMeasure_trim hm₁
  have hfin_ν : @IsFiniteMeasure Ω m₁ ν := isFiniteMeasure_trim hm₁
  have hμ_le : ∀ ⦃E : Set Ω⦄, MeasurableSet[m₁] E → μ E ≤ (2 : ℝ≥0∞)⁻¹ * ν E := fun E hE ↦ by
    rw [trim_measurableSet_eq hm₁ hE, trim_measurableSet_eq hm₁ hE,
      Measure.restrict_apply (hm₁ E hE)]
    exact hB_le hE
  have hμ_lt : μ E₀ < (2 : ℝ≥0∞)⁻¹ * ν E₀ := by
    rwa [trim_measurableSet_eq hm₁ hE₀, trim_measurableSet_eq hm₁ hE₀,
      Measure.restrict_apply (hm₁ E₀ hE₀)]
  obtain ⟨m, F, hFm₁, hFpos_ν, hF_def⟩ :=
    @exists_measurableSet_deficit_level_single Ω m₁ μ ν hfin_μ hfin_ν hμ_le E₀ hE₀ hμ_lt
  have hFm₀ : MeasurableSet[m₀] F := hm₁ F hFm₁
  have hFpos : 0 < P F := by rwa [trim_measurableSet_eq hm₁ hFm₁] at hFpos_ν
  have hFB_lt : P (F ∩ B) < P F := by
    refine (hB_le hFm₁).trans_lt ?_
    have hhalf_eq : (2 : ℝ≥0∞)⁻¹ * P F = P F / 2 := by rw [div_eq_mul_inv, mul_comm]
    rw [hhalf_eq]
    exact ENNReal.half_lt_self hFpos.ne' (measure_ne_top P F)
  have hFdiff_pos : 0 < P (F \ B) := by
    have hsdiff : F \ B = F \ (F ∩ B) := by ext ω; simp
    rw [hsdiff, measure_sdiff inter_subset_left (hFm₀.inter hBm).nullMeasurableSet
      (measure_ne_top P (F ∩ B))]
    exact tsub_pos_of_lt hFB_lt
  obtain ⟨A, hAm, hAFdiff, hApos, hA_dyadic⟩ :=
    @exists_subset_dyadic_cond_bound Ω m₀ P _ _ m₁ hm₁ hcg m (F \ B) (hFm₀.diff hBm) hFdiff_pos
  have hAF : A ⊆ F := hAFdiff.trans sdiff_subset
  have hAB_disj : Disjoint B A := disjoint_sdiff_right.mono_right hAFdiff
  have hAdm_all : ∀ n, @condHalfAdm Ω m₀ P m₁ (C n) A := fun n ↦ by
    refine ⟨hAm, hAB_disj.mono_left (subset_iUnion C n), fun E hE ↦ ?_⟩
    have hEm₀ : MeasurableSet[m₀] E := hm₁ E hE
    have hEFm₁ : MeasurableSet[m₁] (E ∩ F) := @MeasurableSet.inter Ω m₁ E F hE hFm₁
    have hEdiffm₁ : MeasurableSet[m₁] (E \ F) := @MeasurableSet.diff Ω m₁ E F hE hFm₁
    have h_on_diff : P ((E \ F) ∩ (C n ∪ A)) ≤ (2 : ℝ≥0∞)⁻¹ * P (E \ F) := by
      have heq : (E \ F) ∩ (C n ∪ A) = (E \ F) ∩ C n := by
        rw [inter_union_distrib_left,
          (disjoint_sdiff_left.mono_right hAF).inter_eq, union_empty]
      rw [heq]
      exact (chain n).2.2 hEdiffm₁
    have h_on_inter : P ((E ∩ F) ∩ (C n ∪ A)) ≤ (2 : ℝ≥0∞)⁻¹ * P (E ∩ F) := by
      have h1 : P ((E ∩ F) ∩ (C n ∪ A)) ≤ P ((E ∩ F) ∩ B) + P (E ∩ A) := by
        rw [inter_union_distrib_left]
        exact (measure_union_le _ _).trans (add_le_add
          (measure_mono (inter_subset_inter_right _ (subset_iUnion C n)))
          (measure_mono fun ω hω ↦ ⟨hω.1.1, hω.2⟩))
      have h2 : P (E ∩ A) ≤ ((2 : ℝ≥0∞)⁻¹) ^ m * P (E ∩ F) :=
        (hA_dyadic hE).trans
          (mul_le_mul_right (measure_mono (inter_subset_inter_right E sdiff_subset)) _)
      have h3 : P ((E ∩ F) ∩ B) + ((2 : ℝ≥0∞)⁻¹) ^ m * P (E ∩ F) ≤
          (2 : ℝ≥0∞)⁻¹ * P (E ∩ F) := by
        have hdef := hF_def hE
        rwa [trim_measurableSet_eq hm₁ hEFm₁, trim_measurableSet_eq hm₁ hEFm₁,
          Measure.restrict_apply (hEm₀.inter hFm₀)] at hdef
      exact h1.trans ((add_le_add_right h2 _).trans h3)
    have hsplit_lhs : P (E ∩ (C n ∪ A)) =
        P ((E ∩ F) ∩ (C n ∪ A)) + P ((E \ F) ∩ (C n ∪ A)) := by
      have hunion : E ∩ (C n ∪ A) = ((E ∩ F) ∩ (C n ∪ A)) ∪ ((E \ F) ∩ (C n ∪ A)) := by
        rw [← union_inter_distrib_right, Set.inter_union_sdiff]
      rw [hunion, measure_union
        (disjoint_sdiff_right.mono (inter_subset_left.trans inter_subset_right) inter_subset_left)
        ((hEm₀.diff hFm₀).inter ((chain n).2.1.union hAm))]
    have hsplit_rhs : P (E ∩ F) + P (E \ F) = P E := by
      rw [← measure_union (disjoint_sdiff_right.mono_left inter_subset_right)
        (hEm₀.diff hFm₀), Set.inter_union_sdiff]
    rw [hsplit_lhs, ← hsplit_rhs, mul_add]
    exact add_le_add h_on_inter h_on_diff
  have hA_le_D : ∀ n, P A ≤ 2 * P (D n) := fun n ↦
    (le_iSup₂_of_le A (hAdm_all n) le_rfl).trans (hD_spec n).2
  have htend_C := tendsto_measure_iUnion_atTop (μ := P) hC_mono
  have hD_diff : ∀ n, P (D n) = P (C (n + 1)) - P (C n) := fun n ↦ by
    rw [hC_succ n, measure_union (hD_spec n).1.2.1 (hD_spec n).1.1,
      ENNReal.add_sub_cancel_left (measure_ne_top P (C n))]
  have htend_D : Tendsto (fun n ↦ 2 * P (D n)) atTop (𝓝 0) := by
    have htend0 : Tendsto (fun n ↦ P (D n)) atTop (𝓝 0) := by
      simpa [hD_diff, tsub_self] using
        ENNReal.Tendsto.sub (htend_C.comp (tendsto_add_atTop_nat 1)) htend_C
          (Or.inl (measure_ne_top P B))
    simpa using ENNReal.Tendsto.const_mul htend0 (Or.inr ENNReal.ofNat_ne_top)
  exact hApos.not_ge (ge_of_tendsto' htend_D hA_le_D)

end ConditionalSplitting

section KeislerSunPurification

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

private noncomputable def indepCantorStep {X : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (P : Measure Ω) [IsFiniteMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) (n : ℕ)
    (prev : {B : ℕ → Set Ω // ∀ k, MeasurableSet[m₀] (B k)}) :
    {B : ℕ → Set Ω // ∀ k, MeasurableSet[m₀] (B k)} :=
  let m_gen : MeasurableSpace Ω :=
    MeasurableSpace.generateFrom (prev.1 '' (Finset.range n : Set ℕ))
  let m_n : MeasurableSpace Ω := MeasurableSpace.comap f mX ⊔ m_gen
  have hm_n : m_n ≤ m₀ := sup_le hf.comap_le (MeasurableSpace.generateFrom_le (by
    rintro _ ⟨k, _, rfl⟩
    exact prev.2 k))
  have hcg_gen : @MeasurableSpace.CountablyGenerated Ω m_gen :=
    @MeasurableSpace.CountablyGenerated.mk Ω m_gen
      ⟨prev.1 '' (Finset.range n : Set ℕ), (Finset.range n).countable_toSet.image _, rfl⟩
  have hcg_n : @MeasurableSpace.CountablyGenerated Ω m_n :=
    MeasurableSpace.CountablyGenerated.sup (MeasurableSpace.CountablyGenerated.comap f) hcg_gen
  let hstep := @IsSaturatedMeasure.exists_measurableSet_inter_eq_half Ω m₀ P _ _ m_n hm_n hcg_n
  ⟨Function.update prev.1 n (Classical.choose hstep), fun k ↦ by
    by_cases hk : k = n
    · subst hk; simpa using (Classical.choose_spec hstep).1
    · simpa [hk] using prev.2 k⟩

private noncomputable def indepCantorPrefix {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (P : Measure Ω) [IsFiniteMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) :
    ℕ → {B : ℕ → Set Ω // ∀ k, MeasurableSet[m₀] (B k)} :=
  Nat.rec ⟨fun _ ↦ ∅, fun _ ↦ @MeasurableSet.empty Ω m₀⟩ (indepCantorStep P hf)

private lemma indepCantorPrefix_succ_apply_self {X : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (P : @Measure Ω m₀) [@IsFiniteMeasure Ω m₀ P]
    [@IsSaturatedMeasure Ω m₀ P] {f : Ω → X} (hf : @Measurable Ω X m₀ mX f) (n : ℕ)
    ⦃E : Set Ω⦄ (hE : MeasurableSet[MeasurableSpace.comap f mX ⊔
      MeasurableSpace.generateFrom ((indepCantorPrefix P hf n).1 '' (Finset.range n : Set ℕ))] E) :
    P (E ∩ (indepCantorPrefix P hf (n + 1)).1 n) = (2 : ℝ≥0∞)⁻¹ * P E := by
  let prev := indepCantorPrefix P hf n
  let m_gen : MeasurableSpace Ω :=
    MeasurableSpace.generateFrom (prev.1 '' (Finset.range n : Set ℕ))
  let m_n : MeasurableSpace Ω := MeasurableSpace.comap f mX ⊔ m_gen
  have hm_n : m_n ≤ m₀ := sup_le hf.comap_le (MeasurableSpace.generateFrom_le (by
    rintro _ ⟨k, _, rfl⟩; exact prev.2 k))
  have hcg_n : @MeasurableSpace.CountablyGenerated Ω m_n :=
    MeasurableSpace.CountablyGenerated.sup (MeasurableSpace.CountablyGenerated.comap f)
      (@MeasurableSpace.CountablyGenerated.mk Ω m_gen
        ⟨prev.1 '' (Finset.range n : Set ℕ), (Finset.range n).countable_toSet.image _, rfl⟩)
  let hstep := @IsSaturatedMeasure.exists_measurableSet_inter_eq_half Ω m₀ P _ _ m_n hm_n hcg_n
  have hval : (@indepCantorPrefix Ω m₀ X mX _ P _ _ f hf (n + 1)).1 n = Classical.choose hstep :=
    Function.update_self n (Classical.choose hstep) prev.1
  rw [hval]
  exact (Classical.choose_spec hstep).2 hE

private lemma indepCantorPrefix_stable {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (P : Measure Ω) [IsFiniteMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) {k n : ℕ} (hkn : k < n) :
    (indepCantorPrefix P hf n).1 k = (indepCantorPrefix P hf (k + 1)).1 k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · have hstep_ne : (indepCantorPrefix P hf (n + 1)).1 k = (indepCantorPrefix P hf n).1 k :=
        Function.update_of_ne hlt.ne _ _
      rw [hstep_ne, ih hlt]
    · rfl

omit m₀ in
private lemma indepCantorBit_measurableSet {m_f : MeasurableSpace Ω} (B : ℕ → Set Ω)
    {k n : ℕ} (hk : k < n) (u : Set Bool) :
    MeasurableSet[m_f ⊔ MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ))]
      {ω | @decide (ω ∈ B k) (Classical.propDecidable _) ∈ u} := by
  let m := m_f ⊔ MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ))
  have hle_r : MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ)) ≤ m := le_sup_right
  have hBk : MeasurableSet[m] (B k) :=
    hle_r (B k) (@MeasurableSpace.measurableSet_generateFrom Ω _ (B k)
      ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  rcases eq_empty_or_singleton_or_univ_bool u with rfl | rfl | rfl | rfl
  · simp
  · have hf : {ω | @decide (ω ∈ B k) (Classical.propDecidable _) = false} = (B k)ᶜ := by
      ext ω; simp
    simpa only [mem_singleton_iff, hf] using @MeasurableSet.compl Ω _ m hBk
  · have ht : {ω | @decide (ω ∈ B k) (Classical.propDecidable _) = true} = B k := by
      ext ω; simp
    simpa only [mem_singleton_iff, ht] using hBk
  · simpa only [mem_univ, Set.ofPred_true] using @MeasurableSet.univ Ω m

omit m₀ in
private lemma indepCantorRangePi_measurableSet {m_f : MeasurableSpace Ω} (B : ℕ → Set Ω)
    (n : ℕ) (u : ℕ → Set Bool) :
    MeasurableSet[m_f ⊔ MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ))]
      ((fun ω k ↦ @decide (ω ∈ B k) (Classical.propDecidable _)) ⁻¹'
        ((Finset.range n : Set ℕ).pi u)) := by
  let m := m_f ⊔ MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ))
  let ψ : Ω → (ℕ → Bool) := fun ω k ↦ @decide (ω ∈ B k) (Classical.propDecidable _)
  have haux : ∀ j ≤ n, MeasurableSet[m] (ψ ⁻¹' ((Finset.range j : Set ℕ).pi u)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ihj =>
      have hstep_eq : ψ ⁻¹' ((Finset.range (j + 1) : Set ℕ).pi u) =
          ψ ⁻¹' ((Finset.range j : Set ℕ).pi u) ∩ {ω | ψ ω j ∈ u j} := by
        ext ω
        simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
          mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h j (Nat.lt_succ_self j)⟩,
          fun ⟨h1, h2⟩ k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact h1 k hk'
        · exact h2
      rw [hstep_eq]
      exact @MeasurableSet.inter Ω m _ _ (ihj (Nat.le_of_succ_le hj))
        (indepCantorBit_measurableSet B hj (u j))
  exact haux n le_rfl

/-- **Conditionally independent Cantor noise extraction**: on a saturated probability space
$(\Omega, P)$, for any measurable map $f : \Omega \to X$ into a countably generated measurable
space $X$, there exists a measurable map $\psi : \Omega \to (\mathbb{N} \to \mathrm{Bool})$ such
that `P.map (fun ω ↦ (f ω, ψ ω)) = (P.map f).prod fairCoinMeasure`. -/
theorem IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_fairCoin {X : Type*}
    [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] (P : Measure Ω)
    [IsProbabilityMeasure P] [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) :
    ∃ ψ : Ω → (ℕ → Bool), Measurable ψ ∧
      P.map (fun ω ↦ (f ω, ψ ω)) = (P.map f).prod fairCoinMeasure := by
  let B : ℕ → Set Ω := fun n ↦ (indepCantorPrefix P hf (n + 1)).1 n
  have hBm : ∀ n, MeasurableSet[m₀] (B n) := fun n ↦ (indepCantorPrefix P hf (n + 1)).2 n
  let m_n : ℕ → MeasurableSpace Ω := fun n ↦
    MeasurableSpace.comap f mX ⊔ MeasurableSpace.generateFrom (B '' (Finset.range n : Set ℕ))
  have hB_half : ∀ (n : ℕ) ⦃E : Set Ω⦄, MeasurableSet[m_n n] E →
      P (E ∩ B n) = (2 : ℝ≥0∞)⁻¹ * P E := by
    intro n E hE
    have himg : (indepCantorPrefix P hf n).1 '' (Finset.range n : Set ℕ) =
        B '' (Finset.range n : Set ℕ) :=
      image_congr fun k hk ↦ indepCantorPrefix_stable P hf (Finset.mem_range.mp hk)
    have hm_eq : MeasurableSpace.comap f mX ⊔
        MeasurableSpace.generateFrom ((indepCantorPrefix P hf n).1 '' (Finset.range n : Set ℕ)) =
        m_n n := by dsimp only [m_n]; rw [himg]
    exact indepCantorPrefix_succ_apply_self P hf n (hm_eq ▸ hE)
  have hBc_half : ∀ (n : ℕ) ⦃E : Set Ω⦄, MeasurableSet[m_n n] E →
      P (E ∩ (B n)ᶜ) = (2 : ℝ≥0∞)⁻¹ * P E := by
    intro n E hE
    have hm_le : m_n n ≤ m₀ := sup_le hf.comap_le (MeasurableSpace.generateFrom_le (by
      rintro _ ⟨k, _, rfl⟩; exact hBm k))
    have hdiff : E ∩ (B n)ᶜ = E \ (E ∩ B n) := by ext ω; simp
    rw [hdiff, measure_sdiff inter_subset_left ((hm_le E hE).inter (hBm n)).nullMeasurableSet
      (measure_ne_top P _), hB_half n hE]
    have htwo : P E = (2 : ℝ≥0∞)⁻¹ * P E + (2 : ℝ≥0∞)⁻¹ * P E := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    conv_lhs => enter [1]; rw [htwo]
    exact ENNReal.add_sub_cancel_left (ENNReal.mul_ne_top (by norm_num) (measure_ne_top P E))
  let ψ : Ω → (ℕ → Bool) := fun ω n ↦ @decide (ω ∈ B n) (Classical.propDecidable _)
  have hψm : Measurable ψ := measurable_pi_iff.mpr fun n u _ ↦
    (sup_le hf.comap_le (MeasurableSpace.generateFrom_le (by rintro _ ⟨k, _, rfl⟩; exact hBm k)))
      _ (indepCantorBit_measurableSet B (Nat.lt_succ_self n) u)
  have hrange_prod : ∀ (n : ℕ) {s : Set X} (hs : MeasurableSet s) (u : ℕ → Set Bool),
      P (f ⁻¹' s ∩ ψ ⁻¹' ((Finset.range n : Set ℕ).pi u)) =
        P (f ⁻¹' s) * ∏ i ∈ Finset.range n, fairCoinBit (u i) := by
    intro n
    induction n with
    | zero => intro s _ u; simp
    | succ n ih =>
      intro s hs u
      let E_n : Set Ω := f ⁻¹' s ∩ ψ ⁻¹' ((Finset.range n : Set ℕ).pi u)
      have hEn_meas : MeasurableSet[m_n n] E_n := by
        have hle_l : MeasurableSpace.comap f mX ≤ m_n n := le_sup_left
        exact @MeasurableSet.inter Ω (m_n n) _ _ (hle_l (f ⁻¹' s) ⟨s, hs, rfl⟩)
          (indepCantorRangePi_measurableSet B n u)
      have hsplit_succ : f ⁻¹' s ∩ ψ ⁻¹' ((Finset.range (n + 1) : Set ℕ).pi u) =
          E_n ∩ {ω | ψ ω n ∈ u n} := by
        ext ω
        simp only [E_n, mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun k hk ↦ h2 k (Nat.lt_succ_of_lt hk)⟩,
          h2 n (Nat.lt_succ_self n)⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun k hk ↦ ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact h2 k hk'
        · exact h3
      have hstep_bit : P (E_n ∩ {ω | ψ ω n ∈ u n}) = P E_n * fairCoinBit (u n) := by
        rcases eq_empty_or_singleton_or_univ_bool (u n) with hu | hu | hu | hu
        · simp [hu]
        · have hf0 : {ω | ψ ω n = false} = (B n)ᶜ := by ext ω; simp [ψ]
          rw [hu]; simpa only [mem_singleton_iff, hf0, fairCoinBit_singleton, mul_comm] using
            hBc_half n hEn_meas
        · have ht0 : {ω | ψ ω n = true} = B n := by ext ω; simp [ψ]
          rw [hu]; simpa only [mem_singleton_iff, ht0, fairCoinBit_singleton, mul_comm] using
            hB_half n hEn_meas
        · rw [hu, measure_univ, mul_one]; simp [Set.ofPred_true]
      rw [hsplit_succ, hstep_bit, ih hs u, mul_assoc, ← Finset.prod_range_succ]
  have hfinset_prod : ∀ {s : Set X} (hs : MeasurableSet s) (I : Finset ℕ) (u : ℕ → Set Bool),
      P (f ⁻¹' s ∩ ψ ⁻¹' ((I : Set ℕ).pi u)) =
        P (f ⁻¹' s) * ∏ i ∈ I, fairCoinBit (u i) := by
    intro s hs I u; classical
    let m : ℕ := I.sup id + 1
    have hI_sub : ∀ i ∈ I, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let u' : ℕ → Set Bool := fun i ↦ if i ∈ I then u i else univ
    have hpi_eq : (I : Set ℕ).pi u = (Finset.range m : Set ℕ).pi u' := by
      ext x; simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, u']
      exact ⟨fun h i _ ↦ by split_ifs with hi; exacts [h i hi, trivial],
        fun h i hi ↦ by simpa [hi] using h i (hI_sub i hi)⟩
    have hprod_eq : ∏ i ∈ I, fairCoinBit (u i) = ∏ i ∈ Finset.range m, fairCoinBit (u' i) := by
      rw [← Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (hI_sub i hi))]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [u', hi]
      · intro i _ hi
        rw [show u' i = univ from ite_eq_right_iff.mpr fun h ↦ (hi h).elim, measure_univ]
    rw [hpi_eq, hprod_eq, hrange_prod m hs u']
  refine ⟨ψ, hψm, ?_⟩
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hf.prodMk hψm) (hs.prod ht), mk_preimage_prod, Measure.map_apply hf hs]
  rcases eq_or_ne (P (f ⁻¹' s)) 0 with hs0 | hs_ne
  · rw [hs0, zero_mul]; exact measure_mono_null inter_subset_left hs0
  · have hs_top : P (f ⁻¹' s) ≠ ∞ := measure_ne_top P _
    have hQ_eq : (P (f ⁻¹' s))⁻¹ • (P.restrict (f ⁻¹' s)).map ψ = fairCoinMeasure := by
      rw [fairCoinMeasure_def]; refine Measure.eq_infinitePi _ fun I u hu ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply hψm (MeasurableSet.pi I.countable_toSet fun i _ ↦ hu i),
        Measure.restrict_apply (hψm (MeasurableSet.pi I.countable_toSet fun i _ ↦ hu i)),
        inter_comm, hfinset_prod hs I u, ← mul_assoc, ENNReal.inv_mul_cancel hs_ne hs_top, one_mul]
    have happ : P (f ⁻¹' s) * (((P (f ⁻¹' s))⁻¹ • (P.restrict (f ⁻¹' s)).map ψ) t) =
        P (f ⁻¹' s) * fairCoinMeasure t :=
      congrArg (fun ν : Measure (ℕ → Bool) ↦ P (f ⁻¹' s) * ν t) hQ_eq
    rw [smul_apply, smul_eq_mul, Measure.map_apply hψm ht, Measure.restrict_apply (hψm ht),
      ← mul_assoc, ENNReal.mul_inv_cancel hs_ne hs_top, one_mul, inter_comm] at happ
    exact happ

/-- **Conditionally independent standard Borel noise extraction**: on a saturated probability space
$(\Omega, P)$, for any measurable map $f : \Omega \to X$ into a countably generated measurable
space $X$ and any standard Borel probability space $(Z, \rho)$, there exists a measurable map
$u : \Omega \to Z$ such that `P.map (fun ω ↦ (f ω, u ω)) = (P.map f).prod ρ`. -/
theorem IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace Z] [StandardBorelSpace Z] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    ∃ u : Ω → Z, Measurable u ∧ P.map (fun ω ↦ (f ω, u ω)) = (P.map f).prod ρ := by
  obtain ⟨ψ, hψm, hψ_map⟩ := IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_fairCoin P hf
  obtain ⟨φ, hφ_mp⟩ := IsAtomless.exists_measurePreserving fairCoinMeasure ρ
  refine ⟨φ ∘ ψ, hφ_mp.measurable.comp hψm, ?_⟩
  have hcomp : (fun ω ↦ (f ω, (φ ∘ ψ) ω)) = Prod.map id φ ∘ fun ω ↦ (f ω, ψ ω) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap hφ_mp.measurable) (hf.prodMk hψm),
    hψ_map, ← Measure.map_prod_map _ _ measurable_id hφ_mp.measurable, Measure.map_id,
    hφ_mp.map_eq]

/-- **Conditionally independent uniform $[0, 1]$ noise extraction**: on a saturated probability
space $(\Omega, P)$, for any measurable map $f : \Omega \to X$ into a countably generated
measurable space $X$, there exists a measurable map $u : \Omega \to \mathrm{unitInterval}$ such
that `P.map (fun ω ↦ (f ω, u ω)) = (P.map f).prod volume`. -/
theorem IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_volume {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] (P : Measure Ω)
    [IsProbabilityMeasure P] [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) :
    ∃ u : Ω → unitInterval, Measurable u ∧
      P.map (fun ω ↦ (f ω, u ω)) = (P.map f).prod (volume : Measure unitInterval) :=
  IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod P hf (volume : Measure unitInterval)

/-- **Keisler–Sun purification / measurable realization (countably generated observation form)**:
if $(\Omega, P)$ is a saturated probability space, $X$ is a countably generated measurable space,
$Y$ is a standard Borel space, $f : \Omega \to X$ is measurable, and $\mu$ is a probability measure
on $X \times Y$ with first marginal `μ.map Prod.fst = P.map f`, there exists a measurable map
$g : \Omega \to Y$ such that `P.map (fun ω ↦ (f ω, g ω)) = μ`. -/
theorem IsSaturatedMeasure.exists_measurable_map_prodMk_eq_of_countablyGenerated {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (hμ : μ.map Prod.fst = P.map f) :
    ∃ g : Ω → Y, Measurable g ∧ P.map (fun ω ↦ (f ω, g ω)) = μ := by
  have : Nonempty Y := (nonempty_of_isProbabilityMeasure μ).map Prod.snd
  obtain ⟨u, hum, hu_map⟩ := IsSaturatedMeasure.exists_measurable_map_prodMk_eq_prod_volume P hf
  obtain ⟨Φ, hΦm, hΦ_map⟩ := TauCeti.Probability.exists_measurable_map_prod_volume_eq μ
  have hfst : μ.fst = P.map f := hμ
  rw [hfst] at hΦ_map
  refine ⟨fun ω ↦ Φ (f ω) (u ω), hΦm.comp (hf.prodMk hum), ?_⟩
  let F : X × unitInterval → X × Y := fun p ↦ (p.1, Φ p.1 p.2)
  have hFm : Measurable F := measurable_fst.prodMk hΦm
  have hcomp : (fun ω ↦ (f ω, Φ (f ω) (u ω))) = F ∘ fun ω ↦ (f ω, u ω) := rfl
  rw [hcomp, ← Measure.map_map hFm (hf.prodMk hum), hu_map]
  exact hΦ_map

/-- **Keisler–Sun purification / measurable realization theorem**: if $(\Omega, P)$ is a saturated
probability space, $X$ and $Y$ are standard Borel spaces (including any Polish Borel spaces),
$f : \Omega \to X$ is measurable, and $\mu$ is a probability measure on $X \times Y$ satisfying
`μ.map Prod.fst = P.map f`, there exists a measurable map $g : \Omega \to Y$ such that
`P.map (fun ω ↦ (f ω, g ω)) = μ`. -/
theorem IsSaturatedMeasure.exists_measurable_map_prodMk_eq {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsSaturatedMeasure P] {f : Ω → X} (hf : Measurable f) (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (hμ : μ.map Prod.fst = P.map f) :
    ∃ g : Ω → Y, Measurable g ∧ P.map (fun ω ↦ (f ω, g ω)) = μ :=
  IsSaturatedMeasure.exists_measurable_map_prodMk_eq_of_countablyGenerated P hf μ hμ

/-- **Keisler–Sun characterization of saturated probability spaces**: a probability measure $P$ on
$(\Omega, m_0)$ is saturated if and only if for all standard Borel spaces $X$ and $Y$, every
measurable map $f : \Omega \to X$, and every probability measure $\mu$ on $X \times Y$ with
`μ.map Prod.fst = P.map f`, there exists a measurable map $g : \Omega \to Y$ such that
`P.map (fun ω ↦ (f ω, g ω)) = μ`. -/
theorem isSaturatedMeasure_iff_forall_exists_measurable_map_prodMk_eq
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsSaturatedMeasure P ↔
      ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X]
        [MeasurableSpace Y] [StandardBorelSpace Y] (f : Ω → X), Measurable f →
        ∀ (μ : Measure (X × Y)) [IsProbabilityMeasure μ], μ.map Prod.fst = P.map f →
          ∃ g : Ω → Y, Measurable g ∧ P.map (fun ω ↦ (f ω, g ω)) = μ := by
  refine ⟨fun _ X Y _ _ _ _ f hf μ _ hμ ↦
    IsSaturatedMeasure.exists_measurable_map_prodMk_eq P hf μ hμ, fun hpurif ↦ ?_⟩
  refine ⟨fun S hSm hSpos hcg ↦ ?_⟩
  obtain ⟨C, hC_cnt, hC_meas, hC_gen⟩ := hcg.exists_countable_symmDiff_null
  let C' : Set (Set Ω) := insert S C
  have hC'_cnt : C'.Countable := hC_cnt.insert S
  have hC'_meas : ∀ s ∈ C', MeasurableSet s :=
    forall_mem_insert.mpr ⟨hSm, hC_meas⟩
  obtain ⟨q, hqm, hq_comap⟩ := hC'_cnt.exists_measurable_comap_eq_generateFrom hC'_meas
  have hS_gen : MeasurableSet[MeasurableSpace.generateFrom C'] S :=
    measurableSet_generateFrom (mem_insert S C)
  rw [← hq_comap] at hS_gen
  obtain ⟨U, hUm, hqU⟩ := hS_gen
  have : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).mpr inferInstance
  let μ : Measure ((ℕ → Bool) × Bool) := (P.map q).prod fairCoinBit
  have hμ_fst : μ.map Prod.fst = P.map q := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨g, hgm, hg_map⟩ := hpurif (ℕ → Bool) Bool q hqm μ hμ_fst
  let A : Set Ω := g ⁻¹' {true}
  have hAm : MeasurableSet A := hgm (measurableSet_singleton true)
  obtain ⟨B, hB, hnull⟩ := hC_gen hAm
  have hBm : MeasurableSet B := MeasurableSpace.generateFrom_le hC_meas B hB
  have hAB_null : P (symmDiff A B ∩ S) = 0 := by
    rwa [Measure.restrict_apply (hAm.symmDiff hBm)] at hnull
  have hB_gen' : MeasurableSet[MeasurableSpace.generateFrom C'] B :=
    MeasurableSpace.generateFrom_mono (subset_insert S C) B hB
  rw [← hq_comap] at hB_gen'
  obtain ⟨D, hDm, hqD⟩ := hB_gen'
  have hSB_zero : P (S ∩ B) = 0 := by
    have hpre_sub : (fun ω ↦ (q ω, g ω)) ⁻¹' ((U ∩ D) ×ˢ ({false} : Set Bool)) ⊆
        symmDiff A B ∩ S := by
      intro ω hω
      simp only [mem_preimage, mem_prod, mem_inter_iff, mem_singleton_iff] at hω
      have hωS : ω ∈ S := hqU ▸ hω.1.1
      have hωB : ω ∈ B := hqD ▸ hω.1.2
      have hωA : ω ∉ A := by simp [A, hω.2]
      exact ⟨Or.inr ⟨hωB, hωA⟩, hωS⟩
    have h0 : μ ((U ∩ D) ×ˢ ({false} : Set Bool)) = 0 := by
      rw [← hg_map, Measure.map_apply (hqm.prodMk hgm) ((hUm.inter hDm).prod
        (measurableSet_singleton false))]
      exact measure_mono_null hpre_sub hAB_null
    rw [Measure.prod_prod, Measure.map_apply hqm (hUm.inter hDm), preimage_inter, hqU, hqD,
      fairCoinBit_singleton, mul_eq_zero] at h0
    exact h0.resolve_right (by norm_num)
  have hSdiffB_zero : P (S \ B) = 0 := by
    have hpre_sub : (fun ω ↦ (q ω, g ω)) ⁻¹' ((U \ D) ×ˢ ({true} : Set Bool)) ⊆
        symmDiff A B ∩ S := by
      intro ω hω
      simp only [mem_preimage, mem_prod, Set.mem_sdiff, mem_singleton_iff] at hω
      have hωS : ω ∈ S := hqU ▸ hω.1.1
      have hωB : ω ∉ B := by
        intro hBmem
        have hqD_mem : q ω ∈ D := by rwa [← hqD] at hBmem
        exact hω.1.2 hqD_mem
      have hωA : ω ∈ A := hω.2
      exact ⟨Or.inl ⟨hωA, hωB⟩, hωS⟩
    have h0 : μ ((U \ D) ×ˢ ({true} : Set Bool)) = 0 := by
      rw [← hg_map, Measure.map_apply (hqm.prodMk hgm) ((hUm.diff hDm).prod
        (measurableSet_singleton true))]
      exact measure_mono_null hpre_sub hAB_null
    rw [Measure.prod_prod, Measure.map_apply hqm (hUm.diff hDm), Set.preimage_sdiff, hqU, hqD,
      fairCoinBit_singleton, mul_eq_zero] at h0
    exact h0.resolve_right (by norm_num)
  have hS_zero : P S = 0 := by
    rw [← Set.inter_union_sdiff S B]
    exact measure_union_null hSB_zero hSdiffB_zero
  exact hSpos.ne' hS_zero

/-- **Identity-observation obstruction**: on any probability space $(\Omega, P)$, no measurable map
$g : \Omega \to \mathrm{Bool}$ pushes $P$ along $\omega \mapsto (\omega, g(\omega))$ to the product
measure `P.prod fairCoinBit`. -/
theorem not_exists_measurable_map_id_prodMk_eq_prod_fairCoinBit
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ ∃ g : Ω → Bool, Measurable g ∧
      P.map (fun ω ↦ (ω, g ω)) = P.prod fairCoinBit := by
  rintro ⟨g, hgm, hmap⟩
  have hpair_m : Measurable (fun ω : Ω ↦ (ω, g ω)) := measurable_id.prodMk hgm
  have hbranch : ∀ b : Bool, P (g ⁻¹' {b}) = 0 := fun b ↦ by
    have hpre : (fun ω ↦ (ω, g ω)) ⁻¹' ((g ⁻¹' {b}) ×ˢ ({!b} : Set Bool)) = ∅ := by
      ext ω
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hgb hgnot
      rw [hgb] at hgnot
      cases b <;> simp at hgnot
    have h0 : (P.prod fairCoinBit) ((g ⁻¹' {b}) ×ˢ ({!b} : Set Bool)) = 0 := by
      rw [← hmap, Measure.map_apply hpair_m
        ((hgm (measurableSet_singleton b)).prod (measurableSet_singleton (!b))),
        hpre, measure_empty]
    rw [Measure.prod_prod, fairCoinBit_singleton, mul_eq_zero] at h0
    exact h0.resolve_right (by norm_num)
  have huniv : (univ : Set Ω) = g ⁻¹' {false} ∪ g ⁻¹' {true} := by
    ext ω
    cases g ω <;> simp
  have h1 : P univ = 0 := by
    rw [huniv]
    exact measure_union_null (hbranch false) (hbranch true)
  exact one_ne_zero (measure_univ.symm.trans h1)

end KeislerSunPurification

/-- **Sharpness of `IsSaturatedMeasure` for Keisler–Sun purification**: on the atomless standard
Borel probability space `(unitInterval, volume)` with `f = id`, the product law
`volume.prod fairCoinBit` has first marginal `volume = volume.map id` yet admits no measurable
realization `g : unitInterval → Bool`. -/
theorem not_exists_measurable_map_prodMk_eq_unitInterval :
    IsProbabilityMeasure (volume : Measure unitInterval) ∧
      IsAtomless (volume : Measure unitInterval) ∧
      ((volume : Measure unitInterval).prod fairCoinBit).map Prod.fst =
        (volume : Measure unitInterval).map id ∧
      ¬ ∃ g : unitInterval → Bool, Measurable g ∧
        (volume : Measure unitInterval).map (fun x ↦ (x, g x)) =
          (volume : Measure unitInterval).prod fairCoinBit := by
  have hatom : IsAtomless (volume : Measure unitInterval) :=
    isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact ⟨inferInstance, hatom, by rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id],
    not_exists_measurable_map_id_prodMk_eq_prod_fairCoinBit (volume : Measure unitInterval)⟩

end MeasureTheory
