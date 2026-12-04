module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.Divergence.Unified.HellingerChiSq
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.MeasureTheory.Measure.RadonDecomposition
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Total Variation, Scheffé's Identities, Hellinger Affinity, and Kakutani's Dichotomy

Unified measure-theoretic theory under standard Lean axioms linking Hahn, Jordan, and Lebesgue
uniqueness, total variation norms and Banach-lattice additivity, Scheffé's `L¹`-to-TV identities
and convergence lemma, Hellinger affinity tensorization and data processing, and Kakutani's
dichotomy for countable products of probability measures.

## Main results

- `MeasureTheory.DynkinKakutani.hahnDecomposition_unique`,
  `isHahnDecomposition_unique`, `jordanDecomposition_unique`, `lebesgueDecomposition_unique`,
  `signedMeasure_lebesgueDecomposition_unique`, `totalVariation_hahnJordan_normEq`,
  `totalVariationNorm_add_of_mutuallySingular`, and `tvDist_add_of_mutuallySingular`.
- `MeasureTheory.DynkinKakutani.scheffe_tvDist_eq_integral_abs`,
  `scheffe_prob_tvDist_sup_eq_half_integral`, `scheffe_tendsto_integral_abs_zero`, and
  `scheffe_tendsto_integral_abs_zero_of_eq`.
- `MeasureTheory.DynkinKakutani.hellingerAffinity_le_sqrt_mul`,
  `mutuallySingular_iff_hellingerAffinity_eq_zero`, `eq_iff_hellingerAffinity_eq_one`,
  `hellingerAffinity_prod_eq_mul`, `hellingerAffinity_le_map`, `hellingerAffinity_pi_eq_prod`,
  `multipliable_hellingerAffinity`, and `hellingerAffinity_infinitePi_eq_tprod` (stated directly
  on `InformationTheory.hellingerAffinity`).
- `MeasureTheory.DynkinKakutani.kakutani_infiniteProduct_dichotomy` and
  `kakutani_infiniteProduct_equiv_dichotomy`, proved via `L²` completeness of partial square-root
  likelihood ratios.
-/

open Filter Set Topology
open scoped ENNReal NNReal MeasureTheory symmDiff RealInnerProductSpace

public section

namespace MeasureTheory.DynkinKakutani

universe u v

/-! ### Section 1: Total Variation Norm and Hahn / Jordan / Lebesgue Uniqueness -/

private theorem negPart_eq_zero_of_restrict_nonneg {α : Type u} [MeasurableSpace α]
    (s : SignedMeasure α) {P : Set α} (hP : MeasurableSet P) (hP_pos : 0 ≤[P] s) :
    s.toJordanDecomposition.negPart P = 0 := by
  obtain ⟨B, hB, hposB, hnegBc⟩ := s.toJordanDecomposition.mutuallySingular
  have h1 : s.toJordanDecomposition.negPart (P ∩ B) = 0 := by
    have hmem : MeasurableSet (P ∩ B) := hP.inter hB
    have hnonneg : 0 ≤ s (P ∩ B) := by
      have := hP_pos (P ∩ B) hmem
      rwa [VectorMeasure.restrict_apply _ hP hmem, VectorMeasure.restrict_apply _ hP hmem,
        zero_apply, Set.inter_eq_left.mpr Set.inter_subset_left] at this
    have happly := s.apply_eq_posPart_real_sub_negPart_real hmem
    have hpos_real : s.toJordanDecomposition.posPart.real (P ∩ B) = 0 := by
      simp [Measure.real, measure_mono_null Set.inter_subset_right hposB]
    have hneg_real : s.toJordanDecomposition.negPart.real (P ∩ B) = 0 :=
      le_antisymm (by linarith) measureReal_nonneg
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hneg_real
    exact hneg_real.resolve_right (measure_ne_top _ _)
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null h1 (measure_mono_null (Set.inter_subset_right (s := P)) hnegBc))
  by_cases hxB : x ∈ B
  · exact Or.inl ⟨hx, hxB⟩
  · exact Or.inr ⟨hx, hxB⟩

private theorem posPart_eq_zero_of_restrict_nonpos {α : Type u} [MeasurableSpace α]
    (s : SignedMeasure α) {N : Set α} (hN : MeasurableSet N) (hN_neg : s ≤[N] 0) :
    s.toJordanDecomposition.posPart N = 0 := by
  have hpos : 0 ≤[N] (-s) := fun u hu ↦ by
    have := hN_neg u hu
    rw [VectorMeasure.restrict_apply _ hN hu, VectorMeasure.restrict_apply _ hN hu,
      zero_apply] at this ⊢
    simp only [neg_apply]; linarith
  simpa [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_negPart] using
    negPart_eq_zero_of_restrict_nonneg (-s) hN hpos

/-- Uniqueness of Hahn decompositions for a signed measure: any two Hahn positive sets have
symmetric difference of total variation zero. -/
theorem hahnDecomposition_unique {α : Type u} [MeasurableSpace α]
    (σ : SignedMeasure α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs_pos : 0 ≤[s] σ) (hs_neg : σ ≤[sᶜ] 0)
    (ht_pos : 0 ≤[t] σ) (ht_neg : σ ≤[tᶜ] 0) :
    σ.totalVariation (s ∆ t) = 0 := by
  have h1 : σ.toJordanDecomposition.posPart (s \ t) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ s \ t) ↦ hx.2)
      (posPart_eq_zero_of_restrict_nonpos σ ht.compl ht_neg)
  have h2 : σ.toJordanDecomposition.posPart (t \ s) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ t \ s) ↦ hx.2)
      (posPart_eq_zero_of_restrict_nonpos σ hs.compl hs_neg)
  have h3 : σ.toJordanDecomposition.negPart (s \ t) = 0 :=
    measure_mono_null Set.sdiff_subset (negPart_eq_zero_of_restrict_nonneg σ hs hs_pos)
  have h4 : σ.toJordanDecomposition.negPart (t \ s) = 0 :=
    measure_mono_null Set.sdiff_subset (negPart_eq_zero_of_restrict_nonneg σ ht ht_pos)
  rw [symmDiff_def]
  change (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart) ((s \ t) ∪ (t \ s)) = 0
  rw [add_apply, measure_union_null h1 h2, measure_union_null h3 h4, zero_add]

private theorem isHahnDecomposition_eq_on_diff {α : Type u} [MeasurableSpace α]
    {μ ν : Measure α} {s t u : Set α}
    (hs : IsHahnDecomposition μ ν s) (ht : IsHahnDecomposition μ ν t)
    (hu : MeasurableSet u) (hust : u ⊆ s \ t) : μ u = ν u := by
  refine le_antisymm ?_ ?_
  · have := hs.le_on u
    rwa [Measure.restrict_apply hu, Measure.restrict_apply hu,
      Set.inter_eq_left.mpr (hust.trans Set.sdiff_subset)] at this
  · have := ht.ge_on_compl u
    rwa [Measure.restrict_apply hu, Measure.restrict_apply hu,
      Set.inter_eq_left.mpr (fun x hx ↦ (hust hx).2)] at this

/-- Uniqueness of Hahn decompositions for a pair of positive measures: on the symmetric difference
of any two Hahn sets, the restricted measures coincide and assign equal mass. -/
theorem isHahnDecomposition_unique {α : Type u} [MeasurableSpace α]
    {μ ν : Measure α} {s t : Set α}
    (hs : IsHahnDecomposition μ ν s) (ht : IsHahnDecomposition μ ν t) :
    μ.restrict (s ∆ t) = ν.restrict (s ∆ t) ∧ μ (s ∆ t) = ν (s ∆ t) := by
  have hrest : μ.restrict (s ∆ t) = ν.restrict (s ∆ t) := by
    ext u hu
    rw [Measure.restrict_apply hu, Measure.restrict_apply hu, symmDiff_def,
      Set.inter_union_distrib_left]
    have hdisj : Disjoint (u ∩ (s \ t)) (u ∩ (t \ s)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.1
    have hm1 := hu.inter (hs.measurableSet.diff ht.measurableSet)
    have hm2 := hu.inter (ht.measurableSet.diff hs.measurableSet)
    rw [measure_union hdisj hm2, measure_union hdisj hm2,
      isHahnDecomposition_eq_on_diff hs ht hm1 Set.inter_subset_right,
      isHahnDecomposition_eq_on_diff ht hs hm2 Set.inter_subset_right]
  exact ⟨hrest, by simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) hrest⟩

/-- Uniqueness of the Jordan decomposition of a signed measure into mutually singular finite
positive measures. -/
theorem jordanDecomposition_unique {α : Type u} [MeasurableSpace α]
    (s : SignedMeasure α) (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmut : μ₁ ⟂ₘ μ₂) (h : s = μ₁.toSignedMeasure - μ₂.toSignedMeasure) :
    μ₁ = s.toJordanDecomposition.posPart ∧ μ₂ = s.toJordanDecomposition.negPart := by
  have hj := SignedMeasure.toJordanDecomposition_eq (j := JordanDecomposition.mk μ₁ μ₂ hmut) h
  exact ⟨by rw [hj], by rw [hj]⟩

/-- Uniqueness of the Lebesgue decomposition of a positive measure with respect to a
sigma-finite measure. -/
theorem lebesgueDecomposition_unique {α : Type u} [MeasurableSpace α]
    (μ ν s : Measure α) [SigmaFinite ν] {f : α → ℝ≥0∞}
    (hf : Measurable f) (hs : s ⟂ₘ ν) (hadd : μ = s + ν.withDensity f) :
    s = μ.singularPart ν ∧ f =ᵐ[ν] μ.rnDeriv ν :=
  ⟨Measure.eq_singularPart hf hs hadd, Measure.eq_rnDeriv hf hs hadd⟩

/-- Uniqueness of the Lebesgue decomposition of a signed measure with respect to a positive
measure. -/
theorem signedMeasure_lebesgueDecomposition_unique {α : Type u} [MeasurableSpace α]
    (s t : SignedMeasure α) (μ : Measure α) {f : α → ℝ}
    (hfi : Integrable f μ) (htμ : t ⟂ᵥ μ.toENNRealVectorMeasure)
    (hadd : s = t + μ.withDensityᵥ f) :
    t = s.singularPart μ ∧ f =ᵐ[μ] s.rnDeriv μ :=
  ⟨SignedMeasure.eq_singularPart t f htμ hadd, SignedMeasure.eq_rnDeriv t f hfi htμ hadd⟩

/-- The total variation norm of a signed measure equals both the sum of the total masses of its
Jordan positive and negative parts and `s P - s Pᶜ` for any Hahn decomposition `(P, Pᶜ)`. -/
theorem totalVariation_hahnJordan_normEq {α : Type u} [MeasurableSpace α]
    (s : SignedMeasure α) {P : Set α}
    (hP : MeasurableSet P) (hP_pos : 0 ≤[P] s) (hP_neg : s ≤[Pᶜ] 0) :
    s.totalVariation.real Set.univ =
        s.toJordanDecomposition.posPart.real Set.univ +
          s.toJordanDecomposition.negPart.real Set.univ ∧
      s.totalVariation.real Set.univ = s P - s Pᶜ := by
  have hsum : s.totalVariation.real Set.univ =
      s.toJordanDecomposition.posPart.real Set.univ +
        s.toJordanDecomposition.negPart.real Set.univ := measureReal_add_apply
  refine ⟨hsum, ?_⟩
  have hpos_zero : s.toJordanDecomposition.posPart.real Pᶜ = 0 := by
    simp [Measure.real, posPart_eq_zero_of_restrict_nonpos s hP.compl hP_neg]
  have hneg_zero : s.toJordanDecomposition.negPart.real P = 0 := by
    simp [Measure.real, negPart_eq_zero_of_restrict_nonneg s hP hP_pos]
  linarith [measureReal_add_measureReal_compl (μ := s.toJordanDecomposition.posPart) hP,
    measureReal_add_measureReal_compl (μ := s.toJordanDecomposition.negPart) hP,
    s.apply_eq_posPart_real_sub_negPart_real hP, s.apply_eq_posPart_real_sub_negPart_real hP.compl]

/-- Banach-lattice `L`-space additivity of the total variation mass for mutually singular signed
measures. -/
theorem totalVariationNorm_add_of_mutuallySingular {α : Type u} [MeasurableSpace α]
    {s t : SignedMeasure α} (h : s ⟂ᵥ t) :
    (s + t).totalVariation.real Set.univ =
      s.totalVariation.real Set.univ + t.totalVariation.real Set.univ := by
  simp only [SignedMeasure.totalVariation_add_of_mutuallySingular h]
  exact measureReal_add_apply

/-- Banach-lattice `L`-space additivity of total variation distance for mutually singular pairs
of finite positive measures. -/
theorem tvDist_add_of_mutuallySingular {α : Type u} [MeasurableSpace α]
    {μ₁ μ₂ ν₁ ν₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : (μ₁ + ν₁) ⟂ₘ (μ₂ + ν₂)) :
    tvDist (μ₁ + μ₂) (ν₁ + ν₂) = tvDist μ₁ ν₁ + tvDist μ₂ ν₂ := by
  obtain ⟨S, hS, hS₁, hS₂⟩ := h
  simp only [add_apply, add_eq_zero] at hS₁ hS₂
  rw [← tvDist_restrict_add_compl hS]
  have hrest : ∀ (m₁ m₂ : Measure α) (A : Set α), m₁ A = 0 → m₂ Aᶜ = 0 →
      (m₁ + m₂).restrict A = m₂ := fun m₁ m₂ A h1 h2 ↦ by
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr h1, zero_add,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h2)]
  rw [hrest μ₁ μ₂ S hS₁.1 hS₂.1, hrest ν₁ ν₂ S hS₁.2 hS₂.2, add_comm μ₁ μ₂, add_comm ν₁ ν₂,
    hrest μ₂ μ₁ Sᶜ hS₂.1 (by simpa using hS₁.1), hrest ν₂ ν₁ Sᶜ hS₂.2 (by simpa using hS₁.2),
    add_comm]

/-! ### Section 2: Scheffé's `L¹`-to-TV Identities and Convergence Lemma -/

private theorem integrable_rnDeriv_toReal_of_isFinite {α : Type u} [MeasurableSpace α]
    {μ lam : Measure α} [IsFiniteMeasure μ] :
    Integrable (fun x ↦ (μ.rnDeriv lam x).toReal) lam := by
  refine ⟨(μ.measurable_rnDeriv lam).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖(μ.rnDeriv lam x).toReal‖ₑ ∂lam
      = ∫⁻ x, ENNReal.ofReal (μ.rnDeriv lam x).toReal ∂lam := by
        congr 1; ext x; rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    _ ≤ ∫⁻ x, μ.rnDeriv lam x ∂lam := lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
    _ < ∞ := Measure.lintegral_rnDeriv_lt_top μ lam

private theorem measureReal_eq_setIntegral_rnDeriv {α : Type u} [MeasurableSpace α]
    {μ lam : Measure α} [IsFiniteMeasure μ] [SigmaFinite lam]
    (hμ : μ ≪ lam) {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x in s, (μ.rnDeriv lam x).toReal ∂lam := by
  rw [integral_toReal (μ.measurable_rnDeriv lam).aemeasurable.restrict
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top μ lam)),
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ lam hμ]; rfl

private theorem isHahnDecomposition_rnDeriv_le {α : Type u} [MeasurableSpace α]
    {μ ν lam : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    IsHahnDecomposition μ ν {x | (μ.rnDeriv lam x).toReal ≤ (ν.rnDeriv lam x).toReal} := by
  set p : α → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  set S : Set α := {x | p x ≤ q x}
  have hS : MeasurableSet S := measurableSet_le
    (μ.measurable_rnDeriv lam).ennreal_toReal (ν.measurable_rnDeriv lam).ennreal_toReal
  have hmono : ∀ (m₁ m₂ : Measure α) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] (A : Set α),
      m₁ ≪ lam → m₂ ≪ lam → MeasurableSet A →
      (∀ x ∈ A, (m₁.rnDeriv lam x).toReal ≤ (m₂.rnDeriv lam x).toReal) →
      m₁.restrict A ≤ m₂.restrict A := fun m₁ m₂ _ _ A hm₁ hm₂ hA hle ↦
    Measure.le_iff.mpr fun t ht ↦ by
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← ENNReal.ofReal_toReal (measure_ne_top m₁ _),
        ← ENNReal.ofReal_toReal (measure_ne_top m₂ _)]
      apply ENNReal.ofReal_le_ofReal
      change m₁.real (t ∩ A) ≤ m₂.real (t ∩ A)
      rw [measureReal_eq_setIntegral_rnDeriv hm₁ (ht.inter hA),
        measureReal_eq_setIntegral_rnDeriv hm₂ (ht.inter hA)]
      exact setIntegral_mono_on integrable_rnDeriv_toReal_of_isFinite.integrableOn
        integrable_rnDeriv_toReal_of_isFinite.integrableOn (ht.inter hA) fun x hx ↦ hle x hx.2
  exact ⟨hS, hmono μ ν S hμ hν hS fun _ hx ↦ hx,
    hmono ν μ Sᶜ hν hμ hS.compl fun _ hx ↦ le_of_lt (not_le.mp hx)⟩

/-- Scheffé's `L¹`-to-total-variation identity: for finite measures `μ, ν ≪ lam` with `lam`
sigma-finite, `tvDist μ ν` equals the `L¹(lam)` distance between their Radon-Nikodym densities. -/
theorem scheffe_tvDist_eq_integral_abs {α : Type u} [MeasurableSpace α]
    {μ ν lam : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    tvDist μ ν = ∫ x, |(μ.rnDeriv lam x).toReal - (ν.rnDeriv lam x).toReal| ∂lam := by
  set p : α → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  set S : Set α := {x | p x ≤ q x}
  have hHahn := isHahnDecomposition_rnDeriv_le hμ hν
  have hS : MeasurableSet S := hHahn.measurableSet
  have hp : Integrable p lam := integrable_rnDeriv_toReal_of_isFinite
  have hq : Integrable q lam := integrable_rnDeriv_toReal_of_isFinite
  rw [hHahn.tvDist_eq, measureReal_eq_setIntegral_rnDeriv hν hS,
    measureReal_eq_setIntegral_rnDeriv hμ hS, measureReal_eq_setIntegral_rnDeriv hμ hS.compl,
    measureReal_eq_setIntegral_rnDeriv hν hS.compl,
    ← integral_sub hq.integrableOn hp.integrableOn,
    ← integral_sub hp.integrableOn hq.integrableOn,
    setIntegral_congr_fun hS (g := fun x ↦ |p x - q x|)
      (fun _ hx ↦ by dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]),
    setIntegral_congr_fun hS.compl (g := fun x ↦ |p x - q x|)
      (fun _ hx ↦ by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (not_le.mp hx)))]),
    integral_add_compl hS (show Integrable (fun x ↦ |p x - q x|) lam from (hp.sub hq).abs)]

/-- Scheffé's variational identity for probability measures: `|P(s) - Q(s)|` is bounded above by
half the `L¹` distance between Radon-Nikodym densities, and this supremum is attained. -/
theorem scheffe_prob_tvDist_sup_eq_half_integral {α : Type u} [MeasurableSpace α]
    {P Q lam : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite lam]
    (hP : P ≪ lam) (hQ : Q ≪ lam) :
    (∀ s, MeasurableSet s →
      |P.real s - Q.real s| ≤
        (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv lam x).toReal - (Q.rnDeriv lam x).toReal| ∂lam) ∧
    ∃ s, MeasurableSet s ∧
      |P.real s - Q.real s| =
        (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv lam x).toReal - (Q.rnDeriv lam x).toReal| ∂lam := by
  set p : α → ℝ := fun x ↦ (P.rnDeriv lam x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv lam x).toReal
  have hp : Integrable p lam := integrable_rnDeriv_toReal_of_isFinite
  have hq : Integrable q lam := integrable_rnDeriv_toReal_of_isFinite
  have habs_int : Integrable (fun x ↦ |p x - q x|) lam := (hp.sub hq).abs
  have hcompl_eq : ∀ s, MeasurableSet s → P.real sᶜ - Q.real sᶜ = -(P.real s - Q.real s) := by
    intro s hs
    have hPc : P.real s + P.real sᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := P) hs
    have hQc : Q.real s + Q.real sᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := Q) hs
    linarith
  have hle_set : ∀ s, MeasurableSet s → |P.real s - Q.real s| ≤ ∫ x in s, |p x - q x| ∂lam :=
    fun s hs ↦ by
      rw [measureReal_eq_setIntegral_rnDeriv hP hs, measureReal_eq_setIntegral_rnDeriv hQ hs,
        ← integral_sub hp.integrableOn hq.integrableOn]
      exact abs_integral_le_integral_abs
  constructor
  · intro s hs
    have hle2 : |P.real s - Q.real s| ≤ ∫ x in sᶜ, |p x - q x| ∂lam := by
      rw [← abs_neg, ← hcompl_eq s hs]; exact hle_set sᶜ hs.compl
    linarith [hle_set s hs, integral_add_compl hs habs_int]
  · set S : Set α := {x | p x ≤ q x}
    have hHahn := isHahnDecomposition_rnDeriv_le hP hQ
    have hS : MeasurableSet S := hHahn.measurableSet
    refine ⟨S, hS, ?_⟩
    have hQP_nonneg : 0 ≤ Q.real S - P.real S := by
      rw [measureReal_eq_setIntegral_rnDeriv hQ hS, measureReal_eq_setIntegral_rnDeriv hP hS,
        ← integral_sub hq.integrableOn hp.integrableOn]
      exact setIntegral_nonneg hS fun _ hx ↦ sub_nonneg.mpr hx
    have habs : |P.real S - Q.real S| = Q.real S - P.real S := by
      rw [abs_sub_comm, abs_of_nonneg hQP_nonneg]
    linarith [hcompl_eq S hS, scheffe_tvDist_eq_integral_abs hP hQ, hHahn.tvDist_eq]

/-- Scheffé's convergence lemma: if nonnegative integrable functions `f n` converge a.e. to `g`
and their integrals converge to `∫ g`, then `f n → g` in `L¹`. -/
theorem scheffe_tendsto_integral_abs_zero {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hf_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (h_int : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x :=
    ((ae_all_iff.mpr hf_nonneg).and h_tendsto).mono fun _ ⟨hx, htx⟩ ↦ ge_of_tendsto' htx hx
  let h : ℕ → α → ℝ := fun n x ↦ max (g x - f n x) 0
  have hh_meas : ∀ n, AEStronglyMeasurable (h n) μ := fun n ↦
    ((hg_int.aestronglyMeasurable.sub (hf_int n).aestronglyMeasurable).sup
      aestronglyMeasurable_const)
  have hh_bound : ∀ n, ∀ᵐ x ∂μ, ‖h n x‖ ≤ g x := fun n ↦ by
    filter_upwards [hf_nonneg n, hg_nonneg] with x hfn hgx
    rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) hgx
  have hh_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 0) :=
    h_tendsto.mono fun x htx ↦ by
      have hsub : Tendsto (fun n ↦ g x - f n x) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := g x)).sub htx
      simpa [h] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hh_int_lim : Tendsto (fun n ↦ ∫ x, h n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence g hh_meas hg_int hh_bound hh_lim
  have hdecomp : ∀ n, ∫ x, |f n x - g x| ∂μ =
      (∫ x, f n x ∂μ - ∫ x, g x ∂μ) + 2 * ∫ x, h n x ∂μ := fun n ↦ by
    have hpt : ∀ x, |f n x - g x| = (f n x - g x) + 2 * h n x := fun x ↦ by
      dsimp [h]
      rcases le_total (f n x) (g x) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    simp_rw [hpt]
    rw [integral_add (show Integrable (fun x ↦ f n x - g x) μ from (hf_int n).sub hg_int)
        ((hg_int.mono' (hh_meas n) (hh_bound n)).const_mul 2),
      integral_sub (hf_int n) hg_int, integral_const_mul]
  simp_rw [hdecomp]
  simpa using (show Tendsto (fun n ↦ ∫ x, f n x ∂μ - ∫ x, g x ∂μ) atTop (𝓝 0) by
    simpa using h_int.sub (tendsto_const_nhds (x := ∫ x, g x ∂μ))).add (hh_int_lim.const_mul 2)

/-- Scheffé's convergence lemma under constant integral `∫ f n = ∫ g`. -/
theorem scheffe_tendsto_integral_abs_zero_of_eq {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hf_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (h_eq : ∀ n, ∫ x, f n x ∂μ = ∫ x, g x ∂μ) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) :=
  scheffe_tendsto_integral_abs_zero hf_int hg_int hf_nonneg h_tendsto
    (by simp_rw [h_eq]; exact tendsto_const_nhds)

/-! ### Section 3: Hellinger Affinity, Tensorization, and Data Processing -/

/-- Cauchy-Schwarz upper bound on `InformationTheory.hellingerAffinity` for finite measures. -/
theorem hellingerAffinity_le_sqrt_mul {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.hellingerAffinity μ ν ≤ Real.sqrt (μ.real Set.univ * ν.real Set.univ) := by
  have h1 : ENNReal.ofReal (InformationTheory.hellingerAffinity μ ν) ≤
      μ Set.univ ^ (1 / 2 : ℝ) * ν Set.univ ^ (1 / 2 : ℝ) := by
    rw [← InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
      InformationTheory.ehellingerAffinity_def]
    have h := InformationTheory.hellingerIntegral_le_rpow_mul_rpow (μ := μ) (ν := ν) (α := 1 / 2)
      (by norm_num) (by norm_num)
    norm_num at h; exact h
  refine (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp (h1.trans_eq ?_)
  rw [Real.sqrt_mul measureReal_nonneg, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1 <;> rw [Real.sqrt_eq_rpow, Measure.real,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Two finite measures are mutually singular if and only if their Hellinger affinity is zero. -/
theorem mutuallySingular_iff_hellingerAffinity_eq_zero {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ ⟂ₘ ν ↔ InformationTheory.hellingerAffinity μ ν = 0 := by
  have h := InformationTheory.hellingerIntegral_eq_zero_iff (μ := μ) (ν := ν) (α := 1 / 2)
    (by norm_num) (by norm_num)
  rw [← InformationTheory.ehellingerAffinity_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.ofReal_eq_zero] at h
  exact ⟨fun hmut ↦ le_antisymm (h.mpr hmut) (InformationTheory.hellingerAffinity_nonneg μ ν),
    fun h0 ↦ h.mp (le_of_eq h0)⟩

/-- Two probability measures are equal if and only if their Hellinger affinity is `1`. -/
theorem eq_iff_hellingerAffinity_eq_one {α : Type u} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    P = Q ↔ InformationTheory.hellingerAffinity P Q = 1 := by
  rw [← InformationTheory.hellingerSq_eq_zero_iff (μ := P) (ν := Q),
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q]
  constructor <;> intro h <;> linarith

/-- Tensorization of Hellinger affinity for binary products of finite measures. -/
theorem hellingerAffinity_prod_eq_mul {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    InformationTheory.hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      InformationTheory.hellingerAffinity μ₁ ν₁ * InformationTheory.hellingerAffinity μ₂ ν₂ := by
  have h := InformationTheory.hellingerIntegral_prod_of_le_one
    (μ₁ := μ₁) (ν₁ := ν₁) (μ₂ := μ₂) (ν₂ := ν₂) (α := 1 / 2) (by norm_num) (by norm_num)
  simp only [← InformationTheory.ehellingerAffinity_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  rw [← ENNReal.ofReal_mul (InformationTheory.hellingerAffinity_nonneg μ₁ ν₁)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (InformationTheory.hellingerAffinity_nonneg _ _)
    (mul_nonneg (InformationTheory.hellingerAffinity_nonneg _ _)
      (InformationTheory.hellingerAffinity_nonneg _ _))).mp h

/-- Data-processing monotonicity for Hellinger affinity under measurable pushforwards. -/
theorem hellingerAffinity_le_map {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β} (hf : Measurable f) :
    InformationTheory.hellingerAffinity μ ν ≤
      InformationTheory.hellingerAffinity (μ.map f) (ν.map f) := by
  have h := InformationTheory.hellingerIntegral_le_map (μ := μ) (ν := ν) (g := f) (α := 1 / 2)
    (by norm_num) (by norm_num) hf
  simp only [← InformationTheory.ehellingerAffinity_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  exact (ENNReal.ofReal_le_ofReal_iff (InformationTheory.hellingerAffinity_nonneg _ _)).mp h

private theorem hellingerAffinity_map_measurableEquiv {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.hellingerAffinity (μ.map e) (ν.map e) =
      InformationTheory.hellingerAffinity μ ν := by
  refine le_antisymm ?_ (hellingerAffinity_le_map μ ν e.measurable)
  have h := hellingerAffinity_le_map (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h; simpa using h

/-- Tensorization of Hellinger affinity for finite products of finite measures. -/
theorem hellingerAffinity_pi_eq_prod {ι : Type u} [Fintype ι]
    {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (P Q : (i : ι) → Measure (X i))
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] :
    InformationTheory.hellingerAffinity (Measure.pi P) (Measure.pi Q) =
      ∏ i, InformationTheory.hellingerAffinity (P i) (Q i) := by
  refine Fintype.induction_empty_option
    (P := fun (ι : Type u) _ ↦ ∀ {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
      (P Q : (i : ι) → Measure (X i)) [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)],
      InformationTheory.hellingerAffinity (Measure.pi P) (Measure.pi Q) =
        ∏ i, InformationTheory.hellingerAffinity (P i) (Q i))
    ?_ ?_ ?_ ι P Q
  · intro α β _ e ih X _ P Q _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let ePi : (∀ i, X (e i)) ≃ᵐ (∀ j, X j) := MeasurableEquiv.piCongrLeft X e
    rw [← Measure.pi_map_piCongrLeft e P, ← Measure.pi_map_piCongrLeft e Q,
      hellingerAffinity_map_measurableEquiv _ _ ePi, ih (fun i ↦ P (e i)) (fun i ↦ Q (e i))]
    exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
  · intro X _ P Q _ _
    have hPQ : Measure.pi P = Measure.pi Q := by
      ext s _
      by_cases hne : s.Nonempty
      · obtain ⟨y, hy⟩ := hne
        simp [Set.eq_univ_of_forall fun x ↦ by rwa [show x = y from funext fun i ↦ PEmpty.elim i]]
      · simp [Set.not_nonempty_iff_eq_empty.mp hne]
    rw [hPQ, InformationTheory.hellingerAffinity_self]; simp [Measure.real]
  · intro α _ ih X _ P Q _ _
    let eOpt := MeasurableEquiv.piOptionEquivProd X
    have hmap : ∀ (M : (i : Option α) → Measure (X i)) [∀ i, IsFiniteMeasure (M i)],
        (Measure.pi M).map eOpt = (Measure.pi fun i ↦ M (some i)).prod (M none) := fun M _ ↦ by
      rw [← Measure.pi_map_piOptionEquivProd M,
        Measure.map_map eOpt.measurable eOpt.symm.measurable]; simp
    rw [← hellingerAffinity_map_measurableEquiv (Measure.pi P) (Measure.pi Q) eOpt, hmap P,
      hmap Q, hellingerAffinity_prod_eq_mul, ih (fun i ↦ P (some i)) (fun i ↦ Q (some i)),
      mul_comm, Fintype.prod_option]

/-! ### Section 4: Infinite Products in `[0, 1]` and `L²` Kakutani Theory -/

private theorem hasProd_ciInf_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    HasProd a (⨅ s : Finset ℕ, ∏ n ∈ s, a n) := by
  have hle1 : ∀ s : Finset ℕ, ∏ n ∈ s, a n ≤ 1 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk]
      have hnn : 0 ≤ ∏ n ∈ s, a n := Finset.prod_nonneg fun n _ ↦ (ha n).1
      nlinarith [(ha k).1, (ha k).2]
  have hanti : Antitone (fun s : Finset ℕ ↦ ∏ n ∈ s, a n) := fun s t hst ↦ by
    dsimp only; rw [← Finset.prod_sdiff hst]
    have h1 : 0 ≤ ∏ n ∈ s, a n := Finset.prod_nonneg fun n _ ↦ (ha n).1
    nlinarith [hle1 (t \ s)]
  set L : ℝ := ⨅ s : Finset ℕ, ∏ n ∈ s, a n
  have hbdd : BddBelow (Set.range fun s : Finset ℕ ↦ ∏ n ∈ s, a n) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun n _ ↦ (ha n).1⟩
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset ℕ, ∏ n ∈ s₀, a n < L + ε := by
    by_contra h; push Not at h; linarith [le_ciInf h]
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hge : L ≤ ∏ n ∈ s, a n := ciInf_le hbdd s
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith [hanti hs]

private theorem tendsto_finset_range_prod_tprod {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, a n) atTop (𝓝 (∏' n, a n)) := by
  have hhas : HasProd a (∏' n, a n) := (hasProd_ciInf_of_mem_Icc ha).multipliable.hasProd
  rw [HasProd, SummationFilter.unconditional_filter] at hhas
  exact hhas.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun N hN x hx ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hN)⟩)

private theorem tprod_nonneg_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    0 ≤ ∏' n, a n :=
  ge_of_tendsto' (tendsto_finset_range_prod_tprod ha) fun _ ↦
    Finset.prod_nonneg fun n _ ↦ (ha n).1

private theorem tprod_le_tprod_of_mem_Icc {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1) (hle : ∀ n, a n ≤ b n) :
    ∏' n, a n ≤ ∏' n, b n := by
  refine le_of_tendsto_of_tendsto' (tendsto_finset_range_prod_tprod ha)
    (tendsto_finset_range_prod_tprod hb) fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hle N) (ha N).1 (Finset.prod_nonneg fun n _ ↦ (hb n).1)

private theorem tprod_le_finset_range_prod {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (N : ℕ) :
    ∏' n, a n ≤ ∏ n ∈ Finset.range N, a n := by
  rw [(hasProd_ciInf_of_mem_Icc ha).tprod_eq]
  exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun n _ ↦ (ha n).1⟩
    (Finset.range N)

/-- The sequence of coordinate Hellinger affinities of two sequences of probability measures is
always multipliable. -/
theorem multipliable_hellingerAffinity {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    Multipliable (fun n ↦ InformationTheory.hellingerAffinity (P n) (Q n)) :=
  (hasProd_ciInf_of_mem_Icc fun n ↦
    ⟨InformationTheory.hellingerAffinity_nonneg (P n) (Q n),
      InformationTheory.hellingerAffinity_le_one (P n) (Q n)⟩).multipliable

private theorem integrable_and_integral_finset_range_prod_infinitePi
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (R : (n : ℕ) → Measure (X n)) [∀ n, IsProbabilityMeasure (R n)]
    (f : (n : ℕ) → X n → ℝ) :
    ∀ N : ℕ, (∀ n < N, Integrable (f n) (R n)) →
      Integrable (fun ω : Π n, X n ↦ ∏ n ∈ Finset.range N, f n (ω n)) (Measure.infinitePi R) ∧
      ∫ ω : Π n, X n, (∏ n ∈ Finset.range N, f n (ω n)) ∂(Measure.infinitePi R) =
        ∏ n ∈ Finset.range N, ∫ x, f n x ∂(R n) := fun N ↦ by
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hf
    obtain ⟨hIntN, hEqN⟩ := ih fun n hn ↦ hf n (Nat.lt_succ_of_lt hn)
    have hfN : Integrable (f N) (R N) := hf N (Nat.lt_succ_self N)
    let S : Set ℕ := {n | n < N}; let T : Set ℕ := {N}
    have hST : Disjoint S T := Set.disjoint_left.mpr fun _ hS hT ↦ Nat.ne_of_lt hS hT
    let φ₁ : (Π i : S, X i) → ℝ := fun y ↦ ∏ n : Fin N, f n.1 (y ⟨n.1, n.2⟩)
    let φ₂ : (Π i : T, X i) → ℝ := fun z ↦ f N (z ⟨N, rfl⟩)
    have hφ₁_comp : ∀ ω : Π n, X n, φ₁ (S.domRestrict ω) = ∏ n ∈ Finset.range N, f n (ω n) :=
      fun _ ↦ by simp only [φ₁, Set.domRestrict_apply, Finset.prod_range]
    have hmapS := Measure.infinitePi_map_restrict' R (I := S)
    have hS_meas : Measurable (S.domRestrict (π := X)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hT_meas : Measurable (T.domRestrict (π := X)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hφ₁_int : Integrable φ₁ (Measure.infinitePi fun i : S ↦ R i) := by
      rw [← hmapS]
      refine (integrable_map_measure ?_ hS_meas.aemeasurable).mpr
        (by simpa [Function.comp_def, hφ₁_comp] using hIntN)
      rw [hmapS]
      exact (Finset.aestronglyMeasurable_prod (Finset.univ : Finset (Fin N))
        (f := fun (i : Fin N) (y : Π j : S, X j) ↦ f i.1 (y ⟨i.1, i.2⟩))
        (μ := Measure.infinitePi fun i : S ↦ R i) fun i _ ↦
          (hf i.1 (Nat.lt_succ_of_lt i.2)).aestronglyMeasurable.comp_quasiMeasurePreserving
            (⟨measurable_pi_apply _,
              Measure.infinitePi_map_eval (μ := fun j : S ↦ R j) ⟨i.1, i.2⟩⟩ :
              MeasurePreserving _ _ _).quasiMeasurePreserving).congr
        (ae_of_all _ fun y ↦ by simp [φ₁, Finset.prod_apply])
    have hφ₂_int : Integrable φ₂ (Measure.infinitePi fun i : T ↦ R i) :=
      MeasurePreserving.integrable_comp_of_integrable
        ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (μ := fun j : T ↦ R j) ⟨N, rfl⟩⟩ hfN
    have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict R hST
    have hpair_meas : Measurable (fun ω : Π n, X n ↦ (S.domRestrict ω, T.domRestrict ω)) :=
      hS_meas.prodMk hT_meas
    have hmul_int := hφ₁_int.mul_prod hφ₂_int
    have hprod_eq : (fun ω : Π n, X n ↦ ∏ n ∈ Finset.range (N + 1), f n (ω n)) =
        (fun p : (Π i : S, X i) × (Π i : T, X i) ↦ φ₁ p.1 * φ₂ p.2) ∘
          (fun ω ↦ (S.domRestrict ω, T.domRestrict ω)) := by
      ext ω; simp only [Function.comp_apply, Finset.prod_range_succ, hφ₁_comp, φ₂,
        Set.domRestrict_apply]
    rw [hprod_eq]
    refine ⟨(integrable_map_measure (by rw [hpair]; exact hmul_int.aestronglyMeasurable)
      hpair_meas.aemeasurable).mp (by rw [hpair]; exact hmul_int), ?_⟩
    have hint_pair : ∫ ω, φ₁ (S.domRestrict ω) * φ₂ (T.domRestrict ω) ∂(Measure.infinitePi R) =
        ∫ p, φ₁ p.1 * φ₂ p.2 ∂((Measure.infinitePi fun i : S ↦ R i).prod
          (Measure.infinitePi fun i : T ↦ R i)) := by
      rw [← hpair]
      exact (integral_map hpair_meas.aemeasurable
        (by rw [hpair]; exact hmul_int.aestronglyMeasurable)).symm
    have hI1 : ∫ y, φ₁ y ∂(Measure.infinitePi fun i : S ↦ R i) =
        ∫ ω, (∏ n ∈ Finset.range N, f n (ω n)) ∂(Measure.infinitePi R) := by
      rw [← hmapS, integral_map hS_meas.aemeasurable
        (by rw [hmapS]; exact hφ₁_int.aestronglyMeasurable)]
      simp_rw [hφ₁_comp]
    have hI2 : ∫ z, φ₂ z ∂(Measure.infinitePi fun i : T ↦ R i) = ∫ x, f N x ∂(R N) := by
      have hev := Measure.infinitePi_map_eval (μ := fun j : T ↦ R j) (⟨N, rfl⟩ : T)
      rw [← hev, integral_map (measurable_pi_apply _).aemeasurable
        (by rw [hev]; exact hfN.aestronglyMeasurable)]
    rw [Function.comp_def, hint_pair, integral_prod_mul, Finset.prod_range_succ, hI1, hI2, hEqN]

private theorem memLp_sqrt_rnDeriv {α : Type u} [MeasurableSpace α]
    (P R : Measure α) [IsFiniteMeasure P] :
    MemLp (fun x ↦ Real.sqrt ((P.rnDeriv R x).toReal)) 2 R :=
  (memLp_two_iff_integrable_sq
    (P.measurable_rnDeriv R).ennreal_toReal.sqrt.aestronglyMeasurable).mpr
    (by simpa [Real.sq_sqrt ENNReal.toReal_nonneg] using
      (integrable_rnDeriv_toReal_of_isFinite (μ := P) (lam := R)))

private theorem l2_norm_sq_eq_integral {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem l2_integral_abs_mul_le {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) : ∫ x, |u x| * |v x| ∂μ ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (fun x ↦ |u x|) 2 μ := (Lp.memLp u).norm
  have hv : MemLp (fun x ↦ |v x|) 2 μ := (Lp.memLp v).norm
  have hcs := abs_real_inner_le_norm (hu.toLp _) (hv.toLp _)
  have hin : ⟪hu.toLp _, hv.toLp _⟫ = ∫ x, |u x| * |v x| ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hu.coeFn_toLp.and hv.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by
      simp [h1, h2, mul_comm])
  have hnorm : ∀ (w : Lp ℝ 2 μ) (hw : MemLp (fun x ↦ |w x|) 2 μ), ‖hw.toLp _‖ = ‖w‖ := fun w hw ↦ by
    have hsq : ‖hw.toLp _‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      exact integral_congr_ae (hw.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq_abs])
    nlinarith [norm_nonneg (hw.toLp _), norm_nonneg w]
  rw [hin, hnorm u hu, hnorm v hv, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hcs
  exact hcs

private theorem memLp_sqrtProd {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P R : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (R n)] (N : ℕ) :
    MemLp (fun ω : Π n, X n ↦
      ∏ n ∈ Finset.range N, Real.sqrt (((P n).rnDeriv (R n) (ω n)).toReal))
      2 (Measure.infinitePi R) := by
  have hmeas : Measurable (fun ω : Π n, X n ↦
      ∏ n ∈ Finset.range N, Real.sqrt (((P n).rnDeriv (R n) (ω n)).toReal)) :=
    Finset.measurable_prod (Finset.range N) fun n _ ↦
      ((P n).measurable_rnDeriv (R n)).ennreal_toReal.sqrt.comp (measurable_pi_apply n)
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
  have hsq : (fun ω : Π n, X n ↦
      (∏ n ∈ Finset.range N, Real.sqrt (((P n).rnDeriv (R n) (ω n)).toReal)) ^ 2) =
      fun ω ↦ ∏ n ∈ Finset.range N, ((P n).rnDeriv (R n) (ω n)).toReal := funext fun ω ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
  rw [hsq]
  exact (integrable_and_integral_finset_range_prod_infinitePi R
    (fun n x ↦ ((P n).rnDeriv (R n) x).toReal) N
    (fun n _ ↦ integrable_rnDeriv_toReal_of_isFinite)).1

private noncomputable def sqrtProdLp {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P R : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (R n)]
    (N : ℕ) : Lp ℝ 2 (Measure.infinitePi R) :=
  (memLp_sqrtProd P R N).toLp _

private theorem kakutani_L2_density_of_ac
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P R : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (R n)]
    (hac : ∀ n, P n ≪ R n)
    (hpos : 0 < ∏' n, InformationTheory.hellingerAffinity (P n) (R n)) :
    ∃ Y : Lp ℝ 2 (Measure.infinitePi R),
      (0 ≤ᵐ[Measure.infinitePi R] Y) ∧
      Measure.infinitePi P =
        (Measure.infinitePi R).withDensity (fun ω ↦ ENNReal.ofReal ((Y ω) ^ 2)) ∧
      Tendsto (sqrtProdLp P R) atTop (𝓝 Y) := by
  let ℝinf : Measure (Π n, X n) := Measure.infinitePi R
  let g : (n : ℕ) → X n → ℝ := fun n x ↦ Real.sqrt (((P n).rnDeriv (R n) x).toReal)
  let ρ : ℕ → ℝ := fun n ↦ InformationTheory.hellingerAffinity (P n) (R n)
  have hρ_Icc : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 := fun n ↦
    ⟨InformationTheory.hellingerAffinity_nonneg _ _, InformationTheory.hellingerAffinity_le_one _ _⟩
  have hg_sq : ∀ n x, (g n x) ^ 2 = ((P n).rnDeriv (R n) x).toReal := fun _ _ ↦
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hg_sq_int : ∀ n, Integrable (fun x ↦ (g n x) ^ 2) (R n) := fun n ↦ by
    simp_rw [hg_sq]; exact integrable_rnDeriv_toReal_of_isFinite
  have hg_sq_integral : ∀ n, ∫ x, (g n x) ^ 2 ∂(R n) = 1 := fun n ↦ by
    simp_rw [hg_sq]
    simpa using (measureReal_eq_setIntegral_rnDeriv (hac n) MeasurableSet.univ).symm
  have hg_int : ∀ n, Integrable (g n) (R n) := fun n ↦
    (memLp_sqrt_rnDeriv (P n) (R n)).integrable one_le_two
  have hg_integral : ∀ n, ∫ x, g n x ∂(R n) = ρ n := fun n ↦
    (integral_congr_ae ((Measure.rnDeriv_self (R n)).mono fun _ hx ↦ by simp [g, hx])).trans
      (InformationTheory.hellingerAffinity_eq_integral_of_ac
        (hac n) Measure.AbsolutelyContinuous.rfl).symm
  let Yf : ℕ → (Π n, X n) → ℝ := fun N ω ↦ ∏ n ∈ Finset.range N, g n (ω n)
  let Ylp : ℕ → Lp ℝ 2 ℝinf := sqrtProdLp P R
  have hYlp_ae : ∀ N, (Ylp N : (Π n, X n) → ℝ) =ᵐ[ℝinf] Yf N := fun N ↦
    (memLp_sqrtProd P R N).coeFn_toLp
  have hYf_sq_int : ∀ N, Integrable (fun ω ↦ (Yf N ω) ^ 2) ℝinf := fun N ↦
    (memLp_two_iff_integrable_sq (memLp_sqrtProd P R N).aestronglyMeasurable).mp
      (memLp_sqrtProd P R N)
  have hYf_sq_integral : ∀ N, ∫ ω, (Yf N ω) ^ 2 ∂ℝinf = 1 := fun N ↦ by
    rw [show (fun ω ↦ (Yf N ω) ^ 2) = fun ω ↦ ∏ n ∈ Finset.range N, (g n (ω n)) ^ 2 from
      funext fun ω ↦ (Finset.prod_pow (Finset.range N) 2 fun n ↦ g n (ω n)).symm,
      (integrable_and_integral_finset_range_prod_infinitePi R _ N fun n _ ↦ hg_sq_int n).2]
    simp [hg_sq_integral]
  have hsplit_ico : ∀ N M, N ≤ M →
      Finset.range M = Finset.range N ∪ Finset.Ico N M ∧
        Disjoint (Finset.range N) (Finset.Ico N M) := fun N M hNM ↦
    ⟨by ext n; simp; omega, Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp at h1 h2; omega⟩
  have hcross : ∀ N M, N ≤ M →
      ∫ ω, Yf N ω * Yf M ω ∂ℝinf = ∏ n ∈ Finset.Ico N M, ρ n := fun N M hNM ↦ by
    obtain ⟨hsplit, hdisj⟩ := hsplit_ico N M hNM
    let hfun : (n : ℕ) → X n → ℝ := fun n x ↦ if n < N then (g n x) ^ 2 else g n x
    have hpt : ∀ ω, Yf N ω * Yf M ω = ∏ n ∈ Finset.range M, hfun n (ω n) := fun ω ↦ by
      rw [hsplit, Finset.prod_union hdisj]
      have h1 : ∏ n ∈ Finset.range N, hfun n (ω n) = (Yf N ω) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun n hn ↦ by simp [hfun, Finset.mem_range.mp hn]
      have h2 : ∏ n ∈ Finset.Ico N M, hfun n (ω n) = ∏ n ∈ Finset.Ico N M, g n (ω n) :=
        Finset.prod_congr rfl fun n hn ↦ by simp [hfun, not_lt.mpr (Finset.mem_Ico.mp hn).1]
      have h3 : Yf M ω = Yf N ω * ∏ n ∈ Finset.Ico N M, g n (ω n) := by
        dsimp [Yf]; rw [hsplit, Finset.prod_union hdisj]
      rw [h1, h2, h3]; ring
    simp_rw [hpt]
    rw [(integrable_and_integral_finset_range_prod_infinitePi R hfun M
      (fun n _ ↦ by dsimp [hfun]; split_ifs; exacts [hg_sq_int n, hg_int n])).2,
      hsplit, Finset.prod_union hdisj,
      Finset.prod_eq_one fun n hn ↦ by simp [hfun, Finset.mem_range.mp hn, hg_sq_integral],
      one_mul]
    exact Finset.prod_congr rfl fun n hn ↦ by
      simp [hfun, not_lt.mpr (Finset.mem_Ico.mp hn).1, hg_integral]
  have hnorm_sq : ∀ N M, N ≤ M →
      ‖Ylp M - Ylp N‖ ^ 2 = 2 * (1 - ∏ n ∈ Finset.Ico N M, ρ n) := fun N M hNM ↦ by
    rw [l2_norm_sq_eq_integral, integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (Ylp M) (Ylp N), hYlp_ae M, hYlp_ae N] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3])]
    have hadd_int : Integrable (fun ω ↦ (Yf M ω) ^ 2 + (Yf N ω) ^ 2) ℝinf :=
      (hYf_sq_int M).add (hYf_sq_int N)
    have hmul_int : Integrable (fun ω ↦ 2 * (Yf N ω * Yf M ω)) ℝinf :=
      ((memLp_sqrtProd P R N).integrable_mul (memLp_sqrtProd P R M)).const_mul 2
    have hexp : (fun ω ↦ (Yf M ω - Yf N ω) ^ 2) =
        fun ω ↦ ((Yf M ω) ^ 2 + (Yf N ω) ^ 2) - 2 * (Yf N ω * Yf M ω) := by ext ω; ring
    rw [hexp, integral_sub hadd_int hmul_int, integral_add (hYf_sq_int M) (hYf_sq_int N),
      integral_const_mul, hYf_sq_integral M, hYf_sq_integral N, hcross N M hNM]
    ring
  have hcauchy : CauchySeq Ylp := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    set L : ℝ := ∏' n, ρ n
    set δ : ℝ := min (L / 2) (L * ε ^ 2 / 4)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_finset_range_prod_tprod hρ_Icc)
      δ (lt_min (half_pos hpos) (by positivity))
    have hdist : ∀ a b, N₀ ≤ a → a ≤ b → dist (Ylp b) (Ylp a) < ε := fun a b ha hab ↦ by
      rw [dist_eq_norm]
      have hpa := tprod_le_finset_range_prod hρ_Icc a
      have hpb := tprod_le_finset_range_prod hρ_Icc b
      have hda : (∏ k ∈ Finset.range a, ρ k) - L < δ := by
        have := hN₀ a ha; rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpa)] at this
      obtain ⟨hsplit, hdisj⟩ := hsplit_ico a b hab
      have hpm : ∏ k ∈ Finset.range b, ρ k =
          (∏ k ∈ Finset.range a, ρ k) * ∏ k ∈ Finset.Ico a b, ρ k := by
        rw [hsplit, Finset.prod_union hdisj]
      have hdiff : 1 - ∏ k ∈ Finset.Ico a b, ρ k < ε ^ 2 / 2 := by
        have h1 : (∏ k ∈ Finset.range a, ρ k) * (1 - ∏ k ∈ Finset.Ico a b, ρ k) =
            (∏ k ∈ Finset.range a, ρ k) - (∏ k ∈ Finset.range b, ρ k) := by rw [hpm]; ring
        have h3 : δ ≤ L * ε ^ 2 / 4 := min_le_right _ _
        have h4 : (∏ k ∈ Finset.range a, ρ k) * (1 - ∏ k ∈ Finset.Ico a b, ρ k) <
            (∏ k ∈ Finset.range a, ρ k) * (ε ^ 2 / 2) := by nlinarith [sq_pos_of_pos hε]
        exact lt_of_mul_lt_mul_left h4 (le_of_lt (lt_of_lt_of_le hpos hpa))
      have hnsq : ‖Ylp b - Ylp a‖ ^ 2 < ε ^ 2 := by rw [hnorm_sq a b hab]; linarith
      nlinarith [norm_nonneg (Ylp b - Ylp a)]
    exact ⟨N₀, fun m hm n hn ↦ (le_total m n).elim (fun h ↦ by rw [dist_comm]; exact hdist m n hm h)
      (hdist n m hn)⟩
  obtain ⟨Y, hY_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hnorm_lim : Tendsto (fun N ↦ ‖Ylp N - Y‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hY_lim
  have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) ℝinf :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable Y)).mp (Lp.memLp Y)
  have hY_nonneg : 0 ≤ᵐ[ℝinf] Y := by
    have hmin_int : Integrable (fun ω ↦ (min (Y ω) 0) ^ 2) ℝinf :=
      hY_sq_int.mono' (((Lp.aestronglyMeasurable Y).inf aestronglyMeasurable_const).pow 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          rcases le_total (Y ω) 0 with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h]; simp [sq_nonneg])
    have hle : ∀ N, ∫ ω, (min (Y ω) 0) ^ 2 ∂ℝinf ≤ ‖Ylp N - Y‖ ^ 2 := fun N ↦ by
      have hcongr : ∫ ω, ((Ylp N - Y) ω) ^ 2 ∂ℝinf = ∫ ω, (Yf N ω - Y ω) ^ 2 ∂ℝinf :=
        integral_congr_ae (by
          filter_upwards [Lp.coeFn_sub (Ylp N) Y, hYlp_ae N] with ω h1 h2
          rw [h1, Pi.sub_apply, h2])
      rw [l2_norm_sq_eq_integral, hcongr]
      refine integral_mono_ae hmin_int
        ((memLp_two_iff_integrable_sq
          ((memLp_sqrtProd P R N).sub (Lp.memLp Y)).aestronglyMeasurable).mp
          ((memLp_sqrtProd P R N).sub (Lp.memLp Y))) (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      have hYf_nn : 0 ≤ Yf N ω := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      rcases le_total (Y ω) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; simp [sq_nonneg]
    have hmin_zero : ∫ ω, (min (Y ω) 0) ^ 2 ∂ℝinf = 0 :=
      le_antisymm (ge_of_tendsto' (by simpa using hnorm_lim.pow 2) hle)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hmin_int).mp hmin_zero).mono
      fun _ hω ↦ le_of_eq_of_le (sq_eq_zero_iff.mp hω).symm (min_le_left _ _)
  have hP_eq : Measure.infinitePi P = ℝinf.withDensity (fun ω ↦ ENNReal.ofReal ((Y ω) ^ 2)) := by
    symm
    refine Measure.eq_infinitePi P fun s t ht ↦ ?_
    let K : ℕ := if hne : s.Nonempty then s.max' hne + 1 else 0
    have hsK : s ⊆ Finset.range K := fun i hi ↦ by
      have hne : s.Nonempty := ⟨i, hi⟩
      rw [Finset.mem_range]; simp only [K, hne, ↓reduceDIte]
      exact Nat.lt_succ_of_le (Finset.le_max' s i hi)
    have hset_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
    have hset_eq : ∀ N, K ≤ N →
        ∫ ω in Set.pi (s : Set ℕ) t, (Yf N ω) ^ 2 ∂ℝinf = ∏ i ∈ s, (P i).real (t i) :=
          fun N hKN ↦ by
      have hsN : s ⊆ Finset.range N := hsK.trans (Finset.range_mono hKN)
      let hfun : (n : ℕ) → X n → ℝ := fun n x ↦
        if n ∈ s then (t n).indicator (fun z ↦ (g n z) ^ 2) x else (g n x) ^ 2
      have hind_eq : ∀ ω : Π n, X n,
          (Set.pi (s : Set ℕ) t).indicator (fun ω ↦ (Yf N ω) ^ 2) ω =
            ∏ n ∈ Finset.range N, hfun n (ω n) := fun ω ↦ by
        by_cases hω : ω ∈ Set.pi (s : Set ℕ) t
        · rw [Set.indicator_of_mem hω, show (Yf N ω) ^ 2 = ∏ n ∈ Finset.range N, (g n (ω n)) ^ 2
            from (Finset.prod_pow (Finset.range N) 2 fun n ↦ g n (ω n)).symm]
          exact Finset.prod_congr rfl fun n _ ↦ by
            dsimp [hfun]; split_ifs with hns
            · exact (Set.indicator_of_mem (hω n hns) (fun z ↦ (g n z) ^ 2)).symm
            · rfl
        · rw [Set.indicator_of_notMem hω]
          simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hω
          obtain ⟨i₀, hi₀s, hi₀t⟩ := hω
          exact (Finset.prod_eq_zero (hsN hi₀s)
            (by simp [hfun, hi₀s, Set.indicator_of_notMem hi₀t])).symm
      rw [← integral_indicator hset_meas]; simp_rw [hind_eq]
      rw [(integrable_and_integral_finset_range_prod_infinitePi R hfun N (fun n _ ↦ by
        dsimp [hfun]; split_ifs; exacts [(hg_sq_int n).indicator (ht n), hg_sq_int n])).2,
        ← Finset.prod_sdiff hsN,
        Finset.prod_eq_one fun n hn ↦ by simp [hfun, (Finset.mem_sdiff.mp hn).2, hg_sq_integral],
        one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [hfun, hi, ↓reduceIte, integral_indicator (ht i)]; simp_rw [hg_sq]
      exact (measureReal_eq_setIntegral_rnDeriv (hac i) (ht i)).symm
    have hYlp_norm : ∀ N, ‖Ylp N‖ = 1 := fun N ↦ by
      have hsq : ‖Ylp N‖ ^ 2 = 1 := by
        rw [l2_norm_sq_eq_integral,
          integral_congr_ae ((hYlp_ae N).mono fun _ hω ↦ by rw [hω]), hYf_sq_integral N]
      nlinarith [norm_nonneg (Ylp N)]
    have hL1_lim : Tendsto (fun N ↦ ∫ ω in Set.pi (s : Set ℕ) t, (Yf N ω) ^ 2 ∂ℝinf)
        atTop (𝓝 (∫ ω in Set.pi (s : Set ℕ) t, (Y ω) ^ 2 ∂ℝinf)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
          (by simpa using hnorm_lim.mul_const (1 + ‖Y‖) :
            Tendsto (fun N ↦ ‖Ylp N - Y‖ * (1 + ‖Y‖)) atTop (𝓝 0)) ε hε
        refine ⟨N₀, fun N hN ↦ ?_⟩
        have hbd : |∫ ω in Set.pi (s : Set ℕ) t, (Yf N ω) ^ 2 ∂ℝinf -
            ∫ ω in Set.pi (s : Set ℕ) t, (Y ω) ^ 2 ∂ℝinf| ≤ ‖Ylp N - Y‖ * (1 + ‖Y‖) := by
          rw [← integral_sub (hYf_sq_int N).integrableOn hY_sq_int.integrableOn]
          calc |∫ ω in Set.pi (s : Set ℕ) t, ((Yf N ω) ^ 2 - (Y ω) ^ 2) ∂ℝinf|
              ≤ ∫ ω in Set.pi (s : Set ℕ) t, |(Yf N ω) ^ 2 - (Y ω) ^ 2| ∂ℝinf :=
                abs_integral_le_integral_abs
            _ ≤ ∫ ω, |(Yf N ω) ^ 2 - (Y ω) ^ 2| ∂ℝinf :=
                setIntegral_le_integral ((hYf_sq_int N).sub hY_sq_int).abs
                  (ae_of_all _ fun _ ↦ abs_nonneg _)
            _ = ∫ ω, |(Ylp N - Y) ω| * |(Ylp N + Y) ω| ∂ℝinf := integral_congr_ae (by
                filter_upwards [Lp.coeFn_sub (Ylp N) Y, Lp.coeFn_add (Ylp N) Y, hYlp_ae N]
                  with ω hsub hadd hlp
                rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, hlp, ← abs_mul]; congr 1; ring)
            _ ≤ ‖Ylp N - Y‖ * ‖Ylp N + Y‖ := l2_integral_abs_mul_le _ _
            _ ≤ ‖Ylp N - Y‖ * (‖Ylp N‖ + ‖Y‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
            _ = ‖Ylp N - Y‖ * (1 + ‖Y‖) := by rw [hYlp_norm N]
        have h2 := hN₀ N hN
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))] at h2
        rw [Real.dist_eq]; exact lt_of_le_of_lt hbd h2
    rw [withDensity_apply _ hset_meas, ← ofReal_integral_eq_lintegral_ofReal hY_sq_int.integrableOn
      (ae_of_all _ fun _ ↦ sq_nonneg _),
      tendsto_nhds_unique hL1_lim (tendsto_atTop_of_eventually_const (i₀ := K) hset_eq),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (measure_ne_top (P i) (t i))
  exact ⟨Y, hY_nonneg, hP_eq, hY_lim⟩

private theorem isProbabilityMeasure_half_add {α : Type u} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (P + Q)) := ⟨by
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private theorem ac_half_add {α : Type u} [MeasurableSpace α] (P Q : Measure α) :
    P ≪ (2⁻¹ : ℝ≥0∞) • (P + Q) ∧ Q ≪ (2⁻¹ : ℝ≥0∞) • (P + Q) := by
  have h0 : ∀ s, ((2⁻¹ : ℝ≥0∞) • (P + Q)) s = 0 → P s = 0 ∧ Q s = 0 := fun s hs ↦ by
    simp only [smul_apply, add_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
      add_eq_zero] at hs
    exact hs.resolve_left (by norm_num)
  exact ⟨fun s hs ↦ (h0 s hs).1, fun s hs ↦ (h0 s hs).2⟩

private theorem hellingerAffinity_le_half_add {α : Type u} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.hellingerAffinity P Q ≤
      InformationTheory.hellingerAffinity P ((2⁻¹ : ℝ≥0∞) • (P + Q)) := by
  let R : Measure α := (2⁻¹ : ℝ≥0∞) • (P + Q)
  have hR_prob : IsProbabilityMeasure R := isProbabilityMeasure_half_add P Q
  obtain ⟨hPR, hQR⟩ := ac_half_add P Q
  have hsum : P + Q = (2 : ℝ≥0∞) • R := by
    ext s _
    simp only [R, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      one_mul]
  have hrn_sum : ∀ᵐ x ∂R, (P.rnDeriv R x).toReal + (Q.rnDeriv R x).toReal = 2 := by
    have h2 : (P + Q).rnDeriv R =ᵐ[R] fun _ ↦ (2 : ℝ≥0∞) := by
      rw [hsum]
      filter_upwards [Measure.rnDeriv_smul_left_of_ne_top R R (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
        Measure.rnDeriv_self R] with _ hx1 hx2; simp [hx1, hx2]
    filter_upwards [Measure.rnDeriv_add P Q R, h2, Measure.rnDeriv_ne_top P R,
      Measure.rnDeriv_ne_top Q R] with x h1x h2x hp hq
    have heq : P.rnDeriv R x + Q.rnDeriv R x = 2 := by simpa [Pi.add_apply] using h1x.symm.trans h2x
    rw [← ENNReal.toReal_add hp hq, heq]; norm_num
  have hsq_le : InformationTheory.hellingerSq P R ≤ InformationTheory.hellingerSq P Q := by
    rw [InformationTheory.hellingerSq_eq_integral_of_ac hPR Measure.AbsolutelyContinuous.rfl,
      InformationTheory.hellingerSq_eq_integral_of_ac hPR hQR]
    have h1 := (memLp_sqrt_rnDeriv P R).sub (memLp_sqrt_rnDeriv R R)
    have h2 := (memLp_sqrt_rnDeriv P R).sub (memLp_sqrt_rnDeriv Q R)
    refine integral_mono_ae ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mp h1)
      ((memLp_two_iff_integrable_sq h2.aestronglyMeasurable).mp h2) ?_
    filter_upwards [hrn_sum, Measure.rnDeriv_self R] with x hsumx hRx
    have hRx1 : (R.rnDeriv R x).toReal = 1 := by rw [hRx]; simp
    rw [hRx1, Real.sqrt_one]
    set a := (P.rnDeriv R x).toReal; set b := (Q.rnDeriv R x).toReal
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ENNReal.toReal_nonneg
    have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt ENNReal.toReal_nonneg
    have hsum_sqrt : Real.sqrt a + Real.sqrt b ≤ 2 := by
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have hident : (Real.sqrt a - 1) * (Real.sqrt a + 1) =
        (Real.sqrt a - Real.sqrt b) * ((Real.sqrt a + Real.sqrt b) / 2) := by nlinarith
    have hsq_id : (Real.sqrt a - 1) ^ 2 * (Real.sqrt a + 1) ^ 2 =
        (Real.sqrt a - Real.sqrt b) ^ 2 * ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by
      nlinarith [hident]
    have hfac : ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 ≤ (Real.sqrt a + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hpos1 : (0 : ℝ) < (Real.sqrt a + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg a]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity P R,
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q] at hsq_le
  linarith

/-- Factorization of Hellinger affinity for countable products of probability measures. -/
theorem hellingerAffinity_infinitePi_eq_tprod {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    InformationTheory.hellingerAffinity (Measure.infinitePi P) (Measure.infinitePi Q) =
      ∏' n : ℕ, InformationTheory.hellingerAffinity (P n) (Q n) := by
  let ρ : ℕ → ℝ := fun n ↦ InformationTheory.hellingerAffinity (P n) (Q n)
  have hρ_Icc : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 := fun n ↦
    ⟨InformationTheory.hellingerAffinity_nonneg _ _, InformationTheory.hellingerAffinity_le_one _ _⟩
  have hupper :
      InformationTheory.hellingerAffinity (Measure.infinitePi P) (Measure.infinitePi Q) ≤
        ∏' n, ρ n := by
    refine ge_of_tendsto (tendsto_finset_range_prod_tprod hρ_Icc) (Eventually.of_forall fun N ↦ ?_)
    have hmap := hellingerAffinity_le_map (Measure.infinitePi P) (Measure.infinitePi Q)
      (Finset.measurable_restrict (Finset.range N))
    rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
      hellingerAffinity_pi_eq_prod] at hmap
    exact hmap.trans_eq (Finset.prod_coe_sort (Finset.range N) ρ)
  rcases eq_or_lt_of_le (tprod_nonneg_of_mem_Icc hρ_Icc) with hzero | hpos
  · exact le_antisymm hupper
      (by rw [← hzero]; exact InformationTheory.hellingerAffinity_nonneg _ _)
  · let R : (n : ℕ) → Measure (X n) := fun n ↦ (2⁻¹ : ℝ≥0∞) • (P n + Q n)
    have hR_prob : ∀ n, IsProbabilityMeasure (R n) := fun n ↦
      isProbabilityMeasure_half_add (P n) (Q n)
    have hPR : ∀ n, P n ≪ R n := fun n ↦ (ac_half_add (P n) (Q n)).1
    have hQR : ∀ n, Q n ≪ R n := fun n ↦ (ac_half_add (P n) (Q n)).2
    have hposP : 0 < ∏' n, InformationTheory.hellingerAffinity (P n) (R n) :=
      lt_of_lt_of_le hpos (tprod_le_tprod_of_mem_Icc hρ_Icc
        (fun n ↦
          ⟨InformationTheory.hellingerAffinity_nonneg _ _,
            InformationTheory.hellingerAffinity_le_one _ _⟩)
        fun n ↦ hellingerAffinity_le_half_add (P n) (Q n))
    have hposQ : 0 < ∏' n, InformationTheory.hellingerAffinity (Q n) (R n) :=
      lt_of_lt_of_le hpos (tprod_le_tprod_of_mem_Icc hρ_Icc
        (fun n ↦
          ⟨InformationTheory.hellingerAffinity_nonneg _ _,
            InformationTheory.hellingerAffinity_le_one _ _⟩)
        fun n ↦ by
          change InformationTheory.hellingerAffinity (P n) (Q n) ≤
            InformationTheory.hellingerAffinity (Q n) (R n)
          rw [InformationTheory.hellingerAffinity_comm (P n) (Q n)]
          simpa [R, add_comm] using hellingerAffinity_le_half_add (Q n) (P n))
    obtain ⟨YP, hYP_nn, hP_wd, hYP_lim⟩ := kakutani_L2_density_of_ac P R hPR hposP
    obtain ⟨YQ, hYQ_nn, hQ_wd, hYQ_lim⟩ := kakutani_L2_density_of_ac Q R hQR hposQ
    let ℝinf : Measure (Π n, X n) := Measure.infinitePi R
    have hP_ac : Measure.infinitePi P ≪ ℝinf :=
      hP_wd ▸ withDensity_absolutelyContinuous _ _
    have hQ_ac : Measure.infinitePi Q ≪ ℝinf :=
      hQ_wd ▸ withDensity_absolutelyContinuous _ _
    have hrnP : (fun ω ↦ ENNReal.ofReal ((YP ω) ^ 2)) =ᵐ[ℝinf]
        (Measure.infinitePi P).rnDeriv ℝinf :=
      Measure.eq_rnDeriv₀ ((Lp.aestronglyMeasurable YP).pow 2).aemeasurable.ennreal_ofReal
        Measure.MutuallySingular.zero_left (by rw [zero_add]; exact hP_wd)
    have hrnQ : (fun ω ↦ ENNReal.ofReal ((YQ ω) ^ 2)) =ᵐ[ℝinf]
        (Measure.infinitePi Q).rnDeriv ℝinf :=
      Measure.eq_rnDeriv₀ ((Lp.aestronglyMeasurable YQ).pow 2).aemeasurable.ennreal_ofReal
        Measure.MutuallySingular.zero_left (by rw [zero_add]; exact hQ_wd)
    have hha_inner :
        InformationTheory.hellingerAffinity (Measure.infinitePi P) (Measure.infinitePi Q) =
          ⟪YP, YQ⟫ := by
      rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hP_ac hQ_ac, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hrnP, hrnQ, hYP_nn, hYQ_nn] with ω hPω hQω hnnP hnnQ
      rw [← hPω, ← hQω, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
        ← mul_pow, Real.sqrt_sq (mul_nonneg hnnP hnnQ)]
      simp [mul_comm]
    have hinner_N : ∀ N, ⟪sqrtProdLp P R N, sqrtProdLp Q R N⟫ = ∏ n ∈ Finset.range N, ρ n := by
      intro N
      rw [L2.inner_def]
      have hcongr : ∫ ω, ⟪sqrtProdLp P R N ω, sqrtProdLp Q R N ω⟫ ∂ℝinf =
          ∫ ω, (∏ n ∈ Finset.range N,
            Real.sqrt (((P n).rnDeriv (R n) (ω n)).toReal *
              ((Q n).rnDeriv (R n) (ω n)).toReal)) ∂ℝinf := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_sqrtProd P R N).coeFn_toLp,
          (memLp_sqrtProd Q R N).coeFn_toLp] with ω h1 h2
        dsimp only [sqrtProdLp]
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun n _ ↦ (Real.sqrt_mul ENNReal.toReal_nonneg _).symm
      rw [hcongr, (integrable_and_integral_finset_range_prod_infinitePi R _ N fun n _ ↦
        ((memLp_sqrt_rnDeriv (P n) (R n)).integrable_mul
          (memLp_sqrt_rnDeriv (Q n) (R n))).congr
          (ae_of_all _ fun _ ↦ (Real.sqrt_mul ENNReal.toReal_nonneg _).symm)).2]
      exact Finset.prod_congr rfl fun n _ ↦
        (InformationTheory.hellingerAffinity_eq_integral_of_ac (hPR n) (hQR n)).symm
    have hlim_inner : Tendsto (fun N ↦ ∏ n ∈ Finset.range N, ρ n) atTop (𝓝 ⟪YP, YQ⟫) := by
      simp_rw [← hinner_N]; exact hYP_lim.inner hYQ_lim
    rw [hha_inner]
    exact tendsto_nhds_unique hlim_inner (tendsto_finset_range_prod_tprod hρ_Icc)

/-! ### Section 5: Kakutani's Infinite-Product Dichotomy -/

/-- Kakutani's dichotomy for countable products of probability measures under coordinatewise
absolute continuity `P n ≪ Q n`: either `infinitePi P ≪ infinitePi Q` with strictly positive
Hellinger affinity product, or `infinitePi P ⟂ₘ infinitePi Q` with vanishing product; moreover
`infinitePi P ≪ infinitePi Q ↔ 0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n)`. -/
theorem kakutani_infiniteProduct_dichotomy {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hac : ∀ n, P n ≪ Q n) :
    ((Measure.infinitePi P ≪ Measure.infinitePi Q ∧
        0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n)) ∨
      (Measure.infinitePi P ⟂ₘ Measure.infinitePi Q ∧
        ∏' n, InformationTheory.hellingerAffinity (P n) (Q n) = 0)) ∧
    (Measure.infinitePi P ≪ Measure.infinitePi Q ↔
      0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n)) := by
  have hIcc : ∀ n, 0 ≤ InformationTheory.hellingerAffinity (P n) (Q n) ∧
      InformationTheory.hellingerAffinity (P n) (Q n) ≤ 1 := fun n ↦
    ⟨InformationTheory.hellingerAffinity_nonneg _ _, InformationTheory.hellingerAffinity_le_one _ _⟩
  have hiff : Measure.infinitePi P ≪ Measure.infinitePi Q ↔
      0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n) := by
    refine ⟨fun hPQ ↦ (eq_or_lt_of_le (tprod_nonneg_of_mem_Icc hIcc)).resolve_left fun h0 ↦ ?_,
      fun hpos ↦ let ⟨_, _, hwd, _⟩ := kakutani_L2_density_of_ac P Q hac hpos
        hwd ▸ withDensity_absolutelyContinuous _ _⟩
    have hmut : Measure.infinitePi P ⟂ₘ Measure.infinitePi Q :=
      (mutuallySingular_iff_hellingerAffinity_eq_zero _ _).mpr
        (by rw [hellingerAffinity_infinitePi_eq_tprod, ← h0])
    have hP0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hPQ hmut
    have h1 : (Measure.infinitePi P) Set.univ = 1 := measure_univ
    simp [hP0] at h1
  refine ⟨?_, hiff⟩
  rcases eq_or_lt_of_le (tprod_nonneg_of_mem_Icc hIcc) with hzero | hpos
  · exact Or.inr ⟨(mutuallySingular_iff_hellingerAffinity_eq_zero _ _).mpr
      (by rw [hellingerAffinity_infinitePi_eq_tprod, ← hzero]), hzero.symm⟩
  · exact Or.inl ⟨hiff.mpr hpos, hpos⟩

/-- Symmetric Kakutani dichotomy under coordinatewise mutual absolute continuity: the infinite
product measures are mutually absolutely continuous if and only if the infinite Hellinger affinity
product is strictly positive, and mutually singular otherwise. -/
theorem kakutani_infiniteProduct_equiv_dichotomy {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (heq : ∀ n, P n ≪ Q n ∧ Q n ≪ P n) :
    (((Measure.infinitePi P ≪ Measure.infinitePi Q ∧
          Measure.infinitePi Q ≪ Measure.infinitePi P) ∧
        0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n)) ∨
      (Measure.infinitePi P ⟂ₘ Measure.infinitePi Q ∧
        ∏' n, InformationTheory.hellingerAffinity (P n) (Q n) = 0)) ∧
    ((Measure.infinitePi P ≪ Measure.infinitePi Q ∧
        Measure.infinitePi Q ≪ Measure.infinitePi P) ↔
      0 < ∏' n, InformationTheory.hellingerAffinity (P n) (Q n)) := by
  have hPQ := kakutani_infiniteProduct_dichotomy P Q (fun n ↦ (heq n).1)
  have hQP := kakutani_infiniteProduct_dichotomy Q P (fun n ↦ (heq n).2)
  have hcomm : (∏' n, InformationTheory.hellingerAffinity (Q n) (P n)) =
      ∏' n, InformationTheory.hellingerAffinity (P n) (Q n) :=
    congrArg tprod (funext fun n ↦ InformationTheory.hellingerAffinity_comm (Q n) (P n))
  rw [hcomm] at hQP
  exact ⟨hPQ.1.imp (fun ⟨h1, hpos⟩ ↦ ⟨⟨h1, hQP.2.mpr hpos⟩, hpos⟩) id,
    ⟨fun h ↦ hPQ.2.mp h.1, fun h ↦ ⟨hPQ.2.mpr h, hQP.2.mpr h⟩⟩⟩

/-! ### Section 6: Non-Vacuity Witnesses -/

/-- Non-vacuous witness exercising Hahn decomposition, Jordan decomposition, total variation mass,
Scheffé's identity, and strict Hellinger affinity bounds on two distinct non-singular probability
measures on `Bool`. -/
theorem exists_nonvacuous_hahnJordanScheffe_witness :
    ∃ (P Q : Measure Bool) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (s : SignedMeasure Bool) (A : Set Bool),
      P ≠ Q ∧ s = P.toSignedMeasure - Q.toSignedMeasure ∧
      MeasurableSet A ∧ 0 ≤[A] s ∧ s ≤[Aᶜ] 0 ∧
      s.totalVariation.real Set.univ = s A - s Aᶜ ∧
      tvDist P Q =
        ∫ x, |(P.rnDeriv Measure.count x).toReal - (Q.rnDeriv Measure.count x).toReal|
          ∂Measure.count ∧
      0 < tvDist P Q ∧
      0 < InformationTheory.hellingerAffinity P Q ∧
      InformationTheory.hellingerAffinity P Q < 1 := by
  let P : Measure Bool := (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
  let Q : Measure Bool := (1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false
  have hprob : ∀ a b : ℝ≥0∞, a + b = 1 →
      IsProbabilityMeasure (a • Measure.dirac true + b • Measure.dirac false) := fun a b hab ↦
    ⟨by simp [hab]⟩
  have h34 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := hprob _ _ h34
  have hQ_prob : IsProbabilityMeasure Q := hprob _ _ (by rw [add_comm]; exact h34)
  have hPQ_ne : P ≠ Q := fun h ↦ by
    have h1 := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    simp [P, Q, Measure.real] at h1; norm_num at h1
  let s : SignedMeasure Bool := P.toSignedMeasure - Q.toSignedMeasure
  let A : Set Bool := {true}; have hA : MeasurableSet A := measurableSet_singleton true
  have hs_pos : 0 ≤[A] s := fun u hu ↦ by
    rw [VectorMeasure.restrict_apply _ hA hu, VectorMeasure.restrict_apply _ hA hu, zero_apply]
    rcases Set.subset_singleton_iff_eq.mp (Set.inter_subset_right (s := u) (t := A)) with h | h
    · simp [h]
    · rw [h]; simp [s, P, Q, Measure.toSignedMeasure_apply, Measure.real]; norm_num
  have hAc : Aᶜ = {false} := by ext b; cases b <;> simp [A]
  have hs_neg : s ≤[Aᶜ] 0 := fun u hu ↦ by
    rw [VectorMeasure.restrict_apply _ hA.compl hu, VectorMeasure.restrict_apply _ hA.compl hu,
      zero_apply, hAc]
    rcases Set.subset_singleton_iff_eq.mp (Set.inter_subset_right (s := u) (t :=
      {false})) with h | h
    · simp [h]
    · rw [h]; simp [s, P, Q, Measure.toSignedMeasure_apply, Measure.real]; norm_num
  have hcount_ac : ∀ m : Measure Bool, m ≪ Measure.count := fun m t ht ↦ by
    have hempty : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count t := by
        simpa using measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr hx)
      simp [ht] at h1
    simp [hempty]
  have hha_pos : 0 < InformationTheory.hellingerAffinity P Q :=
    lt_of_le_of_ne (InformationTheory.hellingerAffinity_nonneg P Q) fun h0 ↦ by
      obtain ⟨S, _, hPS, hQSc⟩ := (mutuallySingular_iff_hellingerAffinity_eq_zero P Q).mpr h0.symm
      by_cases ht : true ∈ S
      · have hP0 := measure_mono_null (Set.singleton_subset_iff.mpr ht) hPS; simp [P] at hP0
      · have hQ0 := measure_mono_null (Set.singleton_subset_iff.mpr ht) hQSc; simp [Q] at hQ0
  exact ⟨P, Q, hP_prob, hQ_prob, s, A, hPQ_ne, rfl, hA, hs_pos, hs_neg,
    (totalVariation_hahnJordan_normEq s hA hs_pos hs_neg).2,
    scheffe_tvDist_eq_integral_abs (hcount_ac P) (hcount_ac Q),
    lt_of_le_of_ne tvDist_nonneg fun h0 ↦ hPQ_ne ((tvDist_eq_zero_iff (μ := P) (ν :=
      Q)).mp h0.symm),
    hha_pos, lt_of_le_of_ne (InformationTheory.hellingerAffinity_le_one P Q) fun h1 ↦
      hPQ_ne ((eq_iff_hellingerAffinity_eq_one P Q).mpr h1)⟩

/-- Non-vacuous witness for Kakutani's dichotomy exhibiting both a sequence of distinct equivalent
Gaussian measures whose infinite product is mutually absolutely continuous (`0 < ∏' n, ρ n`) and
a sequence of distinct equivalent Gaussian measures whose infinite product is mutually singular
(`∏' n, ρ n = 0`). -/
theorem exists_nonvacuous_kakutani_ac_and_singular_witness :
    ∃ (P₁ Q₁ P₂ Q₂ : ℕ → Measure ℝ),
      (∀ n, IsProbabilityMeasure (P₁ n) ∧ IsProbabilityMeasure (Q₁ n) ∧
        P₁ n ≠ Q₁ n ∧ P₁ n ≪ Q₁ n ∧ Q₁ n ≪ P₁ n) ∧
      (∀ n, IsProbabilityMeasure (P₂ n) ∧ IsProbabilityMeasure (Q₂ n) ∧
        P₂ n ≠ Q₂ n ∧ P₂ n ≪ Q₂ n ∧ Q₂ n ≪ P₂ n) ∧
      0 < ∏' n, InformationTheory.hellingerAffinity (P₁ n) (Q₁ n) ∧
      Measure.infinitePi P₁ ≪ Measure.infinitePi Q₁ ∧
      Measure.infinitePi Q₁ ≪ Measure.infinitePi P₁ ∧
      ∏' n, InformationTheory.hellingerAffinity (P₂ n) (Q₂ n) = 0 ∧
      Measure.infinitePi P₂ ⟂ₘ Measure.infinitePi Q₂ := by
  let P₁ : ℕ → Measure ℝ := fun n ↦ ProbabilityTheory.gaussianReal ((1 / 2 : ℝ) ^ n) 1
  let Q₁ : ℕ → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  let P₂ : ℕ → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 1 1
  have h1_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hha_g : ∀ m : ℝ, InformationTheory.hellingerAffinity (ProbabilityTheory.gaussianReal m 1)
      (ProbabilityTheory.gaussianReal 0 1) = Real.exp (-(m ^ 2 / 8)) := fun m ↦ by
    have h := InformationTheory.UnifiedDiv.hellingerAffinity_gaussianReal_same_var m 0 h1_ne
    rw [InformationTheory.UnifiedDiv.hellingerAffinity_def] at h
    exact h.trans (congrArg Real.exp (by simp))
  have hne_g : ∀ m : ℝ, m ≠ 0 → ProbabilityTheory.gaussianReal m 1 ≠
      ProbabilityTheory.gaussianReal 0 1 := fun m hm h ↦ by
    have hha := (eq_iff_hellingerAffinity_eq_one _ _).mp h
    rw [hha_g m, Real.exp_eq_one_iff] at hha
    linarith [show (0 : ℝ) < m ^ 2 / 8 by positivity]
  have hAC : ∀ m₁ m₂ : ℝ, ProbabilityTheory.gaussianReal m₁ 1 ≪
      ProbabilityTheory.gaussianReal m₂ 1 := fun m₁ m₂ ↦
    (ProbabilityTheory.gaussianReal_absolutelyContinuous m₁ h1_ne).trans
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' m₂ h1_ne)
  have hpos1 : 0 < ∏' n, InformationTheory.hellingerAffinity (P₁ n) (Q₁ n) := by
    have hlim1 := tendsto_finset_range_prod_tprod fun n ↦
      ⟨InformationTheory.hellingerAffinity_nonneg (P₁ n) (Q₁ n),
        InformationTheory.hellingerAffinity_le_one (P₁ n) (Q₁ n)⟩
    have hgeo : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3) := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1) using 1; norm_num
    have hsum_lim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, -(((1 / 2 : ℝ) ^ n) ^ 2 / 8))
        atTop (𝓝 (-(4 / 3) / 8)) := by
      rw [show (fun n : ℕ ↦ -(((1 / 2 : ℝ) ^ n) ^ 2 / 8)) =
          fun n ↦ (-1 / 8 : ℝ) * (1 / 4 : ℝ) ^ n from funext fun n ↦ by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring]
      simp_rw [← Finset.mul_sum]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hgeo.tendsto_sum_nat.const_mul (-1 / 8 : ℝ)
    have hexp_lim :
        Tendsto (fun N ↦ ∏ n ∈ Finset.range N, InformationTheory.hellingerAffinity (P₁ n) (Q₁ n))
          atTop (𝓝 (Real.exp (-(4 / 3) / 8))) := by
      rw [show (fun N ↦ ∏ n ∈ Finset.range N, InformationTheory.hellingerAffinity (P₁ n) (Q₁ n)) =
          fun N ↦ Real.exp (∑ n ∈ Finset.range N, -(((1 / 2 : ℝ) ^ n) ^ 2 / 8)) from
        funext fun _ ↦ by simp_rw [P₁, Q₁, hha_g, ← Real.exp_sum]]
      exact Real.continuous_exp.continuousAt.tendsto.comp hsum_lim
    rw [tendsto_nhds_unique hlim1 hexp_lim]; exact Real.exp_pos _
  have hzero2 : ∏' n, InformationTheory.hellingerAffinity (P₂ n) (Q₁ n) = 0 := by
    refine tendsto_nhds_unique (tendsto_finset_range_prod_tprod fun n ↦
      ⟨InformationTheory.hellingerAffinity_nonneg (P₂ n) (Q₁ n),
        InformationTheory.hellingerAffinity_le_one (P₂ n) (Q₁ n)⟩) ?_
    rw [show (fun N ↦ ∏ n ∈ Finset.range N, InformationTheory.hellingerAffinity (P₂ n) (Q₁ n)) =
        fun N ↦ (Real.exp (-(1 / 8 : ℝ))) ^ N from funext fun _ ↦ by simp [P₂, Q₁, hha_g]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (by norm_num))
  have hkak1 := (kakutani_infiniteProduct_equiv_dichotomy P₁ Q₁ fun _ ↦ ⟨hAC _ _, hAC _ _⟩).2.mpr
    hpos1
  have hkak2 : Measure.infinitePi P₂ ⟂ₘ Measure.infinitePi Q₁ :=
    (((kakutani_infiniteProduct_equiv_dichotomy P₂ Q₁ fun _ ↦ ⟨hAC _ _, hAC _ _⟩).1).resolve_left
      fun ⟨_, hpos⟩ ↦ by linarith).1
  exact ⟨P₁, Q₁, P₂, Q₁,
    fun n ↦ ⟨inferInstance, inferInstance, hne_g _ (by positivity), hAC _ _, hAC _ _⟩,
    fun _ ↦ ⟨inferInstance, inferInstance, hne_g 1 one_ne_zero, hAC _ _, hAC _ _⟩,
    hpos1, hkak1.1, hkak1.2, hzero2, hkak2⟩

end MeasureTheory.DynkinKakutani
