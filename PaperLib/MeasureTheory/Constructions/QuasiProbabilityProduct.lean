module

public import PaperLib.MeasureTheory.Constructions.QuasiUniversalProbability
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import PaperLib.MeasureTheory.Constructions.SuslinBorelGraph
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Product Distributions and Tensorial Strength on Quasi-Universal Spaces

This module constructs product distributions and tensorial strength on `QuasiProbability`
over uncountable Polish sample spaces `(Ω, universallyMeasurable Ω)` following Patrick Forré
(*Quasi-Measurable Spaces*, 2021, Sections 4–5):

1. **Universal measurability on product and `Pi` spaces**: `(universallyMeasurable X).prod
   (universallyMeasurable Y) ≤ universallyMeasurable (X × Y)` and `MeasurableSpace.pi
   (m := fun i ↦ universallyMeasurable (X i)) ≤ universallyMeasurable (∀ i, X i)`, yielding
   closure of `UniversallyMeasurableSet` under products and countable `Set.pi`, together with
   `ProbabilityMeasure.toUniversallyMeasurable`.
2. **Tensorial strength and product distributions**: `QuasiProbability.strengthLeft` and its
   quasi-measurability via Kuratowski's Borel isomorphism `(Ω × Ω) ≃ᵐ Ω`, giving
   `QuasiProbability.prod`, Fubini commutativity `QuasiProbability.prod_swap`, marginal identities
   `map_fst_prod` and `map_snd_prod`, and joint quasi-measurability `QuasiProbability.prodHom`.
3. **Sample-space product decomposition and Kleisli products**: `QuasiProbability.prod_mk_prod`
   recovering products of decoupled random variables from marginal Borel product measures,
   `toMeasure_prod_eq_equivProbabilityMeasure`, and `QuasiMarkovKernel.{prodMk, prodMap}`.

## Main declarations

- `PaperLib.MeasureTheory.prod_universallyMeasurable_le`,
  `PaperLib.MeasureTheory.UniversallyMeasurableSet.prod`,
  `PaperLib.MeasureTheory.pi_universallyMeasurable_le`,
  `PaperLib.MeasureTheory.UniversallyMeasurableSet.pi`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.toUniversallyMeasurable`.
- `PaperLib.MeasureTheory.QuasiProbability.strengthLeft`,
  `PaperLib.MeasureTheory.QuasiProbability.strengthLeftHom`,
  `PaperLib.MeasureTheory.QuasiProbability.prod`,
  `PaperLib.MeasureTheory.QuasiProbability.prodHom`,
  `PaperLib.MeasureTheory.QuasiProbability.toMeasure_prod_prod`,
  `PaperLib.MeasureTheory.QuasiProbability.map_fst_prod`,
  `PaperLib.MeasureTheory.QuasiProbability.map_snd_prod`,
  `PaperLib.MeasureTheory.QuasiProbability.prod_swap`,
  `PaperLib.MeasureTheory.QuasiProbability.prod_mk_prod`,
  `PaperLib.MeasureTheory.QuasiProbability.toMeasure_prod_eq_equivProbabilityMeasure`.
- `PaperLib.MeasureTheory.QuasiMarkovKernel.prodMk`,
  `PaperLib.MeasureTheory.QuasiMarkovKernel.prodMap`.
-/

public section

open Set Function Filter Topology MeasurableSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Universal measurability on products and `Pi` spaces -/

section ProductUniversal

/-- The product of universal $\sigma$-algebras is contained in the universal $\sigma$-algebra
of the product space. -/
theorem prod_universallyMeasurable_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    (universallyMeasurable X).prod (universallyMeasurable Y) ≤ universallyMeasurable (X × Y) := by
  refine sup_le ?_ ?_
  · exact MeasurableSpace.comap_le_iff_le_map.mpr measurable_fst.universallyMeasurable
  · exact MeasurableSpace.comap_le_iff_le_map.mpr measurable_snd.universallyMeasurable

/-- The Cartesian product of two universally measurable sets is universally measurable. -/
theorem UniversallyMeasurableSet.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {s : Set X} {t : Set Y} (hs : UniversallyMeasurableSet s) (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ×ˢ t) := by
  rw [← MeasurableSpace.measurableSet_universallyMeasurable_iff] at hs ht ⊢
  exact prod_universallyMeasurable_le _ (hs.prod ht)

/-- The product $\sigma$-algebra of universal $\sigma$-algebras on an arbitrary family is contained
in the universal $\sigma$-algebra of the dependent product space. -/
theorem pi_universallyMeasurable_le {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace.pi (m := fun i ↦ universallyMeasurable (X i)) ≤
      universallyMeasurable (∀ i, X i) :=
  iSup_le fun i ↦
    MeasurableSpace.comap_le_iff_le_map.mpr (measurable_pi_apply i).universallyMeasurable

/-- Any countable indexed rectangle of universally measurable sets is universally measurable in
the dependent product space. -/
theorem UniversallyMeasurableSet.pi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {S : Set ι} {f : ∀ i, Set (X i)}
    (hf : ∀ i ∈ S, UniversallyMeasurableSet (f i)) :
    UniversallyMeasurableSet (S.pi f) := by
  rw [← MeasurableSpace.measurableSet_universallyMeasurable_iff]
  refine pi_universallyMeasurable_le _ ?_
  exact @MeasurableSet.pi ι X (fun i ↦ universallyMeasurable (X i)) S f S.to_countable
    fun i hi ↦ (MeasurableSpace.measurableSet_universallyMeasurable_iff).mpr (hf i hi)

/-- Canonical extension of a probability measure `μ` on `X` to `(X, universallyMeasurable X)`. -/
noncomputable def ProbabilityMeasure.toUniversallyMeasurable {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) : @ProbabilityMeasure X (universallyMeasurable X) :=
  ⟨(μ : Measure X).toUniversallyMeasurable,
    isProbabilityMeasure_toUniversallyMeasurable (μ : Measure X)⟩

@[simp]
theorem ProbabilityMeasure.toUniversallyMeasurable_toMeasure {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) :
    (ProbabilityMeasure.toUniversallyMeasurable μ : @Measure X (universallyMeasurable X)) =
      (μ : Measure X).toUniversallyMeasurable := by
  rfl

theorem ProbabilityMeasure.toUniversallyMeasurable_apply {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (s : Set X) :
    (ProbabilityMeasure.toUniversallyMeasurable μ : @Measure X (universallyMeasurable X)) s =
      (μ : Measure X) s :=
  _root_.MeasureTheory.toUniversallyMeasurable_apply (μ : Measure X) s

end ProductUniversal

/-! ### Tensorial strength, product distributions, and Fubini symmetry -/

namespace QuasiProbability

section StrengthAndProduct

/-- Left tensorial strength on `QuasiProbability mΩ`: sends `(a, Q)` to the pushforward of `Q`
along `b ↦ (a, b)`. -/
noncomputable def strengthLeft {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (p : A × QuasiProbability mΩ B) : QuasiProbability mΩ (A × B) :=
  p.2.map ⟨fun b ↦ (p.1, b),
    (isQuasiMeasurable_const mΩ p.1).prodMk (isQuasiMeasurable_id mΩ)⟩

theorem toMeasure_strengthLeft_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (a : A) (Q : QuasiProbability mΩ B) {u : Set (A × B)}
    (hu : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace mΩ (A × B)] u) :
    (strengthLeft (a, Q)).toMeasure u = Q.toMeasure (Prod.mk a ⁻¹' u) := by
  rw [strengthLeft, toMeasure_map_apply _ _ hu, QuasiMeasurableMap.coe_mk]

private lemma not_countable_prod_of_left {Ω : Type*} (hΩ : ¬ Countable Ω) :
    ¬ Countable (Ω × Ω) := by
  intro hcnt
  have hne : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hΩ inferInstance
  obtain ⟨ω₀⟩ := hne
  exact hΩ (Function.Injective.countable (f := fun ω : Ω ↦ (ω, ω₀)) fun _ _ h ↦ (Prod.mk.inj h).1)

private noncomputable def prodKuratowskiEquiv (Ω : Type*)
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) : (Ω × Ω) ≃ᵐ Ω :=
  PolishSpace.measurableEquivOfNotCountable (not_countable_prod_of_left hΩ) hΩ

private lemma isRandomVar_pair_kuratowski_symm {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    {α : Ω → A} (hα : IsRandomVar (universallyMeasurable Ω) α)
    {β : Ω → B} (hβ : IsRandomVar (universallyMeasurable Ω) β) :
    IsRandomVar (universallyMeasurable Ω)
      (fun z : Ω ↦ (α ((prodKuratowskiEquiv Ω hΩ).symm z).1,
        β ((prodKuratowskiEquiv Ω hΩ).symm z).2)) := by
  let e := prodKuratowskiEquiv Ω hΩ
  have hfst : @Measurable Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
      (fun z ↦ (e.symm z).1) :=
    (measurable_fst.comp e.symm.measurable).universallyMeasurable
  have hsnd : @Measurable Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
      (fun z ↦ (e.symm z).2) :=
    (measurable_snd.comp e.symm.measurable).universallyMeasurable
  exact isRandomVar_prod_iff.mpr ⟨hα.comp_measurable hfst, hβ.comp_measurable hsnd⟩

private noncomputable def trimKernelToMeasure {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (κ : @Kernel Ω Ω (@universallyMeasurable Ω mΩ) (@universallyMeasurable Ω mΩ)) :
    @Kernel Ω Ω (@universallyMeasurable Ω mΩ) mΩ :=
  let _ := mΩ
  @Kernel.mk Ω Ω (@universallyMeasurable Ω mΩ) mΩ
    (fun ω ↦ @Measure.trim Ω mΩ (@universallyMeasurable Ω mΩ) (κ ω)
      (@le_universallyMeasurable Ω mΩ))
    (@Measure.measurable_of_measurable_coe Ω Ω mΩ (@universallyMeasurable Ω mΩ) _
      fun B hB ↦ by
        have heq : (fun ω ↦ (@Measure.trim Ω mΩ (@universallyMeasurable Ω mΩ) (κ ω)
            (@le_universallyMeasurable Ω mΩ)) B) = fun ω ↦ κ ω B := by
          ext ω
          exact @trim_measurableSet_eq Ω mΩ (@universallyMeasurable Ω mΩ) (κ ω) B
            (@le_universallyMeasurable Ω mΩ) hB
        rw [heq]
        exact @Kernel.measurable_coe Ω Ω (@universallyMeasurable Ω mΩ)
          (@universallyMeasurable Ω mΩ) κ B (@le_universallyMeasurable Ω mΩ B hB))

private lemma trimKernelToMeasure_apply {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (κ : @Kernel Ω Ω (@universallyMeasurable Ω mΩ) (@universallyMeasurable Ω mΩ))
    (ω : Ω) :
    trimKernelToMeasure mΩ κ ω =
      @Measure.trim Ω mΩ (@universallyMeasurable Ω mΩ) (κ ω) (@le_universallyMeasurable Ω mΩ) :=
  rfl

private instance instIsMarkovKernelTrimKernelToMeasure {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (κ : @Kernel Ω Ω (@universallyMeasurable Ω mΩ) (@universallyMeasurable Ω mΩ))
    [@IsMarkovKernel Ω Ω (@universallyMeasurable Ω mΩ) (@universallyMeasurable Ω mΩ) κ] :
    @IsMarkovKernel Ω Ω (@universallyMeasurable Ω mΩ) mΩ (trimKernelToMeasure mΩ κ) := by
  refine ⟨fun ω ↦ ⟨?_⟩⟩
  rw [trimKernelToMeasure_apply,
    @trim_measurableSet_eq Ω mΩ (@universallyMeasurable Ω mΩ) (κ ω) Set.univ
      (@le_universallyMeasurable Ω mΩ) (@MeasurableSet.univ Ω mΩ)]
  exact @measure_univ Ω (@universallyMeasurable Ω mΩ) (κ ω) _

private noncomputable def prodUniversalKernel {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    (κ₁ κ₂ : @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω))
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁]
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₂] :
    @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) :=
  let e := prodKuratowskiEquiv Ω hΩ
  let K : @Kernel Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) :=
    @Kernel.prod Ω Ω (universallyMeasurable Ω) mΩ Ω mΩ
      (trimKernelToMeasure mΩ κ₁) (trimKernelToMeasure mΩ κ₂)
  have hK : @IsMarkovKernel Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) K :=
    @Kernel.IsMarkovKernel.prod Ω Ω (universallyMeasurable Ω) mΩ Ω mΩ
      (trimKernelToMeasure mΩ κ₁) _ (trimKernelToMeasure mΩ κ₂) _
  let κMap : @Kernel Ω Ω (universallyMeasurable Ω) mΩ :=
    @Kernel.map Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) Ω mΩ K e
  have hκMap : @IsMarkovKernel Ω Ω (universallyMeasurable Ω) mΩ κMap :=
    @Kernel.IsMarkovKernel.map Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) Ω mΩ
      e K hK e.measurable
  let π₀ : Ω → ProbabilityMeasure Ω := fun ω ↦
    @Kernel.probabilityMeasure Ω Ω mΩ (universallyMeasurable Ω) κMap hκMap ω
  have hπ₀ : @Measurable Ω (ProbabilityMeasure Ω) (universallyMeasurable Ω) inferInstance π₀ :=
    (@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply
      Ω Ω (universallyMeasurable Ω) mΩ _).mpr fun B hB ↦ by
        have heq : (fun ω ↦ (π₀ ω : Measure Ω) B) = fun ω ↦ κMap ω B := by
          ext ω
          change ((@Kernel.probabilityMeasure Ω Ω mΩ (universallyMeasurable Ω)
            κMap hκMap ω : Measure Ω) B) = κMap ω B
          rw [@Kernel.probabilityMeasure_toMeasure Ω Ω mΩ (universallyMeasurable Ω)
            κMap hκMap ω]
        rw [heq]
        exact @Kernel.measurable_coe Ω Ω (universallyMeasurable Ω) mΩ κMap B hB
  toUniversallyMeasurableKernel π₀ hπ₀

private instance instIsMarkovKernelProdUniversalKernel {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    (κ₁ κ₂ : @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω))
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁]
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₂] :
    @IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
      (prodUniversalKernel hΩ κ₁ κ₂) := by
  rw [prodUniversalKernel]
  exact inferInstance

private lemma measure_trim_prod_eq_lintegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ₁ μ₂ : @Measure Ω (universallyMeasurable Ω))
    [@IsFiniteMeasure Ω (universallyMeasurable Ω) μ₁]
    [@IsFiniteMeasure Ω (universallyMeasurable Ω) μ₂]
    {V : Set (Ω × Ω)} (hV : UniversallyMeasurableSet V) :
    ((μ₁.trim (le_universallyMeasurable Ω)).prod (μ₂.trim (le_universallyMeasurable Ω))) V =
      ∫⁻ x, μ₂ (Prod.mk x ⁻¹' V) ∂μ₁ := by
  let μ₁B : Measure Ω := μ₁.trim (le_universallyMeasurable Ω)
  let μ₂B : Measure Ω := μ₂.trim (le_universallyMeasurable Ω)
  have _ : IsFiniteMeasure μ₁B :=
    @isFiniteMeasure_trim Ω mΩ (universallyMeasurable Ω) μ₁ (le_universallyMeasurable Ω) _
  have _ : IsFiniteMeasure μ₂B :=
    @isFiniteMeasure_trim Ω mΩ (universallyMeasurable Ω) μ₂ (le_universallyMeasurable Ω) _
  have hnull : NullMeasurableSet V (μ₁B.prod μ₂B) := hV (μ₁B.prod μ₂B)
  obtain ⟨N₁, hN₁V, hN₁_meas, hN₁_ae⟩ := hnull.exists_measurable_subset_ae_eq
  obtain ⟨N₂, hVN₂, hN₂_meas, hN₂_ae⟩ := hnull.exists_measurable_superset_ae_eq
  have hprod_eval : ∀ (N : Set (Ω × Ω)), MeasurableSet N →
      (μ₁B.prod μ₂B) N = ∫⁻ x, μ₂ (Prod.mk x ⁻¹' N) ∂μ₁ := by
    intro N hN
    rw [Measure.prod_apply hN]
    have hfun : (fun x ↦ μ₂B (Prod.mk x ⁻¹' N)) = fun x ↦ μ₂ (Prod.mk x ⁻¹' N) := by
      ext x
      exact trim_measurableSet_eq (le_universallyMeasurable Ω) (hN.preimage measurable_prodMk_left)
    have hmeas : @Measurable Ω ℝ≥0∞ mΩ inferInstance (fun x ↦ μ₂B (Prod.mk x ⁻¹' N)) :=
      measurable_measure_prodMk_left hN
    have hμ₁_eq : μ₁ = μ₁B.toUniversallyMeasurable :=
      Measure.eq_trim_toUniversallyMeasurable μ₁
    rw [← hfun]
    conv_rhs => rw [hμ₁_eq]
    exact (lintegral_toUniversallyMeasurable_eq μ₁B
      (hmeas.mono (le_universallyMeasurable Ω) le_rfl)).symm
  have hV_eq_N₁ : (μ₁B.prod μ₂B) V = (μ₁B.prod μ₂B) N₁ := (measure_congr hN₁_ae).symm
  have hV_eq_N₂ : (μ₁B.prod μ₂B) V = (μ₁B.prod μ₂B) N₂ := (measure_congr hN₂_ae).symm
  have hle : ∫⁻ x, μ₂ (Prod.mk x ⁻¹' N₁) ∂μ₁ ≤ ∫⁻ x, μ₂ (Prod.mk x ⁻¹' V) ∂μ₁ :=
    lintegral_mono fun x ↦ measure_mono (μ := μ₂) (Set.preimage_mono hN₁V)
  have hge : ∫⁻ x, μ₂ (Prod.mk x ⁻¹' V) ∂μ₁ ≤ ∫⁻ x, μ₂ (Prod.mk x ⁻¹' N₂) ∂μ₁ :=
    lintegral_mono fun x ↦ measure_mono (μ := μ₂) (Set.preimage_mono hVN₂)
  rw [← hprod_eval N₁ hN₁_meas, ← hV_eq_N₁] at hle
  rw [← hprod_eval N₂ hN₂_meas, ← hV_eq_N₂] at hge
  exact (le_antisymm hge hle).symm

private lemma prodUniversalKernel_toMeasure_eq {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (κ₁ κ₂ : @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω))
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁]
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₂]
    (α : Ω → A) (hα : IsRandomVar (universallyMeasurable Ω) α)
    (β : Ω → B) (hβ : IsRandomVar (universallyMeasurable Ω) β)
    (ω : Ω) {u : Set (A × B)}
    (hu : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] u) :
    (mk (universallyMeasurable Ω)
      (@Kernel.probabilityMeasure Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
        (prodUniversalKernel hΩ κ₁ κ₂) _ ω)
      (fun z ↦ (α ((prodKuratowskiEquiv Ω hΩ).symm z).1,
        β ((prodKuratowskiEquiv Ω hΩ).symm z).2))
      (isRandomVar_pair_kuratowski_symm hΩ hα hβ)).toMeasure u =
      ((κ₁ ω).trim (le_universallyMeasurable Ω)).prod
        ((κ₂ ω).trim (le_universallyMeasurable Ω)) {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
  let e := prodKuratowskiEquiv Ω hΩ
  let δ : Ω → A × B := fun z ↦ (α (e.symm z).1, β (e.symm z).2)
  have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
    isRandomVar_pair_kuratowski_symm hΩ hα hβ
  rw [toMeasure_mk_apply _ _ _ hu]
  have hU_um : UniversallyMeasurableSet (δ ⁻¹' u) :=
    (measurableSet_universallyMeasurable_iff).mp
      (measurableSet_inducedMeasurableSpace_iff.mp hu hδ)
  let K : @Kernel Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) :=
    @Kernel.prod Ω Ω (universallyMeasurable Ω) mΩ Ω mΩ
      (trimKernelToMeasure mΩ κ₁) (trimKernelToMeasure mΩ κ₂)
  have hK : @IsMarkovKernel Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) K :=
    @Kernel.IsMarkovKernel.prod Ω Ω (universallyMeasurable Ω) mΩ Ω mΩ
      (trimKernelToMeasure mΩ κ₁) _ (trimKernelToMeasure mΩ κ₂) _
  let κMap : @Kernel Ω Ω (universallyMeasurable Ω) mΩ :=
    @Kernel.map Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) Ω mΩ K e
  have hκMap : @IsMarkovKernel Ω Ω (universallyMeasurable Ω) mΩ κMap :=
    @Kernel.IsMarkovKernel.map Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) Ω mΩ
      e K hK e.measurable
  let π₀ : Ω → ProbabilityMeasure Ω := fun ω' ↦
    @Kernel.probabilityMeasure Ω Ω mΩ (universallyMeasurable Ω) κMap hκMap ω'
  have hπ₀ : @Measurable Ω (ProbabilityMeasure Ω) (universallyMeasurable Ω) inferInstance π₀ :=
    (@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply
      Ω Ω (universallyMeasurable Ω) mΩ _).mpr fun S hS ↦ by
        have heq : (fun ω' ↦ (π₀ ω' : Measure Ω) S) = fun ω' ↦ κMap ω' S := by
          ext ω'
          change ((@Kernel.probabilityMeasure Ω Ω mΩ (universallyMeasurable Ω)
            κMap hκMap ω' : Measure Ω) S) = κMap ω' S
          rw [@Kernel.probabilityMeasure_toMeasure Ω Ω mΩ (universallyMeasurable Ω)
            κMap hκMap ω']
        rw [heq]
        exact @Kernel.measurable_coe Ω Ω (universallyMeasurable Ω) mΩ κMap S hS
  have hLHS :
      ((@Kernel.probabilityMeasure Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
          (prodUniversalKernel hΩ κ₁ κ₂) _ ω :
        @Measure Ω (universallyMeasurable Ω)) (δ ⁻¹' u)) =
      (π₀ ω : Measure Ω) (δ ⁻¹' u) := by
    rw [@Kernel.probabilityMeasure_toMeasure Ω Ω (universallyMeasurable Ω)
      (universallyMeasurable Ω) (prodUniversalKernel hΩ κ₁ κ₂) _ ω]
    change (toUniversallyMeasurableKernel π₀ hπ₀ ω) (δ ⁻¹' u) = (π₀ ω : Measure Ω) (δ ⁻¹' u)
    rw [toUniversallyMeasurableKernel_apply,
      toUniversallyMeasurable_apply_of_universallyMeasurableSet _ hU_um]
  rw [hLHS]
  have hnullU : NullMeasurableSet (δ ⁻¹' u) (π₀ ω : Measure Ω) := hU_um (π₀ ω : Measure Ω)
  obtain ⟨B₁, hB₁U, hB₁_meas, hB₁_ae⟩ := hnullU.exists_measurable_subset_ae_eq
  obtain ⟨B₂, hUB₂, hB₂_meas, hB₂_ae⟩ := hnullU.exists_measurable_superset_ae_eq
  have hmap_apply : ∀ S : Set Ω, MeasurableSet S →
      (π₀ ω : Measure Ω) S =
        (((κ₁ ω).trim (le_universallyMeasurable Ω)).prod
          ((κ₂ ω).trim (le_universallyMeasurable Ω))) (e ⁻¹' S) := by
    intro S hS
    have hπ_eq : (π₀ ω : Measure Ω) S = κMap ω S := by
      change ((@Kernel.probabilityMeasure Ω Ω mΩ (universallyMeasurable Ω)
        κMap hκMap ω : Measure Ω) S) = κMap ω S
      rw [@Kernel.probabilityMeasure_toMeasure Ω Ω mΩ (universallyMeasurable Ω)
        κMap hκMap ω]
    rw [hπ_eq]
    dsimp only [κMap, K]
    rw [@Kernel.map_apply' Ω (Ω × Ω) (universallyMeasurable Ω) (mΩ.prod mΩ) Ω mΩ
        e K e.measurable ω S hS,
      @Kernel.prod_apply Ω Ω (universallyMeasurable Ω) mΩ Ω mΩ
        (trimKernelToMeasure mΩ κ₁) _ (trimKernelToMeasure mΩ κ₂) _ ω,
      trimKernelToMeasure_apply, trimKernelToMeasure_apply]
  have heV : e ⁻¹' (δ ⁻¹' u) = {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
    ext p
    simp [δ, e]
  have hπ₁ : (π₀ ω : Measure Ω) B₁ = (π₀ ω : Measure Ω) (δ ⁻¹' u) := measure_congr hB₁_ae
  have hπ₂ : (π₀ ω : Measure Ω) B₂ = (π₀ ω : Measure Ω) (δ ⁻¹' u) := measure_congr hB₂_ae
  have hsub₁ : e ⁻¹' B₁ ⊆ {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
    rw [← heV]
    exact Set.preimage_mono hB₁U
  have hsub₂ : {p : Ω × Ω | (α p.1, β p.2) ∈ u} ⊆ e ⁻¹' B₂ := by
    rw [← heV]
    exact Set.preimage_mono hUB₂
  have hle₁ := measure_mono (μ := ((κ₁ ω).trim (le_universallyMeasurable Ω)).prod
    ((κ₂ ω).trim (le_universallyMeasurable Ω))) hsub₁
  have hle₂ := measure_mono (μ := ((κ₁ ω).trim (le_universallyMeasurable Ω)).prod
    ((κ₂ ω).trim (le_universallyMeasurable Ω))) hsub₂
  rw [← hmap_apply B₁ hB₁_meas, hπ₁] at hle₁
  rw [← hmap_apply B₂ hB₂_meas, hπ₂] at hle₂
  exact le_antisymm hle₁ hle₂

private lemma prodUniversalKernel_toMeasure_eq_lintegral {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (κ₁ κ₂ : @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω))
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁]
    [@IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₂]
    (α : Ω → A) (hα : IsRandomVar (universallyMeasurable Ω) α)
    (β : Ω → B) (hβ : IsRandomVar (universallyMeasurable Ω) β)
    (ω : Ω) {u : Set (A × B)}
    (hu : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] u) :
    (mk (universallyMeasurable Ω)
      (@Kernel.probabilityMeasure Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω)
        (prodUniversalKernel hΩ κ₁ κ₂) _ ω)
      (fun z ↦ (α ((prodKuratowskiEquiv Ω hΩ).symm z).1,
        β ((prodKuratowskiEquiv Ω hΩ).symm z).2))
      (isRandomVar_pair_kuratowski_symm hΩ hα hβ)).toMeasure u =
      ∫⁻ x, (κ₂ ω) {y : Ω | (α x, β y) ∈ u} ∂(κ₁ ω) := by
  let e := prodKuratowskiEquiv Ω hΩ
  let δ : Ω → A × B := fun z ↦ (α (e.symm z).1, β (e.symm z).2)
  have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
    isRandomVar_pair_kuratowski_symm hΩ hα hβ
  have hU_um : UniversallyMeasurableSet (δ ⁻¹' u) :=
    (measurableSet_universallyMeasurable_iff).mp
      (measurableSet_inducedMeasurableSpace_iff.mp hu hδ)
  have hV_um : UniversallyMeasurableSet {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
    have heV : {p : Ω × Ω | (α p.1, β p.2) ∈ u} = e ⁻¹' (δ ⁻¹' u) := by
      ext p
      simp [δ, e]
    rw [heV]
    exact hU_um.preimage e.measurable
  rw [prodUniversalKernel_toMeasure_eq hΩ κ₁ κ₂ α hα β hβ ω hu]
  exact measure_trim_prod_eq_lintegral (κ₁ ω) (κ₂ ω) hV_um

private lemma isQuasiMeasurable_strengthLeft_aux {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    IsQuasiMeasurable (universallyMeasurable Ω)
      (strengthLeft : A × QuasiProbability (universallyMeasurable Ω) B →
        QuasiProbability (universallyMeasurable Ω) (A × B)) := by
  rw [isQuasiMeasurable_def]
  intro γ hγ
  have hα : IsRandomVar (universallyMeasurable Ω) (Prod.fst ∘ γ) :=
    (isRandomVar_prod_iff.mp hγ).1
  have hγ₂ : IsRandomVar (universallyMeasurable Ω) (Prod.snd ∘ γ) :=
    (isRandomVar_prod_iff.mp hγ).2
  obtain ⟨κ₂, hκ₂, β, hβ, h_eq⟩ := isRandomVar_quasiProbability_iff.mp hγ₂
  let κ₁ : @Kernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) :=
    @Kernel.id Ω (universallyMeasurable Ω)
  have hκ₁ : @IsMarkovKernel Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁ :=
    inferInstance
  let κ' := prodUniversalKernel hΩ κ₁ κ₂
  let e := prodKuratowskiEquiv Ω hΩ
  let δ : Ω → A × B := fun z ↦ ((Prod.fst ∘ γ) (e.symm z).1, β (e.symm z).2)
  have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
    isRandomVar_pair_kuratowski_symm hΩ hα hβ
  refine isRandomVar_quasiProbability_iff.mpr ⟨κ', inferInstance, δ, hδ, fun ω ↦ ?_⟩
  ext u hu
  rw [Function.comp_apply, show γ ω = ((Prod.fst ∘ γ) ω, (Prod.snd ∘ γ) ω) from rfl,
    toMeasure_strengthLeft_apply _ _ hu,
    prodUniversalKernel_toMeasure_eq_lintegral hΩ κ₁ κ₂ (Prod.fst ∘ γ) hα β hβ ω hu]
  have hpre : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) B]
      (Prod.mk ((Prod.fst ∘ γ) ω) ⁻¹' u) :=
    measurableSet_inducedMeasurableSpace_iff.mpr fun ζ hζ ↦
      measurableSet_inducedMeasurableSpace_iff.mp hu
        (isRandomVar_prod_iff.mpr ⟨isRandomVar_const _ ((Prod.fst ∘ γ) ω), hζ⟩)
  rw [h_eq ω, toMeasure_mk_apply _ _ _ hpre,
    @Kernel.probabilityMeasure_toMeasure Ω Ω (universallyMeasurable Ω)
      (universallyMeasurable Ω) κ₂ _ ω]
  have hmeas_int : @Measurable Ω ℝ≥0∞ (universallyMeasurable Ω) inferInstance
      (fun x ↦ (κ₂ ω) {y | ((Prod.fst ∘ γ) x, β y) ∈ u}) := by
    have hV_um : UniversallyMeasurableSet {p : Ω × Ω | ((Prod.fst ∘ γ) p.1, β p.2) ∈ u} := by
      have heV : {p : Ω × Ω | ((Prod.fst ∘ γ) p.1, β p.2) ∈ u} = e ⁻¹' (δ ⁻¹' u) := by
        ext p
        simp [δ, e]
      rw [heV]
      have hU_um : UniversallyMeasurableSet (δ ⁻¹' u) :=
        (measurableSet_universallyMeasurable_iff).mp
          (measurableSet_inducedMeasurableSpace_iff.mp hu hδ)
      exact hU_um.preimage e.measurable
    let μ₂B : Measure Ω := (κ₂ ω).trim (le_universallyMeasurable Ω)
    have _ : IsFiniteMeasure μ₂B :=
      @isFiniteMeasure_trim Ω mΩ (universallyMeasurable Ω) (κ₂ ω) (le_universallyMeasurable Ω) _
    have hnull : ∀ (μ₁ : @Measure Ω mΩ) [IsFiniteMeasure μ₁],
        @NullMeasurable Ω ℝ≥0∞ mΩ inferInstance
          (fun x ↦ (κ₂ ω) {y | ((Prod.fst ∘ γ) x, β y) ∈ u}) μ₁ := by
      intro μ₁ _
      let V := {p : Ω × Ω | ((Prod.fst ∘ γ) p.1, β p.2) ∈ u}
      have hnullV : NullMeasurableSet V (μ₁.prod μ₂B) := hV_um (μ₁.prod μ₂B)
      obtain ⟨N₁, hN₁V, hN₁_meas, hN₁_ae⟩ := hnullV.exists_measurable_subset_ae_eq
      obtain ⟨N₂, hVN₂, hN₂_meas, hN₂_ae⟩ := hnullV.exists_measurable_superset_ae_eq
      have hdiff_zero : (μ₁.prod μ₂B) (N₂ \ N₁) = 0 := by
        have hdiff_ae : (N₂ \ N₁ : Set (Ω × Ω)) =ᵐ[μ₁.prod μ₂B] (∅ : Set (Ω × Ω)) := by
          filter_upwards [hN₂_ae, hN₁_ae] with p hp₂ hp₁
          exact ⟨fun ⟨h2, h1⟩ ↦ h1 (by tauto), False.elim⟩
        rw [measure_congr hdiff_ae, measure_empty]
      rw [Measure.prod_apply (hN₂_meas.diff hN₁_meas)] at hdiff_zero
      have hae_diff : ∀ᵐ x ∂μ₁, μ₂B (Prod.mk x ⁻¹' (N₂ \ N₁)) = 0 :=
        (@lintegral_eq_zero_iff Ω mΩ μ₁ _
          (measurable_measure_prodMk_left (hN₂_meas.diff hN₁_meas))).mp hdiff_zero
      have hfn₁ : @Measurable Ω ℝ≥0∞ mΩ inferInstance
          (fun x ↦ μ₂B (Prod.mk x ⁻¹' N₁)) :=
        measurable_measure_prodMk_left hN₁_meas
      have hae_eq : (fun x ↦ (κ₂ ω) {y | ((Prod.fst ∘ γ) x, β y) ∈ u}) =ᵐ[μ₁]
          (fun x ↦ μ₂B (Prod.mk x ⁻¹' N₁)) := by
        filter_upwards [hae_diff] with x hx
        have hsub₁ : Prod.mk x ⁻¹' N₁ ⊆ {y | ((Prod.fst ∘ γ) x, β y) ∈ u} := fun y hy ↦
          hN₁V hy
        have hsub₂ : {y | ((Prod.fst ∘ γ) x, β y) ∈ u} ⊆ Prod.mk x ⁻¹' N₂ := fun y hy ↦
          hVN₂ hy
        have h1 : (κ₂ ω) (Prod.mk x ⁻¹' N₁) = μ₂B (Prod.mk x ⁻¹' N₁) :=
          (trim_measurableSet_eq (le_universallyMeasurable Ω)
            (hN₁_meas.preimage measurable_prodMk_left)).symm
        have h2 : (κ₂ ω) (Prod.mk x ⁻¹' N₂) = μ₂B (Prod.mk x ⁻¹' N₂) :=
          (trim_measurableSet_eq (le_universallyMeasurable Ω)
            (hN₂_meas.preimage measurable_prodMk_left)).symm
        have hdiff_set : μ₂B (Prod.mk x ⁻¹' N₂ \ Prod.mk x ⁻¹' N₁) = 0 := hx
        have hle_N₂ : (κ₂ ω) (Prod.mk x ⁻¹' N₂) ≤ (κ₂ ω) (Prod.mk x ⁻¹' N₁) := by
          rw [h1, h2]
          calc
            μ₂B (Prod.mk x ⁻¹' N₂) ≤
                μ₂B (Prod.mk x ⁻¹' N₁ ∪ (Prod.mk x ⁻¹' N₂ \ Prod.mk x ⁻¹' N₁)) :=
              measure_mono fun y hy ↦ by
                by_cases h : y ∈ Prod.mk x ⁻¹' N₁
                · exact Or.inl h
                · exact Or.inr ⟨hy, h⟩
            _ ≤ μ₂B (Prod.mk x ⁻¹' N₁) + μ₂B (Prod.mk x ⁻¹' N₂ \ Prod.mk x ⁻¹' N₁) :=
              measure_union_le _ _
            _ = μ₂B (Prod.mk x ⁻¹' N₁) := by rw [hdiff_set, add_zero]
        have h_eq := le_antisymm
          ((measure_mono (μ := κ₂ ω) hsub₂).trans hle_N₂)
          (measure_mono (μ := κ₂ ω) hsub₁)
        rw [h_eq, h1]
      exact hfn₁.aemeasurable.congr hae_eq.symm |>.nullMeasurable
    intro S hS
    rw [MeasurableSpace.measurableSet_universallyMeasurable_iff, universallyMeasurableSet_iff]
    intro μ _
    exact (hnull μ) hS
  have hκ₁_dirac : (κ₁ ω : @Measure Ω (universallyMeasurable Ω)) =
      @Measure.dirac Ω (universallyMeasurable Ω) ω :=
    @Kernel.id_apply Ω (universallyMeasurable Ω) ω
  rw [hκ₁_dirac]
  exact (@lintegral_dirac' Ω (universallyMeasurable Ω) ω
    (fun x ↦ (κ₂ ω) {y | ((Prod.fst ∘ γ) x, β y) ∈ u}) hmeas_int).symm

/-- Quasi-measurability of `strengthLeft` on uncountable Polish sample spaces. -/
theorem isQuasiMeasurable_strengthLeft {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    IsQuasiMeasurable (universallyMeasurable Ω)
      (strengthLeft : A × QuasiProbability (universallyMeasurable Ω) B →
        QuasiProbability (universallyMeasurable Ω) (A × B)) :=
  isQuasiMeasurable_strengthLeft_aux hΩ

/-- Left tensorial strength as a `QuasiMeasurableMap`. -/
noncomputable def strengthLeftHom {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) (A B : Type*)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    QuasiMeasurableMap (universallyMeasurable Ω)
      (A × QuasiProbability (universallyMeasurable Ω) B)
      (QuasiProbability (universallyMeasurable Ω) (A × B)) where
  toFun := strengthLeft
  isQuasiMeasurable' := isQuasiMeasurable_strengthLeft hΩ

@[simp]
theorem strengthLeftHom_apply {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) (A B : Type*)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (p : A × QuasiProbability (universallyMeasurable Ω) B) :
    strengthLeftHom hΩ A B p = strengthLeft p := by
  rfl

/-- Product distribution on `A × B` for `QuasiProbability (universallyMeasurable Ω)` over an
uncountable Polish space `Ω`. -/
noncomputable def prod {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) :
    QuasiProbability (universallyMeasurable Ω) (A × B) :=
  P.bind
    ((strengthLeftHom hΩ A B).comp
      ⟨fun a ↦ (a, Q),
        (isQuasiMeasurable_id (universallyMeasurable Ω)).prodMk
          (isQuasiMeasurable_const (universallyMeasurable Ω) Q)⟩)

theorem toMeasure_prod_apply {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) {u : Set (A × B)}
    (hu : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] u) :
    (P.prod Q hΩ).toMeasure u = ∫⁻ a, Q.toMeasure (Prod.mk a ⁻¹' u) ∂P.toMeasure := by
  rw [prod, toMeasure_bind_apply _ _ hu]
  refine lintegral_congr fun a ↦ ?_
  rw [QuasiMeasurableMap.comp_apply, strengthLeftHom_apply, QuasiMeasurableMap.coe_mk,
    toMeasure_strengthLeft_apply a Q hu]

theorem toMeasure_prod_prod {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) {s : Set A} {t : Set B}
    (hs : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) A] s)
    (ht : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) B] t) :
    (P.prod Q hΩ).toMeasure (s ×ˢ t) = P.toMeasure s * Q.toMeasure t := by
  have hst : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] (s ×ˢ t) := by
    have heq : s ×ˢ t = (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) := by
      ext ⟨a, b⟩
      simp
    rw [heq]
    exact ((isQuasiMeasurable_fst _).measurable_induced hs).inter
      ((isQuasiMeasurable_snd _).measurable_induced ht)
  rw [toMeasure_prod_apply P Q hΩ hst]
  have hfn : (fun a ↦ Q.toMeasure (Prod.mk a ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ Q.toMeasure t) := by
    ext a
    by_cases ha : a ∈ s
    · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = t := by
        ext b
        simp [ha]
      rw [hpre, Set.indicator_of_mem ha]
    · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = ∅ := by
        ext b
        simp [ha]
      rw [hpre, Set.indicator_of_notMem ha, measure_empty]
  rw [hfn]
  let _ := QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) A
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

@[simp]
theorem map_fst_prod {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) :
    (P.prod Q hΩ).map ⟨Prod.fst, isQuasiMeasurable_fst _⟩ = P := by
  ext s hs
  rw [toMeasure_map_apply _ _ hs, QuasiMeasurableMap.coe_mk]
  have heq : (Prod.fst ⁻¹' s : Set (A × B)) = s ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp
  rw [heq, toMeasure_prod_prod P Q hΩ hs MeasurableSet.univ,
    @measure_univ B (QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) B)
      Q.toMeasure _,
    mul_one]

@[simp]
theorem map_snd_prod {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) :
    (P.prod Q hΩ).map ⟨Prod.snd, isQuasiMeasurable_snd _⟩ = Q := by
  ext t ht
  rw [toMeasure_map_apply _ _ ht, QuasiMeasurableMap.coe_mk]
  have heq : (Prod.snd ⁻¹' t : Set (A × B)) = Set.univ ×ˢ t := by
    ext ⟨a, b⟩
    simp
  rw [heq, toMeasure_prod_prod P Q hΩ MeasurableSet.univ ht,
    @measure_univ A (QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) A)
      P.toMeasure _,
    one_mul]

private lemma toMeasure_prod_mk_eq_borel_prod {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (μ₁ : @ProbabilityMeasure Ω (universallyMeasurable Ω))
    (α : Ω → A) (hα : IsRandomVar (universallyMeasurable Ω) α)
    (μ₂ : @ProbabilityMeasure Ω (universallyMeasurable Ω))
    (β : Ω → B) (hβ : IsRandomVar (universallyMeasurable Ω) β)
    {u : Set (A × B)}
    (hu : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] u) :
    ((mk (universallyMeasurable Ω) μ₁ α hα).prod
        (mk (universallyMeasurable Ω) μ₂ β hβ) hΩ).toMeasure u =
      (((μ₁ : @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω)).prod
        ((μ₂ : @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω)))
        {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
  let e := prodKuratowskiEquiv Ω hΩ
  let δ : Ω → A × B := fun z ↦ (α (e.symm z).1, β (e.symm z).2)
  have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
    isRandomVar_pair_kuratowski_symm hΩ hα hβ
  have hU_um : UniversallyMeasurableSet (δ ⁻¹' u) :=
    (measurableSet_universallyMeasurable_iff).mp
      (measurableSet_inducedMeasurableSpace_iff.mp hu hδ)
  have hV_um : UniversallyMeasurableSet {p : Ω × Ω | (α p.1, β p.2) ∈ u} := by
    have heV : {p : Ω × Ω | (α p.1, β p.2) ∈ u} = e ⁻¹' (δ ⁻¹' u) := by
      ext p
      simp [δ, e]
    rw [heV]
    exact hU_um.preimage e.measurable
  rw [toMeasure_prod_apply _ _ hΩ hu,
    measure_trim_prod_eq_lintegral (μ₁ : @Measure Ω (universallyMeasurable Ω))
      (μ₂ : @Measure Ω (universallyMeasurable Ω)) hV_um,
    lintegral_mk μ₁ α hα]
  · refine lintegral_congr fun x ↦ ?_
    have hpre : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
        (universallyMeasurable Ω) B] (Prod.mk (α x) ⁻¹' u) :=
      measurableSet_inducedMeasurableSpace_iff.mpr fun ζ hζ ↦
        measurableSet_inducedMeasurableSpace_iff.mp hu
          (isRandomVar_prod_iff.mpr ⟨isRandomVar_const _ (α x), hζ⟩)
    rw [toMeasure_mk_apply _ _ _ hpre]
    rfl
  · have hmeas_sl : @Measurable A ℝ≥0∞
        (QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) A) inferInstance
        (fun a ↦ (strengthLeft (a, mk (universallyMeasurable Ω) μ₂ β hβ)).toMeasure u) :=
      measurable_toMeasure_apply
        ⟨fun a ↦ strengthLeft (a, mk _ μ₂ β hβ),
          (isQuasiMeasurable_strengthLeft hΩ).comp
            ((isQuasiMeasurable_id _).prodMk (isQuasiMeasurable_const _ _))⟩ hu
    have heq_sl : (fun a ↦ (mk (universallyMeasurable Ω) μ₂ β hβ).toMeasure (Prod.mk a ⁻¹' u)) =
        fun a ↦ (strengthLeft (a, mk (universallyMeasurable Ω) μ₂ β hβ)).toMeasure u := by
      ext a
      exact (toMeasure_strengthLeft_apply a (mk (universallyMeasurable Ω) μ₂ β hβ) hu).symm
    rw [heq_sl]
    exact hmeas_sl

/-- **Fubini commutativity** on `QuasiProbability (universallyMeasurable Ω)`: swapping coordinates
interchanges the factors of `P.prod Q hΩ`. -/
theorem prod_swap {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    {A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (P : QuasiProbability (universallyMeasurable Ω) A)
    (Q : QuasiProbability (universallyMeasurable Ω) B)
    (hΩ : ¬ Countable Ω) :
    (P.prod Q hΩ).map
        ⟨Prod.swap, (isQuasiMeasurable_snd _).prodMk (isQuasiMeasurable_fst _)⟩ =
      Q.prod P hΩ := by
  obtain ⟨μ₁, α, hα, rfl⟩ := P.exists_rep
  obtain ⟨μ₂, β, hβ, rfl⟩ := Q.exists_rep
  ext u hu
  have hu_swap : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (A × B)] (Prod.swap ⁻¹' u) :=
    ((isQuasiMeasurable_snd _).prodMk (isQuasiMeasurable_fst _)).measurable_induced hu
  rw [toMeasure_map_apply _ _ hu, QuasiMeasurableMap.coe_mk,
    toMeasure_prod_mk_eq_borel_prod hΩ μ₁ α hα μ₂ β hβ hu_swap,
    toMeasure_prod_mk_eq_borel_prod hΩ μ₂ β hβ μ₁ α hα hu]
  let ν₁ : Measure Ω :=
    (μ₁ : @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω)
  let ν₂ : Measure Ω :=
    (μ₂ : @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω)
  have _ : IsFiniteMeasure ν₁ :=
    @isFiniteMeasure_trim Ω mΩ (universallyMeasurable Ω) _ (le_universallyMeasurable Ω) _
  have _ : IsFiniteMeasure ν₂ :=
    @isFiniteMeasure_trim Ω mΩ (universallyMeasurable Ω) _ (le_universallyMeasurable Ω) _
  let e := prodKuratowskiEquiv Ω hΩ
  let V : Set (Ω × Ω) := {p : Ω × Ω | (β p.1, α p.2) ∈ u}
  have hV_um : UniversallyMeasurableSet V := by
    let δ : Ω → B × A := fun z ↦ (β (e.symm z).1, α (e.symm z).2)
    have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
      isRandomVar_pair_kuratowski_symm hΩ hβ hα
    have hU_um : UniversallyMeasurableSet (δ ⁻¹' u) :=
      (measurableSet_universallyMeasurable_iff).mp
        (measurableSet_inducedMeasurableSpace_iff.mp hu hδ)
    have heV : V = e ⁻¹' (δ ⁻¹' u) := by
      ext p
      simp [V, δ, e]
    rw [heV]
    exact hU_um.preimage e.measurable
  have hnullV : NullMeasurableSet V (ν₂.prod ν₁) := hV_um (ν₂.prod ν₁)
  obtain ⟨N₁, hN₁V, hN₁_meas, hN₁_ae⟩ := hnullV.exists_measurable_subset_ae_eq
  obtain ⟨N₂, hVN₂, hN₂_meas, hN₂_ae⟩ := hnullV.exists_measurable_superset_ae_eq
  have hswap_pre : (Prod.swap ⁻¹' V) = {p : Ω × Ω | (α p.1, β p.2) ∈ (Prod.swap ⁻¹' u)} := by
    ext ⟨x, y⟩
    simp [V]
  have hmeas_swap : ∀ (N : Set (Ω × Ω)), MeasurableSet N →
      (ν₁.prod ν₂) (Prod.swap ⁻¹' N) = (ν₂.prod ν₁) N := by
    intro N hN
    rw [← Measure.map_apply measurable_swap hN, Measure.prod_swap]
  have h1 : (ν₁.prod ν₂) (Prod.swap ⁻¹' N₁) = (ν₂.prod ν₁) V := by
    rw [hmeas_swap N₁ hN₁_meas, ← measure_congr hN₁_ae]
  have h2 : (ν₁.prod ν₂) (Prod.swap ⁻¹' N₂) = (ν₂.prod ν₁) V := by
    rw [hmeas_swap N₂ hN₂_meas, ← measure_congr hN₂_ae]
  rw [← hswap_pre]
  exact le_antisymm
    ((measure_mono (Set.preimage_mono hVN₂)).trans h2.le)
    (h1.symm.le.trans (measure_mono (Set.preimage_mono hN₁V)))

private lemma isQuasiMeasurable_prod_aux {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    IsQuasiMeasurable (universallyMeasurable Ω)
      (fun p : QuasiProbability (universallyMeasurable Ω) A ×
          QuasiProbability (universallyMeasurable Ω) B ↦ p.1.prod p.2 hΩ) := by
  rw [isQuasiMeasurable_def]
  intro γ hγ
  have hγ₁ : IsRandomVar (universallyMeasurable Ω) (Prod.fst ∘ γ) :=
    (isRandomVar_prod_iff.mp hγ).1
  have hγ₂ : IsRandomVar (universallyMeasurable Ω) (Prod.snd ∘ γ) :=
    (isRandomVar_prod_iff.mp hγ).2
  obtain ⟨κ₁, hκ₁, α, hα, h_eq₁⟩ := isRandomVar_quasiProbability_iff.mp hγ₁
  obtain ⟨κ₂, hκ₂, β, hβ, h_eq₂⟩ := isRandomVar_quasiProbability_iff.mp hγ₂
  let κ' := prodUniversalKernel hΩ κ₁ κ₂
  let e := prodKuratowskiEquiv Ω hΩ
  let δ : Ω → A × B := fun z ↦ (α (e.symm z).1, β (e.symm z).2)
  have hδ : IsRandomVar (universallyMeasurable Ω) δ :=
    isRandomVar_pair_kuratowski_symm hΩ hα hβ
  refine isRandomVar_quasiProbability_iff.mpr ⟨κ', inferInstance, δ, hδ, fun ω ↦ ?_⟩
  ext u hu
  rw [Function.comp_apply,
    prodUniversalKernel_toMeasure_eq hΩ κ₁ κ₂ α hα β hβ ω hu]
  have hγ₁_eq : (γ ω).1 = mk (universallyMeasurable Ω)
      (@Kernel.probabilityMeasure Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₁ _ ω)
      α hα := h_eq₁ ω
  have hγ₂_eq : (γ ω).2 = mk (universallyMeasurable Ω)
      (@Kernel.probabilityMeasure Ω Ω (universallyMeasurable Ω) (universallyMeasurable Ω) κ₂ _ ω)
      β hβ := h_eq₂ ω
  rw [hγ₁_eq, hγ₂_eq, toMeasure_prod_mk_eq_borel_prod hΩ _ α hα _ β hβ hu,
    @Kernel.probabilityMeasure_toMeasure Ω Ω (universallyMeasurable Ω)
      (universallyMeasurable Ω) κ₁ _ ω,
    @Kernel.probabilityMeasure_toMeasure Ω Ω (universallyMeasurable Ω)
      (universallyMeasurable Ω) κ₂ _ ω]

/-- Joint quasi-measurability of the product distribution map `(P, Q) ↦ P.prod Q hΩ`. -/
theorem isQuasiMeasurable_prod {Ω A B : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    IsQuasiMeasurable (universallyMeasurable Ω)
      (fun p : QuasiProbability (universallyMeasurable Ω) A ×
          QuasiProbability (universallyMeasurable Ω) B ↦ p.1.prod p.2 hΩ) :=
  isQuasiMeasurable_prod_aux hΩ

/-- Product of quasi-probabilities as a `QuasiMeasurableMap`. -/
noncomputable def prodHom {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) (A B : Type*)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B] :
    QuasiMeasurableMap (universallyMeasurable Ω)
      (QuasiProbability (universallyMeasurable Ω) A ×
        QuasiProbability (universallyMeasurable Ω) B)
      (QuasiProbability (universallyMeasurable Ω) (A × B)) where
  toFun p := p.1.prod p.2 hΩ
  isQuasiMeasurable' := isQuasiMeasurable_prod hΩ

@[simp]
theorem prodHom_apply {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) (A B : Type*)
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (p : QuasiProbability (universallyMeasurable Ω) A ×
      QuasiProbability (universallyMeasurable Ω) B) :
    prodHom hΩ A B p = p.1.prod p.2 hΩ := by
  rfl

end StrengthAndProduct

/-! ### Sample-space decomposition and equivalence with Borel products -/

section DecompositionAndBorel

/-- Sample-space product decomposition: when a probability measure `μ` on `Ω₁ × Ω₂` is paired with
decoupled random variables `α₁ ∘ Prod.fst` and `α₂ ∘ Prod.snd`, the QUS product equals the
marginal product measure pushed forward along `Prod.map α₁ α₂`. -/
theorem prod_mk_prod {Ω₁ Ω₂ A B : Type*}
    [TopologicalSpace Ω₁] [PolishSpace Ω₁] [m₁ : MeasurableSpace Ω₁] [BorelSpace Ω₁]
    [TopologicalSpace Ω₂] [PolishSpace Ω₂] [m₂ : MeasurableSpace Ω₂] [BorelSpace Ω₂]
    (hΩ₁₂ : ¬ Countable (Ω₁ × Ω₂))
    [QuasiMeasurableSpace (universallyMeasurable (Ω₁ × Ω₂)) A]
    [QuasiMeasurableSpace (universallyMeasurable (Ω₁ × Ω₂)) B]
    (μ : ProbabilityMeasure (Ω₁ × Ω₂))
    (α₁ : Ω₁ → A) (hα₁ : IsRandomVar (universallyMeasurable (Ω₁ × Ω₂)) (α₁ ∘ Prod.fst))
    (α₂ : Ω₂ → B) (hα₂ : IsRandomVar (universallyMeasurable (Ω₁ × Ω₂)) (α₂ ∘ Prod.snd)) :
    (mk (universallyMeasurable (Ω₁ × Ω₂))
        (ProbabilityMeasure.toUniversallyMeasurable μ) (α₁ ∘ Prod.fst) hα₁).prod
        (mk (universallyMeasurable (Ω₁ × Ω₂))
          (ProbabilityMeasure.toUniversallyMeasurable μ) (α₂ ∘ Prod.snd) hα₂)
        hΩ₁₂ =
      mk (universallyMeasurable (Ω₁ × Ω₂))
        (ProbabilityMeasure.toUniversallyMeasurable ((μ.map Prod.fst).prod (μ.map Prod.snd)))
        (Prod.map α₁ α₂)
        (isRandomVar_prod_iff.mpr ⟨hα₁, hα₂⟩) := by
  ext u hu
  let μ₁ : ProbabilityMeasure Ω₁ := μ.map Prod.fst
  let μ₂ : ProbabilityMeasure Ω₂ := μ.map Prod.snd
  let μ_prod : ProbabilityMeasure (Ω₁ × Ω₂) := μ₁.prod μ₂
  have h_eq := toMeasure_prod_mk_eq_borel_prod (Ω := Ω₁ × Ω₂) hΩ₁₂
    (ProbabilityMeasure.toUniversallyMeasurable μ) (α₁ ∘ Prod.fst) hα₁
    (ProbabilityMeasure.toUniversallyMeasurable μ) (α₂ ∘ Prod.snd) hα₂ hu
  rw [h_eq, toMeasure_mk_apply _ _ _ hu]
  have htrim : (ProbabilityMeasure.toUniversallyMeasurable μ :
      @Measure (Ω₁ × Ω₂) (universallyMeasurable (Ω₁ × Ω₂))).trim
        (le_universallyMeasurable (Ω₁ × Ω₂)) = (μ : Measure (Ω₁ × Ω₂)) :=
    trim_toUniversallyMeasurable (μ : Measure (Ω₁ × Ω₂))
  rw [htrim]
  let ν : Measure (Ω₁ × Ω₂) := (μ : Measure (Ω₁ × Ω₂))
  let W : Set (Ω₁ × Ω₂) := Prod.map α₁ α₂ ⁻¹' u
  have hW_um : UniversallyMeasurableSet W :=
    (measurableSet_universallyMeasurable_iff).mp
      (measurableSet_inducedMeasurableSpace_iff.mp hu (isRandomVar_prod_iff.mpr ⟨hα₁, hα₂⟩))
  have hmap_prod : (ν.prod ν).map (Prod.map Prod.fst Prod.snd) =
      (μ_prod : Measure (Ω₁ × Ω₂)) := by
    rw [← Measure.map_prod_map ν ν measurable_fst measurable_snd]
    simp only [μ_prod, μ₁, μ₂, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.toMeasure_map]
    rfl
  have hW_null : NullMeasurableSet W (μ_prod : Measure (Ω₁ × Ω₂)) :=
    hW_um (μ_prod : Measure (Ω₁ × Ω₂))
  obtain ⟨B₁, hB₁W, hB₁_meas, hB₁_ae⟩ := hW_null.exists_measurable_subset_ae_eq
  obtain ⟨B₂, hWB₂, hB₂_meas, hB₂_ae⟩ := hW_null.exists_measurable_superset_ae_eq
  have hmeas_pre : ∀ S : Set (Ω₁ × Ω₂), MeasurableSet S →
      (ν.prod ν) (Prod.map Prod.fst Prod.snd ⁻¹' S) = (μ_prod : Measure (Ω₁ × Ω₂)) S := by
    intro S hS
    rw [← Measure.map_apply (measurable_fst.prodMap measurable_snd) hS, hmap_prod]
  have hpre_eq : (Prod.map Prod.fst Prod.snd ⁻¹' W) =
      {p : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) | ((α₁ ∘ Prod.fst) p.1, (α₂ ∘ Prod.snd) p.2) ∈ u} := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    rfl
  have hsub₁ : Prod.map Prod.fst Prod.snd ⁻¹' B₁ ⊆
      {p : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) | ((α₁ ∘ Prod.fst) p.1, (α₂ ∘ Prod.snd) p.2) ∈ u} := by
    rw [← hpre_eq]
    exact Set.preimage_mono hB₁W
  have hsub₂ : {p : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) | ((α₁ ∘ Prod.fst) p.1, (α₂ ∘ Prod.snd) p.2) ∈ u} ⊆
      Prod.map Prod.fst Prod.snd ⁻¹' B₂ := by
    rw [← hpre_eq]
    exact Set.preimage_mono hWB₂
  have h1 : (ν.prod ν) (Prod.map Prod.fst Prod.snd ⁻¹' B₁) = (μ_prod : Measure (Ω₁ × Ω₂)) W := by
    rw [hmeas_pre B₁ hB₁_meas, ← measure_congr hB₁_ae]
  have h2 : (ν.prod ν) (Prod.map Prod.fst Prod.snd ⁻¹' B₂) = (μ_prod : Measure (Ω₁ × Ω₂)) W := by
    rw [hmeas_pre B₂ hB₂_meas, ← measure_congr hB₂_ae]
  have hLHS : (ν.prod ν) {p : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) |
      ((α₁ ∘ Prod.fst) p.1, (α₂ ∘ Prod.snd) p.2) ∈ u} =
      (μ_prod : Measure (Ω₁ × Ω₂)) W :=
    le_antisymm ((measure_mono hsub₂).trans h2.le) (h1.symm.le.trans (measure_mono hsub₁))
  rw [hLHS, ProbabilityMeasure.toUniversallyMeasurable_apply]

/-- On an uncountable Polish Borel space `Ω`, `(P.prod Q hΩ).toMeasure` agrees on Borel sets of
`Ω × Ω` with the standard Borel product `(equivProbabilityMeasure Ω P).prod
(equivProbabilityMeasure Ω Q)`. -/
theorem toMeasure_prod_eq_equivProbabilityMeasure {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω)
    [QuasiMeasurableSpace (universallyMeasurable Ω) Ω]
    [IsBorelQMS (universallyMeasurable Ω) Ω]
    (P Q : QuasiProbability (universallyMeasurable Ω) Ω)
    {B : Set (Ω × Ω)} (hB : MeasurableSet B) :
    (P.prod Q hΩ).toMeasure B =
      ((equivProbabilityMeasure Ω P).prod (equivProbabilityMeasure Ω Q) :
        Measure (Ω × Ω)) B := by
  let μ₁ := equivProbabilityMeasure Ω P
  let μ₂ := equivProbabilityMeasure Ω Q
  have hid : IsRandomVar (universallyMeasurable Ω) (id : Ω → Ω) :=
    isRandomVar_of_measurable ((@measurable_id Ω mΩ).mono (le_universallyMeasurable Ω) le_rfl)
  have hP : P = mk (universallyMeasurable Ω)
      (ProbabilityMeasure.toUniversallyMeasurable μ₁) id hid := by
    conv_lhs => rw [← (equivProbabilityMeasure Ω).left_inv P]
    ext s hs
    change ((equivProbabilityMeasure Ω).symm μ₁).toMeasure s = _
    rw [equivProbabilityMeasure_symm_toMeasure_apply _ hs, toMeasure_mk_apply _ _ _ hs,
      ProbabilityMeasure.toUniversallyMeasurable_apply]
    rfl
  have hQ : Q = mk (universallyMeasurable Ω)
      (ProbabilityMeasure.toUniversallyMeasurable μ₂) id hid := by
    conv_lhs => rw [← (equivProbabilityMeasure Ω).left_inv Q]
    ext s hs
    change ((equivProbabilityMeasure Ω).symm μ₂).toMeasure s = _
    rw [equivProbabilityMeasure_symm_toMeasure_apply _ hs, toMeasure_mk_apply _ _ _ hs,
      ProbabilityMeasure.toUniversallyMeasurable_apply]
    rfl
  have hB_ind : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable Ω) (Ω × Ω)] B :=
    measurableSpace_le_inducedMeasurableSpace (universallyMeasurable Ω) B hB
  conv_lhs => rw [hP, hQ, toMeasure_prod_mk_eq_borel_prod hΩ _ id hid _ id hid hB_ind]
  have htrim₁ : (ProbabilityMeasure.toUniversallyMeasurable μ₁ :
      @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω) =
      (μ₁ : Measure Ω) :=
    trim_toUniversallyMeasurable (μ₁ : Measure Ω)
  have htrim₂ : (ProbabilityMeasure.toUniversallyMeasurable μ₂ :
      @Measure Ω (universallyMeasurable Ω)).trim (le_universallyMeasurable Ω) =
      (μ₂ : Measure Ω) :=
    trim_toUniversallyMeasurable (μ₂ : Measure Ω)
  rw [htrim₁, htrim₂]
  rfl

end DecompositionAndBorel

end QuasiProbability

/-! ### Independent products and parallel composition of `QuasiMarkovKernel`s -/

namespace QuasiMarkovKernel

/-- Independent pairing of two quasi-Markov kernels `f : C ⇝ A` and `g : C ⇝ B`. -/
noncomputable def prodMk {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) {C A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) C]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (f : QuasiMarkovKernel (universallyMeasurable Ω) C A)
    (g : QuasiMarkovKernel (universallyMeasurable Ω) C B) :
    QuasiMarkovKernel (universallyMeasurable Ω) C (A × B) :=
  (QuasiProbability.prodHom hΩ A B).comp
    ⟨fun c ↦ (f c, g c), f.isQuasiMeasurable.prodMk g.isQuasiMeasurable⟩

@[simp]
theorem prodMk_apply {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) {C A B : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) C]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    (f : QuasiMarkovKernel (universallyMeasurable Ω) C A)
    (g : QuasiMarkovKernel (universallyMeasurable Ω) C B) (c : C) :
    prodMk hΩ f g c = (f c).prod (g c) hΩ := by
  rw [prodMk, QuasiMeasurableMap.comp_apply, QuasiProbability.prodHom_apply,
    QuasiMeasurableMap.coe_mk]

/-- Parallel product of two quasi-Markov kernels `f : A ⇝ A'` and `g : B ⇝ B'`. -/
noncomputable def prodMap {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) {A B A' B' : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A']
    [QuasiMeasurableSpace (universallyMeasurable Ω) B']
    (f : QuasiMarkovKernel (universallyMeasurable Ω) A A')
    (g : QuasiMarkovKernel (universallyMeasurable Ω) B B') :
    QuasiMarkovKernel (universallyMeasurable Ω) (A × B) (A' × B') :=
  (QuasiProbability.prodHom hΩ A' B').comp
    ⟨Prod.map f g, f.isQuasiMeasurable.prodMap g.isQuasiMeasurable⟩

@[simp]
theorem prodMap_apply {Ω : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : ¬ Countable Ω) {A B A' B' : Type*}
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A']
    [QuasiMeasurableSpace (universallyMeasurable Ω) B']
    (f : QuasiMarkovKernel (universallyMeasurable Ω) A A')
    (g : QuasiMarkovKernel (universallyMeasurable Ω) B B') (a : A) (b : B) :
    prodMap hΩ f g (a, b) = (f a).prod (g b) hΩ := by
  rw [prodMap, QuasiMeasurableMap.comp_apply, QuasiProbability.prodHom_apply,
    QuasiMeasurableMap.coe_mk]
  rfl

end QuasiMarkovKernel

/-! ### `[Nontrivial]` non-Dirac product witness on $\mathbb{R}$ -/

namespace QuasiProbability

private noncomputable def bernoulliProbaOnReal (p q : ℝ≥0∞) (hpq : p + q = 1) :
    ProbabilityMeasure ℝ :=
  ⟨p • Measure.dirac (0 : ℝ) + q • Measure.dirac (1 : ℝ),
    ⟨by simp [hpq]⟩⟩

private lemma bernoulliProbaOnReal_apply {p q : ℝ≥0∞} (hpq : p + q = 1) (s : Set ℝ) :
    (bernoulliProbaOnReal p q hpq : Measure ℝ) s =
      p * s.indicator (1 : ℝ → ℝ≥0∞) 0 + q * s.indicator (1 : ℝ → ℝ≥0∞) 1 := by
  simp [bernoulliProbaOnReal]

/-- Non-Dirac `[Nontrivial]` product witness over `(ℝ, universallyMeasurable ℝ)`: forming the
product of an unbiased Bernoulli distribution and an asymmetric Bernoulli distribution on `Bool`
yields exact product weights `1 / 6` on `(true, true)` and commutes under `prod_swap`. -/
private theorem prod_real_coin_witness :
    Nontrivial ℝ ∧
      ∃ (hℝ : ¬ Countable ℝ)
        (P Q : QuasiProbability (universallyMeasurable ℝ) Bool),
        P.toMeasure {true} = 1 / 2 ∧
        Q.toMeasure {true} = 1 / 3 ∧
        (P.prod Q hℝ).toMeasure ({true} ×ˢ {true}) = 1 / 6 ∧
        (P.prod Q hℝ).map
          ⟨Prod.swap, (isQuasiMeasurable_snd _).prodMk (isQuasiMeasurable_fst _)⟩ =
          Q.prod P hℝ := by
  have hℝ : ¬ Countable ℝ :=
    fun h ↦ Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)
  refine ⟨inferInstance, hℝ, ?_⟩
  classical
  let α : ℝ → Bool := fun x ↦ decide (0 < x)
  have hα_m : Measurable α := by
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.preimage_univ]; exact MeasurableSet.univ
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      have hpre : α ⁻¹' {true} = Set.Ioi (0 : ℝ) := by ext x; simp [α]
      rw [hs, hpre]; exact measurableSet_Ioi
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      have hpre : α ⁻¹' {false} = Set.Iic (0 : ℝ) := by ext x; simp [α]
      rw [hs, hpre]; exact measurableSet_Iic
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.preimage_empty]; exact MeasurableSet.empty
  have hα : IsRandomVar (universallyMeasurable ℝ) α :=
    isRandomVar_of_measurable (hα_m.mono (le_universallyMeasurable ℝ) le_rfl)
  have hp : ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by norm_cast; norm_num
  have hq : ((2 / 3 : ℝ≥0) : ℝ≥0∞) + ((1 / 3 : ℝ≥0) : ℝ≥0∞) = 1 := by norm_cast; norm_num
  let μP := ProbabilityMeasure.toUniversallyMeasurable
    (bernoulliProbaOnReal ((1 / 2 : ℝ≥0) : ℝ≥0∞) ((1 / 2 : ℝ≥0) : ℝ≥0∞) hp)
  let μQ := ProbabilityMeasure.toUniversallyMeasurable
    (bernoulliProbaOnReal ((2 / 3 : ℝ≥0) : ℝ≥0∞) ((1 / 3 : ℝ≥0) : ℝ≥0∞) hq)
  let P := mk (universallyMeasurable ℝ) μP α hα
  let Q := mk (universallyMeasurable ℝ) μQ α hα
  have hpre : α ⁻¹' {true} = Set.Ioi (0 : ℝ) := by
    ext x
    simp [α]
  have htrue : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace
      (universallyMeasurable ℝ) Bool] ({true} : Set Bool) :=
    measurableSpace_le_inducedMeasurableSpace (universallyMeasurable ℝ) _
      (MeasurableSet.singleton true)
  have hP_t : P.toMeasure {true} = 1 / 2 := by
    rw [toMeasure_mk_apply _ _ _ htrue, ProbabilityMeasure.toUniversallyMeasurable_apply, hpre,
      bernoulliProbaOnReal_apply hp]
    simp [Set.indicator]
  have hQ_t : Q.toMeasure {true} = 1 / 3 := by
    rw [toMeasure_mk_apply _ _ _ htrue, ProbabilityMeasure.toUniversallyMeasurable_apply, hpre,
      bernoulliProbaOnReal_apply hq]
    simp [Set.indicator]
  have hprod_val : (P.prod Q hℝ).toMeasure ({true} ×ˢ {true}) = 1 / 6 := by
    rw [toMeasure_prod_prod P Q hℝ htrue htrue, hP_t, hQ_t]
    rw [show (1 / 2 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) = 1 / 6 by
      have : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 3 : ℝ≥0) : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
        norm_cast; norm_num
      simpa [ENNReal.coe_div, ENNReal.coe_one, ENNReal.coe_ofNat] using this]
  refine ⟨P, Q, hP_t, hQ_t, hprod_val, prod_swap P Q hℝ⟩

end QuasiProbability

end PaperLib.MeasureTheory
