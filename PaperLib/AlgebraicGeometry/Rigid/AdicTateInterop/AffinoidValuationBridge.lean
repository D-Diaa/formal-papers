module

public import PaperLib.AlgebraicGeometry.Rigid.CanonicalTopology
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid
public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.OfIdeal
public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Spectral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Basic
public import TauCeti.RingTheory.Affinoid.PowerBounded
public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.Topology.Spectral.ProConstructible

import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Affinoid Valuation Spectra, Continuous Rational Subsets, and Spectral Functoriality

This module establishes the interoperability bridge between Huber's theory of continuous valuation
spectra (`Cont(A)`, `Spa(A, A⁺)`, and affinoid adic spaces) and Tate's rigid-analytic theory of
classical maximal spectra (`MaximalSpectrum A`, `pointNorm`, and the canonical topology).

## Main declarations

* **Rational subsets in `Cont(A)` and `Spa(A, A⁺)`**:
  - `RigidGeometry.AdicTateInterop.contRationalFamily`,
    `RigidGeometry.AdicTateInterop.rationalSubset_isQuasiCompactOpen_in_cont`,
    `RigidGeometry.AdicTateInterop.inter_mem_contRationalFamily`,
    `RigidGeometry.AdicTateInterop.isTopologicalBasis_contRationalFamily`,
    `RigidGeometry.AdicTateInterop.spaToCont`,
    `RigidGeometry.AdicTateInterop.isProConstructible_range_spaToCont`,
    `RigidGeometry.AdicTateInterop.isSpectralMap_spaToCont`.
* **Power-bounded elements `A°` and rings of integral elements `A⁺`**:
  - `RigidGeometry.AdicTateInterop.powerBounded_ringOfIntegralElements_subset`,
    `RigidGeometry.AdicTateInterop.pairOfDefinition_le_ringOfIntegralElements_le_powerBounded`,
    `RigidGeometry.AdicTateInterop.pairHomToPowerBounded`,
    `RigidGeometry.AdicTateInterop.affinoid_ringOfIntegralElements_supSeminorm_le_one`.
* **Spectral and constructible functoriality under adic Huber homomorphisms**:
  - `RigidGeometry.AdicTateInterop.contComap`,
    `RigidGeometry.AdicTateInterop.isSpectralMap_contComap_of_isAdicHom`,
    `RigidGeometry.AdicTateInterop.isSpectralMap_spaComap_of_isAdicHom`,
    `RigidGeometry.AdicTateInterop.spectralSpace_constructible_closure_bridge`,
    `RigidGeometry.AdicTateInterop.isSpectralMap_ofPair_comapOfPair`.
* **Classical affinoid maximal spectrum to `Spa(A, A°)`**:
  - `RigidGeometry.AdicTateInterop.pointValuation`,
    `RigidGeometry.AdicTateInterop.classicalMaxSpecToSpa`,
    `RigidGeometry.AdicTateInterop.classicalMaxSpec_to_spa_continuousVal`,
    `RigidGeometry.AdicTateInterop.classicalMaxSpecToSpa_injective`,
    `RigidGeometry.AdicTateInterop.classicalMaxSpecToSpa_preimage_rationalSubset`,
    `RigidGeometry.AdicTateInterop.continuous_classicalMaxSpecToSpa_rationalCanonicalTopology`,
    `RigidGeometry.AdicTateInterop.continuous_classicalMaxSpecToSpa_canonicalTopology`,
    `RigidGeometry.AdicTateInterop.classicalMaxSpecToSpa_natural`.
* **Non-vacuity witnesses**:
  - `RigidGeometry.AdicTateInterop.nonempty_contRationalFamily_nontriviallyNormedField`,
    `RigidGeometry.AdicTateInterop.exists_distinct_classicalMaxSpecToSpa_tateOne`.
-/

public section

namespace RigidGeometry.AdicTateInterop

open TopologicalSpace Topology TauCeti TauCeti.ValuationSpectrum TauCeti.Huber
open scoped NNReal

universe u v w

/-! ### Section 1: Rational Subsets in `Cont(A)` and the Pro-Constructible Embedding of `Spa` -/

/-- The family of rational subsets in `Cont(A)`, consisting of preimages of `basicOpenFinset T s`
where `T` is a finite subset of `A` generating an open ideal. -/
def contRationalFamily (A : Type*) [CommRing A] [TopologicalSpace A] :
    Set (Set (ValuationSpectrum.cont A)) :=
  {U | ∃ (T : Finset A) (s : A),
    IsOpen (Ideal.span (T : Set A) : Set A) ∧
      U = Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s}

private def spaBotHomeomorphCont (A : Type*) [CommRing A] [TopologicalSpace A] :
    ValuationSpectrum.spa (⊥ : Subring A) ≃ₜ ValuationSpectrum.cont A :=
  Homeomorph.setCongr ValuationSpectrum.spa_bot

/-- `Set.univ` belongs to `contRationalFamily A`. -/
theorem univ_mem_contRationalFamily (A : Type*) [CommRing A] [TopologicalSpace A] :
    (Set.univ : Set (ValuationSpectrum.cont A)) ∈ contRationalFamily A := by
  refine ⟨{1}, 1, ?_, ?_⟩
  · simp [Ideal.span_singleton_one]
  · ext v
    simp [ValuationSpectrum.mem_basicOpenFinset_iff, ValuativeRel.vle_refl,
      ValuativeRel.not_vle_one_zero]

section ContRationalSubsets

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- Definitional characterization of membership in `contRationalFamily A`. -/
@[simp]
theorem mem_contRationalFamily_iff {U : Set (ValuationSpectrum.cont A)} :
    U ∈ contRationalFamily A ↔
      ∃ (T : Finset A) (s : A),
        IsOpen (Ideal.span (T : Set A) : Set A) ∧
          U = Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s :=
  Iff.rfl

private theorem spaBotHomeomorphCont_preimage_basicOpenFinset (T : Finset A) (s : A) :
    (spaBotHomeomorphCont A) ⁻¹'
        (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s : Set (ValuationSpectrum.cont A)) =
      (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset (⊥ : Subring A) T s :
        Set (ValuationSpectrum.spa (⊥ : Subring A))) := by
  ext v
  simp only [Set.mem_preimage, ValuationSpectrum.val_preimage_rationalSubset]
  rfl

private theorem spaBotHomeomorphCont_image_rationalSubset (T : Finset A) (s : A) :
    (spaBotHomeomorphCont A) ''
        (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset (⊥ : Subring A) T s :
          Set (ValuationSpectrum.spa (⊥ : Subring A))) =
      (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s : Set (ValuationSpectrum.cont A)) := by
  rw [← spaBotHomeomorphCont_preimage_basicOpenFinset T s,
    Set.image_preimage_eq _ (spaBotHomeomorphCont A).surjective]

private theorem mem_contRationalFamily_iff_preimage_mem_spaRationalFamily
    {U : Set (ValuationSpectrum.cont A)} :
    U ∈ contRationalFamily A ↔
      (spaBotHomeomorphCont A) ⁻¹' U ∈ ValuationSpectrum.spaRationalFamily (⊥ : Subring A) := by
  constructor
  · rintro ⟨T, s, hT, rfl⟩
    rw [spaBotHomeomorphCont_preimage_basicOpenFinset]
    exact ValuationSpectrum.mem_spaRationalFamily_iff.mpr ⟨T, s, hT, rfl⟩
  · intro hU
    obtain ⟨T, s, hT, hEq⟩ := ValuationSpectrum.mem_spaRationalFamily_iff.mp hU
    refine ⟨T, s, hT, ?_⟩
    have h1 := congrArg (fun S ↦ (spaBotHomeomorphCont A) '' S) hEq
    rw [Set.image_preimage_eq _ (spaBotHomeomorphCont A).surjective,
      spaBotHomeomorphCont_image_rationalSubset] at h1
    exact h1

/-- For a Huber ring `A`, every rational subset in `Cont(A)` cut out by a finite set `T`
generating an open ideal and a denominator `s` is quasi-compact and open in `Cont(A)`. -/
theorem rationalSubset_isQuasiCompactOpen_in_cont
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {T : Finset A} (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    IsOpen (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s :
        Set (ValuationSpectrum.cont A)) ∧
      IsCompact (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s :
        Set (ValuationSpectrum.cont A)) := by
  refine ⟨(ValuationSpectrum.isOpen_basicOpenFinset T s).preimage continuous_subtype_val, ?_⟩
  rw [← spaBotHomeomorphCont_image_rationalSubset T s]
  have hmem : (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset (⊥ : Subring A) T s :
      Set (ValuationSpectrum.spa (⊥ : Subring A))) ∈
      ValuationSpectrum.spaRationalFamily (⊥ : Subring A) :=
    ValuationSpectrum.mem_spaRationalFamily_iff.mpr ⟨T, s, hT, rfl⟩
  exact (ValuationSpectrum.isCompact_of_mem_spaRationalFamily hmem).image
    (spaBotHomeomorphCont A).continuous

/-- Every member of `contRationalFamily A` is open in `Cont(A)`. -/
theorem isOpen_of_mem_contRationalFamily {U : Set (ValuationSpectrum.cont A)}
    (hU : U ∈ contRationalFamily A) : IsOpen U := by
  rcases hU with ⟨T, s, _, rfl⟩
  exact (ValuationSpectrum.isOpen_basicOpenFinset T s).preimage continuous_subtype_val

/-- Every member of `contRationalFamily A` is compact in `Cont(A)` when `A` is Huber. -/
theorem isCompact_of_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {U : Set (ValuationSpectrum.cont A)} (hU : U ∈ contRationalFamily A) : IsCompact U := by
  rcases hU with ⟨T, s, hT, rfl⟩
  exact (rationalSubset_isQuasiCompactOpen_in_cont hT s).2

/-- In a Huber ring `A`, `contRationalFamily A` is closed under binary intersections. -/
theorem inter_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {U V : Set (ValuationSpectrum.cont A)}
    (hU : U ∈ contRationalFamily A) (hV : V ∈ contRationalFamily A) :
    U ∩ V ∈ contRationalFamily A := by
  rw [mem_contRationalFamily_iff_preimage_mem_spaRationalFamily, Set.preimage_inter]
  exact ValuationSpectrum.inter_mem_spaRationalFamily
    (mem_contRationalFamily_iff_preimage_mem_spaRationalFamily.mp hU)
    (mem_contRationalFamily_iff_preimage_mem_spaRationalFamily.mp hV)

/-- In a Huber ring `A`, `contRationalFamily A` is closed under finite intersections. -/
theorem finiteInter_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A] :
    FiniteInter (contRationalFamily A) :=
  ⟨univ_mem_contRationalFamily A, fun _ hU _ hV ↦ inter_mem_contRationalFamily hU hV⟩

/-- In a Huber ring `A`, `contRationalFamily A` is closed under finite `sInter`. -/
theorem sInter_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {𝒮 : Set (Set (ValuationSpectrum.cont A))} (h𝒮 : 𝒮.Finite)
    (h : 𝒮 ⊆ contRationalFamily A) :
    ⋂₀ 𝒮 ∈ contRationalFamily A := by
  rw [mem_contRationalFamily_iff_preimage_mem_spaRationalFamily]
  have hpre : (spaBotHomeomorphCont A) ⁻¹' ⋂₀ 𝒮 =
      ⋂₀ ((fun U ↦ (spaBotHomeomorphCont A) ⁻¹' U) '' 𝒮) := by
    ext v
    simp
  rw [hpre]
  refine ValuationSpectrum.sInter_mem_spaRationalFamily (h𝒮.image _) ?_
  rintro _ ⟨U, hU, rfl⟩
  exact mem_contRationalFamily_iff_preimage_mem_spaRationalFamily.mp (h hU)

/-- In a Huber ring `A`, `contRationalFamily A` is closed under finite indexed intersections. -/
theorem iInter_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {ι : Type*} [Finite ι] {U : ι → Set (ValuationSpectrum.cont A)}
    (h : ∀ i, U i ∈ contRationalFamily A) :
    (⋂ i, U i) ∈ contRationalFamily A := by
  rw [← Set.sInter_range]
  exact sInter_mem_contRationalFamily (Set.finite_range U) (Set.range_subset_iff.mpr h)

/-- In a Huber ring `A`, `contRationalFamily A` forms a topological basis of `Cont(A)`. -/
theorem isTopologicalBasis_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A] :
    IsTopologicalBasis (contRationalFamily A) := by
  have hB := ValuationSpectrum.isTopologicalBasis_spaRationalFamily (A := A) (⊥ : Subring A)
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ isOpen_of_mem_contRationalFamily hU) fun a U ha hU ↦ ?_
  let e := spaBotHomeomorphCont A
  have hopen : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  obtain ⟨V, hV, haV, hVU⟩ := hB.isOpen_iff.mp hopen (e.symm a) (by simpa [e] using ha)
  refine ⟨e '' V, ?_, ⟨e.symm a, haV, e.apply_symm_apply a⟩, ?_⟩
  · rw [mem_contRationalFamily_iff_preimage_mem_spaRationalFamily,
      Set.preimage_image_eq _ e.injective]
    exact hV
  · rintro _ ⟨y, hy, rfl⟩
    exact hVU hy

/-- Every member of `contRationalFamily A` is constructible in `Cont(A)`. -/
theorem isConstructible_of_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {U : Set (ValuationSpectrum.cont A)} (hU : U ∈ contRationalFamily A) :
    IsConstructible U :=
  (isCompact_of_mem_contRationalFamily hU).isConstructible (isOpen_of_mem_contRationalFamily hU)

/-- Every member of `contRationalFamily A` is pro-constructible in `Cont(A)`. -/
theorem isProConstructible_of_mem_contRationalFamily
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    {U : Set (ValuationSpectrum.cont A)} (hU : U ∈ contRationalFamily A) :
    TauCeti.IsProConstructible U :=
  (isCompact_of_mem_contRationalFamily hU).isProConstructible (isOpen_of_mem_contRationalFamily hU)

/-- For a Huber ring `A` and any subring `Aplus ≤ A`, every rational subset in `Spa(A, Aplus)`
with `Ideal.span T` open is quasi-compact and open. -/
theorem rationalSubset_isQuasiCompactOpen_in_spa
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    (Aplus : Subring A) {T : Finset A} (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    IsOpen (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset Aplus T s :
        Set (ValuationSpectrum.spa Aplus)) ∧
      IsCompact (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset Aplus T s :
        Set (ValuationSpectrum.spa Aplus)) := by
  refine ⟨ValuationSpectrum.isOpen_val_preimage_rationalSubset Aplus T s, ?_⟩
  exact ValuationSpectrum.isCompact_of_mem_spaRationalFamily
    (ValuationSpectrum.mem_spaRationalFamily_iff.mpr ⟨T, s, hT, rfl⟩)

/-- The canonical inclusion `Spa(A, Aplus) → Cont(A)`. -/
def spaToCont (Aplus : Subring A) (v : ValuationSpectrum.spa Aplus) :
    ValuationSpectrum.cont A :=
  ⟨v.1, (ValuationSpectrum.mem_cont_iff _).mpr ((ValuationSpectrum.mem_spa_iff Aplus v.1).mp v.2).1⟩

/-- Underlying valuation of `spaToCont`. -/
@[simp]
theorem spaToCont_val (Aplus : Subring A) (v : ValuationSpectrum.spa Aplus) :
    (spaToCont Aplus v).1 = v.1 := by
  rfl

/-- `spaToCont Aplus` is a topological embedding of `Spa(A, Aplus)` into `Cont(A)`. -/
theorem isEmbedding_spaToCont (Aplus : Subring A) :
    Topology.IsEmbedding (spaToCont Aplus) :=
  Topology.IsEmbedding.of_comp (f := spaToCont Aplus) (g := Subtype.val)
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal

/-- `spaToCont Aplus` is injective. -/
theorem spaToCont_injective (Aplus : Subring A) :
    Function.Injective (spaToCont Aplus) :=
  (isEmbedding_spaToCont Aplus).injective

/-- The range of `spaToCont Aplus : Spa(A, Aplus) → Cont(A)` is the intersection of the
quasi-compact open loci `{v ∈ Cont(A) | v(a) ≤ 1}` over `a ∈ Aplus`. -/
theorem range_spaToCont (Aplus : Subring A) :
    Set.range (spaToCont Aplus) =
      ⋂ a ∈ (Aplus : Set A),
        {v : ValuationSpectrum.cont A | v.1.toValuativeRel.vle a 1} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro a ha
    exact ((ValuationSpectrum.mem_spa_iff Aplus w.1).mp w.2).2 a ha
  · intro hv
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hv
    refine ⟨⟨v.1, (ValuationSpectrum.mem_spa_iff Aplus v.1).mpr
      ⟨(ValuationSpectrum.mem_cont_iff _).mp v.2, hv⟩⟩, rfl⟩

/-- For a Huber ring `A` and any subring `Aplus ≤ A`, the image of `Spa(A, Aplus)` inside `Cont(A)`
is pro-constructible. -/
theorem isProConstructible_range_spaToCont
    [IsTopologicalRing A] [Huber.IsHuberRing A] (Aplus : Subring A) :
    TauCeti.IsProConstructible (Set.range (spaToCont Aplus)) := by
  classical
  rw [range_spaToCont]
  refine TauCeti.IsProConstructible.biInter fun a _ ↦ ?_
  have hmem : {v : ValuationSpectrum.cont A | v.1.toValuativeRel.vle a 1} ∈
      contRationalFamily A := by
    refine ⟨{a, 1}, 1, ?_, ?_⟩
    · have htop : Ideal.span ({a, 1} : Set A) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
      simp [htop]
    · ext v
      simp [ValuationSpectrum.mem_basicOpenFinset_iff, ValuativeRel.not_vle_one_zero]
  exact isProConstructible_of_mem_contRationalFamily hmem

/-- For a Huber ring `A` and any subring `Aplus ≤ A`, `spaToCont Aplus : Spa(A, Aplus) → Cont(A)`
is a spectral map. -/
theorem isSpectralMap_spaToCont
    [IsTopologicalRing A] [Huber.IsHuberRing A] (Aplus : Subring A) :
    IsSpectralMap (spaToCont Aplus) := by
  refine TauCeti.isSpectralMap_of_isTopologicalBasis
    (isTopologicalBasis_contRationalFamily (A := A))
    (isEmbedding_spaToCont Aplus).continuous fun U hU ↦ ?_
  rcases hU with ⟨T, s, hT, rfl⟩
  have hpre : spaToCont Aplus ⁻¹'
      (Subtype.val ⁻¹' ValuationSpectrum.basicOpenFinset T s : Set (ValuationSpectrum.cont A)) =
      (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset Aplus T s :
        Set (ValuationSpectrum.spa Aplus)) := by
    ext v
    simp [ValuationSpectrum.val_preimage_rationalSubset]
  rw [hpre]
  exact (rationalSubset_isQuasiCompactOpen_in_spa Aplus hT s).2

/-- Compatibility of `Cont(A)` with the Huber pair-of-definition ambient space `Spv(A, I · A)`:
every continuous valuation lies in `spvOfIdeal P.extendedIdealOfDefinition`, and `Cont(A)` is
closed therein. -/
theorem cont_closed_in_spvOfIdeal_extendedIdealOfDefinition
    [IsTopologicalRing A] (P : Huber.PairOfDefinition A) :
    ValuationSpectrum.cont A ⊆
        ValuationSpectrum.spvOfIdeal P.extendedIdealOfDefinition
          ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩ ∧
      IsClosed (Subtype.val ⁻¹' ValuationSpectrum.cont A :
        Set (ValuationSpectrum.spvOfIdeal P.extendedIdealOfDefinition
          ⟨P.extendedIdealOfDefinition, P.fg_extendedIdealOfDefinition, rfl⟩)) :=
  ⟨ValuationSpectrum.cont_subset_spvOfIdeal_extendedIdealOfDefinition P,
    ValuationSpectrum.isClosed_val_preimage_cont P⟩

end ContRationalSubsets

/-! ### Section 2: Power-Bounded Elements `A°` and Rings of Integral Elements `A⁺` -/

section PowerBoundedIntegralCompatibility

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Huber.IsHuberRing A]

/-- Every ring of integral elements `A⁺` of a Huber ring `A` is contained in the ring of
power-bounded elements `A°`, and consequently `Spa(A, A°) ⊆ Spa(A, A⁺)`. -/
theorem powerBounded_ringOfIntegralElements_subset
    {Aplus : Subring A} (hAplus : Huber.IsRingOfIntegralElements Aplus) :
    (Aplus : Set A) ⊆ (Huber.powerBoundedSubring A : Set A) ∧
      ValuationSpectrum.spa (Huber.powerBoundedSubring A) ⊆ ValuationSpectrum.spa Aplus :=
  ⟨hAplus.le_powerBoundedSubring, ValuationSpectrum.spa_antitone hAplus.le_powerBoundedSubring⟩

/-- For any Huber pair `S = (A, A⁺)` and any compatible pair of definition `P` with `A₀ ≤ A⁺`,
one has the inclusion chain `A₀ ≤ A⁺ ≤ A°` and the reversed valuation-spectrum chain
`Spa(A, A°) ⊆ Spa(A, A⁺) ⊆ Spa(A, A₀)`. -/
theorem pairOfDefinition_le_ringOfIntegralElements_le_powerBounded
    (S : Huber.Pair A) (P : Huber.PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) :
    (P.ringOfDefinition ≤ S.plus ∧ S.plus ≤ Huber.powerBoundedSubring A) ∧
      (ValuationSpectrum.spa (Huber.powerBoundedSubring A) ⊆ ValuationSpectrum.spa S.plus ∧
        ValuationSpectrum.spa S.plus ⊆ ValuationSpectrum.spa P.ringOfDefinition) :=
  ⟨⟨hP, S.isRingOfIntegralElements.le_powerBoundedSubring⟩,
    ⟨ValuationSpectrum.spa_antitone S.isRingOfIntegralElements.le_powerBoundedSubring,
      ValuationSpectrum.spa_antitone hP⟩⟩

/-- Every topologically nilpotent element of a Huber ring `A` lies in every ring of integral
elements `A⁺` (and in `A°`). -/
theorem topologicallyNilpotent_mem_ringOfIntegralElements
    {Aplus : Subring A} (hAplus : Huber.IsRingOfIntegralElements Aplus)
    {a : A} (ha : IsTopologicallyNilpotent a) :
    a ∈ Aplus ∧ a ∈ Huber.powerBoundedSubring A :=
  ⟨hAplus.mem_of_isTopologicallyNilpotent ha,
    Huber.mem_powerBoundedSubring.mpr (Huber.IsPowerBounded.of_isTopologicallyNilpotent ha)⟩

/-- The canonical Huber pair morphism `(A, A⁺) → (A, A°)` given by the identity on `A`. -/
def pairHomToPowerBounded (S : Huber.Pair A) :
    Huber.Pair.Hom S (Huber.Pair.powerBounded A) where
  toRingHom := RingHom.id A
  continuous_toRingHom := continuous_id
  map_mem_plus _ ha := by
    rw [Huber.Pair.powerBounded_plus]
    exact S.isRingOfIntegralElements.le_powerBoundedSubring ha

/-- The underlying ring homomorphism of `pairHomToPowerBounded S` is `RingHom.id A`. -/
@[simp]
theorem pairHomToPowerBounded_toRingHom (S : Huber.Pair A) :
    (pairHomToPowerBounded S).toRingHom = RingHom.id A := by
  rfl

/-- `pairHomToPowerBounded S` acts as the identity on underlying continuous valuations. -/
theorem pairHomToPowerBounded_spaComap_val (S : Huber.Pair A)
    (v : ValuationSpectrum.spa (Huber.Pair.powerBounded A).plus) :
    ((pairHomToPowerBounded S).spaComap v).1 = v.1 := by
  rw [Huber.Pair.Hom.spaComap_val, pairHomToPowerBounded_toRingHom,
    ValuationSpectrum.comap_id]
  rfl

/-- The underlying ring homomorphism of `pairHomToPowerBounded S` is an adic homomorphism. -/
theorem isAdicHom_pairHomToPowerBounded (S : Huber.Pair A) :
    Huber.IsAdicHom (pairHomToPowerBounded S).toRingHom := by
  rw [pairHomToPowerBounded_toRingHom]
  exact Huber.IsAdicHom.id

/-- The induced map `Spa(A, A°) → Spa(A, A⁺)` is a topological embedding. -/
theorem isEmbedding_pairHomToPowerBounded_spaComap (S : Huber.Pair A) :
    Topology.IsEmbedding (pairHomToPowerBounded S).spaComap := by
  rw [Huber.Pair.Hom.spaComap_def]
  apply ValuationSpectrum.isEmbedding_spaComap
  rw [pairHomToPowerBounded_toRingHom, ValuationSpectrum.comap_id]
  exact Topology.IsEmbedding.id

/-- In a normed affinoid `K`-algebra `A`, every element of any ring of integral elements `A⁺`
has supremum seminorm at most `1`. -/
theorem affinoid_ringOfIntegralElements_supSeminorm_le_one
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) {Bplus : Subring B}
    (hBplus : Huber.IsRingOfIntegralElements Bplus) {a : B} (ha : a ∈ Bplus) :
    TauCeti.supSeminorm K a ≤ 1 :=
  (hB.isPowerBounded_iff_supSeminorm_le_one).mp (hBplus.isPowerBounded_of_mem ha)

/-- In a normed affinoid `K`-algebra `A`, every element of any ring of integral elements `A⁺`
has `pointNorm K x a ≤ 1` at every classical maximal ideal `x`. -/
theorem affinoid_ringOfIntegralElements_pointNorm_le_one
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hB : IsAffinoidAlgebra K B) {Bplus : Subring B}
    (hBplus : Huber.IsRingOfIntegralElements Bplus) {a : B} (ha : a ∈ Bplus)
    (x : MaximalSpectrum B) :
    TauCeti.pointNorm K x a ≤ 1 :=
  (hB.isPowerBounded_iff_forall_pointNorm_le_one).mp (hBplus.isPowerBounded_of_mem ha) x

end PowerBoundedIntegralCompatibility

/-! ### Section 3: Spectral and Constructible Functoriality Under Adic Huber Homomorphisms -/

section SpectralConstructibleFunctoriality

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B]
  [CommRing C] [TopologicalSpace C]

/-- Contravariant functoriality of `Cont(-)` along a continuous ring homomorphism. -/
def contComap (φ : A →+* B) (hφ : Continuous φ) (v : ValuationSpectrum.cont B) :
    ValuationSpectrum.cont A :=
  ⟨ValuationSpectrum.comap φ v.1,
    (ValuationSpectrum.mem_cont_iff _).mpr
      (((ValuationSpectrum.mem_cont_iff _).mp v.2).comap hφ)⟩

/-- Underlying valuation of `contComap`. -/
@[simp]
theorem contComap_val (φ : A →+* B) (hφ : Continuous φ) (v : ValuationSpectrum.cont B) :
    (contComap φ hφ v).1 = ValuationSpectrum.comap φ v.1 := by
  rfl

/-- `contComap φ hφ` is continuous. -/
theorem continuous_contComap (φ : A →+* B) (hφ : Continuous φ) :
    Continuous (contComap φ hφ) :=
  ((ValuationSpectrum.continuous_comap φ).comp continuous_subtype_val).subtype_mk _

/-- Functoriality of `contComap` on the identity ring homomorphism. -/
@[simp]
theorem contComap_id :
    contComap (RingHom.id A) continuous_id = id := by
  funext v
  apply Subtype.ext
  exact congrFun ValuationSpectrum.comap_id v.1

/-- Functoriality of `contComap` on composition of continuous ring homomorphisms. -/
theorem contComap_comp {φ : A →+* B} (hφ : Continuous φ) {ψ : B →+* C} (hψ : Continuous ψ) :
    contComap (ψ.comp φ) (hψ.comp hφ) = contComap φ hφ ∘ contComap ψ hψ := by
  funext v
  apply Subtype.ext
  exact congrFun (ValuationSpectrum.comap_comp φ ψ) v.1

/-- Preimage of a rational subset in `Cont(A)` under `contComap` is rational in `Cont(B)`
whenever `φ` is an adic homomorphism between topological rings. -/
theorem contComap_preimage_mem_contRationalFamily
    [IsTopologicalRing A] [IsTopologicalRing B]
    {φ : A →+* B} (hφ : Huber.IsAdicHom φ)
    {U : Set (ValuationSpectrum.cont A)} (hU : U ∈ contRationalFamily A) :
    contComap φ hφ.continuous ⁻¹' U ∈ contRationalFamily B := by
  classical
  rcases hU with ⟨T, s, hT, rfl⟩
  refine ⟨T.image φ, φ s, ?_, ?_⟩
  · have hmap : Ideal.span ((T.image φ : Finset B) : Set B) =
        (Ideal.span (T : Set A)).map φ := by
      rw [Finset.coe_image, Ideal.map_span]
    rw [hmap]
    exact hφ.isOpen_map hT
  · ext v
    change ValuationSpectrum.comap φ v.1 ∈ ValuationSpectrum.basicOpenFinset T s ↔
      v.1 ∈ ValuationSpectrum.basicOpenFinset (T.image φ) (φ s)
    rw [← Set.mem_preimage, ValuationSpectrum.comap_preimage_basicOpenFinset]

/-- Every adic homomorphism `φ : A →+* B` between Huber rings induces a spectral map
`Cont(B) → Cont(A)`. -/
theorem isSpectralMap_contComap_of_isAdicHom
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {φ : A →+* B} (hφ : Huber.IsAdicHom φ) :
    IsSpectralMap (contComap φ hφ.continuous) := by
  refine TauCeti.isSpectralMap_of_isTopologicalBasis
    (isTopologicalBasis_contRationalFamily (A := A))
    (continuous_contComap φ hφ.continuous) fun U hU ↦ ?_
  exact isCompact_of_mem_contRationalFamily (contComap_preimage_mem_contRationalFamily hφ hU)

/-- Every Huber pair morphism `f : S → T` whose underlying ring map is adic induces a spectral map
`f.spaComap : Spa(B, B⁺) → Spa(A, A⁺)`. -/
theorem isSpectralMap_spaComap_of_isAdicHom
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom) :
    IsSpectralMap f.spaComap := by
  refine TauCeti.isSpectralMap_of_isTopologicalBasis
    (ValuationSpectrum.isTopologicalBasis_spaRationalFamily S.plus)
    f.continuous_spaComap fun U hU ↦ ?_
  rw [Huber.Pair.Hom.spaComap_def]
  have hpre : ValuationSpectrum.spaComap f.toRingHom f.continuous_toRingHom
      S.plus T.plus f.map_mem_plus ⁻¹' U ∈ ValuationSpectrum.spaRationalFamily T.plus :=
    ValuationSpectrum.spaComap_preimage_mem_spaRationalFamily f.toRingHom f.continuous_toRingHom
      S.plus T.plus f.map_mem_plus (fun J hJ ↦ hf.isOpen_map hJ) hU
  exact ValuationSpectrum.isCompact_of_mem_spaRationalFamily hpre

/-- Preimage of a constructible set under `f.spaComap` is constructible when `f.toRingHom` is
adic. -/
theorem isConstructible_preimage_spaComap
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom)
    {U : Set (ValuationSpectrum.spa S.plus)} (hU : IsConstructible U) :
    IsConstructible (f.spaComap ⁻¹' U) :=
  (isSpectralMap_spaComap_of_isAdicHom f hf).isConstructible_preimage hU

/-- Preimage of a pro-constructible set under `f.spaComap` is pro-constructible when `f.toRingHom`
is adic. -/
theorem isProConstructible_preimage_spaComap
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom)
    {U : Set (ValuationSpectrum.spa S.plus)} (hU : TauCeti.IsProConstructible U) :
    TauCeti.IsProConstructible (f.spaComap ⁻¹' U) :=
  hU.preimage (isSpectralMap_spaComap_of_isAdicHom f hf)

/-- Image of a pro-constructible set under `f.spaComap` is pro-constructible when `f.toRingHom`
is adic. -/
theorem isProConstructible_image_spaComap
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom)
    {Z : Set (ValuationSpectrum.spa T.plus)} (hZ : TauCeti.IsProConstructible Z) :
    TauCeti.IsProConstructible (f.spaComap '' Z) :=
  hZ.image (isSpectralMap_spaComap_of_isAdicHom f hf)

/-- **Spectral-constructible closure bridge**: for any Huber pair morphism `f : S → T` whose
underlying ring map is adic and any pro-constructible subset `Z ⊆ Spa(B, B⁺)`, the induced map
`f.spaComap` is a spectral map, `f.spaComap '' Z` is pro-constructible in `Spa(A, A⁺)`, and its
closure in `Spa(A, A⁺)` coincides with the set of specializations of points in `f.spaComap '' Z`. -/
theorem spectralSpace_constructible_closure_bridge
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom)
    {Z : Set (ValuationSpectrum.spa T.plus)} (hZ : TauCeti.IsProConstructible Z) :
    IsSpectralMap f.spaComap ∧
      TauCeti.IsProConstructible (f.spaComap '' Z) ∧
      closure (f.spaComap '' Z) = {y | ∃ x ∈ f.spaComap '' Z, x ⤳ y} := by
  have hspec := isSpectralMap_spaComap_of_isAdicHom f hf
  have himg := hZ.image hspec
  exact ⟨hspec, himg, himg.closure_eq_setOfPred_specializes⟩

/-- The image of a pro-constructible subset under `f.spaComap` is closed if and only if it is
stable under specialization. -/
theorem isClosed_image_spaComap_iff_stableUnderSpecialization
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom)
    {Z : Set (ValuationSpectrum.spa T.plus)} (hZ : TauCeti.IsProConstructible Z) :
    IsClosed (f.spaComap '' Z) ↔ StableUnderSpecialization (f.spaComap '' Z) :=
  (isProConstructible_image_spaComap f hf hZ).isClosed_iff_stableUnderSpecialization

/-- Every Huber pair morphism with adic underlying ring map induces a continuous map on the
constructible topologies of `Spa`. -/
theorem continuous_withConstructibleTopology_spaComap
    [IsTopologicalRing A] [Huber.IsHuberRing A]
    [IsTopologicalRing B] [Huber.IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B} (f : Huber.Pair.Hom S T)
    (hf : Huber.IsAdicHom f.toRingHom) :
    Continuous[constructibleTopology (ValuationSpectrum.spa T.plus),
      constructibleTopology (ValuationSpectrum.spa S.plus)] f.spaComap :=
  (isSpectralMap_spaComap_of_isAdicHom f hf).continuous_constructibleTopology

/-- On sheafy affinoid adic spaces `AdicSpace.ofPair`, an adic Huber pair morphism
`φ : S → T` induces a spectral map on underlying topological spaces. -/
theorem isSpectralMap_ofPair_comapOfPair
    {A₀ B₀ : Type u}
    [CommRing A₀] [UniformSpace A₀] [IsTopologicalRing A₀] [Huber.IsHuberRing A₀]
    [CommRing B₀] [UniformSpace B₀] [IsTopologicalRing B₀] [Huber.IsHuberRing B₀]
    {S : Huber.Pair A₀} {T : Huber.Pair B₀}
    (hS : Huber.IsSheafyForEveryPresentation S.plus)
    (hT : Huber.IsSheafyForEveryPresentation T.plus)
    (φ : Huber.Pair.Hom S T) (hφ : Huber.IsAdicHom φ.toRingHom) :
    IsSpectralMap (AdicSpace.comapOfPair hS hT φ).hom.base := by
  have heq : ⇑(AdicSpace.comapOfPair hS hT φ).hom.base =
      (AdicSpace.ofPairHomeomorph S hS).symm ∘ φ.spaComap ∘ AdicSpace.ofPairHomeomorph T hT := by
    ext x
    simp only [Function.comp_apply]
    rw [← AdicSpace.ofPairHomeomorph_comapOfPair_apply hS hT φ x, Homeomorph.symm_apply_apply]
  rw [heq]
  have h1 : IsSpectralMap (AdicSpace.ofPairHomeomorph T hT) :=
    (AdicSpace.ofPairHomeomorph T hT).isProperMap.isSpectralMap
  have h2 : IsSpectralMap φ.spaComap := isSpectralMap_spaComap_of_isAdicHom φ hφ
  have h3 : IsSpectralMap (AdicSpace.ofPairHomeomorph S hS).symm :=
    (AdicSpace.ofPairHomeomorph S hS).symm.isProperMap.isSpectralMap
  exact h3.comp (h2.comp h1)

end SpectralConstructibleFunctoriality

/-! ### Section 4: Classical Affinoid Maximal Spectrum to `Spa(A, A°)` -/

/-- In a normed `K`-algebra `A` over a nontrivially normed field `K`, every open ideal of `A`
equals `⊤`. -/
theorem isOpen_ideal_eq_top_of_normedAlgebra (K : Type u) [NontriviallyNormedField K]
    {A : Type v} [NormedCommRing A] [NormedAlgebra K A] {I : Ideal A}
    (hI : IsOpen (I : Set A)) :
    I = ⊤ := by
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hI 0 I.zero_mem
  have h1pos : 0 < ‖(1 : A)‖ + 1 := lt_of_le_of_lt (norm_nonneg (1 : A)) (lt_add_one _)
  obtain ⟨c, hc0, hcr⟩ := NormedField.exists_norm_lt K (div_pos hrpos h1pos)
  have hc_mem : algebraMap K A c ∈ I := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖algebraMap K A c‖ = ‖c • (1 : A)‖ := by rw [Algebra.algebraMap_eq_smul_one]
      _ ≤ ‖c‖ * ‖(1 : A)‖ := norm_smul_le c (1 : A)
      _ ≤ ‖c‖ * (‖(1 : A)‖ + 1) := by gcongr; linarith
      _ < (r / (‖(1 : A)‖ + 1)) * (‖(1 : A)‖ + 1) := by gcongr
      _ = r := div_mul_cancel₀ r (ne_of_gt h1pos)
  have hunit : IsUnit (algebraMap K A c) :=
    (IsUnit.mk0 c (norm_pos_iff.mp hc0)).map (algebraMap K A)
  exact Ideal.eq_top_of_isUnit_mem I hc_mem hunit

section ClassicalMaxSpecToSpa

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section PointValuationBasic

variable {A : Type v} [CommRing A] [Algebra K A]

/-- The `ℝ≥0`-valued multiplicative non-Archimedean valuation attached to a classical maximal
ideal `x : MaximalSpectrum A` via `pointNorm K x`. -/
noncomputable def pointValuation (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) :
    Valuation A ℝ≥0 where
  toFun f := ⟨TauCeti.pointNorm K x f, TauCeti.pointNorm_nonneg f⟩
  map_zero' := by ext; exact TauCeti.pointNorm_zero
  map_one' := by ext; exact TauCeti.pointNorm_one
  map_mul' f g := by ext; exact hA.pointNorm_mul x f g
  map_add_le_max' f g := by
    change TauCeti.pointNorm K x (f + g) ≤ max (TauCeti.pointNorm K x f) (TauCeti.pointNorm K x g)
    exact hA.pointNorm_add_le x f g

/-- Evaluation of `pointValuation hA x` as a real number equals `pointNorm K x`. -/
@[simp]
theorem coe_pointValuation_apply (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) (f : A) :
    ((pointValuation hA x f : ℝ≥0) : ℝ) = TauCeti.pointNorm K x f := by
  rfl

/-- Inequality comparison for `pointValuation hA x` coincides with `pointNorm K x`. -/
@[simp]
theorem pointValuation_le_iff (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) (f g : A) :
    pointValuation hA x f ≤ pointValuation hA x g ↔
      TauCeti.pointNorm K x f ≤ TauCeti.pointNorm K x g := by
  rfl

/-- The support ideal of `pointValuation hA x` is the maximal ideal `x.asIdeal`. -/
@[simp]
theorem supp_pointValuation (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) :
    (pointValuation hA x).supp = x.asIdeal := by
  ext f
  rw [Valuation.mem_supp_iff, ← NNReal.coe_eq_zero, coe_pointValuation_apply,
    hA.pointNorm_eq_zero_iff]

end PointValuationBasic

section NormedAffinoidBridge

variable {A : Type v} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A]

/-- Every classical point valuation `pointValuation hA x` is continuous on the normed affinoid
`K`-algebra `A`. -/
theorem isContinuous_pointValuation (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) :
    (pointValuation hA x).IsContinuous := by
  apply Valuation.isContinuous_of_forall_isOpen_lt
  intro γ
  rw [Metric.isOpen_iff]
  intro a ha
  have hγpos : 0 < (γ : ℝ) := lt_of_le_of_lt (TauCeti.pointNorm_nonneg a) ha
  refine ⟨(γ : ℝ), hγpos, fun b hb ↦ ?_⟩
  change TauCeti.pointNorm K x b < (γ : ℝ)
  have hsub : b = (b - a) + a := by abel
  calc
    TauCeti.pointNorm K x b = TauCeti.pointNorm K x ((b - a) + a) := by rw [← hsub]
    _ ≤ max (TauCeti.pointNorm K x (b - a)) (TauCeti.pointNorm K x a) := hA.pointNorm_add_le x _ _
    _ < (γ : ℝ) := max_lt_iff.mpr
      ⟨lt_of_le_of_lt (hA.pointNorm_le_norm x (b - a)) (by simpa [dist_eq_norm] using hb), ha⟩

/-- Every power-bounded element of a normed affinoid `K`-algebra has valuation at most `1` under
`pointValuation hA x`. -/
theorem pointValuation_le_one_of_isPowerBounded (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) {a : A} (ha : Huber.IsPowerBounded a) :
    pointValuation hA x a ≤ 1 := by
  change TauCeti.pointNorm K x a ≤ 1
  exact (hA.isPowerBounded_iff_forall_pointNorm_le_one).mp ha x

/-- The canonical embedding of the classical affinoid maximal spectrum `Sp(A) = MaximalSpectrum A`
into Huber's continuous valuation spectrum `Spa(A, A°)`. -/
noncomputable def classicalMaxSpecToSpa (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) :
    ValuationSpectrum.spa (Huber.powerBoundedSubring A) :=
  ⟨ValuationSpectrum.ofValuation (pointValuation hA x),
    (ValuationSpectrum.mem_spa_iff (Huber.powerBoundedSubring A) _).mpr
      ⟨(ValuationSpectrum.isContinuous_ofValuation_iff _).mpr (isContinuous_pointValuation hA x),
        fun a ha ↦ by
          rw [ValuationSpectrum.vle_ofValuation, map_one]
          exact pointValuation_le_one_of_isPowerBounded hA x
            (Huber.mem_powerBoundedSubring.mp ha)⟩⟩

/-- Underlying valuation-spectrum point of `classicalMaxSpecToSpa`. -/
@[simp]
theorem classicalMaxSpecToSpa_val (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) :
    (classicalMaxSpecToSpa hA x).1 =
      ValuationSpectrum.ofValuation (pointValuation hA x) := by
  rfl

/-- Valuation inequality characterization for `classicalMaxSpecToSpa`. -/
@[simp]
theorem classicalMaxSpecToSpa_vle_iff (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) (f g : A) :
    (classicalMaxSpecToSpa hA x).1.toValuativeRel.vle f g ↔
      TauCeti.pointNorm K x f ≤ TauCeti.pointNorm K x g := by
  rw [classicalMaxSpecToSpa_val, ValuationSpectrum.vle_ofValuation,
    pointValuation_le_iff]

/-- The support prime ideal of `classicalMaxSpecToSpa hA x` is `x.asIdeal`. -/
theorem classicalMaxSpecToSpa_supp (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) :
    (classicalMaxSpecToSpa hA x).1.supp = x.asIdeal := by
  rw [classicalMaxSpecToSpa_val, ValuationSpectrum.supp_ofValuation,
    supp_pointValuation]

/-- **Classical-to-adic continuous valuation bridge**: every classical maximal ideal
`x : MaximalSpectrum A` defines a continuous valuation `pointValuation hA x` whose
valuation-spectrum point lies in `Spa(A, A°)` with support `x.asIdeal`, and
`classicalMaxSpecToSpa hA` is injective. -/
theorem classicalMaxSpec_to_spa_continuousVal (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) :
    (pointValuation hA x).IsContinuous ∧
      ValuationSpectrum.ofValuation (pointValuation hA x) ∈
        ValuationSpectrum.spa (Huber.powerBoundedSubring A) ∧
      (classicalMaxSpecToSpa hA x).1.supp = x.asIdeal :=
  ⟨isContinuous_pointValuation hA x, (classicalMaxSpecToSpa hA x).2,
    classicalMaxSpecToSpa_supp hA x⟩

/-- The map `classicalMaxSpecToSpa hA : MaximalSpectrum A → Spa(A, A°)` is injective. -/
theorem classicalMaxSpecToSpa_injective (hA : IsAffinoidAlgebra K A) :
    Function.Injective (classicalMaxSpecToSpa hA) := by
  intro x y hxy
  apply MaximalSpectrum.ext
  have hsupp := congrArg
    (fun v : ValuationSpectrum.spa (Huber.powerBoundedSubring A) ↦ v.1.supp) hxy
  simpa [classicalMaxSpecToSpa_supp] using hsupp

/-- Every classical valuation point lies in `Spa(A, A⁺)` for every ring of integral elements
`A⁺`. -/
theorem classicalMaxSpecToSpa_mem_spa_of_isRingOfIntegralElements
    (hA : IsAffinoidAlgebra K A) {Aplus : Subring A}
    (hAplus : Huber.IsRingOfIntegralElements Aplus) (x : MaximalSpectrum A) :
    (classicalMaxSpecToSpa hA x).1 ∈ ValuationSpectrum.spa Aplus := by
  have : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
  exact (powerBounded_ringOfIntegralElements_subset hAplus).2
    (classicalMaxSpecToSpa hA x).2

/-- Preimage of an adic rational subset `R(T / g)` in `Spa(A, A°)` under
`classicalMaxSpecToSpa hA` is the classical rational domain `rationalDomain K g f`. -/
theorem classicalMaxSpecToSpa_preimage_rationalSubset
    [DecidableEq A] (hA : IsAffinoidAlgebra K A) {m : ℕ} (g : A) (f : Fin m → A) :
    classicalMaxSpecToSpa hA ⁻¹'
        (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset (Huber.powerBoundedSubring A)
          (Finset.univ.image f) g : Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))) =
      TauCeti.rationalDomain K g f := by
  ext x
  simp only [Set.mem_preimage, ValuationSpectrum.mem_rationalSubset_iff,
    classicalMaxSpecToSpa_vle_iff, TauCeti.mem_rationalDomain]
  have hx := (classicalMaxSpecToSpa hA x).2
  constructor
  · rintro ⟨_, hle, hnz⟩
    refine ⟨fun hg ↦ hnz ?_, fun i ↦ hle (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
    rw [hg, TauCeti.pointNorm_zero]
  · rintro ⟨hnz, hle⟩
    refine ⟨hx, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      exact hle i
    · intro hle0
      rw [TauCeti.pointNorm_zero] at hle0
      exact hnz (le_antisymm hle0 (TauCeti.pointNorm_nonneg g))

/-- Preimage of the adic Laurent open `{|f| ≤ 1}` under `classicalMaxSpecToSpa`
is the classical Laurent locus `{x | pointNorm K x f ≤ 1}`. -/
theorem classicalMaxSpecToSpa_preimage_laurentCoverOpen_true
    (hA : IsAffinoidAlgebra K A) (f : A) :
    classicalMaxSpecToSpa hA ⁻¹'
        (ValuationSpectrum.laurentCoverOpen (Huber.powerBoundedSubring A) f true :
          Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))) =
      {x : MaximalSpectrum A | TauCeti.pointNorm K x f ≤ 1} := by
  classical
  ext x
  change classicalMaxSpecToSpa hA x ∈
      ValuationSpectrum.spaBasicOpen (Huber.powerBoundedSubring A) {f, 1} 1 ↔
    TauCeti.pointNorm K x f ≤ 1
  simp only [ValuationSpectrum.mem_spaBasicOpen, ValuationSpectrum.mem_rationalSubset_iff,
    Finset.mem_insert, Finset.mem_singleton, classicalMaxSpecToSpa_vle_iff,
    TauCeti.pointNorm_one, TauCeti.pointNorm_zero]
  have hx := (classicalMaxSpecToSpa hA x).2
  constructor
  · rintro ⟨_, hle, _⟩
    exact hle f (Or.inl rfl)
  · intro hf
    refine ⟨hx, ?_, by norm_num⟩
    rintro t (rfl | rfl)
    · exact hf
    · rw [TauCeti.pointNorm_one]

/-- Preimage of the adic Laurent open `{|f| ≥ 1}` under `classicalMaxSpecToSpa`
is the classical Laurent locus `{x | 1 ≤ pointNorm K x f}`. -/
theorem classicalMaxSpecToSpa_preimage_laurentCoverOpen_false
    (hA : IsAffinoidAlgebra K A) (f : A) :
    classicalMaxSpecToSpa hA ⁻¹'
        (ValuationSpectrum.laurentCoverOpen (Huber.powerBoundedSubring A) f false :
          Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))) =
      {x : MaximalSpectrum A | 1 ≤ TauCeti.pointNorm K x f} := by
  ext x
  change classicalMaxSpecToSpa hA x ∈
      ValuationSpectrum.spaBasicOpen (Huber.powerBoundedSubring A) {1} f ↔
    1 ≤ TauCeti.pointNorm K x f
  simp only [ValuationSpectrum.mem_spaBasicOpen, ValuationSpectrum.mem_rationalSubset_iff,
    Finset.mem_singleton, classicalMaxSpecToSpa_vle_iff, TauCeti.pointNorm_zero]
  have hx := (classicalMaxSpecToSpa hA x).2
  constructor
  · rintro ⟨_, hle, _⟩
    simpa [TauCeti.pointNorm_one] using hle 1 rfl
  · intro hf
    refine ⟨hx, ?_, by linarith⟩
    rintro t rfl
    simpa [TauCeti.pointNorm_one] using hf

/-- For a normed affinoid `K`-algebra `A`, the preimage of any rational subset in
`spaRationalFamily (powerBoundedSubring A)` under `classicalMaxSpecToSpa hA`
is a classical rational domain in `MaximalSpectrum A`. -/
theorem isRationalDomain_preimage_classicalMaxSpec_of_mem_spaRationalFamily
    (hA : IsAffinoidAlgebra K A)
    {U : Set (ValuationSpectrum.spa (Huber.powerBoundedSubring A))}
    (hU : U ∈ ValuationSpectrum.spaRationalFamily (Huber.powerBoundedSubring A)) :
    TauCeti.IsRationalDomain K (classicalMaxSpecToSpa hA ⁻¹' U) := by
  obtain ⟨T, s, hT, rfl⟩ := ValuationSpectrum.mem_spaRationalFamily_iff.mp hU
  have hTtop : Ideal.span (T : Set A) = ⊤ := isOpen_ideal_eq_top_of_normedAlgebra K hT
  classical
  let e : Fin T.card ≃ T := T.equivFin.symm
  let f : Fin T.card → A := fun i ↦ (e i).1
  have hspan : Ideal.span (insert s (Set.range f)) = ⊤ := by
    rw [eq_top_iff, ← hTtop]
    apply Ideal.span_mono
    intro a ha
    right
    exact ⟨e.symm ⟨a, ha⟩, by simp [f]⟩
  have hpre : classicalMaxSpecToSpa hA ⁻¹'
      (Subtype.val ⁻¹' ValuationSpectrum.rationalSubset (Huber.powerBoundedSubring A) T s) =
      TauCeti.rationalDomain K s f := by
    ext x
    simp only [Set.mem_preimage, ValuationSpectrum.mem_rationalSubset_iff,
      classicalMaxSpecToSpa_vle_iff, TauCeti.mem_rationalDomain]
    have hx := (classicalMaxSpecToSpa hA x).2
    constructor
    · rintro ⟨_, hle, hnz⟩
      refine ⟨fun hs ↦ hnz ?_, fun i ↦ hle (f i) (e i).2⟩
      rw [hs, TauCeti.pointNorm_zero]
    · rintro ⟨hnz, hle⟩
      refine ⟨hx, fun t ht ↦ ?_, fun hle0 ↦ ?_⟩
      · simpa [f] using hle (e.symm ⟨t, ht⟩)
      · rw [TauCeti.pointNorm_zero] at hle0
        exact hnz (le_antisymm hle0 (TauCeti.pointNorm_nonneg s))
  rw [hpre]
  exact TauCeti.isRationalDomain_rationalDomain hspan

/-- `classicalMaxSpecToSpa hA` is continuous from the rational-canonical topology
on `MaximalSpectrum A` to `Spa(A, A°)`. -/
theorem continuous_classicalMaxSpecToSpa_rationalCanonicalTopology
    (hA : IsAffinoidAlgebra K A) :
    @Continuous _ _ (AffinoidSubdomain.rationalCanonicalTopology K A) _
      (classicalMaxSpecToSpa hA) := by
  have : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
  have : Fact (IsAffinoidAlgebra K A) := ⟨hA⟩
  have hB := ValuationSpectrum.isTopologicalBasis_spaRationalFamily (A := A)
    (Huber.powerBoundedSubring A)
  rw [@continuous_def _ _ (AffinoidSubdomain.rationalCanonicalTopology K A) _]
  intro s hs
  rw [@isOpen_iff_forall_mem_open _ (AffinoidSubdomain.rationalCanonicalTopology K A)]
  intro x hx
  obtain ⟨U, hU, hxU, hUs⟩ := hB.isOpen_iff.mp hs (classicalMaxSpecToSpa hA x) hx
  refine ⟨classicalMaxSpecToSpa hA ⁻¹' U, Set.preimage_mono hUs, ?_, hxU⟩
  exact (AffinoidSubdomain.isClopen_rationalCanonicalTopology_of_isRationalDomain
    (isRationalDomain_preimage_classicalMaxSpec_of_mem_spaRationalFamily hA hU)).2

/-- `classicalMaxSpecToSpa hA` is continuous from the affinoid-canonical topology
on `MaximalSpectrum A` to `Spa(A, A°)`. -/
theorem continuous_classicalMaxSpecToSpa_canonicalTopology
    (hA : IsAffinoidAlgebra K A) :
    @Continuous _ _ (AffinoidSubdomain.canonicalTopology K A) _
      (classicalMaxSpecToSpa hA) := by
  have : Fact (IsAffinoidAlgebra K A) := ⟨hA⟩
  rw [@continuous_def _ _ (AffinoidSubdomain.canonicalTopology K A) _]
  intro s hs
  exact AffinoidSubdomain.isOpen_canonicalTopology_of_isOpen_rationalCanonicalTopology
    (@Continuous.isOpen_preimage _ _ (AffinoidSubdomain.rationalCanonicalTopology K A) _ _
      (continuous_classicalMaxSpecToSpa_rationalCanonicalTopology hA) s hs)

section Functoriality

variable {B : Type w} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B]

/-- Every `K`-algebra homomorphism `φ : A →ₐ[K] B` between normed affinoid `K`-algebras induces
a Huber pair morphism `(A, A°) → (B, B°)`. -/
noncomputable def affinoidAlgHomPairHom
    [Huber.IsHuberRing A] [Huber.IsHuberRing B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    Huber.Pair.Hom (Huber.Pair.powerBounded A) (Huber.Pair.powerBounded B) :=
  have : IsNoetherianRing A := hA.isNoetherianRing
  { toRingHom := φ.toRingHom
    continuous_toRingHom := hB.continuous_algHom φ
    map_mem_plus := fun a ha ↦ by
      rw [Huber.Pair.powerBounded_plus, Huber.mem_powerBoundedSubring] at ha ⊢
      exact hB.isPowerBounded_map φ ha }

/-- The underlying ring homomorphism of `affinoidAlgHomPairHom` is `φ.toRingHom`. -/
@[simp]
theorem affinoidAlgHomPairHom_toRingHom
    [Huber.IsHuberRing A] [Huber.IsHuberRing B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    (affinoidAlgHomPairHom hA hB φ).toRingHom = φ.toRingHom := by
  rfl

/-- Every `K`-algebra homomorphism between normed affinoid `K`-algebras is an adic Huber ring
homomorphism. -/
theorem isAdicHom_affinoidAlgHom
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    Huber.IsAdicHom φ.toRingHom := by
  have : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
  have : Huber.IsTateRing B := Huber.IsTateRing.of_normedAlgebra K B
  have : IsNoetherianRing A := hA.isNoetherianRing
  exact Huber.IsAdicHom.of_isTateRing (hB.continuous_algHom φ)

/-- The induced map `(affinoidAlgHomPairHom hA hB φ).spaComap : Spa(B, B°) → Spa(A, A°)` is a
spectral map. -/
theorem isSpectralMap_affinoidAlgHom_spaComap
    [Huber.IsHuberRing A] [Huber.IsHuberRing B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) :
    IsSpectralMap (affinoidAlgHomPairHom hA hB φ).spaComap :=
  isSpectralMap_spaComap_of_isAdicHom (affinoidAlgHomPairHom hA hB φ)
    (isAdicHom_affinoidAlgHom hA hB φ)

/-- **Naturality of the classical-to-adic bridge**: for every `K`-algebra homomorphism
`φ : A →ₐ[K] B` between normed affinoid `K`-algebras and every `y : MaximalSpectrum B`,
`spaComap` sends the classical point valuation at `y` to the classical point valuation at
`hB.maximalSpectrumComap φ y`. -/
theorem classicalMaxSpecToSpa_natural
    [Huber.IsHuberRing A] [Huber.IsHuberRing B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B)
    (y : MaximalSpectrum B) :
    ((affinoidAlgHomPairHom hA hB φ).spaComap
      (show ValuationSpectrum.spa (Huber.Pair.powerBounded B).plus from
        ⟨(classicalMaxSpecToSpa hB y).1, by
          rw [Huber.Pair.powerBounded_plus]
          exact (classicalMaxSpecToSpa hB y).2⟩)).1 =
      (classicalMaxSpecToSpa hA (hB.maximalSpectrumComap φ y)).1 := by
  rw [Huber.Pair.Hom.spaComap_val, affinoidAlgHomPairHom_toRingHom,
    classicalMaxSpecToSpa_val, classicalMaxSpecToSpa_val,
    ValuationSpectrum.comap_ofValuation]
  apply ValuationSpectrum.ofValuation_eq_of_isEquiv
  intro a b
  change TauCeti.pointNorm K y (φ a) ≤ TauCeti.pointNorm K y (φ b) ↔
    TauCeti.pointNorm K (hB.maximalSpectrumComap φ y) a ≤
      TauCeti.pointNorm K (hB.maximalSpectrumComap φ y) b
  rw [hB.pointNorm_maximalSpectrumComap φ y a, hB.pointNorm_maximalSpectrumComap φ y b]

end Functoriality

end NormedAffinoidBridge

end ClassicalMaxSpecToSpa

/-! ### Section 5: Non-Vacuity Witnesses on `K` and the One-Dimensional Tate Algebra -/

section NonVacuityWitnesses

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Non-vacuity of `contRationalFamily` on any complete nontrivially normed ultrametric field
`K`. -/
theorem nonempty_contRationalFamily_nontriviallyNormedField :
    (contRationalFamily K).Nonempty ∧
      (ValuationSpectrum.spa (Huber.powerBoundedSubring K)).Nonempty := by
  refine ⟨⟨Set.univ, univ_mem_contRationalFamily K⟩, ?_⟩
  have hK : IsAffinoidAlgebra K K := TauCeti.isAffinoidAlgebra_self
  have hmax : Nonempty (MaximalSpectrum K) := ⟨⟨⊥, Ideal.bot_isMaximal⟩⟩
  exact ⟨classicalMaxSpecToSpa hK hmax.some,
    (classicalMaxSpecToSpa hK hmax.some).2⟩

/-- Non-vacuity and separation witness on the one-dimensional Tate algebra `T₁ = K⟨X₀⟩`: there
exist two distinct classical maximal ideals whose images in `Spa(T₁, T₁°)` are distinct continuous
valuations separated by the Laurent rational subset `{|X₀| ≥ 1}`. -/
theorem exists_distinct_classicalMaxSpecToSpa_tateOne :
    let T₁ := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
    have hT₁ : IsAffinoidAlgebra K T₁ :=
      (PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate (K := K) (σ := Fin 1)).out
    ∃ x y : MaximalSpectrum T₁,
      classicalMaxSpecToSpa hT₁ x ≠ classicalMaxSpecToSpa hT₁ y := by
  intro T₁ hT₁
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  have hx0 : ∃ x : MaximalSpectrum T₁,
      TauCeti.pointNorm K x ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_X _ 0⟩ = 0 := by
    let ev0 : T₁ →+* K := MvPowerSeries.restrictedEval₂ (RingHom.id K) (fun _ : Fin 1 ↦ (0 : K))
      (fun _ ↦ le_rfl) (fun _ ↦ by simp)
    have hsurj : Function.Surjective ev0 := fun a ↦
      ⟨algebraMap K T₁ a, MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ a⟩
    have hmax : (RingHom.ker ev0).IsMaximal := RingHom.ker_isMaximal_of_surjective ev0 hsurj
    refine ⟨⟨RingHom.ker ev0, hmax⟩, ?_⟩
    rw [hT₁.pointNorm_eq_zero_iff]
    change ev0 ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_X _ 0⟩ = 0
    exact MvPowerSeries.restrictedEval₂_X _ _ _ _ 0
  obtain ⟨x, hx⟩ := hx0
  obtain ⟨y, hy⟩ := TauCeti.exists_point_pointNorm_X_pow_eq (K := K) (c := c) hc1 (k := 1) le_rfl
  rw [pow_one] at hy
  refine ⟨x, y, fun hxy ↦ ?_⟩
  have hneq : x ≠ y := fun h ↦ by
    rw [h, hy] at hx
    exact (ne_of_gt hc0) hx
  exact hneq (classicalMaxSpecToSpa_injective hT₁ hxy)

end NonVacuityWitnesses

end RigidGeometry.AdicTateInterop
