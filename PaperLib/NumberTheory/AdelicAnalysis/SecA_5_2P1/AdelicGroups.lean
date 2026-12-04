/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Archimedean
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.DiscreteQuotient
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.LocallyProfinite
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Operations
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

/-!
# $D'$- and $D''$-Sequences on Adelic and Idelic Groups of Number Fields

This module establishes the existence of open symmetric $D'$-sequences and open symmetric
$D''$-sequences (whose auxiliary sets are open, symmetric, and contain the identity) for arbitrary
Haar measures on the standard adelic and idelic locally compact abelian groups of a number field
`K`:

1. **Additive adeles and the adele class group**: `InfiniteAdeleRing K`, `AdeleRing (𝓞 K) K`, and
   the compact quotient `AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K`.
2. **Ideles and norm-$1$ ideles**: `IdeleGroup (𝓞 K) K` and `(ideleNorm (K := K)).ker`.
3. **Idele class group and norm-$1$ idele class group**: `IdeleClassGroup (𝓞 K) K` and the
   compact subgroup `TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K`, via the discreteness of
   the principal ideles `IdeleGroup.principalSubgroup (𝓞 K) K` and the topological isomorphism
   `(ideleNorm (K := K)).ker ⧸ principalSubgroupNormOne K ≃ₜ* IdeleClassGroup.normOne K`.
4. **$S$-ideles, norm-$1$ $S$-ideles, and $S$-idele class groups**: for any set `S` of finite
   places of `K`, the open subgroup `TauCeti.GlobalNumberFields.sIdeles K S`, its norm-$1$
   subgroup `sIdelesNormOne K S`, and their discrete quotients `sIdeleClassGroup K S` and
   `sIdeleClassGroupNormOne K S`.
5. **Truncated $S$-ideles and norm-$1$ truncated $S$-ideles**: for any finite set `S` of finite
   places of `K`, `truncatedSIdeles K S` $= \prod_{w \mid \infty} K_w^\times \times
   \prod_{v \in S} K_v^\times$ and its norm-$1$ kernel `truncatedSIdelesNormOne K S`.

## Main declarations

- `MeasureTheory.secondCountableTopology_infiniteAdeleRing`,
  `MeasureTheory.secondCountableTopology_adeleRing`,
  `MeasureTheory.secondCountableTopology_adeleClassGroup`,
  `MeasureTheory.secondCountableTopology_ideleGroup`,
  `MeasureTheory.secondCountableTopology_ideleGroup_normOne`,
  `MeasureTheory.secondCountableTopology_ideleClassGroup`,
  `MeasureTheory.secondCountableTopology_ideleClassGroup_normOne`,
  `MeasureTheory.discreteTopology_ideleGroup_principalSubgroup`.
- `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_infiniteAdeleRing`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_infiniteAdeleRing`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_adeleRing`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_adeleRing`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_adeleClassGroup`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_adeleClassGroup`.
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_ideleGroup`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_ideleGroup`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_ideleGroup_normOne`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_ideleGroup_normOne`.
- `MeasureTheory.principalSubgroupNormOne`,
  `MeasureTheory.ideleGroupNormOneQuotientEquivNormOne`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_ideleClassGroup`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_ideleClassGroup_normOne`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup_normOne`.
- `MeasureTheory.isOpen_sIdeles`, `MeasureTheory.sIdelesNormOne`,
  `MeasureTheory.principalSIdeles`, `MeasureTheory.principalSIdelesNormOne`,
  `MeasureTheory.sIdeleClassGroup`, `MeasureTheory.sIdeleClassGroupNormOne`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_sIdeles`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_sIdeles`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_sIdelesNormOne`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_sIdelesNormOne`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_sIdeleClassGroup`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroup`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_sIdeleClassGroupNormOne`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroupNormOne`.
- `MeasureTheory.truncatedSIdeles`, `MeasureTheory.truncatedSIdeleNorm`,
  `MeasureTheory.truncatedSIdelesNormOne`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_truncatedSIdeles`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdeles`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_truncatedSIdelesNormOne`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdelesNormOne`.

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis II*, Springer, 1970, Chapter XI, §44.50.
- J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter VI, §1.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set Topology
open TauCeti.GlobalNumberFields
open scoped ENNReal NNReal Pointwise NumberField

namespace MeasureTheory

/-! ### Internal transfer helpers -/

section Helpers

@[to_additive exists_addDPrime_of_addDDoublePrime]
private lemma exists_dPrime_of_dDoublePrime {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G}
    (h : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  obtain ⟨U, _, hUV, hoU, hsU, _, _, _⟩ := h
  exact ⟨U, hUV.isDPrimeSequence, hoU, hsU⟩

@[to_additive exists_addDDP_of_continuousAddEquiv]
private lemma exists_ddp_of_continuousMulEquiv
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hG : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence ν U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : H) ∈ V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV, h1V⟩ := hG
  have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have himg_inv : ∀ s : Set G, (e '' s)⁻¹ = e '' s⁻¹ := fun s ↦ by
    ext y; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, Set.inv_mem_inv.mpr ha, by rw [map_inv, hae, inv_inv]⟩,
      fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, ha, by rw [map_inv, hae]⟩⟩
  refine ⟨fun k ↦ e '' U k, fun k ↦ e '' V k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ.map e) ν).mpr (hUV.map_continuousMulEquiv e),
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoU k), fun k ↦ by rw [himg_inv, hsU k],
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoV k), fun k ↦ by rw [himg_inv, hsV k],
    fun k ↦ ⟨1, h1V k, map_one e⟩⟩

/-- Auxiliary predicate: a topological group admits an open symmetric $D''$-sequence with open
symmetric auxiliary sets containing the identity, for every Borel measurable space and Haar
measure. -/
@[to_additive HasOpenSymmetricAddDDP]
private def HasOpenSymmetricDDP (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k

@[to_additive hasOpenSymmetricAddDDP_of_continuousAddEquiv]
private lemma hasOpenSymmetricDDP_of_continuousMulEquiv
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    (e : G ≃ₜ* H) (hG : HasOpenSymmetricDDP G) : HasOpenSymmetricDDP H := by
  intro _ _ ν _
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  exact exists_ddp_of_continuousMulEquiv e μ ν (hG μ)

@[to_additive hasOpenSymmetricAddDDP_prod]
private lemma hasOpenSymmetricDDP_prod
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [SecondCountableTopology G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂]
    (h₁ : HasOpenSymmetricDDP G₁) (h₂ : HasOpenSymmetricDDP G₂) :
    HasOpenSymmetricDDP (G₁ × G₂) := by
  intro m hB ν _
  let _ : MeasurableSpace G₁ := borel G₁
  have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace G₂ := borel G₂
  have _ : BorelSpace G₂ := ⟨rfl⟩
  have hB' : @BorelSpace (G₁ × G₂) _ Prod.instMeasurableSpace := Prod.borelSpace
  have hEq : m = Prod.instMeasurableSpace := hB.measurable_eq.trans hB'.measurable_eq.symm
  subst hEq
  let μ₁ : Measure G₁ := Measure.haar
  let μ₂ : Measure G₂ := Measure.haar
  obtain ⟨U₁, V₁, hUV₁, hoU₁, hsU₁, hoV₁, hsV₁, h1V₁⟩ := h₁ μ₁
  obtain ⟨U₂, V₂, hUV₂, hoU₂, hsU₂, hoV₂, hsV₂, h1V₂⟩ := h₂ μ₂
  have hinv : ∀ (s₁ : Set G₁) (s₂ : Set G₂), (s₁ ×ˢ s₂)⁻¹ = s₁⁻¹ ×ˢ s₂⁻¹ := fun _ _ ↦ by
    ext ⟨_, _⟩; simp
  refine ⟨fun k ↦ U₁ k ×ˢ U₂ k, fun k ↦ V₁ k ×ˢ V₂ k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ₁.prod μ₂) ν).mpr (hUV₁.prod hUV₂),
    fun k ↦ (hoU₁ k).prod (hoU₂ k), fun k ↦ by rw [hinv, hsU₁ k, hsU₂ k],
    fun k ↦ (hoV₁ k).prod (hoV₂ k), fun k ↦ by rw [hinv, hsV₁ k, hsV₂ k],
    fun k ↦ ⟨h1V₁ k, h1V₂ k⟩⟩

@[to_additive hasOpenSymmetricAddDDP_pi]
private lemma hasOpenSymmetricDDP_pi
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    (hG : ∀ i, HasOpenSymmetricDDP (G i)) : HasOpenSymmetricDDP (∀ i, G i) := by
  intro m hB ν _
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, MeasurableSpace (G i) := fun i ↦ borel (G i)
  have _ : ∀ i, BorelSpace (G i) := fun _ ↦ ⟨rfl⟩
  have hB' : @BorelSpace (∀ i, G i) _ MeasurableSpace.pi := Pi.borelSpace
  have hEq : m = MeasurableSpace.pi := hB.measurable_eq.trans hB'.measurable_eq.symm
  subst hEq
  let μ : ∀ i, Measure (G i) := fun _ ↦ Measure.haar
  choose U V hUV hoU hsU hoV hsV h1V using fun i ↦ hG i (μ i)
  have hpi_inv : ∀ s : ∀ i, Set (G i), (Set.univ.pi s)⁻¹ = Set.univ.pi (fun i ↦ (s i)⁻¹) :=
    fun _ ↦ by ext x; simp
  refine ⟨fun k ↦ Set.univ.pi fun i ↦ U i k, fun k ↦ Set.univ.pi fun i ↦ V i k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (Measure.pi μ) ν).mpr
      (IsDDoublePrimeSequence.pi hUV),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoU i k,
    fun k ↦ by rw [hpi_inv]; exact congrArg Set.univ.pi (funext fun i ↦ hsU i k),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoV i k,
    fun k ↦ by rw [hpi_inv]; exact congrArg Set.univ.pi (funext fun i ↦ hsV i k),
    fun k i _ ↦ h1V i k⟩

private lemma hasOpenSymmetricDDP_of_openSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) (hH : HasOpenSymmetricDDP H) : HasOpenSymmetricDDP G :=
  fun μ _ ↦ (exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff H μ).mpr
    (hH (μ.comap ((↑) : H → G)))

private lemma hasOpenSymmetricDDP_to_openSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : OpenSubgroup G) (hG : HasOpenSymmetricDDP G) : HasOpenSymmetricDDP H := by
  intro m hB μ _
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hB' : @BorelSpace H _ Subtype.instMeasurableSpace := Subtype.borelSpace _
  have hEq : m = Subtype.instMeasurableSpace := hB.measurable_eq.trans hB'.measurable_eq.symm
  subst hEq
  let ν : Measure G := Measure.haar
  have _ : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact exists_ddp_of_continuousMulEquiv (ContinuousMulEquiv.refl H)
    (ν.comap ((↑) : H → G)) μ
    ((exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff H ν).mp (hG ν))

@[to_additive hasOpenSymmetricAddDDP_quotientAddGroup]
private lemma hasOpenSymmetricDDP_quotientGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (H : Subgroup G) [DiscreteTopology H] (hG : HasOpenSymmetricDDP G) :
    HasOpenSymmetricDDP (G ⧸ H) := by
  intro _ _ ν _
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  exact (exists_open_symmetric_isDDoublePrimeSequence_one_mem_quotientGroup_iff μ H ν).mp (hG μ)

private def prodCongrMul {A B C D : Type*} [Mul A] [Mul B] [Mul C] [Mul D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (e₁ : A ≃ₜ* C) (e₂ : B ≃ₜ* D) : A × B ≃ₜ* C × D where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun p := (e₁.symm p.1, e₂.symm p.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv p := Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)
  map_mul' p q := Prod.ext (map_mul e₁ p.1 q.1) (map_mul e₂ p.2 q.2)
  continuous_toFun := e₁.continuous.prodMap e₂.continuous
  continuous_invFun := e₁.symm.continuous.prodMap e₂.symm.continuous

private lemma secondCountable_infinitePlaceCompletion {K : Type*} [Field K]
    (w : InfinitePlace K) : SecondCountableTopology w.Completion := by
  rcases isReal_or_isComplex w with hw | hw
  · exact (Completion.isometryEquivRealOfIsReal hw).toHomeomorph.isEmbedding.secondCountableTopology
  · exact (Completion.isometryEquivComplexOfIsComplex hw).toHomeomorph.isEmbedding
      |>.secondCountableTopology

private lemma secondCountable_units_of_groupWithZero {M : Type*} [GroupWithZero M]
    [TopologicalSpace M] [ContinuousInv₀ M] [SecondCountableTopology M] :
    SecondCountableTopology Mˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

private lemma secondCountable_infinitePlaceCompletion_units {K : Type*} [Field K]
    (w : InfinitePlace K) : SecondCountableTopology w.Completionˣ := by
  let _ : SecondCountableTopology w.Completion := secondCountable_infinitePlaceCompletion w
  exact secondCountable_units_of_groupWithZero

private lemma secondCountable_nnrealUnits : SecondCountableTopology ℝ≥0ˣ :=
  secondCountable_units_of_groupWithZero

private lemma secondCountable_completionUnitSphere {K : Type*} [Field K]
    (w : InfinitePlace K) : SecondCountableTopology (completionUnitSphere w) := by
  let _ : SecondCountableTopology w.Completionˣ := secondCountable_infinitePlaceCompletion_units w
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private lemma locallyCompact_completionUnitSphere {K : Type*} [Field K]
    (w : InfinitePlace K) : LocallyCompactSpace (completionUnitSphere w) :=
  (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).locallyCompactSpace

private lemma finiteResidueField (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private lemma secondCountable_adicCompletion_units (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : SecondCountableTopology (v.adicCompletion K)ˣ := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := finiteResidueField K v
  exact secondCountable_units_of_groupWithZero

private lemma locallyCompact_adicCompletion_units (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : LocallyCompactSpace (v.adicCompletion K)ˣ := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := finiteResidueField K v
  exact IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace

private lemma locallyCompact_ideleGroup_normOne (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (ideleNorm (K := K)).ker := by
  let _ := finiteResidueField K
  exact (isClosed_singleton.preimage (continuous_ideleNorm (K := K))).locallyCompactSpace

private lemma discreteTopology_subgroup_of_continuous_injective
    {G H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] (f : G → H) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    {P : Subgroup G} {Q : Set H} (hPQ : ∀ x ∈ P, f x ∈ Q) [DiscreteTopology Q] :
    DiscreteTopology P := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let g : P → Q := fun x ↦ ⟨f x.1, hPQ x.1 x.2⟩
  have hg_cont : Continuous g :=
    continuous_induced_rng.mpr (hf_cont.comp continuous_subtype_val)
  have hg_inj : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hf_inj (congrArg Subtype.val hxy))
  have hpre : g ⁻¹' {g 1} = ({1} : Set P) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hg_inj h, fun h ↦ by rw [h]⟩
  rw [← hpre]
  exact (isOpen_discrete _).preimage hg_cont

private noncomputable def ideleGroupProdEquiv (K : Type*) [Field K] [NumberField K] :
    IdeleGroup (𝓞 K) K ≃ₜ*
      (∀ w : InfinitePlace K, w.Completionˣ) × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).trans
    (prodCongrMul (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion))
      (ContinuousMulEquiv.refl _))

end Helpers

/-! ### 1. Second countability and discreteness of principal ideles -/

section Topology

variable (K : Type*) [Field K] [NumberField K]

/-- The infinite adele ring of a number field is second countable. -/
theorem secondCountableTopology_infiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).isEmbedding.secondCountableTopology

/-- The adele ring of a number field is second countable. -/
theorem secondCountableTopology_adeleRing : SecondCountableTopology (AdeleRing (𝓞 K) K) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    secondCountableTopology_finiteAdeleRing K
  exact inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))

/-- The compact additive adele class group `AdeleRing (𝓞 K) K ⧸ principalSubgroup (𝓞 K) K` is
second countable. -/
theorem secondCountableTopology_adeleClassGroup :
    SecondCountableTopology (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K) := secondCountableTopology_adeleRing K
  infer_instance

/-- The idele group of a number field is second countable. -/
theorem secondCountableTopology_ideleGroup : SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  let _ := secondCountable_infinitePlaceCompletion_units (K := K)
  let _ := secondCountableTopology_finiteIdeleGroup K
  exact (ideleGroupProdEquiv K).toHomeomorph.isEmbedding.secondCountableTopology

/-- The norm-$1$ subgroup `(ideleNorm (K := K)).ker` of the idele group is second countable. -/
theorem secondCountableTopology_ideleGroup_normOne :
    SecondCountableTopology (ideleNorm (K := K)).ker := by
  let _ := secondCountableTopology_ideleGroup K
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The idele class group of a number field is second countable. -/
theorem secondCountableTopology_ideleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) := by
  let _ := secondCountableTopology_ideleGroup K
  infer_instance

/-- The compact norm-$1$ idele class group `IdeleClassGroup.normOne K` is second countable. -/
theorem secondCountableTopology_ideleClassGroup_normOne :
    SecondCountableTopology (IdeleClassGroup.normOne K) := by
  let _ := secondCountableTopology_ideleClassGroup K
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The subgroup of principal ideles `IdeleGroup.principalSubgroup (𝓞 K) K` is discrete in
`IdeleGroup (𝓞 K) K`. -/
theorem discreteTopology_ideleGroup_principalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  let _ : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K : Set (AdeleRing (𝓞 K) K)) :=
    TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup K
  exact discreteTopology_subgroup_of_continuous_injective
    (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K)
    Units.continuous_val Units.val_injective
    (Q := (AdeleRing.principalSubgroup (𝓞 K) K : Set (AdeleRing (𝓞 K) K)))
    (fun x hx ↦ (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K x).mp hx)

end Topology

/-! ### 2. Additive adele ring and compact additive quotient -/

section AdditiveAdeles

variable (K : Type*) [Field K] [NumberField K]

/-- The infinite adele ring `InfiniteAdeleRing K` admits an open symmetric additive $D''$-sequence
whose auxiliary sets are open, symmetric, and contain `0`, for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_infiniteAdeleRing
    [MeasurableSpace (InfiniteAdeleRing K)] [BorelSpace (InfiniteAdeleRing K)]
    (μ : Measure (InfiniteAdeleRing K)) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set (InfiniteAdeleRing K), IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : InfiniteAdeleRing K) ∈ V k := by
  let _ := secondCountable_infinitePlaceCompletion (K := K)
  let _ := secondCountableTopology_infiniteAdeleRing K
  exact hasOpenSymmetricAddDDP_of_continuousAddEquiv
    (G := ∀ w : InfinitePlace K, w.Completion) (H := InfiniteAdeleRing K)
    (ContinuousAddEquiv.refl _)
    (hasOpenSymmetricAddDDP_pi fun w ↦ fun {_} {_} μw {_} ↦
      exists_open_symmetric_isAddDDoublePrimeSequence_infinitePlaceCompletion w μw) μ

/-- The infinite adele ring `InfiniteAdeleRing K` admits an open symmetric additive $D'$-sequence
for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_infiniteAdeleRing
    [MeasurableSpace (InfiniteAdeleRing K)] [BorelSpace (InfiniteAdeleRing K)]
    (μ : Measure (InfiniteAdeleRing K)) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (InfiniteAdeleRing K),
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime
    (exists_open_symmetric_isAddDDoublePrimeSequence_infiniteAdeleRing K μ)

/-- The adele ring `AdeleRing (𝓞 K) K` of a number field admits an open symmetric additive
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `0`, for any additive Haar
measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_adeleRing
    [MeasurableSpace (AdeleRing (𝓞 K) K)] [BorelSpace (AdeleRing (𝓞 K) K)]
    (μ : Measure (AdeleRing (𝓞 K) K)) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set (AdeleRing (𝓞 K) K), IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : AdeleRing (𝓞 K) K) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_infiniteAdeleRing K
  let _ := secondCountableTopology_finiteAdeleRing K
  let _ := secondCountableTopology_adeleRing K
  exact hasOpenSymmetricAddDDP_of_continuousAddEquiv
    (G := InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) (H := AdeleRing (𝓞 K) K)
    (ContinuousAddEquiv.refl _)
    (hasOpenSymmetricAddDDP_prod
      (fun {_} {_} μ₁ {_} ↦ exists_open_symmetric_isAddDDoublePrimeSequence_infiniteAdeleRing K μ₁)
      (fun {_} {_} μ₂ {_} ↦ exists_open_symmetric_isAddDDoublePrimeSequence_finiteAdeleRing K μ₂)) μ

/-- The adele ring `AdeleRing (𝓞 K) K` of a number field admits an open symmetric additive
$D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_adeleRing
    [MeasurableSpace (AdeleRing (𝓞 K) K)] [BorelSpace (AdeleRing (𝓞 K) K)]
    (μ : Measure (AdeleRing (𝓞 K) K)) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (AdeleRing (𝓞 K) K),
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime
    (exists_open_symmetric_isAddDDoublePrimeSequence_adeleRing K μ)

/-- The compact additive adele class group
`AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K` admits an open symmetric additive
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `0`, for any additive Haar
measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_adeleClassGroup
    [MeasurableSpace (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)]
    [BorelSpace (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)]
    (μ : Measure (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K))
    [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K),
      IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧
      ∀ k, (0 : AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_adeleRing K
  exact hasOpenSymmetricAddDDP_quotientAddGroup (AdeleRing.principalSubgroup (𝓞 K) K)
    (fun {_} {_} μA {_} ↦ exists_open_symmetric_isAddDDoublePrimeSequence_adeleRing K μA) μ

/-- The compact additive adele class group
`AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K` admits an open symmetric additive
$D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_adeleClassGroup
    [MeasurableSpace (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)]
    [BorelSpace (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)]
    (μ : Measure (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K))
    [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K),
      IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDoublePrime
    (exists_open_symmetric_isAddDDoublePrimeSequence_adeleClassGroup K μ)

end AdditiveAdeles

/-! ### 3. Idele group and norm-$1$ idele group -/

section IdeleGroupSection

variable (K : Type*) [Field K] [NumberField K]

/-- The idele group `IdeleGroup (𝓞 K) K` of a number field admits an open symmetric $D''$-sequence
whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_ideleGroup
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    (μ : Measure (IdeleGroup (𝓞 K) K)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (IdeleGroup (𝓞 K) K), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : IdeleGroup (𝓞 K) K) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountable_infinitePlaceCompletion_units (K := K)
  let _ := secondCountableTopology_finiteIdeleGroup K
  let _ := secondCountableTopology_ideleGroup K
  exact hasOpenSymmetricDDP_of_continuousMulEquiv (ideleGroupProdEquiv K).symm
    (hasOpenSymmetricDDP_prod
      (hasOpenSymmetricDDP_pi fun w ↦ fun {_} {_} μw {_} ↦
        exists_open_symmetric_isDDoublePrimeSequence_infinitePlaceCompletion_units w μw)
      (fun {_} {_} μFin {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_finiteIdeleGroup K μFin))
    μ

/-- The idele group `IdeleGroup (𝓞 K) K` of a number field admits an open symmetric $D'$-sequence
for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_ideleGroup
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    (μ : Measure (IdeleGroup (𝓞 K) K)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (IdeleGroup (𝓞 K) K),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_ideleGroup K μ)

/-- The continuous norm homomorphism on `∀ w : InfinitePlace K, w.Completionˣ`. -/
private noncomputable def infiniteUnitsNormHom :
    (∀ w : InfinitePlace K, w.Completionˣ) →ₜ* ℝ≥0ˣ :=
  let φ : (∀ w : InfinitePlace K, w.Completionˣ) →* ℝ≥0 :=
    { toFun := fun x ↦
        (∏ w : InfinitePlace K, completionNormalizedAbsValue w (x w : w.Completion)).toNNReal
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Pi.mul_apply, Units.val_mul, map_mul, Finset.prod_mul_distrib]
        exact Real.toNNReal_mul (Finset.prod_nonneg fun w _ ↦ by
          simp [completionNormalizedAbsValue_apply]) }
  have hφ : Continuous φ :=
    continuous_real_toNNReal.comp <| continuous_finsetProd _ fun w _ ↦
      (continuous_completionNormalizedAbsValue w).comp
        (Units.continuous_val.comp (continuous_apply w))
  { toMonoidHom := φ.toHomUnits
    continuous_toFun := Units.continuous_iff.mpr ⟨hφ, (hφ.comp continuous_inv).congr fun x ↦ by
      change φ x⁻¹ = (φ.toHomUnits x⁻¹ : ℝ≥0); rfl⟩ }

private lemma coe_infiniteUnitsNormHom (x : ∀ w : InfinitePlace K, w.Completionˣ) :
    ((infiniteUnitsNormHom K x : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace K, completionNormalizedAbsValue w (x w : w.Completion) :=
  Real.coe_toNNReal _ (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])

private lemma continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) :=
  (continuous_snd.comp
    (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).continuous).congr
    fun x ↦ Units.ext <| by rw [IdeleGroup.coe_toFiniteIdele]; rfl

private noncomputable def integralFiniteIdelesOpenSubgroup : OpenSubgroup (IdeleGroup (𝓞 K) K) where
  toSubgroup := (FiniteAdeleRing.integralUnits (𝓞 K) K).comap (IdeleGroup.toFiniteIdele (𝓞 K) K)
  isOpen' := (TauCeti.isOpen_integralUnits (𝓞 K) K).preimage (continuous_toFiniteIdele K)

private noncomputable def integralFiniteNormOneOpenSubgroup :
    OpenSubgroup (ideleNorm (K := K)).ker where
  toSubgroup := (integralFiniteIdelesOpenSubgroup K).toSubgroup.comap
    (ideleNorm (K := K)).ker.subtype
  isOpen' := (integralFiniteIdelesOpenSubgroup K).isOpen.preimage continuous_subtype_val

private lemma coe_finset_prod_nnrealUnits {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0ˣ) :
    ((∏ i ∈ s, f i : ℝ≥0ˣ) : ℝ≥0) = ∏ i ∈ s, (f i : ℝ≥0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]

/-- Continuous isomorphism identifying `(infiniteUnitsNormHom K).ker` with
`({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) × (∀ w : InfinitePlace K, completionUnitSphere w)`. -/
private noncomputable def infiniteUnitsNormOneEquiv (w₀ : InfinitePlace K) :
    (infiniteUnitsNormHom K).toMonoidHom.ker ≃ₜ*
      ({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) ×
      (∀ w : InfinitePlace K, completionUnitSphere w) := by
  classical
  let powNorm : (∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ) →ₜ* ℝ≥0ˣ :=
    { toMonoidHom :=
        { toFun := fun r ↦ ∏ w : {w : InfinitePlace K // w ≠ w₀}, (r w) ^ w.1.mult
          map_one' := by simp
          map_mul' := fun _ _ ↦ by simp [mul_pow, Finset.prod_mul_distrib] }
      continuous_toFun := continuous_finsetProd _ fun w _ ↦ (continuous_apply w).pow w.1.mult }
  let rpowInv : ℝ≥0ˣ →ₜ* ℝ≥0ˣ :=
    { toMonoidHom := Units.map (NNReal.rpowMonoidHom (w₀.mult : ℝ)⁻¹)
      continuous_toFun := Continuous.units_map _ (NNReal.continuous_rpow_const (by positivity)) }
  let r₀Map : (∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ) →ₜ* ℝ≥0ˣ :=
    rpowInv.comp ((ContinuousMonoidHom.inv ℝ≥0ˣ).comp powNorm)
  have hr₀_pow : ∀ r : ∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ,
      (r₀Map r) ^ w₀.mult * powNorm r = 1 := fun r ↦ by
    have h1 : (((r₀Map r) ^ w₀.mult : ℝ≥0ˣ) : ℝ≥0) = ((powNorm r)⁻¹ : ℝ≥0ˣ) := by
      rw [Units.val_pow_eq_pow_val]; exact NNReal.rpow_inv_natCast_pow _ w₀.mult_ne_zero
    rw [Units.ext h1, inv_mul_cancel]
  have hpowNorm_coe : ∀ r : ∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ,
      ((powNorm r : ℝ≥0) : ℝ) =
        ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((r w : ℝ≥0) : ℝ) ^ w.1.mult := fun r ↦ by
    change (((∏ w : {w : InfinitePlace K // w ≠ w₀}, (r w) ^ w.1.mult : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
    rw [coe_finset_prod_nnrealUnits, NNReal.coe_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [Units.val_pow_eq_pow_val, NNReal.coe_pow]
  have hprod_erase : ∀ f : InfinitePlace K → ℝ,
      ∏ w ∈ Finset.univ.erase w₀, f w = ∏ w : {w : InfinitePlace K // w ≠ w₀}, f w.1 :=
    fun f ↦ Finset.prod_subtype (Finset.univ.erase w₀) (p := fun w ↦ w ≠ w₀) (fun _ ↦ by simp) f
  let mkInf : (∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ) ×
      (∀ w : InfinitePlace K, completionUnitSphere w) →
      ∀ w : InfinitePlace K, w.Completionˣ := fun p w ↦
    if hw : w = w₀ then (completionUnitsPolarEquiv w).symm (r₀Map p.1, p.2 w)
    else (completionUnitsPolarEquiv w).symm (p.1 ⟨w, hw⟩, p.2 w)
  have hmkInf_norm : ∀ p, infiniteUnitsNormHom K (mkInf p) = 1 := fun p ↦ by
    apply Units.ext; apply NNReal.eq
    rw [coe_infiniteUnitsNormHom, Units.val_one, NNReal.coe_one]
    have hterm : ∀ w : InfinitePlace K,
        completionNormalizedAbsValue w (mkInf p w : w.Completion) =
          if hw : w = w₀ then (((r₀Map p.1 : ℝ≥0) : ℝ) ^ w.mult)
          else (((p.1 ⟨w, hw⟩ : ℝ≥0) : ℝ) ^ w.mult) := fun w ↦ by
      dsimp only [mkInf]
      split_ifs with hw <;>
        rw [completionNormalizedAbsValue_apply, completionUnitsPolarEquiv_symm_coe, norm_mul,
          Completion.norm_ofReal, abs_of_nonneg (NNReal.coe_nonneg _),
          (mem_completionUnitSphere w _).mp (p.2 w).2, mul_one]
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), dite_eq_left rfl, hprod_erase]
    have herase : (∏ w : {w : InfinitePlace K // w ≠ w₀},
        if hw : w.1 = w₀ then (((r₀Map p.1 : ℝ≥0) : ℝ) ^ w.1.mult)
        else (((p.1 ⟨w.1, hw⟩ : ℝ≥0) : ℝ) ^ w.1.mult)) = ((powNorm p.1 : ℝ≥0) : ℝ) := by
      rw [hpowNorm_coe]
      exact Finset.prod_congr rfl fun w _ ↦ dite_eq_right w.2
    rw [herase]
    have hval := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) (hr₀_pow p.1)
    simpa [Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_pow] using hval
  let e : (infiniteUnitsNormHom K).toMonoidHom.ker ≃*
      (∀ w : {w : InfinitePlace K // w ≠ w₀}, ℝ≥0ˣ) ×
      (∀ w : InfinitePlace K, completionUnitSphere w) :=
    { toFun := fun x ↦
        (fun w ↦ (completionUnitsPolarEquiv w.1 (x.1 w.1)).1,
         fun w ↦ (completionUnitsPolarEquiv w (x.1 w)).2)
      invFun := fun p ↦ ⟨mkInf p, hmkInf_norm p⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun w ↦ by
        dsimp only [mkInf]
        split_ifs with hw
        · subst hw
          have hx1 : ((infiniteUnitsNormHom K x.1 : ℝ≥0) : ℝ) = 1 := by
            have := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) x.2; simpa using this
          rw [coe_infiniteUnitsNormHom,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), hprod_erase] at hx1
          have hpow_eq : (∏ u : {u : InfinitePlace K // u ≠ w},
              completionNormalizedAbsValue u.1 (x.1 u.1 : u.1.Completion)) =
              ((powNorm (fun u ↦ (completionUnitsPolarEquiv u.1 (x.1 u.1)).1) : ℝ≥0) : ℝ) := by
            rw [hpowNorm_coe]
            exact Finset.prod_congr rfl fun u _ ↦ by
              rw [completionNormalizedAbsValue_apply, completionUnitsPolarEquiv_fst_coe, coe_nnNorm]
          rw [hpow_eq, completionNormalizedAbsValue_apply] at hx1
          have hr_eq : r₀Map (fun u ↦ (completionUnitsPolarEquiv u.1 (x.1 u.1)).1) =
              (completionUnitsPolarEquiv w (x.1 w)).1 := by
            apply Units.ext; apply NNReal.eq
            have h1 : (((r₀Map (fun u ↦ (completionUnitsPolarEquiv u.1 (x.1 u.1)).1) : ℝ≥0) : ℝ) ^
                w.mult) = ‖(x.1 w : w.Completion)‖ ^ w.mult := by
              have hpos : 0 < ((powNorm (fun u ↦
                  (completionUnitsPolarEquiv u.1 (x.1 u.1)).1) : ℝ≥0) : ℝ) :=
                NNReal.coe_pos.mpr (Units.zero_lt _)
              have hr0 := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
                (hr₀_pow (fun u ↦ (completionUnitsPolarEquiv u.1 (x.1 u.1)).1))
              simp only [Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_pow,
                Units.val_one, NNReal.coe_one] at hr0
              exact mul_right_cancel₀ hpos.ne' (hr0.trans hx1.symm)
            have h2 := congrArg (fun t : ℝ ↦ t ^ ((w.mult : ℝ)⁻¹)) h1
            have hw0 : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_ne_zero
            rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
              mul_inv_cancel₀ hw0, Real.rpow_one, ← Real.rpow_natCast,
              ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hw0, Real.rpow_one] at h2
            simpa [completionUnitsPolarEquiv_fst_coe] using h2
          rw [hr_eq, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]
        · exact ContinuousMulEquiv.symm_apply_apply (completionUnitsPolarEquiv w) (x.1 w)
      right_inv := fun p ↦ Prod.ext
        (funext fun w ↦ by
          dsimp only [mkInf]; rw [dite_eq_right w.2, ContinuousMulEquiv.apply_symm_apply])
        (funext fun w ↦ by
          dsimp only [mkInf]; split_ifs with hw <;> rw [ContinuousMulEquiv.apply_symm_apply])
      map_mul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ by simp [map_mul]) (funext fun _ ↦ by simp [map_mul]) }
  have hinv_cont : Continuous fun p : (∀ u : {u : InfinitePlace K // u ≠ w₀}, ℝ≥0ˣ) ×
      (∀ u : InfinitePlace K, completionUnitSphere u) ↦ (⟨mkInf p, hmkInf_norm p⟩ :
        (infiniteUnitsNormHom K).toMonoidHom.ker) := by
    refine continuous_induced_rng.mpr <| continuous_pi fun w ↦ ?_
    change Continuous fun p : (∀ u : {u : InfinitePlace K // u ≠ w₀}, ℝ≥0ˣ) ×
      (∀ u : InfinitePlace K, completionUnitSphere u) ↦ mkInf p w
    by_cases hw : w = w₀
    · exact ((completionUnitsPolarEquiv w).symm.continuous.comp
        ((r₀Map.continuous.comp continuous_fst).prodMk
          ((continuous_apply w).comp continuous_snd))).congr fun p ↦ by
        dsimp only [mkInf, Function.comp_apply]; rw [dite_eq_left hw]; rfl
    · exact ((completionUnitsPolarEquiv w).symm.continuous.comp
        (((continuous_apply ⟨w, hw⟩).comp continuous_fst).prodMk
          ((continuous_apply w).comp continuous_snd))).congr fun p ↦ by
        dsimp only [mkInf, Function.comp_apply]; rw [dite_eq_right hw]; rfl
  exact
    { toMulEquiv := e
      continuous_toFun := Continuous.prodMk
        (continuous_pi fun w ↦ continuous_fst.comp
          ((completionUnitsPolarEquiv w.1).continuous.comp
            ((continuous_apply w.1).comp continuous_subtype_val)))
        (continuous_pi fun w ↦ continuous_snd.comp
          ((completionUnitsPolarEquiv w).continuous.comp
            ((continuous_apply w).comp continuous_subtype_val)))
      continuous_invFun := hinv_cont }

private noncomputable def integralFiniteNormOneEquiv :
    integralFiniteNormOneOpenSubgroup K ≃ₜ*
      (infiniteUnitsNormHom K).toMonoidHom.ker × FiniteAdeleRing.integralUnits (𝓞 K) K := by
  let eProd := ideleGroupProdEquiv K
  have hFst : ∀ (x : IdeleGroup (𝓞 K) K) (w : InfinitePlace K),
      (eProd x).1 w = w.ideleInfiniteCoord x := fun x w ↦
    Units.ext <| by
      rw [InfinitePlace.coe_ideleInfiniteCoord]
      change ((ContinuousMulEquiv.piUnits (ContinuousMulEquiv.prodUnits
        (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x).1 w : w.Completionˣ) : w.Completion) = _
      rfl
  have hSnd : ∀ x : IdeleGroup (𝓞 K) K, (eProd x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x :=
    fun x ↦ Units.ext <| by
      rw [IdeleGroup.coe_toFiniteIdele]
      change (((ContinuousMulEquiv.prodUnits
        (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x).2 : (FiniteAdeleRing (𝓞 K) K)ˣ) :
        FiniteAdeleRing (𝓞 K) K) = _
      rfl
  have hnorm_of_int : ∀ x : IdeleGroup (𝓞 K) K,
      IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K →
      ideleNorm x = infiniteUnitsNormHom K (eProd x).1 := fun x hx ↦ by
    apply Units.ext; apply NNReal.eq
    rw [coe_ideleNorm, coe_infiniteUnitsNormHom]
    have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
        ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ = 1 := fun v ↦ by
      have hv := FiniteAdeleRing.mem_integralUnits_iff.mp hx v
      rw [IdeleGroup.coe_toFiniteIdele] at hv
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, FinitePlace.norm_def, hv, map_one, NNReal.coe_one]
    rw [finprod_congr hfin, finprod_one, mul_one]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [hFst x w]
  have hmem : ∀ x : integralFiniteNormOneOpenSubgroup K,
      IdeleGroup.toFiniteIdele (𝓞 K) K x.1.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K :=
    fun x ↦ x.2
  let e : integralFiniteNormOneOpenSubgroup K ≃*
      (infiniteUnitsNormHom K).toMonoidHom.ker × FiniteAdeleRing.integralUnits (𝓞 K) K :=
    { toFun := fun x ↦
        (⟨(eProd x.1.1).1, by
          change infiniteUnitsNormHom K (eProd x.1.1).1 = 1
          rw [← hnorm_of_int x.1.1 (hmem x)]; exact x.1.2⟩,
         ⟨IdeleGroup.toFiniteIdele (𝓞 K) K x.1.1, hmem x⟩)
      invFun := fun p ↦
        ⟨⟨eProd.symm (p.1.1, p.2.1), by
          change ideleNorm (eProd.symm (p.1.1, p.2.1)) = 1
          have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (eProd.symm (p.1.1, p.2.1)) = p.2.1 := by
            rw [← hSnd]; exact congrArg Prod.snd (eProd.apply_symm_apply (p.1.1, p.2.1))
          rw [hnorm_of_int _ (hfin.symm ▸ p.2.2), eProd.apply_symm_apply]; exact p.1.2⟩, by
          change IdeleGroup.toFiniteIdele (𝓞 K) K (eProd.symm (p.1.1, p.2.1)) ∈
            FiniteAdeleRing.integralUnits (𝓞 K) K
          have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (eProd.symm (p.1.1, p.2.1)) = p.2.1 := by
            rw [← hSnd]; exact congrArg Prod.snd (eProd.apply_symm_apply (p.1.1, p.2.1))
          exact hfin.symm ▸ p.2.2⟩
      left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
        change eProd.symm ((eProd x.1.1).1, IdeleGroup.toFiniteIdele (𝓞 K) K x.1.1) = x.1.1
        rw [← hSnd, Prod.mk.eta, eProd.symm_apply_apply]
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (eProd.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext <| by
          change IdeleGroup.toFiniteIdele (𝓞 K) K (eProd.symm (p.1.1, p.2.1)) = p.2.1
          rw [← hSnd]; exact congrArg Prod.snd (eProd.apply_symm_apply _))
      map_mul' := fun x y ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (map_mul eProd x.1.1 y.1.1)))
        (Subtype.ext (map_mul (IdeleGroup.toFiniteIdele (𝓞 K) K) x.1.1 y.1.1)) }
  exact
    { toMulEquiv := e
      continuous_toFun := Continuous.prodMk
        (continuous_induced_rng.mpr <| continuous_fst.comp <| eProd.continuous.comp <|
          continuous_subtype_val.comp continuous_subtype_val)
        (continuous_induced_rng.mpr <| (continuous_toFiniteIdele K).comp <|
          continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
        eProd.symm.continuous.comp <|
          (continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd) }

private lemma borelSpace_nnrealUnits : BorelSpace ℝ≥0ˣ := by
  have hE : IsOpenEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0) := IsOpenUnits.isOpenEmbedding_unitsVal
  exact (⟨Units.val_injective, MeasurableSpace.le_map_comap, fun s ⟨t, ht, hts⟩ ↦ by
    rw [← hts, Set.image_preimage_eq_inter_range]
    exact ht.inter hE.isOpen_range.measurableSet⟩ :
      MeasurableEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).borelSpace hE.isInducing

private lemma hasOpenSymmetricDDP_nnrealUnits : HasOpenSymmetricDDP ℝ≥0ˣ := by
  intro m hB μ _
  have hEq : m = Units.instMeasurableSpace :=
    hB.measurable_eq.trans borelSpace_nnrealUnits.measurable_eq.symm
  subst hEq
  exact exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits μ

private lemma hasOpenSymmetricDDP_archimedeanNormOneFactor (w₀ : InfinitePlace K) :
    HasOpenSymmetricDDP (({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) ×
      (∀ w : InfinitePlace K, completionUnitSphere w)) := by
  intro _ _ μ _
  let _ := secondCountable_nnrealUnits
  let _ := secondCountable_completionUnitSphere (K := K)
  let _ := locallyCompact_completionUnitSphere (K := K)
  have h1 : HasOpenSymmetricDDP ({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) :=
    hasOpenSymmetricDDP_pi (ι := {w : InfinitePlace K // w ≠ w₀}) (G := fun _ ↦ ℝ≥0ˣ)
      fun _ ↦ hasOpenSymmetricDDP_nnrealUnits
  have h2 : HasOpenSymmetricDDP (∀ w : InfinitePlace K, completionUnitSphere w) :=
    hasOpenSymmetricDDP_pi (ι := InfinitePlace K) fun w ↦ fun {_} {_} μw {_} ↦
      exists_open_symmetric_isDDoublePrimeSequence_completionUnitSphere w μw
  exact hasOpenSymmetricDDP_prod h1 h2 μ

/-- The norm-$1$ idele group `(ideleNorm (K := K)).ker` admits an open symmetric $D''$-sequence
whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_ideleGroup_normOne
    [MeasurableSpace (ideleNorm (K := K)).ker] [BorelSpace (ideleNorm (K := K)).ker]
    (μ : Measure (ideleNorm (K := K)).ker) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (ideleNorm (K := K)).ker, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : (ideleNorm (K := K)).ker) ∈ V k := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let _ := finiteResidueField K
  let _ := secondCountable_nnrealUnits
  let _ := secondCountable_completionUnitSphere (K := K)
  let _ := locallyCompact_completionUnitSphere (K := K)
  let _ := secondCountableTopology_finiteIdeleGroup K
  let _ : SecondCountableTopology (FiniteAdeleRing.integralUnits (𝓞 K) K) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : LocallyCompactSpace (FiniteAdeleRing.integralUnits (𝓞 K) K) :=
    (TauCeti.isOpen_integralUnits (𝓞 K) K).locallyCompactSpace
  let _ : SecondCountableTopology (FiniteAdeleRing.sIntegralUnits (𝓞 K) K ∅) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : LocallyCompactSpace (FiniteAdeleRing.sIntegralUnits (𝓞 K) K ∅) :=
    (TauCeti.isOpen_sIntegralUnits (𝓞 K) K ∅).locallyCompactSpace
  let _ := secondCountableTopology_ideleGroup_normOne K
  let _ := locallyCompact_ideleGroup_normOne K
  let _ : SecondCountableTopology (integralFiniteNormOneOpenSubgroup K) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : LocallyCompactSpace (integralFiniteNormOneOpenSubgroup K) :=
    (integralFiniteNormOneOpenSubgroup K).isOpen.locallyCompactSpace
  let e : integralFiniteNormOneOpenSubgroup K ≃ₜ*
      (({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) ×
        (∀ w : InfinitePlace K, completionUnitSphere w)) ×
      FiniteAdeleRing.integralUnits (𝓞 K) K :=
    (integralFiniteNormOneEquiv K).trans
      (prodCongrMul (infiniteUnitsNormOneEquiv K w₀) (ContinuousMulEquiv.refl _))
  let eEmpty : FiniteAdeleRing.sIntegralUnits (𝓞 K) K ∅ ≃ₜ*
      FiniteAdeleRing.integralUnits (𝓞 K) K :=
    { toMulEquiv := MulEquiv.subgroupCongr (FiniteAdeleRing.sIntegralUnits_empty (𝓞 K) K)
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  exact hasOpenSymmetricDDP_of_openSubgroup (integralFiniteNormOneOpenSubgroup K)
    (hasOpenSymmetricDDP_of_continuousMulEquiv e.symm <|
      hasOpenSymmetricDDP_prod
        (hasOpenSymmetricDDP_archimedeanNormOneFactor K w₀)
        (hasOpenSymmetricDDP_of_continuousMulEquiv eEmpty fun {_} {_} μE {_} ↦
          exists_open_symmetric_isDDoublePrimeSequence_sIntegralUnits K ∅ μE)) μ

/-- The norm-$1$ idele group `(ideleNorm (K := K)).ker` admits an open symmetric $D'$-sequence for
any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_ideleGroup_normOne
    [MeasurableSpace (ideleNorm (K := K)).ker] [BorelSpace (ideleNorm (K := K)).ker]
    (μ : Measure (ideleNorm (K := K)).ker) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (ideleNorm (K := K)).ker,
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_ideleGroup_normOne K μ)

end IdeleGroupSection

/-! ### 4. Idele class group and compact norm-$1$ idele class group -/

section IdeleClassGroupSection

variable (K : Type*) [Field K] [NumberField K]

/-- The idele class group `IdeleClassGroup (𝓞 K) K` of a number field admits an open symmetric
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure
`μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (IdeleClassGroup (𝓞 K) K), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : IdeleClassGroup (𝓞 K) K) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_ideleGroup K
  let _ := discreteTopology_ideleGroup_principalSubgroup K
  exact hasOpenSymmetricDDP_quotientGroup (IdeleGroup.principalSubgroup (𝓞 K) K)
    (fun {_} {_} μI {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_ideleGroup K μI) μ

/-- The idele class group `IdeleClassGroup (𝓞 K) K` of a number field admits an open symmetric
$D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_ideleClassGroup
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (IdeleClassGroup (𝓞 K) K),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup K μ)

/-- The subgroup of principal ideles viewed inside the norm-$1$ idele group
`(ideleNorm (K := K)).ker`. -/
noncomputable def principalSubgroupNormOne : Subgroup (ideleNorm (K := K)).ker :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).comap (ideleNorm (K := K)).ker.subtype

/-- Membership characterization for `principalSubgroupNormOne K`. -/
@[simp]
theorem mem_principalSubgroupNormOne_iff {x : (ideleNorm (K := K)).ker} :
    x ∈ principalSubgroupNormOne K ↔
      (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
  Iff.rfl

/-- `principalSubgroupNormOne K` is discrete in `(ideleNorm (K := K)).ker`. -/
theorem discreteTopology_principalSubgroupNormOne :
    DiscreteTopology (principalSubgroupNormOne K) := by
  let _ := discreteTopology_ideleGroup_principalSubgroup K
  exact discreteTopology_subgroup_of_continuous_injective
    ((↑) : (ideleNorm (K := K)).ker → IdeleGroup (𝓞 K) K)
    continuous_subtype_val Subtype.val_injective
    (Q := (IdeleGroup.principalSubgroup (𝓞 K) K : Set (IdeleGroup (𝓞 K) K)))
    (fun _ hx ↦ hx)

/-- The canonical topological group isomorphism
`(ideleNorm (K := K)).ker ⧸ principalSubgroupNormOne K ≃ₜ* IdeleClassGroup.normOne K`. -/
noncomputable def ideleGroupNormOneQuotientEquivNormOne :
    (ideleNorm (K := K)).ker ⧸ principalSubgroupNormOne K ≃ₜ* IdeleClassGroup.normOne K := by
  let f : (ideleNorm (K := K)).ker →* IdeleClassGroup.normOne K :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (ideleNorm (K := K)).ker.subtype).codRestrict (IdeleClassGroup.normOne K) fun x ↦
      IdeleClassGroup.mk_mem_normOne_iff.mpr x.2
  have hf_cont : Continuous f :=
    continuous_induced_rng.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hf_ker : f.ker = principalSubgroupNormOne K := by
    ext x
    simp only [MonoidHom.mem_ker, mem_principalSubgroupNormOne_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    exact QuotientGroup.eq_one_iff (x : IdeleGroup (𝓞 K) K)
  have hf_surj : Function.Surjective f := fun c ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective c.1
    have hx1 : ideleNorm x = 1 := IdeleClassGroup.mk_mem_normOne_iff.mp (hx ▸ c.2)
    exact ⟨⟨x, hx1⟩, Subtype.ext hx⟩
  have hf_open : IsOpenMap f := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let fNorm : IdeleGroup (𝓞 K) K →ₜ* ℝ≥0ˣ :=
      .mk ideleNorm (continuous_ideleNorm (K := K))
    let eI : IdeleGroup (𝓞 K) K ≃ₜ* (ideleNorm (K := K)).ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse fNorm (ideleNormSection K w₀)
        (ideleNorm_ideleNormSection w₀) (fun _ ↦ Iff.rfl)
    let eC : IdeleClassGroup (𝓞 K) K ≃ₜ* IdeleClassGroup.normOne K × ℝ≥0ˣ :=
      normOneProdEquiv w₀
    have heC_eq : ∀ (u : (ideleNorm (K := K)).ker) (t : ℝ≥0ˣ),
        eC ((eI.symm (u, t) : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) = (f u, t) :=
      fun u t ↦ by
        have hsym : eI.symm (u, t) = (u : IdeleGroup (𝓞 K) K) * ideleNormSection K w₀ t :=
          ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ (u, t)
        refine Prod.ext (Subtype.ext ?_) ?_
        · dsimp only [eC]
          rw [hsym, coe_normOneProdEquiv_fst, ideleClassNorm_mk, map_mul, u.2, one_mul,
            ideleNorm_ideleNormSection, QuotientGroup.mk_mul, ideleClassNormSection_apply,
            mul_inv_cancel_right]; rfl
        · dsimp only [eC]
          rw [hsym, normOneProdEquiv_snd, ideleClassNorm_mk, map_mul, u.2, one_mul,
            ideleNorm_ideleNormSection]
    intro U hU
    have hImg_open : IsOpen (eC '' ((QuotientGroup.mk : IdeleGroup (𝓞 K) K →
        IdeleClassGroup (𝓞 K) K) '' (eI.symm '' (U ×ˢ Set.univ)))) :=
      eC.toHomeomorph.isOpenMap _ <| QuotientGroup.isOpenMap_coe _ <|
        eI.symm.toHomeomorph.isOpenMap _ (hU.prod isOpen_univ)
    have hEq : eC '' ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
        (eI.symm '' (U ×ˢ Set.univ))) = (f '' U) ×ˢ Set.univ := by
      ext ⟨c, t⟩
      constructor
      · rintro ⟨_, ⟨_, ⟨⟨u, s⟩, hmem, rfl⟩, rfl⟩, hct⟩
        rw [heC_eq u s] at hct
        exact ⟨⟨u, hmem.1, (Prod.mk.inj hct).1⟩, trivial⟩
      · rintro ⟨⟨u, hu, rfl⟩, _⟩
        exact ⟨((eI.symm (u, t) : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K),
          ⟨eI.symm (u, t), ⟨(u, t), ⟨hu, trivial⟩, rfl⟩, rfl⟩, heC_eq u t⟩
    rw [hEq] at hImg_open
    have hpre : (fun c : IdeleClassGroup.normOne K ↦ (c, (1 : ℝ≥0ˣ))) ⁻¹'
        ((f '' U) ×ˢ Set.univ) = f '' U := by ext c; simp
    rw [← hpre]
    exact hImg_open.preimage (continuous_id.prodMk continuous_const)
  exact ((ContinuousMulEquiv.refl _).quotientCongr (principalSubgroupNormOne K) f.ker <| by
    ext x; simp [hf_ker]).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective f (hf_open.isStrictMap hf_cont) hf_surj)

/-- The compact norm-$1$ idele class group `IdeleClassGroup.normOne K` admits an open symmetric
$D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`, for any Haar measure
`μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup_normOne
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ : Measure (IdeleClassGroup.normOne K)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (IdeleClassGroup.normOne K), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : IdeleClassGroup.normOne K) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_ideleGroup_normOne K
  let _ := locallyCompact_ideleGroup_normOne K
  let _ := discreteTopology_principalSubgroupNormOne K
  let _ := secondCountableTopology_ideleClassGroup_normOne K
  exact hasOpenSymmetricDDP_of_continuousMulEquiv (ideleGroupNormOneQuotientEquivNormOne K)
    (hasOpenSymmetricDDP_quotientGroup (principalSubgroupNormOne K) fun {_} {_} μN {_} ↦
      exists_open_symmetric_isDDoublePrimeSequence_ideleGroup_normOne K μN) μ

/-- The compact norm-$1$ idele class group `IdeleClassGroup.normOne K` admits an open symmetric
$D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_ideleClassGroup_normOne
    [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]
    (μ : Measure (IdeleClassGroup.normOne K)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (IdeleClassGroup.normOne K),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_ideleClassGroup_normOne K μ)

end IdeleClassGroupSection

/-! ### 5. $S$-ideles, norm-$1$ $S$-ideles, and $S$-idele class groups -/

section SIdelesSection

variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

private lemma sIdeles_eq_comap_sIntegralUnits :
    sIdeles K S =
      (FiniteAdeleRing.sIntegralUnits (𝓞 K) K S).comap (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  ext x
  simp only [mem_sIdeles_iff, Subgroup.mem_comap, FiniteAdeleRing.mem_sIntegralUnits_iff,
    IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]
  have hunder : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 K) = w := fun w ↦
    HeightOneSpectrum.ext (Ideal.ext fun a ↦ by
      rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, Algebra.algebraMap_self,
        RingHom.id_apply])
  refine forall_congr' fun w ↦ ?_
  have hw := hunder w
  exact ⟨fun h hS ↦ h (hw.symm ▸ hS), fun h hS ↦ h (hw ▸ hS)⟩

/-- For any set `S` of finite places of `K`, the $S$-idele subgroup `sIdeles K S` is open in
`IdeleGroup (𝓞 K) K`. -/
theorem isOpen_sIdeles : IsOpen (sIdeles K S : Set (IdeleGroup (𝓞 K) K)) := by
  rw [sIdeles_eq_comap_sIntegralUnits K S]
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 K) K S).preimage (continuous_toFiniteIdele K)

/-- The norm-$1$ $S$-idele subgroup of `IdeleGroup (𝓞 K) K`, viewed as a subgroup of
`(ideleNorm (K := K)).ker`. -/
noncomputable def sIdelesNormOne : Subgroup (ideleNorm (K := K)).ker :=
  (sIdeles K S).comap (ideleNorm (K := K)).ker.subtype

/-- Membership characterization for `sIdelesNormOne K S`. -/
@[simp]
theorem mem_sIdelesNormOne_iff {x : (ideleNorm (K := K)).ker} :
    x ∈ sIdelesNormOne K S ↔ (x : IdeleGroup (𝓞 K) K) ∈ sIdeles K S :=
  Iff.rfl

/-- For any set `S` of finite places of `K`, the norm-$1$ $S$-idele subgroup `sIdelesNormOne K S`
is open in `(ideleNorm (K := K)).ker`. -/
theorem isOpen_sIdelesNormOne : IsOpen (sIdelesNormOne K S : Set (ideleNorm (K := K)).ker) :=
  (isOpen_sIdeles K S).preimage continuous_subtype_val

/-- The principal $S$-ideles (image of the $S$-units) inside `sIdeles K S`. -/
noncomputable def principalSIdeles : Subgroup (sIdeles K S) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).comap (sIdeles K S).subtype

/-- The principal norm-$1$ $S$-ideles inside `sIdelesNormOne K S`. -/
noncomputable def principalSIdelesNormOne : Subgroup (sIdelesNormOne K S) :=
  (principalSubgroupNormOne K).comap (sIdelesNormOne K S).subtype

/-- The $S$-idele class group `sIdeles K S ⧸ principalSIdeles K S`. -/
abbrev sIdeleClassGroup : Type _ := sIdeles K S ⧸ principalSIdeles K S

/-- The norm-$1$ $S$-idele class group `sIdelesNormOne K S ⧸ principalSIdelesNormOne K S`. -/
abbrev sIdeleClassGroupNormOne : Type _ := sIdelesNormOne K S ⧸ principalSIdelesNormOne K S

/-- `principalSIdeles K S` is discrete in `sIdeles K S`. -/
theorem discreteTopology_principalSIdeles : DiscreteTopology (principalSIdeles K S) := by
  let _ := discreteTopology_ideleGroup_principalSubgroup K
  exact discreteTopology_subgroup_of_continuous_injective
    ((↑) : sIdeles K S → IdeleGroup (𝓞 K) K) continuous_subtype_val Subtype.val_injective
    (Q := (IdeleGroup.principalSubgroup (𝓞 K) K : Set (IdeleGroup (𝓞 K) K))) (fun _ hx ↦ hx)

/-- `principalSIdelesNormOne K S` is discrete in `sIdelesNormOne K S`. -/
theorem discreteTopology_principalSIdelesNormOne :
    DiscreteTopology (principalSIdelesNormOne K S) := by
  let _ := discreteTopology_principalSubgroupNormOne K
  exact discreteTopology_subgroup_of_continuous_injective
    ((↑) : sIdelesNormOne K S → (ideleNorm (K := K)).ker) continuous_subtype_val
    Subtype.val_injective (Q := (principalSubgroupNormOne K : Set (ideleNorm (K := K)).ker))
    (fun _ hx ↦ hx)

/-- The $S$-idele group `sIdeles K S` is second countable. -/
theorem secondCountableTopology_sIdeles : SecondCountableTopology (sIdeles K S) := by
  let _ := secondCountableTopology_ideleGroup K
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The norm-$1$ $S$-idele group `sIdelesNormOne K S` is second countable. -/
theorem secondCountableTopology_sIdelesNormOne :
    SecondCountableTopology (sIdelesNormOne K S) := by
  let _ := secondCountableTopology_ideleGroup_normOne K
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For any set `S` of finite places of `K`, the $S$-idele group `sIdeles K S` admits an open
symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`, for any Haar
measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_sIdeles
    [MeasurableSpace (sIdeles K S)] [BorelSpace (sIdeles K S)]
    (μ : Measure (sIdeles K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (sIdeles K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : sIdeles K S) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_ideleGroup K
  exact hasOpenSymmetricDDP_to_openSubgroup (⟨sIdeles K S, isOpen_sIdeles K S⟩ : OpenSubgroup _)
    (fun {_} {_} ν {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_ideleGroup K ν) μ

/-- For any set `S` of finite places of `K`, the $S$-idele group `sIdeles K S` admits an open
symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_sIdeles
    [MeasurableSpace (sIdeles K S)] [BorelSpace (sIdeles K S)]
    (μ : Measure (sIdeles K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (sIdeles K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime (exists_open_symmetric_isDDoublePrimeSequence_sIdeles K S μ)

/-- For any set `S` of finite places of `K`, the norm-$1$ $S$-idele group `sIdelesNormOne K S`
admits an open symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`,
for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_sIdelesNormOne
    [MeasurableSpace (sIdelesNormOne K S)] [BorelSpace (sIdelesNormOne K S)]
    (μ : Measure (sIdelesNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (sIdelesNormOne K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : sIdelesNormOne K S) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_ideleGroup_normOne K
  let _ := locallyCompact_ideleGroup_normOne K
  exact hasOpenSymmetricDDP_to_openSubgroup
    (⟨sIdelesNormOne K S, isOpen_sIdelesNormOne K S⟩ : OpenSubgroup _)
    (fun {_} {_} ν {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_ideleGroup_normOne K ν) μ

/-- For any set `S` of finite places of `K`, the norm-$1$ $S$-idele group `sIdelesNormOne K S`
admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_sIdelesNormOne
    [MeasurableSpace (sIdelesNormOne K S)] [BorelSpace (sIdelesNormOne K S)]
    (μ : Measure (sIdelesNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (sIdelesNormOne K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_sIdelesNormOne K S μ)

/-- For any set `S` of finite places of `K`, the $S$-idele class group `sIdeleClassGroup K S`
admits an open symmetric $D''$-sequence whose auxiliary sets are open, symmetric, and contain `1`,
for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroup
    [MeasurableSpace (sIdeleClassGroup K S)] [BorelSpace (sIdeleClassGroup K S)]
    (μ : Measure (sIdeleClassGroup K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (sIdeleClassGroup K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : sIdeleClassGroup K S) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountableTopology_sIdeles K S
  let _ : LocallyCompactSpace (sIdeles K S) := (isOpen_sIdeles K S).locallyCompactSpace
  let _ := discreteTopology_principalSIdeles K S
  exact hasOpenSymmetricDDP_quotientGroup (principalSIdeles K S)
    (fun {_} {_} μS {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_sIdeles K S μS) μ

/-- For any set `S` of finite places of `K`, the $S$-idele class group `sIdeleClassGroup K S`
admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_sIdeleClassGroup
    [MeasurableSpace (sIdeleClassGroup K S)] [BorelSpace (sIdeleClassGroup K S)]
    (μ : Measure (sIdeleClassGroup K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (sIdeleClassGroup K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroup K S μ)

/-- For any set `S` of finite places of `K`, the norm-$1$ $S$-idele class group
`sIdeleClassGroupNormOne K S` admits an open symmetric $D''$-sequence whose auxiliary sets are
open, symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroupNormOne
    [MeasurableSpace (sIdeleClassGroupNormOne K S)] [BorelSpace (sIdeleClassGroupNormOne K S)]
    (μ : Measure (sIdeleClassGroupNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (sIdeleClassGroupNormOne K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : sIdeleClassGroupNormOne K S) ∈ V k := by
  let _ := finiteResidueField K
  let _ := locallyCompact_ideleGroup_normOne K
  let _ := secondCountableTopology_sIdelesNormOne K S
  let _ : LocallyCompactSpace (sIdelesNormOne K S) :=
    (isOpen_sIdelesNormOne K S).locallyCompactSpace
  let _ := discreteTopology_principalSIdelesNormOne K S
  exact hasOpenSymmetricDDP_quotientGroup (principalSIdelesNormOne K S)
    (fun {_} {_} μS {_} ↦ exists_open_symmetric_isDDoublePrimeSequence_sIdelesNormOne K S μS) μ

/-- For any set `S` of finite places of `K`, the norm-$1$ $S$-idele class group
`sIdeleClassGroupNormOne K S` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_sIdeleClassGroupNormOne
    [MeasurableSpace (sIdeleClassGroupNormOne K S)] [BorelSpace (sIdeleClassGroupNormOne K S)]
    (μ : Measure (sIdeleClassGroupNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (sIdeleClassGroupNormOne K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_sIdeleClassGroupNormOne K S μ)

end SIdelesSection

/-! ### 6. Truncated $S$-ideles $J_{K,S}$ and norm-$1$ truncated $S$-ideles $J_{K,S}^1$ -/

section TruncatedSIdeles

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The truncated $S$-idele group
$J_{K,S} = \prod_{w \mid \infty} K_w^\times \times \prod_{v \in S} K_v^\times$ for a finite set
`S` of finite places of `K`. -/
abbrev truncatedSIdeles : Type _ :=
  (∀ w : InfinitePlace K, w.Completionˣ) × (∀ v : S, (v.1.adicCompletion K)ˣ)

/-- The continuous product-of-norms homomorphism on the truncated $S$-idele group
`truncatedSIdeles K S`. -/
noncomputable def truncatedSIdeleNorm : truncatedSIdeles K S →ₜ* ℝ≥0ˣ :=
  let φ : truncatedSIdeles K S →* ℝ≥0 :=
    { toFun := fun x ↦
        ((∏ w : InfinitePlace K, completionNormalizedAbsValue w (x.1 w : w.Completion)) *
          ∏ v : S, ‖(x.2 v : v.1.adicCompletion K)‖).toNNReal
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul, map_mul, norm_mul,
          Finset.prod_mul_distrib]
        have h1 : 0 ≤ (∏ w : InfinitePlace K,
            completionNormalizedAbsValue w (x.1 w : w.Completion)) *
            ∏ v : S, ‖(x.2 v : v.1.adicCompletion K)‖ :=
          mul_nonneg (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        rw [← Real.toNNReal_mul h1]; congr 1; ring }
  have hφ : Continuous φ :=
    continuous_real_toNNReal.comp <|
      (continuous_finsetProd _ fun w _ ↦ (continuous_completionNormalizedAbsValue w).comp
        (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst))).mul
      (continuous_finsetProd _ fun v _ ↦ continuous_norm.comp
        (Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)))
  { toMonoidHom := φ.toHomUnits
    continuous_toFun := Units.continuous_iff.mpr ⟨hφ, (hφ.comp continuous_inv).congr fun x ↦ by
      change φ x⁻¹ = (φ.toHomUnits x⁻¹ : ℝ≥0); rfl⟩ }

/-- Value of `truncatedSIdeleNorm K S` in `ℝ`. -/
theorem coe_truncatedSIdeleNorm (x : truncatedSIdeles K S) :
    ((truncatedSIdeleNorm K S x : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K, completionNormalizedAbsValue w (x.1 w : w.Completion)) *
        ∏ v : S, ‖(x.2 v : v.1.adicCompletion K)‖ :=
  Real.coe_toNNReal _ <| mul_nonneg
    (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- The norm-$1$ truncated $S$-idele group $J_{K,S}^1$, the kernel of `truncatedSIdeleNorm K S`. -/
noncomputable def truncatedSIdelesNormOne : Subgroup (truncatedSIdeles K S) :=
  (truncatedSIdeleNorm K S).toMonoidHom.ker

/-- Membership characterization for `truncatedSIdelesNormOne K S`. -/
@[simp]
theorem mem_truncatedSIdelesNormOne_iff {x : truncatedSIdeles K S} :
    x ∈ truncatedSIdelesNormOne K S ↔ truncatedSIdeleNorm K S x = 1 :=
  Iff.rfl

/-- The truncated $S$-idele group `truncatedSIdeles K S` is second countable. -/
theorem secondCountableTopology_truncatedSIdeles :
    SecondCountableTopology (truncatedSIdeles K S) := by
  let _ := secondCountable_infinitePlaceCompletion_units (K := K)
  let _ : ∀ v : S, SecondCountableTopology (v.1.adicCompletion K)ˣ :=
    fun v ↦ secondCountable_adicCompletion_units K v.1
  infer_instance

/-- The norm-$1$ truncated $S$-idele group `truncatedSIdelesNormOne K S` is second countable. -/
theorem secondCountableTopology_truncatedSIdelesNormOne :
    SecondCountableTopology (truncatedSIdelesNormOne K S) := by
  let _ := secondCountableTopology_truncatedSIdeles K S
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For any finite set `S` of finite places of `K`, the truncated $S$-idele group
`truncatedSIdeles K S` admits an open symmetric $D''$-sequence whose auxiliary sets are open,
symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdeles
    [MeasurableSpace (truncatedSIdeles K S)] [BorelSpace (truncatedSIdeles K S)]
    (μ : Measure (truncatedSIdeles K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (truncatedSIdeles K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : truncatedSIdeles K S) ∈ V k := by
  let _ := finiteResidueField K
  let _ := secondCountable_infinitePlaceCompletion_units (K := K)
  let _ : ∀ v : S, SecondCountableTopology (v.1.adicCompletion K)ˣ :=
    fun v ↦ secondCountable_adicCompletion_units K v.1
  let _ : ∀ v : S, LocallyCompactSpace (v.1.adicCompletion K)ˣ :=
    fun v ↦ locallyCompact_adicCompletion_units K v.1
  exact hasOpenSymmetricDDP_prod
    (hasOpenSymmetricDDP_pi fun w ↦ fun {_} {_} μw {_} ↦
      exists_open_symmetric_isDDoublePrimeSequence_infinitePlaceCompletion_units w μw)
    (hasOpenSymmetricDDP_pi fun _ ↦ fun {_} {_} μv {_} ↦
      exists_open_symmetric_isDDoublePrimeSequence_nonarchimedeanLocalField_units μv) μ

/-- For any finite set `S` of finite places of `K`, the truncated $S$-idele group
`truncatedSIdeles K S` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_truncatedSIdeles
    [MeasurableSpace (truncatedSIdeles K S)] [BorelSpace (truncatedSIdeles K S)]
    (μ : Measure (truncatedSIdeles K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (truncatedSIdeles K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdeles K S μ)

private noncomputable def truncatedSIdelesNormOneEquiv (w₀ : InfinitePlace K) :
    truncatedSIdelesNormOne K S ≃ₜ*
      (({w : InfinitePlace K // w ≠ w₀} → ℝ≥0ˣ) ×
        (∀ w : InfinitePlace K, completionUnitSphere w)) ×
      (∀ v : S, (v.1.adicCompletion K)ˣ) := by
  classical
  let φFin : (∀ v : S, (v.1.adicCompletion K)ˣ) →* ℝ≥0 :=
    { toFun := fun y ↦ (∏ v : S, ‖(y v : v.1.adicCompletion K)‖).toNNReal
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by
        simp only [Pi.mul_apply, Units.val_mul, norm_mul, Finset.prod_mul_distrib]
        exact Real.toNNReal_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) }
  have hφFin : Continuous φFin :=
    continuous_real_toNNReal.comp <| continuous_finsetProd _ fun v _ ↦
      continuous_norm.comp (Units.continuous_val.comp (continuous_apply v))
  let finNormHom : (∀ v : S, (v.1.adicCompletion K)ˣ) →ₜ* ℝ≥0ˣ :=
    { toMonoidHom := φFin.toHomUnits
      continuous_toFun := Units.continuous_iff.mpr ⟨hφFin, (hφFin.comp continuous_inv).congr
        fun y ↦ by change φFin y⁻¹ = (φFin.toHomUnits y⁻¹ : ℝ≥0); rfl⟩ }
  let secW₀ : ℝ≥0ˣ →ₜ* (∀ w : InfinitePlace K, w.Completionˣ) :=
    { toMonoidHom :=
        { toFun := fun t w ↦ if h : w = w₀ then h ▸ completionNormSection w₀ t else 1
          map_one' := funext fun w ↦ by
            change (if h : w = w₀ then h ▸ completionNormSection w₀ 1 else 1) = 1
            split_ifs with h
            · subst h; simp
            · rfl
          map_mul' := fun t₁ t₂ ↦ funext fun w ↦ by
            change (if h : w = w₀ then h ▸ completionNormSection w₀ (t₁ * t₂) else 1) =
              (if h : w = w₀ then h ▸ completionNormSection w₀ t₁ else 1) *
              (if h : w = w₀ then h ▸ completionNormSection w₀ t₂ else 1)
            split_ifs with h
            · subst h; exact map_mul (completionNormSection w) t₁ t₂
            · exact (one_mul 1).symm }
      continuous_toFun := continuous_pi fun w ↦ by
        split_ifs with h
        · subst h; exact (completionNormSection w).continuous
        · exact continuous_const }
  have hsec_norm : ∀ t : ℝ≥0ˣ, infiniteUnitsNormHom K (secW₀ t) = t := fun t ↦ by
    apply Units.ext; apply NNReal.eq
    rw [coe_infiniteUnitsNormHom, Finset.prod_eq_single w₀]
    · have hval : secW₀ t w₀ = completionNormSection w₀ t := dite_eq_left rfl
      rw [hval, completionNormalizedAbsValue_completionNormSection]
    · intro w _ hw
      have hval : secW₀ t w = 1 := dite_eq_right hw
      rw [hval, Units.val_one, map_one]
    · intro h; exact (h (Finset.mem_univ w₀)).elim
  have htrunc_eq : ∀ x : truncatedSIdeles K S,
      truncatedSIdeleNorm K S x = infiniteUnitsNormHom K x.1 * finNormHom x.2 := fun x ↦ by
    apply Units.ext; apply NNReal.eq
    rw [coe_truncatedSIdeleNorm, Units.val_mul, NNReal.coe_mul, coe_infiniteUnitsNormHom]
    congr 1
    exact (Real.coe_toNNReal _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).symm
  let e1 : truncatedSIdelesNormOne K S ≃ₜ*
      (infiniteUnitsNormHom K).toMonoidHom.ker × (∀ v : S, (v.1.adicCompletion K)ˣ) :=
    { toFun := fun x ↦
        (⟨x.1.1 * secW₀ (finNormHom x.1.2), by
          change infiniteUnitsNormHom K (x.1.1 * secW₀ (finNormHom x.1.2)) = 1
          rw [map_mul, hsec_norm, ← htrunc_eq x.1]; exact x.2⟩, x.1.2)
      invFun := fun p ↦
        ⟨(p.1.1 * secW₀ (finNormHom p.2)⁻¹, p.2), by
          change truncatedSIdeleNorm K S (p.1.1 * secW₀ (finNormHom p.2)⁻¹, p.2) = 1
          have hp1 : infiniteUnitsNormHom K p.1.1 = 1 := p.1.2
          rw [htrunc_eq, map_mul, hp1, one_mul, hsec_norm, inv_mul_cancel]⟩
      left_inv := fun x ↦ Subtype.ext <| Prod.ext (by simp [mul_assoc]) rfl
      right_inv := fun p ↦ Prod.ext (Subtype.ext <| by simp [mul_assoc]) rfl
      map_mul' := fun x y ↦ Prod.ext
        (Subtype.ext <| by simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul]
                           exact mul_mul_mul_comm _ _ _ _)
        rfl
      continuous_toFun := Continuous.prodMk
        (continuous_induced_rng.mpr <|
          (continuous_fst.comp continuous_subtype_val).mul
            (secW₀.continuous.comp (finNormHom.continuous.comp
              (continuous_snd.comp continuous_subtype_val))))
        (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr <| Continuous.prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (secW₀.continuous.comp (finNormHom.continuous.comp continuous_snd).inv))
        continuous_snd }
  exact e1.trans (prodCongrMul (infiniteUnitsNormOneEquiv K w₀) (ContinuousMulEquiv.refl _))

/-- For any finite set `S` of finite places of `K`, the norm-$1$ truncated $S$-idele group
`truncatedSIdelesNormOne K S` admits an open symmetric $D''$-sequence whose auxiliary sets are
open, symmetric, and contain `1`, for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdelesNormOne
    [MeasurableSpace (truncatedSIdelesNormOne K S)] [BorelSpace (truncatedSIdelesNormOne K S)]
    (μ : Measure (truncatedSIdelesNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set (truncatedSIdelesNormOne K S), IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : truncatedSIdelesNormOne K S) ∈ V k := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let _ := finiteResidueField K
  let _ := secondCountable_nnrealUnits
  let _ := secondCountable_completionUnitSphere (K := K)
  let _ := locallyCompact_completionUnitSphere (K := K)
  let _ : ∀ v : S, SecondCountableTopology (v.1.adicCompletion K)ˣ :=
    fun v ↦ secondCountable_adicCompletion_units K v.1
  let _ : ∀ v : S, LocallyCompactSpace (v.1.adicCompletion K)ˣ :=
    fun v ↦ locallyCompact_adicCompletion_units K v.1
  let _ := secondCountableTopology_truncatedSIdelesNormOne K S
  let _ : LocallyCompactSpace (truncatedSIdelesNormOne K S) :=
    (isClosed_singleton.preimage (truncatedSIdeleNorm K S).continuous).locallyCompactSpace
  exact hasOpenSymmetricDDP_of_continuousMulEquiv (truncatedSIdelesNormOneEquiv K S w₀).symm
    (hasOpenSymmetricDDP_prod
      (hasOpenSymmetricDDP_archimedeanNormOneFactor K w₀)
      (hasOpenSymmetricDDP_pi fun _ ↦ fun {_} {_} μv {_} ↦
        exists_open_symmetric_isDDoublePrimeSequence_nonarchimedeanLocalField_units μv)) μ

/-- For any finite set `S` of finite places of `K`, the norm-$1$ truncated $S$-idele group
`truncatedSIdelesNormOne K S` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_truncatedSIdelesNormOne
    [MeasurableSpace (truncatedSIdelesNormOne K S)] [BorelSpace (truncatedSIdelesNormOne K S)]
    (μ : Measure (truncatedSIdelesNormOne K S)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set (truncatedSIdelesNormOne K S),
      IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_dDoublePrime
    (exists_open_symmetric_isDDoublePrimeSequence_truncatedSIdelesNormOne K S μ)

end TruncatedSIdeles

end MeasureTheory
