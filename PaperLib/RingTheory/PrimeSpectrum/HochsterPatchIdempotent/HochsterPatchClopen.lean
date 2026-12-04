/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.DistributiveLattice.PriestleyDuality.Category
public import PaperLib.Topology.Spectral.Esakia
public import TauCeti.Topology.Spectral.InverseTopology

import Mathlib.RingTheory.Idempotents

/-!
# Hochster Spectral Spaces, Patch Profiniteness, Cornish Duality, and Pierce Clopens

This module develops Stone–Pierce–Hochster–Cornish duality linking ring idempotents and clopen
decompositions of prime spectra, profiniteness of the constructible patch topology, Cornish's
categorical equivalence between spectral spaces and compact Priestley spaces, and the Hochster-dual
bridge to `TauCeti.inverseTopology`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.PrimeSpectrum.ringEquivPiQuotientOfClopenPartition`: Pierce product ring isomorphism
  $R \simeq+* \prod_i R / (1 - e_i)$ associated with a finite clopen partition of `PrimeSpectrum R`.
* `PaperLib.TopologicalSpace.priestleySpectralTopology`,
  `PaperLib.TopologicalSpace.PriestleySpectral`: the open-upper spectral topology on a preordered
  topological space `P` and its wrapped type synonym, with witness topology
  `PaperLib.TopologicalSpace.PriestleySpectral.witnessTopology`.
* `PaperLib.TopologicalSpace.SpectralSpaceCat`,
  `PaperLib.TopologicalSpace.spectralToPriestleyFunctor`,
  `PaperLib.TopologicalSpace.priestleyToSpectralFunctor`,
  `PaperLib.TopologicalSpace.spectralPriestleyEquivalence`: concrete category of spectral spaces
  and Cornish's categorical equivalence `SpectralSpaceCat.{u} ≌ Order.PriestleySpaceCat.{u}`.
* `PaperLib.TopologicalSpace.inverseTopologyHomeomorphPriestleySpectralOrderDual`,
  `PaperLib.TopologicalSpace.inverseTopologySpectralIso`: canonical homeomorphism and categorical
  isomorphism bridging `TauCeti.inverseTopology X` to `PriestleySpectral (PriestleyDual X)ᵒᵈ`.

## Main results

* `PaperLib.PrimeSpectrum.localization_away_comap_range_eq_zeroLocus_of_idempotent`,
  `PaperLib.PrimeSpectrum.preconnectedSpace_iff_trivial_idempotents`,
  `PaperLib.PrimeSpectrum.connectedSpace_iff_trivial_idempotents`: localization image of an
  idempotent and idempotent characterizations of (pre)connectedness of `PrimeSpectrum R`.
* `PaperLib.PrimeSpectrum.completeOrthogonalIdempotents_of_clopenPartition`,
  `PaperLib.PrimeSpectrum.ringEquivPiQuotientOfClopenPartition_apply`,
  `PaperLib.PrimeSpectrum.ringEquivPiQuotientOfClopenPartition_symm_mk`: complete orthogonal
  idempotents and Pierce product evaluation formulas from a finite clopen partition.
* `PaperLib.TopologicalSpace.constructiblePatchTopology_profinite`: profiniteness of
  `WithConstructibleTopology X` for any spectral space `X`.
* `PaperLib.TopologicalSpace.PriestleySpectral.specializes_iff_ge`,
  `PaperLib.TopologicalSpace.PriestleySpectral.instSpectralSpace`,
  `PaperLib.TopologicalSpace.PriestleySpectral.isCompact_and_isOpen_iff_clopenUpperSet`,
  `PaperLib.TopologicalSpace.PriestleySpectral.priestleySpectralTopology_priestleyDual_eq`,
  `PaperLib.TopologicalSpace.PriestleySpectral.constructibleTopology_priestleySpectral_eq`:
  spectrality of `PriestleySpectral P` and Cornish's two-sided object recovery identities.
* `PaperLib.TopologicalSpace.isSpectralMap_iff_priestleyDual_continuous_monotone`: Cornish's
  morphism bijection for spectral maps.
* `PaperLib.TopologicalSpace.priestleySpectralTopology_orderDual_priestleyDual_eq`,
  `PaperLib.TopologicalSpace.spectralSpace_withTopology_inverseTopology`,
  `PaperLib.TopologicalSpace.inverseTopology_spectral_duality_summary`: Hochster's order-reversing
  involution bridge on `TauCeti.inverseTopology`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second Edition, Cambridge University Press, New York, Ch. 5 & Ch. 11,
  doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4, MR1902334.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), 2nd printing,
  Springer-Verlag, Berlin, Ch. II, §4, ISBN 3-540-19371-5.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont., Ch. 1 & Ch. 3,
  MR242802.
* M. Hochster, *Prime ideal structure in commutative rings*, Trans. Amer. Math. Soc. **142**
  (1969), 43–60.
* W. H. Cornish, *On H. Priestley's dual of the category of bounded distributive lattices*, Mat.
  Vesnik **12**(27) (1975), 329–332.
* M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces* (2019), New Mathematical Monographs
  **35**, Cambridge University Press, Chs. 1 & 4.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 00EC, 00EE, 08YF,
  0901, 0904, and 0905.

## Tags

prime spectrum, idempotents, Pierce decomposition, spectral space, constructible topology,
Priestley duality, Cornish equivalence, Hochster inverse topology
-/

public section

open CategoryTheory Set Topology

universe u

private lemma isOpen_iUnion_in {α : Type*} {ι : Sort*} (τ : TopologicalSpace α)
    (f : ι → Set α) (hf : ∀ i, IsOpen[τ] (f i)) : IsOpen[τ] (⋃ i, f i) := by
  let _ := τ
  exact isOpen_iUnion hf

private lemma isOpen_sdiff_in {α : Type*} (τ : TopologicalSpace α)
    {s t : Set α} (hs : IsOpen[τ] s) (ht : IsClosed[τ] t) : IsOpen[τ] (s \ t) := by
  let _ := τ
  exact hs.sdiff ht

/-! ### 1. Idempotent–Clopen Correspondence and Pierce Decomposition -/

namespace PaperLib.PrimeSpectrum

open _root_.TopologicalSpace (Clopens Opens)

section IdempotentClopen

variable {R : Type*} [CommRing R]

/-- Localization away from an idempotent `e` maps `Spec R[e⁻¹]` onto `zeroLocus {1 - e}`. -/
theorem localization_away_comap_range_eq_zeroLocus_of_idempotent {S : Type*} [CommRing S]
    [Algebra R S] (e : R) (he : IsIdempotentElem e) [IsLocalization.Away e S] :
    Set.range (_root_.PrimeSpectrum.comap (algebraMap R S)) =
      _root_.PrimeSpectrum.zeroLocus {1 - e} := by
  rw [_root_.PrimeSpectrum.localization_away_comap_range S e,
    _root_.PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem e he]

/-- Preconnectedness of `PrimeSpectrum R` is equivalent to `R` having only trivial idempotents
`0` and `1`. -/
theorem preconnectedSpace_iff_trivial_idempotents :
    PreconnectedSpace (_root_.PrimeSpectrum R) ↔
      ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [preconnectedSpace_iff_clopen]
  refine ⟨fun h e he ↦ ?_, fun h s hs ↦ ?_⟩
  · have hcl : IsClopen (_root_.PrimeSpectrum.basicOpen e : Set (_root_.PrimeSpectrum R)) :=
      ⟨by
        rw [_root_.PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem e he]
        exact _root_.PrimeSpectrum.isClosed_zeroLocus _, (_root_.PrimeSpectrum.basicOpen e).2⟩
    rcases h _ hcl with hbot | htop
    · exact Or.inl (_root_.PrimeSpectrum.basicOpen_injOn_isIdempotentElem he .zero
        (by
          rw [SetLike.ext'_iff, _root_.PrimeSpectrum.basicOpen_zero, Opens.coe_bot]
          exact hbot))
    · exact Or.inr (_root_.PrimeSpectrum.basicOpen_injOn_isIdempotentElem he .one
        (by
          rw [SetLike.ext'_iff, _root_.PrimeSpectrum.basicOpen_one, Opens.coe_top]
          exact htop))
  · obtain ⟨e, he, rfl⟩ := _root_.PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
    rcases h e he with rfl | rfl
    · left; simp [_root_.PrimeSpectrum.basicOpen_zero]
    · right; simp [_root_.PrimeSpectrum.basicOpen_one]

/-- Connectedness of `PrimeSpectrum R` is equivalent to `Nontrivial R` together with all
idempotents of `R` being `0` or `1`. -/
theorem connectedSpace_iff_trivial_idempotents :
    ConnectedSpace (_root_.PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [connectedSpace_iff_clopen, _root_.PrimeSpectrum.nonempty_iff_nontrivial,
    ← preconnectedSpace_iff_clopen, preconnectedSpace_iff_trivial_idempotents]

section PiercePartition

variable {ι : Type*} (U : ι → Clopens (_root_.PrimeSpectrum R))

private lemma disjoint_clopens_of_pairwise
    (hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (_root_.PrimeSpectrum R)) (U j : Set _)))
    {i j : ι} (hij : i ≠ j) :
    U i ⊓ U j = ⊥ :=
  disjoint_iff.mp (Clopens.coe_disjoint.mp (hdisj hij))

/-- Idempotents corresponding to a pairwise disjoint clopen cover of `PrimeSpectrum R` are
idempotent, pairwise orthogonal, and sum to `1`. -/
theorem completeOrthogonalIdempotents_of_clopenPartition [Fintype ι]
    (hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (_root_.PrimeSpectrum R)) (U j : Set _)))
    (hcov : ⋃ i, (U i : Set (_root_.PrimeSpectrum R)) = Set.univ) :
    let e : ι → R := fun i ↦ (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1
    (∀ i, IsIdempotentElem (e i)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧ (∑ i, e i = 1) := by
  classical
  intro e
  -- Step 1: verify idempotence and pairwise orthogonality from clopen disjointness.
  have hidem : ∀ i, IsIdempotentElem (e i) :=
    fun i ↦ (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).2
  have hortho : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij ↦ by
    have hinf := congrArg Subtype.val
      (_root_.PrimeSpectrum.isIdempotentElemEquivClopens_symm_inf (R := R) (U i) (U j))
    rw [disjoint_clopens_of_pairwise U hdisj hij,
      _root_.PrimeSpectrum.isIdempotentElemEquivClopens_symm_bot] at hinf
    exact hinf.symm
  have hOrth : OrthogonalIdempotents e := ⟨hidem, fun _ _ hij ↦ hortho _ _ hij⟩
  -- Step 2: show `D(∑ i, e i) = univ` via the clopen cover, hence `∑ i, e i = 1`.
  have hbasic (i : ι) :
      (_root_.PrimeSpectrum.basicOpen (e i) : Set (_root_.PrimeSpectrum R)) = U i :=
    congrArg SetLike.coe
      (_root_.PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (R := R) (U i))
  have hsum_open :
      (_root_.PrimeSpectrum.basicOpen (∑ i, e i) : Set (_root_.PrimeSpectrum R)) = Set.univ := by
    rw [← hcov]
    ext p
    simp only [SetLike.mem_coe, _root_.PrimeSpectrum.mem_basicOpen, Set.mem_iUnion]
    constructor
    · intro hp
      by_contra hall
      push Not at hall
      have hmem : ∀ i, e i ∈ p.asIdeal := fun i ↦ by
        have hpU : p ∉ (U i : Set (_root_.PrimeSpectrum R)) := fun h ↦ hall i h
        rw [← hbasic i] at hpU
        simpa [_root_.PrimeSpectrum.mem_basicOpen] using hpU
      exact hp (p.asIdeal.sum_mem fun i _ ↦ hmem i)
    · rintro ⟨i, hpi⟩ hsum
      have hei : e i ∉ p.asIdeal := by
        have hpU : p ∈ (_root_.PrimeSpectrum.basicOpen (e i) : Set (_root_.PrimeSpectrum R)) := by
          change p ∈ (U i : Set (_root_.PrimeSpectrum R)) at hpi
          rwa [← hbasic i] at hpi
        simpa [_root_.PrimeSpectrum.mem_basicOpen] using hpU
      have hmul : e i * (∑ j, e j) ∈ p.asIdeal := p.asIdeal.mul_mem_left (e i) hsum
      rw [hOrth.mul_sum_of_mem (Finset.mem_univ i)] at hmul
      exact hei hmul
  have hsum_one : ∑ i, e i = 1 :=
    _root_.PrimeSpectrum.basicOpen_injOn_isIdempotentElem
      (hOrth.isIdempotentElem_sum (s := Finset.univ)) .one
      (by
        rw [SetLike.ext'_iff, _root_.PrimeSpectrum.basicOpen_one, Opens.coe_top]
        exact hsum_open)
  exact ⟨hidem, hortho, hsum_one⟩

/-- Canonical Pierce product ring isomorphism $R \simeq+* \prod_i R / (1 - e_i)$ associated with a
finite pairwise disjoint clopen cover `U` of `PrimeSpectrum R`. -/
noncomputable def ringEquivPiQuotientOfClopenPartition [Finite ι]
    (hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (_root_.PrimeSpectrum R)) (U j : Set _)))
    (hcov : ⋃ i, (U i : Set (_root_.PrimeSpectrum R)) = Set.univ) :
    R ≃+* ∀ i, R ⧸
      Ideal.span ({1 - (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1} : Set R) :=
  let : Fintype ι := Fintype.ofFinite ι
  let h := completeOrthogonalIdempotents_of_clopenPartition U hdisj hcov
  let hComplete : CompleteOrthogonalIdempotents
      (fun i ↦ (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1) :=
    ⟨⟨h.1, fun _ _ hij ↦ h.2.1 _ _ hij⟩, h.2.2⟩
  RingEquiv.ofBijective
    (RingHom.pi fun i ↦
      Ideal.Quotient.mk
        (Ideal.span
          ({1 - (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1} : Set R)))
    hComplete.bijective_pi

/-- Evaluation of `ringEquivPiQuotientOfClopenPartition` at coordinate `i` equals the quotient
projection `Ideal.Quotient.mk`. -/
@[simp] lemma ringEquivPiQuotientOfClopenPartition_apply [Finite ι]
    (hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (_root_.PrimeSpectrum R)) (U j : Set _)))
    (hcov : ⋃ i, (U i : Set (_root_.PrimeSpectrum R)) = Set.univ) (r : R) (i : ι) :
    ringEquivPiQuotientOfClopenPartition U hdisj hcov r i =
      Ideal.Quotient.mk
        (Ideal.span
          ({1 - (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1} : Set R))
        r := by
  unfold ringEquivPiQuotientOfClopenPartition
  simp only [RingEquiv.ofBijective_apply, RingHom.pi_apply]

/-- Inverse evaluation of `ringEquivPiQuotientOfClopenPartition` on a family of quotient
elements `fun i ↦ Ideal.Quotient.mk _ (f i)` is `∑ i, f i * e i`. -/
@[simp] lemma ringEquivPiQuotientOfClopenPartition_symm_mk [Fintype ι]
    (hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (_root_.PrimeSpectrum R)) (U j : Set _)))
    (hcov : ⋃ i, (U i : Set (_root_.PrimeSpectrum R)) = Set.univ) (f : ι → R) :
    (ringEquivPiQuotientOfClopenPartition U hdisj hcov).symm
        (fun i ↦ Ideal.Quotient.mk
          (Ideal.span
            ({1 - (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1} : Set R))
          (f i)) =
      ∑ i, f i * (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U i)).1 := by
  classical
  have h := completeOrthogonalIdempotents_of_clopenPartition U hdisj hcov
  apply (ringEquivPiQuotientOfClopenPartition U hdisj hcov).injective
  rw [RingEquiv.apply_symm_apply]
  ext i
  rw [ringEquivPiQuotientOfClopenPartition_apply, map_sum (Ideal.Quotient.mk _)]
  let e : ι → R := fun k ↦ (_root_.PrimeSpectrum.isIdempotentElemEquivClopens.symm (U k)).1
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    change f i - f i * e i ∈ Ideal.span ({1 - e i} : Set R)
    rw [show f i - f i * e i = f i * (1 - e i) by ring]
    exact Ideal.mul_mem_left _ (f i) (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    have horth : e j * e i = 0 := h.2.1 j i hji
    have hmul : f j * e j = (f j * e j) * (1 - e i) := by
      calc f j * e j = f j * e j - f j * (e j * e i) := by rw [horth, mul_zero, sub_zero]
        _ = (f j * e j) * (1 - e i) := by ring
    change f j * e j ∈ Ideal.span ({1 - e i} : Set R)
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

end PiercePartition

end IdempotentClopen

end PaperLib.PrimeSpectrum

/-! ### 2. Profinite Constructible Patch Topology -/

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace (PriestleyDual coinduced generateFrom isOpen_generateFrom_of_mem)

section PatchProfiniteness

/-- **Hochster's Patch Profiniteness**: for any spectral space `X`, the constructible patch
topology `WithConstructibleTopology X` is compact, Hausdorff, totally separated, and totally
disconnected (hence profinite). -/
theorem constructiblePatchTopology_profinite
    (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    CompactSpace (WithConstructibleTopology X) ∧
      T2Space (WithConstructibleTopology X) ∧
      TotallySeparatedSpace (WithConstructibleTopology X) ∧
      TotallyDisconnectedSpace (WithConstructibleTopology X) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end PatchProfiniteness

/-! ### 3. Cornish's Exact Isomorphism (`PriestleyDual` ↔ `PriestleySpectral`) -/

section CornishDuality

/-- The open-upper spectral topology on a preordered topological space `P`: a set is open iff it
is both open and an upper set in `P`. -/
@[expose, instance_reducible]
def priestleySpectralTopology (P : Type*) [Preorder P] [t : TopologicalSpace P] :
    TopologicalSpace P where
  IsOpen U := @IsOpen P t U ∧ IsUpperSet U
  isOpen_univ := ⟨@isOpen_univ P t, isUpperSet_univ⟩
  isOpen_inter U V hU hV := ⟨@IsOpen.inter P t U V hU.1 hV.1, hU.2.inter hV.2⟩
  isOpen_sUnion S hS :=
    ⟨@isOpen_sUnion P t S fun U hU ↦ (hS U hU).1, isUpperSet_sUnion fun U hU ↦ (hS U hU).2⟩

/-- A subset is open in `priestleySpectralTopology P` iff it is open and an upper set in `P`. -/
lemma isOpen_priestleySpectralTopology_iff {P : Type*} [Preorder P]
    [t : TopologicalSpace P] {U : Set P} :
    IsOpen[priestleySpectralTopology P] U ↔ @IsOpen P t U ∧ IsUpperSet U := Iff.rfl

/-- A subset is closed in `priestleySpectralTopology P` iff it is closed and a lower set in `P`. -/
lemma isClosed_priestleySpectralTopology_iff {P : Type*} [Preorder P]
    [t : TopologicalSpace P] {F : Set P} :
    IsClosed[priestleySpectralTopology P] F ↔ @IsClosed P t F ∧ IsLowerSet F := by
  rw [← @isOpen_compl_iff P F (priestleySpectralTopology P),
    isOpen_priestleySpectralTopology_iff, @isOpen_compl_iff P F t, isUpperSet_compl]

/-- Wrapper equipping a Priestley space `P` with its open-upper spectral topology
`priestleySpectralTopology P`. -/
@[ext] structure PriestleySpectral (P : Type*) where
  /-- Underlying point of `P`. -/
  ofSpectral : P

namespace PriestleySpectral

/-- Forward equivalence `P ≃ PriestleySpectral P`. -/
@[expose] def toSpectral {P : Type*} : P ≃ PriestleySpectral P :=
  ⟨mk, ofSpectral, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Extracting the underlying point from `toSpectral x` returns `x`. -/
@[simp, grind =] lemma ofSpectral_toSpectral {P : Type*} (x : P) :
    (toSpectral x).ofSpectral = x := rfl

/-- Applying `toSpectral` to `x.ofSpectral` returns `x`. -/
@[simp, grind =] lemma toSpectral_ofSpectral {P : Type*} (x : PriestleySpectral P) :
    toSpectral x.ofSpectral = x := rfl

/-- `PriestleySpectral.ofSpectral` is injective. -/
lemma ofSpectral_injective {P : Type*} : Function.Injective (@ofSpectral P) :=
  fun _ _ h ↦ PriestleySpectral.ext h

/-- `PriestleySpectral.toSpectral` is injective. -/
lemma toSpectral_injective {P : Type*} : Function.Injective (@toSpectral P) := toSpectral.injective

private lemma preimage_toSpectral_eq_image_ofSpectral {P : Type*} (U : Set (PriestleySpectral P)) :
    toSpectral ⁻¹' U = ofSpectral '' U := by
  ext a; exact ⟨fun ha ↦ ⟨toSpectral a, ha, rfl⟩, fun ⟨_, hx, hxa⟩ ↦ hxa ▸ hx⟩

private lemma image_ofSpectral_preimage_ofSpectral {P : Type*} (U : Set P) :
    ofSpectral '' (ofSpectral ⁻¹' U) = U := by
  ext a; exact ⟨fun ⟨_, hx, rfl⟩ ↦ hx, fun ha ↦ ⟨toSpectral a, ha, rfl⟩⟩

/-- Coinduced open-upper spectral topology on `PriestleySpectral P`. -/
instance instTopologicalSpace (P : Type*) [Preorder P] [TopologicalSpace P] :
    TopologicalSpace (PriestleySpectral P) :=
  coinduced toSpectral (priestleySpectralTopology P)

/-- `PriestleySpectral P` inherits nonemptiness from `P`. -/
instance instNonempty (P : Type*) [Nonempty P] : Nonempty (PriestleySpectral P) :=
  Nonempty.map toSpectral ‹_›

/-- `PriestleySpectral P` inherits `Inhabited` from `P`. -/
instance instInhabited (P : Type*) [Inhabited P] : Inhabited (PriestleySpectral P) :=
  ⟨toSpectral default⟩

/-- `PriestleySpectral P` inherits `Subsingleton` from `P`. -/
instance instSubsingleton (P : Type*) [Subsingleton P] : Subsingleton (PriestleySpectral P) :=
  ofSpectral_injective.subsingleton

/-- `PriestleySpectral P` inherits finiteness from `P`. -/
instance instFintype (P : Type*) [Fintype P] : Fintype (PriestleySpectral P) :=
  Fintype.ofEquiv P toSpectral

/-- `PriestleySpectral P` inherits nontriviality from `P`. -/
instance instNontrivial (P : Type*) [Nontrivial P] : Nontrivial (PriestleySpectral P) :=
  toSpectral_injective.nontrivial

/-- A subset of `PriestleySpectral P` is open iff its `ofSpectral`-image is an open upper set
in `P`. -/
lemma isOpen_iff {P : Type*} [Preorder P] [t : TopologicalSpace P]
    {U : Set (PriestleySpectral P)} :
    IsOpen U ↔ @IsOpen P t (ofSpectral '' U) ∧ IsUpperSet (ofSpectral '' U) := by
  rw [← preimage_toSpectral_eq_image_ofSpectral]; exact isOpen_coinduced

/-- A subset of `PriestleySpectral P` is closed iff its `ofSpectral`-image is a closed lower set
in `P`. -/
lemma isClosed_iff {P : Type*} [Preorder P] [t : TopologicalSpace P]
    {F : Set (PriestleySpectral P)} :
    IsClosed F ↔ @IsClosed P t (ofSpectral '' F) ∧ IsLowerSet (ofSpectral '' F) := by
  rw [← preimage_toSpectral_eq_image_ofSpectral]
  exact (@isClosed_coinduced P (PriestleySpectral P)
    (priestleySpectralTopology P) F toSpectral).trans
    isClosed_priestleySpectralTopology_iff

/-- The coinduced Priestley witness topology on `PriestleySpectral P`. -/
@[expose, instance_reducible]
def witnessTopology (P : Type*) [t : TopologicalSpace P] :
    TopologicalSpace (PriestleySpectral P) :=
  coinduced toSpectral t

/-- A subset of `PriestleySpectral P` is open in `witnessTopology P` iff its `ofSpectral`-image
is open in `P`. -/
@[simp] lemma isOpen_witnessTopology_iff {P : Type*} [t : TopologicalSpace P]
    {U : Set (PriestleySpectral P)} :
    IsOpen[witnessTopology P] U ↔ @IsOpen P t (ofSpectral '' U) := by
  rw [← preimage_toSpectral_eq_image_ofSpectral]
  exact @isOpen_coinduced P (PriestleySpectral P) t U toSpectral

/-- A subset of `PriestleySpectral P` is closed in `witnessTopology P` iff its `ofSpectral`-image
is closed in `P`. -/
lemma isClosed_witnessTopology_iff {P : Type*} [t : TopologicalSpace P]
    {F : Set (PriestleySpectral P)} :
    IsClosed[witnessTopology P] F ↔ @IsClosed P t (ofSpectral '' F) := by
  rw [← preimage_toSpectral_eq_image_ofSpectral]
  exact @isClosed_coinduced P (PriestleySpectral P) t F toSpectral

/-- A subset of `PriestleySpectral P` is clopen in `witnessTopology P` iff its `ofSpectral`-image
is clopen in `P`. -/
@[simp] lemma isClopen_witnessTopology_iff {P : Type*} [t : TopologicalSpace P]
    {U : Set (PriestleySpectral P)} :
    IsClopen[witnessTopology P] U ↔ @IsClopen P t (ofSpectral '' U) :=
  ⟨fun h ↦ ⟨isClosed_witnessTopology_iff.mp h.1, isOpen_witnessTopology_iff.mp h.2⟩,
    fun h ↦ ⟨isClosed_witnessTopology_iff.mpr h.1, isOpen_witnessTopology_iff.mpr h.2⟩⟩

private lemma compactSpace_witnessTopology (P : Type*) [t : TopologicalSpace P] [CompactSpace P] :
    @CompactSpace (PriestleySpectral P) (witnessTopology P) := by
  let _ : TopologicalSpace (PriestleySpectral P) := witnessTopology P
  exact @Function.Surjective.compactSpace P (PriestleySpectral P) t (witnessTopology P)
    toSpectral (@continuous_coinduced_rng P (PriestleySpectral P) toSpectral t)
    inferInstance toSpectral.surjective

private lemma exists_clopen_subset_of_isOpen_priestley {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [CompactSpace P] [PriestleySpace P] {U : Set P} (hUo : IsOpen U) :
    ∀ x : U, ∃ V : Set P, IsClopen V ∧ x.1 ∈ V ∧ V ⊆ U := by
  rintro ⟨x, hxU⟩
  have hsep : ∀ y : (Uᶜ : Set P), ∃ W : Set P, IsClopen W ∧ x ∈ W ∧ y.1 ∉ W := fun ⟨y, hyU⟩ ↦ by
    obtain ⟨W, hWcl, _, hxW, hyW⟩ :=
      exists_isClopen_upper_or_lower_of_ne (show x ≠ y from fun h ↦ hyU (h ▸ hxU))
    exact ⟨W, hWcl, hxW, hyW⟩
  choose W hWcl hxW hyW using hsep
  obtain ⟨s, hs⟩ := hUo.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : (Uᶜ : Set P) ↦ (W y)ᶜ) (fun y ↦ (hWcl y).compl.isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩)
  classical
  refine ⟨⋂ y ∈ s, W y, s.finite_toSet.isClopen_biInter fun y _ ↦ hWcl y,
    Set.mem_iInter₂.mpr fun y _ ↦ hxW y, fun z hz ↦ ?_⟩
  by_contra hzU
  obtain ⟨y, hys, hyz⟩ := Set.mem_iUnion₂.mp (hs hzU)
  exact hyz (Set.mem_iInter₂.mp hz y hys)

private lemma exists_clopenUpper_subset_of_isOpen_upper {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [CompactSpace P] [PriestleySpace P]
    {U : Set P} (hUo : IsOpen U) (hUup : IsUpperSet U) :
    ∀ x : U, ∃ W : Set P, (IsClopen W ∧ IsUpperSet W) ∧ x.1 ∈ W ∧ W ⊆ U := by
  rintro ⟨x, hxU⟩
  have hsep : ∀ y : (Uᶜ : Set P), ∃ V : Set P, IsClopen V ∧ IsUpperSet V ∧ x ∈ V ∧ y.1 ∉ V :=
    fun ⟨y, hyU⟩ ↦ exists_isClopen_upper_of_not_le (fun hxy ↦ hyU (hUup hxy hxU))
  choose V hVcl hVup hxV hyV using hsep
  obtain ⟨s, hs⟩ := hUo.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : (Uᶜ : Set P) ↦ (V y)ᶜ) (fun y ↦ (hVcl y).compl.isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩)
  classical
  refine ⟨⋂ y ∈ s, V y,
    ⟨s.finite_toSet.isClopen_biInter fun y _ ↦ hVcl y, isUpperSet_iInter₂ fun y _ ↦ hVup y⟩,
    Set.mem_iInter₂.mpr fun y _ ↦ hxV y, fun z hz ↦ ?_⟩
  by_contra hzU
  obtain ⟨y, hys, hyz⟩ := Set.mem_iUnion₂.mp (hs hzU)
  exact hyz (Set.mem_iInter₂.mp hz y hys)

private lemma exists_sdiff_clopenUpper_subset_of_isClopen {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [CompactSpace P] [PriestleySpace P] {V : Set P} (hVcl : IsClopen V) :
    ∀ z : V, ∃ A B : Set P,
      (IsClopen A ∧ IsUpperSet A) ∧ (IsClopen B ∧ IsUpperSet B) ∧ z.1 ∈ A \ B ∧ A \ B ⊆ V := by
  rintro ⟨z, hzV⟩
  -- Step 1: separate `z` from every `w ∉ V` by a difference `A w \ B w` of clopen upper sets.
  have hsep : ∀ w : (Vᶜ : Set P), ∃ A B : Set P,
      (IsClopen A ∧ IsUpperSet A) ∧ (IsClopen B ∧ IsUpperSet B) ∧ z ∈ A \ B ∧ w.1 ∉ A \ B :=
    fun ⟨w, hwV⟩ ↦ by
      by_cases hzw : z ≤ w
      · obtain ⟨B, hBcl, hBup, hwB, hzB⟩ := exists_isClopen_upper_of_not_le
          (show ¬ w ≤ z from fun hwz ↦ hwV ((le_antisymm hzw hwz) ▸ hzV))
        exact ⟨Set.univ, B, ⟨isClopen_univ, isUpperSet_univ⟩, ⟨hBcl, hBup⟩,
          ⟨trivial, hzB⟩, fun h ↦ h.2 hwB⟩
      · obtain ⟨A, hAcl, hAup, hzA, hwA⟩ := exists_isClopen_upper_of_not_le hzw
        exact ⟨A, ∅, ⟨hAcl, hAup⟩, ⟨isClopen_empty, isUpperSet_empty⟩,
          ⟨hzA, id⟩, fun h ↦ hwA h.1⟩
  choose A B hA hB hzAB hwAB using hsep
  -- Step 2: cover the compact complement `Vᶜ` finitely to intersect `A w` and union `B w`.
  obtain ⟨s, hs⟩ := hVcl.compl.isClosed.isCompact.elim_finite_subcover
    (fun w : (Vᶜ : Set P) ↦ (A w \ B w)ᶜ)
    (fun w ↦ (((hA w).1.diff (hB w).1).compl).isOpen)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwAB ⟨w, hw⟩⟩)
  classical
  refine ⟨⋂ w ∈ s, A w, ⋃ w ∈ s, B w,
    ⟨s.finite_toSet.isClopen_biInter fun w _ ↦ (hA w).1, isUpperSet_iInter₂ fun w _ ↦ (hA w).2⟩,
    ⟨s.finite_toSet.isClopen_biUnion fun w _ ↦ (hB w).1, isUpperSet_iUnion₂ fun w _ ↦ (hB w).2⟩,
    ⟨Set.mem_iInter₂.mpr fun w _ ↦ (hzAB w).1, fun h ↦ ?_⟩, fun q ⟨hqA, hqB⟩ ↦ ?_⟩
  · obtain ⟨w, _, hzw⟩ := Set.mem_iUnion₂.mp h; exact (hzAB w).2 hzw
  · by_contra hqV
    obtain ⟨w, hws, hwq⟩ := Set.mem_iUnion₂.mp (hs hqV)
    exact hwq ⟨Set.mem_iInter₂.mp hqA w hws, fun h ↦ hqB (Set.mem_iUnion₂.mpr ⟨w, hws, h⟩)⟩

private lemma generateFrom_clopenUpper_eq (P : Type*) [PartialOrder P]
    [t : TopologicalSpace P] [CompactSpace P] [PriestleySpace P] :
    instTopologicalSpace P =
      generateFrom {U : Set (PriestleySpectral P) |
        @IsClopen P t (ofSpectral '' U) ∧ IsUpperSet (ofSpectral '' U)} := by
  refine le_antisymm
    (le_generateFrom (fun U (hU : @IsClopen P t (ofSpectral '' U) ∧ IsUpperSet (ofSpectral '' U)) ↦
      isOpen_iff.mpr ⟨hU.1.isOpen, hU.2⟩)) ?_
  intro U hUo_up
  have hUo_up' := isOpen_iff.mp hUo_up
  choose W hW hxW hWU using exists_clopenUpper_subset_of_isOpen_upper hUo_up'.1 hUo_up'.2
  have hUeq : U = ⋃ x : (ofSpectral '' U), ofSpectral ⁻¹' W x := by
    ext z
    refine ⟨fun hz ↦ Set.mem_iUnion.mpr ⟨⟨z.ofSpectral, ⟨z, hz, rfl⟩⟩, hxW _⟩, fun hz ↦ ?_⟩
    obtain ⟨x, hzx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨z', hz'U, hz'eq⟩ := hWU x hzx
    exact PriestleySpectral.ext hz'eq ▸ hz'U
  rw [hUeq]
  refine isOpen_iUnion_in (generateFrom _) _ fun x ↦ isOpen_generateFrom_of_mem ?_
  change @IsClopen P t (ofSpectral '' (ofSpectral ⁻¹' W x)) ∧
    IsUpperSet (ofSpectral '' (ofSpectral ⁻¹' W x))
  rw [image_ofSpectral_preimage_ofSpectral]; exact hW x

/-- Specialization order on `PriestleySpectral P` coincides with reverse partial order on `P`. -/
@[grind =]
theorem specializes_iff_ge {P : Type*} [PartialOrder P] [t : TopologicalSpace P] [PriestleySpace P]
    {x y : PriestleySpectral P} :
    x ⤳ y ↔ y.ofSpectral ≤ x.ofSpectral := by
  constructor
  · intro hxy
    by_contra hnot
    obtain ⟨U, hUcl, hUup, hyU, hxU⟩ := exists_isClopen_upper_of_not_le hnot
    have hUo : IsOpen (ofSpectral ⁻¹' U) := by
      rw [isOpen_iff, image_ofSpectral_preimage_ofSpectral]; exact ⟨hUcl.isOpen, hUup⟩
    exact hxU (hxy.mem_open hUo hyU)
  · intro hyx
    rw [specializes_iff_forall_open]
    intro U hUo hyU
    obtain ⟨x', hx'U, hx'eq⟩ := (isOpen_iff.mp hUo).2 hyx ⟨y, hyU, rfl⟩
    exact ofSpectral_injective hx'eq ▸ hx'U

/-- The open-upper spectral topology on a Priestley space `P` is $T_0$. -/
instance instT0Space (P : Type*) [PartialOrder P] [TopologicalSpace P] [PriestleySpace P] :
    T0Space (PriestleySpectral P) :=
  (t0Space_iff_inseparable _).mpr fun _ _ h ↦
    ofSpectral_injective <| le_antisymm
      (specializes_iff_ge.mp h.specializes') (specializes_iff_ge.mp h.specializes)

/-- Every compact Priestley space `P` equipped with its open-upper topology `PriestleySpectral P`
is a spectral space (`SpectralSpace`). -/
instance instSpectralSpace (P : Type*) [PartialOrder P] [t : TopologicalSpace P]
    [CompactSpace P] [PriestleySpace P] : SpectralSpace (PriestleySpectral P) :=
  @TauCeti.spectralSpace_of_isClopen_generateFrom (PriestleySpectral P)
    {U : Set (PriestleySpectral P) |
      @IsClopen P t (ofSpectral '' U) ∧ IsUpperSet (ofSpectral '' U)}
    (witnessTopology P) (instTopologicalSpace P) (generateFrom_clopenUpper_eq P)
    (compactSpace_witnessTopology P) (fun _ hU ↦ isClopen_witnessTopology_iff.mpr hU.1)
    inferInstance

/-- A subset `U` of `PriestleySpectral P` is compact and open in `PriestleySpectral P` if and
only if its underlying subset `ofSpectral '' U` is a clopen upper set in `P`. -/
theorem isCompact_and_isOpen_iff_clopenUpperSet {P : Type*} [PartialOrder P]
    [t : TopologicalSpace P] [CompactSpace P] [PriestleySpace P]
    (U : Set (PriestleySpectral P)) :
    (IsCompact U ∧ IsOpen U) ↔
      (@IsClopen P t (ofSpectral '' U) ∧ IsUpperSet (ofSpectral '' U)) := by
  constructor
  · rintro ⟨hUc, hUo⟩
    have hclw := @TauCeti.isClopen_of_isCompact_of_isOpen_generateFrom (PriestleySpectral P)
      {V : Set (PriestleySpectral P) |
        @IsClopen P t (ofSpectral '' V) ∧ IsUpperSet (ofSpectral '' V)}
      (witnessTopology P) (instTopologicalSpace P) (generateFrom_clopenUpper_eq P)
      (fun _ hV ↦ isClopen_witnessTopology_iff.mpr hV.1) U hUc hUo
    exact ⟨isClopen_witnessTopology_iff.mp hclw, (isOpen_iff.mp hUo).2⟩
  · rintro ⟨hUcl, hUup⟩
    refine ⟨@TauCeti.isCompact_of_isClopen_generateFrom (PriestleySpectral P)
        {V : Set (PriestleySpectral P) |
          @IsClopen P t (ofSpectral '' V) ∧ IsUpperSet (ofSpectral '' V)}
        (witnessTopology P) (instTopologicalSpace P) (generateFrom_clopenUpper_eq P)
        (compactSpace_witnessTopology P) (fun _ hV ↦ isClopen_witnessTopology_iff.mpr hV.1)
        U ⟨hUcl, hUup⟩, isOpen_iff.mpr ⟨hUcl.isOpen, hUup⟩⟩

/-- **First object-recovery identity**: applying `priestleySpectralTopology` to `PriestleyDual X`
coincides with the original topology of `X` under `PriestleyDual.toPriestleyDual` for any
`[SpectralSpace X]`. -/
theorem priestleySpectralTopology_priestleyDual_eq (X : Type*) [t : TopologicalSpace X]
    [SpectralSpace X] :
    priestleySpectralTopology (PriestleyDual X) =
      coinduced PriestleyDual.toPriestleyDual t := by
  ext U
  rw [isOpen_priestleySpectralTopology_iff, PriestleyDual.isOpen_iff,
    ← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual]
  let Ux : Set X := PriestleyDual.toPriestleyDual ⁻¹' U
  change (IsOpen[constructibleTopology X] Ux ∧ IsUpperSet U) ↔ @IsOpen X t Ux
  constructor
  · rintro ⟨hUo, hUup⟩
    have hpro : TauCeti.IsProConstructible Uxᶜ := TauCeti.isProConstructible_iff_isClosed.mpr
      ((@isClosed_compl_iff X (constructibleTopology X) Ux).mpr hUo)
    have hspec : StableUnderSpecialization Uxᶜ := fun _ _ hab ha hb ↦
      ha (hUup (PriestleyDual.le_iff_specializes.mpr hab) hb)
    exact isClosed_compl_iff.mp (hpro.isClosed_iff_stableUnderSpecialization.mpr hspec)
  · intro hUo
    exact ⟨IsOpen.isOpen_constructibleTopology hUo,
      fun _ _ hxy hx ↦ (PriestleyDual.le_iff_specializes.mp hxy).mem_open hUo hx⟩

/-- **Second object-recovery identity**: the constructible topology of `PriestleySpectral P`
coincides with the coinduced topology of `P` along `PriestleySpectral.toSpectral`. -/
theorem constructibleTopology_priestleySpectral_eq (P : Type*) [PartialOrder P]
    [t : TopologicalSpace P] [CompactSpace P] [PriestleySpace P] :
    @constructibleTopology (PriestleySpectral P) (instTopologicalSpace P) = witnessTopology P := by
  let τ := instTopologicalSpace P
  let _ : TopologicalSpace (PriestleySpectral P) := τ
  have hcl_gen : ∀ {V : Set P}, IsClopen V ∧ IsUpperSet V →
      IsClopen[@constructibleTopology (PriestleySpectral P) τ] (ofSpectral ⁻¹' V) := fun hV ↦ by
    have hco : IsCompact (ofSpectral ⁻¹' _) ∧ IsOpen (ofSpectral ⁻¹' _) :=
      (isCompact_and_isOpen_iff_clopenUpperSet (ofSpectral ⁻¹' _)).mpr
        (by rw [image_ofSpectral_preimage_ofSpectral]; exact hV)
    exact @IsCompact.isClopen_constructibleTopology_of_isOpen (PriestleySpectral P) τ _ hco.1 hco.2
  -- Step 1: every `witnessTopology`-open set is constructible-open via differences `A \ B`.
  have hle : @constructibleTopology (PriestleySpectral P) τ ≤ witnessTopology P := by
    refine _root_.TopologicalSpace.le_def.mpr fun U hUo ↦ ?_
    have hUpo : @IsOpen P t (toSpectral ⁻¹' U) :=
      (@isOpen_coinduced P (PriestleySpectral P) t U toSpectral).mp hUo
    choose V hVcl hxV hVU using exists_clopen_subset_of_isOpen_priestley hUpo
    have hVopen : ∀ x : (toSpectral ⁻¹' U),
        IsOpen[@constructibleTopology (PriestleySpectral P) τ] (ofSpectral ⁻¹' V x) := fun x ↦ by
      choose A B hA hB hzAB hABV using exists_sdiff_clopenUpper_subset_of_isClopen (hVcl x)
      have hV_eq : ofSpectral ⁻¹' V x =
          ⋃ z : V x, (ofSpectral ⁻¹' A z) \ (ofSpectral ⁻¹' B z) := by
        ext q
        refine ⟨fun hq ↦ Set.mem_iUnion.mpr ⟨⟨q.ofSpectral, hq⟩, hzAB _⟩, fun hq ↦ ?_⟩
        obtain ⟨z, hqAB⟩ := Set.mem_iUnion.mp hq; exact hABV z hqAB
      rw [hV_eq]; exact isOpen_iUnion_in (@constructibleTopology (PriestleySpectral P) τ) _
        fun z ↦ isOpen_sdiff_in (@constructibleTopology (PriestleySpectral P) τ)
          (hcl_gen (hA z)).2 (hcl_gen (hB z)).1
    have hUeq : U = ⋃ x : (toSpectral ⁻¹' U), ofSpectral ⁻¹' V x := by
      ext z
      refine ⟨fun hz ↦ Set.mem_iUnion.mpr ⟨⟨z.ofSpectral, hz⟩, hxV _⟩, fun hz ↦ ?_⟩
      obtain ⟨x, haV⟩ := Set.mem_iUnion.mp hz; exact hVU x haV
    rw [hUeq]; exact isOpen_iUnion_in (@constructibleTopology (PriestleySpectral P) τ) _ hVopen
  -- Step 2: every constructible subbasic generator is clopen in `witnessTopology P`.
  have hge : witnessTopology P ≤ @constructibleTopology (PriestleySpectral P) τ := by
    refine le_generateFrom ?_
    rintro s (⟨hso, hsc⟩ | ⟨hscl, hscc⟩)
    · exact (isClopen_witnessTopology_iff.mpr
        ((isCompact_and_isOpen_iff_clopenUpperSet s).mp ⟨hsc, hso⟩).1).2
    · have hcl_c := ((isCompact_and_isOpen_iff_clopenUpperSet sᶜ).mp ⟨hscc, hscl.isOpen_compl⟩).1
      rw [← compl_compl s]
      exact (@isOpen_compl_iff (PriestleySpectral P) sᶜ (witnessTopology P)).mpr
        (isClopen_witnessTopology_iff.mpr hcl_c).1
  exact le_antisymm hle hge

end PriestleySpectral

end CornishDuality

section Morphisms

/-- **Cornish's Morphism Bijection**: a map `f : X → Y` between spectral spaces is a spectral map
if and only if `PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual` is continuous
and monotone on `PriestleyDual X → PriestleyDual Y`. -/
theorem isSpectralMap_iff_priestleyDual_continuous_monotone
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] (f : X → Y) :
    IsSpectralMap f ↔
      Continuous (PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual) ∧
      Monotone (PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual) := by
  constructor
  · intro hf
    refine ⟨continuous_def.mpr fun V hVo ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [PriestleyDual.isOpen_iff,
        ← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual] at hVo ⊢
      exact @IsOpen.preimage X Y (constructibleTopology X) (constructibleTopology Y) f
        hf.continuous_constructibleTopology _ hVo
    · exact show (f (PriestleyDual.ofPriestleyDual y)) ⤳
          (f (PriestleyDual.ofPriestleyDual x)) from
        Specializes.map (PriestleyDual.le_iff_specializes.mp hxy) hf.continuous
  · rintro ⟨hf_cont, hf_mono⟩
    -- Step 1: recover continuity of `f` using `priestleySpectralTopology_priestleyDual_eq`.
    have hcont : Continuous f := by
      rw [continuous_def]
      intro V hVo
      have hVo' : IsOpen (PriestleyDual.ofPriestleyDual ⁻¹' V) := by
        rw [PriestleyDual.isOpen_iff, PriestleyDual.ofPriestleyDual.surjective.image_preimage]
        exact IsOpen.isOpen_constructibleTopology hVo
      have hVup : IsUpperSet (PriestleyDual.ofPriestleyDual ⁻¹' V) := fun _ _ hy₁₂ hy₁ ↦
        (PriestleyDual.le_iff_specializes.mp hy₁₂).mem_open hVo hy₁
      have hps : IsOpen[priestleySpectralTopology (PriestleyDual X)]
          (PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual ⁻¹'
            (PriestleyDual.ofPriestleyDual ⁻¹' V)) :=
        ⟨hVo'.preimage hf_cont, fun _ _ hx₁₂ hx₁ ↦ hVup (hf_mono hx₁₂) hx₁⟩
      rw [PriestleySpectral.priestleySpectralTopology_priestleyDual_eq X] at hps
      exact isOpen_coinduced.mp hps
    -- Step 2: pull back compact opens via `isClopen_isUpperSet_iff_isCompact_isOpen`.
    refine ⟨hcont, fun V hVo hVc ↦ ?_⟩
    have hVcl_up : IsClopen (PriestleyDual.ofPriestleyDual ⁻¹' V) ∧
        IsUpperSet (PriestleyDual.ofPriestleyDual ⁻¹' V) :=
      (@PriestleyDual.isClopen_isUpperSet_iff_isCompact_isOpen Y _ _
        (PriestleyDual.ofPriestleyDual ⁻¹' V)).mpr
        (by
          rw [PriestleyDual.ofPriestleyDual.surjective.image_preimage]
          exact ⟨hVc, hVo⟩)
    have hcl_pre := ((@PriestleyDual.isClopen_isUpperSet_iff_isCompact_isOpen X _ _
      (PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual ⁻¹'
        (PriestleyDual.ofPriestleyDual ⁻¹' V))).mp
      ⟨hVcl_up.1.preimage hf_cont, fun _ _ hxy hx ↦ hVcl_up.2 (hf_mono hxy) hx⟩).1
    rwa [← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual] at hcl_pre

end Morphisms

/-! ### 4. Categorical Equivalence `SpectralSpaceCat ≌ Order.PriestleySpaceCat` -/

section CategoricalEquivalence

/-- Concrete category of spectral topological spaces and bundled `SpectralMap`s. -/
structure SpectralSpaceCat where
  /-- Underlying spectral topological space carrier. -/
  carrier : Type u
  /-- Topological space structure on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  /-- Spectral space witness for `carrier`. -/
  [spectralSpace : SpectralSpace carrier]

attribute [instance] SpectralSpaceCat.topSpace SpectralSpaceCat.spectralSpace

namespace SpectralSpaceCat

/-- Coercion from `SpectralSpaceCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort SpectralSpaceCat.{u} (Type u) := ⟨SpectralSpaceCat.carrier⟩

attribute [coe] SpectralSpaceCat.carrier

/-- Construct a bundled object of `SpectralSpaceCat.{u}` from a spectral space. -/
abbrev of (X : Type u) [TopologicalSpace X] [SpectralSpace X] : SpectralSpaceCat.{u} :=
  ⟨X⟩

/-- Underlying type of `SpectralSpaceCat.of X` is `X`. -/
@[simp] theorem coe_of (X : Type u) [TopologicalSpace X] [SpectralSpace X] :
    (of X : Type u) = X := rfl

/-- Bundled morphisms in `SpectralSpaceCat.{u}`. -/
@[ext] structure Hom (X Y : SpectralSpaceCat.{u}) where
  /-- The underlying `SpectralMap`. -/
  hom' : SpectralMap X Y

/-- Category structure on `SpectralSpaceCat.{u}`. -/
instance instCategory : Category SpectralSpaceCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨SpectralMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `SpectralSpaceCat.{u}` over `SpectralMap`. -/
instance instConcreteCategory : ConcreteCategory SpectralSpaceCat.{u} (SpectralMap · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `SpectralMap` of a morphism in `SpectralSpaceCat.{u}`. -/
abbrev Hom.hom {X Y : SpectralSpaceCat.{u}} (f : Hom X Y) : SpectralMap X Y :=
  ConcreteCategory.hom (C := SpectralSpaceCat.{u}) f

/-- Bundle a `SpectralMap` as a morphism in `SpectralSpaceCat.{u}`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] (f : SpectralMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := SpectralSpaceCat.{u}) f

/-- Underlying `SpectralMap` of `ofHom f` is `f`. -/
@[simp] lemma hom_ofHom {X Y : Type u} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] (f : SpectralMap X Y) :
    (ofHom f).hom = f := rfl

/-- Pointwise evaluation of `ofHom f`. -/
@[simp] lemma ofHom_apply {X Y : Type u} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] (f : SpectralMap X Y) (x : X) :
    (ofHom f) x = f x := rfl

/-- Underlying function of the identity morphism in `SpectralSpaceCat.{u}`. -/
@[simp] lemma coe_id {X : SpectralSpaceCat.{u}} : (𝟙 X : X → X) = id := rfl

/-- Underlying function of composition in `SpectralSpaceCat.{u}`. -/
@[simp] lemma coe_comp {X Y Z : SpectralSpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := rfl

/-- Pointwise extensionality for morphisms in `SpectralSpaceCat.{u}`. -/
@[ext] lemma ext {X Y : SpectralSpaceCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

/-- Morphisms in `SpectralSpaceCat.{u}` are equal if their underlying `SpectralMap`s coincide. -/
@[ext] lemma hom_ext {X Y : SpectralSpaceCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf

/-- Underlying `SpectralMap` of the identity morphism in `SpectralSpaceCat.{u}`. -/
@[simp] lemma hom_id {X : SpectralSpaceCat.{u}} : (𝟙 X : X ⟶ X).hom = SpectralMap.id X := rfl

/-- Underlying `SpectralMap` of composition in `SpectralSpaceCat.{u}`. -/
@[simp] lemma hom_comp {X Y Z : SpectralSpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Re-bundling `Hom.hom f` via `ofHom` recovers `f`. -/
@[simp] lemma ofHom_hom {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Construct a categorical isomorphism in `SpectralSpaceCat.{u}` from a homeomorphism. -/
@[expose] def isoOfHomeomorph {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ofHom ⟨e, e.isProperMap.isSpectralMap⟩
  inv := ofHom ⟨e.symm, e.symm.isProperMap.isSpectralMap⟩
  hom_inv_id := ext e.symm_apply_apply
  inv_hom_id := ext e.apply_symm_apply

/-- Forward evaluation of `isoOfHomeomorph e`. -/
@[simp] lemma isoOfHomeomorph_hom_apply {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) (x : X) :
    (isoOfHomeomorph e).hom x = e x := rfl

/-- Inverse evaluation of `isoOfHomeomorph e`. -/
@[simp] lemma isoOfHomeomorph_inv_apply {X Y : SpectralSpaceCat.{u}} (e : X ≃ₜ Y) (y : Y) :
    (isoOfHomeomorph e).inv y = e.symm y := rfl

/-- Canonical inhabited witness `SpectralSpaceCat.of (_root_.PrimeSpectrum PUnit)`. -/
instance instInhabited : Inhabited SpectralSpaceCat.{u} := ⟨of (_root_.PrimeSpectrum PUnit)⟩

end SpectralSpaceCat

/-- Exact functor `SpectralSpaceCat.{u} ⥤ Order.PriestleySpaceCat.{u}` sending `X` to
`PriestleyDual X` and a spectral map `f` to
`PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual`. -/
@[expose] noncomputable def spectralToPriestleyFunctor :
    SpectralSpaceCat.{u} ⥤ Order.PriestleySpaceCat.{u} where
  obj X := Order.PriestleySpaceCat.of (PriestleyDual X)
  map f :=
    Order.PriestleySpaceCat.ofHom
      ⟨⟨PriestleyDual.toPriestleyDual ∘ f ∘ PriestleyDual.ofPriestleyDual,
        fun _ _ hxy ↦
          (isSpectralMap_iff_priestleyDual_continuous_monotone f).mp f.hom.spectral' |>.2 hxy⟩,
        (isSpectralMap_iff_priestleyDual_continuous_monotone f).mp f.hom.spectral' |>.1⟩
  map_id _ := Order.PriestleySpaceCat.ext fun _ ↦ rfl
  map_comp _ _ := Order.PriestleySpaceCat.ext fun _ ↦ rfl

/-- Object action of `spectralToPriestleyFunctor`. -/
@[simp] lemma spectralToPriestleyFunctor_obj (X : SpectralSpaceCat.{u}) :
    spectralToPriestleyFunctor.obj X = Order.PriestleySpaceCat.of (PriestleyDual X) := rfl

/-- Pointwise morphism action of `spectralToPriestleyFunctor`. -/
lemma spectralToPriestleyFunctor_map_apply {X Y : SpectralSpaceCat.{u}} (f : X ⟶ Y)
    (x : PriestleyDual X) :
    spectralToPriestleyFunctor.map f x =
      PriestleyDual.toPriestleyDual (f (PriestleyDual.ofPriestleyDual x)) := rfl

/-- Exact functor `Order.PriestleySpaceCat.{u} ⥤ SpectralSpaceCat.{u}` sending `P` to
`PriestleySpectral P` and a continuous monotone map `g` to itself. -/
@[expose] noncomputable def priestleyToSpectralFunctor :
    Order.PriestleySpaceCat.{u} ⥤ SpectralSpaceCat.{u} where
  obj P := SpectralSpaceCat.of (PriestleySpectral P)
  map {P Q} g := SpectralSpaceCat.ofHom
    { toFun := PriestleySpectral.toSpectral ∘ g ∘ PriestleySpectral.ofSpectral
      spectral' := by
        refine ⟨continuous_def.mpr fun V hVo ↦ ?_, fun V hVo hVc ↦ ?_⟩
        · rw [PriestleySpectral.isOpen_iff,
            ← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral] at hVo ⊢
          exact ⟨hVo.1.preimage g.hom.continuous_toFun, hVo.2.preimage g.hom.monotone'⟩
        · have hVcl_up := (PriestleySpectral.isCompact_and_isOpen_iff_clopenUpperSet V).mp
            ⟨hVc, hVo⟩
          rw [← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral] at hVcl_up
          exact ((PriestleySpectral.isCompact_and_isOpen_iff_clopenUpperSet _).mpr (by
            rw [← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral]
            exact ⟨hVcl_up.1.preimage g.hom.continuous_toFun,
              hVcl_up.2.preimage g.hom.monotone'⟩)).1 }
  map_id _ := SpectralSpaceCat.ext fun _ ↦ rfl
  map_comp _ _ := SpectralSpaceCat.ext fun _ ↦ rfl

/-- Object action of `priestleyToSpectralFunctor`. -/
@[simp] lemma priestleyToSpectralFunctor_obj (P : Order.PriestleySpaceCat.{u}) :
    priestleyToSpectralFunctor.obj P = SpectralSpaceCat.of (PriestleySpectral P) := rfl

/-- Pointwise morphism action of `priestleyToSpectralFunctor`. -/
lemma priestleyToSpectralFunctor_map_apply {P Q : Order.PriestleySpaceCat.{u}} (g : P ⟶ Q)
    (x : PriestleySpectral P) :
    priestleyToSpectralFunctor.map g x =
      PriestleySpectral.toSpectral (g (PriestleySpectral.ofSpectral x)) := rfl

private noncomputable def spectralPriestleyUnitComponent (X : SpectralSpaceCat.{u}) :
    X ≅ priestleyToSpectralFunctor.obj (spectralToPriestleyFunctor.obj X) :=
  SpectralSpaceCat.isoOfHomeomorph
    { toFun := PriestleySpectral.toSpectral ∘ PriestleyDual.toPriestleyDual
      invFun := PriestleyDual.ofPriestleyDual ∘ PriestleySpectral.ofSpectral
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_def.mpr fun V hVo ↦ by
        let V' : Set (PriestleySpectral (PriestleyDual X)) := V
        have hVo' := PriestleySpectral.isOpen_iff.mp (show IsOpen V' from hVo)
        rw [← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral] at hVo'
        have hps : IsOpen[priestleySpectralTopology (PriestleyDual X)]
            (PriestleySpectral.toSpectral ⁻¹' V') := hVo'
        rw [PriestleySpectral.priestleySpectralTopology_priestleyDual_eq X] at hps
        exact isOpen_coinduced.mp hps
      continuous_invFun := continuous_def.mpr fun V hVo ↦ by
        change IsOpen[PriestleySpectral.instTopologicalSpace (PriestleyDual X)]
          ((PriestleyDual.ofPriestleyDual ∘ PriestleySpectral.ofSpectral) ⁻¹' V)
        rw [PriestleySpectral.isOpen_iff,
          ← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral]
        have hps : IsOpen[priestleySpectralTopology (PriestleyDual X)]
            (PriestleySpectral.toSpectral ⁻¹'
              ((PriestleyDual.ofPriestleyDual ∘ PriestleySpectral.ofSpectral) ⁻¹' V)) := by
          rw [PriestleySpectral.priestleySpectralTopology_priestleyDual_eq X]
          exact isOpen_coinduced.mpr hVo
        exact hps }

private noncomputable def spectralPriestleyCounitComponent (P : Order.PriestleySpaceCat.{u}) :
    spectralToPriestleyFunctor.obj (priestleyToSpectralFunctor.obj P) ≅ P :=
  Order.PriestleySpaceCat.isoOfHomeomorph
    { toFun := PriestleySpectral.ofSpectral ∘ PriestleyDual.ofPriestleyDual
      invFun := PriestleyDual.toPriestleyDual ∘ PriestleySpectral.toSpectral
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_def.mpr fun V hVo ↦ by
        let Vp : Set (PriestleyDual (PriestleySpectral P)) :=
          (PriestleySpectral.ofSpectral ∘ PriestleyDual.ofPriestleyDual) ⁻¹' V
        change IsOpen Vp
        rw [PriestleyDual.isOpen_iff,
          ← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual,
          PriestleySpectral.constructibleTopology_priestleySpectral_eq P]
        exact @isOpen_coinduced P (PriestleySpectral P) _ _ PriestleySpectral.toSpectral |>.mpr hVo
      continuous_invFun := continuous_def.mpr fun V hVo ↦ by
        let V' : Set (PriestleyDual (PriestleySpectral P)) := V
        have hVo' : IsOpen V' := hVo
        rw [PriestleyDual.isOpen_iff,
          ← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual,
          PriestleySpectral.constructibleTopology_priestleySpectral_eq P] at hVo'
        exact @isOpen_coinduced P (PriestleySpectral P) _ (PriestleyDual.toPriestleyDual ⁻¹' V')
          PriestleySpectral.toSpectral |>.mp hVo' }
    (fun x y ↦ by
      let x' : PriestleyDual (PriestleySpectral P) := x
      let y' : PriestleyDual (PriestleySpectral P) := y
      change PriestleySpectral.ofSpectral (PriestleyDual.ofPriestleyDual x') ≤
          PriestleySpectral.ofSpectral (PriestleyDual.ofPriestleyDual y') ↔ x' ≤ y'
      rw [PriestleyDual.le_iff_specializes, PriestleySpectral.specializes_iff_ge])

/-- **Cornish's Categorical Equivalence**: the category of spectral spaces and spectral maps is
equivalent to the category of compact Priestley spaces and continuous monotone maps. -/
noncomputable def spectralPriestleyEquivalence :
    SpectralSpaceCat.{u} ≌ Order.PriestleySpaceCat.{u} where
  functor := spectralToPriestleyFunctor.{u}
  inverse := priestleyToSpectralFunctor.{u}
  unitIso := NatIso.ofComponents spectralPriestleyUnitComponent
    fun _ ↦ SpectralSpaceCat.ext fun _ ↦ rfl
  counitIso := NatIso.ofComponents spectralPriestleyCounitComponent
    fun _ ↦ Order.PriestleySpaceCat.ext fun _ ↦ rfl
  functor_unitIso_comp _ := Order.PriestleySpaceCat.ext fun _ ↦ rfl

/-- Functor projection of `spectralPriestleyEquivalence`. -/
@[simp] lemma spectralPriestleyEquivalence_functor :
    spectralPriestleyEquivalence.{u}.functor = spectralToPriestleyFunctor.{u} := by
  unfold spectralPriestleyEquivalence; rfl

/-- Inverse functor projection of `spectralPriestleyEquivalence`. -/
@[simp] lemma spectralPriestleyEquivalence_inverse :
    spectralPriestleyEquivalence.{u}.inverse = priestleyToSpectralFunctor.{u} := by
  unfold spectralPriestleyEquivalence; rfl

end CategoricalEquivalence

/-! ### 5. Hochster's Order-Reversing Involution Bridge (`TauCeti.inverseTopology`) -/

section HochsterInvolution

private lemma compactSpace_orderDual_priestleyDual (X : Type*) [TopologicalSpace X]
    [SpectralSpace X] : CompactSpace (PriestleyDual X)ᵒᵈ :=
  (show PriestleyDual X ≃ₜ (PriestleyDual X)ᵒᵈ from
    ⟨OrderDual.toDual, continuous_toDual, continuous_ofDual⟩).compactSpace

/-- On any spectral space `X`, the open-upper topology of the order dual `(PriestleyDual X)ᵒᵈ`
coincides with the coinduced `TauCeti.inverseTopology X` under
`OrderDual.toDual ∘ PriestleyDual.toPriestleyDual`. -/
theorem priestleySpectralTopology_orderDual_priestleyDual_eq (X : Type*) [t : TopologicalSpace X]
    [SpectralSpace X] :
    priestleySpectralTopology (PriestleyDual X)ᵒᵈ =
      coinduced (OrderDual.toDual ∘ PriestleyDual.toPriestleyDual)
        (TauCeti.inverseTopology X) := by
  ext U
  rw [isOpen_priestleySpectralTopology_iff, isOpen_coinduced, TauCeti.isOpen_inverseTopology_iff]
  let Ux : Set X := (OrderDual.toDual ∘ PriestleyDual.toPriestleyDual) ⁻¹' U
  change (@IsOpen (PriestleyDual X)ᵒᵈ _ U ∧ IsUpperSet U) ↔
    TauCeti.IsProConstructible Uxᶜ ∧ StableUnderSpecialization Ux
  have hopen : @IsOpen (PriestleyDual X)ᵒᵈ _ U ↔ IsOpen[constructibleTopology X] Ux := by
    change IsOpen (OrderDual.toDual ⁻¹' U) ↔ _
    rw [PriestleyDual.isOpen_iff,
      ← PriestleyDual.toPriestleyDual_preimage_eq_image_ofPriestleyDual]
    rfl
  have hproc : TauCeti.IsProConstructible Uxᶜ ↔ IsOpen[constructibleTopology X] Ux := by
    rw [TauCeti.isProConstructible_iff_isClosed,
      @isClosed_compl_iff X (constructibleTopology X) Ux]
  have hspec : IsUpperSet U ↔ StableUnderSpecialization Ux := by
    constructor
    · intro hU a b hab ha
      exact hU (OrderDual.toDual_le_toDual.mpr (PriestleyDual.le_iff_specializes.mpr hab)) ha
    · intro hUx x y hxy hx
      exact hUx (PriestleyDual.le_iff_specializes.mp (OrderDual.toDual_le_toDual.mp hxy)) hx
  rw [hopen, hproc, hspec]

/-- Canonical homeomorphism between `WithTopology X (TauCeti.inverseTopology X)` and
`PriestleySpectral (PriestleyDual X)ᵒᵈ` for any spectral space `X`. -/
def inverseTopologyHomeomorphPriestleySpectralOrderDual (X : Type*) [TopologicalSpace X]
    [SpectralSpace X] :
    WithTopology X (TauCeti.inverseTopology X) ≃ₜ PriestleySpectral (PriestleyDual X)ᵒᵈ where
  toFun x := PriestleySpectral.toSpectral
    (OrderDual.toDual (PriestleyDual.toPriestleyDual (WithTopology.ofTopology x)))
  invFun y := WithTopology.toTopology (TauCeti.inverseTopology X)
    (PriestleyDual.ofPriestleyDual (OrderDual.ofDual y.ofSpectral))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun V hVo ↦ by
    let V' : Set (PriestleySpectral (PriestleyDual X)ᵒᵈ) := V
    have hVo' := PriestleySpectral.isOpen_iff.mp (show IsOpen V' from hVo)
    rw [← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral] at hVo'
    have hps : IsOpen[priestleySpectralTopology (PriestleyDual X)ᵒᵈ]
        (PriestleySpectral.toSpectral ⁻¹' V') := hVo'
    rw [priestleySpectralTopology_orderDual_priestleyDual_eq X, isOpen_coinduced] at hps
    exact (WithTopology.isOpen_iff _).mpr hps
  continuous_invFun := continuous_def.mpr fun U hUo ↦ by
    rw [WithTopology.isOpen_iff] at hUo
    rw [PriestleySpectral.isOpen_iff,
      ← PriestleySpectral.preimage_toSpectral_eq_image_ofSpectral]
    have hps : IsOpen[priestleySpectralTopology (PriestleyDual X)ᵒᵈ]
        (PriestleySpectral.toSpectral ⁻¹'
          ((fun y : PriestleySpectral (PriestleyDual X)ᵒᵈ ↦
            WithTopology.toTopology (TauCeti.inverseTopology X)
              (PriestleyDual.ofPriestleyDual (OrderDual.ofDual y.ofSpectral))) ⁻¹' U)) := by
      rw [priestleySpectralTopology_orderDual_priestleyDual_eq X, isOpen_coinduced]
      exact hUo
    exact hps

/-- Forward evaluation of `inverseTopologyHomeomorphPriestleySpectralOrderDual`. -/
@[simp, grind =] lemma inverseTopologyHomeomorphPriestleySpectralOrderDual_apply
    (X : Type*) [TopologicalSpace X] [SpectralSpace X]
    (x : WithTopology X (TauCeti.inverseTopology X)) :
    inverseTopologyHomeomorphPriestleySpectralOrderDual X x =
      PriestleySpectral.toSpectral
        (OrderDual.toDual (PriestleyDual.toPriestleyDual (WithTopology.ofTopology x))) := by
  unfold inverseTopologyHomeomorphPriestleySpectralOrderDual; rfl

/-- Inverse evaluation of `inverseTopologyHomeomorphPriestleySpectralOrderDual`. -/
@[simp, grind =] lemma inverseTopologyHomeomorphPriestleySpectralOrderDual_symm_apply
    (X : Type*) [TopologicalSpace X] [SpectralSpace X]
    (y : PriestleySpectral (PriestleyDual X)ᵒᵈ) :
    (inverseTopologyHomeomorphPriestleySpectralOrderDual X).symm y =
      WithTopology.toTopology (TauCeti.inverseTopology X)
        (PriestleyDual.ofPriestleyDual (OrderDual.ofDual y.ofSpectral)) := by
  unfold inverseTopologyHomeomorphPriestleySpectralOrderDual; rfl

/-- Spectral space instance on `WithTopology X (TauCeti.inverseTopology X)`. -/
theorem spectralSpace_withTopology_inverseTopology (X : Type*) [TopologicalSpace X]
    [SpectralSpace X] :
    SpectralSpace (WithTopology X (TauCeti.inverseTopology X)) := by
  let _ : CompactSpace (PriestleyDual X)ᵒᵈ := compactSpace_orderDual_priestleyDual X
  let _ : PriestleySpace (PriestleyDual X)ᵒᵈ := PriestleySpace.instOrderDual
  let _ : CompactSpace (WithTopology X (TauCeti.inverseTopology X)) :=
    (inverseTopologyHomeomorphPriestleySpectralOrderDual X).symm.compactSpace
  exact (inverseTopologyHomeomorphPriestleySpectralOrderDual X).isOpenEmbedding.spectralSpace

/-- Categorical isomorphism in `SpectralSpaceCat.{u}` identifying the Hochster dual
`WithTopology X (TauCeti.inverseTopology X)` with
`priestleyToSpectralFunctor.obj (Order.PriestleySpaceCat.of (PriestleyDual X)ᵒᵈ)`. -/
noncomputable def inverseTopologySpectralIso (X : Type u) [TopologicalSpace X] [SpectralSpace X] :
    let _ : SpectralSpace (WithTopology X (TauCeti.inverseTopology X)) :=
      spectralSpace_withTopology_inverseTopology X
    let _ : CompactSpace (PriestleyDual X)ᵒᵈ :=
      (show PriestleyDual X ≃ₜ (PriestleyDual X)ᵒᵈ from
        ⟨OrderDual.toDual, continuous_toDual, continuous_ofDual⟩).compactSpace
    let _ : PriestleySpace (PriestleyDual X)ᵒᵈ := PriestleySpace.instOrderDual
    SpectralSpaceCat.of (WithTopology X (TauCeti.inverseTopology X)) ≅
      priestleyToSpectralFunctor.obj (Order.PriestleySpaceCat.of (PriestleyDual X)ᵒᵈ) :=
  let _ : SpectralSpace (WithTopology X (TauCeti.inverseTopology X)) :=
    spectralSpace_withTopology_inverseTopology X
  let _ : CompactSpace (PriestleyDual X)ᵒᵈ := compactSpace_orderDual_priestleyDual X
  let _ : PriestleySpace (PriestleyDual X)ᵒᵈ := PriestleySpace.instOrderDual
  SpectralSpaceCat.isoOfHomeomorph (inverseTopologyHomeomorphPriestleySpectralOrderDual X)

/-- Forward evaluation of `inverseTopologySpectralIso`. -/
lemma inverseTopologySpectralIso_hom_apply (X : Type u)
    [TopologicalSpace X] [SpectralSpace X] (x : WithTopology X (TauCeti.inverseTopology X)) :
    let _ : SpectralSpace (WithTopology X (TauCeti.inverseTopology X)) :=
      spectralSpace_withTopology_inverseTopology X
    (inverseTopologySpectralIso X).hom x =
      PriestleySpectral.toSpectral
        (OrderDual.toDual (PriestleyDual.toPriestleyDual (WithTopology.ofTopology x))) := by
  unfold inverseTopologySpectralIso
  change (inverseTopologyHomeomorphPriestleySpectralOrderDual X) x = _
  simp

/-- Inverse evaluation of `inverseTopologySpectralIso`. -/
lemma inverseTopologySpectralIso_inv_apply (X : Type u)
    [TopologicalSpace X] [SpectralSpace X] (y : PriestleySpectral (PriestleyDual X)ᵒᵈ) :
    let _ : SpectralSpace (WithTopology X (TauCeti.inverseTopology X)) :=
      spectralSpace_withTopology_inverseTopology X
    (inverseTopologySpectralIso X).inv y =
      WithTopology.toTopology (TauCeti.inverseTopology X)
        (PriestleyDual.ofPriestleyDual (OrderDual.ofDual y.ofSpectral)) := by
  unfold inverseTopologySpectralIso
  change (inverseTopologyHomeomorphPriestleySpectralOrderDual X).symm y = _
  simp

/-- Double Hochster duality recovers the original topology, specialization, and constructible
patch topology of any spectral space `X`. -/
theorem inverseTopology_spectral_duality_summary (X : Type*) [t : TopologicalSpace X]
    [SpectralSpace X] :
    (@TauCeti.inverseTopology X (TauCeti.inverseTopology X) = t) ∧
      (@constructibleTopology X (TauCeti.inverseTopology X) = constructibleTopology X) ∧
      (∀ x y : X, @Specializes X (TauCeti.inverseTopology X) x y ↔ y ⤳ x) :=
  ⟨TauCeti.inverseTopology_inverseTopology X,
    TauCeti.constructibleTopology_inverseTopology X,
    fun _ _ ↦ TauCeti.specializes_inverseTopology_iff⟩

end HochsterInvolution

end PaperLib.TopologicalSpace

/-! ### 6. Concrete Non-Vacuity Examples -/

section Examples

open PaperLib

-- Example 1: `PrimeSpectrum ℤ` is connected via trivial idempotents in `ℤ`.
example : ConnectedSpace (PrimeSpectrum ℤ) := by
  rw [PaperLib.PrimeSpectrum.connectedSpace_iff_trivial_idempotents]
  refine ⟨inferInstance, fun e he ↦ ?_⟩
  rcases eq_or_ne e 0 with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (mul_left_cancel₀ hne (by rw [he.eq, mul_one]))

-- Example 2: `PrimeSpectrum (ZMod 6)` is disconnected via nontrivial idempotents `3` and `4`
-- and decomposes via `ringEquivPiQuotientOfClopenPartition`.
example :
    Nontrivial (ZMod 6) ∧ IsIdempotentElem (3 : ZMod 6) ∧
      (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1 ∧ ¬ ConnectedSpace (PrimeSpectrum (ZMod 6)) ∧
      ∃ (U : Fin 2 → _root_.TopologicalSpace.Clopens (PrimeSpectrum (ZMod 6))),
        (PrimeSpectrum.isIdempotentElemEquivClopens.symm (U 0)).1 = (3 : ZMod 6) ∧
        (PrimeSpectrum.isIdempotentElemEquivClopens.symm (U 1)).1 = (4 : ZMod 6) ∧
        Pairwise (fun i j ↦ Disjoint (U i : Set (PrimeSpectrum (ZMod 6))) (U j : Set _)) ∧
        ⋃ i, (U i : Set (PrimeSpectrum (ZMod 6))) = Set.univ ∧
        Nonempty (ZMod 6 ≃+*
          (ZMod 6 ⧸ Ideal.span ({1 - (3 : ZMod 6)} : Set (ZMod 6))) ×
          (ZMod 6 ⧸ Ideal.span ({1 - (4 : ZMod 6)} : Set (ZMod 6)))) := by
  have : Fact (1 < 6) := ⟨by decide⟩
  have hidem3 : IsIdempotentElem (3 : ZMod 6) := show (3 : ZMod 6) * 3 = 3 by decide
  have hne0 : (3 : ZMod 6) ≠ 0 := by decide
  have hne1 : (3 : ZMod 6) ≠ 1 := by decide
  have hnconn : ¬ ConnectedSpace (PrimeSpectrum (ZMod 6)) := by
    rw [PaperLib.PrimeSpectrum.connectedSpace_iff_trivial_idempotents]
    rintro ⟨-, h⟩; exact (h 3 hidem3).elim hne0 hne1
  let U₀ : _root_.TopologicalSpace.Clopens (PrimeSpectrum (ZMod 6)) :=
    PrimeSpectrum.isIdempotentElemEquivClopens ⟨3, hidem3⟩
  let U : Fin 2 → _root_.TopologicalSpace.Clopens (PrimeSpectrum (ZMod 6)) := ![U₀, U₀ᶜ]
  have hU0 : (PrimeSpectrum.isIdempotentElemEquivClopens.symm (U 0)).1 = (3 : ZMod 6) := by
    change (PrimeSpectrum.isIdempotentElemEquivClopens.symm
      (PrimeSpectrum.isIdempotentElemEquivClopens ⟨(3 : ZMod 6), hidem3⟩)).1 = 3
    simp
  have hU1 : (PrimeSpectrum.isIdempotentElemEquivClopens.symm (U 1)).1 = (4 : ZMod 6) := by
    have hcomp := congrArg Subtype.val
      (PrimeSpectrum.isIdempotentElemEquivClopens_symm_compl U₀)
    change (PrimeSpectrum.isIdempotentElemEquivClopens.symm U₀ᶜ).1 = 4
    dsimp only at hcomp
    rw [hcomp, show (PrimeSpectrum.isIdempotentElemEquivClopens.symm U₀).1 = (3 : ZMod 6) from hU0]
    decide
  have hdisj : Pairwise (fun i j ↦
      Disjoint (U i : Set (PrimeSpectrum (ZMod 6))) (U j : Set _)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [U]
    · exact False.elim (hij rfl)
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact False.elim (hij rfl)
  have hcov : ⋃ i, (U i : Set (PrimeSpectrum (ZMod 6))) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hp : p ∈ (U₀ : Set (PrimeSpectrum (ZMod 6)))
    · exact ⟨0, hp⟩
    · exact ⟨1, hp⟩
  let e := (PaperLib.PrimeSpectrum.ringEquivPiQuotientOfClopenPartition U hdisj hcov).trans
    (RingEquiv.piFinTwo _)
  have hprod : Nonempty (ZMod 6 ≃+*
      (ZMod 6 ⧸ Ideal.span ({1 - (3 : ZMod 6)} : Set (ZMod 6))) ×
      (ZMod 6 ⧸ Ideal.span ({1 - (4 : ZMod 6)} : Set (ZMod 6)))) := by
    rw [← hU0, ← hU1]
    exact ⟨e⟩
  exact ⟨inferInstance, hidem3, hne0, hne1, hnconn, U, hU0, hU1, hdisj, hcov, hprod⟩

-- Example 3: Canonical Sierpiński space `Prop` is a finite non-discrete spectral space whose
-- constructible patch topology is profinite and whose `TauCeti.inverseTopology` is involutive
-- and reverses specialization.
example :
    Nontrivial Prop ∧ Finite Prop ∧ ¬ DiscreteTopology Prop ∧ SpectralSpace Prop ∧
      (CompactSpace (WithConstructibleTopology Prop) ∧
        T2Space (WithConstructibleTopology Prop) ∧
        TotallySeparatedSpace (WithConstructibleTopology Prop) ∧
        TotallyDisconnectedSpace (WithConstructibleTopology Prop)) ∧
      ((True ⤳ False) ∧ ¬ (False ⤳ True)) ∧
      ((@Specializes Prop (TauCeti.inverseTopology Prop) False True) ∧
        ¬ (@Specializes Prop (TauCeti.inverseTopology Prop) True False)) ∧
      (@TauCeti.inverseTopology Prop (TauCeti.inverseTopology Prop) =
        (inferInstance : TopologicalSpace Prop)) := by
  obtain ⟨hnontriv, hfin, hndisc, hspec, _⟩ :=
    SpectralSpace.nontrivial_not_discreteTopology_prop_esakia
  have hTF : (True : Prop) ⤳ (False : Prop) := by
    rw [specializes_iff_forall_open]
    intro U hUo hF
    change IsOpen[_root_.TopologicalSpace.generateFrom {{True}}] U at hUo
    induction hUo with
    | basic s hs =>
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      simp at hF
    | univ => trivial
    | inter s t _ _ hs ht => exact ⟨hs hF.1, ht hF.2⟩
    | sUnion S _ hS => obtain ⟨s, hsS, hFs⟩ := hF; exact ⟨s, hsS, hS s hsS hFs⟩
  have hnFT : ¬ ((False : Prop) ⤳ (True : Prop)) := fun h ↦
    (by simp : (False : Prop) ∉ ({True} : Set Prop)) (h.mem_open isOpen_singleton_true rfl)
  refine ⟨hnontriv, hfin, hndisc, hspec,
    PaperLib.TopologicalSpace.constructiblePatchTopology_profinite Prop, ⟨hTF, hnFT⟩,
    ⟨TauCeti.specializes_inverseTopology_iff.mpr hTF,
      fun h ↦ hnFT (TauCeti.specializes_inverseTopology_iff.mp h)⟩,
    TauCeti.inverseTopology_inverseTopology Prop⟩

end Examples
