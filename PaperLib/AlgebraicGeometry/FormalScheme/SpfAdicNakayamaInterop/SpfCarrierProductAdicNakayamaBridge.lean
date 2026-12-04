/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Artinian.Module

import PaperLib.AlgebraicGeometry.Sites.SpfQuotientSheafInterop.SpfCompletedColimitBasicOpenSheafBridge
import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.AdicCompletion.Semilocal
import PaperLib.RingTheory.MatlisDuality.LatticeDuality
import PaperLib.RingTheory.MatlisDuality.TorsionCompletion
import PaperLib.RingTheory.LocalRing.Semilocal.Basic
import PaperLib.RingTheory.Support.BaseChange
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Carrier
import TauCeti.RingTheory.AdicCompletion.Torsion
import TauCeti.RingTheory.AdicRing.Basic
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.MatlisDuality.FiniteLength
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Support
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Constructions.SumProd

/-!
# Formal Spectrum Carrier Decompositions, Adic Nakayama Lifting, and Torsion Cosupport

Bridges `TauCeti.AlgebraicGeometry.FormalScheme.Spf.Carrier` with finite-product adic ring
identities, topological Nakayama finiteness (`PaperLib.RingTheory.AdicCompletion.Module`),
and complete local/semilocal Artinian torsion cosupport
(`PaperLib.RingTheory.MatlisDuality.{LatticeDuality,TorsionCompletion}`,
`PaperLib.RingTheory.AdicCompletion.Semilocal`).

## Main definitions
* `AlgebraicGeometry.SpfAdicNakayamaInterop.specQuotientHomeomorphOfIsAdic`: canonical
  homeomorphism `Spec (A ⧸ I) ≃ₜ Spec (A ⧸ J)` between quotient spectra for ideals of definition.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.spfCarrierPiCoproductHomeomorph` and
  `AlgebraicGeometry.SpfAdicNakayamaInterop.spfCarrierProdSumHomeomorph`: finite-product and binary
  formal-spectrum coproduct homeomorphisms.

## Main results
* `AlgebraicGeometry.SpfAdicNakayamaInterop.spfCarrier_pi_coproductHomeomorph`,
  `spfComap_basicOpen_preimage_simp`, and `spfHomeomorphSpecQuotient_radical_inv`: finite-product
  coproduct decomposition, basic-open pullback, and radical invariance on `Spf.carrier`.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.completedModule_fg_of_specialFiber_fg` and
  `adicRing_module_fg_iff_specialFiber_fg`: special-fiber and thickening topological Nakayama
  lifting on adic completions, adic rings, and finite products.
* `AlgebraicGeometry.SpfAdicNakayamaInterop.torsionZeroLocus_spfClosedSubset`: closed support of
  Artinian `I`-torsion modules in `Spf.carrier` over complete Noetherian local and semilocal rings,
  plus concrete non-vacuity witnesses on `Fin 2 → ℤ_[2]` and `PowerSeries ℚ`.

All results are proved under standard Lean axioms.
-/

public section

open TopologicalSpace Topology PrimeSpectrum TensorProduct
open TauCeti.FormalScheme

namespace AlgebraicGeometry.SpfAdicNakayamaInterop

/-! ### Section 1: Basic-Open Preimages, Functoriality, and Radical Invariance on `Spf.carrier` -/

section BasicOpenAndRadical

variable {A B C : Type*} [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B] [CommRing C] [TopologicalSpace C]

/-- The set-theoretic preimage of the basic open `D(b)` under `Spf.comap φ hφ` is `D(φ b)`. -/
@[simp]
theorem spfComap_basicOpen_preimage_simp (φ : B →+* A) (hφ : Continuous φ) (b : B) :
    (Spf.comap φ hφ) ⁻¹' (Spf.basicOpen b : Set (Spf.carrier B)) =
      (Spf.basicOpen (φ b) : Set (Spf.carrier A)) := by
  ext p; simp [Spf.mem_basicOpen, Spf.coe_comap_apply]

/-- The `Opens.comap` form of basic-open pullback along a continuous ring homomorphism. -/
theorem spfComap_basicOpen_comap (φ : B →+* A) (hφ : Continuous φ) (b : B) :
    (Spf.basicOpen b).comap (Spf.comap φ hφ) = Spf.basicOpen (φ b) :=
  Spf.comap_basicOpen φ hφ b

/-- Membership characterization for pulling back a basic open along `Spf.comap φ hφ`. -/
theorem mem_spfComap_basicOpen_iff (φ : B →+* A) (hφ : Continuous φ) (b : B)
    (p : Spf.carrier A) :
    Spf.comap φ hφ p ∈ Spf.basicOpen b ↔ φ b ∉ (p : PrimeSpectrum A).asIdeal := by
  simp [Spf.mem_basicOpen, Spf.coe_comap_apply]

/-- Pulling back a product basic open `D(b₁ * b₂)` along `Spf.comap φ hφ` yields the intersection
`D(φ b₁) ∩ D(φ b₂)`. -/
theorem spfComap_basicOpen_mul (φ : B →+* A) (hφ : Continuous φ) (b₁ b₂ : B) :
    (Spf.comap φ hφ) ⁻¹' (Spf.basicOpen (b₁ * b₂) : Set (Spf.carrier B)) =
      (Spf.basicOpen (φ b₁) : Set (Spf.carrier A)) ∩
        (Spf.basicOpen (φ b₂) : Set (Spf.carrier A)) := by
  rw [spfComap_basicOpen_preimage_simp, map_mul, Spf.basicOpen_mul, Opens.coe_inf]

/-- Given an ideal of definition `I` of `A`, the pullback of `D(b)` along `Spf.comap φ hφ` is empty
if and only if `φ b ∈ I.radical`. -/
theorem spfComap_basicOpen_eq_bot_iff {I : Ideal A} (hI : IsAdic I)
    (φ : B →+* A) (hφ : Continuous φ) (b : B) :
    (Spf.basicOpen b).comap (Spf.comap φ hφ) = ⊥ ↔ φ b ∈ I.radical := by
  rw [Spf.comap_basicOpen, Spf.basicOpen_eq_bot_iff hI]

/-- Pulling back a basic open along the identity map on `Spf.carrier A` fixes `D(a)`. -/
theorem spfComap_id_preimage_basicOpen (a : A) :
    (Spf.comap (RingHom.id A) continuous_id) ⁻¹' (Spf.basicOpen a : Set (Spf.carrier A)) =
      (Spf.basicOpen a : Set (Spf.carrier A)) := by simp

/-- Functoriality of basic-open preimages under composition of continuous ring homomorphisms. -/
theorem spfComap_comp_preimage_basicOpen (φ : B →+* A) (hφ : Continuous φ)
    (ψ : C →+* B) (hψ : Continuous ψ) (c : C) :
    (Spf.comap (φ.comp ψ) (hφ.comp hψ)) ⁻¹' (Spf.basicOpen c : Set (Spf.carrier C)) =
      (Spf.comap φ hφ) ⁻¹'
        ((Spf.comap ψ hψ) ⁻¹' (Spf.basicOpen c : Set (Spf.carrier C))) := by simp

/-- A ring homomorphism between adic rings is continuous if and only if the image of the ideal of
definition of the source lies in the radical of the ideal of definition of the target. -/
theorem spfComap_continuous_iff_map_le_radical [IsTopologicalRing A] [TauCeti.IsAdicRing A]
    [IsTopologicalRing B] [TauCeti.IsAdicRing B] (φ : B →+* A) :
    Continuous φ ↔
      (TauCeti.IsAdicRing.ideal B).map φ ≤ (TauCeti.IsAdicRing.ideal A).radical :=
  (TauCeti.IsAdicRing.ideal_spec B).2.1.continuous_iff_map_le_radical
    (TauCeti.IsAdicRing.ideal_spec A).2.1 (TauCeti.IsAdicRing.ideal_spec B).2.1
    (TauCeti.IsAdicRing.ideal_spec B).1

/-- For arbitrary ideals of definition `I` of `A` and finitely generated `J` of `B`, a ring
homomorphism `φ : B →+* A` is continuous if and only if `J.map φ ≤ I.radical`. -/
theorem spfComap_continuous_of_isAdic_iff {I : Ideal A} {J : Ideal B}
    (hI : IsAdic I) (hJ : IsAdic J) (hJfg : J.FG) (φ : B →+* A) :
    Continuous φ ↔ J.map φ ≤ I.radical :=
  hJ.continuous_iff_map_le_radical hI hJ hJfg

/-- If `I` defines the topology of `A`, then `Spf.carrier A` coincides with `V(I.radical)`. -/
theorem spfCarrier_eq_zeroLocus_radical {I : Ideal A} (hI : IsAdic I) :
    Spf.carrier A = PrimeSpectrum.zeroLocus (I.radical : Set A) := by
  rw [Spf.carrier_eq_zeroLocus hI]; ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  exact ⟨fun h ↦ p.isPrime.isRadical.radical_le_iff.mpr h, fun h ↦ Ideal.le_radical.trans h⟩

/-- The inverse of `Spf.homeomorphSpecQuotient` is compatible with the closed immersion
`Spec (A ⧸ I.radical) → Spec (A ⧸ I)` induced by `Ideal.Quotient.factor Ideal.le_radical`. -/
theorem spfHomeomorphSpecQuotient_radical_inv {I : Ideal A} (hI : IsAdic I)
    (hIrad : I.radical.FG) (q : PrimeSpectrum (A ⧸ I.radical)) :
    (Spf.homeomorphSpecQuotient hI).symm
        (PrimeSpectrum.comap (Ideal.Quotient.factor Ideal.le_radical) q) =
      (Spf.homeomorphSpecQuotient (hI.radical hIrad)).symm q :=
  Spf.homeomorphSpecQuotient_symm_comap_factor hI (hI.radical hIrad) Ideal.le_radical q

/-- Forward compatibility of `Spf.homeomorphSpecQuotient` with passage to `I.radical`. -/
theorem spfHomeomorphSpecQuotient_radical_apply {I : Ideal A} (hI : IsAdic I)
    (hIrad : I.radical.FG) (p : Spf.carrier A) :
    PrimeSpectrum.comap (Ideal.Quotient.factor Ideal.le_radical)
        (Spf.homeomorphSpecQuotient (hI.radical hIrad) p) =
      Spf.homeomorphSpecQuotient hI p := by
  apply (Spf.homeomorphSpecQuotient hI).symm.injective
  rw [spfHomeomorphSpecQuotient_radical_inv hI hIrad, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

/-- Canonical homeomorphism `Spec (A ⧸ I) ≃ₜ Spec (A ⧸ J)` between quotient spectra for any two
ideals of definition `I` and `J` of `A`. -/
noncomputable def specQuotientHomeomorphOfIsAdic {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J) :
    PrimeSpectrum (A ⧸ I) ≃ₜ PrimeSpectrum (A ⧸ J) :=
  (Spf.homeomorphSpecQuotient hI).symm.trans (Spf.homeomorphSpecQuotient hJ)

/-- Definitional expansion of `specQuotientHomeomorphOfIsAdic`. -/
theorem specQuotientHomeomorphOfIsAdic_def {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J) :
    specQuotientHomeomorphOfIsAdic hI hJ =
      (Spf.homeomorphSpecQuotient hI).symm.trans (Spf.homeomorphSpecQuotient hJ) := by rfl

/-- Evaluation formula for `specQuotientHomeomorphOfIsAdic`. -/
@[simp]
theorem specQuotientHomeomorphOfIsAdic_apply {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J)
    (q : PrimeSpectrum (A ⧸ I)) :
    specQuotientHomeomorphOfIsAdic hI hJ q =
      Spf.homeomorphSpecQuotient hJ ((Spf.homeomorphSpecQuotient hI).symm q) := by rfl

/-- The inverse of `specQuotientHomeomorphOfIsAdic hI hJ` is
`specQuotientHomeomorphOfIsAdic hJ hI`. -/
theorem specQuotientHomeomorphOfIsAdic_symm {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J) :
    (specQuotientHomeomorphOfIsAdic hI hJ).symm = specQuotientHomeomorphOfIsAdic hJ hI := by
  ext; rfl

/-- Evaluation formula for the inverse of `specQuotientHomeomorphOfIsAdic`. -/
@[simp]
theorem specQuotientHomeomorphOfIsAdic_symm_apply {I J : Ideal A} (hI : IsAdic I) (hJ : IsAdic J)
    (q : PrimeSpectrum (A ⧸ J)) :
    (specQuotientHomeomorphOfIsAdic hI hJ).symm q =
      Spf.homeomorphSpecQuotient hI ((Spf.homeomorphSpecQuotient hJ).symm q) := by rfl

/-- Reflexivity of `specQuotientHomeomorphOfIsAdic`. -/
@[simp]
theorem specQuotientHomeomorphOfIsAdic_refl {I : Ideal A} (hI : IsAdic I) :
    specQuotientHomeomorphOfIsAdic hI hI = Homeomorph.refl (PrimeSpectrum (A ⧸ I)) := by ext; simp

/-- Transitivity of `specQuotientHomeomorphOfIsAdic`. -/
@[simp]
theorem specQuotientHomeomorphOfIsAdic_trans {I J K : Ideal A} (hI : IsAdic I) (hJ : IsAdic J)
    (hK : IsAdic K) :
    (specQuotientHomeomorphOfIsAdic hI hJ).trans (specQuotientHomeomorphOfIsAdic hJ hK) =
      specQuotientHomeomorphOfIsAdic hI hK := by ext; simp

/-- The inverse of `Spf.homeomorphSpecQuotient hI` pulls the basic open `D(f)` of `Spf A` back to
the basic open `D(mk f)` of `Spec (A ⧸ I)`. -/
theorem spfHomeomorphSpecQuotient_symm_basicOpen_preimage {I : Ideal A} (hI : IsAdic I) (f : A) :
    (Spf.homeomorphSpecQuotient hI).symm ⁻¹' (Spf.basicOpen f : Set (Spf.carrier A)) =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I f) : Set (PrimeSpectrum (A ⧸ I))) := by
  ext q
  simp only [Set.mem_preimage, SetLike.mem_coe, Spf.mem_basicOpen,
    Spf.coe_homeomorphSpecQuotient_symm_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    PrimeSpectrum.mem_basicOpen]

/-- The image of the basic open `D(f)` under `Spf.homeomorphSpecQuotient hI` is the basic open
`D(mk f)` in `Spec (A ⧸ I)`. -/
theorem spfHomeomorphSpecQuotient_basicOpen_image {I : Ideal A} (hI : IsAdic I) (f : A) :
    Spf.homeomorphSpecQuotient hI '' (Spf.basicOpen f : Set (Spf.carrier A)) =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I f) : Set (PrimeSpectrum (A ⧸ I))) := by
  rw [Homeomorph.image_eq_preimage_symm, spfHomeomorphSpecQuotient_symm_basicOpen_preimage]

end BasicOpenAndRadical

/-! ### Section 2: Finite-Product Formal-Spectrum Coproduct Decomposition -/

section FiniteProductCoproduct

private lemma coe_comap_eval_apply {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, TopologicalSpace (A i)] (i : ι) (p : Spf.carrier (A i)) :
    (Spf.comap (Pi.evalRingHom A i) (continuous_apply i) p : PrimeSpectrum (∀ j, A j)) =
      PrimeSpectrum.comap (Pi.evalRingHom A i) p :=
  Spf.coe_comap_apply (Pi.evalRingHom A i) (continuous_apply i) p

private lemma ideal_map_surj_coe {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (J : Ideal R) : (J.map φ : Set S) = φ '' (J : Set R) := by
  ext s; exact ⟨fun hs ↦ (Ideal.mem_map_iff_of_surjective φ hφ).mp hs,
    fun ⟨_, hx, h⟩ ↦ h ▸ Ideal.mem_map_of_mem φ hx⟩

private lemma spf_lift_of_ker_le {R S : Type*} [CommRing R] [TopologicalSpace R]
    [CommRing S] [TopologicalSpace S] (φ : R →+* S) (hφc : Continuous φ)
    (hφs : Function.Surjective φ) (hφo : IsOpenMap φ) (P : Spf.carrier R)
    (hker : RingHom.ker φ ≤ P.1.asIdeal) :
    ∃ q : Spf.carrier S, Spf.comap φ hφc q = P := by
  let Q : Ideal S := P.1.asIdeal.map φ
  refine ⟨⟨⟨Q, Ideal.map_isPrime_of_surjective hφs hker⟩,
    Spf.mem_carrier.mpr (ideal_map_surj_coe φ hφs _ ▸ hφo _ (Spf.mem_carrier.mp P.2))⟩,
    Subtype.ext ?_⟩
  rw [Spf.coe_comap_apply]
  exact PrimeSpectrum.ext (by
    change Q.comap φ = P.1.asIdeal
    rw [Ideal.comap_map_of_surjective φ hφs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker])

private noncomputable def homeomorphOfBijectiveOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hbij : Function.Bijective f)
    (hcont : Continuous f) (hopen : IsOpenMap f) : X ≃ₜ Y where
  toEquiv := Equiv.ofBijective f hbij
  continuous_toFun := hcont
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    have hpre : (Equiv.ofBijective f hbij).symm ⁻¹' U = f '' U := by
      ext y; exact ⟨fun hy ↦ ⟨_, hy, (Equiv.ofBijective f hbij).apply_symm_apply y⟩,
        fun ⟨_, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
    exact hpre.symm ▸ hopen U hU

private lemma pi_carrier_coproduct_bijective {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] :
    Function.Bijective (fun s : Σ i, Spf.carrier (A i) ↦
      Spf.comap (Pi.evalRingHom A s.1) (continuous_apply s.1) s.2) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨i, p⟩ ⟨j, q⟩ h
    have h_ideal : p.1.asIdeal.comap (Pi.evalRingHom A i) =
        q.1.asIdeal.comap (Pi.evalRingHom A j) := by
      simpa [coe_comap_eval_apply] using congrArg (fun x : Spf.carrier (∀ k, A k) ↦ x.1.asIdeal) h
    have hij : i = j := by
      by_contra hne
      have he : (Pi.single i (1 : A i) : ∀ k, A k) ∈ q.1.asIdeal.comap (Pi.evalRingHom A j) := by
        simp [Ideal.mem_comap, Pi.single_eq_of_ne (Ne.symm hne)]
      rw [← h_ideal] at he
      exact p.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [Ideal.mem_comap] using he))
    subst hij
    have hpq : p = q := Subtype.ext (PrimeSpectrum.ext
      (Ideal.comap_injective_of_surjective _ (Function.surjective_eval i) h_ideal))
    subst hpq; rfl
  · intro P
    obtain ⟨i, hi⟩ : ∃ i : ι, (Pi.single i (1 : A i) : ∀ k, A k) ∉ P.1.asIdeal := by
      by_contra! hall
      have h1 : (1 : ∀ k, A k) ∈ P.1.asIdeal := by
        rw [show (1 : ∀ k, A k) = ∑ i : ι, Pi.single i (1 : A i) by ext j; simp [Finset.sum_apply]]
        exact Ideal.sum_mem _ fun i _ ↦ hall i
      exact P.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hker : RingHom.ker (Pi.evalRingHom A i) ≤ P.1.asIdeal := fun x hx ↦ by
      have hxi : x i = 0 := hx
      have hmul : (Pi.single i (1 : A i) : ∀ k, A k) * x = 0 := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hxi]
        · simp [Pi.single_eq_of_ne hki]
      exact (P.1.isPrime.mem_or_mem (hmul ▸ P.1.asIdeal.zero_mem)).resolve_left hi
    obtain ⟨q, hq⟩ := spf_lift_of_ker_le (Pi.evalRingHom A i) (continuous_apply i)
      (Function.surjective_eval i) (isOpenMap_eval i) P hker
    exact ⟨⟨i, q⟩, hq⟩

/-- For a finite product of topological rings with ideals of definition `I i`, a prime of
`∀ i, A i` lies in `Spf.carrier (∀ i, A i)` if and only if it contains `Ideal.pi I`. -/
theorem spfCarrier_pi_mem_iff_of_isAdic {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i))
    {P : PrimeSpectrum (∀ i, A i)} :
    P ∈ Spf.carrier (∀ i, A i) ↔ Ideal.pi I ≤ P.asIdeal :=
  Spf.mem_carrier_iff_le (isAdic_pi_of_forall hI)

/-- For a finite product of topological rings with ideals of definition `I i`, the formal spectrum
carrier equals the zero locus of the product of `(n + 1)`-th powers
`Ideal.pi (fun i ↦ I i ^ (n + 1))`. -/
theorem spfCarrier_pi_eq_zeroLocus_pow {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) (n : ℕ) :
    Spf.carrier (∀ i, A i) =
      PrimeSpectrum.zeroLocus ((Ideal.pi fun i ↦ I i ^ (n + 1) : Ideal (∀ i, A i)) :
        Set (∀ i, A i)) := by
  have hpow : IsAdic (Ideal.pi I ^ (n + 1)) :=
    is_ideal_adic_pow (isAdic_pi_of_forall hI) (Nat.succ_pos n)
  rw [← isAdic_pi_pow_eq, Spf.carrier_eq_zeroLocus hpow]

/-- Pulling back a prime `p : PrimeSpectrum (A i)` along the `i`-th projection lands in
`Spf.carrier (∀ j, A j)` if and only if `p` is an open prime of `A i`. -/
theorem spfCarrier_pi_sigmaToPi_mem_iff {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    (i : ι) (p : PrimeSpectrum (A i)) :
    PrimeSpectrum.comap (Pi.evalRingHom A i) p ∈ Spf.carrier (∀ j, A j) ↔
      p ∈ Spf.carrier (A i) := by
  refine ⟨fun hp ↦ Spf.mem_carrier.mpr ?_,
    fun hp ↦ Spf.mem_carrier.mpr ((Spf.mem_carrier.mp hp).preimage (continuous_apply i))⟩
  have h_img := isOpenMap_eval i _ (Spf.mem_carrier.mp hp)
  have h_eq : (Pi.evalRingHom A i) ''
      ((p.asIdeal.comap (Pi.evalRingHom A i) : Ideal (∀ j, A j)) : Set (∀ j, A j)) =
      (p.asIdeal : Set (A i)) := by
    rw [← ideal_map_surj_coe _ (Function.surjective_eval i),
      Ideal.map_comap_of_surjective _ (Function.surjective_eval i)]
  exact h_eq ▸ h_img

/-- **Finite-product formal-spectrum coproduct decomposition**: for any finite family of
topological commutative rings `A i`, the formal spectrum carrier of the product `∀ i, A i` is
canonically homeomorphic to the topological disjoint union `Σ i, Spf.carrier (A i)`. -/
noncomputable def spfCarrierPiCoproductHomeomorph {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] :
    (Σ i, Spf.carrier (A i)) ≃ₜ Spf.carrier (∀ i, A i) := by
  classical
  let f : (Σ i, Spf.carrier (A i)) → Spf.carrier (∀ i, A i) :=
    fun s ↦ Spf.comap (Pi.evalRingHom A s.1) (continuous_apply s.1) s.2
  have hbij : Function.Bijective f := pi_carrier_coproduct_bijective A
  refine homeomorphOfBijectiveOpen f hbij
    (continuous_sigma fun i ↦ (Spf.comap (Pi.evalRingHom A i) (continuous_apply i)).continuous)
    fun U hU ↦ ?_
  let mk : ∀ i : ι, Spf.carrier (A i) → Σ j, Spf.carrier (A j) := fun i p ↦ ⟨i, p⟩
  have hU_eq : U = ⋃ i : ι, mk i '' (mk i ⁻¹' U) := by
    ext ⟨i, p⟩
    exact ⟨fun hp ↦ Set.mem_iUnion.mpr ⟨i, p, hp, rfl⟩,
      fun hp ↦ by rcases Set.mem_iUnion.mp hp with ⟨j, q, hq, hEq⟩; cases hEq; exact hq⟩
  rw [hU_eq, Set.image_iUnion]
  refine isOpen_iUnion fun i ↦ ?_
  have hbasis := (Spf.isBasis_basicOpen (A := A i)).isOpen_iff.mp (isOpen_sigma_iff.mp hU i)
  have h_eq : f '' (mk i '' (mk i ⁻¹' U)) =
      ⋃ (a : A i) (_ : (Spf.basicOpen a : Set (Spf.carrier (A i))) ⊆ mk i ⁻¹' U),
        (Spf.basicOpen (Pi.single i a) : Set (Spf.carrier (∀ j, A j))) := by
    ext P; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rcases hbasis p hp with ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hpa, haU⟩
      refine Set.mem_iUnion₂.mpr ⟨a, haU, ?_⟩
      dsimp only [f, mk]; rw [SetLike.mem_coe, Spf.mem_basicOpen, coe_comap_eval_apply]
      simpa [Spf.mem_basicOpen] using hpa
    · intro hP
      rcases Set.mem_iUnion₂.mp hP with ⟨a, haU, hPa⟩
      rcases hbij.2 P with ⟨⟨j, q⟩, rfl⟩
      have hPa' : Pi.single i a ∉ (PrimeSpectrum.comap (Pi.evalRingHom A j) q).asIdeal := by
        have h1 := Spf.mem_basicOpen.mp hPa; dsimp only [f] at h1
        rwa [coe_comap_eval_apply] at h1
      have hji : j = i := by
        by_contra hne; exact hPa' (by simp [Ideal.mem_comap, Pi.single_eq_of_ne hne])
      subst hji
      exact ⟨⟨j, q⟩, ⟨q, haU (by simpa [Spf.mem_basicOpen, Ideal.mem_comap] using hPa'), rfl⟩, rfl⟩
  rw [h_eq]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ (Spf.basicOpen (Pi.single i a)).isOpen

/-- **Finite-product formal-spectrum coproduct decomposition**: for any finite family of
topological commutative rings `A i`, the canonical coordinate-pullback map
`(Σ i, Spf.carrier (A i)) → Spf.carrier (∀ i, A i)` is a homeomorphism. -/
theorem spfCarrier_pi_coproductHomeomorph {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] :
    IsHomeomorph (fun s : Σ i, Spf.carrier (A i) ↦
      Spf.comap (Pi.evalRingHom A s.1) (continuous_apply s.1) s.2) :=
  (spfCarrierPiCoproductHomeomorph A).isHomeomorph

/-- Forward evaluation of `spfCarrierPiCoproductHomeomorph`. -/
@[simp]
theorem spfCarrier_pi_coproductHomeomorph_apply {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) (p : Spf.carrier (A i)) :
    spfCarrierPiCoproductHomeomorph A ⟨i, p⟩ =
      Spf.comap (Pi.evalRingHom A i) (continuous_apply i) p := by rfl

/-- Underlying prime spectrum evaluation of `spfCarrierPiCoproductHomeomorph`. -/
theorem spfCarrier_pi_coproductHomeomorph_val {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) (p : Spf.carrier (A i)) :
    (spfCarrierPiCoproductHomeomorph A ⟨i, p⟩ : PrimeSpectrum (∀ j, A j)) =
      PrimeSpectrum.comap (Pi.evalRingHom A i) p := by
  rw [spfCarrier_pi_coproductHomeomorph_apply]; exact coe_comap_eval_apply A i p

/-- Preimage of a basic open `D(x)` of `Spf (∀ i, A i)` under `spfCarrier_pi_coproductHomeomorph`
decomposes as the disjoint union of the basic opens `D(x i)` in the summands. -/
@[simp]
theorem spfCarrier_pi_coproductHomeomorph_basicOpen_preimage {ι : Type*} [Finite ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] (x : ∀ i, A i) :
    (spfCarrierPiCoproductHomeomorph A) ⁻¹'
        (Spf.basicOpen x : Set (Spf.carrier (∀ i, A i))) =
      ⋃ i : ι, Sigma.mk i '' (Spf.basicOpen (x i) : Set (Spf.carrier (A i))) := by
  ext ⟨i, p⟩; constructor
  · intro hp
    rw [Set.mem_preimage, SetLike.mem_coe, Spf.mem_basicOpen,
      spfCarrier_pi_coproductHomeomorph_val] at hp
    exact Set.mem_iUnion.mpr ⟨i, p, by simpa [SetLike.mem_coe, Spf.mem_basicOpen] using hp, rfl⟩
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨j, q, hq, hEq⟩; cases hEq
    rw [Set.mem_preimage, SetLike.mem_coe, Spf.mem_basicOpen, spfCarrier_pi_coproductHomeomorph_val]
    simpa [SetLike.mem_coe, Spf.mem_basicOpen, Ideal.mem_comap] using hq

/-- Image of a summand basic open `D(a)` under `spfCarrier_pi_coproductHomeomorph` is the basic
open `D(Pi.single i a)` of `Spf (∀ j, A j)`. -/
theorem spfCarrier_pi_coproductHomeomorph_single_image {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) (a : A i) :
    spfCarrierPiCoproductHomeomorph A ''
        (Sigma.mk i '' (Spf.basicOpen a : Set (Spf.carrier (A i)))) =
      (Spf.basicOpen (Pi.single i a) : Set (Spf.carrier (∀ j, A j))) := by
  ext P; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Spf.mem_basicOpen, spfCarrier_pi_coproductHomeomorph_val]
    simpa [SetLike.mem_coe, Spf.mem_basicOpen, Ideal.mem_comap] using hp
  · intro hP
    rcases (spfCarrierPiCoproductHomeomorph A).surjective P with ⟨⟨j, q⟩, rfl⟩
    have hP' : Pi.single i a ∉ (PrimeSpectrum.comap (Pi.evalRingHom A j) q).asIdeal := by
      have h1 := Spf.mem_basicOpen.mp hP; rwa [spfCarrier_pi_coproductHomeomorph_val] at h1
    have hji : j = i := by
      by_contra hne; exact hP' (by simp [Ideal.mem_comap, Pi.single_eq_of_ne hne])
    subst hji
    exact ⟨⟨j, q⟩, ⟨q, by simpa [SetLike.mem_coe, Spf.mem_basicOpen, Ideal.mem_comap] using hP',
      rfl⟩, rfl⟩

/-- The `i`-th summand of `spfCarrier_pi_coproductHomeomorph` has range equal to the basic open
`D(Pi.single i 1)` cut out by the `i`-th orthogonal idempotent. -/
theorem spfCarrier_pi_coproductHomeomorph_range_eq_basicOpen {ι : Type*} [Finite ι]
    [DecidableEq ι] (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    (i : ι) :
    Set.range (fun p : Spf.carrier (A i) ↦ spfCarrierPiCoproductHomeomorph A ⟨i, p⟩) =
      (Spf.basicOpen (Pi.single i (1 : A i)) : Set (Spf.carrier (∀ j, A j))) := by
  rw [← spfCarrier_pi_coproductHomeomorph_single_image A i 1, Spf.basicOpen_one, Opens.coe_top,
    Set.image_univ, ← Set.range_comp]; rfl

/-- Each summand embeds as a clopen subset of `Spf.carrier (∀ j, A j)`. -/
theorem spfCarrier_pi_coproductHomeomorph_isClopen_range {ι : Type*} [Finite ι]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) :
    IsClopen (Set.range (fun p : Spf.carrier (A i) ↦
      spfCarrierPiCoproductHomeomorph A ⟨i, p⟩)) := by
  let mk : Spf.carrier (A i) → Σ j, Spf.carrier (A j) := fun p ↦ ⟨i, p⟩
  rw [show Set.range (fun p : Spf.carrier (A i) ↦ spfCarrierPiCoproductHomeomorph A ⟨i, p⟩) =
      spfCarrierPiCoproductHomeomorph A '' Set.range mk by rw [← Set.range_comp]; rfl]
  have hclopen : IsClopen (Set.range mk) :=
    ⟨isOpen_compl_iff.mp (isOpen_sigma_iff.mpr fun j ↦ by
        by_cases hij : j = i
        · subst hij; convert isOpen_empty; ext p; simp [mk]
        · convert isOpen_univ; ext p; simp [mk, Ne.symm hij]),
      isOpen_sigma_iff.mpr fun j ↦ by
        by_cases hij : j = i
        · subst hij; convert isOpen_univ; ext p; simp [mk]
        · convert isOpen_empty; ext p; simp [mk, Ne.symm hij]⟩
  exact ⟨(spfCarrierPiCoproductHomeomorph A).isClosed_image.mpr hclopen.1,
    (spfCarrierPiCoproductHomeomorph A).isOpenMap _ hclopen.2⟩

/-- The formal spectrum of a finite product is nonempty if and only if at least one factor has
nonempty formal spectrum. -/
theorem spfCarrier_pi_nonempty_iff {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] :
    (Spf.carrier (∀ i, A i)).Nonempty ↔ ∃ i, (Spf.carrier (A i)).Nonempty :=
  ⟨fun ⟨P, hP⟩ ↦ let ⟨⟨i, p⟩, _⟩ := (spfCarrierPiCoproductHomeomorph A).surjective ⟨P, hP⟩
      ⟨i, p.1, p.2⟩,
    fun ⟨i, p, hp⟩ ↦ ⟨_, (spfCarrierPiCoproductHomeomorph A ⟨i, ⟨p, hp⟩⟩).2⟩⟩

/-- The formal spectrum of a finite product is empty if and only if every factor has empty formal
spectrum. -/
theorem spfCarrier_pi_eq_empty_iff {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] :
    Spf.carrier (∀ i, A i) = ∅ ↔ ∀ i, Spf.carrier (A i) = ∅ := by
  simp only [← Set.not_nonempty_iff_eq_empty, spfCarrier_pi_nonempty_iff, not_exists]

/-- When each factor has an ideal of definition `I i`, the formal spectrum of the finite product
is empty if and only if every `I i` is the unit ideal. -/
theorem spfCarrier_pi_eq_empty_iff_of_isAdic {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i)) :
    Spf.carrier (∀ i, A i) = ∅ ↔ ∀ i, I i = ⊤ := by
  rw [spfCarrier_pi_eq_empty_iff]
  exact forall_congr' fun i ↦ Spf.carrier_eq_empty_iff (hI i)

private lemma coe_comap_fst_apply (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] (p : Spf.carrier A) :
    (Spf.comap (RingHom.fst A B) continuous_fst p : PrimeSpectrum (A × B)) =
      PrimeSpectrum.comap (RingHom.fst A B) p := Spf.coe_comap_apply _ _ p

private lemma coe_comap_snd_apply (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] (q : Spf.carrier B) :
    (Spf.comap (RingHom.snd A B) continuous_snd q : PrimeSpectrum (A × B)) =
      PrimeSpectrum.comap (RingHom.snd A B) q := Spf.coe_comap_apply _ _ q

private lemma prod_carrier_sum_bijective (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] :
    Function.Bijective (Sum.elim
      (Spf.comap (RingHom.fst A B) continuous_fst)
      (Spf.comap (RingHom.snd A B) continuous_snd)) := by
  have h12 : ∀ (p : Spf.carrier A) (q : Spf.carrier B),
      Spf.comap (RingHom.fst A B) continuous_fst p ≠
        Spf.comap (RingHom.snd A B) continuous_snd q := fun p q h ↦ by
    have hI : p.1.asIdeal.comap (RingHom.fst A B) = q.1.asIdeal.comap (RingHom.snd A B) := by
      simpa [coe_comap_fst_apply, coe_comap_snd_apply] using
        congrArg (fun x : Spf.carrier (A × B) ↦ x.1.asIdeal) h
    have hmem : ((1, 0) : A × B) ∈ p.1.asIdeal.comap (RingHom.fst A B) :=
      hI ▸ (by simp [Ideal.mem_comap] : ((1, 0) : A × B) ∈ q.1.asIdeal.comap (RingHom.snd A B))
    exact p.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  refine ⟨?_, fun P ↦ ?_⟩
  · rintro (p | p) (q | q) h
    · have hI : p.1.asIdeal.comap (RingHom.fst A B) = q.1.asIdeal.comap (RingHom.fst A B) := by
        simpa [coe_comap_fst_apply] using congrArg (fun x : Spf.carrier (A × B) ↦ x.1.asIdeal) h
      exact congrArg Sum.inl (Subtype.ext (PrimeSpectrum.ext
        (Ideal.comap_injective_of_surjective _ Prod.fst_surjective hI)))
    · exact (h12 p q h).elim
    · exact (h12 q p h.symm).elim
    · have hI : p.1.asIdeal.comap (RingHom.snd A B) = q.1.asIdeal.comap (RingHom.snd A B) := by
        simpa [coe_comap_snd_apply] using congrArg (fun x : Spf.carrier (A × B) ↦ x.1.asIdeal) h
      exact congrArg Sum.inr (Subtype.ext (PrimeSpectrum.ext
        (Ideal.comap_injective_of_surjective _ Prod.snd_surjective hI)))
  · by_cases h1 : ((1, 0) : A × B) ∉ P.1.asIdeal
    · have hker : RingHom.ker (RingHom.fst A B) ≤ P.1.asIdeal := fun x hx ↦
        (P.1.isPrime.mem_or_mem (by
          rw [show ((1, 0) : A × B) * x = 0 by ext <;> simp [show x.1 = 0 from hx]]
          exact P.1.asIdeal.zero_mem)).resolve_left h1
      obtain ⟨q, hq⟩ := spf_lift_of_ker_le (RingHom.fst A B) continuous_fst Prod.fst_surjective
        isOpenMap_fst P hker
      exact ⟨Sum.inl q, hq⟩
    · push Not at h1
      have h2 : ((0, 1) : A × B) ∉ P.1.asIdeal := fun h2 ↦
        P.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          ((show ((1, 0) : A × B) + (0, 1) = 1 by ext <;> simp) ▸ P.1.asIdeal.add_mem h1 h2))
      have hker : RingHom.ker (RingHom.snd A B) ≤ P.1.asIdeal := fun x hx ↦
        (P.1.isPrime.mem_or_mem (by
          rw [show ((0, 1) : A × B) * x = 0 by ext <;> simp [show x.2 = 0 from hx]]
          exact P.1.asIdeal.zero_mem)).resolve_left h2
      obtain ⟨q, hq⟩ := spf_lift_of_ker_le (RingHom.snd A B) continuous_snd Prod.snd_surjective
        isOpenMap_snd P hker
      exact ⟨Sum.inr q, hq⟩

private lemma isOpen_sum_branch_image {A B : Type*} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] {S : Set (Spf.carrier A)} (hS : IsOpen S) :
    IsOpen (Spf.comap (RingHom.fst A B) continuous_fst '' S) := by
  have hbij := prod_carrier_sum_bijective A B
  have hbasis := (Spf.isBasis_basicOpen (A := A)).isOpen_iff.mp hS
  have h_eq : Spf.comap (RingHom.fst A B) continuous_fst '' S =
      ⋃ (a : A) (_ : (Spf.basicOpen a : Set (Spf.carrier A)) ⊆ S),
        (Spf.basicOpen ((a, 0) : A × B) : Set (Spf.carrier (A × B))) := by
    ext P; constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hbasis p hp with ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hpa, haS⟩
      refine Set.mem_iUnion₂.mpr ⟨a, haS, ?_⟩
      rw [SetLike.mem_coe, Spf.mem_basicOpen, coe_comap_fst_apply]
      simpa [Spf.mem_basicOpen] using hpa
    · intro hP
      rcases Set.mem_iUnion₂.mp hP with ⟨a, haS, hPa⟩
      rcases hbij.2 P with ⟨q | q, rfl⟩
      · have h1 : ((a, 0) : A × B) ∉ (Spf.comap (RingHom.fst A B) continuous_fst q).1.asIdeal :=
          Spf.mem_basicOpen.mp hPa
        rw [coe_comap_fst_apply] at h1
        exact ⟨q, haS (by simpa [Spf.mem_basicOpen, Ideal.mem_comap] using h1), rfl⟩
      · have h1 : ((a, 0) : A × B) ∉ (Spf.comap (RingHom.snd A B) continuous_snd q).1.asIdeal :=
          Spf.mem_basicOpen.mp hPa
        rw [coe_comap_snd_apply] at h1; exact (h1 (by simp [Ideal.mem_comap])).elim
  rw [h_eq]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ (Spf.basicOpen ((a, 0) : A × B)).isOpen

/-- Binary specialization of the formal-spectrum coproduct decomposition:
`Spf.carrier A ⊕ Spf.carrier B ≃ₜ Spf.carrier (A × B)`. -/
noncomputable def spfCarrierProdSumHomeomorph (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] :
    Spf.carrier A ⊕ Spf.carrier B ≃ₜ Spf.carrier (A × B) := by
  let f : Spf.carrier A ⊕ Spf.carrier B → Spf.carrier (A × B) :=
    Sum.elim (Spf.comap (RingHom.fst A B) continuous_fst)
      (Spf.comap (RingHom.snd A B) continuous_snd)
  refine homeomorphOfBijectiveOpen f (prod_carrier_sum_bijective A B)
    (Continuous.sumElim (Spf.comap (RingHom.fst A B) continuous_fst).continuous
      (Spf.comap (RingHom.snd A B) continuous_snd).continuous) fun U hU ↦ ?_
  rw [show U = Sum.inl '' (Sum.inl ⁻¹' U) ∪ Sum.inr '' (Sum.inr ⁻¹' U) by ext (p | q) <;> simp,
    Set.image_union, Set.image_image, Set.image_image]
  refine IsOpen.union (isOpen_sum_branch_image (isOpen_sum_iff.mp hU).1) ?_
  change IsOpen (Spf.comap (RingHom.snd A B) continuous_snd '' (Sum.inr ⁻¹' U))
  let swapRing : A × B ≃+* B × A := RingEquiv.prodComm
  have hswap_eq (q : Spf.carrier B) (P : Spf.carrier (A × B)) :
      Spf.comap (RingHom.fst B A) continuous_fst q =
          Spf.comap swapRing.symm.toRingHom continuous_swap P ↔
        Spf.comap (RingHom.snd A B) continuous_snd q = P := by
    have hL (b : B) (a : A) := congrArg (fun x : PrimeSpectrum (B × A) ↦ (b, a) ∈ x.asIdeal)
      (coe_comap_fst_apply B A q)
    have hR (b : B) (a : A) := congrArg (fun x : PrimeSpectrum (B × A) ↦ (b, a) ∈ x.asIdeal)
      (Spf.coe_comap_apply swapRing.symm.toRingHom continuous_swap P)
    have hS (a : A) (b : B) := congrArg (fun x : PrimeSpectrum (A × B) ↦ (a, b) ∈ x.asIdeal)
      (coe_comap_snd_apply A B q)
    have hsw (b : B) (a : A) : swapRing.symm.toRingHom (b, a) = (a, b) := rfl
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.coe_fst, RingHom.coe_snd,
      hsw] at hL hR hS
    constructor <;> intro h <;> refine Subtype.ext (PrimeSpectrum.ext ?_)
    · ext ⟨a, b⟩
      exact Iff.of_eq ((hS a b).trans ((hL b a).symm.trans
        ((congrArg (fun x : Spf.carrier (B × A) ↦ (b, a) ∈ x.1.asIdeal) h).trans (hR b a))))
    · ext ⟨b, a⟩
      exact Iff.of_eq ((hL b a).trans ((hS a b).symm.trans
        ((congrArg (fun x : Spf.carrier (A × B) ↦ (a, b) ∈ x.1.asIdeal) h).trans (hR b a).symm)))
  have hswap : Spf.comap (RingHom.snd A B) continuous_snd '' (Sum.inr ⁻¹' U) =
      Spf.comap swapRing.symm.toRingHom continuous_swap ⁻¹'
        (Spf.comap (RingHom.fst B A) continuous_fst '' (Sum.inr ⁻¹' U)) := by
    ext P; simp only [Set.mem_preimage, Set.mem_image, hswap_eq]
  rw [hswap]
  exact (isOpen_sum_branch_image (isOpen_sum_iff.mp hU).2).preimage
    (Spf.comap swapRing.symm.toRingHom continuous_swap).continuous


/-- Evaluation of `spfCarrierProdSumHomeomorph` on the left summand. -/
@[simp]
theorem spfCarrierProdSumHomeomorph_inl (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] (p : Spf.carrier A) :
    spfCarrierProdSumHomeomorph A B (Sum.inl p) =
      Spf.comap (RingHom.fst A B) continuous_fst p := by rfl

/-- Evaluation of `spfCarrierProdSumHomeomorph` on the right summand. -/
@[simp]
theorem spfCarrierProdSumHomeomorph_inr (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] (q : Spf.carrier B) :
    spfCarrierProdSumHomeomorph A B (Sum.inr q) =
      Spf.comap (RingHom.snd A B) continuous_snd q := by rfl

/-- Preimage of a basic open `D(a, b)` under `spfCarrierProdSumHomeomorph`. -/
@[simp]
theorem spfCarrierProdSumHomeomorph_basicOpen_preimage (A B : Type*) [CommRing A]
    [TopologicalSpace A] [CommRing B] [TopologicalSpace B] (a : A) (b : B) :
    (spfCarrierProdSumHomeomorph A B) ⁻¹'
        (Spf.basicOpen ((a, b) : A × B) : Set (Spf.carrier (A × B))) =
      Sum.inl '' (Spf.basicOpen a : Set (Spf.carrier A)) ∪
        Sum.inr '' (Spf.basicOpen b : Set (Spf.carrier B)) := by
  ext (p | q)
  · simp only [Set.mem_preimage, spfCarrierProdSumHomeomorph_inl, SetLike.mem_coe,
      Spf.mem_basicOpen, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, or_false]
    rw [coe_comap_fst_apply]; simp [Ideal.mem_comap]
  · simp only [Set.mem_preimage, spfCarrierProdSumHomeomorph_inr, SetLike.mem_coe,
      Spf.mem_basicOpen, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or]
    rw [coe_comap_snd_apply]; simp [Ideal.mem_comap]

/-- Nonemptiness of the formal spectrum of a binary product. -/
theorem spfCarrier_prod_nonempty_iff (A B : Type*) [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] :
    (Spf.carrier (A × B)).Nonempty ↔
      (Spf.carrier A).Nonempty ∨ (Spf.carrier B).Nonempty :=
  ⟨fun ⟨P, hP⟩ ↦ match (spfCarrierProdSumHomeomorph A B).surjective ⟨P, hP⟩ with
      | ⟨Sum.inl p, _⟩ => Or.inl ⟨p.1, p.2⟩
      | ⟨Sum.inr q, _⟩ => Or.inr ⟨q.1, q.2⟩,
    fun h ↦ h.elim (fun ⟨p, hp⟩ ↦ ⟨_, (spfCarrierProdSumHomeomorph A B (Sum.inl ⟨p, hp⟩)).2⟩)
      (fun ⟨q, hq⟩ ↦ ⟨_, (spfCarrierProdSumHomeomorph A B (Sum.inr ⟨q, hq⟩)).2⟩)⟩

end FiniteProductCoproduct

/-! ### Section 3: Topological Nakayama Lifting on Adic Completions and Adic Rings -/

section TopologicalNakayama

private theorem ideal_fg_pi_aux {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
    {I : ∀ i, Ideal (A i)} (h : ∀ i, (I i).FG) : (Ideal.pi I).FG := by
  classical
  have := Fintype.ofFinite ι; choose G hG using h
  refine ⟨Finset.univ.biUnion fun i ↦ (G i).image (Pi.single i),
    le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨i, -, hxi⟩
    rcases Finset.mem_image.mp hxi with ⟨r, hr, rfl⟩
    exact Ideal.single_mem_pi ((hG i) ▸ Ideal.subset_span hr)
  · rw [show x = ∑ i : ι, Pi.single i (x i) by ext j; simp [Finset.sum_apply]]
    refine Ideal.sum_mem _ fun i _ ↦ Submodule.span_induction
      (p := fun z _ ↦ Pi.single i z ∈ Ideal.span _)
      (fun a ha ↦ Ideal.subset_span <| Finset.mem_coe.mpr <|
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ha⟩)
      (by rw [Pi.single_zero]; exact zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [Pi.single_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by
        rw [show (Pi.single i (c • u) : ∀ j, A j) = Pi.single i c * Pi.single i u by
          ext j; by_cases hij : j = i <;> [subst hij; skip] <;> simp [*]]
        exact Ideal.mul_mem_left _ _ hu) ((hG i).symm ▸ hx i)

private theorem isAdicComplete_pi_aux {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] {I : ∀ i, Ideal (A i)} (h : ∀ i, IsAdicComplete (I i) (A i)) :
    IsAdicComplete (Ideal.pi I) (∀ i, A i) := by
  rw [isAdicComplete_iff]
  refine ⟨by simp only [isHausdorff_iff, SModEq.zero, smul_eq_mul, Ideal.mul_top, isAdic_pi_pow_eq]
             exact fun x hx ↦ funext fun i ↦ (isHausdorff_iff.mp (h i).toIsHausdorff) (x i)
               fun n ↦ by simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n i, ?_⟩
  simp only [isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, isAdic_pi_pow_eq]
  intro f hf
  choose L hL using fun i ↦ (isPrecomplete_iff.mp (h i).toIsPrecomplete) (fun n ↦ f n i) fun hmn ↦
    by simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hf hmn i
  exact ⟨L, fun n i ↦ by simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL i n⟩

private theorem exists_coeff_sub_mem_pow_succ_smul_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) {k : ℕ}
    (v : (Fin k → R) →ₗ[R] M ⧸ (I • (⊤ : Submodule R M))) (hv : Function.Surjective v)
    (e : Fin k → M)
    (he : ∀ j : Fin k,
      Submodule.Quotient.mk (p := I • (⊤ : Submodule R M)) (e j) = v (Pi.single j 1))
    (n : ℕ) {y : M} (hy : y ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ c : Fin k → R, (∀ j, c j ∈ I ^ n) ∧
      y - ∑ j : Fin k, c j • e j ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  classical
  refine Submodule.smul_induction_on hy (fun a ha z _ ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
  · obtain ⟨d, hd⟩ := hv ((I • (⊤ : Submodule R M)).mkQ z)
    have hd_sum : d = ∑ j : Fin k, d j • Pi.single j (1 : R) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hz_sub : z - ∑ j : Fin k, d j • e j ∈ I • (⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (I • (⊤ : Submodule R M)).mkQ (z - ∑ j : Fin k, d j • e j) = 0
      rw [map_sub, map_sum]
      simp_rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, he, ← map_smul, ← map_sum,
        ← hd_sum, ← Submodule.mkQ_apply, hd, sub_self]
    refine ⟨fun j ↦ a * d j, fun j ↦ (I ^ n).mul_mem_right (d j) ha, ?_⟩
    rw [show a • z - ∑ j : Fin k, (a * d j) • e j = a • (z - ∑ j : Fin k, d j • e j) by
      simp only [smul_sub, Finset.smul_sum, mul_smul], pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mem_smul ha hz_sub
  · rcases h₁ with ⟨c₁, hc₁, hy₁⟩; rcases h₂ with ⟨c₂, hc₂, hy₂⟩
    refine ⟨fun j ↦ c₁ j + c₂ j, fun j ↦ (I ^ n).add_mem (hc₁ j) (hc₂ j), ?_⟩
    rw [show (y₁ + y₂) - ∑ j : Fin k, (c₁ j + c₂ j) • e j =
        (y₁ - ∑ j : Fin k, c₁ j • e j) + (y₂ - ∑ j : Fin k, c₂ j • e j) by
      simp only [add_smul, Finset.sum_add_distrib]; abel]
    exact Submodule.add_mem _ hy₁ hy₂

private theorem module_finite_of_isPrecomplete {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [IsPrecomplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] : Module.Finite R M := by
  classical
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin' R (M ⧸ (I • (⊤ : Submodule R M)))
  choose e he using fun j : Fin k ↦
    Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) (v (Pi.single j 1))
  refine Module.Finite.of_surjective (Fintype.linearCombination R e) fun x ↦ ?_
  have step : ∀ n : ℕ, ∀ y ∈ I ^ n • (⊤ : Submodule R M),
      Σ' r : Fin k → R, (∀ j, r j ∈ I ^ n) ∧
        y - ∑ j : Fin k, r j • e j ∈ I ^ (n + 1) • (⊤ : Submodule R M) := fun n y hy ↦
    let hex := exists_coeff_sub_mem_pow_succ_smul_top I v hv e he n hy
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let state : (n : ℕ) → Σ' s : Fin k → R,
      x - ∑ j : Fin k, s j • e j ∈ I ^ n • (⊤ : Submodule R M) :=
    Nat.rec (motive := fun n ↦ Σ' s : Fin k → R,
        x - ∑ j : Fin k, s j • e j ∈ I ^ n • (⊤ : Submodule R M))
      ⟨0, by simp⟩ fun n ⟨s, hs⟩ ↦
      let st := step n (x - ∑ j : Fin k, s j • e j) hs
      ⟨fun j ↦ s j + st.1 j, by
        rw [show x - ∑ j : Fin k, (s j + st.1 j) • e j =
            (x - ∑ j : Fin k, s j • e j) - ∑ j : Fin k, st.1 j • e j by
          simp only [add_smul, Finset.sum_add_distrib]; abel]
        exact st.2.2⟩
  let s : ℕ → Fin k → R := fun n ↦ (state n).1
  have hcauchy : ∀ j : Fin k, AdicCompletion.IsAdicCauchy I R (fun n ↦ s n j) := fun j ↦ by
    rw [AdicCompletion.isAdicCauchy_iff]; intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      show s n j - s (n + 1) j = -(step n (x - ∑ i : Fin k, s n i • e i) (state n).2).1 j by
        simp [s, state]]
    exact (I ^ n).neg_mem ((step n (x - ∑ i : Fin k, s n i • e i) (state n).2).2.1 j)
  choose L hL using fun j : Fin k ↦ IsPrecomplete.prec inferInstance (hcauchy j)
  refine ⟨L, (sub_eq_zero.mp <|
    IsHausdorff.haus' (I := I) (x - ∑ j : Fin k, L j • e j) fun n ↦ ?_).symm⟩
  rw [SModEq.zero, show x - ∑ j : Fin k, L j • e j =
      (x - ∑ j : Fin k, s n j • e j) - ∑ j : Fin k, (L j - s n j) • e j by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel]
  refine Submodule.sub_mem _ (state n).2 (Submodule.sum_mem _ fun j _ ↦ ?_)
  have hsn : s n j - L j ∈ (I ^ n • ⊤ : Submodule R R) := SModEq.sub_mem.mp (hL j n)
  rw [smul_eq_mul, Ideal.mul_top] at hsn
  exact Submodule.smul_mem_smul (by simpa using (I ^ n).neg_mem hsn) Submodule.mem_top

private theorem adicCompletion_finite_of_fg {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) := by
  have : Module.Finite R (M ⧸ (I ^ 1 • (⊤ : Submodule R M))) :=
    Module.Finite.equiv (Submodule.quotEquivOfEq _ _ (by rw [pow_one])).symm
  have : Module.Finite R
      (AdicCompletion I M ⧸ (I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)))) :=
    Module.Finite.equiv (AdicCompletion.quotientPowSMulTopLinearEquiv hI M 1).symm
  let P := (I.map (algebraMap R (AdicCompletion I R))) •
    (⊤ : Submodule (AdicCompletion I R) (AdicCompletion I M))
  have hsub : P.restrictScalars R = I ^ 1 • (⊤ : Submodule R (AdicCompletion I M)) := by
    simpa only [pow_one] using AdicCompletion.restrictScalars_map_pow_smul_top I M 1
  have : Module.Finite R (AdicCompletion I M ⧸ P) := Module.Finite.of_surjective
    (Submodule.liftQ _ (P.mkQ.restrictScalars R) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← Submodule.restrictScalars_mem R, hsub]; exact hx)
    fun y ↦ let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y; ⟨Submodule.Quotient.mk x, hx⟩
  have : Module.Finite (AdicCompletion I R) (AdicCompletion I M ⧸ P) :=
    Module.Finite.of_restrictScalars_finite R (AdicCompletion I R) (AdicCompletion I M ⧸ P)
  have : IsAdicComplete I (AdicCompletion I R) := AdicCompletion.isAdicComplete hI
  have : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff I (AdicCompletion I R)).mpr inferInstance
  have : IsHausdorff (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I M) :=
    (IsHausdorff.map_algebraMap_iff (R := R) (S := AdicCompletion I R) (I := I)
      (M := AdicCompletion I M)).mpr inferInstance
  exact module_finite_of_isPrecomplete (I.map (algebraMap R (AdicCompletion I R)))
    (AdicCompletion I M)

/-- Finite generation of the special fiber `M ⧸ (I • ⊤)` over `R ⧸ I` is equivalent to its
finite generation over `R`. -/
theorem moduleFinite_quotient_iff_specialFiber {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    Module.Finite (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) ↔
      Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
  ⟨fun _ ↦ have : Module.Finite R (R ⧸ I) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
    Module.Finite.trans (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))),
   fun _ ↦ Module.Finite.of_restrictScalars_finite R (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))⟩

/-- **Special-fiber topological Nakayama lifting**: if `I` is a finitely generated ideal of `R`
and the special fiber `M ⧸ (I • ⊤)` is finitely generated over `R ⧸ I`, then the `I`-adic
completion `AdicCompletion I M` is finitely generated over `AdicCompletion I R`. -/
theorem completedModule_fg_of_specialFiber_fg {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) :=
  have : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
    (moduleFinite_quotient_iff_specialFiber I M).mp inferInstance
  adicCompletion_finite_of_fg hI M

/-- Noetherian specialization of `completedModule_fg_of_specialFiber_fg`. -/
theorem completedModule_fg_of_specialFiber_fg_noetherian {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) :=
  completedModule_fg_of_specialFiber_fg I.fg_of_isNoetherianRing M

/-- **Thickening topological Nakayama lifting**: finite generation of any `n`-th thickening
`M ⧸ (I ^ n • ⊤)` over `R ⧸ I ^ n` (for `n ≥ 1`) lifts to finite generation of
`AdicCompletion I M` over `AdicCompletion I R`. -/
theorem completedModule_fg_of_thickening_fg {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.FG) {n : ℕ} (hn : 1 ≤ n) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite (R ⧸ I ^ n) (M ⧸ (I ^ n • (⊤ : Submodule R M)))] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) := by
  have hle : I ^ n • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) :=
    Submodule.smul_mono_left (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hn))
  have : Module.Finite R (M ⧸ (I ^ n • (⊤ : Submodule R M))) :=
    (moduleFinite_quotient_iff_specialFiber (I ^ n) M).mp inferInstance
  have : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
    Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  exact adicCompletion_finite_of_fg hI M

/-- Over an adic ring `A` with ideal of definition `I`, an `I`-Hausdorff `A`-module `M` whose
special fiber `M ⧸ (I • ⊤)` is finitely generated over `A ⧸ I` is finitely generated over `A`. -/
theorem adicRing_module_fg_of_specialFiber_fg {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] {I : Ideal A} (hI : IsAdic I)
    (M : Type*) [AddCommGroup M] [Module A M] [IsHausdorff I M]
    [Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M)))] :
    Module.Finite A M := by
  have : IsAdicComplete I A := hI.isAdicComplete
  have : Module.Finite A (M ⧸ (I • (⊤ : Submodule A M))) :=
    (moduleFinite_quotient_iff_specialFiber I M).mp inferInstance
  exact module_finite_of_isPrecomplete I M

/-- Bidirectional special-fiber finiteness criterion over an adic ring `A` for `I`-Hausdorff
modules. -/
theorem adicRing_module_fg_iff_specialFiber_fg {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] {I : Ideal A} (hI : IsAdic I)
    (M : Type*) [AddCommGroup M] [Module A M] [IsHausdorff I M] :
    Module.Finite A M ↔ Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) :=
  ⟨fun _ ↦ (moduleFinite_quotient_iff_specialFiber I M).mpr
      (Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)),
   fun _ ↦ adicRing_module_fg_of_specialFiber_fg hI M⟩

/-- Bidirectional `n`-th thickening finiteness criterion (`n ≥ 1`) over an adic ring `A` for
`I`-Hausdorff modules. -/
theorem adicRing_module_fg_iff_thickening_fg {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] {I : Ideal A} (hI : IsAdic I)
    {n : ℕ} (hn : 1 ≤ n) (M : Type*) [AddCommGroup M] [Module A M] [IsHausdorff I M] :
    Module.Finite A M ↔ Module.Finite (A ⧸ I ^ n) (M ⧸ (I ^ n • (⊤ : Submodule A M))) := by
  refine ⟨fun _ ↦ (moduleFinite_quotient_iff_specialFiber (I ^ n) M).mpr
    (Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)), fun _ ↦ ?_⟩
  have hle : I ^ n • (⊤ : Submodule A M) ≤ I • (⊤ : Submodule A M) :=
    Submodule.smul_mono_left (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hn))
  have : Module.Finite A (M ⧸ (I ^ n • (⊤ : Submodule A M))) :=
    (moduleFinite_quotient_iff_specialFiber (I ^ n) M).mp inferInstance
  have : Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) :=
    (moduleFinite_quotient_iff_specialFiber I M).mpr
      (Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))
  exact adicRing_module_fg_of_specialFiber_fg hI M

/-- Finite-product special-fiber Nakayama lifting on `AdicCompletion (Ideal.pi I) M`. -/
theorem completedModule_fg_of_pi_specialFiber_fg {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] {I : ∀ i, Ideal (A i)} (hI : ∀ i, (I i).FG)
    (M : Type*) [AddCommGroup M] [Module (∀ i, A i) M]
    [Module.Finite ((∀ i, A i) ⧸ Ideal.pi I)
      (M ⧸ (Ideal.pi I • (⊤ : Submodule (∀ i, A i) M)))] :
    Module.Finite (AdicCompletion (Ideal.pi I) (∀ i, A i))
      (AdicCompletion (Ideal.pi I) M) :=
  completedModule_fg_of_specialFiber_fg (ideal_fg_pi_aux hI) M

/-- Finite-product bidirectional special-fiber finiteness criterion over a finite product of adic
rings `∀ i, A i` for `(Ideal.pi I)`-Hausdorff modules. -/
theorem adicRing_module_fg_iff_pi_specialFiber_fg {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    [∀ i, TauCeti.IsAdicRing (A i)] {I : ∀ i, Ideal (A i)} (hI : ∀ i, IsAdic (I i))
    (M : Type*) [AddCommGroup M] [Module (∀ i, A i) M] [IsHausdorff (Ideal.pi I) M] :
    Module.Finite (∀ i, A i) M ↔
      Module.Finite ((∀ i, A i) ⧸ Ideal.pi I)
        (M ⧸ (Ideal.pi I • (⊤ : Submodule (∀ i, A i) M))) := by
  let hAdicPi : TauCeti.IsAdicRing (∀ i, A i) :=
    ⟨Ideal.pi fun i ↦ TauCeti.IsAdicRing.ideal (A i),
      ideal_fg_pi_aux fun i ↦ (TauCeti.IsAdicRing.ideal_spec (A i)).1,
      isAdic_pi_of_forall fun i ↦ (TauCeti.IsAdicRing.ideal_spec (A i)).2.1,
      isAdicComplete_pi_aux fun i ↦ (TauCeti.IsAdicRing.ideal_spec (A i)).2.2⟩
  exact adicRing_module_fg_iff_specialFiber_fg (isAdic_pi_of_forall hI) M

end TopologicalNakayama

/-! ### Section 4: Torsion Zero-Locus and Closed Support Comparisons on `Spf.carrier` -/

section TorsionZeroLocus

private theorem annihilator_linearMap_eq_of_injective_applyₗ {R M E : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (hinj : Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)) :
    Module.annihilator R (M →ₗ[R] E) = Module.annihilator R M := by
  refine le_antisymm (fun r hr ↦ Module.mem_annihilator.mpr fun m ↦ hinj ?_)
    (fun r hr ↦ Module.mem_annihilator.mpr fun φ ↦ LinearMap.ext fun m ↦ by
      change (r • φ) m = 0
      rw [LinearMap.smul_apply, ← LinearMap.map_smul, Module.mem_annihilator.mp hr m, map_zero])
  rw [map_zero]; ext φ
  rw [LinearMap.applyₗ_apply_apply, LinearMap.zero_apply, map_smul, ← LinearMap.smul_apply,
    Module.mem_annihilator.mp hr φ, LinearMap.zero_apply]

private theorem annihilator_eq_of_linearEquiv {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.annihilator R M = Module.annihilator R N := by
  ext r; simp only [Module.mem_annihilator]
  exact ⟨fun h y ↦ by rw [← e.apply_symm_apply y, ← map_smul, h (e.symm y), map_zero],
    fun h x ↦ e.injective (by rw [map_smul, h (e x), map_zero])⟩

private theorem finite_linearMap_of_isArtinian_complete.{u, v, w} {A : Type u} {E : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [AddCommGroup E] [Module A E] [Small.{v} A]
    {ι : IsLocalRing.ResidueField A →ₗ[A] E} (hι : TauCeti.IsInjectiveEnvelope ι)
    (N : Type w) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    Module.Finite A (N →ₗ[A] E) := by
  let _ := TauCeti.AdicCompletion.torsionModule hι.mem_primaryComponent
  let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
  have := hι.moduleInjective
  obtain ⟨n, j, hj⟩ := TauCeti.exists_injective_pi_of_isArtinian (M := N) hι.injective
  have : Module.Finite Ahat (E →ₗ[A] E) := Module.Finite.equiv
    { toFun := fun a ↦ hι.adicCompletionEquivEnd a
      invFun := fun φ ↦ hι.adicCompletionEquivEnd.symm φ
      map_add' := map_add hι.adicCompletionEquivEnd
      map_smul' := fun a b ↦ LinearMap.ext fun x ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]
        rw [hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent (a * b) x,
          hι.adicCompletionEquivEnd_apply hι.mem_primaryComponent b x, mul_smul]
      left_inv := hι.adicCompletionEquivEnd.left_inv
      right_inv := hι.adicCompletionEquivEnd.right_inv : Ahat ≃ₗ[Ahat] (E →ₗ[A] E) }
  have : Module.Finite Ahat ((Fin n → E) →ₗ[A] E) := Module.Finite.of_surjective
    ({ toFun := fun ψ ↦ ∑ i : Fin n, (ψ i).comp (LinearMap.proj i)
       map_add' := fun _ _ ↦ by ext; simp [Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by ext; simp [Finset.smul_sum] } :
      (Fin n → (E →ₗ[A] E)) →ₗ[Ahat] ((Fin n → E) →ₗ[A] E)) fun φ ↦
    ⟨fun i ↦ φ.comp (LinearMap.single A (fun _ : Fin n ↦ E) i), LinearMap.ext fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.single_apply]
      conv_rhs => rw [← Finset.univ_sum_single v, map_sum]⟩
  have hFinHat : Module.Finite Ahat (N →ₗ[A] E) := Module.Finite.of_surjective (j.lcomp Ahat E)
    fun f ↦ Module.Injective.extension_property A E N (Fin n → E) j hj f
  have : RingHomSurjective (algebraMap A Ahat) :=
    ⟨(AdicCompletion.of_bijective (IsLocalRing.maximalIdeal A) A).surjective⟩
  exact (({ toFun := id, map_add' := fun _ _ ↦ rfl
            map_smul' := fun r f ↦ (algebraMap_smul Ahat r f).symm } :
      (N →ₗ[A] E) →ₛₗ[algebraMap A Ahat] (N →ₗ[A] E)).finite_iff_of_bijective
    Function.bijective_id).mpr hFinHat

private theorem zeroLocus_annihilator_torsionBySet_local {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (I : Ideal A) (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) =
      PrimeSpectrum.zeroLocus (I : Set A) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator A N : Set A) := by
  obtain ⟨E, _, _, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope A (IsLocalRing.ResidueField A)
  have : Module.Injective A E := hι.moduleInjective
  have : Module.Finite A (N →ₗ[A] E) := finite_linearMap_of_isArtinian_complete hι N
  have : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  have hTD_ann : Module.annihilator A (Submodule.torsionBySet A N I) =
      Module.annihilator A ((A ⧸ I) ⊗[A] (N →ₗ[A] E)) :=
    (annihilator_linearMap_eq_of_injective_applyₗ (M := Submodule.torsionBySet A N I)
      (TauCeti.injective_applyₗ_of_injective hι.injective)).symm.trans
      (annihilator_eq_of_linearEquiv
        ((Submodule.quotientSmulTopEquivTorsionBySetDual (M := N) (E := E)
          I.fg_of_isNoetherianRing).symm.trans
          (TensorProduct.quotTensorEquivQuotSMul (N →ₗ[A] E) I).symm))
  rw [hTD_ann, ← Module.support_eq_zeroLocus, Module.support_tensorProduct,
    Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker,
    Module.support_eq_zeroLocus,
    annihilator_linearMap_eq_of_injective_applyₗ
      (TauCeti.injective_applyₗ_of_injective hι.injective)]

private theorem zeroLocus_annihilator_torsionBySet_semilocal.{u, v} {R : Type u} [CommRing R]
    [IsNoetherianRing R] [Finite (MaximalSpectrum R)] [IsAdicComplete (Ring.jacobson R) R]
    (I : Ideal R) (N : Type v) [AddCommGroup N] [Module R N] [IsArtinian R N] :
    PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R) =
      PrimeSpectrum.zeroLocus (I : Set R) ∩
        PrimeSpectrum.zeroLocus (Module.annihilator R N : Set R) := by
  classical
  have : PaperLib.IsSemilocalRing R := PaperLib.CommRing.isSemilocalRing_of_finite_maximalSpectrum
  have := Fintype.ofFinite (MaximalSpectrum R)
  let S : MaximalSpectrum R → Type u := fun m ↦
    AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m.asIdeal))
      (Localization.AtPrime m.asIdeal)
  let e : R ≃ₐ[R] ∀ m : MaximalSpectrum R, S m :=
    (AlgEquiv.ofBijective (Algebra.ofId R (AdicCompletion (Ring.jacobson R) R))
      (AdicCompletion.of_bijective (Ring.jacobson R) R)).trans
      (AdicCompletion.semilocalJacobsonStalkAlgEquiv R)
  let lift : ∀ m, S m → R := fun m a ↦ e.symm (Pi.single m a)
  have hlift_mul : ∀ m (a b : S m), lift m (a * b) = lift m a * lift m b := fun m a b ↦ by
    rw [← map_mul]; refine congrArg e.symm (funext fun k ↦ ?_)
    by_cases hk : k = m <;> [subst hk; skip] <;> simp [*]
  have hlift_add : ∀ m (a b : S m), lift m (a + b) = lift m a + lift m b := fun m a b ↦ by
    simp only [lift, ← map_add, Pi.single_add]
  have hlift_alg : ∀ m (r : R), lift m (algebraMap R (S m) r) = r * lift m 1 := fun m r ↦ by
    apply e.injective; funext k
    by_cases hk : k = m
    · subst hk; simpa [lift] using (congrFun (e.commutes r) k).symm
    · simp [lift, Pi.single_eq_of_ne hk]
  have hlift_ne : ∀ {m k : MaximalSpectrum R}, k ≠ m → ∀ a : S m, lift m a * lift k 1 = 0 :=
    fun {m k} hkm a ↦ by
      apply e.injective; funext j
      by_cases hjm : j = m <;> [subst hjm; skip] <;>
        simp [lift, Pi.single_eq_of_ne, Ne.symm hkm, *]
  have hsum_idemp : ∑ m : MaximalSpectrum R, lift m 1 = 1 := by
    apply e.injective; funext k; simp [lift]
  ext p
  simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  obtain ⟨m, hm⟩ : ∃ m : MaximalSpectrum R, lift m 1 ∉ p.asIdeal := by
    by_contra! hall
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hsum_idemp ▸ Ideal.sum_mem _ fun m _ ↦ hall m))
  have hsurj : Function.Surjective (algebraMap R (S m)) := fun a ↦
    ⟨lift m a, by simpa [lift] using (congrFun (e.commutes (lift m a)) m).symm⟩
  have hker : RingHom.ker (algebraMap R (S m)) ≤ p.asIdeal := fun r hr ↦ by
    rw [RingHom.mem_ker] at hr
    have hru : r * lift m 1 = 0 := by rw [← hlift_alg, hr]; simp [lift]
    rw [show r = ∑ k : MaximalSpectrum R, r * lift k 1 by
      rw [← Finset.mul_sum, hsum_idemp, mul_one]]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k = m
    · subst hk; rw [hru]; exact p.asIdeal.zero_mem
    · exact p.asIdeal.mul_mem_left r ((p.isPrime.mem_or_mem
        ((hlift_ne (Ne.symm hk) 1).symm ▸ p.asIdeal.zero_mem)).resolve_right hm)
  let q₀ : Ideal (S m) := p.asIdeal.map (algebraMap R (S m))
  have hq₀_comap : q₀.comap (algebraMap R (S m)) = p.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  let q : PrimeSpectrum (S m) := ⟨q₀, Ideal.map_isPrime_of_surjective hsurj hker⟩
  let compSub : ∀ (M : Type v) [AddCommGroup M] [Module R M], Submodule R M := fun M _ _ ↦
    { carrier := {x | lift m 1 • x = x}, zero_mem' := smul_zero _
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [smul_add, hx, hy]
      smul_mem' := fun r x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [smul_comm, hx] }
  let compMod : ∀ (M : Type v) [AddCommGroup M] [Module R M], Module (S m) (compSub M) :=
    fun M _ _ ↦
      { smul := fun a x ↦ ⟨lift m a • x.1, by
          change lift m 1 • (lift m a • x.1) = _; rw [← mul_smul, ← hlift_mul, one_mul]⟩
        one_smul := fun x ↦ Subtype.ext x.2
        mul_smul := fun a b x ↦ Subtype.ext (by
          change lift m (a * b) • x.1 = lift m a • (lift m b • x.1); rw [hlift_mul, mul_smul])
        smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
        smul_add := fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
        add_smul := fun a b x ↦ Subtype.ext (by
          change lift m (a + b) • x.1 = lift m a • x.1 + lift m b • x.1; rw [hlift_add, add_smul])
        zero_smul := fun x ↦ Subtype.ext (by change lift m 0 • x.1 = 0; simp [lift]) }
  let compTower : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      let _ := compMod M; IsScalarTower R (S m) (compSub M) := fun M _ _ ↦
    { smul_assoc := fun r a x ↦ Subtype.ext (by
        change lift m (r • a) • x.1 = r • (lift m a • x.1)
        rw [Algebra.smul_def, hlift_mul, hlift_alg, mul_right_comm, mul_assoc, ← hlift_mul,
          mul_one, mul_smul]) }
  have hArtNm : let _ := compMod N; IsArtinian (S m) (compSub N) := by
    let _ := compMod N; let _ := compTower N
    exact (OrderEmbedding.ofMapLEIff (fun P : Submodule (S m) (compSub N) ↦ P.restrictScalars R)
      (fun _ _ ↦ Iff.rfl)).wellFoundedLT
  have hann_iff : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      Module.annihilator R M ≤ p.asIdeal ↔
        (let _ := compMod M; Module.annihilator (S m) (compSub M) ≤ q.asIdeal) := fun M _ _ ↦ by
    let _ := compMod M; let _ := compTower M
    refine ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
    · have hr_ann : lift m a ∈ Module.annihilator R M := Module.mem_annihilator.mpr fun x ↦ by
        rw [show x = ∑ k : MaximalSpectrum R, lift k 1 • x by rw [← Finset.sum_smul, hsum_idemp,
          one_smul], Finset.smul_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = m
        · subst hk
          exact congrArg Subtype.val (Module.mem_annihilator.mp ha
            ⟨lift k 1 • x, by change lift k 1 • _ = _; rw [← mul_smul, ← hlift_mul, one_mul]⟩)
        · rw [← mul_smul, hlift_ne hk a, zero_smul]
      rw [show a = algebraMap R (S m) (lift m a) by
        simpa [lift] using congrFun (e.commutes (lift m a)) m, ← Ideal.mem_comap, hq₀_comap]
      exact h hr_ann
    · rw [← hq₀_comap, Ideal.mem_comap]
      exact h (Module.mem_annihilator.mpr fun x ↦ by
        rw [algebraMap_smul]; exact Subtype.ext (Module.mem_annihilator.mp hr x.1))
  let _ := compMod N; let _ := compTower N
  let _ := compMod (Submodule.torsionBySet R N I); let _ := compTower (Submodule.torsionBySet R N I)
  let eT : compSub (Submodule.torsionBySet R N I) ≃ₗ[S m]
      Submodule.torsionBySet (S m) (compSub N) (I.map (algebraMap R (S m))) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, Subtype.ext_iff.mp x.2⟩,
        (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ by
          obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp ha
          change algebraMap R (S m) r • (⟨x.1.1, Subtype.ext_iff.mp x.2⟩ : compSub N) = 0
          rw [algebraMap_smul]
          exact Subtype.ext ((Submodule.mem_torsionBySet_iff (I : Set R) x.1.1).mp x.1.2 ⟨r, hr⟩)⟩
      invFun := fun y ↦ ⟨⟨y.1.1, (Submodule.mem_torsionBySet_iff (I : Set R) y.1.1).mpr
          fun ⟨r, hr⟩ ↦ by
            have hy : algebraMap R (S m) r • y.1 = 0 :=
              (Submodule.mem_torsionBySet_iff _ y.1).mp y.2 ⟨_, Ideal.mem_map_of_mem _ hr⟩
            rw [algebraMap_smul] at hy; exact congrArg Subtype.val hy⟩, Subtype.ext y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hloc := Set.ext_iff.mp
    (zeroLocus_annihilator_torsionBySet_local (I.map (algebraMap R (S m))) (compSub N)) q
  simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hloc
  rw [hann_iff (Submodule.torsionBySet R N I), hann_iff N]
  dsimp only
  rw [annihilator_eq_of_linearEquiv eT, hloc, Ideal.map_le_iff_le_comap, hq₀_comap]

/-- Over a complete Noetherian local ring `A` with ideal of definition `I`, the zero locus of the
annihilator of the `I`-torsion submodule `N[I]` of an Artinian module `N` equals the intersection
of `Spf.carrier A` with `V(ann_A(N))`. -/
theorem torsionZeroLocus_eq_spfCarrier_inter {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {I : Ideal A} (hI : IsAdic I) (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) =
      Spf.carrier A ∩ PrimeSpectrum.zeroLocus (Module.annihilator A N : Set A) := by
  rw [zeroLocus_annihilator_torsionBySet_local I N, Spf.carrier_eq_zeroLocus hI]

/-- **Torsion zero-locus closed support on `Spf.carrier`**: over a complete Noetherian local ring
`A` with ideal of definition `I`, for any Artinian `A`-module `N`, `V(ann_A(N[I]))` is contained in
`Spf.carrier A` and cuts out a closed subset of `Spf.carrier A`. -/
theorem torsionZeroLocus_spfClosedSubset {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {I : Ideal A} (hI : IsAdic I) (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) ⊆
        Spf.carrier A ∧
      IsClosed ((Subtype.val : Spf.carrier A → PrimeSpectrum A) ⁻¹'
        PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A)) := by
  refine ⟨torsionZeroLocus_eq_spfCarrier_inter hI N ▸ Set.inter_subset_left,
    (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val⟩

/-- Inside `Spf.carrier A`, the preimage of `V(ann_A(N[I]))` agrees with the preimage of
`V(ann_A(N))`. -/
theorem torsionZeroLocus_spfCarrier_preimage_eq {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {I : Ideal A} (hI : IsAdic I) (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    (Subtype.val : Spf.carrier A → PrimeSpectrum A) ⁻¹'
        PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) =
      (Subtype.val : Spf.carrier A → PrimeSpectrum A) ⁻¹'
        PrimeSpectrum.zeroLocus (Module.annihilator A N : Set A) := by
  ext p
  simp only [Set.mem_preimage, torsionZeroLocus_eq_spfCarrier_inter hI N, Set.mem_inter_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨p.2, h⟩⟩

/-- Under `Spf.homeomorphSpecQuotient hI`, the closed support of `N[I]` in `Spf.carrier A` maps
onto the zero locus `V(ann_A(N) · (A ⧸ I))` in `Spec (A ⧸ I)`. -/
theorem torsionZeroLocus_homeomorphSpecQuotient_image {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {I : Ideal A} (hI : IsAdic I)
    (N : Type*) [AddCommGroup N] [Module A N] [IsArtinian A N] :
    Spf.homeomorphSpecQuotient hI ''
        ((Subtype.val : Spf.carrier A → PrimeSpectrum A) ⁻¹'
          PrimeSpectrum.zeroLocus
            (Module.annihilator A (Submodule.torsionBySet A N I) : Set A)) =
      PrimeSpectrum.zeroLocus
        ((Module.annihilator A N).map (Ideal.Quotient.mk I) : Set (A ⧸ I)) := by
  rw [torsionZeroLocus_spfCarrier_preimage_eq hI N, Homeomorph.image_eq_preimage_symm]
  ext q
  simp only [Set.mem_preimage, Spf.coe_homeomorphSpecQuotient_symm_apply,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, PrimeSpectrum.comap_asIdeal,
    Ideal.map_le_iff_le_comap]

/-- Semilocal generalization of `torsionZeroLocus_eq_spfCarrier_inter`: over a Noetherian ring `R`
with finitely many maximal ideals that is Jacobson-adically complete, `V(ann_R(N[I]))` equals
`Spf.carrier R ∩ V(ann_R(N))`. -/
theorem torsionZeroLocus_eq_spfCarrier_inter_of_isSemilocalRing {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsNoetherianRing R] [Finite (MaximalSpectrum R)]
    [IsAdicComplete (Ring.jacobson R) R] {I : Ideal R} (hI : IsAdic I)
    (N : Type*) [AddCommGroup N] [Module R N] [IsArtinian R N] :
    PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R) =
      Spf.carrier R ∩ PrimeSpectrum.zeroLocus (Module.annihilator R N : Set R) := by
  rw [zeroLocus_annihilator_torsionBySet_semilocal I N, Spf.carrier_eq_zeroLocus hI]

/-- Semilocal generalization of `torsionZeroLocus_spfClosedSubset`. -/
theorem torsionZeroLocus_spfClosedSubset_of_isSemilocalRing {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsNoetherianRing R] [Finite (MaximalSpectrum R)]
    [IsAdicComplete (Ring.jacobson R) R] {I : Ideal R} (hI : IsAdic I)
    (N : Type*) [AddCommGroup N] [Module R N] [IsArtinian R N] :
    PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R) ⊆
        Spf.carrier R ∧
      IsClosed ((Subtype.val : Spf.carrier R → PrimeSpectrum R) ⁻¹'
        PrimeSpectrum.zeroLocus (Module.annihilator R (Submodule.torsionBySet R N I) : Set R)) :=
  ⟨torsionZeroLocus_eq_spfCarrier_inter_of_isSemilocalRing hI N ▸ Set.inter_subset_left,
    (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val⟩

/-- Antitonicity of torsion zero loci with respect to ideal inclusion: if `I ≤ J`, then
`V(ann_A(N[J])) ⊆ V(ann_A(N[I]))`. -/
theorem torsionZeroLocus_anti_ideal {A : Type*} [CommRing A] {I J : Ideal A} (hIJ : I ≤ J)
    (N : Type*) [AddCommGroup N] [Module A N] :
    PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N J) : Set A) ⊆
      PrimeSpectrum.zeroLocus (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) :=
  PrimeSpectrum.zeroLocus_anti_mono fun _ hr ↦ Module.mem_annihilator.mpr fun ⟨x, hx⟩ ↦ by
    have h0 := congrArg Subtype.val
      (Module.mem_annihilator.mp hr ⟨x, Submodule.torsionBySet_le_torsionBySet_of_subset hIJ hx⟩)
    exact Subtype.ext h0

end TorsionZeroLocus

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem powerSeries_rat_maximalIdeal_setup :
    Ideal.span {(PowerSeries.X : PowerSeries ℚ)} = IsLocalRing.maximalIdeal (PowerSeries ℚ) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) ∧
      ¬ @DiscreteTopology (PowerSeries ℚ)
        (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}).adicTopology := by
  have hCompQ : IsAdicComplete (IsLocalRing.maximalIdeal ℚ) ℚ := by
    rw [IsLocalRing.maximalIdeal_eq_bot, isAdicComplete_iff]
    refine ⟨isHausdorff_iff.mpr fun x hx ↦ by
        simpa [SModEq.zero, pow_one, smul_eq_mul, Ideal.mul_top] using hx 1,
      isPrecomplete_iff.mpr fun f hf ↦ ⟨f 1, fun n ↦ by
        cases n with
        | zero => simp [SModEq.sub_mem, Ideal.one_eq_top]
        | succ k =>
          have h1 : f 1 ≡ f (k + 1) [SMOD ((⊥ : Ideal ℚ) ^ 1 • ⊤ : Submodule ℚ ℚ)] :=
            hf (Nat.succ_le_succ (Nat.zero_le k))
          rw [SModEq.sub_mem, pow_one, smul_eq_mul, Ideal.mul_top, Ideal.mem_bot,
            sub_eq_zero] at h1
          exact h1 ▸ SModEq.rfl⟩⟩
  refine ⟨by rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
      IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, PowerSeries.ker_constantCoeff],
    PowerSeries.isAdicComplete_maximalIdeal, fun hdisc ↦ ?_⟩
  let _ : TopologicalSpace (PowerSeries ℚ) :=
    (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}).adicTopology
  obtain ⟨n, hn⟩ :=
    (IsAdic.isTopologicallyNilpotent_of_mem (I := Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) rfl
      (Ideal.mem_span_singleton_self _)).exists_pow_mem_of_mem_nhds
    ((isOpen_discrete ({0} : Set (PowerSeries ℚ))).mem_nhds rfl)
  have hcoeff : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ n) = 0 := by
    rw [Set.mem_singleton_iff.mp hn, map_zero]
  exact one_ne_zero (PowerSeries.coeff_X_pow_self (R := ℚ) n ▸ hcoeff)

/-- Concrete non-vacuity witness on the 2-factor product `Fin 2 → ℤ_[2]`: the coproduct
homeomorphism `spfCarrierPiCoproductHomeomorph` sends two summand points to distinct open
primes of `Fin 2 → ℤ_[2]`. -/
theorem witness_carrier_nakayama_pi_padicInt :
    ∃ (A : Fin 2 → Type) (_ : ∀ i, CommRing (A i)) (_ : ∀ i, TopologicalSpace (A i))
      (_ : ∀ i, IsTopologicalRing (A i)) (_ : ∀ i, TauCeti.IsAdicRing (A i))
      (p₀ : Spf.carrier (A 0)) (p₁ : Spf.carrier (A 1)),
      Nontrivial (A 0) ∧ Nontrivial (A 1) ∧
        ¬ DiscreteTopology (A 0) ∧ ¬ DiscreteTopology (A 1) ∧
        spfCarrierPiCoproductHomeomorph A ⟨0, p₀⟩ ≠
          spfCarrierPiCoproductHomeomorph A ⟨1, p₁⟩ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmax : IsAdic (IsLocalRing.maximalIdeal ℤ_[2]) := TauCeti.Huber.PadicInt.isAdic_maximalIdeal
  let hAdicZ2 : TauCeti.IsAdicRing ℤ_[2] := ⟨IsLocalRing.maximalIdeal ℤ_[2],
    by rw [PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _,
    hmax, inferInstance⟩
  have hNotDisc : ¬ DiscreteTopology ℤ_[2] := fun hdisc ↦ by
    obtain ⟨n, hn⟩ := (hmax.isTopologicallyNilpotent_of_mem (by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl :
          (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2])).exists_pow_mem_of_mem_nhds
      ((isOpen_discrete ({0} : Set ℤ_[2])).mem_nhds rfl)
    exact pow_ne_zero n (by norm_num : (2 : ℤ_[2]) ≠ 0) (Set.mem_singleton_iff.mp hn)
  rcases Spf.carrier_nonempty hmax with ⟨p, hp⟩
  refine ⟨fun _ ↦ ℤ_[2], fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ hAdicZ2, ⟨p, hp⟩, ⟨p, hp⟩, inferInstance, inferInstance, hNotDisc, hNotDisc,
    fun heq ↦ Fin.zero_ne_one (congrArg Sigma.fst
      ((spfCarrierPiCoproductHomeomorph (fun _ : Fin 2 ↦ ℤ_[2])).injective heq))⟩

/-- Concrete non-vacuity witness on `PowerSeries ℚ` with the `(X)`-adic topology exhibiting
`completedModule_fg_of_specialFiber_fg` and `adicRing_module_fg_iff_specialFiber_fg`. -/
theorem witness_carrier_nakayama_powerSeries_fg :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : TauCeti.IsAdicRing A) (I : Ideal A) (M : Type) (_ : AddCommGroup M) (_ : Module A M),
      Nontrivial A ∧ Nontrivial M ∧ ¬ DiscreteTopology A ∧ I.FG ∧ IsAdic I ∧
        IsHausdorff I M ∧ Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) ∧
        Module.Finite (AdicCompletion I A) (AdicCompletion I M) ∧ Module.Finite A M := by
  let A := PowerSeries ℚ
  let I : Ideal A := Ideal.span {(PowerSeries.X : A)}
  let tA : TopologicalSpace A := I.adicTopology
  have htop : @IsTopologicalRing A tA _ := (I.nonarchimedean).toIsTopologicalRing
  have hAdic : @IsAdic A _ tA I := rfl
  obtain ⟨hI_eq, hCompMax, hNotDisc⟩ := powerSeries_rat_maximalIdeal_setup
  have hComp : IsAdicComplete I A := by
    rw [show I = IsLocalRing.maximalIdeal A from hI_eq]; exact hCompMax
  have hFG : I.FG := Submodule.fg_span_singleton _
  have hAdicRing : @TauCeti.IsAdicRing A _ tA htop := ⟨I, hFG, hAdic, hComp⟩
  have hHaus : IsHausdorff I A := hComp.toIsHausdorff
  have hFinQuot : Module.Finite (A ⧸ I) (A ⧸ (I • (⊤ : Submodule A A))) :=
    (moduleFinite_quotient_iff_specialFiber I A).mpr
      (Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _))
  exact ⟨A, inferInstance, tA, htop, hAdicRing, I, A, inferInstance, inferInstance,
    inferInstance, inferInstance, hNotDisc, hFG, hAdic, hHaus, hFinQuot,
    completedModule_fg_of_specialFiber_fg hFG A,
    (@adicRing_module_fg_iff_specialFiber_fg A _ tA htop hAdicRing I hAdic A _ _ hHaus).mpr
      hFinQuot⟩

/-- Concrete non-vacuity witness on `PowerSeries ℚ` with Artinian module
`N = PowerSeries ℚ ⧸ (X)^2` exhibiting `torsionZeroLocus_spfClosedSubset` with nonempty closed
support in `Spf.carrier (PowerSeries ℚ)`. -/
theorem witness_carrier_nakayama_powerSeries_torsion :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsNoetherianRing A)
      (_ : IsLocalRing A) (_ : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
      (I : Ideal A) (_ : IsAdic I)
      (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : IsArtinian A N),
      Nontrivial A ∧ Nontrivial N ∧ ¬ DiscreteTopology A ∧
        (PrimeSpectrum.zeroLocus
          (Module.annihilator A (Submodule.torsionBySet A N I) : Set A)).Nonempty ∧
        PrimeSpectrum.zeroLocus
          (Module.annihilator A (Submodule.torsionBySet A N I) : Set A) ⊆ Spf.carrier A ∧
        IsClosed ((Subtype.val : Spf.carrier A → PrimeSpectrum A) ⁻¹'
          PrimeSpectrum.zeroLocus
            (Module.annihilator A (Submodule.torsionBySet A N I) : Set A)) := by
  let A := PowerSeries ℚ
  let I : Ideal A := Ideal.span {(PowerSeries.X : A)}
  let tA : TopologicalSpace A := I.adicTopology
  have hAdic : @IsAdic A _ tA I := rfl
  obtain ⟨hI_eq, hCompMax, hNotDisc⟩ := powerSeries_rat_maximalIdeal_setup
  let N := A ⧸ (I ^ 2)
  have hN_nontriv : Nontrivial N := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hI_eq ▸ Ideal.pow_le_self (by decide : 2 ≠ 0) (htop ▸ Submodule.mem_top)))
  have hN_finQ : Module.Finite ℚ N := by
    let v : Fin 2 → N := ![Ideal.Quotient.mk (I ^ 2) 1, Ideal.Quotient.mk (I ^ 2) PowerSeries.X]
    refine Module.Finite.of_surjective (Fintype.linearCombination ℚ v) fun y ↦ ?_
    rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
    refine ⟨![PowerSeries.coeff 0 f, PowerSeries.coeff 1 f], ?_⟩
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, v]
    have hsmul (q : ℚ) (g : A) :
        q • Ideal.Quotient.mk (I ^ 2) g = Ideal.Quotient.mk (I ^ 2) (PowerSeries.C q * g) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ A (A ⧸ I ^ 2),
        Ideal.Quotient.algebraMap_eq, ← map_mul]; rfl
    rw [hsmul, hsmul, ← map_add, Ideal.Quotient.eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2)
      (PowerSeries.C (PowerSeries.coeff 0 f) * 1 +
        PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X - f), ?_⟩
    ext k
    rcases lt_or_ge k 2 with hk | hk
    · rw [PowerSeries.coeff_X_pow_mul']
      interval_cases k <;> simp [A]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
  have hN_artA : IsArtinian A N := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ N)
  have hClosed := @torsionZeroLocus_spfClosedSubset A _ tA inferInstance inferInstance hCompMax
    I hAdic N _ _ hN_artA
  have hNonempty : (PrimeSpectrum.zeroLocus
      (Module.annihilator A (Submodule.torsionBySet A N I) : Set A)).Nonempty := by
    rw [@torsionZeroLocus_eq_spfCarrier_inter A _ tA inferInstance inferInstance hCompMax
      I hAdic N _ _ hN_artA]
    refine ⟨⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩,
      (@Spf.mem_carrier_iff_le A _ tA I hAdic _).mpr (le_of_eq hI_eq), fun r hr ↦ ?_⟩
    have h : r • Ideal.Quotient.mk (I ^ 2) 1 = 0 :=
      Module.mem_annihilator.mp hr (Ideal.Quotient.mk (I ^ 2) 1)
    have hr1 : Ideal.Quotient.mk (I ^ 2) r = 0 := by
      simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using h
    change r ∈ IsLocalRing.maximalIdeal A
    rw [← hI_eq]; exact Ideal.pow_le_self (by decide) (Ideal.Quotient.eq_zero_iff_mem.mp hr1)
  exact ⟨A, inferInstance, tA, inferInstance, inferInstance, hCompMax, I, hAdic,
    N, inferInstance, inferInstance, hN_artA, inferInstance, hN_nontriv, hNotDisc,
    hNonempty, hClosed.1, hClosed.2⟩
end NonVacuityWitnesses
end AlgebraicGeometry.SpfAdicNakayamaInterop
