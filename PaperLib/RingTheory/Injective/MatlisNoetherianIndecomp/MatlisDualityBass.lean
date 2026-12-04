module

public import PaperLib.RingTheory.Depth.Bass
public import PaperLib.RingTheory.MatlisDuality.InjectiveStructure
public import PaperLib.RingTheory.MatlisDuality.LatticeDuality
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.Algebra.Category.FGModuleCat.Basic

import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.MatlisDuality.TorsionCompletion
import PaperLib.RingTheory.MatlisDuality.Uniform
import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MatlisDuality.Artinian
import TauCeti.RingTheory.MatlisDuality.Basic
import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.RingTheory.MatlisDuality.Finite
import TauCeti.RingTheory.MatlisDuality.FiniteLength

/-!
# Bass--Papp Direct Sums, Matlis Indecomposable Injectives, Localization, and Bass Numbers

This module collects results on injective modules over Noetherian rings:
1. **Bass--Papp**: left Noetherianity iff direct sums (`⨁`, `Π₀`) preserve injectivity/Baer.
2. **Matlis Classification**: `IndecomposableInjectiveModule/Class`, `matlis_indecomposable_tfae`,
   unique associated prime, `PrimeSpectrum R ≃ IndecomposableInjectiveClass R`, decompositions.
3. **Localization & Endomorphisms**: bijective `s • ·` (`s ∉ p`), unique `R_p`-action, localized
   hull of `κ(p)`, and `AdicCompletion 𝔪_p R_p ≃ₐ Module.End R_p E` (plus local/complete cases).
4. **Matlis Anti-Equivalence & Bass Numbers**: `(FGModuleCat.{v} R)ᵒᵖ ≌ Artinian`, biduality,
   lattice anti-isomorphisms, and local Bass numbers.
5. **Examples**: `ℚ`, Prüfer `2`-group, `MvPolynomial ℕ ℚ`, and incomplete `ℤ_(2)`.
-/

public section

open scoped DirectSum

namespace RingTheory.DifferentSkolemMatlis

universe u v v' w

/-! ### Section 1: The Bass--Papp Theorem -/

section BassPapp

/-- **The Bass--Papp theorem (`List.TFAE`)**: for `R : Type u`, left Noetherianity is equivalent to
injectivity/Baer preservation under arbitrary and countable direct sums (`⨁` and `Π₀`). -/
theorem bassPapp_tfae (R : Type u) [Ring R] :
    List.TFAE
      [IsNoetherianRing R,
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
         (∀ i, Module.Injective R (E i)) → Module.Injective R (⨁ i, E i),
       ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
         (∀ n, Module.Injective R (E n)) → Module.Injective R (⨁ n, E n),
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
         (∀ i, Module.Injective R (E i)) → Module.Injective R (Π₀ i, E i),
       ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
         (∀ n, Module.Injective R (E n)) → Module.Injective R (Π₀ n, E n),
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
         (∀ i, Module.Baer R (E i)) → Module.Baer R (⨁ i, E i),
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
         (∀ i, Module.Baer R (E i)) → Module.Baer R (Π₀ i, E i)] := by
  have hT := Module.isNoetherianRing_tfae R
  have h13 := hT.out 1 3; have h41 := hT.out 4 1; have h21 := hT.out 2 1
  tfae_have 1 → 2 := fun h ι E _ _ hE ↦ by
    have : ∀ i, Module.Injective R (E i) := hE; exact h13.mp h ι E
  tfae_have 2 → 3 := fun h E _ _ hE ↦
    (Module.Baer.of_equiv (DirectSum.lequivCongrLeft R Equiv.ulift) (Module.Baer.of_injective
      (h (ULift.{u} ℕ) (fun k ↦ E k.down) fun k ↦ hE k.down))).injective
  tfae_have 3 → 1 := fun h ↦ h41.mp fun E inst1 inst2 hE ↦ @h E inst1 inst2 hE
  tfae_have 1 ↔ 4 := Ring.isNoetherianRing_iff_forall_dfinsupp_injective
  tfae_have 1 ↔ 5 := Ring.isNoetherianRing_iff_forall_nat_dfinsupp_injective
  tfae_have 1 ↔ 6 :=
    ⟨fun h ι E _ _ hE ↦ @Module.Baer.directSum R _ h _ _ _ _ hE, fun h ↦ h21.mp h⟩
  tfae_have 1 ↔ 7 := Ring.isNoetherianRing_iff_forall_dfinsupp_baer
  tfae_finish

/-- **Bass--Papp theorem (arbitrary direct sums of injectives)**. -/
theorem bassPapp_directSumInjective_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Injective R (E i)) → Module.Injective R (⨁ i, E i) :=
  (bassPapp_tfae R).out 1 2

/-- **Bass--Papp theorem (countable direct sums of injectives)**. -/
theorem bassPapp_countableDirectSum_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
        (∀ n, Module.Injective R (E n)) → Module.Injective R (⨁ n, E n) :=
  (bassPapp_tfae R).out 1 3

/-- **Bass--Papp theorem (`DFinsupp` direct sums)**. -/
theorem bassPapp_dfinsuppInjective_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Injective R (E i)) → Module.Injective R (Π₀ i, E i) :=
  (bassPapp_tfae R).out 1 4

/-- **Bass--Papp theorem (Baer's criterion)**. -/
theorem bassPapp_baerDirectSum_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Baer R (E i)) → Module.Baer R (⨁ i, E i) :=
  (bassPapp_tfae R).out 1 6

/-- Over a left Noetherian `v`-small ring `R`, any direct sum of injectives is injective. -/
theorem bassPapp_directSum_injective {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R]
    {ι : Type w} (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    [∀ i, Module.Injective R (E i)] : Module.Injective R (⨁ i, E i) :=
  Module.Injective.directSum E

/-- Over a left Noetherian ring `R`, any direct sum of Baer modules satisfies Baer's criterion. -/
theorem bassPapp_directSum_baer {R : Type u} [Ring R] [IsNoetherianRing R]
    {ι : Type w} {E : ι → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (hE : ∀ i, Module.Baer R (E i)) : Module.Baer R (⨁ i, E i) := Module.Baer.directSum hE

/-- `MvPolynomial ℕ ℚ` is not a Noetherian ring. -/
theorem bassPapp_not_isNoetherianRing_mvPolynomial_nat_rat :
    ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := Module.not_isNoetherianRing_mvPolynomial_nat_rat

/-- Over `MvPolynomial ℕ ℚ`, a countable direct sum of injectives can fail to be injective. -/
theorem bassPapp_exists_injective_not_injective_directSum_mvPolynomial :
    ∃ (E : ℕ → Type) (_ : ∀ n, AddCommGroup (E n))
      (_ : ∀ n, Module (MvPolynomial ℕ ℚ) (E n)),
      (∀ n, Module.Injective (MvPolynomial ℕ ℚ) (E n)) ∧
        ¬ Module.Injective (MvPolynomial ℕ ℚ) (⨁ n, E n) :=
  Module.exists_injective_not_injective_directSum_mvPolynomial

end BassPapp

/-! ### Section 2: Matlis Classification of Indecomposable Injectives -/

section MatlisClassification

/-- An indecomposable injective `R`-module in `Type u` over a commutative ring `R : Type u`. -/
structure IndecomposableInjectiveModule (R : Type u) [CommRing R] : Type (u + 1) where
  /-- The underlying carrier type of the module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [injective : Module.Injective R carrier]
  /-- Indecomposability of the injective `R`-module. -/
  indecomposable : TauCeti.IsIndecomposableModule R carrier

attribute [instance] IndecomposableInjectiveModule.addCommGroup
  IndecomposableInjectiveModule.module IndecomposableInjectiveModule.injective

namespace IndecomposableInjectiveModule

variable {R : Type u} [CommRing R]

/-- Package an injective envelope `f : (R ⧸ p) →ₗ[R] E` as `IndecomposableInjectiveModule R`. -/
@[expose] noncomputable def ofEnvelope {p : Ideal R} [p.IsPrime] {E : Type u} [AddCommGroup E]
    [Module R E] {f : (R ⧸ p) →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) :
    IndecomposableInjectiveModule R :=
  { carrier := E, injective := hf.moduleInjective
    indecomposable := hf.isIndecomposableModule_quotient_prime }

/-- The carrier of `IndecomposableInjectiveModule.ofEnvelope hf` is `E`. -/
@[simp] theorem ofEnvelope_carrier {p : Ideal R} [p.IsPrime] {E : Type u} [AddCommGroup E]
    [Module R E] {f : (R ⧸ p) →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) :
    (ofEnvelope hf).carrier = E := rfl

/-- Every `E : IndecomposableInjectiveModule R` is uniform. -/
theorem isUniform (E : IndecomposableInjectiveModule R) : Module.IsUniform R E.carrier :=
  Module.Injective.isUniform_of_isIndecomposableModule E.indecomposable

/-- The endomorphism ring of every `E : IndecomposableInjectiveModule R` is local. -/
theorem isLocalRing_end (E : IndecomposableInjectiveModule R) :
    IsLocalRing (Module.End R E.carrier) :=
  (Module.Injective.isIndecomposableModule_iff_isLocalRing_end).mp E.indecomposable

variable (R) in
/-- Isomorphism setoid on `IndecomposableInjectiveModule R`. -/
@[expose] def setoid : Setoid (IndecomposableInjectiveModule R) :=
  ⟨fun E₁ E₂ ↦ Nonempty (E₁.carrier ≃ₗ[R] E₂.carrier),
    ⟨fun E ↦ ⟨LinearEquiv.refl R E.carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨a⟩ ⟨b⟩ ↦ ⟨a.trans b⟩⟩⟩

instance instSetoid : Setoid (IndecomposableInjectiveModule R) := setoid R

/-- Equivalence under `setoid` iff `R`-linear equivalence of carriers. -/
@[simp] theorem equiv_iff (E₁ E₂ : IndecomposableInjectiveModule R) :
    E₁ ≈ E₂ ↔ Nonempty (E₁.carrier ≃ₗ[R] E₂.carrier) := Iff.rfl

end IndecomposableInjectiveModule

/-- Isomorphism classes of indecomposable injective `R`-modules in `Type u`. -/
abbrev IndecomposableInjectiveClass (R : Type u) [CommRing R] : Type (u + 1) :=
  Quotient (IndecomposableInjectiveModule.setoid R)

namespace IndecomposableInjectiveClass

variable {R : Type u} [CommRing R]

/-- Quotient constructor to `IndecomposableInjectiveClass R`. -/
@[expose] def mk (E : IndecomposableInjectiveModule R) : IndecomposableInjectiveClass R :=
  Quotient.mk (IndecomposableInjectiveModule.setoid R) E

/-- Equality in `IndecomposableInjectiveClass R` iff `R`-linear equivalence of carriers. -/
@[simp] theorem mk_eq_mk_iff {E₁ E₂ : IndecomposableInjectiveModule R} :
    mk E₁ = mk E₂ ↔ Nonempty (E₁.carrier ≃ₗ[R] E₂.carrier) :=
  Quotient.eq (r := IndecomposableInjectiveModule.setoid R)

/-- Surjectivity of `IndecomposableInjectiveClass.mk`. -/
theorem mk_surjective : Function.Surjective (mk (R := R)) := Quotient.mk_surjective

/-- Induction principle on `IndecomposableInjectiveClass R`. -/
theorem ind {motive : IndecomposableInjectiveClass R → Prop}
    (h : ∀ E : IndecomposableInjectiveModule R, motive (mk E))
    (c : IndecomposableInjectiveClass R) : motive c := Quotient.ind h c

end IndecomposableInjectiveClass

section ClassificationNoetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

variable (R) in
/-- **Matlis's classification of indecomposable injective modules (`List.TFAE`)**. -/
theorem matlis_indecomposable_tfae (E : Type v) [AddCommGroup E] [Module R E]
    [Module.Injective R E] :
    List.TFAE
      [TauCeti.IsIndecomposableModule R E, Module.IsUniform R E, IsLocalRing (Module.End R E),
       ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f] :=
  Module.Injective.indecomposable_tfae R E

/-- An injective module over a Noetherian ring is indecomposable iff it is a hull of `R ⧸ p`. -/
theorem matlis_isIndecomposableModule_iff_exists_isInjectiveEnvelope
    (E : Type v) [AddCommGroup E] [Module R E] [Module.Injective R E] :
    TauCeti.IsIndecomposableModule R E ↔
      ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] E, TauCeti.IsInjectiveEnvelope f :=
  Module.Injective.isIndecomposableModule_iff_exists_isInjectiveEnvelope

/-- The unique associated prime of an injective hull `E` of `R ⧸ p` over Noetherian `R` is `p`. -/
theorem matlis_associatedPrimes_indecomposable {p : Ideal R} [p.IsPrime]
    {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : associatedPrimes R E = {p} :=
  hf.associatedPrimes_quotient_prime

omit [IsNoetherianRing R] in
/-- Injective hulls `E` of `R ⧸ p` and `E'` of `R ⧸ q` are `R`-linearly equivalent iff `p = q`. -/
theorem matlis_indecomposable_iso_iff_prime_eq [Small.{v} R] [Small.{v'} R]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
    {E' : Type v'} [AddCommGroup E'] [Module R E'] {g : (R ⧸ q) →ₗ[R] E'}
    (hf : TauCeti.IsInjectiveEnvelope f) (hg : TauCeti.IsInjectiveEnvelope g) :
    Nonempty (E ≃ₗ[R] E') ↔ p = q := hf.nonempty_linearEquiv_quotient_prime_iff hg

/-- Every `IndecomposableInjectiveModule R` over Noetherian `R` has a unique associated prime. -/
theorem matlis_existsUnique_associatedPrime_of_indecomposable
    (E : IndecomposableInjectiveModule R) :
    ∃! p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R E.carrier := by
  obtain ⟨p, hp, f, hf⟩ :=
    (matlis_isIndecomposableModule_iff_exists_isInjectiveEnvelope E.carrier).mp E.indecomposable
  have hassoc := matlis_associatedPrimes_indecomposable hf
  exact ⟨⟨p, hp⟩, by dsimp only; rw [hassoc, Set.mem_singleton_iff],
    fun q hq ↦ PrimeSpectrum.ext (by dsimp only at hq; rwa [hassoc, Set.mem_singleton_iff] at hq)⟩

omit [IsNoetherianRing R] in
private noncomputable def matlisEnvelopeOfSpec (p : PrimeSpectrum R) :
    IndecomposableInjectiveModule R :=
  let h := TauCeti.exists_isInjectiveEnvelope R (R ⧸ p.asIdeal)
  let _ := h.choose_spec.choose; let _ := h.choose_spec.choose_spec.choose
  IndecomposableInjectiveModule.ofEnvelope h.choose_spec.choose_spec.choose_spec.choose_spec

private theorem matlisEnvelopeOfSpec_associatedPrimes (p : PrimeSpectrum R) :
    associatedPrimes R (matlisEnvelopeOfSpec (R := R) p).carrier = {p.asIdeal} :=
  let h := TauCeti.exists_isInjectiveEnvelope R (R ⧸ p.asIdeal)
  let _ := h.choose_spec.choose; let _ := h.choose_spec.choose_spec.choose
  matlis_associatedPrimes_indecomposable h.choose_spec.choose_spec.choose_spec.choose_spec

private noncomputable def matlisPrimeOfIndecomposable (E : IndecomposableInjectiveModule R) :
    PrimeSpectrum R := (matlis_existsUnique_associatedPrime_of_indecomposable E).choose

private theorem matlisPrimeOfIndecomposable_mem (E : IndecomposableInjectiveModule R) :
    (matlisPrimeOfIndecomposable E).asIdeal ∈ associatedPrimes R E.carrier :=
  (matlis_existsUnique_associatedPrime_of_indecomposable E).choose_spec.1

private theorem matlisPrimeOfIndecomposable_eq_of_equiv {E₁ E₂ : IndecomposableInjectiveModule R}
    (h : E₁ ≈ E₂) : matlisPrimeOfIndecomposable E₁ = matlisPrimeOfIndecomposable E₂ := by
  obtain ⟨e⟩ := h; have h1 := matlisPrimeOfIndecomposable_mem E₁
  rw [LinearEquiv.AssociatedPrimes.eq e] at h1
  exact (matlis_existsUnique_associatedPrime_of_indecomposable E₂).choose_spec.2 _ h1

omit [IsNoetherianRing R] in
private theorem nonempty_linearEquiv_matlisEnvelopeOfSpec {p : Ideal R} [p.IsPrime]
    {E : Type u} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    Nonempty ((matlisEnvelopeOfSpec (R := R) ⟨p, ‹_›⟩).carrier ≃ₗ[R] E) :=
  let h := TauCeti.exists_isInjectiveEnvelope R (R ⧸ p)
  let _ := h.choose_spec.choose; let _ := h.choose_spec.choose_spec.choose
  (matlis_indecomposable_iso_iff_prime_eq h.choose_spec.choose_spec.choose_spec.choose_spec hf).mpr
    rfl

variable (R) in
/-- **Matlis's bijection**: `p ∈ Spec(R) ↦ [E(R ⧸ p)]` gives `PrimeSpectrum R ≃`
`IndecomposableInjectiveClass R` over Noetherian `R`, inverted by associated prime. -/
noncomputable def matlisIndecomposableInjectiveEquivSpec :
    PrimeSpectrum R ≃ IndecomposableInjectiveClass R where
  toFun p := IndecomposableInjectiveClass.mk (matlisEnvelopeOfSpec p)
  invFun := Quotient.lift (matlisPrimeOfIndecomposable (R := R))
    fun _ _ h ↦ matlisPrimeOfIndecomposable_eq_of_equiv h
  left_inv p := by
    have hmem := matlisPrimeOfIndecomposable_mem (matlisEnvelopeOfSpec (R := R) p)
    rw [matlisEnvelopeOfSpec_associatedPrimes, Set.mem_singleton_iff] at hmem
    exact PrimeSpectrum.ext hmem
  right_inv c := by
    obtain ⟨E, rfl⟩ := IndecomposableInjectiveClass.mk_surjective c
    rw [IndecomposableInjectiveClass.mk_eq_mk_iff]
    obtain ⟨p, hp, f, hf⟩ :=
      (matlis_isIndecomposableModule_iff_exists_isInjectiveEnvelope E.carrier).mp E.indecomposable
    have hpeq : matlisPrimeOfIndecomposable E = ⟨p, hp⟩ :=
      ((matlis_existsUnique_associatedPrime_of_indecomposable E).choose_spec.2 ⟨p, hp⟩
        (by dsimp only; rw [matlis_associatedPrimes_indecomposable hf,
          Set.mem_singleton_iff])).symm
    change Nonempty ((matlisEnvelopeOfSpec (matlisPrimeOfIndecomposable E)).carrier ≃ₗ[R] E.carrier)
    rw [hpeq]; exact nonempty_linearEquiv_matlisEnvelopeOfSpec hf

/-- Explicit image of `p : PrimeSpectrum R` under `matlisIndecomposableInjectiveEquivSpec R`. -/
theorem matlis_indecomposableInjective_equiv_spec_apply (p : PrimeSpectrum R)
    {E : Type u} [AddCommGroup E] [Module R E] {f : (R ⧸ p.asIdeal) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    matlisIndecomposableInjectiveEquivSpec R p =
      IndecomposableInjectiveClass.mk (IndecomposableInjectiveModule.ofEnvelope hf) := by
  change IndecomposableInjectiveClass.mk (matlisEnvelopeOfSpec p) =
    IndecomposableInjectiveClass.mk (IndecomposableInjectiveModule.ofEnvelope hf)
  rw [IndecomposableInjectiveClass.mk_eq_mk_iff]; exact nonempty_linearEquiv_matlisEnvelopeOfSpec hf

/-- `matlisIndecomposableInjectiveEquivSpec R p = [E]` iff `E` is a hull of `R ⧸ p`. -/
theorem matlis_indecomposableInjective_equiv_spec_apply_iff (p : PrimeSpectrum R)
    (E : IndecomposableInjectiveModule R) :
    matlisIndecomposableInjectiveEquivSpec R p = IndecomposableInjectiveClass.mk E ↔
      ∃ f : (R ⧸ p.asIdeal) →ₗ[R] E.carrier, TauCeti.IsInjectiveEnvelope f := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨q, hq, f, hf⟩ :=
      (matlis_isIndecomposableModule_iff_exists_isInjectiveEnvelope E.carrier).mp E.indecomposable
    obtain rfl : p = ⟨q, hq⟩ := (matlisIndecomposableInjectiveEquivSpec R).injective <| h.trans <|
      Eq.symm <| by
        rw [matlis_indecomposableInjective_equiv_spec_apply ⟨q, hq⟩ hf,
          IndecomposableInjectiveClass.mk_eq_mk_iff]; exact ⟨LinearEquiv.refl R E.carrier⟩
    exact ⟨f, hf⟩
  · rw [matlis_indecomposableInjective_equiv_spec_apply p hf,
      IndecomposableInjectiveClass.mk_eq_mk_iff]; exact ⟨LinearEquiv.refl R E.carrier⟩

/-- The inverse of `matlisIndecomposableInjectiveEquivSpec R` sends `[E(R ⧸ p)]` to `p`. -/
@[simp] theorem matlis_indecomposableInjective_equiv_spec_symm_mk_ofEnvelope
    (p : PrimeSpectrum R) {E : Type u} [AddCommGroup E] [Module R E] {f : (R ⧸ p.asIdeal) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    (matlisIndecomposableInjectiveEquivSpec R).symm
        (IndecomposableInjectiveClass.mk (IndecomposableInjectiveModule.ofEnvelope hf)) = p := by
  rw [← matlis_indecomposableInjective_equiv_spec_apply p hf]
  exact (matlisIndecomposableInjectiveEquivSpec R).symm_apply_apply p

/-- Unique associated prime of `E` equals `(matlisIndecomposableInjectiveEquivSpec R).symm [E]`. -/
theorem matlis_indecomposableInjective_equiv_spec_symm_asIdeal_mem
    (E : IndecomposableInjectiveModule R) :
    ((matlisIndecomposableInjectiveEquivSpec R).symm
      (IndecomposableInjectiveClass.mk E)).asIdeal ∈ associatedPrimes R E.carrier :=
  matlisPrimeOfIndecomposable_mem E

/-- Characterization of `(matlisIndecomposableInjectiveEquivSpec R).symm [E]`. -/
theorem matlis_indecomposableInjective_equiv_spec_symm_apply_eq_iff
    (E : IndecomposableInjectiveModule R) (p : PrimeSpectrum R) :
    (matlisIndecomposableInjectiveEquivSpec R).symm (IndecomposableInjectiveClass.mk E) = p ↔
      p.asIdeal ∈ associatedPrimes R E.carrier :=
  ⟨fun h ↦ h ▸ matlis_indecomposableInjective_equiv_spec_symm_asIdeal_mem E,
    fun hp ↦ ((matlis_existsUnique_associatedPrime_of_indecomposable E).choose_spec.2 p hp).symm⟩

/-- `associatedPrimes R E.carrier` is the singleton of the associated prime of `E`. -/
theorem matlis_indecomposableInjective_equiv_spec_symm_associatedPrimes
    (E : IndecomposableInjectiveModule R) :
    associatedPrimes R E.carrier =
      {((matlisIndecomposableInjectiveEquivSpec R).symm
        (IndecomposableInjectiveClass.mk E)).asIdeal} := by
  obtain ⟨p, hp, f, hf⟩ :=
    (matlis_isIndecomposableModule_iff_exists_isInjectiveEnvelope E.carrier).mp E.indecomposable
  have hassoc := matlis_associatedPrimes_indecomposable hf
  rwa [show (matlisIndecomposableInjectiveEquivSpec R).symm (IndecomposableInjectiveClass.mk E) =
      ⟨p, hp⟩ by
    rw [matlis_indecomposableInjective_equiv_spec_symm_apply_eq_iff, hassoc, Set.mem_singleton_iff]]

/-- **Matlis's spectrum classification bijection**: `Spec(R) ≃ IndecomposableInjectiveClass R`
sending `p ↦ [E(R ⧸ p)]` with inverse sending `[E]` to its unique associated prime. -/
theorem matlis_indecomposableInjective_equiv_spec :
    ∃ e : PrimeSpectrum R ≃ IndecomposableInjectiveClass R,
      (∀ (p : PrimeSpectrum R) {E : Type u} [AddCommGroup E] [Module R E]
          {f : (R ⧸ p.asIdeal) →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f),
          e p = IndecomposableInjectiveClass.mk (IndecomposableInjectiveModule.ofEnvelope hf)) ∧
      (∀ E : IndecomposableInjectiveModule R,
          associatedPrimes R E.carrier = {(e.symm (IndecomposableInjectiveClass.mk E)).asIdeal}) :=
  ⟨matlisIndecomposableInjectiveEquivSpec R,
    fun p {_} _ _ {_} hf ↦ matlis_indecomposableInjective_equiv_spec_apply p hf,
    matlis_indecomposableInjective_equiv_spec_symm_associatedPrimes⟩

/-- **Matlis internal direct-sum decomposition** of injective modules over Noetherian `R`. -/
theorem matlis_injective_internal_decomp [Small.{v} R] (I : Type v) [AddCommGroup I] [Module R I]
    [Module.Injective R I] :
    ∃ S : Set (Submodule R I),
      DirectSum.IsInternal (Subtype.val : S → Submodule R I) ∧
        ∀ P : S, Module.Injective R P ∧ TauCeti.IsIndecomposableModule R P ∧
          ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] P, TauCeti.IsInjectiveEnvelope f :=
  Module.Injective.exists_isInternal_isIndecomposableModule

/-- **Matlis external direct-sum decomposition** of injective modules over Noetherian `R`. -/
theorem matlis_injective_directSum_decomp [Small.{v} R] (I : Type v) [AddCommGroup I] [Module R I]
    [Module.Injective R I] :
    ∃ S : Set (Submodule R I),
      (∀ P : S, Module.Injective R P ∧ TauCeti.IsIndecomposableModule R P ∧
        ∃ p : Ideal R, p.IsPrime ∧ ∃ f : (R ⧸ p) →ₗ[R] P, TauCeti.IsInjectiveEnvelope f) ∧
        Nonempty ((⨁ P : S, (P : Submodule R I)) ≃ₗ[R] I) :=
  Module.Injective.exists_directSum_linearEquiv

/-- **Matlis indexed-envelope decomposition** of injective modules over Noetherian `R`. -/
theorem matlis_injective_family_directSum_decomp [Small.{v} R]
    (I : Type v) [AddCommGroup I] [Module R I] [Module.Injective R I] :
    ∃ (ι : Type v) (p : ι → Ideal R) (_ : ∀ i, (p i).IsPrime) (E : ι → Type v)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i))
      (f : ∀ i, (R ⧸ p i) →ₗ[R] E i),
      (∀ i, TauCeti.IsInjectiveEnvelope (f i)) ∧ Nonempty ((⨁ i, E i) ≃ₗ[R] I) :=
  Module.Injective.exists_family_isInjectiveEnvelope_directSum_linearEquiv

end ClassificationNoetherian

end MatlisClassification

/-! ### Section 3: Localization at `p` and Endomorphism Ring `End_{R_p}(E(R/p)) ≅ R̂_p` -/

section LocalizationEndomorphism

section PrimeEnvelopeLocalization

variable {R : Type u} [CommRing R] {p : Ideal R} [hp : p.IsPrime]
  {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}

/-- Multiplication by any `s ∉ p` is bijective on an injective hull `E` of `R ⧸ p`. -/
theorem matlis_smul_bijective_of_notMem_prime (hf : TauCeti.IsInjectiveEnvelope f)
    {s : R} (hs : s ∉ p) : Function.Bijective (fun x : E ↦ s • x) :=
  hf.bijective_toLinearMap_smul_of_notMem hs

/-- Multiplication by `s : R` on `E(R ⧸ p)` is bijective iff `s ∉ p`. -/
theorem matlis_smul_bijective_iff_notMem_prime (hf : TauCeti.IsInjectiveEnvelope f) (s : R) :
    Function.Bijective (fun x : E ↦ s • x) ↔ s ∉ p := hf.bijective_toLinearMap_smul_iff s

/-- The identity map on `E(R ⧸ p)` is a localization map at `p.primeCompl`. -/
theorem matlis_isLocalizedModule_id_atPrime (hf : TauCeti.IsInjectiveEnvelope f) :
    IsLocalizedModule p.primeCompl (LinearMap.id : E →ₗ[R] E) :=
  TauCeti.isLocalizedModule_id_of_bijective_smul fun _ hs ↦
    matlis_smul_bijective_of_notMem_prime hf hs

/-- Canonical `Localization.AtPrime p`-module structure on `E(R ⧸ p)`. -/
@[instance_reducible]
noncomputable def matlisLocalizedModule (hf : TauCeti.IsInjectiveEnvelope f) :
    Module (Localization.AtPrime p) E :=
  let _ := matlis_isLocalizedModule_id_atPrime hf
  IsLocalizedModule.module p.primeCompl (LinearMap.id : E →ₗ[R] E)

/-- Compatibility `IsScalarTower R (Localization.AtPrime p) E` for `matlisLocalizedModule hf`. -/
theorem matlis_localizedModule_isScalarTower (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    IsScalarTower R (Localization.AtPrime p) E :=
  let _ := matlis_isLocalizedModule_id_atPrime hf
  IsLocalizedModule.isScalarTower_module p.primeCompl (LinearMap.id : E →ₗ[R] E)

/-- Under `matlisLocalizedModule hf`, `algebraMap R (Localization.AtPrime p) r` acts as `r`. -/
theorem matlis_localizedModule_algebraMap_smul (hf : TauCeti.IsInjectiveEnvelope f)
    (r : R) (x : E) :
    let _ := matlisLocalizedModule hf
    algebraMap R (Localization.AtPrime p) r • x = r • x :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  algebraMap_smul (Localization.AtPrime p) r x

private theorem matlis_smul_mk'_of_isScalarTower [Module (Localization.AtPrime p) E]
    [IsScalarTower R (Localization.AtPrime p) E] (r : R) (s : p.primeCompl) (x : E) :
    (s : R) • (IsLocalization.mk' (Localization.AtPrime p) r s • x) = r • x := by
  rw [← algebraMap_smul (Localization.AtPrime p) (s : R), smul_smul, IsLocalization.mk'_spec',
    algebraMap_smul]

/-- Under `matlisLocalizedModule hf`, `(s : R) • (mk' r s • x) = r • x`. -/
theorem matlis_localizedModule_smul_mk' (hf : TauCeti.IsInjectiveEnvelope f)
    (r : R) (s : p.primeCompl) (x : E) :
    let _ := matlisLocalizedModule hf
    (s : R) • (IsLocalization.mk' (Localization.AtPrime p) r s • x) = r • x :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  matlis_smul_mk'_of_isScalarTower r s x

/-- **Uniqueness of the `Localization.AtPrime p`-action on `E(R ⧸ p)`**. -/
theorem matlis_localizedModule_unique (hf : TauCeti.IsInjectiveEnvelope f)
    (M₁ M₂ : Module (Localization.AtPrime p) E)
    (h₁ : @IsScalarTower R (Localization.AtPrime p) E _ M₁.toSMul _)
    (h₂ : @IsScalarTower R (Localization.AtPrime p) E _ M₂.toSMul _) : M₁ = M₂ := by
  refine Module.ext' M₁ M₂ fun a x ↦ ?_
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl a
  exact (matlis_smul_bijective_of_notMem_prime hf s.2).1
    ((let _ := M₁; have := h₁; matlis_smul_mk'_of_isScalarTower r s x).trans
      (let _ := M₂; have := h₂; matlis_smul_mk'_of_isScalarTower r s x).symm)

/-- Injectivity descends to `R_p` when an injective `R`-module has a compatible `R_p`-action. -/
theorem matlis_injective_of_isScalarTower_atPrime [Module (Localization.AtPrime p) E]
    [IsScalarTower R (Localization.AtPrime p) E] [inj : Module.Injective R E] :
    Module.Injective (Localization.AtPrime p) E := ⟨fun X Y _ _ _ _ g hg φ ↦ by
  let _ := Module.compHom X (algebraMap R (Localization.AtPrime p))
  have : IsScalarTower R (Localization.AtPrime p) X := .of_algebraMap_smul fun _ _ ↦ rfl
  let _ := Module.compHom Y (algebraMap R (Localization.AtPrime p))
  have : IsScalarTower R (Localization.AtPrime p) Y := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨ψ, hψ⟩ := inj.out (g.restrictScalars R) hg (φ.restrictScalars R)
  exact ⟨ψ.extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p), hψ⟩⟩

/-- Any injective envelope `E` of `R ⧸ p` is injective over `Localization.AtPrime p`. -/
theorem matlis_injective_localizedModule (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    Module.Injective (Localization.AtPrime p) E :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  have := hf.moduleInjective; matlis_injective_of_isScalarTower_atPrime

variable (R p) in
private noncomputable def matlisQuotientToResidueField :
    (R ⧸ p) →ₗ[R] Ideal.ResidueField p :=
  (IsScalarTower.toAlgHom R (R ⧸ p) (Ideal.ResidueField p)).toLinearMap

variable (R p) in
private theorem matlis_isLocalizedModule_quotientToResidueField :
    IsLocalizedModule p.primeCompl (matlisQuotientToResidueField R p) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hne := (Ideal.algebraMap_residueField_eq_zero (I := p)).not.mpr s.2
    exact ⟨fun _ _ hxy ↦ mul_left_cancel₀ hne (by simpa [Algebra.smul_def] using hxy),
      fun y ↦ ⟨(algebraMap R _ (s : R))⁻¹ * y, by
        rw [Module.algebraMap_end_apply, Algebra.smul_def, mul_inv_cancel_left₀ hne]⟩⟩
  surj y := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ p)) y
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective b.1
    refine ⟨⟨a, ⟨s, fun hsp ↦ mem_nonZeroDivisors_iff_ne_zero.mp b.2
      (hs ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hsp)⟩⟩, ?_⟩
    change (s : R) • y = algebraMap (R ⧸ p) (Ideal.ResidueField p) a
    rw [Algebra.smul_def, mul_comm, show algebraMap R (Ideal.ResidueField p) s =
      algebraMap (R ⧸ p) (Ideal.ResidueField p) b.1 from by
        rw [IsScalarTower.algebraMap_apply R (R ⧸ p) (Ideal.ResidueField p),
          Ideal.Quotient.algebraMap_eq, hs], hab]
  exists_of_eq h := ⟨1, by rw [Ideal.injective_algebraMap_quotient_residueField p h]⟩

/-- Canonical `Localization.AtPrime p`-linear map `κ(p) →ₗ E` extending `f : (R ⧸ p) →ₗ[R] E`. -/
noncomputable def matlisResidueFieldEnvelopeMap (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    IsLocalRing.ResidueField (Localization.AtPrime p) →ₗ[Localization.AtPrime p] E :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  have := matlis_isLocalizedModule_quotientToResidueField R p
  (IsLocalizedModule.lift p.primeCompl (matlisQuotientToResidueField R p) f fun s ↦ by
    rw [Module.End.isUnit_iff]
    exact (show (⇑(algebraMap R (Module.End R E) (s : R))) =
      fun x : E ↦ (s : R) • x from funext fun _ ↦ rfl) ▸
      matlis_smul_bijective_of_notMem_prime hf s.2).extendScalarsOfIsLocalization
    p.primeCompl (Localization.AtPrime p)

/-- On `R ⧸ p`, `matlisResidueFieldEnvelopeMap` agrees with `f`. -/
@[simp] theorem matlis_residueFieldEnvelopeMap_algebraMap (hf : TauCeti.IsInjectiveEnvelope f)
    (x : R ⧸ p) :
    matlisResidueFieldEnvelopeMap hf (algebraMap (R ⧸ p) (Ideal.ResidueField p) x) = f x := by
  dsimp only [matlisResidueFieldEnvelopeMap]
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  have := matlis_isLocalizedModule_quotientToResidueField R p
  rw [LinearMap.extendScalarsOfIsLocalization_apply']
  exact IsLocalizedModule.lift_apply p.primeCompl (matlisQuotientToResidueField R p) f _ x

/-- **Localized hull**: `E` over `R_p` is a hull of `κ(p)` via `matlisResidueFieldEnvelopeMap`. -/
theorem matlis_isInjectiveEnvelope_residueFieldEnvelopeMap
    (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    TauCeti.IsInjectiveEnvelope (matlisResidueFieldEnvelopeMap hf) := by
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  have := matlis_isLocalizedModule_quotientToResidueField R p
  refine { moduleInjective := matlis_injective_localizedModule hf, injective := ?_,
           isEssential_range := ?_ }
  · refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    obtain ⟨⟨a, s⟩, hsurj⟩ :=
      IsLocalizedModule.surj p.primeCompl (matlisQuotientToResidueField R p) y
    dsimp only at hsurj; rw [Submonoid.smul_def] at hsurj
    have hfa : f a = 0 := by
      have hs0 : (s : R) • matlisResidueFieldEnvelopeMap hf y = 0 := by rw [hy, smul_zero]
      rw [← algebraMap_smul (Localization.AtPrime p), ← map_smul, algebraMap_smul, hsurj] at hs0
      change matlisResidueFieldEnvelopeMap hf (algebraMap _ _ a) = 0 at hs0
      rwa [matlis_residueFieldEnvelopeMap_algebraMap] at hs0
    have ha0 : a = 0 := hf.injective (hfa.trans f.map_zero.symm)
    have hsy : (s : R) • y = 0 := by simpa only [ha0, map_zero] using hsurj
    exact (mul_eq_zero.mp (by simpa only [Algebra.smul_def] using hsy)).resolve_left
      ((Ideal.algebraMap_residueField_eq_zero (I := p)).not.mpr s.2)
  · rw [TauCeti.isEssential_iff_forall_exists_smul]; intro x hx0
    obtain ⟨r, ⟨a, ha⟩, hrx0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range x hx0
    have hr := matlis_localizedModule_algebraMap_smul hf r x
    exact ⟨algebraMap R _ r, ⟨algebraMap (R ⧸ p) _ a, by
      rw [matlis_residueFieldEnvelopeMap_algebraMap, ha, hr]⟩, by rwa [hr]⟩

/-- Restriction of scalars identifies `Module.End R E ≃+* Module.End (Localization.AtPrime p) E`. -/
noncomputable def matlisEndRingEquivAtPrime (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    Module.End R E ≃+* Module.End (Localization.AtPrime p) E :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  { toFun := LinearMap.extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p)
    invFun := LinearMap.restrictScalars R, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- `matlisEndRingEquivAtPrime hf` applied to `φ` agrees pointwise with `φ`. -/
@[simp] theorem matlis_endRingEquivAtPrime_apply (hf : TauCeti.IsInjectiveEnvelope f)
    (φ : Module.End R E) (x : E) : matlisEndRingEquivAtPrime hf φ x = φ x := by
  dsimp only [matlisEndRingEquivAtPrime]
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  exact LinearMap.extendScalarsOfIsLocalization_apply' p.primeCompl (Localization.AtPrime p) φ x

/-- `(matlisEndRingEquivAtPrime hf).symm` applied to `φ` agrees pointwise with `φ`. -/
@[simp] theorem matlis_endRingEquivAtPrime_symm_apply (hf : TauCeti.IsInjectiveEnvelope f)
    (φ : let _ := matlisLocalizedModule hf; Module.End (Localization.AtPrime p) E) (x : E) :
    (matlisEndRingEquivAtPrime hf).symm φ x = φ x := by dsimp only [matlisEndRingEquivAtPrime]; rfl

/-- `R`-algebra isomorphism `Module.End R E ≃ₐ[R] Module.End (Localization.AtPrime p) E`. -/
noncomputable def matlisEndAlgEquivAtPrime (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf; have _ := matlis_localizedModule_isScalarTower hf
    Module.End R E ≃ₐ[R] Module.End (Localization.AtPrime p) E :=
  let _ := matlisLocalizedModule hf; have := matlis_localizedModule_isScalarTower hf
  AlgEquiv.ofRingEquiv (f := matlisEndRingEquivAtPrime hf) fun r ↦ by
    ext x; simp only [matlis_endRingEquivAtPrime_apply, Module.algebraMap_end_apply]

/-- `matlisEndAlgEquivAtPrime hf` applied to `φ` agrees pointwise with `φ`. -/
@[simp] theorem matlis_endAlgEquivAtPrime_apply (hf : TauCeti.IsInjectiveEnvelope f)
    (φ : Module.End R E) (x : E) :
    let _ := matlisLocalizedModule hf; have _ := matlis_localizedModule_isScalarTower hf
    matlisEndAlgEquivAtPrime hf φ x = φ x := matlis_endRingEquivAtPrime_apply hf φ x

/-- `(matlisEndAlgEquivAtPrime hf).symm` applied to `φ` agrees pointwise with `φ`. -/
@[simp] theorem matlis_endAlgEquivAtPrime_symm_apply (hf : TauCeti.IsInjectiveEnvelope f)
    (φ : let _ := matlisLocalizedModule hf; Module.End (Localization.AtPrime p) E) (x : E) :
    let _ := matlisLocalizedModule hf; have _ := matlis_localizedModule_isScalarTower hf
    (matlisEndAlgEquivAtPrime hf).symm φ x = φ x := by
  dsimp only [matlisEndAlgEquivAtPrime, matlisEndRingEquivAtPrime]; rfl

private theorem matlis_small_localizationAtPrime [Small.{v} R] :
    Small.{v} (Localization.AtPrime p) :=
  small_of_surjective (α := R × p.primeCompl)
    (f := fun q ↦ IsLocalization.mk' (Localization.AtPrime p) q.1 q.2) fun z ↦
      let ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq p.primeCompl z; ⟨⟨r, s⟩, hrs⟩

/-- **Endomorphism ring of `E(R ⧸ p)` is `R̂_p`**: `AdicCompletion 𝔪_p R_p ≃ₐ Module.End R_p E`. -/
noncomputable def matlisAdicCompletionAlgEquivEndAtPrime [IsNoetherianRing R] [Small.{v} R]
    (hf : TauCeti.IsInjectiveEnvelope f) :
    let _ := matlisLocalizedModule hf
    AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)
      ≃ₐ[Localization.AtPrime p] Module.End (Localization.AtPrime p) E :=
  let _ := matlisLocalizedModule hf; have := matlis_small_localizationAtPrime (R := R) (p := p)
  have := IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  (matlis_isInjectiveEnvelope_residueFieldEnvelopeMap hf).adicCompletionEquivEnd

/-- `matlisAdicCompletionAlgEquivEndAtPrime hf` maps `AdicCompletion.of _ _ a` to `a • ·`. -/
@[simp] theorem matlis_adicCompletionAlgEquivEndAtPrime_of [IsNoetherianRing R] [Small.{v} R]
    (hf : TauCeti.IsInjectiveEnvelope f) (a : Localization.AtPrime p) (x : E) :
    let _ := matlisLocalizedModule hf
    matlisAdicCompletionAlgEquivEndAtPrime hf
        (AdicCompletion.of (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p) a) x = a • x :=
  let _ := matlisLocalizedModule hf; have := matlis_small_localizationAtPrime (R := R) (p := p)
  have := IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  (matlis_isInjectiveEnvelope_residueFieldEnvelopeMap hf).adicCompletionEquivEnd_of a x

/-- `matlisAdicCompletionAlgEquivEndAtPrime hf` maps `algebraMap _ _ a` to `a • ·`. -/
theorem matlis_adicCompletionAlgEquivEndAtPrime_algebraMap [IsNoetherianRing R] [Small.{v} R]
    (hf : TauCeti.IsInjectiveEnvelope f) (a : Localization.AtPrime p) (x : E) :
    let _ := matlisLocalizedModule hf
    matlisAdicCompletionAlgEquivEndAtPrime hf (algebraMap (Localization.AtPrime p)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p)) a) x = a • x := by
  let _ := matlisLocalizedModule hf; have := matlis_small_localizationAtPrime (R := R) (p := p)
  have := IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  rw [AlgEquiv.commutes, Module.algebraMap_end_apply]

/-- Ring equivalence `AdicCompletion (maximalIdeal R_p) R_p ≃+* Module.End R E`. -/
noncomputable def matlisAdicCompletionRingEquivEnd [IsNoetherianRing R] [Small.{v} R]
    (hf : TauCeti.IsInjectiveEnvelope f) :
    AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)
      ≃+* Module.End R E :=
  let _ := matlisLocalizedModule hf
  (matlisAdicCompletionAlgEquivEndAtPrime hf).toRingEquiv.trans (matlisEndRingEquivAtPrime hf).symm

/-- `matlisAdicCompletionRingEquivEnd hf` maps `AdicCompletion.of _ _ a` to `a • ·`. -/
@[simp] theorem matlis_adicCompletionRingEquivEnd_of [IsNoetherianRing R] [Small.{v} R]
    (hf : TauCeti.IsInjectiveEnvelope f) (a : Localization.AtPrime p) (x : E) :
    let _ := matlisLocalizedModule hf
    matlisAdicCompletionRingEquivEnd hf
        (AdicCompletion.of (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p) a) x = a • x :=
  matlis_adicCompletionAlgEquivEndAtPrime_of hf a x

end PrimeEnvelopeLocalization

section LocalEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : IsLocalRing.ResidueField R →ₗ[R] E}

/-- Over a Noetherian local ring `(R, 𝔪)`, `AdicCompletion (maximalIdeal R) R ≃ₐ Module.End R E`. -/
noncomputable def matlisAdicCompletionAlgEquivEndLocal (hι : TauCeti.IsInjectiveEnvelope ι) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[R] Module.End R E := hι.adicCompletionEquivEnd

/-- `matlisAdicCompletionAlgEquivEndLocal hι` sends `AdicCompletion.of 𝔪 R r` to `r • ·`. -/
@[simp] theorem matlis_adicCompletionAlgEquivEndLocal_of (hι : TauCeti.IsInjectiveEnvelope ι)
    (r : R) (x : E) :
    matlisAdicCompletionAlgEquivEndLocal hι
        (AdicCompletion.of (IsLocalRing.maximalIdeal R) R r) x = r • x :=
  hι.adicCompletionEquivEnd_of r x

/-- `matlisAdicCompletionAlgEquivEndLocal hι` sends `algebraMap R _ r` to `r • ·`. -/
theorem matlis_adicCompletionAlgEquivEndLocal_algebraMap (hι : TauCeti.IsInjectiveEnvelope ι)
    (r : R) (x : E) :
    matlisAdicCompletionAlgEquivEndLocal hι
        (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r) x = r • x := by
  rw [AlgEquiv.commutes, Module.algebraMap_end_apply]

/-- Over a complete Noetherian local ring `(R, 𝔪)`, `R ≃ₐ[R] Module.End R E` via scalar action. -/
noncomputable def matlisCompleteAlgEquivEndLocal [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hι : TauCeti.IsInjectiveEnvelope ι) : R ≃ₐ[R] Module.End R E :=
  AlgEquiv.ofBijective (Algebra.lsmul R R E) <| by
    have := hι.moduleInjective
    refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_,
      fun f ↦ let ⟨r, hr⟩ := hι.exists_eq_smul_id f; ⟨r, hr.symm⟩⟩
    have hmem : r ∈ (Submodule.torsionBySet R E (⊥ : Ideal R)).annihilator :=
      Submodule.mem_annihilator.mpr fun x _ ↦ LinearMap.congr_fun hr x
    rwa [TauCeti.annihilator_torsionBySet_of_injective hι.injective (⊥ : Ideal R),
      Submodule.mem_bot] at hmem

/-- Applying `matlisCompleteAlgEquivEndLocal hι r` to `x : E` evaluates `r • x`. -/
@[simp] theorem matlis_completeAlgEquivEnd_local_apply_apply
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hι : TauCeti.IsInjectiveEnvelope ι) (r : R) (x : E) :
    matlisCompleteAlgEquivEndLocal hι r x = r • x := by
  dsimp only [matlisCompleteAlgEquivEndLocal]; rfl

/-- Inverse scalar-action characterization of `matlisCompleteAlgEquivEndLocal`. -/
@[simp] theorem matlis_completeAlgEquivEnd_local_symm_smul
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hι : TauCeti.IsInjectiveEnvelope ι) (φ : Module.End R E) (x : E) :
    (matlisCompleteAlgEquivEndLocal hι).symm φ • x = φ x := by
  rw [← matlis_completeAlgEquivEnd_local_apply_apply hι _ x, AlgEquiv.apply_symm_apply]

end LocalEndomorphism

end LocalizationEndomorphism

/-! ### Section 4: Exact Matlis Anti-Equivalence and Local Bass Numbers -/

section CompleteMatlisAndBass

section CompleteEquivalence

open CategoryTheory Opposite

private theorem matlis_eqToHom_conj {C : Type*} [Category C] {X Y X' Y' : C}
    {hX : X = X'} {hY : Y' = Y} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : HEq f g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY := by
  subst hX hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact eq_of_heq h

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
  {ι : IsLocalRing.ResidueField R →ₗ[R] E}

omit [Small.{v} R] in
private theorem isFiniteLength_torsionBySet_maximalIdeal_pow (M : Type w)
    [AddCommGroup M] [Module R M] [IsArtinian R M] (n : ℕ) :
    IsFiniteLength R (Submodule.torsionBySet R M ↑(IsLocalRing.maximalIdeal R ^ n)) := by
  have := Module.Finite.of_surjective (Algebra.linearMap R (IsLocalRing.ResidueField R))
    IsLocalRing.residue_surjective
  suffices ∀ k, IsNoetherian R (Submodule.torsionBySet R M ↑(IsLocalRing.maximalIdeal R ^ k)) from
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨this n, inferInstance⟩
  intro k; induction k with
  | zero =>
    rw [show Submodule.torsionBySet R M ↑(IsLocalRing.maximalIdeal R ^ 0) = ⊥ from by
      ext x; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_torsionBySet_iff,
        Submodule.mem_bot]
      exact ⟨fun h ↦ by simpa using h ⟨1, Submodule.mem_top⟩, fun hx ↦ by simp [hx]⟩]
    infer_instance
  | succ k _ =>
    let Sk := Submodule.torsionBySet R M ↑(IsLocalRing.maximalIdeal R ^ k)
    let Sk1 := Submodule.torsionBySet R M ↑(IsLocalRing.maximalIdeal R ^ (k + 1))
    let P : Submodule R Sk1 := Sk.comap Sk1.subtype
    let jP : P →ₗ[R] Sk := ⟨⟨fun z ↦ ⟨z.1.1, z.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hQ : Submodule.torsionBySet R (Sk1 ⧸ P) (IsLocalRing.maximalIdeal R) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P q
      rw [Submodule.mem_torsionBySet_iff]; rintro ⟨a, ha⟩
      change Submodule.Quotient.mk (p := P) (a • y) = 0; rw [Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨b, hb⟩ ↦ by
        change b • (a • y.1) = 0; rw [← mul_smul]; exact (Submodule.mem_torsionBySet_iff _ _).mp
          y.2 ⟨b * a, pow_succ (IsLocalRing.maximalIdeal R) k ▸ Ideal.mul_mem_mul hb ha⟩
    obtain ⟨_, ⟨eQ⟩⟩ := IsArtinian.exists_linearEquiv_pi_residueField_torsionBySet_maximalIdeal
      (R := R) (M := Sk1 ⧸ P)
    exact (isNoetherian_iff_submodule_quotient P).mpr
      ⟨isNoetherian_of_injective jP fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (·.1) h)),
        isNoetherian_top_iff.mp <| by rw [← hQ]; exact isNoetherian_of_linearEquiv eQ.symm⟩

/-- Contravariant Matlis dual functor `(FGModuleCat.{v} R)ᵒᵖ ⥤ Artinian`. -/
noncomputable def matlisFgToArtinianDual (hι : TauCeti.IsInjectiveEnvelope ι) :
    (FGModuleCat.{v} R)ᵒᵖ ⥤
      ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V) where
  obj M := ⟨ModuleCat.of R (M.unop →ₗ[R] E), hι.isArtinian_linearMap_of_finite M.unop⟩
  map g := ObjectProperty.homMk (ModuleCat.ofHom (g.unop.hom.hom.lcomp R E))

/-- Object action of `matlisFgToArtinianDual`. -/
@[simp] theorem matlis_fgToArtinianDual_obj_obj (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    ((matlisFgToArtinianDual hι).obj M).obj = ModuleCat.of R (M.unop →ₗ[R] E) := by
  dsimp only [matlisFgToArtinianDual]

/-- Morphism action of `matlisFgToArtinianDual`. -/
theorem matlis_fgToArtinianDual_map_hom (hι : TauCeti.IsInjectiveEnvelope ι)
    {M N : (FGModuleCat.{v} R)ᵒᵖ} (g : M ⟶ N) :
    ((matlisFgToArtinianDual hι).map g).hom =
      eqToHom (matlis_fgToArtinianDual_obj_obj hι M) ≫
        ModuleCat.ofHom (g.unop.hom.hom.lcomp R E) ≫
        eqToHom (matlis_fgToArtinianDual_obj_obj hι N).symm := matlis_eqToHom_conj HEq.rfl

variable [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

private theorem matlis_finite_linearMap_iff_isArtinian (hι : TauCeti.IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] :
    Module.Finite R (M →ₗ[R] E) ↔ IsArtinian R M := by
  have := hι.moduleInjective
  refine ⟨fun _ ↦ TauCeti.isArtinian_of_isNoetherian_linearMap R hι.injective, fun _ ↦ ?_⟩
  obtain ⟨n, j, hj⟩ := TauCeti.exists_injective_pi_of_isArtinian (M := M) hι.injective
  let piHom : (Fin n → (E →ₗ[R] E)) →ₗ[R] ((Fin n → E) →ₗ[R] E) :=
    ⟨⟨fun ψ ↦ ∑ i, (ψ i).comp (LinearMap.proj i), fun _ _ ↦ by ext; simp [Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by ext; simp [Finset.smul_sum]⟩
  have hpi : Function.Surjective piHom := fun φ ↦
    ⟨fun i ↦ φ.comp (LinearMap.single R (fun _ ↦ E) i), LinearMap.ext fun v ↦ by
      simp only [piHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.single_apply]
      conv_rhs => rw [← Finset.univ_sum_single v, map_sum]⟩
  have := Module.Finite.equiv (matlisCompleteAlgEquivEndLocal hι).toLinearEquiv
  have := Module.Finite.of_surjective piHom hpi
  exact Module.Finite.of_surjective (j.lcomp R E) fun f ↦
    Module.Injective.extension_property R E M (Fin n → E) j hj f

private theorem matlis_finite_bidual_of_finite (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R ((M →ₗ[R] E) →ₗ[R] E) :=
  have := hι.isArtinian_linearMap_of_finite M
  (matlis_finite_linearMap_iff_isArtinian hι).mpr inferInstance

/-- Over a complete Noetherian local ring, `M →ₗ[R] E` is Noetherian iff `M` is Artinian. -/
theorem matlis_isNoetherian_dual_iff_isArtinian (hι : TauCeti.IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] : IsNoetherian R (M →ₗ[R] E) ↔ IsArtinian R M := by
  rw [← matlis_finite_linearMap_iff_isArtinian hι]
  exact ⟨fun h ↦ Module.finite_def.mpr (h.noetherian ⊤), fun _ ↦ inferInstance⟩

/-- Over a complete Noetherian local ring, `M →ₗ[R] E` is Artinian iff `M` is Noetherian. -/
theorem matlis_isArtinian_dual_iff_isNoetherian (hι : TauCeti.IsInjectiveEnvelope ι)
    {M : Type w} [AddCommGroup M] [Module R M] : IsArtinian R (M →ₗ[R] E) ↔ IsNoetherian R M := by
  refine ⟨fun hArt ↦ ?_, fun hNoeth ↦ ?_⟩
  · have := hι.moduleInjective; have := (matlis_finite_linearMap_iff_isArtinian hι).mpr hArt
    exact isNoetherian_of_ker_bot (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)
      (LinearMap.ker_eq_bot.mpr (TauCeti.injective_applyₗ_of_injective hι.injective))
  · have : Module.Finite R M := Module.finite_def.mpr (hNoeth.noetherian ⊤)
    exact hι.isArtinian_linearMap_of_finite M

/-- Double-dual reflexivity `M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E)` for Noetherian `M`. -/
noncomputable def matlisDoubleDualEquivOfIsNoetherian (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  have : Module.Finite R M := inferInstance; hι.evalEquivOfFinite M

/-- Pointwise evaluation of `matlisDoubleDualEquivOfIsNoetherian`. -/
@[simp] theorem matlis_doubleDualEquiv_of_isNoetherian_apply (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsNoetherian R M] (m : M) (φ : M →ₗ[R] E) :
    matlisDoubleDualEquivOfIsNoetherian hι M m φ = φ m := hι.evalEquivOfFinite_apply_apply M m φ

/-- Inverse evaluation characterization of `matlisDoubleDualEquivOfIsNoetherian`. -/
@[simp] theorem matlis_doubleDualEquiv_of_isNoetherian_symm_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (Ψ : (M →ₗ[R] E) →ₗ[R] E) (φ : M →ₗ[R] E) :
    φ ((matlisDoubleDualEquivOfIsNoetherian hι M).symm Ψ) = Ψ φ :=
  hι.evalEquivOfFinite_symm_apply_apply M Ψ φ

private theorem matlis_bijective_applyₗ_of_isArtinian (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  have := hι.moduleInjective
  refine ⟨TauCeti.injective_applyₗ_of_injective hι.injective, fun Ψ ↦ ?_⟩
  have := (matlis_finite_linearMap_iff_isArtinian hι).mpr ‹IsArtinian R M›
  obtain ⟨n, hn⟩ := Ideal.exists_forall_mem_torsionBySet_pow_of_mem_primaryComponent
    (IsLocalRing.maximalIdeal R) Ψ fun φ ↦ hι.mem_primaryComponent (Ψ φ)
  let J : Ideal R := IsLocalRing.maximalIdeal R ^ n
  have hle : J • (⊤ : Submodule R (M →ₗ[R] E)) ≤ LinearMap.ker Ψ :=
    Submodule.smul_le.mpr fun r hr φ _ ↦ by
      rw [LinearMap.mem_ker, map_smul]; exact (Submodule.mem_torsionBySet_iff _ _).mp (hn φ) ⟨r, hr⟩
  let e := Submodule.quotientSmulTopEquivTorsionBySetDual (M := M) (E := E) J.fg_of_isNoetherianRing
  let Ψ₀ := (J • (⊤ : Submodule R (M →ₗ[R] E))).liftQ Ψ hle ∘ₗ e.symm.toLinearMap
  obtain ⟨x₀, hx₀⟩ := (hι.bijective_applyₗ (isFiniteLength_torsionBySet_maximalIdeal_pow M n)).2 Ψ₀
  exact ⟨x₀.1, LinearMap.ext fun φ ↦ by
    simpa [Ψ₀, e] using LinearMap.congr_fun hx₀ (φ.comp (Submodule.torsionBySet R M J).subtype)⟩

/-- Double-dual reflexivity `M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E)` for Artinian `M`. -/
noncomputable def matlisDoubleDualEquivOfIsArtinian (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] :
    M ≃ₗ[R] ((M →ₗ[R] E) →ₗ[R] E) :=
  LinearEquiv.ofBijective LinearMap.applyₗ (matlis_bijective_applyₗ_of_isArtinian hι M)

/-- Pointwise evaluation of `matlisDoubleDualEquivOfIsArtinian`. -/
@[simp] theorem matlis_doubleDualEquiv_of_isArtinian_apply (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] (m : M) (φ : M →ₗ[R] E) :
    matlisDoubleDualEquivOfIsArtinian hι M m φ = φ m := by
  dsimp only [matlisDoubleDualEquivOfIsArtinian]; rfl

/-- Inverse evaluation characterization of `matlisDoubleDualEquivOfIsArtinian`. -/
@[simp] theorem matlis_doubleDualEquiv_of_isArtinian_symm_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] (Ψ : (M →ₗ[R] E) →ₗ[R] E) (φ : M →ₗ[R] E) :
    φ ((matlisDoubleDualEquivOfIsArtinian hι M).symm Ψ) = Ψ φ := by
  simpa only [matlis_doubleDualEquiv_of_isArtinian_apply] using
    LinearMap.congr_fun ((matlisDoubleDualEquivOfIsArtinian hι M).apply_symm_apply Ψ) φ

/-- Order-reversing submodule lattice duality for Noetherian `M`. -/
noncomputable def matlisSubmoduleOrderIsoOfIsNoetherian (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsNoetherian R M] :
    Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ :=
  have := hι.moduleInjective; have : Module.Finite R M := inferInstance
  TauCeti.matlisSubmoduleOrderIsoOfBijective hι.injective (hι.bijective_applyₗ_of_finite M)

/-- Forward application of `matlisSubmoduleOrderIsoOfIsNoetherian`. -/
@[simp] theorem matlis_submoduleOrderIso_of_isNoetherian_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (N : Submodule R M) :
    matlisSubmoduleOrderIsoOfIsNoetherian hι M N = OrderDual.toDual (N.matlisOrthogonal E) := by
  dsimp only [matlisSubmoduleOrderIsoOfIsNoetherian]; rfl

/-- Inverse application of `matlisSubmoduleOrderIsoOfIsNoetherian`. -/
@[simp] theorem matlis_submoduleOrderIso_of_isNoetherian_symm_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (matlisSubmoduleOrderIsoOfIsNoetherian hι M).symm L =
      (OrderDual.ofDual L).matlisPreorthogonal := by
  dsimp only [matlisSubmoduleOrderIsoOfIsNoetherian]; rfl

/-- Order-reversing submodule lattice duality for Artinian `M`. -/
noncomputable def matlisSubmoduleOrderIsoOfIsArtinian (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : Type w) [AddCommGroup M] [Module R M] [IsArtinian R M] :
    Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ :=
  have := hι.moduleInjective; TauCeti.matlisSubmoduleOrderIsoOfBijective hι.injective
    (matlis_bijective_applyₗ_of_isArtinian hι M)

/-- Forward application of `matlisSubmoduleOrderIsoOfIsArtinian`. -/
@[simp] theorem matlis_submoduleOrderIso_of_isArtinian_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] (N : Submodule R M) :
    matlisSubmoduleOrderIsoOfIsArtinian hι M N = OrderDual.toDual (N.matlisOrthogonal E) := by
  dsimp only [matlisSubmoduleOrderIsoOfIsArtinian]; rfl

/-- Inverse application of `matlisSubmoduleOrderIsoOfIsArtinian`. -/
@[simp] theorem matlis_submoduleOrderIso_of_isArtinian_symm_apply
    (hι : TauCeti.IsInjectiveEnvelope ι) (M : Type w) [AddCommGroup M] [Module R M]
    [IsArtinian R M] (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (matlisSubmoduleOrderIsoOfIsArtinian hι M).symm L =
      (OrderDual.ofDual L).matlisPreorthogonal := by
  dsimp only [matlisSubmoduleOrderIsoOfIsArtinian]; rfl

/-- Contravariant Matlis dual functor `Artinianᵒᵖ ⥤ FGModuleCat.{v} R`. -/
noncomputable def matlisArtinianToFGDual (hι : TauCeti.IsInjectiveEnvelope ι) :
    (ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V))ᵒᵖ ⥤
      FGModuleCat.{v} R where
  obj N := have := N.unop.property
    have : Module.Finite R (N.unop.obj →ₗ[R] E) :=
      (matlis_finite_linearMap_iff_isArtinian hι).mpr inferInstance
    FGModuleCat.of R (N.unop.obj →ₗ[R] E)
  map {N N'} g := have := N.unop.property; have := N'.unop.property
    have : Module.Finite R (N.unop.obj →ₗ[R] E) :=
      (matlis_finite_linearMap_iff_isArtinian hι).mpr inferInstance
    have : Module.Finite R (N'.unop.obj →ₗ[R] E) :=
      (matlis_finite_linearMap_iff_isArtinian hι).mpr inferInstance
    FGModuleCat.ofHom (g.unop.hom.hom.lcomp R E)

/-- Object carrier of `matlisArtinianToFGDual`. -/
@[simp] theorem matlis_artinianToFGDual_obj_obj (hι : TauCeti.IsInjectiveEnvelope ι)
    (N : (ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V))ᵒᵖ) :
    ((matlisArtinianToFGDual hι).obj N).obj = ModuleCat.of R (N.unop.obj →ₗ[R] E) := by
  dsimp only [matlisArtinianToFGDual]

/-- Morphism action of `matlisArtinianToFGDual`. -/
theorem matlis_artinianToFGDual_map_hom (hι : TauCeti.IsInjectiveEnvelope ι)
    {N N' : (ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V))ᵒᵖ}
    (g : N ⟶ N') :
    ((matlisArtinianToFGDual hι).map g).hom =
      eqToHom (matlis_artinianToFGDual_obj_obj hι N) ≫
        ModuleCat.ofHom (g.unop.hom.hom.lcomp R E) ≫
        eqToHom (matlis_artinianToFGDual_obj_obj hι N').symm := matlis_eqToHom_conj HEq.rfl

private noncomputable def matlis_fgEvalIso (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : FGModuleCat.{v} R) :
    M ≅ (matlisArtinianToFGDual hι).obj (op ((matlisFgToArtinianDual hι).obj (op M))) :=
  have := matlis_finite_bidual_of_finite hι M; (hι.evalEquivOfFinite M).toFGModuleCatIso

/-- **Exact Matlis anti-equivalence**: `(FGModuleCat.{v} R)ᵒᵖ ≌ Artinian` over complete `(R, 𝔪)`. -/
noncomputable def matlisCompleteAntiEquiv (hι : TauCeti.IsInjectiveEnvelope ι) :
    (FGModuleCat.{v} R)ᵒᵖ ≌
      ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V) where
  functor := matlisFgToArtinianDual hι; inverse := (matlisArtinianToFGDual hι).rightOp
  unitIso := NatIso.ofComponents (fun M ↦ (matlis_fgEvalIso hι M.unop).symm.op) fun {M M'} g ↦ by
    apply Quiver.Hom.unop_inj; change (matlis_fgEvalIso hι M'.unop).inv ≫ g.unop =
      (matlisArtinianToFGDual hι).map ((matlisFgToArtinianDual hι).map g).op ≫
        (matlis_fgEvalIso hι M.unop).inv; rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.ext fun φ ↦ ?_)
    have := matlis_finite_bidual_of_finite hι M.unop
    have := matlis_finite_bidual_of_finite hι M'.unop
    exact (hι.evalEquivOfFinite_apply_apply M.unop (g.unop.hom.hom x) φ).trans
      (hι.evalEquivOfFinite_apply_apply M'.unop x (φ.comp g.unop.hom.hom)).symm
  counitIso := NatIso.ofComponents (fun N ↦ have := N.property
    have := (matlis_finite_linearMap_iff_isArtinian hι).mpr ‹_›
    ObjectProperty.isoMk _ (matlisDoubleDualEquivOfIsArtinian hι N.obj).symm.toModuleIso)
    fun {N N'} g ↦ by
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun Ψ ↦ ?_))
      have := N.property; have := N'.property
      have := (matlis_finite_linearMap_iff_isArtinian hι).mpr ‹IsArtinian R N.obj›
      have := (matlis_finite_linearMap_iff_isArtinian hι).mpr ‹IsArtinian R N'.obj›
      apply (matlisDoubleDualEquivOfIsArtinian hι N'.obj).injective; ext φ
      change φ ((matlisDoubleDualEquivOfIsArtinian hι N'.obj).symm (Ψ.comp (g.hom.hom.lcomp R E))) =
        φ (g.hom.hom ((matlisDoubleDualEquivOfIsArtinian hι N.obj).symm Ψ))
      rw [matlis_doubleDualEquiv_of_isArtinian_symm_apply]
      exact (matlis_doubleDualEquiv_of_isArtinian_symm_apply hι N.obj Ψ (φ.comp g.hom.hom)).symm
  functor_unitIso_comp M := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_))
    have := hι.isArtinian_linearMap_of_finite M.unop
    have := matlis_finite_bidual_of_finite hι M.unop; let φ' : M.unop →ₗ[R] E := φ
    change (matlisDoubleDualEquivOfIsArtinian hι (M.unop →ₗ[R] E)).symm
      (φ'.comp (matlis_fgEvalIso hι M.unop).inv.hom.hom) = φ'
    apply (matlisDoubleDualEquivOfIsArtinian hι (M.unop →ₗ[R] E)).injective
    rw [LinearEquiv.apply_symm_apply]; ext Ψ
    exact hι.evalEquivOfFinite_symm_apply_apply M.unop Ψ φ'

/-- The forward functor of `matlisCompleteAntiEquiv hι` is `matlisFgToArtinianDual hι`. -/
@[simp] theorem matlis_complete_antiEquiv_functor (hι : TauCeti.IsInjectiveEnvelope ι) :
    (matlisCompleteAntiEquiv hι).functor = matlisFgToArtinianDual hι := by
  dsimp only [matlisCompleteAntiEquiv]

/-- The inverse functor of `matlisCompleteAntiEquiv hι` is `(matlisArtinianToFGDual hι).rightOp`. -/
@[simp] theorem matlis_complete_antiEquiv_inverse (hι : TauCeti.IsInjectiveEnvelope ι) :
    (matlisCompleteAntiEquiv hι).inverse = (matlisArtinianToFGDual hι).rightOp := by
  dsimp only [matlisCompleteAntiEquiv]

/-- Object identification of the round-trip functor on `(FGModuleCat.{v} R)ᵒᵖ`. -/
theorem matlis_complete_antiEquiv_inv_fun_obj_obj (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    (((matlisCompleteAntiEquiv hι).functor ⋙ (matlisCompleteAntiEquiv hι).inverse).obj M).unop.obj =
      ModuleCat.of R ((M.unop →ₗ[R] E) →ₗ[R] E) := by
  dsimp only [matlisCompleteAntiEquiv, Functor.comp_obj, Functor.rightOp_obj,
    matlisFgToArtinianDual, matlisArtinianToFGDual, unop_op]

/-- Evaluation of the unit isomorphism `(matlisCompleteAntiEquiv hι).unitIso` at `M`. -/
theorem matlis_complete_antiEquiv_unitIso_hom_app (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    ((matlisCompleteAntiEquiv hι).unitIso.hom.app M).unop.hom =
      eqToHom (matlis_complete_antiEquiv_inv_fun_obj_obj hι M) ≫
        ModuleCat.ofHom (X := ModuleCat.of R ((M.unop →ₗ[R] E) →ₗ[R] E)) (Y := M.unop.obj)
          (matlisDoubleDualEquivOfIsNoetherian hι M.unop).symm.toLinearMap := by
  dsimp only [matlisCompleteAntiEquiv, matlis_fgEvalIso, matlisDoubleDualEquivOfIsNoetherian]
  simp; rfl

/-- Inverse evaluation of `(matlisCompleteAntiEquiv hι).unitIso` at `M`. -/
theorem matlis_complete_antiEquiv_unitIso_inv_app (hι : TauCeti.IsInjectiveEnvelope ι)
    (M : (FGModuleCat.{v} R)ᵒᵖ) :
    ((matlisCompleteAntiEquiv hι).unitIso.inv.app M).unop.hom =
      ModuleCat.ofHom (X := M.unop.obj) (Y := ModuleCat.of R ((M.unop →ₗ[R] E) →ₗ[R] E))
          (matlisDoubleDualEquivOfIsNoetherian hι M.unop).toLinearMap ≫
        eqToHom (matlis_complete_antiEquiv_inv_fun_obj_obj hι M).symm := by
  dsimp only [matlisCompleteAntiEquiv, matlis_fgEvalIso, matlisDoubleDualEquivOfIsNoetherian]
  simp; rfl

/-- Object identification of the round-trip functor on Artinian modules. -/
theorem matlis_complete_antiEquiv_fun_inv_obj_obj (hι : TauCeti.IsInjectiveEnvelope ι)
    (N : ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V)) :
    (((matlisCompleteAntiEquiv hι).inverse ⋙ (matlisCompleteAntiEquiv hι).functor).obj N).obj =
      ModuleCat.of R ((N.obj →ₗ[R] E) →ₗ[R] E) := by
  dsimp only [matlisCompleteAntiEquiv, Functor.comp_obj, Functor.rightOp_obj,
    matlisFgToArtinianDual, matlisArtinianToFGDual, unop_op]

/-- Evaluation of the counit isomorphism `(matlisCompleteAntiEquiv hι).counitIso` at `N`. -/
theorem matlis_complete_antiEquiv_counitIso_hom_app (hι : TauCeti.IsInjectiveEnvelope ι)
    (N : ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V)) :
    have := N.property; ((matlisCompleteAntiEquiv hι).counitIso.hom.app N).hom =
      eqToHom (matlis_complete_antiEquiv_fun_inv_obj_obj hι N) ≫
        ModuleCat.ofHom (X := ModuleCat.of R ((N.obj →ₗ[R] E) →ₗ[R] E)) (Y := N.obj)
          (matlisDoubleDualEquivOfIsArtinian hι N.obj).symm.toLinearMap := by
  dsimp only [matlisCompleteAntiEquiv]; simp; rfl

/-- Inverse evaluation of `(matlisCompleteAntiEquiv hι).counitIso` at `N`. -/
theorem matlis_complete_antiEquiv_counitIso_inv_app (hι : TauCeti.IsInjectiveEnvelope ι)
    (N : ObjectProperty.FullSubcategory (fun V : ModuleCat.{v} R ↦ IsArtinian R V)) :
    have := N.property; ((matlisCompleteAntiEquiv hι).counitIso.inv.app N).hom =
      ModuleCat.ofHom (X := N.obj) (Y := ModuleCat.of R ((N.obj →ₗ[R] E) →ₗ[R] E))
          (matlisDoubleDualEquivOfIsArtinian hι N.obj).toLinearMap ≫
        eqToHom (matlis_complete_antiEquiv_fun_inv_obj_obj hι N).symm := by
  dsimp only [matlisCompleteAntiEquiv]; simp; rfl

end CompleteEquivalence

section LocalBassNumbers

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]

/-- Over a local ring `(R, 𝔪)`, `bassNumber 0` equals `finrank` of `TauCeti.socle R M`. -/
theorem bassNumber_zero_eq_finrank_socle (M : Type v) [AddCommGroup M] [Module R M] :
    IsLocalRing.bassNumber 0 (ModuleCat.of R M) =
      Module.finrank (IsLocalRing.ResidueField R) (TauCeti.socle R M) :=
  IsLocalRing.bassNumber_zero_eq_finrank_socle (ModuleCat.of R M)

/-- Higher local Bass numbers `bassNumber (i + 1) (ModuleCat.of R E)` of injectives vanish. -/
theorem bassNumber_succ_eq_zero_of_injective {E : Type v} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (i : ℕ) :
    IsLocalRing.bassNumber (i + 1) (ModuleCat.of R E) = 0 := by
  rw [IsLocalRing.bassNumber_def]; have := Module.injective_object_of_injective_module R E
  exact @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ <| subsingleton_of_forall_eq 0 fun e ↦
    CategoryTheory.Abelian.Ext.eq_zero_of_injective e

private def matlisExtendScalarsResidueFieldEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module (IsLocalRing.ResidueField R) V]
    [IsScalarTower R (IsLocalRing.ResidueField R) V] [Module R W]
    [Module (IsLocalRing.ResidueField R) W] [IsScalarTower R (IsLocalRing.ResidueField R) W]
    (e : V ≃ₗ[R] W) : V ≃ₗ[IsLocalRing.ResidueField R] W :=
  { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := fun c v ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      rw [RingHom.id_apply, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul,
        algebraMap_smul]; exact e.map_smul r v }

/-- For an injective hull `ι : κ →ₗ[R] E` over local `R`, `bassNumber 0 (ModuleCat.of R E) = 1`. -/
theorem bassNumber_zero_injectiveHull_eq_one {E : Type v} [AddCommGroup E] [Module R E]
    {ι : IsLocalRing.ResidueField R →ₗ[R] E} (hι : TauCeti.IsInjectiveEnvelope ι) :
    IsLocalRing.bassNumber 0 (ModuleCat.of R E) = 1 := by
  rw [bassNumber_zero_eq_finrank_socle]
  let eR := (TauCeti.residueFieldLinearMapEquiv hι.injective hι.isEssential_range).trans
    (IsLocalRing.residueFieldHomEquivSocle R E)
  rw [(matlisExtendScalarsResidueFieldEquiv eR).symm.finrank_eq]
  exact Module.finrank_self (IsLocalRing.ResidueField R)

/-- For prime `p ≠ 𝔪` and hull `E` of `R ⧸ p`, `bassNumber 0 (ModuleCat.of R E) = 0`. -/
theorem bassNumber_zero_eq_zero_of_ne_maximalIdeal {p : Ideal R} [p.IsPrime]
    (hne : p ≠ IsLocalRing.maximalIdeal R) {E : Type v} [AddCommGroup E] [Module R E]
    {f : (R ⧸ p) →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) :
    IsLocalRing.bassNumber 0 (ModuleCat.of R E) = 0 := by
  rw [bassNumber_zero_eq_finrank_socle]
  obtain ⟨s, hs_max, hs_not_p⟩ := Set.not_subset.mp fun h ↦
    hne (le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) h)
  have hbot : TauCeti.socle R E = ⊥ := by
    rw [IsLocalRing.socle_eq_torsionBySet_maximalIdeal, eq_bot_iff]
    exact fun x hx ↦ (Submodule.mem_bot R).mpr
      ((matlis_smul_bijective_of_notMem_prime hf hs_not_p).1
        (((Submodule.mem_torsionBySet_iff _ _).mp hx ⟨s, hs_max⟩).trans (smul_zero s).symm))
  exact @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ ⟨fun a b ↦ Subtype.ext <|
    ((Submodule.mem_bot R).mp (hbot ▸ a.2)).trans ((Submodule.mem_bot R).mp (hbot ▸ b.2)).symm⟩

/-- Over local `R`, `bassNumber 0` of `E(R ⧸ p)` is `1` if `p = 𝔪` and `0` otherwise. -/
theorem bassNumber_zero_quotientPrimeEnvelope {p : Ideal R} [p.IsPrime]
    {E : Type v} [AddCommGroup E] [Module R E] {f : (R ⧸ p) →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    IsLocalRing.bassNumber 0 (ModuleCat.of R E) =
      if p = IsLocalRing.maximalIdeal R then 1 else 0 := by
  split_ifs with hpm
  · subst hpm
    let eκ : IsLocalRing.ResidueField R ≃ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R) :=
      (TauCeti.quotientEquivResidueField inferInstance).symm
    let ι : IsLocalRing.ResidueField R →ₗ[R] E := f.comp eκ.toLinearMap
    exact bassNumber_zero_injectiveHull_eq_one (ι := ι)
      { moduleInjective := hf.moduleInjective, injective := hf.injective.comp eκ.injective
        isEssential_range := (show LinearMap.range ι = LinearMap.range f by
          ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨eκ x, hx⟩,
            fun ⟨x, hx⟩ ↦ ⟨eκ.symm x, by simp [ι, hx]⟩⟩) ▸ hf.isEssential_range }
  · exact bassNumber_zero_eq_zero_of_ne_maximalIdeal hpm hf

end LocalBassNumbers

end CompleteMatlisAndBass

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `ℚ` as an `IndecomposableInjectiveModule ℤ`. -/
@[expose] noncomputable def IndecomposableInjectiveModule.intRat :
    IndecomposableInjectiveModule ℤ :=
  { carrier := ℚ, injective := Module.isInjectiveEnvelope_algebraLinearMap_int_rat.moduleInjective
    indecomposable := Module.isIndecomposableModule_int_rat }

/-- The carrier of `IndecomposableInjectiveModule.intRat` is `ℚ`. -/
@[simp] theorem IndecomposableInjectiveModule.intRat_carrier :
    IndecomposableInjectiveModule.intRat.carrier = ℚ := rfl

/-- Over `ℤ`, `ℚ` is an indecomposable hull of `ℤ ⧸ ⊥` (`associatedPrimes = {⊥}`, not Artinian). -/
theorem matlis_intRat_witness :
    TauCeti.IsInjectiveEnvelope (Algebra.linearMap ℤ ℚ) ∧ TauCeti.IsIndecomposableModule ℤ ℚ ∧
      Module.Injective ℤ ℚ ∧ associatedPrimes ℤ ℚ = {⊥} ∧ ¬ IsArtinian ℤ ℚ :=
  ⟨Module.isInjectiveEnvelope_algebraLinearMap_int_rat, Module.isIndecomposableModule_int_rat,
    Module.isInjectiveEnvelope_algebraLinearMap_int_rat.moduleInjective,
    Module.associatedPrimes_int_rat, Module.not_isArtinian_int_rat⟩

private noncomputable def matlisIntBotQuotEquiv : (ℤ ⧸ (⊥ : PrimeSpectrum ℤ).asIdeal) ≃ₗ[ℤ] ℤ :=
  Submodule.quotEquivOfEqBot (⊥ : PrimeSpectrum ℤ).asIdeal rfl

private noncomputable def matlisIntBotEnvelopeMap : (ℤ ⧸ (⊥ : PrimeSpectrum ℤ).asIdeal) →ₗ[ℤ] ℚ :=
  (Algebra.linearMap ℤ ℚ).comp matlisIntBotQuotEquiv.toLinearMap

private theorem matlis_isInjectiveEnvelope_intBotEnvelopeMap :
    TauCeti.IsInjectiveEnvelope matlisIntBotEnvelopeMap :=
  { moduleInjective := Module.isInjectiveEnvelope_algebraLinearMap_int_rat.moduleInjective
    injective := Module.isInjectiveEnvelope_algebraLinearMap_int_rat.injective.comp
      matlisIntBotQuotEquiv.injective
    isEssential_range := (show LinearMap.range matlisIntBotEnvelopeMap =
        LinearMap.range (Algebra.linearMap ℤ ℚ) by
      ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨matlisIntBotQuotEquiv x, hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨matlisIntBotQuotEquiv.symm x, by simp [matlisIntBotEnvelopeMap, hx]⟩⟩) ▸
      Module.isInjectiveEnvelope_algebraLinearMap_int_rat.isEssential_range }

/-- Matlis's bijection sends `⊥ : PrimeSpectrum ℤ` to the class of `ℚ`. -/
theorem matlis_indecomposableInjective_equiv_spec_int_bot :
    matlisIndecomposableInjectiveEquivSpec ℤ ⊥ =
      IndecomposableInjectiveClass.mk IndecomposableInjectiveModule.intRat := by
  rw [matlis_indecomposableInjective_equiv_spec_apply ⊥
    matlis_isInjectiveEnvelope_intBotEnvelopeMap, IndecomposableInjectiveClass.mk_eq_mk_iff]
  exact ⟨LinearEquiv.refl ℤ ℚ⟩

/-- The Prüfer `2`-group as an `IndecomposableInjectiveModule ℤ`. -/
@[expose] noncomputable def IndecomposableInjectiveModule.pruferTwo :
    IndecomposableInjectiveModule ℤ :=
  { carrier := (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))
    injective := Module.isIndecomposableModule_pruferTwo.2
    indecomposable := Module.isIndecomposableModule_pruferTwo.1 }

/-- Carrier of `IndecomposableInjectiveModule.pruferTwo` is the `(2)`-primary part of `ℚ ⧸ ℤ`. -/
@[simp] theorem IndecomposableInjectiveModule.pruferTwo_carrier :
    IndecomposableInjectiveModule.pruferTwo.carrier =
      (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) := rfl

/-- Prüfer `2`-group is Artinian indecomposable injective over `ℤ` (`associatedPrimes = {(2)}`). -/
theorem matlis_pruferTwo_witness :
    TauCeti.IsIndecomposableModule ℤ
        ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) ∧
      Module.Injective ℤ
        ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) ∧
      associatedPrimes ℤ
        ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) =
        {Ideal.span {(2 : ℤ)}} ∧
      IsArtinian ℤ
        ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) :=
  ⟨Module.isIndecomposableModule_pruferTwo.1, Module.isIndecomposableModule_pruferTwo.2,
    Module.associatedPrimes_pruferTwo, Module.isArtinian_pruferTwo⟩

/-- Matlis's bijection sends `⟨Ideal.span {(2 : ℤ)}, _⟩` to the class of the Prüfer `2`-group. -/
theorem matlis_indecomposableInjective_equiv_spec_int_two :
    ∃ hp : (Ideal.span {(2 : ℤ)}).IsPrime,
      matlisIndecomposableInjectiveEquivSpec ℤ ⟨Ideal.span {(2 : ℤ)}, hp⟩ =
        IndecomposableInjectiveClass.mk IndecomposableInjectiveModule.pruferTwo := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  obtain ⟨f, hf⟩ := Module.exists_isInjectiveEnvelope_pruferTwo; refine ⟨hp, ?_⟩
  rw [matlis_indecomposableInjective_equiv_spec_apply ⟨Ideal.span {(2 : ℤ)}, hp⟩ hf,
    IndecomposableInjectiveClass.mk_eq_mk_iff]; exact ⟨LinearEquiv.refl ℤ _⟩

/-- Classes of `ℚ` and Prüfer `2`-group are distinct in `IndecomposableInjectiveClass ℤ`. -/
theorem matlis_intRat_ne_pruferTwo :
    IndecomposableInjectiveClass.mk IndecomposableInjectiveModule.intRat ≠
      IndecomposableInjectiveClass.mk IndecomposableInjectiveModule.pruferTwo := by
  intro heq; obtain ⟨e⟩ := IndecomposableInjectiveClass.mk_eq_mk_iff.mp heq
  have hass : associatedPrimes ℤ ℚ = associatedPrimes ℤ
      ((Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) :=
    LinearEquiv.AssociatedPrimes.eq e
  rw [Module.associatedPrimes_int_rat, Module.associatedPrimes_pruferTwo] at hass
  exact (by decide : (2 : ℤ) ≠ 0) ((Submodule.mem_bot ℤ).mp
    (Set.singleton_eq_singleton_iff.mp hass ▸ Ideal.subset_span rfl))

/-- Complete-local-field non-vacuity witness for `ℚ`. -/
theorem matlis_rat_self_duality_bass_witness :
    IsLocalRing.bassNumber 0 (ModuleCat.of ℚ ℚ) = 1 ∧
      (∀ i : ℕ, IsLocalRing.bassNumber (i + 1) (ModuleCat.of ℚ ℚ) = 0) ∧
      Function.Bijective (LinearMap.applyₗ : ℚ →ₗ[ℚ]
        (ℚ →ₗ[ℚ] IsLocalRing.ResidueField ℚ) →ₗ[ℚ] IsLocalRing.ResidueField ℚ) :=
  ⟨IsLocalRing.bassNumber_zero_rat, IsLocalRing.bassNumber_succ_rat,
    ({ moduleInjective := inferInstance, injective := Function.injective_id
       isEssential_range := by rw [LinearMap.range_id]; exact TauCeti.isEssential_top } :
      TauCeti.IsInjectiveEnvelope
        (LinearMap.id : IsLocalRing.ResidueField ℚ →ₗ[ℚ] IsLocalRing.ResidueField ℚ)
      ).bijective_applyₗ_of_finite ℚ⟩

/-- Sharpness witness for Bass--Papp on `MvPolynomial ℕ ℚ`. -/
theorem bassPapp_mvPolynomial_sharpness :
    ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) ∧
      ∃ (E : ℕ → Type) (_ : ∀ n, AddCommGroup (E n)) (_ : ∀ n, Module (MvPolynomial ℕ ℚ) (E n)),
        (∀ n, Module.Injective (MvPolynomial ℕ ℚ) (E n)) ∧
          ¬ Module.Injective (MvPolynomial ℕ ℚ) (⨁ n, E n) :=
  ⟨bassPapp_not_isNoetherianRing_mvPolynomial_nat_rat,
    bassPapp_exists_injective_not_injective_directSum_mvPolynomial⟩

private theorem not_surjective_of_localizationAtPrime_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
    let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    ¬ Function.Surjective (AdicCompletion.of (IsLocalRing.maximalIdeal R) R) := by
  classical
  intro _ R hsurj
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]
  have h2mem : (2 : R) ∈ IsLocalRing.maximalIdeal R := hmax ▸ Ideal.subset_span rfl
  have h2ne : (2 : R) ≠ 0 := fun h0 ↦ absurd (IsLocalization.injective R
    (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
    (show algebraMap ℤ R 2 = algebraMap ℤ R 0 by simpa using h0)) (by decide)
  let seq (b : ℕ → Bool) (n : ℕ) : R := ∑ i ∈ Finset.range n, (if b i then (1 : R) else 0) * 2 ^ i
  let φ (b : ℕ → Bool) : AdicCompletion (IsLocalRing.maximalIdeal R) R :=
    ⟨fun n ↦ Submodule.mkQ _ (seq b n), fun {m n} hmn ↦ (SModEq.sub_mem.mpr <| by
      dsimp only [seq, LinearMap.id_apply]
      rw [smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub,
        ← Finset.sum_Ico_eq_sub (fun i ↦ (if b i then (1 : R) else 0) * (2 : R) ^ i) hmn]
      exact Ideal.sum_mem _ fun i hi ↦ Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1 (Ideal.pow_mem_pow h2mem i))).symm⟩
  have hφ_inj : Function.Injective φ := fun b₁ b₂ hEq ↦ by
    by_contra hne; have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := not_forall.mp fun h ↦ hne (funext h)
    let k := Nat.find hex; have hk : b₁ k ≠ b₂ k := Nat.find_spec hex
    have hlt {i : ℕ} (hi : i < k) : b₁ i = b₂ i := by_contra fun h ↦ Nat.find_min hex hi h
    have hval := congrArg (fun z : AdicCompletion (IsLocalRing.maximalIdeal R) R ↦ z.val (k + 1))
      hEq
    dsimp only [φ] at hval; rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      smul_eq_mul, Ideal.mul_top, show seq b₁ (k + 1) - seq b₂ (k + 1) =
        ((if b₁ k then (1 : R) else 0) - (if b₂ k then (1 : R) else 0)) * (2 : R) ^ k by
      simp only [seq, Finset.sum_range_succ]
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hlt (Finset.mem_range.mp hi)]]; ring,
      hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hval
    obtain ⟨u, hu⟩ := hval; have hpow0 : (2 : R) ^ k ≠ 0 := pow_ne_zero k h2ne
    refine (IsLocalRing.notMem_maximalIdeal.mpr ?_) h2mem
    cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> try exact absurd (hb1.trans hb2.symm) hk
    · rw [hb1, hb2] at hu; simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul] at hu
      exact isUnit_iff_exists_inv.mpr ⟨-u, mul_left_cancel₀ hpow0 <| by
        rw [show (2 : R) ^ k * (2 * -u) = -((2 : R) ^ (k + 1) * u) from by ring, ← hu]; ring⟩
    · rw [hb1, hb2] at hu; simp only [↓reduceIte, Bool.false_eq_true, sub_zero, one_mul] at hu
      exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hpow0 <| by
        rw [show (2 : R) ^ k * (2 * u) = (2 : R) ^ (k + 1) * u from by ring, ← hu]; ring⟩
  have := (IsLocalization.mk'_surjective (S := R) (Ideal.span {(2 : ℤ)}).primeCompl).countable
  have := hsurj.countable; have := hφ_inj.countable
  have : Countable (Set ℕ) := Function.Injective.countable (f := fun (s : Set ℕ) n ↦ decide (n ∈ s))
    fun _ _ hs ↦ Set.ext fun n ↦ by simpa using congrFun hs n
  obtain ⟨_, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_injective (Function.surjInv hf) (Function.injective_surjInv hf)

/-- Sharpness witness on incomplete `ℤ_(2)`: residue-field hulls exist, yet double-dual evaluation
is injective but not surjective in every universe `Type v`. -/
theorem matlis_localizationAtPrime_two_incomplete_sharpness :
    ∃ hp : (Ideal.span {(2 : ℤ)}).IsPrime, let _ := hp
      ¬ IsAdicComplete (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
        (∃ (E₀ : Type) (_ : AddCommGroup E₀)
          (_ : Module (Localization.AtPrime (Ideal.span {(2 : ℤ)})) E₀)
          (ι₀ : IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)})) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E₀),
          TauCeti.IsInjectiveEnvelope ι₀) ∧
        ∀ {E : Type v} [AddCommGroup E]
          [Module (Localization.AtPrime (Ideal.span {(2 : ℤ)})) E]
          (ι : IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)})) →ₗ[
            Localization.AtPrime (Ideal.span {(2 : ℤ)})] E),
          TauCeti.IsInjectiveEnvelope ι →
            Function.Injective (LinearMap.applyₗ : Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
              Localization.AtPrime (Ideal.span {(2 : ℤ)})]
              (Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
                Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) →ₗ[
                Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) ∧
            ¬ Function.Surjective (LinearMap.applyₗ :
              Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
                Localization.AtPrime (Ideal.span {(2 : ℤ)})]
              (Localization.AtPrime (Ideal.span {(2 : ℤ)}) →ₗ[
                Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) →ₗ[
                Localization.AtPrime (Ideal.span {(2 : ℤ)})] E) := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have hns := not_surjective_of_localizationAtPrime_two
  refine ⟨hp, fun hc ↦ hns ((AdicCompletion.of_bijective_iff (I := IsLocalRing.maximalIdeal R)
    (M := R)).mpr hc).2, TauCeti.exists_isInjectiveEnvelope R (IsLocalRing.ResidueField R),
    fun {E} _ _ ι hι ↦ ?_⟩
  have : Small.{v} R := small_of_surjective (ULift.down_surjective.{0, v} (α := R))
  have := hι.moduleInjective
  refine ⟨TauCeti.injective_applyₗ_of_injective hι.injective, fun hsurj ↦ hns fun a ↦ ?_⟩
  obtain ⟨r, hr⟩ := hsurj
    ((hι.adicCompletionEquivEnd a).comp (LinearMap.ringLmapEquivSelf R R E).toLinearMap)
  refine ⟨r, hι.adicCompletionEquivEnd.injective (LinearMap.ext fun x ↦ ?_)⟩
  have hx := LinearMap.congr_fun hr ((LinearMap.ringLmapEquivSelf R R E).symm x)
  rw [hι.adicCompletionEquivEnd_of]; simpa [LinearMap.applyₗ_apply_apply] using hx

end Witnesses

end RingTheory.DifferentSkolemMatlis
