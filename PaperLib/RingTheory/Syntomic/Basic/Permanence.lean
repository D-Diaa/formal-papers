module

public import PaperLib.RingTheory.Syntomic.Basic.Local
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Node.Basic

import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Node.Branches
import TauCeti.RingTheory.Node.Syntomic
import TauCeti.RingTheory.Syntomic.CohenMacaulay
import TauCeti.RingTheory.Syntomic.Descent
import TauCeti.RingTheory.Syntomic.Fiber
import TauCeti.RingTheory.Syntomic.FittingIdeal

/-!
# Finite Products, Fibrewise Descent, Cohen–Macaulay Permanence, and Separation Witnesses

This module proves binary and finite-product characterizations of general syntomic algebras
(`Algebra.isSyntomic_prod_iff`, `Algebra.isSyntomic_pi_iff`), the fibrewise criterion and
faithfully flat descent for syntomic algebras of fixed relative dimension, Cohen–Macaulay
permanence for general syntomic algebras, and mixed-dimension (`ℚ[X] × ℚ`), nodal
(`TauCeti.NodeAlgebra ℚ 0`), and non-flat (`ℤ ⧸ (2)`) separation witnesses.

## Main declarations

- `Algebra.isSyntomic_pi_iff`, `Algebra.IsSyntomic.pi`, `Algebra.isSyntomic_prod_iff`,
  `Algebra.IsSyntomic.prod`
- `Algebra.isSyntomicOfRelativeDimension_iff_flat_and_finitePresentation_and_fiber`,
  `Algebra.IsSyntomicOfRelativeDimension.of_tensorProduct_field`,
  `Algebra.IsSyntomicOfRelativeDimension.of_faithfullyFlat`,
  `Algebra.IsSyntomic.isCohenMacaulay`
- `Algebra.isSyntomic_rat_polynomial_prod`,
  `Algebra.not_isSyntomicOfRelativeDimension_rat_polynomial_prod`,
  `Algebra.not_isStandardSyntomic_rat_polynomial_prod`,
  `Algebra.isStandardSyntomic_rat_nodeAlgebra_zero`, `Algebra.not_smooth_rat_nodeAlgebra_zero`,
  `Algebra.not_isSyntomic_int_quotient_span_two`
-/

public section

open TensorProduct

universe u v w

/-! ### Finite products, fibrewise criterion, descent, and Cohen–Macaulay permanence -/

namespace Algebra

section Products

/-- A finite indexed product `∀ i : ι, A i` of `R`-algebras is syntomic over `R` if and only if
each factor `A i` is syntomic over `R`. -/
theorem isSyntomic_pi_iff {R : Type u} {ι : Type*} {A : ι → Type v}
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Finite ι] :
    IsSyntomic R (∀ i, A i) ↔ ∀ i, IsSyntomic R (A i) := by
  classical
  let _ (i : ι) : Algebra (∀ j, A j) (A i) := (Pi.evalAlgHom R A i).toAlgebra
  have (i : ι) : IsLocalization.Away (Pi.single i 1 : ∀ j, A j) (A i) := by
    refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
      (Pi.evalRingHom A i).surjective
    simp [IsIdempotentElem, ← Pi.single_mul_left]
  have (i : ι) : IsScalarTower R (∀ j, A j) (A i) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R (A i) r = Pi.evalAlgHom R A i (algebraMap R (∀ j, A j) r)
      exact ((Pi.evalAlgHom R A i).commutes r).symm
  refine ⟨fun _ i ↦ IsSyntomic.trans_localization_away (R := R) (S := ∀ j, A j) (A i)
      (Pi.single i 1),
    fun h ↦ IsSyntomic.of_span_range_eq_top (fun i ↦ (Pi.single i 1 : ∀ j, A j))
      (Ideal.span_single_eq_top A) A h⟩

/-- Finite products of syntomic `R`-algebras are syntomic over `R`. -/
instance IsSyntomic.pi {R : Type u} {ι : Type*} {A : ι → Type v}
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Finite ι]
    [∀ i, IsSyntomic R (A i)] : IsSyntomic R (∀ i, A i) :=
  isSyntomic_pi_iff.mpr inferInstance

private def boolFamily (A B : Type v) (b : Bool) : Type v :=
  Bool.rec B A b

private instance instCommRingBoolFamily {A B : Type v} [CommRing A] [CommRing B] (b : Bool) :
    CommRing (boolFamily A B b) :=
  Bool.rec (motive := fun b ↦ CommRing (boolFamily A B b)) ‹CommRing B› ‹CommRing A› b

private instance instAlgebraBoolFamily {R : Type u} {A B : Type v} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (b : Bool) :
    Algebra R (boolFamily A B b) :=
  Bool.rec (motive := fun b ↦ Algebra R (boolFamily A B b)) ‹Algebra R B› ‹Algebra R A› b

private theorem isSyntomic_prod_of_univ {R : Type u} {A B : Type v}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsSyntomic R A] [IsSyntomic R B] : IsSyntomic R (A × B) := by
  have hfam : ∀ b : Bool, IsSyntomic R (boolFamily A B b) := fun b ↦
    Bool.rec (motive := fun b ↦ IsSyntomic R (boolFamily A B b)) ‹_› ‹_› b
  have : IsSyntomic R (∀ b, boolFamily A B b) := isSyntomic_pi_iff.mpr hfam
  let φ : (∀ b, boolFamily A B b) →ₐ[R] A × B :=
    (Pi.evalAlgHom R (boolFamily A B) true).prod (Pi.evalAlgHom R (boolFamily A B) false)
  have hφ : Function.Bijective φ := by
    refine ⟨fun f g h ↦ funext fun b ↦ ?_,
      fun p ↦ ⟨fun b ↦ Bool.rec (motive := boolFamily A B) p.2 p.1 b, rfl⟩⟩
    cases b
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  exact .of_algEquiv (AlgEquiv.ofBijective φ hφ)

/-- A binary product `A × B` of `R`-algebras is syntomic over `R` if and only if both `A` and `B`
are syntomic over `R`. -/
theorem isSyntomic_prod_iff {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    IsSyntomic R (A × B) ↔ IsSyntomic R A ∧ IsSyntomic R B := by
  let _ : Algebra (A × B) A := (AlgHom.fst R A B).toAlgebra
  let _ : Algebra (A × B) B := (AlgHom.snd R A B).toAlgebra
  have : IsScalarTower R (A × B) A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (A × B) B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away ((1, 0) : A × B) A := IsLocalization.away_fst
  have : IsLocalization.Away ((0, 1) : A × B) B := IsLocalization.away_snd
  refine ⟨fun _ ↦ ⟨IsSyntomic.trans_localization_away (R := R) (S := A × B) A (1, 0),
      IsSyntomic.trans_localization_away (R := R) (S := A × B) B (0, 1)⟩, ?_⟩
  rintro ⟨_, _⟩
  have : IsSyntomic R (ULift.{w} A) := .of_algEquiv ULift.algEquiv.symm
  have : IsSyntomic R (ULift.{v} B) := .of_algEquiv ULift.algEquiv.symm
  have : IsSyntomic R (ULift.{w} A × ULift.{v} B) := isSyntomic_prod_of_univ
  exact .of_algEquiv (AlgEquiv.prodCongr ULift.algEquiv ULift.algEquiv)

/-- Binary products of syntomic `R`-algebras are syntomic over `R`. -/
instance IsSyntomic.prod {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsSyntomic R A] [IsSyntomic R B] : IsSyntomic R (A × B) :=
  isSyntomic_prod_iff.mpr ⟨inferInstance, inferInstance⟩

end Products

section FiberDescentAndCM

/-- **Fibrewise criterion for syntomic algebras of relative dimension `n`.** An `R`-algebra `S` is
syntomic of relative dimension `n` if and only if `S` is flat and finitely presented over `R` and
every residue-field fibre `κ(p) ⊗[R] S` is syntomic of relative dimension `n` over `κ(p)`. -/
theorem isSyntomicOfRelativeDimension_iff_flat_and_finitePresentation_and_fiber
    {n : ℕ} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    IsSyntomicOfRelativeDimension n R S ↔
      Module.Flat R S ∧ FinitePresentation R S ∧
        ∀ (p : Ideal R) [p.IsPrime],
          IsSyntomicOfRelativeDimension n p.ResidueField (p.Fiber S) := by
  refine ⟨fun h ↦ ⟨h.flat, h.finitePresentation, fun p _ ↦ inferInstance⟩,
    fun ⟨_, _, hfib⟩ ↦ ?_⟩
  rw [← RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff]
  refine TauCeti.locally_isStandardSyntomicOfRelativeDimension_of_fiber fun p _ ↦ ?_
  rw [RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff]
  exact hfib p

/-- **Descent of syntomicity of relative dimension `n` along field extensions.** If `K / k` is a
field extension and `K ⊗[k] A` is syntomic of relative dimension `n` over `K`, then `A` is
syntomic of relative dimension `n` over `k`. -/
theorem IsSyntomicOfRelativeDimension.of_tensorProduct_field
    {n : ℕ} {k A : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [h : IsSyntomicOfRelativeDimension n K (K ⊗[k] A)] :
    IsSyntomicOfRelativeDimension n k A := by
  rw [← RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff] at h ⊢
  exact TauCeti.locally_isStandardSyntomicOfRelativeDimension_of_tensorProduct h

/-- **Faithfully flat descent for syntomic algebras of relative dimension `n`.** If `S` is
faithfully flat over `R` and `S ⊗[R] T` is syntomic of relative dimension `n` over `S`, then `T`
is syntomic of relative dimension `n` over `R`. -/
theorem IsSyntomicOfRelativeDimension.of_faithfullyFlat
    {n : ℕ} {R T : Type u} (S : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Module.FaithfullyFlat R S]
    [h : IsSyntomicOfRelativeDimension n S (S ⊗[R] T)] :
    IsSyntomicOfRelativeDimension n R T := by
  rw [← RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff] at h ⊢
  exact (TauCeti.codescendsAlong_locally_isStandardSyntomicOfRelativeDimension_faithfullyFlat
    n).algebraMap_tensorProduct _ R S T
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) h

/-- **Cohen–Macaulay permanence for general syntomic algebras.** Every syntomic algebra over a
Cohen–Macaulay ring is a Cohen–Macaulay ring, even when different open charts have distinct
relative dimensions. -/
theorem IsSyntomic.isCohenMacaulay {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [TauCeti.Ring.IsCohenMacaulay R] [h : IsSyntomic R S] :
    TauCeti.Ring.IsCohenMacaulay S := by
  obtain ⟨s, hs, hst⟩ := h.1
  have : FinitePresentation R S := h.finitePresentation
  have : IsNoetherianRing S := FiniteType.isNoetherianRing R S
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ ↦ ?_
  obtain ⟨t, hts, hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs p
    ‹p.IsPrime›.ne_top
  obtain ⟨P, _, _, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
    (Submonoid.powers t) (Localization.Away t) p hdisj.symm
  have hcm : TauCeti.Ring.IsCohenMacaulay (Localization.Away t) :=
    @IsStandardSyntomic.isCohenMacaulay R (Localization.Away t) _ _ _ _ (hst t hts)
  exact e.isCohenMacaulay_self_iff.mpr (hcm.isCohenMacaulay_localization P)

end FiberDescentAndCM

/-! ### Mixed-dimension product, nodal, and non-flat separation witnesses -/

section Witnesses

open Polynomial

/-- The mixed-dimension product algebra `ℚ[X] × ℚ` is syntomic over `ℚ`. -/
theorem isSyntomic_rat_polynomial_prod : IsSyntomic ℚ (ℚ[X] × ℚ) := by
  have : IsStandardSyntomic ℚ ℚ[X] :=
    .of_algEquiv (MvPolynomial.uniqueAlgEquiv ℚ Unit)
  infer_instance

/-- The mixed-dimension product algebra `ℚ[X] × ℚ` is not syntomic of any single relative
dimension `n` over `ℚ`, since its two clopen factors have relative dimensions `1` and `0`. -/
theorem not_isSyntomicOfRelativeDimension_rat_polynomial_prod (n : ℕ) :
    ¬ IsSyntomicOfRelativeDimension n ℚ (ℚ[X] × ℚ) := by
  intro h
  let _ : Algebra (ℚ[X] × ℚ) ℚ[X] := (AlgHom.fst ℚ ℚ[X] ℚ).toAlgebra
  let _ : Algebra (ℚ[X] × ℚ) ℚ := (AlgHom.snd ℚ ℚ[X] ℚ).toAlgebra
  have : IsScalarTower ℚ (ℚ[X] × ℚ) ℚ[X] := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℚ (ℚ[X] × ℚ) ℚ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away ((1, 0) : ℚ[X] × ℚ) ℚ[X] := IsLocalization.away_fst
  have : IsLocalization.Away ((0, 1) : ℚ[X] × ℚ) ℚ := IsLocalization.away_snd
  have h1 : IsSyntomicOfRelativeDimension n ℚ ℚ[X] :=
    IsSyntomicOfRelativeDimension.trans_localization_away (R := ℚ) (S := ℚ[X] × ℚ) ℚ[X] (1, 0)
  have h2 : IsSyntomicOfRelativeDimension n ℚ ℚ :=
    IsSyntomicOfRelativeDimension.trans_localization_away (R := ℚ) (S := ℚ[X] × ℚ) ℚ (0, 1)
  have hdim1 : ringKrullDim ℚ[X] ≤ n :=
    TauCeti.ringKrullDim_le_of_locally_isStandardSyntomicOfRelativeDimension
      (RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff.mpr h1)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hdim1
  obtain ⟨s, hs, hst⟩ := h2.1
  have hne : ∃ t ∈ s, t ≠ 0 := by
    by_contra! hall
    exact top_ne_bot (hs ▸ Ideal.span_eq_bot.mpr hall)
  obtain ⟨t, hts, ht0⟩ := hne
  let e := IsLocalization.atUnit ℚ (Localization.Away t) t (IsUnit.mk0 t ht0)
  have hstdQ : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n ℚ ℚ :=
    (hst t hts).of_algEquiv e.symm
  let e' := Algebra.TensorProduct.lid ℚ ℚ
  have : Nontrivial (ℚ ⊗[ℚ] ℚ) := e'.toEquiv.nontrivial
  have hn0 := hstdQ.ringKrullDim_tensorProduct_of_field ℚ
  rw [ringKrullDim_eq_of_ringEquiv e'.toRingEquiv, ringKrullDim_eq_zero_of_field] at hn0
  norm_cast at hn0 hdim1
  omega

/-- The mixed-dimension syntomic algebra `ℚ[X] × ℚ` is not globally standard syntomic over `ℚ`. -/
theorem not_isStandardSyntomic_rat_polynomial_prod :
    ¬ IsStandardSyntomic ℚ (ℚ[X] × ℚ) := by
  rintro ⟨n, _⟩
  exact not_isSyntomicOfRelativeDimension_rat_polynomial_prod n inferInstance

/-- The split nodal curve `ℚ[x, y] ⧸ (x y)` (`TauCeti.NodeAlgebra ℚ 0`) is standard syntomic over
`ℚ` (and in fact standard syntomic of relative dimension `1`). -/
theorem isStandardSyntomic_rat_nodeAlgebra_zero :
    IsStandardSyntomic ℚ (TauCeti.NodeAlgebra ℚ 0) :=
  inferInstance

/-- The split nodal curve `ℚ[x, y] ⧸ (x y)` (`TauCeti.NodeAlgebra ℚ 0`) is not smooth over `ℚ`,
separating syntomic (and standard syntomic) algebras from smooth algebras. -/
theorem not_smooth_rat_nodeAlgebra_zero :
    ¬ Smooth ℚ (TauCeti.NodeAlgebra ℚ 0) := by
  intro hsm
  set q : Ideal (TauCeti.NodeAlgebra ℚ 0) := RingHom.ker (TauCeti.NodeAlgebra.origin ℚ).toRingHom
  have hq : q.IsPrime := TauCeti.NodeAlgebra.isPrime_ker_origin ℚ
  have hsmAt : IsSmoothAt ℚ q := by
    have : PrimeSpectrum.mk q hq ∈ smoothLocus ℚ (TauCeti.NodeAlgebra ℚ 0) := by
      rw [smoothLocus_eq_univ]
      trivial
    exact this
  have hnot := (Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt
    (R := ℚ) (S := TauCeti.NodeAlgebra ℚ 0) (n := 1) q).mp
  apply hnot _ hsmAt
  rw [TauCeti.NodeAlgebra.fittingIdeal_differential_one, ← TauCeti.NodeAlgebra.jacobianIdeal_def,
    ← TauCeti.NodeAlgebra.ker_origin]

/-- The torsion quotient `ℤ ⧸ (2)` is not syntomic over `ℤ`, as it fails to be flat over `ℤ`. -/
theorem not_isSyntomic_int_quotient_span_two :
    ¬ IsSyntomic ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro h
  have : Module.Flat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := h.flat
  have h2 : IsSMulRegular ℤ (2 : ℤ) := fun a b hab ↦ by
    change (2 : ℤ) * a = (2 : ℤ) * b at hab
    omega
  have hreg : IsSMulRegular (ℤ ⧸ Ideal.span {(2 : ℤ)})
      (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2) := h2.of_flat
  have h0 : algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self 2
  have hzero : (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2) * (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) =
      (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2) * (0 : ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
    rw [h0, zero_mul, zero_mul]
  have h10 : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := hreg hzero
  have hnotunit : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hnotunit)
  exact one_ne_zero h10

end Witnesses

end Algebra
