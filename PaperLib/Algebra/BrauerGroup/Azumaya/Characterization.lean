module

public import PaperLib.Algebra.BrauerGroup.Azumaya
public import PaperLib.RingTheory.Azumaya.Separable
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

import PaperLib.Algebra.Quaternion.Frobenius
import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Auslander–Goldman Characterization and Faithfully Flat Descent for Azumaya Algebras

This module proves the Auslander–Goldman characterization theorem and faithfully flat descent for
Azumaya algebras (`IsAzumaya`) over an arbitrary commutative ring `R`, together with arithmetic
localization witnesses over `ℤ` and `Localization.Away (2 : ℤ)` showing sharpness of faithfulness.

Every Azumaya `R`-algebra `A` admits an enveloping separability idempotent obtained by lifting a
unit-retracting endomorphism `x ↦ φ x • 1` along `AlgHom.mulLeftRight R A`, yielding an
`Algebra.IsAssociativeSeparable R A` instance. Conversely, when `A` is faithful, central, and
associative separable over `R`, Casimir center retractions and maximal two-sided quotients force
the `(A ⊗[R] Aᵐᵒᵖ)`-trace ideal of `A` to equal `⊤`, producing dual projective coordinates over `R`
and an explicit two-sided inverse to `AlgHom.mulLeftRight R A`. Combining this with prime and
maximal residue-fiber criteria yields `PaperLib.IsAzumaya.auslanderGoldman_tfae`, faithfully flat
descent (`PaperLib.isAzumaya_baseChange_iff_of_faithfullyFlat`), and non-descent along
`ℤ → Localization.Away 2`.

## Main results

* `PaperLib.IsAzumaya.exists_isEnvelopingSeparabilityIdempotent`,
  `PaperLib.IsAzumaya.instIsAssociativeSeparable`: every Azumaya `R`-algebra is associative
  separable over `R`.
* `PaperLib.IsAzumaya.of_isCentral_of_isAssociativeSeparable`,
  `PaperLib.IsAzumaya.of_bijective_ofId_center_of_isAssociativeSeparable`,
  `PaperLib.isAzumaya_iff_isCentral_and_isAssociativeSeparable`,
  `PaperLib.isAzumaya_iff_bijective_ofId_center_and_isAssociativeSeparable`: separability and
  center characterizations of Azumaya `R`-algebras.
* `PaperLib.IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_field`,
  `PaperLib.IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_isMaximal`,
  `PaperLib.IsAzumaya.isCentral_and_isSimpleRing_residueField_of_primeSpectrum`,
  `PaperLib.IsAzumaya.of_forall_isMaximal_baseChange`,
  `PaperLib.isAzumaya_iff_forall_isMaximal_baseChange`,
  `PaperLib.IsAzumaya.of_forall_primeSpectrum_residueField`,
  `PaperLib.isAzumaya_iff_forall_primeSpectrum_residueField`,
  `PaperLib.IsAzumaya.auslanderGoldman_tfae`: maximal/prime residue-fiber characterizations and the
  four-way Auslander–Goldman `List.TFAE`.
* `PaperLib.IsAzumaya.of_faithfullyFlat_baseChange`,
  `PaperLib.isAzumaya_baseChange_iff_of_faithfullyFlat`: faithfully flat descent and base-change
  equivalence for Azumaya algebras.
* `PaperLib.QuaternionAlgebra.isAzumaya_localizationAway_two`,
  `PaperLib.Module.not_faithfullyFlat_int_localizationAway_two`,
  `PaperLib.QuaternionAlgebra.isAzumaya_baseChange_localizationAway_two`,
  `PaperLib.QuaternionAlgebra.localizationAway_two_descent_sharpness`: arithmetic witnesses over
  `ℤ[1/2]`.

## References

* M. Auslander and O. Goldman, *The Brauer group of a commutative ring*, Trans. Amer. Math. Soc.
  97 (1960), 367–409, DOI `10.1090/s0002-9947-1960-0121392-6`.
* G. J. Janusz, *Separable algebras over commutative rings*, Trans. Amer. Math. Soc. 122 (1966),
  461–479, DOI `10.1090/s0002-9947-1966-0210699-5`.
* M. Artin, *On Azumaya algebras and finite dimensional representations of rings*, J. Algebra 11
  (1969), 532–563, DOI `10.1016/0021-8693(69)90091-x`.
* F. DeMeyer and E. Ingraham, *Separable Algebras Over Commutative Rings*, Springer-Verlag,
  Berlin, 1971, DOI `10.1007/bfb0061226`.
* M.-A. Knus and M. Ojanguren, *Théorie de la Descente et Algèbres d'Azumaya*, Springer-Verlag,
  Berlin, 1974, DOI `10.1007/bfb0057799`.
* T. Ford, *Separable Algebras*, Grad. Stud. Math. 183, Amer. Math. Soc., Providence, RI, 2017,
  DOI `10.1090/gsm/183`.

## Tags

Azumaya algebra, Auslander-Goldman characterization, separable algebra, faithfully flat descent,
Brauer group
-/

public section

open scoped TensorProduct Quaternion
open MulOpposite

namespace PaperLib

/-! ### 1. Associative separability of Azumaya algebras -/

namespace IsAzumaya

section AssociativeSeparable

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A]

/-- Every Azumaya `R`-algebra `A` admits an enveloping separability idempotent `e : A ⊗[R] Aᵐᵒᵖ`,
constructed as the preimage under `AlgHom.mulLeftRight R A` of `(Algebra.linearMap R A).comp φ` for
a unit-retracting `R`-linear form `φ : A →ₗ[R] R` with `φ 1 = 1`. -/
theorem exists_isEnvelopingSeparabilityIdempotent :
    ∃ e : A ⊗[R] Aᵐᵒᵖ, Algebra.IsEnvelopingSeparabilityIdempotent R e := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
  let T : Module.End R A := (Algebra.linearMap R A).comp φ
  obtain ⟨e, he⟩ := (IsAzumaya.bij (R := R) (A := A)).surjective T
  refine ⟨e, (Algebra.isEnvelopingSeparabilityIdempotent_iff R e).mpr ⟨?_, fun a ↦ ?_⟩⟩
  · rw [Algebra.mulOpLinear_eq_mulLeftRight_one, he]; simp [T, hφ]
  · refine (IsAzumaya.bij (R := R) (A := A)).injective (LinearMap.ext fun x ↦ ?_)
    simp only [map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_one, mul_one,
      one_mul, unop_op, he, T, LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply]
    exact (Algebra.commutes (φ x) a).symm

/-- Every Azumaya algebra `A` over a commutative ring `R` is associative separable over `R`
(`Algebra.IsAssociativeSeparable R A`). -/
instance instIsAssociativeSeparable : Algebra.IsAssociativeSeparable R A :=
  ⟨exists_isEnvelopingSeparabilityIdempotent R A⟩

end AssociativeSeparable

/-! ### 2. Converse: central faithful associative separable algebras are Azumaya -/

section ConverseFromSeparable

private def quotientMkAlgHom (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (M : TwoSidedIdeal A) : A →ₐ[R] A ⧸ M :=
  AlgHom.mk' (TwoSidedIdeal.Quotient.mkRingHom M) fun r a ↦ by
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, Algebra.smul_def, map_mul,
      ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk,
      ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
    exact (Algebra.smul_def r (Ideal.Quotient.mk M.asIdeal a)).symm

private lemma quotientMkAlgHom_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (M : TwoSidedIdeal A) (a : A) : quotientMkAlgHom R M a = TwoSidedIdeal.Quotient.mk M a :=
  congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom M) a

private lemma quotientMkAlgHom_surjective (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (M : TwoSidedIdeal A) : Function.Surjective (quotientMkAlgHom R M) := fun y ↦ by
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective M y
  exact ⟨a, quotientMkAlgHom_apply M a⟩

private noncomputable def casimirScalar (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A] :
    A →ₗ[R] R :=
  (TauCeti.centerAlgEquivOfIsCentral R A).toLinearMap.comp
    ((Algebra.centerRetraction R A).restrictScalars R)

private lemma algebraMap_casimirScalar {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A] (y : A) :
    algebraMap R A (casimirScalar R A y) =
      AlgHom.mulLeftRight R A (Algebra.envelopingSeparabilityIdempotent R A) y := by
  simp [casimirScalar]

private noncomputable def tracePsi {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsAssociativeSeparable R A] (z : A ⊗[R] Aᵐᵒᵖ) :
    TauCeti.Bimodule (AlgHom.id R A) →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ :=
  TauCeti.Bimodule.lift (AlgHom.id R A) (Algebra.envelopingSeparabilityIdempotent R A * z)
    fun b ↦ by
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
        Algebra.tmul_one_mul_envelopingSeparabilityIdempotent R A b, AlgHom.id_apply]

private lemma tracePsi_apply_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsAssociativeSeparable R A] (z : A ⊗[R] Aᵐᵒᵖ) (x y : A) :
    tracePsi z (TauCeti.Bimodule.of (AlgHom.id R A) (x * y)) =
      (x ⊗ₜ[R] op y) * Algebra.envelopingSeparabilityIdempotent R A * z := by
  have h1 : TauCeti.Bimodule.of (AlgHom.id R A) (x * y) =
      (x ⊗ₜ[R] op y : A ⊗[R] Aᵐᵒᵖ) • TauCeti.Bimodule.of (AlgHom.id R A) 1 := by
    rw [TauCeti.Bimodule.smul_of, AlgHom.id_apply, mul_one, unop_op]
  rw [h1, LinearMap.map_smul, tracePsi, TauCeti.Bimodule.lift_of_one, smul_eq_mul, mul_assoc]

private lemma mem_traceIdeal_enveloping_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsAssociativeSeparable R A] (w z : A ⊗[R] Aᵐᵒᵖ) :
    w * Algebra.envelopingSeparabilityIdempotent R A * z ∈
      Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)) := by
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    rw [← op_unop y, ← tracePsi_apply_mul z x y.unop]
    exact Module.apply_mem_traceIdeal (tracePsi z) _
  | add w₁ w₂ hw₁ hw₂ => rw [add_mul, add_mul]; exact add_mem hw₁ hw₂

private noncomputable def rightEnvelopingIdeal (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    TwoSidedIdeal A :=
  let J := Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A))
  TwoSidedIdeal.mk' {c : A | ((1 : A) ⊗ₜ[R] op c : A ⊗[R] Aᵐᵒᵖ) ∈ J} (by simp)
    (fun {x y} hx hy ↦ by change _ ∈ J; rw [op_add, TensorProduct.tmul_add]; exact J.add_mem hx hy)
    (fun {x} hx ↦ by change _ ∈ J; rw [op_neg, TensorProduct.tmul_neg]; exact J.neg_mem hx)
    (fun {a x} hx ↦ by
      change ((1 : A) ⊗ₜ[R] op (a * x)) ∈ J
      rw [show ((1 : A) ⊗ₜ[R] op (a * x) : A ⊗[R] Aᵐᵒᵖ) = (1 ⊗ₜ op x) * (1 ⊗ₜ op a) by simp]
      exact Ideal.IsTwoSided.mul_mem_of_left _ hx)
    (fun {x a} hx ↦ by
      change ((1 : A) ⊗ₜ[R] op (x * a)) ∈ J
      rw [show ((1 : A) ⊗ₜ[R] op (x * a) : A ⊗[R] Aᵐᵒᵖ) = (1 ⊗ₜ op a) * (1 ⊗ₜ op x) by simp]
      exact J.mul_mem_left _ hx)

private lemma mem_rightEnvelopingIdeal_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {c : A} :
    c ∈ rightEnvelopingIdeal R A ↔
      ((1 : A) ⊗ₜ[R] op c : A ⊗[R] Aᵐᵒᵖ) ∈
        Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)) := by
  rw [rightEnvelopingIdeal]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c

private lemma casimir_combo_mem_rightEnvelopingIdeal {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A]
    {s : Finset (A × Aᵐᵒᵖ)}
    (hs : Algebra.envelopingSeparabilityIdempotent R A = ∑ p ∈ s, p.1 ⊗ₜ[R] p.2) (x q : A) :
    ∑ p ∈ s, casimirScalar R A (x * p.1 * q) • p.2.unop ∈ rightEnvelopingIdeal R A := by
  rw [mem_rightEnvelopingIdeal_iff]
  let J := Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A))
  have hmem : ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) *
      Algebra.envelopingSeparabilityIdempotent R A * ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) ∈ J :=
    Submodule.sum_mem J fun u _ ↦ mem_traceIdeal_enveloping_mul _ _
  have hterm (a : A) (b : Aᵐᵒᵖ) :
      ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (a ⊗ₜ[R] b) *
          ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) =
        (1 : A) ⊗ₜ[R] op (casimirScalar R A (x * a * q) • b.unop) := by
    have hcas : ∑ u ∈ s, u.1 * (x * a * q) * u.2.unop =
        algebraMap R A (casimirScalar R A (x * a * q)) := by
      rw [algebraMap_casimirScalar, hs, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_assoc]
    calc ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (a ⊗ₜ[R] b) * ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ))
        = ∑ u ∈ s, (u.1 * (x * a * q) * u.2.unop) ⊗ₜ[R] b :=
          Finset.sum_congr rfl fun u _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      _ = algebraMap R A (casimirScalar R A (x * a * q)) ⊗ₜ[R] b := by
          rw [← TensorProduct.sum_tmul, hcas]
      _ = (1 : A) ⊗ₜ[R] op (casimirScalar R A (x * a * q) • b.unop) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, op_smul, op_unop]
  have hlhs : ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) *
        Algebra.envelopingSeparabilityIdempotent R A * ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) =
      ∑ p ∈ s, ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * (p.1 ⊗ₜ[R] p.2) *
        ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) := by
    conv_lhs => arg 2; ext u; rw [hs, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hop := map_sum (opLinearEquiv R).toLinearMap
    (fun p : A × Aᵐᵒᵖ ↦ casimirScalar R A (x * p.1 * q) • p.2.unop) s
  have heq : ∑ u ∈ s, ((u.1 * x) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) *
        Algebra.envelopingSeparabilityIdempotent R A * ((q * u.2.unop) ⊗ₜ[R] (1 : Aᵐᵒᵖ)) =
      (1 : A) ⊗ₜ[R] op (∑ p ∈ s, casimirScalar R A (x * p.1 * q) • p.2.unop) := by
    rw [hlhs, show op _ = _ from hop, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2
  rwa [← heq]

private lemma simple_quotient_contradiction {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A]
    (M : TwoSidedIdeal A) [IsSimpleRing (A ⧸ M)] (hLM : rightEnvelopingIdeal R A ≤ M) :
    False := by
  let ρ : A →ₐ[R] A ⧸ M := quotientMkAlgHom R M
  have hρ_surj : Function.Surjective ρ := quotientMkAlgHom_surjective R M
  let _ : Field (Subring.center (A ⧸ M)) := (IsSimpleRing.isField_center (A ⧸ M)).toField
  obtain ⟨s, hs⟩ := (Algebra.envelopingSeparabilityIdempotent R A).exists_finset
  let F : A ⊗[R] Aᵐᵒᵖ →ₐ[R] (A ⧸ M) ⊗[R] (A ⧸ M)ᵐᵒᵖ := Algebra.TensorProduct.map ρ ρ.op
  let eS : (A ⧸ M) ⊗[R] (A ⧸ M)ᵐᵒᵖ := F (Algebra.envelopingSeparabilityIdempotent R A)
  have heA := (Algebra.isEnvelopingSeparabilityIdempotent_iff R
    (Algebra.envelopingSeparabilityIdempotent R A)).mp
    (Algebra.isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A)
  have heS : Algebra.IsEnvelopingSeparabilityIdempotent R eS := by
    rw [Algebra.isEnvelopingSeparabilityIdempotent_iff]
    refine ⟨?_, fun y ↦ ?_⟩
    · have hmul (z : A ⊗[R] Aᵐᵒᵖ) : Algebra.mulOpLinear R (A ⧸ M) (F z) =
          ρ (Algebra.mulOpLinear R A z) := by
        induction z using TensorProduct.inductionOn with
        | tmul a b => simp [F]
        | add u v hu hv => simp [hu, hv]
      rw [hmul, heA.1, map_one]
    · obtain ⟨a, rfl⟩ := hρ_surj y
      rw [show (ρ a ⊗ₜ[R] (1 : (A ⧸ M)ᵐᵒᵖ)) = F (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) by simp [F],
        show ((1 : A ⧸ M) ⊗ₜ[R] op (ρ a)) = F ((1 : A) ⊗ₜ[R] op a) by simp [F],
        ← map_mul, ← map_mul, heA.2 a]
  let πS : (A ⧸ M) →ₗ[Subring.center (A ⧸ M)] Subring.center (A ⧸ M) :=
    { toFun := fun x ↦ ⟨(heS.centerRetraction x).1,
        Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (heS.centerRetraction x).2)⟩
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (heS.centerRetraction.map_add x y))
      map_smul' := fun z x ↦ Subtype.ext <| by
        have hz : z.1 ∈ Subalgebra.center R (A ⧸ M) :=
          Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp z.2)
        simpa [RingHom.id_apply, Subring.smul_def] using Algebra.mulLeftRight_center_mul eS hz x }
  have hπS_one : πS 1 = 1 := Subtype.ext (congrArg Subtype.val (heS.centerRetraction_coe 1))
  have hπS_rho (y : A) : (πS (ρ y) : A ⧸ M) = ρ (algebraMap R A (casimirScalar R A y)) := by
    change (heS.centerRetraction (ρ y) : A ⧸ M) = _
    rw [Algebra.IsEnvelopingSeparabilityIdempotent.coe_centerRetraction_apply,
      algebraMap_casimirScalar]
    change AlgHom.mulLeftRight R (A ⧸ M)
        (F (Algebra.envelopingSeparabilityIdempotent R A)) (ρ y) =
      ρ (AlgHom.mulLeftRight R A (Algebra.envelopingSeparabilityIdempotent R A) y)
    rw [hs, map_sum, map_sum, map_sum, LinearMap.coe_sum, LinearMap.coe_sum,
      Finset.sum_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [F]
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent (Subring.center (A ⧸ M))
    ((fun p : A × Aᵐᵒᵖ ↦ ρ p.2.unop) '' (s : Set (A × Aᵐᵒᵖ)))
  let _ : Fintype B := ((s.finite_toSet.image _).subset hBsub).fintype
  let bBasis := Module.Basis.span hBli
  have hmem_span (p : A × Aᵐᵒᵖ) (hp : p ∈ s) : ρ p.2.unop ∈ Submodule.span (Subring.center (A ⧸ M))
      (Set.range (Subtype.val : B → A ⧸ M)) := by
    rw [Subtype.range_coe, hBspan]; exact Submodule.subset_span ⟨p, hp, rfl⟩
  let coord (p : A × Aᵐᵒᵖ) (hp : p ∈ s) (j : B) : Subring.center (A ⧸ M) :=
    bBasis.repr ⟨ρ p.2.unop, hmem_span p hp⟩ j
  have hexp (p : A × Aᵐᵒᵖ) (hp : p ∈ s) : ρ p.2.unop = ∑ j : B, coord p hp j • (j : A ⧸ M) := by
    simpa [coord, bBasis, Module.Basis.span_apply] using
      (congrArg Subtype.val (bBasis.sum_repr ⟨ρ p.2.unop, hmem_span p hp⟩)).symm
  let α : B → A ⧸ M := fun j ↦ ∑ p ∈ s.attach, coord p.1 p.2 j • ρ p.1.1
  have hsum_one : ∑ j : B, α j * (j : A ⧸ M) = 1 := by
    have hmul1 : ∑ p ∈ s, ρ p.1 * ρ p.2.unop = 1 := by
      have hm := congrArg (Algebra.mulOpLinear R (A ⧸ M)) (congrArg F hs)
      rw [show F (Algebra.envelopingSeparabilityIdempotent R A) = eS from rfl,
        ((Algebra.isEnvelopingSeparabilityIdempotent_iff R eS).mp heS).1] at hm
      simpa [F, map_sum] using hm.symm
    calc ∑ j : B, α j * (j : A ⧸ M)
        = ∑ j : B, ∑ p ∈ s.attach, (coord p.1 p.2 j • ρ p.1.1) * (j : A ⧸ M) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [α, Finset.sum_mul]
      _ = ∑ p ∈ s.attach, ∑ j : B, ρ p.1.1 * (coord p.1 p.2 j • (j : A ⧸ M)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = ∑ p ∈ s.attach, ρ p.1.1 * ρ p.1.2.unop :=
          Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum, ← hexp p.1 p.2]
      _ = 1 := (Finset.sum_attach s (fun p : A × Aᵐᵒᵖ ↦ ρ p.1 * ρ p.2.unop)).trans hmul1
  have hvanish (j : B) (u v : A ⧸ M) : πS (u * α j * v) = 0 := by
    obtain ⟨x, rfl⟩ := hρ_surj u
    obtain ⟨q, rfl⟩ := hρ_surj v
    have hcalc : ∑ i : B, πS (ρ x * α i * ρ q) • (i : A ⧸ M) =
        ρ (∑ p ∈ s, casimirScalar R A (x * p.1 * q) • p.2.unop) := by
      calc ∑ i : B, πS (ρ x * α i * ρ q) • (i : A ⧸ M)
          = ∑ i : B, (∑ p ∈ s.attach, coord p.1 p.2 i * πS (ρ (x * p.1.1 * q))) • (i : A ⧸ M) :=
            Finset.sum_congr rfl fun i _ ↦ congrArg (· • (i : A ⧸ M)) <| by
              have hprod : ρ x * α i * ρ q =
                  ∑ p ∈ s.attach, coord p.1 p.2 i • ρ (x * p.1.1 * q) := by
                simp only [α, Finset.mul_sum, Finset.sum_mul,
                  Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
                exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, map_mul]
              rw [hprod, map_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
        _ = ∑ p ∈ s.attach, ∑ i : B,
              (πS (ρ (x * p.1.1 * q)) * coord p.1 p.2 i) • (i : A ⧸ M) := by
            simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
        _ = ∑ p ∈ s.attach, (πS (ρ (x * p.1.1 * q)) : A ⧸ M) * ρ p.1.2.unop :=
            Finset.sum_congr rfl fun p _ ↦ by simp_rw [mul_smul, ← Finset.smul_sum, ← hexp]; rfl
        _ = ∑ p ∈ s, (πS (ρ (x * p.1 * q)) : A ⧸ M) * ρ p.2.unop :=
            Finset.sum_attach s (fun p : A × Aᵐᵒᵖ ↦ (πS (ρ (x * p.1 * q)) : A ⧸ M) * ρ p.2.unop)
        _ = ρ (∑ p ∈ s, casimirScalar R A (x * p.1 * q) • p.2.unop) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [hπS_rho, Algebra.smul_def, map_mul ρ]
    have hlin_comb : ∑ i : B, πS (ρ x * α i * ρ q) • (i : A ⧸ M) = 0 := by
      rw [hcalc, quotientMkAlgHom_apply]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        (hLM (casimir_combo_mem_rightEnvelopingIdeal hs x q))
    exact Fintype.linearIndependent_iff.mp hBli (fun i ↦ πS (ρ x * α i * ρ q)) hlin_comb j
  have hα_zero (j : B) : α j = 0 := by
    by_contra hj
    let Ij : TwoSidedIdeal (A ⧸ M) := TwoSidedIdeal.span {α j}
    have hIj_top : Ij = ⊤ := (eq_bot_or_eq_top Ij).resolve_left fun hbot ↦
      hj ((TwoSidedIdeal.mem_bot (A ⧸ M)).mp (hbot ▸ TwoSidedIdeal.subset_span rfl))
    have hker : Ij ≤ TwoSidedIdeal.mk' {w : A ⧸ M | ∀ u v : A ⧸ M, πS (u * w * v) = 0} (by simp)
        (fun {w₁ w₂} hw₁ hw₂ u v ↦ by simp [mul_add, add_mul, hw₁ u v, hw₂ u v])
        (fun {w} hw u v ↦ by simp [hw u v])
        (fun {c w} hw u v ↦ by simpa [mul_assoc] using hw (u * c) v)
        (fun {w c} hw u v ↦ by simpa [mul_assoc] using hw u (c * v)) := by
      rw [TwoSidedIdeal.span_le]; rintro w rfl
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (α j)).mpr (hvanish j)
    have h1mem := hker (hIj_top ▸ TwoSidedIdeal.mem_top (A ⧸ M) : (1 : A ⧸ M) ∈ Ij)
    have hπ1 : πS (1 * 1 * 1) = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (1 : A ⧸ M)).mp h1mem 1 1
    rw [mul_one, mul_one, hπS_one] at hπ1
    exact one_ne_zero hπ1
  exact one_ne_zero <| hsum_one.symm.trans <|
    Finset.sum_eq_zero fun j _ ↦ by rw [hα_zero j, zero_mul]

private lemma traceIdeal_enveloping_eq_top (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A] :
    Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)) = ⊤ := by
  suffices hL : rightEnvelopingIdeal R A = ⊤ by
    rw [Ideal.eq_top_iff_one, Algebra.TensorProduct.one_def, ← op_one,
      ← mem_rightEnvelopingIdeal_iff, hL]
    exact TwoSidedIdeal.mem_top A
  by_contra hne
  obtain ⟨M, hM, hLM⟩ := TwoSidedIdeal.exists_le_isMaximal hne
  have _ : IsSimpleRing (A ⧸ M) := TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hM
  exact simple_quotient_contradiction M hLM

private lemma of_traceIdeal_enveloping_eq_top {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A]
    (htop : Module.traceIdeal (A ⊗[R] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R A)) = ⊤) :
    IsAzumaya R A := by
  obtain ⟨n, Ψ, m, hsum⟩ := Module.mem_traceIdeal_iff.mp
    (htop ▸ Submodule.mem_top : (1 : A ⊗[R] Aᵐᵒᵖ) ∈ _)
  let p : Fin n → A := fun i ↦ (TauCeti.Bimodule.of (AlgHom.id R A)).symm (m i)
  have hp (i : Fin n) : m i = TauCeti.Bimodule.of (AlgHom.id R A) (p i) :=
    ((TauCeti.Bimodule.of (AlgHom.id R A)).apply_symm_apply (m i)).symm
  have hΨ_mul (i : Fin n) (u y v : A) :
      Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) (u * y * v)) =
        (u ⊗ₜ[R] op v) * Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) y) := by
    have hsmul : TauCeti.Bimodule.of (AlgHom.id R A) (u * y * v) =
        (u ⊗ₜ[R] op v : A ⊗[R] Aᵐᵒᵖ) • TauCeti.Bimodule.of (AlgHom.id R A) y := by
      rw [TauCeti.Bimodule.smul_of, AlgHom.id_apply, unop_op]
    rw [hsmul, LinearMap.map_smul, smul_eq_mul]
  have hcenter (i : Fin n) (x : A) :
      AlgHom.mulLeftRight R A (Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) 1)) x ∈
        Subalgebra.center R A := by
    rw [Subalgebra.mem_center_iff]; intro a
    have hL := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R A) (hΨ_mul i a 1 1)) x
    have hR := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R A) (hΨ_mul i 1 1 a)) x
    simp only [mul_one, one_mul, map_mul, mul_apply_eq_comp,
      AlgHom.mulLeftRight_apply, unop_op] at hL hR
    exact hL.symm.trans hR
  let cMap (i : Fin n) : A →ₗ[R] Subalgebra.center R A :=
    { toFun := fun x ↦
        ⟨AlgHom.mulLeftRight R A (Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) 1)) x, hcenter i x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁ x₂)
      map_smul' := fun r x ↦ Subtype.ext (LinearMap.map_smul _ r x) }
  let ξ (i : Fin n) : A →ₗ[R] R :=
    (TauCeti.centerAlgEquivOfIsCentral R A).toLinearMap.comp (cMap i)
  have hξ_spec (i : Fin n) (x y : A) :
      AlgHom.mulLeftRight R A (Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) y)) x = ξ i x • y := by
    have h1y := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R A) (hΨ_mul i y 1 1)) x
    simp only [mul_one, map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_op] at h1y
    have hcx : algebraMap R A (ξ i x) =
        AlgHom.mulLeftRight R A (Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) 1)) x :=
      TauCeti.algebraMap_centerAlgEquivOfIsCentral R A (cMap i x)
    rw [h1y, ← hcx, ← Algebra.commutes, ← Algebra.smul_def]
  have hdual_sum (x : A) : ∑ i : Fin n, ξ i x • p i = x := by
    have heval := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R A) hsum) x
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_one, one_apply_eq_self] at heval
    calc ∑ i : Fin n, ξ i x • p i
        = ∑ i : Fin n, AlgHom.mulLeftRight R A (Ψ i (m i)) x :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hp i, hξ_spec i x (p i)]
      _ = x := heval
  let toFree : A →ₗ[R] (Fin n → R) := LinearMap.pi ξ
  let fromFree : (Fin n → R) →ₗ[R] A := ∑ i : Fin n, (LinearMap.proj i).smulRight (p i)
  have hsplit : fromFree.comp toFree = LinearMap.id :=
    LinearMap.ext fun x ↦ by simpa [fromFree, toFree] using hdual_sum x
  let _ : Module.Projective R A := Module.Projective.of_split toFree fromFree hsplit
  let _ : Module.Finite R A :=
    Module.Finite.of_surjective fromFree (LinearMap.surjective_of_comp_eq_id toFree fromFree hsplit)
  let Ω : Module.End R A → A ⊗[R] Aᵐᵒᵖ := fun f ↦
    ∑ i : Fin n, Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) (f (p i)))
  have hright : Function.RightInverse Ω (AlgHom.mulLeftRight R A) := fun f ↦
    LinearMap.ext fun x ↦ by
      simp only [Ω, map_sum, LinearMap.coe_sum, Finset.sum_apply, hξ_spec]
      calc ∑ i : Fin n, ξ i x • f (p i) = f (∑ i : Fin n, ξ i x • p i) := by simp [map_sum]
        _ = f x := by rw [hdual_sum x]
  have hleft : Function.LeftInverse Ω (AlgHom.mulLeftRight R A) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Ω, AlgHom.mulLeftRight_apply]
      calc ∑ i : Fin n, Ψ i (TauCeti.Bimodule.of (AlgHom.id R A) (a * p i * b.unop))
          = (a ⊗ₜ[R] b) * ∑ i : Fin n, Ψ i (m i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hΨ_mul i a (p i) b.unop, op_unop, hp i]
        _ = a ⊗ₜ[R] b := by rw [hsum, mul_one]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [Ω, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at hw₁ hw₂ ⊢
      rw [hw₁, hw₂]
  exact { bij := Function.bijective_iff_has_inverse.mpr ⟨Ω, hleft, hright⟩ }

/-- **Auslander–Goldman Converse**: every associative unital `R`-algebra `A` that is faithful,
central, and associative separable over `R` is an Azumaya `R`-algebra. -/
theorem of_isCentral_of_isAssociativeSeparable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsCentral R A] [Algebra.IsAssociativeSeparable R A] :
    IsAzumaya R A :=
  of_traceIdeal_enveloping_eq_top (traceIdeal_enveloping_eq_top R A)

end ConverseFromSeparable

end IsAzumaya

/-! ### 3. Bijective center map, residue fibers, and Auslander–Goldman `TFAE` -/

section CenterBijectivity

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- For a commutative ring `R` and an associative unital `R`-algebra `A`, the structural
homomorphism `Algebra.ofId R (Subalgebra.center R A) : R →ₐ[R] Subalgebra.center R A` is bijective
if and only if `A` is faithful (`FaithfulSMul R A`) and central (`Algebra.IsCentral R A`) over
`R`. -/
theorem bijective_ofId_center_iff_faithfulSMul_and_isCentral :
    Function.Bijective (Algebra.ofId R (Subalgebra.center R A)) ↔
      FaithfulSMul R A ∧ Algebra.IsCentral R A := by
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨?_, ⟨fun z hz ↦ ?_⟩⟩, fun ⟨_, hC⟩ ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · exact (faithfulSMul_iff_algebraMap_injective R A).mpr fun r₁ r₂ hr ↦ hinj (Subtype.ext hr)
  · obtain ⟨r, hr⟩ := hsurj ⟨z, hz⟩
    exact Algebra.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩
  · exact fun _ _ hr ↦ FaithfulSMul.algebraMap_injective R A (congrArg Subtype.val hr)
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hC.out z.2)
    exact ⟨r, Subtype.ext hr⟩

namespace IsAzumaya

/-- If the structural map `R → Subalgebra.center R A` is bijective and `A` is associative separable
over `R`, then `A` is an Azumaya `R`-algebra. -/
theorem of_bijective_ofId_center_of_isAssociativeSeparable
    (hbij : Function.Bijective (Algebra.ofId R (Subalgebra.center R A)))
    [Algebra.IsAssociativeSeparable R A] :
    IsAzumaya R A := by
  obtain ⟨_, _⟩ := (bijective_ofId_center_iff_faithfulSMul_and_isCentral R A).mp hbij
  exact of_isCentral_of_isAssociativeSeparable R A

end IsAzumaya

/-- **Auslander–Goldman separability characterization**: an associative unital `R`-algebra `A` is
an Azumaya `R`-algebra if and only if `A` is central, faithful, and associative separable over
`R`. -/
theorem isAzumaya_iff_isCentral_and_isAssociativeSeparable :
    IsAzumaya R A ↔
      Algebra.IsCentral R A ∧ FaithfulSMul R A ∧ Algebra.IsAssociativeSeparable R A :=
  ⟨fun _ ↦ ⟨IsAzumaya.isCentral R A, inferInstance, inferInstance⟩,
    fun ⟨_, _, _⟩ ↦ IsAzumaya.of_isCentral_of_isAssociativeSeparable R A⟩

/-- **Auslander–Goldman bijective-center characterization**: an associative unital `R`-algebra `A`
is an Azumaya `R`-algebra if and only if the structural map `R → Subalgebra.center R A` is
bijective and `A` is associative separable over `R`. -/
theorem isAzumaya_iff_bijective_ofId_center_and_isAssociativeSeparable :
    IsAzumaya R A ↔
      Function.Bijective (Algebra.ofId R (Subalgebra.center R A)) ∧
        Algebra.IsAssociativeSeparable R A := by
  rw [bijective_ofId_center_iff_faithfulSMul_and_isCentral,
    isAzumaya_iff_isCentral_and_isAssociativeSeparable]
  tauto

end CenterBijectivity

namespace IsAzumaya

section FiberCriteria

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma bijective_lTensor_mulLeftRight_iff (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R A] [Module.Projective R A] :
    Function.Bijective ((AlgHom.mulLeftRight R A).toLinearMap.lTensor S) ↔
      Function.Bijective (AlgHom.mulLeftRight S (S ⊗[R] A)) := by
  let srcEquiv : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr (.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
        (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A))
  let endEquiv : S ⊗[R] Module.End R A ≃ₐ[S] Module.End S (S ⊗[R] A) :=
    LinearMap.baseChangeEndAlgEquiv R S A
  have hcomm : (AlgHom.mulLeftRight S (S ⊗[R] A)).toLinearMap.restrictScalars R ∘ₗ
        srcEquiv.toLinearMap.restrictScalars R =
      endEquiv.toLinearMap.restrictScalars R ∘ₗ
        (AlgHom.mulLeftRight R A).toLinearMap.lTensor S := by
    refine TensorProduct.ext' fun s w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b =>
      refine LinearMap.ext fun u ↦ ?_
      induction u using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t x => simp [srcEquiv, endEquiv, TensorProduct.smul_tmul']
  have hcoe : ⇑(AlgHom.mulLeftRight S (S ⊗[R] A)) ∘ ⇑srcEquiv =
      ⇑endEquiv ∘ ⇑((AlgHom.mulLeftRight R A).toLinearMap.lTensor S) :=
    congrArg DFunLike.coe hcomm
  rw [← Function.Bijective.of_comp_iff _ srcEquiv.bijective, hcoe,
    Function.Bijective.of_comp_iff' endEquiv.bijective]

private noncomputable def maxQuotientToResidueAlgEquiv (𝔪 : Ideal R) [𝔪.IsMaximal] :
    (R ⧸ 𝔪) ≃ₐ[R] 𝔪.ResidueField :=
  AlgEquiv.ofBijective
    { toRingHom := algebraMap (R ⧸ 𝔪) 𝔪.ResidueField
      commutes' := fun r ↦ (Ideal.algebraMap_quotient_residueField_mk 𝔪 r).symm }
    (Ideal.bijective_algebraMap_quotient_residueField 𝔪)

private noncomputable def maxFiberToResidueFiberAlgEquiv (𝔪 : Ideal R) [𝔪.IsMaximal] :
    ((R ⧸ 𝔪) ⊗[R] A) ≃ₐ[R ⧸ 𝔪] 𝔪.ResidueField ⊗[R] A :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr (maxQuotientToResidueAlgEquiv 𝔪)
    (AlgEquiv.refl : A ≃ₐ[R] A)).toRingEquiv) fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl

private lemma isSimpleRing_of_ringEquiv {B C : Type*} [Ring B] [Ring C] [IsSimpleRing B]
    (e : B ≃+* C) : IsSimpleRing C := by
  have hleft (I : TwoSidedIdeal B) : (I.map e).comap e = I := by
    rw [TwoSidedIdeal.comap_map_of_surjective e e.surjective,
      (TwoSidedIdeal.ker_eq_bot e).mpr e.injective, sup_bot_eq]
  let o : TwoSidedIdeal B ≃o TwoSidedIdeal C :=
    { toFun := fun I ↦ I.map e
      invFun := fun J ↦ J.comap e
      left_inv := hleft
      right_inv := TwoSidedIdeal.map_comap_of_surjective e e.surjective
      map_rel_iff' := fun {I₁ I₂} ↦
        ⟨fun h ↦ hleft I₁ ▸ hleft I₂ ▸ TwoSidedIdeal.comap_le_comap e h,
          TwoSidedIdeal.map_mono e⟩ }
  exact ⟨o.symm.isSimpleOrder⟩

private lemma isCentral_and_isSimpleRing_maxFiber_of_primeFiber
    (hprime : ∀ p : PrimeSpectrum R,
      Algebra.IsCentral p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) ∧
        IsSimpleRing (p.asIdeal.ResidueField ⊗[R] A))
    (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] :
    Algebra.IsCentral (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) ∧ IsSimpleRing ((R ⧸ 𝔪) ⊗[R] A) := by
  obtain ⟨hCp, _⟩ := hprime ⟨𝔪, h𝔪.isPrime⟩
  let e : ((R ⧸ 𝔪) ⊗[R] A) ≃ₐ[R ⧸ 𝔪] 𝔪.ResidueField ⊗[R] A := maxFiberToResidueFiberAlgEquiv 𝔪
  refine ⟨⟨fun z hz ↦ ?_⟩, isSimpleRing_of_ringEquiv e.symm.toRingEquiv⟩
  have hez : e z ∈ Subalgebra.center 𝔪.ResidueField (𝔪.ResidueField ⊗[R] A) := by
    rw [Subalgebra.mem_center_iff]; intro w
    obtain ⟨u, rfl⟩ := e.surjective w
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz u]
  obtain ⟨k, hk⟩ := Algebra.mem_bot.mp (hCp.out hez)
  obtain ⟨q, rfl⟩ := (Ideal.bijective_algebraMap_quotient_residueField 𝔪).2 k
  refine Algebra.mem_bot.mpr ⟨q, e.injective ?_⟩
  rw [AlgEquiv.commutes]
  exact hk

private lemma subsingleton_of_forall_isMaximal_lTensor (Q : Type*)
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    (hQ : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Subsingleton ((R ⧸ 𝔪) ⊗[R] Q)) :
    Subsingleton Q := by
  suffices hbot : (⊤ : Submodule R Q) = ⊥ by
    exact ⟨fun x y ↦ by
      rw [(Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : x ∈ ⊥),
        (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : y ∈ ⊥)]⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal ((⊤ : Submodule R Q).annihilator) fun htop ↦ by
    have h1 : (1 : R) ∈ (⊤ : Submodule R Q).annihilator := htop ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator] at h1
    exact hne (eq_bot_iff.mpr fun q hq ↦ by simpa using h1 q hq)
  have hsub : Subsingleton (Q ⧸ 𝔪 • (⊤ : Submodule R Q)) :=
    (TensorProduct.quotTensorEquivQuotSMul Q 𝔪).toEquiv.subsingleton_congr.mp (hQ 𝔪)
  have hsmul : (⊤ : Submodule R Q) ≤ 𝔪 • (⊤ : Submodule R Q) :=
    (Submodule.Quotient.subsingleton_iff.mp hsub).symm.le
  obtain ⟨r, hr𝔪, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top hsmul
  have h1 : (1 : R) ∈ 𝔪 := by
    simpa using 𝔪.sub_mem (hle (Submodule.mem_annihilator.mpr hr0)) hr𝔪
  exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem h1 isUnit_one)

private lemma bijective_of_forall_isMaximal_lTensor {M N : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N)
    (hmax : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Function.Bijective (f.lTensor (R ⧸ 𝔪))) :
    Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    refine subsingleton_of_forall_isMaximal_lTensor (R := R) (N ⧸ LinearMap.range f) fun 𝔪 _ ↦
      ⟨fun x y ↦ ?_⟩
    have hzero (z : (R ⧸ 𝔪) ⊗[R] (N ⧸ LinearMap.range f)) : z = 0 := by
      obtain ⟨n, rfl⟩ := LinearMap.lTensor_surjective (R ⧸ 𝔪) (LinearMap.range f).mkQ_surjective z
      obtain ⟨m, rfl⟩ := (hmax 𝔪).2 n
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [hzero x, hzero y]
  refine ⟨?_, hsurj⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hsurj
  let r : M →ₗ[R] LinearMap.ker f := LinearMap.codRestrict (LinearMap.ker f)
    (LinearMap.id - s ∘ₗ f) fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, ← LinearMap.comp_apply f s, hs, LinearMap.id_apply, sub_self]
  have hr : r ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
    ext ⟨x, hx⟩; simp [r, LinearMap.mem_ker.mp hx]
  have _ : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective r (LinearMap.surjective_of_comp_eq_id _ r hr)
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine subsingleton_of_forall_isMaximal_lTensor (R := R) (LinearMap.ker f) fun 𝔪 _ ↦ ?_
  have hinj : Function.Injective ((LinearMap.ker f).subtype.lTensor (R ⧸ 𝔪)) :=
    Function.LeftInverse.injective (g := r.lTensor (R ⧸ 𝔪)) fun z ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
        LinearMap.id_apply]
  have hzero : f.lTensor (R ⧸ 𝔪) ∘ₗ (LinearMap.ker f).subtype.lTensor (R ⧸ 𝔪) = 0 := by
    rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
  refine ⟨fun x y ↦ hinj ((hmax 𝔪).1 ?_)⟩
  rw [← LinearMap.comp_apply (f.lTensor _), ← LinearMap.comp_apply (f.lTensor _), hzero,
    LinearMap.zero_apply, LinearMap.zero_apply]

variable (R A)

/-- Extending an Azumaya `R`-algebra `A` along any `R`-algebra homomorphism into a field `K`
yields a finite-dimensional central simple `K`-algebra `K ⊗[R] A`. -/
theorem isCentral_and_isSimpleRing_baseChange_of_field (K : Type*) [Field K] [Algebra R K]
    [IsAzumaya R A] :
    Algebra.IsCentral K (K ⊗[R] A) ∧ IsSimpleRing (K ⊗[R] A) ∧ FiniteDimensional K (K ⊗[R] A) :=
  isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional.mp inferInstance

/-- For any Azumaya `R`-algebra `A` and maximal ideal `𝔪 : Ideal R`, the maximal residue fiber
`(R ⧸ 𝔪) ⊗[R] A` is a central simple `(R ⧸ 𝔪)`-algebra. -/
theorem isCentral_and_isSimpleRing_baseChange_of_isMaximal [IsAzumaya R A]
    (𝔪 : Ideal R) [𝔪.IsMaximal] :
    Algebra.IsCentral (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) ∧ IsSimpleRing ((R ⧸ 𝔪) ⊗[R] A) := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  obtain ⟨hC, hS, -⟩ := isCentral_and_isSimpleRing_baseChange_of_field R A (R ⧸ 𝔪)
  exact ⟨hC, hS⟩

/-- For any Azumaya `R`-algebra `A` and prime `p : PrimeSpectrum R`, the residue-field fiber
`p.asIdeal.ResidueField ⊗[R] A` is a central simple `p.asIdeal.ResidueField`-algebra. -/
theorem isCentral_and_isSimpleRing_residueField_of_primeSpectrum [IsAzumaya R A]
    (p : PrimeSpectrum R) :
    Algebra.IsCentral p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) ∧
      IsSimpleRing (p.asIdeal.ResidueField ⊗[R] A) :=
  let ⟨hC, hS, _⟩ := isCentral_and_isSimpleRing_baseChange_of_field R A p.asIdeal.ResidueField
  ⟨hC, hS⟩

variable {R A}

/-- **Maximal-fiber sufficiency**: if `A` is finitely generated, projective, and faithful over `R`
and `(R ⧸ 𝔪) ⊗[R] A` is central simple over `R ⧸ 𝔪` for every maximal ideal `𝔪` of `R`, then `A`
is an Azumaya `R`-algebra. -/
theorem of_forall_isMaximal_baseChange
    [Module.Finite R A] [Module.Projective R A] [FaithfulSMul R A]
    (hmax : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal],
      Algebra.IsCentral (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) ∧ IsSimpleRing ((R ⧸ 𝔪) ⊗[R] A)) :
    IsAzumaya R A where
  bij := by
    let _ : Module.Finite R (Module.End R A) := Module.Finite.equiv (dualTensorHomEquiv R A A)
    let _ : Module.Projective R (Module.End R A) :=
      Module.Projective.of_equiv (dualTensorHomEquiv R A A)
    refine bijective_of_forall_isMaximal_lTensor (AlgHom.mulLeftRight R A).toLinearMap fun 𝔪 _ ↦ ?_
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    rw [bijective_lTensor_mulLeftRight_iff (R ⧸ 𝔪)]
    exact (isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional.mpr
      ⟨(hmax 𝔪).1, (hmax 𝔪).2, inferInstance⟩).bij

/-- **Prime-fiber sufficiency**: if `A` is finitely generated, projective, and faithful over `R`
and `p.asIdeal.ResidueField ⊗[R] A` is central simple over `p.asIdeal.ResidueField` for every
`p : PrimeSpectrum R`, then `A` is an Azumaya `R`-algebra. -/
theorem of_forall_primeSpectrum_residueField
    [Module.Finite R A] [Module.Projective R A] [FaithfulSMul R A]
    (hprime : ∀ p : PrimeSpectrum R,
      Algebra.IsCentral p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) ∧
        IsSimpleRing (p.asIdeal.ResidueField ⊗[R] A)) :
    IsAzumaya R A where
  bij := by
    let _ : Module.Finite R (Module.End R A) := Module.Finite.equiv (dualTensorHomEquiv R A A)
    let _ : Module.Projective R (Module.End R A) :=
      Module.Projective.of_equiv (dualTensorHomEquiv R A A)
    refine (LinearMap.bijective_iff_forall_bijective_lTensor_residueField
      (AlgHom.mulLeftRight R A).toLinearMap).mpr fun p ↦ ?_
    rw [bijective_lTensor_mulLeftRight_iff p.asIdeal.ResidueField]
    exact (isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional.mpr
      ⟨(hprime p).1, (hprime p).2, inferInstance⟩).bij

end FiberCriteria

end IsAzumaya

section AuslanderGoldmanEquivalences

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- **Maximal-fiber characterization of Azumaya algebras**: an associative unital `R`-algebra `A`
is Azumaya over `R` if and only if `A` is finitely generated, projective, and faithful as an
`R`-module and every maximal residue fiber `(R ⧸ 𝔪) ⊗[R] A` is central simple over `R ⧸ 𝔪`. -/
theorem isAzumaya_iff_forall_isMaximal_baseChange :
    IsAzumaya R A ↔
      Module.Finite R A ∧ Module.Projective R A ∧ FaithfulSMul R A ∧
        ∀ (𝔪 : Ideal R) [𝔪.IsMaximal],
          Algebra.IsCentral (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) ∧ IsSimpleRing ((R ⧸ 𝔪) ⊗[R] A) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance,
      fun 𝔪 _ ↦ IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_isMaximal R A 𝔪⟩,
    fun ⟨_, _, _, hmax⟩ ↦ IsAzumaya.of_forall_isMaximal_baseChange hmax⟩

/-- **Prime-residue-fiber characterization of Azumaya algebras**: an associative unital `R`-algebra
`A` is Azumaya over `R` if and only if `A` is finitely generated, projective, and faithful as an
`R`-module and every prime residue fiber `p.asIdeal.ResidueField ⊗[R] A` is central simple over
`p.asIdeal.ResidueField`. -/
theorem isAzumaya_iff_forall_primeSpectrum_residueField :
    IsAzumaya R A ↔
      Module.Finite R A ∧ Module.Projective R A ∧ FaithfulSMul R A ∧
        ∀ p : PrimeSpectrum R,
          Algebra.IsCentral p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) ∧
            IsSimpleRing (p.asIdeal.ResidueField ⊗[R] A) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance,
      IsAzumaya.isCentral_and_isSimpleRing_residueField_of_primeSpectrum R A⟩,
    fun ⟨_, _, _, hprime⟩ ↦ IsAzumaya.of_forall_primeSpectrum_residueField hprime⟩

/-- **Auslander–Goldman Characterization Theorem (`List.TFAE`)**: for any commutative ring `R` and
associative unital `R`-algebra `A`, the following four conditions are equivalent:
1. `A` is an Azumaya `R`-algebra (`IsAzumaya R A`);
2. `A` is central, faithful, and associative separable over `R`;
3. `A` is finitely generated, projective, and faithful as an `R`-module and `(R ⧸ 𝔪) ⊗[R] A` is
   central simple over `R ⧸ 𝔪` for every maximal ideal `𝔪` of `R`;
4. `A` is finitely generated, projective, and faithful as an `R`-module and
   `p.asIdeal.ResidueField ⊗[R] A` is central simple over `p.asIdeal.ResidueField` for every
   `p : PrimeSpectrum R`. -/
theorem IsAzumaya.auslanderGoldman_tfae :
    List.TFAE
      [IsAzumaya R A,
        Algebra.IsCentral R A ∧ FaithfulSMul R A ∧ Algebra.IsAssociativeSeparable R A,
        Module.Finite R A ∧ Module.Projective R A ∧ FaithfulSMul R A ∧
          ∀ (𝔪 : Ideal R) [𝔪.IsMaximal],
            Algebra.IsCentral (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] A) ∧ IsSimpleRing ((R ⧸ 𝔪) ⊗[R] A),
        Module.Finite R A ∧ Module.Projective R A ∧ FaithfulSMul R A ∧
          ∀ p : PrimeSpectrum R,
            Algebra.IsCentral p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) ∧
              IsSimpleRing (p.asIdeal.ResidueField ⊗[R] A)] := by
  tfae_have 1 → 2 := (isAzumaya_iff_isCentral_and_isAssociativeSeparable R A).mp
  tfae_have 2 → 1 := (isAzumaya_iff_isCentral_and_isAssociativeSeparable R A).mpr
  tfae_have 1 → 4 := (isAzumaya_iff_forall_primeSpectrum_residueField R A).mp
  tfae_have 4 → 3 := fun ⟨hFin, hProj, hFaith, hprime⟩ ↦
    ⟨hFin, hProj, hFaith, fun 𝔪 _ ↦
      IsAzumaya.isCentral_and_isSimpleRing_maxFiber_of_primeFiber hprime 𝔪⟩
  tfae_have 3 → 1 := (isAzumaya_iff_forall_isMaximal_baseChange R A).mpr
  tfae_finish

end AuslanderGoldmanEquivalences

/-! ### 4. Faithfully flat descent for Azumaya algebras -/

namespace IsAzumaya

section FaithfullyFlatDescent

variable {R : Type*} (S : Type*) {A : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [Ring A] [Algebra R A]

/-- **Faithfully flat descent for Azumaya algebras**: if `S` is a faithfully flat commutative
`R`-algebra and `S ⊗[R] A` is an Azumaya `S`-algebra, then `A` is an Azumaya `R`-algebra. -/
theorem of_faithfullyFlat_baseChange [IsAzumaya S (S ⊗[R] A)] : IsAzumaya R A := by
  have _ : Module.Finite R A := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  have _ : Module.Flat R A := Module.Flat.of_flat_tensorProduct R A S
  have _ : Module.FaithfullyFlat S (S ⊗[R] A) := by
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun I hI hsmul ↦ hI ?_⟩
    have htop := congrArg (Submodule.comap (Algebra.linearMap S (S ⊗[R] A))) hsmul
    rwa [Module.Projective.comap_algebraMap_smul_top (R := S) (A := S ⊗[R] A) I,
      Submodule.comap_top] at htop
  have _ : Module.FaithfullyFlat R A := Module.FaithfullyFlat.of_faithfullyFlat_tensorProduct R A S
  have _ : FaithfulSMul R A :=
    ⟨fun {r₁ r₂} hr ↦ by
      have hinjS : Function.Injective (algebraMap R S) := by
        rw [RingHom.injective_iff_ker_eq_bot]
        refine eq_bot_iff.mpr fun r hr0 ↦ ?_
        have htmul : (1 : S) ⊗ₜ[R] r = 0 := by
          rw [show (r : R) = r • (1 : R) by simp, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one, RingHom.mem_ker.mp hr0, TensorProduct.zero_tmul]
        exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R R r).mp htmul
      refine hinjS (FaithfulSMul.algebraMap_injective S (S ⊗[R] A) ?_)
      have hmap (r : R) : algebraMap S (S ⊗[R] A) (algebraMap R S r) =
          (1 : S) ⊗ₜ[R] (r • (1 : A)) := by
        calc algebraMap S (S ⊗[R] A) (algebraMap R S r)
            = algebraMap R S r ⊗ₜ[R] (1 : A) := Algebra.TensorProduct.algebraMap_apply ..
          _ = (r • (1 : S)) ⊗ₜ[R] (1 : A) := by rw [Algebra.algebraMap_eq_smul_one]
          _ = (1 : S) ⊗ₜ[R] (r • (1 : A)) := TensorProduct.smul_tmul r 1 1
      rw [hmap r₁, hmap r₂, hr 1]⟩
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R A
  let K := LinearMap.ker π
  let πS : S ⊗[R] (Fin m → R) →ₗ[S] S ⊗[R] A := π.baseChange S
  have hπS : Function.Surjective πS := LinearMap.lTensor_surjective S hπ
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property πS LinearMap.id hπS
  let iS : S ⊗[R] K →ₗ[S] S ⊗[R] (Fin m → R) := K.subtype.baseChange S
  have hiS_inj : Function.Injective iS :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.subtype_injective
  have hexS : Function.Exact iS πS :=
    lTensor_exact S (fun y ↦ LinearMap.exact_subtype_ker_map π y) hπ
  let ret : S ⊗[R] (Fin m → R) →ₗ[S] LinearMap.ker πS :=
    LinearMap.codRestrict (LinearMap.ker πS) (LinearMap.id - σ ∘ₗ πS) fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, ← LinearMap.comp_apply πS σ, hσ, LinearMap.id_apply, sub_self]
  have hret_surj : Function.Surjective ret := fun ⟨z, hz⟩ ↦
    ⟨z, Subtype.ext <| by simp [ret, LinearMap.mem_ker.mp hz]⟩
  let equivKer : S ⊗[R] K ≃ₗ[S] LinearMap.ker πS :=
    (LinearEquiv.ofInjective iS hiS_inj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hexS).symm)
  have _ : Module.Finite S (LinearMap.ker πS) := Module.Finite.of_surjective ret hret_surj
  have _ : Module.Finite S (S ⊗[R] K) := Module.Finite.equiv equivKer.symm
  have _ : Module.Finite R K := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  have _ : Module.FinitePresentation R A :=
    Module.finitePresentation_of_surjective π hπ
      (by simpa [K] using Module.Finite.fg_top.map K.subtype)
  have _ : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  refine { bij := ?_ }
  change Function.Bijective (AlgHom.mulLeftRight R A).toLinearMap
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S,
    bijective_lTensor_mulLeftRight_iff S]
  exact IsAzumaya.bij (R := S) (A := S ⊗[R] A)

end FaithfullyFlatDescent

end IsAzumaya

/-- **Faithfully flat base-change equivalence for Azumaya algebras**: for a faithfully flat
commutative `R`-algebra `S` and an associative unital `R`-algebra `A`, `S ⊗[R] A` is an Azumaya
`S`-algebra if and only if `A` is an Azumaya `R`-algebra. -/
theorem isAzumaya_baseChange_iff_of_faithfullyFlat {R : Type*} (S : Type*) {A : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [Ring A] [Algebra R A] :
    IsAzumaya S (S ⊗[R] A) ↔ IsAzumaya R A :=
  ⟨fun _ ↦ IsAzumaya.of_faithfullyFlat_baseChange S, fun _ ↦ IsAzumaya.baseChange S⟩

/-! ### 5. Arithmetic localization and sharpness witnesses over `ℤ` and `ℤ[1/2]` -/

section ArithmeticDescentWitnesses

-- Align the `ℤ`-module instance on `Localization.Away (2 : ℤ)` with `Algebra.toModule` so that
-- `Localization.Away (2 : ℤ) ⊗[ℤ] ℍ[ℤ]` synthesizes its `Ring` and left `Algebra` structures.
attribute [local instance high] Algebra.toModule

/-- Hamilton's quaternion algebra `ℍ[Localization.Away (2 : ℤ)]` over `ℤ[1/2]` is an Azumaya
`Localization.Away (2 : ℤ)`-algebra, because `2` (and hence the discriminant `4`) is invertible in
`Localization.Away (2 : ℤ)`. -/
theorem QuaternionAlgebra.isAzumaya_localizationAway_two :
    IsAzumaya (Localization.Away (2 : ℤ)) ℍ[Localization.Away (2 : ℤ)] := by
  let S := Localization.Away (2 : ℤ)
  change IsAzumaya S ℍ[S,-1,0,-1]
  rw [QuaternionAlgebra.isAzumaya_iff_isUnit_discr]
  have h2 : IsUnit (algebraMap ℤ S 2) := IsLocalization.Away.algebraMap_isUnit 2
  have hd : (-1 : S) * QuadraticAlgebra.discr (-1 : S) 0 =
      algebraMap ℤ S 2 * algebraMap ℤ S 2 := by
    rw [QuadraticAlgebra.discr_def]; simp; ring
  rw [hd]
  exact h2.mul h2

/-- The localization `Localization.Away (2 : ℤ)` is not faithfully flat as a `ℤ`-module, because
the proper ideal `Ideal.span {(2 : ℤ)}` satisfies `(2ℤ) • ℤ[1/2] = ℤ[1/2]`. -/
theorem Module.not_faithfullyFlat_int_localizationAway_two :
    ¬ Module.FaithfullyFlat ℤ (Localization.Away (2 : ℤ)) := by
  intro hff
  let S := Localization.Away (2 : ℤ)
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    intro htop
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal ℤ S).mp hff |>.2
    (Ideal.span {(2 : ℤ)}) hne ?_
  rw [eq_top_iff]
  intro s _
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) (2 : ℤ)
  have hmem := Submodule.smul_mem_smul (M := S)
    (Ideal.mem_span_singleton_self (2 : ℤ))
    (Submodule.mem_top : (↑u⁻¹ : S) * s ∈ (⊤ : Submodule ℤ S))
  have h2 : (↑u : S) * ((↑u⁻¹ : S) * s) = s := Units.mul_inv_cancel_left u s
  rw [hu, ← Algebra.smul_def] at h2
  exact h2 ▸ hmem

/-- Base-changing Hamilton's integral quaternion ring `ℍ[ℤ]` to `Localization.Away (2 : ℤ)` yields
an Azumaya `Localization.Away (2 : ℤ)`-algebra `Localization.Away (2 : ℤ) ⊗[ℤ] ℍ[ℤ]`. -/
theorem QuaternionAlgebra.isAzumaya_baseChange_localizationAway_two :
    IsAzumaya (Localization.Away (2 : ℤ)) (Localization.Away (2 : ℤ) ⊗[ℤ] ℍ[ℤ]) := by
  let S := Localization.Away (2 : ℤ)
  have _ : IsAzumaya S ℍ[S] := QuaternionAlgebra.isAzumaya_localizationAway_two
  let e0 : S ⊗[ℤ] ℍ[ℤ,-1,-1] ≃ₐ[S] ℍ[S,algebraMap ℤ S (-1),algebraMap ℤ S (-1)] :=
    TauCeti.QuaternionAlgebra.baseChangeTwoParams ℤ S (-1) (-1)
  have hm1 : algebraMap ℤ S (-1) = (-1 : S) := by simp
  let e1 : ℍ[S,algebraMap ℤ S (-1),algebraMap ℤ S (-1)] ≃ₐ[S] ℍ[S,-1,-1] :=
    AlgEquiv.cast (A := fun t : S ↦ ℍ[S,t,t]) hm1
  exact IsAzumaya.of_AlgEquiv S ℍ[S] (S ⊗[ℤ] ℍ[ℤ]) (e0.trans e1).symm

/-- **Sharpness of faithfulness in flat descent for Azumaya algebras**: `Localization.Away (2 : ℤ)`
is flat over `ℤ` (`Module.Flat ℤ (Localization.Away (2 : ℤ))`), is not faithfully flat over `ℤ`,
and base-changing `ℍ[ℤ]` along `ℤ → Localization.Away (2 : ℤ)` produces an Azumaya
`Localization.Away (2 : ℤ)`-algebra even though `ℍ[ℤ]` is not Azumaya over `ℤ`. -/
theorem QuaternionAlgebra.localizationAway_two_descent_sharpness :
    Module.Flat ℤ (Localization.Away (2 : ℤ)) ∧
      ¬ Module.FaithfullyFlat ℤ (Localization.Away (2 : ℤ)) ∧
      IsAzumaya (Localization.Away (2 : ℤ)) (Localization.Away (2 : ℤ) ⊗[ℤ] ℍ[ℤ]) ∧
      ¬ IsAzumaya ℤ ℍ[ℤ] :=
  ⟨Localization.flat (R := ℤ) (S := ℤ) (Submonoid.powers (2 : ℤ)),
    Module.not_faithfullyFlat_int_localizationAway_two,
    QuaternionAlgebra.isAzumaya_baseChange_localizationAway_two,
    QuaternionAlgebra.hamilton_int_frobenius_not_azumaya.2.1⟩

end ArithmeticDescentWitnesses

end PaperLib
