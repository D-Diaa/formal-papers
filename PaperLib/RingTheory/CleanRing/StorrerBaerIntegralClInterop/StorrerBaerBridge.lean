module

public import PaperLib.RingTheory.Localization.BaerHull
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import TauCeti.RingTheory.CentralIdempotent

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Idempotent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Regular
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Storrer's Theorem, Baer Hulls, Complete Boolean Idempotent Lattices, and Integral Closures

This module bridges Utumi--Lambek complete rings of quotients (`CommRing.CompleteQuotient`),
Storrer's embedding (`CommRing.storrerHom`, `CommRing.storrerLiftDenseHom`), commutative Baer
rings and Baer hulls (`CommRing.IsBaer`, `CommRing.baerHull` from
`PaperLib.RingTheory.Localization.BaerHull`), von Neumann regularity and strong cleanness,
complete Boolean lattices of idempotents (`CompleteBooleanAlgebra`, `TauCeti.centralIdempotents`),
and integral closures (`IsIntegrallyClosedIn`, `integralClosure`, `AlgHom.codRestrict`):

1. **Von Neumann regularity, strong cleanness, and unit-regularity**:
   - Every reduced commutative ring has von Neumann regular complete ring of quotients
     (`completeQuotient_reduced_vonNeumannRegular`).
   - Every commutative von Neumann regular ring is constructively strongly clean
     (`vonNeumannRegular_commRing_stronglyClean`), unit-regular
     (`vonNeumannRegular_commRing_unitRegular`), and strongly regular
     (`vonNeumannRegular_commRing_stronglyRegular`), specializing to `CommRing.CompleteQuotient R`
     (`completeQuotient_reduced_stronglyClean`) and von Neumann regular Baer hulls
     (`baerHull_vonNeumannRegular_stronglyClean`).
2. **Storrer lift and functoriality**:
   - Injectivity and compatibility of `CommRing.storrerHom`
     (`storrerHom_injective_essentialExtension`, `storrerHom_comp_algebraMap_eq`), identity law
     (`storrerHom_id_eq`), transitivity along scalar towers (`storrerHom_comp_trans`), and
     interaction with `CommRing.baerHull` (`storrerHom_baerHull_algebraMap`).
3. **Baer property and complete Boolean idempotent lattices**:
   - Complete Boolean algebra structure `completeBooleanAlgebraIdempotents` on
     `{e : A // IsIdempotentElem e}` (and `centralIdempotentsCompleteBooleanAlgebra` on
     `TauCeti.centralIdempotents A`) for every commutative Baer ring `A`, with annihilator
     characterizations of `sSup` and `sInf` (`sSup_idempotents_le_iff`, `le_sInf_idempotents_iff`).
   - Specialization to `CommRing.CompleteQuotient R` and `CommRing.baerHull R` for reduced `R`,
     together with the canonical order isomorphism
     `baerHullIdempotentsOrderIsoCompleteQuotient`.
4. **Rational completeness, integral closure, and Baer hull factorization**:
   - Every rationally complete reduced commutative ring `Q` admits no proper reduced rational
     extensions (`rationallyComplete_surjective_of_isRationalExt`), hence is integrally closed
     in every reduced rational extension `B` (`completeQuotient_reduced_integrallyClosed`) with
     `integralClosure (CompleteQuotient R) B = ⊥`
     (`completeQuotient_reduced_integralClosure_eq_bot`), as well as `IsIntegrallyClosed`.
   - Stein factorization of `CommRing.baerHull R →ₐ[R] CommRing.CompleteQuotient R` through
     `integralClosure R (CommRing.CompleteQuotient R)` via `AlgHom.codRestrict`
     (`baerHullToIntegralClosure`).
5. **Infinite product witnesses (`∏ 𝔽₂` and `ℤ^ℕ ⊂ ℚ^ℕ`)**:
   - Every direct product of fields `∀ i, K i` is rationally complete
     (`pi_field_isRationallyComplete`).
   - For the finite/cofinite Boolean subring `eventuallyConstBoolSubring ≤ (ℕ → ZMod 2)`,
     `Tot(B) ≅ B ⊊ Q_max(B) ≃+* (ℕ → ZMod 2)` (`infiniteBooleanProd_completeQuot_witness`).
   - For `ℤ^ℕ ⊂ ℚ^ℕ`, `Q_max(ℕ → ℤ) ≃+* (ℕ → ℚ)` with `ℤ^ℕ ⊊ Q_max(ℤ^ℕ)` and `Tot(ℕ → ℤ) ≃ ℚ^ℕ`,
     whereas for the eventually-constant subring `eventuallyConstIntSubring ≤ (ℕ → ℤ)`,
     `Tot(R) ⊊ Q_max(R) ≃+* (ℕ → ℚ)` (`eventuallyConstIntSubring_totalFrac_strict_completeQuot`).

All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

- `RingTheory.UtumiStorrerBaerInterop.completeQuotient_reduced_vonNeumannRegular`
- `RingTheory.UtumiStorrerBaerInterop.completeQuotient_reduced_stronglyClean`
- `RingTheory.UtumiStorrerBaerInterop.storrerHom_injective_essentialExtension`
- `RingTheory.UtumiStorrerBaerInterop.storrerHom_comp_trans`
- `RingTheory.UtumiStorrerBaerInterop.completeBooleanAlgebraIdempotents`
- `RingTheory.UtumiStorrerBaerInterop.centralIdempotentsCompleteBooleanAlgebra`
- `RingTheory.UtumiStorrerBaerInterop.completeQuotient_reduced_integrallyClosed`
- `RingTheory.UtumiStorrerBaerInterop.completeQuotient_reduced_integralClosure_eq_bot`
- `RingTheory.UtumiStorrerBaerInterop.baerHullToIntegralClosure`
- `RingTheory.UtumiStorrerBaerInterop.pi_field_isRationallyComplete`
- `RingTheory.UtumiStorrerBaerInterop.infiniteBooleanProd_completeQuot_witness`
- `RingTheory.UtumiStorrerBaerInterop.natPiIntCompleteQuotientEquivNatPiRat`
- `RingTheory.UtumiStorrerBaerInterop.eventuallyConstIntSubring_totalFrac_strict_completeQuot`
-/

public section

namespace RingTheory.UtumiStorrerBaerInterop

/-! ### 1. Von Neumann Regularity, Strong Cleanness, and Unit-Regularity -/

section VonNeumannAndStronglyClean

/-- For any reduced commutative ring `R`, `CommRing.CompleteQuotient R` is von Neumann
regular. -/
theorem completeQuotient_reduced_vonNeumannRegular (R : Type*) [CommRing R] [IsReduced R] :
    Ring.IsVonNeumannRegular (CommRing.CompleteQuotient R) :=
  CommRing.CompleteQuotient.isVonNeumannRegular

/-- Constructive strong cleanness of commutative von Neumann regular rings: for every `q : Q`,
taking `a * q * a = a` (equivalently `q * x * q = q`), `e := 1 - q * x` is idempotent and
`u := q - e` is a unit with explicit inverse `x * (q * x) - e` commuting with `e`. -/
theorem vonNeumannRegular_commRing_stronglyClean {Q : Type*} [CommRing Q]
    (hvnr : Ring.IsVonNeumannRegular Q) (q : Q) :
    ∃ e u : Q, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ q = e + u := by
  obtain ⟨x, hx⟩ := hvnr.exists_mul_self q
  let e₀ : Q := q * x
  let e : Q := 1 - e₀
  let u : Q := q - e
  let v : Q := x * e₀ - e
  have he₀ : IsIdempotentElem e₀ := by
    dsimp [e₀]
    rw [IsIdempotentElem, ← mul_assoc, hx]
  have he : IsIdempotentElem e := he₀.one_sub
  have hqe₀ : q * e₀ = q := by
    dsimp [e₀]
    calc
      q * (q * x) = q * x * q := by ring
      _ = q := hx
  have hqe : q * e = 0 := by
    dsimp [e]
    rw [mul_sub, mul_one, hqe₀, sub_self]
  have huv : u * v = 1 := by
    dsimp [u, v]
    have hqxe : q * (x * e₀) = e₀ := by
      calc
        q * (x * e₀) = (q * x) * e₀ := by ring
        _ = e₀ * e₀ := rfl
        _ = e₀ := he₀.eq
    have hex : e * (x * e₀) = 0 := by
      calc
        e * (x * e₀) = ((1 - e₀) * e₀) * x := by dsimp [e]; ring
        _ = (e₀ - e₀ * e₀) * x := by rw [sub_mul, one_mul]
        _ = 0 := by rw [he₀.eq, sub_self, zero_mul]
    calc
      (q - e) * (x * e₀ - e)
          = q * (x * e₀) - q * e - e * (x * e₀) + e * e := by ring
      _ = e₀ - 0 - 0 + e := by rw [hqxe, hqe, hex, he.eq]
      _ = 1 := by
            dsimp [e]
            ring
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  exact ⟨e, u, he, ⟨⟨u, v, huv, hvu⟩, rfl⟩, Commute.all e u, by simp [u]⟩

/-- Every commutative von Neumann regular ring is unit-regular: for every `q : Q`, there exists
a unit `u : Qˣ` with `q * u * q = q`. -/
theorem vonNeumannRegular_commRing_unitRegular {Q : Type*} [CommRing Q]
    (hvnr : Ring.IsVonNeumannRegular Q) (q : Q) :
    ∃ u : Qˣ, q * (u : Q) * q = q := by
  obtain ⟨x, hx⟩ := hvnr.exists_mul_self q
  let e₀ : Q := q * x
  let e : Q := 1 - e₀
  let u : Q := q - e
  let v : Q := x * e₀ - e
  have he₀ : IsIdempotentElem e₀ := by
    dsimp [e₀]
    rw [IsIdempotentElem, ← mul_assoc, hx]
  have he : IsIdempotentElem e := he₀.one_sub
  have hqe₀ : q * e₀ = q := by
    dsimp [e₀]
    calc
      q * (q * x) = q * x * q := by ring
      _ = q := hx
  have hqe : q * e = 0 := by
    dsimp [e]
    rw [mul_sub, mul_one, hqe₀, sub_self]
  have huv : u * v = 1 := by
    dsimp [u, v]
    have hqxe : q * (x * e₀) = e₀ := by
      calc
        q * (x * e₀) = (q * x) * e₀ := by ring
        _ = e₀ * e₀ := rfl
        _ = e₀ := he₀.eq
    have hex : e * (x * e₀) = 0 := by
      calc
        e * (x * e₀) = ((1 - e₀) * e₀) * x := by dsimp [e]; ring
        _ = (e₀ - e₀ * e₀) * x := by rw [sub_mul, one_mul]
        _ = 0 := by rw [he₀.eq, sub_self, zero_mul]
    calc
      (q - e) * (x * e₀ - e)
          = q * (x * e₀) - q * e - e * (x * e₀) + e * e := by ring
      _ = e₀ - 0 - 0 + e := by rw [hqxe, hqe, hex, he.eq]
      _ = 1 := by
            dsimp [e]
            ring
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  refine ⟨⟨v, u, hvu, huv⟩, ?_⟩
  change q * (x * e₀ - e) * q = q
  calc
    q * (x * e₀ - e) * q = (q * x) * (e₀ * q) - (q * e) * q := by ring
    _ = (q * x * q) * e₀ := by rw [hqe, zero_mul, sub_zero]; ring
    _ = q * e₀ := by rw [hx]
    _ = q := hqe₀

/-- Every commutative von Neumann regular ring is strongly regular (`q = q ^ 2 * x`). -/
theorem vonNeumannRegular_commRing_stronglyRegular {Q : Type*} [CommRing Q]
    (hvnr : Ring.IsVonNeumannRegular Q) (q : Q) :
    ∃ x : Q, q = q ^ 2 * x := by
  obtain ⟨x, hx⟩ := hvnr.exists_mul_self q
  exact ⟨x, by calc q = q * x * q := hx.symm
    _ = q ^ 2 * x := by ring⟩

/-- For any reduced commutative ring `R`, `CommRing.CompleteQuotient R` is strongly clean:
every element decomposes as the sum of a commuting idempotent and unit. -/
theorem completeQuotient_reduced_stronglyClean (R : Type*) [CommRing R] [IsReduced R]
    (q : CommRing.CompleteQuotient R) :
    ∃ e u : CommRing.CompleteQuotient R,
      IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ q = e + u :=
  vonNeumannRegular_commRing_stronglyClean (completeQuotient_reduced_vonNeumannRegular R) q

/-- For any reduced commutative ring `R`, `CommRing.CompleteQuotient R` is unit-regular. -/
theorem completeQuotient_reduced_unitRegular (R : Type*) [CommRing R] [IsReduced R]
    (q : CommRing.CompleteQuotient R) :
    ∃ u : (CommRing.CompleteQuotient R)ˣ, q * (u : CommRing.CompleteQuotient R) * q = q :=
  vonNeumannRegular_commRing_unitRegular (completeQuotient_reduced_vonNeumannRegular R) q

/-- For any reduced commutative ring `R`, `CommRing.CompleteQuotient R` is strongly regular. -/
theorem completeQuotient_reduced_stronglyRegular (R : Type*) [CommRing R] [IsReduced R]
    (q : CommRing.CompleteQuotient R) :
    ∃ x : CommRing.CompleteQuotient R, q = q ^ 2 * x :=
  vonNeumannRegular_commRing_stronglyRegular (completeQuotient_reduced_vonNeumannRegular R) q

/-- If `R` is von Neumann regular, its Baer hull `CommRing.baerHull R` is strongly clean. -/
theorem baerHull_vonNeumannRegular_stronglyClean (R : Type*) [CommRing R]
    (hvnr : Ring.IsVonNeumannRegular R) (b : CommRing.baerHull R) :
    ∃ e u : CommRing.baerHull R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ b = e + u :=
  vonNeumannRegular_commRing_stronglyClean (CommRing.baerHull.isVonNeumannRegular hvnr) b

end VonNeumannAndStronglyClean

/-! ### 2. Storrer Lift, Functoriality, and Baer Hull Bridge -/

section StorrerBridge

/-- Ideal domain of `CommRing.storrerLiftDenseHom h p`. -/
theorem storrerLiftDenseHom_ideal_eq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (h : PaperLib.Algebra.IsEssentialExt R B) (p : CommRing.DenseHom R) :
    (CommRing.storrerLiftDenseHom h p).ideal = Ideal.map (algebraMap R B) p.ideal :=
  CommRing.storrerLiftDenseHom_ideal h p

/-- Evaluation of `CommRing.storrerLiftDenseHom h p` on `algebraMap R B a` for `a ∈ p.ideal`. -/
theorem storrerLiftDenseHom_apply_algebraMap {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (h : PaperLib.Algebra.IsEssentialExt R B) (p : CommRing.DenseHom R) {a : R}
    (ha : a ∈ p.ideal) :
    (CommRing.storrerLiftDenseHom h p).toLinearMap
        ⟨algebraMap R B a, Ideal.mem_map_of_mem (algebraMap R B) ha⟩ =
      algebraMap R B (p.toLinearMap ⟨a, ha⟩) :=
  CommRing.storrerLiftDenseHom_apply h p ha

/-- **Storrer's theorem**: for any essential ring extension `R ↪ B`, the canonical ring
homomorphism `CommRing.storrerHom R B h : CommRing.CompleteQuotient R →+* CompleteQuotient B`
is injective. -/
theorem storrerHom_injective_essentialExtension {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (h : PaperLib.Algebra.IsEssentialExt R B) :
    Function.Injective (CommRing.storrerHom R B h) :=
  CommRing.storrerHom_injective h

/-- Compatibility of `CommRing.storrerHom` with the canonical embeddings into `CompleteQuotient`. -/
theorem storrerHom_comp_algebraMap_eq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (h : PaperLib.Algebra.IsEssentialExt R B) :
    (CommRing.storrerHom R B h).comp (algebraMap R (CommRing.CompleteQuotient R)) =
      (algebraMap B (CommRing.CompleteQuotient B)).comp (algebraMap R B) :=
  CommRing.storrerHom_comp_algebraMap h

/-- Identity law for Storrer's homomorphism on the trivial essential extension `R ↪ R`. -/
theorem storrerHom_id_eq (R : Type*) [CommRing R] :
    CommRing.storrerHom R R (PaperLib.Algebra.isEssentialExt_refl R) =
      RingHom.id (CommRing.CompleteQuotient R) := by
  ext q
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  apply Quotient.sound
  refine CommRing.denseHomRel_on_map_ideal p.isDense (PaperLib.Algebra.isEssentialExt_refl R)
    (Ideal.map_mono le_rfl) (fun x hx ↦ by simpa [Ideal.map_id] using hx) fun a ha ↦ ?_
  exact CommRing.storrerLiftDenseHom_apply (PaperLib.Algebra.isEssentialExt_refl R) p ha

/-- Functoriality of `CommRing.storrerHom` along an `IsScalarTower R B C` of essential
extensions. -/
theorem storrerHom_comp_trans {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    (hRB : PaperLib.Algebra.IsEssentialExt R B) (hBC : PaperLib.Algebra.IsEssentialExt B C) :
    (CommRing.storrerHom B C hBC).comp (CommRing.storrerHom R B hRB) =
      CommRing.storrerHom R C (hRB.trans hBC) := by
  ext q
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  apply Quotient.sound
  have hideal₁ :
      (CommRing.storrerLiftDenseHom hBC (CommRing.storrerLiftDenseHom hRB p)).ideal =
        Ideal.map (algebraMap R C) p.ideal := by
    rw [CommRing.storrerLiftDenseHom_ideal, CommRing.storrerLiftDenseHom_ideal,
      IsScalarTower.algebraMap_eq R B C, Ideal.map_map]
  have hideal₂ :
      (CommRing.storrerLiftDenseHom (hRB.trans hBC) p).ideal =
        Ideal.map (algebraMap R C) p.ideal :=
    CommRing.storrerLiftDenseHom_ideal (hRB.trans hBC) p
  refine CommRing.denseHomRel_on_map_ideal p.isDense (hRB.trans hBC)
    (le_of_eq hideal₁.symm) (le_of_eq hideal₂.symm) fun a ha ↦ ?_
  have ha_rb : algebraMap R B a ∈ (CommRing.storrerLiftDenseHom hRB p).ideal := by
    rw [CommRing.storrerLiftDenseHom_ideal]
    exact Ideal.mem_map_of_mem (algebraMap R B) ha
  have ha_bc : algebraMap R C a ∈
      (CommRing.storrerLiftDenseHom hBC (CommRing.storrerLiftDenseHom hRB p)).ideal := by
    rw [hideal₁]
    exact Ideal.mem_map_of_mem (algebraMap R C) ha
  have ha_rc : algebraMap R C a ∈ (CommRing.storrerLiftDenseHom (hRB.trans hBC) p).ideal := by
    rw [hideal₂]
    exact Ideal.mem_map_of_mem (algebraMap R C) ha
  have h1 :
      (CommRing.storrerLiftDenseHom hBC (CommRing.storrerLiftDenseHom hRB p)).toLinearMap
        ⟨algebraMap R C a, ha_bc⟩ =
      algebraMap B C ((CommRing.storrerLiftDenseHom hRB p).toLinearMap
        ⟨algebraMap R B a, ha_rb⟩) := by
    simpa [IsScalarTower.algebraMap_apply R B C a] using
      CommRing.storrerLiftDenseHom_apply hBC (CommRing.storrerLiftDenseHom hRB p) ha_rb
  have h2 :
      (CommRing.storrerLiftDenseHom hRB p).toLinearMap ⟨algebraMap R B a, ha_rb⟩ =
      algebraMap R B (p.toLinearMap ⟨a, ha⟩) :=
    CommRing.storrerLiftDenseHom_apply hRB p ha
  have h3 :
      (CommRing.storrerLiftDenseHom (hRB.trans hBC) p).toLinearMap ⟨algebraMap R C a, ha_rc⟩ =
      algebraMap R C (p.toLinearMap ⟨a, ha⟩) :=
    CommRing.storrerLiftDenseHom_apply (hRB.trans hBC) p ha
  exact (h1.trans (by rw [h2, ← IsScalarTower.algebraMap_apply R B C])).trans h3.symm

/-- Compatibility of `CommRing.completeQuotientBaerHullEquiv` on `algebraMap R _`. -/
theorem storrerHom_baerHull_algebraMap (R : Type*) [CommRing R] [IsReduced R] (r : R) :
    CommRing.completeQuotientBaerHullEquiv R (algebraMap R (CommRing.CompleteQuotient R) r) =
      algebraMap (CommRing.baerHull R) (CommRing.CompleteQuotient (CommRing.baerHull R))
        (CommRing.toBaerHull R r) :=
  CommRing.completeQuotientEquivOfIsRationalExt_algebraMap (CommRing.baerHull.isRationalExt R) r

end StorrerBridge

/-! ### 3. Baer Rings and Complete Boolean Idempotent Lattices -/

section BaerBooleanLattice

/-- Over a reduced commutative ring `R`, `CommRing.CompleteQuotient R` is a commutative Baer
ring. -/
theorem completeQuotient_reduced_isBaer (R : Type*) [CommRing R] [IsReduced R] :
    PaperLib.CommRing.IsBaer (CommRing.CompleteQuotient R) :=
  CommRing.CompleteQuotient.instIsBaer

/-- Characterization of `PaperLib.CommRing.IsBaer A` via annihilator idempotents. -/
theorem commRingIsBaer_iff_annihilator_idempotent (A : Type*) [CommRing A] :
    PaperLib.CommRing.IsBaer A ↔ ∀ S : Set A,
      ∃ e : A, IsIdempotentElem e ∧ ∀ x : A, (∀ s ∈ S, x * s = 0) ↔ x * e = x :=
  PaperLib.CommRing.isBaer_iff

private noncomputable def baerSupIdempotent {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    (S : Set {e : A // IsIdempotentElem e}) : {e : A // IsIdempotentElem e} :=
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A)
    ((fun e : {e : A // IsIdempotentElem e} ↦ (e : A)) '' S)
  ⟨1 - Classical.choose h, (Classical.choose_spec h).1.one_sub⟩

private noncomputable def baerInfIdempotent {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    (S : Set {e : A // IsIdempotentElem e}) : {e : A // IsIdempotentElem e} :=
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A)
    ((fun e : {e : A // IsIdempotentElem e} ↦ 1 - (e : A)) '' S)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private theorem le_baerSupIdempotent {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    {S : Set {e : A // IsIdempotentElem e}} {e : {e : A // IsIdempotentElem e}} (he : e ∈ S) :
    e ≤ baerSupIdempotent S := by
  let T : Set A := (fun e : {e : A // IsIdempotentElem e} ↦ (e : A)) '' S
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A) T
  let f : A := Classical.choose h
  have hf_idem : IsIdempotentElem f := (Classical.choose_spec h).1
  have hf_char : ∀ x : A, (∀ s ∈ T, x * s = 0) ↔ x * f = x := (Classical.choose_spec h).2
  have hfe : f * (e : A) = 0 := (hf_char f).mpr hf_idem.eq (e : A) ⟨e, he, rfl⟩
  change (e : A) * (1 - f) = (e : A)
  rw [mul_sub, mul_one, mul_comm (e : A) f, hfe, sub_zero]

private theorem baerSupIdempotent_le {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    {S : Set {e : A // IsIdempotentElem e}} {v : {e : A // IsIdempotentElem e}}
    (hv : ∀ e ∈ S, e ≤ v) :
    baerSupIdempotent S ≤ v := by
  let T : Set A := (fun e : {e : A // IsIdempotentElem e} ↦ (e : A)) '' S
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A) T
  let f : A := Classical.choose h
  have hf_char : ∀ x : A, (∀ s ∈ T, x * s = 0) ↔ x * f = x := (Classical.choose_spec h).2
  have h1v_ann : ∀ s ∈ T, (1 - (v : A)) * s = 0 := by
    rintro s ⟨e, heS, rfl⟩
    have hev : (e : A) * (v : A) = (e : A) := hv e heS
    rw [sub_mul, one_mul, mul_comm (v : A) (e : A), hev, sub_self]
  have h1vf : (1 - (v : A)) * f = 1 - (v : A) := (hf_char (1 - (v : A))).mp h1v_ann
  change (1 - f) * (v : A) = 1 - f
  calc
    (1 - f) * (v : A) = (1 - f) + ((1 - (v : A)) * f - (1 - (v : A))) := by ring
    _ = (1 - f) + 0 := by rw [h1vf, sub_self]
    _ = 1 - f := add_zero _

private theorem baerInfIdempotent_le {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    {S : Set {e : A // IsIdempotentElem e}} {e : {e : A // IsIdempotentElem e}} (he : e ∈ S) :
    baerInfIdempotent S ≤ e := by
  let T : Set A := (fun e : {e : A // IsIdempotentElem e} ↦ 1 - (e : A)) '' S
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A) T
  let g : A := Classical.choose h
  have hg_idem : IsIdempotentElem g := (Classical.choose_spec h).1
  have hg_char : ∀ x : A, (∀ s ∈ T, x * s = 0) ↔ x * g = x := (Classical.choose_spec h).2
  have hg_ann : g * (1 - (e : A)) = 0 := (hg_char g).mpr hg_idem.eq (1 - (e : A)) ⟨e, he, rfl⟩
  change g * (e : A) = g
  calc
    g * (e : A) = g - g * (1 - (e : A)) := by ring
    _ = g - 0 := by rw [hg_ann]
    _ = g := sub_zero _

private theorem le_baerInfIdempotent {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A]
    {S : Set {e : A // IsIdempotentElem e}} {v : {e : A // IsIdempotentElem e}}
    (hv : ∀ e ∈ S, v ≤ e) :
    v ≤ baerInfIdempotent S := by
  let T : Set A := (fun e : {e : A // IsIdempotentElem e} ↦ 1 - (e : A)) '' S
  let h := PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A) T
  let g : A := Classical.choose h
  have hg_char : ∀ x : A, (∀ s ∈ T, x * s = 0) ↔ x * g = x := (Classical.choose_spec h).2
  have hv_ann : ∀ s ∈ T, (v : A) * s = 0 := by
    rintro s ⟨e, heS, rfl⟩
    have hve : (v : A) * (e : A) = (v : A) := hv e heS
    rw [mul_sub, mul_one, hve, sub_self]
  exact (hg_char (v : A)).mp hv_ann

section BaerCompleteBoolean

variable (A : Type*) [CommRing A] [PaperLib.CommRing.IsBaer A]

/-- For every commutative Baer ring `A`, the idempotent lattice `{e : A // IsIdempotentElem e}`
is a **complete Boolean algebra** (`CompleteBooleanAlgebra`). -/
@[instance_reducible]
noncomputable def completeBooleanAlgebraIdempotents :
    CompleteBooleanAlgebra {e : A // IsIdempotentElem e} where
  __ := (inferInstance : BooleanAlgebra {e : A // IsIdempotentElem e})
  sSup := baerSupIdempotent
  sInf := baerInfIdempotent
  isLUB_sSup _ := ⟨fun _ he ↦ le_baerSupIdempotent he, fun _ hv ↦ baerSupIdempotent_le hv⟩
  isGLB_sInf _ := ⟨fun _ he ↦ baerInfIdempotent_le he, fun _ hv ↦ le_baerInfIdempotent hv⟩

variable {A}

/-- Annihilator characterization of `sSup` in `completeBooleanAlgebraIdempotents A`:
`sSup S ≤ v` iff `1 - v` annihilates every element of `S` (equivalently `∀ e ∈ S, e ≤ v`). -/
theorem sSup_idempotents_le_iff (S : Set {e : A // IsIdempotentElem e})
    (v : {e : A // IsIdempotentElem e}) :
    @LE.le _ (completeBooleanAlgebraIdempotents A).toLE
      (@SupSet.sSup _ (completeBooleanAlgebraIdempotents A).toSupSet S) v ↔
      ∀ e ∈ S, (1 - (v : A)) * (e : A) = 0 := by
  let _ := completeBooleanAlgebraIdempotents A
  rw [sSup_le_iff]
  refine forall₂_congr fun e _ ↦ ?_
  change (e : A) * (v : A) = (e : A) ↔ (1 - (v : A)) * (e : A) = 0
  constructor
  · intro hev
    rw [sub_mul, one_mul, mul_comm (v : A) (e : A), hev, sub_self]
  · intro h
    calc
      (e : A) * (v : A) = (e : A) - (1 - (v : A)) * (e : A) := by ring
      _ = (e : A) - 0 := by rw [h]
      _ = (e : A) := sub_zero _

/-- Annihilator characterization of `sInf` in `completeBooleanAlgebraIdempotents A`:
`v ≤ sInf S` iff `v` annihilates `1 - e` for every `e ∈ S`. -/
theorem le_sInf_idempotents_iff (S : Set {e : A // IsIdempotentElem e})
    (v : {e : A // IsIdempotentElem e}) :
    @LE.le _ (completeBooleanAlgebraIdempotents A).toLE
      v (@InfSet.sInf _ (completeBooleanAlgebraIdempotents A).toInfSet S) ↔
      ∀ e ∈ S, (v : A) * (1 - (e : A)) = 0 := by
  let _ := completeBooleanAlgebraIdempotents A
  rw [le_sInf_iff]
  refine forall₂_congr fun e _ ↦ ?_
  change (v : A) * (e : A) = (v : A) ↔ (v : A) * (1 - (e : A)) = 0
  constructor
  · intro hve
    rw [mul_sub, mul_one, hve, sub_self]
  · intro h
    calc
      (v : A) * (e : A) = (v : A) - (v : A) * (1 - (e : A)) := by ring
      _ = (v : A) - 0 := by rw [h]
      _ = (v : A) := sub_zero _

end BaerCompleteBoolean

/-- For any reduced commutative ring `R`, the idempotents of `CommRing.CompleteQuotient R` form a
`CompleteBooleanAlgebra`. -/
@[instance_reducible]
noncomputable def completeQuotientIdempotentCompleteBooleanAlgebra (R : Type*) [CommRing R]
    [IsReduced R] :
    CompleteBooleanAlgebra {e : CommRing.CompleteQuotient R // IsIdempotentElem e} :=
  @completeBooleanAlgebraIdempotents (CommRing.CompleteQuotient R) inferInstance
    (completeQuotient_reduced_isBaer R)

/-- For any reduced commutative ring `R`, the idempotents of `CommRing.baerHull R` form a
`CompleteBooleanAlgebra`. -/
@[instance_reducible]
noncomputable def baerHullIdempotentCompleteBooleanAlgebra (R : Type*) [CommRing R]
    [IsReduced R] :
    CompleteBooleanAlgebra {e : CommRing.baerHull R // IsIdempotentElem e} :=
  completeBooleanAlgebraIdempotents (CommRing.baerHull R)

/-- For any commutative ring `R`, the idempotents of the Baer hull `CommRing.baerHull R` are in
canonical order isomorphism with the idempotents of `CommRing.CompleteQuotient R`. -/
noncomputable def baerHullIdempotentsOrderIsoCompleteQuotient (R : Type*) [CommRing R] :
    {e : CommRing.baerHull R // IsIdempotentElem e} ≃o
      {e : CommRing.CompleteQuotient R // IsIdempotentElem e} where
  toFun e := ⟨(e.1 : CommRing.CompleteQuotient R), Subtype.ext_iff.mp e.2⟩
  invFun e := ⟨⟨e.1, CommRing.baerHull.mem_of_isIdempotentElem e.2⟩, Subtype.ext e.2.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change (a.1 : CommRing.CompleteQuotient R) * (b.1 : CommRing.CompleteQuotient R) =
      (a.1 : CommRing.CompleteQuotient R) ↔ a ≤ b
    rw [← Subring.coe_mul, Subtype.coe_inj]
    rfl

/-- Over any commutative ring `A`, `TauCeti.centralIdempotents A` is in canonical bijection with
`{e : A // IsIdempotentElem e}`. -/
def centralIdempotentsEquivIdempotents (A : Type*) [CommRing A] :
    TauCeti.centralIdempotents A ≃ {e : A // IsIdempotentElem e} where
  toFun e := ⟨e.1, TauCeti.isIdempotentElem_of_mem_centralIdempotents e.2⟩
  invFun e := ⟨e.1, TauCeti.mem_centralIdempotents.mpr ⟨e.2,
    Subring.mem_center_iff.mpr fun x ↦ mul_comm x e.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any commutative Baer ring `A`, `TauCeti.centralIdempotents A` inherits a
`CompleteBooleanAlgebra` structure via `completeBooleanAlgebraIdempotents A`. -/
@[instance_reducible]
noncomputable def centralIdempotentsCompleteBooleanAlgebra (A : Type*) [CommRing A]
    [PaperLib.CommRing.IsBaer A] :
    CompleteBooleanAlgebra (TauCeti.centralIdempotents A) :=
  @Equiv.completeBooleanAlgebra _ _ (centralIdempotentsEquivIdempotents A)
    (completeBooleanAlgebraIdempotents A)

/-- Over any commutative Baer ring `A`, `TauCeti.centralIdempotents A` equipped with
`centralIdempotentsCompleteBooleanAlgebra A` is order-isomorphic to
`{e : A // IsIdempotentElem e}`. -/
noncomputable def centralIdempotentsOrderIsoIdempotents (A : Type*) [CommRing A]
    [PaperLib.CommRing.IsBaer A] :
    @OrderIso (TauCeti.centralIdempotents A) {e : A // IsIdempotentElem e}
      (centralIdempotentsCompleteBooleanAlgebra A).toLE inferInstance where
  toEquiv := centralIdempotentsEquivIdempotents A
  map_rel_iff' := Iff.rfl

end BaerBooleanLattice

/-! ### 4. Rational Completeness, Integral Closure, and Baer Hull Factorization -/

section IntegralClosureAndBaerHull

/-- A rationally complete reduced commutative ring `Q` admits no proper reduced rational
extensions: if `PaperLib.Algebra.IsRationalExt Q B` with `IsReduced B`, then `algebraMap Q B` is
surjective. -/
theorem rationallyComplete_surjective_of_isRationalExt {Q B : Type*} [CommRing Q] [IsReduced Q]
    [CommRing.IsRationallyComplete Q] [CommRing B] [Algebra Q B] [IsReduced B]
    (hB : PaperLib.Algebra.IsRationalExt Q B) :
    Function.Surjective (algebraMap Q B) := by
  intro b
  let I : Ideal Q :=
    { carrier := { a : Q | ∃ a' : Q, algebraMap Q B a * b = algebraMap Q B a' }
      add_mem' := by
        rintro x y ⟨x', hx'⟩ ⟨y', hy'⟩
        exact ⟨x' + y', by rw [map_add, add_mul, map_add, hx', hy']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨x', hx'⟩
        exact ⟨c * x', by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hx', ← map_mul]⟩ }
  have hI : Ideal.IsDenseIdeal I := by
    intro a ha
    by_contra ha0
    have hab_ne : algebraMap Q B a ≠ 0 := fun h0 ↦
      ha0 (hB.injective (h0.trans (map_zero _).symm))
    obtain ⟨r, c₁, c₂, hc₂0, hc₁, hc₂⟩ :=
      hB.exists_sq_mul_pair_mem (b₁ := b) (b₂ := algebraMap Q B a) hab_ne
    have ha_mul : a * r ^ 2 = 0 := ha (r ^ 2) ⟨c₁, hc₁⟩
    have hc₂0' : algebraMap Q B c₂ = 0 := by
      rw [← hc₂, ← map_mul, mul_comm, ha_mul, map_zero]
    exact hc₂0 (hB.injective (hc₂0'.trans (map_zero _).symm))
  let fFun : I → Q := fun x ↦ Classical.choose x.2
  have hfFun : ∀ x : I, algebraMap Q B x.1 * b = algebraMap Q B (fFun x) :=
    fun x ↦ Classical.choose_spec x.2
  let f : I →ₗ[Q] Q :=
    { toFun := fFun
      map_add' := fun x y ↦ hB.injective <| by
        rw [map_add, ← hfFun, ← hfFun, ← hfFun]
        change algebraMap Q B (x.1 + y.1) * b = _
        rw [map_add, add_mul]
      map_smul' := fun c x ↦ hB.injective <| by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [map_mul, ← hfFun, ← hfFun]
        change algebraMap Q B (c * x.1) * b = _
        rw [map_mul, mul_assoc] }
  let q_quot : CommRing.CompleteQuotient Q := CommRing.CompleteQuotient.mk ⟨I, hI, f⟩
  obtain ⟨q, hq⟩ := CommRing.IsRationallyComplete.surjective_algebraMap (B := Q) q_quot
  refine ⟨q, ?_⟩
  by_contra hdiff
  have hne : algebraMap Q B q - b ≠ 0 := sub_ne_zero.mpr hdiff
  obtain ⟨r, c, _, hc0, hrc⟩ := hB.exists_sq_mul_mem_and_ne_zero hne
  apply hc0
  apply hI c
  intro x hxI
  apply hB.injective
  rw [map_mul, map_zero, ← hrc]
  have hxq : x * q = f ⟨x, hxI⟩ := by
    apply (CommRing.CompleteQuotient.isRationalExt (A := Q)).injective
    rw [map_mul, hq]
    exact CommRing.CompleteQuotient.algebraMap_mul_mk_eq (p := ⟨I, hI, f⟩) hxI
  have hx_ann : algebraMap Q B x * (algebraMap Q B q - b) = 0 := by
    rw [mul_sub, ← map_mul, hxq, show f ⟨x, hxI⟩ = fFun ⟨x, hxI⟩ from rfl, hfFun ⟨x, hxI⟩, sub_self]
  calc
    (algebraMap Q B (r ^ 2) * (algebraMap Q B q - b)) * algebraMap Q B x
        = algebraMap Q B (r ^ 2) * (algebraMap Q B x * (algebraMap Q B q - b)) := by ring
    _ = 0 := by rw [hx_ann, mul_zero]

/-- If `Q` is reduced and rationally complete and `Q ↪ B` is a reduced rational extension, then
`algebraMap Q B` is bijective. -/
theorem rationallyComplete_bijective_of_isRationalExt {Q B : Type*} [CommRing Q] [IsReduced Q]
    [CommRing.IsRationallyComplete Q] [CommRing B] [Algebra Q B] [IsReduced B]
    (hB : PaperLib.Algebra.IsRationalExt Q B) :
    Function.Bijective (algebraMap Q B) :=
  ⟨hB.injective, rationallyComplete_surjective_of_isRationalExt hB⟩

/-- **Integral closure of `CompleteQuotient R` in every reduced rational extension**: if `R` is
reduced and `B` is any reduced rational extension of `CommRing.CompleteQuotient R`, then
`CommRing.CompleteQuotient R` is integrally closed in `B`. -/
theorem completeQuotient_reduced_integrallyClosed {R B : Type*} [CommRing R] [IsReduced R]
    [CommRing B] [Algebra (CommRing.CompleteQuotient R) B] [IsReduced B]
    (hB : PaperLib.Algebra.IsRationalExt (CommRing.CompleteQuotient R) B) :
    IsIntegrallyClosedIn (CommRing.CompleteQuotient R) B := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨hB.injective, fun {b} _ ↦ ?_⟩
  exact rationallyComplete_surjective_of_isRationalExt hB b

/-- Over a reduced commutative ring `R`, `integralClosure (CompleteQuotient R) B = ⊥` for every
reduced rational extension `B` of `CommRing.CompleteQuotient R`. -/
theorem completeQuotient_reduced_integralClosure_eq_bot {R B : Type*} [CommRing R] [IsReduced R]
    [CommRing B] [Algebra (CommRing.CompleteQuotient R) B] [IsReduced B]
    (hB : PaperLib.Algebra.IsRationalExt (CommRing.CompleteQuotient R) B) :
    integralClosure (CommRing.CompleteQuotient R) B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨q, rfl⟩ :=
    (isIntegrallyClosedIn_iff.mp (completeQuotient_reduced_integrallyClosed hB)).2 hx
  exact Algebra.mem_bot.mpr ⟨q, rfl⟩

/-- For any reduced commutative ring `R`, `CommRing.CompleteQuotient R` is integrally closed
(`IsIntegrallyClosed`). -/
theorem completeQuotient_reduced_isIntegrallyClosed (R : Type*) [CommRing R] [IsReduced R] :
    IsIntegrallyClosed (CommRing.CompleteQuotient R) := by
  have : IsReduced (FractionRing (CommRing.CompleteQuotient R)) :=
    IsLocalization.isReduced (nonZeroDivisors (CommRing.CompleteQuotient R))
      (FractionRing (CommRing.CompleteQuotient R))
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := CommRing.CompleteQuotient R)
    (FractionRing (CommRing.CompleteQuotient R))).mpr
    (completeQuotient_reduced_integrallyClosed
      (PaperLib.Algebra.isRationalExt_fractionRing (CommRing.CompleteQuotient R)))

section BaerHullIntegralFactorization

variable (R : Type*) [CommRing R]

/-- Canonical `R`-algebra inclusion `CommRing.baerHull R →ₐ[R] CommRing.CompleteQuotient R`. -/
@[expose]
noncomputable def baerHullToCompleteQuotientAlgHom :
    CommRing.baerHull R →ₐ[R] CommRing.CompleteQuotient R where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Stein factorization of the Baer hull `CommRing.baerHull R` into the integral closure
`integralClosure R (CommRing.CompleteQuotient R)` via `AlgHom.codRestrict`. -/
noncomputable def baerHullToIntegralClosure :
    CommRing.baerHull R →ₐ[R] integralClosure R (CommRing.CompleteQuotient R) :=
  (baerHullToCompleteQuotientAlgHom R).codRestrict
    (integralClosure R (CommRing.CompleteQuotient R)) fun x ↦
      IsIntegral.map (R := R) (A := R) (baerHullToCompleteQuotientAlgHom R)
        ((CommRing.baerHull.isIntegral R).isIntegral x)

/-- Factoring `baerHullToIntegralClosure R` through `(integralClosure R _).val` recovers
`baerHullToCompleteQuotientAlgHom R`. -/
@[simp]
theorem baerHull_val_comp_toIntegralClosure :
    (integralClosure R (CommRing.CompleteQuotient R)).val.comp (baerHullToIntegralClosure R) =
      baerHullToCompleteQuotientAlgHom R := by
  ext x
  dsimp [baerHullToIntegralClosure]
  rfl

/-- The canonical embedding `baerHullToIntegralClosure R` is injective. -/
theorem baerHullToIntegralClosure_injective :
    Function.Injective (baerHullToIntegralClosure R) := by
  intro x y hxy
  apply Subtype.ext
  have hval := congrArg (fun z : integralClosure R (CommRing.CompleteQuotient R) ↦
    (z : CommRing.CompleteQuotient R)) hxy
  change (x : CommRing.CompleteQuotient R) = (y : CommRing.CompleteQuotient R) at hval
  exact hval

/-- If `R` is integrally closed in `CommRing.CompleteQuotient R`, then every element of
`CommRing.baerHull R` already lies in the image of `R`. -/
theorem baerHull_eq_bot_of_isIntegrallyClosedIn
    [IsIntegrallyClosedIn R (CommRing.CompleteQuotient R)] :
    CommRing.baerHull R = (algebraMap R (CommRing.CompleteQuotient R)).range := by
  have hbot : integralClosure R (CommRing.CompleteQuotient R) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := (isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn R (CommRing.CompleteQuotient R))).2 hx
    exact Algebra.mem_bot.mpr ⟨r, rfl⟩
  apply le_antisymm
  · intro x hx
    have hx_int : x ∈ integralClosure R (CommRing.CompleteQuotient R) := by
      have hx' := (baerHullToIntegralClosure R ⟨x, hx⟩).2
      change ((baerHullToIntegralClosure R ⟨x, hx⟩ :
        integralClosure R (CommRing.CompleteQuotient R)) : CommRing.CompleteQuotient R) ∈
        integralClosure R (CommRing.CompleteQuotient R)
      exact hx'
    rw [hbot, Algebra.mem_bot] at hx_int
    obtain ⟨r, hr⟩ := hx_int
    exact ⟨r, hr⟩
  · exact Subring.le_adjoinAllIdempotents _

end BaerHullIntegralFactorization

end IntegralClosureAndBaerHull

/-! ### 5. Infinite Product and Boolean Witnesses (`∏ 𝔽₂` and `ℤ^ℕ ⊂ ℚ^ℕ`) -/

section InfiniteProductWitnesses

/-- Every arbitrary direct product `∀ i, K i` of fields is rationally complete
(`CommRing.IsRationallyComplete`). -/
theorem pi_field_isRationallyComplete (ι : Type*) (K : ι → Type*) [∀ i, Field (K i)] :
    CommRing.IsRationallyComplete (∀ i, K i) := by
  classical
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  let e : ι → ∀ j, K j := fun i ↦ Pi.single i (1 : K i)
  have hsingle : ∀ i : ι, e i ∈ p.ideal := by
    intro i
    have hne : e i ≠ 0 := by
      intro h0
      exact one_ne_zero (α := K i) (by simpa [e] using congrFun h0 i)
    have hex : ∃ x ∈ p.ideal, e i * x ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hne (p.isDense (e i) fun x hx ↦ hnot x hx)
    obtain ⟨x, hx, hmul_ne⟩ := hex
    have hxi : x i ≠ 0 := by
      intro h0
      apply hmul_ne
      ext j
      by_cases hj : j = i
      · subst hj
        simp [e, h0]
      · simp [e, hj]
    have hmul : (Pi.single i (x i)⁻¹ : ∀ j, K j) * x = e i := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [e, inv_mul_cancel₀ hxi]
      · simp [e, hj]
    rw [← hmul]
    exact p.ideal.mul_mem_left _ hx
  let b : ∀ i, K i := fun i ↦ (p.toLinearMap ⟨e i, hsingle i⟩) i
  refine ⟨b, ?_⟩
  symm
  apply Quotient.sound
  intro x hx₁ _
  change p.toLinearMap ⟨x, hx₁⟩ = b * x
  ext i
  let xi : ∀ j, K j := Pi.single i (x i)
  have h1 : (e i • (⟨x, hx₁⟩ : p.ideal)) = (xi • (⟨e i, hsingle i⟩ : p.ideal)) := by
    apply Subtype.ext
    ext j
    change e i j * x j = xi j * e i j
    by_cases hj : j = i
    · subst hj
      simp [e, xi]
    · simp [e, xi, hj]
  have h2 := congrArg (fun z : ∀ j, K j ↦ z i)
    ((map_smul p.toLinearMap (e i) ⟨x, hx₁⟩).symm.trans
      ((congrArg p.toLinearMap h1).trans
        (map_smul p.toLinearMap xi ⟨e i, hsingle i⟩)))
  change (e i * p.toLinearMap ⟨x, hx₁⟩) i = (xi * p.toLinearMap ⟨e i, hsingle i⟩) i at h2
  simpa [b, e, xi, mul_comm] using h2

/-- The Boolean subring of eventually constant sequences `ℕ → ZMod 2` (equivalently, finite and
cofinite subsets of `ℕ`). -/
@[expose]
def eventuallyConstBoolSubring : Subring (ℕ → ZMod 2) where
  carrier := {f | ∃ N : ℕ, ∃ c : ZMod 2, ∀ n ≥ N, f n = c}
  zero_mem' := ⟨0, 0, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, 1, fun _ _ ↦ rfl⟩
  neg_mem' := fun ⟨N, c, hc⟩ ↦ ⟨N, -c, fun n hn ↦ by simp [hc n hn]⟩
  add_mem' := fun ⟨N₁, c₁, hc₁⟩ ⟨N₂, c₂, hc₂⟩ ↦ ⟨max N₁ N₂, c₁ + c₂, fun n hn ↦ by
    simp [hc₁ n (le_of_max_le_left hn), hc₂ n (le_of_max_le_right hn)]⟩
  mul_mem' := fun ⟨N₁, c₁, hc₁⟩ ⟨N₂, c₂, hc₂⟩ ↦ ⟨max N₁ N₂, c₁ * c₂, fun n hn ↦ by
    simp [hc₁ n (le_of_max_le_left hn), hc₂ n (le_of_max_le_right hn)]⟩

/-- Membership characterization for `eventuallyConstBoolSubring`. -/
@[simp, grind =]
theorem mem_eventuallyConstBoolSubring_iff {f : ℕ → ZMod 2} :
    f ∈ eventuallyConstBoolSubring ↔ ∃ N : ℕ, ∃ c : ZMod 2, ∀ n ≥ N, f n = c :=
  Iff.rfl

/-- Every element of `eventuallyConstBoolSubring` is idempotent (so it is a Boolean ring). -/
theorem eventuallyConstBoolSubring_isBoolean (x : eventuallyConstBoolSubring) :
    IsIdempotentElem x := by
  apply Subtype.ext
  ext n
  change x.1 n * x.1 n = x.1 n
  have h : ∀ y : ZMod 2, y * y = y := by decide
  exact h (x.1 n)

private lemma single_mem_eventuallyConstBoolSubring (n : ℕ) :
    Pi.single n (1 : ZMod 2) ∈ eventuallyConstBoolSubring :=
  ⟨n + 1, 0, fun m hm ↦ Pi.single_eq_of_ne (by omega) _⟩

/-- The inclusion `eventuallyConstBoolSubring ↪ (ℕ → ZMod 2)` is a rational extension. -/
theorem eventuallyConstBoolSubring_isRationalExt_natPiZModTwo :
    PaperLib.Algebra.IsRationalExt eventuallyConstBoolSubring (ℕ → ZMod 2) where
  injective := Subtype.val_injective
  exists_mul_mem b₁ b₂ hb₂ := by
    have hex : ∃ n : ℕ, b₂ n ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hb₂ (funext hnot)
    obtain ⟨n₀, hn₀⟩ := hex
    let a : eventuallyConstBoolSubring :=
      ⟨Pi.single n₀ 1, single_mem_eventuallyConstBoolSubring n₀⟩
    let a' : eventuallyConstBoolSubring :=
      ⟨Pi.single n₀ (b₁ n₀), ⟨n₀ + 1, 0, fun m hm ↦ Pi.single_eq_of_ne (by omega) _⟩⟩
    refine ⟨a, ⟨a', ?_⟩, ?_⟩
    · ext m
      change (a.1 m) * b₁ m = a'.1 m
      by_cases hm : m = n₀
      · subst hm
        simp [a, a']
      · simp [a, a', hm]
    · intro h0
      apply hn₀
      have hn0' := congrFun h0 n₀
      change a.1 n₀ * b₂ n₀ = 0 at hn0'
      simpa [a] using hn0'

/-- Canonical ring isomorphism between `CommRing.CompleteQuotient eventuallyConstBoolSubring`
and the infinite Boolean product `ℕ → ZMod 2`. -/
noncomputable def eventuallyConstBoolSubringCompleteQuotientEquiv :
    CommRing.CompleteQuotient eventuallyConstBoolSubring ≃+* (ℕ → ZMod 2) := by
  have : CommRing.IsRationallyComplete (ℕ → ZMod 2) :=
    pi_field_isRationallyComplete ℕ (fun _ ↦ ZMod 2)
  have h1 : CommRing.CompleteQuotient eventuallyConstBoolSubring ≃+*
      CommRing.CompleteQuotient (ℕ → ZMod 2) :=
    CommRing.completeQuotientEquivOfIsRationalExt
      eventuallyConstBoolSubring_isRationalExt_natPiZModTwo
  exact h1.trans (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ZMod 2)).symm

/-- **Infinite Boolean product separation witness**: for `B = eventuallyConstBoolSubring` inside
`∏_{n ∈ ℕ} 𝔽₂`, every non-zero-divisor of `B` is `1`, so `Tot(B) ≅ B`, whereas `Q_max(B)` is the
uncountable full infinite Boolean product `ℕ → ZMod 2`, giving a strict inclusion
`Tot(B) ⊊ Q_max(B)`. -/
theorem infiniteBooleanProd_completeQuot_witness :
    Nonempty (CommRing.CompleteQuotient eventuallyConstBoolSubring ≃+* (ℕ → ZMod 2)) ∧
      Function.Bijective (algebraMap eventuallyConstBoolSubring
        (FractionRing eventuallyConstBoolSubring)) ∧
      ¬ Function.Surjective
        (CommRing.fractionRingToCompleteQuotient eventuallyConstBoolSubring) := by
  have hbij : Function.Bijective
      (algebraMap eventuallyConstBoolSubring (FractionRing eventuallyConstBoolSubring)) := by
    refine ⟨IsFractionRing.injective eventuallyConstBoolSubring _, fun x ↦ ?_⟩
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hxs⟩ := IsLocalization.surj
      (nonZeroDivisors eventuallyConstBoolSubring) x
    have hs1 : s = 1 := by
      have hmul : s * (1 - s) = 0 := by
        rw [mul_sub, mul_one, (eventuallyConstBoolSubring_isBoolean s).eq, sub_self]
      have h1s : 1 - s = 0 := (mem_nonZeroDivisors_iff.mp hs).1 (1 - s) hmul
      exact (sub_eq_zero.mp h1s).symm
    subst hs1
    refine ⟨a, ?_⟩
    simpa using hxs.symm
  refine ⟨⟨eventuallyConstBoolSubringCompleteQuotientEquiv⟩, hbij, fun hsurj ↦ ?_⟩
  let alt : ℕ → ZMod 2 := fun n ↦ ((n % 2 : ℕ) : ZMod 2)
  obtain ⟨y, hy⟩ := hsurj (eventuallyConstBoolSubringCompleteQuotientEquiv.symm alt)
  obtain ⟨b, rfl⟩ := hbij.2 y
  have hb_eq : eventuallyConstBoolSubringCompleteQuotientEquiv
      (CommRing.fractionRingToCompleteQuotient eventuallyConstBoolSubring
        (algebraMap eventuallyConstBoolSubring (FractionRing eventuallyConstBoolSubring) b)) =
      alt := by
    rw [hy, eventuallyConstBoolSubringCompleteQuotientEquiv.apply_symm_apply]
  have halg : eventuallyConstBoolSubringCompleteQuotientEquiv
      (CommRing.fractionRingToCompleteQuotient eventuallyConstBoolSubring
        (algebraMap eventuallyConstBoolSubring (FractionRing eventuallyConstBoolSubring) b)) =
      (b : ℕ → ZMod 2) := by
    have : CommRing.IsRationallyComplete (ℕ → ZMod 2) :=
      pi_field_isRationallyComplete ℕ (fun _ ↦ ZMod 2)
    rw [AlgHom.commutes]
    dsimp [eventuallyConstBoolSubringCompleteQuotientEquiv]
    rw [CommRing.completeQuotientEquivOfIsRationalExt_algebraMap]
    change (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ZMod 2)).symm
      (algebraMap (ℕ → ZMod 2) (CommRing.CompleteQuotient (ℕ → ZMod 2)) (b : ℕ → ZMod 2)) = _
    exact (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ZMod 2)).symm_apply_apply _
  rw [halg] at hb_eq
  obtain ⟨N, c, hc⟩ := mem_eventuallyConstBoolSubring_iff.mp b.2
  have h2n : (b : ℕ → ZMod 2) (2 * N) = c := hc (2 * N) (by omega)
  have h2n1 : (b : ℕ → ZMod 2) (2 * N + 1) = c := hc (2 * N + 1) (by omega)
  have hdiff : alt (2 * N) = alt (2 * N + 1) := by
    rw [← hb_eq, h2n, h2n1]
  simp [alt] at hdiff

/-- Canonical ring isomorphism `CommRing.CompleteQuotient (ℕ → ℤ) ≃+* (ℕ → ℚ)`. -/
noncomputable def natPiIntCompleteQuotientEquivNatPiRat :
    CommRing.CompleteQuotient (ℕ → ℤ) ≃+* (ℕ → ℚ) := by
  let hom : (ℕ → ℤ) →+* (ℕ → ℚ) :=
    { toFun := fun f n ↦ (f n : ℚ)
      map_one' := funext fun _ ↦ Int.cast_one
      map_mul' := fun _ _ ↦ funext fun _ ↦ Int.cast_mul _ _
      map_zero' := funext fun _ ↦ Int.cast_zero
      map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _ }
  let _ : Algebra (ℕ → ℤ) (ℕ → ℚ) := hom.toAlgebra
  let _ : CommRing.IsRationallyComplete (ℕ → ℚ) := pi_field_isRationallyComplete ℕ (fun _ ↦ ℚ)
  have hrat : PaperLib.Algebra.IsRationalExt (ℕ → ℤ) (ℕ → ℚ) :=
    { injective := fun f g hfg ↦ funext fun n ↦
        Int.cast_injective (α := ℚ) (congrFun hfg n)
      exists_mul_mem := fun b₁ b₂ hb₂ ↦ by
        have hex : ∃ n : ℕ, b₂ n ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hb₂ (funext hnot)
        obtain ⟨n₀, hn₀⟩ := hex
        let a : ℕ → ℤ := Pi.single n₀ ((b₁ n₀).den : ℤ)
        let a' : ℕ → ℤ := Pi.single n₀ (b₁ n₀).num
        refine ⟨a, ⟨a', ?_⟩, ?_⟩
        · ext m
          change ((a m : ℤ) : ℚ) * b₁ m = ((a' m : ℤ) : ℚ)
          by_cases hm : m = n₀
          · subst hm
            simp only [a, a', Pi.single_eq_same, Int.cast_natCast]
            rw [mul_comm]
            exact Rat.mul_den_eq_num (b₁ m)
          · simp [a, a', hm]
        · intro h0
          apply hn₀
          have hn0' := congrFun h0 n₀
          change ((a n₀ : ℤ) : ℚ) * b₂ n₀ = 0 at hn0'
          simp only [a, Pi.single_eq_same, Int.cast_natCast] at hn0'
          have hden : ((b₁ n₀).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b₁ n₀).den_nz
          exact (mul_eq_zero.mp hn0').resolve_left hden }
  exact (CommRing.completeQuotientEquivOfIsRationalExt hrat).trans
    (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm

/-- `ℤ^ℕ` (`ℕ → ℤ`) is not rationally complete (`¬ CommRing.IsRationallyComplete (ℕ → ℤ)`), as
`(fun n ↦ (1 / 2 : ℚ))` lies in `Q_max(ℤ^ℕ) ≃ ℚ^ℕ` outside `ℤ^ℕ`. -/
theorem natPiInt_not_isRationallyComplete : ¬ CommRing.IsRationallyComplete (ℕ → ℤ) := by
  intro hrc
  let half : ℕ → ℚ := fun _ ↦ (1 / 2 : ℚ)
  obtain ⟨f, hf⟩ := hrc.surjective_algebraMap (natPiIntCompleteQuotientEquivNatPiRat.symm half)
  have hcast : natPiIntCompleteQuotientEquivNatPiRat
      (algebraMap (ℕ → ℤ) (CommRing.CompleteQuotient (ℕ → ℤ)) f) =
      fun n ↦ (f n : ℚ) := by
    let hom : (ℕ → ℤ) →+* (ℕ → ℚ) :=
      { toFun := fun f n ↦ (f n : ℚ)
        map_one' := funext fun _ ↦ Int.cast_one
        map_mul' := fun _ _ ↦ funext fun _ ↦ Int.cast_mul _ _
        map_zero' := funext fun _ ↦ Int.cast_zero
        map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _ }
    let _ : Algebra (ℕ → ℤ) (ℕ → ℚ) := hom.toAlgebra
    let _ : CommRing.IsRationallyComplete (ℕ → ℚ) :=
      pi_field_isRationallyComplete ℕ (fun _ ↦ ℚ)
    dsimp [natPiIntCompleteQuotientEquivNatPiRat]
    rw [CommRing.completeQuotientEquivOfIsRationalExt_algebraMap]
    change (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm
      (algebraMap (ℕ → ℚ) (CommRing.CompleteQuotient (ℕ → ℚ)) (fun n ↦ (f n : ℚ))) = _
    exact (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm_apply_apply _
  have hval : (fun n ↦ (f n : ℚ)) = half := by
    rw [← hcast, hf, natPiIntCompleteQuotientEquivNatPiRat.apply_symm_apply]
  have h0 : (f 0 : ℚ) = 1 / 2 := congrFun hval 0
  have hmul : 2 * f 0 = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (f 0 : ℚ) = 1)
  omega

/-- For the full product `ℕ → ℤ`, every denominator in `ℕ → ℚ` clears coordinatewise at a
non-zero-divisor `s n = (q n).den`, so `FractionRing (ℕ → ℤ)` already surjects onto
`CommRing.CompleteQuotient (ℕ → ℤ)`. -/
theorem natPiInt_fractionRing_bijective_completeQuotient :
    Function.Bijective (CommRing.fractionRingToCompleteQuotient (ℕ → ℤ)) := by
  refine ⟨CommRing.fractionRingToCompleteQuotient_injective (ℕ → ℤ), fun q ↦ ?_⟩
  let f : ℕ → ℚ := natPiIntCompleteQuotientEquivNatPiRat q
  let a : ℕ → ℤ := fun n ↦ (f n).num
  let s : ℕ → ℤ := fun n ↦ ((f n).den : ℤ)
  have hs_nzd : s ∈ nonZeroDivisors (ℕ → ℤ) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro t ht
    ext n
    have htn : t n * ((f n).den : ℤ) = 0 := congrFun ht n
    have hden0 : ((f n).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (f n).den_nz
    exact (mul_eq_zero.mp htn).resolve_right hden0
  let x : FractionRing (ℕ → ℤ) := IsLocalization.mk' (FractionRing (ℕ → ℤ)) a ⟨s, hs_nzd⟩
  refine ⟨x, ?_⟩
  have hx_eq : algebraMap (ℕ → ℤ) (FractionRing (ℕ → ℤ)) s * x =
      algebraMap (ℕ → ℤ) (FractionRing (ℕ → ℤ)) a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (FractionRing (ℕ → ℤ)) a ⟨s, hs_nzd⟩
  have hfx : algebraMap (ℕ → ℤ) (CommRing.CompleteQuotient (ℕ → ℤ)) s *
      CommRing.fractionRingToCompleteQuotient (ℕ → ℤ) x =
      algebraMap (ℕ → ℤ) (CommRing.CompleteQuotient (ℕ → ℤ)) a := by
    have h1 := congrArg (CommRing.fractionRingToCompleteQuotient (ℕ → ℤ)) hx_eq
    simpa [map_mul, AlgHom.commutes] using h1
  have hf_eq : natPiIntCompleteQuotientEquivNatPiRat
      (CommRing.fractionRingToCompleteQuotient (ℕ → ℤ) x) = f := by
    let hom : (ℕ → ℤ) →+* (ℕ → ℚ) :=
      { toFun := fun f n ↦ (f n : ℚ)
        map_one' := funext fun _ ↦ Int.cast_one
        map_mul' := fun _ _ ↦ funext fun _ ↦ Int.cast_mul _ _
        map_zero' := funext fun _ ↦ Int.cast_zero
        map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _ }
    let _ : Algebra (ℕ → ℤ) (ℕ → ℚ) := hom.toAlgebra
    let _ : CommRing.IsRationallyComplete (ℕ → ℚ) :=
      pi_field_isRationallyComplete ℕ (fun _ ↦ ℚ)
    have map_alg : ∀ z : ℕ → ℤ,
        natPiIntCompleteQuotientEquivNatPiRat
          (algebraMap (ℕ → ℤ) (CommRing.CompleteQuotient (ℕ → ℤ)) z) = fun n ↦ (z n : ℚ) := by
      intro z
      dsimp [natPiIntCompleteQuotientEquivNatPiRat]
      rw [CommRing.completeQuotientEquivOfIsRationalExt_algebraMap]
      change (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm
        (algebraMap (ℕ → ℚ) (CommRing.CompleteQuotient (ℕ → ℚ)) (fun n ↦ (z n : ℚ))) = _
      exact (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm_apply_apply _
    have hmul := congrArg natPiIntCompleteQuotientEquivNatPiRat hfx
    rw [map_mul, map_alg s, map_alg a] at hmul
    ext n
    have hmul_n := congrFun hmul n
    have hden_ne : ((f n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f n).den_nz
    have hfrac : ((f n).den : ℚ) * f n = ((f n).num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (f n)
    apply mul_left_cancel₀ hden_ne
    simp only [Pi.mul_apply, s, a, Int.cast_natCast] at hmul_n ⊢
    exact hmul_n.trans hfrac.symm
  exact natPiIntCompleteQuotientEquivNatPiRat.injective hf_eq

/-- The subring of eventually constant integer sequences inside `ℤ^ℕ`. -/
@[expose]
def eventuallyConstIntSubring : Subring (ℕ → ℤ) where
  carrier := {f | ∃ N : ℕ, ∃ c : ℤ, ∀ n ≥ N, f n = c}
  zero_mem' := ⟨0, 0, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, 1, fun _ _ ↦ rfl⟩
  neg_mem' := fun ⟨N, c, hc⟩ ↦ ⟨N, -c, fun n hn ↦ by simp [hc n hn]⟩
  add_mem' := fun ⟨N₁, c₁, hc₁⟩ ⟨N₂, c₂, hc₂⟩ ↦ ⟨max N₁ N₂, c₁ + c₂, fun n hn ↦ by
    simp [hc₁ n (le_of_max_le_left hn), hc₂ n (le_of_max_le_right hn)]⟩
  mul_mem' := fun ⟨N₁, c₁, hc₁⟩ ⟨N₂, c₂, hc₂⟩ ↦ ⟨max N₁ N₂, c₁ * c₂, fun n hn ↦ by
    simp [hc₁ n (le_of_max_le_left hn), hc₂ n (le_of_max_le_right hn)]⟩

/-- Membership characterization for `eventuallyConstIntSubring`. -/
@[simp, grind =]
theorem mem_eventuallyConstIntSubring_iff {f : ℕ → ℤ} :
    f ∈ eventuallyConstIntSubring ↔ ∃ N : ℕ, ∃ c : ℤ, ∀ n ≥ N, f n = c :=
  Iff.rfl

/-- Canonical ring isomorphism `CommRing.CompleteQuotient eventuallyConstIntSubring ≃+* (ℕ → ℚ)`. -/
noncomputable def eventuallyConstIntSubringCompleteQuotientEquiv :
    CommRing.CompleteQuotient eventuallyConstIntSubring ≃+* (ℕ → ℚ) := by
  let hom : eventuallyConstIntSubring →+* (ℕ → ℚ) :=
    { toFun := fun f n ↦ (f.1 n : ℚ)
      map_one' := funext fun _ ↦ Int.cast_one
      map_mul' := fun _ _ ↦ funext fun _ ↦ Int.cast_mul _ _
      map_zero' := funext fun _ ↦ Int.cast_zero
      map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _ }
  let _ : Algebra eventuallyConstIntSubring (ℕ → ℚ) := hom.toAlgebra
  let _ : CommRing.IsRationallyComplete (ℕ → ℚ) := pi_field_isRationallyComplete ℕ (fun _ ↦ ℚ)
  have hrat : PaperLib.Algebra.IsRationalExt eventuallyConstIntSubring (ℕ → ℚ) :=
    { injective := fun f g hfg ↦ Subtype.ext <| funext fun n ↦
        Int.cast_injective (α := ℚ) (congrFun hfg n)
      exists_mul_mem := fun b₁ b₂ hb₂ ↦ by
        have hex : ∃ n : ℕ, b₂ n ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hb₂ (funext hnot)
        obtain ⟨n₀, hn₀⟩ := hex
        let a : eventuallyConstIntSubring :=
          ⟨Pi.single n₀ ((b₁ n₀).den : ℤ),
            ⟨n₀ + 1, 0, fun m hm ↦ Pi.single_eq_of_ne (by omega) _⟩⟩
        let a' : eventuallyConstIntSubring :=
          ⟨Pi.single n₀ (b₁ n₀).num,
            ⟨n₀ + 1, 0, fun m hm ↦ Pi.single_eq_of_ne (by omega) _⟩⟩
        refine ⟨a, ⟨a', ?_⟩, ?_⟩
        · ext m
          change (((a.1 m : ℤ) : ℚ) * b₁ m) = ((a'.1 m : ℤ) : ℚ)
          by_cases hm : m = n₀
          · subst hm
            simp only [a, a', Pi.single_eq_same, Int.cast_natCast]
            rw [mul_comm]
            exact Rat.mul_den_eq_num (b₁ m)
          · simp [a, a', hm]
        · intro h0
          apply hn₀
          have hn0' := congrFun h0 n₀
          change ((a.1 n₀ : ℤ) : ℚ) * b₂ n₀ = 0 at hn0'
          simp only [a, Pi.single_eq_same, Int.cast_natCast] at hn0'
          have hden : ((b₁ n₀).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b₁ n₀).den_nz
          exact (mul_eq_zero.mp hn0').resolve_left hden }
  exact (CommRing.completeQuotientEquivOfIsRationalExt hrat).trans
    (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm

/-- For `R = eventuallyConstIntSubring ≤ ℤ^ℕ` inside `ℚ^ℕ`, `Q_max(R) ≃+* ℚ^ℕ` while
`Tot(R) ⊊ Q_max(R)` strictly (witnessed by `(n ↦ n % 2)`). -/
theorem eventuallyConstIntSubring_totalFrac_strict_completeQuot :
    Nonempty (CommRing.CompleteQuotient eventuallyConstIntSubring ≃+* (ℕ → ℚ)) ∧
      ¬ Function.Surjective (CommRing.fractionRingToCompleteQuotient eventuallyConstIntSubring)
        := by
  refine ⟨⟨eventuallyConstIntSubringCompleteQuotientEquiv⟩, fun hsurj ↦ ?_⟩
  let alt : ℕ → ℚ := fun n ↦ if n % 2 = 0 then 0 else 1
  obtain ⟨x, hx⟩ := hsurj (eventuallyConstIntSubringCompleteQuotientEquiv.symm alt)
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors eventuallyConstIntSubring) x
  let hom : eventuallyConstIntSubring →+* (ℕ → ℚ) :=
    { toFun := fun f n ↦ (f.1 n : ℚ)
      map_one' := funext fun _ ↦ Int.cast_one
      map_mul' := fun _ _ ↦ funext fun _ ↦ Int.cast_mul _ _
      map_zero' := funext fun _ ↦ Int.cast_zero
      map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _ }
  let _ : Algebra eventuallyConstIntSubring (ℕ → ℚ) := hom.toAlgebra
  let _ : CommRing.IsRationallyComplete (ℕ → ℚ) :=
    pi_field_isRationallyComplete ℕ (fun _ ↦ ℚ)
  have hmap : ∀ z : eventuallyConstIntSubring,
      eventuallyConstIntSubringCompleteQuotientEquiv
        (algebraMap eventuallyConstIntSubring
          (CommRing.CompleteQuotient eventuallyConstIntSubring) z) =
        fun n ↦ (z.1 n : ℚ) := by
    intro z
    dsimp [eventuallyConstIntSubringCompleteQuotientEquiv]
    rw [CommRing.completeQuotientEquivOfIsRationalExt_algebraMap]
    change (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm
      (algebraMap (ℕ → ℚ) (CommRing.CompleteQuotient (ℕ → ℚ)) (fun n ↦ (z.1 n : ℚ))) = _
    exact (CommRing.IsRationallyComplete.equivCompleteQuotient (ℕ → ℚ)).symm_apply_apply _
  have hmul_x := congrArg (CommRing.fractionRingToCompleteQuotient eventuallyConstIntSubring) hxs
  rw [map_mul, AlgHom.commutes, AlgHom.commutes, hx] at hmul_x
  have hmul_q := congrArg eventuallyConstIntSubringCompleteQuotientEquiv hmul_x
  rw [map_mul, eventuallyConstIntSubringCompleteQuotientEquiv.apply_symm_apply,
    hmap s.1, hmap a] at hmul_q
  obtain ⟨Na, ca, hca⟩ := mem_eventuallyConstIntSubring_iff.mp a.2
  obtain ⟨Ns, cs, hcs⟩ := mem_eventuallyConstIntSubring_iff.mp s.1.2
  let N := max Na Ns
  have hcs_ne : cs ≠ 0 := by
    intro hcs0
    have hs_eq0 : ∀ n ≥ N, s.1.1 n = 0 := fun n hn ↦ by
      rw [hcs n (le_trans (le_max_right Na Ns) hn), hcs0]
    let t : eventuallyConstIntSubring :=
      ⟨Pi.single N 1, ⟨N + 1, 0, fun m hm ↦ Pi.single_eq_of_ne (by omega) _⟩⟩
    have ht_mul : t * s.1 = 0 := by
      apply Subtype.ext
      ext n
      by_cases hn : n = N
      · subst hn
        simp [t, hs_eq0 N le_rfl]
      · simp [t, hn]
    have ht0 := (mem_nonZeroDivisors_iff.mp s.2).2 t ht_mul
    have h10 : (1 : ℤ) = 0 := by
      simpa [t] using congrFun (congrArg Subtype.val ht0) N
    exact one_ne_zero h10
  have heven : alt (2 * N) * (cs : ℚ) = (ca : ℚ) := by
    have h2N := congrFun hmul_q (2 * N)
    dsimp only [Pi.mul_apply] at h2N
    rwa [hca (2 * N) (by omega), hcs (2 * N) (by omega)] at h2N
  have hodd : alt (2 * N + 1) * (cs : ℚ) = (ca : ℚ) := by
    have h2N1 := congrFun hmul_q (2 * N + 1)
    dsimp only [Pi.mul_apply] at h2N1
    rwa [hca (2 * N + 1) (by omega), hcs (2 * N + 1) (by omega)] at h2N1
  have h0_eq : (0 : ℚ) = (ca : ℚ) := by
    simpa [alt, Nat.mul_mod_right] using heven
  have h1_eq : (cs : ℚ) = (ca : ℚ) := by
    simpa [alt, Nat.add_mod] using hodd
  have hcs_q0 : (cs : ℚ) = 0 := h1_eq.trans h0_eq.symm
  exact hcs_ne (Int.cast_eq_zero.mp hcs_q0)

end InfiniteProductWitnesses

end RingTheory.UtumiStorrerBaerInterop
