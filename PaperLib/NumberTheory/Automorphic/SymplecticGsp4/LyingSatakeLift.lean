/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integral Hecke Specialization Lift and Unit-Satake Temperedness

Establishes Cohen--Seidenberg kernel matching and algebraic-closure field extension for complex
specializations of the integral spinor Hecke subalgebra attached to a finite spinor trace family,
together with assembly of unit-circle Satake temperedness under standard Lean axioms.

## Main definitions

* `IsTemperedSpinorFamily`: unit-circle Satake Ramanujan-temperedness predicate for a
  `SpinorPacketFamily`.

## Main results

* `isTemperedSpinorFamily_of_unitSatakeQuadruple`: unpacks `IsUnitSatakeQuadruple` witnesses across
  unramified primes and complex embeddings to establish `IsTemperedSpinorFamily`.
* `exists_packet_ker_eq_of_ringHom_complex`: prime avoidance and Cohen--Seidenberg integral
  incomparability over $\mathbb{Z}$ match `RingHom.ker ψ` with a single packet projection kernel.
* `exists_packet_complex_lift`: extends any complex specialization `ψ : spinorHeckeSubalgebra F →+*
  ℂ` to a field embedding `φ : F.coeffField i₀ →+* ℂ` matching all canonical Hecke generators.
* `temperedSpinorFamily_and_lyingOver_prime`: combined unit-circle Satake temperedness and
  Cohen--Seidenberg lying-over complex specialization lift theorem.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 5.
* S. Lang, *Algebra*, rev. 3rd ed., Springer, 2002, Chapter VII.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift

open IsDedekindDomain Matrix NumberField Polynomial SpinorHeckeFree SymplecticSpinorCharpoly
open scoped BigOperators NumberField

/-- Unit-circle Satake Ramanujan-temperedness predicate on a `SpinorPacketFamily`. -/
@[expose]
def IsTemperedSpinorFamily (F : SpinorPacketFamily) : Prop :=
  (∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i)) ∧
    ∀ (i : Fin F.numPkts) (φ : F.coeffField i →+* ℂ) {q : ℕ},
      q.Prime → ¬ (q ∣ 2 * F.pktLevel) →
        ∃ β : Fin 4 → ℂ,
          β 0 * β 3 = β 1 * β 2 ∧ (∀ idx : Fin 4, ‖β idx‖ = 1) ∧
            φ (algebraMap (𝓞 (F.coeffField i)) (F.coeffField i) (F.spinorTrace i q)) =
              (q : ℂ) ^ (F.weightParam + 1) * ∑ idx : Fin 4, β idx

/-- Unpacks unit-circle symplectic Satake quadruples across all unramified primes
`q ∤ 2 * F.pktLevel` and packet embeddings `F.coeffField i →+* ℂ` to establish
`IsTemperedSpinorFamily F`. -/
theorem isTemperedSpinorFamily_of_unitSatakeQuadruple (F : SpinorPacketFamily)
    (hfd : ∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i))
    (hsat : ∀ (i : Fin F.numPkts) (φ : F.coeffField i →+* ℂ) {q : ℕ},
      q.Prime → ¬ (q ∣ 2 * F.pktLevel) →
        ∃ β : Fin 4 → ℂ,
          IsUnitSatakeQuadruple β ∧
            φ (algebraMap (𝓞 (F.coeffField i)) (F.coeffField i) (F.spinorTrace i q)) =
              (q : ℂ) ^ (F.weightParam + 1) * ∑ idx : Fin 4, β idx) :
    IsTemperedSpinorFamily F := by
  refine ⟨hfd, fun i φ {q} hq hqN ↦ ?_⟩
  obtain ⟨β, ⟨hpair, hnorm⟩, htr⟩ := hsat i φ hq hqN
  exact ⟨β, hpair, hnorm, htr⟩

private theorem exists_coord_ker_le_of_subalgebra {ι Ω : Type*} [Finite ι]
    [CommRing Ω] [IsDomain Ω]
    {R : ι → Type*} [∀ i, CommRing (R i)]
    (T : Subalgebra ℤ (∀ i : ι, R i))
    (ψ : T →+* Ω) :
    ∃ i₀ : ι,
      RingHom.ker ((Pi.evalRingHom R i₀).comp T.val.toRingHom) ≤ RingHom.ker ψ := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let π : ∀ i : ι, T →+* R i := fun i ↦ (Pi.evalRingHom R i).comp T.val.toRingHom
  let 𝔭 : Ideal T := RingHom.ker ψ
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime ψ
  by_contra! hnot
  have hex_witness : ∀ i : ι, ∃ t : T, t ∈ RingHom.ker (π i) ∧ t ∉ 𝔭 :=
    fun i ↦ IsConcreteLE.not_le_iff_exists.mp (hnot i)
  choose t ht_ker ht_not_mem using hex_witness
  have hprod_not_mem : (∏ i : ι, t i) ∉ 𝔭 :=
    Submonoid.prod_mem 𝔭.primeCompl fun i _ ↦ ht_not_mem i
  have hprod_zero : (∏ i : ι, t i) = 0 := by
    apply Subtype.ext
    funext j
    change π j (∏ i : ι, t i) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (RingHom.mem_ker.mp (ht_ker j))
  rw [hprod_zero] at hprod_not_mem
  exact hprod_not_mem 𝔭.zero_mem

private theorem ker_eq_of_le_of_finite_int {A Ω : Type*} [CommRing A] [Module.Finite ℤ A]
    [CommRing Ω] [CharZero Ω]
    (ψ : A →+* Ω) {𝔮₀ : Ideal A} [𝔮₀.IsPrime]
    (h_le : 𝔮₀ ≤ RingHom.ker ψ) :
    𝔮₀ = RingHom.ker ψ := by
  let 𝔭 : Ideal A := RingHom.ker ψ
  have instFinQuot : Module.Finite ℤ (A ⧸ 𝔮₀) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔮₀).toLinearMap Ideal.Quotient.mk_surjective
  let mk₀ : A →+* A ⧸ 𝔮₀ := Ideal.Quotient.mk 𝔮₀
  let 𝔭_bar : Ideal (A ⧸ 𝔮₀) := Ideal.map mk₀ 𝔭
  have hcomap_mk : 𝔭_bar.comap mk₀ = 𝔭 := by
    rw [Ideal.comap_map_of_surjective mk₀ Ideal.Quotient.mk_surjective 𝔭]
    change 𝔭 ⊔ RingHom.ker (Ideal.Quotient.mk 𝔮₀) = 𝔭
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr h_le
  have hunder_bot : 𝔭_bar.under ℤ = ⊥ := by
    have halg_eq : algebraMap ℤ (A ⧸ 𝔮₀) = mk₀.comp (algebraMap ℤ A) := rfl
    change 𝔭_bar.comap (algebraMap ℤ (A ⧸ 𝔮₀)) = ⊥
    rw [halg_eq, ← Ideal.comap_comap, hcomap_mk]
    ext n
    rw [Ideal.mem_comap, Submodule.mem_bot, RingHom.mem_ker, ← RingHom.comp_apply,
      RingHom.eq_intCast' (ψ.comp (algebraMap ℤ A)), Int.coe_castRingHom, Int.cast_eq_zero]
  have h𝔭_bar_bot : 𝔭_bar = ⊥ := Ideal.IsIntegral.eq_bot_of_under_eq_bot ℤ hunder_bot
  calc 𝔮₀ = RingHom.ker (Ideal.Quotient.mk 𝔮₀) := Ideal.mk_ker.symm
    _ = (⊥ : Ideal (A ⧸ 𝔮₀)).comap mk₀ := rfl
    _ = 𝔭_bar.comap mk₀ := by rw [h𝔭_bar_bot]
    _ = 𝔭 := hcomap_mk

/-- Given a finite `ℤ`-module structure on `spinorHeckeSubalgebra F` and any complex specialization
`ψ : spinorHeckeSubalgebra F →+* ℂ`, prime avoidance in the subdirect product
`∏_i 𝓞 (F.coeffField i)` combined with Cohen--Seidenberg integral incomparability over `ℤ` selects
a packet index `i₀` whose coordinate projection has kernel equal to `RingHom.ker ψ`. -/
theorem exists_packet_ker_eq_of_ringHom_complex (F : SpinorPacketFamily)
    (hTfin : Module.Finite ℤ (spinorHeckeSubalgebra F))
    (ψ : spinorHeckeSubalgebra F →+* ℂ) :
    ∃ i₀ : Fin F.numPkts,
      RingHom.ker
        ((Pi.evalRingHom (fun i ↦ 𝓞 (F.coeffField i)) i₀).comp
          (spinorHeckeSubalgebra F).val.toRingHom) = RingHom.ker ψ := by
  let instFin : Module.Finite ℤ (spinorHeckeSubalgebra F) := hTfin
  obtain ⟨i₀, h_le⟩ := exists_coord_ker_le_of_subalgebra (spinorHeckeSubalgebra F) ψ
  let π₀ : spinorHeckeSubalgebra F →+* 𝓞 (F.coeffField i₀) :=
    (Pi.evalRingHom (fun i ↦ 𝓞 (F.coeffField i)) i₀).comp (spinorHeckeSubalgebra F).val.toRingHom
  have hprime : (RingHom.ker π₀).IsPrime := RingHom.ker_isPrime π₀
  exact ⟨i₀, ker_eq_of_le_of_finite_int ψ h_le⟩

private theorem exists_fieldHom_extending_domain {D K Ω : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (ι : D →+* K) (hι : Function.Injective ι)
    (ψ_bar : D →+* Ω) (hψ : Function.Injective ψ_bar) :
    ∃ φ : K →+* Ω, ∀ d : D, ψ_bar d = φ (ι d) := by
  let ψ_frac : FractionRing D →+* Ω := IsFractionRing.lift hψ
  let ι_frac : FractionRing D →+* K := IsFractionRing.lift hι
  have hchar : CharZero (FractionRing D) :=
    ⟨fun n m h ↦ Nat.cast_injective (by simpa only [map_natCast] using congrArg ψ_frac h)⟩
  let instAlgΩ : Algebra (FractionRing D) Ω := ψ_frac.toAlgebra
  let instAlgK : Algebra (FractionRing D) K := ι_frac.toAlgebra
  have htower : IsScalarTower ℚ (FractionRing D) K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (RingHom.map_rat_algebraMap ι_frac r).symm
  have halgQ : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have halgFrac : Algebra.IsAlgebraic (FractionRing D) K :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (FractionRing D)
  let Φ : K →ₐ[FractionRing D] Ω := IsAlgClosed.lift
  refine ⟨Φ.toRingHom, fun d ↦ ?_⟩
  have hcomm :
      Φ (ι_frac (algebraMap D (FractionRing D) d)) =
        ψ_frac (algebraMap D (FractionRing D) d) :=
    Φ.commutes (algebraMap D (FractionRing D) d)
  rw [IsFractionRing.lift_algebraMap hι d, IsFractionRing.lift_algebraMap hψ d] at hcomm
  exact hcomm.symm

private theorem exists_field_lift_of_ker_eq {A R₀ K Ω : Type*} [CommRing A]
    [CommRing R₀]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [Algebra R₀ K] [FaithfulSMul R₀ K]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (π₀ : A →+* R₀) (ψ : A →+* Ω) (hker_eq : RingHom.ker π₀ = RingHom.ker ψ) :
    ∃ φ : K →+* Ω, ∀ a : A, ψ a = φ (algebraMap R₀ K (π₀ a)) := by
  let 𝔭 : Ideal A := RingHom.ker ψ
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime ψ
  have hdom : IsDomain (A ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  let ψ_bar : (A ⧸ 𝔭) →+* Ω := RingHom.kerLift ψ
  have hψ_inj : Function.Injective ψ_bar := RingHom.kerLift_injective ψ
  let ι_K : A →+* K := (algebraMap R₀ K).comp π₀
  have halg_inj : Function.Injective (algebraMap R₀ K) :=
    FaithfulSMul.algebraMap_injective R₀ K
  have hker_K : RingHom.ker ι_K = 𝔭 := by
    ext t
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ halg_inj, ← RingHom.mem_ker]
    exact SetLike.ext_iff.mp hker_eq t
  let ι_bar : (A ⧸ 𝔭) →+* K := Ideal.Quotient.lift 𝔭 ι_K (le_of_eq hker_K.symm)
  have hι_inj : Function.Injective ι_bar := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext d
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Submodule.mem_bot, RingHom.mem_ker]
    change ι_K t = 0 ↔ Ideal.Quotient.mk 𝔭 t = 0
    rw [← RingHom.mem_ker, hker_K, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨φ, hφ⟩ := exists_fieldHom_extending_domain ι_bar hι_inj ψ_bar hψ_inj
  exact ⟨φ, fun a ↦ hφ (Ideal.Quotient.mk 𝔭 a)⟩

/-- Extends any complex specialization `ψ : spinorHeckeSubalgebra F →+* ℂ` to a field embedding
`φ : F.coeffField i₀ →+* ℂ` of one of the constituent number fields so that `ψ` agrees with `φ` on
every canonical unramified spinor Hecke generator `spinorHeckeGen F q`. -/
theorem exists_packet_complex_lift (F : SpinorPacketFamily)
    (hfd : ∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i))
    (hTfin : Module.Finite ℤ (spinorHeckeSubalgebra F))
    (ψ : spinorHeckeSubalgebra F →+* ℂ) :
    ∃ (i₀ : Fin F.numPkts) (φ : F.coeffField i₀ →+* ℂ),
      ∀ q : ℕ,
        ψ (spinorHeckeGen F q) =
          φ (algebraMap (𝓞 (F.coeffField i₀)) (F.coeffField i₀) (F.spinorTrace i₀ q)) := by
  obtain ⟨i₀, hker_eq⟩ := exists_packet_ker_eq_of_ringHom_complex F hTfin ψ
  let instFD : FiniteDimensional ℚ (F.coeffField i₀) := hfd i₀
  let π₀ : spinorHeckeSubalgebra F →+* 𝓞 (F.coeffField i₀) :=
    (Pi.evalRingHom (fun i ↦ 𝓞 (F.coeffField i)) i₀).comp (spinorHeckeSubalgebra F).val.toRingHom
  obtain ⟨φ, hφ⟩ := exists_field_lift_of_ker_eq (K := F.coeffField i₀) π₀ ψ hker_eq
  exact ⟨i₀, φ, fun q ↦ hφ (spinorHeckeGen F q)⟩

/-- Cohen--Seidenberg kernel-matching lift of complex specializations
`ψ : spinorHeckeSubalgebra F →+* ℂ` to packet embeddings `F.coeffField i₀ →+* ℂ` combined with
assembly of `IsTemperedSpinorFamily F` from unit-circle symplectic Satake parameters. -/
theorem temperedSpinorFamily_and_lyingOver_prime (F : SpinorPacketFamily) :
    (∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i)) →
    Module.Finite ℤ (spinorHeckeSubalgebra F) →
    (∀ (i : Fin F.numPkts) (φ : F.coeffField i →+* ℂ) {q : ℕ},
      q.Prime → ¬ (q ∣ 2 * F.pktLevel) →
        ∃ β : Fin 4 → ℂ,
          IsUnitSatakeQuadruple β ∧
            φ (algebraMap (𝓞 (F.coeffField i)) (F.coeffField i) (F.spinorTrace i q)) =
              (q : ℂ) ^ (F.weightParam + 1) * ∑ idx : Fin 4, β idx) →
      IsTemperedSpinorFamily F ∧
      ∀ ψ : spinorHeckeSubalgebra F →+* ℂ,
        ∃ (i₀ : Fin F.numPkts) (φ : F.coeffField i₀ →+* ℂ),
          ∀ q : ℕ,
            ψ (spinorHeckeGen F q) =
              φ (algebraMap (𝓞 (F.coeffField i₀)) (F.coeffField i₀) (F.spinorTrace i₀ q)) :=
  fun hfd hTfin hsat ↦
    ⟨isTemperedSpinorFamily_of_unitSatakeQuadruple F hfd hsat,
      exists_packet_complex_lift F hfd hTfin⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift

end
