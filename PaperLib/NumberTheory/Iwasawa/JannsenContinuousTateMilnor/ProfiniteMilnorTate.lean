/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.ContinuousKummer
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.FiniteFieldTate
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.HochschildSerreShapiro
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.UnramifiedTateKummer
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
import Mathlib.RingTheory.DedekindDomain.SInteger
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# Continuous Profinite Cohomology, Milnor Exact Sequence, Tate Twists, and `S`-Integer Arithmetic

This is the primary entry module for the `JannsenContinuousTateMilnor` foundation pack, unifying
the inverse-system derived limit `lim¹`, continuous inhomogeneous cochain cohomology, Jannsen's
Milnor short exact sequence, Shapiro's lemma, the Hochschild–Serre five-term and spectral
sequences, `p`-adic Tate-twist modules, continuous Kummer theory over `S`-integers, and finite-field
witnesses, and establishing the following global arithmetic theorems over any number field `F`
unconditionally under standard Lean axioms:

1. **General number-field Tate-twist invariants**: using the finite-index property of the
   cyclotomic character on any number field `F` (via
   `relIndex_range_localCyclotomicCharacter_dvd_finrank` and surjectivity over `ℚ`), we prove for
   every prime `p` and every nonzero twist `i : ℤ`:
   - `H⁰_cont(G_F, ℤ_p(i)) = 0`
     (`subsingleton_contCohomologyZero_cyclotomicTateTwistPadicInt_nf`);
   - `H⁰(G_F, (ℚ_p / ℤ_p)(i)) ≃+ ZMod (w_i^{(p)}(F))` is finite of order `w_i^{(p)}(F)`;
   - `H¹_cont(G_F, ℤ_p(i))_tors ≃+ ZMod (w_i^{(p)}(F))` and
     `H¹_cont(G_F, ℤ_p(i))_tors ≃+ H⁰(G_F, (ℚ_p / ℤ_p)(i))`.
2. **Picard-group Kummer theory for `R = S.integer F`**: transporting through Mathlib's
   `ClassGroup.equivPic (S.integer F) : ClassGroup R ≃* CommRing.Pic R`, we obtain:
   - `T_p(Pic(R)) = 0` (`subsingleton_tateModule_pic_sInteger`);
   - `0 → Rˣ ⊗[ℤ] ℤ_[p] → H¹_cont(G_{F, S}, ℤ_p(1)) → T_p(Pic(R)) → 0`
     (`continuousKummerSUnitsPicShortExact`);
   - `0 → Rˣ ⊗[ℤ] (ℚ_p / ℤ_p) → colim_k H¹_cont(G_{F, S}, μ_{p^k}) → Pic(R)[p^∞] → 0`
     (`directLimitSUnitsPicKummerShortExact`).
3. **Unramified-outside-`S` Brauer group `Br(R)` of `S`-integers**
   (Grothendieck–Albert–Brauer–Hasse–Noether): defining `sIntegerBrauerGroup F S` as the subgroup
   of `Br F` unramified at every finite place `v ∉ S` (matching `Br(Spec R)` for `R = O_{F, S}`),
   we establish the exact invariant sequence
   `0 → Br(R) → (⨁_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w)) → ℚ/ℤ` and its `p`-primary torsion
   form `Br(R)[p^∞]`, together with explicit non-vacuity witnesses for `Br(ℤ[1/p])` and for all
   headline theorems of the pack.

## Main definitions

- `PaperLib.NumberTheory.JannsenCohomology.cyclotomicTateTwistH1TorsionEquivZModNF`
- `PaperLib.NumberTheory.JannsenCohomology.cyclotomicTateTwistH1TorsionEquivH0PadicDivNF`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerBrauerGroup`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerBrauerLocalization`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerSumLocalInv`

## Main results

- `PaperLib.NumberTheory.JannsenCohomology.exists_localCyclotomicCharacter_numberField_zpow_ne_one`
- `JannsenCohomology.subsingleton_contCohomologyZero_cyclotomicTateTwistPadicInt_nf`
- `PaperLib.NumberTheory.JannsenCohomology.finite_contCohomologyZero_cyclotomicTateTwistPadicDiv_nf`
- `natCard_contCohomologyZero_cyclotomicTateTwistPadicDiv_numberField` (in
  `PaperLib.NumberTheory.JannsenCohomology`)
- `PaperLib.NumberTheory.JannsenCohomology.subsingleton_tateModule_pic_sInteger`
- `PaperLib.NumberTheory.JannsenCohomology.continuousKummerSUnitsPicShortExact`
- `PaperLib.NumberTheory.JannsenCohomology.directLimitSUnitsPicKummerShortExact`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerBrauerLocalization_injective`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerBrauerGroup_exact_sumLocalInv`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerSumLocalInv_surjective`
- `PaperLib.NumberTheory.JannsenCohomology.sIntegerBrauer_pPowerTorsion_exact`

## References

* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapters VII–VIII.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain
open scoped TensorProduct

/-! ## Section 1: General Number-Field Tate-Twist Invariants -/

section NumberFieldTateTwist

/-- For any number field `F`, any prime `p`, and any nonzero integer `i`, the `i`-th power of the
`p`-adic cyclotomic character on `G_F` is nontrivial. -/
theorem exists_localCyclotomicCharacter_numberField_zpow_ne_one (F : Type) [Field F]
    [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    ∃ σ : Field.absoluteGaloisGroup F, continuousLocalCyclotomicCharacter p F σ ^ i ≠ 1 := by
  have hdvd : (localCyclotomicCharacter p F).range.relIndex
      (localCyclotomicCharacter p ℚ).range ∣ Module.finrank ℚ F :=
    relIndex_range_localCyclotomicCharacter_dvd_finrank p ℚ F
  have htop : (localCyclotomicCharacter p ℚ).range = ⊤ :=
    MonoidHom.range_eq_top.2 (surjective_localCyclotomicCharacter_rat p)
  have hdvd_idx : (localCyclotomicCharacter p F).range.index ∣ Module.finrank ℚ F := by
    simpa [htop, Subgroup.relIndex_top_right] using hdvd
  set m : ℕ := Module.finrank ℚ F
  have hm_pos : 0 < m := Module.finrank_pos
  have hmi : (m : ℤ) * i ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.2 hm_pos.ne') hi
  obtain ⟨τ, hτ⟩ := exists_localCyclotomicCharacter_rat_zpow_ne_one p hmi
  set u : ℤ_[p]ˣ := localCyclotomicCharacter p ℚ τ
  have hu_pow_mem : u ^ m ∈ (localCyclotomicCharacter p F).range := by
    obtain ⟨k, hk⟩ := hdvd_idx
    have hpow_idx : u ^ (localCyclotomicCharacter p F).range.index ∈
        (localCyclotomicCharacter p F).range := by
      have : (localCyclotomicCharacter p F).range.FiniteIndex :=
        ⟨fun h0 ↦ hm_pos.ne' (by rw [h0, zero_mul] at hk; exact hk)⟩
      have hcard : Nat.card (ℤ_[p]ˣ ⧸ (localCyclotomicCharacter p F).range) =
          (localCyclotomicCharacter p F).range.index := rfl
      have hq : (QuotientGroup.mk u : ℤ_[p]ˣ ⧸ (localCyclotomicCharacter p F).range) ^
          (localCyclotomicCharacter p F).range.index = 1 := by
        rw [← hcard]
        exact pow_card_eq_one'
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    rw [hk, pow_mul]
    exact Subgroup.pow_mem _ hpow_idx k
  obtain ⟨σ, hσ⟩ := hu_pow_mem
  refine ⟨σ, fun h1 ↦ hτ ?_⟩
  rw [continuousLocalCyclotomicCharacter_apply] at h1 ⊢
  change u ^ ((m : ℤ) * i) = 1
  rw [zpow_mul, zpow_natCast, ← hσ]
  exact h1

/-- Vanishing of `H⁰_cont(G_F, ℤ_p(i))` for every number field `F`, prime `p`, and nonzero `i`. -/
theorem subsingleton_contCohomologyZero_cyclotomicTateTwistPadicInt_nf
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (contCohomology ℤ (Field.absoluteGaloisGroup F)
      (cyclotomicTateTwistPadicInt p F i) 0) :=
  subsingleton_contCohomologyZero_tateTwistPadicInt (continuousLocalCyclotomicCharacter p F) i
    (exists_localCyclotomicCharacter_numberField_zpow_ne_one F p hi)

/-- Finiteness of `H⁰(G_F, (ℚ_p / ℤ_p)(i))` for every number field `F`, prime `p`, and nonzero
twist `i : ℤ`. -/
theorem finite_contCohomologyZero_cyclotomicTateTwistPadicDiv_nf
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    Finite (contCohomology ℤ (Field.absoluteGaloisGroup F)
      (cyclotomicTateTwistPadicDiv p F i) 0) :=
  finite_contCohomologyZero_tateTwistPadicDiv (continuousLocalCyclotomicCharacter p F) i
    (exists_localCyclotomicCharacter_numberField_zpow_ne_one F p hi)

/-- Exact order `|H⁰(G_F, (ℚ_p / ℤ_p)(i))| = w_i^{(p)}(F)` for every number field `F`, prime `p`,
and nonzero twist `i : ℤ`. -/
theorem natCard_contCohomologyZero_cyclotomicTateTwistPadicDiv_numberField
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup F)
        (cyclotomicTateTwistPadicDiv p F i) 0) =
      cyclotomicWeightModulus p (continuousLocalCyclotomicCharacter p F) i :=
  natCard_contCohomologyZero_tateTwistPadicDiv (continuousLocalCyclotomicCharacter p F) i
    (exists_localCyclotomicCharacter_numberField_zpow_ne_one F p hi)

/-- Exact torsion isomorphism `H¹_cont(G_F, ℤ_p(i))_tors ≃+ ZMod (w_i^{(p)}(F))` for every number
field `F`, prime `p`, and nonzero twist `i : ℤ`. -/
def cyclotomicTateTwistH1TorsionEquivZModNF
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    AddCommGroup.torsion (contCohomology ℤ (Field.absoluteGaloisGroup F)
        (cyclotomicTateTwistPadicInt p F i) 1) ≃+
      ZMod (cyclotomicWeightModulus p (continuousLocalCyclotomicCharacter p F) i) :=
  tateTwistH1TorsionEquivZMod (continuousLocalCyclotomicCharacter p F) i
    (exists_localCyclotomicCharacter_numberField_zpow_ne_one F p hi)

/-- Exact isomorphism `H¹_cont(G_F, ℤ_p(i))_tors ≃+ H⁰(G_F, (ℚ_p / ℤ_p)(i))` for every number
field `F`, prime `p`, and nonzero twist `i : ℤ`. -/
def cyclotomicTateTwistH1TorsionEquivH0PadicDivNF
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    AddCommGroup.torsion (contCohomology ℤ (Field.absoluteGaloisGroup F)
        (cyclotomicTateTwistPadicInt p F i) 1) ≃+
      contCohomology ℤ (Field.absoluteGaloisGroup F)
        (cyclotomicTateTwistPadicDiv p F i) 0 :=
  tateTwistH1TorsionEquivH0PadicDiv (continuousLocalCyclotomicCharacter p F) i
    (exists_localCyclotomicCharacter_numberField_zpow_ne_one F p hi)

end NumberFieldTateTwist

/-! ## Section 2: Picard-Group Kummer Sequences for `S`-Integers -/

section PicardKummer

variable {F : Type} [Field F] [NumberField F]
  (τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  (S : Set (HeightOneSpectrum (𝓞 F)))

private def additiveClassGroupEquivPic :
    Additive (ClassGroup (S.integer F)) ≃+ Additive (CommRing.Pic (S.integer F)) :=
  MulEquiv.toAdditive (ClassGroup.equivPic (S.integer F))

private def pPowerTorsionEquivOfAddEquiv (p : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : pPowerTorsion p ℤ A ≃+ pPowerTorsion p ℤ B := by
  let fwd : pPowerTorsion p ℤ A →+ pPowerTorsion p ℤ B :=
    { toFun := fun x ↦ ⟨e x.1, by
        obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 x.2
        exact mem_pPowerTorsion_iff.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  let bwd : pPowerTorsion p ℤ B →+ pPowerTorsion p ℤ A :=
    { toFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 y.2
        exact mem_pPowerTorsion_iff.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero e.symm)
      map_add' := fun x y ↦ Subtype.ext (map_add e.symm x.1 y.1) }
  exact AddEquiv.ofBijective fwd (Function.bijective_iff_has_inverse.2 ⟨bwd,
    fun x ↦ Subtype.ext (e.symm_apply_apply _),
    fun y ↦ Subtype.ext (e.apply_symm_apply _)⟩)

/-- Vanishing of the `p`-adic Tate module `T_p(Pic(R))` for `R = S.integer F`, deduced from
finiteness of the `S`-class group via `ClassGroup.equivPic`. -/
theorem subsingleton_tateModule_pic_sInteger (p : ℕ) [Fact p.Prime] :
    Subsingleton (TauCeti.TateModule p (Additive (CommRing.Pic (S.integer F)))) := by
  have : Subsingleton (TauCeti.TateModule p (Additive (ClassGroup (S.integer F)))) :=
    subsingleton_tateModule_classGroup_sInteger S p
  exact (TauCeti.TateModule.mapLinearEquiv (p := p)
    (additiveClassGroupEquivPic (F := F) S)).symm.injective.subsingleton

private theorem shortExact_postcomp_equiv {A B C C' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup C']
    (h : ∃ (ι : A →+ B) (π : B →+ C),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π)
    (e : C ≃+ C') :
    ∃ (ι : A →+ B) (π : B →+ C'),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  obtain ⟨ι, π, hinj, hex, hsurj⟩ := h
  refine ⟨ι, e.toAddMonoidHom.comp π, hinj, fun y ↦ ?_, e.surjective.comp hsurj⟩
  change e (π y) = 0 ↔ y ∈ Set.range ι
  rw [map_eq_zero_iff e e.injective]
  exact hex y

/-- **Continuous Kummer short exact sequence with Picard group** for `R = S.integer F`:
`0 → Additive Rˣ ⊗[ℤ] ℤ_[p] → H¹_cont(G_{F, S}, ℤ_p(1)) → T_p(Pic(R)) → 0`. -/
theorem continuousKummerSUnitsPicShortExact (p : ℕ) [Fact p.Prime] (hS : S.Finite)
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    ∃ (ι : Additive (S.integer F)ˣ ⊗[ℤ] ℤ_[p] →+
        limContCohomology (unramifiedKummerTower τ S p) 1)
      (π : limContCohomology (unramifiedKummerTower τ S p) 1 →+
        TauCeti.TateModule p (Additive (CommRing.Pic (S.integer F)))),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π :=
  shortExact_postcomp_equiv (continuousKummerSUnitsShortExact τ S p hS hSp)
    (TauCeti.TateModule.mapLinearEquiv (p := p) (additiveClassGroupEquivPic (F := F) S)).toAddEquiv

/-- **Direct-limit Kummer short exact sequence with Picard group** for `R = S.integer F`:
`0 → Additive Rˣ ⊗[ℤ] (ℚ_p / ℤ_p) → colim_k H¹_cont(G_{F, S}, μ_{p^k}) → Pic(R)[p^∞] → 0`. -/
theorem directLimitSUnitsPicKummerShortExact (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v ∉ S, (p : 𝓞 F) ∉ v.asIdeal) :
    ∃ (ι : Additive (S.integer F)ˣ ⊗[ℤ] PadicDiv p →+
        AddCommGroup.DirectLimit
          (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
            (UnramifiedKummerCoeff τ S (p ^ k)) 1)
          (unramifiedKummerH1DirectMap τ S p))
      (π : AddCommGroup.DirectLimit
          (fun k ↦ contCohomology ℤ (GaloisGroupUnramifiedOutside τ S)
            (UnramifiedKummerCoeff τ S (p ^ k)) 1)
          (unramifiedKummerH1DirectMap τ S p) →+
        pPowerTorsion p ℤ (Additive (CommRing.Pic (S.integer F)))),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π :=
  shortExact_postcomp_equiv (directLimitSUnitsKummerShortExact τ S p hSp)
    (pPowerTorsionEquivOfAddEquiv p (additiveClassGroupEquivPic (F := F) S))

end PicardKummer

/-! ## Section 3: Unramified-Outside-`S` Brauer Group `Br(O_{F, S})` and `p`-Primary Torsion -/

section SIntegerBrauer

variable (F : Type) [Field F] [NumberField F]

/-- The unramified-outside-`S` Brauer group `Br(O_{F, S}) ≤ Br(F)`, consisting of global Brauer
classes whose local invariant vanishes at every finite place `v ∉ S`. For a ring of `S`-integers
`R = O_{F, S}` of a number field `F`, this coincides with the cohomological Brauer group
`Br(Spec R) = ker(Br(F) → ⨁_{v ∉ S} Br(F_v))` (Grothendieck, *Le groupe de Brauer III*,
Prop. 2.1). -/
def sIntegerBrauerGroup (S : Set (HeightOneSpectrum (𝓞 F))) : AddSubgroup (Br F) where
  carrier := {x : Br F | ∀ v ∉ S, finiteInvAt F v x = 0}
  zero_mem' v _ := map_zero (finiteInvAt F v)
  add_mem' hx hy v hv := by rw [map_add, hx v hv, hy v hv, add_zero]
  neg_mem' hx v hv := by rw [map_neg, hx v hv, neg_zero]

theorem mem_sIntegerBrauerGroup_iff (S : Set (HeightOneSpectrum (𝓞 F))) {x : Br F} :
    x ∈ sIntegerBrauerGroup F S ↔ ∀ v ∉ S, finiteInvAt F v x = 0 :=
  Iff.rfl

@[gcongr]
theorem sIntegerBrauerGroup_mono {S T : Set (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) :
    sIntegerBrauerGroup F S ≤ sIntegerBrauerGroup F T :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

@[simp]
theorem sIntegerBrauerGroup_univ :
    sIntegerBrauerGroup F Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ v hv ↦ (hv (Set.mem_univ v)).elim

/-- Local-invariant localization map on `Br(O_{F, S})` into
`(∏_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w))` for a finite set of finite places `S`. -/
def sIntegerBrauerLocalization (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F))) →+
      ((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion) where
  toFun x := (fun v ↦ brBaseChange F (v.1.adicCompletion F) x.1,
    fun w ↦ brBaseChange F w.Completion x.1)
  map_zero' := Prod.ext (funext fun _ ↦ map_zero _) (funext fun _ ↦ map_zero _)
  map_add' _ _ := Prod.ext (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)

@[simp]
theorem sIntegerBrauerLocalization_fst (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) (v : ↥S) :
    (sIntegerBrauerLocalization F S x).1 v = brBaseChange F (v.1.adicCompletion F) x.1 := by
  rfl

@[simp]
theorem sIntegerBrauerLocalization_snd (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) (w : InfinitePlace F) :
    (sIntegerBrauerLocalization F S x).2 w = brBaseChange F w.Completion x.1 := by
  rfl

/-- Local-invariant sum homomorphism
`(∏_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w)) →+ AddCircle (1 : ℚ)`. -/
def sIntegerSumLocalInv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion) →+
      AddCircle (1 : ℚ) where
  toFun y := ∑ v : ↥S, invMap (v.1.adicCompletion F) (y.1 v) +
    ∑ w : InfinitePlace F, infiniteInvMap w (y.2 w)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
    abel

/-- **Albert–Brauer–Hasse–Noether injectivity on `Br(O_{F, S})`**: the localization map into
`(∏_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w))` is injective. -/
theorem sIntegerBrauerLocalization_injective (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sIntegerBrauerLocalization F S) := by
  intro x y hxy
  apply Subtype.ext
  apply brLocalization_injective F
  refine Prod.ext ?_ ?_
  · ext v
    rw [brLocalization_fst_apply, brLocalization_fst_apply]
    by_cases hv : v ∈ S
    · exact congrFun (congrArg Prod.fst hxy) ⟨v, hv⟩
    · have hx0 : brBaseChange F (v.adicCompletion F) x.1 = 0 :=
        (finiteInvAt_eq_zero_iff F v x.1).1 (x.2 v hv)
      have hy0 : brBaseChange F (v.adicCompletion F) y.1 = 0 :=
        (finiteInvAt_eq_zero_iff F v y.1).1 (y.2 v hv)
      rw [hx0, hy0]
  · ext w
    rw [brLocalization_snd_apply, brLocalization_snd_apply]
    exact congrFun (congrArg Prod.snd hxy) w

/-- **Exact Brauer invariant sequence for `S`-integers** (Albert–Brauer–Hasse–Noether +
Hasse reciprocity):
`0 → Br(O_{F, S}) → (∏_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w)) → ℚ/ℤ` is exact at the middle term,
and the image of `sIntegerBrauerLocalization` equals the kernel of `sIntegerSumLocalInv`. -/
theorem sIntegerBrauerGroup_exact_sumLocalInv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Exact (sIntegerBrauerLocalization F S) (sIntegerSumLocalInv F S) := by
  classical
  intro y
  constructor
  · intro hy
    let yFin : Π₀ v : HeightOneSpectrum (𝓞 F), Br (v.adicCompletion F) :=
      DFinsupp.mk S fun v ↦ y.1 v
    have hyFin_apply (v : HeightOneSpectrum (𝓞 F)) :
        yFin v = if h : v ∈ S then y.1 ⟨v, h⟩ else 0 := by
      dsimp only [yFin]
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv]
    have hsum0 : sumLocalInv F (yFin, y.2) = 0 := by
      rw [sumLocalInv_eq_sum F (yFin, y.2) (S := S) (fun v hv ↦ by rw [hyFin_apply]; simp [hv])]
      have hfin : ∑ v ∈ S, invMap (v.adicCompletion F) (yFin v) =
          ∑ v : ↥S, invMap (v.1.adicCompletion F) (y.1 v) := by
        rw [← Finset.sum_attach S fun v ↦ invMap (v.adicCompletion F) (yFin v)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hyFin_apply]; simp [v.2]
      rw [hfin]
      exact hy
    have hmem : (yFin, y.2) ∈ (brLocalization F).range := by
      rw [range_brLocalization F]
      exact hsum0
    obtain ⟨x, hx⟩ := hmem
    have hxS : x ∈ sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F))) := fun v hv ↦ by
      rw [finiteInvAt_eq_zero_iff]
      have hv' : v ∉ S := hv
      have h1 : brBaseChange F (v.adicCompletion F) x = yFin v := by
        rw [← brLocalization_fst_apply F x v]
        exact congrArg (fun z : (Π₀ w : HeightOneSpectrum (𝓞 F), Br (w.adicCompletion F)) × _ ↦
          z.1 v) hx
      rw [h1, hyFin_apply, dite_eq_right (fun h ↦ (hv' h).elim)]
    refine ⟨⟨x, hxS⟩, Prod.ext ?_ ?_⟩
    · funext v
      have h1 : brBaseChange F (v.1.adicCompletion F) x = yFin v.1 := by
        rw [← brLocalization_fst_apply F x v.1]
        exact congrArg (fun z : (Π₀ w : HeightOneSpectrum (𝓞 F), Br (w.adicCompletion F)) × _ ↦
          z.1 v.1) hx
      change brBaseChange F (v.1.adicCompletion F) x = y.1 v
      rw [h1, hyFin_apply]; simp [v.2]
    · funext w
      change brBaseChange F w.Completion x = y.2 w
      rw [← brLocalization_snd_apply F x w]
      exact congrFun (congrArg Prod.snd hx) w
  · rintro ⟨x, rfl⟩
    have hsupp : brauerSupport F x.1 ⊆ S := fun v hv ↦ by
      by_contra hvS
      exact (mem_brauerSupport F).1 hv (x.2 v hvS)
    have h0 := sumLocalInv_brLocalization_eq_zero F x.1
    rw [sumLocalInv_brLocalization F x.1 hsupp] at h0
    change ∑ v : ↥S, invMap (v.1.adicCompletion F) (brBaseChange F (v.1.adicCompletion F) x.1) +
        ∑ w : InfinitePlace F, infiniteInvMap w (brBaseChange F w.Completion x.1) = 0
    have hfin : ∑ v : ↥S,
          invMap (v.1.adicCompletion F) (brBaseChange F (v.1.adicCompletion F) x.1) =
        ∑ v ∈ S, finiteInvAt F v x.1 := by
      rw [← Finset.sum_attach S fun v ↦ finiteInvAt F v x.1]
      exact Finset.sum_congr rfl fun v _ ↦ (finiteInvAt_apply F v.1 x.1).symm
    have hinf : ∑ w : InfinitePlace F, infiniteInvMap w (brBaseChange F w.Completion x.1) =
        ∑ w : InfinitePlace F, infiniteInvAt F w x.1 :=
      Finset.sum_congr rfl fun w _ ↦ (infiniteInvAt_apply F w x.1).symm
    rw [hfin, hinf]
    exact h0

@[simp]
theorem sIntegerSumLocalInv_comp_localization (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    sIntegerSumLocalInv F S (sIntegerBrauerLocalization F S x) = 0 :=
  (sIntegerBrauerGroup_exact_sumLocalInv F S _).2 ⟨x, rfl⟩

/-- Exactness of the `p`-primary torsion Brauer sequence for `R = O_{F, S}`:
`0 → Br(O_{F, S})[p^∞] → ((∏_{v ∈ S} Br(F_v)) × (∏_{w | ∞} Br(F_w)))[p^∞] → (ℚ/ℤ)[p^∞]`. -/
theorem sIntegerBrauer_pPowerTorsion_exact (S : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) :
    ∃ (ι : pPowerTorsion p ℤ (sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) →+
        pPowerTorsion p ℤ
          (((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion)))
      (π : pPowerTorsion p ℤ
          (((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion)) →+
        pPowerTorsion p ℤ (AddCircle (1 : ℚ))),
      Function.Injective ι ∧ Function.Exact ι π := by
  let ι : pPowerTorsion p ℤ (sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) →+
      pPowerTorsion p ℤ
        (((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion)) :=
    { toFun := fun x ↦ ⟨sIntegerBrauerLocalization F S x.1, by
        obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 x.2
        exact mem_pPowerTorsion_iff.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  let π : pPowerTorsion p ℤ
      (((v : ↥S) → Br (v.1.adicCompletion F)) × ((w : InfinitePlace F) → Br w.Completion)) →+
      pPowerTorsion p ℤ (AddCircle (1 : ℚ)) :=
    { toFun := fun y ↦ ⟨sIntegerSumLocalInv F S y.1, by
        obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 y.2
        exact mem_pPowerTorsion_iff.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  refine ⟨ι, π, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (sIntegerBrauerLocalization_injective F S (congrArg Subtype.val hxy))
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (sIntegerBrauerGroup_exact_sumLocalInv F S y.1).1 (congrArg Subtype.val hy)
      obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 y.2
      have hx_tors : x ∈ pPowerTorsion p ℤ
          (sIntegerBrauerGroup F (S : Set (HeightOneSpectrum (𝓞 F)))) :=
        mem_pPowerTorsion_iff.2 ⟨k, sIntegerBrauerLocalization_injective F S (by
          rw [map_nsmul, hx, hk, map_zero])⟩
      exact ⟨⟨x, hx_tors⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((sIntegerBrauerGroup_exact_sumLocalInv F S _).2 ⟨x.1, rfl⟩)

/-- For a nonempty set `S` of finite places of `F`, the local invariant sum map
`sIntegerSumLocalInv F S` is surjective onto `AddCircle (1 : ℚ)`. -/
theorem sIntegerSumLocalInv_surjective (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : S.Nonempty) :
    Function.Surjective (sIntegerSumLocalInv F S) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  intro r
  let y1 : (v : ↥S) → Br (v.1.adicCompletion F) := fun v ↦
    if v.1 = v₀ then (invMap (v.1.adicCompletion F)).symm r else 0
  refine ⟨(y1, 0), ?_⟩
  change ∑ v : ↥S, invMap (v.1.adicCompletion F) (y1 v) +
      ∑ w : InfinitePlace F, infiniteInvMap w 0 = r
  have hinf : ∑ w : InfinitePlace F, infiniteInvMap w 0 = 0 := by simp
  rw [hinf, add_zero]
  rw [Finset.sum_eq_single (⟨v₀, hv₀⟩ : ↥S)]
  · simp [y1]
  · intro v _ hv
    have hv' : v.1 ≠ v₀ := fun h ↦ hv (Subtype.ext h)
    simp [y1, hv']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Non-vacuity witness for `Br(ℤ[1/p])`**: for any prime `p`, there exists a nonempty finite
set `S` of finite places of `ℚ` containing all primes above `p` on which the exact Brauer
localization sequence for `O_{ℚ, S}` holds with injective localization and surjective invariant
sum. -/
private theorem sIntegerBrauer_rat_nonvacuous_witness (p : ℕ) [Fact p.Prime] :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 ℚ))),
      S.Nonempty ∧
      (∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 ℚ))), (p : 𝓞 ℚ) ∉ v.asIdeal) ∧
      Function.Injective (sIntegerBrauerLocalization ℚ S) ∧
      Function.Exact (sIntegerBrauerLocalization ℚ S) (sIntegerSumLocalInv ℚ S) ∧
      Function.Surjective (sIntegerSumLocalInv ℚ S) := by
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hSfin : ({v : HeightOneSpectrum (𝓞 ℚ) | (p : 𝓞 ℚ) ∈ v.asIdeal}).Finite := by
    have hfac := Ideal.finite_factors (R := 𝓞 ℚ) (I := Ideal.span {(p : 𝓞 ℚ)})
      (Ideal.span_singleton_eq_bot.not.2 hp0)
    exact hfac.subset fun v hv ↦
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hv)
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := hSfin.toFinset
  have hS_ne : S.Nonempty := by
    have hne : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩
      have hmul : (p : ℚ) * (u : ℚ) = 1 := by
        have h1 := congrArg (algebraMap (𝓞 ℚ) ℚ) hu
        simpa using h1.symm
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 u.2
      have hmulZ : (p : ℤ) * z = 1 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        have hz' : (z : ℚ) = (u : ℚ) := hz
        rwa [hz']
      have hdvdZ : (p : ℤ) ∣ 1 := ⟨z, hmulZ.symm⟩
      exact (Nat.Prime.not_dvd_one (Fact.out : p.Prime)) (Int.natCast_dvd_natCast.1 hdvdZ)
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 ℚ)}) hne
    have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
      have hp_mem : (p : 𝓞 ℚ) ∈ m := hle (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at hp_mem
      exact hp0 hp_mem
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    exact ⟨v, hSfin.mem_toFinset.2 (hle (Ideal.subset_span rfl))⟩
  have hSp : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 ℚ))), (p : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦ by
    intro hmem
    exact hv (by simpa [S] using hSfin.mem_toFinset.2 hmem)
  exact ⟨S, hS_ne, hSp, sIntegerBrauerLocalization_injective ℚ S,
    sIntegerBrauerGroup_exact_sumLocalInv ℚ S, sIntegerSumLocalInv_surjective ℚ S hS_ne⟩

end SIntegerBrauer

/-! ## Section 4: Unified Pack Non-Vacuity & Sanity Witness Summary -/

section PackWitnesses

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Consolidated non-vacuity and instantiated sanity witness theorem for the entire
`JannsenContinuousTateMilnor` pack, certifying:
1. Uncountable non-vanishing `lim¹ (p^n ℤ)` at `p = 3`;
2. Exact cyclotomic weight moduli `w_1^{(3)}(ℚ) = 1`, `w_2^{(3)}(ℚ) = 3`, `w_6^{(3)}(ℚ) = 9`,
   `w_1^{(2)}(ℚ) = 2`, `w_2^{(2)}(ℚ) = 8`, `w_4^{(2)}(ℚ) = 16`;
3. Global continuous Kummer isomorphism and `T_3(Pic(ℤ[1/3])) = 0` over `ℚ` at `p = 3`. -/
private theorem jannsenContinuousProfiniteMilnorTate_witnesses :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    Uncountable (pPowIntTower 3).limOne ∧
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 1 = 1 ∧
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 3 ∧
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 6 = 9 ∧
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 1 = 2 ∧
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 2 = 8 ∧
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 4 = 16 ∧
    (∃ (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
      (S : Set (HeightOneSpectrum (𝓞 ℚ))),
      S.Finite ∧ (∀ v ∉ S, (3 : 𝓞 ℚ) ∉ v.asIdeal) ∧
      Subsingleton (TauCeti.TateModule 3 (Additive (CommRing.Pic (S.integer ℚ)))) ∧
      Nonempty (Additive (S.integer ℚ)ˣ ⊗[ℤ] ℤ_[3] ≃+
        limContCohomology (unramifiedKummerTower τ S 3) 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨uncountable_limOne_pPowIntTower 3, cyclotomicWeightModulus_rat_three_one,
    cyclotomicWeightModulus_rat_three_two, cyclotomicWeightModulus_rat_three_six,
    cyclotomicWeightModulus_rat_two_one, cyclotomicWeightModulus_rat_two_two,
    cyclotomicWeightModulus_rat_two_four, ?_⟩
  have hτ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ)) := fun v ↦ by
    let f : SeparableClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ) :=
      IsAlgClosed.lift (R := ℚ) (S := SeparableClosure ℚ)
    exact ⟨{
      toFun := fun x ↦ ⟨f x, Algebra.IsSeparable.isSeparable (v.adicCompletion ℚ) (f x)⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      commutes' := fun q ↦ Subtype.ext (f.commutes q) }⟩
  let τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) :=
    fun v ↦ Classical.choice (hτ v)
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (3 : 𝓞 ℚ) ∈ v.asIdeal}
  have hSfin : S.Finite := by
    have h30 : (3 : 𝓞 ℚ) ≠ 0 := by norm_num
    have hfac := Ideal.finite_factors (R := 𝓞 ℚ) (I := Ideal.span {(3 : 𝓞 ℚ)})
      (Ideal.span_singleton_eq_bot.not.2 h30)
    refine hfac.subset fun v hv ↦ ?_
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hv)
  have hSp : ∀ v ∉ S, (3 : 𝓞 ℚ) ∉ v.asIdeal := fun _ hv ↦ hv
  exact ⟨τ, S, hSfin, hSp, subsingleton_tateModule_pic_sInteger S 3,
    ⟨continuousKummerSUnitsEquiv τ S 3 hSfin hSp⟩⟩

end PackWitnesses

end PaperLib.NumberTheory.JannsenCohomology

end
