/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.LocalizationInvariance
public import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary

/-!
# Matsumoto Field Symbol Isomorphism and Local Tame Residue Bridge

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), without
unproved hypotheses, the Matsumoto field isomorphism and local tame residue compatibility
connecting
the pure `Finsupp`-quotient degree-two Milnor group `PureMilnor K` and local discrete-valuation
residue predicate `IsLocalTame R K v` to `TauCeti.MilnorKGroup K 2`,
`PaperLib.Algebra.KTheory.AlgebraicK2 K`, and
`algebraicK2LocalTameHom`:

1. **Universal Steinberg Property and Field Equivalences on `PureMilnor K`**:
   proves bimultiplicativity, Steinberg vanishing, skew-symmetry, anti-diagonal vanishing, integer
   power laws, and pure-symbol homomorphism extensionality on `PureMilnor K`, constructs the
   universal Steinberg lift `pureSymbolLift` together with mutually inverse homomorphisms
   `pureToMilnor` and `milnorToPure`, and assembles the canonical symbol-preserving additive
   equivalences `pureMilnorEquiv : PureMilnor K ≃+ TauCeti.MilnorKGroup K 2` and
   `pureFieldEquiv : PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)`.
2. **Height-One Localization Identifications and Local Tame Residue Compatibility**:
   identifies `locToField R K v`, `locUnitField R K v`, and `locResUnit R v` with `algebraMap` and
   `quotientUnitsEquivDvrResidueUnits R v`, constructs the composite tame residue homomorphism
   `pureLocalTame R K v`, proves its normalized discrete-valuation evaluation via
   `TauCeti.dvrAddVal`, establishes `IsLocalTame R K v` compatibility for every symbol-preserving
   equivalence `PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)` as well as
   uniqueness
   `IsLocalTame R K v tame ↔ tame = pureLocalTame R K v`, surjectivity, and finite place support.
3. **Closed Arithmetic Ground Witnesses and Sharpness Counterexamples**:
   evaluates `pureSymbolLift`, `pureToMilnor`, `milnorToPure`, `pureMilnorEquiv`, `pureFieldEquiv`,
   and `pureLocalTame` over `ℚ`, `ℤ`, and `ℝ`, and proves non-vanishing of `{-1, -1}` in
   `PureMilnor ℚ`, nontrivial `3`-adic tame residue of `{2, 3}`, and failure of `IsLocalTame` for
   the zero homomorphism at `(3)ℤ`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.MilnorResidueIso

universe u v

/-! ### 1. Universal Steinberg Property and Field Equivalences on `PureMilnor K` -/

private theorem isTauCetiSteinbergSymbol_milnorSym (F : Type u) [Field F] :
    TauCeti.IsSteinbergSymbol (fun a b : Fˣ ↦ PaperLib.Algebra.KTheory.milnorSym a b) :=
  TauCeti.isSteinbergSymbol_iff.mpr
    ⟨PaperLib.Algebra.KTheory.milnorSym_mul_left,
     PaperLib.Algebra.KTheory.milnorSym_mul_right,
     PaperLib.Algebra.KTheory.isSteinbergSymbol_milnorSym.steinberg⟩

private def milnorToAlgebraicK2Hom (F : Type u) [Field F] :
    TauCeti.MilnorKGroup F 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  (TauCeti.milnorKTwoHomEquiv F (PaperLib.Algebra.KTheory.AlgebraicK2 F)).symm
    ⟨PaperLib.Algebra.KTheory.milnorSym, isTauCetiSteinbergSymbol_milnorSym F⟩

private theorem milnorToAlgebraicK2Hom_milnorSymbolTwo (F : Type u) [Field F] (a b : Fˣ) :
    milnorToAlgebraicK2Hom F (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b) :=
  TauCeti.milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo F _ a b

private theorem isK2SteinbergSymbol_milnorSymbolTwo (F : Type u) [Field F] :
    PaperLib.Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (TauCeti.milnorSymbolTwo F a b)) where
  map_mul_left u₁ u₂ b := by
    rw [TauCeti.milnorSymbolTwo_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by
    rw [TauCeti.milnorSymbolTwo_mul_right, ofAdd_add]
  steinberg a ha := by
    rw [TauCeti.milnorSymbolTwo_steinberg F a ha, ofAdd_zero]

private theorem additiveAlgebraicK2_hom_ext {F : Type u} {B : Type v} [Field F] [AddCommGroup B]
    {f g : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ B}
    (h : ∀ a b : Fˣ,
      f (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b)) =
        g (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b))) :
    f = g := by
  let fMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (f (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  let gMul : PaperLib.Algebra.KTheory.AlgebraicK2 F →* Multiplicative B :=
    { toFun := fun z ↦ Multiplicative.ofAdd (g (Additive.ofMul z))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hMul : fMul = gMul :=
    PaperLib.Algebra.KTheory.AlgebraicK2.hom_ext fun a b ↦
      congrArg Multiplicative.ofAdd (h a b)
  ext z
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun hMul (Additive.toMul z))

private def algebraicK2ToMilnorGroupHom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2 where
  toFun z := Multiplicative.toAdd
    (PaperLib.Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_milnorSymbolTwo F)
      (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

private theorem algebraicK2ToMilnorGroupHom_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2ToMilnorGroupHom F
        (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b)) =
      TauCeti.milnorSymbolTwo F a b := by
  dsimp only [algebraicK2ToMilnorGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, PaperLib.Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

/-- Canonical Matsumoto additive isomorphism between `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` and
`TauCeti.MilnorKGroup F 2` over any field `F` (`\label{def:gs-mri-equivs}`). -/
def algebraicK2FieldAddEquivMilnor (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃+ TauCeti.MilnorKGroup F 2 :=
  AddMonoidHom.toAddEquiv
    (algebraicK2ToMilnorGroupHom F)
    (milnorToAlgebraicK2Hom F)
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, algebraicK2ToMilnorGroupHom_milnorSym,
        milnorToAlgebraicK2Hom_milnorSymbolTwo, AddMonoidHom.id_apply])
    (DedekindBoundary.milnorKGroupTwo_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, milnorToAlgebraicK2Hom_milnorSymbolTwo,
        algebraicK2ToMilnorGroupHom_milnorSym, AddMonoidHom.id_apply])

private theorem algebraicK2FieldAddEquivMilnor_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2FieldAddEquivMilnor F
        (Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b)) =
      TauCeti.milnorSymbolTwo F a b :=
  algebraicK2ToMilnorGroupHom_milnorSym F a b

private theorem algebraicK2FieldAddEquivMilnor_symm_milnorSymbolTwo (F : Type u) [Field F]
    (a b : Fˣ) :
    (algebraicK2FieldAddEquivMilnor F).symm (TauCeti.milnorSymbolTwo F a b) =
      Additive.ofMul (PaperLib.Algebra.KTheory.milnorSym a b) :=
  milnorToAlgebraicK2Hom_milnorSymbolTwo F a b

/-- Canonical additive equivalence identifying the quotient residue unit group at a height-one
prime `v` with the localization residue field unit group (`\label{def:gs-mri-tame}`). -/
@[expose]
def quotientUnitsEquivDvrResidueUnits (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    Additive (R ⧸ v.asIdeal)ˣ ≃+
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ :=
  (Units.mapEquiv (LocalizationInvariance.quotientEquivResidueField R v).toMulEquiv).toAdditive

/-- Local tame boundary homomorphism `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ Additive
(R ⧸ v.asIdeal)ˣ`
at a height-one prime `v` of a Dedekind domain `R` (`\label{def:gs-mri-tame}`). -/
@[expose]
def algebraicK2LocalTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ Additive (R ⧸ v.asIdeal)ˣ :=
  (quotientUnitsEquivDvrResidueUnits R v).symm.toAddMonoidHom.comp
    ((DedekindBoundary.heightOneTameHom R F v).comp
      (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom)

private theorem algebraicK2LocalTameHom_eq_symm_heightOneTameHom (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2LocalTameHom R F v z =
      (quotientUnitsEquivDvrResidueUnits R v).symm
        (DedekindBoundary.heightOneTameHom R F v (algebraicK2FieldAddEquivMilnor F z)) :=
  rfl

private theorem surjective_algebraicK2LocalTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) :
    Function.Surjective (algebraicK2LocalTameHom R F v) :=
  (quotientUnitsEquivDvrResidueUnits R v).symm.surjective.comp
    ((DedekindBoundary.heightOneTameHom_surjective R F v).comp
      (algebraicK2FieldAddEquivMilnor F).surjective)

private theorem finite_support_algebraicK2LocalTameHom (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    {v : HeightOneSpectrum R | algebraicK2LocalTameHom R F v z ≠ 0}.Finite := by
  refine (DedekindBoundary.finite_support_heightOneTameHom R F
    (algebraicK2FieldAddEquivMilnor F z)).subset fun v hv h0 ↦ hv ?_
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, h0, map_zero]

/-- Left multiplicativity `{a₁ * a₂, b} = {a₁, b} + {a₂, b}` in `PureMilnor K`
(`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_mul_left (K : Type u) [Field K] (a₁ a₂ b : Kˣ) :
    pureMilnorSym K (a₁ * a₂) b = pureMilnorSym K a₁ b + pureMilnorSym K a₂ b := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a₁ * a₂, b) 1) -
    (QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a₁, b) 1) +
      QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a₂, b) 1)) =
    (0 : ((Kˣ × Kˣ) →₀ ℤ) ⧸ milnorRelGroup K)
  rw [← map_add, ← map_sub, sub_add_eq_sub_sub,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨a₁, a₂, b, rfl⟩))

/-- Right multiplicativity `{a, b₁ * b₂} = {a, b₁} + {a, b₂}` in `PureMilnor K`
(`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_mul_right (K : Type u) [Field K] (a b₁ b₂ : Kˣ) :
    pureMilnorSym K a (b₁ * b₂) = pureMilnorSym K a b₁ + pureMilnorSym K a b₂ := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a, b₁ * b₂) 1) -
    (QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a, b₁) 1) +
      QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a, b₂) 1)) =
    (0 : ((Kˣ × Kˣ) →₀ ℤ) ⧸ milnorRelGroup K)
  rw [← map_add, ← map_sub, sub_add_eq_sub_sub,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inr ⟨a, b₁, b₂, rfl⟩))

/-- Steinberg identity `{a, 1 - a} = 0` in `PureMilnor K` whenever `1 - a ≠ 0`
(`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_steinberg (K : Type u) [Field K] (a : Kˣ) (ha : (1 : K) - (a : K) ≠ 0) :
    pureMilnorSym K a (Units.mk0 ((1 : K) - (a : K)) ha) = 0 := by
  change QuotientAddGroup.mk' (milnorRelGroup K)
    (Finsupp.single (a, Units.mk0 ((1 : K) - (a : K)) ha) 1) =
    (0 : ((Kˣ × Kˣ) →₀ ℤ) ⧸ milnorRelGroup K)
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩)

/-- Canonical `PureMilnor K` symbol `(a, b) ↦ ofAdd {a, b}` satisfies `TauCeti.IsSteinbergSymbol`
(`\label{prop:gs-mri-symbols}`). -/
theorem isSteinbergSymbol_pureSym (K : Type u) [Field K] :
    TauCeti.IsSteinbergSymbol
      (fun a b : Kˣ ↦ Multiplicative.ofAdd (pureMilnorSym K a b)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a ha ↦ ?_⟩
  · rw [pureMilnorSym_mul_left, ofAdd_add]
  · rw [pureMilnorSym_mul_right, ofAdd_add]
  · rw [pureMilnorSym_steinberg K a ha, ofAdd_zero]

/-- Extensionality for additive homomorphisms out of `PureMilnor K` on pure symbols
`pureMilnorSym K a b` (`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnor_hom_ext {K : Type u} [Field K] {B : Type v} [AddCommGroup B]
    {f g : PureMilnor K →+ B}
    (h : ∀ a b : Kˣ, f (pureMilnorSym K a b) = g (pureMilnorSym K a b)) :
    f = g := by
  have hcomp :
      f.comp (QuotientAddGroup.mk' (milnorRelGroup K)) =
        g.comp (QuotientAddGroup.mk' (milnorRelGroup K)) := by
    refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
    exact h p.1 p.2
  ext z
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (milnorRelGroup K) z
  exact DFunLike.congr_fun hcomp w

/-- Universal Steinberg symbol homomorphism `PureMilnor K →+ Additive A` attached to any
`hs : TauCeti.IsSteinbergSymbol s` (`\label{def:gs-mri-equivs}`). -/
@[expose]
def pureSymbolLift {K : Type u} [Field K] {A : Type v} [CommGroup A]
    {s : Kˣ → Kˣ → A} (hs : TauCeti.IsSteinbergSymbol s) :
    PureMilnor K →+ Additive A :=
  let pairHom : ((Kˣ × Kˣ) →₀ ℤ) →+ Additive A :=
    (Finsupp.linearCombination ℤ fun p : Kˣ × Kˣ ↦
      Additive.ofMul (s p.1 p.2)).toAddMonoidHom
  QuotientAddGroup.lift (milnorRelGroup K) pairHom (by
    have hsingle : ∀ a b : Kˣ, pairHom (Finsupp.single (a, b) 1) = Additive.ofMul (s a b) :=
      fun a b ↦ by
        dsimp only [pairHom]
        simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul]
    change milnorRelGroup K ≤ pairHom.ker
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro w ((⟨a₁, a₂, b, rfl⟩ | ⟨a, b₁, b₂, rfl⟩) | ⟨a, ha, rfl⟩)
    · change pairHom _ = 0
      rw [map_sub, map_sub, hsingle, hsingle, hsingle, hs.map_mul_left, ofMul_mul]
      abel
    · change pairHom _ = 0
      rw [map_sub, map_sub, hsingle, hsingle, hsingle, hs.map_mul_right, ofMul_mul]
      abel
    · change pairHom _ = 0
      rw [hsingle, hs.map_steinberg a ha, ofMul_one])

/-- Evaluation of `pureSymbolLift` on a pure symbol `pureMilnorSym K a b`
(`\label{def:gs-mri-equivs}`). -/
@[simp]
theorem pureSymbolLift_sym {K : Type u} [Field K] {A : Type v} [CommGroup A]
    {s : Kˣ → Kˣ → A} (hs : TauCeti.IsSteinbergSymbol s) (a b : Kˣ) :
    pureSymbolLift hs (pureMilnorSym K a b) = Additive.ofMul (s a b) := by
  change (Finsupp.linearCombination ℤ fun p : Kˣ × Kˣ ↦ Additive.ofMul (s p.1 p.2))
    (Finsupp.single (a, b) 1) = Additive.ofMul (s a b)
  simp only [Finsupp.linearCombination_single, one_smul]

/-- Canonical comparison homomorphism `PureMilnor K →+ TauCeti.MilnorKGroup K 2` sending
`pureMilnorSym K a b` to `TauCeti.milnorSymbolTwo K a b` (`\label{def:gs-mri-equivs}`). -/
@[expose]
def pureToMilnor (K : Type u) [Field K] :
    PureMilnor K →+ TauCeti.MilnorKGroup K 2 where
  toFun z :=
    Multiplicative.toAdd (Additive.toMul
      (pureSymbolLift (TauCeti.isSteinbergSymbol_milnorSymbolTwo K) z))
  map_zero' := by
    rw [map_zero, toMul_zero, toAdd_one]
  map_add' x y := by
    rw [map_add, toMul_add, toAdd_mul]

/-- Evaluation of `pureToMilnor K` on `pureMilnorSym K a b` (`\label{def:gs-mri-equivs}`). -/
@[simp]
theorem pureToMilnor_sym (K : Type u) [Field K] (a b : Kˣ) :
    pureToMilnor K (pureMilnorSym K a b) = TauCeti.milnorSymbolTwo K a b := by
  change Multiplicative.toAdd (Additive.toMul
    (pureSymbolLift (TauCeti.isSteinbergSymbol_milnorSymbolTwo K) (pureMilnorSym K a b))) = _
  rw [pureSymbolLift_sym, toMul_ofMul, toAdd_ofAdd]

/-- Inverse comparison homomorphism `TauCeti.MilnorKGroup K 2 →+ PureMilnor K` sending
`TauCeti.milnorSymbolTwo K a b` to `pureMilnorSym K a b` (`\label{def:gs-mri-equivs}`). -/
@[expose]
def milnorToPure (K : Type u) [Field K] :
    TauCeti.MilnorKGroup K 2 →+ PureMilnor K where
  toFun z :=
    Multiplicative.toAdd (Additive.toMul
      ((TauCeti.milnorKTwoHomEquiv K (Multiplicative (PureMilnor K))).symm
        ⟨fun a b ↦ Multiplicative.ofAdd (pureMilnorSym K a b),
          isSteinbergSymbol_pureSym K⟩ z))
  map_zero' := by
    rw [map_zero, toMul_zero, toAdd_one]
  map_add' x y := by
    rw [map_add, toMul_add, toAdd_mul]

/-- Evaluation of `milnorToPure K` on `TauCeti.milnorSymbolTwo K a b`
(`\label{def:gs-mri-equivs}`). -/
@[simp]
theorem milnorToPure_sym (K : Type u) [Field K] (a b : Kˣ) :
    milnorToPure K (TauCeti.milnorSymbolTwo K a b) = pureMilnorSym K a b := by
  change Multiplicative.toAdd (Additive.toMul
    ((TauCeti.milnorKTwoHomEquiv K (Multiplicative (PureMilnor K))).symm
      ⟨fun a b ↦ Multiplicative.ofAdd (pureMilnorSym K a b),
        isSteinbergSymbol_pureSym K⟩ (TauCeti.milnorSymbolTwo K a b))) = _
  rw [TauCeti.milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo, toMul_ofMul, toAdd_ofAdd]

/-- Canonical additive isomorphism `PureMilnor K ≃+ TauCeti.MilnorKGroup K 2` identifying the
`Finsupp` Steinberg quotient with the degree-two graded piece of Milnor's $K$-ring
(`\label{def:gs-mri-equivs}`). -/
@[expose]
def pureMilnorEquiv (K : Type u) [Field K] :
    PureMilnor K ≃+ TauCeti.MilnorKGroup K 2 :=
  AddMonoidHom.toAddEquiv
    (pureToMilnor K)
    (milnorToPure K)
    (pureMilnor_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, pureToMilnor_sym, milnorToPure_sym, AddMonoidHom.id_apply])
    (DedekindBoundary.milnorKGroupTwo_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, milnorToPure_sym, pureToMilnor_sym, AddMonoidHom.id_apply])

/-- Forward evaluation of `pureMilnorEquiv K` on `pureMilnorSym K a b`
(`\label{def:gs-mri-equivs}`). -/
@[simp]
theorem pureMilnorEquiv_sym (K : Type u) [Field K] (a b : Kˣ) :
    pureMilnorEquiv K (pureMilnorSym K a b) = TauCeti.milnorSymbolTwo K a b :=
  pureToMilnor_sym K a b

/-- Inverse evaluation of `pureMilnorEquiv K` on `TauCeti.milnorSymbolTwo K a b`
(`\label{def:gs-mri-equivs}`). -/
@[simp]
theorem pureMilnorEquiv_symm_sym (K : Type u) [Field K] (a b : Kˣ) :
    (pureMilnorEquiv K).symm (TauCeti.milnorSymbolTwo K a b) = pureMilnorSym K a b :=
  milnorToPure_sym K a b

/-- **Matsumoto–Milnor Field Isomorphism on `PureMilnor K`**: canonical additive equivalence
`PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)` mapping `pureMilnorSym K a b` to
`Additive.ofMul (Algebra.KTheory.milnorSym a b)` (`\label{def:gs-mri-equivs}`). -/
@[expose]
def pureFieldEquiv (K : Type u) [Field K] :
    PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K) :=
  (pureMilnorEquiv K).trans (algebraicK2FieldAddEquivMilnor K).symm

/-- Forward evaluation of `pureFieldEquiv K` on `pureMilnorSym K a b`
(`\label{thm:gs-mri-field-iso}`). -/
@[simp]
theorem pureFieldEquiv_sym (K : Type u) [Field K] (a b : Kˣ) :
    pureFieldEquiv K (pureMilnorSym K a b) =
      Additive.ofMul (Algebra.KTheory.milnorSym a b) := by
  change (algebraicK2FieldAddEquivMilnor K).symm
    (pureMilnorEquiv K (pureMilnorSym K a b)) = _
  rw [pureMilnorEquiv_sym, algebraicK2FieldAddEquivMilnor_symm_milnorSymbolTwo]

/-- Inverse evaluation of `pureFieldEquiv K` on `Algebra.KTheory.milnorSym a b`
(`\label{thm:gs-mri-field-iso}`). -/
@[simp]
theorem pureFieldEquiv_symm_sym (K : Type u) [Field K] (a b : Kˣ) :
    (pureFieldEquiv K).symm (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      pureMilnorSym K a b := by
  change (pureMilnorEquiv K).symm
    (algebraicK2FieldAddEquivMilnor K (Additive.ofMul (Algebra.KTheory.milnorSym a b))) = _
  rw [algebraicK2FieldAddEquivMilnor_milnorSym, pureMilnorEquiv_symm_sym]

/-- Uniqueness of the symbol-preserving equivalence `PureMilnor K ≃+ Additive (AlgebraicK2 K)`:
every additive equivalence sending `pureMilnorSym K a b` to `Additive.ofMul (milnorSym a b)`
equals `pureFieldEquiv K` (`\label{thm:gs-mri-field-iso}`). -/
theorem eq_pureFieldEquiv_of_sym {K : Type u} [Field K]
    (e : PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K))
    (he : ∀ a b : Kˣ, e (pureMilnorSym K a b) = Additive.ofMul (Algebra.KTheory.milnorSym a b)) :
    e = pureFieldEquiv K := by
  have hhom : e.toAddMonoidHom = (pureFieldEquiv K).toAddMonoidHom :=
    pureMilnor_hom_ext fun a b ↦ (he a b).trans (pureFieldEquiv_sym K a b).symm
  exact AddEquiv.ext fun z ↦ DFunLike.congr_fun hhom z

/-- Anti-diagonal vanishing `{a, -a} = 0` in `PureMilnor K` (`\label{prop:gs-mri-symbols}`). -/
@[simp]
theorem pureMilnorSym_neg_self (K : Type u) [Field K] (a : Kˣ) :
    pureMilnorSym K a (-a) = 0 :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_pureSym K).map_neg_self a)

/-- Skew-symmetry `{b, a} = -{a, b}` in `PureMilnor K` (`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_swap (K : Type u) [Field K] (a b : Kˣ) :
    pureMilnorSym K b a = -pureMilnorSym K a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_pureSym K).map_symm a b)

/-- Left integer-power linearity `{a ^ n, b} = n • {a, b}` in `PureMilnor K`
(`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_zpow_left (K : Type u) [Field K] (a b : Kˣ) (n : ℤ) :
    pureMilnorSym K (a ^ n) b = n • pureMilnorSym K a b :=
  Multiplicative.ofAdd.injective
    (((isSteinbergSymbol_pureSym K).map_zpow_left a b n).trans
      (ofAdd_zsmul n (pureMilnorSym K a b)).symm)

/-- Right integer-power linearity `{a, b ^ n} = n • {a, b}` in `PureMilnor K`
(`\label{prop:gs-mri-symbols}`). -/
theorem pureMilnorSym_zpow_right (K : Type u) [Field K] (a b : Kˣ) (n : ℤ) :
    pureMilnorSym K a (b ^ n) = n • pureMilnorSym K a b :=
  Multiplicative.ofAdd.injective
    (((isSteinbergSymbol_pureSym K).map_zpow_right a b n).trans
      (ofAdd_zsmul n (pureMilnorSym K a b)).symm)

/-! ### 2. Height-One Localization Identifications and Local Tame Residue Compatibility -/

/-- Exact agreement of `locToField R K v` with `algebraMap (Localization.AtPrime v.asIdeal) K`
(`\label{prop:gs-mri-loc}`). -/
theorem locToField_eq_algebraMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    locToField R K v = algebraMap (Localization.AtPrime v.asIdeal) K := by
  refine IsLocalization.ringHom_ext v.asIdeal.primeCompl ?_
  ext r
  simp only [RingHom.comp_apply]
  change IsLocalization.lift _ (algebraMap R (Localization.AtPrime v.asIdeal) r) = _
  rw [IsLocalization.lift_eq,
    ← IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal) K]

/-- Exact agreement of `locUnitField R K v` with `Units.map (algebraMap ...)` into `Kˣ`
(`\label{prop:gs-mri-loc}`). -/
theorem locUnitField_eq_unitsMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (u : (Localization.AtPrime v.asIdeal)ˣ) :
    locUnitField R K v u =
      Units.map (algebraMap (Localization.AtPrime v.asIdeal) K :
        Localization.AtPrime v.asIdeal →* K) u := by
  apply Units.ext
  change locToField R K v (u : Localization.AtPrime v.asIdeal) =
    algebraMap (Localization.AtPrime v.asIdeal) K (u : Localization.AtPrime v.asIdeal)
  rw [locToField_eq_algebraMap R K v]

private def locRedHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    Localization.AtPrime v.asIdeal →+* R ⧸ v.asIdeal :=
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  IsLocalization.lift (M := v.asIdeal.primeCompl) (g := Ideal.Quotient.mk v.asIdeal) fun s ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)

private theorem quotientEquiv_comp_locRedHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    (LocalizationInvariance.quotientEquivResidueField R v).toRingHom.comp (locRedHom R v) =
      IsLocalRing.residue (Localization.AtPrime v.asIdeal) := by
  refine IsLocalization.ringHom_ext v.asIdeal.primeCompl ?_
  ext r
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  unfold locRedHom
  rw [IsLocalization.lift_eq, LocalizationInvariance.quotientEquivResidueField_apply]
  change algebraMap (R ⧸ v.asIdeal)
      (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))
      (algebraMap R (R ⧸ v.asIdeal) r) =
    algebraMap (Localization.AtPrime v.asIdeal)
      (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))
      (algebraMap R (Localization.AtPrime v.asIdeal) r)
  rw [← IsScalarTower.algebraMap_apply R (R ⧸ v.asIdeal)
      (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)),
    ← IsScalarTower.algebraMap_apply R (Localization.AtPrime v.asIdeal)
      (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))]

/-- Compatibility of `quotientUnitsEquivDvrResidueUnits R v` with `locResUnit R v` and
`IsLocalRing.residue` (`\label{prop:gs-mri-loc}`). -/
theorem residue_eq_locResUnit (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (u : (Localization.AtPrime v.asIdeal)ˣ) :
    (quotientUnitsEquivDvrResidueUnits R v).symm
        (Additive.ofMul (Units.map
          (IsLocalRing.residue (Localization.AtPrime v.asIdeal) :
            Localization.AtPrime v.asIdeal →*
              IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) u)) =
      Additive.ofMul (locResUnit R v u) := by
  apply (quotientUnitsEquivDvrResidueUnits R v).injective
  rw [AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Units.ext
  have hcomp :=
    DFunLike.congr_fun (quotientEquiv_comp_locRedHom R v) (u : Localization.AtPrime v.asIdeal)
  exact hcomp.symm

/-- Canonical composite local tame residue homomorphism
`PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ` obtained by transporting `algebraicK2LocalTameHom`
along `pureFieldEquiv K` (`\label{def:gs-mri-tame}`). -/
@[expose]
def pureLocalTame (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ :=
  (algebraicK2LocalTameHom R K v).comp (pureFieldEquiv K).toAddMonoidHom

/-- Pointwise unfolding of `pureLocalTame R K v` (`\label{def:gs-mri-tame}`). -/
@[simp]
theorem pureLocalTame_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (z : PureMilnor K) :
    pureLocalTame R K v z = algebraicK2LocalTameHom R K v (pureFieldEquiv K z) :=
  rfl

/-- Symbol evaluation of `pureLocalTame R K v` via `TauCeti.tameSymbol` on
`Localization.AtPrime v.asIdeal` (`\label{thm:gs-mri-tame-compat}`). -/
theorem pureLocalTame_sym (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (a b : Kˣ) :
    pureLocalTame R K v (pureMilnorSym K a b) =
      (quotientUnitsEquivDvrResidueUnits R v).symm
        (Additive.ofMul (TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) K a b)) := by
  rw [pureLocalTame_apply, pureFieldEquiv_sym,
    algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
    algebraicK2FieldAddEquivMilnor_milnorSym,
    DedekindBoundary.heightOneTameHom_def,
    TauCeti.milnorKTameHom_milnorSymbolTwo]

/-- Normalized discrete-valuation formula for `pureLocalTame R K v` in terms of
`TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal)` and `locResUnit R v`
(`\label{thm:gs-mri-tame-compat}`). -/
theorem pureLocalTame_of_dvrAddVal (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {a b : Kˣ} {u : (Localization.AtPrime v.asIdeal)ˣ}
    (hu : locUnitField R K v u =
      (-1 : Kˣ) ^ (TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a *
          TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) b) *
        a ^ TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) b *
        b ^ (-TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a)) :
    pureLocalTame R K v (pureMilnorSym K a b) = Additive.ofMul (locResUnit R v u) := by
  have hu_alg :
      Units.map (algebraMap (Localization.AtPrime v.asIdeal) K :
          Localization.AtPrime v.asIdeal →* K) u =
        (-1 : Kˣ) ^ (TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a *
            TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) b) *
          a ^ TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) b *
          b ^ (-TauCeti.dvrAddVal (Localization.AtPrime v.asIdeal) a) := by
    rwa [← locUnitField_eq_unitsMap R K v u]
  rw [pureLocalTame_sym,
    TauCeti.tameSymbol_eq_of_units_map (Localization.AtPrime v.asIdeal) K hu_alg,
    residue_eq_locResUnit]

/-- `pureLocalTame R K v` satisfies `IsLocalTame R K v` at every height-one prime `v` of a
Dedekind domain `R` (`\label{thm:gs-mri-tame-compat}`). -/
theorem isLocalTame_pureLocalTame (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    IsLocalTame R K v (pureLocalTame R K v) := by
  let A := Localization.AtPrime v.asIdeal
  rw [isLocalTame_iff]
  refine ⟨fun u₁ u₂ ↦ ?_, fun u ϖ hϖ hπ ↦ ?_⟩
  · have hv₁ : TauCeti.dvrAddVal A (locUnitField R K v u₁) = 0 := by
      rw [locUnitField_eq_unitsMap]
      exact TauCeti.dvrAddVal_units_map A u₁
    have hv₂ : TauCeti.dvrAddVal A (locUnitField R K v u₂) = 0 := by
      rw [locUnitField_eq_unitsMap]
      exact TauCeti.dvrAddVal_units_map A u₂
    have hu_one :
        locUnitField R K v 1 =
          (-1 : Kˣ) ^ (TauCeti.dvrAddVal A (locUnitField R K v u₁) *
              TauCeti.dvrAddVal A (locUnitField R K v u₂)) *
            (locUnitField R K v u₁) ^ TauCeti.dvrAddVal A (locUnitField R K v u₂) *
            (locUnitField R K v u₂) ^ (-TauCeti.dvrAddVal A (locUnitField R K v u₁)) := by
      rw [hv₁, hv₂, mul_zero, neg_zero, zpow_zero, zpow_zero, zpow_zero, mul_one, mul_one,
        map_one]
    rw [pureLocalTame_of_dvrAddVal R K v hu_one, map_one, ofMul_one]
  · have hπ_alg : algebraMap A K ϖ ≠ 0 := by
      rwa [← locToField_eq_algebraMap R K v]
    let π : Kˣ := Units.mk0 (locToField R K v ϖ) hπ
    have hπ_eq : π = Units.mk0 (algebraMap A K ϖ) hπ_alg :=
      Units.ext (by
        change locToField R K v ϖ = algebraMap A K ϖ
        rw [locToField_eq_algebraMap R K v])
    have hvu : TauCeti.dvrAddVal A (locUnitField R K v u) = 0 := by
      rw [locUnitField_eq_unitsMap]
      exact TauCeti.dvrAddVal_units_map A u
    have hvπ : TauCeti.dvrAddVal A π = 1 := by
      rw [hπ_eq]
      exact TauCeti.dvrAddVal_irreducible A hϖ hπ_alg
    have hu_rel :
        locUnitField R K v u =
          (-1 : Kˣ) ^ (TauCeti.dvrAddVal A (locUnitField R K v u) * TauCeti.dvrAddVal A π) *
            (locUnitField R K v u) ^ TauCeti.dvrAddVal A π *
            π ^ (-TauCeti.dvrAddVal A (locUnitField R K v u)) := by
      rw [hvu, hvπ, zero_mul, neg_zero, zpow_zero, zpow_one, zpow_zero, one_mul, mul_one]
    exact pureLocalTame_of_dvrAddVal R K v hu_rel

/-- Every symbol-preserving equivalence `e : PureMilnor K ≃+ Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 K)`
intertwines `algebraicK2LocalTameHom R K v` with `IsLocalTame R K v`
(`\label{thm:gs-mri-tame-compat}`). -/
theorem isLocalTame_comp_equiv (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R)
    (e : PureMilnor K ≃+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K))
    (he : ∀ a b : Kˣ, e (pureMilnorSym K a b) = Additive.ofMul (Algebra.KTheory.milnorSym a b)) :
    IsLocalTame R K v ((algebraicK2LocalTameHom R K v).comp e.toAddMonoidHom) := by
  rw [eq_pureFieldEquiv_of_sym e he]
  exact isLocalTame_pureLocalTame R K v

/-- **Existence and Uniqueness Characterization of `IsLocalTame`**: an additive homomorphism
`tame : PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ` satisfies `IsLocalTame R K v tame` if and only
if `tame = pureLocalTame R K v` (`\label{thm:gs-mri-tame-compat}`). -/
theorem isLocalTame_iff_eq (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R)
    (tame : PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ) :
    IsLocalTame R K v tame ↔ tame = pureLocalTame R K v := by
  refine ⟨fun htame ↦ ?_, fun h ↦ h ▸ isLocalTame_pureLocalTame R K v⟩
  let A := Localization.AtPrime v.asIdeal
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ_alg : algebraMap A K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hϖ.ne_zero
  have hπ : locToField R K v ϖ ≠ 0 := by
    rw [locToField_eq_algebraMap R K v]
    exact hπ_alg
  let π : Kˣ := Units.mk0 (locToField R K v ϖ) hπ
  have hpure := isLocalTame_pureLocalTame R K v
  rw [isLocalTame_iff] at htame hpure
  let δ : PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ := tame - pureLocalTame R K v
  have hδ_uu : ∀ u₁ u₂ : Aˣ,
      δ (pureMilnorSym K (locUnitField R K v u₁) (locUnitField R K v u₂)) = 0 := fun u₁ u₂ ↦ by
    change tame _ - pureLocalTame R K v _ = 0
    rw [htame.1 u₁ u₂, hpure.1 u₁ u₂, sub_self]
  have hδ_uπ : ∀ u : Aˣ,
      δ (pureMilnorSym K (locUnitField R K v u) π) = 0 := fun u ↦ by
    change tame _ - pureLocalTame R K v _ = 0
    rw [htame.2 u ϖ hϖ hπ, hpure.2 u ϖ hϖ hπ, sub_self]
  have hδ_πu : ∀ w : Aˣ,
      δ (pureMilnorSym K π (locUnitField R K v w)) = 0 := fun w ↦ by
    rw [pureMilnorSym_swap, map_neg, hδ_uπ, neg_zero]
  have hδ_ππ : δ (pureMilnorSym K π π) = 0 := by
    have hnegπ : -π = locUnitField R K v (-1) * π :=
      Units.ext (by
        change -(locToField R K v ϖ) = locToField R K v (-1 : A) * locToField R K v ϖ
        rw [map_neg, map_one, neg_one_mul])
    have h0 : δ (pureMilnorSym K π (-π)) = 0 := by
      rw [pureMilnorSym_neg_self, map_zero]
    rw [hnegπ, pureMilnorSym_mul_right, map_add, hδ_πu (-1), zero_add] at h0
    exact h0
  have hδ_zero : δ = 0 := pureMilnor_hom_ext fun a b ↦ by
    obtain ⟨α, u, ha_smul⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
    obtain ⟨β, w, hb_smul⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ b.ne_zero
    have ha : a = locUnitField R K v u * π ^ α :=
      Units.ext (by
        rw [locUnitField_eq_unitsMap]
        simpa [π, locToField_eq_algebraMap R K v, Units.smul_def, Algebra.smul_def] using ha_smul)
    have hb : b = locUnitField R K v w * π ^ β :=
      Units.ext (by
        rw [locUnitField_eq_unitsMap]
        simpa [π, locToField_eq_algebraMap R K v, Units.smul_def, Algebra.smul_def] using hb_smul)
    rw [AddMonoidHom.zero_apply, ha, hb, pureMilnorSym_mul_left, map_add,
      pureMilnorSym_mul_right, pureMilnorSym_mul_right, map_add, map_add,
      pureMilnorSym_zpow_right, pureMilnorSym_zpow_left,
      pureMilnorSym_zpow_left, pureMilnorSym_zpow_right,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      hδ_uu, hδ_uπ, hδ_πu, hδ_ππ]
    simp only [smul_zero, add_zero]
  exact AddMonoidHom.ext fun z ↦ sub_eq_zero.mp (DFunLike.congr_fun hδ_zero z)

/-- Surjectivity of `pureLocalTame R K v` onto `Additive (R ⧸ v.asIdeal)ˣ`
(`\label{thm:gs-mri-tame-compat}`). -/
theorem surjective_pureLocalTame (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    Function.Surjective (pureLocalTame R K v) :=
  (surjective_algebraicK2LocalTameHom R K v).comp (pureFieldEquiv K).surjective

/-- Finite place support of `pureLocalTame R K v z` across `HeightOneSpectrum R` for every
`z : PureMilnor K` (`\label{thm:gs-mri-tame-compat}`). -/
theorem finite_support_pureTame (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (z : PureMilnor K) :
    {v : HeightOneSpectrum R | pureLocalTame R K v z ≠ 0}.Finite :=
  finite_support_algebraicK2LocalTameHom R K (pureFieldEquiv K z)

/-! ### 3. Closed Arithmetic Ground Witnesses and Sharpness Counterexamples -/

/-- Closed ground producer evaluating `pureSymbolLift` on the real Hilbert symbol over `ℝ`
(`\label{prop:gs-mri-ground}`). -/
theorem ground_pureSymbol_lift :
    pureSymbolLift TauCeti.isSteinbergSymbol_hilbertSymbol_real (pureMilnorSym ℝ 1 1) = 0 := by
  rw [pureSymbolLift_sym, TauCeti.isSteinbergSymbol_hilbertSymbol_real.map_one_left, ofMul_one]

/-- Closed ground producer evaluating `pureToMilnor`, `milnorToPure`, and `pureMilnorEquiv` on the
order-two symbol `{-1, -1}` over `ℚ` (`\label{prop:gs-mri-ground}`). -/
theorem ground_pureMilnor_rat :
    pureToMilnor ℚ (pureMilnorSym ℚ (-1) (-1)) = TauCeti.milnorSymbolTwo ℚ (-1) (-1) ∧
      milnorToPure ℚ (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = pureMilnorSym ℚ (-1) (-1) ∧
      pureMilnorEquiv ℚ (pureMilnorSym ℚ (-1) (-1)) = TauCeti.milnorSymbolTwo ℚ (-1) (-1) :=
  ⟨pureToMilnor_sym ℚ (-1) (-1),
    milnorToPure_sym ℚ (-1) (-1),
    pureMilnorEquiv_sym ℚ (-1) (-1)⟩

/-- Closed ground producer exercising `pureFieldEquiv` and `pureLocalTame` over `(ℤ, ℚ)` at the
height-one prime `(3)ℤ` (`\label{prop:gs-mri-ground}`). -/
theorem ground_pureTame_int :
    pureFieldEquiv ℚ (pureMilnorSym ℚ (-1) (-1)) =
        Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) ∧
      IsLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree
        (pureLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree) ∧
      pureLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree
        (pureMilnorSym ℚ (-1) (-1)) = 0 := by
  refine ⟨pureFieldEquiv_sym ℚ (-1) (-1),
    isLocalTame_pureLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree, ?_⟩
  have hneg : (-1 : ℚˣ) =
      locUnitField ℤ ℚ DedekindBoundary.intHeightOneThree (-1) :=
    Units.ext (by
      change (-1 : ℚ) = locToField ℤ ℚ DedekindBoundary.intHeightOneThree (-1)
      rw [map_neg, map_one])
  rw [hneg]
  exact (isLocalTame_iff ℤ ℚ DedekindBoundary.intHeightOneThree _).mp
    (isLocalTame_pureLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree) |>.1 (-1) (-1)

/-- Non-triviality witness: `{-1, -1} ≠ 0` in `PureMilnor ℚ`
(`\label{prop:gs-mri-sharpness}`). -/
theorem pureMilnorSym_rat_ne_zero :
    pureMilnorSym ℚ (-1) (-1) ≠ 0 := by
  intro h0
  apply DedekindBoundary.milnorSymbolTwo_rat_neg_one_ne_zero
  rw [← pureMilnorEquiv_sym ℚ (-1) (-1), h0, map_zero]

/-- Non-vanishing `3`-adic tame residue witness: `{2, 3}` in `PureMilnor ℚ` has nonzero local tame
boundary at `(3)ℤ` (`\label{prop:gs-mri-sharpness}`). -/
theorem pureLocalTame_three_ne_zero :
    pureLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree
      (pureMilnorSym ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num))) ≠ 0 := by
  intro h0
  apply DedekindBoundary.milnorSymbolTwo_rat_two_three_notMem_integralTameKernel
  rw [DedekindBoundary.mem_integralTameKernel_iff]
  intro v
  by_cases hv : v = DedekindBoundary.intHeightOneThree
  · subst hv
    rw [pureLocalTame_apply, pureFieldEquiv_sym,
      algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
      algebraicK2FieldAddEquivMilnor_milnorSym] at h0
    exact (quotientUnitsEquivDvrResidueUnits ℤ
      DedekindBoundary.intHeightOneThree).symm.injective
      (h0.trans (map_zero _).symm)
  · have hv_not : v ∉ ({DedekindBoundary.intHeightOneThree} : Set (HeightOneSpectrum ℤ)) :=
      fun hmem ↦ hv (Set.mem_singleton_iff.mp hmem)
    exact (DedekindBoundary.mem_tameKernel_iff ℤ ℚ).mp
      DedekindBoundary.milnorSymbolTwo_rat_two_three_mem_tameKernel_three v hv_not

/-- Sharpness witness: the zero homomorphism `PureMilnor ℚ →+ Additive (ℤ ⧸ (3)ℤ)ˣ` fails
`IsLocalTame ℤ ℚ intHeightOneThree` (`\label{prop:gs-mri-sharpness}`). -/
theorem not_isLocalTame_zero :
    ¬ IsLocalTame ℤ ℚ DedekindBoundary.intHeightOneThree 0 := by
  intro h0
  have heq := (isLocalTame_iff_eq ℤ ℚ DedekindBoundary.intHeightOneThree 0).mp h0
  exact pureLocalTame_three_ne_zero (DFunLike.congr_fun heq.symm _)

end PaperLib.Algebra.KTheory.GarlandSiegel.MilnorResidueIso

end
