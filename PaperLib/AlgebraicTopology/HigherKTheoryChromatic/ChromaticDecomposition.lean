/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ChromaticPeriodicity.Completion
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ChromaticPeriodicity.Spectrum

/-!
# Chromatic Localization, Prime-Wise Decomposition, and Chebolu's Classification

Under standard Lean axioms, localization and thick-subcategory infrastructure together with
`@[megatheorem_corollary]`
consequences of `hopkins_smith_thick_subcategory` on `TauCeti.SymmetricSpectrum`:
(1) $p$-local/rational/torsion abelian groups and categorical `IsZLocalizedAtPrime`,
(2) `stableThickClosure`, `principalStableThick`, `IsPrincipalStableThick`, `IsStableTensorIdeal`,
and Morava $K$-theory bridges (`moravaKZero`, `moravaKInfty`, `maximalTorsionIdeal`),
(3) the `ℕ∞`-indexed tower `chromaticTowerENat`, $p$-local principality, prime separations below
`maximalTorsionIdeal`, and Chebolu intersection ideals `cheboluIdeal` / `globalTorsionSubcat`,
(4) (under standard Lean axioms) `IsCheboluSystem` and `@[megatheorem_corollary]`
`HasCheboluGlobalClassification`.

## Main declarations

* `AddCommGroup.{IsPLocalAddGroup, IsRationalAddGroup, IsTorsionAddGroup,
  isPLocalAddGroup_intLocalAtPrime, isPLocalAddGroup_rat, not_isPLocalAddGroup_int,
  not_isRationalAddGroup_int, isRationalAddGroup_of_isPLocalAddGroup_of_ne,
  subsingleton_of_isPLocalAddGroup_of_ne_of_isTorsionAddGroup}`;
  `CategoryTheory.{isIso_nsmul_id_of_isZLocalizedAtPrime_of_ne,
  isZero_of_isZLocalizedAtPrime_of_ne_of_torsion}`.
* `TauCeti.SymmetricSpectrum.{stableThickClosure, principalStableThick, IsPrincipalStableThick,
  not_isPrincipalStableThick_bot, IsStableTensorIdeal, not_isStableTensorIdeal_singleton_unit,
  moravaKZero, moravaKInfty, maximalTorsionIdeal, moravaK_generator_degree,
  chromaticTowerENat, chromaticTowerENat_exhaust, pLocalThickClosure, pLocalPrincipalThick,
  isPrimeThickSmashIdeal_chromaticTowerENat_two_two, cheboluIdeal, globalTorsionSubcat,
  IsCheboluSystem, not_isCheboluSystem_const_top, HasCheboluGlobalClassification}`.
-/

public section

/-! ### 1. $p$-Local and Rational Abelian Groups & Categorical Localization (in Lean with standard
axioms) -/

namespace AddCommGroup

/-- An abelian group `A` is *$p$-local* if `q • ·` is bijective for every prime `q ≠ p`. -/
def IsPLocalAddGroup (p : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun a : A ↦ q • a)

/-- Definitional unfolding of `IsPLocalAddGroup`. -/
theorem isPLocalAddGroup_def (p : ℕ) (A : Type*) [AddCommGroup A] :
    IsPLocalAddGroup p A ↔
      ∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun a : A ↦ q • a) := Iff.rfl

/-- Characterization of `IsPLocalAddGroup` via bijectivity of prime scalar multiplication. -/
@[grind =] lemma isPLocalAddGroup_iff (p : ℕ) (A : Type*) [AddCommGroup A] :
    IsPLocalAddGroup p A ↔
      ∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun a : A ↦ q • a) := Iff.rfl

/-- An abelian group `A` is *rational* if `n • ·` is bijective for every `n > 0`. -/
def IsRationalAddGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, 0 < n → Function.Bijective (fun a : A ↦ n • a)

/-- Definitional unfolding of `IsRationalAddGroup`. -/
theorem isRationalAddGroup_def (A : Type*) [AddCommGroup A] :
    IsRationalAddGroup A ↔
      ∀ n : ℕ, 0 < n → Function.Bijective (fun a : A ↦ n • a) := Iff.rfl

/-- Characterization of `IsRationalAddGroup` via bijectivity of positive integer multiplication. -/
@[grind =] lemma isRationalAddGroup_iff (A : Type*) [AddCommGroup A] :
    IsRationalAddGroup A ↔
      ∀ n : ℕ, 0 < n → Function.Bijective (fun a : A ↦ n • a) := Iff.rfl

/-- An additive abelian group `A` is *torsion* if every `a : A` is annihilated by some `n > 0`. -/
def IsTorsionAddGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0

/-- Definitional unfolding of `IsTorsionAddGroup`. -/
theorem isTorsionAddGroup_def (A : Type*) [AddCommGroup A] :
    IsTorsionAddGroup A ↔ ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0 := Iff.rfl

/-- Characterization of `IsTorsionAddGroup` by existence of positive annihilators. -/
@[grind =] lemma isTorsionAddGroup_iff (A : Type*) [AddCommGroup A] :
    IsTorsionAddGroup A ↔ ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0 := Iff.rfl

/-- Every additive equivalence preserves `IsPLocalAddGroup`. -/
theorem isPLocalAddGroup_of_addEquiv {p : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (hA : IsPLocalAddGroup p A) : IsPLocalAddGroup p B := fun q hq hqp ↦ by
  have heq : (fun b : B ↦ q • b) = e ∘ (fun a : A ↦ q • a) ∘ e.symm :=
    funext fun b ↦ by simp [map_nsmul]
  rw [heq]; exact e.bijective.comp ((hA q hq hqp).comp e.symm.bijective)

/-- An additive equivalence `A ≃+ B` preserves and reflects `IsPLocalAddGroup p`. -/
theorem isPLocalAddGroup_iff_of_addEquiv {p : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : IsPLocalAddGroup p A ↔ IsPLocalAddGroup p B :=
  ⟨isPLocalAddGroup_of_addEquiv e, isPLocalAddGroup_of_addEquiv e.symm⟩

/-- Every subsingleton additive abelian group is $p$-local for every `p : ℕ`. -/
theorem isPLocalAddGroup_of_subsingleton (p : ℕ) (A : Type*) [AddCommGroup A] [Subsingleton A] :
    IsPLocalAddGroup p A :=
  fun _ _ _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun a ↦ ⟨a, Subsingleton.elim _ _⟩⟩

/-- The localized ring $\mathbb{Z}_{(p)}$ (`BrownPeterson.IntLocalAtPrime p`) is $p$-local. -/
theorem isPLocalAddGroup_intLocalAtPrime (p : ℕ) [Fact p.Prime] :
    IsPLocalAddGroup p (BrownPeterson.IntLocalAtPrime p) := fun q hq hqp ↦ by
  obtain ⟨u, hu⟩ := BrownPeterson.isUnit_natCast_intLocalAtPrime_of_ne p hq hqp
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨↑u⁻¹ * b, ?_⟩⟩
  · have hmul : (u : BrownPeterson.IntLocalAtPrime p) * a = u * b := by
      simpa only [nsmul_eq_mul, hu] using hab
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      congrArg (fun x : BrownPeterson.IntLocalAtPrime p ↦ ↑u⁻¹ * x) hmul
  · dsimp only; rw [nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- The rational numbers `ℚ` form a rational (uniquely divisible) additive abelian group. -/
theorem isRationalAddGroup_rat : IsRationalAddGroup ℚ := fun n hn ↦ by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun a b hab ↦ mul_left_cancel₀ hn0 (by simpa only [nsmul_eq_mul] using hab),
    fun b ↦ ⟨(n : ℚ)⁻¹ * b, ?_⟩⟩
  dsimp only; rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]

/-- The rational numbers `ℚ` are $p$-local for every `p : ℕ`. -/
theorem isPLocalAddGroup_rat (p : ℕ) : IsPLocalAddGroup p ℚ :=
  fun q hq _ ↦ isRationalAddGroup_rat q hq.pos

/-- Concrete `[Nontrivial]` negative witness: `ℤ` is not $p$-local for any `p : ℕ`. -/
theorem not_isPLocalAddGroup_int (p : ℕ) : ¬ IsPLocalAddGroup p ℤ := fun h ↦ by
  by_cases hp2 : p = 2
  · obtain ⟨a, ha⟩ := (h 3 Nat.prime_three (by omega)).2 1
    have : (3 : ℤ) * a = 1 := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ha
    omega
  · obtain ⟨a, ha⟩ := (h 2 Nat.prime_two (by omega)).2 1
    have : (2 : ℤ) * a = 1 := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ha
    omega

/-- Concrete `[Nontrivial]` negative witness: `ℤ` is not a rational additive group. -/
theorem not_isRationalAddGroup_int : ¬ IsRationalAddGroup ℤ := fun h ↦ by
  obtain ⟨a, ha⟩ := (h 2 (by omega)).2 1
  have : (2 : ℤ) * a = 1 := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using ha
  omega

/-- Concrete `[Nontrivial]` positive witness: `ZMod p` is a torsion group for `p ≠ 0`. -/
theorem isTorsionAddGroup_zmod (p : ℕ) [NeZero p] : IsTorsionAddGroup (ZMod p) := fun a ↦
  ⟨p, NeZero.pos p, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

/-- Concrete `[Nontrivial]` negative witness: `ℤ` is not a torsion group. -/
theorem not_isTorsionAddGroup_int : ¬ IsTorsionAddGroup ℤ := fun h ↦ by
  obtain ⟨n, hn, h0⟩ := h 1
  have : (n : ℤ) = 0 := by simpa only [nsmul_eq_mul, mul_one] using h0
  omega

/-- **Disjoint-prime rationality**: an abelian group that is both $p$-local and $q$-local for
distinct `p ≠ q` is rational (uniquely divisible by every `n > 0`). -/
theorem isRationalAddGroup_of_isPLocalAddGroup_of_ne {p q : ℕ} (hpq : p ≠ q)
    {A : Type*} [AddCommGroup A] (hp : IsPLocalAddGroup p A) (hq : IsPLocalAddGroup q A) :
    IsRationalAddGroup A := fun n hn ↦ by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨fun _ _ h ↦ by simpa only [one_nsmul] using h, fun a ↦ ⟨a, one_nsmul a⟩⟩
    · obtain ⟨r, hr, k, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hn
      have hr_bij : Function.Bijective (fun a : A ↦ r • a) :=
        if hrp : r = p then hq r hr (hrp ▸ hpq) else hp r hr hrp
      have heq : (fun a : A ↦ (r * k) • a) =
          (fun a : A ↦ r • a) ∘ (fun a : A ↦ k • a) := funext (mul_smul r k)
      rw [heq]; exact hr_bij.comp (ih k (lt_mul_of_one_lt_left hk_pos hr.one_lt) hk_pos)

/-- A uniquely divisible torsion abelian group is `Subsingleton`. -/
theorem subsingleton_of_isRationalAddGroup_of_isTorsionAddGroup {A : Type*} [AddCommGroup A]
    (hrat : IsRationalAddGroup A) (htors : IsTorsionAddGroup A) : Subsingleton A := by
  have hzero : ∀ a : A, a = 0 := fun a ↦ by
    obtain ⟨n, hn, hna⟩ := htors a; exact (hrat n hn).1 (hna.trans (smul_zero n).symm)
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

/-- A torsion abelian group that is both $p$-local and $q$-local for `p ≠ q` is `Subsingleton`. -/
theorem subsingleton_of_isPLocalAddGroup_of_ne_of_isTorsionAddGroup {p q : ℕ} (hpq : p ≠ q)
    {A : Type*} [AddCommGroup A] (hp : IsPLocalAddGroup p A) (hq : IsPLocalAddGroup q A)
    (htors : IsTorsionAddGroup A) : Subsingleton A :=
  subsingleton_of_isRationalAddGroup_of_isTorsionAddGroup
    (isRationalAddGroup_of_isPLocalAddGroup_of_ne hpq hp hq) htors
end AddCommGroup

namespace CategoryTheory
open Category Limits
/-- In any preadditive category `C`, if `X` is both $\mathbb{Z}_{(p)}$-local and
$\mathbb{Z}_{(q)}$-local for `p ≠ q`, then `n • 𝟙 X` is an isomorphism for every `n > 0`. -/
theorem isIso_nsmul_id_of_isZLocalizedAtPrime_of_ne {C : Type*} [Category* C] [Preadditive C]
    {p q : ℕ} (hpq : p ≠ q) {X : C}
    (hp : IsZLocalizedAtPrime p X) (hq : IsZLocalizedAtPrime q X) :
    ∀ n : ℕ, 0 < n → IsIso (n • 𝟙 X) := fun n hn ↦ by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simpa only [one_nsmul] using (inferInstance : IsIso (𝟙 X))
    · obtain ⟨r, hr, k, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hn
      have : IsIso (r • 𝟙 X) :=
        if hrp : r = p then (isZLocalizedAtPrime_iff q X).1 hq r hr (hrp ▸ hpq)
        else (isZLocalizedAtPrime_iff p X).1 hp r hr hrp
      have : IsIso (k • 𝟙 X) := ih k (lt_mul_of_one_lt_left hk_pos hr.one_lt) hk_pos
      have hcomp : (r * k) • 𝟙 X = (r • 𝟙 X) ≫ (k • 𝟙 X) := by
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, id_comp, ← mul_smul]
      rw [hcomp]; infer_instance

/-- In any preadditive category `C`, a torsion object (`∃ m > 0, m • 𝟙 X = 0`) that is both
$\mathbb{Z}_{(p)}$-local and $\mathbb{Z}_{(q)}$-local for `p ≠ q` is a zero object. -/
theorem isZero_of_isZLocalizedAtPrime_of_ne_of_torsion {C : Type*} [Category* C] [Preadditive C]
    {p q : ℕ} (hpq : p ≠ q) {X : C}
    (hp : IsZLocalizedAtPrime p X) (hq : IsZLocalizedAtPrime q X)
    (htors : ∃ m : ℕ, 0 < m ∧ m • 𝟙 X = 0) : IsZero X := by
  obtain ⟨m, hm, hm0⟩ := htors
  have : IsIso (m • 𝟙 X) := isIso_nsmul_id_of_isZLocalizedAtPrime_of_ne hpq hp hq m hm
  exact (IsZero.iff_id_eq_zero X).2 <| (IsIso.inv_hom_id (m • 𝟙 X)).symm.trans <|
    (congrArg (inv (m • 𝟙 X) ≫ ·) hm0).trans comp_zero
end CategoryTheory

/-! ### 2. Stable Thick Closure, Principal Subcategories, and Morava $K$-Theory (in Lean with
standard axioms) -/

namespace TauCeti
namespace SymmetricSpectrum
open CategoryTheory MonoidalCategory Limits PaperLib.SymmetricSpectrum
open scoped ZeroObject

private lemma enat_coe_succ_le_of_lt {a : ℕ} {b : ℕ∞} (h : (a : ℕ∞) < b) :
    ((a + 1 : ℕ) : ℕ∞) ≤ b :=
  match b, h with
  | ⊤, _ => le_top
  | (c : ℕ), h => Nat.cast_le.2 (Nat.succ_le_of_lt (Nat.cast_lt.1 h))

private lemma enat_two_le_of_one_le_of_ne_one {x : ℕ∞} (h1 : 1 ≤ x) (hne : x ≠ 1) :
    ((2 : ℕ) : ℕ∞) ≤ x :=
  match x, h1, hne with
  | ⊤, _, _ => le_top
  | (a : ℕ), h1, hne => by
    have ha1 : 1 ≤ a := Nat.cast_le.1 h1
    have ha_ne : a ≠ 1 := fun h ↦ hne (congrArg Nat.cast h)
    exact Nat.cast_le.2 (by omega)

section StableThickClosure

/-- The *stable thick closure* of `S`: the smallest stable thick subcategory containing `S`. -/
def stableThickClosure (S : ObjectProperty SymmetricSpectrum) : ObjectProperty SymmetricSpectrum :=
  sInf {P : ObjectProperty SymmetricSpectrum | IsStableThick P ∧ S ≤ P}

/-- Definitional unfolding of `stableThickClosure`. -/
theorem stableThickClosure_def (S : ObjectProperty SymmetricSpectrum) :
    stableThickClosure S = sInf {P | IsStableThick P ∧ S ≤ P} := by
  unfold stableThickClosure; rfl

/-- The stable thick closure of any object property is a stable thick subcategory. -/
theorem isStableThick_stableThickClosure (S : ObjectProperty SymmetricSpectrum) :
    IsStableThick (stableThickClosure S) := isStableThick_sInf fun _ hP ↦ hP.1
attribute [instance] isStableThick_stableThickClosure

/-- Every object property is contained in its stable thick closure. -/
theorem le_stableThickClosure (S : ObjectProperty SymmetricSpectrum) : S ≤ stableThickClosure S :=
  le_sInf fun _ hP ↦ hP.2

/-- Adjunction characterization: `stableThickClosure S ≤ P` iff `S ≤ P` for stable thick `P`. -/
@[simp, grind =] theorem stableThickClosure_le_iff {S P : ObjectProperty SymmetricSpectrum}
    [hP : IsStableThick P] : stableThickClosure S ≤ P ↔ S ≤ P :=
  ⟨(le_stableThickClosure S).trans, fun hSP ↦ sInf_le ⟨hP, hSP⟩⟩

/-- `stableThickClosure` is monotone with respect to inclusion of object properties. -/
theorem monotone_stableThickClosure : Monotone stableThickClosure := fun _ _ hST ↦
  stableThickClosure_le_iff.2 (hST.trans (le_stableThickClosure _))

/-- `stableThickClosure` is idempotent. -/
@[simp, grind =] theorem stableThickClosure_idem (S : ObjectProperty SymmetricSpectrum) :
    stableThickClosure (stableThickClosure S) = stableThickClosure S :=
  le_antisymm (stableThickClosure_le_iff.2 le_rfl) (le_stableThickClosure _)

/-- A stable thick subcategory equals its own stable thick closure. -/
theorem IsStableThick.stableThickClosure_eq_self {P : ObjectProperty SymmetricSpectrum}
    [IsStableThick P] : stableThickClosure P = P :=
  le_antisymm (stableThickClosure_le_iff.2 le_rfl) (le_stableThickClosure P)

/-- The stable thick closure of the sphere spectrum `{𝕊}` is `IsFiniteSpectrum`. -/
theorem stableThickClosure_unit_eq_isFiniteSpectrum :
    stableThickClosure (fun X : SymmetricSpectrum ↦ X = 𝟙_ SymmetricSpectrum) =
      IsFiniteSpectrum :=
  le_antisymm (stableThickClosure_le_iff.2 fun _ hX ↦ hX ▸ isFiniteSpectrum_unit)
    (isFiniteSpectrum_le_iff.2 (le_stableThickClosure _ _ rfl))

/-- `stableThickClosure S` consists of finite spectra iff `S` consists of finite spectra. -/
theorem stableThickClosure_le_isFiniteSpectrum_iff
    (S : ObjectProperty SymmetricSpectrum) :
    stableThickClosure S ≤ IsFiniteSpectrum ↔ S ≤ IsFiniteSpectrum :=
  stableThickClosure_le_iff

/-- The *principal stable thick subcategory* generated by `X : SymmetricSpectrum`. -/
def principalStableThick (X : SymmetricSpectrum) : ObjectProperty SymmetricSpectrum :=
  stableThickClosure (fun Y : SymmetricSpectrum ↦ Y = X)

/-- Definitional unfolding of `principalStableThick`. -/
theorem principalStableThick_def (X : SymmetricSpectrum) :
    principalStableThick X = stableThickClosure (fun Y : SymmetricSpectrum ↦ Y = X) := by
  unfold principalStableThick; rfl

/-- The principal stable thick subcategory generated by `X` is a stable thick subcategory. -/
theorem isStableThick_principalStableThick (X : SymmetricSpectrum) :
    IsStableThick (principalStableThick X) := isStableThick_stableThickClosure _
attribute [instance] isStableThick_principalStableThick

/-- Every symmetric spectrum belongs to the principal stable thick subcategory it generates. -/
@[simp] theorem principalStableThick_self (X : SymmetricSpectrum) : principalStableThick X X :=
  le_stableThickClosure _ X rfl

/-- `principalStableThick X ≤ P` iff `P X` for any stable thick subcategory `P`. -/
@[simp, grind =] theorem principalStableThick_le_iff {X : SymmetricSpectrum}
    {P : ObjectProperty SymmetricSpectrum} [IsStableThick P] :
    principalStableThick X ≤ P ↔ P X := by
  rw [principalStableThick_def, stableThickClosure_le_iff]
  exact ⟨fun h ↦ h X rfl, fun h _ hY ↦ hY ▸ h⟩

/-- `principalStableThick 0` is the intersection of all stable thick subcategories. -/
theorem principalStableThick_zero :
    principalStableThick (0 : SymmetricSpectrum) = sInf {P | IsStableThick P} :=
  le_antisymm (le_sInf fun P hP ↦ (@principalStableThick_le_iff _ P hP).2 hP.prop_zero)
    (sInf_le (isStableThick_principalStableThick 0))

/-- The principal stable thick subcategory of the sphere spectrum is `IsFiniteSpectrum`. -/
@[simp, grind =] theorem principalStableThick_unit :
    principalStableThick (𝟙_ SymmetricSpectrum) = IsFiniteSpectrum :=
  stableThickClosure_unit_eq_isFiniteSpectrum

/-- Stably equivalent symmetric spectra generate the same principal stable thick subcategory. -/
theorem principalStableThick_of_stablyEquivalent {X Y : SymmetricSpectrum}
    (h : StablyEquivalent X Y) : principalStableThick X = principalStableThick Y :=
  le_antisymm
    (principalStableThick_le_iff.2
      (IsStableThick.prop_of_stablyEquivalent h (principalStableThick_self Y)))
    (principalStableThick_le_iff.2
      (IsStableThick.prop_of_stablyEquivalent h.symm (principalStableThick_self X)))

/-- Every principal stable thick subcategory generated by a finite spectrum lies in
`IsFiniteSpectrum`. -/
theorem principalStableThick_le_isFiniteSpectrum {X : SymmetricSpectrum}
    (hX : IsFiniteSpectrum X) : principalStableThick X ≤ IsFiniteSpectrum :=
  principalStableThick_le_iff.2 hX

/-- `P` is *principal stable thick (of finite spectra)* if `P = principalStableThick X` for some
finite `X`. -/
def IsPrincipalStableThick (P : ObjectProperty SymmetricSpectrum) : Prop :=
  ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧ P = principalStableThick X

/-- Definitional unfolding of `IsPrincipalStableThick`. -/
theorem isPrincipalStableThick_def (P : ObjectProperty SymmetricSpectrum) :
    IsPrincipalStableThick P ↔
      ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧ P = principalStableThick X := Iff.rfl

/-- Characterization of `IsPrincipalStableThick` by existence of a finite generator. -/
@[grind =] theorem isPrincipalStableThick_iff (P : ObjectProperty SymmetricSpectrum) :
    IsPrincipalStableThick P ↔
      ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧ P = principalStableThick X := Iff.rfl

/-- `IsFiniteSpectrum` is principal stable thick, generated by the sphere spectrum. -/
theorem isPrincipalStableThick_isFiniteSpectrum : IsPrincipalStableThick IsFiniteSpectrum :=
  ⟨𝟙_ SymmetricSpectrum, isFiniteSpectrum_unit, principalStableThick_unit.symm⟩

/-- `principalStableThick X` is principal stable thick whenever `X` is a finite spectrum. -/
theorem isPrincipalStableThick_principalStableThick {X : SymmetricSpectrum}
    (hX : IsFiniteSpectrum X) : IsPrincipalStableThick (principalStableThick X) := ⟨X, hX, rfl⟩

/-- Every principal stable thick subcategory is a stable thick subcategory. -/
theorem IsPrincipalStableThick.isStableThick {P : ObjectProperty SymmetricSpectrum}
    (hP : IsPrincipalStableThick P) : IsStableThick P := by
  obtain ⟨X, -, rfl⟩ := hP; exact isStableThick_principalStableThick X

/-- Every principal stable thick subcategory consists of finite symmetric spectra. -/
theorem IsPrincipalStableThick.le_isFiniteSpectrum {P : ObjectProperty SymmetricSpectrum}
    (hP : IsPrincipalStableThick P) : P ≤ IsFiniteSpectrum := by
  obtain ⟨X, hX, rfl⟩ := hP; exact principalStableThick_le_isFiniteSpectrum hX

/-- Under standard Lean axioms, negative witness: `⊥` is not principal stable thick since it fails
to contain `0`. -/
theorem not_isPrincipalStableThick_bot :
    ¬ IsPrincipalStableThick (⊥ : ObjectProperty SymmetricSpectrum) := fun h ↦
  h.isStableThick.prop_zero

/-- `P` is a *stable tensor-ideal* if `IsFiniteSpectrum X → P Y → P (Q(X) ⊗ Q(Y))`. -/
def IsStableTensorIdeal (P : ObjectProperty SymmetricSpectrum) : Prop :=
  ∀ {X Y : SymmetricSpectrum}, IsFiniteSpectrum X → P Y →
    P (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y)

/-- Definitional unfolding of `IsStableTensorIdeal`. -/
theorem isStableTensorIdeal_def (P : ObjectProperty SymmetricSpectrum) :
    IsStableTensorIdeal P ↔ ∀ {X Y : SymmetricSpectrum}, IsFiniteSpectrum X → P Y →
      P (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) := Iff.rfl

/-- Characterization of `IsStableTensorIdeal` via closure under smash with finite spectra. -/
@[grind =] theorem isStableTensorIdeal_iff (P : ObjectProperty SymmetricSpectrum) :
    IsStableTensorIdeal P ↔ ∀ {X Y : SymmetricSpectrum}, IsFiniteSpectrum X → P Y →
      P (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) := Iff.rfl

/-- Every prime thick smash ideal of finite spectra is a stable tensor-ideal. -/
theorem IsPrimeThickSmashIdeal.isStableTensorIdeal {P : ObjectProperty SymmetricSpectrum}
    (hP : IsPrimeThickSmashIdeal P) : IsStableTensorIdeal P := fun hX hY ↦
  let hP' := (isPrimeThickSmashIdeal_def P).1 hP
  (hP'.2.2.2 hX (hP'.2.1 _ hY)).2 (Or.inr hY)

/-- The intersection of two stable tensor-ideals is a stable tensor-ideal. -/
theorem isStableTensorIdeal_inf {P Q : ObjectProperty SymmetricSpectrum}
    (hP : IsStableTensorIdeal P) (hQ : IsStableTensorIdeal Q) : IsStableTensorIdeal (P ⊓ Q) :=
  fun hX hY ↦ ⟨hP hX hY.1, hQ hX hY.2⟩

/-- An arbitrary indexed intersection of stable tensor-ideals is a stable tensor-ideal. -/
theorem isStableTensorIdeal_iInf {ι : Sort*} {P : ι → ObjectProperty SymmetricSpectrum}
    (hP : ∀ i, IsStableTensorIdeal (P i)) : IsStableTensorIdeal (⨅ i, P i) := fun hX hY ↦ by
  simp only [iInf_apply, iInf_Prop_eq] at hY ⊢; exact fun i ↦ hP i hX (hY i)

/-- The universal object property `⊤` is a stable tensor-ideal. -/
theorem isStableTensorIdeal_top : IsStableTensorIdeal (⊤ : ObjectProperty SymmetricSpectrum) :=
  fun _ _ ↦ trivial

/-- Under standard Lean axioms, negative witness: the singleton `{𝕊}` is not a stable
tensor-ideal, since
`Q(0) ⊗ Q(𝕊)` is stably contractible whereas `𝕊` is not. -/
theorem not_isStableTensorIdeal_singleton_unit :
    ¬ IsStableTensorIdeal (fun X : SymmetricSpectrum ↦ X = 𝟙_ SymmetricSpectrum) := fun h ↦
  not_isSmashNilpotent_id_unit <| isSmashNilpotent_of_isStablyNullhomotopic <| by
    have heq : cofibrantReplacement.obj (0 : SymmetricSpectrum) ⊗
        cofibrantReplacement.obj (𝟙_ SymmetricSpectrum) = 𝟙_ SymmetricSpectrum :=
      h isFiniteSpectrum_zero rfl
    exact (isStablyContractible_def _).1 <| heq ▸
      (isHomologyAcyclic_def _ _).1 (isHomologyAcyclic_zero _)

end StableThickClosure

section MoravaKBridges

/-- The height-`0` Morava $K$-theory spectrum $K(0) = H\mathbb{Q}$. -/
noncomputable def moravaKZero : SymmetricSpectrum := eilenbergMacLane ℚ

/-- Definitional unfolding of `moravaKZero`. -/
theorem moravaKZero_def : moravaKZero = eilenbergMacLane ℚ := by unfold moravaKZero; rfl

/-- The height-`∞` Morava $K$-theory spectrum at `p`, $K(\infty) = H\mathbb{F}_p$. -/
noncomputable def moravaKInfty (p : ℕ) : SymmetricSpectrum := eilenbergMacLane (ZMod p)

/-- Definitional unfolding of `moravaKInfty`. -/
theorem moravaKInfty_def (p : ℕ) : moravaKInfty p = eilenbergMacLane (ZMod p) := by
  unfold moravaKInfty; rfl

/-- The maximal torsion thick subcategory $\mathcal{M} = \{P \in \mathcal{S}_0 \mid
H_*(P; \mathbb{Q}) = 0\}$. -/
def maximalTorsionIdeal : ObjectProperty SymmetricSpectrum :=
  IsFiniteSpectrum ⊓ IsHomologyAcyclic moravaKZero

/-- Definitional unfolding of `maximalTorsionIdeal`. -/
theorem maximalTorsionIdeal_def :
    maximalTorsionIdeal = IsFiniteSpectrum ⊓ IsHomologyAcyclic moravaKZero := by
  unfold maximalTorsionIdeal; rfl

/-- Membership criterion for `maximalTorsionIdeal`. -/
@[simp, grind =] theorem mem_maximalTorsionIdeal_iff (X : SymmetricSpectrum) :
    maximalTorsionIdeal X ↔ IsFiniteSpectrum X ∧ IsHomologyAcyclic moravaKZero X := Iff.rfl

/-- Topological degree identity `|v_n| = 2(p^n - 1)` for `v_n` in `BrownPeterson.MoravaKRing p n`,
matching property `(M1)`. -/
theorem moravaK_generator_degree (p : ℕ) (n : ℕ+) :
    2 * TauCeti.hazewinkelGenWeight p n = 2 * (p ^ (n : ℕ) - 1) := by
  rw [TauCeti.hazewinkelGenWeight_apply]

/-- Under standard Lean axioms, strictness: `maximalTorsionIdeal < IsFiniteSpectrum`, witnessed by
`𝕊`. -/
theorem maximalTorsionIdeal_lt_isFiniteSpectrum : maximalTorsionIdeal < IsFiniteSpectrum := by
  rw [maximalTorsionIdeal_def, moravaKZero_def]; exact ratAcyclic_lt_finiteSpectrum

/-- The sphere spectrum does not belong to `maximalTorsionIdeal`. -/
theorem not_maximalTorsionIdeal_unit : ¬ maximalTorsionIdeal (𝟙_ SymmetricSpectrum) := fun h ↦
  not_isHomologyAcyclic_eilenbergMacLane_unit ℚ (by simpa only [moravaKZero_def] using h.2)

/-- The zero spectrum belongs to `maximalTorsionIdeal`. -/
theorem maximalTorsionIdeal_zero : maximalTorsionIdeal (0 : SymmetricSpectrum) :=
  ⟨isFiniteSpectrum_zero, isHomologyAcyclic_zero moravaKZero⟩

end MoravaKBridges

/-! ### 3. Extended `ℕ∞`-Indexed Chromatic Tower & Chebolu Ideals (`megatheorem_corollary`) -/

section ExtendedChromaticTower
variable (p : ℕ) [Fact p.Prime]

/-- The extended `ℕ∞`-indexed Hopkins–Smith chromatic tower at a prime `p`. -/
@[megatheorem_corollary] noncomputable def chromaticTowerENat :
    ℕ∞ → ObjectProperty SymmetricSpectrum :=
  WithTop.recTopCoe (IsFiniteSpectrum ⊓ IsHomologyAcyclic (moravaKInfty p)) (chromaticTower p)

/-- On finite stages `n : ℕ`, `chromaticTowerENat p` agrees with `chromaticTower p n`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_coe (n : ℕ) :
    chromaticTowerENat p (n : ℕ) = chromaticTower p n := by unfold chromaticTowerENat; rfl

/-- At `⊤ : ℕ∞`, `chromaticTowerENat p` is the subcategory of $H\mathbb{F}_p$-acyclic finite
spectra. -/
@[megatheorem_corollary] theorem chromaticTowerENat_top :
    chromaticTowerENat p ⊤ = IsFiniteSpectrum ⊓ IsHomologyAcyclic (moravaKInfty p) := by
  unfold chromaticTowerENat; rfl

/-- Stage `0` of `chromaticTowerENat p` is `IsFiniteSpectrum`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_zero :
    chromaticTowerENat p 0 = IsFiniteSpectrum := by
  change chromaticTowerENat p (0 : ℕ) = _; rw [chromaticTowerENat_coe, chromaticTower_zero p]

/-- Stage `1` of `chromaticTowerENat p` is `maximalTorsionIdeal`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_one :
    chromaticTowerENat p 1 = maximalTorsionIdeal := by
  change chromaticTowerENat p (1 : ℕ) = _
  rw [chromaticTowerENat_coe, chromaticTower_one p, maximalTorsionIdeal_def, moravaKZero_def]

/-- All prime-local chromatic towers glue at stage `1` (`maximalTorsionIdeal`). -/
@[megatheorem_corollary] theorem chromaticTowerENat_one_eq (q : ℕ) [Fact q.Prime] :
    chromaticTowerENat p 1 = chromaticTowerENat q 1 :=
  (chromaticTowerENat_one p).trans (chromaticTowerENat_one q).symm

/-- The extended `ℕ∞`-indexed chromatic tower `chromaticTowerENat p` is strictly antitone. -/
@[megatheorem_corollary] theorem chromaticTowerENat_strictAnti :
    StrictAnti (chromaticTowerENat p) := by
  intro a b hab
  cases a with
  | top => exact (not_top_lt hab).elim
  | coe m =>
    cases b with
    | top =>
      rw [chromaticTowerENat_top, moravaKInfty_def, chromaticTowerENat_coe]
      exact modP_acyclic_lt_chromaticTower p m
    | coe n =>
      rw [chromaticTowerENat_coe, chromaticTowerENat_coe, chromaticTower_lt_iff p]
      exact Nat.cast_lt.1 hab

/-- The extended chromatic tower `chromaticTowerENat p` is antitone. -/
@[megatheorem_corollary] theorem chromaticTowerENat_antitone : Antitone (chromaticTowerENat p) :=
  (chromaticTowerENat_strictAnti p).antitone

/-- Order-reversing inclusion criterion for stages of `chromaticTowerENat p`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_le_iff {a b : ℕ∞} :
    chromaticTowerENat p a ≤ chromaticTowerENat p b ↔ b ≤ a :=
  (chromaticTowerENat_strictAnti p).le_iff_ge

/-- Order-reversing strict inclusion criterion for stages of `chromaticTowerENat p`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_lt_iff {a b : ℕ∞} :
    chromaticTowerENat p a < chromaticTowerENat p b ↔ b < a :=
  (chromaticTowerENat_strictAnti p).lt_iff_gt

/-- `chromaticTowerENat p` is injective on `ℕ∞`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_injective :
    Function.Injective (chromaticTowerENat p) := (chromaticTowerENat_strictAnti p).injective

/-- Two stages of `chromaticTowerENat p` are equal iff their `ℕ∞` indices coincide. -/
@[megatheorem_corollary] theorem chromaticTowerENat_eq_iff {a b : ℕ∞} :
    chromaticTowerENat p a = chromaticTowerENat p b ↔ a = b :=
  (chromaticTowerENat_injective p).eq_iff

/-- Every stage `chromaticTowerENat p n` (`n : ℕ∞`) is a stable thick subcategory. -/
@[megatheorem_corollary] theorem isStableThick_chromaticTowerENat (n : ℕ∞) :
    IsStableThick (chromaticTowerENat p n) := by
  cases n with
  | top =>
    rw [chromaticTowerENat_top, moravaKInfty_def]
    exact ((isPrimeThickSmashIdeal_def _).1 (isPrimeThickSmashIdeal_modP_acyclic p)).1
  | coe k => rw [chromaticTowerENat_coe]; exact isStableThick_chromaticTower p k

/-- Every stage `chromaticTowerENat p n` consists of finite symmetric spectra. -/
@[megatheorem_corollary] theorem chromaticTowerENat_le_isFiniteSpectrum (n : ℕ∞) :
    chromaticTowerENat p n ≤ IsFiniteSpectrum := by
  rw [← chromaticTowerENat_zero p]; exact chromaticTowerENat_antitone p bot_le

/-- Every stage `chromaticTowerENat p n` with `1 ≤ n` is a prime thick smash ideal. -/
@[megatheorem_corollary] theorem isPrimeThickSmashIdeal_chromaticTowerENat {n : ℕ∞}
    (hn : 1 ≤ n) : IsPrimeThickSmashIdeal (chromaticTowerENat p n) := by
  cases n with
  | top =>
    rw [chromaticTowerENat_top, moravaKInfty_def]; exact isPrimeThickSmashIdeal_modP_acyclic p
  | coe k =>
    rw [chromaticTowerENat_coe]; exact isPrimeThickSmashIdeal_chromaticTower p (Nat.cast_le.1 hn)

/-- Every stage `chromaticTowerENat p n` with `1 ≤ n` is a stable tensor-ideal. -/
@[megatheorem_corollary] theorem isStableTensorIdeal_chromaticTowerENat {n : ℕ∞}
    (hn : 1 ≤ n) : IsStableTensorIdeal (chromaticTowerENat p n) :=
  IsPrimeThickSmashIdeal.isStableTensorIdeal (isPrimeThickSmashIdeal_chromaticTowerENat p hn)

/-- Complete `ℕ∞`-exhaustion of the $p$-local thick lattice above `chromaticTowerENat p ⊤`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_exhaust {P : ObjectProperty SymmetricSpectrum}
    (hP : IsStableThick P) (hPfin : P ≤ IsFiniteSpectrum)
    (hPmod : chromaticTowerENat p ⊤ ≤ P) : ∃! n : ℕ∞, P = chromaticTowerENat p n := by
  rw [chromaticTowerENat_top, moravaKInfty_def] at hPmod
  rcases chromaticTower_exhaust p hP hPfin hPmod with hbot | ⟨k, hk⟩
  · refine ⟨⊤, ?_, fun m hm ↦ chromaticTowerENat_injective p ?_⟩
    · dsimp only; rw [chromaticTowerENat_top, moravaKInfty_def]; exact hbot
    · rw [← hm, chromaticTowerENat_top, moravaKInfty_def]; exact hbot
  · refine ⟨(k : ℕ), ?_, fun m hm ↦ chromaticTowerENat_injective p ?_⟩
    · dsimp only; rw [chromaticTowerENat_coe]; exact hk
    · rw [← hm, chromaticTowerENat_coe]; exact hk

/-- The *$p$-local thick closure* of `S` above `chromaticTowerENat p ⊤`. -/
@[megatheorem_corollary] noncomputable def pLocalThickClosure
    (S : ObjectProperty SymmetricSpectrum) : ObjectProperty SymmetricSpectrum :=
  sInf {P | IsStableThick P ∧ chromaticTowerENat p ⊤ ≤ P ∧ S ≤ P}

/-- Definitional unfolding of `pLocalThickClosure`. -/
@[megatheorem_corollary] theorem pLocalThickClosure_def (S : ObjectProperty SymmetricSpectrum) :
    pLocalThickClosure p S =
      sInf {P | IsStableThick P ∧ chromaticTowerENat p ⊤ ≤ P ∧ S ≤ P} := by
  unfold pLocalThickClosure; rfl

/-- The $p$-local thick closure of `S` is a stable thick subcategory. -/
@[megatheorem_corollary] theorem isStableThick_pLocalThickClosure
    (S : ObjectProperty SymmetricSpectrum) : IsStableThick (pLocalThickClosure p S) :=
  isStableThick_sInf fun _ hP ↦ hP.1

/-- `chromaticTowerENat p ⊤` is contained in `pLocalThickClosure p S`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_top_le_pLocalThickClosure
    (S : ObjectProperty SymmetricSpectrum) : chromaticTowerENat p ⊤ ≤ pLocalThickClosure p S :=
  le_sInf fun _ hP ↦ hP.2.1

/-- Every object property `S` is contained in its $p$-local thick closure. -/
@[megatheorem_corollary] theorem le_pLocalThickClosure (S : ObjectProperty SymmetricSpectrum) :
    S ≤ pLocalThickClosure p S := le_sInf fun _ hP ↦ hP.2.2

/-- Adjunction criterion for `pLocalThickClosure p S ≤ P` when `P` is stable thick above `⊤`. -/
@[megatheorem_corollary] theorem pLocalThickClosure_le_iff {S P : ObjectProperty SymmetricSpectrum}
    (hP : IsStableThick P) (hPmod : chromaticTowerENat p ⊤ ≤ P) :
    pLocalThickClosure p S ≤ P ↔ S ≤ P :=
  ⟨(le_pLocalThickClosure p S).trans, fun hSP ↦ sInf_le ⟨hP, hPmod, hSP⟩⟩

/-- The *$p$-local principal thick subcategory* generated by `X` above `chromaticTowerENat p ⊤`.
-/
@[megatheorem_corollary] noncomputable def pLocalPrincipalThick (X : SymmetricSpectrum) :
    ObjectProperty SymmetricSpectrum := pLocalThickClosure p (fun Y ↦ Y = X)

/-- Definitional unfolding of `pLocalPrincipalThick`. -/
@[megatheorem_corollary] theorem pLocalPrincipalThick_def (X : SymmetricSpectrum) :
    pLocalPrincipalThick p X = pLocalThickClosure p (fun Y ↦ Y = X) := by
  unfold pLocalPrincipalThick; rfl

/-- `pLocalPrincipalThick p X` is a stable thick subcategory. -/
@[megatheorem_corollary] theorem isStableThick_pLocalPrincipalThick (X : SymmetricSpectrum) :
    IsStableThick (pLocalPrincipalThick p X) := isStableThick_pLocalThickClosure p _

/-- `chromaticTowerENat p ⊤` is contained in `pLocalPrincipalThick p X`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_top_le_pLocalPrincipalThick
    (X : SymmetricSpectrum) : chromaticTowerENat p ⊤ ≤ pLocalPrincipalThick p X :=
  chromaticTowerENat_top_le_pLocalThickClosure p _

/-- Every spectrum `X` belongs to `pLocalPrincipalThick p X`. -/
@[megatheorem_corollary] theorem pLocalPrincipalThick_self (X : SymmetricSpectrum) :
    pLocalPrincipalThick p X X := le_pLocalThickClosure p _ X rfl

/-- `pLocalPrincipalThick p X ≤ P` iff `P X` for any stable thick `P` containing stage `⊤`. -/
@[megatheorem_corollary] theorem pLocalPrincipalThick_le_iff {X : SymmetricSpectrum}
    {P : ObjectProperty SymmetricSpectrum} (hP : IsStableThick P)
    (hPmod : chromaticTowerENat p ⊤ ≤ P) : pLocalPrincipalThick p X ≤ P ↔ P X := by
  rw [pLocalPrincipalThick_def, pLocalThickClosure_le_iff p hP hPmod]
  exact ⟨fun h ↦ h X rfl, fun h _ hY ↦ hY ▸ h⟩

/-- Any spectrum in `chromaticTowerENat p n \ chromaticTowerENat p (n + 1)` generates
`chromaticTowerENat p n` as a $p$-local thick subcategory. -/
@[megatheorem_corollary] theorem pLocalPrincipalThick_eq_chromaticTowerENat_of_mem_diff {n : ℕ}
    {X : SymmetricSpectrum} (hmem : chromaticTowerENat p n X)
    (hnot : ¬ chromaticTowerENat p (n + 1 : ℕ) X) :
    pLocalPrincipalThick p X = chromaticTowerENat p n := by
  have hle : pLocalPrincipalThick p X ≤ chromaticTowerENat p n :=
    (pLocalPrincipalThick_le_iff p (isStableThick_chromaticTowerENat p n)
      (chromaticTowerENat_antitone p le_top)).2 hmem
  obtain ⟨k, hk, -⟩ := chromaticTowerENat_exhaust p (isStableThick_pLocalPrincipalThick p X)
    (hle.trans (chromaticTowerENat_le_isFiniteSpectrum p n))
    (chromaticTowerENat_top_le_pLocalPrincipalThick p X)
  have hnk : (n : ℕ∞) ≤ k := (chromaticTowerENat_le_iff p).1 (hk ▸ hle)
  have heq : k = n := by
    by_contra hne
    have hsucc := enat_coe_succ_le_of_lt (lt_of_le_of_ne hnk (Ne.symm hne))
    exact hnot (chromaticTowerENat_antitone p hsucc X (hk ▸ pLocalPrincipalThick_self p X))
  exact hk.trans (congrArg (chromaticTowerENat p) heq)

/-- Every `H(ℤ/p)`-acyclic finite spectrum generates `chromaticTowerENat p ⊤` $p$-locally. -/
@[megatheorem_corollary] theorem pLocalPrincipalThick_eq_top_of_mem_top {X : SymmetricSpectrum}
    (hmem : chromaticTowerENat p ⊤ X) : pLocalPrincipalThick p X = chromaticTowerENat p ⊤ :=
  le_antisymm
    ((pLocalPrincipalThick_le_iff p (isStableThick_chromaticTowerENat p ⊤) le_rfl).2 hmem)
    (chromaticTowerENat_top_le_pLocalPrincipalThick p X)

/-- Every $p$-local chromatic stage `chromaticTowerENat p n` is $p$-locally principal. -/
@[megatheorem_corollary] theorem exists_pLocalPrincipalThick_eq_chromaticTowerENat (n : ℕ∞) :
    ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧
      pLocalPrincipalThick p X = chromaticTowerENat p n := by
  cases n with
  | top =>
    refine ⟨0, isFiniteSpectrum_zero, pLocalPrincipalThick_eq_top_of_mem_top p ?_⟩
    rw [chromaticTowerENat_top, moravaKInfty_def]
    exact ⟨isFiniteSpectrum_zero, isHomologyAcyclic_zero _⟩
  | coe k =>
    obtain ⟨X, hmem, hnot⟩ := exists_finite_of_chromaticType p k
    refine ⟨X, chromaticTower_le_isFiniteSpectrum p k X hmem,
      pLocalPrincipalThick_eq_chromaticTowerENat_of_mem_diff p ?_ ?_⟩ <;>
    rwa [chromaticTowerENat_coe]
end ExtendedChromaticTower

section MaximalTorsionAndSeparations
/-- `maximalTorsionIdeal` is a stable thick subcategory of `SymmetricSpectrum`. -/
@[megatheorem_corollary] theorem isStableThick_maximalTorsionIdeal :
    IsStableThick maximalTorsionIdeal :=
  (@chromaticTowerENat_one 2 ⟨Nat.prime_two⟩) ▸
    @isStableThick_chromaticTowerENat 2 ⟨Nat.prime_two⟩ 1

/-- `maximalTorsionIdeal` is a prime thick smash ideal of finite symmetric spectra. -/
@[megatheorem_corollary] theorem isPrimeThickSmashIdeal_maximalTorsionIdeal :
    IsPrimeThickSmashIdeal maximalTorsionIdeal :=
  (@chromaticTowerENat_one 2 ⟨Nat.prime_two⟩) ▸
    @isPrimeThickSmashIdeal_chromaticTowerENat 2 ⟨Nat.prime_two⟩ 1 le_rfl

/-- Genuine prime counterexample: `chromaticTowerENat 2 2` is a prime thick smash ideal. -/
@[megatheorem_corollary] theorem isPrimeThickSmashIdeal_chromaticTowerENat_two_two :
    IsPrimeThickSmashIdeal (@chromaticTowerENat 2 ⟨Nat.prime_two⟩ 2) :=
  @isPrimeThickSmashIdeal_chromaticTowerENat 2 ⟨Nat.prime_two⟩ 2 (by decide)

/-- Genuine strict inclusion `chromaticTowerENat 2 2 < maximalTorsionIdeal`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_two_two_lt_maximalTorsionIdeal :
    @chromaticTowerENat 2 ⟨Nat.prime_two⟩ 2 < maximalTorsionIdeal := by
  rw [← @chromaticTowerENat_one 2 ⟨Nat.prime_two⟩]
  exact (@chromaticTowerENat_lt_iff 2 ⟨Nat.prime_two⟩).2 (by decide)

/-- Genuine prime separation: `chromaticTowerENat 2 2 ≠ maximalTorsionIdeal`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_two_two_ne_maximalTorsionIdeal :
    @chromaticTowerENat 2 ⟨Nat.prime_two⟩ 2 ≠ maximalTorsionIdeal :=
  chromaticTowerENat_two_two_lt_maximalTorsionIdeal.ne

/-- Genuine prime separation: `chromaticTowerENat 2 ⊤ ≠ maximalTorsionIdeal`. -/
@[megatheorem_corollary] theorem chromaticTowerENat_two_top_ne_maximalTorsionIdeal :
    @chromaticTowerENat 2 ⟨Nat.prime_two⟩ ⊤ ≠ maximalTorsionIdeal := by
  rw [← @chromaticTowerENat_one 2 ⟨Nat.prime_two⟩, ne_eq,
    @chromaticTowerENat_eq_iff 2 ⟨Nat.prime_two⟩]; decide
end MaximalTorsionAndSeparations

section CheboluIdeals

/-- The *Chebolu prime-wise intersection ideal* `⨅ p, chromaticTowerENat p (n p)`. -/
@[megatheorem_corollary] noncomputable def cheboluIdeal (n : Nat.Primes → ℕ∞) :
    ObjectProperty SymmetricSpectrum := ⨅ p : Nat.Primes, @chromaticTowerENat p.1 ⟨p.2⟩ (n p)

/-- Definitional unfolding of `cheboluIdeal`. -/
@[megatheorem_corollary] theorem cheboluIdeal_def (n : Nat.Primes → ℕ∞) :
    cheboluIdeal n = ⨅ p : Nat.Primes, @chromaticTowerENat p.1 ⟨p.2⟩ (n p) := by
  unfold cheboluIdeal; rfl

/-- Membership criterion for `cheboluIdeal n` across all primes `p`. -/
@[megatheorem_corollary] theorem mem_cheboluIdeal_iff (n : Nat.Primes → ℕ∞)
    (X : SymmetricSpectrum) :
    cheboluIdeal n X ↔ ∀ p : Nat.Primes, @chromaticTowerENat p.1 ⟨p.2⟩ (n p) X := by
  rw [cheboluIdeal_def, iInf_apply, iInf_Prop_eq]

/-- Every Chebolu prime-wise intersection ideal is a stable thick subcategory. -/
@[megatheorem_corollary] theorem isStableThick_cheboluIdeal (n : Nat.Primes → ℕ∞) :
    IsStableThick (cheboluIdeal n) := by
  rw [cheboluIdeal_def]
  exact @instIsStableThickIInf Nat.Primes (fun p ↦ @chromaticTowerENat p.1 ⟨p.2⟩ (n p))
    (fun p ↦ @isStableThick_chromaticTowerENat p.1 ⟨p.2⟩ (n p))

/-- Every Chebolu prime-wise intersection ideal consists of finite symmetric spectra. -/
@[megatheorem_corollary] theorem cheboluIdeal_le_isFiniteSpectrum (n : Nat.Primes → ℕ∞) :
    cheboluIdeal n ≤ IsFiniteSpectrum := fun X hX ↦
  @chromaticTowerENat_le_isFiniteSpectrum 2 ⟨Nat.prime_two⟩ (n ⟨2, Nat.prime_two⟩) X
    ((mem_cheboluIdeal_iff n X).1 hX ⟨2, Nat.prime_two⟩)

/-- Every Chebolu ideal with positive height profile `∀ p, 1 ≤ n p` is a stable tensor-ideal. -/
@[megatheorem_corollary] theorem isStableTensorIdeal_cheboluIdeal {n : Nat.Primes → ℕ∞}
    (hn : ∀ p, 1 ≤ n p) : IsStableTensorIdeal (cheboluIdeal n) := fun hX hY ↦
  (mem_cheboluIdeal_iff n _).2 fun p ↦
    @isStableTensorIdeal_chromaticTowerENat p.1 ⟨p.2⟩ (n p) (hn p) _ _ hX
      ((mem_cheboluIdeal_iff n _).1 hY p)

/-- `cheboluIdeal` is antitone in the height profile `n : Nat.Primes → ℕ∞`. -/
@[megatheorem_corollary] theorem cheboluIdeal_antitone : Antitone cheboluIdeal :=
  fun _ _ hmn X hX ↦ (mem_cheboluIdeal_iff _ X).2 fun p ↦
    @chromaticTowerENat_antitone p.1 ⟨p.2⟩ _ _ (hmn p) X ((mem_cheboluIdeal_iff _ X).1 hX p)

/-- The constant-`1` Chebolu ideal equals `maximalTorsionIdeal`. -/
@[megatheorem_corollary] theorem cheboluIdeal_const_one :
    cheboluIdeal (fun _ ↦ 1) = maximalTorsionIdeal := by
  ext X; rw [mem_cheboluIdeal_iff]
  refine ⟨fun h ↦ ?_, fun h p ↦ by rw [@chromaticTowerENat_one p.1 ⟨p.2⟩]; exact h⟩
  have h2 := h ⟨2, Nat.prime_two⟩; rwa [@chromaticTowerENat_one 2 ⟨Nat.prime_two⟩] at h2

/-- Updating the constant-`1` profile at `p` to `k ≥ 1` recovers `chromaticTowerENat p k`. -/
@[megatheorem_corollary] theorem cheboluIdeal_update_one (p : Nat.Primes) {k : ℕ∞}
    (hk : 1 ≤ k) :
    cheboluIdeal (Function.update (fun _ ↦ 1) p k) = @chromaticTowerENat p.1 ⟨p.2⟩ k := by
  ext X; rw [mem_cheboluIdeal_iff]
  refine ⟨fun h ↦ by simpa only [Function.update_self] using h p, fun h q ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; simpa only [Function.update_self] using h
  · rw [Function.update_of_ne hqp, @chromaticTowerENat_one q.1 ⟨q.2⟩,
      ← @chromaticTowerENat_one p.1 ⟨p.2⟩]
    exact @chromaticTowerENat_antitone p.1 ⟨p.2⟩ _ _ hk X h

/-- The *$p$-primary global torsion subcategory* $\mathcal{S}_n^p \subseteq \mathcal{S}_0$. -/
@[megatheorem_corollary] noncomputable def globalTorsionSubcat (p : Nat.Primes) (n : ℕ∞) :
    ObjectProperty SymmetricSpectrum := cheboluIdeal (Function.update (fun _ ↦ ⊤) p n)

/-- Definitional unfolding of `globalTorsionSubcat`. -/
@[megatheorem_corollary] theorem globalTorsionSubcat_def (p : Nat.Primes) (n : ℕ∞) :
    globalTorsionSubcat p n = cheboluIdeal (Function.update (fun _ ↦ ⊤) p n) := by
  unfold globalTorsionSubcat; rfl

/-- Membership criterion for `globalTorsionSubcat p n` at prime `p` and away from `p`. -/
@[megatheorem_corollary] theorem mem_globalTorsionSubcat_iff (p : Nat.Primes) (n : ℕ∞)
    (X : SymmetricSpectrum) :
    globalTorsionSubcat p n X ↔ @chromaticTowerENat p.1 ⟨p.2⟩ n X ∧
      ∀ q : Nat.Primes, q ≠ p → @chromaticTowerENat q.1 ⟨q.2⟩ ⊤ X := by
  rw [globalTorsionSubcat_def, mem_cheboluIdeal_iff]
  refine ⟨fun h ↦ ⟨by simpa only [Function.update_self] using h p, fun q hqp ↦ by
    simpa only [Function.update_of_ne hqp] using h q⟩, fun ⟨hp, hne⟩ q ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; simpa only [Function.update_self] using hp
  · simpa only [Function.update_of_ne hqp] using hne q hqp

/-- Every $p$-primary global torsion subcategory is a stable thick subcategory. -/
@[megatheorem_corollary] theorem isStableThick_globalTorsionSubcat (p : Nat.Primes) (n : ℕ∞) :
    IsStableThick (globalTorsionSubcat p n) :=
  globalTorsionSubcat_def p n ▸ isStableThick_cheboluIdeal _

/-- `globalTorsionSubcat p n` is contained in `chromaticTowerENat p n`. -/
@[megatheorem_corollary] theorem globalTorsionSubcat_le_chromaticTowerENat (p : Nat.Primes)
    (n : ℕ∞) : globalTorsionSubcat p n ≤ @chromaticTowerENat p.1 ⟨p.2⟩ n := fun _ hX ↦
  ((mem_globalTorsionSubcat_iff p n _).1 hX).1

/-- Every $p$-primary global torsion subcategory consists of finite symmetric spectra. -/
@[megatheorem_corollary] theorem globalTorsionSubcat_le_isFiniteSpectrum (p : Nat.Primes)
    (n : ℕ∞) : globalTorsionSubcat p n ≤ IsFiniteSpectrum :=
  globalTorsionSubcat_def p n ▸ cheboluIdeal_le_isFiniteSpectrum _

/-- For `p ≠ q`, `globalTorsionSubcat p i ⊓ globalTorsionSubcat q j` is `cheboluIdeal ⊤`. -/
@[megatheorem_corollary] theorem globalTorsionSubcat_inf_eq_bot_of_ne {p q : Nat.Primes}
    (hpq : p ≠ q) (i j : ℕ∞) :
    globalTorsionSubcat p i ⊓ globalTorsionSubcat q j = cheboluIdeal (fun _ ↦ ⊤) := by
  ext X
  change globalTorsionSubcat p i X ∧ globalTorsionSubcat q j X ↔ cheboluIdeal (fun _ ↦ ⊤) X
  rw [mem_globalTorsionSubcat_iff, mem_globalTorsionSubcat_iff, mem_cheboluIdeal_iff]
  refine ⟨fun ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ r ↦
    if hrp : r = p then hq r (hrp ▸ hpq) else hp r hrp, fun hall ↦ ?_⟩
  have hp := @chromaticTowerENat_antitone p.1 ⟨p.2⟩ i ⊤ le_top X (hall p)
  have hq := @chromaticTowerENat_antitone q.1 ⟨q.2⟩ j ⊤ le_top X (hall q)
  exact ⟨⟨hp, fun r _ ↦ hall r⟩, ⟨hq, fun r _ ↦ hall r⟩⟩
end CheboluIdeals

/-! ### 4. Chebolu Global Chromatic System (standard Lean axioms Predicate & Global
Classifications) -/
section CheboluSystemPure
/-- Under standard Lean axioms, specification predicate for a **Chebolu global chromatic
classification system**
on `TauCeti.SymmetricSpectrum` relative to a prime-indexed `ℕ∞`-tower `C`. -/
def IsCheboluSystem (C : Nat.Primes → ℕ∞ → ObjectProperty SymmetricSpectrum) : Prop :=
  (∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P ≤ IsFiniteSpectrum →
    P = IsFiniteSpectrum ∨
      ∃ n : Nat.Primes → ℕ∞, (∀ p, 1 ≤ n p) ∧ P = ⨅ p, C p (n p)) ∧
  (∀ (F : Finset Nat.Primes) (k : Nat.Primes → ℕ), (∀ p ∈ F, 1 ≤ k p) →
    ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧
      (∀ p ∈ F, C p (k p) X ∧ ¬ C p (k p + 1 : ℕ) X) ∧
      (∀ q : Nat.Primes, q ∉ F → C q ⊤ X)) ∧
  (∀ X : SymmetricSpectrum, IsFiniteSpectrum X → IsHomologyAcyclic moravaKZero X →
    {p : Nat.Primes | ¬ C p ⊤ X}.Finite) ∧
  (∀ X : SymmetricSpectrum, IsFiniteSpectrum X → (∀ p : Nat.Primes, C p ⊤ X) →
    IsStablyContractible X) ∧
  (∀ X Y : SymmetricSpectrum, IsFiniteSpectrum X → IsFiniteSpectrum Y →
    IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y))

/-- Characterization of `IsCheboluSystem` by its five defining global chromatic axioms. -/
@[grind =] theorem isCheboluSystem_iff
    (C : Nat.Primes → ℕ∞ → ObjectProperty SymmetricSpectrum) :
    IsCheboluSystem C ↔
      (∀ P, IsStableThick P → P ≤ IsFiniteSpectrum → P = IsFiniteSpectrum ∨
        ∃ n : Nat.Primes → ℕ∞, (∀ p, 1 ≤ n p) ∧ P = ⨅ p, C p (n p)) ∧
      (∀ (F : Finset Nat.Primes) (k : Nat.Primes → ℕ), (∀ p ∈ F, 1 ≤ k p) →
        ∃ X, IsFiniteSpectrum X ∧ (∀ p ∈ F, C p (k p) X ∧ ¬ C p (k p + 1 : ℕ) X) ∧
          (∀ q, q ∉ F → C q ⊤ X)) ∧
      (∀ X, IsFiniteSpectrum X → IsHomologyAcyclic moravaKZero X →
        {p | ¬ C p ⊤ X}.Finite) ∧
      (∀ X, IsFiniteSpectrum X → (∀ p, C p ⊤ X) → IsStablyContractible X) ∧
      (∀ X Y, IsFiniteSpectrum X → IsFiniteSpectrum Y →
        IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y)) := Iff.rfl

/-- Single-prime realization extracted from `IsCheboluSystem`: for any prime `p` and `1 ≤ k`,
there is a finite spectrum of exact height `k` at `p` and `⊤` at every `q ≠ p`. -/
theorem IsCheboluSystem.exists_single_prime
    {C : Nat.Primes → ℕ∞ → ObjectProperty SymmetricSpectrum} (hC : IsCheboluSystem C)
    (p : Nat.Primes) {k : ℕ} (hk : 1 ≤ k) :
    ∃ X : SymmetricSpectrum, IsFiniteSpectrum X ∧
      C p k X ∧ ¬ C p (k + 1 : ℕ) X ∧ ∀ q : Nat.Primes, q ≠ p → C q ⊤ X := by
  obtain ⟨X, hfin, hmem, hout⟩ := hC.2.1 {p} (fun _ ↦ k) (fun _ _ ↦ hk)
  exact ⟨X, hfin, (hmem p (Finset.mem_singleton_self p)).1,
    (hmem p (Finset.mem_singleton_self p)).2,
    fun q hqp ↦ hout q (by simpa only [Finset.mem_singleton] using hqp)⟩

/-- Under standard Lean axioms, negative witness: the constant `⊤` tower is not a Chebolu system
since it has no
object outside stage `2` at prime `2`. -/
theorem not_isCheboluSystem_const_top :
    ¬ IsCheboluSystem (fun _ _ ↦ (⊤ : ObjectProperty SymmetricSpectrum)) := fun h ↦ by
  obtain ⟨X, -, -, hnot, -⟩ :=
    IsCheboluSystem.exists_single_prime h ⟨2, Nat.prime_two⟩ (k := 1) le_rfl
  exact hnot (by trivial : (⊤ : ObjectProperty SymmetricSpectrum) X)
end CheboluSystemPure

/-- The **Chebolu global chromatic classification hypothesis** on `TauCeti.SymmetricSpectrum`,
specializing `IsCheboluSystem` to `chromaticTowerENat`. -/
@[megatheorem_corollary] def HasCheboluGlobalClassification : Prop :=
  IsCheboluSystem (fun p : Nat.Primes ↦ @chromaticTowerENat p.1 ⟨p.2⟩)

/-- Definitional unfolding of `HasCheboluGlobalClassification`. -/
@[megatheorem_corollary] theorem hasCheboluGlobalClassification_def :
    HasCheboluGlobalClassification ↔
      IsCheboluSystem (fun p : Nat.Primes ↦ @chromaticTowerENat p.1 ⟨p.2⟩) := Iff.rfl

namespace HasCheboluGlobalClassification
variable (h : HasCheboluGlobalClassification)
include h
/-- Chebolu exhaustion phrased directly in terms of `cheboluIdeal`. -/
@[megatheorem_corollary] theorem exhaust {P : ObjectProperty SymmetricSpectrum}
    (hP : IsStableThick P) (hPfin : P ≤ IsFiniteSpectrum) :
    P = IsFiniteSpectrum ∨
      ∃ n : Nat.Primes → ℕ∞, (∀ p, 1 ≤ n p) ∧ P = cheboluIdeal n := by
  simpa only [cheboluIdeal_def] using h.1 P hP hPfin

/-- Under `HasCheboluGlobalClassification`, containment of Chebolu ideals with positive height
profiles reverses the pointwise order on `Nat.Primes → ℕ∞`. -/
@[megatheorem_corollary] theorem cheboluIdeal_le_iff {n m : Nat.Primes → ℕ∞}
    (hn : ∀ p, 1 ≤ n p) : cheboluIdeal n ≤ cheboluIdeal m ↔ ∀ p, m p ≤ n p := by
  refine ⟨fun hle p ↦ ?_, fun hmn ↦ cheboluIdeal_antitone hmn⟩
  by_contra hnot
  have hlt : n p < m p := lt_of_not_ge hnot
  cases hnp : n p with
  | top => exact (not_top_lt (hnp ▸ hlt)).elim
  | coe k =>
    have hk : 1 ≤ k := Nat.cast_le.1 (hnp ▸ hn p)
    have hkm := enat_coe_succ_le_of_lt (hnp ▸ hlt)
    obtain ⟨X, -, hXk, hXnot, hXout⟩ := h.exists_single_prime p hk
    have hXn : cheboluIdeal n X := (mem_cheboluIdeal_iff n X).2 fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; rw [hnp]; exact hXk
      · exact @chromaticTowerENat_antitone q.1 ⟨q.2⟩ _ _ le_top X (hXout q hqp)
    exact hXnot (@chromaticTowerENat_antitone p.1 ⟨p.2⟩ _ _ hkm X
      ((mem_cheboluIdeal_iff m X).1 (hle X hXn) p))

/-- Under `HasCheboluGlobalClassification`, `cheboluIdeal` is injective on positive profiles. -/
@[megatheorem_corollary] theorem cheboluIdeal_eq_iff {n m : Nat.Primes → ℕ∞}
    (hn : ∀ p, 1 ≤ n p) (hm : ∀ p, 1 ≤ m p) : cheboluIdeal n = cheboluIdeal m ↔ n = m :=
  ⟨fun heq ↦ funext fun p ↦
      le_antisymm ((h.cheboluIdeal_le_iff hm).1 heq.ge p) ((h.cheboluIdeal_le_iff hn).1 heq.le p),
    fun heq ↦ heq ▸ rfl⟩

/-- **Disjoint-prime contractibility** on `TauCeti.SymmetricSpectrum`: any spectrum in
`globalTorsionSubcat p i ⊓ globalTorsionSubcat q j` for `p ≠ q` is stably contractible. -/
@[megatheorem_corollary] theorem isStablyContractible_of_globalTorsion {p q : Nat.Primes}
    (hpq : p ≠ q) {i j : ℕ∞} {X : SymmetricSpectrum} (hXp : globalTorsionSubcat p i X)
    (hXq : globalTorsionSubcat q j X) : IsStablyContractible X := by
  have hbot : cheboluIdeal (fun _ ↦ ⊤) X := by
    rw [← globalTorsionSubcat_inf_eq_bot_of_ne hpq i j]; exact ⟨hXp, hXq⟩
  exact h.2.2.2.1 X (cheboluIdeal_le_isFiniteSpectrum _ X hbot)
    ((mem_cheboluIdeal_iff _ X).1 hbot)

/-- **Global Balmer Prime Classification on `TauCeti.SymmetricSpectrum`**: the prime thick smash
ideals of finite symmetric spectra are precisely `chromaticTowerENat p k` (`1 ≤ k ≤ ⊤`). -/
@[megatheorem_corollary] theorem isPrimeThickSmashIdeal_iff (P : ObjectProperty SymmetricSpectrum) :
    IsPrimeThickSmashIdeal P ↔
      ∃ (p : Nat.Primes) (k : ℕ∞), 1 ≤ k ∧ P = @chromaticTowerENat p.1 ⟨p.2⟩ k := by
  refine ⟨fun hP ↦ ?_, fun ⟨p, k, hk, hEq⟩ ↦
    hEq ▸ @isPrimeThickSmashIdeal_chromaticTowerENat p.1 ⟨p.2⟩ k hk⟩
  have hP' := (isPrimeThickSmashIdeal_def P).1 hP
  have hPne : P ≠ IsFiniteSpectrum := fun hEq ↦ hP'.2.2.1 (hEq ▸ isFiniteSpectrum_unit)
  rcases h.exhaust hP'.1 hP'.2.1 with htop | ⟨n, hn, rfl⟩
  · exact (hPne htop).elim
  · by_cases hall1 : ∀ p : Nat.Primes, n p = 1
    · refine ⟨⟨2, Nat.prime_two⟩, 1, le_rfl, ?_⟩
      rw [show n = fun _ ↦ 1 from funext hall1, cheboluIdeal_const_one,
        @chromaticTowerENat_one 2 ⟨Nat.prime_two⟩]
    · obtain ⟨p, hnp⟩ : ∃ p : Nat.Primes, n p ≠ 1 := Classical.byContradiction fun hno ↦
        hall1 fun p ↦ Classical.byContradiction fun hp ↦ hno ⟨p, hp⟩
      have huniq : ∀ q : Nat.Primes, q ≠ p → n q = 1 := fun q hqp ↦ by
        by_contra hnq
        have h2p := enat_two_le_of_one_le_of_ne_one (hn p) hnp
        have h2q := enat_two_le_of_one_le_of_ne_one (hn q) hnq
        obtain ⟨X, hXfin, -, hXnot2, hXout⟩ := h.exists_single_prime p le_rfl
        obtain ⟨Y, hYfin, -, hYnot2, hYout⟩ := h.exists_single_prime q le_rfl
        have hXnotP : ¬ cheboluIdeal n X := fun hX ↦
          hXnot2 (@chromaticTowerENat_antitone p.1 ⟨p.2⟩ _ _ h2p X
            ((mem_cheboluIdeal_iff n X).1 hX p))
        have hYnotP : ¬ cheboluIdeal n Y := fun hY ↦
          hYnot2 (@chromaticTowerENat_antitone q.1 ⟨q.2⟩ _ _ h2q Y
            ((mem_cheboluIdeal_iff n Y).1 hY q))
        have hXY : cheboluIdeal n (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) :=
          (mem_cheboluIdeal_iff n _).2 fun r ↦ by
            have hr := (isPrimeThickSmashIdeal_def _).1
              (@isPrimeThickSmashIdeal_chromaticTowerENat r.1 ⟨r.2⟩ (n r) (hn r))
            refine (hr.2.2.2 hXfin hYfin).2 ?_
            by_cases hrp : r = p
            · exact Or.inr (@chromaticTowerENat_antitone r.1 ⟨r.2⟩ _ _ le_top Y
                (hYout r (hrp ▸ hqp.symm)))
            · exact Or.inl (@chromaticTowerENat_antitone r.1 ⟨r.2⟩ _ _ le_top X (hXout r hrp))
        exact ((hP'.2.2.2 hXfin hYfin).1 hXY).elim hXnotP hYnotP
      have hupd : n = Function.update (fun _ ↦ 1) p (n p) := funext fun q ↦ by
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]
        · rw [Function.update_of_ne hqp, huniq q hqp]
      refine ⟨p, n p, hn p, ?_⟩
      conv_lhs => rw [hupd]
      exact cheboluIdeal_update_one p (hn p)

@[megatheorem_corollary] private lemma eq_finset_profile_of_principal {X : SymmetricSpectrum}
    {F : Finset Nat.Primes} {k : Nat.Primes → ℕ} {n : Nat.Primes → ℕ∞}
    (hn : ∀ p, 1 ≤ n p) (hPn : principalStableThick X = cheboluIdeal n)
    (hXin : ∀ p ∈ F, @chromaticTowerENat p.1 ⟨p.2⟩ (k p) X ∧
      ¬ @chromaticTowerENat p.1 ⟨p.2⟩ (k p + 1 : ℕ) X)
    (hXout : ∀ q : Nat.Primes, q ∉ F → @chromaticTowerENat q.1 ⟨q.2⟩ ⊤ X) :
    n = fun p ↦ if p ∈ F then (k p : ℕ∞) else ⊤ := by
  classical
  let m : Nat.Primes → ℕ∞ := fun p ↦ if p ∈ F then (k p : ℕ∞) else ⊤
  have hXm : cheboluIdeal m X := (mem_cheboluIdeal_iff m X).2 fun p ↦ by
    by_cases hp : p ∈ F
    · simp only [m, ite_eq_left hp]; exact (hXin p hp).1
    · simp only [m, ite_eq_right hp]; exact hXout p hp
  have hle : cheboluIdeal n ≤ cheboluIdeal m := by
    rw [← hPn]
    exact (@principalStableThick_le_iff X (cheboluIdeal m) (isStableThick_cheboluIdeal m)).2 hXm
  refine funext fun p ↦ ?_
  have hmp_le : m p ≤ n p := (h.cheboluIdeal_le_iff hn).1 hle p
  by_cases hp : p ∈ F
  · apply le_antisymm _ hmp_le
    by_contra hlt_not
    have hsucc := enat_coe_succ_le_of_lt
      (by simpa only [m, ite_eq_left hp] using lt_of_not_ge hlt_not)
    exact (hXin p hp).2 (@chromaticTowerENat_antitone p.1 ⟨p.2⟩ _ _ hsucc X
      ((mem_cheboluIdeal_iff n X).1 (hPn ▸ principalStableThick_self X) p))
  · rw [ite_eq_right hp]
    exact le_antisymm le_top (by simpa only [m, ite_eq_right hp] using hmp_le)

/-- **Exact Characterization of Principal Thick Subcategories of Finite Symmetric Spectra**: `P`
is principal stable thick iff `P = IsFiniteSpectrum` or `P = cheboluIdeal (fun p ↦ if p ∈ F then
(k p : ℕ∞) else ⊤)` for finite `F` and `k ≥ 1` on `F`. -/
@[megatheorem_corollary] theorem isPrincipalStableThick_iff (P : ObjectProperty SymmetricSpectrum) :
    IsPrincipalStableThick P ↔
      P = IsFiniteSpectrum ∨
        ∃ (F : Finset Nat.Primes) (k : Nat.Primes → ℕ), (∀ p ∈ F, 1 ≤ k p) ∧
          P = cheboluIdeal (fun p ↦ if p ∈ F then (k p : ℕ∞) else ⊤) := by
  classical
  constructor
  · rintro ⟨X, hXfin, rfl⟩
    by_cases htop : principalStableThick X = IsFiniteSpectrum
    · exact Or.inl htop
    · right
      rcases h.exhaust (isStableThick_principalStableThick X)
          (principalStableThick_le_isFiniteSpectrum hXfin) with heq | ⟨n, hn, hPn⟩
      · exact (htop heq).elim
      · have hXrat : IsHomologyAcyclic moravaKZero X := by
          have hX1 : maximalTorsionIdeal X := by
            rw [← cheboluIdeal_const_one]
            exact cheboluIdeal_antitone hn X (hPn ▸ principalStableThick_self X)
          exact hX1.2
        have hSfin := h.2.2.1 X hXfin hXrat
        let F : Finset Nat.Primes := hSfin.toFinset
        have hmemF (p : Nat.Primes) : p ∈ F ↔ ¬ @chromaticTowerENat p.1 ⟨p.2⟩ ⊤ X :=
          Set.Finite.mem_toFinset hSfin
        have hnotMod (p : Nat.Primes) (hp : p ∈ F) :
            ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p.1)) X := fun hacyc ↦
          (hmemF p).1 hp ⟨hXfin, by rwa [moravaKInfty_def]⟩
        let k : Nat.Primes → ℕ := fun p ↦
          if hp : p ∈ F then @chromaticType p.1 ⟨p.2⟩ X hXfin (hnotMod p hp) else 1
        have hk : ∀ p ∈ F, 1 ≤ k p := fun p hp ↦ by
          simp only [k, dite_eq_left hp]
          refine (@le_chromaticType_iff p.1 ⟨p.2⟩ X hXfin (hnotMod p hp) 1).2 ?_
          rw [@chromaticTower_one p.1 ⟨p.2⟩, ← moravaKZero_def]; exact ⟨hXfin, hXrat⟩
        refine ⟨F, k, hk, hPn.trans (congrArg cheboluIdeal
          (h.eq_finset_profile_of_principal hn hPn (fun p hp ↦ ?_) (fun q hq ↦
            Classical.byContradiction fun hnot ↦ hq ((hmemF q).2 hnot))))⟩
        simp only [k, dite_eq_left hp, @chromaticTowerENat_coe p.1 ⟨p.2⟩]
        exact @chromaticType_spec p.1 ⟨p.2⟩ X hXfin (hnotMod p hp)
  · rintro (rfl | ⟨F, k, hk, rfl⟩)
    · exact isPrincipalStableThick_isFiniteSpectrum
    · obtain ⟨X, hXfin, hXin, hXout⟩ := h.2.1 F k hk
      have hX1 : maximalTorsionIdeal X := by
        rw [← @chromaticTowerENat_one 2 ⟨Nat.prime_two⟩]
        by_cases h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ F
        · exact @chromaticTowerENat_antitone 2 ⟨Nat.prime_two⟩ _ _
            (Nat.cast_le.2 (hk _ h2)) X (hXin _ h2).1
        · exact @chromaticTowerENat_antitone 2 ⟨Nat.prime_two⟩ _ _ le_top X (hXout _ h2)
      have hneTop : principalStableThick X ≠ IsFiniteSpectrum := fun htop ↦
        not_maximalTorsionIdeal_unit
          ((@principalStableThick_le_iff X maximalTorsionIdeal isStableThick_maximalTorsionIdeal).2
            hX1 _ (htop ▸ isFiniteSpectrum_unit))
      rcases h.exhaust (isStableThick_principalStableThick X)
          (principalStableThick_le_isFiniteSpectrum hXfin) with htop | ⟨n, hn, hPn⟩
      · exact (hneTop htop).elim
      · exact ⟨X, hXfin, (hPn.trans (congrArg cheboluIdeal
          (h.eq_finset_profile_of_principal hn hPn hXin hXout))).symm⟩

/-- Every $p$-primary global torsion subcategory `globalTorsionSubcat p k` (`1 ≤ k`, finite `k`)
is principal stable thick under `HasCheboluGlobalClassification`. -/
@[megatheorem_corollary] theorem isPrincipal_globalTorsionSubcat (p : Nat.Primes) {k : ℕ}
    (hk : 1 ≤ k) : IsPrincipalStableThick (globalTorsionSubcat p k) := by
  rw [h.isPrincipalStableThick_iff]; right
  refine ⟨{p}, fun _ ↦ k, fun _ _ ↦ hk, ?_⟩
  rw [globalTorsionSubcat_def]; congr 1; funext q
  by_cases hqp : q = p
  · subst hqp; simp only [Function.update_self, Finset.mem_singleton, ↓reduceIte]
  · simp only [Function.update_of_ne hqp, Finset.mem_singleton, hqp, ↓reduceIte]

end HasCheboluGlobalClassification

attribute [megatheorem_corollary]
  chromaticTower.congr_simp chromaticTowerENat.congr_simp chromaticType.congr_simp

end SymmetricSpectrum
end TauCeti
