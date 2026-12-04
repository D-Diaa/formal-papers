/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurPacketMultiplicity
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.ArthurSignIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicMultiplicityOne

import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arthur--Mok Endoscopic Component Groups, Sign Characters, and Local Character Identities

This module develops the textbook algebraic and harmonic-analytic foundations of Arthur--Mok
endoscopic packets for unitary groups over CM fields (Arthur 2013; Mok 2015;
Kaletha--Minguez--Shin--White 2014; Rogawski 1990), unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Component groups `S_ψ`, central quotients `S̄_ψ = S_ψ / ⟨z_ψ⟩` & sign characters `ε_ψ`**:
   * `intUnitsToComplex`, `signCharToComplex`: canonical embedding `{±1} ↪ ℂˣ` lifting `ℤˣ`-valued
     component-group characters into `S →* ℂˣ` for `ArthurSign.arthurMultiplicity`.
   * `arthurCentralElem`, `arthurGen`, `arthurCompGroupEquivZMod`, `arthurCompGroupEquivBool`:
     unified equivalences connecting the multiplicative elementary `2`-group `S_ψ = (I → ℤˣ)`, the
     additive presentation `I → ZMod 2`, and the Boolean presentation `Fin r → Bool`, with exact
     cardinalities `|S_ψ| = 2^|I|` and `|S̄_ψ| = 2^(|I| - 1)`.
   * `arthurCentralSubgroup`, `arthurCentralQuot`, `descendSignCharToQuot`: the canonical central
     quotient `S̄_ψ = (I → ℤˣ) ⧸ ⟨z_ψ⟩` and exact characterization of descending characters
     (`χ z_ψ = 1`), collapsing to a subsingleton (`|S̄_ψ| = 1`) for stable single-block parameters.
   * `discreteArthurSignChar`, `mokArthurSignChar`, `mokArthurSignCharDescend`: both the
     `DiscreteArthurParameter`-attached character and Arthur--Mok's explicit symplectic cross-pair
     root-number character `ε_ψ(s) = ∏_{a < b, s_a s_b = -1} ε(1/2, π_a × π_b*)^{min(d_a, d_b)}`,
     proved unconditionally central-trivial (`ε_ψ(z_ψ) = 1`), trivial on tempered parameters, and
     matching the exact generator formula `ε_ψ(s_a) = ∏_b arthurCrossPairSign ψ rootNum a b`.
2. **Local endoscopic character identities `Θ_ψ(s) = ∑_{π ∈ P} ⟨s, π⟩ Θ_π` & Fourier inversion**:
   * `localEndoscopicCharSum`: exact signed endoscopic packet distribution on any finite component
     group `S` with values in any `ℂ`-module `M`, specializing at `s = 1` to the stable sum
     `∑_{π ∈ P} Θ_π` and transforming by central character under shifts `s ↦ z * s`.
   * `localEndoscopicCharSum_fourier_inversion`: exact Fourier inversion over `S` extracting
     `∑_{π ∈ P} arthurMultiplicity (pair π) η • Θ π = ∑_{π ∈ P, pair π = η} Θ π` and isolating
     `Θ π₀` uniquely when `pair` is injective on `P`.
   * `localEndoscopicCharSum_sign_plancherel`: exact Parseval--Plancherel orthogonality identity
     for `{±1}`-valued local packet pairings.
   * `localEndoscopicCharSum_product_factorization` & `localEndoscopicCharSum_quotient_descent`:
     local-to-global tensor-product factorization across finite place sets and exact descent to
     `S̄_ψ = arthurCentralQuot I` under central invariance.
   * `localEndoscopicCharSum_matches_packetMultiplicityProj` &
     `localEndoscopicCharSum_archimedean_weyl_transfer`: exact compatibility with
     `packetMultiplicityProj` and archimedean compact unitary `U(n₁) × U(n₂) ↪ U(n₁ + n₂)`
     Weyl-character transfer (`endoscopicCharacterTransfer`, `arthurEndoscopicPacketTrace`).
3. **Concrete non-vacuity witnesses**:
   * Explicit rank-`2` (`U(1) × U(1) ↪ U(2)`) and rank-`3` non-tempered Saito--Kurokawa witnesses
     verifying non-trivial `mokArthurSignChar`, Fourier inversion, and archimedean Weyl-character
     transfer.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990, Ch. 11–14.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloq. Publ. **61**, Amer. Math. Soc., 2013, Ch. 1–2, DOI 10.1090/coll/061.
* T. Kaletha, A. Minguez, S. W. Shin, and P.-J. White, *Endoscopic Classification of
  Representations: Inner Forms of Unitary Groups*, 2014, §1.6–1.7.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, §2.5 & §3.2, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

open scoped BigOperators
open PaperLib PaperLib.TraceFormula.ArthurSign PaperLib.Transfer.EndoscopicMultOne
  PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

namespace PaperLib.Transfer.EndoscopicArthurPacket

/-! ## Section 1: Component Groups `S_ψ`, Central Quotients `S̄_ψ`, and Sign Characters `ε_ψ` -/

section ComponentGroupAndSignChars

private lemma intUnit_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 :=
  Int.units_eq_one_or u

private lemma intUnit_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases intUnit_eq_one_or_neg_one u with rfl | rfl <;> rfl

private lemma intUnit_sq (u : ℤˣ) : u ^ 2 = 1 := by
  rw [sq, intUnit_mul_self]

private lemma intUnit_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h
  norm_num at hv

private lemma intUnit_pow_even (u : ℤˣ) {k : ℕ} (hk : Even k) : u ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, intUnit_sq, one_pow]

private lemma intUnit_pow_odd (u : ℤˣ) {k : ℕ} (hk : Odd k) : u ^ k = u := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_succ, pow_mul, intUnit_sq, one_pow, one_mul]

private lemma pairSignFactor_mul (u t₁ t₂ : ℤˣ) :
    (if t₁ * t₂ = -1 then u else 1) =
      (if t₁ = -1 then u else 1) * (if t₂ = -1 then u else 1) := by
  rcases intUnit_eq_one_or_neg_one t₁ with rfl | rfl <;>
    rcases intUnit_eq_one_or_neg_one t₂ with rfl | rfl <;>
    simp [intUnit_neg_one_ne_one.symm]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma arthurMultiplicity_formula {S : Type*} [Group S] [Fintype S]
    (χ η : S →* ℂˣ) :
    arthurMultiplicity χ η =
      ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (χ s : ℂ) * (η s : ℂ)⁻¹ := by
  have h := (arthur_signed_packet_inversion (S := S) (ι := Unit)
    (fun _ ↦ χ) (fun _ ↦ 1) (fun _ ↦ 1) (fun s ↦ (χ s : ℂ))
    (fun s ↦ by simp) η).1
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one] at h
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Canonical multiplicative embedding `{±1} = ℤˣ ↪ ℂˣ`. -/
def intUnitsToComplex : ℤˣ →* ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom

@[simp]
lemma intUnitsToComplex_apply (u : ℤˣ) : ((intUnitsToComplex u : ℂˣ) : ℂ) = (u : ℤ) := by
  rfl

lemma intUnitsToComplex_injective : Function.Injective intUnitsToComplex := by
  intro u v huv
  have hv : ((u : ℤ) : ℂ) = ((v : ℤ) : ℂ) := congrArg Units.val huv
  exact Units.ext (Int.cast_injective hv)

lemma intUnitsToComplex_sq (u : ℤˣ) : intUnitsToComplex u ^ 2 = 1 := by
  rw [← map_pow, intUnit_sq, map_one]

lemma intUnitsToComplex_inv_eq_self (u : ℤˣ) :
    ((intUnitsToComplex u : ℂˣ) : ℂ)⁻¹ = ((intUnitsToComplex u : ℂˣ) : ℂ) := by
  rcases intUnit_eq_one_or_neg_one u with rfl | rfl <;> simp

lemma intUnitsToComplex_star (u : ℤˣ) :
    star ((intUnitsToComplex u : ℂˣ) : ℂ) = ((intUnitsToComplex u : ℂˣ) : ℂ) := by
  rcases intUnit_eq_one_or_neg_one u with rfl | rfl <;> simp

/-- Lift a `{±1}`-valued component-group character `χ : S →* ℤˣ` to `S →* ℂˣ`. -/
def signCharToComplex {S : Type*} [Group S] (χ : S →* ℤˣ) : S →* ℂˣ :=
  intUnitsToComplex.comp χ

@[simp]
lemma signCharToComplex_apply {S : Type*} [Group S] (χ : S →* ℤˣ) (s : S) :
    ((signCharToComplex χ s : ℂˣ) : ℂ) = ((χ s : ℤ) : ℂ) := by
  rfl

lemma signCharToComplex_injective {S : Type*} [Group S] :
    Function.Injective (signCharToComplex (S := S)) := by
  intro χ₁ χ₂ h
  exact MonoidHom.ext fun s ↦ intUnitsToComplex_injective (congrArg (fun f : S →* ℂˣ ↦ f s) h)

/-- Elementary algebraic properties of `signCharToComplex χ`: values in `{±1}`, square `1`,
self-inversion, and reality under complex conjugation. -/
theorem signCharToComplex_properties {S : Type*} [Group S] (χ : S →* ℤˣ) (s : S) :
    signCharToComplex χ s ^ 2 = 1 ∧
    (((signCharToComplex χ s : ℂˣ) : ℂ) = 1 ∨ ((signCharToComplex χ s : ℂˣ) : ℂ) = -1) ∧
    ((signCharToComplex χ s : ℂˣ) : ℂ)⁻¹ = ((signCharToComplex χ s : ℂˣ) : ℂ) ∧
    star ((signCharToComplex χ s : ℂˣ) : ℂ) = ((signCharToComplex χ s : ℂˣ) : ℂ) := by
  refine ⟨intUnitsToComplex_sq (χ s), ?_, intUnitsToComplex_inv_eq_self (χ s),
    intUnitsToComplex_star (χ s)⟩
  rcases intUnit_eq_one_or_neg_one (χ s) with h | h <;> simp [h]

/-- Canonical central element `z_ψ = (-1, ..., -1)` in the Arthur component group `S_ψ = (I → ℤˣ)`,
representing `-I_n ∈ Z(Ĝ)^{Γ_F}` (Arthur 2013, §1.5; Mok 2015, §2.5). -/
def arthurCentralElem (I : Type*) : I → ℤˣ :=
  fun _ ↦ -1

/-- The `i`-th standard basis generator `s_i ∈ S_ψ = (I → ℤˣ)`. -/
def arthurGen {I : Type*} [DecidableEq I] (i : I) : I → ℤˣ :=
  fun j ↦ if j = i then -1 else 1

@[simp]
lemma arthurCentralElem_apply (I : Type*) (i : I) : arthurCentralElem I i = -1 := by
  rfl

@[simp]
lemma arthurGen_same {I : Type*} [DecidableEq I] (i : I) : arthurGen i i = -1 := by
  simp [arthurGen]

@[simp]
lemma arthurGen_ne {I : Type*} [DecidableEq I] {i j : I} (h : j ≠ i) : arthurGen i j = 1 := by
  simp [arthurGen, h]

lemma arthurCentralElem_mul_self (I : Type*) : arthurCentralElem I * arthurCentralElem I = 1 :=
  funext fun _ ↦ intUnit_mul_self (-1)

lemma arthurGen_mul_self {I : Type*} [DecidableEq I] (i : I) : arthurGen i * arthurGen i = 1 :=
  funext fun j ↦ intUnit_mul_self (arthurGen i j)

/-- Product of all standard generators equals `z_ψ`, and every `s ∈ S_ψ` expands uniquely as a
product of standard generators. -/
theorem arthurCompGroup_gen_laws {I : Type*} [Fintype I] [DecidableEq I] :
    (∏ i : I, arthurGen i) = arthurCentralElem I ∧
    (∀ s : I → ℤˣ, s = ∏ i : I, if s i = -1 then arthurGen i else 1) ∧
    (∀ (χ : (I → ℤˣ) →* ℤˣ) (s : I → ℤˣ),
      χ s = ∏ i : I, if s i = -1 then χ (arthurGen i) else 1) := by
  have hprod : (∏ i : I, arthurGen i) = arthurCentralElem I := by
    ext j
    rw [Finset.prod_apply, Finset.prod_eq_single j
      (fun i _ hij ↦ arthurGen_ne hij.symm)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  have hexp : ∀ s : I → ℤˣ, s = ∏ i : I, if s i = -1 then arthurGen i else 1 := fun s ↦ by
    ext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · rcases intUnit_eq_one_or_neg_one (s j) with hj | hj <;>
        simp [hj, intUnit_neg_one_ne_one.symm]
    · intro i _ hij
      by_cases hi : s i = -1 <;> simp [hi, arthurGen_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨hprod, hexp, fun χ s ↦ ?_⟩
  conv_lhs => rw [hexp s]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Exact cardinality `|S_ψ| = 2^|I|` of the elementary abelian `2`-group `S_ψ = (I → ℤˣ)`. -/
theorem card_arthurCompGroup (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (I → ℤˣ) = 2 ^ Fintype.card I := by
  have hcard2 : Fintype.card ℤˣ = 2 := by
    let e : ℤˣ ≃ Bool :=
      ⟨fun u ↦ if u = 1 then false else true, fun b ↦ if b then -1 else 1,
       fun u ↦ by rcases intUnit_eq_one_or_neg_one u with rfl | rfl <;> simp,
       fun b ↦ by cases b <;> simp⟩
    rw [Fintype.card_congr e, Fintype.card_bool]
  rw [Fintype.card_fun, hcard2]

/-- Canonical multiplicative isomorphism `(I → ℤˣ) ≃* Multiplicative (I → ZMod 2)` bridging the
multiplicative and additive presentations of `S_ψ`. -/
def arthurCompGroupEquivZMod (I : Type*) : (I → ℤˣ) ≃* Multiplicative (I → ZMod 2) where
  toFun s := Multiplicative.ofAdd (fun i ↦ if s i = 1 then 0 else 1)
  invFun a i := if Multiplicative.toAdd a i = 0 then 1 else -1
  left_inv s := funext fun i ↦ by
    rcases intUnit_eq_one_or_neg_one (s i) with h | h <;> simp [h]
  right_inv a := by
    apply Multiplicative.toAdd.injective
    funext i
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a i) with h | h <;> simp [h]
  map_mul' s₁ s₂ := by
    apply Multiplicative.toAdd.injective
    funext i
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases intUnit_eq_one_or_neg_one (s₁ i) with h1 | h1 <;>
      rcases intUnit_eq_one_or_neg_one (s₂ i) with h2 | h2 <;>
      simp [h1, h2, h11]

/-- Canonical bijection `(Fin r → ℤˣ) ≃ (Fin r → Bool)` carrying `1 ↦ packetTwoGroupOne r` and
group multiplication to `packetTwoGroupMul`. -/
def arthurCompGroupEquivBool (r : ℕ) : (Fin r → ℤˣ) ≃ (Fin r → Bool) where
  toFun s i := !(s i == 1)
  invFun b i := if b i then -1 else 1
  left_inv s := funext fun i ↦ by
    rcases intUnit_eq_one_or_neg_one (s i) with h | h <;> simp [h]
  right_inv b := funext fun i ↦ by
    cases hb : b i <;> simp [hb]

theorem arthurCompGroupEquivBool_laws (r : ℕ) :
    arthurCompGroupEquivBool r 1 = packetTwoGroupOne r ∧
    (∀ s₁ s₂ : Fin r → ℤˣ,
      arthurCompGroupEquivBool r (s₁ * s₂) =
        packetTwoGroupMul (arthurCompGroupEquivBool r s₁) (arthurCompGroupEquivBool r s₂)) ∧
    (∀ i : Fin r, arthurCompGroupEquivBool r (arthurGen i) = packetTwoGroupSingle i) := by
  refine ⟨funext fun _ ↦ rfl, fun s₁ s₂ ↦ funext fun i ↦ ?_, fun i ↦ funext fun j ↦ ?_⟩
  · change (!((s₁ i * s₂ i) == (1 : ℤˣ))) = bne (!(s₁ i == 1)) (!(s₂ i == 1))
    rcases intUnit_eq_one_or_neg_one (s₁ i) with h1 | h1 <;>
      rcases intUnit_eq_one_or_neg_one (s₂ i) with h2 | h2 <;>
      simp [h1, h2]
  · change (!(arthurGen i j == 1)) = if j = i then true else false
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The central subgroup `⟨z_ψ⟩ ≤ S_ψ = (I → ℤˣ)` generated by `arthurCentralElem I`. -/
def arthurCentralSubgroup (I : Type*) : Subgroup (I → ℤˣ) :=
  Subgroup.zpowers (arthurCentralElem I)

/-- The canonical reduced Arthur--Mok component group `S̄_ψ = S_ψ / ⟨z_ψ⟩`. -/
abbrev arthurCentralQuot (I : Type*) : Type _ :=
  (I → ℤˣ) ⧸ arthurCentralSubgroup I

/-- Membership characterization: `s ∈ ⟨z_ψ⟩ ↔ s = 1 ∨ s = z_ψ`. -/
theorem mem_arthurCentralSubgroup_iff (I : Type*) (s : I → ℤˣ) :
    s ∈ arthurCentralSubgroup I ↔ s = 1 ∨ s = arthurCentralElem I := by
  rw [arthurCentralSubgroup, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : arthurCentralElem I ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
      exact arthurCentralElem_mul_self I
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- Exact cardinalities of `⟨z_ψ⟩` and the reduced component group `S̄_ψ = S_ψ / ⟨z_ψ⟩`:
for any nonempty finite index set `I`, `|⟨z_ψ⟩| = 2`, `|S̄_ψ| = 2^(|I| - 1)`, and for a simple
single-block parameter (`|I| = 1`), `S̄_ψ` is a subsingleton (`|S̄_ψ| = 1`). -/
theorem card_arthurCentralQuot (I : Type*) [Fintype I] [Nonempty I] :
    Nat.card (arthurCentralSubgroup I) = 2 ∧
    Nat.card (arthurCentralQuot I) = 2 ^ (Fintype.card I - 1) ∧
    (∀ [Fintype (arthurCentralQuot I)],
      Fintype.card (arthurCentralQuot I) = 2 ^ (Fintype.card I - 1)) ∧
    (Fintype.card I = 1 → Subsingleton (arthurCentralQuot I)) := by
  classical
  have hzne : arthurCentralElem I ≠ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    intro h
    exact intUnit_neg_one_ne_one (congrArg (fun f : I → ℤˣ ↦ f i₀) h)
  have hsub_card : Nat.card (arthurCentralSubgroup I) = 2 := by
    have hset : (arthurCentralSubgroup I : Set (I → ℤˣ)) = {1, arthurCentralElem I} := by
      ext s
      simp [SetLike.mem_coe, mem_arthurCentralSubgroup_iff]
    change Nat.card (arthurCentralSubgroup I : Set (I → ℤˣ)) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hzne.symm]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (arthurCentralSubgroup I)
  have hnat_total : Nat.card (I → ℤˣ) = 2 ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, card_arthurCompGroup]
  have hpos : 1 ≤ Fintype.card I := Fintype.card_pos
  have hpow : 2 ^ Fintype.card I = 2 ^ (Fintype.card I - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  have hq : Nat.card (arthurCentralQuot I) = 2 ^ (Fintype.card I - 1) := by
    have hmul : Nat.card (arthurCentralQuot I) * 2 = 2 ^ (Fintype.card I - 1) * 2 := by
      calc Nat.card (arthurCentralQuot I) * 2
          = Nat.card (arthurCentralQuot I) * Nat.card (arthurCentralSubgroup I) := by
            rw [hsub_card]
        _ = Nat.card (I → ℤˣ) := hlag.symm
        _ = 2 ^ Fintype.card I := hnat_total
        _ = 2 ^ (Fintype.card I - 1) * 2 := hpow
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) hmul
  refine ⟨hsub_card, hq, ?_, fun h1 ↦ ?_⟩
  · intro _
    rw [← Nat.card_eq_fintype_card, hq]
  have hfin : Finite (arthurCentralQuot I) := Quotient.finite _
  exact Finite.card_le_one_iff_subsingleton.mp (by rw [hq, h1]; simp)

/-- Canonical descent of a central-trivial sign character `χ : (I → ℤˣ) →* ℤˣ` (`χ z_ψ = 1`) to
the reduced component group `S̄_ψ = arthurCentralQuot I`. -/
def descendSignCharToQuot {I : Type*} (χ : (I → ℤˣ) →* ℤˣ)
    (hz : χ (arthurCentralElem I) = 1) : arthurCentralQuot I →* ℤˣ :=
  QuotientGroup.lift (arthurCentralSubgroup I) χ fun s hs ↦ by
    rcases (mem_arthurCentralSubgroup_iff I s).mp hs with rfl | rfl
    · exact map_one χ
    · exact hz

@[simp]
lemma descendSignCharToQuot_mk {I : Type*} (χ : (I → ℤˣ) →* ℤˣ)
    (hz : χ (arthurCentralElem I) = 1) (s : I → ℤˣ) :
    descendSignCharToQuot χ hz (QuotientGroup.mk s) = χ s := by
  rfl

/-- Exact descent characterization: `χ` factors through `S̄_ψ` iff `χ z_ψ = 1`, and descent is
injective on central-trivial characters. -/
theorem descendSignCharToQuot_laws {I : Type*} (χ₁ χ₂ : (I → ℤˣ) →* ℤˣ) :
    ((∃ η : arthurCentralQuot I →* ℤˣ,
        η.comp (QuotientGroup.mk' (arthurCentralSubgroup I)) = χ₁) ↔
      χ₁ (arthurCentralElem I) = 1) ∧
    (∀ (h1 : χ₁ (arthurCentralElem I) = 1) (h2 : χ₂ (arthurCentralElem I) = 1),
      descendSignCharToQuot χ₁ h1 = descendSignCharToQuot χ₂ h2 ↔ χ₁ = χ₂) := by
  refine ⟨⟨?_, fun hz ↦ ⟨descendSignCharToQuot χ₁ hz, MonoidHom.ext fun _ ↦ rfl⟩⟩,
    fun h1 h2 ↦ ⟨fun h ↦ MonoidHom.ext fun s ↦ ?_, fun h ↦ ?_⟩⟩
  · rintro ⟨η, rfl⟩
    change η (QuotientGroup.mk (arthurCentralElem I)) = 1
    have hmk : (QuotientGroup.mk (arthurCentralElem I) : arthurCentralQuot I) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((mem_arthurCentralSubgroup_iff I _).mpr (Or.inr rfl))
    rw [hmk, map_one]
  · exact congrArg (fun f : arthurCentralQuot I →* ℤˣ ↦ f (QuotientGroup.mk s)) h
  · exact QuotientGroup.monoidHom_ext (arthurCentralSubgroup I)
      (MonoidHom.ext fun s ↦ by simp [descendSignCharToQuot_mk, h])

/-- Canonical `ℤˣ`-valued component-group homomorphism `ε_ψ : (I → ℤˣ) →* ℤˣ` attached to a
`DiscreteArthurParameter I`, matching `ψ.componentGroupChar` across `arthurCompGroupEquivZMod`. -/
def discreteArthurSignChar {I : Type*} [Fintype I] (ψ : DiscreteArthurParameter I) :
    (I → ℤˣ) →* ℤˣ where
  toFun s :=
    if ψ.componentGroupChar (Multiplicative.toAdd (arthurCompGroupEquivZMod I s)) = 1 then 1 else -1
  map_one' := by
    have h0 : Multiplicative.toAdd (arthurCompGroupEquivZMod I 1) = 0 := by
      rw [map_one]; rfl
    rw [h0, ψ.componentGroupChar_zero]
    simp
  map_mul' s₁ s₂ := by
    have hadd : Multiplicative.toAdd (arthurCompGroupEquivZMod I (s₁ * s₂)) =
        Multiplicative.toAdd (arthurCompGroupEquivZMod I s₁) +
          Multiplicative.toAdd (arthurCompGroupEquivZMod I s₂) := by
      rw [map_mul]; rfl
    rw [hadd, ψ.componentGroupChar_add]
    rcases ψ.componentGroupChar_pm (Multiplicative.toAdd (arthurCompGroupEquivZMod I s₁)) with
        h1 | h1 <;>
      rcases ψ.componentGroupChar_pm (Multiplicative.toAdd (arthurCompGroupEquivZMod I s₂)) with
        h2 | h2 <;>
      simp [h1, h2]

/-- Evaluation, tempered triviality, and exact `ArthurSign.arthurMultiplicity` orthogonality bridge
for `discreteArthurSignChar ψ`. -/
theorem discreteArthurSignChar_laws {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : DiscreteArthurParameter I) :
    (∀ s : I → ℤˣ,
      (discreteArthurSignChar ψ s : ℤ) =
        ψ.componentGroupChar (Multiplicative.toAdd (arthurCompGroupEquivZMod I s))) ∧
    (ψ.IsTempered → discreteArthurSignChar ψ = 1) ∧
    (∀ χ : (I → ℤˣ) →* ℤˣ,
      arthurMultiplicity (signCharToComplex (discreteArthurSignChar ψ)) (signCharToComplex χ) =
        ((2 : ℂ) ^ Fintype.card I)⁻¹ *
          ∑ t : I → ZMod 2,
            (((χ ((arthurCompGroupEquivZMod I).symm (Multiplicative.ofAdd t)) : ℤ) *
              ψ.componentGroupChar t : ℤ) : ℂ)) := by
  have hval : ∀ s : I → ℤˣ, (discreteArthurSignChar ψ s : ℤ) =
      ψ.componentGroupChar (Multiplicative.toAdd (arthurCompGroupEquivZMod I s)) := fun s ↦ by
    change ((if ψ.componentGroupChar _ = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) = _
    rcases ψ.componentGroupChar_pm (Multiplicative.toAdd (arthurCompGroupEquivZMod I s)) with
      h | h <;> simp [h]
  refine ⟨hval, fun ht ↦ MonoidHom.ext fun s ↦ Units.ext ?_, fun χ ↦ ?_⟩
  · rw [hval, ψ.componentGroupChar_eq_one_of_isTempered ht]
    rfl
  · rw [arthurMultiplicity_formula, card_arthurCompGroup, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    let e : (I → ℤˣ) ≃ (I → ZMod 2) :=
      (arthurCompGroupEquivZMod I).toEquiv.trans Multiplicative.toAdd
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_
    have hsymm : (arthurCompGroupEquivZMod I).symm (Multiplicative.ofAdd (e s)) = s := by
      simp [e]
    rw [hsymm, signCharToComplex_apply, (signCharToComplex_properties χ s).2.2.1,
      signCharToComplex_apply, hval s, Int.cast_mul, mul_comm]
    rfl

/-- Symplectic cross-pair predicate on two `SimpleArthurBlock`s (Arthur 2013, eq. (1.5.6);
Mok 2015, eq. (2.5.4)): opposite conjugate-self-duality parity (`b₁.paritySign * b₂.paritySign =
-1`) and opposite `SL₂`-factor parity (`b₁.sl2Dim % 2 ≠ b₂.sl2Dim % 2`). -/
def IsSymplecticArthurPair (b₁ b₂ : SimpleArthurBlock) : Prop :=
  b₁.paritySign * b₂.paritySign = -1 ∧ b₁.sl2Dim % 2 ≠ b₂.sl2Dim % 2

lemma isSymplecticArthurPair_iff (b₁ b₂ : SimpleArthurBlock) :
    IsSymplecticArthurPair b₁ b₂ ↔
      b₁.paritySign * b₂.paritySign = -1 ∧ b₁.sl2Dim % 2 ≠ b₂.sl2Dim % 2 := by
  rfl

instance instDecidableIsSymplecticArthurPair (b₁ b₂ : SimpleArthurBlock) :
    Decidable (IsSymplecticArthurPair b₁ b₂) :=
  inferInstanceAs (Decidable (b₁.paritySign * b₂.paritySign = -1 ∧ b₁.sl2Dim % 2 ≠ b₂.sl2Dim % 2))

lemma isSymplecticArthurPair_symm {b₁ b₂ : SimpleArthurBlock} :
    IsSymplecticArthurPair b₁ b₂ ↔ IsSymplecticArthurPair b₂ b₁ := by
  unfold IsSymplecticArthurPair
  rw [mul_comm b₁.paritySign b₂.paritySign, ne_comm]

lemma not_isSymplecticArthurPair_self (b : SimpleArthurBlock) :
    ¬ IsSymplecticArthurPair b b :=
  fun h ↦ h.2 rfl

/-- Pairwise Arthur--Mok symplectic root-number factor
`ε(1/2, π_a × π_b*)^{min(d_a, d_b)}` for a symplectic cross-pair `(a, b)`, and `+1` otherwise. -/
def arthurCrossPairSign {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) (a b : Fin r) : ℤˣ :=
  if IsSymplecticArthurPair (ψ.block a) (ψ.block b) then
    (rootNum a b) ^ min (ψ.block a).sl2Dim (ψ.block b).sl2Dim
  else 1

lemma arthurCrossPairSign_self {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) (a : Fin r) :
    arthurCrossPairSign ψ rootNum a a = 1 := by
  simp [arthurCrossPairSign, not_isSymplecticArthurPair_self]

lemma arthurCrossPairSign_symm {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    {rootNum : Fin r → Fin r → ℤˣ} (hsymm : ∀ a b, rootNum a b = rootNum b a) (a b : Fin r) :
    arthurCrossPairSign ψ rootNum a b = arthurCrossPairSign ψ rootNum b a := by
  unfold arthurCrossPairSign
  simp [isSymplecticArthurPair_symm, hsymm a b, min_comm]

/-- **Canonical Arthur--Mok Symplectic Root-Number Sign Character `ε_ψ : (Fin r → ℤˣ) →* ℤˣ`**
(Arthur 2013, eq. (1.5.6) & Thm. 1.5.2; Mok 2015, eq. (2.5.4) & Thm. 2.5.1):
`ε_ψ(s) = ∏_{a < b} (if s_a s_b = -1 then arthurCrossPairSign ψ rootNum a b else 1)`. -/
def mokArthurSignChar {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) : (Fin r → ℤˣ) →* ℤˣ where
  toFun s :=
    ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
      if s a * s b = -1 then arthurCrossPairSign ψ rootNum a b else 1
  map_one' := Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ by
    simp [intUnit_neg_one_ne_one.symm]
  map_mul' s₁ s₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    change (if (s₁ a * s₂ a) * (s₁ b * s₂ b) = -1 then arthurCrossPairSign ψ rootNum a b else 1) = _
    rw [mul_mul_mul_comm, pairSignFactor_mul]

/-- **Unconditional Central Triviality of `mokArthurSignChar`**: `ε_ψ(z_ψ) = 1`. -/
@[simp]
theorem mokArthurSignChar_centralElem {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) :
    mokArthurSignChar ψ rootNum (arthurCentralElem (Fin r)) = 1 := by
  change (∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
      if (-1 : ℤˣ) * (-1 : ℤˣ) = -1 then arthurCrossPairSign ψ rootNum a b else 1) = 1
  refine Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ ?_
  have h1 : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := rfl
  rw [h1]
  simp [intUnit_neg_one_ne_one.symm]

/-- **Fundamental Laws of the Arthur--Mok Sign Character `ε_ψ`**:
1. Generator formula: for symmetric `rootNum`, `ε_ψ(s_a) = ∏_{b} arthurCrossPairSign ψ rootNum a b`;
2. Tempered triviality: if `ψ.IsTempered` (`∀ a, d_a = 1`), then `ε_ψ = 1`;
3. Single-block stability: for `r = 1`, `ε_ψ = 1`;
4. Even-minimum cancellation: if `Even (min d_a d_b)`, then `arthurCrossPairSign ψ rootNum a b = 1`;
5. Odd-minimum evaluation: on a symplectic cross-pair with `Odd (min d_a d_b)`,
   `arthurCrossPairSign ψ rootNum a b = rootNum a b`. -/
theorem mokArthurSignChar_laws {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) :
    ((∀ a b, rootNum a b = rootNum b a) → ∀ a : Fin r,
      mokArthurSignChar ψ rootNum (arthurGen a) = ∏ b : Fin r, arthurCrossPairSign ψ rootNum a b) ∧
    ((∀ a : Fin r, (ψ.block a).sl2Dim = 1) → mokArthurSignChar ψ rootNum = 1) ∧
    (∀ (ψ₁ : DiscreteArthurParameter (Fin 1)) (rn₁ : Fin 1 → Fin 1 → ℤˣ),
      mokArthurSignChar ψ₁ rn₁ = 1) ∧
    (∀ a b : Fin r, Even (min (ψ.block a).sl2Dim (ψ.block b).sl2Dim) →
      arthurCrossPairSign ψ rootNum a b = 1) ∧
    (∀ a b : Fin r, IsSymplecticArthurPair (ψ.block a) (ψ.block b) →
      Odd (min (ψ.block a).sl2Dim (ψ.block b).sl2Dim) →
      arthurCrossPairSign ψ rootNum a b = rootNum a b) := by
  refine ⟨fun hsymm a ↦ ?_, fun ht ↦ ?_, fun ψ₁ rn₁ ↦ ?_, fun a b he ↦ ?_, fun a b hsp ho ↦ ?_⟩
  · change (∏ x : Fin r, ∏ y ∈ Finset.Ioi x,
      if arthurGen a x * arthurGen a y = -1 then arthurCrossPairSign ψ rootNum x y else 1) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hgt : (∏ y ∈ Finset.Ioi a,
        if arthurGen a a * arthurGen a y = -1 then arthurCrossPairSign ψ rootNum a y else 1) =
        ∏ y ∈ Finset.Ioi a, arthurCrossPairSign ψ rootNum a y :=
      Finset.prod_congr rfl fun y hy ↦ by
        simp [arthurGen_same, arthurGen_ne (ne_of_gt (Finset.mem_Ioi.mp hy))]
    have hlt : (∏ x ∈ Finset.univ.erase a, ∏ y ∈ Finset.Ioi x,
        if arthurGen a x * arthurGen a y = -1 then arthurCrossPairSign ψ rootNum x y else 1) =
        ∏ x ∈ Finset.Iio a, arthurCrossPairSign ψ rootNum a x := by
      rw [← Finset.prod_subset (fun x hx ↦ Finset.mem_erase.mpr
          ⟨ne_of_lt (Finset.mem_Iio.mp hx), Finset.mem_univ x⟩)]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxlt : x < a := Finset.mem_Iio.mp hx
        rw [Finset.prod_eq_single a
          (fun y _ hya ↦ by
            simp [arthurGen_ne (ne_of_lt hxlt), arthurGen_ne hya, intUnit_neg_one_ne_one.symm])
          (fun ha ↦ absurd (Finset.mem_Ioi.mpr hxlt) ha)]
        simp [arthurGen_ne (ne_of_lt hxlt), arthurGen_same, arthurCrossPairSign_symm ψ hsymm x a]
      · intro x hx hnot
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hgt_a : a < x := lt_of_le_of_ne (not_lt.mp (by simpa using hnot)) hxa.symm
        exact Finset.prod_eq_one fun y hy ↦ by
          have hya : y ≠ a := ne_of_gt (lt_trans hgt_a (Finset.mem_Ioi.mp hy))
          simp [arthurGen_ne hxa, arthurGen_ne hya, intUnit_neg_one_ne_one.symm]
    rw [hgt, hlt, ← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      lt_asymm (Finset.mem_Ioi.mp hx1) (Finset.mem_Iio.mp hx2))]
    have hunion : Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_iff_lt_or_gt, or_comm]
    rw [hunion, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      arthurCrossPairSign_self, one_mul]
  · refine MonoidHom.ext fun s ↦ ?_
    change (∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
      if s a * s b = -1 then arthurCrossPairSign ψ rootNum a b else 1) = 1
    refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b _ ↦ ?_
    have hnot : ¬ IsSymplecticArthurPair (ψ.block a) (ψ.block b) := fun h ↦ by
      have ha : (ψ.block a).sl2Dim = 1 := ht a
      have hb : (ψ.block b).sl2Dim = 1 := ht b
      exact h.2 (by rw [ha, hb])
    simp [arthurCrossPairSign, hnot]
  · refine MonoidHom.ext fun s ↦ ?_
    change (∏ a : Fin 1, ∏ b ∈ Finset.Ioi a,
      if s a * s b = -1 then arthurCrossPairSign ψ₁ rn₁ a b else 1) = 1
    refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b hb ↦ ?_
    exact absurd (Subsingleton.elim b a) (ne_of_gt (Finset.mem_Ioi.mp hb))
  · unfold arthurCrossPairSign
    split_ifs
    · exact intUnit_pow_even _ he
    · rfl
  · unfold arthurCrossPairSign
    simp [hsp, intUnit_pow_odd _ ho]

/-- The canonically descended Arthur--Mok sign character `ε̄_ψ : S̄_ψ →* ℤˣ` on the reduced
component group `S̄_ψ = arthurCentralQuot (Fin r)`. -/
def mokArthurSignCharDescend {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) : arthurCentralQuot (Fin r) →* ℤˣ :=
  descendSignCharToQuot (mokArthurSignChar ψ rootNum) (mokArthurSignChar_centralElem ψ rootNum)

@[simp]
lemma mokArthurSignCharDescend_mk {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) (s : Fin r → ℤˣ) :
    mokArthurSignCharDescend ψ rootNum (QuotientGroup.mk s) = mokArthurSignChar ψ rootNum s := by
  rfl

lemma mokArthurSignCharDescend_eq {r : ℕ} (ψ : DiscreteArthurParameter (Fin r))
    (rootNum : Fin r → Fin r → ℤˣ) :
    mokArthurSignCharDescend ψ rootNum =
      descendSignCharToQuot (mokArthurSignChar ψ rootNum)
        (mokArthurSignChar_centralElem ψ rootNum) := by
  rfl

end ComponentGroupAndSignChars

/-! ## Section 2: Local Endoscopic Character Identities, Fourier Inversion & Archimedean Matching -/

section LocalEndoscopicCharacterIdentities

/-- **Local Endoscopic Character Distribution**
`Θ_ψ(s) = ∑_{π ∈ P} ⟨s, π⟩ • Θ_π` (Arthur 2013, Thm. 2.2.1; Mok 2015, Thm. 3.2.1;
KMSW 2014, Thm. 1.6.1) for a finite packet `P`, local pairing `pair : ι → (S →* ℂˣ)`, and
character / distribution values `Θ : ι → M` in any `ℂ`-module `M`. -/
def localEndoscopicCharSum {S ι M : Type*} [Group S] [AddCommGroup M] [Module ℂ M]
    (P : Finset ι) (pair : ι → (S →* ℂˣ)) (Θ : ι → M) (s : S) : M :=
  ∑ π ∈ P, (pair π s : ℂ) • Θ π

lemma localEndoscopicCharSum_def {S ι M : Type*} [Group S] [AddCommGroup M] [Module ℂ M]
    (P : Finset ι) (pair : ι → (S →* ℂˣ)) (Θ : ι → M) (s : S) :
    localEndoscopicCharSum P pair Θ s = ∑ π ∈ P, (pair π s : ℂ) • Θ π := by
  rfl

/-- At `s = 1`, `localEndoscopicCharSum` equals the stable packet sum `∑_{π ∈ P} Θ_π`. -/
@[simp]
theorem localEndoscopicCharSum_one {S ι M : Type*} [Group S] [AddCommGroup M] [Module ℂ M]
    (P : Finset ι) (pair : ι → (S →* ℂˣ)) (Θ : ι → M) :
    localEndoscopicCharSum P pair Θ 1 = ∑ π ∈ P, Θ π := by
  simp [localEndoscopicCharSum]

/-- Linearity of `localEndoscopicCharSum` in the character family `Θ`, and central-shift scaling
`Θ_ψ(z * s) = c • Θ_ψ(s)` under local KMSW central compatibility `∀ π ∈ P, ⟨z, π⟩ = c`. -/
theorem localEndoscopicCharSum_linearity_and_central_shift {S ι M : Type*} [Group S]
    [AddCommGroup M] [Module ℂ M] (P : Finset ι) (pair : ι → (S →* ℂˣ)) :
    (∀ (Θ₁ Θ₂ : ι → M) (s : S),
      localEndoscopicCharSum P pair (fun π ↦ Θ₁ π + Θ₂ π) s =
        localEndoscopicCharSum P pair Θ₁ s + localEndoscopicCharSum P pair Θ₂ s) ∧
    (∀ (a : ℂ) (Θ : ι → M) (s : S),
      localEndoscopicCharSum P pair (fun π ↦ a • Θ π) s =
        a • localEndoscopicCharSum P pair Θ s) ∧
    (∀ (Θ : ι → M) (z s : S) (c : ℂˣ),
      (∀ π ∈ P, pair π z = c) →
        localEndoscopicCharSum P pair Θ (z * s) = (c : ℂ) • localEndoscopicCharSum P pair Θ s) := by
  refine ⟨fun Θ₁ Θ₂ s ↦ ?_, fun a Θ s ↦ ?_, fun Θ z s c hc ↦ ?_⟩
  · simp [localEndoscopicCharSum, smul_add, Finset.sum_add_distrib]
  · rw [localEndoscopicCharSum, localEndoscopicCharSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun π _ ↦ smul_comm _ _ _
  · rw [localEndoscopicCharSum, localEndoscopicCharSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [map_mul, Units.val_mul, hc π hπ, mul_smul]

/-- **Local Endoscopic Character Fourier Inversion on Arbitrary Finite Component Groups**:
for any finite component group `S` and any target character `η : S →* ℂˣ`:
1. `|S|⁻¹ ∑_{s ∈ S} η(s)⁻¹ • Θ_ψ(s) = ∑_{π ∈ P} arthurMultiplicity (pair π) η • Θ π`;
2. this equals the exact fiber sum `∑_{π ∈ P, pair π = η} Θ π`;
3. when `pair` is injective on `P` and `π₀ ∈ P` satisfies `pair π₀ = η`, it uniquely isolates
   the single constituent character `Θ π₀`. -/
theorem localEndoscopicCharSum_fourier_inversion {S ι M : Type*} [Group S] [Fintype S]
    [AddCommGroup M] [Module ℂ M] (P : Finset ι) (pair : ι → (S →* ℂˣ)) (Θ : ι → M)
    (η : S →* ℂˣ) :
    ((Fintype.card S : ℂ)⁻¹) •
        (∑ s : S, (η s : ℂ)⁻¹ • localEndoscopicCharSum P pair Θ s) =
      ∑ π ∈ P, arthurMultiplicity (pair π) η • Θ π ∧
    (∀ [DecidablePred (fun π : ι ↦ pair π = η)],
      ((Fintype.card S : ℂ)⁻¹) •
          (∑ s : S, (η s : ℂ)⁻¹ • localEndoscopicCharSum P pair Θ s) =
        ∑ π ∈ P.filter (fun π ↦ pair π = η), Θ π) ∧
    (Set.InjOn pair (P : Set ι) → ∀ π₀ ∈ P, pair π₀ = η →
      ((Fintype.card S : ℂ)⁻¹) •
          (∑ s : S, (η s : ℂ)⁻¹ • localEndoscopicCharSum P pair Θ s) = Θ π₀) := by
  classical
  have h1 : ((Fintype.card S : ℂ)⁻¹) •
      (∑ s : S, (η s : ℂ)⁻¹ • localEndoscopicCharSum P pair Θ s) =
      ∑ π ∈ P, arthurMultiplicity (pair π) η • Θ π := by
    calc ((Fintype.card S : ℂ)⁻¹) •
            (∑ s : S, (η s : ℂ)⁻¹ • localEndoscopicCharSum P pair Θ s)
        = ((Fintype.card S : ℂ)⁻¹) •
            (∑ s : S, ∑ π ∈ P, ((pair π s : ℂ) * (η s : ℂ)⁻¹) • Θ π) := by
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [localEndoscopicCharSum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [smul_smul, mul_comm]
      _ = ((Fintype.card S : ℂ)⁻¹) •
            (∑ π ∈ P, (∑ s : S, (pair π s : ℂ) * (η s : ℂ)⁻¹) • Θ π) := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ ↦ (Finset.sum_smul ..).symm
      _ = ∑ π ∈ P, arthurMultiplicity (pair π) η • Θ π := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [smul_smul, arthurMultiplicity_formula]
  refine ⟨h1, ?_, fun hinj π₀ hπ₀ heq ↦ ?_⟩
  · intro _
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [arthurMultiplicity_symm, arthurMultiplicity_eq_ite]
    split_ifs <;> simp
  · rw [h1, Finset.sum_eq_single π₀]
    · rw [heq, arthurMultiplicity_self, one_smul]
    · intro π hπ hne
      have hne' : η ≠ pair π := fun h ↦ hne (hinj hπ hπ₀ (h.symm.trans heq.symm))
      rw [arthurMultiplicity_eq_zero_of_ne hne', zero_smul]
    · intro hmem; exact absurd hπ₀ hmem

/-- **Local Endoscopic Parseval--Plancherel Orthogonality Identity** for `{±1}`-valued local
pairings `pair : ι → (S →* ℤˣ)` and scalar character values `Θ₁, Θ₂ : ι → ℂ`:
1. `|S|⁻¹ ∑_{s ∈ S} star (Θ₁_ψ(s)) * Θ₂_ψ(s)` equals the pairing-orthogonality double sum
   `∑_{π₁, π₂ ∈ P} arthurMultiplicity (pair π₂) (pair π₁) * (star (Θ₁ π₁) * Θ₂ π₂)`;
2. when `pair` is injective on `P`, the average equals `∑_{π ∈ P} star (Θ₁ π) * Θ₂ π`. -/
theorem localEndoscopicCharSum_sign_plancherel {S ι : Type*} [Group S] [Fintype S]
    (P : Finset ι) (pair : ι → (S →* ℤˣ)) (Θ₁ Θ₂ : ι → ℂ) :
    ((Fintype.card S : ℂ)⁻¹) *
        ∑ s : S,
          star (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₁ s) *
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₂ s =
      ∑ π₁ ∈ P, ∑ π₂ ∈ P,
        arthurMultiplicity (signCharToComplex (pair π₂)) (signCharToComplex (pair π₁)) *
          (star (Θ₁ π₁) * Θ₂ π₂) ∧
    (Set.InjOn pair (P : Set ι) →
      ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S,
            star (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₁ s) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₂ s =
        ∑ π ∈ P, star (Θ₁ π) * Θ₂ π) := by
  have h1 :
      ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S,
            star (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₁ s) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₂ s =
        ∑ π₁ ∈ P, ∑ π₂ ∈ P,
          arthurMultiplicity (signCharToComplex (pair π₂)) (signCharToComplex (pair π₁)) *
            (star (Θ₁ π₁) * Θ₂ π₂) := by
    have hterm : ∀ s : S,
        star (localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₁ s) *
          localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ₂ s =
        ∑ π₁ ∈ P, ∑ π₂ ∈ P,
          ((signCharToComplex (pair π₂) s : ℂ) * (signCharToComplex (pair π₁) s : ℂ)⁻¹) *
            (star (Θ₁ π₁) * Θ₂ π₂) := fun s ↦ by
      rw [localEndoscopicCharSum, localEndoscopicCharSum, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π₂ _ ↦ ?_
      simp only [smul_eq_mul, star_mul']
      have hst : star ((signCharToComplex (pair π₁) s : ℂˣ) : ℂ) =
          ((signCharToComplex (pair π₁) s : ℂˣ) : ℂ)⁻¹ := by
        rw [(signCharToComplex_properties (pair π₁) s).2.2.2,
          (signCharToComplex_properties (pair π₁) s).2.2.1]
      rw [hst]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π₂ _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, arthurMultiplicity_formula]
  refine ⟨h1, fun hinj ↦ ?_⟩
  rw [h1]
  refine Finset.sum_congr rfl fun π₁ hπ₁ ↦ ?_
  rw [Finset.sum_eq_single π₁]
  · rw [arthurMultiplicity_self, one_mul]
  · intro π₂ hπ₂ hne
    have hne' : signCharToComplex (pair π₁) ≠ signCharToComplex (pair π₂) :=
      fun h ↦ hne (hinj hπ₂ hπ₁ (signCharToComplex_injective h.symm))
    rw [arthurMultiplicity_eq_zero_of_ne hne', zero_mul]
  · intro hnot; exact absurd hπ₁ hnot

/-- **Local-to-Global Endoscopic Product Factorization**: for any finite set of places `V`, local
packets `P_v v`, local pairings `pair_v v`, and local scalar character values `Θ_v v`, the product
of local endoscopic character sums equals the global packet character sum over `∏_v P_v`. -/
theorem localEndoscopicCharSum_product_factorization {S V : Type*} [Group S] [Fintype V]
    [DecidableEq V] {ι_v : V → Type*} (P_v : ∀ v : V, Finset (ι_v v))
    (pair_v : ∀ v : V, ι_v v → (S →* ℂˣ)) (Θ_v : ∀ v : V, ι_v v → ℂ) (s : S) :
    (∏ v : V, localEndoscopicCharSum (P_v v) (pair_v v) (Θ_v v) s) =
      ∑ π : (∀ v : V, {x : ι_v v // x ∈ P_v v}),
        (∏ v : V, (pair_v v (π v).1 s : ℂ)) * (∏ v : V, Θ_v v (π v).1) := by
  have hlocal : ∀ v : V, localEndoscopicCharSum (P_v v) (pair_v v) (Θ_v v) s =
      ∑ x : {x : ι_v v // x ∈ P_v v}, (pair_v v x.1 s : ℂ) * Θ_v v x.1 := fun v ↦ by
    rw [localEndoscopicCharSum, ← Finset.sum_attach (s := P_v v)]
    rfl
  simp_rw [hlocal]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- **Central-Quotient Descent of Local Endoscopic Character Sums**: when every constituent
`π ∈ P` satisfies central compatibility `pair π (arthurCentralElem I) = 1`, the local endoscopic
character sum on `S_ψ = (I → ℤˣ)` coincides with the descended sum on `S̄_ψ = arthurCentralQuot I`,
and averaging over `S_ψ` equals averaging over `S̄_ψ`. -/
theorem localEndoscopicCharSum_quotient_descent {I ι M : Type*} [Fintype I] [DecidableEq I]
    [Fintype (arthurCentralQuot I)] [AddCommGroup M] [Module ℂ M]
    (P : Finset ι) (pair : ι → ((I → ℤˣ) →* ℤˣ))
    (hcent : ∀ π : ι, pair π (arthurCentralElem I) = 1) (Θ : ι → M) :
    (∀ s : I → ℤˣ,
      localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s =
        localEndoscopicCharSum P
          (fun π ↦ signCharToComplex (descendSignCharToQuot (pair π) (hcent π)))
          Θ (QuotientGroup.mk s)) ∧
    (∀ (η : (I → ℤˣ) →* ℤˣ) (hη : η (arthurCentralElem I) = 1),
      ((Fintype.card (I → ℤˣ) : ℂ)⁻¹) •
          (∑ s : I → ℤˣ,
            ((η s : ℤ) : ℂ) •
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s) =
        ((Fintype.card (arthurCentralQuot I) : ℂ)⁻¹) •
          (∑ q : arthurCentralQuot I,
            ((descendSignCharToQuot η hη q : ℤ) : ℂ) •
              localEndoscopicCharSum P
                (fun π ↦ signCharToComplex (descendSignCharToQuot (pair π) (hcent π))) Θ q)) := by
  classical
  have hpt : ∀ s : I → ℤˣ,
      localEndoscopicCharSum P (fun π ↦ signCharToComplex (pair π)) Θ s =
        localEndoscopicCharSum P
          (fun π ↦ signCharToComplex (descendSignCharToQuot (pair π) (hcent π)))
          Θ (QuotientGroup.mk s) := fun s ↦ by
    simp [localEndoscopicCharSum, descendSignCharToQuot_mk]
  refine ⟨hpt, fun η hη ↦ ?_⟩
  have hinv_η : ∀ s : I → ℤˣ, ((η s : ℤ) : ℂ) = ((signCharToComplex η s : ℂˣ) : ℂ)⁻¹ :=
    fun s ↦ (signCharToComplex_properties η s).2.2.1.symm
  have hinv_d : ∀ q : arthurCentralQuot I,
      ((descendSignCharToQuot η hη q : ℤ) : ℂ) =
        ((signCharToComplex (descendSignCharToQuot η hη) q : ℂˣ) : ℂ)⁻¹ :=
    fun q ↦ (signCharToComplex_properties (descendSignCharToQuot η hη) q).2.2.1.symm
  simp_rw [hinv_η, hinv_d]
  rw [(localEndoscopicCharSum_fourier_inversion P
        (fun π ↦ signCharToComplex (pair π)) Θ (signCharToComplex η)).1,
      (localEndoscopicCharSum_fourier_inversion P
        (fun π ↦ signCharToComplex (descendSignCharToQuot (pair π) (hcent π))) Θ
        (signCharToComplex (descendSignCharToQuot η hη))).1]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1
  rw [arthurMultiplicity_eq_ite, arthurMultiplicity_eq_ite]
  have hiff : signCharToComplex η = signCharToComplex (pair π) ↔
      signCharToComplex (descendSignCharToQuot η hη) =
        signCharToComplex (descendSignCharToQuot (pair π) (hcent π)) := by
    rw [signCharToComplex_injective.eq_iff, signCharToComplex_injective.eq_iff,
      (descendSignCharToQuot_laws η (pair π)).2 hη (hcent π)]
  simp [hiff]

/-- **Bridge to `ArthurPacketMultiplicity.packetSignChar` & `packetMultiplicityProj`**:
for any `ε : Fin r → Bool`, `boolSignChar r ε` is the corresponding `{±1}`-character on
`(Fin r → ℤˣ)` matching `packetSignChar ε` across `arthurCompGroupEquivBool r`. -/
def boolSignChar (r : ℕ) (ε : Fin r → Bool) : (Fin r → ℤˣ) →* ℤˣ where
  toFun s := ∏ i : Fin r, if ε i then s i else 1
  map_one' := by simp
  map_mul' s₁ s₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

lemma boolSignChar_cast_eq_packetSignChar {r : ℕ} (ε : Fin r → Bool) (s : Fin r → ℤˣ) :
    ((boolSignChar r ε s : ℤ) : ℂ) = packetSignChar ε (arthurCompGroupEquivBool r s) := by
  change (((∏ i : Fin r, if ε i then s i else 1 : ℤˣ) : ℤ) : ℂ) =
    ∏ i : Fin r, if ε i && arthurCompGroupEquivBool r s i then (-1 : ℂ) else 1
  have hval : ((∏ i : Fin r, if ε i then s i else 1 : ℤˣ) : ℤ) =
      ∏ i : Fin r, ((if ε i then s i else 1 : ℤˣ) : ℤ) :=
    map_prod (Units.coeHom ℤ) _ _
  rw [hval, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hε : ε i
  · simp
  · change ((s i : ℤ) : ℂ) = if !(s i == 1) then (-1 : ℂ) else 1
    rcases intUnit_eq_one_or_neg_one (s i) with hs | hs <;> simp [hs]

theorem localEndoscopicCharSum_matches_packetMultiplicityProj {r : ℕ} {ι : Type*}
    (P : Finset ι) (ε_map : ι → (Fin r → Bool)) (Θ : ι → ℂ) (ε : Fin r → Bool) :
    ((Fintype.card (Fin r → ℤˣ) : ℂ)⁻¹) *
        ∑ s : Fin r → ℤˣ,
          ((boolSignChar r ε s : ℤ) : ℂ) *
            localEndoscopicCharSum P (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ s =
      packetMultiplicityProj
        (fun b ↦ localEndoscopicCharSum P
          (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
          ((arthurCompGroupEquivBool r).symm b))
        ε := by
  classical
  let m : (Fin r → Bool) → ℂ := fun η ↦ ∑ π ∈ P.filter (fun π ↦ ε_map π = η), Θ π
  have hexp :
      (fun b ↦ localEndoscopicCharSum P
          (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
          ((arthurCompGroupEquivBool r).symm b)) =
        (fun b ↦ ∑ η : Fin r → Bool, packetSignChar η b * m η) := funext fun b ↦ by
    rw [localEndoscopicCharSum_def]
    simp_rw [smul_eq_mul, signCharToComplex_apply, boolSignChar_cast_eq_packetSignChar,
      Equiv.apply_symm_apply, m, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_eq_single (ε_map π)]
    · simp
    · intro η _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hbool_inj : Function.Injective (boolSignChar r) := fun η₁ η₂ h ↦ funext fun i ↦ by
    have hi := congrArg (fun f : (Fin r → ℤˣ) →* ℤˣ ↦ ((f (arthurGen i) : ℤ) : ℂ)) h
    rw [boolSignChar_cast_eq_packetSignChar, boolSignChar_cast_eq_packetSignChar,
      (arthurCompGroupEquivBool_laws r).2.2 i, packetSignChar_single_right,
      packetSignChar_single_right] at hi
    cases h1 : η₁ i <;> cases h2 : η₂ i <;> simp [h1, h2] at hi ⊢ <;> norm_num at hi
  have hinv := (localEndoscopicCharSum_fourier_inversion P
      (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
      (signCharToComplex (boolSignChar r ε))).2.1
  simp only [smul_eq_mul] at hinv
  have hlhs :
      ((Fintype.card (Fin r → ℤˣ) : ℂ)⁻¹) *
          ∑ s : Fin r → ℤˣ,
            ((boolSignChar r ε s : ℤ) : ℂ) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
                s = m ε := by
    have heq_sum :
        ∑ s : Fin r → ℤˣ,
            ((boolSignChar r ε s : ℤ) : ℂ) *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
                s =
          ∑ s : Fin r → ℤˣ,
            ((signCharToComplex (boolSignChar r ε) s : ℂˣ) : ℂ)⁻¹ *
              localEndoscopicCharSum P (fun π ↦ signCharToComplex (boolSignChar r (ε_map π))) Θ
                s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [(signCharToComplex_properties (boolSignChar r ε) s).2.2.1, signCharToComplex_apply]
    rw [heq_sum, hinv]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext π
    simp only [Finset.mem_filter, signCharToComplex_injective.eq_iff, hbool_inj.eq_iff]
  rw [hlhs, hexp, packetMultiplicityProj_of_signExpansion]

/-- **Archimedean Unitary Endoscopic Character Identity Matching** (`U(n₁) × U(n₂) ↪ U(n₁ + n₂)`):
for any dominant weight `d : TauCeti.DominantWeight (n₁ + n₂)` and sign character
`κ : Fin 1 → Bool`, the singleton local packet on `S_ψ = (Fin 1 → ℤˣ)` carrying
`endoscopicCharacterTransfer d θ₁ θ₂` with pairing `boolSignChar 1 κ`:
1. matches `arthurEndoscopicPacketTrace d κ θ₁ θ₂` at every `s ∈ (Fin 1 → ℤˣ)`;
2. evaluates at `s = 1` to the stable Weyl-character product
   `endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂)`;
3. recovers `endoscopicCharacterTransfer d θ₁ θ₂` under Fourier inversion at `ε = κ`, and `0` at
   `ε ≠ κ`. -/
theorem localEndoscopicCharSum_archimedean_weyl_transfer {n₁ n₂ : ℕ}
    (d : TauCeti.DominantWeight (n₁ + n₂)) (κ ε : Fin 1 → Bool)
    (θ₁ : Fin n₁ → ℝ) (θ₂ : Fin n₂ → ℝ) :
    (∀ s : Fin 1 → ℤˣ,
      localEndoscopicCharSum ({()} : Finset Unit)
          (fun _ ↦ signCharToComplex (boolSignChar 1 κ))
          (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) s =
        arthurEndoscopicPacketTrace d κ θ₁ θ₂ (arthurCompGroupEquivBool 1 s)) ∧
    localEndoscopicCharSum ({()} : Finset Unit)
        (fun _ ↦ signCharToComplex (boolSignChar 1 κ))
        (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) 1 =
      endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂) ∧
    ((Fintype.card (Fin 1 → ℤˣ) : ℂ)⁻¹) *
        ∑ s : Fin 1 → ℤˣ,
          ((boolSignChar 1 ε s : ℤ) : ℂ) *
            localEndoscopicCharSum ({()} : Finset Unit)
              (fun _ ↦ signCharToComplex (boolSignChar 1 κ))
              (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) s =
      if ε = κ then endoscopicCharacterTransfer d θ₁ θ₂ else 0 := by
  have hpt : ∀ s : Fin 1 → ℤˣ,
      localEndoscopicCharSum ({()} : Finset Unit)
          (fun _ ↦ signCharToComplex (boolSignChar 1 κ))
          (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) s =
        arthurEndoscopicPacketTrace d κ θ₁ θ₂ (arthurCompGroupEquivBool 1 s) := fun s ↦ by
    rw [localEndoscopicCharSum, Finset.sum_singleton, smul_eq_mul, signCharToComplex_apply,
      boolSignChar_cast_eq_packetSignChar, arthurEndoscopicPacketTrace_eq_signChar_mul]
  refine ⟨hpt, ?_, ?_⟩
  · rw [localEndoscopicCharSum_one, Finset.sum_singleton,
      endoscopicCharacterTransfer_eq_crossVandermonde_mul]
  · rw [localEndoscopicCharSum_matches_packetMultiplicityProj]
    have hfun : (fun b : Fin 1 → Bool ↦
        localEndoscopicCharSum ({()} : Finset Unit)
          (fun _ ↦ signCharToComplex (boolSignChar 1 κ))
          (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂)
          ((arthurCompGroupEquivBool 1).symm b)) =
        arthurEndoscopicPacketTrace d κ θ₁ θ₂ := funext fun b ↦ by
      rw [hpt, Equiv.apply_symm_apply]
    rw [hfun]
    exact (packetMultiplicityProj_arthurEndoscopicPacketTrace d κ ε θ₁ θ₂).1

end LocalEndoscopicCharacterIdentities

/-! ## Section 3: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Concrete Rank-3 Non-Tempered Saito--Kurokawa Sign Character & Fourier Inversion Witness**:
constructs the `2`-block discrete Arthur parameter `ψ = χ₁[2] ⊞ χ₂[1]` (`r = 2`, total rank `3`)
with cross-block root number `-1`, verifies `|S_ψ| = 4`, `|S̄_ψ| = 2`, nontrivial generator signs
`ε_ψ(s_0) = -1`, `ε_ψ(s_1) = -1`, central triviality `ε_ψ(z_ψ) = +1`, and exact local Fourier
inversion on a `2`-constituent endoscopic packet `{π⁺, π⁻}`. -/
private example [Fintype (arthurCentralQuot (Fin 2))] (θp θm : ℂ) :
    ∃ (ψ : DiscreteArthurParameter (Fin 2)) (rn : Fin 2 → Fin 2 → ℤˣ),
      ψ.totalRank = 3 ∧
      Fintype.card (Fin 2 → ℤˣ) = 4 ∧
      Fintype.card (arthurCentralQuot (Fin 2)) = 2 ∧
      mokArthurSignChar ψ rn (arthurGen 0) = -1 ∧
      mokArthurSignChar ψ rn (arthurGen 1) = -1 ∧
      mokArthurSignChar ψ rn (arthurCentralElem (Fin 2)) = 1 ∧
      ((Fintype.card (arthurCentralQuot (Fin 2)) : ℂ)⁻¹) *
        ∑ q : arthurCentralQuot (Fin 2),
          ((mokArthurSignCharDescend ψ rn q : ℤ) : ℂ) *
            localEndoscopicCharSum (Finset.univ : Finset Bool)
              (fun b ↦ signCharToComplex
                (if b then mokArthurSignCharDescend ψ rn else 1))
              (fun b ↦ if b then θm else θp) q = θm := by
  let b₀ : SimpleArthurBlock := ⟨1, by omega, 2, by omega, -1, Or.inr rfl, 0⟩
  let b₁ : SimpleArthurBlock := ⟨1, by omega, 1, by omega, 1, Or.inl rfl, 1⟩
  let ψ : DiscreteArthurParameter (Fin 2) :=
    { block := ![b₀, b₁]
      nodup_blocks := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> simp [b₀, b₁] at h ⊢
      signCharGen := ![-1, 1]
      signCharGen_pm := fun i ↦ by fin_cases i <;> simp
      tempered_signChar_one := fun i hi ↦ by
        fin_cases i
        · simp [b₀] at hi
        · rfl }
  let rn : Fin 2 → Fin 2 → ℤˣ := ![![1, -1], ![-1, 1]]
  have hsymm : ∀ a b, rn a b = rn b a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hsp01 : IsSymplecticArthurPair (ψ.block 0) (ψ.block 1) := by
    refine ⟨?_, ?_⟩
    · change (-1 : ℤ) * 1 = -1; norm_num
    · change (2 : ℕ) % 2 ≠ 1 % 2; decide
  have hsp10 : IsSymplecticArthurPair (ψ.block 1) (ψ.block 0) :=
    isSymplecticArthurPair_symm.mp hsp01
  have hgen0 : mokArthurSignChar ψ rn (arthurGen 0) = -1 := by
    rw [(mokArthurSignChar_laws ψ rn).1 hsymm 0, Fin.prod_univ_two, arthurCrossPairSign_self,
      one_mul]
    have hodd : Odd (min (ψ.block 0).sl2Dim (ψ.block 1).sl2Dim) := by
      change Odd (min 2 1); exact ⟨0, by decide⟩
    rw [(mokArthurSignChar_laws ψ rn).2.2.2.2 0 1 hsp01 hodd]
    rfl
  have hgen1 : mokArthurSignChar ψ rn (arthurGen 1) = -1 := by
    rw [(mokArthurSignChar_laws ψ rn).1 hsymm 1, Fin.prod_univ_two, arthurCrossPairSign_self,
      mul_one]
    have hodd : Odd (min (ψ.block 1).sl2Dim (ψ.block 0).sl2Dim) := by
      change Odd (min 1 2); exact ⟨0, by decide⟩
    rw [(mokArthurSignChar_laws ψ rn).2.2.2.2 1 0 hsp10 hodd]
    rfl
  have hne_desc : mokArthurSignCharDescend ψ rn ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun f : arthurCentralQuot (Fin 2) →* ℤˣ ↦
      f (QuotientGroup.mk (arthurGen 0))) h
    simp only [mokArthurSignCharDescend_mk, MonoidHom.one_apply, hgen0] at h0
    exact intUnit_neg_one_ne_one h0
  have hinj : Set.InjOn
      (fun b : Bool ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
      ((Finset.univ : Finset Bool) : Set Bool) := fun b₁ _ b₂ _ heq ↦ by
    have heq' := signCharToComplex_injective heq
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd heq'.symm hne_desc
    · exact absurd heq' hne_desc
    · rfl
  have hinv := (localEndoscopicCharSum_fourier_inversion (Finset.univ : Finset Bool)
      (fun b ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
      (fun b ↦ if b then θm else θp)
      (signCharToComplex (mokArthurSignCharDescend ψ rn))).2.2 hinj true (Finset.mem_univ true) rfl
  have hinv' :
      ((Fintype.card (arthurCentralQuot (Fin 2)) : ℂ)⁻¹) *
        ∑ q : arthurCentralQuot (Fin 2),
          ((mokArthurSignCharDescend ψ rn q : ℤ) : ℂ) *
            localEndoscopicCharSum (Finset.univ : Finset Bool)
              (fun b ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
              (fun b ↦ if b then θm else θp) q = θm := by
    have hinv_simp :
        ((Fintype.card (arthurCentralQuot (Fin 2)) : ℂ)⁻¹) *
          ∑ q : arthurCentralQuot (Fin 2),
            ((signCharToComplex (mokArthurSignCharDescend ψ rn) q : ℂˣ) : ℂ)⁻¹ *
              localEndoscopicCharSum (Finset.univ : Finset Bool)
                (fun b ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
                (fun b ↦ if b then θm else θp) q = θm := by
      simpa [smul_eq_mul] using hinv
    calc ((Fintype.card (arthurCentralQuot (Fin 2)) : ℂ)⁻¹) *
            ∑ q : arthurCentralQuot (Fin 2),
              ((mokArthurSignCharDescend ψ rn q : ℤ) : ℂ) *
                localEndoscopicCharSum (Finset.univ : Finset Bool)
                  (fun b ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
                  (fun b ↦ if b then θm else θp) q
        = ((Fintype.card (arthurCentralQuot (Fin 2)) : ℂ)⁻¹) *
            ∑ q : arthurCentralQuot (Fin 2),
              ((signCharToComplex (mokArthurSignCharDescend ψ rn) q : ℂˣ) : ℂ)⁻¹ *
                localEndoscopicCharSum (Finset.univ : Finset Bool)
                  (fun b ↦ signCharToComplex (if b then mokArthurSignCharDescend ψ rn else 1))
                  (fun b ↦ if b then θm else θp) q := by
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [(signCharToComplex_properties (mokArthurSignCharDescend ψ rn) q).2.2.1]
          rfl
      _ = θm := hinv_simp
  exact ⟨ψ, rn, by change (∑ i : Fin 2, (ψ.block i).totalDim) = 3; rw [Fin.sum_univ_two]; rfl,
    by rw [card_arthurCompGroup, Fintype.card_fin]; norm_num,
    by rw [(card_arthurCentralQuot (Fin 2)).2.2.1, Fintype.card_fin]; norm_num,
    hgen0, hgen1, mokArthurSignChar_centralElem ψ rn, hinv'⟩

/-- **Concrete Rank-2 Archimedean Weyl-Character Transfer Witness** (`U(1) × U(1) ↪ U(2)`):
verifies exact agreement of `localEndoscopicCharSum` with `arthurEndoscopicPacketTrace` and the
explicit `(1, 1)`-shuffle Weyl-character transfer formula for every dominant weight of `U(2)`. -/
private example (d : TauCeti.DominantWeight 2) (θ₁ θ₂ : Fin 1 → ℝ) :
    localEndoscopicCharSum ({()} : Finset Unit)
        (fun _ ↦ signCharToComplex (boolSignChar 1 (fun _ ↦ true)))
        (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) 1 =
      endoscopicCrossVandermonde θ₁ θ₂ * compactWeylCharacter d (Fin.append θ₁ θ₂) ∧
    ((Fintype.card (Fin 1 → ℤˣ) : ℂ)⁻¹) *
      ∑ s : Fin 1 → ℤˣ,
        ((boolSignChar 1 (fun _ ↦ true) s : ℤ) : ℂ) *
          localEndoscopicCharSum ({()} : Finset Unit)
            (fun _ ↦ signCharToComplex (boolSignChar 1 (fun _ ↦ true)))
            (fun _ ↦ endoscopicCharacterTransfer d θ₁ θ₂) s =
      endoscopicCharacterTransfer d θ₁ θ₂ := by
  have h := localEndoscopicCharSum_archimedean_weyl_transfer d (fun _ ↦ true) (fun _ ↦ true) θ₁ θ₂
  exact ⟨h.2.1, by simpa using h.2.2⟩

end NonVacuityWitnesses

end PaperLib.Transfer.EndoscopicArthurPacket
