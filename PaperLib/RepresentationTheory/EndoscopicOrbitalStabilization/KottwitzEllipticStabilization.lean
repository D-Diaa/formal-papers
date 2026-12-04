/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.TwistedTraceComparison
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.CyclotomicUnitaryRealization
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.EllipticEndoscopicIdentity
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.KottwitzTamagawaRatio
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.PrestabilizationKappaSum
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.UnitaryDualCenter
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Elliptic Stabilization for Unitary Groups and Twisted Base Change

Integrates `UnitaryDualCenter`, `KottwitzTamagawaRatio`, `PrestabilizationKappaSum`,
`EllipticEndoscopicIdentity`, `BruhatTits.unitaryGroup`, and `TwistedTraceComparison` to prove
Kottwitz's elliptic stabilization identity unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Pontryagin duality bridges and per-class stabilization**: constructs explicit group
   isomorphisms `unitaryKappaMulEquivDualObs` (`UnitaryKappaGroup r ≃* (unitaryObstructionGroup r
   →* ℂˣ)`) and `twistedSignMulEquivDualObs`, and combines pre-stabilization with Kottwitz
   Lemma 9.7 to prove `kottwitzEllipticStabilization_perClass` and
   `twistedEllipticStabilization_perClass`.
2. **Global elliptic stabilization**: sums over finite collections of strongly regular elliptic
   stable classes to prove `kottwitzEllipticStabilization_global` for $U_{E/F}(n)$ and
   `twistedEllipticStabilization_global` for $(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta)$.
3. **Strong-induction recovery of $ST_{\mathrm{ell}}^{U^*(n)}$**: defines
   `inductiveStableUnitaryTrace` by strong recursion on rank $n$, proves it equals the direct
   stable sum on matching data (`inductiveStableUnitaryTrace_eq_stable`), extends stabilization to
   inner forms (`kottwitzEllipticStabilization_innerForm`), and establishes the twisted base-change
   comparison (`twistedEllipticStabilization_inductive`) alongside a bridge to
   `ConjugateSelfDualBaseChange.StabilizedTraceComparison`.
4. **End-to-end $U(2)$ witnesses on `BruhatTits.unitaryGroup`**: over the quadratic number field
   $E = \mathrm{CyclotomicField}\,4\,\mathbb{Q} / \mathbb{Q}$, constructs genuine unitary
   matrices in both quasi-split $U(1, 1)$ (`diag(1, -1)`) and compact $U(2, 0)$ (`1`), proves
   stable conjugacy vs rational non-conjugacy at inert primes $p \in \{3, 7\}$, evaluates genuine
   Dirac Bochner orbital integrals via `groupOrbitalIntegral_dirac_mk`, verifies $28 = 24 + 4$
   end-to-end on both inner forms, and provides negative sharpness witnesses.
-/

public section

open scoped BigOperators Matrix MatrixGroups
open MeasureTheory

namespace AutomorphicForm

/-! ### 1. Pontryagin Duality Bridges and Per-Class Stabilization -/

section PerClassStabilization

private def signBitPairing (ε δ : ℤˣ) : ℂˣ :=
  if ε = -1 then Units.map (Int.castRingHom ℂ).toMonoidHom δ else 1

private lemma signBitPairing_one_left (δ : ℤˣ) : signBitPairing 1 δ = 1 := by
  have h : (1 : ℤˣ) ≠ -1 := by decide
  simp [signBitPairing, h]

private lemma signBitPairing_neg_one_left (δ : ℤˣ) :
    signBitPairing (-1) δ = Units.map (Int.castRingHom ℂ).toMonoidHom δ := by
  simp [signBitPairing]

private lemma signBitPairing_mul_left (ε₁ ε₂ δ : ℤˣ) :
    signBitPairing (ε₁ * ε₂) δ = signBitPairing ε₁ δ * signBitPairing ε₂ δ := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or δ with rfl | rfl <;>
    simp [signBitPairing]

private lemma signBitPairing_mul_right (ε δ₁ δ₂ : ℤˣ) :
    signBitPairing ε (δ₁ * δ₂) = signBitPairing ε δ₁ * signBitPairing ε δ₂ := by
  by_cases hε : ε = -1
  · subst hε; simp [signBitPairing, map_mul]
  · simp [signBitPairing, hε]

private lemma signBitPairing_one_right (ε : ℤˣ) : signBitPairing ε 1 = 1 := by
  by_cases hε : ε = -1 <;> simp [signBitPairing, hε]

private def twistedSignPairingHom {r : ℕ} (s : Fin r → ℤˣ) : (Fin r → ℤˣ) →* ℂˣ where
  toFun x := ∏ i : Fin r, signBitPairing (s i) (x i)
  map_one' := by simp [signBitPairing_one_right]
  map_mul' x y := by simp [signBitPairing_mul_right, Finset.prod_mul_distrib]

private lemma twistedSignPairingHom_mul {r : ℕ} (s₁ s₂ : Fin r → ℤˣ) :
    twistedSignPairingHom (s₁ * s₂) = twistedSignPairingHom s₁ * twistedSignPairingHom s₂ := by
  ext x; simp [twistedSignPairingHom, signBitPairing_mul_left, Finset.prod_mul_distrib]

/-- Canonical isomorphism $(\mathrm{Fin}\,r \to \mathbb{Z}^\times) \simeq^*
((\mathrm{Fin}\,r \to \mathbb{Z}^\times) \to^* \mathbb{C}^\times)$. -/
noncomputable def twistedSignMulEquivDualObs (r : ℕ) :
    (Fin r → ℤˣ) ≃* ((Fin r → ℤˣ) →* ℂˣ) := by
  let hom : (Fin r → ℤˣ) →* ((Fin r → ℤˣ) →* ℂˣ) :=
    { toFun := twistedSignPairingHom
      map_one' := by ext x; simp [twistedSignPairingHom, signBitPairing_one_left]
      map_mul' := twistedSignPairingHom_mul }
  have hinj : Function.Injective hom := by
    intro s₁ s₂ hEq
    funext i
    let eᵢ : Fin r → ℤˣ := fun j ↦ if j = i then -1 else 1
    have hval := congrArg (fun f : (Fin r → ℤˣ) →* ℂˣ ↦ (f eᵢ : ℂ)) hEq
    have hprod (s : Fin r → ℤˣ) :
        (hom s eᵢ : ℂ) = if s i = -1 then (-1 : ℂ) else 1 := by
      change ((∏ j : Fin r, signBitPairing (s j) (eᵢ j) : ℂˣ) : ℂ) = _
      rw [Units.coe_prod, Finset.prod_eq_single i]
      · by_cases hs : s i = -1 <;> simp [eᵢ, signBitPairing, hs]
      · intro j _ hj; simp [eᵢ, hj, signBitPairing_one_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod s₁, hprod s₂] at hval
    rcases Int.units_eq_one_or (s₁ i) with h1 | hm1 <;>
      rcases Int.units_eq_one_or (s₂ i) with h2 | hm2
    · exact h1.trans h2.symm
    · simp [h1, hm2] at hval; norm_num at hval
    · simp [hm1, h2] at hval; norm_num at hval
    · exact hm1.trans hm2.symm
  have hbij : Function.Bijective hom := by
    refine (Fintype.bijective_iff_injective_and_card hom).mpr ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_twistedObstructionGroup, natCard_dual_twistedObstructionGroup]
  exact MulEquiv.ofBijective hom hbij

theorem twistedSignMulEquivDualObs_apply (r : ℕ) (s x : Fin r → ℤˣ) :
    twistedSignMulEquivDualObs r s x =
      ∏ i : Fin r, (if s i = -1 then Units.map (Int.castRingHom ℂ).toMonoidHom (x i) else 1) :=
  (rfl)

private def unitaryKappaPairingHom {r : ℕ} (s : Fin r → ℤˣ) :
    unitaryObstructionGroup r →* ℂˣ :=
  (twistedSignPairingHom s).comp (unitaryObstructionGroup r).subtype

private lemma unitaryKappaPairingHom_const {r : ℕ} (ε : ℤˣ) :
    unitaryKappaPairingHom (Function.const (Fin r) ε) = 1 := by
  refine MonoidHom.ext fun x ↦ ?_
  change ∏ i : Fin r, signBitPairing ε (x.1 i) = 1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [signBitPairing_one_left]
  · simp_rw [signBitPairing_neg_one_left]
    rw [← map_prod, mem_unitaryObstructionGroup_iff.mp x.2, map_one]

private def unitaryKappaPreHom (r : ℕ) :
    (Fin r → ℤˣ) →* (unitaryObstructionGroup r →* ℂˣ) where
  toFun := unitaryKappaPairingHom
  map_one' := by ext x; simp [unitaryKappaPairingHom, twistedSignPairingHom,
    signBitPairing_one_left]
  map_mul' s₁ s₂ := by
    ext x
    simp [unitaryKappaPairingHom, twistedSignPairingHom_mul]

private lemma diagSignSubgroup_le_ker (r : ℕ) :
    diagSignSubgroup r ≤ (unitaryKappaPreHom r).ker := by
  intro s hs
  rcases mem_diagSignSubgroup_iff.mp hs with ⟨ε, rfl⟩
  exact unitaryKappaPairingHom_const ε

/-- Canonical homomorphism from `UnitaryKappaGroup r` to the dual character group
`unitaryObstructionGroup r →* ℂˣ`. -/
def unitaryKappaToDualObs (r : ℕ) :
    UnitaryKappaGroup r →* (unitaryObstructionGroup r →* ℂˣ) :=
  QuotientGroup.lift (diagSignSubgroup r) (unitaryKappaPreHom r) (diagSignSubgroup_le_ker r)

theorem unitaryKappaToDualObs_mk (r : ℕ) (s : Fin r → ℤˣ) (x : unitaryObstructionGroup r) :
    unitaryKappaToDualObs r (QuotientGroup.mk s) x = twistedSignMulEquivDualObs r s x.1 := (rfl)

/-- **Canonical Pontryagin duality isomorphism**
`UnitaryKappaGroup r ≃* (unitaryObstructionGroup r →* ℂˣ)` for every $r \ge 1$. -/
noncomputable def unitaryKappaMulEquivDualObs {r : ℕ} (hr : 1 ≤ r) :
    UnitaryKappaGroup r ≃* (unitaryObstructionGroup r →* ℂˣ) := by
  have hinj : Function.Injective (unitaryKappaToDualObs r) := by
    intro κ₁ κ₂ hEq
    obtain ⟨s₁, rfl⟩ := QuotientGroup.mk_surjective κ₁
    obtain ⟨s₂, rfl⟩ := QuotientGroup.mk_surjective κ₂
    rw [← div_eq_one, ← map_div] at hEq
    rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff, mem_diagSignSubgroup_iff_const]
    let s := s₁ * s₂⁻¹
    have hs1 : unitaryKappaPairingHom s = 1 := by
      have hdiv : (QuotientGroup.mk s₁ : UnitaryKappaGroup r) / QuotientGroup.mk s₂ =
          QuotientGroup.mk s := by
        rw [div_eq_mul_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      rw [hdiv] at hEq
      exact hEq
    refine ⟨s ⟨0, hr⟩, funext fun i ↦ ?_⟩
    by_cases hi : i = ⟨0, hr⟩
    · subst hi; rfl
    · let x : Fin r → ℤˣ := fun j ↦ if j = ⟨0, hr⟩ ∨ j = i then -1 else 1
      have hxmem : x ∈ unitaryObstructionGroup r := by
        rw [mem_unitaryObstructionGroup_iff]
        have hpair : ∀ j ∈ (Finset.univ : Finset (Fin r)),
            x j = if j ∈ ({⟨0, hr⟩, i} : Finset (Fin r)) then (-1 : ℤˣ) else 1 := by
          intro j _; simp [x, Finset.mem_insert, Finset.mem_singleton]
        rw [Finset.prod_congr rfl hpair, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_pair (Ne.symm hi)]
        decide
      have hval := congrArg (fun f : unitaryObstructionGroup r →* ℂˣ ↦ (f ⟨x, hxmem⟩ : ℂ)) hs1
      have hprod :
          (unitaryKappaPairingHom s ⟨x, hxmem⟩ : ℂ) =
            (if s ⟨0, hr⟩ = -1 then (-1 : ℂ) else 1) *
              (if s i = -1 then (-1 : ℂ) else 1) := by
        change ((∏ j : Fin r, signBitPairing (s j) (x j) : ℂˣ) : ℂ) = _
        rw [Units.coe_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hr⟩)]
        have himem : i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r) :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ himem, Finset.prod_eq_one, mul_one]
        · have hx0 : x ⟨0, hr⟩ = -1 := by simp [x]
          have hxi : x i = -1 := by simp [x]
          rw [hx0, hxi]
          by_cases h0 : s ⟨0, hr⟩ = -1 <;> by_cases h1 : s i = -1 <;>
            simp [signBitPairing, h0, h1]
        · intro j hj
          have hj1 : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ ⟨0, hr⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hxj : x j = 1 := by simp [x, hj0, hj1]
          rw [hxj, signBitPairing_one_right, Units.val_one]
      rw [hprod, MonoidHom.one_apply, Units.val_one] at hval
      rcases Int.units_eq_one_or (s ⟨0, hr⟩) with h0 | h0 <;>
        rcases Int.units_eq_one_or (s i) with h1 | h1
      · exact h1.trans h0.symm
      · simp [h0, h1] at hval; norm_num at hval
      · simp [h0, h1] at hval; norm_num at hval
      · exact h1.trans h0.symm
  have hbij : Function.Bijective (unitaryKappaToDualObs r) := by
    refine (Fintype.bijective_iff_injective_and_card (unitaryKappaToDualObs r)).mpr ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_unitaryKappaGroup hr, natCard_dual_unitaryObstructionGroup hr]
  exact MulEquiv.ofBijective (unitaryKappaToDualObs r) hbij

theorem unitaryKappaMulEquivDualObs_apply {r : ℕ} (hr : 1 ≤ r) (κ : UnitaryKappaGroup r) :
    unitaryKappaMulEquivDualObs hr κ = unitaryKappaToDualObs r κ := (rfl)

/-- Adelic $\kappa$-orbital integral indexed directly by $\kappa \in \mathrm{UnitaryKappaGroup}\,r$
via `unitaryKappaToDualObs`. -/
def unitaryClassKappaOrbital {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)] {r : ℕ}
    (S : Finset V) (inv : ∀ v : V, C v → unitaryObstructionGroup r)
    (orb : ∀ v : V, C v → ℂ) (κ : UnitaryKappaGroup r) : ℂ :=
  adelicKappaOrbital S inv orb (unitaryKappaToDualObs r κ)

theorem unitaryClassKappaOrbital_def {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)] {r : ℕ}
    (S : Finset V) (inv : ∀ v : V, C v → unitaryObstructionGroup r)
    (orb : ∀ v : V, C v → ℂ) (κ : UnitaryKappaGroup r) :
    unitaryClassKappaOrbital S inv orb κ =
      adelicKappaOrbital S inv orb (unitaryKappaToDualObs r κ) := (rfl)

@[simp]
theorem unitaryClassKappaOrbital_one {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)] {r : ℕ}
    (S : Finset V) (inv : ∀ v : V, C v → unitaryObstructionGroup r)
    (orb : ∀ v : V, C v → ℂ) :
    unitaryClassKappaOrbital S inv orb 1 = ∏ v ∈ S, ∑ c : C v, orb v c := by
  simp [unitaryClassKappaOrbital_def]

/-- Adelic $\kappa$-orbital integral indexed directly by sign vectors
`s : Fin r → ℤˣ` via `twistedSignMulEquivDualObs` in the twisted $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
\theta)$ setting. -/
noncomputable def twistedClassKappaOrbital {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {r : ℕ} (S : Finset V) (inv : ∀ v : V, C v → (Fin r → ℤˣ))
    (orb : ∀ v : V, C v → ℂ) (s : Fin r → ℤˣ) : ℂ :=
  adelicKappaOrbital S inv orb (twistedSignMulEquivDualObs r s)

theorem twistedClassKappaOrbital_def {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)]
    {r : ℕ} (S : Finset V) (inv : ∀ v : V, C v → (Fin r → ℤˣ))
    (orb : ∀ v : V, C v → ℂ) (s : Fin r → ℤˣ) :
    twistedClassKappaOrbital S inv orb s =
      adelicKappaOrbital S inv orb (twistedSignMulEquivDualObs r s) := (rfl)

@[simp]
theorem twistedClassKappaOrbital_one {V : Type*} {C : V → Type*} [∀ v, Fintype (C v)] {r : ℕ}
    (S : Finset V) (inv : ∀ v : V, C v → (Fin r → ℤˣ)) (orb : ∀ v : V, C v → ℂ) :
    twistedClassKappaOrbital S inv orb 1 = ∏ v ∈ S, ∑ c : C v, orb v c := by
  simp [twistedClassKappaOrbital_def]

private lemma mk_indicatorSign_compl {r : ℕ} (I : Finset (Fin r)) :
    QuotientGroup.mk (fun i ↦ if i ∈ Iᶜ then (1 : ℤˣ) else -1) =
      (QuotientGroup.mk (fun i ↦ if i ∈ I then (1 : ℤˣ) else -1) : UnitaryKappaGroup r) := by
  rw [QuotientGroup.eq, mem_diagSignSubgroup_iff_const]
  refine ⟨-1, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ I <;> simp [hi]

/-- **Per-class Kottwitz elliptic stabilization for $U_{E/F}(n)$**:
for a strongly regular elliptic stable class with block ranks `deg : Fin r → ℕ` ($\sum d_i = n$)
and matching endoscopic transfers satisfying $\Delta_S = 1$ and $\Delta_S \, O^{\kappa, S} = SO_H$,
$$2^r \, \mathcal{C}_S(\mathrm{inv}, O)
= \iota(U(n), U(n))\bigl(\tau(U(n))\, SO_{\mathrm{prin}}\bigr)
  + \sum_{q \in \mathcal{P}_{\mathrm{unord}}(n)} \iota(U(n), U(q_1)\times U(q_2))
    \sum_{I \in \mathcal{P}_{\deg}(q_1)} \tau(U(q_1)\times U(q_2))\, SO_{q, I}.$$ -/
theorem kottwitzEllipticStabilization_perClass (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n r : ℕ} (hr : 1 ≤ r) {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) {V : Type*} (S : Finset V)
    {C : V → Type*} [∀ v, Fintype (C v)] (inv : ∀ v : V, C v → unitaryObstructionGroup r)
    (orb : ∀ v : V, C v → ℂ)
    (deltaPrin : ℂ) (hDeltaPrin : deltaPrin = 1) (soPrin : ℂ)
    (hMatchPrin : deltaPrin * unitaryClassKappaOrbital S inv orb 1 = soPrin)
    (deltaEndo : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      EndoscopicPartitionOver deg q.1.1 → ℂ)
    (hDeltaEndo : ∀ q I, deltaEndo q I = 1)
    (soEndo : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      EndoscopicPartitionOver deg q.1.1 → ℂ)
    (hMatchEndo : ∀ q I, deltaEndo q I * unitaryClassKappaOrbital S inv orb
        (QuotientGroup.mk (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1)) = soEndo q I) :
    ((1 : ℚ) * ((2 : ℚ) ^ r) : ℂ) * adelicCoherentRationalSum S inv orb =
      (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
          ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soPrin) +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver deg q.1.1,
              (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo q I := by
  have hn : 1 ≤ n := by
    have hle := Finset.single_le_sum (f := deg) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    exact le_trans (hdeg ⟨0, hr⟩) (hle.trans_eq hsum)
  have hpre := unitaryPrestabilization_kappa_sum F E hdegEF ιE hn hr S inv orb
  have hequiv :
      ∑ κ : unitaryObstructionGroup r →* ℂˣ, adelicKappaOrbital S inv orb κ =
        ∑ κ : UnitaryKappaGroup r, unitaryClassKappaOrbital S inv orb κ :=
    (Equiv.sum_comp (unitaryKappaMulEquivDualObs hr).toEquiv _).symm
  rw [hequiv] at hpre
  let Φ : ℕ → ℕ → Finset (Fin r) → ℂ := fun _ _ I ↦
    unitaryClassKappaOrbital S inv orb (QuotientGroup.mk fun i ↦ if i ∈ I then 1 else -1)
  have hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ := fun a b I ↦ by
    simp only [Φ]; rw [mk_indicatorSign_compl I]
  have hkap_eq : ∀ κ : UnitaryKappaGroup r,
      kappaPartitionEval deg Φ hΦ κ = unitaryClassKappaOrbital S inv orb κ := fun κ ↦ by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective κ
    rw [kappaPartitionEval_mk, signPartitionEval_def]
    simp only [Φ]; congr 1; apply congrArg QuotientGroup.mk; ext i
    rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs]
  have hcancel := (ellipticEndoscopicIdentity_tamagawa_cancel F E hdegEF ιE hr hdeg hsum Φ hΦ).2
  have hcancelC := congrArg (fun z : ℂ ↦ (unitaryTamagawa F E hdegEF ιE n : ℂ) * z) hcancel
  have hprin_val : Φ n 0 Finset.univ = soPrin := by
    have h1 : (QuotientGroup.mk (fun _ : Fin r ↦ (1 : ℤˣ)) : UnitaryKappaGroup r) = 1 := rfl
    simp only [Φ, Finset.mem_univ, ↓reduceIte, h1]; rw [← hMatchPrin, hDeltaPrin, one_mul]
  have hEndo_val : ∀ (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
      (I : EndoscopicPartitionOver deg q.1.1), Φ q.1.1 q.1.2 I.1 = soEndo q I := fun q I ↦ by
    simp only [Φ]; rw [← hMatchEndo q I, hDeltaEndo q I, one_mul]
  have hsum_kap : ∑ κ : UnitaryKappaGroup r, kappaPartitionEval deg Φ hΦ κ =
      ∑ κ : UnitaryKappaGroup r, unitaryClassKappaOrbital S inv orb κ :=
    Finset.sum_congr rfl fun κ _ ↦ hkap_eq κ
  rw [hsum_kap] at hcancelC
  rw [hpre, ← hcancelC, mul_add, Finset.mul_sum]
  simp only [Rat.smul_def]
  congr 1
  · rw [hprin_val]; ring
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have htau0 : (unitaryTamagawa F E hdegEF ιE n : ℂ) ≠ 0 := by
      rw [unitaryTamagawa_eq_two F E hdegEF ιE hn]; norm_num
    rw [Finset.sum_congr rfl (fun I _ ↦ hEndo_val q I), ← Finset.mul_sum]
    push_cast; field_simp [htau0]

/-- **Per-class Kottwitz twisted elliptic stabilization for $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
\theta)$**: decomposes $2^r \, \mathcal{C}_S(\mathrm{inv}, O)$ into the standard $(n, 0)$ transfer
($\iota_{\mathrm{tw}} = 1/2$), the twisted $(0, n)$ transfer ($\iota_{\mathrm{tw}} = 1/2$), and
all ordered proper splits $(n_1, n_2) \in \mathcal{P}_{\mathrm{ord}}(n)$ ($\iota_{\mathrm{tw}} =
1/4$). -/
theorem twistedEllipticStabilization_perClass (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n r : ℕ} (hr : 1 ≤ r) {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) {V : Type*} (S : Finset V)
    {C : V → Type*} [∀ v, Fintype (C v)] (inv : ∀ v : V, C v → (Fin r → ℤˣ))
    (orb : ∀ v : V, C v → ℂ)
    (deltaStd : ℂ) (hDeltaStd : deltaStd = 1) (soStd : ℂ)
    (hMatchStd : deltaStd * twistedClassKappaOrbital S inv orb 1 = soStd)
    (deltaTw : ℂ) (hDeltaTw : deltaTw = 1) (soTw : ℂ)
    (hMatchTw : deltaTw * twistedClassKappaOrbital S inv orb (Function.const (Fin r) (-1)) = soTw)
    (deltaEndo : ∀ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
      EndoscopicPartitionOver deg p.1.1 → ℂ)
    (hDeltaEndo : ∀ p I, deltaEndo p I = 1)
    (soEndo : ∀ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
      EndoscopicPartitionOver deg p.1.1 → ℂ)
    (hMatchEndo : ∀ p I, deltaEndo p I * twistedClassKappaOrbital S inv orb
        (fun i ↦ if i ∈ I.1 then 1 else -1) = soEndo p I) :
    ((1 : ℚ) * ((2 : ℚ) ^ r) : ℂ) * adelicCoherentRationalSum S inv orb =
      (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
          ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soStd) +
        (twistedResGLEndoscopicCoeff F E hdegEF ιE 0 n : ℂ) *
          ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soTw) +
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver deg p.1.1,
              (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo p I := by
  have hn : 1 ≤ n := by
    have hle := Finset.single_le_sum (f := deg) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    exact le_trans (hdeg ⟨0, hr⟩) (hle.trans_eq hsum)
  have hpre := twistedPrestabilization_kappa_sum F E hdegEF ιE hn r S inv orb
  have hequiv :
      ∑ κ : (Fin r → ℤˣ) →* ℂˣ, adelicKappaOrbital S inv orb κ =
        ∑ s : Fin r → ℤˣ, twistedClassKappaOrbital S inv orb s :=
    (Equiv.sum_comp (twistedSignMulEquivDualObs r).toEquiv _).symm
  rw [hequiv] at hpre
  let e := twistedKappaEquivOrderedSplit hr hdeg hsum
  have hsum_e :
      ∑ s : Fin r → ℤˣ, twistedClassKappaOrbital S inv orb s =
        twistedClassKappaOrbital S inv orb 1 +
          twistedClassKappaOrbital S inv orb (Function.const (Fin r) (-1)) +
          ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
            ∑ I : EndoscopicPartitionOver deg p.1.1,
              twistedClassKappaOrbital S inv orb (fun i ↦ if i ∈ I.1 then 1 else -1) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma,
      e.symm_apply_eq.mpr (twistedKappaEquivOrderedSplit_one hr hdeg hsum).symm,
      e.symm_apply_eq.mpr (twistedKappaEquivOrderedSplit_neg_one hr hdeg hsum).symm, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
    dsimp only [e]; rw [twistedKappaEquivOrderedSplit_symm_inr_inr]
  have htamGL : (twistedResGLTamagawa F E hdegEF ιE n : ℂ) = 1 := by
    rw [twistedResGLTamagawa_eq_one F E hdegEF ιE hn]; norm_num
  have htamU : (unitaryTamagawa F E hdegEF ιE n : ℂ) = 2 := by
    rw [unitaryTamagawa_eq_two F E hdegEF ιE hn]; norm_num
  have hL : (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) = 1 / 2 := by
    rw [twistedResGLEndoscopicCoeff_principal_left F E hdegEF ιE hn]; norm_num
  have hR : (twistedResGLEndoscopicCoeff F E hdegEF ιE 0 n : ℂ) = 1 / 2 := by
    rw [twistedResGLEndoscopicCoeff_principal_right F E hdegEF ιE hn]; norm_num
  have hStd : twistedClassKappaOrbital S inv orb 1 = soStd := by
    rw [← hMatchStd, hDeltaStd, one_mul]
  have hTw : twistedClassKappaOrbital S inv orb (Function.const (Fin r) (-1)) = soTw := by
    rw [← hMatchTw, hDeltaTw, one_mul]
  rw [hpre, htamGL, one_mul, hsum_e, hStd, hTw, hL, hR, htamU]
  have hproper :
      ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          ∑ I : EndoscopicPartitionOver deg p.1.1,
            twistedClassKappaOrbital S inv orb (fun i ↦ if i ∈ I.1 then 1 else -1) =
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver deg p.1.1,
              (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo p I := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) = 1 / 4 := by
      rw [twistedResGLEndoscopicCoeff_proper F E hdegEF ιE p.2.1 p.2.2.1]; norm_num
    have ht : (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) = 4 := by
      rw [prodUnitaryTamagawa_eq_four F E hdegEF ιE p.2.1 p.2.2.1]; norm_num
    rw [hc, ht, ← Finset.mul_sum,
      show (1 / 4 : ℂ) * (4 * ∑ I : EndoscopicPartitionOver deg p.1.1, soEndo p I) =
        ∑ I : EndoscopicPartitionOver deg p.1.1, soEndo p I from by ring]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [← hMatchEndo p I, hDeltaEndo p I, one_mul]
  rw [hproper]; ring

/-- Symmetrized unordered reduction of the proper endoscopic terms in
`twistedEllipticStabilization_perClass` using
`sum_properEndoscopicSplit_eq_sum_unorderedProperSplit` when `soEndo` is symmetric under swapping
`(n₁, n₂) ↔ (n₂, n₁)` and `I ↔ Iᶜ`. -/
theorem twistedEllipticStabilization_perClass_unordered (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n r : ℕ} {deg : Fin r → ℕ}
    (hsum : ∑ i, deg i = n)
    (soEndo : ℕ → ℕ → Finset (Fin r) → ℂ)
    (hSym : ∀ n₁ n₂ I, soEndo n₁ n₂ I = soEndo n₂ n₁ Iᶜ) :
    ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
        (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
          ∑ I : EndoscopicPartitionOver deg p.1.1,
            (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo p.1.1 p.1.2 I.1 =
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
          ∑ I : EndoscopicPartitionOver deg q.1.1,
            (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo q.1.1 q.1.2 I.1 := by
  let G : ℕ → ℕ → ℂ := fun a b ↦
    if h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n then
      (prodUnitaryTamagawa F E hdegEF ιE a b : ℂ) *
        ∑ I : EndoscopicPartitionOver deg a, soEndo a b I.1
    else 0
  have hG_pos : ∀ {a b : ℕ} (h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n),
      G a b = (prodUnitaryTamagawa F E hdegEF ιE a b : ℂ) *
        ∑ I : EndoscopicPartitionOver deg a, soEndo a b I.1 :=
    fun h ↦ dite_eq_left_of_eq_true (eq_true h)
  have hG_sym : ∀ a b, G a b = G b a := fun a b ↦ by
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n
    · have h' : 1 ≤ b ∧ 1 ≤ a ∧ b + a = n := ⟨h.2.1, h.1, by omega⟩
      rw [hG_pos h, hG_pos h']
      have htam1 : (prodUnitaryTamagawa F E hdegEF ιE a b : ℂ) = 4 := by
        rw [prodUnitaryTamagawa_eq_four F E hdegEF ιE h.1 h.2.1]; norm_num
      have htam2 : (prodUnitaryTamagawa F E hdegEF ιE b a : ℂ) = 4 := by
        rw [prodUnitaryTamagawa_eq_four F E hdegEF ιE h.2.1 h.1]; norm_num
      rw [htam1, htam2]
      congr 1
      let eI : EndoscopicPartitionOver deg a ≃ EndoscopicPartitionOver deg b :=
        { toFun := fun I ↦ ⟨I.1ᶜ, by
            have := (subsetRankSum_add_compl deg I.1).trans hsum; have := I.2; omega⟩
          invFun := fun J ↦ ⟨J.1ᶜ, by
            have := (subsetRankSum_add_compl deg J.1).trans hsum; have := J.2; omega⟩
          left_inv := fun _ ↦ by ext1; simp
          right_inv := fun _ ↦ by ext1; simp }
      rw [← Equiv.sum_comp eI.symm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      change soEndo a b J.1ᶜ = soEndo b a J.1
      rw [hSym a b J.1ᶜ, compl_compl]
    · have h' : ¬ (1 ≤ b ∧ 1 ≤ a ∧ b + a = n) := fun hb ↦ h ⟨hb.2.1, hb.1, by omega⟩
      dsimp only [G]
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  have hsym := ConjugateSelfDualBaseChange.sum_properEndoscopicSplit_eq_sum_unorderedProperSplit
    n G hG_sym
  have hL :
      ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver deg p.1.1,
              (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo p.1.1 p.1.2 I.1 =
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n, (1 / 4 : ℚ) • G p.1.1 p.1.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) = 1 / 4 := by
      rw [twistedResGLEndoscopicCoeff_proper F E hdegEF ιE p.2.1 p.2.2.1]; norm_num
    rw [hc, Rat.smul_def, hG_pos p.2, ← Finset.mul_sum]
    push_cast; rfl
  have hR :
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff n q.1.1 q.1.2 • G q.1.1 q.1.2 =
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver deg q.1.1,
              (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo q.1.1 q.1.2 I.1 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq1 : 1 ≤ q.1.1 := by have := q.2.1; have := q.2.2.1; omega
    rw [Rat.smul_def, hG_pos ⟨hq1, q.2.1, q.2.2.2⟩, Finset.mul_sum]
    congr 1
    rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_eq q.2.2.2 q.2.1 heq.symm, ← heq,
        unitaryEndoscopicCoeff_proper_eq F E hdegEF ιE q.2.1]
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_lt q.2.2.2 q.2.1 hlt,
        unitaryEndoscopicCoeff_proper_ne F E hdegEF ιE hq1 q.2.1 (Nat.ne_of_gt hlt)]
  rw [hL, hsym, hR]

end PerClassStabilization

/-! ### 2. Global Elliptic Stabilization Distributions -/

section GlobalStabilization

/-- Global elliptic distribution $I_{\mathrm{ell}}^G(f) = \sum_{\gamma_0 \in \Sigma}
\tau(T_{\gamma_0}) \, \mathcal{C}_{S(\gamma_0)}(\mathrm{inv}_{\gamma_0}, O_{\gamma_0})$
summed over a finite set of strongly regular elliptic stable classes $\Sigma$. -/
noncomputable def unitaryEllipticTrace {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ) (V : Γ → Type*)
    (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)]
    (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → unitaryObstructionGroup (r γ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ) : ℂ :=
  ∑ γ ∈ cls, ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) *
    adelicCoherentRationalSum (S γ) (inv γ) (orb γ)

theorem unitaryEllipticTrace_def {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ) (V : Γ → Type*)
    (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)] (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → unitaryObstructionGroup (r γ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ) :
    unitaryEllipticTrace cls r V C S inv orb = ∑ γ ∈ cls,
      ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) * adelicCoherentRationalSum (S γ) (inv γ) (orb γ) := (rfl)

/-- Global stable elliptic distribution $ST_{\mathrm{ell}}^{U(n)}(f^*)$ summed over `cls`. -/
noncomputable def unitaryPrincipalStableTrace (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) {Γ : Type*} (cls : Finset Γ)
    (soPrin : Γ → ℂ) : ℂ :=
  ∑ γ ∈ cls, (unitaryTamagawa F E hdegEF ιE n : ℂ) * soPrin γ

theorem unitaryPrincipalStableTrace_def (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (n : ℕ) {Γ : Type*} (cls : Finset Γ) (soPrin : Γ → ℂ) :
    unitaryPrincipalStableTrace F E hdegEF ιE n cls soPrin =
      ∑ γ ∈ cls, (unitaryTamagawa F E hdegEF ιE n : ℂ) * soPrin γ := (rfl)

/-- Global stable elliptic distribution $ST_{\mathrm{ell}}^{U(q_1) \times U(q_2)}(f^{H_q})$ on an
unordered proper endoscopic group $H_q = U(q_1) \times U(q_2)$ summed over `cls`. -/
noncomputable def prodUnitaryStableTrace (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ)
    (r : Γ → ℕ) (deg : ∀ γ : Γ, Fin (r γ) → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (soEndo : ∀ γ : Γ, EndoscopicPartitionOver (deg γ) q.1.1 → ℂ) : ℂ :=
  ∑ γ ∈ cls, ∑ I : EndoscopicPartitionOver (deg γ) q.1.1,
    (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo γ I

theorem prodUnitaryStableTrace_def (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ)
    (deg : ∀ γ : Γ, Fin (r γ) → ℕ) (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (soEndo : ∀ γ : Γ, EndoscopicPartitionOver (deg γ) q.1.1 → ℂ) :
    prodUnitaryStableTrace F E hdegEF ιE cls r deg q soEndo = ∑ γ ∈ cls,
      ∑ I : EndoscopicPartitionOver (deg γ) q.1.1,
        (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo γ I := (rfl)

/-- Global $\theta$-twisted elliptic trace $I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi)$
summed over a finite set of strongly regular $\theta$-elliptic stable classes `cls`. -/
noncomputable def twistedEllipticTrace {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ) (V : Γ → Type*)
    (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)]
    (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → (Fin (r γ) → ℤˣ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ) : ℂ :=
  ∑ γ ∈ cls, ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) *
    adelicCoherentRationalSum (S γ) (inv γ) (orb γ)

theorem twistedEllipticTrace_def {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ) (V : Γ → Type*)
    (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)] (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → (Fin (r γ) → ℤˣ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ) :
    twistedEllipticTrace cls r V C S inv orb = ∑ γ ∈ cls,
      ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) * adelicCoherentRationalSum (S γ) (inv γ) (orb γ) := (rfl)

/-- Global stable distribution on an ordered proper endoscopic split
$p = (n_1, n_2) \in \mathcal{P}_{\mathrm{ord}}(n)$. -/
noncomputable def orderedProdUnitaryStableTrace (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ)
    (r : Γ → ℕ) (deg : ∀ γ : Γ, Fin (r γ) → ℕ)
    (p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n)
    (soEndo : ∀ γ : Γ, EndoscopicPartitionOver (deg γ) p.1.1 → ℂ) : ℂ :=
  ∑ γ ∈ cls, ∑ I : EndoscopicPartitionOver (deg γ) p.1.1,
    (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo γ I

theorem orderedProdUnitaryStableTrace_def (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ)
    (deg : ∀ γ : Γ, Fin (r γ) → ℕ) (p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n)
    (soEndo : ∀ γ : Γ, EndoscopicPartitionOver (deg γ) p.1.1 → ℂ) :
    orderedProdUnitaryStableTrace F E hdegEF ιE cls r deg p soEndo = ∑ γ ∈ cls,
      ∑ I : EndoscopicPartitionOver (deg γ) p.1.1,
        (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo γ I := (rfl)

/-- **Global Kottwitz elliptic stabilization theorem for $U_{E/F}(n)$**:
$$I_{\mathrm{ell}}^G(f)
= \iota(U(n), U(n))\, ST_{\mathrm{ell}}^{U(n)}(f^*)
  + \sum_{q \in \mathcal{P}_{\mathrm{unord}}(n)}
    \iota(U(n), U(q_1) \times U(q_2))\, ST_{\mathrm{ell}}^{U(q_1) \times U(q_2)}(f^{H_q}).$$ -/
theorem kottwitzEllipticStabilization_global (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ)
    (hr : ∀ γ ∈ cls, 1 ≤ r γ) (deg : ∀ γ : Γ, Fin (r γ) → ℕ)
    (hdeg : ∀ γ ∈ cls, ∀ i, 1 ≤ deg γ i) (hsum : ∀ γ ∈ cls, ∑ i, deg γ i = n)
    (V : Γ → Type*) (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)]
    (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → unitaryObstructionGroup (r γ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ)
    (deltaPrin : Γ → ℂ) (hDeltaPrin : ∀ γ ∈ cls, deltaPrin γ = 1) (soPrin : Γ → ℂ)
    (hMatchPrin : ∀ γ ∈ cls,
      deltaPrin γ * unitaryClassKappaOrbital (S γ) (inv γ) (orb γ) 1 = soPrin γ)
    (deltaEndo : ∀ (γ : Γ) (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      EndoscopicPartitionOver (deg γ) q.1.1 → ℂ)
    (hDeltaEndo : ∀ γ ∈ cls, ∀ q I, deltaEndo γ q I = 1)
    (soEndo : ∀ (γ : Γ) (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      EndoscopicPartitionOver (deg γ) q.1.1 → ℂ)
    (hMatchEndo : ∀ γ ∈ cls, ∀ q I, deltaEndo γ q I *
        unitaryClassKappaOrbital (S γ) (inv γ) (orb γ)
          (QuotientGroup.mk (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1)) = soEndo γ q I) :
    unitaryEllipticTrace cls r V C S inv orb =
      (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
          unitaryPrincipalStableTrace F E hdegEF ιE n cls soPrin +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            prodUnitaryStableTrace F E hdegEF ιE cls r deg q (fun γ ↦ soEndo γ q) := by
  rw [unitaryEllipticTrace_def, unitaryPrincipalStableTrace_def]
  simp_rw [prodUnitaryStableTrace_def]
  have hper : ∀ γ ∈ cls,
      ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) * adelicCoherentRationalSum (S γ) (inv γ) (orb γ) =
        (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
            ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soPrin γ) +
          ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
            (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
              ∑ I : EndoscopicPartitionOver (deg γ) q.1.1,
                (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 : ℂ) * soEndo γ q I :=
    fun γ hγ ↦ kottwitzEllipticStabilization_perClass F E hdegEF ιE (hr γ hγ)
      (hdeg γ hγ) (hsum γ hγ) (S γ) (inv γ) (orb γ) (deltaPrin γ) (hDeltaPrin γ hγ)
      (soPrin γ) (hMatchPrin γ hγ) (deltaEndo γ) (hDeltaEndo γ hγ) (soEndo γ) (hMatchEndo γ hγ)
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum]

/-- **Global twisted elliptic stabilization theorem for $(\mathrm{Res}_{E/F}\mathrm{GL}_n,
\theta)$**:
$$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi)
= \frac{1}{2}\, ST_{\mathrm{ell}}^{U(n)}(\phi^+)
  + \frac{1}{2}\, ST_{\mathrm{ell}}^{U(n)}(\phi^-)
  + \sum_{p \in \mathcal{P}_{\mathrm{ord}}(n)} \frac{1}{4}\,
    ST_{\mathrm{ell}}^{U(p_1) \times U(p_2)}(\phi^p).$$ -/
theorem twistedEllipticStabilization_global (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n : ℕ} {Γ : Type*} (cls : Finset Γ) (r : Γ → ℕ)
    (hr : ∀ γ ∈ cls, 1 ≤ r γ) (deg : ∀ γ : Γ, Fin (r γ) → ℕ)
    (hdeg : ∀ γ ∈ cls, ∀ i, 1 ≤ deg γ i) (hsum : ∀ γ ∈ cls, ∑ i, deg γ i = n)
    (V : Γ → Type*) (C : ∀ γ : Γ, V γ → Type*) [∀ γ v, Fintype (C γ v)]
    (S : ∀ γ : Γ, Finset (V γ))
    (inv : ∀ γ : Γ, ∀ v : V γ, C γ v → (Fin (r γ) → ℤˣ))
    (orb : ∀ γ : Γ, ∀ v : V γ, C γ v → ℂ)
    (deltaStd : Γ → ℂ) (hDeltaStd : ∀ γ ∈ cls, deltaStd γ = 1) (soStd : Γ → ℂ)
    (hMatchStd : ∀ γ ∈ cls,
      deltaStd γ * twistedClassKappaOrbital (S γ) (inv γ) (orb γ) 1 = soStd γ)
    (deltaTw : Γ → ℂ) (hDeltaTw : ∀ γ ∈ cls, deltaTw γ = 1) (soTw : Γ → ℂ)
    (hMatchTw : ∀ γ ∈ cls,
      deltaTw γ * twistedClassKappaOrbital (S γ) (inv γ) (orb γ) (Function.const (Fin (r γ)) (-1)) =
        soTw γ)
    (deltaEndo : ∀ (γ : Γ) (p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n),
      EndoscopicPartitionOver (deg γ) p.1.1 → ℂ)
    (hDeltaEndo : ∀ γ ∈ cls, ∀ p I, deltaEndo γ p I = 1)
    (soEndo : ∀ (γ : Γ) (p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n),
      EndoscopicPartitionOver (deg γ) p.1.1 → ℂ)
    (hMatchEndo : ∀ γ ∈ cls, ∀ p I, deltaEndo γ p I *
        twistedClassKappaOrbital (S γ) (inv γ) (orb γ)
          (fun i ↦ if i ∈ I.1 then 1 else -1) = soEndo γ p I) :
    twistedEllipticTrace cls r V C S inv orb =
      (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
          unitaryPrincipalStableTrace F E hdegEF ιE n cls soStd +
        (twistedResGLEndoscopicCoeff F E hdegEF ιE 0 n : ℂ) *
          unitaryPrincipalStableTrace F E hdegEF ιE n cls soTw +
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
            orderedProdUnitaryStableTrace F E hdegEF ιE cls r deg p (fun γ ↦ soEndo γ p) := by
  rw [twistedEllipticTrace_def, unitaryPrincipalStableTrace_def, unitaryPrincipalStableTrace_def]
  simp_rw [orderedProdUnitaryStableTrace_def]
  have hper : ∀ γ ∈ cls,
      ((1 : ℚ) * ((2 : ℚ) ^ r γ) : ℂ) * adelicCoherentRationalSum (S γ) (inv γ) (orb γ) =
        (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
            ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soStd γ) +
          (twistedResGLEndoscopicCoeff F E hdegEF ιE 0 n : ℂ) *
            ((unitaryTamagawa F E hdegEF ιE n : ℂ) * soTw γ) +
          ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
            (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
              ∑ I : EndoscopicPartitionOver (deg γ) p.1.1,
                (prodUnitaryTamagawa F E hdegEF ιE p.1.1 p.1.2 : ℂ) * soEndo γ p I :=
    fun γ hγ ↦ twistedEllipticStabilization_perClass F E hdegEF ιE (hr γ hγ)
      (hdeg γ hγ) (hsum γ hγ) (S γ) (inv γ) (orb γ) (deltaStd γ) (hDeltaStd γ hγ)
      (soStd γ) (hMatchStd γ hγ) (deltaTw γ) (hDeltaTw γ hγ) (soTw γ) (hMatchTw γ hγ)
      (deltaEndo γ) (hDeltaEndo γ hγ) (soEndo γ) (hMatchEndo γ hγ)
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1 <;> rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]

end GlobalStabilization

/-! ### 3. Inductive Stable Distribution and Twisted Base-Change Comparison -/

section InductiveStabilization

/-- Strong-induction definition of the stabilized elliptic distribution
$ST_{\mathrm{ell}}^{U^*(n)}(f) = I_{\mathrm{ell}}^{U^*(n)}(f) - \sum_q \iota(U(n), H_q)\,
ST_{\mathrm{ell}}^{H_q}(f^{H_q})$ on a family of quasi-split elliptic distributions `ellU` and
proper endoscopic transfers `endoU`, defined by well-founded recursion on `n : ℕ`. -/
noncomputable def inductiveStableUnitaryTrace (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2) :
    ∀ n : ℕ, TestU n → ℂ :=
  Nat.lt_wfRel.wf.fix (C := fun n ↦ TestU n → ℂ) fun n rec f ↦
    ellU n f -
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
          (rec q.1.1 (show q.1.1 < n from by
              have h1 := q.2.1; have h2 := q.2.2.1; have h3 := q.2.2.2; omega)
              (endoU q f).1 *
            rec q.1.2 (show q.1.2 < n from by
              have h1 := q.2.1; have h2 := q.2.2.1; have h3 := q.2.2.2; omega)
              (endoU q f).2)

theorem inductiveStableUnitaryTrace_def (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2) (n : ℕ) (f : TestU n) :
    inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU n f =
      ellU n f -
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.1 (endoU q f).1 *
              inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.2
                (endoU q f).2) := by
  unfold inductiveStableUnitaryTrace
  rw [WellFounded.fix_eq]

@[simp]
theorem inductiveStableUnitaryTrace_one (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2) (f : TestU 1) :
    inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU 1 f = ellU 1 f := by
  have hempty := ConjugateSelfDualBaseChange.isEmpty_unorderedProperSplit_of_le_one (n := 1) le_rfl
  rw [inductiveStableUnitaryTrace_def]
  simp

/-- **Strong-induction recovery theorem**: if for every rank $1 \le k \le n$ the elliptic trace on
$U^*(k)$ matches the stabilized endoscopic expansion over direct stable distributions `stableU`
with $\iota(U(k), U(k)) = 1$, then `inductiveStableUnitaryTrace` recovers `stableU k` for all
$1 \le k \le n$. -/
theorem inductiveStableUnitaryTrace_eq_stable (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU stableU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2)
    {n : ℕ}
    (hStab : ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      ellU k g = (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) * stableU k g +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (stableU q.1.1 (endoU q g).1 * stableU q.1.2 (endoU q g).2)) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU k g = stableU k g := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hkn g
    rw [inductiveStableUnitaryTrace_def, hStab k hk hkn g,
      show (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) = 1 from by
        rw [unitaryEndoscopicCoeff_principal F E hdegEF ιE hk]; norm_num,
      one_mul]
    have hsub :
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
            (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
              (inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.1 (endoU q g).1 *
                inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.2
                  (endoU q g).2) =
          ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
            (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
              (stableU q.1.1 (endoU q g).1 * stableU q.1.2 (endoU q g).2) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 := q.2.1; have h2 := q.2.2.1; have h3 := q.2.2.2
      rw [ih q.1.1 (by omega) (by omega) (by omega) (endoU q g).1,
        ih q.1.2 (by omega) h1 (by omega) (endoU q g).2]
    rw [hsub]; ring

/-- **Inner-form elliptic stabilization**: for any inner form $G$ of $U^*(n)$ ($n \ge 1$) matching
$f^*$ on $U^*(n)$ and $f^{H_q}$ on proper $H_q$, $I_{\mathrm{ell}}^G(f)$ decomposes into the
inductively stabilized $ST_{\mathrm{ell}}^{U^*(n)}(f^*)$ plus proper endoscopic terms. -/
theorem kottwitzEllipticStabilization_innerForm (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU stableU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2)
    {n : ℕ} (hn : 1 ≤ n)
    (hStabQS : ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      ellU k g = (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) * stableU k g +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (stableU q.1.1 (endoU q g).1 * stableU q.1.2 (endoU q g).2))
    (ellInner : ℂ) (fStar : TestU n)
    (hMatchInner : ellInner = (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) * stableU n fStar +
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
          (stableU q.1.1 (endoU q fStar).1 * stableU q.1.2 (endoU q fStar).2)) :
    ellInner =
      (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) *
          inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU n fStar +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.1
                (endoU q fStar).1 *
              inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU q.1.2
                (endoU q fStar).2) := by
  have hrec := inductiveStableUnitaryTrace_eq_stable F E hdegEF ιE TestU ellU stableU endoU hStabQS
  rw [hMatchInner, hrec n hn le_rfl fStar]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 := q.2.1; have h2 := q.2.2.1; have h3 := q.2.2.2
  rw [hrec q.1.1 (by omega) (by omega) (endoU q fStar).1,
    hrec q.1.2 h1 (by omega) (endoU q fStar).2]

/-- **Twisted inductive stabilization and base-change identity**:
when the twisted trace matches the Kottwitz–Shelstad expansion over `stableU`, and both the
twisted principal transfer $\phi^-$ and the proper endoscopic transfers vanish, one recovers
$$2 \, I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi)
= ST_{\mathrm{ell}}^{U^*(n)}(\phi^+)
= I_{\mathrm{ell}}^{U^*(n)}(f^*)$$
for matching $f^*$ with vanishing proper transfers. -/
theorem twistedEllipticStabilization_inductive (F E : Type*) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) (TestU : ℕ → Type*) (ellU stableU : ∀ n, TestU n → ℂ)
    (endoU : ∀ {n : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n),
      TestU n → TestU q.1.1 × TestU q.1.2)
    {n : ℕ} (hn : 1 ≤ n)
    (hStabQS : ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      ellU k g = (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) * stableU k g +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (stableU q.1.1 (endoU q g).1 * stableU q.1.2 (endoU q g).2))
    (twistedTrace : ℂ) (phiPlus phiMinus fStar : TestU n)
    (endoGL : ∀ _ : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
      Σ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n, TestU p.1.1 × TestU p.1.2)
    (hTwStab : twistedTrace =
      (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) * stableU n phiPlus +
        (twistedResGLEndoscopicCoeff F E hdegEF ιE 0 n : ℂ) * stableU n phiMinus +
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
            (stableU (endoGL p).1.1.1 (endoGL p).2.1 *
              stableU (endoGL p).1.1.2 (endoGL p).2.2))
    (hVanTw : stableU n phiMinus = 0)
    (hVanPropGL : ∀ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
      stableU (endoGL p).1.1.1 (endoGL p).2.1 * stableU (endoGL p).1.1.2 (endoGL p).2.2 = 0)
    (hVanPropU : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      stableU q.1.1 (endoU q fStar).1 * stableU q.1.2 (endoU q fStar).2 = 0)
    (hMatch : phiPlus = fStar) :
    (2 : ℂ) * twistedTrace =
        inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU n phiPlus ∧
      inductiveStableUnitaryTrace F E hdegEF ιE TestU ellU endoU n phiPlus = ellU n fStar := by
  have hrec := inductiveStableUnitaryTrace_eq_stable F E hdegEF ιE TestU ellU stableU endoU hStabQS
  have hL : (twistedResGLEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) = 1 / 2 := by
    rw [twistedResGLEndoscopicCoeff_principal_left F E hdegEF ιE hn]; norm_num
  have hP : (unitaryEndoscopicCoeff F E hdegEF ιE n 0 : ℂ) = 1 := by
    rw [unitaryEndoscopicCoeff_principal F E hdegEF ιE hn]; norm_num
  have htw_eq : twistedTrace = (1 / 2 : ℂ) * stableU n phiPlus := by
    rw [hTwStab, hL, hVanTw, mul_zero, add_zero]
    have hz :
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
            (twistedResGLEndoscopicCoeff F E hdegEF ιE p.1.1 p.1.2 : ℂ) *
              (stableU (endoGL p).1.1.1 (endoGL p).2.1 *
                stableU (endoGL p).1.1.2 (endoGL p).2.2) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hVanPropGL p, mul_zero]
    rw [hz, add_zero]
  have hell_eq : ellU n fStar = stableU n fStar := by
    rw [hStabQS n hn le_rfl fStar, hP, one_mul]
    have hz :
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
            (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
              (stableU q.1.1 (endoU q fStar).1 * stableU q.1.2 (endoU q fStar).2) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [hVanPropU q, mul_zero]
    rw [hz, add_zero]
  refine ⟨?_, ?_⟩
  · rw [htw_eq, hrec n hn le_rfl phiPlus]; ring
  · rw [hrec n hn le_rfl phiPlus, hMatch, hell_eq]

/-- Bridge connecting `ConjugateSelfDualBaseChange.StabilizedTraceComparison` with
`inductiveStableUnitaryTrace`: when `T : StabilizedTraceComparison ℂ TestU TestGL` has
factor-swap symmetric proper endoscopic transfers, `inductiveStableUnitaryTrace` coincides with
both `T.stableU` and `T.inductiveStableU lift`. -/
theorem stabilizedTraceComparison_inductive_bridge (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {TestU : ℕ → Type*} {TestGL : ℕ → Type*}
    (T : ConjugateSelfDualBaseChange.StabilizedTraceComparison ℂ TestU TestGL)
    {n : ℕ}
    (hsym : ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      ∀ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit k,
        T.stableU p.1.1 (T.endoTransferU p g).1 * T.stableU p.1.2 (T.endoTransferU p g).2 =
          T.stableU p.swap.1.1 (T.endoTransferU p.swap g).1 *
            T.stableU p.swap.1.2 (T.endoTransferU p.swap g).2)
    (lift : ∀ k, TestU k → TestGL k)
    (hstd : ∀ k, 1 ≤ k → k ≤ n → ∀ g, T.transferStd k (lift k g) = g)
    (htw : ∀ k, 1 ≤ k → k ≤ n → ∀ g, T.transferTw k (lift k g) = T.zeroU k) :
    let endoU : ∀ {k : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit k),
        TestU k → TestU q.1.1 × TestU q.1.2 := fun q g ↦
      (congrArg (fun p : ℕ × ℕ ↦ TestU p.1 × TestU p.2) q.toProper_val).mp
        (T.endoTransferU q.toProper g)
    ∀ k, 1 ≤ k → k ≤ n → ∀ f : TestU k,
      inductiveStableUnitaryTrace F E hdegEF ιE TestU T.ellipticU endoU k f = T.stableU k f ∧
      T.inductiveStableU lift k f = T.stableU k f := by
  intro endoU
  have hcast : ∀ {k : ℕ} (q : ConjugateSelfDualBaseChange.UnorderedProperSplit k) (g : TestU k),
      T.stableU q.1.1 (endoU q g).1 * T.stableU q.1.2 (endoU q g).2 =
        T.stableU q.toProper.1.1 (T.endoTransferU q.toProper g).1 *
          T.stableU q.toProper.1.2 (T.endoTransferU q.toProper g).2 := by
    intro k q g
    have hgen : ∀ (a b : ℕ × ℕ) (h : a = b) (x : TestU a.1 × TestU a.2),
        T.stableU b.1 ((congrArg (fun p : ℕ × ℕ ↦ TestU p.1 × TestU p.2) h).mp x).1 *
          T.stableU b.2 ((congrArg (fun p : ℕ × ℕ ↦ TestU p.1 × TestU p.2) h).mp x).2 =
          T.stableU a.1 x.1 * T.stableU a.2 x.2 := by
      rintro a _ rfl x; rfl
    exact hgen q.toProper.1 q.1 q.toProper_val (T.endoTransferU q.toProper g)
  have hStab : ∀ k, 1 ≤ k → k ≤ n → ∀ g : TestU k,
      T.ellipticU k g = (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) * T.stableU k g +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit k,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 : ℂ) *
            (T.stableU q.1.1 (endoU q g).1 * T.stableU q.1.2 (endoU q g).2) := by
    intro k hk hkn g
    rw [T.stabilizationU_unordered hk g (hsym k hk hkn g)]
    have hP : (unitaryEndoscopicCoeff F E hdegEF ιE k 0 : ℂ) = 1 := by
      rw [unitaryEndoscopicCoeff_principal F E hdegEF ιE hk]; norm_num
    rw [hP, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Rat.smul_def, hcast q g]
    congr 1
    have hq1 : 1 ≤ q.1.1 := by have := q.2.1; have := q.2.2.1; omega
    rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_eq q.2.2.2 q.2.1 heq.symm, ← heq,
        unitaryEndoscopicCoeff_proper_eq F E hdegEF ιE q.2.1]
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_lt q.2.2.2 q.2.1 hlt,
        unitaryEndoscopicCoeff_proper_ne F E hdegEF ιE hq1 q.2.1 (Nat.ne_of_gt hlt)]
  have hind := inductiveStableUnitaryTrace_eq_stable F E hdegEF ιE TestU T.ellipticU T.stableU
    endoU hStab
  have hT := T.inductiveStableU_eq_stableU lift hstd htw
  intro k hk hkn f
  exact ⟨hind k hk hkn f, hT k hk hkn f⟩

end InductiveStabilization

/-! ### 4. End-to-End `U(2)` Witnesses on Genuine `BruhatTits.unitaryGroup` -/

section UnitaryTwoEndToEndWitness

open PaperLib.AutomorphicForm

private lemma twoPlaceUnitaryKappa_partition_eval
    (I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1)
    (hmem : I = (⟨{0}, by rw [subsetRankSum_def]; decide⟩ :
        EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1) ∨
      I = (⟨{1}, by rw [subsetRankSum_def]; decide⟩ :
        EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1)) :
    unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv (twoPlaceOrbitalValues 2 1 3 1)
        (QuotientGroup.mk fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1) = 2 := by
  let flip2 : unitaryObstructionGroup 2 :=
    ⟨![(-1 : ℤˣ), -1], by rw [mem_unitaryObstructionGroup_iff, Fin.prod_univ_two]; decide⟩
  have hx_cases : ∀ x : unitaryObstructionGroup 2, x = 1 ∨ x = flip2 := by
    intro x
    have hx := mem_unitaryObstructionGroup_iff.mp x.2
    rw [Fin.prod_univ_two] at hx
    rcases Int.units_eq_one_or (x.1 0) with hx0 | hx0 <;>
      rcases Int.units_eq_one_or (x.1 1) with hx1 | hx1
    · left; ext i; fin_cases i <;> simp [hx0, hx1]
    · exfalso; rw [hx0, hx1] at hx; revert hx; decide
    · exfalso; rw [hx0, hx1] at hx; revert hx; decide
    · right; ext i; fin_cases i <;> simpa [flip2] using ‹_›
  have hflip : unitaryObstructionR2Flip = flip2 :=
    (hx_cases unitaryObstructionR2Flip).resolve_left unitaryObstructionR2Flip_ne_one
  rw [unitaryClassKappaOrbital_def, adelicKappaOrbital_def, Fin.prod_univ_two,
    localKappaOrbital_def, localKappaOrbital_def, Fintype.sum_bool, Fintype.sum_bool]
  simp only [twoPlaceUnitaryInv_true, twoPlaceUnitaryInv_false, twoPlaceOrbitalValues_zero_true,
    twoPlaceOrbitalValues_zero_false, twoPlaceOrbitalValues_one_true,
    twoPlaceOrbitalValues_one_false, map_one, Units.val_one, one_mul]
  have hval : ∀ s : Fin 2 → ℤˣ, s 0 = -1 ∨ s 1 = -1 → ¬ (s 0 = -1 ∧ s 1 = -1) →
      ((unitaryKappaToDualObs 2 (QuotientGroup.mk s) unitaryObstructionR2Flip : ℂˣ) : ℂ) = -1 := by
    intro s h1 h2
    rw [hflip, unitaryKappaToDualObs_mk, twistedSignMulEquivDualObs_apply,
      Units.coe_prod, Fin.prod_univ_two]
    have hf0 : flip2.1 0 = -1 := rfl
    have hf1 : flip2.1 1 = -1 := rfl
    rw [hf0, hf1]
    rcases Int.units_eq_one_or (s 0) with hs0 | hs0 <;>
      rcases Int.units_eq_one_or (s 1) with hs1 | hs1
    · exfalso; rcases h1 with h | h <;> simp_all
    · simp [hs0, hs1]
    · simp [hs0, hs1]
    · exfalso; exact h2 ⟨hs0, hs1⟩
  rcases hmem with rfl | rfl
  · have hv := hval (fun i ↦ if i ∈ ({0} : Finset (Fin 2)) then (1 : ℤˣ) else -1)
      (Or.inr (by decide)) (by decide)
    rw [hv]; norm_num
  · have hv := hval (fun i ↦ if i ∈ ({1} : Finset (Fin 2)) then (1 : ℤˣ) else -1)
      (Or.inl (by decide)) (by decide)
    rw [hv]; norm_num

private lemma unitaryTwo_not_conj_of_scaled {h₀ h₁ : (CyclotomicField 4 ℚ)ˣ}
    {H : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)}
    (hH : H = Matrix.diagonal ![(h₀ : CyclotomicField 4 ℚ), (h₁ : CyclotomicField 4 ℚ)])
    {t₁ t₂ : (CyclotomicField 4 ℚ)ˣ} (ht₁₂ : (t₁ : CyclotomicField 4 ℚ) ≠ t₂)
    {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) (A : GL (Fin 2) (CyclotomicField 4 ℚ))
    (hA : ((A : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)).map
        (cyclotomicFourConj : CyclotomicField 4 ℚ →+* CyclotomicField 4 ℚ))ᵀ *
        H * (A : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) =
      (p : CyclotomicField 4 ℚ) • H)
    (hγ₀_mem : TauCeti.diagGL ![t₁, t₂] ∈ BruhatTits.unitaryGroup
      (cyclotomicFourConj : CyclotomicField 4 ℚ →+* CyclotomicField 4 ℚ) H) :
    ¬ IsConj (⟨TauCeti.diagGL ![t₁, t₂], hγ₀_mem⟩ : BruhatTits.unitaryGroup
        (cyclotomicFourConj : CyclotomicField 4 ℚ →+* CyclotomicField 4 ℚ) H)
      ⟨A * TauCeti.diagGL ![t₁, t₂] * A⁻¹, conjOfScaled_mem_unitaryGroup
        (p : CyclotomicField 4 ℚ) hγ₀_mem hA⟩ := by
  let E := CyclotomicField 4 ℚ
  let σ : E →+* E := cyclotomicFourConj
  intro hconj; obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  let hg_diag : BruhatTits.unitaryGroup σ (Matrix.diagonal ![(h₀ : E), (h₁ : E)]) :=
    ⟨(g : GL (Fin 2) E), by
      have hm := g.2; rw [BruhatTits.mem_unitaryGroup_iff] at hm ⊢; rwa [← hH]⟩
  have hA' : ((A : Matrix (Fin 2) (Fin 2) E).map σ)ᵀ * Matrix.diagonal ![(h₀ : E), (h₁ : E)] *
      (A : Matrix (Fin 2) (Fin 2) E) = (p : E) • Matrix.diagonal ![(h₀ : E), (h₁ : E)] := by
    rw [← hH]; exact hA
  have hinv : ((hg_diag : GL (Fin 2) E))⁻¹ * (A * TauCeti.diagGL ![t₁, t₂] * A⁻¹) *
      (hg_diag : GL (Fin 2) E) = TauCeti.diagGL ![t₁, t₂] := by
    have hg' : (g : GL (Fin 2) E) * TauCeti.diagGL ![t₁, t₂] * (g : GL (Fin 2) E)⁻¹ =
        A * TauCeti.diagGL ![t₁, t₂] * A⁻¹ := by
      simpa using congrArg (fun x : BruhatTits.unitaryGroup σ H ↦ (x : GL (Fin 2) E)) hg
    have hg_eq : (hg_diag : GL (Fin 2) E) = (g : GL (Fin 2) E) := rfl
    rw [hg_eq, ← hg']; group
  exact gl2DiagUnitary_not_conj_of_scaled ht₁₂ hA' (γ₀ := TauCeti.diagGL ![t₁, t₂])
    (γp := A * TauCeti.diagGL ![t₁, t₂] * A⁻¹) (by simp [TauCeti.diagGL_coe]) rfl
    (fun z ↦ gaussianRatConj_ne_of_inert_prime hp hp4 z) ⟨hg_diag, hinv⟩

private lemma cyclotomicUnits_threeFive_ne_fiveThirteen :
    (cyclotomicUnitOfNormOne (3 / 5) (4 / 5) (by norm_num) : CyclotomicField 4 ℚ) ≠
      cyclotomicUnitOfNormOne (5 / 13) (12 / 13) (by norm_num) := fun heq ↦ by
  have hre := congrArg (fun z : CyclotomicField 4 ℚ ↦ (quadAlgEquivCyclotomicFour.symm z).re) heq
  rw [coe_cyclotomicUnitOfNormOne, coe_cyclotomicUnitOfNormOne,
    quadAlgEquivCyclotomicFour_symm_gaussianRatElem,
    quadAlgEquivCyclotomicFour_symm_gaussianRatElem] at hre; norm_num at hre

private lemma unitaryTwo_out_orbit_eq_two
    {u₁ u₂ : BruhatTits.unitaryGroup (cyclotomicFourConj : CyclotomicField 4 ℚ →+* _)
      (1 : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ))}
    (hu₁ : (u₁ : GL (Fin 1) (CyclotomicField 4 ℚ)) =
      TauCeti.diagGL ![cyclotomicUnitOfNormOne (3 / 5) (4 / 5) (by norm_num)])
    (hu₂ : (u₂ : GL (Fin 1) (CyclotomicField 4 ℚ)) =
      TauCeti.diagGL ![cyclotomicUnitOfNormOne (5 / 13) (12 / 13) (by norm_num)]) :
    Nat.card (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₂))) = 2 := by
  have hcop : IsCoprime
      ((u₁ : GL (Fin 1) (CyclotomicField 4 ℚ)) :
        Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)).charpoly
      ((u₂ : GL (Fin 1) (CyclotomicField 4 ℚ)) :
        Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ)).charpoly := by
    rw [hu₁, hu₂, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
    exact isCoprime_charpoly_diagonal_of_ne fun i j ↦ by
      fin_cases i; fin_cases j; exact cyclotomicUnits_threeFive_ne_fiveThirteen
  exact natCard_orbit_outGroup_stronglyRegular_unitaryGroup le_rfl hcop

private lemma unitaryTwoMatrixData_of_scaled {h₀ h₁ : (CyclotomicField 4 ℚ)ˣ}
    {H : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)}
    (hH : H = Matrix.diagonal ![(h₀ : CyclotomicField 4 ℚ), (h₁ : CyclotomicField 4 ℚ)])
    (A₃ A₇ : GL (Fin 2) (CyclotomicField 4 ℚ))
    (hA₃ : ((A₃ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)).map
        (cyclotomicFourConj : CyclotomicField 4 ℚ →+* CyclotomicField 4 ℚ))ᵀ *
        H * (A₃ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) =
      (3 : CyclotomicField 4 ℚ) • H)
    (hA₇ : ((A₇ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)).map
        (cyclotomicFourConj : CyclotomicField 4 ℚ →+* CyclotomicField 4 ℚ))ᵀ *
        H * (A₇ : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) =
      (7 : CyclotomicField 4 ℚ) • H) :
    let E := CyclotomicField 4 ℚ
    let σ := (cyclotomicFourConj : E →+* E)
    ∃ γ₀ γ₃ γ₇ : BruhatTits.unitaryGroup σ H,
      IsConj (γ₀ : GL (Fin 2) E) (γ₃ : GL (Fin 2) E) ∧
      IsConj (γ₀ : GL (Fin 2) E) (γ₇ : GL (Fin 2) E) ∧
      ¬ IsConj γ₀ γ₃ ∧ ¬ IsConj γ₀ γ₇ ∧ γ₀ ≠ γ₃ ∧ γ₀ ≠ γ₇ := by
  intro E σ
  let t₁ := cyclotomicUnitOfNormOne (3 / 5) (4 / 5) (by norm_num)
  let t₂ := cyclotomicUnitOfNormOne (5 / 13) (12 / 13) (by norm_num)
  have ht₁₂ : (t₁ : E) ≠ t₂ := cyclotomicUnits_threeFive_ne_fiveThirteen
  let γ₀Mat : GL (Fin 2) E := TauCeti.diagGL ![t₁, t₂]
  have hγ₀_mem : γ₀Mat ∈ BruhatTits.unitaryGroup σ H := by
    rw [BruhatTits.mem_unitaryGroup_iff, hH]
    change ((TauCeti.diagGL ![t₁, t₂] : Matrix (Fin 2) (Fin 2) E).map σ)ᵀ *
        Matrix.diagonal ![(h₀ : E), (h₁ : E)] *
        (TauCeti.diagGL ![t₁, t₂] : Matrix (Fin 2) (Fin 2) E) =
      Matrix.diagonal ![(h₀ : E), (h₁ : E)]
    rw [TauCeti.diagGL_coe, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    fin_cases i
    · change σ (t₁ : E) * (h₀ : E) * (t₁ : E) = (h₀ : E)
      dsimp only [t₁, σ]; rw [coe_cyclotomicUnitOfNormOne]
      change cyclotomicFourConj (gaussianRatElem (3 / 5) (4 / 5)) * (h₀ : E) *
          gaussianRatElem (3 / 5) (4 / 5) = (h₀ : E)
      rw [mul_right_comm, gaussianRatElem_unit_norm_conj (by norm_num), one_mul]
    · change σ (t₂ : E) * (h₁ : E) * (t₂ : E) = (h₁ : E)
      dsimp only [t₂, σ]; rw [coe_cyclotomicUnitOfNormOne]
      change cyclotomicFourConj (gaussianRatElem (5 / 13) (12 / 13)) * (h₁ : E) *
          gaussianRatElem (5 / 13) (12 / 13) = (h₁ : E)
      rw [mul_right_comm, gaussianRatElem_unit_norm_conj (by norm_num), one_mul]
  let γ₀ : BruhatTits.unitaryGroup σ H := ⟨γ₀Mat, hγ₀_mem⟩
  let γ₃ : BruhatTits.unitaryGroup σ H :=
    ⟨A₃ * γ₀Mat * A₃⁻¹, conjOfScaled_mem_unitaryGroup (3 : E) hγ₀_mem hA₃⟩
  let γ₇ : BruhatTits.unitaryGroup σ H :=
    ⟨A₇ * γ₀Mat * A₇⁻¹, conjOfScaled_mem_unitaryGroup (7 : E) hγ₀_mem hA₇⟩
  have hnc3 : ¬ IsConj γ₀ γ₃ := by
    simpa [γ₀, γ₃, γ₀Mat, E, σ] using
      unitaryTwo_not_conj_of_scaled hH ht₁₂ (p := 3) (by decide) (by decide) A₃ hA₃ hγ₀_mem
  have hnc7 : ¬ IsConj γ₀ γ₇ := by
    simpa [γ₀, γ₇, γ₀Mat, E, σ] using
      unitaryTwo_not_conj_of_scaled hH ht₁₂ (p := 7) (by decide) (by decide) A₇ hA₇ hγ₀_mem
  have h03 : γ₀ ≠ γ₃ := fun h ↦ hnc3 (h ▸ IsConj.refl γ₀)
  have h07 : γ₀ ≠ γ₇ := fun h ↦ hnc7 (h ▸ IsConj.refl γ₀)
  exact ⟨γ₀, γ₃, γ₇, isConj_iff.mpr ⟨A₃, rfl⟩, isConj_iff.mpr ⟨A₇, rfl⟩,
    hnc3, hnc7, h03, h07⟩

private lemma unitaryTwoOrbital_endo_eq_4 (hGal : IsGalois ℚ (CyclotomicField 4 ℚ))
    {orb : Fin 2 → Bool → ℂ} (horb : orb = twoPlaceOrbitalValues 2 1 3 1) :
    ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
        (unitaryEndoscopicCoeff ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
          (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ)
          q.1.1 q.1.2 : ℂ) *
          ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
            (prodUnitaryTamagawa ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
              (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ)
              q.1.1 q.1.2 : ℂ) *
              unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb
                (QuotientGroup.mk fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1) = (4 : ℂ) := by
  let q₀ : ConjugateSelfDualBaseChange.UnorderedProperSplit 2 := ⟨(1, 1), le_rfl, le_rfl, rfl⟩
  have huniq : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2, q = q₀ := fun q ↦ by
    have h1 := q.2.1; have h2 := q.2.2.1; have h3 := q.2.2.2
    apply Subtype.ext; apply Prod.ext <;> dsimp only [q₀] <;> omega
  rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ absurd (huniq q) hne)
    (fun h ↦ absurd (Finset.mem_univ q₀) h)]
  let ιE : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have hc : (unitaryEndoscopicCoeff ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
      ιE 1 1 : ℂ) = 1 / 4 := by
    rw [unitaryEndoscopicCoeff_proper_eq ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
      ιE (m := 1) le_rfl]; norm_num
  have ht : (prodUnitaryTamagawa ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
      ιE 1 1 : ℂ) = 4 := by
    rw [prodUnitaryTamagawa_eq_four ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
      ιE le_rfl le_rfl]; norm_num
  dsimp only [q₀]
  rw [show (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ) = ιE from rfl,
    hc, ht]
  let I₀ : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1 :=
    ⟨{0}, by rw [subsetRankSum_def]; decide⟩
  let I₁ : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1 :=
    ⟨{1}, by rw [subsetRankSum_def]; decide⟩
  have hI_ne : I₀ ≠ I₁ := by intro h; have := congrArg Subtype.val h; revert this; decide
  have hparts : (Finset.univ : Finset (EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) 1)) =
      {I₀, I₁} := by
    ext I; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hI := I.2; rw [subsetRankSum_def] at hI
    by_cases h0 : (0 : Fin 2) ∈ I.1 <;> by_cases h1 : (1 : Fin 2) ∈ I.1
    · have hs : I.1 = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs] at hI; simp [Fin.sum_univ_two] at hI
    · left; ext1; ext i; fin_cases i <;> simp [I₀, h0, h1]
    · right; ext1; ext i; fin_cases i <;> simp [I₁, h0, h1]
    · have hs : I.1 = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs] at hI; simp at hI
  rw [hparts, Finset.sum_pair hI_ne, horb, twoPlaceUnitaryKappa_partition_eval I₀ (Or.inl rfl),
    twoPlaceUnitaryKappa_partition_eval I₁ (Or.inr rfl)]
  norm_num

private lemma unitaryTwoOrbital_perClass_eq (hGal : IsGalois ℚ (CyclotomicField 4 ℚ))
    (orb : Fin 2 → Bool → ℂ) :
    ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
        adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb =
      (unitaryEndoscopicCoeff ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
          (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
          ((unitaryTamagawa ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
            (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) *
            unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb 1) +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
          (unitaryEndoscopicCoeff ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
            (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ)
            q.1.1 q.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
              (prodUnitaryTamagawa ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
                (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ)
                q.1.1 q.1.2 : ℂ) *
                unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb
                  (QuotientGroup.mk fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1) :=
  kottwitzEllipticStabilization_perClass ℚ (CyclotomicField 4 ℚ) finrank_cyclotomicFour
    (IsSepClosed.lift : CyclotomicField 4 ℚ →ₐ[ℚ] SeparableClosure ℚ)
    (n := 2) (r := 2) (deg := ![1, 1]) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (Finset.univ : Finset (Fin 2))
    twoPlaceUnitaryInv orb 1 rfl _ (one_mul _) (fun _ _ ↦ 1) (fun _ _ ↦ rfl) _
    (fun _ _ ↦ one_mul _)

/-- **Unconditional $U(2)$ end-to-end witness for quasi-split $U(1,1)$** over
$E = \mathrm{CyclotomicField}\,4\,\mathbb{Q} / \mathbb{Q}$ (`Hqs = diag(1, -1)`): exhibits genuine
unitary matrices $\gamma_0, \gamma_3, \gamma_7 \in U(1,1)(E)$ that are stably conjugate in
$\mathrm{GL}_2(E)$ yet rationally non-conjugate in $U(1,1)(E)$, proves free $\mathrm{Out}_{U(2)}(
U(1)\times U(1))$ orbit cardinality $2$, and verifies the exact global stabilization identity
$28 = 24 + 4$ via genuine Dirac Bochner orbital integrals. -/
theorem unitaryTwoEndoscopicWitness_qs :
    let E := CyclotomicField 4 ℚ
    let σ := (cyclotomicFourConj : E →+* E)
    let Hqs : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![(1 : E), (-1 : E)]
    let _ : IsGalois ℚ E := isGalois_cyclotomicFour
    ∃ γ₀ γ₃ γ₇ : BruhatTits.unitaryGroup σ Hqs,
      IsConj (γ₀ : GL (Fin 2) E) (γ₃ : GL (Fin 2) E) ∧
      IsConj (γ₀ : GL (Fin 2) E) (γ₇ : GL (Fin 2) E) ∧
      ¬ IsConj γ₀ γ₃ ∧ ¬ IsConj γ₀ γ₇ ∧
      (∀ u₁ u₂ : BruhatTits.unitaryGroup σ (1 : Matrix (Fin 1) (Fin 1) E),
        (u₁ : GL (Fin 1) E) =
          TauCeti.diagGL ![cyclotomicUnitOfNormOne (3 / 5) (4 / 5) (by norm_num)] →
        (u₂ : GL (Fin 1) E) =
          TauCeti.diagGL ![cyclotomicUnitOfNormOne (5 / 13) (12 / 13) (by norm_num)] →
        Nat.card (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₂))) = 2) ∧
      let orb := discreteIndicatorOrbitalFamily (fun _ : Fin 2 ↦ γ₀)
        (fun v ↦ if v = 0 then γ₃ else γ₇) (fun v ↦ if v = 0 then 2 else 3) (fun _ ↦ 1)
      let soPrin : ℂ := unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb 1
      let soEndo : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
          EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1 → ℂ :=
        fun _ I ↦ unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb
          (QuotientGroup.mk (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1))
      ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
          adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb = (28 : ℂ) ∧
        (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
            (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
            ((unitaryTamagawa ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) =
          (24 : ℂ) ∧
        (∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
          (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) q.1.1 q.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
              (prodUnitaryTamagawa ℚ E finrank_cyclotomicFour
                (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                q.1.1 q.1.2 : ℂ) * soEndo q I) = (4 : ℂ) ∧
        ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
            adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb =
          (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
              ((unitaryTamagawa ℚ E finrank_cyclotomicFour
                (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) +
            ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
              (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
                  (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                  q.1.1 q.1.2 : ℂ) *
                ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
                  (prodUnitaryTamagawa ℚ E finrank_cyclotomicFour
                    (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                    q.1.1 q.1.2 : ℂ) * soEndo q I := by
  let E := CyclotomicField 4 ℚ
  let Hqs : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![(1 : E), (-1 : E)]
  have hHqs : Hqs = Matrix.diagonal ![((1 : Eˣ) : E), ((-1 : Eˣ) : E)] := by simp [Hqs]
  let A₃ : GL (Fin 2) E :=
    ⟨Matrix.of ![![(2 : E), 1], ![1, 2]],
      Matrix.of ![![(2 / 3 : E), -(1 / 3)], ![-(1 / 3), 2 / 3]],
      (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
      (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)⟩
  let A₇ : GL (Fin 2) E :=
    ⟨Matrix.of ![![(4 : E), 3], ![3, 4]],
      Matrix.of ![![(4 / 7 : E), -(3 / 7)], ![-(3 / 7), 4 / 7]],
      (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
      (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)⟩
  have hA₃ : ((A₃ : Matrix (Fin 2) (Fin 2) E).map (cyclotomicFourConj : E →+* E))ᵀ *
      Hqs * (A₃ : Matrix (Fin 2) (Fin 2) E) = (3 : E) • Hqs := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₃, Hqs, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hA₇ : ((A₇ : Matrix (Fin 2) (Fin 2) E).map (cyclotomicFourConj : E →+* E))ᵀ *
      Hqs * (A₇ : Matrix (Fin 2) (Fin 2) E) = (7 : E) • Hqs := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₇, Hqs, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  obtain ⟨γ₀, γ₃, γ₇, h1, h2, h3, h4, h03, h07⟩ :=
    unitaryTwoMatrixData_of_scaled hHqs A₃ A₇ hA₃ hA₇
  refine ⟨γ₀, γ₃, γ₇, h1, h2, h3, h4, (fun _ _ hu₁ hu₂ ↦ unitaryTwo_out_orbit_eq_two hu₁ hu₂), ?_⟩
  intro orb soPrin soEndo
  have horb : orb = twoPlaceOrbitalValues 2 1 3 1 := by
    funext v c; fin_cases v <;> cases c <;>
      simp [orb, discreteIndicatorOrbitalFamily_apply_false, h03, h07]
  have h28 : ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
      adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb = (28 : ℂ) :=
    horb ▸ prestabilization_positive_witness.1
  have h4 := unitaryTwoOrbital_endo_eq_4 isGalois_cyclotomicFour horb
  have hstab := unitaryTwoOrbital_perClass_eq isGalois_cyclotomicFour orb
  let _ : IsGalois ℚ E := isGalois_cyclotomicFour
  have h24 : (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
        (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
      ((unitaryTamagawa ℚ E finrank_cyclotomicFour
        (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) = 24 := by
    have heq := hstab; rw [h28, h4] at heq; dsimp only [E]; linear_combination -heq
  exact ⟨h28, h24, h4, hstab⟩

/-- **Unconditional $U(2)$ end-to-end witness for compact $U(2,0)$** over
$E = \mathrm{CyclotomicField}\,4\,\mathbb{Q} / \mathbb{Q}$ (`Hcpt = 1 = diag(1, 1)`): constructs
inert-prime Hermitian twists $B_3^* B_3 = 3 I_2$ and $B_7^* B_7 = 7 I_2$ over $\mathbb{Q}(i)$,
proves stable conjugacy vs rational non-conjugacy in $U(2,0)(E)$, verifies free
$\mathrm{Out}_{U(2)}(U(1)\times U(1))$ orbit size $2$, and checks $28 = 24 + 4$ end-to-end. -/
theorem unitaryTwoEndoscopicWitness_cpt :
    let E := CyclotomicField 4 ℚ
    let σ := (cyclotomicFourConj : E →+* E)
    let Hcpt : Matrix (Fin 2) (Fin 2) E := 1
    let _ : IsGalois ℚ E := isGalois_cyclotomicFour
    ∃ γ₀ γ₃ γ₇ : BruhatTits.unitaryGroup σ Hcpt,
      IsConj (γ₀ : GL (Fin 2) E) (γ₃ : GL (Fin 2) E) ∧
      IsConj (γ₀ : GL (Fin 2) E) (γ₇ : GL (Fin 2) E) ∧
      ¬ IsConj γ₀ γ₃ ∧ ¬ IsConj γ₀ γ₇ ∧
      (∀ u₁ u₂ : BruhatTits.unitaryGroup σ (1 : Matrix (Fin 1) (Fin 1) E),
        (u₁ : GL (Fin 1) E) =
          TauCeti.diagGL ![cyclotomicUnitOfNormOne (3 / 5) (4 / 5) (by norm_num)] →
        (u₂ : GL (Fin 1) E) =
          TauCeti.diagGL ![cyclotomicUnitOfNormOne (5 / 13) (12 / 13) (by norm_num)] →
        Nat.card (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₂))) = 2) ∧
      let orb := discreteIndicatorOrbitalFamily (fun _ : Fin 2 ↦ γ₀)
        (fun v ↦ if v = 0 then γ₃ else γ₇) (fun v ↦ if v = 0 then 2 else 3) (fun _ ↦ 1)
      let soPrin : ℂ := unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb 1
      let soEndo : ∀ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
          EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1 → ℂ :=
        fun _ I ↦ unitaryClassKappaOrbital Finset.univ twoPlaceUnitaryInv orb
          (QuotientGroup.mk (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1))
      ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
          adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb = (28 : ℂ) ∧
        (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
            (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
            ((unitaryTamagawa ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) =
          (24 : ℂ) ∧
        (∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
          (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) q.1.1 q.1.2 : ℂ) *
            ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
              (prodUnitaryTamagawa ℚ E finrank_cyclotomicFour
                (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                q.1.1 q.1.2 : ℂ) * soEndo q I) = (4 : ℂ) ∧
        ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
            adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb =
          (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
              (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
              ((unitaryTamagawa ℚ E finrank_cyclotomicFour
                (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) +
            ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
              (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
                  (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                  q.1.1 q.1.2 : ℂ) *
                ∑ I : EndoscopicPartitionOver (![1, 1] : Fin 2 → ℕ) q.1.1,
                  (prodUnitaryTamagawa ℚ E finrank_cyclotomicFour
                    (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ)
                    q.1.1 q.1.2 : ℂ) * soEndo q I := by
  let E := CyclotomicField 4 ℚ
  let Hcpt : Matrix (Fin 2) (Fin 2) E := 1
  have hHcpt : Hcpt = Matrix.diagonal ![((1 : Eˣ) : E), ((1 : Eˣ) : E)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Hcpt]
  let iE : E := gaussianRatElem 0 1
  have hi_sq : iE * iE = -1 := quadAlgEquivCyclotomicFour.symm.injective (by
    rw [show iE = gaussianRatElem 0 1 from rfl, gaussianRatElem_mul]; simp)
  have hi_pow2 : iE ^ 2 = -1 := by rw [sq, hi_sq]
  have hi_conj : cyclotomicFourConj iE = -iE := quadAlgEquivCyclotomicFour.symm.injective (by
    rw [show iE = gaussianRatElem 0 1 from rfl, cyclotomicFourConj_gaussianRatElem]; simp)
  let B₃ : GL (Fin 2) E :=
    ⟨Matrix.of ![![1 + iE, -1], ![1, 1 - iE]],
      Matrix.of ![![(1 - iE) / 3, 1 / 3], ![-(1 / 3), (1 + iE) / 3]],
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hi_pow2] <;> norm_num),
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hi_pow2] <;> norm_num)⟩
  let B₇ : GL (Fin 2) E :=
    ⟨Matrix.of ![![2 + iE, -1 + iE], ![1 + iE, 2 - iE]],
      Matrix.of ![![(2 - iE) / 7, (1 - iE) / 7], ![-(1 + iE) / 7, (2 + iE) / 7]],
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hi_pow2] <;> norm_num),
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hi_pow2] <;> norm_num)⟩
  have hB₃ : ((B₃ : Matrix (Fin 2) (Fin 2) E).map (cyclotomicFourConj : E →+* E))ᵀ *
      Hcpt * (B₃ : Matrix (Fin 2) (Fin 2) E) = (3 : E) • Hcpt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₃, Hcpt, Matrix.mul_apply, Fin.sum_univ_two, hi_conj] <;>
      ring_nf <;> simp [hi_pow2] <;> norm_num
  have hB₇ : ((B₇ : Matrix (Fin 2) (Fin 2) E).map (cyclotomicFourConj : E →+* E))ᵀ *
      Hcpt * (B₇ : Matrix (Fin 2) (Fin 2) E) = (7 : E) • Hcpt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₇, Hcpt, Matrix.mul_apply, Fin.sum_univ_two, hi_conj, map_ofNat] <;>
      ring_nf <;> simp [hi_pow2] <;> norm_num
  obtain ⟨γ₀, γ₃, γ₇, h1, h2, h3, h4, h03, h07⟩ :=
    unitaryTwoMatrixData_of_scaled hHcpt B₃ B₇ hB₃ hB₇
  refine ⟨γ₀, γ₃, γ₇, h1, h2, h3, h4, (fun _ _ hu₁ hu₂ ↦ unitaryTwo_out_orbit_eq_two hu₁ hu₂), ?_⟩
  intro orb soPrin soEndo
  have horb : orb = twoPlaceOrbitalValues 2 1 3 1 := by
    funext v c; fin_cases v <;> cases c <;>
      simp [orb, discreteIndicatorOrbitalFamily_apply_false, h03, h07]
  have h28 : ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) *
      adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb = (28 : ℂ) :=
    horb ▸ prestabilization_positive_witness.1
  have h4 := unitaryTwoOrbital_endo_eq_4 isGalois_cyclotomicFour horb
  have hstab := unitaryTwoOrbital_perClass_eq isGalois_cyclotomicFour orb
  let _ : IsGalois ℚ E := isGalois_cyclotomicFour
  have h24 : (unitaryEndoscopicCoeff ℚ E finrank_cyclotomicFour
        (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 0 : ℂ) *
      ((unitaryTamagawa ℚ E finrank_cyclotomicFour
        (IsSepClosed.lift : E →ₐ[ℚ] SeparableClosure ℚ) 2 : ℂ) * soPrin) = 24 := by
    have heq := hstab; rw [h28, h4] at heq; dsimp only [E]; linear_combination -heq
  exact ⟨h28, h24, h4, hstab⟩

/-- **Negative sharpness witnesses** for Kottwitz elliptic stabilization:
1. Omitting the second free $\mathrm{Out}_{U(2)}(U(1) \times U(1))$-orbit representative yields
   $24 + 2 = 26 \neq 28$.
2. A nontrivial transfer factor mismatch ($\Delta = 1/2 \neq 1$) breaks the stabilization identity
   ($24 + 2 = 26 \neq 28$).
3. Summing all four local pairs (`(+,+), (+,-), (-,+), (-,-)`) without the Kottwitz $\kappa$
   coherence filter gives $4(a_+ + a_-)(b_+ + b_-) = 48 \neq 28$.
4. When strong regularity fails ($t_1 = t_2$), $\mathrm{Out}_{U(2)}(U(1) \times U(1))$ fixes
   `ConjClasses.mk (u₁, u₁)` with orbit cardinality $1 \neq 2$. -/
theorem kottwitzEllipticStabilization_negative_witnesses :
    let orb := twoPlaceOrbitalValues 2 1 3 1
    ((24 : ℂ) + (1 / 4 : ℂ) * (4 * 2) ≠ 28) ∧
    ((24 : ℂ) + (1 / 4 : ℂ) * (4 * ((1 / 2 : ℂ) * 2 + (1 / 2 : ℂ) * 2)) ≠ 28) ∧
    ((4 : ℂ) * ((orb 0 true + orb 0 false) * (orb 1 true + orb 1 false)) ≠
      (4 : ℂ) * adelicCoherentRationalSum Finset.univ twoPlaceUnitaryInv orb) ∧
    (let E := CyclotomicField 4 ℚ
     let σ := (cyclotomicFourConj : E →+* E)
     let u₁ : BruhatTits.unitaryGroup σ (1 : Matrix (Fin 1) (Fin 1) E) := 1
     Nat.card (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₁))) = 1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hcoh := (prestabilization_positive_witness).1
    have h4 : (4 : ℂ) = ((1 : ℚ) * ((2 : ℚ) ^ 2) : ℂ) := by norm_num
    rw [h4, hcoh, twoPlaceOrbitalValues_zero_true, twoPlaceOrbitalValues_zero_false,
      twoPlaceOrbitalValues_one_true, twoPlaceOrbitalValues_one_false]
    norm_num
  · intro E σ u₁
    have hfix : ∀ w : EndoscopicOutGroup 1 1,
        w • ConjClasses.mk (u₁, u₁) = ConjClasses.mk (u₁, u₁) := fun w ↦ by
      by_cases hw : w = 1
      · subst hw; exact one_smul _ _
      · rw [outGroup_smul_conjClasses_of_ne_one le_rfl hw]
    have : Subsingleton (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₁))) :=
      ⟨fun a b ↦ Subtype.ext (by
        rcases a.2 with ⟨w₁, h₁⟩; rcases b.2 with ⟨w₂, h₂⟩
        dsimp only at h₁ h₂
        rw [← h₁, ← h₂, hfix w₁, hfix w₂])⟩
    have : Nonempty (MulAction.orbit (EndoscopicOutGroup 1 1) (ConjClasses.mk (u₁, u₁))) :=
      ⟨⟨_, 1, one_smul _ _⟩⟩
    exact Nat.card_unique

end UnitaryTwoEndToEndWitness

end AutomorphicForm
