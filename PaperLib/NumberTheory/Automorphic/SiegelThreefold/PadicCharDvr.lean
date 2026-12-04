/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Henselian.Basic

/-!
# Unconditional Unramified Character-Splitting Complete DVRs over $\mathbb{Z}_\ell$

Constructs, for any prime $\ell$ and integer $d \ge 1$ with $\ell \nmid d$, the canonical
unramified degree-$f$ complete discrete valuation ring `PadicUnramifiedDvr.{u} ℓ d : Type u`
over $\mathbb{Z}_\ell$ ($f := \mathrm{ord}_d(\ell)$) in an arbitrary universe `Type u`, lifts
primitive $d$-th roots of unity via Hensel--Teichmüller iteration in `IsAdicComplete`, and
proves unconditional full character splitting for every finite abelian group of prime-to-$\ell$
order and every abelian number field $E / \mathbb{Q}$ with $\ell \nmid [E : \mathbb{Q}]$, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Residue Degree & Irreducible Polynomial Lift**: for any $d \in \mathbb{N}$ with $\ell \nmid d$
   (automatically $1 \le d$), proves $1 \le f := \mathrm{ord}_d(\ell)$, $f \mid \varphi(d)$,
   $f \le d$, and $d \mid \ell^f - 1$; extracts a monic irreducible degree-$f$ polynomial
   $\bar{P} \in \mathbb{F}_\ell[X]$ from `GaloisField ℓ f` and produces a monic degree-$f$
   polynomial $P \in \mathbb{Z}_\ell[X]$ with irreducible reduction modulo $\ell$.
2. **Unramified Complete DVR Construction in Arbitrary Universe `Type u`**: defines
   `PadicUnramifiedDvr.{u} ℓ d := ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})`
   with full global instances (`CommRing`, `IsDomain`, `IsDiscreteValuationRing`,
   `IsAdicComplete (IsLocalRing.maximalIdeal _) _`, `Algebra ℤ_[ℓ]`, `Module.Finite ℤ_[ℓ]`,
   `Module.Free ℤ_[ℓ]`, `Finite (_ ⧸ IsLocalRing.maximalIdeal _)`), proves unramifiedness
   `Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪`, exact rank `Module.finrank ℤ_[ℓ] 𝒪 = f`,
   and explicit residue-field isomorphism of cardinality $\ell^f$.
3. **Hensel--Teichmüller Lifting & Abelian Character Splitting**: unconditionally lifts any residue
   unit $\bar{\zeta} \in (\mathcal{O} / \mathfrak{m})^\times$ of exact order $d$ (automatically
   deriving `IsUnit (d : 𝒪)` when $d \ne 0$ and handling $d = 0$ directly) to a unit
   $\zeta \in \mathcal{O}^\times$ of exact order $d$; proves `Nat.card (G →* 𝒪ˣ) = Fintype.card G`
   for every finite commutative group $G$ with $\ell \nmid |G|$ via finite abelian cyclic
   decomposition and `OddIsotypicSplit.finite_and_natCard_monoidHom_units_le`; specializes to any
   abelian number field $E : \mathrm{Type}\ u$ with $\ell \nmid [E : \mathbb{Q}]$ to establish the
   zero-hypothesis existence theorem `exists_unramified_charSplitting_padicDvr.{u}`.
4. **Closed Ground Witnesses & $\ell \mid d$ Sharpness**: certifies zero-binder witnesses at
   $(\ell = 11, d = 2)$ ($f = 1$, matching $\mathbb{Q}(\zeta_4)$), $(\ell = 11, d = 4)$ ($f = 2$),
   and $(\ell = 11, d = 7)$ ($f = 3 \le 6$), and proves sharpness obstructions when $\ell \mid d$
   (no residue-field root of order $d$, and for odd $\ell$ no order-$\ell$ unit in any unramified
   $\mathbb{Z}_\ell$-DVR).

## Main definitions

* `padicUnramifiedDegree`, `padicUnramifiedEffDeg`: multiplicative order $\mathrm{ord}_d(\ell)$
  in $(\mathbb{Z}/d\mathbb{Z})^\times$ and its positive clamp $\max(1, \mathrm{ord}_d(\ell))$.
* `padicUnramifiedPoly`: monic lift $P \in \mathbb{Z}_\ell[X]$ of a monic irreducible degree-$f$
  polynomial over $\mathbb{F}_\ell$.
* `PadicUnramifiedDvr`: universe-polymorphic unramified complete discrete valuation ring
  `ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})`.
* `padicUnramifiedRedHom`, `padicUnramifiedResidueEquiv`: canonical reduction homomorphism and
  residue-field ring isomorphism `PadicUnramifiedDvr ℓ d ⧸ maximalIdeal ≃+* AdjoinRoot Pbar`.

## Main results

* `padicUnramifiedDegree_pos_dvd_totient_and_sub_one`, `padicUnramifiedEffDeg_eq`: residue degree
  divisibility and $d \mid \ell^f - 1$.
* `padicCharDvr_exists_monic_irreducible_zmod`, `padicCharDvr_exists_monic_lift_padicInt`,
  `padicUnramifiedPoly_spec`: irreducible polynomial existence and monic $\mathbb{Z}_\ell$-lifting.
* `padicUnramifiedDvr_span_ell_eq_maximalIdeal`, `padicUnramifiedDvr_finrank`,
  `padicUnramifiedDvr_finrank_eq_and_le`, `padicUnramifiedDvr_natCard_residue`: unramifiedness,
  exact $\mathbb{Z}_\ell$-rank, and residue-field cardinality $\ell^f$.
* `padicCharDvr_hensel_lift_rootOfUnity`, `padicUnramifiedDvr_exists_primitive_rootOfUnity`:
  Hensel--Teichmüller lifting of primitive $d$-th roots of unity.
* `padicCharDvr_natCard_monoidHom_eq_of_rootOfUnity`,
  `padicUnramifiedDvr_charSplitting_finiteAbelian`,
  `padicUnramifiedDvr_abelianNumberField_spec`,
  `exists_unramified_charSplitting_padicDvr`: full character splitting for finite abelian groups
  and abelian number fields.
* `padicCharDvr_ground_witnesses_ell11`, `padicCharDvr_sharpness_ell_dvd_d`: closed ground
  realizations and $\ell \mid d$ sharpness obstructions.

## Source Correspondence

* `\label{thm:pcd-order-and-lift}` — `padicUnramifiedDegree`, `padicUnramifiedEffDeg`,
  `padicUnramifiedDegree_pos_dvd_totient_and_sub_one`, `padicUnramifiedEffDeg_eq`,
  `padicCharDvr_exists_monic_irreducible_zmod`, `padicCharDvr_exists_monic_lift_padicInt`,
  `padicUnramifiedPoly`, `padicUnramifiedPoly_spec`.
* `\label{thm:pcd-unramified-dvr}` — `PadicUnramifiedDvr`, `padicUnramifiedRedHom`,
  `padicUnramifiedRedHom_surjective`, `padicUnramifiedRedHom_ker`, `padicUnramifiedResidueEquiv`,
  `padicUnramifiedResidueEquiv_mk`, `padicUnramifiedDvr_span_ell_eq_maximalIdeal`,
  `padicUnramifiedDvr_finrank`, `padicUnramifiedDvr_finrank_eq_and_le`,
  `padicUnramifiedDvr_natCard_residue`.
* `\label{thm:pcd-hensel-splitting}` — `padicCharDvr_hensel_lift_rootOfUnity`,
  `padicUnramifiedDvr_exists_primitive_rootOfUnity`,
  `padicCharDvr_natCard_monoidHom_eq_of_rootOfUnity`,
  `padicUnramifiedDvr_charSplitting_finiteAbelian`,
  `padicUnramifiedDvr_abelianNumberField_spec`,
  `exists_unramified_charSplitting_padicDvr`.
* `\label{thm:pcd-ground-sharpness}` — `padicCharDvr_ground_witnesses_ell11`,
  `padicCharDvr_sharpness_ell_dvd_d`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics **67**, Springer-Verlag, New York,
  1979, Chapter I (§6) and Chapter II (§§4--5).
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, Chapter II (§7).
-/

public section

noncomputable section

open IsLocalRing Polynomial
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open scoped BigOperators IsMulCommutative

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Multiplicative Order $\mathrm{ord}_d(\ell)$ and Irreducible Monic Lifting -/

section OrderAndPolyLift

/-- Multiplicative order $f := \mathrm{ord}_d(\ell)$ of $\ell \bmod d$ in `ZMod d`. -/
@[expose]
def padicUnramifiedDegree (ℓ d : ℕ) : ℕ :=
  orderOf (ℓ : ZMod d)

/-- Positive effective residue degree $\max(1, \mathrm{ord}_d(\ell))$, coinciding with
`padicUnramifiedDegree ℓ d` whenever $\ell \nmid d$. -/
@[expose]
def padicUnramifiedEffDeg (ℓ d : ℕ) : ℕ :=
  max 1 (padicUnramifiedDegree ℓ d)

/-- For any prime $\ell$ and $d \in \mathbb{N}$ with $\ell \nmid d$ (automatically $1 \le d$), the
multiplicative order $f := \mathrm{ord}_d(\ell)$ satisfies $1 \le f$, $f \mid \varphi(d)$,
$f \le d$, and $d \mid \ell^f - 1$. -/
theorem padicUnramifiedDegree_pos_dvd_totient_and_sub_one {ℓ d : ℕ} [hℓ : Fact ℓ.Prime]
    (hndvd : ¬ (ℓ ∣ d)) :
    let f := padicUnramifiedDegree ℓ d
    1 ≤ f ∧ f ∣ Nat.totient d ∧ f ≤ d ∧ d ∣ ℓ ^ f - 1 := by
  dsimp only
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero ℓ)
  have _ : NeZero d := ⟨by omega⟩
  have hcop : Nat.Coprime ℓ d := hℓ.out.coprime_iff_not_dvd.mpr hndvd
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime ℓ hcop
  have hu_coe : (u : ZMod d) = (ℓ : ZMod d) := ZMod.coe_unitOfCoprime ℓ hcop
  have hpow_tot : (ℓ : ZMod d) ^ Nat.totient d = 1 := by
    rw [← hu_coe, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient d,
      pow_card_eq_one, Units.val_one]
  have hfin : IsOfFinOrder (ℓ : ZMod d) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.totient d, Nat.totient_pos.mpr hd, hpow_tot⟩
  have hf_pos : 1 ≤ orderOf (ℓ : ZMod d) := hfin.orderOf_pos
  have hf_dvd : orderOf (ℓ : ZMod d) ∣ Nat.totient d := orderOf_dvd_of_pow_eq_one hpow_tot
  have hf_le : orderOf (ℓ : ZMod d) ≤ d :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hd) hf_dvd).trans (Nat.totient_le d)
  have hpow_f : (ℓ : ZMod d) ^ orderOf (ℓ : ZMod d) = 1 := pow_orderOf_eq_one (ℓ : ZMod d)
  have h1_le_pow : 1 ≤ ℓ ^ orderOf (ℓ : ZMod d) := Nat.one_le_pow _ _ hℓ.out.pos
  have hd_dvd : d ∣ ℓ ^ orderOf (ℓ : ZMod d) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1_le_pow, Nat.cast_pow, Nat.cast_one,
      hpow_f, sub_self]
  exact ⟨hf_pos, hf_dvd, hf_le, hd_dvd⟩

/-- When $\ell \nmid d$, `padicUnramifiedEffDeg ℓ d = padicUnramifiedDegree ℓ d`. -/
theorem padicUnramifiedEffDeg_eq {ℓ d : ℕ} [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ d)) :
    padicUnramifiedEffDeg ℓ d = padicUnramifiedDegree ℓ d :=
  max_eq_right (padicUnramifiedDegree_pos_dvd_totient_and_sub_one hndvd).1

/-- For every prime $\ell$ and degree $f \ge 1$, there exists a monic irreducible polynomial
$\bar{P} \in (\mathbb{Z}/\ell\mathbb{Z})[X]$ of degree $f$, realized as the minimal polynomial of
a cyclic generator of $(\mathrm{GaloisField}\ \ell\ f)^\times$. -/
theorem padicCharDvr_exists_monic_irreducible_zmod (ℓ f : ℕ) [Fact ℓ.Prime] (hf : 1 ≤ f) :
    ∃ Pbar : (ZMod ℓ)[X], Pbar.Monic ∧ Irreducible Pbar ∧ Pbar.natDegree = f := by
  let F := GaloisField ℓ f
  have hf0 : f ≠ 0 := by omega
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  let α : F := (u : F)
  have hα_int : IsIntegral (ZMod ℓ) α := Algebra.IsIntegral.isIntegral α
  have hadj : IntermediateField.adjoin (ZMod ℓ) ({α} : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · let ux : Fˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu ux)
      have hxk : α ^ k = x := by
        change ((u : F) ^ k) = x
        rw [← Units.val_zpow_eq_zpow_val, hk]; rfl
      rw [← hxk]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self (ZMod ℓ) α) k
  have hdeg : (minpoly (ZMod ℓ) α).natDegree = f := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    rw [hadj, IntermediateField.finrank_top', GaloisField.finrank ℓ hf0] at h1
    exact h1.symm
  exact ⟨minpoly (ZMod ℓ) α, minpoly.monic hα_int, minpoly.irreducible hα_int, hdeg⟩

/-- For every prime $\ell$ and degree $f \ge 1$, there exists a monic degree-$f$ polynomial
$P \in \mathbb{Z}_\ell[X]$ whose reduction modulo $\ell$ is irreducible in
$(\mathbb{Z}/\ell\mathbb{Z})[X]$. -/
theorem padicCharDvr_exists_monic_lift_padicInt (ℓ f : ℕ) [Fact ℓ.Prime] (hf : 1 ≤ f) :
    ∃ P : ℤ_[ℓ][X], P.Monic ∧ P.natDegree = f ∧ Irreducible (P.map PadicInt.toZMod) := by
  obtain ⟨Pbar, hmon, hirr, hdeg⟩ := padicCharDvr_exists_monic_irreducible_zmod ℓ f hf
  have hsurj : Function.Surjective (PadicInt.toZMod (p := ℓ)) := fun z ↦
    ⟨(z.val : ℤ_[ℓ]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hlifts : Pbar ∈ Polynomial.lifts (PadicInt.toZMod (p := ℓ)) :=
    Polynomial.map_surjective (PadicInt.toZMod (p := ℓ)) hsurj Pbar
  obtain ⟨P, hPmap, hPdeg, hPmon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts hmon
  exact ⟨P, hPmon, hPdeg.trans hdeg, hPmap.symm ▸ hirr⟩

/-- Canonical monic lift $P \in \mathbb{Z}_\ell[X]$ of degree `padicUnramifiedEffDeg ℓ d` whose
reduction modulo $\ell$ is irreducible over $\mathbb{Z}/\ell\mathbb{Z}$. -/
@[expose]
def padicUnramifiedPoly (ℓ d : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ][X] :=
  (padicCharDvr_exists_monic_lift_padicInt ℓ (padicUnramifiedEffDeg ℓ d) (le_max_left 1 _)).choose

/-- Specification of `padicUnramifiedPoly ℓ d`: monic of degree `padicUnramifiedEffDeg ℓ d` with
irreducible reduction modulo $\ell$. -/
theorem padicUnramifiedPoly_spec (ℓ d : ℕ) [Fact ℓ.Prime] :
    (padicUnramifiedPoly ℓ d).Monic ∧
      (padicUnramifiedPoly ℓ d).natDegree = padicUnramifiedEffDeg ℓ d ∧
      Irreducible ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod) :=
  (padicCharDvr_exists_monic_lift_padicInt ℓ (padicUnramifiedEffDeg ℓ d)
    (le_max_left 1 _)).choose_spec

end OrderAndPolyLift

/-! ### 2. Universe-Polymorphic Unramified Complete DVR `PadicUnramifiedDvr.{u}` -/

section UnramifiedDvrConstruction

/-- **Canonical Universe-Polymorphic Unramified Complete DVR over $\mathbb{Z}_\ell$**:
`PadicUnramifiedDvr.{u} ℓ d := ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})`,
carrying unconditional `CommRing`, `IsDomain`, `IsDiscreteValuationRing`, `IsAdicComplete`,
`Algebra ℤ_[ℓ]`, `Module.Finite ℤ_[ℓ]`, `Module.Free ℤ_[ℓ]`, and `Finite` residue-field instances
for every prime $\ell$ and $d \in \mathbb{N}$. -/
@[expose]
def PadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] : Type u :=
  ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})

/-- Commutative ring structure on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instCommRingPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    CommRing (PadicUnramifiedDvr.{u} ℓ d) :=
  inferInstanceAs (CommRing (ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})))

/-- Canonical $\mathbb{Z}_\ell$-algebra structure on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instAlgebraPadicIntPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Algebra ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) :=
  inferInstanceAs (Algebra ℤ_[ℓ] (ULift.{u} (ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})))

private def toAdjoinRootEquiv.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    PadicUnramifiedDvr.{u} ℓ d ≃ₐ[ℤ_[ℓ]] AdjoinRoot (padicUnramifiedPoly ℓ d) where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def dvrPowerBasis.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    PowerBasis ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) :=
  (AdjoinRoot.powerBasis' (padicUnramifiedPoly_spec ℓ d).1).map
    (toAdjoinRootEquiv.{u} ℓ d).symm

/-- Finite $\mathbb{Z}_\ell$-module instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instModuleFinitePadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Module.Finite ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) :=
  Module.Finite.of_basis (dvrPowerBasis.{u} ℓ d).basis

/-- Free $\mathbb{Z}_\ell$-module instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instModuleFreePadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Module.Free ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) :=
  Module.Free.of_basis (dvrPowerBasis.{u} ℓ d).basis

/-- Exact $\mathbb{Z}_\ell$-rank of `PadicUnramifiedDvr.{u} ℓ d`. -/
@[simp]
theorem padicUnramifiedDvr_finrank.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) = padicUnramifiedEffDeg ℓ d := by
  have h1 := Module.finrank_eq_card_basis (dvrPowerBasis.{u} ℓ d).basis
  rw [Fintype.card_fin] at h1
  exact h1.trans (padicUnramifiedPoly_spec ℓ d).2.1

/-- Canonical surjective reduction homomorphism
`PadicUnramifiedDvr.{u} ℓ d →+* AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod)`. -/
@[expose]
def padicUnramifiedRedHom.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    PadicUnramifiedDvr.{u} ℓ d →+*
      AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod) :=
  (Ideal.Quotient.lift (Ideal.span {padicUnramifiedPoly ℓ d})
    ((AdjoinRoot.mk ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod)).comp
      (Polynomial.mapRingHom (PadicInt.toZMod (p := ℓ))))
    (fun q hq ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      change AdjoinRoot.mk _ (((padicUnramifiedPoly ℓ d) * r).map PadicInt.toZMod) = 0
      rw [Polynomial.map_mul, map_mul, AdjoinRoot.mk_self, zero_mul])).comp
    (ULift.ringEquiv (R := ℤ_[ℓ][X] ⧸ Ideal.span {padicUnramifiedPoly ℓ d})).toRingHom

/-- Surjectivity of `padicUnramifiedRedHom.{u} ℓ d`. -/
theorem padicUnramifiedRedHom_surjective.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Function.Surjective (padicUnramifiedRedHom.{u} ℓ d) := by
  intro y
  obtain ⟨qbar, rfl⟩ := AdjoinRoot.mk_surjective y
  have hsurj : Function.Surjective (PadicInt.toZMod (p := ℓ)) := fun z ↦
    ⟨(z.val : ℤ_[ℓ]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  obtain ⟨q, hq⟩ := Polynomial.map_surjective (PadicInt.toZMod (p := ℓ)) hsurj qbar
  refine ⟨ULift.up (Ideal.Quotient.mk _ q), ?_⟩
  change AdjoinRoot.mk _ (q.map PadicInt.toZMod) = AdjoinRoot.mk _ qbar
  rw [hq]

/-- Exact kernel characterization `RingHom.ker (padicUnramifiedRedHom ℓ d) = Ideal.span {ℓ}`. -/
@[simp]
theorem padicUnramifiedRedHom_ker.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    RingHom.ker (padicUnramifiedRedHom.{u} ℓ d) =
      Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} := by
  let P := padicUnramifiedPoly ℓ d
  let Pbar := P.map (PadicInt.toZMod (p := ℓ))
  have hPspec := padicUnramifiedPoly_spec ℓ d
  have hPbar_deg : Pbar.natDegree = P.natDegree := hPspec.1.natDegree_map _
  let pb := dvrPowerBasis.{u} ℓ d
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    let Q : ℤ_[ℓ][X] := ∑ i : Fin pb.dim, C (pb.basis.repr x i) * X ^ (i : ℕ)
    have hxQ : ULift.up (Ideal.Quotient.mk (Ideal.span {P}) Q) = x := by
      have hrepr : ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i = x := pb.basis.sum_repr x
      rw [← hrepr]
      apply (toAdjoinRootEquiv.{u} ℓ d).injective
      change AdjoinRoot.mk P (∑ i : Fin pb.dim, C (pb.basis.repr x i) * X ^ i.1) =
        toAdjoinRootEquiv.{u} ℓ d (∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, map_smul, pb.basis_eq_pow, map_pow]
      change AdjoinRoot.of P (pb.basis.repr x i) * AdjoinRoot.root P ^ i.1 =
        pb.basis.repr x i • (toAdjoinRootEquiv.{u} ℓ d pb.gen) ^ i.1
      rw [Algebra.smul_def]
      rfl
    have hQbar_mk : AdjoinRoot.mk Pbar (Q.map PadicInt.toZMod) = 0 := by
      rw [← hx, ← hxQ]
      rfl
    have hQbar_dvd : Pbar ∣ Q.map PadicInt.toZMod :=
      (AdjoinRoot.mk_eq_zero (f := Pbar)).mp hQbar_mk
    have hQbar_zero : Q.map PadicInt.toZMod = 0 := by
      by_contra hne
      have hdeg_le : Pbar.natDegree ≤ (Q.map PadicInt.toZMod).natDegree :=
        Polynomial.natDegree_le_of_dvd hQbar_dvd hne
      have hQ_deg : (Q.map PadicInt.toZMod).natDegree < Pbar.natDegree := by
        have hlt_dim : (Q.map PadicInt.toZMod).natDegree < pb.dim := by
          refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
          have hdim_pos : 0 < pb.dim := by
            change 0 < P.natDegree
            rw [hPspec.2.1]; exact le_max_left 1 _
          have hle_pred : Q.natDegree ≤ pb.dim - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
            have hi_le : i.1 ≤ pb.dim - 1 := by omega
            exact ((Polynomial.natDegree_C_mul_le _ _).trans
              (Polynomial.natDegree_X_pow_le i.1)).trans hi_le
          omega
        have hlt_P : (Q.map PadicInt.toZMod).natDegree < P.natDegree := hlt_dim
        rwa [hPbar_deg]
      omega
    have hcoeff_dvd : ∀ i : Fin pb.dim, (ℓ : ℤ_[ℓ]) ∣ pb.basis.repr x i := by
      intro i
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      have hc0 : (Q.map PadicInt.toZMod).coeff i.1 = 0 := by rw [hQbar_zero, coeff_zero]
      rw [Polynomial.coeff_map] at hc0
      have hQi : Q.coeff i.1 = pb.basis.repr x i := by
        dsimp only [Q]
        change (Polynomial.lcoeff ℤ_[ℓ] i.1) (∑ j : Fin pb.dim, C (pb.basis.repr x j) * X ^ j.1) = _
        rw [map_sum]
        simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne_val : i.1 ≠ j.1 := fun heq ↦ hji (Fin.ext heq.symm)
          simp [hne_val]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hQi] at hc0
    choose d_coeff hd_coeff using hcoeff_dvd
    refine ⟨∑ i : Fin pb.dim, d_coeff i • pb.basis i, ?_⟩
    rw [← pb.basis.sum_repr x,
      show (ℓ : PadicUnramifiedDvr.{u} ℓ d) =
        algebraMap ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) (ℓ : ℤ_[ℓ]) from (map_natCast _ ℓ).symm,
      ← Algebra.smul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_coeff i, mul_smul]
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_natCast]
    have hℓ0 : ((ℓ : ℕ) : AdjoinRoot Pbar) = 0 := by
      have hz : ((ℓ : ℕ) : ZMod ℓ) = 0 := ZMod.natCast_self ℓ
      rw [← map_natCast (AdjoinRoot.of Pbar), hz, map_zero]
    rw [hℓ0, zero_mul]

private lemma dvrSpanEll_isMaximal.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    (Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)}).IsMaximal := by
  have _ : Fact (Irreducible ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod)) :=
    ⟨(padicUnramifiedPoly_spec ℓ d).2.2⟩
  let e : (PadicUnramifiedDvr.{u} ℓ d ⧸ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)}) ≃+*
      AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod) :=
    (Ideal.quotEquivOfEq (padicUnramifiedRedHom_ker.{u} ℓ d).symm).trans
      (RingHom.quotientKerEquivOfSurjective (padicUnramifiedRedHom_surjective.{u} ℓ d))
  refine (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr ?_
  refine ⟨⟨(0 : PadicUnramifiedDvr.{u} ℓ d ⧸ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)}),
      (1 : PadicUnramifiedDvr.{u} ℓ d ⧸ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)}),
      fun h01 ↦ zero_ne_one (α := AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod))
        (by simpa using congrArg e h01)⟩, mul_comm, fun {a} ha ↦ ?_⟩
  have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (h0.trans (map_zero e).symm))
  exact ⟨e.symm (e a)⁻¹, e.injective (by rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hea,
    map_one])⟩

private lemma dvrIsAdicComplete_spanEll.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsAdicComplete (Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)})
      (PadicUnramifiedDvr.{u} ℓ d) := by
  have hcompZ : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[ℓ]) (PadicUnramifiedDvr.{u} ℓ d) :=
    IsAdicComplete.of_finite (IsLocalRing.maximalIdeal ℤ_[ℓ]) (PadicUnramifiedDvr.{u} ℓ d)
  have hmap : (IsLocalRing.maximalIdeal ℤ_[ℓ]).map
      (algebraMap ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d)) =
      Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal ℤ_[ℓ])
    (PadicUnramifiedDvr.{u} ℓ d)).mpr hcompZ

/-- Local ring instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instIsLocalRingPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsLocalRing (PadicUnramifiedDvr.{u} ℓ d) := by
  have hmax := dvrSpanEll_isMaximal.{u} ℓ d
  have _ := dvrIsAdicComplete_spanEll.{u} ℓ d
  have hjac : Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} ≤
      Ring.jacobson (PadicUnramifiedDvr.{u} ℓ d) :=
    IsAdicComplete.le_jacobson (I := Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)})
  have _ : Nontrivial (PadicUnramifiedDvr.{u} ℓ d) :=
    ⟨⟨0, 1, fun h01 ↦ hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ Ideal.zero_mem _)
      isUnit_one)⟩⟩
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb hab ↦ ?_
  have hmem_of_nonunit : ∀ x : PadicUnramifiedDvr.{u} ℓ d, ¬ IsUnit x →
      x ∈ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} := by
    intro x hnu
    by_contra hnot
    have hsup : Ideal.span {x} ⊔ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} = ⊤ := by
      by_contra hne
      exact hnot (hmax.eq_of_le hne le_sup_right ▸
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    have h1 : (1 : PadicUnramifiedDvr.{u} ℓ d) ∈
        Ideal.span {x} ⊔ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} :=
      hsup ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hunit_xc : IsUnit (x * c) := by
      have h1v : x * c = v * (-1 : PadicUnramifiedDvr.{u} ℓ d) + 1 := by linear_combination huv
      rw [h1v]
      exact (Ring.mem_jacobson_iff.mp (hjac hv)) (-1)
    exact hnu (isUnit_of_mul_isUnit_left hunit_xc)
  have hsum_mem : a + b ∈ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} :=
    Ideal.add_mem _ (hmem_of_nonunit a ha) (hmem_of_nonunit b hb)
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ hsum_mem hab)

/-- Unramified identity `Ideal.span {(ℓ : PadicUnramifiedDvr ℓ d)} = maximalIdeal` in every
universe `Type u`. -/
@[simp]
theorem padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} =
      IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d) :=
  IsLocalRing.eq_maximalIdeal (dvrSpanEll_isMaximal.{u} ℓ d)

/-- Maximal-ideal adic completeness instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instIsAdicCompletePadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d))
      (PadicUnramifiedDvr.{u} ℓ d) :=
  padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} ℓ d ▸ dvrIsAdicComplete_spanEll.{u} ℓ d

private lemma dvrEll_mul_cancel.{u} {ℓ d : ℕ} [hℓ : Fact ℓ.Prime]
    {x : PadicUnramifiedDvr.{u} ℓ d} (hx : (ℓ : PadicUnramifiedDvr.{u} ℓ d) * x = 0) :
    x = 0 := by
  let pb := dvrPowerBasis.{u} ℓ d
  have hsmul : (ℓ : ℤ_[ℓ]) • x = 0 := by rwa [Algebra.smul_def, map_natCast]
  apply pb.basis.ext_elem
  intro i
  have hi : (ℓ : ℤ_[ℓ]) * pb.basis.repr x i = 0 := by
    have h := congrArg (fun z ↦ pb.basis.repr z i) hsmul
    simpa only [map_smul, map_zero, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] using h
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)

private lemma dvrExists_pow_mul_unit.{u} {ℓ d : ℕ} [Fact ℓ.Prime]
    {x : PadicUnramifiedDvr.{u} ℓ d} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : (PadicUnramifiedDvr.{u} ℓ d)ˣ),
      x = (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ k * (u : PadicUnramifiedDvr.{u} ℓ d) := by
  classical
  have _ := dvrIsAdicComplete_spanEll.{u} ℓ d
  have hex : ∃ n : ℕ, x ∉ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} ^ n := by
    by_contra hall
    push Not at hall
    have h0 : x = 0 :=
      IsHausdorff.haus' (I := Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)}) x fun n ↦ by
        rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
        exact hall n
    exact hx h0
  let m : ℕ := Nat.find hex
  have hm_not : x ∉ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} ^ m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero, Ideal.one_eq_top] at hm_not
    exact hm_not Submodule.mem_top
  let k : ℕ := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hk_mem : x ∈ Ideal.span {(ℓ : PadicUnramifiedDvr.{u} ℓ d)} ^ k :=
    not_not.mp (Nat.find_min hex (by omega : k < m))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hk_mem
  obtain ⟨u, hu⟩ := hk_mem
  have hu_not : u ∉ IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d) := by
    rw [← padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} ℓ d, Ideal.mem_span_singleton]
    rintro ⟨v, hv⟩
    apply hm_not
    rw [← hkm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩
  have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_not
  exact ⟨k, hu_unit.unit, by rw [hu, IsUnit.unit_spec]⟩

/-- Integral domain instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instIsDomainPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsDomain (PadicUnramifiedDvr.{u} ℓ d) := by
  have _ : NoZeroDivisors (PadicUnramifiedDvr.{u} ℓ d) := ⟨fun {a b} hab ↦ by
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    obtain ⟨k, u, rfl⟩ := dvrExists_pow_mul_unit.{u} ha
    obtain ⟨m, v, rfl⟩ := dvrExists_pow_mul_unit.{u} hb
    have hpow0 : (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ (k + m) = 0 := by
      have h1 : (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ (k + m) *
          ((u * v : (PadicUnramifiedDvr.{u} ℓ d)ˣ) : PadicUnramifiedDvr.{u} ℓ d) = 0 := by
        rw [Units.val_mul, pow_add]; linear_combination hab
      calc (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ (k + m)
          = (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ (k + m) *
              ((u * v : (PadicUnramifiedDvr.{u} ℓ d)ˣ) : PadicUnramifiedDvr.{u} ℓ d) *
              (((u * v)⁻¹ : (PadicUnramifiedDvr.{u} ℓ d)ˣ) : PadicUnramifiedDvr.{u} ℓ d) := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = 0 := by rw [h1, zero_mul]
    have hpow_ne : ∀ n : ℕ, (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ n ≠ 0 := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact one_ne_zero
      | succ n ih => rw [pow_succ']; exact fun h ↦ ih (dvrEll_mul_cancel.{u} h)
    exact hpow_ne (k + m) hpow0⟩
  exact NoZeroDivisors.to_isDomain _

/-- Principal ideal ring instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instIsPrincipalIdealRingPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsPrincipalIdealRing (PadicUnramifiedDvr.{u} ℓ d) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact ⟨0, by simp [hbot]⟩
  · have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ ∃ u : (PadicUnramifiedDvr.{u} ℓ d)ˣ,
        x = (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ n * (u : PadicUnramifiedDvr.{u} ℓ d) := by
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext x
        exact ⟨fun hx ↦ Ideal.mem_bot.mpr (hall x hx), fun hx ↦ (Ideal.mem_bot.mp hx) ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      obtain ⟨n, u, rfl⟩ := dvrExists_pow_mul_unit.{u} hx0
      exact ⟨n, _, hxI, hx0, u, rfl⟩
    let k : ℕ := Nat.find hex
    obtain ⟨x₀, hx₀I, _, u₀, hx₀_eq⟩ := Nat.find_spec hex
    have hpow_mem : (ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ k ∈ I := by
      have hmul : x₀ * ((u₀⁻¹ : (PadicUnramifiedDvr.{u} ℓ d)ˣ) : PadicUnramifiedDvr.{u} ℓ d) ∈ I :=
        I.mul_mem_right _ hx₀I
      rwa [hx₀_eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
    refine ⟨(ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ k, ?_⟩
    apply le_antisymm
    · intro y hyI
      by_cases hy0 : y = 0
      · rw [hy0]; exact Ideal.zero_mem _
      · obtain ⟨m, v, rfl⟩ := dvrExists_pow_mul_unit.{u} hy0
        have hkm : k ≤ m := Nat.find_min' hex ⟨_, hyI, hy0, v, rfl⟩
        rw [Ideal.mem_span_singleton]
        exact ⟨(ℓ : PadicUnramifiedDvr.{u} ℓ d) ^ (m - k) * (v : PadicUnramifiedDvr.{u} ℓ d), by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]⟩
    · exact (Ideal.span_singleton_le_iff_mem I).mpr hpow_mem

/-- Discrete valuation ring instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instIsDiscreteValuationRingPadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    IsDiscreteValuationRing (PadicUnramifiedDvr.{u} ℓ d) := by
  refine ⟨?_⟩
  rw [← padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} ℓ d]
  intro hbot
  have hℓ0 : (ℓ : PadicUnramifiedDvr.{u} ℓ d) = 0 := Ideal.span_singleton_eq_bot.mp hbot
  exact one_ne_zero (dvrEll_mul_cancel.{u} (by rw [hℓ0, zero_mul]))

/-- Explicit residue-field ring isomorphism
`PadicUnramifiedDvr.{u} ℓ d ⧸ maximalIdeal ≃+* AdjoinRoot Pbar`. -/
@[expose]
def padicUnramifiedResidueEquiv.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    (PadicUnramifiedDvr.{u} ℓ d ⧸ IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d)) ≃+*
      AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod) :=
  (Ideal.quotEquivOfEq ((padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} ℓ d).symm.trans
      (padicUnramifiedRedHom_ker.{u} ℓ d).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (padicUnramifiedRedHom_surjective.{u} ℓ d))

/-- Evaluation of `padicUnramifiedResidueEquiv` on a residue quotient class. -/
@[simp]
theorem padicUnramifiedResidueEquiv_mk.{u} (ℓ d : ℕ) [Fact ℓ.Prime]
    (x : PadicUnramifiedDvr.{u} ℓ d) :
    padicUnramifiedResidueEquiv.{u} ℓ d
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d)) x) =
      padicUnramifiedRedHom.{u} ℓ d x := rfl

/-- Finite residue-field instance on `PadicUnramifiedDvr.{u} ℓ d`. -/
instance instFiniteResiduePadicUnramifiedDvr.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Finite (PadicUnramifiedDvr.{u} ℓ d ⧸
      IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d)) := by
  have hPbar_ne : (padicUnramifiedPoly ℓ d).map (PadicInt.toZMod (p := ℓ)) ≠ 0 :=
    (padicUnramifiedPoly_spec ℓ d).2.2.ne_zero
  let b := AdjoinRoot.powerBasisAux hPbar_ne
  have _ : Finite (AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod)) :=
    Finite.of_equiv _ b.equivFun.symm.toEquiv
  exact Finite.of_equiv _ (padicUnramifiedResidueEquiv.{u} ℓ d).symm.toEquiv

/-- When $\ell \nmid d$, `PadicUnramifiedDvr.{u} ℓ d` has $\mathbb{Z}_\ell$-rank equal to
$f = \mathrm{ord}_d(\ell) \le d$. -/
theorem padicUnramifiedDvr_finrank_eq_and_le.{u} {ℓ d : ℕ} [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ d)) :
    Module.finrank ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) = padicUnramifiedDegree ℓ d ∧
      Module.finrank ℤ_[ℓ] (PadicUnramifiedDvr.{u} ℓ d) ≤ d := by
  rw [padicUnramifiedDvr_finrank.{u} ℓ d, padicUnramifiedEffDeg_eq hndvd]
  exact ⟨rfl, (padicUnramifiedDegree_pos_dvd_totient_and_sub_one hndvd).2.2.1⟩

/-- Exact residue-field cardinality
`Nat.card (PadicUnramifiedDvr.{u} ℓ d ⧸ maximalIdeal) = ℓ ^ padicUnramifiedEffDeg ℓ d`. -/
@[simp]
theorem padicUnramifiedDvr_natCard_residue.{u} (ℓ d : ℕ) [Fact ℓ.Prime] :
    Nat.card (PadicUnramifiedDvr.{u} ℓ d ⧸
        IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{u} ℓ d)) =
      ℓ ^ padicUnramifiedEffDeg ℓ d := by
  have hPspec := padicUnramifiedPoly_spec ℓ d
  have hPbar_ne : (padicUnramifiedPoly ℓ d).map (PadicInt.toZMod (p := ℓ)) ≠ 0 :=
    hPspec.2.2.ne_zero
  have hPbar_deg : ((padicUnramifiedPoly ℓ d).map (PadicInt.toZMod (p := ℓ))).natDegree =
      padicUnramifiedEffDeg ℓ d := (hPspec.1.natDegree_map _).trans hPspec.2.1
  let b := AdjoinRoot.powerBasisAux hPbar_ne
  have hcardA : Nat.card (AdjoinRoot ((padicUnramifiedPoly ℓ d).map PadicInt.toZMod)) =
      ℓ ^ padicUnramifiedEffDeg ℓ d := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPbar_deg]
  exact (Nat.card_congr (padicUnramifiedResidueEquiv.{u} ℓ d).toEquiv).trans hcardA

end UnramifiedDvrConstruction

/-! ### 3. Hensel--Teichmüller Lifting of Primitive Roots of Unity -/

section HenselRootLifting

/-- **Hensel--Teichmüller Lifting of Exact-Order Roots of Unity**: in any local ring `𝒪` that is
`IsAdicComplete` at its maximal ideal, any residue unit `ζbar ∈ (𝒪 ⧸ maximalIdeal 𝒪)ˣ` of exact
order `d` lifts to a unit `ζ ∈ 𝒪ˣ` with `ζ ^ d = 1` and `orderOf ζ = d` (automatically deriving
`IsUnit (d : 𝒪)` when `d ≠ 0` and lifting directly when `d = 0`). -/
theorem padicCharDvr_hensel_lift_rootOfUnity {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] {d : ℕ}
    (ζbar : (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)ˣ) (hord : orderOf ζbar = d) :
    ∃ ζ : 𝒪ˣ, ζ ^ d = 1 ∧ orderOf ζ = d ∧
      Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) :
        𝒪 →* 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ζ = ζbar := by
  obtain ⟨x₀, hx₀_res⟩ := Ideal.Quotient.mk_surjective (ζbar : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)
  have hx₀_unit : IsUnit x₀ := by
    refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ ζbar.ne_zero ?_
    rw [← hx₀_res, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  by_cases hd0 : d = 0
  · subst hd0
    let ζ : 𝒪ˣ := hx₀_unit.unit
    have hζ_val : (ζ : 𝒪) = x₀ := IsUnit.unit_spec hx₀_unit
    have hζ_map : Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) :
        𝒪 →* 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ζ = ζbar :=
      Units.ext (by change Ideal.Quotient.mk _ (ζ : 𝒪) = _; rw [hζ_val, hx₀_res])
    have hdvd0 : 0 ∣ orderOf ζ := by
      rw [← hord]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← hζ_map, ← map_pow, pow_orderOf_eq_one, map_one]
    exact ⟨ζ, pow_zero ζ, zero_dvd_iff.mp hdvd0, hζ_map⟩
  · have hd_unit : IsUnit (d : 𝒪) := by
      let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
      let _ : Field k := Ideal.Quotient.field (IsLocalRing.maximalIdeal 𝒪)
      refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ ?_
      have hdk0 : ((d : ℕ) : k) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪))]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have hpdvd : ringChar k ∣ d := ringChar.dvd hdk0
      have hp0 : ringChar k ≠ 0 := fun h0 ↦ hd0 (zero_dvd_iff.mp (h0 ▸ hpdvd))
      have hp_prime : (ringChar k).Prime :=
        (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
      have _ : Fact (ringChar k).Prime := ⟨hp_prime⟩
      obtain ⟨m, rfl⟩ := hpdvd
      have hm0 : m ≠ 0 := fun hm ↦ hd0 (by rw [hm, mul_zero])
      have hpow_d : ζbar ^ (ringChar k * m) = 1 := hord ▸ pow_orderOf_eq_one ζbar
      have hval_pow : ((ζbar ^ m : kˣ) : k) ^ ringChar k = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hpow_d, Units.val_one]
      have hsub_pow : (((ζbar ^ m : kˣ) : k) - 1) ^ ringChar k = 0 := by
        rw [sub_pow_char, hval_pow, one_pow, sub_self]
      have hzm1 : ζbar ^ m = 1 := Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub_pow))
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hord ▸ orderOf_dvd_of_pow_eq_one hzm1)
      have h2 := hp_prime.two_le
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      nlinarith
    have _ : HenselianLocalRing 𝒪 := TauCeti.IsAdicComplete.henselianLocalRing 𝒪
    have hres_pow : IsLocalRing.residue 𝒪 x₀ ^ d = IsLocalRing.residue 𝒪 1 := by
      change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x₀) ^ d =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) 1
      rw [hx₀_res, map_one, show (ζbar : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ d =
        ((ζbar ^ d : (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)ˣ) : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) from rfl,
        ← hord, pow_orderOf_eq_one, Units.val_one]
    obtain ⟨x, hx_pow, hx_res⟩ :=
      TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hd_unit hx₀_unit hres_pow
    have hx_res_eq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x =
        (ζbar : 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) :=
      (show Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x₀ from hx_res).trans hx₀_res
    have hx_unit : IsUnit x := by
      refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ ζbar.ne_zero ?_
      rw [← hx_res_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    let ζ : 𝒪ˣ := hx_unit.unit
    have hζ_val : (ζ : 𝒪) = x := IsUnit.unit_spec hx_unit
    have hζ_pow : ζ ^ d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ_val, hx_pow]; rfl)
    have hζ_map : Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) :
        𝒪 →* 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ζ = ζbar :=
      Units.ext (by change Ideal.Quotient.mk _ (ζ : 𝒪) = _; rw [hζ_val, hx_res_eq])
    have hord_dvd_d : orderOf ζ ∣ d := orderOf_dvd_of_pow_eq_one hζ_pow
    have hd_dvd_ord : d ∣ orderOf ζ := by
      rw [← hord]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← hζ_map, ← map_pow, pow_orderOf_eq_one, map_one]
    exact ⟨ζ, hζ_pow, Nat.dvd_antisymm hord_dvd_d hd_dvd_ord, hζ_map⟩

/-- For every prime $\ell$ and $d \in \mathbb{N}$ with $\ell \nmid d$, `PadicUnramifiedDvr.{u} ℓ d`
contains a unit $\zeta$ with $\zeta^d = 1$ and $\mathrm{orderOf}\ \zeta = d$. -/
theorem padicUnramifiedDvr_exists_primitive_rootOfUnity.{u} {ℓ d : ℕ} [hℓ : Fact ℓ.Prime]
    (hndvd : ¬ (ℓ ∣ d)) :
    ∃ ζ : (PadicUnramifiedDvr.{u} ℓ d)ˣ, ζ ^ d = 1 ∧ orderOf ζ = d := by
  classical
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero ℓ)
  let 𝒪 := PadicUnramifiedDvr.{u} ℓ d
  let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
  let _ : Field k := Ideal.Quotient.field (IsLocalRing.maximalIdeal 𝒪)
  let _ : Fintype k := Fintype.ofFinite k
  have hf_spec := padicUnramifiedDegree_pos_dvd_totient_and_sub_one hndvd
  have hcard_k : Fintype.card k = ℓ ^ padicUnramifiedDegree ℓ d := by
    rw [← Nat.card_eq_fintype_card, padicUnramifiedDvr_natCard_residue.{u} ℓ d,
      padicUnramifiedEffDeg_eq hndvd]
  have hcard_units : Fintype.card kˣ = ℓ ^ padicUnramifiedDegree ℓ d - 1 := by
    rw [Fintype.card_units, hcard_k]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_g : orderOf g = ℓ ^ padicUnramifiedDegree ℓ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  let q : ℕ := (ℓ ^ padicUnramifiedDegree ℓ d - 1) / d
  have hqd : q * d = ℓ ^ padicUnramifiedDegree ℓ d - 1 := Nat.div_mul_cancel hf_spec.2.2.2
  have hq_pos : 0 < q := by
    have hpow_gt : 1 < ℓ ^ padicUnramifiedDegree ℓ d :=
      one_lt_pow₀ hℓ.out.one_lt (Nat.pos_iff_ne_zero.mp hf_spec.1)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hpow_gt) hf_spec.2.2.2) hd
  let ζbar : kˣ := g ^ q
  have hord_ζbar : orderOf ζbar = d := by
    rw [orderOf_pow' g hq_pos.ne', hord_g]
    have hgcd : Nat.gcd (ℓ ^ padicUnramifiedDegree ℓ d - 1) q = q :=
      Nat.gcd_eq_right ⟨d, by rw [← hqd, mul_comm]⟩
    rw [hgcd, ← hqd, Nat.mul_div_cancel_left d hq_pos]
  obtain ⟨ζ, hpow, hord, _⟩ := padicCharDvr_hensel_lift_rootOfUnity ζbar hord_ζbar
  exact ⟨ζ, hpow, hord⟩

end HenselRootLifting

/-! ### 4. Full Character Splitting for Finite Abelian Groups and Abelian Number Fields -/

section CharacterSplitting

private def zmodCharOfRoot {n : ℕ} [NeZero n] {𝒪 : Type*} [CommRing 𝒪]
    (ω : 𝒪ˣ) (hω : ω ^ n = 1) (k : Fin n) : Multiplicative (ZMod n) →* 𝒪ˣ where
  toFun x := ω ^ (k.1 * (Multiplicative.toAdd x).val)
  map_one' := by simp
  map_mul' x y := by
    change ω ^ (k.1 * ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod n).val)) =
      ω ^ (k.1 * (Multiplicative.toAdd x).val) * ω ^ (k.1 * (Multiplicative.toAdd y).val)
    rw [← pow_add, ← mul_add, ZMod.val_add]
    set a := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
    have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
    conv_rhs => rw [hdiv, mul_add, pow_add, show k.1 * (n * (a / n)) = n * (k.1 * (a / n)) by ring,
      pow_mul, hω, one_pow, one_mul]

/-- **Full Character Splitting from an Exponent-Order Root of Unity**: if `G` is a finite
commutative group and an integral domain `𝒪` contains a unit `ζ : 𝒪ˣ` of exact order
`Monoid.exponent G`, then `G →* 𝒪ˣ` is finite of exact cardinality `Fintype.card G`. -/
theorem padicCharDvr_natCard_monoidHom_eq_of_rootOfUnity {G 𝒪 : Type*}
    [Group G] [IsMulCommutative G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪]
    (ζ : 𝒪ˣ) (hord : orderOf ζ = Monoid.exponent G) :
    Finite (G →* 𝒪ˣ) ∧ Nat.card (G →* 𝒪ˣ) = Fintype.card G := by
  classical
  let _ : CommGroup G := { ‹Group G› with mul_comm := fun a b ↦ IsMulCommutative.is_comm.comm a b }
  obtain ⟨hfin, hle⟩ := finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := 𝒪)
  let _ : Finite (G →* 𝒪ˣ) := hfin
  obtain ⟨ι, hι, n, hn_gt, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let _ : Fintype ι := hι
  have _ : ∀ i : ι, NeZero (n i) := fun i ↦ ⟨by have := hn_gt i; omega⟩
  have _ : ∀ i : ι, Fact (1 < n i) := fun i ↦ ⟨hn_gt i⟩
  have hn_dvd : ∀ i : ι, n i ∣ Monoid.exponent G := by
    intro i
    let g_i : G := e.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hord_gi : orderOf g_i = n i := by
      rw [orderOf_eq_iff (by have := hn_gt i; omega)]
      refine ⟨?_, fun m hm_lt hm_pos hm_eq ↦ ?_⟩
      · apply e.injective
        rw [map_pow, map_one, e.apply_symm_apply]
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply, ← ofAdd_nsmul,
            nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
        · simp only [Pi.pow_apply, Pi.mulSingle_eq_of_ne hji, one_pow, Pi.one_apply]
      · have hev := congrArg (fun f ↦ Multiplicative.toAdd (e f i)) hm_eq
        dsimp only [g_i] at hev
        simp only [map_pow, map_one, e.apply_symm_apply, Pi.pow_apply, Pi.mulSingle_eq_same,
          Pi.one_apply, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one] at hev
        have hdvd : n i ∣ m := (ZMod.natCast_eq_zero_iff m (n i)).mp hev
        exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)
    exact hord_gi ▸ Monoid.order_dvd_exponent g_i
  let ω : (i : ι) → 𝒪ˣ := fun i ↦ ζ ^ (Monoid.exponent G / n i)
  have hord_ω : ∀ i : ι, orderOf (ω i) = n i := by
    intro i
    have hd_pos : 0 < Monoid.exponent G := Monoid.exponent_pos_of_exists
      (Fintype.card G) Fintype.card_pos fun _ ↦ pow_card_eq_one
    have hq_pos : 0 < Monoid.exponent G / n i :=
      Nat.div_pos (Nat.le_of_dvd hd_pos (hn_dvd i)) (by have := hn_gt i; omega)
    rw [orderOf_pow' ζ hq_pos.ne', hord]
    have hgcd : Nat.gcd (Monoid.exponent G) (Monoid.exponent G / n i) =
        Monoid.exponent G / n i :=
      Nat.gcd_eq_right ⟨n i, (Nat.div_mul_cancel (hn_dvd i)).symm⟩
    rw [hgcd]
    exact Nat.div_eq_of_eq_mul_right hq_pos (Nat.div_mul_cancel (hn_dvd i)).symm
  have hω_pow : ∀ i : ι, ω i ^ n i = 1 := fun i ↦ hord_ω i ▸ pow_orderOf_eq_one (ω i)
  let Φ : ((i : ι) → Fin (n i)) → (G →* 𝒪ˣ) := fun k ↦
    { toFun := fun g ↦ ∏ i : ι, zmodCharOfRoot (ω i) (hω_pow i) (k i) (e g i)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_mul, Pi.mul_apply, map_mul] }
  have hΦ_inj : Function.Injective Φ := by
    intro k₁ k₂ hEq
    funext i
    let g_i : G := e.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hval := DFunLike.congr_fun hEq g_i
    have heval : ∀ k : (j : ι) → Fin (n j), Φ k g_i = ω i ^ (k i).1 := fun k ↦ by
      change (∏ j : ι, zmodCharOfRoot (ω j) (hω_pow j) (k j) (e g_i j)) = ω i ^ (k i).1
      rw [Finset.prod_eq_single i]
      · simp only [g_i, e.apply_symm_apply, Pi.mulSingle_eq_same, zmodCharOfRoot,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_one, mul_one]
      · intro j _ hji
        simp only [g_i, e.apply_symm_apply, Pi.mulSingle_eq_of_ne hji, map_one]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [heval k₁, heval k₂] at hval
    apply Fin.ext
    have hlt1 : (k₁ i).1 < orderOf (ω i) := by rw [hord_ω i]; exact (k₁ i).2
    have hlt2 : (k₂ i).1 < orderOf (ω i) := by rw [hord_ω i]; exact (k₂ i).2
    rcases le_total (k₁ i).1 (k₂ i).1 with h12 | h21
    · have hsub1 : ω i ^ ((k₂ i).1 - (k₁ i).1) = 1 := by
        apply mul_left_cancel (a := ω i ^ (k₁ i).1)
        rw [← pow_add, Nat.add_sub_of_le h12, mul_one, hval]
      have hdvd := orderOf_dvd_of_pow_eq_one hsub1
      by_contra hne
      have hpos : 0 < (k₂ i).1 - (k₁ i).1 := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    · have hsub1 : ω i ^ ((k₁ i).1 - (k₂ i).1) = 1 := by
        apply mul_left_cancel (a := ω i ^ (k₂ i).1)
        rw [← pow_add, Nat.add_sub_of_le h21, mul_one, hval]
      have hdvd := orderOf_dvd_of_pow_eq_one hsub1
      by_contra hne
      have hpos : 0 < (k₁ i).1 - (k₂ i).1 := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hcard_ge : Fintype.card G ≤ Nat.card (G →* 𝒪ˣ) := by
    have hcard_dom : Nat.card ((i : ι) → Fin (n i)) = Fintype.card G := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_congr e.toEquiv, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_fin, Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (n i)) ≃
        ZMod (n i))]
      exact (ZMod.card (n i)).symm
    exact hcard_dom ▸ Nat.card_le_card_of_injective Φ hΦ_inj
  exact ⟨hfin, le_antisymm hle hcard_ge⟩

/-- **Finite Abelian Character-Splitting Theorem over `PadicUnramifiedDvr.{u}`**: for every finite
commutative group `G` with `¬ (ℓ ∣ Fintype.card G)`, the canonical unramified complete DVR
`𝒪 := PadicUnramifiedDvr.{u} ℓ (Monoid.exponent G)` has `Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪`,
`Module.finrank ℤ_[ℓ] 𝒪 ≤ Monoid.exponent G ≤ Fintype.card G`, and full character splitting
`Nat.card (G →* 𝒪ˣ) = Fintype.card G`. -/
theorem padicUnramifiedDvr_charSplitting_finiteAbelian.{u} {ℓ : ℕ} [Fact ℓ.Prime]
    (G : Type*) [Group G] [IsMulCommutative G] [Fintype G]
    (hndvd : ¬ (ℓ ∣ Fintype.card G)) :
    let d := Monoid.exponent G
    let 𝒪 := PadicUnramifiedDvr.{u} ℓ d
    Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 ∧
      Module.finrank ℤ_[ℓ] 𝒪 ≤ d ∧
      d ≤ Fintype.card G ∧
      Nat.card (G →* 𝒪ˣ) = Fintype.card G := by
  dsimp only
  let d := Monoid.exponent G
  have hd_dvd : d ∣ Fintype.card G := Group.exponent_dvd_card
  have hd_le : d ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos hd_dvd
  have hndvd_d : ¬ (ℓ ∣ d) := fun h ↦ hndvd (h.trans hd_dvd)
  obtain ⟨ζ, _, hord⟩ := padicUnramifiedDvr_exists_primitive_rootOfUnity.{u} hndvd_d
  have hsplit := padicCharDvr_natCard_monoidHom_eq_of_rootOfUnity (G := G) ζ hord
  exact ⟨padicUnramifiedDvr_span_ell_eq_maximalIdeal.{u} ℓ d,
    (padicUnramifiedDvr_finrank_eq_and_le.{u} hndvd_d).2, hd_le, hsplit.2⟩

/-- **Canonical Unramified Character-Splitting Specification for Abelian Number Fields**: for any
abelian number field `E : Type u` with `¬ (ℓ ∣ Module.finrank ℚ E)`, the canonical DVR
`𝒪 := PadicUnramifiedDvr.{u} ℓ (Monoid.exponent (E ≃ₐ[ℚ] E))` is unramified over `ℤ_[ℓ]`, satisfies
`Module.finrank ℤ_[ℓ] 𝒪 ≤ Module.finrank ℚ E`, and splits all characters of `Gal(E / ℚ)`. -/
theorem padicUnramifiedDvr_abelianNumberField_spec.{u} {ℓ : ℕ} [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    (hndvd : ¬ (ℓ ∣ Module.finrank ℚ E)) :
    let 𝒪 := PadicUnramifiedDvr.{u} ℓ (Monoid.exponent (E ≃ₐ[ℚ] E))
    Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 ∧
      Module.finrank ℤ_[ℓ] 𝒪 ≤ Module.finrank ℚ E ∧
      Nat.card ((E ≃ₐ[ℚ] E) →* 𝒪ˣ) = Fintype.card (E ≃ₐ[ℚ] E) := by
  dsimp only
  have hcard : Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E]
  have hndvd_G : ¬ (ℓ ∣ Fintype.card (E ≃ₐ[ℚ] E)) := hcard.symm ▸ hndvd
  obtain ⟨hunram, hrk, hd_le, hchars⟩ :=
    padicUnramifiedDvr_charSplitting_finiteAbelian.{u} (ℓ := ℓ) (E ≃ₐ[ℚ] E) hndvd_G
  exact ⟨hunram, hrk.trans (hd_le.trans hcard.le), hchars⟩

/-- **Zero-Hypothesis Existence of an Unramified Character-Splitting Complete $\mathbb{Z}_\ell$-DVR
in Arbitrary Universe `Type u`**: for any prime $\ell$ and abelian number field `E : Type u` with
`¬ (ℓ ∣ Module.finrank ℚ E)`, produces `𝒪 : Type u` carrying full `CommRing`, `IsDomain`,
`IsDiscreteValuationRing`, `IsAdicComplete`, `Algebra ℤ_[ℓ]`, `Module.Finite ℤ_[ℓ]`,
`Module.Free ℤ_[ℓ]`, and `Finite (𝒪 ⧸ maximalIdeal 𝒪)` instances, with
`Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪`, `Module.finrank ℤ_[ℓ] 𝒪 ≤ Module.finrank ℚ E`, and
`Nat.card ((E ≃ₐ[ℚ] E) →* 𝒪ˣ) = Fintype.card (E ≃ₐ[ℚ] E)`. -/
theorem exists_unramified_charSplitting_padicDvr.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    (hndvd : ¬ (ℓ ∣ Module.finrank ℚ E)) :
    ∃ (𝒪 : Type u) (_ : CommRing 𝒪) (_ : IsDomain 𝒪) (_ : IsDiscreteValuationRing 𝒪)
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪) (_ : Algebra ℤ_[ℓ] 𝒪)
      (_ : Module.Finite ℤ_[ℓ] 𝒪) (_ : Module.Free ℤ_[ℓ] 𝒪)
      (_ : Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)),
      Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 ∧
      Module.finrank ℤ_[ℓ] 𝒪 ≤ Module.finrank ℚ E ∧
      Nat.card ((E ≃ₐ[ℚ] E) →* 𝒪ˣ) = Fintype.card (E ≃ₐ[ℚ] E) :=
  ⟨PadicUnramifiedDvr.{u} ℓ (Monoid.exponent (E ≃ₐ[ℚ] E)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    padicUnramifiedDvr_abelianNumberField_spec.{u} E hndvd⟩

end CharacterSplitting

/-! ### 5. Closed Ground Witnesses (`ℓ = 11`) and `ℓ ∣ d` Sharpness Obstructions -/

section GroundWitnessesAndSharpness

/-- **Closed Ground Witnesses at $\ell = 11$**:
1. At `(ℓ = 11, d = 2)` (matching `Monoid.exponent (Gal(ℚ(ζ_4) / ℚ)) = 2`):
   `f = 1`, `Module.finrank ℤ_[11] (PadicUnramifiedDvr.{0} 11 2) = 1`, residue cardinality `11`,
   exact order-`2` root of unity, and full character splitting on `CyclotomicField 4 ℚ`;
2. At `(ℓ = 11, d = 4)`: `f = 2`, `4 ∣ 11^2 - 1`, `Module.finrank ℤ_[11] = 2 ≤ 4`, residue
   cardinality `121`, and exact order-`4` root of unity;
3. At `(ℓ = 11, d = 7)`: `f = 3 ≤ 6 = φ(7)`, `7 ∣ 11^3 - 1`, `Module.finrank ℤ_[11] = 3 ≤ 6`,
   residue cardinality `1331`, and exact order-`7` root of unity. -/
theorem padicCharDvr_ground_witnesses_ell11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let E := CyclotomicField 4 ℚ
    let _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
    let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {4} ℚ E
    (padicUnramifiedDegree 11 2 = 1 ∧
      Module.finrank ℤ_[11] (PadicUnramifiedDvr.{0} 11 2) = 1 ∧
      Nat.card (PadicUnramifiedDvr.{0} 11 2 ⧸
        IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{0} 11 2)) = 11 ∧
      (∃ ζ : (PadicUnramifiedDvr.{0} 11 2)ˣ, ζ ^ 2 = 1 ∧ orderOf ζ = 2) ∧
      (let 𝒪 := PadicUnramifiedDvr.{0} 11 (Monoid.exponent (E ≃ₐ[ℚ] E))
       Ideal.span {(11 : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 ∧
       Module.finrank ℤ_[11] 𝒪 ≤ Module.finrank ℚ E ∧
       Nat.card ((E ≃ₐ[ℚ] E) →* 𝒪ˣ) = Fintype.card (E ≃ₐ[ℚ] E))) ∧
    (padicUnramifiedDegree 11 4 = 2 ∧
      Module.finrank ℤ_[11] (PadicUnramifiedDvr.{0} 11 4) = 2 ∧
      Nat.card (PadicUnramifiedDvr.{0} 11 4 ⧸
        IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{0} 11 4)) = 121 ∧
      ∃ ζ : (PadicUnramifiedDvr.{0} 11 4)ˣ, ζ ^ 4 = 1 ∧ orderOf ζ = 4) ∧
    (padicUnramifiedDegree 11 7 = 3 ∧
      3 ≤ Nat.totient 7 ∧
      Module.finrank ℤ_[11] (PadicUnramifiedDvr.{0} 11 7) = 3 ∧
      Nat.card (PadicUnramifiedDvr.{0} 11 7 ⧸
        IsLocalRing.maximalIdeal (PadicUnramifiedDvr.{0} 11 7)) = 1331 ∧
      ∃ ζ : (PadicUnramifiedDvr.{0} 11 7)ˣ, ζ ^ 7 = 1 ∧ orderOf ζ = 7) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let E := CyclotomicField 4 ℚ
  let _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {4} ℚ E
  have h11_2 : padicUnramifiedDegree 11 2 = 1 := by
    change orderOf ((11 : ℕ) : ZMod 2) = 1
    have h1 : ((11 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff 11 1 2).mpr (by norm_num [Nat.ModEq])
    rw [h1, Nat.cast_one, orderOf_one]
  have h11_4 : padicUnramifiedDegree 11 4 = 2 := by
    change orderOf ((11 : ℕ) : ZMod 4) = 2
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, fun m hm2 hm0 hpow ↦ ?_⟩
    · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      norm_num [Nat.ModEq]
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [pow_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hpow
      norm_num [Nat.ModEq] at hpow
  have h11_7 : padicUnramifiedDegree 11 7 = 3 := by
    change orderOf ((11 : ℕ) : ZMod 7) = 3
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, fun m hm3 hm0 hpow ↦ ?_⟩
    · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      norm_num [Nat.ModEq]
    · have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · rw [pow_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hpow
        norm_num [Nat.ModEq] at hpow
      · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hpow
        norm_num [Nat.ModEq] at hpow
  have hdegE : Module.finrank ℚ E = 2 := by
    have hirr : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by norm_num)
    have h := IsCyclotomicExtension.finrank E hirr
    have htot4 : Nat.totient 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
      norm_num
    exact h.trans htot4
  have hndvdE : ¬ (11 ∣ Module.finrank ℚ E) := by rw [hdegE]; norm_num
  have hrk2 := (padicUnramifiedDvr_finrank_eq_and_le.{0} (ℓ := 11) (d := 2) (by norm_num)).1
  have hrk4 := (padicUnramifiedDvr_finrank_eq_and_le.{0} (ℓ := 11) (d := 4) (by norm_num)).1
  have hrk7 := (padicUnramifiedDvr_finrank_eq_and_le.{0} (ℓ := 11) (d := 7) (by norm_num)).1
  have hcard2 := padicUnramifiedDvr_natCard_residue.{0} 11 2
  have hcard4 := padicUnramifiedDvr_natCard_residue.{0} 11 4
  have hcard7 := padicUnramifiedDvr_natCard_residue.{0} 11 7
  rw [padicUnramifiedEffDeg_eq (by norm_num), h11_2] at hcard2
  rw [padicUnramifiedEffDeg_eq (by norm_num), h11_4] at hcard4
  rw [padicUnramifiedEffDeg_eq (by norm_num), h11_7] at hcard7
  refine ⟨⟨h11_2, hrk2.trans h11_2, by simpa using hcard2,
      padicUnramifiedDvr_exists_primitive_rootOfUnity.{0} (by norm_num),
      padicUnramifiedDvr_abelianNumberField_spec.{0} E hndvdE⟩,
    ⟨h11_4, hrk4.trans h11_4, by simpa using hcard4,
      padicUnramifiedDvr_exists_primitive_rootOfUnity.{0} (by norm_num)⟩,
    ⟨h11_7, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]; norm_num,
      hrk7.trans h11_7, by simpa using hcard7,
      padicUnramifiedDvr_exists_primitive_rootOfUnity.{0} (by norm_num)⟩⟩

private lemma charP_residue_of_unramified {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (hunram : Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪) :
    CharP (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ℓ := by
  let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
  have hℓk : ((ℓ : ℕ) : k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hunram ▸ Ideal.mem_span_singleton_self (ℓ : 𝒪))
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨q, hq⟩ ↦ by rw [hq, Nat.cast_mul, hℓk, zero_mul]⟩⟩
  by_contra hnd
  have hcop : Nat.Coprime ℓ n := hℓ.out.coprime_iff_not_dvd.mpr hnd
  have hbez := Nat.gcd_eq_gcd_ab ℓ n
  rw [hcop.gcd_eq_one, Int.natCast_one] at hbez
  have h1 : (1 : k) = (ℓ : k) * (Nat.gcdA ℓ n : k) + (n : k) * (Nat.gcdB ℓ n : k) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → k) hbez
  rw [hℓk, hn, zero_mul, zero_mul, add_zero] at h1
  exact one_ne_zero h1

/-- **Sharpness Obstructions when $\ell \mid d$**:
1. At $\ell = 11, d = 11$, `padicUnramifiedDegree 11 11 = 0` and $11 \nmid 11^f - 1$ for every
   $f \ge 1$;
2. For every prime $\ell$, every $1 \le d$ with $\ell \mid d$, and every unramified DVR `𝒪`
   (`Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪`), the residue field unit group
   `(𝒪 ⧸ maximalIdeal 𝒪)ˣ` contains no element of exact order $d$;
3. For every odd prime $\ell$ ($3 \le \ell$) and every unramified DVR `𝒪`, `𝒪ˣ` itself contains
   no element of exact order $\ell$, so `Nat.card (Multiplicative (ZMod ℓ) →* 𝒪ˣ) = 1 < ℓ`. -/
theorem padicCharDvr_sharpness_ell_dvd_d :
    (padicUnramifiedDegree 11 11 = 0 ∧ ∀ f : ℕ, 1 ≤ f → ¬ (11 ∣ 11 ^ f - 1)) ∧
    (∀ (ℓ d : ℕ) [Fact ℓ.Prime], 1 ≤ d → ℓ ∣ d →
      ∀ (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪],
        Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 →
        ¬ ∃ ζbar : (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)ˣ, orderOf ζbar = d) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], 3 ≤ ℓ →
      ∀ (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪],
        Ideal.span {(ℓ : 𝒪)} = IsLocalRing.maximalIdeal 𝒪 →
        (¬ ∃ ζ : 𝒪ˣ, orderOf ζ = ℓ) ∧
        Nat.card (Multiplicative (ZMod ℓ) →* 𝒪ˣ) = 1) := by
  refine ⟨⟨?_, fun f hf hdvd ↦ ?_⟩, ?_, ?_⟩
  · have _ : Fact (1 < 11) := ⟨by norm_num⟩
    change orderOf ((11 : ℕ) : ZMod 11) = 0
    rw [ZMod.natCast_self, orderOf_zero]
  · have h11_pow : 11 ∣ 11 ^ f := dvd_pow_self 11 (by omega)
    have h1 : 11 ∣ 1 := by
      have hsub := Nat.dvd_sub h11_pow hdvd
      have hge : 1 ≤ 11 ^ f := Nat.one_le_pow f 11 (by norm_num)
      rwa [Nat.sub_sub_self hge] at hsub
    exact absurd (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
  · intro ℓ d hℓ hd_pos hd 𝒪 _ _ _ hunram ⟨ζbar, hord⟩
    let k := 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪
    have _ : CharP k ℓ := charP_residue_of_unramified hunram
    obtain ⟨m, rfl⟩ := hd
    have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd_pos; omega
    have hpow_d : ζbar ^ (ℓ * m) = 1 := hord ▸ pow_orderOf_eq_one ζbar
    have hval_pow : ((ζbar ^ m : kˣ) : k) ^ ℓ = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hpow_d, Units.val_one]
    have hsub_pow : (((ζbar ^ m : kˣ) : k) - 1) ^ ℓ = 0 := by
      rw [sub_pow_char, hval_pow, one_pow, sub_self]
    have hzm1 : ζbar ^ m = 1 := Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub_pow))
    have hdvd_m : ℓ * m ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one hzm1
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd_m
    have h2 := hℓ.out.two_le
    nlinarith
  · intro ℓ hℓ h3 𝒪 _ _ _ hunram
    have hℓ_irr : Irreducible (ℓ : 𝒪) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : 𝒪)).mpr hunram.symm
    have _ : CharP (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ℓ := charP_residue_of_unramified hunram
    have hno_ord : ¬ ∃ ζ : 𝒪ˣ, orderOf ζ = ℓ := by
      rintro ⟨ζ, hord⟩
      have hpow : (ζ : 𝒪) ^ ℓ = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
      have hne1 : (ζ : 𝒪) ≠ 1 := fun h1 ↦ by
        have hζ1 : ζ = 1 := Units.ext h1
        rw [hζ1, orderOf_one] at hord
        omega
      let x : 𝒪 := (ζ : 𝒪) - 1
      have hx0 : x ≠ 0 := sub_ne_zero.mpr hne1
      have hx_mem : x ∈ IsLocalRing.maximalIdeal 𝒪 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hpow_k : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪) x) ^ ℓ = 0 := by
          change (Ideal.Quotient.mk _ ((ζ : 𝒪) - 1)) ^ ℓ = 0
          rw [map_sub, map_one, sub_pow_char, ← map_pow, hpow, map_one, one_pow, sub_self]
        exact eq_zero_of_pow_eq_zero hpow_k
      obtain ⟨k, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hℓ_irr
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        rw [hk, pow_zero, mul_one] at hxu
        exact (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit) (hxu ▸ hx_mem)
      have hbin : (x + 1) ^ ℓ = 1 + (ℓ : 𝒪) * x +
          (∑ j ∈ Finset.Ico 2 ℓ, (ℓ.choose j : 𝒪) * x ^ j) + x ^ ℓ := by
        rw [add_pow]
        have hsplit : Finset.range (ℓ + 1) =
            insert 0 (insert 1 (insert ℓ (Finset.Ico 2 ℓ))) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, pow_zero, pow_one,
          one_pow, mul_one, Nat.cast_one]
        have hcong : ∑ j ∈ Finset.Ico 2 ℓ, x ^ j * (ℓ.choose j : 𝒪) =
            ∑ j ∈ Finset.Ico 2 ℓ, (ℓ.choose j : 𝒪) * x ^ j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hcong]
        ring
      have hx1 : x + 1 = (ζ : 𝒪) := by dsimp only [x]; ring
      rw [hx1, hpow] at hbin
      have hzero : (ℓ : 𝒪) * x + (∑ j ∈ Finset.Ico 2 ℓ, (ℓ.choose j : 𝒪) * x ^ j) + x ^ ℓ = 0 := by
        linear_combination -hbin
      have hdvd_mid : (ℓ : 𝒪) ^ (k + 2) ∣ ∑ j ∈ Finset.Ico 2 ℓ, (ℓ.choose j : 𝒪) * x ^ j := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        obtain ⟨hj2, hjℓ⟩ := Finset.mem_Ico.mp hj
        have hℓ_ch : ℓ ∣ ℓ.choose j := Nat.Prime.dvd_choose_self hℓ.out (by omega) hjℓ
        obtain ⟨c, hc⟩ := hℓ_ch
        have hchO : (ℓ.choose j : 𝒪) = (ℓ : 𝒪) * (c : 𝒪) := by rw [hc, Nat.cast_mul]
        have hpow_xj : (ℓ : 𝒪) ^ (k * j) ∣ x ^ j := by
          rw [hxu, mul_pow, ← pow_mul]
          exact dvd_mul_left _ _
        have hmul_dvd : (ℓ : 𝒪) ^ (1 + k * j) ∣ (ℓ.choose j : 𝒪) * x ^ j := by
          rw [hchO, pow_add, pow_one]
          exact mul_dvd_mul (dvd_mul_right (ℓ : 𝒪) (c : 𝒪)) hpow_xj
        exact (pow_dvd_pow (ℓ : 𝒪) (by nlinarith)).trans hmul_dvd
      have hdvd_top : (ℓ : 𝒪) ^ (k + 2) ∣ x ^ ℓ := by
        have hpow_xℓ : (ℓ : 𝒪) ^ (k * ℓ) ∣ x ^ ℓ := by
          rw [hxu, mul_pow, ← pow_mul]
          exact dvd_mul_left _ _
        exact (pow_dvd_pow (ℓ : 𝒪) (by nlinarith)).trans hpow_xℓ
      have hdvd_lin : (ℓ : 𝒪) ^ (k + 2) ∣ (ℓ : 𝒪) * x := by
        have hEq : (ℓ : 𝒪) * x = -((∑ j ∈ Finset.Ico 2 ℓ, (ℓ.choose j : 𝒪) * x ^ j) + x ^ ℓ) := by
          linear_combination hzero
        rw [hEq]
        exact (dvd_add hdvd_mid hdvd_top).neg_right
      rw [hxu] at hdvd_lin
      have hdvd_u : (ℓ : 𝒪) ∣ (u : 𝒪) := by
        obtain ⟨w, hw⟩ := hdvd_lin
        have hpow_eq : (ℓ : 𝒪) ^ (k + 1) * (u : 𝒪) = (ℓ : 𝒪) ^ (k + 1) * ((ℓ : 𝒪) * w) := by
          calc (ℓ : 𝒪) ^ (k + 1) * (u : 𝒪)
              = (ℓ : 𝒪) * ((u : 𝒪) * (ℓ : 𝒪) ^ k) := by rw [pow_succ]; ring
            _ = (ℓ : 𝒪) ^ (k + 2) * w := hw
            _ = (ℓ : 𝒪) ^ (k + 1) * ((ℓ : 𝒪) * w) := by rw [pow_succ]; ring
        exact ⟨w, mul_left_cancel₀ (pow_ne_zero _ hℓ_irr.ne_zero) hpow_eq⟩
      exact hℓ_irr.not_isUnit (isUnit_of_dvd_unit hdvd_u u.isUnit)
    refine ⟨hno_ord, ?_⟩
    have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have huniq : ∀ ψ : Multiplicative (ZMod ℓ) →* 𝒪ˣ, ψ = 1 := by
      intro ψ
      refine DFunLike.ext ψ 1 fun x ↦ ?_
      let g : Multiplicative (ZMod ℓ) := Multiplicative.ofAdd (1 : ZMod ℓ)
      have hψg_pow : (ψ g) ^ ℓ = 1 := by
        rw [← map_pow]
        have hg_pow : g ^ ℓ = 1 := by
          change (Multiplicative.ofAdd (1 : ZMod ℓ)) ^ ℓ = 1
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
        rw [hg_pow, map_one]
      have hψg1 : ψ g = 1 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hψg_pow
        rcases hℓ.out.eq_one_or_self_of_dvd _ hdvd with h1 | hℓ_eq
        · exact orderOf_eq_one_iff.mp h1
        · exact absurd ⟨ψ g, hℓ_eq⟩ hno_ord
      have hx_pow : x = g ^ ZMod.val (Multiplicative.toAdd x) := by
        change x = (Multiplicative.ofAdd (1 : ZMod ℓ)) ^ ZMod.val (Multiplicative.toAdd x)
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      rw [hx_pow, map_pow, hψg1, one_pow, MonoidHom.one_apply]
    have _ : Unique (Multiplicative (ZMod ℓ) →* 𝒪ˣ) := ⟨⟨1⟩, huniq⟩
    exact Nat.card_unique

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
