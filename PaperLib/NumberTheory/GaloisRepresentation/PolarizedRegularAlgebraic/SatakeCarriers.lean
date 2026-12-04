/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Satake Multiset, Euler Polynomial, and Spherical Hecke Character Carriers

Pure-Mathlib carriers and rigidity theorems for unramified Satake parameters of $\mathrm{GL}_n$
and quasi-split unitary groups $\mathrm{U}(n)$ over commutative rings and integral domains,
together with Vieta reciprocal identities, hyperoctahedral $W_{B_m}$-orbit rigidity at inert
places, conjugate-self-dual image characterizations at split places, and unramified spherical
Hecke characters on free commutative Hecke monoids.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Main definitions

- `satakeMultiset`, `heckeEigenvalue`, `satakeCharPoly`, `satakeEulerPoly`:
  unordered Satake multisets in $L^\times$, elementary symmetric Hecke eigenvalues, monic
  characteristic polynomials $\prod_{u \in M} (X - u)$, and reciprocal inverse $L$-polynomials
  $\prod_{u \in M} (1 - u X)$.
- `HyperoctahedralEquiv`, `inertSatakeMultiset`, `splitSatakePair`:
  hyperoctahedral $W_{B_m}$ orbit equivalence, inert $\mathrm{U}(n)$ base-change multisets,
  and split $\mathrm{U}(n)$ conjugate-self-dual pairs $(M(\gamma), M(\gamma^{-1}))$.
- `SphericalHeckeMonoid`, `heckeGen`, `satakeHeckeChar`:
  free commutative monoid on $n + 1$ elementary spherical Hecke generators and the local
  unramified Hecke character attached to a Satake multiset.

## Main results

- `coeff_satakeEulerPoly`, `coeff_satakeCharPoly`, `satakeEulerPoly_eq_iff_satakeCharPoly_eq`:
  Vieta coefficient formulas and degree-preserving reciprocal equivalence over nontrivial
  commutative rings.
- `satakeCharPoly_inj`, `satakeEulerPoly_inj`, `satakeMultiset_eq_iff_perm`,
  `heckeEigenvalues_eq_iff_perm`:
  multiset and symmetric-group orbit rigidity over integral domains.
- `inertSatakeMultiset_eq_iff`, `satakeEulerPoly_inertSatakeMultiset_eq_iff`,
  `splitSatakePair_eq_iff_perm`, `satakeEulerPoly_splitSatakePair_eq_iff_perm`,
  `range_splitSatakePair`:
  inert hyperoctahedral and split conjugate-self-dual base-change rigidity.
- `satakeEulerPoly_eq_of_satakeHeckeChar_eq`, `satakeHeckeChar_eq_iff`:
  separation of Satake multisets of cardinality at most $n$ by `satakeHeckeChar`.

## References

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), 499–558.
- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
  Automorphic Forms, Shimura Varieties, and $L$-Functions, Vol. I, Academic Press, 1990, 77–159.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, On the Stabilization of the
  Trace Formula, Vol. 1, International Press, 2011, 429–470.
- T. Kaletha, A. Minguez, S. W. Shin, and P.-J. White, *Endoscopic classification of
  representations: inner forms of unitary groups*, 2014.
-/

public section

open Polynomial

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Satake

/-! ### 1. Satake multisets and symmetric-group orbits -/

section SatakeMultiset

variable {L : Type*} [Monoid L]

/-- Unordered Satake multiset `M(α) = {α 0, ..., α (n - 1)}` in `Lˣ` attached to an ordered
`n`-tuple `α : Fin n → Lˣ`. -/
@[expose] def satakeMultiset {n : ℕ} (α : Fin n → Lˣ) : Multiset Lˣ :=
  (List.ofFn α : Multiset Lˣ)

/-- Unfolding formula for `satakeMultiset`. -/
theorem satakeMultiset_def {n : ℕ} (α : Fin n → Lˣ) :
    satakeMultiset α = (List.ofFn α : Multiset Lˣ) :=
  rfl

/-- Cardinality of `satakeMultiset α` equals `n`. -/
@[simp, grind =]
theorem card_satakeMultiset {n : ℕ} (α : Fin n → Lˣ) :
    (satakeMultiset α).card = n := by
  simp [satakeMultiset_def]

/-- The Satake multiset of an empty tuple is `0`. -/
@[simp]
theorem satakeMultiset_zero (α : Fin 0 → Lˣ) :
    satakeMultiset α = 0 := by
  simp [satakeMultiset_def]

/-- Head-tail decomposition of `satakeMultiset` for a tuple of length `n + 1`. -/
theorem satakeMultiset_succ {n : ℕ} (α : Fin (n + 1) → Lˣ) :
    satakeMultiset α = α 0 ::ₘ satakeMultiset (fun i ↦ α i.succ) := by
  simp [satakeMultiset_def, List.ofFn_succ]

/-- Membership characterization for `satakeMultiset α`. -/
theorem mem_satakeMultiset_iff {n : ℕ} {α : Fin n → Lˣ} {u : Lˣ} :
    u ∈ satakeMultiset α ↔ ∃ i : Fin n, α i = u := by
  simp [satakeMultiset_def]

/-- Permuting coordinates by `σ : Equiv.Perm (Fin n)` preserves `satakeMultiset`. -/
@[simp]
theorem satakeMultiset_comp_perm {n : ℕ} (α : Fin n → Lˣ) (σ : Equiv.Perm (Fin n)) :
    satakeMultiset (α ∘ σ) = satakeMultiset α := by
  rw [satakeMultiset_def, satakeMultiset_def, Multiset.coe_eq_coe]
  exact σ.ofFn_comp_perm α

/-- Inversion on `Lˣ` commutes with forming `satakeMultiset`. -/
theorem map_inv_satakeMultiset {n : ℕ} (α : Fin n → Lˣ) :
    (satakeMultiset α).map Inv.inv = satakeMultiset (fun i ↦ (α i)⁻¹) := by
  rw [satakeMultiset_def, satakeMultiset_def, Multiset.map_coe, List.map_ofFn]
  rfl

private def liftFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)

private lemma liftFinPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftFinPerm σ 0 = 0 := by
  simp [liftFinPerm]

private lemma liftFinPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftFinPerm σ i.succ = (σ i).succ := by
  simp [liftFinPerm]

/-- Two `n`-tuples `α, β : Fin n → Lˣ` define the same `satakeMultiset` if and only if they lie
in the same `Equiv.Perm (Fin n)`-orbit. -/
theorem satakeMultiset_eq_iff_perm {n : ℕ} {α β : Fin n → Lˣ} :
    satakeMultiset α = satakeMultiset β ↔ ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [hσ, satakeMultiset_comp_perm]⟩
  induction n with
  | zero =>
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ m ih =>
    classical
    have hmem : β 0 ∈ satakeMultiset α := by
      rw [h, satakeMultiset_succ]
      exact Multiset.mem_cons_self (β 0) _
    obtain ⟨j, hj⟩ := mem_satakeMultiset_iff.mp hmem
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    let α' : Fin (m + 1) → Lˣ := α ∘ τ
    have hα'0 : α' 0 = β 0 := by
      simp [α', τ, hj]
    have hmseq : satakeMultiset α' = satakeMultiset β := by
      calc
        satakeMultiset α' = satakeMultiset α := satakeMultiset_comp_perm α τ
        _ = satakeMultiset β := h
    rw [satakeMultiset_succ, satakeMultiset_succ, hα'0, Multiset.cons_inj_right] at hmseq
    obtain ⟨σ₀, hσ₀⟩ := ih hmseq
    refine ⟨τ * liftFinPerm σ₀, funext fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [liftFinPerm_zero, ← hα'0, α']
    · have hk := congrFun hσ₀ k
      simpa [Function.comp_apply, Equiv.Perm.mul_apply, liftFinPerm_succ, α'] using hk

end SatakeMultiset

/-! ### 2. Satake characteristic and inverse L-polynomials and Vieta identities -/

section SatakePolynomials

/-- Elementary symmetric Hecke eigenvalue `e_r(M) ∈ L` of a finite unit multiset
`M : Multiset Lˣ`. -/
@[expose] def heckeEigenvalue {L : Type*} [CommSemiring L] (M : Multiset Lˣ) (r : ℕ) : L :=
  (M.map Units.val).esymm r

/-- Unfolding formula for `heckeEigenvalue`. -/
theorem heckeEigenvalue_def {L : Type*} [CommSemiring L] (M : Multiset Lˣ) (r : ℕ) :
    heckeEigenvalue M r = (M.map Units.val).esymm r :=
  rfl

/-- The `0`-th elementary symmetric Hecke eigenvalue is `1`. -/
@[simp, grind =]
theorem heckeEigenvalue_zero_right {L : Type*} [CommSemiring L] (M : Multiset Lˣ) :
    heckeEigenvalue M 0 = 1 := by
  simp [heckeEigenvalue_def]

/-- Elementary symmetric Hecke eigenvalues vanish in degrees strictly exceeding `M.card`. -/
theorem heckeEigenvalue_of_card_lt {L : Type*} [CommSemiring L] {M : Multiset Lˣ} {r : ℕ}
    (hr : M.card < r) :
    heckeEigenvalue M r = 0 := by
  rw [heckeEigenvalue_def]
  exact Multiset.esymm_of_card_lt (by simpa using hr)

/-- The top elementary symmetric Hecke eigenvalue `heckeEigenvalue M M.card` equals the
determinant product `(M.prod : L)`. -/
theorem heckeEigenvalue_card {L : Type*} [CommSemiring L] (M : Multiset Lˣ) :
    heckeEigenvalue M M.card = (M.prod : L) := by
  have hcard : (M.map Units.val).card = M.card := Multiset.card_map Units.val M
  rw [heckeEigenvalue_def, ← hcard, Multiset.esymm, Multiset.powersetCard_self]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons u M ih => simp [ih]

private lemma esymm_cons_succ {L : Type*} [CommSemiring L] (a : L) (s : Multiset L) (r : ℕ) :
    (a ::ₘ s).esymm (r + 1) = s.esymm (r + 1) + a * s.esymm r := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
  congr 1
  rw [Multiset.map_map, Function.comp_def]
  simp only [Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]
  rfl

variable {L : Type*} [CommRing L]

/-- Monic Satake characteristic polynomial `∏_{u ∈ M} (X - u) ∈ L[X]` of a finite multiset
`M : Multiset Lˣ`. -/
@[expose] noncomputable def satakeCharPoly (M : Multiset Lˣ) : L[X] :=
  (M.map fun u : Lˣ ↦ X - C (u : L)).prod

/-- Unfolding formula for `satakeCharPoly`. -/
theorem satakeCharPoly_def (M : Multiset Lˣ) :
    satakeCharPoly M = (M.map fun u : Lˣ ↦ X - C (u : L)).prod :=
  rfl

/-- Reciprocal Satake inverse `L`-polynomial `∏_{u ∈ M} (1 - u X) ∈ L[X]` of a finite multiset
`M : Multiset Lˣ`. -/
@[expose] noncomputable def satakeEulerPoly (M : Multiset Lˣ) : L[X] :=
  (M.map fun u : Lˣ ↦ 1 - C (u : L) * X).prod

/-- Unfolding formula for `satakeEulerPoly`. -/
theorem satakeEulerPoly_def (M : Multiset Lˣ) :
    satakeEulerPoly M = (M.map fun u : Lˣ ↦ 1 - C (u : L) * X).prod :=
  rfl

/-- The Satake characteristic polynomial of the empty multiset is `1`. -/
@[simp]
theorem satakeCharPoly_zero : satakeCharPoly (0 : Multiset Lˣ) = 1 := by
  simp [satakeCharPoly_def]

/-- Adjoining a unit `u` multiplies `satakeCharPoly` by `X - C (u : L)`. -/
@[simp]
theorem satakeCharPoly_cons (u : Lˣ) (M : Multiset Lˣ) :
    satakeCharPoly (u ::ₘ M) = (X - C (u : L)) * satakeCharPoly M := by
  simp [satakeCharPoly_def]

/-- Multiplicativity of `satakeCharPoly` under multiset addition. -/
@[simp]
theorem satakeCharPoly_add (M₁ M₂ : Multiset Lˣ) :
    satakeCharPoly (M₁ + M₂) = satakeCharPoly M₁ * satakeCharPoly M₂ := by
  simp [satakeCharPoly_def]

/-- The inverse Satake Euler polynomial of the empty multiset is `1`. -/
@[simp]
theorem satakeEulerPoly_zero : satakeEulerPoly (0 : Multiset Lˣ) = 1 := by
  simp [satakeEulerPoly_def]

/-- Adjoining a unit `u` multiplies `satakeEulerPoly` by `1 - C (u : L) * X`. -/
@[simp]
theorem satakeEulerPoly_cons (u : Lˣ) (M : Multiset Lˣ) :
    satakeEulerPoly (u ::ₘ M) = (1 - C (u : L) * X) * satakeEulerPoly M := by
  simp [satakeEulerPoly_def]

/-- Multiplicativity of `satakeEulerPoly` under multiset addition. -/
@[simp]
theorem satakeEulerPoly_add (M₁ M₂ : Multiset Lˣ) :
    satakeEulerPoly (M₁ + M₂) = satakeEulerPoly M₁ * satakeEulerPoly M₂ := by
  simp [satakeEulerPoly_def]

/-- `satakeCharPoly M` is always monic. -/
theorem monic_satakeCharPoly (M : Multiset Lˣ) : (satakeCharPoly M).Monic := by
  have hmap :
      (M.map fun u : Lˣ ↦ X - C (u : L)) =
        (M.map Units.val).map fun a : L ↦ X - C a := by
    rw [Multiset.map_map]
    rfl
  rw [satakeCharPoly_def, hmap]
  exact Polynomial.monic_multisetProd_X_sub_C (M.map Units.val)

/-- Evaluating `satakeEulerPoly M` at `0` yields `1`. -/
@[simp]
theorem eval_zero_satakeEulerPoly (M : Multiset Lˣ) :
    (satakeEulerPoly M).eval 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons u M ih => simp [ih]

/-- The constant coefficient of `satakeEulerPoly M` is `1`. -/
@[simp]
theorem coeff_satakeEulerPoly_zero (M : Multiset Lˣ) :
    (satakeEulerPoly M).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_satakeEulerPoly]

/-- **Vieta formula for `satakeEulerPoly`**: for every `r : ℕ`, the `r`-th coefficient of
`satakeEulerPoly M` equals `(-1)^r * (M.map Units.val).esymm r`. -/
theorem coeff_satakeEulerPoly (M : Multiset Lˣ) (r : ℕ) :
    (satakeEulerPoly M).coeff r = (-1 : L) ^ r * (M.map Units.val).esymm r := by
  induction M using Multiset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ k =>
      rw [satakeEulerPoly_zero, coeff_one, Multiset.map_zero]
      have hk : (0 : Multiset L).card < k + 1 := by simp
      rw [Multiset.esymm_of_card_lt (s := (0 : Multiset L)) hk, mul_zero]
      simp
  | cons u M ih =>
    cases r with
    | zero =>
      simp
    | succ k =>
      have hexp :
          satakeEulerPoly (u ::ₘ M) =
            satakeEulerPoly M - C (u : L) * (X * satakeEulerPoly M) := by
        rw [satakeEulerPoly_cons]
        ring
      rw [hexp, coeff_sub, coeff_C_mul, mul_comm X (satakeEulerPoly M), coeff_mul_X,
        ih (k + 1), ih k, Multiset.map_cons, esymm_cons_succ]
      ring

/-- Coefficient of `satakeEulerPoly M` in terms of `heckeEigenvalue M`. -/
theorem coeff_satakeEulerPoly_eq_heckeEigenvalue (M : Multiset Lˣ) (r : ℕ) :
    (satakeEulerPoly M).coeff r = (-1 : L) ^ r * heckeEigenvalue M r :=
  coeff_satakeEulerPoly M r

/-- **Vieta formula for `satakeCharPoly`**: for `r ≤ M.card`, the `(M.card - r)`-th coefficient
of `satakeCharPoly M` equals `(-1)^r * heckeEigenvalue M r`. -/
theorem coeff_satakeCharPoly (M : Multiset Lˣ) {r : ℕ} (hr : r ≤ M.card) :
    (satakeCharPoly M).coeff (M.card - r) = (-1 : L) ^ r * heckeEigenvalue M r := by
  have hmap :
      satakeCharPoly M = ((M.map Units.val).map fun a : L ↦ X - C a).prod := by
    rw [satakeCharPoly_def, Multiset.map_map]
    rfl
  have hcard : (M.map Units.val).card = M.card := Multiset.card_map Units.val M
  have hsub : M.card - r ≤ (M.map Units.val).card := by
    rw [hcard]
    exact Nat.sub_le M.card r
  have hk : (M.map Units.val).card - (M.card - r) = r := by
    rw [hcard]
    omega
  rw [hmap, Multiset.prod_X_sub_C_coeff (M.map Units.val) hsub, hk, heckeEigenvalue_def]

/-- Reciprocal polynomial expansion expressing `satakeCharPoly M` directly from the coefficients
of `satakeEulerPoly M` and `M.card`. -/
theorem satakeCharPoly_eq_sum_coeff_satakeEulerPoly (M : Multiset Lˣ) :
    satakeCharPoly M =
      ∑ r ∈ Finset.range (M.card + 1),
        C ((satakeEulerPoly M).coeff r) * X ^ (M.card - r) := by
  have hmap :
      satakeCharPoly M = ((M.map Units.val).map fun a : L ↦ X - C a).prod := by
    rw [satakeCharPoly_def, Multiset.map_map]
    rfl
  have hcard : (M.map Units.val).card = M.card := Multiset.card_map Units.val M
  rw [hmap, Multiset.prod_X_sub_X_eq_sum_esymm, hcard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_satakeEulerPoly, map_mul, map_pow, map_neg, map_one, ← mul_assoc]

/-- Over a nontrivial commutative ring `L`, `satakeCharPoly M` has degree `M.card`. -/
@[simp]
theorem natDegree_satakeCharPoly [Nontrivial L] (M : Multiset Lˣ) :
    (satakeCharPoly M).natDegree = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons u M ih =>
    rw [satakeCharPoly_cons, Multiset.card_cons,
      (monic_X_sub_C (u : L)).natDegree_mul (monic_satakeCharPoly M),
      natDegree_X_sub_C, ih, add_comm]

/-- Over a nontrivial commutative ring `L`, `satakeEulerPoly M` has exact degree `M.card` because
every factor has invertible leading coefficient. -/
@[simp]
theorem natDegree_satakeEulerPoly [Nontrivial L] (M : Multiset Lˣ) :
    (satakeEulerPoly M).natDegree = M.card := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, heckeEigenvalue_of_card_lt hr, mul_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, heckeEigenvalue_card]
    let utop : Lˣ := (-1 : Lˣ) ^ M.card * M.prod
    have hval : (-1 : L) ^ M.card * (M.prod : L) = (utop : L) := by
      simp [utop]
    rw [hval]
    exact Units.ne_zero utop

/-- Over any nontrivial commutative ring `L`, two finite unit multisets have the same
`satakeEulerPoly` if and only if they have the same `satakeCharPoly`. -/
theorem satakeEulerPoly_eq_iff_satakeCharPoly_eq [Nontrivial L] {M₁ M₂ : Multiset Lˣ} :
    satakeEulerPoly M₁ = satakeEulerPoly M₂ ↔ satakeCharPoly M₁ = satakeCharPoly M₂ := by
  constructor
  · intro hE
    have hcard : M₁.card = M₂.card := by
      rw [← natDegree_satakeEulerPoly (L := L) M₁, ← natDegree_satakeEulerPoly (L := L) M₂, hE]
    rw [satakeCharPoly_eq_sum_coeff_satakeEulerPoly, satakeCharPoly_eq_sum_coeff_satakeEulerPoly,
      hE, hcard]
  · intro hC
    have hcard : M₁.card = M₂.card := by
      rw [← natDegree_satakeCharPoly (L := L) M₁, ← natDegree_satakeCharPoly (L := L) M₂, hC]
    ext r
    by_cases hr : r ≤ M₁.card
    · have hr₂ : r ≤ M₂.card := hcard ▸ hr
      rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
        ← coeff_satakeCharPoly M₁ hr, ← coeff_satakeCharPoly M₂ hr₂, hC, hcard]
    · have hgt₁ : M₁.card < r := Nat.lt_of_not_ge hr
      have hgt₂ : M₂.card < r := hcard ▸ hgt₁
      rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
        heckeEigenvalue_of_card_lt hgt₁, heckeEigenvalue_of_card_lt hgt₂, mul_zero]

end SatakePolynomials

/-! ### 3. Multiset and Hecke-eigenvalue rigidity of GL_n Satake parameters over domains -/

section DomainRigidity

variable {L : Type*} [CommRing L] [IsDomain L]

/-- Over an integral domain `L`, the root multiset of `satakeCharPoly M` equals
`M.map Units.val`. -/
@[simp]
theorem roots_satakeCharPoly (M : Multiset Lˣ) :
    (satakeCharPoly M).roots = M.map Units.val := by
  have hmap :
      satakeCharPoly M = ((M.map Units.val).map fun a : L ↦ X - C a).prod := by
    rw [satakeCharPoly_def, Multiset.map_map]
    rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Characteristic-polynomial rigidity of Satake multisets**: over an integral domain `L`,
`satakeCharPoly M₁ = satakeCharPoly M₂ ↔ M₁ = M₂`. -/
theorem satakeCharPoly_inj {M₁ M₂ : Multiset Lˣ} :
    satakeCharPoly M₁ = satakeCharPoly M₂ ↔ M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hroots : (satakeCharPoly M₁).roots = (satakeCharPoly M₂).roots :=
    congrArg Polynomial.roots h
  rw [roots_satakeCharPoly, roots_satakeCharPoly] at hroots
  exact (Multiset.map_injective Units.val_injective) hroots

/-- Injectivity of `satakeCharPoly` on `Multiset Lˣ` over an integral domain `L`. -/
theorem satakeCharPoly_injective : Function.Injective (satakeCharPoly (L := L)) :=
  fun _ _ h ↦ satakeCharPoly_inj.mp h

/-- **Inverse `L`-polynomial rigidity of Satake multisets**: over an integral domain `L`,
`satakeEulerPoly M₁ = satakeEulerPoly M₂ ↔ M₁ = M₂`. -/
theorem satakeEulerPoly_inj {M₁ M₂ : Multiset Lˣ} :
    satakeEulerPoly M₁ = satakeEulerPoly M₂ ↔ M₁ = M₂ :=
  satakeEulerPoly_eq_iff_satakeCharPoly_eq.trans satakeCharPoly_inj

/-- Injectivity of `satakeEulerPoly` on `Multiset Lˣ` over an integral domain `L`. -/
theorem satakeEulerPoly_injective : Function.Injective (satakeEulerPoly (L := L)) :=
  fun _ _ h ↦ satakeEulerPoly_inj.mp h

/-- **Elementary symmetric Hecke-eigenvalue rigidity on `GL_n`**: over an integral domain `L`,
two Satake `n`-tuples `α, β : Fin n → Lˣ` have equal elementary symmetric sums `e_r` for all
`r : Fin (n + 1)` if and only if they differ by a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem heckeEigenvalues_eq_iff_perm {n : ℕ} {α β : Fin n → Lˣ} :
    (∀ r : Fin (n + 1),
      ((satakeMultiset α).map Units.val).esymm r.1 =
        ((satakeMultiset β).map Units.val).esymm r.1) ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := by
  rw [← satakeMultiset_eq_iff_perm, ← satakeEulerPoly_inj]
  constructor
  · intro heig
    ext r
    by_cases hr : r ≤ n
    · rw [coeff_satakeEulerPoly, coeff_satakeEulerPoly, heig ⟨r, Nat.lt_succ_of_le hr⟩]
    · have hgt : n < r := Nat.lt_of_not_ge hr
      have hα : (satakeMultiset α).card < r := by simpa using hgt
      have hβ : (satakeMultiset β).card < r := by simpa using hgt
      rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
        heckeEigenvalue_of_card_lt hα, heckeEigenvalue_of_card_lt hβ, mul_zero]
  · intro hpoly r
    have hc := congrArg (fun P : L[X] ↦ (-1 : L) ^ r.1 * P.coeff r.1) hpoly
    rw [coeff_satakeEulerPoly, coeff_satakeEulerPoly, ← mul_assoc, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, one_mul] at hc
    exact hc

/-- Equivalent formulation of `heckeEigenvalues_eq_iff_perm` phrased in terms of
`heckeEigenvalue`. -/
theorem heckeEigenvalue_satakeMultiset_eq_iff_perm {n : ℕ} {α β : Fin n → Lˣ} :
    (∀ r : Fin (n + 1),
      heckeEigenvalue (satakeMultiset α) r.1 = heckeEigenvalue (satakeMultiset β) r.1) ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ :=
  heckeEigenvalues_eq_iff_perm

end DomainRigidity

/-! ### 4. Inert U(n) Satake parameters and hyperoctahedral W_{B_m} orbit rigidity -/

section InertUnitaryRigidity

section MonoidLevel

variable {L : Type*} [Monoid L]

/-- Hyperoctahedral $W_{B_m} = \{\pm 1\}^m \rtimes \mathfrak{S}_m$ orbit relation on `m`-tuples
`z, w : Fin m → Lˣ` of unramified inert unitary Satake parameters. -/
@[expose] def HyperoctahedralEquiv {m : ℕ} (z w : Fin m → Lˣ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool),
    ∀ i : Fin m, w i = if ε i then (z (σ i))⁻¹ else z (σ i)

/-- Unfolding formula for `HyperoctahedralEquiv`. -/
theorem hyperoctahedralEquiv_def {m : ℕ} (z w : Fin m → Lˣ) :
    HyperoctahedralEquiv z w =
      (∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool),
        ∀ i : Fin m, w i = if ε i then (z (σ i))⁻¹ else z (σ i)) :=
  rfl

/-- Characterization of `HyperoctahedralEquiv`. -/
theorem hyperoctahedralEquiv_iff {m : ℕ} {z w : Fin m → Lˣ} :
    HyperoctahedralEquiv z w ↔
      ∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool),
        ∀ i : Fin m, w i = if ε i then (z (σ i))⁻¹ else z (σ i) :=
  Iff.rfl

/-- Reflexivity of `HyperoctahedralEquiv`. -/
theorem HyperoctahedralEquiv.refl {m : ℕ} (z : Fin m → Lˣ) :
    HyperoctahedralEquiv z z :=
  ⟨1, fun _ ↦ false, fun i ↦ by simp⟩

private lemma boolInv_inv (b : Bool) (u : Lˣ) :
    (if b then (if b then u⁻¹ else u)⁻¹ else if b then u⁻¹ else u) = u := by
  cases b with
  | false => rfl
  | true => exact inv_inv u

private lemma boolInv_comp (b₂ b₁ : Bool) (u : Lˣ) :
    (if b₂ then (if b₁ then u⁻¹ else u)⁻¹ else if b₁ then u⁻¹ else u) =
      if bne b₂ b₁ then u⁻¹ else u := by
  cases b₂ with
  | false =>
    cases b₁ with
    | false => rfl
    | true => rfl
  | true =>
    cases b₁ with
    | false => rfl
    | true => exact inv_inv u

/-- Symmetry of `HyperoctahedralEquiv`. -/
theorem HyperoctahedralEquiv.symm {m : ℕ} {z w : Fin m → Lˣ} (h : HyperoctahedralEquiv z w) :
    HyperoctahedralEquiv w z := by
  obtain ⟨σ, ε, hε⟩ := h
  refine ⟨σ.symm, fun j ↦ ε (σ.symm j), fun j ↦ ?_⟩
  dsimp only
  rw [hε (σ.symm j), σ.apply_symm_apply]
  exact (boolInv_inv (ε (σ.symm j)) (z j)).symm

/-- Transitivity of `HyperoctahedralEquiv`. -/
theorem HyperoctahedralEquiv.trans {m : ℕ} {x y z : Fin m → Lˣ}
    (hxy : HyperoctahedralEquiv x y) (hyz : HyperoctahedralEquiv y z) :
    HyperoctahedralEquiv x z := by
  obtain ⟨σ₁, ε₁, h₁⟩ := hxy
  obtain ⟨σ₂, ε₂, h₂⟩ := hyz
  refine ⟨σ₁ * σ₂, fun i ↦ bne (ε₂ i) (ε₁ (σ₂ i)), fun i ↦ ?_⟩
  dsimp only
  rw [h₂ i, h₁ (σ₂ i), Equiv.Perm.mul_apply]
  exact boolInv_comp (ε₂ i) (ε₁ (σ₂ i)) (x (σ₁ (σ₂ i)))

/-- Unramified inert $\mathrm{U}(n)$ base-change Satake multiset in $\mathrm{GL}_n(L)$ sending
`z : Fin (n / 2) → Lˣ` to `{z_0, ..., z_{m-1}} + {z_0⁻¹, ..., z_{m-1}⁻¹} + ([1] if n is odd)`. -/
@[expose] def inertSatakeMultiset (n : ℕ) (z : Fin (n / 2) → Lˣ) : Multiset Lˣ :=
  satakeMultiset z + satakeMultiset (fun i ↦ (z i)⁻¹) +
    if n % 2 = 1 then {(1 : Lˣ)} else 0

/-- Unfolding formula for `inertSatakeMultiset`. -/
theorem inertSatakeMultiset_def (n : ℕ) (z : Fin (n / 2) → Lˣ) :
    inertSatakeMultiset n z =
      satakeMultiset z + satakeMultiset (fun i ↦ (z i)⁻¹) +
        if n % 2 = 1 then {(1 : Lˣ)} else 0 :=
  rfl

/-- `inertSatakeMultiset n z` always has exact cardinality `n`. -/
@[simp, grind =]
theorem card_inertSatakeMultiset (n : ℕ) (z : Fin (n / 2) → Lˣ) :
    (inertSatakeMultiset n z).card = n := by
  rw [inertSatakeMultiset_def, Multiset.card_add, Multiset.card_add,
    card_satakeMultiset, card_satakeMultiset]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte, Multiset.card_singleton]
    omega
  · simp only [hodd, ↓reduceIte, Multiset.card_zero, add_zero]
    omega

/-- Conjugate-self-duality (inversion invariance) of `inertSatakeMultiset n z`. -/
@[simp]
theorem map_inv_inertSatakeMultiset (n : ℕ) (z : Fin (n / 2) → Lˣ) :
    (inertSatakeMultiset n z).map Inv.inv = inertSatakeMultiset n z := by
  rw [inertSatakeMultiset_def, Multiset.map_add, Multiset.map_add,
    map_inv_satakeMultiset, map_inv_satakeMultiset]
  have hinv_inv : (fun i : Fin (n / 2) ↦ ((z i)⁻¹)⁻¹) = z := by
    funext i
    exact inv_inv (z i)
  rw [hinv_inv, add_comm (satakeMultiset fun i ↦ (z i)⁻¹) (satakeMultiset z)]
  congr 1
  by_cases hodd : n % 2 = 1
  · simp [hodd]
  · simp [hodd]

private def pairedUnitMultiset {m : ℕ} (z : Fin m → Lˣ) : Multiset Lˣ :=
  satakeMultiset z + satakeMultiset (fun i ↦ (z i)⁻¹)

private lemma pairedUnitMultiset_succ {m : ℕ} (z : Fin (m + 1) → Lˣ) :
    pairedUnitMultiset z =
      z 0 ::ₘ (z 0)⁻¹ ::ₘ pairedUnitMultiset (fun i ↦ z i.succ) := by
  rw [pairedUnitMultiset, satakeMultiset_succ, satakeMultiset_succ, pairedUnitMultiset,
    Multiset.cons_add, Multiset.add_cons]

private lemma pairedUnitMultiset_sum_eq {m : ℕ} (z : Fin m → Lˣ) :
    pairedUnitMultiset z = (List.ofFn fun i : Fin m ↦ ({z i, (z i)⁻¹} : Multiset Lˣ)).sum := by
  induction m with
  | zero =>
    simp [pairedUnitMultiset]
  | succ k ih =>
    rw [pairedUnitMultiset_succ, List.ofFn_succ, List.sum_cons, ← ih (fun i ↦ z i.succ)]
    simp

private lemma pairedUnitMultiset_eq_of_hyperoctahedralEquiv {m : ℕ} {z w : Fin m → Lˣ}
    (h : HyperoctahedralEquiv z w) :
    pairedUnitMultiset z = pairedUnitMultiset w := by
  obtain ⟨σ, ε, hε⟩ := h
  rw [pairedUnitMultiset_sum_eq, pairedUnitMultiset_sum_eq]
  have hpair :
      (fun i : Fin m ↦ ({w i, (w i)⁻¹} : Multiset Lˣ)) =
        (fun j : Fin m ↦ ({z j, (z j)⁻¹} : Multiset Lˣ)) ∘ σ := by
    funext i
    rw [Function.comp_apply, hε i]
    cases ε i with
    | false => simp
    | true =>
      simp only [↓reduceIte, inv_inv]
      exact Multiset.pair_comm (z (σ i))⁻¹ (z (σ i))
  rw [hpair]
  exact ((σ.ofFn_comp_perm fun j : Fin m ↦ ({z j, (z j)⁻¹} : Multiset Lˣ)).sum_eq).symm

private lemma pairedUnitMultiset_eq_iff {m : ℕ} {z w : Fin m → Lˣ} :
    pairedUnitMultiset z = pairedUnitMultiset w ↔ HyperoctahedralEquiv z w := by
  refine ⟨fun h ↦ ?_, fun h ↦ pairedUnitMultiset_eq_of_hyperoctahedralEquiv h⟩
  induction m with
  | zero =>
    exact ⟨1, fun _ ↦ false, fun i ↦ i.elim0⟩
  | succ k ih =>
    classical
    have hw0_mem : w 0 ∈ pairedUnitMultiset z := by
      rw [h, pairedUnitMultiset_succ]
      exact Multiset.mem_cons_self (w 0) _
    rw [pairedUnitMultiset, Multiset.mem_add, mem_satakeMultiset_iff,
      mem_satakeMultiset_iff] at hw0_mem
    have hex_z' : ∃ z' : Fin (k + 1) → Lˣ, HyperoctahedralEquiv z z' ∧ z' 0 = w 0 := by
      rcases hw0_mem with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨z ∘ Equiv.swap 0 j, ⟨Equiv.swap 0 j, fun _ ↦ false, fun i ↦ by simp⟩, ?_⟩
        simp [hj]
      · refine ⟨fun i ↦ if i = 0 then (z (Equiv.swap 0 j i))⁻¹ else z (Equiv.swap 0 j i),
          ⟨Equiv.swap 0 j, fun i ↦ decide (i = 0), fun i ↦ ?_⟩, ?_⟩
        · by_cases hi : i = 0
          · simp [hi]
          · simp [hi]
        · simp [hj]
    obtain ⟨z', hzz', hz'0⟩ := hex_z'
    have hpz' : pairedUnitMultiset z' = pairedUnitMultiset w :=
      (pairedUnitMultiset_eq_of_hyperoctahedralEquiv hzz').symm.trans h
    rw [pairedUnitMultiset_succ, pairedUnitMultiset_succ, hz'0,
      Multiset.cons_inj_right, Multiset.cons_inj_right] at hpz'
    obtain ⟨σ₀, ε₀, h₀⟩ := ih hpz'
    have hz'w : HyperoctahedralEquiv z' w := by
      refine ⟨liftFinPerm σ₀, Fin.cases false ε₀, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · simp [liftFinPerm_zero, hz'0]
      · simpa [liftFinPerm_succ] using h₀ r
    exact hzz'.trans hz'w

/-- **Inert unitary multiset rigidity**: two parameter tuples `z, w : Fin (n / 2) → Lˣ` induce
the same `inertSatakeMultiset n` if and only if they lie in the same hyperoctahedral
$W_{B_m}$-orbit. -/
theorem inertSatakeMultiset_eq_iff {n : ℕ} {z w : Fin (n / 2) → Lˣ} :
    inertSatakeMultiset n z = inertSatakeMultiset n w ↔ HyperoctahedralEquiv z w := by
  rw [inertSatakeMultiset_def, inertSatakeMultiset_def, add_left_inj]
  exact pairedUnitMultiset_eq_iff

end MonoidLevel

section DomainLevel

variable {L : Type*} [CommRing L] [IsDomain L]

/-- **Inert unitary characteristic-polynomial rigidity**: over an integral domain `L`,
`satakeCharPoly (inertSatakeMultiset n z) = satakeCharPoly (inertSatakeMultiset n w)` holds if
and only if `HyperoctahedralEquiv z w`. -/
theorem satakeCharPoly_inertSatakeMultiset_eq_iff {n : ℕ} {z w : Fin (n / 2) → Lˣ} :
    satakeCharPoly (inertSatakeMultiset n z) = satakeCharPoly (inertSatakeMultiset n w) ↔
      HyperoctahedralEquiv z w :=
  satakeCharPoly_inj.trans inertSatakeMultiset_eq_iff

/-- **Inert unitary inverse `L`-polynomial rigidity**: over an integral domain `L`,
`satakeEulerPoly (inertSatakeMultiset n z) = satakeEulerPoly (inertSatakeMultiset n w)` holds
if and only if `HyperoctahedralEquiv z w`. -/
theorem satakeEulerPoly_inertSatakeMultiset_eq_iff {n : ℕ} {z w : Fin (n / 2) → Lˣ} :
    satakeEulerPoly (inertSatakeMultiset n z) = satakeEulerPoly (inertSatakeMultiset n w) ↔
      HyperoctahedralEquiv z w :=
  satakeEulerPoly_inj.trans inertSatakeMultiset_eq_iff

/-- **Inert unitary Hecke-eigenvalue rigidity**: over an integral domain `L`, all `n + 1`
elementary symmetric Hecke eigenvalues of `inertSatakeMultiset n z` and
`inertSatakeMultiset n w` coincide if and only if `HyperoctahedralEquiv z w`. -/
theorem heckeEigenvalue_inertSatakeMultiset_eq_iff {n : ℕ} {z w : Fin (n / 2) → Lˣ} :
    (∀ r : Fin (n + 1),
      heckeEigenvalue (inertSatakeMultiset n z) r.1 =
        heckeEigenvalue (inertSatakeMultiset n w) r.1) ↔
      HyperoctahedralEquiv z w := by
  rw [← satakeEulerPoly_inertSatakeMultiset_eq_iff]
  constructor
  · intro heig
    ext r
    by_cases hr : r ≤ n
    · rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
        heig ⟨r, Nat.lt_succ_of_le hr⟩]
    · have hgt : n < r := Nat.lt_of_not_ge hr
      have hz : (inertSatakeMultiset n z).card < r := by simpa using hgt
      have hw : (inertSatakeMultiset n w).card < r := by simpa using hgt
      rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
        heckeEigenvalue_of_card_lt hz, heckeEigenvalue_of_card_lt hw, mul_zero]
  · intro hpoly r
    have hc := congrArg (fun P : L[X] ↦ (-1 : L) ^ r.1 * P.coeff r.1) hpoly
    rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue,
      ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, one_mul] at hc
    exact hc

end DomainLevel

end InertUnitaryRigidity

/-! ### 5. Split U(n) base-change Satake rigidity and image characterization -/

section SplitUnitaryRigidity

section MonoidLevel

variable {L : Type*} [Monoid L]

/-- Split $\mathrm{U}(n)$ base-change Satake pair `(M(γ), M(γ⁻¹))` sending `γ : Fin n → Lˣ` to
its Satake multiset and contragredient inverse multiset. -/
@[expose] def splitSatakePair {n : ℕ} (γ : Fin n → Lˣ) : Multiset Lˣ × Multiset Lˣ :=
  (satakeMultiset γ, satakeMultiset fun i ↦ (γ i)⁻¹)

/-- Unfolding formula for `splitSatakePair`. -/
theorem splitSatakePair_def {n : ℕ} (γ : Fin n → Lˣ) :
    splitSatakePair γ = (satakeMultiset γ, satakeMultiset fun i ↦ (γ i)⁻¹) :=
  rfl

/-- First projection of `splitSatakePair γ` equals `satakeMultiset γ`. -/
@[simp, grind =]
theorem fst_splitSatakePair {n : ℕ} (γ : Fin n → Lˣ) :
    (splitSatakePair γ).1 = satakeMultiset γ :=
  rfl

/-- Second projection of `splitSatakePair γ` equals `satakeMultiset (fun i ↦ (γ i)⁻¹)`. -/
@[simp, grind =]
theorem snd_splitSatakePair {n : ℕ} (γ : Fin n → Lˣ) :
    (splitSatakePair γ).2 = satakeMultiset fun i ↦ (γ i)⁻¹ :=
  rfl

/-- The second component of `splitSatakePair γ` is the inverse image of the first component. -/
theorem snd_splitSatakePair_eq_map_inv {n : ℕ} (γ : Fin n → Lˣ) :
    (splitSatakePair γ).2 = (splitSatakePair γ).1.map Inv.inv :=
  (map_inv_satakeMultiset γ).symm

/-- **Split unitary Satake rigidity**: `splitSatakePair γ₁ = splitSatakePair γ₂` holds if and
only if `γ₂ = γ₁ ∘ σ` for some permutation `σ : Equiv.Perm (Fin n)`. -/
theorem splitSatakePair_eq_iff_perm {n : ℕ} {γ₁ γ₂ : Fin n → Lˣ} :
    splitSatakePair γ₁ = splitSatakePair γ₂ ↔ ∃ σ : Equiv.Perm (Fin n), γ₂ = γ₁ ∘ σ := by
  constructor
  · intro h
    exact satakeMultiset_eq_iff_perm.mp (congrArg Prod.fst h)
  · rintro ⟨σ, rfl⟩
    ext : 1
    · exact (satakeMultiset_comp_perm γ₁ σ).symm
    · exact (satakeMultiset_comp_perm (fun i ↦ (γ₁ i)⁻¹) σ).symm

/-- **Conjugate-self-dual image characterization of `splitSatakePair`**: the range of
`splitSatakePair` is precisely `{(M₁, M₂) | M₁.card = n ∧ M₂ = M₁.map Inv.inv}`. -/
theorem range_splitSatakePair (n : ℕ) :
    Set.range (splitSatakePair (n := n) (L := L)) =
      {P : Multiset Lˣ × Multiset Lˣ | P.1.card = n ∧ P.2 = P.1.map Inv.inv} := by
  ext ⟨M₁, M₂⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hγ⟩
    have h1 : (splitSatakePair γ).1 = M₁ := congrArg Prod.fst hγ
    have h2 : (splitSatakePair γ).2 = M₂ := congrArg Prod.snd hγ
    rw [← h1, ← h2]
    exact ⟨card_satakeMultiset γ, snd_splitSatakePair_eq_map_inv γ⟩
  · rintro ⟨hcard, rfl⟩
    induction M₁ using Quotient.inductionOn with
    | h l =>
      change l.length = n at hcard
      subst hcard
      refine ⟨l.get, Prod.ext ?_ ?_⟩
      · simp [splitSatakePair_def, satakeMultiset_def]
      · simp [splitSatakePair_def, satakeMultiset_def]

/-- Membership characterization of the image of `splitSatakePair`. -/
theorem mem_range_splitSatakePair_iff {n : ℕ} {P : Multiset Lˣ × Multiset Lˣ} :
    P ∈ Set.range (splitSatakePair (n := n) (L := L)) ↔
      P.1.card = n ∧ P.2 = P.1.map Inv.inv := by
  rw [range_splitSatakePair]
  rfl

end MonoidLevel

section DomainLevel

variable {L : Type*} [CommRing L] [IsDomain L]

/-- Over an integral domain `L`, equality of both inverse `L`-polynomials of `splitSatakePair γ₁`
and `splitSatakePair γ₂` is equivalent to permutation equivalence of `γ₁` and `γ₂`. -/
theorem satakeEulerPoly_splitSatakePair_eq_iff_perm {n : ℕ} {γ₁ γ₂ : Fin n → Lˣ} :
    (satakeEulerPoly (splitSatakePair γ₁).1 = satakeEulerPoly (splitSatakePair γ₂).1 ∧
      satakeEulerPoly (splitSatakePair γ₁).2 = satakeEulerPoly (splitSatakePair γ₂).2) ↔
      ∃ σ : Equiv.Perm (Fin n), γ₂ = γ₁ ∘ σ := by
  rw [satakeEulerPoly_inj, satakeEulerPoly_inj, ← Prod.ext_iff, splitSatakePair_eq_iff_perm]

/-- Over an integral domain `L`, equality of both characteristic polynomials of
`splitSatakePair γ₁` and `splitSatakePair γ₂` is equivalent to permutation equivalence of
`γ₁` and `γ₂`. -/
theorem satakeCharPoly_splitSatakePair_eq_iff_perm {n : ℕ} {γ₁ γ₂ : Fin n → Lˣ} :
    (satakeCharPoly (splitSatakePair γ₁).1 = satakeCharPoly (splitSatakePair γ₂).1 ∧
      satakeCharPoly (splitSatakePair γ₁).2 = satakeCharPoly (splitSatakePair γ₂).2) ↔
      ∃ σ : Equiv.Perm (Fin n), γ₂ = γ₁ ∘ σ := by
  rw [satakeCharPoly_inj, satakeCharPoly_inj, ← Prod.ext_iff, splitSatakePair_eq_iff_perm]

end DomainLevel

end SplitUnitaryRigidity

/-! ### 6. Spherical Hecke monoid and unramified Satake Hecke characters -/

section SphericalHeckeCharacters

/-- Free commutative monoid on `n + 1` elementary symmetric Satake–Hecke generators `0, …, n`
modeling multiplicative words in the local spherical Hecke operators of `GL_n`. -/
abbrev SphericalHeckeMonoid (n : ℕ) : Type :=
  Fin (n + 1) → Multiplicative ℕ

/-- Elementary `r`-th spherical Hecke generator in `SphericalHeckeMonoid n`. -/
@[expose] def heckeGen (n : ℕ) (r : Fin (n + 1)) : SphericalHeckeMonoid n :=
  Pi.mulSingle r (Multiplicative.ofAdd 1)

/-- Local unramified spherical Hecke character `SphericalHeckeMonoid n →* L` attached to a
finite Satake multiset `M : Multiset Lˣ`, evaluating the `r`-th generator at
`heckeEigenvalue M r`. -/
@[expose] def satakeHeckeChar {L : Type*} [CommSemiring L] (n : ℕ) (M : Multiset Lˣ) :
    SphericalHeckeMonoid n →* L where
  toFun x := ∏ r : Fin (n + 1), heckeEigenvalue M r.1 ^ Multiplicative.toAdd (x r)
  map_one' := by
    simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Pi.mul_apply, toAdd_mul, pow_add]

/-- Pointwise evaluation formula for `satakeHeckeChar`. -/
theorem satakeHeckeChar_apply {L : Type*} [CommSemiring L] (n : ℕ) (M : Multiset Lˣ)
    (x : SphericalHeckeMonoid n) :
    satakeHeckeChar n M x =
      ∏ r : Fin (n + 1), heckeEigenvalue M r.1 ^ Multiplicative.toAdd (x r) :=
  rfl

/-- Evaluating `satakeHeckeChar n M` at `heckeGen n r` recovers `heckeEigenvalue M r`. -/
@[simp]
theorem satakeHeckeChar_heckeGen {L : Type*} [CommSemiring L] (n : ℕ) (M : Multiset Lˣ)
    (r : Fin (n + 1)) :
    satakeHeckeChar n M (heckeGen n r) = heckeEigenvalue M r.1 := by
  rw [satakeHeckeChar_apply, Finset.prod_eq_single r]
  · dsimp only [heckeGen]
    rw [Pi.mulSingle_eq_same (M := fun _ : Fin (n + 1) ↦ Multiplicative ℕ), toAdd_ofAdd, pow_one]
  · intro b _ hbr
    dsimp only [heckeGen]
    rw [Pi.mulSingle_eq_of_ne (M := fun _ : Fin (n + 1) ↦ Multiplicative ℕ) hbr,
      toAdd_one, pow_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ r))

/-- Over any commutative ring `L`, agreement of `satakeHeckeChar n` on multisets of cardinality
at most `n` forces equality of inverse Satake Euler polynomials. -/
theorem satakeEulerPoly_eq_of_satakeHeckeChar_eq {L : Type*} [CommRing L] {n : ℕ}
    {M₁ M₂ : Multiset Lˣ} (hc₁ : M₁.card ≤ n) (hc₂ : M₂.card ≤ n)
    (hchar : satakeHeckeChar n M₁ = satakeHeckeChar n M₂) :
    satakeEulerPoly M₁ = satakeEulerPoly M₂ := by
  ext k
  rw [coeff_satakeEulerPoly_eq_heckeEigenvalue, coeff_satakeEulerPoly_eq_heckeEigenvalue]
  by_cases hk : k ≤ n
  · let r : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have heval := DFunLike.congr_fun hchar (heckeGen n r)
    rw [satakeHeckeChar_heckeGen, satakeHeckeChar_heckeGen] at heval
    rw [heval]
  · have hgt : n < k := Nat.lt_of_not_ge hk
    rw [heckeEigenvalue_of_card_lt (lt_of_le_of_lt hc₁ hgt),
      heckeEigenvalue_of_card_lt (lt_of_le_of_lt hc₂ hgt)]

/-- Over an integral domain `L`, `satakeHeckeChar n` separates all Satake multisets in `Lˣ` of
cardinality at most `n`. -/
theorem satakeHeckeChar_eq_iff {L : Type*} [CommRing L] [IsDomain L] {n : ℕ}
    {M₁ M₂ : Multiset Lˣ} (hc₁ : M₁.card ≤ n) (hc₂ : M₂.card ≤ n) :
    satakeHeckeChar n M₁ = satakeHeckeChar n M₂ ↔ M₁ = M₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact satakeEulerPoly_inj.mp (satakeEulerPoly_eq_of_satakeHeckeChar_eq hc₁ hc₂ h)

end SphericalHeckeCharacters

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Satake

namespace PaperLib.Automorphic.SatakeRigidity

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Satake
  (satakeMultiset satakeMultiset_def card_satakeMultiset satakeMultiset_zero satakeMultiset_succ
    mem_satakeMultiset_iff satakeMultiset_comp_perm map_inv_satakeMultiset
    satakeMultiset_eq_iff_perm heckeEigenvalue heckeEigenvalue_def heckeEigenvalue_zero_right
    heckeEigenvalue_of_card_lt heckeEigenvalue_card satakeCharPoly satakeCharPoly_def
    satakeEulerPoly satakeEulerPoly_def satakeCharPoly_zero satakeCharPoly_cons
    satakeCharPoly_add satakeEulerPoly_zero satakeEulerPoly_cons satakeEulerPoly_add
    monic_satakeCharPoly eval_zero_satakeEulerPoly coeff_satakeEulerPoly_zero
    coeff_satakeEulerPoly coeff_satakeEulerPoly_eq_heckeEigenvalue coeff_satakeCharPoly
    satakeCharPoly_eq_sum_coeff_satakeEulerPoly natDegree_satakeCharPoly
    natDegree_satakeEulerPoly satakeEulerPoly_eq_iff_satakeCharPoly_eq roots_satakeCharPoly
    satakeCharPoly_inj satakeCharPoly_injective satakeEulerPoly_inj satakeEulerPoly_injective
    heckeEigenvalues_eq_iff_perm heckeEigenvalue_satakeMultiset_eq_iff_perm HyperoctahedralEquiv
    hyperoctahedralEquiv_def hyperoctahedralEquiv_iff inertSatakeMultiset inertSatakeMultiset_def
    card_inertSatakeMultiset map_inv_inertSatakeMultiset inertSatakeMultiset_eq_iff
    satakeCharPoly_inertSatakeMultiset_eq_iff satakeEulerPoly_inertSatakeMultiset_eq_iff
    heckeEigenvalue_inertSatakeMultiset_eq_iff splitSatakePair splitSatakePair_def
    fst_splitSatakePair snd_splitSatakePair snd_splitSatakePair_eq_map_inv
    splitSatakePair_eq_iff_perm range_splitSatakePair mem_range_splitSatakePair_iff
    satakeEulerPoly_splitSatakePair_eq_iff_perm satakeCharPoly_splitSatakePair_eq_iff_perm)

end PaperLib.Automorphic.SatakeRigidity

namespace PaperLib.Automorphic

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Satake
  (SphericalHeckeMonoid heckeGen satakeHeckeChar satakeHeckeChar_apply satakeHeckeChar_heckeGen
    satakeEulerPoly_eq_of_satakeHeckeChar_eq satakeHeckeChar_eq_iff)

end PaperLib.Automorphic
