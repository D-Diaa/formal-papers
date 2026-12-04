/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerBase
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Equivariant Brumer–Stickelberger Annihilation, Generalized Bernoulli Evaluation, & Realizations

Completes the equivariant Brumer–Stickelberger / Coates–Sinnott theory built on
`KlingenBrumerBase`:

1. **Generalized Bernoulli Evaluation on Odd Characters**: denominator-cleared generalized
   Bernoulli elements `brumerSinnottClearedGenBernoulli` and cyclotomic Stickelberger elements
   `brumerSinnottClearedStickelbergerElem` in `MonoidAlgebra 𝒪 (ZMod M)ˣ`, exact comparison with
   `DirichletCharacter.generalizedBernoulli`, identification with `brumerSinnottHigherTheta`,
   and weight-$1$ evaluation against `HerbrandRibetStickelberger.generalizedBernoulliOne`.
2. **Equivariant Annihilation to Per-Character Fitting-Ideal Inclusion & DVR Colength Bounds**:
   `brumerSinnott_equivariant_fitting_to_odd_char`,
   `brumerSinnott_equivariant_fitting_odd_char_finite_card`, and
   `brumerSinnott_equivariant_fitting_total_odd_length`, descending
   `brumerSinnottHigherTheta ∈ Fitt_0^{𝒪[G]}(H)` simultaneously to every odd character `ψ` with
   DVR length, strict finiteness (`< ⊤`), and finite-cardinality bounds.
3. **Unramified Splitting DVR $\mathbb{Z}_\ell[i]$, Ground Realizations, & Sharpness**:
   unramified quadratic DVR `BrumerSinnottGaussian ℓ` for $\ell \equiv 3 \pmod 4$, 0-hypothesis
   realizations on `Multiplicative (ZMod 4)` over `BrumerSinnottGaussian 11` and
   `Multiplicative (ZMod 2)` over `ℤ_[11]`, and sharpness for even-character vanishing and
   nonexistence of group-ring idempotents whenever `ℓ ∣ |G|`.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161; W. Sinnott, Ann. of Math. **108** (1978), 107–134.
* C. Greither, Ann. Inst. Fourier **42** (1992), 449–499;
  L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
-/

public section

noncomputable section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Generalized Bernoulli Evaluation of Cyclotomic Stickelberger Elements -/

section CyclotomicBernoulliEvaluation

/-- Denominator $\prod_{j=0}^k \mathrm{den}(B_j)$ clearing `Polynomial.bernoulli k`. -/
@[expose]
def brumerSinnottBernoulliDenom (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k + 1), (_root_.bernoulli j).den

/-- Positivity $1 \le \mathrm{brumerSinnottBernoulliDenom}\ k$. -/
theorem brumerSinnott_one_le_bernoulliDenom (k : ℕ) : 1 ≤ brumerSinnottBernoulliDenom k :=
  Finset.one_le_prod fun j _ ↦ Nat.pos_of_ne_zero (_root_.bernoulli j).den_nz

/-- Explicit integer numerator of `brumerSinnottBernoulliDenom k * bernoulli j` for $j \le k$. -/
@[expose]
def brumerSinnottClearedBernoulliInt (k j : ℕ) : ℤ :=
  if _ : j ≤ k then
    ((brumerSinnottBernoulliDenom k / (_root_.bernoulli j).den : ℕ) : ℤ) * (_root_.bernoulli j).num
  else 0

/-- Specification `(brumerSinnottClearedBernoulliInt k j : ℚ) = denom * bernoulli j`. -/
@[simp] theorem brumerSinnott_clearedBernoulliInt_cast {k j : ℕ} (hjk : j ≤ k) :
    (brumerSinnottClearedBernoulliInt k j : ℚ) =
      (brumerSinnottBernoulliDenom k : ℚ) * _root_.bernoulli j := by
  rw [brumerSinnottClearedBernoulliInt, dite_eq_left hjk]
  have hdvd : (_root_.bernoulli j).den ∣ brumerSinnottBernoulliDenom k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  conv_rhs => rw [← Rat.num_div_den (_root_.bernoulli j)]
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc',
    eq_div_iff (Nat.cast_ne_zero.mpr (_root_.bernoulli j).den_nz)]
  linear_combination ((_root_.bernoulli j).num : ℚ) *
    (by exact_mod_cast Nat.div_mul_cancel hdvd :
      ((brumerSinnottBernoulliDenom k / (_root_.bernoulli j).den : ℕ) : ℚ) *
        ((_root_.bernoulli j).den : ℚ) = (brumerSinnottBernoulliDenom k : ℚ))

/-- Explicit denominator-cleared generalized Bernoulli element realizing
$M \cdot \mathrm{denom}_k \cdot B_{k, \chi}$ integrally inside any commutative ring $R$. -/
@[expose]
def brumerSinnottClearedGenBernoulli {R : Type*} [CommRing R] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter R M) (k : ℕ) : R :=
  ∑ a : ZMod M, χ a *
    ∑ i ∈ Finset.range (k + 1),
      (brumerSinnottClearedBernoulliInt k i : R) * (k.choose i : R) *
        ((a.val : R) ^ (k - i) * (M : R) ^ i)

private theorem brumerSinnott_clearedBernoulliPoly_eval {M : ℕ} (hM0 : (M : ℚ) ≠ 0) (k m : ℕ) :
    (brumerSinnottBernoulliDenom k : ℚ) * (M : ℚ) ^ k *
        (Polynomial.bernoulli k).eval ((m : ℚ) / M) =
      ∑ i ∈ Finset.range (k + 1),
        (brumerSinnottClearedBernoulliInt k i : ℚ) * (k.choose i : ℚ) *
          ((m : ℚ) ^ (k - i) * (M : ℚ) ^ i) := by
  rw [Polynomial.bernoulli, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, div_pow,
    brumerSinnott_clearedBernoulliInt_cast hik,
    show (M : ℚ) ^ k = (M : ℚ) ^ (k - i) * (M : ℚ) ^ i by rw [← pow_add, Nat.sub_add_cancel hik]]
  have hMpow0 : (M : ℚ) ^ (k - i) ≠ 0 := pow_ne_zero _ hM0
  field_simp

/-- **Exact Comparison with `DirichletCharacter.generalizedBernoulli`**: for $k \ge 2$ and any
$\mathbb{Q}$-algebra $K$ over $R$,
$\mathrm{algebraMap}\ R\ K\ (\mathrm{clearedGenBernoulli}\ \chi\ k) =
(M \cdot \mathrm{denom}_k) \cdot B_{k, \chi_K}$. -/
theorem brumerSinnott_clearedGenBernoulli_spec {R K : Type*} [CommRing R] [CommRing K]
    [Algebra ℚ K] [Algebra R K] {M : ℕ} [NeZero M] (χ : DirichletCharacter R M)
    {k : ℕ} (hk : 2 ≤ k) :
    algebraMap R K (brumerSinnottClearedGenBernoulli χ k) =
      ((M : K) * (brumerSinnottBernoulliDenom k : K)) *
        DirichletCharacter.generalizedBernoulli
          (χ.ringHomComp (algebraMap R K) : DirichletCharacter K M) k := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk]
  dsimp only [brumerSinnottClearedGenBernoulli]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, MulChar.ringHomComp_apply]
  have hmap := congrArg (algebraMap ℚ K)
    (brumerSinnott_clearedBernoulliPoly_eval (Nat.cast_ne_zero.mpr (NeZero.ne M)) k a.val)
  simp only [map_sum, map_mul, map_pow, map_natCast, map_intCast] at hmap
  have hMpowK : (M : K) * (M : K) ^ (k - 1) = (M : K) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hrhs : ((M : K) * (brumerSinnottBernoulliDenom k : K)) * ((M : K) ^ (k - 1) *
      (algebraMap R K (χ a) *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M)))) =
      algebraMap R K (χ a) * ((brumerSinnottBernoulliDenom k : K) * (M : K) ^ k *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M))) := by
    linear_combination algebraMap R K (χ a) * (brumerSinnottBernoulliDenom k : K) *
      algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M)) * hMpowK
  rw [hrhs, hmap, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_mul, map_pow, map_natCast, map_intCast]

/-- Explicit integer polynomial coefficient attached to unit $u \in (\mathbb{Z}/M\mathbb{Z})^\times$
in the denominator-cleared weight-$k$ cyclotomic Stickelberger sum. -/
@[expose]
def brumerSinnottClearedStickelbergerCoeff (M k : ℕ) (u : (ZMod M)ˣ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    brumerSinnottClearedBernoulliInt k i * (k.choose i : ℤ) *
      (((u : ZMod M).val : ℤ) ^ (k - i) * (M : ℤ) ^ i)

/-- Explicit denominator-cleared weight-$k$ cyclotomic Stickelberger element in
$\mathcal{O}[(\mathbb{Z}/M\mathbb{Z})^\times]$. -/
@[expose]
def brumerSinnottClearedStickelbergerElem (𝒪 : Type*) [CommRing 𝒪] (M k : ℕ) [NeZero M] :
    MonoidAlgebra 𝒪 (ZMod M)ˣ :=
  ∑ u : (ZMod M)ˣ,
    MonoidAlgebra.single u (brumerSinnottClearedStickelbergerCoeff M k u : 𝒪)

/-- **Explicit Generalized Bernoulli Evaluation of the Cyclotomic Stickelberger Element**:
for every character $\psi : (\mathbb{Z}/M\mathbb{Z})^\times \to^\times \mathcal{O}^\times$,
evaluating `brumerSinnottClearedStickelbergerElem 𝒪 M k` along `brumerSinnottCharAlgHom ψ`
yields `brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k`. -/
@[simp] theorem brumerSinnott_charAlgHom_clearedStickelbergerElem {𝒪 : Type*} [CommRing 𝒪]
    (M k : ℕ) [NeZero M] (ψ : (ZMod M)ˣ →* 𝒪ˣ) :
    brumerSinnottCharAlgHom ψ (brumerSinnottClearedStickelbergerElem 𝒪 M k) =
      brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k := by
  classical
  dsimp only [brumerSinnottClearedStickelbergerElem, brumerSinnottClearedGenBernoulli]
  let term : ZMod M → 𝒪 := fun a ↦
    ∑ i ∈ Finset.range (k + 1),
      (brumerSinnottClearedBernoulliInt k i : 𝒪) * (k.choose i : 𝒪) *
        ((a.val : 𝒪) ^ (k - i) * (M : 𝒪) ^ i)
  have hfilt : ∑ a : ZMod M, (MulChar.ofUnitHom ψ) a * term a =
      ∑ a ∈ Finset.univ.filter IsUnit, (MulChar.ofUnitHom ψ) a * term a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot ↦ ?_
    rw [MulChar.map_nonunit _ fun hu ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hu⟩),
      zero_mul]
  have hbij : ∑ u : (ZMod M)ˣ, (ψ u : 𝒪) * term (u : ZMod M) =
      ∑ a ∈ Finset.univ.filter IsUnit, (MulChar.ofUnitHom ψ) a * term a :=
    Finset.sum_bij (fun (u : (ZMod M)ˣ) _ ↦ (u : ZMod M))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ heq ↦ Units.ext heq)
      (fun a ha ↦ let ⟨u, hu⟩ := (Finset.mem_filter.mp ha).2; ⟨u, Finset.mem_univ u, hu⟩)
      (fun u _ ↦ by rw [MulChar.ofUnitHom_coe])
  rw [map_sum, show (∑ a : ZMod M, (MulChar.ofUnitHom ψ) a * term a) =
      ∑ u : (ZMod M)ˣ, (ψ u : 𝒪) * term (u : ZMod M) from hfilt.trans hbij.symm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [brumerSinnott_charAlgHom_single, mul_comm]
  congr 1
  dsimp only [brumerSinnottClearedStickelbergerCoeff, term]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Odd-weight anti-symmetry of `brumerSinnottClearedStickelbergerCoeff` for $M \ge 2$ and
odd $k$. -/
theorem brumerSinnott_clearedStickelbergerCoeff_neg {M k : ℕ} (hM : 2 ≤ M)
    (hk_odd : Odd k) (u : (ZMod M)ˣ) :
    brumerSinnottClearedStickelbergerCoeff M k (-u) =
      -brumerSinnottClearedStickelbergerCoeff M k u := by
  have : NeZero M := ⟨by omega⟩
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_ne0 : (u : ZMod M) ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ZMod M) = 0 := by
      have hm := Units.val_mul u u⁻¹; rwa [mul_inv_cancel, Units.val_one, h0, zero_mul] at hm
    have hM1 : M = 1 := ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h1.symm)
    omega
  have hneg_val : ((-u : (ZMod M)ˣ) : ZMod M).val = M - (u : ZMod M).val := by
    rw [Units.val_neg, ZMod.neg_val]; simp [hu_ne0]
  have heval_eq : ∀ v : (ZMod M)ˣ,
      (brumerSinnottClearedStickelbergerCoeff M k v : ℚ) =
        (brumerSinnottBernoulliDenom k : ℚ) * (M : ℚ) ^ k *
          (Polynomial.bernoulli k).eval (((v : ZMod M).val : ℚ) / (M : ℚ)) := fun v ↦ by
    rw [brumerSinnott_clearedBernoulliPoly_eval hM0 k (v : ZMod M).val]
    dsimp only [brumerSinnottClearedStickelbergerCoeff]; push_cast; rfl
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, heval_eq (-u), heval_eq u, hneg_val,
    Nat.cast_sub (ZMod.val_lt (u : ZMod M)).le,
    show ((M : ℚ) - ((u : ZMod M).val : ℚ)) / (M : ℚ) =
      1 - ((u : ZMod M).val : ℚ) / (M : ℚ) by field_simp,
    Polynomial.bernoulli_eval_one_sub, hk_odd.neg_one_pow]
  ring

/-- **Identification of Explicit Cyclotomic Stickelberger Sum with `brumerSinnottHigherTheta`**:
when $M \ge 2$, $k$ is odd, $\mathcal{O}$ splits $(\mathbb{Z}/M\mathbb{Z})^\times$, and
$2 |(\mathbb{Z}/M\mathbb{Z})^\times| \in \mathcal{O}^\times$, the explicit Stickelberger sum
`brumerSinnottClearedStickelbergerElem 𝒪 M k` equals
`brumerSinnottHigherTheta (-1) h2 hG (fun ψ ↦ brumerSinnottClearedGenBernoulli _ k)` and
vanishes on every even character. -/
theorem brumerSinnott_clearedStickelbergerElem_eq_higherTheta {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] {M k : ℕ} (hM : 2 ≤ M) [NeZero M] (hk_odd : Odd k)
    (h2 : IsUnit (2 : 𝒪)) (hG : IsUnit (Fintype.card (ZMod M)ˣ : 𝒪))
    (hchars : Nat.card ((ZMod M)ˣ →* 𝒪ˣ) = Fintype.card (ZMod M)ˣ) :
    brumerSinnottClearedStickelbergerElem 𝒪 M k =
      brumerSinnottHigherTheta (-1 : (ZMod M)ˣ) h2 hG
        (fun ψ ↦ brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k) ∧
      ∀ ψ : (ZMod M)ˣ →* 𝒪ˣ, ψ (-1) = 1 →
        brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k = 0 := by
  have _ : Finite ((ZMod M)ˣ →* 𝒪ˣ) :=
    (finite_and_natCard_monoidHom_units_le (Q := (ZMod M)ˣ) (𝒪 := 𝒪)).1
  let _ : Fintype ((ZMod M)ˣ →* 𝒪ˣ) := Fintype.ofFinite ((ZMod M)ˣ →* 𝒪ˣ)
  have heven0 : ∀ ψ : (ZMod M)ˣ →* 𝒪ˣ, ψ (-1) = 1 →
      brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k = 0 := by
    intro ψ heven
    rw [← brumerSinnott_charAlgHom_clearedStickelbergerElem M k ψ]
    have hneg_elem :
        MonoidAlgebra.single (-1 : (ZMod M)ˣ) (1 : 𝒪) *
            brumerSinnottClearedStickelbergerElem 𝒪 M k =
          -brumerSinnottClearedStickelbergerElem 𝒪 M k := by
      dsimp only [brumerSinnottClearedStickelbergerElem]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod M)ˣ)) _ _ fun u ↦ ?_
      change MonoidAlgebra.single (-1 : (ZMod M)ˣ) (1 : 𝒪) *
          MonoidAlgebra.single u (brumerSinnottClearedStickelbergerCoeff M k u : 𝒪) =
        -(MonoidAlgebra.single ((-1 : (ZMod M)ˣ) * u)
          (brumerSinnottClearedStickelbergerCoeff M k ((-1 : (ZMod M)ˣ) * u) : 𝒪))
      rw [MonoidAlgebra.single_mul_single, one_mul, neg_one_mul,
        brumerSinnott_clearedStickelbergerCoeff_neg hM hk_odd u, Int.cast_neg,
        MonoidAlgebra.single_neg, neg_neg]
    have heval := congrArg (brumerSinnottCharAlgHom ψ) hneg_elem
    rw [map_mul, brumerSinnott_charAlgHom_single_one, heven, Units.val_one, one_mul, map_neg]
      at heval
    exact (mul_eq_zero.mp (show (2 : 𝒪) * brumerSinnottCharAlgHom ψ
      (brumerSinnottClearedStickelbergerElem 𝒪 M k) = 0 by linear_combination heval)).resolve_left
      h2.ne_zero
  refine ⟨?_, heven0⟩
  rw [brumerSinnott_higherTheta_eq_sum_of_even_zero (by simp : (-1 : (ZMod M)ˣ) ^ 2 = 1)
    h2 hG heven0]
  calc
    brumerSinnottClearedStickelbergerElem 𝒪 M k
        = brumerSinnottClearedStickelbergerElem 𝒪 M k *
            ∑ ψ : (ZMod M)ˣ →* 𝒪ˣ, brumerSinnottCharIdempotent hG ψ := by
          rw [brumerSinnott_sum_charIdempotent hG hchars, mul_one]
    _ = ∑ ψ : (ZMod M)ˣ →* 𝒪ˣ,
          brumerSinnottClearedGenBernoulli (MulChar.ofUnitHom ψ) k •
            brumerSinnottCharIdempotent hG ψ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [brumerSinnott_mul_charIdempotent, brumerSinnott_charAlgHom_clearedStickelbergerElem]

/-- **Weight-$1$ Rational Stickelberger Evaluation on Odd Characters**:
evaluating `HerbrandRibetStickelberger.stickelbergerRatElement M` mapped into a $\mathbb{Q}$-domain
$K$ along an odd character $\psi : (\mathbb{Z}/M\mathbb{Z})^\times \to^\times K^\times$
($\psi(-1) = -1$) equals the generalized first Bernoulli number $B_{1, \psi^{-1}}$. -/
theorem brumerSinnott_stickelbergerRat_eval_odd_bernoulliOne {K : Type*} [CommRing K] [IsDomain K]
    [Algebra ℚ K] {M : ℕ} [NeZero M] {ψ : (ZMod M)ˣ →* Kˣ} (hodd : ψ (-1) = -1) :
    brumerSinnottCharAlgHom ψ
        (MonoidAlgebra.ofCoeff
          (Finsupp.mapRange (algebraMap ℚ K) (map_zero _) (stickelbergerRatElement M).coeff)) =
      generalizedBernoulliOne M (fun a : (ZMod M)ˣ ↦ ((ψ a)⁻¹ : Kˣ) : (ZMod M)ˣ → K) := by
  have hψ_ne1 : ψ⁻¹ ≠ 1 := fun h1 ↦ by
    have h := DFunLike.congr_fun h1 (-1)
    rw [MonoidHom.inv_apply, MonoidHom.one_apply, inv_eq_one, hodd] at h
    have hval := congrArg Units.val h
    rw [Units.val_neg, Units.val_one] at hval
    have h2 : (2 : K) = 0 := by linear_combination -hval
    exact one_ne_zero (calc (1 : K) = algebraMap ℚ K ((2 : ℚ)⁻¹ * 2) := by norm_num
      _ = algebraMap ℚ K (2 : ℚ)⁻¹ * algebraMap ℚ K 2 := map_mul _ _ _
      _ = 0 := by rw [map_ofNat, h2, mul_zero])
  have hsum0 : ∑ a : (ZMod M)ˣ, (((ψ a)⁻¹ : Kˣ) : K) = 0 :=
    (sum_char_eq_and_exists_ne_one (G := (ZMod M)ˣ) (𝒪 := K)).1 ψ⁻¹ hψ_ne1
  rw [generalizedBernoulliOne_of_sum_zero hsum0]
  have hmap_elem :
      MonoidAlgebra.ofCoeff
          (Finsupp.mapRange (algebraMap ℚ K) (map_zero _) (stickelbergerRatElement M).coeff) =
        ∑ σ : (ZMod M)ˣ,
          MonoidAlgebra.single σ (algebraMap ℚ K (stickelbergerRatCoeff M σ)) := by
    ext σ
    rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, brumerSinnott_coeff_sum_single,
      show (stickelbergerRatElement M).coeff σ =
        (∑ τ : (ZMod M)ˣ, MonoidAlgebra.single τ (stickelbergerRatCoeff M τ)).coeff σ from rfl,
      brumerSinnott_coeff_sum_single]
  rw [hmap_elem, map_sum]
  refine (Equiv.sum_comp (Equiv.inv (ZMod M)ˣ) _).symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Equiv.inv_apply, brumerSinnott_charAlgHom_single, map_inv, mul_comm,
    show stickelbergerRatCoeff M a⁻¹ = fractionalStickelbergerTerm M a⁻¹⁻¹ from rfl, inv_inv]

end CyclotomicBernoulliEvaluation

/-! ### 2. Equivariant Annihilation to Per-Character Fitting-Ideal Inclusion & Length Bounds -/

section EquivariantFittingDescent

variable {G 𝒪 H : Type*} [CommGroup G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪]
  [AddCommGroup H] [Module (MonoidAlgebra 𝒪 G) H] [Module 𝒪 H]
  [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) H]

/-- **Equivariant Annihilation to Per-Character Fitting-Ideal Inclusion & DVR Length Bound**:
if `brumerSinnottHigherTheta c h2 hG b ∈ TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G) H 0` for a
finitely generated $\mathcal{O}[G]$-module $H$ over a discrete valuation ring $\mathcal{O}$, then
simultaneously for **EVERY** odd character $\psi : G \to^\times \mathcal{O}^\times$
($\psi(c) = -1$):
1. `Ideal.span {b ψ} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0`,
2. $b(\psi)$ annihilates $H_\psi$,
3. $\mathrm{length}_{\mathcal{O}}(H_\psi) \le \mathrm{length}_{\mathcal{O}}(\mathcal{O}/(b(\psi)))$,
4. whenever $b(\psi) \ne 0$, strict finiteness $\mathrm{length}_{\mathcal{O}}(H_\psi) < \infty$,
5. whenever $b(\psi) \in \mathcal{O}^\times$, $H_\psi = 0$ (`Subsingleton` and length $0$). -/
theorem brumerSinnott_equivariant_fitting_to_odd_char [IsDiscreteValuationRing 𝒪]
    [Module.Finite (MonoidAlgebra 𝒪 G) H]
    {c : G} (h2 : IsUnit (2 : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪))
    {b : (G →* 𝒪ˣ) → 𝒪}
    (hmem : brumerSinnottHigherTheta c h2 hG b ∈
      TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G) H 0)
    {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) :
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ
    let _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    Ideal.span {b ψ} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 ∧
      (∀ x : H_ψ, b ψ • x = 0) ∧
      Module.length 𝒪 H_ψ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {b ψ}) ∧
      (b ψ ≠ 0 → Module.length 𝒪 H_ψ < ⊤) ∧
      (IsUnit (b ψ) → Subsingleton H_ψ ∧ Module.length 𝒪 H_ψ = 0) := by
  dsimp only
  let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ
  have _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
  have hfit : Ideal.span {b ψ} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 := by
    rw [brumerSinnott_fittingIdeal_isotypic_eq_map (H := H) hG ψ 0,
      Ideal.span_singleton_le_iff_mem]
    have hmap := Ideal.mem_map_of_mem (brumerSinnottCharAlgHom ψ).toRingHom hmem
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      brumerSinnott_charAlgHom_higherTheta_odd h2 hG b hodd] at hmap
  have hann : ∀ x : H_ψ, b ψ • x = 0 :=
    Module.mem_annihilator.mp
      ((hfit.trans TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self _))
  obtain ⟨hlen_le, hlt_imp⟩ := brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfit
  refine ⟨hfit, hann, hlen_le, fun hb0 ↦ hlt_imp (mt Ideal.span_singleton_eq_bot.mp hb0),
    fun hu ↦ ?_⟩
  obtain ⟨hsub, hlen0, _⟩ := brumerSinnott_dvr_subsingleton_of_isUnit_le_fittingIdeal hu hfit
  exact ⟨hsub, hlen0⟩

/-- Finite-residue-field cardinality certification accompanying
`brumerSinnott_equivariant_fitting_to_odd_char`: whenever $b(\psi) \ne 0$, $H_\psi$ is strictly
`Finite` with `Nat.card H_ψ ∣ Nat.card (𝒪 ⧸ Ideal.span {b ψ})`. -/
theorem brumerSinnott_equivariant_fitting_odd_char_finite_card [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Module.Finite (MonoidAlgebra 𝒪 G) H]
    {c : G} (h2 : IsUnit (2 : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪))
    {b : (G →* 𝒪ˣ) → 𝒪}
    (hmem : brumerSinnottHigherTheta c h2 hG b ∈
      TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G) H 0)
    {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) (hb0 : b ψ ≠ 0) :
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ
    Finite H_ψ ∧
      Module.length 𝒪 H_ψ < ⊤ ∧
      Nat.card H_ψ ∣ Nat.card (𝒪 ⧸ Ideal.span {b ψ}) ∧
      Nat.card H_ψ ≤ Nat.card (𝒪 ⧸ Ideal.span {b ψ}) := by
  dsimp only
  let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 H) ψ
  have _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
  obtain ⟨hfit, _, _, _, _⟩ := brumerSinnott_equivariant_fitting_to_odd_char h2 hG hmem hodd
  exact brumerSinnott_dvr_finite_and_natCard_dvd_of_span_le_fittingIdeal hb0 hfit

/-- **Simultaneous All-Odd-Character Total Length Bound over a Splitting $\mathbb{Z}_\ell$-DVR**:
under $\ell \nmid 2|G|$, if $\mathcal{O}$ splits $G$, complex conjugation $c$ acts as $-1$ on $H$,
$\theta(b) \in \mathrm{Fitt}_0^{\mathcal{O}[G]}(H)$, and $b(\psi) \ne 0$ for every odd $\psi$,
then $H$ has strictly finite $\mathcal{O}$-length bounded by
$\sum_{\psi \in S_{\mathrm{odd}}} \mathrm{length}_{\mathcal{O}}(\mathcal{O}/(b(\psi)))$. -/
theorem brumerSinnott_equivariant_fitting_total_odd_length {ℓ : ℕ} [Fact ℓ.Prime]
    [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] [Module.Finite (MonoidAlgebra 𝒪 G) H]
    {c : G} (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1)
    (hnd : ¬ (ℓ ∣ 2 * Fintype.card G))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G)
    (hact_c : ∀ x : H, MonoidAlgebra.single c (1 : 𝒪) • x = -x)
    {b : (G →* 𝒪ˣ) → 𝒪}
    (hmem : brumerSinnottHigherTheta c
        (brumerSinnott_isUnit_two_and_card_of_not_dvd (G := G) (𝒪 := 𝒪) hnd).1
        (brumerSinnott_isUnit_two_and_card_of_not_dvd (G := G) (𝒪 := 𝒪) hnd).2 b ∈
      TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G) H 0)
    (hbnz : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 → b ψ ≠ 0) :
    ∃ S_odd : Finset (G →* 𝒪ˣ),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      Module.length 𝒪 H < ⊤ ∧
      Module.length 𝒪 H ≤
        ∑ ψ ∈ S_odd, Module.length 𝒪 (𝒪 ⧸ Ideal.span {b ψ}) := by
  classical
  obtain ⟨h2, hG⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (G := G) (𝒪 := 𝒪) hnd
  let ρ := brumerSinnottRepOfGroupRingModule G 𝒪 H
  obtain ⟨S_odd, hcard, hodd_mem, ⟨e⟩⟩ :=
    exists_odd_isotypic_linearEquiv c ρ h2 hG hchars hc_sq hc_ne (by ext x; exact hact_c x)
  have hlen_sum : Module.length 𝒪 H =
      ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
    rw [← e.length_eq, Module.length_pi_of_fintype, Finset.univ_eq_attach,
      Finset.sum_attach S_odd (fun ψ ↦ Module.length 𝒪 (charIsotypicSubmodule ρ ψ))]
  have hle_sum : Module.length 𝒪 H ≤ ∑ ψ ∈ S_odd, Module.length 𝒪 (𝒪 ⧸ Ideal.span {b ψ}) := by
    rw [hlen_sum]
    exact Finset.sum_le_sum fun ψ hψ ↦
      (brumerSinnott_equivariant_fitting_to_odd_char h2 hG hmem (hodd_mem ψ hψ)).2.2.1
  have hlt_top : Module.length 𝒪 H < ⊤ := by
    rw [hlen_sum]
    clear hcard hlen_sum hle_sum e
    induction S_odd using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact lt_top_iff_ne_top.mpr ENat.zero_ne_top
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      have ha_odd : a c = -1 := hodd_mem a (Finset.mem_insert_self a s)
      exact WithTop.add_lt_top.mpr
        ⟨(brumerSinnott_equivariant_fitting_to_odd_char h2 hG hmem ha_odd).2.2.2.1 (hbnz a ha_odd),
         ih (fun ψ hψ ↦ hodd_mem ψ (Finset.mem_insert_of_mem hψ))⟩
  exact ⟨S_odd, hcard, hodd_mem, hlt_top, hle_sum⟩

end EquivariantFittingDescent

/-! ### 3. Unramified Quadratic Splitting DVR $\mathbb{Z}_\ell[i]$, Realizations, & Sharpness -/

section GroundRealizationsAndSharpness

/-- Canonical unramified quadratic splitting ring $\mathcal{O}_\ell = \mathbb{Z}_\ell[i]$
(realized as `QuadraticAlgebra ℤ_[ℓ] (-1) 0`) over $\mathbb{Z}_\ell$ for primes $\ell \equiv 3
\pmod{4}$, splitting $\mathbb{Z}/4\mathbb{Z}$ via $i^2 = -1$. -/
abbrev BrumerSinnottGaussian (ℓ : ℕ) [Fact ℓ.Prime] : Type :=
  QuadraticAlgebra ℤ_[ℓ] (-1) 0

section GaussianPadicDvr

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

private theorem brumerSinnott_toZMod_eq_zero_iff (x : ℤ_[ℓ]) :
    PadicInt.toZMod x = 0 ↔ (ℓ : ℤ_[ℓ]) ∣ x := by
  have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).mp PadicInt.irreducible_p
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, hmax, Ideal.mem_span_singleton]

private theorem brumerSinnott_dvd_of_dvd_sq_add_sq (hmod4 : ℓ % 4 = 3) {a b : ℤ_[ℓ]}
    (h : (ℓ : ℤ_[ℓ]) ∣ a ^ 2 + b ^ 2) :
    (ℓ : ℤ_[ℓ]) ∣ a ∧ (ℓ : ℤ_[ℓ]) ∣ b := by
  have hmod : PadicInt.toZMod a ^ 2 + PadicInt.toZMod b ^ 2 = 0 := by
    have h0 := (brumerSinnott_toZMod_eq_zero_iff _).mpr h
    rwa [map_add, map_pow, map_pow] at h0
  have h1_ne_m1 : (1 : ZMod ℓ) ≠ -1 := fun heq ↦ by
    have h2' : (2 : ZMod ℓ) = 0 := by
      calc (2 : ZMod ℓ) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [← heq]
        _ = 0 := add_neg_cancel 1
    have hle : ℓ ≤ 2 :=
      Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by exact_mod_cast h2'))
    omega
  have hb0 : PadicInt.toZMod b = 0 := by
    by_contra hb_ne
    let t : ZMod ℓ := PadicInt.toZMod a * (PadicInt.toZMod b)⁻¹
    have ht_sq : t ^ 2 = -1 := by
      dsimp only [t]
      rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left hmod, neg_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hb_ne)]
    have ht_ne : t ≠ 0 := fun ht0 ↦ by
      rw [ht0, zero_pow two_ne_zero] at ht_sq; exact neg_ne_zero.mpr one_ne_zero ht_sq.symm
    have hfermat : t ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht_ne
    have hodd : Odd ((ℓ - 1) / 2) := ⟨(ℓ - 3) / 4, by omega⟩
    rw [show ℓ - 1 = 2 * ((ℓ - 1) / 2) by omega, pow_mul, ht_sq, hodd.neg_one_pow] at hfermat
    exact h1_ne_m1 hfermat.symm
  rw [hb0, zero_pow two_ne_zero, add_zero] at hmod
  exact ⟨(brumerSinnott_toZMod_eq_zero_iff a).mp (eq_zero_of_pow_eq_zero hmod),
    (brumerSinnott_toZMod_eq_zero_iff b).mp hb0⟩

private theorem brumerSinnott_gaussian_isUnit_iff (hmod4 : ℓ % 4 = 3)
    (z : BrumerSinnottGaussian ℓ) :
    IsUnit z ↔ ¬ ((ℓ : ℤ_[ℓ]) ∣ z.re ∧ (ℓ : ℤ_[ℓ]) ∣ z.im) := by
  have hnorm : QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hnorm, PadicInt.isUnit_iff,
    show (‖z.re ^ 2 + z.im ^ 2‖ = 1) ↔ ¬ ((ℓ : ℤ_[ℓ]) ∣ z.re ^ 2 + z.im ^ 2) from by
      rw [← PadicInt.norm_lt_one_iff_dvd]
      exact ⟨fun h hlt ↦ hlt.ne h,
        fun hnlt ↦ le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnlt)⟩]
  exact not_congr ⟨brumerSinnott_dvd_of_dvd_sq_add_sq hmod4,
    fun ⟨ha, hb⟩ ↦ dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero)⟩

/-- For every prime $\ell \equiv 3 \pmod{4}$, $\mathbb{Z}_\ell[i]$ is an integral domain. -/
theorem brumerSinnott_gaussian_isDomain (hmod4 : ℓ % 4 = 3) :
    IsDomain (BrumerSinnottGaussian ℓ) := by
  have hnorm0 : ∀ z : BrumerSinnottGaussian ℓ, QuadraticAlgebra.norm z = 0 → z = 0 := fun z h0 ↦ by
    rw [QuadraticAlgebra.norm_def] at h0
    have hsq : z.re ^ 2 + z.im ^ 2 = 0 := by linear_combination h0
    by_contra hne
    have hall : ∀ n : ℕ, (ℓ : ℤ_[ℓ]) ^ n ∣ z.re ∧ (ℓ : ℤ_[ℓ]) ^ n ∣ z.im := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
        have hab : a ^ 2 + b ^ 2 = 0 :=
          (mul_eq_zero.mp (show (ℓ : ℤ_[ℓ]) ^ (2 * n) * (a ^ 2 + b ^ 2) = 0 by
            calc (ℓ : ℤ_[ℓ]) ^ (2 * n) * (a ^ 2 + b ^ 2)
                = ((ℓ : ℤ_[ℓ]) ^ n * a) ^ 2 + ((ℓ : ℤ_[ℓ]) ^ n * b) ^ 2 := by ring
              _ = z.re ^ 2 + z.im ^ 2 := by rw [← ha, ← hb]
              _ = 0 := hsq)).resolve_left (pow_ne_zero _ PadicInt.irreducible_p.ne_zero)
        obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ :=
          brumerSinnott_dvd_of_dvd_sq_add_sq hmod4 (hab ▸ dvd_zero _)
        exact ⟨⟨a', by rw [ha, ha', pow_succ, mul_assoc]⟩,
          ⟨b', by rw [hb, hb', pow_succ, mul_assoc]⟩⟩
    have hz0 : ∀ x : ℤ_[ℓ], (∀ n : ℕ, (ℓ : ℤ_[ℓ]) ^ n ∣ x) → x = 0 := fun x hx ↦ by
      by_contra hx0
      have := (PadicInt.mem_span_pow_iff_le_valuation x hx0 (x.valuation + 1)).mp
        (Ideal.mem_span_singleton.mpr (hx (x.valuation + 1))); omega
    exact hne (QuadraticAlgebra.ext (hz0 z.re fun n ↦ (hall n).1) (hz0 z.im fun n ↦ (hall n).2))
  have _ : Nontrivial (BrumerSinnottGaussian ℓ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩⟩
  have _ : NoZeroDivisors (BrumerSinnottGaussian ℓ) := ⟨fun {x y} hxy ↦ by
    rcases mul_eq_zero.mp (by rw [← map_mul, hxy, QuadraticAlgebra.norm_zero] :
      QuadraticAlgebra.norm x * QuadraticAlgebra.norm y = 0) with hx | hy
    · exact Or.inl (hnorm0 x hx)
    · exact Or.inr (hnorm0 y hy)⟩
  exact NoZeroDivisors.to_isDomain (BrumerSinnottGaussian ℓ)

private theorem brumerSinnott_gaussian_exists_prime_pow_mul_unit (hmod4 : ℓ % 4 = 3)
    {z : BrumerSinnottGaussian ℓ} (hz : z ≠ 0) :
    ∃ (k : ℕ) (u : (BrumerSinnottGaussian ℓ)ˣ), z = (ℓ : BrumerSinnottGaussian ℓ) ^ k * u := by
  have hbd : ∃ n : ℕ, ¬ ((ℓ : ℤ_[ℓ]) ^ n ∣ z.re ∧ (ℓ : ℤ_[ℓ]) ^ n ∣ z.im) := by
    by_cases hre : z.re ≠ 0
    · exact ⟨z.re.valuation + 1, fun h ↦ by
        have := (PadicInt.mem_span_pow_iff_le_valuation z.re hre _).mp
          (Ideal.mem_span_singleton.mpr h.1); omega⟩
    · have him : z.im ≠ 0 := fun hi ↦ hz (QuadraticAlgebra.ext (not_ne_iff.mp hre) hi)
      exact ⟨z.im.valuation + 1, fun h ↦ by
        have := (PadicInt.mem_span_pow_iff_le_valuation z.im him _).mp
          (Ideal.mem_span_singleton.mpr h.2); omega⟩
  classical
  let m : ℕ := Nat.find hbd
  have hm_not : ¬ ((ℓ : ℤ_[ℓ]) ^ m ∣ z.re ∧ (ℓ : ℤ_[ℓ]) ^ m ∣ z.im) := Nat.find_spec hbd
  have hm_pos : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega] at hm_not; exact hm_not ⟨by simp, by simp⟩
  let k : ℕ := m - 1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : (ℓ : ℤ_[ℓ]) ^ k ∣ z.re ∧ (ℓ : ℤ_[ℓ]) ^ k ∣ z.im := by
    by_contra hnot; exact Nat.find_min hbd (by omega : k < m) hnot
  let w : BrumerSinnottGaussian ℓ := ⟨a, b⟩
  have hw_unit : IsUnit w := by
    rw [brumerSinnott_gaussian_isUnit_iff hmod4]
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    exact hm_not ⟨⟨a', by rw [← show k + 1 = m by omega, pow_succ, mul_assoc, ← ha', ← ha]⟩,
      ⟨b', by rw [← show k + 1 = m by omega, pow_succ, mul_assoc, ← hb', ← hb]⟩⟩
  refine ⟨k, hw_unit.unit, ?_⟩
  have hℓk : ((ℓ : BrumerSinnottGaussian ℓ) ^ k) =
      algebraMap ℤ_[ℓ] (BrumerSinnottGaussian ℓ) ((ℓ : ℤ_[ℓ]) ^ k) := by rw [map_pow, map_natCast]
  change z = (ℓ : BrumerSinnottGaussian ℓ) ^ k * w
  rw [hℓk, ← Algebra.smul_def]
  exact QuadraticAlgebra.ext ha hb

/-- For every prime $\ell \equiv 3 \pmod{4}$, $\mathbb{Z}_\ell[i]$ is a discrete valuation ring. -/
theorem brumerSinnott_gaussian_isDvr (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  have hℓ_ne : (ℓ : BrumerSinnottGaussian ℓ) ≠ 0 :=
    fun h0 ↦ PadicInt.irreducible_p.ne_zero (congrArg QuadraticAlgebra.re h0)
  have hℓ_nu : ¬ IsUnit (ℓ : BrumerSinnottGaussian ℓ) := by
    rw [brumerSinnott_gaussian_isUnit_iff hmod4]; push Not; exact ⟨dvd_refl _, dvd_zero _⟩
  let _ : IsPrincipalIdealRing (BrumerSinnottGaussian ℓ) := ⟨fun I ↦ by
    by_cases hI : I = ⊥
    · exact ⟨0, by rw [hI]; simp⟩
    · classical
      have hpowI : ∀ {k : ℕ} {u : (BrumerSinnottGaussian ℓ)ˣ},
          (ℓ : BrumerSinnottGaussian ℓ) ^ k * u ∈ I → (ℓ : BrumerSinnottGaussian ℓ) ^ k ∈ I :=
        fun {k u} hzI ↦ by
          simpa [mul_assoc] using I.mul_mem_right ((u⁻¹ : (BrumerSinnottGaussian ℓ)ˣ) :
            BrumerSinnottGaussian ℓ) hzI
      have hexk : ∃ k : ℕ, (ℓ : BrumerSinnottGaussian ℓ) ^ k ∈ I := by
        obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        obtain ⟨k, u, rfl⟩ := brumerSinnott_gaussian_exists_prime_pow_mul_unit hmod4 hz0
        exact ⟨k, hpowI hzI⟩
      let k₀ : ℕ := Nat.find hexk
      refine ⟨(ℓ : BrumerSinnottGaussian ℓ) ^ k₀, le_antisymm ?_
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Nat.find_spec hexk))⟩
      intro z hzI
      by_cases hz0 : z = 0
      · rw [hz0]; exact Submodule.zero_mem _
      · obtain ⟨k, u, rfl⟩ := brumerSinnott_gaussian_exists_prime_pow_mul_unit hmod4 hz0
        have hk_ge : k₀ ≤ k := Nat.find_min' hexk (hpowI hzI)
        exact Submodule.mem_span_singleton.mpr ⟨(ℓ : BrumerSinnottGaussian ℓ) ^ (k - k₀) * u, by
          rw [smul_eq_mul, mul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk_ge]⟩⟩
  let _ : IsLocalRing (BrumerSinnottGaussian ℓ) :=
    IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ by
      rw [mem_nonunits_iff] at hx hy; rw [brumerSinnott_gaussian_isUnit_iff hmod4] at hx hy hxy
      push Not at hx hy; exact hxy ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩
  exact ⟨fun hbot ↦ hℓ_ne
    (Ideal.mem_bot.mp (hbot ▸ (IsLocalRing.mem_maximalIdeal _).mpr hℓ_nu))⟩

/-- For every prime $\ell \equiv 3 \pmod{4}$, $\mathbb{Z}_\ell[i]$ is unramified over
$\mathbb{Z}_\ell$ (uniformizer $\ell$) with finite residue field. -/
theorem brumerSinnott_gaussian_unramified_and_finite (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) :=
      brumerSinnott_gaussian_isDvr hmod4
    Ideal.span {(ℓ : BrumerSinnottGaussian ℓ)} =
        IsLocalRing.maximalIdeal (BrumerSinnottGaussian ℓ) ∧
      Finite (BrumerSinnottGaussian ℓ ⧸ IsLocalRing.maximalIdeal (BrumerSinnottGaussian ℓ)) := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  have hℓ_ne : (ℓ : BrumerSinnottGaussian ℓ) ≠ 0 :=
    fun h0 ↦ PadicInt.irreducible_p.ne_zero (congrArg QuadraticAlgebra.re h0)
  have hℓ_nu : ¬ IsUnit (ℓ : BrumerSinnottGaussian ℓ) := by
    rw [brumerSinnott_gaussian_isUnit_iff hmod4]; push Not; exact ⟨dvd_refl _, dvd_zero _⟩
  have hℓ_irred : Irreducible (ℓ : BrumerSinnottGaussian ℓ) := ⟨hℓ_nu, fun x y hxy ↦ by
    obtain ⟨kx, ux, rfl⟩ := brumerSinnott_gaussian_exists_prime_pow_mul_unit hmod4
      (z := x) (fun h ↦ hℓ_ne (by rw [hxy, h, zero_mul]))
    obtain ⟨ky, uy, rfl⟩ := brumerSinnott_gaussian_exists_prime_pow_mul_unit hmod4
      (z := y) (fun h ↦ hℓ_ne (by rw [hxy, h, mul_zero]))
    by_cases hkx : kx = 0
    · subst hkx; exact Or.inl (by rw [pow_zero, one_mul]; exact ux.isUnit)
    · by_cases hky : ky = 0
      · subst hky; exact Or.inr (by rw [pow_zero, one_mul]; exact uy.isUnit)
      · exfalso
        let m : ℕ := kx + ky - 2
        have hfac : (ℓ : BrumerSinnottGaussian ℓ) * 1 =
            (ℓ : BrumerSinnottGaussian ℓ) * ((ℓ : BrumerSinnottGaussian ℓ) *
              ((ℓ : BrumerSinnottGaussian ℓ) ^ m * ((ux : BrumerSinnottGaussian ℓ) * uy))) := by
          calc (ℓ : BrumerSinnottGaussian ℓ) * 1 = (ℓ : BrumerSinnottGaussian ℓ) := mul_one _
            _ = (ℓ : BrumerSinnottGaussian ℓ) ^ kx * ux *
                  ((ℓ : BrumerSinnottGaussian ℓ) ^ ky * uy) := hxy
            _ = (ℓ : BrumerSinnottGaussian ℓ) ^ (kx + ky) * (ux * uy) := by
                  rw [mul_mul_mul_comm, ← pow_add]
            _ = (ℓ : BrumerSinnottGaussian ℓ) ^ (1 + (m + 1)) * (ux * uy) := by
                  rw [show kx + ky = 1 + (m + 1) by omega]
            _ = _ := by rw [pow_add, pow_one, pow_succ', mul_assoc, mul_assoc]
        exact hℓ_nu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hℓ_ne hfac).symm)⟩
  have hmax : Ideal.span {(ℓ : BrumerSinnottGaussian ℓ)} =
      IsLocalRing.maximalIdeal (BrumerSinnottGaussian ℓ) :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hℓ_irred).symm
  refine ⟨hmax, ?_⟩
  let _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  refine Finite.of_surjective (fun p : ZMod ℓ × ZMod ℓ ↦
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (BrumerSinnottGaussian ℓ))
        ⟨(p.1.val : ℤ_[ℓ]), (p.2.val : ℤ_[ℓ])⟩) fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨(PadicInt.toZMod z.re, PadicInt.toZMod z.im), (Ideal.Quotient.eq).mpr ?_⟩
  rw [← hmax, Ideal.mem_span_singleton]
  have hdvd : ∀ r : ℤ_[ℓ], (ℓ : ℤ_[ℓ]) ∣ ((PadicInt.toZMod r).val : ℤ_[ℓ]) - r := fun r ↦ by
    rw [← brumerSinnott_toZMod_eq_zero_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨a, ha⟩ := hdvd z.re
  obtain ⟨b, hb⟩ := hdvd z.im
  refine ⟨⟨a, b⟩, ?_⟩
  rw [show (ℓ : BrumerSinnottGaussian ℓ) = algebraMap ℤ_[ℓ] (BrumerSinnottGaussian ℓ) (ℓ : ℤ_[ℓ])
    by rw [map_natCast], ← Algebra.smul_def]
  exact QuadraticAlgebra.ext ha hb

private def brumerSinnottIUnit : (BrumerSinnottGaussian ℓ)ˣ :=
  Units.mkOfMulEqOne QuadraticAlgebra.omega (-QuadraticAlgebra.omega)
    (by rw [mul_neg, QuadraticAlgebra.omega_mul_omega_eq_add]; ext <;> simp)

private theorem brumerSinnott_iUnit_sq : (brumerSinnottIUnit (ℓ := ℓ)) ^ 2 = -1 := by
  apply Units.ext; change QuadraticAlgebra.omega ^ 2 = -1
  rw [QuadraticAlgebra.omega_pow_two_eq_add]; ext <;> simp

private theorem brumerSinnott_iUnit_pow_four : (brumerSinnottIUnit (ℓ := ℓ)) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, brumerSinnott_iUnit_sq]; simp

end GaussianPadicDvr

private def brumerSinnottZmodChar (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (u : Rˣ) (hu : u ^ n = 1) : Multiplicative (ZMod n) →* Rˣ where
  toFun g := u ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change u ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ : ZMod n).val) =
      u ^ (Multiplicative.toAdd g₁).val * u ^ (Multiplicative.toAdd g₂).val
    rw [← pow_add, ZMod.val_add]
    have hdiv := (Nat.div_add_mod ((Multiplicative.toAdd g₁).val +
      (Multiplicative.toAdd g₂).val) n).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hu, one_pow, one_mul]

/-- **Ground Realization on $G = \mathbb{Z}/4\mathbb{Z}$ over $\mathbb{Z}_{11}[i]$ and
$\mathbb{Z}_{11}$**: 0-hypothesis verification of $11 \nmid 2|G|$, exact splitting over the
unramified quadratic DVR $\mathcal{O}_{11} = \mathbb{Z}_{11}[i]$, odd/even projection of
`brumerSinnottHigherTheta`, and unconditional Fitting-ideal length and cardinality bounds. -/
theorem brumerSinnott_ground_zmod4_padic11 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ¬ (11 ∣ 2 * Fintype.card (Multiplicative (ZMod 4))) ∧
    IsUnit (2 : ℤ_[11]) ∧ IsUnit (Fintype.card (Multiplicative (ZMod 4)) : ℤ_[11]) ∧
    (let _ : IsDomain (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
     let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
     let _ : Finite (BrumerSinnottGaussian 11 ⧸
         IsLocalRing.maximalIdeal (BrumerSinnottGaussian 11)) :=
       (brumerSinnott_gaussian_unramified_and_finite (by norm_num : 11 % 4 = 3)).2
     Nat.card (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) = 4 ∧
     ∃ (ψ_pos ψ_neg ψ_triv ψ_quad : Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ)
       (b : (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) → BrumerSinnottGaussian 11)
       (h2 : IsUnit (2 : BrumerSinnottGaussian 11))
       (hG : IsUnit (Fintype.card (Multiplicative (ZMod 4)) : BrumerSinnottGaussian 11)),
       ψ_pos (Multiplicative.ofAdd (2 : ZMod 4)) = -1 ∧
       ψ_neg (Multiplicative.ofAdd (2 : ZMod 4)) = -1 ∧
       ψ_pos ≠ ψ_neg ∧
       ψ_triv (Multiplicative.ofAdd (2 : ZMod 4)) = 1 ∧
       ψ_quad (Multiplicative.ofAdd (2 : ZMod 4)) = 1 ∧
       b ψ_triv = 7 ∧ b ψ_quad = 5 ∧
       brumerSinnottCharAlgHom ψ_pos
           (brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b) = 11 ∧
       brumerSinnottCharAlgHom ψ_neg
           (brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b) = 11 ^ 2 ∧
       brumerSinnottCharAlgHom ψ_triv
           (brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b) = 0 ∧
       brumerSinnottCharAlgHom ψ_quad
           (brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b) = 0 ∧
       (let θ := brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b
        let H := MonoidAlgebra (BrumerSinnottGaussian 11) (Multiplicative (ZMod 4)) ⧸
          Ideal.span {θ}
        let ρ := brumerSinnottRepOfGroupRingModule (Multiplicative (ZMod 4))
          (BrumerSinnottGaussian 11) H
        Finite (charIsotypicSubmodule ρ ψ_pos) ∧
        Finite (charIsotypicSubmodule ρ ψ_neg) ∧
        Module.length (BrumerSinnottGaussian 11) (charIsotypicSubmodule ρ ψ_pos) ≤ 1 ∧
        Module.length (BrumerSinnottGaussian 11) (charIsotypicSubmodule ρ ψ_neg) ≤ 2)) ∧
    (∃ (ψ_odd : Multiplicative (ZMod 2) →* ℤ_[11]ˣ)
      (h2 : IsUnit (2 : ℤ_[11]))
      (hG : IsUnit (Fintype.card (Multiplicative (ZMod 2)) : ℤ_[11])),
      ψ_odd (Multiplicative.ofAdd (1 : ZMod 2)) = -1 ∧
      let θ := brumerSinnottHigherTheta (Multiplicative.ofAdd (1 : ZMod 2)) h2 hG
        (fun _ ↦ (11 : ℤ_[11]))
      let H := MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2)) ⧸ Ideal.span {θ}
      let ρ := brumerSinnottRepOfGroupRingModule (Multiplicative (ZMod 2)) ℤ_[11] H
      brumerSinnottCharAlgHom ψ_odd θ = 11 ∧
      brumerSinnottCharAlgHom (1 : Multiplicative (ZMod 2) →* ℤ_[11]ˣ) θ = 0 ∧
      Finite (charIsotypicSubmodule ρ ψ_odd) ∧
      Module.length ℤ_[11] (charIsotypicSubmodule ρ ψ_odd) ≤ 1 ∧
      Nat.card (charIsotypicSubmodule ρ ψ_odd) ∣ 11) := by
  classical
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcard4 : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 4]
  have hnd4 : ¬ (11 ∣ 2 * Fintype.card (Multiplicative (ZMod 4))) := by
    rw [hcard4]; norm_num
  obtain ⟨h2Z, hGZ⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd
    (G := Multiplicative (ZMod 4)) (𝒪 := ℤ_[11]) hnd4
  refine ⟨hnd4, h2Z, hGZ, ?_, ?_⟩
  · have h11mod : (11 : ℕ) % 4 = 3 := by norm_num
    let _ : IsDomain (BrumerSinnottGaussian 11) := brumerSinnott_gaussian_isDomain h11mod
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr h11mod
    let _ : Finite (BrumerSinnottGaussian 11 ⧸
        IsLocalRing.maximalIdeal (BrumerSinnottGaussian 11)) :=
      (brumerSinnott_gaussian_unramified_and_finite h11mod).2
    obtain ⟨h2O, hGO⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd
      (G := Multiplicative (ZMod 4)) (𝒪 := BrumerSinnottGaussian 11) hnd4
    let i11 : (BrumerSinnottGaussian 11)ˣ := brumerSinnottIUnit
    let ψ_pos := brumerSinnottZmodChar 4 i11 brumerSinnott_iUnit_pow_four
    let ψ_neg := brumerSinnottZmodChar 4 (-i11) (by
      rw [neg_pow, Even.neg_one_pow ⟨2, rfl⟩, one_mul]; exact brumerSinnott_iUnit_pow_four)
    let ψ_triv := brumerSinnottZmodChar 4 (1 : (BrumerSinnottGaussian 11)ˣ) (one_pow 4)
    let ψ_quad := brumerSinnottZmodChar 4 (-1 : (BrumerSinnottGaussian 11)ˣ)
      (by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, neg_one_sq, one_pow])
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    have hv2 : (2 : ZMod 4).val = 2 := rfl
    have hpos_odd : ψ_pos (Multiplicative.ofAdd (2 : ZMod 4)) = -1 := by
      change i11 ^ (2 : ZMod 4).val = -1; rw [hv2]; exact brumerSinnott_iUnit_sq
    have hneg_odd : ψ_neg (Multiplicative.ofAdd (2 : ZMod 4)) = -1 := by
      change (-i11) ^ (2 : ZMod 4).val = -1; rw [hv2, neg_sq]; exact brumerSinnott_iUnit_sq
    have htriv_even : ψ_triv (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
      change (1 : (BrumerSinnottGaussian 11)ˣ) ^ (2 : ZMod 4).val = 1; rw [hv2, one_pow]
    have hquad_even : ψ_quad (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
      change (-1 : (BrumerSinnottGaussian 11)ˣ) ^ (2 : ZMod 4).val = 1; rw [hv2, neg_one_sq]
    let f : Fin 4 → (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ)
      | 0 => ψ_pos
      | 1 => ψ_neg
      | 2 => ψ_triv
      | 3 => ψ_quad
    let red : (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) → ZMod 11 × ZMod 11 :=
      fun χ ↦ (PadicInt.toZMod (χ (Multiplicative.ofAdd (1 : ZMod 4))).1.re,
        PadicInt.toZMod (χ (Multiplicative.ofAdd (1 : ZMod 4))).1.im)
    have hred_f : ∀ k : Fin 4, red (f k) =
        match k with | 0 => (0, 1) | 1 => (0, -1) | 2 => (1, 0) | 3 => (-1, 0) := by
      intro k
      fin_cases k
      · change (PadicInt.toZMod (i11 ^ (1 : ZMod 4).val).1.re,
          PadicInt.toZMod (i11 ^ (1 : ZMod 4).val).1.im) = (0, 1)
        rw [hv1, pow_one]; simp [i11, brumerSinnottIUnit, QuadraticAlgebra.omega]
      · change (PadicInt.toZMod ((-i11) ^ (1 : ZMod 4).val).1.re,
          PadicInt.toZMod ((-i11) ^ (1 : ZMod 4).val).1.im) = (0, -1)
        rw [hv1, pow_one]; simp [i11, brumerSinnottIUnit, QuadraticAlgebra.omega]
      · change (PadicInt.toZMod ((1 : (BrumerSinnottGaussian 11)ˣ) ^ (1 : ZMod 4).val).1.re,
          PadicInt.toZMod ((1 : (BrumerSinnottGaussian 11)ˣ) ^ (1 : ZMod 4).val).1.im) = (1, 0)
        rw [hv1, pow_one]; change (PadicInt.toZMod (1 : ℤ_[11]), PadicInt.toZMod (0 : ℤ_[11])) = _
        simp
      · change (PadicInt.toZMod ((-1 : (BrumerSinnottGaussian 11)ˣ) ^ (1 : ZMod 4).val).1.re,
          PadicInt.toZMod ((-1 : (BrumerSinnottGaussian 11)ˣ) ^ (1 : ZMod 4).val).1.im) = (-1, 0)
        rw [hv1, pow_one]; change (PadicInt.toZMod (-1 : ℤ_[11]), PadicInt.toZMod (-0 : ℤ_[11])) = _
        simp
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have h := congrArg red hab
      rw [hred_f a, hred_f b] at h
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    have hne : ∀ {a b : Fin 4}, a ≠ b → f a ≠ f b := fun hab heq ↦ hab (hf_inj heq)
    have hcard_eq : Nat.card (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) = 4 := by
      obtain ⟨hfin, hle⟩ := finite_and_natCard_monoidHom_units_le
        (Q := Multiplicative (ZMod 4)) (𝒪 := BrumerSinnottGaussian 11)
      let _ : Finite (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) := hfin
      rw [hcard4] at hle
      have hge : 4 ≤ Nat.card (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) := by
        simpa using Nat.card_le_card_of_injective f hf_inj
      omega
    let b : (Multiplicative (ZMod 4) →* (BrumerSinnottGaussian 11)ˣ) → BrumerSinnottGaussian 11 :=
      fun χ ↦ if χ = ψ_pos then 11 else if χ = ψ_neg then 11 ^ 2 else if χ = ψ_triv then 7 else 5
    have hb_pos : b ψ_pos = 11 := by simp [b]
    have hb_neg : b ψ_neg = 11 ^ 2 := by
      simp [b, show ψ_neg ≠ ψ_pos from hne (a := 1) (b := 0) (by decide)]
    have hb_triv : b ψ_triv = 7 := by
      simp [b, show ψ_triv ≠ ψ_pos from hne (a := 2) (b := 0) (by decide),
        show ψ_triv ≠ ψ_neg from hne (a := 2) (b := 1) (by decide)]
    have hb_quad : b ψ_quad = 5 := by
      simp [b, show ψ_quad ≠ ψ_pos from hne (a := 3) (b := 0) (by decide),
        show ψ_quad ≠ ψ_neg from hne (a := 3) (b := 1) (by decide),
        show ψ_quad ≠ ψ_triv from hne (a := 3) (b := 2) (by decide)]
    refine ⟨hcard_eq, ψ_pos, ψ_neg, ψ_triv, ψ_quad, b, h2O, hGO,
      hpos_odd, hneg_odd, hne (a := 0) (b := 1) (by decide), htriv_even, hquad_even, hb_triv,
      hb_quad, ?_, ?_, ?_, ?_, ?_⟩
    · rw [brumerSinnott_charAlgHom_higherTheta_odd h2O hGO b hpos_odd, hb_pos]
    · rw [brumerSinnott_charAlgHom_higherTheta_odd h2O hGO b hneg_odd, hb_neg]
    · exact brumerSinnott_charAlgHom_higherTheta_even h2O hGO b htriv_even
    · exact brumerSinnott_charAlgHom_higherTheta_even h2O hGO b hquad_even
    · dsimp only
      let R := MonoidAlgebra (BrumerSinnottGaussian 11) (Multiplicative (ZMod 4))
      let θ : R := brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2O hGO b
      let H := R ⧸ Ideal.span {θ}
      have hθ_mem : θ ∈ TauCeti.fittingIdeal R H 0 := by
        rw [TauCeti.fittingIdeal_quotient_zero]; exact Ideal.mem_span_singleton_self θ
      have h11_ne0 : (11 : BrumerSinnottGaussian 11) ≠ 0 :=
        fun h0 ↦ PadicInt.irreducible_p.ne_zero (congrArg QuadraticAlgebra.re h0)
      have hmax11 : Ideal.span {(11 : BrumerSinnottGaussian 11)} =
          IsLocalRing.maximalIdeal (BrumerSinnottGaussian 11) := by
        simpa using (brumerSinnott_gaussian_unramified_and_finite h11mod).1
      have hlen_pos := (brumerSinnott_equivariant_fitting_to_odd_char (H := H)
        h2O hGO hθ_mem hpos_odd).2.2.1
      have hlen_neg := (brumerSinnott_equivariant_fitting_to_odd_char (H := H)
        h2O hGO hθ_mem hneg_odd).2.2.1
      rw [hb_pos, hmax11, dvr_length_quot_maximalIdeal] at hlen_pos
      rw [hb_neg, ← Ideal.span_singleton_pow, hmax11,
        dvr_length_quot_maximalIdeal_pow (BrumerSinnottGaussian 11) (BrumerSinnottGaussian 11) 2,
        dvr_length_quot_maximalIdeal, mul_one] at hlen_neg
      exact ⟨(brumerSinnott_equivariant_fitting_odd_char_finite_card (H := H)
          h2O hGO hθ_mem hpos_odd (by rw [hb_pos]; exact h11_ne0)).1,
        (brumerSinnott_equivariant_fitting_odd_char_finite_card (H := H)
          h2O hGO hθ_mem hneg_odd (by rw [hb_neg]; exact pow_ne_zero 2 h11_ne0)).1,
        hlen_pos, hlen_neg⟩
  · have hnd2 : ¬ (11 ∣ 2 * Fintype.card (Multiplicative (ZMod 2))) := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]; norm_num
    obtain ⟨h2_11, hG_11⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd
      (G := Multiplicative (ZMod 2)) (𝒪 := ℤ_[11]) hnd2
    let ψ_odd := brumerSinnottZmodChar 2 (-1 : ℤ_[11]ˣ) neg_one_sq
    have hψ_odd : ψ_odd (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
      change (-1 : ℤ_[11]ˣ) ^ (1 : ZMod 2).val = -1
      rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    refine ⟨ψ_odd, h2_11, hG_11, hψ_odd, ?_⟩
    dsimp only
    let R := MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2))
    let θ : R := brumerSinnottHigherTheta (Multiplicative.ofAdd (1 : ZMod 2)) h2_11 hG_11
      (fun _ ↦ (11 : ℤ_[11]))
    let H := R ⧸ Ideal.span {θ}
    have hθ_mem : θ ∈ TauCeti.fittingIdeal R H 0 := by
      rw [TauCeti.fittingIdeal_quotient_zero]; exact Ideal.mem_span_singleton_self θ
    have hmax11 : Ideal.span {(11 : ℤ_[11])} = IsLocalRing.maximalIdeal ℤ_[11] :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer (11 : ℤ_[11])).mp
        PadicInt.irreducible_p).symm
    have hres_equiv : (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) ≃+* ZMod 11 :=
      (Ideal.quotEquivOfEq (hmax11.trans PadicInt.ker_toZMod.symm)).trans
        (RingHom.quotientKerEquivOfSurjective
          (fun y : ZMod 11 ↦ ⟨(y.val : ℤ_[11]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩))
    have _ : Finite (ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) := by
      rw [← hmax11]; exact Finite.of_equiv (ZMod 11) hres_equiv.symm.toEquiv
    obtain ⟨hfin, _, hdvd, _⟩ := brumerSinnott_equivariant_fitting_odd_char_finite_card (H := H)
      h2_11 hG_11 hθ_mem hψ_odd PadicInt.irreducible_p.ne_zero
    have hlen := (brumerSinnott_equivariant_fitting_to_odd_char (H := H)
      h2_11 hG_11 hθ_mem hψ_odd).2.2.1
    rw [hmax11, dvr_length_quot_maximalIdeal] at hlen
    rw [Nat.card_congr hres_equiv.toEquiv, Nat.card_zmod] at hdvd
    exact ⟨brumerSinnott_charAlgHom_higherTheta_odd h2_11 hG_11 _ hψ_odd,
      brumerSinnott_charAlgHom_higherTheta_even h2_11 hG_11 _ rfl, hfin, hlen, hdvd⟩

/-- **Sharpness 1 (Even-Character Vanishing)**: even characters ALWAYS map
`brumerSinnottHigherTheta` to `0`, even when $b(\psi) = 1 \in \mathcal{O}^\times$ is a unit,
witnessed concretely on $G = \mathbb{Z}/4\mathbb{Z}$ over $\mathbb{Z}_{11}$. -/
theorem brumerSinnott_sharpness_even_vanishing :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (h2 : IsUnit (2 : ℤ_[11]))
      (hG : IsUnit (Fintype.card (Multiplicative (ZMod 4)) : ℤ_[11])),
      let b : (Multiplicative (ZMod 4) →* ℤ_[11]ˣ) → ℤ_[11] := fun _ ↦ 1
      let θ := brumerSinnottHigherTheta (Multiplicative.ofAdd (2 : ZMod 4)) h2 hG b
      b 1 = 1 ∧
      brumerSinnottCharAlgHom (1 : Multiplicative (ZMod 4) →* ℤ_[11]ˣ) θ = 0 ∧
      brumerSinnottCharAlgHom (1 : Multiplicative (ZMod 4) →* ℤ_[11]ˣ) θ ≠ b 1 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨h2, hG⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (ℓ := 11)
    (G := Multiplicative (ZMod 4)) (𝒪 := ℤ_[11])
    (by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 4]; norm_num)
  refine ⟨h2, hG, rfl, brumerSinnott_charAlgHom_higherTheta_even h2 hG _ rfl, ?_⟩
  rw [brumerSinnott_charAlgHom_higherTheta_even h2 hG _ rfl]; exact zero_ne_one

private theorem brumerSinnott_no_idempotent_of_prime_dvd_card {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {G : Type*} [CommGroup G] [Fintype G] (hdvd : ℓ ∣ Fintype.card G) :
    ¬ IsUnit (Fintype.card G : ℤ_[ℓ]) ∧
      ¬ ∃ e : MonoidAlgebra ℤ_[ℓ] G,
        (∀ g : G, MonoidAlgebra.single g (1 : ℤ_[ℓ]) * e = e) ∧
        brumerSinnottCharAlgHom (1 : G →* ℤ_[ℓ]ˣ) e = 1 := by
  have hnot_unit : ¬ IsUnit (Fintype.card G : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact fun hcop ↦ hℓ.out.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd))
  refine ⟨hnot_unit, fun ⟨e, hfix, haug⟩ ↦ ?_⟩
  have hcoeff_eq : ∀ g : G, e.coeff g = e.coeff 1 := fun g ↦ by
    have hg := congrArg (fun x : MonoidAlgebra ℤ_[ℓ] G ↦ x.coeff g) (hfix g)
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel] at hg; exact hg.symm
  have he_eq : e = ∑ g : G, MonoidAlgebra.single g (e.coeff 1) := by
    ext g; rw [brumerSinnott_coeff_sum_single, hcoeff_eq g]
  have haug_eval : brumerSinnottCharAlgHom (1 : G →* ℤ_[ℓ]ˣ) e =
      (Fintype.card G : ℤ_[ℓ]) * e.coeff 1 := by
    conv_lhs => rw [he_eq]
    rw [map_sum]
    trans ∑ _g : G, e.coeff 1
    · exact Finset.sum_congr rfl fun g _ ↦ by
        rw [brumerSinnott_charAlgHom_single, MonoidHom.one_apply, Units.val_one, mul_one]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [haug_eval] at haug
  exact hnot_unit (IsUnit.of_mul_eq_one (e.coeff 1) haug)

/-- **Sharpness 2 ($\ell \mid |G|$ Destroys Group-Ring Idempotents)**:
for every prime $\ell$ and finite abelian group $G$ with $\ell \mid |G|$, $(|G| : \mathbb{Z}_\ell)$
is NOT a unit and there exists **NO** element $e \in \mathbb{Z}_\ell[G]$ fixed by left
multiplication by $G$ with augmentation $\mathbf{1}_{\mathrm{alg}}(e) = 1$; instantiated concretely
at $(\ell = 2, G = \mathbb{Z}/4\mathbb{Z})$ and $(\ell = 11, G = \mathbb{Z}/11\mathbb{Z})$. -/
theorem brumerSinnott_sharpness_prime_dvd_order_no_idempotent :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    (∀ {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [CommGroup G] [Fintype G],
      ℓ ∣ Fintype.card G →
      ¬ IsUnit (Fintype.card G : ℤ_[ℓ]) ∧
      ¬ ∃ e : MonoidAlgebra ℤ_[ℓ] G,
        (∀ g : G, MonoidAlgebra.single g (1 : ℤ_[ℓ]) * e = e) ∧
        brumerSinnottCharAlgHom (1 : G →* ℤ_[ℓ]ˣ) e = 1) ∧
    (¬ ∃ e : MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 4)),
      (∀ g : Multiplicative (ZMod 4), MonoidAlgebra.single g (1 : ℤ_[2]) * e = e) ∧
      brumerSinnottCharAlgHom (1 : Multiplicative (ZMod 4) →* ℤ_[2]ˣ) e = 1) ∧
    (¬ ∃ e : MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 11)),
      (∀ g : Multiplicative (ZMod 11), MonoidAlgebra.single g (1 : ℤ_[11]) * e = e) ∧
      brumerSinnottCharAlgHom (1 : Multiplicative (ZMod 11) →* ℤ_[11]ˣ) e = 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨fun hdvd ↦ brumerSinnott_no_idempotent_of_prime_dvd_card hdvd,
    (brumerSinnott_no_idempotent_of_prime_dvd_card (ℓ := 2) (G := Multiplicative (ZMod 4))
      (by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 4]; norm_num)).2,
    (brumerSinnott_no_idempotent_of_prime_dvd_card (ℓ := 11) (G := Multiplicative (ZMod 11))
      (by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 11])).2⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
