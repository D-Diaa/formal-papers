/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelUpperHalf
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-Valued Regular-Weight $(2m + 2, 3)$ Genus-2 Siegel Modular Forms

This module develops the algebraic representation theory of the automorphy factor
$\rho_{2m + 2, 3} = \mathrm{Sym}^{2m - 1}(\mathbb{C}^2) \otimes \det^3$ ($m \ge 1$), the
vector-valued Siegel slash action and central parity obstruction, the regular Hodge--Tate spectrum,
the Tsushima--Wakatsuki polynomial dimension envelope, and finite free integral `q`-expansion
lattices for genus-$2$ Siegel modular forms of regular weight $(2m + 2, 3)$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `symPowMat`: explicit binomial matrix of the $d$-th symmetric power $\mathrm{Sym}^d(g)$ on
  homogeneous degree-$d$ binary polynomials over any commutative ring `R`.
* `SymPowVec`, `symPowOddMat`, `symPowDetMat`, `symPowDetRepRing`, `symPowDetRep`, `symPowDetHom`:
  $(2m)$-dimensional carrier $\mathrm{Fin}(2m) \to \mathbb{C}$ and algebraic automorphy
  representation $\rho_{2m + 2, 3} = \mathrm{Sym}^{2m - 1} \otimes \det^3$ on $\mathrm{GL}_2$.
* `siegelVecSlash`, `IsVecSiegelTransform`: vector-valued Siegel slash action
  $(F \mid_{\rho_m} \gamma)(Z) = \rho_{2m + 2, 3}(C Z + D)^{-1} F(\gamma \cdot Z)$ and
  transformation law with character $\chi$.
* `siegelBorelLevelIndex`, `tsushimaWeylPoly`, `tsushimaDimBound`: exact Borel congruence index
  formula, Tsushima Weyl-volume polynomial, and Tsushima--Wakatsuki polynomial upper envelope.
* `VecWeightQExp`, `IsCuspidalVecQExp`, `halfIntSym2PosBox`, `vecQExpTrunc`: vector-valued formal
  genus-$2$ `q`-expansion module $R^{2m}\llbracket \Lambda_2^+ \rrbracket$, cuspidality, and
  finite-box truncation map.

## Main results

* `symPowMat_mul`, `symPowDetRep_mul`, `symPowDetRep_neg_one`: full multiplicativity of
  $\mathrm{Sym}^{2m - 1} \otimes \det^3$ and exact central parity
  $\rho_{2m + 2, 3}(-I_2) = -\mathrm{id}$.
* `siegelVecSlash_one`, `siegelVecSlash_mul`, `siegelVecSlash_neg_one`: right group action
  (cocycle) law and central sign flip for the vector-valued Siegel slash operator.
* `central_parity_of_ne_zero`, `vecSiegel_eq_zero_of_even_character`,
  `vecSiegel_odd_nebentypus_parity`, `vecSiegel_eq_zero_of_det_nebentypus`: odd nebentypus parity
  necessity ($\psi(-1) = -1$) and sharp vanishing obstructions for even characters and determinant
  characters on $\Gamma_0^{(2)}(N)$.
* `regularWeight_hodgeTate_spectrum`, `tsushimaDimBound_le_poly`,
  `vecQExp_finiteDimensional_of_trunc_inj`, `vecQExp_lattice_finite_free_of_trunc_inj`:
  regular Hodge--Tate profile $(0, 1, 2m + 1, 2m + 2)$, Tsushima envelope
  $\le 4 (N (2m + 1))^6$, and finite free integral `q`-expansion lattices.
* Ground matrix realizations at $m = 1$ (weight $(4, 3)$, $\dim = 2$), $m = 2$ (weight $(6, 3)$,
  $\dim = 4$), and $m = 4$ (weight $(10, 3)$, $\dim = 8$), plus parity sharpness contrasts.

## References

* R. Tsushima, *An explicit dimension formula for the spaces of generalized automorphic forms
  with respect to $\mathrm{Sp}(2, \mathbb{Z})$*, Proc. Japan Acad. Ser. A **59** (1983), 139--142.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009.
-/

public section

open Finset Matrix
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symmetric-Power Matrix Representation on Binary Homogeneous Polynomials -/

section SymmetricPowerAlgebra

/-- Explicit $(d + 1) \times (d + 1)$ matrix of the $d$-th symmetric power representation
$\mathrm{Sym}^d(g)$ acting on coefficients $(c_0, \dots, c_d)$ of
$\sum_{k = 0}^d c_k X^{d - k} Y^k$ via $(g \cdot P)(X, Y) = P((X, Y) \cdot g)$. -/
@[expose] def symPowMat {R : Type*} [CommRing R] (d : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    ∑ r ∈ Finset.range (d - j.1 + 1),
      ∑ s ∈ Finset.range (j.1 + 1),
        if r + s = i.1 then
          ((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
            g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s
        else 0

private noncomputable def binMonom (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma binMonom_inj {a b a' b' : ℕ} (h : binMonom a b = binMonom a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  simp only [binMonom, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private noncomputable def homogPoly {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) : MvPolynomial (Fin 2) R :=
  ∑ k : Fin (d + 1),
    MvPolynomial.C (c k) * (MvPolynomial.X 0 ^ (d - k.1) * MvPolynomial.X 1 ^ k.1)

private lemma coeff_homogPoly {R : Type*} [CommRing R] (d : ℕ)
    (c : Fin (d + 1) → R) (j : Fin (d + 1)) :
    (homogPoly d c).coeff (binMonom (d - j.1) j.1) = c j := by
  unfold homogPoly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    simp only [binMonom, ↓reduceIte, mul_one]
  · intro k _ hkj
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    have hne : binMonom (d - k.1) k.1 ≠ binMonom (d - j.1) j.1 := fun heq ↦
      hkj (Fin.ext (binMonom_inj heq).2)
    change c k * (if binMonom (d - k.1) k.1 = binMonom (d - j.1) j.1 then (1 : R) else 0) = 0
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma homogPoly_injective {R : Type*} [CommRing R] (d : ℕ) :
    Function.Injective (homogPoly (R := R) d) := by
  intro c₁ c₂ h
  funext j
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (binMonom (d - j.1) j.1)) h
  rwa [coeff_homogPoly, coeff_homogPoly] at hc

private noncomputable def subAlgHom {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    ![MvPolynomial.C (g 0 0) * MvPolynomial.X 0 + MvPolynomial.C (g 1 0) * MvPolynomial.X 1,
      MvPolynomial.C (g 0 1) * MvPolynomial.X 0 + MvPolynomial.C (g 1 1) * MvPolynomial.X 1]

private lemma subAlgHom_C {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (r : R) :
    subAlgHom g (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

private lemma subAlgHom_X_zero {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    subAlgHom g (MvPolynomial.X 0) =
      MvPolynomial.C (g 0 0) * MvPolynomial.X 0 + MvPolynomial.C (g 1 0) * MvPolynomial.X 1 := by
  simp [subAlgHom]

private lemma subAlgHom_X_one {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    subAlgHom g (MvPolynomial.X 1) =
      MvPolynomial.C (g 0 1) * MvPolynomial.X 0 + MvPolynomial.C (g 1 1) * MvPolynomial.X 1 := by
  simp [subAlgHom]

private lemma subAlgHom_one {R : Type*} [CommRing R] :
    subAlgHom (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change subAlgHom 1 (MvPolynomial.X 0) = MvPolynomial.X 0
    simp [subAlgHom_X_zero]
  · change subAlgHom 1 (MvPolynomial.X 1) = MvPolynomial.X 1
    simp [subAlgHom_X_one]

private lemma subAlgHom_mul {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    subAlgHom (g₁ * g₂) = (subAlgHom g₁).comp (subAlgHom g₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change subAlgHom (g₁ * g₂) (MvPolynomial.X 0) =
      subAlgHom g₁ (subAlgHom g₂ (MvPolynomial.X 0))
    rw [subAlgHom_X_zero, subAlgHom_X_zero, map_add, map_mul, map_mul, subAlgHom_C, subAlgHom_C,
      subAlgHom_X_zero, subAlgHom_X_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, map_add, map_mul]
    ring
  · change subAlgHom (g₁ * g₂) (MvPolynomial.X 1) =
      subAlgHom g₁ (subAlgHom g₂ (MvPolynomial.X 1))
    rw [subAlgHom_X_one, subAlgHom_X_one, map_add, map_mul, map_mul, subAlgHom_C, subAlgHom_C,
      subAlgHom_X_zero, subAlgHom_X_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, map_add, map_mul]
    ring

private lemma subAlgHom_basis {R : Type*} [CommRing R] (d : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (j : Fin (d + 1)) :
    subAlgHom g (MvPolynomial.X 0 ^ (d - j.1) * MvPolynomial.X 1 ^ j.1) =
      ∑ i : Fin (d + 1),
        MvPolynomial.C (symPowMat d g i j) *
          (MvPolynomial.X 0 ^ (d - i.1) * MvPolynomial.X 1 ^ i.1) := by
  rw [map_mul, map_pow, map_pow, subAlgHom_X_zero, subAlgHom_X_one]
  rw [add_comm (MvPolynomial.C (g 0 0) * MvPolynomial.X 0),
    add_comm (MvPolynomial.C (g 0 1) * MvPolynomial.X 0)]
  rw [add_pow, add_pow, Finset.sum_mul]
  have hexp :
      (∑ r ∈ Finset.range (d - j.1 + 1),
          (MvPolynomial.C (g 1 0) * MvPolynomial.X 1) ^ r *
            (MvPolynomial.C (g 0 0) * MvPolynomial.X 0) ^ (d - j.1 - r) *
            ((d - j.1).choose r : MvPolynomial (Fin 2) R) *
          ∑ s ∈ Finset.range (j.1 + 1),
            (MvPolynomial.C (g 1 1) * MvPolynomial.X 1) ^ s *
              (MvPolynomial.C (g 0 1) * MvPolynomial.X 0) ^ (j.1 - s) *
              (j.1.choose s : MvPolynomial (Fin 2) R)) =
      ∑ r ∈ Finset.range (d - j.1 + 1), ∑ s ∈ Finset.range (j.1 + 1),
        MvPolynomial.C
          (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
            g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
          (MvPolynomial.X 0 ^ (d - (r + s)) * MvPolynomial.X 1 ^ (r + s)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrle : r ≤ d - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsle : s ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow0 : d - j.1 - r + (j.1 - s) = d - (r + s) := by omega
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
      ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_eq_natCast,
      ← MvPolynomial.C_eq_natCast]
    calc (MvPolynomial.C (σ := Fin 2) (g 1 0 ^ r) * MvPolynomial.X (1 : Fin 2) ^ r *
          (MvPolynomial.C (g 0 0 ^ (d - j.1 - r)) * MvPolynomial.X (0 : Fin 2) ^ (d - j.1 - r)) *
          MvPolynomial.C (((d - j.1).choose r : ℕ) : R) *
          (MvPolynomial.C (g 1 1 ^ s) * MvPolynomial.X (1 : Fin 2) ^ s *
            (MvPolynomial.C (g 0 1 ^ (j.1 - s)) * MvPolynomial.X (0 : Fin 2) ^ (j.1 - s)) *
            MvPolynomial.C ((j.1.choose s : ℕ) : R)))
        = (MvPolynomial.C (σ := Fin 2) (((d - j.1).choose r : ℕ) : R) *
            MvPolynomial.C ((j.1.choose s : ℕ) : R) *
            MvPolynomial.C (g 0 0 ^ (d - j.1 - r)) * MvPolynomial.C (g 1 0 ^ r) *
            MvPolynomial.C (g 0 1 ^ (j.1 - s)) * MvPolynomial.C (g 1 1 ^ s)) *
          ((MvPolynomial.X (0 : Fin 2) ^ (d - j.1 - r) * MvPolynomial.X (0 : Fin 2) ^ (j.1 - s)) *
            (MvPolynomial.X (1 : Fin 2) ^ r * MvPolynomial.X (1 : Fin 2) ^ s)) := by ring
      _ = MvPolynomial.C (σ := Fin 2)
            (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
              g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
            (MvPolynomial.X (0 : Fin 2) ^ (d - (r + s)) * MvPolynomial.X (1 : Fin 2) ^ (r + s)) :=
        by
          rw [← pow_add, ← pow_add, hpow0]
          simp only [← MvPolynomial.C_mul, Nat.cast_mul]
  have hrhs :
      (∑ i : Fin (d + 1),
          MvPolynomial.C (σ := Fin 2) (symPowMat d g i j) *
            (MvPolynomial.X (0 : Fin 2) ^ (d - i.1) * MvPolynomial.X (1 : Fin 2) ^ i.1)) =
      ∑ r ∈ Finset.range (d - j.1 + 1), ∑ s ∈ Finset.range (j.1 + 1),
        ∑ i : Fin (d + 1),
          (if r + s = i.1 then
            MvPolynomial.C (σ := Fin 2)
              (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
                g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
              (MvPolynomial.X (0 : Fin 2) ^ (d - i.1) * MvPolynomial.X (1 : Fin 2) ^ i.1)
          else 0) := by
    trans (∑ i : Fin (d + 1), ∑ r ∈ Finset.range (d - j.1 + 1),
        ∑ s ∈ Finset.range (j.1 + 1),
      if r + s = i.1 then
        MvPolynomial.C (σ := Fin 2)
          (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
            g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
          (MvPolynomial.X (0 : Fin 2) ^ (d - i.1) * MvPolynomial.X (1 : Fin 2) ^ i.1)
      else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [symPowMat, Matrix.of_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
  have hmid :
      (∑ r ∈ Finset.range (d - j.1 + 1), ∑ s ∈ Finset.range (j.1 + 1),
          MvPolynomial.C (σ := Fin 2)
            (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
              g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
            (MvPolynomial.X (0 : Fin 2) ^ (d - (r + s)) *
              MvPolynomial.X (1 : Fin 2) ^ (r + s))) =
      ∑ r ∈ Finset.range (d - j.1 + 1), ∑ s ∈ Finset.range (j.1 + 1),
        ∑ i : Fin (d + 1),
          (if r + s = i.1 then
            MvPolynomial.C (σ := Fin 2)
              (((Nat.choose (d - j.1) r * Nat.choose j.1 s : ℕ) : R) *
                g 0 0 ^ (d - j.1 - r) * g 1 0 ^ r * g 0 1 ^ (j.1 - s) * g 1 1 ^ s) *
              (MvPolynomial.X (0 : Fin 2) ^ (d - i.1) * MvPolynomial.X (1 : Fin 2) ^ i.1)
          else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have hrle : r ≤ d - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsle : s ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let i₀ : Fin (d + 1) := ⟨r + s, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      have hne : r + s ≠ i.1 := fun heq ↦ hi (Fin.ext heq.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  exact (hexp.trans hmid).trans hrhs.symm

private lemma subAlgHom_homogPoly {R : Type*} [CommRing R] (d : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (c : Fin (d + 1) → R) :
    subAlgHom g (homogPoly d c) = homogPoly d (symPowMat d g *ᵥ c) := by
  unfold homogPoly
  rw [map_sum]
  calc ∑ j : Fin (d + 1),
        subAlgHom g
          (MvPolynomial.C (c j) * (MvPolynomial.X 0 ^ (d - j.1) * MvPolynomial.X 1 ^ j.1))
      = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1),
          MvPolynomial.C (symPowMat d g i j * c j) *
            (MvPolynomial.X 0 ^ (d - i.1) * MvPolynomial.X 1 ^ i.1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, subAlgHom_C, subAlgHom_basis, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← MvPolynomial.C_mul, mul_comm (c j)]
    _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          MvPolynomial.C (symPowMat d g i j * c j) *
            (MvPolynomial.X 0 ^ (d - i.1) * MvPolynomial.X 1 ^ i.1) := Finset.sum_comm
    _ = ∑ i : Fin (d + 1),
          MvPolynomial.C ((symPowMat d g *ᵥ c) i) *
            (MvPolynomial.X 0 ^ (d - i.1) * MvPolynomial.X 1 ^ i.1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]

/-- The $d$-th symmetric power of the $2 \times 2$ identity matrix is the $(d + 1) \times (d + 1)$
identity matrix. -/
@[simp]
theorem symPowMat_one {R : Type*} [CommRing R] (d : ℕ) :
    symPowMat d (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply homogPoly_injective d
  rw [← subAlgHom_homogPoly, subAlgHom_one, AlgHom.id_apply, Matrix.one_mulVec]

/-- **Multiplicativity of the symmetric-power representation**:
$\mathrm{Sym}^d(g_1 g_2) = \mathrm{Sym}^d(g_1) \mathrm{Sym}^d(g_2)$ over any commutative ring `R`.
-/
theorem symPowMat_mul {R : Type*} [CommRing R] (d : ℕ)
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    symPowMat d (g₁ * g₂) = symPowMat d g₁ * symPowMat d g₂ := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply homogPoly_injective d
  rw [← subAlgHom_homogPoly, subAlgHom_mul, AlgHom.comp_apply,
    subAlgHom_homogPoly, subAlgHom_homogPoly, Matrix.mulVec_mulVec]

/-- Scaling homogeneity: $\mathrm{Sym}^d(c \cdot I_2) = c^d \cdot I_{d + 1}$. -/
theorem symPowMat_smul_one {R : Type*} [CommRing R] (d : ℕ) (c : R) :
    symPowMat d (c • (1 : Matrix (Fin 2) (Fin 2) R)) = c ^ d • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply homogPoly_injective d
  rw [← subAlgHom_homogPoly]
  have hsub : subAlgHom (c • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X 0) =
      MvPolynomial.C c * MvPolynomial.X 0 ∧
      subAlgHom (c • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X 1) =
        MvPolynomial.C c * MvPolynomial.X 1 := by
    constructor
    · simp [subAlgHom_X_zero]
    · simp [subAlgHom_X_one]
  unfold homogPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, hsub.1, hsub.2, subAlgHom_C, mul_pow, mul_pow]
  have hkd : d - k.1 + k.1 = d := Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  have hcd : MvPolynomial.C (σ := Fin 2) c ^ (d - k.1) * MvPolynomial.C (σ := Fin 2) c ^ k.1 =
      MvPolynomial.C (c ^ d) := by
    rw [← pow_add, hkd, ← MvPolynomial.C_pow]
  linear_combination
    (MvPolynomial.C (σ := Fin 2) (Pi.single (M := fun _ : Fin (d + 1) ↦ R) j 1 k) *
      MvPolynomial.X (0 : Fin 2) ^ (d - k.1) * MvPolynomial.X (1 : Fin 2) ^ k.1) * hcd

/-- Central negation law for arbitrary degree: $\mathrm{Sym}^d(-I_2) = (-1)^d \cdot I_{d + 1}$. -/
theorem symPowMat_neg_one {R : Type*} [CommRing R] (d : ℕ) :
    symPowMat d (-(1 : Matrix (Fin 2) (Fin 2) R)) = (-1 : R) ^ d • 1 := by
  rw [show -(1 : Matrix (Fin 2) (Fin 2) R) = (-1 : R) • 1 by simp]
  exact symPowMat_smul_one d (-1 : R)

/-- Sharp parity contrast: for even degree $2 m$, $\mathrm{Sym}^{2 m}(-I_2) = +I_{2 m + 1}$. -/
theorem symPowMat_even_neg_one {R : Type*} [CommRing R] (m : ℕ) :
    symPowMat (2 * m) (-(1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  rw [symPowMat_neg_one, Even.neg_one_pow (even_two_mul m), one_smul]

/-- Explicit diagonal evaluation: $\mathrm{Sym}^d(\mathrm{diag}(a, b)) =
\mathrm{diag}(a^{d - i} b^i)_{i = 0}^d$. -/
theorem symPowMat_diagonal {R : Type*} [CommRing R] (d : ℕ) (a b : R) :
    symPowMat d (Matrix.diagonal ![a, b]) =
      Matrix.diagonal (fun i : Fin (d + 1) ↦ a ^ (d - i.1) * b ^ i.1) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply homogPoly_injective d
  rw [← subAlgHom_homogPoly]
  have hX0 : subAlgHom (Matrix.diagonal ![a, b]) (MvPolynomial.X 0) =
      MvPolynomial.C a * MvPolynomial.X 0 := by simp [subAlgHom_X_zero]
  have hX1 : subAlgHom (Matrix.diagonal ![a, b]) (MvPolynomial.X 1) =
      MvPolynomial.C b * MvPolynomial.X 1 := by simp [subAlgHom_X_one]
  unfold homogPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, hX0, hX1, subAlgHom_C,
    mul_pow, mul_pow, Matrix.mulVec_diagonal, map_mul, map_mul, MvPolynomial.C_pow,
    MvPolynomial.C_pow]
  ring

/-- Explicit Weyl reflection $S = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$
evaluation: $\mathrm{Sym}^d(S)_{i, j} = (-1)^j$ if $i + j = d$, else $0$. -/
theorem symPowMat_weylS {R : Type*} [CommRing R] (d : ℕ) (i j : Fin (d + 1)) :
    symPowMat d (Matrix.of ![![(0 : R), -1], ![1, 0]]) i j =
      if i.1 + j.1 = d then (-1 : R) ^ j.1 else 0 := by
  have hjle : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
  simp only [symPowMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one]
  rw [Finset.sum_eq_single (d - j.1)]
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
      by_cases h : d - j.1 = i.1
      · have hij : i.1 + j.1 = d := by omega
        simp [h, hij]
      · have hij : i.1 + j.1 ≠ d := by omega
        simp [h, hij]
    · intro s _ hs0
      have hpow : (0 : R) ^ s = 0 := zero_pow hs0
      simp [hpow]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j.1)) h0
  · intro r hr hne
    have hrle : r ≤ d - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpos : d - j.1 - r ≠ 0 := by omega
    have hpow : (0 : R) ^ (d - j.1 - r) = 0 := zero_pow hpos
    simp [hpow]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (d - j.1))) hmem

end SymmetricPowerAlgebra

/-! ### 2. Regular-Weight $(2m + 2, 3)$ Automorphy Factor $\mathrm{Sym}^{2m - 1} \otimes \det^3$ -/

section RegularWeightAutomorphyRep

/-- The $(2m)$-dimensional complex vector space $\mathrm{Sym}^{2m - 1}(\mathbb{C}^2)$
represented explicitly on coordinates `Fin (2 * m) → ℂ`. -/
abbrev SymPowVec (m : ℕ) : Type :=
  Fin (2 * m) → ℂ

/-- Exact complex dimension `Module.finrank ℂ (SymPowVec m) = 2 * m`. -/
theorem finrank_symPowVec (m : ℕ) : Module.finrank ℂ (SymPowVec m) = 2 * m := by
  simp [SymPowVec]

/-- Matrix of $\mathrm{Sym}^{2m - 1}(g)$ in `Matrix (Fin (2 * m)) (Fin (2 * m)) R` (defined
trivially on `Fin 0` at `m = 0`, and as `symPowMat (2 * k + 1) g` at `m = k + 1`). -/
@[expose] def symPowOddMat {R : Type*} [CommRing R] :
    (m : ℕ) → Matrix (Fin 2) (Fin 2) R → Matrix (Fin (2 * m)) (Fin (2 * m)) R
  | 0, _ => 1
  | k + 1, g => symPowMat (2 * k + 1) g

/-- Explicit matrix of the regular-weight $(2m + 2, 3)$ automorphy representation
$\rho_{2m + 2, 3}(g) = (\det g)^3 \cdot \mathrm{Sym}^{2m - 1}(g)$ over any commutative ring `R`.
-/
@[expose] def symPowDetMat {R : Type*} [CommRing R] (m : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  g.det ^ 3 • symPowOddMat m g

/-- Identity law `symPowDetMat m 1 = 1`. -/
@[simp]
theorem symPowDetMat_one {R : Type*} [CommRing R] (m : ℕ) :
    symPowDetMat m (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  cases m with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ k =>
    simp [symPowDetMat, symPowOddMat, symPowMat_one]

/-- Multiplicativity law
`symPowDetMat m (g₁ * g₂) = symPowDetMat m g₁ * symPowDetMat m g₂`. -/
theorem symPowDetMat_mul {R : Type*} [CommRing R] (m : ℕ)
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    symPowDetMat m (g₁ * g₂) = symPowDetMat m g₁ * symPowDetMat m g₂ := by
  cases m with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ k =>
    simp only [symPowDetMat, symPowOddMat, Matrix.det_mul, mul_pow, symPowMat_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (g₁.det ^ 3)]

/-- Exact central parity matrix law: $\rho_{2m + 2, 3}(-I_2) = -I_{2m}$ for every `m` over any
commutative ring `R` (since $(-1)^{2m - 1} (\det(-I_2))^3 = (-1) \cdot 1^3 = -1$). -/
theorem symPowDetMat_neg_one {R : Type*} [CommRing R] (m : ℕ) :
    symPowDetMat m (-(1 : Matrix (Fin 2) (Fin 2) R)) = -1 := by
  cases m with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ k =>
    have hdet : (-(1 : Matrix (Fin 2) (Fin 2) R)).det = 1 := by
      rw [Matrix.det_fin_two]
      simp
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [symPowDetMat, symPowOddMat, hdet, one_pow, one_smul, symPowMat_neg_one,
      hodd.neg_one_pow, neg_one_smul]

/-- Explicit algebraic linear equivalence realizing $\mathrm{Sym}^{2m - 1} \otimes \det^3$ on
`Fin (2 * m) → R` for any `g : GL (Fin 2) R` over any commutative ring `R`. -/
@[expose] def symPowDetRepRing {R : Type*} [CommRing R] (m : ℕ) (g : GL (Fin 2) R) :
    (Fin (2 * m) → R) ≃ₗ[R] (Fin (2 * m) → R) where
  toFun v := symPowDetMat m g.val *ᵥ v
  invFun v := symPowDetMat m (g⁻¹).val *ᵥ v
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' c v := Matrix.mulVec_smul _ c v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← symPowDetMat_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, symPowDetMat_one, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← symPowDetMat_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, symPowDetMat_one, Matrix.one_mulVec]

/-- Explicit complex automorphy representation $\rho_{2m + 2, 3}(g)$ on `SymPowVec m` for
`g : GL (Fin 2) ℂ`. -/
@[expose] def symPowDetRep (m : ℕ) (g : GL (Fin 2) ℂ) :
    SymPowVec m ≃ₗ[ℂ] SymPowVec m :=
  symPowDetRepRing m g

/-- Pointwise evaluation of `symPowDetRepRing m g`. -/
theorem symPowDetRepRing_apply {R : Type*} [CommRing R] (m : ℕ) (g : GL (Fin 2) R)
    (v : Fin (2 * m) → R) :
    symPowDetRepRing m g v = symPowDetMat m g.val *ᵥ v :=
  rfl

/-- Pointwise evaluation of `(symPowDetRepRing m g).symm`. -/
theorem symPowDetRepRing_symm_apply {R : Type*} [CommRing R] (m : ℕ) (g : GL (Fin 2) R)
    (v : Fin (2 * m) → R) :
    (symPowDetRepRing m g).symm v = symPowDetMat m (g⁻¹).val *ᵥ v :=
  rfl

/-- Inverse law `(symPowDetRepRing m g).symm = symPowDetRepRing m g⁻¹`. -/
theorem symPowDetRepRing_inv {R : Type*} [CommRing R] (m : ℕ) (g : GL (Fin 2) R) :
    symPowDetRepRing m g⁻¹ = (symPowDetRepRing m g).symm := by
  ext v i
  rfl

/-- Identity law `symPowDetRepRing m 1 = LinearEquiv.refl R _`. -/
theorem symPowDetRepRing_one {R : Type*} [CommRing R] (m : ℕ) :
    symPowDetRepRing m (1 : GL (Fin 2) R) = LinearEquiv.refl R (Fin (2 * m) → R) := by
  ext v i
  simp [symPowDetRepRing_apply]

/-- **Multiplicativity of `symPowDetRepRing`**:
`symPowDetRepRing m (g₁ * g₂) = (symPowDetRepRing m g₂).trans (symPowDetRepRing m g₁)`. -/
theorem symPowDetRepRing_mul {R : Type*} [CommRing R] (m : ℕ) (g₁ g₂ : GL (Fin 2) R) :
    symPowDetRepRing m (g₁ * g₂) =
      (symPowDetRepRing m g₂).trans (symPowDetRepRing m g₁) := by
  ext v i
  change (symPowDetMat m (g₁.val * g₂.val) *ᵥ v) i =
    (symPowDetMat m g₁.val *ᵥ (symPowDetMat m g₂.val *ᵥ v)) i
  rw [symPowDetMat_mul, Matrix.mulVec_mulVec]

/-- Group homomorphism realization $\rho_{2m + 2, 3} : \mathrm{GL}_2(R) \to \mathrm{GL}(R^{2m})$. -/
@[expose] def symPowDetHom {R : Type*} [CommRing R] (m : ℕ) :
    GL (Fin 2) R →* ((Fin (2 * m) → R) ≃ₗ[R] (Fin (2 * m) → R)) where
  toFun := symPowDetRepRing m
  map_one' := symPowDetRepRing_one m
  map_mul' g₁ g₂ := symPowDetRepRing_mul m g₁ g₂

/-- **Multiplicativity of the complex automorphy factor `symPowDetRep`**:
`symPowDetRep m (g₁ * g₂) = (symPowDetRep m g₂).trans (symPowDetRep m g₁)`. -/
theorem symPowDetRep_mul (m : ℕ) (g₁ g₂ : GL (Fin 2) ℂ) :
    symPowDetRep m (g₁ * g₂) = (symPowDetRep m g₂).trans (symPowDetRep m g₁) :=
  symPowDetRepRing_mul m g₁ g₂

/-- Pointwise multiplicativity:
`symPowDetRep m (g₁ * g₂) v = symPowDetRep m g₁ (symPowDetRep m g₂ v)`. -/
theorem symPowDetRep_mul_apply (m : ℕ) (g₁ g₂ : GL (Fin 2) ℂ) (v : SymPowVec m) :
    symPowDetRep m (g₁ * g₂) v = symPowDetRep m g₁ (symPowDetRep m g₂ v) := by
  rw [symPowDetRep_mul]
  rfl

/-- Identity law for `symPowDetRep`. -/
theorem symPowDetRep_one (m : ℕ) :
    symPowDetRep m (1 : GL (Fin 2) ℂ) = LinearEquiv.refl ℂ (SymPowVec m) :=
  symPowDetRepRing_one m

/-- Inverse law `(symPowDetRep m g).symm = symPowDetRep m g⁻¹`. -/
theorem symPowDetRep_inv (m : ℕ) (g : GL (Fin 2) ℂ) :
    symPowDetRep m g⁻¹ = (symPowDetRep m g).symm :=
  symPowDetRepRing_inv m g

/-- **Exact Central Parity Law**: on `GL (Fin 2) ℂ`, $\rho_{2m + 2, 3}(-I_2) = -\mathrm{id}$
as a linear map on `SymPowVec m`. -/
theorem symPowDetRep_neg_one (m : ℕ) :
    (symPowDetRep m (-1)).toLinearMap = -(LinearMap.id : SymPowVec m →ₗ[ℂ] SymPowVec m) := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change (symPowDetMat m (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v) i = -v i
  rw [symPowDetMat_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]

/-- Pointwise central parity law for `symPowDetRep m (-1)` and its inverse. -/
theorem symPowDetRep_neg_one_apply (m : ℕ) (v : SymPowVec m) :
    symPowDetRep m (-1) v = -v ∧ (symPowDetRep m (-1)).symm v = -v := by
  have h1 : symPowDetRep m (-1) v = -v := LinearMap.congr_fun (symPowDetRep_neg_one m) v
  have hinv : ((-1 : GL (Fin 2) ℂ)⁻¹) = -1 := by
    apply Units.ext
    have hmul : ((-1 : GL (Fin 2) ℂ)⁻¹) * (-1 : GL (Fin 2) ℂ) = 1 := inv_mul_cancel _
    have hneg : (-1 : GL (Fin 2) ℂ) * (-1 : GL (Fin 2) ℂ) = 1 := by
      apply Units.ext
      simp
    exact congrArg Units.val (mul_right_cancel (hmul.trans hneg.symm))
  have h2 : (symPowDetRep m (-1)).symm v = -v := by
    rw [← symPowDetRep_inv, hinv]
    exact h1
  exact ⟨h1, h2⟩

end RegularWeightAutomorphyRep

/-! ### 3. Vector-Valued Siegel Slash Action and Odd Nebentypus Parity Obstruction -/

section SiegelSlashAndParity

/-- **Vector-valued Siegel slash action** $(F \mid_{\rho_m} \gamma)(Z) :=
\rho_{2m + 2, 3}(C Z + D)^{-1} F(\gamma \cdot Z)$ for regular weight $(2m + 2, 3)$. -/
@[expose] noncomputable def siegelVecSlash (m : ℕ)
    (F : SiegelUpperHalfSpace2 → SymPowVec m) {γ : Sp4Block ℝ} (hγ : IsSp4Block γ) :
    SiegelUpperHalfSpace2 → SymPowVec m :=
  fun Z ↦ (symPowDetRep m (automorphyFactorGL hγ Z)).symm (F (siegelAct hγ Z))

/-- Identity law for `siegelVecSlash`: $F \mid_{\rho_m} I_4 = F$. -/
theorem siegelVecSlash_one (m : ℕ) (F : SiegelUpperHalfSpace2 → SymPowVec m) :
    siegelVecSlash m F isSp4Block_one_and_negOne.1 = F := by
  funext Z
  unfold siegelVecSlash
  have hM : automorphyFactorGL isSp4Block_one_and_negOne.1 Z = 1 := by
    apply Units.ext
    rw [automorphyFactorGL_val, automorphyMat_one, Units.val_one]
  rw [hM, siegelAct_one, symPowDetRep_one]
  rfl

/-- **Right group action (cocycle) law of `siegelVecSlash`**:
$(F \mid_{\rho_m} \gamma_1) \mid_{\rho_m} \gamma_2 = F \mid_{\rho_m} (\gamma_1 \gamma_2)$. -/
theorem siegelVecSlash_mul (m : ℕ) (F : SiegelUpperHalfSpace2 → SymPowVec m)
    {γ₁ γ₂ : Sp4Block ℝ} (h₁ : IsSp4Block γ₁) (h₂ : IsSp4Block γ₂) :
    siegelVecSlash m (siegelVecSlash m F h₁) h₂ =
      siegelVecSlash m F (isSp4Block_mul h₁ h₂) := by
  funext Z
  obtain ⟨hcoc, hact⟩ := automorphyFactorGL_and_siegelAct_mul h₁ h₂ Z
  unfold siegelVecSlash
  rw [hcoc, hact, ← symPowDetRep_inv, ← symPowDetRep_inv, ← symPowDetRep_inv,
    _root_.mul_inv_rev, symPowDetRep_mul_apply]

/-- Central slash sign flip: $(F \mid_{\rho_m} (-I_4))(Z) = -F(Z)$ for every `m` and `F`. -/
theorem siegelVecSlash_neg_one (m : ℕ) (F : SiegelUpperHalfSpace2 → SymPowVec m) :
    siegelVecSlash m F isSp4Block_one_and_negOne.2 = fun Z ↦ -(F Z) := by
  funext Z
  obtain ⟨hact, hfac⟩ := siegelAct_and_factor_neg_one Z
  unfold siegelVecSlash
  rw [hact, hfac, (symPowDetRep_neg_one_apply m (F Z)).2]

/-- Vector-valued modular transformation law $F \mid_{\rho_m} \gamma = \chi(\gamma) \cdot F$
for a subgroup predicate $\Gamma$ on $\mathrm{Sp}_4(\mathbb{Z})$ and character
$\chi : \mathrm{Sp}_4(\mathbb{Z}) \to \mathbb{C}$. -/
@[expose] def IsVecSiegelTransform (m : ℕ) (Γ : Sp4Block ℤ → Prop)
    (χ : Sp4Block ℤ → ℂ) (F : SiegelUpperHalfSpace2 → SymPowVec m) : Prop :=
  ∀ γ : Sp4Block ℤ, Γ γ →
    ∀ hγ : IsSp4Block (γ.map (algebraMap ℤ ℝ)),
      siegelVecSlash m F hγ = fun Z ↦ χ γ • F Z

private lemma siegelVecSlash_eq_of_eq {m : ℕ} (F : SiegelUpperHalfSpace2 → SymPowVec m)
    {γ₁ γ₂ : Sp4Block ℝ} (h : γ₁ = γ₂) (h₁ : IsSp4Block γ₁)
    (h₂ : IsSp4Block γ₂) :
    siegelVecSlash m F h₁ = siegelVecSlash m F h₂ := by
  subst h
  rfl

private lemma one_map_int_real :
    Sp4Block.one.map (algebraMap ℤ ℝ) = (Sp4Block.one : Sp4Block ℝ) := by
  ext i j <;> (fin_cases i <;> fin_cases j <;> simp)

private lemma negOne_map_int_real :
    Sp4Block.negOne.map (algebraMap ℤ ℝ) = (Sp4Block.negOne : Sp4Block ℝ) := by
  ext i j <;> (fin_cases i <;> fin_cases j <;> simp)

/-- **Exact Central Parity Necessity**: if $F : \mathbb{H}_2 \to \mathrm{SymPowVec}\ m$ is a
nonzero vector-valued Siegel modular form of weight $(2m + 2, 3)$ on a subgroup $\Gamma$ containing
$-I_4$ with character $\chi$, then necessarily $\chi(-I_4) = -1$. -/
theorem central_parity_of_ne_zero {m : ℕ} {Γ : Sp4Block ℤ → Prop} {χ : Sp4Block ℤ → ℂ}
    {F : SiegelUpperHalfSpace2 → SymPowVec m}
    (hneg : Γ Sp4Block.negOne)
    (htrans : IsVecSiegelTransform m Γ χ F)
    (hne : F ≠ 0) :
    χ Sp4Block.negOne = -1 := by
  have hsp : IsSp4Block (Sp4Block.negOne.map (algebraMap ℤ ℝ)) := by
    rw [negOne_map_int_real]
    exact isSp4Block_one_and_negOne.2
  have hslash := htrans Sp4Block.negOne hneg hsp
  rw [siegelVecSlash_eq_of_eq F negOne_map_int_real hsp isSp4Block_one_and_negOne.2,
    siegelVecSlash_neg_one] at hslash
  have hex : ∃ Z : SiegelUpperHalfSpace2, ∃ i : Fin (2 * m), F Z i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext Z i
    exact hall Z i
  obtain ⟨Z, i, hFi⟩ := hex
  have hev := congrFun (congrFun hslash Z) i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hev
  have hprod : (χ Sp4Block.negOne + 1) * F Z i = 0 := by linear_combination hev.symm
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_right hFi)

/-- **Sharpness Obstruction (Even Character Vanishing)**: whenever $\chi(-I_4) = +1$, every
vector-valued Siegel modular form of regular weight $(2m + 2, 3)$ vanishes identically. -/
theorem vecSiegel_eq_zero_of_even_character {m : ℕ} {Γ : Sp4Block ℤ → Prop}
    {χ : Sp4Block ℤ → ℂ} {F : SiegelUpperHalfSpace2 → SymPowVec m}
    (hneg : Γ Sp4Block.negOne)
    (htrans : IsVecSiegelTransform m Γ χ F)
    (heven : χ Sp4Block.negOne = 1) :
    F = 0 := by
  by_contra hne
  have hodd := central_parity_of_ne_zero hneg htrans hne
  rw [heven] at hodd
  norm_num at hodd

/-- **Odd Nebentypus Parity Theorem on $\Gamma_B^{(2)}(N)$**: for a Dirichlet character
$\psi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ lifted to a character $\chi$ on
$\Gamma_B^{(2)}(N) \le \Gamma_0^{(2)}(N)$ via $\chi(\gamma) = \psi(D_{1, 1} \bmod N)$,
a nonzero vector-valued Siegel modular form of regular weight $(2m + 2, 3)$ can exist only when
$\psi(-1) = -1$; when $\psi(-1) = +1$, every such form vanishes identically. -/
theorem vecSiegel_odd_nebentypus_parity {N m : ℕ} (ψ : (ZMod N)ˣ →* ℂˣ)
    {χ : Sp4Block ℤ → ℂ} {F : SiegelUpperHalfSpace2 → SymPowVec m}
    (hχ : ∀ (γ : Sp4Block ℤ) (u : (ZMod N)ˣ),
      (u : ZMod N) = (γ.D 1 1 : ZMod N) → χ γ = (ψ u : ℂ))
    (htrans : IsVecSiegelTransform m (IsGammaBorelSiegel N) χ F) :
    (F ≠ 0 → (ψ (-1) : ℂ) = -1) ∧ ((ψ (-1) : ℂ) = 1 → F = 0) := by
  have hχneg : χ Sp4Block.negOne = (ψ (-1) : ℂ) :=
    hχ Sp4Block.negOne (-1) (by simp)
  refine ⟨fun hne ↦ ?_, fun heven ↦ ?_⟩
  · have h := central_parity_of_ne_zero (negOne_mem_gammaBorelSiegel N).1 htrans hne
    rwa [hχneg] at h
  · exact vecSiegel_eq_zero_of_even_character (negOne_mem_gammaBorelSiegel N).1 htrans
      (hχneg.trans heven)

/-- **Determinant-Character Vanishing on $\Gamma_0^{(2)}(N)$**: since $\det(-I_2) = +1$, every
vector-valued Siegel modular form of regular weight $(2m + 2, 3)$ transforming on
$\Gamma_0^{(2)}(N)$ by $\chi(\gamma) = \psi(\det D_\gamma)$ vanishes identically for every
Dirichlet character $\psi$. -/
theorem vecSiegel_eq_zero_of_det_nebentypus {N m : ℕ} (ψ : (ZMod N)ˣ →* ℂˣ)
    {χ : Sp4Block ℤ → ℂ} {F : SiegelUpperHalfSpace2 → SymPowVec m}
    (hχ : ∀ (γ : Sp4Block ℤ) (u : (ZMod N)ˣ),
      (u : ZMod N) = ((γ.D.det : ℤ) : ZMod N) → χ γ = (ψ u : ℂ))
    (htrans : IsVecSiegelTransform m (IsGamma0Siegel N) χ F) :
    F = 0 := by
  apply vecSiegel_eq_zero_of_even_character (negOne_mem_gammaBorelSiegel N).2 htrans
  have hdet : ((Sp4Block.negOne : Sp4Block ℤ).D.det : ℤ) = 1 := by
    rw [Matrix.det_fin_two]
    simp
  have hχ1 : χ Sp4Block.negOne = (ψ 1 : ℂ) := hχ Sp4Block.negOne 1 (by rw [hdet]; simp)
  rw [hχ1, map_one, Units.val_one]

end SiegelSlashAndParity

/-! ### 4. Regular Hodge--Tate Spectrum, Tsushima Envelope, and `q`-Expansion Lattice Finiteness -/

section HodgeTateTsushimaAndQExp

/-- Ordered tuple of Hodge--Tate weights `(0, 1, 2m + 1, 2m + 2)` attached to regular genus-$2$
Siegel weight $(2m + 2, 3)$. -/
@[expose] def regularHodgeTateWeights (m : ℕ) : Fin 4 → ℕ :=
  ![0, 1, 2 * m + 1, 2 * m + 2]

/-- **Regular-Weight $(2m + 2, 3)$ Hodge--Tate Spectrum**: for every $m \ge 1$, the motivic
weight equals $k_1 + k_2 - 3 = 2m + 2$, the four Hodge--Tate weights $(0, 1, 2m + 1, 2m + 2)$ are
strictly increasing and pairwise distinct, satisfy symplectic duality
$h_i + h_{3 - i} = 2m + 2$, and the representation fiber has dimension $2m$. -/
theorem regularWeight_hodgeTate_spectrum {m : ℕ} (hm : 1 ≤ m) :
    siegelMotivicWeight m = (2 * m + 2) + 3 - 3 ∧
      StrictMono (regularHodgeTateWeights m) ∧
      Function.Injective (regularHodgeTateWeights m) ∧
      (∀ i : Fin 4, regularHodgeTateWeights m i + regularHodgeTateWeights m (Fin.rev i) =
        siegelMotivicWeight m) ∧
      Module.finrank ℂ (SymPowVec m) = 2 * m := by
  have hsm : StrictMono (regularHodgeTateWeights m) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change 0 < 1; omega
    · change 1 < 2 * m + 1; omega
    · change 2 * m + 1 < 2 * m + 2; omega
  refine ⟨by rw [siegelMotivicWeight_eq]; omega, hsm, hsm.injective, fun i ↦ ?_,
    finrank_symPowVec m⟩
  rw [siegelMotivicWeight_eq]
  fin_cases i
  · simp [regularHodgeTateWeights]
  · change 1 + (2 * m + 1) = 2 * m + 2; omega
  · change (2 * m + 1) + 1 = 2 * m + 2; omega
  · simp [regularHodgeTateWeights]

/-- Exact algebraic index formula
$[\mathrm{Sp}_4(\mathbb{Z}) : \Gamma_B^{(2)}(N)] = (N / \mathrm{rad}(N))^4 \prod_{p \mid N}
(p + 1)^2 (p^2 + 1)$ for the genus-$2$ Borel--Iwahori congruence subgroup of level `N`. -/
@[expose] def siegelBorelLevelIndex (N : ℕ) : ℕ :=
  (N / N.primeFactors.prod id) ^ 4 *
    ∏ p ∈ N.primeFactors, (p + 1) ^ 2 * (p ^ 2 + 1)

/-- Tsushima's four-factor Weyl-volume polynomial
$(j + 1)(k - 2)(j + k - 1)(j + 2k - 3)$ for genus-$2$ vector-valued weight
$\mathrm{Sym}^j \otimes \det^k$. -/
@[expose] def tsushimaWeylPoly (j k : ℕ) : ℕ :=
  (j + 1) * (k - 2) * (j + k - 1) * (j + 2 * k - 3)

/-- Explicit Tsushima--Wakatsuki polynomial dimension upper envelope for regular weight
$(2m + 2, 3)$ and level `N`. -/
@[expose] def tsushimaDimBound (N m : ℕ) : ℕ :=
  siegelBorelLevelIndex N *
    (tsushimaWeylPoly (2 * m - 1) 3 + (2 * m + 1) ^ 2 + (2 * m + 1) + 1)

/-- At regular weight $(2m + 2, 3)$ ($m \ge 1$), Tsushima's Weyl-volume polynomial evaluates
identically to $2m (2m + 1)(2m + 2)$. -/
theorem tsushimaWeylPoly_regular_eq {m : ℕ} (hm : 1 ≤ m) :
    tsushimaWeylPoly (2 * m - 1) 3 = 2 * m * (2 * m + 1) * (2 * m + 2) := by
  unfold tsushimaWeylPoly
  have h1 : 2 * m - 1 + 1 = 2 * m := by omega
  have h2 : 3 - 2 = 1 := rfl
  have h3 : 2 * m - 1 + 3 - 1 = 2 * m + 1 := by omega
  have h4 : 2 * m - 1 + 2 * 3 - 3 = 2 * m + 2 := by omega
  rw [h1, h2, h3, h4, mul_one]

private lemma prime_borel_factor_le_pow_six {p : ℕ} (hp : 2 ≤ p) :
    (p + 1) ^ 2 * (p ^ 2 + 1) ≤ p ^ 6 := by
  have h1 : (p + 1) ^ 2 * (p ^ 2 + 1) = p ^ 4 + 2 * p ^ 3 + 2 * p ^ 2 + 2 * p + 1 := by ring
  rw [h1]
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp24 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- **Polynomial level-index bound**: for every $N \ge 1$,
`siegelBorelLevelIndex N ≤ N ^ 6` and `1 ≤ siegelBorelLevelIndex N`. -/
theorem siegelBorelLevelIndex_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ siegelBorelLevelIndex N ∧ siegelBorelLevelIndex N ≤ N ^ 6 := by
  set radN : ℕ := N.primeFactors.prod id
  have hrad_dvd : radN ∣ N := Nat.prod_primeFactors_dvd N
  have hq_pos : 1 ≤ N / radN := by
    have hmul := Nat.div_mul_cancel hrad_dvd
    by_contra h0
    have hz : N / radN = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, zero_mul] at hmul
    omega
  have hprod_pos : 1 ≤ ∏ p ∈ N.primeFactors, (p + 1) ^ 2 * (p ^ 2 + 1) :=
    Finset.one_le_prod fun p _ ↦ Nat.mul_pos (pow_pos (Nat.succ_pos p) 2) (Nat.succ_pos (p ^ 2))
  have hprod_le : (∏ p ∈ N.primeFactors, (p + 1) ^ 2 * (p ^ 2 + 1)) ≤ radN ^ 6 := by
    dsimp only [radN]
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun p hp ↦
      prime_borel_factor_le_pow_six (Nat.prime_of_mem_primeFactors hp).two_le
  refine ⟨Nat.mul_pos (pow_pos hq_pos 4) hprod_pos, ?_⟩
  unfold siegelBorelLevelIndex
  have hq46 : (N / radN) ^ 4 ≤ (N / radN) ^ 6 := Nat.pow_le_pow_right hq_pos (by omega)
  calc (N / radN) ^ 4 * ∏ p ∈ N.primeFactors, (p + 1) ^ 2 * (p ^ 2 + 1)
      ≤ (N / radN) ^ 6 * radN ^ 6 := Nat.mul_le_mul hq46 hprod_le
    _ = ((N / radN) * radN) ^ 6 := (mul_pow _ _ 6).symm
    _ = N ^ 6 := by rw [Nat.div_mul_cancel hrad_dvd]

/-- **Tsushima--Wakatsuki Polynomial Dimension Envelope**: for every $N \ge 1$ and $m \ge 1$,
`1 ≤ tsushimaDimBound N m`, `tsushimaDimBound N m ≤ 4 * N ^ 6 * (2 * m + 1) ^ 3`, and
`tsushimaDimBound N m ≤ 4 * (N * (2 * m + 1)) ^ 6`. -/
theorem tsushimaDimBound_le_poly {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    1 ≤ tsushimaDimBound N m ∧
      tsushimaDimBound N m ≤ 4 * N ^ 6 * (2 * m + 1) ^ 3 ∧
      tsushimaDimBound N m ≤ 4 * (N * (2 * m + 1)) ^ 6 := by
  obtain ⟨hidx_pos, hidx_le⟩ := siegelBorelLevelIndex_bounds hN
  have hw : tsushimaWeylPoly (2 * m - 1) 3 ≤ (2 * m + 1) ^ 3 := by
    rw [tsushimaWeylPoly_regular_eq hm]
    nlinarith
  have hsq : (2 * m + 1) ^ 2 ≤ (2 * m + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : 2 * m + 1 ≤ (2 * m + 1) ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2 * m + 1) (by omega : 1 ≤ 3)
  have hwt_sum :
      tsushimaWeylPoly (2 * m - 1) 3 + (2 * m + 1) ^ 2 + (2 * m + 1) + 1 ≤
        4 * (2 * m + 1) ^ 3 := by omega
  have htight : tsushimaDimBound N m ≤ 4 * N ^ 6 * (2 * m + 1) ^ 3 := by
    unfold tsushimaDimBound
    calc siegelBorelLevelIndex N *
            (tsushimaWeylPoly (2 * m - 1) 3 + (2 * m + 1) ^ 2 + (2 * m + 1) + 1)
        ≤ N ^ 6 * (4 * (2 * m + 1) ^ 3) := Nat.mul_le_mul hidx_le hwt_sum
      _ = 4 * N ^ 6 * (2 * m + 1) ^ 3 := by ring
  have hpow36 : (2 * m + 1) ^ 3 ≤ (2 * m + 1) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpoly6 : tsushimaDimBound N m ≤ 4 * (N * (2 * m + 1)) ^ 6 := by
    calc tsushimaDimBound N m
        ≤ 4 * N ^ 6 * (2 * m + 1) ^ 3 := htight
      _ ≤ 4 * N ^ 6 * (2 * m + 1) ^ 6 := Nat.mul_le_mul_left _ hpow36
      _ = 4 * (N * (2 * m + 1)) ^ 6 := by rw [mul_pow]; ring
  exact ⟨Nat.mul_pos hidx_pos (by omega), htight, hpoly6⟩

/-- Formal vector-valued genus-$2$ Siegel `q`-expansion space
$R^{2m}\llbracket \Lambda_2^+ \rrbracket = \Lambda_2^+ \to (\mathrm{Fin}(2m) \to R)$. -/
abbrev VecWeightQExp (m : ℕ) (R : Type*) : Type _ :=
  HalfIntSym2Pos → (Fin (2 * m) → R)

/-- Cuspidality predicate on vector-valued formal genus-$2$ `q`-expansions:
$a(T) = 0$ for every degenerate (non-positive-definite) matrix $T \in \Lambda_2^+ \setminus
\Lambda_2^{>0}$. -/
@[expose] def IsCuspidalVecQExp {m : ℕ} {R : Type*} [Zero R]
    (F : VecWeightQExp m R) : Prop :=
  ∀ T : HalfIntSym2Pos, ¬ T.IsPosDef → F T = 0

/-- Finite box $\{T \in \Lambda_2^+ \mid T.n \le B \land T.m \le B\}$ as an explicit `Finset`. -/
@[expose] def halfIntSym2PosBox (B : ℕ) : Finset HalfIntSym2Pos :=
  ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)) ×ˢ
      Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ))).filterMap
    (fun x ↦
      if h : x.2 ^ 2 ≤ 4 * (x.1.1 : ℤ) * (x.1.2 : ℤ)
      then some (HalfIntSym2Pos.mk x.1.1 x.2 x.1.2 h) else none)
    (fun x₁ x₂ T h₁ h₂ ↦ by
      split_ifs at h₁ h₂
      · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
        have heq := h₁.trans h₂.symm
        rcases x₁ with ⟨⟨n₁, m₁⟩, r₁⟩
        rcases x₂ with ⟨⟨n₂, m₂⟩, r₂⟩
        have hn : n₁ = n₂ := congrArg HalfIntSym2Pos.n heq
        have hr : r₁ = r₂ := congrArg HalfIntSym2Pos.r heq
        have hm : m₁ = m₂ := congrArg HalfIntSym2Pos.m heq
        subst hn; subst hr; subst hm; rfl
      · simp at h₂
      · simp at h₁
      · simp at h₁)

/-- Membership characterization of `halfIntSym2PosBox B`. -/
theorem mem_halfIntSym2PosBox {B : ℕ} {T : HalfIntSym2Pos} :
    T ∈ halfIntSym2PosBox B ↔ T.n ≤ B ∧ T.m ≤ B := by
  unfold halfIntSym2PosBox
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨n, m⟩, r⟩, hmem, hsome⟩
    split_ifs at hsome with hpos
    simp only [Option.some.injEq] at hsome
    rw [← hsome]
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hmem
    exact ⟨hmem.1.1, hmem.1.2⟩
  · rintro ⟨hn, hm⟩
    have hr_sq : T.r ^ 2 ≤ (2 * (B : ℤ)) ^ 2 := by
      nlinarith [T.r_sq_le, Int.ofNat_le.mpr hn, Int.ofNat_le.mpr hm]
    have hr_le : T.r ≤ 2 * (B : ℤ) := by nlinarith
    have hr_ge : -(2 * (B : ℤ)) ≤ T.r := by nlinarith
    have hmem : ((T.n, T.m), T.r) ∈
        (Finset.range (B + 1) ×ˢ Finset.range (B + 1)) ×ˢ
          Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ)) := by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
      exact ⟨⟨hn, hm⟩, hr_ge, hr_le⟩
    refine ⟨((T.n, T.m), T.r), hmem, ?_⟩
    simp only [T.r_sq_le, ↓reduceDIte, Option.some.injEq]
    ext <;> rfl

/-- Explicit polynomial cardinality bound
`|(halfIntSym2PosBox B)| ≤ (B + 1) ^ 2 * (4 * B + 1)`. -/
theorem card_halfIntSym2PosBox_le (B : ℕ) :
    (halfIntSym2PosBox B).card ≤ (B + 1) ^ 2 * (4 * B + 1) := by
  let S : Finset ((ℕ × ℕ) × ℤ) :=
    (Finset.range (B + 1) ×ˢ Finset.range (B + 1)) ×ˢ
      Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ))
  have hle : (halfIntSym2PosBox B).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun T : HalfIntSym2Pos ↦ ((T.n, T.m), T.r)) ?_ ?_
    · intro T hT
      obtain ⟨hn, hm⟩ := mem_halfIntSym2PosBox.mp hT
      have hr_sq : T.r ^ 2 ≤ (2 * (B : ℤ)) ^ 2 := by
        nlinarith [T.r_sq_le, Int.ofNat_le.mpr hn, Int.ofNat_le.mpr hm]
      have hr_le : T.r ≤ 2 * (B : ℤ) := by nlinarith
      have hr_ge : -(2 * (B : ℤ)) ≤ T.r := by nlinarith
      simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Nat.lt_succ_iff]
      exact ⟨⟨hn, hm⟩, hr_ge, hr_le⟩
    · intro T₁ _ T₂ _ h
      have h1 : T₁.n = T₂.n := congrArg (fun x : (ℕ × ℕ) × ℤ ↦ x.1.1) h
      have h2 : T₁.m = T₂.m := congrArg (fun x : (ℕ × ℕ) × ℤ ↦ x.1.2) h
      have h3 : T₁.r = T₂.r := congrArg (fun x : (ℕ × ℕ) × ℤ ↦ x.2) h
      ext <;> assumption
  calc (halfIntSym2PosBox B).card
      ≤ S.card := hle
    _ = (B + 1) ^ 2 * (4 * B + 1) := by
        simp only [S, Finset.card_product, Finset.card_range, Int.card_Icc]
        have hIcc : (2 * (B : ℤ) + 1 - -(2 * (B : ℤ))).toNat = 4 * B + 1 := by omega
        rw [hIcc, sq]

/-- Linear truncation map restricting a vector-valued `q`-expansion to the finite box
`halfIntSym2PosBox B`. -/
@[expose] def vecQExpTrunc (m : ℕ) (R : Type*) [CommRing R] (B : ℕ) :
    VecWeightQExp m R →ₗ[R] (halfIntSym2PosBox B → Fin (2 * m) → R) where
  toFun F T := F T.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Finite-dimensionality and Sturm box dimension bound** for vector-valued Siegel `q`-expansion
subspaces over any field `K` whose truncation map to `halfIntSym2PosBox B` is injective. -/
theorem vecQExp_finiteDimensional_of_trunc_inj {K : Type*} [Field K] {m B : ℕ}
    (V : Submodule K (VecWeightQExp m K))
    (hinj : Function.Injective ((vecQExpTrunc m K B).comp V.subtype)) :
    FiniteDimensional K V ∧
      Module.finrank K V ≤ 2 * m * (B + 1) ^ 2 * (4 * B + 1) := by
  have hfd : FiniteDimensional K V := FiniteDimensional.of_injective _ hinj
  have hle : Module.finrank K V ≤
      Module.finrank K (halfIntSym2PosBox B → Fin (2 * m) → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hdim : Module.finrank K (halfIntSym2PosBox B → Fin (2 * m) → K) =
      (halfIntSym2PosBox B).card * (2 * m) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  refine ⟨hfd, ?_⟩
  calc Module.finrank K V
      ≤ (halfIntSym2PosBox B).card * (2 * m) := hdim ▸ hle
    _ ≤ ((B + 1) ^ 2 * (4 * B + 1)) * (2 * m) :=
        Nat.mul_le_mul_right (2 * m) (card_halfIntSym2PosBox_le B)
    _ = 2 * m * (B + 1) ^ 2 * (4 * B + 1) := by ring

/-- **Integral lattice finiteness and freeness**: any $\mathbb{Z}$-submodule $L \le
\mathrm{VecWeightQExp}\ m\ \mathbb{Z}$ on which `vecQExpTrunc m ℤ B` is injective is a finitely
generated free $\mathbb{Z}$-module of rank at most $2m (B + 1)^2 (4B + 1)$. -/
theorem vecQExp_lattice_finite_free_of_trunc_inj {m B : ℕ}
    (L : Submodule ℤ (VecWeightQExp m ℤ))
    (hinj : Function.Injective ((vecQExpTrunc m ℤ B).comp L.subtype)) :
    Module.Finite ℤ L ∧ Module.Free ℤ L ∧
      Module.finrank ℤ L ≤ 2 * m * (B + 1) ^ 2 * (4 * B + 1) := by
  let f : L →ₗ[ℤ] (halfIntSym2PosBox B → Fin (2 * m) → ℤ) :=
    (vecQExpTrunc m ℤ B).comp L.subtype
  have e : L ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f hinj
  have _ : IsNoetherian ℤ (halfIntSym2PosBox B → Fin (2 * m) → ℤ) := inferInstance
  have _ : Module.Finite ℤ (LinearMap.range f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range f))
  have hfin : Module.Finite ℤ L := Module.Finite.equiv e.symm
  have hfree : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  have hle : Module.finrank ℤ (LinearMap.range f) ≤
      Module.finrank ℤ (halfIntSym2PosBox B → Fin (2 * m) → ℤ) :=
    Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank ℤ (halfIntSym2PosBox B → Fin (2 * m) → ℤ) =
      (halfIntSym2PosBox B).card * (2 * m) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  refine ⟨hfin, hfree, ?_⟩
  calc Module.finrank ℤ L
      = Module.finrank ℤ (LinearMap.range f) := e.finrank_eq
    _ ≤ (halfIntSym2PosBox B).card * (2 * m) := hdim ▸ hle
    _ ≤ ((B + 1) ^ 2 * (4 * B + 1)) * (2 * m) :=
        Nat.mul_le_mul_right (2 * m) (card_halfIntSym2PosBox_le B)
    _ = 2 * m * (B + 1) ^ 2 * (4 * B + 1) := by ring

end HodgeTateTsushimaAndQExp

/-! ### 5. Ground Realizations (`m = 1, 2, 4`) and Central Parity Sharpness -/

section GroundRealizationsAndSharpness

/-- **Weight `(4, 3)` (`m = 1`, `dim = 2`) exact formula**:
$\rho_{4, 3}(g) = (\det g)^3 \cdot g$ for every $g \in M_2(R)$ over any commutative ring `R`. -/
theorem symPowDetMat_m1_eq {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    symPowDetMat 1 g = g.det ^ 3 • g := by
  have hsym1 : symPowMat 1 g = g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symPowMat, Finset.sum_range_succ]
  change g.det ^ 3 • symPowMat 1 g = g.det ^ 3 • g
  rw [hsym1]

/-- **Weight `(4, 3)` (`m = 1`, `dim = 2`) ground realization**: explicit matrix values at
$g_1 = \bigl(\begin{smallmatrix} 1 & 2 \\ 0 & 3 \end{smallmatrix}\bigr)$, $S$, and $-I_2$, plus
Tsushima bound and Hodge--Tate profile `(0, 1, 3, 4)`. -/
theorem symPowDetMat_m1_ground :
    Module.finrank ℂ (SymPowVec 1) = 2 ∧
      symPowDetMat 1 (Matrix.of ![![(1 : ℤ), 2], ![0, 3]]) =
        Matrix.of ![![(27 : ℤ), 54], ![0, 81]] ∧
      symPowDetMat 1 (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]) =
        Matrix.of ![![(0 : ℤ), -1], ![1, 0]] ∧
      symPowDetMat 1 (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) = -1 ∧
      regularHodgeTateWeights 1 = ![0, 1, 3, 4] ∧
      tsushimaWeylPoly 1 3 = 24 := by
  refine ⟨finrank_symPowVec 1, ?_, ?_, symPowDetMat_neg_one 1, ?_, by decide⟩
  · rw [symPowDetMat_m1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two]
  · rw [symPowDetMat_m1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two]
  · funext i
    fin_cases i <;> rfl

/-- **Weight `(6, 3)` (`m = 2`, `dim = 4`) exact $\mathrm{Sym}^3 \otimes \det^3$ realization**:
explicit diagonal action, $S$-matrix signs, concrete $\mathrm{SL}_2(\mathbb{Z})$ matrix
$\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ entries, central negation, and
Hodge--Tate profile `(0, 1, 5, 6)`. -/
theorem symPowDetMat_m2_ground :
    Module.finrank ℂ (SymPowVec 2) = 4 ∧
      (∀ a b : ℤ, symPowDetMat 2 (Matrix.diagonal ![a, b]) =
        Matrix.diagonal ![a ^ 6 * b ^ 3, a ^ 5 * b ^ 4, a ^ 4 * b ^ 5, a ^ 3 * b ^ 6]) ∧
      symPowDetMat 2 (Matrix.of ![![(1 : ℤ), 1], ![1, 2]]) =
        Matrix.of ![![1, 1, 1, 1], ![3, 4, 5, 6], ![3, 5, 8, 12], ![1, 2, 4, 8]] ∧
      symPowDetMat 2 (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]) =
        Matrix.of ![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]] ∧
      symPowDetMat 2 (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) = -1 ∧
      regularHodgeTateWeights 2 = ![0, 1, 5, 6] ∧
      tsushimaWeylPoly 3 3 = 120 := by
  refine ⟨finrank_symPowVec 2, ?_, ?_, ?_, symPowDetMat_neg_one 2, ?_, by decide⟩
  · intro a b
    change (Matrix.diagonal ![a, b]).det ^ 3 • symPowMat 3 (Matrix.diagonal ![a, b]) = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two, symPowMat_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · have hdet : (Matrix.of ![![(1 : ℤ), 1], ![1, 2]]).det = 1 := by
      rw [Matrix.det_fin_two]; norm_num
    change (Matrix.of ![![(1 : ℤ), 1], ![1, 2]]).det ^ 3 •
      symPowMat 3 (Matrix.of ![![(1 : ℤ), 1], ![1, 2]]) = _
    rw [hdet, one_pow, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symPowMat, Finset.sum_range_succ, Nat.choose]
  · have hdet : (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).det = 1 := by
      rw [Matrix.det_fin_two]; norm_num
    change (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).det ^ 3 •
      symPowMat 3 (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]) = _
    rw [hdet, one_pow, one_smul]
    ext i j
    rw [symPowMat_weylS]
    fin_cases i <;> fin_cases j <;> simp
  · funext i
    fin_cases i <;> rfl

/-- **Weight `(10, 3)` (`m = 4`, `dim = 8`) exact $\mathrm{Sym}^7 \otimes \det^3$ realization**:
dimension `8`, exact diagonal action $\mathrm{diag}(a^{10 - i} b^{3 + i})_{i = 0}^7$, Weyl $S$
antidiagonal formula, central negation $-I_8$, Hodge--Tate profile `(0, 1, 9, 10)`, and Tsushima
Weyl-volume value `720`. -/
theorem symPowDetMat_m4_ground :
    Module.finrank ℂ (SymPowVec 4) = 8 ∧
      (∀ a b : ℤ, symPowDetMat 4 (Matrix.diagonal ![a, b]) =
        Matrix.diagonal (fun i : Fin 8 ↦ a ^ (10 - i.1) * b ^ (3 + i.1))) ∧
      (∀ i j : Fin 8, symPowDetMat 4 (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]) i j =
        if i.1 + j.1 = 7 then (-1 : ℤ) ^ j.1 else 0) ∧
      symPowDetMat 4 (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) = -1 ∧
      regularHodgeTateWeights 4 = ![0, 1, 9, 10] ∧
      tsushimaWeylPoly 7 3 = 720 := by
  refine ⟨finrank_symPowVec 4, ?_, ?_, symPowDetMat_neg_one 4, ?_, by decide⟩
  · intro a b
    change (Matrix.diagonal ![a, b]).det ^ 3 • symPowMat 7 (Matrix.diagonal ![a, b]) = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two, symPowMat_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs with h
    · subst h
      have hi : i.1 ≤ 7 := Nat.lt_succ_iff.mp i.2
      have ha : 3 + (7 - i.1) = 10 - i.1 := by omega
      calc (a * b) ^ 3 * (a ^ (7 - i.1) * b ^ i.1)
          = (a ^ 3 * a ^ (7 - i.1)) * (b ^ 3 * b ^ i.1) := by ring
        _ = a ^ (10 - i.1) * b ^ (3 + i.1) := by rw [← pow_add, ← pow_add, ha]
    · simp
  · intro i j
    have hdet : (Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).det = 1 := by
      rw [Matrix.det_fin_two]; norm_num
    change ((Matrix.of ![![(0 : ℤ), -1], ![1, 0]]).det ^ 3 •
      symPowMat 7 (Matrix.of ![![(0 : ℤ), -1], ![1, 0]])) i j = _
    rw [hdet, one_pow, one_smul, symPowMat_weylS]
  · funext i
    fin_cases i <;> rfl

/-- **Sharpness witness**: the trivial (even) character
$\mathbf{1} : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$ forces every
weight-$(2m + 2, 3)$ vector-valued Siegel form on $\Gamma_B^{(2)}(N)$ to vanish identically,
whereas the odd character $-1$ on the central subgroup $\{\pm I_4\}$ admits explicit nonzero
equivariant functions for every $m \ge 1$. -/
theorem even_vs_odd_parity_sharpness (N m : ℕ) (hm : 1 ≤ m) :
    (∀ F : SiegelUpperHalfSpace2 → SymPowVec m,
      IsVecSiegelTransform m (IsGammaBorelSiegel N) (fun _ ↦ (1 : ℂ)) F →
        F = 0) ∧
    (∃ F : SiegelUpperHalfSpace2 → SymPowVec m,
      F ≠ 0 ∧
      IsVecSiegelTransform m (fun γ ↦ γ = Sp4Block.one ∨ γ = Sp4Block.negOne)
        (fun γ ↦ if γ.A 0 0 = 1 then (1 : ℂ) else -1) F) := by
  refine ⟨fun F hF ↦ (vecSiegel_odd_nebentypus_parity (N := N) (1 : (ZMod N)ˣ →* ℂˣ)
    (fun _ _ _ ↦ rfl) hF).2 (by simp), ?_⟩
  let v₀ : SymPowVec m := fun _ ↦ 1
  let F₀ : SiegelUpperHalfSpace2 → SymPowVec m := fun _ ↦ v₀
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 siegelBasePoint) ⟨0, by omega⟩
    exact one_ne_zero h
  refine ⟨F₀, hF₀_ne, fun γ hγ hsp ↦ ?_⟩
  rcases hγ with rfl | rfl
  · rw [siegelVecSlash_eq_of_eq F₀ one_map_int_real hsp isSp4Block_one_and_negOne.1,
      siegelVecSlash_one]
    funext Z
    simp
  · rw [siegelVecSlash_eq_of_eq F₀ negOne_map_int_real hsp isSp4Block_one_and_negOne.2,
      siegelVecSlash_neg_one]
    funext Z
    simp

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
