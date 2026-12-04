/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Nearly Holomorphic Differential Ring and Scalar Maass--Shimura Operators

Constructs the algebraic foundation of Maass--Shimura differential operators on genus-$2$ Siegel
modular forms over arbitrary commutative rings $R$ and $\mathbb{Q}$-algebras $K$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Formal nearly holomorphic differential ring $(R\llbracket \Lambda_2^+ \rrbracket)[u_0, u_1,
   u_2]$**: defines `MaassShimPoly R` (polynomials in the symmetric matrix entries $u_0, u_1, u_2$
   of $U = (4\pi \mathrm{Im}\, Z)^{-1}$ over formal genus-$2$ $q$-expansions), the holomorphic
   embedding `maassShimHolEmbed`, constant-term extraction `maassShimConstU`, polynomial depth
   `maassShimDepth`, determinant $\det(U) = u_0 u_2 - u_1^2$, Fourier derivations
   `maassShimQDeriv0`/`1`/`2`, and total $\mathbb{Z}$-integral arithmetic derivations
   `maassShimTheta0`/`1`/`2` representing $(2\pi i)^{-1}\partial_Z$, proving the Leibniz rule,
   pairwise commutativity $[\theta_a, \theta_b] = 0$, Jacobi determinant identities on $\det(U)$,
   depth bounds, and base-change equivariance.
2. **Scalar Maass--Shimura operators $\delta_k$ and iterated $\delta_k^{(r)}$**: defines the
   cleared-denominator $\mathbb{Z}$-integral operator `maassShimFourDelta`, the normalized scalar
   operator `maassShimDelta` (and $r$-fold iteration `maassShimDeltaIter`), the first-order vector
   operator `maassShimVecOp`, and the cofactor pairing `maassShimCofPair`, proving the twisted
   vector Leibniz rule, the genus-$2$ scalar product (Leibniz) identity, exact action on powers of
   $\det(U)$, the composition law $\delta_{k+2r}^{(s)} \circ \delta_k^{(r)} = \delta_k^{(r+s)}$,
   the Pochhammer evaluation $\delta_k^{(r)}(1) = \varepsilon_2(k, r)\det(U)^r$, the holomorphic
   constant term $\det(T) a(T)$, depth bounds, and the top-degree ($2r$) leading-term structure.

## Main definitions

* `MaassShimPoly`, `maassShimHolEmbed`, `maassShimConstU`, `maassShimDepth`, `maassShimDetU`,
  `maassShimMap`: formal nearly holomorphic $q$-expansion ring and base change.
* `maassShimQDeriv0`, `maassShimQDeriv1`, `maassShimQDeriv2`, `maassShimTheta0`,
  `maassShimTheta1`, `maassShimTheta2`: Fourier-mode and total arithmetic derivations.
* `maassShimFourDelta`, `maassShimDelta`, `maassShimDeltaIter`, `maassShimPochhammer`,
  `maassShimVecOp`, `maassShimCofPair`: scalar and first-order vector Maass--Shimura operators.

## Main results

* `maassShim_qDeriv_comm`, `maassShim_coeff_fourDetQDeriv`, `maassShim_theta_detU`,
  `maassShim_theta_comm`, `maassShim_depth_theta_le`, `maassShim_map_theta`.
* `maassShim_vecOp_mul`, `maassShim_delta_mul`, `maassShim_fourDelta_detU_pow`,
  `maassShim_delta_detU_pow`, `maassShim_deltaIter_add`, `maassShim_deltaIter_one`,
  `maassShim_constU_delta_holEmbed`, `maassShim_depth_deltaIter_le`,
  `maassShim_deltaIter_holEmbed_leading`.

## References

* H. Maass, *Siegel's Modular Forms and Dirichlet Series*, Lecture Notes in Mathematics **216**,
  Springer-Verlag, Berlin, 1971, §§16--19.
* G. Shimura, *Arithmetic of differential operators on symmetric domains*, Duke Math. J. **48**
  (1981), 813--843.
* G. Shimura, *On a class of nearly holomorphic automorphic forms*, Ann. of Math. (2) **123**
  (1986), 347--406.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs **82**, American Mathematical Society, Providence, RI, 2000, Chapters III--IV.
-/

public section

noncomputable section

open MvPolynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Formal Nearly Holomorphic Differential Ring $(R\llbracket \Lambda_2^+ \rrbracket)[U]$ -/

section FormalDifferentialRing

/-- Formal nearly holomorphic genus-$2$ $q$-expansion polynomial ring
$(R\llbracket \Lambda_2^+ \rrbracket)[u_0, u_1, u_2]$, where $u_0, u_1, u_2$ represent the
entries of $U = (4\pi \mathrm{Im}\, Z)^{-1}$. -/
abbrev MaassShimPoly (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (Fin 3) (SiegelQExp R)

/-- Canonical algebra embedding $R\llbracket \Lambda_2^+ \rrbracket \hookrightarrow
(R\llbracket \Lambda_2^+ \rrbracket)[u_0, u_1, u_2]$ of holomorphic $q$-expansions. -/
@[expose]
def maassShimHolEmbed (R : Type*) [CommRing R] : SiegelQExp R →ₐ[R] MaassShimPoly R where
  toRingHom := MvPolynomial.C
  commutes' _ := rfl

/-- Applying `maassShimHolEmbed` equals `MvPolynomial.C`. -/
theorem maassShim_holEmbed_apply {R : Type*} [CommRing R] (f : SiegelQExp R) :
    maassShimHolEmbed R f = MvPolynomial.C f := rfl

/-- Constant-term extraction $U \mapsto 0$ on `MaassShimPoly R`. -/
@[expose]
def maassShimConstU (R : Type*) [CommRing R] : MaassShimPoly R →+* SiegelQExp R :=
  MvPolynomial.constantCoeff

/-- Constant-term extraction retracts `maassShimHolEmbed`. -/
@[simp]
theorem maassShim_constU_holEmbed {R : Type*} [CommRing R] (f : SiegelQExp R) :
    maassShimConstU R (maassShimHolEmbed R f) = f :=
  MvPolynomial.constantCoeff_C (Fin 3) f

/-- `maassShimConstU` kills each indeterminate $u_i$. -/
@[simp]
theorem maassShim_constU_X {R : Type*} [CommRing R] (i : Fin 3) :
    maassShimConstU R (MvPolynomial.X i) = 0 :=
  MvPolynomial.constantCoeff_X (SiegelQExp R) i

/-- Polynomial depth (total degree in $u_0, u_1, u_2$) of a formal nearly holomorphic expansion. -/
@[expose]
def maassShimDepth {R : Type*} [CommRing R] (F : MaassShimPoly R) : ℕ :=
  F.totalDegree

/-- Holomorphic expansions have depth $0$. -/
@[simp]
theorem maassShim_depth_holEmbed {R : Type*} [CommRing R] (f : SiegelQExp R) :
    maassShimDepth (maassShimHolEmbed R f) = 0 :=
  MvPolynomial.totalDegree_C f

/-- The zero expansion has depth $0$. -/
@[simp]
theorem maassShim_depth_zero {R : Type*} [CommRing R] :
    maassShimDepth (0 : MaassShimPoly R) = 0 :=
  MvPolynomial.totalDegree_zero

/-- Determinant element $\det(U) = u_0 u_2 - u_1^2 \in (R\llbracket \Lambda_2^+
\rrbracket)[u_0, u_1, u_2]$. -/
@[expose]
def maassShimDetU (R : Type*) [CommRing R] : MaassShimPoly R :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

private lemma maassShim_totalDegree_X_le {R : Type*} [CommRing R] (i : Fin 3) :
    (MvPolynomial.X i : MaassShimPoly R).totalDegree ≤ 1 := by
  have h := MvPolynomial.totalDegree_monomial_le (R := SiegelQExp R) (Finsupp.single i 1) 1
  rw [Finsupp.sum_single_index rfl] at h
  exact h

private lemma maassShim_totalDegree_X_mul_X {R : Type*} [CommRing R] (i j : Fin 3) :
    (MvPolynomial.X i * MvPolynomial.X j : MaassShimPoly R).totalDegree ≤ 2 := by
  have h := MvPolynomial.totalDegree_mul (MvPolynomial.X i : MaassShimPoly R) (MvPolynomial.X j)
  have hi := maassShim_totalDegree_X_le (R := R) i
  have hj := maassShim_totalDegree_X_le (R := R) j; omega

private lemma maassShim_totalDegree_X_sq {R : Type*} [CommRing R] (i : Fin 3) :
    (MvPolynomial.X i ^ 2 : MaassShimPoly R).totalDegree ≤ 2 := by
  have h := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MaassShimPoly R) 2
  have hi := maassShim_totalDegree_X_le (R := R) i; omega

/-- Depth of $\det(U)$ is at most $2$. -/
theorem maassShim_depth_detU_le {R : Type*} [CommRing R] :
    maassShimDepth (maassShimDetU R) ≤ 2 :=
  le_trans (MvPolynomial.totalDegree_sub _ _)
    (max_le (maassShim_totalDegree_X_mul_X 0 2) (maassShim_totalDegree_X_sq 1))

/-- Constant-term extraction kills $\det(U)$. -/
@[simp]
theorem maassShim_constU_detU {R : Type*} [CommRing R] :
    maassShimConstU R (maassShimDetU R) = 0 := by
  simp [maassShimDetU]

/-- Base change of formal nearly holomorphic expansions along $\varphi : R \to+* S$. -/
@[expose]
def maassShimMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MaassShimPoly R →+* MaassShimPoly S :=
  MvPolynomial.map (SiegelQExp.map φ)

/-- Base change commutes with `maassShimHolEmbed`. -/
@[simp]
theorem maassShim_map_holEmbed {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : SiegelQExp R) :
    maassShimMap φ (maassShimHolEmbed R f) = maassShimHolEmbed S (SiegelQExp.map φ f) :=
  MvPolynomial.map_C (SiegelQExp.map φ) f

/-- Base change preserves each indeterminate $u_i$. -/
@[simp]
theorem maassShim_map_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 3) :
    maassShimMap φ (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X (SiegelQExp.map φ) i

/-- Base change preserves $\det(U)$. -/
@[simp]
theorem maassShim_map_detU {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    maassShimMap φ (maassShimDetU R) = maassShimDetU S := by
  simp [maassShimDetU]

private def maassShimMkQDeriv (R : Type*) [CommRing R] (w : HalfIntSym2Pos → R)
    (hw : ∀ T₁ T₂ : HalfIntSym2Pos, w (T₁ + T₂) = w T₁ + w T₂) :
    Derivation R (SiegelQExp R) (SiegelQExp R) where
  toFun F := ⟨fun T ↦ w T * F.coeff T⟩
  map_add' F G := by ext T; simp [mul_add]
  map_smul' c F := by ext T; simp only [SiegelQExp.coeff_smul, RingHom.id_apply]; ring
  map_one_eq_zero' := by
    ext T
    have hw0 : w 0 = 0 := by
      have h := hw 0 0; rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero (w 0)).symm)
    by_cases hT : T = 0
    · subst hT; simp [hw0]
    · simp [hT]
  leibniz' F G := by
    ext T
    have hswap : (G * (⟨fun T ↦ w T * F.coeff T⟩ : SiegelQExp R)).coeff T =
        ∑ p ∈ T.antidiagonal, w p.1 * F.coeff p.1 * G.coeff p.2 := by
      rw [SiegelQExp.coeff_mul]
      exact Finset.sum_nbij' Prod.swap Prod.swap
        (fun q hq ↦ HalfIntSym2Pos.mem_antidiagonal.mpr
          (add_comm q.2 q.1 ▸ HalfIntSym2Pos.mem_antidiagonal.mp hq))
        (fun q hq ↦ HalfIntSym2Pos.mem_antidiagonal.mpr
          (add_comm q.2 q.1 ▸ HalfIntSym2Pos.mem_antidiagonal.mp hq))
        (fun q _ ↦ Prod.swap_swap q) (fun q _ ↦ Prod.swap_swap q)
        (fun q _ ↦ by simp only [Prod.snd_swap, Prod.fst_swap]; ring)
    change w T * (F * G).coeff T =
      (F * (⟨fun T ↦ w T * G.coeff T⟩ : SiegelQExp R)).coeff T +
        (G * (⟨fun T ↦ w T * F.coeff T⟩ : SiegelQExp R)).coeff T
    rw [hswap, SiegelQExp.coeff_mul, SiegelQExp.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← HalfIntSym2Pos.mem_antidiagonal.mp hp, hw]; ring

/-- Formal Fourier derivation $\theta_0^{\mathrm{hol}} = \frac{1}{2\pi i}\partial_{z_0}$ on
`SiegelQExp R`, multiplying $a(T)$ by $T.n$. -/
def maassShimQDeriv0 (R : Type*) [CommRing R] :
    Derivation R (SiegelQExp R) (SiegelQExp R) :=
  maassShimMkQDeriv R (fun T ↦ (T.n : R)) fun T₁ T₂ ↦ by
    change (((T₁.n + T₂.n : ℕ) : R)) = (T₁.n : R) + (T₂.n : R); push_cast; rfl

/-- Formal Fourier derivation $\theta_1^{\mathrm{hol}} = \frac{1}{2\pi i}\partial_{z_1}$ on
`SiegelQExp R`, multiplying $a(T)$ by $T.r$. -/
def maassShimQDeriv1 (R : Type*) [CommRing R] :
    Derivation R (SiegelQExp R) (SiegelQExp R) :=
  maassShimMkQDeriv R (fun T ↦ (T.r : R)) fun T₁ T₂ ↦ by
    change (((T₁.r + T₂.r : ℤ) : R)) = (T₁.r : R) + (T₂.r : R); push_cast; rfl

/-- Formal Fourier derivation $\theta_2^{\mathrm{hol}} = \frac{1}{2\pi i}\partial_{z_2}$ on
`SiegelQExp R`, multiplying $a(T)$ by $T.m$. -/
def maassShimQDeriv2 (R : Type*) [CommRing R] :
    Derivation R (SiegelQExp R) (SiegelQExp R) :=
  maassShimMkQDeriv R (fun T ↦ (T.m : R)) fun T₁ T₂ ↦ by
    change (((T₁.m + T₂.m : ℕ) : R)) = (T₁.m : R) + (T₂.m : R); push_cast; rfl

/-- Coefficient formula for `maassShimQDeriv0`. -/
@[simp] theorem maassShim_coeff_qDeriv0 {R : Type*} [CommRing R]
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (maassShimQDeriv0 R F).coeff T = (T.n : R) * F.coeff T := by
  unfold maassShimQDeriv0 maassShimMkQDeriv; rfl

/-- Coefficient formula for `maassShimQDeriv1`. -/
@[simp] theorem maassShim_coeff_qDeriv1 {R : Type*} [CommRing R]
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (maassShimQDeriv1 R F).coeff T = (T.r : R) * F.coeff T := by
  unfold maassShimQDeriv1 maassShimMkQDeriv; rfl

/-- Coefficient formula for `maassShimQDeriv2`. -/
@[simp] theorem maassShim_coeff_qDeriv2 {R : Type*} [CommRing R]
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (maassShimQDeriv2 R F).coeff T = (T.m : R) * F.coeff T := by
  unfold maassShimQDeriv2 maassShimMkQDeriv; rfl

/-- Pairwise commutativity of the formal Fourier derivations on `SiegelQExp R`. -/
theorem maassShim_qDeriv_comm {R : Type*} [CommRing R] (F : SiegelQExp R) :
    maassShimQDeriv0 R (maassShimQDeriv1 R F) = maassShimQDeriv1 R (maassShimQDeriv0 R F) ∧
      maassShimQDeriv0 R (maassShimQDeriv2 R F) = maassShimQDeriv2 R (maassShimQDeriv0 R F) ∧
      maassShimQDeriv1 R (maassShimQDeriv2 R F) = maassShimQDeriv2 R (maassShimQDeriv1 R F) := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext T; simp only [maassShim_coeff_qDeriv0, maassShim_coeff_qDeriv1,
    maassShim_coeff_qDeriv2]; ring)

/-- Determinant Fourier operator $(4\theta_0^{\mathrm{hol}}\theta_2^{\mathrm{hol}} -
(\theta_1^{\mathrm{hol}})^2)(F)$ multiplies $a(T)$ by $4\det(T) = T.\mathrm{disc}_4$. -/
theorem maassShim_coeff_fourDetQDeriv {R : Type*} [CommRing R]
    (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    ((4 : R) • maassShimQDeriv0 R (maassShimQDeriv2 R F) -
      maassShimQDeriv1 R (maassShimQDeriv1 R F)).coeff T = (T.disc4 : R) * F.coeff T := by
  simp only [SiegelQExp.coeff_sub, SiegelQExp.coeff_smul, maassShim_coeff_qDeriv0,
    maassShim_coeff_qDeriv1, maassShim_coeff_qDeriv2]
  have hdR : (T.disc4 : R) = 4 * (T.n : R) * (T.m : R) - (T.r : R) ^ 2 := by
    simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow] using
      congrArg (Int.cast (R := R)) T.disc4_cast
  rw [hdR]; ring

private def maassShimCoeffMapFun {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (P : MaassShimPoly R) : MaassShimPoly R :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (D (P.coeff d))

private lemma maassShimCoeffMapFun_coeff {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (P : MaassShimPoly R) (d : Fin 3 →₀ ℕ) :
    (maassShimCoeffMapFun D P).coeff d = D (P.coeff d) := by
  unfold maassShimCoeffMapFun
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro b _ hbd; simp [MvPolynomial.coeff_monomial, hbd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hd, D.map_zero]
    · intro b hb
      have hbd : b ≠ d := fun h ↦ hd (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hbd]

private def maassShimCoeffDeriv {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) :
    Derivation R (MaassShimPoly R) (MaassShimPoly R) where
  toFun := maassShimCoeffMapFun D
  map_add' P Q := MvPolynomial.ext _ _ fun d ↦ by
    rw [maassShimCoeffMapFun_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, maassShimCoeffMapFun_coeff,
      maassShimCoeffMapFun_coeff, map_add]
  map_smul' c P := MvPolynomial.ext _ _ fun d ↦ by
    rw [maassShimCoeffMapFun_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      maassShimCoeffMapFun_coeff, D.map_smul, RingHom.id_apply]
  map_one_eq_zero' := MvPolynomial.ext _ _ fun d ↦ by
    change (maassShimCoeffMapFun D 1).coeff d = (0 : MaassShimPoly R).coeff d
    rw [maassShimCoeffMapFun_coeff, MvPolynomial.coeff_one, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    split_ifs <;> simp [D.map_one_eq_zero]
  leibniz' P Q := MvPolynomial.ext _ _ fun d ↦ by
    have hswap : ∑ y ∈ Finset.antidiagonal d, Q.coeff y.1 * D (P.coeff y.2) =
        ∑ y ∈ Finset.antidiagonal d, Q.coeff y.2 * D (P.coeff y.1) :=
      Finset.sum_nbij' Prod.swap Prod.swap
        (fun y hy ↦ Finset.mem_antidiagonal.mpr (add_comm y.2 y.1 ▸ Finset.mem_antidiagonal.mp hy))
        (fun y hy ↦ Finset.mem_antidiagonal.mpr (add_comm y.2 y.1 ▸ Finset.mem_antidiagonal.mp hy))
        (fun y _ ↦ Prod.swap_swap y) (fun y _ ↦ Prod.swap_swap y) (fun _ _ ↦ rfl)
    change (maassShimCoeffMapFun D (P * Q)).coeff d =
      (P * maassShimCoeffMapFun D Q + Q * maassShimCoeffMapFun D P).coeff d
    rw [maassShimCoeffMapFun_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    simp_rw [maassShimCoeffMapFun_coeff]
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ D.leibniz _ _

private lemma maassShimCoeffDeriv_C {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (f : SiegelQExp R) :
    maassShimCoeffDeriv D (MvPolynomial.C f) = MvPolynomial.C (D f) :=
  MvPolynomial.ext _ _ fun d ↦ by
    change (maassShimCoeffMapFun D (MvPolynomial.C f)).coeff d = (MvPolynomial.C (D f)).coeff d
    rw [maassShimCoeffMapFun_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp

private lemma maassShimCoeffDeriv_X {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (i : Fin 3) :
    maassShimCoeffDeriv D (MvPolynomial.X i) = 0 :=
  MvPolynomial.ext _ _ fun d ↦ by
    change (maassShimCoeffMapFun D (MvPolynomial.X i)).coeff d = (0 : MaassShimPoly R).coeff d
    rw [maassShimCoeffMapFun_coeff, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    split_ifs <;> simp [D.map_one_eq_zero]

private lemma maassShimCoeffDeriv_totalDegree_le {R : Type*} [CommRing R]
    (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (P : MaassShimPoly R) :
    (maassShimCoeffDeriv D P).totalDegree ≤ P.totalDegree := by
  refine MvPolynomial.totalDegree_le_of_support_subset fun d hd ↦ ?_
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  intro h0; apply hd
  change (maassShimCoeffMapFun D P).coeff d = 0
  rw [maassShimCoeffMapFun_coeff, h0, D.map_zero]

private def maassShimUDeriv0 (R : Type*) [CommRing R] :
    Derivation (SiegelQExp R) (MaassShimPoly R) (MaassShimPoly R) :=
  MvPolynomial.mkDerivation (SiegelQExp R) fun
    | 0 => MvPolynomial.X 0 ^ 2 | 1 => MvPolynomial.X 0 * MvPolynomial.X 1
    | 2 => MvPolynomial.X 1 ^ 2

private def maassShimUDeriv1 (R : Type*) [CommRing R] :
    Derivation (SiegelQExp R) (MaassShimPoly R) (MaassShimPoly R) :=
  MvPolynomial.mkDerivation (SiegelQExp R) fun
    | 0 => 2 * MvPolynomial.X 0 * MvPolynomial.X 1
    | 1 => MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2
    | 2 => 2 * MvPolynomial.X 1 * MvPolynomial.X 2

private def maassShimUDeriv2 (R : Type*) [CommRing R] :
    Derivation (SiegelQExp R) (MaassShimPoly R) (MaassShimPoly R) :=
  MvPolynomial.mkDerivation (SiegelQExp R) fun
    | 0 => MvPolynomial.X 1 ^ 2 | 1 => MvPolynomial.X 1 * MvPolynomial.X 2
    | 2 => MvPolynomial.X 2 ^ 2

/-- Total arithmetic derivation $\theta_0 = \frac{1}{2\pi i}\partial_{z_0}$ on
`MaassShimPoly R`. -/
def maassShimTheta0 (R : Type*) [CommRing R] :
    Derivation R (MaassShimPoly R) (MaassShimPoly R) :=
  maassShimCoeffDeriv (maassShimQDeriv0 R) + (maassShimUDeriv0 R).restrictScalars R

/-- Total arithmetic derivation $\theta_1 = \frac{1}{2\pi i}\partial_{z_1}$ on
`MaassShimPoly R`. -/
def maassShimTheta1 (R : Type*) [CommRing R] :
    Derivation R (MaassShimPoly R) (MaassShimPoly R) :=
  maassShimCoeffDeriv (maassShimQDeriv1 R) + (maassShimUDeriv1 R).restrictScalars R

/-- Total arithmetic derivation $\theta_2 = \frac{1}{2\pi i}\partial_{z_2}$ on
`MaassShimPoly R`. -/
def maassShimTheta2 (R : Type*) [CommRing R] :
    Derivation R (MaassShimPoly R) (MaassShimPoly R) :=
  maassShimCoeffDeriv (maassShimQDeriv2 R) + (maassShimUDeriv2 R).restrictScalars R

section ThetaProps

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Action of $\theta_0$ on holomorphic $q$-expansions. -/
@[simp] theorem maassShim_theta0_holEmbed (f : SiegelQExp R) :
    maassShimTheta0 R (maassShimHolEmbed R f) = maassShimHolEmbed R (maassShimQDeriv0 R f) := by
  change maassShimCoeffDeriv (maassShimQDeriv0 R) (MvPolynomial.C f) +
      maassShimUDeriv0 R (MvPolynomial.C f) = MvPolynomial.C (maassShimQDeriv0 R f)
  rw [maassShimCoeffDeriv_C, MvPolynomial.derivation_C, add_zero]

/-- Action of $\theta_1$ on holomorphic $q$-expansions. -/
@[simp] theorem maassShim_theta1_holEmbed (f : SiegelQExp R) :
    maassShimTheta1 R (maassShimHolEmbed R f) = maassShimHolEmbed R (maassShimQDeriv1 R f) := by
  change maassShimCoeffDeriv (maassShimQDeriv1 R) (MvPolynomial.C f) +
      maassShimUDeriv1 R (MvPolynomial.C f) = MvPolynomial.C (maassShimQDeriv1 R f)
  rw [maassShimCoeffDeriv_C, MvPolynomial.derivation_C, add_zero]

/-- Action of $\theta_2$ on holomorphic $q$-expansions. -/
@[simp] theorem maassShim_theta2_holEmbed (f : SiegelQExp R) :
    maassShimTheta2 R (maassShimHolEmbed R f) = maassShimHolEmbed R (maassShimQDeriv2 R f) := by
  change maassShimCoeffDeriv (maassShimQDeriv2 R) (MvPolynomial.C f) +
      maassShimUDeriv2 R (MvPolynomial.C f) = MvPolynomial.C (maassShimQDeriv2 R f)
  rw [maassShimCoeffDeriv_C, MvPolynomial.derivation_C, add_zero]

/-- Action of $\theta_0$ on $u_0$. -/
@[simp] theorem maassShim_theta0_X0 :
    maassShimTheta0 R (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv0 R) (MvPolynomial.X 0) +
      maassShimUDeriv0 R (MvPolynomial.X 0) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 0

/-- Action of $\theta_0$ on $u_1$. -/
@[simp] theorem maassShim_theta0_X1 :
    maassShimTheta0 R (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  change maassShimCoeffDeriv (maassShimQDeriv0 R) (MvPolynomial.X 1) +
      maassShimUDeriv0 R (MvPolynomial.X 1) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 1

/-- Action of $\theta_0$ on $u_2$. -/
@[simp] theorem maassShim_theta0_X2 :
    maassShimTheta0 R (MvPolynomial.X 2) = MvPolynomial.X 1 ^ 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv0 R) (MvPolynomial.X 2) +
      maassShimUDeriv0 R (MvPolynomial.X 2) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 2

/-- Action of $\theta_1$ on $u_0$. -/
@[simp] theorem maassShim_theta1_X0 :
    maassShimTheta1 R (MvPolynomial.X 0) = 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  change maassShimCoeffDeriv (maassShimQDeriv1 R) (MvPolynomial.X 0) +
      maassShimUDeriv1 R (MvPolynomial.X 0) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 0

/-- Action of $\theta_1$ on $u_1$. -/
@[simp] theorem maassShim_theta1_X1 :
    maassShimTheta1 R (MvPolynomial.X 1) =
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv1 R) (MvPolynomial.X 1) +
      maassShimUDeriv1 R (MvPolynomial.X 1) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 1

/-- Action of $\theta_1$ on $u_2$. -/
@[simp] theorem maassShim_theta1_X2 :
    maassShimTheta1 R (MvPolynomial.X 2) = 2 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv1 R) (MvPolynomial.X 2) +
      maassShimUDeriv1 R (MvPolynomial.X 2) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 2

/-- Action of $\theta_2$ on $u_0$. -/
@[simp] theorem maassShim_theta2_X0 :
    maassShimTheta2 R (MvPolynomial.X 0) = MvPolynomial.X 1 ^ 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv2 R) (MvPolynomial.X 0) +
      maassShimUDeriv2 R (MvPolynomial.X 0) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 0

/-- Action of $\theta_2$ on $u_1$. -/
@[simp] theorem maassShim_theta2_X1 :
    maassShimTheta2 R (MvPolynomial.X 1) = MvPolynomial.X 1 * MvPolynomial.X 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv2 R) (MvPolynomial.X 1) +
      maassShimUDeriv2 R (MvPolynomial.X 1) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 1

/-- Action of $\theta_2$ on $u_2$. -/
@[simp] theorem maassShim_theta2_X2 :
    maassShimTheta2 R (MvPolynomial.X 2) = MvPolynomial.X 2 ^ 2 := by
  change maassShimCoeffDeriv (maassShimQDeriv2 R) (MvPolynomial.X 2) +
      maassShimUDeriv2 R (MvPolynomial.X 2) = _
  rw [maassShimCoeffDeriv_X, zero_add]; exact MvPolynomial.mkDerivation_X _ _ 2

/-- Jacobi determinant identities $\theta_0(\det U) = u_0 \det U$,
$\theta_1(\det U) = 2 u_1 \det U$, and $\theta_2(\det U) = u_2 \det U$. -/
theorem maassShim_theta_detU :
    maassShimTheta0 R (maassShimDetU R) = MvPolynomial.X 0 * maassShimDetU R ∧
      maassShimTheta1 R (maassShimDetU R) = 2 * MvPolynomial.X 1 * maassShimDetU R ∧
      maassShimTheta2 R (maassShimDetU R) = MvPolynomial.X 2 * maassShimDetU R := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold maassShimDetU; rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow]
     simp only [maassShim_theta0_X0, maassShim_theta0_X1, maassShim_theta0_X2,
       maassShim_theta1_X0, maassShim_theta1_X1, maassShim_theta1_X2,
       maassShim_theta2_X0, maassShim_theta2_X1, maassShim_theta2_X2,
       Nat.add_one_sub_one, pow_one, smul_eq_mul]; ring)

private lemma maassShim_comm_of_generators
    (D₁ D₂ : Derivation R (MaassShimPoly R) (MaassShimPoly R))
    (hC : ∀ f : SiegelQExp R, D₁ (D₂ (MvPolynomial.C f)) = D₂ (D₁ (MvPolynomial.C f)))
    (hX : ∀ i : Fin 3, D₁ (D₂ (MvPolynomial.X i)) = D₂ (D₁ (MvPolynomial.X i)))
    (F : MaassShimPoly R) : D₁ (D₂ F) = D₂ (D₁ F) := by
  induction F using MvPolynomial.induction_on with
  | C f => exact hC f
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [Derivation.leibniz, map_add, smul_eq_mul, hP, hX i]; ring

private lemma maassShim_deriv_two_mul
    (D : Derivation R (MaassShimPoly R) (MaassShimPoly R)) (P : MaassShimPoly R) :
    D (2 * P) = 2 * D P := by
  rw [two_mul, map_add, two_mul]

private lemma maassShim_fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Pairwise commutativity $[\theta_a, \theta_b] = 0$ on `MaassShimPoly R`. -/
theorem maassShim_theta_comm (F : MaassShimPoly R) :
    maassShimTheta0 R (maassShimTheta1 R F) = maassShimTheta1 R (maassShimTheta0 R F) ∧
      maassShimTheta0 R (maassShimTheta2 R F) = maassShimTheta2 R (maassShimTheta0 R F) ∧
      maassShimTheta1 R (maassShimTheta2 R F) = maassShimTheta2 R (maassShimTheta1 R F) := by
  refine ⟨maassShim_comm_of_generators _ _ ?_ ?_ F, maassShim_comm_of_generators _ _ ?_ ?_ F,
    maassShim_comm_of_generators _ _ ?_ ?_ F⟩
  · intro f
    change maassShimTheta0 R (maassShimTheta1 R (maassShimHolEmbed R f)) =
      maassShimTheta1 R (maassShimTheta0 R (maassShimHolEmbed R f))
    rw [maassShim_theta1_holEmbed, maassShim_theta0_holEmbed, maassShim_theta0_holEmbed,
      maassShim_theta1_holEmbed, (maassShim_qDeriv_comm f).1]
  · refine maassShim_fin3_cases ?_ ?_ ?_
    · rw [maassShim_theta1_X0, maassShim_theta0_X0, mul_assoc, maassShim_deriv_two_mul,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta0_X0, maassShim_theta0_X1,
        maassShim_theta1_X0]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    · rw [maassShim_theta1_X1, maassShim_theta0_X1, map_add, Derivation.leibniz,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta0_X0, maassShim_theta0_X1,
        maassShim_theta0_X2, maassShim_theta1_X0, maassShim_theta1_X1]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    · rw [maassShim_theta1_X2, maassShim_theta0_X2, mul_assoc, maassShim_deriv_two_mul,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta0_X1, maassShim_theta0_X2,
        maassShim_theta1_X1]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
  · intro f
    change maassShimTheta0 R (maassShimTheta2 R (maassShimHolEmbed R f)) =
      maassShimTheta2 R (maassShimTheta0 R (maassShimHolEmbed R f))
    rw [maassShim_theta2_holEmbed, maassShim_theta0_holEmbed, maassShim_theta0_holEmbed,
      maassShim_theta2_holEmbed, (maassShim_qDeriv_comm f).2.1]
  · refine maassShim_fin3_cases ?_ ?_ ?_
    · rw [maassShim_theta2_X0, maassShim_theta0_X0, Derivation.leibniz_pow, Derivation.leibniz_pow,
        maassShim_theta0_X1, maassShim_theta2_X0]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    · rw [maassShim_theta2_X1, maassShim_theta0_X1, Derivation.leibniz, Derivation.leibniz,
        maassShim_theta0_X1, maassShim_theta0_X2, maassShim_theta2_X0, maassShim_theta2_X1]
      simp only [smul_eq_mul]; ring
    · rw [maassShim_theta2_X2, maassShim_theta0_X2, Derivation.leibniz_pow, Derivation.leibniz_pow,
        maassShim_theta0_X2, maassShim_theta2_X1]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
  · intro f
    change maassShimTheta1 R (maassShimTheta2 R (maassShimHolEmbed R f)) =
      maassShimTheta2 R (maassShimTheta1 R (maassShimHolEmbed R f))
    rw [maassShim_theta2_holEmbed, maassShim_theta1_holEmbed, maassShim_theta1_holEmbed,
      maassShim_theta2_holEmbed, (maassShim_qDeriv_comm f).2.2]
  · refine maassShim_fin3_cases ?_ ?_ ?_
    · rw [maassShim_theta2_X0, maassShim_theta1_X0, mul_assoc, maassShim_deriv_two_mul,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta1_X1, maassShim_theta2_X0,
        maassShim_theta2_X1]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    · rw [maassShim_theta2_X1, maassShim_theta1_X1, map_add, Derivation.leibniz,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta1_X1, maassShim_theta1_X2,
        maassShim_theta2_X0, maassShim_theta2_X1, maassShim_theta2_X2]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
    · rw [maassShim_theta2_X2, maassShim_theta1_X2, mul_assoc, maassShim_deriv_two_mul,
        Derivation.leibniz, Derivation.leibniz_pow, maassShim_theta1_X2, maassShim_theta2_X1,
        maassShim_theta2_X2]
      simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring

private lemma maassShim_mkDerivation_totalDegree_le (f : Fin 3 → MaassShimPoly R)
    (hf : ∀ i : Fin 3, (f i).totalDegree ≤ 2) (P : MaassShimPoly R) :
    (MvPolynomial.mkDerivation (SiegelQExp R) f P).totalDegree ≤ P.totalDegree + 1 := by
  have hmon : ∀ (s : Fin 3 →₀ ℕ) (c : SiegelQExp R),
      (MvPolynomial.mkDerivation (SiegelQExp R) f (MvPolynomial.monomial s c)).totalDegree ≤
        (s.sum fun _ e ↦ e) + 1 := by
    intro s c
    change (MvPolynomial.mkDerivationₗ (SiegelQExp R) f (MvPolynomial.monomial s c)).totalDegree ≤ _
    rw [MvPolynomial.mkDerivationₗ_monomial, Finsupp.smul_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i hi ↦ ?_)
    have his : 1 ≤ s i := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hsm : (c • (MvPolynomial.monomial (s - Finsupp.single i 1) (s i : SiegelQExp R) • f i)) =
        MvPolynomial.monomial (s - Finsupp.single i 1) (c * (s i : SiegelQExp R)) * f i := by
      rw [smul_eq_mul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial]
    dsimp only; rw [hsm]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hm1 := MvPolynomial.totalDegree_monomial_le (s - Finsupp.single i 1)
      (c * (s i : SiegelQExp R))
    have hsum_sub : (s - Finsupp.single i 1).sum (fun _ ↦ id) + 1 = s.sum (fun _ e ↦ e) := by
      have hadd := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr his)
      conv_rhs => rw [← hadd]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rfl
    have hfi := hf i; omega
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs ↦ ?_)
  exact le_trans (hmon s (P.coeff s))
    (Nat.add_le_add_right (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs) 1)

/-- Each total arithmetic derivation $\theta_a$ raises depth in $U$ by at most $1$. -/
theorem maassShim_depth_theta_le (F : MaassShimPoly R) :
    maassShimDepth (maassShimTheta0 R F) ≤ maassShimDepth F + 1 ∧
      maassShimDepth (maassShimTheta1 R F) ≤ maassShimDepth F + 1 ∧
      maassShimDepth (maassShimTheta2 R F) ≤ maassShimDepth F + 1 := by
  have haux : ∀ (D : Derivation R (SiegelQExp R) (SiegelQExp R)) (f : Fin 3 → MaassShimPoly R),
      (∀ i, (f i).totalDegree ≤ 2) →
      maassShimDepth (maassShimCoeffDeriv D F + MvPolynomial.mkDerivation (SiegelQExp R) f F) ≤
        maassShimDepth F + 1 := fun D f hf ↦
    le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (maassShimCoeffDeriv_totalDegree_le D F) (Nat.le_succ _))
        (maassShim_mkDerivation_totalDegree_le f hf F))
  refine ⟨haux _ _ fun i ↦ ?_, haux _ _ fun i ↦ ?_, haux _ _ fun i ↦ ?_⟩
  · fin_cases i <;> dsimp only
    · exact maassShim_totalDegree_X_sq 0
    · exact maassShim_totalDegree_X_mul_X 0 1
    · exact maassShim_totalDegree_X_sq 1
  · fin_cases i <;> dsimp only
    · rw [mul_assoc, show (2 : MaassShimPoly R) * (MvPolynomial.X 0 * MvPolynomial.X 1) =
        (2 : R) • (MvPolynomial.X 0 * MvPolynomial.X 1) by rw [Algebra.smul_def, map_ofNat]]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (maassShim_totalDegree_X_mul_X 0 1)
    · exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (maassShim_totalDegree_X_mul_X 0 2) (maassShim_totalDegree_X_sq 1))
    · rw [mul_assoc, show (2 : MaassShimPoly R) * (MvPolynomial.X 1 * MvPolynomial.X 2) =
        (2 : R) • (MvPolynomial.X 1 * MvPolynomial.X 2) by rw [Algebra.smul_def, map_ofNat]]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (maassShim_totalDegree_X_mul_X 1 2)
  · fin_cases i <;> dsimp only
    · exact maassShim_totalDegree_X_sq 1
    · exact maassShim_totalDegree_X_mul_X 1 2
    · exact maassShim_totalDegree_X_sq 2

/-- Base-change equivariance of $\theta_0, \theta_1, \theta_2$ along $\varphi : R \to+* S$. -/
theorem maassShim_map_theta (φ : R →+* S) (F : MaassShimPoly R) :
    maassShimMap φ (maassShimTheta0 R F) = maassShimTheta0 S (maassShimMap φ F) ∧
      maassShimMap φ (maassShimTheta1 R F) = maassShimTheta1 S (maassShimMap φ F) ∧
      maassShimMap φ (maassShimTheta2 R F) = maassShimTheta2 S (maassShimMap φ F) := by
  have haux : ∀ (DR : Derivation R (MaassShimPoly R) (MaassShimPoly R))
      (DS : Derivation S (MaassShimPoly S) (MaassShimPoly S)),
      (∀ f, maassShimMap φ (DR (MvPolynomial.C f)) = DS (MvPolynomial.C (SiegelQExp.map φ f))) →
      (∀ i : Fin 3, maassShimMap φ (DR (MvPolynomial.X i)) = DS (MvPolynomial.X i)) →
      maassShimMap φ (DR F) = DS (maassShimMap φ F) := by
    intro DR DS hC hX
    induction F using MvPolynomial.induction_on with
    | C f => simpa [maassShimMap] using hC f
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, maassShim_map_X, hP, hX i]
  refine ⟨haux _ _ ?_ (fun i ↦ by fin_cases i <;> simp [maassShimMap]),
    haux _ _ ?_ (fun i ↦ by fin_cases i <;> simp [maassShimMap]),
    haux _ _ ?_ (fun i ↦ by fin_cases i <;> simp [maassShimMap])⟩
  · intro f; change maassShimMap φ (maassShimTheta0 R (maassShimHolEmbed R f)) = _
    rw [maassShim_theta0_holEmbed, maassShim_map_holEmbed]
    change _ = maassShimTheta0 S (maassShimHolEmbed S (SiegelQExp.map φ f))
    rw [maassShim_theta0_holEmbed]; congr 1; ext T; simp [SiegelQExp.coeff_map]
  · intro f; change maassShimMap φ (maassShimTheta1 R (maassShimHolEmbed R f)) = _
    rw [maassShim_theta1_holEmbed, maassShim_map_holEmbed]
    change _ = maassShimTheta1 S (maassShimHolEmbed S (SiegelQExp.map φ f))
    rw [maassShim_theta1_holEmbed]; congr 1; ext T; simp [SiegelQExp.coeff_map]
  · intro f; change maassShimMap φ (maassShimTheta2 R (maassShimHolEmbed R f)) = _
    rw [maassShim_theta2_holEmbed, maassShim_map_holEmbed]
    change _ = maassShimTheta2 S (maassShimHolEmbed S (SiegelQExp.map φ f))
    rw [maassShim_theta2_holEmbed]; congr 1; ext T; simp [SiegelQExp.coeff_map]

end ThetaProps

end FormalDifferentialRing

/-! ### 2. Scalar Maass--Shimura Operators $\delta_k$ and Iterated $\delta_k^{(r)}$ -/

section ScalarMaassShimura

/-- Cleared-denominator $\mathbb{Z}$-integral scalar Maass--Shimura operator $4\delta_k$ over any
commutative ring $R$. -/
@[expose]
def maassShimFourDelta (R : Type*) [CommRing R] (k : R) :
    MaassShimPoly R →ₗ[R] MaassShimPoly R where
  toFun F :=
    (4 : R) • maassShimTheta0 R (maassShimTheta2 R F) -
      maassShimTheta1 R (maassShimTheta1 R F) -
      (2 * (2 * k - 1)) • (MvPolynomial.X 2 * maassShimTheta0 R F -
        MvPolynomial.X 1 * maassShimTheta1 R F + MvPolynomial.X 0 * maassShimTheta2 R F) +
      (2 * k * (2 * k - 1)) • (maassShimDetU R * F)
  map_add' F G := by simp only [map_add, mul_add, smul_add, smul_sub]; abel
  map_smul' c F := by
    simp only [Derivation.map_smul, mul_smul_comm, smul_add, smul_sub, RingHom.id_apply]
    simp_rw [smul_comm (4 : R) c, smul_comm (2 * (2 * k - 1)) c, smul_comm (2 * k * (2 * k - 1)) c]

/-- Normalized scalar Maass--Shimura weight-raising operator $\delta_k : N_k \to N_{k+2}$ over any
commutative ring $K$ with $2$ invertible. -/
@[expose]
def maassShimDelta (K : Type*) [CommRing K] [Invertible (2 : K)] (k : K) :
    MaassShimPoly K →ₗ[K] MaassShimPoly K :=
  (⅟(2 : K) ^ 2) • maassShimFourDelta K k

/-- Clearing the denominator $4$ recovers `maassShimFourDelta`. -/
theorem maassShim_four_smul_delta {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (F : MaassShimPoly K) :
    (4 : K) • maassShimDelta K k F = maassShimFourDelta K k F := by
  change (4 : K) • ((⅟(2 : K) ^ 2) • maassShimFourDelta K k F) = _
  rw [smul_smul]
  have h4 : (4 : K) * ⅟(2 : K) ^ 2 = 1 := by
    calc (4 : K) * ⅟(2 : K) ^ 2 = ((2 : K) * ⅟(2 : K)) * ((2 : K) * ⅟(2 : K)) := by ring
      _ = 1 := by rw [mul_invOf_self, mul_one]
  rw [h4, one_smul]

private lemma maassShim_invOf_two_eq {K : Type*} [CommRing K] [Algebra ℚ K] [Invertible (2 : K)] :
    ⅟(2 : K) = algebraMap ℚ K (1 / 2) := by
  apply invOf_eq_right_inv
  rw [show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], ← map_mul]
  norm_num

/-- Explicit expanded formula for `maassShimDelta` over any $\mathbb{Q}$-algebra $K$. -/
theorem maassShim_delta_eq {K : Type*} [CommRing K] [Algebra ℚ K] [Invertible (2 : K)]
    (k : K) (F : MaassShimPoly K) :
    maassShimDelta K k F =
      maassShimTheta0 K (maassShimTheta2 K F) -
        algebraMap ℚ K (1 / 4) • maassShimTheta1 K (maassShimTheta1 K F) -
        (k - algebraMap ℚ K (1 / 2)) • (MvPolynomial.X 2 * maassShimTheta0 K F -
          MvPolynomial.X 1 * maassShimTheta1 K F + MvPolynomial.X 0 * maassShimTheta2 K F) +
        (k * (k - algebraMap ℚ K (1 / 2))) • (maassShimDetU K * F) := by
  have h4inv : ⅟(2 : K) ^ 2 = algebraMap ℚ K (1 / 4) := by
    rw [maassShim_invOf_two_eq, ← map_pow]; norm_num
  have hq1 : algebraMap ℚ K (1 / 4) * (4 : K) = 1 := by
    rw [show (4 : K) = algebraMap ℚ K 4 by rw [map_ofNat], ← map_mul]; norm_num
  have hq2 : algebraMap ℚ K (1 / 4) * 2 = algebraMap ℚ K (1 / 2) := by
    rw [show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], ← map_mul]; norm_num
  have hq3 : algebraMap ℚ K (1 / 2) * 2 = 1 := by
    rw [show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], ← map_mul]; norm_num
  change (⅟(2 : K) ^ 2) • maassShimFourDelta K k F = _
  rw [h4inv]; unfold maassShimFourDelta
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_sub, smul_smul, hq1, one_smul]
  have h2 : algebraMap ℚ K (1 / 4) * (2 * (2 * k - 1)) = k - algebraMap ℚ K (1 / 2) := by
    calc algebraMap ℚ K (1 / 4) * (2 * (2 * k - 1))
        = (algebraMap ℚ K (1 / 4) * 2) * (2 * k - 1) := by ring
      _ = (algebraMap ℚ K (1 / 2) * 2) * k - algebraMap ℚ K (1 / 2) := by rw [hq2]; ring
      _ = k - algebraMap ℚ K (1 / 2) := by rw [hq3, one_mul]
  rw [show algebraMap ℚ K (1 / 4) * (2 * k * (2 * k - 1)) =
    k * (algebraMap ℚ K (1 / 4) * (2 * (2 * k - 1))) by ring, h2]

/-- First-order vector-valued Maass--Shimura operator $\mathbf{D}_k : N_k \to N_{(k+2, k)}$
taking values in $\mathrm{Sym}_2 \simeq \mathrm{Fin}\, 3 \to \mathrm{MaassShimPoly}\, K$. -/
@[expose]
def maassShimVecOp (K : Type*) [CommRing K] [Invertible (2 : K)] (k : K) :
    MaassShimPoly K →ₗ[K] (Fin 3 → MaassShimPoly K) where
  toFun F
    | 0 => maassShimTheta0 K F - k • (MvPolynomial.X 0 * F)
    | 1 => ⅟(2 : K) • maassShimTheta1 K F - k • (MvPolynomial.X 1 * F)
    | 2 => maassShimTheta2 K F - k • (MvPolynomial.X 2 * F)
  map_add' F G := by
    funext i; fin_cases i <;> dsimp only <;>
      simp only [Pi.add_apply, map_add, mul_add, smul_add] <;> abel
  map_smul' c F := by
    funext i; fin_cases i <;> dsimp only <;>
      simp only [Pi.smul_apply, Derivation.map_smul, mul_smul_comm, smul_sub, RingHom.id_apply]
    · rw [smul_comm k c]
    · rw [smul_comm (⅟(2 : K)) c, smul_comm k c]
    · rw [smul_comm k c]

/-- Polarized determinant (cofactor) bilinear pairing on symmetric $2 \times 2$ matrices. -/
@[expose]
def maassShimCofPair {A : Type*} [CommRing A] (a b : Fin 3 → A) : A :=
  a 0 * b 2 + a 2 * b 0 - 2 * (a 1 * b 1)

/-- First-order vector Maass--Shimura twisted Leibniz rule:
$\mathbf{D}_{k_1 + k_2}(F G) = (\mathbf{D}_{k_1} F) G + F (\mathbf{D}_{k_2} G)$. -/
theorem maassShim_vecOp_mul {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k₁ k₂ : K) (F G : MaassShimPoly K) (i : Fin 3) :
    maassShimVecOp K (k₁ + k₂) (F * G) i =
      maassShimVecOp K k₁ F i * G + F * maassShimVecOp K k₂ G i := by
  fin_cases i <;> dsimp only [maassShimVecOp, LinearMap.coe_mk, AddHom.coe_mk] <;>
    simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def, map_add] <;> ring

/-- **Genus-$2$ Scalar Maass--Shimura Product (Leibniz) Rule**:
$\delta_{k_1 + k_2}(F G) = \delta_{k_1}(F) G + F \delta_{k_2}(G) +
\mathrm{cofPair}(\mathbf{D}_{k_1} F, \mathbf{D}_{k_2} G)$. -/
theorem maassShim_delta_mul {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k₁ k₂ : K) (F G : MaassShimPoly K) :
    maassShimDelta K (k₁ + k₂) (F * G) =
      maassShimDelta K k₁ F * G + F * maassShimDelta K k₂ G +
        maassShimCofPair (maassShimVecOp K k₁ F) (maassShimVecOp K k₂ G) := by
  have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
  have h4inv : (4 : K) * ⅟(2 : K) ^ 2 = 1 := by
    calc (4 : K) * ⅟(2 : K) ^ 2 = ((2 : K) * ⅟(2 : K)) * ((2 : K) * ⅟(2 : K)) := by ring
      _ = 1 := by rw [h2, mul_one]
  suffices h4 : (4 : K) • maassShimDelta K (k₁ + k₂) (F * G) =
      (4 : K) • (maassShimDelta K k₁ F * G + F * maassShimDelta K k₂ G +
        maassShimCofPair (maassShimVecOp K k₁ F) (maassShimVecOp K k₂ G)) by
    have h' := congrArg (fun X ↦ (⅟(2 : K) ^ 2) • X) h4
    simpa only [smul_smul, mul_comm (⅟(2 : K) ^ 2) (4 : K), h4inv, one_smul] using h'
  rw [smul_add, smul_add, ← smul_mul_assoc, ← mul_smul_comm, maassShim_four_smul_delta,
    maassShim_four_smul_delta, maassShim_four_smul_delta]
  have ht02 : maassShimTheta0 K (maassShimTheta2 K (F * G)) =
      F * maassShimTheta0 K (maassShimTheta2 K G) +
        maassShimTheta0 K F * maassShimTheta2 K G + maassShimTheta2 K F * maassShimTheta0 K G +
        G * maassShimTheta0 K (maassShimTheta2 K F) := by
    simp only [Derivation.leibniz, map_add, smul_eq_mul]; ring
  have ht11 : maassShimTheta1 K (maassShimTheta1 K (F * G)) =
      F * maassShimTheta1 K (maassShimTheta1 K G) +
        2 * (maassShimTheta1 K F * maassShimTheta1 K G) +
        G * maassShimTheta1 K (maassShimTheta1 K F) := by
    simp only [Derivation.leibniz, map_add, smul_eq_mul]; ring
  have h2C : (2 : MaassShimPoly K) * algebraMap K (MaassShimPoly K) (⅟(2 : K)) = 1 := by
    rw [← map_ofNat (algebraMap K (MaassShimPoly K)) 2, ← map_mul, h2, map_one]
  unfold maassShimFourDelta maassShimCofPair maassShimVecOp
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [ht02, ht11]
  simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def, map_mul, map_sub, map_add,
    map_ofNat, map_one]
  rw [show maassShimDetU K = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 from rfl]
  linear_combination
    2 * (2 * algebraMap K (MaassShimPoly K) (⅟(2 : K)) + 1) *
      maassShimTheta1 K F * maassShimTheta1 K G * h2C -
    4 * algebraMap K (MaassShimPoly K) k₁ * MvPolynomial.X 1 * F * maassShimTheta1 K G * h2C -
    4 * algebraMap K (MaassShimPoly K) k₂ * MvPolynomial.X 1 * G * maassShimTheta1 K F * h2C

/-- Exact action of $4\delta_k$ on powers $\det(U)^s$. -/
theorem maassShim_fourDelta_detU_pow {R : Type*} [CommRing R] (k : R) (s : ℕ) :
    maassShimFourDelta R k (maassShimDetU R ^ s) =
      (2 * (k - (s : R)) * (2 * (k - (s : R)) - 1)) • maassShimDetU R ^ (s + 1) := by
  obtain ⟨hd0, hd1, hd2⟩ := maassShim_theta_detU (R := R)
  have hpow : ∀ (D : Derivation R (MaassShimPoly R) (MaassShimPoly R)) (w : MaassShimPoly R),
      D (maassShimDetU R) = w * maassShimDetU R →
      D (maassShimDetU R ^ s) = (s : R) • (w * maassShimDetU R ^ s) := by
    intro D w hw
    cases s with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow, hw, Nat.add_one_sub_one]
      simp only [smul_eq_mul, Algebra.smul_def, map_natCast, eq_natCast, pow_succ]
      ring
  have hθ0 := hpow (maassShimTheta0 R) (MvPolynomial.X 0) hd0
  have hθ1 := hpow (maassShimTheta1 R) (2 * MvPolynomial.X 1) hd1
  have hθ2 := hpow (maassShimTheta2 R) (MvPolynomial.X 2) hd2
  have hθ02 : maassShimTheta0 R (maassShimTheta2 R (maassShimDetU R ^ s)) =
      (s : R) • ((MvPolynomial.X 1 ^ 2 + (s : R) • (MvPolynomial.X 0 * MvPolynomial.X 2)) *
        maassShimDetU R ^ s) := by
    rw [hθ2, Derivation.map_smul, Derivation.leibniz, hθ0, maassShim_theta0_X2]
    simp only [smul_eq_mul, Algebra.smul_def]; ring
  have hθ11 : maassShimTheta1 R (maassShimTheta1 R (maassShimDetU R ^ s)) =
      (2 * (s : R)) • (((MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2) +
        (2 * (s : R)) • MvPolynomial.X 1 ^ 2) * maassShimDetU R ^ s) := by
    rw [hθ1, Derivation.map_smul, mul_assoc, maassShim_deriv_two_mul, Derivation.leibniz, hθ1,
      maassShim_theta1_X1]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_ofNat]; ring
  unfold maassShimFourDelta
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hθ02, hθ11, hθ0, hθ1, hθ2]
  simp only [Algebra.smul_def, map_mul, map_sub, map_ofNat, map_one, pow_succ]
  rw [show maassShimDetU R = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 from rfl]
  ring

/-- Exact action of $\delta_k$ on powers $\det(U)^s$:
$\delta_k(\det(U)^s) = (k - s)(k - s - \tfrac{1}{2})\det(U)^{s + 1}$. -/
theorem maassShim_delta_detU_pow {K : Type*} [CommRing K] [Algebra ℚ K] [Invertible (2 : K)]
    (k : K) (s : ℕ) :
    maassShimDelta K k (maassShimDetU K ^ s) =
      ((k - (s : K)) * (k - (s : K) - algebraMap ℚ K (1 / 2))) • maassShimDetU K ^ (s + 1) := by
  have h4inv : ⅟(2 : K) ^ 2 = algebraMap ℚ K (1 / 4) := by
    rw [maassShim_invOf_two_eq, ← map_pow]; norm_num
  change (⅟(2 : K) ^ 2) • maassShimFourDelta K k (maassShimDetU K ^ s) = _
  rw [maassShim_fourDelta_detU_pow, smul_smul, h4inv]; congr 1
  have h1 : algebraMap ℚ K (1 / 4) * 2 = algebraMap ℚ K (1 / 2) := by
    rw [show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], ← map_mul]; norm_num
  have h2 : algebraMap ℚ K (1 / 2) * 2 = 1 := by
    rw [show (2 : K) = algebraMap ℚ K 2 by rw [map_ofNat], ← map_mul]; norm_num
  calc algebraMap ℚ K (1 / 4) * (2 * (k - (s : K)) * (2 * (k - (s : K)) - 1))
      = (algebraMap ℚ K (1 / 4) * 2) * (k - (s : K)) * (2 * (k - (s : K)) - 1) := by ring
    _ = (k - (s : K)) * ((algebraMap ℚ K (1 / 2) * 2) * (k - (s : K)) -
          algebraMap ℚ K (1 / 2)) := by rw [h1]; ring
    _ = (k - (s : K)) * (k - (s : K) - algebraMap ℚ K (1 / 2)) := by rw [h2, one_mul]

/-- $r$-fold iterated scalar Maass--Shimura operator $\delta_k^{(r)}$. -/
@[expose]
def maassShimDeltaIter (K : Type*) [CommRing K] [Invertible (2 : K)] (k : K) :
    ℕ → (MaassShimPoly K →ₗ[K] MaassShimPoly K)
  | 0 => LinearMap.id
  | r + 1 => (maassShimDelta K (k + 2 * (r : K))).comp (maassShimDeltaIter K k r)

/-- Zero-th iterate is the identity. -/
@[simp] theorem maassShim_deltaIter_zero {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (F : MaassShimPoly K) :
    maassShimDeltaIter K k 0 F = F := rfl

/-- Step formula for `maassShimDeltaIter`. -/
@[simp] theorem maassShim_deltaIter_succ {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (r : ℕ) (F : MaassShimPoly K) :
    maassShimDeltaIter K k (r + 1) F =
      maassShimDelta K (k + 2 * (r : K)) (maassShimDeltaIter K k r F) := rfl

/-- Composition law $\delta_{k + 2r}^{(s)} \circ \delta_k^{(r)} = \delta_k^{(r + s)}$. -/
theorem maassShim_deltaIter_add {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (r s : ℕ) (F : MaassShimPoly K) :
    maassShimDeltaIter K (k + 2 * (r : K)) s (maassShimDeltaIter K k r F) =
      maassShimDeltaIter K k (r + s) F := by
  induction s with
  | zero => simp
  | succ t ih =>
    rw [maassShim_deltaIter_succ, ih, ← Nat.add_assoc, maassShim_deltaIter_succ]
    congr 1; push_cast; ring

/-- Maass--Shimura genus-$2$ Pochhammer factor
$\varepsilon_2(k, r) = \prod_{j=0}^{r-1} (k + j)(k + j - \tfrac{1}{2})$. -/
@[expose]
def maassShimPochhammer (K : Type*) [CommRing K] [Algebra ℚ K] (k : K) (r : ℕ) : K :=
  ∏ j ∈ Finset.range r, (k + (j : K)) * (k + (j : K) - algebraMap ℚ K (1 / 2))

/-- Zero-th Pochhammer factor equals $1$. -/
@[simp] theorem maassShim_pochhammer_zero {K : Type*} [CommRing K] [Algebra ℚ K] (k : K) :
    maassShimPochhammer K k 0 = 1 :=
  Finset.prod_range_zero _

/-- Step formula for `maassShimPochhammer`. -/
@[simp] theorem maassShim_pochhammer_succ {K : Type*} [CommRing K] [Algebra ℚ K]
    (k : K) (r : ℕ) :
    maassShimPochhammer K k (r + 1) =
      maassShimPochhammer K k r * ((k + (r : K)) * (k + (r : K) - algebraMap ℚ K (1 / 2))) :=
  Finset.prod_range_succ _ r

section ScalarTheorems

variable {R K : Type*} [CommRing R] [CommRing K]

/-- Exact Pochhammer evaluation $\delta_k^{(r)}(1) = \varepsilon_2(k, r) \det(U)^r$. -/
theorem maassShim_deltaIter_one [Algebra ℚ K] [Invertible (2 : K)] (k : K) (r : ℕ) :
    maassShimDeltaIter K k r (1 : MaassShimPoly K) =
      maassShimPochhammer K k r • maassShimDetU K ^ r := by
  induction r with
  | zero => simp [maassShimPochhammer]
  | succ m ih =>
    have hP : maassShimPochhammer K k (m + 1) =
        maassShimPochhammer K k m * ((k + (m : K)) * (k + (m : K) - algebraMap ℚ K (1 / 2))) :=
      Finset.prod_range_succ _ m
    rw [maassShim_deltaIter_succ, ih, map_smul, maassShim_delta_detU_pow, smul_smul, hP]
    congr 1; rw [show k + 2 * (m : K) - (m : K) = k + (m : K) by ring, mul_comm]

/-- Holomorphic ($U = 0$) constant term of $\delta_k(C(f))$ equals $\det(T) a(T; f)$. -/
theorem maassShim_constU_delta_holEmbed [Algebra ℚ K] [Invertible (2 : K)]
    (k : K) (f : SiegelQExp K) (T : HalfIntSym2Pos) :
    (maassShimConstU K (maassShimDelta K k (maassShimHolEmbed K f))).coeff T =
      algebraMap ℚ K (1 / 4) * (T.disc4 : K) * f.coeff T := by
  have hconst_alg : ∀ c : K,
      maassShimConstU K (algebraMap K (MaassShimPoly K) c) = algebraMap K (SiegelQExp K) c :=
    fun c ↦ MvPolynomial.constantCoeff_C (Fin 3) (algebraMap K (SiegelQExp K) c)
  have hU : maassShimConstU K (maassShimDelta K k (maassShimHolEmbed K f)) =
      algebraMap ℚ K (1 / 4) • ((4 : K) • maassShimQDeriv0 K (maassShimQDeriv2 K f) -
        maassShimQDeriv1 K (maassShimQDeriv1 K f)) := by
    rw [maassShim_delta_eq, maassShim_theta2_holEmbed, maassShim_theta0_holEmbed,
      maassShim_theta1_holEmbed, maassShim_theta1_holEmbed, maassShim_theta0_holEmbed]
    simp only [map_add, map_sub, map_mul, Algebra.smul_def, map_ofNat, maassShim_constU_X,
      maassShim_constU_detU, maassShim_constU_holEmbed, hconst_alg, zero_mul, sub_zero, add_zero,
      mul_zero]
    rw [← Algebra.smul_def, ← Algebra.smul_def, smul_sub]
    have h1 : algebraMap ℚ K (1 / 4) * (4 : K) = 1 := by
      rw [show (4 : K) = algebraMap ℚ K 4 by rw [map_ofNat], ← map_mul]; norm_num
    have h4mul : (4 : SiegelQExp K) * maassShimQDeriv0 K (maassShimQDeriv2 K f) =
        (4 : K) • maassShimQDeriv0 K (maassShimQDeriv2 K f) := by
      rw [Algebra.smul_def, map_ofNat]
    rw [h4mul, smul_smul, h1, one_smul]
  rw [hU, SiegelQExp.coeff_smul, maassShim_coeff_fourDetQDeriv, mul_assoc]

/-- Depth bound for `maassShimFourDelta`: raises depth by at most $2$. -/
theorem maassShim_depth_fourDelta_le (k : R) (F : MaassShimPoly R) :
    maassShimDepth (maassShimFourDelta R k F) ≤ maassShimDepth F + 2 := by
  have hXmul : ∀ (i : Fin 3) (P : MaassShimPoly R),
      (MvPolynomial.X i * P).totalDegree ≤ P.totalDegree + 1 := fun i P ↦ by
    have hi := maassShim_totalDegree_X_le (R := R) i
    have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X i) P; omega
  have hθ := maassShim_depth_theta_le F
  have h02 := le_trans (maassShim_depth_theta_le (maassShimTheta2 R F)).1
    (Nat.add_le_add_right hθ.2.2 1)
  have h11 := le_trans (maassShim_depth_theta_le (maassShimTheta1 R F)).2.1
    (Nat.add_le_add_right hθ.2.1 1)
  have hdetF : (maassShimDetU R * F).totalDegree ≤ F.totalDegree + 2 := by
    have hd : (maassShimDetU R).totalDegree ≤ 2 := maassShim_depth_detU_le
    have hm := MvPolynomial.totalDegree_mul (maassShimDetU R) F; omega
  unfold maassShimDepth maassShimFourDelta; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
      (le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_smul_le _ _) h02) h11))
      (le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (hXmul 2 _) (Nat.add_le_add_right hθ.1 1))
            (le_trans (hXmul 1 _) (Nat.add_le_add_right hθ.2.1 1))))
          (le_trans (hXmul 0 _) (Nat.add_le_add_right hθ.2.2 1)))))))
      (le_trans (MvPolynomial.totalDegree_smul_le _ _) hdetF))

/-- Depth bound for `maassShimDelta`: raises depth by at most $2$. -/
theorem maassShim_depth_delta_le [Invertible (2 : K)] (k : K) (F : MaassShimPoly K) :
    maassShimDepth (maassShimDelta K k F) ≤ maassShimDepth F + 2 :=
  le_trans (MvPolynomial.totalDegree_smul_le _ _) (maassShim_depth_fourDelta_le k F)

/-- Depth bound for $r$-fold iterated `maassShimDeltaIter`: raises depth by at most $2r$. -/
theorem maassShim_depth_deltaIter_le [Invertible (2 : K)] (k : K) (r : ℕ) (F : MaassShimPoly K) :
    maassShimDepth (maassShimDeltaIter K k r F) ≤ maassShimDepth F + 2 * r := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [maassShim_deltaIter_succ]
    exact le_trans (maassShim_depth_delta_le _ _) (by omega)

/-- Leading top-degree ($2r$) decomposition of $\delta_k^{(r)}(C(f))$:
there exists $R_{\mathrm{rem}}$ of depth $< 2r$ (and $0$ if $r = 0$) such that
$\delta_k^{(r)}(C(f)) = \varepsilon_2(k, r) \det(U)^r C(f) + R_{\mathrm{rem}}$. -/
theorem maassShim_deltaIter_holEmbed_leading [Algebra ℚ K] [Invertible (2 : K)]
    (k : K) (r : ℕ) (f : SiegelQExp K) :
    ∃ Rrem : MaassShimPoly K,
      maassShimDeltaIter K k r (maassShimHolEmbed K f) =
        maassShimPochhammer K k r • (maassShimDetU K ^ r * maassShimHolEmbed K f) + Rrem ∧
      (r = 0 → Rrem = 0) ∧ (0 < r → maassShimDepth Rrem < 2 * r) := by
  have hstep : ∀ (w : K) (s : ℕ) (g : SiegelQExp K),
      ∃ rem : MaassShimPoly K,
        maassShimDelta K w (maassShimDetU K ^ s * maassShimHolEmbed K g) =
          ((w - (s : K)) * (w - (s : K) - algebraMap ℚ K (1 / 2))) •
            (maassShimDetU K ^ (s + 1) * maassShimHolEmbed K g) + rem ∧
          maassShimDepth rem ≤ 2 * s + 1 := by
    intro w s g
    have hmul := maassShim_delta_mul w 0 (maassShimDetU K ^ s) (maassShimHolEmbed K g)
    rw [add_zero, maassShim_delta_detU_pow] at hmul
    refine ⟨maassShimDetU K ^ s * maassShimDelta K 0 (maassShimHolEmbed K g) +
      maassShimCofPair (maassShimVecOp K w (maassShimDetU K ^ s))
        (maassShimVecOp K 0 (maassShimHolEmbed K g)), by rw [hmul, smul_mul_assoc]; abel, ?_⟩
    have hdet_s : (maassShimDetU K ^ s).totalDegree ≤ 2 * s := by
      calc (maassShimDetU K ^ s).totalDegree
          ≤ s * (maassShimDetU K).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ s * 2 := Nat.mul_le_mul_left s maassShim_depth_detU_le
        _ = 2 * s := Nat.mul_comm _ _
    have hXC : ∀ (i : Fin 3) (h : SiegelQExp K),
        (MvPolynomial.X i * maassShimHolEmbed K h).totalDegree ≤ 1 := fun i h ↦ by
      rw [maassShim_holEmbed_apply]
      have hi := maassShim_totalDegree_X_le (R := K) i
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X i) (MvPolynomial.C h)
      rw [MvPolynomial.totalDegree_C, add_zero] at hm; omega
    have hd0_deg : (maassShimDelta K 0 (maassShimHolEmbed K g)).totalDegree ≤ 1 := by
      rw [maassShim_delta_eq]
      simp only [maassShim_theta2_holEmbed, maassShim_theta0_holEmbed, maassShim_theta1_holEmbed,
        zero_sub, zero_mul, zero_smul, add_zero, neg_smul, sub_neg_eq_add]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp [maassShim_holEmbed_apply])
          (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by simp [maassShim_holEmbed_apply]))))
        (le_trans (MvPolynomial.totalDegree_smul_le _ _)
          (le_trans (MvPolynomial.totalDegree_add _ _)
            (max_le (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (hXC 2 _) (hXC 1 _)))
              (hXC 0 _)))))
    have hvec0 : ∀ i : Fin 3, (maassShimVecOp K 0 (maassShimHolEmbed K g) i).totalDegree = 0 := by
      intro i; fin_cases i <;> dsimp only [maassShimVecOp, LinearMap.coe_mk, AddHom.coe_mk]
      · rw [zero_smul, sub_zero, maassShim_theta0_holEmbed, maassShim_holEmbed_apply,
          MvPolynomial.totalDegree_C]
      · simp only [zero_smul, sub_zero, maassShim_theta1_holEmbed]
        exact Nat.eq_zero_of_le_zero
          (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by simp [maassShim_holEmbed_apply]))
      · rw [zero_smul, sub_zero, maassShim_theta2_holEmbed, maassShim_holEmbed_apply,
          MvPolynomial.totalDegree_C]
    have hvecw : ∀ i : Fin 3,
        (maassShimVecOp K w (maassShimDetU K ^ s) i).totalDegree ≤ 2 * s + 1 := by
      intro i
      have hXi : ∀ j : Fin 3, (MvPolynomial.X j * maassShimDetU K ^ s).totalDegree ≤ 2 * s + 1 :=
        fun j ↦ by
          have hj := maassShim_totalDegree_X_le (R := K) j
          have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X j) (maassShimDetU K ^ s); omega
      have hθs := maassShim_depth_theta_le (maassShimDetU K ^ s)
      fin_cases i <;> dsimp only [maassShimVecOp, LinearMap.coe_mk, AddHom.coe_mk]
      · exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans hθs.1 (Nat.add_le_add_right hdet_s 1))
            (le_trans (MvPolynomial.totalDegree_smul_le _ _) (hXi 0)))
      · exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (MvPolynomial.totalDegree_smul_le _ _)
            (le_trans hθs.2.1 (Nat.add_le_add_right hdet_s 1)))
            (le_trans (MvPolynomial.totalDegree_smul_le _ _) (hXi 1)))
      · exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans hθs.2.2 (Nat.add_le_add_right hdet_s 1))
            (le_trans (MvPolynomial.totalDegree_smul_le _ _) (hXi 2)))
    have hpair : (maassShimCofPair (maassShimVecOp K w (maassShimDetU K ^ s))
        (maassShimVecOp K 0 (maassShimHolEmbed K g))).totalDegree ≤ 2 * s + 1 := by
      have hm : ∀ i j : Fin 3, (maassShimVecOp K w (maassShimDetU K ^ s) i *
          maassShimVecOp K 0 (maassShimHolEmbed K g) j).totalDegree ≤ 2 * s + 1 := fun i j ↦
        le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [hvec0 j, add_zero]; exact hvecw i)
      unfold maassShimCofPair
      refine le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hm 0 2) (hm 2 0))) ?_)
      have h2sm : (2 : MaassShimPoly K) * (maassShimVecOp K w (maassShimDetU K ^ s) 1 *
          maassShimVecOp K 0 (maassShimHolEmbed K g) 1) =
          (2 : K) • (maassShimVecOp K w (maassShimDetU K ^ s) 1 *
            maassShimVecOp K 0 (maassShimHolEmbed K g) 1) := by
        rw [Algebra.smul_def, map_ofNat]
      rw [h2sm]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (hm 1 1)
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)) hpair)
  induction r with
  | zero => exact ⟨0, by simp [maassShimPochhammer], fun _ ↦ rfl, fun h ↦ by omega⟩
  | succ m ih =>
    obtain ⟨Rprev, heq_prev, h0_prev, hlt_prev⟩ := ih
    obtain ⟨rem, hrem_eq, hrem_deg⟩ := hstep (k + 2 * (m : K)) m f
    refine ⟨maassShimPochhammer K k m • rem + maassShimDelta K (k + 2 * (m : K)) Rprev, ?_,
      fun h ↦ by omega, fun _ ↦ ?_⟩
    · have hP : maassShimPochhammer K k (m + 1) =
          maassShimPochhammer K k m * ((k + (m : K)) * (k + (m : K) - algebraMap ℚ K (1 / 2))) :=
        Finset.prod_range_succ _ m
      rw [maassShim_deltaIter_succ, heq_prev, map_add, map_smul, hrem_eq, smul_add, smul_smul, hP,
        show k + 2 * (m : K) - (m : K) = k + (m : K) by ring, mul_comm]; abel
    · have h1 : maassShimDepth (maassShimPochhammer K k m • rem) ≤ 2 * m + 1 :=
        le_trans (MvPolynomial.totalDegree_smul_le _ _) hrem_deg
      have h2 : maassShimDepth (maassShimDelta K (k + 2 * (m : K)) Rprev) ≤ 2 * m + 1 := by
        by_cases hm : m = 0
        · subst hm; rw [h0_prev rfl, map_zero]; simp [maassShimDepth]
        · have hlt := hlt_prev (Nat.pos_of_ne_zero hm)
          have hd := maassShim_depth_delta_le (k + 2 * (m : K)) Rprev; omega
      have hmax : maassShimDepth (maassShimPochhammer K k m • rem +
          maassShimDelta K (k + 2 * (m : K)) Rprev) ≤ 2 * m + 1 :=
        le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
      omega

end ScalarTheorems

/-- Scalar-tower coefficient extraction for `K`-action on `MaassShimPoly K`. -/
theorem maassShim_coeff_smul {K : Type*} [CommRing K] (c : K) (P : MaassShimPoly K)
    (d : Fin 3 →₀ ℕ) :
    (c • P).coeff d = c • P.coeff d := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K (SiegelQExp K) (MaassShimPoly K),
    MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, ← Algebra.smul_def]

/-- Nonvanishing of the genus-$2$ Pochhammer factor $\varepsilon_2(k - 2j, j)$ for integer weights
$k > 2j$ over any characteristic-zero field $K$. -/
theorem maassShim_pochhammer_ne_zero_of_gt_two_mul {K : Type*} [Field K] [CharZero K]
    [Algebra ℚ K] {k j : ℕ} (hk : 2 * j < k) :
    maassShimPochhammer K ((k : K) - 2 * (j : K)) j ≠ 0 := by
  have hcast : ∀ q : ℚ, q ≠ 0 → algebraMap ℚ K q ≠ 0 := fun q hq ↦
    (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hq
  have hprod : ∀ s ≤ j, maassShimPochhammer K ((k : K) - 2 * (j : K)) s ≠ 0 := by
    intro s hs; induction s with
    | zero => rw [maassShim_pochhammer_zero]; exact one_ne_zero
    | succ m ih =>
      rw [maassShim_pochhammer_succ]
      refine mul_ne_zero (ih (Nat.le_of_succ_le hs)) (mul_ne_zero ?_ ?_)
      · have hpos : (0 : ℚ) < ((k - 2 * j + m : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < k - 2 * j + m)
        rw [show (k : K) - 2 * (j : K) + (m : K) = algebraMap ℚ K ((k - 2 * j + m : ℕ) : ℚ) by
          rw [map_natCast, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]]
        exact hcast _ hpos.ne'
      · have h1 : (1 : ℚ) ≤ ((k - 2 * j + m : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 1 ≤ k - 2 * j + m)
        rw [show (k : K) - 2 * (j : K) + (m : K) - algebraMap ℚ K (1 / 2) =
            algebraMap ℚ K (((k - 2 * j + m : ℕ) : ℚ) - 1 / 2) by
          rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul,
            Nat.cast_ofNat]]
        exact hcast _ (by linarith)
  exact hprod j le_rfl

/-- Top-monomial coefficient of $\det(U)^j \cdot C(f)$ at $u_0^j u_2^j$ equals $f$. -/
theorem maassShim_coeff_detU_pow_top {R : Type*} [CommRing R] (j : ℕ) (f : SiegelQExp R) :
    (maassShimDetU R ^ j * maassShimHolEmbed R f).coeff
        (Finsupp.single 0 j + Finsupp.single 2 j) = f := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, Finsupp.single_zero, add_zero, maassShim_holEmbed_apply,
      MvPolynomial.coeff_C, ↓reduceIte]
  | succ m ih =>
    have hdet : maassShimDetU R ^ (m + 1) * maassShimHolEmbed R f =
        MvPolynomial.X 0 * (MvPolynomial.X 2 * (maassShimDetU R ^ m * maassShimHolEmbed R f)) -
        MvPolynomial.X 1 * (MvPolynomial.X 1 * (maassShimDetU R ^ m * maassShimHolEmbed R f)) := by
      rw [pow_succ, maassShimDetU]; ring
    rw [hdet, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    let d1 : Fin 3 →₀ ℕ := Finsupp.single 0 (m + 1) + Finsupp.single 2 (m + 1)
    let d2 : Fin 3 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 2 (m + 1)
    have hX1 : (MvPolynomial.X 1 * (MvPolynomial.X 1 *
        (maassShimDetU R ^ m * maassShimHolEmbed R f))).coeff d1 = 0 := by
      rw [MvPolynomial.coeff_X_mul']
      have h0 : d1 1 = 0 := by simp [d1]
      simp [h0]
    have h0mem : (0 : Fin 3) ∈ d1.support := Finsupp.mem_support_iff.mpr (by simp [d1])
    have hsub0 : d1 - Finsupp.single 0 1 = d2 :=
      Finsupp.ext (maassShim_fin3_cases (by simp [d1, d2]) (by simp [d1, d2]) (by simp [d1, d2]))
    have h2mem : (2 : Fin 3) ∈ d2.support := Finsupp.mem_support_iff.mpr (by simp [d2])
    have hsub2 : d2 - Finsupp.single 2 1 = Finsupp.single 0 m + Finsupp.single 2 m :=
      Finsupp.ext (maassShim_fin3_cases (by simp [d2]) (by simp [d2]) (by simp [d2]))
    change (MvPolynomial.X 0 * (MvPolynomial.X 2 *
        (maassShimDetU R ^ m * maassShimHolEmbed R f))).coeff d1 -
      (MvPolynomial.X 1 * (MvPolynomial.X 1 *
        (maassShimDetU R ^ m * maassShimHolEmbed R f))).coeff d1 = f
    rw [hX1, sub_zero, MvPolynomial.coeff_X_mul']
    simp only [h0mem, ↓reduceIte, hsub0, MvPolynomial.coeff_X_mul', h2mem, hsub2, ih]

/-- Injectivity of the iterated Maass--Shimura operator $\delta_w^{(j)} \circ C$ on holomorphic
$q$-expansions whenever $\varepsilon_2(w, j) \ne 0$. -/
theorem maassShim_deltaIter_holEmbed_injective {K : Type*} [Field K] [Algebra ℚ K]
    [Invertible (2 : K)] {w : K} {j : ℕ} (hε : maassShimPochhammer K w j ≠ 0) :
    Function.Injective
      ((maassShimDeltaIter K w j).comp (maassShimHolEmbed K).toLinearMap) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨Rrem, hlead, h0rem, hltrem⟩ := maassShim_deltaIter_holEmbed_leading w j f
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hf; rw [hlead] at hf
  let d0 : Fin 3 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 2 j
  have hcoeff := congrArg (fun P : MaassShimPoly K ↦ P.coeff d0) hf
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, maassShim_coeff_smul,
    maassShim_coeff_detU_pow_top, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hrem0 : Rrem.coeff d0 = 0 := by
    by_cases hj : j = 0
    · subst hj; rw [h0rem rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have hd0 : ∑ i ∈ d0.support, d0 i = 2 * j := by
        change d0.sum (fun _ e ↦ e) = 2 * j
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp [d0]; omega
      rw [hd0]; exact hltrem (Nat.pos_of_ne_zero hj)
  rw [hrem0, add_zero] at hcoeff
  have hinv := congrArg ((maassShimPochhammer K w j)⁻¹ • ·) hcoeff
  rwa [smul_smul, inv_mul_cancel₀ hε, one_smul, smul_zero] at hinv

private lemma maassShim_deriv_pow_mul {R : Type*} [CommRing R]
    (D : Derivation R (MaassShimPoly R) (MaassShimPoly R)) (X A : MaassShimPoly R)
    (hDX : D X = X * A) (n : ℕ) :
    D (X ^ n) = (n : R) • (X ^ n * A) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, hDX]
    simp only [smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private lemma maassShim_deriv_pow_succ {R : Type*} [CommRing R]
    (D : Derivation R (MaassShimPoly R) (MaassShimPoly R)) (X : MaassShimPoly R) (n : ℕ) :
    D (X ^ n) = match n with | 0 => 0 | m + 1 => ((m + 1 : ℕ) : R) • (X ^ m * D X) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Derivation.leibniz_pow, Nat.add_one_sub_one]
    simp only [smul_eq_mul, Algebra.smul_def, map_natCast, eq_natCast]

/-- Explicit action of the arithmetic derivations $\theta_0, \theta_1, \theta_2$ on a monomial
$f \cdot u_0^a u_1^b u_2^c \in \mathrm{MaassShimPoly}\, R$. -/
theorem maassShim_theta_monomial {R : Type*} [CommRing R] (d : Fin 3 →₀ ℕ) (f : SiegelQExp R) :
    maassShimTheta0 R (MvPolynomial.monomial d f) =
        maassShimHolEmbed R (maassShimQDeriv0 R f) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) +
          ((d 0 + d 1 : ℕ) : R) • (maassShimHolEmbed R f *
            (MvPolynomial.X 0 ^ (d 0 + 1) * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2)) +
          (match d 2 with
            | 0 => 0
            | c' + 1 => ((c' + 1 : ℕ) : R) • (maassShimHolEmbed R f *
                (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ (d 1 + 2) *
                  MvPolynomial.X 2 ^ c'))) ∧
      maassShimTheta1 R (MvPolynomial.monomial d f) =
        maassShimHolEmbed R (maassShimQDeriv1 R f) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) +
          ((2 * d 0 + d 1 + 2 * d 2 : ℕ) : R) • (maassShimHolEmbed R f *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ (d 1 + 1) * MvPolynomial.X 2 ^ d 2)) +
          (match d 1 with
            | 0 => 0
            | b' + 1 => ((b' + 1 : ℕ) : R) • (maassShimHolEmbed R f *
                (MvPolynomial.X 0 ^ (d 0 + 1) * MvPolynomial.X 1 ^ b' *
                  MvPolynomial.X 2 ^ (d 2 + 1)))) ∧
      maassShimTheta2 R (MvPolynomial.monomial d f) =
        maassShimHolEmbed R (maassShimQDeriv2 R f) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) +
          ((d 1 + d 2 : ℕ) : R) • (maassShimHolEmbed R f *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ (d 2 + 1))) +
          (match d 0 with
            | 0 => 0
            | a' + 1 => ((a' + 1 : ℕ) : R) • (maassShimHolEmbed R f *
                (MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ (d 1 + 2) *
                  MvPolynomial.X 2 ^ d 2))) := by
  have hmon : MvPolynomial.monomial d f =
      maassShimHolEmbed R f *
        (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
    rw [maassShim_holEmbed_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
    refine congrArg (fun s ↦ MvPolynomial.monomial s f)
      (Finsupp.ext (maassShim_fin3_cases (by simp) (by simp) (by simp)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hmon, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      maassShim_theta0_holEmbed,
      maassShim_deriv_pow_mul (maassShimTheta0 R) (MvPolynomial.X 0) (MvPolynomial.X 0)
        (by rw [maassShim_theta0_X0, pow_two]) (d 0),
      maassShim_deriv_pow_mul (maassShimTheta0 R) (MvPolynomial.X 1) (MvPolynomial.X 0)
        (by rw [maassShim_theta0_X1, mul_comm]) (d 1),
      maassShim_deriv_pow_succ (maassShimTheta0 R) (MvPolynomial.X 2) (d 2), maassShim_theta0_X2]
    cases d 2 <;> simp only [smul_eq_mul, Algebra.smul_def, map_natCast, Nat.cast_add,
      Nat.cast_one, map_add, map_one, pow_succ] <;> ring
  · rw [hmon, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      maassShim_theta1_holEmbed,
      maassShim_deriv_pow_mul (maassShimTheta1 R) (MvPolynomial.X 0) (2 * MvPolynomial.X 1)
        (by rw [maassShim_theta1_X0]; ring) (d 0),
      maassShim_deriv_pow_succ (maassShimTheta1 R) (MvPolynomial.X 1) (d 1), maassShim_theta1_X1,
      maassShim_deriv_pow_mul (maassShimTheta1 R) (MvPolynomial.X 2) (2 * MvPolynomial.X 1)
        (by rw [maassShim_theta1_X2]; ring) (d 2)]
    cases d 1 <;> simp only [smul_eq_mul, Algebra.smul_def, map_natCast, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_ofNat, map_one,
      pow_succ] <;> ring
  · rw [hmon, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      maassShim_theta2_holEmbed,
      maassShim_deriv_pow_succ (maassShimTheta2 R) (MvPolynomial.X 0) (d 0), maassShim_theta2_X0,
      maassShim_deriv_pow_mul (maassShimTheta2 R) (MvPolynomial.X 1) (MvPolynomial.X 2)
        (by rw [maassShim_theta2_X1]) (d 1),
      maassShim_deriv_pow_mul (maassShimTheta2 R) (MvPolynomial.X 2) (MvPolynomial.X 2)
        (by rw [maassShim_theta2_X2, pow_two]) (d 2)]
    cases d 0 <;> simp only [smul_eq_mul, Algebra.smul_def, map_natCast, Nat.cast_add,
      Nat.cast_one, map_add, map_one, pow_succ] <;> ring

end ScalarMaassShimura

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
