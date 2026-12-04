/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic

/-!
# Shimura–Andrianov Spinor and Standard Euler Polynomials for Unramified $\mathrm{GSp}_4$

Canonical algebraic, Weyl-group, formal power-series, and Arthur–Weissauer foundations of
unramified local Satake parameters and Euler factors for $\mathrm{GSp}_4$ (genus-$2$ Siegel modular
forms), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Satake parameters and Weyl group $W(C_2) \cong D_4$**: `SatakeParameters`, `similitude`,
   four `spinorRoot`s with paired similitude $\beta_0 \beta_3 = \beta_1 \beta_2 = \sigma$, five
   `standardRoot`s, reflections `weylSwap` and `weylInv`, Coxeter relations
   $s_1^2 = s_2^2 = (s_1 s_2)^4 = 1$, and root-multiset permutations.
2. **Degree-$4$ spinor polynomial $Q(s; X)$ and degree-$5$ standard polynomial $S(s; X)$**:
   `spinorPoly`, `standardPoly`, spherical Hecke eigenvalues `spinorHeckeTrace` ($T(p)$) and
   `sphericalHeckeT1P2` ($T_1(p^2)$), palindromic functional equations, $W(C_2)$-invariance, and
   symmetric/exterior-square coefficient relations.
3. **Exterior-square identity and Andrianov generating series**: exact factorization
   $\prod_{0 \le i < j \le 3} (1 - \beta_i \beta_j X) = (1 - \sigma X) S_\sigma(s; X)$, Newton
   power-sum relations, and rational numerator identity in $R⟦X⟧$.
4. **Arthur–Weissauer Satake classification**: `saitoKurokawaSatake`, `yoshidaSatake`,
   `klingenEisensteinSatake`, and `siegelEisensteinSatake`, proving Euler factorizations, Siegel
   Eisenstein trace $1 + q^{k-2} + q^{k-1} + q^{2k-3}$, Yoshida Ramanujan preservation, and
   Saito–Kurokawa Ramanujan failure for $q \ge 2$.

## Main definitions

* `SatakeParameters`, `SatakeParameters.similitude`, `SatakeParameters.spinorRoot`,
  `SatakeParameters.standardRoot`, `weylSwap`, `weylInv`.
* `spinorHeckeTrace`, `spinorQuadSymm`, `sphericalHeckeT1P2`, `standardTrace`, `spinorPoly`,
  `standardPoly`, `twistedStandardPoly`, `spinorExteriorTwoPoly`, `andrianovHeckeSeries`.
* `IsRamanujanTempered`, `ellipticEulerPoly`, `saitoKurokawaSatake`, `yoshidaSatake`,
  `klingenEisensteinSatake`, `siegelEisensteinSatake`.

## Main results

* `weylSwap_involutive`, `weylInv_involutive`, `weylSwap_weylInv_pow_four`,
  `spinorPoly_weylSwap`, `spinorPoly_weylInv`, `standardPoly_weylSwap`, `standardPoly_weylInv`.
* `spinorPoly_eq_quartic`, `spinorPoly_palindromic_eval`, `standardPoly_palindromic`,
  `spinorExteriorTwoPoly_eq_mul_twistedStandardPoly`, `andrianovHeckeSeries_mul_spinorPoly`.
* `saitoKurokawa_ramanujan_failure`, `isRamanujanTempered_yoshidaSatake`,
  `spinorHeckeTrace_siegelEisensteinSatake`.

## References

* G. Shimura, *On modular correspondences for $\mathrm{Sp}(N, \mathbf{Z})$ and their congruence
  relations*, Proc. Nat. Acad. Sci. U.S.A. **49** (1963), 824–828.
* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*, Russian
  Math. Surveys **29** (1974), no. 3, 45–116.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren **286**, Springer, Berlin,
  1987, ISBN 978-3-642-70341-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer, Berlin, 2007, ISBN 978-3-540-73323-2.

## Tags

Siegel modular forms, GSp(4), Satake parameters, spinor L-function, standard L-function, Andrianov
Euler factor, Weyl group, Saito-Kurokawa lift, Yoshida lift
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovSpinorEuler

open Polynomial
open scoped BigOperators

/-! ### 1. Unramified $\mathrm{GSp}_4$ Satake parameters and Weyl group $W(C_2) \cong D_4$ -/

/-- Unramified dual-torus Satake parameters $(\alpha_0, \alpha_1, \alpha_2) \in (R^\times)^3$ for
$\mathrm{GSp}_4$, parametrizing the maximal torus of ${}^L\mathrm{GSp}_4 = \mathrm{GSpin}_5$. -/
@[ext]
structure SatakeParameters (R : Type*) [CommRing R] where
  /-- Base spinor root $\alpha_0 \in R^\times$. -/
  α₀ : Rˣ
  /-- First relative root parameter $\alpha_1 \in R^\times$. -/
  α₁ : Rˣ
  /-- Second relative root parameter $\alpha_2 \in R^\times$. -/
  α₂ : Rˣ

section AlgebraicTheory

variable {R : Type*} [CommRing R]

/-- Similitude scalar $\sigma = \alpha_0^2 \alpha_1 \alpha_2 \in R$. -/
@[expose]
def SatakeParameters.similitude (s : SatakeParameters R) : R :=
  (s.α₀ : R) ^ 2 * (s.α₁ : R) * (s.α₂ : R)

/-- The four spinor Satake roots
$(\beta_0, \beta_1, \beta_2, \beta_3) =
(\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2)$ in $R$. -/
@[expose]
def SatakeParameters.spinorRoot (s : SatakeParameters R) : Fin 4 → R
  | 0 => (s.α₀ : R)
  | 1 => (s.α₀ : R) * (s.α₁ : R)
  | 2 => (s.α₀ : R) * (s.α₂ : R)
  | 3 => (s.α₀ : R) * (s.α₁ : R) * (s.α₂ : R)

/-- Symplectic paired-similitude relations $\beta_0 \beta_3 = \sigma$ and
$\beta_1 \beta_2 = \sigma$. -/
theorem SatakeParameters.paired_similitude (s : SatakeParameters R) :
    s.spinorRoot 0 * s.spinorRoot 3 = s.similitude ∧
      s.spinorRoot 1 * s.spinorRoot 2 = s.similitude := by
  dsimp [SatakeParameters.spinorRoot, SatakeParameters.similitude]; constructor <;> ring

/-- The five standard ($\mathrm{SO}_5$) Satake roots
$(1, \alpha_1, \alpha_1^{-1}, \alpha_2, \alpha_2^{-1})$ in $R$. -/
@[expose]
def SatakeParameters.standardRoot (s : SatakeParameters R) : Fin 5 → R
  | 0 => 1
  | 1 => (s.α₁ : R)
  | 2 => ((s.α₁⁻¹ : Rˣ) : R)
  | 3 => (s.α₂ : R)
  | 4 => ((s.α₂⁻¹ : Rˣ) : R)

/-- Unordered multiset $\{\beta_0, \beta_1, \beta_2, \beta_3\}$ of the four spinor roots. -/
@[expose]
def SatakeParameters.spinorMultiset (s : SatakeParameters R) : Multiset R :=
  ↑[s.spinorRoot 0, s.spinorRoot 1, s.spinorRoot 2, s.spinorRoot 3]

/-- Unordered multiset $\{1, \alpha_1, \alpha_1^{-1}, \alpha_2, \alpha_2^{-1}\}$ of the five
standard roots. -/
@[expose]
def SatakeParameters.standardMultiset (s : SatakeParameters R) : Multiset R :=
  ↑[s.standardRoot 0, s.standardRoot 1, s.standardRoot 2, s.standardRoot 3, s.standardRoot 4]

/-- First Weyl reflection $s_1 \in W(C_2)$, swapping $\alpha_1 \leftrightarrow \alpha_2$. -/
@[expose]
def weylSwap (s : SatakeParameters R) : SatakeParameters R := ⟨s.α₀, s.α₂, s.α₁⟩

/-- Second Weyl reflection $s_2 \in W(C_2)$, sending $\alpha_1 \mapsto \alpha_1^{-1}$ and
$\alpha_0 \mapsto \alpha_0 \alpha_1$. -/
@[expose]
def weylInv (s : SatakeParameters R) : SatakeParameters R := ⟨s.α₀ * s.α₁, s.α₁⁻¹, s.α₂⟩

/-- Coxeter relation $s_1^2 = 1$: `weylSwap` is involutive. -/
@[simp]
theorem weylSwap_involutive : Function.Involutive (weylSwap (R := R)) := fun s => by ext <;> rfl

/-- Coxeter relation $s_2^2 = 1$: `weylInv` is involutive. -/
@[simp]
theorem weylInv_involutive : Function.Involutive (weylInv (R := R)) := fun s => by
  ext <;> simp [weylInv]

/-- Dihedral Coxeter relation $(s_1 s_2)^4 = 1$ of $W(C_2) \cong D_4$. -/
theorem weylSwap_weylInv_pow_four (s : SatakeParameters R) :
    ((weylSwap (R := R) ∘ weylInv)^[4]) s = s := by
  ext <;> simp [Function.iterate_succ_apply', weylSwap, weylInv, mul_assoc, mul_left_comm, mul_comm]

/-- The reflection $s_1$ preserves `similitude`. -/
@[simp]
theorem similitude_weylSwap (s : SatakeParameters R) :
    (weylSwap s).similitude = s.similitude := by
  dsimp [weylSwap, SatakeParameters.similitude]; ring

/-- The reflection $s_2$ preserves `similitude`. -/
@[simp]
theorem similitude_weylInv (s : SatakeParameters R) :
    (weylInv s).similitude = s.similitude := by
  have h1 : (s.α₁ : R) * ((s.α₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₁
  simp only [weylInv, SatakeParameters.similitude, Units.val_mul]
  linear_combination (s.α₀ : R) ^ 2 * (s.α₁ : R) * (s.α₂ : R) * h1

private lemma spinorRoot_weylInv_eq (s : SatakeParameters R) :
    (weylInv s).spinorRoot 0 = s.spinorRoot 1 ∧ (weylInv s).spinorRoot 1 = s.spinorRoot 0 ∧
      (weylInv s).spinorRoot 2 = s.spinorRoot 3 ∧ (weylInv s).spinorRoot 3 = s.spinorRoot 2 := by
  have h1 : (s.α₁ : R) * ((s.α₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₁
  refine ⟨by simp [weylInv, SatakeParameters.spinorRoot], ?_,
    by simp [weylInv, SatakeParameters.spinorRoot, mul_assoc], ?_⟩
  · simp only [weylInv, SatakeParameters.spinorRoot, Units.val_mul]; rw [mul_assoc, h1, mul_one]
  · simp only [weylInv, SatakeParameters.spinorRoot, Units.val_mul]
    linear_combination (s.α₀ : R) * (s.α₂ : R) * h1

/-- Both Weyl generators permute the four spinor roots and the five standard roots. -/
theorem weyl_permutes_spinor_and_standard_multisets (s : SatakeParameters R) :
    (weylSwap s).spinorMultiset = s.spinorMultiset ∧
      (weylInv s).spinorMultiset = s.spinorMultiset ∧
      (weylSwap s).standardMultiset = s.standardMultiset ∧
      (weylInv s).standardMultiset = s.standardMultiset := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := spinorRoot_weylInv_eq s
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [SatakeParameters.spinorMultiset, weylSwap, SatakeParameters.spinorRoot]
    have hmul : (s.α₀ : R) * (s.α₂ : R) * (s.α₁ : R) = (s.α₀ : R) * (s.α₁ : R) * (s.α₂ : R) := by
      ring
    rw [hmul]; exact Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ [_]))
  · simp only [SatakeParameters.spinorMultiset, hi0, hi1, hi2, hi3]
    exact Multiset.coe_eq_coe.mpr ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))))
  · dsimp [SatakeParameters.standardMultiset, weylSwap, SatakeParameters.standardRoot]
    refine Multiset.coe_eq_coe.mpr (List.Perm.cons _ ?_)
    have h1 : List.Perm [(s.α₂ : R), ↑s.α₂⁻¹, ↑s.α₁, ↑s.α₁⁻¹] [↑s.α₂, ↑s.α₁, ↑s.α₂⁻¹, ↑s.α₁⁻¹] :=
      List.Perm.cons _ (List.Perm.swap _ _ [_])
    have h2 : List.Perm [(s.α₂ : R), ↑s.α₁, ↑s.α₂⁻¹, ↑s.α₁⁻¹] [↑s.α₁, ↑s.α₂, ↑s.α₁⁻¹, ↑s.α₂⁻¹] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))
    exact h1.trans (h2.trans (List.Perm.cons _ (List.Perm.swap _ _ [_])))
  · simp only [SatakeParameters.standardMultiset, weylInv, SatakeParameters.standardRoot, inv_inv]
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ _))

/-! ### 2. Shimura–Andrianov degree-$4$ spinor polynomial and degree-$5$ standard polynomial -/

/-- Spherical Hecke trace $T(p) = \beta_0 + \beta_1 + \beta_2 + \beta_3$. -/
@[expose]
def spinorHeckeTrace (s : SatakeParameters R) : R := ∑ i : Fin 4, s.spinorRoot i

/-- Quadratic elementary symmetric sum $e_2(\beta) = \sum_{0 \le i < j \le 3} \beta_i \beta_j$. -/
@[expose]
def spinorQuadSymm (s : SatakeParameters R) : R :=
  s.spinorRoot 0 * s.spinorRoot 1 + s.spinorRoot 0 * s.spinorRoot 2 +
    s.spinorRoot 0 * s.spinorRoot 3 + s.spinorRoot 1 * s.spinorRoot 2 +
    s.spinorRoot 1 * s.spinorRoot 3 + s.spinorRoot 2 * s.spinorRoot 3

/-- Spherical Hecke eigenvalue $T_1(p^2)$ for double coset $\mathrm{diag}(1, p, p^2, p)$. -/
@[expose]
def sphericalHeckeT1P2 (s : SatakeParameters R) (q : Rˣ) : R :=
  ((q⁻¹ : Rˣ) : R) * s.similitude *
      ((s.α₁ : R) + ((s.α₁⁻¹ : Rˣ) : R) + (s.α₂ : R) + ((s.α₂⁻¹ : Rˣ) : R) + 1) -
    ((q⁻¹ : Rˣ) : R) ^ 3 * s.similitude

/-- Trace $\mathrm{tr}_{\mathrm{std}}(s) = 1 + \alpha_1 + \alpha_1^{-1} + \alpha_2 + \alpha_2^{-1}$
on the $5$-dimensional standard representation. -/
@[expose]
def standardTrace (s : SatakeParameters R) : R := ∑ i : Fin 5, s.standardRoot i

/-- Shimura–Andrianov degree-$4$ spinor Euler polynomial
$Q(s; X) = \prod_{i=0}^3 (1 - \beta_i X) \in R[X]$. -/
@[expose]
noncomputable def spinorPoly (s : SatakeParameters R) : R[X] :=
  ∏ i : Fin 4, (1 - C (s.spinorRoot i) * X)

/-- Langlands degree-$5$ standard Euler polynomial
$S(s; X) = \prod_{i=0}^4 (1 - r_i X) \in R[X]$. -/
@[expose]
noncomputable def standardPoly (s : SatakeParameters R) : R[X] :=
  ∏ i : Fin 5, (1 - C (s.standardRoot i) * X)

private lemma pairwise_spinor_products (s : SatakeParameters R) :
    s.spinorRoot 0 * s.spinorRoot 1 = s.similitude * ((s.α₂⁻¹ : Rˣ) : R) ∧
      s.spinorRoot 0 * s.spinorRoot 2 = s.similitude * ((s.α₁⁻¹ : Rˣ) : R) ∧
      s.spinorRoot 0 * s.spinorRoot 3 = s.similitude ∧
      s.spinorRoot 1 * s.spinorRoot 2 = s.similitude ∧
      s.spinorRoot 1 * s.spinorRoot 3 = s.similitude * (s.α₁ : R) ∧
      s.spinorRoot 2 * s.spinorRoot 3 = s.similitude * (s.α₂ : R) := by
  have h1 : (s.α₁ : R) * ((s.α₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₁
  have h2 : (s.α₂ : R) * ((s.α₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₂
  refine ⟨?_, ?_, s.paired_similitude.1, s.paired_similitude.2, ?_, ?_⟩
  · dsimp [SatakeParameters.spinorRoot, SatakeParameters.similitude]
    linear_combination -(s.α₀ : R) ^ 2 * (s.α₁ : R) * h2
  · dsimp [SatakeParameters.spinorRoot, SatakeParameters.similitude]
    linear_combination -(s.α₀ : R) ^ 2 * (s.α₂ : R) * h1
  · dsimp [SatakeParameters.spinorRoot, SatakeParameters.similitude]; ring
  · dsimp [SatakeParameters.spinorRoot, SatakeParameters.similitude]; ring

/-- Exterior-square trace relation $e_2(\beta) = \sigma (1 + \mathrm{tr}_{\mathrm{std}}(s))$ and
spherical Hecke relation $e_2(\beta) = q \, T_1(p^2) + (1 + q^{-2}) \sigma$. -/
theorem spinorQuadSymm_eq_sphericalHeckeT1P2 (s : SatakeParameters R) (q : Rˣ) :
    spinorQuadSymm s = s.similitude * (1 + standardTrace s) ∧
      spinorQuadSymm s =
        (q : R) * sphericalHeckeT1P2 s q + (1 + ((q⁻¹ : Rˣ) : R) ^ 2) * s.similitude := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pairwise_spinor_products s
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have htr : spinorQuadSymm s = s.similitude * (1 + standardTrace s) := by
    rw [spinorQuadSymm, h01, h02, h03, h12, h13, h23, standardTrace, Fin.sum_univ_five]
    dsimp [SatakeParameters.standardRoot]; ring
  refine ⟨htr, ?_⟩
  rw [htr, sphericalHeckeT1P2, standardTrace, Fin.sum_univ_five]
  dsimp [SatakeParameters.standardRoot]
  set u : R := (s.α₁ : R) + ((s.α₁⁻¹ : Rˣ) : R) + (s.α₂ : R) + ((s.α₂⁻¹ : Rˣ) : R)
  linear_combination s.similitude * (((q⁻¹ : Rˣ) : R) ^ 2 - u) * hq - s.similitude * hq

/-- Expanded Shimura–Andrianov quartic form of the spinor Euler polynomial:
$Q(s; X) = 1 - T(p) X + e_2(\beta) X^2 - \sigma T(p) X^3 + \sigma^2 X^4$. -/
theorem spinorPoly_eq_quartic (s : SatakeParameters R) :
    spinorPoly s =
      1 - C (spinorHeckeTrace s) * X + C (spinorQuadSymm s) * X ^ 2 -
        C (s.similitude * spinorHeckeTrace s) * X ^ 3 + C (s.similitude ^ 2) * X ^ 4 := by
  obtain ⟨hp03, hp12⟩ := s.paired_similitude
  have hp03' : C (s.spinorRoot 0) * C (s.spinorRoot 3) = C s.similitude := by rw [← map_mul, hp03]
  have hp12' : C (s.spinorRoot 1) * C (s.spinorRoot 2) = C s.similitude := by rw [← map_mul, hp12]
  rw [spinorPoly, Fin.prod_univ_four, spinorHeckeTrace, Fin.sum_univ_four, spinorQuadSymm]
  simp only [map_add, map_mul, map_pow]
  set b0 := C (s.spinorRoot 0); set b1 := C (s.spinorRoot 1)
  set b2 := C (s.spinorRoot 2); set b3 := C (s.spinorRoot 3)
  calc
    (1 - b0 * X) * (1 - b1 * X) * (1 - b2 * X) * (1 - b3 * X)
        = (1 - (b0 + b3) * X + (b0 * b3) * X ^ 2) *
            (1 - (b1 + b2) * X + (b1 * b2) * X ^ 2) := by ring
    _ = (1 - (b0 + b3) * X + C s.similitude * X ^ 2) *
          (1 - (b1 + b2) * X + C s.similitude * X ^ 2) := by rw [hp03', hp12']
    _ = 1 - (b0 + b1 + b2 + b3) * X +
          (b0 * b1 + b0 * b2 + b0 * b3 + b1 * b2 + b1 * b3 + b2 * b3) * X ^ 2 -
          C s.similitude * (b0 + b1 + b2 + b3) * X ^ 3 + C s.similitude ^ 2 * X ^ 4 := by
          rw [hp03', hp12']; ring

private lemma coeff_quartic_aux (c1 c2 c3 c4 : R) (n : ℕ) :
    (1 - C c1 * X + C c2 * X ^ 2 - C c3 * X ^ 3 + C c4 * X ^ 4).coeff n =
      (if n = 0 then 1 else 0) - (if 1 = n then c1 else 0) + (if n = 2 then c2 else 0) -
        (if n = 3 then c3 else 0) + (if n = 4 then c4 else 0) := by
  simp [coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]

/-- Explicit coefficient formulas in degrees $0 \le n \le 4$, vanishing above degree $4$,
palindromic reciprocity $c_3 = \sigma c_1$, $c_4 = \sigma^2$, and degree bound $\deg Q \le 4$. -/
theorem coeff_spinorPoly_and_reciprocity (s : SatakeParameters R) :
    (spinorPoly s).coeff 0 = 1 ∧
      (spinorPoly s).coeff 1 = -spinorHeckeTrace s ∧
      (spinorPoly s).coeff 2 = spinorQuadSymm s ∧
      (spinorPoly s).coeff 3 = -s.similitude * spinorHeckeTrace s ∧
      (spinorPoly s).coeff 4 = s.similitude ^ 2 ∧
      (spinorPoly s).coeff 3 = s.similitude * (spinorPoly s).coeff 1 ∧
      (∀ n : ℕ, 4 < n → (spinorPoly s).coeff n = 0) ∧
      (spinorPoly s).natDegree ≤ 4 := by
  have hvan : ∀ n : ℕ, 4 < n → (spinorPoly s).coeff n = 0 := fun n hn => by
    rw [spinorPoly_eq_quartic, coeff_quartic_aux]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    simp [h0, h1, h2, h3, h4]
  have hdeg : (spinorPoly s).natDegree ≤ 4 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hvan
  rw [spinorPoly_eq_quartic]
  refine ⟨by rw [coeff_quartic_aux]; simp, by rw [coeff_quartic_aux]; simp,
    by rw [coeff_quartic_aux]; simp, by rw [coeff_quartic_aux]; simp [neg_mul],
    by rw [coeff_quartic_aux]; simp, by rw [coeff_quartic_aux, coeff_quartic_aux]; simp,
    by rwa [← spinorPoly_eq_quartic], by rwa [← spinorPoly_eq_quartic]⟩

/-- Exact degree $\deg Q(s; X) = 4$ over any nontrivial commutative ring $R$. -/
@[simp]
theorem natDegree_spinorPoly [Nontrivial R] (s : SatakeParameters R) :
    (spinorPoly s).natDegree = 4 := by
  have hc := coeff_spinorPoly_and_reciprocity s
  refine le_antisymm hc.2.2.2.2.2.2.2 (Polynomial.le_natDegree_of_ne_zero ?_)
  have hu : (((s.α₀ ^ 2 * s.α₁ * s.α₂) ^ 2 : Rˣ) : R) = (spinorPoly s).coeff 4 := by
    simp [hc.2.2.2.2.1, SatakeParameters.similitude]
  rw [← hu]
  exact Units.ne_zero _

/-- Palindromic functional equation $\sigma^2 x^4 Q(s; (\sigma x)^{-1}) = Q(s; x)$ for any pair
$x, y \in R$ with $\sigma x y = 1$ (e.g. $y = (\sigma x)^{-1}$ for $x \in R^\times$). -/
theorem spinorPoly_palindromic_eval (s : SatakeParameters R) (x y : R)
    (hxy : s.similitude * x * y = 1) :
    s.similitude ^ 2 * x ^ 4 * (spinorPoly s).eval y = (spinorPoly s).eval x := by
  rw [spinorPoly_eq_quartic]
  simp only [eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  calc
    s.similitude ^ 2 * x ^ 4 *
        (1 - spinorHeckeTrace s * y + spinorQuadSymm s * y ^ 2 -
          s.similitude * spinorHeckeTrace s * y ^ 3 + s.similitude ^ 2 * y ^ 4)
        = s.similitude ^ 2 * x ^ 4 -
            spinorHeckeTrace s * s.similitude * x ^ 3 * (s.similitude * x * y) +
            spinorQuadSymm s * x ^ 2 * (s.similitude * x * y) ^ 2 -
            spinorHeckeTrace s * x * (s.similitude * x * y) ^ 3 +
            (s.similitude * x * y) ^ 4 := by ring
    _ = 1 - spinorHeckeTrace s * x + spinorQuadSymm s * x ^ 2 -
          s.similitude * spinorHeckeTrace s * x ^ 3 + s.similitude ^ 2 * x ^ 4 := by
          rw [hxy]; ring

/-- Invariance of $Q(s; X)$ under $s_1 \in W(C_2)$. -/
@[simp]
theorem spinorPoly_weylSwap (s : SatakeParameters R) :
    spinorPoly (weylSwap s) = spinorPoly s := by
  rw [spinorPoly, spinorPoly, Fin.prod_univ_four, Fin.prod_univ_four]
  dsimp [weylSwap, SatakeParameters.spinorRoot]
  have h3 : (s.α₀ : R) * (s.α₂ : R) * (s.α₁ : R) = (s.α₀ : R) * (s.α₁ : R) * (s.α₂ : R) := by
    ring
  rw [h3]; ring

/-- Invariance of $Q(s; X)$ under $s_2 \in W(C_2)$. -/
@[simp]
theorem spinorPoly_weylInv (s : SatakeParameters R) :
    spinorPoly (weylInv s) = spinorPoly s := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := spinorRoot_weylInv_eq s
  rw [spinorPoly, spinorPoly, Fin.prod_univ_four, Fin.prod_univ_four, hi0, hi1, hi2, hi3]; ring

/-- Invariance of $S(s; X)$ under $s_1 \in W(C_2)$. -/
@[simp]
theorem standardPoly_weylSwap (s : SatakeParameters R) :
    standardPoly (weylSwap s) = standardPoly s := by
  rw [standardPoly, standardPoly, Fin.prod_univ_five, Fin.prod_univ_five]
  dsimp [weylSwap, SatakeParameters.standardRoot]; ring

/-- Invariance of $S(s; X)$ under $s_2 \in W(C_2)$. -/
@[simp]
theorem standardPoly_weylInv (s : SatakeParameters R) :
    standardPoly (weylInv s) = standardPoly s := by
  rw [standardPoly, standardPoly, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [weylInv, SatakeParameters.standardRoot, inv_inv]; ring

private def standardQuadCoeff (s : SatakeParameters R) : R :=
  2 + ((s.α₁ : R) + ((s.α₁⁻¹ : Rˣ) : R)) + ((s.α₂ : R) + ((s.α₂⁻¹ : Rˣ) : R)) +
    ((s.α₁ : R) + ((s.α₁⁻¹ : Rˣ) : R)) * ((s.α₂ : R) + ((s.α₂⁻¹ : Rˣ) : R))

private lemma standardPoly_eq_quintic (s : SatakeParameters R) :
    standardPoly s =
      1 - C (standardTrace s) * X + C (standardQuadCoeff s) * X ^ 2 -
        C (standardQuadCoeff s) * X ^ 3 + C (standardTrace s) * X ^ 4 - X ^ 5 := by
  have h1 : C (s.α₁ : R) * C ((s.α₁⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h2 : C (s.α₂ : R) * C ((s.α₂⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [standardPoly, Fin.prod_univ_five, standardTrace, Fin.sum_univ_five, standardQuadCoeff]
  dsimp [SatakeParameters.standardRoot]
  simp only [map_one, one_mul, map_add, map_mul, map_ofNat]
  calc
    (1 - X) * (1 - C (s.α₁ : R) * X) * (1 - C ((s.α₁⁻¹ : Rˣ) : R) * X) *
        (1 - C (s.α₂ : R) * X) * (1 - C ((s.α₂⁻¹ : Rˣ) : R) * X)
        = (1 - X) * (1 - (C (s.α₁ : R) + C ((s.α₁⁻¹ : Rˣ) : R)) * X +
            (C (s.α₁ : R) * C ((s.α₁⁻¹ : Rˣ) : R)) * X ^ 2) *
          (1 - (C (s.α₂ : R) + C ((s.α₂⁻¹ : Rˣ) : R)) * X +
            (C (s.α₂ : R) * C ((s.α₂⁻¹ : Rˣ) : R)) * X ^ 2) := by ring
    _ = (1 - X) * (1 - (C (s.α₁ : R) + C ((s.α₁⁻¹ : Rˣ) : R)) * X + X ^ 2) *
          (1 - (C (s.α₂ : R) + C ((s.α₂⁻¹ : Rˣ) : R)) * X + X ^ 2) := by rw [h1, h2, one_mul]
    _ = _ := by ring

private lemma coeff_quintic_aux (c1 c2 : R) (n : ℕ) :
    (1 - C c1 * X + C c2 * X ^ 2 - C c2 * X ^ 3 + C c1 * X ^ 4 - X ^ 5).coeff n =
      (if n = 0 then 1 else 0) - (if 1 = n then c1 else 0) + (if n = 2 then c2 else 0) -
        (if n = 3 then c2 else 0) + (if n = 4 then c1 else 0) - (if n = 5 then 1 else 0) := by
  simp [coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]

/-- Anti-palindromic coefficient symmetry $[X^{5 - i}] S(s; X) = -[X^i] S(s; X)$, degree bound
$\deg S(s; X) \le 5$, and reciprocal functional equation $x^5 S(s; x^{-1}) = -S(s; x)$. -/
theorem standardPoly_palindromic (s : SatakeParameters R) :
    (∀ i : Fin 6, (standardPoly s).coeff (5 - i.val) = -(standardPoly s).coeff i.val) ∧
      (standardPoly s).natDegree ≤ 5 ∧
      (∀ x : Rˣ, (x : R) ^ 5 * (standardPoly s).eval (((x⁻¹ : Rˣ) : R)) =
        -(standardPoly s).eval (x : R)) := by
  refine ⟨fun i => ?_, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_, fun x => ?_⟩
  · rw [standardPoly_eq_quintic, coeff_quintic_aux, coeff_quintic_aux]; fin_cases i <;> simp
  · rw [standardPoly_eq_quintic, coeff_quintic_aux]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    simp [h0, h1, h2, h3, h4, h5]
  · set y : R := ((x⁻¹ : Rˣ) : R)
    have hx : (x : R) * y = 1 := Units.mul_inv x
    rw [standardPoly_eq_quintic]
    simp only [eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    calc
      (x : R) ^ 5 * (1 - standardTrace s * y + standardQuadCoeff s * y ^ 2 -
          standardQuadCoeff s * y ^ 3 + standardTrace s * y ^ 4 - y ^ 5)
          = (x : R) ^ 5 - standardTrace s * (x : R) ^ 4 * ((x : R) * y) +
              standardQuadCoeff s * (x : R) ^ 3 * ((x : R) * y) ^ 2 -
              standardQuadCoeff s * (x : R) ^ 2 * ((x : R) * y) ^ 3 +
              standardTrace s * (x : R) * ((x : R) * y) ^ 4 - ((x : R) * y) ^ 5 := by ring
      _ = -(1 - standardTrace s * (x : R) + standardQuadCoeff s * (x : R) ^ 2 -
            standardQuadCoeff s * (x : R) ^ 3 + standardTrace s * (x : R) ^ 4 -
            (x : R) ^ 5) := by rw [hx]; ring

/-- Symmetric-square and exterior-square relations linking $[X^1] S(s; X)$ and $[X^2] S(s; X)$ to
spinor traces: $\sigma \cdot [X^1] S = \sigma - e_2(\beta)$ and
$\sigma \cdot [X^2] S = T(p)^2 - e_2(\beta)$. -/
theorem standardPoly_coeff_spinor_relations (s : SatakeParameters R) :
    s.similitude * (standardPoly s).coeff 1 = s.similitude - spinorQuadSymm s ∧
      s.similitude * (standardPoly s).coeff 2 = spinorHeckeTrace s ^ 2 - spinorQuadSymm s := by
  have h1 : (s.α₁ : R) * ((s.α₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₁
  have h2 : (s.α₂ : R) * ((s.α₂⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s.α₂
  have htr := (spinorQuadSymm_eq_sphericalHeckeT1P2 s 1).1
  have hc1 : (standardPoly s).coeff 1 = -standardTrace s := by
    rw [standardPoly_eq_quintic, coeff_quintic_aux]; simp
  have hc2 : (standardPoly s).coeff 2 = standardQuadCoeff s := by
    rw [standardPoly_eq_quintic, coeff_quintic_aux]; simp
  refine ⟨by rw [hc1, htr]; ring, ?_⟩
  rw [hc2, standardQuadCoeff, htr, standardTrace, Fin.sum_univ_five, spinorHeckeTrace,
    Fin.sum_univ_four]
  dsimp [SatakeParameters.standardRoot, SatakeParameters.spinorRoot, SatakeParameters.similitude]
  set a0 : R := (s.α₀ : R); set a1 : R := (s.α₁ : R)
  set b1 : R := ((s.α₁⁻¹ : Rˣ) : R); set a2 : R := (s.α₂ : R); set b2 : R := ((s.α₂⁻¹ : Rˣ) : R)
  linear_combination a0 ^ 2 * (2 * a2 + a2 ^ 2 + a2 * b2) * h1 + a0 ^ 2 * (2 * a1 + a1 ^ 2 + 1) * h2

/-! ### 3. Exterior-square identity and Andrianov prime-power generating series -/

/-- Similitude-twisted degree-$5$ standard Euler polynomial
$S_\sigma(s; X) = \prod_{i=0}^4 (1 - \sigma r_i X) \in R[X]$. -/
@[expose]
noncomputable def twistedStandardPoly (s : SatakeParameters R) : R[X] :=
  ∏ i : Fin 5, (1 - C (s.similitude * s.standardRoot i) * X)

/-- Degree-$6$ exterior-square spinor Euler polynomial
$\prod_{0 \le i < j \le 3} (1 - \beta_i \beta_j X) \in R[X]$. -/
@[expose]
noncomputable def spinorExteriorTwoPoly (s : SatakeParameters R) : R[X] :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
    (1 - C (s.spinorRoot p.1 * s.spinorRoot p.2) * X)

private lemma perm_six {α : Type*} (b2 b1 σ a1 a2 : α) :
    List.Perm [b2, b1, σ, σ, a1, a2] [σ, σ, a1, b1, a2, b2] := by
  have p1 : List.Perm [b2, b1, σ, σ, a1, a2] [b2, σ, σ, b1, a1, a2] :=
    List.Perm.cons b2 ((List.Perm.swap σ b1 [σ, a1, a2]).trans
      (List.Perm.cons σ (List.Perm.swap σ b1 [a1, a2])))
  have p2 : List.Perm [b2, σ, σ, b1, a1, a2] [σ, σ, b2, b1, a1, a2] :=
    (List.Perm.swap σ b2 [σ, b1, a1, a2]).trans
      (List.Perm.cons σ (List.Perm.swap σ b2 [b1, a1, a2]))
  have p3 : List.Perm [b2, b1, a1, a2] [a1, b1, a2, b2] :=
    ((List.Perm.swap b1 b2 [a1, a2]).trans (List.Perm.cons b1 ((List.Perm.swap a1 b2 [a2]).trans
      (List.Perm.cons a1 (List.Perm.swap a2 b2 []))))).trans (List.Perm.swap a1 b1 [a2, b2])
  exact p1.trans (p2.trans (List.Perm.cons σ (List.Perm.cons σ p3)))

/-- Exterior-square Euler polynomial identity
$\prod_{0 \le i < j \le 3} (1 - \beta_i \beta_j X) = (1 - \sigma X) S_\sigma(s; X)$, composition
$S_\sigma(s; X) = S(s; \sigma X)$, and multiset decomposition of the $6$ pairwise products. -/
theorem spinorExteriorTwoPoly_eq_mul_twistedStandardPoly (s : SatakeParameters R) :
    spinorExteriorTwoPoly s = (1 - C s.similitude * X) * twistedStandardPoly s ∧
      twistedStandardPoly s = (standardPoly s).comp (C s.similitude * X) ∧
      (↑[s.spinorRoot 0 * s.spinorRoot 1, s.spinorRoot 0 * s.spinorRoot 2,
          s.spinorRoot 0 * s.spinorRoot 3, s.spinorRoot 1 * s.spinorRoot 2,
          s.spinorRoot 1 * s.spinorRoot 3, s.spinorRoot 2 * s.spinorRoot 3] : Multiset R) =
        s.similitude ::ₘ s.standardMultiset.map (s.similitude * ·) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pairwise_spinor_products s
  have hfilter : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_⟩
  · have hexpand : spinorExteriorTwoPoly s =
        (1 - C (s.spinorRoot 0 * s.spinorRoot 1) * X) *
        (1 - C (s.spinorRoot 0 * s.spinorRoot 2) * X) *
        (1 - C (s.spinorRoot 0 * s.spinorRoot 3) * X) *
        (1 - C (s.spinorRoot 1 * s.spinorRoot 2) * X) *
        (1 - C (s.spinorRoot 1 * s.spinorRoot 3) * X) *
        (1 - C (s.spinorRoot 2 * s.spinorRoot 3) * X) := by
      rw [spinorExteriorTwoPoly, hfilter]; simp [Prod.mk.injEq, Fin.reduceEq, mul_assoc]
    rw [hexpand, h01, h02, h03, h12, h13, h23, twistedStandardPoly, Fin.prod_univ_five]
    dsimp [SatakeParameters.standardRoot]; rw [mul_one]; ring
  · simp only [twistedStandardPoly, standardPoly, Polynomial.prod_comp, sub_comp, one_comp,
      mul_comp, C_comp, X_comp, map_mul]
    exact Finset.prod_congr rfl fun _ _ => by ring
  · rw [h01, h02, h03, h12, h13, h23]
    dsimp [SatakeParameters.standardMultiset, SatakeParameters.standardRoot]
    simp only [List.map_cons, List.map_nil, mul_one, ← Multiset.cons_coe]
    exact Multiset.coe_eq_coe.mpr (perm_six _ _ _ _ _)

/-- Newton power-sum identity $\sum_{i=0}^3 \beta_i^2 = T(p)^2 - 2 e_2(\beta)$ and Andrianov's
quadratic Hecke relation $T(p)^2 - \lambda_2 - c = e_2(\beta)$. -/
theorem newton_spinor_powerSum_and_hecke (s : SatakeParameters R) (lamP2 centralScalar : R)
    (hlam : lamP2 = (∑ i : Fin 4, s.spinorRoot i ^ 2) + spinorQuadSymm s - centralScalar) :
    (∑ i : Fin 4, s.spinorRoot i ^ 2) = spinorHeckeTrace s ^ 2 - 2 * spinorQuadSymm s ∧
      spinorHeckeTrace s ^ 2 - lamP2 - centralScalar = spinorQuadSymm s := by
  have hsq : (∑ i : Fin 4, s.spinorRoot i ^ 2) = spinorHeckeTrace s ^ 2 - 2 * spinorQuadSymm s := by
    rw [Fin.sum_univ_four, spinorHeckeTrace, Fin.sum_univ_four, spinorQuadSymm]; ring
  exact ⟨hsq, by rw [hlam, hsq]; ring⟩

/-- Andrianov prime-power Hecke generating series
$(1 - c X^2) \prod_{i=0}^3 (1 - \beta_i X)^{-1} \in R⟦X⟧$. -/
@[expose]
noncomputable def andrianovHeckeSeries (s : SatakeParameters R) (centralScalar : R) :
    PowerSeries R :=
  (1 - PowerSeries.C centralScalar * PowerSeries.X ^ 2) *
    ∏ i : Fin 4, PowerSeries.mk (fun n => s.spinorRoot i ^ n)

private lemma geomPowerSeries_mul_linear (b : R) :
    PowerSeries.mk (fun n => b ^ n) * (1 - PowerSeries.C b * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]; ext n
  cases n with
  | zero => simp
  | succ m => simp [pow_succ, mul_comm]

private lemma prod_geomPowerSeries_mul_spinorPoly (s : SatakeParameters R) :
    (∏ i : Fin 4, PowerSeries.mk (fun n => s.spinorRoot i ^ n)) *
      (spinorPoly s : PowerSeries R) = 1 := by
  rw [spinorPoly, Fin.prod_univ_four, Fin.prod_univ_four]; push_cast
  set g := fun i : Fin 4 => PowerSeries.mk (fun n => s.spinorRoot i ^ n)
  set l := fun i : Fin 4 => 1 - PowerSeries.C (s.spinorRoot i) * PowerSeries.X
  have hrearr : (g 0 * g 1 * g 2 * g 3) * (l 0 * l 1 * l 2 * l 3) =
      (g 0 * l 0) * (g 1 * l 1) * (g 2 * l 2) * (g 3 * l 3) := by ring
  rw [hrearr]; simp [g, l, geomPowerSeries_mul_linear]

/-- Andrianov's rational prime-power generating-series numerator identity in $R⟦X⟧$, together with
its initial Hecke coefficients $[X^0] = 1$, $[X^1] = T(p)$, and
$[X^2] = \sum_{i=0}^3 \beta_i^2 + e_2(\beta) - c$. -/
theorem andrianovHeckeSeries_mul_spinorPoly (s : SatakeParameters R) (centralScalar : R) :
    andrianovHeckeSeries s centralScalar * (spinorPoly s : PowerSeries R) =
      1 - PowerSeries.C centralScalar * PowerSeries.X ^ 2 ∧
      PowerSeries.coeff 0 (andrianovHeckeSeries s centralScalar) = 1 ∧
      PowerSeries.coeff 1 (andrianovHeckeSeries s centralScalar) = spinorHeckeTrace s ∧
      PowerSeries.coeff 2 (andrianovHeckeSeries s centralScalar) =
        (∑ i : Fin 4, s.spinorRoot i ^ 2) + spinorQuadSymm s - centralScalar := by
  set F : PowerSeries R := andrianovHeckeSeries s centralScalar
  have hmul : F * (spinorPoly s : PowerSeries R) =
      1 - PowerSeries.C centralScalar * PowerSeries.X ^ 2 := by
    dsimp only [F, andrianovHeckeSeries]
    rw [mul_assoc, prod_geomPowerSeries_mul_spinorPoly, mul_one]
  have hexp : F - (PowerSeries.C (spinorHeckeTrace s) * F) * PowerSeries.X +
      ((PowerSeries.C (spinorQuadSymm s) * F) * PowerSeries.X) * PowerSeries.X -
      (((PowerSeries.C (s.similitude * spinorHeckeTrace s) * F) * PowerSeries.X) *
        PowerSeries.X) * PowerSeries.X +
      ((((PowerSeries.C (s.similitude ^ 2) * F) * PowerSeries.X) * PowerSeries.X) *
        PowerSeries.X) * PowerSeries.X =
      1 - (PowerSeries.C centralScalar * PowerSeries.X) * PowerSeries.X := by
    have hq := hmul; rw [spinorPoly_eq_quartic] at hq; push_cast at hq; linear_combination hq
  have hc0 : PowerSeries.coeff 0 F = 1 := by simpa using congrArg (PowerSeries.coeff 0) hexp
  have hc1 : PowerSeries.coeff 1 F = spinorHeckeTrace s := by
    have h1 := congrArg (PowerSeries.coeff (0 + 1)) hexp
    simp only [map_add, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X,
      PowerSeries.coeff_C_mul, hc0, mul_one, sub_zero, add_zero, PowerSeries.coeff_one] at h1
    exact sub_eq_zero.mp (by simpa using h1)
  refine ⟨hmul, hc0, hc1, ?_⟩
  have h2 := congrArg (PowerSeries.coeff (1 + 1)) hexp
  simp only [map_add, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X,
    PowerSeries.coeff_C_mul, hc0, hc1, mul_one, sub_zero, add_zero, PowerSeries.coeff_one] at h2
  have hsq := (newton_spinor_powerSum_and_hecke s
    ((∑ i : Fin 4, s.spinorRoot i ^ 2) + spinorQuadSymm s - centralScalar) centralScalar rfl).1
  have h2' : PowerSeries.coeff 2 F - spinorHeckeTrace s * spinorHeckeTrace s + spinorQuadSymm s =
      -centralScalar := by simpa using h2
  linear_combination h2' - hsq

/-! ### 4. Arthur–Weissauer Satake classification: CAP, endoscopic, and Eisenstein packets -/

/-- Quadratic elliptic Euler polynomial $(1 - \gamma_1 X)(1 - \gamma_2 X) \in R[X]$. -/
@[expose]
noncomputable def ellipticEulerPoly (γ₁ γ₂ : R) : R[X] := (1 - C γ₁ * X) * (1 - C γ₂ * X)

private lemma paired_roots_of_units (s : SatakeParameters R) (u₀ v₁ : Rˣ) (u₃ v₂ τ : R)
    (ha0 : s.α₀ = u₀) (ha1 : s.α₁ = u₀⁻¹ * v₁)
    (ha02 : (s.α₀ : R) * (s.α₂ : R) = τ * ((v₁⁻¹ : Rˣ) : R))
    (hu : (u₀ : R) * u₃ = τ) (hv : (v₁ : R) * v₂ = τ) :
    s.spinorRoot 0 = (u₀ : R) ∧ s.spinorRoot 1 = (v₁ : R) ∧
      s.spinorRoot 2 = v₂ ∧ s.spinorRoot 3 = u₃ ∧ s.similitude = τ := by
  have hu0 : (u₀ : R) * ((u₀⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u₀
  have hv1 : ((v₁⁻¹ : Rˣ) : R) * (v₁ : R) = 1 := Units.inv_mul v₁
  have hb0 : s.spinorRoot 0 = (u₀ : R) := by simp [SatakeParameters.spinorRoot, ha0]
  have hb1 : s.spinorRoot 1 = (v₁ : R) := by
    simp only [SatakeParameters.spinorRoot, ha0, ha1, Units.val_mul]
    rw [← mul_assoc, hu0, one_mul]
  have hb2 : s.spinorRoot 2 = v₂ := by
    dsimp [SatakeParameters.spinorRoot]; rw [ha02, ← hv]; linear_combination v₂ * hv1
  have hb3 : s.spinorRoot 3 = u₃ := by
    dsimp [SatakeParameters.spinorRoot]
    calc
      (s.α₀ : R) * (s.α₁ : R) * (s.α₂ : R) = ((s.α₀ : R) * (s.α₂ : R)) * (s.α₁ : R) := by ring
      _ = ((u₀ : R) * u₃ * ((v₁⁻¹ : Rˣ) : R)) * (((u₀⁻¹ : Rˣ) : R) * (v₁ : R)) := by
            rw [ha02, ha1, ← hu, Units.val_mul]
      _ = ((u₀ : R) * ((u₀⁻¹ : Rˣ) : R)) * (((v₁⁻¹ : Rˣ) : R) * (v₁ : R)) * u₃ := by ring
      _ = u₃ := by rw [hu0, hv1, one_mul, one_mul]
  exact ⟨hb0, hb1, hb2, hb3, by rw [← s.paired_similitude.2, hb1, hb2, hv]⟩

/-- Canonical Saito–Kurokawa CAP Satake parameter at base $q$, elliptic root $\gamma_1$, and
weight $k$. -/
@[expose]
def saitoKurokawaSatake (q γ₁ : Rˣ) (k : ℕ) : SatakeParameters R :=
  ⟨q ^ (k - 2), (q ^ (k - 2))⁻¹ * γ₁, q ^ (k - 1) * γ₁⁻¹⟩

private lemma saitoKurokawa_spinorRoots (q γ₁ : Rˣ) (γ₂ : R) (k : ℕ) (hk : 2 ≤ k)
    (hγ : (γ₁ : R) * γ₂ = (q : R) ^ (2 * k - 3)) :
    (saitoKurokawaSatake q γ₁ k).spinorRoot 0 = (q : R) ^ (k - 2) ∧
      (saitoKurokawaSatake q γ₁ k).spinorRoot 1 = (γ₁ : R) ∧
      (saitoKurokawaSatake q γ₁ k).spinorRoot 2 = γ₂ ∧
      (saitoKurokawaSatake q γ₁ k).spinorRoot 3 = (q : R) ^ (k - 1) ∧
      (saitoKurokawaSatake q γ₁ k).similitude = (q : R) ^ (2 * k - 3) := by
  have hk_add : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  have hpow : (q : R) ^ (k - 2) * (q : R) ^ (k - 1) = (q : R) ^ (2 * k - 3) := by
    rw [← pow_add, hk_add]
  have h := paired_roots_of_units (saitoKurokawaSatake q γ₁ k) (q ^ (k - 2)) γ₁
    ((q : R) ^ (k - 1)) γ₂ ((q : R) ^ (2 * k - 3)) rfl rfl
    (by simp only [saitoKurokawaSatake, Units.val_mul, Units.val_pow_eq_pow_val,
      ← mul_assoc, hpow])
    (by simpa [Units.val_pow_eq_pow_val] using hpow) hγ
  simpa [Units.val_pow_eq_pow_val] using h

/-- Similitude $\sigma = q^{2k - 3}$ and quartic Euler factorization
$Q(s_{\mathrm{SK}}; X) = (1 - \gamma_1 X)(1 - \gamma_2 X)(1 - q^{k - 1} X)(1 - q^{k - 2} X)$ of a
Saito–Kurokawa CAP lift of weight $k \ge 2$. -/
theorem spinorPoly_saitoKurokawaSatake (q γ₁ : Rˣ) (γ₂ : R) (k : ℕ) (hk : 2 ≤ k)
    (hγ : (γ₁ : R) * γ₂ = (q : R) ^ (2 * k - 3)) :
    (saitoKurokawaSatake q γ₁ k).similitude = (q : R) ^ (2 * k - 3) ∧
      spinorPoly (saitoKurokawaSatake q γ₁ k) =
        (1 - C (γ₁ : R) * X) * (1 - C γ₂ * X) *
          (1 - C ((q : R) ^ (k - 1)) * X) * (1 - C ((q : R) ^ (k - 2)) * X) := by
  obtain ⟨hb0, hb1, hb2, hb3, hsim⟩ := saitoKurokawa_spinorRoots q γ₁ γ₂ k hk hγ
  exact ⟨hsim, by rw [spinorPoly, Fin.prod_univ_four, hb0, hb1, hb2, hb3]; ring⟩

/-- Canonical Yoshida endoscopic Satake parameter attached to two elliptic eigenforms of weights
$k_1 + k_2 - 2$ and $k_1 - k_2 + 2$ ($k_1 \ge k_2 \ge 2$), twisted by $q^{k_2 - 2}$ to common
similitude $q^{k_1 + k_2 - 3}$. -/
@[expose]
def yoshidaSatake (q γ₁ η₁ : Rˣ) (k₁ k₂ : ℕ) : SatakeParameters R :=
  ⟨q ^ (k₂ - 2) * η₁, (q ^ (k₂ - 2) * η₁)⁻¹ * γ₁,
    (q ^ (k₂ - 2) * η₁)⁻¹ * (q ^ (k₁ + k₂ - 3) * γ₁⁻¹)⟩

private lemma yoshida_spinorRoots (q γ₁ η₁ : Rˣ) (γ₂ η₂ : R) (k₁ k₂ : ℕ)
    (hk₂ : 2 ≤ k₂) (hk₁ : k₂ ≤ k₁)
    (hγ : (γ₁ : R) * γ₂ = (q : R) ^ (k₁ + k₂ - 3))
    (hη : (η₁ : R) * η₂ = (q : R) ^ (k₁ - k₂ + 1)) :
    (yoshidaSatake q γ₁ η₁ k₁ k₂).spinorRoot 0 = (q : R) ^ (k₂ - 2) * (η₁ : R) ∧
      (yoshidaSatake q γ₁ η₁ k₁ k₂).spinorRoot 1 = (γ₁ : R) ∧
      (yoshidaSatake q γ₁ η₁ k₁ k₂).spinorRoot 2 = γ₂ ∧
      (yoshidaSatake q γ₁ η₁ k₁ k₂).spinorRoot 3 = (q : R) ^ (k₂ - 2) * η₂ ∧
      (yoshidaSatake q γ₁ η₁ k₁ k₂).similitude = (q : R) ^ (k₁ + k₂ - 3) := by
  set u₀ : Rˣ := q ^ (k₂ - 2) * η₁
  have hexp : (k₂ - 2) * 2 + (k₁ - k₂ + 1) = k₁ + k₂ - 3 := by omega
  have hu : (u₀ : R) * ((q : R) ^ (k₂ - 2) * η₂) = (q : R) ^ (k₁ + k₂ - 3) := by
    simp only [u₀, Units.val_mul, Units.val_pow_eq_pow_val]
    calc
      ((q : R) ^ (k₂ - 2) * (η₁ : R)) * ((q : R) ^ (k₂ - 2) * η₂)
          = ((q : R) ^ (k₂ - 2)) ^ 2 * ((η₁ : R) * η₂) := by ring
      _ = (q : R) ^ ((k₂ - 2) * 2) * (q : R) ^ (k₁ - k₂ + 1) := by rw [← pow_mul, hη]
      _ = (q : R) ^ (k₁ + k₂ - 3) := by rw [← pow_add, hexp]
  have ha02 : ((yoshidaSatake q γ₁ η₁ k₁ k₂).α₀ : R) * ((yoshidaSatake q γ₁ η₁ k₁ k₂).α₂ : R) =
      (q : R) ^ (k₁ + k₂ - 3) * ((γ₁⁻¹ : Rˣ) : R) := by
    change (u₀ : R) * (((u₀⁻¹ : Rˣ) : R) * ((q : R) ^ (k₁ + k₂ - 3) * ((γ₁⁻¹ : Rˣ) : R))) = _
    rw [← mul_assoc, Units.mul_inv u₀, one_mul]
  have h := paired_roots_of_units (yoshidaSatake q γ₁ η₁ k₁ k₂) u₀ γ₁
    ((q : R) ^ (k₂ - 2) * η₂) γ₂ ((q : R) ^ (k₁ + k₂ - 3)) rfl rfl ha02 hu hγ
  simpa [u₀, Units.val_mul, Units.val_pow_eq_pow_val] using h

/-- Common similitude $\sigma = q^{k_1 + k_2 - 3}$ and endoscopic degree-$(2 + 2)$ factorization
of `yoshidaSatake`. -/
theorem spinorPoly_yoshidaSatake (q γ₁ η₁ : Rˣ) (γ₂ η₂ : R) (k₁ k₂ : ℕ)
    (hk₂ : 2 ≤ k₂) (hk₁ : k₂ ≤ k₁)
    (hγ : (γ₁ : R) * γ₂ = (q : R) ^ (k₁ + k₂ - 3))
    (hη : (η₁ : R) * η₂ = (q : R) ^ (k₁ - k₂ + 1)) :
    (yoshidaSatake q γ₁ η₁ k₁ k₂).similitude = (q : R) ^ (k₁ + k₂ - 3) ∧
      spinorPoly (yoshidaSatake q γ₁ η₁ k₁ k₂) =
        ellipticEulerPoly (γ₁ : R) γ₂ *
          ellipticEulerPoly ((q : R) ^ (k₂ - 2) * (η₁ : R)) ((q : R) ^ (k₂ - 2) * η₂) := by
  obtain ⟨hb0, hb1, hb2, hb3, hsim⟩ := yoshida_spinorRoots q γ₁ η₁ γ₂ η₂ k₁ k₂ hk₂ hk₁ hγ hη
  refine ⟨hsim, ?_⟩
  rw [spinorPoly, Fin.prod_univ_four, hb0, hb1, hb2, hb3, ellipticEulerPoly, ellipticEulerPoly]
  ring

/-- Canonical Klingen Eisenstein Satake parameter with spinor roots
$\{q^{k - 2} \chi_2, \gamma_1, \gamma_2, q^{k - 1} \chi_1\}$. -/
@[expose]
def klingenEisensteinSatake (q χ₁ χ₂ γ₁ : Rˣ) (k : ℕ) : SatakeParameters R :=
  ⟨q ^ (k - 2) * χ₂, (q ^ (k - 2) * χ₂)⁻¹ * γ₁, q ^ (k - 1) * χ₁ * γ₁⁻¹⟩

/-- Paired similitude $\sigma = q^{2k - 3} \chi_1 \chi_2$ and spinor Euler factorization of the
Klingen Eisenstein series for $k \ge 2$. -/
theorem spinorPoly_klingenEisensteinSatake (q χ₁ χ₂ γ₁ : Rˣ) (γ₂ : R) (k : ℕ) (hk : 2 ≤ k)
    (hγ : (γ₁ : R) * γ₂ = (q : R) ^ (2 * k - 3) * (χ₁ : R) * (χ₂ : R)) :
    (klingenEisensteinSatake q χ₁ χ₂ γ₁ k).similitude =
        (q : R) ^ (2 * k - 3) * (χ₁ : R) * (χ₂ : R) ∧
      spinorPoly (klingenEisensteinSatake q χ₁ χ₂ γ₁ k) =
        (1 - C ((q : R) ^ (k - 1) * (χ₁ : R)) * X) *
          (1 - C ((q : R) ^ (k - 2) * (χ₂ : R)) * X) *
          (1 - C (γ₁ : R) * X) * (1 - C γ₂ * X) := by
  have hk_add : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  have hpow : (q : R) ^ (k - 2) * (q : R) ^ (k - 1) = (q : R) ^ (2 * k - 3) := by
    rw [← pow_add, hk_add]
  have hu : ((q ^ (k - 2) * χ₂ : Rˣ) : R) * ((q : R) ^ (k - 1) * (χ₁ : R)) =
      (q : R) ^ (2 * k - 3) * (χ₁ : R) * (χ₂ : R) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (χ₁ : R) * (χ₂ : R) * hpow
  have ha02 : ((klingenEisensteinSatake q χ₁ χ₂ γ₁ k).α₀ : R) *
      ((klingenEisensteinSatake q χ₁ χ₂ γ₁ k).α₂ : R) =
      (q : R) ^ (2 * k - 3) * (χ₁ : R) * (χ₂ : R) * ((γ₁⁻¹ : Rˣ) : R) := by
    simp only [klingenEisensteinSatake, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (χ₁ : R) * (χ₂ : R) * ((γ₁⁻¹ : Rˣ) : R) * hpow
  obtain ⟨hb0, hb1, hb2, hb3, hsim⟩ := paired_roots_of_units
    (klingenEisensteinSatake q χ₁ χ₂ γ₁ k) (q ^ (k - 2) * χ₂) γ₁
    ((q : R) ^ (k - 1) * (χ₁ : R)) γ₂ ((q : R) ^ (2 * k - 3) * (χ₁ : R) * (χ₂ : R))
    rfl rfl ha02 hu hγ
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hb0
  exact ⟨hsim, by rw [spinorPoly, Fin.prod_univ_four, hb0, hb1, hb2, hb3]; ring⟩

/-- Canonical genus-$2$ Siegel Eisenstein Satake parameter with spinor roots
$(1, q^{k - 2}, q^{k - 1}, q^{2k - 3})$ at weight $k$. -/
@[expose]
def siegelEisensteinSatake (q : Rˣ) (k : ℕ) : SatakeParameters R := ⟨1, q ^ (k - 2), q ^ (k - 1)⟩

/-- Exact spherical Hecke trace $T(q) = 1 + q^{k - 2} + q^{k - 1} + q^{2k - 3}$, similitude
$q^{2k - 3}$, Euler factorization, and Klingen Weyl specialization of `siegelEisensteinSatake`. -/
theorem spinorHeckeTrace_siegelEisensteinSatake (q : Rˣ) (k : ℕ) (hk : 2 ≤ k) :
    spinorHeckeTrace (siegelEisensteinSatake q k) =
        1 + (q : R) ^ (k - 2) + (q : R) ^ (k - 1) + (q : R) ^ (2 * k - 3) ∧
      (siegelEisensteinSatake q k).similitude = (q : R) ^ (2 * k - 3) ∧
      spinorPoly (siegelEisensteinSatake q k) =
        (1 - X) * (1 - C ((q : R) ^ (k - 2)) * X) * (1 - C ((q : R) ^ (k - 1)) * X) *
          (1 - C ((q : R) ^ (2 * k - 3)) * X) ∧
      weylInv (klingenEisensteinSatake q 1 1 1 k) = siegelEisensteinSatake q k := by
  have hk_add : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  have hb3 : (siegelEisensteinSatake q k).spinorRoot 3 = (q : R) ^ (2 * k - 3) := by
    simp only [siegelEisensteinSatake, SatakeParameters.spinorRoot, Units.val_one, one_mul,
      Units.val_pow_eq_pow_val, ← pow_add, hk_add]
  refine ⟨?_, ?_, ?_, by ext <;> simp [weylInv, klingenEisensteinSatake, siegelEisensteinSatake]⟩
  · rw [spinorHeckeTrace, Fin.sum_univ_four, hb3]
    simp [siegelEisensteinSatake, SatakeParameters.spinorRoot, add_assoc]
  · simp only [siegelEisensteinSatake, SatakeParameters.similitude, Units.val_one, one_pow,
      one_mul, Units.val_pow_eq_pow_val, ← pow_add, hk_add]
  · rw [spinorPoly, Fin.prod_univ_four, hb3]
    simp [siegelEisensteinSatake, SatakeParameters.spinorRoot]

end AlgebraicTheory

section ArchimedeanClassification

/-- Archimedean Ramanujan temperedness predicate on complex spinor Satake parameters: all four
spinor roots have complex norm equal to $q^{w / 2}$ at base $q$ and motivic weight $w$. -/
@[expose]
def IsRamanujanTempered (s : SatakeParameters ℂ) (q w : ℝ) : Prop :=
  ∀ i : Fin 4, ‖s.spinorRoot i‖ = q ^ (w / 2)

/-- Saito–Kurokawa CAP Ramanujan failure over $\mathbb{R}/\mathbb{C}$: for $q \ge 2$ and weight
$k \ge 2$, both elliptic roots satisfy $|\gamma_i| = q^{k - 3/2}$ while the CAP root $q^{k - 1}$
satisfies $q^{k - 1} \ne q^{(2k - 3)/2}$ ($q^{(2k - 3)/2} < q^{k - 1}$), violating temperedness. -/
theorem saitoKurokawa_ramanujan_failure (q : ℝ) (hq : 2 ≤ q) (k : ℕ) (hk : 2 ≤ k)
    (γ₁ γ₂ : ℂ) (hγ : γ₁ * γ₂ = (q : ℂ) ^ (2 * k - 3))
    (hnorm₁ : ‖γ₁‖ = q ^ ((2 * (k : ℝ) - 3) / 2)) :
    ∃ (hq0 : (q : ℂ) ≠ 0) (hγ0 : γ₁ ≠ 0),
      let s := saitoKurokawaSatake (Units.mk0 (q : ℂ) hq0) (Units.mk0 γ₁ hγ0) k
      ‖s.spinorRoot 1‖ = q ^ ((2 * (k : ℝ) - 3) / 2) ∧
        ‖s.spinorRoot 2‖ = q ^ ((2 * (k : ℝ) - 3) / 2) ∧
        q ^ (k - 1) ≠ q ^ ((2 * (k : ℝ) - 3) / 2) ∧
        q ^ ((2 * (k : ℝ) - 3) / 2) < ‖s.spinorRoot 3‖ ∧
        ¬ IsRamanujanTempered s q (2 * (k : ℝ) - 3) := by
  have hq_pos : 0 < q := by linarith
  have hq_gt_one : 1 < q := by linarith
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
  have hγ0 : γ₁ ≠ 0 := fun hzero => by
    have hrpow_pos : 0 < q ^ ((2 * (k : ℝ) - 3) / 2) := Real.rpow_pos_of_pos hq_pos _
    rw [hzero, norm_zero] at hnorm₁; linarith
  refine ⟨hq0, hγ0, ?_⟩
  set qu : ℂˣ := Units.mk0 (q : ℂ) hq0; set γu : ℂˣ := Units.mk0 γ₁ hγ0
  obtain ⟨_, hb1, hb2, hb3, _⟩ := saitoKurokawa_spinorRoots qu γu γ₂ k hk hγ
  have hnorm₂ : ‖γ₂‖ = q ^ ((2 * (k : ℝ) - 3) / 2) := by
    have hprod_norm : ‖γ₁‖ * ‖γ₂‖ = q ^ (2 * k - 3) := by
      rw [← norm_mul, hγ, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos)]
    have hexp2 : ((2 * (k : ℝ) - 3) / 2) + ((2 * (k : ℝ) - 3) / 2) = ((2 * k - 3 : ℕ) : ℝ) := by
      have hk3 : 3 ≤ 2 * k := by omega
      rw [Nat.cast_sub hk3]; push_cast; ring
    have hsq : q ^ ((2 * (k : ℝ) - 3) / 2) * q ^ ((2 * (k : ℝ) - 3) / 2) = q ^ (2 * k - 3) := by
      rw [← Real.rpow_add hq_pos, hexp2, Real.rpow_natCast]
    rw [hnorm₁] at hprod_norm
    exact mul_left_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hq_pos _)) (hprod_norm.trans hsq.symm)
  have hnorm_b3 : ‖(saitoKurokawaSatake qu γu k).spinorRoot 3‖ = q ^ (k - 1) := by
    rw [hb3, norm_pow, Units.val_mk0, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos)]
  have hlt : q ^ ((2 * (k : ℝ) - 3) / 2) < q ^ (k - 1) := by
    rw [← Real.rpow_natCast q (k - 1)]
    refine Real.rpow_lt_rpow_of_exponent_lt hq_gt_one ?_
    have hk_ge : 1 ≤ k := by omega
    rw [Nat.cast_sub hk_ge, Nat.cast_one]; linarith
  have hb1' : ‖(saitoKurokawaSatake qu γu k).spinorRoot 1‖ = q ^ ((2 * (k : ℝ) - 3) / 2) := by
    rw [hb1]; exact hnorm₁
  refine ⟨hb1', by rw [hb2, hnorm₂], ne_of_gt hlt, by rwa [hnorm_b3], fun htemp => ?_⟩
  have h3 := htemp 3; rw [hnorm_b3] at h3; exact (ne_of_gt hlt) h3

/-- Yoshida endoscopic Ramanujan preservation: whenever two elliptic eigenforms of weights
$k_1 + k_2 - 2$ and $k_1 - k_2 + 2$ ($k_1 \ge k_2 \ge 2$) satisfy Deligne's bound at $q > 0$,
all four spinor roots of `yoshidaSatake` satisfy $|\beta_j| = q^{(k_1 + k_2 - 3) / 2}$. -/
theorem isRamanujanTempered_yoshidaSatake (q : ℝ) (hq : 0 < q) (k₁ k₂ : ℕ)
    (hk₂ : 2 ≤ k₂) (hk₁ : k₂ ≤ k₁) (γ₁ γ₂ η₁ η₂ : ℂ)
    (hγ : γ₁ * γ₂ = (q : ℂ) ^ (k₁ + k₂ - 3))
    (hη : η₁ * η₂ = (q : ℂ) ^ (k₁ - k₂ + 1))
    (hnorm_γ₁ : ‖γ₁‖ = q ^ (((k₁ : ℝ) + (k₂ : ℝ) - 3) / 2))
    (hnorm_γ₂ : ‖γ₂‖ = q ^ (((k₁ : ℝ) + (k₂ : ℝ) - 3) / 2))
    (hnorm_η₁ : ‖η₁‖ = q ^ (((k₁ : ℝ) - (k₂ : ℝ) + 1) / 2))
    (hnorm_η₂ : ‖η₂‖ = q ^ (((k₁ : ℝ) - (k₂ : ℝ) + 1) / 2)) :
    ∃ (hq0 : (q : ℂ) ≠ 0) (hγ0 : γ₁ ≠ 0) (hη0 : η₁ ≠ 0),
      IsRamanujanTempered
        (yoshidaSatake (Units.mk0 (q : ℂ) hq0) (Units.mk0 γ₁ hγ0) (Units.mk0 η₁ hη0) k₁ k₂)
        q ((k₁ : ℝ) + (k₂ : ℝ) - 3) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  have hγ0 : γ₁ ≠ 0 := fun hz => by
    have hp : 0 < q ^ (((k₁ : ℝ) + (k₂ : ℝ) - 3) / 2) := Real.rpow_pos_of_pos hq _
    rw [hz, norm_zero] at hnorm_γ₁; linarith
  have hη0 : η₁ ≠ 0 := fun hz => by
    have hp : 0 < q ^ (((k₁ : ℝ) - (k₂ : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hq _
    rw [hz, norm_zero] at hnorm_η₁; linarith
  refine ⟨hq0, hγ0, hη0, ?_⟩
  set qu : ℂˣ := Units.mk0 (q : ℂ) hq0
  set γu : ℂˣ := Units.mk0 γ₁ hγ0; set ηu : ℂˣ := Units.mk0 η₁ hη0
  obtain ⟨hb0, hb1, hb2, hb3, _⟩ := yoshida_spinorRoots qu γu ηu γ₂ η₂ k₁ k₂ hk₂ hk₁ hγ hη
  have hexp_real : ((k₂ - 2 : ℕ) : ℝ) + (((k₁ : ℝ) - (k₂ : ℝ) + 1) / 2) =
      (((k₁ : ℝ) + (k₂ : ℝ) - 3) / 2) := by rw [Nat.cast_sub hk₂, Nat.cast_ofNat]; linarith
  have htwist_norm : ∀ z : ℂ, ‖z‖ = q ^ (((k₁ : ℝ) - (k₂ : ℝ) + 1) / 2) →
      ‖(qu : ℂ) ^ (k₂ - 2) * z‖ = q ^ (((k₁ : ℝ) + (k₂ : ℝ) - 3) / 2) := fun z hz => by
    rw [Units.val_mk0, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq),
      hz, ← Real.rpow_natCast q (k₂ - 2), ← Real.rpow_add hq, hexp_real]
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · rw [hb0]; exact htwist_norm η₁ hnorm_η₁
  · rw [hb1]; exact hnorm_γ₁
  · rw [hb2, hnorm_γ₂]
  · rw [hb3]; exact htwist_norm η₂ hnorm_η₂

end ArchimedeanClassification

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovSpinorEuler
