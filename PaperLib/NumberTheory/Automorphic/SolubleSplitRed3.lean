/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Landherr Sign Parity, Quadratic Place-Splitting, and Thorne Adequacy on `GL_n`

Elementary algebraic and group-theoretic foundations supporting unitary sign parity, quadratic
place-splitting polynomials, and Thorne's adequacy criterion on subgroups of `GL_n(K)`:

1. **Landherr Hermitian sign calculus and polarized parity**: triangular exponent
   `kottwitzExp n = n * (n - 1) / 2`, relative Hermitian sign `localHerSign p q`, global definite
   sign product `globalSignProd`, definite even-degree parity for `n % 4 ∈ {2, 3}`, and forced
   odd multiplier `m = -1` for `IsChtPolarized A m` in arbitrary odd rank `n`.
2. **Quadratic place-splitting polynomials and split-place unitary pairs**: explicit discriminants
   `splitQuadDisc S = (4 * ∏_{p ∈ S} p)^2 + 1`, non-squareness over `ℚ`, congruence `≡ 1 (mod 8)`,
   mod-`p` splitting `SplitsAtPrimes`, avoidance `DisjointRadicand`, and split-place matrix pairs
   `IsSplitUnitary A B` (`A * Bᵀ = 1 ∧ Bᵀ * A = 1`) in arbitrary rank `n`.
3. **Thorne adequacy on `GL_n(K)` and base-change preservation**: vanishing of `H^1(H, K)`
   (`ZeroGroupHom`) and trace-zero adjoint first cohomology `H^1(H, sl_n(K)) = 0` (`ZeroSlH1`,
   equivalent to `H^1(H, M_n(K)/K) = 0` when `(n : K) ≠ 0`), semisimple matrix span
   `semisimpleSpan H = ⊤`, consequences (`IsIrredSubgroup`, `HasScalarCent`, `ZeroSlInv`, vanishing
   of `K^n` invariants/coinvariants for `2 ≤ n`), Maschke coprime-order adequacy criterion, and
   preservation under linearly disjoint and coprime-index subgroup restrictions.
4. **General-rank monomial realizations and sharpness counterexamples**: cyclic-permutation and
   diagonal-sign wreath subgroups `signedCycleSubgroup n K`, diagonal subgroup `diagSignSubgroup`,
   upper-triangular unipotent subgroups `upperUnipSubgroup`, and characteristic `p ∣ n` trace
   obstructions.

All results hold under standard Lean axioms.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, *Publ. Math. IHÉS* **108** (2008), 1–181, Section 2.1 and
  Lemmas 4.1.2–4.3.2.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  *J. Inst. Math. Jussieu* **11** (2012), no. 4, 855–920, Section 2 and Section 7.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SolubleSplitRed3

/-!
## Section 1: Landherr Hermitian Sign Calculus and Polarized Parity
-/

/-- Triangular Landherr exponent `0 + 1 + ⋯ + (n - 1)` free of natural subtraction. -/
@[expose]
def kottwitzExp : ℕ → ℕ
  | 0 => 0
  | n + 1 => kottwitzExp n + n

/-- Local archimedean Landherr Hermitian sign `(-1)^(q + kottwitzExp (p + q))` of `(p, q)`. -/
@[expose]
def localHerSign (p q : ℕ) : ℤ := (-1 : ℤ) ^ (q + kottwitzExp (p + q))

/-- Product of compact `(n, 0)` Landherr signs across `deg` real archimedean places. -/
@[expose]
def archDefSign (n deg : ℕ) : ℤ := (localHerSign n 0) ^ deg

/-- Global sign product across `deg` real places and finite set `S`. -/
@[expose]
def globalSignProd (n deg : ℕ) (S : Finset ℕ) (eps : ℕ → ℤ) : ℤ :=
  archDefSign n deg * ∏ v ∈ S, eps v

/-- Predicate asserting quasi-split local unitary sign `eps v = 1` at every place `v ∈ S`. -/
@[expose]
def QuasiSplitAt (S : Finset ℕ) (eps : ℕ → ℤ) : Prop := ∀ v ∈ S, eps v = 1

/-- Clozel–Harris–Taylor polarization relation `Aᵀ = (-m) • A ∧ m ^ 2 = 1 ∧ IsUnit A.det`. -/
@[expose]
def IsChtPolarized {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (m : R) :
    Prop :=
  A.transpose = (-m) • A ∧ m ^ 2 = 1 ∧ IsUnit A.det

@[simp]
theorem archDefSign_zero (n : ℕ) : archDefSign n 0 = 1 :=
  pow_zero _

@[simp]
theorem globalSignProd_empty (n deg : ℕ) (eps : ℕ → ℤ) :
    globalSignProd n deg ∅ eps = archDefSign n deg := by
  simp [globalSignProd]

/-- Polynomial identity `2 * kottwitzExp n + n = n ^ 2` free of natural-number subtraction. -/
theorem two_mul_kottwitzExp_add (n : ℕ) : 2 * kottwitzExp n + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change 2 * (kottwitzExp m + m) + (m + 1) = (m + 1) ^ 2
    linarith [ih]

/-- Step-4 recurrence `kottwitzExp (n + 4) = kottwitzExp n + 4 * n + 6`. -/
theorem kottwitzExp_add_four (n : ℕ) : kottwitzExp (n + 4) = kottwitzExp n + 4 * n + 6 := by
  change kottwitzExp n + n + (n + 1) + (n + 2) + (n + 3) = kottwitzExp n + 4 * n + 6
  omega

/-- Parity classification of the triangular Landherr exponent: `Odd (kottwitzExp n)` iff
`n % 4 = 2 ∨ n % 4 = 3`. -/
theorem kottwitzExp_odd_iff (n : ℕ) : Odd (kottwitzExp n) ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  have hparity : ∀ k : ℕ, kottwitzExp n % 2 = (n % 4) * (n % 4 - 1) / 2 % 2 := by
    intro _
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_or_ge m 4 with hm4 | hm4
      · interval_cases m <;> rfl
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm4
        have hstep := kottwitzExp_add_four r
        have hmod : (r + 4) % 4 = r % 4 := by omega
        have ih_r := ih r (by omega)
        rw [hmod]
        omega
  have hmod2 : kottwitzExp n % 2 = (n % 4) * (n % 4 - 1) / 2 % 2 := hparity 0
  rw [Nat.odd_iff]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [h, hmod2]

/-- Every local Hermitian Landherr sign takes values in `{1, -1}`. -/
theorem localHerSign_dichotomy (p q : ℕ) : localHerSign p q = 1 ∨ localHerSign p q = -1 :=
  neg_one_pow_eq_or ℤ (q + kottwitzExp (p + q))

/-- The definite `(n, 0)` Landherr sign equals `-1` if and only if `n % 4 = 2 ∨ n % 4 = 3`. -/
theorem localHerSign_definite_eq_neg_one_iff (n : ℕ) :
    localHerSign n 0 = -1 ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  rw [localHerSign, zero_add, add_zero, neg_one_pow_eq_neg_one_iff_odd (by decide),
    kottwitzExp_odd_iff]

/-- The definite `(n, 0)` Landherr sign equals `+1` if and only if `n % 4 = 0 ∨ n % 4 = 1`. -/
theorem localHerSign_definite_eq_one_iff (n : ℕ) :
    localHerSign n 0 = 1 ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  rw [localHerSign, zero_add, add_zero, neg_one_pow_eq_one_iff_even (by decide),
    ← Nat.not_odd_iff_even, kottwitzExp_odd_iff]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  omega

/-- For `n % 4 ∈ {2, 3}`, the definite archimedean sign product across `deg` real places is
`(-1) ^ deg`. -/
theorem archDefSign_eq_neg_one_pow {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) (deg : ℕ) :
    archDefSign n deg = (-1 : ℤ) ^ deg := by
  rw [archDefSign, (localHerSign_definite_eq_neg_one_iff n).mpr hn]

/-- For `n % 4 ∈ {2, 3}`, `archDefSign n deg = 1` if and only if `Even deg`. -/
theorem archDefSign_eq_one_iff {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) (deg : ℕ) :
    archDefSign n deg = 1 ↔ Even deg := by
  rw [archDefSign_eq_neg_one_pow hn deg]
  exact neg_one_pow_eq_one_iff_even (by decide)

/-- When `eps` is quasi-split on `S`, `globalSignProd` reduces to `archDefSign n deg`. -/
theorem globalSignProd_of_quasiSplit {n deg : ℕ} {S : Finset ℕ} {eps : ℕ → ℤ}
    (hqs : QuasiSplitAt S eps) : globalSignProd n deg S eps = archDefSign n deg := by
  rw [globalSignProd, Finset.prod_eq_one hqs, mul_one]

/-- Landherr parity constraint: for `n % 4 ∈ {2, 3}`, definite signature and quasi-split `S`
force `Even deg`. -/
theorem even_deg_of_definite_quasiSplit {n deg : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3)
    {S : Finset ℕ} {eps : ℕ → ℤ} (hqs : QuasiSplitAt S eps)
    (hrec : globalSignProd n deg S eps = 1) : Even deg := by
  rw [globalSignProd_of_quasiSplit hqs] at hrec
  exact (archDefSign_eq_one_iff hn deg).mp hrec

/-- Any invertible skew-symmetric `n × n` matrix `Bᵀ = -B` over `K` (`2 ≠ 0`) forces `Even n`. -/
theorem even_rank_of_skewSymm_det {n : ℕ} {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {B : Matrix (Fin n) (Fin n) K} (hskew : B.transpose = -B) (hdet : B.det ≠ 0) : Even n := by
  have htr : B.transpose.det = B.det := Matrix.det_transpose B
  rw [hskew, ← neg_one_smul K B, Matrix.det_smul, Fintype.card_fin] at htr
  have hpow : (-1 : K) ^ n = 1 := mul_right_cancel₀ hdet (by rwa [one_mul])
  by_contra hnotEven
  rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hnotEven)] at hpow
  exact hchar (by linear_combination -hpow)

/-- Every skew-symmetric `n × n` matrix `Bᵀ = -B` of odd rank over a field with `2 ≠ 0` has
`B.det = 0`. -/
theorem skewSymm_det_zero_of_odd {n : ℕ} (hn : Odd n) {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    (B : Matrix (Fin n) (Fin n) K) (hskew : B.transpose = -B) : B.det = 0 := by
  by_contra hdet
  exact (Nat.not_even_iff_odd.mpr hn) (even_rank_of_skewSymm_det hchar hskew hdet)

/-- CHT Lemma 2.1.1: in arbitrary odd rank `n` (`2 ≠ 0`), `IsChtPolarized A m` forces `m = -1` and
`Aᵀ = A`. -/
theorem cht_odd_mult_of_polarized {n : ℕ} (hn : Odd n) {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} {m : K} (hpol : IsChtPolarized A m) :
    m = -1 ∧ A.transpose = A := by
  rcases hpol with ⟨htr, hsq, hunit⟩
  rcases mul_eq_zero.mp (show (m - 1) * (m + 1) = 0 by linear_combination hsq) with hm1 | hm_neg1
  · rw [sub_eq_zero.mp hm1, neg_one_smul] at htr
    exact False.elim (hunit.ne_zero (skewSymm_det_zero_of_odd hn hchar A htr))
  · have hm : m = -1 := eq_neg_of_add_eq_zero_left hm_neg1
    rw [hm, neg_neg, one_smul] at htr
    exact ⟨hm, htr⟩

/-- Sharpness: for `n % 4 ∈ {2, 3}` and odd `deg`, `globalSignProd = 1` forces a non-quasi-split
place in `S`. -/
theorem sharp_odd_deg_nonQuasiSplit {n deg : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) (hodd : Odd deg)
    {S : Finset ℕ} {eps : ℕ → ℤ} (hrec : globalSignProd n deg S eps = 1) :
    ¬ QuasiSplitAt S eps ∧ ∃ v ∈ S, eps v ≠ 1 := by
  have hnotQS : ¬ QuasiSplitAt S eps := fun hqs =>
    (Nat.not_even_iff_odd.mpr hodd) (even_deg_of_definite_quasiSplit hn hqs hrec)
  refine ⟨hnotQS, ?_⟩
  by_contra hall
  refine hnotQS fun v hv => ?_
  by_contra hne
  exact hall ⟨v, hv, hne⟩

/-- Sharpness: over any field with `2 ≠ 0` and any odd rank `n`, no `n × n` matrix satisfies
`IsChtPolarized A 1`. -/
theorem sharp_cht_even_mult_of_odd {n : ℕ} (hn : Odd n) {K : Type*} [Field K]
    (hchar : (2 : K) ≠ 0) : ¬ ∃ A : Matrix (Fin n) (Fin n) K, IsChtPolarized A 1 := by
  rintro ⟨A, hpol⟩
  have hm : (1 : K) = -1 := (cht_odd_mult_of_polarized hn hchar hpol).1
  exact hchar (by linear_combination hm)

example : IsChtPolarized (1 : Matrix (Fin 3) (Fin 3) ℚ) (-1 : ℚ) :=
  ⟨by rw [Matrix.transpose_one, neg_neg, one_smul], by norm_num,
    by rw [Matrix.det_one]; exact isUnit_one⟩

/-!
## Section 2: Quadratic Place-Splitting Polynomials and Split-Place Unitary Pairs
-/

/-- Base modulus `4 * ∏ p ∈ S, p` forcing `2`-adic and mod-`p` quadratic splitting on `S`. -/
@[expose]
def splitStepBase (S : Finset ℕ) : ℕ := 4 * ∏ p ∈ S, p

/-- Positive quadratic radicand `(splitStepBase S) ^ 2 + 1`. -/
@[expose]
def splitQuadDisc (S : Finset ℕ) : ℕ := (splitStepBase S) ^ 2 + 1

/-- Monic quadratic polynomial `X ^ 2 - C (splitQuadDisc S)` over `R`. -/
@[expose]
noncomputable def splitQuadPoly (R : Type*) [CommRing R] (S : Finset ℕ) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C (splitQuadDisc S : R)

/-- Predicate asserting `X ^ 2 - d` has distinct roots `±r` in `ZMod p` for all `p ∈ S`. -/
@[expose]
def SplitsAtPrimes (d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∃ r : ZMod p, r ^ 2 = (d : ZMod p) ∧ r ≠ -r

/-- Predicate asserting `d ≥ 2` is non-square in `ℚ` and coprime to every integer in `A`. -/
@[expose]
def DisjointRadicand (d : ℕ) (A : Finset ℕ) : Prop :=
  2 ≤ d ∧ ¬ IsSquare (d : ℚ) ∧ ∀ q ∈ A, Nat.Coprime d q

/-- Split-place rank-`n` unitary relation `A * Bᵀ = 1 ∧ Bᵀ * A = 1` on `M_n(R)`. -/
@[expose]
def IsSplitUnitary {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  A * B.transpose = 1 ∧ B.transpose * A = 1

/-- When every element of `S` is positive, `4 ≤ splitStepBase S`. -/
theorem splitStepBase_ge_four {S : Finset ℕ} (hpos : ∀ p ∈ S, 1 ≤ p) : 4 ≤ splitStepBase S := by
  rw [splitStepBase]
  have hprod : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod hpos
  omega

/-- For every finite set `S`, `splitQuadDisc S ≡ 1 (mod 8)`. -/
theorem splitQuadDisc_mod_eight (S : Finset ℕ) : splitQuadDisc S % 8 = 1 := by
  rw [splitQuadDisc, splitStepBase]
  have hdiv : 8 ∣ (4 * ∏ p ∈ S, p) ^ 2 := ⟨2 * (∏ p ∈ S, p) ^ 2, by ring⟩
  omega

/-- Trapped between `B ^ 2` and `(B + 1) ^ 2`, `splitQuadDisc S` is not a square in `ℚ`. -/
theorem not_isSquare_splitQuadDisc {S : Finset ℕ} (hpos : ∀ p ∈ S, 1 ≤ p) :
    ¬ IsSquare (splitQuadDisc S : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨k, hk⟩
  have hB : 4 ≤ splitStepBase S := splitStepBase_ge_four hpos
  rw [splitQuadDisc] at hk
  rcases le_or_gt k (splitStepBase S) with hle | hgt
  · have hmul := Nat.mul_le_mul hle hle
    nlinarith
  · have hmul := Nat.mul_le_mul (show splitStepBase S + 1 ≤ k from hgt) hgt
    nlinarith

/-- Irreducibility witness over `ℚ`: `splitQuadPoly ℚ S` has no rational root. -/
theorem splitQuadPoly_no_rat_root {S : Finset ℕ} (hpos : ∀ p ∈ S, 1 ≤ p) (q : ℚ) :
    Polynomial.eval q (splitQuadPoly ℚ S) ≠ 0 := by
  intro heval
  rw [splitQuadPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  exact not_isSquare_splitQuadDisc hpos ⟨q, by linear_combination -heval⟩

/-- Sign-change witness: `splitQuadPoly ℚ S` is negative at `0` and positive at `B_S + 2`. -/
theorem splitQuadPoly_sign_change (S : Finset ℕ) :
    Polynomial.eval (0 : ℚ) (splitQuadPoly ℚ S) < 0 ∧
      0 < Polynomial.eval ((splitStepBase S : ℚ) + 2) (splitQuadPoly ℚ S) := by
  rw [splitQuadPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [splitQuadDisc]
  push_cast
  have hnn : (0 : ℚ) ≤ (splitStepBase S : ℚ) := Nat.cast_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Modulo every integer `p ∈ S`, `splitQuadPoly (ZMod p) S` factors as `(X - 1) * (X + 1)`. -/
theorem splitQuadPoly_factors_mod {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    splitQuadPoly (ZMod p) S = (Polynomial.X - 1) * (Polynomial.X + 1) := by
  have hzero : (splitStepBase S : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) 4)
  have hone : (splitQuadDisc S : ZMod p) = 1 := by
    rw [splitQuadDisc]
    push_cast
    rw [hzero]
    ring
  rw [splitQuadPoly, hone, map_one]
  ring

/-- Clozel–Harris–Taylor Lemma 4.1.2: `splitQuadDisc (S ∪ A)` splits modulo every odd `p ∈ S`. -/
theorem splitsAtPrimes_splitQuadDisc {S A : Finset ℕ} (hodd : ∀ p ∈ S, 3 ≤ p) :
    SplitsAtPrimes (splitQuadDisc (S ∪ A)) S := by
  intro p hp
  have hdvd : p ∣ splitStepBase (S ∪ A) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_union_left A hp)) 4
  have hzero : (splitStepBase (S ∪ A) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  refine ⟨1, ?_, fun heq => ?_⟩
  · rw [splitQuadDisc]
    push_cast
    rw [hzero]
    ring
  · have hsum : (1 : ZMod p) + 1 = 0 := by linear_combination heq
    have htwo : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast hsum
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    have hge3 : 3 ≤ p := hodd p hp
    omega

/-- Clozel–Harris–Taylor Lemma 4.1.2–4.1.3 avoidance: `splitQuadDisc (S ∪ A)` is non-square and
coprime to `A`. -/
theorem disjointRadicand_splitQuadDisc {S A : Finset ℕ} (hpos : ∀ p ∈ S ∪ A, 1 ≤ p) :
    DisjointRadicand (splitQuadDisc (S ∪ A)) A := by
  have hB : 4 ≤ splitStepBase (S ∪ A) := splitStepBase_ge_four hpos
  have hge2 : 2 ≤ splitQuadDisc (S ∪ A) := by
    rw [splitQuadDisc]
    nlinarith
  refine ⟨hge2, not_isSquare_splitQuadDisc hpos, fun q hq => Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  have hdvdB : q ∣ splitStepBase (S ∪ A) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_union_right S hq)) 4
  have hg1 : Nat.gcd (splitQuadDisc (S ∪ A)) q ∣ splitQuadDisc (S ∪ A) := Nat.gcd_dvd_left _ _
  have hgB : Nat.gcd (splitQuadDisc (S ∪ A)) q ∣ (splitStepBase (S ∪ A)) ^ 2 :=
    (sq (splitStepBase (S ∪ A))) ▸ dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) hdvdB) _
  rw [splitQuadDisc] at hg1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hgB).mp hg1)

/-- Every `DisjointRadicand d A` admits a prime divisor `p ∣ d` strictly outside `A`. -/
theorem prime_divisor_outside_of_disjoint {d : ℕ} {A : Finset ℕ} (hd : DisjointRadicand d A) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ d ∧ p ∉ A := by
  rcases hd with ⟨hge2, _, hcop⟩
  obtain ⟨p, hpPrime, hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  exact ⟨p, hpPrime, hpDvd, fun hpA =>
    hpPrime.not_dvd_one ((hcop p hpA).gcd_eq_one ▸ Nat.dvd_gcd hpDvd (dvd_refl p))⟩

/-- Degree parity along a soluble tower containing at least one even step. -/
theorem even_soluble_tower_deg (degBase : ℕ) {steps : List ℕ} (hEven : ∃ d ∈ steps, Even d) :
    Even (degBase * steps.prod) := by
  rcases hEven with ⟨d, hdMem, k, rfl⟩
  rcases List.dvd_prod hdMem with ⟨m, hm⟩
  refine ⟨degBase * k * m, ?_⟩
  rw [hm]
  ring

/-- Parameterization of split-place rank-`n` unitary pairs `(g.val, g.invᵀ)` by `GL_n(R)`. -/
theorem isSplitUnitary_gl_param {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : IsSplitUnitary g.val g.inv.transpose :=
  ⟨(Matrix.transpose_transpose g.inv).symm ▸ g.val_inv,
    (Matrix.transpose_transpose g.inv).symm ▸ g.inv_val⟩

/-- Uniqueness of the second factor in `IsSplitUnitary A B`. -/
theorem isSplitUnitary_unique_partner {n : ℕ} {R : Type*} [CommRing R]
    {A B₁ B₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : IsSplitUnitary A B₁) (h₂ : IsSplitUnitary A B₂) : B₁ = B₂ := by
  have htr : B₁.transpose = B₂.transpose := by
    calc
      B₁.transpose = B₁.transpose * (A * B₂.transpose) := by rw [h₂.1, mul_one]
      _ = (B₁.transpose * A) * B₂.transpose := (mul_assoc _ _ _).symm
      _ = B₂.transpose := by rw [h₁.2, one_mul]
  rw [← Matrix.transpose_transpose B₁, htr, Matrix.transpose_transpose]

/-- Multiplicative closure of `IsSplitUnitary` under componentwise matrix multiplication. -/
theorem isSplitUnitary_mul {n : ℕ} {R : Type*} [CommRing R] {A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : IsSplitUnitary A₁ B₁) (h₂ : IsSplitUnitary A₂ B₂) :
    IsSplitUnitary (A₁ * A₂) (B₁ * B₂) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, mul_assoc A₁, ← mul_assoc A₂, h₂.1, one_mul, h₁.1]
  · rw [Matrix.transpose_mul, mul_assoc B₂.transpose, ← mul_assoc B₁.transpose, h₁.2, one_mul, h₂.2]

/-!
## Section 3: Thorne Adequacy on `GL_n(K)` and Coprime / Linearly-Disjoint Base Change
-/

/-- Vanishing of additive group homomorphisms `H → (R, +)` (`H^1(H, R) = 0` for trivial action). -/
@[expose]
def ZeroGroupHom {G : Type*} [Group G] (H : Subgroup G) (R : Type*) [AddCommGroup R] : Prop :=
  ∀ φ : H → R, (∀ x y : H, φ (x * y) = φ x + φ y) → ∀ x : H, φ x = 0

/-- Vanishing of first cohomology `H^1(H, sl_n(K)) = 0` for conjugation on trace-zero matrices:
every inhomogeneous `1`-cocycle `c : H → sl_n(K)` is a principal `1`-coboundary
`x ↦ x * X * x⁻¹ - X` for some `X ∈ sl_n(K)`. -/
@[expose]
def ZeroSlH1 {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ c : H → Matrix (Fin n) (Fin n) K,
    (∀ x : H, Matrix.trace (c x) = 0) →
    (∀ x y : H, c (x * y) = c x + x.1.val * c y * x.1⁻¹.val) →
    ∃ X : Matrix (Fin n) (Fin n) K,
      Matrix.trace X = 0 ∧ ∀ x : H, c x = x.1.val * X * x.1⁻¹.val - X

/-- Vanishing of first cohomology `H^1(H, M_n(K) / K · I_n) = 0`: every `1`-cocycle modulo scalar
matrices is a `1`-coboundary modulo scalar matrices. -/
@[expose]
def ZeroQuotScalarH1 {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ c : H → Matrix (Fin n) (Fin n) K,
    (∀ x y : H, ∃ α : K, c (x * y) - (c x + x.1.val * c y * x.1⁻¹.val) = α • (1 : Matrix _ _ K)) →
    ∃ X : Matrix (Fin n) (Fin n) K, ∀ x : H,
      ∃ β : K, c x - (x.1.val * X * x.1⁻¹.val - X) = β • (1 : Matrix _ _ K)

/-- Irreducibility of `Fin n → K` under `H ≤ GL_n(K)`: every `H`-stable subspace is `⊥` or `⊤`. -/
@[expose]
def IsIrredSubgroup {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ W : Submodule K (Fin n → K), (∀ g ∈ H, ∀ v ∈ W, g.val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Scalar matrix centralizer `Z_{M_n(R)}(H) = R · I_n`. -/
@[expose]
def HasScalarCent {n : ℕ} {R : Type*} [CommRing R]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) R,
    (∀ g ∈ H, g.val * X = X * g.val) → ∃ c : R, X = Matrix.diagonal (fun _ => c)

/-- Vanishing of trace-zero invariants `H^0(H, sl_n(R)) = 0`. -/
@[expose]
def ZeroSlInv {n : ℕ} {R : Type*} [CommRing R]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) R,
    Matrix.trace X = 0 → (∀ g ∈ H, g.val * X = X * g.val) → X = 0

/-- Algebraic semisimplicity of `A ∈ M_n(K)` via annihilation by a separable polynomial. -/
@[expose]
def IsSemisimpleMat {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Polynomial K, P.Separable ∧ Polynomial.aeval A P = 0

/-- The `K`-subspace of `M_n(K)` spanned by the semisimple elements of `H ≤ GL_n(K)`. -/
@[expose]
def semisimpleSpan {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ H, IsSemisimpleMat g.val ∧ g.val = A }

/-- Thorne adequacy (Thorne 2012, Definition 2.3) for a subgroup `H ≤ GL_n(K)` over a field `K`:
`(n : K) ≠ 0`, `H^1(H, K) = 0`, `H^1(H, sl_n(K)) = 0`, and `semisimpleSpan H = ⊤`. -/
@[expose]
def IsThorneAdequate {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  (n : K) ≠ 0 ∧ ZeroGroupHom H K ∧ ZeroSlH1 H ∧ semisimpleSpan H = ⊤

private theorem trace_conj {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (g.val * X * g⁻¹.val) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

private theorem trace_diagonal_const {n : ℕ} {R : Type*} [CommRing R] (c : R) :
    Matrix.trace (Matrix.diagonal (fun _ : Fin n => c)) = (n : R) * c := by
  rw [Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- When `(n : K) ≠ 0`, `HasScalarCent H` is equivalent to `ZeroSlInv H`. -/
theorem hasScalarCent_iff_zeroSlInv {n : ℕ} {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : HasScalarCent H ↔ ZeroSlInv H := by
  constructor
  · intro hsc X htr hcomm
    obtain ⟨c, rfl⟩ := hsc X hcomm
    rw [trace_diagonal_const] at htr
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left hn
    subst hc0
    exact Matrix.diagonal_zero
  · intro hsl X hcomm
    let c : K := (n : K)⁻¹ * Matrix.trace X
    let Y : Matrix (Fin n) (Fin n) K := X - Matrix.diagonal (fun _ => c)
    have htrY : Matrix.trace Y = 0 := by
      dsimp only [Y, c]
      rw [Matrix.trace_sub, trace_diagonal_const, ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
        sub_self]
    have hcommY : ∀ g ∈ H, g.val * Y = Y * g.val := by
      intro g hg
      have hsc_eq : Matrix.diagonal (fun _ : Fin n => c) =
          algebraMap K (Matrix (Fin n) (Fin n) K) c := (Matrix.algebraMap_eq_diagonal c).symm
      dsimp only [Y]
      rw [mul_sub, sub_mul, hcomm g hg, hsc_eq, Algebra.commutes]
    exact ⟨c, sub_eq_zero.mp (hsl Y htrY hcommY)⟩

/-- When `(n : K) ≠ 0`, `H^1(H, sl_n(K)) = 0` is equivalent to `H^1(H, M_n(K) / K · I_n) = 0`. -/
theorem zeroSlH1_iff_zeroQuotScalarH1 {n : ℕ} {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    ZeroSlH1 H ↔ ZeroQuotScalarH1 H := by
  have htr1 : Matrix.trace (1 : Matrix (Fin n) (Fin n) K) = (n : K) := by
    rw [← Matrix.diagonal_one, trace_diagonal_const, mul_one]
  have hconj1 : ∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (α : K),
      g.val * (α • (1 : Matrix (Fin n) (Fin n) K)) * g⁻¹.val = α • (1 : Matrix (Fin n) (Fin n) K) :=
    fun g α => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
  constructor
  · intro hsl c hc
    let c₀ : H → Matrix (Fin n) (Fin n) K :=
      fun x => c x - ((n : K)⁻¹ * (c x).trace) • (1 : Matrix (Fin n) (Fin n) K)
    have htr₀ : ∀ x : H, Matrix.trace (c₀ x) = 0 := fun x => by
      dsimp only [c₀]
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, mul_comm _ (n : K),
        ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
    have hcoc₀ : ∀ x y : H, c₀ (x * y) = c₀ x + x.1.val * c₀ y * x.1⁻¹.val := fun x y => by
      rcases hc x y with ⟨α, hα⟩
      have htr_eq := congr_arg Matrix.trace hα
      rw [Matrix.trace_sub, Matrix.trace_add, trace_conj, Matrix.trace_smul, smul_eq_mul, htr1]
        at htr_eq
      have hα_eq : α = (n : K)⁻¹ * ((c (x * y)).trace - ((c x).trace + (c y).trace)) := by
        rw [htr_eq, mul_comm α (n : K), ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      dsimp only [c₀]
      rw [Matrix.mul_sub, Matrix.sub_mul, hconj1]
      have hsub : c (x * y) - (c x + x.1.val * c y * x.1⁻¹.val) =
          ((n : K)⁻¹ * (c (x * y)).trace -
            ((n : K)⁻¹ * (c x).trace + (n : K)⁻¹ * (c y).trace)) • (1 : Matrix _ _ K) := by
        rw [hα, hα_eq]
        congr 1
        ring
      rw [sub_smul, add_smul] at hsub
      exact sub_eq_zero.mp (by
        calc c (x * y) - ((n : K)⁻¹ * (c (x * y)).trace) • 1 -
              (c x - ((n : K)⁻¹ * (c x).trace) • 1 +
                (x.1.val * c y * x.1⁻¹.val - ((n : K)⁻¹ * (c y).trace) • 1))
            = (c (x * y) - (c x + x.1.val * c y * x.1⁻¹.val)) -
                (((n : K)⁻¹ * (c (x * y)).trace) • (1 : Matrix _ _ K) -
                  (((n : K)⁻¹ * (c x).trace) • 1 + ((n : K)⁻¹ * (c y).trace) • 1)) := by abel
          _ = 0 := by rw [hsub, sub_self])
    obtain ⟨X, _, hX⟩ := hsl c₀ htr₀ hcoc₀
    refine ⟨X, fun x => ⟨(n : K)⁻¹ * (c x).trace, ?_⟩⟩
    have hx := hX x
    dsimp only [c₀] at hx
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hx).trans (add_comm _ _))
  · intro hquot c htr hcoc
    obtain ⟨X, hX⟩ := hquot c (fun x y => ⟨0, by rw [hcoc x y, sub_self, zero_smul]⟩)
    let X₀ : Matrix (Fin n) (Fin n) K := X - ((n : K)⁻¹ * X.trace) • (1 : Matrix _ _ K)
    refine ⟨X₀, ?_, fun x => ?_⟩
    · dsimp only [X₀]
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, mul_comm _ (n : K),
        ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
    · rcases hX x with ⟨β, hβ⟩
      have htr_β := congr_arg Matrix.trace hβ
      rw [Matrix.trace_sub, Matrix.trace_sub, trace_conj, sub_self, htr x, sub_zero,
        Matrix.trace_smul, smul_eq_mul, htr1] at htr_β
      have hβ0 : β = 0 := (mul_eq_zero.mp (by linear_combination -htr_β)).resolve_right hn
      rw [hβ0, zero_smul, sub_eq_zero] at hβ
      dsimp only [X₀]
      rw [hβ, Matrix.mul_sub, Matrix.sub_mul, hconj1]
      abel

private theorem coprime_X_sub_C {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        (-Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
        Polynomial.C (b - a)⁻¹ * Polynomial.C b - Polynomial.C (b - a)⁻¹ * Polynomial.C a := by ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_mul, ← map_mul, ← map_sub, ← mul_sub]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private theorem separable_prod_X_sub_C {K : Type*} [Field K] (s : Finset K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.separable_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Polynomial.separable_X_sub_C.mul ih (IsCoprime.prod_right fun b hb => ?_)
    exact coprime_X_sub_C (fun h => ha (h ▸ hb))

private theorem aeval_diag_X_sub_C {n : ℕ} {K : Type*} [Field K] (d : Fin n → K) (a : K) :
    Polynomial.aeval (Matrix.diagonal d) (Polynomial.X - Polynomial.C a) =
      Matrix.diagonal (fun i => d i - a) := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Matrix.algebraMap_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem aeval_diag_prod_X_sub_C {n : ℕ} {K : Type*} [Field K] (d : Fin n → K)
    (s : Finset K) :
    Polynomial.aeval (Matrix.diagonal d) (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) =
      Matrix.diagonal (fun i => ∏ a ∈ s, (d i - a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.diagonal_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, aeval_diag_X_sub_C, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [Finset.prod_insert ha]

/-- Every diagonal `n × n` matrix over a field `K` is semisimple. -/
theorem isSemisimpleMat_diagonal {n : ℕ} {K : Type*} [Field K] (d : Fin n → K) :
    IsSemisimpleMat (Matrix.diagonal d) := by
  classical
  let s : Finset K := Finset.univ.image d
  refine ⟨∏ a ∈ s, (Polynomial.X - Polynomial.C a), separable_prod_X_sub_C s, ?_⟩
  rw [aeval_diag_prod_X_sub_C, ← Matrix.diagonal_zero]
  congr 1
  ext i
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (sub_self (d i))

/-- Every matrix with `A ^ m = c • I_n` (`m ≠ 0`, `c ≠ 0` in `K`) is semisimple. -/
theorem isSemisimpleMat_of_pow_scalar {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {m : ℕ} {c : K} (hc : c ≠ 0) (hm : (m : K) ≠ 0)
    (hpow : A ^ m = Matrix.diagonal (fun _ => c)) : IsSemisimpleMat A := by
  let u : Kˣ := Units.mk0 c hc
  refine ⟨Polynomial.X ^ m - Polynomial.C (u : K),
    Polynomial.separable_X_pow_sub_C_unit u (IsUnit.mk0 (m : K) hm), ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Matrix.algebraMap_eq_diagonal]
  change A ^ m - Matrix.diagonal (fun _ => c) = 0
  rw [hpow, sub_self]

/-- Special case `c = 1`: every matrix of finite order `m` invertible in `K` is semisimple. -/
theorem isSemisimpleMat_of_pow_eq_one {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {m : ℕ} (hm : (m : K) ≠ 0) (hpow : A ^ m = 1) :
    IsSemisimpleMat A := by
  apply isSemisimpleMat_of_pow_scalar one_ne_zero hm
  rw [hpow, Matrix.diagonal_one]

/-- Vanishing of `Hom(H, (K, +))` whenever `(|H| : K) ≠ 0`. -/
theorem zeroGroupHom_of_card_ne_zero {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
    (K : Type*) [Field K] (hcard : (Fintype.card H : K) ≠ 0) : ZeroGroupHom H K := by
  intro φ hadd x
  have hzero : φ 1 = 0 := by
    have h11 := hadd 1 1
    rw [mul_one] at h11
    linear_combination -h11
  have hpow : ∀ k : ℕ, φ (x ^ k) = (k : K) * φ x := fun k => by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hzero]
    | succ m ih =>
      rw [pow_succ, hadd, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hc := hpow (Fintype.card H)
  rw [pow_card_eq_one, hzero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left hcard

/-- Maschke averaging for `H^1(H, sl_n(K))`: whenever `(|H| : K) ≠ 0`, `ZeroSlH1 H` holds. -/
theorem zeroSlH1_of_card_ne_zero {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Fintype H]
    (hcard : (Fintype.card H : K) ≠ 0) : ZeroSlH1 H := by
  intro c htr hcoc
  let S : Matrix (Fin n) (Fin n) K := ∑ y : H, c y
  let X : Matrix (Fin n) (Fin n) K := -((Fintype.card H : K)⁻¹ • S)
  refine ⟨X, ?_, fun x => ?_⟩
  · dsimp only [X, S]
    rw [Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_sum]
    simp [htr]
  · have hsum_eq : ∑ y : H, c (x * y) = S :=
      Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl
    have hsum_coc : ∑ y : H, c (x * y) =
        (Fintype.card H : K) • c x + x.1.val * S * x.1⁻¹.val := by
      simp_rw [hcoc x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul K]
      congr 1
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hmul : (Fintype.card H : K) • c x = x.1.val * (-S) * x.1⁻¹.val - (-S) := by
      rw [hsum_eq] at hsum_coc
      rw [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
      exact (eq_sub_of_add_eq hsum_coc.symm).trans (sub_eq_neg_add _ _)
    have hinv := congr_arg ((Fintype.card H : K)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ hcard, one_smul, smul_sub] at hinv
    rw [hinv]
    dsimp only [X]
    simp only [Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]

private theorem center_matrix_scalar {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (hcomm : ∀ A : Matrix (Fin n) (Fin n) R, A * X = X * A) :
    ∃ c : R, X = Matrix.diagonal (fun _ => c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Matrix.ext fun i => i.elim0⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨X i₀ i₀, Matrix.ext fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      have hc := congr_fun (congr_fun (hcomm (Matrix.single i i₀ (1 : R))) i) i₀
      simpa [Matrix.mul_apply, Matrix.single_apply] using hc.symm
    · have hc := congr_fun (congr_fun (hcomm (Matrix.single i i (1 : R))) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply, true_and] at hc
      have hlhs : (∑ k : Fin n, (if i = k then (1 : R) else 0) * X k j) = X i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · exact fun hmem => absurd (Finset.mem_univ _) hmem
      have hrhs : (∑ k : Fin n, X i k * (if i = k ∧ i = j then (1 : R) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hij]
      rw [← hlhs, hc, hrhs, Matrix.diagonal_apply_ne _ hij]

private theorem scalarCent_of_groupSpan_top {n : ℕ} {R : Type*} [CommRing R]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)}
    (hspan : Submodule.span R { A : Matrix (Fin n) (Fin n) R | ∃ g ∈ H, g.val = A } = ⊤) :
    HasScalarCent H := by
  intro X hcomm
  let C : Submodule R (Matrix (Fin n) (Fin n) R) :=
    { carrier := { A | A * X = X * A }
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB => by
        change (A + B) * X = X * (A + B)
        rw [add_mul, mul_add, hA, hB]
      smul_mem' := fun r {A} hA => by
        change (r • A) * X = X * (r • A)
        rw [Matrix.smul_mul, Matrix.mul_smul, hA] }
  have hle : Submodule.span R { A : Matrix (Fin n) (Fin n) R | ∃ g ∈ H, g.val = A } ≤ C := by
    rw [Submodule.span_le]
    rintro A ⟨g, hg, rfl⟩
    exact hcomm g hg
  rw [hspan] at hle
  exact center_matrix_scalar X (fun _ => hle Submodule.mem_top)

private theorem irred_of_groupSpan_top {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hspan : Submodule.span K { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ H, g.val = A } = ⊤) :
    IsIrredSubgroup H := by
  intro W hinv
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      refine hbot (eq_bot_iff.mpr fun v hv => ?_)
      by_contra hv0
      exact hall ⟨v, hv, hv0⟩
    rcases hex with ⟨v, hvW, hvNe⟩
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hvNe
    let Mv : Submodule K (Matrix (Fin n) (Fin n) K) :=
      { carrier := { A | A.mulVec v ∈ W }
        zero_mem' := by simp
        add_mem' := fun {A B} hA hB => by
          change (A + B).mulVec v ∈ W
          rw [Matrix.add_mulVec]
          exact W.add_mem hA hB
        smul_mem' := fun c {A} hA => by
          change (c • A).mulVec v ∈ W
          rw [Matrix.smul_mulVec]
          exact W.smul_mem c hA }
    have hle : Submodule.span K { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ H, g.val = A } ≤ Mv := by
      rw [Submodule.span_le]
      rintro A ⟨g, hg, rfl⟩
      exact hinv g hg v hvW
    rw [hspan] at hle
    rw [eq_top_iff]
    intro w _
    let A : Matrix (Fin n) (Fin n) K := fun i j => if j = j₀ then w i * (v j₀)⁻¹ else 0
    have hA : A.mulVec v ∈ W := hle Submodule.mem_top
    have heq : A.mulVec v = w := by
      ext i
      simp only [Matrix.mulVec, dotProduct, A, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
    rwa [heq] at hA

/-- Spanning `M_n(K)` by semisimple elements of `H` implies `HasScalarCent H`. -/
theorem hasScalarCent_of_semisimpleSpan_top {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hspan : semisimpleSpan H = ⊤) :
    HasScalarCent H := by
  apply scalarCent_of_groupSpan_top
  rw [eq_top_iff, ← hspan]
  exact Submodule.span_mono fun _ ⟨g, hg, _, h⟩ => ⟨g, hg, h⟩

/-- Over any field `K`, spanning `M_n(K)` by semisimple elements implies `IsIrredSubgroup H`. -/
theorem isIrredSubgroup_of_semisimpleSpan_top {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hspan : semisimpleSpan H = ⊤) :
    IsIrredSubgroup H := by
  apply irred_of_groupSpan_top
  rw [eq_top_iff, ← hspan]
  exact Submodule.span_mono fun _ ⟨g, hg, _, h⟩ => ⟨g, hg, h⟩

/-- Thorne (2012) Lemma 2.4: when `(n : K) ≠ 0`, `(|H| : K) ≠ 0`, and `H` spans `M_n(K)`, `H` is
`IsThorneAdequate`. -/
theorem isThorneAdequate_of_coprime_card {n : ℕ} {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Fintype H]
    (hcard : (Fintype.card H : K) ≠ 0)
    (hspan : Submodule.span K { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ H, g.val = A } = ⊤) :
    IsThorneAdequate H := by
  have hsemi : semisimpleSpan H = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro A ⟨g, hg, rfl⟩
    have hpow_gl : g ^ Fintype.card H = 1 :=
      congr_arg Subtype.val (pow_card_eq_one : (⟨g, hg⟩ : H) ^ Fintype.card H = 1)
    have hpow_mat : g.val ^ Fintype.card H = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow_gl, Units.val_one]
    exact ⟨g, hg, isSemisimpleMat_of_pow_eq_one hcard hpow_mat, rfl⟩
  exact ⟨hn, zeroGroupHom_of_card_ne_zero H K hcard, zeroSlH1_of_card_ne_zero H hcard, hsemi⟩

/-- Every Thorne-adequate subgroup `H ≤ GL_n(K)` acts irreducibly on `K^n`. -/
theorem isThorneAdequate_irred {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hadq : IsThorneAdequate H) :
    IsIrredSubgroup H :=
  isIrredSubgroup_of_semisimpleSpan_top hadq.2.2.2

/-- Every Thorne-adequate `H ≤ GL_n(K)` has scalar centralizer and `(n : K) ≠ 0`. -/
theorem isThorneAdequate_scalarCent_and_ne {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hadq : IsThorneAdequate H) :
    HasScalarCent H ∧ (n : K) ≠ 0 :=
  ⟨hasScalarCent_of_semisimpleSpan_top hadq.2.2.2, hadq.1⟩

/-- Every Thorne-adequate `H ≤ GL_n(K)` has zero trace-zero adjoint invariants `ZeroSlInv H`. -/
theorem isThorneAdequate_zeroSlInv {n : ℕ} {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hadq : IsThorneAdequate H) :
    ZeroSlInv H :=
  (hasScalarCent_iff_zeroSlInv hadq.1 H).mp (hasScalarCent_of_semisimpleSpan_top hadq.2.2.2)

/-- For `2 ≤ n`, every Thorne-adequate `H ≤ GL_n(K)` has zero invariants and zero coinvariants on
`K^n`. -/
theorem isThorneAdequate_zero_inv_coinv {n : ℕ} (hn2 : 2 ≤ n) {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hadq : IsThorneAdequate H) :
    (∀ v : Fin n → K, (∀ g ∈ H, g.val.mulVec v = v) → v = 0) ∧
      (∀ f : (Fin n → K) →ₗ[K] K, (∀ g ∈ H, ∀ v, f (g.val.mulVec v) = f v) → f = 0) := by
  have hirred : IsIrredSubgroup H := isThorneAdequate_irred hadq
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
  let e₀ : Fin n → K := Pi.single idx0 1
  let e₁ : Fin n → K := Pi.single idx1 1
  constructor
  · intro v hv
    let W : Submodule K (Fin n → K) := Submodule.span K {v}
    have hinv : ∀ g ∈ H, ∀ u ∈ W, g.val.mulVec u ∈ W := by
      intro g hg u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Matrix.mulVec_smul, hv g hg]⟩
    rcases hirred W hinv with hbot | htop
    · have hvW : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
      rwa [hbot, Submodule.mem_bot] at hvW
    · exfalso
      rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₀ ∈ W) with ⟨c₀, hc₀⟩
      rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₁ ∈ W) with ⟨c₁, hc₁⟩
      have h0 : c₀ * v idx0 = 1 := by simpa [e₀] using congr_fun hc₀ idx0
      have hc₀_ne : c₀ ≠ 0 := fun hz => one_ne_zero (α := K) (by simpa [hz] using h0.symm)
      have hv1 : v idx1 = 0 :=
        (mul_eq_zero.mp (by simpa [e₀, h01.symm] using congr_fun hc₀ idx1)).resolve_left hc₀_ne
      have h1 : c₁ * v idx1 = 1 := by simpa [e₁] using congr_fun hc₁ idx1
      rw [hv1, mul_zero] at h1
      exact zero_ne_one h1
  · intro f hf
    let W : Submodule K (Fin n → K) := LinearMap.ker f
    have hinv : ∀ g ∈ H, ∀ u ∈ W, g.val.mulVec u ∈ W := fun g hg u hu => by
      rw [LinearMap.mem_ker] at hu ⊢
      rw [hf g hg u, hu]
    rcases hirred W hinv with hbot | htop
    · exfalso
      have hskew : ∀ u : Fin n → K, f u • e₀ - f e₀ • u = 0 := by
        intro u
        have hu : f u • e₀ - f e₀ • u ∈ W := by
          rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            mul_comm, sub_self]
        rwa [hbot, Submodule.mem_bot] at hu
      have hfe0 : f e₀ = 0 := by
        have h1 := congr_fun (hskew e₁) idx1
        dsimp only [e₀, e₁] at h1
        simpa [Pi.single_apply, h01.symm] using h1
      have he0W : e₀ ∈ W := LinearMap.mem_ker.mpr hfe0
      rw [hbot, Submodule.mem_bot] at he0W
      exact one_ne_zero (α := K) (by simpa [e₀] using congr_fun he0W idx0)
    · exact LinearMap.ker_eq_top.mp htop

/-- Galois linear disjointness criterion: `G₁.map rbar = rbar.range ↔ G₁ ⊔ rbar.ker = ⊤`. -/
theorem map_eq_range_iff_disjoint {G Q : Type*} [Group G] [Group Q] (rbar : G →* Q)
    (G₁ : Subgroup G) : G₁.map rbar = rbar.range ↔ G₁ ⊔ rbar.ker = ⊤ := by
  constructor
  · intro hmap
    rw [eq_top_iff]
    intro g _
    have hmem : rbar g ∈ G₁.map rbar := hmap ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩
    rcases Subgroup.mem_map.mp hmem with ⟨g₁, hg₁, heq⟩
    have hker : g₁⁻¹ * g ∈ rbar.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    simpa using mul_mem (Subgroup.mem_sup_left hg₁) (Subgroup.mem_sup_right hker)
  · intro hsup
    ext q
    refine ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, ?_⟩
    rintro ⟨g, rfl⟩
    have hle : G₁ ⊔ rbar.ker ≤ (G₁.map rbar).comap rbar := by
      refine sup_le (fun _ hx => Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem rbar hx)) ?_
      intro x hx
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
      exact one_mem _
    rw [hsup] at hle
    exact Subgroup.mem_comap.mp (hle (Subgroup.mem_top g))

/-- Thorne adequacy preservation under linearly disjoint base change `G₁ ⊔ rbar.ker = ⊤`. -/
theorem adequate_of_disjoint_baseChange {n : ℕ} {G K : Type*} [Group G] [Field K]
    (rbar : G →* Matrix.GeneralLinearGroup (Fin n) K) (G₁ : Subgroup G)
    (hdisj : G₁ ⊔ rbar.ker = ⊤) (hadq : IsThorneAdequate rbar.range) :
    IsThorneAdequate (G₁.map rbar) := by
  rwa [(map_eq_range_iff_disjoint rbar G₁).mpr hdisj]

/-- Coprime-degree surjectivity onto the residual image when `Coprime G₁.index |rbar.range|`. -/
theorem map_eq_range_of_coprime_index {G Q : Type*} [Group G] [Group Q] (rbar : G →* Q)
    [Fintype rbar.range] (G₁ : Subgroup G)
    (hcop : Nat.Coprime G₁.index (Fintype.card rbar.range)) :
    G₁.map rbar = rbar.range ∧ G₁ ⊔ rbar.ker = ⊤ := by
  let f : G →* rbar.range := rbar.rangeRestrict
  have hdvd_idx : (G₁.map f).index ∣ G₁.index := G₁.index_map_dvd rbar.rangeRestrict_surjective
  have hdvd_card : (G₁.map f).index ∣ Fintype.card rbar.range := by
    rw [← Nat.card_eq_fintype_card]
    exact (G₁.map f).index_dvd_card
  have hmap_top : G₁.map f = ⊤ :=
    Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd_idx hdvd_card)
  have hmap_eq : G₁.map rbar = rbar.range := by
    ext q
    refine ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, ?_⟩
    rintro ⟨g, rfl⟩
    rcases Subgroup.mem_map.mp (hmap_top ▸ Subgroup.mem_top (f g)) with ⟨g₁, hg₁, heq⟩
    exact ⟨g₁, hg₁, congr_arg Subtype.val heq⟩
  exact ⟨hmap_eq, (map_eq_range_iff_disjoint rbar G₁).mp hmap_eq⟩

/-- Adequacy preservation under coprime-index base change (Thorne 2012, Section 7). -/
theorem adequate_of_coprime_index {n : ℕ} {G K : Type*} [Group G] [Field K]
    (rbar : G →* Matrix.GeneralLinearGroup (Fin n) K) [Fintype rbar.range] (G₁ : Subgroup G)
    (hcop : Nat.Coprime G₁.index (Fintype.card rbar.range))
    (hadq : IsThorneAdequate rbar.range) : IsThorneAdequate (G₁.map rbar) := by
  rwa [(map_eq_range_of_coprime_index rbar G₁ hcop).1]

/-- Polarized Landherr sign synthesis for odd rank `n` with `n % 4 = 3`: a polarized pairing
`(P, m)` over `K` (`2 ≠ 0`) forces `m = -1`, and definite quasi-split `globalSignProd` at degree
`2 * degBase` equals `+1`. -/
theorem soluble_polarized_sign {n : ℕ} (hnOdd : Odd n) (hnMod : n % 4 = 2 ∨ n % 4 = 3)
    {K : Type*} [Field K] (hchar2 : (2 : K) ≠ 0) (degBase : ℕ)
    {P : Matrix (Fin n) (Fin n) K} {m : K} (hpol : IsChtPolarized P m) :
    m = -1 ∧ globalSignProd n (2 * degBase) ∅ (fun _ => 1) = 1 := by
  refine ⟨(cht_odd_mult_of_polarized hnOdd hchar2 hpol).1, ?_⟩
  rw [globalSignProd_of_quasiSplit (fun _ hv => False.elim (Finset.notMem_empty _ hv))]
  exact (archDefSign_eq_one_iff hnMod (2 * degBase)).mpr ⟨degBase, by ring⟩

/-- Rank-`n` place-splitting and coprime-index adequacy preservation bridge: simultaneous splitting
on `S`, `A`-disjoint radicand, and `IsThorneAdequate (G₁.map rbar)`. -/
theorem soluble_level_red_bridge {n : ℕ} {G K : Type*} [Group G] [Field K]
    {S A : Finset ℕ} (hoddS : ∀ p ∈ S, 3 ≤ p) (hposA : ∀ q ∈ A, 1 ≤ q)
    (rbar : G →* Matrix.GeneralLinearGroup (Fin n) K) [Fintype rbar.range] (G₁ : Subgroup G)
    (hcop : Nat.Coprime G₁.index (Fintype.card rbar.range))
    (hadq : IsThorneAdequate rbar.range) :
    SplitsAtPrimes (splitQuadDisc (S ∪ A)) S ∧
      DisjointRadicand (splitQuadDisc (S ∪ A)) A ∧
      IsThorneAdequate (G₁.map rbar) := by
  have hposU : ∀ p ∈ S ∪ A, 1 ≤ p := fun p hp =>
    (Finset.mem_union.mp hp).elim (fun hpS => le_trans (by decide) (hoddS p hpS)) (hposA p)
  exact ⟨splitsAtPrimes_splitQuadDisc hoddS, disjointRadicand_splitQuadDisc hposU,
    adequate_of_coprime_index rbar G₁ hcop hadq⟩

/-!
## Section 4: General-Rank Monomial Realizations and Sharpness Counterexamples
-/

/-- Identity pair `(1, 1)` lies in `IsSplitUnitary`. -/
@[simp]
theorem isSplitUnitary_one {n : ℕ} {R : Type*} [CommRing R] :
    IsSplitUnitary (1 : Matrix (Fin n) (Fin n) R) 1 := by
  simp [IsSplitUnitary]

/-- Cyclic permutation matrix `C_n ∈ M_n(R)` with `(C_n)_{i, j} = 1` iff `i = (j + 1) % n`. -/
@[expose]
def cycleMat (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  fun i j => if i.1 = (j.1 + 1) % n then 1 else 0

private theorem cycleMat_apply_eq {n : ℕ} [NeZero n] (R : Type*) [CommRing R] (i j : Fin n) :
    cycleMat n R i j = if i = j + 1 then 1 else 0 := by
  have hiff : i.1 = (j.1 + 1) % n ↔ i = j + 1 := by
    simp [Fin.ext_iff, Fin.val_add, Nat.add_mod_mod]
  simp only [cycleMat, hiff]

/-- Orthogonality of `cycleMat n R`, realizing `IsSplitUnitary (cycleMat n R) (cycleMat n R)`. -/
theorem isSplitUnitary_cycle (n : ℕ) (R : Type*) [CommRing R] :
    IsSplitUnitary (cycleMat n R) (cycleMat n R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Matrix.ext fun i => i.elim0, Matrix.ext fun i => i.elim0⟩
  · have : NeZero n := ⟨by omega⟩
    refine ⟨Matrix.ext fun i k => ?_, Matrix.ext fun i k => ?_⟩
    · rw [Matrix.mul_apply]
      by_cases hik : i = k
      · subst hik
        rw [Matrix.one_apply_eq, Finset.sum_eq_single (i - 1)]
        · simp [cycleMat_apply_eq]
        · intro j _ hjne
          have hne : i ≠ j + 1 := fun h => hjne (eq_sub_of_add_eq h.symm)
          simp [cycleMat_apply_eq, hne]
        · exact fun hmem => absurd (Finset.mem_univ _) hmem
      · rw [Matrix.one_apply_ne hik]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Matrix.transpose_apply, cycleMat_apply_eq]
        by_cases h1 : i = j + 1
        · subst h1
          have h2 : j + 1 ≠ k := hik
          simp [h2.symm]
        · simp [h1]
    · rw [Matrix.mul_apply]
      by_cases hik : i = k
      · subst hik
        rw [Matrix.one_apply_eq, Finset.sum_eq_single (i + 1)]
        · simp [cycleMat_apply_eq]
        · intro j _ hjne
          simp [cycleMat_apply_eq, hjne]
        · exact fun hmem => absurd (Finset.mem_univ _) hmem
      · rw [Matrix.one_apply_ne hik]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Matrix.transpose_apply, cycleMat_apply_eq]
        by_cases h1 : j = i + 1
        · subst h1
          have h2 : i + 1 ≠ k + 1 := fun h => hik (add_right_cancel h)
          simp [h2]
        · simp [h1]

/-- The order-`n` cyclic permutation generator inside `GL_n(R)` with inverse `(cycleMat n R)ᵀ`. -/
@[expose]
def cycleGen (n : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨cycleMat n R, (cycleMat n R).transpose,
    (isSplitUnitary_cycle n R).1, (isSplitUnitary_cycle n R).2⟩

@[simp]
theorem cycleGen_val (n : ℕ) (R : Type*) [CommRing R] :
    (cycleGen n R).val = cycleMat n R :=
  rfl

private def finOfNat {n : ℕ} [NeZero n] (r : ℕ) : Fin n :=
  ⟨r % n, Nat.mod_lt r (NeZero.pos n)⟩

private theorem finOfNat_zero {n : ℕ} [NeZero n] : (finOfNat 0 : Fin n) = 0 :=
  Fin.ext (Nat.zero_mod n)

private theorem finOfNat_succ {n : ℕ} [NeZero n] (r : ℕ) :
    (finOfNat (r + 1) : Fin n) = finOfNat r + 1 := by
  apply Fin.ext
  dsimp [finOfNat]
  rw [Fin.val_add, Fin.val_one']
  simp [Nat.add_mod]

private theorem cycleMat_pow_apply {n : ℕ} [NeZero n] (R : Type*) [CommRing R] (r : ℕ)
    (i j : Fin n) : ((cycleMat n R) ^ r) i j = if i = j + finOfNat r then 1 else 0 := by
  induction r generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply, finOfNat_zero, add_zero]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply, finOfNat_succ, Finset.sum_eq_single (j + finOfNat r)]
    · rw [ih (j + finOfNat r) j, cycleMat_apply_eq]; simp [add_assoc]
    · intro k _ hkne; simp [ih k j, hkne]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem

private theorem cycleMat_pow_fin_apply {n : ℕ} [NeZero n] (R : Type*) [CommRing R] (r i j : Fin n) :
    ((cycleMat n R) ^ r.1) i j = if i = j + r then 1 else 0 := by
  rw [cycleMat_pow_apply R r.1 i j]
  have hcast : (finOfNat r.1 : Fin n) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
  rw [hcast]

/-- The cyclic permutation matrix `cycleMat n R` satisfies `(cycleMat n R) ^ n = 1`. -/
theorem cycleMat_pow_card (n : ℕ) (R : Type*) [CommRing R] : (cycleMat n R) ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pow_zero _
  · have : NeZero n := ⟨by omega⟩
    have hcast : (finOfNat n : Fin n) = 0 := Fin.ext (Nat.mod_self n)
    ext i j
    rw [cycleMat_pow_apply R n i j, Matrix.one_apply, hcast, add_zero]

/-- Diagonal sign matrix `diag(±1, …, ±1) ∈ M_n(R)` determined by `s : Fin n → Bool`. -/
@[expose]
def signDiagMat (n : ℕ) (s : Fin n → Bool) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i => if s i then -1 else 1)

private theorem signDiagMat_mul {n : ℕ} (R : Type*) [CommRing R] (s₁ s₂ : Fin n → Bool) :
    signDiagMat n s₁ R * signDiagMat n s₂ R = signDiagMat n (fun i => xor (s₁ i) (s₂ i)) R := by
  rw [signDiagMat, signDiagMat, signDiagMat, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; cases s₁ i <;> cases s₂ i <;> simp

@[simp]
theorem signDiagMat_sq (n : ℕ) (s : Fin n → Bool) (R : Type*) [CommRing R] :
    signDiagMat n s R * signDiagMat n s R = 1 := by
  rw [signDiagMat_mul]; simp [signDiagMat, Matrix.diagonal_one]

/-- Diagonal sign matrix lifted to `GL_n(R)` (self-inverse). -/
@[expose]
def signDiagGL (n : ℕ) (s : Fin n → Bool) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := signDiagMat n s R
  inv := signDiagMat n s R
  val_inv := signDiagMat_sq n s R
  inv_val := signDiagMat_sq n s R

@[simp]
theorem signDiagGL_val (n : ℕ) (s : Fin n → Bool) (R : Type*) [CommRing R] :
    (signDiagGL n s R).val = signDiagMat n s R :=
  rfl

/-- Monomial signed-cyclic subgroup `⟨cycleGen n K, signDiagGL n s K⟩ ≤ GL_n(K)`. -/
@[expose]
def signedCycleSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure ({cycleGen n K} ∪ Set.range (fun s : Fin n → Bool => signDiagGL n s K))

/-- Diagonal sign subgroup `⟨signDiagGL n s K⟩ ≤ signedCycleSubgroup n K`. -/
@[expose]
def diagSignSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure (Set.range (fun s : Fin n → Bool => signDiagGL n s K))

/-- The `n`-dimensional `R`-submodule of diagonal `n × n` matrices in `M_n(R)`. -/
@[expose]
def diagSubspace (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := { A | ∀ i j : Fin n, i ≠ j → A i j = 0 }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {A B} hA hB i j hij => by
    change A i j + B i j = 0; rw [hA i j hij, hB i j hij, add_zero]
  smul_mem' := fun c {A} hA i j hij => by
    change c * A i j = 0; rw [hA i j hij, mul_zero]

@[simp]
theorem diagonal_mem_diagSubspace {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    Matrix.diagonal d ∈ diagSubspace n R :=
  fun _ _ hij => Matrix.diagonal_apply_ne d hij

private theorem single_mul_single_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {i j k l : Fin n} (hjk : j ≠ k) :
    Matrix.single i j (1 : R) * Matrix.single k l (1 : R) = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Matrix.single_apply]
  split_ifs with h1 h2 <;> simp_all

/-- Elementary upper-triangular unipotent generator `I_n + E_{0, 1} ∈ GL_n(R)` (`2 ≤ n`). -/
@[expose]
def unipGen (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hsq : Matrix.single i0 i1 (1 : R) * Matrix.single i0 i1 (1 : R) = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2 <;> simp_all
  { val := 1 + Matrix.single i0 i1 (1 : R)
    inv := 1 - Matrix.single i0 i1 (1 : R)
    val_inv := by simp only [add_mul, mul_sub, one_mul, mul_one, hsq]; abel
    inv_val := by simp only [sub_mul, mul_add, one_mul, mul_one, hsq]; abel }

/-- Cyclic upper-triangular unipotent subgroup `⟨unipGen n hn R⟩ ≤ GL_n(R)`. -/
@[expose]
def upperUnipSubgroup (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  Subgroup.closure {unipGen n hn R}

@[ext]
private structure SignedCycleEl (n : ℕ) where
  signs : Fin n → Bool
  shift : Fin n
  deriving DecidableEq

@[instance_reducible]
private def signedCycleGroup {n : ℕ} [NeZero n] : Group (SignedCycleEl n) where
  mul x y := ⟨fun i => xor (x.signs i) (y.signs (i - x.shift)), x.shift + y.shift⟩
  one := ⟨fun _ => false, 0⟩
  inv x := ⟨fun i => x.signs (i + x.shift), -x.shift⟩
  mul_assoc x y z := by
    apply SignedCycleEl.ext
    · ext i
      change xor (xor (x.signs i) (y.signs (i - x.shift)))
          (z.signs (i - (x.shift + y.shift))) =
        xor (x.signs i) (xor (y.signs (i - x.shift)) (z.signs ((i - x.shift) - y.shift)))
      rw [sub_add_eq_sub_sub]
      exact Bool.xor_assoc _ _ _
    · exact add_assoc _ _ _
  one_mul x := by
    apply SignedCycleEl.ext
    · ext i; change xor false (x.signs (i - 0)) = x.signs i; simp
    · exact zero_add _
  mul_one x := by
    apply SignedCycleEl.ext
    · ext i; change xor (x.signs i) false = x.signs i; simp
    · exact add_zero _
  inv_mul_cancel x := by
    apply SignedCycleEl.ext
    · ext i; change xor (x.signs (i + x.shift)) (x.signs (i - -x.shift)) = false
      rw [sub_neg_eq_add]; exact Bool.xor_self _
    · exact neg_add_cancel _

private theorem cycleMat_mul_signDiagMat {n : ℕ} [NeZero n] (R : Type*) [CommRing R]
    (r : Fin n) (s : Fin n → Bool) :
    (cycleMat n R) ^ r.1 * signDiagMat n s R =
      signDiagMat n (fun i => s (i - r)) R * (cycleMat n R) ^ r.1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp only [signDiagMat, Matrix.diagonal_apply_eq, cycleMat_pow_fin_apply R r i j]
    by_cases hij : i = j + r
    · subst hij; simp [add_sub_cancel_right]
    · simp [hij]
  · intro k _ hki; simp [signDiagMat, Matrix.diagonal_apply_ne _ hki.symm]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · intro k _ hkj; simp [signDiagMat, Matrix.diagonal_apply_ne _ hkj]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

/-- Over every field `K` with `2 ≠ 0` and `(n : K) ≠ 0` (`1 ≤ n`), `signedCycleSubgroup n K`
satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_signedCycle {n : ℕ} (hn1 : 1 ≤ n) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hnK : (n : K) ≠ 0) :
    IsThorneAdequate (signedCycleSubgroup n K) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let _ : Group (SignedCycleEl n) := signedCycleGroup
  let elHom : SignedCycleEl n →* Matrix.GeneralLinearGroup (Fin n) K :=
    { toFun := fun x => signDiagGL n x.signs K * (cycleGen n K) ^ x.shift.1
      map_one' := Units.ext <| by
        change signDiagMat n (fun _ => false) K * (cycleMat n K) ^ (0 : Fin n).1 = 1
        simp [signDiagMat, Matrix.diagonal_one]
      map_mul' := fun x y => Units.ext <| by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, signDiagGL_val, cycleGen_val]
        change signDiagMat n (fun i => xor (x.signs i) (y.signs (i - x.shift))) K *
            (cycleMat n K) ^ (x.shift + y.shift).1 =
          signDiagMat n x.signs K * (cycleMat n K) ^ x.shift.1 *
            (signDiagMat n y.signs K * (cycleMat n K) ^ y.shift.1)
        symm
        rw [mul_assoc (signDiagMat n x.signs K),
          ← mul_assoc ((cycleMat n K) ^ x.shift.1), cycleMat_mul_signDiagMat K x.shift y.signs,
          ← mul_assoc (signDiagMat n x.signs K), ← mul_assoc (signDiagMat n x.signs K),
          signDiagMat_mul, mul_assoc, ← pow_add]
        congr 1
        rw [Fin.val_add]
        have hdiv := Nat.div_add_mod (x.shift.1 + y.shift.1) n
        conv_lhs => rw [← hdiv, pow_add, pow_mul, cycleMat_pow_card, one_pow, one_mul] }
  have hle : signedCycleSubgroup n K ≤ elHom.range := by
    rw [signedCycleSubgroup, Subgroup.closure_le]
    rintro g (rfl | ⟨s, rfl⟩)
    · refine ⟨⟨fun _ => false, 1⟩, Units.ext ?_⟩
      change signDiagMat n (fun _ => false) K * (cycleMat n K) ^ (1 : Fin n).1 = cycleMat n K
      have hsd : signDiagMat n (fun _ => false) K = 1 := by simp [signDiagMat, Matrix.diagonal_one]
      rw [hsd, one_mul, Fin.val_one']
      rcases eq_or_ne n 1 with rfl | hn_ne1
      · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [cycleMat]
      · rw [Nat.mod_eq_of_lt (by omega), pow_one]
    · refine ⟨⟨s, 0⟩, Units.ext ?_⟩
      change signDiagMat n s K * (cycleMat n K) ^ (0 : Fin n).1 = signDiagMat n s K
      simp
  let eFin : (Fin n → Bool) × Fin n ≃ SignedCycleEl n :=
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.signs, x.shift), fun _ => rfl, fun _ => rfl⟩
  have : Finite (SignedCycleEl n) := Finite.of_equiv _ eFin
  have : Fintype (SignedCycleEl n) := Fintype.ofFinite (SignedCycleEl n)
  have hcard_el : Fintype.card (SignedCycleEl n) = 2 ^ n * n := by
    rw [← Fintype.card_congr eFin, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hfin_range : (elHom.range : Set (Matrix.GeneralLinearGroup (Fin n) K)).Finite :=
    Set.finite_range elHom
  have : Finite (signedCycleSubgroup n K) := hfin_range.subset hle
  have : Fintype (signedCycleSubgroup n K) := Fintype.ofFinite (signedCycleSubgroup n K)
  have hcard_range_dvd : Nat.card elHom.range ∣ Fintype.card (SignedCycleEl n) := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange elHom).toEquiv.symm]
    exact Subgroup.card_quotient_dvd_card elHom.ker
  have hcard_dvd : Fintype.card (signedCycleSubgroup n K) ∣ 2 ^ n * n := by
    rw [← Nat.card_eq_fintype_card]
    exact dvd_trans (Subgroup.card_dvd_of_le hle) (hcard_el ▸ hcard_range_dvd)
  have hcard_ne0 : (Fintype.card (signedCycleSubgroup n K) : K) ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := hcard_dvd
    have hprod : ((2 ^ n * n : ℕ) : K) = 0 := by rw [hm, Nat.cast_mul, hzero, zero_mul]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hprod
    exact mul_ne_zero (pow_ne_zero n h2) hnK hprod
  have hspan : Submodule.span K
      { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ signedCycleSubgroup n K, g.val = A } = ⊤ := by
    let S := Submodule.span K
      { A : Matrix (Fin n) (Fin n) K | ∃ g ∈ signedCycleSubgroup n K, g.val = A }
    have hcyc_pow : ∀ r : ℕ, (cycleGen n K) ^ r ∈ signedCycleSubgroup n K := fun r =>
      pow_mem (Subgroup.subset_closure (Or.inl rfl)) r
    have hsgn_mem : ∀ s : Fin n → Bool, signDiagGL n s K ∈ signedCycleSubgroup n K := fun s =>
      Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)
    have hsingle : ∀ i j : Fin n, Matrix.single i j (1 : K) ∈ S := fun i j => by
      let r : Fin n := i - j
      let s : Fin n → Bool := fun k => decide (k ≠ i)
      have hm1 : ((cycleGen n K) ^ r.1).val ∈ S :=
        Submodule.subset_span ⟨_, hcyc_pow r.1, rfl⟩
      have hm2 : (signDiagGL n s K * (cycleGen n K) ^ r.1).val ∈ S :=
        Submodule.subset_span ⟨_, mul_mem (hsgn_mem s) (hcyc_pow r.1), rfl⟩
      have hsum : ((cycleGen n K) ^ r.1).val + (signDiagGL n s K * (cycleGen n K) ^ r.1).val =
          (2 : K) • Matrix.single i j (1 : K) := by
        ext a b
        simp only [Matrix.add_apply, Units.val_mul, Units.val_pow_eq_pow_val, signDiagGL_val,
          cycleGen_val, Matrix.smul_apply, smul_eq_mul]
        rw [signDiagMat, Matrix.diagonal_mul, cycleMat_pow_fin_apply K r a b]
        by_cases ha : a = i
        · subst ha
          have hsa : s a = false := by simp [s]
          simp only [hsa, Bool.false_eq_true, ↓reduceIte, one_mul]
          by_cases hbj : b = j
          · subst hbj
            have hrb : a = b + r := by dsimp [r]; rw [add_sub_cancel]
            simp only [hrb, ↓reduceIte, Matrix.single_apply_same]
            norm_num
          · have hrb : a ≠ b + r := fun h =>
              hbj ((sub_sub_cancel a j).symm.trans (sub_eq_iff_eq_add.mpr h)).symm
            have hsing : Matrix.single a j (1 : K) a b = 0 := by simp [Ne.symm hbj]
            simp only [hrb, ↓reduceIte, hsing, add_zero, mul_zero]
        · have hsa : s a = true := by simp [s, ha]
          have hsing : Matrix.single i j (1 : K) a b = 0 := by simp [Ne.symm ha]
          simp only [hsa, ↓reduceIte, hsing, mul_zero]
          ring
      have h2mem : (2 : K) • Matrix.single i j (1 : K) ∈ S := hsum ▸ S.add_mem hm1 hm2
      simpa [smul_smul, inv_mul_cancel₀ h2] using S.smul_mem (2 : K)⁻¹ h2mem
    rw [eq_top_iff]
    intro M _
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : K) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · exact fun hmem => absurd (Finset.mem_univ _) hmem
      · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [hia]
      · exact fun hmem => absurd (Finset.mem_univ _) hmem
    rw [hM]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem (M i j) (hsingle i j)
  exact isThorneAdequate_of_coprime_card hnK (signedCycleSubgroup n K) hcard_ne0 hspan

private theorem mul_mem_diagSubspace {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A ∈ diagSubspace n R) (hB : B ∈ diagSubspace n R) :
    A * B ∈ diagSubspace n R := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i = k
  · rw [← hik, hB i j hij, mul_zero]
  · rw [hA i k hik, zero_mul]

private theorem diagSign_val_mem_diag {n : ℕ} {K : Type*} [Field K]
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ diagSignSubgroup n K) :
    g.val ∈ diagSubspace n K := by
  let DSub : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
    { carrier := { x | x.val ∈ diagSubspace n K ∧ x⁻¹.val ∈ diagSubspace n K }
      one_mem' := ⟨fun _ _ hij => Matrix.one_apply_ne hij,
        fun _ _ hij => inv_one (G := Matrix.GeneralLinearGroup (Fin n) K) ▸ Matrix.one_apply_ne hij⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem_diagSubspace ha.1 hb.1,
        mul_inv_rev a b ▸ mul_mem_diagSubspace hb.2 ha.2⟩
      inv_mem' := fun {_} ha => ⟨ha.2, ha.1⟩ }
  have hle : diagSignSubgroup n K ≤ DSub := by
    rw [diagSignSubgroup, Subgroup.closure_le]
    rintro x ⟨s, rfl⟩
    exact And.intro (fun _ _ => Matrix.diagonal_apply_ne _)
      (fun _ _ => Matrix.diagonal_apply_ne _)
  exact (hle hg : g.val ∈ diagSubspace n K ∧ g⁻¹.val ∈ diagSubspace n K).1

/-- Sharpness: `upperUnipSubgroup n hn K ≤ GL_n(K)` (`2 ≤ n`) stabilizes `K · e_0`, commutes
with `E_{0, 1}`, and fails `IsIrredSubgroup`, `HasScalarCent`, and `IsThorneAdequate`. -/
theorem sharp_upperUnip_not_adequate {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] :
    ¬ IsIrredSubgroup (upperUnipSubgroup n hn K) ∧
      ¬ HasScalarCent (upperUnipSubgroup n hn K) ∧
      ¬ IsThorneAdequate (upperUnipSubgroup n hn K) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h10 : i1 ≠ i0 := h01.symm
  have hnotIrred : ¬ IsIrredSubgroup (upperUnipSubgroup n hn K) := by
    intro hirr
    let e₀ : Fin n → K := Pi.single i0 1
    let e₁ : Fin n → K := Pi.single i1 1
    let W : Submodule K (Fin n → K) := Submodule.span K {e₀}
    let FixSub : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
      { carrier := { g | g.val.mulVec e₀ = e₀ ∧ g⁻¹.val.mulVec e₀ = e₀ }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => ⟨by
          change (a.val * b.val).mulVec e₀ = e₀
          rw [← Matrix.mulVec_mulVec, hb.1, ha.1], by
          rw [mul_inv_rev]
          change (b⁻¹.val * a⁻¹.val).mulVec e₀ = e₀
          rw [← Matrix.mulVec_mulVec, ha.2, hb.2]⟩
        inv_mem' := fun {_} ha => ⟨ha.2, ha.1⟩ }
    have hle : upperUnipSubgroup n hn K ≤ FixSub := by
      rw [upperUnipSubgroup, Subgroup.closure_le]
      rintro g rfl
      have hsingle0 : (Matrix.single i0 i1 (1 : K)).mulVec e₀ = 0 := by
        ext k
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Matrix.single_apply, e₀, Pi.single_apply]
        split_ifs with h1 h2 <;> simp_all
      dsimp only [unipGen, FixSub]
      change (1 + Matrix.single i0 i1 (1 : K)).mulVec e₀ = e₀ ∧
        (1 - Matrix.single i0 i1 (1 : K)).mulVec e₀ = e₀
      exact ⟨by rw [Matrix.add_mulVec, Matrix.one_mulVec, hsingle0, add_zero],
        by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hsingle0, sub_zero]⟩
    have hinv : ∀ g ∈ upperUnipSubgroup n hn K, ∀ v ∈ W, g.val.mulVec v ∈ W := fun g hg v hv => by
      have hfix : g.val.mulVec e₀ = e₀ ∧ g⁻¹.val.mulVec e₀ = e₀ := hle hg
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Matrix.mulVec_smul, hfix.1]⟩
    rcases hirr W hinv with hbot | htop
    · have he₀W : e₀ ∈ W := Submodule.subset_span (Set.mem_singleton e₀)
      rw [hbot, Submodule.mem_bot] at he₀W
      exact one_ne_zero (α := K) (by simpa [e₀] using congr_fun he₀W i0)
    · rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₁ ∈ W) with ⟨c, hc⟩
      have hc1 : c * e₀ i1 = e₁ i1 := congr_fun hc i1
      simp [e₀, e₁, h01] at hc1
  have hnotSc : ¬ HasScalarCent (upperUnipSubgroup n hn K) := by
    intro hsc
    let X : Matrix (Fin n) (Fin n) K := Matrix.single i0 i1 1
    let CSub : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
      { carrier := { g | g.val * X = X * g.val ∧ g⁻¹.val * X = X * g⁻¹.val }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => ⟨by
          change (a.val * b.val) * X = X * (a.val * b.val)
          rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc], by
          rw [mul_inv_rev]
          change (b⁻¹.val * a⁻¹.val) * X = X * (b⁻¹.val * a⁻¹.val)
          rw [mul_assoc, ha.2, ← mul_assoc, hb.2, mul_assoc]⟩
        inv_mem' := fun {_} ha => ⟨ha.2, ha.1⟩ }
    have hle : upperUnipSubgroup n hn K ≤ CSub := by
      rw [upperUnipSubgroup, Subgroup.closure_le]
      rintro g rfl
      have hsq : X * X = 0 := single_mul_single_eq_zero h10
      dsimp only [unipGen, CSub]
      change (1 + X) * X = X * (1 + X) ∧ (1 - X) * X = X * (1 - X)
      exact ⟨by rw [add_mul, mul_add, one_mul, mul_one, hsq],
        by rw [sub_mul, mul_sub, one_mul, mul_one, hsq]⟩
    rcases hsc X (fun g hg => (hle hg : g.val * X = X * g.val ∧ _).1) with ⟨c, hc⟩
    have hc01 := congr_fun (congr_fun hc i0) i1
    simp [X, Matrix.diagonal_apply_ne _ h01] at hc01
  exact ⟨hnotIrred, hnotSc, fun hadq => hnotIrred (isThorneAdequate_irred hadq)⟩

/-- Sharpness: when `1 ≤ n` and `(n : K) = 0`, `tr(I_n) = 0` prevents `ZeroSlInv` and
`IsThorneAdequate` for every `H ≤ GL_n(K)`. -/
theorem sharp_char_dvd_not_adequate {n : ℕ} (hn1 : 1 ≤ n) {K : Type*} [Field K]
    (hn0 : (n : K) = 0) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Matrix.trace (1 : Matrix (Fin n) (Fin n) K) = 0 ∧
      ¬ ZeroSlInv H ∧ ¬ IsThorneAdequate H := by
  have htr : Matrix.trace (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [← Matrix.diagonal_one, trace_diagonal_const, mul_one, hn0]
  have hnotSl : ¬ ZeroSlInv H := fun hsl =>
    one_ne_zero (congr_fun (congr_fun (hsl 1 htr (fun _ _ => by rw [mul_one, one_mul]))
      ⟨0, hn1⟩) ⟨0, hn1⟩)
  exact ⟨htr, hnotSl, fun hadq => hadq.1 hn0⟩

/-- Sharpness: for `2 ≤ n` over `K` (`2 ≠ 0`), `diagSignSubgroup n K < signedCycleSubgroup n K`
has semisimple span contained in `diagSubspace n K < ⊤` and fails `IsThorneAdequate`. -/
theorem sharp_diagSign_not_adequate {n : ℕ} (hn2 : 2 ≤ n) {K : Type*} [Field K]
    (_h2 : (2 : K) ≠ 0) :
    diagSignSubgroup n K < signedCycleSubgroup n K ∧
      semisimpleSpan (diagSignSubgroup n K) < ⊤ ∧
      ¬ IsThorneAdequate (diagSignSubgroup n K) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hcyc10 : cycleMat n K i1 i0 = 1 := by simp [cycleMat, i0, i1, Nat.mod_eq_of_lt hn2]
  have hle : diagSignSubgroup n K ≤ signedCycleSubgroup n K :=
    Subgroup.closure_mono Set.subset_union_right
  have hnotMem : cycleGen n K ∉ diagSignSubgroup n K := fun hmem => by
    have h0 := diagSign_val_mem_diag hmem i1 i0 h10
    change cycleMat n K i1 i0 = 0 at h0
    rw [hcyc10] at h0
    exact one_ne_zero h0
  have hlt_grp : diagSignSubgroup n K < signedCycleSubgroup n K :=
    lt_of_le_of_ne hle (fun heq => hnotMem (heq ▸ Subgroup.subset_closure (Or.inl rfl)))
  have hspan_le : semisimpleSpan (diagSignSubgroup n K) ≤ diagSubspace n K :=
    Submodule.span_le.mpr fun _ ⟨_, hg, _, h⟩ => h ▸ diagSign_val_mem_diag hg
  have hnotTop : diagSubspace n K ≠ ⊤ := fun htop => by
    have h0 := (htop ▸ Submodule.mem_top : cycleMat n K ∈ diagSubspace n K) i1 i0 h10
    rw [hcyc10] at h0
    exact one_ne_zero h0
  have hlt_span : semisimpleSpan (diagSignSubgroup n K) < ⊤ :=
    lt_of_le_of_lt hspan_le (lt_top_iff_ne_top.mpr hnotTop)
  exact ⟨hlt_grp, hlt_span, fun hadq => (ne_of_lt hlt_span) hadq.2.2.2⟩

example : IsThorneAdequate (signedCycleSubgroup 3 ℚ) :=
  isThorneAdequate_signedCycle (by decide) (by norm_num) (by norm_num)

end PaperLib.NumberTheory.Automorphic.SolubleSplitRed3
