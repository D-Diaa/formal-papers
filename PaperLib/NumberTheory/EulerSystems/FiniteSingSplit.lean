/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Kolyvagin Auxiliary-Prime Frobenius Splitting and Rubin's Finite-Singular Isomorphism

This module develops the local auxiliary-prime linear algebra and Galois-cohomological comparison
theory of V. A. Kolyvagin (*The Grothendieck Festschrift*, Vol. II, Progr. Math. 87, 1990,
Sections 3-4) and K. Rubin (*Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000,
Lemma 1.2.4, Proposition 4.4.8, and Theorem 4.5.4).

1. **Kolyvagin Auxiliary Primes, Tame Cyclic Quotients, and Derivative Telescoping**: arithmetic of
   congruence primes $\ell \equiv 1 \pmod{p^n}$ ($\ell \nmid p N$), coprimality and valuation
   bounds, units of exact multiplicative order $p^n$ in $(\mathbb{Z}/\ell\mathbb{Z})^\times$, and
   Kolyvagin's telescoping identity $(g - 1) D_m(g) = -N_m(g)$ over $\mathbb{Z}/m\mathbb{Z}$.
2. **Simple Eigenvalue-$1$ Frobenius Decomposition and Rubin Lemma 1.2.4**: rank-$(d + 2)$
   Frobenius splittings over $\mathbb{Z}/p^n\mathbb{Z}$, identifications of
   $H^1_f(\mathbb{Q}_\ell, W_M) = W_M / (F_\ell - 1) W_M$ and $H^1_s(\mathbb{Q}_\ell, W_M) =
   \ker(F_\ell - 1)$ with $W_M^+ \cong \mathbb{Z}/p^n\mathbb{Z}$, and finite cardinality $p^n$.
3. **Rubin Proposition 4.4.8 Characteristic-Cofactor Finite-Singular Isomorphism**: comparison map
   $\phi_\ell^{\mathrm{fs}} : H^1_f \to H^1_s$ induced by $\mathrm{adj}(1 - F_\ell)$, unit cofactor
   eigenvalue $u_\ell = \det((1 - F_\ell) + P_+)$ (and equivalence with $1 - F_\ell^{-1}$), and
   linear equivalence $H^1_f \simeq H^1_s$.
4. **Rubin Theorem 4.5.4 Singular-to-Finite Derivative Law and Tower Compatibility**: local derived
   Euler-system pairs, equality of annihilator ideals, vanishing equivalence, additive-order
   invariance, and tower reduction compatibility along $\mathbb{Z}/p^n\mathbb{Z} \twoheadrightarrow
   \mathbb{Z}/p^k\mathbb{Z}$ ($1 \le k \le n$).
5. **Closed Ground Realizations and Sharpness Obstructions**: non-degenerate rank-$2$ and rank-$3$
   ground realizations at $(p, n, \ell) = (3, 1, 7)$ and $(5, 2, 101)$, plus counterexamples for
   multiplicity-$2$ eigenvalue $1$, modulo-$p$ eigenvalue collision at level $9$, and
   non-Kolyvagin primes $\ell \not\equiv 1 \pmod{p}$.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.FiniteSingSplit

open scoped Matrix

/-! ### 1. Kolyvagin Auxiliary Primes, Tame Cyclic Quotients, and Derivative Telescoping -/

/-- Admissibility predicate for odd $p \ge 3$, exponent $n \ge 1$, and conductor $N \ge 1$. -/
def IsAdmissibleLevel (p n cond : ℕ) : Prop := 3 ≤ p ∧ 1 ≤ n ∧ 1 ≤ cond
/-- Kolyvagin auxiliary-prime predicate: admissible $(p, n, N)$, prime $\ell \nmid p N$, $p^n \mid
\ell - 1$. -/
def IsKolyvaginPrime (p n cond l : ℕ) : Prop :=
  IsAdmissibleLevel p n cond ∧ l.Prime ∧ ¬ l ∣ p * cond ∧ p ^ n ∣ l - 1
/-- Every admissible odd prime-power level $(p, n, N)$ satisfies $3 \le p^n$. -/
theorem isAdmissibleLevel_three_le {p n cond : ℕ} (hadm : IsAdmissibleLevel p n cond) :
    3 ≤ p ^ n := by
  rcases hadm with ⟨hp, hn, -⟩
  calc
    3 = 3 ^ 1 := (pow_one 3).symm
    _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
    _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
/-- Every Kolyvagin auxiliary prime $\ell$ satisfies $2 \le \ell$ and $1 \le \ell$. -/
theorem isKolyvaginPrime_two_le {p n cond l : ℕ} (hl : IsKolyvaginPrime p n cond l) :
    2 ≤ l ∧ 1 ≤ l := by
  have hp2 : 2 ≤ l := hl.2.1.two_le
  exact ⟨hp2, by omega⟩
/-- Congruence $\ell \equiv 1 \pmod{m}$ in $\mathbb{Z}/m\mathbb{Z}$ for $1 \le \ell$ and $m \mid
\ell - 1$. -/
theorem kolyvagin_cast_eq_one {m l : ℕ} (hl : 1 ≤ l) (hdvd : m ∣ l - 1) : (l : ZMod m) = 1 := by
  have hsplit : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
  have hzero : ((l - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (l - 1) m).mpr hdvd
  rw [hsplit, Nat.cast_add, hzero, zero_add, Nat.cast_one]
/-- At every Kolyvagin prime $\ell$ for $(p, n, N)$, $(\ell : \mathbb{Z}/p^n\mathbb{Z}) = 1$. -/
theorem isKolyvaginPrime_cast_zmod {p n cond l : ℕ} (hl : IsKolyvaginPrime p n cond l) :
    (l : ZMod (p ^ n)) = 1 := kolyvagin_cast_eq_one (isKolyvaginPrime_two_le hl).2 hl.2.2.2
/-- At every Kolyvagin prime $\ell$, the cast $(\ell : \mathbb{Z}/p^n\mathbb{Z})$ is a unit. -/
theorem isKolyvaginPrime_isUnit_zmod {p n cond l : ℕ} (hl : IsKolyvaginPrime p n cond l) :
    IsUnit (l : ZMod (p ^ n)) := by
  rw [isKolyvaginPrime_cast_zmod hl]
  exact isUnit_one
/-- Every Kolyvagin auxiliary prime $\ell$ for $(p, n, N)$ is coprime to $p$, $N$, and $p^n$. -/
theorem isKolyvaginPrime_coprime {p n cond l : ℕ} (hl : IsKolyvaginPrime p n cond l) :
    Nat.Coprime l p ∧ Nat.Coprime l cond ∧ Nat.Coprime l (p ^ n) := by
  have hprime : l.Prime := hl.2.1
  have hndvd : ¬ l ∣ p * cond := hl.2.2.1
  have hcp : Nat.Coprime l p :=
    hprime.coprime_iff_not_dvd.mpr (fun hd => hndvd (dvd_mul_of_dvd_left hd cond))
  have hcc : Nat.Coprime l cond :=
    hprime.coprime_iff_not_dvd.mpr (fun hd => hndvd (dvd_mul_of_dvd_right hd p))
  exact ⟨hcp, hcc, hcp.pow_right n⟩
/-- Downward tower persistence of Kolyvagin primes from level $p^n$ to $p^k$ ($1 \le k \le n$). -/
theorem isKolyvaginPrime_of_le {p k n cond l : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hl : IsKolyvaginPrime p n cond l) : IsKolyvaginPrime p k cond l := by
  rcases hl with ⟨⟨hp, _, hcond⟩, hpr, hndvd, hdvd⟩
  exact ⟨⟨hp, hk, hcond⟩, hpr, hndvd, dvd_trans (pow_dvd_pow p hkn) hdvd⟩
/-- Over any number field $F$, both $\ell$ and $p^n$ cast to nonzero elements of $\mathcal{O}_F$. -/
theorem isKolyvaginPrime_ringInt_ne_zero (F : Type*) [Field F] [NumberField F]
    {p n cond l : ℕ} (hl : IsKolyvaginPrime p n cond l) :
    (l : NumberField.RingOfIntegers F) ≠ 0 ∧
      ((p ^ n : ℕ) : NumberField.RingOfIntegers F) ≠ 0 := by
  have hl2 : 2 ≤ l := (isKolyvaginPrime_two_le hl).1
  have hpn3 : 3 ≤ p ^ n := isAdmissibleLevel_three_le hl.1
  exact ⟨Nat.cast_ne_zero.mpr (by omega), Nat.cast_ne_zero.mpr (by omega)⟩
/-- Unramified $\ell$-adic valuation $v_\ell(p N) = 0$ at any Kolyvagin auxiliary prime $\ell$. -/
theorem padicValNat_kolyvagin_unram {p n cond l : ℕ} [Fact l.Prime]
    (hl : IsKolyvaginPrime p n cond l) : padicValNat l (p * cond) = 0 := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hl.1.1)
  have hc0 : cond ≠ 0 := Nat.ne_of_gt hl.1.2.2
  have hcop := isKolyvaginPrime_coprime hl
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hp0 hc0,
    multiplicity_eq_zero_of_not_dvd (hl.2.1.coprime_iff_not_dvd.mp hcop.1),
    multiplicity_eq_zero_of_not_dvd (hl.2.1.coprime_iff_not_dvd.mp hcop.2.1)]
/-- Valuation bound $n \le v_p(\ell - 1)$ at any Kolyvagin prime $\ell$ when $p$ and $\ell$ are
prime. -/
theorem padicValNat_kolyvagin_sub_one {p n cond l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (hl : IsKolyvaginPrime p n cond l) : n ≤ padicValNat p (l - 1) := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hsub_ne : l - 1 ≠ 0 := by omega
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hsub_ne).mp hl.2.2.2
/-- Exact unit-group cardinality $\lvert (\mathbb{Z}/\ell\mathbb{Z})^\times \rvert = \ell - 1$ and
prime-power divisibility $p^n \mid \lvert (\mathbb{Z}/\ell\mathbb{Z})^\times \rvert$ at a Kolyvagin
prime $\ell$. -/
theorem natCard_units_kolyvagin {p n cond l : ℕ} [Fact l.Prime]
    (hl : IsKolyvaginPrime p n cond l) :
    Nat.card (ZMod l)ˣ = l - 1 ∧ p ^ n ∣ Nat.card (ZMod l)ˣ := by
  have hcard : Nat.card (ZMod l)ˣ = l - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  exact ⟨hcard, hcard.symm ▸ hl.2.2.2⟩
/-- Existence of a unit in $(\mathbb{Z}/\ell\mathbb{Z})^\times$ of exact multiplicative order $m$
whenever $\ell$ is prime and $m \mid \ell - 1$. -/
theorem exists_tame_unit_order {m l : ℕ} [Fact l.Prime] (hdvd : m ∣ l - 1) :
    ∃ g : (ZMod l)ˣ, orderOf g = m := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hγ
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    omega
  refine ⟨γ ^ q, ?_⟩
  rw [orderOf_pow' γ hq_ne, hγ, hq, Nat.gcd_eq_right (dvd_mul_left q m)]
  exact Nat.mul_div_cancel m (Nat.pos_of_ne_zero hq_ne)
/-- Realization of Kolyvagin's tame cyclic generator of exact order $p^n$ in
$(\mathbb{Z}/\ell\mathbb{Z})^\times$ at any Kolyvagin auxiliary prime $\ell$. -/
theorem isKolyvaginPrime_tame_gen {p n cond l : ℕ} [Fact l.Prime]
    (hl : IsKolyvaginPrime p n cond l) : ∃ g : (ZMod l)ˣ, orderOf g = p ^ n ∧ g ^ (p ^ n) = 1 := by
  obtain ⟨g, hg⟩ := exists_tame_unit_order hl.2.2.2
  exact ⟨g, hg, hg ▸ pow_orderOf_eq_one g⟩
/-- Kolyvagin's derivative polynomial evaluation $D_m(x) = \sum_{k=0}^{m-1} k x^k$ in a semiring. -/
def kolyDerivSum {R : Type*} [Semiring R] (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range m, (k : R) * x ^ k
/-- Cyclic norm polynomial evaluation $N_m(x) = \sum_{k=0}^{m-1} x^k$ in a semiring. -/
def kolyNormSum {R : Type*} [Semiring R] (m : ℕ) (x : R) : R := ∑ k ∈ Finset.range m, x ^ k
/-- Algebraic telescoping identity $(x - 1) D_m(x) + x N_m(x) = m x^m$ in any ring $R$. -/
theorem sub_one_mul_kolyDerivSum {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (x - 1) * kolyDerivSum m x + x * kolyNormSum m x = (m : R) * x ^ m := by
  induction m with
  | zero => simp [kolyDerivSum, kolyNormSum]
  | succ k ih =>
    have h1 : kolyDerivSum (k + 1) x = kolyDerivSum k x + (k : R) * x ^ k := by
      rw [kolyDerivSum, Finset.sum_range_succ, ← kolyDerivSum]
    have h2 : kolyNormSum (k + 1) x = kolyNormSum k x + x ^ k := by
      rw [kolyNormSum, Finset.sum_range_succ, ← kolyNormSum]
    have hterm : (x - 1) * ((k : R) * x ^ k) = (k : R) * x ^ (k + 1) - (k : R) * x ^ k := by
      rw [sub_mul, one_mul, ← mul_assoc, (Nat.cast_commute k x).symm, mul_assoc, ← pow_succ']
    calc
      (x - 1) * kolyDerivSum (k + 1) x + x * kolyNormSum (k + 1) x
        = ((x - 1) * kolyDerivSum k x + x * kolyNormSum k x) +
            ((x - 1) * ((k : R) * x ^ k) + x * x ^ k) := by
          rw [h1, h2, mul_add, mul_add]
          abel
      _ = (k : R) * x ^ k + ((k : R) * x ^ (k + 1) - (k : R) * x ^ k + x ^ (k + 1)) := by
          rw [ih, hterm, ← pow_succ']
      _ = ((k + 1 : ℕ) : R) * x ^ (k + 1) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          abel
/-- Kolyvagin's fundamental derivative-norm identity $(g - 1) D_m(g) = -N_m(g)$ for $g^m = 1$ in
any $\mathbb{Z}/m\mathbb{Z}$-algebra ($1 \le m$). -/
theorem zmod_kolyDeriv_telescoping {m : ℕ} (hm : 1 ≤ m) {A : Type*} [Ring A]
    [Algebra (ZMod m) A] {g : A} (hg : g ^ m = 1) :
    (g - 1) * kolyDerivSum m g = -kolyNormSum m g := by
  have hm_cast : (m : A) = 0 := by
    rw [← map_natCast (algebraMap (ZMod m) A) m, ZMod.natCast_self, map_zero]
  have hnorm_shift : g * kolyNormSum m g = kolyNormSum m g := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [kolyNormSum, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hsum : (∑ k ∈ Finset.range r, g * g ^ k) = ∑ k ∈ Finset.range r, g ^ (k + 1) :=
      Finset.sum_congr rfl (fun k _ => (pow_succ' g k).symm)
    rw [hsum, ← pow_succ', hg, ← pow_zero g,
      ← Finset.sum_range_succ' (fun k => g ^ k) r, Finset.sum_range_succ (fun k => g ^ k) r]
  have htel := sub_one_mul_kolyDerivSum m g
  rw [hm_cast, zero_mul, hnorm_shift] at htel
  exact eq_neg_of_add_eq_zero_left htel

/-! ### 2. Simple Eigenvalue-1 Frobenius Decomposition and Rubin Lemma 1.2.4 -/

/-- Local Frobenius eigen-splitting datum on the rank-$(d + 2)$ torsion module
$W_M = (\mathbb{Z}/p^n\mathbb{Z})^{d + 2}$ at an auxiliary prime $\ell$ and tame conductor $N$. -/
structure KolyvaginFrobSplit (p n d : ℕ) where
  /-- Matrix $F_\ell \in M_{d+2}(\mathbb{Z}/p^n\mathbb{Z})$ of Frobenius at $\ell$ on $W_M$. -/
  frobMat : Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n))
  /-- Change-of-basis matrix $P \in M_{d+2}(\mathbb{Z}/p^n\mathbb{Z})$ adapting coordinates to
  $W_M = W_M^+ \oplus W_M'$. -/
  basisMat : Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n))
  /-- Auxiliary prime $\ell$ at which the local cohomology splitting is formed. -/
  auxPrime : ℕ
  /-- Tame conductor $N$ away from $p$ of the global Galois representation. -/
  tameCond : ℕ
/-- Extensionality for `KolyvaginFrobSplit`. -/
@[scoped ext] theorem kolyvaginFrobSplit_ext {p n d : ℕ} {S₁ S₂ : KolyvaginFrobSplit p n d}
    (hf : S₁.frobMat = S₂.frobMat) (hb : S₁.basisMat = S₂.basisMat)
    (ha : S₁.auxPrime = S₂.auxPrime) (ht : S₁.tameCond = S₂.tameCond) : S₁ = S₂ := by
  cases S₁
  cases S₂
  subst hf hb ha ht
  rfl
/-- Elementary rank-$1$ coordinate projector $E_{0, 0}$ on $(\mathbb{Z}/p^n\mathbb{Z})^{d+2}$. -/
def stdRankOne (p n d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n)) :=
  Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)
/-- Kolyvagin eigenvalue-$1$ generator vector $e_+ \in W_M$ (column $0$ of $P$). -/
def eigenGen {p n d : ℕ} (S : KolyvaginFrobSplit p n d) : Fin (d + 2) → ZMod (p ^ n) :=
  fun i ↦ S.basisMat i 0
/-- Frobenius-invariant dual eigen-covector $\lambda_+ \in W_M^*$ (row $0$ of $\mathrm{adj}(P)$). -/
def eigenDual {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Fin (d + 2) → ZMod (p ^ n) := fun j ↦ S.basisMat.adjugate 0 j
/-- Ambient rank-$1$ eigen-projector matrix $P_+ = P E_{0, 0} \mathrm{adj}(P)$ onto $W_M^+$. -/
def eigenProj {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n)) :=
  S.basisMat * stdRankOne p n d * S.basisMat.adjugate
/-- Rank-$1$-augmented Frobenius difference matrix $B_\ell = (F_\ell - 1) + P_+$. -/
def augFrobDiff {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n)) := (S.frobMat - 1) + eigenProj S
/-- Frobenius biprojection invariance predicate: $\det P = 1$, $F_\ell P_+ = P_+$, and
$P_+ F_\ell = P_+$. -/
def IsFrobSplit {p n d : ℕ} (S : KolyvaginFrobSplit p n d) : Prop :=
  S.basisMat.det = 1 ∧
    S.frobMat * eigenProj S = eigenProj S ∧
    eigenProj S * S.frobMat = eigenProj S
/-- Full Kolyvagin-Rubin simple eigenvalue-$1$ Frobenius splitting predicate at $\ell$. -/
def IsSimpleSplit {p n d : ℕ} (S : KolyvaginFrobSplit p n d) : Prop :=
  IsKolyvaginPrime p n S.tameCond S.auxPrime ∧
    IsFrobSplit S ∧
    IsUnit S.frobMat.det ∧
    IsUnit (augFrobDiff S).det
private theorem stdRankOne_apply (p n d : ℕ) (i j : Fin (d + 2)) :
    stdRankOne p n d i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [stdRankOne, Matrix.vecMulVec_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  · simp [hi]
private theorem stdRankOne_mul_self (p n d : ℕ) :
    stdRankOne p n d * stdRankOne p n d = stdRankOne p n d := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        simp [stdRankOne_apply]
      · simp [stdRankOne_apply, hj]
    · simp [stdRankOne_apply, hi]
  · exact fun k _ hk => by simp [stdRankOne_apply, hk]
  · exact fun h0 => False.elim (h0 (Finset.mem_univ 0))
/-- Outer-product factorization $P_+ = e_+ \lambda_+^T$ of the ambient eigen-projector matrix. -/
theorem eigenProj_eq_vecMulVec {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    eigenProj S = Matrix.vecMulVec (eigenGen S) (eigenDual S) := by
  ext i j
  rw [eigenProj, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [stdRankOne_apply, Matrix.vecMulVec_apply, eigenGen, eigenDual]
    · exact fun k _ hk => by simp [stdRankOne_apply, hk]
    · exact fun h0 => False.elim (h0 (Finset.mem_univ 0))
  · intro k _ hk
    have hzero : (S.basisMat * stdRankOne p n d) i k = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun m _ => by simp [stdRankOne_apply, hk])
    rw [hzero, zero_mul]
  · exact fun h0 => False.elim (h0 (Finset.mem_univ 0))
/-- Explicit rank-$1$ action $P_+ w = (\lambda_+ \cdot w) e_+$ of `eigenProj` on vectors. -/
@[scoped simp] theorem eigenProj_mulVec_eq {p n d : ℕ} (S : KolyvaginFrobSplit p n d)
    (w : Fin (d + 2) → ZMod (p ^ n)) :
    (eigenProj S).mulVec w = dotProduct (eigenDual S) w • eigenGen S := by
  ext i
  change ∑ j, eigenProj S i j * w j = (∑ j, eigenDual S j * w j) * eigenGen S i
  rw [eigenProj_eq_vecMulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.vecMulVec_apply]
  ring
/-- Idempotence $P_+^2 = P_+$ whenever the unimodular change-of-basis matrix satisfies $\det P =
1$. -/
theorem eigenProj_mul_self {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hb : S.basisMat.det = 1) :
    eigenProj S * eigenProj S = eigenProj S := by
  have hadj : S.basisMat.adjugate * S.basisMat = 1 := by
    rw [Matrix.adjugate_mul, hb, one_smul]
  calc
    eigenProj S * eigenProj S
      = S.basisMat * (stdRankOne p n d * ((S.basisMat.adjugate * S.basisMat) *
          (stdRankOne p n d * S.basisMat.adjugate))) := by
        simp only [eigenProj, Matrix.mul_assoc]
    _ = S.basisMat * (stdRankOne p n d * (stdRankOne p n d * S.basisMat.adjugate)) := by
        rw [hadj, Matrix.one_mul]
    _ = eigenProj S := by
        rw [← Matrix.mul_assoc (stdRankOne p n d), stdRankOne_mul_self, eigenProj, Matrix.mul_assoc]
/-- Unimodular duality pairing $\lambda_+ \cdot e_+ = 1$ when $\det P = 1$. -/
theorem dotProduct_eigenDual_eigenGen {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hb : S.basisMat.det = 1) : dotProduct (eigenDual S) (eigenGen S) = 1 := by
  have hadj : S.basisMat.adjugate * S.basisMat = 1 := by
    rw [Matrix.adjugate_mul, hb, one_smul]
  have hmul : (S.basisMat.adjugate * S.basisMat) 0 0 =
      (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) _) 0 0 :=
    congrArg (fun M => M 0 0) hadj
  simpa [Matrix.mul_apply, dotProduct, eigenDual, eigenGen] using hmul
/-- Linear endomorphism of $W_M = (\mathbb{Z}/p^n\mathbb{Z})^{d+2}$ induced by $F_\ell$. -/
def frobEndo {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    (Fin (d + 2) → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] (Fin (d + 2) → ZMod (p ^ n)) :=
  Matrix.toLin' S.frobMat
/-- Under `IsFrobSplit`, the Frobenius endomorphism fixes $e_+$ ($F_\ell e_+ = e_+$). -/
theorem frobMat_mulVec_eigenGen {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hf : IsFrobSplit S) :
    frobEndo S (eigenGen S) = eigenGen S := by
  change S.frobMat.mulVec (eigenGen S) = eigenGen S
  have hproj_gen : (eigenProj S).mulVec (eigenGen S) = eigenGen S := by
    rw [eigenProj_mulVec_eq, dotProduct_eigenDual_eigenGen hf.1, one_smul]
  calc
    S.frobMat.mulVec (eigenGen S)
      = S.frobMat.mulVec ((eigenProj S).mulVec (eigenGen S)) := by conv_lhs => rw [← hproj_gen]
    _ = (S.frobMat * eigenProj S).mulVec (eigenGen S) :=
        Matrix.mulVec_mulVec (eigenGen S) S.frobMat (eigenProj S)
    _ = (eigenProj S).mulVec (eigenGen S) := by rw [hf.2.1]
    _ = eigenGen S := hproj_gen
/-- Frobenius coboundary endomorphism $F_\ell - 1 : W_M \to W_M$. -/
def frobSubOne {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    (Fin (d + 2) → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] (Fin (d + 2) → ZMod (p ^ n)) :=
  Matrix.toLin' (S.frobMat - 1)
/-- Under `IsFrobSplit`, the coboundary operator annihilates $e_+$ ($(F_\ell - 1) e_+ = 0$). -/
theorem frobSubOne_eigenGen {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hf : IsFrobSplit S) :
    frobSubOne S (eigenGen S) = 0 := by
  change (S.frobMat - 1).mulVec (eigenGen S) = 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact sub_eq_zero.mpr (frobMat_mulVec_eigenGen hf)
/-- Frobenius coboundary image $(F_\ell - 1) W_M \subseteq W_M$, whose quotient models unramified
local cohomology $H^1_f(\mathbb{Q}_\ell, W_M)$. -/
def frobImageSub {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Submodule (ZMod (p ^ n)) (Fin (d + 2) → ZMod (p ^ n)) := LinearMap.range (frobSubOne S)
/-- Singular local cohomology submodule $H^1_s(\mathbb{Q}_\ell, W_M) = \ker(F_\ell - 1) \subseteq
W_M$. -/
def singCohomSub {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Submodule (ZMod (p ^ n)) (Fin (d + 2) → ZMod (p ^ n)) := LinearMap.ker (frobSubOne S)
/-- Kolyvagin eigenvalue-$1$ rank-$1$ submodule $W_M^+ = \mathrm{im}(P_+) \subseteq W_M$. -/
def plusEigenSub {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Submodule (ZMod (p ^ n)) (Fin (d + 2) → ZMod (p ^ n)) :=
  LinearMap.range (Matrix.toLin' (eigenProj S))
/-- Complementary $F_\ell$-invariant submodule $W_M' = \ker(P_+) \subseteq W_M$. -/
def compEigenSub {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Submodule (ZMod (p ^ n)) (Fin (d + 2) → ZMod (p ^ n)) :=
  LinearMap.ker (Matrix.toLin' (eigenProj S))
private theorem eigenProj_mul_frobSubOne {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hf : IsFrobSplit S) : eigenProj S * (S.frobMat - 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hf.2.2, sub_self]
private theorem frobSubOne_mul_eigenProj {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hf : IsFrobSplit S) : (S.frobMat - 1) * eigenProj S = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hf.2.1, sub_self]
private theorem eigenProj_mul_augFrobDiff {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hf : IsFrobSplit S) : eigenProj S * augFrobDiff S = eigenProj S := by
  rw [augFrobDiff, Matrix.mul_add, eigenProj_mul_frobSubOne hf, zero_add, eigenProj_mul_self hf.1]
/-- Rubin Lemma 1.2.4 (singular part): under `IsSimpleSplit`, $\ker(F_\ell - 1) = W_M^+$. -/
theorem singCohomSub_eq_plus {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    singCohomSub S = plusEigenSub S := by
  ext w
  simp only [singCohomSub, plusEigenSub, LinearMap.mem_ker, LinearMap.mem_range,
    frobSubOne, Matrix.toLin'_apply]
  constructor
  · intro hw
    have haug : (augFrobDiff S).mulVec w = (eigenProj S).mulVec w := by
      rw [augFrobDiff, Matrix.add_mulVec, hw, zero_add]
    have haug_proj :
        (augFrobDiff S).mulVec ((eigenProj S).mulVec w) = (eigenProj S).mulVec w := by
      rw [Matrix.mulVec_mulVec, augFrobDiff, Matrix.add_mul, frobSubOne_mul_eigenProj hS.2.1,
        zero_add, eigenProj_mul_self hS.2.1.1]
    have hinj : w = (eigenProj S).mulVec w := by
      have hmul_eq : ((augFrobDiff S)⁻¹ * augFrobDiff S).mulVec w =
          ((augFrobDiff S)⁻¹ * augFrobDiff S).mulVec ((eigenProj S).mulVec w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, haug, haug_proj]
      simpa [Matrix.nonsing_inv_mul _ hS.2.2.2] using hmul_eq
    exact ⟨w, hinj.symm⟩
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, frobSubOne_mul_eigenProj hS.2.1, Matrix.zero_mulVec]
/-- Rubin Lemma 1.2.4 (coboundary part): under `IsSimpleSplit`, $(F_\ell - 1) W_M = W_M'$. -/
theorem frobImageSub_eq_comp {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    frobImageSub S = compEigenSub S := by
  ext w
  simp only [frobImageSub, compEigenSub, LinearMap.mem_range, LinearMap.mem_ker,
    frobSubOne, Matrix.toLin'_apply]
  constructor
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, eigenProj_mul_frobSubOne hS.2.1, Matrix.zero_mulVec]
  · intro hw
    let v : Fin (d + 2) → ZMod (p ^ n) := ((augFrobDiff S)⁻¹).mulVec w
    have hBv : (augFrobDiff S).mulVec v = w := by
      simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS.2.2.2]
    have hPv : (eigenProj S).mulVec v = 0 := by
      calc
        (eigenProj S).mulVec v
          = (eigenProj S * augFrobDiff S).mulVec v := by rw [eigenProj_mul_augFrobDiff hS.2.1]
        _ = (eigenProj S).mulVec ((augFrobDiff S).mulVec v) :=
            (Matrix.mulVec_mulVec v (eigenProj S) (augFrobDiff S)).symm
        _ = (eigenProj S).mulVec w := by rw [hBv]
        _ = 0 := hw
    refine ⟨v, ?_⟩
    have hsplit : (augFrobDiff S).mulVec v = (S.frobMat - 1).mulVec v + (eigenProj S).mulVec v :=
      Matrix.add_mulVec (S.frobMat - 1) (eigenProj S) v
    rw [hBv, hPv, add_zero] at hsplit
    exact hsplit.symm
/-- Direct-sum complementation $W_M = H^1_s(\mathbb{Q}_\ell, W_M) \oplus (F_\ell - 1) W_M$. -/
theorem isCompl_sing_frobImage {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    IsCompl (singCohomSub S) (frobImageSub S) := by
  rw [singCohomSub_eq_plus hS, frobImageSub_eq_comp hS]
  refine IsCompl.of_eq ?_ ?_
  · ext w
    simp only [Submodule.mem_inf, Submodule.mem_bot, plusEigenSub, compEigenSub,
      LinearMap.mem_range, LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · rintro ⟨⟨u, rfl⟩, hker⟩
      rw [Matrix.mulVec_mulVec, eigenProj_mul_self hS.2.1.1] at hker
      exact hker
    · rintro rfl
      exact ⟨⟨0, Matrix.mulVec_zero _⟩, Matrix.mulVec_zero _⟩
  · ext w
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨(eigenProj S).mulVec w, ⟨w, rfl⟩, w - (eigenProj S).mulVec w, ?_,
      add_sub_cancel _ _⟩
    simp only [compEigenSub, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, eigenProj_mul_self hS.2.1.1, sub_self]
/-- Rubin Lemma 1.2.4 coordinate isomorphism $\mathbb{Z}/p^n\mathbb{Z} \xrightarrow{\sim}
H^1_s(\mathbb{Q}_\ell, W_M)$ sending $c \mapsto c \cdot e_+$. -/
def singLineEquiv {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    ZMod (p ^ n) ≃ₗ[ZMod (p ^ n)] singCohomSub S where
  toFun c := ⟨c • eigenGen S, by
    rw [singCohomSub_eq_plus hS]
    refine ⟨c • eigenGen S, ?_⟩
    rw [Matrix.toLin'_apply, eigenProj_mulVec_eq, dotProduct_smul,
      dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one]⟩
  map_add' c₁ c₂ := Subtype.ext (add_smul c₁ c₂ (eigenGen S))
  map_smul' r c := Subtype.ext (mul_smul r c (eigenGen S))
  invFun w := dotProduct (eigenDual S) w.1
  left_inv c := by
    dsimp only
    rw [dotProduct_smul, dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one]
  right_inv w := by
    have hw : w.1 ∈ plusEigenSub S := singCohomSub_eq_plus hS ▸ w.2
    rcases hw with ⟨u, hu⟩
    apply Subtype.ext
    have hproj : (eigenProj S).mulVec w.1 = w.1 := by
      rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, eigenProj_mul_self hS.2.1.1]
    rw [eigenProj_mulVec_eq] at hproj
    exact hproj
/-- Unit normalization $\psi_s(1) = e_+$ of the singular coordinate equivalence. -/
@[scoped simp] theorem singLineEquiv_one {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) :
    (singLineEquiv hS 1 : Fin (d + 2) → ZMod (p ^ n)) = eigenGen S :=
  one_smul (ZMod (p ^ n)) (eigenGen S)
/-- Rubin Lemma 1.2.4 coordinate isomorphism $H^1_f(\mathbb{Q}_\ell, W_M) \xrightarrow{\sim}
\mathbb{Z}/p^n\mathbb{Z}$ sending $[w] \mapsto \lambda_+ \cdot w$. -/
def finLineEquiv {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    ((Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub S) ≃ₗ[ZMod (p ^ n)] ZMod (p ^ n) :=
  let evalDual : (Fin (d + 2) → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] ZMod (p ^ n) :=
    { toFun := fun w => dotProduct (eigenDual S) w
      map_add' := fun u v => dotProduct_add (eigenDual S) u v
      map_smul' := fun r u => dotProduct_smul r (eigenDual S) u }
  have hker : frobImageSub S ≤ LinearMap.ker evalDual := by
    rw [frobImageSub_eq_comp hS]
    intro w hw
    rw [compEigenSub, LinearMap.mem_ker, Matrix.toLin'_apply, eigenProj_mulVec_eq] at hw
    have hdot := congrArg (dotProduct (eigenDual S)) hw
    rw [dotProduct_smul, dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one,
      dotProduct_zero] at hdot
    exact hdot
  let fwd := (frobImageSub S).liftQ evalDual hker
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := fun c => Submodule.Quotient.mk (c • eigenGen S)
    left_inv := fun q => by
      induction q using Quotient.inductionOn with
      | h w =>
        change Submodule.Quotient.mk (dotProduct (eigenDual S) w • eigenGen S) =
          Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq, frobImageSub_eq_comp hS, compEigenSub, LinearMap.mem_ker,
          Matrix.toLin'_apply, Matrix.mulVec_sub, eigenProj_mulVec_eq, dotProduct_smul,
          dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one, eigenProj_mulVec_eq,
          sub_self]
    right_inv := fun c => by
      change dotProduct (eigenDual S) (c • eigenGen S) = c
      rw [dotProduct_smul, dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one] }
/-- Unit normalization $\psi_f([e_+]) = 1$ of the unramified coordinate equivalence. -/
@[scoped simp] theorem finLineEquiv_eigenGen {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) :
    finLineEquiv hS (Submodule.Quotient.mk (eigenGen S)) = 1 :=
  dotProduct_eigenDual_eigenGen hS.2.1.1
/-- Finiteness of $H^1_s(\mathbb{Q}_\ell, W_M)$ under `IsSimpleSplit`. -/
theorem finite_singCohomSub {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) : Finite (singCohomSub S) := by
  have hpn3 : 3 ≤ p ^ n := isAdmissibleLevel_three_le hS.1.1
  have : NeZero (p ^ n) := ⟨by omega⟩
  exact Finite.of_equiv (ZMod (p ^ n)) (singLineEquiv hS).toEquiv
/-- Finiteness of $H^1_f(\mathbb{Q}_\ell, W_M)$ under `IsSimpleSplit`. -/
theorem finite_finiteCohom {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) : Finite ((Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub S) := by
  have hpn3 : 3 ≤ p ^ n := isAdmissibleLevel_three_le hS.1.1
  have : NeZero (p ^ n) := ⟨by omega⟩
  exact Finite.of_equiv (ZMod (p ^ n)) (finLineEquiv hS).symm.toEquiv
/-- Exact cardinality $\lvert H^1_s(\mathbb{Q}_\ell, W_M) \rvert = p^n$ under `IsSimpleSplit`. -/
theorem natCard_singCohomSub {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) : Nat.card (singCohomSub S) = p ^ n := by
  rw [← Nat.card_congr (singLineEquiv hS).toEquiv, Nat.card_zmod]
/-- Exact cardinality $\lvert H^1_f(\mathbb{Q}_\ell, W_M) \rvert = p^n$ under `IsSimpleSplit`. -/
theorem natCard_finiteCohom {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    Nat.card ((Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub S) = p ^ n := by
  rw [Nat.card_congr (finLineEquiv hS).toEquiv, Nat.card_zmod]

/-! ### 3. Rubin Prop. 4.4.8 Characteristic-Cofactor Finite-Singular Isomorphism -/

/-- Characteristic-cofactor matrix $Q_\ell(F_\ell) = \mathrm{adj}(1 - F_\ell)$. -/
def cofactorMat {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n)) := (1 - S.frobMat).adjugate
/-- Characteristic-cofactor linear endomorphism $Q_\ell(F_\ell) : W_M \to W_M$. -/
def cofactorEndo {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    (Fin (d + 2) → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] (Fin (d + 2) → ZMod (p ^ n)) :=
  Matrix.toLin' (cofactorMat S)
/-- Rank-$1$-augmented Euler difference matrix $C_\ell = (1 - F_\ell) + P_+$. -/
def augSymmDiff {p n d : ℕ} (S : KolyvaginFrobSplit p n d) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod (p ^ n)) := (1 - S.frobMat) + eigenProj S
/-- Characteristic-cofactor scalar $u_\ell = \det((1 - F_\ell) + P_+) \in
\mathbb{Z}/p^n\mathbb{Z}$. -/
def cofactorUnit {p n d : ℕ} (S : KolyvaginFrobSplit p n d) : ZMod (p ^ n) :=
  (augSymmDiff S).det
/-- Unipotent-root predicate: $\det F_\ell$ is a unit and $\det(1 - F_\ell) = 0$. -/
def HasUnipotRoot {p n d : ℕ} (S : KolyvaginFrobSplit p n d) : Prop :=
  IsUnit S.frobMat.det ∧ (1 - S.frobMat).det = 0
/-- Under `HasUnipotRoot`, $\mathrm{adj}(1 - F_\ell)$ maps $W_M$ into $\ker(F_\ell - 1)$. -/
theorem cofactorEndo_mem_sing {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hU : HasUnipotRoot S) (w : Fin (d + 2) → ZMod (p ^ n)) :
    cofactorEndo S w ∈ singCohomSub S := by
  simp only [singCohomSub, LinearMap.mem_ker, frobSubOne, cofactorEndo, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec]
  have hneg : S.frobMat - 1 = -(1 - S.frobMat) := by abel
  have hadj : (1 - S.frobMat) * cofactorMat S = 0 := by
    rw [cofactorMat, Matrix.mul_adjugate, hU.2, zero_smul]
  rw [hneg, Matrix.neg_mul, hadj, neg_zero, Matrix.zero_mulVec]
/-- Under `HasUnipotRoot`, $(F_\ell - 1) W_M$ lies in the kernel of `cofactorEndo`. -/
theorem frobImageSub_le_ker_cofactor {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hU : HasUnipotRoot S) : frobImageSub S ≤ LinearMap.ker (cofactorEndo S) := by
  rintro _ ⟨w, rfl⟩
  simp only [LinearMap.mem_ker, frobSubOne, cofactorEndo, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have hneg : S.frobMat - 1 = -(1 - S.frobMat) := by abel
  have hadj : cofactorMat S * (1 - S.frobMat) = 0 := by
    rw [cofactorMat, Matrix.adjugate_mul, hU.2, zero_smul]
  rw [hneg, Matrix.mul_neg, hadj, neg_zero, Matrix.zero_mulVec]
/-- Rubin's finite-singular comparison homomorphism $\phi_\ell^{\mathrm{fs}} : H^1_f \to H^1_s$. -/
def finSingHom {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hU : HasUnipotRoot S) :
    ((Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub S) →ₗ[ZMod (p ^ n)] singCohomSub S :=
  (frobImageSub S).liftQ
    (LinearMap.codRestrict (singCohomSub S) (cofactorEndo S) (cofactorEndo_mem_sing hU))
    (fun _ hw => Subtype.ext (frobImageSub_le_ker_cofactor hU hw))
/-- Quotient evaluation formula $\phi_\ell^{\mathrm{fs}}([w]) = Q_\ell(F_\ell)(w)$. -/
@[scoped simp] theorem finSingHom_mk {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hU : HasUnipotRoot S) (w : Fin (d + 2) → ZMod (p ^ n)) :
    (finSingHom hU (Submodule.Quotient.mk w) : Fin (d + 2) → ZMod (p ^ n)) =
      cofactorEndo S w := rfl
/-- Reflection factorization $B_\ell = (2 P_+ - 1) C_\ell$ under `IsFrobSplit`. -/
theorem augFrobDiff_eq_refl_mul {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hf : IsFrobSplit S) :
    augFrobDiff S = ((2 : ZMod (p ^ n)) • eigenProj S - 1) * augSymmDiff S := by
  have hp_sub : eigenProj S * (1 - S.frobMat) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hf.2.2, sub_self]
  rw [augSymmDiff, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, hp_sub, smul_zero,
    Matrix.one_mul, zero_sub, Matrix.sub_mul, Matrix.smul_mul, eigenProj_mul_self hf.1,
    Matrix.one_mul, augFrobDiff]
  have htwo : (2 : ZMod (p ^ n)) • eigenProj S - eigenProj S = eigenProj S := by
    have h11 : (2 : ZMod (p ^ n)) = 1 + 1 := by ring
    rw [h11, add_smul, one_smul, add_sub_cancel_right]
  rw [htwo]
  abel
private theorem isUnit_two_eigenProj_sub_one_det {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hb : S.basisMat.det = 1) : IsUnit ((2 : ZMod (p ^ n)) • eigenProj S - 1).det := by
  let J := (2 : ZMod (p ^ n)) • eigenProj S - 1
  have htwo : (2 : ZMod (p ^ n)) • eigenProj S - eigenProj S = eigenProj S := by
    have h11 : (2 : ZMod (p ^ n)) = 1 + 1 := by ring
    rw [h11, add_smul, one_smul, add_sub_cancel_right]
  have hsq : J * J = 1 := by
    simp only [J, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      eigenProj_mul_self hb, Matrix.one_mul, Matrix.mul_one]
    rw [htwo]
    abel
  have hdet : J.det * J.det = 1 := by rw [← Matrix.det_mul, hsq, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨J.det, hdet⟩
/-- Invertibility of $u_\ell \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ under `IsSimpleSplit`. -/
theorem isUnit_cofactorUnit {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    IsUnit (cofactorUnit S) := by
  have hdet : (augFrobDiff S).det =
      ((2 : ZMod (p ^ n)) • eigenProj S - 1).det * cofactorUnit S := by
    rw [augFrobDiff_eq_refl_mul hS.2.1, Matrix.det_mul, cofactorUnit]
  exact isUnit_of_mul_isUnit_right (hdet ▸ hS.2.2.2)
/-- Equivalence of unit cofactor determinants for $1 - F_\ell^{-1}$ and $1 - F_\ell$ when
$F_\ell$ is an invertible matrix satisfying `IsFrobSplit`. -/
theorem isUnit_invDiff_iff {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hF : IsUnit S.frobMat) (hf : IsFrobSplit S) :
    IsUnit ((1 - S.frobMat⁻¹ + eigenProj S).det) ↔ IsUnit (cofactorUnit S) := by
  have hf_det : IsUnit S.frobMat.det := (Matrix.isUnit_iff_isUnit_det S.frobMat).mp hF
  have hfac_inv : augFrobDiff S = S.frobMat * (1 - S.frobMat⁻¹ + eigenProj S) := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv _ hf_det,
      hf.2.1, augFrobDiff]
  have hdet_inv : (augFrobDiff S).det = S.frobMat.det * (1 - S.frobMat⁻¹ + eigenProj S).det := by
    rw [hfac_inv, Matrix.det_mul]
  have hdet_symm : (augFrobDiff S).det =
      ((2 : ZMod (p ^ n)) • eigenProj S - 1).det * cofactorUnit S := by
    rw [augFrobDiff_eq_refl_mul hf, Matrix.det_mul, cofactorUnit]
  have hJ : IsUnit ((2 : ZMod (p ^ n)) • eigenProj S - 1).det :=
    isUnit_two_eigenProj_sub_one_det hf.1
  refine ⟨fun h1 => isUnit_of_mul_isUnit_right (hdet_symm ▸ (hdet_inv ▸ hf_det.mul h1)),
    fun h2 => isUnit_of_mul_isUnit_right (hdet_inv ▸ (hdet_symm ▸ hJ.mul h2))⟩
/-- Adjugate identity $\mathrm{adj}(1 - E_{0, 0}) = E_{0, 0}$ in ambient rank $d + 2 \ge 2$. -/
theorem stdRankOne_compl_adjugate (p n d : ℕ) :
    (1 - stdRankOne p n d).adjugate = stdRankOne p n d := by
  ext i j
  rw [Matrix.adjugate_apply, stdRankOne_apply]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      have hupd : (1 - stdRankOne p n d).updateRow 0 (Pi.single 0 1) = 1 := by
        ext r c
        by_cases hr : r = 0
        · subst hr
          rw [Matrix.updateRow_self]
          by_cases hc : c = 0
          · subst hc
            simp
          · simp [hc, Ne.symm hc]
        · rw [Matrix.updateRow_ne hr]
          simp [stdRankOne_apply, hr, Matrix.one_apply]
      simp [hupd]
    · simp only [hi, false_and, ↓reduceIte]
      refine Matrix.det_zero_of_row_eq (i := 0) (j := i) (Ne.symm hi) ?_
      ext c
      simp only [Matrix.updateRow_apply, ↓reduceIte, hi, Matrix.sub_apply, Matrix.one_apply,
        stdRankOne_apply, false_and, sub_zero, Pi.single_apply, eq_comm]
  · simp only [hj, and_false, ↓reduceIte]
    refine Matrix.det_eq_zero_of_row_eq_zero 0 (fun c => ?_)
    rw [Matrix.updateRow_ne (Ne.symm hj)]
    by_cases hc : c = 0
    · subst hc
      simp [stdRankOne_apply]
    · simp [stdRankOne_apply, hc, Ne.symm hc]
/-- Conjugation invariance $\mathrm{adj}(1 - P_+) = P_+$ whenever $\det P = 1$. -/
theorem eigenProj_compl_adjugate {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hb : S.basisMat.det = 1) : (1 - eigenProj S).adjugate = eigenProj S := by
  have hmul_adj : S.basisMat * S.basisMat.adjugate = 1 := by rw [Matrix.mul_adjugate, hb, one_smul]
  have hconj : 1 - eigenProj S = S.basisMat * (1 - stdRankOne p n d) * S.basisMat.adjugate := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hmul_adj, eigenProj]
  have hadj_det : S.basisMat.adjugate.det = 1 := by
    have hd := congrArg Matrix.det hmul_adj
    rw [Matrix.det_mul, hb, one_mul, Matrix.det_one] at hd
    exact hd
  have hadj_adj : S.basisMat.adjugate.adjugate = S.basisMat := by
    calc
      S.basisMat.adjugate.adjugate
        = (S.basisMat * S.basisMat.adjugate) * S.basisMat.adjugate.adjugate := by
          rw [hmul_adj, Matrix.one_mul]
      _ = S.basisMat * (S.basisMat.adjugate * S.basisMat.adjugate.adjugate) :=
          Matrix.mul_assoc _ _ _
      _ = S.basisMat := by rw [Matrix.mul_adjugate, hadj_det, one_smul, Matrix.mul_one]
  rw [hconj, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    stdRankOne_compl_adjugate, hadj_adj, ← Matrix.mul_assoc, eigenProj]
/-- Characteristic-cofactor matrix identity $Q_\ell(F_\ell) = u_\ell P_+$ under `IsSimpleSplit`. -/
theorem cofactorMat_eq_smul_proj {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    cofactorMat S = cofactorUnit S • eigenProj S := by
  have hfac : 1 - S.frobMat = (1 - eigenProj S) * augSymmDiff S := by
    rw [augSymmDiff, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_one, hS.2.1.2.2, sub_self, zero_add, eigenProj_mul_self hS.2.1.1]
    abel
  have hC_proj : augSymmDiff S * eigenProj S = eigenProj S := by
    rw [augSymmDiff, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hS.2.1.2.1, sub_self,
      zero_add, eigenProj_mul_self hS.2.1.1]
  rw [cofactorMat, hfac, Matrix.adjugate_mul_distrib, eigenProj_compl_adjugate hS.2.1.1]
  calc
    (augSymmDiff S).adjugate * eigenProj S
      = (augSymmDiff S).adjugate * (augSymmDiff S * eigenProj S) := by rw [hC_proj]
    _ = ((augSymmDiff S).adjugate * augSymmDiff S) * eigenProj S := (Matrix.mul_assoc _ _ _).symm
    _ = cofactorUnit S • eigenProj S := by
      rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, cofactorUnit]
/-- Every `IsSimpleSplit` datum satisfies `HasUnipotRoot`. -/
theorem isSimpleSplit_hasUnipotRoot {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) : HasUnipotRoot S := by
  refine ⟨hS.2.2.1, ?_⟩
  have hsub_gen : (1 - S.frobMat).mulVec (eigenGen S) = 0 := by
    have hfgen : S.frobMat.mulVec (eigenGen S) = eigenGen S := frobMat_mulVec_eigenGen hS.2.1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfgen, sub_self]
  have hadj_mul : ((1 - S.frobMat).adjugate * (1 - S.frobMat)).mulVec (eigenGen S) = 0 := by
    rw [← Matrix.mulVec_mulVec, hsub_gen, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj_mul
  have hdot := congrArg (dotProduct (eigenDual S)) hadj_mul
  simpa [dotProduct_smul, dotProduct_eigenDual_eigenGen hS.2.1.1, dotProduct_zero] using hdot
/-- Eigenvalue formula $Q_\ell(F_\ell)(e_+) = u_\ell e_+$ on the Kolyvagin generator. -/
theorem cofactorEndo_eigenGen {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    cofactorEndo S (eigenGen S) = cofactorUnit S • eigenGen S := by
  simp only [cofactorEndo, Matrix.toLin'_apply, cofactorMat_eq_smul_proj hS,
    Matrix.smul_mulVec, eigenProj_mulVec_eq, dotProduct_eigenDual_eigenGen hS.2.1.1, one_smul]
/-- Rubin Proposition 4.4.8 (bijectivity): under `IsSimpleSplit`, $\phi_\ell^{\mathrm{fs}} :
H^1_f(\mathbb{Q}_\ell, W_M) \to H^1_s(\mathbb{Q}_\ell, W_M)$ is bijective. -/
theorem bijective_finSingHom {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    Function.Bijective (finSingHom (isSimpleSplit_hasUnipotRoot hS)) := by
  obtain ⟨u, hu⟩ := isUnit_cofactorUnit hS
  have hinj : Function.Injective (finSingHom (isSimpleSplit_hasUnipotRoot hS)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Quotient.inductionOn with
    | h w =>
      have hw0 : cofactorEndo S w = 0 := congrArg Subtype.val hq
      simp only [cofactorEndo, Matrix.toLin'_apply, cofactorMat_eq_smul_proj hS,
        Matrix.smul_mulVec, eigenProj_mulVec_eq, smul_smul] at hw0
      have hdot := congrArg (dotProduct (eigenDual S)) hw0
      simp only [dotProduct_smul, dotProduct_eigenDual_eigenGen hS.2.1.1, smul_eq_mul, mul_one,
        dotProduct_zero] at hdot
      have hcov_zero : dotProduct (eigenDual S) w = 0 := by
        calc
          dotProduct (eigenDual S) w
            = (↑u⁻¹ * cofactorUnit S) * dotProduct (eigenDual S) w := by
              rw [← hu, Units.inv_mul, one_mul]
          _ = ↑u⁻¹ * (cofactorUnit S * dotProduct (eigenDual S) w) := mul_assoc _ _ _
          _ = 0 := by rw [hdot, mul_zero]
      change Submodule.Quotient.mk w = 0
      rw [Submodule.Quotient.mk_eq_zero, frobImageSub_eq_comp hS]
      simp [compEigenSub, LinearMap.mem_ker, Matrix.toLin'_apply, hcov_zero]
  have hsurj : Function.Surjective (finSingHom (isSimpleSplit_hasUnipotRoot hS)) := by
    rintro ⟨y, hy⟩
    rw [singCohomSub_eq_plus hS] at hy
    rcases hy with ⟨v, rfl⟩
    let c : ZMod (p ^ n) := ↑u⁻¹ * dotProduct (eigenDual S) v
    refine ⟨Submodule.Quotient.mk (c • eigenGen S), Subtype.ext ?_⟩
    simp only [finSingHom_mk, map_smul, cofactorEndo_eigenGen hS, Matrix.toLin'_apply,
      eigenProj_mulVec_eq, smul_smul, c]
    have hcancel : ↑u⁻¹ * dotProduct (eigenDual S) v * cofactorUnit S =
        dotProduct (eigenDual S) v := by
      calc
        ↑u⁻¹ * dotProduct (eigenDual S) v * cofactorUnit S
          = (↑u⁻¹ * cofactorUnit S) * dotProduct (eigenDual S) v := by ring
        _ = dotProduct (eigenDual S) v := by rw [← hu, Units.inv_mul, one_mul]
    rw [hcancel]
  exact ⟨hinj, hsurj⟩
/-- Rubin Prop. 4.4.8 finite-singular isomorphism $\phi_\ell^{\mathrm{fs}} : H^1_f \simeq H^1_s$. -/
noncomputable def finSingEquiv {p n d : ℕ} {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) :
    ((Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub S) ≃ₗ[ZMod (p ^ n)] singCohomSub S :=
  LinearEquiv.ofBijective (finSingHom (isSimpleSplit_hasUnipotRoot hS)) (bijective_finSingHom hS)
/-- Explicit action $\phi_\ell^{\mathrm{fs}}([w]) = u_\ell (\lambda_+ \cdot w) e_+$ on classes. -/
theorem finSingEquiv_apply_mk {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) (w : Fin (d + 2) → ZMod (p ^ n)) :
    (finSingEquiv hS (Submodule.Quotient.mk w) : Fin (d + 2) → ZMod (p ^ n)) =
      (cofactorUnit S * dotProduct (eigenDual S) w) • eigenGen S := by
  change cofactorEndo S w = (cofactorUnit S * dotProduct (eigenDual S) w) • eigenGen S
  simp [cofactorEndo, Matrix.toLin'_apply, cofactorMat_eq_smul_proj hS, smul_smul]

/-! ### 4. Rubin Theorem 4.5.4 Singular-to-Finite Derivative Law and Tower Compatibility -/

/-- Local derived Euler-system pair $(\kappa_r, \kappa_{r\ell})$ at an auxiliary prime $\ell$. -/
structure DerivedLocalPair (p n d : ℕ) where
  /-- Local Frobenius eigen-splitting datum at the auxiliary prime $\ell$. -/
  split : KolyvaginFrobSplit p n d
  /-- Ambient vector $w_r \in W_M$ representing $\mathrm{loc}_\ell^f(\kappa_r)$. -/
  baseRep : Fin (d + 2) → ZMod (p ^ n)
  /-- Singular residue vector $\partial_\ell(\kappa_{r\ell}) \in W_M$ of the derived class. -/
  derivSing : Fin (d + 2) → ZMod (p ^ n)
  /-- Base squarefree-radical conductor index $r$ of $\kappa_r$. -/
  radCond : ℕ
/-- Extensionality for `DerivedLocalPair`. -/
@[scoped ext] theorem derivedLocalPair_ext {p n d : ℕ} {P₁ P₂ : DerivedLocalPair p n d}
    (hs : P₁.split = P₂.split) (hb : P₁.baseRep = P₂.baseRep)
    (hd : P₁.derivSing = P₂.derivSing) (hr : P₁.radCond = P₂.radCond) : P₁ = P₂ := by
  cases P₁
  cases P₂
  subst hs hb hd hr
  rfl
/-- Constructor assembling a `DerivedLocalPair` with $\partial_\ell = Q_\ell(F_\ell)(w_r)$. -/
def mkDerivedPair {p n d : ℕ} (S : KolyvaginFrobSplit p n d)
    (baseRep : Fin (d + 2) → ZMod (p ^ n)) (radCond : ℕ) : DerivedLocalPair p n d where
  split := S
  baseRep := baseRep
  derivSing := cofactorEndo S baseRep
  radCond := radCond
/-- Rubin Theorem 4.5.4 local derivative predicate at a Kolyvagin prime $\ell \nmid r$. -/
def IsRubinDeriv {p n d : ℕ} (P : DerivedLocalPair p n d) : Prop :=
  IsSimpleSplit P.split ∧
    1 ≤ P.radCond ∧
    Nat.Coprime P.split.auxPrime P.radCond ∧
    P.derivSing = cofactorEndo P.split P.baseRep
/-- Every pair from `mkDerivedPair` with `IsSimpleSplit` and coprime $r \ge 1$ is `IsRubinDeriv`. -/
theorem isRubinDeriv_mkDerivedPair {p n d : ℕ} {S : KolyvaginFrobSplit p n d}
    (hS : IsSimpleSplit S) (baseRep : Fin (d + 2) → ZMod (p ^ n))
    {radCond : ℕ} (hr : 1 ≤ radCond) (hcop : Nat.Coprime S.auxPrime radCond) :
    IsRubinDeriv (mkDerivedPair S baseRep radCond) := ⟨hS, hr, hcop, rfl⟩
/-- Unramified local cohomology class $\mathrm{loc}_\ell^f(\kappa_r) = [w_r] \in H^1_f$. -/
def baseFinClass {p n d : ℕ} (P : DerivedLocalPair p n d) :
    (Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub P.split := Submodule.Quotient.mk P.baseRep
/-- Under `IsRubinDeriv`, $\partial_\ell(\kappa_{r\ell})$ lies in $H^1_s = \ker(F_\ell - 1)$. -/
theorem derivSing_mem_sing {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    P.derivSing ∈ singCohomSub P.split := by
  rw [hP.2.2.2]
  exact cofactorEndo_mem_sing (isSimpleSplit_hasUnipotRoot hP.1) P.baseRep
/-- Bundled singular cohomology class $\partial_\ell(\kappa_{r\ell}) \in H^1_s$. -/
def derivSingClass {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    singCohomSub P.split := ⟨P.derivSing, derivSing_mem_sing hP⟩
/-- Rubin Thm. 4.5.4 derivative law $\partial_\ell(\kappa_{r\ell}) =
\phi_\ell^{\mathrm{fs}}(\mathrm{loc}_\ell^f(\kappa_r))$. -/
theorem derivSingClass_eq_finSingEquiv {p n d : ℕ} {P : DerivedLocalPair p n d}
    (hP : IsRubinDeriv P) : derivSingClass hP = finSingEquiv hP.1 (baseFinClass P) :=
  Subtype.ext hP.2.2.2
/-- Annihilator ideal $\mathrm{Ann}_R(m) = \{r \in R \mid r \cdot m = 0\}$ of a module element. -/
def elemAnn (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) : Ideal R :=
  LinearMap.ker (LinearMap.toSpanSingleton R M m)
/-- Membership characterization $r \in \mathrm{Ann}_R(m) \iff r \cdot m = 0$. -/
@[scoped simp] theorem mem_elemAnn_iff (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m : M) (r : R) : r ∈ elemAnn R m ↔ r • m = 0 := by
  simp [elemAnn]
/-- Any $R$-linear equivalence preserves element annihilator ideals. -/
theorem elemAnn_map_equiv {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) (x : M₁) : elemAnn R (e x) = elemAnn R x := by
  ext r
  simp only [mem_elemAnn_iff, ← map_smul, map_eq_zero_iff e e.injective]
/-- Rubin Thm. 4.5.4 annihilator equality $\mathrm{Ann}(\partial_\ell(\kappa_{r\ell})) =
\mathrm{Ann}(\mathrm{loc}_\ell^f(\kappa_r))$. -/
theorem elemAnn_derivSing_eq {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    elemAnn (ZMod (p ^ n)) P.derivSing = elemAnn (ZMod (p ^ n)) (baseFinClass P) := by
  have hsub : elemAnn (ZMod (p ^ n)) P.derivSing = elemAnn (ZMod (p ^ n)) (derivSingClass hP) := by
    ext r
    simp [derivSingClass, Subtype.ext_iff]
  rw [hsub, derivSingClass_eq_finSingEquiv hP, elemAnn_map_equiv]
/-- Vanishing law $\partial_\ell(\kappa_{r\ell}) = 0 \iff \mathrm{loc}_\ell^f(\kappa_r) = 0$. -/
theorem derivSing_eq_zero_iff {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    P.derivSing = 0 ↔ baseFinClass P = 0 := by
  have hcls : P.derivSing = 0 ↔ derivSingClass hP = 0 := by simp [derivSingClass, Subtype.ext_iff]
  rw [hcls, derivSingClass_eq_finSingEquiv hP]
  exact map_eq_zero_iff (finSingEquiv hP.1) (finSingEquiv hP.1).injective
/-- Coboundary criterion $\partial_\ell(\kappa_{r\ell}) = 0 \iff w_r \in (F_\ell - 1) W_M$. -/
theorem derivSing_zero_iff_mem_frobImage {p n d : ℕ} {P : DerivedLocalPair p n d}
    (hP : IsRubinDeriv P) : P.derivSing = 0 ↔ P.baseRep ∈ frobImageSub P.split := by
  rw [derivSing_eq_zero_iff hP, baseFinClass, Submodule.Quotient.mk_eq_zero]
/-- Prime-power annihilation equivalence $p^k \partial_\ell(\kappa_{r\ell}) = 0 \iff
p^k \mathrm{loc}_\ell^f(\kappa_r) = 0$. -/
theorem pow_smul_derivSing_zero_iff {p n d : ℕ} {P : DerivedLocalPair p n d}
    (hP : IsRubinDeriv P) (k : ℕ) :
    (p : ZMod (p ^ n)) ^ k • P.derivSing = 0 ↔
      (p : ZMod (p ^ n)) ^ k • baseFinClass P = 0 := by
  rw [← mem_elemAnn_iff (ZMod (p ^ n)), elemAnn_derivSing_eq hP, mem_elemAnn_iff]
/-- Exact equality of additive orders $\mathrm{ord}(\partial_\ell(\kappa_{r\ell})) =
\mathrm{ord}(\mathrm{loc}_\ell^f(\kappa_r))$. -/
theorem addOrderOf_derivSing_eq {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    addOrderOf P.derivSing = addOrderOf (baseFinClass P) := by
  have hsub : addOrderOf P.derivSing = addOrderOf (derivSingClass hP) := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero (derivSingClass hP))
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact Subtype.ext (addOrderOf_nsmul_eq_zero P.derivSing)
  rw [hsub, derivSingClass_eq_finSingEquiv hP]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    apply (finSingEquiv hP.1).injective
    rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
/-- Prime-power torsion divisibility of the additive orders of $\partial_\ell(\kappa_{r\ell})$ and
$\mathrm{loc}_\ell^f(\kappa_r)$. -/
theorem addOrderOf_derivSing_dvd {p n d : ℕ} {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    addOrderOf P.derivSing ∣ p ^ n ∧ addOrderOf (baseFinClass P) ∣ p ^ n := by
  have hkill : (p ^ n) • baseFinClass P = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ZMod.natCast_self, zero_smul]
  have hdvd : addOrderOf (baseFinClass P) ∣ p ^ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  rw [addOrderOf_derivSing_eq hP]
  exact ⟨hdvd, hdvd⟩
/-- Prime-power divisibility equivalence between $\partial_\ell(\kappa_{r\ell}) \in H^1_s$ and
$\mathrm{loc}_\ell^f(\kappa_r) \in H^1_f$. -/
theorem exists_pow_div_derivSing_iff {p n d : ℕ} {P : DerivedLocalPair p n d}
    (hP : IsRubinDeriv P) (k : ℕ) :
    (∃ y ∈ singCohomSub P.split, (p : ZMod (p ^ n)) ^ k • y = P.derivSing) ↔
      (∃ q : (Fin (d + 2) → ZMod (p ^ n)) ⧸ frobImageSub P.split,
        (p : ZMod (p ^ n)) ^ k • q = baseFinClass P) := by
  constructor
  · rintro ⟨y, hy, hsmul⟩
    refine ⟨(finSingEquiv hP.1).symm ⟨y, hy⟩, ?_⟩
    apply (finSingEquiv hP.1).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, ← derivSingClass_eq_finSingEquiv hP]
    exact Subtype.ext hsmul
  · rintro ⟨q, hq⟩
    refine ⟨(finSingEquiv hP.1 q : Fin (d + 2) → ZMod (p ^ n)), (finSingEquiv hP.1 q).2, ?_⟩
    have himg : finSingEquiv hP.1 ((p : ZMod (p ^ n)) ^ k • q) = derivSingClass hP := by
      rw [hq, derivSingClass_eq_finSingEquiv hP]
    rw [map_smul] at himg
    exact congrArg Subtype.val himg
/-- Canonical tower reduction ring homomorphism $\mathbb{Z}/p^n\mathbb{Z} \twoheadrightarrow
\mathbb{Z}/p^k\mathbb{Z}$ ($k \le n$). -/
def towerCast {p k n : ℕ} (hkn : k ≤ n) : ZMod (p ^ n) →+* ZMod (p ^ k) :=
  ZMod.castHom (pow_dvd_pow p hkn) (ZMod (p ^ k))
/-- Coordinatewise tower reduction $(\mathbb{Z}/p^n\mathbb{Z})^{d+2} \to
(\mathbb{Z}/p^k\mathbb{Z})^{d+2}$ ($k \le n$). -/
def reduceVec {p k n d : ℕ} (hkn : k ≤ n)
    (w : Fin (d + 2) → ZMod (p ^ n)) : Fin (d + 2) → ZMod (p ^ k) := fun i ↦ towerCast hkn (w i)
/-- Tower reduction of a `KolyvaginFrobSplit` from level $p^n$ to level $p^k$ ($k \le n$). -/
def reduceSplit {p k n d : ℕ} (hkn : k ≤ n) (S : KolyvaginFrobSplit p n d) :
    KolyvaginFrobSplit p k d where
  frobMat := (towerCast hkn).mapMatrix S.frobMat
  basisMat := (towerCast hkn).mapMatrix S.basisMat
  auxPrime := S.auxPrime
  tameCond := S.tameCond
/-- Tower reduction of a `DerivedLocalPair` from level $p^n$ to level $p^k$ ($k \le n$). -/
def reducePair {p k n d : ℕ} (hkn : k ≤ n) (P : DerivedLocalPair p n d) :
    DerivedLocalPair p k d where
  split := reduceSplit hkn P.split
  baseRep := reduceVec hkn P.baseRep
  derivSing := reduceVec hkn P.derivSing
  radCond := P.radCond
private theorem mapMatrix_eigenProj {p k n d : ℕ} (hkn : k ≤ n)
    (S : KolyvaginFrobSplit p n d) :
    eigenProj (reduceSplit hkn S) = (towerCast hkn).mapMatrix (eigenProj S) := by
  have hstd : stdRankOne p k d = (towerCast hkn).mapMatrix (stdRankOne p n d) := by
    ext i j
    simp [stdRankOne_apply]
  rw [eigenProj, reduceSplit, ← RingHom.map_adjugate, hstd, ← map_mul, ← map_mul, eigenProj]
/-- Tower equivariance of the cofactor eigenvalue $u_\ell(\mathcal{S}_{n,k}) =
\pi_{n,k}(u_\ell(\mathcal{S}))$. -/
theorem cofactorUnit_reduceSplit {p k n d : ℕ} (hkn : k ≤ n) (S : KolyvaginFrobSplit p n d) :
    cofactorUnit (reduceSplit hkn S) = towerCast hkn (cofactorUnit S) := by
  have hsymm : augSymmDiff (reduceSplit hkn S) = (towerCast hkn).mapMatrix (augSymmDiff S) := by
    rw [augSymmDiff, mapMatrix_eigenProj hkn S, reduceSplit,
      ← map_one (towerCast hkn).mapMatrix, ← map_sub, ← map_add, augSymmDiff]
  rw [cofactorUnit, hsymm, ← RingHom.map_det, cofactorUnit]
/-- Tower equivariance of Rubin's cofactor operator along $\mathbb{Z}/p^n\mathbb{Z}
\twoheadrightarrow \mathbb{Z}/p^k\mathbb{Z}$. -/
theorem cofactorEndo_reduceVec {p k n d : ℕ} (hkn : k ≤ n) (S : KolyvaginFrobSplit p n d)
    (w : Fin (d + 2) → ZMod (p ^ n)) :
    cofactorEndo (reduceSplit hkn S) (reduceVec hkn w) =
      reduceVec hkn (cofactorEndo S w) := by
  have hmat : cofactorMat (reduceSplit hkn S) = (towerCast hkn).mapMatrix (cofactorMat S) := by
    rw [cofactorMat, reduceSplit, ← map_one (towerCast hkn).mapMatrix, ← map_sub,
      ← RingHom.map_adjugate, cofactorMat]
  ext i
  simp [cofactorEndo, Matrix.toLin'_apply, hmat, Matrix.mulVec, dotProduct, reduceVec]
/-- Tower persistence of `IsSimpleSplit` from level $p^n$ to level $p^k$ ($1 \le k \le n$). -/
theorem isSimpleSplit_reduceSplit {p k n d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {S : KolyvaginFrobSplit p n d} (hS : IsSimpleSplit S) : IsSimpleSplit (reduceSplit hkn S) := by
  have hb_det : (reduceSplit hkn S).basisMat.det = 1 := by
    rw [reduceSplit, ← RingHom.map_det, hS.2.1.1, map_one]
  have hf_unit : IsUnit (reduceSplit hkn S).frobMat.det := by
    rw [reduceSplit, ← RingHom.map_det]
    exact hS.2.2.1.map (towerCast hkn)
  have hproj : eigenProj (reduceSplit hkn S) = (towerCast hkn).mapMatrix (eigenProj S) :=
    mapMatrix_eigenProj hkn S
  have haug : augFrobDiff (reduceSplit hkn S) = (towerCast hkn).mapMatrix (augFrobDiff S) := by
    rw [augFrobDiff, hproj, reduceSplit, ← map_one (towerCast hkn).mapMatrix,
      ← map_sub, ← map_add, augFrobDiff]
  refine ⟨isKolyvaginPrime_of_le hk hkn hS.1, ⟨hb_det, ?_, ?_⟩, hf_unit, ?_⟩
  · rw [hproj, reduceSplit, ← map_mul, hS.2.1.2.1]
  · rw [hproj, reduceSplit, ← map_mul, hS.2.1.2.2]
  · rw [haug, ← RingHom.map_det]
    exact hS.2.2.2.map (towerCast hkn)
/-- Tower persistence of `IsRubinDeriv` from level $p^n$ to level $p^k$ ($1 \le k \le n$). -/
theorem isRubinDeriv_reducePair {p k n d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) : IsRubinDeriv (reducePair hkn P) := by
  refine ⟨isSimpleSplit_reduceSplit hk hkn hP.1, hP.2.1, hP.2.2.1, ?_⟩
  simp only [reducePair]
  rw [cofactorEndo_reduceVec hkn P.split P.baseRep, ← hP.2.2.2]
/-- Tower compatibility of $\phi_\ell^{\mathrm{fs}}$ on reduced derived pairs ($1 \le k \le n$). -/
theorem reducePair_derivSing_eq {p k n d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P : DerivedLocalPair p n d} (hP : IsRubinDeriv P) :
    (reducePair hkn P).derivSing =
      (finSingEquiv (isSimpleSplit_reduceSplit hk hkn hP.1)
        (baseFinClass (reducePair hkn P)) : Fin (d + 2) → ZMod (p ^ k)) :=
  congrArg Subtype.val (derivSingClass_eq_finSingEquiv (isRubinDeriv_reducePair hk hkn hP))

end PaperLib.NumberTheory.EulerSystems.FiniteSingSplit
