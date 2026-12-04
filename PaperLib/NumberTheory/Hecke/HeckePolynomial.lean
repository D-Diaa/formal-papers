/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Basic

import TauCeti.NumberTheory.HeckeRing.GL2.Degree
import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Presentation

/-!
# Tamagawa–Satake Local Hecke Polynomials for `GLₙ`

This module develops the Shimura–Tamagawa local Hecke polynomial `H_{n, p}(X)` over the integral
Hecke ring `IntegralHeckeRing n` and its `p`-local subring `pLocalSubring n p`, proves global
generation of `IntegralHeckeRing n` by the prime generators `heckeGen n p k` together with the
universal property of `pLocalSubring n p`, and establishes the linear factorization of
`heckePolynomialLocal n p` under integral Satake characters. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.HeckeRing.GLn.heckeFundamentalElem`,
  `PaperLib.HeckeRing.GLn.heckeFundamentalElemLocal`: the fundamental local elements
  `T_{n, p}^{(j)}` in `IntegralHeckeRing n` and `pLocalSubring n p`.
* `PaperLib.HeckeRing.GLn.heckePolynomial`, `PaperLib.HeckeRing.GLn.heckePolynomialLocal`: the
  Shimura–Tamagawa local Hecke polynomials `H_{n, p}(X)` in `(IntegralHeckeRing n)[X]` and
  `H_{n, p}^{loc}(X)` in `(pLocalSubring n p)[X]`.
* `PaperLib.HeckeRing.GLn.pLocalRingHomEquiv`: the universal bijection
  `(pLocalSubring n p →+* A) ≃ (Fin n → A)` for prime `p` and commutative ring `A`.
* `PaperLib.HeckeRing.GLn.satakeCoeff`, `PaperLib.HeckeRing.GLn.satakeRingHom`: weighted elementary
  symmetric Satake coefficients `c_j(γ)` and integral Satake characters
  `ω_γ : pLocalSubring n p →+* A`.

## Main results

* `PaperLib.HeckeRing.GLn.instNontrivialIntegralHeckeRing`,
  `PaperLib.HeckeRing.GLn.nontrivial_pLocalSubring`: nontriviality of `IntegralHeckeRing n` and
  `pLocalSubring n p` at every rank `n : ℕ`.
* `PaperLib.HeckeRing.GLn.degree_heckePolynomial`,
  `PaperLib.HeckeRing.GLn.natDegree_heckePolynomial`,
  `PaperLib.HeckeRing.GLn.degree_heckePolynomialLocal`,
  `PaperLib.HeckeRing.GLn.natDegree_heckePolynomialLocal`: exact degree `n` for `0 < p` and all
  `n : ℕ`.
* `PaperLib.HeckeRing.GLn.heckePolynomial_zero`, `PaperLib.HeckeRing.GLn.heckePolynomial_one`,
  `PaperLib.HeckeRing.GLn.heckePolynomial_two`,
  `PaperLib.HeckeRing.GLn.heckePolynomial_two_of_prime`: low-rank specializations at `n = 0, 1, 2`.
* `PaperLib.HeckeRing.GLn.eq_top_of_heckeGen_mem`,
  `PaperLib.HeckeRing.GLn.closure_heckeGen_prime_eq_top`: global generation of
  `IntegralHeckeRing n` as a ring by `{heckeGen n p k | p.Prime, k : Fin n}`.
* `PaperLib.HeckeRing.GLn.choose_two_le_sum_finset_nat`,
  `PaperLib.HeckeRing.GLn.choose_two_le_sum_fin`: the subset index-sum lower bound
  `S.card.choose 2 ≤ ∑ i ∈ S, (i : ℕ)`.
* `PaperLib.HeckeRing.GLn.map_satakeRingHom_heckePolynomialLocal`: linear factorization
  `(heckePolynomialLocal n p).map (satakeRingHom hp γ) = ∏ i : Fin n, (1 - C (p ^ i * γ i) * X)`.
* `PaperLib.HeckeRing.GLn.satakeRingHom_two_ones_eq_deg`,
  `PaperLib.HeckeRing.GLn.map_deg_heckePolynomial_two_factored`,
  `PaperLib.HeckeRing.GLn.map_deg_heckePolynomial_two`: identification of `ω_{(1, 1)}` with
  `deg|_{R_{2, p}}` and evaluation of `deg_*(H_{2, p}(X)) = (1 - X)(1 - p X)`.

## References

* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Iwanami Shoten Publishers /
  Princeton University Press, Chapter 3 (§§3.2–3.3, Theorems 3.20–3.21 and 3.24), MR314766.

## Tags

hecke ring, hecke polynomial, satake parameters, tamagawa polynomial, modular forms
-/

public section

open Finset Polynomial HeckeRing HeckeRing.GLn

namespace PaperLib.HeckeRing.GLn

/-! ### Nontriviality of `IntegralHeckeRing n` and `pLocalSubring n p` -/

/-- The integral Hecke ring `IntegralHeckeRing n` is nontrivial at every rank `n : ℕ` (including
`n = 0`), since the degree homomorphism maps it to `ℤ`. -/
scoped instance instNontrivialIntegralHeckeRing (n : ℕ) : Nontrivial (IntegralHeckeRing n) :=
  (LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ).domain_nontrivial

/-- The `p`-local Hecke subring `pLocalSubring n p` is nontrivial for all `n, p : ℕ`. -/
theorem nontrivial_pLocalSubring (n p : ℕ) : Nontrivial (pLocalSubring n p) :=
  inferInstance

/-! ### Fundamental local elements and the Shimura–Tamagawa Hecke polynomial -/

/-- The $j$-th fundamental local element $T_{n, p}^{(j)} \in \mathcal{H}_n$: equal to $1$ at
$j = 0$, to the fundamental generator $G_{n, p, j - 1}$ for $1 \le j \le n$, and to $0$ for
$j > n$. -/
noncomputable def heckeFundamentalElem (n p j : ℕ) : IntegralHeckeRing n :=
  match j with
  | 0 => 1
  | k + 1 => if hk : k < n then heckeGen n p ⟨k, hk⟩ else 0

/-- Piecewise characterization of `heckeFundamentalElem` for all $n, p, j \in \mathbb{N}$. -/
theorem heckeFundamentalElem_def (n p j : ℕ) :
    heckeFundamentalElem n p j =
      if hj0 : j = 0 then 1
      else if hjn : j ≤ n then
        heckeGen n p ⟨j - 1, Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero hj0) hjn⟩
      else 0 := by
  cases j with
  | zero => rfl
  | succ k =>
    change (if hk : k < n then heckeGen n p ⟨k, hk⟩ else 0) = _
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl

/-- The `0`-th fundamental local element $T_{n, p}^{(0)}$ equals $1$. -/
@[simp, grind =]
theorem heckeFundamentalElem_zero (n p : ℕ) : heckeFundamentalElem n p 0 = 1 :=
  (rfl)

/-- Recurrence formula for `heckeFundamentalElem` at successor index $j + 1$. -/
theorem heckeFundamentalElem_succ (n p j : ℕ) :
    heckeFundamentalElem n p (j + 1) = if hj : j < n then heckeGen n p ⟨j, hj⟩ else 0 :=
  (rfl)

/-- For $j < n$, the $(j + 1)$-th fundamental local element $T_{n, p}^{(j + 1)}$ is the
generator $G_{n, p, j}$. -/
theorem heckeFundamentalElem_succ_of_lt {n p j : ℕ} (hj : j < n) :
    heckeFundamentalElem n p (j + 1) = heckeGen n p ⟨j, hj⟩ := by
  simp [heckeFundamentalElem_succ, hj]

/-- For $j > n$, the fundamental local element $T_{n, p}^{(j)}$ vanishes. -/
@[simp, grind =]
theorem heckeFundamentalElem_of_gt {n p j : ℕ} (hj : n < j) :
    heckeFundamentalElem n p j = 0 := by
  rcases j with _ | k
  · omega
  · have hkn : ¬ k < n := by omega
    simp [heckeFundamentalElem_succ, hkn]

/-- For $n \ge 1$, the top fundamental element $T_{n, p}^{(n)}$ is $G_{n, p, n - 1}$. -/
theorem heckeFundamentalElem_self_eq_heckeGen {n : ℕ} (hn : 0 < n) (p : ℕ) :
    heckeFundamentalElem n p n = heckeGen n p ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact heckeFundamentalElem_succ_of_lt (Nat.lt_succ_self k)

/-- For $n \ge 1$, the top fundamental element $T_{n, p}^{(n)}$ equals the scalar diagonal element
$T(p, \dots, p)$. -/
theorem heckeFundamentalElem_self {n : ℕ} (hn : 0 < n) (p : ℕ) :
    heckeFundamentalElem n p n = diagElem (fun _ : Fin n ↦ p) := by
  rw [heckeFundamentalElem_self_eq_heckeGen hn p, heckeGen_def]
  refine congrArg diagElem (funext fun i ↦ ?_)
  simp [heckeGenDiag_apply]

/-- At rank `2` and `p = 2`, `heckeFundamentalElem 2 2` takes both nonzero and zero values across
`j : ℕ`. -/
theorem exists_heckeFundamentalElem_ne_zero_and_eq_zero :
    (∃ j : ℕ, heckeFundamentalElem 2 2 j ≠ 0) ∧
      (∃ j : ℕ, heckeFundamentalElem 2 2 j = 0) :=
  ⟨⟨0, by simp⟩, ⟨3, by simp⟩⟩

/-- Every fundamental local element $T_{n, p}^{(j)}$ belongs to the $p$-local subring $R_{n, p}$. -/
theorem heckeFundamentalElem_mem_pLocalSubring (n p j : ℕ) :
    heckeFundamentalElem n p j ∈ pLocalSubring n p := by
  cases j with
  | zero => exact (pLocalSubring n p).one_mem
  | succ k =>
    rw [heckeFundamentalElem_succ]
    split_ifs with hk
    · exact heckeGen_mem_pLocalSubring n p ⟨k, hk⟩
    · exact (pLocalSubring n p).zero_mem

/-- The $j$-th fundamental local element viewed as an element of $R_{n, p}$. -/
noncomputable def heckeFundamentalElemLocal (n p j : ℕ) : pLocalSubring n p :=
  ⟨heckeFundamentalElem n p j, heckeFundamentalElem_mem_pLocalSubring n p j⟩

/-- Defining equation for `heckeFundamentalElemLocal` as a subtype element of `pLocalSubring`. -/
theorem heckeFundamentalElemLocal_def (n p j : ℕ) :
    heckeFundamentalElemLocal n p j =
      ⟨heckeFundamentalElem n p j, heckeFundamentalElem_mem_pLocalSubring n p j⟩ :=
  (rfl)

/-- Coercing `heckeFundamentalElemLocal n p j` to $\mathcal{H}_n$ recovers
`heckeFundamentalElem n p j`. -/
@[simp, grind =]
theorem coe_heckeFundamentalElemLocal (n p j : ℕ) :
    (heckeFundamentalElemLocal n p j : IntegralHeckeRing n) = heckeFundamentalElem n p j :=
  (rfl)

/-- The `0`-th local fundamental element in $R_{n, p}$ equals $1$. -/
@[simp, grind =]
theorem heckeFundamentalElemLocal_zero (n p : ℕ) : heckeFundamentalElemLocal n p 0 = 1 :=
  Subtype.ext (heckeFundamentalElem_zero n p)

/-- For $j < n$, the $(j + 1)$-th local fundamental element in $R_{n, p}$ is the generator
$G_{n, p, j}$ viewed in $R_{n, p}$. -/
theorem heckeFundamentalElemLocal_succ_of_lt {n p j : ℕ} (hj : j < n) :
    heckeFundamentalElemLocal n p (j + 1) =
      ⟨heckeGen n p ⟨j, hj⟩, heckeGen_mem_pLocalSubring n p ⟨j, hj⟩⟩ :=
  Subtype.ext (heckeFundamentalElem_succ_of_lt hj)

/-- For $j > n$, the local fundamental element in $R_{n, p}$ vanishes. -/
@[simp, grind =]
theorem heckeFundamentalElemLocal_of_gt {n p j : ℕ} (hj : n < j) :
    heckeFundamentalElemLocal n p j = 0 :=
  Subtype.ext (heckeFundamentalElem_of_gt hj)

/-- The Shimura–Tamagawa local Hecke polynomial
$H_{n, p}(X) = \sum_{j=0}^{n} (-1)^j p^{\binom{j}{2}} T_{n, p}^{(j)} X^j \in \mathcal{H}_n[X]$. -/
noncomputable def heckePolynomial (n p : ℕ) : Polynomial (IntegralHeckeRing n) :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial j (((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElem n p j)

/-- Defining monomial-sum expansion of `heckePolynomial`. -/
theorem heckePolynomial_def (n p : ℕ) :
    heckePolynomial n p =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.monomial j
          (((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElem n p j) :=
  (rfl)

/-- The local Hecke polynomial $H_{n, p}^{\mathrm{loc}}(X) \in R_{n, p}[X]$ with coefficients in the
$p$-local subring $R_{n, p}$. -/
noncomputable def heckePolynomialLocal (n p : ℕ) : Polynomial (pLocalSubring n p) :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial j
      (((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElemLocal n p j)

/-- Defining monomial-sum expansion of `heckePolynomialLocal`. -/
theorem heckePolynomialLocal_def (n p : ℕ) :
    heckePolynomialLocal n p =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.monomial j
          (((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElemLocal n p j) :=
  (rfl)

/-! ### Coefficients, exact degree, and low-rank specializations -/

private lemma coeff_sum_range_monomial {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R)
    (hf : ∀ j, n < j → f j = 0) (j : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i)).coeff j = f j := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j (fun _ _ h ↦ Polynomial.coeff_monomial_of_ne _ h.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h),
      Polynomial.coeff_monomial_same]
  · rw [Finset.sum_eq_zero, hf j (Nat.lt_of_not_ge hj)]
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact Polynomial.coeff_monomial_of_ne _ (by omega)

/-- For every $j \in \mathbb{N}$, the $X^j$-coefficient of $H_{n, p}(X)$ equals
$(-1)^j p^{\binom{j}{2}} T_{n, p}^{(j)}$. -/
@[simp, grind =]
theorem coeff_heckePolynomial (n p j : ℕ) :
    (heckePolynomial n p).coeff j =
      ((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElem n p j :=
  coeff_sum_range_monomial n _ (fun _ hk ↦ by rw [heckeFundamentalElem_of_gt hk, smul_zero]) j

/-- For every $j \in \mathbb{N}$, the $X^j$-coefficient of $H_{n, p}^{\mathrm{loc}}(X)$ in
$R_{n, p}$ equals $(-1)^j p^{\binom{j}{2}} T_{n, p}^{(j)}$. -/
@[simp, grind =]
theorem coeff_heckePolynomialLocal (n p j : ℕ) :
    (heckePolynomialLocal n p).coeff j =
      ((-1 : ℤ) ^ j * (p : ℤ) ^ j.choose 2) • heckeFundamentalElemLocal n p j :=
  coeff_sum_range_monomial n _
    (fun _ hk ↦ by rw [heckeFundamentalElemLocal_of_gt hk, smul_zero]) j

/-- Pushing $H_{n, p}^{\mathrm{loc}}(X)$ forward along $R_{n, p} \hookrightarrow \mathcal{H}_n$
recovers $H_{n, p}(X)$. -/
@[simp]
theorem map_subtype_heckePolynomialLocal (n p : ℕ) :
    (heckePolynomialLocal n p).map (pLocalSubring n p).subtype = heckePolynomial n p := by
  ext j
  simp

/-- The constant coefficient of $H_{n, p}(X)$ is $1$. -/
theorem coeff_zero_heckePolynomial (n p : ℕ) : (heckePolynomial n p).coeff 0 = 1 := by
  simp

/-- For $n \ge 1$, the $X^1$-coefficient of $H_{n, p}(X)$ is $-G_{n, p, 0}$. -/
theorem coeff_one_heckePolynomial {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (heckePolynomial n p).coeff 1 = -heckeGen n p ⟨0, hn⟩ := by
  rw [coeff_heckePolynomial, heckeFundamentalElem_succ_of_lt hn]
  simp

/-- For $n \ge 1$, the $X^n$-coefficient of $H_{n, p}(X)$ in terms of $G_{n, p, n - 1}$. -/
theorem coeff_self_heckePolynomial_eq_heckeGen {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (heckePolynomial n p).coeff n =
      ((-1 : ℤ) ^ n * (p : ℤ) ^ n.choose 2) •
        heckeGen n p ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ := by
  rw [coeff_heckePolynomial, heckeFundamentalElem_self_eq_heckeGen hn p]

/-- For $n \ge 1$, the $X^n$-coefficient of $H_{n, p}(X)$ is
$(-1)^n p^{\binom{n}{2}} T(p, \dots, p)$. -/
theorem coeff_self_heckePolynomial {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (heckePolynomial n p).coeff n =
      ((-1 : ℤ) ^ n * (p : ℤ) ^ n.choose 2) • diagElem (fun _ : Fin n ↦ p) := by
  rw [coeff_heckePolynomial, heckeFundamentalElem_self hn p]

private lemma coeff_self_heckePolynomial_ne_zero (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomial n p).coeff n ≠ 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [coeff_zero_heckePolynomial]
    exact one_ne_zero
  · rw [coeff_self_heckePolynomial hn p]
    intro h0
    classical
    have hsmul : ∀ (c : ℤ) (f : IntegralHeckeRing n) D, (c • f) D = c * f D :=
      fun c f D ↦ HeckeCosetModule.smul_apply c f D
    have hval := congrArg (fun f : IntegralHeckeRing n ↦ f (diagCoset (fun _ : Fin n ↦ p))) h0
    rw [hsmul, diagElem_def, HeckeCosetModule.single_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
      HeckeCosetModule.zero_apply] at hval
    have hne : (-1 : ℤ) ^ n * (p : ℤ) ^ n.choose 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (by norm_num))
        (pow_ne_zero (n.choose 2) (Nat.cast_ne_zero.mpr hp.ne'))
    exact hne hval

private lemma coeff_self_heckePolynomialLocal_ne_zero (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomialLocal n p).coeff n ≠ 0 := by
  intro h0
  apply coeff_self_heckePolynomial_ne_zero n hp
  have h1 := congrArg Subtype.val h0
  simpa [SetLike.val_smul] using h1

/-- Whenever $p \ge 1$, the polynomial $H_{n, p}(X)$ is nonzero for every $n \in \mathbb{N}$. -/
theorem heckePolynomial_ne_zero (n : ℕ) {p : ℕ} (hp : 0 < p) :
    heckePolynomial n p ≠ 0 := by
  intro h0
  exact coeff_self_heckePolynomial_ne_zero n hp (by simp [h0])

/-- Whenever $p \ge 1$, the local polynomial $H_{n, p}^{\mathrm{loc}}(X)$ is nonzero for every
$n \in \mathbb{N}$. -/
theorem heckePolynomialLocal_ne_zero (n : ℕ) {p : ℕ} (hp : 0 < p) :
    heckePolynomialLocal n p ≠ 0 := by
  intro h0
  exact coeff_self_heckePolynomialLocal_ne_zero n hp (by simp [h0])

private lemma degree_sum_range_monomial_le {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (f j)).degree ≤ (n : WithBot ℕ) :=
  (Polynomial.degree_sum_le _ _).trans <| Finset.sup_le fun j hj ↦
    (Polynomial.degree_monomial_le j _).trans
      (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Whenever $p \ge 1$, $H_{n, p}(X)$ has exact degree $n$ in $\mathrm{WithBot}(\mathbb{N})$ for
every $n \in \mathbb{N}$. -/
theorem degree_heckePolynomial (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomial n p).degree = (n : WithBot ℕ) :=
  le_antisymm (degree_sum_range_monomial_le n _)
    (Polynomial.le_degree_of_ne_zero (coeff_self_heckePolynomial_ne_zero n hp))

/-- Whenever $p \ge 1$, $H_{n, p}(X)$ has natural-number degree $n$ for every $n \in \mathbb{N}$. -/
theorem natDegree_heckePolynomial (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomial n p).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_heckePolynomial n hp)

/-- Whenever $p \ge 1$, $H_{n, p}^{\mathrm{loc}}(X)$ has exact degree $n$ in
$\mathrm{WithBot}(\mathbb{N})$ for every $n \in \mathbb{N}$. -/
theorem degree_heckePolynomialLocal (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomialLocal n p).degree = (n : WithBot ℕ) :=
  le_antisymm (degree_sum_range_monomial_le n _)
    (Polynomial.le_degree_of_ne_zero (coeff_self_heckePolynomialLocal_ne_zero n hp))

/-- Whenever $p \ge 1$, $H_{n, p}^{\mathrm{loc}}(X)$ has natural-number degree $n$ for every
$n \in \mathbb{N}$. -/
theorem natDegree_heckePolynomialLocal (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (heckePolynomialLocal n p).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_heckePolynomialLocal n hp)

/-- At rank $0$, $H_{0, p}(X) = 1$. -/
@[simp]
theorem heckePolynomial_zero (p : ℕ) : heckePolynomial 0 p = 1 := by
  rw [heckePolynomial_def, Finset.range_one, Finset.sum_singleton]
  simp

/-- At rank $1$, $H_{1, p}(X) = 1 - G_{1, p, 0} X$. -/
theorem heckePolynomial_one_eq_heckeGen (p : ℕ) :
    heckePolynomial 1 p = 1 - Polynomial.C (heckeGen 1 p 0) * Polynomial.X := by
  rw [heckePolynomial_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  rw [heckeFundamentalElem_zero, heckeFundamentalElem_succ_of_lt Nat.one_pos]
  simp [Polynomial.C_mul_X_eq_monomial, sub_eq_add_neg]

/-- At rank $1$, $H_{1, p}(X) = 1 - T(p) X$. -/
theorem heckePolynomial_one (p : ℕ) :
    heckePolynomial 1 p = 1 - Polynomial.C (diagElem (fun _ : Fin 1 ↦ p)) * Polynomial.X := by
  rw [heckePolynomial_one_eq_heckeGen, heckeGen_def]
  refine congrArg (fun x ↦ 1 - Polynomial.C x * Polynomial.X)
    (congrArg diagElem (funext fun i ↦ ?_))
  simp [heckeGenDiag_apply]

/-- At rank $2$ and $p \ge 1$, $H_{2, p}(X) = 1 - T(1, p) X + p T(p, p) X^2$. -/
theorem heckePolynomial_two {p : ℕ} (hp : 0 < p) :
    heckePolynomial 2 p =
      1 - Polynomial.C (HeckeRing.GL2.heckeTDiag 1 p) * Polynomial.X +
        Polynomial.C ((p : ℤ) • HeckeRing.GL2.heckeTScalar p) * Polynomial.X ^ 2 := by
  rw [heckePolynomial_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have h1 : heckeFundamentalElem 2 p 1 = HeckeRing.GL2.heckeTDiag 1 p := by
    rw [heckeFundamentalElem_succ_of_lt (by omega : 0 < 2)]
    exact heckeGen_zero_eq_heckeTDiag p hp
  have h2 : heckeFundamentalElem 2 p 2 = HeckeRing.GL2.heckeTScalar p := by
    rw [heckeFundamentalElem_succ_of_lt (by omega : 1 < 2)]
    exact heckeGen_one_eq_heckeTScalar p hp
  have hc0 : ((-1 : ℤ) ^ 0 * (p : ℤ) ^ Nat.choose 0 2) = 1 := by
    change 1 * (p : ℤ) ^ 0 = 1; simp
  have hc1 : ((-1 : ℤ) ^ 1 * (p : ℤ) ^ Nat.choose 1 2) = -1 := by
    change (-1 : ℤ) * (p : ℤ) ^ 0 = -1; simp
  have hc2 : ((-1 : ℤ) ^ 2 * (p : ℤ) ^ Nat.choose 2 2) = (p : ℤ) := by
    change 1 * (p : ℤ) ^ 1 = (p : ℤ); simp
  rw [heckeFundamentalElem_zero, h1, h2, hc0, hc1, hc2, one_smul, neg_one_smul,
    Polynomial.monomial_zero_left, map_one, ← Polynomial.C_mul_X_eq_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_neg,
    neg_mul (Polynomial.C (HeckeRing.GL2.heckeTDiag 1 p)) Polynomial.X]
  abel

/-- At rank $2$ and prime $p$, $H_{2, p}(X) = 1 - T(p) X + p T(p, p) X^2$. -/
theorem heckePolynomial_two_of_prime {p : ℕ} (hp : p.Prime) :
    heckePolynomial 2 p =
      1 - Polynomial.C (HeckeRing.GL2.heckeT p) * Polynomial.X +
        Polynomial.C ((p : ℤ) • HeckeRing.GL2.heckeTScalar p) * Polynomial.X ^ 2 := by
  rw [heckePolynomial_two hp.pos, HeckeRing.GL2.heckeT_prime p hp]

/-! ### Global prime generation of $\mathcal{H}_n$ and universal property of $R_{n, p}$ -/

/-- Every subring of $\mathcal{H}_n$ containing $G_{n, p, k}$ for every prime $p$ and every
$0 \le k < n$ equals $\mathcal{H}_n$. -/
theorem eq_top_of_heckeGen_mem {n : ℕ} (S : Subring (IntegralHeckeRing n))
    (hS : ∀ p : ℕ, p.Prime → ∀ k : Fin n, heckeGen n p k ∈ S) : S = ⊤ := by
  -- Step 1: Every `p`-local subring `pLocalSubring n p` lies in `S`.
  have hpLocal : ∀ p : ℕ, p.Prime → pLocalSubring n p ≤ S := by
    intro p hp
    rw [← range_evalHom n hp]
    rintro _ ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C a => rw [evalHom_C]; exact intCast_mem S a
    | add q r hq hr => rw [map_add]; exact S.add_mem hq hr
    | mul_X q k hq => rw [map_mul, evalHom_X]; exact S.mul_mem hq (hS p hp k)
  -- Step 2: Every canonical diagonal element `diagElem a` lies in `S` by strong induction on `∏ a`.
  have hdiag : ∀ (m : ℕ) (a : Fin n → ℕ),
      (∀ i, 0 < a i) → IsDvdChain a → ∏ i, a i = m → diagElem a ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a ha hchain hm
      by_cases hm1 : m ≤ 1
      · have hprod1 : ∏ i, a i = 1 := by
          have hge : 1 ≤ ∏ i, a i := Finset.one_le_prod fun i _ ↦ ha i
          omega
        have ha1 : a = fun _ : Fin n ↦ 1 := funext fun i ↦
          Nat.eq_one_of_dvd_one (hprod1 ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i))
        rw [ha1, diagElem_one]
        exact S.one_mem
      · set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hdvd : p ∣ m := Nat.minFac_dvd m
        have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ (ha i).ne'
        rw [diagElem_eq_primePowDiag_mul_diagOrdCompl n a ha_ne p]
        refine S.mul_mem ?_ ?_
        · exact hpLocal p hp (diagElem_primePowDiag_mem_pLocalSubring n p _
            (diagFactorizationAt_monotone n a ha_ne hchain p))
        · set A := ∏ i, primePowDiag n p (diagFactorizationAt n p a) i
          set B := ∏ i, diagOrdCompl n p a i
          have hAB : A * B = m := by
            rw [← Finset.prod_mul_distrib]
            exact (congrArg (fun v : Fin n → ℕ ↦ ∏ i, v i)
              (primePowDiag_mul_diagOrdCompl n p a)).trans hm
          have hcop : p.Coprime B :=
            Nat.Coprime.prod_right fun i _ ↦ by
              rw [diagOrdCompl_apply]
              exact Nat.coprime_ordCompl hp (ha_ne i)
          have hpA : p ∣ A := hcop.dvd_of_dvd_mul_right (hAB.symm ▸ hdvd)
          have hApos : 0 < A := Finset.prod_pos fun i _ ↦ primePowDiag_pos n p hp.pos _ i
          have hBpos : 0 < B := Finset.prod_pos fun i _ ↦ diagOrdCompl_pos n p a ha_ne i
          have h1A : 1 < A := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hApos hpA)
          have hBm : B < m := by
            simpa [one_mul, hAB] using Nat.mul_lt_mul_of_pos_right h1A hBpos
          exact ih B hBm (diagOrdCompl n p a) (diagOrdCompl_pos n p a ha_ne)
            (isDvdChain_diagOrdCompl n p a hchain) rfl
  -- Step 3: Expand an arbitrary Hecke element in the double-coset basis.
  rw [eq_top_iff]
  intro f _
  rw [HeckeCosetModule.eq_sum_smul_single f]
  refine S.sum_mem fun D _ ↦ S.zsmul_mem ?_ _
  obtain ⟨a, hpos, hchain, rfl⟩ := exists_diagonal_representative D
  rw [← diagElem_def]
  exact hdiag (∏ i, a i) a hpos hchain rfl

/-- The integral Hecke ring $\mathcal{H}_n$ is generated as a ring by the prime local generators
$\{G_{n, p, k} \mid p \text{ prime},\; 0 \le k < n\}$. -/
theorem closure_heckeGen_prime_eq_top (n : ℕ) :
    Subring.closure
      {f : IntegralHeckeRing n | ∃ (p : ℕ) (_ : p.Prime) (k : Fin n), f = heckeGen n p k} = ⊤ :=
  eq_top_of_heckeGen_mem _ fun p hp k ↦ Subring.subset_closure ⟨p, hp, k, rfl⟩

/-- Universal property of $R_{n, p}$: for prime $p$ and any commutative ring $A$, restriction to
$(G_{n, p, 0}, \dots, G_{n, p, n - 1})$ is a bijection
$\mathrm{Hom}_{\mathrm{Ring}}(R_{n, p}, A) \simeq A^n$. -/
noncomputable def pLocalRingHomEquiv (n : ℕ) {p : ℕ} (hp : p.Prime) (A : Type*) [CommRing A] :
    (pLocalSubring n p →+* A) ≃ (Fin n → A) where
  toFun χ k := χ ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩
  invFun v := (MvPolynomial.eval₂Hom (Int.castRingHom A) v).comp
    (polynomialRingEquiv n hp).symm.toRingHom
  left_inv χ := by
    apply RingHom.ext
    intro x
    obtain ⟨P, rfl⟩ := (polynomialRingEquiv n hp).surjective x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, eq_intCast]
      have hc : polynomialRingEquiv n hp (MvPolynomial.C a) = (a : pLocalSubring n p) := by
        apply Subtype.ext
        rw [polynomialRingEquiv_apply, evalHomLocal_coe, evalHom_C, Subring.coe_intCast]
      rw [hc, map_intCast]
    | add q r hq hr => simp only [map_add, hq, hr]
    | mul_X q k hq =>
      simp only [map_mul, hq, polynomialRingEquiv_apply, evalHomLocal_X,
        MvPolynomial.eval₂Hom_X']
  right_inv v := by
    funext k
    have hx : (polynomialRingEquiv n hp).symm
        ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ = MvPolynomial.X k := by
      apply (polynomialRingEquiv n hp).injective
      rw [RingEquiv.apply_symm_apply, polynomialRingEquiv_apply, evalHomLocal_X]
    simp [hx]

/-- Applying `pLocalRingHomEquiv n hp A` to a ring homomorphism $\chi : R_{n, p} \to A$ evaluates
$\chi$ at the generator $G_{n, p, k}$. -/
@[simp, grind =]
theorem pLocalRingHomEquiv_apply (n : ℕ) {p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    (χ : pLocalSubring n p →+* A) (k : Fin n) :
    pLocalRingHomEquiv n hp A χ k = χ ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ :=
  (rfl)

/-- The ring homomorphism `(pLocalRingHomEquiv n hp A).symm v` sends the generator $G_{n, p, k}$ to
`v k`. -/
@[simp, grind =]
theorem pLocalRingHomEquiv_symm_apply_heckeGen (n : ℕ) {p : ℕ} (hp : p.Prime) {A : Type*}
    [CommRing A] (v : Fin n → A) (k : Fin n) :
    (pLocalRingHomEquiv n hp A).symm v ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ =
      v k :=
  congrFun ((pLocalRingHomEquiv n hp A).apply_symm_apply v) k

/-- Ring homomorphisms out of $R_{n, p}$ (for $p$ prime) into a commutative ring $A$ are uniquely
determined by their values on the generators $G_{n, p, k}$. -/
theorem pLocalSubring_ringHom_ext {n p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    {χ₁ χ₂ : pLocalSubring n p →+* A}
    (h : ∀ k : Fin n,
      χ₁ ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ =
        χ₂ ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩) :
    χ₁ = χ₂ :=
  (pLocalRingHomEquiv n hp A).injective (funext h)

/-! ### Integral Satake characters and linear factorization of $H_{n, p}^{\mathrm{loc}}(X)$ -/

/-- For every finite subset $T \subseteq \mathbb{N}$, $\binom{|T|}{2} \le \sum_{x \in T} x$. -/
theorem choose_two_le_sum_finset_nat (T : Finset ℕ) :
    T.card.choose 2 ≤ ∑ x ∈ T, x := by
  suffices ∀ m : ℕ, T.card = m → m.choose 2 ≤ ∑ x ∈ T, x from this T.card rfl
  intro m
  induction m generalizing T with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    set z := T.max' hTne
    have hz : z ∈ T := Finset.max'_mem T hTne
    set T' := T.erase z
    have hcard' : T'.card = m := by
      rw [Finset.card_erase_of_mem hz, hm]
      rfl
    have hsub : T ⊆ Finset.range (z + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
    have hmz : m ≤ z := by
      have hle := Finset.card_le_card hsub
      rw [hm, Finset.card_range] at hle
      omega
    have hih := ih T' hcard'
    have hsum : ∑ x ∈ T, x = (∑ x ∈ T', x) + z := (Finset.sum_erase_add T id hz).symm
    have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

/-- For every finite subset $S \subseteq \{0, \dots, n - 1\}$,
$\binom{|S|}{2} \le \sum_{i \in S} i$. -/
theorem choose_two_le_sum_fin (n : ℕ) (S : Finset (Fin n)) :
    S.card.choose 2 ≤ ∑ i ∈ S, (i : ℕ) := by
  simpa [Finset.card_map, Finset.sum_map] using
    choose_two_le_sum_finset_nat (S.map ⟨Fin.val, Fin.val_injective⟩)

/-- The $j$-th weighted elementary symmetric coefficient
$c_j(\gamma) = \sum_{|S| = j} p^{(\sum_{i \in S} i) - \binom{j}{2}} \prod_{i \in S} \gamma_i$
associated to Satake parameters $\gamma \in A^n$. -/
def satakeCoeff {n : ℕ} {A : Type*} [CommRing A] (p : ℕ) (γ : Fin n → A) (j : ℕ) : A :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    (p : A) ^ ((∑ i ∈ S, (i : ℕ)) - j.choose 2) * ∏ i ∈ S, γ i

/-- Defining subset-sum formula for `satakeCoeff`. -/
theorem satakeCoeff_def {n : ℕ} {A : Type*} [CommRing A] (p : ℕ) (γ : Fin n → A) (j : ℕ) :
    satakeCoeff p γ j =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (p : A) ^ ((∑ i ∈ S, (i : ℕ)) - j.choose 2) * ∏ i ∈ S, γ i :=
  (rfl)

/-- The `0`-th Satake coefficient $c_0(\gamma)$ equals $1$. -/
@[simp, grind =]
theorem satakeCoeff_zero {n : ℕ} {A : Type*} [CommRing A] (p : ℕ) (γ : Fin n → A) :
    satakeCoeff p γ 0 = 1 := by
  simp [satakeCoeff_def]

/-- For $j > n$, the $j$-th Satake coefficient $c_j(\gamma)$ vanishes. -/
@[simp, grind =]
theorem satakeCoeff_of_gt {n : ℕ} {A : Type*} [CommRing A] (p : ℕ) (γ : Fin n → A) {j : ℕ}
    (hj : n < j) : satakeCoeff p γ j = 0 := by
  rw [satakeCoeff_def, Finset.powersetCard_eq_empty.mpr (by simp [hj]), Finset.sum_empty]

/-- The integral Satake ring homomorphism $\omega_\gamma : R_{n, p} \to A$ (for prime $p$ and
commutative ring $A$) sending $G_{n, p, k} \mapsto c_{k + 1}(\gamma)$. -/
noncomputable def satakeRingHom {n p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    (γ : Fin n → A) : pLocalSubring n p →+* A :=
  (pLocalRingHomEquiv n hp A).symm (fun k ↦ satakeCoeff p γ ((k : ℕ) + 1))

/-- Defining equation for `satakeRingHom` via `pLocalRingHomEquiv`. -/
theorem satakeRingHom_def {n p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A] (γ : Fin n → A) :
    satakeRingHom hp γ =
      (pLocalRingHomEquiv n hp A).symm (fun k ↦ satakeCoeff p γ ((k : ℕ) + 1)) :=
  (rfl)

/-- Evaluating `satakeRingHom hp γ` on the generator $G_{n, p, k}$ yields $c_{k + 1}(\gamma)$. -/
@[simp, grind =]
theorem satakeRingHom_heckeGen {n p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    (γ : Fin n → A) (k : Fin n) :
    satakeRingHom hp γ ⟨heckeGen n p k, heckeGen_mem_pLocalSubring n p k⟩ =
      satakeCoeff p γ ((k : ℕ) + 1) := by
  rw [satakeRingHom_def, pLocalRingHomEquiv_symm_apply_heckeGen]

/-- Evaluating `satakeRingHom hp γ` on the $j$-th local fundamental element $T_{n, p}^{(j)}$ yields
$c_j(\gamma)$ for every $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem satakeRingHom_heckeFundamentalElemLocal {n p : ℕ} (hp : p.Prime) {A : Type*}
    [CommRing A] (γ : Fin n → A) (j : ℕ) :
    satakeRingHom hp γ (heckeFundamentalElemLocal n p j) = satakeCoeff p γ j := by
  cases j with
  | zero => simp
  | succ k =>
    by_cases hk : k < n
    · rw [heckeFundamentalElemLocal_succ_of_lt hk, satakeRingHom_heckeGen]
    · rw [heckeFundamentalElemLocal_of_gt (by omega), map_zero, satakeCoeff_of_gt p γ (by omega)]

/-- Linear factorization of the local Hecke polynomial under any integral Satake character:
$(\omega_\gamma)_*(H_{n, p}^{\mathrm{loc}}(X)) = \prod_{i=0}^{n-1} (1 - p^i \gamma_i X)$ in
$A[X]$. -/
theorem map_satakeRingHom_heckePolynomialLocal {n p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    (γ : Fin n → A) :
    (heckePolynomialLocal n p).map (satakeRingHom hp γ) =
      ∏ i : Fin n, (1 - Polynomial.C ((p : A) ^ (i : ℕ) * γ i) * Polynomial.X) := by
  -- Step 1: Express each subset product from expanding the RHS as a single monomial.
  have hterm : ∀ S : Finset (Fin n),
      ∏ i ∈ S, -(Polynomial.C ((p : A) ^ (i : ℕ) * γ i) * Polynomial.X) =
        Polynomial.monomial S.card
          ((-1 : A) ^ S.card * ((p : A) ^ (∑ i ∈ S, (i : ℕ)) * ∏ i ∈ S, γ i)) := by
    intro S
    rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod Polynomial.C,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hneg : (-1 : A[X]) ^ S.card = Polynomial.C ((-1 : A) ^ S.card) := by simp
    rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  -- Step 2: Expand the RHS product over subsets and group by subset cardinality `j`.
  have hrhs :
      ∏ i : Fin n, (1 - Polynomial.C ((p : A) ^ (i : ℕ) * γ i) * Polynomial.X) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.monomial j
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
              (-1 : A) ^ j * ((p : A) ^ (∑ i ∈ S, (i : ℕ)) * ∏ i ∈ S, γ i)) := by
    simp_rw [sub_eq_add_neg, Finset.prod_one_add, hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter, map_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  -- Step 3: Compare each `X^j`-monomial term using `choose_two_le_sum_fin`.
  rw [hrhs, heckePolynomialLocal_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_monomial, map_zsmul, satakeRingHom_heckeFundamentalElemLocal, zsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_natCast,
    satakeCoeff_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
  have hle : j.choose 2 ≤ ∑ i ∈ S, (i : ℕ) := hcard ▸ choose_two_le_sum_fin n S
  calc ((-1 : A) ^ j * (p : A) ^ j.choose 2) *
        ((p : A) ^ ((∑ i ∈ S, (i : ℕ)) - j.choose 2) * ∏ i ∈ S, γ i)
      = (-1 : A) ^ j * (((p : A) ^ j.choose 2 * (p : A) ^ ((∑ i ∈ S, (i : ℕ)) - j.choose 2)) *
          ∏ i ∈ S, γ i) := by ring
    _ = (-1 : A) ^ j * ((p : A) ^ (∑ i ∈ S, (i : ℕ)) * ∏ i ∈ S, γ i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]

/-- At $n = 2$ and $\gamma = (1, 1) \in \mathbb{Z}^2$, for any prime $p$, the Satake homomorphism
$\omega_{(1, 1)} : R_{2, p} \to \mathbb{Z}$ coincides with the restriction of the degree
homomorphism $\deg : \mathcal{H}_2 \to \mathbb{Z}$ to $R_{2, p}$. -/
theorem satakeRingHom_two_ones_eq_deg {p : ℕ} (hp : p.Prime) :
    satakeRingHom hp (fun _ : Fin 2 ↦ (1 : ℤ)) =
      (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ).comp (pLocalSubring 2 p).subtype := by
  refine pLocalSubring_ringHom_ext hp fun k ↦ ?_
  rw [satakeRingHom_heckeGen, RingHom.comp_apply, Subring.coe_subtype]
  fin_cases k
  · change satakeCoeff p (fun _ : Fin 2 ↦ (1 : ℤ)) 1 =
      LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeGen 2 p 0)
    have hc1 : satakeCoeff p (fun _ : Fin 2 ↦ (1 : ℤ)) 1 = 1 + (p : ℤ) := by
      rw [satakeCoeff_def, Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]
      simp
    have hdeg1 : LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeGen 2 p 0) = 1 + (p : ℤ) := by
      rw [← heckeT_prime_eq_heckeGen_zero p hp, ← pow_one p,
        HeckeRing.GL2.deg_heckeT_prime_pow p hp 1, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton]
      simp
    rw [hc1, hdeg1]
  · change satakeCoeff p (fun _ : Fin 2 ↦ (1 : ℤ)) 2 =
      LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeGen 2 p 1)
    have hc2 : satakeCoeff p (fun _ : Fin 2 ↦ (1 : ℤ)) 2 = 1 := by
      have hp2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} :=
        Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
      rw [satakeCoeff_def, hp2, Finset.sum_singleton, Fin.sum_univ_two]
      simp
    have hdeg2 : LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeGen 2 p 1) = 1 := by
      rw [heckeGen_one_eq_heckeTScalar p hp.pos, HeckeRing.GL2.heckeTScalar_of_pos hp.pos,
        diagElem_def, LeftCosetModule.deg_single, degree_diagCoset_const]
      simp
    rw [hc2, hdeg2]

/-- Factored form of $\deg_*(H_{2, p}(X))$ in $\mathbb{Z}[X]$ for prime $p$:
$\deg_*(H_{2, p}(X)) = (1 - X)(1 - p X)$. -/
theorem map_deg_heckePolynomial_two_factored {p : ℕ} (hp : p.Prime) :
    (heckePolynomial 2 p).map (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ) =
      (1 - Polynomial.X) * (1 - Polynomial.C (p : ℤ) * Polynomial.X) := by
  rw [← map_subtype_heckePolynomialLocal 2 p, Polynomial.map_map,
    ← satakeRingHom_two_ones_eq_deg hp, map_satakeRingHom_heckePolynomialLocal hp,
    Fin.prod_univ_two]
  simp

/-- Expanded form of $\deg_*(H_{2, p}(X))$ in $\mathbb{Z}[X]$ for prime $p$:
$\deg_*(H_{2, p}(X)) = 1 - (p + 1) X + p X^2$. -/
theorem map_deg_heckePolynomial_two {p : ℕ} (hp : p.Prime) :
    (heckePolynomial 2 p).map (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ) =
      1 - Polynomial.C ((p : ℤ) + 1) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  rw [map_deg_heckePolynomial_two_factored hp, map_add, map_one]
  ring

end PaperLib.HeckeRing.GLn
