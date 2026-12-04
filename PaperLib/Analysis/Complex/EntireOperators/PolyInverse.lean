/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.EntireOperators.SeriesEval
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Polynomial Inversion and Power Series Coefficient Bounds on `H(ℂ)`

This module develops Wave 2b of the theory of continuous linear operators on the Fréchet algebra
$H(\mathbb{C}) = \mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$:

1. **Formal power series norm-dominance and binomial coefficient bounds** (`namespace PowerSeries`):
   coefficientwise norm dominance for products (`norm_coeff_mul_le`), powers
   (`norm_coeff_pow_le`), finite products (`norm_coeff_prod_le`), geometric majorant bounds via
   `PowerSeries.invOneSubPow` (`norm_coeff_pow_le_choose`, `norm_coeff_pow_le_mul_pow`), rescaled
   finite products (`norm_coeff_prod_rescale_le_choose`, `norm_coeff_prod_rescale_le_mul_pow`,
   `norm_coeff_prod_rescale_le`), finite-jet invariance for powers of inverses
   (`coeff_inv_pow_eq_of_eq_le`), and root-factorization binomial bounds for reciprocals of complex
   polynomials (`exists_bound_coeff_inv_pow_poly`).
2. **Taylor series homomorphism and degree-decreasing polynomial inversion**
   (`namespace TauCeti.HolomorphicFunctions`):
   the $\mathbb{C}$-algebra homomorphism `taylorSeries : H(ℂ) →ₐ[ℂ] PowerSeries ℂ`, local
   nilpotence `pow_eq_zero_of_natDegree_lt` for degree-decreasing linear endomorphisms `G` of
   `Polynomial ℂ`, the locally nilpotent power series evaluation homomorphism `seriesPolyEval`, and
   the polynomial right- and left-inverse `seriesPolyInv ψ G hG μ` together with its degree bound,
   commutativity, finite-sum inversion laws (`polySeriesEval_comp_seriesPolyInv`,
   `seriesPolyInv_comp_polySeriesEval`), bridge to `HasSeriesOpEval`
   (`hasSeriesOpEval_ofPoly_seriesPolyInv`), power expansion and coefficient bounds
   (`seriesPolyInv_pow_eq`, `exists_bound_coeff_normSeriesInvPow`), rescaled product expansion and
   exponential-polynomial coefficient bounds (`prod_seriesPolyInv_eq`,
   `exists_bound_prod_seriesPolyInv_coeff`, `prod_polySeriesEval_comp_prod_seriesPolyInv`), and a
   concrete non-vacuity witness on `ψ = ofPoly (1 + Polynomial.X)` and `G = Polynomial.derivative`.

## Main declarations

* `PowerSeries.norm_coeff_mul_le`, `PowerSeries.norm_coeff_pow_le`,
  `PowerSeries.norm_coeff_prod_le`, `PowerSeries.norm_coeff_pow_le_choose`,
  `PowerSeries.norm_coeff_prod_rescale_le_choose`, `PowerSeries.coeff_inv_pow_eq_of_eq_le`,
  `PowerSeries.exists_bound_coeff_inv_pow_poly`:
  norm-dominance and binomial coefficient bounds for formal power series.
* `TauCeti.HolomorphicFunctions.taylorSeries`,
  `TauCeti.HolomorphicFunctions.pow_eq_zero_of_natDegree_lt`,
  `TauCeti.HolomorphicFunctions.seriesPolyEval`, `TauCeti.HolomorphicFunctions.seriesPolyInv`:
  Taylor series algebra homomorphism, local nilpotence, and polynomial inverse operator.
* `TauCeti.HolomorphicFunctions.polySeriesEval_comp_seriesPolyInv`,
  `TauCeti.HolomorphicFunctions.seriesPolyInv_comp_polySeriesEval`,
  `TauCeti.HolomorphicFunctions.hasSeriesOpEval_ofPoly_seriesPolyInv`,
  `TauCeti.HolomorphicFunctions.seriesPolyInv_pow_eq`,
  `TauCeti.HolomorphicFunctions.exists_bound_coeff_normSeriesInvPow`,
  `TauCeti.HolomorphicFunctions.prod_seriesPolyInv_eq`,
  `TauCeti.HolomorphicFunctions.exists_bound_prod_seriesPolyInv_coeff`,
  `TauCeti.HolomorphicFunctions.prod_polySeriesEval_comp_prod_seriesPolyInv`:
  inversion identities and coefficient bounds for iterates and rescaled products.
-/

@[expose] public section

namespace PowerSeries

section NormDominance

/-- Coefficientwise norm dominance for products of formal power series up to degree `m`. -/
theorem norm_coeff_mul_le {R : Type*} [SeminormedRing R] {m : ℕ}
    {f₁ f₂ : R⟦X⟧} {g₁ g₂ : ℝ⟦X⟧}
    (hf₁ : ∀ k ≤ m, ‖coeff k f₁‖ ≤ coeff k g₁)
    (hf₂ : ∀ k ≤ m, ‖coeff k f₂‖ ≤ coeff k g₂) :
    ∀ k ≤ m, ‖coeff k (f₁ * f₂)‖ ≤ coeff k (g₁ * g₂) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  have hxk : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ m := by omega
  have hx2 : x.2 ≤ m := by omega
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hf₁ x.1 hx1) (hf₂ x.2 hx2) (norm_nonneg _) ((norm_nonneg _).trans (hf₁ x.1 hx1)))

/-- Coefficientwise norm dominance for powers of formal power series up to degree `m`. -/
theorem norm_coeff_pow_le {R : Type*} [SeminormedRing R] [NormOneClass R] {m : ℕ}
    {f : R⟦X⟧} {g : ℝ⟦X⟧} (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ coeff k g) :
    ∀ n k, k ≤ m → ‖coeff k (f ^ n)‖ ≤ coeff k (g ^ n) := by
  intro n
  induction n with
  | zero =>
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · simp [hk0]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le ih hf

/-- Coefficientwise norm dominance for finite products of formal power series up to degree `m`. -/
theorem norm_coeff_prod_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → R⟦X⟧} {g : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, ∀ k ≤ m, ‖coeff k (f i)‖ ≤ coeff k (g i)) :
    ∀ k ≤ m, ‖coeff k (∏ i ∈ s, f i)‖ ≤ coeff k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · simp [hk0]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact norm_coeff_mul_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_coeff_multiset_prod_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (s : Multiset R⟦X⟧) {m : ℕ} {g : ℝ⟦X⟧}
    (hf : ∀ f ∈ s, ∀ k ≤ m, ‖coeff k f‖ ≤ coeff k g) :
    ∀ k ≤ m, ‖coeff k s.prod‖ ≤ coeff k (g ^ s.card) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · simp [hk0]
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact norm_coeff_mul_le
      (hf a (Multiset.mem_cons_self a s))
      (ih fun f hfs ↦ hf f (Multiset.mem_cons_of_mem hfs))

private lemma mk_one_pow_eq_invOneSubPow_val {S : Type*} [CommRing S] (n : ℕ) :
    (mk 1 : S⟦X⟧) ^ n = (invOneSubPow S n).val := by
  calc
    (mk 1 : S⟦X⟧) ^ n = (mk 1 : S⟦X⟧) ^ n * ((invOneSubPow S n).inv * (invOneSubPow S n).val) := by
      rw [Units.inv_val, mul_one]
    _ = ((mk 1 : S⟦X⟧) * (1 - X)) ^ n * (invOneSubPow S n).val := by
      rw [invOneSubPow_inv_eq_one_sub_pow, ← mul_assoc, ← mul_pow]
    _ = (invOneSubPow S n).val := by
      rw [mk_one_mul_one_sub_eq_one, one_pow, one_mul]

private lemma coeff_rescale_mk_one_pow (r : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    coeff j ((rescale r (mk 1 : ℝ⟦X⟧)) ^ n) = r ^ j * (Nat.choose (n + j - 1) j : ℝ) := by
  rw [← map_pow, mk_one_pow_eq_invOneSubPow_val,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ n hn, coeff_rescale, coeff_mk]
  have hchoose : Nat.choose (n - 1 + j) (n - 1) = Nat.choose (n + j - 1) j := by
    rw [show n - 1 + j = n + j - 1 by omega, ← Nat.choose_symm (by omega : j ≤ n + j - 1),
      show n + j - 1 - j = n - 1 by omega]
  rw [hchoose]

/-- Binomial-coefficient norm bound for `coeff j (f ^ n)` when `‖coeff k f‖ ≤ r ^ k` for `k ≤ m`
and `1 ≤ n`. -/
theorem norm_coeff_pow_le_choose {R : Type*} [SeminormedRing R] [NormOneClass R]
    {m : ℕ} {f : R⟦X⟧} {r : ℝ} (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ r ^ k)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    ‖coeff j (f ^ n)‖ ≤ r ^ j * (Nat.choose (n + j - 1) j : ℝ) := by
  let g : ℝ⟦X⟧ := rescale r (mk 1)
  have hfg : ∀ k ≤ m, ‖coeff k f‖ ≤ coeff k g := fun k hk ↦ by
    simpa [g, coeff_rescale, coeff_mk] using hf k hk
  exact (norm_coeff_pow_le hfg n j hj).trans_eq (coeff_rescale_mk_one_pow r hn j)

/-- Polynomial-in-`n` norm bound `‖coeff j (f ^ n)‖ ≤ (r * n) ^ j` when `‖coeff k f‖ ≤ r ^ k` for
`k ≤ m` and `1 ≤ n`. -/
theorem norm_coeff_pow_le_mul_pow {R : Type*} [SeminormedRing R] [NormOneClass R]
    {m : ℕ} {f : R⟦X⟧} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ r ^ k)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    ‖coeff j (f ^ n)‖ ≤ (r * n) ^ j := by
  have hchoose : Nat.choose (n + j - 1) j ≤ n ^ j := by
    rw [show n + j - 1 = (n - 1) + j by omega]
    simpa [Nat.sub_add_cancel hn] using Nat.choose_add_le_add_one_pow (n - 1) j
  calc
    ‖coeff j (f ^ n)‖ ≤ r ^ j * (Nat.choose (n + j - 1) j : ℝ) :=
      norm_coeff_pow_le_choose hf hn hj
    _ ≤ r ^ j * (n : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) (pow_nonneg hr j)
    _ = (r * n) ^ j := (mul_pow r (n : ℝ) j).symm

/-- Binomial-coefficient norm bound for `coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)` when
`‖coeff k f‖ ≤ r ^ k` (`k ≤ m`), `∀ i, ‖μ i‖ ≤ 1`, and `1 ≤ n`. -/
theorem norm_coeff_prod_rescale_le_choose {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {m : ℕ} {f : R⟦X⟧} {r : ℝ} (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ r ^ k)
    {μ : ℕ → R} (hμ : ∀ i, ‖μ i‖ ≤ 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    ‖coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)‖ ≤
      r ^ j * (Nat.choose (n + j - 1) j : ℝ) := by
  let g : ℝ⟦X⟧ := rescale r (mk 1)
  have hfg : ∀ i ∈ Finset.range n, ∀ k ≤ m, ‖coeff k (rescale (μ i) f)‖ ≤ coeff k g := by
    intro i _ k hk
    rw [coeff_rescale]
    calc
      ‖μ i ^ k * coeff k f‖ ≤ ‖μ i ^ k‖ * ‖coeff k f‖ := norm_mul_le _ _
      _ ≤ ‖μ i‖ ^ k * ‖coeff k f‖ := by
        gcongr
        exact norm_pow_le _ _
      _ ≤ 1 ^ k * r ^ k := by
        gcongr
        · exact hμ i
        · exact hf k hk
      _ = coeff k g := by simp [g, coeff_rescale, coeff_mk]
  have hprod := norm_coeff_prod_le (Finset.range n) hfg j hj
  dsimp only [g] at hprod
  rw [Finset.prod_const, Finset.card_range, coeff_rescale_mk_one_pow r hn j] at hprod
  exact hprod

/-- Degree-`j` power bound `(r * n) ^ j` for `coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)`. -/
theorem norm_coeff_prod_rescale_le_mul_pow {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {m : ℕ} {f : R⟦X⟧} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ r ^ k)
    {μ : ℕ → R} (hμ : ∀ i, ‖μ i‖ ≤ 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    ‖coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)‖ ≤ (r * n) ^ j := by
  have hchoose : Nat.choose (n + j - 1) j ≤ n ^ j := by
    rw [show n + j - 1 = (n - 1) + j by omega]
    simpa [Nat.sub_add_cancel hn] using Nat.choose_add_le_add_one_pow (n - 1) j
  calc
    ‖coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)‖
      ≤ r ^ j * (Nat.choose (n + j - 1) j : ℝ) :=
        norm_coeff_prod_rescale_le_choose hf hμ hn hj
    _ ≤ r ^ j * (n : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) (pow_nonneg hr j)
    _ = (r * n) ^ j := (mul_pow r (n : ℝ) j).symm

/-- Uniform degree-`m` bound `(n : ℝ) ^ m * r ^ m` for coefficients of order `j ≤ m` of a rescaled
product when `1 ≤ r` and `1 ≤ n`. -/
theorem norm_coeff_prod_rescale_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {m : ℕ} {f : R⟦X⟧} {r : ℝ} (hr : 1 ≤ r) (hf : ∀ k ≤ m, ‖coeff k f‖ ≤ r ^ k)
    {μ : ℕ → R} (hμ : ∀ i, ‖μ i‖ ≤ 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    ‖coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)‖ ≤ (n : ℝ) ^ m * r ^ m := by
  have hrn : 1 ≤ r * n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_le_mul_of_one_le_of_one_le hr hn1
  calc
    ‖coeff j (∏ i ∈ Finset.range n, rescale (μ i) f)‖ ≤ (r * n) ^ j :=
      norm_coeff_prod_rescale_le_mul_pow (zero_le_one.trans hr) hf hμ hn hj
    _ ≤ (r * n) ^ m := pow_le_pow_right₀ hrn hj
    _ = (n : ℝ) ^ m * r ^ m := by rw [mul_pow, mul_comm]

/-- If two formal power series over a field agree up to degree `m`, then all powers of their
multiplicative inverses agree up to degree `m`. -/
theorem coeff_inv_pow_eq_of_eq_le {K : Type*} [Field K] {m : ℕ} {f g : K⟦X⟧}
    (h : ∀ k ≤ m, coeff k f = coeff k g) (n k : ℕ) (hk : k ≤ m) :
    coeff k (f⁻¹ ^ n) = coeff k (g⁻¹ ^ n) := by
  have htrunc : trunc (m + 1) f = trunc (m + 1) g :=
    trunc_eq_trunc_iff.mpr fun j hj ↦ h j (Nat.lt_succ_iff.mp hj)
  have hpow : trunc (m + 1) (f⁻¹ ^ n) = trunc (m + 1) (g⁻¹ ^ n) :=
    trunc_pow_eq_of_trunc_eq (trunc_inv_eq_of_trunc_eq htrunc) n
  exact coeff_eq_of_trunc_eq hpow (Nat.lt_succ_of_le hk)

private lemma multiset_prod_X_sub_C_eq {K : Type*} [Field K] (s : Multiset K)
    (hs : ∀ a ∈ s, a ≠ 0) :
    (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      Polynomial.C (s.map fun a ↦ -a).prod *
        (s.map fun a ↦ 1 - Polynomial.C a⁻¹ * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hfac : Polynomial.X - Polynomial.C a =
        Polynomial.C (-a) * (1 - Polynomial.C a⁻¹ * Polynomial.X) := by
      simp only [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul,
        mul_inv_cancel₀ ha, map_neg, map_one, sub_neg_eq_add]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, hfac,
      ih (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.C_mul]
    ring

private lemma multiset_prod_inv {K : Type*} [Field K] (s : Multiset K⟦X⟧) :
    s.prod⁻¹ = (s.map Inv.inv).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [inv_one]
  | cons a s ih =>
    rw [Multiset.prod_cons, PowerSeries.mul_inv_rev, ih, Multiset.map_cons, Multiset.prod_cons,
      mul_comm]

private lemma inv_one_sub_C_mul_X {K : Type*} [Field K] (c : K) :
    (1 - C c * X : K⟦X⟧)⁻¹ = rescale c (mk 1 : K⟦X⟧) := by
  refine (inv_eq_iff_mul_eq_one (by simp)).mpr ?_
  have h1 : (1 - C c * X : K⟦X⟧) = rescale c (1 - X) := by simp
  rw [h1, ← map_mul, mk_one_mul_one_sub_eq_one, map_one]

private lemma multiset_le_sum_of_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x)
    {a : ℝ} (ha : a ∈ s) : a ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at ha
  | cons b s ih =>
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.mp ha with rfl | has
    · exact le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦
        hs x (Multiset.mem_cons_of_mem hx))
    · exact (ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)) has).trans
        (le_add_of_nonneg_left (hs b (Multiset.mem_cons_self b s)))

/-- **Root-factorization binomial bound for reciprocals of complex polynomials**: for every
`q : Polynomial ℂ` with `q.coeff 0 ≠ 0`, there exists `r ≥ 1` such that for all `n ≥ 1` and
`i : ℕ`, `‖coeff i ((C (q.coeff 0) * (q : ℂ⟦X⟧)⁻¹) ^ n)‖` is bounded by
`r ^ i * (q.natDegree * n + i - 1).choose i`. -/
theorem exists_bound_coeff_inv_pow_poly (q : Polynomial ℂ) (hq0 : q.coeff 0 ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧
      ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ,
        ‖coeff i ((C (q.coeff 0) * (q : ℂ⟦X⟧)⁻¹) ^ n)‖ ≤
          r ^ i * (Nat.choose (q.natDegree * n + i - 1) i : ℝ) := by
  have hs : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = q.natDegree := Polynomial.splits_iff_card_roots.mp hs
  have hroots_ne : ∀ a ∈ q.roots, a ≠ 0 := by
    intro a ha ha0
    have hroot : q.eval a = 0 := Polynomial.isRoot_of_mem_roots ha
    rw [ha0, ← Polynomial.coeff_zero_eq_eval_zero] at hroot
    exact hq0 hroot
  have hfac : q = Polynomial.C (q.coeff 0) *
      (q.roots.map fun a ↦ 1 - Polynomial.C a⁻¹ * Polynomial.X).prod := by
    have h1 := hs.eq_prod_roots
    rw [multiset_prod_X_sub_C_eq q.roots hroots_ne, ← mul_assoc, ← Polynomial.C_mul] at h1
    have h0 := congrArg (Polynomial.eval 0) h1
    have heval : Polynomial.eval 0
        (q.roots.map fun a ↦ 1 - Polynomial.C a⁻¹ * Polynomial.X).prod = 1 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        simp
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
      heval, mul_one] at h0
    rw [← h0] at h1
    exact h1
  have hps : (q : ℂ⟦X⟧) = C (q.coeff 0) *
      (q.roots.map fun a ↦ (1 - C a⁻¹ * X : ℂ⟦X⟧)).prod := by
    have hc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hfac
    rw [map_mul, map_multiset_prod, Multiset.map_map] at hc
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Function.comp_def, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X] using hc
  have hinv : C (q.coeff 0) * (q : ℂ⟦X⟧)⁻¹ =
      (q.roots.map fun a ↦ rescale a⁻¹ (mk 1 : ℂ⟦X⟧)).prod := by
    rw [hps, PowerSeries.mul_inv_rev, mul_left_comm, C_inv, ← map_mul, mul_inv_cancel₀ hq0,
      map_one, mul_one, multiset_prod_inv, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ ?_)
    exact inv_one_sub_C_mul_X a⁻¹
  let r : ℝ := 1 + (q.roots.map fun a ↦ ‖a⁻¹‖).sum
  have hr : 1 ≤ r := le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _)
  refine ⟨r, hr, fun n hn i ↦ ?_⟩
  let s : Multiset ℂ⟦X⟧ := q.roots.map fun a ↦ rescale a⁻¹ (mk 1 : ℂ⟦X⟧)
  let g : ℝ⟦X⟧ := rescale r (mk 1)
  have hsg : ∀ f ∈ s, ∀ k ≤ i, ‖coeff k f‖ ≤ coeff k g := by
    intro f hfs k _
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hfs
    have har : ‖a⁻¹‖ ≤ r := by
      have hnonneg : ∀ x ∈ q.roots.map fun y ↦ ‖y⁻¹‖, 0 ≤ x := fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_nonneg _
      have hle : ‖a⁻¹‖ ≤ (q.roots.map fun y ↦ ‖y⁻¹‖).sum :=
        multiset_le_sum_of_nonneg hnonneg (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
      linarith
    calc
      ‖coeff k (rescale a⁻¹ (mk 1 : ℂ⟦X⟧))‖ = ‖(a⁻¹) ^ k‖ := by simp [coeff_rescale]
      _ = ‖a⁻¹‖ ^ k := norm_pow _ _
      _ ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) har k
      _ = coeff k g := by simp [g, coeff_rescale, coeff_mk]
  have hpow := norm_coeff_pow_le (norm_coeff_multiset_prod_le s hsg) n i le_rfl
  rw [hinv]
  change ‖coeff i (s.prod ^ n)‖ ≤ r ^ i * (Nat.choose (q.natDegree * n + i - 1) i : ℝ)
  have hcard_s : s.card = q.natDegree := by simp [s, hcard]
  rw [← pow_mul, hcard_s] at hpow
  rcases Nat.eq_zero_or_pos q.natDegree with hdeg | hdeg
  · rw [hdeg, zero_mul, pow_zero] at hpow
    rw [hdeg, zero_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using hpow
    · have hi0 : coeff i (1 : ℝ⟦X⟧) = 0 := by simp [coeff_one, hi.ne']
      rw [hi0] at hpow
      exact hpow.trans (mul_nonneg (pow_nonneg (zero_le_one.trans hr) i) (Nat.cast_nonneg _))
  · have hdn : 1 ≤ q.natDegree * n := Nat.mul_pos hdeg hn
    exact hpow.trans_eq (coeff_rescale_mk_one_pow r hdn i)

end NormDominance

end PowerSeries

namespace TauCeti.HolomorphicFunctions

open Filter Metric Set TopologicalSpace Topology

/-! ### Section 1: Taylor Series Homomorphism and Locally Nilpotent Polynomial Evaluation -/

section TaylorSeriesAndEval

/-- The `ℂ`-algebra homomorphism sending an entire function `ψ ∈ H(ℂ)` to its formal Taylor
series at `0`. -/
noncomputable def taylorSeries : holomorphicFunctions (⊤ : Opens ℂ) →ₐ[ℂ] PowerSeries ℂ where
  toFun ψ := PowerSeries.mk (taylorCoeff ψ)
  map_one' := by
    ext k
    simp [PowerSeries.coeff_one]
  map_mul' ψ₁ ψ₂ := by
    ext k
    rw [PowerSeries.coeff_mk, taylorCoeff_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ taylorCoeff ψ₁ i * taylorCoeff ψ₂ j) k).symm
  map_zero' := by
    ext k
    simp
  map_add' ψ₁ ψ₂ := by
    ext k
    simp
  commutes' c := by
    ext k
    simp [PowerSeries.coeff_C]

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.taylorSeries`. -/
theorem taylorSeries_def (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    taylorSeries ψ = PowerSeries.mk (taylorCoeff ψ) :=
  rfl

/-- The `k`-th coefficient of `taylorSeries ψ` is `taylorCoeff ψ k`. -/
@[simp, grind =]
theorem coeff_taylorSeries (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    PowerSeries.coeff k (taylorSeries ψ) = taylorCoeff ψ k := by
  rw [taylorSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `taylorSeries ψ` is `extend ψ 0`. -/
@[simp, grind =]
theorem constantCoeff_taylorSeries (ψ : holomorphicFunctions (⊤ : Opens ℂ)) :
    PowerSeries.constantCoeff (taylorSeries ψ) = extend ψ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, taylorCoeff_apply_zero]

/-- `taylorSeries` sends embedded polynomials `ofPoly p` to their power series coercions. -/
@[simp]
theorem taylorSeries_ofPoly (p : Polynomial ℂ) :
    taylorSeries (ofPoly p) = (p : PowerSeries ℂ) := by
  ext k
  simp

/-- A degree-decreasing linear endomorphism `G` of `Polynomial R` satisfies `(G ^ i) p = 0`
whenever `p.natDegree < i`. -/
theorem pow_eq_zero_of_natDegree_lt {R : Type*} [Semiring R]
    {G : Polynomial R →ₗ[R] Polynomial R}
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree)
    {p : Polynomial R} {i : ℕ} (hi : p.natDegree < i) :
    (G ^ i) p = 0 := by
  induction i generalizing p with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · rw [pow_succ, mul_apply_eq_comp]
      by_cases hGp0 : G p = 0
      · simp [hGp0]
      · have hdeg : (G p).natDegree < p.natDegree :=
          (Polynomial.natDegree_lt_natDegree_iff hGp0).mpr (hG p hp0)
        exact ih (hdeg.trans_le (Nat.lt_succ_iff.mp hi))

private lemma natDegree_pow_le_of_degree_lt {R : Type*} [Semiring R]
    {G : Polynomial R →ₗ[R] Polynomial R}
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree)
    (i : ℕ) (p : Polynomial R) :
    ((G ^ i) p).natDegree ≤ p.natDegree := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · rw [pow_succ, mul_apply_eq_comp]
      by_cases hGp0 : G p = 0
      · simp [hGp0]
      · have hdeg : (G p).natDegree < p.natDegree :=
          (Polynomial.natDegree_lt_natDegree_iff hGp0).mpr (hG p hp0)
        exact (ih (G p)).trans hdeg.le

private lemma sum_coeff_smul_pow_eq_of_natDegree_le {R : Type*} [CommSemiring R]
    {G : Polynomial R →ₗ[R] Polynomial R}
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree)
    (a : ℕ → R) {m : ℕ} {p : Polynomial R} (hp : p.natDegree ≤ m) :
    ∑ i ∈ Finset.range (p.natDegree + 1), a i • (G ^ i) p =
      ∑ i ∈ Finset.range (m + 1), a i • (G ^ i) p := by
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1)) fun i _ hi ↦ ?_
  have hlt : p.natDegree < i := by
    rw [Finset.mem_range, not_lt] at hi
    omega
  rw [pow_eq_zero_of_natDegree_lt hG hlt, smul_zero]

/-- Evaluate a formal power series `F : PowerSeries R` at a degree-decreasing linear
endomorphism `G : Polynomial R →ₗ[R] Polynomial R`, forming an `R`-algebra homomorphism
`PowerSeries R →ₐ[R] (Polynomial R →ₗ[R] Polynomial R)`. -/
noncomputable def seriesPolyEval {R : Type*} [CommSemiring R]
    (G : Polynomial R →ₗ[R] Polynomial R)
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree) :
    PowerSeries R →ₐ[R] (Polynomial R →ₗ[R] Polynomial R) where
  toFun F :=
    { toFun := fun p ↦ ∑ i ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff i F • (G ^ i) p
      map_add' := fun p q ↦ by
        let m : ℕ := max p.natDegree q.natDegree
        have hpq : (p + q).natDegree ≤ m := (Polynomial.natDegree_add_le p q).trans le_rfl
        rw [sum_coeff_smul_pow_eq_of_natDegree_le hG _ hpq,
          sum_coeff_smul_pow_eq_of_natDegree_le hG _ (le_max_left _ _),
          sum_coeff_smul_pow_eq_of_natDegree_le hG _ (le_max_right _ _),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, smul_add]
      map_smul' := fun c p ↦ by
        rw [sum_coeff_smul_pow_eq_of_natDegree_le hG _ (Polynomial.natDegree_smul_le c p),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_comm, RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ i ∈ Finset.range (p.natDegree + 1),
      PowerSeries.coeff i (1 : PowerSeries R) • (G ^ i) p) = (1 : Module.End R (Polynomial R)) p
    rw [one_apply_eq_self, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  map_mul' F₁ F₂ := by
    refine LinearMap.ext fun p ↦ ?_
    let m : ℕ := p.natDegree
    rw [mul_apply_eq_comp]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    symm
    have hdeg_q : (∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j F₂ • (G ^ j) p).natDegree ≤
        m :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_smul_le _ _).trans (natDegree_pow_le_of_degree_lt hG j p)
    rw [sum_coeff_smul_pow_eq_of_natDegree_le hG _ hdeg_q]
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, ← mul_apply_eq_comp, ← pow_add]
    have hzero : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
        m + 1 ≤ i + j → (PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) • (G ^ (i + j)) p = 0 :=
      fun i _ j _ hij ↦ by
        rw [pow_eq_zero_of_natDegree_lt hG (Nat.lt_of_succ_le hij), smul_zero]
    have hsplit : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        (PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) • (G ^ (i + j)) p) =
      ∑ k ∈ Finset.range (m + 1),
        (∑ x ∈ Finset.antidiagonal k, PowerSeries.coeff x.1 F₁ * PowerSeries.coeff x.2 F₂) •
          (G ^ k) p := by
      have h1 : ∀ i ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.range (m + 1),
            (PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) • (G ^ (i + j)) p) =
          ∑ k ∈ Finset.range (m + 1),
            if i ≤ k then
              (PowerSeries.coeff i F₁ * PowerSeries.coeff (k - i) F₂) • (G ^ k) p
            else 0 := by
        intro i hi
        have him : i < m + 1 := Finset.mem_range.mp hi
        have hdrop : (∑ j ∈ Finset.range (m + 1),
            (PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) • (G ^ (i + j)) p) =
            ∑ j ∈ Finset.range (m + 1 - i),
              (PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) • (G ^ (i + j)) p := by
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j hj hjn ↦ ?_
          have hjge : m + 1 - i ≤ j := by simpa only [Finset.mem_range, not_lt] using hjn
          exact hzero i hi j hj (by omega)
        rw [hdrop]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun j _ ↦ i + j)
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), Nat.le_add_right i j⟩)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
          (fun k hk ↦ ⟨k - i, Finset.mem_range.mpr (by
            have hk' := Finset.mem_filter.mp hk
            have := Finset.mem_range.mp hk'.1
            omega), Nat.add_sub_cancel' (Finset.mem_filter.mp hk).2⟩)
          (fun j _ ↦ by simp)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂) k, Finset.sum_smul]
      have hsub : (∑ i ∈ Finset.range (m + 1),
          if i ≤ k then (PowerSeries.coeff i F₁ * PowerSeries.coeff (k - i) F₂) • (G ^ k) p
          else 0) =
          ∑ i ∈ Finset.range (k + 1),
            (PowerSeries.coeff i F₁ * PowerSeries.coeff (k - i) F₂) • (G ^ k) p := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      exact hsub
    rw [hsplit]
    symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul]
  map_zero' := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ i ∈ Finset.range (p.natDegree + 1),
      PowerSeries.coeff i (0 : PowerSeries R) • (G ^ i) p) = (0 : Module.End R (Polynomial R)) p
    simp
  map_add' F₁ F₂ := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ i ∈ Finset.range (p.natDegree + 1),
      PowerSeries.coeff i (F₁ + F₂) • (G ^ i) p) =
      (∑ i ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff i F₁ • (G ^ i) p) +
        (∑ i ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff i F₂ • (G ^ i) p)
    simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ i ∈ Finset.range (p.natDegree + 1),
      PowerSeries.coeff i (PowerSeries.C r) • (G ^ i) p) =
      (algebraMap R (Module.End R (Polynomial R)) r) p
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [PowerSeries.coeff_C, hi]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.succ_pos _))).elim

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.seriesPolyEval`. -/
theorem seriesPolyEval_def {R : Type*} [CommSemiring R]
    (G : Polynomial R →ₗ[R] Polynomial R)
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree) (F : PowerSeries R)
    (p : Polynomial R) :
    seriesPolyEval G hG F p =
      ∑ i ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff i F • (G ^ i) p :=
  rfl

/-- `seriesPolyEval G hG` sends `PowerSeries.X` to `G`. -/
@[simp]
theorem seriesPolyEval_X {R : Type*} [CommSemiring R]
    (G : Polynomial R →ₗ[R] Polynomial R)
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree) :
    seriesPolyEval G hG PowerSeries.X = G := by
  refine LinearMap.ext fun p ↦ ?_
  by_cases hp : p.natDegree = 0
  · have hG0 : G p = 0 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · by_contra hne
        have hlt := (Polynomial.natDegree_lt_natDegree_iff hne).mpr (hG p hp0)
        rw [hp] at hlt
        exact Nat.not_lt_zero _ hlt
    simp [seriesPolyEval_def, hp, hG0]
  · rw [seriesPolyEval_def, Finset.sum_eq_single 1]
    · simp
    · intro i _ hi
      simp [PowerSeries.coeff_X, hi]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Degree preservation for `seriesPolyEval G hG F`. -/
theorem natDegree_seriesPolyEval_le {R : Type*} [CommSemiring R]
    (G : Polynomial R →ₗ[R] Polynomial R)
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree) (F : PowerSeries R)
    (p : Polynomial R) :
    (seriesPolyEval G hG F p).natDegree ≤ p.natDegree := by
  rw [seriesPolyEval_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_smul_le _ _).trans (natDegree_pow_le_of_degree_lt hG i p)

/-- Truncated sum formula for `seriesPolyEval G hG F p` whenever `p.natDegree ≤ m`. -/
theorem seriesPolyEval_eq_sum_of_natDegree_le {R : Type*} [CommSemiring R]
    (G : Polynomial R →ₗ[R] Polynomial R)
    (hG : ∀ p : Polynomial R, p ≠ 0 → (G p).degree < p.degree) (F : PowerSeries R)
    {m : ℕ} {p : Polynomial R} (hp : p.natDegree ≤ m) :
    seriesPolyEval G hG F p =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i F • (G ^ i) p := by
  rw [seriesPolyEval_def]
  exact sum_coeff_smul_pow_eq_of_natDegree_le hG _ hp

end TaylorSeriesAndEval

/-! ### Section 2: Polynomial Inverse `seriesPolyInv` and Coefficient Bounds -/

section SeriesPolyInv

/-- The polynomial right- and left-inverse to evaluating `ψ(μ • G)` on `Polynomial ℂ`, defined by
evaluating `PowerSeries.rescale μ (taylorSeries ψ)⁻¹` at a degree-decreasing endomorphism `G`. -/
noncomputable def seriesPolyInv (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ) :
    Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  seriesPolyEval G hG (PowerSeries.rescale μ (taylorSeries ψ)⁻¹)

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.seriesPolyInv`. -/
theorem seriesPolyInv_def (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ) :
    seriesPolyInv ψ G hG μ = seriesPolyEval G hG (PowerSeries.rescale μ (taylorSeries ψ)⁻¹) :=
  rfl

/-- Explicit finite-sum evaluation formula for `seriesPolyInv ψ G hG μ p`. -/
theorem seriesPolyInv_apply (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ) (p : Polynomial ℂ) :
    seriesPolyInv ψ G hG μ p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (PowerSeries.coeff i (taylorSeries ψ)⁻¹ * μ ^ i) • (G ^ i) p := by
  rw [seriesPolyInv_def, seriesPolyEval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_comm]

/-- Action of `seriesPolyInv ψ G hG μ` on constant polynomials `Polynomial.C c`. -/
@[simp]
theorem seriesPolyInv_C (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ c : ℂ) :
    seriesPolyInv ψ G hG μ (Polynomial.C c) = (extend ψ 0)⁻¹ • Polynomial.C c := by
  rw [seriesPolyInv_apply, Polynomial.natDegree_C]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Truncated sum formula for `seriesPolyInv ψ G hG μ p` whenever `p.natDegree ≤ m`. -/
theorem seriesPolyInv_eq_sum_of_natDegree_le (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ)
    {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    seriesPolyInv ψ G hG μ p =
      ∑ i ∈ Finset.range (m + 1),
        (PowerSeries.coeff i (taylorSeries ψ)⁻¹ * μ ^ i) • (G ^ i) p := by
  rw [seriesPolyInv_def, seriesPolyEval_eq_sum_of_natDegree_le G hG _ hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_comm]

/-- `seriesPolyInv ψ G hG μ` never increases polynomial degree. -/
theorem natDegree_seriesPolyInv_le (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ) (p : Polynomial ℂ) :
    (seriesPolyInv ψ G hG μ p).natDegree ≤ p.natDegree :=
  natDegree_seriesPolyEval_le G hG _ p

/-- Any two operators `seriesPolyInv ψ G hG μ₁` and `seriesPolyInv ψ G hG μ₂` commute. -/
theorem seriesPolyInv_comm (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ₁ μ₂ : ℂ) :
    (seriesPolyInv ψ G hG μ₁).comp (seriesPolyInv ψ G hG μ₂) =
      (seriesPolyInv ψ G hG μ₂).comp (seriesPolyInv ψ G hG μ₁) := by
  simp only [seriesPolyInv_def, ← Module.End.mul_eq_comp, ← map_mul, mul_comm]

/-- `seriesPolyInv ψ G hG μ` commutes with `G`. -/
theorem seriesPolyInv_comp_G (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ) :
    (seriesPolyInv ψ G hG μ).comp G = G.comp (seriesPolyInv ψ G hG μ) := by
  rw [seriesPolyInv_def]
  conv_lhs => rhs; rw [← seriesPolyEval_X G hG]
  conv_rhs => lhs; rw [← seriesPolyEval_X G hG]
  simp only [← Module.End.mul_eq_comp, ← map_mul, mul_comm]

private lemma sum_taylorCoeff_mul_pow_smul_eq (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℂ)
    {m : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ m) :
    (∑ k ∈ Finset.range (m + 1), (taylorCoeff ψ k * μ ^ k) • (G ^ k)) q =
      seriesPolyEval G hG (PowerSeries.rescale μ (taylorSeries ψ)) q := by
  rw [seriesPolyEval_eq_sum_of_natDegree_le G hG _ hq, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, PowerSeries.coeff_rescale, coeff_taylorSeries, mul_comm]

/-- Right-inverse identity on polynomials: when `extend ψ 0 ≠ 0` and `p.natDegree ≤ m`,
applying `∑ k ∈ range (m + 1), (taylorCoeff ψ k * μ ^ k) • (G ^ k)` after `seriesPolyInv`
returns `p`. -/
theorem polySeriesEval_comp_seriesPolyInv {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hψ0 : extend ψ 0 ≠ 0) {G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℂ) {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    (∑ k ∈ Finset.range (m + 1), (taylorCoeff ψ k * μ ^ k) • (G ^ k))
      (seriesPolyInv ψ G hG μ p) = p := by
  have hdeg : (seriesPolyInv ψ G hG μ p).natDegree ≤ m :=
    (natDegree_seriesPolyInv_le ψ G hG μ p).trans hp
  rw [sum_taylorCoeff_mul_pow_smul_eq ψ G hG μ hdeg, seriesPolyInv_def, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul, PowerSeries.mul_inv_cancel (taylorSeries ψ)
      (by simpa only [constantCoeff_taylorSeries] using hψ0), map_one, map_one,
    one_apply_eq_self]

/-- Left-inverse identity on polynomials: when `extend ψ 0 ≠ 0` and `p.natDegree ≤ m`,
applying `seriesPolyInv` after `∑ k ∈ range (m + 1), (taylorCoeff ψ k * μ ^ k) • (G ^ k)`
returns `p`. -/
theorem seriesPolyInv_comp_polySeriesEval {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hψ0 : extend ψ 0 ≠ 0) {G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℂ) {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    seriesPolyInv ψ G hG μ
      ((∑ k ∈ Finset.range (m + 1), (taylorCoeff ψ k * μ ^ k) • (G ^ k)) p) = p := by
  rw [sum_taylorCoeff_mul_pow_smul_eq ψ G hG μ hp, seriesPolyInv_def, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul, PowerSeries.inv_mul_cancel (taylorSeries ψ)
      (by simpa only [constantCoeff_taylorSeries] using hψ0), map_one, map_one,
    one_apply_eq_self]

private lemma clm_pow_ofPoly {G_op : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ]
    holomorphicFunctions (⊤ : Opens ℂ)} {G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hGop : ∀ p, G_op (ofPoly p) = ofPoly (G p)) (k : ℕ) (p : Polynomial ℂ) :
    (G_op ^ k) (ofPoly p) = ofPoly ((G ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      mul_apply_eq_comp, ih, hGop]

private lemma clm_smul_pow (c : ℂ)
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (k : ℕ) :
    (c • G) ^ k = c ^ k • G ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ContinuousLinearMap.mul_def, ih,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      ← ContinuousLinearMap.mul_def]

/-- Bridge to `HasSeriesOpEval` on `H(ℂ)`: if `G_op` restricts to `G` on `ofPoly`,
`HasSeriesOpEval ψ (μ • G_op) L`, and `extend ψ 0 ≠ 0`, then `L` is right-inverted on `ofPoly p`
by `ofPoly (seriesPolyInv ψ G hG μ p)`. -/
theorem hasSeriesOpEval_ofPoly_seriesPolyInv {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hψ0 : extend ψ 0 ≠ 0) {G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    {G_op L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hGop : ∀ p, G_op (ofPoly p) = ofPoly (G p)) {μ : ℂ}
    (hL : HasSeriesOpEval ψ (μ • G_op) L) (p : Polynomial ℂ) :
    L (ofPoly (seriesPolyInv ψ G hG μ p)) = ofPoly p := by
  let q : Polynomial ℂ := seriesPolyInv ψ G hG μ p
  have hnil : ((μ • G_op) ^ (q.natDegree + 1)) (ofPoly q) = 0 := by
    rw [clm_smul_pow, smul_apply, clm_pow_ofPoly hGop,
      pow_eq_zero_of_natDegree_lt hG (Nat.lt_succ_self _), map_zero, smul_zero]
  rw [hL.apply_of_pow_eq_zero hnil]
  have hsum : ∑ k ∈ Finset.range (q.natDegree + 1),
      taylorCoeff ψ k • ((μ • G_op) ^ k) (ofPoly q) =
      ofPoly ((∑ k ∈ Finset.range (q.natDegree + 1),
        (taylorCoeff ψ k * μ ^ k) • (G ^ k)) q) := by
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, clm_smul_pow, smul_apply, clm_pow_ofPoly hGop, smul_smul, map_smul]
  rw [hsum]
  dsimp only [q]
  rw [sum_taylorCoeff_mul_pow_smul_eq ψ G hG μ le_rfl, seriesPolyInv_def, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul, PowerSeries.mul_inv_cancel (taylorSeries ψ)
      (by simpa only [constantCoeff_taylorSeries] using hψ0), map_one, map_one,
    one_apply_eq_self]

private lemma inv_taylorSeries_eq_smul (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (hψ0 : extend ψ 0 ≠ 0) :
    (taylorSeries ψ)⁻¹ = PowerSeries.C (extend ψ 0)⁻¹ *
      (PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹) := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hψ0, map_one, one_mul]

/-- Explicit power formula for `(seriesPolyInv ψ G hG μ ^ n) p` when `extend ψ 0 ≠ 0` and
`p.natDegree ≤ m`. -/
theorem seriesPolyInv_pow_eq {ψ : holomorphicFunctions (⊤ : Opens ℂ)} (hψ0 : extend ψ 0 ≠ 0)
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℂ) (n : ℕ) {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    (seriesPolyInv ψ G hG μ ^ n) p =
      (extend ψ 0)⁻¹ ^ n •
        (p + ∑ i ∈ Finset.Icc 1 m,
          (PowerSeries.coeff i ((PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹) ^ n) * μ ^ i) •
            (G ^ i) p) := by
  let F : PowerSeries ℂ := PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹
  have hpow : seriesPolyInv ψ G hG μ ^ n =
      (extend ψ 0)⁻¹ ^ n • seriesPolyEval G hG (PowerSeries.rescale μ (F ^ n)) := by
    rw [seriesPolyInv_def, ← map_pow]
    nth_rw 1 [inv_taylorSeries_eq_smul ψ hψ0]
    rw [map_mul, mul_pow, PowerSeries.rescale_C, ← map_pow PowerSeries.C,
      ← PowerSeries.smul_eq_C_mul, map_smul, map_pow (PowerSeries.rescale μ)]
  rw [hpow, LinearMap.smul_apply, seriesPolyEval_eq_sum_of_natDegree_le G hG _ hp,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  simp only [Nat.succ_eq_add_one, zero_add]
  rw [show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from by ext; simp]
  congr 1
  have h0 : PowerSeries.coeff 0 (PowerSeries.rescale μ (F ^ n)) • (G ^ 0) p = p := by
    have hF0 : PowerSeries.constantCoeff F = 1 := by
      simp [F, mul_inv_cancel₀ hψ0]
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, pow_zero, one_apply_eq_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hF0, one_pow, one_smul]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_comm]

/-- Polynomial-in-`n` upper bound for the coefficients of
`(C (extend ψ 0) * (taylorSeries ψ)⁻¹) ^ n` up to degree `m`. -/
theorem exists_bound_coeff_normSeriesInvPow {ψ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hψ0 : extend ψ 0 ≠ 0) (m : ℕ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ i ∈ Finset.Icc 1 m,
      ‖PowerSeries.coeff i ((PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹) ^ n)‖ <
        C * (n : ℝ) ^ m := by
  let q : Polynomial ℂ := PowerSeries.trunc (m + 1) (taylorSeries ψ)
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa [q, PowerSeries.coeff_trunc, taylorCoeff_apply_zero] using hψ0
  have hdeg : q.natDegree ≤ m :=
    Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt (taylorSeries ψ) m)
  obtain ⟨r, hr, hbound⟩ := PowerSeries.exists_bound_coeff_inv_pow_poly q hq0
  have heq : ∀ k ≤ m,
      PowerSeries.coeff k (taylorSeries ψ) = PowerSeries.coeff k (q : PowerSeries ℂ) :=
    fun k hk ↦ by simp [q, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hk]
  let d : ℕ := max m 1
  have hd1 : 1 ≤ d := le_max_right m 1
  let C : ℝ := (r * d) ^ m + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun n hn i hi ↦ ?_⟩
  have him : i ≤ m := (Finset.mem_Icc.mp hi).2
  have hcoeff_eq :
      PowerSeries.coeff i ((PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹) ^ n) =
        PowerSeries.coeff i ((PowerSeries.C (q.coeff 0) * (q : PowerSeries ℂ)⁻¹) ^ n) := by
    have hq0_eq : q.coeff 0 = extend ψ 0 := by
      simp [q, PowerSeries.coeff_trunc, taylorCoeff_apply_zero]
    rw [hq0_eq, mul_pow, mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul]
    congr 1
    exact PowerSeries.coeff_inv_pow_eq_of_eq_le heq n i him
  have hdn : 1 ≤ d * n := Nat.mul_pos hd1 hn
  have hchoose : Nat.choose (q.natDegree * n + i - 1) i ≤ (d * n) ^ i := by
    have hmul : q.natDegree * n ≤ d * n :=
      Nat.mul_le_mul_right n (hdeg.trans (le_max_left m 1))
    have hle1 : q.natDegree * n + i - 1 ≤ (d * n - 1) + i := by omega
    calc
      Nat.choose (q.natDegree * n + i - 1) i ≤ Nat.choose ((d * n - 1) + i) i :=
        Nat.choose_le_choose i hle1
      _ ≤ ((d * n - 1) + 1) ^ i := Nat.choose_add_le_add_one_pow (d * n - 1) i
      _ = (d * n) ^ i := by rw [Nat.sub_add_cancel hdn]
  have hrdn : 1 ≤ r * (d * n) := by
    have hdnr : (1 : ℝ) ≤ d * n := by exact_mod_cast hdn
    exact one_le_mul_of_one_le_of_one_le hr hdnr
  have hnm : (1 : ℝ) ≤ (n : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hn)
  calc
    ‖PowerSeries.coeff i ((PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹) ^ n)‖
      = ‖PowerSeries.coeff i ((PowerSeries.C (q.coeff 0) * (q : PowerSeries ℂ)⁻¹) ^ n)‖ := by
        rw [hcoeff_eq]
    _ ≤ r ^ i * (Nat.choose (q.natDegree * n + i - 1) i : ℝ) := hbound n hn i
    _ ≤ r ^ i * ((d * n : ℕ) : ℝ) ^ i :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) (pow_nonneg (zero_le_one.trans hr) i)
    _ = (r * (d * n)) ^ i := by
        rw [Nat.cast_mul, ← mul_pow]
    _ ≤ (r * (d * n)) ^ m := pow_le_pow_right₀ hrdn him
    _ = (r * d) ^ m * (n : ℝ) ^ m := by
        rw [← mul_assoc, mul_pow]
    _ < C * (n : ℝ) ^ m := by
        dsimp only [C]
        nlinarith

/-- Degree bound for a finite product of `seriesPolyInv` operators. -/
theorem natDegree_prod_seriesPolyInv_le (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℕ → ℂ) (n : ℕ) (p : Polynomial ℂ) :
    (((List.range n).map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p).natDegree ≤ p.natDegree := by
  have hlist : ∀ L : List ℕ,
      ((L.map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p).natDegree ≤ p.natDegree := by
    intro L
    induction L generalizing p with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact (natDegree_seriesPolyInv_le ψ G hG (μ a) _).trans (ih p)
  exact hlist (List.range n)

private lemma list_prod_seriesPolyInv_eq (ψ : holomorphicFunctions (⊤ : Opens ℂ))
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree) (μ : ℕ → ℂ) (L : List ℕ) :
    (L.map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod =
      seriesPolyEval G hG (L.map fun j ↦ PowerSeries.rescale (μ j) (taylorSeries ψ)⁻¹).prod := by
  have hmap := map_list_prod (seriesPolyEval G hG)
    (L.map fun j ↦ PowerSeries.rescale (μ j) (taylorSeries ψ)⁻¹)
  simpa [List.map_map, Function.comp_def, seriesPolyInv_def] using hmap.symm

private lemma list_range_prod_eq_finset_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ih, Finset.prod_range_succ]

/-- Explicit expansion of `((List.range n).map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p`
for `p.natDegree ≤ d`. -/
theorem prod_seriesPolyInv_eq {ψ : holomorphicFunctions (⊤ : Opens ℂ)} (hψ0 : extend ψ 0 ≠ 0)
    (G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℕ → ℂ) (n : ℕ) {d : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ d) :
    ((List.range n).map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p =
      (extend ψ 0)⁻¹ ^ n •
        ∑ i ∈ Finset.range (d + 1),
          PowerSeries.coeff i (∏ j ∈ Finset.range n,
            PowerSeries.rescale (μ j) (PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹)) •
              (G ^ i) p := by
  let F : PowerSeries ℂ := PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹
  have hprod_ps :
      ∏ j ∈ Finset.range n, PowerSeries.rescale (μ j) (taylorSeries ψ)⁻¹ =
        (extend ψ 0)⁻¹ ^ n • ∏ j ∈ Finset.range n, PowerSeries.rescale (μ j) F := by
    have hfac : ∀ j, PowerSeries.rescale (μ j) (taylorSeries ψ)⁻¹ =
        PowerSeries.C (extend ψ 0)⁻¹ * PowerSeries.rescale (μ j) F := fun j ↦ by
      nth_rw 1 [inv_taylorSeries_eq_smul ψ hψ0]
      rw [map_mul, PowerSeries.rescale_C]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← map_pow PowerSeries.C, ← PowerSeries.smul_eq_C_mul]
  rw [list_prod_seriesPolyInv_eq, list_range_prod_eq_finset_prod, hprod_ps, map_smul,
    LinearMap.smul_apply, seriesPolyEval_eq_sum_of_natDegree_le G hG _ hp]

/-- Exponential-polynomial coefficient bound for the rescaled product arising in
`prod_seriesPolyInv_eq`, uniform over all sequences `μ : ℕ → ℂ` with `∀ j, ‖μ j‖ ≤ 1`. -/
theorem exists_bound_prod_seriesPolyInv_coeff (ψ : holomorphicFunctions (⊤ : Opens ℂ)) (d : ℕ) :
    ∃ α : ℝ, 1 ≤ α ∧
      ∀ (μ : ℕ → ℂ), (∀ j, ‖μ j‖ ≤ 1) → ∀ n : ℕ, 1 ≤ n → ∀ i ≤ d,
        ‖PowerSeries.coeff i (∏ j ∈ Finset.range n,
          PowerSeries.rescale (μ j) (PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹))‖ ≤
            (n : ℝ) ^ d * α ^ d ∧
        ‖PowerSeries.coeff i (∏ j ∈ Finset.range n,
          PowerSeries.rescale (μ j) (PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹))‖ ≤
            (Real.exp d * α ^ d) ^ n := by
  let F : PowerSeries ℂ := PowerSeries.C (extend ψ 0) * (taylorSeries ψ)⁻¹
  let α : ℝ := 1 + ∑ k ∈ Finset.range (d + 1), ‖PowerSeries.coeff k F‖
  have hα1 : 1 ≤ α := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hF : ∀ k ≤ d, ‖PowerSeries.coeff k F‖ ≤ α ^ k := fun k hk ↦ by
    have hk_mem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle1 : ‖PowerSeries.coeff k F‖ ≤ α := by
      have hsingle : ‖PowerSeries.coeff k F‖ ≤
          ∑ j ∈ Finset.range (d + 1), ‖PowerSeries.coeff j F‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖PowerSeries.coeff j F‖)
          (fun _ _ ↦ norm_nonneg _) hk_mem
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · by_cases hψ0 : extend ψ 0 = 0
      · simp [F, hψ0]
      · simp [F, mul_inv_cancel₀ hψ0]
    · exact hle1.trans (le_self_pow₀ hα1 hk0.ne')
  refine ⟨α, hα1, fun μ hμ n hn i hi ↦ ?_⟩
  have h1 := PowerSeries.norm_coeff_prod_rescale_le hα1 hF hμ hn hi
  refine ⟨h1, h1.trans ?_⟩
  have hn_exp : (n : ℝ) ≤ Real.exp n := (lt_add_one (n : ℝ)).le.trans (Real.add_one_le_exp n)
  have hpow_exp : (n : ℝ) ^ d ≤ (Real.exp d) ^ n := by
    calc
      (n : ℝ) ^ d ≤ (Real.exp n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_exp d
      _ = Real.exp ((d : ℝ) * n) := by rw [← Real.exp_nat_mul, mul_comm]
      _ = (Real.exp d) ^ n := by rw [← Real.exp_nat_mul, mul_comm]
  have hpow_α : α ^ d ≤ (α ^ d) ^ n := by
    have hαd : 1 ≤ α ^ d := one_le_pow₀ hα1
    exact le_self_pow₀ hαd (by omega)
  calc
    (n : ℝ) ^ d * α ^ d ≤ (Real.exp d) ^ n * (α ^ d) ^ n :=
      mul_le_mul hpow_exp hpow_α (pow_nonneg (zero_le_one.trans hα1) d)
        (pow_nonneg (Real.exp_nonneg d) n)
    _ = (Real.exp d * α ^ d) ^ n := (mul_pow (Real.exp d) (α ^ d) n).symm

/-- Inverse identity for finite products of truncated series operators and `seriesPolyInv` on
polynomials of degree `≤ d`. -/
theorem prod_polySeriesEval_comp_prod_seriesPolyInv
    {ψ : holomorphicFunctions (⊤ : Opens ℂ)} (hψ0 : extend ψ 0 ≠ 0)
    {G : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (hG : ∀ p : Polynomial ℂ, p ≠ 0 → (G p).degree < p.degree)
    (μ : ℕ → ℂ) (n : ℕ) {d : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ d) :
    ((List.range n).map fun j ↦
        ∑ k ∈ Finset.range (d + 1), (taylorCoeff ψ k * μ j ^ k) • G ^ k).prod
      (((List.range n).map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p) = p := by
  have hprod_eval : ∀ (L : List ℕ) {q : Polynomial ℂ}, q.natDegree ≤ d →
      (L.map fun j ↦
          ∑ k ∈ Finset.range (d + 1), (taylorCoeff ψ k * μ j ^ k) • G ^ k).prod q =
        seriesPolyEval G hG (L.map fun j ↦ PowerSeries.rescale (μ j) (taylorSeries ψ)).prod q := by
    intro L
    induction L with
    | nil =>
      intro q _
      simp
    | cons a as ih =>
      intro q hq
      have hdeg_tail : ((as.map fun j ↦
          ∑ k ∈ Finset.range (d + 1), (taylorCoeff ψ k * μ j ^ k) • G ^ k).prod q).natDegree ≤
          d := by
        rw [ih hq]
        exact (natDegree_seriesPolyEval_le G hG _ q).trans hq
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih hq] at hdeg_tail ⊢
      rw [sum_taylorCoeff_mul_pow_smul_eq ψ G hG (μ a) hdeg_tail, ← mul_apply_eq_comp, ← map_mul]
  have hdeg_inv : (((List.range n).map fun j ↦ seriesPolyInv ψ G hG (μ j)).prod p).natDegree ≤
      d :=
    (natDegree_prod_seriesPolyInv_le ψ G hG μ n p).trans hp
  rw [hprod_eval (List.range n) hdeg_inv, list_prod_seriesPolyInv_eq, ← mul_apply_eq_comp,
    ← map_mul, list_range_prod_eq_finset_prod, list_range_prod_eq_finset_prod,
    ← Finset.prod_mul_distrib]
  have hunit : ∏ j ∈ Finset.range n,
      PowerSeries.rescale (μ j) (taylorSeries ψ) *
        PowerSeries.rescale (μ j) (taylorSeries ψ)⁻¹ = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      rw [← map_mul, PowerSeries.mul_inv_cancel (taylorSeries ψ)
        (by simpa only [constantCoeff_taylorSeries] using hψ0), map_one]
  rw [hunit, map_one, one_apply_eq_self]

end SeriesPolyInv

/-! ### Section 3: Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness for `seriesPolyInv`: for `ψ = ofPoly (1 + Polynomial.X)` and
`G = Polynomial.derivative`, `seriesPolyInv ψ Polynomial.derivative hG μ Polynomial.X` equals
`Polynomial.X - Polynomial.C μ`. -/
theorem seriesPolyInv_one_add_X_derivative (μ : ℂ) :
    seriesPolyInv (ofPoly (1 + Polynomial.X)) Polynomial.derivative
      (fun _ hp ↦ Polynomial.degree_derivative_lt hp) μ Polynomial.X =
      Polynomial.X - Polynomial.C μ := by
  have hinv : (taylorSeries (ofPoly (1 + Polynomial.X)))⁻¹ =
      PowerSeries.mk fun n ↦ (-1 : ℂ) ^ n := by
    refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr ?_
    rw [taylorSeries_ofPoly, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mk_neg_one_pow_mul_one_add_eq_one ℂ
  rw [seriesPolyInv_apply, Polynomial.natDegree_X, Finset.sum_range_succ,
    Finset.sum_range_one, hinv]
  simp [Polynomial.smul_eq_C_mul, sub_eq_add_neg]

/-- Concrete witness for `hasSeriesOpEval_ofPoly_seriesPolyInv`: `derivOp` restricts to
`Polynomial.derivative` on `ofPoly`, `ContinuousLinearMap.id ℂ _ + μ • derivOp` evaluates
`ofPoly (1 + Polynomial.X)` at `μ • derivOp`, and acts on `ofPoly (Polynomial.X - Polynomial.C μ)`
to return `ofPoly Polynomial.X`. -/
theorem hasSeriesOpEval_one_add_X_derivOp_witness (μ : ℂ) :
    (ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) + μ • derivOp)
      (ofPoly (Polynomial.X - Polynomial.C μ)) = ofPoly Polynomial.X := by
  have hψ0 : extend (ofPoly (1 + Polynomial.X)) 0 ≠ 0 := by simp
  have hL : HasSeriesOpEval (ofPoly (1 + Polynomial.X)) (μ • derivOp)
      (ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) + μ • derivOp) := by
    rw [map_add, map_one]
    exact hasSeriesOpEval_add (hasSeriesOpEval_one (μ • derivOp))
      (hasSeriesOpEval_ofPoly_X (μ • derivOp))
  have hres := hasSeriesOpEval_ofPoly_seriesPolyInv hψ0
    (fun _ hp ↦ Polynomial.degree_derivative_lt hp) derivOp_ofPoly hL Polynomial.X
  rwa [seriesPolyInv_one_add_X_derivative μ] at hres

end Witnesses

end TauCeti.HolomorphicFunctions
