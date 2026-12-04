module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Lauricella's Hypergeometric Series of Type A and Incomplete Gamma Laplace Integrals

This module defines Lauricella's multiple hypergeometric series $F_A$ over an arbitrary finite
index type (`Srivastava & Karlsson 1985, §1.4, Eq. (1.4.1)`) and establishes its analytic theory
on the open $\ell^1$-ball together with its Euler–Laplace integral representation via finite
products of regularized lower incomplete Gamma functions (`Srivastava & Karlsson 1985, §9.4`):

1. **Definitions and algebraic API**: the multi-index summand `Real.lauricellaFATerm` and series
   `Real.lauricellaFA`, behavior at the zero multi-index, on empty index types, at the origin,
   under index equivalences, and nonnegativity for nonnegative parameters and arguments.
2. **Convergence on $\sum_i |x_i| < 1$ and closed-form reduction**: absolute summability on the
   open $\ell^1$-ball (`Real.summable_lauricellaFATerm`), divergence on the boundary/exterior
   $\sum_i x_i \ge 1$ for unit parameters (`Real.not_summable_lauricellaFATerm_of_one_le`), and the
   binomial evaluation $F_A(a; c; c; x) = (1 - \sum_i x_i)^{-a}$
   (`Real.lauricellaFA_eq_one_sub_sum_rpow_neg`).
3. **Incomplete Gamma power series and Laplace integral**: the series expansion
   $P(s, x) = e^{-x} \sum_{w=0}^\infty x^{s+w} / \Gamma(s + w + 1)$ (`Abramowitz & Stegun 6.5.29`,
   `Real.hasSum_regularizedGamma_series`, `Real.regularizedGamma_eq_exp_mul_tsum`) and the
   Euler–Laplace integral evaluation `Real.integral_rpow_exp_mul_prod_regularizedGamma`.

## Main declarations

* `Real.lauricellaFATerm`, `Real.lauricellaFA`: Lauricella $F_A$ multi-index term and series.
* `Real.lauricellaFATerm_def`, `Real.lauricellaFATerm_zero`, `Real.lauricellaFATerm_comp_equiv`,
  `Real.lauricellaFATerm_nonneg`, `Real.lauricellaFA_def`, `Real.lauricellaFA_of_isEmpty`,
  `Real.lauricellaFA_zero`, `Real.lauricellaFA_comp_equiv`, `Real.lauricellaFA_nonneg`: algebraic
  and order API for $F_A$.
* `Real.summable_lauricellaFATerm`, `Real.not_summable_lauricellaFATerm_of_one_le`: sharp $\ell^1$
  convergence domain $\sum_i |x_i| < 1$.
* `Real.lauricellaFA_eq_one_sub_sum_rpow_neg`: closed-form binomial identity when $b = c$.
* `Real.hasSum_regularizedGamma_series`, `Real.regularizedGamma_eq_exp_mul_tsum`: exponential
  power-series expansion of `TauCeti.regularizedGamma`.
* `Real.integral_rpow_exp_mul_prod_regularizedGamma`: Euler–Laplace integral of a product of
  regularized incomplete Gamma functions in terms of `Real.lauricellaFA`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Topology

namespace Real

/-! ### Private Pochhammer, Gamma, and homogeneous-shell helpers -/

private lemma ascPochhammer_eval_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ascPochhammer_eval_mono (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_eval_nonneg (hu.trans huv))

private lemma abs_ascPochhammer_eval_le (n : ℕ) (a : ℝ) :
    |(ascPochhammer ℝ n).eval a| ≤ (ascPochhammer ℝ n).eval |a| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    have h1 : |a + (n : ℝ)| ≤ |a| + (n : ℝ) := (abs_add_le a n).trans_eq (by rw [hn])
    exact mul_le_mul ih h1 (abs_nonneg _) (ascPochhammer_eval_nonneg (abs_nonneg a))

private lemma ascPochhammer_eval_add_nat (m n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + n)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + m) := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_le_pow (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (ascPochhammer ℝ N).eval u ≤ (u + (N : ℝ)) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    have hbase : u + (N : ℝ) ≤ u + ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : (u + (N : ℝ)) ^ N ≤ (u + ((N + 1 : ℕ) : ℝ)) ^ N :=
      pow_le_pow_left₀ (by positivity) hbase N
    exact mul_le_mul (ih.trans hpow) hbase (by positivity) (by positivity)

private lemma exists_abs_ascPochhammer_div_le (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ k : ℕ,
      |(ascPochhammer ℝ k).eval b / (ascPochhammer ℝ k).eval c| ≤ K * ((k : ℝ) + 1) ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt |b|
  have hbc : |b| ≤ c + (N : ℝ) := by linarith
  have hcN_pos : 0 < (ascPochhammer ℝ N).eval c := ascPochhammer_eval_pos hc
  refine ⟨(c + (N : ℝ) + 1) ^ N / (ascPochhammer ℝ N).eval c, N, by positivity, fun k ↦ ?_⟩
  have hck_pos : 0 < (ascPochhammer ℝ k).eval c := ascPochhammer_eval_pos hc
  rw [abs_div, abs_of_pos hck_pos]
  have hstep1 : |(ascPochhammer ℝ k).eval b| ≤ (ascPochhammer ℝ k).eval (c + (N : ℝ)) :=
    (abs_ascPochhammer_eval_le k b).trans (ascPochhammer_eval_mono k (abs_nonneg b) hbc)
  have hshift : (ascPochhammer ℝ N).eval c * (ascPochhammer ℝ k).eval (c + (N : ℝ)) =
      (ascPochhammer ℝ k).eval c * (ascPochhammer ℝ N).eval (c + (k : ℝ)) := by
    rw [← ascPochhammer_eval_add_nat N k c, Nat.add_comm N k, ascPochhammer_eval_add_nat k N c]
  have hstep2 : (ascPochhammer ℝ N).eval (c + (k : ℝ)) ≤
      (c + (N : ℝ) + 1) ^ N * ((k : ℝ) + 1) ^ N := by
    have hlin : c + (k : ℝ) + (N : ℝ) ≤ (c + (N : ℝ) + 1) * ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    calc (ascPochhammer ℝ N).eval (c + (k : ℝ))
        ≤ (c + (k : ℝ) + (N : ℝ)) ^ N := ascPochhammer_eval_le_pow N (by positivity)
      _ ≤ ((c + (N : ℝ) + 1) * ((k : ℝ) + 1)) ^ N := pow_le_pow_left₀ (by positivity) hlin N
      _ = (c + (N : ℝ) + 1) ^ N * ((k : ℝ) + 1) ^ N := mul_pow _ _ N
  rw [div_le_iff₀ hck_pos]
  calc |(ascPochhammer ℝ k).eval b|
      ≤ (ascPochhammer ℝ k).eval (c + (N : ℝ)) := hstep1
    _ = (ascPochhammer ℝ k).eval c * (ascPochhammer ℝ N).eval (c + (k : ℝ)) /
          (ascPochhammer ℝ N).eval c := by
        rw [eq_div_iff hcN_pos.ne', mul_comm _ ((ascPochhammer ℝ N).eval c), hshift]
    _ ≤ (ascPochhammer ℝ k).eval c * ((c + (N : ℝ) + 1) ^ N * ((k : ℝ) + 1) ^ N) /
          (ascPochhammer ℝ N).eval c := by gcongr
    _ = (c + (N : ℝ) + 1) ^ N / (ascPochhammer ℝ N).eval c * ((k : ℝ) + 1) ^ N *
          (ascPochhammer ℝ k).eval c := by ring

private lemma Gamma_add_nat_eq_mul_ascPochhammer {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Gamma (x + (n : ℝ)) = Gamma x * (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) < x + (n : ℝ) := by positivity
    calc Gamma (x + ((n + 1 : ℕ) : ℝ))
        = Gamma ((x + (n : ℝ)) + 1) := by push_cast; ring_nf
      _ = (x + (n : ℝ)) * Gamma (x + (n : ℝ)) := Gamma_add_one hpos.ne'
      _ = Gamma x * ((ascPochhammer ℝ n).eval x * (x + (n : ℝ))) := by rw [ih]; ring
      _ = Gamma x * (ascPochhammer ℝ (n + 1)).eval x := by rw [ascPochhammer_succ_eval]

private lemma sum_biUnion_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℕ) → ℝ) (t : Finset ℕ) :
    ∑ w ∈ t.biUnion (piAntidiag (univ : Finset ι)), g w =
      ∑ m ∈ t, ∑ w ∈ piAntidiag (univ : Finset ι) m, g w := by
  refine sum_biUnion fun m₁ _ m₂ _ hne ↦ disjoint_left.mpr fun w hw1 hw2 ↦ ?_
  rw [mem_piAntidiag] at hw1 hw2
  exact hne (hw1.1.symm.trans hw2.1)

private lemma subset_biUnion_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Finset (ι → ℕ)) :
    u ⊆ (u.image (fun w ↦ ∑ i, w i)).biUnion (piAntidiag (univ : Finset ι)) := by
  intro w hw
  rw [mem_biUnion]
  exact ⟨∑ i, w i, mem_image_of_mem _ hw, mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ mem_univ _⟩⟩

private lemma summable_of_summable_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℕ) → ℝ} (hg : ∀ w, 0 ≤ g w)
    (hS : Summable fun m : ℕ ↦ ∑ w ∈ piAntidiag (univ : Finset ι) m, g w) :
    Summable g := by
  refine summable_of_sum_le hg (c := ∑' m : ℕ, ∑ w ∈ piAntidiag (univ : Finset ι) m, g w)
    fun u ↦ ?_
  calc ∑ w ∈ u, g w
      ≤ ∑ w ∈ (u.image (fun w ↦ ∑ i, w i)).biUnion (piAntidiag (univ : Finset ι)), g w :=
        sum_le_sum_of_subset_of_nonneg (subset_biUnion_piAntidiag u) fun w _ _ ↦ hg w
    _ = ∑ m ∈ u.image (fun w ↦ ∑ i, w i), ∑ w ∈ piAntidiag (univ : Finset ι) m, g w :=
        sum_biUnion_piAntidiag g _
    _ ≤ ∑' m : ℕ, ∑ w ∈ piAntidiag (univ : Finset ι) m, g w :=
        hS.sum_le_tsum _ fun m _ ↦ sum_nonneg fun w _ ↦ hg w

private lemma summable_piAntidiag_of_summable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℕ) → ℝ} (hg : ∀ w, 0 ≤ g w) (hg_sum : Summable g) :
    Summable fun m : ℕ ↦ ∑ w ∈ piAntidiag (univ : Finset ι) m, g w := by
  refine summable_of_sum_le (fun m ↦ sum_nonneg fun w _ ↦ hg w) (c := ∑' w, g w) fun t ↦ ?_
  rw [← sum_biUnion_piAntidiag]
  exact hg_sum.sum_le_tsum _ fun w _ ↦ hg w

private lemma tsum_eq_tsum_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℕ) → ℝ} (hg : ∀ w, 0 ≤ g w)
    (hS : Summable fun m : ℕ ↦ ∑ w ∈ piAntidiag (univ : Finset ι) m, g w) :
    ∑' w, g w = ∑' m : ℕ, ∑ w ∈ piAntidiag (univ : Finset ι) m, g w := by
  have hg_sum : Summable g := summable_of_summable_piAntidiag hg hS
  apply le_antisymm
  · refine tsum_le_of_sum_le hg fun u ↦ ?_
    calc ∑ w ∈ u, g w
        ≤ ∑ w ∈ (u.image (fun w ↦ ∑ i, w i)).biUnion (piAntidiag (univ : Finset ι)), g w :=
          sum_le_sum_of_subset_of_nonneg (subset_biUnion_piAntidiag u) fun w _ _ ↦ hg w
      _ = ∑ m ∈ u.image (fun w ↦ ∑ i, w i), ∑ w ∈ piAntidiag (univ : Finset ι) m, g w :=
          sum_biUnion_piAntidiag g _
      _ ≤ ∑' m : ℕ, ∑ w ∈ piAntidiag (univ : Finset ι) m, g w :=
          hS.sum_le_tsum _ fun m _ ↦ sum_nonneg fun w _ ↦ hg w
  · refine tsum_le_of_sum_le (fun m ↦ sum_nonneg fun w _ ↦ hg w) fun t ↦ ?_
    rw [← sum_biUnion_piAntidiag]
    exact hg_sum.sum_le_tsum _ fun w _ ↦ hg w

/-! ### Lauricella hypergeometric series of type A -/

/-- Multi-index series summand of Lauricella's hypergeometric function $F_A$ over a finite index
type $\iota$:
$$T_A(a; b; c; x; w)
  = \frac{(a)_{\sum_i w_i} \prod_i (b_i)_{w_i}}{\prod_i ((c_i)_{w_i} w_i!)} \prod_i x_i^{w_i}.$$ -/
def lauricellaFATerm {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ) (w : ι → ℕ) : ℝ :=
  ((ascPochhammer ℝ (∑ i, w i)).eval a * ∏ i, (ascPochhammer ℝ (w i)).eval (b i)) /
    (∏ i, (ascPochhammer ℝ (w i)).eval (c i) * ((w i).factorial : ℝ)) * ∏ i, x i ^ w i

/-- Unfolding identity for `Real.lauricellaFATerm`. -/
theorem lauricellaFATerm_def {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ) (w : ι → ℕ) :
    lauricellaFATerm a b c x w =
      ((ascPochhammer ℝ (∑ i, w i)).eval a * ∏ i, (ascPochhammer ℝ (w i)).eval (b i)) /
        (∏ i, (ascPochhammer ℝ (w i)).eval (c i) * ((w i).factorial : ℝ)) * ∏ i, x i ^ w i := by
  rfl

@[simp]
theorem lauricellaFATerm_zero {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ) :
    lauricellaFATerm a b c x 0 = 1 := by
  simp [lauricellaFATerm_def]

/-- Lauricella's multiple hypergeometric series of type $A$,
$F_A(a; b; c; x) = \sum_{w : \iota \to \mathbb{N}} T_A(a; b; c; x; w)$. -/
def lauricellaFA {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ) : ℝ :=
  ∑' w : ι → ℕ, lauricellaFATerm a b c x w

/-- Unfolding identity for `Real.lauricellaFA`. -/
theorem lauricellaFA_def {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ) :
    lauricellaFA a b c x = ∑' w : ι → ℕ, lauricellaFATerm a b c x w := by
  rfl

@[simp]
theorem lauricellaFA_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (a : ℝ) (b c x : ι → ℝ) :
    lauricellaFA a b c x = 1 := by
  rw [lauricellaFA_def, tsum_eq_single 0]
  · exact lauricellaFATerm_zero a b c x
  · intro w hw
    exact (hw (Subsingleton.elim w 0)).elim

@[simp]
theorem lauricellaFA_zero {ι : Type*} [Fintype ι] (a : ℝ) (b c : ι → ℝ) :
    lauricellaFA a b c 0 = 1 := by
  rw [lauricellaFA_def, tsum_eq_single 0]
  · exact lauricellaFATerm_zero a b c 0
  · intro w hw
    have hex : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have h0 : (∏ i : ι, (0 : ℝ) ^ w i) = 0 := prod_eq_zero (mem_univ i₀) (zero_pow hi₀)
    simp [lauricellaFATerm_def, h0]

/-- Invariance of `Real.lauricellaFATerm` under relabeling the finite index type along an
equivalence. -/
theorem lauricellaFATerm_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (a : ℝ) (b c x : ι₂ → ℝ) (w : ι₂ → ℕ) :
    lauricellaFATerm a (b ∘ e) (c ∘ e) (x ∘ e) (w ∘ e) = lauricellaFATerm a b c x w := by
  simp only [lauricellaFATerm_def, Function.comp_apply]
  have hsum : ∑ i : ι₁, w (e i) = ∑ j : ι₂, w j := Equiv.sum_comp e w
  have hb : ∏ i : ι₁, (ascPochhammer ℝ (w (e i))).eval (b (e i)) =
      ∏ j : ι₂, (ascPochhammer ℝ (w j)).eval (b j) :=
    Equiv.prod_comp e fun j ↦ (ascPochhammer ℝ (w j)).eval (b j)
  have hc : ∏ i : ι₁, (ascPochhammer ℝ (w (e i))).eval (c (e i)) * ((w (e i)).factorial : ℝ) =
      ∏ j : ι₂, (ascPochhammer ℝ (w j)).eval (c j) * ((w j).factorial : ℝ) :=
    Equiv.prod_comp e fun j ↦ (ascPochhammer ℝ (w j)).eval (c j) * ((w j).factorial : ℝ)
  have hx : ∏ i : ι₁, x (e i) ^ w (e i) = ∏ j : ι₂, x j ^ w j :=
    Equiv.prod_comp e fun j ↦ x j ^ w j
  rw [hsum, hb, hc, hx]

/-- Invariance of `Real.lauricellaFA` under relabeling the finite index type along an
equivalence. -/
theorem lauricellaFA_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (a : ℝ) (b c x : ι₂ → ℝ) :
    lauricellaFA a (b ∘ e) (c ∘ e) (x ∘ e) = lauricellaFA a b c x := by
  rw [lauricellaFA_def, lauricellaFA_def]
  let φ : (ι₂ → ℕ) ≃ (ι₁ → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  rw [← φ.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have hφ : φ w = w ∘ e := by ext i; simp [φ]
  rw [hφ, lauricellaFATerm_comp_equiv]

/-- Nonnegativity of `Real.lauricellaFATerm` for nonnegative upper parameters and arguments and
strictly positive lower parameters. -/
theorem lauricellaFATerm_nonneg {ι : Type*} [Fintype ι] {a : ℝ} {b c x : ι → ℝ} (ha : 0 ≤ a)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) (w : ι → ℕ) :
    0 ≤ lauricellaFATerm a b c x w := by
  rw [lauricellaFATerm_def]
  have h1 : 0 ≤ (ascPochhammer ℝ (∑ i, w i)).eval a := ascPochhammer_eval_nonneg ha
  have h2 : 0 ≤ ∏ i, (ascPochhammer ℝ (w i)).eval (b i) :=
    prod_nonneg fun i _ ↦ ascPochhammer_eval_nonneg (hb i)
  have h3 : 0 < ∏ i, (ascPochhammer ℝ (w i)).eval (c i) * ((w i).factorial : ℝ) :=
    prod_pos fun i _ ↦
      mul_pos (ascPochhammer_eval_pos (hc i)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h4 : 0 ≤ ∏ i, x i ^ w i := prod_nonneg fun i _ ↦ pow_nonneg (hx i) _
  positivity

/-- Nonnegativity of `Real.lauricellaFA` when $a \ge 0$, $b_i \ge 0$, $c_i > 0$, and $x_i \ge 0$
for all $i$. -/
theorem lauricellaFA_nonneg {ι : Type*} [Fintype ι] {a : ℝ} {b c x : ι → ℝ} (ha : 0 ≤ a)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ lauricellaFA a b c x :=
  tsum_nonneg fun w ↦ lauricellaFATerm_nonneg ha hb hc hx w

/-! ### Convergence on the open L¹-ball and closed-form reduction -/

private lemma lauricellaFATerm_eq_mul_multinomial {ι : Type*} [Fintype ι] (a : ℝ)
    (b c x : ι → ℝ) {w : ι → ℕ} {m : ℕ} (hw : ∑ i, w i = m) :
    lauricellaFATerm a b c x w =
      ((ascPochhammer ℝ m).eval a / (m.factorial : ℝ)) *
        (∏ i, (ascPochhammer ℝ (w i)).eval (b i) / (ascPochhammer ℝ (w i)).eval (c i)) *
        ((Nat.multinomial univ w : ℝ) * ∏ i, x i ^ w i) := by
  rw [lauricellaFATerm_def, hw, prod_mul_distrib, prod_div_distrib]
  have hmult : (∏ i : ι, ((w i).factorial : ℝ)) * (Nat.multinomial univ w : ℝ) =
      (m.factorial : ℝ) := by
    have hspec := Nat.multinomial_spec (univ : Finset ι) w
    rw [hw] at hspec
    exact_mod_cast hspec
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hp_ne : (∏ i : ι, ((w i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (w i))
  set A := (ascPochhammer ℝ m).eval a
  set Pb := ∏ i, (ascPochhammer ℝ (w i)).eval (b i)
  set Pc := ∏ i, (ascPochhammer ℝ (w i)).eval (c i)
  set Pf := ∏ i : ι, ((w i).factorial : ℝ)
  set Px := ∏ i, x i ^ w i
  set M := (Nat.multinomial univ w : ℝ)
  calc (A * Pb) / (Pc * Pf) * Px
      = (A * (Pb / Pc)) * (Px / Pf) := by ring
    _ = (A * (Pb / Pc)) * (M * Px / (Pf * M)) := by
        congr 1
        rw [mul_comm Pf M, mul_div_mul_left Px Pf]
        intro hM
        rw [hM, mul_zero] at hmult
        exact hm_ne hmult.symm
    _ = (A / (m.factorial : ℝ)) * (Pb / Pc) * (M * Px) := by
        rw [hmult]
        ring

private lemma summable_add_one_pow_mul_geometric (D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ D * r ^ m) := by
  let s : ℝ := (r + 1) / 2
  have hs_def : s = (r + 1) / 2 := rfl
  have hs0 : 0 < s := by linarith [hs_def]
  have hs1 : ‖s‖ < 1 := by rw [Real.norm_of_nonneg hs0.le]; linarith [hs_def]
  have hrs : r ≤ s := by linarith [hs_def]
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ D * s ^ n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one D hs1)
  have hs_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ D * s ^ m) := by
    refine (hshift.mul_left s⁻¹).congr fun m ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ']
    calc s⁻¹ * (((m : ℝ) + 1) ^ D * (s * s ^ m))
        = (s⁻¹ * s) * (((m : ℝ) + 1) ^ D * s ^ m) := by ring
      _ = ((m : ℝ) + 1) ^ D * s ^ m := by rw [inv_mul_cancel₀ hs0.ne', one_mul]
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hs_sum
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrs m) (by positivity)

/-- Lauricella's hypergeometric series $F_A(a; b; c; x)$ converges absolutely on the open
$\ell^1$-ball $\sum_i |x_i| < 1$ whenever all denominator parameters satisfy $c_i > 0$. -/
theorem summable_lauricellaFATerm {ι : Type*} [Fintype ι] (a : ℝ) (b c x : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∑ i, |x i| < 1) :
    Summable (lauricellaFATerm a b c x) := by
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨K₀, N₀, hK₀, hbound₀⟩ := exists_abs_ascPochhammer_div_le a zero_lt_one
  choose K N hK hbound using fun i ↦ exists_abs_ascPochhammer_div_le (b i) (hc i)
  refine Summable.of_norm ?_
  refine summable_of_summable_piAntidiag (fun _ ↦ norm_nonneg _) ?_
  set C : ℝ := K₀ * ∏ i, K i
  set D : ℕ := N₀ + ∑ i, N i
  set r : ℝ := ∑ i, |x i|
  have hr0 : 0 ≤ r := sum_nonneg fun i _ ↦ abs_nonneg (x i)
  have hdom : Summable (fun m : ℕ ↦ C * (((m : ℝ) + 1) ^ D * r ^ m)) :=
    (summable_add_one_pow_mul_geometric D hr0 hx).mul_left C
  refine Summable.of_nonneg_of_le
    (fun m ↦ sum_nonneg fun w _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  have hterm : ∀ w ∈ piAntidiag (univ : Finset ι) m,
      ‖lauricellaFATerm a b c x w‖ ≤
        C * ((m : ℝ) + 1) ^ D * ((Nat.multinomial univ w : ℝ) * ∏ i, |x i| ^ w i) := by
    intro w hw
    have hwm : ∑ i, w i = m := (mem_piAntidiag.mp hw).1
    rw [Real.norm_eq_abs, lauricellaFATerm_eq_mul_multinomial a b c x hwm, abs_mul, abs_mul,
      abs_mul, abs_prod, abs_prod]
    have ha_le : |(ascPochhammer ℝ m).eval a / (m.factorial : ℝ)| ≤ K₀ * ((m : ℝ) + 1) ^ N₀ := by
      simpa only [ascPochhammer_eval_one] using hbound₀ m
    have hprod_le : ∏ i, |(ascPochhammer ℝ (w i)).eval (b i) /
          (ascPochhammer ℝ (w i)).eval (c i)| ≤
        (∏ i, K i) * ((m : ℝ) + 1) ^ (∑ i, N i) := by
      calc ∏ i, |(ascPochhammer ℝ (w i)).eval (b i) / (ascPochhammer ℝ (w i)).eval (c i)|
          ≤ ∏ i, (K i * (((w i : ℝ) + 1) ^ N i)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hbound i (w i)
        _ ≤ ∏ i, (K i * (((m : ℝ) + 1) ^ N i)) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ by have := hK i; positivity) fun i _ ↦ ?_
            have hwi : w i ≤ m := hwm ▸ single_le_sum (fun j _ ↦ Nat.zero_le (w j)) (mem_univ i)
            have hwir : (w i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hwi 1
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwir (N i)) (hK i)
        _ = (∏ i, K i) * ∏ i, ((m : ℝ) + 1) ^ N i := prod_mul_distrib
        _ = (∏ i, K i) * ((m : ℝ) + 1) ^ (∑ i, N i) := by rw [Finset.prod_pow_eq_pow_sum]
    have hmult_abs : |(Nat.multinomial univ w : ℝ)| = (Nat.multinomial univ w : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have hx_abs : (∏ i, |x i ^ w i|) = ∏ i, |x i| ^ w i :=
      prod_congr rfl fun i _ ↦ abs_pow (x i) (w i)
    rw [hmult_abs, hx_abs]
    have hmul : |(ascPochhammer ℝ m).eval a / (m.factorial : ℝ)| *
          (∏ i, |(ascPochhammer ℝ (w i)).eval (b i) / (ascPochhammer ℝ (w i)).eval (c i)|) ≤
        C * ((m : ℝ) + 1) ^ D := by
      calc |(ascPochhammer ℝ m).eval a / (m.factorial : ℝ)| *
            (∏ i, |(ascPochhammer ℝ (w i)).eval (b i) / (ascPochhammer ℝ (w i)).eval (c i)|)
          ≤ (K₀ * ((m : ℝ) + 1) ^ N₀) * ((∏ i, K i) * ((m : ℝ) + 1) ^ (∑ i, N i)) :=
            mul_le_mul ha_le hprod_le (prod_nonneg fun i _ ↦ abs_nonneg _) (by positivity)
        _ = C * ((m : ℝ) + 1) ^ D := by simp only [C, D, pow_add]; ring
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  calc ∑ w ∈ piAntidiag (univ : Finset ι) m, ‖lauricellaFATerm a b c x w‖
      ≤ ∑ w ∈ piAntidiag (univ : Finset ι) m,
          C * ((m : ℝ) + 1) ^ D * ((Nat.multinomial univ w : ℝ) * ∏ i, |x i| ^ w i) :=
        sum_le_sum hterm
    _ = C * ((m : ℝ) + 1) ^ D *
          ∑ w ∈ piAntidiag (univ : Finset ι) m,
            (Nat.multinomial univ w : ℝ) * ∏ i, |x i| ^ w i := by
        rw [← mul_sum]
    _ = C * (((m : ℝ) + 1) ^ D * r ^ m) := by
        rw [← sum_pow_eq_sum_piAntidiag univ (fun i ↦ |x i|) m]
        ring

/-- Boundary sharpness for `Real.summable_lauricellaFATerm`: if $x_i \ge 0$ and
$\sum_i x_i \ge 1$, then $T_A(1; \mathbf{1}; \mathbf{1}; x; \cdot)$ is not summable. -/
theorem not_summable_lauricellaFATerm_of_one_le {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : 1 ≤ ∑ i, x i) :
    ¬ Summable (lauricellaFATerm 1 (fun _ ↦ 1) (fun _ ↦ 1) x) := by
  let _ : DecidableEq ι := Classical.decEq ι
  intro hsum
  have hnonneg : ∀ w, 0 ≤ lauricellaFATerm 1 (fun _ ↦ 1) (fun _ ↦ 1) x w :=
    lauricellaFATerm_nonneg zero_le_one (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) hx0
  have hshell_sum : Summable fun m : ℕ ↦
      ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm 1 (fun _ ↦ 1) (fun _ ↦ 1) x w :=
    summable_piAntidiag_of_summable hnonneg hsum
  have hshell_eq : ∀ m : ℕ,
      ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm 1 (fun _ ↦ 1) (fun _ ↦ 1) x w =
        (∑ i, x i) ^ m := by
    intro m
    calc ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm 1 (fun _ ↦ 1) (fun _ ↦ 1) x w
        = ∑ w ∈ piAntidiag (univ : Finset ι) m, (Nat.multinomial univ w : ℝ) * ∏ i, x i ^ w i := by
          refine sum_congr rfl fun w hw ↦ ?_
          have hwm : ∑ i, w i = m := (mem_piAntidiag.mp hw).1
          rw [lauricellaFATerm_eq_mul_multinomial 1 (fun _ ↦ 1) (fun _ ↦ 1) x hwm,
            ascPochhammer_eval_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
          have hp : (∏ i : ι, (ascPochhammer ℝ (w i)).eval 1 /
              (ascPochhammer ℝ (w i)).eval 1) = 1 :=
            prod_eq_one fun i _ ↦ div_self (ascPochhammer_eval_pos zero_lt_one).ne'
          rw [hp, one_mul, one_mul]
      _ = (∑ i, x i) ^ m := (sum_pow_eq_sum_piAntidiag univ x m).symm
  have hpow_sum : Summable (fun m : ℕ ↦ (∑ i, x i) ^ m) :=
    hshell_sum.congr hshell_eq
  have htend := hpow_sum.tendsto_atTop_zero
  have hge1 : ∀ m : ℕ, (1 : ℝ) ≤ (∑ i, x i) ^ m := fun m ↦ by
    simpa using pow_le_pow_left₀ zero_le_one hx1 m
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge1)
  linarith

/-- Closed-form binomial reduction of Lauricella's $F_A$: when $b = c$ with $c_i > 0$, $a > 0$,
$x_i \ge 0$, and $\sum_i x_i < 1$, one has $F_A(a; c; c; x) = (1 - \sum_i x_i)^{-a}$. -/
theorem lauricellaFA_eq_one_sub_sum_rpow_neg {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i < 1) :
    lauricellaFA a c c x = (1 - ∑ i, x i) ^ (-a) := by
  let _ : DecidableEq ι := Classical.decEq ι
  set r : ℝ := ∑ i, x i
  have hr0 : 0 ≤ r := sum_nonneg fun i _ ↦ hx0 i
  have hnonneg : ∀ w, 0 ≤ lauricellaFATerm a c c x w :=
    lauricellaFATerm_nonneg ha.le (fun i ↦ (hc i).le) hc hx0
  have hx_abs : ∑ i, |x i| < 1 := by
    simpa only [abs_of_nonneg (hx0 _)] using hx1
  have hsum : Summable (lauricellaFATerm a c c x) :=
    summable_lauricellaFATerm a c c x hc hx_abs
  have hshell_sum : Summable fun m : ℕ ↦
      ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm a c c x w :=
    summable_piAntidiag_of_summable hnonneg hsum
  rw [lauricellaFA_def, tsum_eq_tsum_piAntidiag hnonneg hshell_sum]
  have hshell_eq : ∀ m : ℕ,
      ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm a c c x w =
        Ring.choose (a + (m : ℝ) - 1) m * r ^ m := by
    intro m
    have hchoose : (ascPochhammer ℝ m).eval a / (m.factorial : ℝ) =
        Ring.choose (a + (m : ℝ) - 1) m := by
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
      rw [Polynomial.ascPochhammer_smeval_eq_eval, Ring.multichoose_eq, nsmul_eq_mul] at h1
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact (div_eq_iff hm_ne).mpr (by linarith)
    calc ∑ w ∈ piAntidiag (univ : Finset ι) m, lauricellaFATerm a c c x w
        = ∑ w ∈ piAntidiag (univ : Finset ι) m,
            ((ascPochhammer ℝ m).eval a / (m.factorial : ℝ)) *
              ((Nat.multinomial univ w : ℝ) * ∏ i, x i ^ w i) := by
          refine sum_congr rfl fun w hw ↦ ?_
          have hwm : ∑ i, w i = m := (mem_piAntidiag.mp hw).1
          rw [lauricellaFATerm_eq_mul_multinomial a c c x hwm]
          have hp : (∏ i : ι, (ascPochhammer ℝ (w i)).eval (c i) /
              (ascPochhammer ℝ (w i)).eval (c i)) = 1 :=
            prod_eq_one fun i _ ↦ div_self (ascPochhammer_eval_pos (hc i)).ne'
          rw [hp, mul_one]
      _ = ((ascPochhammer ℝ m).eval a / (m.factorial : ℝ)) *
            ∑ w ∈ piAntidiag (univ : Finset ι) m,
              (Nat.multinomial univ w : ℝ) * ∏ i, x i ^ w i := by
          rw [← mul_sum]
      _ = ((ascPochhammer ℝ m).eval a / (m.factorial : ℝ)) * r ^ m := by
          rw [← sum_pow_eq_sum_piAntidiag univ x m]
      _ = Ring.choose (a + (m : ℝ) - 1) m * r ^ m := by rw [hchoose]
  have hr_mem : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hr0]
    exact ENNReal.ofReal_lt_one.mpr hx1
  have hbinom := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := r) hr_mem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hbinom
  rw [tsum_congr hshell_eq, hbinom.tsum_eq, one_div, ← rpow_neg (by linarith : 0 ≤ 1 - r)]

/-! ### Series expansion of `TauCeti.regularizedGamma` and Euler–Laplace integral -/

private lemma sum_range_regularizedGamma_series {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (N : ℕ) :
    ∑ w ∈ range N, exp (-x) * x ^ (s + (w : ℝ)) / Gamma (s + (w : ℝ) + 1) =
      TauCeti.regularizedGamma s x - TauCeti.regularizedGamma (s + (N : ℝ)) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hsN : 0 < s + (N : ℝ) := by positivity
    have hstep := TauCeti.regularizedGamma_add_one hsN hx
    have hcast : s + ((N + 1 : ℕ) : ℝ) = s + (N : ℝ) + 1 := by push_cast; ring
    rw [hcast, hstep]
    ring

private lemma tendsto_regularizedGamma_add_nat_atTop {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ ↦ TauCeti.regularizedGamma (s + (N : ℝ)) x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
    exact tendsto_const_nhds
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hle : ∀ N : ℕ, TauCeti.regularizedGamma (s + ((N + 1 : ℕ) : ℝ)) x ≤
        (x ^ (s + 1) / Gamma (s + 1)) * (x ^ N / (N.factorial : ℝ)) := by
      intro N
      have hu : 0 < s + ((N + 1 : ℕ) : ℝ) := by positivity
      have hp : 0 < s + (N : ℝ) := by positivity
      rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
      have hexp_eq : s + ((N + 1 : ℕ) : ℝ) - 1 = s + (N : ℝ) := by push_cast; ring
      rw [hexp_eq]
      have hint_le : (∫ t in (0 : ℝ)..x, t ^ (s + (N : ℝ)) * exp (-t)) ≤
          x ^ (s + 1) * x ^ N := by
        have hmono : (∫ t in (0 : ℝ)..x, t ^ (s + (N : ℝ)) * exp (-t)) ≤
            ∫ _ in (0 : ℝ)..x, x ^ (s + (N : ℝ)) := by
          refine intervalIntegral.integral_mono_on hx
            (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x)
            intervalIntegrable_const fun t ht ↦ ?_
          have ht1 : t ^ (s + (N : ℝ)) ≤ x ^ (s + (N : ℝ)) :=
            rpow_le_rpow ht.1 ht.2 hp.le
          have ht2 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
          calc t ^ (s + (N : ℝ)) * exp (-t)
              ≤ x ^ (s + (N : ℝ)) * 1 :=
                mul_le_mul ht1 ht2 (exp_pos _).le (rpow_nonneg hx _)
            _ = x ^ (s + (N : ℝ)) := mul_one _
        calc (∫ t in (0 : ℝ)..x, t ^ (s + (N : ℝ)) * exp (-t))
            ≤ ∫ _ in (0 : ℝ)..x, x ^ (s + (N : ℝ)) := hmono
          _ = x * x ^ (s + (N : ℝ)) := by simp [intervalIntegral.integral_const, smul_eq_mul]
          _ = x ^ (1 : ℝ) * x ^ (s + (N : ℝ)) := by rw [rpow_one]
          _ = x ^ ((s + 1) + (N : ℝ)) := by
              rw [← rpow_add hx_pos]
              congr 1; ring
          _ = x ^ (s + 1) * x ^ N := by rw [rpow_add hx_pos, rpow_natCast]
      have hGamma_ge : Gamma (s + 1) * (N.factorial : ℝ) ≤
          Gamma (s + ((N + 1 : ℕ) : ℝ)) := by
        have hcast : s + ((N + 1 : ℕ) : ℝ) = (s + 1) + (N : ℝ) := by push_cast; ring
        rw [hcast, Gamma_add_nat_eq_mul_ascPochhammer (by positivity)]
        have hpoch : (N.factorial : ℝ) ≤ (ascPochhammer ℝ N).eval (s + 1) := by
          rw [← ascPochhammer_eval_one ℝ N]
          exact ascPochhammer_eval_mono N zero_le_one (by linarith)
        exact mul_le_mul_of_nonneg_left hpoch (Gamma_pos_of_pos (by positivity)).le
      have hGamma1_pos : 0 < Gamma (s + 1) := Gamma_pos_of_pos (by positivity)
      have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      calc (∫ t in (0 : ℝ)..x, t ^ (s + (N : ℝ)) * exp (-t)) /
              Gamma (s + ((N + 1 : ℕ) : ℝ))
          ≤ (x ^ (s + 1) * x ^ N) / Gamma (s + ((N + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hint_le (Gamma_pos_of_pos hu).le
        _ ≤ (x ^ (s + 1) * x ^ N) / (Gamma (s + 1) * (N.factorial : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hGamma_ge
        _ = (x ^ (s + 1) / Gamma (s + 1)) * (x ^ N / (N.factorial : ℝ)) :=
            (div_mul_div_comm _ _ _ _).symm
    have htend_rhs : Tendsto
        (fun N : ℕ ↦ (x ^ (s + 1) / Gamma (s + 1)) * (x ^ N / (N.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((Real.summable_pow_div_factorial x).tendsto_atTop_zero).const_mul
          (x ^ (s + 1) / Gamma (s + 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun N ↦ TauCeti.regularizedGamma_nonneg _ _) hle

/-- Exponential-weighted power series expansion of `TauCeti.regularizedGamma` for $s > 0$ and
$x \ge 0$ (`Abramowitz & Stegun 6.5.29`):
$$P(s, x) = \sum_{w=0}^\infty \frac{e^{-x} x^{s+w}}{\Gamma(s + w + 1)}.$$ -/
theorem hasSum_regularizedGamma_series {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    HasSum (fun w : ℕ ↦ Real.exp (-x) * x ^ (s + (w : ℝ)) / Real.Gamma (s + (w : ℝ) + 1))
      (TauCeti.regularizedGamma s x) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun w ↦ ?_) _).mpr ?_
  · have hpos : 0 < Gamma (s + (w : ℝ) + 1) := Gamma_pos_of_pos (by positivity)
    exact div_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg hx _)) hpos.le
  · simp_rw [sum_range_regularizedGamma_series hs hx]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_regularizedGamma_add_nat_atTop hs hx)

/-- Series representation $P(s, x) = e^{-x} \sum_{w=0}^\infty x^{s+w} / \Gamma(s + w + 1)$ for the
regularized lower incomplete Gamma function when $s > 0$ and $x \ge 0$. -/
theorem regularizedGamma_eq_exp_mul_tsum {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma s x =
      Real.exp (-x) * ∑' w : ℕ, x ^ (s + (w : ℝ)) / Real.Gamma (s + (w : ℝ) + 1) := by
  have h := hasSum_regularizedGamma_series hs hx
  have hmul : HasSum (fun w : ℕ ↦ x ^ (s + (w : ℝ)) / Real.Gamma (s + (w : ℝ) + 1))
      (exp x * TauCeti.regularizedGamma s x) := by
    refine (h.mul_left (exp x)).congr_fun fun w ↦ ?_
    rw [mul_div_assoc', ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [hmul.tsum_eq, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

private lemma rpow_finset_sum {ι : Type*} (s : Finset ι) {u : ℝ} (hu : 0 < u) (f : ι → ℝ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, rpow_add hu, ih]

private lemma rpow_exp_mul_prod_regularizedGamma_eq_tsum {ι : Type*} [Fintype ι] (a : ℝ)
    {d x : ι → ℝ} (hd : ∀ i, 0 < d i) (hx0 : ∀ i, 0 < x i) {u : ℝ} (hu_pos : 0 < u) :
    u ^ (a - (∑ i, d i) - 1) * exp (-(1 - ∑ i, x i) * u) *
        (∏ i, TauCeti.regularizedGamma (d i) (x i * u)) =
      ∑' w : ι → ℕ, (∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
        (exp (-u) * u ^ (a + ((∑ i, w i : ℕ) : ℝ) - 1)) := by
  let f : ι → ℕ → ℝ := fun i k ↦
    (x i * u) ^ (d i + (k : ℝ)) / Gamma (d i + (k : ℝ) + 1)
  have hf_nonneg : ∀ i k, 0 ≤ f i k := fun i k ↦
    div_nonneg (rpow_nonneg (mul_nonneg (hx0 i).le hu_pos.le) _)
      (Gamma_pos_of_pos (by have := hd i; positivity)).le
  have hf_norm : ∀ i, Summable fun k : ℕ ↦ ‖f i k‖ := by
    intro i
    have hser :=
      (hasSum_regularizedGamma_series (hd i) (mul_nonneg (hx0 i).le hu_pos.le)).summable
    have hmul : Summable (fun k : ℕ ↦ f i k) := by
      refine (hser.mul_left (exp (x i * u))).congr fun k ↦ ?_
      dsimp only [f]
      rw [mul_div_assoc', ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    exact hmul.congr fun k ↦ (Real.norm_of_nonneg (hf_nonneg i k)).symm
  have hprod_reg : (∏ i, TauCeti.regularizedGamma (d i) (x i * u)) =
      (∏ i, exp (-(x i * u))) * ∑' w : ι → ℕ, ∏ i, f i (w i) := by
    calc (∏ i, TauCeti.regularizedGamma (d i) (x i * u))
        = ∏ i, (exp (-(x i * u)) * ∑' k : ℕ, f i k) :=
          prod_congr rfl fun i _ ↦
            regularizedGamma_eq_exp_mul_tsum (hd i) (mul_nonneg (hx0 i).le hu_pos.le)
      _ = (∏ i, exp (-(x i * u))) * ∏ i, ∑' k : ℕ, f i k := prod_mul_distrib
      _ = (∏ i, exp (-(x i * u))) * ∑' w : ι → ℕ, ∏ i, f i (w i) := by
          congr 1
          exact TauCeti.prod_tsum_of_summable_norm hf_norm
  have hexp : exp (-(1 - ∑ i, x i) * u) * (∏ i, exp (-(x i * u))) = exp (-u) := by
    rw [← exp_sum, ← exp_add]
    congr 1
    rw [sum_neg_distrib, ← sum_mul]
    ring
  have hpull : (u ^ (a - (∑ i, d i) - 1) * exp (-u)) * (∑' w : ι → ℕ, ∏ i, f i (w i)) =
      ∑' w : ι → ℕ, (u ^ (a - (∑ i, d i) - 1) * exp (-u)) * ∏ i, f i (w i) :=
    (tsum_mul_left (a := u ^ (a - (∑ i, d i) - 1) * exp (-u))
      (f := fun w : ι → ℕ ↦ ∏ i, f i (w i))).symm
  rw [hprod_reg, ← mul_assoc, mul_assoc (u ^ (a - (∑ i, d i) - 1)), hexp, hpull]
  refine tsum_congr fun w ↦ ?_
  have hfw : (∏ i, f i (w i)) =
      (∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
        u ^ ((∑ i, d i) + ((∑ i, w i : ℕ) : ℝ)) := by
    have hfac : ∀ i : ι, f i (w i) =
        (x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) * u ^ (d i + (w i : ℝ)) := by
      intro i
      dsimp only [f]
      rw [mul_rpow (hx0 i).le hu_pos.le, mul_div_right_comm]
    calc (∏ i, f i (w i))
        = ∏ i, ((x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
            u ^ (d i + (w i : ℝ))) := prod_congr rfl fun i _ ↦ hfac i
      _ = (∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
            ∏ i, u ^ (d i + (w i : ℝ)) := prod_mul_distrib
      _ = (∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
            u ^ (∑ i, (d i + (w i : ℝ))) := by rw [← rpow_finset_sum univ hu_pos]
      _ = (∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)) *
            u ^ ((∑ i, d i) + ((∑ i, w i : ℕ) : ℝ)) := by
          rw [sum_add_distrib, Nat.cast_sum]
  rw [hfw]
  have hrpow : u ^ (a - (∑ i, d i) - 1) * u ^ ((∑ i, d i) + ((∑ i, w i : ℕ) : ℝ)) =
      u ^ (a + ((∑ i, w i : ℕ) : ℝ) - 1) := by
    rw [← rpow_add hu_pos]
    congr 1
    ring
  set Cw := ∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)
  calc (u ^ (a - (∑ i, d i) - 1) * exp (-u)) * (Cw * u ^ ((∑ i, d i) + ((∑ i, w i : ℕ) : ℝ)))
      = Cw * exp (-u) *
          (u ^ (a - (∑ i, d i) - 1) * u ^ ((∑ i, d i) + ((∑ i, w i : ℕ) : ℝ))) := by ring
    _ = Cw * (exp (-u) * u ^ (a + ((∑ i, w i : ℕ) : ℝ) - 1)) := by rw [hrpow]; ring

/-- Euler–Laplace integral of a finite product of regularized lower incomplete Gamma functions in
terms of Lauricella's $F_A$ (`Srivastava & Karlsson 1985, §9.4`): for $a - \sum_i d_i > 0$,
$d_i > 0$, $x_i > 0$, and $\sum_i x_i < 1$,
$$\int_0^\infty u^{a - \sum_i d_i - 1} e^{-(1 - \sum_i x_i) u} \prod_i P(d_i, x_i u)\,du
  = \Gamma(a) \left(\prod_i \frac{x_i^{d_i}}{\Gamma(d_i + 1)}\right)
    F_A(a; \mathbf{1}; d + \mathbf{1}; x).$$ -/
theorem integral_rpow_exp_mul_prod_regularizedGamma {ι : Type*} [Fintype ι] {a : ℝ}
    {d x : ι → ℝ} (hb_gap : 0 < a - ∑ i, d i) (hd : ∀ i, 0 < d i) (hx0 : ∀ i, 0 < x i)
    (hx1 : ∑ i, x i < 1) :
    ∫ u in Set.Ioi (0 : ℝ),
        u ^ (a - (∑ i, d i) - 1) * Real.exp (-(1 - ∑ i, x i) * u) *
          (∏ i, TauCeti.regularizedGamma (d i) (x i * u)) =
      Real.Gamma a * (∏ i, x i ^ d i / Real.Gamma (d i + 1)) *
        lauricellaFA a (fun _ ↦ 1) (fun i ↦ d i + 1) x := by
  have hd_sum_nonneg : 0 ≤ ∑ i, d i := sum_nonneg fun i _ ↦ (hd i).le
  have ha_pos : 0 < a := by linarith
  set C : (ι → ℕ) → ℝ := fun w ↦
    ∏ i, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1)
  set F : (ι → ℕ) → ℝ → ℝ := fun w u ↦
    C w * (exp (-u) * u ^ (a + ((∑ i, w i : ℕ) : ℝ) - 1))
  set K : ℝ := Gamma a * ∏ i, x i ^ d i / Gamma (d i + 1)
  have hC_nonneg : ∀ w, 0 ≤ C w := fun w ↦
    prod_nonneg fun i _ ↦ div_nonneg (rpow_nonneg (hx0 i).le _)
      (Gamma_pos_of_pos (by have := hd i; positivity)).le
  have hpointwise : ∀ u ∈ Set.Ioi (0 : ℝ),
      u ^ (a - (∑ i, d i) - 1) * exp (-(1 - ∑ i, x i) * u) *
          (∏ i, TauCeti.regularizedGamma (d i) (x i * u)) =
        ∑' w : ι → ℕ, F w u := fun u hu ↦
    rpow_exp_mul_prod_regularizedGamma_eq_tsum a hd hx0 hu
  have hF_int : ∀ w : ι → ℕ, IntegrableOn (F w) (Set.Ioi 0) := fun w ↦
    (GammaIntegral_convergent (by positivity : 0 < a + ((∑ i, w i : ℕ) : ℝ))).const_mul (C w)
  have hF_eval : ∀ w : ι → ℕ,
      (∫ u in Set.Ioi (0 : ℝ), F w u) =
        K * lauricellaFATerm a (fun _ ↦ 1) (fun i ↦ d i + 1) x w := by
    intro w
    have haw : 0 < a + ((∑ i, w i : ℕ) : ℝ) := by positivity
    have hint : (∫ u in Set.Ioi (0 : ℝ), F w u) = C w * Gamma (a + ((∑ i, w i : ℕ) : ℝ)) := by
      dsimp only [F]
      rw [integral_const_mul, ← Gamma_eq_integral haw]
    rw [hint, Gamma_add_nat_eq_mul_ascPochhammer ha_pos (∑ i, w i)]
    have hCw : C w = (∏ i, x i ^ d i / Gamma (d i + 1)) *
        ((∏ i, (ascPochhammer ℝ (w i)).eval 1) /
          (∏ i, (ascPochhammer ℝ (w i)).eval (d i + 1) * ((w i).factorial : ℝ)) *
          ∏ i, x i ^ w i) := by
      have hfac : ∀ i : ι, x i ^ (d i + (w i : ℝ)) / Gamma (d i + (w i : ℝ) + 1) =
          (x i ^ d i / Gamma (d i + 1)) *
            ((ascPochhammer ℝ (w i)).eval 1 /
              ((ascPochhammer ℝ (w i)).eval (d i + 1) * ((w i).factorial : ℝ)) *
              x i ^ w i) := by
        intro i
        have hdi1 : 0 < d i + 1 := by linarith [hd i]
        have hG : Gamma (d i + (w i : ℝ) + 1) =
            Gamma (d i + 1) * (ascPochhammer ℝ (w i)).eval (d i + 1) := by
          rw [show d i + (w i : ℝ) + 1 = (d i + 1) + (w i : ℝ) by ring]
          exact Gamma_add_nat_eq_mul_ascPochhammer hdi1 (w i)
        have h1 : (ascPochhammer ℝ (w i)).eval 1 = ((w i).factorial : ℝ) :=
          ascPochhammer_eval_one ℝ (w i)
        have hf_ne : ((w i).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (w i))
        rw [rpow_add (hx0 i), rpow_natCast, hG, h1]
        field_simp [hf_ne]
      calc C w
          = ∏ i, ((x i ^ d i / Gamma (d i + 1)) *
              ((ascPochhammer ℝ (w i)).eval 1 /
                ((ascPochhammer ℝ (w i)).eval (d i + 1) * ((w i).factorial : ℝ)) *
                x i ^ w i)) := prod_congr rfl fun i _ ↦ hfac i
        _ = (∏ i, x i ^ d i / Gamma (d i + 1)) *
              ∏ i, ((ascPochhammer ℝ (w i)).eval 1 /
                ((ascPochhammer ℝ (w i)).eval (d i + 1) * ((w i).factorial : ℝ)) *
                x i ^ w i) := prod_mul_distrib
        _ = (∏ i, x i ^ d i / Gamma (d i + 1)) *
              ((∏ i, (ascPochhammer ℝ (w i)).eval 1) /
                (∏ i, (ascPochhammer ℝ (w i)).eval (d i + 1) * ((w i).factorial : ℝ)) *
                ∏ i, x i ^ w i) := by
            congr 1
            rw [prod_mul_distrib, prod_div_distrib]
    rw [hCw, lauricellaFATerm_def]
    dsimp only [K]
    ring
  have hF_norm_eval : ∀ w : ι → ℕ,
      (∫ u in Set.Ioi (0 : ℝ), ‖F w u‖) =
        K * lauricellaFATerm a (fun _ ↦ 1) (fun i ↦ d i + 1) x w := by
    intro w
    rw [← hF_eval w]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    exact Real.norm_of_nonneg
      (mul_nonneg (hC_nonneg w) (mul_nonneg (exp_pos _).le (rpow_nonneg hu_pos.le _)))
  have hF_sum : Summable fun w : ι → ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖F w u‖ := by
    have hx_abs : ∑ i, |x i| < 1 := by
      simpa only [abs_of_pos (hx0 _)] using hx1
    have hterm_sum := summable_lauricellaFATerm a (fun _ ↦ 1) (fun i ↦ d i + 1) x
      (fun i ↦ by linarith [hd i]) hx_abs
    exact (hterm_sum.mul_left K).congr fun w ↦ (hF_norm_eval w).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpointwise,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [hF_eval]
  rw [tsum_mul_left, ← lauricellaFA_def]

end Real
