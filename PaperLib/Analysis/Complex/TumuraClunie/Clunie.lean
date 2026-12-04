/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Differential Bell Polynomials, Clunie's Lemma, and Logarithmically Small Entire Functions

This module develops the differential-polynomial and Nevanlinna growth foundations for the
Tumura--Clunie theorem: differential Bell polynomials `Complex.diffBell`, lower-order differential
tails `Complex.diffBellTail`, differential monomials `Complex.diffMonomial`, Clunie's lemma for
entire differential polynomials (`Complex.exists_proximity_le_of_mul_eq_diffPoly`), and the closure
and polynomial-reduction theory of logarithmically small entire functions
(`Complex.IsLogSmallEntire`).

## Main declarations

* `Complex.diffBell`, `Complex.diffBell_def`, `Complex.diffBell_zero`, `Complex.diffBell_succ`,
  `Complex.differentiable_diffBell`, `Complex.iteratedDeriv_cexp_comp`:
  differential Bell polynomials and the exponential iterated-derivative identity.
* `Complex.diffBellTail`, `Complex.diffBellTail_def`, `Complex.diffBellTail_apply`,
  `Complex.diffBell_eq_pow_add_tail`, `Complex.differentiable_diffBellTail`,
  `Complex.diffBellTail_zero`, `Complex.diffBellTail_one`, `Complex.diffBellTail_succ`,
  `Complex.exists_norm_diffBellTail_le`:
  lower-order differential tail and homogeneous logarithmic-derivative bound.
* `Complex.diffMonomial`, `Complex.diffMonomial_def`, `Complex.diffMonomial_nil`,
  `Complex.diffMonomial_cons`, `Complex.differentiable_diffMonomial`,
  `Complex.exists_deriv_diffMonomial`, `Complex.exists_diffBellTail_eq_sum_diffMonomial`,
  `Complex.norm_diffMonomial_le`:
  differential monomials and expansion of `diffBellTail`.
* `Complex.exists_proximity_le_of_mul_eq_diffPoly`:
  Clunie's lemma for entire functions `h, P, Q` satisfying `h ^ m * P = Q`.
* `Complex.IsLogSmallEntire`, `Complex.isLogSmallEntire_def`, `Complex.isLogSmallEntire_iff`,
  `Complex.IsLogSmallEntire.differentiable`, `Complex.isLogSmallEntire_const`,
  `Complex.isLogSmallEntire_add`, `Complex.isLogSmallEntire_neg`, `Complex.isLogSmallEntire_sub`,
  `Complex.isLogSmallEntire_mul`, `Complex.isLogSmallEntire_sq`,
  `Complex.isLogSmallEntire_const_mul`, `Complex.isLogSmallEntire_deriv`,
  `Complex.isLogSmallEntire_iteratedDeriv`, `Complex.isLogSmallEntire_of_mul_small`,
  `Complex.isLogSmallEntire_of_pointwise_logDeriv_sum_bound`,
  `Complex.exists_polynomial_of_isLogSmallEntire_self`,
  `Complex.exists_const_deriv_of_polynomial_diffBell_ne_zero`,
  `Complex.isLogSmallEntire_logDeriv_diffBell`,
  `Complex.isLogSmallEntire_one_id`, `Complex.not_isLogSmallEntire_cexp_id`:
  logarithmically small entire functions, closure laws, polynomial reduction, and witnesses.
-/

@[expose] public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
  ValueDistribution
open scoped ENNReal NNReal

namespace Complex

/-! ### Section 1: Differential Bell Polynomials and Lower-Order Tails -/

/-- The `k`-th differential Bell polynomial `B_k(g)` associated with `g : ℂ → ℂ`,
defined recursively by `B_0(g) = 1` and `B_{k+1}(g) = B_k(g)' + g' * B_k(g)`. -/
noncomputable def diffBell : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, _ => fun _ ↦ 1
  | k + 1, g => fun z ↦ deriv (diffBell k g) z + deriv g z * diffBell k g z

/-- Explicit recursive characterization of `Complex.diffBell`. -/
theorem diffBell_def :
    (∀ g : ℂ → ℂ, diffBell 0 g = fun _ ↦ 1) ∧
    (∀ k : ℕ, ∀ g : ℂ → ℂ,
      diffBell (k + 1) g = fun z ↦ deriv (diffBell k g) z + deriv g z * diffBell k g z) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem diffBell_zero (g : ℂ → ℂ) (z : ℂ) : diffBell 0 g z = 1 := rfl

@[simp, grind =]
theorem diffBell_succ (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    diffBell (k + 1) g z = deriv (diffBell k g) z + deriv g z * diffBell k g z := rfl

/-- If `g : ℂ → ℂ` is entire, then every differential Bell polynomial `diffBell k g` is entire. -/
theorem differentiable_diffBell {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    ∀ k : ℕ, Differentiable ℂ (diffBell k g)
  | 0 => differentiable_const 1
  | k + 1 => (differentiable_diffBell hg k).deriv.add (hg.deriv.mul (differentiable_diffBell hg k))

/-- Exponential iterated-derivative formula: for any entire `g : ℂ → ℂ`,
`iteratedDeriv k (fun w ↦ exp (g w)) z = exp (g z) * diffBell k g z`. -/
theorem iteratedDeriv_cexp_comp {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ Complex.exp (g w)) z = Complex.exp (g z) * diffBell k g z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hd1 : HasDerivAt (fun w ↦ Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
      (Complex.hasDerivAt_exp (g z)).comp z (hg z).hasDerivAt
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun w ↦ Complex.exp (g w)) =
        (fun w ↦ Complex.exp (g w)) * diffBell k g from funext ih,
      (hd1.mul (differentiable_diffBell hg k z).hasDerivAt).deriv, diffBell_succ]
    ring

/-- The lower-order differential tail `R_k(g) = B_k(g) - (g') ^ k`. -/
noncomputable def diffBellTail (k : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  diffBell k g z - (deriv g z) ^ k

/-- Explicit formula for `Complex.diffBellTail`. -/
theorem diffBellTail_def (k : ℕ) (g : ℂ → ℂ) :
    diffBellTail k g = fun z ↦ diffBell k g z - (deriv g z) ^ k := rfl

@[simp, grind =]
theorem diffBellTail_apply (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    diffBellTail k g z = diffBell k g z - (deriv g z) ^ k := rfl

/-- Decomposition `B_k(g) = (g') ^ k + R_k(g)`. -/
theorem diffBell_eq_pow_add_tail (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    diffBell k g z = (deriv g z) ^ k + diffBellTail k g z := by simp [diffBellTail_apply]

/-- For an entire function `g : ℂ → ℂ`, `diffBellTail k g` is entire. -/
theorem differentiable_diffBellTail {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    Differentiable ℂ (diffBellTail k g) :=
  (differentiable_diffBell hg k).sub (hg.deriv.pow k)

/-- At order `0`, the differential Bell tail vanishes identically. -/
theorem diffBellTail_zero (g : ℂ → ℂ) (z : ℂ) : diffBellTail 0 g z = 0 := by simp

/-- At order `1`, the differential Bell tail vanishes identically. -/
theorem diffBellTail_one (g : ℂ → ℂ) (z : ℂ) : diffBellTail 1 g z = 0 := by
  simp [diffBellTail_apply, diffBell_succ, show deriv (diffBell 0 g) z = 0 from deriv_const z 1]

/-- Exact recursive identity for `diffBellTail (k + 1) g` when `g` is entire. -/
theorem diffBellTail_succ {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) (z : ℂ) :
    diffBellTail (k + 1) g z =
      (k : ℂ) * (deriv g z) ^ (k - 1) * deriv (deriv g) z +
        deriv (diffBellTail k g) z + deriv g z * diffBellTail k g z := by
  have hd_pow : HasDerivAt (deriv g ^ k)
      ((k : ℂ) * (deriv g z) ^ (k - 1) * deriv (deriv g) z) z := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hg.deriv z).hasDerivAt.pow k
  rw [diffBellTail_apply, diffBell_succ, show diffBell k g = deriv g ^ k + diffBellTail k g from
    funext (diffBell_eq_pow_add_tail k g),
    (hd_pow.add (differentiable_diffBellTail hg k z).hasDerivAt).deriv]
  simp only [Pi.add_apply, Pi.pow_apply]; ring

/-! ### Section 2: Differential Monomial Expansion and Homogeneous Tail Estimate -/

private lemma differentiable_iteratedDeriv_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ∀ j : ℕ, Differentiable ℂ (iteratedDeriv j h)
  | 0 => by simpa using hh
  | j + 1 => by simpa [iteratedDeriv_succ] using (differentiable_iteratedDeriv_entire hh j).deriv

private lemma meromorphic_of_differentiable {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Meromorphic h :=
  fun z ↦ (hh.differentiableOn.analyticOnNhd isOpen_univ z trivial).meromorphicAt

private lemma meromorphicOrderAt_ne_top_of_exists_ne_zero {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hv_ne : ∃ z₀ : ℂ, v z₀ ≠ 0) (z : ℂ) : meromorphicOrderAt v z ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hv_ne
  have hmer : MeromorphicOn v univ := (meromorphic_of_differentiable hv).meromorphicOn
  refine hmer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ z₀) (mem_univ z) ?_
  rw [(hv.differentiableOn.analyticOnNhd isOpen_univ z₀ trivial).meromorphicNFAt
    |>.meromorphicOrderAt_eq_zero_iff.mpr hz₀]; simp

/-- Differential monomial `∏ j ∈ l, iteratedDeriv j v z` associated with derivative orders `l`. -/
noncomputable def diffMonomial (v : ℂ → ℂ) (l : List ℕ) (z : ℂ) : ℂ :=
  (l.map fun j ↦ iteratedDeriv j v z).prod

/-- Explicit product formula for `Complex.diffMonomial`. -/
theorem diffMonomial_def (v : ℂ → ℂ) (l : List ℕ) :
    diffMonomial v l = fun z ↦ (l.map fun j ↦ iteratedDeriv j v z).prod := rfl

@[simp, grind =]
theorem diffMonomial_nil (v : ℂ → ℂ) (z : ℂ) : diffMonomial v [] z = 1 := by
  simp [diffMonomial]

@[simp, grind =]
theorem diffMonomial_cons (v : ℂ → ℂ) (j : ℕ) (tl : List ℕ) (z : ℂ) :
    diffMonomial v (j :: tl) z = iteratedDeriv j v z * diffMonomial v tl z := by
  simp [diffMonomial]

/-- Every differential monomial of an entire function `v : ℂ → ℂ` is entire. -/
theorem differentiable_diffMonomial {v : ℂ → ℂ} (hv : Differentiable ℂ v) :
    ∀ l : List ℕ, Differentiable ℂ (diffMonomial v l)
  | [] => by simp only [diffMonomial_def, List.map_nil, List.prod_nil]; exact differentiable_const 1
  | j :: tl => by
    have hfn : diffMonomial v (j :: tl) = fun z ↦ iteratedDeriv j v z * diffMonomial v tl z :=
      funext (diffMonomial_cons v j tl)
    rw [hfn]
    exact (differentiable_iteratedDeriv_entire hv j).mul (differentiable_diffMonomial hv tl)

private lemma le_foldr_max_zero {tl : List ℕ} {j : ℕ} (hj : j ∈ tl) : j ≤ tl.foldr max 0 := by
  induction tl with
  | nil => simp at hj
  | cons b bs ihb =>
    exact (List.mem_cons.mp hj).elim (· ▸ le_max_left _ _) fun h ↦ (ihb h).trans (le_max_right _ _)

/-- Derivative expansion of a differential monomial `diffMonomial v l` for entire `v`. -/
theorem exists_deriv_diffMonomial {v : ℂ → ℂ} (hv : Differentiable ℂ v) :
    ∀ l : List ℕ, ∃ L : List (List ℕ),
      (∀ l' ∈ L, l'.length = l.length) ∧ (∀ l' ∈ L, ∀ j ∈ l', j ≤ l.foldr max 0 + 1) ∧
      ∀ z : ℂ, deriv (diffMonomial v l) z = (L.map fun l' ↦ diffMonomial v l' z).sum
  | [] => ⟨[], by simp, by simp, fun z ↦ by
      rw [show diffMonomial v [] = fun _ ↦ 1 from funext (diffMonomial_nil v), deriv_const]
      simp⟩
  | a :: tl => by
    obtain ⟨L, hlen, hord, hderiv⟩ := exists_deriv_diffMonomial hv tl
    refine ⟨((a + 1) :: tl) :: L.map (a :: ·), fun l' hl' ↦ ?_, fun l' hl' j hj ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · simp
      · rcases List.mem_map.mp hl' with ⟨m, hm, rfl⟩; simp [hlen m hm]
    · simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl' with rfl | hl'
      · rcases List.mem_cons.mp hj with rfl | hj <;> [omega; (have := le_foldr_max_zero hj; omega)]
      · rcases List.mem_map.mp hl' with ⟨m, hm, rfl⟩
        rcases List.mem_cons.mp hj with rfl | hj <;> [omega; (have := hord m hm j hj; omega)]
    · rw [show diffMonomial v (a :: tl) = iteratedDeriv a v * diffMonomial v tl from
        funext (diffMonomial_cons v a tl),
        (((differentiable_iteratedDeriv_entire hv a z).hasDerivAt).mul
          (differentiable_diffMonomial hv tl z).hasDerivAt).deriv, ← iteratedDeriv_succ, hderiv z]
      simp only [List.map_cons, List.sum_cons, List.map_map, diffMonomial_cons]; congr 1
      clear hlen hord hderiv; induction L with
      | nil => simp
      | cons m ms ihm =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, diffMonomial_cons, mul_add]
        rw [ihm]

private lemma exists_deriv_sum_diffMonomial {v : ℂ → ℂ} (hv : Differentiable ℂ v) (m : ℕ) :
    ∀ M : List (List ℕ), (∀ l ∈ M, l.length + 1 ≤ m + 1) → (∀ l ∈ M, ∀ j ∈ l, j < m + 1) →
      ∃ M' : List (List ℕ),
        (∀ l ∈ M', l.length + 1 ≤ m + 2) ∧ (∀ l ∈ M', ∀ j ∈ l, j < m + 2) ∧
        ∀ z : ℂ, deriv (fun w ↦ (M.map fun l ↦ diffMonomial v l w).sum) z =
          (M'.map fun l ↦ diffMonomial v l z).sum
  | [], _, _ => ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | l :: ls, hMl, hMo => by
    obtain ⟨L₁, hL₁len, hL₁ord, hL₁d⟩ := exists_deriv_diffMonomial hv l
    obtain ⟨L₂, hL₂len, hL₂ord, hL₂d⟩ := exists_deriv_sum_diffMonomial hv m ls
      (fun x hx ↦ hMl x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hMo x (List.mem_cons_of_mem _ hx))
    have hmax : l.foldr max 0 < m + 1 := by
      have hl0 := hMo l (List.mem_cons_self ..)
      clear hL₁d hL₁ord hL₁len hL₂d hL₂ord hL₂len L₁ L₂ hMl hMo
      induction l with
      | nil => exact Nat.succ_pos m
      | cons b bs ihb =>
        exact max_lt (hl0 b (List.mem_cons_self ..))
          (ihb fun y hy ↦ hl0 y (List.mem_cons_of_mem _ hy))
    refine ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim
        (fun h ↦ by have := hL₁len x h; have := hMl l (List.mem_cons_self ..); omega) (hL₂len x),
      fun x hx j hj ↦ (List.mem_append.mp hx).elim
        (fun h ↦ by have := hL₁ord x h j hj; omega) (fun h ↦ hL₂ord x h j hj), fun z ↦ ?_⟩
    have hdiff2 : Differentiable ℂ (fun w ↦ (ls.map fun l' ↦ diffMonomial v l' w).sum) := by
      clear hL₁d hL₁ord hL₁len hL₂d hL₂ord hL₂len L₁ L₂ hMl hMo hmax
      induction ls with
      | nil => exact differentiable_const 0
      | cons a _ iha => exact (differentiable_diffMonomial hv a).add iha
    rw [show (fun w ↦ ((l :: ls).map fun l' ↦ diffMonomial v l' w).sum) =
        diffMonomial v l + fun w ↦ (ls.map fun l' ↦ diffMonomial v l' w).sum by ext w; simp,
      ((differentiable_diffMonomial hv l z).hasDerivAt.add (hdiff2 z).hasDerivAt).deriv,
      hL₁d z, hL₂d z, List.map_append, List.sum_append]

/-- Monomial expansion of `diffBellTail k g`: for entire `g`, `diffBellTail k g` is a finite sum
of differential monomials in `deriv g` of degree at most `k - 1` and derivative orders `< k`. -/
theorem exists_diffBellTail_eq_sum_diffMonomial {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    ∀ k : ℕ, ∃ L : List (List ℕ), (∀ l ∈ L, l.length + 1 ≤ k) ∧ (∀ l ∈ L, ∀ j ∈ l, j < k) ∧
      ∀ z : ℂ, diffBellTail k g z = (L.map fun l ↦ diffMonomial (deriv g) l z).sum
  | 0 => ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | 1 => ⟨[], by simp, by simp, diffBellTail_one g⟩
  | m + 2 => by
    obtain ⟨L, hlen, hord, hsum⟩ := exists_diffBellTail_eq_sum_diffMonomial hg (m + 1)
    obtain ⟨L_d, hLd_len, hLd_ord, hLd_eq⟩ := exists_deriv_sum_diffMonomial hg.deriv m L hlen hord
    let leadList : List (List ℕ) := List.replicate (m + 1) (1 :: List.replicate m 0)
    refine ⟨leadList ++ L_d ++ L.map (0 :: ·), fun l hl ↦ ?_, fun l hl j hj ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_append.mp hl with (hl | hl)
      · rcases List.mem_append.mp hl with hl | hl
        · rw [(List.mem_replicate.mp hl).2]; simp
        · exact hLd_len l hl
      · rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩; have := hlen l₀ hl₀; simp; omega
    · rcases List.mem_append.mp hl with (hl | hl)
      · rcases List.mem_append.mp hl with hl | hl
        · rw [(List.mem_replicate.mp hl).2] at hj
          rcases List.mem_cons.mp hj with rfl | hj <;>
            [omega; (rw [(List.mem_replicate.mp hj).2]; omega)]
        · exact hLd_ord l hl j hj
      · rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        rcases List.mem_cons.mp hj with rfl | hj <;> [omega; (have := hord l₀ hl₀ j hj; omega)]
    · rw [diffBellTail_succ hg (m + 1) z,
        show diffBellTail (m + 1) g = fun w ↦ (L.map fun l ↦ diffMonomial (deriv g) l w).sum
          from funext hsum, hLd_eq z]
      simp only [List.map_append, List.sum_append, Nat.add_sub_cancel]
      have hlead : (leadList.map fun l ↦ diffMonomial (deriv g) l z).sum =
          ((m + 1 : ℕ) : ℂ) * (deriv g z) ^ m * deriv (deriv g) z := by
        simp only [leadList, List.map_replicate, List.sum_replicate, nsmul_eq_mul, diffMonomial_def,
          List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate, iteratedDeriv_one,
          iteratedDeriv_zero]
        ring
      have hmul : ∀ M : List (List ℕ),
          ((M.map (0 :: ·)).map fun l ↦ diffMonomial (deriv g) l z).sum =
            deriv g z * (M.map fun l ↦ diffMonomial (deriv g) l z).sum := fun M ↦ by
        induction M with
        | nil => simp
        | cons l ls ihL =>
          simp only [List.map_cons, List.sum_cons, ihL, mul_add, diffMonomial_cons,
            iteratedDeriv_zero]
      rw [hlead, hmul L]

/-- Pointwise homogeneous bound for `diffMonomial v l w` at nonvanishing points `v w ≠ 0`. -/
theorem norm_diffMonomial_le {v : ℂ → ℂ} {K : ℕ} (w : ℂ) (hw : v w ≠ 0) :
    ∀ l : List ℕ, (∀ j ∈ l, j < K) →
      ‖diffMonomial v l w‖ ≤ ‖v w‖ ^ l.length *
        (1 + ∑ j ∈ Finset.range K, ‖iteratedDeriv j v w / v w‖) ^ l.length
  | [], _ => by simp
  | j :: tl, hl => by
    set S : ℝ := 1 + ∑ i ∈ Finset.range K, ‖iteratedDeriv i v w / v w‖
    have hfac : ‖iteratedDeriv j v w‖ ≤ ‖v w‖ * S := by
      rw [show iteratedDeriv j v w = v w * (iteratedDeriv j v w / v w) from
        (mul_div_cancel₀ _ hw).symm, norm_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum
        (f := fun i ↦ ‖iteratedDeriv i v w / v w‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (hl j (List.mem_cons_self ..)))).trans
        (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)
    have htl := norm_diffMonomial_le w hw tl fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [diffMonomial_cons, norm_mul, List.length_cons, pow_succ', pow_succ']
    exact (mul_le_mul hfac htl (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_diffBellTail_le_aux {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, deriv g z ≠ 0 →
      ‖diffBellTail k g z‖ ≤ C * max 1 ‖deriv g z‖ ^ (k - 1) *
        (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j (deriv g) z / deriv g z‖) ^ (k - 1) := by
  obtain ⟨L, hlen, hord, hsum⟩ := exists_diffBellTail_eq_sum_diffMonomial hg k
  refine ⟨(L.length : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) L.length], fun z hz ↦ ?_⟩
  set S : ℝ := 1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j (deriv g) z / deriv g z‖
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hmono_le : ∀ l ∈ L,
      ‖diffMonomial (deriv g) l z‖ ≤ max 1 ‖deriv g z‖ ^ (k - 1) * S ^ (k - 1) := fun l hl ↦ by
    have hl_len : l.length ≤ k - 1 :=
      Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hlen l hl))
    exact (norm_diffMonomial_le z hz l (hord l hl)).trans
      (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hl_len))
        (pow_le_pow_right₀ hS1 hl_len) (by positivity) (by positivity))
  have hnorm_sum : ∀ M : List (List ℕ),
      (∀ l ∈ M, ‖diffMonomial (deriv g) l z‖ ≤ max 1 ‖deriv g z‖ ^ (k - 1) * S ^ (k - 1)) →
      ‖(M.map fun l ↦ diffMonomial (deriv g) l z).sum‖ ≤
        (M.length : ℝ) * (max 1 ‖deriv g z‖ ^ (k - 1) * S ^ (k - 1)) := fun M hM ↦ by
    induction M with
    | nil => simp
    | cons l ls ihM =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [norm_add_le (diffMonomial (deriv g) l z)
        (ls.map fun l' ↦ diffMonomial (deriv g) l' z).sum,
        hM l (List.mem_cons_self ..), ihM fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)]
  rw [hsum z]
  have : 0 ≤ max 1 ‖deriv g z‖ ^ (k - 1) * S ^ (k - 1) := by positivity
  nlinarith [hnorm_sum L hmono_le]

/-- Homogeneous upper bound for the differential Bell tail `diffBellTail k g`:
for every entire `g : ℂ → ℂ` and every `k : ℕ`, there exists `C > 0` such that whenever
`1 ≤ ‖deriv g z‖`,
`‖diffBellTail k g z‖ ≤ C * ‖deriv g z‖ ^ (k - 1) *
  (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j (deriv g) z / deriv g z‖) ^ (k - 1)`. -/
theorem exists_norm_diffBellTail_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖deriv g z‖ →
      ‖diffBellTail k g z‖ ≤ C * ‖deriv g z‖ ^ (k - 1) *
        (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j (deriv g) z / deriv g z‖) ^ (k - 1) := by
  obtain ⟨C, hC1, hC⟩ := norm_diffBellTail_le_aux hg k
  exact ⟨C, zero_lt_one.trans_le hC1, fun z hz ↦ by
    simpa [max_eq_right hz] using hC z fun h0 ↦ by rw [h0, norm_zero] at hz; linarith⟩

/-! ### Section 3: Clunie's Lemma for Entire Functions -/

private lemma posLog_one_add_sum_logDeriv_le (h : ℂ → ℂ) (k : ℕ) (w : ℂ) :
    log⁺ (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h w / h w‖) ≤
      Real.log ((k : ℝ) + 1) + ∑ j ∈ Finset.range k, log⁺ ‖iteratedDeriv j h w / h w‖ := by
  have hfin : 1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h w / h w‖ =
      ∑ j ∈ Finset.range (k + 1), (if j = k then (1 : ℝ) else ‖iteratedDeriv j h w / h w‖) := by
    rw [Finset.sum_range_succ, add_comm]; simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
  have hsum_le := Real.posLog_sum (Finset.range (k + 1))
    (fun j ↦ if j = k then (1 : ℝ) else ‖iteratedDeriv j h w / h w‖)
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one, ← hfin] at hsum_le
  have hsum_eq : ∑ j ∈ Finset.range (k + 1),
      log⁺ (if j = k then (1 : ℝ) else ‖iteratedDeriv j h w / h w‖) =
      ∑ j ∈ Finset.range k, log⁺ ‖iteratedDeriv j h w / h w‖ := by
    rw [Finset.sum_range_succ]; simp only [↓reduceIte, Real.posLog_one, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
  linarith

private lemma circleIntegrable_posLog_sum_logDeriv {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (k : ℕ) (r : ℝ) :
    CircleIntegrable
      (fun w : ℂ ↦ log⁺ (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h w / h w‖)) 0 r := by
  have hmer := meromorphic_of_differentiable hh
  have hint_rhs : CircleIntegrable
      (fun w : ℂ ↦ Real.log ((k : ℝ) + 1) +
        ∑ j ∈ Finset.range k, log⁺ ‖iteratedDeriv j h w / h w‖) 0 r :=
    (circleIntegrable_const _ 0 r).add (CircleIntegrable.fun_sum (Finset.range k) fun j _ ↦
      ((meromorphic_iteratedDeriv hmer j).div hmer).meromorphicOn.circleIntegrable_posLog_norm)
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ log⁺ (1 + ∑ j ∈ Finset.range k,
        ‖iteratedDeriv j h (circleMap 0 r θ) / h (circleMap 0 r θ)‖))
      (volume.restrict (uIoc 0 (2 * Real.pi))) :=
    (Real.continuous_posLog.measurable.comp (measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦
        (((differentiable_iteratedDeriv_entire hh j).continuous.comp
          (continuous_circleMap 0 r)).measurable.div
          (hh.continuous.comp (continuous_circleMap 0 r)).measurable).norm))).aestronglyMeasurable
  exact IntervalIntegrable.mono_fun' hint_rhs hmeas (Filter.Eventually.of_forall fun θ ↦ by
    dsimp only; rw [Real.norm_of_nonneg Real.posLog_nonneg]
    exact posLog_one_add_sum_logDeriv_le h k (circleMap 0 r θ))

private lemma exists_exceptional_circleAverage_sum_logDeriv_le {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (k : ℕ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        circleAverage (fun w : ℂ ↦
          log⁺ (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h w / h w‖)) 0 r ≤
            C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := by
  have hmer := meromorphic_of_differentiable hh
  have hfam : ∀ j : ℕ, ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity (fun w ↦ iteratedDeriv j h w / h w) ⊤ r ≤
          C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := fun j ↦ by
    obtain ⟨E, hEm, _, hEt, C, hC, hEC⟩ :=
      exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hmer j
    exact ⟨E, hEm, hEt, C, hC, fun r hr1 hnE ↦ (hEC hr1 hnE).1⟩
  choose Ef hEf_m hEf_t Cf hCf1 hCf_le using hfam
  let Ctot : ℝ := (∑ j ∈ Finset.range k, Cf j) + Real.log (k + 1) + 1
  refine ⟨⋃ j ∈ Finset.range k, Ef j, Finset.measurableSet_biUnion _ fun j _ ↦ hEf_m j,
    measure_biUnion_lt_top (Finset.range k).finite_toSet fun j _ ↦ hEf_t j, Ctot,
    by dsimp only [Ctot]; linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (1 : ℝ) ≤ k + 1), Finset.sum_nonneg fun j (_ : j ∈ Finset.range k) ↦
        zero_le_one.trans (hCf1 j)], fun r hr1 hnE ↦ ?_⟩
  have hint_j : ∀ j ∈ Finset.range k,
      CircleIntegrable (fun w : ℂ ↦ log⁺ ‖iteratedDeriv j h w / h w‖) 0 r := fun j _ ↦
    ((meromorphic_iteratedDeriv hmer j).div hmer).meromorphicOn.circleIntegrable_posLog_norm
  have hint_s := CircleIntegrable.fun_sum (Finset.range k) hint_j
  have hmono_avg := circleAverage_mono (circleIntegrable_posLog_sum_logDeriv hh k r)
    ((circleIntegrable_const (Real.log ((k : ℝ) + 1)) 0 r).add hint_s)
    fun w _ ↦ posLog_one_add_sum_logDeriv_le h k w
  rw [circleAverage_add (circleIntegrable_const _ 0 r) hint_s, circleAverage_const,
    circleAverage_fun_sum hint_j] at hmono_avg
  have hsum_bound :
      ∑ j ∈ Finset.range k, circleAverage (fun w ↦ log⁺ ‖iteratedDeriv j h w / h w‖) 0 r ≤
        (∑ j ∈ Finset.range k, Cf j) * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← proximity_top]; exact hCf_le j hr1 fun hmem ↦ hnE (Set.mem_biUnion hj hmem)
  dsimp only [Ctot]
  nlinarith [Real.log_nonneg hr1, posLog_nonneg (x := characteristic h ⊤ r),
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 1)]

private lemma proximity_le_circleAverage_of_ne_zero {v P : ℂ → ℂ} {maj : ℂ → ℝ} {r : ℝ}
    (hv : Differentiable ℂ v) (hP : Differentiable ℂ P) (hv_ne : ∃ z₀ : ℂ, v z₀ ≠ 0)
    (hr0 : 0 < r) (hint_maj : CircleIntegrable maj 0 r)
    (hpt : ∀ w : ℂ, v w ≠ 0 → log⁺ ‖P w‖ ≤ maj w) :
    proximity P ⊤ r ≤ circleAverage maj 0 r := by
  have hcod_eq : (fun w : ℂ ↦ max (log⁺ ‖P w‖) (maj w)) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)]
      maj := by
    filter_upwards [codiscreteWithin_mono (subset_univ _)
      ((meromorphic_of_differentiable hv).meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ meromorphicOrderAt_ne_top_of_exists_ne_zero hv hv_ne z)] with w hw
    exact max_eq_right (hpt w hw)
  have havg_le := circleAverage_mono
    ((meromorphic_of_differentiable hP).meromorphicOn.circleIntegrable_posLog_norm)
    ((circleIntegrable_congr_codiscreteWithin hcod_eq.symm).mp hint_maj) fun w _ ↦ le_max_left _ _
  rwa [circleAverage_congr_codiscreteWithin hcod_eq hr0.ne', ← proximity_top] at havg_le

/-- **Clunie's lemma for entire functions**: let `h, P, Q, a : ℂ → ℂ` be entire functions with
`h` not identically zero (`∃ z₀, h z₀ ≠ 0`), and let `m, d, k : ℕ` satisfy
`∀ z, h z ^ m * P z = Q z`, where on `{z | h z ≠ 0 ∧ ‖h z‖ ≤ 1}` we have
`‖P z‖ ≤ ‖a z‖ * (1 + ∑ j < k, ‖iteratedDeriv j h z / h z‖) ^ d`, and on `{z | 1 ≤ ‖h z‖}` we have
`‖Q z‖ ≤ ‖a z‖ * ‖h z‖ ^ m * (1 + ∑ j < k, ‖iteratedDeriv j h z / h z‖) ^ d`.
Then outside a measurable set `E ⊆ ℝ` of finite Lebesgue measure, there exists `C ≥ 1` such that
for all `r ≥ 1` with `r ∉ E`,
`proximity P ⊤ r ≤ proximity a ⊤ r + C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1)`. -/
theorem exists_proximity_le_of_mul_eq_diffPoly {h P Q a : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hP : Differentiable ℂ P) (ha : Differentiable ℂ a)
    (hh_ne : ∃ z₀ : ℂ, h z₀ ≠ 0) {m d k : ℕ}
    (heq : ∀ z : ℂ, h z ^ m * P z = Q z)
    (hP_small : ∀ z : ℂ, h z ≠ 0 → ‖h z‖ ≤ 1 →
      ‖P z‖ ≤ ‖a z‖ * (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h z / h z‖) ^ d)
    (hQ_large : ∀ z : ℂ, 1 ≤ ‖h z‖ →
      ‖Q z‖ ≤ ‖a z‖ * ‖h z‖ ^ m *
        (1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h z / h z‖) ^ d) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity P ⊤ r ≤
          proximity a ⊤ r + C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := by
  obtain ⟨E, hEm, hEt, C₀, hC₀1, hEC₀⟩ := exists_exceptional_circleAverage_sum_logDeriv_le hh k
  refine ⟨E, hEm, hEt, (d : ℝ) * C₀ + 1,
    le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) (zero_le_one.trans hC₀1)),
    fun r hr1 hnE ↦ ?_⟩
  let S : ℂ → ℝ := fun w ↦ 1 + ∑ j ∈ Finset.range k, ‖iteratedDeriv j h w / h w‖
  have hint_a : CircleIntegrable (fun w ↦ log⁺ ‖a w‖) 0 r :=
    (meromorphic_of_differentiable ha).meromorphicOn.circleIntegrable_posLog_norm
  have hint_dS : CircleIntegrable ((d : ℝ) • fun w ↦ log⁺ (S w)) 0 r :=
    (circleIntegrable_posLog_sum_logDeriv hh k r).const_smul
  have havg_le := proximity_le_circleAverage_of_ne_zero hh hP hh_ne (zero_lt_one.trans_le hr1)
    (hint_a.add hint_dS) fun w hw ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply]; rw [smul_eq_mul]
      have hpt : ‖P w‖ ≤ ‖a w‖ * S w ^ d := by
        rcases le_or_gt ‖h w‖ 1 with hle | hgt
        · exact hP_small w hw hle
        · refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans hgt) m)
          calc ‖P w‖ * ‖h w‖ ^ m = ‖Q w‖ := by rw [← heq w, norm_mul, norm_pow, mul_comm]
            _ ≤ ‖a w‖ * ‖h w‖ ^ m * S w ^ d := hQ_large w hgt.le
            _ = (‖a w‖ * S w ^ d) * ‖h w‖ ^ m := by ring
      have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg (P w))) hpt
      have h2 := posLog_mul (x := ‖a w‖) (y := S w ^ d); rw [posLog_pow] at h2; linarith
  rw [circleAverage_add hint_a hint_dS, ← proximity_top, circleAverage_smul, smul_eq_mul] at havg_le
  nlinarith [mul_le_mul_of_nonneg_left (hEC₀ hr1 hnE) (Nat.cast_nonneg d),
    posLog_nonneg (x := characteristic h ⊤ r), Real.log_nonneg hr1]

/-! ### Section 4: Logarithmically Small Entire Functions and Polynomial Growth Reduction -/

/-- An entire function `a : ℂ → ℂ` is *logarithmically small* relative to `h : ℂ → ℂ` if there
exist a measurable set `E ⊆ ℝ` of finite Lebesgue measure and a constant `C ≥ 1` such that
`characteristic a ⊤ r ≤ C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1)` for all `r ≥ 1`
outside `E`. -/
def IsLogSmallEntire (a h : ℂ → ℂ) : Prop :=
  Differentiable ℂ a ∧
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        characteristic a ⊤ r ≤ C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1)

/-- Explicit unfolding formula for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_def (a h : ℂ → ℂ) :
    IsLogSmallEntire a h =
      (Differentiable ℂ a ∧
        ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
          ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
            characteristic a ⊤ r ≤ C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1)) := rfl

/-- Characterization of `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_iff (a h : ℂ → ℂ) :
    IsLogSmallEntire a h ↔
      Differentiable ℂ a ∧
        ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 1 ≤ C ∧
          ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
            characteristic a ⊤ r ≤ C * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := Iff.rfl

/-- An entire function satisfying `IsLogSmallEntire a h` is entire (`Differentiable ℂ a`). -/
theorem IsLogSmallEntire.differentiable {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    Differentiable ℂ a := ha.1

private lemma posLog_add_le_add_one (x y : ℝ) : log⁺ (x + y) ≤ log⁺ x + log⁺ y + 1 := by
  linarith [Real.posLog_add (x := x) (y := y), Real.log_le_sub_one_of_pos zero_lt_two]

/-- Every constant function is logarithmically small relative to any `h : ℂ → ℂ`. -/
theorem isLogSmallEntire_const (c : ℂ) (h : ℂ → ℂ) : IsLogSmallEntire (fun _ ↦ c) h :=
  ⟨differentiable_const c, ∅, MeasurableSet.empty, by simp, log⁺ ‖c‖ + 1,
    le_add_of_nonneg_left posLog_nonneg, fun r hr1 _ ↦ by
      rw [characteristic_const]
      nlinarith [posLog_nonneg (x := ‖c‖), posLog_nonneg (x := characteristic h ⊤ r),
        Real.log_nonneg hr1]⟩

/-- Sum closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_add {a b h : ℂ → ℂ} (ha : IsLogSmallEntire a h)
    (hb : IsLogSmallEntire b h) : IsLogSmallEntire (a + b) h := by
  obtain ⟨hda, Ea, hEam, hEat, Ca, _, hCa⟩ := ha; obtain ⟨hdb, Eb, hEbm, hEbt, Cb, _, hCb⟩ := hb
  exact ⟨hda.add hdb, Ea ∪ Eb, hEam.union hEbm, measure_union_lt_top hEat hEbt,
    Ca + Cb + 1, by linarith, fun r hr1 hnE ↦ by
      nlinarith [characteristic_add_top_le (meromorphic_of_differentiable hda)
          (meromorphic_of_differentiable hdb) hr1, hCa hr1 (hnE ∘ Or.inl), hCb hr1 (hnE ∘ Or.inr),
        Real.log_le_sub_one_of_pos zero_lt_two, posLog_nonneg (x := characteristic h ⊤ r),
        Real.log_nonneg hr1]⟩

/-- Negation closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_neg {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    IsLogSmallEntire (-a) h := by
  obtain ⟨hda, Ea, hEam, hEat, Ca, hCa1, hCa⟩ := ha
  refine ⟨hda.neg, Ea, hEam, hEat, Ca, hCa1, fun r hr1 hnE ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable hda.neg r, proximity_top,
    show (fun w : ℂ ↦ log⁺ ‖(-a) w‖) = fun w ↦ log⁺ ‖a w‖ by ext w; simp,
    ← proximity_top, ← characteristic_top_eq_proximity_of_differentiable hda r]
  exact hCa hr1 hnE

/-- Difference closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_sub {a b h : ℂ → ℂ} (ha : IsLogSmallEntire a h)
    (hb : IsLogSmallEntire b h) : IsLogSmallEntire (a - b) h := by
  simpa [sub_eq_add_neg] using isLogSmallEntire_add ha (isLogSmallEntire_neg hb)

/-- Product closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_mul {a b h : ℂ → ℂ} (ha : IsLogSmallEntire a h)
    (hb : IsLogSmallEntire b h) : IsLogSmallEntire (a * b) h := by
  obtain ⟨hda, Ea, hEam, hEat, Ca, _, hCa⟩ := ha; obtain ⟨hdb, Eb, hEbm, hEbt, Cb, _, hCb⟩ := hb
  exact ⟨hda.mul hdb, Ea ∪ Eb, hEam.union hEbm, measure_union_lt_top hEat hEbt,
    Ca + Cb, by linarith, fun r hr1 hnE ↦ by
      linarith [characteristic_mul_top_le_add (meromorphic_of_differentiable hda)
        (meromorphic_of_differentiable hdb) hr1, hCa hr1 (hnE ∘ Or.inl), hCb hr1 (hnE ∘ Or.inr)]⟩

/-- Square closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_sq {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    IsLogSmallEntire (fun z ↦ a z ^ 2) h := by
  rw [show (fun z ↦ a z ^ 2) = a * a by ext z; exact sq (a z)]; exact isLogSmallEntire_mul ha ha

/-- Scalar-multiple closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_const_mul (c : ℂ) {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    IsLogSmallEntire (fun z ↦ c * a z) h := isLogSmallEntire_mul (isLogSmallEntire_const c h) ha

/-- Derivative closure for `Complex.IsLogSmallEntire` via Nevanlinna's logarithmic-derivative
lemma. -/
theorem isLogSmallEntire_deriv {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    IsLogSmallEntire (deriv a) h := by
  obtain ⟨hda, Ea, hEam, hEat, Ca, _, hCa⟩ := ha
  obtain ⟨Ed, hEdm, _, hEdt, Cd, hCd1, hCd⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le (meromorphic_of_differentiable hda)
  refine ⟨hda.deriv, Ea ∪ Ed, hEam.union hEdm, measure_union_lt_top hEat hEdt,
    2 * Ca + Cd * (log⁺ Ca + 2), by nlinarith [posLog_nonneg (x := Ca)], fun r hr1 hnE ↦ ?_⟩
  have hTa := hCa hr1 (hnE ∘ Or.inl); have hd := (hCd hr1 (hnE ∘ Or.inr)).2
  let X : ℝ := log⁺ (characteristic h ⊤ r) + Real.log r + 1
  have hX1 : 1 ≤ X := by
    dsimp only [X]; linarith [posLog_nonneg (x := characteristic h ⊤ r), Real.log_nonneg hr1]
  have hposX : log⁺ X ≤ X := (posLog_le_abs X).trans_eq (abs_of_nonneg (zero_le_one.trans hX1))
  have hsum_le : log⁺ (characteristic a ⊤ r) + Real.log r + 1 ≤ (log⁺ Ca + 2) * X := by
    have : Real.log r + 1 ≤ X := by
      dsimp only [X]; linarith [posLog_nonneg (x := characteristic h ⊤ r)]
    have hposTa : log⁺ (characteristic a ⊤ r) ≤ log⁺ Ca + X := by
      linarith [posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1)) hTa,
        posLog_mul (x := Ca) (y := X)]
    nlinarith [posLog_nonneg (x := Ca)]
  have hCd_mul := mul_le_mul_of_nonneg_left hsum_le (zero_le_one.trans hCd1)
  dsimp only [X] at hCd_mul; linarith

/-- Iterated-derivative closure for `Complex.IsLogSmallEntire`. -/
theorem isLogSmallEntire_iteratedDeriv {a h : ℂ → ℂ} (ha : IsLogSmallEntire a h) :
    ∀ j : ℕ, IsLogSmallEntire (iteratedDeriv j a) h
  | 0 => by simpa using ha
  | j + 1 => by
    simpa [iteratedDeriv_succ] using isLogSmallEntire_deriv (isLogSmallEntire_iteratedDeriv ha j)

/-- Division by a nonzero logarithmically small entire function preserves `IsLogSmallEntire`. -/
theorem isLogSmallEntire_of_mul_small {u H h : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hH : IsLogSmallEntire H h) (huH : IsLogSmallEntire (u * H) h) (hH_ne : ∃ z₀ : ℂ, H z₀ ≠ 0) :
    IsLogSmallEntire u h := by
  obtain ⟨hdH, EH, hEHm, hEHt, CH, _, hCH⟩ := hH
  obtain ⟨hduH, EuH, hEuHm, hEuHt, CuH, _, hCuH⟩ := huH
  have hmer_H := meromorphic_of_differentiable hdH
  have hcod_eq : (u * H) * H⁻¹ =ᶠ[codiscrete ℂ] u := by
    filter_upwards [hmer_H.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ meromorphicOrderAt_ne_top_of_exists_ne_zero hdH hH_ne z] with z hz
    simp [mul_assoc, mul_inv_cancel₀ hz]
  let c₀ : ℝ := max |Real.log ‖H 0‖| |Real.log ‖meromorphicTrailingCoeffAt H 0‖|
  have hc₀_nn : 0 ≤ c₀ := le_max_of_le_left (abs_nonneg _)
  refine ⟨hu, EH ∪ EuH, hEHm.union hEuHm, measure_union_lt_top hEHt hEuHt,
    CuH + CH + c₀, by linarith, fun r hr1 hnE ↦ ?_⟩
  rw [← characteristic_congr_codiscrete hcod_eq (zero_lt_one.trans_le hr1).ne']
  have hsub : |characteristic H ⊤ r - characteristic H⁻¹ ⊤ r| ≤ c₀ :=
    characteristic_sub_characteristic_inv_le hmer_H (R := r)
  nlinarith [characteristic_mul_top_le_add (meromorphic_of_differentiable hduH) hmer_H.inv hr1,
    neg_abs_le (characteristic H ⊤ r - characteristic H⁻¹ ⊤ r),
    hCH hr1 (hnE ∘ Or.inl), hCuH hr1 (hnE ∘ Or.inr),
    posLog_nonneg (x := characteristic h ⊤ r), Real.log_nonneg hr1]

/-- Pointwise logarithmic-derivative sum criterion for `IsLogSmallEntire`. -/
theorem isLogSmallEntire_of_pointwise_logDeriv_sum_bound {f h : ℂ → ℂ} {N : ℕ}
    (A : Fin N → ℂ → ℂ) {c₀ : ℝ} (K D : ℕ) (hf : Differentiable ℂ f) (hh : Differentiable ℂ h)
    (hh_ne : ∃ z₀ : ℂ, h z₀ ≠ 0) (hc₀ : 1 ≤ c₀) (hA : ∀ i : Fin N, IsLogSmallEntire (A i) h)
    (hpt : ∀ w : ℂ, h w ≠ 0 → ‖f w‖ ≤ (c₀ * ∑ i : Fin N, ‖A i w‖) *
      (1 + ∑ j ∈ Finset.range K, ‖iteratedDeriv j h w / h w‖) ^ D) :
    IsLogSmallEntire f h := by
  obtain ⟨ES, hESm, hESt, CS, hCS1, hECS⟩ := exists_exceptional_circleAverage_sum_logDeriv_le hh K
  choose EA hEAm hEAt CA hCA1 hECA using fun i : Fin N ↦ (hA i).2
  let c1 : ℝ := Real.log c₀ + Real.log (max 1 (N : ℝ))
  let Ctot : ℝ := c1 + (∑ i : Fin N, CA i) + (D : ℝ) * CS + 1
  have hc1_nn : 0 ≤ c1 := add_nonneg (Real.log_nonneg hc₀) (Real.log_nonneg (le_max_left 1 _))
  have hCAsum_nn : 0 ≤ ∑ i : Fin N, CA i := Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hCA1 i)
  have hDCS_nn : 0 ≤ (D : ℝ) * CS := mul_nonneg (Nat.cast_nonneg D) (zero_le_one.trans hCS1)
  refine ⟨hf, ES ∪ ⋃ i ∈ (Finset.univ : Finset (Fin N)), EA i,
    hESm.union (Finset.measurableSet_biUnion _ fun i _ ↦ hEAm i),
    measure_union_lt_top hESt (measure_biUnion_lt_top Finset.univ.finite_toSet fun i _ ↦ hEAt i),
    Ctot, by dsimp only [Ctot]; linarith, fun r hr1 hnE ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable hf r]
  let S : ℂ → ℝ := fun w ↦ 1 + ∑ j ∈ Finset.range K, ‖iteratedDeriv j h w / h w‖
  have hint_Ai : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      CircleIntegrable (fun w : ℂ ↦ log⁺ ‖A i w‖) 0 r := fun i _ ↦
    (meromorphic_of_differentiable (hA i).1).meromorphicOn.circleIntegrable_posLog_norm
  have hint_Asum := CircleIntegrable.fun_sum Finset.univ hint_Ai
  have hint_dS : CircleIntegrable ((D : ℝ) • fun w ↦ log⁺ (S w)) 0 r :=
    (circleIntegrable_posLog_sum_logDeriv hh K r).const_smul
  have hint_cA := (circleIntegrable_const c1 0 r).add hint_Asum
  have havg_le := proximity_le_circleAverage_of_ne_zero hh hf hh_ne (zero_lt_one.trans_le hr1)
    (hint_cA.add hint_dS) fun w hw ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply]; rw [smul_eq_mul]
      have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg (f w))) (hpt w hw)
      have h2 := posLog_mul (x := c₀ * ∑ i : Fin N, ‖A i w‖) (y := S w ^ D); rw [posLog_pow] at h2
      have h4 := Real.posLog_sum Finset.univ (fun i : Fin N ↦ ‖A i w‖)
      rw [Finset.card_univ, Fintype.card_fin] at h4
      have h4' : Real.log (N : ℝ) ≤ Real.log (max 1 (N : ℝ)) := by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) (le_max_right 1 _)
      have hc₀_pl : log⁺ c₀ = Real.log c₀ :=
        posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hc₀)]; exact hc₀)
      dsimp only [c1]; linarith [Real.posLog_mul (x := c₀) (y := ∑ i : Fin N, ‖A i w‖)]
  rw [circleAverage_add hint_cA hint_dS,
    circleAverage_add (circleIntegrable_const c1 0 r) hint_Asum,
    circleAverage_const, circleAverage_fun_sum hint_Ai, circleAverage_smul, smul_eq_mul] at havg_le
  have hA_bound : ∑ i : Fin N, circleAverage (fun w ↦ log⁺ ‖A i w‖) 0 r ≤
      (∑ i : Fin N, CA i) * (log⁺ (characteristic h ⊤ r) + Real.log r + 1) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← proximity_top, ← characteristic_top_eq_proximity_of_differentiable (hA i).1 r]
    exact hECA i hr1 fun hm ↦ hnE (Or.inr (Set.mem_biUnion hi hm))
  have hDS_mul := mul_le_mul_of_nonneg_left (hECS hr1 (hnE ∘ Or.inl)) (Nat.cast_nonneg D)
  dsimp only [Ctot]
  nlinarith [posLog_nonneg (x := characteristic h ⊤ r), Real.log_nonneg hr1]

/-- **Self-smallness forces polynomiality**: any entire function `h : ℂ → ℂ` that is
logarithmically small relative to itself (`IsLogSmallEntire h h`) is a polynomial. -/
theorem exists_polynomial_of_isLogSmallEntire_self {h : ℂ → ℂ} (hh : IsLogSmallEntire h h) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, h z = P.eval z := by
  obtain ⟨hdh, E, _, hEt, C, hC1, hC⟩ := hh
  have hmer := meromorphic_of_differentiable hdh
  have hlog_linear : ∀ T : ℝ, 0 ≤ T → C * log⁺ T ≤ T / 2 + C * (Real.log (2 * C) + 1) := by
    intro T hT; rcases le_or_gt T 1 with hle | hgt
    · rw [(posLog_eq_zero_iff T).mpr (by rwa [abs_of_nonneg hT]), mul_zero]
      nlinarith [Real.log_nonneg (by linarith : 1 ≤ 2 * C)]
    · have hC_pos : 0 < C := zero_lt_one.trans_le hC1
      have hT_pos : 0 < T := zero_lt_one.trans hgt
      rw [posLog_eq_log (by rw [abs_of_nonneg hT]; exact hgt.le)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hT_pos (by positivity : 0 < 2 * C))
      rw [Real.log_div hT_pos.ne' (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
      have h3 : C * (T / (2 * C) - 1) = T / 2 - C := by field_simp [hC_pos.ne']
      linarith
  let B : ℝ := 2 * C * (Real.log (2 * C) + 2)
  have hT_notin : ∀ r : ℝ, 1 ≤ r → r ∉ E → characteristic h ⊤ r ≤ 2 * C * Real.log r + B :=
    fun r hr1 hnE ↦ by
      dsimp only [B]
      linarith [hC hr1 hnE, hlog_linear (characteristic h ⊤ r) (characteristic_nonneg hr1)]
  let L : ℝ := (volume E).toReal + 1
  have hnot_all_mem : ∀ r : ℝ, ∃ s ∈ Icc r (r + L), s ∉ E := fun r ↦ by
    by_contra hall; push Not at hall
    have hvol_le : volume (Icc r (r + L)) ≤ volume E := measure_mono hall
    rw [Real.volume_Icc, show r + L - r = L by ring] at hvol_le
    have hlt : ENNReal.ofReal ((volume E).toReal) < ENNReal.ofReal L :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by dsimp only [L]; linarith)
    rw [ENNReal.ofReal_toReal hEt.ne] at hlt; exact lt_irrefl _ (hlt.trans_le hvol_le)
  obtain ⟨N, hN⟩ := exists_nat_ge (6 * C)
  have hpow : h =O[Bornology.cobounded ℂ] (· ^ N) := by
    refine IsBigO.of_bound (Real.exp (3 * (2 * C * Real.log 3 + B))) ?_
    filter_upwards [eventually_cobounded_le_norm (max 1 L)] with w hw
    have hw1 : 1 ≤ ‖w‖ := (le_max_left 1 L).trans hw
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
    obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_nE⟩ := hnot_all_mem (2 * ‖w‖)
    have hs1 : 1 ≤ s := by linarith
    have hTs_le := characteristic_monotoneOn hmer (mul_pos zero_lt_two hw0)
      (zero_lt_one.trans_le hs1) hs_lo
    have hpl :=
      posLog_norm_le_characteristic_of_differentiable hdh w (show ‖w‖ < 2 * ‖w‖ by linarith)
    rw [show (2 * ‖w‖ + ‖w‖) / (2 * ‖w‖ - ‖w‖) = 3 by field_simp [hw0.ne']; ring] at hpl
    have hlogs : Real.log s ≤ Real.log 3 + Real.log ‖w‖ := by
      rw [← Real.log_mul (by norm_num) hw0.ne']
      exact Real.log_le_log (zero_lt_one.trans_le hs1) (by linarith [(le_max_right 1 L).trans hw])
    have hpl_bound : posLog ‖h w‖ ≤ (N : ℝ) * Real.log ‖w‖ + 3 * (2 * C * Real.log 3 + B) := by
      nlinarith [hT_notin s hs1 hs_nE, mul_le_mul_of_nonneg_right hN (Real.log_nonneg hw1),
        zero_le_one.trans hC1]
    have hnorm_le_exp : ‖h w‖ ≤ Real.exp (posLog ‖h w‖) := by
      rcases le_or_gt ‖h w‖ 1 with hle | h1
      · exact hle.trans (Real.one_le_exp posLog_nonneg)
      · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le),
          Real.exp_log (zero_lt_one.trans h1)]
    refine (hnorm_le_exp.trans (Real.exp_le_exp.mpr hpl_bound)).trans_eq ?_
    rw [Real.exp_add, mul_comm, norm_pow, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hw0, mul_comm (Real.log ‖w‖)]
  obtain ⟨P, _, hP⟩ := hdh.exists_eq_polynomial_eval_of_isBigO_pow hpow
  exact ⟨P, congr_fun hP⟩

/-- If `g` is entire with polynomial derivative `deriv g z = P.eval z` and `diffBell n g` is
nowhere zero for some `n ≥ 2`, then `deriv g` is a nonzero constant. -/
theorem exists_const_deriv_of_polynomial_diffBell_ne_zero {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {P : Polynomial ℂ} (hP : ∀ z : ℂ, deriv g z = P.eval z)
    {n : ℕ} (hn : 2 ≤ n) (hBn : ∀ z : ℂ, diffBell n g z ≠ 0) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ z : ℂ, deriv g z = α := by
  rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg_pos
  · refine ⟨P.coeff 0, ?_, fun z ↦ by rw [hP z, Polynomial.eq_C_of_natDegree_eq_zero hdeg0]; simp⟩
    intro hc0
    have hP0 : ∀ z : ℂ, deriv g z = 0 := fun z ↦ by
      rw [hP z, Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0]; simp
    have hBk0 : ∀ k : ℕ, 1 ≤ k → diffBell k g = fun _ ↦ (0 : ℂ) := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        ext z; cases k with
        | zero => simp [diffBell_succ, hP0 z, show deriv (diffBell 0 g) z = 0 from deriv_const z 1]
        | succ m => rw [diffBell_succ, ih (Nat.succ_pos m), deriv_const z (0 : ℂ), hP0 z]; simp
    exact hBn 0 (congr_fun (hBk0 n (by omega)) 0)
  · exfalso
    obtain ⟨L, hlen, _, hsum⟩ := exists_diffBellTail_eq_sum_diffMonomial hg n
    let Q_tail : Polynomial ℂ :=
      (L.map fun l : List ℕ ↦ (l.map fun j ↦ Polynomial.derivative^[j] P).prod).sum
    have hQt_ev : ∀ z : ℂ, (L.map fun l ↦ diffMonomial (deriv g) l z).sum = Q_tail.eval z := by
      intro z; dsimp only [Q_tail]; rw [Polynomial.eval_listSum, List.map_map]
      congr 1; refine List.map_congr_left fun l _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [diffMonomial_def, funext hP, Polynomial.eval_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun j _ ↦
        congrFun (Polynomial.iteratedDeriv P j) z)
    have hQt_lt : Q_tail.natDegree < (P ^ n).natDegree := by
      rw [Polynomial.natDegree_pow P n]
      have hd_pos : 0 < n * P.natDegree := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hdeg_pos)
      have hlist_lt : ∀ M : List (List ℕ), (∀ l ∈ M, l.length + 1 ≤ n) →
          ((M.map fun l : List ℕ ↦ (l.map fun j ↦ Polynomial.derivative^[j] P).prod).sum).natDegree
            < n * P.natDegree := fun M hM ↦ by
        induction M with
        | nil => simpa using hd_pos
        | cons l ls ih =>
          simp only [List.map_cons, List.sum_cons]
          refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_
            (ih fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)))
          have hl_le : ((l.map fun j ↦ Polynomial.derivative^[j] P).prod).natDegree ≤
              l.length * P.natDegree := by
            clear ih hM; induction l with
            | nil => simp
            | cons j tl iht =>
              simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
              have hj : (Polynomial.derivative^[j] P).natDegree ≤ P.natDegree := by
                clear iht tl; induction j with
                | zero => simp
                | succ j ihj =>
                  rw [Function.iterate_succ_apply']
                  exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans ihj)
              exact Polynomial.natDegree_mul_le.trans (by omega)
          exact hl_le.trans_lt (Nat.mul_lt_mul_of_pos_right
            (by have := hM l (List.mem_cons_self ..); omega) (Nat.pos_of_ne_zero hdeg_pos))
      exact hlist_lt L hlen
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root (f := P ^ n + Q_tail)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hQt_lt, Polynomial.natDegree_pow]
        exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hdeg_pos)))
    exact hBn z₀ ((by rw [diffBell_eq_pow_add_tail, hP z₀, hsum z₀, hQt_ev z₀]; simp :
      diffBell n g z₀ = (P ^ n + Q_tail).eval z₀).trans hz₀)

/-- If `g, ψ : ℂ → ℂ` are entire with `exp ∘ ψ = diffBell n g` and `deriv g` is not identically
zero, then `deriv ψ` is logarithmically small relative to `deriv g`. -/
theorem isLogSmallEntire_logDeriv_diffBell {g ψ : ℂ → ℂ} {n : ℕ} (hg : Differentiable ℂ g)
    (hψ : Differentiable ℂ ψ) (hψ_exp : ∀ z : ℂ, Complex.exp (ψ z) = diffBell n g z)
    (hh_ne : ∃ z₀ : ℂ, deriv g z₀ ≠ 0) :
    IsLogSmallEntire (deriv ψ) (deriv g) := by
  let h : ℂ → ℂ := deriv g
  have hB_diff := differentiable_diffBell hg n
  have hBn : ∀ z : ℂ, diffBell n g z ≠ 0 := fun z ↦ hψ_exp z ▸ Complex.exp_ne_zero (ψ z)
  have hlogB : ∀ z : ℂ, deriv ψ z = logDeriv (diffBell n g) z := fun z ↦ by
    have hd_B : deriv (diffBell n g) z = diffBell n g z * deriv ψ z := by
      rw [show diffBell n g = fun w ↦ Complex.exp (ψ w) from funext fun w ↦ (hψ_exp w).symm]
      exact ((Complex.hasDerivAt_exp (ψ z)).comp z (hψ z).hasDerivAt).deriv
    rw [logDeriv_apply, hd_B, mul_div_cancel_left₀ _ (hBn z)]
  obtain ⟨Ed, hEdm, _, hEdt, Cd, hCd1, hCd⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le (meromorphic_of_differentiable hB_diff)
  obtain ⟨ES, hESm, hESt, CS, hCS1, hECS⟩ :=
    exists_exceptional_circleAverage_sum_logDeriv_le hg.deriv n
  obtain ⟨C_tail, hCt1, htail⟩ := norm_diffBellTail_le_aux hg n
  let C_B : ℝ := n + C_tail + Real.log 2 + 2 + n * CS
  have hB_char : ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ ES →
      characteristic (diffBell n g) ⊤ r ≤
        C_B * (characteristic h ⊤ r + log⁺ (characteristic h ⊤ r) + Real.log r + 1) := by
    intro r hr1 hnE
    rw [characteristic_top_eq_proximity_of_differentiable hB_diff r]
    let S : ℂ → ℝ := fun w ↦ 1 + ∑ j ∈ Finset.range n, ‖iteratedDeriv j h w / h w‖
    have hint_h0 : CircleIntegrable (fun w ↦ log⁺ ‖h w‖) 0 r :=
      (meromorphic_of_differentiable hg.deriv).meromorphicOn.circleIntegrable_posLog_norm
    have hint_h : CircleIntegrable ((n : ℝ) • fun w ↦ log⁺ ‖h w‖) 0 r := hint_h0.const_smul
    have hint_S : CircleIntegrable ((n : ℝ) • fun w ↦ log⁺ (S w)) 0 r :=
      (circleIntegrable_posLog_sum_logDeriv hg.deriv n r).const_smul
    have hint_c := circleIntegrable_const (Real.log (C_tail + 1)) 0 r
    have hS1 : ∀ w : ℂ, 1 ≤ S w :=
      fun w ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have havg_le := proximity_le_circleAverage_of_ne_zero hg.deriv hB_diff hh_ne
      (zero_lt_one.trans_le hr1) (hint_h.add (hint_S.add hint_c)) fun w hw ↦ by
        have hB_norm : ‖diffBell n g w‖ ≤ (C_tail + 1) * max 1 ‖h w‖ ^ n * S w ^ n := by
          have h1 : ‖h w‖ ^ n ≤ max 1 ‖h w‖ ^ n * S w ^ n :=
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1 : ℝ) _) n).trans
              (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hS1 w)))
          have h2 : max 1 ‖h w‖ ^ (n - 1) * S w ^ (n - 1) ≤ max 1 ‖h w‖ ^ n * S w ^ n :=
            mul_le_mul (pow_le_pow_right₀ (le_max_left (1 : ℝ) _) (Nat.sub_le n 1))
              (pow_le_pow_right₀ (hS1 w) (Nat.sub_le n 1)) (by positivity) (by positivity)
          have htri : ‖diffBell n g w‖ ≤ ‖h w‖ ^ n + ‖diffBellTail n g w‖ := by
            rw [diffBell_eq_pow_add_tail, ← norm_pow]
            exact norm_add_le (deriv g w ^ n) (diffBellTail n g w)
          nlinarith [htail w hw, zero_le_one.trans hCt1]
        have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hB_norm
        have h2 := posLog_mul (x := (C_tail + 1) * max 1 ‖h w‖ ^ n) (y := S w ^ n)
        have h3 := posLog_mul (x := C_tail + 1) (y := max 1 ‖h w‖ ^ n)
        rw [posLog_pow] at h2; rw [posLog_pow] at h3
        have hmax : log⁺ (max 1 ‖h w‖) = log⁺ ‖h w‖ := by
          rcases le_or_gt ‖h w‖ 1 with hle | hgt
          · rw [max_eq_left hle, Real.posLog_one,
              (posLog_eq_zero_iff ‖h w‖).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])]
          · rw [max_eq_right hgt.le]
        have h4 : log⁺ (C_tail + 1) = Real.log (C_tail + 1) :=
          posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; linarith)
        rw [hmax, h4] at h3
        dsimp only [Pi.add_apply, Pi.smul_apply]; rw [smul_eq_mul, smul_eq_mul]; linarith
    rw [circleAverage_add hint_h (hint_S.add hint_c), circleAverage_add hint_S hint_c,
      circleAverage_smul, circleAverage_smul, circleAverage_const, smul_eq_mul, smul_eq_mul,
      ← proximity_top, ← characteristic_top_eq_proximity_of_differentiable hg.deriv r] at havg_le
    have hS_avg := mul_le_mul_of_nonneg_left (hECS hr1 hnE) (Nat.cast_nonneg n)
    have hC_tail_log : Real.log (C_tail + 1) ≤ C_tail :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hCS_nn : 0 ≤ (n : ℝ) * CS := mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hCS1)
    dsimp only [C_B, h]
    nlinarith [characteristic_nonneg (f := deriv g) (a := ⊤) hr1,
      posLog_nonneg (x := characteristic (deriv g) ⊤ r), Real.log_nonneg hr1,
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) n]
  have hC_B1 : 1 ≤ C_B := by
    dsimp only [C_B]
    linarith [Nat.cast_nonneg (α := ℝ) n, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (zero_le_one.trans hCS1)]
  refine ⟨hψ.deriv, Ed ∪ ES, hEdm.union hESm, measure_union_lt_top hEdt hESt,
    Cd * (Real.log C_B + 4), by have := Real.log_nonneg hC_B1; nlinarith, fun r hr1 hnE ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable hψ.deriv r,
    show deriv ψ = logDeriv (diffBell n g) from funext hlogB]
  have hd := (hCd hr1 (hnE ∘ Or.inl)).1; have hB := hB_char hr1 (hnE ∘ Or.inr)
  let T : ℝ := characteristic h ⊤ r; let X : ℝ := log⁺ T + Real.log r + 1
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith [posLog_nonneg (x := T), Real.log_nonneg hr1]
  have hposX : log⁺ X ≤ X := (posLog_le_abs X).trans_eq (abs_of_nonneg (zero_le_one.trans hX1))
  have hpos_B : log⁺ (characteristic (diffBell n g) ⊤ r) ≤ Real.log C_B + 2 * X + 1 := by
    have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1))
      (hB.trans_eq (by ring : C_B * (T + log⁺ T + Real.log r + 1) = C_B * (T + X)))
    have hCB_eq : log⁺ C_B = Real.log C_B :=
      posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hC_B1)]; exact hC_B1)
    have hposT_le : log⁺ T ≤ X := by dsimp only [X]; linarith [Real.log_nonneg hr1]
    linarith [posLog_mul (x := C_B) (y := T + X), posLog_add_le_add_one T X]
  have hsum : log⁺ (characteristic (diffBell n g) ⊤ r) + Real.log r + 1 ≤
      (Real.log C_B + 4) * X := by
    have hr_le : Real.log r + 1 ≤ X := by dsimp only [X]; linarith [posLog_nonneg (x := T)]
    nlinarith [Real.log_nonneg hC_B1]
  have := mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hCd1)
  dsimp only [X] at this; linarith

/-- Positive witness for `Complex.IsLogSmallEntire`: the constant function `1` is logarithmically
small relative to `id`. -/
theorem isLogSmallEntire_one_id : IsLogSmallEntire (fun _ : ℂ ↦ (1 : ℂ)) id :=
  isLogSmallEntire_const 1 id

/-- Negative witness for `Complex.IsLogSmallEntire`: `Complex.exp` is not logarithmically small
relative to `id`. -/
theorem not_isLogSmallEntire_cexp_id : ¬ IsLogSmallEntire Complex.exp id := by
  rintro ⟨_, E, hEm, hEt, C, hC1, hC⟩
  have hlog_id : ∀ r : ℝ, 1 ≤ r → characteristic id ⊤ r ≤ Real.log r + 1 := fun r hr1 ↦ by
    rw [characteristic_top_eq_proximity_of_differentiable differentiable_id r, proximity_top]
    have havg : circleAverage (fun x : ℂ ↦ log⁺ ‖id x‖) 0 r = log⁺ r := by
      rw [circleAverage_def]
      simp only [id_eq, norm_circleMap_zero, abs_of_pos (zero_lt_one.trans_le hr1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    rw [havg, posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hr1)]; exact hr1)]
    linarith
  have hexp_self : IsLogSmallEntire Complex.exp Complex.exp := by
    refine ⟨Complex.differentiable_exp, E, hEm, hEt, 2 * C, by linarith, fun r hr1 hnE ↦ ?_⟩
    have h1 := hC hr1 hnE
    have h2 := hlog_id r hr1
    have hX1 : 1 ≤ Real.log r + 1 := by linarith [Real.log_nonneg hr1]
    have hpos : log⁺ (characteristic id ⊤ r) ≤ Real.log r + 1 :=
      (posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1)) h2).trans
        ((posLog_le_abs _).trans_eq (abs_of_nonneg (zero_le_one.trans hX1)))
    nlinarith [posLog_nonneg (x := characteristic Complex.exp ⊤ r), Real.log_nonneg hr1]
  obtain ⟨P, hP⟩ := exists_polynomial_of_isLogSmallEntire_self hexp_self
  rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg_pos
  · have hc0 := hP 0; have hc1 := hP 1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hc0 hc1
    simp only [Polynomial.eval_C, Complex.exp_zero] at hc0 hc1
    have hre : (Complex.exp 1).re = 1 := by rw [hc1, ← hc0]; simp
    rw [show (Complex.exp 1).re = Real.exp 1 by simpa using Complex.exp_ofReal_re 1] at hre
    linarith [Real.add_one_lt_exp one_ne_zero]
  · obtain ⟨z₀, hz₀⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp
      (Nat.pos_of_ne_zero hdeg_pos))
    exact Complex.exp_ne_zero z₀ ((hP z₀).trans hz₀)

end Complex
