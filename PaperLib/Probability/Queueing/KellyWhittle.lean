/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic
public import PaperLib.Probability.Queueing.KellyWhittleCore

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Kelly–Whittle Normalizing Constant Formulas and Asymptotics

Closed-form normalizing constants and exact-order large-population asymptotics for Kelly–Whittle
queueing networks built on `PaperLib.Probability.Queueing.KellyWhittleCore`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Infinite-server closed form**: multinomial evaluation of `kwNormConst` for
   `ProbabilityTheory.kwInfServerWeight`.
2. **Harrison's single-server theorem**: closed-form normalizing constant identity via Lagrange
   interpolation and exact asymptotic limit as population `N → ∞`.
3. **George–Xia–Squillante Theorem 4**: exact-order normalizing constant asymptotic for mixed
   multi-server and infinite-server networks with arbitrary bottleneck multiplicity, via formal
   power series factorization and Tannery's dominated convergence theorem.
4. **Two-station examples and sharpness**: explicit 2-station routing matrix, concrete witnesses,
   and reducible non-uniqueness counterexample.

## Main definitions

* `ProbabilityTheory.kwInfServerWeight`: infinite-server product weight `∏ j, (n j)!⁻¹`.
* `ProbabilityTheory.StationServerKind`,
  `ProbabilityTheory.stationServerWeight`,
  `ProbabilityTheory.stationServerUtil`: station discipline (infinite-server or
  `s : ℕ+` servers), single-station state weight, and per-server utilization.
* `ProbabilityTheory.kwMultiServerFinset`,
  `ProbabilityTheory.kwMaxServerRate`,
  `ProbabilityTheory.kwBottleneckFinset`,
  `ProbabilityTheory.kwGxsFactor`,
  `ProbabilityTheory.kwGxsLimitConst`: bottleneck station set and explicit
  George–Xia–Squillante asymptotic constant.
* `ProbabilityTheory.kwTwoStationMatrix`: concrete symmetric 2-station routing matrix.

## Main results

* `ProbabilityTheory.kwNormConst_kwInfServerWeight`: closed-form infinite-server
  normalizing constant `(∑ j, rho j) ^ N / N!`.
* `ProbabilityTheory.kwNormConst_one_eq_sum_div`,
  `ProbabilityTheory.tendsto_kwNormConst_one_div_pow`: Harrison's single-server identity
  and asymptotic limit.
* `ProbabilityTheory.kwGxsLimitConst_pos`,
  `ProbabilityTheory.tendsto_kwNormConst_stationServerWeight`: positivity and exact-order
  George–Xia–Squillante asymptotic limit.
* `ProbabilityTheory.kwTwoStationMatrix_traffic`,
  `ProbabilityTheory.kwTwoStationJackson_witness`,
  `ProbabilityTheory.kwTwoStation_harrison_and_infServer_witness`,
  `ProbabilityTheory.kwTwoStation_gxs_tied_witness`,
  `ProbabilityTheory.isKellyTrafficSolution_reducible_nonunique`: unique open traffic
  solution for `kwTwoStationMatrix`, concrete 2-station witnesses, and irreducibility sharpness
  counterexample.

## References

* P. G. Harrison, *Technical Note—On Normalizing Constants in Queueing Networks*, Operations
  Research **33** (1985), no. 2, 464–468, doi:10.1287/opre.33.2.464.
* D. K. George, C. H. Xia, and M. S. Squillante, *Exact-Order Asymptotic Analysis for Closed
  Queueing Networks*, Journal of Applied Probability **49** (2012), no. 2, 503–520.
* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley Series in Probability and
  Mathematical Statistics, John Wiley & Sons, Chichester (1979), ISBN 0-471-27601-4.

## Tags

queueing theory, Kelly-Whittle network, normalizing constant, Harrison formula,
George-Xia-Squillante, asymptotics, Tannery theorem
-/

public section

open Filter Finset ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Infinite-server normalizing constant and Harrison's single-server theorem -/

section InfServerAndHarrison

/-- Infinite-server product weight `∏ j, ((n j)!)⁻¹`. -/
@[expose] noncomputable def kwInfServerWeight {J : ℕ} (n : Fin J → ℕ) : ℝ :=
  ∏ j : Fin J, ((n j).factorial : ℝ)⁻¹

/-- Definitional equation for `ProbabilityTheory.kwInfServerWeight`. -/
lemma kwInfServerWeight_def {J : ℕ} (n : Fin J → ℕ) :
    kwInfServerWeight n = ∏ j : Fin J, ((n j).factorial : ℝ)⁻¹ := by rfl

/-- Evaluation of `ProbabilityTheory.kwInfServerWeight`. -/
@[simp, grind =] lemma kwInfServerWeight_apply {J : ℕ} (n : Fin J → ℕ) :
    kwInfServerWeight n = ∏ j : Fin J, ((n j).factorial : ℝ)⁻¹ := by rfl

/-- Strict positivity of `ProbabilityTheory.kwInfServerWeight`. -/
theorem kwInfServerWeight_pos {J : ℕ} (n : Fin J → ℕ) : 0 < kwInfServerWeight n :=
  prod_pos fun j _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n j)))

/-- **Infinite-server normalizing constant**: `kwNormConst kwInfServerWeight rho N =
(∑ j, rho j) ^ N / N!`, proved via the multinomial theorem. -/
theorem kwNormConst_kwInfServerWeight (J : ℕ) (rho : Fin J → ℝ) (N : ℕ) :
    kwNormConst kwInfServerWeight rho N = (∑ j : Fin J, rho j) ^ N / (N.factorial : ℝ) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag univ rho N, ← kwLevelFinset_eq_piAntidiag, kwNormConst_def,
    Finset.sum_div]
  refine sum_congr rfl fun n hn ↦ ?_
  have hmult : (Nat.multinomial univ n : ℝ) = (N.factorial : ℝ) * kwInfServerWeight n := by
    rw [Nat.multinomial, Nat.cast_div (Nat.prod_factorial_dvd_factorial_sum univ n)
      (Nat.cast_ne_zero.mpr (Nat.prod_factorial_pos univ n).ne'), mem_kwLevelFinset.mp hn,
      Nat.cast_prod, kwInfServerWeight_apply, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [hmult, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]

private lemma kwNormConst_one_succ (J : ℕ) (rho : Fin (J + 1) → ℝ) (N : ℕ) :
    kwNormConst (fun _ ↦ 1) rho N =
      ∑ a ∈ range (N + 1), rho 0 ^ a * kwNormConst (fun _ ↦ 1) (fun j ↦ rho j.succ) (N - a) := by
  classical
  have hsplit : ∀ n : Fin (J + 1) → ℕ, (1 : ℝ) * ∏ j : Fin (J + 1), rho j ^ n j =
      rho 0 ^ n 0 * ∏ j : Fin J, rho j.succ ^ n j.succ := fun n ↦ by
    rw [one_mul, Fin.prod_univ_succ]
  rw [kwNormConst_def]
  simp_rw [hsplit, kwNormConst_def, one_mul, mul_sum]
  trans ∑ p ∈ (range (N + 1)).sigma fun a ↦ kwLevelFinset J (N - a),
      rho 0 ^ p.1 * ∏ j : Fin J, rho j.succ ^ p.2 j
  · refine sum_bij (fun n _ ↦ ⟨n 0, fun j ↦ n j.succ⟩) (fun n hn ↦ ?_)
      (fun n₁ _ n₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · have hn' := mem_kwLevelFinset.mp hn
      rw [Fin.sum_univ_succ] at hn'
      refine mem_sigma.mpr ⟨mem_range.mpr ?_, mem_kwLevelFinset.mpr ?_⟩ <;> dsimp only <;> omega
    · ext j
      induction j using Fin.cases with
      | zero => exact congrArg Sigma.fst heq
      | succ k => exact congr_fun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) k
    · refine ⟨Fin.cons p.1 p.2, mem_kwLevelFinset.mpr ?_, rfl⟩
      have hp1 := mem_range.mp (mem_sigma.mp hp).1
      have hp2 := mem_kwLevelFinset.mp (mem_sigma.mp hp).2
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
  · exact Finset.sum_sigma (range (N + 1)) (fun a ↦ kwLevelFinset J (N - a)) _

private lemma geom_sum_pair (x v : ℝ) (hxv : x ≠ v) (N : ℕ) :
    ∑ a ∈ range (N + 1), x ^ a * v ^ (N - a) = (v ^ (N + 1) - x ^ (N + 1)) / (v - x) := by
  induction N with
  | zero => simp [div_self (sub_ne_zero.mpr hxv.symm)]
  | succ N ih =>
    rw [sum_range_succ']
    have hshift : ∀ a ∈ range (N + 1), x ^ (a + 1) * v ^ (N + 1 - (a + 1)) =
        x * (x ^ a * v ^ (N - a)) := fun a _ ↦ by
      rw [Nat.add_sub_add_right, pow_succ']
      ring
    rw [sum_congr rfl hshift, ← mul_sum, ih, pow_zero, one_mul, Nat.sub_zero]
    field_simp [sub_ne_zero.mpr hxv.symm]
    ring

private lemma prod_erase_zero_succ {K : ℕ} (rho : Fin (K + 2) → ℝ) :
    ∏ i ∈ (univ : Finset (Fin (K + 2))).erase 0, (rho 0 - rho i) =
      ∏ j : Fin (K + 1), (rho 0 - rho j.succ) :=
  Finset.prod_bij (fun i _ ↦ i.pred (by simp_all)) (fun _ _ ↦ mem_univ _)
    (fun a _ b _ hab ↦ Fin.pred_inj.mp hab)
    (fun j _ ↦ ⟨j.succ, mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ by simp)

private lemma prod_erase_succ_eq {K : ℕ} (rho : Fin (K + 2) → ℝ) (j : Fin (K + 1)) :
    ∏ i ∈ (univ : Finset (Fin (K + 2))).erase j.succ, (rho j.succ - rho i) =
      (rho j.succ - rho 0) *
        ∏ i ∈ (univ : Finset (Fin (K + 1))).erase j, (rho j.succ - rho i.succ) := by
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, mem_univ 0⟩)]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i.pred (by simp_all)) (fun i hi ↦ ?_)
    (fun a _ b _ hab ↦ Fin.pred_inj.mp hab) (fun k hk ↦ ⟨k.succ, ?_, rfl⟩)
    (fun i _ ↦ by simp)
  · exact mem_erase.mpr ⟨fun heq ↦ (mem_erase.mp (mem_erase.mp hi).2).1
      (by rw [← heq, Fin.succ_pred]), mem_univ _⟩
  · exact mem_erase.mpr ⟨Fin.succ_ne_zero k,
      mem_erase.mpr ⟨fun heq ↦ ne_of_mem_erase hk (Fin.succ_injective _ heq), mem_univ _⟩⟩

private lemma lagrange_pow_eval_sum {K : ℕ} {v : Fin (K + 1) → ℝ} (hv_inj : Function.Injective v)
    {x : ℝ} (hxv : ∀ j : Fin (K + 1), x ≠ v j) :
    x ^ K / ∏ j : Fin (K + 1), (x - v j) = ∑ j : Fin (K + 1), v j ^ K /
      ((x - v j) * ∏ i ∈ (univ : Finset (Fin (K + 1))).erase j, (v j - v i)) := by
  have hv_on : Set.InjOn v (univ : Finset (Fin (K + 1))) := fun a _ b _ hab ↦ hv_inj hab
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ K).degree < #(univ : Finset (Fin (K + 1))) := by
    rw [Polynomial.degree_X_pow, card_fin]
    norm_cast
    omega
  have hlag := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv_on hdeg)
  rw [Polynomial.eval_pow, Polynomial.eval_X,
    Lagrange.eval_interpolate_not_at_node _ fun j _ ↦ hxv j, Lagrange.eval_nodal] at hlag
  have hnodal_ne : (∏ i : Fin (K + 1), (x - v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxv j)
  rw [hlag, mul_div_cancel_left₀ _ hnodal_ne]
  exact sum_congr rfl fun j _ ↦ by
    rw [Lagrange.nodalWeight, Polynomial.eval_pow, Polynomial.eval_X, prod_inv_distrib,
      div_eq_mul_inv, mul_inv]
    ring

/-- **Harrison's single-server closed-form normalizing constant (`Harrison 1985, Theorem 1`)**:
for `[NeZero J]` and pairwise distinct `rho : Fin J → ℝ`,
`kwNormConst (fun _ ↦ 1) rho N = ∑ j, rho j ^ (N + J - 1) / ∏ i ∈ univ.erase j, (rho j - rho i)`. -/
theorem kwNormConst_one_eq_sum_div : ∀ (J : ℕ) [NeZero J] (rho : Fin J → ℝ),
    Function.Injective rho → ∀ N : ℕ,
      kwNormConst (fun _ ↦ 1) rho N =
        ∑ j : Fin J, rho j ^ (N + J - 1) / ∏ i ∈ univ.erase j, (rho j - rho i)
  | 0, hJ, _, _, _ => absurd rfl hJ.out
  | 1, _, rho, _, N => by
    have hset : kwLevelFinset 1 N = {fun _ ↦ N} := by
      ext n
      rw [mem_kwLevelFinset, Fin.sum_univ_one, mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
    have herase : (univ : Finset (Fin 1)).erase 0 = ∅ := by ext i; fin_cases i; simp
    rw [kwNormConst_def, hset, sum_singleton, one_mul, Fin.prod_univ_one, Fin.sum_univ_one,
      herase, prod_empty, div_one, Nat.add_sub_cancel]
  | K + 2, _, rho, hrho, N => by
    let v : Fin (K + 1) → ℝ := fun j ↦ rho j.succ
    let x : ℝ := rho 0
    have hv_inj : Function.Injective v := fun a b hab ↦ Fin.succ_injective _ (hrho hab)
    have hxv : ∀ j : Fin (K + 1), x ≠ v j := fun j h ↦ (Fin.succ_ne_zero j).symm (hrho h)
    -- Step 1: Express the `j = 0` term via Lagrange interpolation of `t ^ K` at nodes `v`.
    have hlag_xN : x ^ (N + (K + 1)) /
        ∏ i ∈ (univ : Finset (Fin (K + 2))).erase 0, (rho 0 - rho i) =
        -∑ j : Fin (K + 1), (x ^ (N + 1) * v j ^ K) /
          ((v j - x) * ∏ i ∈ (univ : Finset (Fin (K + 1))).erase j, (v j - v i)) := by
      rw [prod_erase_zero_succ rho, show N + (K + 1) = (N + 1) + K by omega, pow_add,
        mul_div_assoc, lagrange_pow_eval_sum hv_inj hxv, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by
        rw [show x - v j = -(v j - x) by ring, neg_mul, div_neg, div_eq_mul_inv]
        ring
    -- Step 2: Apply induction hypothesis on `v` and evaluate each inner geometric sum.
    have ih := kwNormConst_one_eq_sum_div (K + 1) v hv_inj
    rw [kwNormConst_one_succ, Fin.sum_univ_succ]
    change (∑ a ∈ range (N + 1), x ^ a * kwNormConst (fun _ ↦ 1) v (N - a)) = _
    simp_rw [ih, mul_sum, sum_comm (s := range (N + 1))]
    have hgeom : ∀ j : Fin (K + 1), ∑ a ∈ range (N + 1),
          x ^ a * (v j ^ (N - a + K) / ∏ i ∈ univ.erase j, (v j - v i)) =
          (v j ^ (N + (K + 1)) - x ^ (N + 1) * v j ^ K) /
            ((v j - x) * ∏ i ∈ univ.erase j, (v j - v i)) := fun j ↦ by
      have hsub : ∀ a ∈ range (N + 1),
          x ^ a * (v j ^ (N - a + K) / ∏ i ∈ univ.erase j, (v j - v i)) =
            (v j ^ K / ∏ i ∈ univ.erase j, (v j - v i)) * (x ^ a * v j ^ (N - a)) :=
        fun a _ ↦ by rw [pow_add]; ring
      rw [sum_congr rfl hsub, ← mul_sum, geom_sum_pair x (v j) (hxv j) N, div_mul_div_comm]
      have hnum : v j ^ K * (v j ^ (N + 1) - x ^ (N + 1)) =
          v j ^ (N + (K + 1)) - x ^ (N + 1) * v j ^ K := by
        rw [mul_sub, ← pow_add, show K + (N + 1) = N + (K + 1) by omega, mul_comm (v j ^ K)]
      rw [hnum, mul_comm (∏ i ∈ univ.erase j, (v j - v i)) (v j - x)]
    -- Step 3: Recombine the split difference with `hlag_xN` and `prod_erase_succ_eq`.
    have hK2 : N + (K + 2) - 1 = N + (K + 1) := by omega
    have hK1 : ∀ a, N - a + (K + 1) - 1 = N - a + K := fun _ ↦ by omega
    simp_rw [hK2, hK1]
    have hsum_eq : ∑ j : Fin (K + 1), ∑ a ∈ range (N + 1),
          x ^ a * (v j ^ (N - a + K) / ∏ i ∈ univ.erase j, (v j - v i)) =
        (∑ j : Fin (K + 1), v j ^ (N + (K + 1)) /
          ((v j - x) * ∏ i ∈ univ.erase j, (v j - v i))) -
          ∑ j : Fin (K + 1), (x ^ (N + 1) * v j ^ K) /
            ((v j - x) * ∏ i ∈ univ.erase j, (v j - v i)) := by
      simp_rw [hgeom, sub_div, sum_sub_distrib]
    have hrhs_succ : ∑ j : Fin (K + 1), rho j.succ ^ (N + (K + 1)) /
          ∏ i ∈ (univ : Finset (Fin (K + 2))).erase j.succ, (rho j.succ - rho i) =
        ∑ j : Fin (K + 1), v j ^ (N + (K + 1)) /
          ((v j - x) * ∏ i ∈ univ.erase j, (v j - v i)) :=
      sum_congr rfl fun j _ ↦ by rw [prod_erase_succ_eq rho j]
    change (∑ j : Fin (K + 1), ∑ a ∈ range (N + 1),
      x ^ a * (v j ^ (N - a + K) / ∏ i ∈ univ.erase j, (v j - v i))) = _
    rw [hsum_eq, hlag_xN, hrhs_succ]
    ring

/-- **Harrison's asymptotic single-server theorem**: for `[NeZero J]`, injective positive
`rho : Fin J → ℝ`, and `β = Finset.univ.sup' univ_nonempty rho`, `kwNormConst (fun _ ↦ 1) rho N /
β ^ N` converges to `∏ i ∈ univ.filter (fun i ↦ rho i < β), (1 - rho i / β)⁻¹ > 0`. -/
theorem tendsto_kwNormConst_one_div_pow {J : ℕ} [NeZero J] {rho : Fin J → ℝ}
    (hrho : Function.Injective rho) (hpos : ∀ j : Fin J, 0 < rho j) :
    let β := (univ : Finset (Fin J)).sup' univ_nonempty rho
    let c := ∏ i ∈ univ.filter (fun i ↦ rho i < β), (1 - rho i / β)⁻¹
    0 < c ∧ Tendsto (fun N : ℕ ↦ kwNormConst (fun _ ↦ 1) rho N / β ^ N) atTop (𝓝 c) := by
  intro β c
  -- Step 1: Identify the unique maximizer `j₀` and rewrite `c` as the `j₀`-weight.
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' univ_nonempty rho
  have hβ_eq : β = rho j₀ := hj₀
  have hβ_pos : 0 < β := hβ_eq ▸ hpos j₀
  have hlt : ∀ i ∈ univ.erase j₀, rho i < β := fun i hi ↦
    lt_of_le_of_ne (le_sup' rho (mem_univ i)) fun heq ↦ ne_of_mem_erase hi (hrho (heq.trans hβ_eq))
  have hfilter : univ.filter (fun i ↦ rho i < β) = univ.erase j₀ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨fun h ↦ ⟨fun heq ↦ by rw [heq, hβ_eq] at h; exact lt_irrefl _ h, trivial⟩,
      fun h ↦ hlt i (mem_erase.mpr ⟨h.1, mem_univ i⟩)⟩
  have hc_pos : 0 < c := prod_pos fun i hi ↦ inv_pos.mpr <| sub_pos.mpr <|
    (div_lt_one hβ_pos).mpr (mem_filter.mp hi).2
  have hc_eq : c = β ^ (J - 1) / ∏ i ∈ univ.erase j₀, (β - rho i) := by
    dsimp only [c]
    rw [hfilter]
    have hinv : ∀ i ∈ univ.erase j₀, (1 - rho i / β)⁻¹ = β / (β - rho i) := fun i hi ↦ by
      field_simp [hβ_pos.ne', (sub_pos.mpr (hlt i hi)).ne']
    rw [prod_congr rfl hinv, Finset.prod_div_distrib, prod_const, card_erase_of_mem (mem_univ j₀),
      card_fin]
  refine ⟨hc_pos, ?_⟩
  -- Step 2: Expand Harrison's identity divided by `β ^ N` and pass to the limit termwise.
  have hfn : ∀ N : ℕ, kwNormConst (fun _ ↦ 1) rho N / β ^ N =
      ∑ j : Fin J, (rho j ^ (J - 1) / ∏ i ∈ univ.erase j, (rho j - rho i)) * (rho j / β) ^ N :=
    fun N ↦ by
      rw [kwNormConst_one_eq_sum_div J rho hrho N, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show N + J - 1 = N + (J - 1) by have := NeZero.pos J; omega, pow_add, div_pow]
      ring
  simp_rw [hfn]
  have hlim : Tendsto (fun N : ℕ ↦ ∑ j : Fin J,
        (rho j ^ (J - 1) / ∏ i ∈ univ.erase j, (rho j - rho i)) * (rho j / β) ^ N) atTop
      (𝓝 (∑ j : Fin J,
        if j = j₀ then β ^ (J - 1) / ∏ i ∈ univ.erase j₀, (β - rho i) else 0)) := by
    refine tendsto_finsetSum univ fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, ← hβ_eq, div_self hβ_pos.ne', one_pow, mul_one, tendsto_const_nhds]
    · simp only [hj, ↓reduceIte]
      have hq1 : rho j / β < 1 := (div_lt_one hβ_pos).mpr (hlt j (mem_erase.mpr ⟨hj, mem_univ j⟩))
      simpa [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hpos j).le hβ_pos.le) hq1)
  simpa [hc_eq] using hlim

end InfServerAndHarrison

/-! ### 2. Mixed multi-server and infinite-server asymptotics (George–Xia–Squillante 2012) -/

section GeorgeXiaSquillante

/-- Station server discipline: either infinite-server (`.infServer`) or multi-server with
`s : ℕ+` servers (`.multiServer s`). -/
inductive StationServerKind : Type
  | infServer | multiServer (s : ℕ+) deriving DecidableEq

/-- State weight of `k` customers at a single station of discipline `kind`. -/
@[expose] noncomputable def stationServerWeight : StationServerKind → ℕ → ℝ
  | .infServer, k => (k.factorial : ℝ)⁻¹
  | .multiServer s, k => if k ≤ (s : ℕ) then (k.factorial : ℝ)⁻¹
      else ((s : ℕ).factorial : ℝ)⁻¹ * ((s : ℝ) ^ (k - (s : ℕ)))⁻¹

/-- Definitional equation for `ProbabilityTheory.stationServerWeight`. -/
lemma stationServerWeight_def (kind : StationServerKind) (k : ℕ) :
    stationServerWeight kind k = match kind with
      | .infServer => (k.factorial : ℝ)⁻¹
      | .multiServer s => if k ≤ (s : ℕ) then (k.factorial : ℝ)⁻¹
          else ((s : ℕ).factorial : ℝ)⁻¹ * ((s : ℝ) ^ (k - (s : ℕ)))⁻¹ := by
  cases kind <;> rfl

/-- Evaluation of `ProbabilityTheory.stationServerWeight` for infinite-server stations. -/
@[simp, grind =] lemma stationServerWeight_infServer (k : ℕ) :
    stationServerWeight .infServer k = (k.factorial : ℝ)⁻¹ := by rfl

/-- Evaluation of `ProbabilityTheory.stationServerWeight` when `k ≤ s`. -/
@[simp, grind =] lemma stationServerWeight_multiServer_le (s : ℕ+) {k : ℕ} (hk : k ≤ (s : ℕ)) :
    stationServerWeight (.multiServer s) k = (k.factorial : ℝ)⁻¹ := by
  simp [stationServerWeight_def, hk]

/-- Evaluation of `ProbabilityTheory.stationServerWeight` when `s ≤ k`. -/
lemma stationServerWeight_multiServer_ge (s : ℕ+) {k : ℕ} (hk : (s : ℕ) ≤ k) :
    stationServerWeight (.multiServer s) k =
      ((s : ℕ).factorial : ℝ)⁻¹ * ((s : ℝ) ^ (k - (s : ℕ)))⁻¹ := by
  rcases eq_or_lt_of_le hk with rfl | hgt <;> simp [stationServerWeight_def, *]

/-- Value of `ProbabilityTheory.stationServerWeight` at zero customers. -/
@[simp, grind =] lemma stationServerWeight_zero (kind : StationServerKind) :
    stationServerWeight kind 0 = 1 := by cases kind <;> simp [stationServerWeight_def]

/-- Single-server (`s = 1`) specialization of `ProbabilityTheory.stationServerWeight`. -/
@[simp, grind =] lemma stationServerWeight_multiServer_one (k : ℕ) :
    stationServerWeight (.multiServer 1) k = 1 := by cases k <;> simp [stationServerWeight_def]

/-- Strict positivity of `ProbabilityTheory.stationServerWeight`. -/
theorem stationServerWeight_pos (kind : StationServerKind) (k : ℕ) :
    0 < stationServerWeight kind k := by
  cases kind with
  | infServer => exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  | multiServer s =>
    rw [stationServerWeight_def]
    dsimp only
    split_ifs
    · exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    · exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr s.pos) _))

/-- Per-server utilization `r / s` for `.multiServer s` and `0` for `.infServer`. -/
@[expose] noncomputable def stationServerUtil : StationServerKind → ℝ → ℝ
  | .infServer, _ => 0 | .multiServer s, r => r / (s : ℝ)

/-- Definitional equation for `ProbabilityTheory.stationServerUtil`. -/
lemma stationServerUtil_def (kind : StationServerKind) (r : ℝ) :
    stationServerUtil kind r = match kind with
      | .infServer => 0 | .multiServer s => r / (s : ℝ) := by cases kind <;> rfl

/-- Per-server utilization vanishes at infinite-server stations. -/
@[simp, grind =] lemma stationServerUtil_infServer (r : ℝ) :
    stationServerUtil .infServer r = 0 := by rfl

/-- Per-server utilization `r / s` at a multi-server station with `s` servers. -/
@[simp, grind =] lemma stationServerUtil_multiServer (s : ℕ+) (r : ℝ) :
    stationServerUtil (.multiServer s) r = r / (s : ℝ) := by rfl

/-- Finite set of multi-server stations `{j : Fin J | kind j ≠ .infServer}`. -/
@[expose] def kwMultiServerFinset {J : ℕ} (kind : Fin J → StationServerKind) : Finset (Fin J) :=
  univ.filter fun j ↦ kind j ≠ .infServer

/-- Definitional equation for `ProbabilityTheory.kwMultiServerFinset`. -/
lemma kwMultiServerFinset_def {J : ℕ} (kind : Fin J → StationServerKind) :
    kwMultiServerFinset kind = univ.filter fun j ↦ kind j ≠ .infServer := by rfl

/-- Membership characterization for `ProbabilityTheory.kwMultiServerFinset`. -/
@[simp, grind =] lemma mem_kwMultiServerFinset {J : ℕ} {kind : Fin J → StationServerKind}
    {j : Fin J} : j ∈ kwMultiServerFinset kind ↔ kind j ≠ .infServer := by
  simp [kwMultiServerFinset_def]

/-- Maximum per-server utilization `β = max_{j ∈ M} (rho j / s_j)` (`0` if `M` is empty). -/
@[expose] noncomputable def kwMaxServerRate {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) : ℝ :=
  let M := kwMultiServerFinset kind
  if hM : M.Nonempty then M.sup' hM (fun j ↦ stationServerUtil (kind j) (rho j)) else 0

/-- Supremum characterization of `ProbabilityTheory.kwMaxServerRate` when `M` is
nonempty. -/
lemma kwMaxServerRate_eq_sup' {J : ℕ} {kind : Fin J → StationServerKind} (rho : Fin J → ℝ)
    (hM : (kwMultiServerFinset kind).Nonempty) :
    kwMaxServerRate kind rho =
      (kwMultiServerFinset kind).sup' hM (fun j ↦ stationServerUtil (kind j) (rho j)) := by
  simp [kwMaxServerRate, hM]

/-- Bottleneck multi-server set `B = {j ∈ M | nu j = β}`. -/
@[expose] noncomputable def kwBottleneckFinset {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) : Finset (Fin J) :=
  (kwMultiServerFinset kind).filter fun j ↦ stationServerUtil (kind j) (rho j) =
    kwMaxServerRate kind rho

/-- Definitional equation for `ProbabilityTheory.kwBottleneckFinset`. -/
lemma kwBottleneckFinset_def {J : ℕ} (kind : Fin J → StationServerKind) (rho : Fin J → ℝ) :
    kwBottleneckFinset kind rho = (kwMultiServerFinset kind).filter fun j ↦
      stationServerUtil (kind j) (rho j) = kwMaxServerRate kind rho := by rfl

/-- Membership characterization for `ProbabilityTheory.kwBottleneckFinset`. -/
@[simp, grind =] lemma mem_kwBottleneckFinset {J : ℕ} {kind : Fin J → StationServerKind}
    {rho : Fin J → ℝ} {j : Fin J} :
    j ∈ kwBottleneckFinset kind rho ↔
      kind j ≠ .infServer ∧ stationServerUtil (kind j) (rho j) = kwMaxServerRate kind rho := by
  simp [kwBottleneckFinset_def]

/-- Stationwise factor `H_j(β⁻¹)` in the George–Xia–Squillante asymptotic constant. -/
@[expose] noncomputable def kwGxsFactor (kind : StationServerKind) (rho beta : ℝ) : ℝ :=
  match kind with
  | .infServer => Real.exp (rho / beta)
  | .multiServer s =>
      if rho / (s : ℝ) = beta then (s : ℝ) ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)
      else ∑ m ∈ range s, (rho / beta) ^ m / (m.factorial : ℝ) +
        (rho / beta) ^ (s : ℕ) / (((s : ℕ).factorial : ℝ) * (1 - rho / ((s : ℝ) * beta)))

/-- Definitional equation for `ProbabilityTheory.kwGxsFactor`. -/
lemma kwGxsFactor_def (kind : StationServerKind) (rho beta : ℝ) :
    kwGxsFactor kind rho beta = match kind with
      | .infServer => Real.exp (rho / beta)
      | .multiServer s =>
          if rho / (s : ℝ) = beta then (s : ℝ) ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)
          else ∑ m ∈ range s, (rho / beta) ^ m / (m.factorial : ℝ) +
            (rho / beta) ^ (s : ℕ) /
              (((s : ℕ).factorial : ℝ) * (1 - rho / ((s : ℝ) * beta))) := by rfl

/-- Explicit asymptotic constant in George–Xia–Squillante Theorem 4. -/
@[expose] noncomputable def kwGxsLimitConst {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) : ℝ :=
  (((kwBottleneckFinset kind rho).card - 1).factorial : ℝ)⁻¹ *
    ∏ j : Fin J, kwGxsFactor (kind j) (rho j) (kwMaxServerRate kind rho)

/-- Definitional equation for `ProbabilityTheory.kwGxsLimitConst`. -/
lemma kwGxsLimitConst_def {J : ℕ} (kind : Fin J → StationServerKind) (rho : Fin J → ℝ) :
    kwGxsLimitConst kind rho =
      (((kwBottleneckFinset kind rho).card - 1).factorial : ℝ)⁻¹ *
        ∏ j : Fin J, kwGxsFactor (kind j) (rho j) (kwMaxServerRate kind rho) := by rfl

/-- Strict positivity of `ProbabilityTheory.kwGxsLimitConst` whenever the multi-server
set is nonempty and all `rho j > 0`. -/
theorem kwGxsLimitConst_pos {J : ℕ} {kind : Fin J → StationServerKind} {rho : Fin J → ℝ}
    (hM : (kwMultiServerFinset kind).Nonempty) (hrho : ∀ j, 0 < rho j) :
    0 < kwGxsLimitConst kind rho := by
  obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_eq_sup' hM (fun j ↦ stationServerUtil (kind j) (rho j))
  have hβ_pos : 0 < kwMaxServerRate kind rho := by
    rw [kwMaxServerRate_eq_sup' rho hM, hmax]
    cases hk : kind j₀ with
    | infServer => exact absurd hk (mem_kwMultiServerFinset.mp hj₀)
    | multiServer s => exact div_pos (hrho j₀) (Nat.cast_pos.mpr s.pos)
  rw [kwGxsLimitConst_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (prod_pos fun j _ ↦ ?_)
  cases hk : kind j with
  | infServer => simp [kwGxsFactor_def, Real.exp_pos]
  | multiServer s =>
    rw [kwGxsFactor_def]
    dsimp only
    split_ifs with heq
    · positivity
    · have hmem : j ∈ kwMultiServerFinset kind := mem_kwMultiServerFinset.mpr (by simp [hk])
      have hle : rho j / (s : ℝ) ≤ kwMaxServerRate kind rho := by
        rw [kwMaxServerRate_eq_sup' rho hM]
        exact le_trans (by simp [hk]) (le_sup' (fun i ↦ stationServerUtil (kind i) (rho i)) hmem)
      have hlt : rho j / ((s : ℝ) * kwMaxServerRate kind rho) < 1 := by
        rw [← div_div, div_lt_one hβ_pos]
        exact lt_of_le_of_ne hle heq
      have h1 : 0 < ∑ m ∈ range s, (rho j / kwMaxServerRate kind rho) ^ m / (m.factorial : ℝ) :=
        sum_pos' (fun m _ ↦ div_nonneg (pow_nonneg (div_pos (hrho j) hβ_pos).le m)
          (Nat.cast_nonneg _)) ⟨0, mem_range.mpr s.pos, by norm_num⟩
      have h2 : 0 < (rho j / kwMaxServerRate kind rho) ^ (s : ℕ) /
          (((s : ℕ).factorial : ℝ) * (1 - rho j / ((s : ℝ) * kwMaxServerRate kind rho))) :=
        div_pos (pow_pos (div_pos (hrho j) hβ_pos) _)
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (sub_pos.mpr hlt))
      linarith

private noncomputable def stationPowerSeries (kind : StationServerKind) (rho : ℝ) :
    PowerSeries ℝ := PowerSeries.mk fun k ↦ stationServerWeight kind k * rho ^ k

private lemma coeff_stationPowerSeries (kind : StationServerKind) (rho : ℝ) (k : ℕ) :
    PowerSeries.coeff k (stationPowerSeries kind rho) = stationServerWeight kind k * rho ^ k :=
  PowerSeries.coeff_mk k _

private lemma coeff_prod_stationPowerSeries {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) (N : ℕ) :
    PowerSeries.coeff N (∏ j : Fin J, stationPowerSeries (kind j) (rho j)) =
      kwNormConst (fun n ↦ ∏ j : Fin J, stationServerWeight (kind j) (n j)) rho N := by
  classical
  rw [PowerSeries.coeff_prod, kwNormConst_def]
  let e : (Fin J → ℕ) → (Fin J →₀ ℕ) := fun n ↦ Finsupp.equivFunOnFinite.symm n
  refine sum_bij (fun l _ ↦ ⇑l) (fun l hl ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_)
    (fun n hn ↦ ⟨e n, ?_, by ext j; simp [e]⟩) (fun l _ ↦ ?_)
  · rw [Finset.mem_finsuppAntidiag] at hl
    exact mem_kwLevelFinset.mpr hl.1
  · ext j
    exact congr_fun h j
  · rw [Finset.mem_finsuppAntidiag]
    exact ⟨mem_kwLevelFinset.mp hn, fun _ _ ↦ mem_univ _⟩
  · simp_rw [coeff_stationPowerSeries, prod_mul_distrib]

private lemma prod_series_summable_and_tsum {J : ℕ} (s : Finset (Fin J))
    (A : Fin J → PowerSeries ℝ) {r : ℝ} (hr : 0 ≤ r) (v : Fin J → ℝ)
    (hsum : ∀ j ∈ s, Summable fun k : ℕ ↦ |PowerSeries.coeff k (A j)| * r ^ k)
    (htsum : ∀ j ∈ s, ∑' k : ℕ, PowerSeries.coeff k (A j) * r ^ k = v j) :
    Summable (fun k : ℕ ↦ |PowerSeries.coeff k (∏ j ∈ s, A j)| * r ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k (∏ j ∈ s, A j) * r ^ k = ∏ j ∈ s, v j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [PowerSeries.coeff_one, mem_singleton.not.mp hk],
      (tsum_eq_single 0 fun k hk ↦ by simp [PowerSeries.coeff_one, hk]).trans (by simp)⟩
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    obtain ⟨ih_sum, ih_tsum⟩ := ih (fun j hj ↦ hsum j (mem_insert_of_mem hj))
      (fun j hj ↦ htsum j (mem_insert_of_mem hj))
    have hnorm_a : Summable fun k : ℕ ↦ ‖PowerSeries.coeff k (A a) * r ^ k‖ := by
      simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using
        hsum a (mem_insert_self a s)
    have hnorm_s : Summable fun k : ℕ ↦ ‖PowerSeries.coeff k (∏ j ∈ s, A j) * r ^ k‖ := by
      simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using ih_sum
    have hprod_sum : Summable fun k : ℕ ↦ |PowerSeries.coeff k (A a * ∏ j ∈ s, A j)| * r ^ k := by
      refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm_a hnorm_s).of_nonneg_of_le
        (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr k)) fun k ↦ ?_
      rw [PowerSeries.coeff_mul, Real.norm_eq_abs]
      have heq : ∑ kl ∈ antidiagonal k, (PowerSeries.coeff kl.1 (A a) * r ^ kl.1) *
          (PowerSeries.coeff kl.2 (∏ j ∈ s, A j) * r ^ kl.2) =
          (∑ kl ∈ antidiagonal k, PowerSeries.coeff kl.1 (A a) *
            PowerSeries.coeff kl.2 (∏ j ∈ s, A j)) * r ^ k := by
        rw [sum_mul]
        exact sum_congr rfl fun kl hkl ↦ by rw [← mem_antidiagonal.mp hkl, pow_add]; ring
      rw [heq, abs_mul, abs_pow, abs_of_nonneg hr]
    refine ⟨hprod_sum, ?_⟩
    have hmul_tsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_a hnorm_s
    rw [htsum a (mem_insert_self a s), ih_tsum] at hmul_tsum
    calc ∑' k : ℕ, PowerSeries.coeff k (A a * ∏ j ∈ s, A j) * r ^ k
        = ∑' k : ℕ, ∑ kl ∈ antidiagonal k, (PowerSeries.coeff kl.1 (A a) * r ^ kl.1) *
            (PowerSeries.coeff kl.2 (∏ j ∈ s, A j) * r ^ kl.2) := tsum_congr fun k ↦ by
          rw [PowerSeries.coeff_mul, sum_mul]
          exact sum_congr rfl fun kl hkl ↦ by rw [← mem_antidiagonal.mp hkl, pow_add]; ring
      _ = v a * ∏ j ∈ s, v j := hmul_tsum.symm

private lemma factor_bottleneck_sum_and_tsum (s : ℕ+) {beta : ℝ} (hbeta : 0 < beta) :
    let F := stationPowerSeries (.multiServer s) ((s : ℝ) * beta)
    let P := (1 - PowerSeries.C beta * PowerSeries.X) * F
    Summable (fun k : ℕ ↦ |PowerSeries.coeff k P| * beta⁻¹ ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k P * beta⁻¹ ^ k =
        (s : ℝ) ^ (s : ℕ) / ((s : ℕ).factorial : ℝ) := by
  intro F P
  have hP_coeff : ∀ k : ℕ, PowerSeries.coeff (k + 1) P =
      PowerSeries.coeff (k + 1) F - beta * PowerSeries.coeff k F := fun k ↦ by
    dsimp only [P]
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hvanish : ∀ k : ℕ, (s : ℕ) < k → PowerSeries.coeff k P = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hP_coeff m, coeff_stationPowerSeries, coeff_stationPowerSeries,
      stationServerWeight_multiServer_ge s (by omega),
      stationServerWeight_multiServer_ge s (by omega),
      show m + 1 - (s : ℕ) = (m - (s : ℕ)) + 1 by omega, pow_succ', pow_succ']
    field_simp [Nat.cast_ne_zero.mpr s.ne_zero]
    ring
  refine ⟨summable_of_ne_finset_zero (s := range ((s : ℕ) + 1)) fun k hk ↦ by
      rw [hvanish k (by simpa [mem_range, not_lt] using hk), abs_zero, zero_mul], ?_⟩
  rw [tsum_eq_sum (s := range ((s : ℕ) + 1)) fun k hk ↦ by
    rw [hvanish k (by simpa [mem_range, not_lt] using hk), zero_mul]]
  have htel : ∀ M : ℕ, ∑ k ∈ range (M + 1), PowerSeries.coeff k P * beta⁻¹ ^ k =
      PowerSeries.coeff M F * beta⁻¹ ^ M := fun M ↦ by
    induction M with
    | zero => simp [P, F, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ M ih =>
      rw [sum_range_succ, ih, hP_coeff M, sub_mul, pow_succ' beta⁻¹]
      have hcancel : beta * PowerSeries.coeff M F * (beta⁻¹ * beta⁻¹ ^ M) =
          PowerSeries.coeff M F * beta⁻¹ ^ M := by
        rw [mul_comm beta, mul_assoc (PowerSeries.coeff M F), ← mul_assoc beta,
          mul_inv_cancel₀ hbeta.ne', one_mul]
      linarith [hcancel]
  rw [htel (s : ℕ), coeff_stationPowerSeries, stationServerWeight_multiServer_le s le_rfl,
    mul_pow, mul_assoc (((s : ℕ).factorial : ℝ)⁻¹), mul_assoc ((s : ℝ) ^ (s : ℕ)),
    ← mul_pow, mul_inv_cancel₀ hbeta.ne', one_pow, mul_one, div_eq_inv_mul, mul_comm]

private lemma factor_subcritical_sum_and_tsum (s : ℕ+) {rho beta : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (hlt : rho / (s : ℝ) < beta) :
    let F := stationPowerSeries (.multiServer s) rho
    Summable (fun k : ℕ ↦ |PowerSeries.coeff k F| * beta⁻¹ ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k F * beta⁻¹ ^ k =
        ∑ m ∈ range s, (rho / beta) ^ m / (m.factorial : ℝ) +
          (rho / beta) ^ (s : ℕ) /
            (((s : ℕ).factorial : ℝ) * (1 - rho / ((s : ℝ) * beta))) := by
  intro F
  let q : ℝ := rho / ((s : ℝ) * beta)
  have hq0 : 0 ≤ q := div_nonneg hrho.le (mul_pos (Nat.cast_pos.mpr s.pos) hbeta).le
  have hq1 : q < 1 := by dsimp only [q]; rw [← div_div, div_lt_one hbeta]; exact hlt
  have htail : ∀ k : ℕ, PowerSeries.coeff (k + s) F * beta⁻¹ ^ (k + s) =
      ((rho / beta) ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)) * q ^ k := fun k ↦ by
    rw [coeff_stationPowerSeries, stationServerWeight_multiServer_ge s (Nat.le_add_left _ _),
      Nat.add_sub_cancel]
    dsimp only [q]
    rw [pow_add, pow_add, div_pow, div_pow, mul_pow]
    have hbb : beta⁻¹ ^ k * beta⁻¹ ^ (s : ℕ) * beta ^ (s : ℕ) * beta ^ k = 1 := by
      rw [mul_assoc (beta⁻¹ ^ k), ← mul_pow beta⁻¹ beta (s : ℕ), inv_mul_cancel₀ hbeta.ne',
        one_pow, mul_one, ← mul_pow, inv_mul_cancel₀ hbeta.ne', one_pow]
    field_simp [Nat.cast_ne_zero.mpr s.ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      hbeta.ne']
    simpa [one_div] using hbb
  have hsum_raw : Summable fun k : ℕ ↦ PowerSeries.coeff k F * beta⁻¹ ^ k :=
    (summable_nat_add_iff (s : ℕ)).mp (by
      simp_rw [htail]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _)
  refine ⟨hsum_raw.congr fun k ↦ by
      rw [coeff_stationPowerSeries, abs_of_nonneg (mul_nonneg (stationServerWeight_pos _ _).le
        (pow_nonneg hrho.le k))], ?_⟩
  rw [← hsum_raw.sum_add_tsum_nat_add (s : ℕ)]
  congr 1
  · exact sum_congr rfl fun m hm ↦ by
      rw [coeff_stationPowerSeries, stationServerWeight_multiServer_le s (mem_range.mp hm).le,
        div_eq_mul_inv, div_eq_mul_inv, mul_pow]
      ring
  · simp_rw [htail]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hhs : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    dsimp only [q] at hhs ⊢
    field_simp [hbeta.ne', Nat.cast_ne_zero.mpr s.ne_zero,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hhs]

private lemma factor_inf_sum_and_tsum (rho beta : ℝ) (hrho : 0 ≤ rho) :
    let F := stationPowerSeries .infServer rho
    Summable (fun k : ℕ ↦ |PowerSeries.coeff k F| * beta⁻¹ ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k F * beta⁻¹ ^ k = Real.exp (rho / beta) := by
  intro F
  have hterm : ∀ k : ℕ, PowerSeries.coeff k F * beta⁻¹ ^ k = (rho / beta) ^ k / (k.factorial : ℝ) :=
    fun k ↦ by
      rw [coeff_stationPowerSeries, stationServerWeight_infServer, div_pow, div_eq_mul_inv,
        div_eq_mul_inv]
      ring
  have hsum_raw : Summable fun k : ℕ ↦ PowerSeries.coeff k F * beta⁻¹ ^ k := by
    simp_rw [hterm]
    exact Real.summable_pow_div_factorial (rho / beta)
  refine ⟨hsum_raw.congr fun k ↦ by
      rw [coeff_stationPowerSeries, abs_of_nonneg (mul_nonneg (stationServerWeight_pos _ _).le
        (pow_nonneg hrho k))], ?_⟩
  simp_rw [hterm]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma choose_add_div_pow_le {d k N : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    ((N - k + d).choose d : ℝ) / (N : ℝ) ^ d ≤ ((1 + d : ℝ) ^ d) / (d.factorial : ℝ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial _ _) (Nat.cast_ne_zero.mpr d.factorial_ne_zero)]
  have hdesc : ((N - k + d).descFactorial d : ℝ) ≤ ((1 + d : ℝ) * (N : ℝ)) ^ d := by
    have hNat : N - k + d ≤ (1 + d) * N := calc
      N - k + d ≤ N + d := by omega
        _ ≤ N + d * N := Nat.add_le_add_left (Nat.le_mul_of_pos_right d hN) N
        _ = (1 + d) * N := by ring
    exact (show ((N - k + d).descFactorial d : ℝ) ≤ ((N - k + d : ℕ) : ℝ) ^ d by
      exact_mod_cast Nat.descFactorial_le_pow _ d).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNat) d)
  rw [div_div, mul_comm (d.factorial : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hN) d)]
  simpa [mul_pow] using hdesc

private lemma tendsto_choose_add_div_pow (d k : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - k + d).choose d : ℝ) / (N : ℝ) ^ d) atTop
      (𝓝 ((d.factorial : ℝ)⁻¹)) := by
  have hchoose : Tendsto (fun m : ℕ ↦ (m.choose d : ℝ) / ((m : ℝ) ^ d / (d.factorial : ℝ)))
      atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_choose d)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_ne_zero (pow_ne_zero d (Nat.cast_pos.mpr hm).ne')
      (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
  have hcomp := hchoose.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + k, fun N hN ↦ by omega⟩ :
    Tendsto (fun N : ℕ ↦ N - k + d) atTop atTop)
  have hratio : Tendsto (fun N : ℕ ↦ (((N - k + d : ℕ) : ℝ) / (N : ℝ)) ^ d) atTop (𝓝 1) := by
    have hlin : Tendsto (fun N : ℕ ↦ ((N - k + d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hev : (fun N : ℕ ↦ ((N - k + d : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
          fun N ↦ 1 + ((d : ℝ) - (k : ℝ)) / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop (max k 1)] with N hN
        have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr ((le_max_right k 1).trans hN)).ne'
        rw [Nat.cast_add, Nat.cast_sub ((le_max_left k 1).trans hN)]
        field_simp [hN0]
        ring
      refine Tendsto.congr' hev.symm ?_
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((d : ℝ) - k))
    simpa using hlin.pow d
  have hprod := (hcomp.mul hratio).const_mul (d.factorial : ℝ)⁻¹
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNd0 : ((N - k + d : ℕ) : ℝ) ^ d ≠ 0 := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · exact pow_ne_zero d (Nat.cast_pos.mpr (by omega)).ne'
  dsimp only [Function.comp_apply]
  rw [div_pow]
  field_simp [(Nat.cast_pos.mpr hN).ne', hNd0, Nat.cast_ne_zero.mpr d.factorial_ne_zero]

private lemma kwNormConst_stationServer_conv_eq {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) (hM : (kwMultiServerFinset kind).Nonempty) :
    let β := kwMaxServerRate kind rho
    let B := kwBottleneckFinset kind rho
    let d := B.card - 1
    let H : PowerSeries ℝ := ∏ j : Fin J,
      if j ∈ B then (1 - PowerSeries.C β * PowerSeries.X) *
        stationPowerSeries (kind j) (rho j)
      else stationPowerSeries (kind j) (rho j)
    ∀ N : ℕ, kwNormConst (fun n ↦ ∏ j, stationServerWeight (kind j) (n j)) rho N =
      ∑ k ∈ range (N + 1), ((N - k + d).choose d : ℝ) * β ^ (N - k) * PowerSeries.coeff k H := by
  classical
  intro β B d H N
  obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_eq_sup' hM (fun j ↦ stationServerUtil (kind j) (rho j))
  have hβ_eq : β = stationServerUtil (kind j₀) (rho j₀) := by
    dsimp only [β]
    rw [kwMaxServerRate_eq_sup' rho hM, hmax]
  have hj₀B : j₀ ∈ B := by
    rw [mem_kwBottleneckFinset]
    exact ⟨mem_kwMultiServerFinset.mp hj₀, hβ_eq.symm⟩
  have hB_succ : B.card = d + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j₀, hj₀B⟩)).symm
  let F : Fin J → PowerSeries ℝ := fun j ↦ stationPowerSeries (kind j) (rho j)
  let H_fac : Fin J → PowerSeries ℝ := fun j ↦
    if j ∈ B then (1 - PowerSeries.C β * PowerSeries.X) * F j else F j
  have hH_factor : (1 - PowerSeries.C β * PowerSeries.X) ^ B.card * (∏ j : Fin J, F j) = H := by
    have hsplit : ∏ j : Fin J, H_fac j =
        (∏ j ∈ B, (1 - PowerSeries.C β * PowerSeries.X) * F j) * ∏ j ∈ Bᶜ, F j := by
      rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin J)) (fun j ↦ j ∈ B)]
      congr 1
      · exact prod_congr (by ext j; simp) fun j hj ↦ by
          simp only [H_fac, ite_eq_left (by simpa using hj : j ∈ B)]
      · exact prod_congr (by ext j; simp) fun j hj ↦ by
          simp only [H_fac, ite_eq_right (by simpa using hj : j ∉ B)]
    have hB1 : univ.filter (fun j : Fin J ↦ j ∈ B) = B := by ext j; simp
    have hB2 : univ.filter (fun j : Fin J ↦ j ∉ B) = Bᶜ := by ext j; simp
    change _ = ∏ j : Fin J, H_fac j
    rw [hsplit, ← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin J)) (fun j ↦ j ∈ B) F,
      hB1, hB2, prod_mul_distrib, prod_const, mul_assoc]
  have h_inv : PowerSeries.rescale β (PowerSeries.invOneSubPow ℝ B.card).val *
      (1 - PowerSeries.C β * PowerSeries.X) ^ B.card = 1 := by
    have h1 : (1 - PowerSeries.C β * PowerSeries.X : PowerSeries ℝ) ^ B.card =
        PowerSeries.rescale β ((1 - PowerSeries.X : PowerSeries ℝ) ^ B.card) := by
      simp [map_pow, map_sub, map_one, PowerSeries.rescale_X]
    rw [h1, ← map_mul, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ B.card,
      (PowerSeries.invOneSubPow ℝ B.card).val_inv, map_one]
  have hG_eq : ∏ j : Fin J, F j =
      PowerSeries.rescale β (PowerSeries.invOneSubPow ℝ B.card).val * H := by
    rw [← hH_factor, ← mul_assoc, h_inv, one_mul]
  rw [← coeff_prod_stationPowerSeries kind rho N, hG_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦
      PowerSeries.coeff a (PowerSeries.rescale β (PowerSeries.invOneSubPow ℝ B.card).val) *
        PowerSeries.coeff b H]
  have heq : ∀ a ∈ range (N + 1),
      PowerSeries.coeff a (PowerSeries.rescale β (PowerSeries.invOneSubPow ℝ B.card).val) *
        PowerSeries.coeff (N - a) H =
        ((a + d).choose d : ℝ) * β ^ a * PowerSeries.coeff (N - a) H := fun a _ ↦ by
    rw [PowerSeries.coeff_rescale, hB_succ, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, add_comm d a, mul_comm (β ^ a)]
  rw [sum_congr rfl heq, ← Finset.sum_range_reflect (fun k ↦ ((k + d).choose d : ℝ) * β ^ k *
    PowerSeries.coeff (N - k) H) (N + 1)]
  exact sum_congr rfl fun k hk ↦ by
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private lemma gxsFactor_sum_and_tsum {J : ℕ} (kind : Fin J → StationServerKind) (rho : Fin J → ℝ)
    (hM : (kwMultiServerFinset kind).Nonempty) (hrho : ∀ j : Fin J, 0 < rho j)
    (hβ_pos : 0 < kwMaxServerRate kind rho) (j : Fin J) :
    let β := kwMaxServerRate kind rho
    let B := kwBottleneckFinset kind rho
    let H_fac := if j ∈ B then (1 - PowerSeries.C β * PowerSeries.X) *
      stationPowerSeries (kind j) (rho j) else stationPowerSeries (kind j) (rho j)
    Summable (fun k : ℕ ↦ |PowerSeries.coeff k H_fac| * β⁻¹ ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k H_fac * β⁻¹ ^ k = kwGxsFactor (kind j) (rho j) β := by
  classical
  intro β B H_fac
  by_cases hjB : j ∈ B
  · cases hk : kind j with
    | infServer => exact absurd hk (mem_kwBottleneckFinset.mp hjB).1
    | multiServer s =>
      have hutil : rho j / (s : ℝ) = β := by
        have h1 := (mem_kwBottleneckFinset.mp hjB).2
        rwa [hk, stationServerUtil_multiServer] at h1
      have hrho_eq : rho j = (s : ℝ) * β := by
        rw [← hutil]
        field_simp [Nat.cast_ne_zero.mpr s.ne_zero]
      have hH_eq : H_fac = (1 - PowerSeries.C β * PowerSeries.X) *
          stationPowerSeries (.multiServer s) ((s : ℝ) * β) := by
        simp only [H_fac, hjB, ↓reduceIte, hk, hrho_eq]
      rw [hH_eq, kwGxsFactor_def]
      dsimp only
      rw [ite_eq_left hutil]
      exact factor_bottleneck_sum_and_tsum s hβ_pos
  · cases hk : kind j with
    | infServer =>
      have hH_eq : H_fac = stationPowerSeries .infServer (rho j) := by
        simp only [H_fac, hjB, ↓reduceIte, hk]
      rw [hH_eq, kwGxsFactor_def]
      dsimp only
      exact factor_inf_sum_and_tsum (rho j) β (hrho j).le
    | multiServer s =>
      have hmem : j ∈ kwMultiServerFinset kind := mem_kwMultiServerFinset.mpr (by simp [hk])
      have hle : rho j / (s : ℝ) ≤ β := by
        dsimp only [β]
        rw [kwMaxServerRate_eq_sup' rho hM]
        exact le_trans (by simp [hk]) (le_sup' (fun i ↦ stationServerUtil (kind i) (rho i)) hmem)
      have hne : rho j / (s : ℝ) ≠ β := fun heq ↦
        hjB (mem_kwBottleneckFinset.mpr ⟨by simp [hk], by simpa [hk] using heq⟩)
      have hH_eq : H_fac = stationPowerSeries (.multiServer s) (rho j) := by
        simp only [H_fac, hjB, ↓reduceIte, hk]
      rw [hH_eq, kwGxsFactor_def]
      dsimp only
      rw [ite_eq_right hne]
      exact factor_subcritical_sum_and_tsum s (hrho j) hβ_pos (lt_of_le_of_ne hle hne)

/-- **George–Xia–Squillante exact-order normalizing constant asymptotic (`GXS 2012, Theorem 4`)**:
for any mixed network of multi-server and infinite-server stations with nonempty multi-server set
`M = kwMultiServerFinset kind` and strictly positive traffic parameters `rho j > 0`, letting
`β = kwMaxServerRate kind rho` and `B = kwBottleneckFinset kind rho`,
`kwNormConst (fun n ↦ ∏ j, stationServerWeight (kind j) (n j)) rho N /
((N : ℝ) ^ (B.card - 1) * β ^ N)` converges to `kwGxsLimitConst kind rho > 0` as `N → ∞`,
uniformly covering both `B.card = 1` and `B.card ≥ 2`. -/
theorem tendsto_kwNormConst_stationServerWeight {J : ℕ} (kind : Fin J → StationServerKind)
    (rho : Fin J → ℝ) (hM : (kwMultiServerFinset kind).Nonempty) (hrho : ∀ j : Fin J, 0 < rho j) :
    Tendsto (fun N : ℕ ↦
      kwNormConst (fun n ↦ ∏ j : Fin J, stationServerWeight (kind j) (n j)) rho N /
        ((N : ℝ) ^ ((kwBottleneckFinset kind rho).card - 1) *
          (kwMaxServerRate kind rho) ^ N))
      atTop (𝓝 (kwGxsLimitConst kind rho)) := by
  classical
  let β := kwMaxServerRate kind rho
  let B := kwBottleneckFinset kind rho
  let d := B.card - 1
  -- Step 1: Establish positivity of `β` and factor the generating series into `H_fac`.
  obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_eq_sup' hM (fun j ↦ stationServerUtil (kind j) (rho j))
  have hβ_pos : 0 < β := by
    dsimp only [β]
    rw [kwMaxServerRate_eq_sup' rho hM, hmax]
    cases hk : kind j₀ with
    | infServer => exact absurd hk (mem_kwMultiServerFinset.mp hj₀)
    | multiServer s => exact div_pos (hrho j₀) (Nat.cast_pos.mpr s.pos)
  let H_fac : Fin J → PowerSeries ℝ := fun j ↦
    if j ∈ B then (1 - PowerSeries.C β * PowerSeries.X) * stationPowerSeries (kind j) (rho j)
    else stationPowerSeries (kind j) (rho j)
  let H : PowerSeries ℝ := ∏ j : Fin J, H_fac j
  -- Step 2: Obtain absolute summability and value of `H` at `β⁻¹` via Mertens's product theorem.
  obtain ⟨hH_sum, hH_tsum⟩ := prod_series_summable_and_tsum univ H_fac
    (inv_nonneg.mpr hβ_pos.le) (fun j ↦ kwGxsFactor (kind j) (rho j) β)
    (fun j _ ↦ (gxsFactor_sum_and_tsum kind rho hM hrho hβ_pos j).1)
    (fun j _ ↦ (gxsFactor_sum_and_tsum kind rho hM hrho hβ_pos j).2)
  -- Step 3: Apply Tannery's dominated convergence theorem to the convolution series.
  let f : ℕ → ℕ → ℝ := fun N k ↦ if k ≤ N then
    (((N - k + d).choose d : ℝ) / (N : ℝ) ^ d) * (PowerSeries.coeff k H * β⁻¹ ^ k) else 0
  let g : ℕ → ℝ := fun k ↦ (d.factorial : ℝ)⁻¹ * (PowerSeries.coeff k H * β⁻¹ ^ k)
  let bound : ℕ → ℝ := fun k ↦
    (((1 + d : ℝ) ^ d) / (d.factorial : ℝ)) * (|PowerSeries.coeff k H| * β⁻¹ ^ k)
  have htannery := tendsto_tsum_of_dominated_convergence (f := f) (g := g) (bound := bound)
    (hH_sum.mul_left _) (fun k ↦ Tendsto.congr' (by
      filter_upwards [eventually_ge_atTop k] with N hN; simp [f, hN])
      ((tendsto_choose_add_div_pow d k).mul_const _)) (by
      filter_upwards [eventually_ge_atTop 1] with N hN k
      rw [Real.norm_eq_abs]
      by_cases hk : k ≤ N
      · simp only [f, hk, ↓reduceIte, abs_mul, bound]
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) d)),
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hβ_pos.le) k)]
        exact mul_le_mul_of_nonneg_right (choose_add_div_pow_le hk hN)
          (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hβ_pos.le) k))
      · simp only [f, hk, ↓reduceIte, abs_zero, bound]
        exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) d) (Nat.cast_nonneg _))
          (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hβ_pos.le) k)))
  -- Step 4: Identify the finite-sum values of `f N` with the normalized `kwNormConst` ratios.
  have hlim_eq : ∑' k : ℕ, g k = kwGxsLimitConst kind rho := by
    dsimp only [g]
    rw [tsum_mul_left, hH_tsum, kwGxsLimitConst_def]
  rw [hlim_eq] at htannery
  refine htannery.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have htsum_N : ∑' k : ℕ, f N k = ∑ k ∈ range (N + 1), f N k := tsum_eq_sum fun k hk ↦ by
    have hgt : ¬ (k ≤ N) := by simpa [mem_range, Nat.lt_succ_iff] using hk
    simp [f, hgt]
  rw [htsum_N, kwNormConst_stationServer_conv_eq kind rho hM N, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hNd0 : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  change _ = _ / ((N : ℝ) ^ d * β ^ N)
  dsimp only [f]
  rw [ite_eq_left hkN,
    show β ^ N = β ^ (N - k) * β ^ k by rw [← pow_add, Nat.sub_add_cancel hkN], inv_pow]
  dsimp only [β, B, d, H, H_fac]
  have hβ_ne : kwMaxServerRate kind rho ≠ 0 := hβ_pos.ne'
  field_simp [hβ_ne, hNd0]

end GeorgeXiaSquillante

/-! ### 3. Concrete 2-station examples and irreducibility sharpness -/

section ConcreteExamples

/-- Concrete symmetric 2-station routing matrix `P₂` on `Fin 3` (`0` = outside, `1, 2` = stations)
with `P₂ i j = 0` on the diagonal and `1 / 2` off the diagonal. -/
@[expose] noncomputable def kwTwoStationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)

/-- Entrywise nonnegativity of `ProbabilityTheory.kwTwoStationMatrix`. -/
lemma kwTwoStationMatrix_nonneg (i j : Fin 3) : 0 ≤ kwTwoStationMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp [kwTwoStationMatrix]

/-- Row-stochasticity of `ProbabilityTheory.kwTwoStationMatrix`. -/
lemma kwTwoStationMatrix_row_sum (i : Fin 3) : ∑ j : Fin 3, kwTwoStationMatrix i j = 1 := by
  fin_cases i <;> simp [kwTwoStationMatrix, Fin.sum_univ_three] <;> norm_num

/-- Irreducibility of `ProbabilityTheory.kwTwoStationMatrix` in two steps (`P₂² > 0`). -/
theorem kwTwoStationMatrix_irreducible (i j : Fin 3) :
    ∃ k : ℕ, 0 < (kwTwoStationMatrix ^ k) i j := by
  refine ⟨2, ?_⟩
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [kwTwoStationMatrix]

/-- Unique traffic solution `lam = ![1, 1]` and outside-flux conservation for
`kwTwoStationMatrix`. -/
theorem kwTwoStationMatrix_traffic :
    IsKellyTrafficSolution kwTwoStationMatrix ![1, 1] ∧
      (∀ lam, IsKellyTrafficSolution kwTwoStationMatrix lam → lam = ![1, 1]) ∧
      ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * kwTwoStationMatrix i.succ 0 =
        1 - kwTwoStationMatrix 0 0 := by
  have hsol : IsKellyTrafficSolution kwTwoStationMatrix ![1, 1] := by
    intro j
    fin_cases j <;> simp [kwTwoStationMatrix, Fin.sum_univ_two] <;> norm_num
  refine ⟨hsol, fun lam hlam ↦ eq_of_isKellyTrafficSolution kwTwoStationMatrix_nonneg
    kwTwoStationMatrix_row_sum kwTwoStationMatrix_irreducible hlam hsol,
    sum_mul_exit_eq_one_sub_zero_zero kwTwoStationMatrix_row_sum hsol⟩

/-- Concrete 2-station open Jackson network witness with `mu = ![1, 2, 3]` and `rho = ![1/2, 1/3]`,
satisfying global balance and Norton aggregate arrival/departure fluxes at level `N = 1`. -/
theorem kwTwoStationJackson_witness (n : Fin 2 → ℕ) :
    (∑' m : Fin 2 → ℕ,
      kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] m *
        kwOpenRate kwTwoStationMatrix ![1, 2, 3] (fun _ ↦ 1) (fun _ ↦ 1) m n =
      kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] n *
        ∑' m : Fin 2 → ℕ,
          kwOpenRate kwTwoStationMatrix ![1, 2, 3] (fun _ ↦ 1) (fun _ ↦ 1) n m) ∧
      (∑ x ∈ kwLevelFinset 2 1, kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] x *
        ∑ x' ∈ kwLevelFinset 2 2,
          kwOpenRate kwTwoStationMatrix ![1, 2, 3] (fun _ ↦ 1) (fun _ ↦ 1) x x') /
        (∑ x ∈ kwLevelFinset 2 1, kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] x) = 1 ∧
      (∑ x ∈ kwLevelFinset 2 1, kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] x *
        ∑ x' ∈ kwLevelFinset 2 0,
          kwOpenRate kwTwoStationMatrix ![1, 2, 3] (fun _ ↦ 1) (fun _ ↦ 1) x x') /
        (∑ x ∈ kwLevelFinset 2 1, kwStatWeight (fun _ ↦ 1) (1 : ℝ) ![1 / 2, 1 / 3] x) = 6 / 5 := by
  have hlam : IsKellyTrafficSolution kwTwoStationMatrix ![1, 1] := kwTwoStationMatrix_traffic.1
  have hmu : ∀ j : Fin 2, (![1, 2, 3] : Fin 3 → ℝ) j.succ ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num
  have hrho_pos : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 3] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hrho_eq : ∀ j : Fin 2,
      (![1 / 2, 1 / 3] : Fin 2 → ℝ) j = (![1, 1] : Fin 2 → ℝ) j / ![1, 2, 3] j.succ := fun j ↦ by
    fin_cases j <;> norm_num
  have hP00 : kwTwoStationMatrix 0 0 = 0 := by simp [kwTwoStationMatrix]
  refine ⟨kwOpenRate_global_balance kwTwoStationMatrix_row_sum hlam hmu
    (fun _ ↦ one_ne_zero) hrho_eq n, ?_, ?_⟩
  · have hup := kwOpenRate_norton_conditional_arrival_flux kwTwoStationMatrix_row_sum
      (mu := ![1, 2, 3]) (psi := fun _ ↦ 1) (phi := fun _ ↦ 1) (rho := ![1 / 2, 1 / 3])
      (by norm_num) (fun _ ↦ zero_lt_one) hrho_pos 1
    simp only [Matrix.cons_val_zero] at hup
    rw [hup, hP00]
    have hne : kwNormConst (fun _ ↦ (1 : ℝ)) ![1 / 2, 1 / 3] 1 ≠ 0 :=
      (kwNormConst_pos (fun _ ↦ zero_lt_one) hrho_pos 1).ne'
    simp only [sub_zero, one_mul, div_self hne]
  · have hdn := kwOpenRate_norton_conditional_departure_flux hlam kwTwoStationMatrix_row_sum
      (mu := ![1, 2, 3]) (psi := fun _ ↦ 1) (phi := fun _ ↦ 1) (rho := ![1 / 2, 1 / 3])
      (by norm_num) hmu (fun _ ↦ zero_lt_one) hrho_pos hrho_eq (N := 1) (by omega)
    simp only [Matrix.cons_val_zero, Nat.sub_self, kwNormConst_zero] at hdn
    rw [hdn, hP00]
    have hN1 : kwNormConst (fun _ ↦ (1 : ℝ)) ![1 / 2, 1 / 3] 1 = 5 / 6 := by
      have hinj : Function.Injective (![1 / 2, 1 / 3] : Fin 2 → ℝ) := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
      rw [kwNormConst_one_eq_sum_div 2 ![1 / 2, 1 / 3] hinj, Fin.sum_univ_two,
        show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
        show (univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp only [prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hN1]
    norm_num

/-- Concrete 2-station Harrison & infinite-server witnesses at `rho = ![1 / 2, 1 / 3]`. -/
theorem kwTwoStation_harrison_and_infServer_witness (N : ℕ) :
    kwNormConst (fun _ ↦ 1) ![1 / 2, 1 / 3] N = 3 * (1 / 2 : ℝ) ^ N - 2 * (1 / 3 : ℝ) ^ N ∧
      kwNormConst kwInfServerWeight ![1 / 2, 1 / 3] N = (5 / 6 : ℝ) ^ N / (N.factorial : ℝ) ∧
      Tendsto (fun M : ℕ ↦ kwNormConst (fun _ ↦ 1) ![1 / 2, 1 / 3] M / (1 / 2 : ℝ) ^ M)
        atTop (𝓝 3) := by
  have hinj : Function.Injective (![1 / 2, 1 / 3] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
  have hpos : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 3] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [kwNormConst_one_eq_sum_div 2 _ hinj N, Fin.sum_univ_two,
      show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (univ : Finset (Fin 2)).erase 1 = {0} by decide]
    simp only [prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show N + 2 - 1 = N + 1 by omega, pow_succ, pow_succ]
    ring
  · rw [kwNormConst_kwInfServerWeight, Fin.sum_univ_two]
    norm_num
  · have hlim := (tendsto_kwNormConst_one_div_pow hinj hpos).2
    have hβ : (univ : Finset (Fin 2)).sup' univ_nonempty (![1 / 2, 1 / 3] : Fin 2 → ℝ) = 1 / 2 :=
      le_antisymm (sup'_le univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num)
        (le_trans (by norm_num) (le_sup' (![1 / 2, 1 / 3] : Fin 2 → ℝ) (mem_univ 0)))
    have hf : univ.filter (fun i : Fin 2 ↦ (![1 / 2, 1 / 3] : Fin 2 → ℝ) i < 1 / 2) = {1} := by
      ext i
      fin_cases i <;> simp
      norm_num
    have hc : ∏ i ∈ univ.filter (fun i : Fin 2 ↦ (![1 / 2, 1 / 3] : Fin 2 → ℝ) i < 1 / 2),
        (1 - (![1 / 2, 1 / 3] : Fin 2 → ℝ) i / (1 / 2))⁻¹ = 3 := by
      rw [hf, prod_singleton]
      norm_num
    simpa only [hβ, hc] using hlim

/-- Concrete 2-station GXS Theorem 4 witness with **tied bottlenecks** (`|B| = 2`):
two multi-server stations with `s = (2, 3)` and `rho = (1, 3 / 2)` (both having per-server
utilization `1 / 2`) yield `kwNormConst / (N * (1 / 2) ^ N) → 9`. -/
theorem kwTwoStation_gxs_tied_witness :
    let kind : Fin 2 → StationServerKind := ![.multiServer 2, .multiServer 3]
    let rho : Fin 2 → ℝ := ![1, 3 / 2]
    Tendsto (fun N : ℕ ↦
        kwNormConst (fun n ↦ ∏ j, stationServerWeight (kind j) (n j)) rho N /
          ((N : ℝ) * (1 / 2 : ℝ) ^ N))
      atTop (𝓝 9) := by
  intro kind rho
  have hj0 : (0 : Fin 2) ∈ kwMultiServerFinset kind := mem_kwMultiServerFinset.mpr (by simp [kind])
  have hM : (kwMultiServerFinset kind).Nonempty := ⟨0, hj0⟩
  have hrho : ∀ j : Fin 2, 0 < rho j := fun j ↦ by fin_cases j <;> simp [rho]
  have hβ : kwMaxServerRate kind rho = 1 / 2 := by
    rw [kwMaxServerRate_eq_sup' rho hM]
    exact le_antisymm (sup'_le hM _ fun j _ ↦ by fin_cases j <;> simp [kind, rho]; norm_num)
      (le_trans (by simp [kind, rho])
        (le_sup' (fun j ↦ stationServerUtil (kind j) (rho j)) hj0))
  have hB : kwBottleneckFinset kind rho = univ := by
    ext j
    fin_cases j <;> simp [mem_kwBottleneckFinset, kind, rho, hβ]
    norm_num
  have hc : kwGxsLimitConst kind rho = 9 := by
    rw [kwGxsLimitConst_def, hB, card_fin, hβ, Fin.prod_univ_two]
    simp only [kind, rho, kwGxsFactor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      PNat.val_ofNat]
    norm_num
  simpa [hB, hβ, hc] using tendsto_kwNormConst_stationServerWeight kind rho hM hrho

/-- Sharpness witness: the reducible identity matrix `P = 1` admits infinitely many traffic
solutions `lam = c • 1`, showing irreducibility is essential for uniqueness. -/
theorem isKellyTrafficSolution_reducible_nonunique (c : ℝ) :
    IsKellyTrafficSolution (1 : Matrix (Fin 3) (Fin 3) ℝ) (fun _ ↦ c) := fun j ↦ by
  simp [Matrix.one_apply, (Fin.succ_ne_zero j).symm]

end ConcreteExamples

end ProbabilityTheory
