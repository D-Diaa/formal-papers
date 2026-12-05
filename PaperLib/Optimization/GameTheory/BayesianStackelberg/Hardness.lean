/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import PaperLib.Computability.Complexity.FiveOccSAT
public import PaperLib.Optimization.GameTheory.BayesianStackelberg.Basic
public import PaperLib.Optimization.GameTheory.BayesianStackelberg.Reduction

import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# APX-Hardness of Two-Player Bayesian Stackelberg Value

This module proves under standard Lean axioms that computing the Stackelberg value for the
optimizer in a finite two-player Bayesian game is APX-hard for both optimistic and pessimistic
tie-breaking, even when payoffs lie in `[0, 1] ∩ ℚ`, the target threshold is `V = 1`, the leader
has one type (`T_A = 1`, one-sided follower types), and the follower has three actions (`N = 3`)
([Mansour, Mohri, Schneider, and Sivan, Theorem 14][MansourMohriSchneiderSivan2022]).

Combining `PaperLib.GameTheory.reductionGame` and
`PaperLib.Complexity.gapExactThreeSATFiveOcc_npHard` with completeness (`V = 1`) and soundness
(`V ≤ 1 - ε₀ / 20`), we establish NP-hardness of `gapStackelbergUnitOneSided`, `gapStackelberg`,
`gapStackelbergThreshUnitOneSided`, and `gapStackelbergThresh`, multiplicative inapproximability
under `P ≠ NP`, non-vacuity, and boundary sharpness in `ε`.

## Main results

* `PaperLib.GameTheory.reductionGame_completeness`,
  `PaperLib.GameTheory.reductionGame_soundness`: completeness (`V = 1`) and soundness
  (`V ≤ 1 - ε₀ / 20`).
* `PaperLib.GameTheory.gapStackelbergUnitOneSided_npHard`,
  `PaperLib.GameTheory.gapStackelberg_npHard`,
  `PaperLib.GameTheory.gapStackelbergThreshUnitOneSided_npHard`,
  `PaperLib.GameTheory.gapStackelbergThresh_npHard`,
  `PaperLib.GameTheory.exists_gapStackelbergThresh_npHard`: APX-hardness theorem for both
  tie-breaking modes.
* `PaperLib.GameTheory.no_polyTime_mul_approx_lower`,
  `PaperLib.GameTheory.no_polyTime_mul_approx_upper`: conditional multiplicative inapproximability
  assuming `P ≠ NP`.
* `PaperLib.GameTheory.gapStackelberg_nonempty_yes_no`,
  `PaperLib.GameTheory.gapStackelberg_not_npHard_of_le_zero`,
  `PaperLib.GameTheory.gapStackelbergUnitOneSided_not_npHard_of_one_lt`: non-vacuity and
  boundary sharpness in `ε`.

## References

* [Y. Mansour, M. Mohri, J. Schneider, and B. Sivan, *Strategizing against learners in Bayesian
  games*, Proceedings of Thirty Fifth Conference on Learning Theory (COLT 2022), PMLR 178,
  5221–5252, Theorem 14][MansourMohriSchneiderSivan2022]
* [U. Feige, *A threshold of ln n for approximating set cover*, J. ACM 45 (1998), no. 4,
  634–652, Proposition 2.1.2, doi:10.1145/285055.285059][Feige1998]
-/

public section

namespace PaperLib.GameTheory

open scoped BigOperators
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM PaperLib.Complexity

section CompletenessAndSoundness

private lemma list_getD_eq_getElem {α : Type*} (L : List α) (d : α) {i : ℕ}
    (hi : i < L.length) : L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_fin_eq_single_zero {N : ℕ} (hN : N = 0) (f : Fin (N + 1) → ℝ) :
    ∑ x : Fin (N + 1), f x = f ⟨0, by omega⟩ := by
  subst hN
  exact Fin.sum_univ_one f

private noncomputable def finSimplexOfFun {S : Type*} [Fintype S] (x : S → ℝ)
    (hnn : ∀ s, 0 ≤ x s) (hsum : ∑ s, x s = 1) : Convexity.StdSimplex ℝ S where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg s := by simpa using hnn s
  total := by simpa [Finsupp.sum_fintype] using hsum

@[simp]
private lemma finSimplexOfFun_weights {S : Type*} [Fintype S] (x : S → ℝ)
    (hnn : ∀ s, 0 ≤ x s) (hsum : ∑ s, x s = 1) (s : S) :
    (finSimplexOfFun x hnn hsum).weights s = x s := rfl

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (2 * n), f a = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_fin_eq_sum_range_of_eq {N M : ℕ} (hNM : N = M) (g : Fin N → ℝ) (f : ℕ → ℝ)
    (hg : ∀ a : Fin N, g a = f a.val) :
    ∑ a : Fin N, g a = ∑ k ∈ Finset.range M, f k := by
  have h0 : ∑ a : Fin N, g a = ∑ a : Fin N, f a.val := Finset.sum_congr rfl fun a _ ↦ hg a
  rw [h0, Fin.sum_univ_eq_sum_range f N, hNM]

private lemma sum_fin_two_mul {n : ℕ} (g : Fin (2 * n) → ℝ) :
    ∑ i : Fin n, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) =
      ∑ a : Fin (2 * n), g a := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < 2 * n then g ⟨k, hk⟩ else 0
  have h1 :
      ∑ i : Fin n, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) =
        ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (2 * i) + f (2 * i + 1)) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1' : 2 * i.val < 2 * n := by omega
    have h2' : 2 * i.val + 1 < 2 * n := by omega
    simp only [f, h1', h2', ↓reduceDIte]
  have h2 : ∑ a : Fin (2 * n), g a = ∑ k ∈ Finset.range (2 * n), f k := by
    refine sum_fin_eq_sum_range_of_eq rfl g f fun a ↦ ?_
    simp only [f, a.isLt, ↓reduceDIte, Fin.eta]
  rw [h1, h2, sum_range_two_mul]

/-- **Completeness** of `reductionGame`: if `φ` is a satisfiable nonempty `E3SAT-5` formula and
`0 < δ ≤ 1`, then both pessimistic and optimistic Stackelberg values of `reductionGame δ φ` equal
`1`. -/
theorem reductionGame_completeness {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {φ : CNF ℕ}
    (hsat : φ.Satisfiable) (h5 : IsExactThreeSATFiveOcc φ) (hne : 0 < φ.length) :
    (reductionGame δ φ).stackelbergValue .pessimistic = 1 ∧
      (reductionGame δ φ).stackelbergValue .optimistic = 1 := by
  obtain ⟨⟨hn, _⟩, _⟩ := fiveOcc_distinctVars_card_and_bound h5 hne
  have hm : 0 < φ.length := hne
  let n := (CNF.distinctVars φ).length
  let m := φ.length
  obtain ⟨htA_zero, htB, hmA, hnB_eq⟩ := reductionGame_nontrivial_dims (δ := δ) hn hm
  have htA : (reductionGame δ φ).leaderTypesMinusOne + 1 = 1 := by omega
  have hnB : (reductionGame δ φ).followerActionsMinusOne + 1 = 3 := by omega
  have hunit : (reductionGame δ φ).IsUnitBounded :=
    reductionGame_isUnitBounded hδ0.le hδ1 φ
  have hle_opt := (RatBayesianGame.stackelbergValue_mem_Icc_of_isUnitBounded hunit .optimistic).2
  have hle_pess := pessStackelbergValue_le_optStackelbergValue (reductionGame δ φ).toRealGame
  rw [RatBayesianGame.stackelbergValue_eq, stackelbergValue_optimistic] at hle_opt
  rw [RatBayesianGame.stackelbergValue_eq, stackelbergValue_pessimistic,
    RatBayesianGame.stackelbergValue_eq, stackelbergValue_optimistic]
  suffices hge_pess : 1 ≤ pessStackelbergValue (reductionGame δ φ).toRealGame by
    exact ⟨le_antisymm (hle_pess.trans hle_opt) hge_pess,
      le_antisymm hle_opt (hge_pess.trans hle_pess)⟩
  obtain ⟨σ, hσ⟩ := hsat
  let G := (reductionGame δ φ).toRealGame
  let xNat : ℕ → ℝ := fun k ↦
    if σ ((CNF.distinctVars φ).getD (k / 2) 0) = decide (k % 2 = 0) then (1 : ℝ) / n else 0
  let xFn : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1) → ℝ := fun a ↦ xNat a.val
  have hx_nonneg : ∀ a, 0 ≤ xFn a := fun a ↦ by dsimp only [xFn, xNat]; split_ifs <;> positivity
  have hx_sum : ∑ a, xFn a = 1 := by
    rw [sum_fin_eq_sum_range_of_eq hmA xFn xNat (fun _ ↦ rfl), sum_range_two_mul]
    have hpair : ∀ i ∈ Finset.range n, xNat (2 * i) + xNat (2 * i + 1) = (1 : ℝ) / n := by
      intro i _
      dsimp only [xNat]
      have hd1 : (2 * i) / 2 = i := by omega
      have hd2 : (2 * i + 1) / 2 = i := by omega
      have hm1 : (2 * i) % 2 = 0 := by omega
      have hm2 : (2 * i + 1) % 2 = 1 := by omega
      rw [hd1, hd2, hm1, hm2]
      cases σ ((CNF.distinctVars φ).getD i 0) <;> simp
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  let πstar : BehavioralPolicy (Fin ((reductionGame δ φ).leaderTypesMinusOne + 1))
      (Fin ((reductionGame δ φ).leaderActionsMinusOne + 1)) :=
    fun _ ↦ finSimplexOfFun xFn hx_nonneg hx_sum
  have hπ_sum : ∀ θA, ∑ a : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1),
      (πstar θA).weights a = 1 := fun θA ↦ by
    simpa only [πstar, finSimplexOfFun_weights] using hx_sum
  obtain ⟨hprior, hlead, hfoll⟩ := reductionGame_toReal_nontrivial (δ := δ) hn hm
  have h_all_one : ∀ β ∈ followerBestResponseRules G πstar, expectedLeaderPayoff G πstar β = 1 := by
    intro β hβ
    rw [mem_followerBestResponseRules_iff] at hβ
    rw [expectedLeaderPayoff_eq]
    have hcond_eq : ∀ θB, condLeaderPayoff G θB πstar (β θB) = G.prior ⟨0, by omega⟩ θB := by
      intro θB
      have hbrθ := (mem_followerBestResponses_iff G θB πstar (β θB)).mp (hβ θB)
      by_cases hθ : θB.val < (CNF.distinctVars φ).length
      · let i := θB.val
        let bstar : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) :=
          if σ ((CNF.distinctVars φ).getD i 0) then ⟨0, by omega⟩ else ⟨1, by omega⟩
        let b2 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨2, by omega⟩
        have hbstar_lt2 : bstar.val < 2 := by dsimp [bstar]; split_ifs <;> simp
        have h2a_lt : 2 * i < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
        have h2a1_lt : 2 * i + 1 < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
        have hU_bstar : interimFollowerPayoff G θB πstar bstar =
            ((9 : ℝ) / (10 * n)) * ((1 : ℝ) / n) := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          rw [hprior ⟨0, by omega⟩ θB]
          simp only [hθ, ↓reduceIte]
          congr 1
          cases hσi : σ ((CNF.distinctVars φ).getD i 0)
          · have hsum_one : ∑ a, (πstar ⟨0, by omega⟩).weights a *
                G.followerPayoff ⟨0, by omega⟩ θB a bstar =
                (πstar ⟨0, by omega⟩).weights ⟨2 * i + 1, h2a1_lt⟩ * 1 := by
              refine (Finset.sum_eq_single
                  (⟨2 * i + 1, h2a1_lt⟩ : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1))
                  (fun a _ hne ↦ ?_)
                  (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
              · rw [hfoll ⟨0, by omega⟩ θB a bstar]
                simp only [hθ, ↓reduceIte]
                have hbval : bstar.val = 1 := by dsimp only [bstar]; rw [hσi]; rfl
                have hne_val : a.val ≠ 2 * i + 1 := fun h ↦ hne (Fin.ext h)
                simp [hbval, i, hne_val]
              · rw [hfoll ⟨0, by omega⟩ θB ⟨2 * i + 1, h2a1_lt⟩ bstar]
                simp only [hθ, ↓reduceIte]
                have hbval : bstar.val = 1 := by dsimp only [bstar]; rw [hσi]; rfl
                simp [hbval, i]
            rw [hsum_one, mul_one]
            change xNat (2 * i + 1) = 1 / (n : ℝ)
            dsimp only [xNat]
            rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, hσi]
            simp
          · have hsum_one : ∑ a, (πstar ⟨0, by omega⟩).weights a *
                G.followerPayoff ⟨0, by omega⟩ θB a bstar =
                (πstar ⟨0, by omega⟩).weights ⟨2 * i, h2a_lt⟩ * 1 := by
              refine (Finset.sum_eq_single
                  (⟨2 * i, h2a_lt⟩ : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1))
                  (fun a _ hne ↦ ?_)
                  (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
              · rw [hfoll ⟨0, by omega⟩ θB a bstar]
                simp only [hθ, ↓reduceIte]
                have hbval : bstar.val = 0 := by dsimp only [bstar]; rw [hσi]; rfl
                have hne_val : a.val ≠ 2 * i := fun h ↦ hne (Fin.ext h)
                simp [hbval, i, hne_val]
              · rw [hfoll ⟨0, by omega⟩ θB ⟨2 * i, h2a_lt⟩ bstar]
                simp only [hθ, ↓reduceIte]
                have hbval : bstar.val = 0 := by dsimp only [bstar]; rw [hσi]; rfl
                simp [hbval, i]
            rw [hsum_one, mul_one]
            change xNat (2 * i) = 1 / (n : ℝ)
            dsimp only [xNat]
            rw [show (2 * i) / 2 = i by omega, show (2 * i) % 2 = 0 by omega, hσi]
            simp
        have hU_b2 : interimFollowerPayoff G θB πstar b2 =
            ((9 : ℝ) / (10 * n)) * ((1 - (δ : ℝ)) / n) := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          rw [hprior ⟨0, by omega⟩ θB]
          simp only [hθ, ↓reduceIte]
          congr 1
          have huf : ∀ a, G.followerPayoff ⟨0, by omega⟩ θB a b2 = (1 - (δ : ℝ)) / n :=
            fun a ↦ by
              rw [hfoll ⟨0, by omega⟩ θB a b2]
              simp only [hθ, ↓reduceIte]
              simp [b2, n]
          simp_rw [huf, ← Finset.sum_mul, hπ_sum ⟨0, by omega⟩, one_mul]
        have hU_other : ∀ b : Fin ((reductionGame δ φ).followerActionsMinusOne + 1),
            b ≠ bstar → b ≠ b2 → interimFollowerPayoff G θB πstar b = 0 := by
          intro b hnb1 hnb2
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          suffices h0 : ∑ a, (πstar ⟨0, by omega⟩).weights a *
              G.followerPayoff ⟨0, by omega⟩ θB a b = 0 by
            rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hb_lt2 : b.val < 2 := by
            have : b.val ≠ 2 := fun h ↦ hnb2 (Fin.ext h)
            omega
          cases hσi : σ ((CNF.distinctVars φ).getD i 0)
          · have hbv0 : b.val = 0 := by
              have hbne1 : b.val ≠ 1 := fun h ↦ hnb1 (Fin.ext (by
                dsimp only [bstar]; rw [hσi]; simp [h]))
              omega
            by_cases ha : a.val = 2 * i
            · have hx0 : (πstar ⟨0, by omega⟩).weights a = 0 := by
                change xNat a.val = 0
                dsimp only [xNat]
                rw [ha, show (2 * i) / 2 = i by omega, show (2 * i) % 2 = 0 by omega, hσi]
                simp
              rw [hx0, zero_mul]
            · rw [hfoll ⟨0, by omega⟩ θB a b]
              simp only [hθ, ↓reduceIte]
              simp [hbv0, i, ha]
          · have hbv1 : b.val = 1 := by
              have hbne0 : b.val ≠ 0 := fun h ↦ hnb1 (Fin.ext (by
                dsimp only [bstar]; rw [hσi]; simp [h]))
              omega
            by_cases ha : a.val = 2 * i + 1
            · have hx0 : (πstar ⟨0, by omega⟩).weights a = 0 := by
                change xNat a.val = 0
                dsimp only [xNat]
                rw [ha, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, hσi]
                simp
              rw [hx0, zero_mul]
            · rw [hfoll ⟨0, by omega⟩ θB a b]
              simp only [hθ, ↓reduceIte]
              simp [hbv1, i, ha]
        have hβ_eq : β θB = bstar := by
          by_contra hne_b
          have hle := hbrθ bstar
          by_cases hb2 : β θB = b2
          · rw [hb2, hU_b2, hU_bstar] at hle
            have hδr : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ0
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hlt : ((9 : ℝ) / (10 * n)) * ((1 - (δ : ℝ)) / n) <
                ((9 : ℝ) / (10 * n)) * ((1 : ℝ) / n) :=
              mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hn_pos) (by positivity)
            linarith
          · rw [hU_other (β θB) hne_b hb2, hU_bstar] at hle
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hpos : (0 : ℝ) < ((9 : ℝ) / (10 * n)) * ((1 : ℝ) / n) := by positivity
            linarith
        rw [condLeaderPayoff_eq, hβ_eq, sum_fin_eq_single_zero htA_zero]
        have hlu : ∀ a, G.leaderPayoff ⟨0, by omega⟩ θB a bstar = 1 := fun a ↦ by
          rw [hlead ⟨0, by omega⟩ θB a bstar]
          simp only [hθ, hbstar_lt2, ↓reduceIte]
        simp_rw [hlu, mul_one, hπ_sum ⟨0, by omega⟩, mul_one]
      · have hj : θB.val - n < m := by omega
        have hcl_true : φ[θB.val - n].eval σ = true :=
          (CNF.eval_eq_true_iff σ φ).mp hσ φ[θB.val - n] (List.getElem_mem hj)
        obtain ⟨l, hl_mem, hl_sat⟩ := (Clause.eval_eq_true_iff σ _).mp hcl_true
        have hl_dv : l.1 ∈ CNF.distinctVars φ :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl_mem⟩)
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hl_dv
        let astar_nat := if l.2 then 2 * i else 2 * i + 1
        have hastar_lt : astar_nat < (reductionGame δ φ).leaderActionsMinusOne + 1 := by
          dsimp [astar_nat]; split_ifs <;> omega
        let astar : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1) := ⟨astar_nat, hastar_lt⟩
        have hastar_div : astar.val / 2 = i := by
          dsimp [astar, astar_nat]
          cases l.2
          · simp; omega
          · simp
        have hastar_mod : decide (astar.val % 2 = 0) = l.2 := by
          dsimp [astar, astar_nat]
          by_cases hl2 : l.2 <;> simp [hl2]
        have hastar_lit :
            ((CNF.distinctVars φ).getD (astar.val / 2) 0, decide (astar.val % 2 = 0)) = l := by
          rw [hastar_div, hastar_mod, list_getD_eq_getElem _ _ hi, hi_eq]
        have hx_astar : (πstar ⟨0, by omega⟩).weights astar = (1 : ℝ) / n := by
          change xNat astar.val = 1 / (n : ℝ)
          dsimp only [xNat]
          rw [hastar_div, hastar_mod, list_getD_eq_getElem _ _ hi, hi_eq, hl_sat]
          simp
        let b0 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨0, by omega⟩
        let b1 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨1, by omega⟩
        let b2 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨2, by omega⟩
        have hU0_ge : ((1 : ℝ) / (10 * m)) * ((1 : ℝ) / n) ≤
            interimFollowerPayoff G θB πstar b0 := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          rw [hprior ⟨0, by omega⟩ θB]
          simp only [hθ, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hf_astar : G.followerPayoff ⟨0, by omega⟩ θB astar b0 = 1 := by
            rw [hfoll ⟨0, by omega⟩ θB astar b0]
            simp only [hθ, ↓reduceIte]
            have hcond : b0.val = 0 ∧
                ((CNF.distinctVars φ).getD (astar.val / 2) 0, decide (astar.val % 2 = 0)) ∈
                  φ.getD (θB.val - (CNF.distinctVars φ).length) [] := by
              refine ⟨rfl, ?_⟩
              rw [hastar_lit, list_getD_eq_getElem _ _ hj]
              exact hl_mem
            simp only [hcond, and_self, ↓reduceIte]
          calc
            (1 : ℝ) / n = (πstar ⟨0, by omega⟩).weights astar *
                G.followerPayoff ⟨0, by omega⟩ θB astar b0 := by rw [hf_astar, mul_one, hx_astar]
            _ ≤ ∑ a, (πstar ⟨0, by omega⟩).weights a *
                G.followerPayoff ⟨0, by omega⟩ θB a b0 := by
              refine Finset.single_le_sum (f := fun a ↦ (πstar ⟨0, by omega⟩).weights a *
                  G.followerPayoff ⟨0, by omega⟩ θB a b0) (fun a _ ↦ ?_) (Finset.mem_univ astar)
              have hδr1 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
              have hnn_f : 0 ≤ G.followerPayoff ⟨0, by omega⟩ θB a b0 := by
                rw [hfoll ⟨0, by omega⟩ θB a b0]
                simp only [hθ, ↓reduceIte]
                split_ifs
                · exact zero_le_one
                · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
                · exact le_rfl
              exact mul_nonneg ((πstar ⟨0, by omega⟩).weights_nonneg a) hnn_f
        have hU1 : interimFollowerPayoff G θB πstar b1 = 0 := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          suffices h0 : ∑ a, (πstar ⟨0, by omega⟩).weights a *
              G.followerPayoff ⟨0, by omega⟩ θB a b1 = 0 by
            rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [hfoll ⟨0, by omega⟩ θB a b1]
          simp only [hθ, ↓reduceIte]
          simp [b1]
        have hU2 : interimFollowerPayoff G θB πstar b2 =
            ((1 : ℝ) / (10 * m)) * ((1 - (δ : ℝ)) / n) := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          rw [hprior ⟨0, by omega⟩ θB]
          simp only [hθ, ↓reduceIte]
          congr 1
          have huf : ∀ a, G.followerPayoff ⟨0, by omega⟩ θB a b2 = (1 - (δ : ℝ)) / n :=
            fun a ↦ by
              rw [hfoll ⟨0, by omega⟩ θB a b2]
              simp only [hθ, ↓reduceIte]
              simp [b2, n]
          simp_rw [huf, ← Finset.sum_mul, hπ_sum ⟨0, by omega⟩, one_mul]
        have hβ_eq : β θB = b0 := by
          have hle := hbrθ b0
          have hbv_lt : (β θB).val < 3 := by omega
          interval_cases hbv : (β θB).val
          · exact Fin.ext hbv
          · have hb_is1 : β θB = b1 := Fin.ext hbv
            rw [hb_is1, hU1] at hle
            have hpos : (0 : ℝ) < ((1 : ℝ) / (10 * m)) * ((1 : ℝ) / n) := by positivity
            linarith
          · have hb_is2 : β θB = b2 := Fin.ext hbv
            rw [hb_is2, hU2] at hle
            have hδr : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ0
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hdiff : ((1 : ℝ) / (10 * m)) * ((1 - (δ : ℝ)) / n) <
                ((1 : ℝ) / (10 * m)) * ((1 : ℝ) / n) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact div_lt_div_of_pos_right (by linarith) hn_pos
            linarith
        rw [condLeaderPayoff_eq, hβ_eq, sum_fin_eq_single_zero htA_zero]
        have hlu : ∀ a, G.leaderPayoff ⟨0, by omega⟩ θB a b0 = 1 := fun a ↦ by
          rw [hlead ⟨0, by omega⟩ θB a b0]
          simp only [hθ, ↓reduceIte]
          simp [b0]
        simp_rw [hlu, mul_one, hπ_sum ⟨0, by omega⟩, mul_one]
    rw [Finset.sum_congr rfl fun θB _ ↦ hcond_eq θB]
    have hsum1 := G.sum_prior_eq_one
    rw [sum_fin_eq_single_zero htA_zero] at hsum1
    exact hsum1
  exact le_pessStackelbergValue_of_forall πstar fun β hβ ↦ (h_all_one β hβ).ge

private noncomputable def varActSet (φ : CNF ℕ) (τ : ℝ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) :
    Finset (Fin (CNF.distinctVars φ).length) :=
  Finset.univ.filter fun i ↦ τ ≤ max (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩)

private noncomputable def clActSet (φ : CNF ℕ) (τ : ℝ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) : Finset (Fin φ.length) :=
  Finset.univ.filter fun j ↦
    τ ≤ ∑ a : Fin (2 * (CNF.distinctVars φ).length) with
      ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val], x a

private lemma soundness_var_upper {δ : ℚ} {φ : CNF ℕ}
    (hn : 0 < (CNF.distinctVars φ).length) (hm : 0 < φ.length)
    (π : BehavioralPolicy (Fin ((reductionGame δ φ).leaderTypesMinusOne + 1))
      (Fin ((reductionGame δ φ).leaderActionsMinusOne + 1)))
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ)
    (hx : ∀ a : Fin (2 * (CNF.distinctVars φ).length),
      x a = (π ⟨0, by omega⟩).weights
        ⟨a.val, by rw [(reductionGame_nontrivial_dims hn hm).2.2.1]; exact a.isLt⟩)
    (i : Fin (CNF.distinctVars φ).length) :
    ∀ b ∈ followerBestResponses (reductionGame δ φ).toRealGame
        ⟨i.val, by rw [(reductionGame_nontrivial_dims hn hm).2.1]; omega⟩ π,
      condLeaderPayoff (reductionGame δ φ).toRealGame
          ⟨i.val, by rw [(reductionGame_nontrivial_dims hn hm).2.1]; omega⟩ π b ≤
        if i ∈ varActSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x then
          (9 : ℝ) / (10 * (CNF.distinctVars φ).length)
        else 0 := by
  classical
  obtain ⟨htA_zero, htB, hmA, hnB_eq⟩ := reductionGame_nontrivial_dims (δ := δ) hn hm
  obtain ⟨hprior, hlead, hfoll⟩ := reductionGame_toReal_nontrivial (δ := δ) hn hm
  let G := (reductionGame δ φ).toRealGame
  let n := (CNF.distinctVars φ).length
  let τ : ℝ := (1 - (δ : ℝ)) / n
  intro b hb
  have hbr := (mem_followerBestResponses_iff G ⟨i.val, by omega⟩ π b).mp hb
  split_ifs with hi
  · rw [condLeaderPayoff_eq, sum_fin_eq_single_zero htA_zero,
      hprior ⟨0, by omega⟩ ⟨i.val, by omega⟩]
    simp only [i.isLt, ↓reduceIte]
    calc
      ((9 : ℝ) / (10 * n)) * ∑ a, (π ⟨0, by omega⟩).weights a *
          G.leaderPayoff ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b
        ≤ ((9 : ℝ) / (10 * n)) * ∑ a, (π ⟨0, by omega⟩).weights a * 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ?_ ((π ⟨0, by omega⟩).weights_nonneg a)) (by positivity)
          rw [hlead ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b]
          simp only [i.isLt, ↓reduceIte]
          split_ifs <;> norm_num
      _ = (9 : ℝ) / (10 * n) := by simp
  · have hi_lt : max (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩) < τ := by
      simpa [varActSet, τ] using hi
    have hx0_lt : x ⟨2 * i.val, by omega⟩ < τ := (le_max_left _ _).trans_lt hi_lt
    have hx1_lt : x ⟨2 * i.val + 1, by omega⟩ < τ := (le_max_right _ _).trans_lt hi_lt
    let b2 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨2, by omega⟩
    have hU2 : interimFollowerPayoff G ⟨i.val, by omega⟩ π b2 = ((9 : ℝ) / (10 * n)) * τ := by
      rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero,
        hprior ⟨0, by omega⟩ ⟨i.val, by omega⟩]
      simp only [i.isLt, ↓reduceIte]
      congr 1
      have huf : ∀ a, G.followerPayoff ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b2 = τ := fun a ↦ by
        rw [hfoll ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b2]
        simp only [i.isLt, ↓reduceIte]
        simp [b2, τ, n]
      simp_rw [huf, ← Finset.sum_mul, (π ⟨0, by omega⟩).total_of_fintype, one_mul]
    have hb_eq2 : b = b2 := by
      have hle := hbr b2
      have hbv_lt : b.val < 3 := by omega
      interval_cases hbv : b.val
      · have hU0 : interimFollowerPayoff G ⟨i.val, by omega⟩ π b =
            ((9 : ℝ) / (10 * n)) * x ⟨2 * i.val, by omega⟩ := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero,
            hprior ⟨0, by omega⟩ ⟨i.val, by omega⟩]
          simp only [i.isLt, ↓reduceIte]
          congr 1
          have h2i_lt : 2 * i.val < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
          refine (Finset.sum_eq_single
            (⟨2 * i.val, h2i_lt⟩ : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1))
            (fun a _ hne ↦ ?_)
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
          · rw [hfoll ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b]
            simp only [i.isLt, ↓reduceIte]
            have hne_v : a.val ≠ 2 * i.val := fun h ↦ hne (Fin.ext h)
            simp [hbv, hne_v]
          · rw [hfoll ⟨0, by omega⟩ ⟨i.val, by omega⟩ ⟨2 * i.val, h2i_lt⟩ b]
            simp only [i.isLt, hbv, true_and, true_or, ↓reduceIte, mul_one]
            exact (hx ⟨2 * i.val, by omega⟩).symm
        rw [hU0, hU2] at hle
        have : ((9 : ℝ) / (10 * n)) * x ⟨2 * i.val, by omega⟩ <
            ((9 : ℝ) / (10 * n)) * τ := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          exact mul_lt_mul_of_pos_left hx0_lt (by positivity)
        linarith
      · have hU1 : interimFollowerPayoff G ⟨i.val, by omega⟩ π b =
            ((9 : ℝ) / (10 * n)) * x ⟨2 * i.val + 1, by omega⟩ := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero,
            hprior ⟨0, by omega⟩ ⟨i.val, by omega⟩]
          simp only [i.isLt, ↓reduceIte]
          congr 1
          have h2i_lt : 2 * i.val + 1 < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
          refine (Finset.sum_eq_single
            (⟨2 * i.val + 1, h2i_lt⟩ : Fin ((reductionGame δ φ).leaderActionsMinusOne + 1))
            (fun a _ hne ↦ ?_)
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
          · rw [hfoll ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b]
            simp only [i.isLt, ↓reduceIte]
            have hne_v : a.val ≠ 2 * i.val + 1 := fun h ↦ hne (Fin.ext h)
            simp [hbv, hne_v]
          · rw [hfoll ⟨0, by omega⟩ ⟨i.val, by omega⟩ ⟨2 * i.val + 1, h2i_lt⟩ b]
            simp only [i.isLt, hbv, one_ne_zero, false_and, ↓reduceIte, true_and, false_or,
              mul_one]
            exact (hx ⟨2 * i.val + 1, by omega⟩).symm
        rw [hU1, hU2] at hle
        have : ((9 : ℝ) / (10 * n)) * x ⟨2 * i.val + 1, by omega⟩ <
            ((9 : ℝ) / (10 * n)) * τ := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          exact mul_lt_mul_of_pos_left hx1_lt (by positivity)
        linarith
      · exact Fin.ext hbv
    rw [condLeaderPayoff_eq, sum_fin_eq_single_zero htA_zero, hb_eq2]
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_))
    have hl0 : G.leaderPayoff ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b2 = 0 := by
      rw [hlead ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b2]
      simp only [i.isLt, ↓reduceIte]
      simp [b2]
    change (π ⟨0, by omega⟩).weights a * G.leaderPayoff ⟨0, by omega⟩ ⟨i.val, by omega⟩ a b2 = 0
    rw [hl0, mul_zero]

private lemma soundness_cl_upper {δ : ℚ} (hδ1 : δ < 1) {φ : CNF ℕ}
    (hn : 0 < (CNF.distinctVars φ).length) (hm : 0 < φ.length)
    (π : BehavioralPolicy (Fin ((reductionGame δ φ).leaderTypesMinusOne + 1))
      (Fin ((reductionGame δ φ).leaderActionsMinusOne + 1)))
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ)
    (hx : ∀ a : Fin (2 * (CNF.distinctVars φ).length),
      x a = (π ⟨0, by omega⟩).weights
        ⟨a.val, by rw [(reductionGame_nontrivial_dims hn hm).2.2.1]; exact a.isLt⟩)
    (j : Fin φ.length) :
    ∀ b ∈ followerBestResponses (reductionGame δ φ).toRealGame
        ⟨(CNF.distinctVars φ).length + j.val,
          by rw [(reductionGame_nontrivial_dims hn hm).2.1]; omega⟩ π,
      condLeaderPayoff (reductionGame δ φ).toRealGame
          ⟨(CNF.distinctVars φ).length + j.val,
            by rw [(reductionGame_nontrivial_dims hn hm).2.1]; omega⟩ π b ≤
        if j ∈ clActSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x then
          (1 : ℝ) / (10 * φ.length)
        else 0 := by
  classical
  obtain ⟨htA_zero, htB, hmA, hnB_eq⟩ := reductionGame_nontrivial_dims (δ := δ) hn hm
  obtain ⟨hprior, hlead, hfoll⟩ := reductionGame_toReal_nontrivial (δ := δ) hn hm
  let G := (reductionGame δ φ).toRealGame
  let n := (CNF.distinctVars φ).length
  let m := φ.length
  let τ : ℝ := (1 - (δ : ℝ)) / n
  have hnot : ¬ n + j.val < (CNF.distinctVars φ).length := by dsimp only [n]; omega
  intro b hb
  have hbr := (mem_followerBestResponses_iff G ⟨n + j.val, by omega⟩ π b).mp hb
  split_ifs with hj
  · rw [condLeaderPayoff_eq, sum_fin_eq_single_zero htA_zero,
      hprior ⟨0, by omega⟩ ⟨n + j.val, by omega⟩]
    simp only [hnot, ↓reduceIte]
    calc
      ((1 : ℝ) / (10 * m)) * ∑ a, (π ⟨0, by omega⟩).weights a *
          G.leaderPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b
        ≤ ((1 : ℝ) / (10 * m)) * ∑ a, (π ⟨0, by omega⟩).weights a * 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ?_ ((π ⟨0, by omega⟩).weights_nonneg a)) (by positivity)
          rw [hlead ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b]
          simp only [hnot, ↓reduceIte]
          split_ifs <;> norm_num
      _ = (1 : ℝ) / (10 * m) := by simp
  · have hj_lt : ∑ a : Fin (2 * n) with
        ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val], x a < τ := by
      simpa [clActSet, τ] using hj
    let b2 : Fin ((reductionGame δ φ).followerActionsMinusOne + 1) := ⟨2, by omega⟩
    have hU2 : interimFollowerPayoff G ⟨n + j.val, by omega⟩ π b2 = ((1 : ℝ) / (10 * m)) * τ := by
      rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero,
        hprior ⟨0, by omega⟩ ⟨n + j.val, by omega⟩]
      simp only [hnot, ↓reduceIte]
      congr 1
      have huf : ∀ a, G.followerPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b2 = τ := fun a ↦ by
        rw [hfoll ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b2]
        simp only [hnot, ↓reduceIte]
        simp [b2, τ, n]
      simp_rw [huf, ← Finset.sum_mul, (π ⟨0, by omega⟩).total_of_fintype, one_mul]
    have hb_eq2 : b = b2 := by
      have hle := hbr b2
      have hbv_lt : b.val < 3 := by omega
      interval_cases hbv : b.val
      · have hU0 : interimFollowerPayoff G ⟨n + j.val, by omega⟩ π b =
            ((1 : ℝ) / (10 * m)) * ∑ a : Fin (2 * n) with
              ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val],
              x a := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero,
            hprior ⟨0, by omega⟩ ⟨n + j.val, by omega⟩]
          simp only [hnot, ↓reduceIte]
          congr 1
          let fG : ℕ → ℝ := fun k ↦
            if hk : k < (reductionGame δ φ).leaderActionsMinusOne + 1 then
              (π ⟨0, by omega⟩).weights ⟨k, hk⟩ *
                G.followerPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ ⟨k, hk⟩ b
            else 0
          let fX : ℕ → ℝ := fun k ↦
            if hk : k < 2 * n then
              if ((CNF.distinctVars φ).getD (k / 2) 0, decide (k % 2 = 0)) ∈ φ[j.val] then
                x ⟨k, hk⟩
              else 0
            else 0
          have hG_eq : ∑ a, (π ⟨0, by omega⟩).weights a *
              G.followerPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b =
              ∑ k ∈ Finset.range (2 * n), fG k := by
            refine sum_fin_eq_sum_range_of_eq hmA _ fG fun a ↦ ?_
            simp only [fG, a.isLt, ↓reduceDIte, Fin.eta]
          have hX_eq : (∑ a : Fin (2 * n) with
              ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val], x a) =
              ∑ k ∈ Finset.range (2 * n), fX k := by
            rw [Finset.sum_filter]
            refine sum_fin_eq_sum_range_of_eq rfl _ fX fun a ↦ ?_
            simp only [fX, a.isLt, ↓reduceDIte, Fin.eta]
          rw [hG_eq, hX_eq]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k < 2 * n := Finset.mem_range.mp hk
          have hk'' : k < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
          dsimp only [fG, fX]
          simp only [hk', hk'', ↓reduceDIte]
          rw [hfoll ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ ⟨k, hk''⟩ b]
          simp only [hnot, ↓reduceIte]
          have hsub : n + j.val - (CNF.distinctVars φ).length = j.val := by dsimp only [n]; omega
          rw [← hx ⟨k, hk'⟩]
          rw [hsub, list_getD_eq_getElem _ _ j.isLt]
          simp [hbv]
        rw [hU0, hU2] at hle
        have : ((1 : ℝ) / (10 * m)) * (∑ a : Fin (2 * n) with
            ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val],
            x a) < ((1 : ℝ) / (10 * m)) * τ := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          exact mul_lt_mul_of_pos_left hj_lt (by positivity)
        linarith
      · have hU1 : interimFollowerPayoff G ⟨n + j.val, by omega⟩ π b = 0 := by
          rw [interimFollowerPayoff_eq, sum_fin_eq_single_zero htA_zero]
          suffices h0 : ∑ a, (π ⟨0, by omega⟩).weights a *
              G.followerPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b = 0 by
            rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [hfoll ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b]
          simp only [hnot, ↓reduceIte]
          simp [hbv]
        rw [hU1, hU2] at hle
        have hδr1 : (δ : ℝ) < 1 := by exact_mod_cast hδ1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hτ_pos : 0 < τ := div_pos (by linarith) hn_pos
        have hpos : (0 : ℝ) < ((1 : ℝ) / (10 * m)) * τ := by positivity
        linarith
      · exact Fin.ext hbv
    rw [condLeaderPayoff_eq, sum_fin_eq_single_zero htA_zero, hb_eq2]
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_))
    have hl0 : G.leaderPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b2 = 0 := by
      rw [hlead ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b2]
      simp only [hnot, ↓reduceIte]
      simp [b2]
    change (π ⟨0, by omega⟩).weights a * G.leaderPayoff ⟨0, by omega⟩ ⟨n + j.val, by omega⟩ a b2 = 0
    rw [hl0, mul_zero]

private noncomputable def sigOfWeights (φ : CNF ℕ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) : ℕ → Bool := by
  classical
  exact fun v ↦
    if h : v ∈ CNF.distinctVars φ then
      let idx := (CNF.distinctVars φ).idxOf v
      have hidx : idx < (CNF.distinctVars φ).length := List.idxOf_lt_length_of_mem h
      decide (x ⟨2 * idx + 1, by omega⟩ ≤ x ⟨2 * idx, by omega⟩)
    else false

private lemma sigOfWeights_getElem (φ : CNF ℕ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) (i : Fin (CNF.distinctVars φ).length) :
    sigOfWeights φ x (CNF.distinctVars φ)[i.val] =
      decide (x ⟨2 * i.val + 1, by omega⟩ ≤ x ⟨2 * i.val, by omega⟩) := by
  classical
  have hmem : (CNF.distinctVars φ)[i.val] ∈ CNF.distinctVars φ := List.getElem_mem i.isLt
  have hidx : (CNF.distinctVars φ).idxOf (CNF.distinctVars φ)[i.val] = i.val :=
    (CNF.nodup_distinctVars φ).idxOf_getElem i.val i.isLt
  dsimp only [sigOfWeights]
  simp only [hmem, ↓reduceDIte, hidx]

private noncomputable def badActIdx (φ : CNF ℕ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ)
    (i : Fin (CNF.distinctVars φ).length) : Fin (2 * (CNF.distinctVars φ).length) :=
  if sigOfWeights φ x (CNF.distinctVars φ)[i.val] then ⟨2 * i.val + 1, by omega⟩
  else ⟨2 * i.val, by omega⟩

private noncomputable def badVarSet (φ : CNF ℕ) (τ : ℝ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) :
    Finset (Fin (CNF.distinctVars φ).length) :=
  Finset.univ.filter fun i ↦ τ / 3 ≤ x (badActIdx φ x i)

private lemma soundness_bad_bound {δ : ℚ} (hδ1 : δ < 1) {φ : CNF ℕ}
    (hn : 0 < (CNF.distinctVars φ).length)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) (hx_nn : ∀ a, 0 ≤ x a)
    (hx_sum : ∑ a, x a = 1) :
    ((badVarSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x).card : ℝ) ≤
      (3 * (δ : ℝ) / (1 - (δ : ℝ))) * (CNF.distinctVars φ).length +
        3 * (((varActSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x)ᶜ).card : ℝ) := by
  classical
  let n := (CNF.distinctVars φ).length
  let τ : ℝ := (1 - (δ : ℝ)) / n
  let Svar := varActSet φ τ x
  let B := badVarSet φ τ x
  have hδr1 : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ_pos : 0 < τ := div_pos (by linarith) hn_pos
  let good : Fin n → Fin (2 * n) := fun i ↦
    if sigOfWeights φ x (CNF.distinctVars φ)[i.val] then ⟨2 * i.val, by omega⟩
    else ⟨2 * i.val + 1, by omega⟩
  have hgood_max : ∀ i : Fin n,
      x (good i) = max (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩) := by
    intro i
    dsimp only [good]
    rw [sigOfWeights_getElem]
    by_cases hle : x ⟨2 * i.val + 1, by omega⟩ ≤ x ⟨2 * i.val, by omega⟩
    · simp [hle]
    · have hlt : x ⟨2 * i.val, by omega⟩ ≤ x ⟨2 * i.val + 1, by omega⟩ := le_of_not_ge hle
      simp [hle, max_eq_right hlt]
  have hbad_min : ∀ i : Fin n,
      x (badActIdx φ x i) = min (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩) := by
    intro i
    dsimp only [badActIdx]
    rw [sigOfWeights_getElem]
    by_cases hle : x ⟨2 * i.val + 1, by omega⟩ ≤ x ⟨2 * i.val, by omega⟩
    · simp [hle]
    · have hlt : x ⟨2 * i.val, by omega⟩ ≤ x ⟨2 * i.val + 1, by omega⟩ := le_of_not_ge hle
      simp [hle, min_eq_left hlt]
  have hgb_sum : ∀ i : Fin n,
      x (good i) + x (badActIdx φ x i) =
        x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ := fun i ↦ by
    rw [hgood_max, hbad_min]; exact max_add_min _ _
  have hsimplex_pair :
      ∑ i : Fin n, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩) = 1 := by
    rw [sum_fin_two_mul x, hx_sum]
  have hB_ineq : τ * (Svar.card : ℝ) + (τ / 3) * (B.card : ℝ) ≤ 1 := by
    rw [← hsimplex_pair]
    have hterm : ∀ i : Fin n,
        (if i ∈ Svar then τ else 0) + (if i ∈ B then τ / 3 else 0) ≤
          x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩ := by
      intro i
      rw [← hgb_sum i]
      have hg_ge_b : x (badActIdx φ x i) ≤ x (good i) := by
        rw [hgood_max, hbad_min]; exact min_le_max
      have hg_nn : 0 ≤ x (good i) := hx_nn _
      have hb_nn : 0 ≤ x (badActIdx φ x i) := hx_nn _
      by_cases hiS : i ∈ Svar <;> by_cases hiB : i ∈ B
      · have h1 : τ ≤ x (good i) := by rw [hgood_max]; simpa [Svar, varActSet] using hiS
        have h2 : τ / 3 ≤ x (badActIdx φ x i) := by simpa [B, badVarSet] using hiB
        simp [hiS, hiB]; linarith
      · have h1 : τ ≤ x (good i) := by rw [hgood_max]; simpa [Svar, varActSet] using hiS
        simp [hiS, hiB]; linarith
      · have h2 : τ / 3 ≤ x (badActIdx φ x i) := by simpa [B, badVarSet] using hiB
        simp [hiS, hiB]; linarith
      · simp [hiS, hiB]; linarith
    calc
      τ * (Svar.card : ℝ) + (τ / 3) * (B.card : ℝ)
        = ∑ i : Fin n, ((if i ∈ Svar then τ else 0) + (if i ∈ B then τ / 3 else 0)) := by
          simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin n, (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
  have hSvar_compl : (Svar.card : ℝ) + (Svarᶜ.card : ℝ) = n := by
    exact_mod_cast (Finset.card_add_card_compl Svar).trans (Fintype.card_fin n)
  have hnτ : (n : ℝ) * τ = 1 - (δ : ℝ) := by
    dsimp [τ]; field_simp [hn_pos.ne']
  have hstep1 : (τ / 3) * (B.card : ℝ) ≤ (δ : ℝ) + τ * (Svarᶜ.card : ℝ) := by
    have hsc : (Svar.card : ℝ) = (n : ℝ) - (Svarᶜ.card : ℝ) := by linarith
    rw [hsc] at hB_ineq
    nlinarith
  have hdiv : 0 < τ / 3 := by positivity
  calc
    (B.card : ℝ) = ((τ / 3) * (B.card : ℝ)) / (τ / 3) := by field_simp [hdiv.ne']
    _ ≤ ((δ : ℝ) + τ * (Svarᶜ.card : ℝ)) / (τ / 3) :=
      div_le_div_of_nonneg_right hstep1 hdiv.le
    _ = (3 * (δ : ℝ) / (1 - (δ : ℝ))) * n + 3 * (Svarᶜ.card : ℝ) := by
      dsimp [τ]
      field_simp [hn_pos.ne', (show (1 : ℝ) - (δ : ℝ) ≠ 0 by linarith)]

private lemma soundness_falsified_cl_card {φ : CNF ℕ}
    (h5 : IsExactThreeSATFiveOcc φ) (hne : 0 < φ.length) {τ : ℝ} (hτ_pos : 0 < τ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) :
    ((clActSet φ τ x).filter fun j : Fin φ.length ↦
        φ[j.val].eval (sigOfWeights φ x) = false).card ≤
      5 * (badVarSet φ τ x).card := by
  classical
  obtain ⟨⟨hn, _⟩, h5_bound⟩ := fiveOcc_distinctVars_card_and_bound h5 hne
  let n := (CNF.distinctVars φ).length
  let m := φ.length
  let σ := sigOfWeights φ x
  let Scl := clActSet φ τ x
  let B := badVarSet φ τ x
  have hsub :
      (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = false) ⊆
        Finset.univ.filter fun j : Fin m ↦
          ∃ i ∈ B, ∃ l ∈ φ[j.val], l.1 = (CNF.distinctVars φ)[i.val] := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hj_cl, hj_eval⟩ := hj
    have hj_sum : τ ≤ ∑ a : Fin (2 * n) with
        ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val], x a := by
      simpa [Scl, clActSet] using hj_cl
    let Aj := Finset.univ.filter fun a : Fin (2 * n) ↦
      ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val]
    have hAj_card : Aj.card ≤ 3 := by
      let fLit : Fin (2 * n) → Literal ℕ := fun a ↦
        ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0))
      have hf_inj : Function.Injective fLit := by
        intro a₁ a₂ h
        have ha1_lt : a₁.val / 2 < (CNF.distinctVars φ).length := by dsimp only [n]; omega
        have ha2_lt : a₂.val / 2 < (CNF.distinctVars φ).length := by dsimp only [n]; omega
        have hf1 : (CNF.distinctVars φ)[a₁.val / 2]'ha1_lt =
            (CNF.distinctVars φ)[a₂.val / 2]'ha2_lt := by
          have hfst := congrArg Prod.fst h
          dsimp only [fLit] at hfst
          rwa [list_getD_eq_getElem _ _ ha1_lt, list_getD_eq_getElem _ _ ha2_lt] at hfst
        have hdiv : a₁.val / 2 = a₂.val / 2 := (CNF.nodup_distinctVars φ).getElem_inj_iff.mp hf1
        have hf2 : decide (a₁.val % 2 = 0) = decide (a₂.val % 2 = 0) := congrArg Prod.snd h
        have hmod : a₁.val % 2 = a₂.val % 2 := by
          have ha1 : a₁.val % 2 = 0 ∨ a₁.val % 2 = 1 := by omega
          have ha2 : a₂.val % 2 = 0 ∨ a₂.val % 2 = 1 := by omega
          rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> simp_all
        exact Fin.ext (by omega)
      have hcard_le : Aj.card ≤ φ[j.val].toFinset.card :=
        Finset.card_le_card_of_injOn fLit
          (fun a ha ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2)
          (fun a₁ _ a₂ _ h ↦ hf_inj h)
      have hlen3 : φ[j.val].length = 3 :=
        ((isExactThreeSATFiveOcc_iff.mp h5).1 φ[j.val] (List.getElem_mem j.isLt)).length_eq
      exact hcard_le.trans ((List.toFinset_card_le _).trans hlen3.le)
    have hex_bad : ∃ a ∈ Aj, τ / 3 ≤ x a := by
      by_contra hnone
      push Not at hnone
      by_cases hne_Aj : Aj.Nonempty
      · have hlt : ∑ a ∈ Aj, x a < ∑ _a ∈ Aj, (τ / 3) :=
          Finset.sum_lt_sum_of_nonempty hne_Aj hnone
        have hle_τ : ∑ _a ∈ Aj, (τ / 3) ≤ τ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle3 : (Aj.card : ℝ) * (τ / 3) ≤ 3 * (τ / 3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hAj_card) (by positivity)
          linarith
        change τ ≤ ∑ a ∈ Aj, x a at hj_sum
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_Aj
        change τ ≤ ∑ a ∈ Aj, x a at hj_sum
        rw [hne_Aj, Finset.sum_empty] at hj_sum
        linarith
    obtain ⟨a, ha_mem, ha_ge⟩ := hex_bad
    have ha_lit :
        ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈ φ[j.val] :=
      (Finset.mem_filter.mp ha_mem).2
    let i : Fin n := ⟨a.val / 2, by omega⟩
    have hi_val : i.val = a.val / 2 := rfl
    have hlit_v : ((CNF.distinctVars φ)[i.val], decide (a.val % 2 = 0)) ∈ φ[j.val] := by
      dsimp only [i]
      rwa [list_getD_eq_getElem _ _ (by dsimp only [n]; omega)] at ha_lit
    have hlit_false : σ (CNF.distinctVars φ)[i.val] ≠ decide (a.val % 2 = 0) := by
      intro heq
      have hct : φ[j.val].eval σ = true :=
        (Clause.eval_eq_true_iff σ _).mpr ⟨_, hlit_v, heq⟩
      rw [hct] at hj_eval
      exact Bool.noConfusion hj_eval
    have ha_eq_bad : a = badActIdx φ x i := by
      dsimp only [badActIdx]
      cases hσ_eq : sigOfWeights φ x (CNF.distinctVars φ)[i.val]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod : a.val % 2 = 0 := by
          change sigOfWeights φ x (CNF.distinctVars φ)[i.val] ≠ decide (a.val % 2 = 0) at hlit_false
          rw [hσ_eq] at hlit_false
          simpa using hlit_false
        exact Fin.ext (by change a.val = 2 * i.val; rw [hi_val]; omega)
      · simp only [↓reduceIte]
        have hmod : a.val % 2 = 1 := by
          change sigOfWeights φ x (CNF.distinctVars φ)[i.val] ≠ decide (a.val % 2 = 0) at hlit_false
          rw [hσ_eq] at hlit_false
          have : a.val % 2 ≠ 0 := by simpa using hlit_false
          omega
        exact Fin.ext (by change a.val = 2 * i.val + 1; rw [hi_val]; omega)
    have hi_B : i ∈ B := by
      dsimp only [B, badVarSet]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, ha_eq_bad ▸ ha_ge⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi_B, _, hlit_v, rfl⟩
  exact (Finset.card_le_card hsub).trans (h5_bound B)

private lemma soundness_rounding_bound {δ : ℚ} (hδ1 : δ < 1) {ε₀ : ℝ}
    (hδ_eps : (9 * (δ : ℝ)) / (1 - (δ : ℝ)) < ε₀ / 2) {φ : CNF ℕ}
    (h5 : IsExactThreeSATFiveOcc φ) (hne : 0 < φ.length) (hunsat : ε₀ ≤ CNF.unsatVal φ)
    (x : Fin (2 * (CNF.distinctVars φ).length) → ℝ) (hx_nn : ∀ a, 0 ≤ x a)
    (hx_sum : ∑ a, x a = 1) :
    (9 : ℝ) / (10 * (CNF.distinctVars φ).length) *
        ((varActSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x).card : ℝ) +
      (1 : ℝ) / (10 * φ.length) *
        ((clActSet φ ((1 - (δ : ℝ)) / (CNF.distinctVars φ).length) x).card : ℝ) ≤
      1 - ε₀ / 20 := by
  classical
  obtain ⟨⟨hn, h5_cnt⟩, _⟩ := fiveOcc_distinctVars_card_and_bound h5 hne
  let n := (CNF.distinctVars φ).length
  let m := φ.length
  let τ : ℝ := (1 - (δ : ℝ)) / n
  let Svar := varActSet φ τ x
  let Scl := clActSet φ τ x
  let B := badVarSet φ τ x
  let σ := sigOfWeights φ x
  have hδr1 : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hne
  have hτ_pos : 0 < τ := div_pos (by linarith) hn_pos
  have hB_bound : (B.card : ℝ) ≤ (3 * (δ : ℝ) / (1 - (δ : ℝ))) * n + 3 * (Svarᶜ.card : ℝ) :=
    soundness_bad_bound hδ1 hn x hx_nn hx_sum
  have hScl_falsified_card :
      (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card ≤ 5 * B.card :=
    soundness_falsified_cl_card h5 hne hτ_pos x
  have hSvar_compl : (Svar.card : ℝ) + (Svarᶜ.card : ℝ) = n := by
    exact_mod_cast (Finset.card_add_card_compl Svar).trans (Fintype.card_fin n)
  have hScl_compl : (Scl.card : ℝ) + (Sclᶜ.card : ℝ) = m := by
    exact_mod_cast (Finset.card_add_card_compl Scl).trans (Fintype.card_fin m)
  have hcnt_unsat : (ε₀ * m : ℝ) ≤ (CNF.countUnsat σ φ : ℝ) := by
    have hle_val := hunsat.trans (CNF.unsatVal_le φ σ)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    calc
      ε₀ * m ≤ ((CNF.countUnsat σ φ : ℝ) / m) * m :=
        mul_le_mul_of_nonneg_right hle_val hm_pos.le
      _ = CNF.countUnsat σ φ := by field_simp [hm_ne]
  have hScl_sat_card :
      ((Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card : ℝ) ≤ (1 - ε₀) * m := by
    have hcard_eq := CNF.countUnsat_eq_card σ φ
    have hsub_sat : (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true) ⊆
        (Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = true) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    have hpart_m :
        (Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card +
          (Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card = m := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun j ↦ φ[j.val].eval σ = true)
      simpa using hp
    have hc1 : (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card ≤
        (Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card :=
      Finset.card_le_card hsub_sat
    have hc2 : (Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card =
        CNF.countUnsat σ φ := by
      simpa [m] using hcard_eq.symm
    have hm_eq : ((Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card : ℝ) +
        (CNF.countUnsat σ φ : ℝ) = m := by exact_mod_cast (hc2 ▸ hpart_m)
    have hc1r : ((Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card : ℝ) := by
      exact_mod_cast hc1
    linarith
  have hScl_part : Scl.card =
      (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card +
        (Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := Scl) (p := fun j ↦ φ[j.val].eval σ = true)
    simpa using hp.symm
  have hScl_card_bound : (Scl.card : ℝ) ≤ (1 - ε₀) * m + 5 * (B.card : ℝ) := by
    have h1 : (Scl.card : ℝ) =
        ((Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = true).card : ℝ) +
          ((Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card : ℝ) := by
      exact_mod_cast hScl_part
    have h2 :
        ((Scl.filter fun j : Fin m ↦ φ[j.val].eval σ = false).card : ℝ) ≤ 5 * (B.card : ℝ) := by
      exact_mod_cast hScl_falsified_card
    linarith
  have h5_real : (5 : ℝ) * n = 3 * m := by exact_mod_cast h5_cnt
  have hScl_compl_lb :
      ((1 : ℝ) / (10 * m)) * (Sclᶜ.card : ℝ) ≥
        (ε₀ - 9 * (δ : ℝ) / (1 - (δ : ℝ))) / 10 - (9 : ℝ) / (10 * n) * (Svarᶜ.card : ℝ) := by
    have hstep : (Sclᶜ.card : ℝ) ≥
        (ε₀ - 9 * (δ : ℝ) / (1 - (δ : ℝ))) * m - 15 * (Svarᶜ.card : ℝ) := by
      have h15 : 5 * ((3 * (δ : ℝ) / (1 - (δ : ℝ))) * n) =
          (9 * (δ : ℝ) / (1 - (δ : ℝ))) * m := by
        calc
          5 * ((3 * (δ : ℝ) / (1 - (δ : ℝ))) * n)
            = (3 * (δ : ℝ) / (1 - (δ : ℝ))) * (5 * n) := by ring
          _ = (3 * (δ : ℝ) / (1 - (δ : ℝ))) * (3 * m) := by rw [h5_real]
          _ = (9 * (δ : ℝ) / (1 - (δ : ℝ))) * m := by ring
      nlinarith [hScl_compl, hScl_card_bound, hB_bound]
    have hdiv : ((1 : ℝ) / (10 * m)) * (Sclᶜ.card : ℝ) ≥
        ((1 : ℝ) / (10 * m)) * ((ε₀ - 9 * (δ : ℝ) / (1 - (δ : ℝ))) * m - 15 * (Svarᶜ.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    have hcancel :
        ((1 : ℝ) / (10 * m)) *
            ((ε₀ - 9 * (δ : ℝ) / (1 - (δ : ℝ))) * m - 15 * (Svarᶜ.card : ℝ)) =
          (ε₀ - 9 * (δ : ℝ) / (1 - (δ : ℝ))) / 10 - (9 : ℝ) / (10 * n) * (Svarᶜ.card : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h1mδ : (1 : ℝ) - (δ : ℝ) ≠ 0 := by linarith
      field_simp [hm_ne, hn_ne, h1mδ]
      linear_combination -(3 * (Svarᶜ.card : ℝ) * (1 - (δ : ℝ))) * h5_real
    linarith
  have hfinal_eq :
      (9 : ℝ) / (10 * n) * (Svar.card : ℝ) + (1 : ℝ) / (10 * m) * (Scl.card : ℝ) =
        1 - (9 : ℝ) / (10 * n) * (Svarᶜ.card : ℝ) - (1 : ℝ) / (10 * m) * (Sclᶜ.card : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hA : (Svar.card : ℝ) = n - Svarᶜ.card := by linarith
    have hB' : (Scl.card : ℝ) = m - Sclᶜ.card := by linarith
    rw [hA, hB']
    field_simp [hn_ne, hm_ne]
    ring
  change (9 : ℝ) / (10 * n) * (Svar.card : ℝ) + (1 : ℝ) / (10 * m) * (Scl.card : ℝ) ≤ 1 - ε₀ / 20
  linarith

/-- **Soundness** of `reductionGame`: for any `ε₀ > 0` and rational `δ ∈ (0, 1)` satisfying
`9 δ / (1 - δ) < ε₀ / 2`, if `φ` is a nonempty `E3SAT-5` formula with `ε₀ ≤ CNF.unsatVal φ`,
then both pessimistic and optimistic Stackelberg values of `reductionGame δ φ` are at most
`1 - ε₀ / 20`. -/
theorem reductionGame_soundness {δ : ℚ} (_hδ0 : 0 < δ) (hδ1 : δ < 1) {ε₀ : ℝ} (_hε₀ : 0 < ε₀)
    (hδ_eps : (9 * (δ : ℝ)) / (1 - (δ : ℝ)) < ε₀ / 2) {φ : CNF ℕ}
    (h5 : IsExactThreeSATFiveOcc φ) (hne : 0 < φ.length) (hunsat : ε₀ ≤ CNF.unsatVal φ) :
    (reductionGame δ φ).stackelbergValue .pessimistic ≤ 1 - ε₀ / 20 ∧
      (reductionGame δ φ).stackelbergValue .optimistic ≤ 1 - ε₀ / 20 := by
  obtain ⟨⟨hn, _⟩, _⟩ := fiveOcc_distinctVars_card_and_bound h5 hne
  have hm : 0 < φ.length := hne
  let n := (CNF.distinctVars φ).length
  let m := φ.length
  let G := (reductionGame δ φ).toRealGame
  obtain ⟨htA_zero, htB, hmA, hnB_eq⟩ := reductionGame_nontrivial_dims (δ := δ) hn hm
  have hle_pess := pessStackelbergValue_le_optStackelbergValue G
  suffices hopt : optStackelbergValue G ≤ 1 - ε₀ / 20 by
    rw [RatBayesianGame.stackelbergValue_eq, RatBayesianGame.stackelbergValue_eq,
      stackelbergValue_pessimistic, stackelbergValue_optimistic]
    exact ⟨hle_pess.trans hopt, hopt⟩
  refine optStackelbergValue_le_of_forall fun π ↦ ?_
  classical
  rw [sSup_expectedLeaderPayoff_eq_sum_sup']
  let x : Fin (2 * n) → ℝ := fun a ↦ (π ⟨0, by omega⟩).weights ⟨a.val, by omega⟩
  have hx_nn : ∀ a, 0 ≤ x a := fun a ↦ (π ⟨0, by omega⟩).weights_nonneg _
  have hx_sum : ∑ a : Fin (2 * n), x a = 1 := by
    let fNat : ℕ → ℝ := fun k ↦
      if hk : k < (reductionGame δ φ).leaderActionsMinusOne + 1 then
        (π ⟨0, by omega⟩).weights ⟨k, hk⟩
      else 0
    have hsum0 : ∑ a, (π ⟨0, by omega⟩).weights a = ∑ k ∈ Finset.range (2 * n), fNat k := by
      refine sum_fin_eq_sum_range_of_eq hmA _ fNat fun a ↦ ?_
      simp only [fNat, a.isLt, ↓reduceDIte, Fin.eta]
    have hx_eq : ∑ a : Fin (2 * n), x a = ∑ k ∈ Finset.range (2 * n), fNat k := by
      refine sum_fin_eq_sum_range_of_eq rfl x fNat fun a ↦ ?_
      have ha' : a.val < (reductionGame δ φ).leaderActionsMinusOne + 1 := by omega
      simp only [fNat, ha', ↓reduceDIte, x]
    rw [hx_eq, ← hsum0, (π ⟨0, by omega⟩).total_of_fintype]
  let τ : ℝ := (1 - (δ : ℝ)) / n
  let Svar := varActSet φ τ x
  let Scl := clActSet φ τ x
  let term : ℕ → ℝ := fun k ↦
    if hk : k < (reductionGame δ φ).followerTypesMinusOne + 1 then
      (Finset.univ.filter (· ∈ followerBestResponses G ⟨k, hk⟩ π)).sup'
        (by
          obtain ⟨b, hb⟩ := followerBestResponses_nonempty G ⟨k, hk⟩ π
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
        (condLeaderPayoff G ⟨k, hk⟩ π)
    else 0
  have hsum_split :
      (∑ θB : Fin ((reductionGame δ φ).followerTypesMinusOne + 1),
        (Finset.univ.filter (· ∈ followerBestResponses G θB π)).sup'
          (by
            obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
          (condLeaderPayoff G θB π)) =
        ∑ k ∈ Finset.range n, term k + ∑ k ∈ Finset.range m, term (n + k) := by
    have hcong :
        (∑ θB : Fin ((reductionGame δ φ).followerTypesMinusOne + 1),
          (Finset.univ.filter (· ∈ followerBestResponses G θB π)).sup'
            (by
              obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
              exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
            (condLeaderPayoff G θB π)) =
          ∑ k ∈ Finset.range (n + m), term k := by
      refine sum_fin_eq_sum_range_of_eq htB _ term fun θB ↦ ?_
      simp only [term, θB.isLt, ↓reduceDIte, Fin.eta]
    rw [hcong, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range n, term k ≤ (9 : ℝ) / (10 * n) * Svar.card := by
    have hvar := soundness_var_upper (δ := δ) hn hm π x (fun _ ↦ rfl)
    calc
      ∑ k ∈ Finset.range n, term k
        = ∑ i : Fin n, term i.val := by rw [Fin.sum_univ_eq_sum_range term n]
      _ ≤ ∑ i : Fin n, (if i ∈ Svar then (9 : ℝ) / (10 * n) else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_lt : i.val < (reductionGame δ φ).followerTypesMinusOne + 1 := by omega
        dsimp only [term]
        simp only [hi_lt, ↓reduceDIte]
        refine Finset.sup'_le _ _ fun b hb ↦ ?_
        exact hvar i b (Finset.mem_filter.mp hb).2
      _ = (9 : ℝ) / (10 * n) * Svar.card := by
        simp [nsmul_eq_mul, mul_comm]
  have h2 : ∑ k ∈ Finset.range m, term (n + k) ≤ (1 : ℝ) / (10 * m) * Scl.card := by
    have hcl := soundness_cl_upper hδ1 hn hm π x (fun _ ↦ rfl)
    calc
      ∑ k ∈ Finset.range m, term (n + k)
        = ∑ j : Fin m, term (n + j.val) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ term (n + k)) m]
      _ ≤ ∑ j : Fin m, (if j ∈ Scl then (1 : ℝ) / (10 * m) else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_lt : n + j.val < (reductionGame δ φ).followerTypesMinusOne + 1 := by omega
        dsimp only [term]
        simp only [hj_lt, ↓reduceDIte]
        refine Finset.sup'_le _ _ fun b hb ↦ ?_
        exact hcl j b (Finset.mem_filter.mp hb).2
      _ = (1 : ℝ) / (10 * m) * Scl.card := by
        simp [nsmul_eq_mul, mul_comm]
  have hbound := soundness_rounding_bound hδ1 hδ_eps h5 hne hunsat x hx_nn hx_sum
  linarith [hsum_split, h1, h2, hbound]

end CompletenessAndSoundness

section HardnessAndSharpness

private noncomputable def stackelbergReductionDelta : ℚ :=
  Classical.choose (exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1 / 36)
    (div_pos feigeFiveOccGap_pos (by norm_num : (0 : ℝ) < 36))))

private lemma stackelbergReductionDelta_spec :
    (0 : ℝ) < (stackelbergReductionDelta : ℝ) ∧
      (stackelbergReductionDelta : ℝ) < min (1 / 36) (feigeFiveOccGap / 36) :=
  Classical.choose_spec (exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1 / 36)
    (div_pos feigeFiveOccGap_pos (by norm_num : (0 : ℝ) < 36))))

private lemma stackelbergReductionDelta_pos : 0 < stackelbergReductionDelta := by
  exact_mod_cast stackelbergReductionDelta_spec.1

private lemma stackelbergReductionDelta_lt_one : stackelbergReductionDelta < 1 := by
  have h : (stackelbergReductionDelta : ℝ) < 1 / 36 :=
    stackelbergReductionDelta_spec.2.trans_le (min_le_left _ _)
  exact_mod_cast h.trans (by norm_num : (1 : ℝ) / 36 < 1)

private lemma stackelbergReductionDelta_ratio :
    (9 * (stackelbergReductionDelta : ℝ)) / (1 - (stackelbergReductionDelta : ℝ)) <
      feigeFiveOccGap / 2 := by
  have h1 : (stackelbergReductionDelta : ℝ) < 1 / 36 :=
    stackelbergReductionDelta_spec.2.trans_le (min_le_left _ _)
  have h2 : (stackelbergReductionDelta : ℝ) < feigeFiveOccGap / 36 :=
    stackelbergReductionDelta_spec.2.trans_le (min_le_right _ _)
  have hden : (1 : ℝ) / 2 < 1 - (stackelbergReductionDelta : ℝ) := by linarith
  calc
    (9 * (stackelbergReductionDelta : ℝ)) / (1 - (stackelbergReductionDelta : ℝ))
      < (9 * (stackelbergReductionDelta : ℝ)) / (1 / 2) := by
        exact div_lt_div_of_pos_left (by have := stackelbergReductionDelta_spec.1; linarith)
          (by norm_num) hden
    _ = 18 * (stackelbergReductionDelta : ℝ) := by ring
    _ < 18 * (feigeFiveOccGap / 36) := by linarith
    _ = feigeFiveOccGap / 2 := by ring

private theorem polyTimeReducible_fiveOcc_gapStackelbergUnitOneSided
    (mode : StackelbergTieBreak) {εstar : ℝ} (hε0 : 0 < εstar)
    (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    PromiseProblem.PolyTimeReducible encCNF encRatBayesianGame
      (GapExactThreeSATFiveOcc (1 - feigeFiveOccGap))
      (gapStackelbergUnitOneSided mode εstar) := by
  refine ⟨reductionGame stackelbergReductionDelta,
    computableInPolyTime_reductionGame stackelbergReductionDelta, ?_, ?_⟩
  · intro φ hφ
    rw [mem_yes_GapExactThreeSATFiveOcc] at hφ
    have hcomp := reductionGame_completeness stackelbergReductionDelta_pos
      stackelbergReductionDelta_lt_one.le hφ.1 hφ.2.1 hφ.2.2
    rw [mem_yes_gapStackelbergUnitOneSided]
    refine ⟨?_,
      reductionGame_isUnitBounded stackelbergReductionDelta_pos.le
        stackelbergReductionDelta_lt_one.le φ,
      reductionGame_hasOneSidedFollowerTypes stackelbergReductionDelta φ,
      reductionGame_hasThreeFollowerActions stackelbergReductionDelta φ⟩
    cases mode <;> simp [hcomp]
  · intro φ hφ
    rw [mem_no_GapExactThreeSATFiveOcc (by linarith [feigeFiveOccGap_pos]), sub_sub_cancel] at hφ
    have hsound := reductionGame_soundness stackelbergReductionDelta_pos
      stackelbergReductionDelta_lt_one feigeFiveOccGap_pos stackelbergReductionDelta_ratio
      hφ.2.1 hφ.2.2 hφ.1
    rw [mem_no_gapStackelbergUnitOneSided]
    refine ⟨⟨?_, hε0⟩,
      reductionGame_isUnitBounded stackelbergReductionDelta_pos.le
        stackelbergReductionDelta_lt_one.le φ,
      reductionGame_hasOneSidedFollowerTypes stackelbergReductionDelta φ,
      reductionGame_hasThreeFollowerActions stackelbergReductionDelta φ⟩
    cases mode
    · exact hsound.2.trans (by linarith)
    · exact hsound.1.trans (by linarith)

/-- **APX-hardness (Theorem 14, unit-bounded one-sided Stackelberg gap)**: for any
`0 < ε_* ≤ ε₀ / 20` and both optimistic and pessimistic tie-breaking,
`gapStackelbergUnitOneSided mode ε_*` is `NP`-hard under deterministic polynomial-time
reductions. -/
theorem gapStackelbergUnitOneSided_npHard (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    PromiseProblem.NPHard encRatBayesianGame (gapStackelbergUnitOneSided mode εstar) :=
  gapExactThreeSATFiveOcc_npHard.trans
    (polyTimeReducible_fiveOcc_gapStackelbergUnitOneSided mode hε0 hε_le)

/-- **APX-hardness (general unit-normalized Stackelberg gap)**: `gapStackelberg mode ε_*` is
`NP`-hard for any `0 < ε_* ≤ ε₀ / 20` and both tie-breaking modes. -/
theorem gapStackelberg_npHard (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    PromiseProblem.NPHard encRatBayesianGame (gapStackelberg mode εstar) :=
  (gapStackelbergUnitOneSided_npHard mode hε0 hε_le).mono
    (fun _ h ↦ mem_yes_gapStackelberg.mpr (mem_yes_gapStackelbergUnitOneSided.mp h).1)
    (fun _ h ↦ mem_no_gapStackelberg.mpr (mem_no_gapStackelbergUnitOneSided.mp h).1)

/-- **APX-hardness (thresholded restricted Stackelberg gap)**: `gapStackelbergThreshUnitOneSided`
is `NP`-hard for any `0 < ε_* ≤ ε₀ / 20` and both tie-breaking modes. -/
theorem gapStackelbergThreshUnitOneSided_npHard (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    PromiseProblem.NPHard encRatBayesianGameWithThresh
      (gapStackelbergThreshUnitOneSided mode εstar) := by
  refine (gapStackelbergUnitOneSided_npHard mode hε0 hε_le).trans ⟨fun G ↦ (G, 1), ?_, ?_, ?_⟩
  · exact ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)
  · intro G hG
    rw [mem_yes_gapStackelbergUnitOneSided] at hG
    rw [mem_yes_gapStackelbergThreshUnitOneSided]
    exact ⟨⟨by simpa using hG.1, zero_lt_one⟩, hG.2⟩
  · intro G hG
    rw [mem_no_gapStackelbergUnitOneSided] at hG
    rw [mem_no_gapStackelbergThreshUnitOneSided]
    exact ⟨⟨by simpa using hG.1.1, hG.1.2, zero_lt_one⟩, hG.2⟩

/-- **APX-hardness (thresholded Stackelberg gap)**: distinguishing `(G, V)` with
`V_Stack^∘(G) ≥ V` from `V_Stack^∘(G) ≤ (1 - ε_*) V` is `NP`-hard for both tie-breaking modes. -/
theorem gapStackelbergThresh_npHard (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    PromiseProblem.NPHard encRatBayesianGameWithThresh (gapStackelbergThresh mode εstar) :=
  (gapStackelbergThreshUnitOneSided_npHard mode hε0 hε_le).mono
    (fun _ h ↦ mem_yes_gapStackelbergThresh.mpr (mem_yes_gapStackelbergThreshUnitOneSided.mp h).1)
    (fun _ h ↦ mem_no_gapStackelbergThresh.mpr (mem_no_gapStackelbergThreshUnitOneSided.mp h).1)

/-- **Existential APX-hardness statement** (Mansour–Mohri–Schneider–Sivan, COLT 2022, Theorem 14):
there exists a universal rational constant `ε ∈ (0, 1)` such that for both optimistic and
pessimistic tie-breaking, distinguishing `V_Stack^∘(G) ≤ (1 - ε) V` from `V_Stack^∘(G) ≥ V` is
`NP`-hard, even for unit-bounded one-sided games with three follower actions. -/
theorem exists_gapStackelbergThresh_npHard :
    ∃ ε : ℚ, 0 < ε ∧ ε < 1 ∧ ∀ mode : StackelbergTieBreak,
      PromiseProblem.NPHard encRatBayesianGameWithThresh (gapStackelbergThresh mode ε) ∧
        PromiseProblem.NPHard encRatBayesianGameWithThresh
          (gapStackelbergThreshUnitOneSided mode ε) := by
  obtain ⟨ε, hε0, hε_lt⟩ :=
    exists_rat_btwn (div_pos feigeFiveOccGap_pos (by norm_num : (0 : ℝ) < 20))
  have hε_lt_one : (ε : ℝ) < 1 :=
    hε_lt.trans (by linarith [feigeFiveOccGap_lt_one])
  refine ⟨ε, by exact_mod_cast hε0, by exact_mod_cast hε_lt_one, fun mode ↦
    ⟨gapStackelbergThresh_npHard mode hε0 hε_lt.le,
      gapStackelbergThreshUnitOneSided_npHard mode hε0 hε_lt.le⟩⟩

/-- Unless `P = NP`, no deterministic polynomial-time algorithm solves
`gapStackelbergUnitOneSided mode ε_*`. -/
theorem gapStackelbergUnitOneSided_notMem_PromiseP (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20)
    {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    gapStackelbergUnitOneSided mode εstar ∉ PromiseP encRatBayesianGame :=
  (gapStackelbergUnitOneSided_npHard mode hε0 hε_le).notMem_PromiseP hPNP

/-- **Conditional multiplicative inapproximability (lower estimate)**: unless `P = NP`, no
polynomial-time algorithm outputs a rational estimate `Vhat(G)` satisfying
`(1 - ε') V_Stack^∘(G) ≤ Vhat(G) ≤ V_Stack^∘(G)` on all unit-bounded, one-sided,
three-follower-action rational Bayesian games for `0 < ε' < ε_* ≤ ε₀ / 20`. -/
theorem no_polyTime_mul_approx_lower (mode : StackelbergTieBreak) {εstar ε' : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20)
    (hε'0 : 0 < ε') (hε'lt : ε' < εstar)
    {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ¬ ∃ Vhat : RatBayesianGame → ℚ,
        ComputableInPolyTime Vhat encRatBayesianGame encRat ∧
        ∀ G : RatBayesianGame,
          G.IsUnitBounded → G.HasOneSidedFollowerTypes → G.HasThreeFollowerActions →
            (1 - ε') * G.stackelbergValue mode ≤ (Vhat G : ℝ) ∧
              (Vhat G : ℝ) ≤ G.stackelbergValue mode := by
  rintro ⟨Vhat, hVhat_poly, hVhat_approx⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : 1 - εstar < 1 - ε')
  have hmem : gapStackelbergUnitOneSided mode εstar ∈ PromiseP encRatBayesianGame := by
    rw [mem_PromiseP_iff]
    refine ⟨fun G ↦ decide (q ≤ Vhat G),
      ComputableInPolyTime.rat_le' (ComputableInPolyTime.const q) hVhat_poly, ?_⟩
    constructor
    · intro G hG
      rw [mem_yes_gapStackelbergUnitOneSided] at hG
      obtain ⟨hval, hunit, h1s, h3a⟩ := hG
      have happrox := (hVhat_approx G hunit h1s h3a).1
      have hq_le : (q : ℝ) ≤ (Vhat G : ℝ) := by
        have hpos1 : 0 ≤ 1 - ε' := by
          have : εstar < 1 := hε_le.trans_lt (by linarith [feigeFiveOccGap_lt_one])
          linarith
        nlinarith
      exact decide_eq_true (by exact_mod_cast hq_le)
    · intro G hG
      rw [mem_no_gapStackelbergUnitOneSided] at hG
      obtain ⟨⟨hval, _⟩, hunit, h1s, h3a⟩ := hG
      have happrox := (hVhat_approx G hunit h1s h3a).2
      have hlt : (Vhat G : ℝ) < (q : ℝ) := by linarith
      exact decide_eq_false (not_le_of_gt (by exact_mod_cast hlt : Vhat G < q))
  exact gapStackelbergUnitOneSided_notMem_PromiseP mode hε0 hε_le hPNP hmem

/-- **Conditional multiplicative inapproximability (upper estimate)**: unless `P = NP`, no
polynomial-time algorithm outputs a rational estimate `Vhat(G)` satisfying
`V_Stack^∘(G) ≤ Vhat(G) ≤ (1 - ε')⁻¹ V_Stack^∘(G)` on all unit-bounded, one-sided,
three-follower-action rational Bayesian games for `0 < ε' < ε_* ≤ ε₀ / 20`. -/
theorem no_polyTime_mul_approx_upper (mode : StackelbergTieBreak) {εstar ε' : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20)
    (hε'0 : 0 < ε') (hε'lt : ε' < εstar)
    {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ¬ ∃ Vhat : RatBayesianGame → ℚ,
        ComputableInPolyTime Vhat encRatBayesianGame encRat ∧
        ∀ G : RatBayesianGame,
          G.IsUnitBounded → G.HasOneSidedFollowerTypes → G.HasThreeFollowerActions →
            G.stackelbergValue mode ≤ (Vhat G : ℝ) ∧
              (Vhat G : ℝ) ≤ (1 - ε')⁻¹ * G.stackelbergValue mode := by
  rintro ⟨Vhat, hVhat_poly, hVhat_approx⟩
  have hε_lt1 : εstar < 1 := hε_le.trans_lt (by linarith [feigeFiveOccGap_lt_one])
  have h1mε'_pos : 0 < 1 - ε' := by linarith
  have hmem : gapStackelbergUnitOneSided mode εstar ∈ PromiseP encRatBayesianGame := by
    rw [mem_PromiseP_iff]
    refine ⟨fun G ↦ decide ((1 : ℚ) ≤ Vhat G),
      ComputableInPolyTime.rat_le' (ComputableInPolyTime.const 1) hVhat_poly, ?_⟩
    constructor
    · intro G hG
      rw [mem_yes_gapStackelbergUnitOneSided] at hG
      obtain ⟨hval, hunit, h1s, h3a⟩ := hG
      have happrox := (hVhat_approx G hunit h1s h3a).1
      have h1_le : ((1 : ℚ) : ℝ) ≤ (Vhat G : ℝ) := by norm_num; linarith
      exact decide_eq_true (by exact_mod_cast h1_le)
    · intro G hG
      rw [mem_no_gapStackelbergUnitOneSided] at hG
      obtain ⟨⟨hval, _⟩, hunit, h1s, h3a⟩ := hG
      have happrox := (hVhat_approx G hunit h1s h3a).2
      have hmul_lt : (1 - ε')⁻¹ * G.stackelbergValue mode < 1 := by
        calc
          (1 - ε')⁻¹ * G.stackelbergValue mode
            ≤ (1 - ε')⁻¹ * (1 - εstar) :=
              mul_le_mul_of_nonneg_left hval (inv_nonneg.mpr h1mε'_pos.le)
          _ < (1 - ε')⁻¹ * (1 - ε') :=
              mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h1mε'_pos)
          _ = 1 := inv_mul_cancel₀ h1mε'_pos.ne'
      have hlt : (Vhat G : ℝ) < ((1 : ℚ) : ℝ) := by norm_num; linarith
      exact decide_eq_false (not_le_of_gt (by exact_mod_cast hlt : Vhat G < 1))
  exact gapStackelbergUnitOneSided_notMem_PromiseP mode hε0 hε_le hPNP hmem

private def witnessFiveOccCNF : CNF ℕ :=
  [ [(0, true), (1, true), (2, true)], [(0, true), (1, true), (3, true)],
    [(0, true), (2, true), (4, true)], [(0, true), (3, true), (5, true)],
    [(0, true), (4, true), (5, true)], [(1, true), (2, true), (5, true)],
    [(1, true), (3, true), (4, true)], [(1, true), (4, true), (5, true)],
    [(2, true), (3, true), (4, true)], [(2, true), (3, true), (5, true)] ]

private theorem witnessFiveOccCNF_isE3SAT5 : IsExactThreeSATFiveOcc witnessFiveOccCNF := by
  decide

private theorem witnessFiveOccCNF_satisfiable : witnessFiveOccCNF.Satisfiable :=
  ⟨fun _ ↦ true, by decide⟩

private theorem witnessFiveOccCNF_length_pos : 0 < witnessFiveOccCNF.length := by decide

/-- **Non-vacuity**: for every `0 < ε_* ≤ ε₀ / 20` and both tie-breaking modes, both the
yes-instance set and the no-instance set of `gapStackelbergUnitOneSided mode ε_*` (and hence of
`gapStackelberg mode ε_*`) are nonempty. -/
theorem gapStackelberg_nonempty_yes_no (mode : StackelbergTieBreak) {εstar : ℝ}
    (hε0 : 0 < εstar) (hε_le : εstar ≤ feigeFiveOccGap / 20) :
    (gapStackelbergUnitOneSided mode εstar).yes.Nonempty ∧
      (gapStackelbergUnitOneSided mode εstar).no.Nonempty := by
  refine ⟨⟨reductionGame stackelbergReductionDelta witnessFiveOccCNF, ?_⟩, ⟨trivialZeroGame, ?_⟩⟩
  · rw [mem_yes_gapStackelbergUnitOneSided]
    have hcomp := reductionGame_completeness stackelbergReductionDelta_pos
      stackelbergReductionDelta_lt_one.le witnessFiveOccCNF_satisfiable
      witnessFiveOccCNF_isE3SAT5 witnessFiveOccCNF_length_pos
    refine ⟨?_,
      reductionGame_isUnitBounded stackelbergReductionDelta_pos.le
        stackelbergReductionDelta_lt_one.le witnessFiveOccCNF,
      reductionGame_hasOneSidedFollowerTypes stackelbergReductionDelta witnessFiveOccCNF,
      reductionGame_hasThreeFollowerActions stackelbergReductionDelta witnessFiveOccCNF⟩
    cases mode <;> simp [hcomp]
  · rw [mem_no_gapStackelbergUnitOneSided]
    have hε_lt1 : εstar < 1 := hε_le.trans_lt (by linarith [feigeFiveOccGap_lt_one])
    refine ⟨⟨?_, hε0⟩, trivialZeroGame_isUnitBounded,
      trivialZeroGame_hasOneSidedFollowerTypes, trivialZeroGame_hasThreeFollowerActions⟩
    rw [trivialZeroGame_stackelbergValue]
    linarith

/-- **Boundary sharpness (`ε ≤ 0`)**: when `ε ≤ 0`, the no-instance set of
`gapStackelberg mode ε` is empty, so `gapStackelberg mode ε ∈ PromiseP` and `NP`-hardness fails
unless `P = NP`. -/
theorem gapStackelberg_not_npHard_of_le_zero (mode : StackelbergTieBreak) {ε : ℝ} (hε : ε ≤ 0)
    {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ¬ PromiseProblem.NPHard encRatBayesianGame (gapStackelberg mode ε) := by
  have hmem : gapStackelberg mode ε ∈ PromiseP encRatBayesianGame := by
    rw [mem_PromiseP_iff]
    refine ⟨fun _ ↦ true, ComputableInPolyTime.const true, fun _ _ ↦ rfl, fun G hG ↦ ?_⟩
    rw [mem_no_gapStackelberg] at hG
    linarith
  exact fun hnp ↦ hnp.notMem_PromiseP hPNP hmem

/-- **Boundary sharpness (`ε > 1`)**: when `1 < ε`, every unit-bounded game has Stackelberg value
at least `0 > 1 - ε`, so the no-instance set of `gapStackelbergUnitOneSided mode ε` is empty and
`NP`-hardness fails unless `P = NP`. -/
theorem gapStackelbergUnitOneSided_not_npHard_of_one_lt (mode : StackelbergTieBreak) {ε : ℝ}
    (hε : 1 < ε) {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc) :
    ¬ PromiseProblem.NPHard encRatBayesianGame (gapStackelbergUnitOneSided mode ε) := by
  have hmem : gapStackelbergUnitOneSided mode ε ∈ PromiseP encRatBayesianGame := by
    rw [mem_PromiseP_iff]
    refine ⟨fun _ ↦ true, ComputableInPolyTime.const true, fun _ _ ↦ rfl, fun G hG ↦ ?_⟩
    rw [mem_no_gapStackelbergUnitOneSided] at hG
    have h0 := (RatBayesianGame.stackelbergValue_mem_Icc_of_isUnitBounded hG.2.1 mode).1
    linarith [hG.1.1]
  exact fun hnp ↦ hnp.notMem_PromiseP hPNP hmem

end HardnessAndSharpness

end PaperLib.GameTheory
