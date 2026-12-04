module

public import PaperLib.Probability.Combinatorics.BollobasWormaldShortCyclesCore1
public import PaperLib.Probability.Combinatorics.BollobasWormaldShortCyclesCore2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases

public section

namespace PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles

open scoped BigOperators

/-!
# Short Cycles in the Configuration Model and Poisson Approximation

This module formalizes the configuration model on `d * n` half-edges partitioned into `n` cells
of size `d`, the counts `C_k` of `k`-cycles (`k = 1` loops, `k = 2` parallel double edges,
`k ≥ 3` simple `k`-cycles), and the Poisson parameters `λ_k = (d - 1)^k / (2k)`.

The definitions and prerequisite results are re-exported from
`BollobasWormaldShortCyclesCore1` and `BollobasWormaldShortCyclesCore2`.

Main results:
1. `tendsto_joint_factorial_moments`: joint factorial moment convergence
   `E[∏_{k=1}^g (C_k)_{r_k}] → ∏_{k=1}^g λ_k^{r_k}` as `n → ∞` with `d * n` even.
2. `tendsto_joint_poisson_of_factorial_moments` and `tendsto_short_cycles_joint_poisson`:
   multivariate Brun's sieve / Bonferroni inclusion-exclusion yielding joint Poisson convergence
   `P(C_1 = c_1, …, C_g = c_g) → ∏_{k=1}^g exp(-λ_k) λ_k^{c_k} / c_k!`.
3. `tendsto_prob_isSimple` and `tendsto_condProb_short_cycles_given_simple`:
   simplicity probability convergence `P(C_1 = 0, C_2 = 0) → exp(-(d^2 - 1) / 4)` and
   joint Poisson convergence of `(C_3, …, C_g)` conditioned on simplicity.
-/

/-! ### Conditional Joint Poisson Limit Given Simplicity -/

/-- Conditioned on simplicity (`C_1 = C_2 = 0`), the short cycle counts `(C_3, …, C_{m+2})`
converge jointly to independent `Poisson(λ_k)` random variables. -/
theorem tendsto_condProb_short_cycles_given_simple (d m : ℕ) (hd : 1 ≤ d) (c : Fin m → ℕ) :
    Filter.Tendsto
      (fun n => configCondProb d n
        (fun M => ∀ i : Fin m, cycleCount d n (i.1 + 3) (by omega) M = c i)
        (fun M => isSimple M))
      (evenProdFilter d)
      (nhds (∏ i : Fin m,
        Real.exp (-poissonParam d (i.1 + 3)) * poissonParam d (i.1 + 3) ^ c i /
          ((c i).factorial : ℝ))) := by
  have hsimple_iff : ∀ (n : ℕ) (M : Configuration d n),
      isSimple M ↔
        cycleCount d n 1 (by omega) M = 0 ∧ cycleCount d n 2 (by omega) M = 0 := by
    intro n M
    simp only [isSimple, cycleCount, PotentialCycle, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨hloop, hpar⟩
      constructor
      · intro S hS
        have h0 := hS (S.edge (by omega) 0)
          (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk] at h0
        have h1 : cycNext (by omega : 1 ≤ 1) 0 = 0 := Fin.ext (by omega)
        rw [h1] at h0
        exact hloop (S.verts 0) (S.outPort 0) (congrArg Prod.fst h0)
      · intro S hS
        have h0 := hS (S.edge (by omega) 0)
          (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        have h1 := hS (S.edge (by omega) 1)
          (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
        simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk] at h0 h1
        have hn0 : cycNext (by omega : 1 ≤ 2) 0 = 1 := by
          ext; simp [cycNext]
        have hn1 : cycNext (by omega : 1 ≤ 2) 1 = 0 := by
          ext; simp [cycNext]
        rw [hn0] at h0
        rw [hn1] at h1
        have h1' : M (S.verts 0, S.inPort 0) = (S.verts 1, S.outPort 1) := by
          rw [← h1, M.involution]
        have hfst : (M (S.verts 0, S.inPort 0)).1 = (M (S.verts 0, S.outPort 0)).1 := by
          rw [h1', h0]
        exact S.port_ne 0 (hpar (S.verts 0) (S.inPort 0) (S.outPort 0) hfst)
    · rintro ⟨h1, h2⟩
      have hloop : ∀ (v : Fin n) (i : Fin d), (M (v, i)).1 ≠ v := by
        intro v i hEq
        let j : Fin d := (M (v, i)).2
        have hM : M (v, i) = (v, j) := Prod.ext hEq rfl
        have hne : j ≠ i := by
          intro hji
          apply M.no_fixed (v, i)
          rw [hM, hji]
        let S : CycleSpec d n 1 :=
          { verts := fun _ => v
            verts_inj := fun _ _ _ => Fin.ext (by omega)
            inPort := fun _ => j
            outPort := fun _ => i
            port_ne := fun _ => hne }
        apply h1 S
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
        simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk]
        exact hM
      refine ⟨hloop, ?_⟩
      intro u i₁ i₂ hEq
      by_contra hne
      let v : Fin n := (M (u, i₁)).1
      let j₁ : Fin d := (M (u, i₁)).2
      let j₂ : Fin d := (M (u, i₂)).2
      have hM1 : M (u, i₁) = (v, j₁) := Prod.ext rfl rfl
      have hM2 : M (u, i₂) = (v, j₂) := Prod.ext hEq.symm rfl
      have huv : u ≠ v := (hloop u i₁).symm
      have hjne : j₁ ≠ j₂ := by
        intro hj
        have hMeq : M (u, i₁) = M (u, i₂) := by rw [hM1, hM2, hj]
        have heq' : (u, i₁) = (u, i₂) := by
          rw [← M.involution (u, i₁), hMeq, M.involution]
        exact hne (congrArg Prod.snd heq')
      let S : CycleSpec d n 2 :=
        { verts := fun t => if t.1 = 0 then u else v
          verts_inj := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all
          inPort := fun t => if t.1 = 0 then i₂ else j₁
          outPort := fun t => if t.1 = 0 then i₁ else j₂
          port_ne := by
            intro t
            fin_cases t
            · exact Ne.symm hne
            · exact hjne }
      apply h2 S
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
      simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk]
      fin_cases t
      · have hn0 : cycNext (by omega : 1 ≤ 2) 0 = 1 := by ext; simp [cycNext]
        simp only [Fin.zero_eta, hn0, S, ↓reduceIte, Fin.val_one, one_ne_zero]
        exact hM1
      · have hn1 : cycNext (by omega : 1 ≤ 2) 1 = 0 := by ext; simp [cycNext]
        simp only [Fin.mk_one, hn1, S, one_ne_zero, ↓reduceIte, Fin.val_zero]
        rw [← hM2, M.involution]
  let c' : Fin (m + 2) → ℕ := fun i =>
    if h : i.1 < 2 then 0 else c ⟨i.1 - 2, by omega⟩
  have hprob_eq : ∀ n,
      configProb d n (fun M =>
        (∀ i : Fin m, cycleCount d n (i.1 + 3) (by omega) M = c i) ∧ isSimple M) =
      configProb d n (fun M => ∀ i : Fin (m + 2),
        cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = c' i) := by
    intro n
    simp only [configProb, finiteProb]
    congr 3
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsimple_iff]
    constructor
    · rintro ⟨h1, h2a, h2b⟩ i
      by_cases hi : i.1 < 2
      · simp only [c', hi, ↓reduceDIte]
        have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hi01 with h0 | h1'
        · simp only [h0]
          exact h2a
        · simp only [h1']
          exact h2b
      · simp only [c', hi, ↓reduceDIte]
        have h_eq : i.1 + 1 = (i.1 - 2) + 3 := by omega
        simp only [h_eq]
        exact h1 ⟨i.1 - 2, by omega⟩
    · intro h
      refine ⟨fun i => ?_, ?_, ?_⟩
      · simpa only [c', show ¬ (i.1 + 2 < 2) by omega, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta] using h ⟨i.1 + 2, by omega⟩
      · simpa only [c', show (0 : ℕ) < 2 by omega, ↓reduceDIte] using h ⟨0, by omega⟩
      · simpa only [c', show (1 : ℕ) < 2 by omega, ↓reduceDIte] using h ⟨1, by omega⟩
  have hprod_eq :
      (∏ i : Fin (m + 2),
        Real.exp (-poissonParam d (i.1 + 1)) * poissonParam d (i.1 + 1) ^ c' i /
          ((c' i).factorial : ℝ)) =
      Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)) *
        (∏ i : Fin m,
          Real.exp (-poissonParam d (i.1 + 3)) * poissonParam d (i.1 + 3) ^ c i /
            ((c i).factorial : ℝ)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsub : ∀ k : ℕ, k + 1 + 1 - 2 = k := fun k => by omega
    simp only [Fin.val_zero, Fin.val_succ, c', show (0 : ℕ) < 2 by omega,
      show (1 : ℕ) < 2 by omega, show ∀ i : Fin m, ¬ (i.1 + 1 + 1 < 2) by intro i; omega,
      ↓reduceDIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      hsub, Fin.eta]
    rw [← mul_assoc, ← Real.exp_add, ← neg_add, poissonParam_one_add_two]
  have hnum : Filter.Tendsto
      (fun n => configProb d n (fun M =>
        (∀ i : Fin m, cycleCount d n (i.1 + 3) (by omega) M = c i) ∧ isSimple M))
      (evenProdFilter d)
      (nhds (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)) *
        (∏ i : Fin m,
          Real.exp (-poissonParam d (i.1 + 3)) * poissonParam d (i.1 + 3) ^ c i /
            ((c i).factorial : ℝ)))) := by
    simpa only [← hprob_eq, hprod_eq] using tendsto_short_cycles_joint_poisson d (m + 2) hd c'
  have hdiv := hnum.div (tendsto_prob_isSimple d hd) (Real.exp_ne_zero _)
  simpa only [configCondProb, Pi.div_def, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)] using hdiv

end PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
