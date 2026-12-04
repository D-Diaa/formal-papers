module

public import PaperLib.Computability.Circuit.ReadOnceCoin

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Width Read-Once Branching Program Coin Bounds

This module proves an unconditional Steinberger-style coin-distinguishing bound for general-width
(`w ≥ 2`) read-once branching programs (`PaperLib.BooleanCircuit.readOnceBP_coin_bound` and
`PaperLib.BooleanCircuit.readOnceBP_coin_bound_abs`) under standard Lean axioms via inductive width
reduction: eliminating dummy layers, decomposing each non-dummy transition layer into a convex
combination placing weight at least `1 - q` on non-bijective state maps, and hybridizing modulo
block length `r` to reduce width `w` to width `w - 1`.

## Main results

* `PaperLib.BooleanCircuit.readOnceBP_coin_bound`: for every width `w ≥ 2`, input length `n : ℕ`,
  block parameter `r ≥ 1`, coin bias `ε ∈ [0, 1]`, and width-`w` ROBP-computable function
  `f : (Fin n → Bool) → ℝ`,
  `|biasedExpect ε f - 𝔼 x, f x| ≤ 2 * ε * r ^ (w - 2) + 2 * n * (w - 2) * ((1 + ε) / 2) ^ (r - 1)`.
* `PaperLib.BooleanCircuit.readOnceBP_coin_bound_abs`: two-sided-bias version for `|ε| ≤ 1`.

## References

* J. Steinberger, *The Distinguishability of Product Distributions by Read-Once Branching Programs*,
  Proc. 28th IEEE Conference on Computational Complexity (CCC 2013), pp. 248–254
  (doi:10.1109/CCC.2013.33).
* J. Brody and E. Verbin, *The Coin Problem and Pseudorandomness for Branching Programs*, Proc.
  51st IEEE Symposium on Foundations of Computer Science (FOCS 2010), pp. 30–39
  (doi:10.1109/FOCS.2010.10).
-/

public section

namespace PaperLib.BooleanCircuit

open Cslib Cslib.BitString Cslib.BranchingPrograms Finset PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Backward Layer Evaluation and Width-2 Base Case -/

section BackwardEvaluation

private def evalStep {w : ℕ} (step : Fin w → Bool → Fin w) (p : ℝ)
    (v : Fin w → ℝ) (s : Fin w) : ℝ :=
  p * v (step s false) + (1 - p) * v (step s true)

private def evalLayers {w : ℕ} :
    List ((Fin w → Bool → Fin w) × ℝ) → (Fin w → ℝ) → (Fin w → ℝ)
  | [], v => v
  | (step, p) :: rest, v => evalStep step p (evalLayers rest v)

private def boolInd {w : ℕ} (b : Fin w → Bool) (s : Fin w) : ℝ :=
  if b s then 1 else 0

private lemma evalLayers_append {w : ℕ}
    (L₁ L₂ : List ((Fin w → Bool → Fin w) × ℝ)) (v : Fin w → ℝ) :
    evalLayers (L₁ ++ L₂) v = evalLayers L₁ (evalLayers L₂ v) := by
  induction L₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨step, p⟩
    simp only [List.cons_append, evalLayers, ih]

private lemma evalLayers_add {w : ℕ} (L : List ((Fin w → Bool → Fin w) × ℝ))
    (u v : Fin w → ℝ) (s : Fin w) :
    evalLayers L (fun t ↦ u t + v t) s = evalLayers L u s + evalLayers L v s := by
  induction L generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨step, p⟩
    simp only [evalLayers, evalStep, ih]
    ring

private lemma evalLayers_const_mul {w : ℕ} (L : List ((Fin w → Bool → Fin w) × ℝ))
    (c : ℝ) (u : Fin w → ℝ) (s : Fin w) :
    evalLayers L (fun t ↦ c * u t) s = c * evalLayers L u s := by
  induction L generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨step, p⟩
    simp only [evalLayers, evalStep, ih]
    ring

private lemma evalLayers_bounds {w : ℕ} (L : List ((Fin w → Bool → Fin w) × ℝ))
    (hL : ∀ x ∈ L, 0 ≤ x.2 ∧ x.2 ≤ 1) {v : Fin w → ℝ} (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1)
    (s : Fin w) :
    0 ≤ evalLayers L v s ∧ evalLayers L v s ≤ 1 := by
  induction L generalizing s with
  | nil => exact hv s
  | cons hd tl ih =>
    rcases hd with ⟨step, p⟩
    have hp : 0 ≤ p ∧ p ≤ 1 := hL (step, p) (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    have h0 := htl (step s false)
    have h1 := htl (step s true)
    simp only [evalLayers, evalStep]
    constructor <;> nlinarith

private lemma abs_evalLayers_sub_le {w : ℕ} (L : List ((Fin w → Bool → Fin w) × ℝ))
    (hL : ∀ x ∈ L, 0 ≤ x.2 ∧ x.2 ≤ 1) {u v : Fin w → ℝ} {B : ℝ}
    (hB : ∀ s, |u s - v s| ≤ B) (s : Fin w) :
    |evalLayers L u s - evalLayers L v s| ≤ B := by
  induction L generalizing s with
  | nil => exact hB s
  | cons hd tl ih =>
    rcases hd with ⟨step, p⟩
    have hp : 0 ≤ p ∧ p ≤ 1 := hL (step, p) (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
    simp only [evalLayers, evalStep]
    have hrew : p * evalLayers tl u (step s false) + (1 - p) * evalLayers tl u (step s true) -
        (p * evalLayers tl v (step s false) + (1 - p) * evalLayers tl v (step s true)) =
        p * (evalLayers tl u (step s false) - evalLayers tl v (step s false)) +
        (1 - p) * (evalLayers tl u (step s true) - evalLayers tl v (step s true)) := by ring
    rw [hrew]
    calc |p * (evalLayers tl u (step s false) - evalLayers tl v (step s false)) +
            (1 - p) * (evalLayers tl u (step s true) - evalLayers tl v (step s true))|
        ≤ |p * (evalLayers tl u (step s false) - evalLayers tl v (step s false))| +
            |(1 - p) * (evalLayers tl u (step s true) - evalLayers tl v (step s true))| :=
          abs_add_le _ _
      _ = p * |evalLayers tl u (step s false) - evalLayers tl v (step s false)| +
            (1 - p) * |evalLayers tl u (step s true) - evalLayers tl v (step s true)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]
      _ ≤ p * B + (1 - p) * B := by
          gcongr
          · exact hp.1
          · exact htl (step s false)
          · linarith
          · exact htl (step s true)
      _ = B := by ring

private lemma abs_evalLayers_append_tail_le {w : ℕ}
    (A B fin : List ((Fin w → Bool → Fin w) × ℝ))
    (hfin : ∀ x ∈ fin, 0 ≤ x.2 ∧ x.2 ≤ 1) {C : ℝ} (s₀ : Fin w)
    (hAB : ∀ b : Fin w → Bool,
      |evalLayers A (boolInd b) s₀ - evalLayers B (boolInd b) s₀| ≤ C)
    (b : Fin w → Bool) :
    |evalLayers (A ++ fin) (boolInd b) s₀ - evalLayers (B ++ fin) (boolInd b) s₀| ≤ C := by
  induction fin using List.reverseRecOn generalizing b with
  | nil => simpa using hAB b
  | append_singleton init x ih =>
    rcases x with ⟨step, q⟩
    have hq : 0 ≤ q ∧ q ≤ 1 := hfin (step, q) (by simp)
    have hinit : ∀ y ∈ init, 0 ≤ y.2 ∧ y.2 ≤ 1 := fun y hy ↦ hfin y (by simp [hy])
    have hstep_eq : evalLayers [(step, q)] (boolInd b) =
        fun t ↦ q * boolInd (fun u ↦ b (step u false)) t +
          (1 - q) * boolInd (fun u ↦ b (step u true)) t :=
      funext fun t ↦ rfl
    have hA : evalLayers (A ++ (init ++ [(step, q)])) (boolInd b) s₀ =
        q * evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ +
          (1 - q) * evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ := by
      rw [← List.append_assoc, evalLayers_append, hstep_eq, evalLayers_add,
        evalLayers_const_mul, evalLayers_const_mul]
    have hB : evalLayers (B ++ (init ++ [(step, q)])) (boolInd b) s₀ =
        q * evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀ +
          (1 - q) * evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀ := by
      rw [← List.append_assoc, evalLayers_append, hstep_eq, evalLayers_add,
        evalLayers_const_mul, evalLayers_const_mul]
    rw [hA, hB]
    have hrew : q * evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ +
          (1 - q) * evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ -
        (q * evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀ +
          (1 - q) * evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀) =
        q * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ -
          evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀) +
        (1 - q) * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ -
          evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀) := by ring
    rw [hrew]
    calc |q * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀) +
          (1 - q) * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀)|
        ≤ |q * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀)| +
          |(1 - q) * (evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀)| := abs_add_le _ _
      _ = q * |evalLayers (A ++ init) (boolInd (fun u ↦ b (step u false))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u false))) s₀| +
          (1 - q) * |evalLayers (A ++ init) (boolInd (fun u ↦ b (step u true))) s₀ -
            evalLayers (B ++ init) (boolInd (fun u ↦ b (step u true))) s₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2)]
      _ ≤ q * C + (1 - q) * C := by
          gcongr
          · exact hq.1
          · exact ih hinit _
          · linarith
          · exact ih hinit _
      _ = C := by ring

private lemma biasedExpect_comp_perm {n : ℕ} (ε : ℝ) (π : Equiv.Perm (Fin n))
    (g : (Fin n → Bool) → ℝ) :
    biasedExpect ε (fun x ↦ g (x ∘ π)) = biasedExpect ε g := by
  rw [biasedExpect_eq_sum, biasedExpect_eq_sum]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x ↦ x ∘ π, fun y ↦ y ∘ π.symm,
      fun x ↦ funext fun i ↦ by simp, fun y ↦ funext fun i ↦ by simp⟩
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hw : biasedCoinWeight ε (e x) = biasedCoinWeight ε x := by
    rw [biasedCoinWeight_eq_prod, biasedCoinWeight_eq_prod]
    exact Equiv.prod_comp π (fun i ↦ (1 + ε * signVal (x i)) / 2)
  rw [hw]
  rfl

private lemma biasedExpect_succ {n : ℕ} (ε : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    biasedExpect ε g =
      ((1 + ε) / 2) * biasedExpect ε (fun y : Fin n → Bool ↦ g (Fin.cons false y)) +
        ((1 - ε) / 2) * biasedExpect ε (fun y : Fin n → Bool ↦ g (Fin.cons true y)) := by
  rw [biasedExpect_eq_sum, biasedExpect_eq_sum, biasedExpect_eq_sum]
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun y _ ↦ ?_
    have hw : biasedCoinWeight ε (e (false, y)) = ((1 + ε) / 2) * biasedCoinWeight ε y := by
      rw [biasedCoinWeight_eq_prod, biasedCoinWeight_eq_prod, Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, signVal_false, mul_one]
    rw [hw, mul_assoc]
    rfl
  · refine sum_congr rfl fun y _ ↦ ?_
    have hw : biasedCoinWeight ε (e (true, y)) = ((1 - ε) / 2) * biasedCoinWeight ε y := by
      rw [biasedCoinWeight_eq_prod, biasedCoinWeight_eq_prod, Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, signVal_true]
      ring
    rw [hw, mul_assoc]
    rfl

private lemma biasedExpect_finalState_eq_evalLayers {n w : ℕ} (ε : ℝ)
    (P : ReadOnceProgram n (Fin w) Bool) (v : Fin w → ℝ) :
    biasedExpect ε (fun x ↦ v (P.finalState x)) =
      evalLayers ((List.ofFn P.step).map (·, (1 + ε) / 2)) v P.start := by
  induction n with
  | zero =>
    have hconst : (fun x : Fin 0 → Bool ↦ v (P.finalState x)) = fun _ ↦ v P.start :=
      funext fun _ ↦ rfl
    rw [hconst, biasedExpect_const]
    rfl
  | succ m ih =>
    rw [biasedExpect_succ, List.ofFn_succ, List.map_cons, evalLayers, evalStep]
    have hbranch : ∀ b : Bool,
        biasedExpect ε (fun y : Fin m → Bool ↦ v (P.finalState (Fin.cons b y))) =
          evalLayers ((List.ofFn (fun i : Fin m ↦ P.step i.succ)).map (·, (1 + ε) / 2))
            v (P.step 0 P.start b) := fun b ↦ by
      let P' : ReadOnceProgram m (Fin w) Bool :=
        ⟨P.step 0 P.start b, fun i ↦ P.step i.succ, P.accept⟩
      have hstate : ∀ y : Fin m → Bool, P.finalState (Fin.cons b y) = P'.finalState y := fun y ↦ by
        simp [ReadOnceProgram.finalState, P', Fin.foldl_succ]
      simpa only [hstate] using ih P'
    rw [hbranch false, hbranch true]
    have h1m : 1 - (1 + ε) / 2 = (1 - ε) / 2 := by ring
    rw [h1m]

private lemma evalLayers_width_two_diff_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (L : List (Fin 2 → Bool → Fin 2)) (b : Fin 2 → Bool) (s : Fin 2) :
    |evalLayers (L.map (·, (1 + ε) / 2)) (boolInd b) s -
      evalLayers (L.map (·, (1 / 2 : ℝ))) (boolInd b) s| ≤ ε := by
  let P : ReadOnceProgram L.length (Fin 2) Bool := ⟨s, fun i ↦ L[i], b⟩
  have hofFn : List.ofFn P.step = L := List.ofFn_getElem
  have hcomp : ComputableByReadOnceBP 2 (fun x : Fin L.length → Bool ↦ signVal (P.eval x)) :=
    ⟨Equiv.refl _, P, fun _ ↦ rfl⟩
  have hcoin := readOnceBP_coin_bound_two (abs_le.mpr ⟨by linarith, hε1⟩) hcomp
  rw [abs_of_nonneg hε0, ← biasedExpect_zero] at hcoin
  have hsign : ∀ δ : ℝ,
      biasedExpect δ (fun x : Fin L.length → Bool ↦ signVal (P.eval x)) =
        1 - 2 * evalLayers (L.map (·, (1 + δ) / 2)) (boolInd b) s := fun δ ↦ by
    have hpt : ∀ x : Fin L.length → Bool,
        signVal (P.eval x) = 1 - 2 * boolInd b (P.finalState x) := fun x ↦ by
      change signVal (b (P.finalState x)) = 1 - 2 * boolInd b (P.finalState x)
      rw [boolInd]
      cases b (P.finalState x) <;> norm_num [signVal]
    rw [biasedExpect_congr hpt, biasedExpect_sub, biasedExpect_const, biasedExpect_mul_left,
      biasedExpect_finalState_eq_evalLayers, hofFn]
  have h0eq : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  rw [hsign ε, hsign 0, h0eq] at hcoin
  have hdiff : 1 - 2 * evalLayers (L.map (·, (1 + ε) / 2)) (boolInd b) s -
      (1 - 2 * evalLayers (L.map (·, (1 / 2 : ℝ))) (boolInd b) s) =
      (-2) * (evalLayers (L.map (·, (1 + ε) / 2)) (boolInd b) s -
        evalLayers (L.map (·, (1 / 2 : ℝ))) (boolInd b) s) := by ring
  rw [hdiff, abs_mul] at hcoin
  norm_num at hcoin
  linarith

end BackwardEvaluation

/-! ### Dummy-Layer Elimination and Non-Bijective Layer Decomposition -/

section LayerDecomposition

private def stripDummy {w : ℕ} :
    List (Fin w → Bool → Fin w) → (Fin w → Fin w) × List (Fin w → Bool → Fin w)
  | [] => (id, [])
  | step :: rest =>
    let res := stripDummy rest
    let step' : Fin w → Bool → Fin w := fun s b ↦ res.1 (step s b)
    if ∀ s : Fin w, step' s false = step' s true then
      (fun s ↦ step' s false, res.2)
    else
      (id, step' :: res.2)

private lemma stripDummy_eval {w : ℕ} (L : List (Fin w → Bool → Fin w)) (p : ℝ)
    (v : Fin w → ℝ) (s : Fin w) :
    evalLayers (L.map (·, p)) v s =
      evalLayers ((stripDummy L).2.map (·, p)) v ((stripDummy L).1 s) := by
  induction L generalizing s with
  | nil => rfl
  | cons step rest ih =>
    simp only [stripDummy]
    split_ifs with hdum
    · simp only [List.map_cons, evalLayers, evalStep, ih, hdum s]
      ring
    · simp only [List.map_cons, evalLayers, evalStep, ih, id_eq]

private lemma stripDummy_length_le {w : ℕ} (L : List (Fin w → Bool → Fin w)) :
    (stripDummy L).2.length ≤ L.length := by
  induction L with
  | nil => simp [stripDummy]
  | cons step rest ih =>
    simp only [stripDummy]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

private lemma stripDummy_nondummy {w : ℕ} (L : List (Fin w → Bool → Fin w)) :
    ∀ step ∈ (stripDummy L).2, ∃ s : Fin w, step s false ≠ step s true := by
  induction L with
  | nil => simp [stripDummy]
  | cons step rest ih =>
    simp only [stripDummy]
    split_ifs with hdum
    · exact ih
    · intro st hst
      rcases List.mem_cons.mp hst with rfl | hmem
      · push Not at hdum
        exact hdum
      · exact ih st hmem

private noncomputable def bijWeight {w : ℕ} (d : List (ℝ × (Fin w → Fin w))) : ℝ :=
  (d.map fun p ↦ if Function.Bijective p.2 then p.1 else 0).sum

private lemma bijective_comp_iff_fin {w : ℕ} (f g : Fin w → Fin w) :
    Function.Bijective (g ∘ f) ↔ Function.Bijective f ∧ Function.Bijective g := by
  constructor
  · intro h
    have hf : Function.Bijective f := Finite.injective_iff_bijective.mp h.1.of_comp
    have hg : Function.Bijective g := Finite.surjective_iff_bijective.mp h.2.of_comp
    exact ⟨hf, hg⟩
  · rintro ⟨hf, hg⟩
    exact hg.comp hf

private lemma single_layer_decomp {w : ℕ} {step : Fin w → Bool → Fin w}
    (hnd : ∃ s₀ : Fin w, step s₀ false ≠ step s₀ true) {q : ℝ} (hq_lo : 1 / 2 ≤ q) (hq_hi : q ≤ 1) :
    ∃ d : List (ℝ × (Fin w → Fin w)),
      (∀ p ∈ d, 0 ≤ p.1) ∧
      (d.map Prod.fst).sum = 1 ∧
      (∀ u s, evalStep step q u s = (d.map fun p ↦ p.1 * u (p.2 s)).sum) ∧
      bijWeight d ≤ q := by
  classical
  let A : Fin w → Fin w := fun s ↦ step s false
  let B : Fin w → Fin w := fun s ↦ step s true
  by_cases hA : Function.Bijective A
  · by_cases hB : Function.Bijective B
    · obtain ⟨s₀, hs₀⟩ := hnd
      obtain ⟨s₁, hs₁⟩ := hB.2 (A s₀)
      have hne : s₁ ≠ s₀ := fun h ↦ hs₀ (by simpa [A, B, h] using hs₁.symm)
      let F₁ : Fin w → Fin w := Function.update A s₁ (B s₁)
      let F₂ : Fin w → Fin w := Function.update B s₁ (A s₁)
      have hF₁_not_bij : ¬ Function.Bijective F₁ := fun hbij ↦ by
        have h1 : F₁ s₁ = F₁ s₀ := by
          simp only [F₁, Function.update_self, Function.update_of_ne hne.symm, hs₁]
        exact hne (hbij.1 h1)
      refine ⟨[(1 - q, F₁), (1 - q, F₂), (2 * q - 1, A)], ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> (dsimp; linarith)
      · simp; ring
      · intro u s
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalStep]
        by_cases hs : s = s₁
        · subst hs
          simp only [F₁, F₂, Function.update_self]
          change q * u (A s) + (1 - q) * u (B s) = _
          ring
        · simp only [F₁, F₂, Function.update_of_ne hs]
          change q * u (A s) + (1 - q) * u (B s) = _
          ring
      · simp only [bijWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hF₁_not_bij, ↓reduceIte, zero_add, hA]
        split_ifs <;> linarith
    · refine ⟨[(q, A), (1 - q, B)], ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (dsimp; linarith)
      · simp
      · intro u s
        simp [evalStep, A, B]
      · simp only [bijWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hA, hB, ↓reduceIte]
        linarith
  · refine ⟨[(q, A), (1 - q, B)], ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (dsimp; linarith)
    · simp
    · intro u s
      simp [evalStep, A, B]
    · simp only [bijWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hA, ↓reduceIte, zero_add]
      split_ifs <;> linarith

private lemma list_sum_flatMap_mul {α β : Type*} (l₁ : List α) (l₂ : List β)
    (f : α → ℝ) (g : β → ℝ) :
    ((l₁.flatMap fun a ↦ l₂.map fun b ↦ f a * g b).sum) = (l₁.map f).sum * (l₂.map g).sum := by
  induction l₁ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih, add_mul]
    congr 1
    clear ih tl
    induction l₂ with
    | nil => simp
    | cons b tl2 ih2 =>
      simp only [List.map_cons, List.sum_cons, ih2, mul_add]

private lemma list_sum_flatMap_apply {α β : Type*} (l₁ : List α) (l₂ : List β)
    (f : α → ℝ) (g : α → β → ℝ) :
    (l₁.map fun a ↦ f a * (l₂.map fun b ↦ g a b).sum).sum =
      (l₁.flatMap fun a ↦ l₂.map fun b ↦ f a * g a b).sum := by
  induction l₁ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, ih]
    congr 1
    clear ih tl
    induction l₂ with
    | nil => simp
    | cons b tl2 ih2 =>
      simp only [List.map_cons, List.sum_cons, ih2, mul_add]

private lemma gap_layers_decomp {w : ℕ} (gap : List ((Fin w → Bool → Fin w) × ℝ)) {ρ : ℝ}
    (hρ : ρ ≤ 1)
    (hgap : ∀ x ∈ gap, (∃ s : Fin w, x.1 s false ≠ x.1 s true) ∧ 1 / 2 ≤ x.2 ∧ x.2 ≤ ρ) :
    ∃ d : List (ℝ × (Fin w → Fin w)),
      (∀ p ∈ d, 0 ≤ p.1) ∧
      (d.map Prod.fst).sum = 1 ∧
      (∀ u s, evalLayers gap u s = (d.map fun p ↦ p.1 * u (p.2 s)).sum) ∧
      bijWeight d ≤ ρ ^ gap.length := by
  classical
  induction gap with
  | nil =>
    refine ⟨[(1, id)], ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro u s; simp [evalLayers]
    · simp only [bijWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Function.bijective_id, ↓reduceIte, List.length_nil, pow_zero, le_rfl]
  | cons hd tl ih =>
    rcases hd with ⟨step, q⟩
    have hhd : (∃ s : Fin w, step s false ≠ step s true) ∧ 1 / 2 ≤ q ∧ q ≤ ρ :=
      hgap (step, q) (List.mem_cons_self ..)
    obtain ⟨d₁, hd₁_nn, hd₁_sum, hd₁_eval, hd₁_bij⟩ :=
      single_layer_decomp hhd.1 hhd.2.1 (hhd.2.2.trans hρ)
    obtain ⟨d₂, hd₂_nn, hd₂_sum, hd₂_eval, hd₂_bij⟩ :=
      ih fun x hx ↦ hgap x (List.mem_cons_of_mem _ hx)
    let d : List (ℝ × (Fin w → Fin w)) :=
      d₁.flatMap fun p₁ ↦ d₂.map fun p₂ ↦ (p₁.1 * p₂.1, p₂.2 ∘ p₁.2)
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p₁, hp₁, hp₂⟩ := List.mem_flatMap.mp hp
      obtain ⟨p₂, hp₂', rfl⟩ := List.mem_map.mp hp₂
      exact mul_nonneg (hd₁_nn p₁ hp₁) (hd₂_nn p₂ hp₂')
    · have hmap : d.map Prod.fst = d₁.flatMap fun p₁ ↦ d₂.map fun p₂ ↦ p₁.1 * p₂.1 := by
        simp [d, List.map_flatMap, Function.comp_def]
      rw [hmap, list_sum_flatMap_mul, hd₁_sum, hd₂_sum, mul_one]
    · intro u s
      simp only [evalLayers, hd₁_eval, hd₂_eval]
      have hmap : (d.map fun p ↦ p.1 * u (p.2 s)) =
          d₁.flatMap fun p₁ ↦ d₂.map fun p₂ ↦ p₁.1 * (p₂.1 * u (p₂.2 (p₁.2 s))) := by
        simp [d, List.map_flatMap, Function.comp_def, mul_assoc]
      rw [hmap]
      exact list_sum_flatMap_apply d₁ d₂ Prod.fst (fun p₁ p₂ ↦ p₂.1 * u (p₂.2 (p₁.2 s)))
    · have hbij_map : (d.map fun p ↦ if Function.Bijective p.2 then p.1 else 0) =
          d₁.flatMap fun p₁ ↦ d₂.map fun p₂ ↦
            (if Function.Bijective p₁.2 then p₁.1 else 0) *
              (if Function.Bijective p₂.2 then p₂.1 else 0) := by
        simp only [d, List.map_flatMap, List.map_map]
        refine congrArg List.flatten
          (List.map_congr_left fun p₁ _ ↦ List.map_congr_left fun p₂ _ ↦ ?_)
        simp only [Function.comp_apply, bijective_comp_iff_fin]
        by_cases h1 : Function.Bijective p₁.2 <;> by_cases h2 : Function.Bijective p₂.2
        · simp only [h1, h2, and_self, ↓reduceIte]
        · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
        · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
        · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
      rw [bijWeight, hbij_map, list_sum_flatMap_mul]
      change bijWeight d₁ * bijWeight d₂ ≤ ρ ^ (tl.length + 1)
      have hb2_nn : 0 ≤ bijWeight d₂ := List.sum_nonneg fun r hr ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        split_ifs
        · exact hd₂_nn p hp
        · exact le_rfl
      rw [pow_succ']
      exact mul_le_mul (hd₁_bij.trans hhd.2.2) hd₂_bij hb2_nn (by linarith [hhd.2.1, hhd.2.2])

end LayerDecomposition

/-! ### Width Compression and Multi-Gap Induction -/

section WidthReduction

private lemma exists_compress_of_not_bijective {w' : ℕ} (hw' : 1 ≤ w')
    {Φ : Fin (w' + 1) → Fin (w' + 1)} (hΦ : ¬ Function.Bijective Φ) :
    ∃ (enc : Fin (w' + 1) → Fin w') (dec : Fin w' → Fin (w' + 1)),
      ∀ s : Fin (w' + 1), dec (enc (Φ s)) = Φ s := by
  have hnsurj : ¬ Function.Surjective Φ := fun hsurj ↦
    hΦ (Finite.surjective_iff_bijective.mp hsurj)
  unfold Function.Surjective at hnsurj
  push Not at hnsurj
  obtain ⟨miss, hmiss⟩ := hnsurj
  let π : Equiv.Perm (Fin (w' + 1)) := Equiv.swap miss (Fin.last w')
  let enc : Fin (w' + 1) → Fin w' := fun y ↦
    if h : (π y).val < w' then ⟨(π y).val, h⟩ else ⟨0, hw'⟩
  let dec : Fin w' → Fin (w' + 1) := fun q ↦ π.symm q.castSucc
  refine ⟨enc, dec, fun s ↦ ?_⟩
  have hne : π (Φ s) ≠ Fin.last w' := fun heq ↦ by
    have h1 : Φ s = miss := π.injective (by simpa [π] using heq)
    exact hmiss s h1
  have hlt : (π (Φ s)).val < w' := by
    have hle : (π (Φ s)).val ≤ w' := Nat.lt_succ_iff.mp (π (Φ s)).isLt
    have hne_val : (π (Φ s)).val ≠ w' := fun hv ↦ hne (Fin.ext hv)
    omega
  simp only [enc, dec, hlt, ↓reduceDIte]
  have hcast : (⟨(π (Φ s)).val, hlt⟩ : Fin w').castSucc = π (Φ s) := Fin.ext rfl
  rw [hcast, π.symm_apply_apply]

private def evalMixed {w : ℕ}
    (detPre : List ((Fin w → Bool → Fin w) × (Fin w → Fin w)))
    (mid : List ((Fin w → Bool → Fin w) × List ((Fin w → Bool → Fin w) × ℝ)))
    (lastAct : Fin w → Bool → Fin w) (q : ℝ) (v : Fin w → ℝ) : Fin w → ℝ :=
  match detPre with
  | (act, Φ) :: rest => evalStep act q (fun s ↦ evalMixed rest mid lastAct q v (Φ s))
  | [] =>
    match mid with
    | (act, gap) :: rest => evalStep act q (evalLayers gap (evalMixed [] rest lastAct q v))
    | [] => evalStep lastAct q v

private lemma evalMixed_eq_evalLayers_nil {w : ℕ}
    (mid : List ((Fin w → Bool → Fin w) × List ((Fin w → Bool → Fin w) × ℝ)))
    (lastAct : Fin w → Bool → Fin w) (q : ℝ) (v : Fin w → ℝ) :
    evalMixed [] mid lastAct q v =
      evalLayers ((mid.flatMap fun p ↦ (p.1, q) :: p.2) ++ [(lastAct, q)]) v := by
  induction mid with
  | nil => simp [evalMixed, evalLayers]
  | cons hd tl ih =>
    rcases hd with ⟨act, gap⟩
    simp only [evalMixed, List.flatMap_cons, List.append_assoc, List.cons_append, evalLayers,
      evalLayers_append, ih]

private lemma evalMixed_bounds {w : ℕ}
    (detPre : List ((Fin w → Bool → Fin w) × (Fin w → Fin w)))
    (mid : List ((Fin w → Bool → Fin w) × List ((Fin w → Bool → Fin w) × ℝ)))
    (lastAct : Fin w → Bool → Fin w) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmid : ∀ p ∈ mid, ∀ x ∈ p.2, 0 ≤ x.2 ∧ x.2 ≤ 1)
    {v : Fin w → ℝ} (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1) (s : Fin w) :
    0 ≤ evalMixed detPre mid lastAct q v s ∧ evalMixed detPre mid lastAct q v s ≤ 1 := by
  induction detPre generalizing s with
  | nil =>
    induction mid generalizing s with
    | nil =>
      simp only [evalMixed, evalStep]
      have h0 := hv (lastAct s false)
      have h1 := hv (lastAct s true)
      constructor <;> nlinarith
    | cons hd tl ih =>
      rcases hd with ⟨act, gap⟩
      have hgap := hmid (act, gap) (List.mem_cons_self ..)
      have htl := ih fun p hp ↦ hmid p (List.mem_cons_of_mem _ hp)
      have hgb := evalLayers_bounds gap hgap htl
      simp only [evalMixed, evalStep]
      have h0 := hgb (act s false)
      have h1 := hgb (act s true)
      constructor <;> nlinarith
  | cons hd tl ih =>
    rcases hd with ⟨act, Φ⟩
    simp only [evalMixed, evalStep]
    have h0 := ih (Φ (act s false))
    have h1 := ih (Φ (act s true))
    constructor <;> nlinarith

private lemma list_sum_linear_comb {α : Type*} (l : List α) (q : ℝ) (w : α → ℝ) (f g : α → ℝ) :
    q * (l.map fun a ↦ w a * f a).sum + (1 - q) * (l.map fun a ↦ w a * g a).sum =
      (l.map fun a ↦ w a * (q * f a + (1 - q) * g a)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    linarith [ih]

private lemma evalMixed_detPre_linear {w : ℕ}
    (detPre : List ((Fin w → Bool → Fin w) × (Fin w → Fin w)))
    (mid : List ((Fin w → Bool → Fin w) × List ((Fin w → Bool → Fin w) × ℝ)))
    (lastAct : Fin w → Bool → Fin w) (q : ℝ) (act : Fin w → Bool → Fin w)
    (gap : List ((Fin w → Bool → Fin w) × ℝ)) (d : List (ℝ × (Fin w → Fin w)))
    (hd_eval : ∀ u s, evalLayers gap u s = (d.map fun p ↦ p.1 * u (p.2 s)).sum)
    (v : Fin w → ℝ) (s : Fin w) :
    evalMixed detPre ((act, gap) :: mid) lastAct q v s =
      (d.map fun p ↦ p.1 * evalMixed (detPre ++ [(act, p.2)]) mid lastAct q v s).sum := by
  induction detPre generalizing s with
  | nil =>
    simp only [List.nil_append, evalMixed, evalStep, hd_eval]
    exact list_sum_linear_comb d q Prod.fst
      (fun p ↦ evalMixed [] mid lastAct q v (p.2 (act s false)))
      (fun p ↦ evalMixed [] mid lastAct q v (p.2 (act s true)))
  | cons hd tl ih =>
    rcases hd with ⟨act₀, Φ₀⟩
    simp only [List.cons_append, evalMixed, evalStep, ih]
    exact list_sum_linear_comb d q Prod.fst
      (fun p ↦ evalMixed (tl ++ [(act, p.2)]) mid lastAct q v (Φ₀ (act₀ s false)))
      (fun p ↦ evalMixed (tl ++ [(act, p.2)]) mid lastAct q v (Φ₀ (act₀ s true)))

private lemma exists_width_pred_of_detPre {w' : ℕ} (hw' : 2 ≤ w')
    (detPre : List ((Fin (w' + 1) → Bool → Fin (w' + 1)) × (Fin (w' + 1) → Fin (w' + 1))))
    (hdet : ∀ p ∈ detPre, ¬ Function.Bijective p.2)
    (lastAct : Fin (w' + 1) → Bool → Fin (w' + 1)) (b : Fin (w' + 1) → Bool)
    (dec₀ : Fin w' → Fin (w' + 1)) :
    ∃ (Q : List (Fin w' → Bool → Fin w')) (qAcc : Fin w' → Bool),
      Q.length = detPre.length + 1 ∧
      ∀ (p : ℝ) (q : Fin w'),
        evalLayers (Q.map (·, p)) (boolInd qAcc) q =
          evalMixed detPre [] lastAct p (boolInd b) (dec₀ q) := by
  let qAcc : Fin w' → Bool := fun q ↦ decide (q.val = 1)
  have h1lt : 1 < w' := by omega
  have h0lt : 0 < w' := by omega
  induction detPre generalizing dec₀ with
  | nil =>
    let lastQ : Fin w' → Bool → Fin w' :=
      fun q bit ↦ if b (lastAct (dec₀ q) bit) then ⟨1, h1lt⟩ else ⟨0, h0lt⟩
    refine ⟨[lastQ], qAcc, rfl, fun p q ↦ ?_⟩
    have hbit : ∀ bit : Bool, boolInd qAcc (lastQ q bit) = boolInd b (lastAct (dec₀ q) bit) :=
      fun bit ↦ by
        dsimp only [boolInd, qAcc, lastQ]
        cases b (lastAct (dec₀ q) bit) <;> simp
    simp only [List.map_cons, List.map_nil, evalLayers, evalMixed, evalStep, hbit]
  | cons hd tl ih =>
    rcases hd with ⟨act, Φ⟩
    have hΦ : ¬ Function.Bijective Φ := hdet (act, Φ) (List.mem_cons_self ..)
    obtain ⟨enc, dec, hdec⟩ := exists_compress_of_not_bijective (by omega : 1 ≤ w') hΦ
    obtain ⟨Q_tl, qAcc_tl, hlen, heval⟩ :=
      ih (fun p hp ↦ hdet p (List.mem_cons_of_mem _ hp)) dec
    let step₀ : Fin w' → Bool → Fin w' := fun q bit ↦ enc (Φ (act (dec₀ q) bit))
    refine ⟨step₀ :: Q_tl, qAcc_tl, by simp [hlen], fun p q ↦ ?_⟩
    simp only [List.map_cons, evalLayers, evalMixed, evalStep, heval, step₀, hdec]

private lemma abs_evalMixed_diff_le {w' r : ℕ} (hw' : 2 ≤ w') {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hIH : ∀ (L : List (Fin w' → Bool → Fin w')) (b : Fin w' → Bool) (s : Fin w'),
      |evalLayers (L.map (·, (1 + ε) / 2)) (boolInd b) s -
        evalLayers (L.map (·, (1 / 2 : ℝ))) (boolInd b) s| ≤
        ε * (r : ℝ) ^ (w' - 2) +
          (L.length : ℝ) * ((w' - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1))
    (detPre : List ((Fin (w' + 1) → Bool → Fin (w' + 1)) × (Fin (w' + 1) → Fin (w' + 1))))
    (hdet : ∀ p ∈ detPre, ¬ Function.Bijective p.2)
    (mid : List ((Fin (w' + 1) → Bool → Fin (w' + 1)) ×
      List ((Fin (w' + 1) → Bool → Fin (w' + 1)) × ℝ)))
    (hmid_len : ∀ p ∈ mid, p.2.length = r - 1)
    (hmid_gap : ∀ p ∈ mid, ∀ x ∈ p.2,
      (∃ s : Fin (w' + 1), x.1 s false ≠ x.1 s true) ∧ 1 / 2 ≤ x.2 ∧ x.2 ≤ (1 + ε) / 2)
    (lastAct : Fin (w' + 1) → Bool → Fin (w' + 1)) (b : Fin (w' + 1) → Bool)
    (s₀ : Fin (w' + 1)) :
    |evalMixed detPre mid lastAct ((1 + ε) / 2) (boolInd b) s₀ -
      evalMixed detPre mid lastAct (1 / 2) (boolInd b) s₀| ≤
      ε * (r : ℝ) ^ (w' - 2) +
        ((detPre.length + mid.length + 1 : ℕ) : ℝ) * ((w' - 2 : ℕ) : ℝ) *
          ((1 + ε) / 2) ^ (r - 1) +
        (mid.length : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
  classical
  induction mid generalizing detPre with
  | nil =>
    obtain ⟨Q, qAcc, hlen, heval⟩ :=
      exists_width_pred_of_detPre hw' detPre hdet lastAct b (fun _ ↦ s₀)
    rw [← heval ((1 + ε) / 2) ⟨0, by omega⟩, ← heval (1 / 2) ⟨0, by omega⟩]
    have hbd := hIH Q qAcc ⟨0, by omega⟩
    rw [hlen] at hbd
    simpa using hbd
  | cons hd tl ih =>
    rcases hd with ⟨act, gap⟩
    have hgap_len : gap.length = r - 1 := hmid_len (act, gap) (List.mem_cons_self ..)
    have hgap_prop := hmid_gap (act, gap) (List.mem_cons_self ..)
    have htl_len : ∀ p ∈ tl, p.2.length = r - 1 :=
      fun p hp ↦ hmid_len p (List.mem_cons_of_mem _ hp)
    have htl_gap : ∀ p ∈ tl, ∀ x ∈ p.2,
        (∃ s : Fin (w' + 1), x.1 s false ≠ x.1 s true) ∧ 1 / 2 ≤ x.2 ∧ x.2 ≤ (1 + ε) / 2 :=
      fun p hp ↦ hmid_gap p (List.mem_cons_of_mem _ hp)
    obtain ⟨d, hd_nn, hd_sum, hd_eval, hd_bij⟩ :=
      gap_layers_decomp gap (by linarith : (1 + ε) / 2 ≤ 1) hgap_prop
    rw [hgap_len] at hd_bij
    rw [evalMixed_detPre_linear detPre tl lastAct ((1 + ε) / 2) act gap d hd_eval,
      evalMixed_detPre_linear detPre tl lastAct (1 / 2) act gap d hd_eval]
    let B : ℝ := ε * (r : ℝ) ^ (w' - 2) +
      ((detPre.length + (tl.length + 1) + 1 : ℕ) : ℝ) * ((w' - 2 : ℕ) : ℝ) *
        ((1 + ε) / 2) ^ (r - 1) +
      (tl.length : ℝ) * ((1 + ε) / 2) ^ (r - 1)
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hsum_sub : ∀ l : List (ℝ × (Fin (w' + 1) → Fin (w' + 1))),
        (∀ p ∈ l, 0 ≤ p.1) →
        |(l.map fun p ↦ p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct
            ((1 + ε) / 2) (boolInd b) s₀).sum -
          (l.map fun p ↦ p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct
            (1 / 2) (boolInd b) s₀).sum| ≤
        (l.map Prod.fst).sum * B + bijWeight l := by
      intro l hl_nn
      induction l with
      | nil => simp [bijWeight]
      | cons p lp ihl =>
        have hp_nn : 0 ≤ p.1 := hl_nn p (List.mem_cons_self ..)
        have hlp := ihl fun x hx ↦ hl_nn x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, bijWeight] at hlp ⊢
        have hterm : |p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct
              ((1 + ε) / 2) (boolInd b) s₀ -
            p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct (1 / 2) (boolInd b) s₀| ≤
            p.1 * B + if Function.Bijective p.2 then p.1 else 0 := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hp_nn]
          by_cases hbij : Function.Bijective p.2
          · simp only [hbij, ↓reduceIte]
            have hmid01 : ∀ q ∈ tl, ∀ x ∈ q.2, 0 ≤ x.2 ∧ x.2 ≤ 1 := fun q hq x hx ↦
              ⟨by linarith [(htl_gap q hq x hx).2.1], by linarith [(htl_gap q hq x hx).2.2]⟩
            have hbind : ∀ s, 0 ≤ boolInd b s ∧ boolInd b s ≤ 1 := fun s ↦ by
              dsimp [boolInd]; split_ifs <;> norm_num
            have hb1 := evalMixed_bounds (detPre ++ [(act, p.2)]) tl lastAct
              (by linarith : (0 : ℝ) ≤ (1 + ε) / 2) (by linarith) hmid01 hbind s₀
            have hb2 := evalMixed_bounds (detPre ++ [(act, p.2)]) tl lastAct
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hmid01 hbind s₀
            have hdiff1 : |evalMixed (detPre ++ [(act, p.2)]) tl lastAct
                ((1 + ε) / 2) (boolInd b) s₀ -
                evalMixed (detPre ++ [(act, p.2)]) tl lastAct (1 / 2) (boolInd b) s₀| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            nlinarith [mul_nonneg hp_nn hB_nn]
          · simp only [hbij, ↓reduceIte, add_zero]
            have hdet' : ∀ x ∈ detPre ++ [(act, p.2)], ¬ Function.Bijective x.2 := by
              intro x hx
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hdet x hx1
              · simp only [List.mem_singleton] at hx2
                subst hx2
                exact hbij
            have hih := ih (detPre ++ [(act, p.2)]) hdet' htl_len htl_gap
            have hlen_eq : (detPre ++ [(act, p.2)]).length + tl.length + 1 =
                detPre.length + (tl.length + 1) + 1 := by simp; omega
            rw [hlen_eq] at hih
            exact mul_le_mul_of_nonneg_left hih hp_nn
        have htri : |(p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct
              ((1 + ε) / 2) (boolInd b) s₀ +
            (lp.map fun x ↦ x.1 * evalMixed (detPre ++ [(act, x.2)]) tl lastAct
              ((1 + ε) / 2) (boolInd b) s₀).sum) -
            (p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct (1 / 2) (boolInd b) s₀ +
            (lp.map fun x ↦ x.1 * evalMixed (detPre ++ [(act, x.2)]) tl lastAct
              (1 / 2) (boolInd b) s₀).sum)| ≤
            |p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct ((1 + ε) / 2) (boolInd b) s₀ -
              p.1 * evalMixed (detPre ++ [(act, p.2)]) tl lastAct (1 / 2) (boolInd b) s₀| +
            |(lp.map fun x ↦ x.1 * evalMixed (detPre ++ [(act, x.2)]) tl lastAct
                ((1 + ε) / 2) (boolInd b) s₀).sum -
              (lp.map fun x ↦ x.1 * evalMixed (detPre ++ [(act, x.2)]) tl lastAct
                (1 / 2) (boolInd b) s₀).sum| := by
          have hrew : ∀ x₁ y₁ x₂ y₂ : ℝ, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) :=
            fun _ _ _ _ ↦ by ring
          rw [hrew]
          exact abs_add_le _ _
        linarith
    have hmain := hsum_sub d hd_nn
    rw [hd_sum, one_mul] at hmain
    have hlen_cast : (((act, gap) :: tl).length : ℝ) = (tl.length : ℝ) + 1 := by simp
    rw [hlen_cast]
    have h1 : detPre.length + ((act, gap) :: tl).length + 1 =
        detPre.length + (tl.length + 1) + 1 := by simp
    rw [h1]
    dsimp [B] at hmain
    linarith

end WidthReduction

/-! ### Block Hybridization and General-Width Coin Theorem -/

section GeneralWidthMain

private def hybridAt {w : ℕ} (r : ℕ) (p₁ p₀ : ℝ) (j : ℕ) :
    ℕ → List (Fin w → Bool → Fin w) → List ((Fin w → Bool → Fin w) × ℝ)
  | _, [] => []
  | t, step :: rest => (step, if t % r < j then p₁ else p₀) :: hybridAt r p₁ p₀ j (t + 1) rest

private lemma hybridAt_zero {w : ℕ} (r : ℕ) (p₁ p₀ : ℝ) (t : ℕ)
    (L : List (Fin w → Bool → Fin w)) :
    hybridAt r p₁ p₀ 0 t L = L.map (·, p₀) := by
  induction L generalizing t with
  | nil => rfl
  | cons st rest ih => simp [hybridAt, ih]

private lemma hybridAt_self {w : ℕ} {r : ℕ} (hr : 1 ≤ r) (p₁ p₀ : ℝ) (t : ℕ)
    (L : List (Fin w → Bool → Fin w)) :
    hybridAt r p₁ p₀ r t L = L.map (·, p₁) := by
  induction L generalizing t with
  | nil => rfl
  | cons st rest ih =>
    have hmod : t % r < r := Nat.mod_lt t (by omega)
    simp [hybridAt, hmod, ih]

private lemma hybridAt_append {w : ℕ} (r : ℕ) (p₁ p₀ : ℝ) (j t : ℕ)
    (L₁ L₂ : List (Fin w → Bool → Fin w)) :
    hybridAt r p₁ p₀ j t (L₁ ++ L₂) =
      hybridAt r p₁ p₀ j t L₁ ++ hybridAt r p₁ p₀ j (t + L₁.length) L₂ := by
  induction L₁ generalizing t with
  | nil => simp [hybridAt]
  | cons st rest ih =>
    simp only [List.cons_append, hybridAt, List.length_cons, ih]
    rw [show t + 1 + rest.length = t + (rest.length + 1) by omega]

private lemma hybridAt_length {w : ℕ} (r : ℕ) (p₁ p₀ : ℝ) (j t : ℕ)
    (L : List (Fin w → Bool → Fin w)) :
    (hybridAt r p₁ p₀ j t L).length = L.length := by
  induction L generalizing t with
  | nil => rfl
  | cons _ _ ih => simp [hybridAt, ih]

private lemma hybridAt_mem_props {w : ℕ} (r : ℕ) {p₁ p₀ : ℝ} (hp₀ : 1 / 2 ≤ p₀) (hp : p₀ ≤ p₁)
    (j t : ℕ) (L : List (Fin w → Bool → Fin w))
    (hL : ∀ st ∈ L, ∃ s : Fin w, st s false ≠ st s true) :
    ∀ x ∈ hybridAt r p₁ p₀ j t L,
      (∃ s : Fin w, x.1 s false ≠ x.1 s true) ∧ 1 / 2 ≤ x.2 ∧ x.2 ≤ p₁ := by
  induction L generalizing t with
  | nil => simp [hybridAt]
  | cons st rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine ⟨hL st (List.mem_cons_self ..), ?_, ?_⟩ <;> split_ifs <;> linarith
    · exact ih (t + 1) (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) x hmem

private lemma hybridAt_eq_of_no_mod {w : ℕ} {r : ℕ} (p₁ p₀ : ℝ) {j t : ℕ}
    (L : List (Fin w → Bool → Fin w)) (hno : ∀ k < L.length, (t + k) % r ≠ j) :
    hybridAt r p₁ p₀ (j + 1) t L = hybridAt r p₁ p₀ j t L := by
  induction L generalizing t with
  | nil => rfl
  | cons st rest ih =>
    have h0 : t % r ≠ j := by simpa using hno 0 (Nat.zero_lt_succ _)
    have hiff : (t % r < j + 1) ↔ (t % r < j) := by omega
    simp only [hybridAt, hiff]
    congr 1
    exact ih fun k hk ↦ by
      have h := hno (k + 1) (Nat.succ_lt_succ hk)
      rwa [show t + 1 + k = t + (k + 1) by omega]

private def countMod (n r j : ℕ) : ℕ :=
  #(univ.filter fun t : Fin n ↦ t.val % r = j)

private lemma sum_countMod_eq (n r : ℕ) (hr : 1 ≤ r) :
    ∑ j : Fin r, countMod n r j.val = n := by
  have hmaps : ∀ t ∈ (univ : Finset (Fin n)),
      (⟨t.val % r, Nat.mod_lt t.val (by omega)⟩ : Fin r) ∈ (univ : Finset (Fin r)) :=
    fun _ _ ↦ mem_univ _
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_univ, Fintype.card_fin] at hfib
  conv_rhs => rw [hfib]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [countMod]
  refine card_nbij' (fun t ↦ t) (fun t ↦ t) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · exact mem_filter.mpr ⟨mem_univ _, Fin.ext (mem_filter.mp ht).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, congrArg Fin.val (mem_filter.mp ht).2⟩

private lemma split_hybridAt_from_mod {w : ℕ} {r : ℕ} (hr : 1 ≤ r) {p₁ p₀ : ℝ}
    (hp₀ : 1 / 2 ≤ p₀) (hp : p₀ ≤ p₁) {j : ℕ} (hj : j < r) :
    ∀ (m : ℕ) (L : List (Fin w → Bool → Fin w)) (t : ℕ),
      L.length = m → t % r = j →
      (∀ st ∈ L, ∃ s : Fin w, st s false ≠ st s true) →
      L ≠ [] →
      ∃ (mid : List ((Fin w → Bool → Fin w) × List ((Fin w → Bool → Fin w) × ℝ)))
        (lastAct : Fin w → Bool → Fin w) (fin : List ((Fin w → Bool → Fin w) × ℝ)),
        mid.length + 1 = #(univ.filter fun k : Fin L.length ↦ k.val % r = 0) ∧
        (∀ p ∈ mid, p.2.length = r - 1) ∧
        (∀ p ∈ mid, ∀ x ∈ p.2,
          (∃ s : Fin w, x.1 s false ≠ x.1 s true) ∧ 1 / 2 ≤ x.2 ∧ x.2 ≤ p₁) ∧
        (∀ x ∈ fin, 1 / 2 ≤ x.2 ∧ x.2 ≤ p₁) ∧
        hybridAt r p₁ p₀ (j + 1) t L =
          (mid.flatMap fun p ↦ (p.1, p₁) :: p.2) ++ [(lastAct, p₁)] ++ fin ∧
        hybridAt r p₁ p₀ j t L =
          (mid.flatMap fun p ↦ (p.1, p₀) :: p.2) ++ [(lastAct, p₀)] ++ fin := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L t hlen ht hnd hne
    rcases L with _ | ⟨act, rest⟩
    · exact absurd rfl hne
    · have hnd_rest : ∀ st ∈ rest, ∃ s : Fin w, st s false ≠ st s true :=
        fun st hst ↦ hnd st (List.mem_cons_of_mem _ hst)
      by_cases hlt : rest.length < r
      · have hno : ∀ k < rest.length, (t + 1 + k) % r ≠ j := fun k hk ↦ by
          have h2 : 1 + k < r := by omega
          have h1 : (t + 1 + k) % r = (j + (1 + k)) % r := by
            rw [Nat.add_assoc, Nat.add_mod, ht, Nat.mod_eq_of_lt h2]
          rw [h1]
          by_cases hsum : j + (1 + k) < r
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · have hlt2 : j + (1 + k) - r < r := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            omega
        have heq_rest := hybridAt_eq_of_no_mod (r := r) p₁ p₀ rest hno
        have hcnt : #(univ.filter fun k : Fin (rest.length + 1) ↦ k.val % r = 0) = 1 := by
          have hs : (univ.filter fun k : Fin (rest.length + 1) ↦ k.val % r = 0) = {0} := by
            ext k
            simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
            have hk : k.val < r := by omega
            rw [Nat.mod_eq_of_lt hk]
          rw [hs, card_singleton]
        refine ⟨[], act, hybridAt r p₁ p₀ j (t + 1) rest, ?_, by simp, by simp, ?_, ?_, ?_⟩
        · simpa using hcnt.symm
        · intro x hx
          exact (hybridAt_mem_props r hp₀ hp j (t + 1) rest hnd_rest x hx).2
        · simp [hybridAt, ht, heq_rest]
        · simp [hybridAt, ht]
      · push Not at hlt
        let gap_raw := rest.take (r - 1)
        let rest' := rest.drop (r - 1)
        have hgap_len : gap_raw.length = r - 1 := by
          simp [gap_raw, Nat.min_eq_left (by omega : r - 1 ≤ rest.length)]
        have hrest'_len : rest'.length = rest.length - (r - 1) := by simp [rest']
        have hrest'_ne : rest' ≠ [] := by
          intro h
          have : rest'.length = 0 := by simp [h]
          omega
        have hlen' : rest.length + 1 = m := by simpa using hlen
        have hrest'_lt : rest'.length < m := by omega
        have ht' : (t + 1 + (r - 1)) % r = j := by
          rw [show t + 1 + (r - 1) = t + r by omega, Nat.add_mod_right, ht]
        have hnd_gap : ∀ st ∈ gap_raw, ∃ s : Fin w, st s false ≠ st s true :=
          fun st hst ↦ hnd_rest st (List.mem_of_mem_take hst)
        have hnd_rest' : ∀ st ∈ rest', ∃ s : Fin w, st s false ≠ st s true :=
          fun st hst ↦ hnd_rest st (List.mem_of_mem_drop hst)
        obtain ⟨mid', lastAct, fin, hcnt', hmid'_len, hmid'_gap, hfin_p, hhyb1, hhyb0⟩ :=
          ih rest'.length hrest'_lt rest' (t + 1 + (r - 1)) rfl ht' hnd_rest' hrest'_ne
        have hno_gap : ∀ k < gap_raw.length, (t + 1 + k) % r ≠ j := fun k hk ↦ by
          have hk' : 1 + k < r := by omega
          have h1 : (t + 1 + k) % r = (j + (1 + k)) % r := by
            rw [Nat.add_assoc, Nat.add_mod, ht, Nat.mod_eq_of_lt hk']
          rw [h1]
          by_cases hsum : j + (1 + k) < r
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · have hlt2 : j + (1 + k) - r < r := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            omega
        let gap := hybridAt r p₁ p₀ j (t + 1) gap_raw
        have hgap_eq : hybridAt r p₁ p₀ (j + 1) (t + 1) gap_raw = gap :=
          hybridAt_eq_of_no_mod p₁ p₀ gap_raw hno_gap
        have hrest_split : rest = gap_raw ++ rest' := (List.take_append_drop (r - 1) rest).symm
        have hcnt_step : #(univ.filter fun k : Fin (rest.length + 1) ↦ k.val % r = 0) =
            1 + #(univ.filter fun k : Fin rest'.length ↦ k.val % r = 0) := by
          have h0_mem : (0 : Fin (rest.length + 1)) ∈
              univ.filter (fun k : Fin (rest.length + 1) ↦ k.val % r = 0) := by simp
          rw [← card_erase_add_one h0_mem, add_comm]
          congr 1
          refine card_nbij'
            (fun k : Fin (rest.length + 1) ↦ ⟨k.val - r, by omega⟩)
            (fun k : Fin rest'.length ↦ ⟨k.val + r, by omega⟩)
            (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
          · obtain ⟨hne0, hmod⟩ := mem_erase.mp hk
            have hmod0 : k.val % r = 0 := (mem_filter.mp hmod).2
            have hpos : 0 < k.val := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
            have hge : r ≤ k.val := by
              by_contra hlt_r
              push Not at hlt_r
              rw [Nat.mod_eq_of_lt hlt_r] at hmod0
              omega
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp only
            have : (k.val - r + r) % r = k.val % r := by rw [Nat.sub_add_cancel hge]
            rw [Nat.add_mod_right] at this
            omega
          · have hmod0 : k.val % r = 0 := (mem_filter.mp hk).2
            refine mem_erase.mpr ⟨fun hz ↦ by
              have : k.val + r = 0 := congrArg Fin.val hz
              omega, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            simpa [Nat.add_mod_right] using hmod0
          · obtain ⟨hne0, hmod⟩ := mem_erase.mp hk
            have hmod0 : k.val % r = 0 := (mem_filter.mp hmod).2
            have hpos : 0 < k.val := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
            have hge : r ≤ k.val := by
              by_contra hlt_r
              push Not at hlt_r
              rw [Nat.mod_eq_of_lt hlt_r] at hmod0
              omega
            exact Fin.ext (Nat.sub_add_cancel hge)
          · exact Fin.ext (Nat.add_sub_cancel _ _)
        refine ⟨(act, gap) :: mid', lastAct, fin, ?_, ?_, ?_, hfin_p, ?_, ?_⟩
        · simp only [List.length_cons, hcnt_step]
          omega
        · intro p hpmem
          rcases List.mem_cons.mp hpmem with rfl | hmem
          · simp [gap, hybridAt_length, hgap_len]
          · exact hmid'_len p hmem
        · intro p hpmem
          rcases List.mem_cons.mp hpmem with rfl | hmem
          · exact hybridAt_mem_props r hp₀ hp j (t + 1) gap_raw hnd_gap
          · exact hmid'_gap p hmem
        · conv_lhs => rw [hybridAt, hrest_split, hybridAt_append]
          simp only [ht, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hgap_eq, hgap_len, hhyb1,
            List.flatMap_cons, List.cons_append, List.append_assoc]
        · conv_lhs => rw [hybridAt, hrest_split, hybridAt_append]
          simp only [ht, lt_self_iff_false, ↓reduceIte, hgap_len, hhyb0, List.flatMap_cons,
            List.cons_append, List.append_assoc]
          rfl

private lemma count_drop_mod_zero_eq_countMod {n m r j : ℕ} (hj : j < r) (hjn : j < n)
    (hm : m = n - j) :
    #(univ.filter fun k : Fin m ↦ k.val % r = 0) = countMod n r j := by
  subst hm
  dsimp [countMod]
  refine card_nbij'
    (fun k : Fin (n - j) ↦ ⟨j + k.val, by omega⟩)
    (fun t : Fin n ↦ if h : t.val - j < n - j then ⟨t.val - j, h⟩ else ⟨0, by omega⟩)
    (fun k hk ↦ ?_) (fun t ht ↦ ?_) (fun k _ ↦ ?_) (fun t ht ↦ ?_)
  · have hmod : k.val % r = 0 := (mem_filter.mp hk).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · have hmod : t.val % r = j := (mem_filter.mp ht).2
    have hge : j ≤ t.val := hmod ▸ Nat.mod_le t.val r
    have hlt_sub : t.val - j < n - j := by omega
    simp only [hlt_sub, ↓reduceDIte]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only
    have h1 : (t.val - j + j) % r = j := by rwa [Nat.sub_add_cancel hge]
    rw [Nat.add_mod] at h1
    have hlt : (t.val - j) % r < r := Nat.mod_lt _ (by omega)
    have hjmod : j % r = j := Nat.mod_eq_of_lt hj
    rw [hjmod] at h1
    by_cases hsum : (t.val - j) % r + j < r
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hlt2 : (t.val - j) % r + j - r < r := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h1
      omega
  · have hlt_sub : j + k.val - j < n - j := by omega
    simp only [hlt_sub, ↓reduceDIte]
    exact Fin.ext (Nat.add_sub_cancel_left j k.val)
  · have hmod : t.val % r = j := (mem_filter.mp ht).2
    have hge : j ≤ t.val := hmod ▸ Nat.mod_le t.val r
    have hlt_sub : t.val - j < n - j := by omega
    simp only [hlt_sub, ↓reduceDIte]
    exact Fin.ext (Nat.add_sub_of_le hge)

private lemma evalLayers_general_diff_le :
    ∀ (w : ℕ), 2 ≤ w →
      ∀ {r : ℕ} {ε : ℝ}, 1 ≤ r → 0 ≤ ε → ε ≤ 1 →
        ∀ (L : List (Fin w → Bool → Fin w)) (b : Fin w → Bool) (s : Fin w),
          |evalLayers (L.map (·, (1 + ε) / 2)) (boolInd b) s -
            evalLayers (L.map (·, (1 / 2 : ℝ))) (boolInd b) s| ≤
            ε * (r : ℝ) ^ (w - 2) +
              (L.length : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
  intro w
  induction w with
  | zero => intro hw; omega
  | succ w' ih =>
    intro hw r ε hr hε0 hε1 L b s
    rcases eq_or_lt_of_le hw with h2 | hgt
    · have hw'1 : w' = 1 := by omega
      subst hw'1
      simpa using evalLayers_width_two_diff_le hε0 hε1 L b s
    · have hw' : 2 ≤ w' := by omega
      have hIH := ih hw' hr hε0 hε1
      let sd := stripDummy L
      let L' := sd.2
      let s' := sd.1 s
      have hL'_len : L'.length ≤ L.length := stripDummy_length_le L
      have hL'_nd : ∀ st ∈ L', ∃ u : Fin (w' + 1), st u false ≠ st u true := stripDummy_nondummy L
      rw [stripDummy_eval L ((1 + ε) / 2) (boolInd b) s,
        stripDummy_eval L (1 / 2) (boolInd b) s]
      have hbound_L' :
          |evalLayers (L'.map (·, (1 + ε) / 2)) (boolInd b) s' -
            evalLayers (L'.map (·, (1 / 2 : ℝ))) (boolInd b) s'| ≤
            ε * (r : ℝ) ^ (w' + 1 - 2) +
              (L'.length : ℝ) * ((w' + 1 - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
        let p₁ : ℝ := (1 + ε) / 2
        let p₀ : ℝ := 1 / 2
        have hp₀ : 1 / 2 ≤ p₀ := le_rfl
        have hp : p₀ ≤ p₁ := by dsimp [p₀, p₁]; linarith
        have hp₁_le : p₁ ≤ 1 := by dsimp [p₁]; linarith
        have htele :
            evalLayers (L'.map (·, p₁)) (boolInd b) s' -
              evalLayers (L'.map (·, p₀)) (boolInd b) s' =
            ∑ j : Fin r,
              (evalLayers (hybridAt r p₁ p₀ (j.val + 1) 0 L') (boolInd b) s' -
                evalLayers (hybridAt r p₁ p₀ j.val 0 L') (boolInd b) s') := by
          rw [← hybridAt_self hr p₁ p₀ 0 L', ← hybridAt_zero r p₁ p₀ 0 L']
          have hsum := Fin.sum_univ_eq_sum_range
            (fun j ↦ evalLayers (hybridAt r p₁ p₀ (j + 1) 0 L') (boolInd b) s' -
              evalLayers (hybridAt r p₁ p₀ j 0 L') (boolInd b) s') r
          rw [hsum,
            Finset.sum_range_sub (fun j ↦ evalLayers (hybridAt r p₁ p₀ j 0 L') (boolInd b) s')]
        have hper_j : ∀ j : Fin r,
            |evalLayers (hybridAt r p₁ p₀ (j.val + 1) 0 L') (boolInd b) s' -
              evalLayers (hybridAt r p₁ p₀ j.val 0 L') (boolInd b) s'| ≤
              ε * (r : ℝ) ^ (w' - 2) +
                (countMod L'.length r j.val : ℝ) * (((w' - 2 : ℕ) : ℝ) + 1) *
                  ((1 + ε) / 2) ^ (r - 1) := fun j ↦ by
          by_cases hdrop : L'.drop j.val = []
          · have hle : L'.length ≤ j.val := List.drop_eq_nil_iff.mp hdrop
            have hno : ∀ k < L'.length, (0 + k) % r ≠ j.val := fun k hk ↦ by
              rw [zero_add, Nat.mod_eq_of_lt (by omega : k < r)]
              omega
            rw [hybridAt_eq_of_no_mod p₁ p₀ L' hno, sub_self, abs_zero]
            positivity
          · have hjn : j.val < L'.length := by
              by_contra hge
              exact hdrop (List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge))
            have hsplitL : L' = L'.take j.val ++ L'.drop j.val :=
              (List.take_append_drop j.val L').symm
            have htake_len : (L'.take j.val).length = j.val := by
              simp [Nat.min_eq_left hjn.le]
            have hno_take : ∀ k < (L'.take j.val).length, (0 + k) % r ≠ j.val := fun k hk ↦ by
              rw [zero_add, Nat.mod_eq_of_lt (by omega : k < r)]
              omega
            let init := hybridAt r p₁ p₀ j.val 0 (L'.take j.val)
            have hinit_eq : hybridAt r p₁ p₀ (j.val + 1) 0 (L'.take j.val) = init :=
              hybridAt_eq_of_no_mod p₁ p₀ (L'.take j.val) hno_take
            have hinit01 : ∀ x ∈ init, 0 ≤ x.2 ∧ x.2 ≤ 1 := fun x hx ↦ by
              have h := hybridAt_mem_props r hp₀ hp j.val 0 (L'.take j.val)
                (fun st hst ↦ hL'_nd st (List.mem_of_mem_take hst)) x hx
              exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
            have hdrop_nd : ∀ st ∈ L'.drop j.val, ∃ u : Fin (w' + 1), st u false ≠ st u true :=
              fun st hst ↦ hL'_nd st (List.mem_of_mem_drop hst)
            obtain ⟨mid, lastAct, fin, hcnt, hmid_len, hmid_gap, hfin_p, hhyb1, hhyb0⟩ :=
              split_hybridAt_from_mod hr hp₀ hp j.isLt (L'.drop j.val).length
                (L'.drop j.val) j.val rfl (Nat.mod_eq_of_lt j.isLt) hdrop_nd hdrop
            have hfin01 : ∀ x ∈ fin, 0 ≤ x.2 ∧ x.2 ≤ 1 := fun x hx ↦
              ⟨by linarith [(hfin_p x hx).1], by linarith [(hfin_p x hx).2]⟩
            have hcnt_mod : mid.length + 1 = countMod L'.length r j.val :=
              hcnt.trans (count_drop_mod_zero_eq_countMod j.isLt hjn List.length_drop)
            have hrew1 : hybridAt r p₁ p₀ (j.val + 1) 0 L' =
                init ++ ((mid.flatMap fun p ↦ (p.1, p₁) :: p.2) ++ [(lastAct, p₁)] ++ fin) := by
              conv_lhs => rw [hsplitL]
              rw [hybridAt_append, hinit_eq, htake_len, zero_add, hhyb1]
            have hrew0 : hybridAt r p₁ p₀ j.val 0 L' =
                init ++ ((mid.flatMap fun p ↦ (p.1, p₀) :: p.2) ++ [(lastAct, p₀)] ++ fin) := by
              conv_lhs => rw [hsplitL]
              rw [hybridAt_append, htake_len, zero_add, hhyb0]
            rw [hrew1, hrew0, evalLayers_append init, evalLayers_append init]
            refine abs_evalLayers_sub_le init hinit01 (fun u ↦ ?_) s'
            refine abs_evalLayers_append_tail_le _ _ fin hfin01 u (fun b' ↦ ?_) b
            rw [← evalMixed_eq_evalLayers_nil, ← evalMixed_eq_evalLayers_nil]
            have hstep := abs_evalMixed_diff_le hw' hε0 hε1 hIH [] (by simp) mid hmid_len hmid_gap
              lastAct b' u
            simp only [List.length_nil, zero_add] at hstep
            rw [hcnt_mod] at hstep
            have hmid_le : (mid.length : ℝ) ≤ (countMod L'.length r j.val : ℝ) := by
              exact_mod_cast (by omega : mid.length ≤ countMod L'.length r j.val)
            have hpow_nn : 0 ≤ ((1 + ε) / 2) ^ (r - 1) := by positivity
            have hmul_le : (mid.length : ℝ) * ((1 + ε) / 2) ^ (r - 1) ≤
                (countMod L'.length r j.val : ℝ) * ((1 + ε) / 2) ^ (r - 1) :=
              mul_le_mul_of_nonneg_right hmid_le hpow_nn
            linarith
        calc |evalLayers (L'.map (·, p₁)) (boolInd b) s' -
                evalLayers (L'.map (·, p₀)) (boolInd b) s'|
            ≤ ∑ j : Fin r,
                |evalLayers (hybridAt r p₁ p₀ (j.val + 1) 0 L') (boolInd b) s' -
                  evalLayers (hybridAt r p₁ p₀ j.val 0 L') (boolInd b) s'| := by
              rw [htele]; exact abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin r, (ε * (r : ℝ) ^ (w' - 2) +
                (countMod L'.length r j.val : ℝ) * (((w' - 2 : ℕ) : ℝ) + 1) *
                  ((1 + ε) / 2) ^ (r - 1)) := sum_le_sum fun j _ ↦ hper_j j
          _ = (r : ℝ) * (ε * (r : ℝ) ^ (w' - 2)) +
                (∑ j : Fin r, (countMod L'.length r j.val : ℝ)) *
                  (((w' - 2 : ℕ) : ℝ) + 1) * ((1 + ε) / 2) ^ (r - 1) := by
              rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← sum_mul, ← sum_mul]
          _ = ε * (r : ℝ) ^ (w' + 1 - 2) +
                (L'.length : ℝ) * ((w' + 1 - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
              have hsum_cast :
                  (∑ j : Fin r, (countMod L'.length r j.val : ℝ)) = (L'.length : ℝ) := by
                exact_mod_cast sum_countMod_eq L'.length r hr
              have hexp : w' + 1 - 2 = (w' - 2) + 1 := by omega
              have hcoef : ((w' + 1 - 2 : ℕ) : ℝ) = ((w' - 2 : ℕ) : ℝ) + 1 := by
                rw [hexp]; push_cast; ring
              rw [hsum_cast, hcoef, hexp, pow_succ']
              ring
      refine hbound_L'.trans ?_
      have hlen_real : (L'.length : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast hL'_len
      have hpow_nn : 0 ≤ ((w' + 1 - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by positivity
      nlinarith

/-- **General-width read-once branching program coin theorem**: for every width `w ≥ 2`, input
length `n : ℕ`, block parameter `r ≥ 1`, coin bias `ε ∈ [0, 1]`, and function
`f : (Fin n → Bool) → ℝ` computable in sign semantics by a width-`w` read-once branching program,
`|biasedExpect ε f - 𝔼 x, f x| ≤
  2 * ε * r ^ (w - 2) + 2 * n * (w - 2) * ((1 + ε) / 2) ^ (r - 1)`. -/
theorem readOnceBP_coin_bound {n w r : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hw : 2 ≤ w) (hr : 1 ≤ r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hf : ComputableByReadOnceBP w f) :
    |biasedExpect ε f - 𝔼 x, f x| ≤
      2 * ε * (r : ℝ) ^ (w - 2) +
        2 * (n : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + ε) / 2) ^ (r - 1) := by
  obtain ⟨π, P, hP⟩ := hf
  have hf_eq : f = fun x ↦ signVal (P.eval (x ∘ π)) := funext fun x ↦ (hP x).symm
  rw [hf_eq, ← biasedExpect_zero,
    biasedExpect_comp_perm ε π (fun x ↦ signVal (P.eval x)),
    biasedExpect_comp_perm 0 π (fun x ↦ signVal (P.eval x))]
  have hsign : ∀ δ : ℝ,
      biasedExpect δ (fun x : Fin n → Bool ↦ signVal (P.eval x)) =
        1 - 2 * evalLayers ((List.ofFn P.step).map (·, (1 + δ) / 2)) (boolInd P.accept) P.start :=
    fun δ ↦ by
      have hpt : ∀ x : Fin n → Bool,
          signVal (P.eval x) = 1 - 2 * boolInd P.accept (P.finalState x) := fun x ↦ by
        rw [ReadOnceProgram.eval, boolInd]
        cases P.accept (P.finalState x) <;> norm_num [signVal]
      rw [biasedExpect_congr hpt, biasedExpect_sub, biasedExpect_const, biasedExpect_mul_left,
        biasedExpect_finalState_eq_evalLayers]
  have h0eq : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  rw [hsign ε, hsign 0, h0eq]
  have hdiff : 1 - 2 * evalLayers ((List.ofFn P.step).map (·, (1 + ε) / 2))
        (boolInd P.accept) P.start -
      (1 - 2 * evalLayers ((List.ofFn P.step).map (·, (1 / 2 : ℝ)))
        (boolInd P.accept) P.start) =
      (-2) * (evalLayers ((List.ofFn P.step).map (·, (1 + ε) / 2))
          (boolInd P.accept) P.start -
        evalLayers ((List.ofFn P.step).map (·, (1 / 2 : ℝ)))
          (boolInd P.accept) P.start) := by ring
  rw [hdiff, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have hbd := evalLayers_general_diff_le w hw hr hε0 hε1 (List.ofFn P.step) P.accept P.start
  rw [List.length_ofFn] at hbd
  linarith

/-- Two-sided-bias general-width read-once branching program coin theorem: for `w ≥ 2`, `r ≥ 1`,
and `|ε| ≤ 1`,
`|biasedExpect ε f - 𝔼 x, f x| ≤
  2 * |ε| * r ^ (w - 2) + 2 * n * (w - 2) * ((1 + |ε|) / 2) ^ (r - 1)`. -/
theorem readOnceBP_coin_bound_abs {n w r : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hw : 2 ≤ w) (hr : 1 ≤ r) (hε : |ε| ≤ 1)
    (hf : ComputableByReadOnceBP w f) :
    |biasedExpect ε f - 𝔼 x, f x| ≤
      2 * |ε| * (r : ℝ) ^ (w - 2) +
        2 * (n : ℝ) * ((w - 2 : ℕ) : ℝ) * ((1 + |ε|) / 2) ^ (r - 1) := by
  by_cases hε0 : 0 ≤ ε
  · rw [abs_of_nonneg hε0]
    exact readOnceBP_coin_bound hw hr hε0 (abs_le.mp hε).2 hf
  · rw [abs_of_neg (lt_of_not_ge hε0), ← neg_neg ε,
      biasedExpect_neg_eq_comp_not (-ε) f, neg_neg,
      ← expect_comp_add (fun _ ↦ true) f]
    exact readOnceBP_coin_bound hw hr (by linarith) (by linarith [(abs_le.mp hε).1])
      (hf.comp_add (fun _ ↦ true))

end GeneralWidthMain

end PaperLib.BooleanCircuit
