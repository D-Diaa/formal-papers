module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Beta.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Deformed Beta Random Walk in Random Environment (Beta-RWRE)

This module formalizes finite-horizon trajectories and quenched/annealed probability laws of the
deformed Beta random walk in a random environment (Beta-RWRE) on the negative integers.

Starting at `X_0 = -1`, at each step `t ∈ {0, …, T - 1}` from position `y ∈ {-t - 1, …, -1}`, the
walk stays at `y` with probability `B_{y, t}` and steps downward to `y - 1` with probability
`1 - B_{y, t}`, where the environment variables
`B_{y, t} ~ Beta(ψ_{-y} + θ_{t + 1}, φ_{-y - t - 1} - θ_{t + 1})` are mutually independent across
all reachable space-time sites `(y, t)`.

We establish:
* the finite trajectory space `BetaRWREPath T`, its equivalence with `Fin T → Bool`, cardinality
  `2 ^ T`, and position bounds `-t - 1 ≤ X_t ≤ -1`;
* the quenched path probability `betaRWREQuenchedProb` and measure `betaRWREQuenchedMeasure`,
  including normalization `∑ x, betaRWREQuenchedProb T B x = 1` for every environment `B`;
* the finite-horizon Beta environment measure `betaRWREEnvMeasure`, almost-sure `(0, 1)` bounds,
  and the annealed probability measure `betaRWREAnnealedMeasure` (together with its homogeneous
  specialization `betaRWREHomAnnealedMeasure`);
* exact one-step (`T = 1`) annealed stay and downward-step probabilities and concrete numerical
  witnesses.

All definitions and theorems are established under standard Lean axioms.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-! ### Finite-Horizon Trajectories on the Negative Integers -/

/-- A length-`T` trajectory `X_0, …, X_T` on the negative integers starting at `X_0 = -1` and
taking steps in `{0, -1}` at each time `t : Fin T`. -/
@[ext]
structure BetaRWREPath (T : ℕ) where
  /-- Position `X_t ∈ ℤ` at time `t : Fin (T + 1)`. -/
  pos : Fin (T + 1) → ℤ
  /-- Initial condition `X_0 = -1`. -/
  pos_zero : pos 0 = -1
  /-- Each step either stays at the current position or moves down by `1`. -/
  step : ∀ t : Fin T, pos t.succ = pos t.castSucc ∨ pos t.succ = pos t.castSucc - 1

namespace BetaRWREPath

/-- Every position along a `BetaRWREPath T` lies in `{-t - 1, …, -1}`. -/
theorem pos_bounds {T : ℕ} (x : BetaRWREPath T) (t : Fin (T + 1)) :
    -((t.val : ℤ) + 1) ≤ x.pos t ∧ x.pos t ≤ -1 := by
  have hgen : ∀ k (hk : k ≤ T),
      -((k : ℤ) + 1) ≤ x.pos ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        x.pos ⟨k, Nat.lt_succ_of_le hk⟩ ≤ -1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0, x.pos_zero]
      omega
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let tk : Fin T := ⟨k, hk⟩
      have hstep := x.step tk
      have hcast : tk.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsucc : tk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcast, hsucc] at hstep
      rcases hstep with h1 | h2 <;> push_cast <;> omega
  exact hgen t.val (Nat.le_of_lt_succ t.isLt)

theorem pos_le_neg_one {T : ℕ} (x : BetaRWREPath T) (t : Fin (T + 1)) : x.pos t ≤ -1 :=
  (x.pos_bounds t).2

theorem neg_succ_le_pos {T : ℕ} (x : BetaRWREPath T) (t : Fin (T + 1)) :
    -((t.val : ℤ) + 1) ≤ x.pos t :=
  (x.pos_bounds t).1

end BetaRWREPath

instance instDecidableEqBetaRWREPath (T : ℕ) : DecidableEq (BetaRWREPath T) :=
  fun a b ↦ decidable_of_iff (a.pos = b.pos) BetaRWREPath.ext_iff.symm

/-- Reconstruct a `BetaRWREPath T` from its sequence of stay (`true`) vs. down-step (`false`)
indicators `b : Fin T → Bool`. -/
@[expose]
def betaRWREPathOfSteps {T : ℕ} (b : Fin T → Bool) : BetaRWREPath T where
  pos t := -1 - ((Finset.univ.filter fun i : Fin T ↦ i.val < t.val ∧ b i = false).card : ℤ)
  pos_zero := by
    simp
  step t := by
    by_cases hb : b t = true
    · left
      have hset :
          (Finset.univ.filter fun i : Fin T ↦ i.val < t.succ.val ∧ b i = false) =
            (Finset.univ.filter fun i : Fin T ↦ i.val < t.castSucc.val ∧ b i = false) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hlt, hbi⟩
          refine ⟨?_, hbi⟩
          have hne : i ≠ t := fun heq ↦ by subst heq; rw [hb] at hbi; exact Bool.noConfusion hbi
          have hne_val : i.val ≠ t.val := fun h ↦ hne (Fin.ext h)
          omega
        · rintro ⟨hlt, hbi⟩
          exact ⟨by omega, hbi⟩
      rw [hset]
    · right
      have hbf : b t = false := Bool.eq_false_iff.mpr hb
      have hset :
          (Finset.univ.filter fun i : Fin T ↦ i.val < t.succ.val ∧ b i = false) =
            insert t (Finset.univ.filter fun i : Fin T ↦ i.val < t.castSucc.val ∧ b i = false) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hlt, hbi⟩
          by_cases heq : i = t
          · exact Or.inl heq
          · have hne_val : i.val ≠ t.val := fun h ↦ heq (Fin.ext h)
            exact Or.inr ⟨by omega, hbi⟩
        · rintro (rfl | ⟨hlt, hbi⟩)
          · exact ⟨by omega, hbf⟩
          · exact ⟨by omega, hbi⟩
      have hnotmem : t ∉ (Finset.univ.filter fun i : Fin T ↦
          i.val < t.castSucc.val ∧ b i = false) := by
        simp
      rw [hset, Finset.card_insert_of_notMem hnotmem]
      push_cast
      omega

theorem betaRWREPathOfSteps_pos {T : ℕ} (b : Fin T → Bool) (t : Fin (T + 1)) :
    (betaRWREPathOfSteps b).pos t =
      -1 - ((Finset.univ.filter fun i : Fin T ↦ i.val < t.val ∧ b i = false).card : ℤ) := by rfl

/-- Canonical equivalence between length-`T` Beta-RWRE trajectories and Boolean step sequences
`Fin T → Bool`, where `true` encodes staying put and `false` encodes stepping down by `1`. -/
def betaRWREPathEquiv (T : ℕ) : BetaRWREPath T ≃ (Fin T → Bool) where
  toFun x t := decide (x.pos t.succ = x.pos t.castSucc)
  invFun := betaRWREPathOfSteps
  left_inv x := by
    apply BetaRWREPath.ext
    funext t
    have hgen : ∀ k (hk : k ≤ T),
        (betaRWREPathOfSteps fun i : Fin T ↦ decide (x.pos i.succ = x.pos i.castSucc)).pos
          ⟨k, Nat.lt_succ_of_le hk⟩ = x.pos ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ : Fin (T + 1)) = 0 := rfl
        rw [h0, (betaRWREPathOfSteps _).pos_zero, x.pos_zero]
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        let tk : Fin T := ⟨k, hk⟩
        have hcast : tk.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
        have hsucc : tk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rw [← hsucc]
        rw [← hcast] at hprev
        rcases x.step tk with hstay | hdown
        · have hset :
              (Finset.univ.filter fun i : Fin T ↦
                i.val < tk.succ.val ∧ decide (x.pos i.succ = x.pos i.castSucc) = false) =
                (Finset.univ.filter fun i : Fin T ↦
                  i.val < tk.castSucc.val ∧ decide (x.pos i.succ = x.pos i.castSucc) = false) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
            constructor
            · rintro ⟨hlt, hdec⟩
              refine ⟨?_, hdec⟩
              have hne : i ≠ tk := fun heq ↦ by
                subst heq; simp [hstay] at hdec
              have hne_val : i.val ≠ tk.val := fun h ↦ hne (Fin.ext h)
              omega
            · rintro ⟨hlt, hdec⟩
              exact ⟨by omega, hdec⟩
          rw [betaRWREPathOfSteps_pos, hset, ← betaRWREPathOfSteps_pos, hprev, hstay]
        · have hnot : decide (x.pos tk.succ = x.pos tk.castSucc) = false := by
            rw [decide_eq_false_iff_not]; omega
          have hset :
              (Finset.univ.filter fun i : Fin T ↦
                i.val < tk.succ.val ∧ decide (x.pos i.succ = x.pos i.castSucc) = false) =
                insert tk (Finset.univ.filter fun i : Fin T ↦
                  i.val < tk.castSucc.val ∧ decide (x.pos i.succ = x.pos i.castSucc) = false) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.val_succ, Fin.val_castSucc]
            constructor
            · rintro ⟨hlt, hdec⟩
              by_cases heq : i = tk
              · exact Or.inl heq
              · have hne_val : i.val ≠ tk.val := fun h ↦ heq (Fin.ext h)
                exact Or.inr ⟨by omega, hdec⟩
            · rintro (rfl | ⟨hlt, hdec⟩)
              · exact ⟨by omega, hnot⟩
              · exact ⟨by omega, hdec⟩
          have hnotmem : tk ∉ (Finset.univ.filter fun i : Fin T ↦
              i.val < tk.castSucc.val ∧ decide (x.pos i.succ = x.pos i.castSucc) = false) := by
            simp
          rw [betaRWREPathOfSteps_pos, hset, Finset.card_insert_of_notMem hnotmem]
          rw [betaRWREPathOfSteps_pos] at hprev
          push_cast
          omega
    exact hgen t.val (Nat.le_of_lt_succ t.isLt)
  right_inv b := by
    funext t
    by_cases hb : b t = true
    · rw [hb, decide_eq_true_iff]
      simp only [betaRWREPathOfSteps_pos]
      have hset :
          (Finset.univ.filter fun i : Fin T ↦ i.val < t.succ.val ∧ b i = false) =
            (Finset.univ.filter fun i : Fin T ↦ i.val < t.castSucc.val ∧ b i = false) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hlt, hbi⟩
          refine ⟨?_, hbi⟩
          have hne : i ≠ t := fun heq ↦ by subst heq; rw [hb] at hbi; exact Bool.noConfusion hbi
          have hne_val : i.val ≠ t.val := fun h ↦ hne (Fin.ext h)
          omega
        · rintro ⟨hlt, hbi⟩
          exact ⟨by omega, hbi⟩
      rw [hset]
    · have hbf : b t = false := Bool.eq_false_iff.mpr hb
      rw [hbf, decide_eq_false_iff_not]
      simp only [betaRWREPathOfSteps_pos]
      have hset :
          (Finset.univ.filter fun i : Fin T ↦ i.val < t.succ.val ∧ b i = false) =
            insert t (Finset.univ.filter fun i : Fin T ↦ i.val < t.castSucc.val ∧ b i = false) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hlt, hbi⟩
          by_cases heq : i = t
          · exact Or.inl heq
          · have hne_val : i.val ≠ t.val := fun h ↦ heq (Fin.ext h)
            exact Or.inr ⟨by omega, hbi⟩
        · rintro (rfl | ⟨hlt, hbi⟩)
          · exact ⟨by omega, hbf⟩
          · exact ⟨by omega, hbi⟩
      have hnotmem : t ∉ (Finset.univ.filter fun i : Fin T ↦
          i.val < t.castSucc.val ∧ b i = false) := by
        simp
      rw [hset, Finset.card_insert_of_notMem hnotmem]
      push_cast
      omega

@[simp]
theorem betaRWREPathEquiv_apply {T : ℕ} (x : BetaRWREPath T) (t : Fin T) :
    betaRWREPathEquiv T x t = decide (x.pos t.succ = x.pos t.castSucc) := by rfl

@[simp]
theorem betaRWREPathEquiv_symm_apply {T : ℕ} (b : Fin T → Bool) :
    (betaRWREPathEquiv T).symm b = betaRWREPathOfSteps b := by rfl

instance instFintypeBetaRWREPath (T : ℕ) : Fintype (BetaRWREPath T) :=
  Fintype.ofEquiv (Fin T → Bool) (betaRWREPathEquiv T).symm

instance instNonemptyBetaRWREPath (T : ℕ) : Nonempty (BetaRWREPath T) :=
  ⟨betaRWREPathOfSteps fun _ ↦ true⟩

instance instMeasurableSpaceBetaRWREPath (T : ℕ) : MeasurableSpace (BetaRWREPath T) := ⊤

instance instDiscreteMeasurableSpaceBetaRWREPath (T : ℕ) :
    DiscreteMeasurableSpace (BetaRWREPath T) :=
  ⟨fun _ ↦ trivial⟩

/-- There are exactly `2 ^ T` trajectories in `BetaRWREPath T`. -/
theorem card_betaRWREPath (T : ℕ) : Fintype.card (BetaRWREPath T) = 2 ^ T := by
  rw [Fintype.card_congr (betaRWREPathEquiv T), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-! ### Quenched Path Probabilities and Measures -/

/-- Quenched probability of a length-`T` trajectory `x : BetaRWREPath T` in an environment
`B : ℤ → ℕ → ℝ`, where `B y t` is the stay probability at position `y` and time `t`. -/
def betaRWREQuenchedProb (T : ℕ) (B : ℤ → ℕ → ℝ) (x : BetaRWREPath T) : ℝ :=
  ∏ t : Fin T,
    if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
    else 1 - B (x.pos t.castSucc) t.val

theorem betaRWREQuenchedProb_def (T : ℕ) (B : ℤ → ℕ → ℝ) (x : BetaRWREPath T) :
    betaRWREQuenchedProb T B x =
      ∏ t : Fin T,
        if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
        else 1 - B (x.pos t.castSucc) t.val := by rfl

/-- Quenched path probabilities are nonnegative whenever `B y t ∈ [0, 1]` for all `(y, t)`. -/
theorem betaRWREQuenchedProb_nonneg {T : ℕ} {B : ℤ → ℕ → ℝ}
    (hB : ∀ y t, 0 ≤ B y t ∧ B y t ≤ 1) (x : BetaRWREPath T) :
    0 ≤ betaRWREQuenchedProb T B x := by
  rw [betaRWREQuenchedProb_def]
  refine Finset.prod_nonneg fun t _ ↦ ?_
  split_ifs
  · exact (hB _ _).1
  · linarith [(hB (x.pos t.castSucc) t.val).2]

/-- Quenched path probabilities are at most `1` whenever `B y t ∈ [0, 1]` for all `(y, t)`. -/
theorem betaRWREQuenchedProb_le_one {T : ℕ} {B : ℤ → ℕ → ℝ}
    (hB : ∀ y t, 0 ≤ B y t ∧ B y t ≤ 1) (x : BetaRWREPath T) :
    betaRWREQuenchedProb T B x ≤ 1 := by
  rw [betaRWREQuenchedProb_def]
  have hfactor : ∀ t : Fin T,
      0 ≤ (if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
        else 1 - B (x.pos t.castSucc) t.val) ∧
      (if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
        else 1 - B (x.pos t.castSucc) t.val) ≤ 1 := by
    intro t
    split_ifs
    · exact hB _ _
    · constructor <;> linarith [(hB (x.pos t.castSucc) t.val).1, (hB (x.pos t.castSucc) t.val).2]
  have hgen : ∀ s : Finset (Fin T),
      0 ≤ (∏ t ∈ s, if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
        else 1 - B (x.pos t.castSucc) t.val) ∧
      (∏ t ∈ s, if x.pos t.succ = x.pos t.castSucc then B (x.pos t.castSucc) t.val
        else 1 - B (x.pos t.castSucc) t.val) ≤ 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hfactor a
      exact ⟨mul_nonneg ha'.1 ih.1, by nlinarith [ha'.1, ha'.2, ih.1, ih.2]⟩
  exact (hgen Finset.univ).2

private def betaRWREPathSplitEquiv (T : ℕ) : BetaRWREPath (T + 1) ≃ BetaRWREPath T × Bool where
  toFun x :=
    (⟨fun t ↦ x.pos t.castSucc, x.pos_zero, fun t ↦ x.step t.castSucc⟩,
      decide (x.pos (Fin.last (T + 1)) = x.pos (Fin.last T).castSucc))
  invFun p :=
    { pos := Fin.snoc p.1.pos (if p.2 then p.1.pos (Fin.last T) else p.1.pos (Fin.last T) - 1)
      pos_zero := by
        have h0 : (0 : Fin (T + 2)) = (0 : Fin (T + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, p.1.pos_zero]
      step := fun t ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
        · have hsucc : i.castSucc.succ = i.succ.castSucc := rfl
          rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact p.1.step i }
  left_inv x := by
    apply BetaRWREPath.ext
    funext t
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [Fin.snoc_last]
      by_cases h : x.pos (Fin.last (T + 1)) = x.pos (Fin.last T).castSucc
      · simp [h]
      · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
        have hstep := x.step (Fin.last T)
        simp only [Fin.succ_last] at hstep
        rcases hstep with h1 | h2
        · exact (h h1).elim
        · exact h2.symm
    · simp only [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨x, b⟩
    apply Prod.ext
    · apply BetaRWREPath.ext
      funext t
      simp only [Fin.snoc_castSucc]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      cases b <;> simp

/-- For every environment `B : ℤ → ℕ → ℝ`, the quenched probabilities sum to `1` over all
trajectories of length `T`. -/
theorem sum_betaRWREQuenchedProb_eq_one (T : ℕ) (B : ℤ → ℕ → ℝ) :
    ∑ x : BetaRWREPath T, betaRWREQuenchedProb T B x = 1 := by
  induction T with
  | zero =>
    let x₀ : BetaRWREPath 0 := betaRWREPathOfSteps Fin.elim0
    have huniv : (Finset.univ : Finset (BetaRWREPath 0)) = {x₀} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply BetaRWREPath.ext
      funext t
      rw [Fin.eq_zero t, x.pos_zero, x₀.pos_zero]
    rw [huniv, Finset.sum_singleton, betaRWREQuenchedProb_def, Finset.univ_eq_empty,
      Finset.prod_empty]
  | succ T ih =>
    rw [← Equiv.sum_comp (betaRWREPathSplitEquiv T).symm, Fintype.sum_prod_type]
    have hterm : ∀ (x : BetaRWREPath T) (b : Bool),
        betaRWREQuenchedProb (T + 1) B ((betaRWREPathSplitEquiv T).symm (x, b)) =
          betaRWREQuenchedProb T B x *
            (if b then B (x.pos (Fin.last T)) T else 1 - B (x.pos (Fin.last T)) T) := by
      intro x b
      rw [betaRWREQuenchedProb_def, Fin.prod_univ_castSucc]
      congr 1
      · rw [betaRWREQuenchedProb_def]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hsucc : t.castSucc.succ = t.succ.castSucc := rfl
        simp only [betaRWREPathSplitEquiv, Equiv.coe_fn_symm_mk, hsucc, Fin.snoc_castSucc,
          Fin.val_castSucc]
      · simp only [betaRWREPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.succ_last,
          Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        cases b <;> simp
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool]
    simp [ih]

/-- Quenched probability measure on `BetaRWREPath T` for a fixed environment `B`. -/
noncomputable def betaRWREQuenchedMeasure (T : ℕ) (B : ℤ → ℕ → ℝ) : Measure (BetaRWREPath T) :=
  Measure.sum fun x ↦ ENNReal.ofReal (betaRWREQuenchedProb T B x) • Measure.dirac x

theorem betaRWREQuenchedMeasure_def (T : ℕ) (B : ℤ → ℕ → ℝ) :
    betaRWREQuenchedMeasure T B =
      Measure.sum fun x ↦ ENNReal.ofReal (betaRWREQuenchedProb T B x) • Measure.dirac x := by rfl

/-- When `B y t ∈ [0, 1]` everywhere, `betaRWREQuenchedMeasure T B` is a probability measure. -/
theorem isProbabilityMeasure_betaRWREQuenchedMeasure (T : ℕ) {B : ℤ → ℕ → ℝ}
    (hB : ∀ y t, 0 ≤ B y t ∧ B y t ≤ 1) :
    IsProbabilityMeasure (betaRWREQuenchedMeasure T B) := by
  constructor
  rw [betaRWREQuenchedMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ betaRWREQuenchedProb_nonneg hB x),
    sum_betaRWREQuenchedProb_eq_one, ENNReal.ofReal_one]

/-! ### Finite-Horizon Beta Environment and Annealed Law -/

/-- Reachable space-time site `(k, t)` with `0 ≤ k ≤ t < T`, indexing spatial position
`y = -(k + 1)` at time `t`. -/
abbrev BetaRWRESite (T : ℕ) := { p : Fin T × Fin T // p.1.val ≤ p.2.val }

/-- Single-site Beta distribution `Beta(ψ_{-y} + θ_{t + 1}, φ_{-y - t - 1} - θ_{t + 1})`
at reachable site `p = (k, t)` (where `y = -(k + 1)` and `-y - t - 1 = k - t ≤ 0`). -/
noncomputable def betaRWRESiteLaw (T : ℕ) (ψ φ θ : ℤ → ℝ) (p : BetaRWRESite T) : Measure ℝ :=
  betaMeasure
    (ψ ((p.1.1.val : ℤ) + 1) + θ ((p.1.2.val : ℤ) + 1))
    (φ ((p.1.1.val : ℤ) - (p.1.2.val : ℤ)) - θ ((p.1.2.val : ℤ) + 1))

theorem betaRWRESiteLaw_def (T : ℕ) (ψ φ θ : ℤ → ℝ) (p : BetaRWRESite T) :
    betaRWRESiteLaw T ψ φ θ p =
      betaMeasure
        (ψ ((p.1.1.val : ℤ) + 1) + θ ((p.1.2.val : ℤ) + 1))
        (φ ((p.1.1.val : ℤ) - (p.1.2.val : ℤ)) - θ ((p.1.2.val : ℤ) + 1)) := by rfl

/-- Product Beta environment measure on `BetaRWRESite T → ℝ` for the deformed Beta-RWRE. -/
noncomputable def betaRWREEnvMeasure (T : ℕ) (ψ φ θ : ℤ → ℝ) :
    Measure (BetaRWRESite T → ℝ) :=
  Measure.pi (betaRWRESiteLaw T ψ φ θ)

theorem betaRWREEnvMeasure_def (T : ℕ) (ψ φ θ : ℤ → ℝ) :
    betaRWREEnvMeasure T ψ φ θ = Measure.pi (betaRWRESiteLaw T ψ φ θ) := by rfl

/-- Extension of a finite-horizon site environment `B : BetaRWRESite T → ℝ` to all of `ℤ × ℕ`,
returning `1 / 2` outside the reachable triangle `-t - 1 ≤ y ≤ -1, t < T`. -/
noncomputable def betaRWREExtendEnv {T : ℕ} (B : BetaRWRESite T → ℝ) (y : ℤ) (t : ℕ) : ℝ :=
  if h : -((t : ℤ) + 1) ≤ y ∧ y ≤ -1 ∧ t < T then
    B ⟨(⟨(-y - 1).toNat, by omega⟩, ⟨t, h.2.2⟩), by dsimp; omega⟩
  else
    1 / 2

theorem betaRWREExtendEnv_def {T : ℕ} (B : BetaRWRESite T → ℝ) (y : ℤ) (t : ℕ) :
    betaRWREExtendEnv B y t =
      if h : -((t : ℤ) + 1) ≤ y ∧ y ≤ -1 ∧ t < T then
        B ⟨(⟨(-y - 1).toNat, by omega⟩, ⟨t, h.2.2⟩), by dsimp; omega⟩
      else
        1 / 2 := by rfl

theorem betaRWREExtendEnv_of_mem {T : ℕ} (B : BetaRWRESite T → ℝ) {y : ℤ} {t : ℕ}
    (h1 : -((t : ℤ) + 1) ≤ y) (h2 : y ≤ -1) (h3 : t < T) :
    betaRWREExtendEnv B y t =
      B ⟨(⟨(-y - 1).toNat, by omega⟩, ⟨t, h3⟩), by dsimp; omega⟩ := by
  simp only [betaRWREExtendEnv_def, h1, h2, h3, and_self, ↓reduceDIte]

theorem betaRWREExtendEnv_bounds {T : ℕ} {B : BetaRWRESite T → ℝ}
    (hB : ∀ p : BetaRWRESite T, 0 ≤ B p ∧ B p ≤ 1) (y : ℤ) (t : ℕ) :
    0 ≤ betaRWREExtendEnv B y t ∧ betaRWREExtendEnv B y t ≤ 1 := by
  rw [betaRWREExtendEnv_def]
  split_ifs with h
  · exact hB _
  · constructor <;> norm_num

private theorem measurable_betaRWREExtendEnv {T : ℕ} (y : ℤ) (t : ℕ) :
    Measurable fun B : BetaRWRESite T → ℝ ↦ betaRWREExtendEnv B y t := by
  simp only [betaRWREExtendEnv_def]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem measurable_betaRWREQuenchedProb_extend {T : ℕ} (x : BetaRWREPath T) :
    Measurable fun B : BetaRWRESite T → ℝ ↦
      betaRWREQuenchedProb T (betaRWREExtendEnv B) x := by
  simp only [betaRWREQuenchedProb_def]
  refine Finset.measurable_prod _ fun t _ ↦ ?_
  split_ifs
  · exact measurable_betaRWREExtendEnv _ _
  · exact measurable_const.sub (measurable_betaRWREExtendEnv _ _)

/-- Annealed probability of a length-`T` trajectory `x` in the deformed Beta-RWRE. -/
noncomputable def betaRWREAnnealedProb (T : ℕ) (ψ φ θ : ℤ → ℝ) (x : BetaRWREPath T) : ℝ :=
  ∫ B, betaRWREQuenchedProb T (betaRWREExtendEnv B) x ∂betaRWREEnvMeasure T ψ φ θ

theorem betaRWREAnnealedProb_def (T : ℕ) (ψ φ θ : ℤ → ℝ) (x : BetaRWREPath T) :
    betaRWREAnnealedProb T ψ φ θ x =
      ∫ B, betaRWREQuenchedProb T (betaRWREExtendEnv B) x ∂betaRWREEnvMeasure T ψ φ θ := by rfl

/-- Annealed probability measure on `BetaRWREPath T` for the deformed Beta-RWRE. -/
noncomputable def betaRWREAnnealedMeasure (T : ℕ) (ψ φ θ : ℤ → ℝ) :
    Measure (BetaRWREPath T) :=
  Measure.sum fun x ↦ ENNReal.ofReal (betaRWREAnnealedProb T ψ φ θ x) • Measure.dirac x

theorem betaRWREAnnealedMeasure_def (T : ℕ) (ψ φ θ : ℤ → ℝ) :
    betaRWREAnnealedMeasure T ψ φ θ =
      Measure.sum fun x ↦ ENNReal.ofReal (betaRWREAnnealedProb T ψ φ θ x) • Measure.dirac x := by
  rfl

/-- Under the positivity conditions `ψ_j + θ_i > 0` and `φ_{1 - j} - θ_i > 0` for all `i, j ≥ 1`,
each single-site Beta law is a probability measure. -/
theorem isProbabilityMeasure_betaRWRESiteLaw (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i)
    (p : BetaRWRESite T) :
    IsProbabilityMeasure (betaRWRESiteLaw T ψ φ θ p) := by
  rw [betaRWRESiteLaw_def]
  have h1 : 0 < ψ ((p.1.1.val : ℤ) + 1) + θ ((p.1.2.val : ℤ) + 1) :=
    hψ ((p.1.2.val : ℤ) + 1) ((p.1.1.val : ℤ) + 1) (by omega) (by omega)
  have h2 : 0 < φ ((p.1.1.val : ℤ) - (p.1.2.val : ℤ)) - θ ((p.1.2.val : ℤ) + 1) := by
    have hj : 1 ≤ (p.1.2.val : ℤ) - (p.1.1.val : ℤ) + 1 := by
      have hp := p.2
      omega
    have hsub : 1 - ((p.1.2.val : ℤ) - (p.1.1.val : ℤ) + 1) =
        (p.1.1.val : ℤ) - (p.1.2.val : ℤ) := by ring
    simpa [hsub] using hφ ((p.1.2.val : ℤ) + 1) ((p.1.2.val : ℤ) - (p.1.1.val : ℤ) + 1)
      (by omega) hj
  exact isProbabilityMeasureBeta h1 h2

/-- Under the parameter positivity conditions, `betaRWREEnvMeasure T ψ φ θ` is a probability
measure. -/
theorem isProbabilityMeasure_betaRWREEnvMeasure (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    IsProbabilityMeasure (betaRWREEnvMeasure T ψ φ θ) := by
  rw [betaRWREEnvMeasure_def]
  have : ∀ p : BetaRWRESite T, IsProbabilityMeasure (betaRWRESiteLaw T ψ φ θ p) :=
    fun p ↦ isProbabilityMeasure_betaRWRESiteLaw T hψ hφ p
  infer_instance

/-- Almost surely under `betaRWREEnvMeasure T ψ φ θ`, every reachable site variable lies strictly
in `(0, 1)`. -/
theorem ae_mem_Ioo_betaRWREEnvMeasure (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    ∀ᵐ B ∂betaRWREEnvMeasure T ψ φ θ, ∀ p : BetaRWRESite T, B p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaRWREEnvMeasure_def, ae_all_iff]
  have : ∀ p : BetaRWRESite T, IsProbabilityMeasure (betaRWRESiteLaw T ψ φ θ p) :=
    fun p ↦ isProbabilityMeasure_betaRWRESiteLaw T hψ hφ p
  intro p
  exact (measurePreserving_eval (betaRWRESiteLaw T ψ φ θ) p).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _)

/-- The quenched path probability is integrable under the Beta environment measure. -/
theorem integrable_betaRWREQuenchedProb (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i)
    (x : BetaRWREPath T) :
    Integrable (fun B ↦ betaRWREQuenchedProb T (betaRWREExtendEnv B) x)
      (betaRWREEnvMeasure T ψ φ θ) := by
  have : IsProbabilityMeasure (betaRWREEnvMeasure T ψ φ θ) :=
    isProbabilityMeasure_betaRWREEnvMeasure T hψ hφ
  refine Integrable.of_bound (measurable_betaRWREQuenchedProb_extend x).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Ioo_betaRWREEnvMeasure T hψ hφ] with B hB
  have hB01 : ∀ y t, 0 ≤ betaRWREExtendEnv B y t ∧ betaRWREExtendEnv B y t ≤ 1 :=
    betaRWREExtendEnv_bounds fun p ↦ ⟨(hB p).1.le, (hB p).2.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (betaRWREQuenchedProb_nonneg hB01 x)]
  exact betaRWREQuenchedProb_le_one hB01 x

/-- Every annealed path probability is nonnegative. -/
theorem betaRWREAnnealedProb_nonneg (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i)
    (x : BetaRWREPath T) :
    0 ≤ betaRWREAnnealedProb T ψ φ θ x := by
  rw [betaRWREAnnealedProb_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_Ioo_betaRWREEnvMeasure T hψ hφ] with B hB
  exact betaRWREQuenchedProb_nonneg
    (betaRWREExtendEnv_bounds fun p ↦ ⟨(hB p).1.le, (hB p).2.le⟩) x

/-- The annealed path probabilities sum to `1` over `BetaRWREPath T`. -/
theorem sum_betaRWREAnnealedProb_eq_one (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    ∑ x : BetaRWREPath T, betaRWREAnnealedProb T ψ φ θ x = 1 := by
  have : IsProbabilityMeasure (betaRWREEnvMeasure T ψ φ θ) :=
    isProbabilityMeasure_betaRWREEnvMeasure T hψ hφ
  simp only [betaRWREAnnealedProb_def]
  rw [← integral_finsetSum _ fun x _ ↦ integrable_betaRWREQuenchedProb T hψ hφ x]
  simp_rw [sum_betaRWREQuenchedProb_eq_one]
  rw [integral_const, probReal_univ, one_smul]

/-- Under the parameter positivity conditions, `betaRWREAnnealedMeasure T ψ φ θ` is a probability
measure. -/
theorem isProbabilityMeasure_betaRWREAnnealedMeasure (T : ℕ) {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    IsProbabilityMeasure (betaRWREAnnealedMeasure T ψ φ θ) := by
  constructor
  rw [betaRWREAnnealedMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ betaRWREAnnealedProb_nonneg T hψ hφ x),
    sum_betaRWREAnnealedProb_eq_one T hψ hφ, ENNReal.ofReal_one]

/-! ### Homogeneous Specialization `Beta(α, β)` -/

/-- Homogeneous `Beta(α, β)` environment measure (`ψ ≡ α`, `φ ≡ β`, `θ ≡ 0`). -/
noncomputable def betaRWREHomEnvMeasure (T : ℕ) (α β : ℝ) :
    Measure (BetaRWRESite T → ℝ) :=
  betaRWREEnvMeasure T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0)

theorem betaRWREHomEnvMeasure_def (T : ℕ) (α β : ℝ) :
    betaRWREHomEnvMeasure T α β =
      betaRWREEnvMeasure T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0) := by rfl

/-- Homogeneous annealed path probability for the `Beta(α, β)` random walk in random
environment. -/
noncomputable def betaRWREHomAnnealedProb (T : ℕ) (α β : ℝ) (x : BetaRWREPath T) : ℝ :=
  betaRWREAnnealedProb T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0) x

theorem betaRWREHomAnnealedProb_def (T : ℕ) (α β : ℝ) (x : BetaRWREPath T) :
    betaRWREHomAnnealedProb T α β x =
      betaRWREAnnealedProb T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0) x := by rfl

/-- Homogeneous annealed probability measure on `BetaRWREPath T` with `Beta(α, β)` environment. -/
noncomputable def betaRWREHomAnnealedMeasure (T : ℕ) (α β : ℝ) :
    Measure (BetaRWREPath T) :=
  betaRWREAnnealedMeasure T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0)

theorem betaRWREHomAnnealedMeasure_def (T : ℕ) (α β : ℝ) :
    betaRWREHomAnnealedMeasure T α β =
      betaRWREAnnealedMeasure T (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 0) := by rfl

theorem isProbabilityMeasure_betaRWREHomEnvMeasure (T : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaRWREHomEnvMeasure T α β) := by
  rw [betaRWREHomEnvMeasure_def]
  exact isProbabilityMeasure_betaRWREEnvMeasure T
    (fun _ _ _ _ ↦ by simpa using hα) (fun _ _ _ _ ↦ by simpa using hβ)

theorem isProbabilityMeasure_betaRWREHomAnnealedMeasure (T : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaRWREHomAnnealedMeasure T α β) := by
  rw [betaRWREHomAnnealedMeasure_def]
  exact isProbabilityMeasure_betaRWREAnnealedMeasure T
    (fun _ _ _ _ ↦ by simpa using hα) (fun _ _ _ _ ↦ by simpa using hβ)

/-! ### Exact One-Step (`T = 1`) Annealed Law and Concrete Witnesses -/

/-- The length-`1` trajectory staying at `-1`. -/
def betaRWREOneStepStay : BetaRWREPath 1 :=
  betaRWREPathOfSteps fun _ ↦ true

/-- The length-`1` trajectory stepping down from `-1` to `-2`. -/
def betaRWREOneStepDown : BetaRWREPath 1 :=
  betaRWREPathOfSteps fun _ ↦ false

@[simp]
theorem betaRWREOneStepStay_pos_zero : betaRWREOneStepStay.pos 0 = -1 :=
  betaRWREOneStepStay.pos_zero

@[simp]
theorem betaRWREOneStepStay_pos_one : betaRWREOneStepStay.pos (Fin.last 1) = -1 := by
  decide

@[simp]
theorem betaRWREOneStepDown_pos_zero : betaRWREOneStepDown.pos 0 = -1 :=
  betaRWREOneStepDown.pos_zero

@[simp]
theorem betaRWREOneStepDown_pos_one : betaRWREOneStepDown.pos (Fin.last 1) = -2 := by
  decide

/-- Exact one-step annealed probability of staying at `-1`:
`(ψ_1 + θ_1) / (ψ_1 + φ_0)`. -/
theorem betaRWREAnnealedProb_one_stay {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    betaRWREAnnealedProb 1 ψ φ θ betaRWREOneStepStay = (ψ 1 + θ 1) / (ψ 1 + φ 0) := by
  let p₀ : BetaRWRESite 1 := ⟨(0, 0), le_rfl⟩
  have : ∀ p : BetaRWRESite 1, IsProbabilityMeasure (betaRWRESiteLaw 1 ψ φ θ p) :=
    fun p ↦ isProbabilityMeasure_betaRWRESiteLaw 1 hψ hφ p
  have hfun : (fun B : BetaRWRESite 1 → ℝ ↦
      betaRWREQuenchedProb 1 (betaRWREExtendEnv B) betaRWREOneStepStay) = fun B ↦ B p₀ := by
    funext B
    rw [betaRWREQuenchedProb_def, Fin.prod_univ_one]
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h0, h1, betaRWREOneStepStay_pos_zero, betaRWREOneStepStay_pos_one]
    simp only [↓reduceIte]
    rw [betaRWREExtendEnv_of_mem B (by omega) (by omega) (by omega)]
    rfl
  rw [betaRWREAnnealedProb_def, hfun, betaRWREEnvMeasure_def]
  let _ : Unique (BetaRWRESite 1) :=
    ⟨⟨p₀⟩, fun q ↦ Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))⟩
  have hmp := MeasureTheory.measurePreserving_piUnique (betaRWRESiteLaw 1 ψ φ θ)
  have hint : ∫ B, B p₀ ∂Measure.pi (betaRWRESiteLaw 1 ψ φ θ) =
      ∫ x, x ∂betaRWRESiteLaw 1 ψ φ θ p₀ :=
    hmp.integral_comp' (g := fun x : ℝ ↦ x)
  rw [hint, betaRWRESiteLaw_def]
  have ha : 0 < ψ ((p₀.1.1.val : ℤ) + 1) + θ ((p₀.1.2.val : ℤ) + 1) :=
    hψ 1 1 le_rfl le_rfl
  have hb : 0 < φ ((p₀.1.1.val : ℤ) - (p₀.1.2.val : ℤ)) - θ ((p₀.1.2.val : ℤ) + 1) := by
    simpa using hφ 1 1 le_rfl le_rfl
  rw [TauCeti.Probability.integral_id_betaMeasure ha hb]
  simp only [p₀, Fin.val_zero, Nat.cast_zero, zero_add, sub_self]
  ring

/-- Exact one-step annealed probability of stepping down to `-2`:
`(φ_0 - θ_1) / (ψ_1 + φ_0)`. -/
theorem betaRWREAnnealedProb_one_down {ψ φ θ : ℤ → ℝ}
    (hψ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < ψ j + θ i)
    (hφ : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → 0 < φ (1 - j) - θ i) :
    betaRWREAnnealedProb 1 ψ φ θ betaRWREOneStepDown = (φ 0 - θ 1) / (ψ 1 + φ 0) := by
  have hsum := sum_betaRWREAnnealedProb_eq_one 1 hψ hφ
  have hne : betaRWREOneStepStay ≠ betaRWREOneStepDown := by
    intro h
    have h1 := congrArg (fun x : BetaRWREPath 1 ↦ x.pos (Fin.last 1)) h
    rw [betaRWREOneStepStay_pos_one, betaRWREOneStepDown_pos_one] at h1
    omega
  have huniv : (Finset.univ : Finset (BetaRWREPath 1)) =
      {betaRWREOneStepStay, betaRWREOneStepDown} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx := (betaRWREPathEquiv 1).symm_apply_apply x
    cases hb : betaRWREPathEquiv 1 x 0
    · right
      have hfun : betaRWREPathEquiv 1 x = fun _ ↦ false := by
        funext t; rw [Fin.eq_zero t]; exact hb
      rw [hfun] at hx
      exact hx.symm
    · left
      have hfun : betaRWREPathEquiv 1 x = fun _ ↦ true := by
        funext t; rw [Fin.eq_zero t]; exact hb
      rw [hfun] at hx
      exact hx.symm
  rw [huniv, Finset.sum_pair hne, betaRWREAnnealedProb_one_stay hψ hφ] at hsum
  have hpos : 0 < ψ 1 + φ 0 := by
    have h1 := hψ 1 1 le_rfl le_rfl
    have h2 : 0 < φ 0 - θ 1 := by simpa using hφ 1 1 le_rfl le_rfl
    linarith
  have hne0 : ψ 1 + φ 0 ≠ 0 := hpos.ne'
  field_simp at hsum ⊢
  linarith

/-- Exact one-step homogeneous `Beta(α, β)` annealed stay probability `α / (α + β)`. -/
theorem betaRWREHomAnnealedProb_one_stay {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaRWREHomAnnealedProb 1 α β betaRWREOneStepStay = α / (α + β) := by
  rw [betaRWREHomAnnealedProb_def,
    betaRWREAnnealedProb_one_stay (fun _ _ _ _ ↦ by simpa using hα)
      (fun _ _ _ _ ↦ by simpa using hβ)]
  simp

/-- Exact one-step homogeneous `Beta(α, β)` annealed downward-step probability `β / (α + β)`. -/
theorem betaRWREHomAnnealedProb_one_down {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaRWREHomAnnealedProb 1 α β betaRWREOneStepDown = β / (α + β) := by
  rw [betaRWREHomAnnealedProb_def,
    betaRWREAnnealedProb_one_down (fun _ _ _ _ ↦ by simpa using hα)
      (fun _ _ _ _ ↦ by simpa using hβ)]
  simp

/-- Concrete `T = 1`, `Beta(2, 3)` witness: there are `2` trajectories, the annealed stay
probability is `2 / 5`, the downward-step probability is `3 / 5`, and the annealed measure is a
probability measure. -/
theorem betaRWREHom_one_two_three_witness :
    Fintype.card (BetaRWREPath 1) = 2 ∧
      betaRWREHomAnnealedProb 1 2 3 betaRWREOneStepStay = 2 / 5 ∧
      betaRWREHomAnnealedProb 1 2 3 betaRWREOneStepDown = 3 / 5 ∧
      IsProbabilityMeasure (betaRWREHomAnnealedMeasure 1 2 3) := by
  refine ⟨by rw [card_betaRWREPath]; norm_num, ?_, ?_, ?_⟩
  · rw [betaRWREHomAnnealedProb_one_stay (by norm_num) (by norm_num)]; norm_num
  · rw [betaRWREHomAnnealedProb_one_down (by norm_num) (by norm_num)]; norm_num
  · exact isProbabilityMeasure_betaRWREHomAnnealedMeasure 1 (by norm_num) (by norm_num)

end ProbabilityTheory
