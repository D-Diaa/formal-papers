module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.DyckFdd
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import PaperLib.Probability.FunctionalLimit.WalkTightness
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tightness and Weak Convergence of Uniform Dyck Excursions

This module proves path-space tightness and full functional weak convergence of the uniform
Łukasiewicz/Dyck excursion laws `uniformDyckMeasure n` to `stdBrownianExcursionMeasure` on
`C(unitInterval, ℝ)`:

1. **Elementary binomial and bridge Radon–Nikodym bounds**: without Stirling's formula, pure
   `ℕ`-induction on central binomial coefficients shows
   `(n + 1).choose k * 2 ^ n ≤ 2 * (2 * n + 1).choose n` for all `n, k : ℕ`. Splitting each
   `ε ∈ bridgeWords n` into its length-`n` prefix and length-`(n + 1)` suffix yields the uniform
   Radon–Nikodym bound `≤ 2` for the first-half marginal of a uniform bridge against i.i.d.
   symmetric Bernoulli steps.
2. **Cycle-lemma and reversal oscillation transfer**: by the Raney–Kemperman–Vervaat cycle
   bijection (`lukasiewiczCycleEquiv`) and bridge reversal (`revWord`), large `δ`-oscillations of
   `dyckExcursion n w` are controlled by `3 * δ`-oscillations of the two half-bridges, yielding for
   all sufficiently large `n`:
   `(uniformDyckMeasure n : Measure _) {γ | η ≤ γ.modulusOfContinuity δ} ≤`
   `4 * (P.map (donskerWalk n X)) {γ | η / 8 ≤ γ.modulusOfContinuity (3 * δ)}`.
3. **Tightness and Prokhorov–Billingsley path convergence**: applying Donsker tightness
   (`forall_modulusOfContinuity_donskerWalk_le`) together with finite-prefix modulus control and
   `isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus` yields
   `isTightMeasureSet_range_uniformDyckMeasure`. Combining tightness with finite-dimensional
   convergence on the dense interior `Set.Ioo (0 : unitInterval) 1`
   (`tendsto_map_evalFinset_uniformDyckMeasure`) via
   `ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_fdd` proves
   `tendsto_uniformDyckMeasure`.

## Main declarations

* `ProbabilityTheory.isTightMeasureSet_range_uniformDyckMeasure`: path-space tightness of
  `Set.range fun n ↦ (uniformDyckMeasure n : Measure C(unitInterval, ℝ))`.
* `ProbabilityTheory.tendsto_uniformDyckMeasure`: weak convergence
  `Tendsto uniformDyckMeasure atTop (𝓝 stdBrownianExcursionMeasure)`.

## Tags

Dyck excursion, tightness, bridge Radon-Nikodym bound, Prokhorov theorem, Brownian excursion
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Elementary `ℕ` Binomial Inequalities (Zero Stirling) -/

private lemma add_one_mul_choose_eq (N k : ℕ) (hk : k ≤ N) :
    (N + 1) * N.choose k = (N + 1).choose (k + 1) * (k + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hk 1)
  rw [Nat.add_sub_add_right] at h2
  have hfac_pos : 0 < k.factorial * (N - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - k))
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  calc (N + 1) * N.choose k * (k.factorial * (N - k).factorial)
      = (N + 1) * (N.choose k * k.factorial * (N - k).factorial) := by ring
    _ = (N + 1) * N.factorial := by rw [h1]
    _ = (N + 1).factorial := (Nat.factorial_succ N).symm
    _ = (N + 1).choose (k + 1) * (k + 1).factorial * (N - k).factorial := h2.symm
    _ = (N + 1).choose (k + 1) * ((k + 1) * k.factorial) * (N - k).factorial := by
          rw [Nat.factorial_succ]
    _ = (N + 1).choose (k + 1) * (k + 1) * (k.factorial * (N - k).factorial) := by ring

private lemma mul_centralBinom_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
    add_one_mul_choose_eq (2 * m) m (by omega)
  have h2 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h3 : (2 * (m + 1)).choose (m + 1) =
      (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
  rw [h3, h2]
  nlinarith

private lemma centralBinom_sq_mul_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := mul_centralBinom_succ m
    have hmul : (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have hlhs :
          (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) =
            4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by
        have hsq : ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 =
            (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrec
        calc (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1))
            = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * m + 3) := by ring
          _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 * (2 * m + 3) := by rw [hsq]
          _ = 4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by ring
      have hrhs : (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) = 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by
        have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
        rw [hpow]; ring
      rw [hlhs, hrhs]
      have hcoef : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul_left _ ih).trans (Nat.mul_le_mul_right _ hcoef)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma four_pow_le_centralBinom_sq_mul (m : ℕ) :
    4 ^ (2 * m) ≤ ((2 * m).choose m) ^ 2 * (4 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := mul_centralBinom_succ m
    have hmul : (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) ≤
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1) + 1)) := by
      have hlhs : (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) = 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by
        have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
        rw [hpow]; ring
      have hrhs :
          (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1) + 1)) =
            4 * (2 * m + 1) ^ 2 * (4 * m + 5) * ((2 * m).choose m) ^ 2 := by
        have hsq : ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 =
            (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrec
        calc (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1) + 1))
            = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * m + 5) := by ring
          _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 * (4 * m + 5) := by rw [hsq]
          _ = 4 * (2 * m + 1) ^ 2 * (4 * m + 5) * ((2 * m).choose m) ^ 2 := by ring
      rw [hlhs, hrhs]
      have hstep : 16 * (m + 1) ^ 2 * 4 ^ (2 * m) ≤
          16 * (m + 1) ^ 2 * (((2 * m).choose m) ^ 2 * (4 * m + 1)) :=
        Nat.mul_le_mul_left _ ih
      have hcoef : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ 4 * (2 * m + 1) ^ 2 * (4 * m + 5) := by
        nlinarith
      calc 16 * (m + 1) ^ 2 * 4 ^ (2 * m)
          ≤ 16 * (m + 1) ^ 2 * (((2 * m).choose m) ^ 2 * (4 * m + 1)) := hstep
        _ = 16 * (m + 1) ^ 2 * (4 * m + 1) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 4 * (2 * m + 1) ^ 2 * (4 * m + 5) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hcoef
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma choose_sq_mul_le_four_pow (N k : ℕ) :
    (N.choose k) ^ 2 * (N + 1) ≤ 4 ^ N := by
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hmid : (2 * m).choose k ≤ (2 * m).choose m := by
      have h := Nat.choose_le_middle k (2 * m)
      rwa [show 2 * m / 2 = m by omega] at h
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmid 2)).trans (centralBinom_sq_mul_le m)
  · have hmid : (2 * m + 1).choose k ≤ (2 * m + 1).choose m := by
      have h := Nat.choose_le_middle k (2 * m + 1)
      rwa [show (2 * m + 1) / 2 = m by omega] at h
    have h2 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [heq, Nat.choose_succ_succ, ← hsym]; ring
    have h4 : 4 * (((2 * m + 1).choose k) ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * (((2 * m + 1).choose k) ^ 2 * (2 * m + 1 + 1))
          ≤ 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 2)) := by
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmid 2))
        _ = (2 * (2 * m + 1).choose m) ^ 2 * (2 * m + 2) := by ring
        _ = ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * m + 2) := by rw [h2]
        _ ≤ ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := centralBinom_sq_mul_le (m + 1)
        _ = 4 * 4 ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, mul_comm]
    exact Nat.le_of_mul_le_mul_left h4 (by omega)

private lemma choose_succ_mul_two_pow_le (n k : ℕ) :
    (n + 1).choose k * 2 ^ n ≤ 2 * (2 * n + 1).choose n := by
  have h2 : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
    have hsym : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ, ← hsym]; ring
  have hsq_mul :
      4 * (((n + 1).choose k * 2 ^ n) ^ 2 * (n + 2)) ≤
        4 * ((2 * (2 * n + 1).choose n) ^ 2 * (n + 2)) := by
    have hpow1 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow2 : 4 * (4 ^ (n + 1) * 4 ^ n) = 4 ^ (2 * (n + 1)) := by
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    calc 4 * (((n + 1).choose k * 2 ^ n) ^ 2 * (n + 2))
        = 4 * (((n + 1).choose k) ^ 2 * (n + 1 + 1) * (2 ^ n) ^ 2) := by ring
      _ ≤ 4 * (4 ^ (n + 1) * 4 ^ n) := by
          rw [hpow1]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (choose_sq_mul_le_four_pow (n + 1) k))
      _ = 4 ^ (2 * (n + 1)) := hpow2
      _ ≤ ((2 * (n + 1)).choose (n + 1)) ^ 2 * (4 * (n + 1) + 1) :=
          four_pow_le_centralBinom_sq_mul (n + 1)
      _ ≤ ((2 * (n + 1)).choose (n + 1)) ^ 2 * (4 * (n + 2)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 4 * ((2 * (2 * n + 1).choose n) ^ 2 * (n + 2)) := by rw [h2]; ring
  have hsq : ((n + 1).choose k * 2 ^ n) ^ 2 ≤ (2 * (2 * n + 1).choose n) ^ 2 :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_of_mul_le_mul_left hsq_mul (by omega)) (by omega : 0 < n + 2)
  nlinarith

/-! ### 2. Prefix Radon–Nikodym Bound and Reversal Involution on `bridgeWords n` -/

private def prefixWord (n : ℕ) (ε : Fin (2 * n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ ε ⟨i.val, by omega⟩

private def suffixWord (n : ℕ) (ε : Fin (2 * n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun j ↦ ε ⟨n + j.val, by omega⟩

private lemma binaryWalkPos_prefixWord {n : ℕ} (ε : Fin (2 * n + 1) → Bool) {k : ℕ}
    (hk : k ≤ n) :
    binaryWalkPos 0 ε k = binaryWalkPos 0 (prefixWord n ε) k := by
  induction k with
  | zero => simp [binaryWalkPos_zero]
  | succ k ih =>
    rw [binaryWalkPos_succ_of_lt 0 ε (by omega),
      binaryWalkPos_succ_of_lt 0 (prefixWord n ε) (by omega), ih (by omega)]
    rfl

private lemma binaryWalkPos_split_prefix_suffix {n : ℕ} (ε : Fin (2 * n + 1) → Bool) :
    binaryWalkPos 0 ε (2 * n + 1) =
      binaryWalkPos 0 (prefixWord n ε) n + binaryWalkPos 0 (suffixWord n ε) (n + 1) := by
  suffices h : ∀ m ≤ n + 1,
      binaryWalkPos 0 ε (n + m) =
        binaryWalkPos 0 (prefixWord n ε) n + binaryWalkPos 0 (suffixWord n ε) m by
    simpa [show n + (n + 1) = 2 * n + 1 by omega] using h (n + 1) le_rfl
  intro m hm
  induction m with
  | zero => simp [binaryWalkPos_zero, binaryWalkPos_prefixWord ε le_rfl]
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega,
      binaryWalkPos_succ_of_lt 0 ε (by omega),
      binaryWalkPos_succ_of_lt 0 (suffixWord n ε) (by omega), ih (by omega), add_assoc]
    rfl

private lemma card_bridgeWords_filter_prefix_eq_le (n : ℕ) (v : Fin n → Bool) :
    ((bridgeWords n).filter fun ε ↦ prefixWord n ε = v).card * 2 ^ n ≤
      2 * (2 * n + 1).choose n := by
  let S : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter fun u ↦ binaryWalkPos 0 u (n + 1) = -1 - binaryWalkPos 0 v n
  have hcard_eq : ((bridgeWords n).filter fun ε ↦ prefixWord n ε = v).card = S.card := by
    refine Finset.card_bij (fun ε _ ↦ suffixWord n ε) ?_ ?_ ?_
    · intro ε hε
      rcases Finset.mem_filter.mp hε with ⟨hbr, hpre⟩
      rw [mem_bridgeWords, binaryWalkPos_split_prefix_suffix, hpre] at hbr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro ε₁ hε₁ ε₂ hε₂ hsuf
      have hpre1 := (Finset.mem_filter.mp hε₁).right
      have hpre2 := (Finset.mem_filter.mp hε₂).right
      funext i
      by_cases hi : i.val < n
      · have := congrFun (hpre1.trans hpre2.symm) ⟨i.val, hi⟩
        simpa [prefixWord] using this
      · have := congrFun hsuf ⟨i.val - n, by omega⟩
        simpa [suffixWord, show n + (i.val - n) = i.val by omega] using this
    · intro u hu
      let ε : Fin (2 * n + 1) → Bool := fun i ↦
        if h : i.val < n then v ⟨i.val, h⟩ else u ⟨i.val - n, by omega⟩
      have hpre : prefixWord n ε = v := by
        funext i; simp [prefixWord, ε, i.isLt]
      have hsuf : suffixWord n ε = u := by
        funext j
        have hnot : ¬ (n + j.val < n) := by omega
        simp [suffixWord, ε, hnot]
      refine ⟨ε, ?_, hsuf⟩
      refine Finset.mem_filter.mpr ⟨?_, hpre⟩
      rw [mem_bridgeWords, binaryWalkPos_split_prefix_suffix, hpre, hsuf]
      have hu' := (Finset.mem_filter.mp hu).right
      omega
  rw [hcard_eq]
  rcases S.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · simp [hemp]
  · have hu₀_eq := (Finset.mem_filter.mp hu₀).right
    set k : ℕ := (Finset.univ.filter fun j : Fin (n + 1) ↦ u₀ j = true).card
    have hval : -1 - binaryWalkPos 0 v n = 2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ) := by
      have hend := binaryWalkPos_end 0 u₀
      rw [zero_add] at hend
      omega
    have hScard : S.card = (n + 1).choose k := by
      simpa only [S, hval] using card_filter_binaryWalkPos_end_eq (n + 1) k
    rw [hScard]
    exact choose_succ_mul_two_pow_le n k

private lemma card_bridgeWords_filter_prefix_mem_le (n : ℕ) (A : Finset (Fin n → Bool)) :
    ((bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A).card * 2 ^ n ≤
      2 * A.card * (2 * n + 1).choose n := by
  let B : Finset (Fin (2 * n + 1) → Bool) := (bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A
  have hcard : B.card = ∑ v ∈ A, (B.filter fun ε ↦ prefixWord n ε = v).card :=
    Finset.card_eq_sum_card_fiberwise (f := prefixWord n) (s := B) (t := A)
      (fun ε hε ↦ (Finset.mem_filter.mp hε).right)
  have hfib : ∀ v ∈ A, (B.filter fun ε ↦ prefixWord n ε = v) =
      (bridgeWords n).filter fun ε ↦ prefixWord n ε = v := fun v hv ↦ by
    ext ε
    simp only [B, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hbr, _⟩, heq⟩; exact ⟨hbr, heq⟩
    · rintro ⟨hbr, heq⟩; exact ⟨⟨hbr, heq.symm ▸ hv⟩, heq⟩
  calc B.card * 2 ^ n
      = (∑ v ∈ A, ((bridgeWords n).filter fun ε ↦ prefixWord n ε = v).card) * 2 ^ n := by
        rw [hcard]
        congr 1
        exact Finset.sum_congr rfl fun v hv ↦ by rw [hfib v hv]
    _ = ∑ v ∈ A, ((bridgeWords n).filter fun ε ↦ prefixWord n ε = v).card * 2 ^ n :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _v ∈ A, (2 * (2 * n + 1).choose n) :=
        Finset.sum_le_sum fun v _ ↦ card_bridgeWords_filter_prefix_eq_le n v
    _ = 2 * A.card * (2 * n + 1).choose n := by
        rw [Finset.sum_const, smul_eq_mul]; ring

private def revWord {n : ℕ} (ε : Fin (2 * n + 1) → Bool) : Fin (2 * n + 1) → Bool :=
  fun i ↦ ε ⟨2 * n - i.val, by omega⟩

private lemma revWord_involutive {n : ℕ} (ε : Fin (2 * n + 1) → Bool) :
    revWord (revWord ε) = ε := by
  funext i
  simp only [revWord]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private lemma binaryWalkPos_revWord {n : ℕ} (ε : Fin (2 * n + 1) → Bool) {k : ℕ}
    (hk : k ≤ 2 * n + 1) :
    binaryWalkPos 0 (revWord ε) k =
      binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε (2 * n + 1 - k) := by
  induction k with
  | zero => simp [binaryWalkPos_zero]
  | succ k ih =>
    rw [binaryWalkPos_succ_of_lt 0 (revWord ε) (by omega), ih (by omega)]
    have hstep :
        binaryWalkPos 0 ε (2 * n + 1 - k) =
          binaryWalkPos 0 ε (2 * n + 1 - (k + 1)) +
            binaryStep (ε ⟨2 * n - k, by omega⟩) := by
      have heq : 2 * n + 1 - k = (2 * n + 1 - (k + 1)) + 1 := by omega
      rw [heq, binaryWalkPos_succ_of_lt 0 ε (by omega)]
      congr 2
      congr 1
      exact Fin.ext (by dsimp only; omega)
    dsimp only [revWord]
    omega

private lemma revWord_mem_bridgeWords {n : ℕ} {ε : Fin (2 * n + 1) → Bool}
    (hε : ε ∈ bridgeWords n) : revWord ε ∈ bridgeWords n := by
  rw [mem_bridgeWords, binaryWalkPos_revWord ε le_rfl, Nat.sub_self, binaryWalkPos_zero, sub_zero]
  exact mem_bridgeWords.mp hε

/-! ### 3. Oscillation Transfer from Dyck Excursions to Half-Bridge Prefixes -/

private def badPrefix (n h : ℕ) (B : ℝ) (v : Fin n → Bool) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ b - a ≤ h ∧
    B ≤ |(binaryWalkPos 0 v b - binaryWalkPos 0 v a : ℝ)|

private lemma abs_sub_binaryWalkPos_lt_of_not_badPrefix {n h : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ε : Fin (2 * n + 1) → Bool} (_hε : ε ∈ bridgeWords n)
    (h1 : ¬ badPrefix n h B (prefixWord n ε))
    (h2 : ¬ badPrefix n h B (prefixWord n (revWord ε)))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 * n + 1) (hd : k - j ≤ h) :
    |(binaryWalkPos 0 ε k - binaryWalkPos 0 ε j : ℝ)| < 2 * B + 1 := by
  have hlt1 : ∀ a b : ℕ, a ≤ b → b ≤ n → b - a ≤ h →
      |(binaryWalkPos 0 ε b - binaryWalkPos 0 ε a : ℝ)| < B := by
    intro a b hab hbn hba
    by_contra hge
    apply h1
    refine ⟨a, b, hab, hbn, hba, ?_⟩
    rw [← binaryWalkPos_prefixWord ε (hab.trans hbn), ← binaryWalkPos_prefixWord ε hbn]
    exact le_of_not_gt hge
  have hlt2 : ∀ a b : ℕ, n + 1 ≤ a → a ≤ b → b ≤ 2 * n + 1 → b - a ≤ h →
      |(binaryWalkPos 0 ε b - binaryWalkPos 0 ε a : ℝ)| < B := by
    intro a b hna hab hb hba
    set a' : ℕ := 2 * n + 1 - b
    set b' : ℕ := 2 * n + 1 - a
    have ha'b' : a' ≤ b' := by omega
    have hb'n : b' ≤ n := by omega
    have hdiff : b' - a' ≤ h := by omega
    have hrev_a' := binaryWalkPos_revWord ε (by omega : a' ≤ 2 * n + 1)
    have hrev_b' := binaryWalkPos_revWord ε (by omega : b' ≤ 2 * n + 1)
    have hsub_a : 2 * n + 1 - a' = b := by omega
    have hsub_b : 2 * n + 1 - b' = a := by omega
    rw [hsub_a] at hrev_a'
    rw [hsub_b] at hrev_b'
    have hwalk_eq :
        binaryWalkPos 0 ε b - binaryWalkPos 0 ε a =
          binaryWalkPos 0 (revWord ε) b' - binaryWalkPos 0 (revWord ε) a' := by
      rw [hrev_b', hrev_a']; ring
    by_contra hge
    apply h2
    refine ⟨a', b', ha'b', hb'n, hdiff, ?_⟩
    rw [← binaryWalkPos_prefixWord (revWord ε) (ha'b'.trans hb'n),
      ← binaryWalkPos_prefixWord (revWord ε) hb'n]
    have habs_eq :
        |(binaryWalkPos 0 (revWord ε) b' - binaryWalkPos 0 (revWord ε) a' : ℝ)| =
          |(binaryWalkPos 0 ε b - binaryWalkPos 0 ε a : ℝ)| := by
      have hcast :
          (binaryWalkPos 0 ε b - binaryWalkPos 0 ε a : ℝ) =
            (binaryWalkPos 0 (revWord ε) b' - binaryWalkPos 0 (revWord ε) a' : ℝ) := by
        exact_mod_cast hwalk_eq
      rw [hcast]
    rw [habs_eq]
    exact le_of_not_gt hge
  by_cases hkn : k ≤ n
  · linarith [hlt1 j k hjk hkn hd]
  · by_cases hjn : n + 1 ≤ j
    · linarith [hlt2 j k hjn hjk hk hd]
    · have h1' := hlt1 j n (by omega) le_rfl (by omega)
      have h2' := hlt2 (n + 1) k le_rfl (by omega) hk (by omega)
      have hmid : |(binaryWalkPos 0 ε (n + 1) - binaryWalkPos 0 ε n : ℝ)| = 1 := by
        rw [binaryWalkPos_succ_of_lt 0 ε (by omega), Int.cast_add, add_sub_cancel_left]
        exact_mod_cast abs_binaryStep (ε ⟨n, by omega⟩)
      have hdecomp :
          (binaryWalkPos 0 ε k - binaryWalkPos 0 ε j : ℝ) =
            ((binaryWalkPos 0 ε k - binaryWalkPos 0 ε (n + 1) : ℝ) +
              (binaryWalkPos 0 ε (n + 1) - binaryWalkPos 0 ε n : ℝ)) +
            (binaryWalkPos 0 ε n - binaryWalkPos 0 ε j : ℝ) := by ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((binaryWalkPos 0 ε k - binaryWalkPos 0 ε (n + 1) : ℝ) +
          (binaryWalkPos 0 ε (n + 1) - binaryWalkPos 0 ε n : ℝ))
        (binaryWalkPos 0 ε n - binaryWalkPos 0 ε j : ℝ)
      have htri2 := abs_add_le
        (binaryWalkPos 0 ε k - binaryWalkPos 0 ε (n + 1) : ℝ)
        (binaryWalkPos 0 ε (n + 1) - binaryWalkPos 0 ε n : ℝ)
      linarith

private lemma abs_sub_binaryWalkPos_cyclicShift_lt {n h : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ε : Fin (2 * n + 1) → Bool} (hε : ε ∈ bridgeWords n)
    (h1 : ¬ badPrefix n h B (prefixWord n ε))
    (h2 : ¬ badPrefix n h B (prefixWord n (revWord ε)))
    (r : Fin (2 * n + 1)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 * n) (hd : k - j ≤ h) :
    |(binaryWalkPos 0 (cyclicShiftWord r ε) k -
        binaryWalkPos 0 (cyclicShiftWord r ε) j : ℝ)| < 4 * B + 2 := by
  have hj_le : j ≤ 2 * n + 1 := by omega
  have hk_le : k ≤ 2 * n + 1 := by omega
  rw [binaryWalkPos_cyclicShiftWord r ε hk_le, binaryWalkPos_cyclicShiftWord r ε hj_le]
  by_cases hkr : k + r.val ≤ 2 * n + 1
  · have hjr : j + r.val ≤ 2 * n + 1 := by omega
    simp only [hkr, hjr, ↓reduceIte]
    have heq :
        ((binaryWalkPos 0 ε (k + r.val) - binaryWalkPos 0 ε r.val : ℤ) : ℝ) -
          ((binaryWalkPos 0 ε (j + r.val) - binaryWalkPos 0 ε r.val : ℤ) : ℝ) =
        (binaryWalkPos 0 ε (k + r.val) - binaryWalkPos 0 ε (j + r.val) : ℝ) := by push_cast; ring
    rw [heq]
    have hb := abs_sub_binaryWalkPos_lt_of_not_badPrefix hB hε h1 h2
      (by omega : j + r.val ≤ k + r.val) hkr (by omega)
    linarith
  · by_cases hjr : j + r.val ≤ 2 * n + 1
    · simp only [hkr, hjr, ↓reduceIte]
      have heq :
          ((binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε r.val +
              binaryWalkPos 0 ε (k + r.val - (2 * n + 1)) : ℤ) : ℝ) -
            ((binaryWalkPos 0 ε (j + r.val) - binaryWalkPos 0 ε r.val : ℤ) : ℝ) =
          (binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε (j + r.val) : ℝ) +
            (binaryWalkPos 0 ε (k + r.val - (2 * n + 1)) - binaryWalkPos 0 ε 0 : ℝ) := by
        rw [binaryWalkPos_zero]; push_cast; ring
      rw [heq]
      have hb1 := abs_sub_binaryWalkPos_lt_of_not_badPrefix hB hε h1 h2
        hjr le_rfl (by omega)
      have hb2 := abs_sub_binaryWalkPos_lt_of_not_badPrefix hB hε h1 h2
        (Nat.zero_le _) (by omega : k + r.val - (2 * n + 1) ≤ 2 * n + 1) (by omega)
      linarith [abs_add_le
        (binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε (j + r.val) : ℝ)
        (binaryWalkPos 0 ε (k + r.val - (2 * n + 1)) - binaryWalkPos 0 ε 0 : ℝ)]
    · simp only [hkr, hjr, ↓reduceIte]
      have heq :
          ((binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε r.val +
              binaryWalkPos 0 ε (k + r.val - (2 * n + 1)) : ℤ) : ℝ) -
            ((binaryWalkPos 0 ε (2 * n + 1) - binaryWalkPos 0 ε r.val +
              binaryWalkPos 0 ε (j + r.val - (2 * n + 1)) : ℤ) : ℝ) =
          (binaryWalkPos 0 ε (k + r.val - (2 * n + 1)) -
            binaryWalkPos 0 ε (j + r.val - (2 * n + 1)) : ℝ) := by push_cast; ring
      rw [heq]
      have hb := abs_sub_binaryWalkPos_lt_of_not_badPrefix hB hε h1 h2
        (by omega : j + r.val - (2 * n + 1) ≤ k + r.val - (2 * n + 1))
        (by omega : k + r.val - (2 * n + 1) ≤ 2 * n + 1) (by omega)
      linarith

private lemma modulusOfContinuity_dyckExcursion_lt {n : ℕ} (hn : 1 ≤ n)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hbig : 8 < η * Real.sqrt (2 * (n : ℝ)))
    {ε : Fin (2 * n + 1) → Bool} (hε : ε ∈ bridgeWords n) (r : Fin (2 * n + 1))
    (h1 : ¬ badPrefix n (⌊2 * (n : ℝ) * δ⌋₊ + 1) (η * Real.sqrt (2 * (n : ℝ)) / 8)
      (prefixWord n ε))
    (h2 : ¬ badPrefix n (⌊2 * (n : ℝ) * δ⌋₊ + 1) (η * Real.sqrt (2 * (n : ℝ)) / 8)
      (prefixWord n (revWord ε))) :
    (dyckExcursion n (cyclicShiftWord r ε)).modulusOfContinuity δ < η := by
  set w := cyclicShiftWord r ε
  set h := ⌊2 * (n : ℝ) * δ⌋₊ + 1
  set B := η * Real.sqrt (2 * (n : ℝ)) / 8
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * n))
  have hB : 0 ≤ B := by positivity
  obtain ⟨s, t, hst, hmod⟩ :=
    (dyckExcursion n w).exists_dist_eq_modulusOfContinuity hδ.le
  rw [← hmod, Real.dist_eq]
  set j := ⌊2 * (n : ℝ) * (s : ℝ)⌋₊
  set k := ⌊2 * (n : ℝ) * (t : ℝ)⌋₊
  have hj_le : j ≤ 2 * n := by
    rw [← Nat.cast_le (α := ℝ)]
    calc (j : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) s.property.left)
      _ ≤ 2 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left s.property.right (by positivity)
      _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hk_le : k ≤ 2 * n := by
    rw [← Nat.cast_le (α := ℝ)]
    calc (k : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) t.property.left)
      _ ≤ 2 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.property.right (by positivity)
      _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hdist_st : |(s : ℝ) - (t : ℝ)| ≤ δ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hst
  have hdiff_walk : |(binaryWalkPos 0 w k - binaryWalkPos 0 w j : ℝ)| < 4 * B + 2 := by
    have hfl_s_le : (j : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) s.property.left)
    have hfl_s_lt : 2 * (n : ℝ) * (s : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_t_le : (k : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) t.property.left)
    have hfl_t_lt : 2 * (n : ℝ) * (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_δ : 2 * (n : ℝ) * δ < (⌊2 * (n : ℝ) * δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rcases le_total j k with hjk | hkj
    · have hkj_le : k - j ≤ h := by
        have h1' : (k : ℝ) - (j : ℝ) < (h : ℝ) + 1 := by
          have : (t : ℝ) - (s : ℝ) ≤ δ := by linarith [(abs_le.mp hdist_st).left]
          have : 2 * (n : ℝ) * (t : ℝ) - 2 * (n : ℝ) * (s : ℝ) ≤ 2 * (n : ℝ) * δ := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have : (h : ℝ) = (⌊2 * (n : ℝ) * δ⌋₊ : ℝ) + 1 := by dsimp [h]; push_cast; ring
          linarith
        have hlt_nat : k - j < h + 1 := by
          exact_mod_cast (by rw [Nat.cast_sub hjk]; push_cast; linarith :
            ((k - j : ℕ) : ℝ) < ((h + 1 : ℕ) : ℝ))
        omega
      exact abs_sub_binaryWalkPos_cyclicShift_lt hB hε h1 h2 r hjk hk_le hkj_le
    · have hjk_le : j - k ≤ h := by
        have h1' : (j : ℝ) - (k : ℝ) < (h : ℝ) + 1 := by
          have : (s : ℝ) - (t : ℝ) ≤ δ := by linarith [(abs_le.mp hdist_st).right]
          have : 2 * (n : ℝ) * (s : ℝ) - 2 * (n : ℝ) * (t : ℝ) ≤ 2 * (n : ℝ) * δ := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have : (h : ℝ) = (⌊2 * (n : ℝ) * δ⌋₊ : ℝ) + 1 := by dsimp [h]; push_cast; ring
          linarith
        have hlt_nat : j - k < h + 1 := by
          exact_mod_cast (by rw [Nat.cast_sub hkj]; push_cast; linarith :
            ((j - k : ℕ) : ℝ) < ((h + 1 : ℕ) : ℝ))
        omega
      rw [abs_sub_comm]
      exact abs_sub_binaryWalkPos_cyclicShift_lt hB hε h1 h2 r hkj hj_le hjk_le
  have hs_err := abs_dyckExcursion_sub_walk_le hn w s
  have ht_err := abs_dyckExcursion_sub_walk_le hn w t
  have hsplit :
      dyckExcursion n w s - dyckExcursion n w t =
        (dyckExcursion n w s - (binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ))) -
          (dyckExcursion n w t - (binaryWalkPos 0 w k : ℝ) / Real.sqrt (2 * (n : ℝ))) -
          (binaryWalkPos 0 w k - binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ)) := by ring
  rw [hsplit]
  have htri1 := abs_sub
    ((dyckExcursion n w s - (binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ))) -
      (dyckExcursion n w t - (binaryWalkPos 0 w k : ℝ) / Real.sqrt (2 * (n : ℝ))))
    ((binaryWalkPos 0 w k - binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ)))
  have htri2 := abs_sub
    (dyckExcursion n w s - (binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ)))
    (dyckExcursion n w t - (binaryWalkPos 0 w k : ℝ) / Real.sqrt (2 * (n : ℝ)))
  have hdiv :
      |(binaryWalkPos 0 w k - binaryWalkPos 0 w j : ℝ) / Real.sqrt (2 * (n : ℝ))| <
        (4 * B + 2) / Real.sqrt (2 * (n : ℝ)) := by
    rw [abs_div, abs_of_pos hsq_pos]
    exact div_lt_div_of_pos_right hdiff_walk hsq_pos
  have hfinal :
      1 / Real.sqrt (2 * (n : ℝ)) + 1 / Real.sqrt (2 * (n : ℝ)) +
        (4 * B + 2) / Real.sqrt (2 * (n : ℝ)) < η := by
    have heq :
        1 / Real.sqrt (2 * (n : ℝ)) + 1 / Real.sqrt (2 * (n : ℝ)) +
          (4 * B + 2) / Real.sqrt (2 * (n : ℝ)) =
        η / 2 + 4 / Real.sqrt (2 * (n : ℝ)) := by
      dsimp [B]
      field_simp [hsq_pos.ne']
      ring
    rw [heq]
    have h4lt : 4 / Real.sqrt (2 * (n : ℝ)) < η / 2 := by
      rw [div_lt_div_iff₀ hsq_pos zero_lt_two]
      linarith
    linarith
  linarith

/-! ### 4. I.i.d. Symmetric Bernoulli Space and Comparison with `donskerWalk` -/

private def bernoulliBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private instance : IsProbabilityMeasure bernoulliBool := by
  constructor
  simp only [bernoulliBool, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma bernoulliBool_singleton (b : Bool) : bernoulliBool {b} = 1 / 2 := by
  cases b <;> simp [bernoulliBool]

private def bernoulliSeq : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliBool

private instance : IsProbabilityMeasure bernoulliSeq := by
  unfold bernoulliSeq
  infer_instance

private def rademacherRV (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  (binaryStep (ω k) : ℝ)

private lemma bernoulliSeq_prefix_mem (n : ℕ) (A : Finset (Fin n → Bool)) :
    bernoulliSeq {ω : ℕ → Bool | (fun i : Fin n ↦ ω i.val) ∈ A} =
      (A.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by
  let S : (Fin n → Bool) → Set (ℕ → Bool) :=
    fun v ↦ {ω : ℕ → Bool | (fun i : Fin n ↦ ω i.val) = v}
  have hS_meas : ∀ v : Fin n → Bool, MeasurableSet (S v) := fun v ↦ by
    have heq : S v = ⋂ i : Fin n, (fun ω : ℕ → Bool ↦ ω i.val) ⁻¹' {v i} := by
      ext ω; simp [S, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton (v i)).preimage (measurable_pi_apply i.val)
  have hS_val : ∀ v : Fin n → Bool, bernoulliSeq (S v) = (1 / 2 : ℝ≥0∞) ^ n := fun v ↦ by
    have hindep : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) bernoulliSeq :=
      TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ bernoulliBool
    let s : ℕ → Set Bool := fun k ↦ if h : k < n then {v ⟨k, h⟩} else Set.univ
    have hEq : S v = ⋂ k ∈ Finset.range n, (fun ω : ℕ → Bool ↦ ω k) ⁻¹' s k := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        funext_iff]
      constructor
      · intro h k hk
        simp only [s, hk, ↓reduceDIte, Set.mem_singleton_iff]
        exact h ⟨k, hk⟩
      · intro h i
        have hi := h i.val i.isLt
        simpa only [s, i.isLt, ↓reduceDIte, Set.mem_singleton_iff] using hi
    rw [hEq, hindep.measure_inter_preimage_eq_mul (Finset.range n)
      (fun k _ ↦ MeasurableSet.of_discrete)]
    have hterm : ∀ k ∈ Finset.range n,
        bernoulliSeq ((fun ω : ℕ → Bool ↦ ω k) ⁻¹' s k) = 1 / 2 := fun k hk ↦ by
      have hk' : k < n := Finset.mem_range.mp hk
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliBool) k
      change (Measure.infinitePi fun _ : ℕ ↦ bernoulliBool) (Function.eval k ⁻¹' s k) = 1 / 2
      rw [hmp.measure_preimage (MeasurableSet.nullMeasurableSet MeasurableSet.of_discrete)]
      simpa only [s, hk', ↓reduceDIte] using bernoulliBool_singleton (v ⟨k, hk'⟩)
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hunion :
      {ω : ℕ → Bool | (fun i : Fin n ↦ ω i.val) ∈ A} = ⋃ v ∈ A, S v := by
    ext ω; simp [S]
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Fin n → Bool)) S := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  rw [hunion, measure_biUnion_finset hdisj (fun v _ ↦ hS_meas v)]
  simp only [hS_val, Finset.sum_const, nsmul_eq_mul]

private lemma iIndepFun_rademacherRV : iIndepFun rademacherRV bernoulliSeq :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ bernoulliBool)).comp
    (fun _ b ↦ (binaryStep b : ℝ)) (fun _ ↦ measurable_of_finite _)

private lemma identDistrib_rademacherRV (k : ℕ) :
    IdentDistrib (rademacherRV k) (rademacherRV 0) bernoulliSeq bernoulliSeq := by
  change IdentDistrib ((fun b : Bool ↦ (binaryStep b : ℝ)) ∘ fun ω : ℕ → Bool ↦ ω k)
    ((fun b : Bool ↦ (binaryStep b : ℝ)) ∘ fun ω : ℕ → Bool ↦ ω 0) bernoulliSeq bernoulliSeq
  exact (bernoulliBool.identDistrib_eval_infinitePi k 0).comp (measurable_of_finite _)

private lemma memLp_rademacherRV_zero : MemLp (rademacherRV 0) 2 bernoulliSeq := by
  refine MemLp.of_bound (C := 1) ?_ ?_
  · exact ((measurable_of_finite (fun b : Bool ↦ (binaryStep b : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable
  · refine .of_forall fun ω ↦ ?_
    rw [rademacherRV, Real.norm_eq_abs]
    exact le_of_eq (by exact_mod_cast abs_binaryStep (ω 0))

private lemma integral_rademacherRV_zero : bernoulliSeq[rademacherRV 0] = 0 := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliBool) 0
  have hmap : ∫ b : Bool, (binaryStep b : ℝ) ∂bernoulliBool = bernoulliSeq[rademacherRV 0] := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rfl
  rw [← hmap]
  have hint : ∀ b : Bool,
      Integrable (fun x : Bool ↦ (binaryStep x : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    fun b ↦ (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bernoulliBool, integral_add_measure (hint false) (hint true),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [binaryStep_false, binaryStep_true]

private lemma measure_modulusOfContinuity_uniformDyckMeasure_le {n : ℕ} (hn : 1 ≤ n)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hnd : 1 / (n : ℝ) ≤ δ)
    (hbig : 8 < η * Real.sqrt (2 * (n : ℝ))) :
    (uniformDyckMeasure n : Measure C(unitInterval, ℝ))
        {γ | η ≤ γ.modulusOfContinuity δ} ≤
      4 * (bernoulliSeq.map (donskerWalk n rademacherRV))
        {γ | η / 8 ≤ γ.modulusOfContinuity (3 * δ)} := by
  classical
  set h := ⌊2 * (n : ℝ) * δ⌋₊ + 1
  set B := η * Real.sqrt (2 * (n : ℝ)) / 8
  let W_bad : Finset (Fin (2 * n + 1) → Bool) :=
    (lukasiewiczWords n).filter fun w ↦ η ≤ (dyckExcursion n w).modulusOfContinuity δ
  let E_bad : Finset (Fin (2 * n + 1) → Bool) :=
    (bridgeWords n).filter fun ε ↦
      η ≤ (dyckExcursion n (cyclicShiftWord (leftmostMinIndex ε) ε)).modulusOfContinuity δ
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ badPrefix n h B v
  -- Step 1: Evaluate LHS via finite sum of Dirac measures
  have hset_meas : MeasurableSet {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity δ} :=
    measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ)
  have hlhs_eq :
      (uniformDyckMeasure n : Measure C(unitInterval, ℝ))
          {γ | η ≤ γ.modulusOfContinuity δ} =
        (catalan n : ℝ≥0∞)⁻¹ * (W_bad.card : ℝ≥0∞) := by
    rw [coe_uniformDyckMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [measure_finset_sum_apply]
    have hterm : ∀ w ∈ lukasiewiczWords n,
        (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ))
          {γ | η ≤ γ.modulusOfContinuity δ} =
        if η ≤ (dyckExcursion n w).modulusOfContinuity δ then 1 else 0 := fun w _ ↦ by
      rw [Measure.dirac_apply' _ hset_meas]
      by_cases hmem : η ≤ (dyckExcursion n w).modulusOfContinuity δ
      · simp [hmem]
      · simp [hmem]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  -- Step 2: Cycle bijection `W_bad.card * (2 * n + 1) = E_bad.card`
  have hcycle : W_bad.card * (2 * n + 1) = E_bad.card := by
    have hcard :
        (W_bad.product (Finset.univ : Finset (Fin (2 * n + 1)))).card = E_bad.card := by
      refine Finset.card_bij
        (fun p _ ↦ cyclicShiftWord p.snd p.fst) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hw, _⟩
        rcases Finset.mem_filter.mp hw with ⟨hw_luk, hw_mod⟩
        have hbr : cyclicShiftWord p.snd p.fst ∈ bridgeWords n :=
          cyclicShiftWord_mem_bridgeWords p.snd
            (mem_bridgeWords.mpr (mem_lukasiewiczWords.mp hw_luk).left)
        have hrec : cyclicShiftWord (leftmostMinIndex (cyclicShiftWord p.snd p.fst))
            (cyclicShiftWord p.snd p.fst) = p.fst := by
          have hinv := (lukasiewiczCycleEquiv n).symm_apply_apply (⟨p.fst, hw_luk⟩, p.snd)
          have hfst := congrArg (fun q ↦ q.fst.val) hinv
          simpa only [lukasiewiczCycleEquiv_symm_apply_fst_val,
            lukasiewiczCycleEquiv_apply_val] using hfst
        exact Finset.mem_filter.mpr ⟨hbr, hrec.symm ▸ hw_mod⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hw1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).left).left
        have hw2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).left).left
        have heq' : (lukasiewiczCycleEquiv n (⟨p₁.fst, hw1⟩, p₁.snd)).val =
            (lukasiewiczCycleEquiv n (⟨p₂.fst, hw2⟩, p₂.snd)).val := by
          simp only [lukasiewiczCycleEquiv_apply_val]
          exact heq
        have hinj := (lukasiewiczCycleEquiv n).injective (Subtype.ext heq')
        exact Prod.ext (congrArg (fun q ↦ q.fst.val) hinj) (congrArg (fun q ↦ q.snd) hinj)
      · intro ε hε
        rcases Finset.mem_filter.mp hε with ⟨hbr, hmod⟩
        set q := (lukasiewiczCycleEquiv n).symm ⟨ε, hbr⟩
        refine ⟨(q.fst.val, q.snd), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨q.fst.property, ?_⟩,
            Finset.mem_univ _⟩
          simpa only [q, lukasiewiczCycleEquiv_symm_apply_fst_val] using hmod
        · have hrinv := congrArg Subtype.val ((lukasiewiczCycleEquiv n).apply_symm_apply ⟨ε, hbr⟩)
          rwa [lukasiewiczCycleEquiv_apply_val] at hrinv
    simpa [Finset.card_product] using hcard
  -- Step 3: `E_bad.card ≤ 2 * #{ε ∈ bridgeWords n | prefixWord n ε ∈ A}`
  have hE_le : E_bad.card ≤
      2 * ((bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A).card := by
    let E₁ := (bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A
    let E₂ := (bridgeWords n).filter fun ε ↦ prefixWord n (revWord ε) ∈ A
    have hsub : E_bad ⊆ E₁ ∪ E₂ := by
      intro ε hε
      rcases Finset.mem_filter.mp hε with ⟨hbr, hmod⟩
      rw [Finset.mem_union]
      by_contra hnot
      push Not at hnot
      have h1 : ¬ badPrefix n h B (prefixWord n ε) := by
        intro hb
        exact hnot.left (Finset.mem_filter.mpr ⟨hbr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
      have h2 : ¬ badPrefix n h B (prefixWord n (revWord ε)) := by
        intro hb
        exact hnot.right
          (Finset.mem_filter.mpr ⟨hbr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
      have hlt := modulusOfContinuity_dyckExcursion_lt hn hδ hη hbig hbr (leftmostMinIndex ε) h1 h2
      linarith
    have hcard_eq : E₂.card = E₁.card := by
      refine Finset.card_bij (fun ε _ ↦ revWord ε) ?_ ?_ ?_
      · intro ε hε
        rcases Finset.mem_filter.mp hε with ⟨hbr, hmem⟩
        exact Finset.mem_filter.mpr ⟨revWord_mem_bridgeWords hbr, hmem⟩
      · intro ε₁ _ ε₂ _ heq
        simpa [revWord_involutive] using congrArg revWord heq
      · intro ε hε
        rcases Finset.mem_filter.mp hε with ⟨hbr, hmem⟩
        exact ⟨revWord ε,
          Finset.mem_filter.mpr ⟨revWord_mem_bridgeWords hbr, by rwa [revWord_involutive]⟩,
          revWord_involutive ε⟩
    calc E_bad.card
        ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsub
      _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
      _ = 2 * E₁.card := by omega
  -- Step 4: Combine with prefix Radon-Nikodym bound `≤ 2`
  have hnat_bound :
      W_bad.card * 2 ^ n ≤ 4 * A.card * catalan n := by
    have hcat : catalan n * (2 * n + 1) = (2 * n + 1).choose n := by
      have h1 := succ_mul_catalan_eq_centralBinom n
      have h2 : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * n.centralBinom := by
        have hsym : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
          Nat.choose_symm_of_eq_add (by omega)
        rw [hsym, mul_comm, ← add_one_mul_choose_eq (2 * n) n (by omega),
          Nat.centralBinom_eq_two_mul_choose]
      have hmul : (n + 1) * (catalan n * (2 * n + 1)) = (n + 1) * (2 * n + 1).choose n := by
        calc (n + 1) * (catalan n * (2 * n + 1))
            = (2 * n + 1) * ((n + 1) * catalan n) := by ring
          _ = (2 * n + 1) * n.centralBinom := by rw [h1]
          _ = (n + 1) * (2 * n + 1).choose n := h2.symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
    have hmul :
        (W_bad.card * 2 ^ n) * (2 * n + 1) ≤ (4 * A.card * catalan n) * (2 * n + 1) := by
      calc (W_bad.card * 2 ^ n) * (2 * n + 1)
          = (W_bad.card * (2 * n + 1)) * 2 ^ n := by ring
        _ = E_bad.card * 2 ^ n := by rw [hcycle]
        _ ≤ (2 * ((bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A).card) * 2 ^ n :=
            Nat.mul_le_mul_right _ hE_le
        _ = 2 * (((bridgeWords n).filter fun ε ↦ prefixWord n ε ∈ A).card * 2 ^ n) := by ring
        _ ≤ 2 * (2 * A.card * (2 * n + 1).choose n) :=
            Nat.mul_le_mul_left 2 (card_bridgeWords_filter_prefix_mem_le n A)
        _ = 4 * A.card * (catalan n * (2 * n + 1)) := by rw [← hcat]; ring
        _ = (4 * A.card * catalan n) * (2 * n + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Step 5: Pushforward inclusion `{ω | prefix ω ∈ A} ⊆ (donskerWalk n rademacherRV) ⁻¹' ...`
  have hmeas_W : Measurable (donskerWalk n rademacherRV) :=
    measurable_donskerWalk fun j ↦
      (measurable_of_finite (fun b : Bool ↦ (binaryStep b : ℝ))).comp (measurable_pi_apply j)
  have hset_rhs : MeasurableSet
      {γ : C(unitInterval, ℝ) | η / 8 ≤ γ.modulusOfContinuity (3 * δ)} :=
    measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity (3 * δ))
  have hsub_walk :
      {ω : ℕ → Bool | (fun i : Fin n ↦ ω i.val) ∈ A} ⊆
        (donskerWalk n rademacherRV) ⁻¹'
          {γ : C(unitInterval, ℝ) | η / 8 ≤ γ.modulusOfContinuity (3 * δ)} := by
    intro ω hω
    have hbad : badPrefix n h B (fun i : Fin n ↦ ω i.val) :=
      (Finset.mem_filter.mp hω).right
    rcases hbad with ⟨a, b, hab, hbn, hba, hB_le⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ha_mem : (a : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hab.trans hbn)⟩
    have hb_mem : (b : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hbn)⟩
    let sa : unitInterval := ⟨(a : ℝ) / (n : ℝ), ha_mem⟩
    let sb : unitInterval := ⟨(b : ℝ) / (n : ℝ), hb_mem⟩
    have hdist_le : dist sa sb ≤ 3 * δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [sa, sb]
      have hsub_eq : (a : ℝ) / (n : ℝ) - (b : ℝ) / (n : ℝ) = -(((b - a : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Nat.cast_sub hab]; ring
      rw [hsub_eq, abs_neg, abs_of_nonneg (by positivity)]
      have hba_r : ((b - a : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hba
      have hh_le : (h : ℝ) ≤ 2 * (n : ℝ) * δ + 1 := by
        have hfl : (⌊2 * (n : ℝ) * δ⌋₊ : ℝ) ≤ 2 * (n : ℝ) * δ :=
          Nat.floor_le (by positivity)
        dsimp [h]; push_cast; linarith
      calc ((b - a : ℕ) : ℝ) / (n : ℝ)
          ≤ (2 * (n : ℝ) * δ + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hba_r.trans hh_le) hn_pos.le
        _ = 2 * δ + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ 3 * δ := by linarith
    have hsum_eq : ∀ k ≤ n,
        ∑ j ∈ Finset.range k, rademacherRV j ω =
          (binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) k : ℝ) := fun k hk ↦ by
      induction k with
      | zero => simp [binaryWalkPos_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega),
          binaryWalkPos_succ_of_lt 0 (fun i : Fin n ↦ ω i.val) (by omega), Int.cast_add]
        rfl
    have hval_a := donskerWalk_node hn rademacherRV ω ha_mem
    have hval_b := donskerWalk_node hn rademacherRV ω hb_mem
    have hdist_val :
        η / 8 ≤ dist (donskerWalk n rademacherRV ω sb) (donskerWalk n rademacherRV ω sa) := by
      rw [Real.dist_eq, hval_b, hval_a, hsum_eq b hbn, hsum_eq a (hab.trans hbn),
        smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqrt2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul zero_le_two (n : ℝ)
      have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc η / 8
          ≤ η * Real.sqrt 2 / 8 := by nlinarith
        _ = B / Real.sqrt (n : ℝ) := by
            dsimp [B]; rw [hsqrt2]; field_simp [hsq_pos.ne']
        _ ≤ |(binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) b -
              binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) a : ℝ)| / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right hB_le hsq_pos.le
    exact hdist_val.trans
      (ContinuousMap.dist_le_modulusOfContinuity (by positivity)
        (by rwa [dist_comm]))
  -- Step 6: Assemble the `ℝ≥0∞` inequality
  rw [hlhs_eq, Measure.map_apply hmeas_W hset_rhs]
  have hcat_pos : 0 < catalan n := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  have hcat_ne0 : (catalan n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcat_pos.ne'
  have hcat_ntop : (catalan n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2n_ne0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have h2n_ntop : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hhalf_pow : (1 / 2 : ℝ≥0∞) ^ n = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [one_div, ENNReal.inv_pow]
  have hrhs_ge :
      4 * ((A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) ≤
        4 * bernoulliSeq ((donskerWalk n rademacherRV) ⁻¹'
          {γ | η / 8 ≤ γ.modulusOfContinuity (3 * δ)}) := by
    rw [← hhalf_pow, ← bernoulliSeq_prefix_mem n A]
    exact mul_le_mul_of_nonneg_left (measure_mono hsub_walk) zero_le
  refine le_trans ?_ hrhs_ge
  have hcast :
      (W_bad.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n ≤
        4 * (A.card : ℝ≥0∞) * (catalan n : ℝ≥0∞) := by
    exact_mod_cast hnat_bound
  calc (catalan n : ℝ≥0∞)⁻¹ * (W_bad.card : ℝ≥0∞)
      = (catalan n : ℝ≥0∞)⁻¹ * ((W_bad.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n) *
          ((2 : ℝ≥0∞) ^ n)⁻¹ := by
        rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h2n_ne0 h2n_ntop, mul_one]
    _ ≤ (catalan n : ℝ≥0∞)⁻¹ * (4 * (A.card : ℝ≥0∞) * (catalan n : ℝ≥0∞)) *
          ((2 : ℝ≥0∞) ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcast zero_le) zero_le
    _ = 4 * ((A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
        have hcancel : (catalan n : ℝ≥0∞)⁻¹ * (4 * (A.card : ℝ≥0∞) * (catalan n : ℝ≥0∞)) =
            4 * (A.card : ℝ≥0∞) := by
          rw [← mul_assoc, mul_comm ((catalan n : ℝ≥0∞)⁻¹), mul_assoc,
            ENNReal.inv_mul_cancel hcat_ne0 hcat_ntop, mul_one]
        rw [hcancel, mul_assoc]

/-! ### 5. Tightness and Weak Convergence of `uniformDyckMeasure` -/

/-- **Path-space tightness of uniform Dyck excursion laws**: the family
`Set.range fun n : ℕ ↦ (uniformDyckMeasure n : Measure C(unitInterval, ℝ))` is tight on
`C(unitInterval, ℝ)`. -/
theorem isTightMeasureSet_range_uniformDyckMeasure :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (uniformDyckMeasure n : Measure C(unitInterval, ℝ))) := by
  rw [MeasureTheory.isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus]
  refine ⟨isTightMeasureSet_singleton (μ := Measure.dirac (0 : ℝ)).subset ?_,
    fun η hη ε hε ↦ ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    have hmap_sum := Measure.map_finset_sum (s := lukasiewiczWords n)
      (m := fun w ↦ (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ)))
      (f := fun γ : C(unitInterval, ℝ) ↦ γ 0) (ContinuousMap.measurable_eval 0).aemeasurable
    rw [Set.mem_singleton_iff, coe_uniformDyckMeasure, Measure.map_smul, hmap_sum]
    · have hdir : ∀ w ∈ lukasiewiczWords n,
          (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ)).map
            (fun γ : C(unitInterval, ℝ) ↦ γ 0) = Measure.dirac (0 : ℝ) := fun w _ ↦ by
        rw [Measure.map_dirac' (ContinuousMap.measurable_eval 0), dyckExcursion_apply_zero]
      rw [Finset.sum_congr rfl hdir, Finset.sum_const, card_lukasiewiczWords,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
      have hcat_pos : 0 < catalan n := by
        have h := succ_mul_catalan_eq_centralBinom n
        exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
      rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcat_pos.ne')
        (ENNReal.natCast_ne_top _), one_smul]
    · exact (ContinuousMap.measurable_eval 0).aemeasurable
  · by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, zero_lt_one, fun _ _ ↦ le_top⟩
    have hε4 : ε / 4 ≠ 0 := by
      intro h0
      have := (ENNReal.div_eq_zero_iff.mp h0).resolve_right (by norm_num)
      exact hε.ne' this
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ :=
      forall_modulusOfContinuity_donskerWalk_le iIndepFun_rademacherRV identDistrib_rademacherRV
        memLp_rademacherRV_zero integral_rademacherRV_zero (by positivity : 0 < η / 8) hε4
    set δ₁ : ℝ := δ₀ / 3
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ₁)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (32 / η ^ 2)
    let N₀ : ℕ := max (max N₁ N₂) 1
    -- For every `n < N₀`, uniform continuity of the finitely many paths gives `δ_n > 0`
    -- with `modulusOfContinuity δ_n < η` on all `w ∈ lukasiewiczWords n`
    have hfin : ∀ n < N₀, ∃ δn > 0, ∀ w ∈ lukasiewiczWords n,
        (dyckExcursion n w).modulusOfContinuity δn < η := fun n _ ↦ by
      have hex : ∀ w : Fin (2 * n + 1) → Bool, ∃ d > 0,
          (dyckExcursion n w).modulusOfContinuity d < η := fun w ↦ by
        obtain ⟨d, hd_pos, hd⟩ := Metric.tendsto_nhds_nhds.mp
          (dyckExcursion n w).tendsto_modulusOfContinuity_zero η hη
        refine ⟨d / 2, by positivity, ?_⟩
        have h := hd (x := d / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg ((dyckExcursion n w).modulusOfContinuity_nonneg _)] at h
        exact h
      choose df hdf_pos hdf_lt using hex
      let S := (lukasiewiczWords n).image df
      have hne_luk : (lukasiewiczWords n).Nonempty := by
        rw [← Finset.card_pos, card_lukasiewiczWords]
        have h := succ_mul_catalan_eq_centralBinom n
        exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
      have hSne : S.Nonempty := hne_luk.image df
      refine ⟨S.min' hSne, ?_, fun w hw ↦ ?_⟩
      · rcases Finset.mem_image.mp (S.min'_mem hSne) with ⟨w, _, heq⟩
        rw [← heq]
        exact hdf_pos w
      · exact ((dyckExcursion n w).modulusOfContinuity_mono
          (S.min'_le (df w) (Finset.mem_image_of_mem df hw))).trans_lt (hdf_lt w)
    choose δf hδf_pos hδf_lt using hfin
    let D_set : Finset ℝ :=
      insert δ₁ ((Finset.range N₀).attach.image fun k ↦ δf k.val (Finset.mem_range.mp k.property))
    have hD_ne : D_set.Nonempty := Finset.insert_nonempty _ _
    refine ⟨D_set.min' hD_ne, ?_, ?_⟩
    · rcases Finset.mem_insert.mp (D_set.min'_mem hD_ne) with heq | hmem
      · rw [heq]; exact hδ₁_pos
      · rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
        rw [← heq]
        exact hδf_pos k.val (Finset.mem_range.mp k.property)
    · rintro _ ⟨n, rfl⟩
      by_cases hn : n < N₀
      · have hδ_le : D_set.min' hD_ne ≤ δf n hn :=
          D_set.min'_le _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨n, Finset.mem_range.mpr hn⟩)))
        have hmeas_zero :
            (uniformDyckMeasure n : Measure C(unitInterval, ℝ))
              {γ | η ≤ γ.modulusOfContinuity (D_set.min' hD_ne)} = 0 := by
          have hset_meas : MeasurableSet
              {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity (D_set.min' hD_ne)} :=
            measurableSet_le measurable_const
              (ContinuousMap.measurable_modulusOfContinuity (D_set.min' hD_ne))
          rw [coe_uniformDyckMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            measure_finset_sum_apply]
          have hzero : ∀ w ∈ lukasiewiczWords n,
              (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ))
                {γ | η ≤ γ.modulusOfContinuity (D_set.min' hD_ne)} = 0 := fun w hw ↦ by
            rw [Measure.dirac_apply' _ hset_meas]
            have hlt : (dyckExcursion n w).modulusOfContinuity (D_set.min' hD_ne) < η :=
              ((dyckExcursion n w).modulusOfContinuity_mono hδ_le).trans_lt (hδf_lt n hn w hw)
            simp [not_le.mpr hlt]
          rw [Finset.sum_eq_zero hzero, mul_zero]
        rw [hmeas_zero]
        exact zero_le
      · have hδ_le : D_set.min' hD_ne ≤ δ₁ := D_set.min'_le _ (Finset.mem_insert_self _ _)
        have hmono :
            {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity (D_set.min' hD_ne)} ⊆
              {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity δ₁} :=
          fun γ hγ ↦ hγ.trans (γ.modulusOfContinuity_mono hδ_le)
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnd : 1 / (n : ℝ) ≤ δ₁ := by
          have hgt : 1 / δ₁ < (n : ℝ) := hN₁.trans_le (by exact_mod_cast (by omega : N₁ ≤ n))
          rw [div_le_iff₀ hn_pos]
          have := (div_lt_iff₀ hδ₁_pos).mp hgt
          linarith
        have hbig : 8 < η * Real.sqrt (2 * (n : ℝ)) := by
          have hgt : 32 / η ^ 2 < (n : ℝ) := hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ n))
          have hsq_gt : 64 < η ^ 2 * (2 * (n : ℝ)) := by
            have := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hgt
            linarith
          have hsq_eq : (η * Real.sqrt (2 * (n : ℝ))) ^ 2 = η ^ 2 * (2 * (n : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hnn : 0 ≤ η * Real.sqrt (2 * (n : ℝ)) := by positivity
          nlinarith
        have h3δ : 3 * δ₁ = δ₀ := by dsimp [δ₁]; ring
        calc (uniformDyckMeasure n : Measure C(unitInterval, ℝ))
              {γ | η ≤ γ.modulusOfContinuity (D_set.min' hD_ne)}
            ≤ (uniformDyckMeasure n : Measure C(unitInterval, ℝ))
                {γ | η ≤ γ.modulusOfContinuity δ₁} := measure_mono hmono
          _ ≤ 4 * (bernoulliSeq.map (donskerWalk n rademacherRV))
                {γ | η / 8 ≤ γ.modulusOfContinuity (3 * δ₁)} :=
              measure_modulusOfContinuity_uniformDyckMeasure_le hn1 hδ₁_pos hη hnd hbig
          _ = 4 * (bernoulliSeq.map (donskerWalk n rademacherRV))
                {γ | η / 8 ≤ γ.modulusOfContinuity δ₀} := by rw [h3δ]
          _ ≤ 4 * (ε / 4) := mul_le_mul_of_nonneg_left (hδ₀_bd n) zero_le
          _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- **Functional weak convergence of uniform Dyck excursions to the standard Brownian excursion**:
as `n → ∞`, `uniformDyckMeasure n` converges weakly in `ProbabilityMeasure C(unitInterval, ℝ)` to
`stdBrownianExcursionMeasure`. -/
theorem tendsto_uniformDyckMeasure :
    Tendsto uniformDyckMeasure atTop (𝓝 stdBrownianExcursionMeasure) := by
  have hdense : Dense (Set.Ioo (0 : unitInterval) 1) := by
    rw [Metric.dense_iff]
    intro t r hr
    by_cases ht0 : (t : ℝ) ≤ 0
    · set x : ℝ := min (1 / 2) (r / 2)
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (min_le_left _ _).trans (by norm_num)⟩
      refine ⟨⟨x, hx_mem⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have ht_eq : (t : ℝ) = 0 := le_antisymm ht0 t.property.left
        rw [ht_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by positivity))]
        exact (min_le_right _ _).trans_lt (half_lt_self hr)
      · exact ⟨Subtype.coe_lt_coe.mp (lt_min (by norm_num) (by positivity)),
          Subtype.coe_lt_coe.mp ((min_le_left _ _).trans_lt (by norm_num))⟩
    · by_cases ht1 : 1 ≤ (t : ℝ)
      · set x : ℝ := 1 - min (1 / 2) (r / 2)
        have hmin_pos : 0 < min (1 / 2) (r / 2) := lt_min (by norm_num) (by positivity)
        have hmin_le : min (1 / 2) (r / 2) ≤ 1 / 2 := min_le_left _ _
        have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨x, hx_mem⟩, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have ht_eq : (t : ℝ) = 1 := le_antisymm t.property.right ht1
          rw [ht_eq]
          have hsub : x - 1 = -min (1 / 2) (r / 2) := by dsimp [x]; ring
          rw [hsub, abs_neg, abs_of_pos hmin_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hr)
        · exact ⟨Subtype.coe_lt_coe.mp (by dsimp [x]; linarith),
            Subtype.coe_lt_coe.mp (by dsimp [x]; linarith)⟩
      · refine ⟨t, Metric.mem_ball_self hr, ?_⟩
        exact ⟨Subtype.coe_lt_coe.mp (lt_of_not_ge ht0),
          Subtype.coe_lt_coe.mp (lt_of_not_ge ht1)⟩
  rw [ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_fdd hdense]
  exact ⟨isTightMeasureSet_range_uniformDyckMeasure,
    fun I hI ↦ tendsto_map_evalFinset_uniformDyckMeasure I hI⟩

end PaperLib.BrownianExcursion

end
