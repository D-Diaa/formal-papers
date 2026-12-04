module

public import PaperLib.Computability.Complexity.ApproximateCounting.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Transitivity of Approximation-Preserving (`AP`) Reductions

Proves that approximation-preserving (`AP`) reductions compose transitively across promise and
total counting problems (`PromiseAPReducible.trans` and `APReducible.trans`):

1. **Exponential-moment majority bound (`iterCollect_approxRatMedian_failure_le`)**: `6 * t`
   independent samples from any `PMF (ℕ × ℕ)` with per-sample accuracy probability `≥ 3 / 4` fail
   strict majority (and hence `approxRatMedian` accuracy) with probability at most `(1 / 2) ^ t`.
2. **Filter-coupling hybrid & eager-table bounds (`memoize_filter_hybrid_le`,
   `runWith_memoize_ge_of_forall_oracle`)**: conditioning a stateful `Cslib.memoize` handler on
   valid approximations shifts any output event probability by at most `n * ε` on `n`-query-bounded
   programs, and agrees in distribution with sampling an eager table via
   `Cslib.RandomOracle.interpret_prob_eq_memoize_map`.
3. **Transitivity (`PromiseAPReducible.trans`)**: given `(PA, f) ≤_AP (PB, g)` and
   `(PB, g) ≤_AP (PC, h)`, amplify the outer machine `M` `18`-fold by rational-pair median (to
   error `≤ 1 / 8`), and answer each distinct `(PB, g)`-query via `Cslib.memoize` over a
   `6 * (T_amp + 4)`-fold median amplification of `N` (incurring hybrid error
   `T_amp * 2 ^ (-(T_amp + 4)) ≤ 1 / 8`), achieving overall accuracy probability `≥ 3 / 4`.

## Main results

* `PaperLib.Computability.PromiseAPReducible.trans`: transitivity of promise `AP`-reductions.
* `PaperLib.Computability.APReducible.trans`: transitivity of total `AP`-reductions.

## References

* Martin Dyer, Leslie Ann Goldberg, Catherine Greenhill, and Mark Jerrum, *The relative complexity
  of approximate counting problems*, Algorithmica 38(3):471–500, 2004,
  doi:10.1007/s00453-003-1073-y, Lemma 1.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Exponential-Moment Majority Bound on `PMF` Iteration -/

section IterMajority

private noncomputable def iterCollect {α : Type*} (μ : _root_.PMF α) : ℕ → _root_.PMF (List α)
  | 0 => _root_.PMF.pure []
  | k + 1 => (iterCollect μ k).bind fun acc => μ.map (· :: acc)

private lemma length_of_mem_support_iterCollect {α : Type*} (μ : _root_.PMF α) (k : ℕ)
    {xs : List α} (hxs : xs ∈ (iterCollect μ k).support) :
    xs.length = k ∧ ∀ x ∈ xs, x ∈ μ.support := by
  induction k generalizing xs with
  | zero =>
    simp only [iterCollect, _root_.PMF.mem_support_pure_iff] at hxs
    subst hxs
    simp
  | succ k ih =>
    simp only [iterCollect, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff] at hxs
    obtain ⟨acc, hacc, x, hx, rfl⟩ := hxs
    obtain ⟨hlen, hall⟩ := ih hacc
    exact ⟨by simp [hlen], fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hx
      · exact hall y hy'⟩

private noncomputable def stepW (b : Bool) : ℝ≥0∞ :=
  if b then (1 / 2 : ℝ≥0∞) else 2

private noncomputable def listW {α : Type*} (good : α → Bool) : List α → ℝ≥0∞
  | [] => 1
  | x :: xs => stepW (good x) * listW good xs

private lemma ennreal_ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma four_pow_mul_listW {α : Type*} (good : α → Bool) (xs : List α) :
    (4 : ℝ≥0∞) ^ (xs.countP good) * listW good xs = (2 : ℝ≥0∞) ^ xs.length := by
  induction xs with
  | nil => simp [listW]
  | cons x xs ih =>
    cases hx : good x
    · simp only [List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, listW, stepW,
        List.length_cons, pow_succ']
      calc (4 : ℝ≥0∞) ^ xs.countP good * (2 * listW good xs)
          = 2 * ((4 : ℝ≥0∞) ^ xs.countP good * listW good xs) := by ring
        _ = 2 * (2 : ℝ≥0∞) ^ xs.length := by rw [ih]
    · simp only [List.countP_cons, hx, ↓reduceIte, listW, stepW, List.length_cons, pow_succ']
      have h4half : (4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 2 := by
        rw [← ennreal_ofReal_half, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      calc (4 : ℝ≥0∞) * (4 : ℝ≥0∞) ^ xs.countP good * ((1 / 2 : ℝ≥0∞) * listW good xs)
          = ((4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * ((4 : ℝ≥0∞) ^ xs.countP good * listW good xs) := by
              ring
        _ = 2 * (2 : ℝ≥0∞) ^ xs.length := by rw [h4half, ih]

private lemma one_le_listW_of_not_majority {α : Type*} {good : α → Bool} {xs : List α}
    (h : 2 * xs.countP good ≤ xs.length) :
    (1 : ℝ≥0∞) ≤ listW good xs := by
  have hid := four_pow_mul_listW good xs
  have hpow : (4 : ℝ≥0∞) ^ (xs.countP good) ≤ (2 : ℝ≥0∞) ^ xs.length := by
    have h4 : (4 : ℝ≥0∞) ^ (xs.countP good) = (2 : ℝ≥0∞) ^ (2 * xs.countP good) := by
      rw [pow_mul]
      norm_num
    rw [h4]
    exact pow_le_pow_right' (by norm_num) h
  by_contra! hlt
  have hne0 : (4 : ℝ≥0∞) ^ (xs.countP good) ≠ 0 := by positivity
  have hnetop : (4 : ℝ≥0∞) ^ (xs.countP good) ≠ ⊤ :=
    ENNReal.pow_ne_top (by norm_num)
  have hstrict :
      listW good xs * (4 : ℝ≥0∞) ^ (xs.countP good) <
        1 * (4 : ℝ≥0∞) ^ (xs.countP good) :=
    ENNReal.mul_lt_mul_left hne0 hnetop hlt
  rw [mul_comm, hid, one_mul] at hstrict
  exact not_le_of_gt hstrict hpow

private lemma tsum_stepW_le {α : Type*} (μ : _root_.PMF α) (good : α → Bool)
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {a | good a = true}).toReal) :
    (∑' a, μ a * stepW (good a)) ≤ ENNReal.ofReal (7 / 8) := by
  set G : Set α := {a | good a = true}
  have hsumR := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ G
  have hp_nn : 0 ≤ (μ.toOuterMeasure G).toReal := ENNReal.toReal_nonneg
  have hq_nn : 0 ≤ (μ.toOuterMeasure Gᶜ).toReal := ENNReal.toReal_nonneg
  have hp_eq : μ.toOuterMeasure G = ENNReal.ofReal (μ.toOuterMeasure G).toReal :=
    (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ G)).symm
  have hq_eq : μ.toOuterMeasure Gᶜ = ENNReal.ofReal (μ.toOuterMeasure Gᶜ).toReal :=
    (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Gᶜ)).symm
  have hpt : (fun a => μ a * stepW (good a)) =
      fun a => (1 / 2 : ℝ≥0∞) * G.indicator μ a + 2 * Gᶜ.indicator μ a := by
    ext a
    by_cases ha : good a = true
    · have haG : a ∈ G := ha
      have haGc : a ∉ Gᶜ := by simp [G, ha]
      simp [stepW, ha, haG, haGc, mul_comm]
    · have haG : a ∉ G := ha
      have haGc : a ∈ Gᶜ := by simp [G, ha]
      simp [stepW, ha, haG, haGc, mul_comm]
  rw [hpt, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← _root_.PMF.toOuterMeasure_apply, ← _root_.PMF.toOuterMeasure_apply,
    hp_eq, hq_eq, ← ennreal_ofReal_half, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma tsum_map_cons_listW {α : Type*} (μ : _root_.PMF α) (good : α → Bool)
    (acc : List α) :
    (∑' xs, (μ.map (· :: acc)) xs * listW good xs) =
      listW good acc * ∑' a, μ a * stepW (good a) := by
  classical
  simp only [_root_.PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  calc _ = ∑' a, μ a * listW good (a :: acc) := by
          refine tsum_congr fun a => ?_
          rw [tsum_eq_single (a :: acc)]
          · simp
          · intro b hb; simp [hb]
    _ = ∑' a, listW good acc * (μ a * stepW (good a)) := by
          refine tsum_congr fun a => ?_
          simp only [listW]
          ring
    _ = listW good acc * ∑' a, μ a * stepW (good a) := ENNReal.tsum_mul_left

private lemma tsum_iterCollect_listW_le {α : Type*} (μ : _root_.PMF α) (good : α → Bool)
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {a | good a = true}).toReal) (k : ℕ) :
    (∑' xs, iterCollect μ k xs * listW good xs) ≤ (ENNReal.ofReal (7 / 8)) ^ k := by
  induction k with
  | zero => simp [iterCollect, listW]
  | succ k ih =>
    have hstep := tsum_stepW_le μ good hprob
    have hlhs1 :
        (∑' xs, iterCollect μ (k + 1) xs * listW good xs) =
          ∑' acc, ∑' xs, iterCollect μ k acc * (μ.map (· :: acc)) xs * listW good xs := by
      simp only [iterCollect, _root_.PMF.bind_apply]
      simp_rw [← ENNReal.tsum_mul_right]
      exact tsum_comm
    have hlhs :
        (∑' xs, iterCollect μ (k + 1) xs * listW good xs) =
          (∑' acc, iterCollect μ k acc * listW good acc) * (∑' a, μ a * stepW (good a)) := by
      rw [hlhs1]
      calc (∑' acc, ∑' xs, iterCollect μ k acc * (μ.map (· :: acc)) xs * listW good xs)
          = ∑' acc, iterCollect μ k acc * (∑' xs, (μ.map (· :: acc)) xs * listW good xs) := by
              refine tsum_congr fun acc => ?_
              simp_rw [mul_assoc]
              exact ENNReal.tsum_mul_left
        _ = ∑' acc, (iterCollect μ k acc * listW good acc) * (∑' a, μ a * stepW (good a)) := by
              refine tsum_congr fun acc => ?_
              rw [tsum_map_cons_listW]
              ring
        _ = (∑' acc, iterCollect μ k acc * listW good acc) * (∑' a, μ a * stepW (good a)) :=
              ENNReal.tsum_mul_right
    rw [hlhs, pow_succ]
    exact mul_le_mul' ih hstep

private lemma iterCollect_not_majority_le {α : Type*} (μ : _root_.PMF α) (good : α → Bool)
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {a | good a = true}).toReal) (t : ℕ) :
    (iterCollect μ (6 * t)).toOuterMeasure {xs | ¬ (xs.length < 2 * xs.countP good)} ≤
      (1 / 2 : ℝ≥0∞) ^ t := by
  rw [_root_.PMF.toOuterMeasure_apply]
  have hpt : ∀ xs : List α,
      ({xs : List α | ¬ (xs.length < 2 * xs.countP good)}).indicator (iterCollect μ (6 * t)) xs ≤
        iterCollect μ (6 * t) xs * listW good xs := by
    intro xs
    by_cases hbad : ¬ (xs.length < 2 * xs.countP good)
    · rw [Set.indicator_of_mem hbad]
      have h1 : (1 : ℝ≥0∞) ≤ listW good xs :=
        one_le_listW_of_not_majority (Nat.not_lt.1 hbad)
      simpa using mul_le_mul' le_rfl h1 (a := iterCollect μ (6 * t) xs)
    · rw [Set.indicator_of_notMem hbad]
      exact zero_le
  have h78 : (ENNReal.ofReal (7 / 8)) ^ 6 ≤ (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ennreal_ofReal_half]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc (∑' xs, ({xs : List α | ¬ (xs.length < 2 * xs.countP good)}).indicator
          (iterCollect μ (6 * t)) xs)
      ≤ ∑' xs, iterCollect μ (6 * t) xs * listW good xs := tsum_le_tsum hpt
    _ ≤ (ENNReal.ofReal (7 / 8)) ^ (6 * t) := tsum_iterCollect_listW_le μ good hprob (6 * t)
    _ = ((ENNReal.ofReal (7 / 8)) ^ 6) ^ t := pow_mul _ 6 t
    _ ≤ (1 / 2 : ℝ≥0∞) ^ t := pow_le_pow_left' h78 t

private lemma iterCollect_approxRatMedian_failure_le {c p : ℕ} (hp : 0 < p)
    (μ : _root_.PMF (ℕ × ℕ))
    (hprob : (3 / 4 : ℝ) ≤ (μ.toOuterMeasure {out | ApproxWithin c p out.1 out.2}).toReal)
    (t : ℕ) :
    ((iterCollect μ (6 * t)).map approxRatMedian).toOuterMeasure
      {out | ApproxWithin c p out.1 out.2}ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  have hgood_eq : {out : ℕ × ℕ | ApproxWithin c p out.1 out.2} =
      {out : ℕ × ℕ | approxWithinBool c p out = true} := by
    ext out
    exact (approxWithinBool_eq_true_iff hp out).symm
  rw [_root_.PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (μ := (iterCollect μ (6 * t)).toOuterMeasure) ?_).trans
    (iterCollect_not_majority_le μ (approxWithinBool c p) (hgood_eq ▸ hprob) t)
  intro xs hxs
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxs ⊢
  intro hmaj
  exact hxs (approxWithin_approxRatMedian
    (fun y _ hy => (approxWithinBool_eq_true_iff hp y).1 hy) hmaj)

end IterMajority

/-! ### 2. Filter-Coupling Hybrid Bound and Eager Table Bridge for `Cslib.memoize` -/

section MemoCoupling

private lemma oracleComp_interpret_liftBind {ι : Type*} {spec : ι → Type}
    {α : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (oracle : (q : ι) → m (spec q)) (q : ι) (cont : spec q → OracleComp spec α) :
    OracleComp.interpret oracle (PFunctor.FreeM.liftBind q cont) =
      oracle q >>= fun a => OracleComp.interpret oracle (cont a) := by
  change OracleComp.interpret oracle (OracleComp.query q >>= cont) = _
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]

private lemma pmf_filter_apply_le_add_mul {α : Type*} (μ : _root_.PMF α) (G : Set α)
    (hG : ∃ a ∈ G, a ∈ μ.support) {ε : ℝ≥0∞} (herr : μ.toOuterMeasure Gᶜ ≤ ε) (a : α) :
    (μ.filter G hG) a ≤ μ a + ε * (μ.filter G hG) a := by
  set pG := μ.toOuterMeasure G
  set qB := μ.toOuterMeasure Gᶜ
  have hpG_ne0 : pG ≠ 0 := by
    obtain ⟨x, hxG, hxsupp⟩ := hG
    rw [ne_eq, _root_.PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro hdisj
    exact hdisj hxsupp hxG
  have hpG_netop : pG ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ G
  have hsum1 : pG + qB = 1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ G
  by_cases ha : a ∈ G
  · have hfilt : (μ.filter G hG) a = μ a * pG⁻¹ := by
      rw [_root_.PMF.filter_apply, Set.indicator_of_mem ha, ← _root_.PMF.toOuterMeasure_apply]
    have hp_mul : pG * (μ.filter G hG) a = μ a := by
      rw [hfilt, mul_comm pG, mul_assoc, ENNReal.inv_mul_cancel hpG_ne0 hpG_netop, mul_one]
    calc (μ.filter G hG) a
        = 1 * (μ.filter G hG) a := (one_mul _).symm
      _ = (pG + qB) * (μ.filter G hG) a := by rw [hsum1]
      _ = pG * (μ.filter G hG) a + qB * (μ.filter G hG) a := add_mul _ _ _
      _ = μ a + qB * (μ.filter G hG) a := by rw [hp_mul]
      _ ≤ μ a + ε * (μ.filter G hG) a := by gcongr
  · have hfilt0 : (μ.filter G hG) a = 0 := by
      rw [_root_.PMF.filter_apply, Set.indicator_of_notMem ha, zero_mul]
    rw [hfilt0]
    exact zero_le

private lemma pmf_filter_expect_le {α : Type*} (μ : _root_.PMF α) (G : Set α)
    (hG : ∃ a ∈ G, a ∈ μ.support) {ε δ : ℝ≥0∞} (herr : μ.toOuterMeasure Gᶜ ≤ ε)
    {g₁ g₂ : α → ℝ≥0∞} (hg1 : ∀ a, g₁ a ≤ 1) (hg : ∀ a, g₁ a ≤ g₂ a + δ) :
    (∑' a, (μ.filter G hG) a * g₁ a) ≤ (∑' a, μ a * g₂ a) + δ + ε := by
  have hpt : ∀ a,
      (μ.filter G hG) a * g₁ a ≤ μ a * g₂ a + δ * μ a + ε * (μ.filter G hG) a := by
    intro a
    calc (μ.filter G hG) a * g₁ a
        ≤ (μ a + ε * (μ.filter G hG) a) * g₁ a :=
            mul_le_mul' (pmf_filter_apply_le_add_mul μ G hG herr a) le_rfl
      _ = μ a * g₁ a + ε * ((μ.filter G hG) a * g₁ a) := by ring
      _ ≤ μ a * (g₂ a + δ) + ε * ((μ.filter G hG) a * 1) := by
            gcongr
            · exact hg a
            · exact hg1 a
      _ = μ a * g₂ a + δ * μ a + ε * (μ.filter G hG) a := by ring
  calc (∑' a, (μ.filter G hG) a * g₁ a)
      ≤ ∑' a, (μ a * g₂ a + δ * μ a + ε * (μ.filter G hG) a) := tsum_le_tsum hpt
    _ = (∑' a, μ a * g₂ a) + δ * (∑' a, μ a) + ε * (∑' a, (μ.filter G hG) a) := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = (∑' a, μ a * g₂ a) + δ + ε := by
          rw [_root_.PMF.tsum_coe μ, _root_.PMF.tsum_coe (μ.filter G hG), mul_one, mul_one]

private lemma memoize_filter_hybrid_le {β : Type}
    (D : List Bool → _root_.PMF (List Bool))
    (ValidKey : List Bool → Prop) [DecidablePred ValidKey]
    (GoodVal : List Bool → Set (List Bool))
    (hpos : ∀ q, ValidKey q → ∃ v ∈ GoodVal q, v ∈ (D q).support)
    {ε : ℝ≥0∞} (herr : ∀ q, ValidKey q → (D q).toOuterMeasure (GoodVal q)ᶜ ≤ ε)
    {prog : WordOracleComp Unit β} {n : ℕ}
    (hcost : ProbOracleComp.IsQueryBounded prog n)
    (hvalid : ProbOracleComp.QueriesSatisfy (fun r => ValidKey r.2) prog)
    (cache : List (List Bool × List Bool)) (Target : Set β) :
    let Dgood : List Bool → _root_.PMF (List Bool) := fun q =>
      if hq : ValidKey q then (D q).filter (GoodVal q) (hpos q hq) else D q
    (ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c) prog cache).toOuterMeasure
        (Prod.fst ⁻¹' Target) ≤
      (ProbOracleComp.runWith (fun r c => memoize D r.2 c) prog cache).toOuterMeasure
        (Prod.fst ⁻¹' Target) + n * ε := by
  intro Dgood
  induction hcost generalizing cache with
  | pure a m =>
    simp only [ProbOracleComp.runWith_pure]
    exact le_self_add
  | liftBind q cont m _ ih =>
    have hvalid_iff := OracleComp.QueriesSatisfy.liftBind_iff.1 hvalid
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
    cases q with
    | inl k =>
      have hhead (dist : List Bool → _root_.PMF (List Bool)) :
          ProbOracleComp.runWith (fun (r : Unit × List Bool) c => memoize dist r.2 c)
            (OracleComp.query (Sum.inl k)) cache =
          (ProbComp.unifOracle k).map (·, cache) := by
        simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
      rw [hhead Dgood, hhead D]
      simp only [_root_.PMF.bind_map, Function.comp_def,
        _root_.PMF.toOuterMeasure_bind_apply, Sum.elim_inl, Nat.add_zero]
      have hpt : ∀ a : Fin (k + 1),
          ProbComp.unifOracle k a *
            (ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c) (cont a) cache).toOuterMeasure
              (Prod.fst ⁻¹' Target) ≤
          ProbComp.unifOracle k a *
            (ProbOracleComp.runWith (fun r c => memoize D r.2 c) (cont a) cache).toOuterMeasure
              (Prod.fst ⁻¹' Target) +
          (m * ε) * ProbComp.unifOracle k a := by
        intro a
        have hstep := ih a (hvalid_iff.2 a) cache
        calc ProbComp.unifOracle k a * _
            ≤ ProbComp.unifOracle k a * (_ + m * ε) := mul_le_mul' le_rfl hstep
          _ = ProbComp.unifOracle k a * _ + (m * ε) * ProbComp.unifOracle k a := by ring
      calc _ ≤ ∑' a, (ProbComp.unifOracle k a *
              (ProbOracleComp.runWith (fun r c => memoize D r.2 c) (cont a) cache).toOuterMeasure
                (Prod.fst ⁻¹' Target) + (m * ε) * ProbComp.unifOracle k a) :=
            tsum_le_tsum hpt
        _ = (∑' a, ProbComp.unifOracle k a *
              (ProbOracleComp.runWith (fun r c => memoize D r.2 c) (cont a) cache).toOuterMeasure
                (Prod.fst ⁻¹' Target)) + (m * ε) * ∑' a, ProbComp.unifOracle k a := by
            rw [tsum_add, ENNReal.tsum_mul_left]
        _ = _ + m * ε := by rw [_root_.PMF.tsum_coe, mul_one]
    | inr req =>
      have hreq_valid : ValidKey req.2 := hvalid_iff.1
      have hhead (dist : List Bool → _root_.PMF (List Bool)) :
          ProbOracleComp.runWith (fun (r : Unit × List Bool) c => memoize dist r.2 c)
            (OracleComp.query (Sum.inr req)) cache =
          memoize dist req.2 cache := by
        simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
      rw [hhead Dgood, hhead D]
      simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one]
      cases hlook : cache.lookup req.2 with
      | some val =>
        simp only [memoize_of_some _ _ _ _ hlook, Cslib.Probability.PMF.monad_pure_eq_pure,
          _root_.PMF.pure_bind]
        have hstep := ih val (hvalid_iff.2 val) cache
        refine hstep.trans ?_
        gcongr
        exact le_self_add
      | none =>
        simp only [memoize_of_none _ _ _ hlook, Cslib.Probability.PMF.monad_pure_eq_pure,
          Cslib.Probability.PMF.monad_bind_eq_bind, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
          _root_.PMF.toOuterMeasure_bind_apply]
        have hdgood : Dgood req.2 = (D req.2).filter (GoodVal req.2) (hpos req.2 hreq_valid) := by
          simp [Dgood, hreq_valid]
        rw [hdgood]
        let g₁ (v : List Bool) : ℝ≥0∞ :=
          (ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c) (cont v)
            ((req.2, v) :: cache)).toOuterMeasure (Prod.fst ⁻¹' Target)
        let g₂ (v : List Bool) : ℝ≥0∞ :=
          (ProbOracleComp.runWith (fun r c => memoize D r.2 c) (cont v)
            ((req.2, v) :: cache)).toOuterMeasure (Prod.fst ⁻¹' Target)
        have h1 : ∀ v, g₁ v ≤ 1 := fun _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _
        have h2 : ∀ v, g₁ v ≤ g₂ v + (m : ℝ≥0∞) * ε := fun v =>
          ih v (hvalid_iff.2 v) ((req.2, v) :: cache)
        have hexp := pmf_filter_expect_le (D req.2) (GoodVal req.2) (hpos req.2 hreq_valid)
          (herr req.2 hreq_valid) h1 h2
        have hnat : (m : ℝ≥0∞) * ε + ε = ((m : ℝ≥0∞) + 1) * ε := by ring
        rwa [add_assoc, hnat] at hexp

/-- Finite subtype of bit strings of length at most `N`. -/
private abbrev WordsUpTo (N : ℕ) := {w : List Bool // w.length ≤ N}

private noncomputable local instance instFintypeWordsUpTo (N : ℕ) : Fintype (WordsUpTo N) :=
  Fintype.ofInjective
    (fun w : WordsUpTo N =>
      ((⟨w.1.length, Nat.lt_succ_of_le w.2⟩ : Fin (N + 1)),
       fun i : Fin N => w.1.getD i.1 false))
    fun w₁ w₂ h => by
      obtain ⟨hlen, hfn⟩ := Prod.mk.inj h
      have hlen' : w₁.1.length = w₂.1.length := Fin.mk.inj hlen
      ext1
      refine List.ext_getElem hlen' fun i hi₁ hi₂ => ?_
      have hiN : i < N := lt_of_lt_of_le hi₁ w₁.2
      have hi := congrFun hfn ⟨i, hiN⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using hi

/-- Restrict external queries of a `WordOracleComp Unit` program to `WordsUpTo L`. -/
private def restrictQueriesUpTo (L : ℕ) {β : Type} (prog : WordOracleComp Unit β) :
    ProbOracleComp (fun _ : WordsUpTo L => List Bool) β :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (fun req : Unit × List Bool =>
        ProbOracleComp.query (spec := fun _ : WordsUpTo L => List Bool)
          (if h : req.2.length ≤ L then ⟨req.2, h⟩ else ⟨[], Nat.zero_le L⟩)))
    prog

private lemma runWith_restrictQueriesUpTo {L : ℕ} {β State : Type}
    (prog : WordOracleComp Unit β)
    (hlen : ProbOracleComp.QueriesSatisfy (fun r => r.2.length ≤ L) prog)
    (oracle : Unit × List Bool → StateT State _root_.PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith (fun (k : WordsUpTo L) st => oracle ((), k.1) st)
      (restrictQueriesUpTo L prog) s =
      ProbOracleComp.runWith oracle prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp [restrictQueriesUpTo, ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    change ProbOracleComp.runWith (fun (k : WordsUpTo L) st => oracle ((), k.1) st)
        (restrictQueriesUpTo L (OracleComp.query q >>= cont)) s =
      ProbOracleComp.runWith oracle (OracleComp.query q >>= cont) s
    have hlen_iff := OracleComp.QueriesSatisfy.liftBind_iff.1 hlen
    cases q with
    | inl k =>
      have hstep :
          ProbOracleComp.runWith (fun (key : WordsUpTo L) st => oracle ((), key.1) st)
            (restrictQueriesUpTo L (OracleComp.query (Sum.inl k) >>= cont)) s =
          (ProbComp.unifOracle k).bind fun a =>
            ProbOracleComp.runWith (fun (key : WordsUpTo L) st => oracle ((), key.1) st)
              (restrictQueriesUpTo L (cont a)) s := by
        unfold restrictQueriesUpTo
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [OracleComp.sumHandler]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
          _root_.PMF.bind_map]
        rfl
      have hstep' :
          ProbOracleComp.runWith oracle (OracleComp.query (Sum.inl k) >>= cont) s =
          (ProbComp.unifOracle k).bind fun a =>
            ProbOracleComp.runWith oracle (cont a) s := by
        rw [ProbOracleComp.runWith_bind]
        have hq : ProbOracleComp.runWith oracle (OracleComp.query (Sum.inl k)) s =
            (ProbComp.unifOracle k).map (·, s) := by
          simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
        rw [hq, _root_.PMF.bind_map]
        rfl
      rw [hstep, hstep']
      exact congrArg _ (funext fun a => ih a (hlen_iff.2 a) s)
    | inr req =>
      have hreq_le : req.2.length ≤ L := hlen_iff.1
      have hunit : ((), req.2) = req := by cases req.1; rfl
      have hstep :
          ProbOracleComp.runWith (fun (key : WordsUpTo L) st => oracle ((), key.1) st)
            (restrictQueriesUpTo L (OracleComp.query (Sum.inr req) >>= cont)) s =
          (oracle req s).bind fun p =>
            ProbOracleComp.runWith (fun (key : WordsUpTo L) st => oracle ((), key.1) st)
              (restrictQueriesUpTo L (cont p.1)) p.2 := by
        unfold restrictQueriesUpTo
        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [OracleComp.sumHandler]
        simp only [hreq_le, ↓reduceDIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          hunit]
      have hstep' :
          ProbOracleComp.runWith oracle (OracleComp.query (Sum.inr req) >>= cont) s =
          (oracle req s).bind fun p =>
            ProbOracleComp.runWith oracle (cont p.1) p.2 := by
        rw [ProbOracleComp.runWith_bind]
        have hq : ProbOracleComp.runWith oracle (OracleComp.query (Sum.inr req)) s =
            oracle req s := by
          simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
        rw [hq]
      rw [hstep, hstep']
      exact congrArg _ (funext fun p => ih p.1 (hlen_iff.2 p.1) p.2)

private lemma runWith_memoize_ge_of_forall_oracle {L Vmax : ℕ} {β : Type}
    (prog : WordOracleComp Unit β)
    (hlen : ProbOracleComp.QueriesSatisfy (fun r => r.2.length ≤ L) prog)
    (Dgood : List Bool → _root_.PMF (List Bool))
    (hsupp_len : ∀ q, q.length ≤ L → ∀ v ∈ (Dgood q).support, v.length ≤ Vmax)
    (defaultO : List Bool → List Bool)
    (Target : Set β) {bound : ℝ}
    (horacle : ∀ table : WordsUpTo L → WordsUpTo Vmax,
      (∀ k : WordsUpTo L, (table k).1 ∈ (Dgood k.1).support) →
      bound ≤ (((ProbOracleComp.runWith
        (fun req _ => _root_.PMF.pure
          ((if h : req.2.length ≤ L then (table ⟨req.2, h⟩).1 else defaultO req.2), ()))
        prog ()).map Prod.fst).toOuterMeasure Target).toReal) :
    bound ≤ (((ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c) prog []).map
      Prod.fst).toOuterMeasure Target).toReal := by
  classical
  -- Restrict `Dgood` on `WordsUpTo L` to `PMF (WordsUpTo Vmax)`:
  have hex_val : ∀ k : WordsUpTo L, ∃ v ∈ {v : List Bool | v.length ≤ Vmax},
      v ∈ (Dgood k.1).support := by
    intro k
    obtain ⟨v, hv⟩ := _root_.PMF.support_nonempty (Dgood k.1)
    exact ⟨v, hsupp_len k.1 k.2 v hv, hv⟩
  let Dsub (k : WordsUpTo L) : _root_.PMF (WordsUpTo Vmax) :=
    ((Dgood k.1).filter {v | v.length ≤ Vmax} (hex_val k)).map
      fun v => if hv : v.length ≤ Vmax then ⟨v, hv⟩ else ⟨[], Nat.zero_le Vmax⟩
  have hDsub_map : ∀ k : WordsUpTo L,
      (Dsub k).map Subtype.val = Dgood k.1 := by
    intro k
    have hfilt_eq : (Dgood k.1).filter {v | v.length ≤ Vmax} (hex_val k) = Dgood k.1 := by
      ext v
      rw [_root_.PMF.filter_apply]
      by_cases hv : v ∈ (Dgood k.1).support
      · have hv_le : v ∈ {w : List Bool | w.length ≤ Vmax} := hsupp_len k.1 k.2 v hv
        have hone : (Dgood k.1).toOuterMeasure {w | w.length ≤ Vmax} = 1 := by
          rw [(_root_.PMF.toOuterMeasure_apply_eq_one_iff _ _).2]
          intro w hw
          exact hsupp_len k.1 k.2 w hw
        rw [Set.indicator_of_mem hv_le, ← _root_.PMF.toOuterMeasure_apply, hone, inv_one, mul_one]
      · have hv0 : Dgood k.1 v = 0 := by rwa [_root_.PMF.mem_support_iff, not_not] at hv
        simp [hv0]
    dsimp only [Dsub]
    rw [hfilt_eq, _root_.PMF.map_comp]
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun v hv => ?_).trans
      (_root_.PMF.map_id _)
    simp [hsupp_len k.1 k.2 v hv]
  let hkeyEmb : WordsUpTo L ↪ List Bool := ⟨Subtype.val, Subtype.val_injective⟩
  have hrestr := runWith_restrictQueriesUpTo prog hlen (fun r c => memoize Dgood r.2 c) []
  have hm := Cslib.RandomOracle.interpret_prob_eq_memoize_map hkeyEmb Subtype.val
    Dsub Dgood (fun k => show Dgood (hkeyEmb k) = _ from (hDsub_map k).symm)
    (restrictQueriesUpTo L prog)
  have hrun_eq :
      (ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c) prog []).map Prod.fst =
        (Cslib.Probability.PMF.pi Dsub).bind fun table =>
          (ProbOracleComp.runWith
            (fun req _ => _root_.PMF.pure
              ((if h : req.2.length ≤ L then (table ⟨req.2, h⟩).1 else defaultO req.2), ()))
            prog ()).map Prod.fst := by
    rw [← hrestr, ProbOracleComp.runWith_eq_run_interpret]
    have hlhs_eq :
        ((OracleComp.interpret
            (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (fun (k : WordsUpTo L) st => memoize Dgood k.1 st))
            (restrictQueriesUpTo L prog)).run []).map Prod.fst =
        ((OracleComp.interpret
            (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (fun key : WordsUpTo L => memoize Dgood (hkeyEmb key)))
            (restrictQueriesUpTo L prog)).run []).map Prod.fst := rfl
    rw [hlhs_eq, ← hm]
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun table _ => ?_
    have hro := runWith_restrictQueriesUpTo prog hlen
      (fun req _ => _root_.PMF.pure
        ((if h : req.2.length ≤ L then (table ⟨req.2, h⟩).1 else defaultO req.2), ())) ()
    rw [← hro]
    have hread := ProbOracleComp.runWith_readOnly
      (fun (key : WordsUpTo L) (_ : Unit) => _root_.PMF.pure (table key).1)
      (restrictQueriesUpTo L prog) ()
    have h1 := congrArg (_root_.PMF.map Prod.fst) hread
    simp only [_root_.PMF.map_comp, show (Prod.fst ∘ fun x : β => (x, ())) = id from rfl,
      _root_.PMF.map_id, OracleComp.evalWith_eq_interpret] at h1
    rw [← h1]
    congr 2
    funext key st
    cases st
    simp [key.2]
  rw [hrun_eq]
  -- Lower-bound expectation over `table ← PMF.pi Dsub`:
  by_cases hb0 : bound ≤ 0
  · exact hb0.trans ENNReal.toReal_nonneg
  · push Not at hb0
    have hof_le : ENNReal.ofReal bound ≤
        ((Cslib.Probability.PMF.pi Dsub).bind fun table =>
          (ProbOracleComp.runWith
            (fun req _ => _root_.PMF.pure
              ((if h : req.2.length ≤ L then (table ⟨req.2, h⟩).1 else defaultO req.2), ()))
            prog ()).map Prod.fst).toOuterMeasure Target := by
      rw [_root_.PMF.toOuterMeasure_bind_apply]
      have htable_le : ∀ table : WordsUpTo L → WordsUpTo Vmax,
          Cslib.Probability.PMF.pi Dsub table * ENNReal.ofReal bound ≤
            Cslib.Probability.PMF.pi Dsub table *
              ((ProbOracleComp.runWith
                (fun req _ => _root_.PMF.pure
                  ((if h : req.2.length ≤ L then (table ⟨req.2, h⟩).1 else defaultO req.2), ()))
                prog ()).map Prod.fst).toOuterMeasure Target := by
        intro table
        by_cases hsupp : table ∈ (Cslib.Probability.PMF.pi Dsub).support
        · refine mul_le_mul' le_rfl ?_
          have hall : ∀ k : WordsUpTo L, (table k).1 ∈ (Dgood k.1).support := by
            intro k
            have hk := (Cslib.Probability.PMF.mem_support_pi_iff _ _).1 hsupp k
            have hmap_mem : (table k).1 ∈ ((Dsub k).map Subtype.val).support :=
              (_root_.PMF.mem_support_map_iff _ _ _).2 ⟨table k, hk, rfl⟩
            rwa [hDsub_map k] at hmap_mem
          have hreal := horacle table hall
          have hof := ENNReal.ofReal_le_ofReal hreal
          rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hof
        · have ht0 : Cslib.Probability.PMF.pi Dsub table = 0 := by
            rwa [_root_.PMF.mem_support_iff, not_not] at hsupp
          simp [ht0]
      calc ENNReal.ofReal bound
          = (∑' table, Cslib.Probability.PMF.pi Dsub table) * ENNReal.ofReal bound := by
              rw [_root_.PMF.tsum_coe, one_mul]
        _ = ∑' table, Cslib.Probability.PMF.pi Dsub table * ENNReal.ofReal bound :=
              (ENNReal.tsum_mul_right).symm
        _ ≤ ∑' table, _ := tsum_le_tsum htable_le
    have hto := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hof_le
    rwa [ENNReal.toReal_ofReal hb0.le] at hto

end MemoCoupling

/-! ### 3. Query-Bound Extraction and Transitivity of `PromiseAPReducible` -/

section Transitivity

private lemma length_unframe_le : ∀ w : List Bool, (unframe w).length ≤ w.length
  | [] | [true] => by simp [unframe]
  | false :: _ => by simp [unframe]
  | true :: _ :: w => by
    have := length_unframe_le w
    simp only [unframe, List.length_cons]
    omega

private lemma length_encPair_decode_nat_pair_le (w : List Bool) :
    (encPair encNat encNat ((Decoder.pair Decoder.nat Decoder.nat).decode w)).length ≤
      3 * w.length + 1 := by
  have h1 : (encNat (ofBits (unframe w))).length ≤ w.length :=
    (length_encNat_ofBits_le (unframe w)).trans (length_unframe_le w)
  have h2 : (encNat (ofBits (dropFrame w))).length ≤ w.length :=
    (length_encNat_ofBits_le (dropFrame w)).trans (length_dropFrame_le w)
  change (encPair encNat encNat (ofBits (unframe w), ofBits (dropFrame w))).length ≤ _
  rw [length_encPair]
  dsimp only
  omega

private lemma isOraclePPTOn_query_bounds {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β}
    (h : IsOraclePPTOn input output program) :
    ∃ c d : ℕ, ∀ a,
      ProbOracleComp.IsQueryBounded (program a) (c * ((input a).length + 1) ^ d) ∧
      ProbOracleComp.QueriesSatisfy
        (fun req => req.2.length ≤ c * ((input a).length + 1) ^ d) (program a) := by
  obtain ⟨_, k, Control, _, machine, c, d, hmachine⟩ := h
  refine ⟨c, d, fun a => ?_⟩
  set T := c * ((input a).length + 1) ^ d
  obtain ⟨hcalls, hsize⟩ := Turing.MultiTapePTM.query_bounds_runOracle machine T (input a)
  have hrun (State : Type) (oracle : Operation × List Bool → StateT State _root_.PMF (List Bool))
      (s s' : State) (result : List Bool)
      (transcript : OracleComp.Transcript (fun _ : Operation × List Bool => List Bool))
      (hmem : (result, s', transcript) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
          (output <$> program a) (s, [])).support) :
      transcript.length ≤ T ∧ ∀ entry ∈ transcript, entry.1.2.length ≤ T := by
    rw [hmachine a (State × OracleComp.Transcript (fun _ : Operation × List Bool => List Bool))
      (OracleComp.withTranscript oracle) (s, [])] at hmem
    exact ⟨hcalls.length_transcript_le oracle hmem, hsize.forall_mem_transcript oracle hmem⟩
  have hcalls' : ProbOracleComp.IsQueryBounded (output <$> program a) T :=
    ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
      transcript hmem => (hrun State oracle s s' result transcript hmem).1
  have hsize' : ProbOracleComp.QueriesSatisfy (fun req => req.2.length ≤
    T) (output <$> program a) :=
    ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' result
      transcript hmem => (hrun State oracle s s' result transcript hmem).2
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp hcalls',
    (OracleComp.queriesSatisfy_map_iff _ _).mp hsize'⟩

private lemma isOraclePPTOn_iterate_const {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : α → WordOracleComp Operation β}
    (hprog : IsOraclePPTOn input output prog) (k : ℕ) :
    IsOraclePPTOn input (encList output)
      (fun a => OracleComp.iterate k (fun acc : List β => (· :: acc) <$> prog a) []) := by
  have := hprog.finite_operations
  induction k with
  | zero =>
    simpa using (ComputableInPolyTime.const ([] : List β)).isOraclePPTOn
  | succ k ih =>
    have hstep : IsOraclePPTOn (encPair input (encList output)) (encList output)
        (fun p : α × List β => (· :: p.2) <$> prog p.1) :=
      (hprog.preprocess (ComputableInPolyTime.fst _ _)).map_with
        (f := fun p b => b :: p.2)
        (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    simpa [OracleComp.iterate_succ] using ih.bind_with hstep

private lemma queriesSatisfy_iterate_prepend {Query α : Type} {spec : Query → Type}
    {P : Query → Prop} {prog : ProbOracleComp spec α}
    (hP : ProbOracleComp.QueriesSatisfy P prog) (k : ℕ) :
    ProbOracleComp.QueriesSatisfy P
      (OracleComp.iterate k (fun acc : List α => (· :: acc) <$> prog) []) := by
  induction k with
  | zero => exact OracleComp.QueriesSatisfy.pure _
  | succ k ih =>
    dsimp only [ProbOracleComp.QueriesSatisfy] at ih ⊢
    rw [OracleComp.iterate_succ]
    refine ih.bind fun acc => ?_
    rwa [OracleComp.queriesSatisfy_map_iff]

private lemma isQueryBounded_iterate_prepend {Query α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {T : ℕ}
    (hT : ProbOracleComp.IsQueryBounded prog T) (k : ℕ) :
    ProbOracleComp.IsQueryBounded
      (OracleComp.iterate k (fun acc : List α => (· :: acc) <$> prog) []) (k * T) := by
  induction k with
  | zero => simpa using OracleComp.IsCostBounded.pure _ 0
  | succ k ih =>
    dsimp only [ProbOracleComp.IsQueryBounded] at ih ⊢
    rw [OracleComp.iterate_succ, Nat.succ_mul]
    refine ih.bind fun acc => ?_
    rwa [OracleComp.isCostBounded_map_iff]

private lemma runWith_readOnly_iterate_prepend {α : Type} (OC : List Bool → List Bool)
    (prog : WordOracleComp Unit α) (k : ℕ) :
    (ProbOracleComp.runWith (fun r _ => _root_.PMF.pure (OC r.2, ()))
        (OracleComp.iterate k (fun acc : List α => (· :: acc) <$> prog) []) ()).map Prod.fst =
      iterCollect
        ((ProbOracleComp.runWith (fun r _ => _root_.PMF.pure (OC r.2, ())) prog ()).map Prod.fst)
        k := by
  set ro : Unit × List Bool → StateT Unit _root_.PMF (List Bool) :=
    fun r _ => _root_.PMF.pure (OC r.2, ())
  induction k with
  | zero => simp [OracleComp.iterate_zero, iterCollect, ProbOracleComp.runWith_pure]
  | succ k ih =>
    rw [OracleComp.iterate_succ, iterCollect, ← ih]
    simp only [ProbOracleComp.runWith_bind, _root_.PMF.map_bind, _root_.PMF.bind_map]
    refine congrArg (_root_.PMF.bind _) (funext fun p => ?_)
    rcases p with ⟨acc, ⟨⟩⟩
    simp [ProbOracleComp.runWith_map, _root_.PMF.map_comp, Function.comp_def]

private lemma queriesSatisfy_run_interpret_memoize {β : Type}
    {P : Unit × List Bool → Prop} {Q : Unit × List Bool → Prop}
    {prog : WordOracleComp Unit β}
    (hprog : ProbOracleComp.QueriesSatisfy Q prog)
    (compute : List Bool → WordOracleComp Unit (List Bool))
    (hcomp : ∀ req, Q ((), req) → ProbOracleComp.QueriesSatisfy P (compute req))
    (cache : List (List Bool × List Bool)) :
    ProbOracleComp.QueriesSatisfy P
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (fun r : Unit × List Bool => memoize compute r.2))
        prog).run cache) := by
  let hMemo := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (fun r : Unit × List Bool => memoize compute r.2)
  change ProbOracleComp.QueriesSatisfy P ((OracleComp.interpret hMemo prog).run cache)
  induction prog generalizing cache with
  | pure a =>
    simpa [StateT.run_pure] using OracleComp.QueriesSatisfy.pure (a, cache)
  | liftBind q cont ih =>
    have hQ_iff := OracleComp.QueriesSatisfy.liftBind_iff.1 hprog
    rw [oracleComp_interpret_liftBind, StateT.run_bind]
    cases q with
    | inl k =>
      refine OracleComp.QueriesSatisfy.bind ?_ fun p => ih p.1 (hQ_iff.2 p.1) p.2
      simp only [hMemo, OracleComp.sumHandler, StateT.run_lift]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun a =>
        OracleComp.QueriesSatisfy.pure (a, cache)
    | inr req =>
      have hreq_Q : Q ((), req.2) := by cases req.1; exact hQ_iff.1
      simp only [hMemo, OracleComp.sumHandler, StateT.run]
      cases hlook : cache.lookup req.2 with
      | some val =>
        rw [memoize_of_some _ _ _ _ hlook, pure_bind]
        exact ih val (hQ_iff.2 val) cache
      | none =>
        rw [memoize_of_none _ _ _ hlook, bind_assoc]
        exact (hcomp req.2 hreq_Q).bind fun val => by
          rw [pure_bind]
          exact ih val (hQ_iff.2 val) ((req.2, val) :: cache)

private lemma runWith_readOnly_run_interpret_memoize {β : Type} (OC : List Bool → List Bool)
    (compute : List Bool → WordOracleComp Unit (List Bool))
    (prog : WordOracleComp Unit β) (cache : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun r _ => _root_.PMF.pure (OC r.2, ()))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (fun r : Unit × List Bool => memoize compute r.2))
          prog).run cache) ()).map Prod.fst =
      ProbOracleComp.runWith
        (fun r c => memoize
          (fun q => (ProbOracleComp.runWith (fun r' _ => _root_.PMF.pure (OC r'.2, ()))
            (compute q) ()).map Prod.fst) r.2 c)
        prog cache := by
  set ro : Unit × List Bool → StateT Unit _root_.PMF (List Bool) :=
    fun r _ => _root_.PMF.pure (OC r.2, ())
  let hMemo := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (fun r : Unit × List Bool => memoize compute r.2)
  let hDist : Unit × List Bool → StateT (List (List Bool × List Bool)) _root_.PMF (List Bool) :=
    fun r c => memoize (fun q => (ProbOracleComp.runWith ro (compute q) ()).map Prod.fst) r.2 c
  change (ProbOracleComp.runWith ro ((OracleComp.interpret hMemo prog).run cache) ()).map Prod.fst =
    ProbOracleComp.runWith hDist prog cache
  induction prog using OracleComp.induction generalizing cache with
  | pure a =>
    simp [StateT.run_pure, ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    change (ProbOracleComp.runWith ro
        ((OracleComp.interpret hMemo (OracleComp.query q >>= cont)).run cache) ()).map Prod.fst =
      ProbOracleComp.runWith hDist (OracleComp.query q >>= cont) cache
    rw [ProbOracleComp.runWith_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    cases q with
    | inl k =>
      have hlhs :
          (ProbOracleComp.runWith ro
            ((hMemo (Sum.inl k)).run cache >>= fun p =>
              (OracleComp.interpret hMemo (cont p.1)).run p.2) ()).map Prod.fst =
          (ProbComp.unifOracle k).bind fun a =>
            (ProbOracleComp.runWith ro
              ((OracleComp.interpret hMemo (cont a)).run cache) ()).map Prod.fst := by
        dsimp only [hMemo, OracleComp.sumHandler]
        rw [StateT.run_lift]
        simp only [bind_assoc, pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, _root_.PMF.map_bind,
          _root_.PMF.bind_map, Function.comp_def]
        rfl
      have hrhs :
          (ProbOracleComp.runWith hDist (OracleComp.query (Sum.inl k)) cache).bind
            (fun p => ProbOracleComp.runWith hDist (cont p.1) p.2) =
          (ProbComp.unifOracle k).bind fun a =>
            ProbOracleComp.runWith hDist (cont a) cache := by
        have hq : ProbOracleComp.runWith hDist (OracleComp.query (Sum.inl k)) cache =
            (ProbComp.unifOracle k).map (·, cache) := by
          simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
        rw [hq, _root_.PMF.bind_map]
        rfl
      rw [hlhs, hrhs]
      exact congrArg _ (funext fun a => ih a cache)
    | inr req =>
      have hq_inr : ProbOracleComp.runWith hDist (OracleComp.query (Sum.inr req)) cache =
          hDist req cache := by
        simp only [ProbOracleComp.runWith, OracleComp.runWith_query, OracleComp.sumHandler]
      rw [hq_inr]
      dsimp only [hMemo, hDist, OracleComp.sumHandler, StateT.run]
      cases hlook : cache.lookup req.2 with
      | some val =>
        rw [memoize_of_some _ _ _ _ hlook, memoize_of_some _ _ _ _ hlook]
        simp only [Cslib.Probability.PMF.monad_pure_eq_pure, _root_.PMF.pure_bind]
        exact ih val cache
      | none =>
        rw [memoize_of_none _ _ _ hlook, memoize_of_none _ _ _ hlook]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, _root_.PMF.map_bind,
          Cslib.Probability.PMF.monad_pure_eq_pure, Cslib.Probability.PMF.monad_bind_eq_bind,
          _root_.PMF.bind_bind, _root_.PMF.bind_map, Function.comp_def, _root_.PMF.pure_bind]
        refine congrArg (_root_.PMF.bind _) (funext fun p => ?_)
        rcases p with ⟨val, ⟨⟩⟩
        exact ih val ((req.2, val) :: cache)

private lemma mul_two_pow_neg_add_four_le_eighth (K : ℕ) :
    (K : ℝ) * (1 / 2 : ℝ) ^ (K + 4) ≤ 1 / 8 := by
  have hk_lt : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
  have hkR : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hk_lt
  have hpow : (1 / 2 : ℝ) ^ (K + 4) = (1 / 16 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
    rw [pow_add, one_div, inv_pow]
    norm_num
    ring
  rw [hpow, ← mul_assoc, mul_comm (K : ℝ), mul_assoc]
  have hprod : (K : ℝ) * ((2 : ℝ) ^ K)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hkR
  linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 / 16)]

@[irreducible] private def outerTrials : ℕ := 18

private lemma outerTrials_eq : outerTrials = 6 * 3 := by
  unfold outerTrials
  rfl

private lemma computableInPolyTime_outerTrials {α : Type} (encIn : α ↪ List Bool) :
    ComputableInPolyTime (fun _ : α => outerTrials) encIn encUnary := by
  unfold outerTrials
  exact ComputableInPolyTime.const 18

@[irreducible] private def innerTrials (T : ℕ) : ℕ := 6 * (T + 4)

private lemma innerTrials_eq (T : ℕ) : innerTrials T = 6 * (T + 4) := by
  unfold innerTrials
  rfl

private lemma computableInPolyTime_innerTrials {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => innerTrials (f a)) encIn encUnary := by
  unfold innerTrials
  fun_prop

private def medianAmpProg (k : ℕ) (prog : WordOracleComp Unit (ℕ × ℕ)) :
    WordOracleComp Unit (ℕ × ℕ) :=
  approxRatMedian <$> OracleComp.iterate k (fun acc => (· :: acc) <$> prog) []

private def encodedMedianAmpProg (k : ℕ) (prog : WordOracleComp Unit (ℕ × ℕ)) :
    WordOracleComp Unit (List Bool) :=
  (encPair encNat encNat ∘ approxRatMedian) <$>
    OracleComp.iterate k (fun acc => (· :: acc) <$> prog) []

private def apComposeProg {α : Type}
    (M : α × ℕ → WordOracleComp Unit (ℕ × ℕ))
    (Nraw : List Bool → WordOracleComp Unit (ℕ × ℕ))
    (kOuter : ℕ) (kSub : α × ℕ → ℕ) (xp : α × ℕ) : WordOracleComp Unit (ℕ × ℕ) :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (fun r : Unit × List Bool =>
        memoize (fun req => encodedMedianAmpProg (kSub xp) (Nraw req)) r.2))
    (medianAmpProg kOuter (M xp))).run []

private lemma length_mem_support_encodedMedianAmpProg {fuel : ℕ}
    {prog : WordOracleComp Unit (ℕ × ℕ)}
    (hprog : ∀ o ∈ OracleComp.support prog, (encPair encNat encNat o).length ≤ 3 * fuel + 1)
    (k : ℕ) {rep : List Bool}
    (hrep : rep ∈ OracleComp.support (encodedMedianAmpProg k prog)) :
    rep.length ≤ 3 * fuel + 4 := by
  unfold encodedMedianAmpProg at hrep
  obtain ⟨xs, hxs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrep
  have hall : ∀ out ∈ xs, (encPair encNat encNat out).length ≤ 3 * fuel + 1 := by
    refine OracleComp.iterate_invariant (fun _ s =>
        ∀ out ∈ s, (encPair encNat encNat out).length ≤ 3 * fuel + 1)
      (by simp) (fun _ s _ hs next hnext => ?_) xs hxs
    obtain ⟨o, ho, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact hprog z ho
    · exact hs z hz'
  have hmed := length_enc_approxRatMedian_le hall
  simp only [Function.comp_apply]
  omega

/-- **Transitivity of `PromiseAPReducible`** (Dyer, Goldberg, Greenhill, and Jerrum 2004,
Lemma 1): approximation-preserving reductions compose across promise counting problems. -/
@[trans]
theorem PromiseAPReducible.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {PA : Set α} {PB : Set β} {PC : Set γ}
    {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : PromiseAPReducible encA encB PA PB f g)
    (hgh : PromiseAPReducible encB encC PB PC g h) :
    PromiseAPReducible encA encC PA PC f h := by
  intro BC
  obtain ⟨N, hN_ppt, hN_spec⟩ := hgh BC
  -- Extract raw clocked machine for `N`:
  let Dpair := Decoder.pair Decoder.nat Decoder.nat
  obtain ⟨_, kN, CtrlN, hfinCtrlN, mN, cN, dN, hmN⟩ := hN_ppt
  let _ := hfinCtrlN
  let fuelN (req : List Bool) : ℕ := cN * (req.length + 1) ^ dN
  let Nraw (req : List Bool) : WordOracleComp Unit (ℕ × ℕ) :=
    Dpair.decode <$> (List.take (fuelN req) <$> mN.runOracle (fuelN req) req)
  have hfuelN_poly : ComputableInPolyTime fuelN encBits encUnary := by
    dsimp only [fuelN]
    fun_prop
  have hNraw_ppt : IsOraclePPTOn encBits (encPair encNat encNat) Nraw := by
    have hrun := IsOraclePPTOn.runOracle_of_clock mN hfuelN_poly
    have htake : IsOraclePPTOn encBits encBits
        (fun req => List.take (fuelN req) <$> mN.runOracle (fuelN req) req) :=
      hrun.map_with (f := fun req w => w.take (fuelN req))
        (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
          (hfuelN_poly.comp (ComputableInPolyTime.fst _ _)))
    exact htake.map Dpair.computableInPolyTime
  -- Every syntactic leaf of `Nraw req` has encoded bit-length `≤ 3 * fuelN req + 1`:
  have hNraw_supp_len : ∀ (req : List Bool) (out : ℕ × ℕ),
      out ∈ OracleComp.support (Nraw req) →
      (encPair encNat encNat out).length ≤ 3 * fuelN req + 1 := by
    intro req out hout
    dsimp only [Nraw] at hout
    rw [Functor.map_map] at hout
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
    exact (length_encPair_decode_nat_pair_le _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (List.length_take_le _ _)) 1)
  -- `Nraw (encPair encB encUnary (y, q))` has the exact same `runWith` semantics as `N (y, q)`:
  have hNraw_runWith : ∀ (y : β) (q : ℕ) (State : Type)
      (oracle : Unit × List Bool → StateT State _root_.PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (Nraw (encPair encB encUnary (y, q))) s =
        ProbOracleComp.runWith oracle (N (y, q)) s := by
    intro y q State oracle s
    set req := encPair encB encUnary (y, q)
    dsimp only [Nraw]
    rw [Functor.map_map, ProbOracleComp.runWith_map]
    have hstrip_take :
        (ProbOracleComp.runWith oracle (mN.runOracle (fuelN req) req) s).map
          (Prod.map (fun a => Dpair.decode (List.take (fuelN req) a)) id) =
        (ProbOracleComp.runWith oracle (mN.runOracle (fuelN req) req) s).map
          (Prod.map Dpair.decode id) := by
      refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨w, s'⟩ hws => ?_
      have hw_le := mN.length_output_runOracle_le oracle (fuelN req) req w s s' hws
      simp [List.take_of_length_le hw_le]
    rw [hstrip_take, ← hmN (y, q) State oracle s, ProbOracleComp.runWith_map,
      _root_.PMF.map_comp]
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun ⟨out, s'⟩ _ => ?_).trans
      (_root_.PMF.map_id _)
    dsimp only [Function.comp_def, Prod.map, id]
    rw [Dpair.decode_enc out]
  -- Query validity transfers from `N (y, q)` to `Nraw (encPair encB encUnary (y, q))`:
  have hNraw_queries : ∀ y ∈ PB, ∀ q > 0,
      ProbOracleComp.QueriesSatisfy
        (fun req => ∃ z ∈ PC, ∃ r > 0, req.2 = encPair encC encUnary (z, r))
        (Nraw (encPair encB encUnary (y, q))) := by
    intro y hy q hq
    have hNq := (hN_spec y hy q hq).1
    refine ProbOracleComp.queriesSatisfy_of_forall_mem_transcript
      fun State oracle s s' result transcript hmem => ?_
    rw [hNraw_runWith y q (State × OracleComp.Transcript _) (OracleComp.withTranscript oracle)
      (s, [])] at hmem
    exact hNq.forall_mem_transcript oracle hmem
  -- Reply-length polynomial `BB` for `(PB, g)`-oracle replies:
  let BB : Polynomial ℕ :=
    Polynomial.C (3 * cN) * (Polynomial.X + 1) ^ dN + Polynomial.C 4
  have hBB_eval : ∀ n : ℕ, 3 * (cN * (n + 1) ^ dN) + 4 = BB.eval n := by
    intro n
    simp [BB]
    ring
  -- Instantiate `hfg` at `BB`:
  obtain ⟨M, hM_ppt, hM_spec⟩ := hfg BB
  obtain ⟨cM, dM, hM_qbounds⟩ := isOraclePPTOn_query_bounds hM_ppt
  -- Amplify `M` `outerTrials` (= 18) times (`t = 3`, error `≤ 1 / 8`) via median:
  have hMamp_ppt : IsOraclePPTOn (encPair encA encUnary) (encPair encNat encNat)
      (fun xp => medianAmpProg outerTrials (M xp)) :=
    (isOraclePPTOn_iterate_const hM_ppt outerTrials).map computableInPolyTime_approxRatMedian
  -- Query budget of `medianAmpProg outerTrials (M xp)` is `Tamp xp := outerTrials * TM xp`:
  let TM (xp : α × ℕ) : ℕ := cM * ((encPair encA encUnary xp).length + 1) ^ dM
  let Tamp (xp : α × ℕ) : ℕ := outerTrials * TM xp
  have hTamp_poly : ComputableInPolyTime Tamp (encPair encA encUnary) encUnary := by
    have hout := computableInPolyTime_outerTrials (encPair encA encUnary)
    dsimp only [Tamp, TM]
    fun_prop
  -- Build the amplified `Nraw` sampler `encodedMedianAmpProg (kSub xp) (Nraw req)`:
  let kSub (xp : α × ℕ) : ℕ := innerTrials (Tamp xp)
  have hkSub_poly : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => kSub p.1)
      (encPair (encPair encA encUnary) encBits) encUnary :=
    computableInPolyTime_innerTrials (hTamp_poly.comp (ComputableInPolyTime.fst _ _))
  let stepSub (p : (α × ℕ) × List Bool) (acc : List (ℕ × ℕ)) :
      WordOracleComp Unit (List (ℕ × ℕ)) :=
    (· :: acc) <$> Nraw p.2
  have hstepSub_ppt :
      IsOraclePPTOn
        (encPair (encPair (encPair encA encUnary) encBits) (encList (encPair encNat encNat)))
        (encList (encPair encNat encNat))
        (fun q => stepSub q.1 q.2) :=
    (hNraw_ppt.preprocess
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).map_with
      (f := fun q out => out :: q.2)
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hiterSub_ppt :
      IsOraclePPTOn (encPair (encPair encA encUnary) encBits)
        (encList (encPair encNat encNat))
        (fun p => OracleComp.iterate (kSub p.1) (stepSub p) []) := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hkSub_poly
      (ComputableInPolyTime.const []) hstepSub_ppt
      (growth := fun p => 2 * (3 * fuelN p.2 + 1) + 1) ?_ ?_
    · have hf : PolyBounded (fun p : (α × ℕ) × List Bool =>
          (encPair (encPair encA encUnary) encBits p).length) (fun p => fuelN p.2) := by
        have h2 := (hfuelN_poly.comp
          (ComputableInPolyTime.snd (encPair encA encUnary) encBits)).polyBounded_length
        simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using h2
      exact ((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hf).add (.const 1))).add
        (.const 1)
    · intro p state next hnext
      obtain ⟨out, hout, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      have hout_len := hNraw_supp_len p.2 out hout
      simp only [encList_cons, List.length_append, length_frame]
      omega
  have hcompute_ppt :
      IsOraclePPTOn (encPair (encPair encA encUnary) encBits) encBits
        (fun p => encodedMedianAmpProg (kSub p.1) (Nraw p.2)) := by
    have henc_med : ComputableInPolyTime (encPair encNat encNat ∘ approxRatMedian)
        (encList (encPair encNat encNat)) encBits :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp computableInPolyTime_approxRatMedian
    exact hiterSub_ppt.map henc_med
  have hcompute_supp_len : ∀ (xp : α × ℕ) (req rep : List Bool),
      rep ∈ OracleComp.support (encodedMedianAmpProg (kSub xp) (Nraw req)) →
        rep.length ≤ BB.eval req.length := by
    intro xp req rep hrep
    have h1 := length_mem_support_encodedMedianAmpProg (hNraw_supp_len req) (kSub xp) hrep
    rw [← hBB_eval req.length]
    exact h1
  -- Certify the stateful memoizing handler:
  let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  let CallTy := (α × ℕ) × (Unit × List Bool) × List (List Bool × List Bool)
  let CallEnc : CallTy ↪ List Bool :=
    encHandlerCall (encPair encA encUnary) encUnit (encMemoCache encBits encBits)
  let found (q : CallTy) : Option (List Bool × List Bool) :=
    q.2.2.find? fun entry => q.2.1.2 == entry.1
  have hcache_proj : ComputableInPolyTime (fun q : CallTy => q.2.2) CallEnc
      (encMemoCache encBits encBits) := by
    dsimp only [CallEnc, encHandlerCall, encMemoCache]
    fun_prop
  have hreq_proj : ComputableInPolyTime (fun q : CallTy => q.2.1.2) CallEnc encBits := by
    dsimp only [CallEnc, encHandlerCall]
    fun_prop
  have hfound_poly : ComputableInPolyTime found CallEnc (encOption (encPair encBits encBits)) := by
    refine ComputableInPolyTime.findWithInput hcache_proj ?_
    exact ComputableInPolyTime.beq (hreq_proj.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _))
  have hhit_ppt : IsOraclePPTOn (Operation := Unit) CallEnc
      (encPair encBits (encMemoCache encBits encBits))
      (fun q : CallTy => pure (((found q).getD (q.2.1.2, [])).2, q.2.2)) := by
    have hdef := hreq_proj.prod (ComputableInPolyTime.const (encOut := encBits) [])
    have hval := (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.optionGetDWithInput hfound_poly hdef)
    exact (hval.prod hcache_proj).isOraclePPTOn
  have hmiss_ppt : IsOraclePPTOn CallEnc (encPair encBits (encMemoCache encBits encBits))
      (fun q : CallTy => (fun v => (v, (q.2.1.2, v) :: q.2.2)) <$>
        encodedMedianAmpProg (kSub q.1) (Nraw q.2.1.2)) := by
    have hprep : ComputableInPolyTime (fun q : CallTy => (q.1, q.2.1.2)) CallEnc
        (encPair (encPair encA encUnary) encBits) :=
      (ComputableInPolyTime.fst _ _).prod hreq_proj
    refine (hcompute_ppt.preprocess hprep).map_with
      (f := fun q v => (v, (q.2.1.2, v) :: q.2.2)) ?_
    have hv := ComputableInPolyTime.snd CallEnc encBits
    have hq := ComputableInPolyTime.fst CallEnc encBits
    have hentry := (hreq_proj.comp hq).prod hv
    exact hv.prod (ComputableInPolyTime.cons' hentry (hcache_proj.comp hq))
  have hhandler_eq :
      (fun q : CallTy => memoize (fun req => encodedMedianAmpProg (kSub q.1) (Nraw req))
        q.2.1.2 q.2.2) =
      (fun q : CallTy =>
        if (found q).isSome then pure (((found q).getD (q.2.1.2, [])).2, q.2.2)
        else (fun v => (v, (q.2.1.2, v) :: q.2.2)) <$>
          encodedMedianAmpProg (kSub q.1) (Nraw q.2.1.2)) := by
    funext ⟨xp, ⟨_, req⟩, cache⟩
    dsimp only [found]
    exact match h : cache.find? (fun entry => req == entry.1) with
    | none => by
      have hlook : cache.lookup req = none := by rw [List.lookup_eq_map_find?, h]; rfl
      rw [memoize_of_none _ _ _ hlook]
      simp [h, bind_pure_comp]
    | some kv => by
      have hlook : cache.lookup req = some kv.2 := by rw [List.lookup_eq_map_find?, h]; rfl
      rw [memoize_of_some _ _ _ _ hlook]
      simp [h]
  have hhandler_ppt :
      IsOraclePPTOn CallEnc (encPair encBits (encMemoCache encBits encBits))
        (fun ⟨xp, r, cache⟩ =>
          memoize (fun req => encodedMedianAmpProg (kSub xp) (Nraw req)) r.2 cache) := by
    change IsOraclePPTOn CallEnc _
      (fun q : CallTy =>
        memoize (fun req => encodedMedianAmpProg (kSub q.1) (Nraw req)) q.2.1.2 q.2.2)
    rw [hhandler_eq]
    exact IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hfound_poly) hhit_ppt hmiss_ppt
  -- Substitute the memoizing handler into `medianAmpProg outerTrials (M xp)`:
  have hMcomp_ppt : IsOraclePPTOn (encPair encA encUnary) (encPair encNat encNat)
      (apComposeProg M Nraw outerTrials kSub) := by
    let inv (_xp : α × ℕ) (cache : List (List Bool × List Bool)) : Prop :=
      ∀ entry ∈ cache, entry.2.length ≤ BB.eval entry.1.length
    let res (_xp : α × ℕ) (req : List Bool) : ℕ :=
      4 * req.length + 2 * BB.eval req.length + 3
    have hres_poly : PolyBounded
        (fun pair : (α × ℕ) × List Bool =>
          (encPair (encPair encA encUnary) encBits pair).length)
        (fun pair => res pair.1 pair.2) := by
      have hlen : ComputableInPolyTime
          (fun pair : (α × ℕ) × List Bool => res pair.1 pair.2)
          (encPair (encPair encA encUnary) encBits) encUnary := by
        have hqlen := ComputableInPolyTime.length_bits.comp
          (ComputableInPolyTime.snd (encPair encA encUnary) encBits)
        have hbb := (ComputableInPolyTime.unary_eval BB).comp hqlen
        dsimp only [res]
        fun_prop
      simpa only [encUnary_apply, List.length_replicate] using hlen.polyBounded_length
    have hsub := hMamp_ppt.run_interpret_preprocess_open_of_polyBounded
      (handler := fun xp r cache =>
        memoize (fun req => encodedMedianAmpProg (kSub xp) (Nraw req)) r.2 cache)
      ComputableInPolyTime.id' hhandler_ppt (ComputableInPolyTime.const []) inv (by simp [inv])
      hres_poly fun xp r cache hinv result hres_mem => by
        dsimp only [memoize] at hres_mem
        cases hlook : cache.lookup r.2 with
        | some val =>
          rw [hlook] at hres_mem
          have heq := OracleComp.eq_of_mem_supportWith_pure hres_mem
          subst heq
          obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          have hmem_c : (r.2, val) ∈ cache := by simp [hlist]
          have hvlen : val.length ≤ BB.eval r.2.length := hinv (r.2, val) hmem_c
          exact ⟨hinv, hvlen.trans (by dsimp [res]; omega), Nat.le_add_right _ _⟩
        | none =>
          rw [hlook] at hres_mem
          obtain ⟨val, hval, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres_mem
          have heq := OracleComp.eq_of_mem_supportWith_pure hpure
          subst heq
          have hvlen := hcompute_supp_len xp r.2 val hval
          refine ⟨fun e he => ?_, hvlen.trans (by dsimp [res]; omega), ?_⟩
          · rcases List.mem_cons.1 he with rfl | he'
            · exact hvlen
            · exact hinv e he'
          · dsimp only [encMemoCache, res]
            simp only [encList_cons, List.length_append, length_frame, length_encPair,
              encBits_apply]
            omega
    exact hsub.map (ComputableInPolyTime.fst _ _)
  refine ⟨apComposeProg M Nraw outerTrials kSub, hMcomp_ppt, fun x hx p hp => ⟨?_,
    fun OC hOC => ?_⟩⟩
  · have hMq := (hM_spec x hx p hp).1
    have hMamp_q : ProbOracleComp.QueriesSatisfy
        (fun req => ∃ y ∈ PB, ∃ q > 0, req.2 = encPair encB encUnary (y, q))
        (medianAmpProg outerTrials (M (x, p))) := by
      unfold medianAmpProg
      dsimp only [ProbOracleComp.QueriesSatisfy]
      rw [OracleComp.queriesSatisfy_map_iff]
      exact queriesSatisfy_iterate_prepend hMq outerTrials
    unfold apComposeProg
    dsimp only [ProbOracleComp.QueriesSatisfy]
    rw [OracleComp.queriesSatisfy_map_iff]
    refine queriesSatisfy_run_interpret_memoize hMamp_q
      (fun req => encodedMedianAmpProg (kSub (x, p)) (Nraw req)) ?_ []
    rintro req ⟨y, hy, q, hq, hreq_eq⟩
    dsimp only at hreq_eq
    unfold encodedMedianAmpProg
    dsimp only [ProbOracleComp.QueriesSatisfy]
    rw [OracleComp.queriesSatisfy_map_iff, hreq_eq]
    exact queriesSatisfy_iterate_prepend (hNraw_queries y hy q hq) (kSub (x, p))
  · set xp := (x, p)
    set ro : Unit × List Bool → StateT Unit _root_.PMF (List Bool) :=
      fun r _ => _root_.PMF.pure (OC r.2, ())
    let D (req : List Bool) : _root_.PMF (List Bool) :=
      (ProbOracleComp.runWith ro (encodedMedianAmpProg (kSub xp) (Nraw req)) ()).map Prod.fst
    have hMcomp_law :
        (ProbOracleComp.runWith ro (apComposeProg M Nraw outerTrials kSub xp) ()).map Prod.fst =
          (ProbOracleComp.runWith (fun r c => memoize D r.2 c)
            (medianAmpProg outerTrials (M xp)) []).map Prod.fst := by
      unfold apComposeProg
      rw [ProbOracleComp.runWith_map, _root_.PMF.map_comp]
      have hfn : (Prod.fst ∘ Prod.map
          (Prod.fst : (ℕ × ℕ) × List (List Bool × List Bool) → ℕ × ℕ) (id : Unit → Unit)) =
          fun x => x.1.1 := funext fun ⟨⟨_, _⟩, _⟩ => rfl
      rw [hfn]
      have h1 := congrArg (_root_.PMF.map Prod.fst)
        (runWith_readOnly_run_interpret_memoize OC
          (fun req => encodedMedianAmpProg (kSub xp) (Nraw req))
          (medianAmpProg outerTrials (M xp)) [])
      simpa only [_root_.PMF.map_comp, Function.comp_def] using h1
    obtain ⟨hM_calls, hM_len⟩ := hM_qbounds xp
    have hMamp_calls : ProbOracleComp.IsQueryBounded
        (medianAmpProg outerTrials (M xp)) (Tamp xp) := by
      unfold medianAmpProg
      dsimp only [ProbOracleComp.IsQueryBounded]
      rw [OracleComp.isCostBounded_map_iff]
      exact isQueryBounded_iterate_prepend hM_calls outerTrials
    have hMamp_len : ProbOracleComp.QueriesSatisfy (fun r => r.2.length ≤ TM xp)
        (medianAmpProg outerTrials (M xp)) := by
      unfold medianAmpProg
      dsimp only [ProbOracleComp.QueriesSatisfy]
      rw [OracleComp.queriesSatisfy_map_iff]
      exact queriesSatisfy_iterate_prepend hM_len outerTrials
    have hMamp_valid : ProbOracleComp.QueriesSatisfy
        (fun req => ∃ y ∈ PB, ∃ q > 0, req.2 = encPair encB encUnary (y, q))
        (medianAmpProg outerTrials (M xp)) := by
      unfold medianAmpProg
      dsimp only [ProbOracleComp.QueriesSatisfy]
      rw [OracleComp.queriesSatisfy_map_iff]
      exact queriesSatisfy_iterate_prepend (hM_spec x hx p hp).1 outerTrials
    let ValidKey (req : List Bool) : Prop :=
      ∃ y ∈ PB, ∃ q > 0, req = encPair encB encUnary (y, q)
    let GoodVal (req : List Bool) : Set (List Bool) :=
      {rep | ∀ y ∈ PB, ∀ q > 0, req = encPair encB encUnary (y, q) →
        ∃ num den, rep = encPair encNat encNat (num, den) ∧
          ApproxWithin (g y) q num den ∧ rep.length ≤ BB.eval req.length}
    have hD_supp_len : ∀ req rep, rep ∈ (D req).support → rep.length ≤ BB.eval req.length := by
      intro req rep hrep
      obtain ⟨⟨rep', u⟩, hmem, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).1 hrep
      have hs : rep' ∈ OracleComp.support (encodedMedianAmpProg (kSub xp) (Nraw req)) :=
        OracleComp.mem_supportWith_of_mem_support_runWith _ (fun _ _ _ _ _ => Set.mem_univ _) hmem
      exact hcompute_supp_len xp req rep' hs
    have hD_err : ∀ req, ValidKey req →
        (D req).toOuterMeasure (GoodVal req)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (Tamp xp + 4) := by
      rintro req ⟨y, hy, q, hq, rfl⟩
      set req0 := encPair encB encUnary (y, q)
      let μN : _root_.PMF (ℕ × ℕ) :=
        (ProbOracleComp.runWith ro (N (y, q)) ()).map Prod.fst
      have hμN_prob : (3 / 4 : ℝ) ≤
          (μN.toOuterMeasure {out | ApproxWithin (g y) q out.1 out.2}).toReal :=
        (hN_spec y hy q hq).2 OC hOC
      have hD_eq : D req0 =
          ((iterCollect μN (6 * (Tamp xp + 4))).map approxRatMedian).map
            (encPair encNat encNat) := by
        dsimp only [D]
        unfold encodedMedianAmpProg
        rw [ProbOracleComp.runWith_map, _root_.PMF.map_comp]
        have hfst : Prod.fst ∘ Prod.map (encPair encNat encNat ∘ approxRatMedian)
            (id : Unit → Unit) = (encPair encNat encNat ∘ approxRatMedian) ∘ Prod.fst := rfl
        rw [hfst, ← _root_.PMF.map_comp,
          runWith_readOnly_iterate_prepend OC (Nraw req0) (kSub xp),
          hNraw_runWith y q Unit ro (), _root_.PMF.map_comp]
        dsimp only [kSub]
        rw [innerTrials_eq (Tamp xp)]
      -- Notice every supported output of `D req0` already has `.length ≤ BB.eval req0.length`:
      have hcompl_sub :
          (D req0).toOuterMeasure (GoodVal req0)ᶜ ≤
            ((iterCollect μN (6 * (Tamp xp + 4))).map approxRatMedian).toOuterMeasure
              {out | ApproxWithin (g y) q out.1 out.2}ᶜ := by
        rw [hD_eq, _root_.PMF.toOuterMeasure_map_apply, _root_.PMF.toOuterMeasure_apply,
          _root_.PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun out => ?_
        by_cases hsupp :
            out ∈ ((iterCollect μN (6 * (Tamp xp + 4))).map approxRatMedian).support
        · by_cases happ : ApproxWithin (g y) q out.1 out.2
          · have hgood_mem : encPair encNat encNat out ∈ GoodVal req0 := by
              intro y' hy' q' hq' heq
              have hinj := (encPair encB encUnary).injective heq.symm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinj
              have hrep_supp : encPair encNat encNat out ∈ (D req0).support := by
                rw [hD_eq]
                exact (_root_.PMF.mem_support_map_iff _ _ _).2 ⟨out, hsupp, rfl⟩
              exact ⟨out.1, out.2, rfl, happ, hD_supp_len req0 _ hrep_supp⟩
            have hnot : out ∉ encPair encNat encNat ⁻¹' (GoodVal req0)ᶜ :=
              fun hc => hc hgood_mem
            rw [Set.indicator_of_notMem hnot]
            exact zero_le
          · have hin : out ∈ ({o : ℕ × ℕ | ApproxWithin (g y) q o.1 o.2})ᶜ := happ
            rw [Set.indicator_of_mem hin]
            exact Set.indicator_le_self _ _ out
        · have hout0 : ((iterCollect μN (6 * (Tamp xp + 4))).map approxRatMedian) out = 0 := by
            rwa [_root_.PMF.mem_support_iff, not_not] at hsupp
          have hl0 : (encPair encNat encNat ⁻¹' (GoodVal req0)ᶜ).indicator
              ((iterCollect μN (6 * (Tamp xp + 4))).map approxRatMedian) out = 0 := by
            by_cases hm : out ∈ encPair encNat encNat ⁻¹' (GoodVal req0)ᶜ
            · rw [Set.indicator_of_mem hm]; exact hout0
            · exact Set.indicator_of_notMem hm _
          rw [hl0]
          exact zero_le
      exact hcompl_sub.trans (iterCollect_approxRatMedian_failure_le hq μN hμN_prob (Tamp xp + 4))
    have hD_pos : ∀ req, ValidKey req → ∃ v ∈ GoodVal req, v ∈ (D req).support := by
      intro req hvalid_req
      have herr_le := hD_err req hvalid_req
      have hlt1 : (1 / 2 : ℝ≥0∞) ^ (Tamp xp + 4) < 1 := by
        rw [← ennreal_ofReal_half]
        exact pow_lt_one₀ (by positivity) (by rw [ENNReal.ofReal_lt_one]; norm_num) (by omega)
      have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (D req) (GoodVal req)
      have hp_pos : (D req).toOuterMeasure (GoodVal req) ≠ 0 := by
        intro hp0
        rw [hp0, zero_add] at hsum1
        exact not_lt_of_ge (hsum1 ▸ herr_le) hlt1
      by_contra! hnone
      refine hp_pos ((_root_.PMF.toOuterMeasure_apply_eq_zero_iff _ (GoodVal req)).2 ?_)
      rw [Set.disjoint_left]
      intro v hv_supp hv_good
      exact hnone v hv_good hv_supp
    -- Apply `memoize_filter_hybrid_le`:
    classical
    let Dgood (req : List Bool) : _root_.PMF (List Bool) :=
      if hq : ValidKey req then (D req).filter (GoodVal req) (hD_pos req hq) else D req
    let Target : Set (ℕ × ℕ) := {out | ApproxWithin (f x) p out.1 out.2}
    have hhybrid := memoize_filter_hybrid_le D ValidKey GoodVal hD_pos hD_err
      hMamp_calls hMamp_valid [] Target
    -- Lower-bound `memoize Dgood` by `7 / 8` via `runWith_memoize_ge_of_forall_oracle`:
    let fallbackOB (req : List Bool) : List Bool :=
      if h : ValidKey req then (hD_pos req h).choose else encPair encNat encNat (0, 1)
    have hDgood_len : ∀ q, q.length ≤ TM xp → ∀ v ∈ (Dgood q).support,
        v.length ≤ BB.eval (TM xp) := by
      intro q hq v hv
      have hv_D : v ∈ (D q).support := by
        dsimp only [Dgood] at hv
        split_ifs at hv with hvk
        · exact ((_root_.PMF.mem_support_filter_iff _).1 hv).2
        · exact hv
      refine (hD_supp_len q v hv_D).trans ?_
      rw [← hBB_eval q.length, ← hBB_eval (TM xp)]
      gcongr
    have hgood_78 :
        (7 / 8 : ℝ) ≤ (((ProbOracleComp.runWith (fun r c => memoize Dgood r.2 c)
          (medianAmpProg outerTrials (M xp)) []).map Prod.fst).toOuterMeasure Target).toReal := by
      refine runWith_memoize_ge_of_forall_oracle (medianAmpProg outerTrials (M xp)) hMamp_len Dgood
        hDgood_len fallbackOB Target fun table htable => ?_
      set OB : List Bool → List Bool :=
        fun req => if h : req.length ≤ TM xp then (table ⟨req, h⟩).1 else fallbackOB req
      have hOB_valid : IsBoundedValidOracle encB PB g BB OB := by
        intro y hy q hq
        set req := encPair encB encUnary (y, q)
        have hvk : ValidKey req := ⟨y, hy, q, hq, rfl⟩
        by_cases hle : req.length ≤ TM xp
        · have hmem_dg : (table ⟨req, hle⟩).1 ∈ (Dgood req).support := htable ⟨req, hle⟩
          dsimp only [Dgood] at hmem_dg
          simp only [hvk, ↓reduceDIte] at hmem_dg
          obtain ⟨num, den, heq, happ, hlen⟩ :=
            ((_root_.PMF.mem_support_filter_iff _).1 hmem_dg).1 y hy q hq rfl
          refine ⟨num, den, ?_, happ, heq ▸ hlen⟩
          simpa only [OB, hle, ↓reduceDIte] using heq
        · obtain ⟨num, den, heq, happ, hlen⟩ := (hD_pos req hvk).choose_spec.1 y hy q hq rfl
          refine ⟨num, den, ?_, happ, heq ▸ hlen⟩
          simpa only [OB, hle, fallbackOB, hvk, ↓reduceDIte] using heq
      -- On valid `OB`, `M xp` succeeds with prob `≥ 3 / 4`, so `medianAmpProg outerTrials (M xp)`
      -- succeeds with prob `≥ 1 - (1 / 2) ^ 3 = 7 / 8`!
      let μM : _root_.PMF (ℕ × ℕ) :=
        (ProbOracleComp.runWith (fun r _ => _root_.PMF.pure (OB r.2, ())) (M xp) ()).map Prod.fst
      have hμM_prob : (3 / 4 : ℝ) ≤ (μM.toOuterMeasure Target).toReal :=
        (hM_spec x hx p hp).2 OB hOB_valid
      have hMamp_law :
          (ProbOracleComp.runWith (fun r _ => _root_.PMF.pure (OB r.2, ()))
            (medianAmpProg outerTrials (M xp)) ()).map Prod.fst =
            (iterCollect μM (6 * 3)).map approxRatMedian := by
        unfold medianAmpProg
        rw [ProbOracleComp.runWith_map, _root_.PMF.map_comp]
        have hfst : Prod.fst ∘ Prod.map approxRatMedian (id : Unit → Unit) =
            approxRatMedian ∘ Prod.fst := rfl
        rw [hfst, ← _root_.PMF.map_comp, runWith_readOnly_iterate_prepend OB (M xp) outerTrials,
          outerTrials_eq]
      rw [hMamp_law]
      have hfail := iterCollect_approxRatMedian_failure_le hp μM hμM_prob 3
      have hsumR := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        ((iterCollect μM (6 * 3)).map approxRatMedian) Target
      have hfailR :
          (((iterCollect μM (6 * 3)).map approxRatMedian).toOuterMeasure Targetᶜ).toReal ≤
            1 / 8 := by
        have hfin : ((1 / 2 : ℝ≥0∞) ^ 3) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
        have hto := ENNReal.toReal_mono hfin hfail
        have hrhs_18 : (((1 / 2 : ℝ≥0∞) ^ 3)).toReal = 1 / 8 := by
          rw [ENNReal.toReal_pow, ← ennreal_ofReal_half, ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        exact hrhs_18 ▸ hto
      linarith
    -- Combine `hgood_78` (`≥ 7 / 8`) and `hhybrid` (`loss ≤ Tamp * 2 ^ (-(Tamp + 4)) ≤ 1 / 8`):
    rw [hMcomp_law]
    have hmap_fst : ∀ dist : List Bool → _root_.PMF (List Bool),
        ((ProbOracleComp.runWith (fun r c => memoize dist r.2 c)
            (medianAmpProg outerTrials (M xp)) []).map Prod.fst).toOuterMeasure Target =
          (ProbOracleComp.runWith (fun r c => memoize dist r.2 c)
            (medianAmpProg outerTrials (M xp)) []).toOuterMeasure (Prod.fst ⁻¹' Target) :=
      fun _ => _root_.PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap_fst Dgood] at hgood_78
    rw [hmap_fst D]
    have herr_fin : ((Tamp xp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp xp + 4)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by norm_num))
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _, herr_fin⟩) hhybrid
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) herr_fin] at hto
    have htermR :
        ((Tamp xp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp xp + 4)).toReal =
          (Tamp xp : ℝ) * (1 / 2 : ℝ) ^ (Tamp xp + 4) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ← ennreal_ofReal_half, ENNReal.toReal_ofReal (by norm_num)]
    rw [htermR] at hto
    have h18 := mul_two_pow_neg_add_four_le_eighth (Tamp xp)
    linarith

/-- Total `APReducible` is transitive. -/
@[trans]
theorem APReducible.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : APReducible encA encB f g) (hgh : APReducible encB encC g h) :
    APReducible encA encC f h :=
  PromiseAPReducible.trans hfg hgh

end Transitivity

-- Non-vacuity check: `PromiseAPReducible.trans` composes two reflexive `AP`-reductions on `Bool`.
example : APReducible encBool encBool (fun _ => 0) (fun _ => 0) :=
  (PromiseAPReducible.refl encBool Set.univ (fun _ => 0)).trans
    (PromiseAPReducible.refl encBool Set.univ (fun _ => 0))

end PaperLib.Computability
